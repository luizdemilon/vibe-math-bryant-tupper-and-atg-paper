import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Finset.Interval

/-! # Pseudodiversities and convex hulls

We use the relaxed form of D1 from Bryant and Tupper, §2. The bridge
inequality D2 gives monotonicity, an induced pseudometric and subadditivity
on overlaps. Separation upgrades the pseudometric to a metric.

Under intersecting submodularity, points that cost nothing to insert
continue to cost nothing on larger configurations. On an isometric convex
patch those points form a convex set, which gives the hull theorem. -/

noncomputable section
open scoped Classical
namespace BryantTupper

structure PseudoDiversity (X : Type*) where
  δ : Finset X → ℝ
  nonneg : ∀ A, 0 ≤ δ A
  small : ∀ A : Finset X, A.card ≤ 1 → δ A = 0
  bridge : ∀ A B C : Finset X, B.Nonempty → δ (A ∪ C) ≤ δ (A ∪ B) + δ (B ∪ C)

namespace PseudoDiversity
variable {X : Type*} (D : PseudoDiversity X)

def Separated : Prop := ∀ A, D.δ A = 0 → A.card ≤ 1

def pair (x y : X) := D.δ {x,y}

theorem one (x : X) : D.δ {x} = 0 := D.small _ (by simp)

theorem insert_le (A : Finset X) (x : X) : D.δ A ≤ D.δ (insert x A) := by
  simpa [D.one] using D.bridge ∅ {x} A (by simp)

theorem mono : Monotone D.δ :=
  Finset.monotone_iff_forall_le_insert.mpr fun A x _ => D.insert_le A x

theorem pair_nonneg (x y : X) : 0 ≤ D.pair x y := D.nonneg _
theorem pair_self (x : X) : D.pair x x = 0 := by simp [pair, D.one]
theorem pair_symm (x y : X) : D.pair x y = D.pair y x :=
  congrArg D.δ (Finset.pair_comm x y)
theorem pair_triangle (x y z : X) :
    D.pair x z ≤ D.pair x y + D.pair y z := by
  simpa [pair] using D.bridge {x} {y} {z} (by simp)

theorem pair_eq_zero_iff (hs : D.Separated) (x y : X) :
    D.pair x y = 0 ↔ x = y := by
  constructor
  · intro h
    exact Finset.card_le_one_iff.mp (hs {x,y} h) (by simp) (by simp)
  · rintro rfl
    exact D.pair_self x

/-- Use locally with `letI`. Different diversities can coexist on one type. -/
abbrev toPseudoMetricSpace : PseudoMetricSpace X where
  dist := D.pair
  dist_self := D.pair_self
  dist_comm := D.pair_symm
  dist_triangle := D.pair_triangle

abbrev toMetricSpace (hs : D.Separated) : MetricSpace X where
  toPseudoMetricSpace := D.toPseudoMetricSpace
  eq_of_dist_eq_zero := (D.pair_eq_zero_iff hs _ _).mp

theorem overlap (A B : Finset X) (x : X) (hx : x ∈ A) (hy : x ∈ B) :
    D.δ (A ∪ B) ≤ D.δ A + D.δ B := by
  simpa only [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hx),
    Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy)]
    using D.bridge A {x} B (by simp)

-- The lower half of Theorem 4, pointwise.
theorem pair_le (S : Finset X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    D.pair x y ≤ D.δ S :=
  D.mono (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)

/-! ## Intersecting submodularity and the cost of insertion -/

/-- An additional hypothesis used for the hull theorem. -/
def IntersectingSubmodular : Prop := ∀ A B : Finset X, (A ∩ B).Nonempty →
  D.δ (A ∪ B) + D.δ (A ∩ B) ≤ D.δ A + D.δ B

/-- A point with zero marginal cost on a nonempty set also has zero
marginal cost on every larger set. The original set lies in the overlap. -/
private theorem insert_free_mono (hs : D.IntersectingSubmodular)
    {S T : Finset X} {x : X} (hne : S.Nonempty) (hst : S ⊆ T)
    (hx : D.δ (insert x S) ≤ D.δ S) : D.δ (insert x T) = D.δ T := by
  have hi : S ⊆ T ∩ insert x S := Finset.subset_inter hst (Finset.subset_insert _ _)
  have hu := hs T (insert x S) (hne.mono hi)
  rw [Finset.union_insert, Finset.union_eq_left.mpr hst] at hu
  have he := hx.trans (D.mono hi)
  exact le_antisymm (le_of_add_le_add_right ((add_le_add le_rfl he).trans hu)) (D.insert_le T x)

/-- Betweenness for the induced distance suffices, even before
introducing a normed vector space. -/
theorem insert_between (hs : D.IntersectingSubmodular)
    (S : Finset X) {x y z : X} (hx : x ∈ S) (hy : y ∈ S)
    (h : D.pair x z + D.pair z y = D.pair x y) :
    D.δ (insert z S) = D.δ S := by
  apply D.insert_free_mono hs (S := {x,y}) (by simp) (by simp [Finset.insert_subset_iff, hx, hy])
  have hu : ({x,z} : Finset X) ∪ {z,y} = insert z {x,y} := by
    rw [Finset.insert_union, Finset.union_insert, ← Finset.insert_eq,
      Finset.insert_idem, Finset.insert_comm]
  rw [← hu]
  exact (D.overlap {x,z} {z,y} z (by simp) (by simp)).trans h.le

-- Free points can be added together by intersecting submodularity.
theorem join_free (hs : D.IntersectingSubmodular)
    {S : Finset X} (hne : S.Nonempty) {x y : X}
    (hx : D.δ (insert x S) = D.δ S) (hy : D.δ (insert y S) = D.δ S) :
    D.δ (insert x (insert y S)) = D.δ S :=
  (D.insert_free_mono hs hne (Finset.subset_insert y S) hx.le).trans hy

/-! ## Isometric convex patches -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Pair agreement need only hold on the convex patch containing S.
theorem insert_convexHull_on (P : PseudoDiversity E)
    (hs : P.IntersectingSubmodular) {C : Set E} (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, P.pair x y = dist x y)
    (S : Finset E) (hne : S.Nonempty) (hSC : (S : Set E) ⊆ C) {z : E}
    (hz : z ∈ convexHull ℝ (S : Set E)) :
    P.δ (insert z S) = P.δ S := by
  let F : Set E := {w | w ∈ C ∧ P.δ (insert w S) = P.δ S}
  have sub : (S : Set E) ⊆ F := by
    intro w hw
    change w ∈ S at hw
    refine ⟨hSC hw, ?_⟩
    rw [Finset.insert_eq_of_mem hw]
  have cv : Convex ℝ F := by
    refine convex_iff_segment_subset.mpr fun x hx y hy w hw => ?_
    have hwC := hc.segment_subset hx.1 hy.1 hw
    have hseg : P.pair x w + P.pair w y = P.pair x y := by
      rw [hd x hx.1 w hwC, hd w hwC y hy.1, hd x hx.1 y hy.1]
      exact dist_add_dist_of_mem_segment hw
    let T := insert x (insert y S)
    have hST : S ⊆ T := (Finset.subset_insert y S).trans (Finset.subset_insert _ _)
    have hT : P.δ T = P.δ S := P.join_free hs hne hx.2 hy.2
    have hi := P.insert_between hs T (by simp [T] : x ∈ T) (by simp [T] : y ∈ T) hseg
    have hm := P.mono (Finset.insert_subset_insert w hST)
    exact ⟨hwC, le_antisymm (hm.trans (hi.trans hT).le) (P.insert_le S w)⟩
  exact (convexHull_min sub cv hz).2

-- The convex-hull step suggested in mathcommunity/oai-math-revised #99.
theorem insert_convexHull (P : PseudoDiversity E)
    (hs : P.IntersectingSubmodular) (hd : ∀ x y, P.pair x y = dist x y)
    (S : Finset E) (hne : S.Nonempty) {z : E}
    (hz : z ∈ convexHull ℝ (S : Set E)) :
    P.δ (insert z S) = P.δ S :=
  P.insert_convexHull_on hs convex_univ (fun x _ y _ => hd x y)
    S hne (Set.subset_univ _) hz

/-- Each point of T can be inserted into S at zero cost.
The insertion rule transports this fact through the finite induction. -/
theorem le_of_subset_convexHull_on (P : PseudoDiversity E)
    (hs : P.IntersectingSubmodular) {C : Set E} (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, P.pair x y = dist x y)
    {S T : Finset E} (hSC : (S : Set E) ⊆ C)
    (ht : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    P.δ T ≤ P.δ S := by
  suffices P.δ (T ∪ S) = P.δ S from
    (P.mono (Finset.subset_union_left (s₁ := T) (s₂ := S))).trans this.le
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T _ ih =>
    have hx := ht (show x ∈ insert x T from Finset.mem_insert_self _ _)
    have hT : (T : Set E) ⊆ convexHull ℝ (S : Set E) :=
      fun _ hy => ht (Finset.mem_insert_of_mem hy)
    have hn : S.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hx⟩)
    have hf := P.insert_convexHull_on hs hc hd S hn hSC hx
    rw [Finset.insert_union, P.insert_free_mono hs hn Finset.subset_union_right hf.le, ih hT]

theorem eq_of_convexHull_eq_on (P : PseudoDiversity E)
    (hs : P.IntersectingSubmodular) {C : Set E} (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, P.pair x y = dist x y)
    {S T : Finset E} (hSC : (S : Set E) ⊆ C) (hTC : (T : Set E) ⊆ C)
    (he : convexHull ℝ (S : Set E) = convexHull ℝ (T : Set E)) :
    P.δ S = P.δ T :=
  le_antisymm
    (P.le_of_subset_convexHull_on hs hc hd hTC (he ▸ subset_convexHull ℝ (S : Set E)))
    (P.le_of_subset_convexHull_on hs hc hd hSC (he.symm ▸ subset_convexHull ℝ (T : Set E)))

theorem eq_of_convexHull_eq (P : PseudoDiversity E)
    (hs : P.IntersectingSubmodular) (hd : ∀ x y, P.pair x y = dist x y)
    {S T : Finset E} (he : convexHull ℝ (S : Set E) = convexHull ℝ (T : Set E)) :
    P.δ S = P.δ T :=
  P.eq_of_convexHull_eq_on hs convex_univ (fun x _ y _ => hd x y)
    (Set.subset_univ _) (Set.subset_univ _) he

end PseudoDiversity
end BryantTupper
