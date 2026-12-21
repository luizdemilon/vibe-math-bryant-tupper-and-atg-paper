import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/- Bryant & Tupper, Diversities and the Geometry of Hypergraphs, §2.
   The relaxed D1 is the default. Separation is an extra hypothesis.
   Finsets use classical decidable equality throughout. -/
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

theorem mono : Monotone D.δ := by
  intro A B h
  have aux (T : Finset X) : D.δ A ≤ D.δ (T ∪ A) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T _ ih =>
      simpa only [Finset.insert_union] using ih.trans (D.insert_le (T ∪ A) x)
  simpa only [Finset.union_eq_left.mpr h] using aux B

theorem pair_nonneg (x y : X) : 0 ≤ D.pair x y := D.nonneg _
theorem pair_self (x : X) : D.pair x x = 0 := by simp [pair, D.one]
theorem pair_symm (x y : X) : D.pair x y = D.pair y x := by
  unfold pair
  congr 1
  ext z
  simp [or_comm]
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
  have ha : A ∪ {x} = A := Finset.union_eq_left.mpr (by simpa using hx)
  have hb : {x} ∪ B = B := Finset.union_eq_right.mpr (by simpa using hy)
  simpa only [ha, hb] using D.bridge A {x} B (by simp)

-- The lower half of Theorem 4, pointwise.
theorem pair_le (S : Finset X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    D.pair x y ≤ D.δ S :=
  D.mono (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)

-- Extra condition, not part of the definition of diversity.
def IntersectingSubmodular : Prop := ∀ A B : Finset X, (A ∩ B).Nonempty →
  D.δ (A ∪ B) + D.δ (A ∩ B) ≤ D.δ A + D.δ B

-- A point between x and y adds nothing to any configuration containing both.
theorem insert_between (hs : D.IntersectingSubmodular)
    (S : Finset X) {x y z : X} (hx : x ∈ S) (hy : y ∈ S)
    (h : D.pair x z + D.pair z y = D.pair x y) :
    D.δ (insert z S) = D.δ S := by
  let T : Finset X := {x,z} ∪ {z,y}
  have ht : D.δ T ≤ D.pair x z + D.pair z y :=
    D.overlap {x,z} {z,y} z (by simp) (by simp)
  have ix : x ∈ S ∩ T := by simp [T, hx]
  have iy : y ∈ S ∩ T := by simp [T, hy]
  have hi := D.pair_le (S ∩ T) ix iy
  have hu := hs S T ⟨x, ix⟩
  have hm : D.δ (insert z S) ≤ D.δ (S ∪ T) := by
    apply D.mono
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp [T]
    · exact Finset.mem_union_left _ hw
  exact le_antisymm (by linarith) (D.insert_le S z)

-- Free points can be added together by intersecting submodularity.
theorem join_free (hs : D.IntersectingSubmodular)
    {S : Finset X} (hne : S.Nonempty) {x y : X}
    (hx : D.δ (insert x S) = D.δ S) (hy : D.δ (insert y S) = D.δ S) :
    D.δ (insert x (insert y S)) = D.δ S := by
  have sub : S ⊆ insert x S ∩ insert y S := by
    intro w hw
    simp [hw]
  have hi := D.mono sub
  have hu := hs (insert x S) (insert y S) (hne.mono sub)
  have he : insert x S ∪ insert y S = insert x (insert y S) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  rw [he] at hu
  exact le_antisymm (by linarith) (hy.ge.trans (D.insert_le (insert y S) x))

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
    intro x hx y hy a b ha hb hab
    let w := a • x + b • y
    let T := insert x (insert y S)
    have hwC : w ∈ C := hc hx.1 hy.1 ha hb hab
    refine ⟨hwC, ?_⟩
    have he : P.δ T = P.δ S := P.join_free hs hne hx.2 hy.2
    have hseg : P.pair x w + P.pair w y = P.pair x y := by
      have hk : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
      have hl : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
      have h₁ : x - w = b • (x - y) := by
        dsimp [w]
        rw [smul_sub]
        calc
          _ = (a • x + b • x) - (a • x + b • y) := congrArg (fun t => t - (a • x + b • y)) hk.symm
          _ = _ := by abel
      have h₂ : w - y = a • (x - y) := by
        dsimp [w]
        rw [smul_sub]
        calc
          _ = (a • x + b • y) - (a • y + b • y) := congrArg (fun t => (a • x + b • y) - t) hl.symm
          _ = _ := by abel
      rw [hd x hx.1 w hwC, hd w hwC y hy.1, hd x hx.1 y hy.1,
        dist_eq_norm, dist_eq_norm, dist_eq_norm, h₁, h₂,
        norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        ← add_mul, add_comm b a, hab, one_mul]
    have hw := P.insert_between hs T (x := x) (y := y) (z := w)
      (by simp [T]) (by simp [T]) hseg
    have hm : P.δ (insert w S) ≤ P.δ (insert w T) := by
      apply P.mono
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · simp
      · simp [T, hu]
    exact le_antisymm (hm.trans (hw.trans he).le) (P.insert_le S w)
  exact (convexHull_min sub cv hz).2

-- The convex-hull step suggested in mathcommunity/oai-math-revised #99.
theorem insert_convexHull (P : PseudoDiversity E)
    (hs : P.IntersectingSubmodular) (hd : ∀ x y, P.pair x y = dist x y)
    (S : Finset E) (hne : S.Nonempty) {z : E}
    (hz : z ∈ convexHull ℝ (S : Set E)) :
    P.δ (insert z S) = P.δ S :=
  P.insert_convexHull_on hs convex_univ (fun x _ y _ => hd x y)
    S hne (Set.subset_univ _) hz

/-- Induct over the points to insert. The enlarged configuration remains in C. -/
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
    have hn : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty, convexHull_empty] at hx
      exact hx
    have hC : (↑(T ∪ S) : Set E) ⊆ C := by
      rw [Finset.coe_union]
      exact Set.union_subset (hT.trans (convexHull_min hSC hc)) hSC
    have hsub : (S : Set E) ⊆ (↑(T ∪ S) : Set E) :=
      fun _ hy => Finset.mem_union_right _ hy
    rw [Finset.insert_union, P.insert_convexHull_on hs hc hd (T ∪ S)
      (hn.mono (Finset.subset_union_right)) hC (convexHull_mono hsub hx), ih hT]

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
