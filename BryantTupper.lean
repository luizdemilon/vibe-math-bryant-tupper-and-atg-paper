import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Finset.Interval

/-! # Pseudodiversities and convex hulls

We use the relaxed form of D1 from Bryant and Tupper, §2. The bridge
inequality D2 gives monotonicity, an induced pseudometric and subadditivity
on overlaps. Separation upgrades the pseudometric to a metric.

Under intersecting submodularity, points that cost nothing to insert
continue to cost nothing on larger configurations. On an isometric convex
patch those points form a convex set, which gives the hull theorem. -/

-- │ Bryant and Tupper, Diversities and the Geometry of Hypergraphs, §2, p. 3. Read the two
-- │ paragraphs together. The authors first state D1 with separation and then allow zero on
-- │ larger sets. https://arxiv.org/pdf/1312.5408#page=3
noncomputable section
open scoped Classical
namespace BryantTupper

-- │ The ground type X is arbitrary. A Finset forgets order and repeated labels. Quantifying
-- │ over all Finsets also tests the empty configuration.
structure PseudoDiversity (X : Type*) where
  δ : Finset X → ℝ
  -- │ The fields nonneg and small are relaxed D1. Allowing a zero on a larger set matters
  -- │ when a map sends two labels to one site.
  nonneg : ∀ A, 0 ≤ δ A
  small : ∀ A : Finset X, A.card ≤ 1 → δ A = 0
  -- │ This is D2. A and C may be empty. The witness of B.Nonempty will do real work in the
  -- │ triangle and overlap arguments.
  bridge : ∀ A B C : Finset X, B.Nonempty → δ (A ∪ C) ≤ δ (A ∪ B) + δ (B ∪ C)

namespace PseudoDiversity
variable {X : Type*} (D : PseudoDiversity X)

-- │ Adding this converse to small recovers strict D1. We keep it separate to see exactly
-- │ where the proofs need it.
def Separated : Prop := ∀ A, D.δ A = 0 → A.card ≤ 1

-- │ The paper reads a distance from a two-point set. When x = y the pair collapses to a
-- │ singleton, so the diagonal value follows from small.
def pair (x y : X) := D.δ {x,y}

theorem one (x : X) : D.δ {x} = 0 := D.small _ (by simp)

-- │ The paper states monotonicity in §2. Here is the missing step. Use the empty left set,
-- │ the one-point bridge {x} and the outer set A. D2 gives δ(A) ≤ δ({x}) + δ({x} ∪ A).
theorem insert_le (A : Finset X) (x : X) : D.δ A ≤ D.δ (insert x A) := by
  simpa [D.one] using D.bridge ∅ {x} A (by simp)

-- │ Mathlib iterates the one-point inequality over the finite difference of nested sets.
-- │ This packages the finite induction.
theorem mono : Monotone D.δ :=
  Finset.monotone_iff_forall_le_insert.mpr fun A x _ => D.insert_le A x

-- │ Nonnegativity comes from D1, symmetry from forgetting order. No metric on X has been
-- │ assumed.
theorem pair_nonneg (x y : X) : 0 ≤ D.pair x y := D.nonneg _
theorem pair_self (x : X) : D.pair x x = 0 := by simp [pair, D.one]
theorem pair_symm (x y : X) : D.pair x y = D.pair y x :=
  congrArg D.δ (Finset.pair_comm x y)
-- │ Use {y} as bridge between {x} and {z}. All three terms of D2 are now values on pairs,
-- │ exactly the metric triangle inequality.
theorem pair_triangle (x y z : X) :
    D.pair x z ≤ D.pair x y + D.pair y z := by
  simpa [pair] using D.bridge {x} {y} {z} (by simp)

-- │ Separation enters for the first time here. If the pair has zero cost, it contains at
-- │ most one element, so both of its named elements coincide.
theorem pair_eq_zero_iff (hs : D.Separated) (x y : X) :
    D.pair x y = 0 ↔ x = y := by
  constructor
  · intro h
    exact Finset.card_le_one_iff.mp (hs {x,y} h) (by simp) (by simp)
  · rintro rfl
    exact D.pair_self x

-- │ Package the four distance laws locally. Two diversities on X can induce different
-- │ distances, so no global instance is installed.
/-- Use locally with `letI`. Different diversities can coexist on one type. -/
abbrev toPseudoMetricSpace : PseudoMetricSpace X where
  dist := D.pair
  dist_self := D.pair_self
  dist_comm := D.pair_symm
  dist_triangle := D.pair_triangle

-- │ To obtain a metric, add precisely the implication from zero distance to equality just
-- │ proved above.
abbrev toMetricSpace (hs : D.Separated) : MetricSpace X where
  toPseudoMetricSpace := D.toPseudoMetricSpace
  eq_of_dist_eq_zero := (D.pair_eq_zero_iff hs _ _).mp

-- │ Take x from the intersection. In D2 the bridge {x} enlarges neither set. This gives
-- │ subadditivity on overlapping sets, which also pays for a single tree edge.
theorem overlap (A B : Finset X) (x : X) (hx : x ∈ A) (hy : x ∈ B) :
    D.δ (A ∪ B) ≤ D.δ A + D.δ B := by
  simpa only [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hx),
    Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy)]
    using D.bridge A {x} B (by simp)

-- The lower half of Theorem 4, pointwise.
-- │ A pair contained in S gives a lower bound for δ(S). This observation underlies the first
-- │ comparison in Theorem 4.
theorem pair_le (S : Finset X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    D.pair x y ≤ D.δ S :=
  D.mono (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)

-- │ From here we reconstruct the hull implication suggested in issue 99. The next inequality
-- │ is an extra premise. Relaxed D1 and D2 alone have supplied no intersection credit.
-- │ https://github.com/mathcommunity/oai-math-revised/issues/99
/-! ## Intersecting submodularity and the cost of insertion -/

/-- An additional hypothesis used for the hull theorem. -/
def IntersectingSubmodular : Prop := ∀ A B : Finset X, (A ∩ B).Nonempty →
  D.δ (A ∪ B) + D.δ (A ∩ B) ≤ D.δ A + D.δ B

-- │ The main device is to prove a zero increase on a small set and then transport it. Write
-- │ S ⊆ T, and suppose inserting x already costs nothing on S.
/-- A point with zero marginal cost on a nonempty set also has zero
marginal cost on every larger set. The original set lies in the overlap. -/
private theorem insert_free_mono (hs : D.IntersectingSubmodular)
    {S T : Finset X} {x : X} (hne : S.Nonempty) (hst : S ⊆ T)
    (hx : D.δ (insert x S) ≤ D.δ S) : D.δ (insert x T) = D.δ T := by
  -- │ The two sets T and S ∪ {x} overlap in at least S. Nonemptiness of S is exactly what
  -- │ permits use of the intersecting inequality.
  have hi : S ⊆ T ∩ insert x S := Finset.subset_inter hst (Finset.subset_insert _ _)
  have hu := hs T (insert x S) (hne.mono hi)
  -- │ Their union is T ∪ {x}. The intersection has value at least δ(S) by monotonicity,
  -- │ enough to cancel the entire cost of S ∪ {x}.
  rw [Finset.union_insert, Finset.union_eq_left.mpr hst] at hu
  have he := hx.trans (D.mono hi)
  -- │ Cancellation bounds the enlarged value from above. Monotonicity supplies the reverse
  -- │ bound. This is why the conclusion is equality.
  exact le_antisymm (le_of_add_le_add_right ((add_le_add le_rfl he).trans hu)) (D.insert_le T x)

-- │ A point z between x and y in the induced distance gives the first zero increase. The
-- │ following argument still makes sense on an arbitrary ground type.
/-- Betweenness for the induced distance suffices, even before
introducing a normed vector space. -/
theorem insert_between (hs : D.IntersectingSubmodular)
    (S : Finset X) {x y z : X} (hx : x ∈ S) (hy : y ∈ S)
    (h : D.pair x z + D.pair z y = D.pair x y) :
    D.δ (insert z S) = D.δ S := by
  -- │ Reduce to the pair {x,y}. In this specialization the comparison on the intersection is
  -- │ exactly the pair lower bound.
  apply D.insert_free_mono hs (S := {x,y}) (by simp) (by simp [Finset.insert_subset_iff, hx, hy])
  -- │ Split the triple into two pairs that share z. Subadditivity bounds its value by the
  -- │ sum of their distances. The assumed equality turns this sum into the old pair value.
  have hu : ({x,z} : Finset X) ∪ {z,y} = insert z {x,y} := by
    rw [Finset.insert_union, Finset.union_insert, ← Finset.insert_eq,
      Finset.insert_idem, Finset.insert_comm]
  rw [← hu]
  exact (D.overlap {x,z} {z,y} z (by simp) (by simp)).trans h.le

-- Free points can be added together by intersecting submodularity.
-- │ If x and y each cost nothing on S, first add y, then transport the zero cost of x to
-- │ that larger set. The two points may coincide.
theorem join_free (hs : D.IntersectingSubmodular)
    {S : Finset X} (hne : S.Nonempty) {x y : X}
    (hx : D.δ (insert x S) = D.δ S) (hy : D.δ (insert y S) = D.δ S) :
    D.δ (insert x (insert y S)) = D.δ S :=
  (D.insert_free_mono hs hne (Finset.subset_insert y S) hx.le).trans hy

/-! ## Isometric convex patches -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- │ Only now introduce the ambient real normed space. Pair agreement is required on a convex
-- │ patch C. This is weaker than requiring it throughout the whole space.
-- Pair agreement need only hold on the convex patch containing S.
theorem insert_convexHull_on (P : PseudoDiversity E)
    (hs : P.IntersectingSubmodular) {C : Set E} (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, P.pair x y = dist x y)
    (S : Finset E) (hne : S.Nonempty) (hSC : (S : Set E) ⊆ C) {z : E}
    (hz : z ∈ convexHull ℝ (S : Set E)) :
    P.δ (insert z S) = P.δ S := by
  -- │ For fixed S, collect the points of C whose insertion leaves its value unchanged. Call
  -- │ this set F. Convexity of F will imply much more than checking a particular convex
  -- │ combination.
  let F : Set E := {w | w ∈ C ∧ P.δ (insert w S) = P.δ S}
  -- │ S lies in F because a repeated insertion changes no finite set.
  have sub : (S : Set E) ⊆ F := by
    intro w hw
    change w ∈ S at hw
    refine ⟨hSC hw, ?_⟩
    rw [Finset.insert_eq_of_mem hw]
  -- │ Choose x and y in F. Convexity of C keeps every point w of their segment inside the
  -- │ region of pair agreement.
  have cv : Convex ℝ F := by
    refine convex_iff_segment_subset.mpr fun x hx y hy w hw => ?_
    have hwC := hc.segment_subset hx.1 hy.1 hw
    -- │ This is the one use of the ambient distance law. Along a normed-space segment the
    -- │ distances add. The preceding lemma turns that equality into a finite-set statement.
    have hseg : P.pair x w + P.pair w y = P.pair x y := by
      rw [hd x hx.1 w hwC, hd w hwC y hy.1, hd x hx.1 y hy.1]
      exact dist_add_dist_of_mem_segment hw
    -- │ Adjoin both endpoints first. Their joint insertion is free. The augmented set T now
    -- │ contains both endpoints, as required by insert_between.
    let T := insert x (insert y S)
    have hST : S ⊆ T := (Finset.subset_insert y S).trans (Finset.subset_insert _ _)
    have hT : P.δ T = P.δ S := P.join_free hs hne hx.2 hy.2
    have hi := P.insert_between hs T (by simp [T] : x ∈ T) (by simp [T] : y ∈ T) hseg
    -- │ Compare S ∪ {w} with T ∪ {w}, then drop the endpoints again in the estimate. Both
    -- │ bounds end at δ(S).
    have hm := P.mono (Finset.insert_subset_insert w hST)
    exact ⟨hwC, le_antisymm (hm.trans (hi.trans hT).le) (P.insert_le S w)⟩
  -- │ The convex hull is the least convex set containing S. Since F is one such set, every
  -- │ point of the hull is free.
  exact (convexHull_min sub cv hz).2

-- The convex-hull step suggested in mathcommunity/oai-math-revised #99.
-- │ The global statement is the patch statement with C equal to the entire space.
theorem insert_convexHull (P : PseudoDiversity E)
    (hs : P.IntersectingSubmodular) (hd : ∀ x y, P.pair x y = dist x y)
    (S : Finset E) (hne : S.Nonempty) {z : E}
    (hz : z ∈ convexHull ℝ (S : Set E)) :
    P.δ (insert z S) = P.δ S :=
  P.insert_convexHull_on hs convex_univ (fun x _ y _ => hd x y)
    S hne (Set.subset_univ _) hz

-- │ The hull lemma added a single point. The application needs a whole finite set T, so
-- │ prove the stronger assertion that T ∪ S has the same value as S.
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
  -- │ The induction starts with the empty set. In the successor step every remaining point
  -- │ still belongs to the original hull.
  | empty => simp
  | @insert x T _ ih =>
    have hx := ht (show x ∈ insert x T from Finset.mem_insert_self _ _)
    have hT : (T : Set E) ⊆ convexHull ℝ (S : Set E) :=
      fun _ hy => ht (Finset.mem_insert_of_mem hy)
    -- │ No extra nonemptiness assumption is needed. A point in the hull certifies that S is
    -- │ nonempty, and the empty induction case used no point at all.
    have hn : S.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hx⟩)
    have hf := P.insert_convexHull_on hs hc hd S hn hSC hx
    -- │ Transport the zero increase for x from S to T ∪ S. Apply the induction hypothesis to
    -- │ the remaining union.
    rw [Finset.insert_union, P.insert_free_mono hs hn Finset.subset_union_right hf.le, ih hT]

-- │ Equal hulls give the two required inclusions, one in each direction. Antisymmetry
-- │ compares the original finite values without ever defining δ on infinite convex sets.
theorem eq_of_convexHull_eq_on (P : PseudoDiversity E)
    (hs : P.IntersectingSubmodular) {C : Set E} (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, P.pair x y = dist x y)
    {S T : Finset E} (hSC : (S : Set E) ⊆ C) (hTC : (T : Set E) ⊆ C)
    (he : convexHull ℝ (S : Set E) = convexHull ℝ (T : Set E)) :
    P.δ S = P.δ T :=
  le_antisymm
    (P.le_of_subset_convexHull_on hs hc hd hTC (he ▸ subset_convexHull ℝ (S : Set E)))
    (P.le_of_subset_convexHull_on hs hc hd hSC (he.symm ▸ subset_convexHull ℝ (T : Set E)))

-- │ Again take the patch to be the whole space. The argument works in every real normed
-- │ space, without a finite-dimensional hypothesis.
theorem eq_of_convexHull_eq (P : PseudoDiversity E)
    (hs : P.IntersectingSubmodular) (hd : ∀ x y, P.pair x y = dist x y)
    {S T : Finset E} (he : convexHull ℝ (S : Set E) = convexHull ℝ (T : Set E)) :
    P.δ S = P.δ T :=
  P.eq_of_convexHull_eq_on hs convex_univ (fun x _ y _ => hd x y)
    (Set.subset_univ _) (Set.subset_univ _) he

end PseudoDiversity
end BryantTupper
