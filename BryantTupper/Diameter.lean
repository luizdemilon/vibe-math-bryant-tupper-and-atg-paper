import BryantTupper.Overlap
import Mathlib.Topology.MetricSpace.Bounded

/-! # The diameter bound

On a pseudometric space, diameter satisfies D2 by gluing at a common
point. Applied to the pair distances of a diversity, this gives the
lower bound in Bryant and Tupper, Theorem 4. -/

-- │ The paper's first example in §2.1, p. 4, measures the largest distance between two
-- │ members. Mathlib's diameter also handles the empty set.
-- │ https://arxiv.org/pdf/1312.5408#page=4
noncomputable section
open scoped Classical
namespace BryantTupper

-- │ Start from a pseudometric. The construction works even when distinct points have
-- │ distance zero.
/-- Diameter diversity, with zero for the empty set, on any pseudometric space. -/
def diameter (X : Type*) [PseudoMetricSpace X] : PseudoDiversity X where
  δ A := Metric.diam (A : Set X)
  nonneg _ := Metric.diam_nonneg
  -- │ A finite set with at most one member has zero diameter. This is the small-set clause
  -- │ in D1.
  small _ h := Metric.diam_subsingleton (fun _ hx _ hy => Finset.card_le_one_iff.mp h hx hy)
  -- │ Use the overlap form of D2. Finite subsets are bounded, which justifies monotonicity
  -- │ for mathlib's real-valued diameter.
  bridge := PseudoDiversity.bridge_of_overlap
    (fun _ B h => Metric.diam_mono (Finset.coe_subset.mpr h) B.finite_toSet.isBounded)
    (by
      intro A B h
      rw [Finset.coe_union]
      -- │ The common point joins the two parts. A cross distance is at most the distance to
      -- │ that point plus the distance from it.
      exact Metric.diam_union' (by rwa [← Finset.coe_inter, Finset.coe_nonempty]))

variable {X : Type*}

-- │ On a pair, the largest distance is the given distance. Thus this construction recovers
-- │ the starting pseudometric.
theorem diameter_pair [PseudoMetricSpace X] (x y : X) :
    (diameter X).pair x y = dist x y := by
  simp [diameter, PseudoDiversity.pair, Metric.diam_pair]

-- │ In a metric space, zero diameter forces any two members to agree. This recovers the
-- │ converse direction of strict D1.
theorem diameter_separated [MetricSpace X] : (diameter X).Separated := by
  intro A h
  refine Finset.card_le_one_iff.mpr fun {x y} hx hy => dist_le_zero.mp ?_
  simpa only [diameter_pair, h] using (diameter X).pair_le A hx hy

namespace PseudoDiversity

-- │ Reverse the perspective for Theorem 4. Begin with D and use the pseudometric it induces.
-- │ Keep this choice local to avoid changing unrelated distances.
/-- The diameter in the induced pseudometric. No instance escapes this definition. -/
def diam (D : PseudoDiversity X) (S : Finset X) : ℝ :=
  let _ := D.toPseudoMetricSpace
  (diameter X).δ S

-- │ Theorem 4, first inequality. Each pair in S costs at most δ(S). Taking the diameter
-- │ yields the same upper bound, even if S is empty. https://arxiv.org/pdf/1312.5408#page=6
theorem diam_le (D : PseudoDiversity X) (S : Finset X) : D.diam S ≤ D.δ S := by
  let _ := D.toPseudoMetricSpace
  exact Metric.diam_le_of_forall_dist_le (s := (S : Set X)) (D.nonneg S)
    (fun _ hx _ hy => D.pair_le S hx hy)

-- │ The converse comparison for an individual pair will bound each edge of a star by a
-- │ single diameter.
theorem pair_le_diam (D : PseudoDiversity X) (S : Finset X) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : D.pair x y ≤ D.diam S := by
  let _ := D.toPseudoMetricSpace
  exact Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy

end PseudoDiversity
end BryantTupper
