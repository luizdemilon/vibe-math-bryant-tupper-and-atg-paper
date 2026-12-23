import BryantTupper.Pullback
import OAI.LinearAlgebra.SpectralBooks.DiagonalMonotonicity
import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity

/-! This module imports the actual spectral price laws. It neither constructs
a price system nor identifies the resulting diversity with mean width. -/
-- │ This file uses the separate Lean toolchain pinned to the inspected OpenAI revision. Its
-- │ input is a spectral price system P. The conclusion concerns its finite diagonal prices.
noncomputable section
open scoped Classical
open BryantTupper
namespace OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices

variable {K : Type*} [Field K] {X : Type} [MetricSpace X] (P : SpectralPlacementPrices K X)

-- │ Use the existing diagonal nonnegativity, small-set values, monotonicity and intersecting
-- │ inequality to construct the object of §2. The constructor derives D2. This step assumes
-- │ no hull law.
/-- Use the existing monotonicity and intersecting inequality to discharge D2. -/
def asDiversity : PseudoDiversity X :=
  PseudoDiversity.ofIntersecting P.diagonal P.diagonal_nonneg P.diagonal_empty
    P.diagonal_singleton P.diagonal_mono (fun _ _ h => P.intersectingSubmodular h)

-- │ Keep the stronger intersection estimate available. Once the diversity has been built, D2
-- │ alone would give only the overlap bound.
theorem asDiversity_intersecting : P.asDiversity.IntersectingSubmodular :=
  fun _ _ h => P.intersectingSubmodular h

-- │ The existing diagonal pair theorem supplies the metric agreement that the abstract hull
-- │ result requires.
theorem asDiversity_pair (x y : X) : P.asDiversity.pair x y = dist x y :=
  P.diagonal_pair x y

-- │ If a diagonal has value zero, monotonicity forces each occupied pair to have value zero.
-- │ The ambient metric then identifies the two sites.
theorem asDiversity_separated : P.asDiversity.Separated := by
  intro S h
  refine Finset.card_le_one_iff.mpr fun {x y} hx hy => dist_eq_zero.mp ?_
  have hl := P.asDiversity.pair_le S hx hy
  rw [P.asDiversity_pair, h] at hl
  exact le_antisymm hl dist_nonneg
-- │ A binary diagonal records the image of its index set. Several indices may occupy one
-- │ site, so taking the finite image matters here.

/-- An indexed binary diagonal with repeated placements uses the occupied sites. -/
theorem binary_price {I : Type} [Fintype I] [Nonempty I] (p : I → X) :
    P.price (SiteTensor.Raw.diagonal I K (Fin 2)) p =
      P.asDiversity.δ (Finset.univ.image p) :=
  P.price_binaryDiagonal_eq p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- │ A chart can preserve distances only on C. Pull the diagonal diversity back along e and
-- │ apply the patch theorem on C.
theorem diagonal_insert_chart {C : Set E} (hc : Convex ℝ C)
    {e : E → X} (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) :
    P.diagonal ((insert z S).image e) = P.diagonal (S.image e) := by
  -- │ The finite-set proof enters here. The intersecting inequality survives pullback, and
  -- │ the hypothesis he supplies the pair agreement on the patch.
  apply (P.asDiversity.pullback e).insert_convexHull_on
    (P.asDiversity.pullback_intersecting P.asDiversity_intersecting e) hc _ S hS hSC hz
  intro x hx y hy
  -- │ This calculation has three steps. Compute the pulled-back pair, replace the diagonal
  -- │ pair by its distance, then use the chart isometry.
  rw [PseudoDiversity.pullback_pair, P.asDiversity_pair, he x hx y hy]

-- │ For two configurations use mutual hull containment. No convex hull operation on the
-- │ spectral space X is required.
theorem diagonal_equal_hulls_chart {C : Set E} (hc : Convex ℝ C)
    {e : E → X} (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    {S T : Finset E} (hSC : (S : Set E) ⊆ C) (hTC : (T : Set E) ⊆ C)
    (h : convexHull ℝ (S : Set E) = convexHull ℝ (T : Set E)) :
    P.diagonal (S.image e) = P.diagonal (T.image e) := by
  -- │ Both original sets must lie in the chart patch. The conclusion concerns diagonal
  -- │ values on their images. It leaves the spectral extension and arithmetic comparison to
  -- │ separate arguments.
  apply (P.asDiversity.pullback e).eq_of_convexHull_eq_on
    (P.asDiversity.pullback_intersecting P.asDiversity_intersecting e) hc _ hSC hTC h
  intro x hx y hy
  rw [PseudoDiversity.pullback_pair, P.asDiversity_pair, he x hx y hy]

end OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices
