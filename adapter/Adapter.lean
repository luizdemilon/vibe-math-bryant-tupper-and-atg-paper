import BryantTupper.Pullback
import OAI.LinearAlgebra.SpectralBooks.DiagonalMonotonicity
import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity

/-! This module imports the actual spectral price laws. It neither constructs
a price system nor identifies the resulting diversity with mean width. -/
noncomputable section
open scoped Classical
open BryantTupper
namespace OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices

variable {K : Type*} [Field K] {X : Type} [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- Use the existing monotonicity and intersecting inequality to discharge D2. -/
def asDiversity : PseudoDiversity X :=
  PseudoDiversity.ofIntersecting P.diagonal P.diagonal_nonneg P.diagonal_empty
    P.diagonal_singleton P.diagonal_mono (fun _ _ h => P.intersectingSubmodular h)

theorem asDiversity_intersecting : P.asDiversity.IntersectingSubmodular :=
  fun _ _ h => P.intersectingSubmodular h

theorem asDiversity_pair (x y : X) : P.asDiversity.pair x y = dist x y :=
  P.diagonal_pair x y

theorem asDiversity_separated : P.asDiversity.Separated := by
  intro S h
  refine Finset.card_le_one_iff.mpr fun {x y} hx hy => dist_eq_zero.mp ?_
  have hl := P.asDiversity.pair_le S hx hy
  rw [P.asDiversity_pair, h] at hl
  exact le_antisymm hl dist_nonneg

/-- An indexed binary diagonal with repeated placements uses the occupied sites. -/
theorem binary_price {I : Type} [Fintype I] [Nonempty I] (p : I → X) :
    P.price (SiteTensor.Raw.diagonal I K (Fin 2)) p =
      P.asDiversity.δ (Finset.univ.image p) :=
  P.price_binaryDiagonal_eq p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem diagonal_insert_chart {C : Set E} (hc : Convex ℝ C)
    {e : E → X} (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) :
    P.diagonal ((insert z S).image e) = P.diagonal (S.image e) := by
  apply (P.asDiversity.pullback e).insert_convexHull_on
    (P.asDiversity.pullback_intersecting P.asDiversity_intersecting e) hc _ S hS hSC hz
  intro x hx y hy
  rw [PseudoDiversity.pullback_pair, P.asDiversity_pair, he x hx y hy]

theorem diagonal_equal_hulls_chart {C : Set E} (hc : Convex ℝ C)
    {e : E → X} (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    {S T : Finset E} (hSC : (S : Set E) ⊆ C) (hTC : (T : Set E) ⊆ C)
    (h : convexHull ℝ (S : Set E) = convexHull ℝ (T : Set E)) :
    P.diagonal (S.image e) = P.diagonal (T.image e) := by
  apply (P.asDiversity.pullback e).eq_of_convexHull_eq_on
    (P.asDiversity.pullback_intersecting P.asDiversity_intersecting e) hc _ hSC hTC h
  intro x hx y hy
  rw [PseudoDiversity.pullback_pair, P.asDiversity_pair, he x hx y hy]

end OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices
