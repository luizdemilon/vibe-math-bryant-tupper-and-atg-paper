import BryantTupper.Diameter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.DeriveFintype

/-! # Equal planar hulls with unequal values on a four-site domain

The diversity is defined on `Site`. The map `point` realizes its pair metric
in the plane. The midpoint Z preserves the convex hull of X, Y, W but raises
the value from six to seven. The two sets `line` and `base` exhibit exactly
where the intersecting inequality fails. -/

-- │ This example was devised for the reconstruction. It tests whether one can omit
-- │ intersecting submodularity in an argument about the images of finite configurations.
namespace BryantTupper.FourSites
-- │ The ground type has exactly four elements. The map into the plane comes later. A
-- │ diversity evaluated on Site has no value at an arbitrary fifth point of the plane.
inductive Site | X | Y | Z | W
  deriving DecidableEq, Fintype
open Site

-- │ On each proper set we intend to charge the longest occupied pair. The exceptional value
-- │ 7 on all four sites exceeds the distance 6 between X and Y.
/-- Integral table in checks.py, expressed by the longest pair present
except at the full set. -/
def value (A : Finset Site) : ℕ :=
  if X ∈ A ∧ Y ∈ A ∧ Z ∈ A ∧ W ∈ A then 7
  else if X ∈ A ∧ Y ∈ A then 6
  else if W ∈ A ∧ (X ∈ A ∨ Y ∈ A) then 5
  else if W ∈ A ∧ Z ∈ A then 4
  else if Z ∈ A ∧ (X ∈ A ∨ Y ∈ A) then 3
  else 0

/-! ## Finite certificate

Monotonicity and the overlap inequality suffice for every nonempty bridge.
All four table facts are checked by reduction in the kernel. -/
-- │ There are 16 finite subsets. Lean reduces the finite zero test, including the converse
-- │ needed for strict D1.
theorem zeros : ∀ A, value A = 0 ↔ A.card ≤ 1 := by decide

section Certificate
-- │ The larger heartbeat budget allows reduction of the finite tables. The proof terms below
-- │ still pass through the kernel.
set_option maxHeartbeats 4000000

-- │ A monotonicity check and an overlap check on pairs of sets suffice. The general overlap
-- │ lemma then proves D2 for every nonempty bridge.
theorem table_mono : ∀ A B, A ⊆ B → value A ≤ value B := by decide

theorem table_overlap : ∀ A B : Finset Site, (A ∩ B).Nonempty →
    value (A ∪ B) ≤ value A + value B := by decide

-- │ Record a pair attaining the value of each nonempty proper set. On a singleton this can
-- │ be the same point twice. The full set is deliberately excluded.
theorem attained : ∀ A : Finset Site, A ≠ Finset.univ → A.Nonempty →
    ∃ x ∈ A, ∃ y ∈ A, value A = value {x,y} := by decide

end Certificate

noncomputable section

-- │ The executable table uses decidable equality on four constructors. The abstract lemmas
-- │ use classical equality. Proof irrelevance allows their decisions to be identified.
-- Match the classical equality used in D2 with the executable equality on Site.
private theorem concrete :
    (fun a b : Site => Classical.propDecidable (a = b)) = instDecidableEqSite :=
  Subsingleton.elim _ _

-- │ Cast natural costs to real values and use the overlap constructor. This turns the finite
-- │ checks into a diversity with the same laws as the abstract development.
def model : PseudoDiversity Site where
  δ A := value A
  nonneg _ := Nat.cast_nonneg _
  small A h := by rw [(zeros A).mpr h, Nat.cast_zero]
  bridge := PseudoDiversity.bridge_of_overlap
    (fun A B h => Nat.cast_le.mpr (table_mono A B h))
    (by
      rw [concrete]
      intro A B h
      exact_mod_cast table_overlap A B h)

-- │ Casting preserves zero. The finite zero test therefore gives separation as well.
theorem separated : model.Separated := by
  intro A h
  apply (zeros A).mp
  exact Nat.cast_eq_zero.mp (show (value A : ℝ) = 0 from h)

/-! ## Realization of distances and diameters -/

private theorem pair_value (x y : Site) : model.pair x y = (value {x,y} : ℝ) := by
  unfold PseudoDiversity.pair
  rw [concrete]
  rfl

-- │ Only the distance comparison takes place in the Euclidean plane. All finite-set values
-- │ above remain on Site.
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def point : Site → Plane
  | X => !₂[0, 0]
  | Y => !₂[6, 0]
  | Z => !₂[3, 0]
  | W => !₂[3, 4]

-- │ Expand the two coordinate differences, square the claimed nonnegative length and check
-- │ each of the sixteen ordered pairs.
theorem euclidean (x y : Site) : model.pair x y = dist (point x) (point y) := by
  rw [pair_value, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (Nat.cast_nonneg _)).mpr
  cases x <;> cases y <;> norm_num [point, Real.dist_eq, value] <;> simp +decide

-- │ For a proper subset, the pair isometry identifies the two diameters. Theorem 4 supplies
-- │ one inequality. The finite attainment certificate supplies the other.
theorem proper_diameter {A : Finset Site} (ha : A ≠ Finset.univ) :
    model.δ A = Metric.diam (point '' (A : Set Site)) := by
  letI := model.toPseudoMetricSpace
  have hi : Isometry point := Isometry.of_dist_eq fun x y => (euclidean x y).symm
  rw [hi.diam_image]
  apply le_antisymm _ (model.diam_le A)
  rcases A.eq_empty_or_nonempty with rfl | hn
  · rw [model.small _ (by simp)]
    exact Metric.diam_nonneg
  obtain ⟨x, hx, y, hy, he⟩ := attained A ha hn
  exact ((congrArg (Nat.cast : ℕ → ℝ) he).trans (pair_value x y).symm).le.trans
    (model.pair_le_diam A hx hy)

/-! ## The failed inequality and the two equal hulls -/

-- │ The two sets share X and Y. Their union is the full set. Their intersection has value 6.
def base : Finset Site := {X,Y,W}
def line : Finset Site := {X,Y,Z}

theorem values : model.δ base = 6 ∧ model.δ (insert Z base) = 7 := by
  change (value base : ℝ) = 6 ∧ (value (insert Z base) : ℝ) = 7
  exact_mod_cast (show value base = 6 ∧ value (insert Z base) = 7 by decide)

-- │ The intersecting inequality would require 7 + 6 ≤ 6 + 6. Its failure occurs even though
-- │ every instance of D2 passed.
theorem not_submodular : ¬model.IntersectingSubmodular := by
  unfold PseudoDiversity.IntersectingSubmodular
  rw [concrete]
  intro hs
  have h := hs line base (by decide)
  have hn : value line + value base < value (line ∪ base) + value (line ∩ base) := by decide
  apply not_lt.mpr h
  change (value line : ℝ) + value base < value (line ∪ base) + (value (line ∩ base) : ℝ)
  exact_mod_cast hn

-- │ The coordinates make Z the midpoint of X and Y, so the extra point lies in the old
-- │ planar hull.
theorem midpoint : point Z = (1/2 : ℝ) • point X + (1/2 : ℝ) • point Y := by
  ext i
  fin_cases i <;> norm_num [point]

-- │ One inclusion is monotonicity of the hull. For the reverse inclusion, check that every
-- │ generator of the larger set lies in the smaller hull.
theorem equal_hulls :
    convexHull ℝ (point '' (↑(insert Z base) : Set Site)) =
    convexHull ℝ (point '' (base : Set Site)) := by
  rw [Finset.coe_insert, Set.image_insert_eq]
  apply Set.Subset.antisymm _ (convexHull_mono (Set.subset_insert _ _))
  apply convexHull_min _ (convex_convexHull _ _)
  refine Set.insert_subset_iff.mpr ⟨?_, subset_convexHull _ _⟩
  -- │ Only Z remains. Its midpoint expression finishes the proof. Equal image hulls coexist
  -- │ with costs 6 and 7. This does not settle the question for a diversity defined on the
  -- │ entire plane.
  rw [midpoint]
  apply convex_convexHull ℝ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · exact subset_convexHull _ _ ⟨X, by decide, rfl⟩
  · exact subset_convexHull _ _ ⟨Y, by decide, rfl⟩

end
end BryantTupper.FourSites
