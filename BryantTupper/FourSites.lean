import BryantTupper.Diameter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.DeriveFintype

/-! # Equal planar hulls with unequal values on a four-site domain

The diversity is defined on `Site`. The map `point` realizes its pair metric
in the plane. The midpoint Z preserves the convex hull of X, Y, W but raises
the value from six to seven. The two sets `line` and `base` exhibit exactly
where the intersecting inequality fails. -/

namespace BryantTupper.FourSites
inductive Site | X | Y | Z | W
  deriving DecidableEq, Fintype
open Site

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
theorem zeros : ∀ A, value A = 0 ↔ A.card ≤ 1 := by decide

section Certificate
set_option maxHeartbeats 4000000

theorem table_mono : ∀ A B, A ⊆ B → value A ≤ value B := by decide

theorem table_overlap : ∀ A B : Finset Site, (A ∩ B).Nonempty →
    value (A ∪ B) ≤ value A + value B := by decide

theorem attained : ∀ A : Finset Site, A ≠ Finset.univ → A.Nonempty →
    ∃ x ∈ A, ∃ y ∈ A, value A = value {x,y} := by decide

end Certificate

noncomputable section

-- Match the classical equality used in D2 with the executable equality on Site.
private theorem concrete :
    (fun a b : Site => Classical.propDecidable (a = b)) = instDecidableEqSite :=
  Subsingleton.elim _ _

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

theorem separated : model.Separated := by
  intro A h
  apply (zeros A).mp
  exact Nat.cast_eq_zero.mp (show (value A : ℝ) = 0 from h)

/-! ## Realization of distances and diameters -/

private theorem pair_value (x y : Site) : model.pair x y = (value {x,y} : ℝ) := by
  unfold PseudoDiversity.pair
  rw [concrete]
  rfl

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def point : Site → Plane
  | X => !₂[0, 0]
  | Y => !₂[6, 0]
  | Z => !₂[3, 0]
  | W => !₂[3, 4]

theorem euclidean (x y : Site) : model.pair x y = dist (point x) (point y) := by
  rw [pair_value, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (Nat.cast_nonneg _)).mpr
  cases x <;> cases y <;> norm_num [point, Real.dist_eq, value] <;> simp +decide

theorem proper_diameter {A : Finset Site} (ha : A ≠ Finset.univ) :
    model.δ A = Metric.diam (point '' (A : Set Site)) := by
  apply le_antisymm
  · rcases A.eq_empty_or_nonempty with rfl | hn
    · rw [model.small _ (by simp)]
      exact Metric.diam_nonneg
    obtain ⟨x, hx, y, hy, he⟩ := attained A ha hn
    have eq : model.δ A = model.pair x y :=
      (congrArg (Nat.cast : ℕ → ℝ) he).trans (pair_value x y).symm
    rw [eq, euclidean]
    exact Metric.dist_le_diam_of_mem (A.finite_toSet.image point).isBounded
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  · apply Metric.diam_le_of_forall_dist_le (model.nonneg A)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← euclidean]
    exact model.pair_le A hx hy

/-! ## The failed inequality and the two equal hulls -/

def base : Finset Site := {X,Y,W}
def line : Finset Site := {X,Y,Z}

theorem values : model.δ base = 6 ∧ model.δ (insert Z base) = 7 := by
  change (value base : ℝ) = 6 ∧ (value (insert Z base) : ℝ) = 7
  exact_mod_cast (show value base = 6 ∧ value (insert Z base) = 7 by decide)

theorem not_submodular : ¬model.IntersectingSubmodular := by
  unfold PseudoDiversity.IntersectingSubmodular
  rw [concrete]
  intro hs
  have h := hs line base (by decide)
  have hn : value line + value base < value (line ∪ base) + value (line ∩ base) := by decide
  apply not_lt.mpr h
  change (value line : ℝ) + value base < value (line ∪ base) + (value (line ∩ base) : ℝ)
  exact_mod_cast hn

theorem midpoint : point Z = (1/2 : ℝ) • point X + (1/2 : ℝ) • point Y := by
  ext i
  fin_cases i <;> norm_num [point]

theorem equal_hulls :
    convexHull ℝ (point '' (↑(insert Z base) : Set Site)) =
    convexHull ℝ (point '' (base : Set Site)) := by
  rw [Finset.coe_insert, Set.image_insert_eq]
  apply Set.Subset.antisymm _ (convexHull_mono (Set.subset_insert _ _))
  apply convexHull_min _ (convex_convexHull _ _)
  refine Set.insert_subset_iff.mpr ⟨?_, subset_convexHull _ _⟩
  rw [midpoint]
  apply convex_convexHull ℝ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · exact subset_convexHull _ _ ⟨X, by decide, rfl⟩
  · exact subset_convexHull _ _ ⟨Y, by decide, rfl⟩

end
end BryantTupper.FourSites
