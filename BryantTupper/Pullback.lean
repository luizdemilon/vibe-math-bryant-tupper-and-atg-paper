import BryantTupper.Overlap

-- │ This transport step connects the finite-set laws of §2 to indexed data. It is part of
-- │ our reconstruction. The labels live in Y, while the original diversity lives in X.
noncomputable section
open scoped Classical
namespace BryantTupper.PseudoDiversity
variable {X Y : Type*} (D : PseudoDiversity X)

-- │ Charge the occupied sites f(S). Even a large set of labels can map to one site, so
-- │ separation need not survive.
/-- Repeated labels are collapsed by image. No injectivity is required. -/
def pullback (f : Y → X) : PseudoDiversity Y where
  δ S := D.δ (S.image f)
  nonneg _ := D.nonneg _
  -- │ An image cannot have more elements than its source. This is the direction needed for
  -- │ relaxed D1.
  small _ h := D.small _ (Finset.card_image_le.trans h)
  -- │ Images commute with unions, and an image of a nonempty bridge stays nonempty. Apply D2
  -- │ in X.
  bridge A B C hb := by
    simp only [Finset.image_union]
    exact D.bridge _ _ _ (hb.image f)

-- │ This identity supplies the pair calculation needed later for isometric charts.
theorem pullback_pair (f : Y → X) (x y : Y) :
    (D.pullback f).pair x y = D.pair (f x) (f y) := by
  simp [pullback, pair]

-- │ For a noninjective f, the image of an intersection can be smaller than the intersection
-- │ of the images. Replacing the inclusion by an equality would lose the collision case.
theorem pullback_intersecting (h : D.IntersectingSubmodular) (f : Y → X) :
    (D.pullback f).IntersectingSubmodular := by
  intro A B hab
  -- │ The smaller intersection still contains the image of any shared label. Apply the
  -- │ original inequality to the two image sets.
  have hi := Finset.image_inter_subset f A B
  have hu := h _ _ ((hab.image f).mono hi)
  simp only [pullback, Finset.image_union]
  -- │ Monotonicity lowers the intersection term on the left. This is the direction required
  -- │ for the pulled-back inequality.
  exact (add_le_add le_rfl (D.mono hi)).trans hu

end BryantTupper.PseudoDiversity
