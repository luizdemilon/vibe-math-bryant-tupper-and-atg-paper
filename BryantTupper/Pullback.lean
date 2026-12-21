import BryantTupper.Overlap

noncomputable section
open scoped Classical
namespace BryantTupper.PseudoDiversity
variable {X Y : Type*} (D : PseudoDiversity X)

/-- Repeated labels are collapsed by image. No injectivity is required. -/
def pullback (f : Y → X) : PseudoDiversity Y where
  δ S := D.δ (S.image f)
  nonneg _ := D.nonneg _
  small _ h := D.small _ (Finset.card_image_le.trans h)
  bridge A B C hb := by
    simp only [Finset.image_union]
    exact D.bridge _ _ _ (hb.image f)

theorem pullback_pair (f : Y → X) (x y : Y) :
    (D.pullback f).pair x y = D.pair (f x) (f y) := by
  simp [pullback, pair]

theorem pullback_intersecting (h : D.IntersectingSubmodular) (f : Y → X) :
    (D.pullback f).IntersectingSubmodular := by
  intro A B hab
  have hi := Finset.image_inter_subset f A B
  have hu := h _ _ ((hab.image f).mono hi)
  simp only [pullback, Finset.image_union]
  exact (add_le_add le_rfl (D.mono hi)).trans hu

end BryantTupper.PseudoDiversity
