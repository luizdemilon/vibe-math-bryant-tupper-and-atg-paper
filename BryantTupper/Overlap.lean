import BryantTupper

noncomputable section
open scoped Classical
namespace BryantTupper.PseudoDiversity

variable {X : Type*}

/-- To prove D2 it suffices to have monotonicity and subadditivity on overlaps. -/
theorem bridge_of_overlap {f : Finset X → ℝ} (hm : Monotone f)
    (hu : ∀ A B : Finset X, (A ∩ B).Nonempty → f (A ∪ B) ≤ f A + f B)
    (A B C : Finset X) (hb : B.Nonempty) : f (A ∪ C) ≤ f (A ∪ B) + f (B ∪ C) := by
  have hi : B ⊆ (A ∪ B) ∩ (B ∪ C) :=
    Finset.subset_inter Finset.subset_union_right Finset.subset_union_left
  exact (hm (Finset.union_subset_union Finset.subset_union_left Finset.subset_union_right)).trans
    (hu _ _ (hb.mono hi))

/-- A constructor suited to prices. The intersection term pays for D2. -/
def ofIntersecting (f : Finset X → ℝ) (hn : ∀ A, 0 ≤ f A)
    (he : f ∅ = 0) (ho : ∀ x, f {x} = 0) (hm : Monotone f)
    (hs : ∀ A B : Finset X, (A ∩ B).Nonempty →
      f (A ∪ B) + f (A ∩ B) ≤ f A + f B) : PseudoDiversity X where
  δ := f
  nonneg := hn
  small A h := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact he
    have sub : A ⊆ {x} := fun _ hy =>
      Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp h hy hx)
    exact le_antisymm ((hm sub).trans (ho x).le) (hn A)
  bridge := bridge_of_overlap hm fun A B h =>
    (le_add_of_nonneg_right (hn (A ∩ B))).trans (hs A B h)

end BryantTupper.PseudoDiversity
