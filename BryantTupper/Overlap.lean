import BryantTupper

-- │ A converse to the overlap calculation in our formalization of §2. It is useful when the
-- │ available hypotheses about prices or tree lengths are easier to state on intersecting
-- │ sets.
noncomputable section
open scoped Classical
namespace BryantTupper.PseudoDiversity

variable {X : Type*}

-- │ To recover D2, replace the two outer sets by A ∪ B and B ∪ C. They necessarily intersect
-- │ because the bridge B is nonempty.
/-- To prove D2 it suffices to have monotonicity and subadditivity on overlaps. -/
theorem bridge_of_overlap {f : Finset X → ℝ} (hm : Monotone f)
    (hu : ∀ A B : Finset X, (A ∩ B).Nonempty → f (A ∪ B) ≤ f A + f B)
    (A B C : Finset X) (hb : B.Nonempty) : f (A ∪ C) ≤ f (A ∪ B) + f (B ∪ C) := by
  -- │ The entire bridge sits in the intersection. The proof needs no distinguished element
  -- │ of the ground type.
  have hi : B ⊆ (A ∪ B) ∩ (B ∪ C) :=
    Finset.subset_inter Finset.subset_union_right Finset.subset_union_left
  -- │ First enlarge A ∪ C to the union of those two sets by monotonicity. Then use the
  -- │ overlap bound. Its right side already has the two terms of D2.
  exact (hm (Finset.union_subset_union Finset.subset_union_left Finset.subset_union_right)).trans
    (hu _ _ (hb.mono hi))

-- │ This constructor accepts a stronger price law. Monotonicity is supplied explicitly here,
-- │ so using it to derive D2 does not invoke the conclusion circularly.
/-- A constructor suited to prices. The intersection term pays for D2. -/
def ofIntersecting (f : Finset X → ℝ) (hn : ∀ A, 0 ≤ f A)
    (he : f ∅ = 0) (ho : ∀ x, f {x} = 0) (hm : Monotone f)
    (hs : ∀ A B : Finset X, (A ∩ B).Nonempty →
      f (A ∪ B) + f (A ∩ B) ≤ f A + f B) : PseudoDiversity X where
  δ := f
  nonneg := hn
  -- │ Zero on the empty set and on singletons gives small. In the nonempty case the
  -- │ cardinality bound puts every element into the chosen singleton.
  small A h := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact he
    have sub : A ⊆ {x} := fun _ hy =>
      Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp h hy hx)
    exact le_antisymm ((hm sub).trans (ho x).le) (hn A)
  -- │ The intersection term is nonnegative. Dropping it gives precisely the overlap estimate
  -- │ consumed by the preceding lemma.
  bridge := bridge_of_overlap hm fun A B h =>
    (le_add_of_nonneg_right (hn (A ∩ B))).trans (hs A B h)

end BryantTupper.PseudoDiversity
