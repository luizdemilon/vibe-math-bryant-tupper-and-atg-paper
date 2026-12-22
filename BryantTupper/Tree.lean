import BryantTupper

/-! Finite weighted trees by successive leaf attachment.
The vertex set and total weight are indices. An attachment adds exactly one
fresh vertex, so it cannot create a cycle. The empty tree is permitted. -/
noncomputable section
open scoped Classical
namespace BryantTupper

variable {X : Type*}

/-- The edge from parent x to new leaf y costs w x y. -/
inductive Tree (w : X → X → ℝ) : Finset X → ℝ → Prop
  | empty : Tree w ∅ 0
  | root (x : X) : Tree w {x} 0
  | grow {V : Finset X} {a : ℝ} (t : Tree w V a)
      {x y : X} (hx : x ∈ V) (hy : y ∉ V) : Tree w (insert y V) (a + w x y)

namespace PseudoDiversity

/-- Any edge weights dominating the induced distances bound the diversity
of all terminals covered by the tree. -/
theorem le_tree (D : PseudoDiversity X) {w : X → X → ℝ}
    (hw : ∀ x y, D.pair x y ≤ w x y)
    {S V : Finset X} {a : ℝ} (h : S ⊆ V) (t : Tree w V a) : D.δ S ≤ a := by
  apply (D.mono h).trans
  clear h
  induction t with
  | empty => exact (D.small _ (by simp)).le
  | root x => exact (D.one x).le
  | @grow V a _ x y hx _ ih =>
    calc
      D.δ (insert y V) ≤ D.δ (V ∪ {x,y}) :=
        D.mono (Finset.insert_subset_iff.mpr ⟨by simp, Finset.subset_union_left⟩)
      _ ≤ D.δ V + D.pair x y := D.overlap V {x,y} x hx (by simp)
      _ ≤ a + w x y := add_le_add ih (hw x y)

/-- An explicit star, used for the cardinality estimate and existence. -/
theorem star (D : PseudoDiversity X) (r : X) (S : Finset X) (hr : r ∉ S)
    {M : ℝ} (h : ∀ y ∈ S, D.pair r y ≤ M) :
    ∃ a, Tree D.pair (insert r S) a ∧ a ≤ (S.card : ℝ) * M := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Tree.root r, by simp⟩
  | @insert y S hy ih =>
    obtain ⟨a, t, ha⟩ := ih (fun hr' => hr (Finset.mem_insert_of_mem hr'))
      (fun z hz => h z (Finset.mem_insert_of_mem hz))
    have hne : y ≠ r := by rintro rfl; exact hr (Finset.mem_insert_self _ _)
    have hcard : (insert y S).card = S.card + 1 := by
      simp [hy]
    rw [Finset.insert_comm r y, hcard, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    exact ⟨_, t.grow (Finset.mem_insert_self r S) (y := y) (by simp [hy, hne]),
      add_le_add ha (h y (Finset.mem_insert_self _ _))⟩

end PseudoDiversity
end BryantTupper
