import BryantTupper

/-! Finite weighted trees by successive leaf attachment.
The vertex set and total weight are indices. An attachment adds exactly one
fresh vertex, so it cannot create a cycle. The empty tree is permitted. -/
-- │ The paper's Theorem 3 treats weighted hypergraphs. This file proves the tree estimate
-- │ needed for Theorem 4 directly, using one edge at a time.
-- │ https://arxiv.org/pdf/1312.5408#page=6
noncomputable section
open scoped Classical
namespace BryantTupper

variable {X : Type*}

-- │ Our representation records the vertices and the total weight in the type. The root pays
-- │ nothing. A fresh leaf prevents a cycle and adds exactly one charge.
/-- The edge from parent x to new leaf y costs w x y. -/
inductive Tree (w : X → X → ℝ) : Finset X → ℝ → Prop
  | empty : Tree w ∅ 0
  | root (x : X) : Tree w {x} 0
  | grow {V : Finset X} {a : ℝ} (t : Tree w V a)
      {x y : X} (hx : x ∈ V) (hy : y ∉ V) : Tree w (insert y V) (a + w x y)

namespace PseudoDiversity

-- │ The terminals S can be a proper subset of the vertices V. The weight of an edge may
-- │ exceed the induced pair distance. These two freedoms make the estimate useful for every
-- │ Steiner competitor.
/-- Any edge weights dominating the induced distances bound the diversity
of all terminals covered by the tree. -/
theorem le_tree (D : PseudoDiversity X) {w : X → X → ℝ}
    (hw : ∀ x y, D.pair x y ≤ w x y)
    {S V : Finset X} {a : ℝ} (h : S ⊆ V) (t : Tree w V a) : D.δ S ≤ a := by
  -- │ First enlarge the terminal set to all vertices by monotonicity. This removes S from
  -- │ the induction.
  apply (D.mono h).trans
  clear h
  -- │ An empty tree or a root alone costs zero, which agrees with relaxed D1.
  induction t with
  | empty => exact (D.small _ (by simp)).le
  | root x => exact (D.one x).le
  -- │ Suppose the last edge attaches y to x. The old vertex set intersects the pair {x,y} at
  -- │ x.
  | @grow V a _ x y hx _ ih =>
    calc
      D.δ (insert y V) ≤ D.δ (V ∪ {x,y}) :=
        D.mono (Finset.insert_subset_iff.mpr ⟨by simp, Finset.subset_union_left⟩)
      -- │ Apply overlap subadditivity, which was proved from D2. The induction hypothesis
      -- │ pays for the old vertices and the edge hypothesis pays for the new pair.
      _ ≤ D.δ V + D.pair x y := D.overlap V {x,y} x hx (by simp)
      _ ≤ a + w x y := add_le_add ih (hw x y)

-- │ For the final bound in Theorem 4 we use a star instead of ordering the points along a
-- │ path. Here S is the set of leaves, with the center r kept separate.
/-- An explicit star, used for the cardinality estimate and existence. -/
theorem star (D : PseudoDiversity X) (r : X) (S : Finset X) (hr : r ∉ S)
    {M : ℝ} (h : ∀ y ∈ S, D.pair r y ≤ M) :
    ∃ a, Tree D.pair (insert r S) a ∧ a ≤ (S.card : ℝ) * M := by
  -- │ Induct on the leaves. At each step the smaller star still satisfies the same edge
  -- │ bound M.
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Tree.root r, by simp⟩
  | @insert y S hy ih =>
    obtain ⟨a, t, ha⟩ := ih (fun hr' => hr (Finset.mem_insert_of_mem hr'))
      (fun z hz => h z (Finset.mem_insert_of_mem hz))
    -- │ The next leaf is distinct from the center and absent from the smaller leaf set. Both
    -- │ facts are required by grow.
    have hne : y ≠ r := by rintro rfl; exact hr (Finset.mem_insert_self _ _)
    have hcard : (insert y S).card = S.card + 1 := by
      simp [hy]
    rw [Finset.insert_comm r y, hcard, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    -- │ One new leaf costs at most M. This gives the product of the number of leaves and the
    -- │ common bound.
    exact ⟨_, t.grow (Finset.mem_insert_self r S) (y := y) (by simp [hy, hne]),
      add_le_add ha (h y (Finset.mem_insert_self _ _))⟩

end PseudoDiversity
end BryantTupper
