import BryantTupper.Diameter
import BryantTupper.Tree
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-! # Steiner length

Trees may use any finite set of extra vertices in `X`, even when `X` is
infinite. A star supplies a finite upper bound. The tree inequality gives
a uniform lower bound. To check D2, merge two trees and take the infimum
over their costs. None of these arguments requires a minimizing tree. -/
noncomputable section
-- │ Compare §2.1, example 5, with Theorem 4 on p. 6. The paper speaks of a minimum. We prove
-- │ the comparison for an infimum, without assuming an optimal tree exists.
-- │ https://arxiv.org/pdf/1312.5408#page=6
open scoped Classical
namespace BryantTupper.PseudoDiversity
variable {X : Type*} (D : PseudoDiversity X)

-- │ The inclusion S ⊆ V allows extra vertices. Each is a point of the same X. A realization
-- │ of X in a larger space does not make other points of that space eligible.
/-- Costs of all trees covering S, with edge weights given by the induced distance. -/
def costs (S : Finset X) : Set ℝ := {a | ∃ V, S ⊆ V ∧ Tree D.pair V a}

-- │ The costs form a set of real numbers. To use its infimum as a genuine lower envelope we
-- │ must exhibit a competitor and a lower bound.
def steiner (S : Finset X) : ℝ := sInf (D.costs S)

-- │ Choose one terminal r as center and remove it from the leaves. Each edge of the star
-- │ costs at most the diameter of S.
theorem star_cost (S : Finset X) :
    ∃ a ∈ D.costs S, a ≤ ((S.card - 1 : ℕ) : ℝ) * D.diam S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  -- │ The empty set needs its own competitor. For a nonempty set, erasing r leaves |S| − 1
  -- │ elements. The subtraction takes place in ℕ.
  · exact ⟨0, ⟨∅, Finset.Subset.refl _, Tree.empty⟩, by simp⟩
  obtain ⟨a, t, ha⟩ := D.star r (S.erase r) (by simp)
    (fun _ hy => D.pair_le_diam S hr (Finset.mem_of_mem_erase hy))
  rw [Finset.insert_erase hr] at t
  rw [Finset.card_erase_of_mem hr] at ha
  exact ⟨a, ⟨S, Finset.Subset.refl _, t⟩, ha⟩

-- │ The star has a second role. It proves the set of costs is nonempty, including for a
-- │ singleton.
theorem costs_nonempty (S : Finset X) : (D.costs S).Nonempty :=
  let ⟨a, ha, _⟩ := D.star_cost S
  ⟨a, ha⟩

-- │ For any covering tree, apply the weighted-tree estimate with edge costs equal to induced
-- │ distances. The old diversity value bounds all costs from below.
theorem le_cost (S : Finset X) {a : ℝ} (ha : a ∈ D.costs S) : D.δ S ≤ a := by
  obtain ⟨_, h, t⟩ := ha
  exact D.le_tree (fun _ _ => le_rfl) h t

private theorem costs_bddBelow (S : Finset X) : BddBelow (D.costs S) :=
  ⟨D.δ S, fun _ => D.le_cost S⟩

-- │ Keep the two directions distinct. A specific competitor bounds the infimum from above.
-- │ This step uses boundedness below.
theorem steiner_le_cost (S : Finset X) {a : ℝ} (ha : a ∈ D.costs S) : D.steiner S ≤ a :=
  csInf_le (D.costs_bddBelow S) ha

-- │ Theorem 4, middle inequality. A bound valid for every competitor passes to the infimum.
-- │ This step uses nonemptiness.
theorem le_steiner (S : Finset X) : D.δ S ≤ D.steiner S :=
  le_csInf (D.costs_nonempty S) (fun _ => D.le_cost S)

-- │ Theorem 4, last inequality. The star is one admissible competitor. It need not minimize
-- │ cost.
theorem steiner_le_card (S : Finset X) :
    D.steiner S ≤ ((S.card - 1 : ℕ) : ℝ) * D.diam S :=
  let ⟨_, ha, h⟩ := D.star_cost S
  (D.steiner_le_cost S ha).trans h

-- │ The three comparisons now follow from the diameter, tree and star estimates. None of
-- │ them required separation.
/-- All three comparisons in Bryant and Tupper, Theorem 4. -/
theorem theorem_four (S : Finset X) :
    D.diam S ≤ D.δ S ∧ D.δ S ≤ D.steiner S ∧
      D.steiner S ≤ ((S.card - 1 : ℕ) : ℝ) * D.diam S :=
  ⟨D.diam_le S, D.le_steiner S, D.steiner_le_card S⟩

-- │ It remains to show that the infimum itself defines a diversity. If S ⊆ T, every
-- │ competitor for T also covers S. This reverses inclusion on the sets of costs.
theorem steiner_mono : Monotone D.steiner := by
  intro S T h
  apply csInf_le_csInf (D.costs_bddBelow S) (D.costs_nonempty T)
  rintro a ⟨V, hV, t⟩
  exact ⟨V, h.trans hV, t⟩

-- │ When joining two trees a proposed leaf may already be present. Skipping that edge
-- │ preserves coverage and can only reduce the charge.
-- If the new vertex already belongs to the tree, skip the edge.
private theorem attach {V : Finset X} {a : ℝ} (t : Tree D.pair V a)
    {x y : X} (hx : x ∈ V) :
    ∃ c, Tree D.pair (insert y V) c ∧ c ≤ a + D.pair x y := by
  by_cases hy : y ∈ V
  · rw [Finset.insert_eq_of_mem hy]
    exact ⟨a, t, le_add_of_nonneg_right (D.pair_nonneg _ _)⟩
  exact ⟨_, t.grow hx hy, le_rfl⟩

-- │ To combine competitors, choose a common vertex z. Induct on the construction of the
-- │ second tree while allowing the first tree and z to change.
/-- Split at a chosen common point. If it is the new leaf, attach its
parent to the first tree before the induction. Otherwise add the leaf last. -/
theorem merge {U V : Finset X} {a b : ℝ} (t : Tree D.pair U a)
    (s : Tree D.pair V b) (h : (U ∩ V).Nonempty) :
    ∃ c, Tree D.pair (U ∪ V) c ∧ c ≤ a + b := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨hu, hv⟩ := Finset.mem_inter.mp hz
  clear hz
  induction s generalizing U a z with
  -- │ The empty case contradicts the common vertex. If the second tree is a root alone, that
  -- │ root is already in the first tree.
  | empty => simp at hv
  | root x =>
    obtain rfl := Finset.mem_singleton.mp hv
    rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hu)]
    exact ⟨a, t, by simp⟩
  -- │ The new leaf y may be the only common vertex. Deleting it too soon would lose the
  -- │ hypothesis needed for the induction.
  | @grow V b s x y hx hy ih =>
    rcases Finset.mem_insert.mp hv with rfl | hz
    -- │ If y is the common vertex, attach its parent x to the first tree. The smaller second
    -- │ tree now meets the first one at x.
    · obtain ⟨d, td, hd⟩ := D.attach (y := x) t hu
      obtain ⟨c, tc, hc⟩ := ih td x (Finset.mem_insert_self _ _) hx
      -- │ We traversed the edge in reverse. Symmetry of the induced distance gives the
      -- │ original edge charge.
      rw [D.pair_symm] at hd
      rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right U hx)] at tc
      rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left V hu)]
      exact ⟨c, tc, by linarith⟩
    -- │ Otherwise z survives the deletion. Join the smaller trees first, then attach y. In
    -- │ either case the total cost is at most a + b.
    · obtain ⟨d, td, hd⟩ := ih t z hu hz
      obtain ⟨c, tc, hc⟩ := D.attach (y := y) td (Finset.mem_union_right U hx)
      rw [Finset.union_insert]
      exact ⟨c, tc, by linarith⟩

-- │ Lift this construction to infima. The two trees are chosen independently, so the
-- │ possible sums form the pointwise sum of the two sets of costs.
open scoped Pointwise in
theorem steiner_overlap (A B : Finset X) (h : (A ∩ B).Nonempty) :
    D.steiner (A ∪ B) ≤ D.steiner A + D.steiner B := by
  -- The independent choices of trees give the pointwise sum of the two cost sets.
  unfold steiner
  -- │ The infimum of sums equals the sum of infima under the nonemptiness and boundedness
  -- │ hypotheses already established.
  rw [← csInf_add (D.costs_nonempty A) (D.costs_bddBelow A)
    (D.costs_nonempty B) (D.costs_bddBelow B)]
  apply le_csInf ((D.costs_nonempty A).add (D.costs_nonempty B))
  rintro _ ⟨a, ⟨U, ha, ta⟩, b, ⟨V, hb, tb⟩, rfl⟩
  -- │ A terminal in both sets is also a vertex in both competitors. The merge lemma gives a
  -- │ competitor for the union with no larger cost than their sum.
  obtain ⟨c, tc, hc⟩ := D.merge ta tb (h.mono (Finset.inter_subset_inter ha hb))
  exact (D.steiner_le_cost _ ⟨_, Finset.union_subset_union ha hb, tc⟩).trans hc

-- │ Package the laws. Nonnegativity comes from the lower bound by δ. The cardinality
-- │ estimate gives zero on the empty set and singletons. Overlap and monotonicity supply D2.
def steinerDiversity : PseudoDiversity X where
  δ := D.steiner
  nonneg S := (D.nonneg S).trans (D.le_steiner S)
  small S h := by
    refine le_antisymm ((D.steiner_le_card S).trans ?_) ((D.nonneg S).trans (D.le_steiner S))
    simp [Nat.sub_eq_zero_of_le h]
  bridge := bridge_of_overlap D.steiner_mono D.steiner_overlap

-- │ The Steiner construction preserves the original pair distances. The lower bound holds
-- │ for all finite sets. For the upper bound take the one-edge tree, skipping the edge if x
-- │ = y.
theorem steiner_pair (x y : X) : D.steinerDiversity.pair x y = D.pair x y := by
  apply le_antisymm _ (D.le_steiner {x,y})
  obtain ⟨a, ta, ha⟩ := D.attach (y := y) (Tree.root x) (Finset.mem_singleton_self _)
  rw [zero_add] at ha
  exact (D.steiner_le_cost _ ⟨_, (Finset.pair_comm x y).le, ta⟩).trans ha

end BryantTupper.PseudoDiversity
