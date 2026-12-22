import BryantTupper.Diameter
import BryantTupper.Tree
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-! # Steiner length

Trees may use any finite set of extra vertices in `X`, even when `X` is
infinite. A star supplies a finite upper bound. The tree inequality gives
a uniform lower bound. To check D2, merge two trees and take the infimum
over their costs. None of these arguments requires a minimizing tree. -/
noncomputable section
open scoped Classical
namespace BryantTupper.PseudoDiversity
variable {X : Type*} (D : PseudoDiversity X)

/-- Costs of all trees covering S, with edge weights given by the induced distance. -/
def costs (S : Finset X) : Set ℝ := {a | ∃ V, S ⊆ V ∧ Tree D.pair V a}

def steiner (S : Finset X) : ℝ := sInf (D.costs S)

theorem star_cost (S : Finset X) :
    ∃ a ∈ D.costs S, a ≤ ((S.card - 1 : ℕ) : ℝ) * D.diam S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact ⟨0, ⟨∅, Finset.Subset.refl _, Tree.empty⟩, by simp⟩
  obtain ⟨a, t, ha⟩ := D.star r (S.erase r) (by simp)
    (fun _ hy => D.pair_le_diam S hr (Finset.mem_of_mem_erase hy))
  rw [Finset.insert_erase hr] at t
  rw [Finset.card_erase_of_mem hr] at ha
  exact ⟨a, ⟨S, Finset.Subset.refl _, t⟩, ha⟩

theorem costs_nonempty (S : Finset X) : (D.costs S).Nonempty :=
  let ⟨a, ha, _⟩ := D.star_cost S
  ⟨a, ha⟩

theorem le_cost (S : Finset X) {a : ℝ} (ha : a ∈ D.costs S) : D.δ S ≤ a := by
  obtain ⟨_, h, t⟩ := ha
  exact D.le_tree (fun _ _ => le_rfl) h t

private theorem costs_bddBelow (S : Finset X) : BddBelow (D.costs S) :=
  ⟨D.δ S, fun _ => D.le_cost S⟩

theorem steiner_le_cost (S : Finset X) {a : ℝ} (ha : a ∈ D.costs S) : D.steiner S ≤ a :=
  csInf_le (D.costs_bddBelow S) ha

theorem le_steiner (S : Finset X) : D.δ S ≤ D.steiner S :=
  le_csInf (D.costs_nonempty S) (fun _ => D.le_cost S)

theorem steiner_le_card (S : Finset X) :
    D.steiner S ≤ ((S.card - 1 : ℕ) : ℝ) * D.diam S :=
  let ⟨_, ha, h⟩ := D.star_cost S
  (D.steiner_le_cost S ha).trans h

/-- All three comparisons in Bryant and Tupper, Theorem 4. -/
theorem theorem_four (S : Finset X) :
    D.diam S ≤ D.δ S ∧ D.δ S ≤ D.steiner S ∧
      D.steiner S ≤ ((S.card - 1 : ℕ) : ℝ) * D.diam S :=
  ⟨D.diam_le S, D.le_steiner S, D.steiner_le_card S⟩

theorem steiner_mono : Monotone D.steiner := by
  intro S T h
  apply csInf_le_csInf (D.costs_bddBelow S) (D.costs_nonempty T)
  rintro a ⟨V, hV, t⟩
  exact ⟨V, h.trans hV, t⟩

-- If the new vertex already belongs to the tree, skip the edge.
private theorem attach {V : Finset X} {a : ℝ} (t : Tree D.pair V a)
    {x y : X} (hx : x ∈ V) :
    ∃ c, Tree D.pair (insert y V) c ∧ c ≤ a + D.pair x y := by
  by_cases hy : y ∈ V
  · rw [Finset.insert_eq_of_mem hy]
    exact ⟨a, t, le_add_of_nonneg_right (D.pair_nonneg _ _)⟩
  exact ⟨_, t.grow hx hy, le_rfl⟩

/-- Merge overlapping trees without double charging shared vertices. If the
only common point is the new leaf, attach its parent first in reverse. -/
theorem merge {U V : Finset X} {a b : ℝ} (t : Tree D.pair U a)
    (s : Tree D.pair V b) (h : (U ∩ V).Nonempty) :
    ∃ c, Tree D.pair (U ∪ V) c ∧ c ≤ a + b := by
  induction s generalizing U a with
  | empty => simp at h
  | root x =>
    have hx : x ∈ U := by
      by_contra hn
      simp [hn] at h
    rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hx)]
    exact ⟨a, t, by simp⟩
  | @grow V b s x y hx hy ih =>
    by_cases ho : (U ∩ V).Nonempty
    · obtain ⟨d, td, hd⟩ := ih t ho
      obtain ⟨c, tc, hc⟩ := D.attach (y := y) td (Finset.mem_union_right U hx)
      rw [Finset.union_insert]
      refine ⟨c, tc, ?_⟩
      simpa only [add_assoc] using hc.trans (add_le_add hd le_rfl)
    · -- The new edge is the only route from U back to V.
      have hyU : y ∈ U := by
        by_contra hn
        exact ho (by simpa only [Finset.inter_insert_of_not_mem hn] using h)
      obtain ⟨d, td, hd⟩ := D.attach (y := x) t hyU
      obtain ⟨c, tc, hc⟩ := ih td ⟨x, by simp [hx]⟩
      rw [D.pair_symm y x] at hd
      rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right U hx)] at tc
      rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left V hyU)]
      refine ⟨c, tc, ?_⟩
      simpa only [add_assoc, add_comm (D.pair x y) b] using hc.trans (add_le_add hd le_rfl)

open scoped Pointwise in
theorem steiner_overlap (A B : Finset X) (h : (A ∩ B).Nonempty) :
    D.steiner (A ∪ B) ≤ D.steiner A + D.steiner B := by
  -- The independent choices of trees give the pointwise sum of the two cost sets.
  unfold steiner
  rw [← csInf_add (D.costs_nonempty A) (D.costs_bddBelow A)
    (D.costs_nonempty B) (D.costs_bddBelow B)]
  apply le_csInf ((D.costs_nonempty A).add (D.costs_nonempty B))
  rintro _ ⟨a, ⟨U, ha, ta⟩, b, ⟨V, hb, tb⟩, rfl⟩
  obtain ⟨c, tc, hc⟩ := D.merge ta tb (h.mono (Finset.inter_subset_inter ha hb))
  exact (D.steiner_le_cost _ ⟨_, Finset.union_subset_union ha hb, tc⟩).trans hc

def steinerDiversity : PseudoDiversity X where
  δ := D.steiner
  nonneg S := (D.nonneg S).trans (D.le_steiner S)
  small S h := by
    refine le_antisymm ((D.steiner_le_card S).trans ?_) ((D.nonneg S).trans (D.le_steiner S))
    simp [Nat.sub_eq_zero_of_le h]
  bridge := bridge_of_overlap D.steiner_mono D.steiner_overlap

theorem steiner_pair (x y : X) : D.steinerDiversity.pair x y = D.pair x y := by
  apply le_antisymm _ (D.le_steiner {x,y})
  obtain ⟨a, ta, ha⟩ := D.attach (y := y) (Tree.root x) (Finset.mem_singleton_self _)
  rw [zero_add] at ha
  exact (D.steiner_le_cost _ ⟨_, (Finset.pair_comm x y).le, ta⟩).trans ha

end BryantTupper.PseudoDiversity
