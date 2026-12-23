# Diversity theory in Lean

[Reading guide and review scope](../README.md)

The 69 standalone names and seven adapter names include definitions, inductive types and theorems. These lists overlap the selected queries in the build transcripts. Lean supplied these types and axiom lists on the original sources. The links below point to the corresponding lines of the annotated edition. Run `python3 check_comments.py` to verify the correspondence. The comparisons with the literature await independent review.

### PseudoDiversity

D1 · 2014 §2 · definition · [BryantTupper.lean line 23](../BryantTupper.lean#L23)

```lean
BryantTupper.PseudoDiversity : Type u_1 → Type u_1
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### Separated

D1 · 2014 §2 · definition · [BryantTupper.lean line 38](../BryantTupper.lean#L38)

```lean
@BryantTupper.PseudoDiversity.Separated : {X : Type u_1} → BryantTupper.PseudoDiversity X → Prop
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### one

D2 · 2014 §2 · reconstructed steps · [BryantTupper.lean line 44](../BryantTupper.lean#L44)

```lean
@BryantTupper.PseudoDiversity.one : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (x : X), D.δ {x} = 0
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### insert_le

D2 · 2014 §2 · reconstructed steps · [BryantTupper.lean line 48](../BryantTupper.lean#L48)

```lean
@BryantTupper.PseudoDiversity.insert_le : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (A : Finset X) (x : X),
  D.δ A ≤ D.δ (Insert.insert x A)
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### mono

D2 · 2014 §2 · reconstructed steps · [BryantTupper.lean line 53](../BryantTupper.lean#L53)

```lean
@BryantTupper.PseudoDiversity.mono : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X), Monotone D.δ
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### overlap

D2 · 2014 §2 · reconstructed steps · [BryantTupper.lean line 95](../BryantTupper.lean#L95)

```lean
@BryantTupper.PseudoDiversity.overlap : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (A B : Finset X),
  ∀ x ∈ A, x ∈ B → D.δ (A ∪ B) ≤ D.δ A + D.δ B
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pair_le

D2 · 2014 §2 · reconstructed steps · [BryantTupper.lean line 104](../BryantTupper.lean#L104)

```lean
@BryantTupper.PseudoDiversity.pair_le : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (S : Finset X) {x y : X},
  x ∈ S → y ∈ S → D.pair x y ≤ D.δ S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pair

Pairs · 2014 §2 · metric and relaxed variant · [BryantTupper.lean line 42](../BryantTupper.lean#L42)

```lean
@BryantTupper.PseudoDiversity.pair : {X : Type u_1} → BryantTupper.PseudoDiversity X → X → X → ℝ
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pair_nonneg

Pairs · 2014 §2 · metric and relaxed variant · [BryantTupper.lean line 58](../BryantTupper.lean#L58)

```lean
@BryantTupper.PseudoDiversity.pair_nonneg : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (x y : X),
  0 ≤ D.pair x y
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pair_self

Pairs · 2014 §2 · metric and relaxed variant · [BryantTupper.lean line 59](../BryantTupper.lean#L59)

```lean
@BryantTupper.PseudoDiversity.pair_self : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (x : X), D.pair x x = 0
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pair_symm

Pairs · 2014 §2 · metric and relaxed variant · [BryantTupper.lean line 60](../BryantTupper.lean#L60)

```lean
@BryantTupper.PseudoDiversity.pair_symm : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (x y : X),
  D.pair x y = D.pair y x
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pair_triangle

Pairs · 2014 §2 · metric and relaxed variant · [BryantTupper.lean line 64](../BryantTupper.lean#L64)

```lean
@BryantTupper.PseudoDiversity.pair_triangle : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (x y z : X),
  D.pair x z ≤ D.pair x y + D.pair y z
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pair_eq_zero_iff

Pairs · 2014 §2 · metric and relaxed variant · [BryantTupper.lean line 70](../BryantTupper.lean#L70)

```lean
@BryantTupper.PseudoDiversity.pair_eq_zero_iff : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X),
  D.Separated → ∀ (x y : X), D.pair x y = 0 ↔ x = y
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### toPseudoMetricSpace

Pairs · 2014 §2 · metric and relaxed variant · [BryantTupper.lean line 81](../BryantTupper.lean#L81)

```lean
@BryantTupper.PseudoDiversity.toPseudoMetricSpace : {X : Type u_1} →
  BryantTupper.PseudoDiversity X → PseudoMetricSpace X
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### toMetricSpace

Pairs · 2014 §2 · metric and relaxed variant · [BryantTupper.lean line 89](../BryantTupper.lean#L89)

```lean
@BryantTupper.PseudoDiversity.toMetricSpace : {X : Type u_1} →
  (D : BryantTupper.PseudoDiversity X) → D.Separated → MetricSpace X
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### diameter

Diameter · 2014 §2.1, example 1 · pseudometric variant · [BryantTupper/Diameter.lean line 20](../BryantTupper/Diameter.lean#L20)

```lean
BryantTupper.diameter : (X : Type u_1) → [inst : PseudoMetricSpace X] → BryantTupper.PseudoDiversity X
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### diameter_pair

Diameter · 2014 §2.1, example 1 · pseudometric variant · [BryantTupper/Diameter.lean line 41](../BryantTupper/Diameter.lean#L41)

```lean
@BryantTupper.diameter_pair : ∀ {X : Type u_1} [inst : PseudoMetricSpace X] (x y : X),
  (BryantTupper.diameter X).pair x y = Dist.dist x y
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### diameter_separated

Diameter · 2014 §2.1, example 1 · pseudometric variant · [BryantTupper/Diameter.lean line 47](../BryantTupper/Diameter.lean#L47)

```lean
@BryantTupper.diameter_separated : ∀ {X : Type u_1} [inst : MetricSpace X], (BryantTupper.diameter X).Separated
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### diam

Diameter · 2014 §2.1, example 1 · pseudometric variant · [BryantTupper/Diameter.lean line 57](../BryantTupper/Diameter.lean#L57)

```lean
@BryantTupper.PseudoDiversity.diam : {X : Type u_1} → BryantTupper.PseudoDiversity X → Finset X → ℝ
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pair_le_diam

Diameter · 2014 §2.1, example 1 · pseudometric variant · [BryantTupper/Diameter.lean line 70](../BryantTupper/Diameter.lean#L70)

```lean
@BryantTupper.PseudoDiversity.pair_le_diam : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (S : Finset X)
  {x y : X}, x ∈ S → y ∈ S → D.pair x y ≤ D.diam S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### Tree

Trees · 2014 §2.1, example 5 · leaf presentation and infimum · [BryantTupper/Tree.lean line 18](../BryantTupper/Tree.lean#L18)

```lean
@BryantTupper.Tree : {X : Type u_1} → (X → X → ℝ) → Finset X → ℝ → Prop
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### costs

Trees · 2014 §2.1, example 5 · leaf presentation and infimum · [BryantTupper/Steiner.lean line 22](../BryantTupper/Steiner.lean#L22)

```lean
@BryantTupper.PseudoDiversity.costs : {X : Type u_1} → BryantTupper.PseudoDiversity X → Finset X → Set ℝ
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### steiner

Trees · 2014 §2.1, example 5 · leaf presentation and infimum · [BryantTupper/Steiner.lean line 26](../BryantTupper/Steiner.lean#L26)

```lean
@BryantTupper.PseudoDiversity.steiner : {X : Type u_1} → BryantTupper.PseudoDiversity X → Finset X → ℝ
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### costs_nonempty

Trees · 2014 §2.1, example 5 · leaf presentation and infimum · [BryantTupper/Steiner.lean line 44](../BryantTupper/Steiner.lean#L44)

```lean
@BryantTupper.PseudoDiversity.costs_nonempty : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (S : Finset X),
  (D.costs S).Nonempty
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### steiner_le_cost

Trees · 2014 §2.1, example 5 · leaf presentation and infimum · [BryantTupper/Steiner.lean line 59](../BryantTupper/Steiner.lean#L59)

```lean
@BryantTupper.PseudoDiversity.steiner_le_cost : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (S : Finset X)
  {a : ℝ}, a ∈ D.costs S → D.steiner S ≤ a
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### steiner_mono

Trees · 2014 §2.1, example 5 · leaf presentation and infimum · [BryantTupper/Steiner.lean line 84](../BryantTupper/Steiner.lean#L84)

```lean
@BryantTupper.PseudoDiversity.steiner_mono : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X), Monotone D.steiner
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### merge

Trees · 2014 §2.1, example 5 · leaf presentation and infimum · [BryantTupper/Steiner.lean line 105](../BryantTupper/Steiner.lean#L105)

```lean
@BryantTupper.PseudoDiversity.merge : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) {U V : Finset X} {a b : ℝ},
  BryantTupper.Tree D.pair U a →
    BryantTupper.Tree D.pair V b → (U ∩ V).Nonempty → ∃ c, BryantTupper.Tree D.pair (U ∪ V) c ∧ c ≤ a + b
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### steiner_overlap

Trees · 2014 §2.1, example 5 · leaf presentation and infimum · [BryantTupper/Steiner.lean line 143](../BryantTupper/Steiner.lean#L143)

```lean
@BryantTupper.PseudoDiversity.steiner_overlap : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (A B : Finset X),
  (A ∩ B).Nonempty → D.steiner (A ∪ B) ≤ D.steiner A + D.steiner B
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### steinerDiversity

Trees · 2014 §2.1, example 5 · leaf presentation and infimum · [BryantTupper/Steiner.lean line 160](../BryantTupper/Steiner.lean#L160)

```lean
@BryantTupper.PseudoDiversity.steinerDiversity : {X : Type u_1} →
  BryantTupper.PseudoDiversity X → BryantTupper.PseudoDiversity X
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### steiner_pair

Trees · 2014 §2.1, example 5 · leaf presentation and infimum · [BryantTupper/Steiner.lean line 171](../BryantTupper/Steiner.lean#L171)

```lean
@BryantTupper.PseudoDiversity.steiner_pair : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (x y : X),
  D.steinerDiversity.pair x y = D.pair x y
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### diam_le

Bounds · 2014 Theorem 4 · adapted argument · [BryantTupper/Diameter.lean line 63](../BryantTupper/Diameter.lean#L63)

```lean
@BryantTupper.PseudoDiversity.diam_le : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (S : Finset X),
  D.diam S ≤ D.δ S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### le_tree

Bounds · 2014 Theorem 4 · adapted argument · [BryantTupper/Tree.lean line 31](../BryantTupper/Tree.lean#L31)

```lean
@BryantTupper.PseudoDiversity.le_tree : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) {w : X → X → ℝ},
  (∀ (x y : X), D.pair x y ≤ w x y) → ∀ {S V : Finset X} {a : ℝ}, S ⊆ V → BryantTupper.Tree w V a → D.δ S ≤ a
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### star

Bounds · 2014 Theorem 4 · adapted argument · [BryantTupper/Tree.lean line 56](../BryantTupper/Tree.lean#L56)

```lean
@BryantTupper.PseudoDiversity.star : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (r : X) (S : Finset X),
  r ∉ S → ∀ {M : ℝ}, (∀ y ∈ S, D.pair r y ≤ M) → ∃ a, BryantTupper.Tree D.pair (Insert.insert r S) a ∧ a ≤ ↑S.card * M
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### star_cost

Bounds · 2014 Theorem 4 · adapted argument · [BryantTupper/Steiner.lean line 30](../BryantTupper/Steiner.lean#L30)

```lean
@BryantTupper.PseudoDiversity.star_cost : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (S : Finset X),
  ∃ a ∈ D.costs S, a ≤ ↑(S.card - 1) * D.diam S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### le_cost

Bounds · 2014 Theorem 4 · adapted argument · [BryantTupper/Steiner.lean line 50](../BryantTupper/Steiner.lean#L50)

```lean
@BryantTupper.PseudoDiversity.le_cost : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (S : Finset X) {a : ℝ},
  a ∈ D.costs S → D.δ S ≤ a
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### le_steiner

Bounds · 2014 Theorem 4 · adapted argument · [BryantTupper/Steiner.lean line 64](../BryantTupper/Steiner.lean#L64)

```lean
@BryantTupper.PseudoDiversity.le_steiner : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (S : Finset X),
  D.δ S ≤ D.steiner S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### steiner_le_card

Bounds · 2014 Theorem 4 · adapted argument · [BryantTupper/Steiner.lean line 69](../BryantTupper/Steiner.lean#L69)

```lean
@BryantTupper.PseudoDiversity.steiner_le_card : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (S : Finset X),
  D.steiner S ≤ ↑(S.card - 1) * D.diam S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### theorem_four

Bounds · 2014 Theorem 4 · adapted argument · [BryantTupper/Steiner.lean line 77](../BryantTupper/Steiner.lean#L77)

```lean
@BryantTupper.PseudoDiversity.theorem_four : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X) (S : Finset X),
  D.diam S ≤ D.δ S ∧ D.δ S ≤ D.steiner S ∧ D.steiner S ≤ ↑(S.card - 1) * D.diam S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### bridge_of_overlap

Overlap · Issue 99, point 1 · auxiliary construction · [BryantTupper/Overlap.lean line 15](../BryantTupper/Overlap.lean#L15)

```lean
@BryantTupper.PseudoDiversity.bridge_of_overlap : ∀ {X : Type u_1} {f : Finset X → ℝ},
  Monotone f →
    (∀ (A B : Finset X), (A ∩ B).Nonempty → f (A ∪ B) ≤ f A + f B) →
      ∀ (A B C : Finset X), B.Nonempty → f (A ∪ C) ≤ f (A ∪ B) + f (B ∪ C)
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### ofIntersecting

Overlap · Issue 99, point 1 · auxiliary construction · [BryantTupper/Overlap.lean line 30](../BryantTupper/Overlap.lean#L30)

```lean
@BryantTupper.PseudoDiversity.ofIntersecting : {X : Type u_1} →
  (f : Finset X → ℝ) →
    (∀ (A : Finset X), 0 ≤ f A) →
      f ∅ = 0 →
        (∀ (x : X), f {x} = 0) →
          Monotone f →
            (∀ (A B : Finset X), (A ∩ B).Nonempty → f (A ∪ B) + f (A ∩ B) ≤ f A + f B) → BryantTupper.PseudoDiversity X
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### IntersectingSubmodular

Hull · Issue 99, reason (ii) · suggestion reconstructed · [BryantTupper.lean line 114](../BryantTupper.lean#L114)

```lean
@BryantTupper.PseudoDiversity.IntersectingSubmodular : {X : Type u_1} → BryantTupper.PseudoDiversity X → Prop
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### insert_between

Hull · Issue 99, reason (ii) · suggestion reconstructed · [BryantTupper.lean line 140](../BryantTupper.lean#L140)

```lean
@BryantTupper.PseudoDiversity.insert_between : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X),
  D.IntersectingSubmodular →
    ∀ (S : Finset X) {x y z : X}, x ∈ S → y ∈ S → D.pair x z + D.pair z y = D.pair x y → D.δ (Insert.insert z S) = D.δ S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### join_free

Hull · Issue 99, reason (ii) · suggestion reconstructed · [BryantTupper.lean line 158](../BryantTupper.lean#L158)

```lean
@BryantTupper.PseudoDiversity.join_free : ∀ {X : Type u_1} (D : BryantTupper.PseudoDiversity X),
  D.IntersectingSubmodular →
    ∀ {S : Finset X},
      S.Nonempty →
        ∀ {x y : X},
          D.δ (Insert.insert x S) = D.δ S →
            D.δ (Insert.insert y S) = D.δ S → D.δ (Insert.insert x (Insert.insert y S)) = D.δ S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### insert_convexHull_on

Hull · Issue 99, reason (ii) · suggestion reconstructed · [BryantTupper.lean line 171](../BryantTupper.lean#L171)

```lean
@BryantTupper.PseudoDiversity.insert_convexHull_on : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (P : BryantTupper.PseudoDiversity E),
  P.IntersectingSubmodular →
    ∀ {C : Set E},
      Convex ℝ C →
        (∀ x ∈ C, ∀ y ∈ C, P.pair x y = Dist.dist x y) →
          ∀ (S : Finset E), S.Nonempty → ↑S ⊆ C → ∀ {z : E}, z ∈ (convexHull ℝ) ↑S → P.δ (Insert.insert z S) = P.δ S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### insert_convexHull

Hull · Issue 99, reason (ii) · suggestion reconstructed · [BryantTupper.lean line 213](../BryantTupper.lean#L213)

```lean
@BryantTupper.PseudoDiversity.insert_convexHull : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (P : BryantTupper.PseudoDiversity E),
  P.IntersectingSubmodular →
    (∀ (x y : E), P.pair x y = Dist.dist x y) →
      ∀ (S : Finset E), S.Nonempty → ∀ {z : E}, z ∈ (convexHull ℝ) ↑S → P.δ (Insert.insert z S) = P.δ S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### le_of_subset_convexHull_on

Hull · Issue 99, reason (ii) · suggestion reconstructed · [BryantTupper.lean line 225](../BryantTupper.lean#L225)

```lean
@BryantTupper.PseudoDiversity.le_of_subset_convexHull_on : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (P : BryantTupper.PseudoDiversity E),
  P.IntersectingSubmodular →
    ∀ {C : Set E},
      Convex ℝ C →
        (∀ x ∈ C, ∀ y ∈ C, P.pair x y = Dist.dist x y) →
          ∀ {S T : Finset E}, ↑S ⊆ C → ↑T ⊆ (convexHull ℝ) ↑S → P.δ T ≤ P.δ S
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### eq_of_convexHull_eq_on

Hull · Issue 99, reason (ii) · suggestion reconstructed · [BryantTupper.lean line 251](../BryantTupper.lean#L251)

```lean
@BryantTupper.PseudoDiversity.eq_of_convexHull_eq_on : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (P : BryantTupper.PseudoDiversity E),
  P.IntersectingSubmodular →
    ∀ {C : Set E},
      Convex ℝ C →
        (∀ x ∈ C, ∀ y ∈ C, P.pair x y = Dist.dist x y) →
          ∀ {S T : Finset E}, ↑S ⊆ C → ↑T ⊆ C → (convexHull ℝ) ↑S = (convexHull ℝ) ↑T → P.δ S = P.δ T
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### eq_of_convexHull_eq

Hull · Issue 99, reason (ii) · suggestion reconstructed · [BryantTupper.lean line 263](../BryantTupper.lean#L263)

```lean
@BryantTupper.PseudoDiversity.eq_of_convexHull_eq : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (P : BryantTupper.PseudoDiversity E),
  P.IntersectingSubmodular →
    (∀ (x y : E), P.pair x y = Dist.dist x y) →
      ∀ {S T : Finset E}, (convexHull ℝ) ↑S = (convexHull ℝ) ↑T → P.δ S = P.δ T
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pullback

Image · Local construction · change of labels · [BryantTupper/Pullback.lean line 13](../BryantTupper/Pullback.lean#L13)

```lean
@BryantTupper.PseudoDiversity.pullback : {X : Type u_1} →
  {Y : Type u_2} → BryantTupper.PseudoDiversity X → (Y → X) → BryantTupper.PseudoDiversity Y
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pullback_pair

Image · Local construction · change of labels · [BryantTupper/Pullback.lean line 26](../BryantTupper/Pullback.lean#L26)

```lean
@BryantTupper.PseudoDiversity.pullback_pair : ∀ {X : Type u_1} {Y : Type u_2} (D : BryantTupper.PseudoDiversity X)
  (f : Y → X) (x y : Y), (D.pullback f).pair x y = D.pair (f x) (f y)
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### pullback_intersecting

Image · Local construction · change of labels · [BryantTupper/Pullback.lean line 32](../BryantTupper/Pullback.lean#L32)

```lean
@BryantTupper.PseudoDiversity.pullback_intersecting : ∀ {X : Type u_1} {Y : Type u_2}
  (D : BryantTupper.PseudoDiversity X), D.IntersectingSubmodular → ∀ (f : Y → X), (D.pullback f).IntersectingSubmodular
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### Site

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 17](../BryantTupper/FourSites.lean#L17)

```lean
BryantTupper.FourSites.Site : Type
```

Printed axioms `[]`

### value

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 25](../BryantTupper/FourSites.lean#L25)

```lean
BryantTupper.FourSites.value : Finset BryantTupper.FourSites.Site → ℕ
```

Printed axioms `[propext, Quot.sound]`

### zeros

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 39](../BryantTupper/FourSites.lean#L39)

```lean
BryantTupper.FourSites.zeros : ∀ (A : Finset BryantTupper.FourSites.Site),
  BryantTupper.FourSites.value A = 0 ↔ A.card ≤ 1
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### table_mono

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 48](../BryantTupper/FourSites.lean#L48)

```lean
BryantTupper.FourSites.table_mono : ∀ (A B : Finset BryantTupper.FourSites.Site),
  A ⊆ B → BryantTupper.FourSites.value A ≤ BryantTupper.FourSites.value B
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### table_overlap

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 50](../BryantTupper/FourSites.lean#L50)

```lean
BryantTupper.FourSites.table_overlap : ∀ (A B : Finset BryantTupper.FourSites.Site),
  (A ∩ B).Nonempty →
    BryantTupper.FourSites.value (A ∪ B) ≤ BryantTupper.FourSites.value A + BryantTupper.FourSites.value B
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### attained

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 55](../BryantTupper/FourSites.lean#L55)

```lean
BryantTupper.FourSites.attained : ∀ (A : Finset BryantTupper.FourSites.Site),
  A ≠ Finset.univ → A.Nonempty → ∃ x ∈ A, ∃ y ∈ A, BryantTupper.FourSites.value A = BryantTupper.FourSites.value {x, y}
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### model

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 71](../BryantTupper/FourSites.lean#L71)

```lean
BryantTupper.FourSites.model : BryantTupper.PseudoDiversity BryantTupper.FourSites.Site
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### separated

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 83](../BryantTupper/FourSites.lean#L83)

```lean
BryantTupper.FourSites.separated : BryantTupper.FourSites.model.Separated
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### Plane

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 97](../BryantTupper/FourSites.lean#L97)

```lean
BryantTupper.FourSites.Plane : Type
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### point

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 98](../BryantTupper/FourSites.lean#L98)

```lean
BryantTupper.FourSites.point : BryantTupper.FourSites.Site → BryantTupper.FourSites.Plane
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### euclidean

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 106](../BryantTupper/FourSites.lean#L106)

```lean
BryantTupper.FourSites.euclidean : ∀ (x y : BryantTupper.FourSites.Site),
  BryantTupper.FourSites.model.pair x y = Dist.dist (BryantTupper.FourSites.point x) (BryantTupper.FourSites.point y)
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### proper_diameter

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 114](../BryantTupper/FourSites.lean#L114)

```lean
@BryantTupper.FourSites.proper_diameter : ∀ {A : Finset BryantTupper.FourSites.Site},
  A ≠ Finset.univ → BryantTupper.FourSites.model.δ A = Metric.diam (BryantTupper.FourSites.point '' ↑A)
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### base

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 130](../BryantTupper/FourSites.lean#L130)

```lean
BryantTupper.FourSites.base : Finset BryantTupper.FourSites.Site
```

Printed axioms `[propext, Quot.sound]`

### line

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 131](../BryantTupper/FourSites.lean#L131)

```lean
BryantTupper.FourSites.line : Finset BryantTupper.FourSites.Site
```

Printed axioms `[propext, Quot.sound]`

### values

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 133](../BryantTupper/FourSites.lean#L133)

```lean
BryantTupper.FourSites.values : BryantTupper.FourSites.model.δ BryantTupper.FourSites.base = 6 ∧
  BryantTupper.FourSites.model.δ (Insert.insert BryantTupper.FourSites.Site.Z BryantTupper.FourSites.base) = 7
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### not_submodular

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 139](../BryantTupper/FourSites.lean#L139)

```lean
BryantTupper.FourSites.not_submodular : ¬BryantTupper.FourSites.model.IntersectingSubmodular
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### midpoint

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 151](../BryantTupper/FourSites.lean#L151)

```lean
BryantTupper.FourSites.midpoint : BryantTupper.FourSites.point BryantTupper.FourSites.Site.Z =
  (1 / 2) • BryantTupper.FourSites.point BryantTupper.FourSites.Site.X +
    (1 / 2) • BryantTupper.FourSites.point BryantTupper.FourSites.Site.Y
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### equal_hulls

Four · Local example · finite certificate · [BryantTupper/FourSites.lean line 157](../BryantTupper/FourSites.lean#L157)

```lean
BryantTupper.FourSites.equal_hulls : (convexHull ℝ)
    (BryantTupper.FourSites.point '' ↑(Insert.insert BryantTupper.FourSites.Site.Z BryantTupper.FourSites.base)) =
  (convexHull ℝ) (BryantTupper.FourSites.point '' ↑BryantTupper.FourSites.base)
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### asDiversity

Prices · Issue 99 and SpectralBooks · uses upstream price laws · [adapter/Adapter.lean line 20](../adapter/Adapter.lean#L20)

```lean
@OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.asDiversity : {K : Type u_1} →
  [inst : Field K] →
    {X : Type} →
      [inst_1 : MetricSpace X] →
        OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices K X → BryantTupper.PseudoDiversity X
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### asDiversity_intersecting

Prices · Issue 99 and SpectralBooks · uses upstream price laws · [adapter/Adapter.lean line 26](../adapter/Adapter.lean#L26)

```lean
@OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.asDiversity_intersecting : ∀ {K : Type u_1} [inst : Field K]
  {X : Type} [inst_1 : MetricSpace X] (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices K X),
  P.asDiversity.IntersectingSubmodular
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### asDiversity_pair

Prices · Issue 99 and SpectralBooks · uses upstream price laws · [adapter/Adapter.lean line 31](../adapter/Adapter.lean#L31)

```lean
@OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.asDiversity_pair : ∀ {K : Type u_1} [inst : Field K] {X : Type}
  [inst_1 : MetricSpace X] (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices K X) (x y : X),
  P.asDiversity.pair x y = Dist.dist x y
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### asDiversity_separated

Prices · Issue 99 and SpectralBooks · uses upstream price laws · [adapter/Adapter.lean line 36](../adapter/Adapter.lean#L36)

```lean
@OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.asDiversity_separated : ∀ {K : Type u_1} [inst : Field K]
  {X : Type} [inst_1 : MetricSpace X] (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices K X),
  P.asDiversity.Separated
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### binary_price

Prices · Issue 99 and SpectralBooks · uses upstream price laws · [adapter/Adapter.lean line 46](../adapter/Adapter.lean#L46)

```lean
@OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.binary_price : ∀ {K : Type u_1} [inst : Field K] {X : Type}
  [inst_1 : MetricSpace X] (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices K X) {I : Type}
  [inst_2 : Fintype I] [Nonempty I] (p : I → X),
  P.price (OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.diagonal I K (Fin 2)) p =
    P.asDiversity.δ (Finset.image p Finset.univ)
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### diagonal_insert_chart

Chart · Issue 99 and SpectralBooks · application of Hull · [adapter/Adapter.lean line 55](../adapter/Adapter.lean#L55)

```lean
@OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_insert_chart : ∀ {K : Type u_1} [inst : Field K]
  {X : Type} [inst_1 : MetricSpace X] (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices K X) {E : Type u_2}
  [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace ℝ E] {C : Set E},
  Convex ℝ C →
    ∀ {e : E → X},
      (∀ x ∈ C, ∀ y ∈ C, Dist.dist (e x) (e y) = Dist.dist x y) →
        ∀ (S : Finset E),
          S.Nonempty →
            ↑S ⊆ C →
              ∀ {z : E},
                z ∈ (convexHull ℝ) ↑S → P.diagonal (Finset.image e (Insert.insert z S)) = P.diagonal (Finset.image e S)
```

Printed axioms `[propext, Classical.choice, Quot.sound]`

### diagonal_equal_hulls_chart

Chart · Issue 99 and SpectralBooks · application of Hull · [adapter/Adapter.lean line 71](../adapter/Adapter.lean#L71)

```lean
@OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_equal_hulls_chart : ∀ {K : Type u_1} [inst : Field K]
  {X : Type} [inst_1 : MetricSpace X] (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices K X) {E : Type u_2}
  [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace ℝ E] {C : Set E},
  Convex ℝ C →
    ∀ {e : E → X},
      (∀ x ∈ C, ∀ y ∈ C, Dist.dist (e x) (e y) = Dist.dist x y) →
        ∀ {S T : Finset E},
          ↑S ⊆ C →
            ↑T ⊆ C →
              (convexHull ℝ) ↑S = (convexHull ℝ) ↑T → P.diagonal (Finset.image e S) = P.diagonal (Finset.image e T)
```

Printed axioms `[propext, Classical.choice, Quot.sound]`
