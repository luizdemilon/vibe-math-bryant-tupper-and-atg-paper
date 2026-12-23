# Bryant–Tupper diversities in Lean 4

A distance tells us how far apart two sites are. What restrictions does it impose on the cost of connecting a whole finite configuration? Read the first two sections below for the bounds in the paper. The third asks a different question raised during discussion of tensor geometry.

[Read the notes alongside the code](proofs.html) in a browser, or open the Lean files directly. The marks `-- │` introduce commentary. Removing just those lines recovers the project sources byte for byte. The comments distinguish a result stated by the authors, a proof step supplied in Lean and a subsequent application. The paper references follow the printed page numbers of [Bryant and Tupper, *Diversities and the Geometry of Hypergraphs*, version 3](https://arxiv.org/pdf/1312.5408v3).

## 1. What is assumed?

Start with [the structure](BryantTupper.lean#L21) alongside [§2, page 3](https://arxiv.org/pdf/1312.5408v3#page=3). First read the strict zero condition in D1, then the relaxation just below D2. The two conventions give different answers to the question of whether distinct sites can be distance zero.

| Paper | Where to read in Lean | What to check |
|---|---|---|
| D1 and its relaxation | [Nonnegativity and small sets](BryantTupper.lean#L25), [separation](BryantTupper.lean#L36) | The reverse implication is optional. |
| D2 | [The bridge](BryantTupper.lean#L29) | Exactly the middle set must be nonempty. |
| Monotonicity | [One-point insertion](BryantTupper.lean#L46) | Choose the empty set and a singleton in D2, then iterate. |
| Induced metric | [Pairs](BryantTupper.lean#L40), [triangle](BryantTupper.lean#L62), [separation](BryantTupper.lean#L68) | Determine which implication requires strict D1. |
| Overlap | [Shared point](BryantTupper.lean#L93), [recover D2](BryantTupper/Overlap.lean#L12) | Switch between two useful forms of the inequality. |

## 2. How far can a diversity differ from its diameter?

For a finite set S, [Theorem 4, page 6](https://arxiv.org/pdf/1312.5408v3#page=6) compares four quantities. The three inequalities have different witnesses.

1. Every pair belongs to S. Apply [monotonicity to each pair](BryantTupper/Diameter.lean#L61) and take the diameter. This is the first example of [§2.1, page 4](https://arxiv.org/pdf/1312.5408v3#page=4).
2. Every covering tree costs at least δ(S). Our [induction on a new leaf](BryantTupper/Tree.lean#L26) proves the tree case directly. The paper uses its hypergraph Theorem 3. This project does not formalize that full theorem.
3. One star suffices for the upper bound. [Remove the center from the leaf set](BryantTupper/Steiner.lean#L28) and charge each remaining edge at most the diameter. The authors consider an ordering of the points.

Read the [combined statement](BryantTupper/Steiner.lean#L74) next. Then return to [the cost set](BryantTupper/Steiner.lean#L19). Its trees may use further vertices of X, and the length is an infimum. This is our convention for arbitrary ambient types. We do not prove that a minimizer exists. To see why the construction still satisfies D2, follow the [tree merge](BryantTupper/Steiner.lean#L101) and the [passage to infima](BryantTupper/Steiner.lean#L140).

### Two details to check against the printed proof

The graph in the middle step of the printed proof has vertex set A. A tree confined to A is a valid competitor in our definition, but allowing extra vertices can lower the infimum. Thus a lower bound proved only for trees on A would leave a gap for that convention. The [terminal inclusion](BryantTupper/Tree.lean#L34) and the [bound for every cost](BryantTupper/Steiner.lean#L48) are the corresponding steps to inspect in Lean.

The last displayed estimate in the printed proof starts with δ(A). To recover the stated upper bound for the Steiner value, the ordered points themselves form an admissible path. Its cost is at most the number of edges times the diameter. In Lean the [star](BryantTupper/Tree.lean#L53) plays the same role, and [comparison with a single cost](BryantTupper/Steiner.lean#L57) makes that implication explicit.

## 3. When can one insert a point of the convex hull?

[Issue 99](https://github.com/mathcommunity/oai-math-revised/issues/99) suggests a diversity argument. Our formal statement includes an intersecting inequality and agreement with norm distances on a convex patch. The proof below is our reconstruction of that suggestion.

Start with the [four-site example](BryantTupper/FourSites.lean#L12). Its cost rises from 6 to 7 when a midpoint is added. Read the [failed inequality](BryantTupper/FourSites.lean#L137) before the [zero-increase lemma](BryantTupper.lean#L117). The failed inequality pinpoints the cancellation one would need. The example lives on four labels, so it leaves the full-plane question open.

The proof moves from [two endpoints](BryantTupper.lean#L136) to [a convex set of free insertions](BryantTupper.lean#L177). The distance agreement enters at [the segment identity](BryantTupper.lean#L192). A [finite induction](BryantTupper.lean#L221) then gives [equal values on equal hulls](BryantTupper.lean#L249).

## 4. What does the tensor application use?

[Repeated labels](BryantTupper/Pullback.lean#L10) matter because images can collapse distinct sites. The [adapter](adapter/Adapter.lean#L16) takes an existing spectral placement price system and proves that its diagonal prices satisfy the diversity laws. Follow [the invocation of the abstract hull result](adapter/Adapter.lean#L60) into the [equal-hulls statement](adapter/Adapter.lean#L69). This application does not construct a spectral extension or prove an arithmetic comparison.

## Reproduce the checks

From the extracted project root with Nix flakes enabled, run

```sh
nix develop -c python3 check_comments.py
nix develop -c bash verify.sh
nix develop -c bash -c 'cd adapter && bash verify.sh'
```

The [annotated source hashes](evidence/reading-lean.sha256) refer to the files compiled in this edition. The [original source hashes](unannotated.sha256) refer to the result of removing the commentary. The two Lean toolchains are pinned separately. The first build downloads dependencies. [Audit.lean](Audit.lean) checks the standalone development and [AuditAdapter.lean](adapter/AuditAdapter.lean) checks the spectral application. The finite Python tests are independent. The [standalone transcript](evidence/standalone.log) and [adapter transcript](evidence/adapter.log) record the annotated build. Machine paths are normalized. The recorded runs reused dependency caches. Each of the 29 standalone queries and seven adapter queries returned `[propext, Classical.choice, Quot.sound]`. These are selected queries. The standalone comparison separately checks 127 frozen declaration signatures and their axiom lists.

Luiz de Milon set the mathematical question and requested this source comparison. The Lean reconstruction and commentary were prepared with model assistance. The annotations are paraphrases and explanations. Lean checks the formal terms. Attribution, the correspondence to the paper and the scope of each claim require mathematical review.
