# Reading the annotated Lean proofs

[Paper and build instructions](README.md) · [Statement index](evidence/types.md) · [Declaration data](evidence/index.tsv)

Open [proofs.html](proofs.html) locally in a browser to read the notes alongside the code. The marks `-- │` introduce commentary. Removing just those lines recovers the project sources byte for byte. The comments distinguish a result stated by the authors, a proof step supplied in Lean and a subsequent application. The paper references follow the printed page numbers of [Bryant and Tupper, *Diversities and the Geometry of Hypergraphs*, version 3](https://arxiv.org/pdf/1312.5408v3).

## 1. What is assumed?

A diversity assigns a nonnegative value δ(S) to each finite set S of sites. Its value on a pair gives the distance between the two sites. Bryant and Tupper’s [§2, page 3](https://arxiv.org/pdf/1312.5408v3#page=3) first requires that only empty sets and singletons have value zero. The [Lean definition](BryantTupper.lean#L21) starts from the relaxation just below D2, which permits distinct sites at distance zero.

| Paper | Where to read in Lean | What to check |
|---|---|---|
| D1 and its relaxation | [Nonnegativity and small sets](BryantTupper.lean#L25), [separation](BryantTupper.lean#L36) | Relaxed D1 allows larger sets of value zero. |
| D2 | [The bridge](BryantTupper.lean#L29) | B must be nonempty. A and C may be empty. |
| Monotonicity | [One-point insertion](BryantTupper.lean#L46) | Choose the empty set and a singleton in D2, then iterate. |
| Induced metric | [Pairs](BryantTupper.lean#L40), [triangle](BryantTupper.lean#L62), [separation](BryantTupper.lean#L68) | Relaxed D1 and D2 give a pseudometric. Separation makes it a metric. |
| Overlap | [Shared point](BryantTupper.lean#L93), [recover D2](BryantTupper/Overlap.lean#L12) | Switch between two useful forms of the inequality. |

## 2. How far can a diversity differ from its diameter?

For a nonempty set S of n sites, [Theorem 4, page 6](https://arxiv.org/pdf/1312.5408v3#page=6) gives the following bounds.

> diameter ≤ δ(S) ≤ Steiner value ≤ (n − 1) × diameter

The diameter is the largest pair distance in S. The Steiner value is the infimum of tree costs over trees covering S, with any extra vertices taken from the ambient space. The [Lean statement](BryantTupper/Steiner.lean#L74) also covers the empty set, using subtraction in the natural numbers.

1. [Monotonicity](BryantTupper/Diameter.lean#L61) bounds every pair distance in S by δ(S), so it also bounds their maximum. This is the first example of [§2.1, page 4](https://arxiv.org/pdf/1312.5408v3#page=4).
2. Every covering tree costs at least δ(S). Our [induction on a new leaf](BryantTupper/Tree.lean#L26) proves the tree case directly. The paper uses its hypergraph Theorem 3. This project does not formalize that full theorem.
3. One star suffices for the upper bound. [Remove the center from the leaf set](BryantTupper/Steiner.lean#L28) and charge each remaining edge at most the diameter. The authors consider an ordering of the points.

The [cost set](BryantTupper/Steiner.lean#L19) need not have a least element for the proof to work. To see why the construction still satisfies D2, follow the [tree merge](BryantTupper/Steiner.lean#L101) and the [passage to infima](BryantTupper/Steiner.lean#L140).

### Two details to check against the printed proof

The graph in the middle step of the printed proof has vertex set A. A tree confined to A is a valid competitor in our definition, but allowing extra vertices can lower the infimum. Thus a lower bound proved only for trees on A would leave a gap for that convention. The [terminal inclusion](BryantTupper/Tree.lean#L34) and the [bound for every cost](BryantTupper/Steiner.lean#L48) are the corresponding steps to inspect in Lean.

The last displayed estimate in the printed proof starts with δ(A). To recover the stated upper bound for the Steiner value, the ordered points themselves form an admissible path. Its cost is at most the number of edges times the diameter. In Lean the [star](BryantTupper/Tree.lean#L53) plays the same role, and [comparison with a single cost](BryantTupper/Steiner.lean#L57) makes that implication explicit.

## 3. When can one insert a point of the convex hull?

In [issue 99](https://github.com/mathcommunity/oai-math-revised/issues/99), Paul Tupper suggested using intersecting submodularity to prove that adding a point inside the convex hull leaves the value unchanged. The [four-site example](BryantTupper/FourSites.lean#L12) shows what the additional inequality contributes.

Z is the midpoint of X and Y. Both XYW and XYZ cost 6, and their common pair XY costs 6. Intersecting submodularity would bound the cost of the union by 6 + 6 − 6 = 6. The example charges 7. [Lean checks the failed inequality](BryantTupper/FourSites.lean#L137). The diversity is defined on four labels. Their pair distances agree with distances between [four points in the Euclidean plane](BryantTupper/FourSites.lean#L98). This example alone says nothing about extending the diversity to the whole plane.

Now suppose pair prices agree with norm distances on a convex region. For a point on a segment, [the two distances add to the distance between the endpoints](BryantTupper.lean#L192). The overlap bound on the two shorter pairs and monotonicity then show that adding the point to [the pair of endpoints](BryantTupper.lean#L136) costs nothing. Intersecting submodularity [preserves that equality on every larger set containing the pair](BryantTupper.lean#L117).

If two points each cost nothing to add to a set, the same inequality lets us add them together for free. Every point between them can now be added for free as well. Thus [the points one can add at zero cost](BryantTupper.lean#L177) form a convex set. This set contains the original sites and therefore their convex hull. [Finite induction](BryantTupper.lean#L221) gives the comparison in each direction for [two sets with equal hulls](BryantTupper.lean#L249).

## 4. What does the tensor application use?

The [adapter](adapter/Adapter.lean#L16) starts from a spectral price system in [OpenAI’s Lean development](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks). It uses the existing intersecting inequality to derive D2 for diagonal prices and keeps the stronger inequality for the hull argument. [Pulling back prices](BryantTupper/Pullback.lean#L10) allows distinct labels to have the same image. The [application of the hull theorem](adapter/Adapter.lean#L60) gives [equal diagonal prices](adapter/Adapter.lean#L69) for the images of two finite sets with equal hulls, provided the map preserves distances on the convex region. The adapter neither constructs a spectral extension nor proves an arithmetic comparison.

## Index of the arithmetic comparison

The [59 source statements](evidence/atg-comparison.tsv) are indexed by ATG number and linked to OpenAI’s [December 11 edition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex). Each digest covers the indicated lines of the original TeX file, inclusive and retaining line endings.

The assessments record the assistants’ comparison of statements at the pause. They list 49 reconstructions, one reused result (3.1), two definitions, two conditional conclusions (5.8 and 5.9) and five partial constructions (9.1, 10.1, 11.1, 13.1 and 14.1). A source digest identifies the passage compared. Mathematical correspondence still requires independent review. This repository includes only the standalone development and the adapter from the formalization. The larger ATG proof files and their audits are separate.

## When proof work stopped

The seven gaps were recorded before Codex found Bryant and Tupper’s [*Euclidean Tensor Geometry and Diversity Theory*](https://arxiv.org/abs/2612.34058v1). Codex had already read §7 when Luiz de Milon asked it to pause. The [participant account](paper/history.tex) describes that decision. None of the seven gaps was closed using the preprint. Documentation, checks and source comparison continued.

## Following the history

A full clone contains the 43 commits leading to the manuscript snapshot `efbbdd26`, filtered to the Lean sources, checks, build files and signature baselines listed in [the history checker](scripts/check_history.py). Six commits changed these files. The other 37 are marked `[record only]`. Their messages describe work in the wider project. The pause at `976021f` is one such entry. No proof changed at that point.

```sh
git log --first-parent --reverse --date=iso-strict --format='%h %ad %s'
git log --follow -p -- BryantTupper.lean
git log --first-parent --grep='Original-Commit: 976021f' --format=fuller
python3 scripts/check_history.py
```

The [map](evidence/history.tsv) gives the original ID, public ID and UTC author time for each entry. Original author and committer dates are retained. The export uses a no-reply address and excludes private material. The filtered commits therefore have different IDs. Their messages record the source commit and tree IDs. The first parent then replays the annotated edition. The merge also retains `ddbcb53`, the exact commit cited in the manuscript.

The public check verifies the exported sequence and the replay of the reading edition. Anyone with the original checkout can run `python3 scripts/check_history.py --source /path/to/checkout` to compare the dates, messages, original tree IDs and selected files at every step. A Git timestamp alone cannot establish when a result became public or who first obtained it. The [build instructions](README.md#verify-the-public-lean-results) concern the annotated edition. Earlier drafts include intermediate work.

## What the audits cover

The [annotated source hashes](evidence/reading-lean.sha256) refer to the files compiled in this edition. The [original source hashes](unannotated.sha256) refer to the result of removing the commentary. The two Lean toolchains are pinned separately. The first build downloads dependencies. [Audit.lean](Audit.lean) checks the standalone development and [AuditAdapter.lean](adapter/AuditAdapter.lean) checks the spectral application. The finite Python tests are independent. The [standalone transcript](evidence/standalone.log) and [adapter transcript](evidence/adapter.log) record the annotated build. Machine paths are normalized. The recorded runs reused dependency caches. Each of the 29 standalone queries and seven adapter queries returned `[propext, Classical.choice, Quot.sound]`. These are selected queries. The standalone comparison separately checks 127 frozen declaration signatures and their axiom lists.

The [frozen signature file](evidence/rebase/interfaces-d3032666.tsv.gz) contains a shared baseline. The standalone check uses its standalone records. The [declaration index](evidence/index.tsv) covers 69 standalone names and seven adapter names. These counts overlap. The source comparison still requires mathematical review.

## Portable TeX sources

To create a portable archive of the 45 TeX files, run `python3 scripts/package_paper.py source.tar.gz` from the repository root with a fresh output path. Extract the archive and compile `main.tex` in the extracted directory. The [shorter recipe](README.md#build-the-paper) builds the PDF directly from the checkout.
