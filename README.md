# Bryant–Tupper diversities in Lean 4

[**How Does “Alien Mathematics” Become Familiar?**](paper/main.tex)

*Participant observation in an AI-assisted reconstruction of Arithmetic Tensor Geometry*

Luiz de Milon

[**Download the preprint (PDF, 132 pages)**](https://github.com/luizdemilon/vibe-math-bryant-tupper-and-atg-paper/releases/download/preprint-v1/luiz-de-milon-preprint.pdf) · [Version 1 and checksum](https://github.com/luizdemilon/vibe-math-bryant-tupper-and-atg-paper/releases/tag/preprint-v1)

The [manuscript sources](paper/) include the participant account, the partial reconstruction, and the seven open comparisons in §14. The participant account ends on page 6. The findings are on page 8. See the [source index](evidence/atg-comparison.tsv) for the full list of comparisons and the [build instructions](#build-the-manuscript) below.

A distance tells us how far apart two sites are. What restrictions does it impose on the cost of connecting a whole finite configuration? Read the first two sections below for the bounds in the paper. The third asks a different question raised during discussion of tensor geometry.

[Read the notes alongside the code](proofs.html) in a browser, or open the Lean files directly. The marks `-- │` introduce commentary. Removing just those lines recovers the project sources byte for byte. The comments distinguish a result stated by the authors, a proof step supplied in Lean and a subsequent application. The paper references follow the printed page numbers of [Bryant and Tupper, *Diversities and the Geometry of Hypergraphs*, version 3](https://arxiv.org/pdf/1312.5408v3).

## Scope and attribution

This repository is a reading edition of selected results from §2 of the 2014 paper, the bounds in Theorem 4 with an infimum convention, and a reconstruction of Paul Tupper’s [suggestion about convex hulls](https://github.com/mathcommunity/oai-math-revised/issues/99). It also includes a small adapter using the spectral price laws in [OpenAI’s Lean source](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks).

**New proof work paused on encountering Bryant and Tupper’s [*Euclidean Tensor Geometry and Diversity Theory*](https://arxiv.org/abs/2612.34058v1).** The [filtered Git history](evidence/history.tsv) maps each original commit to this edition. The original project recorded the pause at local revision `976021f` with proof sources frozen at `6bd127ec`. Documentation, verification and source comparison continued. The adapter imports the intersecting inequality. It leaves the direct proof discussed in §7 of that preprint open. This edition contains no claim to have formalized that entire preprint, all of diversity theory or the full arithmetic reconstruction.

I am Luiz de Milon, an anthropologist studying how mathematicians make sense of AI-generated mathematics. I asked AI assistants to try the reconstruction and to explain their choices against the sources. I expressly disclaim priority for every mathematical result, argument, example and formalization here. My claim of priority concerns the anthropological findings in the accompanying manuscript.

For a declaration-by-declaration comparison, see the [76 named declarations and their types](evidence/types.md) and [machine-readable index](evidence/index.tsv). Each entry links to a source line and reports the axioms printed by Lean. The comparisons with the literature await independent review. The [frozen signature file](evidence/rebase/interfaces-d3032666.tsv.gz) is a shared baseline. The standalone check uses only its standalone records.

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

## Index of the arithmetic comparison

The [59 source statements](evidence/atg-comparison.tsv) are indexed by ATG number and linked to OpenAI’s [December 11 edition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex). Each digest covers the indicated lines of the original TeX file, inclusive and retaining line endings.

The assessments record the assistants’ comparison of statements at the pause. They list 49 reconstructions, one reused result (3.1), two definitions, two conditional conclusions (5.8 and 5.9) and five partial constructions (9.1, 10.1, 11.1, 13.1 and 14.1). A source digest identifies the passage compared. Mathematical correspondence still requires independent review. This repository includes only the standalone development and the adapter from the formalization. The larger ATG proof files and their audits are separate.

## Following the history

A full clone contains the 43 commits leading to the manuscript snapshot `efbbdd26`, filtered to the Lean sources, checks, build files and signature baselines listed in [the history checker](scripts/check_history.py). Six commits changed these files. The other 37 are marked `[record only]`. Their messages describe work in the wider project. The pause at `976021f` is one such entry. No proof changed at that point.

```sh
git log --first-parent --reverse --date=iso-strict --format='%h %ad %s'
git log --follow -p -- BryantTupper.lean
git log --first-parent --grep='Original-Commit: 976021f' --format=fuller
python3 scripts/check_history.py
```

The [map](evidence/history.tsv) gives the original ID, public ID and UTC author time for each entry. Original author and committer dates are retained. The export uses a no-reply address and excludes private material. The filtered commits therefore have different IDs. Their messages record the source commit and tree IDs. The first parent then replays the annotated edition. The merge also retains `ddbcb53`, the exact commit cited in the manuscript.

The public check verifies the exported sequence and the replay of the reading edition. Anyone with the original checkout can run `python3 scripts/check_history.py --source /path/to/checkout` to compare the dates, messages, original tree IDs and selected files at every step. A Git timestamp alone cannot establish when a result became public or who first obtained it. The checks below concern the annotated edition. Earlier drafts include intermediate work.

## Reproduce the checks

From the extracted project root with Nix flakes enabled, run

```sh
nix develop -c python3 check_comments.py
nix develop -c bash verify.sh
nix develop -c bash -c 'cd adapter && bash verify.sh'
```

The [annotated source hashes](evidence/reading-lean.sha256) refer to the files compiled in this edition. The [original source hashes](unannotated.sha256) refer to the result of removing the commentary. The two Lean toolchains are pinned separately. The first build downloads dependencies. [Audit.lean](Audit.lean) checks the standalone development and [AuditAdapter.lean](adapter/AuditAdapter.lean) checks the spectral application. The finite Python tests are independent. The [standalone transcript](evidence/standalone.log) and [adapter transcript](evidence/adapter.log) record the annotated build. Machine paths are normalized. The recorded runs reused dependency caches. Each of the 29 standalone queries and seven adapter queries returned `[propext, Classical.choice, Quot.sound]`. These are selected queries. The standalone comparison separately checks 127 frozen declaration signatures and their axiom lists.

Luiz de Milon set the mathematical question and requested this source comparison. The Lean reconstruction and commentary were prepared with model assistance. The annotations are paraphrases and explanations. Lean checks the formal terms. Attribution, the correspondence to the paper and the scope of each claim require mathematical review.

## Build the manuscript

The entry point is `main.tex`. Run the following from the repository root with Python 3 and pdfLaTeX installed. The example uses a new temporary directory, so it works without writing build files into the source tree.

```sh
out=$(mktemp -d)
python3 scripts/package_paper.py "$out/source.tar.gz"
mkdir "$out/build"
tar -xzf "$out/source.tar.gz" -C "$out/build"
(
  cd "$out/build" || exit 1
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1
  done
)
printf '%s\n' "$out/build/main.pdf"
```

The archive contains 45 TeX files, with the bibliography in `evidence.tex` and diagrams drawn in TikZ. It requires neither a Lean installation nor external figure files. The manuscript was built with TeX Live 2026. Compiling it checks typesetting and references. The separate Lean checks above cover the annotated theory and adapter.
