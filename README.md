# How Does “Alien Mathematics” Become Familiar?

*Participant observation in an AI-assisted reconstruction of Arithmetic Tensor Geometry*

Luiz de Milon

[**Download the preprint (PDF)**](https://github.com/luizdemilon/vibe-math-bryant-tupper-and-atg-paper/releases/download/preprint-v1/luiz-de-milon-preprint.pdf) · [Version 1 and checksum](https://github.com/luizdemilon/vibe-math-bryant-tupper-and-atg-paper/releases/tag/preprint-v1) · [LaTeX source](paper/main.tex)

I am an anthropologist. I wanted to understand why some mathematicians described OpenAI’s *Arithmetic Tensor Geometry* (ATG) as “alien” and how they went about learning it. In [a discussion of an earlier paper on tensor geometry](https://github.com/mathcommunity/oai-math-revised/issues/99), Paul Tupper recognized ideas from the theory of diversities he had developed with David Bryant.

I asked AI assistants to formalize the basics of diversity theory in Lean 4 and see how much of ATG they could reconstruct from it. The preprint recounts how I came to question claims of completion without the mathematical training to verify the proofs myself. I could compare the list of statements Lean had checked with the results in ATG. Seven comparisons were still open when I paused the work.

My account ends on page 6. Pages 7–8 explain the division of work and summarize the findings and gaps.

## Authorship and scope

**I explicitly disclaim priority for every mathematical result, proof, example, reformulation and formalization presented in this work.** I claim authorship and priority for the anthropological findings alone.

Mathematical credit belongs to the [authors of the source works](paper/credits.tex). AI assistants wrote the Lean code, drafted the mathematical exposition and contributed interpretations.

The public Lean files cover selected results in diversity theory and their application to OpenAI’s tensor geometry. The [index of 59 ATG entries](evidence/atg-comparison.tsv) records the assistants’ assessments. The full ATG proof files are outside this repository. The comparison still awaits independent mathematical review.

## Build the paper

With pdfLaTeX installed, run this from the repository root. It prints the PDF path. The release used TeX Live 2026.

```sh
out=$(mktemp -d)
(
  cd paper || exit 1
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -output-directory="$out" main.tex || exit 1
  done
) && printf '%s\n' "$out/main.pdf"
```

## Verify the public Lean results

Use a full Git clone with Nix flakes enabled. Run these commands from the repository root. The first build downloads the pinned dependencies.

```sh
nix develop -c python3 check_comments.py
nix develop -c bash verify.sh
nix develop -c bash -c 'cd adapter && bash verify.sh'
nix develop -c python3 scripts/check_history.py
```

The two build scripts check the diversity proofs and the application to tensor prices. They report the axioms each selected theorem uses. The first and last commands check the annotations and the exported Git history.

[Reading guide](GUIDE.md) · [Statements and axioms](evidence/types.md) · [Diversity build log](evidence/standalone.log) · [Adapter build log](evidence/adapter.log)
