# A sharp threshold for moment ratios of phase-type distributions

[Read the paper](paper.pdf) · [TeX source](paper/main.tex) · [Calculations](checks/verify.py) · [Lean](lean/Statement.lean)

[Theorems and proof ideas](THEOREMS.md) · [Machine-readable index](theorems.json)

[Hexagon preprint 2612.03584v1](https://hexagonmath.org/2612.03584v1) · 17 December 2026

A service time takes 2, 19 or 26 exponential stages. A chain with 25
states can match its first five moments. The sixth moment rules out
every such chain, even one that can revisit states. The [opening
example](paper/intro.tex) and [its calculation](checks/fitting.py)
are a short way into the paper.

## Using the theorem index

The [guide](THEOREMS.md) gives the assumptions, conclusion and proof
idea for each theorem. The [index](theorems.json) also includes the
original TeX and the source revision.

With Node.js 24 or later, install the [command line tool](https://www.npmjs.com/package/@krymonota/theorems-json)
once. From the repository root, try a case before reading the answer.

```sh
npm install --global --ignore-scripts @krymonota/theorems-json@1.0.0
theorems list --locate
theorems cases fixed-moments --questions-only
theorems cases fixed-moments
```

After editing the index, regenerate the guide and run the same check
as the [GitHub Action](.github/workflows/check.yml).

```sh
theorems render > THEOREMS.md
theorems check --guide THEOREMS.md --complete
```

The check compares the guide and every quoted theorem with the local
files. Read the surrounding definitions and check the summaries and
source revision separately.

## Checking the calculations

From the repository root, run

```sh
python3 checks/verify.py
```

The Python scripts use only the standard library. They were tested
with Python 3.15.3. Keep assertions enabled.

- [polynomial.py](checks/polynomial.py) expands the two certificates for the fifth ratio.
- [rings.py](checks/rings.py) checks when a return makes a ratio too small.
- [fitting.py](checks/fitting.py) verifies the examples with five and six prescribed moments.
- [sampling.py](checks/sampling.py) checks both tests with fixed sample sizes, 9 and 27.

All comparisons use integers or fractions. The script rounds a few
values for display.

## Which part is formal?

[Statement.lean](lean/Statement.lean) gives the scalar inequality with
the products and sums used in the paper. Its inputs are six positive
numbers, four log-convexity inequalities and the moment recurrence.
The proof covers the rescaling, the polynomial identities and the
interpolation between the two endpoints. The derivation from a Markov
chain, the limiting arguments and the statistical results are on paper.

The [Literature Link](literature-links/scalar-step.json) connects the
[scalar lemma](paper/simplex.tex) and [recurrence](paper/algebra.tex)
to both Lean statements. The [formalization record](formalization.yaml)
lists their assumptions and the scope of the proof.

Install [elan](https://lean-lang.org/install/) and run

```sh
(cd lean && lake exe cache get PhaseTypeMoments.lean)
python3 tools/check_lean.py
```

The first command downloads dependencies for Lean 4.37.0. The second
builds the proof, replays the four modules with `leanchecker` and
checks that the final statement uses only `propext`, `Classical.choice`
and `Quot.sound`. The [Lake manifest](lean/lake-manifest.json) records
the dependency revisions.

## Rebuilding the paper

Use pdfLaTeX with Latin Modern, the usual AMS packages, `mathtools`,
`geometry`, `microtype`, `booktabs`, `fancyhdr` and `hyperref`.
The build also calls `pdftotext` from Poppler.

```sh
python3 tools/build.py --check
```

This compiles [main.tex](paper/main.tex) in an empty directory and
checks the distributed PDF and its sources against [paper.sha256](paper.sha256).
Different TeX installations can produce different PDF bytes. To
replace the PDF and refresh the hashes after an edit, omit `--check`.

For a tagged version, check out that tag and run
`python3 tools/release.py v1.0.0`, substituting the actual tag.
The script writes a source ZIP, a PDF built from that ZIP and their
checksums to `dist/<tag>/`. The ZIP contains only the TeX files.
The PDF links to the exact commit. The script publishes nothing.

## Citation and licenses

Niklas Friedrich Gerstner, *A sharp threshold for moment ratios of
phase-type distributions*, [Hexagon 2612.03584v1](https://hexagonmath.org/2612.03584v1),
17 December 2026.
[Citation metadata](CITATION.cff) includes the author's ORCID.
The [source revision for v1](https://github.com/Krymonota/phase-type-moments/tree/5eba31ac542bf5c82ff7c0eefc4bd68e347f3189)
includes the calculations and Lean proofs.

The paper, figures, TeX and prose are licensed under
[CC BY 4.0](LICENSES/CC-BY-4.0.txt). The code is licensed under
[Apache 2.0](LICENSES/Apache-2.0.txt). See [LICENSE](LICENSE).
