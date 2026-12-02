# Selling a Single Item: A Mean–Variance Approach

Lean certificates for the paper by **Paul Dütting and Jussi Keppo**, manuscript v6, 1 December 2026.

## Run the certificate

Install Git and elan, the Lean toolchain manager. Use a Bash shell with `lake` on the path. The first run needs internet access for Lean 4.29.0, the pinned mathlib dependencies and the compiled mathlib cache. [Elan installation](https://lean-lang.org/install/)

From the directory containing `lean-toolchain`, run

```sh
bash scripts/check --fetch-cache
```

A successful run exits with status 0. Lake builds the certificate with warnings treated as errors. The audit prints `Axiom audit passed` and checks all public theorem and axiom declarations in the `MV` namespace against `propext`, `Classical.choice` and `Quot.sound`. Finally, `leanchecker` replays the project modules. On subsequent runs, use `bash scripts/check` to reuse the installed dependencies. [Verification script](scripts/check) · [Audit](Audit.lean)

GitHub Actions runs the same check on pushes and pull requests. To use the formal results in Lean, start a file with `import MV`. [Verification workflow](.github/workflows/lean.yml)

## Results covered

| Manuscript v6 | What the certificate proves |
| --- | --- |
| Theorems 1–7 | The Model A optimum. The Model B scalar reduction, menu structure, posted-pricing results, grid error bound and necessary interior stationarity equations. |
| Propositions 1–4 | The risk–revenue trade-off, the strict value of unconditional payments, a posted price achieving at least 3/16 of optimal payoff in both models, and the expected-utility equivalence for tail concavity. |
| Lemmas 1–5 and Corollaries 1–9 | The moment bounds, envelope and scalar-root results, duality, screening paths, comparative statics, participation and limiting mechanisms on the domains in the register. |
| Example 1 and Table 1 | Both uniform optima, the eight rounded values in the example and all 18 entries in the table. [Table certificate](MV/UniformTable.lean) |
| Example 2 | The two-point menu earns 3613/6400 against a best post of 1/2. For the smooth law, the menu earns more than 0.5228, every post earns at most 0.501, and every optimizer offers a continuum of lotteries. [Discrete case](MV/LotteryExampleDiscrete.lean) · [Smooth case](MV/LotteryExample.lean) |

The claim register gives the manuscript labels, Lean declarations and precise hypotheses for all 25 numbered theoretical results. It also identifies the supplementary statements still open or partially checked, including the general Model A random-transfer argument, the indirect-game revelation argument, parts of Remarks 2–3 and Appendices B–C, the numerical solver in Appendix E and the separate nonconcavity example in Appendix F. [Claim register](CLAIMS.md) · [Supplementary claims](CLAIMS.md#other-manuscript-claims)

## Build the paper

The anonymous manuscript contains the mathematical text and figures. The author-named wrapper adds the authors, affiliations and acknowledgements and inputs the same v6 file. Both editions use the included bibliography. [Manuscript](paper/main-ms-v6.tex) · [Author-named wrapper](paper/main-ms-v6-ssrn.tex) · [Bibliography](paper/references.bib)

With a TeX distribution providing pdfLaTeX, BibTeX, TikZ/PGFPlots and latexmk, run

```sh
cd paper
latexmk -pdf -halt-on-error -interaction=nonstopmode main-ms-v6-ssrn.tex
latexmk -pdf -halt-on-error -interaction=nonstopmode main-ms-v6.tex
```

The outputs are `main-ms-v6-ssrn.pdf` (author-named) and `main-ms-v6.pdf` (anonymous). Running the Lean checks requires only the files outside `paper/`.
