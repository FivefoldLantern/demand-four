# Demand four on the square grid

**[Read the preprint](paper/demand-four.pdf)** · [LaTeX](paper/demand-four.tex) · [Lean proof](formal/Lattice.lean) · [Integer certificates](verify.py) · [BibTeX](citation.bib)

At strength six, one tower per 34 sites suffices to give every site at least four units of signal. Fewer cannot work, even without periodicity. The minimum density for every integer strength is given by the following table.

| Strength | Minimum density for demand four |
| --- | --- |
| 1 | Infeasible |
| 2 | 2/3 |
| 3 | 2/9 |
| t ≥ 4 | 1 / (2(t − 2)² + 2) |

The paper also classifies doubly periodic minimizers for t ≥ 6. The construction alone disproves two stabilization conjectures of [Herrman and van Hintum](https://doi.org/10.1016/j.dam.2020.11.014). See §2 for the short argument. The continuous conjecture is numbered 11 in the journal and 12 in the [author version](https://arxiv.org/abs/1912.11560).

## What has been checked

| Claim | Evidence |
| --- | --- |
| Discrete counterexample for every s ≥ 3, Theorem 1.2 | Lean 4 proves the strict inequality and negates Conjecture 8 with upper density. |
| Continuous counterexample, Theorem 1.2 | Lean checks the covering and the scalar comparison. The area argument and the limiting density are proved in the text. |
| Exact minimum and periodic classification, Theorem 1.1 | Mathematical reductions in §§3–5 and exhaustive integer checks. A full Lean proof of this theorem is not provided. |
| Standard patterns, Proposition 5.1 | The periodic classification, an arithmetic argument and the check of all 20 slopes at strength five. |
| Truncated square tiling, Appendix A | Direct verification of two upper bounds, 15/62 and 13/108, on a different graph. Optimality on that graph is left open for these two cases. |

## Reproduce the integer checks

Use Python 3.10 or later from the repository root. No additional packages are needed.

```sh
python -I -B -X utf8 verify.py
```

Expect exit code zero and a final line beginning with `PASS`. The three local polynomial checks visit 328,944, 852,555 and 102,866 nodes. The uniform check for t ≥ 6 considers 101 profiles and visits 1,163 states. Of 14 terminal multisets, 12 force adjacent towers and two force the lattice neighbors. The construction samples at t = 4 through 34 are a regression test. Lemma 2.1 proves coverage for all strengths in its range.

## Check the formal statements

With Lean's toolchain manager installed, enter [formal](formal). The toolchain and dependency revisions are pinned. The first build needs access to the dependencies. Fetching the mathlib cache is optional.

```sh
cd formal
lake exe cache get
lake build Lattice
lake env lean Lattice.lean
lake env leanchecker -v Lattice
```

The project uses Lean 4.33.0 and [mathlib at db584cd](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d). For a direct compiler check in a prebuilt environment, set `LEAN_PATH` to the compiled dependency directories, include a fresh output directory, and compile this file into that directory as `Lattice.olean` before replay.

In namespace `DemandFour`, start with `Broadcast`, `upperDelta`, `upper_gap` and `refutation_limsup`. The last result negates eventual equality. The source prints the axiom dependencies of 18 declarations. The reported dependencies are `propext`, `Classical.choice` and `Quot.sound`. The replay should report `replaying Lattice`. Tests of the integer certificates and checks by the Lean kernel cover different claims.

## Build the article

From the repository root, run twice with pdfLaTeX and the AMS classes, Latin Modern, booktabs, TikZ, microtype and hyperref installed.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=paper paper/demand-four.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=paper paper/demand-four.tex
```

## Authorship and corrections

Anonymous. *Demand four on the square grid: exact broadcast densities and two counterexamples*. [Preprint](https://fivefoldlantern.github.io/papers/demand-four/).

A human proposed the research exercise. AI tools developed the arguments, generated the manuscript and wrote the proof and verification code. Independent human mathematical review and peer review are pending. Priority is not claimed. To report an error or relevant prior work, open an issue with the page number or theorem name and a reference or reproducible example.
