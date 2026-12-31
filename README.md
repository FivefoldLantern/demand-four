# Demand four on the square grid

**[Read the preprint](paper/demand-four.pdf)** · [LaTeX](paper/demand-four.tex) · [Lean statements](formal/Theorems.lean) · [Integer certificates](verify.py) · [BibTeX](citation.bib)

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
| Continuous counterexample, Theorem 1.2 | Lean proves the strict comparison and the right-hand limit using separated samples and a rounded shear. |
| Exact minimum and periodic classification, Theorem 1.1 | Lean proves the exact values and lower-density inequalities, periodic attainment, infeasibility at one and the classification at strengths six and above. The small-strength certificates use kernel reduction. |
| Standard patterns, Proposition 5.1 | The periodic classification, an arithmetic argument and the check of all 20 slopes at strength five. |
| Truncated square tiling, Appendix A | Direct verification of two upper bounds, 15/62 and 13/108, on a different graph. Optimality on that graph is left open for these two cases. |

## Reproduce the integer checks

Use Python 3.10 or later from the repository root. No additional packages are needed.

```sh
python -I -B -X utf8 verify.py
```

Expect exit code zero and a final line beginning with `PASS`. The three local polynomial checks visit 328,944, 852,555 and 102,866 nodes. The uniform check for t ≥ 6 considers 101 profiles and visits 1,163 states. Of 14 terminal multisets, 12 force adjacent towers and two force the lattice neighbors. The construction samples at t = 4 through 34 are a regression test. Lemma 2.1 proves coverage for all strengths in its range.

## Check the formal statements

The project uses Lean 4.33.0 and [mathlib at db584cd](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d). From the repository root, run the following in Bash with Lean's toolchain manager installed. The first build needs access to the pinned dependencies. Fetching the mathlib cache is optional.

```bash
cd formal
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env bash -ec '
  for file in *.lean Search/*.lean; do
    mod=${file%.lean}
    mod=${mod//\//.}
    case $mod in
      Engine|ProofTree|PolyData*|Checked*|Search.*)
        LEAN_PATH=.lake/build/lib/lean leanchecker -v "$mod" ;;
      *) leanchecker -v "$mod" ;;
    esac
  done
'
```

The full check can take several hours. Use a machine with several GiB of free memory. The commands limit worker concurrency and replay one module at a time. With an existing compiled dependency tree, the same kernel checks can be run by setting `LEAN_PATH` to the dependency directories and a fresh output directory, compiling each file in dependency order with `lean -j1 -o`, then running `leanchecker -v` on every module. Preserve the `Search` subdirectory in the output. For the discrete counterexample alone, `lake build Lattice` and `lake env leanchecker -v Lattice` suffice.

The starting points in namespace `DemandFour` are `theorem_11` in [Theorems](formal/Theorems.lean) and `theorem_12` in [Conclusions](formal/Conclusions.lean). Both declarations print their axiom dependencies. The expected list consists of `propext`, `Classical.choice` and `Quot.sound`. Each replay prints the module name.

* `exactValue` combines the upper-density infimum, periodic attainment and the lower-density inequality for every feasible set. The predicate `twoPeriods` uses a common positive axis period. `axes_of_independent` derives it from independent integer periods.
* `Small` proves `strength_one`, `exact_two`, `attained3` and `attained_large`. For strengths three through five, `Patch` bounds the signal from missing towers, `Balance` checks displacement cancellation, and `Global` transfers the local polynomial bound to lower density. The binary proof streams in `Search` and `Checked*` suggest only splits and terminal tests. `Sound` proves the packed integer evaluator correct, and `Facts3`, `Facts4` and `Facts5` check its input. The Lean and Python traversals have different branch orders and node counts. No Python result is assumed in Lean.
* `Tips.exact_large` handles every strength at least six. `TipSearch` checks an exhaustive search on 25 base-128 digits, `Profile` verifies the candidates, and `TipBridge` and `Tips` relate them to actual towers. `Mean` and `Charge` use translation-invariant averages along an ultrafilter attaining the lower density. At equality the common diagonal forces the same orientation at both successor towers, giving `periodic_classification`.
* `upper_gap` proves the discrete comparison and `refutation_limsup` negates eventual equality. In the plane, `Plane.density_eq` identifies the infimum of eventual bounds with the infimum of upper densities over locally finite sets. Sets with unbounded upper density contribute no finite bound. `Plane.continuous_limsup` proves both the strict inequality and the right-hand limit.

## Build the article

From the repository root, run twice with pdfLaTeX and the AMS classes, Latin Modern, booktabs, TikZ, microtype and hyperref installed.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=paper paper/demand-four.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=paper paper/demand-four.tex
```

## Authorship and corrections

Anonymous. *Demand four on the square grid: exact broadcast densities and two counterexamples*. [Preprint](https://fivefoldlantern.github.io/papers/demand-four/).

A human proposed the research exercise. AI tools developed the arguments, generated the manuscript and wrote the proof and verification code. Independent human mathematical review and peer review are pending. Priority is not claimed. To report an error or relevant prior work, open an issue with the page number or theorem name and a reference or reproducible example.
