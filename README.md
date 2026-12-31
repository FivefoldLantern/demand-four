# Demand four on the square grid

**[Read the preprint](paper/demand-four.pdf)** · [LaTeX](paper/demand-four.tex) · [Lean statements](formal/AllClaims.lean) · [Integer certificates](verify.py) · [BibTeX](citation.bib)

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
| Standard patterns, Proposition 5.1 | Lean proves the equivalence for every positive strength, including failure at all 20 slopes modulo 20 at strength five. |
| Truncated square tiling, Appendix A | Lean proves the upper bounds 15/62 and 13/108 from the two hexadecimal words, graph distances and square-count limits. Optimality on that graph is left open for these two cases. |
| Integer certificates and numerical tables | Lean checks the orbit expansions, exact constraints, ordered call counts, tip census, finite examples and reception histograms. |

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
      Engine|ProofTree|PolyData*|Checked*|Search.*|CallTree|CallData*|OctagonData|ResidueCheck|Residues)
        LEAN_PATH=.lake/build/lib/lean leanchecker -v "$mod" ;;
      *) leanchecker -v "$mod" ;;
    esac
  done
  LEAN_PATH=.lake/build/lib/lean leanchecker -v Survey
'
```

The full check can take several hours. Allow more than 10 GiB of free memory and sufficient virtual memory for the largest check. A replay of the tip census alone used about 9.6 GiB on the verification machine. If several modules run concurrently their peak allocations can overlap. The commands limit worker concurrency. The final command selects all 214 modules under the Survey prefix. Check that each appears in the replay log. With an existing compiled dependency tree, the same kernel checks can be run by setting `LEAN_PATH` to the dependency directories and a fresh output directory, compiling each file in dependency order with `lean -j1 -o`, then running `leanchecker -v` on every module. Preserve the `Search` and `Survey` subdirectories in the output. For the discrete counterexample alone, `lake build Lattice` and `lake env leanchecker -v Lattice` suffice.

The starting points in namespace `DemandFour` are `theorem_11` in [Theorems](formal/Theorems.lean) and `theorem_12` in [Conclusions](formal/Conclusions.lean). Both declarations print their axiom dependencies. The expected list consists of `propext`, `Classical.choice` and `Quot.sound`. Each replay prints the module name.

* `exactValue` combines the upper-density infimum, periodic attainment and the lower-density inequality for every feasible set. The predicate `twoPeriods` uses a common positive axis period. `axes_of_independent` derives it from independent integer periods.
* `Small` proves `strength_one`, `exact_two`, `attained3` and `attained_large`. For strengths three through five, `Patch` bounds the signal from missing towers, `Balance` checks displacement cancellation, and `Global` transfers the local polynomial bound to lower density. The binary proof streams in `Search` and `Checked*` suggest only splits and terminal tests. `Sound` proves the packed integer evaluator correct, and `Facts3`, `Facts4` and `Facts5` check its input. This binary traversal differs from the Python traversal. A second Lean check counts the ordered multiway traversal described below. Neither proof assumes a Python result.
* `Tips.exact_large` handles every strength at least six. `TipSearch` checks an exhaustive search on 25 base-128 digits, `Profile` verifies the candidates, and `TipBridge` and `Tips` relate them to actual towers. `Mean` and `Charge` use translation-invariant averages along an ultrafilter attaining the lower density. At equality the common diagonal forces the same orientation at both successor towers, giving `periodic_classification`.
* `upper_gap` proves the discrete comparison and `refutation_limsup` negates eventual equality. In the plane, `Plane.density_eq` identifies the infimum of eventual bounds with the infimum of upper densities over locally finite sets. Sets with unbounded upper density contribute no finite bound. `Plane.continuous_limsup` proves both the strict inequality and the right-hand limit.

### Additional statements and checks

[AllClaims](formal/AllClaims.lean) imports the full project and prints the axiom dependencies of the main and supporting results. The verification scope in Appendix B of the PDF describes an earlier stage. The current sources include both the classification and Appendix A.

* [Standard](formal/Standard.lean) proves `proposition_51`. [Support](formal/Support.lean) identifies the finite signal sum, proves that the residue vectors are exact, and handles finite additions to an optimal set. [GridFacts](formal/GridFacts.lean) and [Capping](formal/Capping.lean) give exact diamond sizes and signal masses, the example in Figure 1 and an explicit strength-five comparison at density 1/18. [ResidueCheck](formal/ResidueCheck.lean) validates the offset order in each of the 31 sample histograms, including distinctness, the matrix residues and all weights.
* [PlaneCount](formal/PlaneCount.lean) proves a linear boundary estimate and the full lattice density limit. [PlaneSquare](formal/PlaneSquare.lean) proves the finite-square lower bound by separating the two colors of a mesh. [Tiling](formal/Tiling.lean) proves coverage and disjointness of diamond interiors and checks the rescaling formula.
* [PolynomialLemma](formal/PolynomialLemma.lean) specializes the verified inequalities to the exact patch constraints in Lemma 3.1. The three `IntegerTable` files expand distinct orbit images and compare each coefficient with the packed input. The score is twice the polynomial, with both orientations of each pair. [Marginals](formal/Marginals.lean) gives the monotone exclusions and lexicographic displacement check. [Strip](formal/Strip.lean) bounds the error in a finite box explicitly.
* [CallTree](formal/CallTree.lean) and [Survey](formal/Survey) check the counts in Table 1. Each internal record gives a proposed row. Lean checks the deficits, candidate counts, minimum score and tie break, then consumes the complete choice mask in increasing order. A terminal record supplies a row with a shortfall or uses the objective bound. `table_calls` assembles the three totals. These are counts for the Lean transcription of the traversal. The Python interpreter and its mutation and timing behavior are outside the proof.
* [TipCensus](formal/TipCensus.lean) groups the explored multisets, preserving multiplicities. [TipLemma](formal/TipLemma.lean) proves Lemma 4.1 under its no-adjacency hypothesis and gives the separation and neighbor conclusions at equality. [Periods](formal/Periods.lean) proves the periodic reduction with a boundary cost. [Cycle](formal/Cycle.lean) proves the finite-cell charge identity and inequalities.
* [OctagonData](formal/OctagonData.lean) counts the two words and the 124 and 108 receiver classes. [OctagonBounds](formal/OctagonBounds.lean) proves that the counts equal sums of signals at shortest-path distances on the infinite graph. Neighbor searches keep actual vertices distinct and reduce only the tower lookup. The density computation counts all four vertices of each small square.

## Build the article

From the repository root, run twice with pdfLaTeX and the AMS classes, Latin Modern, booktabs, TikZ, microtype and hyperref installed.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=paper paper/demand-four.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=paper paper/demand-four.tex
```

## Authorship and corrections

Anonymous. *Demand four on the square grid: exact broadcast densities and two counterexamples*. [Preprint](https://fivefoldlantern.github.io/papers/demand-four/).

A human proposed the research exercise. AI tools developed the arguments, generated the manuscript and wrote the proof and verification code. Independent human mathematical review and peer review are pending. Priority is not claimed. To report an error or relevant prior work, open an issue with the page number or theorem name and a reference or reproducible example.
