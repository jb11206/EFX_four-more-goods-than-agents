# Verify the theorem

## Hand proof and finite checks

From the repository root, use Python 3.10 or newer:
```sh
python3 proof/check_short.py
python3 proof/check_tables.py
python3 proof/check_capture.py
python3 proof/case-audit/check_cases.py
```
These check the listed arithmetic implications, the named capture rankings, the case inventories, and the manuscript tables. They are not a search over valuation profiles and do not replace the coverage argument in the paper. Read the section called “Checks of the main reductions” in the [mathematical audit](proof/AUDIT.md) to see where each human obligation enters.

The PDFs are ready to read; rebuilding them is optional. In a LaTeX environment with the standard packages declared in the two sources, run from `proof/`:
```sh
latexmk -pdf short-proof.tex
latexmk -pdf EFX_EXCESS_FOUR_MANUSCRIPT.tex
```
The bibliography contains plain identifiers, not outbound links. The PDF figures and cross-references are internal.

## Lean theorem and reproducibility

Use Lean **4.36.0** and the exact Mathlib revision pinned in [lakefile.lean](lean/lakefile.lean) and [lake-manifest.json](lean/lake-manifest.json). The first build requires the standard pinned Lean and Mathlib dependencies unless they are already installed. No other companion repository is needed. The two Lake files contain the package-manager settings for those dependencies.

Prerequisites: Bash, Python 3.10 or newer, Git and [elan](https://github.com/leanprover/elan). Network access and disk space are needed for the initial dependency installation.

From the repository root:

1. Install the pinned Lean toolchain:
   ```sh
   elan toolchain install leanprover/lean4:v4.36.0
   ```
2. Fetch the pinned Mathlib cache:
   ```sh
   (cd lean && lake exe cache get)
   ```
3. Run the verification script:
   ```sh
   bash lean/scripts/verify.sh
   ```

The script checks deterministic regeneration, builds the modular and standalone targets with warnings as errors, replays the standalone environment using Lean’s `leanchecker`, and checks the transitive axiom list at the final theorem in both representations. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The modular endpoint is [MainProof.lean](lean/EFXExcessFour/MainProof.lean). [Playground.lean](lean/Playground.lean) imports only Mathlib, not a local project module. The generator should reproduce its bytes exactly. See [Lean output](LEAN-OUTPUT.md) for the theorem and axiom lines to check.
