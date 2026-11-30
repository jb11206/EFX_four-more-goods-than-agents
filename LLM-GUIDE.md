# Review guide for a language model or automated reader

This is a guide to the same proof source a human reads, not a separate argument. A model’s assessment is not a verification result.

## Start with small files

1. Read [THEOREM.md](THEOREM.md), then the definition `ExcessFourStatement` in [Core.lean](lean/EFXExcessFour/Core.lean). Check cardinality, nonnegativity, disjointness, coverage, and the all-physical-deletions quantifier.
2. Read [proof-map.json](proof-map.json) for exact files, declaration names and import dependencies. Trace `excess_four` backwards from [MainProof.lean](lean/EFXExcessFour/MainProof.lean): `generic_existence_implies_nonnegative` transfers the generic theorem; the generic contradiction uses a normalised anchor, ranked shared data, shared final consequences and the final matching.
3. Use [the coverage table](lean/COVERAGE.md) to select a small module. Use the [short TeX](proof/short-proof.tex) for text search and the [full TeX](proof/EFX_EXCESS_FOUR_MANUSCRIPT.tex) for manuscript labels such as `eq:` and `lem:`. [Proof reconstruction](proof/proof-reconstruction.md) uses the full edition’s numbering. Do not assume the short and full editions share section numbers.
4. Read `Playground.lean` only when a single-file build is needed. It is generated; for review prefer the modular files. Its `Original module:` markers identify the corresponding module.

## What a useful review should report

- State the precise claim, input hypotheses, and which part was examined. Cite a repository path and theorem, label, or section for each claim.
- Check allocation proposals as physical partitions: no reused or omitted goods, distinct paths where needed, and the actual old and new bundles in each deletion inequality. For a partial exchange, identify the first changed utility in the specified priority and show that it strictly increases.
- Keep three kinds of evidence separate: the hand derivation, the finite arithmetic or inventory checks, and the Lean kernel proof. A passing script on listed cases does not prove coverage; a theorem declaration in a file does not prove that Lean accepted that file.
- If a step seems wrong, give the exact location, the standing hypotheses, and the unsupported implication or counterexample.
- Distinguish internal positive generic assumptions from the final theorem. Check that the final conclusion retains non-generic profiles and zero-valued deletions.

See [VERIFY.md](VERIFY.md) for executable checks and exactly what they establish.
