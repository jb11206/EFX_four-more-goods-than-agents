# Complete EFX with four more goods than agents

For every **n ≥ 1**, every instance with **n agents, n + 4 indivisible goods**, and **nonnegative additive real valuations** admits a complete EFX allocation. Every good is assigned exactly once. EFX is checked after deletion of **any physical good** from another agent’s bundle, even a good that the observer values at zero.

| What you want to do | Start here |
|---|---|
| Read the theorem and the short hand proof | [Theorem and reading guide](THEOREM.md) · [Short proof (PDF)](proof/short-proof.pdf) |
| Audit the full argument and its cases | [Full manuscript (PDF)](proof/EFX_EXCESS_FOUR_MANUSCRIPT.pdf) · [Mathematical audit](proof/AUDIT.md) |
| Reproduce the checks and Lean build | [Verification guide](VERIFY.md) |
| Trace a claim through the paper and Lean | [Proof audit and review guide](LLM-GUIDE.md) · [Machine-readable proof map](proof-map.json) |
| Use the formal theorem | [Lean statement](lean/EFXExcessFour/Core.lean) · [Lean proof](lean/EFXExcessFour/MainProof.lean) · [Standalone file](lean/Playground.lean) |

The Python checks verify the specific finite inventories, inequalities, and case data the hand proof uses; they are not an independent proof of existence. All proof-specific source and check data are included. Lean, its pinned Mathlib dependencies, and Python are standard build dependencies, not additional proof archives.

## Verification record

An [external automated Lean verification receipt](https://isitsolved.com/lean/receipts/a50d7a635124), dated 8 December 2026, records a successful source build and audit of `EFXExcessFour.excess_four` at [commit `b1fc0737e6`](https://github.com/jb11206/EFX_four-more-goods-than-agents/tree/b1fc0737e66fdfd7d786b3e364358065dec322f4). It reports no admitted dependencies, no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and no `native_decide` in the audited theorem. Its scope is the audited theorem at that commit, not a separate standalone-file replay or human peer review. For the modular and standalone source replay, see the [GitHub Actions verification runs](https://github.com/jb11206/EFX_four-more-goods-than-agents/actions/workflows/verify.yml).
