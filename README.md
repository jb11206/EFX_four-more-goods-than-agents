# Complete EFX with four more goods than agents

For every **n ≥ 1**, every instance with **n agents, n + 4 indivisible goods**, and **nonnegative additive real valuations** admits a complete EFX allocation. Every good is assigned exactly once. EFX is checked after deletion of **any physical good** from another agent’s bundle, even a good that the observer values at zero.

| What you want to do | Start here |
|---|---|
| Read the theorem and the short hand proof | [Theorem and reading guide](THEOREM.md) · [Short proof (PDF)](proof/short-proof.pdf) |
| Audit the full argument and its cases | [Full manuscript (PDF)](proof/EFX_EXCESS_FOUR_MANUSCRIPT.pdf) · [Mathematical audit](proof/AUDIT.md) |
| Reproduce the checks and Lean build | [Verification guide](VERIFY.md) |
| Trace a claim through the paper and Lean | [LLM review guide](LLM-GUIDE.md) · [Machine-readable proof map](proof-map.json) |
| Use the formal theorem | [Lean statement](lean/EFXExcessFour/Core.lean) · [Lean proof](lean/EFXExcessFour/MainProof.lean) · [Standalone file](lean/Playground.lean) |

The Python checks verify the specific finite inventories, inequalities, and case data the hand proof uses; they are not an independent proof of existence. All proof-specific source and check data are included. Lean, its pinned Mathlib dependencies, and Python are standard build dependencies, not additional proof archives.
