# Theorem and human reading guide

## Claim

Let $N$ be a set of $n\geq 1$ agents and $G$ a set of $n+4$ labelled indivisible goods. Each agent $i$ has nonnegative item values $w_i(g)\in\mathbb R$ and values a bundle $S$ by $v_i(S)=\sum_{g\in S}w_i(g)$. There is a partition $(X_i)_{i\in N}$ of $G$ such that for all distinct agents $i,j$ and every $g\in X_j$,
$$
v_i(X_i)\geq v_i(X_j\setminus\{g\}).
$$
The quantifier includes goods with $w_i(g)=0$. Bundles are pairwise disjoint and cover every physical label. The theorem does not assume strict preferences.

In Lean the finite sets are represented by `Fin n` and `Fin (n + 4)`. The [definitions](lean/EFXExcessFour/Core.lean) and [theorem endpoint](lean/EFXExcessFour/MainProof.lean) are:
```lean
EFXExcessFour.excess_four : EFXExcessFour.ExcessFourStatement
```

## How to read the hand proof

1. **Start with the [short proof](proof/short-proof.pdf).** Its section and equation numbers differ from the full manuscript. Read the definitions and the argument on a counterexample before looking at the case tables.
2. **Follow the main reduction.** For a putative counterexample, first pass to positive generic values without changing any strict comparison needed for transfer. Maximise the old own-utility vector among partial EFX allocations. A successful complete allocation ends the argument; otherwise an admissible exchange that improves the first changed utility contradicts maximality.
3. **Check the terminal inventory.** The reductions reach three two-good bundles, an unallocated good, and singleton rows. The path and source arguments depend on who owns actual goods, not on item values alone.
4. **Use the [reconstruction](proof/proof-reconstruction.md) and [audit](proof/AUDIT.md) to inspect the cases.** The full numbering is in the [full manuscript](proof/EFX_EXCESS_FOUR_MANUSCRIPT.pdf). The [marked-edge](proof/case-audit/appendix-B.md), [anchor and guard](proof/case-audit/appendix-D.md), and [shared-entry](proof/case-audit/appendix-E.md) notes explain which deletion comparisons and paths each construction uses. In D.4.1 the alternating path starts at an unmatched source; it is not an extra self-matched row.
5. **Check the final matching and transfer.** Appendix G of the full manuscript is a shorter ending with explicit dependencies; it is not independent of the earlier lemmas. The final contradiction is in the generic game, and the perturbation transfer yields EFX in the original nonnegative game.

The [TeX for the short proof](proof/short-proof.tex), [full TeX](proof/EFX_EXCESS_FOUR_MANUSCRIPT.tex), check scripts, and their data are included. Use [VERIFY.md](VERIFY.md) for reproducibility and [the Lean coverage map](lean/COVERAGE.md) for the formal counterparts of the proof stages.
