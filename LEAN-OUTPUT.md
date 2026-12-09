# Lean output

From the repository root, run `bash lean/scripts/verify.sh` on the pinned toolchain. The theorem and transitive axioms printed for both the modular proof and standalone proof should be:

```text
EFXExcessFour.excess_four : EFXExcessFour.ExcessFourStatement
'EFXExcessFour.excess_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [statement definition](lean/EFXExcessFour/Core.lean) and [theorem](lean/EFXExcessFour/MainProof.lean) express the precise mathematical claim. See [VERIFY.md](VERIFY.md) for what each check does.

## Public source replays

The [GitHub Actions verification runs](https://github.com/jb11206/EFX_four-more-goods-than-agents/actions/workflows/verify.yml) record the exact checked commit, date, Lean version, source SHA-256 hashes (including `lean/Playground.lean`), and both axiom reports. Only a successful completed run constitutes a new replay record; the expected output above is not itself a dated execution log.
