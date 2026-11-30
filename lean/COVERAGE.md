# Source coverage and verification status

## Theorem

[MainProof.lean](EFXExcessFour/MainProof.lean) proves `excess_four : ExcessFourStatement`. The proof discharges the matching, path, source, guard and cut conditions through earlier lemmas. The result assumes only `n ≥ 1` and nonnegative additive real item values.

## Implemented chain

Each row identifies the modules corresponding to a stage of the proof.

| Manuscript portion | Main modules / endpoint |
| --- | --- |
| Exact physical EFX specification | `Core`; finite real sums, disjoint bundles, complete allocation and every one-good deletion |
| Perturbation | `Perturbation`; positive generic valuations preserve strict subset comparisons, and physical EFX transfers back |
| Lexicographic maximality, free goods, champions and cycles | `Maximal`, `Exchange`, `Cycles`, `Sources`, `PathExchange` |
| Two nonsingleton owners and terminal counting | `TwoNonsingleton`, `Inventory`, `Terminal`, `ProfileConstruction` |
| Opposing paths and the full fork | `ForkCompletion`, `ForkBranches`, `ThreeSources` |
| Marked edges, dead heads and nondead alternatives | `Marked*`, `SoleMarkedGraph`, `Nondead*`, `ZeroMarks` |
| Earliest anchor and favourite normalisation | `EarlyDead`, `TargetNormalization`, `NormalizedAnchor`, `TerminalAnchor` |
| Alternating cuts and two supported pairs | `AlternatingCuts`, `SourceSupportedCuts`, `TwoSupported*`, `TwoSupportedFinal` |
| No-second guard and initial source guard | `NoSecond*`, `OwnFavourite*`, `SourceDead*`, `SourceDeadCompletion` |
| Actual shared/private entries | `SharedEntries`, `InitialSharedEntry`, `NormalizedSharedReduction` |
| Shared-entry cut, source tests, residual guards and priority | `SharedEntryCut`, `SharedHolderTests`, `SharedGuardBounds`, `SharedPrivateGuards`, `SharedTripleMenus`, `SharedPriorities` |
| Supported-pair kernel | `OutsideMatching*`, `OutsideCurrentExtension`, `OutsideCapturedMatching`, `SharedSupportedCurrent`, `SharedSupportedHigh`, `SharedSupportedKernel` |
| Favourite exclusion, opposite targets, source swap and shared ancestry | `SharedFavouriteExclusion`, `SharedOpposite*`, `SharedUnique*`, `SharedSourceSwap`, `SharedFinalConsequences` |
| Actual final matching and its source table | `SingletonRows`, `FinalMatchingFamily`, `FinalMatchingInventory`, `FinalMatchingSupport`, `SourceAssembly`, `FinalSource*` |
| Favourite choice, triple guard and capture | `FinalFavourite*`, `FinalTripleGuard`, `FinalCapture`, `FinalCaptureInventory` |
| Released-singleton source tests and fixed-row improvement | `FinalOldTailMenus`, `FinalCapturedSourceTests`, `FinalRestoreTests` |
| Three old roots, two final paths and actual last allocation | `FinalCapturedPaths`, `FinalPairDispatch`, `FinalTwoPaths` |
| Full theorem assembly | `FinalMatchingWitness`, `FinalSharedMatching`, `MainProof` |

The independently recorded arithmetic module remains a collection of
conditional scalar implications. Those implications alone do not establish
the main theorem. The proof constructs the required actual allocations,
inventories, paths, cuts and inequalities in the structural modules above.

