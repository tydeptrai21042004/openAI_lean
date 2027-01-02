# Building

Requirements: `elan`; the toolchain is fixed in `lean-toolchain`, Mathlib in `lakefile.toml`.

```
lake exe cache get
lake build
```

## State

All files compile without errors with the pinned Lean and Mathlib. The warnings are about deprecated names and style; they do not affect the proofs.

`scripts/kaggle_cell.txt` is one Kaggle cell which installs Lean, clones the repository, compiles every file and checks that none is missing.

## The order of the files

In this order every file comes after the files which it imports. It is useful when Mathlib is updated: build the files one after the other, for example
`lake build TrilinearHilbert.Compat`, and correct the first error of each before going on.

| Step | Target `TrilinearHilbert.…` | Lines |
|---|---|---|
| 1 | `Section03.FiniteTools` | 1838 |
| 2 | `Section03.Lemma3_1_and_3_3` | 2291 |
| 3 | `Section07.Lemma7_1` | 1482 |
| 4 | `Classical.MaximalTheorems` | 1716 |
| 5 | `Compat` | 42 |
| 6 | `Section10.ParameterOrder` | 510 |
| 7 | `Section05.Lemma5_3_Telescope` | 387 |
| 8 | `Section03.CompressionStages` | 1565 |
| 9 | `Section05.Summation` | 343 |
| 10 | `Section03.Lemma3_2` | 935 |
| 11 | `Section03.Lemma3_4` | 6226 |
| 12 | `Section04.Tools` | 1803 |
| 13 | `Section04.Lemma4_2` | 1457 |
| 14 | `Section08.Lemma8_2_and_8_4_to_8_6` | 1880 |
| 15 | `Statement.Theorem1_1` | 1765 |
| 16 | `Section02.OuterReduction` | 6074 |
| 17 | `Section04.CubeForms` | 3306 |
| 18 | `Section06.Lemma6_2_and_6_4` | 1747 |
| 19 | `Section04.Theorem4_7` | 1829 |
| 20 | `Section04.Charts` | 5158 |
| 21 | `Section04.Lemma4_8` | 2282 |
| 22 | `Section04.Lemma4_5` | 1619 |
| 23 | `Section03.Lemma3_5` | 1172 |
| 24 | `Section04.Lemma4_3` | 2474 |
| 25 | `Section04.Lemma4_4` | 1041 |
| 26 | `Section04.Lemma4_9_Chart` | 1599 |
| 27 | `Section04.Lemma4_11` | 2463 |
| 28 | `Section04.Lemma4_6` | 1816 |
| 29 | `Section04.Lemma4_10` | 943 |
| 30 | `Section04.Lemma4_9` | 1281 |
| 31 | `Section04.Lemma4_12` | 2862 |
| 32 | `Section05.Lemma5_4` | 1412 |
| 33 | `Section05.Lemma5_5` | 1529 |
| 34 | `Section10.BaseExpansion` | 579 |
| 35 | `Section05.Lemma5_1` | 6654 |
| 36 | `Section05.Lemma5_7_Scales` | 1958 |
| 37 | `Section05.Corollary5_2` | 1613 |
| 38 | `Section05.Lemma5_3` | 2644 |
| 39 | `Section05.Proposition5_6` | 6687 |
| 40 | `Section05.Lemma5_7` | 1442 |
| 41 | `Section05.Proposition5_8` | 2790 |
| 42 | `Section06.Lemma6_5` | 941 |
| 43 | `Section06.Lemma6_1` | 2630 |
| 44 | `Section06.Lemma6_6` | 2399 |
| 45 | `Section06.Lemma6_7` | 1738 |
| 46 | `Section06.Proposition6_8` | 3132 |
| 47 | `Section07.Lemma7_3` | 1706 |
| 48 | `Section08.Lemma8_7_and_8_8` | 1579 |
| 49 | `Section08.Proposition8_9` | 1342 |
| 50 | `Section08.Lemma8_1` | 1476 |
| 51 | `Section08.Lemma8_11_and_8_12` | 1308 |
| 52 | `Section09.Lemma9_1_Counting` | 5227 |
| 53 | `Section09.Lemma9_1` | 3513 |
| 54 | `Section09.Proposition9_3_GroupSums` | 752 |
| 55 | `Section09.Proposition9_2` | 3963 |
| 56 | `Section08.Lemma8_3` | 1664 |
| 57 | `Section09.Equation29` | 1384 |
| 58 | `Section09.Proposition9_3` | 1631 |
| 59 | `Section09.Equation33` | 3387 |
| 60 | `Section09.Proposition9_3_Cells` | 2465 |
| 61 | `Section08.ModeCounting` | 1958 |
| 62 | `Section06.Lemma6_9` | 2076 |
| 63 | `Section06.Lemma6_3` | 2652 |
| 64 | `Section06.SegmentLocalization` | 1569 |
| 65 | `Section07.Lemma7_4` | 1229 |
| 66 | `Section07.Lemma7_2` | 6672 |
| 67 | `Section07.SideStacks` | 2008 |
| 68 | `Section07.Proposition7_5` | 4076 |
| 69 | `Section02.Lemma2_1` | 618 |
| 70 | `Section10.ActiveEstimate` | 2713 |
| 71 | `Section07.Uses` | 4580 |
| 72 | `Section08.ModeExistence` | 2119 |
| 73 | `Section08.ModeOutputs` | 1565 |
| 74 | `Section08.Sides` | 2270 |
| 75 | `Section08.PairBlocks` | 1750 |
| 76 | `Section08.SidePairs` | 2410 |
| 77 | `Section08.Leaf` | 3216 |
| 78 | `Section10.Parameters` | 3845 |
| 79 | `Section04.Theorem4_7_Nilmanifold` | 1463 |
| 80 | `InverseTheorem.Bogolyubov` | 980 |
| 81 | `InverseTheorem.LocalHomomorphism` | 432 |
| 82 | `InverseTheorem.QuadraticPhase` | 1041 |
| 83 | `InverseTheorem.BohrCorrelation` | 463 |
| 84 | `InverseTheorem.Nilmanifold` | 1044 |
| 85 | `Main` | 34 |
| 86 | `Hartley.Transfer` | 847 |
| 87 | `Hartley.Main` | 152 |
| 88 | `Hartley.Clarkson` | 530 |
| 89 | `Hartley.Spectral` | 103 |
| 90 | `Hartley.Slopes` | 225 |
| 91 | `Hartley.Demeter` | 407 |
| 92 | `Hartley.Family` | 375 |
| 93 | `Hartley.Bilinear` | 488 |
| 94 | `Hartley.Sharp` | 98 |

## After the build

`lake build Audit` prints the axioms of the main results. Only `propext`, `Classical.choice` and `Quot.sound` should occur. `main_theorem` has no hypothesis,
so this list is the complete list of what is assumed.
