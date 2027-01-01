# From the paper to the code

Paper: OpenAI, *An L³ bound for the trilinear Hilbert transform*.

All files compile, and `main_theorem` has no hypothesis. Theorem 4.7, which the paper cites, is proved in `InverseTheorem/`.

## Numbered results

| Paper | Lean declaration | File in `TrilinearHilbert/` |
|---|---| --- |
| **Theorem 1.1** | `main_theorem` | `Main.lean` |
| Lemma 2.1 | `lemma_2_1` (the proof of the theorem uses only the cases `local_q_bound`, `HI_two_L1`) | `Section02/Lemma2_1.lean`, `Section02/OuterReduction.lean`, `Section04/Lemma4_11.lean` |
| Theorem 2.2 | `theorem_2_2` | `Section10/Parameters.lean` |
| Proposition 2.3 | `proposition_2_3` | `Section10/Parameters.lean` |
| Lemma 2.4 (reduction of Theorem 1.1) | `outer_uniform_of_normalized`, `full_main_of_normalized`, `main_of_base_expansion` | `Section02/OuterReduction.lean`, `Section10/BaseExpansion.lean` |
| Lemma 3.1 | `lemma_3_1`; the remarks around it: `spatial_packing`, `union_fraction` | `Section03/Lemma3_1_and_3_3.lean` |
| Lemma 3.2 | `lemma_3_2` | `Section03/Lemma3_2.lean` |
| Lemma 3.3 | `lemma_3_3` | `Section03/Lemma3_1_and_3_3.lean` |
| Lemma 3.4 | `lemma_3_4` | `Section03/Lemma3_4.lean` |
| Lemma 3.5 | `height_bins_count`, `scales_count`, `scale_sum`; suprema and Euclidean norms: `sup_mem_evals`, `euclid_bins`, `euclid_scales`, `euclid_sum` | `Section03/Lemma3_5.lean` |
| Definition 4.1 | `Atom`, `Cx` | `Section04/Lemma4_2.lean`, `Section04/Theorem4_7.lean` |
| Lemma 4.2 | `Cx.conj`, `Cx.mul`, `Cx.scale`, `translate_exists`; several variables: `lemma_4_2_multivariable` | `Section04/Lemma4_2.lean`, `Section04/Theorem4_7.lean`, `Section05/Lemma5_7_Scales.lean` |
| Lemma 4.3 | `lemma_4_3` | `Section04/Lemma4_3.lean` |
| Lemma 4.4 | `lemma_4_4` | `Section04/Lemma4_4.lean` |
| Lemma 4.5 | `lemma_4_5` | `Section04/Lemma4_5.lean` |
| Lemma 4.6 | `lemma_4_6_first`, `lemma_4_6_second` | `Section04/Lemma4_6.lean` |
| **Theorem 4.7**, in the words of the paper | statement `LengSahSawhneyNilmanifold`, proof `InverseU3.lengSahSawhneyNilmanifold` | `Section04/Theorem4_7_Nilmanifold.lean`, `InverseTheorem/Nilmanifold.lean` |
| Theorem 4.7 in Malcev coordinates (p. 24) | statement `LengSahSawhney`, proof `InverseU3.lengSahSawhney` | `Section04/Theorem4_7.lean`, `InverseTheorem/Nilmanifold.lean` |
| Lemma 4.8 | `cube_L2_circle`, `unorm_add_L2`, `unorm_ext16_le` | `Section04/Lemma4_8.lean` |
| Lemma 4.9 | `lemma_4_9` | `Section04/Lemma4_9.lean` |
| Lemma 4.10 | `lemma_4_10` | `Section04/Lemma4_9.lean` |
| Lemma 4.11 | `lemma_4_11_first`, `HI_two_L1` | `Section04/Lemma4_11.lean` |
| Lemma 4.12 | `lemma_4_12` | `Section04/Lemma4_12.lean` |
| Lemma 5.1 | `lemma_5_1` | `Section05/Lemma5_1.lean` |
| Corollary 5.2 | `corollary_5_2` | `Section05/Corollary5_2.lean` |
| Lemma 5.3 | `estimate_7`, `replace_two` | `Section05/Lemma5_3.lean` |
| Lemma 5.4 | `lemma_5_4` | `Section05/Lemma5_4.lean` |
| Lemma 5.5 | `lemma_5_5_tuple`, `lemma_5_5_limit` | `Section05/Lemma5_5.lean` |
| Proposition 5.6 | `prop_5_6`, `prop_5_6_tuple` | `Section05/Proposition5_6.lean` |
| Lemma 5.7 | `lemma_5_7_count`, `lemma_5_7_sum` | `Section05/Lemma5_7.lean` |
| Proposition 5.8 | `prop_5_8_tuple` | `Section05/Proposition5_8.lean` |
| Lemma 6.1 | `lemma_6_1` | `Section06/Lemma6_1.lean` |
| Lemma 6.2 | `path_endpoints` | `Section06/Lemma6_2_and_6_4.lean` |
| Lemma 6.3 | `data_changes`, `colour_antitone`, `colour_lt`, `exceptional_roots` | `Section06/Lemma6_3.lean` |
| Lemma 6.4 | `mask_inclusion`, `mask_neighbor_closure`, `mask_short_path`, `mask_separation` | `Section06/Lemma6_2_and_6_4.lean` |
| Lemma 6.5 | `lemma_6_5` | `Section06/Lemma6_5.lean` |
| Lemma 6.6 | `lemma_6_6` | `Section06/Lemma6_6.lean` |
| Lemma 6.7 | `lemma_6_7` | `Section06/Lemma6_7.lean` |
| Proposition 6.8 | `proposition_6_8` | `Section06/Proposition6_8.lean` |
| Lemma 6.9 | `lemma_6_9_closed` | `Section06/Lemma6_9.lean` |
| Lemma 7.1 | `lemma_7_1` | `Section07/Lemma7_1.lean` |
| Lemma 7.2 | `lemma_7_2` | `Section07/Lemma7_2.lean` |
| Lemma 7.3 | `lemma_7_3`, `lemma_7_3_shared` | `Section07/Lemma7_3.lean` |
| Lemma 7.4 | `lemma_7_4` | `Section07/Lemma7_4.lean` |
| Proposition 7.5 | `prop_7_5` | `Section07/Proposition7_5.lean` |
| Lemma 8.1 | `lemma_8_1` | `Section08/Lemma8_1.lean` |
| Lemma 8.2 | `exceptional_blocks`, `tiny_of_mem` | `Section08/Lemma8_2_and_8_4_to_8_6.lean` |
| Lemma 8.3 | `height_stabilization` | `Section08/Lemma8_3.lean` |
| Lemma 8.4 | `coherence`, `core_const`, `core_coherence`, `core_upper_density` | `Section08/Lemma8_2_and_8_4_to_8_6.lean` |
| Lemma 8.5 | `entry_rank_summation`, `harmonic_le_one_add_log` | `Section08/Lemma8_2_and_8_4_to_8_6.lean` |
| Lemma 8.6 | `bad_density_chains` | `Section08/Lemma8_2_and_8_4_to_8_6.lean` |
| Lemma 8.7 | `lemma_8_7` | `Section08/Lemma8_7_and_8_8.lean` |
| Lemma 8.8 | `lemma_8_8` | `Section08/Lemma8_7_and_8_8.lean` |
| Proposition 8.9 | `prop_8_9` | `Section08/Proposition8_9.lean` |
| Lemma 8.10 | `rep_mem`, `rep_hereditary`, `rep_nonadjacent`, `rep_separated` | `Section08/Lemma8_2_and_8_4_to_8_6.lean` |
| Lemma 8.11 | `lemma_8_11` | `Section08/Lemma8_11_and_8_12.lean` |
| Proposition 8.12 | `prop_8_12` | `Section08/Lemma8_11_and_8_12.lean` |
| Lemma 9.1 | `lemma_9_1` | `Section09/Lemma9_1.lean` |
| Proposition 9.2 | `prop_9_2` | `Section09/Proposition9_2.lean` |
| Proposition 9.3 | `prop_9_3` | `Section09/Proposition9_3.lean` |
| Section 10.2 (retained cells) | `retained_bound` | `Section10/Parameters.lean` |
| Section 10.3 (parameters) | `num_goal` | `Section10/Parameters.lean` |
| Section 10.4 (base expansion) | `remaining_of_active`, `expansion_of_active` | `Section10/ActiveEstimate.lean` |
| Weighted maximal theorem (cited in 7.1) | `scalar_input` | `Classical/MaximalTheorems.lean` |
| Rubio de Francia extrapolation (cited in 7.1) | `rdf_input` | `Classical/MaximalTheorems.lean` |

Theorem 2.2 and Proposition 2.3 take `LengSahSawhney` as an argument; `InverseU3.lengSahSawhney` supplies it.

# Files

Each file has a numbered list of its parts at the beginning; the tables below repeat it.

## `Statement/` — The operator and the statement of Theorem 1.1

**`Theorem1_1.lean`** — The operator and the statement of Theorem 1.1

1. §2 — definition of the four-linear local form
2. Section 2: grid cells, admissible kernels and local forms
3. Bounded trilinear extension
4. Theorem 1.1
5. Extension bridge
6. Independent local cancellation for the trilinear Hilbert transform
7. Independent quantitative cancellation at the singularity
8. Uniform control of the symmetrized kernel near t = 0
9. The O(|t|) hypothesis follows from global Lipschitz control
10. Exact Schwartz -> uniform size bridge
11. §1–2: pointwise sign convention for t ↦ -t
12. Algebraic symmetrization of the integrand
13. The sign convention of the truncated operator
14. Truncation sign
15. Schwartz principal value
16. Principal value
17. Schwartz spatial `L1`
18. Schwartz operator
19. Main goal

## `Section02/` — The outer reduction

**`Lemma2_1.lean`** — Lemma 2.1 of the paper (p. 4): the local absolute estimate

**`OuterReduction.lean`** — Lemma 2.4: the local forms and the outer reduction

1. Measurability of grid cells
2. The local form and its absolute bound
3. Outer kernel
4. Outer partition
5. Local norms and the maximal function
6. Outer lattices
7. Outer kernel cells
8. Outer rescaled cancellation
9. Reduction of Theorem 1.1 to compactly supported inputs
10. Outer scale limit
11. Outer smooth cutoffs
12. The local estimate at a finite depth
13. The least constant in the local estimate
14. Pair integral
15. The local form on `L²` inputs
16. The local estimate with equal exponents
17. Stopping packing
18. Lemma 2.4: nested intervals and first stops
19. Outer sparse
20. Outer normalization
21. Outer recursion
22. Lemma 2.4 (p. 5): the absorption argument
23. Outer concrete window

## `Section03/` — Packing, projections, compression, height bins

**`CompressionStages.lean`** — Lemma 3.4: refits and stages

1. Accuracy tail
2. Compression assembly
3. Error rows
4. Stage projection bridge
5. Cut refit
6. Stage refit
7. Compression maximal
8. Measured maximal
9. `L2` moment assembly

**`FiniteTools.lean`** — Finite combinatorics and linear algebra for Section 3

1. Lemma 3.4: finite row error after coefficient stopping
2. Lemma 3.4: removing the assumed finite Cauchy--Schwarz premise
3. Lemma 3.3: square variation of a single nested projection family
4. Lemma 3.3: adaptive-row Bessel assembly and a finite level bound
5. Lemma 9.1: the exact common-neighbor / second-moment step
6. Independent finite prefix combinatorics (preparation for Lemma 3.3)
7. Constructive binary-prefix decomposition (Lemma 3.3)
8. Lemma 3.3: each dyadic block length occurs at most once
9. bounded aligned block indices for binary prefixes
10. Operator-valued dyadic prefixes without commutativity
11. unconditional grouping of a dyadic prefix by common widths
12. Lemma 9.1: exact four-step walk counting and an energy lower bound
13. Arbitrarily many simultaneous stopping families
14. §3.2: elementary private-coordinate algebra
15. Lemma 3.2: pointwise private-coordinate Gram lower estimate
16. Lemma 3.2: two-sided quantitative finite private-column bounds
17. §2: scalar absorption and telescoping reductions
18. Lemma 3.4: exact finite path-label energy budget

**`Lemma3_1_and_3_3.lean`** — Lemmas 3.1 and 3.3: packing, nested projections

1. Generic dyadic groups
2. Normed dyadic prefix
3. Normed prefix products
4. Hilbert prefix energy
5. Projection products with a finite horizon
6. Lemma 3.1: scalar finite-generation packing
7. Lemma 3.4 (pp. 12–13): the coefficient errors of vector rows
8. Attempt tree packing
9. Lemma 3.1: packing
10. `L2` projection
11. Compression refit
12. Hilbert log bound
13. Lemma 3.3: statement
14. Lemma 3.3: submodules
15. Lemma 3.3: assembly
16. Refining cuts
17. Compression moments
18. Compression measure bridge
19. Compression energy split
20. Stopping energy
21. Stopping partition
22. Section 3.1 (pp. 6-7): spatial packing, and the remark after Lemma 3.1

**`Lemma3_2.lean`** — Lemma 3.2: private columns, and the stopping rule

1. Lemma 3.2: columns with private coordinates
2. Private refit
3. Scalar moment
4. Lemma 3.2: assembly
5. Lemma 3.4: the stopping rule for the averages
6. Stopping budget

**`Lemma3_4.lean`** — Lemma 3.4: compression

1. Compression column energy
2. Birth supported columns
3. Local birth bridge
4. Separated rows
5. Integrated rows

**`Lemma3_5.lean`** — Lemma 3.5: height bins

1. Lemma 3.5 (1) of the manuscript (p. 13): height bins
2. Lemma 3.5 (2) and (3) of the manuscript (p. 13)
3. Lemma 3.5 of the manuscript (p. 13): explicit constant and the two additions
4. Fourth moment
5. Lemma 3.5: covers by packets

## `Section04/` — Quadratic charts and local detection

**`Charts.lean`** — Chart tools: phases, returns, projectors

1. Return covariance
2. Chart translation
3. Lattice support
4. Return threshold
5. Actual short returns
6. Lemma 4.3 (p. 18): integer dual vectors and the slow projector
7. Exact phase splitting
8. Inverse transfer
9. The interface of the inverse theorem with uniform constants

**`CubeForms.lean`** — Cube forms and the mesh limit

1. Energy
2. Interval
3. Changes of variables
4. Mesh limit
5. Lemma 4.9: from continuous functions to bounded functions
6. Lemma 4.9: approximation by bounded continuous functions

**`Lemma4_10.lean`** — Lemma 4.10 of the manuscript (p. 26): the structured, uniform and `L¹` decomposition

1. Lemma 4.10 of the manuscript (p. 26): the structured, uniform and `L¹` decomposition
2. Lemma 4.10 (p. 26): the `L¹`-duality bound `‖h‖_∞ ≤ σ⁻¹`
3. Lemma 4.10 on `L²` (p. 26)
4. Lemma 4.10 on an interval (p. 26)
5. Lemma 4.10 for chart atoms

**`Lemma4_11.lean`** — Lemma 4.11 of the manuscript (p. 27), first bound: the generalized von Neumann estimate

1. The local form `H_I` (p. 4); Lemma 2.1 at the endpoint `(1, 1, ∞, ∞)`; Lemma 4.11, second bound
2. Lemma 4.11 of the manuscript (p. 27), first bound: the generalized von Neumann estimate
3. Lemma 4.11, first bound: from slots and Fourier modes to the circle averages
4. Lemma 4.11, first bound: absolutely convergent kernels and `L²` inputs (p. 27)
5. Lemma 4.11, first bound, for the local form `H_I` (p. 27)
6. Lemma 4.11: the Fourier series of the kernel (p. 27)

**`Lemma4_12.lean`** — Lemma 4.12

1. Lemma 4.12: the normalized four-linear form and its absolute estimates
2. Lemma 4.12: Lemma 4.5 with the high shells discarded (p. 28)
3. Lemma 4.12: one separated term with a large form gives a moment (pp. 28–29)
4. Lemma 4.12: an atom pair with a large form gives a moment (p. 28)
5. Lemma 4.12 (local detection) for bounded inputs, from Theorem 4.7
6. Lemma 4.12 (local detection), pp. 27–29, from Theorem 4.7

**`Lemma4_2.lean`** — Definition 4.1 and Lemma 4.2; Cramer rule

1. Chart phase
2. Two step coordinates
3. Two step lattice
4. Quantitative Cramer rule for vectors of bounded height
5. Orthogonal projections onto rational subspaces, with heights
6. Definition 4.1 and Lemma 4.2 of the manuscript (pp. 15-16)
7. Theorem 4.7: the discrete `U³` norm on an interval

**`Lemma4_3.lean`** — Lemma 4.3 (scale-wise Weyl alternative): the statement of the paper (p. 16)

1. Lemma 4.3: the geometry of numbers (pp. 17–18)
2. Lemma 4.3: from the return bound to the splitting (2) (pp. 17–18)
3. Lemma 4.3 (scale-wise Weyl alternative), pp. 16–18
4. Lemma 4.3 (scale-wise Weyl alternative): the statement of the paper (p. 16)

**`Lemma4_4.lean`** — Lemma 4.4 (chart expansion) for the splitting of Lemma 4.3 (pp. 18–20)

1. Quadratic phases on a bounded box, and Fourier series with explicit truncation
2. Lemma 4.4 (chart expansion) for the splitting of Lemma 4.3 (pp. 18–20)

**`Lemma4_5.lean`** — Lemma 4.5 (progression separation), one atom at a time (pp. 20–21)

1. Lemma 4.5 (progression separation), one atom at a time (pp. 20–21)
2. Lemma 4.5 (progression separation) for a pair of atoms (pp. 20–21)

**`Lemma4_6.lean`** — Lemma 4.6, first assertion (pp. 21–22): the bilinear form norm is at most `C A_r`

1. Lemma 4.6, first assertion (pp. 21–22): the bilinear form norm is at most `C A_r`
2. Lemma 4.6, second assertion (pp. 21–22)

**`Lemma4_8.lean`** — Lemma 4.8: the cube form and the norm

1. Lemma 4.12 (pp. 27–29): the chain of tolerances, and quasipolynomial budgets
2. Lemma 4.8 of the manuscript (p. 22): the mixed cube form and its `L²` bound
3. Lemma 4.8 of the manuscript (pp. 22–23): the cube Cauchy–Schwarz inequality
4. Lemma 4.8 of the manuscript (p. 23): `‖·‖_U` is a seminorm
5. Lemma 4.8, last clause (p. 22): `‖g‖_U ≤ C ‖g‖_{2,[0,1)}` for supported functions
6. Lemma 4.8 on all of `L²`: continuity, a.e. invariance, seminorm
7. Mesh input
8. Floor transfer

**`Lemma4_9.lean`** — Lemma 4.9: the continuous bounded inverse theorem

1. Lemma 4.9 (p. 23): from the circle norm to the norm of Theorem 4.7
2. Lemma 4.9 (continuous bounded inverse theorem, pp. 23–26) from Theorem 4.7

**`Lemma4_9_Chart.lean`** — Lemma 4.9: from nilsequences to chart atoms

1. Lemma 4.9, first step (p. 23): the eight-factor telescoping bound in `L¹`
2. Lemma 4.9, last step (p. 25): the exact floor interpolation
3. Lemma 4.9 (pp. 25–26): the interpolating function is a chart atom of bounded complexity
4. Lemma 4.9 (pp. 24–25): a sampled chart with bounded parameters
5. Lemma 4.9 (pp. 24–25): the nilsequence of Theorem 4.7 as a sum of sampled chart atoms

**`Theorem4_7.lean`** — Theorem 4.7 (Leng-Sah-Sawhney), the statement; Gevrey bounds

1. Theorem 4.7 (Leng-Sah-Sawhney), the statement
2. Algebraic identities of Sections 4 and 6
3. Gevrey bounds and the quantitative half of Lemma 4.2 (pp. 15–16)
4. Derivative
5. Extremal
6. Uniform normalization
7. The interface of the inverse theorem

**`Theorem4_7_Nilmanifold.lean`** — Theorem 4.7 (Leng–Sah–Sawhney) in the words of the paper

1. The definitions
2. Facts on the Lie algebra; the coordinates of the second kind
3. The group law in the coordinates; the structure constants which occur in it are integers
4. Polynomial sequences are affine in the horizontal and quadratic in the vertical coordinates
5. The metric is bounded by the coordinates
6. The Gowers norm on a cyclic group
7. The statement of Theorem 4.7
8. Example: the Heisenberg nilmanifold, so the definition of `Nilmanifold` is not empty
9. The statement of the paper implies the statement in coordinates
10. The nilmanifolds of Theorem 4.7 are nilmanifolds

**`Tools.lean`** — General tools for Section 4

1. Returns
2. Ball packing
3. Lemma 4.3: iterated translations
4. Integral
5. Subspace
6. Short block resonance
7. Lemma 4.3: algebra of the returns
8. Rational height bounds
9. Rational Cramer bridge
10. Cramer numerators
11. Progression separation algebra
12. Detection extraction
13. `L1` duality
14. Oscillatory pre graph
15. Oscillatory integral
16. Lemma 3.5: integer relations and dominant evaluations
17. Height bounded relation

## `InverseTheorem/` — The proof of Theorem 4.7

The files in the order of the proof.

**`Bogolyubov.lean`** — Theorem 4.7, step 1: the Bogolyubov theorem with quasipolynomial bounds

1. Bounds polynomial in the logarithm
2. Chang's theorem
3. Almost periodicity and the Bogolyubov theorem of Sanders
4. Bohr sets in `ℤ/N`

**`LocalHomomorphism.lean`** — Theorem 4.7, step 2: from additive quadruples to a homomorphism on a Bohr set

1. The Balog–Szemerédi–Gowers theorem
2. From a small difference set to a Freiman homomorphism
3. A homomorphism on a Bohr set

**`QuadraticPhase.lean`** — Theorem 4.7, step 3: the symmetry argument, integration and linearisation

1. Fourier analysis on `ℤ/N` and additive quadruples
2. The symmetry argument
3. The integration of the frequency map
4. A homomorphism on a Bohr set is a bracket linear form

**`BohrCorrelation.lean`** — Theorem 4.7, step 4: the correlation with a bracket quadratic phase

1. The frequencies of a function with a large norm
2. The correlation with a bracket quadratic phase

**`Nilmanifold.lean`** — Theorem 4.7, step 5: the nilsequence, and the proof of the theorem in both forms

1. A bracket quadratic phase is a two-step nilsequence
2. Theorem 4.7, proved, in coordinates
3. Theorem 4.7, proved, in the words of the paper

## `Section05/` — The adaptive expansion

**`Corollary5_2.lean`** — Corollary 5.2 (pp. 31-32): a finite predictor list

1. Corollary 5.2 (pp. 31-32), one term: all Fourier bands together
2. Corollary 5.2 (pp. 31-32): fixed multipliers, and a series of separated terms
3. Corollary 5.2 (pp. 31-32): a finite predictor list

**`Lemma5_1.lean`** — Lemma 5.1

1. Lemma 5.1 (p. 31): the frequency multiplicity of the retained rows
2. Lemma 5.1 (p. 31): the square-function estimate
3. Lemma 5.1 (pp. 30–31): exceptional scales and clumps of centers
4. Lemma 5.1 (p. 31): the combined coefficient of a clump
5. Lemma 5.1 (p. 31): the mean-zero bumps
6. Lemma 5.1 (p. 31): the kernel as a sum of tensor products of mean-zero bumps
7. Lemma 5.1 (p. 31): the scale sum for the linear clumps
8. Lemma 5.1 (pp. 29-31): admissible sequences of inputs
9. Lemma 5.1 (p. 31): the kernel in the coordinates `(y_i, y_j)`
10. Lemma 5.1: from the project's kernels and forms to the two-coordinate form
11. Lemma 5.1 (pp. 29-31): projection sequences are admissible
12. Lemma 5.1 (pp. 30-31): absolute bounds at each depth, the tail, and the assembly
13. Lemma 5.1 (pp. 30-31): the scale sum for a finite catalog
14. Lemma 5.1 (p. 30): the finite catalog of an atom at one scale
15. Lemma 5.1 (p. 30): the single-scale bound and the change of cutoff
16. Lemma 5.1 (p. 30): a scale sum for one separated term

**`Lemma5_3.lean`** — Lemma 5.3 (pp. 32-33): delayed predictor replacement, estimate (7)

1. Lemma 5.3 (pp. 32-33): conditional expectations on a dyadic grid, and one error row
2. Lemma 5.3 (p. 33): the part of the kernel with a quadratic phase
3. Lemma 5.3 (pp. 32-33): delayed predictor replacement, estimate (7)
4. Lemma 5.3 (p. 32): the concrete column spaces
5. Lemma 5.3 (p. 32): replacement in both positions

**`Lemma5_3_Telescope.lean`** — Lemma 5.3: the telescoping representation

1. Lemma 5.3 (pp. 32–33): the telescoping representation and the sum over scales
2. Accuracy summation

**`Lemma5_4.lean`** — Lemma 5.4 (inherited adaptive approximation), pp. 33–34, from Theorem 4.7

1. Section 3.2 and Lemma 5.4: fits with private coordinates
2. Lemma 5.4, the stopping construction on a dyadic tree
3. Lemma 5.4: fits on the cells of a dyadic tree
4. Lemma 5.4 (inherited adaptive approximation), pp. 33–34, from Theorem 4.7

**`Lemma5_5.lean`** — Lemma 5.5, the pair estimates (pp. 34–35)

1. Lemma 5.5, the pair estimates (pp. 34–35)
2. Lemma 5.5 (pp. 34–35): the form is the limit of the tuple sums
3. Chronological expansion
4. Pair comparison

**`Lemma5_7.lean`** — Lemma 5.7: few active scales; paths for Proposition 5.8

1. Section 5.5 (p. 37): the rolling square estimate
2. Lemma 5.7, last assertion, and Proposition 5.8 (p. 38): from the path count to the active collection
3. Lemma 5.7 (pp. 37–38): few active scales for a fixed triple
4. Lemma 5.7 (p. 37): the transposed norm bounds the form

**`Lemma5_7_Scales.lean`** — Lemma 5.7: gap scales and chart expansion

1. Lemma 5.7 (p. 37): the chart expansion, uniformly in the horizontal position
2. Lemma 5.7 (pp. 37–38): the gap scales and the marginal cancellation
3. Lemma 5.7 (pp. 37–38): one gap scale
4. Lemma 5.7 (pp. 37–38): the number of active scales of a chart
5. Lemma 5.7 (p. 37): products of chart atoms in several variables
6. Lemma 5.7 (p. 38), last step, and Proposition 5.8 (p. 38): dyadic bands and minima
7. Lemma 4.2 for charts in several variables (p. 15)

**`Proposition5_6.lean`** — Proposition 5.6 (pp. 35–36): truncating the two high positions

1. Proposition 5.6 (pp. 35–36): the delayed high fits
2. Proposition 5.6 (pp. 35–36): the pair estimates for the arguments (9)
3. Proposition 5.6 (p. 35): one pair of low labels
4. Atom complexity of the predictor columns (pp. 32, 35, 38)
5. Proposition 5.6 (p. 35): the sum over pair-birth roots
6. Proposition 5.6 (p. 35): the number of predictors
7. Proposition 5.6: list fits are the projections of the column spaces
8. Proposition 5.6: from inherited lists on words to families of labelled columns
9. Proposition 5.6 (p. 35): one pair of low atoms, for trees of lists
10. Proposition 5.6 (p. 35): the sum over all pairs of low labels
11. Proposition 5.6 (pp. 35–36): the lists of columns
12. Proposition 5.6 (p. 35): the choice of the parameters
13. Proposition 5.6 (p. 35): one pair of low columns, with the parameters chosen
14. Proposition 5.6 (p. 35): the error on one segment
15. Proposition 5.6 (pp. 35–36): truncating the two high positions
16. Proposition 5.6: the older families
17. Proposition 5.6 for the tuples of Lemma 5.5 (pp. 33–37)

**`Proposition5_8.lean`** — Proposition 5.8 (p. 38): reduction to the active cell minimum

1. Proposition 5.8 (p. 38): expansion into triples of scalar columns
2. Proposition 5.8 (p. 38): reduction to the active cell minimum
3. Proposition 5.8 (p. 38) on a segment, with the arguments of Proposition 5.6
4. Proposition 5.8 (p. 38) for the tuples of Proposition 5.6
5. The leading update levels, and sums over segments (pp. 37–39)

**`Summation.lean`** — Section 5: kernels and base summation

1. Tiny gap closure
2. Scale kernel
3. Base summation
4. Complex predictor moment
5. Concrete restrictions

## `Section06/` — Tags, masks, catalogues and localization

**`Lemma6_1.lean`** — Lemma 6.1 (Separation of different tags), p. 40

1. Lemma 6.1 (p. 40), algebraic part: from bounded returns to an edge of the tag graph
2. Lemma 6.1 (p. 40), first assertion: same-slot columns of different tags
3. Lemma 6.1 (pp. 40–41): many returns against two square-integrable spectators
4. Lemma 6.1 (p. 40): the four-linear form in the coordinates of the two spectators
5. Lemma 6.1 (pp. 40–41), second assertion: columns of different tags in distinct slots
6. Lemma 6.1 (Separation of different tags), p. 40

**`Lemma6_2_and_6_4.lean`** — Lemma 6.2 and Lemma 6.4

1. Lemma 6.2 of the manuscript (p. 41): endpoint bounds along a short path
2. Lemma 6.4 of the manuscript (pp. 42-45): mask inclusion, closure, separation

**`Lemma6_3.lean`** — Lemma 6.3

1. Lemma 6.3 of the manuscript, deterministic part (pp. 41-43): the colour budget
2. Lemma 6.3 of the manuscript, probabilistic part (p. 43)
3. Lemma 6.3 (pp. 41-43): the construction only sees the past

**`Lemma6_5.lean`** — The tag graph and Lemma 6.5

1. The ambient tag graph of Section 6.1 (pp. 39-40)
2. Lemma 6.5 (p. 45): Bessel separation of usable endpoint spaces

**`Lemma6_6.lean`** — Lemma 6.6 (A uniform same-tag test), pp. 46–47

1. Lemma 6.6 (pp. 46–47): a pure column as a series of products of same-tag templates
2. Lemma 6.6 (p. 47): the bound for one separated term
3. Lemma 6.6 (A uniform same-tag test), pp. 46–47

**`Lemma6_7.lean`** — Lemma 6.7 (Catalog closure and its budget), pp. 47–49

1. Lemma 6.7 (p. 48): squared increments along changing histories
2. Lemma 6.7 (p. 48): the greedy insertion at one cell, and along a tree
3. Lemma 6.7 (p. 49): the trial cap
4. Lemma 6.7 (p. 48): fresh columns at a failed test
5. Lemma 6.7 (Catalog closure and its budget), pp. 47–49

**`Lemma6_9.lean`** — Lemma 6.9 (Outgoing filters and near-band defects), pp. 50–52

1. Lemma 6.9 (pp. 50–51): the transfer of one filter
2. Lemma 6.9 (pp. 50–51): removal of all filters at one cell
3. Lemma 6.9 (Outgoing filters and near-band defects), pp. 50–52
4. Lemma 6.9 (pp. 48, 50): the helper closure and the names of its histories
5. Lemma 6.9 (pp. 50–52), for the closed catalogs

**`Proposition6_8.lean`** — Proposition 6.8 (Localization into current groups), pp. 49–50

1. Proposition 6.8 (pp. 49–50), preparation: the form of a cell on vector functions
2. Proposition 6.8 (pp. 47–50), preparation: smeared filters
3. Proposition 6.8 (p. 49): the binary search
4. Proposition 6.8 (pp. 49–50): one cell
5. Proposition 6.8 (pp. 47–50): the outer primal expansions
6. Proposition 6.8 (pp. 47–50): names of the histories, sources, and sums over the active cells
7. Proposition 6.8 (Localization into current groups), pp. 49–50

**`SegmentLocalization.lean`** — Section 6 on one segment

1. Base columns as vertices of the tag graph
2. Section 6.2 on a tree of cells: the geometry at every retained cell
3. Section 6 on one segment: the base columns as data of Proposition 6.8
4. Proposition 6.8 on one segment

## `Section07/` — Short blocks and the side estimate

**`Lemma7_1.lean`** — Lemma 7.1 and general side bounds

1. Lemma 7.1 (pp. 52–53): the weighted mixed-norm maximal inequality
2. Rolling energy
3. Section 7: elementary bounds for pairs of sides
4. Minimum
5. Chain coloring

**`Lemma7_2.lean`** — Lemma 7.2 (pp. 53–57): the short-block comparison

1. Lemma 7.2 (pp. 54–55): the local masses on the sampling windows
2. Lemma 7.2 (pp. 54–57): absolute progression estimates on the slow lattice and the fast torus
3. Lemma 7.2 (p. 54): replacing the kernel by a sampled value
4. Lemma 7.2 (p. 55): the quadratic randomization on the fast torus
5. Lemma 7.2 (p. 54): the slow lattice and the fast torus
6. Lemma 7.2 (pp. 54–55): the sampled form and the first replacement
7. Lemma 7.2 (p. 56): the return to the continuous form by bursts
8. Lemma 7.2 (pp. 55–56): the randomized sampled form is bounded by the burst forms
9. Lemma 7.2 (pp. 54–57): clipping, bursts, positions and exponents
10. Lemma 7.2 (pp. 54–56): the lattice-times-torus estimates and the clipping error
11. Lemma 7.2 (pp. 54–56): the bound for one summation interval
12. Lemma 7.2 (p. 55): Minkowski's inequality in the random signs
13. Lemma 7.2 (pp. 54–55): the local masses of the sampled functions, and the approximation
14. Lemma 7.2 (pp. 55–56): the mean over the signs of the errors of one interval
15. Lemma 7.2 (pp. 54–56): the sum of the errors over the intervals and the depths
16. Lemma 7.2 (pp. 56–57): the Hölder inequalities of the last step
17. Lemma 7.2 (pp. 56–57): the constant `C_N(q)` and Lemma 7.1 for the burst inputs
18. Lemma 7.2 (p. 57): the mixed norms of the burst inputs
19. Lemma 7.2 (pp. 54–57): the bound for one rectangle of leaf depths
20. Lemma 7.2 (pp. 54–57): the sum over the intervals of one rectangle
21. Lemma 7.2 (p. 54): the rectangles of leaf depths
22. Lemma 7.2 (p. 54): the levels and positions of the rectangles, and the masks
23. Lemma 7.2 (pp. 54–57): the assembly for normalized inputs
24. Lemma 7.2 (pp. 53–57): the short-block comparison

**`Lemma7_3.lean`** — Lemma 7.3 (p. 58): variation on certified endpoint cells

1. Lemma 7.3 (p. 58): increments of nested projections on a collection of depth intervals
2. Lemma 7.3 (p. 58): restrictions to unions of cells and the direct sums of local projections
3. Lemma 7.3 (p. 58): Lemma 3.4 for direct sums of local projections
4. Lemma 7.3 (p. 58): usable endpoint spaces and Bessel bounds across groups
5. Lemma 7.3 (p. 58): variation on certified endpoint cells

**`Lemma7_4.lean`** — Lemma 7.4 (pp. 60–61): side stacks

1. Lemma 7.4 (pp. 60–61): binary prefixes and overlaps of windows
2. Lemma 7.4 (pp. 60–61): the averaged products of the transfer
3. Lemma 7.4 (pp. 60–61): fixed vector stacks
4. Lemma 7.4 (pp. 60–61): the rolling input
5. Lemma 7.4 (pp. 60–61): side stacks

**`Proposition7_5.lean`** — Proposition 7.5 (Side estimate), pp. 62–63

1. Proposition 7.5 (p. 61): the randomization of the fixed stacks
2. Proposition 7.5 (p. 62): the sparse stopping decomposition of a hull
3. Proposition 7.5 (p. 62): one piece of the sparse decomposition
4. Proposition 7.5 (p. 62): the near-band estimate (19)
5. Section 7.6 (pp. 61–62): hulls and common cuts
6. Proposition 7.5 (pp. 59–62): the local form on scalar inputs, by role
7. Section 7.4 (p. 59): power estimates
8. Section 7.4 (pp. 59–60): frozen complements
9. Proposition 7.5 (pp. 60–62): the coupled near-band terms of one offset
10. Proposition 7.5 (pp. 62–63): absolute terms, powered terms, and the cell minimum
11. Proposition 7.5 (Side estimate), pp. 62–63
12. Proposition 7.5: the link with Lemmas 7.3 and 7.4

**`SideStacks.lean`** — Section 7: side stacks and hulls

1. Fixed side stacks
2. Independent side signs
3. Higher side moments
4. Group path power
5. Hull sparse charging
6. Hull first crossing
7. Hull logarithmic caps

**`Uses.lean`** — Section 7: the uses of the localized forms

1. The link between Section 6 and Sections 7-8: one cell
2. Smeared words as coupled averages, and the frozen outputs at one cell
3. Permanent labels for the catalogue of Proposition 6.8
4. The four arguments of Section 6 as functions on the root
5. One attempt of Section 10.1 in the notation of Sections 7 and 8
6. Lemma 6.5 for the groups of one attempt: the separation condition `Sepd`
7. Permanent labels for the helper catalogue
8. Histories of averages and their bands on the root
9. The near-band defects of Lemma 6.9 as coupled band sums on the root
10. The energy of a band stack
11. The transfer steps of a leaf
12. One use of a leaf, with all inputs on the root
13. The helper closure for the sides of a leaf, and the conditions of a use

## `Section08/` — Modes, heights and the linear side

**`Leaf.lean`** — Section 8: the estimate for one leaf, and the sum over the leaves

1. The estimate of one leaf outside of one family of stopped cells
2. The estimate of one leaf, for the mode construction
3. The sum over the leaves of an attempt
4. The remaining uses of an attempt
5. The whole outputs of an attempt
6. The square budgets of the sides at their uses
7. Counts and choices for a leaf of an attempt
8. The visible uses of one leaf of an attempt
9. The invisible uses of one leaf of an attempt
10. The mode construction for one leaf of an attempt
11. The sum over the leaves of an attempt
12. The numerical conditions for the leaves of an attempt
13. One attempt
14. The small overhead of Section 10.3

**`Lemma8_1.lean`** — Lemma 8.1 (pp. 64-66): first-match expansion and bounded lift

1. Lemma 8.1 (pp. 64-65): the expansion at a first match
2. Lemma 8.1 (pp. 64-65): the branch cutoff and the gauge atom
3. Lemma 8.1 (pp. 65-66): the bounded pointwise lift
4. Lemma 8.1 (pp. 64-66): first-match expansion and bounded lift

**`Lemma8_11_and_8_12.lean`** — Lemma 8.11 and Proposition 8.12

1. Lemma 8.11 (pp. 75-76): component-size comparison
2. Proposition 8.12 (pp. 76-77): first tops
3. Proposition 8.12 (pp. 76-77): the top count

**`Lemma8_2_and_8_4_to_8_6.lean`** — Lemmas 8.2, 8.4, 8.5, 8.6 and 8.10

1. Lemma 3.5 (2): the dependence on the dimension
2. Lemma 8.2 of the manuscript (pp. 67-68)
3. Lemmas 8.5 and 8.6 of the manuscript, exactly as printed (pp. 69-70)
4. Lemmas 8.4 and 8.10 of the manuscript (pp. 67-75)
5. Height separated chain

**`Lemma8_3.lean`** — Lemma 8.3 of the manuscript (pp. 68-69): the lattice descent

1. Section 8.3 (p. 66): the common progression multiplier
2. Lemma 8.3 of the manuscript (pp. 68-69): the lattice descent
3. Lemma 8.3 of the manuscript, full statement (pp. 68-69)

**`Lemma8_7_and_8_8.lean`** — Lemma 8.7 and Lemma 8.8

1. Lemma 8.7 (pp. 70-71): the oscillatory estimate for nonadjacent modes
2. Lemma 8.7 (pp. 70-71): separated mode rows
3. Lemma 8.8 (pp. 71-72): composition with the lift and the main histories
4. Lemma 3.5: logarithmic covers and the number of scales

**`ModeCounting.lean`** — Section 8: counting data of the modes

1. The size of the block length (table of Section 10.3)
2. Lemma 8.1: one first-match expansion as labelled data
3. Section 8.1: the common gauge of a group
4. Sections 8.2-8.4: from the expansions of Lemma 8.1 to the mode data
5. The conditions `GData.Ok` for the mode construction of Section 8
6. Propositions 8.9 and 8.12 for the mode construction, and the core estimates of Section 9

**`ModeExistence.lean`** — Section 8: existence of the modes

1. Section 8.1-8.2: the permanent labels of the modes
2. Section 8.1-8.2: the mode construction satisfies `ModeIn.Ok` and `LiftIn.Ok`
3. Lemma 8.1 for all columns of all groups, with the parameters of Section 8.3
4. The input of the mode construction for one attempt

**`ModeOutputs.lean`** — Section 8: localized outputs of the modes

1. Section 8.1: the choice of the branch offsets
2. The amplitudes of the frozen outputs on small cells
3. The heights for one attempt
4. The localized outputs of one attempt satisfy `Loc`
5. The input of the mode construction for the attempts of Section 10.1
6. All conditions `Loc` for the outputs of an attempt

**`PairBlocks.lean`** — Section 8: terms with two sides, the blocks

1. The variation of the complements inside the blocks
2. The complementary band stacks
3. The blocks of the near-band terms
4. The near-band terms of one transfer step and one offset satisfy `NDat.Ok`
5. The two complements of a transfer step
6. The masks of the cleared slots of a leaf
7. The terms with exactly two sides: from one use to the whole leaf

**`Proposition8_9.lean`** — Proposition 8.9 (pp. 72-73): square energy of the linear side

1. Proposition 8.9 (pp. 72-73): chains of side components
2. Proposition 8.9 (pp. 72-73): the events of one group and their levels
3. Proposition 8.9 (pp. 72-73): Lemma 8.7 for the events of one group
4. Proposition 8.9 (pp. 72-73): square energy of the linear side

**`SidePairs.lean`** — Section 8: terms with two sides, all patterns

1. The link between the localized forms and the core estimates
2. The full complements, and the third basic side
3. The words of a leaf and its transfer steps
4. The terms with exactly two sides of one leaf
5. The hypothesis `hpair` of `leaf_bound` for one pair of sides
6. The terms with exactly two sides, for an attempt
7. The hypothesis `hpair` for an attempt
8. The six patterns with exactly two sides
9. The hypothesis `hpair` of `leaf_bound` for an attempt

**`Sides.lean`** — Section 8: the sides

1. The sides of a localized role
2. The sides on the lattice cells: budgets, cuts and the exact split
3. The basic rolling role
4. The sides as vector functions, and Lemma 7.4
5. The sides in the vector space of the helper catalogue

## `Section09/` — Sparse progression counting and the core terms

**`Equation29.lean`** — Equation (29)

1. Equation (29) (pp. 78-79): the selected arguments have the form used in the frequency tests
2. The local forms with the arguments (29) (pp. 78-79)

**`Equation33.lean`** — Equation (33)

1. The amplitudes `a'_j` in (33) (pp. 79, 81)
2. Equation (33) (pp. 78-81): from the local form to the tested component tuples
3. Equation (33) in dyadic bins, and the tested label tuples (pp. 81, 87)
4. The average over the fresh offset, three core roles (pp. 78, 80-81)
5. Equation (33) with three core roles (pp. 78-81)
6. Equation (33) in dyadic bins, three core roles (pp. 79-81, 87)

**`Lemma9_1.lean`** — Lemma 9.1: the sparse mass bound

1. Proposition 9.3: sums over amplitudes and groups
2. Slab localization
3. Global mass
4. Neighborhood reserves
5. Actual slab
6. Translated outputs
7. Slab output count
8. Uniform reserves
9. Role growth
10. Combination count
11. Key restriction
12. Ordered blocks
13. Key ranges
14. Cover index
15. Key geometry
16. Progression application

**`Lemma9_1_Counting.lean`** — Lemma 9.1: counting blocks, covers and walks

1. Core amplitude powers
2. Sparse density power
3. Lemma 9.1: pair-incidence mass bound
4. Progression data
5. Lemma 9.1, p. 83: numerical counting-block accounting
6. Greedy blocks
7. Lemma 9.1, p. 82: proper edge-coloring and four-step paths
8. Sparse neighborhood
9. Sparse colored walks
10. Colored progressions
11. Counting blocks
12. Difference packing
13. Sparse nonfuture
14. Future covers
15. Small growth
16. Slab separation
17. Sparse exponent
18. Sparse assembly
19. Grid approximation
20. Residual data
21. Range accounting
22. Finite neighborhoods
23. Sumset covers
24. Output geometry
25. Lemma 9.1: the separation of the ranges
26. Dense cover integration
27. Occurrence integration
28. Growth integration
29. Slab integration
30. Grid transport
31. Range integration
32. Grid closure
33. Grid difference covers
34. Translator selection
35. Global occurrences

**`Proposition9_2.lean`** — Proposition 9.2

1. Section 9.2 (p. 79): the torus `H` and the Haar estimate
2. The finite expansions of Section 9.2 (pp. 79-80)
3. The Fourier transform of an admissible kernel (pp. 79-80)
4. The frequency test for four core roles (pp. 79-80)
5. The frequency test for three core roles (pp. 80-81)
6. Equation (32): the frequency test for three core roles and one side role (pp. 80-81)
7. Equation (30) (p. 79): torus amplitudes against the local size
8. The first successful height (Section 9.1, p. 78, and the end of Section 9.2, p. 81)
9. Proposition 9.2 (pp. 87-88): the data of the sparse-count lemma

**`Proposition9_3.lean`** — Proposition 9.3: the statement; configurations and top counts

1. Proposition 9.3 (pp. 89-90): the powered estimate for the core terms
2. Equation (33) (p. 81): from the frequency tests to the binned expansion
3. The label tuples of (33) satisfy the hypotheses of Proposition 9.2 (pp. 79-82, 87)
4. Proposition 8.12 and Proposition 9.2 in Proposition 9.3 (pp. 88-90)

**`Proposition9_3_Cells.lean`** — Proposition 9.3: cells, ranges and parameters

1. The label tuples as actual uses: (28) for the tuples of (33) (pp. 76-77, 87-88)
2. Proposition 9.3 on all retained cells: the data and the points (pp. 81, 87-90)
3. Proposition 9.3 on all retained cells (pp. 87-90)
4. Proposition 9.3: the finite ranges of the bins, and Proposition 8.12 for all choices (pp. 76-77, 87-90)
5. Proposition 9.3 with the finite ranges of the tests (pp. 88-90)
6. The parameters of Section 8.3 (pp. 66-67)

**`Proposition9_3_GroupSums.lean`** — Proposition 9.3: the group sums

1. Proposition 9.3 (p. 89): interpolation and the sum over groups
2. Section 9.5 (pp. 88-90): the sums over groups, amplitude bins and frequency bands

## `Section10/` — Completion of the proof

**`ActiveEstimate.lean`** — Section 10: restarts and the active estimate

1. Section 10.2: the split of the localized forms into cores and sides
2. Sections 10.1 and 10.4: attempts, restarts and the base expansion (pp. 90-93)
3. Section 10: the cells of the final reduction as words and grid cells
4. Section 10.4: the base expansion from the active estimate of 10.3
5. Section 10.2, first step: the group decomposition (14) for one attempt

**`BaseExpansion.lean`** — Section 10.4: the base expansion implies Theorem 1.1

1. Actual absorption bridge
2. The base expansion implies Theorem 1.1
3. Chronological cutoff

**`ParameterOrder.lean`** — Section 10: the order of the parameters and the final absorption

1. Uniform abstract absorption (Section 2)
2. §2: four-family stopping loss and abstract absorption
3. Final absorption
4. Restart cutoff
5. Parameter order
6. Parameter completion

**`Parameters.lean`** — Section 10.3: the parameters; Theorem 2.2 and Proposition 2.3

1. Section 10.3: the class of the powered costs
2. Section 10.3: the budgets as functions of the accuracy, the delay and the pads
3. Section 10.3: the numerical errors of the core estimates
4. Section 10.3: the tolerances
5. Section 10.3: the size of the powered costs of the core estimates
6. Section 10.3: the order of the parameters (pp. 91-92)
7. Section 10.2: the estimate on retained cells from the numerical conditions
8. Section 10.3: the parameters for one leaf
9. Section 10.3: the size of the free parameters of a leaf
10. Section 10.3: the choice of the parameters
11. Proposition 2.3 and Theorem 2.2 (pp. 4-5)

## `Classical/` — Classical theorems cited by the paper

**`MaximalTheorems.lean`** — The weighted maximal theorem and Rubio de Francia extrapolation

1. The maximal function of a weighted measure on the line
2. The scalar weighted maximal theorem
3. `A_p` weights: products of `A_1` weights and prescribed characteristics
4. The extrapolation theorem of Rubio de Francia

## Other files

**`Main.lean`** — Theorem 1.1: the `L³` bound for the trilinear Hilbert transform

**`Compat.lean`** — Two small lemmas about absolute values and finite sums
