# The trilinear Hilbert transform in Lean 4

**Author:** Đặng Bá Ty

A Lean 4 / Mathlib formalization of the paper *An L³ bound for the trilinear Hilbert transform* (OpenAI).

> **Verified in Lean 4, with no hypothesis.**

```lean
theorem main_theorem : TrilinearHilbertBound
```

The conclusion is Theorem 1.1 of the paper: the estimate `L³ × L³ × L³ → L¹` for Schwartz functions, and the unique bounded extension of the operator.

## Theorem 4.7, the inverse theorem for `U³`

The paper uses one deep external result without proof: Theorem 4.7, the quasipolynomial inverse theorem for the Gowers norm `U³[L]`, due to J. Leng, A. Sah and
M. Sawhney ([arXiv:2402.17994](https://arxiv.org/abs/2402.17994), Theorem 1.2 with `s = 2`). It is **proved** here, in the folder `InverseTheorem/`, in two forms:

| Form | Theorem | Statement |
|---|---|---|
| in the words of the paper: filtered nilmanifold `G/Γ`, polynomial sequence, Lipschitz function | `InverseU3.lengSahSawhneyNilmanifold` | `Section04/Theorem4_7_Nilmanifold.lean` |
| in Malcev coordinates, used by the proofs | `InverseU3.lengSahSawhney` | `Section04/Theorem4_7.lean` |

The steps of the proof:

1. A large `U³` norm gives frequencies `φ(h)` of the derivatives `f(x) conj f(x + h)` with many additive quadruples (Gowers) — `QuadraticPhase`.
2. The Balog–Szemerédi–Gowers theorem and the Plünnecke–Ruzsa inequality make `φ` a Freiman homomorphism on a dense set — `LocalHomomorphism`.
3. The Bogolyubov theorem with quasipolynomial bounds (Sanders; Croot–Sisask; Chang) gives a homomorphism on a Bohr set — `Bogolyubov`, `LocalHomomorphism`.
4. The symmetry argument of Green and Tao, and integration, give a correlation with a quadratic phase on a Bohr set — `QuadraticPhase`, `BohrCorrelation`.
5. A reduced lattice basis writes this phase with brackets, which is an explicit two-step nilsequence — `QuadraticPhase`, `Nilmanifold`.

This is a proof for `s = 2` only, not the proof of Leng, Sah and Sawhney for general `s`.

## The operator of Hartley type

The folder `Hartley/` is not part of the OpenAI paper. It replaces the translation in the trilinear Hilbert transform by the Hartley translation
`τ_y f(x) = (f(x+y) + f(x-y) + f(-x+y) - f(-x-y)) / 2`.

| Theorem | Content |
|---|---|
| `Hartley.bound_of_parity` | a bound for a multilinear Hilbert transform on functions of given parities holds for all functions, with the same constant |
| `Hartley.transfer_parity_iff` | on functions of given parities, the operator of Hartley type and one multilinear Hilbert transform have the same bounds |
| `Hartley.transfer_lower`, `transfer_upper` | the operator of Hartley type is bounded if and only if all the transforms with slopes `±a j` are bounded |
| `Hartley.hartley_even_odd` | `L³ × L³ × L³ → L¹` for three even or three odd functions; uses `main_theorem` |
| `Hartley.hartley_L3_iff` | the full `L³` bound is equivalent to the slopes `(1,2,-3)`, `(1,-2,3)`, `(-1,2,3)` |
| `Hartley.hartley_tau` | the Hartley transform turns `τ_y` into the multiplication by `cas(λy)` |
| `Hartley.clarkson_parts` | Clarkson's inequality for the even and the odd part of a function |
| `Hartley.transfer_upper_kappa` | the upper bound for all `0 < r < ∞`, with the constant `κ`; `κ = 4` for `(3,3,3) → 1` (`kappa_three`) |
| `Hartley.hartley_best_constant` | the best constant for three even or three odd functions is the norm of the trilinear Hilbert transform |
| `Hartley.family_parity_iff`, `family_lower`, `family_upper` | the transfer theorem for families of kernels (maximal operators) |
| `Hartley.classes_not_affine`, `finrank_resonance` | the four classes of slopes are not affinely equivalent; the quadratic identity has one solution up to a factor |
| `Hartley.demeter`, `hartley_unbounded_even` | no bound for `1 < p < 1 + log 2 / log 12` (theorem of Demeter), already for even functions |
| `Hartley.hartley_bilinear`, `hartley_wiener` | the bilinear operator, and the trilinear one with a Wiener norm; **both have the theorem of Lacey and Thiele as a hypothesis** (`LaceyThiele`), which is not proved here |

The files of this folder were compiled separately, with the pinned Lean and Mathlib; run `scripts/kaggle_cell.txt` once to confirm them together with `main_theorem`.
This folder was written with the help of the AI model Claude (Anthropic).

## Status

| | |
|---|---|
| Compiled | **yes** — all files, 0 errors, with the pinned Lean and Mathlib |
| Hypotheses of `main_theorem` | none |
| `sorry`, `axiom` in the library | none |
| Axioms used | `propext`, `Classical.choice`, `Quot.sound` (the standard ones; see `Audit.lean`) |
| Numbered results of the paper | each has a declaration with a proof |

The two classical theorems cited in the proof of Lemma 7.1, the weighted maximal theorem and Rubio de Francia extrapolation, are proved in `Classical/`.

## Layout

```
TrilinearHilbert/        the formalization (94 files, about 187,000 lines)
  Main.lean              main_theorem
  Statement/             the operator and the statement of Theorem 1.1
  Section02/ … Section10/  one folder for each section of the paper
  InverseTheorem/        the proof of Theorem 4.7, the inverse theorem for U³
  Classical/             classical theorems cited by the paper
  Hartley/               the operator of Hartley type and the transfer theorem
TrilinearHilbert.lean    imports the whole library
Audit.lean               prints the axioms of the main results
docs/                    paper map, build guide, conventions
scripts/audit.py         static checks, no Lean needed
scripts/kaggle_cell.txt  one Kaggle cell which downloads and compiles everything
```

A result of the paper is in the file with its number: Lemma 6.7 is in `Section06/Lemma6_7.lean`. Every file begins with a list of its parts.
All Lean files of the library are inside `TrilinearHilbert/`; there must be no folders `Section02`, `Statement`, … next to it.

## Building

```
lake exe cache get
lake build                  # the library
lake build Audit            # axioms of the main results
python3 scripts/audit.py    # static checks
```

To check everything without a local installation, paste `scripts/kaggle_cell.txt` into one Kaggle cell (Internet on, no accelerator).

## Documentation

* [`docs/PAPER_MAP.md`](docs/PAPER_MAP.md) — every numbered result with its declaration and file, and an index of all modules
* [`docs/BUILDING.md`](docs/BUILDING.md) — building, and the order of the files
* [`docs/CONVENTIONS.md`](docs/CONVENTIONS.md) — names, namespaces, modelling choices

## Credits

The formalization is by **Đặng Bá Ty**; see `CITATION.cff`. The mathematics is that of the paper cited above; Theorem 4.7 is due to J. Leng, A. Sah and
M. Sawhney. The library is built on [Mathlib](https://github.com/leanprover-community/mathlib4).
