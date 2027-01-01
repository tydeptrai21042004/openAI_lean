# Conventions

## Files

* `SectionNN/LemmaN_M.lean` holds Lemma N.M with its auxiliary results. A name such as `Lemma3_1_and_3_3` holds both results; `PAPER_MAP.md` gives the exact place.
* A file consists of numbered parts, listed at its beginning. Each part starts with its own `/-! … -/` comment; a part which opens namespaces or declares
  variables is enclosed in `section … end`, so nothing of this kind passes to the next part.
* A result can have a second file, when another file of the library is needed between its two halves: `Theorem4_7_Nilmanifold`, `Lemma4_9_Chart`, `Lemma5_7_Scales`, `Proposition9_3_Cells`.
* `InverseTheorem/` is the proof of Theorem 4.7. Its files are named by their subject.
* The other files of a section are named by their subject. In Section 8: `Mode…` (the mode construction and its outputs), `Sides`, `PairBlocks` and `SidePairs`
  (terms with exactly two sides), `Leaf` (one leaf, and the sum over the leaves).

## Names

* All declarations are in the namespace `TrilinearHilbert`; the later part of the development is in `TrilinearHilbert.Manuscript` and its subnamespaces.
* Results are named by their number: `lemma_4_12`, `prop_9_3`, `corollary_5_2`.
* Auxiliary results have descriptive names in snake case, definitions and types in camel case, as in Mathlib.

## Theorem 4.7

The paper cites Theorem 4.7, the inverse theorem of Leng, Sah and Sawhney, without proof. Here it has two forms, each a `def … : Prop` with a separate proof:

* `LengSahSawhneyNilmanifold` is the statement of the paper. There is one constant `C` such that for every 1-bounded `f` on `[L]` with `‖f‖_{U³[L]} ≥ δ` there are a
  degree-two filtered nilmanifold `G/Γ`, an adapted polynomial sequence `g` and a Lipschitz function `F` on `G/Γ` which correlates with `f` along `g(n)Γ`, with the
  quasipolynomial bounds of the paper. The definitions follow Leng, Sah and Sawhney, Sections 1–3. Proof: `InverseU3.lengSahSawhneyNilmanifold`.
* `LengSahSawhney` is the same statement in Malcev coordinates, as the paper applies it on p. 24. Proof: `InverseU3.lengSahSawhney`.
* `lengSahSawhney_of_nilmanifold` proves that the first implies the second, for every nilmanifold.

The results of the paper which depend on Theorem 4.7 take it as an argument `(hLSS : LengSahSawhney)`; this shows where it is used. `main_theorem` supplies the proof.

The proof in `InverseTheorem/` is for `s = 2` only, the case which the paper needs. It is not the proof of Leng, Sah and Sawhney for all `s`; it follows the older
route of Gowers and of Green and Tao for `U³`, with the Bogolyubov theorem of Sanders (by the method of Croot and Sisask) for the quasipolynomial bounds.

Modelling choices in the first form:

* Mathlib has no exponential map of Lie groups. A connected, simply connected nilpotent Lie group of step two is given by its Lie algebra, a bijection `exp` and the
  Baker–Campbell–Hausdorff formula (`Nil.ExpGroup`).
* The last part of `Theorem4_7_Nilmanifold.lean` proves that these data give an analytic, simply connected Lie group in the sense of Mathlib, that its Lie algebra is `𝔤` and that `exp`
  is its exponential map. The converse, that every such Lie group arises in this way, is classical and not proved here.
* The lattice `Γ` is given by integer coordinates of the second kind. The same file proves that it is discrete and that `G/Γ` is compact.
* `Nil.heisenberg` is an example, so the definition is not empty.

## Points where the code differs from the printed text

* Lemma 8.6: the printed sum uses `P N h ⊆ C N h`, which is given only for `i < N`. The last position has a separate argument.
* Lemma 4.8: the norm is `unorm μ f = |gowers8 μ f|^{1/8}`; `gowers8_nonneg` shows that the eighth power is a nonnegative real number.
* Lemma 6.3: the failure sets are assumed measurable.
* Lemma 6.4: the distance of tags is the graph distance truncated at a finite height.
* Lemma 4.3: the return lattice is constructed by repeated projection along a shortest vector, in place of Minkowski's theorem.
* Weighted estimates: the constant function in `WeightedFamilyBound` is not assumed to be monotone; `reg_wt` in `Classical/MaximalTheorems.lean` supplies the
  uniformity which the extrapolation theorem needs.
