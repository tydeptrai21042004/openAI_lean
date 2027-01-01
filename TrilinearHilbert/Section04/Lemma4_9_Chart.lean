/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section04.Lemma4_2
import TrilinearHilbert.Section04.Lemma4_4
import TrilinearHilbert.Section04.Lemma4_8
import TrilinearHilbert.Section04.Theorem4_7

/-!
# Lemma 4.9: from nilsequences to chart atoms

## Contents

1. Lemma 4.9, first step (p. 23): the eight-factor telescoping bound in `L¹`
2. Lemma 4.9, last step (p. 25): the exact floor interpolation
3. Lemma 4.9 (pp. 25–26): the interpolating function is a chart atom of bounded complexity
4. Lemma 4.9 (pp. 24–25): a sampled chart with bounded parameters
5. Lemma 4.9 (pp. 24–25): the nilsequence of Theorem 4.7 as a sum of sampled chart atoms
-/

/-!
# Lemma 4.9, first step (p. 23): the eight-factor telescoping bound in `L¹`

The proof of Lemma 4.9 compares cube averages of two functions bounded by one:
"telescoping the eight-factor product bounds the difference of their continuous cube averages
by `8 ‖g − b‖_{L¹(T₁₆)}`". This part proves that bound on any abelian group with a
translation-invariant probability measure, and on `T₁₆`.

* `norm_prod_sub_prod_le` — `|∏ a_i − ∏ b_i| ≤ ∑ |a_i − b_i|` when all `|a_i|, |b_i| ≤ 1`.
* `lintegral_vertex` — `∫ F(x + s(w)) dμ(x) dν(w) = ∫ F dμ` (translation invariance).
* `gowers8_L1_lipschitz` — `|‖g‖_U⁸ − ‖b‖_U⁸| ≤ 8 ‖g − b‖₁`.
-/

namespace TrilinearHilbert.Manuscript.Telescope

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

/-- **Telescoping a product of numbers bounded by one.** -/
theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  revert ha hb
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert i s hi ih =>
    intro ha hb
    have ha' : ∀ j ∈ s, ‖a j‖ ≤ 1 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hb' : ∀ j ∈ s, ‖b j‖ ≤ 1 := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    have hpb : ‖∏ j ∈ s, b j‖ ≤ 1 := by
      rw [Complex.norm_prod]
      exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) hb'
    rw [e]
    calc ‖a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j‖
        ≤ ‖a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)‖ + ‖(a i - b i) * ∏ j ∈ s, b j‖ :=
          norm_add_le _ _
      _ ≤ ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ + ‖a i - b i‖ := by
          refine add_le_add ?_ ?_
          · rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (ha i (Finset.mem_insert_self i s))
          · rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) hpb
      _ ≤ ∑ j ∈ s, ‖a j - b j‖ + ‖a i - b i‖ := add_le_add (ih ha' hb') le_rfl
      _ = ‖a i - b i‖ + ∑ j ∈ s, ‖a j - b j‖ := add_comm _ _

theorem norm_iterate_conj (n : ℕ) (u : ℂ) : ‖(⇑(starRingEnd ℂ))^[n] u‖ = ‖u‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Complex.norm_conj, ih]

theorem norm_cj (ω : Fin 2 × Fin 2 × Fin 2) (u : ℂ) : ‖Cube.cj ω u‖ = ‖u‖ :=
  norm_iterate_conj _ u

theorem cj_sub (ω : Fin 2 × Fin 2 × Fin 2) (u v : ℂ) :
    Cube.cj ω u - Cube.cj ω v = Cube.cj ω (u - v) := by
  have h := Cube.cj_add ω (u - v) v
  rw [sub_add_cancel] at h
  rw [h]
  ring

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G]

/-- **A vertex is a translate of the base point**: `∫ F(x + s(w)) = ∫ F`. -/
theorem lintegral_vertex (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] {W : Type*}
    [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν] {F : G → ℝ≥0∞}
    (hF : Measurable F) {s : W → G} (hs : Measurable s) :
    ∫⁻ z, F (z.1 + s z.2) ∂(μ.prod ν) = ∫⁻ x, F x ∂μ := by
  rw [lintegral_prod_symm _ (Measurable.aemeasurable (f := fun z : G × W => F (z.1 + s z.2)) (hF.comp (measurable_fst.add (hs.comp measurable_snd))))]
  have inner : ∀ w, ∫⁻ x, F (x + s w) ∂μ = ∫⁻ x, F x ∂μ := fun w => by
    calc ∫⁻ x, F (x + s w) ∂μ = ∫⁻ x, F (s w + x) ∂μ :=
          lintegral_congr fun x => by rw [add_comm]
      _ = ∫⁻ x, F x ∂μ := lintegral_add_left_eq_self F (s w)
  simp only [inner, lintegral_const, measure_univ, mul_one]

theorem vtx_eq (ω : Fin 2 × Fin 2 × Fin 2) (z : G × G × G × G) :
    Cube.vtx ω z = z.1 + ((ω.1 : ℕ) • z.2.1 + (ω.2.1 : ℕ) • z.2.2.1 + (ω.2.2 : ℕ) • z.2.2.2) := by
  simp only [Cube.vtx, add_assoc]

/-- **The eight-factor telescoping bound**: `|‖g‖_U⁸ − ‖b‖_U⁸| ≤ 8 ‖g − b‖_{L¹}` for
measurable functions bounded by one. -/
theorem gowers8_L1_lipschitz (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (g b : G → ℂ) (hg : Measurable g) (hb : Measurable b) (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (hb1 : ∀ y, ‖b y‖ ≤ 1) :
    ‖Cube.gowers8 μ g - Cube.gowers8 μ b‖ₑ ≤ 8 * ∫⁻ y, ‖g y - b y‖ₑ ∂μ := by
  have hT : ∀ f : G → ℂ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      Integrable (Cube.cubeTerm (fun _ _ _ => f)) (μ.prod (μ.prod (μ.prod μ))) :=
    fun f hf hf1 => Integrable.of_bound
      (Cube.cubeTerm_measurable _ fun _ _ _ => hf).aestronglyMeasurable 1
      (ae_of_all _ fun z =>
        (Cube.cubeTerm_bound _ zero_le_one (fun _ _ _ x => hf1 x) z).trans (by norm_num))
  have hsm : ∀ ω : Fin 2 × Fin 2 × Fin 2, Measurable fun w : G × G × G =>
      (ω.1 : ℕ) • w.1 + (ω.2.1 : ℕ) • w.2.1 + (ω.2.2 : ℕ) • w.2.2 := fun ω => by fun_prop
  have hdm : Measurable fun y => ‖g y - b y‖ₑ := (hg.sub hb).enorm
  have hvm : ∀ ω : Fin 2 × Fin 2 × Fin 2,
      Measurable fun z : G × G × G × G => ‖g (Cube.vtx ω z) - b (Cube.vtx ω z)‖ₑ := by
    intro ω
    have h : Measurable fun z : G × G × G × G => Cube.vtx ω z := by
      simp only [Cube.vtx]
      fun_prop
    exact hdm.comp h
  -- the pointwise telescoping bound
  have hpt : ∀ z : G × G × G × G,
      ‖Cube.cubeTerm (fun _ _ _ => g) z - Cube.cubeTerm (fun _ _ _ => b) z‖ₑ ≤
        ∑ ω : Fin 2 × Fin 2 × Fin 2, ‖g (Cube.vtx ω z) - b (Cube.vtx ω z)‖ₑ := by
    intro z
    obtain ⟨x, a, c, d⟩ := z
    rw [Cube.cubeTerm_eq_prod, Cube.cubeTerm_eq_prod]
    have h := norm_prod_sub_prod_le univ
      (fun ω => Cube.cj ω (g (Cube.vtx ω (x, a, c, d))))
      (fun ω => Cube.cj ω (b (Cube.vtx ω (x, a, c, d))))
      (fun ω _ => by rw [norm_cj]; exact hg1 _) (fun ω _ => by rw [norm_cj]; exact hb1 _)
    simp only [cj_sub, norm_cj] at h
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖∏ ω, Cube.cj ω (g (Cube.vtx ω (x, a, c, d))) -
          ∏ ω, Cube.cj ω (b (Cube.vtx ω (x, a, c, d)))‖
        ≤ ENNReal.ofReal (∑ ω, ‖g (Cube.vtx ω (x, a, c, d)) - b (Cube.vtx ω (x, a, c, d))‖) :=
          ENNReal.ofReal_le_ofReal h
      _ = ∑ ω : Fin 2 × Fin 2 × Fin 2,
            ‖g (Cube.vtx ω (x, a, c, d)) - b (Cube.vtx ω (x, a, c, d))‖ₑ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => norm_nonneg _)]
          simp only [ofReal_norm]
  -- each vertex integrates to `‖g − b‖₁`
  have hvert : ∀ ω : Fin 2 × Fin 2 × Fin 2,
      ∫⁻ z, ‖g (Cube.vtx ω z) - b (Cube.vtx ω z)‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) =
        ∫⁻ y, ‖g y - b y‖ₑ ∂μ := by
    intro ω
    simp only [vtx_eq]
    exact lintegral_vertex μ (μ.prod (μ.prod μ)) (F := fun y => ‖g y - b y‖ₑ) hdm (hsm ω)
  unfold Cube.gowers8 Cube.cubeForm
  rw [← integral_sub (hT g hg hg1) (hT b hb hb1)]
  calc ‖∫ z, Cube.cubeTerm (fun _ _ _ => g) z - Cube.cubeTerm (fun _ _ _ => b) z
        ∂(μ.prod (μ.prod (μ.prod μ)))‖ₑ
      ≤ ∫⁻ z, ‖Cube.cubeTerm (fun _ _ _ => g) z - Cube.cubeTerm (fun _ _ _ => b) z‖ₑ
          ∂(μ.prod (μ.prod (μ.prod μ))) := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, ∑ ω : Fin 2 × Fin 2 × Fin 2, ‖g (Cube.vtx ω z) - b (Cube.vtx ω z)‖ₑ
          ∂(μ.prod (μ.prod (μ.prod μ))) := lintegral_mono hpt
    _ = ∑ ω : Fin 2 × Fin 2 × Fin 2,
          ∫⁻ z, ‖g (Cube.vtx ω z) - b (Cube.vtx ω z)‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) :=
        lintegral_finsetSum' _ fun ω _ => (hvm ω).aemeasurable
    _ = ∑ _ω : Fin 2 × Fin 2 × Fin 2, ∫⁻ y, ‖g y - b y‖ₑ ∂μ :=
        Finset.sum_congr rfl fun ω _ => hvert ω
    _ = 8 * ∫⁻ y, ‖g y - b y‖ₑ ∂μ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num

end

/-- The telescoping bound on `T₁₆` with its probability Haar measure. -/
theorem gowers8_L1_lipschitz_circle [Fact ((0 : ℝ) < 16)]
    [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
    [MeasurableSub₂ (AddCircle (16 : ℝ))] (g b : AddCircle (16 : ℝ) → ℂ) (hg : Measurable g)
    (hb : Measurable b) (hg1 : ∀ y, ‖g y‖ ≤ 1) (hb1 : ∀ y, ‖b y‖ ≤ 1) :
    ‖Cube.gowers8 AddCircle.haarAddCircle g - Cube.gowers8 AddCircle.haarAddCircle b‖ₑ ≤
      8 * ∫⁻ y, ‖g y - b y‖ₑ ∂AddCircle.haarAddCircle :=
  gowers8_L1_lipschitz _ g b hg hb hg1 hb1

end TrilinearHilbert.Manuscript.Telescope

/-!
# Lemma 4.9, last step (p. 25): the exact floor interpolation

Given a sampled chart atom `a` (Definition 4.1, `Chart.Atom`), a cutoff `η` supported in `(0, 1)`
and a partition of unity `∑_ℓ ρ₀(r − ℓ) = 1`, the paper puts `α = 2λ + θᵀCθ`,

  `χ̃(w, h, r) = χ(w − θh) η(h) ρ₀(r) e(−hθᵀCw + (λ + θᵀCθ)h² − βh)`,

and the atom in the enlarged chart `(w, h, r)` with `Θ = (θ, 1, α)` and the new matrix entry `−1`:

  `A(v) = c e(λv² + βv) ∑_{n,m,ℓ} χ̃(θv − n, v − m, αv − ℓ) e((θv)ᵀC(θv − n) − αv(v − m))`.

`floorAtom_eq` is **the exact identity `A(v) = η({v}) a(⌊v⌋)`**:

* the `ℓ`-sum is one (partition of unity);
* the support of `η` forces `m = ⌊v⌋`;
* with `h = v − ⌊v⌋`, `w = θv − n`, the amplitude is `χ(θ⌊v⌋ − n)` and the phase is
  `λm² + βm + (θm)ᵀC(θm − n)` (`floor_phase`, a polynomial identity).

Writing `A` as a chart atom of the enlarged dimension is bookkeeping (the quadratic form
`(Θv)ᵀ C̃ (Θv − (n,m,ℓ))` is `(θv)ᵀC(θv − n) − αv(v − m)`), not repeated here.
-/

namespace TrilinearHilbert.Manuscript.Chart

open Finset Complex
open scoped Classical Real

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- `α = 2λ + θᵀCθ`. -/
def alph (a : Atom ι) : ℝ := 2 * a.lam + qf a.C a.θ a.θ

/-- The enlarged amplitude `χ̃(w, h, r)`. -/
def chiT (a : Atom ι) (η ρ₀ : ℝ → ℂ) (w : ι → ℝ) (h r : ℝ) : ℂ :=
  a.χ (w - fun i => a.θ i * h) * η h * ρ₀ r *
    ep (-h * qf a.C a.θ w + (a.lam + qf a.C a.θ a.θ) * h ^ 2 - a.β * h)

/-- The interpolating atom `A(v)`. -/
def floorAtom (a : Atom ι) (η ρ₀ : ℝ → ℂ) (v : ℝ) : ℂ :=
  a.c * ep (a.lam * v ^ 2 + a.β * v) *
    ∑' n : ι → ℤ, ∑' m : ℤ, ∑' ℓ : ℤ,
      chiT a η ρ₀ (a.hv v - lat n) (v - m) (alph a * v - ℓ) *
        ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m))

theorem ep3 (x y z : ℝ) : ep (x + y + z) = ep x * ep y * ep z := by
  rw [ep_add, ep_add]

/-- **The phase identity** (with `h = v − m`, `w = θv − n`). -/
theorem floor_phase (a : Atom ι) (n : ι → ℤ) (v m : ℝ) :
    a.lam * v ^ 2 + a.β * v +
        (-(v - m) * qf a.C a.θ (a.hv v - lat n) + (a.lam + qf a.C a.θ a.θ) * (v - m) ^ 2 -
          a.β * (v - m)) +
        (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m)) =
      a.lam * m ^ 2 + a.β * m + qf a.C (a.hv m) (a.hv m - lat n) := by
  have hq1 : ∀ t : ℝ, qf a.C a.θ (a.hv t - lat n) = t * qf a.C a.θ a.θ - qf a.C a.θ (lat n) :=
    fun t => by
      rw [qf_sub_right]
      unfold Atom.hv
      rw [qf_smul_right]
  have hq2 : ∀ t : ℝ, qf a.C (a.hv t) (a.hv t - lat n) = t * qf a.C a.θ (a.hv t - lat n) :=
    fun t => by
      unfold Atom.hv
      rw [qf_smul_left]
  rw [hq2 v, hq2 m, hq1 v, hq1 m]
  unfold alph
  ring

/-- The amplitude argument: `(θv − n) − θ(v − m) = θm − n`. -/
theorem floor_arg (a : Atom ι) (n : ι → ℤ) (v m : ℝ) :
    (a.hv v - lat n) - (fun i => a.θ i * (v - m)) = a.hv m - lat n := by
  funext i
  simp only [Atom.hv, Pi.sub_apply]
  ring

/-- **The exact floor interpolation** `A(v) = η({v}) a(⌊v⌋)`. -/
theorem floorAtom_eq (a : Atom ι) {η ρ₀ : ℝ → ℂ} (hη : ∀ h, η h ≠ 0 → 0 < h ∧ h < 1)
    (hρ : ∀ r, ∑' ℓ : ℤ, ρ₀ (r - ℓ) = 1) (v : ℝ) :
    floorAtom a η ρ₀ v = η (Int.fract v) * a.eval (⌊v⌋ : ℝ) := by
  -- the summand without `ρ₀`
  set Q : (ι → ℤ) → ℤ → ℂ := fun n m =>
    a.χ ((a.hv v - lat n) - fun i => a.θ i * (v - m)) * η (v - m) *
      ep (-(v - m) * qf a.C a.θ (a.hv v - lat n) + (a.lam + qf a.C a.θ a.θ) * (v - m) ^ 2 -
        a.β * (v - m)) *
      ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m)) with hQ
  -- the `ℓ`-sum is one
  have hl : ∀ (n : ι → ℤ) (m : ℤ), ∑' ℓ : ℤ, chiT a η ρ₀ (a.hv v - lat n) (v - m) (alph a * v - ℓ) *
      ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m)) = Q n m := by
    intro n m
    calc ∑' ℓ : ℤ, chiT a η ρ₀ (a.hv v - lat n) (v - m) (alph a * v - ℓ) *
          ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m))
        = ∑' ℓ : ℤ, ρ₀ (alph a * v - ℓ) * Q n m :=
          tsum_congr fun ℓ => by
            simp only [chiT, hQ]
            ring
      _ = (∑' ℓ : ℤ, ρ₀ (alph a * v - ℓ)) * Q n m := tsum_mul_right
      _ = Q n m := by rw [hρ, one_mul]
  -- only `m = ⌊v⌋` survives
  have hm : ∀ n, ∑' m : ℤ, Q n m = Q n ⌊v⌋ := by
    intro n
    refine tsum_eq_single ⌊v⌋ fun m hm => ?_
    have h0 : η (v - m) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hη _ hne
      apply hm
      rw [eq_comm, Int.floor_eq_iff]
      constructor <;> linarith
    simp only [hQ, h0, mul_zero, zero_mul]
  -- the surviving summand
  have hn : ∀ n, ep (a.lam * v ^ 2 + a.β * v) * Q n ⌊v⌋ =
      η (Int.fract v) * ep (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ)) *
        termU a.χ a.C (a.hv (⌊v⌋ : ℝ)) n := by
    intro n
    have hfr : v - ((⌊v⌋ : ℤ) : ℝ) = Int.fract v := Int.self_sub_floor v
    simp only [hQ, termU]
    rw [floor_arg a n v (⌊v⌋ : ℝ), hfr]
    calc ep (a.lam * v ^ 2 + a.β * v) *
          (a.χ (a.hv (⌊v⌋ : ℝ) - lat n) * η (Int.fract v) *
            ep (-(Int.fract v) * qf a.C a.θ (a.hv v - lat n) +
              (a.lam + qf a.C a.θ a.θ) * (Int.fract v) ^ 2 - a.β * (Int.fract v)) *
            ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (Int.fract v)))
        = η (Int.fract v) * a.χ (a.hv (⌊v⌋ : ℝ) - lat n) *
            ep (a.lam * v ^ 2 + a.β * v +
              (-(Int.fract v) * qf a.C a.θ (a.hv v - lat n) +
                (a.lam + qf a.C a.θ a.θ) * (Int.fract v) ^ 2 - a.β * (Int.fract v)) +
              (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (Int.fract v))) := by
          rw [ep3]
          ring
      _ = η (Int.fract v) * a.χ (a.hv (⌊v⌋ : ℝ) - lat n) *
            ep (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ) +
              qf a.C (a.hv (⌊v⌋ : ℝ)) (a.hv (⌊v⌋ : ℝ) - lat n)) := by
          rw [← hfr, floor_phase a n v (⌊v⌋ : ℝ)]
      _ = η (Int.fract v) * ep (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ)) *
            (a.χ (a.hv (⌊v⌋ : ℝ) - lat n) *
              ep (qf a.C (a.hv (⌊v⌋ : ℝ)) (a.hv (⌊v⌋ : ℝ) - lat n))) := by
          rw [ep_add (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ))]
          ring
  unfold floorAtom Atom.eval
  simp only [hl, hm]
  have hsum : ep (a.lam * v ^ 2 + a.β * v) * ∑' n, Q n ⌊v⌋ =
      η (Int.fract v) * ep (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ)) *
        ∑' n, termU a.χ a.C (a.hv (⌊v⌋ : ℝ)) n :=
    calc _ = ∑' n, ep (a.lam * v ^ 2 + a.β * v) * Q n ⌊v⌋ := tsum_mul_left.symm
      _ = ∑' n, η (Int.fract v) * ep (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ)) *
            termU a.χ a.C (a.hv (⌊v⌋ : ℝ)) n := tsum_congr hn
      _ = _ := tsum_mul_left
  calc _ = a.c * (ep (a.lam * v ^ 2 + a.β * v) * ∑' n, Q n ⌊v⌋) := mul_assoc _ _ _
    _ = _ := by
        rw [hsum]
        ring

end

end TrilinearHilbert.Manuscript.Chart

/-!
# Lemma 4.9 (pp. 25–26): the interpolating function is a chart atom of bounded complexity

`Section04/Lemma4_9_Chart.lean` proves `A(v) = η({v}) a(⌊v⌋)` for the triple lattice sum `floorAtom`.  Here:

* `enl a η` — the atom on `ι ⊕ Fin 2` with `Θ = (θ, 1, α)` and the extra matrix entry `−1`;
* `enl_eval` — its value is `floorAtom a η ρ₀`;
* `etaE E` — the cutoff `η`, zero outside `(0,1)`, one on `[1/E, 1 − 1/E]`;
* `enl_cx` — if `λ, β, θ ∈ [0,1]`, the complexity of `enl a (etaE E)` is at most `enlH d H E`,
  a fixed polynomial in `H`, `E` and `d`.
-/

namespace TrilinearHilbert.Manuscript.Chart

open Finset
open scoped Real

noncomputable section

/-! ### The cutoff -/

theorem st_le (x : ℝ) : ‖st x‖ ≤ 1 := by
  unfold st
  rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ Native.cutoffStep x from
    Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- `η(h) = s(E h) s(E(1 − h))`. -/
def etaE (E : ℕ) (h : ℝ) : ℂ := st ((E : ℝ) * h) * st ((E : ℝ) * (1 - h))

theorem etaE_le (E : ℕ) (h : ℝ) : ‖etaE E h‖ ≤ 1 := by
  unfold etaE
  rw [norm_mul]
  exact mul_le_one₀ (st_le _) (norm_nonneg _) (st_le _)

theorem etaE_support {E : ℕ} {h : ℝ} (hh : etaE E h ≠ 0) : 0 < h ∧ h < 1 := by
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  constructor
  · by_contra h0
    refine hh ?_
    unfold etaE
    rw [st_zero (mul_nonpos_of_nonneg_of_nonpos hE (not_lt.1 h0)), zero_mul]
  · by_contra h0
    refine hh ?_
    unfold etaE
    rw [st_zero (x := (E : ℝ) * (1 - h))
      (mul_nonpos_of_nonneg_of_nonpos hE (by linarith [not_lt.1 h0])), mul_zero]

theorem etaE_one {E : ℕ} (hE : 1 ≤ E) {h : ℝ} (h1 : 1 / (E : ℝ) ≤ h) (h2 : h ≤ 1 - 1 / (E : ℝ)) :
    etaE E h = 1 := by
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  unfold etaE
  rw [st_one, st_one, mul_one]
  · have h3 : 1 / (E : ℝ) ≤ 1 - h := by linarith
    rw [div_le_iff₀ hE0] at h3
    linarith
  · rw [div_le_iff₀ hE0] at h1
    linarith

/-- `1 − η` has absolute value at most one, since `η` takes values in `[0,1]`. -/
theorem one_sub_etaE_le (E : ℕ) (h : ℝ) : ‖1 - etaE E h‖ ≤ 1 := by
  set a := Native.cutoffStep ((E : ℝ) * h) with ha
  set b := Native.cutoffStep ((E : ℝ) * (1 - h)) with hb
  have a0 : 0 ≤ a := Real.smoothTransition.nonneg _
  have a1 : a ≤ 1 := Real.smoothTransition.le_one _
  have b0 : 0 ≤ b := Real.smoothTransition.nonneg _
  have b1 : b ≤ 1 := Real.smoothTransition.le_one _
  have e : (1 : ℂ) - etaE E h = ((1 - a * b : ℝ) : ℂ) := by
    show (1 : ℂ) - (a : ℂ) * (b : ℂ) = _
    push_cast
    rfl
  have h1 : a * b ≤ 1 := mul_le_one₀ a1 b0 b1
  have h0 : 0 ≤ a * b := mul_nonneg a0 b0
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

theorem etaE_gev {g : ℕ} (hg : 5 ≤ g) {E : ℕ} (hE : 1 ≤ E) :
    Gev g (4 * (3000 * E) * (3000 * E)) (etaE E) := by
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) ≤ E := by linarith
  have hn : ‖(E : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ E := by
    rw [norm_smul, Real.norm_of_nonneg hE0]
    calc (E : ℝ) * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ E * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hE0
      _ = E := mul_one _
  have hn' : ‖-((E : ℝ) • ContinuousLinearMap.id ℝ ℝ)‖ ≤ E := by
    rw [norm_neg]
    exact hn
  have h1 := (step_gev hg).comp_affine (by omega) (by norm_num) hE1 _ hn 0
  have h2 := (step_gev hg).comp_affine (by omega) (by norm_num) hE1 _ hn' (E : ℝ)
  have h3 := h1.mul (by omega) (by linarith) (by linarith) h2
  have e : etaE E = fun x => st (((E : ℝ) • ContinuousLinearMap.id ℝ ℝ) x + 0) *
      st ((-((E : ℝ) • ContinuousLinearMap.id ℝ ℝ)) x + E) := by
    funext x
    show st ((E : ℝ) * x) * st ((E : ℝ) * (1 - x)) = st ((E : ℝ) * x + 0) * st (-((E : ℝ) * x) + E)
    rw [add_zero, show (E : ℝ) * (1 - x) = -((E : ℝ) * x) + E by ring]
  rw [e]
  exact h3

/-! ### The enlarged atom -/

variable {ι : Type*} [Fintype ι]

/-- The matrix `C̃`, with the additional entry `−1` in position `(r, h)`. -/
def enlC (C : Matrix ι ι ℚ) : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℚ :=
  Matrix.fromBlocks C 0 0 !![0, 0; -1, 0]

/-- The enlarged atom. -/
def enl (a : Atom ι) (η : ℝ → ℂ) : Atom (ι ⊕ Fin 2) where
  lam := a.lam
  β := a.β
  θ := Sum.elim a.θ ![1, alph a]
  C := enlC a.C
  χ := fun x => chiT a η rho0 (fun i => x (Sum.inl i)) (x (Sum.inr 0)) (x (Sum.inr 1))
  c := a.c

theorem qf_enlC (C : Matrix ι ι ℚ) (x y : ι ⊕ Fin 2 → ℝ) :
    qf (enlC C) x y = qf C (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i)) -
      x (Sum.inr 1) * y (Sum.inr 0) := by
  unfold enlC
  rw [qf_blocks, sub_eq_add_neg]
  congr 1
  unfold qf
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  show x (Sum.inr 0) * (((0 : ℚ) : ℝ) * y (Sum.inr 0)) + x (Sum.inr 0) * (((0 : ℚ) : ℝ) *
    y (Sum.inr 1)) + (x (Sum.inr 1) * (((-1 : ℚ) : ℝ) * y (Sum.inr 0)) +
      x (Sum.inr 1) * (((0 : ℚ) : ℝ) * y (Sum.inr 1))) = _
  push_cast
  ring

/-- The support of the enlarged amplitude. -/
theorem enl_supp {a : Atom ι} {η : ℝ → ℂ} (hη : ∀ h, η h ≠ 0 → 0 < h ∧ h < 1) {R : ℝ} (hR : 0 ≤ R)
    (hs : Supp a.χ R) (hθ : ∀ i, 0 ≤ a.θ i ∧ a.θ i ≤ 1) : Supp (enl a η).χ (R + 1) := by
  intro x hx i
  have hx' : a.χ ((fun i => x (Sum.inl i)) - fun i => a.θ i * x (Sum.inr 0)) * η (x (Sum.inr 0)) *
    rho0 (x (Sum.inr 1)) * ep _ ≠ 0 := hx
  have h1 := left_ne_zero_of_mul hx'
  have h2 := right_ne_zero_of_mul h1
  have h3 := left_ne_zero_of_mul h1
  have h4 := right_ne_zero_of_mul h3
  have h5 := left_ne_zero_of_mul h3
  obtain ⟨k1, k2⟩ := hη _ h4
  rcases i with i | i
  · have h6 : |x (Sum.inl i) - a.θ i * x (Sum.inr 0)| ≤ R := hs _ h5 i
    have h7 : |a.θ i * x (Sum.inr 0)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hθ i).1 k1.le)]
      exact mul_le_one₀ (hθ i).2 k1.le k2.le
    calc |x (Sum.inl i)| = |(x (Sum.inl i) - a.θ i * x (Sum.inr 0)) + a.θ i * x (Sum.inr 0)| := by
          rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ R + 1 := add_le_add h6 h7
  · have k3 : |x (Sum.inr 0)| ≤ R + 1 := by
      rw [abs_of_pos k1]
      linarith
    have k4 : |x (Sum.inr 1)| ≤ R + 1 := by linarith [rho0_support h2]
    fin_cases i
    · exact k3
    · exact k4

/-- **The enlarged atom is the interpolating function.** -/
theorem enl_eval (a : Atom ι) {η : ℝ → ℂ} {R : ℝ} (hs : Supp (enl a η).χ R) (v : ℝ) :
    (enl a η).eval v = floorAtom a η rho0 v := by
  set T : (ι ⊕ Fin 2 → ℤ) → ℂ := termU (enl a η).χ (enl a η).C ((enl a η).hv v) with hT
  have hsum : Summable T := (summable_term hs _ _).of_norm
  set e₁ := Equiv.sumArrowEquivProdArrow ι (Fin 2) ℤ with he₁
  set e : (ι ⊕ Fin 2 → ℤ) ≃ (ι → ℤ) × (ℤ × ℤ) :=
    e₁.trans ((Equiv.refl _).prodCongr (finTwoArrowEquiv ℤ)) with he
  have hS' : Summable fun q => T (e.symm q) := (e.symm.summable_iff (f := T)).2 hsum
  have hterm : ∀ (n : ι → ℤ) (m l : ℤ), T (e.symm (n, (m, l))) =
      chiT a η rho0 (a.hv v - lat n) (v - m) (alph a * v - l) *
        ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m)) := by
    intro n m l
    set u := (enl a η).hv v - lat (e.symm (n, (m, l))) with hu
    have u1 : (fun i => u (Sum.inl i)) = a.hv v - lat n := rfl
    have u2 : u (Sum.inr 0) = v - m := by
      show (1 : ℝ) * v - (m : ℝ) = _
      rw [one_mul]
    have u3 : u (Sum.inr 1) = alph a * v - l := rfl
    show chiT a η rho0 (fun i => u (Sum.inl i)) (u (Sum.inr 0)) (u (Sum.inr 1)) *
      ep (qf (enlC a.C) ((enl a η).hv v) u) = _
    rw [qf_enlC, u1, u2, u3]
    rfl
  have htot : ∑' N, T N = ∑' n : ι → ℤ, ∑' m : ℤ, ∑' l : ℤ,
      chiT a η rho0 (a.hv v - lat n) (v - m) (alph a * v - l) *
        ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m)) := by
    calc ∑' N, T N = ∑' q, T (e.symm q) := (e.symm.tsum_eq T).symm
      _ = ∑' n, ∑' p : ℤ × ℤ, T (e.symm (n, p)) := hS'.tsum_prod
      _ = ∑' n, ∑' m, ∑' l, T (e.symm (n, (m, l))) :=
          tsum_congr fun n => (hS'.prod_factor n).tsum_prod
      _ = _ := tsum_congr fun n => tsum_congr fun m => tsum_congr fun l => hterm n m l
  show a.c * ep (a.lam * v ^ 2 + a.β * v) * ∑' N, T N = _
  rw [htot]
  rfl

/-! ### The complexity -/

/-- The bilinear form in the amplitude: `−h (θᵀCw') + (λ + θᵀCθ) h h'`. -/
def phB (a : Atom ι) : (ι ⊕ Fin 2 → ℝ) →ₗ[ℝ] (ι ⊕ Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => -x (Sum.inr 0) * qfL a.C a.θ (fun i => y (Sum.inl i)) +
      (a.lam + qf a.C a.θ a.θ) * (x (Sum.inr 0) * y (Sum.inr 0)))
    (fun x x' y => by
      have key : ∀ X X' L c Y : ℝ, -(X + X') * L + c * ((X + X') * Y) =
          (-X * L + c * (X * Y)) + (-X' * L + c * (X' * Y)) := fun X X' L c Y => by ring
      exact key (x (Sum.inr 0)) (x' (Sum.inr 0)) _ _ _)
    (fun s x y => by
      have key : ∀ s X L c Y : ℝ, -(s * X) * L + c * ((s * X) * Y) =
          s * (-X * L + c * (X * Y)) := fun s X L c Y => by ring
      exact key s (x (Sum.inr 0)) _ _ _)
    (fun x y y' => by
      have h : qfL a.C a.θ (fun i => (y + y') (Sum.inl i)) =
          qfL a.C a.θ (fun i => y (Sum.inl i)) + qfL a.C a.θ (fun i => y' (Sum.inl i)) :=
        map_add (qfL a.C a.θ) (fun i => y (Sum.inl i)) (fun i => y' (Sum.inl i))
      have key : ∀ X L L₁ L₂ c Y Y' : ℝ, L = L₁ + L₂ → -X * L + c * (X * (Y + Y')) =
          (-X * L₁ + c * (X * Y)) + (-X * L₂ + c * (X * Y')) := by
        intro X L L₁ L₂ c Y Y' hL
        rw [hL]
        ring
      exact key (x (Sum.inr 0)) _ _ _ _ (y (Sum.inr 0)) (y' (Sum.inr 0)) h)
    (fun s x y => by
      have h : qfL a.C a.θ (fun i => (s • y) (Sum.inl i)) =
          s * qfL a.C a.θ (fun i => y (Sum.inl i)) :=
        map_smul (qfL a.C a.θ) s (fun i => y (Sum.inl i))
      have key : ∀ X L L₁ c Y : ℝ, L = s * L₁ → -X * L + c * (X * (s * Y)) =
          s * (-X * L₁ + c * (X * Y)) := by
        intro X L L₁ c Y hL
        rw [hL]
        ring
      exact key (x (Sum.inr 0)) _ _ _ (y (Sum.inr 0)) h)

theorem phB_apply (a : Atom ι) (x y : ι ⊕ Fin 2 → ℝ) :
    phB a x y = -x (Sum.inr 0) * qf a.C a.θ (fun i => y (Sum.inl i)) +
      (a.lam + qf a.C a.θ a.θ) * (x (Sum.inr 0) * y (Sum.inr 0)) := by
  rw [← qfL_apply]
  rfl

/-- The factor `d² H + 1`. -/
def bigQ (d H : ℕ) : ℝ := 2 * ((d : ℝ) ^ 2 * 1 * H) + 1

theorem phB_bound {a : Atom ι} {H : ℕ} (hC : ∀ i j, Cramer.BH H (a.C i j))
    (hθ : ∀ i, 0 ≤ a.θ i ∧ a.θ i ≤ 1) (hl : 0 ≤ a.lam ∧ a.lam ≤ 1) (x y : ι ⊕ Fin 2 → ℝ) :
    ‖phB a x y‖ ≤ bigQ (Fintype.card ι) H * ‖x‖ * ‖y‖ := by
  set t : ℝ := (Fintype.card ι : ℝ) ^ 2 * 1 * H with ht
  have ht0 : 0 ≤ t := by positivity
  have hθ' : ∀ i, |a.θ i| ≤ 1 := fun i => by
    rw [abs_of_nonneg (hθ i).1]
    exact (hθ i).2
  have hn : ‖qfL a.C a.θ‖ ≤ t := qfL_norm hC zero_le_one hθ'
  have q1 : |qf a.C a.θ (fun i => y (Sum.inl i))| ≤ t * ‖y‖ := by
    rw [← qfL_apply, ← Real.norm_eq_abs]
    refine ((qfL a.C a.θ).le_opNorm _).trans (mul_le_mul hn ?_ (norm_nonneg _) ht0)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => norm_le_pi_norm y (Sum.inl i)
  have q2 : |qf a.C a.θ a.θ| ≤ t := by
    rw [← qfL_apply, ← Real.norm_eq_abs]
    refine ((qfL a.C a.θ).le_opNorm _).trans ?_
    have h1 : ‖a.θ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [Real.norm_eq_abs]
      exact hθ' i
    calc ‖qfL a.C a.θ‖ * ‖a.θ‖ ≤ t * 1 := mul_le_mul hn h1 (norm_nonneg _) ht0
      _ = t := mul_one t
  have x0 : |x (Sum.inr 0)| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x (Sum.inr 0)
  have y0 : |y (Sum.inr 0)| ≤ ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm y (Sum.inr 0)
  have q3 : |a.lam + qf a.C a.θ a.θ| ≤ 1 + t := by
    refine (abs_add_le _ _).trans (add_le_add ?_ q2)
    rw [abs_of_nonneg hl.1]
    exact hl.2
  rw [phB_apply, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  have r1 : |-x (Sum.inr 0) * qf a.C a.θ (fun i => y (Sum.inl i))| ≤ ‖x‖ * (t * ‖y‖) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul x0 q1 (abs_nonneg _) (norm_nonneg _)
  have r2 : |(a.lam + qf a.C a.θ a.θ) * (x (Sum.inr 0) * y (Sum.inr 0))| ≤
      (1 + t) * (‖x‖ * ‖y‖) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul q3 (mul_le_mul x0 y0 (abs_nonneg _) (norm_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith)
  refine (add_le_add r1 r2).trans (le_of_eq ?_)
  unfold bigQ
  rw [← ht]
  ring

/-- Substitution `w ↦ w − θ h`. -/
def subL (θ : ι → ℝ) : (ι ⊕ Fin 2 → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i) -
    θ i • ContinuousLinearMap.proj (Sum.inr 0)

theorem subL_norm {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) : ‖subL θ‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  show ‖x (Sum.inl i) - θ i * x (Sum.inr 0)‖ ≤ 2 * ‖x‖
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_le_pi_norm x (Sum.inl i)
  have h2 := norm_le_pi_norm x (Sum.inr 0)
  have h3 : ‖θ i * x (Sum.inr 0)‖ ≤ 1 * ‖x‖ := by
    rw [norm_mul, Real.norm_of_nonneg (hθ i).1]
    exact mul_le_mul (hθ i).2 h2 (norm_nonneg _) zero_le_one
  linarith

/-- The Gevrey constant of the enlarged amplitude. -/
def enlA (d H E : ℕ) : ℝ :=
  4 * (4 * (4 * (4 * (H * 2) * (4 * (3000 * E) * (3000 * E))) * 36000000) * (7 * 1)) *
    quadK (bigQ d H) (H + 1)

theorem enlA_nonneg (d H E : ℕ) : 0 ≤ enlA d H E := by
  have hHr : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have h1 := one_le_quadK (M := bigQ d H) (R := (H : ℝ) + 1)
    (by unfold bigQ; positivity) (by linarith)
  have h2 : 0 ≤ quadK (bigQ d H) ((H : ℝ) + 1) := by linarith
  unfold enlA
  exact mul_nonneg (by positivity) h2

/-- The enlarged complexity. -/
def enlH (d H E : ℕ) : ℕ := ⌈enlA d H E⌉₊ + 9 * H

theorem enl_gev {g : ℕ} (hg : 5 ≤ g) {a : Atom ι} {H E : ℕ} (hH : 2 ≤ H) (hE : 1 ≤ E)
    (hχ : Gev g H a.χ) (hs : Supp a.χ H) (hC : ∀ i j, Cramer.BH H (a.C i j))
    (hθ : ∀ i, 0 ≤ a.θ i ∧ a.θ i ≤ 1) (hl : 0 ≤ a.lam ∧ a.lam ≤ 1) (hβ : 0 ≤ a.β ∧ a.β ≤ 1) :
    Gev g (enlA (Fintype.card ι) H E) (enl a (etaE E)).χ := by
  have hg1 : 1 ≤ g := by omega
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hEr : (1 : ℝ) ≤ E := by exact_mod_cast hE
  -- the factors
  have f1 : Gev g (H * 2) fun x : ι ⊕ Fin 2 → ℝ => a.χ (subL a.θ x + 0) :=
    hχ.comp_affine hg1 (by linarith) (by norm_num) (subL a.θ) (subL_norm hθ) 0
  have f2 : Gev g (4 * (3000 * E) * (3000 * E)) fun x : ι ⊕ Fin 2 → ℝ => etaE E (x (Sum.inr 0)) :=
    coord_gev hg1 (by positivity) (etaE_gev hg hE) (Sum.inr 0)
  have f3 : Gev g 36000000 fun x : ι ⊕ Fin 2 → ℝ => rho0 (x (Sum.inr 1)) :=
    coord_gev hg1 (by norm_num) (rho0_gev hg) (Sum.inr 1)
  have hln : ‖(-a.β) • (ContinuousLinearMap.proj (Sum.inr 0) : (ι ⊕ Fin 2 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hβ.1]
    exact mul_le_one₀ hβ.2 (norm_nonneg _) (proj_norm _)
  have f4 := ep_linear hg1 _ le_rfl hln 0
  have c1 : (1 : ℝ) ≤ H * 2 := by linarith
  have c2 : (1 : ℝ) ≤ 4 * (3000 * E) * (3000 * E) := by
    have h := mul_le_mul hEr hEr zero_le_one (by linarith)
    linarith
  have c3 : (1 : ℝ) ≤ 4 * (H * 2) * (4 * (3000 * E) * (3000 * E)) := by
    have h := mul_le_mul c1 c2 zero_le_one (by linarith)
    linarith
  have c4 : (1 : ℝ) ≤ 4 * (4 * (H * 2) * (4 * (3000 * E) * (3000 * E))) * 36000000 := by linarith
  have c5 : (1 : ℝ) ≤ 4 * (4 * (4 * (H * 2) * (4 * (3000 * E) * (3000 * E))) * 36000000) * (7 * 1) := by
    linarith
  have p1 := (((f1.mul hg1 c1 c2 f2).mul hg1 c3 (by norm_num) f3).mul hg1 c4 (by norm_num) f4)
  -- the quadratic phase
  have hQ0 : 0 ≤ bigQ (Fintype.card ι) H := by
    unfold bigQ
    positivity
  set β := (phB a).mkContinuous₂ _ (phB_bound hC hθ hl) with hβd
  have hβn : ‖β‖ ≤ bigQ (Fintype.card ι) H := LinearMap.mkContinuous₂_norm_le _ hQ0 _
  have hR0 : (0 : ℝ) ≤ H + 1 := by linarith
  have hK := one_le_quadK hQ0 hR0
  have hsupp := enl_supp (η := etaE E) (fun h hh => etaE_support hh) (by linarith) hs hθ
  have e : (enl a (etaE E)).χ = fun x => (a.χ (subL a.θ x + 0) * etaE E (x (Sum.inr 0)) *
      rho0 (x (Sum.inr 1)) *
        ep (((-a.β) • (ContinuousLinearMap.proj (Sum.inr 0) : (ι ⊕ Fin 2 → ℝ) →L[ℝ] ℝ)) x + 0)) *
          ep (β x x) := by
    funext x
    have h1 : subL a.θ x + 0 =
        (fun i => x (Sum.inl i)) - fun i => a.θ i * x (Sum.inr 0) := by
      rw [add_zero]
      rfl
    have h2 : β x x = phB a x x := rfl
    have h3 : ((-a.β) • (ContinuousLinearMap.proj (Sum.inr 0) : (ι ⊕ Fin 2 → ℝ) →L[ℝ] ℝ)) x + 0 =
        -a.β * x (Sum.inr 0) := add_zero _
    rw [h1, h2, h3, phB_apply, mul_assoc _ (ep _) (ep _), ← ep_add]
    show _ * ep (-x (Sum.inr 0) * qf a.C a.θ (fun i => x (Sum.inl i)) +
      (a.lam + qf a.C a.θ a.θ) * x (Sum.inr 0) ^ 2 - a.β * x (Sum.inr 0)) = _
    congr 2
    ring
  rw [e]
  refine p1.mul_local hg1 c5 hK (R := (H : ℝ) + 1) (fun x hx => ?_)
    (fun n => (ep_contDiff n).comp (quad_contDiff β n))
    fun x hx n => quad_at hg1 β hβn hR0 hx n
  refine (pi_norm_le_iff_of_nonneg hR0).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine hsupp x ?_ i
  rw [e]
  exact mul_ne_zero hx (by
    intro h0
    have h1 := ep_norm (β x x)
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1)

/-- **The complexity of the enlarged atom.** -/
theorem enl_cx {g : ℕ} (hg : 5 ≤ g) {a : Atom ι} {H E : ℕ} (ha : Cx g H a) (hE : 1 ≤ E)
    (hθ : ∀ i, 0 ≤ a.θ i ∧ a.θ i ≤ 1) (hl : 0 ≤ a.lam ∧ a.lam ≤ 1) (hβ : 0 ≤ a.β ∧ a.β ≤ 1) :
    Cx g (enlH (Fintype.card ι) H E) (enl a (etaE E)) := by
  have hH := ha.base
  have h9 : 9 * H ≤ enlH (Fintype.card ι) H E := Nat.le_add_left _ _
  have hHr : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hG := enl_gev hg hH hE ha.gev ha.supp ha.height hθ hl hβ
  have hA0 := enlA_nonneg (Fintype.card ι) H E
  refine ⟨by omega, ?_, ?_, ?_, ?_, ha.unit⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    have h1 : Real.log ((9 * H : ℕ) : ℝ) ≤ Real.log (enlH (Fintype.card ι) H E : ℕ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 9 * H)) (by exact_mod_cast h9)
    have h2 : Real.log ((9 * H : ℕ) : ℝ) = Real.log 9 + Real.log H := by
      rw [Nat.cast_mul, Real.log_mul (by norm_num) hHr.ne']
      norm_num
    have h3 : (2 : ℝ) ≤ Real.log 9 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h5 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h5]
      calc Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h4 2
        _ = 9 := by norm_num
    linarith [ha.dim]
  · have h1 : 1 ≤ enlH (Fintype.card ι) H E := by omega
    have hz : Cramer.BH (enlH (Fintype.card ι) H E) 0 := bh_zero h1
    have h1' : Cramer.BH (enlH (Fintype.card ι) H E) (-1) :=
      ⟨-1, 1, one_pos, h1, by
        rw [abs_neg, abs_one]
        exact_mod_cast h1, by norm_num⟩
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact (ha.height i j).mono (by omega)
    · exact hz
    · exact hz
    · fin_cases i <;> fin_cases j
      · exact hz
      · exact hz
      · exact h1'
      · exact hz
  · intro x hx i
    refine (enl_supp (η := etaE E) (fun h hh => etaE_support hh) hHr.le ha.supp hθ x hx i).trans ?_
    have h1 : ((H + 1 : ℕ) : ℝ) ≤ (enlH (Fintype.card ι) H E : ℕ) := by
      exact_mod_cast (by omega : H + 1 ≤ enlH (Fintype.card ι) H E)
    push_cast at h1
    exact h1
  · refine hG.mono hA0 ((Nat.le_ceil _).trans ?_)
    exact_mod_cast Nat.le_add_right _ _

end

end TrilinearHilbert.Manuscript.Chart

/-!
# Lemma 4.9 (pp. 24–25): a sampled chart with bounded parameters

For an *integer* matrix `C`, the function

  `n ↦ e(q₀ + q₁ n + q₂ n²) ∑_m χ(z₀ + nθ − m) e((z₀ + nθ)ᵀ C (z₀ + nθ − m))`

of an integer `n`, with arbitrary real `q₀, q₁, q₂, z₀, θ`, agrees at every integer with a chart atom
whose parameters `λ, β, θ` lie in `[0, 1)` and whose complexity depends only on `C` and `χ`
(`reduce_sample`).  The integer parts of `z₀` and `θ` are removed by shifting the lattice sum; the
fractional part of `z₀` goes into the amplitude.  This combines the use of Lemma 4.2 on p. 25 with
the reduction modulo one there; since the matrices coming from the nilmanifold are integral, no
denominators have to be cleared.
-/

namespace TrilinearHilbert.Manuscript.Chart

open Finset
open scoped Real

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- An integral form takes integer values at integer vectors. -/
theorem qf_int {C : Matrix ι ι ℚ} (hC : ∀ i j, ∃ z : ℤ, C i j = z) (l m : ι → ℤ) :
    ∃ z : ℤ, qf C (lat l) (lat m) = z := by
  choose z hz using hC
  refine ⟨∑ i, ∑ j, l i * (z i j * m j), ?_⟩
  push_cast
  unfold qf lat
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hz i j, Rat.cast_intCast]

/-- Integer multiples of integers can be removed from the coefficients of a sampled phase. -/
theorem ep_fract (c₁ c₂ : ℝ) (n : ℤ) :
    ep (Int.fract c₂ * (n : ℝ) ^ 2 + Int.fract c₁ * n) = ep (c₂ * (n : ℝ) ^ 2 + c₁ * n) := by
  have e : Int.fract c₂ * (n : ℝ) ^ 2 + Int.fract c₁ * n =
      (c₂ * (n : ℝ) ^ 2 + c₁ * n) - ((⌊c₂⌋ * n ^ 2 + ⌊c₁⌋ * n : ℤ) : ℝ) := by
    rw [← Int.self_sub_floor c₂, ← Int.self_sub_floor c₁]
    push_cast
    ring
  rw [e, ep_sub_int]

/-- The amplitude after the shift by `a`. -/
def shiftChi (C : Matrix ι ι ℚ) (χ : (ι → ℝ) → ℂ) (a : ι → ℝ) (w : ι → ℝ) : ℂ :=
  χ (w + a) * ep (qf C a (w + a))

/-- One summand after the shift of the lattice variable. -/
theorem shift_term {C : Matrix ι ι ℚ} (hC : ∀ i j, ∃ z : ℤ, C i j = z) (χ : (ι → ℝ) → ℂ)
    (y a : ι → ℝ) (l m : ι → ℤ) :
    termU χ C (y + a + lat l) (m + l) =
      ep (qf C y a + qf C (lat l) (y + a)) * termU (shiftChi C χ a) C y m := by
  obtain ⟨z, hz⟩ := qf_int hC l m
  have e1 : y + a + lat l - lat (m + l) = y - lat m + a := by
    rw [lat_add]
    abel
  have e2 : qf C (y + a + lat l) (y - lat m + a) =
      (qf C y a + qf C (lat l) (y + a)) + qf C y (y - lat m) + qf C a (y - lat m + a) - z := by
    have h1 : qf C (lat l) (y - lat m + a) = qf C (lat l) (y + a) - qf C (lat l) (lat m) := by
      rw [← qf_sub_right]
      congr 1
      abel
    rw [qf_add_left, qf_add_left, qf_add_right C y, h1, hz]
    ring
  unfold termU shiftChi
  rw [e1, e2, ep_sub_int, ep_add, ep_add]
  ring

/-- The bound for the complexity of the shifted chart. -/
theorem shift_gev {g H : ℕ} (hg : 1 ≤ g) (hH : 2 ≤ H) {C : Matrix ι ι ℚ}
    (hCH : ∀ i j, Cramer.BH H (C i j)) {χ : (ι → ℝ) → ℂ} (hχ : Gev g H χ) {a : ι → ℝ}
    (ha : ∀ i, |a i| ≤ 1) :
    Gev g (transH (Fintype.card ι) 1 H : ℕ) (shiftChi C χ a) := by
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  set d := Fintype.card ι with hd
  set K : ℝ := 1 + (d : ℝ) ^ 2 * 1 * H with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ (d : ℝ) ^ 2 * 1 * H := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  have hn : ‖qfL C a‖ ≤ K := by
    have := qfL_norm hCH zero_le_one ha
    rw [hK]
    linarith
  have g1 : Gev g H fun w => χ (w + a) := by
    have h := hχ.comp_affine hg (by linarith) le_rfl (ContinuousLinearMap.id ℝ (ι → ℝ))
      ContinuousLinearMap.norm_id_le a
    rw [mul_one] at h
    exact h
  have g2 := ep_linear hg (qfL C a) hK1 hn (qf C a a)
  have g3 := g1.mul hg hHr (by linarith) g2
  have e : shiftChi C χ a = fun w => χ (w + a) * ep (qfL C a w + qf C a a) := by
    funext w
    show χ (w + a) * ep (qf C a (w + a)) = _
    rw [qfL_apply, qf_add_right]
  rw [e]
  refine g3.mono (mul_nonneg (by linarith) (by linarith)) ?_
  unfold transH
  rw [hK]
  push_cast
  linarith

/-- **Sampled charts have bounded representatives.** -/
theorem reduce_sample {g H : ℕ} (hg : 1 ≤ g) (hH : 2 ≤ H)
    (hdim : (Fintype.card ι : ℝ) ≤ Real.log H) {C : Matrix ι ι ℚ}
    (hC : ∀ i j, ∃ z : ℤ, C i j = z) (hCH : ∀ i j, Cramer.BH H (C i j)) {χ : (ι → ℝ) → ℂ}
    (hχ : Gev g H χ) (hs : Supp χ H) (z₀ θ : ι → ℝ) (q₀ q₁ q₂ : ℝ) :
    ∃ b : Atom ι, Cx g (transH (Fintype.card ι) 1 H) b ∧ (0 ≤ b.lam ∧ b.lam ≤ 1) ∧
      (0 ≤ b.β ∧ b.β ≤ 1) ∧ (∀ i, 0 ≤ b.θ i ∧ b.θ i ≤ 1) ∧
      ∀ n : ℤ, ep (q₀ + q₁ * n + q₂ * (n : ℝ) ^ 2) *
        ∑' m, termU χ C (fun i => z₀ i + n * θ i) m = b.eval n := by
  set a : ι → ℝ := fun i => Int.fract (z₀ i) with ha
  set θ' : ι → ℝ := fun i => Int.fract (θ i) with hθ'
  set u : ι → ℤ := fun i => ⌊z₀ i⌋ with hu
  set v : ι → ℤ := fun i => ⌊θ i⌋ with hv
  set c₀ := q₀ + qf C (lat u) a with hc₀
  set c₁ := q₁ + qf C θ' a + qf C (lat u) θ' + qf C (lat v) a with hc₁
  set c₂ := q₂ + qf C (lat v) θ' with hc₂
  have hHT : H + 1 ≤ transH (Fintype.card ι) 1 H := by
    unfold transH
    have : H * 1 ≤ 28 * H * (1 + Fintype.card ι ^ 2 * 1 * H) :=
      Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    omega
  have hHT' : H ≤ transH (Fintype.card ι) 1 H := by omega
  have ha1 : ∀ i, |a i| ≤ 1 := fun i => by
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  refine ⟨⟨Int.fract c₂, Int.fract c₁, θ', C, shiftChi C χ a, ep c₀⟩, ⟨hH.trans hHT', ?_,
    fun i j => (hCH i j).mono hHT', ?_, shift_gev hg hH hCH hχ ha1, ep_norm _⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, fun n => ?_⟩
  · refine hdim.trans (Real.log_le_log ?_ ?_)
    · exact_mod_cast (by omega : 0 < H)
    · exact_mod_cast hHT'
  · intro w hw i
    have h1 : χ (w + a) ≠ 0 := fun h0 => hw (by
      show χ (w + a) * _ = 0
      rw [h0, zero_mul])
    have h2 : |w i + a i| ≤ H := hs _ h1 i
    have h3 : |w i| ≤ |w i + a i| + |a i| := by
      calc |w i| = |(w i + a i) - a i| := by rw [add_sub_cancel_right]
        _ ≤ _ := abs_sub _ _
    have h4 : ((H + 1 : ℕ) : ℝ) ≤ (transH (Fintype.card ι) 1 H : ℕ) := by exact_mod_cast hHT
    push_cast at h4
    have h5 := ha1 i
    show |w i| ≤ _
    linarith
  · -- the lattice shift
    set y : ι → ℝ := fun i => θ' i * (n : ℝ) with hy
    set l : ι → ℤ := fun i => u i + v i * n with hl
    have hz : (fun i => z₀ i + n * θ i) = y + a + lat l := by
      funext i
      show z₀ i + n * θ i = Int.fract (θ i) * n + Int.fract (z₀ i) + ((⌊z₀ i⌋ + ⌊θ i⌋ * n : ℤ) : ℝ)
      rw [← Int.self_sub_floor (θ i), ← Int.self_sub_floor (z₀ i)]
      push_cast
      ring
    have hlat : lat l = lat u + fun i => lat v i * (n : ℝ) := by
      funext i
      show ((u i + v i * n : ℤ) : ℝ) = (u i : ℝ) + (v i : ℝ) * n
      push_cast
      rfl
    have hphase : qf C y a + qf C (lat l) (y + a) =
        n * qf C θ' a + (n * qf C (lat u) θ' + qf C (lat u) a +
          (n * (n * qf C (lat v) θ') + n * qf C (lat v) a)) := by
      rw [hlat, qf_add_left, qf_add_right, qf_add_right, hy, qf_smul_left, qf_smul_right,
        qf_smul_left, qf_smul_left, qf_smul_right]
    have hsum : ∑' m, termU χ C (y + a + lat l) m =
        ep (qf C y a + qf C (lat l) (y + a)) * ∑' m, termU (shiftChi C χ a) C y m := by
      rw [← tsum_mul_left, ← (Equiv.addRight l).tsum_eq fun m => termU χ C (y + a + lat l) m]
      exact tsum_congr fun m => shift_term hC χ y a l m
    rw [hz, hsum, ← mul_assoc, ← ep_add]
    show _ = ep c₀ * ep (Int.fract c₂ * (n : ℝ) ^ 2 + Int.fract c₁ * n) *
      ∑' m, termU (shiftChi C χ a) C y m
    rw [ep_fract, ← ep_add, hphase]
    congr 2
    rw [hc₀, hc₁, hc₂]
    ring

end

end TrilinearHilbert.Manuscript.Chart

/-!
# Lemma 4.9 (pp. 24–25): the nilsequence of Theorem 4.7 as a sum of sampled chart atoms

Let `F` be a function on the two-step nilmanifold of `Section04/Theorem4_7.lean`, bounded by `M`, with
Lipschitz constant `M` on `|z| ≤ 2`, and let `(z(n), s(n))` be a polynomial orbit.

* `grid_approx` — for `|w| ≤ 1`, `F(w,u)` is within `M/N` of
  `∑_{h,y} ρ(Nw − h) per_N(u − y/N) F(h/N, y/N)`: a partition of unity of mesh `1/N`, periodic in
  the central variable.  This replaces the Fejér kernels of p. 24;
* `per_series` — the Fourier expansion of the periodic bump `per_N`, truncated;
* `nil_expand` — hence `F(z,s)` is a finite combination of the sums
  `∑_m ρ(z−m) ρ(N(z−m) − h) e(ν·(s − B(z,m)))`, with a uniform error;
* **`nil_atoms`** — along the orbit each of these is a chart atom `b` with parameters in `[0,1]`,
  `|b(n)| ≤ 1`, and complexity bounded independently of the orbit.
-/

namespace TrilinearHilbert.Manuscript.Chart

open Finset
open scoped Real

noncomputable section

/-! ### The partition of unity is nonnegative -/

theorem st_ofReal (x : ℝ) : ((‖st x‖ : ℝ) : ℂ) = st x := by
  unfold st
  rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ Native.cutoffStep x from
    Real.smoothTransition.nonneg _)]

theorem rho0_norm (x : ℝ) : ((‖rho0 x‖ : ℝ) : ℂ) = rho0 x := by
  unfold rho0
  rw [norm_mul, Complex.ofReal_mul, st_ofReal, st_ofReal]

theorem rho0_le (x : ℝ) : ‖rho0 x‖ ≤ 1 := by
  unfold rho0
  rw [norm_mul]
  exact mul_le_one₀ (st_le _) (norm_nonneg _) (st_le _)

theorem rho0_tsum (r : ℝ) : ∑' l : ℤ, rho0 (r - l) = 1 := by
  have hs : ∀ n : ℤ, rho0 (r - n) ≠ 0 → n ∈ Icc ⌈r - 1⌉ ⌊r + 1⌋ := fun n hn => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (rho0_support hn)
    exact mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  rw [tsum_eq_sum (s := Icc ⌈r - 1⌉ ⌊r + 1⌋) fun n hn => by
    by_contra h
    exact hn (hs n h)]
  exact rho0_sum r _ hs

section Rho

variable {ι : Type*} [Fintype ι]

theorem rho_norm (u : ι → ℝ) : ((‖rho u‖ : ℝ) : ℂ) = rho u := by
  unfold rho
  rw [norm_prod, Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => rho0_norm _

theorem rho_le (u : ι → ℝ) : ‖rho u‖ ≤ 1 := by
  unfold rho
  rw [norm_prod]
  exact prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => rho0_le _

end Rho

/-! ### Averages -/

theorem sum_norm_one {I : Type*} (s : Finset I) {f : I → ℂ}
    (hf : ∀ i ∈ s, ((‖f i‖ : ℝ) : ℂ) = f i) (h : ∑ i ∈ s, f i = 1) : ∑ i ∈ s, ‖f i‖ = 1 := by
  have h1 : ((∑ i ∈ s, ‖f i‖ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, sum_congr rfl hf, h]
  exact_mod_cast h1

/-- An average of values close to `x` is close to `x`. -/
theorem avg_approx {I : Type*} (s : Finset I) {f : I → ℂ}
    (hf : ∀ i ∈ s, ((‖f i‖ : ℝ) : ℂ) = f i) (h : ∑ i ∈ s, f i = 1) {x : ℂ} {y : I → ℂ} {e : ℝ}
    (hy : ∀ i ∈ s, f i ≠ 0 → ‖x - y i‖ ≤ e) : ‖x - ∑ i ∈ s, f i * y i‖ ≤ e := by
  have e1 : x - ∑ i ∈ s, f i * y i = ∑ i ∈ s, f i * (x - y i) := by
    have h2 : ∑ i ∈ s, f i * (x - y i) = ∑ i ∈ s, (f i * x - f i * y i) :=
      sum_congr rfl fun i _ => mul_sub _ _ _
    rw [h2, sum_sub_distrib, ← sum_mul, h, one_mul]
  rw [e1]
  calc ‖∑ i ∈ s, f i * (x - y i)‖ ≤ ∑ i ∈ s, ‖f i * (x - y i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖f i‖ * e := sum_le_sum fun i hi => by
        rw [norm_mul]
        by_cases h0 : f i = 0
        · rw [h0, norm_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hy i hi h0) (norm_nonneg _)
    _ = e := by rw [← sum_mul, sum_norm_one s hf h, one_mul]

/-! ### The periodic partition of unity -/

theorem round_near {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) : round x = k := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 : round (x - (k : ℝ)) = 0 := round_eq_zero_iff.2 ⟨by linarith, by linarith⟩
  rw [round_sub_intCast] at h3
  omega

/-- The bumps of mesh `1/N` in one periodic variable sum to one. -/
theorem cent1 {N : ℕ} (hN : 5 ≤ N) (u : ℝ) :
    ∑ y ∈ Ico (0 : ℤ) N,
      rho0 ((N : ℝ) * ((u - (y : ℝ) / N) - (round (u - (y : ℝ) / N) : ℝ))) = 1 := by
  have hNr : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNz : (0 : ℤ) < N := by omega
  set σ : ℤ → ℤ := fun y => y + (N : ℤ) * round (u - (y : ℝ) / N) with hσ
  have hinj : Set.InjOn σ (Ico (0 : ℤ) N : Finset ℤ) := by
    intro a ha b hb hab
    obtain ⟨a1, a2⟩ := mem_Ico.1 (mem_coe.1 ha)
    obtain ⟨b1, b2⟩ := mem_Ico.1 (mem_coe.1 hb)
    have h1 : a + (N : ℤ) * round (u - (a : ℝ) / N) = b + (N : ℤ) * round (u - (b : ℝ) / N) := hab
    have h3 : (a + (N : ℤ) * round (u - (a : ℝ) / N)) % (N : ℤ) =
        (b + (N : ℤ) * round (u - (b : ℝ) / N)) % (N : ℤ) := by rw [h1]
    rwa [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.emod_eq_of_lt a1 a2,
      Int.emod_eq_of_lt b1 b2] at h3
  have h := rho0_sum ((N : ℝ) * u) ((Ico (0 : ℤ) N).image σ) fun n hn => by
    have h1 := rho0_support hn
    set m : ℤ := n % (N : ℤ) with hm
    set q : ℤ := n / (N : ℤ) with hq
    have hnN : m + (N : ℤ) * q = n := Int.emod_add_mul_ediv n N
    have hnR : (n : ℝ) = (m : ℝ) + (N : ℝ) * q := by exact_mod_cast hnN.symm
    have hr : round (u - (m : ℝ) / N) = q := by
      refine round_near ?_
      have e : u - (m : ℝ) / N - (q : ℝ) = ((N : ℝ) * u - n) / N := by
        rw [hnR, eq_div_iff hN0.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hN0.ne']
        ring
      rw [e, abs_div, abs_of_pos hN0, div_lt_iff₀ hN0]
      linarith
    refine mem_image.2 ⟨m, mem_Ico.2 ⟨Int.emod_nonneg _ hNz.ne', Int.emod_lt_of_pos _ hNz⟩, ?_⟩
    show m + (N : ℤ) * round (u - (m : ℝ) / N) = n
    rw [hr]
    exact hnN
  rw [sum_image hinj] at h
  refine Eq.trans (sum_congr rfl fun y _ => ?_) h
  have hy : (N : ℝ) * ((y : ℝ) / N) = y := by
    rw [mul_comm, div_mul_cancel₀ _ hN0.ne']
  have e : (N : ℝ) * ((u - (y : ℝ) / N) - (round (u - (y : ℝ) / N) : ℝ)) =
      (N : ℝ) * u - ((σ y : ℤ) : ℝ) := by
    show _ = (N : ℝ) * u - ((y + (N : ℤ) * round (u - (y : ℝ) / N) : ℤ) : ℝ)
    push_cast
    rw [mul_sub, mul_sub, hy]
    ring
  rw [e]

/-- The periodic bump of mesh `1/N`. -/
def per {r : ℕ} (N : ℕ) (x : Fin r → ℝ) : ℂ :=
  rho fun j => (N : ℝ) * (x j - (round (x j) : ℝ))

/-- Central grid labels. -/
def ybox (r N : ℕ) : Finset (Fin r → ℤ) := Fintype.piFinset fun _ => Ico (0 : ℤ) N

/-- Horizontal grid labels. -/
def gbox (p N : ℕ) : Finset (Fin p → ℤ) :=
  Fintype.piFinset fun _ => Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1)

theorem ybox_card (r N : ℕ) : (ybox r N).card = N ^ r := by
  unfold ybox
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Ico]
  congr 1

theorem gbox_card (p N : ℕ) : (gbox p N).card = (2 * N + 3) ^ p := by
  unfold gbox
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

theorem cent_sum {r N : ℕ} (hN : 5 ≤ N) (u : Fin r → ℝ) :
    ∑ y ∈ ybox r N, per N (fun j => u j - (y j : ℝ) / N) = 1 := by
  have h := prod_univ_sum (fun _ : Fin r => Ico (0 : ℤ) N) fun j (y : ℤ) =>
    rho0 ((N : ℝ) * ((u j - (y : ℝ) / N) - (round (u j - (y : ℝ) / N) : ℝ)))
  have h1 : ∏ j : Fin r, ∑ y ∈ Ico (0 : ℤ) N,
      rho0 ((N : ℝ) * ((u j - (y : ℝ) / N) - (round (u j - (y : ℝ) / N) : ℝ))) = 1 :=
    prod_eq_one fun j _ => cent1 hN (u j)
  rw [h1] at h
  exact h.symm

theorem gbox_sum {p N : ℕ} {w : Fin p → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    ∑ h ∈ gbox p N, rho (fun i => (N : ℝ) * w i - (h i : ℝ)) = 1 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h := prod_univ_sum (fun _ : Fin p => Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1)) fun i (n : ℤ) =>
    rho0 ((N : ℝ) * w i - (n : ℝ))
  have h1 : ∏ i : Fin p, ∑ n ∈ Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1),
      rho0 ((N : ℝ) * w i - (n : ℝ)) = 1 := by
    refine prod_eq_one fun i _ => rho0_sum _ _ fun n hn => ?_
    obtain ⟨h1, h2⟩ := abs_lt.1 (rho0_support hn)
    have h3 : |(N : ℝ) * w i| ≤ N := by
      rw [abs_mul, abs_of_nonneg hN0]
      exact mul_le_of_le_one_right hN0 (hw i)
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    have k1 : (-((N : ℝ) + 1)) ≤ (n : ℝ) := by linarith
    have k2 : (n : ℝ) ≤ (N : ℝ) + 1 := by linarith
    exact mem_Icc.2 ⟨by exact_mod_cast k1, by exact_mod_cast k2⟩
  rw [h1] at h
  exact h.symm

theorem small_of {N x : ℝ} (hN : 0 < N) (h : |N * x| < 1) : |x| ≤ 1 / N := by
  rw [abs_mul, abs_of_pos hN] at h
  rw [le_div_iff₀ hN]
  linarith

/-! ### The grid approximation -/

variable {p r : ℕ}

/-- The grid point `h/N`. -/
def gp {d : ℕ} (N : ℕ) (h : Fin d → ℤ) : Fin d → ℝ := fun i => (h i : ℝ) / N

/-- The bounds for `F` supplied by Theorem 4.7. -/
structure NilF (G : TwoStep p r) (F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ) (M : ℝ) : Prop where
  one_le : 1 ≤ M
  inv : G.Invariant F
  bound : ∀ a, ‖F a‖ ≤ M
  lip : ∀ a b, (∀ i, |a.1 i| ≤ 2) → (∀ i, |b.1 i| ≤ 2) → ‖F a - F b‖ ≤ M * dist a b

theorem grid_approx {G : TwoStep p r} {F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ} {M : ℝ}
    (hF : NilF G F M) {N : ℕ} (hN : 5 ≤ N) {w : Fin p → ℝ} (hw : ∀ i, |w i| ≤ 1)
    (u : Fin r → ℝ) :
    ‖F (w, u) - ∑ q ∈ gbox p N ×ˢ ybox r N,
      (rho (fun i => (N : ℝ) * w i - (q.1 i : ℝ)) * per N (fun j => u j - (q.2 j : ℝ) / N)) *
        F (gp N q.1, gp N q.2)‖ ≤ M / N := by
  have hNr : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hM0 : 0 ≤ M := zero_le_one.trans hF.one_le
  have h1N : (0 : ℝ) ≤ 1 / N := by positivity
  refine avg_approx _ (fun q _ => ?_) ?_ fun q hq h0 => ?_
  · unfold per
    rw [norm_mul, Complex.ofReal_mul, rho_norm, rho_norm]
  · rw [sum_product]
    have h1 : ∀ h ∈ gbox p N, ∑ y ∈ ybox r N, rho (fun i => (N : ℝ) * w i - (h i : ℝ)) *
        per N (fun j => u j - (y j : ℝ) / N) = rho (fun i => (N : ℝ) * w i - (h i : ℝ)) :=
      fun h _ => by rw [← mul_sum, cent_sum hN, mul_one]
    exact (sum_congr rfl h1).trans (gbox_sum hw)
  · obtain ⟨hq1, _⟩ := mem_product.1 hq
    have r1 := left_ne_zero_of_mul h0
    have r2 : rho (fun j => (N : ℝ) * ((u j - (q.2 j : ℝ) / N) -
      (round (u j - (q.2 j : ℝ) / N) : ℝ))) ≠ 0 := right_ne_zero_of_mul h0
    set k : Fin r → ℤ := fun j => round (u j - (q.2 j : ℝ) / N) with hk
    rw [← TwoStep.Invariant.central (G := G) hF.inv (gp N q.1) (gp N q.2) k]
    have a1 : ∀ i, |w i - gp N q.1 i| ≤ 1 / N := fun i => by
      refine small_of hN0 ?_
      have e : (N : ℝ) * (w i - gp N q.1 i) = (N : ℝ) * w i - (q.1 i : ℝ) := by
        show (N : ℝ) * (w i - (q.1 i : ℝ) / N) = _
        rw [mul_sub, mul_comm (N : ℝ) ((q.1 i : ℝ) / N), div_mul_cancel₀ _ hN0.ne']
      rw [e]
      exact rho_support r1 i
    have a2 : ∀ j, |u j - (gp N q.2 j + (k j : ℝ))| ≤ 1 / N := fun j => by
      have h3 := small_of hN0 (rho_support r2 j)
      have e : u j - (gp N q.2 j + (k j : ℝ)) =
          (u j - (q.2 j : ℝ) / N) - (round (u j - (q.2 j : ℝ) / N) : ℝ) := by
        show u j - ((q.2 j : ℝ) / N + (round (u j - (q.2 j : ℝ) / N) : ℝ)) = _
        ring
      rw [e]
      exact h3
    have hd : dist (w, u) (gp N q.1, gp N q.2 + fun j => (k j : ℝ)) ≤ 1 / N := by
      rw [Prod.dist_eq]
      refine max_le ((dist_pi_le_iff h1N).2 fun i => ?_) ((dist_pi_le_iff h1N).2 fun j => ?_)
      · rw [Real.dist_eq]
        exact a1 i
      · rw [Real.dist_eq]
        exact a2 j
    have b1 : ∀ i, |w i| ≤ 2 := fun i => (hw i).trans one_le_two
    have b2 : ∀ i, |gp N q.1 i| ≤ 2 := fun i => by
      have h3 : |gp N q.1 i| ≤ |w i| + |w i - gp N q.1 i| := by
        calc |gp N q.1 i| = |w i - (w i - gp N q.1 i)| := by rw [sub_sub_cancel]
          _ ≤ _ := abs_sub _ _
      have h4 : 1 / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN0]
        linarith
      linarith [hw i, a1 i]
    calc _ ≤ M * dist (w, u) (gp N q.1, gp N q.2 + fun j => (k j : ℝ)) :=
          hF.lip (w, u) (gp N q.1, gp N q.2 + fun j => (k j : ℝ)) b1 b2
      _ ≤ M * (1 / N) := mul_le_mul_of_nonneg_left hd hM0
      _ = M / N := by ring

/-! ### Fourier expansion of the periodic bump -/

/-- The mass constant. -/
def perK (g N r : ℕ) : ℝ := shellK g (cutC r * N) r 2

theorem perK_nonneg (g N r : ℕ) : 0 ≤ perK g N r :=
  shellK_nonneg (mul_nonneg (zero_le_one.trans (one_le_cutC r)) (Nat.cast_nonneg N)) _ _

/-- The dimension of the Fourier index. -/
abbrev fd (r : ℕ) : ℕ := Fintype.card (Fin r) + 1

/-- `∑_j ν_j x_j`. -/
def nuP (ν : Fin (fd r) → ℤ) (x : Fin r → ℝ) : ℝ := ∑ j, (ν (emb j) : ℝ) * x j

theorem per_series {g : ℕ} (hg : 5 ≤ g) {N : ℕ} (hN : 5 ≤ N) (r n₀ : ℕ) :
    ∃ c : (Fin (fd r) → ℤ) → ℂ, ∑ ν ∈ zbox (fd r) n₀, ‖c ν‖ ≤ 2 * perK g N r ∧
      ∀ x : Fin r → ℝ, ‖per N x - ∑ ν ∈ zbox (fd r) n₀, c ν * ep (nuP ν x)‖ ≤
        2 * perK g N r / 2 ^ n₀ := by
  have hA : 0 ≤ cutC (Fintype.card (Fin r)) := zero_le_one.trans (one_le_cutC _)
  obtain ⟨c, c1, c2⟩ := box_expansion (by omega : 1 ≤ g) hA (rho_gev (ι := Fin r) hg)
    (R := 1) (L := N) (fun z hz j => by
      rw [Nat.cast_one]
      exact (rho_support hz j).le) (by omega)
  have e : shellK g (cutC (Fintype.card (Fin r)) * N) (Fintype.card (Fin r)) 2 = perK g N r := by
    unfold perK
    rw [Fintype.card_fin]
  have c1' : ∀ n, ∑ v : PhaseShell (fd r) n, ‖c v.1‖ ≤ perK g N r / ((2 : ℝ) ^ n) ^ 2 := by
    intro n
    have h := c1 2 n
    rw [e] at h
    exact h
  have hc2 : ∀ x : Fin r → ℝ, HasSum (fun ν => c ν * ep (nuP ν x)) (per N x) := fun x => by
    refine (c2 x).congr_fun fun ν => ?_
    unfold nuP
    rw [ep_sum]
  exact ⟨c, (trunc_series (perK_nonneg g N r) c1' n₀ (fun ν => ep_norm _) (hc2 0)).1,
    fun x => (trunc_series (perK_nonneg g N r) c1' n₀ (fun ν => ep_norm _) (hc2 x)).2⟩

/-! ### The expansion of `F` -/

/-- The amplitude `ρ(w) ρ(N w − h)`. -/
def chiH (N : ℕ) (h : Fin p → ℤ) (w : Fin p → ℝ) : ℂ :=
  rho w * rho fun i => (N : ℝ) * w i - (h i : ℝ)

/-- The lattice sums into which `F` is expanded. -/
def nilA (G : TwoStep p r) (N : ℕ) (h : Fin p → ℤ) (ν : Fin (fd r) → ℤ) (z : Fin p → ℝ)
    (s : Fin r → ℝ) : ℂ :=
  ∑ m ∈ box z 1, chiH N h (z - lat m) * ep (nuP ν (s - G.B z (lat m)))

theorem nilA_le (G : TwoStep p r) (N : ℕ) (h : Fin p → ℤ) (ν : Fin (fd r) → ℤ) (z : Fin p → ℝ)
    (s : Fin r → ℝ) : ‖nilA G N h ν z s‖ ≤ 1 := by
  unfold nilA
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun m _ => ?_) (le_of_eq (sum_norm_one (box z 1)
    (f := fun m => rho (z - lat m)) (fun m _ => rho_norm _) (rho_sum z le_rfl)))
  unfold chiH
  rw [norm_mul, ep_norm, mul_one, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (rho_le _)

/-- The index set of the expansion. -/
def nilI (p r N n₀ : ℕ) : Finset (((Fin p → ℤ) × (Fin r → ℤ)) × (Fin (fd r) → ℤ)) :=
  (gbox p N ×ˢ ybox r N) ×ˢ zbox (fd r) n₀

/-- The coefficients. -/
def nilC (F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ) (N : ℕ) (c : (Fin (fd r) → ℤ) → ℂ)
    (i : ((Fin p → ℤ) × (Fin r → ℤ)) × (Fin (fd r) → ℤ)) : ℂ :=
  F (gp N i.1.1, gp N i.1.2) * c i.2 * ep (-nuP i.2 (gp N i.1.2))

theorem pair_sub (ν : Fin (fd r) → ℤ) (x y : Fin r → ℝ) : nuP ν (x - y) = nuP ν x - nuP ν y := by
  unfold nuP
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => mul_sub _ _ _

theorem nilC_mass {G : TwoStep p r} {F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ} {M : ℝ}
    (hF : NilF G F M) (N n₀ : ℕ) {c : (Fin (fd r) → ℤ) → ℂ} {K : ℝ}
    (hc : ∑ ν ∈ zbox (fd r) n₀, ‖c ν‖ ≤ K) :
    ∑ i ∈ nilI p r N n₀, ‖nilC F N c i‖ ≤ ((2 * N + 3) ^ p * N ^ r : ℕ) * (M * K) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hF.one_le
  unfold nilI
  rw [sum_product]
  have h1 : ∀ q ∈ gbox p N ×ˢ ybox r N, ∑ ν ∈ zbox (fd r) n₀, ‖nilC F N c (q, ν)‖ ≤ M * K := by
    intro q _
    have h2 : ∀ ν ∈ zbox (fd r) n₀, ‖nilC F N c (q, ν)‖ ≤ M * ‖c ν‖ := by
      intro ν _
      unfold nilC
      rw [norm_mul, norm_mul, ep_norm, mul_one]
      exact mul_le_mul_of_nonneg_right (hF.bound _) (norm_nonneg _)
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hc hM0
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_const, card_product, gbox_card, ybox_card, nsmul_eq_mul]

/-- **The expansion of a function on the nilmanifold.** -/
theorem nil_expand {G : TwoStep p r} {F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ} {M : ℝ}
    (hF : NilF G F M) {N : ℕ} (hN : 5 ≤ N) (n₀ : ℕ) {c : (Fin (fd r) → ℤ) → ℂ} {e₀ : ℝ}
    (he₀ : 0 ≤ e₀) (hc : ∀ x : Fin r → ℝ,
      ‖per N x - ∑ ν ∈ zbox (fd r) n₀, c ν * ep (nuP ν x)‖ ≤ e₀)
    (z : Fin p → ℝ) (s : Fin r → ℝ) :
    ‖F (z, s) - ∑ i ∈ nilI p r N n₀, nilC F N c i * nilA G N i.1.1 i.2 z s‖ ≤
      M / N + (N ^ r : ℕ) * (M * e₀) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hF.one_le
  -- the expansion at a point of the unit box
  set Y : (Fin p → ℝ) → (Fin r → ℝ) → ℂ := fun w u => ∑ i ∈ nilI p r N n₀, nilC F N c i *
    (rho (fun k => (N : ℝ) * w k - (i.1.1 k : ℝ)) * ep (nuP i.2 u)) with hY
  have hpt : ∀ w u, (∀ i, |w i| ≤ 1) → ‖F (w, u) - Y w u‖ ≤ M / N + (N ^ r : ℕ) * (M * e₀) := by
    intro w u hw
    set P : ℂ := ∑ q ∈ gbox p N ×ˢ ybox r N,
      (rho (fun i => (N : ℝ) * w i - (q.1 i : ℝ)) * per N (fun j => u j - (q.2 j : ℝ) / N)) *
        F (gp N q.1, gp N q.2) with hP
    have h1 : ‖F (w, u) - P‖ ≤ M / N := grid_approx hF hN hw u
    have hYe : Y w u = ∑ q ∈ gbox p N ×ˢ ybox r N,
        (rho (fun i => (N : ℝ) * w i - (q.1 i : ℝ)) *
          ∑ ν ∈ zbox (fd r) n₀, c ν * ep (nuP ν fun j => u j - (q.2 j : ℝ) / N)) *
            F (gp N q.1, gp N q.2) := by
      have hYd : Y w u = ∑ i ∈ (gbox p N ×ˢ ybox r N) ×ˢ zbox (fd r) n₀, nilC F N c i *
          (rho (fun k => (N : ℝ) * w k - (i.1.1 k : ℝ)) * ep (nuP i.2 u)) := rfl
      rw [hYd, sum_product]
      refine sum_congr rfl fun q _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun ν _ => ?_
      have e1 : nuP ν (fun j => u j - (q.2 j : ℝ) / N) = -nuP ν (gp N q.2) + nuP ν u := by
        have h2 := pair_sub ν u (gp N q.2)
        have h3 : nuP ν (fun j => u j - (q.2 j : ℝ) / N) = nuP ν (u - gp N q.2) := rfl
        rw [h3, h2]
        ring
      rw [e1, ep_add]
      show F (gp N q.1, gp N q.2) * c ν * ep (-nuP ν (gp N q.2)) *
        (rho (fun i => (N : ℝ) * w i - (q.1 i : ℝ)) * ep (nuP ν u)) = _
      ring
    have h2 : ‖P - Y w u‖ ≤ (N ^ r : ℕ) * (M * e₀) := by
      rw [hYe, hP, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have h3 : ∀ q ∈ gbox p N ×ˢ ybox r N,
          ‖(rho (fun i => (N : ℝ) * w i - (q.1 i : ℝ)) *
              per N (fun j => u j - (q.2 j : ℝ) / N)) * F (gp N q.1, gp N q.2) -
            (rho (fun i => (N : ℝ) * w i - (q.1 i : ℝ)) *
              ∑ ν ∈ zbox (fd r) n₀, c ν * ep (nuP ν fun j => u j - (q.2 j : ℝ) / N)) *
                F (gp N q.1, gp N q.2)‖ ≤
            ‖rho (fun i => (N : ℝ) * w i - (q.1 i : ℝ))‖ * (M * e₀) := by
        intro q _
        rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [mul_comm M]
        exact mul_le_mul (hc _) (hF.bound _) (norm_nonneg _) he₀
      refine (sum_le_sum h3).trans (le_of_eq ?_)
      rw [sum_product]
      have h4 : ∀ h ∈ gbox p N, ∑ _y ∈ ybox r N,
          ‖rho (fun i => (N : ℝ) * w i - (h i : ℝ))‖ * (M * e₀) =
            ‖rho (fun i => (N : ℝ) * w i - (h i : ℝ))‖ * ((N ^ r : ℕ) * (M * e₀)) := by
        intro h _
        rw [sum_const, ybox_card, nsmul_eq_mul]
        ring
      refine (sum_congr rfl h4).trans ?_
      rw [← sum_mul, sum_norm_one (gbox p N)
        (f := fun h => rho fun i => (N : ℝ) * w i - (h i : ℝ)) (fun h _ => rho_norm _)
        (gbox_sum hw), one_mul]
    calc ‖F (w, u) - Y w u‖ = ‖(F (w, u) - P) + (P - Y w u)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  -- average over the lattice translates
  have havg := avg_approx (box z 1) (f := fun m => rho (z - lat m)) (fun m _ => rho_norm _)
    (rho_sum z le_rfl) (x := F (z, s)) (y := fun m => Y (z - lat m) (s - G.B z (lat m)))
    (e := M / N + (N ^ r : ℕ) * (M * e₀)) fun m _ hm => by
      have h1 : F (z - lat m, s - G.B z (lat m)) = F (z, s) := TwoStep.Invariant.horizontal (G := G) hF.inv z s m
      rw [← h1]
      exact hpt _ _ fun i => (rho_support hm i).le
  have e1 : ∑ m ∈ box z 1, rho (z - lat m) * Y (z - lat m) (s - G.B z (lat m)) =
      ∑ i ∈ nilI p r N n₀, nilC F N c i * nilA G N i.1.1 i.2 z s := by
    have h1 : ∀ m ∈ box z 1, rho (z - lat m) * Y (z - lat m) (s - G.B z (lat m)) =
        ∑ i ∈ nilI p r N n₀, nilC F N c i *
          (chiH N i.1.1 (z - lat m) * ep (nuP i.2 (s - G.B z (lat m)))) := by
      intro m _
      show rho (z - lat m) * ∑ i ∈ nilI p r N n₀, nilC F N c i *
        (rho (fun k => (N : ℝ) * (z - lat m) k - (i.1.1 k : ℝ)) *
          ep (nuP i.2 (s - G.B z (lat m)))) = _
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold chiH
      ring
    refine (sum_congr rfl h1).trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    unfold nilA
    rw [mul_sum]
  rw [← e1]
  exact havg

/-! ### The lattice sums along the orbit are sampled atoms -/

/-- The integer matrix with `zᵀ C_ν w = ν·B(z, w)`. -/
def nilM (G : TwoStep p r) (ν : Fin (fd r) → ℤ) : Matrix (Fin p) (Fin p) ℚ :=
  fun i j => ((∑ k, ν (emb k) * G.coeff k i j : ℤ) : ℚ)

theorem qf_nilM (G : TwoStep p r) (ν : Fin (fd r) → ℤ) (z w : Fin p → ℝ) :
    qf (nilM G ν) z w = nuP ν (G.B z w) := by
  have h1 : nuP ν (G.B z w) =
      ∑ k, ∑ i, ∑ j, (ν (emb k) : ℝ) * ((G.coeff k i j : ℝ) * z i * w j) := by
    show ∑ k, (ν (emb k) : ℝ) * ∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * w j = _
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_sum _ _ _
  rw [h1, sum_comm]
  unfold qf
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  show z i * ((((∑ k, ν (emb k) * G.coeff k i j : ℤ) : ℚ) : ℝ) * w j) = _
  rw [Rat.cast_intCast, Int.cast_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Int.cast_mul]
  ring

theorem bh_int {H : ℕ} (hH : 1 ≤ H) {n : ℤ} (h : |n| ≤ H) : Cramer.BH H (n : ℚ) :=
  ⟨n, 1, one_pos, hH, h, by rw [Nat.cast_one, div_one]⟩

theorem nilM_height {G : TwoStep p r} {M : ℝ} (hM : ∀ k i j, |(G.coeff k i j : ℝ)| ≤ M) {n₀ H : ℕ}
    (hH1 : 1 ≤ H) (hH : (r : ℝ) * (2 ^ n₀ * M) ≤ H) {ν : Fin (fd r) → ℤ}
    (hν : ν ∈ zbox (fd r) n₀) (i j : Fin p) : Cramer.BH H (nilM G ν i j) := by
  refine bh_int hH1 ?_
  have h1 : |((∑ k, ν (emb k) * G.coeff k i j : ℤ) : ℝ)| ≤ H := by
    rw [Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ k ∈ (univ : Finset (Fin r)), |((ν (emb k) * G.coeff k i j : ℤ) : ℝ)| ≤ 2 ^ n₀ * M := by
      intro k _
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (zbox_mem hν _) (hM k i j) (abs_nonneg _) (by positivity)
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hH
  exact_mod_cast h1

theorem chiH_supp (N : ℕ) (h : Fin p → ℤ) : Supp (chiH N h) 1 := fun _ hx i =>
  (rho_support (left_ne_zero_of_mul hx) i).le

/-- The Gevrey constant of the amplitudes. -/
def chiA (p N : ℕ) : ℝ := 4 * cutC p * (cutC p * N)

theorem chiA_nonneg (p N : ℕ) : 0 ≤ chiA p N := by
  have hc : 0 ≤ cutC p := zero_le_one.trans (one_le_cutC p)
  unfold chiA
  exact mul_nonneg (mul_nonneg (by norm_num) hc) (mul_nonneg hc (Nat.cast_nonneg N))

theorem chiH_gev {g : ℕ} (hg : 5 ≤ g) {N : ℕ} (hN : 1 ≤ N) (h : Fin p → ℤ) :
    Gev g (chiA p N) (chiH N h) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hc := one_le_cutC p
  have h1 : Gev g (cutC p) (rho : (Fin p → ℝ) → ℂ) := by
    have h2 := rho_gev (ι := Fin p) hg
    rwa [Fintype.card_fin] at h2
  have hn : ‖(N : ℝ) • ContinuousLinearMap.id ℝ (Fin p → ℝ)‖ ≤ N := by
    rw [norm_smul, Real.norm_of_nonneg hN0]
    calc (N : ℝ) * ‖ContinuousLinearMap.id ℝ (Fin p → ℝ)‖ ≤ N * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hN0
      _ = N := mul_one _
  have h2 := h1.comp_affine (by omega) (by linarith) hN1 _ hn fun i => -(h i : ℝ)
  have h3 := h1.mul (by omega) hc (one_le_mul_of_one_le_of_one_le hc hN1) h2
  have e : chiH N h = fun w => rho w *
      rho (((N : ℝ) • ContinuousLinearMap.id ℝ (Fin p → ℝ)) w + fun i => -(h i : ℝ)) := by
    funext w
    unfold chiH
    congr 2
  rw [e]
  exact h3

/-- The lattice sum along the orbit, in the form of `reduce_sample`. -/
theorem nilA_orbit (G : TwoStep p r) (N : ℕ) (h : Fin p → ℤ) (ν : Fin (fd r) → ℤ)
    (z₀ θ : Fin p → ℝ) (s₀ s₁ s₂ : Fin r → ℝ) (n : ℤ) :
    nilA G N h ν (polyOrbit z₀ θ s₀ s₁ s₂ n).1 (polyOrbit z₀ θ s₀ s₁ s₂ n).2 =
      ep ((nuP ν s₀ - qf (nilM G ν) z₀ z₀) +
          (nuP ν s₁ - qf (nilM G ν) z₀ θ - qf (nilM G ν) θ z₀) * n +
            (nuP ν s₂ - qf (nilM G ν) θ θ) * (n : ℝ) ^ 2) *
        ∑' m, termU (chiH N h) (nilM G ν) (fun i => z₀ i + n * θ i) m := by
  set z : Fin p → ℝ := fun i => z₀ i + n * θ i with hz
  set s : Fin r → ℝ := fun k => s₀ k + n * s₁ k + (n : ℝ) ^ 2 * s₂ k with hs
  show nilA G N h ν z s = _
  rw [tsum_term (chiH_supp N h), mul_sum]
  unfold nilA
  refine sum_congr rfl fun m _ => ?_
  have h1 : nuP ν s = nuP ν s₀ + n * nuP ν s₁ + (n : ℝ) ^ 2 * nuP ν s₂ := by
    unfold nuP
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    show (ν (emb k) : ℝ) * (s₀ k + n * s₁ k + (n : ℝ) ^ 2 * s₂ k) = _
    ring
  have h2 : qf (nilM G ν) z z = qf (nilM G ν) z₀ z₀ + n * qf (nilM G ν) z₀ θ +
      (n * qf (nilM G ν) θ z₀ + n * (n * qf (nilM G ν) θ θ)) := by
    have hz' : z = z₀ + fun i => θ i * (n : ℝ) := by
      funext i
      show z₀ i + n * θ i = z₀ i + θ i * n
      ring
    rw [hz', qf_add_left, qf_add_right, qf_add_right, qf_smul_right, qf_smul_left, qf_smul_left,
      qf_smul_right]
  have h3 : nuP ν (s - G.B z (lat m)) = ((nuP ν s₀ - qf (nilM G ν) z₀ z₀) +
      (nuP ν s₁ - qf (nilM G ν) z₀ θ - qf (nilM G ν) θ z₀) * n +
        (nuP ν s₂ - qf (nilM G ν) θ θ) * (n : ℝ) ^ 2) + qf (nilM G ν) z (z - lat m) := by
    rw [pair_sub, ← qf_nilM, qf_sub_right, h1, h2]
    ring
  rw [h3, ep_add]
  unfold termU
  ring

/-- **The nilsequence as a finite combination of bounded sampled atoms.** -/
theorem nil_atoms {g : ℕ} (hg : 5 ≤ g) {G : TwoStep p r} {F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ}
    {M : ℝ} (hF : NilF G F M) (hG : ∀ k i j, |(G.coeff k i j : ℝ)| ≤ M) {N : ℕ} (hN : 5 ≤ N)
    (n₀ : ℕ) {H : ℕ} (hH : 2 ≤ H) (hd : (p : ℝ) ≤ Real.log H) (hH1 : chiA p N ≤ H)
    (hH2 : (r : ℝ) * (2 ^ n₀ * M) ≤ H) (z₀ θ : Fin p → ℝ) (s₀ s₁ s₂ : Fin r → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (b : J → Atom (Fin p)),
      ∑ j, ‖c j‖ ≤ ((2 * N + 3) ^ p * N ^ r : ℕ) * (M * (2 * perK g N r)) ∧
      (∀ j, Cx g (transH p 1 H) (b j) ∧ (0 ≤ (b j).lam ∧ (b j).lam ≤ 1) ∧
        (0 ≤ (b j).β ∧ (b j).β ≤ 1) ∧ (∀ i, 0 ≤ (b j).θ i ∧ (b j).θ i ≤ 1) ∧
          ∀ n : ℤ, ‖(b j).eval n‖ ≤ 1) ∧
      ∀ n : ℤ, ‖F (polyOrbit z₀ θ s₀ s₁ s₂ n) - ∑ j, c j * (b j).eval n‖ ≤
        M / N + (N ^ r : ℕ) * (M * (2 * perK g N r / 2 ^ n₀)) := by
  obtain ⟨c, c1, c2⟩ := per_series hg hN r n₀
  have he₀ : 0 ≤ 2 * perK g N r / 2 ^ n₀ := by
    have := perK_nonneg g N r
    positivity
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hb : ∀ i : nilI p r N n₀, ∃ b : Atom (Fin p), Cx g (transH p 1 H) b ∧
      (0 ≤ b.lam ∧ b.lam ≤ 1) ∧ (0 ≤ b.β ∧ b.β ≤ 1) ∧ (∀ k, 0 ≤ b.θ k ∧ b.θ k ≤ 1) ∧
        ∀ n : ℤ, nilA G N i.1.1.1 i.1.2 (polyOrbit z₀ θ s₀ s₁ s₂ n).1
          (polyOrbit z₀ θ s₀ s₁ s₂ n).2 = b.eval n := by
    intro i
    have hν : i.1.2 ∈ zbox (fd r) n₀ := (mem_product.1 i.2).2
    have hχ : Gev g H (chiH N i.1.1.1) := (chiH_gev hg (by omega) i.1.1.1).mono (chiA_nonneg p N) hH1
    have hd' : (Fintype.card (Fin p) : ℝ) ≤ Real.log H := by
      rw [Fintype.card_fin]
      exact hd
    obtain ⟨b, b1, b2, b3, b4, b5⟩ := reduce_sample (by omega : 1 ≤ g) hH hd'
      (C := nilM G i.1.2) (fun k l => ⟨_, rfl⟩) (nilM_height hG (by omega) hH2 hν) hχ
      (fun x hx k => (chiH_supp N i.1.1.1 x hx k).trans hHr) z₀ θ
      (nuP i.1.2 s₀ - qf (nilM G i.1.2) z₀ z₀)
      (nuP i.1.2 s₁ - qf (nilM G i.1.2) z₀ θ - qf (nilM G i.1.2) θ z₀)
      (nuP i.1.2 s₂ - qf (nilM G i.1.2) θ θ)
    rw [Fintype.card_fin] at b1
    exact ⟨b, b1, b2, b3, b4, fun n => (nilA_orbit G N i.1.1.1 i.1.2 z₀ θ s₀ s₁ s₂ n).trans (b5 n)⟩
  choose b b1 b2 b3 b4 b5 using hb
  refine ⟨nilI p r N n₀, inferInstance, fun i => nilC F N c i.1, b, ?_, fun i =>
    ⟨b1 i, b2 i, b3 i, b4 i, fun n => ?_⟩, fun n => ?_⟩
  · rw [sum_coe_sort (nilI p r N n₀) fun i => ‖nilC F N c i‖]
    exact nilC_mass hF N n₀ c1
  · rw [← b5 i n]
    exact nilA_le _ _ _ _ _ _
  · have h1 : ∑ i : nilI p r N n₀, nilC F N c i.1 * (b i).eval n =
        ∑ i ∈ nilI p r N n₀, nilC F N c i * nilA G N i.1.1 i.2 (polyOrbit z₀ θ s₀ s₁ s₂ n).1
          (polyOrbit z₀ θ s₀ s₁ s₂ n).2 := by
      rw [← sum_coe_sort (nilI p r N n₀) fun i => nilC F N c i *
        nilA G N i.1.1 i.2 (polyOrbit z₀ θ s₀ s₁ s₂ n).1 (polyOrbit z₀ θ s₀ s₁ s₂ n).2]
      exact sum_congr rfl fun i _ => by rw [b5 i n]
    show ‖F (polyOrbit z₀ θ s₀ s₁ s₂ n) - ∑ i : nilI p r N n₀, nilC F N c i.1 * (b i).eval n‖ ≤ _
    rw [h1]
    exact nil_expand hF hN n₀ he₀ c2 _ _

end

end TrilinearHilbert.Manuscript.Chart
