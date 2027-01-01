/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section04.Charts
import TrilinearHilbert.Section04.CubeForms
import TrilinearHilbert.Section04.Theorem4_7
import TrilinearHilbert.Section04.Tools

/-!
# Lemma 4.8: the cube form and the norm

## Contents

1. Lemma 4.12 (pp. 27–29): the chain of tolerances, and quasipolynomial budgets
2. Lemma 4.8 of the manuscript (p. 22): the mixed cube form and its `L²` bound
3. Lemma 4.8 of the manuscript (pp. 22–23): the cube Cauchy–Schwarz inequality
4. Lemma 4.8 of the manuscript (p. 23): `‖·‖_U` is a seminorm
5. Lemma 4.8, last clause (p. 22): `‖g‖_U ≤ C ‖g‖_{2,[0,1)}` for supported functions
6. Lemma 4.8 on all of `L²`: continuity, a.e. invariance, seminorm
7. Mesh input
8. Floor transfer
-/

/-!
# Lemma 4.12 (pp. 27–29): the chain of tolerances, and quasipolynomial budgets

* `Quasi.qp C x = exp(C (1+x)^C)` — the paper's class of bounds, with `x = log(1/δ)`; closed under
  products (`qp_mul`) and composition (`qp_comp`). `quasiBound C δ` of `Section04/Theorem4_7.lean` is
  `qp C (log (1/δ))`.
* `replace_first`, `replace_second` — the two bounded-input decompositions.
* `chain` — the whole deduction after clipping, for the bilinear form `B(h, u) = H_I(R, h, u, v_B)`:
  a form of size `≥ 3δ/4` forces a first moment of size `> δ₁/(2D₁) = δ/(16 A₁A₂D₀D₁)`, with
  the text's `δ₀ = δ/(4A₁A₂)`, `δ₁ = δ₀/(2D₀)`.
* `final_budget` — the inverse of the final size is quasipolynomial.

The inputs of `chain` are hypotheses, each naming the result that supplies it: Lemma 4.10 (the two
decompositions), Lemma 4.11 (the error forms), Lemma 4.5 (`sep`), Lemma 4.6 (`split`).
The extraction steps use `weighted_witness`, `weighted_pair_witness` and
`separated_detection`.
-/

namespace TrilinearHilbert.Manuscript

/-! ### Quasipolynomial budgets -/

namespace Quasi

noncomputable section

/-- `exp(C (1+x)^C)`. -/
def qp (C : ℕ) (x : ℝ) : ℝ := Real.exp (C * (1 + x) ^ C)

theorem quasiBound_eq (C : ℕ) (δ : ℝ) : quasiBound C δ = qp C (Real.log (1 / δ)) := rfl

theorem qp_pos (C : ℕ) (x : ℝ) : 0 < qp C x := Real.exp_pos _

theorem exponent_mono {A B m n : ℕ} (hAB : A ≤ B) (hmn : m ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (A : ℝ) * (1 + x) ^ m ≤ B * (1 + x) ^ n := by
  have h1 : (1 : ℝ) ≤ 1 + x := by linarith
  exact mul_le_mul (by exact_mod_cast hAB) (pow_le_pow_right₀ h1 hmn)
    (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)

theorem qp_mono {C C' : ℕ} (h : C ≤ C') {x : ℝ} (hx : 0 ≤ x) : qp C x ≤ qp C' x :=
  Real.exp_le_exp.2 (exponent_mono h h hx)

theorem one_le_qp (C : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ qp C x :=
  Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))

/-- **Closed under products.** -/
theorem qp_mul (C C' : ℕ) {x : ℝ} (hx : 0 ≤ x) : qp C x * qp C' x ≤ qp (C + C') x := by
  unfold qp
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := exponent_mono (A := C) (B := C) le_rfl (Nat.le_add_right C C') hx
  have h2 := exponent_mono (A := C') (B := C') le_rfl (Nat.le_add_left C' C) hx
  have e : ((C + C' : ℕ) : ℝ) * (1 + x) ^ (C + C') =
      C * (1 + x) ^ (C + C') + C' * (1 + x) ^ (C + C') := by
    rw [Nat.cast_add, add_mul]
  rw [e]
  exact add_le_add h1 h2

theorem mul_le_qp {a b x : ℝ} {C C' : ℕ} (hx : 0 ≤ x) (ha : a ≤ qp C x) (hb0 : 0 ≤ b)
    (hb : b ≤ qp C' x) : a * b ≤ qp (C + C') x :=
  (mul_le_mul ha hb hb0 (qp_pos C x).le).trans (qp_mul C C' hx)

/-- **Closed under composition**: if `1 + y ≤ a (1+x)^m` then `qp C y` is a `qp` in `x`. -/
theorem qp_comp (C a m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hyx : 1 + y ≤ a * (1 + x) ^ m) : qp C y ≤ qp (C * a ^ C + m * C) x := by
  refine Real.exp_le_exp.2 ?_
  have h1 : (1 + y) ^ C ≤ (a * (1 + x) ^ m) ^ C := pow_le_pow_left₀ (by linarith) hyx C
  calc (C : ℝ) * (1 + y) ^ C ≤ C * (a * (1 + x) ^ m) ^ C :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((C * a ^ C : ℕ) : ℝ) * (1 + x) ^ (m * C) := by
        rw [mul_pow, ← pow_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc]
    _ ≤ ((C * a ^ C + m * C : ℕ) : ℝ) * (1 + x) ^ (C * a ^ C + m * C) :=
        exponent_mono (Nat.le_add_right _ _) (Nat.le_add_left _ _) hx

/-- **A tolerance with quasipolynomial inverse can be fed into another quasipolynomial bound.** -/
theorem quasiBound_comp (C C' : ℕ) {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (h : 1 / τ ≤ qp C x) : quasiBound C' τ ≤ qp (C' * (C + 1) ^ C' + C * C') x := by
  have h1 : 1 ≤ 1 / τ := (one_le_div hτ).2 hτ1
  have hy : 0 ≤ Real.log (1 / τ) := Real.log_nonneg h1
  have hlog : Real.log (1 / τ) ≤ C * (1 + x) ^ C := by
    have := Real.log_le_log (by linarith) h
    unfold qp at this
    rwa [Real.log_exp] at this
  have hp : (1 : ℝ) ≤ (1 + x) ^ C := one_le_pow₀ (by linarith)
  rw [quasiBound_eq]
  refine qp_comp C' (C + 1) C hx hy ?_
  push_cast
  linarith

theorem sixteen_le_qp {x : ℝ} (hx : 0 ≤ x) : 16 ≤ qp 3 x := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4 : Real.exp 3 ≤ qp 3 x := by
    refine Real.exp_le_exp.2 ?_
    have hp : (1 : ℝ) ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith)
    push_cast
    linarith
  rw [h3] at h2
  norm_num at h2
  linarith

/-- **The final budget of Lemma 4.12**: `16 A₁ A₂ D₀ D₁ / δ` is quasipolynomial. -/
theorem final_budget {δ x A₁ A₂ D₀ D₁ : ℝ} {c₁ c₂ c₃ c₄ : ℕ} (hx : 0 ≤ x) (hδ : 0 < δ)
    (hδx : Real.log (1 / δ) ≤ x) (h₁ : A₁ ≤ qp c₁ x) (h₂ : A₂ ≤ qp c₂ x) (h₃ : D₀ ≤ qp c₃ x)
    (h₄ : D₁ ≤ qp c₄ x) (p₂ : 0 ≤ A₂) (p₃ : 0 ≤ D₀) (p₄ : 0 ≤ D₁) (p₁ : 0 ≤ A₁) :
    16 * A₁ * A₂ * D₀ * D₁ * (1 / δ) ≤ qp (3 + c₁ + c₂ + c₃ + c₄ + 1) x := by
  have hd : 1 / δ ≤ qp 1 x := by
    have h0 : 0 < 1 / δ := one_div_pos.2 hδ
    calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log h0).symm
      _ ≤ qp 1 x := by
        refine Real.exp_le_exp.2 ?_
        rw [Nat.cast_one, one_mul, pow_one]
        linarith
  exact mul_le_qp hx (mul_le_qp hx (mul_le_qp hx (mul_le_qp hx (mul_le_qp hx
    (sixteen_le_qp hx) p₁ h₁) p₂ h₂) p₃ h₃) p₄ h₄) (one_div_pos.2 hδ).le hd

end

end Quasi

/-! ### The chain -/

namespace Detection

open Finset

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- First decomposition: replacing `h` by its structured part costs `δ/50`. -/
theorem replace_first (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {h s e₁ e₂ : E} {u : F} {δ : ℝ} (hδ : 0 < δ)
    (hh : h = s + e₁ + e₂) (hlow : 3 * δ / 4 ≤ ‖B h u‖) (he₁ : ‖B e₁ u‖ ≤ δ / 100)
    (he₂ : ‖B e₂ u‖ ≤ δ / 100) : δ / 2 < ‖B s u‖ := by
  have e : B h u = B s u + B e₁ u + B e₂ u := by
    rw [hh, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
  have h1 : ‖B h u‖ ≤ ‖B s u‖ + ‖B e₁ u‖ + ‖B e₂ u‖ := by
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

theorem apply_sum_left (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {ι : Type*} (S : Finset ι) (a : ι → ℂ) (φ : ι → E)
    (u : F) : B (∑ i ∈ S, a i • φ i) u = ∑ i ∈ S, a i * B (φ i) u := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem apply_sum_right (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {κ : Type*} (T : Finset κ) (b : κ → ℂ) (ψ : κ → F)
    (x : E) : B x (∑ k ∈ T, b k • ψ k) = ∑ k ∈ T, b k * B x (ψ k) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Second decomposition: "Sum the error estimates separately over the atoms of `s₁`." -/
theorem replace_second (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (φ : ι → E) {u t g₁ g₂ : F} {δ A₁ : ℝ} (hδ : 0 < δ) (hA₁ : 0 < A₁)
    (ha : ∑ i ∈ S, ‖a i‖ ≤ A₁) (hu : u = t + g₁ + g₂)
    (hlow : δ / 2 < ‖B (∑ i ∈ S, a i • φ i) u‖)
    (hg₁ : ∀ i ∈ S, ‖B (φ i) g₁‖ ≤ δ / (100 * A₁))
    (hg₂ : ∀ i ∈ S, ‖B (φ i) g₂‖ ≤ δ / (100 * A₁)) :
    δ / 4 < ‖B (∑ i ∈ S, a i • φ i) t‖ := by
  have err : ∀ g : F, (∀ i ∈ S, ‖B (φ i) g‖ ≤ δ / (100 * A₁)) →
      ‖B (∑ i ∈ S, a i • φ i) g‖ ≤ δ / 100 := by
    intro g hg
    rw [apply_sum_left]
    have hτ : 0 ≤ δ / (100 * A₁) := by positivity
    calc ‖∑ i ∈ S, a i * B (φ i) g‖ ≤ ∑ i ∈ S, ‖a i * B (φ i) g‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, ‖a i‖ * (δ / (100 * A₁)) := Finset.sum_le_sum fun i hi => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hg i hi) (norm_nonneg _)
      _ = (∑ i ∈ S, ‖a i‖) * (δ / (100 * A₁)) := (Finset.sum_mul _ _ _).symm
      _ ≤ A₁ * (δ / (100 * A₁)) := mul_le_mul_of_nonneg_right ha hτ
      _ = δ / 100 := by
          have := hA₁.ne'
          first
          | (field_simp; done)
          | (field_simp; ring)
  have e1 := err g₁ hg₁
  have e2 := err g₂ hg₂
  set s := ∑ i ∈ S, a i • φ i with hs
  have e : B s u = B s t + B s g₁ + B s g₂ := by rw [hu, map_add, map_add]
  have h1 : ‖B s u‖ ≤ ‖B s t‖ + ‖B s g₁‖ + ‖B s g₂‖ := by
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- A sum approximating `X` within `τ` is at least `‖X‖ - τ`. -/
theorem lower_of_approx {X Y : ℂ} {τ : ℝ} (h : ‖X - Y‖ ≤ τ) : ‖X‖ - τ ≤ ‖Y‖ := by
  have h1 : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
    have := norm_add_le (X - Y) Y
    rwa [sub_add_cancel] at this
  linarith

/-- **Lemma 4.12 after clipping.**  `B h u = H_I(R, h, u, v_B)`.

* `hh, hu` with `ha, hb`: Lemma 4.10 for the two clipped inputs; `he`, `hg`: Lemma 4.11.
* `sep`: Lemma 4.5 with the shells above `T₀` discarded — the form at an atom pair is a finite
  sum `∑ c_m T_m` up to `δ₀/4`, `∑|c_m| ≤ D₀`.
* `split`: Lemma 4.6 — a term with `|T_m| > δ₁` is `∑ c'_ν p_ν q_ν` up to `δ₁/10`, where
  `∑|c'_ν| ≤ D₁`, `|q_ν| ≤ 1` and `p_ν` is a moment of `R` against an allowed atom (`Mom`).

Conclusion: some moment of `R` exceeds `δ₁/(2D₁)`. -/
theorem chain (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (Mom : ℂ → Prop) {ι κ μ ν : Type*}
    (S : Finset ι) (T : Finset κ) (a : ι → ℂ) (b : κ → ℂ) (φ : ι → E) (ψ : κ → F)
    {h e₁ e₂ : E} {u g₁ g₂ : F} {δ A₁ A₂ D₀ D₁ δ₀ δ₁ : ℝ} (hδ : 0 < δ) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδ₀ : δ₀ = δ / (4 * A₁ * A₂))
    (hδ₁ : δ₁ = δ₀ / (2 * D₀))
    (ha : ∑ i ∈ S, ‖a i‖ ≤ A₁) (hb : ∑ k ∈ T, ‖b k‖ ≤ A₂)
    (hh : h = (∑ i ∈ S, a i • φ i) + e₁ + e₂) (hu : u = (∑ k ∈ T, b k • ψ k) + g₁ + g₂)
    (hlow : 3 * δ / 4 ≤ ‖B h u‖) (he₁ : ‖B e₁ u‖ ≤ δ / 100) (he₂ : ‖B e₂ u‖ ≤ δ / 100)
    (hg₁ : ∀ i ∈ S, ‖B (φ i) g₁‖ ≤ δ / (100 * A₁))
    (hg₂ : ∀ i ∈ S, ‖B (φ i) g₂‖ ≤ δ / (100 * A₁))
    (Tm : ι → κ → μ → ℂ)
    (sep : ∀ i ∈ S, ∀ k ∈ T, ∃ (M : Finset μ) (c : μ → ℂ), ∑ m ∈ M, ‖c m‖ ≤ D₀ ∧
      ‖B (φ i) (ψ k) - ∑ m ∈ M, c m * Tm i k m‖ ≤ δ₀ / 4)
    (split : ∀ i k m, δ₁ < ‖Tm i k m‖ → ∃ (N : Finset ν) (c p q : ν → ℂ),
      ∑ n ∈ N, ‖c n‖ ≤ D₁ ∧ (∀ n ∈ N, ‖q n‖ ≤ 1) ∧ (∀ n ∈ N, Mom (p n)) ∧
      ‖Tm i k m - ∑ n ∈ N, c n * (p n * q n)‖ ≤ δ₁ / 10) :
    ∃ p, Mom p ∧ δ₁ / (2 * D₁) < ‖p‖ := by
  have hδ₀p : 0 < δ₀ := by rw [hδ₀]; positivity
  have hδ₁p : 0 < δ₁ := by rw [hδ₁]; positivity
  have s1 := replace_first B hδ hh hlow he₁ he₂
  have s2 := replace_second B S a φ hδ hA₁ ha hu s1 hg₁ hg₂
  -- an atom pair with a large form
  have e : B (∑ i ∈ S, a i • φ i) (∑ k ∈ T, b k • ψ k) =
      ∑ i ∈ S, a i * ∑ k ∈ T, b k * B (φ i) (ψ k) := by
    rw [apply_sum_left]
    exact Finset.sum_congr rfl fun i _ => by rw [apply_sum_right]
  have hAA : A₁ * (A₂ * δ₀) = δ / 4 := by
    have h1 := hA₁.ne'
    have h2 := hA₂.ne'
    rw [hδ₀]
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [e, ← hAA] at s2
  obtain ⟨i, hi, k, hk, hik⟩ := weighted_pair_witness S T a b (fun i k => B (φ i) (ψ k))
    A₁ A₂ δ₀ hA₁.le hA₂.le hδ₀p.le ha hb s2
  -- a separated term
  obtain ⟨M, c, hc, hM⟩ := sep i hi k hk
  have hDδ : D₀ * δ₁ = δ₀ / 2 := by
    have h1 := hD₀.ne'
    rw [hδ₁]
    first
    | (field_simp; done)
    | (field_simp; ring)
  have s3 : D₀ * δ₁ < ‖∑ m ∈ M, c m * Tm i k m‖ := by
    have := lower_of_approx hM
    rw [hDδ]
    linarith
  obtain ⟨m, -, hm⟩ := weighted_witness M c (Tm i k) D₀ δ₁ hδ₁p.le hc s3
  -- a moment of `R`
  obtain ⟨N, c', p, q, hc', hq, hp, hN⟩ := split i k m hm
  have hDδ' : D₁ * (δ₁ / (2 * D₁)) = δ₁ / 2 := by
    have h1 := hD₁.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  have s4 : D₁ * (δ₁ / (2 * D₁)) < ‖∑ n ∈ N, c' n * (p n * q n)‖ := by
    have := lower_of_approx hN
    rw [hDδ']
    linarith
  obtain ⟨n, hn, hfin⟩ := separated_detection N c' p q D₁ (δ₁ / (2 * D₁)) (by positivity)
    hc' hq s4
  exact ⟨p n, hp n hn, hfin⟩

/-- The size found by `chain`, in terms of the budgets. -/
theorem chain_size {δ A₁ A₂ D₀ D₁ : ℝ} (hδ : 0 < δ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hD₀ : 0 < D₀)
    (hD₁ : 0 < D₁) :
    (δ / (4 * A₁ * A₂) / (2 * D₀) / (2 * D₁))⁻¹ = 16 * A₁ * A₂ * D₀ * D₁ * (1 / δ) := by
  have h0 := hδ.ne'
  have h1 := hA₁.ne'
  have h2 := hA₂.ne'
  have h3 := hD₀.ne'
  have h4 := hD₁.ne'
  first
  | (field_simp; done)
  | (field_simp; ring)

end Detection

end TrilinearHilbert.Manuscript

/-!
# Lemma 4.8 of the manuscript (p. 22): the mixed cube form and its `L²` bound

On an abelian group `G` with a translation- and negation-invariant measure `μ` (for the paper,
the circle `T₁₆ = ℝ/16ℤ` with its probability Haar measure), the mixed cube form with eight
functions `g_ω`, `ω ∈ {0,1}³`, is

  `Λ(g) = ∫ ∏_ω C^{|ω|} g_ω(x + ω·h) dμ(x) dμ(h₁) dμ(h₂) dμ(h₃)`,

written out in `cubeTerm`, with complex conjugation on the vertices of odd weight.

* `cube_L2` — **Lemma 4.8, the mixed estimate**: `|Λ(g)| ≤ ∏_ω ‖g_ω‖_{L²}`, by the paper's
  argument: split the vertices into `{000,100,010,001}` and `{110,101,011,111}`,
  Cauchy–Schwarz, then change variables so each squared integral factors.
* `gowers_le_L2`: consequently `‖g‖_U⁸ = Λ(g,…,g) ≤ ‖g‖₂⁸`.
* `cube_L2_circle`: the statement on `T₁₆` with `haarAddCircle`.

* `cubeTerm_integrable`, `cube_lipschitz`: **continuity in `L²`**: changing one vertex
  function changes the form by at most the `L²` distance times the other seven norms.

The seminorm property is in `Section04/Lemma4_8.lean`.
-/

namespace TrilinearHilbert.Manuscript.Cube

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G]

/-- The first four vertices `000, 100, 010, 001`. -/
def FA (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) : ℂ :=
  g 0 0 0 x * conj (g 1 0 0 (x + a)) * conj (g 0 1 0 (x + b)) * conj (g 0 0 1 (x + c))

/-- The last four vertices `110, 101, 011, 111`. -/
def FB (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) : ℂ :=
  g 1 1 0 (x + a + b) * g 1 0 1 (x + a + c) * g 0 1 1 (x + b + c) *
    conj (g 1 1 1 (x + a + b + c))

/-- The integrand `∏_ω C^{|ω|} g_ω(x + ω·h)`. -/
def cubeTerm (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (z : G × G × G × G) : ℂ :=
  FA g z.1 z.2.1 z.2.2.1 z.2.2.2 * FB g z.1 z.2.1 z.2.2.1 z.2.2.2

/-- The mixed cube form. -/
def cubeForm (μ : Measure G) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : ℂ :=
  ∫ z, cubeTerm g z ∂(μ.prod (μ.prod (μ.prod μ)))

/-- `‖g‖_U⁸`: the cube form with all eight functions equal. -/
def gowers8 (μ : Measure G) (f : G → ℂ) : ℂ := cubeForm μ fun _ _ _ => f

theorem enorm_conj' (w : ℂ) : ‖conj w‖ₑ = ‖w‖ₑ := RCLike.enorm_conj (K := ℂ) w

/-- Squared moduli. -/
def sq2 (f : G → ℂ) (y : G) : ℝ≥0∞ := ‖f y‖ₑ ^ (2 : ℝ)

theorem sq2_measurable {f : G → ℂ} (hf : Measurable f) : Measurable (sq2 f) :=
  hf.enorm.pow_const _

theorem eLp2 (μ : Measure G) {f : G → ℂ} (hf : Measurable f) :
    eLpNorm f 2 μ = (∫⁻ y, sq2 f y ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  unfold sq2
  norm_num

theorem rpow_mul_two (x y : ℝ≥0∞) : (x * y) ^ (2 : ℝ) = x ^ (2 : ℝ) * y ^ (2 : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

theorem FA_enorm (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) :
    ‖FA g x a b c‖ₑ = ‖g 0 0 0 x‖ₑ * ‖g 1 0 0 (x + a)‖ₑ * ‖g 0 1 0 (x + b)‖ₑ *
      ‖g 0 0 1 (x + c)‖ₑ := by
  unfold FA
  rw [enorm_mul, enorm_mul, enorm_mul, enorm_conj', enorm_conj', enorm_conj']

theorem FB_enorm (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) :
    ‖FB g x a b c‖ₑ = ‖g 1 1 0 (x + a + b)‖ₑ * ‖g 1 0 1 (x + a + c)‖ₑ *
      ‖g 0 1 1 (x + b + c)‖ₑ * ‖g 1 1 1 (x + a + b + c)‖ₑ := by
  unfold FB
  rw [enorm_mul, enorm_mul, enorm_mul, enorm_conj']

theorem FA_sq (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) :
    ‖FA g x a b c‖ₑ ^ (2 : ℝ) = sq2 (g 0 0 0) x * sq2 (g 1 0 0) (x + a) *
      sq2 (g 0 1 0) (x + b) * sq2 (g 0 0 1) (x + c) := by
  rw [FA_enorm]
  unfold sq2
  rw [rpow_mul_two, rpow_mul_two, rpow_mul_two]

theorem FB_sq (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) :
    ‖FB g x a b c‖ₑ ^ (2 : ℝ) = sq2 (g 1 1 0) (x + a + b) * sq2 (g 1 0 1) (x + a + c) *
      sq2 (g 0 1 1) (x + b + c) * sq2 (g 1 1 1) (x + a + b + c) := by
  rw [FB_enorm]
  unfold sq2
  rw [rpow_mul_two, rpow_mul_two, rpow_mul_two]

variable (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- `∫ f(x + y) dμ(y) = ∫ f`. -/
theorem lint_add (f : G → ℝ≥0∞) (x : G) : ∫⁻ y, f (x + y) ∂μ = ∫⁻ y, f y ∂μ :=
  lintegral_add_left_eq_self f x

/-- `∫ f(x - y) dμ(y) = ∫ f`. -/
theorem lint_sub (f : G → ℝ≥0∞) (x : G) : ∫⁻ y, f (x - y) ∂μ = ∫⁻ y, f y ∂μ :=
  lintegral_sub_left_eq_self f x

/-- Three translated factors in independent variables. -/
theorem lint_three {f1 f2 f3 : G → ℝ≥0∞} (h1 : Measurable f1) (h2 : Measurable f2)
    (h3 : Measurable f3) (u1 u2 u3 : G → G) (hu1 : Measurable u1) (hu2 : Measurable u2)
    (hu3 : Measurable u3) (e1 : ∫⁻ y, f1 (u1 y) ∂μ = ∫⁻ y, f1 y ∂μ)
    (e2 : ∫⁻ y, f2 (u2 y) ∂μ = ∫⁻ y, f2 y ∂μ) (e3 : ∫⁻ y, f3 (u3 y) ∂μ = ∫⁻ y, f3 y ∂μ) :
    ∫⁻ w, f1 (u1 w.1) * (f2 (u2 w.2.1) * f3 (u3 w.2.2)) ∂(μ.prod (μ.prod μ)) =
      (∫⁻ y, f1 y ∂μ) * ((∫⁻ y, f2 y ∂μ) * ∫⁻ y, f3 y ∂μ) := by
  have k1 : ∫⁻ v, f2 (u2 v.1) * f3 (u3 v.2) ∂(μ.prod μ) =
      (∫⁻ y, f2 (u2 y) ∂μ) * ∫⁻ y, f3 (u3 y) ∂μ :=
    lintegral_prod_mul (f := fun y => f2 (u2 y)) (g := fun y => f3 (u3 y))
      (h2.comp hu2).aemeasurable (h3.comp hu3).aemeasurable
  have k2 : ∫⁻ w, f1 (u1 w.1) * (f2 (u2 w.2.1) * f3 (u3 w.2.2)) ∂(μ.prod (μ.prod μ)) =
      (∫⁻ y, f1 (u1 y) ∂μ) * ∫⁻ v, f2 (u2 v.1) * f3 (u3 v.2) ∂(μ.prod μ) :=
    lintegral_prod_mul (f := fun y => f1 (u1 y)) (g := fun v : G × G => f2 (u2 v.1) * f3 (u3 v.2))
      (h1.comp hu1).aemeasurable
      (((h2.comp hu2).comp measurable_fst).mul ((h3.comp hu3).comp measurable_snd)).aemeasurable
  rw [k2, k1, e1, e2, e3]

/-- **The first squared integral factors.** -/
theorem lintegral_FA (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hg : ∀ i j k, Measurable (g i j k)) :
    ∫⁻ z, ‖FA g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ ^ (2 : ℝ) ∂(μ.prod (μ.prod (μ.prod μ))) =
      (∫⁻ y, sq2 (g 0 0 0) y ∂μ) * ((∫⁻ y, sq2 (g 1 0 0) y ∂μ) *
        ((∫⁻ y, sq2 (g 0 1 0) y ∂μ) * ∫⁻ y, sq2 (g 0 0 1) y ∂μ)) := by
  have m := fun i j k => sq2_measurable (hg i j k)
  have m000 := m 0 0 0
  have m100 := m 1 0 0
  have m010 := m 0 1 0
  have m001 := m 0 0 1
  simp_rw [FA_sq]
  have inner : ∀ x : G, ∫⁻ w, sq2 (g 0 0 0) x * sq2 (g 1 0 0) (x + w.1) *
      sq2 (g 0 1 0) (x + w.2.1) * sq2 (g 0 0 1) (x + w.2.2) ∂(μ.prod (μ.prod μ)) =
      sq2 (g 0 0 0) x * ((∫⁻ y, sq2 (g 1 0 0) y ∂μ) *
        ((∫⁻ y, sq2 (g 0 1 0) y ∂μ) * ∫⁻ y, sq2 (g 0 0 1) y ∂μ)) := by
    intro x
    have e : ∀ w : G × G × G, sq2 (g 0 0 0) x * sq2 (g 1 0 0) (x + w.1) *
        sq2 (g 0 1 0) (x + w.2.1) * sq2 (g 0 0 1) (x + w.2.2) =
        sq2 (g 0 0 0) x * (sq2 (g 1 0 0) (x + w.1) *
          (sq2 (g 0 1 0) (x + w.2.1) * sq2 (g 0 0 1) (x + w.2.2))) := fun w => by ring
    rw [lintegral_congr e, lintegral_const_mul _ (by fun_prop)]
    rw [lint_three μ m100 m010 m001 (fun y => x + y) (fun y => x + y)
      (fun y => x + y) (by fun_prop) (by fun_prop) (by fun_prop) (lint_add μ (sq2 (g 1 0 0)) x)
      (lint_add μ (sq2 (g 0 1 0)) x) (lint_add μ (sq2 (g 0 0 1)) x)]
  calc _ = ∫⁻ x, sq2 (g 0 0 0) x * ((∫⁻ y, sq2 (g 1 0 0) y ∂μ) *
          ((∫⁻ y, sq2 (g 0 1 0) y ∂μ) * ∫⁻ y, sq2 (g 0 0 1) y ∂μ)) ∂μ := by
        rw [lintegral_prod _ (by fun_prop)]
        exact lintegral_congr inner
    _ = _ := lintegral_mul_const _ m000

/-- **The second squared integral factors**, after `x ↦ x - (h₁+h₂+h₃)` and `hᵢ ↦ -hᵢ`. -/
theorem lintegral_FB (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hg : ∀ i j k, Measurable (g i j k)) :
    ∫⁻ z, ‖FB g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ ^ (2 : ℝ) ∂(μ.prod (μ.prod (μ.prod μ))) =
      (∫⁻ y, sq2 (g 1 1 1) y ∂μ) * ((∫⁻ y, sq2 (g 0 1 1) y ∂μ) *
        ((∫⁻ y, sq2 (g 1 0 1) y ∂μ) * ∫⁻ y, sq2 (g 1 1 0) y ∂μ)) := by
  have m := fun i j k => sq2_measurable (hg i j k)
  have m110 := m 1 1 0
  have m101 := m 1 0 1
  have m011 := m 0 1 1
  have m111 := m 1 1 1
  simp_rw [FB_sq]
  set φ : G × G × G → G → ℝ≥0∞ := fun w y => sq2 (g 1 1 1) y *
    (sq2 (g 0 1 1) (y - w.1) * (sq2 (g 1 0 1) (y - w.2.1) * sq2 (g 1 1 0) (y - w.2.2)))
    with hφ
  -- the shift `x ↦ x + (h₁ + h₂ + h₃)`
  have shift : ∀ w : G × G × G, ∫⁻ x, sq2 (g 1 1 0) (x + w.1 + w.2.1) *
      sq2 (g 1 0 1) (x + w.1 + w.2.2) * sq2 (g 0 1 1) (x + w.2.1 + w.2.2) *
      sq2 (g 1 1 1) (x + w.1 + w.2.1 + w.2.2) ∂μ = ∫⁻ y, φ w y ∂μ := by
    intro w
    have e : ∀ x : G, sq2 (g 1 1 0) (x + w.1 + w.2.1) * sq2 (g 1 0 1) (x + w.1 + w.2.2) *
        sq2 (g 0 1 1) (x + w.2.1 + w.2.2) * sq2 (g 1 1 1) (x + w.1 + w.2.1 + w.2.2) =
        φ w (w.1 + w.2.1 + w.2.2 + x) := by
      intro x
      simp only [hφ]
      have e1 : w.1 + w.2.1 + w.2.2 + x - w.1 = x + w.2.1 + w.2.2 := by abel
      have e2 : w.1 + w.2.1 + w.2.2 + x - w.2.1 = x + w.1 + w.2.2 := by abel
      have e3 : w.1 + w.2.1 + w.2.2 + x - w.2.2 = x + w.1 + w.2.1 := by abel
      have e4 : w.1 + w.2.1 + w.2.2 + x = x + w.1 + w.2.1 + w.2.2 := by abel
      rw [e1, e2, e3, e4]
      ring
    rw [lintegral_congr e]
    exact lint_add μ (φ w) (w.1 + w.2.1 + w.2.2)
  have hmφ : AEMeasurable (Function.uncurry φ) ((μ.prod (μ.prod μ)).prod μ) :=
    (show Measurable fun p : (G × G × G) × G => sq2 (g 1 1 1) p.2 *
        (sq2 (g 0 1 1) (p.2 - p.1.1) * (sq2 (g 1 0 1) (p.2 - p.1.2.1) *
          sq2 (g 1 1 0) (p.2 - p.1.2.2))) by fun_prop).aemeasurable
  have inner : ∀ y : G, ∫⁻ w, φ w y ∂(μ.prod (μ.prod μ)) =
      sq2 (g 1 1 1) y * ((∫⁻ y, sq2 (g 0 1 1) y ∂μ) *
        ((∫⁻ y, sq2 (g 1 0 1) y ∂μ) * ∫⁻ y, sq2 (g 1 1 0) y ∂μ)) := by
    intro y
    simp only [hφ]
    rw [lintegral_const_mul _ (by fun_prop)]
    rw [lint_three μ m011 m101 m110 (fun h => y - h) (fun h => y - h)
      (fun h => y - h) (by fun_prop) (by fun_prop) (by fun_prop) (lint_sub μ (sq2 (g 0 1 1)) y)
      (lint_sub μ (sq2 (g 1 0 1)) y) (lint_sub μ (sq2 (g 1 1 0)) y)]
  calc _ = ∫⁻ w, ∫⁻ y, φ w y ∂μ ∂(μ.prod (μ.prod μ)) := by
        rw [lintegral_prod_symm _ (by fun_prop)]
        exact lintegral_congr shift
    _ = ∫⁻ y, ∫⁻ w, φ w y ∂(μ.prod (μ.prod μ)) ∂μ := lintegral_lintegral_swap hmφ
    _ = ∫⁻ y, sq2 (g 1 1 1) y * ((∫⁻ y, sq2 (g 0 1 1) y ∂μ) *
          ((∫⁻ y, sq2 (g 1 0 1) y ∂μ) * ∫⁻ y, sq2 (g 1 1 0) y ∂μ)) ∂μ := lintegral_congr inner
    _ = _ := lintegral_mul_const _ m111

/-- The absolute cube integral is bounded by the product of the `L²` norms. -/
theorem lintegral_cube_le (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ)
    (hg : ∀ i j k, Measurable (g i j k)) :
    ∫⁻ z, ‖cubeTerm g z‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) ≤
      ∏ i, ∏ j, ∏ k, eLpNorm (g i j k) 2 μ := by
  have h000 := hg 0 0 0
  have h100 := hg 1 0 0
  have h010 := hg 0 1 0
  have h001 := hg 0 0 1
  have h110 := hg 1 1 0
  have h101 := hg 1 0 1
  have h011 := hg 0 1 1
  have h111 := hg 1 1 1
  have mA : Measurable fun z : G × G × G × G => ‖FA g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ := by
    simp_rw [FA_enorm]
    fun_prop
  have mB : Measurable fun z : G × G × G × G => ‖FB g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ := by
    simp_rw [FB_enorm]
    fun_prop
  have h1 : ∫⁻ z, ‖cubeTerm g z‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) ≤
      ∫⁻ z, ‖FA g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ *
      ‖FB g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) := by
    refine le_of_eq (lintegral_congr fun z => ?_)
    unfold cubeTerm
    rw [enorm_mul]
  have h2 : ∫⁻ z, ‖FA g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ * ‖FB g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ
        ∂(μ.prod (μ.prod (μ.prod μ))) ≤
      (∫⁻ z, ‖FA g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ ^ (2 : ℝ) ∂(μ.prod (μ.prod (μ.prod μ)))) ^
          (1 / (2 : ℝ)) *
        (∫⁻ z, ‖FB g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ ^ (2 : ℝ) ∂(μ.prod (μ.prod (μ.prod μ)))) ^
          (1 / (2 : ℝ)) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two mA.aemeasurable
      mB.aemeasurable
  have hA := lintegral_FA μ g hg
  have hB := lintegral_FB μ g hg
  have e : ∀ i j k, eLpNorm (g i j k) 2 μ = (∫⁻ y, sq2 (g i j k) y ∂μ) ^ (1 / (2 : ℝ)) :=
    fun i j k => eLp2 μ (hg i j k)
  have hr : ∀ x y : ℝ≥0∞, (x * y) ^ (1 / (2 : ℝ)) = x ^ (1 / (2 : ℝ)) * y ^ (1 / (2 : ℝ)) :=
    fun x y => ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [hA, hB]
  simp only [Fin.prod_univ_two, e, hr]
  ring

/-- **Lemma 4.8, the mixed cube estimate**: `|Λ(g)| ≤ ∏_ω ‖g_ω‖_{L²(μ)}`. -/
theorem cube_L2 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hg : ∀ i j k, Measurable (g i j k)) :
    ‖cubeForm μ g‖ₑ ≤ ∏ i, ∏ j, ∏ k, eLpNorm (g i j k) 2 μ :=
  (enorm_integral_le_lintegral_enorm _).trans (lintegral_cube_le μ g hg)

theorem cubeTerm_measurable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ)
    (hg : ∀ i j k, Measurable (g i j k)) : Measurable (cubeTerm g) := by
  have h000 := hg 0 0 0
  have h100 := hg 1 0 0
  have h010 := hg 0 1 0
  have h001 := hg 0 0 1
  have h110 := hg 1 1 0
  have h101 := hg 1 0 1
  have h011 := hg 0 1 1
  have h111 := hg 1 1 1
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold cubeTerm FA FB
  fun_prop

/-- **Integrability**: with all eight functions in `L²`, the cube integrand is integrable. -/
theorem cubeTerm_integrable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ)
    (hg : ∀ i j k, Measurable (g i j k)) (hfin : ∀ i j k, eLpNorm (g i j k) 2 μ < ∞) :
    Integrable (cubeTerm g) (μ.prod (μ.prod (μ.prod μ))) := by
  refine ⟨(cubeTerm_measurable g hg).aestronglyMeasurable, ?_⟩
  show ∫⁻ z, ‖cubeTerm g z‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) < ∞
  refine (lintegral_cube_le μ g hg).trans_lt ?_
  exact ENNReal.prod_lt_top fun i _ => ENNReal.prod_lt_top fun j _ =>
    ENNReal.prod_lt_top fun k _ => hfin i j k

/-- Replace the function at one vertex. -/
def upd (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (ω : Fin 2 × Fin 2 × Fin 2) (f : G → ℂ) :
    Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j k => if (i, j, k) = ω then f else g i j k

/-- The integrand is additive in each vertex. -/
theorem cubeTerm_upd_sub (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (ω : Fin 2 × Fin 2 × Fin 2)
    (f f' : G → ℂ) (z : G × G × G × G) :
    cubeTerm (upd g ω (f - f')) z = cubeTerm (upd g ω f) z - cubeTerm (upd g ω f') z := by
  obtain ⟨i, j, k⟩ := ω
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubeTerm, FA, FB, upd, map_sub] <;> ring

theorem upd_measurable {g : Fin 2 → Fin 2 → Fin 2 → G → ℂ} (hg : ∀ i j k, Measurable (g i j k))
    (ω : Fin 2 × Fin 2 × Fin 2) {f : G → ℂ} (hf : Measurable f) :
    ∀ i j k, Measurable (upd g ω f i j k) := by
  intro i j k
  unfold upd
  split_ifs
  · exact hf
  · exact hg i j k

theorem upd_finite {g : Fin 2 → Fin 2 → Fin 2 → G → ℂ} (hg : ∀ i j k, eLpNorm (g i j k) 2 μ < ∞)
    (ω : Fin 2 × Fin 2 × Fin 2) {f : G → ℂ} (hf : eLpNorm f 2 μ < ∞) :
    ∀ i j k, eLpNorm (upd g ω f i j k) 2 μ < ∞ := by
  intro i j k
  unfold upd
  split_ifs
  · exact hf
  · exact hg i j k

/-- **Lemma 4.8, continuity in `L²`**: changing the function at one vertex from `f'` to `f`
changes the cube form by at most `‖f - f'‖₂` times the other seven norms. -/
theorem cube_lipschitz (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hg : ∀ i j k, Measurable (g i j k))
    (hfin : ∀ i j k, eLpNorm (g i j k) 2 μ < ∞) (ω : Fin 2 × Fin 2 × Fin 2) {f f' : G → ℂ}
    (hf : Measurable f) (hf' : Measurable f') (hff : eLpNorm f 2 μ < ∞)
    (hff' : eLpNorm f' 2 μ < ∞) :
    ‖cubeForm μ (upd g ω f) - cubeForm μ (upd g ω f')‖ₑ ≤
      ∏ i, ∏ j, ∏ k, eLpNorm (upd g ω (f - f') i j k) 2 μ := by
  have e : cubeForm μ (upd g ω f) - cubeForm μ (upd g ω f') = cubeForm μ (upd g ω (f - f')) := by
    unfold cubeForm
    rw [← integral_sub (cubeTerm_integrable μ _ (upd_measurable hg ω hf) (upd_finite μ hfin ω hff))
      (cubeTerm_integrable μ _ (upd_measurable hg ω hf') (upd_finite μ hfin ω hff'))]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun z =>
      cubeTerm_upd_sub g ω f f' z)).symm
  rw [e]
  exact cube_L2 μ _ (upd_measurable hg ω (hf.sub hf'))

/-- `‖g‖_U⁸ ≤ ‖g‖₂⁸`. -/
theorem gowers_le_L2 (f : G → ℂ) (hf : Measurable f) :
    ‖gowers8 μ f‖ₑ ≤ eLpNorm f 2 μ ^ 8 := by
  have h := cube_L2 μ (fun _ _ _ => f) fun _ _ _ => hf
  refine h.trans (le_of_eq ?_)
  simp only [Fin.prod_univ_two]
  ring

end

/-- **Lemma 4.8 on the circle `T₁₆` with its probability Haar measure.**  The measurability
instances are those of the Borel structure on `AddCircle 16`. -/
theorem cube_L2_circle [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ (AddCircle (16 : ℝ))]
    [MeasurableNeg (AddCircle (16 : ℝ))] [MeasurableSub₂ (AddCircle (16 : ℝ))]
    [(AddCircle.haarAddCircle (T := (16 : ℝ))).IsNegInvariant]
    (g : Fin 2 → Fin 2 → Fin 2 → AddCircle (16 : ℝ) → ℂ) (hg : ∀ i j k, Measurable (g i j k)) :
    ‖cubeForm AddCircle.haarAddCircle g‖ₑ ≤
      ∏ i, ∏ j, ∏ k, eLpNorm (g i j k) 2 AddCircle.haarAddCircle :=
  cube_L2 _ g hg

end TrilinearHilbert.Manuscript.Cube

/-!
# Lemma 4.8 of the manuscript (pp. 22–23): the cube Cauchy–Schwarz inequality

This part proves the seminorm part of Lemma 4.8 for bounded measurable vertex functions on an
abelian group `G` with a finite translation-invariant measure `μ` (for the paper: the circle
`T₁₆` with its probability Haar measure, where the cube norm is only used for bounded functions).

* `cubeForm_faces` — in the first direction the form factors through its two faces:
  with `w = (h₂, h₃)`,
  `Λ(g) = ∫ A(w) B(w) dw`,  `A(w) = ∫ P_w`,  `B(w) = ∫ Q_w`,
  where `P_w` holds the four vertices with `ω₁ = 0` and `Q_w` the four with `ω₁ = 1`.
* `cubeForm_D1_zero`, `enorm_cubeForm_D1_zero/one` — doubling a face gives `∫ |A|²`,
  resp. `∫ |B|²` (this is the paper's "eighth power as an integral of squared absolute values").
* `cs_dir1`, `cs_dir2`, `cs_dir3` — one Cauchy–Schwarz step in each direction; directions 2 and 3
  come from direction 1 by permuting the variables `h₁, h₂, h₃` (`cubeForm_swap12`,
  `cubeForm_swap13`).
* `gowers_cauchy_schwarz` — **Lemma 4.8, the displayed inequality on p. 23**:
  `|Λ(g)| ≤ ∏_ω ‖g_ω‖_U`, with `‖f‖_U = (‖f‖_U⁸)^{1/8}` and `‖f‖_U⁸ = gowers8 μ f`.
* `gowers8_nonneg` — `‖f‖_U⁸` is a nonnegative real number.

Not yet here: the triangle inequality (expand the cube of `f + g`).
-/

namespace TrilinearHilbert.Manuscript.Cube

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G]

/-! ### The two faces in the first direction -/

/-- The four vertices with `ω₁ = 0`, as a function of `x`, with `w = (h₂, h₃)`. -/
def P (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) (x : G) : ℂ :=
  g 0 0 0 x * conj (g 0 1 0 (x + w.1)) * conj (g 0 0 1 (x + w.2)) * g 0 1 1 (x + w.1 + w.2)

/-- The four vertices with `ω₁ = 1`, as a function of `y = x + h₁`. -/
def Q (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) (y : G) : ℂ :=
  conj (g 1 0 0 y) * g 1 1 0 (y + w.1) * g 1 0 1 (y + w.2) * conj (g 1 1 1 (y + w.1 + w.2))

/-- The face integrals. -/
def A (μ : Measure G) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) : ℂ := ∫ x, P g w x ∂μ

def B (μ : Measure G) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) : ℂ := ∫ y, Q g w y ∂μ

/-- The integrand after moving `w` to the front. -/
def φ (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (u : (G × G) × G × G) : ℂ :=
  P g u.1 u.2.1 * Q g u.1 (u.2.1 + u.2.2)

theorem cubeTerm_split (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x h₁ : G) (w : G × G) :
    cubeTerm g (x, h₁, w) = P g w x * Q g w (x + h₁) := by
  simp only [cubeTerm, FA, FB, P, Q]
  ring

/-- `(x, h₁, w) ↦ (w, x, h₁)`. -/
def rot : G × G × (G × G) ≃ᵐ (G × G) × G × G where
  toFun z := (z.2.2, z.1, z.2.1)
  invFun u := (u.2.1, u.2.2, u.1)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    exact (show Measurable fun z : G × G × (G × G) => (z.2.2, z.1, z.2.1) by fun_prop)
  measurable_invFun := by
    exact (show Measurable fun u : (G × G) × G × G => (u.2.1, u.2.2, u.1) by fun_prop)

/-! ### Bounds and measurability -/

theorem norm4_le {a b c d : ℂ} {C : ℝ} (hC : 0 ≤ C) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C)
    (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ C) : ‖a * b * c * d‖ ≤ C ^ 4 := by
  rw [norm_mul, norm_mul, norm_mul]
  have h := mul_le_mul (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hC) hc (norm_nonneg _)
    (mul_nonneg hC hC)) hd (norm_nonneg _) (mul_nonneg (mul_nonneg hC hC) hC)
  calc _ ≤ C * C * C * C := h
    _ = C ^ 4 := by ring

theorem norm_conj_le {z : ℂ} {C : ℝ} (h : ‖z‖ ≤ C) : ‖conj z‖ ≤ C := by
  rw [Complex.norm_conj]
  exact h

section bounds

variable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) {C : ℝ} (hC : 0 ≤ C)
  (hb : ∀ i j k x, ‖g i j k x‖ ≤ C)
include hC hb

theorem P_bound (w : G × G) (x : G) : ‖P g w x‖ ≤ C ^ 4 :=
  norm4_le hC (hb _ _ _ _) (norm_conj_le (hb _ _ _ _)) (norm_conj_le (hb _ _ _ _)) (hb _ _ _ _)

theorem Q_bound (w : G × G) (y : G) : ‖Q g w y‖ ≤ C ^ 4 :=
  norm4_le hC (norm_conj_le (hb _ _ _ _)) (hb _ _ _ _) (hb _ _ _ _) (norm_conj_le (hb _ _ _ _))

theorem φ_bound (u : (G × G) × G × G) : ‖φ g u‖ ≤ C ^ 4 * C ^ 4 := by
  unfold φ
  rw [norm_mul]
  exact mul_le_mul (P_bound g hC hb _ _) (Q_bound g hC hb _ _) (norm_nonneg _)
    (pow_nonneg hC 4)

end bounds

section meas

variable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hm : ∀ i j k, Measurable (g i j k))
include hm

theorem P_measurable₂ : Measurable fun p : (G × G) × G => P g p.1 p.2 := by
  have h000 := hm 0 0 0
  have h010 := hm 0 1 0
  have h001 := hm 0 0 1
  have h011 := hm 0 1 1
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold P
  fun_prop

theorem Q_measurable₂ : Measurable fun p : (G × G) × G => Q g p.1 p.2 := by
  have h100 := hm 1 0 0
  have h110 := hm 1 1 0
  have h101 := hm 1 0 1
  have h111 := hm 1 1 1
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold Q
  fun_prop

theorem φ_measurable : Measurable (φ g) := by
  have h000 := hm 0 0 0
  have h001 := hm 0 0 1
  have h010 := hm 0 1 0
  have h011 := hm 0 1 1
  have h100 := hm 1 0 0
  have h101 := hm 1 0 1
  have h110 := hm 1 1 0
  have h111 := hm 1 1 1
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold φ P Q
  fun_prop

theorem P_measurable (w : G × G) : Measurable (P g w) := by
  have h000 := hm 0 0 0
  have h001 := hm 0 0 1
  have h010 := hm 0 1 0
  have h011 := hm 0 1 1
  have h100 := hm 1 0 0
  have h101 := hm 1 0 1
  have h110 := hm 1 1 0
  have h111 := hm 1 1 1
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold P
  fun_prop

theorem Q_measurable (w : G × G) : Measurable (Q g w) := by
  have h000 := hm 0 0 0
  have h001 := hm 0 0 1
  have h010 := hm 0 1 0
  have h011 := hm 0 1 1
  have h100 := hm 1 0 0
  have h101 := hm 1 0 1
  have h110 := hm 1 1 0
  have h111 := hm 1 1 1
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold Q
  fun_prop

variable (μ : Measure G) [SFinite μ]

theorem A_measurable : Measurable (A μ g) :=
  (StronglyMeasurable.integral_prod_right' (ν := μ)
    (P_measurable₂ g hm).stronglyMeasurable).measurable

theorem B_measurable : Measurable (B μ g) :=
  (StronglyMeasurable.integral_prod_right' (ν := μ)
    (Q_measurable₂ g hm).stronglyMeasurable).measurable

end meas

/-! ### The face formula -/

variable (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]

theorem rot_measurePreserving :
    MeasurePreserving (rot (G := G)) (μ.prod (μ.prod (μ.prod μ)))
      ((μ.prod μ).prod (μ.prod μ)) := by
  have h := (Measure.measurePreserving_swap (μ := μ.prod μ) (ν := μ.prod μ)).comp
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ (μ.prod μ)))
  exact h

theorem A_bound (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i j k x, ‖g i j k x‖ ≤ C) (w : G × G) :
    ‖A μ g w‖ ≤ C ^ 4 * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const (ae_of_all _ fun x => P_bound g hC hb w x)

theorem B_bound (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i j k x, ‖g i j k x‖ ≤ C) (w : G × G) :
    ‖B μ g w‖ ≤ C ^ 4 * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const (ae_of_all _ fun y => Q_bound g hC hb w y)

/-- **The face formula**: `Λ(g) = ∫_w A(w) B(w)`. -/
theorem cubeForm_faces (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hm : ∀ i j k, Measurable (g i j k))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i j k x, ‖g i j k x‖ ≤ C) :
    cubeForm μ g = ∫ w, A μ g w * B μ g w ∂(μ.prod μ) := by
  have hφm := φ_measurable g hm
  have hφi : Integrable (φ g) ((μ.prod μ).prod (μ.prod μ)) :=
    Integrable.of_bound hφm.aestronglyMeasurable (C ^ 4 * C ^ 4)
      (ae_of_all _ fun u => φ_bound g hC hb u)
  have inner : ∀ w : G × G, ∫ v, φ g (w, v) ∂(μ.prod μ) = A μ g w * B μ g w := by
    intro w
    have hvi : Integrable (fun v : G × G => φ g (w, v)) (μ.prod μ) :=
      Integrable.of_bound (hφm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (C ^ 4 * C ^ 4) (ae_of_all _ fun v => φ_bound g hC hb (w, v))
    calc ∫ v, φ g (w, v) ∂(μ.prod μ)
        = ∫ x, ∫ h, φ g (w, (x, h)) ∂μ ∂μ := integral_prod _ hvi
      _ = ∫ x, P g w x * B μ g w ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          show ∫ h, P g w x * Q g w (x + h) ∂μ = P g w x * ∫ y, Q g w y ∂μ
          rw [integral_const_mul, integral_add_left_eq_self (Q g w) x]
      _ = A μ g w * B μ g w := integral_mul_const _ _
  calc cubeForm μ g
      = ∫ z, φ g (rot z) ∂(μ.prod (μ.prod (μ.prod μ))) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        obtain ⟨x, h₁, w⟩ := z
        exact cubeTerm_split g x h₁ w
    _ = ∫ u, φ g u ∂((μ.prod μ).prod (μ.prod μ)) :=
        (rot_measurePreserving μ).integral_comp' (φ g)
    _ = ∫ w, ∫ v, φ g (w, v) ∂(μ.prod μ) ∂(μ.prod μ) := integral_prod _ hφi
    _ = ∫ w, A μ g w * B μ g w ∂(μ.prod μ) :=
        integral_congr_ae (ae_of_all _ fun w => inner w)

/-! ### Doubling a face -/

/-- Put the face `ω₁ = a` on both sides. -/
def D1 (a : Fin 2) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun _ j k => g a j k

theorem Q_D1_zero (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) (y : G) :
    Q (D1 0 g) w y = conj (P g w y) := by
  first
  | (simp only [Q, P, D1, map_mul, Complex.conj_conj]; done)
  | (simp only [Q, P, D1, map_mul, Complex.conj_conj]; ring)

theorem P_D1_one (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) (x : G) :
    P (D1 1 g) w x = conj (Q g w x) := by
  first
  | (simp only [Q, P, D1, map_mul, Complex.conj_conj]; done)
  | (simp only [Q, P, D1, map_mul, Complex.conj_conj]; ring)

theorem B_D1_zero (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) :
    B μ (D1 0 g) w = conj (A μ g w) :=
  calc B μ (D1 0 g) w = ∫ y, conj (P g w y) ∂μ :=
        integral_congr_ae (ae_of_all _ fun y => Q_D1_zero g w y)
    _ = conj (A μ g w) := integral_conj

theorem A_D1_one (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) :
    A μ (D1 1 g) w = conj (B μ g w) :=
  calc A μ (D1 1 g) w = ∫ x, conj (Q g w x) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => P_D1_one g w x)
    _ = conj (B μ g w) := integral_conj

/-- `∫ F · conj F = ∫ |F|²`, as a complex number. -/
theorem integral_mul_conj {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℂ) :
    ∫ w, F w * conj (F w) ∂ν = ((∫ w, ‖F w‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show F w * conj (F w) = ((‖F w‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.mul_conj', Complex.ofReal_pow]

/-- `|∫ F · conj F| = ∫⁻ |F|²` for bounded measurable `F` on a finite measure space. -/
theorem enorm_integral_mul_conj {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {F : X → ℂ} (hF : Measurable F) (M : ℝ) (hM : ∀ w, ‖F w‖ ≤ M) :
    ‖∫ w, F w * conj (F w) ∂ν‖ₑ = ∫⁻ w, ‖F w‖ₑ ^ (2 : ℝ) ∂ν := by
  have hint : Integrable (fun w => ‖F w‖ ^ 2) ν := by
    refine Integrable.of_bound (hF.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM w) 2
  have hnn : 0 ≤ ∫ w, ‖F w‖ ^ 2 ∂ν := integral_nonneg fun w => sq_nonneg _
  rw [integral_mul_conj, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w => sq_nonneg _)]
  refine lintegral_congr fun w => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two]

section double

variable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hm : ∀ i j k, Measurable (g i j k)) {C : ℝ}
  (hC : 0 ≤ C) (hb : ∀ i j k x, ‖g i j k x‖ ≤ C)
include hm hC hb

theorem cubeForm_D1_zero_eq :
    cubeForm μ (D1 0 g) = ∫ w, A μ g w * conj (A μ g w) ∂(μ.prod μ) := by
  rw [cubeForm_faces μ (D1 0 g) (fun _ j k => hm 0 j k) hC (fun _ j k => hb 0 j k)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show A μ (D1 0 g) w * B μ (D1 0 g) w = A μ g w * conj (A μ g w)
  rw [B_D1_zero]
  rfl

/-- **The doubled face is a nonnegative real number**: `Λ(D₁⁰ g) = ∫ |A|²`. -/
theorem cubeForm_D1_zero :
    cubeForm μ (D1 0 g) = ((∫ w, ‖A μ g w‖ ^ 2 ∂(μ.prod μ) : ℝ) : ℂ) := by
  rw [cubeForm_D1_zero_eq μ g hm hC hb, integral_mul_conj]

theorem enorm_cubeForm_D1_zero :
    ‖cubeForm μ (D1 0 g)‖ₑ = ∫⁻ w, ‖A μ g w‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) := by
  rw [cubeForm_D1_zero_eq μ g hm hC hb]
  exact enorm_integral_mul_conj _ (A_measurable g hm μ) _ (A_bound μ g hC hb)

theorem enorm_cubeForm_D1_one :
    ‖cubeForm μ (D1 1 g)‖ₑ = ∫⁻ w, ‖B μ g w‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) := by
  have e : cubeForm μ (D1 1 g) = ∫ w, B μ g w * conj (B μ g w) ∂(μ.prod μ) := by
    rw [cubeForm_faces μ (D1 1 g) (fun _ j k => hm 1 j k) hC (fun _ j k => hb 1 j k)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show A μ (D1 1 g) w * B μ (D1 1 g) w = B μ g w * conj (B μ g w)
    rw [A_D1_one]
    exact mul_comm _ _
  rw [e]
  exact enorm_integral_mul_conj _ (B_measurable g hm μ) _ (B_bound μ g hC hb)

/-- **One Cauchy–Schwarz step in the first direction.** -/
theorem cs_dir1 :
    ‖cubeForm μ g‖ₑ ≤
      ‖cubeForm μ (D1 0 g)‖ₑ ^ (1 / 2 : ℝ) * ‖cubeForm μ (D1 1 g)‖ₑ ^ (1 / 2 : ℝ) := by
  rw [enorm_cubeForm_D1_zero μ g hm hC hb, enorm_cubeForm_D1_one μ g hm hC hb,
    cubeForm_faces μ g hm hC hb]
  have hA := (A_measurable g hm μ).enorm
  have hB := (B_measurable g hm μ).enorm
  calc ‖∫ w, A μ g w * B μ g w ∂(μ.prod μ)‖ₑ
      ≤ ∫⁻ w, ‖A μ g w * B μ g w‖ₑ ∂(μ.prod μ) := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ w, ((fun w => ‖A μ g w‖ₑ) * fun w => ‖B μ g w‖ₑ) w ∂(μ.prod μ) :=
        lintegral_congr fun w => enorm_mul _ _
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
        hA.aemeasurable hB.aemeasurable

end double

/-! ### The other two directions, by permuting `h₁, h₂, h₃` -/

/-- Exchange the first two cube coordinates. -/
def swap12 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j k => g j i k

/-- Exchange the first and third cube coordinates. -/
def swap13 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j k => g k j i

/-- Faces in the second and third directions. -/
def D2 (b : Fin 2) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i _ k => g i b k

def D3 (c : Fin 2) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j _ => g i j c

theorem cubeTerm_swap12 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x h₁ h₂ h₃ : G) :
    cubeTerm (swap12 g) (x, h₂, h₁, h₃) = cubeTerm g (x, h₁, h₂, h₃) := by
  show FA (swap12 g) x h₂ h₁ h₃ * FB (swap12 g) x h₂ h₁ h₃ =
    FA g x h₁ h₂ h₃ * FB g x h₁ h₂ h₃
  simp only [FA, FB, swap12]
  have e : x + h₂ + h₁ = x + h₁ + h₂ := add_right_comm _ _ _
  rw [e]
  ring

theorem cubeTerm_swap13 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x h₁ h₂ h₃ : G) :
    cubeTerm (swap13 g) (x, h₃, h₂, h₁) = cubeTerm g (x, h₁, h₂, h₃) := by
  show FA (swap13 g) x h₃ h₂ h₁ * FB (swap13 g) x h₃ h₂ h₁ =
    FA g x h₁ h₂ h₃ * FB g x h₁ h₂ h₃
  simp only [FA, FB, swap13]
  have e4 : x + h₃ + h₂ + h₁ = x + h₁ + h₂ + h₃ := by abel
  have e1 : x + h₃ + h₂ = x + h₂ + h₃ := add_right_comm _ _ _
  have e2 : x + h₃ + h₁ = x + h₁ + h₃ := add_right_comm _ _ _
  have e3 : x + h₂ + h₁ = x + h₁ + h₂ := add_right_comm _ _ _
  rw [e4, e1, e2, e3]
  ring

/-- `(x, h₁, h₂, h₃) ↦ (x, h₂, h₁, h₃)`. -/
def sig12 : G × G × G × G ≃ᵐ G × G × G × G where
  toFun z := (z.1, z.2.2.1, z.2.1, z.2.2.2)
  invFun z := (z.1, z.2.2.1, z.2.1, z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    exact (show Measurable fun z : G × G × G × G => (z.1, z.2.2.1, z.2.1, z.2.2.2) by fun_prop)
  measurable_invFun := by
    exact (show Measurable fun z : G × G × G × G => (z.1, z.2.2.1, z.2.1, z.2.2.2) by fun_prop)

/-- `(x, h₁, h₂, h₃) ↦ (x, h₃, h₂, h₁)`. -/
def sig13 : G × G × G × G ≃ᵐ G × G × G × G where
  toFun z := (z.1, z.2.2.2, z.2.2.1, z.2.1)
  invFun z := (z.1, z.2.2.2, z.2.2.1, z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    exact (show Measurable fun z : G × G × G × G => (z.1, z.2.2.2, z.2.2.1, z.2.1) by fun_prop)
  measurable_invFun := by
    exact (show Measurable fun z : G × G × G × G => (z.1, z.2.2.2, z.2.2.1, z.2.1) by fun_prop)

section perm

variable (ν : Measure G) [SFinite ν]

theorem tau12_measurePreserving :
    MeasurePreserving (fun p : G × G × G => (p.2.1, p.1, p.2.2)) (ν.prod (ν.prod ν))
      (ν.prod (ν.prod ν)) := by
  have h := (measurePreserving_prodAssoc ν ν ν).comp
    (((Measure.measurePreserving_swap (μ := ν) (ν := ν)).prod (MeasurePreserving.id ν)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc ν ν ν)))
  exact h

theorem s23_measurePreserving :
    MeasurePreserving (fun p : G × G × G => (p.1, p.2.2, p.2.1)) (ν.prod (ν.prod ν))
      (ν.prod (ν.prod ν)) := by
  have h := (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := ν) (ν := ν))
  exact h

theorem tau13_measurePreserving :
    MeasurePreserving (fun p : G × G × G => (p.2.2, p.2.1, p.1)) (ν.prod (ν.prod ν))
      (ν.prod (ν.prod ν)) := by
  have h := (s23_measurePreserving ν).comp
    ((tau12_measurePreserving ν).comp (s23_measurePreserving ν))
  exact h

theorem sig12_measurePreserving :
    MeasurePreserving (sig12 (G := G)) (ν.prod (ν.prod (ν.prod ν)))
      (ν.prod (ν.prod (ν.prod ν))) := by
  have h := (MeasurePreserving.id ν).prod (tau12_measurePreserving ν)
  exact h

theorem sig13_measurePreserving :
    MeasurePreserving (sig13 (G := G)) (ν.prod (ν.prod (ν.prod ν)))
      (ν.prod (ν.prod (ν.prod ν))) := by
  have h := (MeasurePreserving.id ν).prod (tau13_measurePreserving ν)
  exact h

theorem cubeForm_swap12 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) :
    cubeForm ν (swap12 g) = cubeForm ν g := by
  unfold cubeForm
  rw [← (sig12_measurePreserving ν).integral_comp' (cubeTerm (swap12 g))]
  exact integral_congr_ae (ae_of_all _ fun z => cubeTerm_swap12 g z.1 z.2.1 z.2.2.1 z.2.2.2)

theorem cubeForm_swap13 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) :
    cubeForm ν (swap13 g) = cubeForm ν g := by
  unfold cubeForm
  rw [← (sig13_measurePreserving ν).integral_comp' (cubeTerm (swap13 g))]
  exact integral_congr_ae (ae_of_all _ fun z => cubeTerm_swap13 g z.1 z.2.1 z.2.2.1 z.2.2.2)

end perm

section steps

variable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hm : ∀ i j k, Measurable (g i j k)) {C : ℝ}
  (hC : 0 ≤ C) (hb : ∀ i j k x, ‖g i j k x‖ ≤ C)
include hm hC hb

/-- **One Cauchy–Schwarz step in the second direction.** -/
theorem cs_dir2 :
    ‖cubeForm μ g‖ₑ ≤
      ‖cubeForm μ (D2 0 g)‖ₑ ^ (1 / 2 : ℝ) * ‖cubeForm μ (D2 1 g)‖ₑ ^ (1 / 2 : ℝ) := by
  have h := cs_dir1 μ (swap12 g) (fun i j k => hm j i k) hC (fun i j k => hb j i k)
  have e0 : cubeForm μ (D1 0 (swap12 g)) = cubeForm μ (D2 0 g) := cubeForm_swap12 μ (D2 0 g)
  have e1 : cubeForm μ (D1 1 (swap12 g)) = cubeForm μ (D2 1 g) := cubeForm_swap12 μ (D2 1 g)
  rw [cubeForm_swap12 μ g, e0, e1] at h
  exact h

/-- **One Cauchy–Schwarz step in the third direction.** -/
theorem cs_dir3 :
    ‖cubeForm μ g‖ₑ ≤
      ‖cubeForm μ (D3 0 g)‖ₑ ^ (1 / 2 : ℝ) * ‖cubeForm μ (D3 1 g)‖ₑ ^ (1 / 2 : ℝ) := by
  have h := cs_dir1 μ (swap13 g) (fun i j k => hm k j i) hC (fun i j k => hb k j i)
  have e0 : cubeForm μ (D1 0 (swap13 g)) = cubeForm μ (D3 0 g) := cubeForm_swap13 μ (D3 0 g)
  have e1 : cubeForm μ (D1 1 (swap13 g)) = cubeForm μ (D3 1 g) := cubeForm_swap13 μ (D3 1 g)
  rw [cubeForm_swap13 μ g, e0, e1] at h
  exact h

end steps

/-! ### Iterating -/

theorem half_step {x y z : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (h : x ≤ y ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ)) : x ^ r ≤ y ^ (r / 2) * z ^ (r / 2) := by
  have e : r / 2 = 1 / 2 * r := by ring
  rw [e, ENNReal.rpow_mul, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hr]
  exact ENNReal.rpow_le_rpow h hr

/-- **Lemma 4.8, cube Cauchy–Schwarz** (p. 23): for bounded measurable vertex functions,
`|Λ(g)| ≤ ∏_ω ‖g_ω‖_U`, where `‖f‖_U = |gowers8 μ f|^{1/8}`. -/
theorem gowers_cauchy_schwarz (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ)
    (hm : ∀ i j k, Measurable (g i j k)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i j k x, ‖g i j k x‖ ≤ C) :
    ‖cubeForm μ g‖ₑ ≤ ∏ a, ∏ b, ∏ c, ‖gowers8 μ (g a b c)‖ₑ ^ ((1 : ℝ) / 8) := by
  have c1 := cs_dir1 μ g hm hC hb
  have c2 : ∀ a : Fin 2, ‖cubeForm μ (D1 a g)‖ₑ ^ (1 / 2 : ℝ) ≤
      ‖cubeForm μ (D2 0 (D1 a g))‖ₑ ^ (1 / 2 / 2 : ℝ) *
        ‖cubeForm μ (D2 1 (D1 a g))‖ₑ ^ (1 / 2 / 2 : ℝ) := fun a =>
    half_step (by norm_num)
      (cs_dir2 μ (D1 a g) (fun _ j k => hm a j k) hC (fun _ j k => hb a j k))
  have c3 : ∀ a b : Fin 2, ‖cubeForm μ (D2 b (D1 a g))‖ₑ ^ (1 / 2 / 2 : ℝ) ≤
      ‖gowers8 μ (g a b 0)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) *
        ‖gowers8 μ (g a b 1)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) := fun a b =>
    half_step (by norm_num)
      (cs_dir3 μ (D2 b (D1 a g)) (fun _ _ k => hm a b k) hC (fun _ _ k => hb a b k))
  have e8 : ((1 : ℝ) / 8) = 1 / 2 / 2 / 2 := by norm_num
  rw [e8]
  calc ‖cubeForm μ g‖ₑ
      ≤ ‖cubeForm μ (D1 0 g)‖ₑ ^ (1 / 2 : ℝ) * ‖cubeForm μ (D1 1 g)‖ₑ ^ (1 / 2 : ℝ) := c1
    _ ≤ (‖cubeForm μ (D2 0 (D1 0 g))‖ₑ ^ (1 / 2 / 2 : ℝ) *
          ‖cubeForm μ (D2 1 (D1 0 g))‖ₑ ^ (1 / 2 / 2 : ℝ)) *
        (‖cubeForm μ (D2 0 (D1 1 g))‖ₑ ^ (1 / 2 / 2 : ℝ) *
          ‖cubeForm μ (D2 1 (D1 1 g))‖ₑ ^ (1 / 2 / 2 : ℝ)) := mul_le_mul' (c2 0) (c2 1)
    _ ≤ ((‖gowers8 μ (g 0 0 0)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) *
            ‖gowers8 μ (g 0 0 1)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ)) *
          (‖gowers8 μ (g 0 1 0)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) *
            ‖gowers8 μ (g 0 1 1)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ))) *
        ((‖gowers8 μ (g 1 0 0)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) *
            ‖gowers8 μ (g 1 0 1)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ)) *
          (‖gowers8 μ (g 1 1 0)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) *
            ‖gowers8 μ (g 1 1 1)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ))) :=
        mul_le_mul' (mul_le_mul' (c3 0 0) (c3 0 1)) (mul_le_mul' (c3 1 0) (c3 1 1))
    _ = ∏ a, ∏ b, ∏ c, ‖gowers8 μ (g a b c)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) := by
        first
        | (simp only [Fin.prod_univ_two]; done)
        | (simp only [Fin.prod_univ_two]; ring)

/-- **Lemma 4.8, nonnegativity**: `‖f‖_U⁸ = ∫ |A|²` is a nonnegative real number. -/
theorem gowers8_eq_integral (f : G → ℂ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) :
    gowers8 μ f = ((∫ w, ‖A μ (fun _ _ _ => f) w‖ ^ 2 ∂(μ.prod μ) : ℝ) : ℂ) :=
  cubeForm_D1_zero μ (fun _ _ _ => f) (fun _ _ _ => hf) hC (fun _ _ _ => hb)

theorem gowers8_nonneg (f : G → ℂ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) :
    ∃ r : ℝ, 0 ≤ r ∧ gowers8 μ f = r :=
  ⟨∫ w, ‖A μ (fun _ _ _ => f) w‖ ^ 2 ∂(μ.prod μ), integral_nonneg fun w => sq_nonneg _,
    gowers8_eq_integral μ f hf hC hb⟩

end

/-- **Lemma 4.8 on `T₁₆`**: cube Cauchy–Schwarz for bounded measurable functions on the circle
with its probability Haar measure. -/
theorem gowers_cauchy_schwarz_circle [Fact ((0 : ℝ) < 16)]
    [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
    [MeasurableSub₂ (AddCircle (16 : ℝ))]
    (g : Fin 2 → Fin 2 → Fin 2 → AddCircle (16 : ℝ) → ℂ) (hm : ∀ i j k, Measurable (g i j k))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i j k x, ‖g i j k x‖ ≤ C) :
    ‖cubeForm AddCircle.haarAddCircle g‖ₑ ≤
      ∏ a, ∏ b, ∏ c, ‖gowers8 AddCircle.haarAddCircle (g a b c)‖ₑ ^ ((1 : ℝ) / 8) :=
  gowers_cauchy_schwarz _ g hm hC hb

end TrilinearHilbert.Manuscript.Cube

/-!
# Lemma 4.8 of the manuscript (p. 23): `‖·‖_U` is a seminorm

With `‖f‖_U = |Λ(f, …, f)|^{1/8}` (`unorm`), for bounded measurable functions on `G`
(finite, translation-invariant `μ`; the paper's `T₁₆`):

* `cubeTerm_eq_prod` — the integrand as a product over the eight vertices `ω ∈ {0,1}³`,
  with conjugation `cj ω` on the vertices of odd weight.
* `cubeTerm_sum`, `gowers8_add_expand` — expanding the cube of `f₀ + f₁` into the `2⁸` mixed
  cube forms.
* `unorm_add` — **the triangle inequality**, by the paper's argument: apply cube Cauchy–Schwarz
  (`gowers_cauchy_schwarz`) to each mixed term and sum, `∑_t ∏_ω ‖f_{t(ω)}‖_U = (‖f₀‖_U + ‖f₁‖_U)⁸`.
* `unorm_const_mul` — homogeneity `‖c f‖_U = |c| ‖f‖_U`.
* `gowers8_nonneg` (previous part) — nonnegativity.
-/

namespace TrilinearHilbert.Manuscript.Cube

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G]

/-- The cube seminorm `‖f‖_U = |‖f‖_U⁸|^{1/8}`. -/
def unorm (μ : Measure G) (f : G → ℂ) : ℝ≥0∞ := ‖gowers8 μ f‖ₑ ^ ((1 : ℝ) / 8)

/-- The vertex `x + ω · h`. -/
def vtx (ω : Fin 2 × Fin 2 × Fin 2) (z : G × G × G × G) : G :=
  z.1 + (ω.1 : ℕ) • z.2.1 + (ω.2.1 : ℕ) • z.2.2.1 + (ω.2.2 : ℕ) • z.2.2.2

/-- Conjugation `C^{|ω|}`. -/
def cj (ω : Fin 2 × Fin 2 × Fin 2) (u : ℂ) : ℂ :=
  (⇑(starRingEnd ℂ))^[((ω.1 : ℕ) + (ω.2.1 : ℕ) + (ω.2.2 : ℕ)) % 2] u

theorem iterate_conj_add (n : ℕ) (u v : ℂ) :
    (⇑(starRingEnd ℂ))^[n] (u + v) = (⇑(starRingEnd ℂ))^[n] u + (⇑(starRingEnd ℂ))^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add]

theorem cj_add (ω : Fin 2 × Fin 2 × Fin 2) (u v : ℂ) : cj ω (u + v) = cj ω u + cj ω v :=
  iterate_conj_add _ u v

/-- **The integrand as a product over the eight vertices.** -/
theorem cubeTerm_eq_prod (h : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) :
    cubeTerm h (x, a, b, c) =
      ∏ ω : Fin 2 × Fin 2 × Fin 2, cj ω (h ω.1 ω.2.1 ω.2.2 (vtx ω (x, a, b, c))) := by
  simp only [Fintype.prod_prod_type, Fin.prod_univ_two, cj, vtx, Fin.val_zero, Fin.val_one,
    zero_nsmul, one_nsmul, add_zero, Nat.reduceAdd, Nat.reduceMod, Function.iterate_zero,
    Function.iterate_one, id_eq, cubeTerm, FA, FB]
  ring

/-- Choose `f_{t(ω)}` at the vertex `ω`. -/
def sel (F : Fin 2 → G → ℂ) (t : Fin 2 × Fin 2 × Fin 2 → Fin 2) :
    Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j k => F (t (i, j, k))

/-- **Expanding the cube of `f₀ + f₁`** (pointwise). -/
theorem cubeTerm_sum (F : Fin 2 → G → ℂ) (x a b c : G) :
    cubeTerm (fun _ _ _ => F 0 + F 1) (x, a, b, c) =
      ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2, cubeTerm (sel F t) (x, a, b, c) :=
  calc cubeTerm (fun _ _ _ => F 0 + F 1) (x, a, b, c)
      = ∏ ω : Fin 2 × Fin 2 × Fin 2, cj ω ((F 0 + F 1) (vtx ω (x, a, b, c))) :=
        cubeTerm_eq_prod _ x a b c
    _ = ∏ ω : Fin 2 × Fin 2 × Fin 2, ∑ j : Fin 2, cj ω (F j (vtx ω (x, a, b, c))) :=
        Finset.prod_congr rfl fun ω _ => by rw [Pi.add_apply, cj_add, Fin.sum_univ_two]
    _ = ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2,
          ∏ ω : Fin 2 × Fin 2 × Fin 2, cj ω (F (t ω) (vtx ω (x, a, b, c))) :=
        Fintype.prod_sum _
    _ = ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2, cubeTerm (sel F t) (x, a, b, c) :=
        Finset.sum_congr rfl fun t _ => (cubeTerm_eq_prod (sel F t) x a b c).symm

theorem cubeTerm_bound (h : Fin 2 → Fin 2 → Fin 2 → G → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i j k x, ‖h i j k x‖ ≤ C) (z : G × G × G × G) :
    ‖cubeTerm h z‖ ≤ C ^ 4 * C ^ 4 := by
  show ‖FA h z.1 z.2.1 z.2.2.1 z.2.2.2 * FB h z.1 z.2.1 z.2.2.1 z.2.2.2‖ ≤ C ^ 4 * C ^ 4
  rw [norm_mul]
  exact mul_le_mul
    (norm4_le hC (hb _ _ _ _) (norm_conj_le (hb _ _ _ _)) (norm_conj_le (hb _ _ _ _))
      (norm_conj_le (hb _ _ _ _)))
    (norm4_le hC (hb _ _ _ _) (hb _ _ _ _) (hb _ _ _ _) (norm_conj_le (hb _ _ _ _)))
    (norm_nonneg _) (pow_nonneg hC 4)

/-- **Homogeneity of the integrand**: `Λ(c f) = |c|⁸ Λ(f)` pointwise. -/
theorem cubeTerm_const_mul (c : ℂ) (f : G → ℂ) (x a b d : G) :
    cubeTerm (fun _ _ _ y => c * f y) (x, a, b, d) =
      ((‖c‖ ^ 8 : ℝ) : ℂ) * cubeTerm (fun _ _ _ => f) (x, a, b, d) := by
  have hc : ((‖c‖ ^ 8 : ℝ) : ℂ) = (c * conj c) ^ 4 := by
    rw [Complex.mul_conj']
    push_cast
    ring
  simp only [cubeTerm, FA, FB, map_mul]
  rw [hc]
  ring

variable (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]

theorem gowers8_const_mul (c : ℂ) (f : G → ℂ) :
    gowers8 μ (fun y => c * f y) = ((‖c‖ ^ 8 : ℝ) : ℂ) * gowers8 μ f := by
  unfold gowers8 cubeForm
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  obtain ⟨x, a, b, d⟩ := z
  exact cubeTerm_const_mul c f x a b d

/-- **Homogeneity**: `‖c f‖_U = |c| ‖f‖_U`. -/
theorem unorm_const_mul (c : ℂ) (f : G → ℂ) :
    unorm μ (fun y => c * f y) = ‖c‖ₑ * unorm μ f := by
  unfold unorm
  have e : ‖((‖c‖ ^ 8 : ℝ) : ℂ)‖ₑ = ‖c‖ₑ ^ 8 := by
    rw [← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖c‖ ^ 8),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [gowers8_const_mul, enorm_mul, e,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  congr 1
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Expanding the cube of `f₀ + f₁`** into the `2⁸` mixed cube forms. -/
theorem gowers8_add_expand (F : Fin 2 → G → ℂ) (hm : ∀ j, Measurable (F j)) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ j x, ‖F j x‖ ≤ C) :
    gowers8 μ (F 0 + F 1) = ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2, cubeForm μ (sel F t) := by
  have hint : ∀ t ∈ (univ : Finset (Fin 2 × Fin 2 × Fin 2 → Fin 2)),
      Integrable (cubeTerm (sel F t)) (μ.prod (μ.prod (μ.prod μ))) := fun t _ =>
    Integrable.of_bound
      (cubeTerm_measurable (sel F t) fun i j k => hm _).aestronglyMeasurable (C ^ 4 * C ^ 4)
      (ae_of_all _ fun z => cubeTerm_bound (sel F t) hC (fun i j k => hb _) z)
  unfold gowers8 cubeForm
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  obtain ⟨x, a, b, c⟩ := z
  exact cubeTerm_sum F x a b c

/-- **Lemma 4.8, the triangle inequality**: `‖f₀ + f₁‖_U ≤ ‖f₀‖_U + ‖f₁‖_U`. -/
theorem unorm_add (F : Fin 2 → G → ℂ) (hm : ∀ j, Measurable (F j)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j x, ‖F j x‖ ≤ C) :
    unorm μ (F 0 + F 1) ≤ unorm μ (F 0) + unorm μ (F 1) := by
  have key : ‖gowers8 μ (F 0 + F 1)‖ₑ ≤ (unorm μ (F 0) + unorm μ (F 1)) ^ 8 := by
    rw [gowers8_add_expand μ F hm hC hb]
    calc ‖∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2, cubeForm μ (sel F t)‖ₑ
        ≤ ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2, ‖cubeForm μ (sel F t)‖ₑ := enorm_sum_le _ _
      _ ≤ ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2,
            ∏ ω : Fin 2 × Fin 2 × Fin 2, unorm μ (F (t ω)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          refine (gowers_cauchy_schwarz μ (sel F t) (fun i j k => hm _) hC
            (fun i j k => hb _)).trans (le_of_eq ?_)
          simp only [Fintype.prod_prod_type]
          rfl
      _ = ∏ ω : Fin 2 × Fin 2 × Fin 2, ∑ j : Fin 2, unorm μ (F j) :=
          (Fintype.prod_sum fun (_ : Fin 2 × Fin 2 × Fin 2) (j : Fin 2) => unorm μ (F j)).symm
      _ = (unorm μ (F 0) + unorm μ (F 1)) ^ 8 := by
          rw [Finset.prod_const, Fin.sum_univ_two]
          norm_num [Finset.card_univ, Fintype.card_prod]
  calc unorm μ (F 0 + F 1)
      ≤ ((unorm μ (F 0) + unorm μ (F 1)) ^ 8) ^ ((1 : ℝ) / 8) :=
        ENNReal.rpow_le_rpow key (by norm_num)
    _ = unorm μ (F 0) + unorm μ (F 1) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- The triangle inequality for two named functions. -/
theorem unorm_add' (f g : G → ℂ) (hf : Measurable f) (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hfb : ∀ x, ‖f x‖ ≤ C) (hgb : ∀ x, ‖g x‖ ≤ C) :
    unorm μ (f + g) ≤ unorm μ f + unorm μ g :=
  unorm_add μ ![f, g] (fun j => by fin_cases j <;> assumption) hC
    (fun j => by fin_cases j <;> assumption)

end

end TrilinearHilbert.Manuscript.Cube

/-!
# Lemma 4.8, last clause (p. 22): `‖g‖_U ≤ C ‖g‖_{2,[0,1)}` for supported functions

The paper (p. 22) defines `‖g‖_U` for `g` on `[0,1)` by extending `g` by zero to the circle
`T₁₆ = ℝ/16ℤ` with its probability Haar measure.  Here the extension is
`ext16 g = AddCircle.liftIoc 16 0 g`, which agrees with `g` on `(0, 16]`; for `g` vanishing off
`[0,1)` this is the extension by zero (up to the null point `16 ≡ 0`).

* `unorm_le_eLpNorm` — `‖f‖_U ≤ ‖f‖_{L²(μ)}` (from `gowers_le_L2`).
* `eLpNorm_ext16_le` — `‖ext16 g‖_{L²(T₁₆)} ≤ ‖g‖_{L²[0,1)}`: the circle measure is
  `volume / 16`, and `volume` on the circle is Lebesgue measure on `(0,16]`.
* `unorm_ext16_le` — **the last clause of Lemma 4.8**, with `C = 1`.

The measurability of `ext16 g` is taken as a hypothesis.
-/

namespace TrilinearHilbert.Manuscript.Cube

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- `‖f‖_U ≤ ‖f‖₂`. -/
theorem unorm_le_eLpNorm {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    [MeasurableNeg G] [MeasurableSub₂ G] (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] (f : G → ℂ) (hf : Measurable f) :
    unorm μ f ≤ eLpNorm f 2 μ := by
  have h := gowers_le_L2 μ f hf
  calc unorm μ f ≤ (eLpNorm f 2 μ ^ 8) ^ ((1 : ℝ) / 8) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = eLpNorm f 2 μ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

variable [Fact ((0 : ℝ) < 16)]

/-- The extension of a function on `ℝ` to `T₁₆` through its values on `(0, 16]`. -/
def ext16 (g : ℝ → ℂ) : AddCircle (16 : ℝ) → ℂ := AddCircle.liftIoc 16 0 g

theorem eLpNorm_ext16_le (g : ℝ → ℂ) (hg : Measurable g) (hext : Measurable (ext16 g))
    (hsupp : ∀ x, x ∉ Ico (0 : ℝ) 1 → g x = 0) :
    eLpNorm (ext16 g) 2 AddCircle.haarAddCircle ≤ eLpNorm g 2 (volume.restrict (Ico 0 1)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hext.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hF : Measurable fun y => ‖ext16 g y‖ₑ ^ (2 : ℝ) := hext.enorm.pow_const _
  have hsub : (Function.support fun x => ‖g x‖ₑ ^ (2 : ℝ)) ⊆ Ico 0 1 := by
    intro x hx
    by_contra h
    refine (Function.mem_support.mp hx) ?_
    show ‖g x‖ₑ ^ (2 : ℝ) = 0
    rw [hsupp x h]
    simp
  calc ∫⁻ y, ‖ext16 g y‖ₑ ^ (2 : ℝ) ∂AddCircle.haarAddCircle
      ≤ ENNReal.ofReal 16 * ∫⁻ y, ‖ext16 g y‖ₑ ^ (2 : ℝ) ∂AddCircle.haarAddCircle :=
        le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (by norm_num))
    _ = ∫⁻ y, ‖ext16 g y‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ x in Ioc (0 : ℝ) (0 + 16), ‖ext16 g (x : AddCircle (16 : ℝ))‖ₑ ^ (2 : ℝ) :=
        ((AddCircle.measurePreserving_mk 16 0).lintegral_comp hF).symm
    _ = ∫⁻ x in Ioc (0 : ℝ) (0 + 16), ‖g x‖ₑ ^ (2 : ℝ) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        show ‖AddCircle.liftIoc 16 0 g (x : AddCircle (16 : ℝ))‖ₑ ^ (2 : ℝ) = ‖g x‖ₑ ^ (2 : ℝ)
        rw [AddCircle.liftIoc_coe_apply hx]
    _ ≤ ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in Ico 0 1, ‖g x‖ₑ ^ (2 : ℝ) := (setLIntegral_eq_of_support_subset hsub).symm

/-- **Lemma 4.8, last clause**: for `g` supported in `[0,1)`, `‖g‖_U ≤ ‖g‖_{2,[0,1)}`. -/
theorem unorm_ext16_le [MeasurableAdd₂ (AddCircle (16 : ℝ))]
    [MeasurableNeg (AddCircle (16 : ℝ))] [MeasurableSub₂ (AddCircle (16 : ℝ))]
    [(AddCircle.haarAddCircle (T := (16 : ℝ))).IsNegInvariant]
    (g : ℝ → ℂ) (hg : Measurable g) (hext : Measurable (ext16 g))
    (hsupp : ∀ x, x ∉ Ico (0 : ℝ) 1 → g x = 0) :
    unorm AddCircle.haarAddCircle (ext16 g) ≤ eLpNorm g 2 (volume.restrict (Ico 0 1)) :=
  (unorm_le_eLpNorm _ _ hext).trans (eLpNorm_ext16_le g hg hext hsupp)

end

end TrilinearHilbert.Manuscript.Cube

/-!
# Lemma 4.8 on all of `L²`: continuity, a.e. invariance, seminorm

The previous parts prove the seminorm property of `‖·‖_U` for bounded functions. Lemma 4.10
works in `L²(I)`, so this part extends it by approximation, as the paper does for continuity
("first for bounded functions and then for all `L²` functions by truncation"):

* `gowers8_L2_lipschitz` — `|‖g‖_U⁸ − ‖f‖_U⁸| ≤ 8 ‖g − f‖₂ M⁷` when `‖f‖₂, ‖g‖₂ ≤ M`
  (eight one-vertex replacements, `cube_lipschitz`);
* `gowers8_congr_ae` — `‖·‖_U` depends only on the a.e. class;
* `tendsto_trunc` — truncations `f·1{|f| ≤ n}` converge to `f` in `L²`;
* `unorm_tendsto` — `‖·‖_U` is continuous along `L²`-convergent bounded sequences;
* `unorm_add_L2` — **the triangle inequality for all `L²` functions**;
* `NU`, `N1` — `‖·‖_U` and the `L¹` norm as `Seminorm ℝ (Lp ℂ 2 μ)`, with `N1 ≤ ‖·‖₂`.

These are the seminorms used in the abstract Lemma 4.10 (`Decomposition.decomposition`), with
`E = Lp ℂ 2 μ` and Mathlib's real inner product `⟪f, g⟫ = ∫ Re (conj (f x) · g x)`.
-/

namespace TrilinearHilbert.Manuscript.Cube

open MeasureTheory Finset Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G]

/-! ### Replacing the vertices one at a time -/

/-- The position of a vertex in the order `000, 001, …, 111`. -/
def idx (i j k : Fin 2) : ℕ := 4 * (i : ℕ) + 2 * (j : ℕ) + (k : ℕ)

/-- The vertex in position `n`. -/
def vert (n : ℕ) : Fin 2 × Fin 2 × Fin 2 :=
  (⟨n / 4 % 2, by omega⟩, ⟨n / 2 % 2, by omega⟩, ⟨n % 2, by omega⟩)

theorem vert_iff {n : ℕ} (hn : n < 8) (i j k : Fin 2) : (i, j, k) = vert n ↔ idx i j k = n := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  constructor
  · intro h
    simp only [vert, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] at h
    obtain ⟨h1, h2, h3⟩ := h
    unfold idx
    omega
  · intro h
    unfold idx at h
    simp only [vert, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
    exact ⟨by omega, by omega, by omega⟩

/-- `g` on the first `n` vertices, `f` on the others. -/
def stage (f g : G → ℂ) (n : ℕ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j k => if idx i j k < n then g else f

theorem stage_zero (f g : G → ℂ) : stage f g 0 = fun _ _ _ => f := by
  funext i j k
  simp [stage]

theorem stage_eight (f g : G → ℂ) : stage f g 8 = fun _ _ _ => g := by
  funext i j k
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have h : idx i j k < 8 := by unfold idx; omega
  simp only [stage, if_pos h]

theorem stage_succ (f g : G → ℂ) {n : ℕ} (hn : n < 8) :
    stage f g (n + 1) = upd (stage f g n) (vert n) g := by
  funext i j k
  have hv := vert_iff hn i j k
  simp only [stage, upd]
  split_ifs <;>
    first
    | rfl
    | (exfalso; have := hv.1 ‹_›; omega)
    | (exfalso; have := mt hv.2 ‹_›; omega)

theorem stage_upd (f g : G → ℂ) {n : ℕ} (hn : n < 8) :
    stage f g n = upd (stage f g n) (vert n) f := by
  funext i j k
  have hv := vert_iff hn i j k
  simp only [stage, upd]
  split_ifs <;>
    first
    | rfl
    | (exfalso; have := hv.1 ‹_›; omega)
    | (exfalso; have := mt hv.2 ‹_›; omega)

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The product of the eight `L²` norms after replacing one vertex by `F`. -/
theorem prod_upd_le (G0 : Fin 2 → Fin 2 → Fin 2 → G → ℂ) {M : ℝ≥0∞}
    (hG0 : ∀ i j k, eLpNorm (G0 i j k) 2 μ ≤ M) (ω : Fin 2 × Fin 2 × Fin 2) (F : G → ℂ) :
    ∏ i, ∏ j, ∏ k, eLpNorm (upd G0 ω F i j k) 2 μ ≤ eLpNorm F 2 μ * M ^ 7 := by
  set P : Fin 2 × Fin 2 × Fin 2 → ℝ≥0∞ := fun x => eLpNorm (upd G0 ω F x.1 x.2.1 x.2.2) 2 μ
    with hP
  have e : ∏ x, P x = ∏ i, ∏ j, ∏ k, eLpNorm (upd G0 ω F i j k) 2 μ := by
    simp only [hP, Fintype.prod_prod_type]
  have hPω : P ω = eLpNorm F 2 μ := by
    simp only [hP, upd]
    split_ifs with h
    · rfl
    · exact absurd trivial h
  have hrest : ∀ x ∈ univ.erase ω, P x ≤ M := by
    intro x hx
    have hne : (x.1, x.2.1, x.2.2) ≠ ω := (Finset.mem_erase.1 hx).1
    simp only [hP, upd]
    split_ifs with h
    · exact absurd h hne
    · exact hG0 _ _ _
  have hcard : (univ.erase ω).card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ω), Finset.card_univ]
    simp
  rw [← e, ← Finset.mul_prod_erase univ P (Finset.mem_univ ω), hPω]
  refine mul_le_mul' le_rfl ?_
  calc ∏ x ∈ univ.erase ω, P x ≤ M ^ (univ.erase ω).card :=
        Finset.prod_le_pow_card _ _ _ hrest
    _ = M ^ 7 := by rw [hcard]

/-- One vertex replacement. -/
theorem step_bound (G0 : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hG0m : ∀ i j k, Measurable (G0 i j k))
    {M : ℝ≥0∞} (hM : M < ⊤) (hG0 : ∀ i j k, eLpNorm (G0 i j k) 2 μ ≤ M)
    (ω : Fin 2 × Fin 2 × Fin 2) {f g : G → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfM : eLpNorm f 2 μ ≤ M) (hgM : eLpNorm g 2 μ ≤ M) :
    ‖cubeForm μ (upd G0 ω g) - cubeForm μ (upd G0 ω f)‖ₑ ≤ eLpNorm (g - f) 2 μ * M ^ 7 :=
  (cube_lipschitz μ G0 hG0m (fun i j k => (hG0 i j k).trans_lt hM) ω hg hf (hgM.trans_lt hM)
    (hfM.trans_lt hM)).trans (prod_upd_le μ G0 hG0 ω (g - f))

/-- **Continuity of the cube form in `L²`.** -/
theorem gowers8_L2_lipschitz (f g : G → ℂ) (hf : Measurable f) (hg : Measurable g)
    {M : ℝ≥0∞} (hM : M < ⊤) (hfM : eLpNorm f 2 μ ≤ M) (hgM : eLpNorm g 2 μ ≤ M) :
    ‖gowers8 μ g - gowers8 μ f‖ₑ ≤ 8 * (eLpNorm (g - f) 2 μ * M ^ 7) := by
  have hsm : ∀ n i j k, Measurable (stage f g n i j k) := fun n i j k => by
    unfold stage
    split_ifs
    · exact hg
    · exact hf
  have hsM : ∀ n i j k, eLpNorm (stage f g n i j k) 2 μ ≤ M := fun n i j k => by
    unfold stage
    split_ifs
    · exact hgM
    · exact hfM
  show ‖cubeForm μ (fun _ _ _ => g) - cubeForm μ (fun _ _ _ => f)‖ₑ ≤ _
  rw [← stage_eight f g, ← stage_zero f g,
    ← Finset.sum_range_sub (fun n => cubeForm μ (stage f g n)) 8]
  refine (enorm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.range 8, ‖cubeForm μ (stage f g (n + 1)) - cubeForm μ (stage f g n)‖ₑ
      ≤ ∑ _n ∈ Finset.range 8, eLpNorm (g - f) 2 μ * M ^ 7 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn8 := Finset.mem_range.1 hn
        have h := step_bound μ (stage f g n) (hsm n) hM (hsM n) (vert n) hf hg hfM hgM
        rw [← stage_succ f g hn8, ← stage_upd f g hn8] at h
        exact h
    _ = 8 * (eLpNorm (g - f) 2 μ * M ^ 7) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        norm_num

/-- **`‖·‖_U` depends only on the a.e. class.** -/
theorem gowers8_congr_ae {f g : G → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfin : eLpNorm f 2 μ < ⊤) (hgin : eLpNorm g 2 μ < ⊤) (hfg : f =ᵐ[μ] g) :
    gowers8 μ f = gowers8 μ g := by
  have h := gowers8_L2_lipschitz μ f g hf hg (M := eLpNorm f 2 μ + eLpNorm g 2 μ)
    (ENNReal.add_lt_top.2 ⟨hfin, hgin⟩) le_self_add le_add_self
  have h0 : eLpNorm (g - f) 2 μ = 0 := by
    have hz : g - f =ᵐ[μ] 0 := hfg.mono fun x hx => by
      simp only [Pi.sub_apply, Pi.zero_apply, hx, sub_self]
    rw [eLpNorm_congr_ae hz, eLpNorm_zero]
  rw [h0, zero_mul, mul_zero] at h
  have h1 : ‖gowers8 μ g - gowers8 μ f‖ₑ = 0 := le_antisymm h zero_le
  rw [enorm_eq_zero, sub_eq_zero] at h1
  exact h1.symm

theorem unorm_congr_ae {f g : G → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfin : eLpNorm f 2 μ < ⊤) (hgin : eLpNorm g 2 μ < ⊤) (hfg : f =ᵐ[μ] g) :
    unorm μ f = unorm μ g := by
  unfold unorm
  rw [gowers8_congr_ae μ hf hg hfin hgin hfg]

/-! ### Truncation -/

/-- `f · 1{|f| ≤ n}`. -/
def trunc (n : ℕ) (f : G → ℂ) : G → ℂ := fun x => if ‖f x‖ ≤ n then f x else 0

theorem trunc_measurable {f : G → ℂ} (hf : Measurable f) (n : ℕ) : Measurable (trunc n f) :=
  Measurable.ite (measurableSet_le hf.norm measurable_const) hf measurable_const

theorem trunc_bound (f : G → ℂ) (n : ℕ) (x : G) : ‖trunc n f x‖ ≤ n := by
  unfold trunc
  split_ifs with h
  · exact h
  · simp

theorem trunc_norm_le (f : G → ℂ) (n : ℕ) (x : G) : ‖trunc n f x‖ ≤ ‖f x‖ := by
  unfold trunc
  split_ifs
  · exact le_rfl
  · simp

theorem eLpNorm_trunc_le {f : G → ℂ} (hf : Measurable f) (n : ℕ) :
    eLpNorm (trunc n f) 2 μ ≤ eLpNorm f 2 μ :=
  eLpNorm_mono (trunc_measurable hf n).aestronglyMeasurable (trunc_norm_le f n)

/-- **Truncations converge in `L²`.** -/
theorem tendsto_trunc {f : G → ℂ} (hf : Measurable f) (hfin : eLpNorm f 2 μ < ⊤) :
    Tendsto (fun n : ℕ => eLpNorm (f - trunc n f) 2 μ) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, Measurable (f - trunc n f) := fun n => hf.sub (trunc_measurable hf n)
  have e : ∀ n : ℕ, eLpNorm (f - trunc n f) 2 μ =
      (∫⁻ y, ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := fun n => eLp2 μ (hmeas n)
  have hint : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    intro htop
    have h := eLp2 μ hf
    unfold sq2 at h
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
    rw [h] at hfin
    exact lt_irrefl _ hfin
  have hlim : Tendsto (fun n : ℕ => ∫⁻ y, ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n y => ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun y => ‖f y‖ₑ ^ (2 : ℝ)) (fun n => (hmeas n).enorm.pow_const _)
      (fun n => ae_of_all _ fun y => by
        show ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ) ≤ ‖f y‖ₑ ^ (2 : ℝ)
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        simp only [Pi.sub_apply, trunc]
        split_ifs
        · simp
        · simp)
      hint
      (ae_of_all _ fun y => by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖f y‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hle : ‖f y‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
        show (0 : ℝ≥0∞) = ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ)
        simp only [Pi.sub_apply, trunc, if_pos hle, sub_self, enorm_zero]
        rw [ENNReal.zero_rpow_of_pos (by norm_num)])
    simpa using h
  rw [show (fun n : ℕ => eLpNorm (f - trunc n f) 2 μ) =
      fun n : ℕ => (∫⁻ y, ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) from funext e]
  have hc := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
  exact hc

/-- **`‖·‖_U` along `L²`-convergent sequences.** -/
theorem unorm_tendsto {F : ℕ → G → ℂ} {f : G → ℂ} (hFm : ∀ n, Measurable (F n))
    (hf : Measurable f) {M : ℝ≥0∞} (hM : M < ⊤) (hFM : ∀ n, eLpNorm (F n) 2 μ ≤ M)
    (hfM : eLpNorm f 2 μ ≤ M) (hconv : Tendsto (fun n => eLpNorm (F n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => unorm μ (F n)) atTop (𝓝 (unorm μ f)) := by
  have hb : ∀ n, ‖gowers8 μ (F n) - gowers8 μ f‖ₑ ≤ 8 * (eLpNorm (F n - f) 2 μ * M ^ 7) :=
    fun n => gowers8_L2_lipschitz μ f (F n) hf (hFm n) hM hfM (hFM n)
  have h0 : Tendsto (fun n => 8 * (eLpNorm (F n - f) 2 μ * M ^ 7)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const hconv (Or.inr (ENNReal.pow_ne_top (n := 7) hM.ne))
    rw [zero_mul] at h1
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (8 : ℝ≥0∞) ≠ ⊤))
    rw [mul_zero] at h2
    exact h2
  have hC : Tendsto (fun n => gowers8 μ (F n)) atTop (𝓝 (gowers8 μ f)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => zero_le) (fun n => ?_)
    rw [edist_eq_enorm_sub]
    exact hb n
  have hE : Tendsto (fun n => ‖gowers8 μ (F n)‖ₑ) atTop (𝓝 ‖gowers8 μ f‖ₑ) :=
    (continuous_enorm.tendsto _).comp hC
  exact ((ENNReal.continuous_rpow_const (y := (1 : ℝ) / 8)).tendsto _).comp hE

/-- **The triangle inequality for `‖·‖_U` on all of `L²`.** -/
theorem unorm_add_L2 {f g : G → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfin : eLpNorm f 2 μ < ⊤) (hgin : eLpNorm g 2 μ < ⊤) :
    unorm μ (f + g) ≤ unorm μ f + unorm μ g := by
  have hc1 : Tendsto (fun n : ℕ => eLpNorm (trunc n f - f) 2 μ) atTop (𝓝 0) :=
    (tendsto_trunc μ hf hfin).congr fun n => eLpNorm_sub_comm _ _ _ _
  have hc2 : Tendsto (fun n : ℕ => eLpNorm (trunc n g - g) 2 μ) atTop (𝓝 0) :=
    (tendsto_trunc μ hg hgin).congr fun n => eLpNorm_sub_comm _ _ _ _
  have hT1 := unorm_tendsto μ (F := fun n => trunc n f) (fun n => trunc_measurable hf n) hf
    hfin (fun n => eLpNorm_trunc_le μ hf n) le_rfl hc1
  have hT2 := unorm_tendsto μ (F := fun n => trunc n g) (fun n => trunc_measurable hg n) hg
    hgin (fun n => eLpNorm_trunc_le μ hg n) le_rfl hc2
  have hMs : eLpNorm f 2 μ + eLpNorm g 2 μ < ⊤ := ENNReal.add_lt_top.2 ⟨hfin, hgin⟩
  have hc3 : Tendsto (fun n : ℕ => eLpNorm ((trunc n f + trunc n g) - (f + g)) 2 μ) atTop
      (𝓝 0) := by
    have hsum := hc1.add hc2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => zero_le) (fun n => ?_)
    have e : (trunc n f + trunc n g) - (f + g) = (trunc n f - f) + (trunc n g - g) := by
      abel
    rw [e]
    exact eLpNorm_add_le one_le_two
  have hT3 := unorm_tendsto μ (F := fun n => trunc n f + trunc n g)
    (fun n => (trunc_measurable hf n).add (trunc_measurable hg n)) (hf.add hg) hMs
    (fun n => (eLpNorm_add_le one_le_two).trans
      (add_le_add (eLpNorm_trunc_le μ hf n) (eLpNorm_trunc_le μ hg n)))
    (eLpNorm_add_le one_le_two) hc3
  refine le_of_tendsto_of_tendsto' hT3 (hT1.add hT2) fun n => ?_
  exact unorm_add' μ (trunc n f) (trunc n g) (trunc_measurable hf n) (trunc_measurable hg n)
    (Nat.cast_nonneg n) (trunc_bound f n) (trunc_bound g n)

theorem unorm_lt_top {f : G → ℂ} (hf : Measurable f) (hfin : eLpNorm f 2 μ < ⊤) :
    unorm μ f < ⊤ :=
  (unorm_le_eLpNorm μ f hf).trans_lt hfin

/-! ### The two seminorms on `L²` -/

theorem lp_measurable (F : Lp ℂ 2 μ) : Measurable (F : G → ℂ) :=
  (Lp.stronglyMeasurable F).measurable

/-- `‖·‖_U` on `L²`. -/
def NU : Seminorm ℝ (Lp ℂ 2 μ) :=
  Seminorm.of (fun F => (unorm μ (F : G → ℂ)).toReal)
    (fun F H => by
      have hF := lp_measurable μ F
      have hH := lp_measurable μ H
      have hFH := lp_measurable μ (F + H)
      have hsum : eLpNorm ((F : G → ℂ) + (H : G → ℂ)) 2 μ < ⊤ :=
        (eLpNorm_add_le one_le_two).trans_lt
          (ENNReal.add_lt_top.2 ⟨Lp.eLpNorm_lt_top F, Lp.eLpNorm_lt_top H⟩)
      have e : unorm μ ((F + H : Lp ℂ 2 μ) : G → ℂ) = unorm μ ((F : G → ℂ) + (H : G → ℂ)) :=
        unorm_congr_ae μ hFH (hF.add hH) (Lp.eLpNorm_lt_top _) hsum (Lp.coeFn_add F H)
      show (unorm μ ((F + H : Lp ℂ 2 μ) : G → ℂ)).toReal ≤
        (unorm μ (F : G → ℂ)).toReal + (unorm μ (H : G → ℂ)).toReal
      rw [e, ← ENNReal.toReal_add (unorm_lt_top μ hF (Lp.eLpNorm_lt_top F)).ne
        (unorm_lt_top μ hH (Lp.eLpNorm_lt_top H)).ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨unorm_lt_top μ hF (Lp.eLpNorm_lt_top F),
        unorm_lt_top μ hH (Lp.eLpNorm_lt_top H)⟩).ne
        (unorm_add_L2 μ hF hH (Lp.eLpNorm_lt_top F) (Lp.eLpNorm_lt_top H)))
    (fun r F => by
      have hF := lp_measurable μ F
      have hrF := lp_measurable μ (r • F)
      have e1 : ((r • F : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] fun y => (r : ℂ) * F y :=
        (Lp.coeFn_smul r F).mono fun y hy => by rw [hy, Pi.smul_apply, Complex.real_smul]
      have hfin : eLpNorm (fun y => (r : ℂ) * F y) 2 μ < ⊤ := by
        rw [← eLpNorm_congr_ae e1]
        exact Lp.eLpNorm_lt_top _
      show (unorm μ ((r • F : Lp ℂ 2 μ) : G → ℂ)).toReal = ‖r‖ * (unorm μ (F : G → ℂ)).toReal
      rw [unorm_congr_ae μ hrF (measurable_const.mul hF) (Lp.eLpNorm_lt_top _) hfin e1]
      change (unorm μ (fun y => (r : ℂ) * F y)).toReal = _
      rw [unorm_const_mul, ENNReal.toReal_mul, toReal_enorm, Complex.norm_real])

/-- The normalized `L¹` norm on `L²`. -/
def N1 : Seminorm ℝ (Lp ℂ 2 μ) :=
  Seminorm.of (fun F => (eLpNorm (F : G → ℂ) 1 μ).toReal)
    (fun F H => by
      have hfin : ∀ K : Lp ℂ 2 μ, eLpNorm (K : G → ℂ) 1 μ < ⊤ := fun K =>
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans_lt (Lp.eLpNorm_lt_top K)
      show (eLpNorm ((F + H : Lp ℂ 2 μ) : G → ℂ) 1 μ).toReal ≤
        (eLpNorm (F : G → ℂ) 1 μ).toReal + (eLpNorm (H : G → ℂ) 1 μ).toReal
      rw [eLpNorm_congr_ae (Lp.coeFn_add F H), ← ENNReal.toReal_add (hfin F).ne (hfin H).ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hfin F, hfin H⟩).ne
        (eLpNorm_add_le le_rfl))
    (fun r F => by
      show (eLpNorm ((r • F : Lp ℂ 2 μ) : G → ℂ) 1 μ).toReal =
        ‖r‖ * (eLpNorm (F : G → ℂ) 1 μ).toReal
      rw [eLpNorm_congr_ae (Lp.coeFn_smul r F), eLpNorm_const_smul, ENNReal.toReal_mul,
        toReal_enorm])

/-- `‖·‖_{1,I} ≤ ‖·‖_{2,I}` for normalized measure. -/
theorem N1_le_norm (F : Lp ℂ 2 μ) : N1 μ F ≤ ‖F‖ := by
  show (eLpNorm (F : G → ℂ) 1 μ).toReal ≤ ‖F‖
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

end

end TrilinearHilbert.Manuscript.Cube

/-!
# Mesh input

The a.e. bounded interval input and normalization
needed before invoking the uniform external inverse theorem on p.23.

## Main declarations

* Results: `mesh_input_cells_bound`, `raw_limit_ae`, `raw_power_ae`, `indicator_le_one`, `ratio_eventual`, `apply_uniform_inverse`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators
noncomputable section
local instance fact_sixteen_1 : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

theorem clip_fixed (z : ℂ) (hz : ‖z‖ ≤ 1) : boundedApproximationClip z = z := by
  simp [boundedApproximationClip, max_eq_left hz]

/-- An a.e. strongly measurable unit-bounded function has a Borel,
pointwise unit-bounded representative. This changes no a.e. data. -/
theorem bounded_rep (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    ∃ g : ℝ → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ f =ᵐ[volume] g := by
  let g := boundedApproximationClip ∘ hf.mk f
  refine ⟨g, clip_continuous.measurable.comp hf.stronglyMeasurable_mk.measurable,
    fun x => clip_bound _, ?_⟩
  filter_upwards [hf.ae_eq_mk, hb] with x hx hbx
  change f x = boundedApproximationClip (hf.mk f x)
  rw [← hx, clip_fixed _ hbx]

theorem rep_null (S : Set ℝ) (hS : volume S = 0) :
    cubeHaar (cubeRepresentative ⁻¹' S) = 0 := by
  let T := toMeasurable (volume : Measure ℝ) S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hST : S ⊆ T := subset_toMeasurable _ _
  have hT0 : volume T = 0 := (measure_toMeasurable _).trans hS
  have hr : Measurable cubeRepresentative :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16:ℝ) (-1:ℝ)).measurable
  have hv : (volume : Measure CubeCircle) = (16:ℝ≥0∞) • cubeHaar := by
    simpa [cubeHaar] using (AddCircle.volume_eq_smul_haarAddCircle (T:=(16:ℝ)))
  have hhaar : cubeHaar = (1/16:ℝ≥0∞) • (volume : Measure CubeCircle) := by
    rw [hv, smul_smul, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
  have hpre : volume (cubeRepresentative ⁻¹' T) = 0 := by
    rw [AddCircle.add_projection_respects_measure (16:ℝ) (-1:ℝ) (hT.preimage hr)]
    apply measure_mono_null _ hT0
    intro x hx
    have hwin : x ∈ Set.Ioc (-1:ℝ) 15 := ⟨hx.2.1, by linarith [hx.2.2]⟩
    have hx' : cubeRepresentative (x : CubeCircle) ∈ T := hx.1
    rwa [cube_rep_coe x hwin] at hx'
  have hpre' : cubeHaar (cubeRepresentative ⁻¹' T) = 0 := by
    rw [hhaar, Measure.smul_apply, smul_eq_mul, hpre, mul_zero]
  exact measure_mono_null (Set.preimage_mono hST) hpre'

/-- Zero extension descends to a.e. equivalence classes. -/
theorem extend_ae (f g : ℝ → ℂ) (h : f =ᵐ[volume] g) :
    cubeExtend f =ᵐ[cubeHaar] cubeExtend g := by
  have hn : volume {x | ¬ f x = g x} = 0 := by
    exact ae_iff.mp h
  have hrep : ∀ᵐ x ∂cubeHaar, f (cubeRepresentative x) = g (cubeRepresentative x) := by
    rw [ae_iff]
    exact rep_null _ hn
  filter_upwards [hrep] with x hx
  simp only [cubeExtend, hx]

/-- Every cell mean is invariant under changes on null sets. -/
theorem cells_ae (L : ℕ) (f g : ℝ → ℂ) (h : f =ᵐ[volume] g) :
    intervalCells L f = intervalCells L g := by
  funext j
  unfold intervalCells cellMean
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h] with x hx _
  exact hx

theorem mesh_input_cells_bound (L : ℕ) (hL : 0 < L) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    ∀ j, ‖intervalCells L f j‖ ≤ 1 := by
  obtain ⟨g,_,hg,he⟩ := bounded_rep f hf hb
  rw [cells_ae L f g he]
  intro j
  exact cell_mean_bound L j.val hL g 1 (fun x _ => hg x)

/-- The raw cube convergence holds for arbitrary a.e. unit-bounded real
inputs; all eight Haar marginals ignore null changes. -/
theorem raw_limit_ae (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @rawCube (n+1) ⟨by omega⟩
      (intervalExtend (n+1) (intervalCells (n+1) f))) atTop
      (𝓝 (cubeProduct cubeHaar (fun _ => cubeExtend f))) := by
  obtain ⟨g,hgm,hgb,he⟩ := bounded_rep f hf hb
  have hseq : (fun n : ℕ => @rawCube (n+1) ⟨by omega⟩
      (intervalExtend (n+1) (intervalCells (n+1) f))) =
      (fun n : ℕ => @rawCube (n+1) ⟨by omega⟩
      (intervalExtend (n+1) (intervalCells (n+1) g))) := by
    funext n; rw [cells_ae (n+1) f g he]
  rw [hseq, product_ae cubeHaar _ _ (fun _ => extend_ae f g he)]
  exact interval_raw_limit g hgm hgb

theorem raw_power_ae (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    cubeProduct cubeHaar (fun _ => cubeExtend f) =
      (((cubeU cubeHaar (cubeExtend f))^8 : ℝ) : ℂ) := by
  obtain ⟨g,hgm,hgb,he⟩ := bounded_rep f hf hb
  have he' := extend_ae f g he
  rw [product_ae cubeHaar _ _ (fun _ => he'), U_ae cubeHaar _ _ he']
  apply cube_power_bounded cubeHaar _ 1 zero_lt_one (extend_measurable g hgm)
  intro x
  unfold cubeExtend
  split <;> simp_all

/-- The positive limiting denominator is also at most one because the
circle measure is a probability measure and every indicator factor ≤1. -/
theorem indicator_le_one :
    (cubeProduct cubeHaar (fun _ => cubeExtend (fun _ => (1:ℂ)))).re ≤ 1 := by
  have hb : ∀ x, ‖cubeExtend (fun _ => (1:ℂ)) x‖ ≤ 1 := by
    intro x; unfold cubeExtend; split <;> simp
  have hn : ‖cubeProduct cubeHaar (fun _ => cubeExtend (fun _ => (1:ℂ)))‖ ≤ 1 := by
    unfold cubeProduct
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (Eventually.of_forall (raw_bound _ (fun _ => hb)))).trans (le_of_eq ?_)
    rw [one_mul, probReal_univ]
  exact (Complex.re_le_norm _).trans hn

/-- From the exact raw continuous U lower bound, obtain the normalized
discrete ratio bound without assuming it as an extra premise. -/
theorem ratio_eventual (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hu : δ ≤ cubeU cubeHaar (cubeExtend f)) :
    ∀ᶠ n : ℕ in atTop, δ^8/2 ≤ @intervalCubeRatio (n+1) ⟨by omega⟩
      (intervalCells (n+1) f) := by
  have hn := Complex.continuous_re.continuousAt.tendsto.comp (raw_limit_ae f hf hb)
  have hd := Complex.continuous_re.continuousAt.tendsto.comp
    (interval_raw_limit (fun _ => (1:ℂ)) measurable_const (by simp))
  have ha : δ^8 ≤ (cubeProduct cubeHaar (fun _ => cubeExtend f)).re := by
    rw [raw_power_ae f hf hb, Complex.ofReal_re]
    gcongr <;> positivity
  have hdseq : (fun n : ℕ => (@rawCube (n+1) ⟨by omega⟩
      (intervalExtend (n+1) (intervalCells (n+1) (fun _ => (1:ℂ))))).re) =
      (fun n : ℕ => (@rawCube (n+1) ⟨by omega⟩
      (intervalExtend (n+1) (fun _ => 1))).re) := by
    funext n; rw [indicator_cells (n+1) (by omega)]
  have hd' := hd
  change Tendsto (fun n : ℕ => (@rawCube (n+1) ⟨by omega⟩
      (intervalExtend (n+1) (intervalCells (n+1) (fun _ => (1:ℂ))))).re) atTop _ at hd'
  rw [hdseq] at hd'
  have hr := cube_ratio_eventual atTop
    (fun n : ℕ => (@rawCube (n+1) ⟨by omega⟩
      (intervalExtend (n+1) (intervalCells (n+1) f))).re)
    (fun n : ℕ => (@rawCube (n+1) ⟨by omega⟩
      (intervalExtend (n+1) (fun _ => 1))).re)
    _ _ δ hδ ha indicator_positive indicator_le_one
    (by simpa [Function.comp_def] using hn)
    hd'
  simpa only [intervalCubeRatio] using hr

/-- Uniform external input yields the discrete witness for an
arbitrary bounded measurable input, at threshold δ/2. -/
theorem apply_uniform_inverse (hLSS : UniformInverseInput) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧
      ∀ (f : ℝ → ℂ) (δ : ℝ), AEStronglyMeasurable f volume →
      (∀ᵐ x ∂volume, ‖f x‖ ≤ 1) → 0 < δ → δ < 1/2 →
      δ ≤ cubeU cubeHaar (cubeExtend f) →
      ∃ n : ℕ, ∃ w : ExternalInverseWitness (n+1) (intervalCells (n+1) f) (δ/2),
        (w.dimension:ℝ) ≤ inverseBudget C p (δ/2) ∧
        w.complexity ≤ Real.exp (inverseBudget C p (δ/2)) ∧
        w.lipschitzNorm ≤ Real.exp (inverseBudget C p (δ/2)) ∧
        w.epsilon⁻¹ ≤ Real.exp (inverseBudget C p (δ/2)) ∧
        (∀ x, ‖w.F x‖ ≤ Real.exp (inverseBudget C p (δ/2))) := by
  obtain ⟨C,p,hC,hInv⟩ := hLSS
  refine ⟨C,p,hC,?_⟩
  intro f δ hf hb hδ hδ1 hu
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ratio_eventual f hf hb δ hδ hu)
  letI : NeZero (16*(n+1)) := ⟨by omega⟩
  have hr : (δ/2)^8 ≤ intervalCubeRatio (n+1) (intervalCells (n+1) f) := by
    calc
      _ ≤ δ^8/2 := by ring_nf; nlinarith [show 0 ≤ δ^8 by positivity]
      _ ≤ _ := hn n le_rfl
  obtain ⟨w,hw⟩ := hInv (n+1) (intervalCells (n+1) f) (δ/2)
    (by omega) (by linarith) (by linarith) (mesh_input_cells_bound (n+1) (by omega) f hf hb) hr
  exact ⟨n,w,hw⟩

end
end TrilinearHilbert

/-!
# Floor transfer

P.25 floor interpolation and correlation transfer. The lattice sums below are finite restrictions of the
displayed chart
sums.

## Main declarations

* Definitions: `finiteAtom`, `liftPhase`.
* Results: `mesh_correlation`, `cutoff_error`, `cell_cutoff_defect`, `total_cutoff_defect`, `floor_transfer_correlation_lower`, `transfer_correlation`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
noncomputable section

section Lift
variable {E J : Type*} [AddCommGroup E] [Module ℝ E]

/-- The finite horizontal chart evaluated at a real argument. -/
def finiteAtom (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (θ : E)
    (χ : E → ℂ) (lattice : J → E) (s : Finset J) (lam β v : ℝ) : ℂ :=
  ∑ n ∈ s, χ (v • θ-lattice n) *
    quadraticChartPhase (lam*v^2+β*v+C (v • θ) (v • θ-lattice n))

/-- The phase of one term of the enlarged chart of p.25. The central
partition coordinate contributes only its partition weight. -/
def liftPhase (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (θ w : E)
    (lam β v h : ℝ) : ℝ :=
  lam*v^2+β*v+C (v • θ) w-(2*lam+C θ θ)*v*h-h*C θ w+
    (lam+C θ θ)*h^2-β*h

/-- The expanded chart term really equals a sample term, including the
shift of the amplitude. -/
theorem lift_term (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (θ n : E)
    (χ : E → ℂ) (lam β v m : ℝ) :
    χ (v • θ-n-(v-m) • θ) *
      quadraticChartPhase (liftPhase C θ (v • θ-n) lam β v (v-m)) =
    χ (m • θ-n) * quadraticChartPhase (lam*m^2+β*m+C (m • θ) (m • θ-n)) := by
  have ha : v • θ-n-(v-m) • θ = m • θ-n := by
    rw [sub_smul]
    abel
  rw [ha, liftPhase, floor_bilinear_identity]

/-- Collapse the horizontal and partition-coordinate sums, then select
the unique open cell. Unlike a phase-only identity this includes the
amplitude, the cutoff and all three finite sums. -/
theorem floor_sum (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (θ : E)
    (χ : E → ℂ) (lattice : J → E) (s : Finset J)
    (η ρ : ℝ → ℂ) (t u : Finset ℤ) (lam β v : ℝ)
    (hm : ⌊v⌋ ∈ t)
    (hη : ∀ h, h ≤ 0 ∨ 1 ≤ h → η h = 0)
    (hρ : ∑ l ∈ u, ρ ((2*lam+C θ θ)*v-(l:ℝ)) = 1) :
    (∑ m ∈ t, η (v-(m:ℝ)) *
      (∑ n ∈ s, (χ (v • θ-lattice n-(v-(m:ℝ)) • θ) *
        quadraticChartPhase (liftPhase C θ (v • θ-lattice n) lam β v (v-(m:ℝ)))) *
      (∑ l ∈ u, ρ ((2*lam+C θ θ)*v-(l:ℝ))))) =
      η (v-(⌊v⌋:ℝ)) * finiteAtom C θ χ lattice s lam β (⌊v⌋:ℝ) := by
  simp only [hρ, mul_one]
  simp_rw [lift_term]
  exact floor_selector t v η
    (fun m => finiteAtom C θ χ lattice s lam β (m:ℝ)) hm hη

/-- Samplewise boundedness suffices for pointwise boundedness of the
interpolant; no derivative or frequency bound is used. -/
theorem floor_bound (η : ℝ → ℂ) (a : ℤ → ℂ)
    (he : ∀ h, ‖η h‖ ≤ 1) (ha : ∀ m, ‖a m‖ ≤ 1) (v : ℝ) :
    ‖η (v-(⌊v⌋:ℝ))*a ⌊v⌋‖ ≤ 1 := by
  rw [norm_mul]
  calc
    _ ≤ 1*‖a ⌊v⌋‖ := mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)
    _ ≤ 1 := by simpa using ha ⌊v⌋
end Lift

/-- The floor of Lx is j in the interior of the j-th cell. -/
theorem mesh_floor (L j : ℕ) (hL : 0 < L) (x : ℝ)
    (hx : x ∈ Set.Ioo ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L)) :
    ⌊(L:ℝ)*x⌋ = (j:ℤ) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have h0 := (div_lt_iff₀ hp).mp hx.1
  have h1 := (lt_div_iff₀ hp).mp hx.2
  push_cast at h1
  apply le_antisymm
  · have hh : (⌊(L:ℝ)*x⌋:ℝ) < (j:ℝ)+1 := by
      linarith [Int.floor_le ((L:ℝ)*x)]
    have hh' : ⌊(L:ℝ)*x⌋ < (j:ℤ)+1 := by exact_mod_cast hh
    omega
  · apply Int.le_floor.mpr
    push_cast
    linarith

/-- Exact integration on one open mesh cell. Endpoint values have no
influence on the interval integral. -/
theorem cell_correlation (L j : ℕ) (hL : 0 < L)
    (f : ℝ → ℂ) (a : ℤ → ℂ) :
    (∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, f x*a ⌊(L:ℝ)*x⌋) =
      (∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, f x)*a (j:ℤ) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have hab : (j:ℝ)/L ≤ ((j+1:ℕ):ℝ)/L :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hp.le
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  beta_reduce
  rw [mesh_floor L j hL x hx]

/-- The manuscript's exact averaging equality on [0,1], before the
endpoint cutoff. Integrability of the bounded step product is explicit. -/
theorem mesh_correlation (L : ℕ) (hL : 0 < L)
    (f : ℝ → ℂ) (a : ℤ → ℂ)
    (hf : ∀ b c : ℝ, IntervalIntegrable (fun x => f x*a ⌊(L:ℝ)*x⌋) volume b c) :
    (∫ x in (0:ℝ)..1, f x*a ⌊(L:ℝ)*x⌋) =
      (L:ℝ)⁻¹ • ∑ j ∈ Finset.range L, cellMean L f j*a (j:ℤ) := by
  have hp : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hpart := integral_partition L L (fun x => f x*a ⌊(L:ℝ)*x⌋) hf
  rw [div_self hp] at hpart
  rw [← hpart]
  simp_rw [cell_correlation L _ hL]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [cellMean, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- The loss in the final correlation is controlled by the L1
cutoff defect. -/
theorem cutoff_error (L : ℕ) (f : ℝ → ℂ) (a : ℤ → ℂ) (η : ℝ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (ha : ∀ m, ‖a m‖ ≤ 1)
    (hi : IntervalIntegrable (fun x => f x*a ⌊(L:ℝ)*x⌋) volume 0 1)
    (hj : IntervalIntegrable (fun x => f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋)) volume 0 1)
    (hk : IntervalIntegrable (fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) volume 0 1) :
    ‖(∫ x in (0:ℝ)..1, f x*a ⌊(L:ℝ)*x⌋) -
      (∫ x in (0:ℝ)..1, f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋))‖ ≤
      ∫ x in (0:ℝ)..1, ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖ := by
  rw [← intervalIntegral.integral_sub hi hj]
  calc
    _ ≤ ∫ x in (0:ℝ)..1, ‖f x*a ⌊(L:ℝ)*x⌋ -
      f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hi.sub hj).norm hk
      intro x _
      rw [show f x*a ⌊(L:ℝ)*x⌋ - f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋) =
        (f x*a ⌊(L:ℝ)*x⌋)*(1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))) by ring, norm_mul, norm_mul]
      calc
        _ ≤ (1*1)*‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖ := by
          gcongr
          · exact hf x
          · exact ha _
        _ = _ := by ring

/-- Real cutoff defect on a mesh cell, measured on the two endpoint
strips. The middle vanishes, so only their total length contributes. -/
theorem cell_cutoff_defect (L j : ℕ) (hL : 0 < L)
    (η : ℝ → ℂ) (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hb : ∀ t, ‖1-η t‖ ≤ 1)
    (hm : ∀ t ∈ Set.Icc ε (1-ε), η t = 1)
    (hi : ∀ b c : ℝ, IntervalIntegrable
      (fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) volume b c) :
    (∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L,
      ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) ≤ 2*ε/(L:ℝ) := by
  let F : ℝ → ℝ := fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖
  let a : ℝ := (j:ℝ)/L
  let b : ℝ := ((j:ℝ)+ε)/L
  let c : ℝ := ((j:ℝ)+1-ε)/L
  let d : ℝ := ((j+1:ℕ):ℝ)/L
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hp.le
  have hbc : b ≤ c := div_le_div_of_nonneg_right (by linarith) hp.le
  have hcd : c ≤ d := by
    apply div_le_div_of_nonneg_right _ hp.le
    push_cast
    linarith
  have hzero : (∫ x in b..c, F x) = 0 := by
    calc
      _ = ∫ x in b..c, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hbc
        intro x hx
        have hfloor := mesh_floor L j hL x
          ⟨hab.trans_lt hx.1, hx.2.trans_le hcd⟩
        have hleft := (div_lt_iff₀ hp).mp hx.1
        have hright := (lt_div_iff₀ hp).mp hx.2
        change (j:ℝ)+ε < x*(L:ℝ) at hleft
        change x*(L:ℝ) < (j:ℝ)+1-ε at hright
        have hfrac : (L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ) ∈ Set.Icc ε (1-ε) := by
          rw [hfloor]
          push_cast
          exact ⟨by linarith, by linarith⟩
        change ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖ = 0
        rw [hm _ hfrac, sub_self, norm_zero]
      _ = 0 := by simp
  have hstrip (r s : ℝ) (hrs : r ≤ s) : (∫ x in r..s, F x) ≤ s-r := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=F) (a:=r) (b:=s) (C:=1) (fun x _ => by
        simpa [F, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hb ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ)))
    rw [abs_of_nonneg (sub_nonneg.mpr hrs), one_mul] at h
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c)
  have hsplit' := intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c d)
  change (∫ x in a..d, F x) ≤ _
  rw [← hsplit', ← hsplit, hzero, add_zero]
  calc
    _ ≤ (b-a)+(d-c) := add_le_add (hstrip a b hab) (hstrip c d hcd)
    _ = 2*ε/(L:ℝ) := by
      dsimp [a,b,c,d]
      push_cast
      ring

/-- Sum the cell defects. -/
theorem total_cutoff_defect (L : ℕ) (hL : 0 < L)
    (η : ℝ → ℂ) (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hb : ∀ t, ‖1-η t‖ ≤ 1)
    (hm : ∀ t ∈ Set.Icc ε (1-ε), η t = 1)
    (hi : ∀ b c : ℝ, IntervalIntegrable
      (fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) volume b c) :
    (∫ x in (0:ℝ)..1, ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) ≤ 2*ε := by
  have hp : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  let F : ℝ → ℝ := fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖
  have hpart := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun j : ℕ => (j:ℝ)/L) (n:=L) (fun k _ => hi ((k:ℝ)/L) (((k+1:ℕ):ℝ)/L))
  change (∑ j ∈ Finset.range L, ∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, F x) =
    (∫ x in ((0:ℕ):ℝ)/L..(L:ℝ)/L, F x) at hpart
  rw [Nat.cast_zero, zero_div, div_self hp] at hpart
  change (∫ x in (0:ℝ)..1, F x) ≤ _
  rw [← hpart]
  calc
    _ ≤ ∑ _j ∈ Finset.range L, 2*ε/(L:ℝ) :=
      Finset.sum_le_sum (fun j _ => cell_cutoff_defect L j hL η ε he he' hb hm hi)
    _ = 2*ε := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- Reverse triangle inequality gives the final positive correlation
once the independent cutoff-defect estimate is supplied. -/
theorem floor_transfer_correlation_lower (z w : ℂ) (κ ε : ℝ)
    (hz : κ ≤ ‖z‖) (herr : ‖z-w‖ ≤ ε) : κ-ε ≤ ‖w‖ := by
  have h := norm_add_le (z-w) w
  rw [sub_add_cancel] at h
  linarith

theorem transfer_correlation (L : ℕ) (hL : 0 < L)
    (f : ℝ → ℂ) (a : ℤ → ℂ) (η : ℝ → ℂ) (κ ε : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (ha : ∀ m, ‖a m‖ ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (hκ : ε ≤ κ/8)
    (hb : ∀ t, ‖1-η t‖ ≤ 1)
    (hm : ∀ t ∈ Set.Icc ε (1-ε), η t = 1)
    (hi : ∀ b c : ℝ, IntervalIntegrable (fun x => f x*a ⌊(L:ℝ)*x⌋) volume b c)
    (hj : IntervalIntegrable (fun x => f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋)) volume 0 1)
    (hk : ∀ b c : ℝ, IntervalIntegrable (fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) volume b c)
    (hw : κ ≤ ‖(L:ℝ)⁻¹ • ∑ j ∈ Finset.range L, cellMean L f j*a (j:ℤ)‖) :
    3*κ/4 ≤ ‖∫ x in (0:ℝ)..1,
      f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋)‖ := by
  have hz := mesh_correlation L hL f a hi
  rw [← hz] at hw
  have herr := (cutoff_error L f a η hf ha (hi 0 1) hj (hk 0 1)).trans
    (total_cutoff_defect L hL η ε he he' hb hm hk)
  have h := floor_transfer_correlation_lower _ _ κ (2*ε) hw herr
  linarith

end
end TrilinearHilbert
