/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section10.ParameterOrder

/-!
# Lemma 5.3: the telescoping representation

## Contents

1. Lemma 5.3 (pp. 32–33): the telescoping representation and the sum over scales
2. Accuracy summation
-/

/-!
# Lemma 5.3 (pp. 32–33): the telescoping representation and the sum over scales

The setting is a Hilbert space with a sequence `E h` of nested orthogonal projections (conditional
expectations on the dyadic partitions), residuals `D h`, and `μ h = E h (D h)`.  No convergence of
`D h` is assumed.

* `telescope` — the exact identity displayed in the proof, up to a finite level, with its remainder;
* `remainder_tendsto` — the remainder tends to zero when `D h` is bounded and `E h ω → ω`;
* `telescope_tendsto` — hence the infinite identity;
* `offset_geom` — rows with a factor `2^{-o}` at depth offset `o ≥ K` and increments of total square
  energy `B²` have aggregate square norm at most `(2 · 2^{-K} B)²`: the term `C 2^{-K₀}` of (7);
* `offset_count` — sums of `K` successive increments have aggregate square norm at most `(K B)²`: the
  term `C K₀ √ε` of (7), and the rolling energy `L ≤ C (1 + K₀)` in the sequential replacement.

The moment identity `μ_h = ε a_{h,p}` is in `Section05/Summation.lean`, and in the form
used here in `res_of_predictor` (`Section05/Lemma5_3.lean`), which also has estimate (7).
-/

namespace TrilinearHilbert.Manuscript.Predictor

open Finset Filter

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Nested symmetric projections. -/
structure Nested (E : ℕ → V →ₗ[ℂ] V) : Prop where
  symm : ∀ h x y, inner ℂ (E h x) y = inner ℂ x (E h y)
  idem : ∀ h x, E h (E h x) = E h x
  down : ∀ h x, E h (E (h + 1) x) = E h x
  up : ∀ h x, E (h + 1) (E h x) = E h x

variable {E : ℕ → V →ₗ[ℂ] V} (hE : Nested E) (D : ℕ → V) (ω : V)

include hE

/-- One step of the telescoping. -/
theorem step_identity (h : ℕ) :
    inner ℂ (D h) (ω - E h ω) =
      inner ℂ (D h - D (h + 1)) (ω - E h ω) +
        inner ℂ (E (h + 1) (D (h + 1)) - E h (D h)) (E (h + 1) ω - E h ω) +
          (inner ℂ (D (h + 1)) (ω - E (h + 1) ω) : ℂ) := by
  have e1 : (inner ℂ (E (h + 1) (D (h + 1))) (E (h + 1) ω - E h ω) : ℂ) =
      inner ℂ (D (h + 1)) (E (h + 1) ω - E h ω) := by
    rw [hE.symm, map_sub, hE.idem, hE.up]
  have e2 : (inner ℂ (E h (D h)) (E (h + 1) ω - E h ω) : ℂ) = 0 := by
    rw [hE.symm, map_sub, hE.down, hE.idem, sub_self, inner_zero_right]
  have e3 : ω - E h ω = (ω - E (h + 1) ω) + (E (h + 1) ω - E h ω) := by abel
  have e4 : (inner ℂ (D (h + 1)) (ω - E h ω) : ℂ) =
      inner ℂ (D (h + 1)) (ω - E (h + 1) ω) + inner ℂ (D (h + 1)) (E (h + 1) ω - E h ω) := by
    conv_lhs => rw [e3]
    rw [inner_add_right]
  rw [inner_sub_left (D h), inner_sub_left (E (h + 1) (D (h + 1))), e1, e2, e4]
  ring

/-- **The telescoping representation**, up to the level `H + n`. -/
theorem telescope (H n : ℕ) :
    (inner ℂ (D H) ω : ℂ) = inner ℂ (E H (D H)) ω +
      ∑ i ∈ range n, (inner ℂ (D (H + i) - D (H + i + 1)) (ω - E (H + i) ω) +
        inner ℂ (E (H + i + 1) (D (H + i + 1)) - E (H + i) (D (H + i)))
          (E (H + i + 1) ω - E (H + i) ω)) +
      inner ℂ (D (H + n)) (ω - E (H + n) ω) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, add_zero]
    rw [hE.symm, ← inner_add_right]
    congr 1
    abel
  | succ n ih =>
    rw [ih, sum_range_succ, step_identity hE D ω (H + n)]
    show _ = _ + _ + inner ℂ (D (H + n + 1)) (ω - E (H + n + 1) ω)
    ring

omit hE in
/-- **The remainder tends to zero**: only boundedness of `D h` is used. -/
theorem remainder_tendsto (H : ℕ) {M : ℝ} (hD : ∀ h, ‖D h‖ ≤ M)
    (hω : Tendsto (fun h => ‖ω - E h ω‖) atTop (nhds 0)) :
    Tendsto (fun n => (inner ℂ (D (H + n)) (ω - E (H + n) ω) : ℂ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n => M * ‖ω - E (H + n) ω‖) atTop (nhds 0) := by
    have h2 : Tendsto (fun n : ℕ => H + n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_left n H) tendsto_id
    have h3 := (hω.comp h2).const_mul M
    rw [mul_zero] at h3
    exact h3
  refine squeeze_zero_norm (fun n => ?_) h1
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))

/-- The infinite identity. -/
theorem telescope_tendsto (H : ℕ) {M : ℝ} (hD : ∀ h, ‖D h‖ ≤ M)
    (hω : Tendsto (fun h => ‖ω - E h ω‖) atTop (nhds 0)) :
    Tendsto (fun n => ∑ i ∈ range n, ((inner ℂ (D (H + i) - D (H + i + 1)) (ω - E (H + i) ω) : ℂ) +
        inner ℂ (E (H + i + 1) (D (H + i + 1)) - E (H + i) (D (H + i)))
          (E (H + i + 1) ω - E (H + i) ω))) atTop
      (nhds (inner ℂ (D H) ω - inner ℂ (E H (D H)) ω)) := by
  have h1 := (tendsto_const_nhds (x := (inner ℂ (D H) ω - inner ℂ (E H (D H)) ω : ℂ))).sub
    (remainder_tendsto (E := E) D ω H hD hω)
  rw [sub_zero] at h1
  refine h1.congr fun n => ?_
  have h2 := telescope hE D ω H n
  show (inner ℂ (D H) ω - inner ℂ (E H (D H)) ω : ℂ) - inner ℂ (D (H + n)) (ω - E (H + n) ω) = _
  linear_combination h2

omit hE

/-! ### Summation over depths -/

theorem half_geom (n : ℕ) : ∑ o ∈ range n, (1 / 2 : ℝ) ^ o ≤ 2 := by
  have h : ∑ o ∈ range n, (1 / 2 : ℝ) ^ o = 2 - 2 * (1 / 2) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith

theorem shift_energy {b : ℕ → ℝ} {B : ℝ} (hB : ∀ N, ∑ h ∈ range N, b h ^ 2 ≤ B ^ 2) (S o : ℕ) :
    ∑ s ∈ range S, b (s + o) ^ 2 ≤ B ^ 2 := by
  refine le_trans ?_ (hB (o + S))
  rw [sum_range_add (fun h => b h ^ 2) o S]
  have h1 : ∑ s ∈ range S, b (s + o) ^ 2 = ∑ s ∈ range S, b (o + s) ^ 2 :=
    sum_congr rfl fun s _ => by rw [Nat.add_comm]
  rw [h1]
  linarith [sum_nonneg fun h (_ : h ∈ range o) => sq_nonneg (b h)]

/-- **Geometric offsets.** -/
theorem offset_geom {b ρ : ℕ → ℝ} {B c : ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (hB : ∀ N, ∑ h ∈ range N, b h ^ 2 ≤ B ^ 2) (K n : ℕ)
    (h : ∀ s, ρ s ≤ c * ∑ o ∈ range n, (1 / 2 : ℝ) ^ (K + o) * b (s + (K + o))) (S : ℕ) :
    ∑ s ∈ range S, ρ s ^ 2 ≤ (c * (2 * (1 / 2) ^ K) * B) ^ 2 := by
  set g : ℕ → ℝ := fun o => (1 / 2 : ℝ) ^ (K + o) with hg
  have hg0 : ∀ o, 0 ≤ g o := fun o => by
    show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + o)
    positivity
  have hG : ∑ o ∈ range n, g o ≤ 2 * (1 / 2) ^ K := by
    have e : ∑ o ∈ range n, g o = (1 / 2 : ℝ) ^ K * ∑ o ∈ range n, (1 / 2 : ℝ) ^ o := by
      rw [mul_sum]
      exact sum_congr rfl fun o _ => pow_add _ _ _
    rw [e, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (half_geom n) (by positivity)
  have hG0 : 0 ≤ ∑ o ∈ range n, g o := sum_nonneg fun o _ => hg0 o
  have h1 : ∀ s, ρ s ^ 2 ≤ c ^ 2 * ((∑ o ∈ range n, g o) * ∑ o ∈ range n, g o * b (s + (K + o)) ^ 2) := by
    intro s
    have h2 := pow_le_pow_left₀ (hρ s) (h s) 2
    rw [mul_pow] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg c))
    exact sum_sq_le_sum_mul_sum_of_sq_eq_mul (range n) (fun o _ => hg0 o)
      (fun o _ => mul_nonneg (hg0 o) (sq_nonneg _)) (fun o _ => by
        show (g o * b (s + (K + o))) ^ 2 = g o * (g o * b (s + (K + o)) ^ 2)
        ring)
  have h3 : ∑ s ∈ range S, ∑ o ∈ range n, g o * b (s + (K + o)) ^ 2 ≤ (∑ o ∈ range n, g o) * B ^ 2 := by
    rw [sum_comm, sum_mul]
    refine sum_le_sum fun o _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (shift_energy hB S (K + o)) (hg0 o)
  calc ∑ s ∈ range S, ρ s ^ 2
      ≤ ∑ s ∈ range S, c ^ 2 * ((∑ o ∈ range n, g o) * ∑ o ∈ range n, g o * b (s + (K + o)) ^ 2) :=
        sum_le_sum fun s _ => h1 s
    _ = c ^ 2 * ((∑ o ∈ range n, g o) * ∑ s ∈ range S, ∑ o ∈ range n, g o * b (s + (K + o)) ^ 2) := by
        rw [mul_sum, mul_sum]
    _ ≤ c ^ 2 * ((∑ o ∈ range n, g o) * ((∑ o ∈ range n, g o) * B ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hG0) (sq_nonneg c)
    _ = (∑ o ∈ range n, g o) ^ 2 * (c ^ 2 * B ^ 2) := by ring
    _ ≤ (2 * (1 / 2) ^ K) ^ 2 * (c ^ 2 * B ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG0 hG 2) (by positivity)
    _ = _ := by ring

/-- **A bounded number of offsets.** -/
theorem offset_count {b ρ : ℕ → ℝ} {B c : ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (hB : ∀ N, ∑ h ∈ range N, b h ^ 2 ≤ B ^ 2) (K : ℕ)
    (h : ∀ s, ρ s ≤ c * ∑ o ∈ range K, b (s + o)) (S : ℕ) :
    ∑ s ∈ range S, ρ s ^ 2 ≤ (c * K * B) ^ 2 := by
  have h1 : ∀ s, ρ s ^ 2 ≤ c ^ 2 * (K * ∑ o ∈ range K, b (s + o) ^ 2) := by
    intro s
    have h2 := pow_le_pow_left₀ (hρ s) (h s) 2
    rw [mul_pow] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg c))
    have h3 := sq_sum_le_card_mul_sum_sq (s := range K) (f := fun o => b (s + o))
    rwa [card_range] at h3
  have h3 : ∑ s ∈ range S, ∑ o ∈ range K, b (s + o) ^ 2 ≤ K * B ^ 2 := by
    rw [sum_comm]
    calc ∑ o ∈ range K, ∑ s ∈ range S, b (s + o) ^ 2 ≤ ∑ _o ∈ range K, B ^ 2 :=
          sum_le_sum fun o _ => shift_energy hB S o
      _ = K * B ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  calc ∑ s ∈ range S, ρ s ^ 2 ≤ ∑ s ∈ range S, c ^ 2 * (K * ∑ o ∈ range K, b (s + o) ^ 2) :=
        sum_le_sum fun s _ => h1 s
    _ = c ^ 2 * (K * ∑ s ∈ range S, ∑ o ∈ range K, b (s + o) ^ 2) := by rw [mul_sum, mul_sum]
    _ ≤ c ^ 2 * (K * (K * B ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg K)) (sq_nonneg c)
    _ = _ := by ring

end

end TrilinearHilbert.Manuscript.Predictor

/-!
# Accuracy summation

Section 10.4, p.93: uniform summation of the weighted accuracy
levels. We derive a quantitative finite-cutoff bound from the actual
superlinear growth of the starting logarithms.

## Main declarations

* Results: `accuracy_linear_lower`, `accuracy_weighted_sum`, `accuracy_small_coefficient`, `power_accuracy_growth`, `accuracy_infinite`, `accuracy_series`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

/-- Multiplicity of the t-th update is at most 2^t. -/
theorem level_multiplicity (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

/-- Uniform geometric bound at ratio at most 1/2. -/
theorem geometric_half (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1/2) :
    (∑ j ∈ Finset.range n, r^j) ≤ 2*(1-r^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr n)
    linarith

/-- If the transformed accuracy u doubles at every level and is
nonnegative initially, then u_n >= (n+1)u_0. -/
theorem accuracy_linear_lower (u : ℕ → ℝ) (h0 : 0 ≤ u 0)
    (hg : ∀ n, 2*u n ≤ u (n+1)) (n : ℕ) :
    ((n:ℝ)+1)*u 0 ≤ u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ)*u 0 := mul_nonneg (by positivity) h0
    push_cast
    linarith [hg n]

/-- A doubling transformed log yields a weighted finite-cutoff bound
uniform in N. The factor (t+1) is the paper's O(t) multiplicity. The large starting logarithm condition is u_0
>= 3. -/
theorem accuracy_weighted_sum (u : ℕ → ℝ) (h0 : 3 ≤ u 0)
    (hg : ∀ n, 2*u n ≤ u (n+1)) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n:ℝ)+1)*Real.exp (-u n)) ≤
      2*Real.exp (-u 0) := by
  let r := Real.exp (-u 0)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr4 : r ≤ 1/4 := by
    have h : 4 ≤ Real.exp (u 0) := by linarith [Real.add_one_le_exp (u 0)]
    dsimp [r]
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hterm (n : ℕ) : ((n:ℝ)+1)*Real.exp (-u n) ≤ r*(2*r)^n := by
    have hu := accuracy_linear_lower u (by linarith) hg n
    have hex : Real.exp (-u n) ≤ r^(n+1) := by
      have h := Real.exp_le_exp.mpr (show -u n ≤ ((n:ℝ)+1)*(-u 0) by linarith)
      have he : Real.exp (((n:ℝ)+1)*(-u 0)) = r^(n+1) := by
        rw [← Nat.cast_succ, Real.exp_nat_mul]
      rwa [he] at h
    have hn : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast level_multiplicity n
    calc
      _ ≤ ((n:ℝ)+1)*r^(n+1) := mul_le_mul_of_nonneg_left hex (by positivity)
      _ ≤ (2:ℝ)^n*r^(n+1) := mul_le_mul_of_nonneg_right hn (pow_nonneg hr _)
      _ = r*(2*r)^n := by rw [pow_succ, mul_pow]; ring
  calc
    _ ≤ ∑ n ∈ Finset.range N, r*(2*r)^n := Finset.sum_le_sum (fun n _ => hterm n)
    _ = r*(∑ n ∈ Finset.range N, (2*r)^n) := by rw [Finset.mul_sum]
    _ ≤ r*2 := by
      apply mul_le_mul_of_nonneg_left _ hr
      have h := geometric_half N (2*r) (by positivity) (by linarith)
      linarith [pow_nonneg (show 0 ≤ 2*r by positivity) N]
    _ = 2*Real.exp (-u 0) := by simp [r, mul_comm]

/-- The small-coefficient target can be achieved uniformly in cutoff
with the explicit sufficient starting bound u_0 >= max(3, 2/c). This avoids assuming convergence or vanishing
of the series. -/
theorem accuracy_small_coefficient (u : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (h0 : 3 ≤ u 0) (hstart : 2/c ≤ u 0)
    (hg : ∀ n, 2*u n ≤ u (n+1)) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n:ℝ)+1)*Real.exp (-u n)) ≤ c := by
  have h := accuracy_weighted_sum u h0 hg N
  have he : 2/c ≤ Real.exp (u 0) := by linarith [Real.add_one_le_exp (u 0)]
  have hh : 2 ≤ Real.exp (u 0)*c := (div_le_iff₀ hc).mp he
  have hsmall : 2*Real.exp (-u 0) ≤ c := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  exact h.trans hsmall

/-- For the paper's k_{n+1}=k_n^A with A>=2, the simpler condition
k_{n+1}>=k_n^2 suffices. Transform u_n=c*k_n^theta. No analytic
parameter estimate or assumed decay of the series is used here. -/
theorem power_accuracy_growth (k : ℕ → ℝ) (c θ : ℝ)
    (hc : 0 < c) (hθ : 0 < θ) (hk : 0 < k 0)
    (hstart : 2 ≤ (k 0)^θ)
    (hstep : ∀ n, (k n)^2 ≤ k (n+1)) :
    ∀ n, 2*(c*(k n)^θ) ≤ c*(k (n+1))^θ := by
  have hpos : ∀ n, 0 < k n := by
    intro n
    induction n with
    | zero => exact hk
    | succ n ih => exact (sq_pos_of_pos ih).trans_le (hstep n)
  have hp (n : ℕ) : ((k n)^θ)^2 ≤ (k (n+1))^θ := by
    have h := Real.rpow_le_rpow (sq_nonneg (k n)) (hstep n) hθ.le
    rw [pow_two, Real.mul_rpow (hpos n).le (hpos n).le] at h
    simpa [pow_two] using h
  have hlarge : ∀ n, 2 ≤ (k n)^θ := by
    intro n
    induction n with
    | zero => exact hstart
    | succ n ih => nlinarith [hp n, sq_nonneg ((k n)^θ-2)]
  intro n
  have hsq : 2*(k n)^θ ≤ ((k n)^θ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (k n)^θ from Real.rpow_nonneg (hpos n).le _) (sub_nonneg.mpr (hlarge n))]
  have h := mul_le_mul_of_nonneg_left (hsq.trans (hp n)) hc.le
  linarith

/-- Extend the finite-cutoff estimate to the nonnegative infinite sum; ENNReal distinguishes a divergent series
from a zero-valued real tsum. -/
theorem accuracy_infinite (u : ℕ → ℝ) (h0 : 3 ≤ u 0)
    (hg : ∀ n, 2*u n ≤ u (n+1)) :
    (∑' n : ℕ, ENNReal.ofReal (((n:ℝ)+1)*Real.exp (-u n))) ≤
      ENNReal.ofReal (2*Real.exp (-u 0)) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let N := (∑ n ∈ S, n)+1
  have hsub : S ⊆ Finset.range N := by
    intro n hn
    apply Finset.mem_range.mpr
    have hle : n ≤ ∑ j ∈ S, j := Finset.single_le_sum (fun j _ => Nat.zero_le j) hn
    exact Nat.lt_succ_of_le hle
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)).trans
    (accuracy_weighted_sum u h0 hg N)

/-- Real-series convergence and bound for the powered accuracy
sequence. The positive lower bound on k0 is an adjustable start choice. -/
theorem accuracy_series (k : ℕ → ℝ) (c θ : ℝ)
    (hc : 0 < c) (hθ : 0 < θ) (hk : 0 < k 0)
    (hstart : 2 ≤ (k 0)^θ) (hlarge : 3 ≤ c*(k 0)^θ)
    (hstep : ∀ n, (k n)^2 ≤ k (n+1)) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*Real.exp (-c*(k n)^θ)) ∧
    (∑' n : ℕ, ((n:ℝ)+1)*Real.exp (-c*(k n)^θ)) ≤
      2*Real.exp (-c*(k 0)^θ) := by
  let f : ℕ → ℝ := fun n => ((n:ℝ)+1)*Real.exp (-c*(k n)^θ)
  let u : ℕ → ℝ := fun n => c*(k n)^θ
  have hpos : ∀ n, 0 ≤ f n := fun n => by dsimp [f]; positivity
  have h := accuracy_infinite u hlarge
    (power_accuracy_growth k c θ hc hθ hk hstart hstep)
  have he : (∑' n : ℕ, ENNReal.ofReal (f n)) ≤
      ENNReal.ofReal (2*Real.exp (-c*(k 0)^θ)) := by
    simpa [f, u, neg_mul] using h
  have hfinite : (∑' n : ℕ, ENNReal.ofReal (f n)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt he ENNReal.ofReal_lt_top)
  have hs : Summable f := by
    have hf : (fun n : ℕ => (ENNReal.ofReal (f n)).toReal) = f := by
      funext n
      exact ENNReal.toReal_ofReal (hpos n)
    rw [← hf]
    exact ENNReal.summable_toReal hfinite
  refine ⟨hs, ?_⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [← ENNReal.ofReal_tsum_of_nonneg hpos hs,
    ENNReal.toReal_ofReal (tsum_nonneg hpos), ENNReal.toReal_ofReal (by positivity)] at hh
  exact hh

end TrilinearHilbert
