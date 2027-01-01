/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section04.Lemma4_3
import TrilinearHilbert.Section04.Lemma4_5

/-!
# Lemma 4.4 (chart expansion) for the splitting of Lemma 4.3 (pp. 18–20)

## Contents

1. Quadratic phases on a bounded box, and Fourier series with explicit truncation
2. Lemma 4.4 (chart expansion) for the splitting of Lemma 4.3 (pp. 18–20)
-/

/-!
# Quadratic phases on a bounded box, and Fourier series with explicit truncation

Used in Lemma 4.4 and in the second part of Lemma 4.6.

* `quad_at` — the derivatives of `e(β(z,z))` on a ball are bounded by the Gevrey envelope;
* `Gev.mul_local` — an amplitude supported in that ball may be multiplied by such a phase;
* `box_expansion` — the Fourier series of an amplitude supported in a box, at period `L`;
* `trunc_series` — truncation of a series with the shell bounds, with the size of the tail;
* `exists_two_pow` — choice of the truncation index.
-/

namespace TrilinearHilbert.Manuscript.Chart

open Finset
open scoped Real

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every derivative of `e(t)` of order `i` is at most `7^i`. -/
theorem ep_deriv_le (i : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ i ep t‖ ≤ 7 ^ i := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ep_iteratedDeriv]
  show ‖(((2 * π : ℝ) : ℂ) * Complex.I) ^ i * ep t‖ ≤ _
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  rw [norm_mul, ep_norm, mul_one, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hπ]
  exact pow_le_pow_left₀ hπ (by linarith [Real.pi_lt_d2]) i

/-- Every derivative of the identity is at most `1 + ‖x‖`. -/
theorem id_deriv_le (i : ℕ) (x : E) : ‖iteratedFDeriv ℝ i (fun y : E => y) x‖ ≤ 1 + ‖x‖ := by
  have hx := norm_nonneg x
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero]
    linarith
  · rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (fun y : E => y) = fun _ => ContinuousLinearMap.id ℝ E := by
      funext y
      exact (hasFDerivAt_id y).fderiv
    rw [e]
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le.trans (by linarith)
    · rw [iteratedFDeriv_succ_const]
      refine (le_of_eq ?_).trans (by linarith : (0 : ℝ) ≤ 1 + ‖x‖)
      simp

theorem quad_contDiff (β : E →L[ℝ] E →L[ℝ] ℝ) (n : ℕ) : ContDiff ℝ n fun y => β y y :=
  β.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

/-- The rate of a quadratic phase of size `M` on the ball of radius `R`. -/
def quadK (M R : ℝ) : ℝ := 7 * (2 * (1 + M) * (1 + R) ^ 2)

theorem one_le_quadK {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) : 1 ≤ quadK M R := by
  have h1 : (1 : ℝ) ≤ (1 + R) ^ 2 := one_le_pow₀ (by linarith)
  unfold quadK
  nlinarith [mul_nonneg hM (by linarith : (0 : ℝ) ≤ (1 + R) ^ 2)]

/-- **Derivatives of a quadratic phase on a ball.** -/
theorem quad_at {g : ℕ} (hg : 1 ≤ g) (β : E →L[ℝ] E →L[ℝ] ℝ) {M R : ℝ} (hM : ‖β‖ ≤ M) (hR : 0 ≤ R)
    {x : E} (hx : ‖x‖ ≤ R) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => ep (β y y)) x‖ ≤ (quadK M R * ((n : ℝ) + 1)) ^ (g * (n + 1)) := by
  have hM0 : 0 ≤ M := (norm_nonneg β).trans hM
  set K : ℝ := (1 + M) * (1 + R) ^ 2 with hK
  have hR2 : (1 : ℝ) ≤ (1 + R) ^ 2 := one_le_pow₀ (by linarith)
  have hK1 : 1 ≤ K := by nlinarith
  have hMK : M * ((1 + R) * (1 + R)) ≤ K := by
    rw [hK, pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- derivatives of the quadratic form
  have hq : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun y => β y y) x‖ ≤ (2 * K) ^ i := by
    intro i hi _
    have h1 := β.norm_iteratedFDeriv_le_of_bilinear (f := fun y : E => y) (g := fun y : E => y)
      (N := (i : ℕ)) contDiff_id contDiff_id x (n := i) le_rfl
    have h2 : ∑ j ∈ range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (fun y : E => y) x‖ * ‖iteratedFDeriv ℝ (i - j) (fun y : E => y) x‖ ≤
          2 ^ i * ((1 + R) * (1 + R)) := by
      have h3 : ∑ j ∈ range (i + 1), (i.choose j : ℝ) = 2 ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      rw [← h3, sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact mul_le_mul ((id_deriv_le j x).trans (by linarith))
        ((id_deriv_le (i - j) x).trans (by linarith)) (norm_nonneg _) (by linarith)
    have h4 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    calc ‖iteratedFDeriv ℝ i (fun y => β y y) x‖ ≤ ‖β‖ * _ := h1
      _ ≤ M * (2 ^ i * ((1 + R) * (1 + R))) :=
          mul_le_mul hM h2 (sum_nonneg fun j _ => by positivity) hM0
      _ = 2 ^ i * (M * ((1 + R) * (1 + R))) := by ring
      _ ≤ 2 ^ i * K := mul_le_mul_of_nonneg_left hMK (by positivity)
      _ ≤ 2 ^ i * K ^ i := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc K = K ^ 1 := (pow_one K).symm
            _ ≤ K ^ i := pow_le_pow_right₀ hK1 hi
      _ = (2 * K) ^ i := (mul_pow _ _ _).symm
  have he : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i ep (β x x)‖ ≤ 7 ^ n := fun i hi =>
    (ep_deriv_le i _).trans (pow_le_pow_right₀ (by norm_num) hi)
  have h5 := norm_iteratedFDeriv_comp_le (g := ep) (f := fun y => β y y) (N := (n : ℕ))
    (ep_contDiff n) (quad_contDiff β n) le_rfl x he hq
  have hfac : (n.factorial : ℝ) ≤ ((n : ℝ) + 1) ^ n := by
    have h6 : (n.factorial : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow n
    rw [Nat.cast_pow] at h6
    exact h6.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) n)
  have hqK : quadK M R = 7 * (2 * K) := by
    unfold quadK
    rw [hK]
    ring
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbase : 1 ≤ quadK M R * ((n : ℝ) + 1) := by
    have := one_le_quadK hM0 hR
    nlinarith
  calc _ ≤ (n.factorial : ℝ) * 7 ^ n * (2 * K) ^ n := h5
    _ ≤ ((n : ℝ) + 1) ^ n * 7 ^ n * (2 * K) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)
    _ = (quadK M R * ((n : ℝ) + 1)) ^ n := by
        rw [hqK, ← mul_pow, ← mul_pow]
        congr 1
        ring
    _ ≤ _ := pow_le_pow_right₀ hbase (le_exponent hg n)

/-- **Multiplication by a factor controlled only on the support.** -/
theorem Gev.mul_local {g : ℕ} (hg : 1 ≤ g) {A B R : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) {f h : E → ℂ}
    (hf : Gev g A f) (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (hh : ∀ n : ℕ, ContDiff ℝ n h)
    (hb : ∀ x, ‖x‖ ≤ R → ∀ k : ℕ, ‖iteratedFDeriv ℝ k h x‖ ≤
      (B * ((k : ℝ) + 1)) ^ (g * (k + 1))) : Gev g (4 * A * B) fun x => f x * h x := by
  refine ⟨fun n => (hf.1 n).mul (hh n), fun n x => ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact mul_at hg hA hB hf.1 hh (fun k => hf.2 k x) (hb x hx) n
  · have hopen : IsOpen {y : E | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hev : (fun y => f y * h y) =ᶠ[nhds x] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds (not_le.1 hx)] with y hy
      have : f y = 0 := by
        by_contra h0
        exact absurd (hs y h0) (not_le.2 hy)
      rw [this, zero_mul]
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    have h0 : ‖iteratedFDeriv ℝ n (fun _ : E => (0 : ℂ)) x‖ = 0 := by
      rcases n with _ | n
      · rw [norm_iteratedFDeriv_zero, norm_zero]
      · rw [iteratedFDeriv_succ_const]
        exact norm_zero
    rw [h0]
    positivity

end General

/-! ### Fourier series at period `L` -/

section Series

variable {J : Type*} [Fintype J]

/-- **Expansion of an amplitude supported in a box**, with period `L > 4R` in each coordinate. -/
theorem box_expansion {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 ≤ A) {Φ : (J → ℝ) → ℂ} (hΦ : Gev g A Φ)
    {R L : ℕ} (hs : ∀ z, Φ z ≠ 0 → ∀ j, |z j| ≤ R) (hL : 4 * R < L) :
    ∃ c : (Fin (Fintype.card J + 1) → ℤ) → ℂ,
      (∀ q n, ∑ v : PhaseShell (Fintype.card J + 1) n, ‖c v.1‖ ≤
        shellK g (A * L) (Fintype.card J) q / ((2 : ℝ) ^ n) ^ q) ∧
      ∀ x : J → ℝ, HasSum (fun ν => c ν * ∏ j, ep ((ν (emb j) : ℝ) * x j))
        (Φ fun j => (L : ℝ) * (x j - (round (x j) : ℝ))) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hn : ‖(L : ℝ) • ContinuousLinearMap.id ℝ (J → ℝ)‖ ≤ L := by
    rw [norm_smul, Real.norm_of_nonneg hL0.le]
    calc (L : ℝ) * ‖ContinuousLinearMap.id ℝ (J → ℝ)‖ ≤ L * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hL0.le
      _ = L := mul_one _
  have h1 := hΦ.comp_affine hg hA hL1 _ hn 0
  set Φ' : (J → ℝ) → ℂ := fun z => Φ (((L : ℝ) • ContinuousLinearMap.id ℝ (J → ℝ)) z + 0) with hΦ'
  have hval : ∀ z, Φ' z = Φ fun j => (L : ℝ) * z j := fun z => by
    simp only [hΦ']
    rw [add_zero]
    rfl
  have hsupp : ∀ z, Φ' z ≠ 0 → ∀ j, |z j| < 1 / 4 := by
    intro z hz j
    rw [hval] at hz
    have h2 : |(L : ℝ) * z j| ≤ R := hs _ hz j
    rw [abs_mul, abs_of_pos hL0] at h2
    have h3 : 4 * (R : ℝ) < L := by exact_mod_cast hL
    by_contra h4
    have h5 := mul_le_mul_of_nonneg_left (not_lt.1 h4) hL0.le
    linarith
  obtain ⟨c, c1, _, c3⟩ := fourier_expansion hg (mul_nonneg hA hL0.le) (periodize_gev h1 hsupp)
    (periodize_periodic Φ')
  refine ⟨c, c1, fun x => ?_⟩
  have h2 := c3 x
  have h3 : periodize Φ' x = Φ fun j => (L : ℝ) * (x j - (round (x j) : ℝ)) := hval _
  rwa [h3] at h2

/-- The box of Fourier indices of size at most `2^n₀`. -/
def zbox (D n₀ : ℕ) : Finset (Fin D → ℤ) := Fintype.piFinset fun _ => Icc (-(2 ^ n₀)) (2 ^ n₀)

theorem zbox_card (D n₀ : ℕ) : (zbox D n₀).card = (2 * 2 ^ n₀ + 1) ^ D := by
  unfold zbox
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  have : (0 : ℤ) < 2 ^ n₀ := by positivity
  have h2 : ((2 ^ n₀ : ℕ) : ℤ) = 2 ^ n₀ := by push_cast; rfl
  omega

theorem zbox_mem {D n₀ : ℕ} {ν : Fin D → ℤ} (h : ν ∈ zbox D n₀) (j : Fin D) :
    |(ν j : ℝ)| ≤ 2 ^ n₀ := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 (Fintype.mem_piFinset.1 h j)
  have h3 : |ν j| ≤ 2 ^ n₀ := abs_le.2 ⟨h1, h2⟩
  exact_mod_cast h3

/-- **Truncation**: with the shell bound of power two, the sum over `zbox` has mass at most `2K`
and error at most `2K / 2^n₀`. -/
theorem trunc_series {D : ℕ} {c : (Fin D → ℤ) → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, ∑ v : PhaseShell D n, ‖c v.1‖ ≤ K / ((2 : ℝ) ^ n) ^ 2) (n₀ : ℕ)
    {e : (Fin D → ℤ) → ℂ} (he : ∀ ν, ‖e ν‖ = 1) {s : ℂ} (hs : HasSum (fun ν => c ν * e ν) s) :
    ∑ ν ∈ zbox D n₀, ‖c ν‖ ≤ 2 * K ∧
      ‖s - ∑ ν ∈ zbox D n₀, c ν * e ν‖ ≤ 2 * K / 2 ^ n₀ := by
  classical
  have h2n : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ (by norm_num)
  have hinv : ∀ n : ℕ, (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := fun n => by
    rw [one_div, inv_pow, one_div]
  -- total mass
  have hall := lattice_summable D c K (1 / 2) hK (by norm_num) le_rfl fun n => by
    refine (h n).trans ?_
    rw [hinv, mul_one_div]
    refine div_le_div_of_nonneg_left hK (by positivity) ?_
    calc (2 : ℝ) ^ n = (2 ^ n) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ n) ^ 2 := pow_le_pow_right₀ (h2n n) (by norm_num)
  refine ⟨(hall.1.sum_le_tsum _ fun ν _ => norm_nonneg _).trans hall.2, ?_⟩
  -- the tail
  set c' : (Fin D → ℤ) → ℂ := fun ν => if ν ∈ zbox D n₀ then 0 else c ν with hc'
  have htail := lattice_summable D c' (K / 2 ^ n₀) (1 / 2) (by positivity) (by norm_num)
    le_rfl fun n => by
      by_cases hn : n < n₀
      · have h0 : ∀ v : PhaseShell D n, ‖c' v.1‖ = 0 := by
          intro v
          have hv : v.1 ∈ zbox D n₀ := by
            refine Fintype.mem_piFinset.2 fun j => mem_Icc.2 (abs_le.1 ?_)
            have h1 := coordinate_bound v j
            have h3 : 2 ^ (n + 1) ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by norm_num) hn
            have h4 : (v.1 j).natAbs ≤ 2 ^ n₀ := by omega
            rw [← Int.natCast_natAbs]
            exact_mod_cast h4
          simp only [hc']
          rw [if_pos hv, norm_zero]
        rw [sum_congr rfl fun v _ => h0 v, sum_const_zero]
        positivity
      · refine (sum_le_sum fun v _ => ?_).trans ((h n).trans ?_)
        · simp only [hc']
          split_ifs
          · rw [norm_zero]
            exact norm_nonneg _
          · exact le_rfl
        · rw [hinv, mul_one_div, div_div, pow_two]
          refine div_le_div_of_nonneg_left hK (by positivity) ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (not_lt.1 hn))
            (by positivity)
  have hfin : HasSum (fun ν => (if ν ∈ zbox D n₀ then c ν else 0) * e ν)
      (∑ ν ∈ zbox D n₀, c ν * e ν) := by
    have h1 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := zbox D n₀)
      (f := fun ν => (if ν ∈ zbox D n₀ then c ν else 0) * e ν) fun ν hν => by
        rw [if_neg hν, zero_mul]
    have h3 : ∑ ν ∈ zbox D n₀, (if ν ∈ zbox D n₀ then c ν else 0) * e ν =
        ∑ ν ∈ zbox D n₀, c ν * e ν := sum_congr rfl fun ν hν => by rw [if_pos hν]
    rwa [h3] at h1
  have hdiff := hs.sub hfin
  have hd : HasSum (fun ν => c' ν * e ν) (s - ∑ ν ∈ zbox D n₀, c ν * e ν) := by
    refine hdiff.congr_fun fun ν => ?_
    simp only [hc']
    split_ifs
    · rw [zero_mul, sub_self]
    · rw [zero_mul, sub_zero]
  rw [← hd.tsum_eq]
  have hsn : Summable fun ν => ‖c' ν * e ν‖ :=
    htail.1.congr fun ν => by rw [norm_mul, he, mul_one]
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  have h5 : ∑' ν, ‖c' ν * e ν‖ = ∑' ν, ‖c' ν‖ := tsum_congr fun ν => by rw [norm_mul, he, mul_one]
  rw [h5]
  refine htail.2.trans (le_of_eq ?_)
  ring

theorem exists_two_pow {x : ℝ} (hx : 1 ≤ x) : ∃ n : ℕ, x ≤ 2 ^ n ∧ (2 : ℝ) ^ n ≤ 2 * x := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, h2.le, ?_⟩
  rw [pow_succ]
  linarith

theorem shellK_nonneg {g : ℕ} {A : ℝ} (hA : 0 ≤ A) (D q : ℕ) : 0 ≤ shellK g A D q := by
  have h := gB_nonneg (g := g) hA
  have h1 := h 0
  have h2 := h (D + 1 + q)
  unfold shellK
  positivity

end Series

end

end TrilinearHilbert.Manuscript.Chart

/-!
# Lemma 4.4 (chart expansion) for the splitting of Lemma 4.3 (pp. 18–20)

`Section04/Charts.lean` treats this lemma in other coordinates.  Here it is proved in the
notation of `lemma_4_3`, so that the two can be combined.

Let `Ps = Q` be the slow projection, `u_s = Q u`, `u_f = u - u_s`, and suppose `|u_s| ≤ S`.

* `phase_term` — the phase of one lattice term, split as on p. 19;
* `amp4` — the amplitude in the variables `(s, w)`: cutoffs, equality cutoff and bounded phase;
  `amp4_gev` is its Gevrey bound;
* `class_sum` — the lattice sum over residue classes modulo `L`.  The paper takes the classes
  modulo `P₀`; with a larger multiple `L` of `P₀` only one member of each class is active;
* **`lemma_4_4`** — `∑ χ(u-n) e(uᵀC(u-n)) = e(½ uᵀCu + ½ sk(u_f, u_s)) ∑_{k,a} … `, each summand
  being an absolutely convergent series of characters of `(u_s, u)`;
* `freq`, `freq_apply`, `freq_height` — the frequencies are rational of bounded height.
-/

namespace TrilinearHilbert.Manuscript.Weyl

open MeasureTheory Finset Matrix TagPath Cramer Chart
open scoped Classical Real

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ### The phase of one term -/

/-- **The two splittings of p. 19**, for one lattice term. -/
theorem phase_term (C Q : Matrix ι ι ℚ) (u n : ι → ℝ)
    (hiso : ∀ x x' : ι → ℝ, sk C (x - rm Q *ᵥ x) (x' - rm Q *ᵥ x') = 0) :
    bf C u (u - n) =
      (1 / 2 * bf C u u + 1 / 2 * sk C (u - rm Q *ᵥ u) (rm Q *ᵥ u)) + -(1 / 2 * bf C n n) +
        -(1 / 2 * sk C (u - rm Q *ᵥ u) (rm Q *ᵥ n)) +
          (1 / 2 * bf C (u - n) (u - n) + 1 / 2 * sk C (rm Q *ᵥ u) (u - n)) := by
  set us := rm Q *ᵥ u with hus
  set ns := rm Q *ᵥ n with hns
  have h1 : sk C (u - us) (u - n) = sk C (u - us) us - sk C (u - us) ns := by
    have h2 := hiso u (u - n)
    rw [mulVec_sub, ← hus, ← hns] at h2
    have h3 := sk_sub_right C (u - us) (u - n) (us - ns)
    have h4 := sk_sub_right C (u - us) us ns
    linarith
  have h3 : sk C u (u - n) = sk C (u - us) (u - n) + sk C us (u - n) := by
    rw [← sk_add_left, sub_add_cancel]
  have h4 : sk C u (u - n) = bf C u (u - n) - bf C (u - n) u := rfl
  have h5 : bf C (u - n) (u - n) = bf C u u - bf C u n - bf C n u + bf C n n := by
    simp only [bf_sub_left, bf_sub_right]
    ring
  have h6 : bf C u (u - n) = bf C u u - bf C u n := bf_sub_right C u u n
  have h7 : bf C (u - n) u = bf C u u - bf C n u := bf_sub_left C u n u
  linarith

theorem ep_add4 (a b c d : ℝ) : ep (a + b + c + d) = ep a * ep b * ep c * ep d := by
  rw [ep_add (a + b + c) d, ep_add (a + b) c, ep_add a b]

/-! ### The amplitude -/

/-- The bounded quadratic phase `½ wᵀCw + ½ sk(s, w)` as a bilinear form in `(s, w)`. -/
def bil (C : Matrix ι ι ℚ) : (ι ⊕ ι → ℝ) →ₗ[ℝ] (ι ⊕ ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun z z' => 1 / 2 * bf C (fun j => z (Sum.inr j)) (fun j => z' (Sum.inr j)) +
      1 / 2 * sk C (fun j => z (Sum.inl j)) (fun j => z' (Sum.inr j)))
    (fun x y z => by
      have h1 := Identities.bf_add_left' C (fun j => x (Sum.inr j)) (fun j => y (Sum.inr j))
        fun j => z (Sum.inr j)
      have h2 := sk_add_left C (fun j => x (Sum.inl j)) (fun j => y (Sum.inl j))
        fun j => z (Sum.inr j)
      show 1 / 2 * bf C ((fun j => x (Sum.inr j)) + fun j => y (Sum.inr j)) _ +
        1 / 2 * sk C ((fun j => x (Sum.inl j)) + fun j => y (Sum.inl j)) _ = _
      rw [h1, h2]
      ring)
    (fun s x z => by
      have h1 := bf_smul_left C s (fun j => x (Sum.inr j)) fun j => z (Sum.inr j)
      have h2 := sk_smul_left C s (fun j => x (Sum.inl j)) fun j => z (Sum.inr j)
      show 1 / 2 * bf C (s • fun j => x (Sum.inr j)) _ + 1 / 2 * sk C (s • fun j => x (Sum.inl j)) _ =
        s * _
      rw [h1, h2]
      ring)
    (fun x y z => by
      have h1 := Identities.bf_add_right' C (fun j => x (Sum.inr j)) (fun j => y (Sum.inr j))
        fun j => z (Sum.inr j)
      have h2 := sk_add_right C (fun j => x (Sum.inl j)) (fun j => y (Sum.inr j))
        fun j => z (Sum.inr j)
      show 1 / 2 * bf C _ ((fun j => y (Sum.inr j)) + fun j => z (Sum.inr j)) +
        1 / 2 * sk C _ ((fun j => y (Sum.inr j)) + fun j => z (Sum.inr j)) = _
      rw [h1, h2]
      ring)
    (fun s x z => by
      have h1 := bf_smul_right C s (fun j => x (Sum.inr j)) fun j => z (Sum.inr j)
      have h2 := sk_smul_right C s (fun j => x (Sum.inl j)) fun j => z (Sum.inr j)
      show 1 / 2 * bf C _ (s • fun j => z (Sum.inr j)) + 1 / 2 * sk C _ (s • fun j => z (Sum.inr j)) =
        s * _
      rw [h1, h2]
      ring)

theorem bil_bound {C : Matrix ι ι ℚ} {H : ℕ} (hH : ∀ i j, BH H (C i j)) (z z' : ι ⊕ ι → ℝ) :
    ‖bil C z z'‖ ≤ 2 * ((Fintype.card ι : ℝ) ^ 2 * H) * ‖z‖ * ‖z'‖ := by
  have hC : ∀ i j, |(C i j : ℝ)| ≤ (H : ℝ) := fun i j => TagPath.BH_abs (hH i j)
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hz : ∀ (z : ι ⊕ ι → ℝ) j, |z j| ≤ ‖z‖ := fun z j => norm_le_pi_norm z j
  have h1 := bf_bound C hH0 (norm_nonneg z) hC (x := fun j => z (Sum.inr j))
    (y := fun j => z' (Sum.inr j)) (fun j => hz z _) fun j => hz z' _
  have h2 := sk_bound C hH0 (norm_nonneg z) (norm_nonneg z') hC (x := fun j => z (Sum.inl j))
    (y := fun j => z' (Sum.inr j)) (fun j => hz z _) fun j => hz z' _
  rw [Real.norm_eq_abs]
  show |1 / 2 * bf C (fun j => z (Sum.inr j)) (fun j => z' (Sum.inr j)) +
    1 / 2 * sk C (fun j => z (Sum.inl j)) (fun j => z' (Sum.inr j))| ≤ _
  set T : ℝ := (Fintype.card ι : ℝ) ^ 2 * (‖z‖ * (H * ‖z'‖)) with hT
  have hT0 : 0 ≤ T := by positivity
  have e : 2 * ((Fintype.card ι : ℝ) ^ 2 * H) * ‖z‖ * ‖z'‖ = 2 * T := by
    rw [hT]
    ring
  rw [e]
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The continuous version of `bil`. -/
def bilC (C : Matrix ι ι ℚ) {H : ℕ} (hH : ∀ i j, BH H (C i j)) :
    (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) →L[ℝ] ℝ :=
  (bil C).mkContinuous₂ _ (bil_bound hH)

theorem bilC_apply (C : Matrix ι ι ℚ) {H : ℕ} (hH : ∀ i j, BH H (C i j)) (z : ι ⊕ ι → ℝ) :
    bilC C hH z z = 1 / 2 * bf C (fun j => z (Sum.inr j)) (fun j => z (Sum.inr j)) +
      1 / 2 * sk C (fun j => z (Sum.inl j)) (fun j => z (Sum.inr j)) := rfl

theorem bilC_norm (C : Matrix ι ι ℚ) {H : ℕ} (hH : ∀ i j, BH H (C i j)) :
    ‖bilC C hH‖ ≤ 2 * ((Fintype.card ι : ℝ) ^ 2 * H) :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- The equality cutoff `E(s - Q w - k/q₀)`, before the shift by `k`. -/
def eqL (Q : Matrix ι ι ℚ) (q₀ : ℕ) : (ι ⊕ ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (q₀ : ℝ) • (resL Sum.inl - (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (rm Q))).comp
    (resL Sum.inr))

theorem eqL_apply (Q : Matrix ι ι ℚ) (q₀ : ℕ) (z : ι ⊕ ι → ℝ) (i : ι) :
    eqL Q q₀ z i = q₀ * (z (Sum.inl i) - (rm Q *ᵥ fun j => z (Sum.inr j)) i) := rfl

theorem eqL_norm {Q : Matrix ι ι ℚ} {K : ℕ} (hQ : ∀ i j, BH K (Q i j)) (q₀ : ℕ) :
    ‖eqL Q q₀‖ ≤ q₀ * (1 + Fintype.card ι * K) := by
  have hq : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg q₀
  have hM : ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin (rm Q))‖ ≤ Fintype.card ι * K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    have h := mulVec_bound Q (Nat.cast_nonneg K) (fun i j => TagPath.BH_abs (hQ i j))
      (x := x) (X := ‖x‖) (fun j => norm_le_pi_norm x j) i
    rw [mul_assoc]
    exact h
  unfold eqL
  rw [norm_smul, Real.norm_of_nonneg hq]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (resL_norm _) ?_)) hq
  calc _ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin (rm Q))‖ * ‖resL (Sum.inr : ι → ι ⊕ ι)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Fintype.card ι * K) * 1 :=
        mul_le_mul hM (resL_norm _) (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

/-- **The amplitude** in the variables `z = (s, w)`, for the lattice value `k/q₀` of `Q n`. -/
def amp4 (C Q : Matrix ι ι ℚ) (χ : (ι → ℝ) → ℂ) (S q₀ : ℕ) (k : ι → ℤ) (z : ι ⊕ ι → ℝ) : ℂ :=
  bump (fun j => (1 / (S : ℝ)) * z (Sum.inl j)) *
    (χ (fun j => z (Sum.inr j)) * rho (eqL Q q₀ z - lat k)) *
      ep (1 / 2 * bf C (fun j => z (Sum.inr j)) (fun j => z (Sum.inr j)) +
        1 / 2 * sk C (fun j => z (Sum.inl j)) (fun j => z (Sum.inr j)))

/-- The support radius. -/
def rad4 (S H : ℕ) : ℕ := 2 * S + H

theorem amp4_support {C Q : Matrix ι ι ℚ} {χ : (ι → ℝ) → ℂ} {S H q₀ : ℕ} (hS : 1 ≤ S)
    (hs : Supp χ H) {k : ι → ℤ} {z : ι ⊕ ι → ℝ} (h : amp4 C Q χ S q₀ k z ≠ 0) (j : ι ⊕ ι) :
    |z j| ≤ rad4 S H := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have h1 := left_ne_zero_of_mul h
  have hr : ((rad4 S H : ℕ) : ℝ) = 2 * S + H := by
    unfold rad4
    push_cast
    ring
  rw [hr]
  rcases j with j | j
  · have h2 : |1 / (S : ℝ) * z (Sum.inl j)| ≤ 2 := bump_support (left_ne_zero_of_mul h1) j
    rw [abs_mul, abs_of_pos (one_div_pos.2 hS0), one_div_mul_eq_div, div_le_iff₀ hS0] at h2
    linarith
  · have h2 : |z (Sum.inr j)| ≤ H := hs _ (left_ne_zero_of_mul (right_ne_zero_of_mul h1)) j
    linarith

/-- The Gevrey constant of `amp4`. -/
def ampK (D H K S q₀ : ℕ) : ℝ :=
  4 * (4 * cutC D * (4 * H * (cutC D * (q₀ * (1 + D * K))))) *
    quadK (2 * ((D : ℝ) ^ 2 * H)) (rad4 S H)

theorem one_le_ampK {D H K S q₀ : ℕ} (hH : 1 ≤ H) (hq : 1 ≤ q₀) : 1 ≤ ampK D H K S q₀ := by
  have h1 := one_le_cutC D
  have h2 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h3 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq
  have h4 : (1 : ℝ) ≤ 1 + D * K := by
    have : (0 : ℝ) ≤ (D : ℝ) * K := by positivity
    linarith
  have h5 : (1 : ℝ) ≤ q₀ * (1 + D * K) := one_le_mul_of_one_le_of_one_le h3 h4
  have h6 : (1 : ℝ) ≤ cutC D * (q₀ * (1 + D * K)) := one_le_mul_of_one_le_of_one_le h1 h5
  have h7 : (1 : ℝ) ≤ 4 * H * (cutC D * (q₀ * (1 + D * K))) :=
    one_le_mul_of_one_le_of_one_le (by linarith) h6
  have h8 : (1 : ℝ) ≤ 4 * cutC D * (4 * H * (cutC D * (q₀ * (1 + D * K)))) :=
    one_le_mul_of_one_le_of_one_le (by linarith) h7
  have h9 := one_le_quadK (M := 2 * ((D : ℝ) ^ 2 * H)) (R := rad4 S H) (by positivity)
    (Nat.cast_nonneg _)
  exact one_le_mul_of_one_le_of_one_le (by linarith) h9

theorem amp4_gev {g H K S q₀ : ℕ} (hg : 5 ≤ g) {C Q : Matrix ι ι ℚ} (hC : ∀ i j, BH H (C i j))
    (hQ : ∀ i j, BH K (Q i j)) {χ : (ι → ℝ) → ℂ} (hχ : Gev g H χ) (hs : Supp χ H) (hH : 1 ≤ H)
    (hS : 1 ≤ S) (hq : 1 ≤ q₀) (k : ι → ℤ) :
    Gev g (ampK (Fintype.card ι) H K S q₀) (amp4 C Q χ S q₀ k) := by
  have hg1 : 1 ≤ g := by omega
  set D := Fintype.card ι with hD
  have hc1 := one_le_cutC D
  have hc0 : 0 ≤ cutC D := by linarith
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hq1 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq
  have hDK : (1 : ℝ) ≤ 1 + D * K := by
    have : (0 : ℝ) ≤ (D : ℝ) * K := by positivity
    linarith
  have hKρ : (1 : ℝ) ≤ q₀ * (1 + D * K) := one_le_mul_of_one_le_of_one_le hq1 hDK
  -- the slow cutoff
  have g1 : Gev g (cutC D) fun z : ι ⊕ ι → ℝ => bump fun j => (1 / (S : ℝ)) * z (Sum.inl j) := by
    have hn : ‖(1 / (S : ℝ)) • resL (Sum.inl : ι → ι ⊕ ι)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 1 / (S : ℝ) * ‖resL (Sum.inl : ι → ι ⊕ ι)‖ ≤ 1 * 1 :=
            mul_le_mul ((div_le_one (by linarith)).2 hS1) (resL_norm _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h := (bump_gev (ι := ι) hg).comp_affine hg1 hc0 le_rfl _ hn 0
    rw [mul_one] at h
    have e : (fun z : ι ⊕ ι → ℝ => bump (((1 / (S : ℝ)) • resL (Sum.inl : ι → ι ⊕ ι)) z + 0)) =
        fun z => bump fun j => (1 / (S : ℝ)) * z (Sum.inl j) := by
      funext z
      rw [add_zero]
      rfl
    rwa [e] at h
  have g2 : Gev g H fun z : ι ⊕ ι → ℝ => χ fun j => z (Sum.inr j) :=
    pull_gev hg1 (by linarith) hχ Sum.inr
  have g3 : Gev g (cutC D * (q₀ * (1 + D * K))) fun z : ι ⊕ ι → ℝ => rho (eqL Q q₀ z - lat k) := by
    have h := (rho_gev (ι := ι) hg).comp_affine hg1 hc0 hKρ _ (eqL_norm hQ q₀) (-lat k)
    have e : (fun z : ι ⊕ ι → ℝ => rho (eqL Q q₀ z + -lat k)) =
        fun z => rho (eqL Q q₀ z - lat k) := by
      funext z
      rw [sub_eq_add_neg]
    rwa [e] at h
  have h6 : (1 : ℝ) ≤ cutC D * (q₀ * (1 + D * K)) := one_le_mul_of_one_le_of_one_le hc1 hKρ
  have h7 : (1 : ℝ) ≤ 4 * H * (cutC D * (q₀ * (1 + D * K))) :=
    one_le_mul_of_one_le_of_one_le (by linarith) h6
  have h8 : (1 : ℝ) ≤ 4 * cutC D * (4 * H * (cutC D * (q₀ * (1 + D * K)))) :=
    one_le_mul_of_one_le_of_one_le (by linarith) h7
  have g4 := g1.mul hg1 hc1 h7 (g2.mul hg1 hH1 h6 g3)
  -- multiply by the quadratic phase on the support
  have hM := bilC_norm C hC
  rw [← hD] at hM
  have hK := one_le_quadK (M := 2 * ((D : ℝ) ^ 2 * H)) (R := rad4 S H) (by positivity)
    (Nat.cast_nonneg _)
  have hsup : ∀ z : ι ⊕ ι → ℝ, bump (fun j => (1 / (S : ℝ)) * z (Sum.inl j)) *
      (χ (fun j => z (Sum.inr j)) * rho (eqL Q q₀ z - lat k)) ≠ 0 → ‖z‖ ≤ rad4 S H := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    refine amp4_support (C := C) (Q := Q) (q₀ := q₀) (k := k) hS hs ?_ j
    refine mul_ne_zero hz ?_
    rw [← norm_ne_zero_iff, ep_norm]
    exact one_ne_zero
  have h9 := g4.mul_local hg1 h8 hK hsup
    (fun n => (ep_contDiff n).comp (quad_contDiff (bilC C hC) n))
    (fun z hz n => quad_at hg1 (bilC C hC) hM (Nat.cast_nonneg _) hz n)
  exact h9

/-! ### Residue classes -/

/-- The integrality used for the residue phase: `½ nᵀCn` modulo one depends on `n` modulo `2P`. -/
theorem half_int {C : Matrix ι ι ℚ} {P L : ℕ} (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z)
    (hL : 2 * P ∣ L) (a m : ι → ℤ) :
    ∃ z : ℤ, 1 / 2 * bf C (lat fun i => a i + L * m i) (lat fun i => a i + L * m i) =
      1 / 2 * bf C (lat a) (lat a) + z := by
  obtain ⟨l, rfl⟩ := hL
  obtain ⟨z1, h1⟩ := bf_int hC (fun i => l * m i) a
  obtain ⟨z2, h2⟩ := bf_int hC (fun i => l * m i) fun i => ((2 * P * l : ℕ) : ℤ) * m i
  -- the transposed pairing
  have hC' : ∀ i j, ∃ z : ℤ, (P : ℚ) * Cᵀ i j = z := fun i j => hC j i
  obtain ⟨z3, h3⟩ := bf_int hC' (fun i => l * m i) a
  have htr : ∀ x y : ι → ℝ, bf Cᵀ x y = bf C y x := by
    intro x y
    rw [bf_eq_sum, bf_eq_sum, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    show x j * ((C i j : ℝ) * y i) = _
    ring
  rw [htr] at h3
  set v : ι → ℝ := (P : ℝ) • rl fun i => l * m i with hv
  have hdec : (lat fun i => a i + ((2 * P * l : ℕ) : ℤ) * m i) = lat a + (2 : ℝ) • v := by
    funext i
    show ((a i + ((2 * P * l : ℕ) : ℤ) * m i : ℤ) : ℝ) =
      (a i : ℝ) + 2 * ((P : ℝ) * (((l : ℤ) * m i : ℤ) : ℝ))
    push_cast
    ring
  have h2v : (lat fun i => ((2 * P * l : ℕ) : ℤ) * m i) = (2 : ℝ) • v := by
    funext i
    show ((((2 * P * l : ℕ) : ℤ) * m i : ℤ) : ℝ) = 2 * ((P : ℝ) * (((l : ℤ) * m i : ℤ) : ℝ))
    push_cast
    ring
  rw [h2v, bf_smul_right] at h2
  refine ⟨z1 + z2 + z3, ?_⟩
  have hP : ∀ x y : ι → ℝ, bf C (x + y) (x + y) = bf C x x + bf C x y + (bf C y x + bf C y y) := by
    intro x y
    rw [Identities.bf_add_left', Identities.bf_add_right', Identities.bf_add_right']
  have hs := bf_smul_right C (2:ℝ) ((2:ℝ) • v) v
  have hs2 := bf_smul_left C (2:ℝ) v v
  rw [hdec, hP, bf_smul_left C _ v (lat a), bf_smul_right C _ (lat a) v, h1, h3]
  push_cast
  linarith

/-- The residues modulo `L`. -/
def res (ι : Type*) [Fintype ι] (L : ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun _ => Ico 0 (L : ℤ)

theorem res_card (L : ℕ) : (res ι L).card = L ^ Fintype.card ι := by
  unfold res
  rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- The member of the class of `a` modulo `L` nearest to `u`. -/
def near (L : ℕ) (u : ι → ℝ) (a : ι → ℤ) : ι → ℤ :=
  fun i => a i + L * round ((u i - a i) / L)

/-- **Only the nearest member of each class is active.** -/
theorem class_sum {L H : ℕ} (hL : 2 * H < L) (u : ι → ℝ) (F : (ι → ℤ) → ℂ)
    (hF : ∀ n, F n ≠ 0 → ∀ i, |u i - n i| ≤ H) :
    ∑' n, F n = ∑ a ∈ res ι L, F (near L u a) := by
  have hL0 : (0 : ℤ) < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hmod : ∀ a ∈ res ι L, ∀ i, near L u a i % (L : ℤ) = a i := by
    intro a ha i
    obtain ⟨h1, h2⟩ := mem_Ico.1 (Fintype.mem_piFinset.1 ha i)
    unfold near
    rw [Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt h1 h2
  have hinj : Set.InjOn (near L u) (res ι L : Set (ι → ℤ)) := by
    intro a ha b hb hab
    funext i
    rw [← hmod a (mem_coe.1 ha) i, ← hmod b (mem_coe.1 hb) i, hab]
  rw [← sum_image (s := res ι L) (g := near L u) (f := F) hinj]
  refine tsum_eq_sum fun n hn => ?_
  by_contra h0
  apply hn
  have hu := hF n h0
  refine mem_image.2 ⟨fun i => n i % (L : ℤ), ?_, ?_⟩
  · exact Fintype.mem_piFinset.2 fun i => mem_Ico.2
      ⟨Int.emod_nonneg _ hL0.ne', Int.emod_lt_of_pos _ hL0⟩
  · funext i
    show n i % (L : ℤ) + L * round ((u i - ((n i % (L : ℤ) : ℤ) : ℝ)) / L) = n i
    set m := n i / (L : ℤ) with hm
    have hdiv : n i % (L : ℤ) + L * m = n i := Int.emod_add_mul_ediv _ _
    have hdivr : ((n i % (L : ℤ) : ℤ) : ℝ) = n i - L * m := by
      have : ((n i % (L : ℤ) + L * m : ℤ) : ℝ) = (n i : ℝ) := by rw [hdiv]
      push_cast at this ⊢
      linarith
    have hr : round ((u i - ((n i % (L : ℤ) : ℤ) : ℝ)) / L) = m := by
      have e : (u i - ((n i % (L : ℤ) : ℤ) : ℝ)) / L = (u i - n i) / L + (m : ℝ) := by
        rw [hdivr, show u i - ((n i : ℝ) - L * m) = (u i - n i) + L * m by ring, add_div,
          mul_div_cancel_left₀ _ hLr.ne']
      rw [e, round_add_intCast]
      have hsm : round ((u i - (n i : ℝ)) / L) = 0 := by
        obtain ⟨h1, h2⟩ := abs_le.1 (hu i)
        have h3 : 2 * (H : ℝ) < L := by exact_mod_cast hL
        refine round_eq_zero_iff.2 ⟨?_, ?_⟩
        · rw [le_div_iff₀ hLr]
          linarith
        · rw [div_lt_iff₀ hLr]
          linarith
      rw [hsm, zero_add]
    rw [hr]
    exact hdiv

/-! ### The identity -/

/-- The integer vectors with coordinates at most `N`. -/
def kbox (ι : Type*) [Fintype ι] (N : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(N : ℤ)) N

theorem kbox_card (N : ℕ) : (kbox ι N).card = (2 * N + 1) ^ Fintype.card ι := by
  unfold kbox
  rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]
  congr 1
  omega

theorem mem_kbox {N : ℕ} {k : ι → ℤ} : k ∈ kbox ι N ↔ ∀ j, |k j| ≤ (N : ℤ) := by
  unfold kbox
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun j => by rw [mem_Icc, abs_le]

/-- The range of the lattice values. -/
def nk (D H K S q₀ : ℕ) : ℕ := q₀ * (S + D * K * H)

/-- The point `(u_s / L, (u - a)/L)` at which the Fourier series is evaluated. -/
def pt4 (Q : Matrix ι ι ℚ) (L : ℕ) (u : ι → ℝ) (a : ι → ℤ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun j => (rm Q *ᵥ u) j / L) fun j => (u j - a j) / L

/-- **Lemma 4.4, the exact identity.**  The lattice sum, for `|Q u| ≤ S`, as the phase
`e(½ uᵀCu + ½ sk(u_f,u_s))` times a finite sum of periodized amplitudes with rational phases. -/
theorem lemma_4_4 {H K S q₀ P L : ℕ} {C Q : Matrix ι ι ℚ} (hQ : ∀ i j, BH K (Q i j))
    (hiso : ∀ x x' : ι → ℝ, sk C (x - rm Q *ᵥ x) (x' - rm Q *ᵥ x') = 0) (hq : 1 ≤ q₀)
    (hqQ : ∀ i j, ∃ z : ℤ, (q₀ : ℚ) * Q i j = z) (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z)
    (hPL : 2 * P ∣ L) (hL : 4 * rad4 S H < L) (hS : 1 ≤ S) {χ : (ι → ℝ) → ℂ} (hs : Supp χ H)
    (u : ι → ℝ) (hu : ∀ i, |(rm Q *ᵥ u) i| ≤ S) :
    ∑' n, termU χ C u n =
      ep (1 / 2 * bf C u u + 1 / 2 * sk C (u - rm Q *ᵥ u) (rm Q *ᵥ u)) *
        ∑ k ∈ kbox ι (nk (Fintype.card ι) H K S q₀), ∑ a ∈ res ι L,
          ep (-(1 / 2 * bf C (lat a) (lat a))) *
            ep (-(1 / 2 * sk C (u - rm Q *ᵥ u) ((1 / (q₀ : ℝ)) • lat k))) *
              amp4 C Q χ S q₀ k fun j =>
                (L : ℝ) * (pt4 Q L u a j - (round (pt4 Q L u a j) : ℝ)) := by
  set D := Fintype.card ι with hD
  set us := rm Q *ᵥ u with hus
  have hq0 : (0 : ℝ) < q₀ := by exact_mod_cast hq
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hrad : (rad4 S H : ℝ) = 2 * S + H := by
    unfold rad4
    push_cast
    ring
  have hLr' : 4 * (2 * (S : ℝ) + H) < L := by
    rw [← hrad]
    exact_mod_cast hL
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hLr : (0 : ℝ) < L := by linarith
  -- the evaluation point corresponds to `(u_s, u - n)`
  have hpt : ∀ a, (fun j => (L : ℝ) * (pt4 Q L u a j - (round (pt4 Q L u a j) : ℝ))) =
      Sum.elim us (u - lat (near L u a)) := by
    intro a
    funext j
    rcases j with j | j
    · show (L : ℝ) * (us j / L - (round (us j / L) : ℝ)) = us j
      have h0 : round (us j / L) = 0 := by
        obtain ⟨h1, h2⟩ := abs_le.1 (hu j)
        refine round_eq_zero_iff.2 ⟨?_, ?_⟩
        · rw [le_div_iff₀ hLr]
          linarith
        · rw [div_lt_iff₀ hLr]
          linarith
      rw [h0, Int.cast_zero, sub_zero, mul_div_cancel₀ _ hLr.ne']
    · show (L : ℝ) * ((u j - a j) / L - (round ((u j - a j) / L) : ℝ)) =
        u j - ((a j + (L : ℤ) * round ((u j - a j) / L) : ℤ) : ℝ)
      rw [mul_sub, mul_div_cancel₀ _ hLr.ne']
      push_cast
      ring
  -- first write each lattice term
  set pref := ep (1 / 2 * bf C u u + 1 / 2 * sk C (u - us) us) with hpref
  have hterm : ∀ n : ι → ℤ, termU χ C u n = pref *
      ∑ k ∈ kbox ι (nk D H K S q₀), ep (-(1 / 2 * bf C (lat n) (lat n))) *
        ep (-(1 / 2 * sk C (u - us) ((1 / (q₀ : ℝ)) • lat k))) *
          amp4 C Q χ S q₀ k (Sum.elim us (u - lat n)) := by
    intro n
    set w := u - lat n with hw
    have hbump : bump (fun j => (1 / (S : ℝ)) * us j) = 1 := bump_one fun j => by
      rw [abs_mul, abs_of_pos (one_div_pos.2 hS0), one_div_mul_eq_div, div_le_one hS0]
      exact hu j
    have hamp : ∀ k, amp4 C Q χ S q₀ k (Sum.elim us w) =
        χ w * rho (eqL Q q₀ (Sum.elim us w) - lat k) *
          ep (1 / 2 * bf C w w + 1 / 2 * sk C us w) := by
      intro k
      show bump (fun j => (1 / (S : ℝ)) * us j) * (χ w * rho (eqL Q q₀ (Sum.elim us w) - lat k)) *
        ep (1 / 2 * bf C w w + 1 / 2 * sk C us w) = _
      rw [hbump, one_mul]
    by_cases hχ0 : χ w = 0
    · have h1 : termU χ C u n = 0 := by
        unfold termU
        rw [← hw, hχ0, zero_mul]
      rw [h1]
      symm
      refine mul_eq_zero_of_right _ (sum_eq_zero fun k _ => ?_)
      rw [hamp, hχ0, zero_mul, zero_mul, mul_zero]
    -- the lattice value of `Q n`
    choose Z hZ using hqQ
    set k₀ : ι → ℤ := fun i => ∑ j, Z i j * n j with hk₀
    have hk₀lat : (q₀ : ℝ) • (rm Q *ᵥ lat n) = lat k₀ := by
      funext i
      show (q₀ : ℝ) * ∑ j, ((Q i j : ℚ) : ℝ) * (n j : ℝ) = ((∑ j, Z i j * n j : ℤ) : ℝ)
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have h := congrArg (fun q : ℚ => (q : ℝ)) (hZ i j)
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
      rw [← h]
      ring
    have heq : eqL Q q₀ (Sum.elim us w) = lat k₀ := by
      rw [← hk₀lat]
      funext i
      show (q₀ : ℝ) * (us i - (rm Q *ᵥ w) i) = (q₀ : ℝ) * (rm Q *ᵥ lat n) i
      rw [hw, mulVec_sub, ← hus]
      show (q₀ : ℝ) * (us i - (us i - (rm Q *ᵥ lat n) i)) = _
      ring
    have hk₀mem : k₀ ∈ kbox ι (nk D H K S q₀) := by
      refine mem_kbox.2 fun i => ?_
      have h1 : (k₀ i : ℝ) = q₀ * (us i - (rm Q *ᵥ w) i) := by
        have h2 := congrFun heq i
        exact h2.symm
      have h3 := mulVec_bound Q (Nat.cast_nonneg K) (fun i j => TagPath.BH_abs (hQ i j))
        (x := w) (X := H) (fun j => hs w hχ0 j) i
      rw [← hD] at h3
      have h4 : |(k₀ i : ℝ)| ≤ ((nk D H K S q₀ : ℕ) : ℝ) := by
        rw [h1, abs_mul, abs_of_pos hq0]
        unfold nk
        push_cast
        refine mul_le_mul_of_nonneg_left ?_ hq0.le
        refine (abs_sub _ _).trans (add_le_add (hu i) (h3.trans (le_of_eq ?_)))
        ring
      exact_mod_cast h4
    rw [sum_eq_single k₀]
    · rw [hamp, heq, sub_self, rho_zero, mul_one]
      have hNs : (1 / (q₀ : ℝ)) • lat k₀ = rm Q *ᵥ lat n := by
        rw [← hk₀lat, smul_smul, one_div_mul_cancel hq0.ne', one_smul]
      rw [hNs]
      unfold termU
      rw [← hw, qf_eq_bf, hw, phase_term C Q u (lat n) hiso, ← hus, ← hw, ep_add4, hpref]
      ring
    · intro k _ hk
      have h1 : eqL Q q₀ (Sum.elim us w) - lat k = lat (k₀ - k) := by rw [heq, lat_sub]
      rw [hamp, h1, rho_lat (sub_ne_zero.2 (Ne.symm hk)), mul_zero, zero_mul, mul_zero]
    · intro h
      exact absurd hk₀mem h
  -- then sum over the classes
  have hsup : ∀ n, termU χ C u n ≠ 0 → ∀ i, |u i - (n i : ℝ)| ≤ H := fun n hn i =>
    hs _ (left_ne_zero_of_mul hn) i
  have hL2 : 2 * H < L := by
    unfold rad4 at hL
    omega
  rw [class_sum hL2 u _ hsup, sum_congr rfl fun a _ => hterm (near L u a), ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
  rw [hpt a]
  -- the residue phase
  obtain ⟨z, hz⟩ := half_int hC hPL a fun i => round ((u i - a i) / L)
  have h1 : ep (-(1 / 2 * bf C (lat (near L u a)) (lat (near L u a)))) =
      ep (-(1 / 2 * bf C (lat a) (lat a))) := by
    have h2 : 1 / 2 * bf C (lat (near L u a)) (lat (near L u a)) =
        1 / 2 * bf C (lat a) (lat a) + z := hz
    rw [h2, neg_add, ← sub_eq_add_neg, ep_sub_int]
  rw [h1]

/-! ### The frequencies -/

/-- The rational frequency attached to the lattice value `k` and the Fourier index `(p, l)`. -/
def freq (C Q : Matrix ι ι ℚ) (q₀ L : ℕ) (k p l : ι → ℤ) (j : ι) : ℚ :=
  (∑ i, (p i : ℚ) * Q i j + l j) / L -
    (∑ i, (1 - Q) i j * ∑ m, (C i m - C m i) * (k m : ℚ)) / (2 * q₀)

/-- The frequency as a linear function of `u`. -/
theorem freq_apply (C Q : Matrix ι ι ℚ) (q₀ L : ℕ) (k p l : ι → ℤ) (u : ι → ℝ) :
    ∑ j, ((freq C Q q₀ L k p l j : ℚ) : ℝ) * u j =
      ∑ i, (p i : ℝ) * ((rm Q *ᵥ u) i / L) + ∑ j, (l j : ℝ) * (u j / L) +
        -(1 / 2 * sk C (u - rm Q *ᵥ u) ((1 / (q₀ : ℝ)) • lat k)) := by
  have e1 : ∑ i, (p i : ℝ) * ((rm Q *ᵥ u) i / L) =
      ∑ j, (∑ i, (p i : ℝ) * (Q i j : ℝ)) / L * u j := by
    have h : ∀ i, (p i : ℝ) * ((rm Q *ᵥ u) i / L) = ∑ j, (p i : ℝ) * (Q i j : ℝ) / L * u j := by
      intro i
      show (p i : ℝ) * ((∑ j, ((Q i j : ℚ) : ℝ) * u j) / L) = _
      rw [sum_div, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun i _ => h i, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_div, sum_mul]
  have e2 : sk C (u - rm Q *ᵥ u) ((1 / (q₀ : ℝ)) • lat k) =
      ∑ j, (∑ i, ((1 - Q) i j : ℝ) * ∑ m, ((C i m : ℝ) - C m i) * (k m : ℝ)) / q₀ * u j := by
    have hf : ∀ i, (u - rm Q *ᵥ u) i = ∑ j, ((1 - Q) i j : ℝ) * u j := by
      intro i
      show u i - ∑ j, ((Q i j : ℚ) : ℝ) * u j = _
      have h1 : ∀ j, ((1 - Q) i j : ℝ) * u j = (if i = j then u j else 0) - (Q i j : ℝ) * u j := by
        intro j
        rw [Matrix.sub_apply, Matrix.one_apply]
        split_ifs
        · push_cast
          ring
        · push_cast
          ring
      rw [sum_congr rfl fun j _ => h1 j, sum_sub_distrib, sum_ite_eq univ i, if_pos (mem_univ i)]
    rw [sk_smul_right, sk_eq]
    show 1 / (q₀ : ℝ) * ∑ i, (u - rm Q *ᵥ u) i * ∑ m, (((C - Cᵀ) i m : ℚ) : ℝ) * (k m : ℝ) = _
    have h2 : ∀ i, (u - rm Q *ᵥ u) i * ∑ m, (((C - Cᵀ) i m : ℚ) : ℝ) * (k m : ℝ) =
        ∑ j, ((1 - Q) i j : ℝ) * (∑ m, ((C i m : ℝ) - C m i) * (k m : ℝ)) * u j := by
      intro i
      have h3 : ∑ m, (((C - Cᵀ) i m : ℚ) : ℝ) * (k m : ℝ) =
          ∑ m, ((C i m : ℝ) - C m i) * (k m : ℝ) := sum_congr rfl fun m _ => by
        rw [Matrix.sub_apply, Matrix.transpose_apply, Rat.cast_sub]
      rw [h3, hf, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun i _ => h2 i, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul]
    ring
  rw [e1, e2, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold freq
  push_cast
  ring

/-- A rational number with denominator dividing `M` and absolute value at most `x`. -/
theorem bh_of_den {M B : ℕ} (hM : 0 < M) (hMB : M ≤ B) {s : ℚ} (hs : ∃ z : ℤ, (M : ℚ) * s = z)
    (hb : (M : ℝ) * |(s : ℝ)| ≤ B) : BH B s := by
  obtain ⟨z, hz⟩ := hs
  have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨z, M, hM, hMB, ?_, ?_⟩
  · have h1 : (M : ℝ) * (s : ℝ) = (z : ℝ) := by
      have h := congrArg (fun q : ℚ => (q : ℝ)) hz
      simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using h
    have h2 : |(z : ℝ)| ≤ B := by
      rw [← h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
      exact hb
    exact_mod_cast h2
  · rw [← hz, mul_div_cancel_left₀ _ hM0]

/-- The common denominator of the frequencies. -/
def fden (q₀ P L : ℕ) : ℕ := 2 * L * (q₀ * q₀) * P

/-- The bound for the frequencies. -/
def fabs (D H K N V : ℕ) : ℕ := D * (V * K) + V + D * ((1 + K) * (D * (2 * H * N)))

/-- **The frequencies are rational of bounded height.** -/
theorem freq_height {H K N V q₀ P L : ℕ} {C Q : Matrix ι ι ℚ} (hCH : ∀ i j, BH H (C i j))
    (hQ : ∀ i j, BH K (Q i j)) (hq : 1 ≤ q₀) (hP : 1 ≤ P) (hL : 1 ≤ L)
    (hqQ : ∀ i j, ∃ z : ℤ, (q₀ : ℚ) * Q i j = z) (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z)
    {k p l : ι → ℤ} (hk : ∀ j, |(k j : ℝ)| ≤ N) (hp : ∀ j, |(p j : ℝ)| ≤ V)
    (hl : ∀ j, |(l j : ℝ)| ≤ V) (j : ι) :
    BH (fden q₀ P L * (fabs (Fintype.card ι) H K N V + 1)) (freq C Q q₀ L k p l j) := by
  set D := Fintype.card ι with hD
  have hM : 0 < fden q₀ P L := by
    unfold fden
    positivity
  have hq0 : (q₀ : ℚ) ≠ 0 := by exact_mod_cast (by omega : q₀ ≠ 0)
  have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  refine bh_of_den hM (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_ ?_
  · choose Z hZ using hqQ
    choose Y hY using hC
    refine ⟨2 * q₀ * P * (∑ i, p i * Z i j + q₀ * l j) -
      L * ∑ i, ((if i = j then (q₀ : ℤ) else 0) - Z i j) * ∑ m, (Y i m - Y m i) * k m, ?_⟩
    have a1 : (q₀ : ℚ) * ∑ i, (p i : ℚ) * Q i j = ∑ i, (p i : ℚ) * Z i j := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [← hZ]; ring
    have a2 : (q₀ : ℚ) * P * ∑ i, (1 - Q) i j * ∑ m, (C i m - C m i) * (k m : ℚ) =
        ∑ i, ((if i = j then (q₀ : ℚ) else 0) - Z i j) * ∑ m, ((Y i m : ℚ) - Y m i) * k m := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have b1 : (P : ℚ) * ∑ m, (C i m - C m i) * (k m : ℚ) = ∑ m, ((Y i m : ℚ) - Y m i) * k m := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by rw [← hY, ← hY]; ring
      have b2 : (q₀ : ℚ) * (1 - Q) i j = (if i = j then (q₀ : ℚ) else 0) - Z i j := by
        rw [Matrix.sub_apply, Matrix.one_apply, ← hZ]
        split_ifs <;> ring
      rw [← b1, ← b2]
      ring
    have a3 : ((fden q₀ P L : ℕ) : ℚ) * freq C Q q₀ L k p l j =
        2 * q₀ * P * ((q₀ : ℚ) * ∑ i, (p i : ℚ) * Q i j + q₀ * l j) -
          L * ((q₀ : ℚ) * P * ∑ i, (1 - Q) i j * ∑ m, (C i m - C m i) * (k m : ℚ)) := by
      unfold freq fden
      push_cast
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [a3, a1, a2]
    first
    | (push_cast; ring)
    | push_cast
  · have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hq1 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq
    have b1 : |∑ i, (p i : ℝ) * (Q i j : ℝ) + (l j : ℝ)| ≤ D * (V * K) + V := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (hl j))
      calc |∑ i, (p i : ℝ) * (Q i j : ℝ)| ≤ ∑ i, |(p i : ℝ) * (Q i j : ℝ)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, (V : ℝ) * K := sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul (hp i) (TagPath.BH_abs (hQ i j)) (abs_nonneg _) hV0
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have b2 : ∀ i, |∑ m, ((C i m : ℝ) - C m i) * (k m : ℝ)| ≤ D * (2 * H * N) := by
      intro i
      calc _ ≤ ∑ m, |((C i m : ℝ) - C m i) * (k m : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m : ι, 2 * (H : ℝ) * N := sum_le_sum fun m _ => by
            rw [abs_mul]
            refine mul_le_mul ((abs_sub _ _).trans ?_) (hk m) (abs_nonneg _) (by positivity)
            linarith [TagPath.BH_abs (hCH i m), TagPath.BH_abs (hCH m i)]
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have b3 : ∀ i, |((1 - Q) i j : ℝ)| ≤ 1 + K := by
      intro i
      rw [Matrix.sub_apply, Rat.cast_sub]
      refine (abs_sub _ _).trans (add_le_add ?_ (TagPath.BH_abs (hQ i j)))
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    have b4 : |∑ i, ((1 - Q) i j : ℝ) * ∑ m, ((C i m : ℝ) - C m i) * (k m : ℝ)| ≤
        D * ((1 + K) * (D * (2 * H * N))) := by
      calc _ ≤ ∑ i, |((1 - Q) i j : ℝ) * ∑ m, ((C i m : ℝ) - C m i) * (k m : ℝ)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, (1 + (K : ℝ)) * (D * (2 * H * N)) := sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul (b3 i) (b2 i) (abs_nonneg _) (by positivity)
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have b5 : |((freq C Q q₀ L k p l j : ℚ) : ℝ)| ≤ (fabs D H K N V : ℕ) := by
      have e : ((freq C Q q₀ L k p l j : ℚ) : ℝ) =
          (∑ i, (p i : ℝ) * (Q i j : ℝ) + (l j : ℝ)) / L -
            (∑ i, ((1 - Q) i j : ℝ) * ∑ m, ((C i m : ℝ) - C m i) * (k m : ℝ)) / (2 * q₀) := by
        unfold freq
        push_cast
        rfl
      have hf : ((fabs D H K N V : ℕ) : ℝ) =
          (D * (V * K) + V) + D * ((1 + K) * (D * (2 * H * N))) := by
        unfold fabs
        push_cast
        ring
      rw [e, hf]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < L)]
        exact (div_le_self (abs_nonneg _) hL1).trans b1
      · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * q₀)]
        exact (div_le_self (abs_nonneg _) (by linarith)).trans b4
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    linarith

end

end TrilinearHilbert.Manuscript.Weyl
