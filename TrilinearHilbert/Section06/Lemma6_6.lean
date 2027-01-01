/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section04.Lemma4_5
import TrilinearHilbert.Section06.Lemma6_1

/-!
# Lemma 6.6 (A uniform same-tag test), pp. 46–47

## Contents

1. Lemma 6.6 (pp. 46–47): a pure column as a series of products of same-tag templates
2. Lemma 6.6 (p. 47): the bound for one separated term
3. Lemma 6.6 (A uniform same-tag test), pp. 46–47
-/

/-!
# Lemma 6.6 (pp. 46–47): a pure column as a series of products of same-tag templates

"Insert this partition in the other three slots and use lifts `d_l = θ_v y_l - n_l` in all four slots.  Extract the
matching phase … from each input. … The common quadratic terms cancel because `∑ c_l l^u = 0` for `u = 0, 1, 2`.
The phase left by the carries is … a sum of linear modulations. … impose each specified carry equality by a smooth
function … Expand these coupled smooth functions in Fourier series on a box of period `P₀`. … Write an index as
`ℓ = P₀ q + r` … only the residue `r` enters the template."

Here the source occupies slot `i`; `p, q` are two adjacent other slots and `m` is the last one.  All values and all
lifts are affine in those of the slots `p, q`.  The period is `8`.

* `Base`, `base_exists` — the choice of `p, q, m`, and the interpolation coefficients `e, f`;
* `LM`, `ampB`, `ampB_gev`, `amp_expand` — the coupled amplitude and its Fourier series;
* `batom`, `ph_batom`, `scalar_base`, **`phase_base`** — the exact phase identity;
* `inner_base`, `split_base`, `lift_series` — insertion of the partitions and of the equality cutoff;
* `tmpl`, `tmpl_ofTag`, `tmpl_norm`, `tmpl_cont`, `tmpl_mod` — the templates; `tmp1_cx` — their complexity;
* `wave_split`, `batom_eval` — reduction of the character index modulo the period;
* **`lift_expansion`** — the column as an absolutely convergent series of products of conjugate templates in the
  other three slots, with quasi-polynomial coefficient mass.
-/

namespace TrilinearHilbert.Manuscript.Separate

open Finset Chart Quasi
open TagPath (Tag)
open scoped Real ComplexConjugate

noncomputable section

/-! ### The slots -/

theorem sl_vals : Detect.sl 0 = 0 ∧ Detect.sl 1 = 1 ∧ Detect.sl 2 = 2 ∧ Detect.sl 3 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((0 : ℕ) : ℝ) = 0
    exact Nat.cast_zero
  · show ((1 : ℕ) : ℝ) = 1
    exact Nat.cast_one
  · show ((2 : ℕ) : ℝ) = 2
    norm_num
  · show ((3 : ℕ) : ℝ) = 3
    norm_num

theorem cq_vals : ((cq 0 : ℚ) : ℝ) = -1 ∧ ((cq 1 : ℚ) : ℝ) = 3 ∧ ((cq 2 : ℚ) : ℝ) = -3 ∧
    ((cq 3 : ℚ) : ℝ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((-1 : ℚ) : ℝ) = -1
    norm_num
  · show ((3 : ℚ) : ℝ) = 3
    norm_num
  · show ((-3 : ℚ) : ℝ) = -3
    norm_num
  · show ((1 : ℚ) : ℝ) = 1
    norm_num

/-- The source is in slot `i`; the other slots are `p, q, m`, and the values at the slots `i, m` are those at `p, q`
with integral interpolation coefficients `e, f`. -/
structure Base (i p q m : Fin 4) (e f : ℤ) : Prop where
  he : |e| ≤ 3
  hf : |f| ≤ 3
  yi : ∀ x t : ℝ, x + Detect.sl i * t =
    (x + Detect.sl p * t) + e * ((x + Detect.sl q * t) - (x + Detect.sl p * t))
  ym : ∀ x t : ℝ, x + Detect.sl m * t =
    (x + Detect.sl p * t) + f * ((x + Detect.sl q * t) - (x + Detect.sl p * t))
  s0 : ((cq i : ℚ) : ℝ) + ((cq p : ℚ) : ℝ) + ((cq q : ℚ) : ℝ) + ((cq m : ℚ) : ℝ) = 0
  s1 : ((cq i : ℚ) : ℝ) * e + ((cq q : ℚ) : ℝ) + ((cq m : ℚ) : ℝ) * f = 0
  s2 : ((cq i : ℚ) : ℝ) * e ^ 2 + ((cq q : ℚ) : ℝ) + ((cq m : ℚ) : ℝ) * f ^ 2 = 0
  pq : q ≠ p
  pm : m ≠ p
  qm : m ≠ q
  prod : ∀ F : Fin 4 → ℂ, F p * (F q * F m) = ∏ l, if l = i then 1 else F l

theorem base_exists (i : Fin 4) : ∃ (p q m : Fin 4) (e f : ℤ), Base i p q m e f := by
  obtain ⟨s0, s1, s2, s3⟩ := sl_vals
  obtain ⟨c0, c1, c2, c3⟩ := cq_vals
  match i with
  | 0 =>
    refine ⟨1, 2, 3, -1, 2, ⟨by norm_num, by norm_num, fun x t => ?_, fun x t => ?_, ?_, ?_, ?_, by decide,
      by decide, by decide, fun F => ?_⟩⟩
    · rw [s0, s1, s2]
      push_cast
      ring
    · rw [s1, s2, s3]
      push_cast
      ring
    · rw [c0, c1, c2, c3]
      norm_num
    · rw [c0, c2, c3]
      norm_num
    · rw [c0, c2, c3]
      norm_num
    · rw [Fin.prod_univ_four, if_pos (rfl : (0 : Fin 4) = 0), if_neg (by decide : (1 : Fin 4) ≠ 0),
        if_neg (by decide : (2 : Fin 4) ≠ 0), if_neg (by decide : (3 : Fin 4) ≠ 0)]
      ring
  | 1 =>
    refine ⟨2, 3, 0, -1, -2, ⟨by norm_num, by norm_num, fun x t => ?_, fun x t => ?_, ?_, ?_, ?_, by decide,
      by decide, by decide, fun F => ?_⟩⟩
    · rw [s1, s2, s3]
      push_cast
      ring
    · rw [s0, s2, s3]
      push_cast
      ring
    · rw [c0, c1, c2, c3]
      norm_num
    · rw [c0, c1, c3]
      norm_num
    · rw [c0, c1, c3]
      norm_num
    · rw [Fin.prod_univ_four, if_neg (by decide : (0 : Fin 4) ≠ 1), if_pos (rfl : (1 : Fin 4) = 1),
        if_neg (by decide : (2 : Fin 4) ≠ 1), if_neg (by decide : (3 : Fin 4) ≠ 1)]
      ring
  | 2 =>
    refine ⟨0, 1, 3, 2, 3, ⟨by norm_num, by norm_num, fun x t => ?_, fun x t => ?_, ?_, ?_, ?_, by decide,
      by decide, by decide, fun F => ?_⟩⟩
    · rw [s0, s1, s2]
      push_cast
      ring
    · rw [s0, s1, s3]
      push_cast
      ring
    · rw [c0, c1, c2, c3]
      norm_num
    · rw [c1, c2, c3]
      norm_num
    · rw [c1, c2, c3]
      norm_num
    · rw [Fin.prod_univ_four, if_neg (by decide : (0 : Fin 4) ≠ 2), if_neg (by decide : (1 : Fin 4) ≠ 2),
        if_pos (rfl : (2 : Fin 4) = 2), if_neg (by decide : (3 : Fin 4) ≠ 2)]
      ring
  | 3 =>
    refine ⟨0, 1, 2, 3, 2, ⟨by norm_num, by norm_num, fun x t => ?_, fun x t => ?_, ?_, ?_, ?_, by decide,
      by decide, by decide, fun F => ?_⟩⟩
    · rw [s0, s1, s3]
      push_cast
      ring
    · rw [s0, s1, s2]
      push_cast
      ring
    · rw [c0, c1, c2, c3]
      norm_num
    · rw [c1, c2, c3]
      norm_num
    · rw [c1, c2, c3]
      norm_num
    · rw [Fin.prod_univ_four, if_neg (by decide : (0 : Fin 4) ≠ 3), if_neg (by decide : (1 : Fin 4) ≠ 3),
        if_neg (by decide : (2 : Fin 4) ≠ 3), if_pos (rfl : (3 : Fin 4) = 3)]
      ring

/-! ### The coupled amplitude -/

section Amplitude

variable {ι : Type} [Fintype ι]

/-- `d_p + e (d_q - d_p)`, as a function of the lifts `(d_p, d_q, d_m)`. -/
def LM (e : ℤ) : (T3 ι → ℝ) →L[ℝ] (ι → ℝ) := resL inA + (e : ℝ) • (resL inB - resL inA)

/-- The coupled amplitude: partitions in the three slots, the equality cutoff for the carry in slot `m`, and the
source amplitude at the lift determined by the carry in slot `i`. -/
def ampB (χ : (ι → ℝ) → ℂ) (e f : ℤ) (ki km : ι → ℤ) (z : T3 ι → ℝ) : ℂ :=
  rho (resL inA z) * rho (resL inB z) * rho (resL inT z) * rho ((resL inT - LM f : (T3 ι → ℝ) →L[ℝ] (ι → ℝ)) z + -lat km) *
    χ (LM e z + lat ki)

theorem ampB_support {χ : (ι → ℝ) → ℂ} {e f : ℤ} {ki km : ι → ℤ} (z : T3 ι → ℝ)
    (h : ampB χ e f ki km z ≠ 0) (j : T3 ι) : |z j| < 1 := by
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  rcases j with j | j | j
  · exact rho_support (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) j
  · exact rho_support (right_ne_zero_of_mul (left_ne_zero_of_mul h1)) j
  · exact rho_support (right_ne_zero_of_mul h1) j

theorem LM_norm {e : ℤ} (he : |e| ≤ 3) : ‖(LM e : (T3 ι → ℝ) →L[ℝ] (ι → ℝ))‖ ≤ 7 := by
  have he' : |(e : ℝ)| ≤ 3 := by exact_mod_cast he
  have nA := resL_norm (inA : ι → T3 ι)
  have nB := resL_norm (inB : ι → T3 ι)
  have h1 := norm_sub_le (resL (inB : ι → T3 ι)) (resL inA)
  have h2 : ‖(e : ℝ) • (resL (inB : ι → T3 ι) - resL inA)‖ ≤ 3 * 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul he' (by linarith) (norm_nonneg _) (by norm_num)
  have h3 := norm_add_le (resL (inA : ι → T3 ι)) ((e : ℝ) • (resL (inB : ι → T3 ι) - resL inA))
  show ‖resL (inA : ι → T3 ι) + (e : ℝ) • (resL (inB : ι → T3 ι) - resL inA)‖ ≤ 7
  linarith

/-- **The Gevrey bound of the rescaled amplitude.** -/
theorem ampB_gev {g H : ℕ} (hg : 5 ≤ g) (hH : 1 ≤ H) {χ : (ι → ℝ) → ℂ} (hχ : Gev g H χ) {e f : ℤ}
    (he : |e| ≤ 3) (hf : |f| ≤ 3) (ki km : ι → ℤ) :
    Gev g (ampC (Fintype.card ι) (4 * H)) fun z : T3 ι → ℝ => ampB χ e f ki km ((8 : ℝ) • z) := by
  have hg1 : 1 ≤ g := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = cutC (Fintype.card ι) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by
    rw [hc]
    exact one_le_cutC _
  have hc0 : 0 ≤ c := by linarith
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have gr : Gev g c (rho : (ι → ℝ) → ℂ) := by
    rw [hc]
    exact rho_gev hg
  have gA : Gev g c fun z : T3 ι → ℝ => rho (resL inA z) := pull_gev hg1 hc0 gr (inA : ι → T3 ι)
  have gB' : Gev g c fun z : T3 ι → ℝ => rho (resL inB z) := pull_gev hg1 hc0 gr (inB : ι → T3 ι)
  have gT : Gev g c fun z : T3 ι → ℝ => rho (resL inT z) := pull_gev hg1 hc0 gr (inT : ι → T3 ι)
  have nE : ‖resL (inT : ι → T3 ι) - LM f‖ ≤ 8 := by
    have e1 := norm_sub_le (resL (inT : ι → T3 ι)) (LM f)
    have e2 := LM_norm (ι := ι) hf
    have e3 := resL_norm (inT : ι → T3 ι)
    linarith
  have nX : ‖(LM e : (T3 ι → ℝ) →L[ℝ] (ι → ℝ))‖ ≤ 8 := (LM_norm he).trans (by norm_num)
  have gE := gr.comp_affine hg1 hc0 (by norm_num : (1 : ℝ) ≤ 8) _ nE (-lat km)
  have gX := hχ.comp_affine hg1 hH0 (by norm_num : (1 : ℝ) ≤ 8) _ nX (lat ki)
  have a1 : (1 : ℝ) ≤ 4 * c * c := by nlinarith
  have a2 : (1 : ℝ) ≤ 4 * (4 * c * c) * c := by nlinarith
  have a3 : (1 : ℝ) ≤ 4 * (4 * (4 * c * c) * c) * (c * 8) := by nlinarith
  have hamp : Gev g (4 * (4 * (4 * (4 * c * c) * c) * (c * 8)) * ((H : ℝ) * 8)) (ampB χ e f ki km) :=
    (((gA.mul hg1 hc1 hc1 gB').mul hg1 a1 hc1 gT).mul hg1 a2 (by linarith) gE).mul hg1 a3
      (by linarith) gX
  have n8 : ‖(8 : ℝ) • ContinuousLinearMap.id ℝ (T3 ι → ℝ)‖ ≤ 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    calc 8 * ‖ContinuousLinearMap.id ℝ (T3 ι → ℝ)‖ ≤ 8 * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)
      _ = 8 := by norm_num
  have a4 : 0 ≤ 4 * (4 * (4 * (4 * c * c) * c) * (c * 8)) * ((H : ℝ) * 8) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have h8 := hamp.comp_affine hg1 a4 (by norm_num : (1 : ℝ) ≤ 8) _ n8 0
  have he8 : (fun z : T3 ι → ℝ =>
      ampB χ e f ki km (((8 : ℝ) • ContinuousLinearMap.id ℝ (T3 ι → ℝ)) z + 0)) =
        fun z => ampB χ e f ki km ((8 : ℝ) • z) := by
    funext z
    rw [add_zero]
    rfl
  rw [he8] at h8
  refine h8.mono (mul_nonneg a4 (by norm_num)) ?_
  have hP : 0 ≤ c * c * c * c * H := by positivity
  unfold ampC
  rw [← hc]
  push_cast
  calc 4 * (4 * (4 * (4 * c * c) * c) * (c * 8)) * ((H : ℝ) * 8) * 8 = 131072 * (c * c * c * c * H) := by ring
    _ ≤ 163840 * (c * c * c * c * H) := mul_le_mul_of_nonneg_right (by norm_num) hP
    _ = 4 * (4 * (4 * (4 * c * c) * c) * (c * 5)) * (4 * (H : ℝ) * 4) * 8 := by ring

/-- **The separated Fourier expansion** of a function of three lifts supported in the unit cube. -/
theorem amp_expand {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 ≤ A) {Φ : (T3 ι → ℝ) → ℂ}
    (hs : ∀ z, Φ z ≠ 0 → ∀ j, |z j| < 1) (hG : Gev g A fun z => Φ ((8 : ℝ) • z)) :
    ∃ c : (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ,
      (∀ q n, ∑ v : PhaseShell (Fintype.card (T3 ι) + 1) n, ‖c v.1‖ ≤
        shellK g A (Fintype.card (T3 ι)) q / ((2 : ℝ) ^ n) ^ q) ∧
      Summable (fun ν => ‖c ν‖) ∧
      ∀ z : T3 ι → ℝ, HasSum (fun ν => c ν *
        (wave (fun j => ν (emb (inA j))) (resL inA z) *
          (wave (fun j => ν (emb (inB j))) (resL inB z) *
            wave (fun j => ν (emb (inT j))) (resL inT z)))) (Φ z) := by
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : (T3 ι → ℝ) → ℂ, Φ' = fun z => Φ ((8 : ℝ) • z) := ⟨_, rfl⟩
  have hG' : Gev g A Φ' := by
    rw [hΦ']
    exact hG
  have hsupp : ∀ z, Φ' z ≠ 0 → ∀ j, |z j| < 1 / 4 := by
    intro z h j
    rw [hΦ'] at h
    have h1 : |8 * z j| < 1 := hs _ h j
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
    linarith
  obtain ⟨c, h1, h2, h3⟩ := fourier_expansion hg hA (periodize_gev hG' hsupp) (periodize_periodic Φ')
  refine ⟨c, h1, h2, fun z => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = bump (resL inA z) * (bump (resL inB z) * bump (resL inT z)) := ⟨_, rfl⟩
  have h4 := (h3 fun j => z j / 8).mul_right B
  have hval : periodize Φ' (fun j => z j / 8) * B = Φ z := by
    have hback : Φ' (fun j => z j / 8) = Φ z := by
      rw [hΦ']
      show Φ ((8 : ℝ) • fun j => z j / 8) = _
      congr 1
      funext j
      show 8 * (z j / 8) = z j
      ring
    have hone : Φ z ≠ 0 → B = 1 := by
      intro hne
      have hz := hs z hne
      have b1 : bump (resL inA z) = 1 := bump_one fun j => (hz (inA j)).le
      have b2 : bump (resL inB z) = 1 := bump_one fun j => (hz (inB j)).le
      have b3 : bump (resL inT z) = 1 := bump_one fun j => (hz (inT j)).le
      rw [hB, b1, b2, b3, mul_one, mul_one]
    by_cases hB0 : B = 0
    · have h0 : Φ z = 0 := by
        by_contra hne
        rw [hone hne] at hB0
        exact one_ne_zero hB0
      rw [hB0, mul_zero, h0]
    · have hB0' := hB0
      rw [hB] at hB0'
      have c1 := left_ne_zero_of_mul hB0'
      have c2 := left_ne_zero_of_mul (right_ne_zero_of_mul hB0')
      have c3 := right_ne_zero_of_mul (right_ne_zero_of_mul hB0')
      have hz : ∀ j, |z j| ≤ 2 := by
        intro j
        rcases j with j | j | j
        · exact bump_support c1 j
        · exact bump_support c2 j
        · exact bump_support c3 j
      have hz8 : ∀ j, |z j / 8| < 1 / 2 := fun j => by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith [hz j]
      rw [periodize_eq _ hz8, hback]
      by_cases h0 : Φ z = 0
      · rw [h0, zero_mul]
      · rw [hone h0, mul_one]
  rw [hval] at h4
  refine h4.congr_fun fun ν => ?_
  have hp : ∏ j : T3 ι, ep ((ν (emb j) : ℝ) * (z j / 8)) =
      ep (∑ j, (ν (emb (inA j)) : ℝ) * (z (inA j) / 8)) *
        (ep (∑ j, (ν (emb (inB j)) : ℝ) * (z (inB j) / 8)) *
          ep (∑ j, (ν (emb (inT j)) : ℝ) * (z (inT j) / 8))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ep_sum, ep_sum, ep_sum]
    rfl
  show _ = c ν * (∏ j : T3 ι, ep ((ν (emb j) : ℝ) * (z j / 8))) * B
  rw [hp, hB]
  show c ν * ((bump (resL inA z) * ep (∑ j, (ν (emb (inA j)) : ℝ) * (z (inA j) / 8))) *
    ((bump (resL inB z) * ep (∑ j, (ν (emb (inB j)) : ℝ) * (z (inB j) / 8))) *
      (bump (resL inT z) * ep (∑ j, (ν (emb (inT j)) : ℝ) * (z (inT j) / 8))))) = _
  ring

end Amplitude

/-! ### The phase identity -/

section Phase

variable {ι : Type} [Fintype ι]

/-- The horizontal position of a tag. -/
def hvT (v : Tag ι) (y : ℝ) : ι → ℝ := fun j => v.θ j * y

/-- `θ·(C k)` for an integer vector `k`. -/
def kap (v : Tag ι) (k : ι → ℤ) : ℝ := qf v.C v.θ (lat k)

/-- The atom with curvature data `-c_l` times the tag, before the reduction of the character index. -/
def batom (v : Tag ι) (l : Fin 4) (β : ℝ) (n : ι → ℤ) : Atom ι where
  lam := -((cq l : ℚ) : ℝ) * v.lam
  β := β
  θ := v.θ
  C := (-cq l) • v.C
  χ := wave n
  c := 1

theorem ph_batom (v : Tag ι) (l : Fin 4) (β : ℝ) (n : ι → ℤ) (y : ℝ) (w : ι → ℝ) :
    ph (batom v l β n) y w = -((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + β * y +
      -((cq l : ℚ) : ℝ) * (y * qf v.C v.θ w) := by
  show -((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + β * y + qf ((-cq l) • v.C) (fun j => v.θ j * y) w = _
  rw [qf_smul_mat, qf_smul_left v.C y v.θ w, Rat.cast_neg]

/-- The scalar form of the identity. -/
theorem scalar_base {lam β yp yq Dp Dq Ki Km ci cp cq' cm e f : ℝ} (s0 : ci + cp + cq' + cm = 0)
    (s1 : ci * e + cq' + cm * f = 0) (s2 : ci * e ^ 2 + cq' + cm * f ^ 2 = 0) :
    ci * lam * (yp + e * (yq - yp)) ^ 2 + β * (yp + e * (yq - yp)) +
        ci * ((yp + e * (yq - yp)) * (Dp + e * (Dq - Dp) + Ki)) =
      (-cp * lam * yp ^ 2 + (1 - e) * (β + ci * Ki) * yp + -cp * (yp * Dp)) +
        (-cq' * lam * yq ^ 2 + e * (β + ci * Ki) * yq + -cq' * (yq * Dq)) +
          (-cm * lam * (yp + f * (yq - yp)) ^ 2 + cm * Km * (yp + f * (yq - yp)) +
            -cm * ((yp + f * (yq - yp)) * (Dp + f * (Dq - Dp) + Km))) := by
  linear_combination (lam * yp ^ 2 + yp * Dp) * s0 +
    (2 * lam * yp * (yq - yp) + yp * (Dq - Dp) + (yq - yp) * Dp) * s1 +
      (lam * (yq - yp) ^ 2 + (yq - yp) * (Dq - Dp)) * s2

/-- The linear modulation of the source, with the contribution of its carry. -/
def b0 (A : Atom ι) (v : Tag ι) (i : Fin 4) (ki : ι → ℤ) : ℝ := A.β + ((cq i : ℚ) : ℝ) * kap v ki

/-- **The exact phase identity**: with carries `k_i, k_m`, the phase of the source is the sum of the phases with
coefficients `-c_l` in the other three slots; the carries contribute linear modulations only. -/
theorem phase_base {i p q m : Fin 4} {e f : ℤ} (hB : Base i p q m e f) {v : Tag ι} {A : Atom ι}
    (tA : OfTag i v A) (ki km n n' n'' : ι → ℤ) {yp yq yi ym : ℝ} (hi : yi = yp + e * (yq - yp))
    (hm : ym = yp + f * (yq - yp)) {dp dq dm : ι → ℝ} (hdm : dm = dp + (f : ℝ) • (dq - dp) + lat km) :
    ph A yi (dp + (e : ℝ) • (dq - dp) + lat ki) =
      ph (batom v p ((1 - e) * b0 A v i ki) n) yp dp + ph (batom v q (e * b0 A v i ki) n') yq dq +
        ph (batom v m (((cq m : ℚ) : ℝ) * kap v km) n'') ym dm := by
  have hsm : ∀ (s : ℝ) (w : ι → ℝ), qf v.C v.θ (s • w) = s * qf v.C v.θ w := by
    intro s w
    have h : s • w = fun j => w j * s := by
      funext j
      show s * w j = w j * s
      ring
    rw [h, qf_smul_right]
  have hA : ∀ w, ph A yi w = ((cq i : ℚ) : ℝ) * v.lam * yi ^ 2 + A.β * yi +
      ((cq i : ℚ) : ℝ) * (yi * qf v.C v.θ w) := by
    intro w
    show A.lam * yi ^ 2 + A.β * yi + qf A.C (fun j => A.θ j * yi) w = _
    rw [tA.lam, tA.C, tA.θ, qf_smul_mat, qf_smul_left v.C yi v.θ w]
  have h1 : qf v.C v.θ (dp + (e : ℝ) • (dq - dp) + lat ki) =
      qf v.C v.θ dp + e * (qf v.C v.θ dq - qf v.C v.θ dp) + kap v ki := by
    rw [qf_add_right, qf_add_right, hsm, qf_sub_right]
    rfl
  have h2 : qf v.C v.θ (dp + (f : ℝ) • (dq - dp) + lat km) =
      qf v.C v.θ dp + f * (qf v.C v.θ dq - qf v.C v.θ dp) + kap v km := by
    rw [qf_add_right, qf_add_right, hsm, qf_sub_right]
    rfl
  rw [hA, ph_batom, ph_batom, ph_batom, h1, hdm, h2, hi, hm]
  unfold b0
  exact scalar_base hB.s0 hB.s1 hB.s2

end Phase

/-! ### Inserting the partitions of unity -/

section Lattice

variable {ι : Type} [Fintype ι]

/-- The lifts at `(y_p, y_q, y_m)`. -/
def lifB (v : Tag ι) (yp yq ym : ℝ) (M : (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) : T3 ι → ℝ :=
  Sum.elim (hvT v yp - lat M.1) (Sum.elim (hvT v yq - lat M.2.1) (hvT v ym - lat M.2.2))

/-- The active lattice points. -/
def actB (v : Tag ι) (yp yq ym : ℝ) : Finset ((ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :=
  Chart.box (hvT v yp) 2 ×ˢ (Chart.box (hvT v yq) 2 ×ˢ Chart.box (hvT v ym) 2)

/-- The phase of the three separated factors. -/
def phB (v : Tag ι) (p q m : Fin 4) (βp βq βm yp yq ym : ℝ) (w : T3 ι → ℝ) : ℂ :=
  ep (ph (batom v p βp 0) yp (resL inA w)) *
    (ep (ph (batom v q βq 0) yq (resL inB w)) * ep (ph (batom v m βm 0) ym (resL inT w)))

/-- **For fixed lifts in the slots `p, q, m`, the sum over the carries restores the sum over the lift in slot `i`.** -/
theorem inner_base {H : ℕ} (hH : 1 ≤ H) {A : Atom ι} (hs : Supp A.χ H) {i p q m : Fin 4} {e f : ℤ}
    (hB : Base i p q m e f) {v : Tag ι} (tA : OfTag i v A) {yp yq yi ym : ℝ} (hi : yi = yp + e * (yq - yp))
    (hm : ym = yp + f * (yq - yp)) (M : (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :
    ∑ k ∈ cube ι (4 * H) ×ˢ cube ι (4 * H), ampB A.χ e f k.1 k.2 (lifB v yp yq ym M) *
        phB v p q m ((1 - e) * b0 A v i k.1) (e * b0 A v i k.1) (((cq m : ℚ) : ℝ) * kap v k.2) yp yq ym
          (lifB v yp yq ym M) =
      rho (hvT v yp - lat M.1) * rho (hvT v yq - lat M.2.1) * rho (hvT v ym - lat M.2.2) *
        (ep (A.lam * yi ^ 2 + A.β * yi) * ∑' n, termU A.χ A.C (A.hv yi) n) := by
  classical
  obtain ⟨mp, mq, mm⟩ := M
  dsimp only
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have he' : |(e : ℝ)| ≤ 3 := by exact_mod_cast hB.he
  have hf' : |(f : ℝ)| ≤ 3 := by exact_mod_cast hB.hf
  obtain ⟨dp, hdp⟩ : ∃ d, d = hvT v yp - lat mp := ⟨_, rfl⟩
  obtain ⟨dq, hdq⟩ : ∃ d, d = hvT v yq - lat mq := ⟨_, rfl⟩
  obtain ⟨dm, hdm⟩ : ∃ d, d = hvT v ym - lat mm := ⟨_, rfl⟩
  have hamp : ∀ k : (ι → ℤ) × (ι → ℤ), ampB A.χ e f k.1 k.2 (lifB v yp yq ym (mp, mq, mm)) =
      rho dp * rho dq * rho dm * rho (dm - (dp + (f : ℝ) • (dq - dp)) + -lat k.2) *
        A.χ (dp + (e : ℝ) • (dq - dp) + lat k.1) := fun k => by
    rw [hdp, hdq, hdm]
    rfl
  have hph : ∀ k : (ι → ℤ) × (ι → ℤ), phB v p q m ((1 - e) * b0 A v i k.1) (e * b0 A v i k.1)
      (((cq m : ℚ) : ℝ) * kap v k.2) yp yq ym (lifB v yp yq ym (mp, mq, mm)) =
      ep (ph (batom v p ((1 - e) * b0 A v i k.1) 0) yp dp) *
        (ep (ph (batom v q (e * b0 A v i k.1) 0) yq dq) *
          ep (ph (batom v m (((cq m : ℚ) : ℝ) * kap v k.2) 0) ym dm)) := fun k => by
    rw [hdp, hdq, hdm]
    rfl
  rw [← hdp, ← hdq, ← hdm]
  simp only [hamp, hph]
  by_cases hr : rho dp * rho dq * rho dm = 0
  · rw [hr, zero_mul]
    refine sum_eq_zero fun k _ => ?_
    rw [zero_mul, zero_mul, zero_mul]
  have ha1 := rho_support (left_ne_zero_of_mul (left_ne_zero_of_mul hr))
  have hb1 := rho_support (right_ne_zero_of_mul (left_ne_zero_of_mul hr))
  have ht1 := rho_support (right_ne_zero_of_mul hr)
  have hmul : ∀ {s : ℝ} (j : ι), |s| ≤ 3 → |s * (dq j - dp j)| ≤ 6 := by
    intro s j hs3
    have h1 := abs_lt.1 (ha1 j)
    have h2 := abs_lt.1 (hb1 j)
    have h3 : |dq j - dp j| ≤ 2 := abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    rw [abs_mul]
    calc |s| * |dq j - dp j| ≤ 3 * 2 := mul_le_mul hs3 h3 (abs_nonneg _) (by norm_num)
      _ = 6 := by norm_num
  -- the forced carry in slot `m`
  obtain ⟨k0, hk0⟩ : ∃ k0 : ι → ℤ, k0 = fun j => mp j + f * (mq j - mp j) - mm j := ⟨_, rfl⟩
  have hk0lat : dm - (dp + (f : ℝ) • (dq - dp)) = lat k0 := by
    funext j
    rw [hdp, hdq, hdm, hk0]
    show (v.θ j * ym - (mm j : ℝ)) - ((v.θ j * yp - (mp j : ℝ)) +
      (f : ℝ) * ((v.θ j * yq - (mq j : ℝ)) - (v.θ j * yp - (mp j : ℝ)))) =
        ((mp j + f * (mq j - mp j) - mm j : ℤ) : ℝ)
    rw [hm, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_sub]
    ring
  have hk0mem : k0 ∈ cube ι (4 * H) := by
    refine mem_cube.2 fun j => ?_
    have h5 : (k0 j : ℝ) = dm j - (dp j + (f : ℝ) * (dq j - dp j)) := (congrFun hk0lat j).symm
    have h1 := abs_lt.1 (ha1 j)
    have h2 := abs_lt.1 (ht1 j)
    have h3 := abs_le.1 (hmul j hf')
    have h6 : |(k0 j : ℝ)| ≤ ((4 * H : ℕ) : ℝ) + 5 := by
      rw [h5, Nat.cast_mul, Nat.cast_ofNat]
      exact abs_le.2 ⟨by linarith [h1.2, h2.1, h3.2], by linarith [h1.1, h2.2, h3.1]⟩
    exact_mod_cast h6
  have hdm' : dm = dp + (f : ℝ) • (dq - dp) + lat k0 := by
    rw [← hk0lat]
    abel
  refine (sum_product _ _ _).trans ?_
  -- collapse the sum over the carry in slot `m`
  have hcol : ∀ ki ∈ cube ι (4 * H), ∑ km ∈ cube ι (4 * H),
      rho dp * rho dq * rho dm * rho (dm - (dp + (f : ℝ) • (dq - dp)) + -lat km) *
        A.χ (dp + (e : ℝ) • (dq - dp) + lat ki) *
        (ep (ph (batom v p ((1 - e) * b0 A v i ki) 0) yp dp) *
          (ep (ph (batom v q (e * b0 A v i ki) 0) yq dq) *
            ep (ph (batom v m (((cq m : ℚ) : ℝ) * kap v km) 0) ym dm))) =
      rho dp * rho dq * rho dm * (A.χ (dp + (e : ℝ) • (dq - dp) + lat ki) *
        ep (ph A yi (dp + (e : ℝ) • (dq - dp) + lat ki))) := by
    intro ki _
    rw [sum_eq_single k0]
    · have h1 : dm - (dp + (f : ℝ) • (dq - dp)) + -lat k0 = 0 := by
        rw [hk0lat]
        exact add_neg_cancel _
      rw [h1, rho_zero, phase_base hB tA ki k0 0 0 0 hi hm hdm', ep_add, ep_add]
      ring
    · intro km _ hne
      have h1 : dm - (dp + (f : ℝ) • (dq - dp)) + -lat km = lat (k0 - km) := by
        rw [hk0lat, lat_sub, sub_eq_add_neg]
      rw [h1, rho_lat (sub_ne_zero.2 (Ne.symm hne))]
      ring
    · intro h
      exact absurd hk0mem h
  refine (sum_congr rfl hcol).trans ?_
  rw [← mul_sum]
  congr 1
  -- reindex the lift in slot `i` by its carry
  obtain ⟨c0, hc0⟩ : ∃ c0 : ι → ℤ, c0 = fun j => mp j + e * (mq j - mp j) := ⟨_, rfl⟩
  have hlift : ∀ ki : ι → ℤ, A.hv yi - lat (c0 - ki) = dp + (e : ℝ) • (dq - dp) + lat ki := by
    intro ki
    funext j
    rw [hdp, hdq, hc0]
    show A.θ j * yi - ((mp j + e * (mq j - mp j) - ki j : ℤ) : ℝ) =
      (v.θ j * yp - (mp j : ℝ)) +
        (e : ℝ) * ((v.θ j * yq - (mq j : ℝ)) - (v.θ j * yp - (mp j : ℝ))) + (ki j : ℝ)
    rw [tA.θ, hi, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_sub]
    ring
  rw [← Equiv.tsum_eq (Equiv.subLeft c0) (termU A.χ A.C (A.hv yi)),
    tsum_eq_sum (s := cube ι (4 * H)), mul_sum]
  · refine sum_congr rfl fun ki _ => ?_
    show _ = ep _ * (A.χ (A.hv yi - lat (c0 - ki)) *
      ep (qf A.C (A.hv yi) (A.hv yi - lat (c0 - ki))))
    rw [hlift ki]
    unfold ph
    rw [ep_add (A.lam * yi ^ 2 + A.β * yi)]
    ring
  · intro ki hki
    by_contra h
    apply hki
    have h1 : A.χ (A.hv yi - lat (c0 - ki)) ≠ 0 := left_ne_zero_of_mul h
    rw [hlift ki] at h1
    refine mem_cube.2 fun j => ?_
    have h2 := abs_le.1 (hs _ h1 j)
    have h3 : (dp + (e : ℝ) • (dq - dp) + lat ki) j =
        dp j + (e : ℝ) * (dq j - dp j) + (ki j : ℝ) := rfl
    rw [h3] at h2
    have h4 := abs_lt.1 (ha1 j)
    have h5 := abs_le.1 (hmul j he')
    have h6 : |(ki j : ℝ)| ≤ ((4 * H : ℕ) : ℝ) + 5 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact abs_le.2 ⟨by linarith [h2.1, h4.2, h5.2], by linarith [h2.2, h4.1, h5.1]⟩
    exact_mod_cast h6

/-- **The source at slot `i`, after inserting the partitions of unity and the equality cutoff.** -/
theorem split_base {H : ℕ} (hH : 1 ≤ H) {A : Atom ι} (hs : Supp A.χ H) {i p q m : Fin 4} {e f : ℤ}
    (hB : Base i p q m e f) {v : Tag ι} (tA : OfTag i v A) {yp yq yi ym : ℝ} (hi : yi = yp + e * (yq - yp))
    (hm : ym = yp + f * (yq - yp)) :
    A.eval yi = A.c * ∑ k ∈ cube ι (4 * H) ×ˢ cube ι (4 * H), ∑ M ∈ actB v yp yq ym,
      ampB A.χ e f k.1 k.2 (lifB v yp yq ym M) *
        phB v p q m ((1 - e) * b0 A v i k.1) (e * b0 A v i k.1) (((cq m : ℚ) : ℝ) * kap v k.2) yp yq ym
          (lifB v yp yq ym M) := by
  rw [sum_comm, sum_congr rfl fun M _ => inner_base hH hs hB tA hi hm M]
  obtain ⟨V, hV⟩ : ∃ V, V = ep (A.lam * yi ^ 2 + A.β * yi) * ∑' n, termU A.χ A.C (A.hv yi) n := ⟨_, rfl⟩
  rw [← hV]
  have h1 := rho_sum (hvT v yp) (by norm_num : (1 : ℝ) ≤ 2)
  have h2 := rho_sum (hvT v yq) (by norm_num : (1 : ℝ) ≤ 2)
  have h3 := rho_sum (hvT v ym) (by norm_num : (1 : ℝ) ≤ 2)
  have hsum : ∑ M ∈ actB v yp yq ym, rho (hvT v yp - lat M.1) *
      rho (hvT v yq - lat M.2.1) * rho (hvT v ym - lat M.2.2) * V = V := by
    have e1 : ∀ ma ∈ Chart.box (hvT v yp) 2, ∑ M ∈ Chart.box (hvT v yq) 2 ×ˢ Chart.box (hvT v ym) 2,
        rho (hvT v yp - lat ma) * rho (hvT v yq - lat M.1) * rho (hvT v ym - lat M.2) =
          rho (hvT v yp - lat ma) := by
      intro ma _
      have e2 : ∀ mb ∈ Chart.box (hvT v yq) 2, ∑ m ∈ Chart.box (hvT v ym) 2,
          rho (hvT v yp - lat ma) * rho (hvT v yq - lat mb) * rho (hvT v ym - lat m) =
            rho (hvT v yp - lat ma) * rho (hvT v yq - lat mb) := by
        intro mb _
        rw [← mul_sum, h3, mul_one]
      refine (sum_product _ _ _).trans ((sum_congr rfl e2).trans ?_)
      rw [← mul_sum, h2, mul_one]
    have e3 : ∑ M ∈ actB v yp yq ym, rho (hvT v yp - lat M.1) *
        rho (hvT v yq - lat M.2.1) * rho (hvT v ym - lat M.2.2) = 1 :=
      (sum_product _ _ _).trans ((sum_congr rfl e1).trans h1)
    rw [← sum_mul, e3, one_mul]
  rw [hsum, hV]
  unfold Atom.eval
  rw [mul_assoc]

/-- The series for fixed carries: the lattice sums over the three lifts are independent. -/
theorem series_k {c : (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ} {Φ : (T3 ι → ℝ) → ℂ}
    (h3 : ∀ z : T3 ι → ℝ, HasSum (fun ν => c ν *
      (wave (fun j => ν (emb (inA j))) (resL inA z) *
        (wave (fun j => ν (emb (inB j))) (resL inB z) *
          wave (fun j => ν (emb (inT j))) (resL inT z)))) (Φ z))
    (v : Tag ι) (p q m : Fin 4) (βp βq βm yp yq ym : ℝ) :
    HasSum (fun ν : Fin (Fintype.card (T3 ι) + 1) → ℤ => c ν *
      ((batom v p βp fun j => ν (emb (inA j))).eval yp *
        ((batom v q βq fun j => ν (emb (inB j))).eval yq *
          (batom v m βm fun j => ν (emb (inT j))).eval ym)))
      (∑ M ∈ actB v yp yq ym, Φ (lifB v yp yq ym M) * phB v p q m βp βq βm yp yq ym (lifB v yp yq ym M)) := by
  have h4 : HasSum (fun ν : Fin (Fintype.card (T3 ι) + 1) → ℤ => ∑ M ∈ actB v yp yq ym, c ν *
      (wave (fun j => ν (emb (inA j))) (resL inA (lifB v yp yq ym M)) *
        (wave (fun j => ν (emb (inB j))) (resL inB (lifB v yp yq ym M)) *
          wave (fun j => ν (emb (inT j))) (resL inT (lifB v yp yq ym M)))) *
        phB v p q m βp βq βm yp yq ym (lifB v yp yq ym M))
      (∑ M ∈ actB v yp yq ym, Φ (lifB v yp yq ym M) *
        phB v p q m βp βq βm yp yq ym (lifB v yp yq ym M)) :=
    hasSum_sum fun M _ => (h3 (lifB v yp yq ym M)).mul_right _
  refine h4.congr_fun fun ν => ?_
  obtain ⟨pA, hpA⟩ : ∃ pA : ι → ℤ, pA = fun j => ν (emb (inA j)) := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ pB : ι → ℤ, pB = fun j => ν (emb (inB j)) := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ pT : ι → ℤ, pT = fun j => ν (emb (inT j)) := ⟨_, rfl⟩
  rw [← hpA, ← hpB, ← hpT]
  have eA : (batom v p βp pA).eval yp = ∑ n ∈ Chart.box (hvT v yp) 2, wave pA (hvT v yp - lat n) *
      ep (ph (batom v p βp 0) yp (hvT v yp - lat n)) := eval_sum _ rfl (wave_supp pA) _
  have eB : (batom v q βq pB).eval yq = ∑ n ∈ Chart.box (hvT v yq) 2, wave pB (hvT v yq - lat n) *
      ep (ph (batom v q βq 0) yq (hvT v yq - lat n)) := eval_sum _ rfl (wave_supp pB) _
  have eT : (batom v m βm pT).eval ym = ∑ n ∈ Chart.box (hvT v ym) 2, wave pT (hvT v ym - lat n) *
      ep (ph (batom v m βm 0) ym (hvT v ym - lat n)) := eval_sum _ rfl (wave_supp pT) _
  rw [eA, eB, eT, ← triple_sum]
  refine sum_congr rfl fun M _ => ?_
  show c ν * ((wave pA (hvT v yp - lat M.1) * ep (ph (batom v p βp 0) yp (hvT v yp - lat M.1))) *
      ((wave pB (hvT v yq - lat M.2.1) * ep (ph (batom v q βq 0) yq (hvT v yq - lat M.2.1))) *
        (wave pT (hvT v ym - lat M.2.2) * ep (ph (batom v m βm 0) ym (hvT v ym - lat M.2.2))))) =
    c ν * (wave pA (hvT v yp - lat M.1) * (wave pB (hvT v yq - lat M.2.1) *
        wave pT (hvT v ym - lat M.2.2))) *
      (ep (ph (batom v p βp 0) yp (hvT v yp - lat M.1)) *
        (ep (ph (batom v q βq 0) yq (hvT v yq - lat M.2.1)) *
          ep (ph (batom v m βm 0) ym (hvT v ym - lat M.2.2))))
  ring

/-- **The source as a finite sum of absolutely convergent series** of products of three atoms. -/
theorem lift_series {g H : ℕ} (hg : 5 ≤ g) {A : Atom ι} (hA : Cx g H A) {i p q m : Fin 4} {e f : ℤ}
    (hB : Base i p q m e f) {v : Tag ι} (tA : OfTag i v A) :
    ∃ c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ,
      (∀ k s n, ∑ w : PhaseShell (Fintype.card (T3 ι) + 1) n, ‖c k w.1‖ ≤
        shellK g (ampC (Fintype.card ι) (4 * H)) (Fintype.card (T3 ι)) s / ((2 : ℝ) ^ n) ^ s) ∧
      ∀ yp yq yi ym : ℝ, yi = yp + e * (yq - yp) → ym = yp + f * (yq - yp) →
        ∃ X : (ι → ℤ) × (ι → ℤ) → ℂ,
          A.eval yi = A.c * ∑ k ∈ cube ι (4 * H) ×ˢ cube ι (4 * H), X k ∧
          ∀ k, HasSum (fun ν : Fin (Fintype.card (T3 ι) + 1) → ℤ => c k ν *
            ((batom v p ((1 - e) * b0 A v i k.1) fun j => ν (emb (inA j))).eval yp *
              ((batom v q (e * b0 A v i k.1) fun j => ν (emb (inB j))).eval yq *
                (batom v m (((cq m : ℚ) : ℝ) * kap v k.2) fun j => ν (emb (inT j))).eval ym))) (X k) := by
  have hH : 1 ≤ H := by
    have := hA.base
    omega
  have hC : 0 ≤ ampC (Fintype.card ι) (4 * H) :=
    zero_le_one.trans (one_le_ampC (Fintype.card ι) (by omega : 1 ≤ 4 * H))
  choose c h1 _ h3 using fun k : (ι → ℤ) × (ι → ℤ) =>
    amp_expand (by omega : 1 ≤ g) hC (Φ := ampB A.χ e f k.1 k.2) (fun z h j => ampB_support z h j)
      (ampB_gev hg hH hA.gev hB.he hB.hf k.1 k.2)
  exact ⟨c, h1, fun yp yq yi ym hi hm => ⟨fun k => ∑ M ∈ actB v yp yq ym,
    ampB A.χ e f k.1 k.2 (lifB v yp yq ym M) *
      phB v p q m ((1 - e) * b0 A v i k.1) (e * b0 A v i k.1) (((cq m : ℚ) : ℝ) * kap v k.2) yp yq ym
        (lifB v yp yq ym M), split_base hH hA.supp hB tA hi hm,
    fun k => series_k (h3 k) v p q m _ _ _ yp yq ym⟩⟩

end Lattice

/-! ### The templates -/

section Template

variable {ι : Type} [Fintype ι]

/-- Residue vectors modulo the period. -/
def IsRes (n : ι → ℤ) : Prop := ∀ j, 0 ≤ n j ∧ n j < 8

/-- The unimodular template column of tag `v` in slot `l`: linear modulation `β`, character `n`. -/
def tmp1 (v : Tag ι) (l : Fin 4) (β : ℝ) (n : ι → ℤ) : Atom ι where
  lam := ((cq l : ℚ) : ℝ) * v.lam
  β := β
  θ := v.θ
  C := cq l • v.C
  χ := wave n
  c := 1

/-- **The template column**, normalized to supremum norm at most one. -/
def tmpl (v : Tag ι) (l : Fin 4) (β : ℝ) (n : ι → ℤ) : Atom ι :=
  { tmp1 v l β n with c := (((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) }

theorem tmpl_ofTag (v : Tag ι) (l : Fin 4) (β : ℝ) (n : ι → ℤ) : OfTag l v (tmpl v l β n) := ⟨rfl, rfl, rfl⟩

theorem tmp1_ofTag (v : Tag ι) (l : Fin 4) (β : ℝ) (n : ι → ℤ) : OfTag l v (tmp1 v l β n) := ⟨rfl, rfl, rfl⟩

theorem tmpl_eval (v : Tag ι) (l : Fin 4) (β : ℝ) (n : ι → ℤ) (y : ℝ) :
    (tmpl v l β n).eval y = ((((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * (tmp1 v l β n).eval y := by
  unfold Atom.eval
  show ((((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * ep (((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + β * y) *
      ∑' k, termU (wave n) (cq l • v.C) (hvT v y) k =
    ((((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * (1 * ep (((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + β * y) *
      ∑' k, termU (wave n) (cq l • v.C) (hvT v y) k)
  ring

/-- The templates are bounded by one. -/
theorem tmpl_norm (v : Tag ι) (l : Fin 4) (β : ℝ) (n : ι → ℤ) (y : ℝ) : ‖(tmpl v l β n).eval y‖ ≤ 1 := by
  have h5 : (0 : ℝ) < 5 ^ Fintype.card ι := by positivity
  have h := eval_le_five (ψ := tmp1 v l β n) (p := n) rfl rfl y
  rw [tmpl_eval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h5).le]
  calc ((5 : ℝ) ^ Fintype.card ι)⁻¹ * ‖(tmp1 v l β n).eval y‖ ≤
        ((5 : ℝ) ^ Fintype.card ι)⁻¹ * 5 ^ Fintype.card ι := mul_le_mul_of_nonneg_left h (inv_pos.2 h5).le
    _ = 1 := inv_mul_cancel₀ h5.ne'

theorem wave_cont (n : ι → ℤ) : Continuous (wave n) := by
  have h0 : 0 ≤ ∑ j, |(n j : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
  exact ((wave_gev (g := 5) le_rfl n (K := 1 + ∑ j, |(n j : ℝ)|) (by linarith) (by linarith)).1 0).continuous

theorem tmpl_cont (v : Tag ι) (l : Fin 4) (β : ℝ) (n : ι → ℤ) : Continuous (tmpl v l β n).eval :=
  Weyl.eval_continuous _ (wave_cont n) (wave_supp n)

/-- An external linear modulation of a template is a template. -/
theorem tmpl_mod (v : Tag ι) (l : Fin 4) (β δ : ℝ) (n : ι → ℤ) (y : ℝ) :
    (tmpl v l (β + δ) n).eval y = (tmpl v l β n).eval y * ep (δ * y) := by
  unfold Atom.eval
  show ((((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * ep (((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + (β + δ) * y) *
      ∑' k, termU (wave n) (cq l • v.C) (hvT v y) k =
    ((((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * ep (((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + β * y) *
      (∑' k, termU (wave n) (cq l • v.C) (hvT v y) k) * ep (δ * y)
  have h : ((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + (β + δ) * y =
      (((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + β * y) + δ * y := by ring
  rw [h, ep_add]
  ring

/-! ### The complexity of the templates -/

theorem cq_bh (l : Fin 4) : Cramer.BH 9 (cq l) := by
  match l with
  | 0 => exact ⟨-1, 1, one_pos, by norm_num, by norm_num, by
      show (-1 : ℚ) = ((-1 : ℤ) : ℚ) / ((1 : ℕ) : ℚ)
      norm_num⟩
  | 1 => exact ⟨3, 1, one_pos, by norm_num, by norm_num, by
      show (3 : ℚ) = ((3 : ℤ) : ℚ) / ((1 : ℕ) : ℚ)
      norm_num⟩
  | 2 => exact ⟨-3, 1, one_pos, by norm_num, by norm_num, by
      show (-3 : ℚ) = ((-3 : ℤ) : ℚ) / ((1 : ℕ) : ℚ)
      norm_num⟩
  | 3 => exact ⟨1, 1, one_pos, by norm_num, by norm_num, by
      show (1 : ℚ) = ((1 : ℤ) : ℚ) / ((1 : ℕ) : ℚ)
      norm_num⟩

/-- The data of a tag are bounded by `H`: dimension at most `log H` and matrix entries of height at most `H`. -/
structure Btag (H : ℕ) (v : Tag ι) : Prop where
  base : 2 ≤ H
  dim : (Fintype.card ι : ℝ) ≤ Real.log H
  height : ∀ i j, Cramer.BH H (v.C i j)

/-- **The complexity of a template is bounded in terms of the tag only.** -/
theorem tmp1_cx {g H : ℕ} (hg : 5 ≤ g) {v : Tag ι} (hv : Btag H v) (l : Fin 4) (β : ℝ) {n : ι → ℤ}
    (hn : IsRes n) : Cx g (facC (Fintype.card ι) H 2) (tmp1 v l β n) := by
  have hb := hv.base
  have h9 : 9 * H ≤ facC (Fintype.card ι) H 2 := Nat.le_add_right _ _
  have h2 : (2 : ℝ) ≤ (facC (Fintype.card ι) H 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ facC (Fintype.card ι) H 2)
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hHf : (H : ℝ) ≤ (facC (Fintype.card ι) H 2 : ℕ) := by
    exact_mod_cast (by omega : H ≤ facC (Fintype.card ι) H 2)
  have hd0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * 2 ^ (2 + 1) := by positivity
  have hsum : ∑ j, |((n j : ℤ) : ℝ)| ≤ 1 + (Fintype.card ι : ℝ) * 2 ^ (2 + 1) := by
    have h1 : ∀ j, |((n j : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (2 + 1) := by
      intro j
      obtain ⟨a1, a2⟩ := hn j
      have a3 : (0 : ℝ) ≤ n j := by exact_mod_cast a1
      have a4 : (n j : ℝ) < 8 := by exact_mod_cast a2
      have h8 : (2 : ℝ) ^ (2 + 1) = 8 := by norm_num
      rw [abs_of_nonneg a3, h8]
      exact a4.le
    calc ∑ j, |((n j : ℤ) : ℝ)| ≤ ∑ _j : ι, (2 : ℝ) ^ (2 + 1) := sum_le_sum fun j _ => h1 j
      _ = (Fintype.card ι : ℝ) * 2 ^ (2 + 1) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by linarith
  refine ⟨by omega, hv.dim.trans (Real.log_le_log hH0 hHf), fun i j => ?_, fun w hw j => ?_, ?_, ?_⟩
  · show Cramer.BH _ (cq l * v.C i j)
    exact (bh_mul (cq_bh l) (hv.height i j)).mono h9
  · exact (wave_supp n w hw j).trans h2
  · have hc0 := one_le_cutC (Fintype.card ι)
    refine (wave_gev hg n (by linarith) hsum).mono (by positivity) ?_
    rw [cutC_eq]
    unfold facC
    push_cast
    have hH : (0 : ℝ) ≤ H := hH0.le
    linarith
  · show ‖(1 : ℂ)‖ = 1
    exact norm_one

/-! ### Reducing the character index -/

/-- The residue of `-n` modulo eight. -/
def rr (n : ι → ℤ) (j : ι) : ℤ := -n j % 8

/-- The quotient of `-n` by eight. -/
def ss (n : ι → ℤ) (j : ι) : ℤ := -n j / 8

theorem rr_res (n : ι → ℤ) : IsRes (rr n) := fun j =>
  ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

theorem rr_ss (n : ι → ℤ) (j : ι) : n j = -(8 * ss n j + rr n j) := by
  unfold ss rr
  omega

theorem bump_conj (w : ι → ℝ) : conj (bump w) = bump w := by
  unfold bump
  rw [map_prod]
  refine prod_congr rfl fun j _ => ?_
  unfold bump0 st
  rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

theorem wave_split (n : ι → ℤ) (w : ι → ℝ) :
    wave n w = ep (-∑ j, (ss n j : ℝ) * w j) * conj (wave (rr n) w) := by
  unfold wave
  rw [map_mul, bump_conj, ep_neg]
  have h : ∑ j, (n j : ℝ) * (w j / 8) =
      -(∑ j, (ss n j : ℝ) * w j) + -(∑ j, (rr n j : ℝ) * (w j / 8)) := by
    rw [← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h1 : (n j : ℝ) = -(8 * (ss n j : ℝ) + (rr n j : ℝ)) := by
      have h2 : ((n j : ℤ) : ℝ) = ((-(8 * ss n j + rr n j) : ℤ) : ℝ) :=
        congrArg (fun z : ℤ => (z : ℝ)) (rr_ss n j)
      rw [h2, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rw [h1]
    ring
  rw [h, ep_add]
  ring

theorem ring5 {E₁ E₂ T F G : ℂ} (h : F * G = 1) : 1 * E₁ * (E₂ * T) = F * (G * (E₁ * E₂) * T) := by
  linear_combination (-(E₁ * E₂ * T)) * h

/-- **The factor in slot `l` is a multiple of a conjugate template**: "only the residue `r` enters the template,
and the other part is an allowed linear modulation". -/
theorem batom_eval (v : Tag ι) (l : Fin 4) (β : ℝ) (n : ι → ℤ) (y : ℝ) :
    (batom v l β n).eval y = (((5 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) *
      conj ((tmpl v l ((∑ j, (ss n j : ℝ) * v.θ j) - β) (rr n)).eval y) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ∑ j, (ss n j : ℝ) * v.θ j := ⟨_, rfl⟩
  rw [← hτ]
  have h50 : (0 : ℝ) < 5 ^ Fintype.card ι := by positivity
  have h5 : (((5 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) * ((((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ h50.ne', Complex.ofReal_one]
  have hterm : ∀ k, termU (wave n) ((-cq l) • v.C) (hvT v y) k =
      ep (-(τ * y)) * conj (termU (wave (rr n)) (cq l • v.C) (hvT v y) k) := by
    intro k
    unfold termU
    have e1 : ep (-∑ j, (ss n j : ℝ) * (hvT v y - lat k) j) = ep (-(τ * y)) := by
      have e2 : -∑ j, (ss n j : ℝ) * (hvT v y - lat k) j = -(τ * y) + ((∑ j, ss n j * k j : ℤ) : ℝ) := by
        rw [hτ, sum_mul, Int.cast_sum, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        show -((ss n j : ℝ) * (v.θ j * y - (k j : ℝ))) =
          -((ss n j : ℝ) * v.θ j * y) + ((ss n j * k j : ℤ) : ℝ)
        rw [Int.cast_mul]
        ring
      rw [e2, ep_add, ep_int, mul_one]
    have e3 : ep (qf ((-cq l) • v.C) (hvT v y) (hvT v y - lat k)) =
        conj (ep (qf (cq l • v.C) (hvT v y) (hvT v y - lat k))) := by
      rw [ep_neg, qf_smul_mat, qf_smul_mat, Rat.cast_neg, neg_mul]
    rw [wave_split, e1, e3, map_mul]
    ring
  have e4 : ep (-(((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + (τ - β) * y)) =
      ep (-((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + β * y) * ep (-(τ * y)) := by
    rw [← ep_add]
    congr 1
    ring
  unfold Atom.eval
  show 1 * ep (-((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + β * y) *
      ∑' k, termU (wave n) ((-cq l) • v.C) (hvT v y) k =
    (((5 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) * conj ((((((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ)) *
      ep (((cq l : ℚ) : ℝ) * v.lam * y ^ 2 + (τ - β) * y) *
        ∑' k, termU (wave (rr n)) (cq l • v.C) (hvT v y) k)
  rw [tsum_congr hterm, tsum_mul_left, map_mul, map_mul, Complex.conj_ofReal, ep_neg, Complex.conj_tsum, e4]
  exact ring5 h5

end Template

/-! ### The expansion over a countable index set -/

/-- A series over a product of a finite and a countable set. -/
theorem hasSum_fin_prod {K N : Type*} [Fintype K] {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {F : K × N → E} {X : K → E} (hs : Summable F) (h : ∀ k, HasSum (fun n => F (k, n)) (X k)) :
    HasSum F (∑ k, X k) := by
  have h1 : HasSum X (∑' z, F z) := hs.hasSum.prod_fiberwise h
  have h2 : ∑' z, F z = ∑ k, X k := h1.unique (hasSum_fintype X)
  rw [← h2]
  exact hs.hasSum

theorem shellK_nonneg {g : ℕ} {A : ℝ} (hA : 0 ≤ A) (D q : ℕ) : 0 ≤ shellK g A D q := by
  have h1 := gB_nonneg (g := g) hA 0
  have h2 := gB_nonneg (g := g) hA (D + 1 + q)
  unfold shellK
  positivity

/-- **The expansion of a pure source column.**  A column of complexity at most `H` and normalized tag `v` in slot `i`
is an absolutely convergent series of products of conjugate templates of the same tag in the other three slots, with
arbitrary linear modulations; the sum of the absolute coefficients is quasi-polynomial in `H` (`mass_quasi`). -/
theorem lift_expansion {ι : Type} [Fintype ι] {g H : ℕ} (hg : 5 ≤ g) {A : Atom ι} (hA : Cx g H A) {v : Tag ι}
    {i : Fin 4} (tA : OfTag i v A) :
    ∃ (J : Type) (_ : Countable J) (b : J → ℂ) (n : J → Fin 4 → ι → ℤ) (β : J → Fin 4 → ℝ) (S : ℝ),
      (∀ z l, IsRes (n z l)) ∧ HasSum (fun z => ‖b z‖) S ∧ S ≤ 2 * massC g 1 (Fintype.card ι) (4 * H) ∧
        ∀ x t : ℝ, HasSum (fun z => b z * ∏ l, if l = i then 1 else
          conj ((tmpl v l (β z l) (n z l)).eval (x + Detect.sl l * t))) (A.eval (x + Detect.sl i * t)) := by
  classical
  obtain ⟨p, q, m, e, f, hB⟩ := base_exists i
  obtain ⟨c, h1, h2⟩ := lift_series hg hA hB tA
  have hH : 1 ≤ H := by
    have := hA.base
    omega
  have hC : 0 ≤ ampC (Fintype.card ι) (4 * H) :=
    zero_le_one.trans (one_le_ampC (Fintype.card ι) (by omega : 1 ≤ 4 * H))
  obtain ⟨T, hT⟩ : ∃ T, T = cube ι (4 * H) ×ˢ cube ι (4 * H) := ⟨_, rfl⟩
  rw [← hT] at h2
  obtain ⟨F5, hF5⟩ : ∃ F5 : ℝ, F5 = 5 ^ Fintype.card ι := ⟨_, rfl⟩
  have hF0 : 0 ≤ F5 := by
    rw [hF5]
    positivity
  have h125 : F5 ^ 3 = 125 ^ Fintype.card ι := by
    rw [hF5, ← pow_mul, mul_comm, pow_mul]
    norm_num
  -- the raw data in the slot `l`
  obtain ⟨pv, hpv⟩ : ∃ pv : (T × (Fin (Fintype.card (T3 ι) + 1) → ℤ)) → Fin 4 → ι → ℤ, pv = fun z l =>
      if l = p then (fun j => z.2 (emb (inA j))) else if l = q then (fun j => z.2 (emb (inB j))) else
        fun j => z.2 (emb (inT j)) := ⟨_, rfl⟩
  obtain ⟨bv, hbv⟩ : ∃ bv : (T × (Fin (Fintype.card (T3 ι) + 1) → ℤ)) → Fin 4 → ℝ, bv = fun z l =>
      if l = p then (1 - e) * b0 A v i z.1.1.1 else if l = q then e * b0 A v i z.1.1.1 else
        ((cq m : ℚ) : ℝ) * kap v z.1.1.2 := ⟨_, rfl⟩
  have pp : ∀ z, pv z p = fun j => z.2 (emb (inA j)) := fun z => by
    rw [hpv]
    exact if_pos rfl
  have pq : ∀ z, pv z q = fun j => z.2 (emb (inB j)) := fun z => by
    rw [hpv]
    exact (if_neg hB.pq).trans (if_pos rfl)
  have pm : ∀ z, pv z m = fun j => z.2 (emb (inT j)) := fun z => by
    rw [hpv]
    exact (if_neg hB.pm).trans (if_neg hB.qm)
  have vp : ∀ z, bv z p = (1 - e) * b0 A v i z.1.1.1 := fun z => by
    rw [hbv]
    exact if_pos rfl
  have vq : ∀ z, bv z q = e * b0 A v i z.1.1.1 := fun z => by
    rw [hbv]
    exact (if_neg hB.pq).trans (if_pos rfl)
  have vm : ∀ z, bv z m = ((cq m : ℚ) : ℝ) * kap v z.1.1.2 := fun z => by
    rw [hbv]
    exact (if_neg hB.pm).trans (if_neg hB.qm)
  -- the mass
  have hrow : ∀ k, Summable (fun ν => ‖c k ν‖) ∧
      ∑' ν, ‖c k ν‖ ≤ 2 * shellK g (ampC (Fintype.card ι) (4 * H)) (Fintype.card (T3 ι)) 1 := by
    intro k
    refine lattice_summable _ (c k) _ (1 / 2) (shellK_nonneg hC _ _) (by norm_num) le_rfl fun n => ?_
    refine (h1 k 1 n).trans (le_of_eq ?_)
    rw [pow_one, one_div, inv_pow, ← div_eq_mul_inv]
  have hcn : ‖A.c‖ = 1 := hA.unit
  have hbn : ∀ z : T × (Fin (Fintype.card (T3 ι) + 1) → ℤ),
      ‖A.c * c z.1.1 z.2 * ((F5 ^ 3 : ℝ) : ℂ)‖ = ‖c z.1.1 z.2‖ * F5 ^ 3 := fun z => by
    rw [norm_mul, norm_mul, hcn, one_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hF0 3)]
  have hN0 : ∀ z : T × (Fin (Fintype.card (T3 ι) + 1) → ℤ), 0 ≤ ‖c z.1.1 z.2‖ * F5 ^ 3 := fun z =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hF0 3)
  have hsN : Summable fun z : T × (Fin (Fintype.card (T3 ι) + 1) → ℤ) => ‖c z.1.1 z.2‖ * F5 ^ 3 :=
    (summable_prod_of_nonneg (f := fun z : T × (Fin (Fintype.card (T3 ι) + 1) → ℤ) =>
      ‖c z.1.1 z.2‖ * F5 ^ 3) hN0).2 ⟨fun k => (hrow k.1).1.mul_right _, (hasSum_fintype _).summable⟩
  have hsum : HasSum (fun z : T × (Fin (Fintype.card (T3 ι) + 1) → ℤ) => ‖c z.1.1 z.2‖ * F5 ^ 3)
      (∑ k : T, (∑' ν, ‖c k.1 ν‖) * F5 ^ 3) :=
    hasSum_fin_prod hsN fun k => (hrow k.1).1.hasSum.mul_right _
  refine ⟨T × (Fin (Fintype.card (T3 ι) + 1) → ℤ), inferInstance,
    fun z => A.c * c z.1.1 z.2 * ((F5 ^ 3 : ℝ) : ℂ), fun z l => rr (pv z l),
    fun z l => (∑ j, (ss (pv z l) j : ℝ) * v.θ j) - bv z l, ∑ k : T, (∑' ν, ‖c k.1 ν‖) * F5 ^ 3,
    fun z l => rr_res _, hsum.congr_fun hbn, ?_, fun x t => ?_⟩
  · -- the total mass
    have hcard : (Fintype.card T : ℝ) = (((2 * (4 * H) + 11) ^ Fintype.card ι : ℕ) : ℝ) ^ 2 := by
      rw [Fintype.card_coe, hT, card_product, cube_card, Nat.cast_mul, pow_two]
    calc ∑ k : T, (∑' ν, ‖c k.1 ν‖) * F5 ^ 3
        ≤ ∑ _k : T, 2 * shellK g (ampC (Fintype.card ι) (4 * H)) (Fintype.card (T3 ι)) 1 * F5 ^ 3 :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hrow k.1).2 (pow_nonneg hF0 3)
      _ = 2 * massC g 1 (Fintype.card ι) (4 * H) := by
          rw [sum_const, card_univ, nsmul_eq_mul, hcard, h125]
          have e3 : shellK g (ampC (Fintype.card ι) (4 * H)) (Fintype.card (T3 ι)) 1 =
              shellK g (ampC (Fintype.card ι) (4 * H)) (3 * Fintype.card ι) 1 := by rw [card_T3]
          rw [e3]
          unfold massC
          ring
  · -- the expansion
    obtain ⟨X, hX1, hX2⟩ := h2 _ _ _ _ (hB.yi x t) (hB.ym x t)
    obtain ⟨τ, hτ⟩ : ∃ τ : (T × (Fin (Fintype.card (T3 ι) + 1) → ℤ)) → Fin 4 → ℂ, τ = fun z l =>
        conj ((tmpl v l ((∑ j, (ss (pv z l) j : ℝ) * v.θ j) - bv z l) (rr (pv z l))).eval
          (x + Detect.sl l * t)) := ⟨_, rfl⟩
    have hτ1 : ∀ z l, ‖τ z l‖ ≤ 1 := fun z l => by
      rw [hτ]
      show ‖conj _‖ ≤ 1
      rw [RCLike.norm_conj]
      exact tmpl_norm _ _ _ _ _
    have hb5 : ∀ z l, (batom v l (bv z l) (pv z l)).eval (x + Detect.sl l * t) = (F5 : ℂ) * τ z l := by
      intro z l
      rw [batom_eval, hF5, hτ]
      first
        | done
        | rfl
    -- the terms
    have hterm : ∀ (k : T) (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ),
        A.c * c k.1 ν * ((F5 ^ 3 : ℝ) : ℂ) * ∏ l, (if l = i then 1 else τ (k, ν) l) =
          A.c * (c k.1 ν *
            ((batom v p ((1 - e) * b0 A v i k.1.1) fun j => ν (emb (inA j))).eval (x + Detect.sl p * t) *
              ((batom v q (e * b0 A v i k.1.1) fun j => ν (emb (inB j))).eval (x + Detect.sl q * t) *
                (batom v m (((cq m : ℚ) : ℝ) * kap v k.1.2) fun j => ν (emb (inT j))).eval
                  (x + Detect.sl m * t)))) := by
      intro k ν
      have b1 : (batom v p ((1 - e) * b0 A v i k.1.1) fun j => ν (emb (inA j))).eval
          (x + Detect.sl p * t) = (F5 : ℂ) * τ (k, ν) p := by
        have h := hb5 (k, ν) p
        rw [pp, vp] at h
        exact h
      have b2 : (batom v q (e * b0 A v i k.1.1) fun j => ν (emb (inB j))).eval
          (x + Detect.sl q * t) = (F5 : ℂ) * τ (k, ν) q := by
        have h := hb5 (k, ν) q
        rw [pq, vq] at h
        exact h
      have b3 : (batom v m (((cq m : ℚ) : ℝ) * kap v k.1.2) fun j => ν (emb (inT j))).eval
          (x + Detect.sl m * t) = (F5 : ℂ) * τ (k, ν) m := by
        have h := hb5 (k, ν) m
        rw [pm, vm] at h
        exact h
      rw [← hB.prod, b1, b2, b3, Complex.ofReal_pow]
      ring
    have hsF : Summable fun z : T × (Fin (Fintype.card (T3 ι) + 1) → ℤ) =>
        A.c * c z.1.1 z.2 * ((F5 ^ 3 : ℝ) : ℂ) * ∏ l, (if l = i then 1 else τ z l) := by
      refine Summable.of_norm_bounded hsN fun z => ?_
      rw [norm_mul, hbn]
      refine mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_nonneg hF0 3)) ?_
      rw [norm_prod]
      refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
      split_ifs
      · rw [norm_one]
      · exact hτ1 z l
    have h3 : HasSum (fun z : T × (Fin (Fintype.card (T3 ι) + 1) → ℤ) =>
        A.c * c z.1.1 z.2 * ((F5 ^ 3 : ℝ) : ℂ) * ∏ l, (if l = i then 1 else τ z l))
          (∑ k : T, A.c * X k.1) :=
      hasSum_fin_prod hsF fun k => ((hX2 k.1).mul_left A.c).congr_fun fun ν => hterm k ν
    have h4 : ∑ k : T, A.c * X k.1 = A.eval (x + Detect.sl i * t) := by
      rw [hX1, mul_sum]
      exact sum_coe_sort T fun k => A.c * X k
    rw [h4] at h3
    refine h3.congr_fun fun z => ?_
    show A.c * c z.1.1 z.2 * ((F5 ^ 3 : ℝ) : ℂ) * ∏ l, (if l = i then 1 else
        conj ((tmpl v l ((∑ j, (ss (pv z l) j : ℝ) * v.θ j) - bv z l) (rr (pv z l))).eval
          (x + Detect.sl l * t))) =
      A.c * c z.1.1 z.2 * ((F5 ^ 3 : ℝ) : ℂ) * ∏ l, (if l = i then 1 else τ z l)
    rw [hτ]
    first
      | done
      | rfl

end

end TrilinearHilbert.Manuscript.Separate

/-!
# Lemma 6.6 (p. 47): the bound for one separated term

"Zero-extend the demodulated target … to a fixed larger interval and Fourier-expand it there.  Its coefficients are
normalized moments of the residual with same-tag templates and arbitrary linear modulations.  If their supremum is
`M`, the resulting integral is bounded by `M ∑ |A_m B_m| ≤ M (∑ |A_m|²)^{1/2} (∑ |B_m|²)^{1/2}`. … These families
are Bessel on the fixed integration intervals. … Fourier expansions can first be finite; `L²` convergence and the
same Bessel estimate pass to the limit."

The fixed larger interval is `(-8, 8]`.

* `fourier_ep`, `char_box`, `parseval_box` — characters and Parseval's identity on `(-8, 8]`;
* `approx16` — finite Fourier sums with the exact coefficients approximate a square-integrable function;
* `bessel_two` — Bessel's inequality over a finite set of integers;
* `bil_in`, `bil_out` — the trivial bound `|∫∫ U(z) U'(w) F(ξz + ζw)| ≤ √3 ‖F‖₂`;
* **`bil`** — `|∫∫ U(z) U'(w) Z(ξz + ζw)| ≤ 7 M` when every Fourier integral of `Z` is at most `M`;
* `series_int'` — integrating a series term by term, for a countable index set;
* **`bil_kernel`** — the same with an admissible kernel, by its absolutely convergent Fourier series.
-/

namespace TrilinearHilbert.Manuscript.Separate

open MeasureTheory Finset Weyl
open Chart (ep ep_norm ep_add ep_zero ep_int ep_neg)
open Bands (cs_line Sp pt)
open VonNeumann (Admissible)
open Detect (sl sl_ne sl_inv)
open Identities (xi ze)
open scoped Classical Real

noncomputable section

/-! ### Characters on the box -/

theorem fourier_ep {T : ℝ} (n : ℤ) (x : ℝ) : (fourier n (x : AddCircle T) : ℂ) = ep ((n : ℝ) / T * x) := by
  rw [fourier_coe_apply]
  unfold Chart.ep
  congr 1
  push_cast
  ring

/-- Orthogonality of the characters of period sixteen. -/
theorem char_box (k : ℤ) : ∫ y in Set.Ioc (-8 : ℝ) 8, ep ((k : ℝ) / 16 * y) = if k = 0 then 16 else 0 := by
  have h8 : (-8 : ℝ) ≤ 8 := by norm_num
  by_cases hk : k = 0
  · rw [if_pos hk, hk]
    have e : ∀ y : ℝ, ep (((0 : ℤ) : ℝ) / 16 * y) = 1 := fun y => by
      rw [Int.cast_zero, zero_div, zero_mul, ep_zero]
    have hv : (volume : Measure ℝ).real (Set.Ioc (-8 : ℝ) 8) = 8 - -8 := Real.volume_real_Ioc_of_le h8
    rw [integral_congr_ae (ae_of_all _ e), integral_const, measureReal_restrict_apply_univ, hv,
      Complex.real_smul, mul_one]
    norm_num
  · rw [if_neg hk]
    have hθ : (k : ℝ) / 16 ≠ 0 := div_ne_zero (by exact_mod_cast hk) (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((2 * π : ℝ) : ℂ) * Complex.I * (((k : ℝ) / 16 : ℝ) : ℂ) := ⟨_, rfl⟩
    have hc0 : c ≠ 0 := by
      rw [hc]
      refine mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hθ)
      exact Complex.ofReal_ne_zero.2 (by positivity : (0 : ℝ) < 2 * π).ne'
    have h1 : ∀ w ∈ Set.uIcc (-8 : ℝ) 8, HasDerivAt (fun w : ℝ => ep ((k : ℝ) / 16 * w))
        (c * ep ((k : ℝ) / 16 * w)) w := fun w _ => by
      rw [hc]
      exact ep_line _ w
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((continuous_const.mul (ep_line_cont ((k : ℝ) / 16))).intervalIntegrable (-8) 8)
    have h3 : ep ((k : ℝ) / 16 * 8) - ep ((k : ℝ) / 16 * -8) = 0 := by
      have e : (k : ℝ) / 16 * 8 = (k : ℝ) / 16 * -8 + k := by ring
      rw [e, ep_add, ep_int, mul_one, sub_self]
    rw [h3, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h8] at h2
    exact (mul_eq_zero.1 h2).resolve_left hc0

/-- **Parseval's identity on `(-8, 8]`.** -/
theorem parseval_box {g : ℝ → ℂ} (hg : MemLp g 2 ((volume : Measure ℝ).restrict (Set.Ioc (-8) 8))) :
    HasSum (fun n : ℤ => ‖∫ y in Set.Ioc (-8 : ℝ) 8, g y * ep (-((n : ℝ) / 16) * y)‖ ^ 2)
      (16 * ∫ y in Set.Ioc (-8 : ℝ) 8, ‖g y‖ ^ 2) := by
  have hab : (-8 : ℝ) < 8 := by norm_num
  have e1 : (8 : ℝ) - -8 = 16 := by norm_num
  have h1 := hasSum_sq_fourierCoeffOn hab hg
  have hn16 : ‖(1 / 16 : ℝ)‖ = 1 / 16 := Real.norm_of_nonneg (by norm_num)
  have h2 : ∀ n : ℤ, ‖fourierCoeffOn hab g n‖ ^ 2 =
      1 / 256 * ‖∫ y in Set.Ioc (-8 : ℝ) 8, g y * ep (-((n : ℝ) / 16) * y)‖ ^ 2 := by
    intro n
    have e2 : ∫ x in (-8 : ℝ)..8, (fourier (-n) (x : AddCircle ((8 : ℝ) - -8)) : ℂ) • g x =
        ∫ y in Set.Ioc (-8 : ℝ) 8, g y * ep (-((n : ℝ) / 16) * y) := by
      rw [intervalIntegral.integral_of_le hab.le]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have e3 : (fourier (-n) (y : AddCircle ((8 : ℝ) - -8)) : ℂ) = ep (-((n : ℝ) / 16) * y) := by
        rw [fourier_ep, e1, Int.cast_neg, neg_div]
      show (fourier (-n) (y : AddCircle ((8 : ℝ) - -8)) : ℂ) * g y = g y * ep (-((n : ℝ) / 16) * y)
      rw [e3]
      exact mul_comm _ _
    have e4 : fourierCoeffOn hab g n = (1 / ((8 : ℝ) - -8)) •
        ∫ y in Set.Ioc (-8 : ℝ) 8, g y * ep (-((n : ℝ) / 16) * y) :=
      (fourierCoeffOn_eq_integral g n hab).trans (congrArg (fun I : ℂ => (1 / ((8 : ℝ) - -8)) • I) e2)
    rw [e4, e1, norm_smul, hn16, mul_pow]
    norm_num
  have e5 : ∫ x in (-8 : ℝ)..8, ‖g x‖ ^ 2 = ∫ y in Set.Ioc (-8 : ℝ) 8, ‖g y‖ ^ 2 :=
    intervalIntegral.integral_of_le hab.le
  have e6 : (256 : ℝ) * (((8 : ℝ) - -8)⁻¹ • ∫ x in (-8 : ℝ)..8, ‖g x‖ ^ 2) =
      16 * ∫ y in Set.Ioc (-8 : ℝ) 8, ‖g y‖ ^ 2 := by
    rw [e5, e1, smul_eq_mul]
    ring
  rw [← e6]
  refine (h1.mul_left (256 : ℝ)).congr_fun fun n => ?_
  rw [h2]
  ring

/-- A trigonometric polynomial is square integrable on the box. -/
theorem trig_two (s : Finset ℤ) (c : ℤ → ℂ) :
    MemLp (fun y : ℝ => ∑ m ∈ s, 1 / 16 * c m * ep ((m : ℝ) / 16 * y)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc (-8) 8)) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (-8 : ℝ) 8)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have h1 : Continuous fun y : ℝ => ∑ m ∈ s, 1 / 16 * c m * ep ((m : ℝ) / 16 * y) :=
    continuous_finsetSum _ fun m _ => continuous_const.mul (ep_line_cont _)
  refine MemLp.of_bound h1.aestronglyMeasurable (∑ m ∈ s, ‖1 / 16 * c m‖) (ae_of_all _ fun y => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, ep_norm, mul_one]

/-- **Finite Fourier sums approximate in `L²`.** -/
theorem approx16 {Z : ℝ → ℂ} (h0 : ∀ y, y ∉ Set.Ico (0 : ℝ) 1 → Z y = 0)
    (hZ : MemLp Z 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℤ, ∫ y in Set.Ioc (-8 : ℝ) 8, ‖Z y - ∑ m ∈ s, 1 / 16 *
      (∫ x, Z x * ep (-((m : ℝ) / 16) * x)) * ep ((m : ℝ) / 16 * y)‖ ^ 2 ≤ ε := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = fun (m : ℤ) => ∫ x, Z x * ep (-((m : ℝ) / 16) * x) := ⟨_, rfl⟩
  have hce : ∀ m : ℤ, ∫ x, Z x * ep (-((m : ℝ) / 16) * x) = c m := fun m => by rw [hc]
  simp only [hce]
  have hbox : ∀ m : ℤ, ∫ y in Set.Ioc (-8 : ℝ) 8, Z y * ep (-((m : ℝ) / 16) * y) = c m := fun m => by
    rw [← hce]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      show Z y * ep (-((m : ℝ) / 16) * y) = 0
      rw [h0 y fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩, zero_mul]
  have hZb : MemLp Z 2 ((volume : Measure ℝ).restrict (Set.Ioc (-8) 8)) :=
    hZ.mono_measure Measure.restrict_le_self
  have p1 := parseval_box hZb
  simp only [hbox] at p1
  obtain ⟨S, hS⟩ : ∃ S, S = 16 * ∫ y in Set.Ioc (-8 : ℝ) 8, ‖Z y‖ ^ 2 := ⟨_, rfl⟩
  rw [← hS] at p1
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (lt_isLUB_iff (isLUB_hasSum (fun n => sq_nonneg ‖c n‖) p1)).1
    (by linarith : S - 16 * ε < S)
  have hs' : S - 16 * ε < ∑ m ∈ s, ‖c m‖ ^ 2 := hs
  refine ⟨s, ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℂ, P = fun y => ∑ m ∈ s, 1 / 16 * c m * ep ((m : ℝ) / 16 * y) := ⟨_, rfl⟩
  have hPe : ∀ y, P y = ∑ m ∈ s, 1 / 16 * c m * ep ((m : ℝ) / 16 * y) := fun y => by rw [hP]
  have cP : Continuous P := by
    rw [hP]
    exact continuous_finsetSum _ fun m _ => continuous_const.mul (ep_line_cont _)
  have hPb : MemLp P 2 ((volume : Measure ℝ).restrict (Set.Ioc (-8) 8)) := by
    rw [hP]
    exact trig_two s c
  have p2 := parseval_box (g := fun y => Z y - P y) (hZb.sub hPb)
  -- the coefficients of the difference
  have iE : ∀ θ : ℝ, Integrable (fun y : ℝ => ep (θ * y)) ((volume : Measure ℝ).restrict (Set.Ioc (-8) 8)) :=
    fun θ => (ep_line_cont θ).integrableOn_Ioc
  have iZ : ∀ n : ℤ, Integrable (fun y => Z y * ep (-((n : ℝ) / 16) * y))
      ((volume : Measure ℝ).restrict (Set.Ioc (-8) 8)) := fun n =>
    (bd_int (int_of_two h0 hZ) (ep_line_cont (-((n : ℝ) / 16))).aestronglyMeasurable (B := 1)
      fun w => (ep_norm _).le).integrableOn
  have iP : ∀ n : ℤ, Integrable (fun y => P y * ep (-((n : ℝ) / 16) * y))
      ((volume : Measure ℝ).restrict (Set.Ioc (-8) 8)) := fun n =>
    (cP.mul (ep_line_cont (-((n : ℝ) / 16)))).integrableOn_Ioc
  have hcof : ∀ n : ℤ, ∫ y in Set.Ioc (-8 : ℝ) 8, (Z y - P y) * ep (-((n : ℝ) / 16) * y) =
      if n ∈ s then 0 else c n := by
    intro n
    have e1 : ∀ y, P y * ep (-((n : ℝ) / 16) * y) =
        ∑ m ∈ s, 1 / 16 * c m * ep (((m - n : ℤ) : ℝ) / 16 * y) := by
      intro y
      rw [hPe, sum_mul]
      refine sum_congr rfl fun m _ => ?_
      have e : ((m - n : ℤ) : ℝ) / 16 * y = (m : ℝ) / 16 * y + -((n : ℝ) / 16) * y := by
        rw [Int.cast_sub]
        ring
      rw [e, ep_add]
      ring
    have e2 : ∀ m ∈ s, ∫ y in Set.Ioc (-8 : ℝ) 8, 1 / 16 * c m * ep (((m - n : ℤ) : ℝ) / 16 * y) =
        if m = n then c m else 0 := by
      intro m _
      rw [integral_const_mul, char_box]
      by_cases h : m = n
      · rw [if_pos h, if_pos (sub_eq_zero.2 h)]
        ring
      · rw [if_neg h, if_neg (sub_ne_zero.2 h), mul_zero]
    have e3 : ∫ y in Set.Ioc (-8 : ℝ) 8, P y * ep (-((n : ℝ) / 16) * y) = if n ∈ s then c n else 0 := by
      calc ∫ y in Set.Ioc (-8 : ℝ) 8, P y * ep (-((n : ℝ) / 16) * y)
          = ∫ y in Set.Ioc (-8 : ℝ) 8, ∑ m ∈ s, 1 / 16 * c m * ep (((m - n : ℤ) : ℝ) / 16 * y) :=
            integral_congr_ae (ae_of_all _ e1)
        _ = ∑ m ∈ s, ∫ y in Set.Ioc (-8 : ℝ) 8, 1 / 16 * c m * ep (((m - n : ℤ) : ℝ) / 16 * y) :=
            integral_finsetSum _ fun m _ => (iE _).const_mul _
        _ = ∑ m ∈ s, if m = n then c m else 0 := sum_congr rfl e2
        _ = if n ∈ s then c n else 0 := Finset.sum_ite_eq' s n c
    calc ∫ y in Set.Ioc (-8 : ℝ) 8, (Z y - P y) * ep (-((n : ℝ) / 16) * y)
        = ∫ y in Set.Ioc (-8 : ℝ) 8, (Z y * ep (-((n : ℝ) / 16) * y) - P y * ep (-((n : ℝ) / 16) * y)) :=
          integral_congr_ae (ae_of_all _ fun y => sub_mul _ _ _)
      _ = c n - if n ∈ s then c n else 0 := by rw [integral_sub (iZ n) (iP n), hbox, e3]
      _ = if n ∈ s then 0 else c n := by
          split_ifs
          · exact sub_self _
          · exact sub_zero _
  -- compare the two sums
  have k1 : HasSum (fun n : ℤ => if n ∈ s then (0 : ℝ) else ‖c n‖ ^ 2) (S - ∑ m ∈ s, ‖c m‖ ^ 2) := by
    have h1 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := s)
      (f := fun n : ℤ => if n ∈ s then ‖c n‖ ^ 2 else (0 : ℝ)) fun n hn => if_neg hn
    rw [sum_congr rfl fun n hn => if_pos hn] at h1
    refine (p1.sub h1).congr_fun fun n => ?_
    split_ifs
    · rw [sub_self]
    · rw [sub_zero]
  have k2 : HasSum (fun n : ℤ => if n ∈ s then (0 : ℝ) else ‖c n‖ ^ 2)
      (16 * ∫ y in Set.Ioc (-8 : ℝ) 8, ‖Z y - P y‖ ^ 2) := by
    refine p2.congr_fun fun n => ?_
    show (if n ∈ s then (0 : ℝ) else ‖c n‖ ^ 2) =
      ‖∫ y in Set.Ioc (-8 : ℝ) 8, (Z y - P y) * ep (-((n : ℝ) / 16) * y)‖ ^ 2
    rw [hcof]
    split_ifs
    · rw [norm_zero, zero_pow two_ne_zero]
    · rfl
  have e := k2.unique k1
  have key : ∫ y in Set.Ioc (-8 : ℝ) 8, ‖Z y - P y‖ ^ 2 ≤ ε := by linarith
  rw [hP] at key
  exact key

/-- **Bessel's inequality over a finite set of integers.** -/
theorem bessel_two {U : ℝ → ℂ} (hU : Unit2 U) {β : ℝ} (hβ : β ≠ 0) (s : Finset ℤ) :
    ∑ n ∈ s, ‖∫ z, U z * ep ((n : ℝ) * β * z)‖ ^ 2 ≤ 2 * (1 + 1 / |β|) := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ, f = fun (n : ℤ) => ‖∫ z, U z * ep ((n : ℝ) * β * z)‖ ^ 2 := ⟨_, rfl⟩
  have hfe : ∀ n : ℤ, ‖∫ z, U z * ep ((n : ℝ) * β * z)‖ ^ 2 = f n := fun n => by rw [hf]
  have f0 : ∀ n, 0 ≤ f n := fun n => by
    rw [← hfe]
    exact sq_nonneg _
  have hb0 : 0 ≤ 1 + 1 / |β| := by positivity
  have hone : (1 + 1 / |β|) * ∫ w, ‖U w‖ ^ 2 ≤ 1 + 1 / |β| := by
    calc (1 + 1 / |β|) * ∫ w, ‖U w‖ ^ 2 ≤ (1 + 1 / |β|) * 1 := mul_le_mul_of_nonneg_left hU.le hb0
      _ = _ := mul_one _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ∈ s, n.natAbs < N :=
    ⟨s.sup Int.natAbs + 1, fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hn)⟩
  have h1 : ∑ k ∈ range N, f (k : ℤ) ≤ 1 + 1 / |β| := by
    have h := bessel_unit hU.van hU.mem hβ N
    have e : ∑ k ∈ range N, f (k : ℤ) = ∑ ℓ ∈ range N, ‖∫ w, U w * ep (ℓ * β * w)‖ ^ 2 :=
      sum_congr rfl fun k _ => by rw [← hfe, Int.cast_natCast]
    rw [e]
    exact h.trans hone
  have h2 : ∑ k ∈ range N, f (-(k : ℤ)) ≤ 1 + 1 / |β| := by
    have h := bessel_unit hU.van hU.mem (neg_ne_zero.2 hβ) N
    rw [abs_neg] at h
    have e : ∑ k ∈ range N, f (-(k : ℤ)) = ∑ ℓ ∈ range N, ‖∫ w, U w * ep (ℓ * -β * w)‖ ^ 2 := by
      refine sum_congr rfl fun k _ => ?_
      have e1 : ∀ w : ℝ, U w * ep (((-(k : ℤ) : ℤ) : ℝ) * β * w) = U w * ep (k * -β * w) := fun w => by
        have e2 : ((-(k : ℤ) : ℤ) : ℝ) * β * w = k * -β * w := by
          rw [Int.cast_neg, Int.cast_natCast]
          ring
        rw [e2]
      rw [← hfe, integral_congr_ae (ae_of_all _ e1)]
    rw [e]
    exact h.trans hone
  have h3 : s ⊆ (range N).image (fun k : ℕ => (k : ℤ)) ∪ (range N).image (fun k : ℕ => -(k : ℤ)) := by
    intro n hn
    have hlt := hN n hn
    rcases Int.natAbs_eq n with h | h
    · exact mem_union_left _ (mem_image.2 ⟨n.natAbs, mem_range.2 hlt, h.symm⟩)
    · exact mem_union_right _ (mem_image.2 ⟨n.natAbs, mem_range.2 hlt, h.symm⟩)
  have i1 : ∑ n ∈ (range N).image (fun k : ℕ => (k : ℤ)), f n = ∑ k ∈ range N, f (k : ℤ) :=
    sum_image fun x _ y _ h => Int.ofNat_inj.1 h
  have i2 : ∑ n ∈ (range N).image (fun k : ℕ => -(k : ℤ)), f n = ∑ k ∈ range N, f (-(k : ℤ)) :=
    sum_image fun x _ y _ h => Int.ofNat_inj.1 (neg_injective h)
  have h4 := sum_union_inter (s₁ := (range N).image (fun k : ℕ => (k : ℤ)))
    (s₂ := (range N).image (fun k : ℕ => -(k : ℤ))) (f := f)
  have h5 : 0 ≤ ∑ n ∈ (range N).image (fun k : ℕ => (k : ℤ)) ∩ (range N).image (fun k : ℕ => -(k : ℤ)), f n :=
    sum_nonneg fun n _ => f0 n
  have h6 := sum_le_sum_of_subset_of_nonneg h3 fun n _ _ => f0 n
  have h7 : ∑ n ∈ s, ‖∫ z, U z * ep ((n : ℝ) * β * z)‖ ^ 2 = ∑ n ∈ s, f n := sum_congr rfl fun n _ => hfe n
  rw [h7]
  rw [i1, i2] at h4
  linarith

/-! ### The trivial bilinear bound -/

/-- Cauchy–Schwarz with absolute values inside. -/
theorem cs_abs {f g : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ)) :
    ∫ x, ‖f x * g x‖ ≤ √(∫ x, ‖f x‖ ^ 2) * √(∫ x, ‖g x‖ ^ 2) := by
  have e2 : ENNReal.ofReal (2 : ℝ) = 2 := by
    rw [ENNReal.ofReal_ofNat]
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := integral_mul_norm_le_Lp_mul_Lq hpq (f := f) (g := g) (μ := (volume : Measure ℝ))
    (by rw [e2]; exact hf) (by rw [e2]; exact hg)
  have hs : ∀ F : ℝ → ℂ, (∫ x, ‖F x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(∫ x, ‖F x‖ ^ 2) := by
    intro F
    rw [Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => Real.rpow_two _)
  rw [hs, hs] at h
  refine le_trans (le_of_eq ?_) h
  exact integral_congr_ae (ae_of_all _ fun x => norm_mul _ _)

/-- The `L¹` norm of an integrable function times a bounded one. -/
theorem bd_l1 {f k : ℝ → ℂ} (hf : Integrable f) (h1 : ∫ w, ‖f w‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hk : ∀ w, ‖k w‖ ≤ B) : ∫ w, ‖f w * k w‖ ≤ B := by
  calc ∫ w, ‖f w * k w‖ ≤ ∫ w, ‖f w‖ * B :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hf.norm.mul_const B)
          (ae_of_all _ fun w => by
            show ‖f w * k w‖ ≤ ‖f w‖ * B
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hk w) (norm_nonneg _))
    _ = (∫ w, ‖f w‖) * B := integral_mul_const _ _
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right h1 hB
    _ = B := one_mul B

/-- An affine substitution in a square-integrable function. -/
theorem lin_two {F : ℝ → ℂ} (mF : Measurable F) (hF : MemLp F 2 (volume : Measure ℝ)) {ζ : ℝ} (hζ : ζ ≠ 0)
    (c : ℝ) : MemLp (fun w => F (c + ζ * w)) 2 (volume : Measure ℝ) ∧
      ∫ w, ‖F (c + ζ * w)‖ ^ 2 = |ζ⁻¹| * ∫ y, ‖F y‖ ^ 2 := by
  have h1 : Integrable fun y => ‖F y‖ ^ 2 := (memLp_two_iff_integrable_sq_norm mF.aestronglyMeasurable).1 hF
  have m1 : Measurable fun w => F (c + ζ * w) :=
    mF.comp (measurable_const.add (measurable_const.mul measurable_id))
  constructor
  · refine (memLp_two_iff_integrable_sq_norm m1.aestronglyMeasurable).2 ?_
    have h2 : Integrable fun y => ‖F (y + c)‖ ^ 2 := h1.comp_add_right c
    have h3 : Integrable fun y => ‖F (c + y)‖ ^ 2 := h2.congr (ae_of_all _ fun y => by
      show ‖F (y + c)‖ ^ 2 = ‖F (c + y)‖ ^ 2
      rw [add_comm])
    exact (integrable_comp_mul_left_iff (fun y => ‖F (c + y)‖ ^ 2) hζ).2 h3
  · have h := MeanZero.int_sub (fun y => ‖F y‖ ^ 2) (s := ζ) c
    rw [smul_eq_mul] at h
    exact h

/-- The inner integral. -/
theorem bil_in {U' F : ℝ → ℂ} (hU' : Unit2 U') (mF : Measurable F) (hF : MemLp F 2 (volume : Measure ℝ))
    {ζ : ℝ} (hζ : 1 / 3 ≤ |ζ|) (c : ℝ) : Integrable (fun w => U' w * F (c + ζ * w)) ∧
      ∫ w, ‖U' w * F (c + ζ * w)‖ ≤ √(3 * ∫ y, ‖F y‖ ^ 2) := by
  have h0 : ζ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hζ
    linarith
  obtain ⟨h1, h2⟩ := lin_two mF hF h0 c
  refine ⟨hU'.mem.integrable_mul h1, ?_⟩
  have h3 := cs_abs hU'.mem h1
  have h4 : 0 ≤ ∫ y, ‖F y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h5 : |ζ⁻¹| ≤ 3 := by
    rw [abs_inv]
    calc |ζ|⁻¹ ≤ (1 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hζ
      _ = 3 := by norm_num
  rw [h2] at h3
  calc ∫ w, ‖U' w * F (c + ζ * w)‖ ≤ √(∫ x, ‖U' x‖ ^ 2) * √(|ζ⁻¹| * ∫ y, ‖F y‖ ^ 2) := h3
    _ ≤ 1 * √(3 * ∫ y, ‖F y‖ ^ 2) :=
        mul_le_mul ((Real.sqrt_le_sqrt hU'.le).trans_eq Real.sqrt_one)
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h5 h4)) (Real.sqrt_nonneg _) zero_le_one
    _ = √(3 * ∫ y, ‖F y‖ ^ 2) := one_mul _

/-- The double integral. -/
theorem bil_out {U U' F : ℝ → ℂ} (hU : Unit2 U) (hU' : Unit2 U') (mF : Measurable F)
    (hF : MemLp F 2 (volume : Measure ℝ)) (ξ : ℝ) {ζ : ℝ} (hζ : 1 / 3 ≤ |ζ|) :
    Integrable (fun z => U z * ∫ w, U' w * F (ξ * z + ζ * w)) ∧
      ‖∫ z, U z * ∫ w, U' w * F (ξ * z + ζ * w)‖ ≤ √(3 * ∫ y, ‖F y‖ ^ 2) ∧
        ∫ z, ‖U z * ∫ w, U' w * F (ξ * z + ζ * w)‖ ≤ √(3 * ∫ y, ‖F y‖ ^ 2) := by
  have hb : ∀ z, ‖∫ w, U' w * F (ξ * z + ζ * w)‖ ≤ √(3 * ∫ y, ‖F y‖ ^ 2) := fun z =>
    (norm_integral_le_integral_norm _).trans (bil_in hU' mF hF hζ (ξ * z)).2
  have hm : StronglyMeasurable fun z => ∫ w, U' w * F (ξ * z + ζ * w) := by
    have h1 : Measurable fun p : ℝ × ℝ => U' p.2 * F (ξ * p.1 + ζ * p.2) :=
      (hU'.meas.comp measurable_snd).mul
        (mF.comp ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
    exact h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  exact ⟨bd_int hU.int hm.aestronglyMeasurable hb, bd_le hU.int hU.l1 (Real.sqrt_nonneg _) hb,
    bd_l1 hU.int hU.l1 (Real.sqrt_nonneg _) hb⟩

/-! ### The moment bound -/

/-- The reciprocal of a frequency spacing. -/
theorem inv_spacing {ξ : ℝ} (h : 1 / 3 ≤ |ξ|) : ξ / 16 ≠ 0 ∧ 2 * (1 + 1 / |ξ / 16|) ≤ 98 := by
  have h0 : 0 < |ξ| := by linarith
  have h1 : |ξ / 16| = |ξ| / 16 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have h2 : (1 : ℝ) / 48 ≤ |ξ / 16| := by
    rw [h1]
    linarith
  refine ⟨div_ne_zero (abs_pos.1 h0) (by norm_num), ?_⟩
  have h3 : 1 / |ξ / 16| ≤ 1 / (1 / 48 : ℝ) := one_div_le_one_div_of_le (by norm_num) h2
  have h4 : (1 : ℝ) / (1 / 48) = 48 := by norm_num
  linarith

/-- **The bilinear form is controlled by the Fourier integrals of the target.** -/
theorem bil {Z U U' : ℝ → ℂ} (mZ : Measurable Z) (h0 : ∀ y, y ∉ Set.Ico (0 : ℝ) 1 → Z y = 0)
    (hZ : MemLp Z 2 (volume : Measure ℝ)) (hU : Unit2 U) (hU' : Unit2 U') {ξ ζ : ℝ} (h1 : 1 / 3 ≤ |ξ|)
    (h2 : 1 / 3 ≤ |ζ|) (h3 : |ξ| ≤ 3) (h4 : |ζ| ≤ 3) {M : ℝ}
    (hM : ∀ β : ℝ, ‖∫ y, Z y * ep (β * y)‖ ≤ M) :
    ‖∫ z, U z * ∫ w, U' w * Z (ξ * z + ζ * w)‖ ≤ 7 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨s, hs⟩ := approx16 h0 hZ (by positivity : 0 < δ ^ 2 / 3)
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = fun (m : ℤ) => ∫ x, Z x * ep (-((m : ℝ) / 16) * x) := ⟨_, rfl⟩
  have hce : ∀ m : ℤ, ∫ x, Z x * ep (-((m : ℝ) / 16) * x) = c m := fun m => by rw [hc]
  have hcM : ∀ m, ‖c m‖ ≤ M := fun m => by
    rw [← hce]
    exact hM _
  simp only [hce] at hs
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℂ, P = fun y => ∑ m ∈ s, 1 / 16 * c m * ep ((m : ℝ) / 16 * y) := ⟨_, rfl⟩
  have hPe : ∀ y, P y = ∑ m ∈ s, 1 / 16 * c m * ep ((m : ℝ) / 16 * y) := fun y => by rw [hP]
  have hs' : ∫ y in Set.Ioc (-8 : ℝ) 8, ‖Z y - P y‖ ^ 2 ≤ δ ^ 2 / 3 := by
    rw [hP]
    exact hs
  have cP : Continuous P := by
    rw [hP]
    exact continuous_finsetSum _ fun m _ => continuous_const.mul (ep_line_cont _)
  have bP : ∀ y, ‖P y‖ ≤ ∑ m ∈ s, ‖1 / 16 * c m‖ := by
    intro y
    rw [hPe]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    rw [norm_mul, ep_norm, mul_one]
  -- the error
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = (Set.Ioc (-8 : ℝ) 8).indicator fun y => Z y - P y := ⟨_, rfl⟩
  have mF : Measurable F := by
    rw [hF]
    exact (mZ.sub cP.measurable).indicator measurableSet_Ioc
  have lF : MemLp F 2 (volume : Measure ℝ) := by
    rw [hF]
    refine (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).2 ?_
    have l1 : MemLp Z 2 ((volume : Measure ℝ).restrict (Set.Ioc (-8) 8)) :=
      hZ.mono_measure Measure.restrict_le_self
    have l2 : MemLp P 2 ((volume : Measure ℝ).restrict (Set.Ioc (-8) 8)) := by
      rw [hP]
      exact trig_two s c
    exact l1.sub l2
  have nF : ∫ y, ‖F y‖ ^ 2 ≤ δ ^ 2 / 3 := by
    have e : ∀ y, ‖F y‖ ^ 2 = (Set.Ioc (-8 : ℝ) 8).indicator (fun y => ‖Z y - P y‖ ^ 2) y := by
      intro y
      rw [hF]
      by_cases hy : y ∈ Set.Ioc (-8 : ℝ) 8
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero, zero_pow two_ne_zero]
    calc ∫ y, ‖F y‖ ^ 2 = ∫ y, (Set.Ioc (-8 : ℝ) 8).indicator (fun y => ‖Z y - P y‖ ^ 2) y :=
          integral_congr_ae (ae_of_all _ e)
      _ = ∫ y in Set.Ioc (-8 : ℝ) 8, ‖Z y - P y‖ ^ 2 := integral_indicator measurableSet_Ioc
      _ ≤ δ ^ 2 / 3 := hs'
  have hrange : ∀ z ∈ Set.Ico (0 : ℝ) 1, ∀ w ∈ Set.Ico (0 : ℝ) 1, ξ * z + ζ * w ∈ Set.Ioc (-8 : ℝ) 8 := by
    have a0 : ∀ {t x : ℝ}, |t| ≤ 3 → x ∈ Set.Ico (0 : ℝ) 1 → |t * x| ≤ 3 := by
      intro t x ht hx
      rw [abs_mul]
      calc |t| * |x| ≤ 3 * 1 := mul_le_mul ht (by rw [abs_of_nonneg hx.1]; exact hx.2.le) (abs_nonneg _)
            (by norm_num)
        _ = 3 := by norm_num
    intro z hz w hw
    have b1 := abs_le.1 (a0 h3 hz)
    have b2 := abs_le.1 (a0 h4 hw)
    exact ⟨by linarith [b1.1, b2.1], by linarith [b1.2, b2.2]⟩
  have iP : ∀ z, Integrable fun w => U' w * P (ξ * z + ζ * w) := fun z =>
    bd_int hU'.int (cP.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
      fun w => bP _
  have hin : ∀ z, U z * ∫ w, U' w * Z (ξ * z + ζ * w) =
      U z * (∫ w, U' w * P (ξ * z + ζ * w)) + U z * ∫ w, U' w * F (ξ * z + ζ * w) := by
    intro z
    by_cases hz : z ∈ Set.Ico (0 : ℝ) 1
    · rw [← mul_add, ← integral_add (iP z) (bil_in hU' mF lF h2 (ξ * z)).1]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show U' w * Z (ξ * z + ζ * w) = U' w * P (ξ * z + ζ * w) + U' w * F (ξ * z + ζ * w)
      by_cases hw : w ∈ Set.Ico (0 : ℝ) 1
      · have hx : F (ξ * z + ζ * w) = Z (ξ * z + ζ * w) - P (ξ * z + ζ * w) := by
          rw [hF]
          exact Set.indicator_of_mem (hrange z hz w hw) _
        rw [hx]
        ring
      · rw [hU'.van w hw, zero_mul, zero_mul, zero_mul, add_zero]
    · rw [hU.van z hz, zero_mul, zero_mul, zero_mul, add_zero]
  -- the trigonometric part
  obtain ⟨A, hA⟩ : ∃ A : ℤ → ℂ, A = fun (m : ℤ) => ∫ z, U z * ep ((m : ℝ) * (ξ / 16) * z) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ → ℂ, B = fun (m : ℤ) => ∫ w, U' w * ep ((m : ℝ) * (ζ / 16) * w) := ⟨_, rfl⟩
  have hAe : ∀ m : ℤ, ∫ z, U z * ep ((m : ℝ) * (ξ / 16) * z) = A m := fun m => by rw [hA]
  have hBe : ∀ m : ℤ, ∫ w, U' w * ep ((m : ℝ) * (ζ / 16) * w) = B m := fun m => by rw [hB]
  have iA : ∀ m : ℤ, Integrable fun z => U z * ep ((m : ℝ) * (ξ / 16) * z) := fun m =>
    bd_int hU.int (ep_line_cont ((m : ℝ) * (ξ / 16))).aestronglyMeasurable (B := 1) fun w => (ep_norm _).le
  have iB : ∀ m : ℤ, Integrable fun w => U' w * ep ((m : ℝ) * (ζ / 16) * w) := fun m =>
    bd_int hU'.int (ep_line_cont ((m : ℝ) * (ζ / 16))).aestronglyMeasurable (B := 1) fun w => (ep_norm _).le
  have hinP : ∀ z, U z * ∫ w, U' w * P (ξ * z + ζ * w) =
      ∑ m ∈ s, 1 / 16 * c m * B m * (U z * ep ((m : ℝ) * (ξ / 16) * z)) := by
    intro z
    have e1 : ∀ w, U' w * P (ξ * z + ζ * w) = ∑ m ∈ s, 1 / 16 * c m * ep ((m : ℝ) * (ξ / 16) * z) *
        (U' w * ep ((m : ℝ) * (ζ / 16) * w)) := by
      intro w
      rw [hPe, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      have e : (m : ℝ) / 16 * (ξ * z + ζ * w) = (m : ℝ) * (ξ / 16) * z + (m : ℝ) * (ζ / 16) * w := by ring
      rw [e, ep_add]
      ring
    have e2 : ∫ w, U' w * P (ξ * z + ζ * w) =
        ∑ m ∈ s, 1 / 16 * c m * ep ((m : ℝ) * (ξ / 16) * z) * B m := by
      calc ∫ w, U' w * P (ξ * z + ζ * w) = ∫ w, ∑ m ∈ s, 1 / 16 * c m * ep ((m : ℝ) * (ξ / 16) * z) *
            (U' w * ep ((m : ℝ) * (ζ / 16) * w)) := integral_congr_ae (ae_of_all _ e1)
        _ = ∑ m ∈ s, ∫ w, 1 / 16 * c m * ep ((m : ℝ) * (ξ / 16) * z) *
            (U' w * ep ((m : ℝ) * (ζ / 16) * w)) := integral_finsetSum _ fun m _ => (iB m).const_mul _
        _ = ∑ m ∈ s, 1 / 16 * c m * ep ((m : ℝ) * (ξ / 16) * z) * B m :=
            sum_congr rfl fun m _ => by rw [integral_const_mul, hBe]
    rw [e2, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    ring
  have iUP : Integrable fun z => U z * ∫ w, U' w * P (ξ * z + ζ * w) :=
    (integrable_finsetSum s fun m _ => (iA m).const_mul (1 / 16 * c m * B m)).congr
      (ae_of_all _ fun z => (hinP z).symm)
  have eP : ∫ z, U z * ∫ w, U' w * P (ξ * z + ζ * w) = ∑ m ∈ s, 1 / 16 * c m * B m * A m := by
    calc ∫ z, U z * ∫ w, U' w * P (ξ * z + ζ * w)
        = ∫ z, ∑ m ∈ s, 1 / 16 * c m * B m * (U z * ep ((m : ℝ) * (ξ / 16) * z)) :=
          integral_congr_ae (ae_of_all _ hinP)
      _ = ∑ m ∈ s, ∫ z, 1 / 16 * c m * B m * (U z * ep ((m : ℝ) * (ξ / 16) * z)) :=
          integral_finsetSum _ fun m _ => (iA m).const_mul _
      _ = ∑ m ∈ s, 1 / 16 * c m * B m * A m := sum_congr rfl fun m _ => by rw [integral_const_mul, hAe]
  have hP7 : ‖∫ z, U z * ∫ w, U' w * P (ξ * z + ζ * w)‖ ≤ 7 * M := by
    obtain ⟨k1, k2⟩ := inv_spacing h1
    obtain ⟨k3, k4⟩ := inv_spacing h2
    have b1 : ∑ m ∈ s, ‖A m‖ ^ 2 ≤ 98 := by
      have h := (bessel_two hU k1 s).trans k2
      simp only [hAe] at h
      exact h
    have b2 : ∑ m ∈ s, ‖B m‖ ^ 2 ≤ 98 := by
      have h := (bessel_two hU' k3 s).trans k4
      simp only [hBe] at h
      exact h
    have n16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by rw [norm_div, norm_one, Complex.norm_ofNat]
    rw [eP]
    calc ‖∑ m ∈ s, 1 / 16 * c m * B m * A m‖ ≤ ∑ m ∈ s, ‖1 / 16 * c m * B m * A m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ s, (M / 32 * ‖A m‖ ^ 2 + M / 32 * ‖B m‖ ^ 2) := by
          refine sum_le_sum fun m _ => ?_
          rw [norm_mul, norm_mul, norm_mul, n16]
          have a1 : 0 ≤ ‖A m‖ := norm_nonneg _
          have a2 : 0 ≤ ‖B m‖ := norm_nonneg _
          have a3 : 1 / 16 * ‖c m‖ * ‖B m‖ * ‖A m‖ ≤ 1 / 16 * M * ‖B m‖ * ‖A m‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hcM m) (by norm_num)) a2) a1
          have a4 : 0 ≤ M * (‖A m‖ - ‖B m‖) ^ 2 := mul_nonneg hM0 (sq_nonneg _)
          nlinarith
      _ = M / 32 * ∑ m ∈ s, ‖A m‖ ^ 2 + M / 32 * ∑ m ∈ s, ‖B m‖ ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ M / 32 * 98 + M / 32 * 98 := add_le_add (mul_le_mul_of_nonneg_left b1 (by linarith))
          (mul_le_mul_of_nonneg_left b2 (by linarith))
      _ ≤ 7 * M := by linarith
  -- together
  obtain ⟨j1, j2, _⟩ := bil_out hU hU' mF lF ξ h2
  have hF7 : ‖∫ z, U z * ∫ w, U' w * F (ξ * z + ζ * w)‖ ≤ δ := by
    refine j2.trans ?_
    calc √(3 * ∫ y, ‖F y‖ ^ 2) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = δ := Real.sqrt_sq hδ.le
  have e : ∫ z, U z * ∫ w, U' w * Z (ξ * z + ζ * w) =
      (∫ z, U z * ∫ w, U' w * P (ξ * z + ζ * w)) + ∫ z, U z * ∫ w, U' w * F (ξ * z + ζ * w) := by
    rw [← integral_add iUP j1]
    exact integral_congr_ae (ae_of_all _ hin)
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add hP7 hF7)

/-! ### Integrating a series term by term -/

theorem series_int' {J : Type*} [Countable J] {b : J → ℂ} (hb : Summable fun p => ‖b p‖) {ψ : J → ℝ → ℂ}
    (hi : ∀ p, Integrable (ψ p)) {M : ℝ} (hM : ∀ p, ∫ x, ‖ψ p x‖ ≤ M) {K : ℝ → ℂ}
    (hK : ∀ x, HasSum (fun p => b p * ψ p x) (K x)) :
    HasSum (fun p => b p * ∫ x, ψ p x) (∫ x, K x) := by
  have h1 : Summable fun p => ∫ x, ‖b p * ψ p x‖ := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun x => norm_nonneg _) (fun p => ?_)
      (hb.mul_right M)
    have e : ∫ x, ‖b p * ψ p x‖ = ‖b p‖ * ∫ x, ‖ψ p x‖ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => norm_mul _ _)
    rw [e]
    exact mul_le_mul_of_nonneg_left (hM p) (norm_nonneg _)
  have h2 := hasSum_integral_of_summable_integral_norm
    (F := fun (p : J) (x : ℝ) => b p * ψ p x) (fun p => (hi p).const_mul (b p)) h1
  have e1 : (fun p => ∫ x, b p * ψ p x) = fun p => b p * ∫ x, ψ p x :=
    funext fun p => integral_const_mul _ _
  have e2 : ∫ x, (∑' p, b p * ψ p x) = ∫ x, K x :=
    integral_congr_ae (ae_of_all _ fun x => (hK x).tsum_eq)
  rw [e2] at h2
  rw [← e1]
  exact h2

/-! ### With an admissible kernel -/

/-- A normalized spectator times a function of absolute value at most one. -/
theorem Unit2.mul_bdd {F g : ℝ → ℂ} (hF : Unit2 F) (mg : Measurable g) (hg : ∀ y, ‖g y‖ ≤ 1) :
    Unit2 fun z => F z * g z := by
  have hp : ∀ z, ‖F z * g z‖ ^ 2 ≤ ‖F z‖ ^ 2 := fun z =>
    pow_le_pow_left₀ (norm_nonneg _) (by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hg z)) 2
  have hm : Measurable fun z => F z * g z := hF.meas.mul mg
  have hi : Integrable fun z => ‖F z * g z‖ ^ 2 :=
    hF.sq.mono' (hm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hp z)
  exact ⟨hm, fun z hz => by
    show F z * g z = 0
    rw [hF.van z hz, zero_mul], (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hi,
    (integral_mono hi hF.sq hp).trans hF.le⟩

section Kernel

variable {D₀ : ℝ} {W : ℝ → ℝ → ℂ} {a b : Fin 4}

/-- The inner integral with the kernel. -/
theorem bil_in_k (hW : Admissible 0 1 D₀ W) {U' Z : ℝ → ℂ} (hU' : Unit2 U') (mZ : Measurable Z)
    (hZ : MemLp Z 2 (volume : Measure ℝ)) {ζ : ℝ} (hζ : 1 / 3 ≤ |ζ|) (c z : ℝ) :
    Integrable (fun w => U' w * (kc a b W (pt z w) * Z (c + ζ * w))) ∧
      ∫ w, ‖U' w * (kc a b W (pt z w) * Z (c + ζ * w))‖ ≤ D₀ * √(3 * ∫ y, ‖Z y‖ ^ 2) := by
  have hD0 : 0 ≤ D₀ := (norm_nonneg _).trans (hW.b0 0)
  obtain ⟨h1, h2⟩ := bil_in hU' mZ hZ hζ c
  have mp : Measurable fun p : ℝ × ℝ => (pt p.1 p.2 : Sp ℝ) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable
  have mk : Measurable fun w => kc a b W (pt z w) :=
    (kc_cont hW).measurable.comp (mp.comp (measurable_const.prodMk measurable_id))
  have e : ∀ w, U' w * (kc a b W (pt z w) * Z (c + ζ * w)) =
      U' w * Z (c + ζ * w) * kc a b W (pt z w) := fun w => by ring
  constructor
  · exact (bd_int h1 mk.aestronglyMeasurable (B := D₀) fun w => kc_le hW _).congr
      (ae_of_all _ fun w => (e w).symm)
  · calc ∫ w, ‖U' w * (kc a b W (pt z w) * Z (c + ζ * w))‖ ≤ ∫ w, D₀ * ‖U' w * Z (c + ζ * w)‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (h1.norm.const_mul D₀)
            (ae_of_all _ fun w => ?_)
          show ‖U' w * (kc a b W (pt z w) * Z (c + ζ * w))‖ ≤ D₀ * ‖U' w * Z (c + ζ * w)‖
          have h3 : ‖U' w * (kc a b W (pt z w) * Z (c + ζ * w))‖ =
              ‖kc a b W (pt z w)‖ * ‖U' w * Z (c + ζ * w)‖ := by
            rw [norm_mul, norm_mul, norm_mul]
            ring
          rw [h3]
          exact mul_le_mul_of_nonneg_right (kc_le hW _) (norm_nonneg _)
      _ = D₀ * ∫ w, ‖U' w * Z (c + ζ * w)‖ := integral_const_mul _ _
      _ ≤ D₀ * √(3 * ∫ y, ‖Z y‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hD0

/-- The double integral with the kernel. -/
theorem bil_out_k (hW : Admissible 0 1 D₀ W) {U U' Z : ℝ → ℂ} (hU : Unit2 U) (hU' : Unit2 U')
    (mZ : Measurable Z) (hZ : MemLp Z 2 (volume : Measure ℝ)) (ξ : ℝ) {ζ : ℝ} (hζ : 1 / 3 ≤ |ζ|) :
    Integrable (fun z => U z * ∫ w, U' w * (kc a b W (pt z w) * Z (ξ * z + ζ * w))) ∧
      ∫ z, ‖U z * ∫ w, U' w * (kc a b W (pt z w) * Z (ξ * z + ζ * w))‖ ≤
        D₀ * √(3 * ∫ y, ‖Z y‖ ^ 2) := by
  have hD0 : 0 ≤ D₀ := (norm_nonneg _).trans (hW.b0 0)
  have hB : 0 ≤ D₀ * √(3 * ∫ y, ‖Z y‖ ^ 2) := mul_nonneg hD0 (Real.sqrt_nonneg _)
  have hb : ∀ z, ‖∫ w, U' w * (kc a b W (pt z w) * Z (ξ * z + ζ * w))‖ ≤ D₀ * √(3 * ∫ y, ‖Z y‖ ^ 2) :=
    fun z => (norm_integral_le_integral_norm _).trans (bil_in_k hW hU' mZ hZ hζ (ξ * z) z).2
  have mp : Measurable fun p : ℝ × ℝ => (pt p.1 p.2 : Sp ℝ) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable
  have hm : StronglyMeasurable fun z => ∫ w, U' w * (kc a b W (pt z w) * Z (ξ * z + ζ * w)) := by
    have h1 : Measurable fun p : ℝ × ℝ => U' p.2 * (kc a b W (pt p.1 p.2) * Z (ξ * p.1 + ζ * p.2)) :=
      (hU'.meas.comp measurable_snd).mul (((kc_cont hW).measurable.comp mp).mul
        (mZ.comp ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))))
    exact h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  exact ⟨bd_int hU.int hm.aestronglyMeasurable hb, bd_l1 hU.int hU.l1 hB hb⟩

/-- In the unit square the original variables stay in the box. -/
theorem box_zw (hab : a ≠ b) {z w : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) (hw : w ∈ Set.Ico (0 : ℝ) 1) :
    xc a b z w ∈ VonNeumann.box ∧ tc a b z w ∈ VonNeumann.box := by
  haveI : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩
  have h1 : |w - z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2, hw.1, hw.2]
  have ht : |tc a b z w| ≤ 1 := by
    have e : tc a b z w = (w - z) * (sl b - sl a)⁻¹ := div_eq_mul_inv _ _
    rw [e, abs_mul]
    calc |w - z| * |(sl b - sl a)⁻¹| ≤ 1 * 1 := mul_le_mul h1 (sl_inv hab) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨s0, s3⟩ := sl_le a
  have h2 : |sl a * tc a b z w| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg s0]
    calc sl a * |tc a b z w| ≤ 3 * 1 := mul_le_mul s3 ht (abs_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  have b1 := abs_le.1 ht
  have b2 := abs_le.1 h2
  have e : xc a b z w = z - sl a * tc a b z w := rfl
  constructor
  · rw [e]
    exact VonNeumann.mem_box (by linarith [hz.1, b2.2]) (by linarith [hz.2, b2.1])
  · exact VonNeumann.mem_box (by linarith [b1.1]) (by linarith [b1.2])

/-- `|ξ_l| ≥ 1/3` and `|ζ_l| ≥ 1/3` for a third slot, and both are at most three. -/
theorem xi_ze_bd {l : Fin 4} (hab : a ≠ b) (hla : l ≠ a) (hlb : l ≠ b) :
    1 / 3 ≤ |xi a b l| ∧ 1 / 3 ≤ |ze a b l| ∧ |xi a b l| ≤ 3 ∧ |ze a b l| ≤ 3 := by
  have hg := gap_ge hab
  have hg0 : 0 < |sl b - sl a| := by linarith
  have h3 := gap_le a b
  refine ⟨?_, ?_, xi_le hab l, ?_⟩
  · show 1 / 3 ≤ |(sl b - sl l) / (sl b - sl a)|
    rw [abs_div, le_div_iff₀ hg0]
    linarith [gap_ge hlb]
  · show 1 / 3 ≤ |(sl l - sl a) / (sl b - sl a)|
    rw [abs_div, le_div_iff₀ hg0]
    linarith [gap_ge hla.symm]
  · show |(sl l - sl a) / (sl b - sl a)| ≤ 3
    rw [abs_div, div_le_iff₀ hg0]
    linarith [gap_le a l]

/-- **One separated term**, with an admissible kernel. -/
theorem bil_kernel (hW : Admissible 0 1 D₀ W) {l : Fin 4} (hab : a ≠ b) (hla : l ≠ a) (hlb : l ≠ b)
    {Z U U' : ℝ → ℂ} (mZ : Measurable Z) (h0 : ∀ y, y ∉ Set.Ico (0 : ℝ) 1 → Z y = 0)
    (hZ : MemLp Z 2 (volume : Measure ℝ)) (hU : Unit2 U) (hU' : Unit2 U') {M : ℝ}
    (hM : ∀ β : ℝ, ‖∫ y, Z y * ep (β * y)‖ ≤ M) :
    ‖∫ z, U z * ∫ w, U' w * (kc a b W (pt z w) * Z (xi a b l * z + ze a b l * w))‖ ≤
      VonNeumann.Cq ^ 2 * D₀ * (7 * M) := by
  haveI : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hD0 : 0 ≤ D₀ := (norm_nonneg _).trans (hW.b0 0)
  obtain ⟨x1, x2, x3, x4⟩ := xi_ze_bd (l := l) hab hla hlb
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = xi a b l := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ze a b l := ⟨_, rfl⟩
  rw [← hξ] at x1 x3 ⊢
  rw [← hζ] at x2 x4 ⊢
  -- the Fourier series of the kernel
  obtain ⟨n0, n1, n2, n3, n4, _⟩ := hW.normalize one_pos
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℂ, F = fun p : ℝ × ℝ => W (0 + 1 * p.1) (1 * p.2) := ⟨_, rfl⟩
  have hG : VonNeumann.Good 4 F := by
    rw [hF]
    exact n0
  have b0' : ∀ p, ‖F p‖ ≤ D₀ := by
    rw [hF]
    exact n1
  have bx : ∀ p, ‖VonNeumann.Dxx F p‖ ≤ D₀ := by
    rw [hF]
    exact n2
  have bt : ∀ p, ‖VonNeumann.Dtt F p‖ ≤ D₀ := by
    rw [hF]
    exact n3
  have bxt : ∀ p, ‖VonNeumann.Dtt (VonNeumann.Dxx F) p‖ ≤ D₀ := by
    rw [hF]
    exact n4
  have hFe : ∀ x t, F (x, t) = W x t := by
    intro x t
    rw [hF]
    show W (0 + 1 * x) (1 * t) = W x t
    rw [zero_add, one_mul, one_mul]
  have hbd := VonNeumann.A2_bound hG b0' bx bt bxt
  obtain ⟨β, hβ⟩ : ∃ β : ℤ × ℤ → ℂ, β = fun p => VonNeumann.A2 F p.1 p.2 := ⟨_, rfl⟩
  have hβb : ∀ p : ℤ × ℤ, ‖β p‖ ≤ VonNeumann.q p.1 * (VonNeumann.q p.2 * D₀) := fun p => by
    rw [hβ]
    exact hbd p.1 p.2
  have hβs : Summable fun p => ‖β p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hβb (VonNeumann.weight_summable D₀)
  have hser : ∀ x ∈ VonNeumann.box, ∀ t ∈ VonNeumann.box,
      HasSum (fun p : ℤ × ℤ => β p * ep ((p.1 : ℝ) / 16 * x + (p.2 : ℝ) / 16 * t)) (W x t) := by
    intro x hx t ht
    have h1 := VonNeumann.kernel_series hG b0' bx bt bxt hx ht
    have e1 : ∀ p : ℤ × ℤ, VonNeumann.A2 F p.1 p.2 *
        (fourier p.1 (x : AddCircle (16 : ℝ)) * fourier p.2 (t : AddCircle (16 : ℝ))) =
          β p * ep ((p.1 : ℝ) / 16 * x + (p.2 : ℝ) / 16 * t) := fun p => by
      rw [fourier_ep, fourier_ep, ← ep_add, hβ]
      first
        | done
        | rfl
    have hs : Summable fun p : ℤ × ℤ => β p * ep ((p.1 : ℝ) / 16 * x + (p.2 : ℝ) / 16 * t) :=
      Summable.of_norm_bounded hβs fun p => by
        rw [norm_mul, ep_norm, mul_one]
    rw [hFe, tsum_congr e1] at h1
    rw [h1]
    exact hs.hasSum
  -- the modes in the new coordinates
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ × ℤ → ℝ, κ = fun p => ((p.2 : ℝ) - p.1 * sl a) / 16 * (sl b - sl a)⁻¹ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℤ × ℤ → ℝ, η = fun p => (p.1 : ℝ) / 16 - κ p := ⟨_, rfl⟩
  have hmode : ∀ (p : ℤ × ℤ) (z w : ℝ), (p.1 : ℝ) / 16 * xc a b z w + (p.2 : ℝ) / 16 * tc a b z w =
      η p * z + κ p * w := by
    intro p z w
    have e1 : η p = (p.1 : ℝ) / 16 - ((p.2 : ℝ) - p.1 * sl a) / 16 * (sl b - sl a)⁻¹ := by rw [hη, hκ]
    have e2 : κ p = ((p.2 : ℝ) - p.1 * sl a) / 16 * (sl b - sl a)⁻¹ := by rw [hκ]
    have e3 : tc a b z w = (w - z) * (sl b - sl a)⁻¹ := div_eq_mul_inv _ _
    have e4 : xc a b z w = z - sl a * tc a b z w := rfl
    rw [e4, e3, e1, e2]
    ring
  have hker : ∀ z ∈ Set.Ico (0 : ℝ) 1, ∀ w ∈ Set.Ico (0 : ℝ) 1,
      HasSum (fun p : ℤ × ℤ => β p * (ep (η p * z) * ep (κ p * w))) (kc a b W (pt z w)) := by
    intro z hz w hw
    obtain ⟨bx1, bt1⟩ := box_zw hab hz hw
    have h1 : HasSum (fun p : ℤ × ℤ => β p * ep ((p.1 : ℝ) / 16 * xc a b z w + (p.2 : ℝ) / 16 * tc a b z w))
        (kc a b W (pt z w)) := hser _ bx1 _ bt1
    refine h1.congr_fun fun p => ?_
    rw [hmode, ep_add]
  have hUp : ∀ p, Unit2 fun z => U z * ep (η p * z) := fun p =>
    hU.mul_bdd (ep_line_cont _).measurable fun _ => (ep_norm _).le
  have hUp' : ∀ p, Unit2 fun w => U' w * ep (κ p * w) := fun p =>
    hU'.mul_bdd (ep_line_cont _).measurable fun _ => (ep_norm _).le
  -- the inner series
  have inner : ∀ z, HasSum (fun p => β p * (U z * ep (η p * z) *
      ∫ w, U' w * ep (κ p * w) * Z (ξ * z + ζ * w)))
        (U z * ∫ w, U' w * (kc a b W (pt z w) * Z (ξ * z + ζ * w))) := by
    intro z
    by_cases hz : z ∈ Set.Ico (0 : ℝ) 1
    · have hs : Summable fun p => ‖β p * ep (η p * z)‖ := by
        refine hβs.congr fun p => ?_
        rw [norm_mul, ep_norm, mul_one]
      have hK : ∀ w, HasSum (fun p => β p * ep (η p * z) * (U' w * ep (κ p * w) * Z (ξ * z + ζ * w)))
          (U' w * (kc a b W (pt z w) * Z (ξ * z + ζ * w))) := by
        intro w
        by_cases hw : w ∈ Set.Ico (0 : ℝ) 1
        · have h2 := (hker z hz w hw).mul_left (U' w * Z (ξ * z + ζ * w))
          have e2 : U' w * Z (ξ * z + ζ * w) * kc a b W (pt z w) =
              U' w * (kc a b W (pt z w) * Z (ξ * z + ζ * w)) := by ring
          rw [e2] at h2
          refine h2.congr_fun fun p => ?_
          show β p * ep (η p * z) * (U' w * ep (κ p * w) * Z (ξ * z + ζ * w)) =
            U' w * Z (ξ * z + ζ * w) * (β p * (ep (η p * z) * ep (κ p * w)))
          ring
        · have e2 : U' w * (kc a b W (pt z w) * Z (ξ * z + ζ * w)) = 0 := by
            rw [hU'.van w hw, zero_mul]
          rw [e2]
          refine hasSum_zero.congr_fun fun p => ?_
          show β p * ep (η p * z) * (U' w * ep (κ p * w) * Z (ξ * z + ζ * w)) = 0
          rw [hU'.van w hw, zero_mul, zero_mul, mul_zero]
      have h1 : HasSum (fun p => β p * ep (η p * z) * ∫ w, U' w * ep (κ p * w) * Z (ξ * z + ζ * w))
          (∫ w, U' w * (kc a b W (pt z w) * Z (ξ * z + ζ * w))) :=
        series_int' (b := fun p => β p * ep (η p * z)) hs
          (ψ := fun p w => U' w * ep (κ p * w) * Z (ξ * z + ζ * w))
          (fun p => (bil_in (hUp' p) mZ hZ x2 (ξ * z)).1) (fun p => (bil_in (hUp' p) mZ hZ x2 (ξ * z)).2) hK
      refine (h1.mul_left (U z)).congr_fun fun p => ?_
      show β p * (U z * ep (η p * z) * ∫ w, U' w * ep (κ p * w) * Z (ξ * z + ζ * w)) =
        U z * (β p * ep (η p * z) * ∫ w, U' w * ep (κ p * w) * Z (ξ * z + ζ * w))
      ring
    · rw [hU.van z hz, zero_mul]
      refine hasSum_zero.congr_fun fun p => ?_
      show β p * (0 * ep (η p * z) * ∫ w, U' w * ep (κ p * w) * Z (ξ * z + ζ * w)) = 0
      rw [zero_mul, zero_mul, mul_zero]
  -- the outer series
  have outer : HasSum (fun p => β p * ∫ z, U z * ep (η p * z) *
      ∫ w, U' w * ep (κ p * w) * Z (ξ * z + ζ * w))
        (∫ z, U z * ∫ w, U' w * (kc a b W (pt z w) * Z (ξ * z + ζ * w))) :=
    series_int' hβs (ψ := fun p z => U z * ep (η p * z) *
        ∫ w, U' w * ep (κ p * w) * Z (ξ * z + ζ * w))
      (fun p => (bil_out (hUp p) (hUp' p) mZ hZ ξ x2).1)
      (fun p => (bil_out (hUp p) (hUp' p) mZ hZ ξ x2).2.2) inner
  have hqq : HasSum (fun m : ℤ × ℤ => VonNeumann.q m.1 * (VonNeumann.q m.2 * D₀))
      (VonNeumann.Cq * (VonNeumann.Cq * D₀)) := by
    refine HasSum.mul (VonNeumann.q_summable.hasSum) (VonNeumann.q_summable.hasSum.mul_right D₀) ?_
    exact VonNeumann.weight_summable D₀
  have h7 := outer.norm_le_of_bounded (hqq.mul_right (7 * M)) fun p => by
    rw [norm_mul]
    exact mul_le_mul (hβb p) (bil mZ h0 hZ (hUp p) (hUp' p) x1 x2 x3 x4 hM) (norm_nonneg _)
      ((norm_nonneg _).trans (hβb p))
  exact h7.trans (le_of_eq (by ring))

end Kernel

end

end TrilinearHilbert.Manuscript.Separate

/-!
# Lemma 6.6 (A uniform same-tag test), pp. 46–47

"For each original vertex `v` there is a fixed template family in every slot, consisting of bounded pure columns of
normalized tag `v` and unrestricted linear modulations, with the following property.  If a pure source column of tag
`v` in slot `i` has form norm `t₀ > 0` against a physical residual in slot `j` and two normalized `L²(I)` spectators,
then the residual has normalized moment at least `t₀/H₀` against a template column of the same tag in slot `j`.  Here
`H₀ ≤ exp(k^{O(1)})` is independent of all insertion ranks and of the linear modulations.  The source can be either an
original column or any column in these template families."

The template family of the tag `v` in the slot `l` is `tmpl v l β n`, `β ∈ ℝ`, `n` a residue vector modulo eight: the
amplitude is a partition function times the character `e(n·d/8)`, the curvature data are exactly `c_l` times those of
the tag (`tmpl_ofTag`), and the supremum norm is at most one (`tmpl_norm`).

* `form_src` — the form with a bounded source and a square-integrable residual, in the spectator coordinates;
* `mom_bd` — the Fourier integrals of the demodulated residual are moments against templates;
* **`src_bound`** — the form is at most `H₀ M` if all these moments are at most `M`;
* `Src` — the admissible sources: original columns and templates;
* **`lemma_6_6`**.
-/

namespace TrilinearHilbert.Manuscript.Separate

open MeasureTheory Quasi
open Chart (Atom Cx ep ep_norm ep_add ep_neg massC mass_quasi facC facC_quasi)
open TagPath (Tag)
open VonNeumann (nrm)
open Detect (sl sl_ne sl_inv nW nW_adm res01 res01_of slots_ne Fm Fm_congr ker_of)
open LocalFit (FF FF_eq FF_mul_right FF_swap sw Opp L2 nrm_meas)
open Bands (Sp pt)
open Identities (xi ze)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### The form -/

/-- **The four-linear form in the spectator coordinates**: a bounded source `P` in the slot `σ 0`, a square-integrable
function `Q` in the slot `σ 1`, and the spectators in the slots `σ 2, σ 3`. -/
theorem form_src {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ} {u u' : ℝ → ℂ} (hO : Opp a r D₀ W u u') (σ : Equiv.Perm (Fin 4))
    {P Q : ℝ → ℂ} (mP : Measurable P) {B : ℝ} (hP : ∀ y, ‖P y‖ ≤ B) (hQ : L2 a r Q) :
    FF r W σ P Q u u' = ((|(sl (σ 3) - sl (σ 2))⁻¹| : ℝ) : ℂ) *
      ∫ z, res01 (nrm a r u) z * ∫ w, res01 (nrm a r u') w *
        (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
          (nrm a r P (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w) *
            res01 (nrm a r Q) (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w))) := by
  have hab : σ 2 ≠ σ 3 := slots_ne σ (by decide : (2 : Fin 4) ≠ 3)
  have h12 : σ 1 ≠ σ 2 := slots_ne σ (by decide : (1 : Fin 4) ≠ 2)
  have h13 : σ 1 ≠ σ 3 := slots_ne σ (by decide : (1 : Fin 4) ≠ 3)
  have hWn := nW_adm hO.hr hO.hw
  have hB : 0 ≤ B := (norm_nonneg _).trans (hP 0)
  obtain ⟨_, hζ, _, _⟩ := xi_ze_bd (l := σ 1) hab h12 h13
  have hF := unit_of_opp hO.mu hO.nu
  have hG := unit_of_opp hO.mv hO.nv
  obtain ⟨F, hFd⟩ : ∃ F, F = res01 (nrm a r u) := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = res01 (nrm a r u') := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = res01 (nrm a r Q) := ⟨_, rfl⟩
  rw [← hFd] at hF ⊢
  rw [← hGd] at hG ⊢
  rw [← hRd]
  have mR : Measurable R := by
    rw [hRd]
    exact (nrm_meas hQ.1 a r).indicator measurableSet_Ico
  have lR : MemLp R 2 (volume : Measure ℝ) := by
    rw [hRd]
    exact (memLp_indicator_iff_restrict measurableSet_Ico.nullMeasurableSet).2 hQ.2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → ℂ, Φ = fun p => kc (σ 2) (σ 3) (nW a r W) (pt p.1 p.2) *
      (nrm a r P (xi (σ 2) (σ 3) (σ 0) * p.1 + ze (σ 2) (σ 3) (σ 0) * p.2) *
        R (xi (σ 2) (σ 3) (σ 1) * p.1 + ze (σ 2) (σ 3) (σ 1) * p.2)) := ⟨_, rfl⟩
  have mp : Measurable fun p : ℝ × ℝ => (pt p.1 p.2 : Sp ℝ) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable
  have ml : ∀ s s' : ℝ, Measurable fun p : ℝ × ℝ => s * p.1 + s' * p.2 := fun s s' =>
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have mΦ : Measurable Φ := by
    rw [hΦ]
    exact ((kc_cont hWn).measurable.comp mp).mul
      (((nrm_meas mP a r).comp (ml _ _)).mul (mR.comp (ml _ _)))
  -- the integrand in the new coordinates
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℝ → ℂ, Ψ = fun p => F p.1 * (G p.2 * Φ p) := ⟨_, rfl⟩
  have mΨ : Measurable Ψ := by
    rw [hΨ]
    exact (hF.meas.comp measurable_fst).mul ((hG.meas.comp measurable_snd).mul mΦ)
  have hΨe : ∀ z w, Ψ (z, w) = F z * (G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
      R (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)) *
        nrm a r P (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w)) := by
    intro z w
    rw [hΨ, hΦ]
    show F z * (G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
        (nrm a r P (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w) *
          R (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)))) = _
    ring
  have hin := fun z => bil_in_k (a := σ 2) (b := σ 3) hWn hG mR lR hζ (xi (σ 2) (σ 3) (σ 1) * z) z
  have mPz : ∀ z, Measurable fun w => nrm a r P (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w) :=
    fun z => (nrm_meas mP a r).comp (measurable_const.add (measurable_const.mul measurable_id))
  have iΨ : Integrable Ψ ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff mΨ.aestronglyMeasurable).2 ⟨ae_of_all _ fun z => ?_, ?_⟩
    · have h1 := (bd_int (hin z).1 (mPz z).aestronglyMeasurable (B := B) fun w => hP _).const_mul (F z)
      refine h1.congr (ae_of_all _ fun w => ?_)
      exact (hΨe z w).symm
    · refine (hF.int.norm.mul_const (D₀ * √(3 * ∫ y, ‖R y‖ ^ 2) * B)).mono'
        (mΨ.norm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ w, ‖Ψ (z, w)‖ ≤ ∫ w, ‖F z‖ * (‖G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
            R (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w))‖ * B) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (((hin z).1.norm.mul_const B).const_mul _) (ae_of_all _ fun w => ?_)
            show ‖Ψ (z, w)‖ ≤ ‖F z‖ * (‖G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
              R (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w))‖ * B)
            rw [hΨe, norm_mul, norm_mul (G w * _)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP _) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖F z‖ * ((∫ w, ‖G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
            R (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w))‖) * B) := by
            rw [integral_const_mul, integral_mul_const]
        _ ≤ ‖F z‖ * (D₀ * √(3 * ∫ y, ‖R y‖ ^ 2) * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hin z).2 hB) (norm_nonneg _)
  have h1 := pair_change mΨ iΨ (sl_ne hab)
  have h3 : Fm (σ 0) (σ 1) (σ 2) (σ 3) (nW a r W) (nrm a r P) (nrm a r Q) (nrm a r u) (nrm a r u') =
      Fm (σ 0) (σ 1) (σ 2) (σ 3) (nW a r W) (nrm a r P) R F G :=
    Fm_congr (ker_of hWn) (fun _ _ => rfl)
      (fun y hy => by
        rw [hRd]
        exact (res01_of _ hy).symm)
      (fun y hy => by
        rw [hFd]
        exact (res01_of _ hy).symm)
      (fun y hy => by
        rw [hGd]
        exact (res01_of _ hy).symm)
  have h2 : FF r W σ P Q u u' = ∫ p : ℝ × ℝ, Ψ (p.1 + sl (σ 2) * p.2, p.1 + sl (σ 3) * p.2) := by
    rw [FF_eq hO.hr hO.hw σ (l2_of_bdd mP hP) hQ hO.lu hO.lv, h3]
    unfold Fm
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    obtain ⟨x, t⟩ := p
    obtain ⟨c1, c2⟩ := c_inv hab x t
    have s0 := slot_c hab (σ 0) (x + sl (σ 2) * t) (x + sl (σ 3) * t)
    have s1 := slot_c hab (σ 1) (x + sl (σ 2) * t) (x + sl (σ 3) * t)
    rw [c1, c2] at s0 s1
    rw [hΨ, hΦ]
    show nW a r W x t * (nrm a r P (x + sl (σ 0) * t) * R (x + sl (σ 1) * t) *
        F (x + sl (σ 2) * t) * G (x + sl (σ 3) * t)) =
      F (x + sl (σ 2) * t) * (G (x + sl (σ 3) * t) *
        (nW a r W (xc (σ 2) (σ 3) (x + sl (σ 2) * t) (x + sl (σ 3) * t))
            (tc (σ 2) (σ 3) (x + sl (σ 2) * t) (x + sl (σ 3) * t)) *
          (nrm a r P (xi (σ 2) (σ 3) (σ 0) * (x + sl (σ 2) * t) +
              ze (σ 2) (σ 3) (σ 0) * (x + sl (σ 3) * t)) *
            R (xi (σ 2) (σ 3) (σ 1) * (x + sl (σ 2) * t) +
              ze (σ 2) (σ 3) (σ 1) * (x + sl (σ 3) * t)))))
    rw [c1, c2, ← s0, ← s1]
    ring
  rw [h2, h1]
  refine congrArg (fun X : ℂ => ((|(sl (σ 3) - sl (σ 2))⁻¹| : ℝ) : ℂ) * X) ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hΨ2 : ∀ w, Ψ (z, w) = F z * (G w * Φ (z, w)) := fun w => by rw [hΨ]
  refine (integral_congr_ae (ae_of_all _ hΨ2)).trans ?_
  rw [integral_const_mul, hΦ]
  first
    | done
    | rfl

/-! ### The bound by the moments -/

section Bound

variable {ι : Type} [Fintype ι] {v : Tag ι}

theorem res_zero : IsRes (0 : ι → ℤ) := fun j => by
  show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < 8
  exact ⟨le_rfl, by norm_num⟩

/-- **The Fourier integrals of the demodulated residual are moments against templates** with another linear
modulation. -/
theorem mom_bd {a r : ℝ} (hr : 0 < r) {l : Fin 4} {R : ℝ → ℂ} {M : ℝ}
    (hM : ∀ (β : ℝ) (n : ι → ℤ), IsRes n →
      ‖∫ y, res01 (nrm a r R) y * conj ((tmpl v l β n).eval (a + r * y))‖ ≤ M) (β : ℝ) {n : ι → ℤ}
    (hn : IsRes n) (γ : ℝ) :
    ‖∫ y, res01 (nrm a r R) y * conj ((tmpl v l β n).eval (a + r * y)) * ep (γ * y)‖ ≤ M := by
  have h := hM (β + -(γ / r)) n hn
  have e : ∀ y, res01 (nrm a r R) y * conj ((tmpl v l (β + -(γ / r)) n).eval (a + r * y)) =
      ep (γ / r * a) * (res01 (nrm a r R) y * conj ((tmpl v l β n).eval (a + r * y)) * ep (γ * y)) := by
    intro y
    have h1 : γ / r * r = γ := div_mul_cancel₀ _ hr.ne'
    have e1 : -(-(γ / r) * (a + r * y)) = γ / r * a + γ * y := by linear_combination y * h1
    rw [tmpl_mod, map_mul, ep_neg, e1, ep_add]
    ring
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, norm_mul, ep_norm, one_mul] at h
  exact h

/-- **The form of a source column is at most `H₀ M`**, if every normalized moment of the residual against a template
of the same tag in the slot of the residual is at most `M`. -/
theorem src_bound {g H : ℕ} (hg : 5 ≤ g) {A : Atom ι} (hA : Cx g H A) (σ : Equiv.Perm (Fin 4))
    (tA : OfTag (σ 0) v A) {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ} {u u' : ℝ → ℂ} (hO : Opp a r D₀ W u u') {R : ℝ → ℂ}
    (hR : L2 a r R) {M : ℝ} (hM : ∀ (β : ℝ) (n : ι → ℤ), IsRes n →
      ‖∫ y, res01 (nrm a r R) y * conj ((tmpl v (σ 1) β n).eval (a + r * y))‖ ≤ M) :
    ‖FF r W σ A.eval R u u'‖ ≤
      2 * massC g 1 (Fintype.card ι) (4 * H) * (VonNeumann.Cq ^ 2 * D₀ * (7 * M)) := by
  obtain ⟨J, hJ, b, n, β, S, hn, hb, hS, hser⟩ := lift_expansion hg hA tA
  haveI := hJ
  have hr := hO.hr
  have hab : σ 2 ≠ σ 3 := slots_ne σ (by decide : (2 : Fin 4) ≠ 3)
  have h12 : σ 1 ≠ σ 2 := slots_ne σ (by decide : (1 : Fin 4) ≠ 2)
  have h13 : σ 1 ≠ σ 3 := slots_ne σ (by decide : (1 : Fin 4) ≠ 3)
  have h10 : σ 1 ≠ σ 0 := slots_ne σ (by decide : (1 : Fin 4) ≠ 0)
  have h20 : σ 2 ≠ σ 0 := slots_ne σ (by decide : (2 : Fin 4) ≠ 0)
  have h30 : σ 3 ≠ σ 0 := slots_ne σ (by decide : (3 : Fin 4) ≠ 0)
  have hWn := nW_adm hO.hr hO.hw
  have hD0 : 0 ≤ D₀ := (norm_nonneg _).trans (hWn.b0 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0 res_zero)
  have hCq : 0 ≤ VonNeumann.Cq ^ 2 * D₀ * (7 * M) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hD0) (by linarith)
  obtain ⟨_, hζ, _, _⟩ := xi_ze_bd (l := σ 1) hab h12 h13
  -- the templates
  obtain ⟨T, hT⟩ : ∃ T : J → Fin 4 → ℝ → ℂ, T = fun j l y => conj ((tmpl v l (β j l) (n j l)).eval y) := ⟨_, rfl⟩
  have hTe : ∀ j l y, conj ((tmpl v l (β j l) (n j l)).eval y) = T j l y := fun j l y => by rw [hT]
  have T1 : ∀ j l y, ‖T j l y‖ ≤ 1 := fun j l y => by
    rw [← hTe, RCLike.norm_conj]
    exact tmpl_norm _ _ _ _ _
  have Tc : ∀ j l, Continuous (T j l) := fun j l => by
    rw [hT]
    exact Complex.continuous_conj.comp (tmpl_cont v l (β j l) (n j l))
  simp only [hTe] at hser
  have hprod : ∀ f : Fin 4 → ℂ, ∏ l, (if l = σ 0 then 1 else f l) = f (σ 1) * f (σ 2) * f (σ 3) := by
    intro f
    rw [← Equiv.prod_comp σ, Fin.prod_univ_four, if_pos rfl, if_neg h10, if_neg h20, if_neg h30, one_mul]
  -- the source is bounded and measurable
  have hAb : ∀ y, ‖A.eval y‖ ≤ S := by
    intro y
    have h := hser y 0
    rw [mul_zero, add_zero] at h
    refine h.norm_le_of_bounded hb fun j => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [hprod, norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (T1 _ _ _) (norm_nonneg _) (T1 _ _ _)) (norm_nonneg _) (T1 _ _ _)
  have mA : Measurable A.eval := (Weyl.eval_continuous A (hA.gev.1 0).continuous hA.supp).measurable
  -- the expansion in the spectator coordinates
  have hpt : ∀ z w : ℝ, HasSum (fun j => b j *
      (T j (σ 1) (a + r * (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)) *
        T j (σ 2) (a + r * z) * T j (σ 3) (a + r * w)))
      (nrm a r A.eval (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w)) := by
    intro z w
    have h := hser (a + r * xc (σ 2) (σ 3) z w) (r * tc (σ 2) (σ 3) z w)
    have hl : ∀ l, a + r * xc (σ 2) (σ 3) z w + sl l * (r * tc (σ 2) (σ 3) z w) =
        a + r * (xi (σ 2) (σ 3) l * z + ze (σ 2) (σ 3) l * w) := by
      intro l
      rw [← slot_c hab l z w]
      ring
    have h2 : xi (σ 2) (σ 3) (σ 2) * z + ze (σ 2) (σ 3) (σ 2) * w = z := by
      rw [← slot_c hab (σ 2) z w]
      exact slot_a (σ 2) (σ 3) z w
    have h3 : xi (σ 2) (σ 3) (σ 3) * z + ze (σ 2) (σ 3) (σ 3) * w = w := by
      rw [← slot_c hab (σ 3) z w]
      exact slot_b hab z w
    rw [hl] at h
    refine h.congr_fun fun j => ?_
    rw [hprod, hl, hl, hl, h2, h3]
  -- the pieces
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = res01 (nrm a r R) := ⟨_, rfl⟩
  have mQ : Measurable Q := by
    rw [hQd]
    exact (nrm_meas hR.1 a r).indicator measurableSet_Ico
  have lQ : MemLp Q 2 (volume : Measure ℝ) := by
    rw [hQd]
    exact (memLp_indicator_iff_restrict measurableSet_Ico.nullMeasurableSet).2 hR.2
  have vQ : ∀ y, y ∉ Set.Ico (0 : ℝ) 1 → Q y = 0 := fun y hy => by
    rw [hQd]
    exact Set.indicator_of_notMem hy _
  have mT : ∀ j l, Measurable fun y => T j l (a + r * y) := fun j l =>
    (Tc j l).measurable.comp (measurable_const.add (measurable_const.mul measurable_id))
  obtain ⟨Z, hZd⟩ : ∃ Z : J → ℝ → ℂ, Z = fun j y => Q y * T j (σ 1) (a + r * y) := ⟨_, rfl⟩
  have hZe : ∀ j y, Z j y = Q y * T j (σ 1) (a + r * y) := fun j y => by rw [hZd]
  have mZ : ∀ j, Measurable (Z j) := fun j => by
    rw [hZd]
    exact mQ.mul (mT j (σ 1))
  have vZ : ∀ j y, y ∉ Set.Ico (0 : ℝ) 1 → Z j y = 0 := fun j y hy => by rw [hZe, vQ y hy, zero_mul]
  have nZ : ∀ j y, ‖Z j y‖ ^ 2 ≤ ‖Q y‖ ^ 2 := fun j y => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hZe, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (T1 _ _ _)
  have sQ : Integrable fun y => ‖Q y‖ ^ 2 := (memLp_two_iff_integrable_sq_norm mQ.aestronglyMeasurable).1 lQ
  have sZ : ∀ j, Integrable fun y => ‖Z j y‖ ^ 2 := fun j =>
    sQ.mono' ((mZ j).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact nZ j y)
  have lZ : ∀ j, MemLp (Z j) 2 (volume : Measure ℝ) := fun j =>
    (memLp_two_iff_integrable_sq_norm (mZ j).aestronglyMeasurable).2 (sZ j)
  have eZ : ∀ j, D₀ * √(3 * ∫ y, ‖Z j y‖ ^ 2) ≤ D₀ * √(3 * ∫ y, ‖Q y‖ ^ 2) := fun j =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (integral_mono (sZ j) sQ (nZ j)) (by norm_num))) hD0
  have hF := unit_of_opp hO.mu hO.nu
  have hG := unit_of_opp hO.mv hO.nv
  rw [form_src hO σ mA hAb hR, ← hQd]
  obtain ⟨F, hFd⟩ : ∃ F, F = res01 (nrm a r u) := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = res01 (nrm a r u') := ⟨_, rfl⟩
  rw [← hFd] at hF ⊢
  rw [← hGd] at hG ⊢
  have hU : ∀ j, Unit2 fun z => F z * T j (σ 2) (a + r * z) := fun j =>
    hF.mul_bdd (mT j (σ 2)) fun y => T1 _ _ _
  have hV : ∀ j, Unit2 fun w => G w * T j (σ 3) (a + r * w) := fun j =>
    hG.mul_bdd (mT j (σ 3)) fun y => T1 _ _ _
  have hMZ : ∀ j (γ : ℝ), ‖∫ y, Z j y * ep (γ * y)‖ ≤ M := by
    intro j γ
    have h := mom_bd hr hM (β j (σ 1)) (hn j (σ 1)) γ
    rw [hZd, hT, hQd]
    exact h
  -- the inner series
  have inner : ∀ z, HasSum (fun j => b j * (F z * T j (σ 2) (a + r * z) *
      ∫ w, G w * T j (σ 3) (a + r * w) * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
        Z j (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w))))
      (F z * ∫ w, G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
        (nrm a r A.eval (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w) *
          Q (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)))) := by
    intro z
    have hs : Summable fun j => ‖b j * T j (σ 2) (a + r * z)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hb.summable
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (T1 _ _ _)
    have hK : ∀ w, HasSum (fun j => b j * T j (σ 2) (a + r * z) * (G w * T j (σ 3) (a + r * w) *
        (kc (σ 2) (σ 3) (nW a r W) (pt z w) * Z j (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w))))
        (G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
          (nrm a r A.eval (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w) *
            Q (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)))) := by
      intro w
      have h2 := (hpt z w).mul_left (G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
        Q (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)))
      have e2 : G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
          Q (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)) *
            nrm a r A.eval (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w) =
          G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
            (nrm a r A.eval (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w) *
              Q (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w))) := by ring
      rw [e2] at h2
      refine h2.congr_fun fun j => ?_
      rw [hZe]
      ring
    have h1 : HasSum (fun j => b j * T j (σ 2) (a + r * z) * ∫ w, G w * T j (σ 3) (a + r * w) *
        (kc (σ 2) (σ 3) (nW a r W) (pt z w) * Z j (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)))
        (∫ w, G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
          (nrm a r A.eval (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w) *
            Q (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)))) :=
      series_int' (b := fun j => b j * T j (σ 2) (a + r * z)) hs
        (ψ := fun j w => G w * T j (σ 3) (a + r * w) * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
          Z j (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)))
        (fun j => (bil_in_k (a := σ 2) (b := σ 3) hWn (hV j) (mZ j) (lZ j) hζ (xi (σ 2) (σ 3) (σ 1) * z) z).1)
        (M := D₀ * √(3 * ∫ y, ‖Q y‖ ^ 2))
        (fun j => (bil_in_k (a := σ 2) (b := σ 3) hWn (hV j) (mZ j) (lZ j) hζ (xi (σ 2) (σ 3) (σ 1) * z) z).2.trans (eZ j)) hK
    refine (h1.mul_left (F z)).congr_fun fun j => ?_
    ring
  -- the outer series
  have outer : HasSum (fun j => b j * ∫ z, F z * T j (σ 2) (a + r * z) *
      ∫ w, G w * T j (σ 3) (a + r * w) * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
        Z j (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)))
      (∫ z, F z * ∫ w, G w * (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
        (nrm a r A.eval (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w) *
          Q (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)))) :=
    series_int' hb.summable
      (ψ := fun j z => F z * T j (σ 2) (a + r * z) * ∫ w, G w * T j (σ 3) (a + r * w) *
        (kc (σ 2) (σ 3) (nW a r W) (pt z w) * Z j (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w)))
      (fun j => (bil_out_k (a := σ 2) (b := σ 3) hWn (hU j) (hV j) (mZ j) (lZ j) (xi (σ 2) (σ 3) (σ 1)) hζ).1)
      (M := D₀ * √(3 * ∫ y, ‖Q y‖ ^ 2))
      (fun j => (bil_out_k (a := σ 2) (b := σ 3) hWn (hU j) (hV j) (mZ j) (lZ j) (xi (σ 2) (σ 3) (σ 1)) hζ).2.trans (eZ j)) inner
  have h7 := outer.norm_le_of_bounded (hb.mul_right (VonNeumann.Cq ^ 2 * D₀ * (7 * M))) fun j => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (bil_kernel hWn hab h12 h13 (mZ j) (vZ j) (lZ j) (hU j) (hV j) (hMZ j)) (norm_nonneg _)
  have hJ1 : ‖((|(sl (σ 3) - sl (σ 2))⁻¹| : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
    exact sl_inv hab
  rw [norm_mul]
  calc _ ≤ 1 * (S * (VonNeumann.Cq ^ 2 * D₀ * (7 * M))) := mul_le_mul hJ1 h7 (norm_nonneg _) zero_le_one
    _ = S * (VonNeumann.Cq ^ 2 * D₀ * (7 * M)) := one_mul _
    _ ≤ 2 * massC g 1 (Fintype.card ι) (4 * H) * (VonNeumann.Cq ^ 2 * D₀ * (7 * M)) :=
        mul_le_mul_of_nonneg_right hS hCq

/-! ### The statement -/

/-- **The admissible sources** of tag `v` in slot `l`: an original pure column of complexity at most `H`, or a column
of the template family. -/
def Src (g H : ℕ) (v : Tag ι) (l : Fin 4) (P : ℝ → ℂ) : Prop :=
  (∃ A : Atom ι, Cx g H A ∧ OfTag l v A ∧ P = A.eval) ∨
    ∃ (β : ℝ) (n : ι → ℤ), IsRes n ∧ P = (tmpl v l β n).eval

/-- The bound for both kinds of sources, with one constant. -/
theorem src_bound' {g H : ℕ} (hg : 5 ≤ g) (hv : Btag H v) (σ : Equiv.Perm (Fin 4)) {P : ℝ → ℂ}
    (hP : Src g H v (σ 0) P) {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ} {u u' : ℝ → ℂ} (hO : Opp a r D₀ W u u') {R : ℝ → ℂ}
    (hR : L2 a r R) {M : ℝ} (hM : ∀ (β : ℝ) (n : ι → ℤ), IsRes n →
      ‖∫ y, res01 (nrm a r R) y * conj ((tmpl v (σ 1) β n).eval (a + r * y))‖ ≤ M) :
    ‖FF r W σ P R u u'‖ ≤ 2 * massC g 1 (Fintype.card ι) (4 * facC (Fintype.card ι) H 2) *
      (VonNeumann.Cq ^ 2 * D₀ * (7 * M)) := by
  rcases hP with ⟨A, hA, tA, rfl⟩ | ⟨β, n, hn, rfl⟩
  · have h9 : 9 * H ≤ facC (Fintype.card ι) H 2 := Nat.le_add_right _ _
    exact src_bound hg (hA.mono (by omega : H ≤ facC (Fintype.card ι) H 2)) σ tA hO hR hM
  · have h1 := src_bound hg (tmp1_cx hg hv (σ 0) β hn) σ (tmp1_ofTag v (σ 0) β n) hO hR hM
    have h50 : (0 : ℝ) < 5 ^ Fintype.card ι := by positivity
    have e1 : (tmpl v (σ 0) β n).eval = fun y =>
        ((((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * (tmp1 v (σ 0) β n).eval y :=
      funext fun y => tmpl_eval v (σ 0) β n y
    have e2 : FF r W σ (tmpl v (σ 0) β n).eval R u u' =
        ((((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * FF r W σ (tmp1 v (σ 0) β n).eval R u u' := by
      rw [e1, FF_swap, FF_mul_right, ← FF_swap]
    have h2 : ‖((((5 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h50).le]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    rw [e2, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans h1

/-- The normalized moment as an integral over the interval. -/
theorem mom_int {a r : ℝ} (hr : 0 < r) (R T : ℝ → ℂ) : ∫ y in Set.Ico a (a + r), R y * conj (T y) =
    (r : ℂ) * ∫ y, res01 (nrm a r R) y * conj (T (a + r * y)) := by
  rw [int_unit hr]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show (Set.Ico (0 : ℝ) 1).indicator (fun u => R (a + r * u) * conj (T (a + r * u))) y =
    (Set.Ico (0 : ℝ) 1).indicator (nrm a r R) y * conj (T (a + r * y))
  by_cases hy : y ∈ Set.Ico (0 : ℝ) 1
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    rfl
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

end Bound

/-- **Lemma 6.6 (A uniform same-tag test).**  There is `H₀`, quasi-polynomial in `H`, such that for every tag `v` of
height at most `H`, every source column of tag `v` in the slot `σ 0` (an original column of complexity at most `H` or a
template), every square-integrable `R` in the slot `σ 1` and every pair of normalized spectators: if the form is at
least `t₀ > 0`, then the normalized moment of `R` on the interval against some template of the same tag in the slot
`σ 1` is at least `t₀ / H₀`.  The constant depends neither on the linear modulations nor on the interval. -/
theorem lemma_6_6 {g : ℕ} (hg : 5 ≤ g) (D₀ : ℝ) : ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {H : ℕ} {v : Tag ι},
    Btag H v → ∀ (σ : Equiv.Perm (Fin 4)) {P R : ℝ → ℂ}, Src g H v (σ 0) P →
      ∀ {a r : ℝ} {W : ℝ → ℝ → ℂ} {u u' : ℝ → ℂ}, Opp a r D₀ W u u' → L2 a r R → ∀ {t₀ : ℝ}, 0 < t₀ →
        t₀ ≤ ‖FF r W σ P R u u'‖ → ∃ (β : ℝ) (n : ι → ℤ), IsRes n ∧
          t₀ / qp K (Real.log H) * r ≤
            ‖∫ y in Set.Ico a (a + r), R y * conj ((tmpl v (σ 1) β n).eval y)‖ := by
  obtain ⟨K₁, hK₁⟩ := mass_quasi g 1
  obtain ⟨K₂, hK₂⟩ := facC_quasi
  obtain ⟨N, hN⟩ := exists_nat_ge (14 * (VonNeumann.Cq ^ 2 * |D₀|))
  obtain ⟨K₃, hK₃⟩ : ∃ K₃ : ℕ, K₃ = K₁ * (16 + K₂ + 1 + 1) ^ K₁ + (16 + K₂ + 1) * K₁ := ⟨_, rfl⟩
  refine ⟨2 + (N + K₃) + 1, ?_⟩
  intro ι _ H v hv σ P R hP a r W u u' hO hR t₀ ht₀ hform
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log H := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = facC (Fintype.card ι) H 2 := ⟨_, rfl⟩
  have hr := hO.hr
  have hb := hv.base
  have hD0 : 0 ≤ D₀ := (norm_nonneg _).trans (hO.hw.b0 0)
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact Real.log_natCast_nonneg H
  have hHE : H ≤ E := by
    have h9 : 9 * H ≤ facC (Fintype.card ι) H 2 := Nat.le_add_right _ _
    rw [hE]
    omega
  -- the constant
  have hE1 : ((4 * E : ℕ) : ℝ) ≤ qp (16 + K₂) x := by
    have h1 := hK₂ hv.base hv.dim 2
    rw [← hE, ← hx] at h1
    have h16 : ((16 : ℕ) : ℝ) ≤ qp 16 x := nat_le_qp 16 hx0
    have h2 := mul_le_qp hx0 h16 (qp_pos K₂ x).le le_rfl
    refine le_trans ?_ h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith
  have hmass : massC g 1 (Fintype.card ι) (4 * E) ≤ qp K₃ x := by
    have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    have h1 : (Fintype.card ι : ℝ) ≤ Real.log ((4 * E : ℕ) : ℝ) :=
      hv.dim.trans (Real.log_le_log hH0 (by exact_mod_cast (by omega : H ≤ 4 * E)))
    have h2 := hK₁ (by omega : 2 ≤ 4 * E) h1
    have h3 := qp_log (16 + K₂) K₁ hx0 le_rfl hx0 (by exact_mod_cast (by omega : 1 ≤ 4 * E)) hE1
    rw [add_zero] at h3
    rw [hK₃]
    exact h2.trans h3
  have hmass0 : 0 ≤ massC g 1 (Fintype.card ι) (4 * E) := Chart.massC_nonneg g 1 _ (by omega)
  have hq : 14 * (VonNeumann.Cq ^ 2 * D₀) * massC g 1 (Fintype.card ι) (4 * E) + 1 ≤
      qp (2 + (N + K₃) + 1) x := by
    rw [abs_of_nonneg hD0] at hN
    have h1 : 14 * (VonNeumann.Cq ^ 2 * D₀) ≤ qp N x := hN.trans (nat_le_qp N hx0)
    exact add_le_qp hx0 (mul_le_qp hx0 h1 hmass0 hmass) (one_le_qp 1 hx0)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = qp (2 + (N + K₃) + 1) x := ⟨_, rfl⟩
  rw [← hx, ← hY]
  rw [← hY] at hq
  have hY0 : 0 < Y := by
    rw [hY]
    exact qp_pos _ _
  -- contradiction
  by_contra hcon
  have hall : ∀ (β : ℝ) (n : ι → ℤ), IsRes n →
      ‖∫ y, res01 (nrm a r R) y * conj ((tmpl v (σ 1) β n).eval (a + r * y))‖ ≤ t₀ / Y := by
    intro β n hn
    by_contra h
    apply hcon
    refine ⟨β, n, hn, ?_⟩
    rw [mom_int hr R (tmpl v (σ 1) β n).eval, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_comm (t₀ / Y) r]
    exact mul_le_mul_of_nonneg_left (not_le.1 h).le hr.le
  have h1 := src_bound' hg hv σ hP hO hR hall
  rw [← hE] at h1
  have h2 : 2 * massC g 1 (Fintype.card ι) (4 * E) * (VonNeumann.Cq ^ 2 * D₀ * (7 * (t₀ / Y))) =
      14 * (VonNeumann.Cq ^ 2 * D₀) * massC g 1 (Fintype.card ι) (4 * E) * (t₀ / Y) := by ring
  have h3 : 0 < t₀ / Y := div_pos ht₀ hY0
  have h4 : (14 * (VonNeumann.Cq ^ 2 * D₀) * massC g 1 (Fintype.card ι) (4 * E) + 1) * (t₀ / Y) ≤
      Y * (t₀ / Y) := mul_le_mul_of_nonneg_right hq h3.le
  have h5 : Y * (t₀ / Y) = t₀ := mul_div_cancel₀ _ hY0.ne'
  rw [h2] at h1
  rw [h5, add_mul, one_mul] at h4
  linarith

end

end TrilinearHilbert.Manuscript.Separate
