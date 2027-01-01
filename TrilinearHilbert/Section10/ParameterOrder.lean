/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section03.Lemma3_1_and_3_3

/-!
# Section 10: the order of the parameters and the final absorption

## Contents

1. Uniform abstract absorption (Section 2)
2. §2: four-family stopping loss and abstract absorption
3. Final absorption
4. Restart cutoff
5. Parameter order
6. Parameter completion
-/

/-!
# Uniform abstract absorption (Section 2)

This is the precise SCALAR inference from a family of estimates
`C_N ≤ A + θ*C_N` to a bound independent of `N`.

## Main declarations

* Results: `uniform_absorption`, `uniform_packing_control`.
-/

namespace TrilinearHilbert

/-- A uniform-in-N absorption principle. -/
theorem uniform_absorption (C : ℕ → ℝ) (A θ : ℝ)
    (hθ : θ < 1) (h : ∀ N, C N ≤ A + θ * C N) :
    ∀ N, C N ≤ A / (1 - θ) := by
  intro N
  exact absorb_estimate A (C N) θ hθ (h N)

theorem uniform_packing_control (mass : ℕ → ℝ) (A ρ : ℝ)
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hroot : 0 ≤ mass 0)
    (hstep : ∀ n, mass (n+1) ≤ ρ * mass n) (N : ℕ) :
    (∑ n ∈ Finset.range N, A * mass n) ≤ A * mass 0 / (1 - ρ) := by
  calc
    (∑ n ∈ Finset.range N, A * mass n)
        = A * (∑ n ∈ Finset.range N, mass n) := by
            rw [Finset.mul_sum]
    _ ≤ A * (mass 0 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left
            (packing_of_contracted_generations mass ρ hρ0 hρ1 hroot hstep N) hA
    _ = A * mass 0 / (1 - ρ) := by ring

end TrilinearHilbert

/-!
# §2: four-family stopping loss and abstract absorption

These statements formalize the numerical packing constants in the proof of
Lemma 2.4 (paper pp. 4–5).

## Main declarations

* Results: `four_stopping_families_bound`, `good_root_retains_three_quarters`, `normalized_absorption_all_depths`, `half_absorption_bound`.
-/

namespace TrilinearHilbert

/-- If each of four disjoint-or-overlapping exceptional families costs at
most one sixteenth of the parent, their *union* costs at most one quarter. The hypothesis uses an upper bound
for the mass of each family, so this
also applies without disjointness by subadditivity. -/
theorem four_stopping_families_bound
    (root s₀ s₁ s₂ s₃ : ℝ)
    (h₀ : s₀ ≤ root / 16)
    (h₁ : s₁ ≤ root / 16)
    (h₂ : s₂ ≤ root / 16)
    (h₃ : s₃ ≤ root / 16) :
    s₀ + s₁ + s₂ + s₃ ≤ root / 4 := by
  linarith

/-- Quantitative good-set lower bound `|E_J| ≥ 3|J|/4` in Lemma 2.4. -/
theorem good_root_retains_three_quarters
    (root s₀ s₁ s₂ s₃ : ℝ)
    (h₀ : s₀ ≤ root / 16)
    (h₁ : s₁ ≤ root / 16)
    (h₂ : s₂ ≤ root / 16)
    (h₃ : s₃ ≤ root / 16) :
    3 * root / 4 ≤ root - (s₀ + s₁ + s₂ + s₃) := by
  have h := four_stopping_families_bound root s₀ s₁ s₂ s₃ h₀ h₁ h₂ h₃
  linarith

/-- The normalized inequality `C_N ≤ A + c C_N` implies a uniform bound,
provided the analytic estimate has already been obtained. -/
theorem normalized_absorption_all_depths
    (C : ℕ → ℝ) (A c : ℝ)
    (hc : c < 1)
    (hestimate : ∀ N, C N ≤ A + c * C N) :
    ∀ N, C N ≤ A / (1 - c) := by
  exact uniform_absorption C A c hc hestimate

/-- Useful concrete parameter choice: `c ≤ 1/2` gives `C_N ≤ 2A`
when `A ≥ 0` and the one-depth estimate is available. -/
theorem half_absorption_bound
    (A C c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : C ≤ A + c * C) :
    C ≤ 2 * A := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hC]

end TrilinearHilbert

/-!
# Final absorption

Section 10: finite-cutoff absorption and uniform restart accounting.

## Main declarations

* Results: `geometric_quarter`, `restart_packing`, `level_absorption`.
-/

namespace TrilinearHilbert

/-- Uniform finite geometric bound, proved by induction. -/
theorem geometric_quarter (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1/4) :
    (∑ j ∈ Finset.range n, r^j) ≤ (4/3 : ℝ)*(1-r^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h : r^n*r ≤ r^n/4 := by
      exact (mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr n)).trans_eq (by ring)
    linarith

/-- Restart roots have total length at most 4/3 of the initial length. -/
theorem restart_packing (n : ℕ) (R : ℝ) (m : ℕ → ℝ) (hR : 0 ≤ R)
    (hm : ∀ j < n, m j ≤ (1/4 : ℝ)^j*R) :
    (∑ j ∈ Finset.range n, m j) ≤ (4/3 : ℝ)*R := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, (1/4 : ℝ)^j*R :=
      Finset.sum_le_sum fun j hj => hm j (Finset.mem_range.mp hj)
    _ = (∑ j ∈ Finset.range n, (1/4 : ℝ)^j)*R := by rw [Finset.sum_mul]
    _ ≤ (4/3 : ℝ)*R := by
      apply mul_le_mul_of_nonneg_right _ hR
      have h := geometric_quarter n (1/4) (by norm_num) (by norm_num)
      have hn : 0 ≤ (1/4 : ℝ)^n := by positivity
      linarith

/-- Finite level expansion with a total small coefficient of C_N. The same
uniform bound survives every finite cutoff. -/
theorem level_absorption {I : Type*} (s : Finset I)
    (C A B b : ℝ) (cost a : I → ℝ) (hC : 0 ≤ C)
    (hb : b ≤ 1/2) (ha : (∑ i ∈ s, a i) ≤ b)
    (hcost : ∀ i ∈ s, cost i ≤ a i*(1+C))
    (hbase : C ≤ A+B+∑ i ∈ s, cost i) :
    C ≤ 2*(A+B+b) := by
  have hs : (∑ i ∈ s, cost i) ≤ b*(1+C) := calc
    _ ≤ ∑ i ∈ s, a i*(1+C) := Finset.sum_le_sum hcost
    _ = (∑ i ∈ s, a i)*(1+C) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) hC]

end TrilinearHilbert

/-!
# Restart cutoff

Exact arithmetic for the restart cutoff in Lemma 3.4, pp.11--12. The paper chooses tau=D^-10, b=2D(m+1), and T
at least
b^(128(m+1)^2). This part proves the advertised contraction coefficient
is < 1/2 once the logarithmic-envelope estimate L_T <= b^4 is available.

## Main declarations

* Definitions: `restartExponent`, `restartFactor`.
* Results: `restart_factor_lt_half`, `restart_factor_from_variation`.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

/-- The paper's exponent in the restart cutoff. -/
def restartExponent (m : ℕ) : ℕ := 128*(m+1)^2

/-- The conservative restart factor from the paper (using L_T^(2m),
which is larger than the L_T^(2(m-1)) factor from Lemma 3.3). -/
def restartFactor (D L : ℝ) (m T : ℕ) : ℝ :=
  16*D^32*(m:ℝ)^2*L^(2*m)/(T:ℝ)

/-- For the paper's choices b=2D(m+1) and T>=b^(128(m+1)^2),
the restart factor is strictly below one half whenever L_T<=b^4. This isolates the numerical absorption from
the still-open spatial tree
and variation estimates. -/
theorem restart_factor_lt_half
    (D L b : ℝ) (m T : ℕ)
    (hD : 2 ≤ D) (hm : 1 ≤ m)
    (hb : b = 2*D*((m:ℝ)+1))
    (hL0 : 0 ≤ L) (hL : L ≤ b^4)
    (hT : b^(restartExponent m) ≤ (T:ℝ)) :
    restartFactor D L m T < 1/2 := by
  have hb8 : 8 ≤ b := by
    have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have h := mul_nonneg (sub_nonneg.mpr hD) (show (0:ℝ) ≤ (m:ℝ)+1 by linarith)
    rw [hb]
    nlinarith
  have hb1 : 1 ≤ b := by linarith
  have hDb : D ≤ b/2 := by rw [hb]; nlinarith
  have hmcast : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmb : (m:ℝ) ≤ b/4 := by rw [hb]; nlinarith
  have hD32 : D^32 ≤ b^32 :=
    pow_le_pow_left₀ (by linarith : 0 ≤ D) (hDb.trans (by linarith)) 32
  have hm2 : (m:ℝ)^2 ≤ b^2 :=
    pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)) (hmb.trans (by linarith)) 2
  have hLpow : L^(2*m) ≤ b^(8*m) := by
    calc
      L^(2*m) ≤ (b^4)^(2*m) :=
        pow_le_pow_left₀ hL0 hL (2*m)
      _ = b^(8*m) := by rw [← pow_mul]; congr 1 <;> omega
  have hprod : D^32*(m:ℝ)^2*L^(2*m) ≤ b^(34+8*m) := by
    calc
      _ ≤ b^32*b^2*b^(8*m) := by
        exact mul_le_mul
          (mul_le_mul hD32 hm2 (by positivity) (by positivity))
          hLpow (by positivity) (by positivity)
      _ = b^(34+8*m) := by
        rw [← pow_add, ← pow_add]
  have hexpR : (34:ℝ)+8*(m:ℝ)+470 ≤ 128*((m:ℝ)+1)^2 := by
    nlinarith [sq_nonneg ((m:ℝ)-1)]
  have hexp : 34+8*m+470 ≤ restartExponent m := by
    dsimp [restartExponent]
    exact_mod_cast hexpR
  let r : ℕ := restartExponent m-(34+8*m)
  have hr : 470 ≤ r := by dsimp [r]; omega
  have hN : restartExponent m = (34+8*m)+r := by
    dsimp [r]; omega
  have hden : b^(34+8*m)*b^r ≤ (T:ℝ) := by
    calc
      _ = b^(restartExponent m) := by rw [← pow_add, hN]
      _ ≤ (T:ℝ) := hT
  have hTpos : 0 < (T:ℝ) := by
    have : 0 < b^(restartExponent m) := by positivity
    exact lt_of_lt_of_le this hT
  have hbr : 0 < b^r := by positivity
  have hratio : b^(34+8*m)/(T:ℝ) ≤ 1/b^r := by
    apply (div_le_iff₀ hTpos).2
    have hh : b^(34+8*m) ≤ (T:ℝ)/b^r :=
      (le_div_iff₀ hbr).2 hden
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh
  have hrpow : b^470 ≤ b^r :=
    pow_le_pow_right₀ hb1 hr
  have htail : 1/b^r ≤ 1/b^470 :=
    one_div_le_one_div_of_le (by positivity) hrpow
  have hmain : restartFactor D L m T ≤ 16/b^470 := by
    unfold restartFactor
    calc
      _ ≤ 16*b^(34+8*m)/(T:ℝ) := by
        apply div_le_div_of_nonneg_right _ hTpos.le
        calc
          16*D^32*(m:ℝ)^2*L^(2*m) = 16*(D^32*(m:ℝ)^2*L^(2*m)) := by ring
          _ ≤ 16*b^(34+8*m) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 16*(b^(34+8*m)/(T:ℝ)) := mul_div_assoc _ _ _
      _ ≤ 16*(1/b^470) :=
        mul_le_mul_of_nonneg_left (hratio.trans htail) (by norm_num)
      _ = 16/b^470 := mul_one_div _ _
  have hpow64 : (64:ℝ) ≤ b^470 := by
    have hb2 : (64:ℝ) ≤ b^2 := by
      calc
        (64:ℝ) = 8^2 := by norm_num
        _ ≤ b^2 := pow_le_pow_left₀ (by norm_num) hb8 2
    have hone : 1 ≤ b^468 := one_le_pow₀ hb1
    calc
      _ ≤ b^2 := hb2
      _ = b^2*1 := (mul_one _).symm
      _ ≤ b^2*b^468 := by
        exact mul_le_mul_of_nonneg_left hone (sq_nonneg b)
      _ = b^470 := by rw [← pow_add]
  have hquarter : 16/b^470 ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : 0 < b^470)).2
    calc
      (16:ℝ) = 1/4*64 := by norm_num
      _ ≤ 1/4*b^470 := mul_le_mul_of_nonneg_left hpow64 (by norm_num)
  exact lt_of_le_of_lt (hmain.trans hquarter) (by norm_num)

/-- Exact exponent algebra: the nested-prefix variation factor combined
with G=4D^5, tau=D^-10, and the private-coordinate D^-1 loss has the
D^32 numerator in the manuscript's restart constant. -/
theorem restart_factor_from_variation
    (D L : ℝ) (m T : ℕ)
    (hD : 0 < D) (hT : 0 < T) :
    (m:ℝ)^2*L^(2*(m-1))*16*D^10 /
      ((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) =
      16*D^32*(m:ℝ)^2*L^(2*(m-1))/(T:ℝ) := by
  have hD0 : D ≠ 0 := ne_of_gt hD
  have hTm : (T:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
  have hinv : D⁻¹*(D⁻¹)^10 = (D⁻¹)^11 := (pow_succ' D⁻¹ 10).symm
  rw [hinv]
  field_simp [hD0,hTm]

end TrilinearHilbert

end

/-!
# Parameter order

This module proves the numerical choices and the side-cost power
reduction once those bounds are available.

## Main declarations

* Results: `choose_parameter_order`, `side_cost_power`, `quality_power_from_ceiling_power`.
-/

namespace TrilinearHilbert

/-- Choose q close enough to 2 and alpha small enough for the powered
main term. The numerical thresholds are exactly those used in Section
10.3: C19*C5*(q-2) < 1/8 and alpha*C4 < epsilon/2. -/
theorem choose_parameter_order
    (C19 C5 C4 ε : ℝ)
    (h19 : 0 < C19) (h5 : 0 < C5)
    (h4 : 0 ≤ C4) (hε : 0 < ε) :
    ∃ q α : ℝ,
      2 < q ∧ q < 3 ∧ 0 < α ∧
      C19*C5*(q-2) < 1/8 ∧ α*C4 < ε/2 := by
  let d : ℝ := 1/(16*(C19*C5+1))
  let α : ℝ := ε/(4*(C4+1))
  have hprod : 0 < C19*C5 := mul_pos h19 h5
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hdsmall : d < 1/16 := by
    dsimp [d]
    apply (div_lt_iff₀ (by positivity : 0 < 16*(C19*C5+1))).2
    nlinarith
  have halphapos : 0 < α := by dsimp [α]; positivity
  have halphasmall : α*C4 < ε/4 := by
    dsimp [α]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 4*(C4+1))).2
    nlinarith
  refine ⟨2+d, α, ?_, ?_, halphapos, ?_, ?_⟩
  · linarith
  · linarith
  · have hbound : C19*C5*d < 1/16 := by
      dsimp [d]
      rw [← mul_div_assoc, mul_one]
      apply (div_lt_iff₀ (by positivity : 0 < 16*(C19*C5+1))).2
      nlinarith
    nlinarith
  · linarith

/-- The side-cost reduction in Section 10.3. If the strong overhead is
at most P^(1/8), the block length is at most P, and the q-exponent is
below 1/8, then the complete side factor is at most P^(-1/4). -/
theorem side_cost_power
    (P K G0 β : ℝ)
    (hP : 1 ≤ P) (hK0 : 0 ≤ K+2) (hK : K+2 ≤ P)
    (hG0 : G0 ≤ P^(1/8 : ℝ))
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1/8) :
    P^(-1/2 : ℝ)*G0*(K+2)^β ≤ P^(-1/4 : ℝ) := by
  have hPpos : 0 < P := by linarith
  have hKpow : (K+2)^β ≤ P^β := Real.rpow_le_rpow hK0 hK hβ0
  have hPpow : P^β ≤ P^(1/8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hP hβ
  have hsmall : (K+2)^β ≤ P^(1/8 : ℝ) := hKpow.trans hPpow
  have hprod : G0*(K+2)^β ≤ P^(1/8 : ℝ)*P^(1/8 : ℝ) :=
    mul_le_mul hG0 hsmall (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hPpos.le _)
  have hpowid : P^(1/8 : ℝ)*P^(1/8 : ℝ) = P^(1/4 : ℝ) := by
    rw [← Real.rpow_add hPpos]
    congr 1
    norm_num
  calc
    _ = P^(-1/2 : ℝ)*(G0*(K+2)^β) := by ring
    _ ≤ P^(-1/2 : ℝ)*(P^(1/8 : ℝ)*P^(1/8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hPpos.le _)
    _ = P^(-1/2 : ℝ)*P^(1/4 : ℝ) := by rw [hpowid]
    _ = P^(-1/4 : ℝ) := by
      rw [← Real.rpow_add hPpos]
      congr 1
      norm_num

/-- The powered main-term reduction in Section 10.3. The separate
`hPpower` premise is the ceiling estimate for P; this theorem performs the
remaining exponent comparison without hiding the strict eta<1 requirement. -/
theorem quality_power_from_ceiling_power
    (η α ε C4 P : ℝ)
    (hη : 0 < η) (hη1 : η < 1)
    (hε : 0 < ε) (hC4 : 0 ≤ C4)
    (hgap : α*C4 < ε/2)
    (hPpower : P^C4 ≤ 2^C4 * Real.rpow η (-α*C4)) :
    Real.rpow η ε * P^C4 ≤ 2^C4 * Real.rpow η (ε/2) := by
  have hηpow : 0 ≤ Real.rpow η ε := Real.rpow_nonneg hη.le _
  have hexp : ε/2 ≤ ε-α*C4 := by linarith
  have hcompare : Real.rpow η (ε-α*C4) ≤ Real.rpow η (ε/2) := by
    change η^(ε-α*C4) ≤ η^(ε/2)
    rw [Real.rpow_def_of_pos hη, Real.rpow_def_of_pos hη]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hexp (Real.log_neg hη hη1).le
  calc
    _ ≤ Real.rpow η ε * (2^C4 * Real.rpow η (-α*C4)) :=
      mul_le_mul_of_nonneg_left hPpower hηpow
    _ = 2^C4 * (Real.rpow η ε * Real.rpow η (-α*C4)) := by ring
    _ = 2^C4 * Real.rpow η (ε-α*C4) := by
      congr 1
      change η^ε * η^(-α*C4) = η^(ε-α*C4)
      rw [← Real.rpow_add hη]
      congr 1
      ring
    _ ≤ 2^C4 * Real.rpow η (ε/2) :=
      mul_le_mul_of_nonneg_left hcompare (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) _)

end TrilinearHilbert

/-!
# Parameter completion

Section 10.3, p.92: integer ceiling and polynomial depth cost.

## Main declarations

* Results: `small_base_power`, `ceiling_bounds`, `ceiling_power`, `main_power`, `polynomial_side_cost`, `ceiling_inverse_quarter`.
-/

namespace TrilinearHilbert

/-- On (0,1], increasing the exponent decreases the power. -/
theorem small_base_power (x a b : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hab : a ≤ b) : x^b ≤ x^a := by
  simp only [Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have hl : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
  exact mul_le_mul_of_nonpos_left hab hl

/-- The exact ceiling P from the paper lies between eta^(-alpha) and
2 eta^(-alpha). No ceiling-power hypothesis is needed. -/
theorem ceiling_bounds (η α : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hα : 0 ≤ α) :
    η^(-α) ≤ (Int.ceil (η^(-α)) : ℝ) ∧
    (Int.ceil (η^(-α)) : ℝ) ≤ 2*η^(-α) := by
  have hx : 1 ≤ η^(-α) := by
    simpa using small_base_power η (-α) 0 hη hη1 (neg_nonpos.mpr hα)
  have hlo := Int.le_ceil (η^(-α))
  have hhi := Int.ceil_lt_add_one (η^(-α))
  exact ⟨hlo, by linarith⟩

theorem ceiling_power (η α C : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hα : 0 ≤ α) (hC : 0 ≤ C) :
    (Int.ceil (η^(-α)) : ℝ)^C ≤ 2^C * η^(-α*C) := by
  obtain ⟨hlo,hhi⟩ := ceiling_bounds η α hη hη1 hα
  have hP : 0 ≤ (Int.ceil (η^(-α)) : ℝ) :=
    (Real.rpow_nonneg hη.le _).trans hlo
  calc
    _ ≤ (2*η^(-α))^C := Real.rpow_le_rpow hP hhi hC
    _ = 2^C * η^(-α*C) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hη.le _),
        ← Real.rpow_mul hη.le]

theorem main_power (η α ε C : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hα : 0 ≤ α) (hε : 0 < ε) (hC : 0 ≤ C) (hgap : α*C < ε/2) :
    η^ε * (Int.ceil (η^(-α)) : ℝ)^C ≤ 2^C * η^(ε/2) :=
  quality_power_from_ceiling_power η α ε C _ hη hη1 hε hC hgap
    (ceiling_power η α C hη hη1.le hα hC)

theorem polynomial_side_cost (P K G C0 C5 β : ℝ)
    (hP : 1 ≤ P) (hK0 : 0 ≤ K+2) (hC0 : 0 < C0)
    (hK : K+2 ≤ C0*P^C5) (hG : G ≤ P^(1/8:ℝ))
    (hβ : 0 ≤ β) (hgap : C5*β ≤ 1/8) :
    P^(-1/2:ℝ)*G*(K+2)^β ≤ C0^β*P^(-1/4:ℝ) := by
  have hPpos : 0 < P := by linarith
  have hKpow : (K+2)^β ≤ C0^β*P^(1/8:ℝ) := by
    calc
      _ ≤ (C0*P^C5)^β := Real.rpow_le_rpow hK0 hK hβ
      _ = C0^β*P^(C5*β) := by
        rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hPpos.le _), ← Real.rpow_mul hPpos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hP hgap) (Real.rpow_nonneg hC0.le _)
  have hp : G*(K+2)^β ≤ P^(1/8:ℝ)*(C0^β*P^(1/8:ℝ)) :=
    mul_le_mul hG hKpow (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hPpos.le _)
  calc
    _ = P^(-1/2:ℝ)*(G*(K+2)^β) := by ring
    _ ≤ P^(-1/2:ℝ)*(P^(1/8:ℝ)*(C0^β*P^(1/8:ℝ))) :=
      mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hPpos.le _)
    _ = C0^β*((P^(-1/2:ℝ)*P^(1/8:ℝ))*P^(1/8:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hPpos, ← Real.rpow_add hPpos]
      congr 1
      norm_num

/-- Second estimate after the choice P=ceil(eta^(-alpha)). -/
theorem ceiling_inverse_quarter (η α : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hα : 0 ≤ α) :
    (Int.ceil (η^(-α)) : ℝ)^(-1/4:ℝ) ≤ η^(α/4) := by
  obtain ⟨hlo,_⟩ := ceiling_bounds η α hη hη1 hα
  have hx : 0 < η^(-α) := Real.rpow_pos_of_pos hη _
  have hp : 0 < (Int.ceil (η^(-α)) : ℝ) := hx.trans_le hlo
  have hlog : Real.log (η^(-α)) ≤ Real.log (Int.ceil (η^(-α)) : ℝ) :=
    Real.log_le_log hx hlo
  calc
    _ ≤ (η^(-α))^(-1/4:ℝ) := by
      rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hx]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlog (by norm_num))
    _ = _ := by
      rw [← Real.rpow_mul hη.le]
      congr 1
      ring

end TrilinearHilbert
