/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.InverseTheorem.BohrCorrelation

/-!
# Theorem 4.7, step 5: the nilsequence, and the proof of the theorem in both forms

## Contents

1. A bracket quadratic phase is a two-step nilsequence
2. Theorem 4.7, proved, in coordinates
3. Theorem 4.7, proved, in the words of the paper
-/

/-!
# Theorem 4.7: a bracket quadratic phase is a two-step nilsequence

* `G2 d` — the group `(z, z', s)` with the form `z' · w`; `FF ρ` — the function on it, with `FF_inv`, `FF_norm` and `FF_lip`.
* **`orbit`** — the phase of `bohr_corr` is `FF ρ` along a polynomial orbit.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open TrilinearHilbert.Manuscript
open scoped BigOperators ComplexConjugate

/-- `e(t) = exp(2πit)`. -/
noncomputable def er (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

theorem er_add (s t : ℝ) : er (s + t) = er s * er t := by
  unfold er; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem er_int (m : ℤ) : er m = 1 := by
  unfold er
  rw [show Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = m * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem er_norm (t : ℝ) : ‖er t‖ = 1 := by unfold er; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

theorem er_lip (s t : ℝ) : ‖er s - er t‖ ≤ 7 * |s - t| := by
  have h1 : er s - er t = er t * (er (s - t) - 1) := by
    rw [mul_sub, ← er_add, mul_one]; congr 2; ring
  rw [h1, norm_mul, er_norm, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (s - t))).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (abs_nonneg _)

theorem ee_mul_int {N : ℕ} [NeZero N] (a : ZMod N) (K : ℤ) : ee (a * (K : ZMod N)) = er (cen a * K) := by
  have h : a * (K : ZMod N) = ((a.valMinAbs * K : ℤ) : ZMod N) := by push_cast [ZMod.coe_valMinAbs]; rfl
  rw [h]
  unfold ee er cen
  rw [ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

section group

variable (d : ℕ)

/-- The group `(z,z',s)` with the form `z' · w`. -/
def G2 : TwoStep (d + d) 1 := ⟨fun _ i j => if (i : ℕ) = d + j then 1 else 0⟩

theorem G2_B (a b : Fin (d + d) → ℝ) : (G2 d).B a b 0 = ∑ j : Fin d, a (Fin.natAdd d j) * b (Fin.castAdd d j) := by
  unfold TwoStep.B G2
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin d, ∑ j : Fin (d + d), (((if ((Fin.castAdd d i : Fin (d + d)) : ℕ) = d + j then 1 else 0 : ℤ)) : ℝ) * a (Fin.castAdd d i) * b j = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      rw [if_neg (by rw [Fin.val_castAdd]; have := i.2; omega)]; simp
  dsimp only
  rw [h1, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (Fin.castAdd d i)]
  · rw [if_pos (by simp [add_comm])]; simp
  · intro j _ hj
    rw [if_neg fun h => hj (Fin.ext (by rw [Fin.val_natAdd] at h; rw [Fin.val_castAdd]; omega))]; simp
  · exact fun h => absurd (mem_univ _) h

variable {d} (ρ : ℝ)

/-- The nilsequence. -/
noncomputable def FF (a : (Fin (d + d) → ℝ) × (Fin 1 → ℝ)) : ℂ :=
  ((∏ j : Fin d, tent ((a.1 (Fin.castAdd d j) - round (a.1 (Fin.castAdd d j))) / ρ) : ℝ) : ℂ) *
    er (a.2 0 - ∑ j : Fin d, (round (a.1 (Fin.castAdd d j)) : ℝ) * a.1 (Fin.natAdd d j))

theorem FF_inv : (G2 d).Invariant (FF (d := d) ρ) := by
  intro a m k
  have h1 : ∀ i, ((G2 d).mul a (TwoStep.latticePt m k)).1 i = a.1 i + (m i : ℝ) := fun i => rfl
  have h2 : ((G2 d).mul a (TwoStep.latticePt m k)).2 0 = a.2 0 + (k 0 : ℝ) + ∑ j : Fin d, a.1 (Fin.natAdd d j) * (m (Fin.castAdd d j) : ℝ) := by
    show a.2 0 + (k 0 : ℝ) + (G2 d).B a.1 (fun i => (m i : ℝ)) 0 = _
    rw [G2_B]
  unfold FF
  rw [h2]
  simp only [h1, round_add_intCast]
  congr 1
  · push_cast
    refine prod_congr rfl fun j _ => ?_
    congr 3; ring
  · have h3 : a.2 0 + (k 0 : ℝ) + ∑ j : Fin d, a.1 (Fin.natAdd d j) * (m (Fin.castAdd d j) : ℝ) -
        ∑ j : Fin d, ((round (a.1 (Fin.castAdd d j)) + m (Fin.castAdd d j) : ℤ) : ℝ) * (a.1 (Fin.natAdd d j) + (m (Fin.natAdd d j) : ℝ)) =
        (a.2 0 - ∑ j : Fin d, (round (a.1 (Fin.castAdd d j)) : ℝ) * a.1 (Fin.natAdd d j)) +
          ((k 0 - ∑ j : Fin d, (round (a.1 (Fin.castAdd d j)) + m (Fin.castAdd d j)) * m (Fin.natAdd d j) : ℤ) : ℝ) := by
      push_cast
      have : ∀ j : Fin d, ((round (a.1 (Fin.castAdd d j)) : ℝ) + m (Fin.castAdd d j)) * (a.1 (Fin.natAdd d j) + (m (Fin.natAdd d j) : ℝ)) =
        a.1 (Fin.natAdd d j) * m (Fin.castAdd d j) + (round (a.1 (Fin.castAdd d j)) : ℝ) * a.1 (Fin.natAdd d j) +
          ((round (a.1 (Fin.castAdd d j)) : ℝ) + m (Fin.castAdd d j)) * m (Fin.natAdd d j) := fun j => by ring
      simp only [this, sum_add_distrib]
      ring
    rw [h3, er_add, er_int, mul_one]

theorem FF_norm (a : (Fin (d + d) → ℝ) × (Fin 1 → ℝ)) : ‖FF ρ a‖ ≤ 1 := by
  unfold FF
  rw [norm_mul, er_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (prod_nonneg fun _ _ => tent_nonneg _)]
  exact prod_le_one₀ (fun _ _ => tent_nonneg _) fun _ _ => tent_le_one _

variable {ρ}

theorem FF_lip (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (a b : (Fin (d + d) → ℝ) × (Fin 1 → ℝ)) (ha : ∀ i, |a.1 i| ≤ 2) (hb : ∀ i, |b.1 i| ≤ 2) :
    ‖FF ρ a - FF ρ b‖ ≤ (d / ρ + 8 + 21 * d) * dist a b := by
  wlog hne : FF ρ a ≠ 0 generalizing a b
  · by_cases hb0 : FF ρ b = 0
    · rw [not_not.1 hne, hb0, sub_zero, norm_zero]; positivity
    · rw [norm_sub_rev, dist_comm]; exact this b a hb ha hb0
  have hD : 0 ≤ dist a b := dist_nonneg
  by_cases hbig : 1 / 4 ≤ dist a b
  · have h1 : ‖FF ρ a - FF ρ b‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [FF_norm ρ a, FF_norm ρ b])
    have h2 : 0 ≤ (d / ρ + 21 * d) * dist a b := by positivity
    linarith
  have hsmall := not_le.1 hbig
  have hz : ∀ i, |a.1 i - b.1 i| ≤ dist a b := fun i => by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist a.1 b.1 i).trans (le_max_left _ _)
  have hs : |a.2 0 - b.2 0| ≤ dist a b := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist a.2 b.2 0).trans (le_max_right _ _)
  have hr : ∀ j : Fin d, round (b.1 (Fin.castAdd d j)) = round (a.1 (Fin.castAdd d j)) := fun j => by
    have h1 : |a.1 (Fin.castAdd d j) - round (a.1 (Fin.castAdd d j))| < ρ := by
      by_contra hcon
      refine hne ?_
      unfold FF
      rw [prod_eq_zero (mem_univ j), Complex.ofReal_zero, zero_mul]
      refine tent_zero ?_
      rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ, one_mul]
      exact not_lt.1 hcon
    have h2 := abs_lt.1 (lt_of_le_of_lt (hz (Fin.castAdd d j)) hsmall)
    have h3 := abs_lt.1 h1
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> linarith
  have hm : ∀ j : Fin d, |(round (a.1 (Fin.castAdd d j)) : ℝ)| ≤ 3 := fun j => by
    have h1 := abs_sub_round (a.1 (Fin.castAdd d j))
    have h2 := abs_le.1 (ha (Fin.castAdd d j))
    have h3 := abs_le.1 h1
    rw [abs_le]; constructor <;> linarith
  unfold FF
  simp only [hr]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ j : Fin d, tent ((a.1 (Fin.castAdd d j) - round (a.1 (Fin.castAdd d j))) / ρ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∏ j : Fin d, tent ((b.1 (Fin.castAdd d j) - round (a.1 (Fin.castAdd d j))) / ρ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = a.2 0 - ∑ j : Fin d, (round (a.1 (Fin.castAdd d j)) : ℝ) * a.1 (Fin.natAdd d j) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = b.2 0 - ∑ j : Fin d, (round (a.1 (Fin.castAdd d j)) : ℝ) * b.1 (Fin.natAdd d j) := ⟨_, rfl⟩
  rw [← hP, ← hQ, ← hu, ← hv]
  have hPQ : |P - Q| ≤ d / ρ * dist a b := by
    rw [hP, hQ]
    refine (prod_lip _ _ _ (fun _ _ => ⟨tent_nonneg _, tent_le_one _⟩) fun _ _ => ⟨tent_nonneg _, tent_le_one _⟩).trans ?_
    calc _ ≤ ∑ _j : Fin d, dist a b / ρ := sum_le_sum fun j _ => (tent_lip _ _).trans (by
          rw [← sub_div, abs_div, abs_of_pos hρ, sub_sub_sub_cancel_right]
          exact div_le_div_of_nonneg_right (hz _) hρ.le)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hQ1 : |Q| ≤ 1 := by
    rw [hQ, abs_of_nonneg (prod_nonneg fun _ _ => tent_nonneg _)]
    exact prod_le_one₀ (fun _ _ => tent_nonneg _) fun _ _ => tent_le_one _
  have huv : |u - v| ≤ (1 + 3 * d) * dist a b := by
    have h1 : u - v = (a.2 0 - b.2 0) - ∑ j : Fin d, (round (a.1 (Fin.castAdd d j)) : ℝ) * (a.1 (Fin.natAdd d j) - b.1 (Fin.natAdd d j)) := by
      rw [hu, hv]; simp only [mul_sub, sum_sub_distrib]; ring
    rw [h1]
    refine (abs_sub _ _).trans ?_
    have h2 : |∑ j : Fin d, (round (a.1 (Fin.castAdd d j)) : ℝ) * (a.1 (Fin.natAdd d j) - b.1 (Fin.natAdd d j))| ≤ ∑ _j : Fin d, 3 * dist a b :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul (hm j) (hz _) (abs_nonneg _) (by norm_num))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith
  have h1 : (P : ℂ) * er u - (Q : ℂ) * er v = ((P - Q : ℝ) : ℂ) * er u + (Q : ℂ) * (er u - er v) := by push_cast; ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, er_norm, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |Q| * ‖er u - er v‖ ≤ 1 * (7 * ((1 + 3 * d) * dist a b)) :=
    mul_le_mul hQ1 ((er_lip _ _).trans (mul_le_mul_of_nonneg_left huv (by norm_num))) (norm_nonneg _) zero_le_one
  linarith

end group

/-- **The orbit**: the bracket quadratic phase on a Bohr set is a two-step nilsequence. -/
theorem orbit {N : ℕ} [NeZero N] (S : Finset (ZMod N)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (χ : ZMod N → ZMod N) (b : ZMod N → ℝ) (y ξ : ZMod N)
    (hχ : ∀ k ∈ bohr S ρ, ∃ m : ℤ, cen (χ k) = ∑ s ∈ S, b s * cen (s * k) + m) :
    ∃ (z0 θ : Fin (S.card + S.card) → ℝ) (s0 s1 s2 : Fin 1 → ℝ), ∀ n : ℤ,
      FF ρ (polyOrbit z0 θ s0 s1 s2 n) = (wt S ρ ((n : ZMod N) - y) : ℂ) * ee (χ ((n : ZMod N) - y) * ((n : ZMod N) - y) - ξ * ((n : ZMod N) - y)) := by
  classical
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, (Y : ZMod N) = y := ⟨y.valMinAbs, ZMod.coe_valMinAbs y⟩
  let σ : Fin S.card → ZMod N := fun j => (S.equivFin.symm j).1
  have hσ : ∀ j, σ j ∈ S := fun j => (S.equivFin.symm j).2
  have hsum : ∀ g : ZMod N → ℝ, ∑ s ∈ S, g s = ∑ j, g (σ j) := fun g => by
    rw [← sum_coe_sort S]; exact (Equiv.sum_comp S.equivFin.symm fun s : S => g s.1).symm
  have hprod : ∀ g : ZMod N → ℝ, ∏ s ∈ S, g s = ∏ j, g (σ j) := fun g => by
    rw [← prod_coe_sort S]; exact (Equiv.prod_comp S.equivFin.symm fun s : S => g s.1).symm
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ j, cen (σ j) * b (σ j) := ⟨_, rfl⟩
  refine ⟨Fin.append (fun j => -Y * cen (σ j)) (fun j => -Y * b (σ j)), Fin.append (fun j => cen (σ j)) (fun j => b (σ j)),
    fun _ => T * Y ^ 2 + cen ξ * Y, fun _ => -2 * T * Y - cen ξ, fun _ => T, fun n => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = n - Y := ⟨_, rfl⟩
  have hKz : (n : ZMod N) - y = (K : ZMod N) := by rw [hK]; push_cast; rw [hY]
  rw [hKz]
  have e1 : ∀ j : Fin S.card, (polyOrbit (Fin.append (fun j => -Y * cen (σ j)) (fun j => -Y * b (σ j))) (Fin.append (fun j => cen (σ j)) (fun j => b (σ j)))
      (fun _ : Fin 1 => T * Y ^ 2 + cen ξ * Y) (fun _ => -2 * T * Y - cen ξ) (fun _ => T) n).1 (Fin.castAdd S.card j) = cen (σ j) * K := fun j => by
    unfold polyOrbit; dsimp only; rw [Fin.append_left, Fin.append_left, hK]; push_cast; ring
  have e2 : ∀ j : Fin S.card, (polyOrbit (Fin.append (fun j => -Y * cen (σ j)) (fun j => -Y * b (σ j))) (Fin.append (fun j => cen (σ j)) (fun j => b (σ j)))
      (fun _ : Fin 1 => T * Y ^ 2 + cen ξ * Y) (fun _ => -2 * T * Y - cen ξ) (fun _ => T) n).1 (Fin.natAdd S.card j) = b (σ j) * K := fun j => by
    unfold polyOrbit; dsimp only; rw [Fin.append_right, Fin.append_right, hK]; push_cast; ring
  have e3 : (polyOrbit (Fin.append (fun j => -Y * cen (σ j)) (fun j => -Y * b (σ j))) (Fin.append (fun j => cen (σ j)) (fun j => b (σ j)))
      (fun _ : Fin 1 => T * Y ^ 2 + cen ξ * Y) (fun _ => -2 * T * Y - cen ξ) (fun _ => T) n).2 0 = T * K ^ 2 - cen ξ * K := by
    unfold polyOrbit; dsimp only; rw [hK]; push_cast; ring
  unfold FF
  simp only [e1, e2, e3]
  -- the centred representatives are integer translates
  have hz : ∀ j, ∃ m : ℤ, cen (σ j) * K = cen (σ j * (K : ZMod N)) + m := fun j => by
    obtain ⟨t, ht⟩ : (N : ℤ) ∣ (σ j).valMinAbs * K - (σ j * (K : ZMod N)).valMinAbs := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [ZMod.coe_valMinAbs]; ring
    refine ⟨t, ?_⟩
    have h1 : ((σ j).valMinAbs : ℝ) * K - ((σ j * (K : ZMod N)).valMinAbs : ℝ) = N * t := by exact_mod_cast ht
    have hN0 : (N : ℝ) ≠ 0 := (N_pos (N := N)).ne'
    unfold cen
    field_simp
    linarith
  have htent : ∀ j, tent ((cen (σ j) * K - round (cen (σ j) * K)) / ρ) = tent (cen (σ j * (K : ZMod N)) / ρ) := fun j => by
    obtain ⟨m, hm⟩ := hz j
    have h1 : |cen (σ j) * K - round (cen (σ j) * K)| = |cen (σ j * (K : ZMod N))| := by
      rw [hm, round_add_intCast]
      push_cast
      rw [add_sub_add_right_eq_sub]
      have h2 : |cen (σ j * (K : ZMod N))| ≤ 1 / 2 := nn_le_half _
      refine le_antisymm ?_ ?_
      · simpa using round_le (cen (σ j * (K : ZMod N))) 0
      · by_cases h3 : round (cen (σ j * (K : ZMod N))) = 0
        · rw [h3]; simp
        · have h4 : (1 : ℝ) ≤ |(round (cen (σ j * (K : ZMod N))) : ℝ)| := by exact_mod_cast Int.one_le_abs h3
          have h5 := abs_sub_abs_le_abs_sub (round (cen (σ j * (K : ZMod N))) : ℝ) (cen (σ j * (K : ZMod N)))
          rw [abs_sub_comm] at h5
          linarith
    unfold tent
    rw [abs_div, abs_div, h1]
  have hw : ∏ j, tent ((cen (σ j) * K - round (cen (σ j) * K)) / ρ) = wt S ρ (K : ZMod N) := by
    unfold wt
    rw [hprod]
    exact prod_congr rfl fun j _ => htent j
  rw [hw]
  by_cases hw0 : wt S ρ (K : ZMod N) = 0
  · rw [hw0]; simp
  · have hkB := wt_supp hρ hw0
    congr 1
    have hround : ∀ j, (round (cen (σ j) * K) : ℝ) = cen (σ j) * K - cen (σ j * (K : ZMod N)) := fun j => by
      obtain ⟨m, hm⟩ := hz j
      have h2 : |cen (σ j * (K : ZMod N))| ≤ ρ := mem_bohr.1 hkB _ (hσ j)
      have h3 : round (cen (σ j * (K : ZMod N))) = 0 := by
        rw [round_eq, Int.floor_eq_iff]
        have := abs_le.1 h2
        constructor <;> push_cast <;> linarith
      rw [hm, round_add_intCast, h3]; push_cast; ring
    obtain ⟨m, hm⟩ := hχ _ hkB
    rw [hsum] at hm
    have h4 : T * K ^ 2 - cen ξ * K - ∑ j, (round (cen (σ j) * K) : ℝ) * (b (σ j) * K) + ((m * K : ℤ) : ℝ) = cen (χ (K : ZMod N)) * K + -(cen ξ * K) := by
      rw [hm, hT, sum_mul, add_mul, sum_mul]
      simp only [hround]
      have : ∀ j, (cen (σ j) * K - cen (σ j * (K : ZMod N))) * (b (σ j) * K) = cen (σ j) * b (σ j) * K ^ 2 - b (σ j) * cen (σ j * (K : ZMod N)) * K := fun j => by ring
      simp only [this, sum_sub_distrib]
      push_cast
      ring
    have h5 : ee (χ (K : ZMod N) * (K : ZMod N) - ξ * (K : ZMod N)) = er (cen (χ (K : ZMod N)) * K + -(cen ξ * K)) := by
      rw [ee_sub, ee_mul_int, ee_mul_int, er_add]
      congr 1
      have h6 : er (cen ξ * K) * er (-(cen ξ * K)) = 1 := by rw [← er_add, add_neg_cancel]; exact_mod_cast er_int 0
      have h7 : er (cen ξ * K) * conj (er (cen ξ * K)) = 1 := by rw [Complex.mul_conj', er_norm]; norm_num
      exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [er_norm]; exact one_ne_zero)) (h7.trans h6.symm)
    rw [h5, ← h4, er_add, er_int, mul_one]

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: **Theorem 4.7, proved**, in coordinates

* `cube_one` — the interval has at least `L⁴/256` cubes.
* `inverse_data` — the inverse theorem with the explicit nilsequence.
* **`lengSahSawhney`** — the statement `LengSahSawhney` of `Section04/Theorem4_7.lean`.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open TrilinearHilbert.Manuscript
open scoped BigOperators ComplexConjugate

/-- The interval has many cubes. -/
theorem cube_one (L : ℕ) : (L : ℝ) ^ 4 / 256 ≤ ‖cubeSum L fun _ => 1‖ := by
  obtain ⟨m, hm⟩ : ∃ m, m = (L + 3) / 4 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℝ, ∀ y, c y = if 1 ≤ y ∧ y ≤ L then (1 : ℝ) else 0 := ⟨fun y => if 1 ≤ y ∧ y ≤ L then (1 : ℝ) else 0, fun _ => rfl⟩
  have hc0 : ∀ y, 0 ≤ c y := fun y => by rw [hc]; split_ifs <;> norm_num
  have hc1 : ∀ y : ℤ, 1 ≤ y ∧ y ≤ (L : ℤ) → c y = 1 := fun y hy => by rw [hc]; exact if_pos hy
  have hcut : ∀ y, cutoffL L (fun _ => 1) y = (c y : ℂ) := fun y => by
    rw [hc]; unfold cutoffL; split_ifs <;> simp
  have h0 : ∀ x : ℤ × ℤ × ℤ × ℤ, Nil.cubeTerm (cutoffL L fun _ => 1) x.1 x.2.1 x.2.2.1 x.2.2.2 =
      ((c x.1 * c (x.1 + x.2.1) * c (x.1 + x.2.2.1) * c (x.1 + x.2.2.2) * c (x.1 + x.2.1 + x.2.2.1) * c (x.1 + x.2.1 + x.2.2.2) *
        c (x.1 + x.2.2.1 + x.2.2.2) * c (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) : ℝ) : ℂ) := fun x => by
    unfold Nil.cubeTerm
    simp only [hcut, Complex.conj_ofReal]
    push_cast; rfl
  have hnn : ∀ x : ℤ × ℤ × ℤ × ℤ, 0 ≤ c x.1 * c (x.1 + x.2.1) * c (x.1 + x.2.2.1) * c (x.1 + x.2.2.2) * c (x.1 + x.2.1 + x.2.2.1) * c (x.1 + x.2.1 + x.2.2.2) *
        c (x.1 + x.2.2.1 + x.2.2.2) * c (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) := fun x => by
    have := hc0
    apply_rules [mul_nonneg]
  have h1 : ((m : ℝ) ^ 4) ≤ ‖cubeSum L fun _ => 1‖ := by
    rw [Nil.cubeSum_eq]
    simp only [h0]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => hnn _)]
    have h2 : Icc (1 : ℤ) m ×ˢ Icc (0 : ℤ) (m - 1) ×ˢ Icc (0 : ℤ) (m - 1) ×ˢ Icc (0 : ℤ) (m - 1) ⊆
        Icc (1 : ℤ) L ×ˢ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L := by
      intro x hx
      simp only [mem_product, mem_Icc] at hx ⊢
      omega
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => hnn _)
    rw [sum_congr rfl fun x hx => show _ = (1 : ℝ) by
      simp only [mem_product, mem_Icc] at hx
      rw [hc1 _ (by omega), hc1 _ (by omega), hc1 _ (by omega), hc1 _ (by omega), hc1 _ (by omega), hc1 _ (by omega), hc1 _ (by omega), hc1 _ (by omega)]
      norm_num]
    rw [sum_const, nsmul_eq_mul, mul_one]
    simp only [card_product, Int.card_Icc]
    push_cast
    have : ((m : ℤ) + 1 - 1).toNat = m := by omega
    have h3 : ((m : ℤ) - 1 + 1 - 0).toNat = m := by omega
    rw [this, h3]; ring
  refine le_trans ?_ h1
  have h2 : (L : ℝ) / 4 ≤ m := by
    have : L ≤ 4 * m := by omega
    have : (L : ℝ) ≤ 4 * m := by exact_mod_cast this
    linarith
  calc _ = ((L : ℝ) / 4) ^ 4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 4

/-- The sum over the cyclic group is the sum over the interval. -/
theorem interval_sum {N L : ℕ} [NeZero N] (hN : L < N) (f : ℤ → ℂ) (g : ZMod N → ℂ) :
    ∑ x, Nil.extend N L f x * g x = ∑ n ∈ Icc (1 : ℤ) L, f n * g (n : ZMod N) := by
  have h1 : ∑ x, Nil.extend N L f x * g x = ∑ x ∈ univ.filter (fun x : ZMod N => 1 ≤ x.val ∧ x.val ≤ L), f x.val * g x := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold Nil.extend
    split_ifs <;> simp
  rw [h1]
  refine sum_bij (fun x _ => (x.val : ℤ)) (fun x hx => ?_) (fun a _ b _ h => ?_) (fun n hn => ?_) (fun x _ => ?_)
  · have := (mem_filter.1 hx).2
    rw [mem_Icc]; omega
  · exact ZMod.val_injective N (by exact_mod_cast h)
  · rw [mem_Icc] at hn
    have h2 : ((n : ZMod N).val : ℤ) = n := by rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨n, mem_filter.2 ⟨mem_univ _, by omega⟩, h2⟩
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **The inverse theorem with an explicit nilsequence.** -/
theorem inverse_data : ∃ C : ℕ, 1 ≤ C ∧ ∀ (L : ℕ) (f : ℤ → ℂ) (δ : ℝ), 1 ≤ L → 0 < δ → δ ≤ 1 → (∀ n, ‖f n‖ ≤ 1) → δ ≤ gowersU3 L f →
    ∃ (d : ℕ) (ρ : ℝ) (z0 θ : Fin (d + d) → ℝ) (s0 s1 s2 : Fin 1 → ℝ) (M ε : ℝ), 0 < ρ ∧ ρ ≤ 1 / 4 ∧
      ((d + d + 1 : ℕ) : ℝ) ≤ C * (1 + Real.log (1 / δ)) ^ C ∧ 1 ≤ M ∧ M ≤ quasiBound C δ ∧ d / ρ + 8 + 21 * d ≤ M ∧ 0 < ε ∧ ε⁻¹ ≤ M ∧
      ε ≤ ‖(∑ n ∈ Icc (1 : ℤ) L, f n * FF ρ (polyOrbit z0 θ s0 s1 s2 n)) / (L : ℂ)‖ := by
  classical
  obtain ⟨C, hC, hcorr⟩ := bohr_corr
  obtain ⟨C', hC'⟩ : ∃ C', C' = 4 + 2 * (C * 29 ^ C) := ⟨_, rfl⟩
  have hCC : C ≤ C * 29 ^ C := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨C', by omega, fun L f δ hL hδ hδ1 hf hU => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (1 / δ) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; exact Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hδe : δ = Real.exp (-l) := by rw [hl, one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  obtain ⟨n, hn⟩ : ∃ n, n = ⌈8 * l + 28⌉₊ := ⟨_, rfl⟩
  have hn1 : 8 * l + 28 ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ 29 * (1 + l) := by
    have : (n : ℝ) < 8 * l + 28 + 1 := by rw [hn]; exact Nat.ceil_lt_add_one (by positivity)
    linarith
  have hn3 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  -- the cyclic group
  obtain ⟨N, hNp, hN1, hN2⟩ := Nat.exists_prime_lt_and_le_two_mul (16 * L) (by omega)
  haveI : NeZero N := ⟨hNp.ne_zero⟩
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hf1 : ∀ x : ZMod N, ‖Nil.extend N L f x‖ ≤ 1 := fun x => by
    unfold Nil.extend
    split_ifs
    · exact hf _
    · rw [norm_zero]; exact zero_le_one
  have hbig : Real.exp (-n) * (N : ℝ) ^ 4 ≤ ‖∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Nil.Del h₁ (Nil.Del h₂ (Nil.Del h₃ (Nil.extend N L f))) x‖ := by
    rw [Nil.cyclic_cube hL (by omega)]
    have h1 := cube_one L
    have h2 : 0 < ‖cubeSum L fun _ => 1‖ := lt_of_lt_of_le (by positivity) h1
    have h3 : δ ^ 8 * ‖cubeSum L fun _ => 1‖ ≤ ‖cubeSum L f‖ := by
      rw [← le_div_iff₀ h2]
      have h4 : 0 ≤ ‖cubeSum L f‖ / ‖cubeSum L fun _ => 1‖ := by positivity
      have h5 := pow_le_pow_left₀ hδ.le hU 8
      unfold gowersU3 at h5
      rwa [← Real.rpow_natCast (_ ^ (1 / 8 : ℝ)), ← Real.rpow_mul h4, show (1 / 8 : ℝ) * ((8 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h5
    refine le_trans ?_ h3
    have h6 : (N : ℝ) ≤ 32 * L := by exact_mod_cast (by omega : N ≤ 32 * L)
    have h7 : Real.exp (-n) ≤ δ ^ 8 / 2 ^ 28 := by
      have h8 : (2 : ℝ) ^ 28 ≤ Real.exp 28 := by
        have := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 28
        rwa [← Real.exp_nat_mul, mul_one] at this
      rw [le_div_iff₀ (by positivity), hδe, ← Real.exp_nat_mul]
      calc _ ≤ Real.exp (-n) * Real.exp 28 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le
        _ = Real.exp (-n + 28) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)
    calc _ ≤ δ ^ 8 / 2 ^ 28 * (32 * L) ^ 4 := by gcongr
      _ = δ ^ 8 * ((L : ℝ) ^ 4 / 256) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨S, ρ, χ, b, y, ξ, hS, hρ, hρ4, hχ, hsum⟩ := hcorr n hn3 N hNp (by omega) _ hf1 hbig
  have hρ0 : 0 < ρ := lt_of_lt_of_le (ex_pos _ _) hρ
  obtain ⟨z0, θ, s0, s1, s2, horb⟩ := orbit S hρ0 hρ4 χ b y ξ hχ
  -- the size of the constants
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = pl C n := ⟨_, rfl⟩
  rw [← hP] at hS
  have hPb : 4 + 2 * (P : ℝ) ≤ C' * (1 + l) ^ C' := by
    have h1 : (P : ℝ) ≤ C * 29 ^ C * (1 + l) ^ C' := by
      calc (P : ℝ) = C * (n : ℝ) ^ C := by rw [hP]; unfold pl; push_cast; ring
        _ ≤ C * (29 * (1 + l)) ^ C := by gcongr
        _ = C * 29 ^ C * (1 + l) ^ C := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
    have h2 : (1 : ℝ) ≤ (1 + l) ^ C' := one_le_pow₀ (by linarith)
    have h3 : (C' : ℝ) = 4 + 2 * (C * 29 ^ C) := by rw [hC']; push_cast; ring
    rw [h3]
    nlinarith
  have hP1 : 1 ≤ P := by rw [hP]; exact pl_pos hC hn3
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp (4 + 2 * P) := ⟨_, rfl⟩
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hSR : (S.card : ℝ) ≤ P := by exact_mod_cast hS
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact Real.one_le_exp (by positivity)
  have hexP : ex C n = Real.exp (-(P : ℝ)) := by rw [hP]; rfl
  have hLip : (S.card : ℝ) / ρ + 8 + 21 * S.card ≤ M := by
    have h1 : (S.card : ℝ) / ρ ≤ Real.exp (2 * P) := by
      rw [div_le_iff₀ hρ0]
      calc (S.card : ℝ) ≤ Real.exp P := by linarith [Real.add_one_le_exp (P : ℝ)]
        _ = Real.exp (2 * P) * Real.exp (-(P : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← hexP]; exact hρ) (Real.exp_pos _).le
    have h2 : (S.card : ℝ) + 1 ≤ Real.exp (2 * P) := by linarith [Real.add_one_le_exp (2 * (P : ℝ))]
    have h3 : (30 : ℝ) ≤ Real.exp 4 := by
      have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
      rw [← Real.exp_nat_mul] at this
      norm_num at this
      linarith
    have h4 : 30 * Real.exp (2 * P) ≤ M := by
      rw [hM, Real.exp_add]; exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    have h5 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith
  refine ⟨S.card, ρ, z0, θ, s0, s1, s2, M, ex C n, hρ0, hρ4, ?_, hM1, ?_, hLip, ex_pos _ _, ?_, ?_⟩
  · rw [← hl]
    refine le_trans ?_ hPb
    push_cast; linarith
  · rw [hM]
    unfold quasiBound
    rw [← hl]
    exact Real.exp_le_exp.2 hPb
  · rw [hexP, Real.exp_neg, inv_inv, hM]
    exact Real.exp_le_exp.2 (by linarith)
  · have h1 : ∑ k, (wt S ρ k : ℂ) * Nil.extend N L f (y + k) * ee (χ k * k - ξ * k) =
        ∑ n ∈ Icc (1 : ℤ) L, f n * FF ρ (polyOrbit z0 θ s0 s1 s2 n) := by
      simp only [horb]
      rw [← interval_sum (N := N) (by omega) f fun x => (wt S ρ (x - y) : ℂ) * ee (χ (x - y) * (x - y) - ξ * (x - y))]
      rw [← Equiv.sum_comp (Equiv.addLeft y) fun x => Nil.extend N L f x * ((wt S ρ (x - y) : ℂ) * ee (χ (x - y) * (x - y) - ξ * (x - y)))]
      refine sum_congr rfl fun k _ => ?_
      rw [Equiv.coe_addLeft, add_sub_cancel_left]; ring
    rw [h1] at hsum
    rw [norm_div, Complex.norm_natCast, le_div_iff₀ hLR]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (ex_pos _ _).le) hsum
    exact_mod_cast (by omega : L ≤ N)

/-- **Theorem 4.7 (Leng, Sah and Sawhney), proved**, in the coordinates which the paper uses. -/
theorem lengSahSawhney : LengSahSawhney := by
  obtain ⟨C, hC, h⟩ := inverse_data
  refine ⟨C, hC, fun L f δ hL hδ hδ1 hf hU => ?_⟩
  obtain ⟨d, ρ, z0, θ, s0, s1, s2, M, ε, hρ, hρ1, hd, hM1, hM, hLip, hε, hεM, hsum⟩ := h L f δ hL hδ hδ1 hf hU
  refine ⟨d + d, 1, G2 d, z0, θ, s0, s1, s2, FF ρ, M, ε, hd, hM, fun k i j => ?_, FF_inv ρ, fun a => (FF_norm ρ a).trans hM1, fun a b ha hb => ?_, hε, hεM, hsum⟩
  · unfold G2
    dsimp only
    split_ifs
    · simpa using hM1
    · simp; linarith
  · exact (FF_lip hρ hρ1 a b ha hb).trans (mul_le_mul_of_nonneg_right hLip dist_nonneg)

end TrilinearHilbert.InverseU3

/-!
# Theorem 4.7: **Theorem 4.7, proved**, in the words of the paper

* `nilm` — the nilmanifold of a two-step group with a lower triangular form: its Lie algebra, its exponential map, a Malcev basis and the lattice.
* `nilm_poly`, `fQ_lip` — the orbit is a polynomial sequence, and the function is Lipschitz for the metric of the quotient.
* **`lengSahSawhneyNilmanifold`** — the statement `LengSahSawhneyNilmanifold` of `Section04/Theorem4_7_Nilmanifold.lean`.
-/

namespace TrilinearHilbert.InverseU3

open Finset
open TrilinearHilbert.Manuscript
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ### The nilmanifold of a two-step group in coordinates -/

variable {p r : ℕ}

/-- The Lie algebra of a two-step group in coordinates. -/
def Alg (_ : TwoStep p r) : Type := (Fin p → ℝ) × (Fin r → ℝ)

variable (T : TwoStep p r)

instance : AddCommGroup (Alg T) := inferInstanceAs (AddCommGroup ((Fin p → ℝ) × (Fin r → ℝ)))
instance : Module ℝ (Alg T) := inferInstanceAs (Module ℝ ((Fin p → ℝ) × (Fin r → ℝ)))

theorem B_smul_left (a : ℝ) (x y : Fin p → ℝ) : T.B (a • x) y = a • T.B x y := by
  funext k
  show ∑ i, ∑ j, (T.coeff k i j : ℝ) * (a * x i) * y j = a * ∑ i, ∑ j, (T.coeff k i j : ℝ) * x i * y j
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem B_smul_right (a : ℝ) (x y : Fin p → ℝ) : T.B x (a • y) = a • T.B x y := by
  funext k
  show ∑ i, ∑ j, (T.coeff k i j : ℝ) * x i * (a * y j) = a * ∑ i, ∑ j, (T.coeff k i j : ℝ) * x i * y j
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem B_zero_left (y : Fin p → ℝ) : T.B 0 y = 0 := by have := B_smul_left T 0 0 y; simpa using this
theorem B_zero_right (y : Fin p → ℝ) : T.B y 0 = 0 := by have := B_smul_right T 0 y 0; simpa using this
theorem B_neg_left (x y : Fin p → ℝ) : T.B (-x) y = -T.B x y := by have := B_smul_left T (-1) x y; simpa using this
theorem B_neg_right (x y : Fin p → ℝ) : T.B x (-y) = -T.B x y := by have := B_smul_right T (-1) x y; simpa using this

instance : Bracket (Alg T) (Alg T) := ⟨fun x y => ((0 : Fin p → ℝ), T.B x.1 y.1 - T.B y.1 x.1)⟩

theorem lie_def (x y : Alg T) : ⁅x, y⁆ = (((0 : Fin p → ℝ), T.B x.1 y.1 - T.B y.1 x.1) : (Fin p → ℝ) × (Fin r → ℝ)) := rfl

theorem Alg.ext' {x y : Alg T} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2
theorem Alg.add1 (x y : Alg T) : (x + y).1 = x.1 + y.1 := rfl
theorem Alg.add2 (x y : Alg T) : (x + y).2 = x.2 + y.2 := rfl
theorem Alg.smul1 (a : ℝ) (y : Alg T) : (a • y).1 = a • y.1 := rfl
theorem Alg.smul2 (a : ℝ) (y : Alg T) : (a • y).2 = a • y.2 := rfl
theorem Alg.zero1 : (0 : Alg T).1 = 0 := rfl
theorem Alg.zero2 : (0 : Alg T).2 = 0 := rfl
theorem lie1 (x y : Alg T) : (⁅x, y⁆ : Alg T).1 = 0 := rfl
theorem lie2 (x y : Alg T) : (⁅x, y⁆ : Alg T).2 = T.B x.1 y.1 - T.B y.1 x.1 := rfl

instance : LieRing (Alg T) where
  add_lie x y z := Alg.ext' T (by rw [Alg.add1, lie1, lie1, lie1, add_zero])
    (by rw [Alg.add2, lie2, lie2, lie2, Alg.add1, T.B_add_left, T.B_add_right]; abel)
  lie_add x y z := Alg.ext' T (by rw [Alg.add1, lie1, lie1, lie1, add_zero])
    (by rw [Alg.add2, lie2, lie2, lie2, Alg.add1, T.B_add_left, T.B_add_right]; abel)
  lie_self x := Alg.ext' T rfl (by rw [lie2, sub_self]; rfl)
  leibniz_lie x y z := Alg.ext' T (by rw [Alg.add1, lie1, lie1, lie1, add_zero])
    (by rw [Alg.add2, lie2, lie2, lie2]; simp only [lie1, B_zero_left, B_zero_right]; simp)

instance : LieAlgebra ℝ (Alg T) where
  lie_smul a x y := Alg.ext' T (by rw [Alg.smul1, lie1, lie1, smul_zero])
    (by rw [Alg.smul2, lie2, lie2, Alg.smul1, B_smul_left, B_smul_right, smul_sub])

/-- The group. -/
@[ext] structure Grp (T : TwoStep p r) where
  h : Fin p → ℝ
  v : Fin r → ℝ

instance : Mul (Grp T) := ⟨fun a b => ⟨a.h + b.h, a.v + b.v + T.B a.h b.h⟩⟩
instance : One (Grp T) := ⟨⟨0, 0⟩⟩
instance : Inv (Grp T) := ⟨fun a => ⟨-a.h, -a.v + T.B a.h a.h⟩⟩

theorem mul_h (a b : Grp T) : (a * b).h = a.h + b.h := rfl
theorem mul_v (a b : Grp T) : (a * b).v = a.v + b.v + T.B a.h b.h := rfl
theorem one_h : (1 : Grp T).h = 0 := rfl
theorem one_v : (1 : Grp T).v = 0 := rfl
theorem inv_h (a : Grp T) : a⁻¹.h = -a.h := rfl
theorem inv_v (a : Grp T) : a⁻¹.v = -a.v + T.B a.h a.h := rfl

instance : Group (Grp T) where
  mul_assoc a b c := Grp.ext (by simp only [mul_h]; abel) (by simp only [mul_h, mul_v, T.B_add_left, T.B_add_right]; abel)
  one_mul a := Grp.ext (by rw [mul_h, one_h, zero_add]) (by rw [mul_v, one_h, one_v, B_zero_left]; abel)
  mul_one a := Grp.ext (by rw [mul_h, one_h, add_zero]) (by rw [mul_v, one_h, one_v, B_zero_right]; abel)
  inv_mul_cancel a := Grp.ext (by rw [mul_h, inv_h, one_h, neg_add_cancel]) (by rw [mul_v, inv_h, inv_v, one_v, B_neg_left]; abel)

/-- The exponential map. -/
def expG : Nil.ExpGroup (Alg T) (Grp T) where
  exp :=
    { toFun := fun x => ⟨x.1, x.2 + (1 / 2 : ℝ) • T.B x.1 x.1⟩
      invFun := fun g => ((g.h, g.v - (1 / 2 : ℝ) • T.B g.h g.h) : (Fin p → ℝ) × (Fin r → ℝ))
      left_inv := fun x => Alg.ext' T rfl (add_sub_cancel_right _ _)
      right_inv := fun g => Grp.ext rfl (sub_add_cancel _ _) }
  exp_mul x y := by
    refine Grp.ext ?_ ?_
    · show x.1 + y.1 = x.1 + y.1 + (1 / 2 : ℝ) • (0 : Fin p → ℝ)
      rw [smul_zero, add_zero]
    · show x.2 + (1 / 2 : ℝ) • T.B x.1 x.1 + (y.2 + (1 / 2 : ℝ) • T.B y.1 y.1) + T.B x.1 y.1 =
        x.2 + y.2 + (1 / 2 : ℝ) • (T.B x.1 y.1 - T.B y.1 x.1) +
          (1 / 2 : ℝ) • T.B (x.1 + y.1 + (1 / 2 : ℝ) • (0 : Fin p → ℝ)) (x.1 + y.1 + (1 / 2 : ℝ) • (0 : Fin p → ℝ))
      rw [smul_zero, add_zero, T.B_add_left, T.B_add_right, T.B_add_right]
      module

theorem exp_h (x : Alg T) : ((expG T).exp x).h = x.1 := rfl
theorem exp_v (x : Alg T) : ((expG T).exp x).v = x.2 + (1 / 2 : ℝ) • T.B x.1 x.1 := rfl

/-- An element of the Lie algebra. -/
def mkA (x : Fin p → ℝ) (y : Fin r → ℝ) : Alg T := (x, y)
theorem mkA1 (x : Fin p → ℝ) (y : Fin r → ℝ) : (mkA T x y).1 = x := rfl
theorem mkA2 (x : Fin p → ℝ) (y : Fin r → ℝ) : (mkA T x y).2 = y := rfl

/-- The basis of the coordinate space. -/
def basis0 (p r : ℕ) : Module.Basis (Fin (p + r)) ℝ ((Fin p → ℝ) × (Fin r → ℝ)) :=
  ((Pi.basisFun ℝ (Fin p)).prod (Pi.basisFun ℝ (Fin r))).reindex finSumFinEquiv

/-- The basis. -/
def basisA : Module.Basis (Fin (p + r)) ℝ (Alg T) := basis0 p r

theorem basis_left (i : Fin p) : basisA T (Fin.castAdd r i) = mkA T (Pi.single i 1) 0 := by
  have h : basis0 p r (Fin.castAdd r i) = (Pi.single i 1, 0) := by
    unfold basis0
    rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Module.Basis.prod_apply]
    simp
  exact h

theorem basis_right (k : Fin r) : basisA T (Fin.natAdd p k) = mkA T 0 (Pi.single k 1) := by
  have h : basis0 p r (Fin.natAdd p k) = (0, Pi.single k 1) := by
    unfold basis0
    rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd, Module.Basis.prod_apply]
    simp
  exact h

/-- The structure constants of the basis. -/
def cst (i j k : Fin (p + r)) : ℤ :=
  Fin.addCases (fun _ => 0) (fun k => Fin.addCases (fun i => Fin.addCases (fun j => T.coeff k i j - T.coeff k j i) (fun _ => 0) j) (fun _ => 0) i) k

theorem B_single (i j : Fin p) (s t : ℝ) (k : Fin r) : T.B (Pi.single i s) (Pi.single j t) k = T.coeff k i j * s * t := by
  unfold TwoStep.B
  rw [sum_eq_single i, sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · exact fun h => absurd (mem_univ _) h
  · intro b _ hb; simp [hb]
  · exact fun h => absurd (mem_univ _) h

theorem sum1 {ι : Type*} (s : Finset ι) (f : ι → Alg T) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := Prod.fst_sum
theorem sum2 {ι : Type*} (s : Finset ι) (f : ι → Alg T) : (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 := Prod.snd_sum

theorem comb (t : Fin (p + r) → ℝ) : ∑ i, t i • basisA T i = ((fun i => t (Fin.castAdd r i), fun k => t (Fin.natAdd p k)) : (Fin p → ℝ) × (Fin r → ℝ)) := by
  refine Alg.ext' T ?_ ?_
  · rw [sum1, Fin.sum_univ_add]
    simp only [Alg.smul1, basis_left, basis_right, mkA1]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  · rw [sum2, Fin.sum_univ_add]
    simp only [Alg.smul2, basis_left, basis_right, mkA2]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]

/-- The product of exponentials along a family. -/
theorem prod_exp : ∀ {n : ℕ} (u : Fin n → Alg T), ((List.ofFn fun i => (expG T).exp (u i)).prod).h = ∑ i, (u i).1 ∧
    ((List.ofFn fun i => (expG T).exp (u i)).prod).v = ∑ i, ((u i).2 + (1 / 2 : ℝ) • T.B (u i).1 (u i).1) + ∑ i, ∑ j, if i < j then T.B (u i).1 (u j).1 else 0
  | 0, u => by
    rw [List.ofFn_zero, List.prod_nil, one_h, one_v]; simp
  | n + 1, u => by
    obtain ⟨h1, h2⟩ := prod_exp fun i : Fin n => u i.succ
    rw [List.ofFn_succ, List.prod_cons, mul_h, mul_v, h1, h2, exp_h, exp_v]
    have hB : T.B (u 0).1 (∑ i : Fin n, (u i.succ).1) = ∑ i : Fin n, T.B (u 0).1 (u i.succ).1 := by
      have : ∀ s : Finset (Fin n), T.B (u 0).1 (∑ i ∈ s, (u i.succ).1) = ∑ i ∈ s, T.B (u 0).1 (u i.succ).1 := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => rw [sum_empty, sum_empty, B_zero_right]
        | insert a s ha ih => rw [sum_insert ha, sum_insert ha, T.B_add_right, ih]
      exact this univ
    refine ⟨(Fin.sum_univ_succ fun i => (u i).1).symm, ?_⟩
    rw [hB]
    simp only [Fin.sum_univ_succ, lt_self_iff_false, if_false, Fin.succ_pos, if_true, zero_add, Fin.succ_lt_succ_iff, Fin.not_lt_zero]
    abel

/-- **The coordinates of the second kind are the coordinates of the group**, when the form is lower triangular. -/
theorem second_kind (hT : ∀ k i j, i ≤ j → T.coeff k i j = 0) (t : Fin (p + r) → ℝ) :
    (expG T).secondKind (basisA T) t = ⟨fun i => t (Fin.castAdd r i), fun k => t (Fin.natAdd p k)⟩ := by
  obtain ⟨h1, h2⟩ := prod_exp T fun i => t i • basisA T i
  have h0 : ∀ i j : Fin (p + r), i ≤ j → T.B (t i • basisA T i).1 (t j • basisA T j).1 = 0 := fun i j hij => by
    rw [Alg.smul1, Alg.smul1, B_smul_left, B_smul_right]
    revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hij
        have h3 : T.B (Pi.single i 1) (Pi.single j 1) = 0 := by
          funext k
          rw [B_single, hT k i j (Fin.le_def.2 (by have := Fin.le_def.1 hij; rwa [Fin.val_castAdd, Fin.val_castAdd] at this))]; simp
        rw [basis_left, basis_left, mkA1, mkA1, h3, smul_zero, smul_zero]
      · intro _; rw [basis_right, mkA1, B_zero_right, smul_zero, smul_zero]
    · intro _; rw [basis_right, mkA1, B_zero_left, smul_zero, smul_zero]
  refine Grp.ext ?_ ?_
  · unfold Nil.ExpGroup.secondKind
    rw [h1, ← sum1, comb]
  · unfold Nil.ExpGroup.secondKind
    rw [h2]
    have e1 : ∑ i, ∑ j, (if i < j then T.B (t i • basisA T i).1 (t j • basisA T j).1 else 0) = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
        split_ifs with h
        · exact h0 i j h.le
        · rfl
    rw [e1, add_zero]
    simp only [h0 _ _ le_rfl, smul_zero, add_zero]
    rw [← sum2, comb]

/-- **The nilmanifold** of a two-step group with a lower triangular form. -/
def nilm (hT : ∀ k i j, i ≤ j → T.coeff k i j = 0) : Nil.Nilmanifold p r (Alg T) (Grp T) where
  toExpGroup := expG T
  G₂ :=
    { carrier := {g | g.h = 0}
      mul_mem' := fun {a b} ha hb => by
        show (a * b).h = 0
        rw [mul_h, show a.h = 0 from ha, show b.h = 0 from hb, add_zero]
      one_mem' := one_h T
      inv_mem' := fun {a} ha => by
        show a⁻¹.h = 0
        rw [inv_h, show a.h = 0 from ha, neg_zero] }
  comm_mem x y := by
    show (x * y * x⁻¹ * y⁻¹).h = 0
    simp only [mul_h, inv_h]; abel
  comm_one x y hy := by
    have h0 : y.h = 0 := hy
    refine Grp.ext ?_ ?_
    · simp only [mul_h, inv_h, one_h]; abel
    · simp only [mul_h, mul_v, inv_h, inv_v, one_v, h0, add_zero, neg_zero, B_zero_left, B_zero_right, B_neg_right]; abel
  X := basisA T
  adapted v := by
    constructor
    · intro h
      have h0 : v.1 = 0 := h
      have e : v = ∑ k : Fin r, v.2 k • basisA T (Fin.natAdd p k) := by
        refine Alg.ext' T ?_ ?_
        · rw [sum1, h0]
          simp only [Alg.smul1, basis_right, mkA1, smul_zero, sum_const_zero]
        · rw [sum2]
          simp only [Alg.smul2, basis_right, mkA2]
          funext i
          simp [Finset.sum_apply, Pi.single_apply]
      rw [e]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · intro h
      show v.1 = 0
      induction h using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        beta_reduce
        rw [basis_right, mkA1]
      | zero => rfl
      | add x y _ _ hx hy => rw [Alg.add1, hx, hy, add_zero]
      | smul a x _ hx => rw [Alg.smul1, hx, smul_zero]
  c i j k := (cst T i j k : ℚ)
  bracket i j := by
    rw [comb T fun k => (((cst T i j k : ℤ) : ℚ) : ℝ)]
    refine Alg.ext' T ?_ ?_
    · rw [lie1]
      funext k
      show (0 : ℝ) = (((cst T i j (Fin.castAdd r k) : ℤ) : ℚ) : ℝ)
      unfold cst
      rw [Fin.addCases_left]; simp
    · rw [lie2]
      funext k
      show _ = (((cst T i j (Fin.natAdd p k) : ℤ) : ℚ) : ℝ)
      unfold cst
      rw [Fin.addCases_right]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.addCases_left]
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · rw [Fin.addCases_left, basis_left, basis_left, mkA1, mkA1, Pi.sub_apply, B_single, B_single]
          push_cast; ring
        · rw [Fin.addCases_right, basis_right, mkA1, B_zero_right, B_zero_left]; simp
      · rw [Fin.addCases_right, basis_right, mkA1, B_zero_right, B_zero_left]; simp
  Γ :=
    { carrier := {g | (∀ i, ∃ m : ℤ, g.h i = m) ∧ ∀ k, ∃ m : ℤ, g.v k = m}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        choose x hx using ha
        choose y hy using hb
        refine ⟨fun i => ⟨x i + y i, by rw [mul_h, Pi.add_apply, hx, hy]; push_cast; rfl⟩, fun k => ?_⟩
        obtain ⟨m, hm⟩ := ha' k
        obtain ⟨m', hm'⟩ := hb' k
        refine ⟨m + m' + ∑ i, ∑ j, T.coeff k i j * x i * y j, ?_⟩
        rw [mul_v, Pi.add_apply, Pi.add_apply, hm, hm']
        unfold TwoStep.B
        simp only [hx, hy]
        push_cast; rfl
      one_mem' := ⟨fun i => ⟨0, by rw [one_h]; simp⟩, fun i => ⟨0, by rw [one_v]; simp⟩⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        choose x hx using ha
        refine ⟨fun i => ⟨-x i, by rw [inv_h, Pi.neg_apply, hx]; push_cast; rfl⟩, fun k => ?_⟩
        obtain ⟨m, hm⟩ := ha' k
        refine ⟨-m + ∑ i, ∑ j, T.coeff k i j * x i * x j, ?_⟩
        rw [inv_v, Pi.add_apply, Pi.neg_apply, hm]
        unfold TwoStep.B
        simp only [hx]
        push_cast; rfl }
  lattice t := by
    rw [second_kind T hT]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact Fin.addCases (fun i => h1 i) (fun k => h2 k) i
    · exact fun h => ⟨fun i => h _, fun k => h _⟩

variable {T} (hT : ∀ k i j, i ≤ j → T.coeff k i j = 0)

theorem nilm_E (t : Fin (p + r) → ℝ) : (nilm T hT).E t = ⟨fun i => t (Fin.castAdd r i), fun k => t (Fin.natAdd p k)⟩ := second_kind T hT t

theorem nilm_ψ (g : Grp T) : (∀ i, |g.h i| ≤ ‖(nilm T hT).ψ g‖) ∧ ∀ k, |g.v k| ≤ ‖(nilm T hT).ψ g‖ := by
  have h := (nilm T hT).E_ψ g
  rw [nilm_E] at h
  have h1 := congrArg Grp.h h
  have h2 := congrArg Grp.v h
  dsimp only at h1 h2
  refine ⟨fun i => ?_, fun k => ?_⟩
  · rw [← h1, ← Real.norm_eq_abs]; exact norm_le_pi_norm _ _
  · rw [← h2, ← Real.norm_eq_abs]; exact norm_le_pi_norm _ _

/-- A polynomial orbit in coordinates is a polynomial sequence. -/
theorem nilm_poly (z0 θ : Fin p → ℝ) (s0 s1 s2 : Fin r → ℝ) :
    (nilm T hT).Poly fun n => (⟨(polyOrbit z0 θ s0 s1 s2 n).1, (polyOrbit z0 θ s0 s1 s2 n).2⟩ : Grp T) := by
  obtain ⟨g, hg⟩ : ∃ g : ℤ → Grp T, g = fun n => ⟨(polyOrbit z0 θ s0 s1 s2 n).1, (polyOrbit z0 θ s0 s1 s2 n).2⟩ := ⟨_, rfl⟩
  rw [← hg]
  have hh : ∀ n, (g n).h = z0 + (n : ℝ) • θ := fun n => by rw [hg]; rfl
  have hv : ∀ n, (g n).v = s0 + (n : ℝ) • s1 + ((n : ℝ) ^ 2) • s2 := fun n => by rw [hg]; rfl
  have d1h : ∀ h n, (Nil.del h g n).h = (h : ℝ) • θ := fun h n => by
    unfold Nil.del
    rw [mul_h, inv_h, hh, hh]; push_cast; module
  have d1v : ∀ h n, (Nil.del h g n).v = (h : ℝ) • s1 + ((h : ℝ) ^ 2) • s2 + (2 * (h : ℝ) * n) • s2 - (h : ℝ) • T.B θ z0 - ((h : ℝ) * n) • T.B θ θ := fun h n => by
    unfold Nil.del
    rw [mul_v, inv_h, inv_v, hh, hh, hv, hv]
    simp only [B_neg_right, T.B_add_left, T.B_add_right, B_smul_left, B_smul_right]
    push_cast; module
  have d2h : ∀ h' h n, (Nil.del h' (Nil.del h g) n).h = 0 := fun h' h n => by
    show (Nil.del h g (n + h') * (Nil.del h g n)⁻¹).h = 0
    rw [mul_h, inv_h, d1h, d1h, add_neg_cancel]
  have d2v : ∀ h' h n, (Nil.del h' (Nil.del h g) n).v = (2 * (h : ℝ) * h') • s2 - ((h : ℝ) * h') • T.B θ θ := fun h' h n => by
    show (Nil.del h g (n + h') * (Nil.del h g n)⁻¹).v = _
    rw [mul_v, inv_h, inv_v, d1h, d1h, d1v, d1v, B_neg_right]
    push_cast; module
  refine ⟨fun h₁ h₂ n => d2h h₁ h₂ n, fun h₁ h₂ h₃ n => ?_⟩
  show Nil.del h₂ (Nil.del h₃ g) (n + h₁) * (Nil.del h₂ (Nil.del h₃ g) n)⁻¹ = 1
  rw [mul_inv_eq_one]
  exact Grp.ext (by rw [d2h, d2h]) (by rw [d2v, d2v])

/-! ### The Lipschitz norm -/

theorem G2_tri (d : ℕ) : ∀ k i j, i ≤ j → (G2 d).coeff k i j = 0 := fun k i j h => if_neg (by have : (i : ℕ) ≤ j := h; omega)

/-- The function on the group. -/
def fG (d : ℕ) (ρ : ℝ) (g : Grp (G2 d)) : ℂ := conj (FF ρ (g.h, g.v))

theorem fG_norm (d : ℕ) (ρ : ℝ) (g : Grp (G2 d)) : ‖fG d ρ g‖ ≤ 1 := by unfold fG; rw [RCLike.norm_conj]; exact FF_norm ρ _

theorem fG_inv (d : ℕ) (ρ : ℝ) (g γ : Grp (G2 d)) (hγ : γ ∈ (nilm (G2 d) (G2_tri d)).Γ) : fG d ρ (g * γ) = fG d ρ g := by
  obtain ⟨h1, h2⟩ := hγ
  choose m hm using h1
  choose k hk using h2
  have h := FF_inv (d := d) ρ (g.h, g.v) m k
  unfold fG
  congr 1
  rw [← h]
  congr 1
  have e1 : γ.h = fun i => (m i : ℝ) := funext hm
  have e2 : γ.v = fun i => (k i : ℝ) := funext hk
  refine Prod.ext ?_ ?_
  · show g.h + γ.h = _; rw [e1]; rfl
  · show g.v + γ.v + (G2 d).B g.h γ.h = _; rw [e1, e2]; rfl

theorem fG_step (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (g x : Grp (G2 d)) :
    ‖fG d ρ (g * x) - fG d ρ x‖ ≤ (d / ρ + 8 + 21 * d) * (1 + d) * ‖(nilm (G2 d) (G2_tri d)).ψ g‖ := by
  obtain ⟨hh, hv⟩ := nilm_ψ (G2_tri d) g
  obtain ⟨t, ht⟩ : ∃ t, t = ‖(nilm (G2 d) (G2_tri d)).ψ g‖ := ⟨_, rfl⟩
  rw [← ht] at hh hv ⊢
  have ht0 : 0 ≤ t := by rw [ht]; exact norm_nonneg _
  have hK : 8 ≤ (d / ρ + 8 + 21 * d) * (1 + d) := by
    have h1 : 0 ≤ d / ρ + 21 * d := by positivity
    nlinarith [mul_nonneg h1 (Nat.cast_nonneg (α := ℝ) d), Nat.cast_nonneg (α := ℝ) d]
  by_cases hbig : 1 < t
  · have h1 : ‖fG d ρ (g * x) - fG d ρ x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [fG_norm d ρ (g * x), fG_norm d ρ x])
    nlinarith
  have ht1 := not_lt.1 hbig
  -- move `x` to the fundamental domain
  obtain ⟨γ, hγd⟩ : ∃ γ : Grp (G2 d), γ = ⟨fun i => ((-⌊x.h i⌋ : ℤ) : ℝ), 0⟩ := ⟨_, rfl⟩
  have hγ : γ ∈ (nilm (G2 d) (G2_tri d)).Γ := by rw [hγd]; exact ⟨fun i => ⟨_, rfl⟩, fun k => ⟨0, by simp⟩⟩
  rw [← fG_inv d ρ (g * x) γ hγ, ← fG_inv d ρ x γ hγ, mul_assoc]
  obtain ⟨y, hy⟩ : ∃ y, y = x * γ := ⟨_, rfl⟩
  rw [← hy]
  have hyh : ∀ i, |y.h i| ≤ 1 := fun i => by
    rw [hy, mul_h, hγd, Pi.add_apply]
    push_cast
    have h1 := Int.floor_le (x.h i)
    have h2 := Int.lt_floor_add_one (x.h i)
    rw [abs_le]; constructor <;> linarith
  unfold fG
  rw [← map_sub, RCLike.norm_conj]
  refine (FF_lip hρ hρ1 _ _ (fun i => ?_) fun i => (hyh i).trans one_le_two).trans ?_
  · show |g.h i + y.h i| ≤ 2
    exact (abs_add_le _ _).trans (by linarith [hh i, hyh i])
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    refine max_le ((dist_pi_le_iff (by positivity)).2 fun i => ?_) ((dist_pi_le_iff (by positivity)).2 fun k => ?_)
    · rw [Real.dist_eq]
      show |g.h i + y.h i - y.h i| ≤ _
      rw [add_sub_cancel_right]
      nlinarith [hh i]
    · rw [Real.dist_eq]
      show |g.v k + y.v k + (G2 d).B g.h y.h k - y.v k| ≤ _
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [G2_B, show g.v 0 + y.v 0 + ∑ j : Fin d, g.h (Fin.natAdd d j) * y.h (Fin.castAdd d j) - y.v 0 =
        g.v 0 + ∑ j : Fin d, g.h (Fin.natAdd d j) * y.h (Fin.castAdd d j) by ring]
      have h1 : |∑ j : Fin d, g.h (Fin.natAdd d j) * y.h (Fin.castAdd d j)| ≤ ∑ _j : Fin d, t :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
          rw [abs_mul]
          exact (mul_le_mul (hh _) (hyh _) (abs_nonneg _) ht0).trans (mul_one _).le)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      refine (abs_add_le _ _).trans ?_
      linarith [hv 0]

/-- The function on the nilmanifold. -/
def fQ (d : ℕ) (ρ : ℝ) (q : Grp (G2 d) ⧸ (nilm (G2 d) (G2_tri d)).Γ) : ℂ := fG d ρ q.out

theorem fQ_mk (d : ℕ) (ρ : ℝ) (g : Grp (G2 d)) : fQ d ρ (g : Grp (G2 d) ⧸ (nilm (G2 d) (G2_tri d)).Γ) = fG d ρ g := by
  unfold fQ
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul (nilm (G2 d) (G2_tri d)).Γ g
  rw [hγ, fG_inv d ρ g γ γ.2]

theorem fQ_lip (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (a b : Grp (G2 d) ⧸ (nilm (G2 d) (G2_tri d)).Γ) :
    ‖fQ d ρ a - fQ d ρ b‖ ≤ (d / ρ + 8 + 21 * d) * (1 + d) * (nilm (G2 d) (G2_tri d)).distQ a b := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (d / ρ + 8 + 21 * d) * (1 + d) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  rw [← hK]
  have hstep : ∀ x y : Grp (G2 d), ‖fG d ρ x - fG d ρ y‖ ≤ K * (nilm (G2 d) (G2_tri d)).step x y := fun x y => by
    unfold Nil.Nilmanifold.step
    rw [mul_min_of_nonneg _ _ hK0.le]
    refine le_min ?_ ?_
    · have := fG_step d hρ hρ1 (x * y⁻¹) y
      rwa [inv_mul_cancel_right, ← hK] at this
    · have := fG_step d hρ hρ1 (y * x⁻¹) x
      rwa [inv_mul_cancel_right, ← hK, norm_sub_rev] at this
  have hdist : ∀ x y : Grp (G2 d), ‖fG d ρ x - fG d ρ y‖ / K ≤ (nilm (G2 d) (G2_tri d)).distG x y := fun x y => by
    refine le_csInf ⟨_, 1, fun n => if n = 0 then x else y, rfl, rfl, rfl⟩ ?_
    rintro l ⟨n, w, rfl, rfl, rfl⟩
    rw [div_le_iff₀ hK0, mul_comm, mul_sum]
    have : ∀ n, ‖fG d ρ (w 0) - fG d ρ (w n)‖ ≤ ∑ i ∈ range n, K * (nilm (G2 d) (G2_tri d)).step (w i) (w (i + 1)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]
        calc _ = ‖(fG d ρ (w 0) - fG d ρ (w n)) + (fG d ρ (w n) - fG d ρ (w (n + 1)))‖ := by congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add ih (hstep _ _))
    exact this n
  have h1 : ‖fQ d ρ a - fQ d ρ b‖ / K ≤ (nilm (G2 d) (G2_tri d)).distQ a b := by
    refine le_csInf ⟨_, a.out, b.out, QuotientGroup.out_eq' a, QuotientGroup.out_eq' b, rfl⟩ ?_
    rintro l ⟨x, y, rfl, rfl, rfl⟩
    rw [fQ_mk, fQ_mk]
    exact hdist x y
  rw [div_le_iff₀ hK0] at h1
  linarith

/-! ### The theorem -/

/-- **Theorem 4.7 (Leng, Sah and Sawhney), proved**, in the words of the paper. -/
theorem lengSahSawhneyNilmanifold : LengSahSawhneyNilmanifold := by
  obtain ⟨C, hC, h⟩ := inverse_data
  refine ⟨2 * C + 1, by omega, fun L N _ f δ hL hN hδ hδ1 hf hU => ?_⟩
  rw [Nil.intervalU3_eq hL hN] at hU
  have hcut : ∀ n, ‖cutoffL L f n‖ ≤ 1 := fun n => by
    unfold cutoffL
    split_ifs with h1
    · exact hf n h1.1 h1.2
    · rw [norm_zero]; exact zero_le_one
  have hcc : cutoffL L (cutoffL L f) = cutoffL L f := by
    funext n; unfold cutoffL; split_ifs <;> rfl
  have hU' : δ ≤ gowersU3 L (cutoffL L f) := by
    have : cubeSum L (cutoffL L f) = cubeSum L f := by unfold cubeSum; rw [hcc]
    unfold gowersU3 at hU ⊢
    rwa [this]
  obtain ⟨d, ρ, z0, θ, s0, s1, s2, M, ε, hρ, hρ1, hd, hM1, hM, hLip, hε, hεM, hsum⟩ := h L _ δ hL hδ (by linarith) hcut hU'
  have hl0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  obtain ⟨X, hX⟩ : ∃ X, X = (C : ℝ) * (1 + Real.log (1 / δ)) ^ C := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hXY : 2 * X + 1 ≤ ((2 * C + 1 : ℕ) : ℝ) * (1 + Real.log (1 / δ)) ^ (2 * C + 1) := by
    have h1 : (1 + Real.log (1 / δ)) ^ C ≤ (1 + Real.log (1 / δ)) ^ (2 * C + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : 1 ≤ (1 + Real.log (1 / δ)) ^ (2 * C + 1) := one_le_pow₀ (by linarith)
    push_cast
    rw [hX]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) C)]
  have hq : ∀ {x : ℝ}, x ≤ 2 * M ^ 2 → x ≤ quasiBound (2 * C + 1) δ := fun {x} hx => by
    refine hx.trans ?_
    unfold quasiBound at hM ⊢
    rw [← hX] at hM
    refine le_trans ?_ (Real.exp_le_exp.2 hXY)
    rw [Real.exp_add, two_mul X, Real.exp_add]
    have h3 : M ^ 2 ≤ Real.exp X * Real.exp X := by rw [sq]; exact mul_le_mul hM hM (by linarith) (Real.exp_pos _).le
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith [mul_pos (Real.exp_pos X) (Real.exp_pos X)]
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hdM : 1 + (d : ℝ) ≤ M := by
    have : 0 ≤ (d : ℝ) / ρ := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨d + d, 1, Alg (G2 d), Grp (G2 d), inferInstance, inferInstance, inferInstance, nilm (G2 d) (G2_tri d),
    fun n => ⟨(polyOrbit z0 θ s0 s1 s2 n).1, (polyOrbit z0 θ s0 s1 s2 n).2⟩, fQ d ρ, M, 1 + (d / ρ + 8 + 21 * d) * (1 + d), ε, ?_, ?_, hq (by nlinarith),
    nilm_poly _ _ _ _ _ _, ⟨1, (d / ρ + 8 + 21 * d) * (1 + d), by positivity, le_rfl, fun a => fG_norm d ρ _, fQ_lip d hρ hρ1⟩, ?_, hε, hq (by nlinarith), ?_⟩
  · refine hd.trans ?_
    rw [← hX]; linarith
  · intro i j k
    have h1 : ∀ i j k, |((cst (G2 d) i j k : ℤ) : ℝ)| ≤ 1 := fun i j k => by
      have : |cst (G2 d) i j k| ≤ 1 := by
        unfold cst
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · rw [Fin.addCases_left]; simp
        · rw [Fin.addCases_right]
          refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · rw [Fin.addCases_left]
            refine Fin.addCases (fun j => ?_) (fun j => ?_) j
            · rw [Fin.addCases_left]
              unfold G2
              dsimp only
              split_ifs <;> simp
            · rw [Fin.addCases_right]; simp
          · rw [Fin.addCases_right]; simp
      exact_mod_cast this
    show |((((cst (G2 d) i j k : ℤ) : ℚ).num : ℤ) : ℝ)| ≤ M ∧ ((((cst (G2 d) i j k : ℤ) : ℚ).den : ℕ) : ℝ) ≤ M
    rw [Rat.num_intCast, Rat.den_intCast]
    exact ⟨(h1 i j k).trans hM1, by simpa using hM1⟩
  · refine hq ?_
    have h1 : (d / ρ + 8 + 21 * d) * (1 + d) ≤ M * M := mul_le_mul hLip hdM (by positivity) (by linarith)
    nlinarith
  · refine hsum.trans (le_of_eq ?_)
    rw [div_eq_inv_mul, one_div]
    congr 2
    refine sum_congr rfl fun n hn => ?_
    rw [mem_Icc] at hn
    rw [fQ_mk]
    unfold fG cutoffL
    rw [if_pos hn, Complex.conj_conj]

end

end TrilinearHilbert.InverseU3
