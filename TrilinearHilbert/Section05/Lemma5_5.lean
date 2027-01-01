/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section02.OuterReduction
import TrilinearHilbert.Section05.Lemma5_4

/-!
# Lemma 5.5, the pair estimates (pp. 34–35)

## Contents

1. Lemma 5.5, the pair estimates (pp. 34–35)
2. Lemma 5.5 (pp. 34–35): the form is the limit of the tuple sums
3. Chronological expansion
4. Pair comparison
-/

/-!
# Lemma 5.5, the pair estimates (pp. 34–35)

The algebra of the two-earliest-increments expansion is in
`Section05/Lemma5_5.lean` and `Section05/Lemma5_5.lean`.  This part proves the
analytic part: on a cell where Lemma 5.4 has been applied at every level, each pair of the four
arguments
`X_i = g_u - g_{u-4}`, `X_j = g_t - g_{t-4}`, `X_e = F_e - g_{e,prev}`
has small bilinear form norm against two normalized `L²` inputs.

* `FF w σ P Q u v` — the form `H_I` with `P, Q, u, v` in the slots `σ 0, …, σ 3`; `FF_sub_left`,
  `FF_sub_right`, `FF_swap`;
* `small_mul` — a small residual against an input of `L^q` norm at most `M`;
* `cmp` — **the comparison of the paper**: replacing two projections by the actual inputs costs
  `ε₁ + M₁ ε₂` if the second is replaced first;
* `kk K A m = K^(A^m)` — the accuracies, `k_{m+1} = k_m^A`; `stagger` — they defeat the supremum bounds;
* `late_late`, `early_late` — differences of late approximants, against each other and against an
  early projection;
* **`lemma_5_5_pairs`** — for `t ≥ 12` every pair is at most `exp(-2 k_t^θ)`, `θ = 1/(2 A^7)`;
* `inc_two`, `rsd_two` — the arguments have normalized `L²` size at most two.
-/

namespace TrilinearHilbert.Manuscript.LocalFit

open MeasureTheory Set VonNeumann Decomposition Detect
open scoped ENNReal

noncomputable section

/-! ### The form in given slots -/

/-- `H_I` with `P, Q, u, v` in the slots `σ 0, σ 1, σ 2, σ 3`. -/
def FF (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (P Q u v : ℝ → ℂ) : ℂ :=
  LocalForm.HI r w (Zs σ P Q u v)

/-- Measurable, with normalized `L²` norm finite on `[a, a + r)`. -/
def L2 (a r : ℝ) (P : ℝ → ℂ) : Prop := Measurable P ∧ MemLp (nrm a r P) 2 ν0

theorem L2.sub {a r : ℝ} {P Q : ℝ → ℂ} (hP : L2 a r P) (hQ : L2 a r Q) :
    L2 a r fun y => P y - Q y := ⟨hP.1.sub hQ.1, hP.2.sub hQ.2⟩

theorem L2.of_le {a r : ℝ} {P : ℝ → ℂ} (hP : Measurable P) (h : eLpNorm (nrm a r P) 2 ν0 ≤ 1) :
    L2 a r P := ⟨hP, mem_of_two h⟩

section Form

variable {a r D₀ : ℝ} {w : ℝ → ℝ → ℂ} {P P' Q Q' u v : ℝ → ℂ}

theorem res_EE (h : L2 a r P) : res01 (nrm a r P) ∈ EE :=
  res01_mem (nrm_meas h.1 a r) (by
    rw [N2_eq (nrm_meas h.1 a r)]
    exact h.2.eLpNorm_lt_top)

theorem form_int (hr : 0 < r) (hw : Admissible a r D₀ w) (σ : Equiv.Perm (Fin 4)) (hP : L2 a r P)
    (hQ : L2 a r Q) (hu : L2 a r u) (hv : L2 a r v) :
    Integrable (Gf (σ 0) (σ 1) (σ 2) (σ 3) (nW a r w) (nrm a r P) (nrm a r Q) (nrm a r u)
      (nrm a r v)) := by
  have hK := ker_of (nW_adm hr hw)
  refine (Gf_integrable hK ENNReal.ofReal_lt_top (slots_ne σ (by decide : (0 : Fin 4) ≠ 3))
    (slots_ne σ (by decide : (1 : Fin 4) ≠ 2)) (res_EE hP) (res_EE hQ) (res_EE hu)
      (res_EE hv)).congr (ae_of_all _ fun p => ?_)
  show nW a r w p.1 p.2 * _ = nW a r w p.1 p.2 * _
  by_cases h0 : nW a r w p.1 p.2 = 0
  · rw [h0, zero_mul, zero_mul]
  · have hs := hK.supp _ _ h0
    have q0 : res01 (nrm a r P) (yy (σ 0) p) = nrm a r P (yy (σ 0) p) := res01_of _ (hs _)
    have q1 : res01 (nrm a r Q) (yy (σ 1) p) = nrm a r Q (yy (σ 1) p) := res01_of _ (hs _)
    have q2 : res01 (nrm a r u) (yy (σ 2) p) = nrm a r u (yy (σ 2) p) := res01_of _ (hs _)
    have q3 : res01 (nrm a r v) (yy (σ 3) p) = nrm a r v (yy (σ 3) p) := res01_of _ (hs _)
    rw [q0, q1, q2, q3]

theorem FF_eq (hr : 0 < r) (hw : Admissible a r D₀ w) (σ : Equiv.Perm (Fin 4)) (hP : L2 a r P)
    (hQ : L2 a r Q) (hu : L2 a r u) (hv : L2 a r v) :
    FF r w σ P Q u v = Fm (σ 0) (σ 1) (σ 2) (σ 3) (nW a r w) (nrm a r P) (nrm a r Q) (nrm a r u)
      (nrm a r v) := by
  have z0 : Zs σ P Q u v (σ 0) = P := Zs_apply σ P Q u v 0
  have z1 : Zs σ P Q u v (σ 1) = Q := Zs_apply σ P Q u v 1
  have z2 : Zs σ P Q u v (σ 2) = u := Zs_apply σ P Q u v 2
  have z3 : Zs σ P Q u v (σ 3) = v := Zs_apply σ P Q u v 3
  have hi := form_int hr hw σ hP hQ hu hv
  have h1 : Integrable (Gf (σ 0) (σ 1) (σ 2) (σ 3) (nW a r w) (nrm a r (Zs σ P Q u v (σ 0)))
      (nrm a r (Zs σ P Q u v (σ 1))) (nrm a r (Zs σ P Q u v (σ 2)))
        (nrm a r (Zs σ P Q u v (σ 3)))) := by
    rw [z0, z1, z2, z3]
    exact hi
  have h2 := HI_eq_Fm σ (fun j => nrm a r (Zs σ P Q u v j)) h1
  unfold FF
  rw [HI_nrm (a := a) hr]
  refine h2.trans ?_
  show Fm (σ 0) (σ 1) (σ 2) (σ 3) (nW a r w) (nrm a r (Zs σ P Q u v (σ 0)))
    (nrm a r (Zs σ P Q u v (σ 1))) (nrm a r (Zs σ P Q u v (σ 2)))
      (nrm a r (Zs σ P Q u v (σ 3))) = _
  rw [z0, z1, z2, z3]

theorem FF_sub_left (hr : 0 < r) (hw : Admissible a r D₀ w) (σ : Equiv.Perm (Fin 4))
    (hP : L2 a r P) (hP' : L2 a r P') (hQ : L2 a r Q) (hu : L2 a r u) (hv : L2 a r v) :
    FF r w σ (fun y => P y - P' y) Q u v = FF r w σ P Q u v - FF r w σ P' Q u v := by
  rw [FF_eq hr hw σ (hP.sub hP') hQ hu hv, FF_eq hr hw σ hP hQ hu hv, FF_eq hr hw σ hP' hQ hu hv]
  unfold Fm
  rw [← integral_sub (form_int hr hw σ hP hQ hu hv) (form_int hr hw σ hP' hQ hu hv)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  show nW a r w p.1 p.2 * ((nrm a r P (yy (σ 0) p) - nrm a r P' (yy (σ 0) p)) *
      nrm a r Q (yy (σ 1) p) * nrm a r u (yy (σ 2) p) * nrm a r v (yy (σ 3) p)) =
    nW a r w p.1 p.2 * (nrm a r P (yy (σ 0) p) * nrm a r Q (yy (σ 1) p) *
      nrm a r u (yy (σ 2) p) * nrm a r v (yy (σ 3) p)) -
    nW a r w p.1 p.2 * (nrm a r P' (yy (σ 0) p) * nrm a r Q (yy (σ 1) p) *
      nrm a r u (yy (σ 2) p) * nrm a r v (yy (σ 3) p))
  ring

/-- Exchange of the first two slots. -/
def sw (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) := (Equiv.swap (0 : Fin 4) 1).trans σ

theorem FF_swap (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (P Q u v : ℝ → ℂ) :
    FF r w σ P Q u v = FF r w (sw σ) Q P u v := by
  have e0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have e1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have e2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have e3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  have hinv : ∀ k : Fin 4, Equiv.swap (0 : Fin 4) 1 (Equiv.swap (0 : Fin 4) 1 k) = k := by decide
  have hk : ∀ k : Fin 4, ![P, Q, u, v] k = ![Q, P, u, v] (Equiv.swap (0 : Fin 4) 1 k) := by
    intro k
    match k with
    | 0 => rw [e0]; rfl
    | 1 => rw [e1]; rfl
    | 2 => rw [e2]; rfl
    | 3 => rw [e3]; rfl
  have h : Zs σ P Q u v = Zs (sw σ) Q P u v := by
    funext j
    obtain ⟨k, rfl⟩ := σ.surjective j
    have h1 : sw σ (Equiv.swap (0 : Fin 4) 1 k) = σ k := congrArg σ (hinv k)
    have h2 := Zs_apply (sw σ) Q P u v (Equiv.swap (0 : Fin 4) 1 k)
    rw [h1] at h2
    rw [Zs_apply, h2]
    exact hk k
  unfold FF
  rw [h]

theorem FF_sub_right (hr : 0 < r) (hw : Admissible a r D₀ w) (σ : Equiv.Perm (Fin 4))
    (hP : L2 a r P) (hQ : L2 a r Q) (hQ' : L2 a r Q') (hu : L2 a r u) (hv : L2 a r v) :
    FF r w σ P (fun y => Q y - Q' y) u v = FF r w σ P Q u v - FF r w σ P Q' u v := by
  rw [FF_swap r w σ P (fun y => Q y - Q' y), FF_swap r w σ P Q, FF_swap r w σ P Q']
  exact FF_sub_left hr hw (sw σ) hQ hQ' hP hu hv

theorem FF_prod (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (P Q u v : ℝ → ℂ) :
    FF r w σ P Q u v = (((r ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, w x t *
      (P (x + ((σ 0 : ℕ) : ℝ) * t) * Q (x + ((σ 1 : ℕ) : ℝ) * t) * u (x + ((σ 2 : ℕ) : ℝ) * t) *
        v (x + ((σ 3 : ℕ) : ℝ) * t)) := by
  unfold FF LocalForm.HI
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
  show w x t * ∏ j : Fin 4, Zs σ P Q u v j (x + ((j : ℕ) : ℝ) * t) = w x t * _
  congr 1
  have z0 : Zs σ P Q u v (σ 0) = P := Zs_apply σ P Q u v 0
  have z1 : Zs σ P Q u v (σ 1) = Q := Zs_apply σ P Q u v 1
  have z2 : Zs σ P Q u v (σ 2) = u := Zs_apply σ P Q u v 2
  have z3 : Zs σ P Q u v (σ 3) = v := Zs_apply σ P Q u v 3
  have h := (Equiv.prod_comp σ fun j : Fin 4 => Zs σ P Q u v j (x + ((j : ℕ) : ℝ) * t)).symm
  refine h.trans ?_
  rw [Fin.prod_univ_four]
  show Zs σ P Q u v (σ 0) (x + ((σ 0 : ℕ) : ℝ) * t) * Zs σ P Q u v (σ 1) (x + ((σ 1 : ℕ) : ℝ) * t) *
    Zs σ P Q u v (σ 2) (x + ((σ 2 : ℕ) : ℝ) * t) * Zs σ P Q u v (σ 3) (x + ((σ 3 : ℕ) : ℝ) * t) = _
  rw [z0, z1, z2, z3]

theorem FF_mul_right (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (P Q u v : ℝ → ℂ) (s : ℂ) :
    FF r w σ P (fun y => s * Q y) u v = s * FF r w σ P Q u v := by
  rw [FF_prod, FF_prod, mul_left_comm]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun x => ?_)
  show ∫ t, _ = s * ∫ t, _
  rw [← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun t => ?_)
  show w x t * (P (x + ((σ 0 : ℕ) : ℝ) * t) * (s * Q (x + ((σ 1 : ℕ) : ℝ) * t)) *
      u (x + ((σ 2 : ℕ) : ℝ) * t) * v (x + ((σ 3 : ℕ) : ℝ) * t)) =
    s * (w x t * (P (x + ((σ 0 : ℕ) : ℝ) * t) * Q (x + ((σ 1 : ℕ) : ℝ) * t) *
      u (x + ((σ 2 : ℕ) : ℝ) * t) * v (x + ((σ 3 : ℕ) : ℝ) * t)))
  ring

theorem FF_zero_left (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (Q u v : ℝ → ℂ) :
    FF r w σ (fun _ => 0) Q u v = 0 := by
  rw [FF_prod]
  have h : ∀ x : ℝ, ∫ t : ℝ, w x t * ((0 : ℂ) * Q (x + ((σ 1 : ℕ) : ℝ) * t) *
      u (x + ((σ 2 : ℕ) : ℝ) * t) * v (x + ((σ 3 : ℕ) : ℝ) * t)) = 0 := by
    intro x
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    show w x t * ((0 : ℂ) * _ * _ * _) = 0
    rw [zero_mul, zero_mul, zero_mul, mul_zero]
  rw [integral_eq_zero_of_ae (ae_of_all _ h), mul_zero]

end Form

/-! ### Small residuals against inputs of larger size -/

/-- A cell, an admissible kernel and two normalized opponents. -/
structure Opp (a r D₀ : ℝ) (w : ℝ → ℝ → ℂ) (u v : ℝ → ℂ) : Prop where
  hr : 0 < r
  hw : Admissible a r D₀ w
  mu : Measurable u
  mv : Measurable v
  nu : eLpNorm (nrm a r u) 2 ν0 ≤ 1
  nv : eLpNorm (nrm a r v) 2 ν0 ≤ 1

theorem Opp.lu {a r D₀ : ℝ} {w : ℝ → ℝ → ℂ} {u v : ℝ → ℂ} (h : Opp a r D₀ w u v) : L2 a r u :=
  L2.of_le h.mu h.nu

theorem Opp.lv {a r D₀ : ℝ} {w : ℝ → ℝ → ℂ} {u v : ℝ → ℂ} (h : Opp a r D₀ w u v) : L2 a r v :=
  L2.of_le h.mv h.nv

section Compare

variable {a r q D₀ : ℝ} {w : ℝ → ℝ → ℂ} {u v : ℝ → ℂ}

/-- A residual with `d(R) ≤ ε`, against an input of normalized `L^q` norm at most `M`. -/
theorem small_mul (hO : Opp a r D₀ w u v) {ε M : ℝ} {R X : ℝ → ℂ} (hR : Small a r q D₀ ε R)
    (mR : Measurable R) (mX : Measurable X) (hM : 0 < M)
    (hX : eLpNorm (nrm a r X) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal M)
    (σ : Equiv.Perm (Fin 4)) : ‖FF r w σ R X u v‖ ≤ ε * M := by
  set s : ℂ := ((M⁻¹ : ℝ) : ℂ) with hs
  set X' : ℝ → ℂ := fun y => s * X y with hX'
  have mX' : Measurable X' := measurable_const.mul mX
  have hsn : ‖s‖ₑ = ENNReal.ofReal M⁻¹ := by
    rw [← ofReal_norm, hs, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hM).le]
  have hq1 : eLpNorm (nrm a r X') (ENNReal.ofReal q) ν0 ≤ 1 := by
    have e : nrm a r X' = s • nrm a r X := rfl
    rw [e, eLpNorm_const_smul, hsn]
    refine (mul_le_mul_right hX _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_pos.2 hM).le, inv_mul_cancel₀ hM.ne', ENNReal.ofReal_one]
  have mz : ∀ j, Measurable (Zs σ R X' u v j) := by
    intro j
    obtain ⟨k, rfl⟩ := σ.surjective j
    rw [Zs_apply]
    match k with
    | 0 => exact mR
    | 1 => exact mX'
    | 2 => exact hO.mu
    | 3 => exact hO.mv
  have z0 : Zs σ R X' u v (σ 0) = R := Zs_apply σ R X' u v 0
  have z1 : Zs σ R X' u v (σ 1) = X' := Zs_apply σ R X' u v 1
  have z2 : Zs σ R X' u v (σ 2) = u := Zs_apply σ R X' u v 2
  have z3 : Zs σ R X' u v (σ 3) = v := Zs_apply σ R X' u v 3
  have h1 := hR w hO.hw σ (Zs σ R X' u v) mz z0 (by rw [z1]; exact hq1) (by rw [z2]; exact hO.nu)
    (by rw [z3]; exact hO.nv)
  have h2 : FF r w σ R X' u v = s * FF r w σ R X u v := FF_mul_right r w σ R X u v s
  have h3 : ‖s‖ * ‖FF r w σ R X u v‖ ≤ ε := by
    rw [← norm_mul, ← h2]
    exact h1
  rw [hs, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hM).le] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hM.le
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at h4
  linarith [mul_comm ε M]

/-- `P` approximates the actual input `F`: the residual is `ε`-small, `P` has normalized `L²` norm at
most one and `L^q` norm at most `M`. -/
structure IsApp (a r q D₀ : ℝ) (F P : ℝ → ℂ) (ε M : ℝ) : Prop where
  meas : Measurable P
  two : eLpNorm (nrm a r P) 2 ν0 ≤ 1
  bd : eLpNorm (nrm a r P) (ENNReal.ofReal q) ν0 ≤ ENNReal.ofReal M
  one : 1 ≤ M
  small : Small a r q D₀ ε fun y => F y - P y

/-- An actual input: measurable with normalized `L^q` norm at most one. -/
structure Act (a r q : ℝ) (F : ℝ → ℂ) : Prop where
  meas : Measurable F
  nq : eLpNorm (nrm a r F) (ENNReal.ofReal q) ν0 ≤ 1

theorem Act.two (hq : 2 < q) {F : ℝ → ℂ} (h : Act a r q F) : eLpNorm (nrm a r F) 2 ν0 ≤ 1 :=
  two_of_q hq h.nq

/-- The input approximates itself, with no error. -/
theorem Act.self (hq : 2 < q) {F : ℝ → ℂ} (h : Act a r q F) : IsApp a r q D₀ F F 0 1 where
  meas := h.meas
  two := h.two hq
  bd := by
    rw [ENNReal.ofReal_one]
    exact h.nq
  one := le_rfl
  small := by
    intro w' _ σ z _ hz _ _ _
    have e : LocalForm.HI r w' z = 0 := by
      unfold LocalForm.HI
      have h0 : ∀ x : ℝ, ∫ t : ℝ, w' x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) = 0 := by
        intro x
        refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
        show w' x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) = 0
        rw [Finset.prod_eq_zero (Finset.mem_univ (σ 0)) ?_, mul_zero]
        rw [hz]
        exact sub_self _
      rw [integral_eq_zero_of_ae (ae_of_all _ h0), mul_zero]
    rw [e, norm_zero]

/-- **The comparison.**  First the second projection is replaced, tested against the first one, and
then the first, tested against the actual input. -/
theorem cmp (hq : 2 < q) (hO : Opp a r D₀ w u v) {F G P Q : ℝ → ℂ} {ε₁ ε₂ M₁ M₂ : ℝ}
    (aF : Act a r q F) (aG : Act a r q G) (hP : IsApp a r q D₀ F P ε₁ M₁)
    (hQ : IsApp a r q D₀ G Q ε₂ M₂) (σ : Equiv.Perm (Fin 4)) :
    ‖FF r w σ P Q u v - FF r w σ F G u v‖ ≤ ε₁ + ε₂ * M₁ := by
  have lF := L2.of_le aF.meas (aF.two hq)
  have lG := L2.of_le aG.meas (aG.two hq)
  have lP := L2.of_le hP.meas hP.two
  have lQ := L2.of_le hQ.meas hQ.two
  have h1 := FF_sub_right hO.hr hO.hw σ lP lG lQ hO.lu hO.lv
  have h2 := FF_sub_left hO.hr hO.hw σ lF lP lG hO.lu hO.lv
  have h3 : ‖FF r w σ P (fun y => G y - Q y) u v‖ ≤ ε₂ * M₁ := by
    rw [FF_swap]
    exact small_mul hO hQ.small (aG.meas.sub hQ.meas) hP.meas (by linarith [hP.one]) hP.bd _
  have h4 : ‖FF r w σ (fun y => F y - P y) G u v‖ ≤ ε₁ * 1 :=
    small_mul hO hP.small (aF.meas.sub hP.meas) aG.meas one_pos (by
      rw [ENNReal.ofReal_one]
      exact aG.nq) _
  have e : FF r w σ P Q u v - FF r w σ F G u v =
      -(FF r w σ (fun y => F y - P y) G u v + FF r w σ P (fun y => G y - Q y) u v) := by
    rw [h1, h2]
    ring
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The comparison in the other order. -/
theorem cmp' (hq : 2 < q) (hO : Opp a r D₀ w u v) {F G P Q : ℝ → ℂ} {ε₁ ε₂ M₁ M₂ : ℝ}
    (aF : Act a r q F) (aG : Act a r q G) (hP : IsApp a r q D₀ F P ε₁ M₁)
    (hQ : IsApp a r q D₀ G Q ε₂ M₂) (σ : Equiv.Perm (Fin 4)) :
    ‖FF r w σ P Q u v - FF r w σ F G u v‖ ≤ ε₂ + ε₁ * M₂ := by
  rw [FF_swap r w σ P Q, FF_swap r w σ F G]
  exact cmp hq hO aG aF hQ hP (sw σ)

end Compare

/-! ### The staggered accuracies -/

/-- `k_m = K^(A^m)`, so that `k_{m+1} = k_m^A`. -/
def kk (K : ℝ) (A m : ℕ) : ℝ := K ^ A ^ m

theorem kk_succ (K : ℝ) (A m : ℕ) : kk K A (m + 1) = kk K A m ^ A := by
  unfold kk
  rw [pow_succ, pow_mul]

theorem kk_ge {K : ℝ} (hK : 1 ≤ K) {A : ℕ} (hA : 1 ≤ A) (m : ℕ) : K ≤ kk K A m := by
  unfold kk
  calc K = K ^ 1 := (pow_one K).symm
    _ ≤ K ^ A ^ m := pow_le_pow_right₀ hK (Nat.one_le_pow _ _ hA)

theorem kk_mono {K : ℝ} (hK : 1 ≤ K) {A : ℕ} (hA : 1 ≤ A) {m n : ℕ} (h : m ≤ n) :
    kk K A m ≤ kk K A n :=
  pow_le_pow_right₀ hK (Nat.pow_le_pow_right hA h)

/-- **The stagger.**  With `A = C + 1` the next accuracy defeats the supremum bound `exp(k_m^C)`. -/
theorem stagger {K : ℝ} (hK : 2 ≤ K) {C : ℕ} (hC : 1 ≤ C) {l h : ℕ} (hlh : l < h) :
    Real.exp (-kk K (C + 1) h) * Real.exp (kk K (C + 1) l ^ C) ≤ Real.exp (-kk K (C + 1) l) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : kk K (C + 1) (l + 1) ≤ kk K (C + 1) h :=
    kk_mono (by linarith) (Nat.succ_le_succ (Nat.zero_le C)) hlh
  rw [kk_succ] at h1
  set x := kk K (C + 1) l with hx
  have hx2 : 2 ≤ x := hK.trans (kk_ge (by linarith) (Nat.succ_le_succ (Nat.zero_le C)) l)
  have h2 : x ≤ x ^ C := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ C := pow_le_pow_right₀ (by linarith) hC
  have h3 : 2 * x ^ C ≤ x ^ (C + 1) := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hx2 (by positivity)
  linarith

/-! ### Approximants with a level -/

/-- The slot updated at level `m`. -/
def slotOf (m : ℕ) : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩

theorem slotOf_ne {m n : ℕ} (h1 : m < n) (h2 : n < m + 4) : slotOf m ≠ slotOf n := by
  intro h
  have h3 : m % 4 = n % 4 := congrArg Fin.val h
  omega

theorem slotOf_sub {m : ℕ} (h : 4 ≤ m) : slotOf (m - 4) = slotOf m :=
  Fin.ext (by
    show (m - 4) % 4 = m % 4
    omega)

/-- On one cell: four actual inputs and the projections of all levels `m ≥ 1`, updated cyclically,
with accuracies `e^{-k_m}` and supremum bounds `exp(k_m^C)`, `k_{m+1} = k_m^{C+1}`. -/
structure Levels (a r q D₀ K : ℝ) (C : ℕ) (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) : Prop where
  hq : 2 < q
  hK : 2 ≤ K
  hC : 1 ≤ C
  act : ∀ e, Act a r q (F e)
  app : ∀ m, 1 ≤ m → IsApp a r q D₀ (F (slotOf m)) (G m) (Real.exp (-kk K (C + 1) m))
    (Real.exp (kk K (C + 1) m ^ C))

section Levels

variable {a r q D₀ K : ℝ} {C : ℕ} {F : Fin 4 → ℝ → ℂ} {G : ℕ → ℝ → ℂ} {w : ℝ → ℝ → ℂ}
  {u v : ℝ → ℂ}

/-- `P` is the projection of level `h` in position `e`, or the actual input. -/
def LevP (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) (e : Fin 4) (P : ℝ → ℂ) : Option ℕ → Prop
  | none => P = F e
  | some h => 1 ≤ h ∧ slotOf h = e ∧ P = G h

theorem LevP.slot {e : Fin 4} {P : ℝ → ℂ} {h : ℕ} (hP : LevP F G e P (some h)) : slotOf h = e :=
  (show 1 ≤ h ∧ slotOf h = e ∧ P = G h from hP).2.1

theorem LevP.app {e : Fin 4} {P : ℝ → ℂ} {h : ℕ} (hL : Levels a r q D₀ K C F G)
    (hP : LevP F G e P (some h)) : IsApp a r q D₀ (F e) P (Real.exp (-kk K (C + 1) h))
      (Real.exp (kk K (C + 1) h ^ C)) := by
  obtain ⟨h1, rfl, rfl⟩ := hP
  exact hL.app h h1

theorem LevP.l2 {e : Fin 4} {P : ℝ → ℂ} : ∀ {x : Option ℕ}, Levels a r q D₀ K C F G →
    LevP F G e P x → L2 a r P
  | none, hL, hP => by
      have hP' : P = F e := hP
      rw [hP']
      exact L2.of_le (hL.act e).meas ((hL.act e).two hL.hq)
  | some _, hL, hP => L2.of_le (hP.app hL).meas (hP.app hL).two

/-- All levels occurring are at least `m`. -/
def From (m : ℕ) (x : Option ℕ) : Prop := ∀ h, x = some h → m ≤ h

theorem eps_mono (hL : Levels a r q D₀ K C F G) {m h : ℕ} (hm : m ≤ h) :
    Real.exp (-kk K (C + 1) h) ≤ Real.exp (-kk K (C + 1) m) :=
  Real.exp_le_exp.2 (neg_le_neg (kk_mono (by linarith [hL.hK]) (Nat.succ_le_succ (Nat.zero_le C)) hm))

/-- Two approximants in distinct positions, compared with the actual inputs. -/
theorem cmp_lev (hL : Levels a r q D₀ K C F G) (hO : Opp a r D₀ w u v) {e e' : Fin 4}
    (hne : e ≠ e') {P Q : ℝ → ℂ} {x y : Option ℕ} (hP : LevP F G e P x) (hQ : LevP F G e' Q y)
    {m : ℕ} (hx : From m x) (hy : From m y) (σ : Equiv.Perm (Fin 4)) :
    ‖FF r w σ P Q u v - FF r w σ (F e) (F e') u v‖ ≤ 2 * Real.exp (-kk K (C + 1) m) := by
  have hpos := Real.exp_pos (-kk K (C + 1) m)
  cases x with
  | none =>
    have hP' : P = F e := hP
    cases y with
    | none =>
      have hQ' : Q = F e' := hQ
      rw [hP', hQ', sub_self, norm_zero]
      linarith
    | some h' =>
      have h1 := cmp' hL.hq hO (hL.act e) (hL.act e') ((hL.act e).self hL.hq) (hQ.app hL) σ
      rw [hP']
      rw [zero_mul, add_zero] at h1
      linarith [eps_mono hL (hy h' rfl)]
  | some h =>
    cases y with
    | none =>
      have hQ' : Q = F e' := hQ
      have h1 := cmp hL.hq hO (hL.act e) (hL.act e') (hP.app hL) ((hL.act e').self hL.hq) σ
      rw [hQ']
      rw [zero_mul, add_zero] at h1
      linarith [eps_mono hL (hx h rfl)]
    | some h' =>
      have hhh : h ≠ h' := fun e1 => hne (by rw [← hP.slot, ← hQ.slot, e1])
      rcases lt_or_gt_of_ne hhh with h1 | h1
      · have h2 := cmp hL.hq hO (hL.act e) (hL.act e') (hP.app hL) (hQ.app hL) σ
        linarith [stagger hL.hK hL.hC h1, eps_mono hL (hx h rfl)]
      · have h2 := cmp' hL.hq hO (hL.act e) (hL.act e') (hP.app hL) (hQ.app hL) σ
        linarith [stagger hL.hK hL.hC h1, eps_mono hL (hy h' rfl)]

/-- A difference of two approximants of the same input, both of level at least `m`. -/
def Late (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) (m : ℕ) (e : Fin 4) (X : ℝ → ℂ) : Prop :=
  ∃ (A B : ℝ → ℂ) (x y : Option ℕ), X = (fun s => A s - B s) ∧ LevP F G e A x ∧ LevP F G e B y ∧
    From m x ∧ From m y

theorem Late.mono {m m' : ℕ} (h : m' ≤ m) {e : Fin 4} {X : ℝ → ℂ} (hX : Late F G m e X) :
    Late F G m' e X := by
  obtain ⟨A, B, x, y, h1, h2, h3, h4, h5⟩ := hX
  exact ⟨A, B, x, y, h1, h2, h3, fun k hk => h.trans (h4 k hk), fun k hk => h.trans (h5 k hk)⟩

theorem Late.l2 (hL : Levels a r q D₀ K C F G) {m : ℕ} {e : Fin 4} {X : ℝ → ℂ}
    (hX : Late F G m e X) : L2 a r X := by
  obtain ⟨A, B, x, y, rfl, h2, h3, _, _⟩ := hX
  exact (h2.l2 hL).sub (h3.l2 hL)

/-- **Two late arguments**: the actual inputs cancel. -/
theorem late_late (hL : Levels a r q D₀ K C F G) (hO : Opp a r D₀ w u v) {e e' : Fin 4}
    (hne : e ≠ e') {m : ℕ} {X Y : ℝ → ℂ} (hX : Late F G m e X) (hY : Late F G m e' Y)
    (σ : Equiv.Perm (Fin 4)) : ‖FF r w σ X Y u v‖ ≤ 8 * Real.exp (-kk K (C + 1) m) := by
  have lY := hY.l2 hL
  obtain ⟨A, B, x, y, rfl, hA, hB, hx, hy⟩ := hX
  obtain ⟨A', B', x', y', rfl, hA', hB', hx', hy'⟩ := hY
  rw [FF_sub_left hO.hr hO.hw σ (hA.l2 hL) (hB.l2 hL) lY hO.lu hO.lv,
    FF_sub_right hO.hr hO.hw σ (hA.l2 hL) (hA'.l2 hL) (hB'.l2 hL) hO.lu hO.lv,
    FF_sub_right hO.hr hO.hw σ (hB.l2 hL) (hA'.l2 hL) (hB'.l2 hL) hO.lu hO.lv]
  have c1 := cmp_lev hL hO hne hA hA' hx hx' σ
  have c2 := cmp_lev hL hO hne hA hB' hx hy' σ
  have c3 := cmp_lev hL hO hne hB hA' hy hx' σ
  have c4 := cmp_lev hL hO hne hB hB' hy hy' σ
  set T := FF r w σ (F e) (F e') u v with hT
  have e1 : FF r w σ A A' u v - FF r w σ A B' u v - (FF r w σ B A' u v - FF r w σ B B' u v) =
      ((FF r w σ A A' u v - T) - (FF r w σ A B' u v - T)) -
        ((FF r w σ B A' u v - T) - (FF r w σ B B' u v - T)) := by ring
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  have d1 := norm_sub_le (FF r w σ A A' u v - T) (FF r w σ A B' u v - T)
  have d2 := norm_sub_le (FF r w σ B A' u v - T) (FF r w σ B B' u v - T)
  linarith

/-- One approximant of level at least `m + 1` against a projection of level `h ≤ m`. -/
theorem early_one (hL : Levels a r q D₀ K C F G) (hO : Opp a r D₀ w u v) {e e' : Fin 4}
    {P B : ℝ → ℂ} {h m : ℕ} (hP : LevP F G e P (some h)) (hhm : h ≤ m) {y : Option ℕ}
    (hB : LevP F G e' B y) (hy : From (m + 1) y) (σ : Equiv.Perm (Fin 4)) :
    ‖FF r w σ P (F e') u v - FF r w σ P B u v‖ ≤ Real.exp (-kk K (C + 1) m) := by
  have lP := hP.l2 hL
  have lF : L2 a r (F e') := L2.of_le (hL.act e').meas ((hL.act e').two hL.hq)
  cases y with
  | none =>
    have hB' : B = F e' := hB
    rw [hB', sub_self, norm_zero]
    exact (Real.exp_pos _).le
  | some n =>
    rw [← FF_sub_right hO.hr hO.hw σ lP lF (hB.l2 hL) hO.lu hO.lv, FF_swap]
    have aB := hB.app hL
    have aP := hP.app hL
    have h1 := small_mul hO aB.small ((hL.act e').meas.sub aB.meas) aP.meas (Real.exp_pos _) aP.bd
      (sw σ)
    refine h1.trans ?_
    have hn : m < n := hy n rfl
    have hkk : kk K (C + 1) h ^ C ≤ kk K (C + 1) m ^ C :=
      pow_le_pow_left₀ (by
        have := kk_ge (K := K) (by linarith [hL.hK]) (Nat.succ_le_succ (Nat.zero_le C)) h
        linarith [hL.hK])
        (kk_mono (by linarith [hL.hK]) (Nat.succ_le_succ (Nat.zero_le C)) hhm) C
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hkk) (Real.exp_pos _).le).trans
      (stagger hL.hK hL.hC hn)

/-- **An early projection against a late argument.** -/
theorem early_late (hL : Levels a r q D₀ K C F G) (hO : Opp a r D₀ w u v) {e e' : Fin 4}
    {P Y : ℝ → ℂ} {h m : ℕ} (hP : LevP F G e P (some h)) (hhm : h ≤ m)
    (hY : Late F G (m + 1) e' Y) (σ : Equiv.Perm (Fin 4)) :
    ‖FF r w σ P Y u v‖ ≤ 2 * Real.exp (-kk K (C + 1) m) := by
  obtain ⟨A, B, x, y, rfl, hA, hB, hx, hy⟩ := hY
  rw [FF_sub_right hO.hr hO.hw σ (hP.l2 hL) (hA.l2 hL) (hB.l2 hL) hO.lu hO.lv]
  have h1 := early_one hL hO hP hhm hA hx σ
  have h2 := early_one hL hO hP hhm hB hy σ
  have e1 : FF r w σ P A u v - FF r w σ P B u v =
      (FF r w σ P (F e') u v - FF r w σ P B u v) - (FF r w σ P (F e') u v - FF r w σ P A u v) := by
    ring
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-! ### The arguments of the expansion -/

/-- The projection of level `m`, zero if there is none. -/
def gz (G : ℕ → ℝ → ℂ) (m : ℕ) : ℝ → ℂ := if 1 ≤ m then G m else fun _ => 0

/-- The increment `g_m - g_{m-4}`. -/
def inc (G : ℕ → ℝ → ℂ) (m : ℕ) : ℝ → ℂ := fun s => gz G m s - gz G (m - 4) s

/-- The residual `F_e - g_m` in the position updated at level `m`. -/
def rsd (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) (m : ℕ) : ℝ → ℂ := fun s => F (slotOf m) s - gz G m s

theorem gz_lev {m : ℕ} (h : 1 ≤ m) : LevP F G (slotOf m) (gz G m) (some m) :=
  ⟨h, rfl, if_pos h⟩

theorem inc_late {m : ℕ} (h : 5 ≤ m) : Late F G (m - 4) (slotOf m) (inc G m) := by
  refine ⟨gz G m, gz G (m - 4), some m, some (m - 4), rfl, gz_lev (by omega), ?_, ?_, ?_⟩
  · have h1 := gz_lev (F := F) (G := G) (m := m - 4) (by omega)
    rwa [slotOf_sub (by omega)] at h1
  · intro k hk
    obtain rfl := Option.some.inj hk
    omega
  · intro k hk
    exact (Option.some.inj hk).le

theorem rsd_late {m : ℕ} (h : 1 ≤ m) : Late F G m (slotOf m) (rsd F G m) :=
  ⟨F (slotOf m), gz G m, none, some m, rfl, rfl, gz_lev h, fun _ hk => (nomatch hk),
    fun _ hk => (Option.some.inj hk).le⟩

/-- The increment of level `s < t` against an argument of level at least `t - 4`, for `t ≥ 12`. -/
theorem inc_pair (hL : Levels a r q D₀ K C F G) (hO : Opp a r D₀ w u v) {s t : ℕ} (hs : 1 ≤ s)
    (hst : s < t) (ht : 12 ≤ t) (hne : slotOf s ≠ slotOf t) {e' : Fin 4} (hne' : slotOf s ≠ e')
    {Y : ℝ → ℂ} (hY : Late F G (t - 4) e' Y) (σ : Equiv.Perm (Fin 4)) :
    ‖FF r w σ (inc G s) Y u v‖ ≤ 8 * Real.exp (-kk K (C + 1) (t - 7)) := by
  by_cases h : s < t - 4
  · -- the early projections, one at a time
    have hm : t - 4 = (t - 5) + 1 := by omega
    rw [hm] at hY
    have lY := hY.l2 hL
    have h5 : Real.exp (-kk K (C + 1) (t - 5)) ≤ Real.exp (-kk K (C + 1) (t - 7)) :=
      eps_mono hL (by omega)
    have hpos := Real.exp_pos (-kk K (C + 1) (t - 7))
    have l1 : L2 a r (gz G s) := (gz_lev (F := F) hs).l2 hL
    have b1 := early_late hL hO (gz_lev (F := F) hs) (by omega : s ≤ t - 5) hY σ
    by_cases h4 : 1 ≤ s - 4
    · have l2 : L2 a r (gz G (s - 4)) := (gz_lev (F := F) h4).l2 hL
      have b2 := early_late hL hO (gz_lev (F := F) h4) (by omega : s - 4 ≤ t - 5) hY σ
      have e1 := FF_sub_left hO.hr hO.hw σ l1 l2 lY hO.lu hO.lv
      show ‖FF r w σ (fun y => gz G s y - gz G (s - 4) y) Y u v‖ ≤ _
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      linarith
    · have e2 : inc G s = gz G s := by
        funext y
        have e3 : gz G (s - 4) = fun _ => 0 := if_neg h4
        show gz G s y - gz G (s - 4) y = gz G s y
        rw [e3, sub_zero]
      rw [e2]
      linarith
  · -- `s ≥ t - 3`, since `s = t - 4` has the slot of `t`
    have hs3 : t - 3 ≤ s := by
      by_contra hc
      have h1 : s = t - 4 := by omega
      exact hne (by rw [h1]; exact slotOf_sub (by omega))
    have hX : Late F G (t - 7) (slotOf s) (inc G s) :=
      (inc_late (by omega : 5 ≤ s)).mono (by omega)
    exact late_late hL hO hne' hX (hY.mono (by omega)) σ

/-- The final comparison of accuracies: `k_{t-7} = k_t^{1/A^7}`. -/
theorem final_rate {K : ℝ} (hK : 9 ≤ K) {A : ℕ} (hA : 1 ≤ A) {t : ℕ} (ht : 7 ≤ t) :
    8 * Real.exp (-kk K A (t - 7)) ≤ Real.exp (-(2 * kk K A t ^ (1 / (2 * (A : ℝ) ^ 7)))) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  set x := kk K A (t - 7) with hx
  have hx9 : 9 ≤ x := hK.trans (kk_ge (by linarith) hA _)
  have hx0 : 0 ≤ x := by linarith
  have e1 : kk K A t = x ^ (A ^ 7) := by
    rw [hx]
    unfold kk
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel ht]
  have e2 : kk K A t ^ (1 / (2 * (A : ℝ) ^ 7)) = Real.sqrt x := by
    have e3 : ((A ^ 7 : ℕ) : ℝ) * (1 / (2 * (A : ℝ) ^ 7)) = 1 / 2 := by
      push_cast
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [e1, ← Real.rpow_natCast x (A ^ 7), ← Real.rpow_mul hx0, e3, Real.sqrt_eq_rpow]
  rw [e2]
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    norm_num at h
    linarith
  have hs3 : 3 ≤ Real.sqrt x := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx9
  have hsq := Real.sq_sqrt hx0
  have hprod := mul_nonneg (sub_nonneg.2 hs3) (add_nonneg (Real.sqrt_nonneg x) zero_le_one)
  calc 8 * Real.exp (-x) ≤ Real.exp 3 * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
    _ = Real.exp (3 + -x) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [hprod, hsq])

/-- The arguments of the tuple other than the earliest increment: the increment of level `t`, or the
residual after the last update before `t` in one of the other three positions. -/
def TArg (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) (t : ℕ) (e : Fin 4) (Y : ℝ → ℂ) : Prop :=
  (e = slotOf t ∧ Y = inc G t) ∨
    ∃ s, t - 3 ≤ s ∧ s < t ∧ e = slotOf s ∧ Y = rsd F G s

theorem TArg.late {t : ℕ} (ht : 12 ≤ t) {e : Fin 4} {Y : ℝ → ℂ} (h : TArg F G t e Y) :
    Late F G (t - 4) e Y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨s, h1, _, rfl, rfl⟩
  · exact inc_late (by omega)
  · exact (rsd_late (by omega)).mono (by omega)

/-- **Lemma 5.5, the pair estimates.**  Let `t ≥ 12` and `s < t` be the two earliest increment levels,
in distinct positions.  Then any two of the four arguments, in distinct positions, have form norm at
most `exp(-2 k_t^θ)` against two normalized `L²` inputs, where `θ = 1/(2 (C+1)^7)`. -/
theorem lemma_5_5_pairs (hL : Levels a r q D₀ K C F G) (hK9 : 9 ≤ K) (hO : Opp a r D₀ w u v)
    {s t : ℕ} (hs : 1 ≤ s) (hst : s < t) (ht : 12 ≤ t) (hne : slotOf s ≠ slotOf t)
    (σ : Equiv.Perm (Fin 4)) :
    (∀ e Y, TArg F G t e Y → slotOf s ≠ e → ‖FF r w σ (inc G s) Y u v‖ ≤
      Real.exp (-(2 * kk K (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7))))) ∧
    ∀ e e' Y Y', TArg F G t e Y → TArg F G t e' Y' → e ≠ e' → ‖FF r w σ Y Y' u v‖ ≤
      Real.exp (-(2 * kk K (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))) := by
  have hrate := final_rate (A := C + 1) hK9 (Nat.succ_le_succ (Nat.zero_le C)) (by omega : 7 ≤ t)
  refine ⟨fun e Y hY he => ?_, fun e e' Y Y' hY hY' he => ?_⟩
  · exact (inc_pair hL hO hs hst ht hne he (hY.late ht) σ).trans hrate
  · exact (late_late hL hO he ((hY.late ht).mono (by omega : t - 7 ≤ t - 4))
      ((hY'.late ht).mono (by omega : t - 7 ≤ t - 4)) σ).trans hrate

/-! ### Sizes -/

theorem diff_two {P Q : ℝ → ℂ} (hP : eLpNorm (nrm a r P) 2 ν0 ≤ 1)
    (hQ : eLpNorm (nrm a r Q) 2 ν0 ≤ 1) : eLpNorm (nrm a r fun s => P s - Q s) 2 ν0 ≤ 2 := by
  have h : eLpNorm (nrm a r P - nrm a r Q) 2 ν0 ≤ eLpNorm (nrm a r P) 2 ν0 + eLpNorm (nrm a r Q) 2 ν0 :=
    eLpNorm_sub_le (by norm_num)
  refine h.trans ((add_le_add hP hQ).trans (le_of_eq ?_))
  norm_num

theorem gz_two (hL : Levels a r q D₀ K C F G) (m : ℕ) : eLpNorm (nrm a r (gz G m)) 2 ν0 ≤ 1 := by
  unfold gz
  split_ifs with h
  · exact (hL.app m h).two
  · have e : nrm a r (fun _ => (0 : ℂ)) = 0 := rfl
    rw [e, eLpNorm_zero]
    exact zero_le

/-- The increments have normalized `L²` size at most two. -/
theorem inc_two (hL : Levels a r q D₀ K C F G) (m : ℕ) : eLpNorm (nrm a r (inc G m)) 2 ν0 ≤ 2 :=
  diff_two (gz_two hL m) (gz_two hL _)

/-- So do the residuals. -/
theorem rsd_two (hL : Levels a r q D₀ K C F G) (m : ℕ) : eLpNorm (nrm a r (rsd F G m)) 2 ν0 ≤ 2 :=
  diff_two ((hL.act _).two hL.hq) (gz_two hL m)

end Levels

/-- **From Lemma 5.4 to the hypotheses above**: the projection of an adaptive family on a cell of the
tree approximates the input. -/
theorem Adaptive.isApp {g H N : ℕ} {q D₀ ε a r : ℝ} {T : Set (List Bool)} {f : ℝ → ℂ}
    (𝒢 : Adaptive g H N q D₀ ε a r T f) {w : List Bool} (hw : w ∈ T) {M : ℝ} (hM : 1 ≤ M)
    (hN : (N : ℝ) ≤ M) :
    IsApp (ca a r w) (cr r w) q D₀ f (phys (𝒢.col w) (𝒢.c w)) ε M where
  meas := phys_meas (fun φ h => (𝒢.bdd hw φ h).1) _
  two := 𝒢.two hw
  bd := by
    have m1 := nrm_meas (phys_meas (fun φ h => (𝒢.bdd hw φ h).1) (𝒢.c w)) (ca a r w) (cr r w)
    refine (eLpNorm_le_of_ae_bound (C := M) m1.aestronglyMeasurable
      (ae_of_all _ fun y => (𝒢.sup hw _).trans hN)).trans (le_of_eq ?_)
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  one := hM
  small := 𝒢.small hw

end

end TrilinearHilbert.Manuscript.LocalFit

/-!
# Lemma 5.5 (pp. 34–35): the form is the limit of the tuple sums

On a cell with projections of all levels (`Levels`), let `Res N` be the four actual inputs with every
increment of level below `N` removed.

* `res_eq` — `Res N` in the position updated at level `m`, `N - 4 ≤ m < N`, is `F - g_m`: "summing all
  later choices gives exactly the input minus its last update";
* `tup t s` — the arguments (8): the increments of levels `s < t` in their positions, and `Res t` in the
  other two;
* `rem_step`, `form_expansion` — the exact expansion `H_I(F) = Rem N + ∑_{t<N} ∑_{s<t} H_I(tup t s)`,
  where the remainder has at most one increment;
* `rem_le` — each term of the remainder contains two late residuals, so it is small;
* **`lemma_5_5_limit`** — the tuple sums converge to the form;
* **`lemma_5_5_tuple`** — for `t ≥ 12` each tuple form is at most `4 exp(-2 k_t^θ)`.

The increment of level `0` is zero, so sums over `range` contain only levels `m ≥ 1`.
-/

namespace TrilinearHilbert.Manuscript.LocalFit

open MeasureTheory Set VonNeumann Decomposition Detect Filter
open scoped ENNReal

noncomputable section

/-! ### The form in one slot -/

theorem perm01 {i j : Fin 4} (h : i ≠ j) : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  set τ : Equiv.Perm (Fin 4) := Equiv.swap 0 i with hτ
  have t0 : τ 0 = i := Equiv.swap_apply_left 0 i
  have h1 : τ (τ j) = j := by
    rw [hτ]
    exact Equiv.swap_apply_self 0 i j
  have h2 : (0 : Fin 4) ≠ τ j := fun h3 => h (by rw [← t0, h3, h1])
  refine ⟨(Equiv.swap 1 (τ j)).trans τ, ?_, ?_⟩
  · show τ (Equiv.swap 1 (τ j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) h2, t0]
  · show τ (Equiv.swap 1 (τ j) 1) = j
    rw [Equiv.swap_apply_left, h1]

theorem zs_self (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ) :
    Zs σ (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3)) = z := by
  funext j
  obtain ⟨k, rfl⟩ := σ.surjective j
  rw [Zs_apply]
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

theorem form_eq_FF (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ) :
    LocalForm.HI r w z = FF r w σ (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3)) := by
  unfold FF
  rw [zs_self]

theorem update_eq_FF (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ)
    (X : ℝ → ℂ) : LocalForm.HI r w (Function.update z (σ 0) X) =
      FF r w σ X (z (σ 1)) (z (σ 2)) (z (σ 3)) := by
  rw [form_eq_FF r w σ, Function.update_self,
    Function.update_of_ne (slots_ne σ (by decide : (1 : Fin 4) ≠ 0)),
    Function.update_of_ne (slots_ne σ (by decide : (2 : Fin 4) ≠ 0)),
    Function.update_of_ne (slots_ne σ (by decide : (3 : Fin 4) ≠ 0))]

section Multi

variable {a r D₀ : ℝ} {w : ℝ → ℝ → ℂ} (hr : 0 < r) (hw : Admissible a r D₀ w)
  {z : Fin 4 → ℝ → ℂ} (hz : ∀ e, L2 a r (z e))

theorem L2.zero (a r : ℝ) : L2 a r fun _ => 0 :=
  ⟨measurable_const, MemLp.zero⟩

theorem L2.add {a r : ℝ} {P Q : ℝ → ℂ} (hP : L2 a r P) (hQ : L2 a r Q) :
    L2 a r fun y => P y + Q y := ⟨hP.1.add hQ.1, hP.2.add hQ.2⟩

theorem L2.update {a r : ℝ} {z : Fin 4 → ℝ → ℂ} (hz : ∀ e, L2 a r (z e)) (i : Fin 4) {X : ℝ → ℂ}
    (hX : L2 a r X) : ∀ e, L2 a r (Function.update z i X e) := by
  intro e
  by_cases h : e = i
  · rw [h, Function.update_self]
    exact hX
  · rw [Function.update_of_ne h]
    exact hz e

include hr hw hz

theorem lam_sub (i : Fin 4) {X Y : ℝ → ℂ} (hX : L2 a r X) (hY : L2 a r Y) :
    LocalForm.HI r w (Function.update z i fun y => X y - Y y) =
      LocalForm.HI r w (Function.update z i X) - LocalForm.HI r w (Function.update z i Y) := by
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i with hσ
  have h0 : σ 0 = i := Equiv.swap_apply_left 0 i
  rw [← h0, update_eq_FF, update_eq_FF, update_eq_FF]
  exact FF_sub_left hr hw σ hX hY (hz _) (hz _) (hz _)

theorem lam_add (i : Fin 4) {X Y : ℝ → ℂ} (hX : L2 a r X) (hY : L2 a r Y) :
    LocalForm.HI r w (Function.update z i fun y => X y + Y y) =
      LocalForm.HI r w (Function.update z i X) + LocalForm.HI r w (Function.update z i Y) := by
  have h := lam_sub hr hw hz i (hX.add hY) hY
  have e : (fun y => X y + Y y - Y y) = X := funext fun y => add_sub_cancel_right _ _
  rw [e] at h
  rw [h]
  ring

omit hr hw hz in
theorem lam_zero (r : ℝ) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) (i : Fin 4) :
    LocalForm.HI r w (Function.update z i fun _ => 0) = 0 := by
  have h0 : (Equiv.swap 0 i : Equiv.Perm (Fin 4)) 0 = i := Equiv.swap_apply_left 0 i
  have h := update_eq_FF r w (Equiv.swap 0 i) z fun _ => 0
  rw [h0] at h
  rw [h]
  exact FF_zero_left _ _ _ _ _ _

theorem lam_sum (i : Fin 4) {X : ℕ → ℝ → ℂ} (hX : ∀ s, L2 a r (X s)) (N : ℕ) :
    L2 a r (fun y => ∑ s ∈ Finset.range N, X s y) ∧
    LocalForm.HI r w (Function.update z i fun y => ∑ s ∈ Finset.range N, X s y) =
      ∑ s ∈ Finset.range N, LocalForm.HI r w (Function.update z i (X s)) := by
  induction N with
  | zero =>
    have e : (fun y => ∑ s ∈ Finset.range 0, X s y) = fun _ => (0 : ℂ) :=
      funext fun y => by rw [Finset.range_zero, Finset.sum_empty]
    rw [e, Finset.range_zero, Finset.sum_empty]
    exact ⟨L2.zero a r, lam_zero r w z i⟩
  | succ N ih =>
    have e : (fun y => ∑ s ∈ Finset.range (N + 1), X s y) =
        fun y => (fun y => ∑ s ∈ Finset.range N, X s y) y + X N y :=
      funext fun y => Finset.sum_range_succ _ _
    rw [e]
    refine ⟨ih.1.add (hX N), ?_⟩
    rw [lam_add hr hw hz i ih.1 (hX N), ih.2, Finset.sum_range_succ]

end Multi

/-! ### Residuals and tuples -/

/-- The four inputs with all increments of level below `N` removed. -/
def Res (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) : ℕ → Fin 4 → ℝ → ℂ
  | 0 => F
  | n + 1 => Function.update (Res F G n) (slotOf n) fun y => Res F G n (slotOf n) y - inc G n y

/-- The arguments (8) for the two earliest increment levels `s < t`. -/
def tup (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) (t s : ℕ) : Fin 4 → ℝ → ℂ :=
  Function.update (Function.update (Res F G t) (slotOf s) (inc G s)) (slotOf t) (inc G t)

section Terms

variable {a r q D₀ K : ℝ} {C : ℕ} {F : Fin 4 → ℝ → ℂ} {G : ℕ → ℝ → ℂ} {w : ℝ → ℝ → ℂ}

theorem res_succ (n : ℕ) : Res F G (n + 1) =
    Function.update (Res F G n) (slotOf n) fun y => Res F G n (slotOf n) y - inc G n y := rfl

theorem res_none : ∀ (N : ℕ) (e : Fin 4), (∀ m < N, slotOf m ≠ e) → Res F G N e = F e
  | 0, _, _ => rfl
  | N + 1, e, h => by
      rw [res_succ, Function.update_of_ne (h N (Nat.lt_succ_self N)).symm]
      exact res_none N e fun m hm => h m (Nat.lt_succ_of_lt hm)

theorem gz_zero : gz G 0 = fun _ => 0 := if_neg (by norm_num)

/-- **The residual of each position is the input minus its last update.** -/
theorem res_eq : ∀ N m : ℕ, m < N → N ≤ m + 4 → Res F G N (slotOf m) = rsd F G m := by
  intro N
  induction N with
  | zero => exact fun m h => absurd h (Nat.not_lt_zero m)
  | succ N ih =>
    intro m hm hN
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · rw [res_succ, Function.update_of_ne (slotOf_ne h (by omega))]
      exact ih m h (by omega)
    · rw [res_succ, Function.update_self]
      funext y
      show Res F G m (slotOf m) y - (gz G m y - gz G (m - 4) y) = F (slotOf m) y - gz G m y
      by_cases h4 : 4 ≤ m
      · have h1 := ih (m - 4) (by omega) (by omega)
        rw [slotOf_sub h4] at h1
        have h2 : Res F G m (slotOf m) y = F (slotOf (m - 4)) y - gz G (m - 4) y := congrFun h1 y
        rw [h2, slotOf_sub h4]
        ring
      · have h1 : Res F G m (slotOf m) = F (slotOf m) :=
          res_none m _ fun n hn => slotOf_ne hn (by omega)
        have h2 : m - 4 = 0 := by omega
        rw [h1, h2, gz_zero, sub_zero]

/-- Each position has a last update before level `N ≥ 4`. -/
theorem last_update {N : ℕ} (hN : 4 ≤ N) (e : Fin 4) : ∃ m, m < N ∧ N ≤ m + 4 ∧ slotOf m = e := by
  have he := e.isLt
  refine ⟨N - 1 - (N - 1 + 4 - e.val) % 4, by omega, by omega, Fin.ext ?_⟩
  show (N - 1 - (N - 1 + 4 - e.val) % 4) % 4 = e.val
  omega

/-- What has been removed from a position. -/
theorem removed (N : ℕ) (i : Fin 4) (y : ℝ) : F i y - Res F G N i y =
    ∑ s ∈ Finset.range N, (if slotOf s = i then inc G s else fun _ => 0) y := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact sub_self _
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, res_succ]
    by_cases h : slotOf N = i
    · rw [if_pos h, ← h, Function.update_self]
      ring
    · rw [if_neg h, Function.update_of_ne (Ne.symm h), add_zero]

theorem gz_l2 (hL : Levels a r q D₀ K C F G) (m : ℕ) : L2 a r (gz G m) := by
  by_cases h : 1 ≤ m
  · exact (gz_lev (F := F) h).l2 hL
  · have e : gz G m = fun _ => 0 := if_neg h
    rw [e]
    exact L2.zero a r

theorem inc_l2 (hL : Levels a r q D₀ K C F G) (m : ℕ) : L2 a r (inc G m) :=
  (gz_l2 hL m).sub (gz_l2 hL (m - 4))

theorem act_l2 (hL : Levels a r q D₀ K C F G) (e : Fin 4) : L2 a r (F e) :=
  L2.of_le (hL.act e).meas ((hL.act e).two hL.hq)

theorem res_l2 (hL : Levels a r q D₀ K C F G) : ∀ (N : ℕ) (e : Fin 4), L2 a r (Res F G N e)
  | 0, e => act_l2 hL e
  | N + 1, e => by
      rw [res_succ]
      exact L2.update (res_l2 hL N) _ ((res_l2 hL N _).sub (inc_l2 hL N)) e

/-! ### The expansion -/

/-- The remainder: no increment, or one whole removed part. -/
def Rem (r : ℝ) (w : ℝ → ℝ → ℂ) (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) (N : ℕ) : ℂ :=
  LocalForm.HI r w (Res F G N) + ∑ i : Fin 4, LocalForm.HI r w
    (Function.update (Res F G N) i fun y => F i y - Res F G N i y)

/-- The tuples whose second increment has level `t`. -/
def Pairs (r : ℝ) (w : ℝ → ℝ → ℂ) (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ) (t : ℕ) : ℂ :=
  ∑ s ∈ Finset.range t, if slotOf s = slotOf t then 0 else LocalForm.HI r w (tup F G t s)

theorem rem_step (hr : 0 < r) (hw : Admissible a r D₀ w) (hL : Levels a r q D₀ K C F G) (N : ℕ) :
    Rem r w F G N = Rem r w F G (N + 1) + Pairs r w F G N := by
  set R := Res F G N with hR
  set j := slotOf N with hj
  set y₀ := inc G N with hy
  have hRl : ∀ e, L2 a r (R e) := res_l2 hL N
  have hyl : L2 a r y₀ := inc_l2 hL N
  have hFl : ∀ e, L2 a r (F e) := act_l2 hL
  have hR' : Res F G (N + 1) = Function.update R j fun y => R j y - y₀ y := rfl
  set A := LocalForm.HI r w (Function.update R j y₀) with hA
  -- the pairs, position by position
  set Z : Fin 4 → ℝ → ℂ := fun i y => F i y - R i y with hZ
  have hZl : ∀ i, L2 a r (Z i) := fun i => (hFl i).sub (hRl i)
  set T : ℕ → ℂ := fun s => LocalForm.HI r w (tup F G N s) with hT
  have hE : ∀ i, i ≠ j → LocalForm.HI r w (Function.update (Function.update R i (Z i)) j y₀) =
      ∑ s ∈ Finset.range N, if slotOf s = i then T s else 0 := by
    intro i hij
    rw [Function.update_comm hij]
    have hW := L2.update hRl j hyl
    have hXl : ∀ s, L2 a r (if slotOf s = i then inc G s else fun _ => 0) := by
      intro s
      split_ifs
      · exact inc_l2 hL s
      · exact L2.zero a r
    have hZs : Z i = fun y => ∑ s ∈ Finset.range N, (if slotOf s = i then inc G s else fun _ => 0) y :=
      funext fun y => removed N i y
    rw [hZs, (lam_sum hr hw hW i hXl N).2]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : slotOf s = i
    · rw [if_pos hs, if_pos hs, Function.update_comm (Ne.symm hij), ← hs]
      rfl
    · rw [if_neg hs, if_neg hs]
      exact lam_zero r w _ i
  -- the terms of the two remainders
  have h1 : LocalForm.HI r w (Res F G (N + 1)) = LocalForm.HI r w R - A := by
    rw [hR', lam_sub hr hw hRl j (hRl j) hyl]
    have e : Function.update R j (fun y => R j y) = R := Function.update_eq_self j R
    exact congrArg (fun z => LocalForm.HI r w z - A) e
  have h2 : ∀ i, LocalForm.HI r w (Function.update (Res F G (N + 1)) i
      fun y => F i y - Res F G (N + 1) i y) =
      LocalForm.HI r w (Function.update R i (Z i)) + ((if i = j then A else 0) -
        if i = j then 0 else ∑ s ∈ Finset.range N, if slotOf s = i then T s else 0) := by
    intro i
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, hij, sub_zero, hR', Function.update_idem, Function.update_self]
      have e : (fun y => F j y - (R j y - y₀ y)) = fun y => Z j y + y₀ y := by
        funext y
        show F j y - (R j y - y₀ y) = F j y - R j y + y₀ y
        ring
      rw [e]
      exact lam_add hr hw hRl j (hZl j) hyl
    · rw [if_neg hij, if_neg hij, zero_sub, hR', Function.update_of_ne hij]
      show LocalForm.HI r w (Function.update (Function.update R j fun y => R j y - y₀ y) i (Z i)) = _
      have hU := L2.update hRl i (hZl i)
      rw [Function.update_comm (Ne.symm hij), lam_sub hr hw hU j (hRl j) hyl, hE i hij]
      have e : Function.update (Function.update R i (Z i)) j (fun y => R j y) =
          Function.update R i (Z i) := by
        have e1 : (fun y => R j y) = Function.update R i (Z i) j :=
          (Function.update_of_ne (Ne.symm hij) (Z i) R).symm
        rw [e1]
        exact Function.update_eq_self j _
      rw [e, sub_eq_add_neg]
  have h3 : ∑ i : Fin 4, (if i = j then A else 0) = A := by
    rw [Finset.sum_ite_eq' Finset.univ j fun _ => A, if_pos (Finset.mem_univ j)]
  have h4 : ∑ i : Fin 4, (if i = j then 0 else
      ∑ s ∈ Finset.range N, if slotOf s = i then T s else 0) = Pairs r w F G N := by
    have e : ∀ i : Fin 4, (if i = j then 0 else
        ∑ s ∈ Finset.range N, if slotOf s = i then T s else 0) =
        ∑ s ∈ Finset.range N, if i = j then 0 else if slotOf s = i then T s else 0 := by
      intro i
      by_cases hij : i = j
      · rw [if_pos hij]
        exact (Finset.sum_eq_zero fun s _ => if_pos hij).symm
      · rw [if_neg hij]
        exact Finset.sum_congr rfl fun s _ => (if_neg hij).symm
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
    show _ = ∑ s ∈ Finset.range N, if slotOf s = j then 0 else T s
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (slotOf s)]
    · rw [if_pos (rfl : slotOf s = slotOf s)]
    · intro i _ hi
      rw [if_neg (Ne.symm hi)]
      split_ifs <;> rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  unfold Rem
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_sub_distrib, h3,
    h4]
  show LocalForm.HI r w R + ∑ i : Fin 4, LocalForm.HI r w (Function.update R i (Z i)) = _
  ring

/-- **The exact finite expansion.** -/
theorem form_expansion (hr : 0 < r) (hw : Admissible a r D₀ w) (hL : Levels a r q D₀ K C F G)
    (N : ℕ) : LocalForm.HI r w F = Rem r w F G N + ∑ t ∈ Finset.range N, Pairs r w F G t := by
  induction N with
  | zero =>
    have h : ∑ i : Fin 4, LocalForm.HI r w (Function.update F i fun y => F i y - F i y) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have e : (fun y => F i y - F i y) = fun _ => (0 : ℂ) := funext fun y => sub_self _
        rw [e]
        exact lam_zero r w F i
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    show _ = LocalForm.HI r w F +
      ∑ i : Fin 4, LocalForm.HI r w (Function.update F i fun y => F i y - F i y)
    rw [h, add_zero]
  | succ N ih =>
    rw [ih, rem_step hr hw hL N, Finset.sum_range_succ]
    ring

/-! ### Sizes at most two -/

/-- Rescaling both opponents. -/
theorem FF_opp (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (P Q u v : ℝ → ℂ) (s : ℂ) :
    FF r w σ P Q (fun y => s * u y) (fun y => s * v y) = s * s * FF r w σ P Q u v := by
  rw [FF_prod, FF_prod, mul_left_comm]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun x => ?_)
  show ∫ t, _ = s * s * ∫ t, _
  rw [← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun t => ?_)
  show w x t * (P (x + ((σ 0 : ℕ) : ℝ) * t) * Q (x + ((σ 1 : ℕ) : ℝ) * t) *
      (s * u (x + ((σ 2 : ℕ) : ℝ) * t)) * (s * v (x + ((σ 3 : ℕ) : ℝ) * t))) =
    s * s * (w x t * (P (x + ((σ 0 : ℕ) : ℝ) * t) * Q (x + ((σ 1 : ℕ) : ℝ) * t) *
      u (x + ((σ 2 : ℕ) : ℝ) * t) * v (x + ((σ 3 : ℕ) : ℝ) * t)))
  ring

theorem half_two {u : ℝ → ℂ} (h : eLpNorm (nrm a r u) 2 ν0 ≤ 2) :
    eLpNorm (nrm a r fun y => (1 / 2 : ℂ) * u y) 2 ν0 ≤ 1 := by
  have e : (nrm a r fun y => (1 / 2 : ℂ) * u y) = (1 / 2 : ℂ) • nrm a r u := rfl
  have hn : ‖(1 / 2 : ℂ)‖ₑ = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_norm]
    congr 1
    norm_num
  rw [e, eLpNorm_const_smul, hn]
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_one.2 (by norm_num)

/-- A pair bound with normalized opponents gives one with opponents of size at most two. -/
theorem pair_scale (hr : 0 < r) (hw : Admissible a r D₀ w) {P Q u v : ℝ → ℂ} {η : ℝ}
    (mu : Measurable u) (mv : Measurable v) (hu : eLpNorm (nrm a r u) 2 ν0 ≤ 2)
    (hv : eLpNorm (nrm a r v) 2 ν0 ≤ 2) (σ : Equiv.Perm (Fin 4))
    (h : ∀ u' v', Opp a r D₀ w u' v' → ‖FF r w σ P Q u' v'‖ ≤ η) : ‖FF r w σ P Q u v‖ ≤ 4 * η := by
  have h1 := h _ _ ⟨hr, hw, measurable_const.mul mu, measurable_const.mul mv, half_two hu,
    half_two hv⟩
  change ‖FF r w σ P Q (fun y => (1 / 2 : ℂ) * u y) (fun y => (1 / 2 : ℂ) * v y)‖ ≤ η at h1
  rw [FF_opp, norm_mul] at h1
  have e : ‖(1 / 2 : ℂ) * (1 / 2)‖ = 1 / 4 := by
    rw [norm_mul]
    norm_num
  rw [e] at h1
  linarith

/-- A form with two late arguments, the other two of size at most two. -/
theorem two_late (hr : 0 < r) (hw : Admissible a r D₀ w) (hL : Levels a r q D₀ K C F G)
    {z : Fin 4 → ℝ → ℂ} (mz : ∀ e, Measurable (z e)) (nz : ∀ e, eLpNorm (nrm a r (z e)) 2 ν0 ≤ 2)
    {i j : Fin 4} (hij : i ≠ j) {m : ℕ} (hi : Late F G m i (z i)) (hj : Late F G m j (z j)) :
    ‖LocalForm.HI r w z‖ ≤ 32 * Real.exp (-kk K (C + 1) m) := by
  obtain ⟨σ, rfl, rfl⟩ := perm01 hij
  rw [form_eq_FF r w σ z]
  refine (pair_scale hr hw (mz _) (mz _) (nz _) (nz _) σ fun u v hO =>
    late_late hL hO hij hi hj σ).trans (le_of_eq (by ring))

theorem res_late {N : ℕ} (hN : 5 ≤ N) (e : Fin 4) : Late F G (N - 4) e (Res F G N e) := by
  obtain ⟨m, h1, h2, rfl⟩ := last_update (by omega : 4 ≤ N) e
  rw [res_eq N m h1 h2]
  exact (rsd_late (by omega)).mono (by omega)

theorem res_two (hL : Levels a r q D₀ K C F G) {N : ℕ} (hN : 4 ≤ N) (e : Fin 4) :
    eLpNorm (nrm a r (Res F G N e)) 2 ν0 ≤ 2 := by
  obtain ⟨m, h1, h2, rfl⟩ := last_update hN e
  rw [res_eq N m h1 h2]
  exact rsd_two hL m

theorem removed_two (hL : Levels a r q D₀ K C F G) {N : ℕ} (hN : 4 ≤ N) (e : Fin 4) :
    eLpNorm (nrm a r fun y => F e y - Res F G N e y) 2 ν0 ≤ 2 := by
  obtain ⟨m, h1, h2, rfl⟩ := last_update hN e
  have e1 : (fun y => F (slotOf m) y - Res F G N (slotOf m) y) = gz G m := by
    funext y
    rw [res_eq N m h1 h2]
    show F (slotOf m) y - (F (slotOf m) y - gz G m y) = gz G m y
    ring
  rw [e1]
  exact (gz_two hL m).trans one_le_two

/-- **The remainder is small.** -/
theorem rem_le (hr : 0 < r) (hw : Admissible a r D₀ w) (hL : Levels a r q D₀ K C F G) {N : ℕ}
    (hN : 5 ≤ N) : ‖Rem r w F G N‖ ≤ 160 * Real.exp (-kk K (C + 1) (N - 4)) := by
  have m0 : ∀ e, Measurable (Res F G N e) := fun e => (res_l2 hL N e).1
  have n0 := fun e => res_two hL (by omega : 4 ≤ N) e
  have h0 := two_late hr hw hL m0 n0 (by decide : (0 : Fin 4) ≠ 1) (res_late hN 0) (res_late hN 1)
  have h1 : ∀ i : Fin 4, ‖LocalForm.HI r w (Function.update (Res F G N) i
      fun y => F i y - Res F G N i y)‖ ≤ 32 * Real.exp (-kk K (C + 1) (N - 4)) := by
    intro i
    have hij : ∀ i : Fin 4, ∃ j k : Fin 4, j ≠ i ∧ k ≠ i ∧ j ≠ k := by decide
    obtain ⟨j, k, hj, hk, hjk⟩ := hij i
    refine two_late hr hw hL (fun e => ?_) (fun e => ?_) hjk ?_ ?_
    · exact (L2.update (res_l2 hL N) i ((act_l2 hL i).sub (res_l2 hL N i)) e).1
    · by_cases he : e = i
      · rw [he, Function.update_self]
        exact removed_two hL (by omega) i
      · rw [Function.update_of_ne he]
        exact n0 e
    · rw [Function.update_of_ne hj]
      exact res_late hN j
    · rw [Function.update_of_ne hk]
      exact res_late hN k
  unfold Rem
  refine (norm_add_le _ _).trans ?_
  have h2 := (norm_sum_le Finset.univ fun i : Fin 4 => LocalForm.HI r w
    (Function.update (Res F G N) i fun y => F i y - Res F G N i y)).trans
      (Finset.sum_le_sum fun i _ => h1 i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

theorem nat_le_kk {K : ℝ} (hK : 2 ≤ K) {C : ℕ} (hC : 1 ≤ C) (m : ℕ) : (m : ℝ) ≤ kk K (C + 1) m := by
  have h1 : m ≤ 2 ^ (C + 1) ^ m := by
    have h2 : m < (C + 1) ^ m := Nat.lt_pow_self (by omega)
    have h3 : (C + 1) ^ m < 2 ^ (C + 1) ^ m := Nat.lt_pow_self (by norm_num)
    omega
  calc (m : ℝ) ≤ ((2 ^ (C + 1) ^ m : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (2 : ℝ) ^ (C + 1) ^ m := by push_cast; rfl
    _ ≤ kk K (C + 1) m := pow_le_pow_left₀ (by norm_num) hK _

/-- **Lemma 5.5: the form is the limit of the sums of the tuple forms.** -/
theorem lemma_5_5_limit (hr : 0 < r) (hw : Admissible a r D₀ w) (hL : Levels a r q D₀ K C F G) :
    Tendsto (fun N => ∑ t ∈ Finset.range N, Pairs r w F G t) atTop (nhds (LocalForm.HI r w F)) := by
  have h1 : Tendsto (fun N : ℕ => 160 * Real.exp (-((N - 4 : ℕ) : ℝ))) atTop (nhds 0) := by
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 4))).const_mul 160
    rw [mul_zero] at h2
    exact h2
  have h3 : Tendsto (fun N => Rem r w F G N) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 5] with N hN
    refine (rem_le hr hw hL hN).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    exact neg_le_neg (nat_le_kk hL.hK hL.hC _)
  have h4 := (tendsto_const_nhds (x := LocalForm.HI r w F)).sub h3
  rw [sub_zero] at h4
  refine h4.congr fun N => ?_
  show LocalForm.HI r w F - Rem r w F G N = _
  rw [form_expansion hr hw hL N]
  ring

/-- **Lemma 5.5: the tuple forms are small** for `t ≥ 12`. -/
theorem lemma_5_5_tuple (hr : 0 < r) (hw : Admissible a r D₀ w) (hL : Levels a r q D₀ K C F G)
    (hK9 : 9 ≤ K) {s t : ℕ} (hs : 1 ≤ s) (hst : s < t) (ht : 12 ≤ t)
    (hne : slotOf s ≠ slotOf t) : ‖LocalForm.HI r w (tup F G t s)‖ ≤
      4 * Real.exp (-(2 * kk K (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7)))) := by
  obtain ⟨σ, h0, h1⟩ := perm01 hne
  have hz : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 → tup F G t s (σ k) = Res F G t (σ k) := by
    intro k k0 k1
    unfold tup
    rw [← h0, ← h1, Function.update_of_ne (slots_ne σ k1), Function.update_of_ne (slots_ne σ k0)]
  have z0 : tup F G t s (σ 0) = inc G s := by
    unfold tup
    rw [h0, Function.update_of_ne hne, Function.update_self]
  have z1 : tup F G t s (σ 1) = inc G t := by
    unfold tup
    rw [h1, Function.update_self]
  rw [form_eq_FF r w σ, z0, z1, hz 2 (by decide) (by decide), hz 3 (by decide) (by decide)]
  exact pair_scale hr hw (res_l2 hL t _).1 (res_l2 hL t _).1 (res_two hL (by omega) _)
    (res_two hL (by omega) _) σ fun u v hO =>
      (lemma_5_5_pairs hL hK9 hO hs hst ht hne σ).1 (slotOf t) (inc G t) (Or.inl ⟨rfl, rfl⟩) hne

end Terms

end

end TrilinearHilbert.Manuscript.LocalFit

/-!
# Chronological expansion

Section 5.3, Lemma 5.5: exact chronological expansion at any finite
accuracy cutoff. Each update affects exactly one slot.

## Main declarations

* Definitions: `chronologicalExpansionProduct`, `chronologicalExpansionUpdate`, `chronologicalExpansionOne`, `chronologicalExpansionTwo`, `chronologicalExpansionResidual`, `chronologicalExpansionRemainder` and others.
* Results: `remainder_step`, `two_earliest_expansion`, `tuple_count`, `progression_expansion`, `local_integrand_expansion`, `local_form_expansion`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open scoped BigOperators

variable {R : Type*} [CommRing R]

def chronologicalExpansionProduct (r : Fin 4 → R) : R := r 0 * r 1 * r 2 * r 3

def chronologicalExpansionUpdate (r : Fin 4 → R) (i : Fin 4) (x : R) : Fin 4 → R :=
  fun j => r j - if j = i then x else 0

def chronologicalExpansionOne (r : Fin 4 → R) (i : Fin 4) (x : R) : R :=
  chronologicalExpansionProduct (fun j => if j = i then x else r j)

def chronologicalExpansionTwo (r : Fin 4 → R) (i j : Fin 4) (x y : R) : R :=
  if i = j then 0 else chronologicalExpansionProduct (fun a => if a = i then x else if a = j then y else r a)

theorem product_step (r : Fin 4 → R) (i : Fin 4) (x : R) :
    chronologicalExpansionProduct r = chronologicalExpansionProduct (chronologicalExpansionUpdate r i x) +
      chronologicalExpansionOne (chronologicalExpansionUpdate r i x) i x := by
  fin_cases i <;> simp [chronologicalExpansionProduct, chronologicalExpansionUpdate, chronologicalExpansionOne] <;> ring

/-- Otherwise the difference is the two-earliest term. -/
theorem single_step (r : Fin 4 → R) (i j : Fin 4) (x y : R) :
    chronologicalExpansionOne r i x = chronologicalExpansionOne (chronologicalExpansionUpdate r j y) i x + chronologicalExpansionTwo r i j x y := by
  fin_cases i <;> fin_cases j <;>
    simp [chronologicalExpansionProduct, chronologicalExpansionUpdate, chronologicalExpansionOne, chronologicalExpansionTwo] <;> ring

def chronologicalExpansionResidual (f : Fin 4 → R) (slot : ℕ → Fin 4) (d : ℕ → R) : ℕ → Fin 4 → R
  | 0 => f
  | n+1 => chronologicalExpansionUpdate (chronologicalExpansionResidual f slot d n) (slot n) (d n)

theorem residual_eq (f : Fin 4 → R) (slot : ℕ → Fin 4) (d : ℕ → R)
    (n : ℕ) (i : Fin 4) :
    chronologicalExpansionResidual f slot d n i = f i - ∑ t ∈ Finset.range n, (if i = slot t then d t else 0) := by
  induction n with
  | zero => simp [chronologicalExpansionResidual]
  | succ n ih =>
    rw [chronologicalExpansionResidual, chronologicalExpansionUpdate, ih, Finset.sum_range_succ]
    ring

/-- Finite remainder: the zero-increment term and all terms with just one
increment. -/
def chronologicalExpansionRemainder (f : Fin 4 → R) (slot : ℕ → Fin 4) (d : ℕ → R) (n : ℕ) : R :=
  chronologicalExpansionProduct (chronologicalExpansionResidual f slot d n) +
    ∑ u ∈ Finset.range n, chronologicalExpansionOne (chronologicalExpansionResidual f slot d n) (slot u) (d u)

/-- At each level the difference between consecutive remainders is
exactly the sum of tuples whose second earliest level is that level. -/
theorem remainder_step (f : Fin 4 → R) (slot : ℕ → Fin 4) (d : ℕ → R) (n : ℕ) :
    chronologicalExpansionRemainder f slot d n = chronologicalExpansionRemainder f slot d (n+1) +
      ∑ u ∈ Finset.range n, chronologicalExpansionTwo (chronologicalExpansionResidual f slot d n) (slot u) (slot n) (d u) (d n) := by
  let r := chronologicalExpansionResidual f slot d n
  let r' := chronologicalExpansionUpdate r (slot n) (d n)
  have hs : (∑ u ∈ Finset.range n, chronologicalExpansionOne r (slot u) (d u)) =
      (∑ u ∈ Finset.range n, chronologicalExpansionOne r' (slot u) (d u)) +
        ∑ u ∈ Finset.range n, chronologicalExpansionTwo r (slot u) (slot n) (d u) (d n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => single_step r (slot u) (slot n) (d u) (d n))
  have hp := product_step r (slot n) (d n)
  unfold chronologicalExpansionRemainder
  rw [Finset.sum_range_succ]
  change chronologicalExpansionProduct r + (∑ u ∈ Finset.range n, chronologicalExpansionOne r (slot u) (d u)) =
    chronologicalExpansionProduct r' + ((∑ u ∈ Finset.range n, chronologicalExpansionOne r' (slot u) (d u)) +
      chronologicalExpansionOne r' (slot n) (d n)) + _
  rw [hp, hs]
  ring

/-- Exact finite-cutoff identity of Lemma 5.5 (pointwise product). The triangular sum indexes every pair of
different slots exactly once. -/
theorem two_earliest_expansion (f : Fin 4 → R) (slot : ℕ → Fin 4)
    (d : ℕ → R) (N : ℕ) :
    chronologicalExpansionProduct f = chronologicalExpansionRemainder f slot d N +
      ∑ t ∈ Finset.range N, ∑ u ∈ Finset.range t,
        chronologicalExpansionTwo (chronologicalExpansionResidual f slot d t) (slot u) (slot t) (d u) (d t) := by
  induction N with
  | zero => simp [chronologicalExpansionRemainder, chronologicalExpansionResidual]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, remainder_step f slot d n]
    ring

/-- The filter discards same-role pairs. -/
def cyclicSlot (t : ℕ) : Fin 4 := ⟨t % 4, Nat.mod_lt _ (by decide)⟩

theorem tuple_count (slot : ℕ → Fin 4) (t : ℕ) :
    ((Finset.range t).filter (fun u => slot u ≠ slot t)).card ≤ t := by
  simpa using Finset.card_le_card (Finset.filter_subset (fun u => slot u ≠ slot t) (Finset.range t))

/-- Here d t is the physical increment function in the updated slot. -/
theorem progression_expansion (f : Fin 4 → ℝ → ℂ) (slot : ℕ → Fin 4)
    (d : ℕ → ℝ → ℂ) (N : ℕ) (x t : ℝ) :
    chronologicalExpansionProduct (fun j => f j (progressionCoordinate x t j)) =
      chronologicalExpansionRemainder (fun j => f j (progressionCoordinate x t j)) slot
        (fun u => d u (progressionCoordinate x t (slot u))) N +
      ∑ j ∈ Finset.range N, ∑ u ∈ Finset.range j,
        chronologicalExpansionTwo (chronologicalExpansionResidual (fun a => f a (progressionCoordinate x t a)) slot
          (fun v => d v (progressionCoordinate x t (slot v))) j)
          (slot u) (slot j) (d u (progressionCoordinate x t (slot u)))
          (d j (progressionCoordinate x t (slot j))) :=
  two_earliest_expansion _ _ _ _

/-!
The next identity transports the preceding finite expansion to the
local form, provided its finite summands are integrable.
-/
open MeasureTheory

noncomputable def physicalRemainder (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (N : ℕ) (z : ℝ × ℝ) : ℂ :=
  w z.1 z.2 * chronologicalExpansionRemainder (fun j => f j (progressionCoordinate z.1 z.2 j)) slot
    (fun u => d u (progressionCoordinate z.1 z.2 (slot u))) N

noncomputable def physicalPair (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (t u : ℕ) (z : ℝ × ℝ) : ℂ :=
  w z.1 z.2 * chronologicalExpansionTwo
    (chronologicalExpansionResidual (fun j => f j (progressionCoordinate z.1 z.2 j)) slot
      (fun v => d v (progressionCoordinate z.1 z.2 (slot v))) t)
    (slot u) (slot t) (d u (progressionCoordinate z.1 z.2 (slot u)))
    (d t (progressionCoordinate z.1 z.2 (slot t)))

theorem local_integrand_expansion (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (N : ℕ) (z : ℝ × ℝ) :
    Native.localIntegrand w f z = physicalRemainder w f slot d N z +
      ∑ t ∈ Finset.range N, ∑ u ∈ Finset.range t, physicalPair w f slot d t u z := by
  have h := congrArg (fun a : ℂ => w z.1 z.2*a)
    (progression_expansion f slot d N z.1 z.2)
  simpa only [Native.localIntegrand, Fin.prod_univ_four, chronologicalExpansionProduct,
    physicalRemainder, physicalPair, mul_add, Finset.mul_sum, mul_assoc] using h

/-- The Bochner integrals of the chronological tuples, with exact
scale r^(-2). -/
theorem local_form_expansion (r : ℝ) (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (N : ℕ)
    (hi : Integrable (Native.localIntegrand w f) (volume : Measure (ℝ × ℝ)))
    (hr : Integrable (physicalRemainder w f slot d N) (volume : Measure (ℝ × ℝ)))
    (hp : ∀ t < N, ∀ u < t, Integrable (physicalPair w f slot d t u)
      (volume : Measure (ℝ × ℝ))) :
    fourLinearLocalForm r w f = (r:ℂ)⁻¹^2 *
      ((∫ z : ℝ × ℝ, physicalRemainder w f slot d N z) +
        ∑ t ∈ Finset.range N, ∑ u ∈ Finset.range t,
          ∫ z : ℝ × ℝ, physicalPair w f slot d t u z) := by
  rw [Native.local_fubini r w f hi]
  congr 1
  have hsum (t : ℕ) (ht : t ∈ Finset.range N) : Integrable
      (fun z : ℝ × ℝ => ∑ u ∈ Finset.range t, physicalPair w f slot d t u z) volume :=
    integrable_finsetSum _ (fun u hu => hp t (Finset.mem_range.mp ht) u (Finset.mem_range.mp hu))
  have hall : Integrable (fun z : ℝ × ℝ => ∑ t ∈ Finset.range N, ∑ u ∈ Finset.range t,
      physicalPair w f slot d t u z) volume := integrable_finsetSum _ hsum
  rw [show Native.localIntegrand w f = (fun z => physicalRemainder w f slot d N z +
    ∑ t ∈ Finset.range N, ∑ u ∈ Finset.range t, physicalPair w f slot d t u z) from
      funext (local_integrand_expansion w f slot d N), integral_add hr hall,
      integral_finsetSum _ hsum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  exact integral_finsetSum _ (fun u hu => hp t (Finset.mem_range.mp ht) u (Finset.mem_range.mp hu))

end TrilinearHilbert

/-!
# Pair comparison

Lemma 5.5: the staggered pair replacement and the exact regrouping of
terminal single-increment terms. The bilinear form is obtained by freezing
two opponents in the local form.

## Main declarations

* Results: `one_linear`, `remainder_four_slots`, `pair_replacement`, `terminal_pair`, `double_increment`.
-/

namespace TrilinearHilbert
open scoped BigOperators

section Remainder
variable {R : Type*} [CommRing R]

theorem one_linear (r : Fin 4 → R) (i : Fin 4) (x : R) :
    chronologicalExpansionOne r i x = x * chronologicalExpansionOne r i 1 := by
  fin_cases i <;> simp [chronologicalExpansionOne,chronologicalExpansionProduct] <;> ring

/-- All terms containing a single increment in one slot combine to the
whole terminal projection in that slot. The count is four, independent
of the cutoff. -/
theorem remainder_four_slots (f : Fin 4 → R) (slot : ℕ → Fin 4)
    (d : ℕ → R) (N : ℕ) :
    chronologicalExpansionRemainder f slot d N = chronologicalExpansionProduct (chronologicalExpansionResidual f slot d N) +
      ∑ i : Fin 4, chronologicalExpansionOne (chronologicalExpansionResidual f slot d N) i
        (f i-chronologicalExpansionResidual f slot d N i) := by
  classical
  let r := chronologicalExpansionResidual f slot d N
  have he (i : Fin 4) : f i-r i = ∑ u ∈ Finset.range N, if i = slot u then d u else 0 := by
    dsimp [r]
    rw [residual_eq]
    ring
  change chronologicalExpansionProduct r + (∑ u ∈ Finset.range N, chronologicalExpansionOne r (slot u) (d u)) = _
  change _ = chronologicalExpansionProduct r + ∑ i : Fin 4, chronologicalExpansionOne r i (f i-r i)
  congr 1
  calc
    (∑ u ∈ Finset.range N, chronologicalExpansionOne r (slot u) (d u)) =
        ∑ u ∈ Finset.range N, d u * chronologicalExpansionOne r (slot u) 1 := by
      exact Finset.sum_congr rfl (fun u _ => one_linear r (slot u) (d u))
    _ = ∑ u ∈ Finset.range N, ∑ i : Fin 4,
        (if i = slot u then d u else 0)*chronologicalExpansionOne r i 1 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_eq_single (slot u)]
      · simp
      · intro j hj hne
        simp [hne]
      · simp
    _ = ∑ i : Fin 4, ∑ u ∈ Finset.range N,
        (if i = slot u then d u else 0)*chronologicalExpansionOne r i 1 := Finset.sum_comm
    _ = ∑ i : Fin 4, chronologicalExpansionOne r i (f i-r i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_mul, ← he i]
      exact (one_linear r i (f i-r i)).symm

end Remainder

section Pair
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Replace the more accurate projection first. Its residual is tested
against the older, possibly large projection. The second test uses the
normalized input in the other slot. -/
theorem pair_replacement (B : X →ₗ[ℂ] Y →ₗ[ℂ] ℂ)
    (f p : X) (g q : Y) (eOld eNew M : ℝ)
    (hold : ‖B (f-p) g‖ ≤ eOld)
    (hnew : ‖B p (g-q)‖ ≤ eNew*M) :
    ‖B p q-B f g‖ ≤ eOld+eNew*M := by
  have he : B f g-B p q = B (f-p) g+B p (g-q) := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  calc
    ‖B p q-B f g‖ = ‖B f g-B p q‖ := norm_sub_rev _ _
    _ = ‖B (f-p) g+B p (g-q)‖ := by rw [he]
    _ ≤ ‖B (f-p) g‖+‖B p (g-q)‖ := norm_add_le _ _
    _ ≤ eOld+eNew*M := add_le_add hold hnew

/-- A terminal pair of residuals: both tests use the later residual. -/
theorem terminal_pair (B : X →ₗ[ℂ] Y →ₗ[ℂ] ℂ)
    (f p : X) (g q : Y) (e M : ℝ)
    (hf : ‖B f (g-q)‖ ≤ e) (hp : ‖B p (g-q)‖ ≤ e*M) :
    ‖B (f-p) (g-q)‖ ≤ e*(1+M) := by
  rw [LinearMap.map_sub B, LinearMap.sub_apply]
  calc
    _ ≤ ‖B f (g-q)‖+‖B p (g-q)‖ := norm_sub_le _ _
    _ ≤ e+e*M := add_le_add hf hp
    _ = _ := by ring

/-- If every projection/pair differs from the same pair by
at most e, the difference of two projections on either side costs at
most 4e. -/
theorem double_increment (B : X →ₗ[ℂ] Y →ₗ[ℂ] ℂ)
    (p p' f : X) (q q' g : Y) (e : ℝ)
    (h11 : ‖B p q-B f g‖ ≤ e) (h12 : ‖B p q'-B f g‖ ≤ e)
    (h21 : ‖B p' q-B f g‖ ≤ e) (h22 : ‖B p' q'-B f g‖ ≤ e) :
    ‖B (p-p') (q-q')‖ ≤ 4*e := by
  have he : B (p-p') (q-q') =
      ((B p q-B f g)-(B p q'-B f g))-
      ((B p' q-B f g)-(B p' q'-B f g)) := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [he]
  calc
    _ ≤ ‖(B p q-B f g)-(B p q'-B f g)‖+
        ‖(B p' q-B f g)-(B p' q'-B f g)‖ := norm_sub_le _ _
    _ ≤ (‖B p q-B f g‖+‖B p q'-B f g‖)+
        (‖B p' q-B f g‖+‖B p' q'-B f g‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ (e+e)+(e+e) := add_le_add (add_le_add h11 h12) (add_le_add h21 h22)
    _ = _ := by ring

end Pair
end TrilinearHilbert
