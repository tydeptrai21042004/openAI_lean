/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section05.Lemma5_7
import TrilinearHilbert.Section05.Proposition5_8
import TrilinearHilbert.Section06.Lemma6_1
import TrilinearHilbert.Section06.Lemma6_2_and_6_4
import TrilinearHilbert.Section06.Lemma6_7

/-!
# Proposition 6.8 (Localization into current groups), pp. 49–50

## Contents

1. Proposition 6.8 (pp. 49–50), preparation: the form of a cell on vector functions
2. Proposition 6.8 (pp. 47–50), preparation: smeared filters
3. Proposition 6.8 (p. 49): the binary search
4. Proposition 6.8 (pp. 49–50): one cell
5. Proposition 6.8 (pp. 47–50): the outer primal expansions
6. Proposition 6.8 (pp. 47–50): names of the histories, sources, and sums over the active cells
7. Proposition 6.8 (Localization into current groups), pp. 49–50
-/

/-!
# Proposition 6.8 (pp. 49–50), preparation: the form of a cell on vector functions

* `FF_le` — the local absolute estimate `|H_I| ≤ D₀ ∏ ‖z_l‖_{2,I}`;
* `FF_class` — the form depends only on the classes of its arguments on the cell;
* `fl` — the four-linear form on classes; `fl_le`, `fl_sub`, `fl_smul`;
* `fl_scale` — a bound for normalized spectators gives one for all spectators;
* `Four` — a four-linear form on a space; `Four.lin` — the linear functional in one slot;
* `fv` — the form of the physical parts of four vector functions; `fv_four`, `fv_le`.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open MeasureTheory
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open LocalFit (FF L2 Opp cls cls_eq cls_norm cls_sub nrm_meas form_eq_FF update_eq_FF FF_eq FF_sub_left FF_mul_right
  FF_swap)
open scoped Classical ENNReal

noncomputable section

/-! ### The absolute estimate -/

section Bound

variable {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ}

/-- **The local absolute estimate** with exponents `(2,2,2,2)`. -/
theorem FF_le (hr : 0 < r) (hw : Admissible a r D₀ W) (σ : Equiv.Perm (Fin 4)) {S Q u v : ℝ → ℂ}
    (hS : L2 a r S) (hQ : L2 a r Q) (hu : L2 a r u) (hv : L2 a r v) :
    ‖FF r W σ S Q u v‖ ≤ D₀ * ((‖cls (nrm a r S)‖ * ‖cls (nrm a r v)‖) *
      (‖cls (nrm a r Q)‖ * ‖cls (nrm a r u)‖)) := by
  have hD : 0 ≤ D₀ := (norm_nonneg _).trans (hw.b0 0)
  have mS := nrm_meas hS.1 a r
  have mQ := nrm_meas hQ.1 a r
  have mu := nrm_meas hu.1 a r
  have mv := nrm_meas hv.1 a r
  rw [FF_eq hr hw σ hS hQ hu hv]
  have h1 := (Detect.Fm_le (σ 0) (σ 1) (σ 2) (σ 3) (Detect.nW a r W) (nrm a r S) (nrm a r Q) (nrm a r u)
    (nrm a r v)).trans (Detect.G22 (Detect.ker_of (Detect.nW_adm hr hw))
      (Detect.slots_ne σ (by decide : (0 : Fin 4) ≠ 3)) (Detect.slots_ne σ (by decide : (1 : Fin 4) ≠ 2)) mS mQ mu mv)
  rw [Detect.N2_eq mS, Detect.N2_eq mQ, Detect.N2_eq mu, Detect.N2_eq mv, cls_norm hS.2, cls_norm hQ.2,
    cls_norm hu.2, cls_norm hv.2, ← ENNReal.ofReal_mul (norm_nonneg (cls (nrm a r S))),
    ← ENNReal.ofReal_mul (norm_nonneg (cls (nrm a r Q))),
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg (cls (nrm a r S))) (norm_nonneg (cls (nrm a r v)))),
    ← ENNReal.ofReal_mul hD, ← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))))).1 h1

/-- **The form depends only on the class** of its first argument. -/
theorem FF_class (hr : 0 < r) (hw : Admissible a r D₀ W) (σ : Equiv.Perm (Fin 4)) {S S' Q u v : ℝ → ℂ}
    (hS : L2 a r S) (hS' : L2 a r S') (hQ : L2 a r Q) (hu : L2 a r u) (hv : L2 a r v)
    (h : cls (nrm a r S) = cls (nrm a r S')) : FF r W σ S Q u v = FF r W σ S' Q u v := by
  have h1 := FF_le hr hw σ (hS.sub hS') hQ hu hv
  have h2 : cls (nrm a r fun y => S y - S' y) = 0 := by
    have h3 : cls (nrm a r S) - cls (nrm a r S') = cls fun y => nrm a r S y - nrm a r S' y := cls_sub hS.2 hS'.2
    have h4 : (nrm a r fun y => S y - S' y) = fun y => nrm a r S y - nrm a r S' y := rfl
    rw [h4, ← h3, h, sub_self]
  rw [h2, norm_zero, zero_mul, zero_mul, mul_zero, FF_sub_left hr hw σ hS hS' hQ hu hv] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

theorem cls_mul {f : ℝ → ℂ} (hf : MemLp f 2 ν0) (c : ℂ) : cls (fun y => c * f y) = c • cls f := by
  have h : MemLp (fun y => c * f y) 2 ν0 := hf.const_mul c
  rw [cls_eq hf, cls_eq h]
  refine Lp.ext ((MemLp.coeFn_toLp h).trans ?_)
  filter_upwards [Lp.coeFn_smul c (hf.toLp f), MemLp.coeFn_toLp hf] with y h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

end Bound

/-! ### The form on classes -/

section Classes

/-- **The four-linear form of a cell on classes.** -/
def fl (a r : ℝ) (W : ℝ → ℝ → ℂ) (y : Fin 4 → ↥(Lp ℂ 2 ν0)) : ℂ :=
  LocalForm.HI r W fun l => lft a r (y l)

variable {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ}

theorem fl_FF (σ : Equiv.Perm (Fin 4)) (y : Fin 4 → ↥(Lp ℂ 2 ν0)) : fl a r W y =
    FF r W σ (lft a r (y (σ 0))) (lft a r (y (σ 1))) (lft a r (y (σ 2))) (lft a r (y (σ 3))) :=
  form_eq_FF r W σ fun l => lft a r (y l)

theorem fl_up (σ : Equiv.Perm (Fin 4)) (y : Fin 4 → ↥(Lp ℂ 2 ν0)) (z : ↥(Lp ℂ 2 ν0)) :
    fl a r W (Function.update y (σ 0) z) =
      FF r W σ (lft a r z) (lft a r (y (σ 1))) (lft a r (y (σ 2))) (lft a r (y (σ 3))) := by
  have h : (fun l => lft a r (Function.update y (σ 0) z l)) =
      Function.update (fun l => lft a r (y l)) (σ 0) (lft a r z) :=
    funext fun l => Function.apply_update (fun _ => lft a r) y (σ 0) z l
  unfold fl
  rw [h]
  exact update_eq_FF r W σ (fun l => lft a r (y l)) (lft a r z)

theorem cls_lft (hr : 0 < r) (z : ↥(Lp ℂ 2 ν0)) : cls (nrm a r (lft a r z)) = z := by
  rw [nrm_lft hr, cls_self]

/-- The absolute estimate on classes. -/
theorem fl_le (hr : 0 < r) (hw : Admissible a r D₀ W) (y : Fin 4 → ↥(Lp ℂ 2 ν0)) :
    ‖fl a r W y‖ ≤ D₀ * ∏ l, ‖y l‖ := by
  have h := FF_le hr hw (Equiv.refl (Fin 4)) (lft_l2 hr (y 0)) (lft_l2 hr (y 1)) (lft_l2 hr (y 2)) (lft_l2 hr (y 3))
  rw [cls_lft hr, cls_lft hr, cls_lft hr, cls_lft hr] at h
  have e : fl a r W y =
      FF r W (Equiv.refl (Fin 4)) (lft a r (y 0)) (lft a r (y 1)) (lft a r (y 2)) (lft a r (y 3)) :=
    fl_FF (Equiv.refl (Fin 4)) y
  rw [e, Fin.prod_univ_four]
  refine h.trans (le_of_eq ?_)
  ring

theorem slot_perm (l : Fin 4) : ∃ σ : Equiv.Perm (Fin 4), σ 0 = l :=
  ⟨Equiv.swap 0 l, Equiv.swap_apply_left 0 l⟩

theorem fl_sub (hr : 0 < r) (hw : Admissible a r D₀ W) (y : Fin 4 → ↥(Lp ℂ 2 ν0)) (l : Fin 4)
    (z z' : ↥(Lp ℂ 2 ν0)) : fl a r W (Function.update y l (z - z')) =
      fl a r W (Function.update y l z) - fl a r W (Function.update y l z') := by
  obtain ⟨σ, rfl⟩ := slot_perm l
  rw [fl_up σ, fl_up σ, fl_up σ,
    ← FF_sub_left hr hw σ (lft_l2 hr z) (lft_l2 hr z') (lft_l2 hr (y (σ 1))) (lft_l2 hr (y (σ 2))) (lft_l2 hr (y (σ 3)))]
  refine FF_class hr hw σ (lft_l2 hr _) ((lft_l2 hr z).sub (lft_l2 hr z')) (lft_l2 hr _) (lft_l2 hr _)
    (lft_l2 hr _) ?_
  have h := cls_sub (lft_l2 (a := a) hr z).2 (lft_l2 (a := a) hr z').2
  rw [cls_lft hr, cls_lft hr] at h
  rw [cls_lft hr]
  exact h

theorem fl_smul (hr : 0 < r) (hw : Admissible a r D₀ W) (y : Fin 4 → ↥(Lp ℂ 2 ν0)) (l : Fin 4) (c : ℂ)
    (z : ↥(Lp ℂ 2 ν0)) : fl a r W (Function.update y l (c • z)) = c * fl a r W (Function.update y l z) := by
  obtain ⟨σ, rfl⟩ := slot_perm l
  rw [fl_up σ, fl_up σ]
  have h1 : L2 a r fun y => c * lft a r z y :=
    ⟨measurable_const.mul (lft_l2 hr z).1, (lft_l2 hr z).2.const_mul c⟩
  have h2 : FF r W σ (fun y => c * lft a r z y) (lft a r (y (σ 1))) (lft a r (y (σ 2))) (lft a r (y (σ 3))) =
      c * FF r W σ (lft a r z) (lft a r (y (σ 1))) (lft a r (y (σ 2))) (lft a r (y (σ 3))) := by
    rw [FF_swap, FF_mul_right, ← FF_swap]
  rw [← h2]
  refine FF_class hr hw σ (lft_l2 hr _) h1 (lft_l2 hr _) (lft_l2 hr _) (lft_l2 hr _) ?_
  have h3 := cls_mul (lft_l2 (a := a) hr z).2 c
  rw [cls_lft hr] at h3
  rw [cls_lft hr]
  exact h3.symm

/-- **From normalized spectators to all spectators.** -/
theorem fl_scale (hr : 0 < r) (hw : Admissible a r D₀ W) {B : ℝ} (σ : Equiv.Perm (Fin 4))
    (y : Fin 4 → ↥(Lp ℂ 2 ν0)) (h : ∀ p q : ↥(Lp ℂ 2 ν0), ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
      ‖FF r W σ (lft a r (y (σ 0))) (lft a r (y (σ 1))) (lft a r p) (lft a r q)‖ ≤ B) :
    ‖fl a r W y‖ ≤ B * (‖y (σ 2)‖ * ‖y (σ 3)‖) := by
  have hne : ∀ {i j : Fin 4}, i ≠ j → σ i ≠ σ j := fun h => fun hh => h (σ.injective hh)
  -- a vanishing spectator
  have hz : ∀ k : Fin 4, y k = 0 → fl a r W y = 0 := by
    intro k hk
    have h1 := fl_le hr hw y
    have h0 : ∏ l, ‖y l‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (show ‖y k‖ = 0 by rw [hk, norm_zero])
    rw [h0, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  by_cases h2 : y (σ 2) = 0
  · rw [hz _ h2, h2, norm_zero, norm_zero, zero_mul, mul_zero]
  by_cases h3 : y (σ 3) = 0
  · rw [hz _ h3, h3, norm_zero, norm_zero, mul_zero, mul_zero]
  obtain ⟨α, hα⟩ : ∃ α, α = ‖y (σ 2)‖ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖y (σ 3)‖ := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    exact norm_pos_iff.2 h2
  have hβ0 : 0 < β := by
    rw [hβ]
    exact norm_pos_iff.2 h3
  have cα : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
  have cβ : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ0.ne'
  obtain ⟨p, hp⟩ : ∃ p, p = (α : ℂ)⁻¹ • y (σ 2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (β : ℂ)⁻¹ • y (σ 3) := ⟨_, rfl⟩
  have np : ‖p‖ ≤ 1 := le_of_eq (by
    rw [hp, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα0.le, ← hα, inv_mul_cancel₀ hα0.ne'])
  have nq : ‖q‖ ≤ 1 := le_of_eq (by
    rw [hq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hβ0.le, ← hβ, inv_mul_cancel₀ hβ0.ne'])
  have e_p : (α : ℂ) • p = y (σ 2) := by rw [hp, smul_smul, mul_inv_cancel₀ cα, one_smul]
  have e_q : (β : ℂ) • q = y (σ 3) := by rw [hq, smul_smul, mul_inv_cancel₀ cβ, one_smul]
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = Function.update y (σ 2) p := ⟨_, rfl⟩
  have e1 : fl a r W y = α * fl a r W y₁ := by
    rw [hy₁, ← fl_smul hr hw y (σ 2) (α : ℂ) p, e_p, Function.update_eq_self]
  have h13 : y₁ (σ 3) = y (σ 3) := by
    rw [hy₁]
    exact Function.update_of_ne (hne (by decide : (3 : Fin 4) ≠ 2)) _ _
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, y₂ = Function.update y₁ (σ 3) q := ⟨_, rfl⟩
  have e2 : fl a r W y₁ = β * fl a r W y₂ := by
    rw [hy₂, ← fl_smul hr hw y₁ (σ 3) (β : ℂ) q, e_q, ← h13, Function.update_eq_self]
  have c0 : y₂ (σ 0) = y (σ 0) := by
    rw [hy₂, Function.update_of_ne (hne (by decide : (0 : Fin 4) ≠ 3)), hy₁,
      Function.update_of_ne (hne (by decide : (0 : Fin 4) ≠ 2))]
  have c1 : y₂ (σ 1) = y (σ 1) := by
    rw [hy₂, Function.update_of_ne (hne (by decide : (1 : Fin 4) ≠ 3)), hy₁,
      Function.update_of_ne (hne (by decide : (1 : Fin 4) ≠ 2))]
  have c2 : y₂ (σ 2) = p := by
    rw [hy₂, Function.update_of_ne (hne (by decide : (2 : Fin 4) ≠ 3)), hy₁, Function.update_self]
  have c3 : y₂ (σ 3) = q := by rw [hy₂, Function.update_self]
  have h4 := h p q np nq
  have e3 : fl a r W y₂ = FF r W σ (lft a r (y (σ 0))) (lft a r (y (σ 1))) (lft a r p) (lft a r q) := by
    rw [fl_FF σ y₂, c0, c1, c2, c3]
  rw [e1, e2, e3, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hα0.le,
    Real.norm_of_nonneg hβ0.le, ← hα, ← hβ]
  calc α * (β * ‖FF r W σ (lft a r (y (σ 0))) (lft a r (y (σ 1))) (lft a r p) (lft a r q)‖) ≤ α * (β * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hβ0.le) hα0.le
    _ = B * (α * β) := by ring

end Classes

/-! ### Four-linear forms -/

section Four

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- A four-linear form, given by its linearity in each slot. -/
structure Four (F : (Fin 4 → X) → ℂ) : Prop where
  sub : ∀ (x : Fin 4 → X) (l : Fin 4) (y y' : X),
    F (Function.update x l (y - y')) = F (Function.update x l y) - F (Function.update x l y')
  smul : ∀ (x : Fin 4 → X) (l : Fin 4) (c : ℂ) (y : X),
    F (Function.update x l (c • y)) = c * F (Function.update x l y)

/-- The linear functional in one slot. -/
def Four.lin {F : (Fin 4 → X) → ℂ} (hF : Four F) (x : Fin 4 → X) (l : Fin 4) : X →ₗ[ℂ] ℂ where
  toFun y := F (Function.update x l y)
  map_add' y y' := by
    show F (Function.update x l (y + y')) = F (Function.update x l y) + F (Function.update x l y')
    have e : y + y' = y - (-1 : ℂ) • y' := by rw [neg_smul, one_smul, sub_neg_eq_add]
    rw [e, hF.sub, hF.smul]
    ring
  map_smul' c y := by
    show F (Function.update x l (c • y)) = c • F (Function.update x l y)
    rw [hF.smul, smul_eq_mul]

theorem Four.lin_apply {F : (Fin 4 → X) → ℂ} (hF : Four F) (x : Fin 4 → X) (l : Fin 4) (y : X) :
    hF.lin x l y = F (Function.update x l y) := rfl

theorem Four.lin_self {F : (Fin 4 → X) → ℂ} (hF : Four F) (x : Fin 4 → X) (l : Fin 4) :
    hF.lin x l (x l) = F x := by
  rw [hF.lin_apply, Function.update_eq_self]

end Four

/-! ### Vector functions -/

section Vectors

variable {Q : Type*} {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ}

/-- **The form of a cell on vector functions**: the form of the physical parts. -/
def fv (a r : ℝ) (W : ℝ → ℝ → ℂ) (x : Fin 4 → Vec Q) : ℂ := fl a r W fun l => crd (x l) none

theorem crd_update (x : Fin 4 → Vec Q) (l : Fin 4) (y : Vec Q) :
    (fun k => crd (Function.update x l y k) none) = Function.update (fun k => crd (x k) none) l (crd y none) :=
  funext fun k => Function.apply_update (fun _ (z : Vec Q) => crd z none) x l y k

theorem fv_update (x : Fin 4 → Vec Q) (l : Fin 4) (y : Vec Q) : fv a r W (Function.update x l y) =
    fl a r W (Function.update (fun k => crd (x k) none) l (crd y none)) :=
  congrArg (fl a r W) (crd_update x l y)

theorem fv_four (hr : 0 < r) (hw : Admissible a r D₀ W) : Four (fv (Q := Q) a r W) where
  sub x l y y' := by
    rw [fv_update, fv_update, fv_update, crd_sub]
    exact fl_sub hr hw _ l _ _
  smul x l c y := by
    rw [fv_update, fv_update, crd_smul]
    exact fl_smul hr hw _ l c _

theorem fv_le (hr : 0 < r) (hw : Admissible a r D₀ W) (x : Fin 4 → Vec Q) :
    ‖fv a r W x‖ ≤ D₀ * ∏ l, ‖x l‖ := by
  have hD : 0 ≤ D₀ := (norm_nonneg _).trans (hw.b0 0)
  refine (fl_le hr hw _).trans (mul_le_mul_of_nonneg_left ?_ hD)
  exact Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) fun l _ => crd_norm (x l) none

end Vectors

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Proposition 6.8 (pp. 47–50), preparation: smeared filters

"A positive smeared filter averages `P` such projections at the same rank, with pads `h + p`, `1 ≤ p ≤ P`. … The
required histories include all individual pad choices of the products and complements used in the localization and
transfer below.  Thus the same tests hold for averaged histories."

* `ltr` — a letter as an operator: a projection or its complement; `Ctr` — these are contractions;
* `avg`, `smr`, `smw` — averages over the pads, smeared letters, smeared words; `smr_split`;
* `Pick` — the individual pad choices of a smeared word;
* `AvC`, `smw_mem` — a property which passes to averages and holds for all individual choices holds for the smeared
  word; `smw_test` — a test for the individual histories holds for the smeared history;
* `Dom S B y` — every linear functional bounded by `M` on `S` is at most `B M` at `y`; this is how the coefficient
  bounds of the outer primal expansions are used.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open Finset

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 : Type*}

/-! ### Letters -/

/-- One letter as an operator. -/
def ltr (Pr : 𝓕 → X →L[ℂ] X) (f : 𝓕) : Bool → X →L[ℂ] X
  | true => Pr f
  | false => ContinuousLinearMap.id ℂ X - Pr f

theorem ltr_true (Pr : 𝓕 → X →L[ℂ] X) (f : 𝓕) (x : X) : ltr Pr f true x = Pr f x := rfl

theorem ltr_false (Pr : 𝓕 → X →L[ℂ] X) (f : 𝓕) (x : X) : ltr Pr f false x = x - Pr f x := rfl

theorem act_cons (Pr : 𝓕 → X →L[ℂ] X) (f : 𝓕) (b : Bool) (w : List (𝓕 × Bool)) (x : X) :
    act Pr ((f, b) :: w) x = ltr Pr f b (act Pr w x) := by
  cases b with
  | true => rfl
  | false => rfl

/-- The projections and their complements are contractions. -/
def Ctr (Pr : 𝓕 → X →L[ℂ] X) : Prop := ∀ (f : 𝓕) (b : Bool) (x : X), ‖ltr Pr f b x‖ ≤ ‖x‖

/-! ### Averages -/

/-- The average over the pads `p < P`. -/
def avg {Y : Type*} [AddCommMonoid Y] [Module ℂ Y] (P : ℕ) (y : ℕ → Y) : Y := (P : ℂ)⁻¹ • ∑ p ∈ range P, y p

theorem avg_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {P : ℕ} {y : ℕ → Y} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p < P, ‖y p‖ ≤ B) : ‖avg P y‖ ≤ B := by
  unfold avg
  rcases Nat.eq_zero_or_pos P with h0 | h0
  · rw [h0, range_zero, sum_empty, smul_zero, norm_zero]
    exact hB
  · have hP : (0 : ℝ) < P := by exact_mod_cast h0
    have h1 : ‖∑ p ∈ range P, y p‖ ≤ P * B := by
      calc ‖∑ p ∈ range P, y p‖ ≤ ∑ p ∈ range P, ‖y p‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ range P, B := sum_le_sum fun p hp => h p (mem_range.1 hp)
        _ = P * B := by rw [sum_const, card_range, nsmul_eq_mul]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc (P : ℝ)⁻¹ * ‖∑ p ∈ range P, y p‖ ≤ (P : ℝ)⁻¹ * (P * B) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 hP).le
      _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hP.ne', one_mul]

theorem clm_sum (s : Finset ℕ) (T : ℕ → X →L[ℂ] X) (x : X) : (∑ p ∈ s, T p) x = ∑ p ∈ s, T p x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    first
      | done
      | rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    first
      | done
      | rfl

/-- **A smeared letter**: the average of the letters `T p`, `p < P`. -/
def smr (Pr : 𝓕 → X →L[ℂ] X) (P : ℕ) (T : ℕ → 𝓕) (b : Bool) : X →L[ℂ] X :=
  (P : ℂ)⁻¹ • ∑ p ∈ range P, ltr Pr (T p) b

theorem smr_apply (Pr : 𝓕 → X →L[ℂ] X) (P : ℕ) (T : ℕ → 𝓕) (b : Bool) (x : X) :
    smr Pr P T b x = avg P fun p => ltr Pr (T p) b x := by
  show (P : ℂ)⁻¹ • ((∑ p ∈ range P, ltr Pr (T p) b) x) = (P : ℂ)⁻¹ • ∑ p ∈ range P, ltr Pr (T p) b x
  rw [clm_sum]

theorem smr_norm {Pr : 𝓕 → X →L[ℂ] X} (h : Ctr Pr) (P : ℕ) (T : ℕ → 𝓕) (b : Bool) (x : X) :
    ‖smr Pr P T b x‖ ≤ ‖x‖ := by
  rw [smr_apply]
  exact avg_norm (norm_nonneg _) fun p _ => h (T p) b x

/-- A smeared filter and its complement add up to the identity. -/
theorem smr_split (Pr : 𝓕 → X →L[ℂ] X) {P : ℕ} (hP : 0 < P) (T : ℕ → 𝓕) (x : X) :
    smr Pr P T true x + smr Pr P T false x = x := by
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have h1 : ∑ p ∈ range P, (ltr Pr (T p) true x + ltr Pr (T p) false x) = (P : ℂ) • x := by
    have h : ∀ p ∈ range P, ltr Pr (T p) true x + ltr Pr (T p) false x = x := fun p _ => by
      rw [ltr_true, ltr_false]
      abel
    rw [sum_congr rfl h, sum_const, card_range, Nat.cast_smul_eq_nsmul]
  rw [smr_apply, smr_apply]
  unfold avg
  rw [← smul_add, ← sum_add_distrib, h1, smul_smul, inv_mul_cancel₀ hP0, one_smul]

theorem smr_compl (Pr : 𝓕 → X →L[ℂ] X) {P : ℕ} (hP : 0 < P) (T : ℕ → 𝓕) (x : X) :
    x - smr Pr P T true x = smr Pr P T false x := by
  have h := smr_split Pr hP T x
  exact sub_eq_of_eq_add' h.symm

/-- **A smeared word**, the outermost letter first. -/
def smw (Pr : 𝓕 → X →L[ℂ] X) (P : ℕ) : List ((ℕ → 𝓕) × Bool) → X → X
  | [], x => x
  | (T, b) :: w, x => smr Pr P T b (smw Pr P w x)

theorem smw_cons (Pr : 𝓕 → X →L[ℂ] X) (P : ℕ) (T : ℕ → 𝓕) (b : Bool) (w : List ((ℕ → 𝓕) × Bool)) (x : X) :
    smw Pr P ((T, b) :: w) x = smr Pr P T b (smw Pr P w x) := rfl

theorem smw_norm {Pr : 𝓕 → X →L[ℂ] X} (h : Ctr Pr) (P : ℕ) (x : X) : ∀ w : List ((ℕ → 𝓕) × Bool),
    ‖smw Pr P w x‖ ≤ ‖x‖
  | [] => le_rfl
  | (T, b) :: w => (smr_norm h P T b _).trans (smw_norm h P x w)

/-- The individual pad choices of a smeared word. -/
def Pick (P : ℕ) : List ((ℕ → 𝓕) × Bool) → List (𝓕 × Bool) → Prop
  | [], v => v = []
  | (T, b) :: w, v => ∃ p < P, ∃ v', Pick P w v' ∧ v = (T p, b) :: v'

/-! ### Properties which pass to averages -/

/-- `K` is closed under averages. -/
def AvC (P : ℕ) (K : Set X) : Prop := ∀ y : ℕ → X, (∀ p < P, y p ∈ K) → avg P y ∈ K

theorem AvC.pre {P : ℕ} {K : Set X} (h : AvC P K) (A : X →L[ℂ] X) : AvC P {x | A x ∈ K} := by
  intro y hy
  have e : A (avg P y) = avg P fun p => A (y p) := by
    unfold avg
    rw [map_smul, map_sum]
  show A (avg P y) ∈ K
  rw [e]
  exact h _ hy

theorem avC_ball {P : ℕ} (Λ : X →ₗ[ℂ] ℂ) {B : ℝ} (hB : 0 ≤ B) : AvC P {x | ‖Λ x‖ ≤ B} := by
  intro y hy
  have e : Λ (avg P y) = avg P fun p => Λ (y p) := by
    unfold avg
    rw [map_smul, map_sum]
  show ‖Λ (avg P y)‖ ≤ B
  rw [e]
  exact avg_norm hB hy

/-- **A property of all individual histories passes to the smeared history**, if it passes to averages. -/
theorem smw_mem (Pr : 𝓕 → X →L[ℂ] X) {P : ℕ} {x : X} : ∀ (w : List ((ℕ → 𝓕) × Bool)) (K : Set X), AvC P K →
    (∀ v, Pick P w v → act Pr v x ∈ K) → smw Pr P w x ∈ K
  | [], _, _, h => h [] rfl
  | (T, b) :: w, K, hK, h => by
      rw [smw_cons, smr_apply]
      refine hK _ fun p hp => ?_
      exact smw_mem Pr w {y | ltr Pr (T p) b y ∈ K} (hK.pre (ltr Pr (T p) b)) fun v hv => by
        show ltr Pr (T p) b (act Pr v x) ∈ K
        rw [← act_cons]
        exact h _ ⟨p, hp, v, hv, rfl⟩

/-- **The tests hold for smeared histories.** -/
theorem smw_test (Pr : 𝓕 → X →L[ℂ] X) {P : ℕ} {x : X} (Λ : X →ₗ[ℂ] ℂ) {B : ℝ} (hB : 0 ≤ B) (T : ℕ → 𝓕) (b : Bool)
    (w : List ((ℕ → 𝓕) × Bool)) (h : ∀ p < P, ∀ v, Pick P w v → ‖Λ (ltr Pr (T p) b (act Pr v x))‖ ≤ B) :
    ‖Λ (smr Pr P T b (smw Pr P w x))‖ ≤ B := by
  have h1 : smw Pr P ((T, b) :: w) x ∈ {y | ‖Λ y‖ ≤ B} := by
    refine smw_mem Pr _ _ (avC_ball Λ hB) ?_
    rintro v ⟨p, hp, v', hv', rfl⟩
    show ‖Λ (act Pr ((T p, b) :: v') x)‖ ≤ B
    rw [act_cons]
    exact h p hp v' hv'
  exact h1

/-! ### Domination by a set of sources -/

/-- `y` is dominated by the set `S` with the constant `B`. -/
def Dom (S : Set X) (B : ℝ) (y : X) : Prop :=
  ∀ (Λ : X →ₗ[ℂ] ℂ) (M : ℝ), 0 ≤ M → (∀ φ ∈ S, ‖Λ φ‖ ≤ M) → ‖Λ y‖ ≤ B * M

theorem Dom.mono {S S' : Set X} {B B' : ℝ} {y : X} (h : Dom S B y) (hS : S ⊆ S') (hB : B ≤ B') : Dom S' B' y :=
  fun Λ M hM hΛ => (h Λ M hM fun φ hφ => hΛ φ (hS hφ)).trans (mul_le_mul_of_nonneg_right hB hM)

theorem dom_avg {S : Set X} {B : ℝ} (hB : 0 ≤ B) {P : ℕ} {y : ℕ → X} (h : ∀ p < P, Dom S B (y p)) :
    Dom S B (avg P y) :=
  fun Λ M hM hΛ => avC_ball Λ (mul_nonneg hB hM) y fun p hp => h p hp Λ M hM hΛ

/-- **A combination of sources** with a bound for the sum of the coefficients. -/
theorem dom_sum {ι : Type*} {S : Set X} {B : ℝ} (s : Finset ι) (c : ι → ℂ) (φ : ι → X) (hφ : ∀ i ∈ s, φ i ∈ S)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ B) : Dom S B (∑ i ∈ s, c i • φ i) := by
  intro Λ M hM hΛ
  rw [map_sum]
  calc ‖∑ i ∈ s, Λ (c i • φ i)‖ ≤ ∑ i ∈ s, ‖Λ (c i • φ i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖c i‖ * M := by
        refine sum_le_sum fun i hi => ?_
        rw [map_smul, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hΛ _ (hφ i hi)) (norm_nonneg _)
    _ = (∑ i ∈ s, ‖c i‖) * M := (sum_mul _ _ _).symm
    _ ≤ B * M := mul_le_mul_of_nonneg_right hc hM

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Proposition 6.8 (p. 49): the binary search

"Maintain a range of colors `[ℓ, h]`, an upper primal guard slot, and when `ℓ > 1` a lower residual guard slot.
Initially the range is `[1, L]`; use any of the at least three basic coarse arguments as the upper guard and take no
lower guard.  At a midpoint `m = ⌊(ℓ + h)/2⌋`, choose a third slot distinct from the guards and split it by the smeared
cumulative filter at `m` and its complement.  In the positive term that slot becomes the upper guard, the former upper
guard is released, and the range becomes `[ℓ, m]`.  In the residual term it becomes the lower guard, the former lower
guard is released, and the range becomes `[m + 1, h]`. … Use a deterministic slot-choice rule for each branch of this
binary search. … There are `O(log L)` splits per path and at most `L` leaves."

* `third` — the slot-choice rule; `Leaf`; `srch` — the search, with a bound `n` for the number of splits;
* `srch_len` — the number of leaves;
* `SInv` — the invariants of a state: the range, the outermost letters of the guards, the lengths of the words;
  **`srch_inv`** — they hold at every leaf;
* **`srch_sum`** — the exact decomposition of a four-linear form along the search.
-/

namespace TrilinearHilbert.Manuscript.Catalog

noncomputable section

/-! ### The slot-choice rule -/

theorem third_one : ∀ u : Fin 4, ∃ c : Fin 4, c ≠ u := by decide

theorem third_two : ∀ u v : Fin 4, ∃ c : Fin 4, c ≠ u ∧ c ≠ v := by decide

theorem exists_third (u : Fin 4) (lo : Option (Fin 4)) : ∃ c : Fin 4, c ≠ u ∧ some c ≠ lo := by
  cases lo with
  | none =>
    obtain ⟨c, hc⟩ := third_one u
    exact ⟨c, hc, Option.some_ne_none c⟩
  | some v =>
    obtain ⟨c, h1, h2⟩ := third_two u v
    exact ⟨c, h1, fun h => h2 (Option.some_injective (Fin 4) h)⟩

/-- A slot distinct from the guards. -/
def third (u : Fin 4) (lo : Option (Fin 4)) : Fin 4 := (exists_third u lo).choose

theorem third_ne (u : Fin 4) (lo : Option (Fin 4)) : third u lo ≠ u := (exists_third u lo).choose_spec.1

theorem third_lo (u : Fin 4) (lo : Option (Fin 4)) : some (third u lo) ≠ lo := (exists_third u lo).choose_spec.2

/-! ### The search -/

/-- A leaf of the search: the colour, the upper and the lower guard, and the cumulative word of every slot.  The letter
`(m, true)` is the cumulative filter at the split `m`, and `(m, false)` its complement. -/
structure Leaf where
  col : ℕ
  up : Fin 4
  lo : Option (Fin 4)
  wd : Fin 4 → List (ℕ × Bool)

/-- A new outermost letter in the slot `c`. -/
def addl (B : Fin 4 → List (ℕ × Bool)) (c : Fin 4) (q : ℕ × Bool) : Fin 4 → List (ℕ × Bool) :=
  Function.update B c (q :: B c)

theorem addl_self (B : Fin 4 → List (ℕ × Bool)) (c : Fin 4) (q : ℕ × Bool) : addl B c q c = q :: B c :=
  by unfold addl; simp

theorem addl_ne (B : Fin 4 → List (ℕ × Bool)) {c l : Fin 4} (h : l ≠ c) (q : ℕ × Bool) : addl B c q l = B l :=
  by unfold addl; simp [h]

/-- **The binary search** on the range `[a, b]`, with at most `n` further splits. -/
def srch : ℕ → ℕ → ℕ → Fin 4 → Option (Fin 4) → (Fin 4 → List (ℕ × Bool)) → List Leaf
  | 0, a, _, u, lo, B => [⟨a, u, lo, B⟩]
  | n + 1, a, b, u, lo, B =>
    if a < b then
      srch n a ((a + b) / 2) (third u lo) lo (addl B (third u lo) ((a + b) / 2, true)) ++
        srch n ((a + b) / 2 + 1) b u (some (third u lo)) (addl B (third u lo) ((a + b) / 2, false))
    else [⟨a, u, lo, B⟩]

theorem srch_lt {n a b : ℕ} {u : Fin 4} {lo : Option (Fin 4)} {B : Fin 4 → List (ℕ × Bool)} (h : a < b) :
    srch (n + 1) a b u lo B =
      srch n a ((a + b) / 2) (third u lo) lo (addl B (third u lo) ((a + b) / 2, true)) ++
        srch n ((a + b) / 2 + 1) b u (some (third u lo)) (addl B (third u lo) ((a + b) / 2, false)) :=
  if_pos h

theorem srch_ge {n a b : ℕ} {u : Fin 4} {lo : Option (Fin 4)} {B : Fin 4 → List (ℕ × Bool)} (h : ¬ a < b) :
    srch (n + 1) a b u lo B = [⟨a, u, lo, B⟩] := if_neg h

/-- There are at most `b - a + 1` leaves. -/
theorem srch_len : ∀ (n a b : ℕ) (u : Fin 4) (lo : Option (Fin 4)) (B : Fin 4 → List (ℕ × Bool)), a ≤ b →
    (srch n a b u lo B).length ≤ b - a + 1
  | 0, a, b, _, _, _, _ => by
      show 1 ≤ b - a + 1
      omega
  | n + 1, a, b, u, lo, B, hab => by
      by_cases h : a < b
      · rw [srch_lt h, List.length_append]
        have h1 := srch_len n a ((a + b) / 2) (third u lo) lo (addl B (third u lo) ((a + b) / 2, true)) (by omega)
        have h2 := srch_len n ((a + b) / 2 + 1) b u (some (third u lo))
          (addl B (third u lo) ((a + b) / 2, false)) (by omega)
        omega
      · rw [srch_ge h]
        show 1 ≤ b - a + 1
        omega

/-! ### The invariants -/

/-- **The invariants of a state** of the search on `[1, L]` with the initial guard `u₀`: the upper guard is the initial
one without any filter, or its outermost letter is the cumulative filter at the upper end; the lower guard, if any, has
the complement of the filter at `a - 1` as its outermost letter. -/
structure SInv (L N : ℕ) (u₀ : Fin 4) (n a b : ℕ) (u : Fin 4) (lo : Option (Fin 4))
    (B : Fin 4 → List (ℕ × Bool)) : Prop where
  one : 1 ≤ a
  le : a ≤ b
  top : b ≤ L
  up : (b = L ∧ u = u₀ ∧ B u = []) ∨ (b < L ∧ ∃ w, B u = (b, true) :: w)
  low : (lo = none ∧ a = 1) ∨ ∃ s, lo = some s ∧ s ≠ u ∧ 2 ≤ a ∧ ∃ w, B s = (a - 1, false) :: w
  len : ∀ l, (B l).length + n ≤ N
  lets : ∀ l, ∀ q ∈ B l, 1 ≤ q.1 ∧ q.1 ≤ L
  fuel : b - a < 2 ^ n

section Steps

variable {L N : ℕ} {u₀ : Fin 4} {n a b : ℕ} {u : Fin 4} {lo : Option (Fin 4)} {B : Fin 4 → List (ℕ × Bool)}

theorem two_pow_succ' (n : ℕ) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]

/-- The lengths after a split. -/
theorem addl_len (h : ∀ l, (B l).length + (n + 1) ≤ N) (c : Fin 4) (q : ℕ × Bool) (l : Fin 4) :
    (addl B c q l).length + n ≤ N := by
  have h1 := h l
  by_cases hl : l = c
  · rw [hl, addl_self, List.length_cons]
    rw [hl] at h1
    omega
  · rw [addl_ne B hl]
    omega

theorem addl_lets (h : ∀ l, ∀ q ∈ B l, 1 ≤ q.1 ∧ q.1 ≤ L) (c : Fin 4) {q : ℕ × Bool} (hq : 1 ≤ q.1 ∧ q.1 ≤ L)
    (l : Fin 4) : ∀ q' ∈ addl B c q l, 1 ≤ q'.1 ∧ q'.1 ≤ L := by
  intro q' hq'
  by_cases hl : l = c
  · rw [hl, addl_self] at hq'
    rcases List.mem_cons.1 hq' with h1 | h1
    · rw [h1]
      exact hq
    · exact h c q' h1
  · rw [addl_ne B hl] at hq'
    exact h l q' hq'

/-- The positive term. -/
theorem SInv.pos (h : SInv L N u₀ (n + 1) a b u lo B) (hab : a < b) :
    SInv L N u₀ n a ((a + b) / 2) (third u lo) lo (addl B (third u lo) ((a + b) / 2, true)) := by
  have h1 := h.one
  have h2 := h.top
  have h3 := h.fuel
  rw [two_pow_succ'] at h3
  refine ⟨h1, by omega, by omega, Or.inr ⟨by omega, B (third u lo), addl_self _ _ _⟩, ?_, addl_len h.len _ _,
    addl_lets h.lets _ ⟨?_, ?_⟩, by omega⟩
  · rcases h.low with h4 | ⟨s, hs, hsu, h4, w, hw⟩
    · exact Or.inl h4
    · have hsc : s ≠ third u lo := fun hh => third_lo u lo (by rw [← hh, hs])
      exact Or.inr ⟨s, hs, hsc, h4, w, by rw [addl_ne B hsc]; exact hw⟩
  · show 1 ≤ (a + b) / 2
    omega
  · show (a + b) / 2 ≤ L
    omega

/-- The residual term. -/
theorem SInv.neg (h : SInv L N u₀ (n + 1) a b u lo B) (hab : a < b) :
    SInv L N u₀ n ((a + b) / 2 + 1) b u (some (third u lo)) (addl B (third u lo) ((a + b) / 2, false)) := by
  have h1 := h.one
  have h2 := h.top
  have h3 := h.fuel
  rw [two_pow_succ'] at h3
  have huc : u ≠ third u lo := (third_ne u lo).symm
  refine ⟨by omega, by omega, h2, ?_, Or.inr ⟨third u lo, rfl, third_ne u lo, by omega, B (third u lo), ?_⟩,
    addl_len h.len _ _, addl_lets h.lets _ ⟨?_, ?_⟩, by omega⟩
  · rw [addl_ne B huc]
    exact h.up
  · rw [addl_self, Nat.add_sub_cancel]
  · show 1 ≤ (a + b) / 2
    omega
  · show (a + b) / 2 ≤ L
    omega

theorem SInv.stop {m : ℕ} (h : SInv L N u₀ m a a u lo B) : SInv L N u₀ 0 a a u lo B :=
  ⟨h.one, h.le, h.top, h.up, h.low, fun l => by
    have h1 := h.len l
    omega, h.lets, by
      rw [pow_zero]
      omega⟩

end Steps

/-- **The invariants hold at every leaf.** -/
theorem srch_inv {L N : ℕ} {u₀ : Fin 4} : ∀ (n a b : ℕ) (u : Fin 4) (lo : Option (Fin 4))
    (B : Fin 4 → List (ℕ × Bool)), SInv L N u₀ n a b u lo B → ∀ lf ∈ srch n a b u lo B,
      SInv L N u₀ 0 lf.col lf.col lf.up lf.lo lf.wd
  | 0, a, b, u, lo, B, h, lf, hlf => by
      have h1 := h.fuel
      have h2 := h.le
      rw [pow_zero] at h1
      have hab : b = a := by omega
      have h5 : lf = ⟨a, u, lo, B⟩ := List.mem_singleton.1 hlf
      rw [hab] at h
      rw [h5]
      exact h
  | n + 1, a, b, u, lo, B, h, lf, hlf => by
      by_cases hab : a < b
      · rw [srch_lt hab] at hlf
        rcases List.mem_append.1 hlf with h1 | h1
        · exact srch_inv n _ _ _ _ _ (h.pos hab) lf h1
        · exact srch_inv n _ _ _ _ _ (h.neg hab) lf h1
      · rw [srch_ge hab] at hlf
        have h2 := h.le
        have hba : b = a := by omega
        have h5 : lf = ⟨a, u, lo, B⟩ := List.mem_singleton.1 hlf
        rw [hba] at h
        rw [h5]
        exact h.stop

/-- The initial state. -/
theorem srch_init {L n : ℕ} (hL : 1 ≤ L) (hn : L ≤ 2 ^ n) (u₀ : Fin 4) :
    SInv L n u₀ n 1 L u₀ none fun _ => [] := by
  refine ⟨le_rfl, hL, le_rfl, Or.inl ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, fun l => ?_, fun l q hq => ?_, by omega⟩
  · show 0 + n ≤ n
    omega
  · exact absurd hq List.not_mem_nil

/-! ### The exact decomposition -/

section Sum

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {F : (Fin 4 → X) → ℂ}
  {hs : Fin 4 → List (ℕ × Bool) → X}

/-- One split. -/
theorem split_one (hF : Four F) (hsp : ∀ l m w, hs l ((m, true) :: w) + hs l ((m, false) :: w) = hs l w)
    (B : Fin 4 → List (ℕ × Bool)) (c : Fin 4) (m : ℕ) : (F fun l => hs l (B l)) =
      (F fun l => hs l (addl B c (m, true) l)) + F fun l => hs l (addl B c (m, false) l) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → X, x = fun l => hs l (B l) := ⟨_, rfl⟩
  have hxc : x c = hs c (B c) := by rw [hx]
  have e : ∀ q : ℕ × Bool, (fun l => hs l (addl B c q l)) = Function.update x c (hs c (q :: B c)) := by
    intro q
    rw [hx]
    exact funext fun l => Function.apply_update hs B c (q :: B c) l
  have h1 : hF.lin x c (hs c ((m, true) :: B c)) + hF.lin x c (hs c ((m, false) :: B c)) = F x := by
    rw [← map_add, hsp, ← hxc, hF.lin_self]
  rw [e (m, true), e (m, false), ← hx, ← h1]
  first
    | done
    | rfl

/-- **The exact decomposition** along the search. -/
theorem srch_sum (hF : Four F) (hsp : ∀ l m w, hs l ((m, true) :: w) + hs l ((m, false) :: w) = hs l w) :
    ∀ (n a b : ℕ) (u : Fin 4) (lo : Option (Fin 4)) (B : Fin 4 → List (ℕ × Bool)),
      (F fun l => hs l (B l)) = ((srch n a b u lo B).map fun lf => F fun l => hs l (lf.wd l)).sum
  | 0, a, b, u, lo, B => by
      show (F fun l => hs l (B l)) = (F fun l => hs l (B l)) + 0
      rw [add_zero]
  | n + 1, a, b, u, lo, B => by
      by_cases h : a < b
      · rw [srch_lt h, List.map_append, List.sum_append,
          ← srch_sum hF hsp n a ((a + b) / 2) (third u lo) lo (addl B (third u lo) ((a + b) / 2, true)),
          ← srch_sum hF hsp n ((a + b) / 2 + 1) b u (some (third u lo)) (addl B (third u lo) ((a + b) / 2, false))]
        exact split_one hF hsp B (third u lo) ((a + b) / 2)
      · rw [srch_ge h]
        show (F fun l => hs l (B l)) = (F fun l => hs l (B l)) + 0
        rw [add_zero]

end Sum

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Proposition 6.8 (pp. 49–50): one cell

The localization at one active cell, for abstract data: the individual projections at the cell, the pure sources, a
four-linear form, the four basic arguments, the colours and distances of the present vertices, and the current groups
with their ball masks.

* `Tg`, `Loc` — the targets (a cumulative filter or a ball filter) and the data; `Loc.U` — the cumulative masks
  `U_{m,h}`; `Loc.fam` — the filters of a target, with the ranks and pads of p. 47; `Loc.hs` — the cumulative
  histories;
* `Loc.Ok` — the hypotheses: contractions; the outer primal expansions with coefficient sums at most `N(rank)`; the
  tests (13) for all individual histories, with the tolerance `τ/N(rank - 1)`; the pair mismatch with `τ₂`; inclusion
  and separation of the ball masks;
* `up_dom`, `ball_dom` — the outer supports; `old_bound`, `new_bound` — the two kinds of upper sources;
* `step_one` — insertion of the first ball projection; `post` — one postcomposition;
* **`leaf_bound`** — one leaf; **`loc_bound`** — Proposition 6.8 at one cell.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open Finset
open scoped Classical

noncomputable section

/-! ### The data -/

/-- The targets of the residual tests: the cumulative filter at the split `m`, or the `j`-th ball filter of `G`. -/
inductive Tg (𝒢 : Type*) where
  | cum (m : ℕ)
  | ball (G : 𝒢) (j : ℕ)

/-- **The data at one active cell.** -/
structure Loc (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℂ X] (𝒱 𝒢 : Type*) where
  /-- the individual projections -/
  Pr : Fil 𝒱 → X →L[ℂ] X
  /-- the pure source columns of a slot, a rank and a vertex -/
  So : Fin 4 → ℕ → 𝒱 → Set X
  /-- the form -/
  F : (Fin 4 → X) → ℂ
  /-- the basic arguments -/
  z : Fin 4 → X
  /-- the number of pads -/
  P : ℕ
  /-- the number of colours -/
  L : ℕ
  /-- the present vertices -/
  V : Set 𝒱
  /-- the current colours -/
  col : 𝒱 → ℕ
  /-- the current distance -/
  d : 𝒱 → 𝒱 → ℝ
  /-- the current groups -/
  gr : Finset 𝒢
  /-- the colour of a group -/
  gc : 𝒢 → ℕ
  /-- the current group of a vertex -/
  cen : 𝒱 → 𝒢
  /-- the ball masks -/
  Bm : 𝒢 → ℝ → Set 𝒱

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝒱 𝒢 : Type*}

namespace Loc

/-- The cumulative mask `U_{m,h}`: the present vertices within `h` of a vertex of colour at most `m`. -/
def U (D : Loc X 𝒱 𝒢) (m : ℕ) (h : ℝ) : Set 𝒱 := {v | v ∈ D.V ∧ ∃ w ∈ D.V, D.col w ≤ m ∧ D.d v w ≤ h}

theorem U_mono (D : Loc X 𝒱 𝒢) (m : ℕ) {h h' : ℝ} (hh : h ≤ h') : D.U m h ⊆ D.U m h' := by
  rintro v ⟨hv, w, hw, h1, h2⟩
  exact ⟨hv, w, hw, h1, h2.trans hh⟩

/-- **The individual filters of a target** in the slot `l`: rank `L - m + 1` and base pad `10P(L - m + 1)` for the
cumulative filter at `m`; rank `L + 1 + j` and base pad `20P(L + 1) + 10jP` for the `j`-th ball filter. -/
def fam (D : Loc X 𝒱 𝒢) (l : Fin 4) : Tg 𝒢 → ℕ → Fil 𝒱
  | .cum m, p => ⟨l, D.L - m + 1, D.U m (10 * D.P * ((D.L - m + 1 : ℕ) : ℝ) + p + 1)⟩
  | .ball G j, p => ⟨l, D.L + 1 + j, D.Bm G (20 * D.P * ((D.L : ℝ) + 1) + 10 * j * D.P + p + 1)⟩

/-- The rank of a target. -/
def trk (D : Loc X 𝒱 𝒢) : Tg 𝒢 → ℕ
  | .cum m => D.L - m + 1
  | .ball _ j => D.L + 1 + j

/-- The targets which are used. -/
def val (D : Loc X 𝒱 𝒢) : Tg 𝒢 → Prop
  | .cum m => 1 ≤ m ∧ m ≤ D.L
  | .ball G j => G ∈ D.gr ∧ j < 4

/-- The smeared cumulative word in the slot `l`. -/
def wr (D : Loc X 𝒱 𝒢) (l : Fin 4) (w : List (ℕ × Bool)) : List ((ℕ → Fil 𝒱) × Bool) :=
  w.map fun q => (D.fam l (.cum q.1), q.2)

/-- **The cumulative history** in the slot `l`. -/
def hs (D : Loc X 𝒱 𝒢) (l : Fin 4) (w : List (ℕ × Bool)) : X := smw D.Pr D.P (D.wr l w) (D.z l)

theorem hs_nil (D : Loc X 𝒱 𝒢) (l : Fin 4) : D.hs l [] = D.z l := rfl

theorem hs_cons (D : Loc X 𝒱 𝒢) (l : Fin 4) (m : ℕ) (b : Bool) (w : List (ℕ × Bool)) :
    D.hs l ((m, b) :: w) = smr D.Pr D.P (D.fam l (.cum m)) b (D.hs l w) := rfl

/-- The sources in the slot `i`, of rank at most `R` and with vertex in `A`. -/
def srcs (D : Loc X 𝒱 𝒢) (i : Fin 4) (R : ℕ) (A : Set 𝒱) : Set X := {φ | ∃ ρ ≤ R, ∃ v ∈ A, φ ∈ D.So i ρ v}

/-- **The localized argument** in the slot `l`, for a leaf and a group: one smeared ball filter applied to the
cumulative history of the leaf.  The third slot has the first ball filter; the other three slots have the next ones. -/
def zf (D : Loc X 𝒱 𝒢) (lf : Leaf) (G : 𝒢) (l : Fin 4) : X :=
  smr D.Pr D.P (D.fam l (.ball G ((Equiv.swap (0 : Fin 4) (third lf.up lf.lo)).symm l).val)) true
    (D.hs l (lf.wd l))

end Loc

/-- The product of the norms in the slots other than `i` and `j`. -/
def oth (x : Fin 4 → X) (i j : Fin 4) : ℝ := ∏ k ∈ (univ.erase i).erase j, ‖x k‖

theorem oth_nonneg (x : Fin 4 → X) (i j : Fin 4) : 0 ≤ oth x i j := prod_nonneg fun _ _ => norm_nonneg _

theorem oth_le {x z : Fin 4 → X} (i j : Fin 4) (h : ∀ k, k ≠ i → k ≠ j → ‖x k‖ ≤ ‖z k‖) : oth x i j ≤ oth z i j :=
  prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk =>
    h k (ne_of_mem_erase (mem_of_mem_erase hk)) (ne_of_mem_erase hk)

theorem oth_mul (z : Fin 4 → X) {i j : Fin 4} (h : j ≠ i) : ‖z j‖ * oth z i j = ∏ k ∈ univ.erase i, ‖z k‖ :=
  mul_prod_erase (univ.erase i) (fun k => ‖z k‖) (mem_erase.2 ⟨h, mem_univ j⟩)

theorem all_mul (z : Fin 4 → X) (i : Fin 4) : ‖z i‖ * ∏ k ∈ univ.erase i, ‖z k‖ = ∏ k, ‖z k‖ :=
  mul_prod_erase univ (fun k => ‖z k‖) (mem_univ i)

/-- **The hypotheses at one cell.** -/
structure Loc.Ok (D : Loc X 𝒱 𝒢) (u₀ : Fin 4) (n : ℕ) (N : ℕ → ℝ) (τ τ₂ Hm : ℝ) : Prop where
  hP : 0 < D.P
  four : Four D.F
  ctr : Ctr D.Pr
  Npos : ∀ R, 0 < N R
  Nmono : Monotone N
  hτ : 0 ≤ τ
  hτ₂ : 0 ≤ τ₂
  /-- the outer primal expansions -/
  src : ∀ (f : Fil 𝒱) (y : X), Dom (D.srcs f.slot f.rank f.mask) (N f.rank * ‖y‖) (D.Pr f y)
  /-- the initial guard is a combination of original columns -/
  base : Dom (D.srcs u₀ 0 D.V) (N 0 * ‖D.z u₀‖) (D.z u₀)
  /-- the tests (13) -/
  test : ∀ (l : Fin 4) (t : Tg 𝒢), D.val t → ∀ p < D.P, ∀ w : List (ℕ × Bool), w.length ≤ n →
    (∀ q ∈ w, 1 ≤ q.1 ∧ q.1 ≤ D.L) → ∀ v, Pick D.P (D.wr l w) v → ∀ i : Fin 4, i ≠ l → ∀ ρ < D.trk t,
      ∀ a ∈ (D.fam l t p).mask, ∀ φ ∈ D.So i ρ a, ∀ x : Fin 4 → X,
        ‖D.F (Function.update (Function.update x i φ) l (ltr D.Pr (D.fam l t p) false (act D.Pr v (D.z l))))‖ ≤
          τ / N (D.trk t - 1) * ‖D.z l‖ * oth x i l
  /-- the pair mismatch, Lemma 6.1 -/
  mis : ∀ i j : Fin 4, i ≠ j → ∀ (ρ ρ' : ℕ) (a a' : 𝒱), 1 < D.d a a' → ∀ φ ∈ D.So i ρ a, ∀ φ' ∈ D.So j ρ' a',
    ∀ x : Fin 4 → X, ‖D.F (Function.update (Function.update x i φ) j φ')‖ ≤ τ₂ * oth x i j
  colr : ∀ v ∈ D.V, 1 ≤ D.col v ∧ D.col v ≤ D.L
  dself : ∀ v, D.d v v = 0
  cenm : ∀ v ∈ D.V, D.cen v ∈ D.gr
  cenc : ∀ v ∈ D.V, D.gc (D.cen v) = D.col v
  /-- Lemma 6.4 (1) -/
  incl : ∀ v ∈ D.V, ∀ w ∈ D.V, ∀ h : ℝ, 1 ≤ h → h ≤ Hm → D.d v w ≤ h → v ∈ D.Bm (D.cen w) h
  bmono : ∀ (G : 𝒢) (h h' : ℝ), h ≤ h' → D.Bm G h ⊆ D.Bm G h'
  /-- Lemma 6.4 (3) at the current cell -/
  sepr : ∀ G ∈ D.gr, ∀ G' ∈ D.gr, G ≠ G' → D.gc G = D.gc G' → ∀ h h' : ℝ, 1 ≤ h → h ≤ Hm → 1 ≤ h' → h' ≤ Hm →
    ∀ v ∈ D.Bm G h, ∀ v' ∈ D.Bm G' h', 1 < D.d v v'
  top : 20 * D.P * ((D.L : ℝ) + 1) + 31 * D.P ≤ Hm

variable {D : Loc X 𝒱 𝒢} {u₀ : Fin 4} {n : ℕ} {N : ℕ → ℝ} {τ τ₂ Hm : ℝ}

theorem hs_norm (h : D.Ok u₀ n N τ τ₂ Hm) (l : Fin 4) (w : List (ℕ × Bool)) : ‖D.hs l w‖ ≤ ‖D.z l‖ :=
  smw_norm h.ctr D.P (D.z l) (D.wr l w)

/-- **The tests hold for the smeared residuals of the smeared histories.** -/
theorem test_smr (h : D.Ok u₀ n N τ τ₂ Hm) {l : Fin 4} {t : Tg 𝒢} (ht : D.val t) {w : List (ℕ × Bool)}
    (hw : w.length ≤ n) (hwL : ∀ q ∈ w, 1 ≤ q.1 ∧ q.1 ≤ D.L) {i : Fin 4} (hi : i ≠ l) {ρ : ℕ} (hρ : ρ < D.trk t)
    {a : 𝒱} (ha : ∀ p < D.P, a ∈ (D.fam l t p).mask) {φ : X} (hφ : φ ∈ D.So i ρ a) (x : Fin 4 → X) :
    ‖D.F (Function.update (Function.update x i φ) l (smr D.Pr D.P (D.fam l t) false (D.hs l w)))‖ ≤
      τ / N (D.trk t - 1) * ‖D.z l‖ * oth x i l := by
  have hB : 0 ≤ τ / N (D.trk t - 1) * ‖D.z l‖ * oth x i l :=
    mul_nonneg (mul_nonneg (div_nonneg h.hτ (h.Npos _).le) (norm_nonneg _)) (oth_nonneg _ _ _)
  exact smw_test (P := D.P) (x := D.z l) D.Pr (h.four.lin (Function.update x i φ) l) hB (D.fam l t) false
    (D.wr l w) fun p hp v hv => h.test l t ht p hp w hw hwL v hv i hi ρ hρ a (ha p hp) φ hφ x

theorem pad_lt {p P : ℕ} (hp : p < P) : (p : ℝ) + 1 ≤ P := by exact_mod_cast hp

/-! ### The outer supports -/

/-- The upper guard is a combination of pure sources of rank at most `L - k + 1`, whose vertices are within
`10P(L - k + 1) + P` of a vertex of colour at most `k`. -/
theorem up_dom (h : D.Ok u₀ n N τ τ₂ Hm) {k : ℕ} {u : Fin 4} {lo : Option (Fin 4)} {B : Fin 4 → List (ℕ × Bool)}
    (hI : SInv D.L n u₀ 0 k k u lo B) :
    Dom (D.srcs u (D.L - k + 1) (D.U k (10 * D.P * ((D.L - k + 1 : ℕ) : ℝ) + D.P)))
      (N (D.L - k + 1) * ‖D.z u‖) (D.hs u (B u)) := by
  rcases hI.up with ⟨hk, hu, hB⟩ | ⟨_, w, hB⟩
  · rw [hB, D.hs_nil, hu]
    refine h.base.mono ?_ (mul_le_mul_of_nonneg_right (h.Nmono (Nat.zero_le _)) (norm_nonneg _))
    rintro φ ⟨ρ, hρ, v, hv, hφ⟩
    refine ⟨ρ, hρ.trans (Nat.zero_le _), v, ⟨hv, v, hv, ?_, ?_⟩, hφ⟩
    · rw [hk]
      exact (h.colr v hv).2
    · rw [h.dself]
      positivity
  · rw [hB, D.hs_cons, smr_apply]
    refine dom_avg (mul_nonneg (h.Npos _).le (norm_nonneg _)) fun p hp => ?_
    refine (h.src (D.fam u (.cum k) p) (D.hs u w)).mono ?_
      (mul_le_mul_of_nonneg_left (hs_norm h u w) (h.Npos _).le)
    rintro φ ⟨ρ, hρ, v, hv, hφ⟩
    refine ⟨ρ, hρ, v, D.U_mono k ?_ hv, hφ⟩
    have h1 := pad_lt hp
    linarith

/-- The first ball projection is a combination of pure sources of rank at most `L + 1` in one ball mask. -/
theorem ball_dom (h : D.Ok u₀ n N τ τ₂ Hm) (c : Fin 4) (G : 𝒢) (w : List (ℕ × Bool)) :
    Dom (D.srcs c (D.L + 1) (D.Bm G (20 * D.P * ((D.L : ℝ) + 1) + D.P))) (N (D.L + 1) * ‖D.z c‖)
      (smr D.Pr D.P (D.fam c (.ball G 0)) true (D.hs c w)) := by
  rw [smr_apply]
  refine dom_avg (mul_nonneg (h.Npos _).le (norm_nonneg _)) fun p hp => ?_
  refine (h.src (D.fam c (.ball G 0) p) (D.hs c w)).mono ?_
    (mul_le_mul_of_nonneg_left (hs_norm h c w) (h.Npos _).le)
  rintro φ ⟨ρ, hρ, v, hv, hφ⟩
  refine ⟨ρ, hρ, v, h.bmono G _ _ ?_ hv, hφ⟩
  have h1 := pad_lt hp
  rw [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  linarith

/-! ### Upper sources -/

/-- **Old upper sources** are killed by the lower residual guard: "every old source lies in all its residual masks and
has lower rank". -/
theorem old_bound (h : D.Ok u₀ n N τ τ₂ Hm) {k : ℕ} {u : Fin 4} {lo : Option (Fin 4)} {B : Fin 4 → List (ℕ × Bool)}
    (hI : SInv D.L n u₀ 0 k k u lo B) {ρ : ℕ} (hρ : ρ ≤ D.L - k + 1) {v : 𝒱}
    (hv : v ∈ D.U (k - 1) (10 * D.P * ((D.L - k + 1 : ℕ) : ℝ) + D.P)) {φ : X} (hφ : φ ∈ D.So u ρ v)
    {y : Fin 4 → X} (hy : ∀ s, lo = some s → y s = D.hs s (B s)) (hyz : ∀ l, l ≠ u → ‖y l‖ ≤ ‖D.z l‖) :
    ‖D.F (Function.update y u φ)‖ ≤ τ / N (D.L - k + 1) * ∏ l ∈ univ.erase u, ‖D.z l‖ := by
  obtain ⟨hvV, w₀, hw₀, hc₀, hd₀⟩ := hv
  have hc1 := (h.colr w₀ hw₀).1
  have hkL := hI.top
  rcases hI.low with ⟨_, hk⟩ | ⟨s, hs, hsu, h2, w, hw⟩
  · omega
  have hr : D.L - (k - 1) + 1 = (D.L - k + 1) + 1 := by omega
  have hys : y s = smr D.Pr D.P (D.fam s (.cum (k - 1))) false (D.hs s w) := by rw [hy s hs, hw, D.hs_cons]
  have hlen := hI.len s
  rw [hw, List.length_cons] at hlen
  have h1 := test_smr h (l := s) (t := .cum (k - 1)) (show 1 ≤ k - 1 ∧ k - 1 ≤ D.L by omega) (w := w) (by omega)
    (fun q hq => hI.lets s q (by rw [hw]; exact List.mem_cons_of_mem _ hq)) hsu.symm (ρ := ρ)
    (show ρ < D.L - (k - 1) + 1 by omega) (a := v)
    (fun p hp => by
      show v ∈ D.U (k - 1) (10 * D.P * ((D.L - (k - 1) + 1 : ℕ) : ℝ) + p + 1)
      refine ⟨hvV, w₀, hw₀, hc₀, hd₀.trans ?_⟩
      have h3 := pad_lt hp
      have h4 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have h5 : (0 : ℝ) ≤ D.P := Nat.cast_nonneg D.P
      rw [hr, Nat.cast_add (D.L - k + 1) 1, Nat.cast_one]
      nlinarith) hφ y
  rw [← hys] at h1
  have e1 : Function.update y u φ s = y s := Function.update_of_ne hsu φ y
  have e2 : Function.update (Function.update y u φ) s (y s) = Function.update y u φ := by
    rw [← e1, Function.update_eq_self]
  have e3 : D.trk (.cum (k - 1)) - 1 = D.L - k + 1 := by
    show D.L - (k - 1) + 1 - 1 = D.L - k + 1
    omega
  rw [e2, e3] at h1
  refine h1.trans ?_
  have hN : 0 ≤ τ / N (D.L - k + 1) := div_nonneg h.hτ (h.Npos _).le
  rw [mul_assoc, ← oth_mul D.z hsu]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (oth_le u s fun l hl _ => hyz l hl) (norm_nonneg _)) hN

/-- The finite sum of linear functionals. -/
theorem lin_sum {ι : Type*} (s : Finset ι) (T : ι → X →ₗ[ℂ] ℂ) (x : X) : (∑ i ∈ s, T i) x = ∑ i ∈ s, T i x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    first
      | done
      | rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    first
      | done
      | rfl

/-- **New upper sources** belong to one current group `G₀` of the colour `k`: the residual of the first ball projection
of `G₀` is tested with this source, and the ball projections of the other groups are separated from it. -/
theorem new_bound (h : D.Ok u₀ n N τ τ₂ Hm) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ D.L) {u c : Fin 4} (huc : u ≠ c)
    {w : List (ℕ × Bool)} (hw : w.length ≤ n) (hwL : ∀ q ∈ w, 1 ≤ q.1 ∧ q.1 ≤ D.L) {ρ : ℕ}
    (hρ : ρ ≤ D.L - k + 1) {v v₁ : 𝒱} (hv : v ∈ D.V) (hv₁ : v₁ ∈ D.V) (hcol : D.col v₁ = k)
    (hd : D.d v v₁ ≤ 10 * D.P * ((D.L - k + 1 : ℕ) : ℝ) + D.P) {φ : X} (hφ : φ ∈ D.So u ρ v) {x : Fin 4 → X}
    (hxz : ∀ l, l ≠ u → ‖x l‖ ≤ ‖D.z l‖) (hxc : x c = D.hs c w) :
    ‖D.F (Function.update x u φ) - ∑ G ∈ D.gr.filter (fun G => D.gc G = k),
        D.F (Function.update (Function.update x u φ) c (smr D.Pr D.P (D.fam c (.ball G 0)) true (x c)))‖ ≤
      (τ / N (D.L - k + 1) + D.gr.card * (τ₂ * N (D.L + 1))) * ∏ l ∈ univ.erase u, ‖D.z l‖ := by
  obtain ⟨M, hM⟩ : ∃ M, M = ∏ l ∈ univ.erase u, ‖D.z l‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact prod_nonneg fun _ _ => norm_nonneg _
  have hP0 : (1 : ℝ) ≤ D.P := by exact_mod_cast h.hP
  have hL0 : (0 : ℝ) ≤ D.L := Nat.cast_nonneg _
  have hPL : (0 : ℝ) ≤ (D.P : ℝ) * D.L := mul_nonneg (by linarith) hL0
  have hr : ((D.L - k + 1 : ℕ) : ℝ) ≤ D.L := by exact_mod_cast (by omega : D.L - k + 1 ≤ D.L)
  have hoth : ‖D.z c‖ * oth x u c ≤ M := by
    rw [hM, ← oth_mul D.z huc.symm]
    exact mul_le_mul_of_nonneg_left (oth_le u c fun l hl _ => hxz l hl) (norm_nonneg _)
  have hpad : D.d v v₁ ≤ 20 * D.P * ((D.L : ℝ) + 1) := by
    refine hd.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hr (by linarith : (0 : ℝ) ≤ 10 * D.P)
    nlinarith [hPL]
  obtain ⟨G₀, hG₀⟩ : ∃ G₀, G₀ = D.cen v₁ := ⟨_, rfl⟩
  have hG₀g : G₀ ∈ D.gr := by
    rw [hG₀]
    exact h.cenm v₁ hv₁
  have hG₀k : D.gc G₀ = k := by rw [hG₀, h.cenc v₁ hv₁, hcol]
  obtain ⟨gk, hgk⟩ : ∃ gk, gk = D.gr.filter fun G => D.gc G = k := ⟨_, rfl⟩
  have hG₀m : G₀ ∈ gk := by
    rw [hgk]
    exact mem_filter.2 ⟨hG₀g, hG₀k⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = h.four.lin (Function.update x u φ) c := ⟨_, rfl⟩
  have hΛe : ∀ y, D.F (Function.update (Function.update x u φ) c y) = Λ y := fun y => by
    rw [hΛ, h.four.lin_apply]
  have hΛc : D.F (Function.update x u φ) = Λ (x c) := by
    have e : Function.update x u φ c = x c := Function.update_of_ne huc.symm φ x
    rw [hΛ, ← e, h.four.lin_self]
  obtain ⟨Lg, hLg⟩ : ∃ Lg : 𝒢 → X, Lg = fun G => smr D.Pr D.P (D.fam c (.ball G 0)) true (x c) := ⟨_, rfl⟩
  have hLge : ∀ G, smr D.Pr D.P (D.fam c (.ball G 0)) true (x c) = Lg G := fun G => by rw [hLg]
  rw [← hgk, ← hM, hΛc]
  simp only [hLge, hΛe]
  -- the matching group
  have t1 : ‖Λ (x c - Lg G₀)‖ ≤ τ / N (D.L - k + 1) * M := by
    have e1 : x c - Lg G₀ = smr D.Pr D.P (D.fam c (.ball G₀ 0)) false (D.hs c w) := by
      rw [← hLge, smr_compl D.Pr h.hP, hxc]
    have h1 := test_smr h (l := c) (t := .ball G₀ 0) (show G₀ ∈ D.gr ∧ 0 < 4 from ⟨hG₀g, by norm_num⟩) hw hwL huc
      (ρ := ρ) (show ρ < D.L + 1 + 0 by omega) (a := v)
      (fun p hp => by
        show v ∈ D.Bm G₀ (20 * D.P * ((D.L : ℝ) + 1) + 10 * ((0 : ℕ) : ℝ) * D.P + p + 1)
        have h3 := pad_lt hp
        have h4 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        have h5 : 0 ≤ 20 * (D.P : ℝ) * ((D.L : ℝ) + 1) := by positivity
        have h6 := h.top
        rw [hG₀, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        exact h.incl v hv v₁ hv₁ _ (by linarith) (by linarith) (by linarith)) hφ x
    rw [e1, ← hΛe]
    refine h1.trans ?_
    have e2 : D.trk (.ball G₀ 0) - 1 = D.L := by
      show D.L + 1 + 0 - 1 = D.L
      omega
    rw [e2, mul_assoc]
    refine mul_le_mul ?_ hoth (mul_nonneg (norm_nonneg _) (oth_nonneg _ _ _)) (div_nonneg h.hτ (h.Npos _).le)
    exact div_le_div_of_nonneg_left h.hτ (h.Npos _) (h.Nmono (by omega))
  -- the other groups
  have t2 : ∀ G ∈ gk.erase G₀, ‖Λ (Lg G)‖ ≤ τ₂ * N (D.L + 1) * M := by
    intro G hG
    have hne : G₀ ≠ G := (ne_of_mem_erase hG).symm
    have hGk := mem_of_mem_erase hG
    rw [hgk] at hGk
    obtain ⟨hGg, hGc⟩ := mem_filter.1 hGk
    have h1 : 1 ≤ 20 * (D.P : ℝ) * ((D.L : ℝ) + 1) + D.P := by nlinarith [hPL]
    have h2 : 20 * (D.P : ℝ) * ((D.L : ℝ) + 1) + D.P ≤ Hm := by linarith [h.top]
    have hvG : v ∈ D.Bm G₀ (20 * D.P * ((D.L : ℝ) + 1) + D.P) := by
      rw [hG₀]
      exact h.incl v hv v₁ hv₁ _ h1 h2 (by linarith)
    have h3 := ball_dom h c G w Λ (τ₂ * oth x u c) (mul_nonneg h.hτ₂ (oth_nonneg _ _ _)) (by
      rintro φ' ⟨ρ', _, v', hv', hφ'⟩
      rw [← hΛe]
      exact h.mis u c huc ρ ρ' v v' (h.sepr G₀ hG₀g G hGg hne (hG₀k.trans hGc.symm) _ _ h1 h2 h1 h2 v hvG v' hv')
        φ hφ φ' hφ' x)
    rw [← hxc, hLge] at h3
    refine h3.trans ?_
    calc N (D.L + 1) * ‖D.z c‖ * (τ₂ * oth x u c) = τ₂ * N (D.L + 1) * (‖D.z c‖ * oth x u c) := by ring
      _ ≤ τ₂ * N (D.L + 1) * M := mul_le_mul_of_nonneg_left hoth (mul_nonneg h.hτ₂ (h.Npos _).le)
  have e3 : Λ (x c) - ∑ G ∈ gk, Λ (Lg G) = Λ (x c - Lg G₀) - ∑ G ∈ gk.erase G₀, Λ (Lg G) := by
    rw [← add_sum_erase gk (fun G => Λ (Lg G)) hG₀m, map_sub]
    ring
  have hcard : ((gk.erase G₀).card : ℝ) ≤ D.gr.card := by
    have h1 : (gk.erase G₀).card ≤ D.gr.card := by
      refine (card_erase_le).trans ?_
      rw [hgk]
      exact card_filter_le _ _
    exact_mod_cast h1
  have hT : 0 ≤ τ₂ * N (D.L + 1) * M := mul_nonneg (mul_nonneg h.hτ₂ (h.Npos _).le) hM0
  rw [e3]
  calc ‖Λ (x c - Lg G₀) - ∑ G ∈ gk.erase G₀, Λ (Lg G)‖ ≤ ‖Λ (x c - Lg G₀)‖ + ‖∑ G ∈ gk.erase G₀, Λ (Lg G)‖ :=
        norm_sub_le _ _
    _ ≤ τ / N (D.L - k + 1) * M + ∑ G ∈ gk.erase G₀, ‖Λ (Lg G)‖ := add_le_add t1 (norm_sum_le _ _)
    _ ≤ τ / N (D.L - k + 1) * M + ∑ _G ∈ gk.erase G₀, τ₂ * N (D.L + 1) * M := add_le_add le_rfl (sum_le_sum t2)
    _ = τ / N (D.L - k + 1) * M + (gk.erase G₀).card * (τ₂ * N (D.L + 1) * M) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ τ / N (D.L - k + 1) * M + D.gr.card * (τ₂ * N (D.L + 1) * M) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hT)
    _ = (τ / N (D.L - k + 1) + D.gr.card * (τ₂ * N (D.L + 1))) * M := by ring

/-! ### Insertion of the first ball projection -/

/-- **The first ball projection, summed over the current groups of the colour `k`, can be inserted in the third
slot.** -/
theorem step_one (h : D.Ok u₀ n N τ τ₂ Hm) {k : ℕ} {u : Fin 4} {lo : Option (Fin 4)} {B : Fin 4 → List (ℕ × Bool)}
    (hI : SInv D.L n u₀ 0 k k u lo B) {x : Fin 4 → X} (hx : ∀ l, x l = D.hs l (B l)) :
    ‖D.F x - ∑ G ∈ D.gr.filter (fun G => D.gc G = k), D.F (Function.update x (third u lo)
        (smr D.Pr D.P (D.fam (third u lo) (.ball G 0)) true (x (third u lo))))‖ ≤
      ((1 + D.gr.card) * τ + D.gr.card * (τ₂ * N (D.L + 1) ^ 2)) * ∏ l, ‖D.z l‖ := by
  obtain ⟨c, hc⟩ : ∃ c, c = third u lo := ⟨_, rfl⟩
  have huc : u ≠ c := by
    rw [hc]
    exact (third_ne u lo).symm
  have hcl : ∀ s, lo = some s → s ≠ c := fun s hs hh => third_lo u lo (by rw [← hc, ← hh, hs])
  rw [← hc]
  have hxz : ∀ l, ‖x l‖ ≤ ‖D.z l‖ := fun l => by
    rw [hx]
    exact hs_norm h l (B l)
  obtain ⟨gk, hgk⟩ : ∃ gk, gk = D.gr.filter fun G => D.gc G = k := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∏ l ∈ univ.erase u, ‖D.z l‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact prod_nonneg fun _ _ => norm_nonneg _
  obtain ⟨Lg, hLg⟩ : ∃ Lg : 𝒢 → X, Lg = fun G => smr D.Pr D.P (D.fam c (.ball G 0)) true (x c) := ⟨_, rfl⟩
  have hLge : ∀ G, smr D.Pr D.P (D.fam c (.ball G 0)) true (x c) = Lg G := fun G => by rw [hLg]
  have hLz : ∀ G, ‖Lg G‖ ≤ ‖D.z c‖ := fun G => by
    rw [← hLge]
    exact (smr_norm h.ctr D.P _ true _).trans (hxz c)
  rw [← hgk]
  simp only [hLge]
  -- the functional of the upper slot
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : X →ₗ[ℂ] ℂ, Λ = h.four.lin x u - ∑ G ∈ gk, h.four.lin (Function.update x c (Lg G)) u :=
    ⟨_, rfl⟩
  have hΛe : ∀ y, Λ y = D.F (Function.update x u y) -
      ∑ G ∈ gk, D.F (Function.update (Function.update x c (Lg G)) u y) := fun y => by
    have e1 := lin_sum gk (fun G => h.four.lin (Function.update x c (Lg G)) u) y
    rw [hΛ]
    show h.four.lin x u y - (∑ G ∈ gk, h.four.lin (Function.update x c (Lg G)) u) y = _
    rw [e1]
    first
      | done
      | rfl
  have hΛx : Λ (x u) = D.F x - ∑ G ∈ gk, D.F (Function.update x c (Lg G)) := by
    rw [hΛe, Function.update_eq_self]
    congr 1
    refine sum_congr rfl fun G _ => ?_
    have e : Function.update x c (Lg G) u = x u := Function.update_of_ne huc (Lg G) x
    rw [← e, Function.update_eq_self]
  have hNr : 0 ≤ τ / N (D.L - k + 1) := div_nonneg h.hτ (h.Npos _).le
  have hg0 : (0 : ℝ) ≤ D.gr.card := Nat.cast_nonneg _
  have hgkc : (gk.card : ℝ) ≤ D.gr.card := by
    rw [hgk]
    exact_mod_cast card_filter_le _ _
  have hτN : 0 ≤ τ₂ * N (D.L + 1) := mul_nonneg h.hτ₂ (h.Npos _).le
  -- the bound on the sources
  have key : ∀ φ ∈ D.srcs u (D.L - k + 1) (D.U k (10 * D.P * ((D.L - k + 1 : ℕ) : ℝ) + D.P)),
      ‖Λ φ‖ ≤ ((1 + D.gr.card) * (τ / N (D.L - k + 1)) + D.gr.card * (τ₂ * N (D.L + 1))) * M := by
    rintro φ ⟨ρ, hρ, v, ⟨hvV, v₁, hv₁, hc₁, hd₁⟩, hφ⟩
    rw [hΛe]
    by_cases hold : v ∈ D.U (k - 1) (10 * D.P * ((D.L - k + 1 : ℕ) : ℝ) + D.P)
    · have b1 := old_bound h hI hρ hold hφ (y := x) (fun s _ => hx s) fun l _ => hxz l
      have b2 : ∀ G ∈ gk, ‖D.F (Function.update (Function.update x c (Lg G)) u φ)‖ ≤
          τ / N (D.L - k + 1) * M := by
        intro G _
        rw [hM]
        refine old_bound h hI hρ hold hφ (fun s hs => ?_) fun l _ => ?_
        · rw [Function.update_of_ne (hcl s hs)]
          exact hx s
        · by_cases hl : l = c
          · rw [hl, Function.update_self]
            exact hLz G
          · rw [Function.update_of_ne hl]
            exact hxz l
      rw [← hM] at b1
      have hTM : 0 ≤ τ / N (D.L - k + 1) * M := mul_nonneg hNr hM0
      calc _ ≤ ‖D.F (Function.update x u φ)‖ +
            ‖∑ G ∈ gk, D.F (Function.update (Function.update x c (Lg G)) u φ)‖ := norm_sub_le _ _
        _ ≤ τ / N (D.L - k + 1) * M + ∑ _G ∈ gk, τ / N (D.L - k + 1) * M :=
            add_le_add b1 ((norm_sum_le _ _).trans (sum_le_sum b2))
        _ = τ / N (D.L - k + 1) * M + gk.card * (τ / N (D.L - k + 1) * M) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ τ / N (D.L - k + 1) * M + D.gr.card * (τ / N (D.L - k + 1) * M) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hgkc hTM)
        _ = (1 + D.gr.card) * (τ / N (D.L - k + 1)) * M := by ring
        _ ≤ ((1 + D.gr.card) * (τ / N (D.L - k + 1)) + D.gr.card * (τ₂ * N (D.L + 1))) * M :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hg0 hτN)) hM0
    · -- the near vertex has the colour `k`
      have hcol : D.col v₁ = k := by
        by_contra hne
        exact hold ⟨hvV, v₁, hv₁, by omega, hd₁⟩
      have hlen := hI.len c
      have b1 := new_bound h hI.one hI.top huc (w := B c) (by omega) (hI.lets c) hρ hvV hv₁ hcol hd₁ hφ
        (x := x) (fun l _ => hxz l) (hx c)
      rw [← hgk, ← hM] at b1
      simp only [hLge] at b1
      have e : ∀ G, Function.update (Function.update x c (Lg G)) u φ =
          Function.update (Function.update x u φ) c (Lg G) := fun G => Function.update_comm huc.symm (Lg G) φ x
      simp only [e]
      refine b1.trans (mul_le_mul_of_nonneg_right ?_ hM0)
      nlinarith [mul_nonneg hg0 hNr]
  have hNr0 := h.Npos (D.L - k + 1)
  have hNN : N (D.L - k + 1) ≤ N (D.L + 1) := h.Nmono (by omega)
  have hB0 : 0 ≤ ((1 + D.gr.card) * (τ / N (D.L - k + 1)) + D.gr.card * (τ₂ * N (D.L + 1))) * M :=
    mul_nonneg (add_nonneg (mul_nonneg (by linarith) hNr) (mul_nonneg hg0 hτN)) hM0
  have fin := up_dom h hI Λ _ hB0 key
  rw [← hx u, hΛx] at fin
  refine fin.trans ?_
  have hPi : ‖D.z u‖ * M = ∏ l, ‖D.z l‖ := by
    rw [hM]
    exact all_mul D.z u
  have hPi0 : 0 ≤ ∏ l, ‖D.z l‖ := prod_nonneg fun _ _ => norm_nonneg _
  have e1 : N (D.L - k + 1) * (τ / N (D.L - k + 1)) = τ := mul_div_cancel₀ _ hNr0.ne'
  calc N (D.L - k + 1) * ‖D.z u‖ *
        (((1 + D.gr.card) * (τ / N (D.L - k + 1)) + D.gr.card * (τ₂ * N (D.L + 1))) * M) =
        ((1 + D.gr.card) * (N (D.L - k + 1) * (τ / N (D.L - k + 1))) +
          D.gr.card * (τ₂ * (N (D.L + 1) * N (D.L - k + 1)))) * (‖D.z u‖ * M) := by ring
    _ = ((1 + D.gr.card) * τ + D.gr.card * (τ₂ * (N (D.L + 1) * N (D.L - k + 1)))) * ∏ l, ‖D.z l‖ := by
        rw [e1, hPi]
    _ ≤ ((1 + D.gr.card) * τ + D.gr.card * (τ₂ * N (D.L + 1) ^ 2)) * ∏ l, ‖D.z l‖ := by
        refine mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ h.hτ₂) hg0)) hPi0
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hNN (h.Npos _).le

/-! ### Postcomposition of the other slots -/

/-- **One postcomposition**: "The first ball source has lower rank than each new target, and its mask is contained in all
the new target masks.  Thus (13) bounds each residual insertion." -/
theorem post (h : D.Ok u₀ n N τ τ₂ Hm) {G : 𝒢} (hG : G ∈ D.gr) {c s : Fin 4} (hsc : s ≠ c) {j : ℕ} (hj : 1 ≤ j)
    (hj4 : j < 4) {w w' : List (ℕ × Bool)} (hw : w.length ≤ n) (hwL : ∀ q ∈ w, 1 ≤ q.1 ∧ q.1 ≤ D.L)
    {y : Fin 4 → X} (hyc : y c = smr D.Pr D.P (D.fam c (.ball G 0)) true (D.hs c w')) (hys : y s = D.hs s w)
    (hyz : ∀ l, ‖y l‖ ≤ ‖D.z l‖) :
    ‖D.F y - D.F (Function.update y s (smr D.Pr D.P (D.fam s (.ball G j)) true (D.hs s w)))‖ ≤
      τ * ∏ l, ‖D.z l‖ := by
  obtain ⟨R, hR⟩ : ∃ R, R = smr D.Pr D.P (D.fam s (.ball G j)) false (D.hs s w) := ⟨_, rfl⟩
  have e1 : D.F y - D.F (Function.update y s (smr D.Pr D.P (D.fam s (.ball G j)) true (D.hs s w))) =
      D.F (Function.update y s R) := by
    rw [hR, ← smr_compl D.Pr h.hP, h.four.sub, ← hys, Function.update_eq_self]
  have hNL := h.Npos (D.L + 1)
  have key : ∀ φ ∈ D.srcs c (D.L + 1) (D.Bm G (20 * D.P * ((D.L : ℝ) + 1) + D.P)),
      ‖h.four.lin (Function.update y s R) c φ‖ ≤ τ / N (D.L + 1) * ∏ l ∈ univ.erase c, ‖D.z l‖ := by
    rintro φ ⟨ρ, hρ, v, hv, hφ⟩
    rw [h.four.lin_apply, Function.update_comm hsc R φ y, hR]
    have h1 := test_smr h (l := s) (t := .ball G j) (show G ∈ D.gr ∧ j < 4 from ⟨hG, hj4⟩) hw hwL hsc.symm (ρ := ρ)
      (show ρ < D.L + 1 + j by omega) (a := v)
      (fun p hp => by
        show v ∈ D.Bm G (20 * D.P * ((D.L : ℝ) + 1) + 10 * (j : ℝ) * D.P + p + 1)
        refine h.bmono G _ _ ?_ hv
        have h4 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        have h5 : (0 : ℝ) ≤ D.P := Nat.cast_nonneg D.P
        have h6 : (1 : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith [mul_nonneg (sub_nonneg.2 h6) h5]) hφ y
    refine h1.trans ?_
    have e2 : D.trk (.ball G j) - 1 = D.L + j := by
      show D.L + 1 + j - 1 = D.L + j
      omega
    rw [e2, mul_assoc, ← oth_mul D.z hsc]
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left (oth_le c s fun l _ _ => hyz l) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (oth_nonneg _ _ _)) (div_nonneg h.hτ hNL.le)
    exact div_le_div_of_nonneg_left h.hτ hNL (h.Nmono (by omega))
  have hB : 0 ≤ τ / N (D.L + 1) * ∏ l ∈ univ.erase c, ‖D.z l‖ :=
    mul_nonneg (div_nonneg h.hτ hNL.le) (prod_nonneg fun _ _ => norm_nonneg _)
  have fin := ball_dom h c G w' (h.four.lin (Function.update y s R) c) _ hB key
  have e3 : Function.update y s R c = y c := Function.update_of_ne hsc.symm R y
  rw [← hyc, ← e3, h.four.lin_self] at fin
  rw [e1]
  refine fin.trans (le_of_eq ?_)
  have e4 : N (D.L + 1) * (τ / N (D.L + 1)) = τ := mul_div_cancel₀ _ hNL.ne'
  calc N (D.L + 1) * ‖D.z c‖ * (τ / N (D.L + 1) * ∏ l ∈ univ.erase c, ‖D.z l‖) =
        N (D.L + 1) * (τ / N (D.L + 1)) * (‖D.z c‖ * ∏ l ∈ univ.erase c, ‖D.z l‖) := by ring
    _ = τ * ∏ l, ‖D.z l‖ := by rw [e4, all_mul]

/-- The three postcompositions in one group. -/
theorem post_all (h : D.Ok u₀ n N τ τ₂ Hm) {lf : Leaf} (hI : SInv D.L n u₀ 0 lf.col lf.col lf.up lf.lo lf.wd)
    {G : 𝒢} (hG : G ∈ D.gr) {x : Fin 4 → X} (hx : ∀ l, x l = D.hs l (lf.wd l)) :
    ‖D.F (Function.update x (third lf.up lf.lo) (smr D.Pr D.P (D.fam (third lf.up lf.lo) (.ball G 0)) true
        (x (third lf.up lf.lo)))) - D.F (D.zf lf G)‖ ≤ 3 * τ * ∏ l, ‖D.z l‖ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ = Equiv.swap (0 : Fin 4) (third lf.up lf.lo) := ⟨_, rfl⟩
  have hσ0 : σ 0 = third lf.up lf.lo := by
    rw [hσ]
    exact Equiv.swap_apply_left 0 _
  have hzf : ∀ i : Fin 4, D.zf lf G (σ i) =
      smr D.Pr D.P (D.fam (σ i) (.ball G i.val)) true (D.hs (σ i) (lf.wd (σ i))) := by
    intro i
    have e : (Equiv.swap (0 : Fin 4) (third lf.up lf.lo)).symm (σ i) = i := by
      rw [← hσ]
      exact σ.symm_apply_apply i
    unfold Loc.zf
    rw [e]
  have hne : ∀ {i j : Fin 4}, i ≠ j → σ i ≠ σ j := fun hij hh => hij (σ.injective hh)
  have hlen : ∀ l, (lf.wd l).length ≤ n := fun l => by
    have := hI.len l
    omega
  have hhz : ∀ l, ‖D.hs l (lf.wd l)‖ ≤ ‖D.z l‖ := fun l => hs_norm h l _
  have hzz : ∀ l, ‖D.zf lf G l‖ ≤ ‖D.z l‖ := fun l => (smr_norm h.ctr D.P _ true _).trans (hhz l)
  rw [← hσ0, hx (σ 0)]
  -- the successive arguments
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = Function.update x (σ 0) (D.zf lf G (σ 0)) := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = Function.update y₀ (σ 1) (D.zf lf G (σ 1)) := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, y₂ = Function.update y₁ (σ 2) (D.zf lf G (σ 2)) := ⟨_, rfl⟩
  obtain ⟨y₃, hy₃⟩ : ∃ y₃, y₃ = Function.update y₂ (σ 3) (D.zf lf G (σ 3)) := ⟨_, rfl⟩
  have v0 : ∀ i : Fin 4, i ≠ 0 → y₀ (σ i) = D.hs (σ i) (lf.wd (σ i)) := fun i hi => by
    rw [hy₀, Function.update_of_ne (hne hi), hx]
  have w0 : y₀ (σ 0) = D.zf lf G (σ 0) := by rw [hy₀, Function.update_self]
  have v1 : ∀ i : Fin 4, i ≠ 1 → y₁ (σ i) = y₀ (σ i) := fun i hi => by
    rw [hy₁, Function.update_of_ne (hne hi)]
  have w1 : y₁ (σ 1) = D.zf lf G (σ 1) := by rw [hy₁, Function.update_self]
  have v2 : ∀ i : Fin 4, i ≠ 2 → y₂ (σ i) = y₁ (σ i) := fun i hi => by
    rw [hy₂, Function.update_of_ne (hne hi)]
  have w2 : y₂ (σ 2) = D.zf lf G (σ 2) := by rw [hy₂, Function.update_self]
  have v3 : ∀ i : Fin 4, i ≠ 3 → y₃ (σ i) = y₂ (σ i) := fun i hi => by
    rw [hy₃, Function.update_of_ne (hne hi)]
  have w3 : y₃ (σ 3) = D.zf lf G (σ 3) := by rw [hy₃, Function.update_self]
  have b0 : ∀ l, ‖y₀ l‖ ≤ ‖D.z l‖ := fun l => by
    obtain ⟨i, rfl⟩ := σ.surjective l
    by_cases hi : i = 0
    · rw [hi, w0]
      exact hzz _
    · rw [v0 i hi]
      exact hhz _
  have b1 : ∀ l, ‖y₁ l‖ ≤ ‖D.z l‖ := fun l => by
    obtain ⟨i, rfl⟩ := σ.surjective l
    by_cases hi : i = 1
    · rw [hi, w1]
      exact hzz _
    · rw [v1 i hi]
      exact b0 _
  have b2 : ∀ l, ‖y₂ l‖ ≤ ‖D.z l‖ := fun l => by
    obtain ⟨i, rfl⟩ := σ.surjective l
    by_cases hi : i = 2
    · rw [hi, w2]
      exact hzz _
    · rw [v2 i hi]
      exact b1 _
  have z0 := hzf 0
  have z1 := hzf 1
  have z2 := hzf 2
  have z3 := hzf 3
  -- the three steps
  have s1 := post h hG (c := σ 0) (s := σ 1) (hne (by decide)) (j := 1) le_rfl (by norm_num) (w := lf.wd (σ 1))
    (w' := lf.wd (σ 0)) (hlen _) (hI.lets _) (y := y₀) (w0.trans z0) (v0 1 (by decide)) b0
  have s2 := post h hG (c := σ 0) (s := σ 2) (hne (by decide)) (j := 2) (by norm_num) (by norm_num)
    (w := lf.wd (σ 2)) (w' := lf.wd (σ 0)) (hlen _) (hI.lets _) (y := y₁)
    (((v1 0 (by decide)).trans w0).trans z0) ((v1 2 (by decide)).trans (v0 2 (by decide))) b1
  have s3 := post h hG (c := σ 0) (s := σ 3) (hne (by decide)) (j := 3) (by norm_num) (by norm_num)
    (w := lf.wd (σ 3)) (w' := lf.wd (σ 0)) (hlen _) (hI.lets _) (y := y₂)
    ((((v2 0 (by decide)).trans (v1 0 (by decide))).trans w0).trans z0)
    (((v2 3 (by decide)).trans (v1 3 (by decide))).trans (v0 3 (by decide))) b2
  have t1 : Function.update y₀ (σ 1) (smr D.Pr D.P (D.fam (σ 1) (.ball G 1)) true (D.hs (σ 1) (lf.wd (σ 1)))) =
      y₁ := by
    rw [hy₁]
    exact congrArg (Function.update y₀ (σ 1)) z1.symm
  have t2 : Function.update y₁ (σ 2) (smr D.Pr D.P (D.fam (σ 2) (.ball G 2)) true (D.hs (σ 2) (lf.wd (σ 2)))) =
      y₂ := by
    rw [hy₂]
    exact congrArg (Function.update y₁ (σ 2)) z2.symm
  have t3 : Function.update y₂ (σ 3) (smr D.Pr D.P (D.fam (σ 3) (.ball G 3)) true (D.hs (σ 3) (lf.wd (σ 3)))) =
      y₃ := by
    rw [hy₃]
    exact congrArg (Function.update y₂ (σ 3)) z3.symm
  rw [t1] at s1
  rw [t2] at s2
  rw [t3] at s3
  have e3 : y₃ = D.zf lf G := by
    funext l
    obtain ⟨i, rfl⟩ := σ.surjective l
    by_cases h3 : i = 3
    · rw [h3, w3]
    by_cases h2 : i = 2
    · rw [h2, v3 2 (by decide), w2]
    by_cases h1 : i = 1
    · rw [h1, v3 1 (by decide), v2 1 (by decide), w1]
    have h0 : i = 0 := by
      have := i.isLt
      have h1' : i.val ≠ 1 := fun hh => h1 (Fin.ext hh)
      have h2' : i.val ≠ 2 := fun hh => h2 (Fin.ext hh)
      have h3' : i.val ≠ 3 := fun hh => h3 (Fin.ext hh)
      exact Fin.ext (show i.val = 0 by omega)
    rw [h0, v3 0 (by decide), v2 0 (by decide), v1 0 (by decide), w0]
  have e0 : Function.update x (σ 0) (smr D.Pr D.P (D.fam (σ 0) (.ball G 0)) true (D.hs (σ 0) (lf.wd (σ 0)))) =
      y₀ := by
    rw [hy₀]
    exact congrArg (Function.update x (σ 0)) z0.symm
  rw [e0, ← e3]
  have e : D.F y₀ - D.F y₃ = (D.F y₀ - D.F y₁) + (D.F y₁ - D.F y₂) + (D.F y₂ - D.F y₃) := by ring
  rw [e]
  calc _ ≤ ‖D.F y₀ - D.F y₁‖ + ‖D.F y₁ - D.F y₂‖ + ‖D.F y₂ - D.F y₃‖ := norm_add₃_le
    _ ≤ τ * ∏ l, ‖D.z l‖ + τ * ∏ l, ‖D.z l‖ + τ * ∏ l, ‖D.z l‖ := add_le_add (add_le_add s1 s2) s3
    _ = 3 * τ * ∏ l, ‖D.z l‖ := by ring

/-! ### One leaf, and one cell -/

/-- **One leaf**: "this yields an identity, with small error, in which …". -/
theorem leaf_bound (h : D.Ok u₀ n N τ τ₂ Hm) {lf : Leaf} (hI : SInv D.L n u₀ 0 lf.col lf.col lf.up lf.lo lf.wd) :
    ‖(D.F fun l => D.hs l (lf.wd l)) - ∑ G ∈ D.gr.filter (fun G => D.gc G = lf.col), D.F (D.zf lf G)‖ ≤
      ((1 + 4 * D.gr.card) * τ + D.gr.card * (τ₂ * N (D.L + 1) ^ 2)) * ∏ l, ‖D.z l‖ := by
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → X, x = fun l => D.hs l (lf.wd l) := ⟨_, rfl⟩
  have hxe : ∀ l, x l = D.hs l (lf.wd l) := fun l => by rw [hx]
  rw [← hx]
  obtain ⟨gk, hgk⟩ : ∃ gk, gk = D.gr.filter fun G => D.gc G = lf.col := ⟨_, rfl⟩
  have a1 := step_one h hI hxe
  have a2 : ∀ G ∈ gk, ‖D.F (Function.update x (third lf.up lf.lo) (smr D.Pr D.P
      (D.fam (third lf.up lf.lo) (.ball G 0)) true (x (third lf.up lf.lo)))) - D.F (D.zf lf G)‖ ≤
        3 * τ * ∏ l, ‖D.z l‖ := fun G hG => by
    rw [hgk] at hG
    exact post_all h hI (mem_filter.1 hG).1 hxe
  rw [← hgk] at a1 ⊢
  obtain ⟨Y, hY⟩ : ∃ Y : 𝒢 → ℂ, Y = fun G => D.F (Function.update x (third lf.up lf.lo) (smr D.Pr D.P
      (D.fam (third lf.up lf.lo) (.ball G 0)) true (x (third lf.up lf.lo)))) := ⟨_, rfl⟩
  have hYe : ∀ G, D.F (Function.update x (third lf.up lf.lo) (smr D.Pr D.P
      (D.fam (third lf.up lf.lo) (.ball G 0)) true (x (third lf.up lf.lo)))) = Y G := fun G => by rw [hY]
  simp only [hYe] at a1 a2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ l, ‖D.z l‖ := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact prod_nonneg fun _ _ => norm_nonneg _
  rw [← hQ] at a1 a2 ⊢
  have hgkc : (gk.card : ℝ) ≤ D.gr.card := by
    rw [hgk]
    exact_mod_cast card_filter_le _ _
  have h3 : 0 ≤ 3 * τ * Q := mul_nonneg (mul_nonneg (by norm_num) h.hτ) hQ0
  have e : D.F x - ∑ G ∈ gk, D.F (D.zf lf G) = (D.F x - ∑ G ∈ gk, Y G) + ∑ G ∈ gk, (Y G - D.F (D.zf lf G)) := by
    rw [sum_sub_distrib]
    ring
  rw [e]
  calc _ ≤ ‖D.F x - ∑ G ∈ gk, Y G‖ + ‖∑ G ∈ gk, (Y G - D.F (D.zf lf G))‖ := norm_add_le _ _
    _ ≤ ((1 + D.gr.card) * τ + D.gr.card * (τ₂ * N (D.L + 1) ^ 2)) * Q + ∑ _G ∈ gk, 3 * τ * Q :=
        add_le_add a1 ((norm_sum_le _ _).trans (sum_le_sum a2))
    _ = ((1 + D.gr.card) * τ + D.gr.card * (τ₂ * N (D.L + 1) ^ 2)) * Q + gk.card * (3 * τ * Q) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((1 + D.gr.card) * τ + D.gr.card * (τ₂ * N (D.L + 1) ^ 2)) * Q + D.gr.card * (3 * τ * Q) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hgkc h3)
    _ = ((1 + 4 * D.gr.card) * τ + D.gr.card * (τ₂ * N (D.L + 1) ^ 2)) * Q := by ring

theorem list_sum_le {ι : Type*} {f g : ι → ℂ} {B : ℝ} : ∀ l : List ι, (∀ i ∈ l, ‖f i - g i‖ ≤ B) →
    ‖(l.map f).sum - (l.map g).sum‖ ≤ l.length * B
  | [], _ => by
      rw [List.map_nil, List.map_nil, sub_self, norm_zero, List.length_nil, Nat.cast_zero, zero_mul]
  | i :: l, h => by
      have h1 := list_sum_le l fun j hj => h j (List.mem_cons_of_mem _ hj)
      have h2 := h i List.mem_cons_self
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      have e : f i + (l.map f).sum - (g i + (l.map g).sum) = (f i - g i) + ((l.map f).sum - (l.map g).sum) := by ring
      rw [e]
      linarith [norm_add_le (f i - g i) ((l.map f).sum - (l.map g).sum)]

/-- **Proposition 6.8 at one cell.**  The leaves are those of the binary search on `[1, L]` with the initial guard `u₀`
and at most `n` splits; they do not depend on the cell.  At each leaf the sum is over the current groups of its
colour. -/
theorem loc_bound (h : D.Ok u₀ n N τ τ₂ Hm) (hL : 1 ≤ D.L) (hn : D.L ≤ 2 ^ n) :
    ‖D.F D.z - ((srch n 1 D.L u₀ none fun _ => []).map fun lf =>
        ∑ G ∈ D.gr.filter (fun G => D.gc G = lf.col), D.F (D.zf lf G)).sum‖ ≤
      D.L * (((1 + 4 * D.gr.card) * τ + D.gr.card * (τ₂ * N (D.L + 1) ^ 2)) * ∏ l, ‖D.z l‖) := by
  have h1 := srch_sum h.four (hs := D.hs) (fun l m w => by
    rw [D.hs_cons, D.hs_cons]
    exact smr_split D.Pr h.hP _ _) n 1 D.L u₀ none fun _ => []
  have h2 : (D.F fun l => D.hs l []) = D.F D.z := congrArg D.F (funext fun l => D.hs_nil l)
  have h1' : D.F D.z = ((srch n 1 D.L u₀ none fun _ => []).map fun lf => D.F fun l => D.hs l (lf.wd l)).sum :=
    h2.symm.trans h1
  rw [h1']
  have hI := srch_inv n 1 D.L u₀ none (fun _ => []) (srch_init hL hn u₀)
  have h3 := list_sum_le (srch n 1 D.L u₀ none fun _ => []) fun lf hlf => leaf_bound h (hI lf hlf)
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have h4 := srch_len n 1 D.L u₀ none (fun _ => []) hL
    have h5 : (srch n 1 D.L u₀ none fun _ => []).length ≤ D.L := by omega
    exact_mod_cast h5
  · exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) h.hτ)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.hτ₂ (sq_nonneg _)))) (prod_nonneg fun _ _ => norm_nonneg _)

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Proposition 6.8 (pp. 47–50): the outer primal expansions

"Whenever an outer primal range of rank at most `r` is expanded, its coefficient `ℓ¹` norm is at most
`√(D n_r) ‖its input‖_{2,I}`.  This follows from the private-coordinate lower bound and contraction of the projection."

At a cell, the old columns are a finite family with private weights `ε_k` on distinct coordinates, and the new columns
are those of a list of labels, with private weight one.

* `one_norm_eq` — the constant function one has norm one; `priv_sq` — the private coordinates of a vector;
* `lvec` — the vectors of the labels; `lset` — the labels belonging to a filter; `lset_card` — their number;
* `gen_sub` — the generators of a range are the vectors of its labels;
* **`expand`** — a vector of the range is dominated by the labels, with the constant
  `e₀⁻¹ √(number of labels) ‖x‖`, where `e₀` is a lower bound for the private weights;
* `Cso` — the pure sources of a slot, a rank and a vertex; **`pr_dom`** — the projections are dominated by them.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open MeasureTheory Finset
open TagGraph (TagT)
open VonNeumann (nrm)
open Decomposition (ν0)
open LocalFit (cls cls_norm_sq)
open scoped Classical ENNReal

noncomputable section

/-! ### Coordinates -/

/-- The constant function one has norm one. -/
theorem one_norm_eq : ‖cls (fun _ : ℝ => (1 : ℂ))‖ = 1 := by
  have e : ∫ _y, ‖(1 : ℂ)‖ ^ 2 ∂ν0 = 1 := by
    rw [norm_one, one_pow, integral_const, smul_eq_mul, mul_one]
    exact probReal_univ
  have h : ‖cls (fun _ : ℝ => (1 : ℂ))‖ ^ 2 = 1 := (cls_norm_sq one_mem).trans e
  have h0 := norm_nonneg (cls fun _ : ℝ => (1 : ℂ))
  have h1 : (‖cls (fun _ : ℝ => (1 : ℂ))‖ - 1) * (‖cls (fun _ : ℝ => (1 : ℂ))‖ + 1) = 0 := by
    have e2 : (‖cls (fun _ : ℝ => (1 : ℂ))‖ - 1) * (‖cls (fun _ : ℝ => (1 : ℂ))‖ + 1) =
        ‖cls (fun _ : ℝ => (1 : ℂ))‖ ^ 2 - 1 := by ring
    rw [e2, h, sub_self]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · linarith

theorem crd_sum {Q ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → Vec Q) (i : Option Q) :
    crd (∑ j ∈ s, c j • x j) i = ∑ j ∈ s, c j • crd (x j) i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact crd_zero i
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, crd_add, crd_smul, ih]

/-- **The private coordinates**: finitely many of them have a sum of squares at most the square of the norm. -/
theorem priv_sq {Q : Type*} (x : Vec Q) (J : Finset Q) : ∑ j ∈ J, ‖crd x (some j)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by
    first
      | exact ENNReal.toReal_ofNat 2
      | norm_num
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by rw [h2]; norm_num) x (J.map Function.Embedding.some)
  rw [h2, sum_map] at h
  simp only [Real.rpow_two] at h
  exact h

/-! ### Labels -/
private theorem filter_congr_dec {α : Type*} {s : Finset α} {p q : α → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (h : ∀ x ∈ s, p x ↔ q x) : @Finset.filter α p dp s = @Finset.filter α q dq s := Finset.filter_congr h

private theorem mem_filter_of_dec {α : Type*} {s : Finset α} {p : α → Prop} {dp : DecidablePred p} {a : α}
    (h : a ∈ @Finset.filter α p dp s) : a ∈ s := (Finset.mem_filter.1 h).1
/-- The number of positions of a list with a property. -/
theorem idx_card {𝒞 : Type*} (p : 𝒞 → Prop) [DecidablePred p] (l : List 𝒞) :
    ((range l.length).filter fun n => ∃ c, l[n]? = some c ∧ p c).card = l.countP fun c => decide (p c) := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.length_nil, range_zero, filter_empty, card_empty]
    rfl
  | append_singleton l c ih =>
    have h0 : (l ++ [c]).length = l.length + 1 := by
      rw [List.length_append]
      first
        | done
        | rfl
    have h1 : ((range l.length).filter fun n => ∃ c', (l ++ [c])[n]? = some c' ∧ p c') =
        (range l.length).filter fun n => ∃ c', l[n]? = some c' ∧ p c' := filter_congr_dec fun n hn => by
      rw [List.getElem?_append_left (mem_range.1 hn)]
    have h2 : (∃ c', (l ++ [c])[l.length]? = some c' ∧ p c') ↔ p c := by
      rw [List.getElem?_concat_length]
      constructor
      · rintro ⟨c', h, h'⟩
        rw [Option.some_injective 𝒞 h]
        exact h'
      · exact fun h => ⟨c, rfl, h⟩
    have h3 : l.length ∉ (range l.length).filter fun n => ∃ c', l[n]? = some c' ∧ p c' := fun hh =>
      notMem_range_self (mem_filter_of_dec hh)
    have h4 : (List.countP (fun c => decide (p c)) [c]) = if decide (p c) = true then 1 else 0 :=
      List.countP_singleton
    rw [h0, Finset.range_add_one, filter_insert, h1, List.countP_append, h4]
    by_cases hp : p c
    · rw [if_pos (h2.2 hp), card_insert_of_notMem h3, ih, if_pos (decide_eq_true hp)]
    · have h5 : ¬ ∃ c', (l ++ [c])[l.length]? = some c' ∧ p c' := fun hh => hp (h2.1 hh)
      have h6 : ¬ (decide (p c) = true) := fun hh => hp (of_decide_eq_true hh)
      rw [if_neg h5, ih, if_neg h6, Nat.add_zero]

section Cells

variable {κ 𝒱 : Type*} {tg : 𝒱 → TagT}

/-- **The vector of a label** at the cell `[a, a + r)`: of an old column, or of the column inserted at a position. -/
def lvec (a r : ℝ) (φ : κ → ℝ → ℂ) (ε : κ → ℂ) (l : List (Lab tg)) : κ ⊕ ℕ → Vec (κ ⊕ ℕ)
  | .inl k => colv (cls (nrm a r (φ k))) (ε k) (Sum.inl k)
  | .inr n => (l[n]?).elim 0 fun c => colv (cls (nrm a r c.fn)) 1 (Sum.inr n)

theorem lvec_new {a r : ℝ} {φ : κ → ℝ → ℂ} {ε : κ → ℂ} {l : List (Lab tg)} {n : ℕ} {c : Lab tg}
    (h : l[n]? = some c) : lvec a r φ ε l (Sum.inr n) = colv (cls (nrm a r c.fn)) 1 (Sum.inr n) := by
  show (l[n]?).elim 0 (fun c => colv (cls (nrm a r c.fn)) 1 (Sum.inr n)) = colv (cls (nrm a r c.fn)) 1 (Sum.inr n)
  rw [h]
  rfl

/-- The private weight of a label. -/
def lwt (ε : κ → ℂ) : κ ⊕ ℕ → ℂ
  | .inl k => ε k
  | .inr _ => 1

/-- The labels belonging to a filter. -/
def lset (I : Finset κ) (sl : κ → Fin 4) (vx : κ → 𝒱) (l : List (Lab tg)) (f : Fil 𝒱) : Finset (κ ⊕ ℕ) :=
  (I.filter fun k => sl k = f.slot ∧ vx k ∈ f.mask).disjSum
    ((range l.length).filter fun n => ∃ c, l[n]? = some c ∧ c.slot = f.slot ∧ c.rank ≤ f.rank ∧ c.vtx ∈ f.mask)

variable {a r : ℝ} {I : Finset κ} {sl : κ → Fin 4} {vx : κ → 𝒱} {φ : κ → ℝ → ℂ} {ε : κ → ℂ} {l : List (Lab tg)}

theorem lset_card (f : Fil 𝒱) : (lset I sl vx l f).card ≤ I.card + cntle Lab.rank f.rank l := by
  unfold lset
  rw [card_disjSum]
  refine Nat.add_le_add (card_filter_le _ _) ?_
  have h1 : ((range l.length).filter fun n => ∃ c, l[n]? = some c ∧ c.rank ≤ f.rank).card =
      cntle Lab.rank f.rank l := by
    unfold cntle
    convert idx_card (fun c : Lab tg => c.rank ≤ f.rank) l
  rw [← h1]
  refine card_le_card fun n hn => ?_
  obtain ⟨h2, c, h3, _, h4, _⟩ := mem_filter.1 hn
  exact mem_filter.2 ⟨h2, c, h3, h4⟩

/-- The labels of a filter have their private coordinates, and no others. -/
theorem lvec_priv {f : Fil 𝒱} {j : κ ⊕ ℕ} (hj : j ∈ lset I sl vx l f) :
    crd (lvec a r φ ε l j) (some j) = lwt ε j • cls (fun _ : ℝ => (1 : ℂ)) ∧
      ∀ j', j' ≠ j → crd (lvec a r φ ε l j) (some j') = 0 := by
  rcases j with k | n
  · exact ⟨colv_priv _ _ _, fun j' hj' => colv_ne _ _ hj'⟩
  · obtain ⟨_, c, hc, _⟩ := mem_filter.1 (inr_mem_disjSum.1 hj)
    rw [lvec_new hc]
    exact ⟨colv_priv _ _ _, fun j' hj' => colv_ne _ _ hj'⟩

/-- The generators of a range are the vectors of its labels. -/
theorem gen_sub {hf : ∀ f, (oldOf a r I sl vx φ ε id f).Finite} (f : Fil 𝒱) :
    (mkCell (tg := tg) a r (oldOf a r I sl vx φ ε id) hf).gen l f ⊆ lvec a r φ ε l '' ↑(lset I sl vx l f) := by
  rintro x (hx | ⟨n, c, hn, hm, rfl⟩)
  · obtain ⟨k, hk, h1, h2, rfl⟩ := hx
    exact ⟨Sum.inl k, mem_coe.2 (inl_mem_disjSum.2 (mem_filter.2 ⟨hk, h1, h2⟩)), rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 hn
    refine ⟨Sum.inr n, mem_coe.2 (inr_mem_disjSum.2 (mem_filter.2 ⟨mem_range.2 hlt, c, hn, h1, h2, h3⟩)), ?_⟩
    exact lvec_new hn

/-- **The expansion of a vector of a range**, with the bound for the sum of the coefficients. -/
theorem expand {e₀ : ℝ} (he : 0 < e₀) (he1 : e₀ ≤ 1) (hε : ∀ k ∈ I, e₀ ≤ ‖ε k‖) {f : Fil 𝒱} {x : Vec (κ ⊕ ℕ)}
    (hx : x ∈ Submodule.span ℂ (lvec a r φ ε l '' ↑(lset I sl vx l f))) :
    Dom {y | ∃ j ∈ lset I sl vx l f, y = lvec a r φ ε l j} (e₀⁻¹ * (√((lset I sl vx l f).card : ℝ) * ‖x‖)) x := by
  obtain ⟨J, hJ⟩ : ∃ J, J = lset I sl vx l f := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).1 hx
  have hpr : ∀ j ∈ J, crd (lvec a r φ ε l j) (some j) = lwt ε j • cls (fun _ : ℝ => (1 : ℂ)) ∧
      ∀ j', j' ≠ j → crd (lvec a r φ ε l j) (some j') = 0 := fun j hj => by
    rw [hJ] at hj
    exact lvec_priv hj
  rw [← hJ] at hc ⊢
  -- the coefficients are read off from the private coordinates
  have h1 : ∀ j ∈ J, ‖c j‖ * ‖lwt ε j‖ = ‖crd x (some j)‖ := by
    intro j hj
    have e1 : crd x (some j) = c j • (lwt ε j • cls (fun _ : ℝ => (1 : ℂ))) := by
      rw [← hc, crd_sum, sum_eq_single j]
      · rw [(hpr j hj).1]
      · intro j' hj' hne
        rw [(hpr j' hj').2 j hne.symm, smul_zero]
      · exact fun hh => absurd hj hh
    rw [e1, norm_smul, norm_smul, one_norm_eq, mul_one]
  have hw : ∀ j ∈ J, e₀ ≤ ‖lwt ε j‖ := by
    intro j hj
    rw [hJ] at hj
    rcases j with k | n
    · exact hε k (mem_filter.1 (inl_mem_disjSum.1 hj)).1
    · show e₀ ≤ ‖(1 : ℂ)‖
      rw [norm_one]
      exact he1
  have h2 : ∀ j ∈ J, ‖c j‖ ≤ e₀⁻¹ * ‖crd x (some j)‖ := by
    intro j hj
    rw [← h1 j hj, ← div_eq_inv_mul, le_div_iff₀ he]
    exact mul_le_mul_of_nonneg_left (hw j hj) (norm_nonneg _)
  have h3 : ∑ j ∈ J, ‖crd x (some j)‖ ≤ √(J.card : ℝ) * ‖x‖ := by
    have h4 := Real.sum_mul_le_sqrt_mul_sqrt J (fun _ => (1 : ℝ)) fun j => ‖crd x (some j)‖
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_sqrt (priv_sq x J)).trans_eq (Real.sqrt_sq (norm_nonneg x))
  have h5 : ∑ j ∈ J, ‖c j‖ ≤ e₀⁻¹ * (√(J.card : ℝ) * ‖x‖) := by
    calc ∑ j ∈ J, ‖c j‖ ≤ ∑ j ∈ J, e₀⁻¹ * ‖crd x (some j)‖ := sum_le_sum h2
      _ = e₀⁻¹ * ∑ j ∈ J, ‖crd x (some j)‖ := (mul_sum _ _ _).symm
      _ ≤ e₀⁻¹ * (√(J.card : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left h3 (inv_pos.2 he).le
  have h6 : Dom {y | ∃ j ∈ J, y = lvec a r φ ε l j} (e₀⁻¹ * (√(J.card : ℝ) * ‖x‖))
      (∑ j ∈ J, c j • lvec a r φ ε l j) := dom_sum J c (lvec a r φ ε l) (fun j hj => ⟨j, hj, rfl⟩) h5
  rw [hc] at h6
  exact h6

/-! ### Sources -/

/-- **The pure source columns** at the cell, of the slot `i`, the rank `ρ` and the vertex `v`: old columns have rank
zero. -/
def Cso (a r : ℝ) (I : Finset κ) (sl : κ → Fin 4) (vx : κ → 𝒱) (φ : κ → ℝ → ℂ) (ε : κ → ℂ) (l : List (Lab tg))
    (i : Fin 4) (ρ : ℕ) (v : 𝒱) : Set (Vec (κ ⊕ ℕ)) :=
  {y | (ρ = 0 ∧ ∃ k ∈ I, sl k = i ∧ vx k = v ∧ y = colv (cls (nrm a r (φ k))) (ε k) (Sum.inl k)) ∨
    ∃ (n : ℕ) (c : Lab tg), l[n]? = some c ∧ c.slot = i ∧ c.rank = ρ ∧ c.vtx = v ∧
      y = colv (cls (nrm a r c.fn)) 1 (Sum.inr n)}

/-- The labels of a filter are sources of its slot, of rank at most its rank, with vertex in its mask. -/
theorem lset_sub (f : Fil 𝒱) : {y | ∃ j ∈ lset I sl vx l f, y = lvec a r φ ε l j} ⊆
    {y | ∃ ρ ≤ f.rank, ∃ v ∈ f.mask, y ∈ Cso a r I sl vx φ ε l f.slot ρ v} := by
  rintro y ⟨j, hj, rfl⟩
  rcases j with k | n
  · obtain ⟨hk, h1, h2⟩ := mem_filter.1 (inl_mem_disjSum.1 hj)
    exact ⟨0, Nat.zero_le _, vx k, h2, Or.inl ⟨rfl, k, hk, h1, rfl, rfl⟩⟩
  · obtain ⟨_, c, hc, h1, h2, h3⟩ := mem_filter.1 (inr_mem_disjSum.1 hj)
    exact ⟨c.rank, h2, c.vtx, h3, Or.inr ⟨n, c, hc, h1, rfl, rfl, lvec_new hc⟩⟩

/-- **The outer primal expansions**: a vector of the range of `f` is dominated by the sources of `f`, with the constant
`√(D n) ‖x‖`, if `1/e₀² ≤ D` and `f` has at most `n` labels. -/
theorem rng_dom {hf : ∀ f, (oldOf a r I sl vx φ ε id f).Finite} {e₀ Dn : ℝ} (he : 0 < e₀) (he1 : e₀ ≤ 1)
    (hε : ∀ k ∈ I, e₀ ≤ ‖ε k‖) (hD : (e₀⁻¹) ^ 2 ≤ Dn) {f : Fil 𝒱} {q : ℝ}
    (hq : (I.card : ℝ) + cntle Lab.rank f.rank l ≤ q) {x : Vec (κ ⊕ ℕ)}
    (hx : x ∈ (mkCell (tg := tg) a r (oldOf a r I sl vx φ ε id) hf).rng l f) :
    Dom {y | ∃ ρ ≤ f.rank, ∃ v ∈ f.mask, y ∈ Cso a r I sl vx φ ε l f.slot ρ v} (√(Dn * q) * ‖x‖) x := by
  have hx1 : x ∈ Submodule.span ℂ (lvec a r φ ε l '' ↑(lset I sl vx l f)) :=
    Submodule.span_mono (gen_sub (hf := hf) f) hx
  refine (expand he he1 hε hx1).mono (lset_sub f) ?_
  have h1 : ((lset I sl vx l f).card : ℝ) ≤ q := by
    refine le_trans ?_ hq
    exact_mod_cast lset_card (I := I) (sl := sl) (vx := vx) (l := l) f
  have hD0 : 0 ≤ Dn := (sq_nonneg _).trans hD
  have h2 : e₀⁻¹ ≤ √Dn := by
    refine (Real.sqrt_sq (inv_pos.2 he).le).symm.trans_le ?_
    exact Real.sqrt_le_sqrt hD
  rw [Real.sqrt_mul hD0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h2 (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (norm_nonneg _)

end Cells

/-! ### Contractions -/

section Contract

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 𝒞 : Type*}

theorem Cell.pr_norm (S : Cell X 𝓕 𝒞) (l : List 𝒞) (f : 𝓕) (x : X) : ‖S.pr l f x‖ ≤ ‖x‖ := by
  haveI := S.rng_proj l f
  calc ‖S.pr l f x‖ ≤ ‖(S.rng l f).starProjection‖ * ‖x‖ := (S.rng l f).starProjection.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (S.rng l f).starProjection_norm_le (norm_nonneg _)
    _ = ‖x‖ := one_mul _

/-- The residual is orthogonal to the projection; hence it is not longer than the vector. -/
theorem Cell.res_norm (S : Cell X 𝓕 𝒞) (l : List 𝒞) (f : 𝓕) (x : X) : ‖x - S.pr l f x‖ ≤ ‖x‖ := by
  obtain ⟨y, hy⟩ : ∃ y, y = x - S.pr l f x := ⟨_, rfl⟩
  have h1 : inner ℂ y (S.pr l f x) = (0 : ℂ) := by
    rw [hy, inner_sub_left, S.pr_sym l f x (S.pr l f x), S.pr_fix (S.pr_mem l f x), sub_self]
  have h2 : inner ℂ y x = (inner ℂ y y : ℂ) := by
    have e : x = y + S.pr l f x := by
      rw [hy]
      abel
    calc inner ℂ y x = (inner ℂ y (y + S.pr l f x) : ℂ) := by rw [← e]
      _ = inner ℂ y y := by rw [inner_add_right, h1, add_zero]
  have h3 : ‖y‖ * ‖y‖ ≤ ‖y‖ * ‖x‖ := by
    rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ) y, ← h2]
    exact re_inner_le_norm y x
  rw [← hy]
  rcases eq_or_lt_of_le (norm_nonneg y) with h5 | h5
  · rw [← h5]
    exact norm_nonneg x
  · exact le_of_mul_le_mul_left h3 h5

/-- The projections at a cell and their complements are contractions. -/
theorem Cell.ctr (S : Cell X 𝓕 𝒞) (l : List 𝒞) : Ctr (S.pr l) := by
  intro f b x
  cases b with
  | true => exact S.pr_norm l f x
  | false => exact S.res_norm l f x

end Contract

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Proposition 6.8 (pp. 47–50): names of the histories, sources, and sums over the active cells

"The required histories include all individual pad choices of the products and complements used in the localization and
transfer below. …  The numbers of masks and histories at one cell are `exp(k^{O(1)})`: there are polynomially many
original-vertex contexts, polynomially many ranks and colors, `P` pad choices per factor, and `O(log L)` factors."

* `wdl`, `wdl_surj` — the words of length at most `n` are named by the functions on `Fin n`;
* `pick_code` — the individual pad choices of a smeared word have names;
* `Nm`, `nm_card` — the names at a cell and their number; `enum_ex` — an enumeration of the current groups;
* `oth_two`, `fv_two` — a bound with two prescribed slots and normalized spectators, for all spectators;
* `src_l2`, `src_atom` — the sources: a template is a multiple of a pure column of controlled complexity;
* `suffix_card`, `act_sum` — sums over the active cells of a root.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open MeasureTheory Finset
open Chart (Atom Cx facC)
open TagGraph (TagT)
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open LocalFit (FF Opp L2 CC ca cr cr_pos cls cls_norm sw FF_swap FF_mul_right col_mem)
open Separate (IsRes Src Btag OfTag tmp1 tmp1_cx tmp1_ofTag tmpl_eval tmpl_norm tmpl_cont)
open scoped Classical ENNReal

noncomputable section

/-! ### Words -/

section Words

variable {α : Type*}

/-- The word with the optional letters `f`. -/
def wdl {n : ℕ} (f : Fin n → Option α) : List α := (List.ofFn f).filterMap id

theorem wdl_len {n : ℕ} (f : Fin n → Option α) : (wdl f).length ≤ n := by
  have h := List.length_filterMap_le (id : Option α → Option α) (List.ofFn f)
  rw [List.length_ofFn] at h
  exact h

theorem wdl_cons {n : ℕ} (a : Option α) (f : Fin n → Option α) :
    wdl (Fin.cons a f : Fin (n + 1) → Option α) = (a :: List.ofFn f).filterMap id := by
  unfold wdl
  rw [List.ofFn_cons]

/-- Every word of length at most `n` has a name. -/
theorem wdl_surj : ∀ (n : ℕ) (l : List α), l.length ≤ n → ∃ f : Fin n → Option α, wdl f = l
  | 0, [], _ => ⟨fun _ => none, by
      unfold wdl
      rw [List.ofFn_zero]
      first
        | done
        | rfl⟩
  | 0, _ :: _, h => absurd h (by
      rw [List.length_cons]
      omega)
  | n + 1, [], _ => by
      obtain ⟨f, hf⟩ := wdl_surj n [] (Nat.zero_le n)
      have h1 : wdl (Fin.cons none f : Fin (n + 1) → Option α) = wdl f :=
        (wdl_cons none f).trans (List.filterMap_cons_none (f := (id : Option α → Option α)) rfl)
      exact ⟨Fin.cons none f, h1.trans hf⟩
  | n + 1, a :: l, h => by
      obtain ⟨f, hf⟩ := wdl_surj n l (by
        rw [List.length_cons] at h
        omega)
      have h1 : wdl (Fin.cons (some a) f : Fin (n + 1) → Option α) = a :: wdl f :=
        (wdl_cons (some a) f).trans (List.filterMap_cons_some (f := (id : Option α → Option α)) rfl)
      exact ⟨Fin.cons (some a) f, h1.trans (by rw [hf])⟩

end Words

/-- **The individual pad choices of a smeared word** are the words given by codes. -/
theorem pick_code {𝓕 : Type*} {P L : ℕ} (fm : ℕ → ℕ → 𝓕) : ∀ (w : List (ℕ × Bool)) (v : List (𝓕 × Bool)),
    (∀ q ∈ w, 1 ≤ q.1 ∧ q.1 ≤ L) → Pick P (w.map fun q => (fm q.1, q.2)) v →
      ∃ c : List (Fin L × Bool × Fin P), c.length = w.length ∧
        v = c.map fun q => (fm ((q.1 : ℕ) + 1) (q.2.2 : ℕ), q.2.1)
  | [], _, _, h => ⟨[], rfl, h⟩
  | (m, b) :: w, v, hL, h => by
      obtain ⟨p, hp, v', hv', hv⟩ := h
      obtain ⟨c, hc, hc'⟩ := pick_code fm w v' (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hv'
      obtain ⟨h1, h2⟩ : 1 ≤ m ∧ m ≤ L := hL (m, b) List.mem_cons_self
      refine ⟨(⟨m - 1, by omega⟩, b, ⟨p, hp⟩) :: c, ?_, ?_⟩
      · rw [List.length_cons, List.length_cons, hc]
      · have e : m - 1 + 1 = m := Nat.sub_add_cancel h1
        have e1 : (fm (m - 1 + 1) p, b) = (fm m p, b) := by rw [e]
        rw [hv, List.map_cons, ← hc']
        exact congrArg (fun q => q :: v') e1.symm

/-! ### Names -/

/-- **The names of the histories at a cell**: the slot, the individual projections and complements of the word, and the
target: a cumulative filter with a pad, or one of the four ball filters of a current group with a pad. -/
abbrev Nm (n L P Nv : ℕ) : Type :=
  Fin 4 × (Fin n → Option (Fin L × Bool × Fin P)) × ((Fin L × Fin P) ⊕ (Fin Nv × Fin 4 × Fin P))

theorem nm_card (n L P Nv : ℕ) : Fintype.card (Nm n L P Nv) =
    4 * ((L * (2 * P) + 1) ^ n * (L * P + Nv * (4 * P))) := by
  show Fintype.card (Fin 4 × (Fin n → Option (Fin L × Bool × Fin P)) ×
    ((Fin L × Fin P) ⊕ (Fin Nv × Fin 4 × Fin P))) = _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool]

/-- An enumeration of a finite set, with a bound for its size. -/
theorem enum_ex {𝒢 : Type*} [Nonempty 𝒢] (s : Finset 𝒢) {N : ℕ} (h : s.card ≤ N) :
    ∃ f : Fin N → 𝒢, ∀ G ∈ s, ∃ i, f i = G := by
  refine ⟨fun i => if hi : i.val < s.card then ((s.equivFin.symm ⟨i.val, hi⟩ : s) : 𝒢)
    else Classical.arbitrary 𝒢, fun G hG => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = s.equivFin ⟨G, hG⟩ := ⟨_, rfl⟩
  refine ⟨⟨j.val, lt_of_lt_of_le j.isLt h⟩, ?_⟩
  show (if hi : j.val < s.card then ((s.equivFin.symm ⟨j.val, hi⟩ : s) : 𝒢) else Classical.arbitrary 𝒢) = G
  rw [dif_pos j.isLt]
  show ((s.equivFin.symm j : s) : 𝒢) = G
  rw [hj, Equiv.symm_apply_apply]

/-! ### Two prescribed slots -/

theorem fin4_rest : ∀ j : Fin 4, (j ≠ 1 ∧ j ≠ 0) ↔ (j = 2 ∨ j = 3) := by decide

theorem oth_two {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (x : Fin 4 → X)
    (σ : Equiv.Perm (Fin 4)) : oth x (σ 0) (σ 1) = ‖x (σ 2)‖ * ‖x (σ 3)‖ := by
  have h23 : σ 2 ≠ σ 3 := fun hh => absurd (σ.injective hh) (by decide)
  have e : (univ.erase (σ 0)).erase (σ 1) = {σ 2, σ 3} := by
    ext k
    obtain ⟨j, rfl⟩ := σ.surjective k
    have h := fin4_rest j
    rw [mem_erase, mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2, _⟩
      rcases h.1 ⟨fun hh => h1 (by rw [hh]), fun hh => h2 (by rw [hh])⟩ with h3 | h3
      · exact Or.inl (by rw [h3])
      · exact Or.inr (by rw [h3])
    · intro hh
      have h3 : j = 2 ∨ j = 3 := hh.imp (fun h4 => σ.injective h4) fun h4 => σ.injective h4
      obtain ⟨h4, h5⟩ := h.2 h3
      exact ⟨fun h6 => h4 (σ.injective h6), fun h6 => h5 (σ.injective h6), mem_univ _⟩
  unfold oth
  rw [e, prod_pair h23]

section Two

variable {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ}

/-- The form depends only on the class of its second argument. -/
theorem FF_class₂ (hr : 0 < r) (hw : Admissible a r D₀ W) (σ : Equiv.Perm (Fin 4)) {S Q Q' u v : ℝ → ℂ}
    (hS : L2 a r S) (hQ : L2 a r Q) (hQ' : L2 a r Q') (hu : L2 a r u) (hv : L2 a r v)
    (h : cls (nrm a r Q) = cls (nrm a r Q')) : FF r W σ S Q u v = FF r W σ S Q' u v :=
  (FF_swap r W σ S Q u v).trans
    ((FF_class hr hw (sw σ) hQ hQ' hS hu hv h).trans (FF_swap r W σ S Q' u v).symm)

/-- Classes of norm at most one are normalized spectators. -/
theorem opp_lft (hr : 0 < r) (hw : Admissible a r D₀ W) {p q : ↥(Lp ℂ 2 ν0)} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    Opp a r D₀ W (lft a r p) (lft a r q) := by
  have h : ∀ z : ↥(Lp ℂ 2 ν0), ‖z‖ ≤ 1 → eLpNorm (nrm a r (lft a r z)) 2 ν0 ≤ 1 := fun z hz => by
    rw [cls_norm (lft_l2 (a := a) hr z).2, cls_lft hr]
    exact ENNReal.ofReal_le_one.2 hz
  exact ⟨hr, hw, (lft_l2 hr p).1, (lft_l2 hr q).1, h p hp, h q hq⟩

/-- **Two prescribed slots**: if the physical parts of `φ` and `φ'` are the functions `f` and `f'`, and the form of `f`
and `f'` is at most `B` against all normalized spectators, then the form of the vector functions with `φ` in the slot
`σ 0` and `φ'` in the slot `σ 1` is at most `B` times the norms of the other two arguments. -/
theorem fv_two (hr : 0 < r) (hw : Admissible a r D₀ W) {Q : Type*} {B : ℝ} (hB : 0 ≤ B)
    (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → Vec Q) {φ φ' : Vec Q} {f f' : ℝ → ℂ} (hf : L2 a r f) (hf' : L2 a r f')
    (ef : crd φ none = cls (nrm a r f)) (ef' : crd φ' none = cls (nrm a r f'))
    (h : ∀ u u' : ℝ → ℂ, Opp a r D₀ W u u' → ‖FF r W σ f f' u u'‖ ≤ B) :
    ‖fv a r W (Function.update (Function.update x (σ 0) φ) (σ 1) φ')‖ ≤ B * oth x (σ 0) (σ 1) := by
  have hne : ∀ {i j : Fin 4}, i ≠ j → σ i ≠ σ j := fun hij hh => hij (σ.injective hh)
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → ↥(Lp ℂ 2 ν0),
      y = fun k => crd (Function.update (Function.update x (σ 0) φ) (σ 1) φ' k) none := ⟨_, rfl⟩
  have hye : ∀ k, y k = crd (Function.update (Function.update x (σ 0) φ) (σ 1) φ' k) none := fun k => by rw [hy]
  have y0 : y (σ 0) = cls (nrm a r f) := by
    rw [hye, Function.update_of_ne (hne (by decide : (0 : Fin 4) ≠ 1)), Function.update_self, ef]
  have y1 : y (σ 1) = cls (nrm a r f') := by rw [hye, Function.update_self, ef']
  have y2 : ‖y (σ 2)‖ ≤ ‖x (σ 2)‖ := by
    rw [hye, Function.update_of_ne (hne (by decide : (2 : Fin 4) ≠ 1)),
      Function.update_of_ne (hne (by decide : (2 : Fin 4) ≠ 0))]
    exact crd_norm _ _
  have y3 : ‖y (σ 3)‖ ≤ ‖x (σ 3)‖ := by
    rw [hye, Function.update_of_ne (hne (by decide : (3 : Fin 4) ≠ 1)),
      Function.update_of_ne (hne (by decide : (3 : Fin 4) ≠ 0))]
    exact crd_norm _ _
  have h1 : ‖fl a r W y‖ ≤ B * (‖y (σ 2)‖ * ‖y (σ 3)‖) := by
    refine fl_scale hr hw σ y fun p q hp hq => ?_
    have e1 := FF_class hr hw σ (lft_l2 (a := a) hr (cls (nrm a r f))) hf (lft_l2 hr (cls (nrm a r f')))
      (lft_l2 hr p) (lft_l2 hr q) (cls_lft hr (cls (nrm a r f)))
    have e2 := FF_class₂ hr hw σ hf (lft_l2 (a := a) hr (cls (nrm a r f'))) hf' (lft_l2 hr p) (lft_l2 hr q)
      (cls_lft hr (cls (nrm a r f')))
    rw [y0, y1, e1, e2]
    exact h _ _ (opp_lft hr hw hp hq)
  have e : fv a r W (Function.update (Function.update x (σ 0) φ) (σ 1) φ') = fl a r W y := by
    rw [hy]
    first
      | done
      | rfl
  rw [e, oth_two]
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul y2 y3 (norm_nonneg _) (norm_nonneg _)) hB)

end Two

/-! ### Sources -/

section Sources

variable {g H : ℕ} {v : TagT} {i : Fin 4} {f : ℝ → ℂ}

/-- The admissible sources are bounded and continuous. -/
theorem src_l2 (h : Src g H v.2 i f) (a r : ℝ) : L2 a r f := by
  rcases h with ⟨A, hA, _, rfl⟩ | ⟨β, n, _, rfl⟩
  · have hc : Measurable A.eval := (Weyl.eval_continuous A (hA.gev.1 0).continuous hA.supp).measurable
    exact ⟨hc, col_mem (B := (2 * (H : ℝ) + 1) ^ Fintype.card (Fin v.1) * (H : ℝ) ^ g)
      ⟨hc, fun y => hA.eval_bound y⟩ a r⟩
  · have hc : Measurable (Separate.tmpl v.2 i β n).eval := (tmpl_cont v.2 i β n).measurable
    exact ⟨hc, col_mem (B := 1) ⟨hc, fun y => tmpl_norm v.2 i β n y⟩ a r⟩

/-- **A source is a multiple, with factor at most one, of a pure column** of controlled complexity. -/
theorem src_atom {Ht : ℕ} (hg : 5 ≤ g) (hv : Btag H v.2) (hT : facC v.1 H 2 ≤ Ht) (h : Src g H v.2 i f) :
    ∃ (c : ℂ) (A : Atom (Fin v.1)), ‖c‖ ≤ 1 ∧ Cx g Ht A ∧ OfTag i v.2 A ∧ f = fun y => c * A.eval y := by
  have hf : facC (Fintype.card (Fin v.1)) H 2 ≤ Ht := by
    rw [Fintype.card_fin]
    exact hT
  rcases h with ⟨A, hA, tA, rfl⟩ | ⟨β, n, hn, rfl⟩
  · have h9 : 9 * H ≤ facC (Fintype.card (Fin v.1)) H 2 := Nat.le_add_right _ _
    exact ⟨1, A, le_of_eq norm_one, hA.mono (by omega : H ≤ Ht), tA, funext fun y => (one_mul _).symm⟩
  · have h50 : (0 : ℝ) < 5 ^ Fintype.card (Fin v.1) := by positivity
    refine ⟨((((5 : ℝ) ^ Fintype.card (Fin v.1))⁻¹ : ℝ) : ℂ), tmp1 v.2 i β n, ?_,
      (tmp1_cx hg hv i β hn).mono hf, tmp1_ofTag v.2 i β n, funext fun y => tmpl_eval v.2 i β n y⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h50).le]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- Constant factors of modulus at most one do not increase a bound for the form. -/
theorem FF_scal {r B : ℝ} {W : ℝ → ℝ → ℂ} (σ : Equiv.Perm (Fin 4)) {c c' : ℂ} (hc : ‖c‖ ≤ 1) (hc' : ‖c'‖ ≤ 1)
    {A A' u u' : ℝ → ℂ} (h : ‖FF r W σ A A' u u'‖ ≤ B) :
    ‖FF r W σ (fun y => c * A y) (fun y => c' * A' y) u u'‖ ≤ B := by
  have e : FF r W σ (fun y => c * A y) (fun y => c' * A' y) u u' = c' * (c * FF r W σ A A' u u') := by
    rw [FF_mul_right r W σ (fun y => c * A y) A' u u' c', FF_swap r W σ (fun y => c * A y) A' u u',
      FF_mul_right r W (sw σ) A' A u u' c, ← FF_swap r W σ A A' u u']
  rw [e, norm_mul, norm_mul]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc').trans
    ((mul_le_of_le_one_left (norm_nonneg _) hc).trans h)

end Sources

/-! ### Sums over the active cells -/

/-- Active cells above a given cell. -/
theorem suffix_card {Act : Set (List Bool)} : ∀ (u : List Bool) (E : Finset (List Bool)),
    (∀ w ∈ E, w ∈ Act ∧ w <:+ u) → E.card ≤ actc Act u
  | [], E, h => by
      have h1 : E ⊆ {[]} := fun w hw => mem_singleton.2 (List.suffix_nil.1 (h w hw).2)
      by_cases h2 : ([] : List Bool) ∈ E
      · have h3 : actc Act [] = 1 := by
          show (if ([] : List Bool) ∈ Act then 1 else 0) = 1
          exact if_pos (h [] h2).1
        rw [h3]
        exact (card_le_card h1).trans_eq (card_singleton _)
      · have h4 : E = ∅ := eq_empty_of_forall_notMem fun w hw => h2 (by
          have h5 := mem_singleton.1 (h1 hw)
          rw [h5] at hw
          exact hw)
        rw [h4, card_empty]
        exact Nat.zero_le _
  | b :: u, E, h => by
      have h1 : (E.erase (b :: u)).card ≤ actc Act u := suffix_card u _ fun w hw => by
        obtain ⟨h2, h3⟩ := mem_erase.1 hw
        obtain ⟨h4, h5⟩ := h w h3
        exact ⟨h4, (List.suffix_cons_iff.1 h5).resolve_left h2⟩
      have h6 : actc Act (b :: u) = (if b :: u ∈ Act then 1 else 0) + actc Act u := rfl
      by_cases h2 : b :: u ∈ E
      · have h4 := card_erase_add_one h2
        rw [h6, if_pos (h _ h2).1]
        omega
      · rw [erase_eq_of_notMem h2] at h1
        rw [h6]
        exact h1.trans (Nat.le_add_left _ _)

/-- At most `M` cells of `E` contain a given point. -/
theorem chain_card {a r : ℝ} (hr : 0 < r) {Act : Set (List Bool)} {M : ℕ} (hM : ∀ w, actc Act w ≤ M)
    {E : Finset (List Bool)} {x : ℝ} (hE : ∀ w ∈ E, w ∈ Act ∧ x ∈ CC a r w) : E.card ≤ M := by
  rcases E.eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty]
    exact Nat.zero_le _
  · obtain ⟨u, hu, hmax⟩ := exists_max_image E List.length h0
    refine (suffix_card u E fun w hw => ⟨(hE w hw).1, ?_⟩).trans (hM u)
    exact Bands.suffix_of_mem hr (hE w hw).2 (hE u hu).2 (hmax w hw)

/-- **Sums over the active cells**: "the remaining counts of active cells on a path …".  The total length-weighted sum
of numbers at most `B` is at most `M B` times the length of the root. -/
theorem act_sum {r : ℝ} (hr : 0 < r) {Act : Set (List Bool)} {M : ℕ} (hM : ∀ w, actc Act w ≤ M)
    {E : Finset (List Bool)} (hE : ∀ w ∈ E, w ∈ Act) {b : List Bool → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w ∈ E, b w ≤ B) : ∑ w ∈ E, cr r w * b w ≤ M * B * r := by
  refine Bands.path_integral (S := E) (a := ca 0 r) (r := cr r) (a₀ := 0) (r₀ := r) (b := b) (M := M * B)
    (fun k _ => (cr_pos hr k).le) hr.le (fun k _ => MeanZero.cc_sub_root (a := 0) hr k) fun x _ => ?_
  obtain ⟨F, hF⟩ : ∃ F, F = E.filter fun k => x ∈ Set.Ico (ca 0 r k) (ca 0 r k + cr r k) := ⟨_, rfl⟩
  have h1 : F.card ≤ M := chain_card (a := 0) hr hM (x := x) fun w hw => by
    rw [hF] at hw
    obtain ⟨h2, h3⟩ := mem_filter.1 hw
    exact ⟨hE w h2, h3⟩
  have h2 : ∑ k ∈ F, b k ≤ M * B := by
    calc ∑ k ∈ F, b k ≤ ∑ _k ∈ F, B := sum_le_sum fun k hk => by
          rw [hF] at hk
          exact hb k (mem_filter.1 hk).1
      _ = F.card * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M * B := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hB
  rw [hF] at h2
  first
    | exact h2
    | convert h2

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Proposition 6.8 (Localization into current groups), pp. 49–50

"For an active pattern in (11), there are `poly(k)` fixed search leaves such that, up to total absolute length-weighted
error at most `C e^{-k} |R|`, each leaf contributes
`∑_{G current} H_I(Z_{0,G,s}, Z_{1,G,s}, Z_{2,G,s}, Z_{3,G,s})`, `Z_{l,G,s} = L_{l,G,s} B_{l,s} z_l`.   (14)
Here `L_{l,G,s}` is one positive smeared ball filter, and `B_{l,s}` is a product of cumulative filters or complements of
length `O(log L)`, independent of `G`.  The product and slot choices are fixed by the search leaf, uniformly over cells.
A group is summed only at an actual current central use.  The minimum with `η` in (11) may be applied separately per
leaf."

* `Geo` — the colours, distances, groups and masks at one cell; `geo_of_path` — they are provided by Lemma 6.4;
* `Dat`, `Dat.Ok` — the data of an active pattern on a root, and the hypotheses;
* `Dat.clo` — the main closure of Lemma 6.7 with all histories used here; `clo_ok`;
* `Dat.loc` — the data at one cell for the closed catalog; `loc_ok` — the hypotheses of the localization hold;
* `Dat.part` — formula (14); `Dat.total` — the sum over the leaves;
* `prop_6_8` — the localization for any sufficiently small mismatch bound `τ₂`; `prop_6_8_min` — the minimum per leaf;
* **`proposition_6_8`** — the statement, with the height `H_ed` of the graph chosen by Lemma 6.1 after the count.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open MeasureTheory Finset Quasi
open Chart (Atom Cx facC facC_quasi)
open TagGraph (TagT Basic)
open VonNeumann (nrm Admissible)
open LocalFit (FF Opp ca cr cr_pos cls perm01)
open Separate (IsRes Src Btag OfTag qp_log lemma_6_1)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### The geometry at one cell -/

/-- **The geometry of the present vertices at one cell**, as provided by Lemmas 6.3 and 6.4: the colours, the distance
`d_s`, the current groups, and the ball masks for the pads up to `Hm`. -/
structure Geo {𝒱 𝒢 : Type*} (V : Set 𝒱) (col : 𝒱 → ℕ) (d : 𝒱 → 𝒱 → ℝ) (gr : Finset 𝒢) (gc : 𝒢 → ℕ)
    (cen : 𝒱 → 𝒢) (Bm : 𝒢 → ℝ → Set 𝒱) (L : ℕ) (Hm : ℝ) : Prop where
  colr : ∀ v ∈ V, 1 ≤ col v ∧ col v ≤ L
  dself : ∀ v, d v v = 0
  cenm : ∀ v ∈ V, cen v ∈ gr
  cenc : ∀ v ∈ V, gc (cen v) = col v
  incl : ∀ v ∈ V, ∀ w ∈ V, ∀ h : ℝ, 1 ≤ h → h ≤ Hm → d v w ≤ h → v ∈ Bm (cen w) h
  bmono : ∀ (G : 𝒢) (h h' : ℝ), h ≤ h' → Bm G h ⊆ Bm G h'
  sepr : ∀ G ∈ gr, ∀ G' ∈ gr, G ≠ G' → gc G = gc G' → ∀ h h' : ℝ, 1 ≤ h → h ≤ Hm → 1 ≤ h' → h' ≤ Hm →
    ∀ v ∈ Bm G h, ∀ v' ∈ Bm G' h', 1 < d v v'

/-- **Lemma 6.4 provides the geometry** at a cell of depth `s` at which every present vertex is central.  `idx` is the
admission index on the path to the cell; a group is a colour together with the winning data `gp`. -/
theorem geo_of_path {𝒱 τ : Type*} (p : Mask.PathData τ) (s : ℤ) {V : Set 𝒱} (idx : 𝒱 → ℕ)
    (hV : ∀ v ∈ V, idx v ∈ Icc 1 (p.size s)) (gp : 𝒱 → Mask.GroupData) (col : 𝒱 → ℕ) {L : ℕ}
    (hcol : ∀ v ∈ V, 1 ≤ col v ∧ col v ≤ L) (hcen : ∀ v ∈ V, Mask.Central p (gp v) s (idx v))
    (hmeta : ∀ v ∈ V, ∀ w ∈ V, col v = col w → (gp v).col = (gp w).col) (gr : Finset (ℕ × Mask.GroupData))
    (hgr : ∀ G, G ∈ gr ↔ ∃ v ∈ V, G = (col v, gp v)) :
    Geo V col (fun v w => p.d s (p.tag (idx v)) (p.tag (idx w))) gr Prod.fst (fun v => (col v, gp v))
      (fun G h => {v | v ∈ V ∧ Mask.InMask p G.2 h s (idx v)}) L p.Hmax where
  colr := hcol
  dself v := p.d_self s _
  cenm v hv := (hgr _).2 ⟨v, hv, rfl⟩
  cenc v _ := rfl
  incl v hv w hw h h1 h2 hd := ⟨hv, Mask.mask_inclusion (hcen w hw) h1 h2 (hV v hv) hd⟩
  bmono := by
    rintro G h h' hh v ⟨hv, hb, s0, hs0, v0, hv0, h1, h2, h3⟩
    refine ⟨hv, hb, s0, hs0, v0, hv0, by linarith, h2.trans hh, h3.trans ?_⟩
    have hR : 0 ≤ p.R G.2.col.l := by
      have h4 : (0 : ℝ) ≤ p.d0 := Nat.cast_nonneg _
      have h5 := (Mask.b2_pos (p := p)).le
      unfold Mask.PathData.R
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by linarith)) h5
    exact mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) hR)
  sepr := by
    intro G hG G' hG' hne hc h h' h1 h2 h1' h2' v hv v' hv'
    obtain ⟨x, hx, rfl⟩ := (hgr G).1 hG
    obtain ⟨y, hy, rfl⟩ := (hgr G').1 hG'
    have hcc : col x = col y := hc
    have hgp : gp x ≠ gp y := fun hh => hne (by rw [hcc, hh])
    exact Mask.mask_separation hgp (hmeta x hx y hy hcc) le_rfl le_rfl (hcen y hy) h1 h2 h1' h2' hv.2 hv'.2

/-! ### Names of targets -/

/-- The target of a name; `ge` enumerates the current groups. -/
def tgn {𝒢 : Type*} {L P Nv : ℕ} (ge : Fin Nv → 𝒢) : (Fin L × Fin P) ⊕ (Fin Nv × Fin 4 × Fin P) → Tg 𝒢
  | .inl q => .cum ((q.1 : ℕ) + 1)
  | .inr q => .ball (ge q.1) (q.2.1 : ℕ)

/-- The pad of the target of a name. -/
def pdn {L P Nv : ℕ} : (Fin L × Fin P) ⊕ (Fin Nv × Fin 4 × Fin P) → ℕ
  | .inl q => (q.2 : ℕ)
  | .inr q => (q.2.2 : ℕ)

/-- The rank of the target of a name. -/
def rkn {L P Nv : ℕ} (L₀ : ℕ) : (Fin L × Fin P) ⊕ (Fin Nv × Fin 4 × Fin P) → ℕ
  | .inl q => L₀ - ((q.1 : ℕ) + 1) + 1
  | .inr q => L₀ + 1 + (q.2.1 : ℕ)

theorem rkn_one {L P Nv : ℕ} (L₀ : ℕ) (q : (Fin L × Fin P) ⊕ (Fin Nv × Fin 4 × Fin P)) : 1 ≤ rkn L₀ q := by
  rcases q with q | q
  · show 1 ≤ L₀ - ((q.1 : ℕ) + 1) + 1
    omega
  · show 1 ≤ L₀ + 1 + (q.2.1 : ℕ)
    omega

theorem rkn_le {L P Nv : ℕ} (L₀ : ℕ) (q : (Fin L × Fin P) ⊕ (Fin Nv × Fin 4 × Fin P)) : rkn L₀ q ≤ L₀ + 4 := by
  rcases q with q | q
  · show L₀ - ((q.1 : ℕ) + 1) + 1 ≤ L₀ + 4
    omega
  · show L₀ + 1 + (q.2.1 : ℕ) ≤ L₀ + 4
    have h := q.2.1.isLt
    omega

/-! ### The data -/

/-- **The data of an active pattern** on the cells of a root `[a, a + r)`: `W w` is the kernel at the cell `w`; `I w` are
the original columns available there, with the slot `sl`, the vertex `vx`, the function `φ` and the private weight `ε`;
`z w` are the four basic arguments; `Act` are the active cells; `P` is the number of pads and `L` the number of colours;
`V w` are the present vertices, with the colours `col w` and the distance `d w`; `gr w` are the current groups, `gc` is
the colour of a group, `cen w v` is the current group of `v`, and `Bm w G h` is the ball mask of `G` with the pad `h`. -/
structure Dat (κ 𝒱 𝒢 : Type*) where
  a : ℝ
  r : ℝ
  W : List Bool → ℝ → ℝ → ℂ
  I : List Bool → Finset κ
  sl : κ → Fin 4
  vx : κ → 𝒱
  φ : κ → ℝ → ℂ
  ε : κ → ℂ
  z : List Bool → Fin 4 → Vec (κ ⊕ ℕ)
  Act : Set (List Bool)
  P : ℕ
  L : ℕ
  V : List Bool → Set 𝒱
  col : List Bool → 𝒱 → ℕ
  d : List Bool → 𝒱 → 𝒱 → ℝ
  gr : List Bool → Finset 𝒢
  gc : 𝒢 → ℕ
  cen : List Bool → 𝒱 → 𝒢
  Bm : List Bool → 𝒢 → ℝ → Set 𝒱

/-- **The physical function of a source** is an admissible source in the sense of Lemma 6.6; it is an original column, or
an inserted one of the given rank. -/
theorem so_phys {κ 𝒱 : Type*} {tg : 𝒱 → TagT} {g Hh : ℕ} {a r : ℝ} {I : Finset κ} {sl : κ → Fin 4} {vx : κ → 𝒱}
    {φ : κ → ℝ → ℂ} {ε : κ → ℂ} {l : List (Lab tg)} (hs : ∀ k, Src g Hh (tg (vx k)).2 (sl k) (φ k))
    (hl : ∀ c ∈ l, IsRes c.res) {i : Fin 4} {ρ : ℕ} {v : 𝒱} {y : Vec (κ ⊕ ℕ)}
    (hy : y ∈ Cso a r I sl vx φ ε l i ρ v) :
    ∃ f : ℝ → ℂ, Src g Hh (tg v).2 i f ∧ crd y none = cls (nrm a r f) ∧
      ((∃ k ∈ I, sl k = i ∧ vx k = v ∧ f = φ k) ∨
        ∃ c ∈ l, c.slot = i ∧ c.vtx = v ∧ c.rank = ρ ∧ f = c.fn) := by
  rcases hy with ⟨_, k, hk, h1, h2, rfl⟩ | ⟨n, c, hc, h1, h2, h3, rfl⟩
  · refine ⟨φ k, ?_, colv_phys _ _ _, Or.inl ⟨k, hk, h1, h2, rfl⟩⟩
    rw [← h1, ← h2]
    exact hs k
  · have hm : c ∈ l := List.mem_of_getElem? hc
    refine ⟨c.fn, ?_, colv_phys _ _ _, Or.inr ⟨c, hm, h1, h3, h2, rfl⟩⟩
    rw [← h1, ← h3]
    exact Or.inr ⟨c.β, c.res, hl c hm, rfl⟩

namespace Dat

variable {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT}

/-- The columns at a cell. -/
def cel (S : Dat κ 𝒱 𝒢) (tg : 𝒱 → TagT) (w : List Bool) : Cell (Vec (κ ⊕ ℕ)) (Fil 𝒱) (Lab tg) :=
  mkCell (ca S.a S.r w) (cr S.r w) (oldOf (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε id)
    (oldOf_finite (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε id)

/-- **The data at one cell**, when the columns `l` have been inserted. -/
def loc (S : Dat κ 𝒱 𝒢) (w : List Bool) (l : List (Lab tg)) : Loc (Vec (κ ⊕ ℕ)) 𝒱 𝒢 where
  Pr := (S.cel tg w).pr l
  So := Cso (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε l
  F := fv (ca S.a S.r w) (cr S.r w) (S.W w)
  z := S.z w
  P := S.P
  L := S.L
  V := S.V w
  col := S.col w
  d := S.d w
  gr := S.gr w
  gc := S.gc
  cen := S.cen w
  Bm := S.Bm w

/-- The individual filters of a target; they do not depend on the inserted columns. -/
def fil (S : Dat κ 𝒱 𝒢) (w : List Bool) (i : Fin 4) : Tg 𝒢 → ℕ → Fil 𝒱
  | .cum m, p => ⟨i, S.L - m + 1, {v | v ∈ S.V w ∧ ∃ v' ∈ S.V w, S.col w v' ≤ m ∧
      S.d w v v' ≤ 10 * S.P * ((S.L - m + 1 : ℕ) : ℝ) + p + 1}⟩
  | .ball G j, p => ⟨i, S.L + 1 + j, S.Bm w G (20 * S.P * ((S.L : ℝ) + 1) + 10 * j * S.P + p + 1)⟩

theorem fam_eq (S : Dat κ 𝒱 𝒢) (w : List Bool) (l : List (Lab tg)) (i : Fin 4) (t : Tg 𝒢) (p : ℕ) :
    (S.loc w l).fam i t p = S.fil w i t p := by
  cases t with
  | cum m => rfl
  | ball G j => rfl

theorem wr_eq (S : Dat κ 𝒱 𝒢) (w : List Bool) (l : List (Lab tg)) (i : Fin 4) (w' : List (ℕ × Bool)) :
    (S.loc w l).wr i w' = w'.map fun q => (S.fil w i (.cum q.1), q.2) := by
  show List.map (fun q : ℕ × Bool => ((S.loc w l).fam i (.cum q.1), q.2)) w' =
    List.map (fun q : ℕ × Bool => (S.fil w i (.cum q.1), q.2)) w'
  refine List.map_congr_left fun q _ => ?_
  exact Prod.ext (funext fun p => S.fam_eq w l i (.cum q.1) p) rfl

theorem fil_slot (S : Dat κ 𝒱 𝒢) (w : List Bool) (i : Fin 4) (t : Tg 𝒢) (p : ℕ) : (S.fil w i t p).slot = i := by
  cases t with
  | cum m => rfl
  | ball G j => rfl

theorem fil_sub (S : Dat κ 𝒱 𝒢) {w : List Bool} (hb : ∀ G h, S.Bm w G h ⊆ S.V w) (i : Fin 4) (t : Tg 𝒢) (p : ℕ) :
    (S.fil w i t p).mask ⊆ S.V w := by
  cases t with
  | cum m => exact fun v hv => hv.1
  | ball G j => exact hb G _

theorem fil_rank (S : Dat κ 𝒱 𝒢) {Nv : ℕ} (ge : Fin Nv → 𝒢) (w : List Bool) (i : Fin 4)
    (q : (Fin S.L × Fin S.P) ⊕ (Fin Nv × Fin 4 × Fin S.P)) :
    (S.fil w i (tgn ge q) (pdn q)).rank = rkn S.L q := by
  rcases q with q | q
  · rfl
  · rfl

/-- **The main closure**: all histories which consist of a word of at most `n` individual cumulative projections and
complements on a basic argument, and of one individual target filter. -/
def clo (S : Dat κ 𝒱 𝒢) (tg : 𝒱 → TagT) (n : ℕ) {Nv : ℕ} (ge : List Bool → Fin Nv → 𝒢) :
    Closure κ (Nm n S.L S.P Nv) tg where
  a := S.a
  r := S.r
  old w := oldOf (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε id
  fin w := oldOf_finite (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε id
  src w i v := {f | ∃ k ∈ S.I w, S.sl k = i ∧ S.vx k = v ∧ f = S.φ k}
  hist w nm := ⟨S.fil w nm.1 (tgn (ge w) nm.2.2) (pdn nm.2.2),
    (wdl nm.2.1).map fun q : Fin S.L × Bool × Fin S.P => (S.fil w nm.1 (.cum ((q.1 : ℕ) + 1)) (q.2.2 : ℕ), q.2.1),
    S.z w nm.1⟩
  slh nm := nm.1
  rkh nm := rkn S.L nm.2.2
  Act := S.Act
  vis := S.V

/-- **The hypotheses on the data.**  The tags have height at most `Hh`; the original columns are pure columns with the
tags of their vertices, and their inverse square private weights are at most `Dn`; there are at most `n₀` of them at an
active cell.  The basic arguments have no fresh coordinates, the one in the slot `u₀` is in the range of the original
columns, and the product of the four local sizes is at most `Z₀`.  The kernels are admissible.  There are at most `M`
active cells on a path, and at most `Nv` current groups.  The geometry is that of Lemma 6.4 for all pads up to `Hm`. -/
structure Ok (S : Dat κ 𝒱 𝒢) (tg : 𝒱 → TagT) (u₀ : Fin 4) (g Hh M Nv : ℕ) (D₀ Dn n₀ Z₀ Hm : ℝ) : Prop where
  hr : 0 < S.r
  hP : 0 < S.P
  hL : 1 ≤ S.L
  tags : ∀ v, Btag Hh (tg v).2
  srcs : ∀ k, Src g Hh (tg (S.vx k)).2 (S.sl k) (S.φ k)
  priv : ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 ∧ (e₀⁻¹) ^ 2 ≤ Dn ∧ ∀ k, e₀ ≤ ‖S.ε k‖
  base : ∀ w l, S.z w l ∈ Fre κ 0
  guard : ∀ w ∈ S.Act, S.z w u₀ ∈ Submodule.span ℂ
    (oldOf (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε id ⟨u₀, 0, S.V w⟩)
  size : ∀ w ∈ S.Act, ∏ l, ‖S.z w l‖ ≤ Z₀
  ker : ∀ w ∈ S.Act, Admissible (ca S.a S.r w) (cr S.r w) D₀ (S.W w)
  cols : ∀ w ∈ S.Act, ((S.I w).card : ℝ) ≤ n₀
  act : ∀ w, actc S.Act w ≤ M
  vmono : ∀ b w, S.V w ⊆ S.V (b :: w)
  bsub : ∀ w G h, S.Bm w G h ⊆ S.V w
  grc : ∀ w ∈ S.Act, (S.gr w).card ≤ Nv
  geo : ∀ w ∈ S.Act, Geo (S.V w) (S.col w) (S.d w) (S.gr w) S.gc (S.cen w) (S.Bm w) S.L Hm
  top : 20 * S.P * ((S.L : ℝ) + 1) + 31 * S.P ≤ Hm

/-- **The conclusion of Lemma 6.1 at the active cells**, for pure columns of complexity at most `Ht` in two distinct
slots, with the bound `τ₂`. -/
def Mis (S : Dat κ 𝒱 𝒢) (tg : 𝒱 → TagT) (g Ht : ℕ) (D₀ τ₂ : ℝ) : Prop := ∀ w ∈ S.Act, ∀ v v' : 𝒱,
  1 < S.d w v v' → ∀ (σ : Equiv.Perm (Fin 4)) (A : Atom (Fin (tg v).1)) (B : Atom (Fin (tg v').1)) (u u' : ℝ → ℂ),
    Cx g Ht A → Cx g Ht B → OfTag (σ 0) (tg v).2 A → OfTag (σ 1) (tg v').2 B →
      Opp (ca S.a S.r w) (cr S.r w) D₀ (S.W w) u u' → ‖FF (cr S.r w) (S.W w) σ A.eval B.eval u u'‖ ≤ τ₂

/-! ### The main closure -/

theorem clo_ok {S : Dat κ 𝒱 𝒢} {u₀ : Fin 4} {g Hh M Nv : ℕ} {D₀ Dn n₀ Z₀ Hm : ℝ}
    (h : S.Ok tg u₀ g Hh M Nv D₀ Dn n₀ Z₀ Hm) (n : ℕ) (ge : List Bool → Fin Nv → 𝒢) :
    (S.clo tg n ge).Ok g Hh M (S.L + 4) n where
  hr := h.hr
  tags := h.tags
  fresh w f x hx := oldOf_fre (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε id f x hx
  srcs := by
    rintro w i v f ⟨k, _, rfl, rfl, rfl⟩
    exact h.srcs k
  base w nm := h.base w nm.1
  slot w nm := S.fil_slot w nm.1 (tgn (ge w) nm.2.2) (pdn nm.2.2)
  rank w nm := S.fil_rank (ge w) w nm.1 nm.2.2
  one nm := rkn_one S.L nm.2.2
  top nm := rkn_le S.L nm.2.2
  word w nm := by
    show ((wdl nm.2.1).map fun q : Fin S.L × Bool × Fin S.P =>
      (S.fil w nm.1 (.cum ((q.1 : ℕ) + 1)) (q.2.2 : ℕ), q.2.1)).length ≤ n
    rw [List.length_map]
    exact wdl_len nm.2.1
  act := h.act
  vmono := h.vmono
  vmask w nm := S.fil_sub (h.bsub w) nm.1 (tgn (ge w) nm.2.2) (pdn nm.2.2)

/-- **Every individual history of the localization has a name.** -/
theorem name_ex (S : Dat κ 𝒱 𝒢) (tg : 𝒱 → TagT) (n : ℕ) {Nv : ℕ} (ge : List Bool → Fin Nv → 𝒢) {w : List Bool}
    (hge : ∀ G ∈ S.gr w, ∃ i, ge w i = G) (l : List (Lab tg)) (i : Fin 4) {t : Tg 𝒢} (ht : (S.loc w l).val t)
    {p : ℕ} (hp : p < S.P) {w' : List (ℕ × Bool)} (hn : w'.length ≤ n) (hL : ∀ q ∈ w', 1 ≤ q.1 ∧ q.1 ≤ S.L)
    {v : List (Fil 𝒱 × Bool)} (hv : Pick S.P (w'.map fun q => (S.fil w i (.cum q.1), q.2)) v) :
    ∃ nm : Nm n S.L S.P Nv, (S.clo tg n ge).hist w nm = ⟨S.fil w i t p, v, S.z w i⟩ ∧
      (S.clo tg n ge).rkh nm = (S.loc w l).trk t := by
  obtain ⟨c, hc, hvc⟩ := pick_code (P := S.P) (L := S.L) (fun m p => S.fil w i (.cum m) p) w' v hL hv
  obtain ⟨f, hf⟩ := wdl_surj n c (by
    rw [hc]
    exact hn)
  have hw : ((wdl f).map fun q : Fin S.L × Bool × Fin S.P =>
      (S.fil w i (.cum ((q.1 : ℕ) + 1)) (q.2.2 : ℕ), q.2.1)) = v := by
    rw [hf]
    exact hvc.symm
  cases t with
  | cum m =>
    obtain ⟨h1, h2⟩ : 1 ≤ m ∧ m ≤ S.L := ht
    have e : m - 1 + 1 = m := Nat.sub_add_cancel h1
    refine ⟨(i, f, .inl (⟨m - 1, by omega⟩, ⟨p, hp⟩)), ?_, ?_⟩
    · show (⟨S.fil w i (.cum (m - 1 + 1)) p, (wdl f).map fun q : Fin S.L × Bool × Fin S.P =>
        (S.fil w i (.cum ((q.1 : ℕ) + 1)) (q.2.2 : ℕ), q.2.1), S.z w i⟩ : Hist (Vec (κ ⊕ ℕ)) (Fil 𝒱)) =
          ⟨S.fil w i (.cum m) p, v, S.z w i⟩
      rw [hw, e]
    · show S.L - (m - 1 + 1) + 1 = S.L - m + 1
      rw [e]
  | ball G j =>
    obtain ⟨h1, h2⟩ : G ∈ S.gr w ∧ j < 4 := ht
    obtain ⟨i₀, hi₀⟩ := hge G h1
    refine ⟨(i, f, .inr (i₀, ⟨j, h2⟩, ⟨p, hp⟩)), ?_, rfl⟩
    show (⟨S.fil w i (.ball (ge w i₀) j) p, (wdl f).map fun q : Fin S.L × Bool × Fin S.P =>
      (S.fil w i (.cum ((q.1 : ℕ) + 1)) (q.2.2 : ℕ), q.2.1), S.z w i⟩ : Hist (Vec (κ ⊕ ℕ)) (Fil 𝒱)) =
        ⟨S.fil w i (.ball G j) p, v, S.z w i⟩
    rw [hw, hi₀]

/-! ### The hypotheses at one cell -/

section OneCell

variable {S : Dat κ 𝒱 𝒢} {u₀ : Fin 4} {g Hh M Nv n Ht : ℕ} {D₀ Dn n₀ Z₀ Hm τ τ₂ : ℝ}
  {ge : List Bool → Fin Nv → 𝒢} {nn : ℕ → ℝ} {cat : List Bool → List (Lab tg)}

theorem Ok.dn_pos (h : S.Ok tg u₀ g Hh M Nv D₀ Dn n₀ Z₀ Hm) : 0 < Dn := by
  obtain ⟨e₀, he, _, hD, _⟩ := h.priv
  exact (pow_pos (inv_pos.2 he) 2).trans_le hD

/-- **One test (13) as a bound for the form**, with arbitrary spectators. -/
theorem test_one (h : S.Ok tg u₀ g Hh M Nv D₀ Dn n₀ Z₀ Hm) (hC : (S.clo tg n ge).Closed D₀ Dn τ n₀ nn cat)
    (hτ : 0 ≤ τ) {w : List Bool} (hw : w ∈ S.Act) {i i' : Fin 4} (hi : i' ≠ i) {nm : Nm n S.L S.P Nv} {f : Fil 𝒱}
    {v : List (Fil 𝒱 × Bool)} (hnm : (S.clo tg n ge).hist w nm = ⟨f, v, S.z w i⟩) {R : ℕ}
    (hrk : (S.clo tg n ge).rkh nm = R) (hf : f.slot = i) {ρ : ℕ} (hρ : ρ < R) {a' : 𝒱} (ha : a' ∈ f.mask)
    {φ : Vec (κ ⊕ ℕ)} (hφ : φ ∈ (S.loc w (cat w)).So i' ρ a') (x : Fin 4 → Vec (κ ⊕ ℕ)) :
    ‖(S.loc w (cat w)).F (Function.update (Function.update x i' φ) i
        (ltr (S.loc w (cat w)).Pr f false (act (S.loc w (cat w)).Pr v (S.z w i))))‖ ≤
      τ / √(Dn * nn (R - 1)) * ‖S.z w i‖ * oth x i' i := by
  obtain ⟨σ, rfl, rfl⟩ := perm01 hi
  have hrw := cr_pos h.hr w
  have hφ1 : φ ∈ Cso (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε (cat w) (σ 0) ρ a' := hφ
  obtain ⟨F, f1, f2, f3⟩ := so_phys (tg := tg) (sl := S.sl) (vx := S.vx) (φ := S.φ) h.srcs (fun c hc => (hC.label w c hc).1) hφ1
  obtain ⟨y, hy⟩ : ∃ y : Vec (κ ⊕ ℕ),
      y = ltr (S.loc w (cat w)).Pr f false (act (S.loc w (cat w)).Pr v (S.z w (σ 1))) := ⟨_, rfl⟩
  have hrsd : (S.clo tg n ge).rsd w (cat w) nm = lft (ca S.a S.r w) (cr S.r w) (crd y none) := by
    unfold Closure.rsd
    rw [hnm, hy, ltr_false]
    first
      | done
      | rfl
  have hav : (S.clo tg n ge).Avail w (cat w) (σ 0) R a' F := by
    rcases f3 with h2 | ⟨c, hc, c1, c2, c3, c4⟩
    · exact Or.inl h2
    · exact Or.inr ⟨c, hc, c1, c2, by rw [c3]; exact hρ, c4⟩
  have hT : ∀ u u' : ℝ → ℂ, Opp (ca S.a S.r w) (cr S.r w) D₀ (S.W w) u u' →
      ‖FF (cr S.r w) (S.W w) σ F (lft (ca S.a S.r w) (cr S.r w) (crd y none)) u u'‖ ≤
        τ / √(Dn * nn (R - 1)) * ‖S.z w (σ 1)‖ := by
    intro u u' hO
    have h1 := hC.test w hw nm σ a' F (S.W w) u u'
    rw [hrsd, hrk, hnm] at h1
    exact h1 hf.symm ha hav hO
  have hB : 0 ≤ τ / √(Dn * nn (R - 1)) * ‖S.z w (σ 1)‖ :=
    mul_nonneg (div_nonneg hτ (Real.sqrt_nonneg _)) (norm_nonneg _)
  rw [← hy]
  exact fv_two hrw (h.ker w hw) hB σ x (src_l2 f1 _ _) (lft_l2 hrw (crd y none)) f2 (cls_lft hrw (crd y none)).symm hT

/-- **The pair mismatch as a bound for the form.** -/
theorem mis_one (hg : 5 ≤ g) (h : S.Ok tg u₀ g Hh M Nv D₀ Dn n₀ Z₀ Hm) (hHt : ∀ v, facC (tg v).1 Hh 2 ≤ Ht)
    (hM : S.Mis tg g Ht D₀ τ₂) (hτ₂ : 0 ≤ τ₂) {w : List Bool} (hw : w ∈ S.Act) {l : List (Lab tg)}
    (hl : ∀ c ∈ l, IsRes c.res) {i j : Fin 4} (hij : i ≠ j) {ρ ρ' : ℕ} {a₁ a₂ : 𝒱} (hd : 1 < S.d w a₁ a₂)
    {φ φ' : Vec (κ ⊕ ℕ)} (hφ : φ ∈ (S.loc w l).So i ρ a₁) (hφ' : φ' ∈ (S.loc w l).So j ρ' a₂)
    (x : Fin 4 → Vec (κ ⊕ ℕ)) :
    ‖(S.loc w l).F (Function.update (Function.update x i φ) j φ')‖ ≤ τ₂ * oth x i j := by
  obtain ⟨σ, rfl, rfl⟩ := perm01 hij
  have hφ1 : φ ∈ Cso (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε l (σ 0) ρ a₁ := hφ
  have hφ2 : φ' ∈ Cso (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε l (σ 1) ρ' a₂ := hφ'
  obtain ⟨F, f1, f2, _⟩ := so_phys (tg := tg) (sl := S.sl) (vx := S.vx) (φ := S.φ) h.srcs hl hφ1
  obtain ⟨F', f1', f2', _⟩ := so_phys (tg := tg) (sl := S.sl) (vx := S.vx) (φ := S.φ) h.srcs hl hφ2
  obtain ⟨c, A, hc, hA, tA, eA⟩ := src_atom hg (h.tags a₁) (hHt a₁) f1
  obtain ⟨c', A', hc', hA', tA', eA'⟩ := src_atom hg (h.tags a₂) (hHt a₂) f1'
  have hT : ∀ u u' : ℝ → ℂ, Opp (ca S.a S.r w) (cr S.r w) D₀ (S.W w) u u' →
      ‖FF (cr S.r w) (S.W w) σ F F' u u'‖ ≤ τ₂ := by
    intro u u' hO
    rw [eA, eA']
    exact FF_scal σ hc hc' (hM w hw a₁ a₂ hd σ A A' u u' hA hA' tA tA' hO)
  exact fv_two (cr_pos h.hr w) (h.ker w hw) hτ₂ σ x (src_l2 f1 _ _) (src_l2 f1' _ _) f2 f2' hT

/-- **The hypotheses of the localization hold at every active cell**, for the closed catalog. -/
theorem loc_ok (hg : 5 ≤ g) (h : S.Ok tg u₀ g Hh M Nv D₀ Dn n₀ Z₀ Hm) (hn₀ : 1 ≤ n₀)
    (hge : ∀ w ∈ S.Act, ∀ G ∈ S.gr w, ∃ i, ge w i = G) (hC : (S.clo tg n ge).Closed D₀ Dn τ n₀ nn cat)
    (hτ : 0 ≤ τ) (hHt : ∀ v, facC (tg v).1 Hh 2 ≤ Ht) (hM : S.Mis tg g Ht D₀ τ₂) (hτ₂ : 0 ≤ τ₂) {w : List Bool}
    (hw : w ∈ S.Act) : (S.loc w (cat w)).Ok u₀ n (fun R => √(Dn * nn R)) τ τ₂ Hm := by
  obtain ⟨e₀, he, he1, hD, hε⟩ := h.priv
  have hrw := cr_pos h.hr w
  have hG := h.geo w hw
  have hDp := h.dn_pos
  have hn : ∀ R, 0 < nn R := fun R => by
    have h1 := hC.mono (Nat.zero_le R)
    rw [hC.start] at h1
    linarith
  have hres : ∀ c ∈ cat w, IsRes c.res := fun c hc => (hC.label w c hc).1
  have hcnt : ∀ R, ((S.I w).card : ℝ) + cntle Lab.rank R (cat w) ≤ nn R := fun R => by
    have h1 := hC.count w R
    have h2 := h.cols w hw
    linarith
  exact
    { hP := h.hP
      four := fv_four hrw (h.ker w hw)
      ctr := (S.cel tg w).ctr (cat w)
      Npos := fun R => Real.sqrt_pos.2 (mul_pos hDp (hn R))
      Nmono := fun R R' hR => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hC.mono hR) hDp.le)
      hτ := hτ
      hτ₂ := hτ₂
      src := by
        intro f y
        have h1 := rng_dom (tg := tg) (a := ca S.a S.r w) (r := cr S.r w) (I := S.I w) (sl := S.sl) (vx := S.vx)
          (φ := S.φ) (ε := S.ε) (l := cat w)
          (hf := oldOf_finite (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε id) he he1 (fun k _ => hε k) hD
          (f := f) (q := nn f.rank) (hcnt f.rank) (x := (S.cel tg w).pr (cat w) f y)
          ((S.cel tg w).pr_mem (cat w) f y)
        exact h1.mono (fun φ hφ => hφ)
          (mul_le_mul_of_nonneg_left ((S.cel tg w).pr_norm (cat w) f y) (Real.sqrt_nonneg _))
      base := by
        have hsub : oldOf (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε id ⟨u₀, 0, S.V w⟩ ⊆
            (S.cel tg w).gen (cat w) ⟨u₀, 0, S.V w⟩ := fun y hy => Or.inl hy
        have hx : S.z w u₀ ∈ (S.cel tg w).rng (cat w) ⟨u₀, 0, S.V w⟩ :=
          Submodule.span_mono hsub (h.guard w hw)
        exact rng_dom (tg := tg) (a := ca S.a S.r w) (r := cr S.r w) (I := S.I w) (sl := S.sl) (vx := S.vx)
          (φ := S.φ) (ε := S.ε) (l := cat w)
          (hf := oldOf_finite (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε id) he he1 (fun k _ => hε k) hD
          (f := ⟨u₀, 0, S.V w⟩) (q := nn 0) (hcnt 0) (x := S.z w u₀) hx
      test := by
        intro i t ht p hp w' hn' hL v hv i' hi ρ hρ a' ha φ hφ x
        rw [S.wr_eq w (cat w) i w'] at hv
        obtain ⟨nm, hnm, hrk⟩ := S.name_ex tg n ge (hge w hw) (cat w) i ht hp hn' hL hv
        rw [S.fam_eq w (cat w) i t p] at ha ⊢
        exact test_one h hC hτ hw hi hnm hrk (S.fil_slot w i t p) hρ ha hφ x
      mis := by
        intro i j hij ρ ρ' a₁ a₂ hd φ hφ φ' hφ' x
        exact mis_one hg h hHt hM hτ₂ hw hres hij hd hφ hφ' x
      colr := hG.colr
      dself := hG.dself
      cenm := hG.cenm
      cenc := hG.cenc
      incl := hG.incl
      bmono := hG.bmono
      sepr := hG.sepr
      top := h.top }

end OneCell

/-! ### The localized form -/

/-- **Formula (14)**: the contribution of one leaf at the cell `w`, summed over the current groups of its colour. -/
def part (S : Dat κ 𝒱 𝒢) (w : List Bool) (l : List (Lab tg)) (lf : Leaf) : ℂ :=
  ∑ G ∈ (S.gr w).filter (fun G => S.gc G = lf.col), (S.loc w l).F ((S.loc w l).zf lf G)

/-- The sum of the contributions of all leaves of the search with at most `n` splits and the initial guard `u₀`.  The
leaves do not depend on the cell. -/
def total (S : Dat κ 𝒱 𝒢) (u₀ : Fin 4) (n : ℕ) (w : List Bool) (l : List (Lab tg)) : ℂ :=
  ((srch n 1 S.L u₀ none fun _ => []).map fun lf => S.part w l lf).sum

/-- The leaves of the search: there are at most `L`. -/
theorem leaves_le (S : Dat κ 𝒱 𝒢) (hL : 1 ≤ S.L) (u₀ : Fin 4) (n : ℕ) :
    (srch n 1 S.L u₀ none fun _ => []).length ≤ S.L := by
  have h := srch_len n 1 S.L u₀ none (fun _ => []) hL
  omega

/-- **The localization at one active cell.** -/
theorem loc_cell {S : Dat κ 𝒱 𝒢} {u₀ : Fin 4} {g Hh M Nv n Ht : ℕ} {D₀ Dn n₀ Z₀ Hm τ τ₂ : ℝ}
    {ge : List Bool → Fin Nv → 𝒢} {nn : ℕ → ℝ} {cat : List Bool → List (Lab tg)} (hg : 5 ≤ g)
    (h : S.Ok tg u₀ g Hh M Nv D₀ Dn n₀ Z₀ Hm) (hn₀ : 1 ≤ n₀)
    (hge : ∀ w ∈ S.Act, ∀ G ∈ S.gr w, ∃ i, ge w i = G) (hC : (S.clo tg n ge).Closed D₀ Dn τ n₀ nn cat)
    (hτ : 0 ≤ τ) (hHt : ∀ v, facC (tg v).1 Hh 2 ≤ Ht) (hM : S.Mis tg g Ht D₀ τ₂) (hτ₂ : 0 ≤ τ₂)
    (hn : S.L ≤ 2 ^ n) {w : List Bool} (hw : w ∈ S.Act) :
    ‖(S.loc w (cat w)).F (S.z w) - S.total u₀ n w (cat w)‖ ≤
      S.L * (((1 + 4 * Nv) * τ + Nv * (τ₂ * (Dn * nn (S.L + 1)))) * Z₀) := by
  have hDp := h.dn_pos
  have hy : 0 ≤ nn (S.L + 1) := by
    have h1 := hC.mono (Nat.zero_le (S.L + 1))
    rw [hC.start] at h1
    linarith
  have h1 : ‖(S.loc w (cat w)).F (S.z w) - S.total u₀ n w (cat w)‖ ≤
      S.L * (((1 + 4 * (S.gr w).card) * τ + (S.gr w).card * (τ₂ * √(Dn * nn (S.L + 1)) ^ 2)) * ∏ l, ‖S.z w l‖) :=
    loc_bound (loc_ok hg h hn₀ hge hC hτ hHt hM hτ₂ hw) h.hL hn
  have h2 : ((S.gr w).card : ℝ) ≤ Nv := by exact_mod_cast h.grc w hw
  have h3 : √(Dn * nn (S.L + 1)) ^ 2 = Dn * nn (S.L + 1) := Real.sq_sqrt (mul_nonneg hDp.le hy)
  have h4 : 0 ≤ τ₂ * (Dn * nn (S.L + 1)) := mul_nonneg hτ₂ (mul_nonneg hDp.le hy)
  have h5 : (0 : ℝ) ≤ Nv := Nat.cast_nonneg _
  rw [h3] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hτ) (mul_le_mul_of_nonneg_right h2 h4))
    (h.size w hw) (prod_nonneg fun _ _ => norm_nonneg _) ?_
  exact add_nonneg (mul_nonneg (by linarith) hτ) (mul_nonneg h5 h4)

end Dat

/-! ### The budgets -/

/-- A power with a polynomial exponent. -/
theorem pow_le_qp' {f x : ℝ} {C K₀ n : ℕ} (hx : 0 ≤ x) (hf0 : 0 ≤ f) (hf : f ≤ qp C x)
    (hn : (n : ℝ) ≤ K₀ * (1 + x) ^ K₀) : f ^ n ≤ qp (K₀ * C + (K₀ + C)) x := by
  calc f ^ n ≤ qp C x ^ n := pow_le_pow_left₀ hf0 hf n
    _ = Real.exp (n * (C * (1 + x) ^ C)) := by
        unfold qp
        rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h1 : 0 ≤ (C : ℝ) * (1 + x) ^ C := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
        calc (n : ℝ) * (C * (1 + x) ^ C) ≤ K₀ * (1 + x) ^ K₀ * (C * (1 + x) ^ C) :=
              mul_le_mul_of_nonneg_right hn h1
          _ = ((K₀ * C : ℕ) : ℝ) * (1 + x) ^ (K₀ + C) := by
              rw [Nat.cast_mul, pow_add]
              ring
          _ ≤ _ := exponent_mono (Nat.le_add_right _ _) (Nat.le_add_left _ _) hx

/-- **The budgets**, in terms of one parameter `x` (a power of `k`): the number `L` of colours is at most `K₀(1+x)^{K₀}`;
the number `P` of pads, the height `Hh` of the tags, the multiplicity `M`, the number `Nv` of current groups, the bound
`Dn` for the inverse private weights, the number `n₀` of original columns and the local size `Z₀` are at most
`exp(K₀(1+x)^{K₀})`. -/
structure Budget (K₀ : ℕ) (x : ℝ) (L P Hh M Nv : ℕ) (Dn n₀ Z₀ : ℝ) : Prop where
  hx : 0 ≤ x
  hM : 1 ≤ M
  hn : 1 ≤ n₀
  hZ : 1 ≤ Z₀
  bL : (L : ℝ) ≤ K₀ * (1 + x) ^ K₀
  bP : (P : ℝ) ≤ qp K₀ x
  bH : (Hh : ℝ) ≤ qp K₀ x
  bM : (M : ℝ) ≤ qp K₀ x
  bV : (Nv : ℝ) ≤ qp K₀ x
  bD : Dn ≤ qp K₀ x
  bn : n₀ ≤ qp K₀ x
  bZ : Z₀ ≤ qp K₀ x

theorem Budget.bL' {K₀ : ℕ} {x : ℝ} {L P Hh M Nv : ℕ} {Dn n₀ Z₀ : ℝ} (h : Budget K₀ x L P Hh M Nv Dn n₀ Z₀) :
    (L : ℝ) ≤ qp K₀ x := by
  refine h.bL.trans ?_
  unfold qp
  linarith [Real.add_one_le_exp ((K₀ : ℝ) * (1 + x) ^ K₀)]

theorem exp_le_qp (x : ℝ) : Real.exp x ≤ qp 1 x := by
  unfold qp
  rw [Nat.cast_one, one_mul, pow_one]
  exact Real.exp_le_exp.2 (by linarith)

/-- **The first choice**: the tolerance `τ₃` of the tests, and the budgets of the main closure. -/
theorem bud1 (K₀ : ℕ) : ∃ K₁ : ℕ, ∀ {x Dn n₀ Z₀ : ℝ} {L P Hh M Nv : ℕ}, Budget K₀ x L P Hh M Nv Dn n₀ Z₀ → 1 ≤ L →
    0 < Dn → ∃ τ : ℝ, 0 < τ ∧ 2 * (M * L * (1 + 4 * Nv) * Z₀) * τ = Real.exp (-x) ∧
      Sizes K₁ x Dn τ n₀ Hh M (L + 4) (Nat.clog 2 L) (Fintype.card (Nm (Nat.clog 2 L) L P Nv)) := by
  obtain ⟨eV, heV⟩ : ∃ eV : ℕ, eV = 2 + 1 + (4 + K₀) := ⟨_, rfl⟩
  obtain ⟨eB, heB⟩ : ∃ eB : ℕ, eB = 2 + (K₀ + (2 + K₀)) + 1 := ⟨_, rfl⟩
  obtain ⟨eW, heW⟩ : ∃ eW : ℕ, eW = K₀ * eB + (K₀ + eB) := ⟨_, rfl⟩
  obtain ⟨eT, heT⟩ : ∃ eT : ℕ, eT = 2 + (K₀ + K₀) + (K₀ + (4 + K₀)) := ⟨_, rfl⟩
  obtain ⟨eτ, heτ⟩ : ∃ eτ : ℕ, eτ = 2 + (K₀ + K₀ + eV + K₀) + 1 := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, K₁ = K₀ + 4 + eτ + (4 + (eW + eT)) := ⟨_, rfl⟩
  refine ⟨K₁, ?_⟩
  intro x Dn n₀ Z₀ L P Hh M Nv hB hL hD
  have hx := hB.hx
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hB.hM
  have hV0 : (0 : ℝ) ≤ Nv := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hZ0 := hB.hZ
  have bL := hB.bL'
  have b4 : (4 : ℝ) ≤ qp 4 x := by exact_mod_cast nat_le_qp 4 hx
  have b2 : (2 : ℝ) ≤ qp 2 x := by exact_mod_cast nat_le_qp 2 hx
  have b1 : (1 : ℝ) ≤ qp 1 x := one_le_qp 1 hx
  have m0 : K₀ ≤ K₁ := by omega
  -- the tolerance
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = M * L * (1 + 4 * Nv) * Z₀ := ⟨_, rfl⟩
  have hV1 : (1 : ℝ) ≤ 1 + 4 * Nv := by linarith
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hQ2 : 0 < 2 * Q := by linarith
  have bV : (1 : ℝ) + 4 * Nv ≤ qp eV x := by
    rw [heV]
    exact add_le_qp hx b1 (mul_le_qp hx b4 hV0 hB.bV)
  have bQ : Q ≤ qp (K₀ + K₀ + eV + K₀) x := by
    rw [hQ]
    exact mul_le_qp hx (mul_le_qp hx (mul_le_qp hx hB.bM (by linarith) bL) (by linarith) bV) (by linarith) hB.bZ
  have bτ : 2 * Q * Real.exp x ≤ qp eτ x := by
    rw [heτ]
    exact mul_le_qp hx (mul_le_qp hx b2 hQ0.le bQ) (Real.exp_pos x).le (exp_le_qp x)
  -- the number of names
  have hclog : ((Nat.clog 2 L : ℕ) : ℝ) ≤ K₀ * (1 + x) ^ K₀ := by
    have h1 : Nat.clog 2 L ≤ L := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := L)).le
    refine le_trans ?_ hB.bL
    exact_mod_cast h1
  have h2P : (0 : ℝ) ≤ 2 * P := by linarith
  have h4P : (0 : ℝ) ≤ 4 * P := by linarith
  have hb0 : (0 : ℝ) ≤ (L : ℝ) * (2 * P) + 1 := by
    have h1 : 0 ≤ (L : ℝ) * (2 * P) := mul_nonneg (by linarith) h2P
    linarith
  have hbase : (L : ℝ) * (2 * P) + 1 ≤ qp eB x := by
    rw [heB]
    exact add_le_qp hx (mul_le_qp hx bL h2P (mul_le_qp hx b2 hP0 hB.bP)) b1
  have hpow : ((L : ℝ) * (2 * P) + 1) ^ Nat.clog 2 L ≤ qp eW x := by
    rw [heW]
    exact pow_le_qp' hx hb0 hbase hclog
  have hT0 : (0 : ℝ) ≤ (L : ℝ) * P + Nv * (4 * P) :=
    add_nonneg (mul_nonneg (by linarith) hP0) (mul_nonneg hV0 h4P)
  have hT : (L : ℝ) * P + Nv * (4 * P) ≤ qp eT x := by
    rw [heT]
    exact add_le_qp hx (mul_le_qp hx bL hP0 hB.bP) (mul_le_qp hx hB.bV h4P (mul_le_qp hx b4 hP0 hB.bP))
  have hN : (4 : ℝ) * (((L : ℝ) * (2 * P) + 1) ^ Nat.clog 2 L * ((L : ℝ) * P + Nv * (4 * P))) ≤
      qp (4 + (eW + eT)) x :=
    mul_le_qp hx b4 (mul_nonneg (pow_nonneg hb0 _) hT0) (mul_le_qp hx hpow hT0 hT)
  have hcard : ((Fintype.card (Nm (Nat.clog 2 L) L P Nv) : ℕ) : ℝ) =
      4 * (((L : ℝ) * (2 * P) + 1) ^ Nat.clog 2 L * ((L : ℝ) * P + Nv * (4 * P))) := by
    rw [nm_card]
    push_cast
    first
      | done
      | ring
  -- the ranks
  have hrk : ((L + 4 : ℕ) : ℝ) ≤ ((K₀ + 4 : ℕ) : ℝ) * (1 + x) ^ K₀ := by
    have h1 : (1 : ℝ) ≤ (1 + x) ^ K₀ := one_le_pow₀ (by linarith)
    have h2 := hB.bL
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, add_mul]
    linarith
  have hτ : 0 < Real.exp (-x) / (2 * Q) := div_pos (Real.exp_pos _) hQ2
  refine ⟨Real.exp (-x) / (2 * Q), hτ, ?_, ?_⟩
  · rw [← hQ]
    exact mul_div_cancel₀ _ hQ2.ne'
  · exact
      { hx := hx
        hD := hD
        hτ := hτ
        hn := hB.hn
        hM := hB.hM
        bH := hB.bH.trans (qp_mono m0 hx)
        bM := hB.bM.trans (qp_mono m0 hx)
        bN := by
          rw [hcard]
          exact hN.trans (qp_mono (by omega) hx)
        bD := hB.bD.trans (qp_mono m0 hx)
        bτ := by
          have e : 1 / (Real.exp (-x) / (2 * Q)) = 2 * Q * Real.exp x := by
            rw [one_div_div, Real.exp_neg, div_inv_eq_mul]
          rw [e]
          exact bτ.trans (qp_mono (by omega) hx)
        bn := hB.bn.trans (qp_mono m0 hx)
        bm := hclog.trans (exponent_mono m0 m0 hx)
        bΛ := hrk.trans (exponent_mono (by omega) m0 hx) }

/-- **The second choice**: the mismatch bound `τ₂`, after the count `y` of the main catalog. -/
theorem bud2 (K₀ K₂ : ℕ) : ∃ K₃ : ℕ, ∀ {x Dn n₀ Z₀ y τ₂ : ℝ} {L P Hh M Nv : ℕ}, Budget K₀ x L P Hh M Nv Dn n₀ Z₀ →
    0 ≤ Dn → 0 ≤ y → y ≤ qp K₂ x → τ₂ ≤ (qp K₃ x)⁻¹ →
      2 * (M * L * Nv * (Dn * y) * Z₀) * τ₂ ≤ Real.exp (-x) := by
  obtain ⟨K₃, hK₃⟩ : ∃ K₃ : ℕ, K₃ = 2 + (K₀ + K₀ + K₀ + (K₀ + K₂) + K₀) + 1 := ⟨_, rfl⟩
  refine ⟨K₃, ?_⟩
  intro x Dn n₀ Z₀ y τ₂ L P Hh M Nv hB hD hy hy2 hτ₂
  have hx := hB.hx
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hV0 : (0 : ℝ) ≤ Nv := Nat.cast_nonneg _
  have hZ0 : 0 ≤ Z₀ := zero_le_one.trans hB.hZ
  have hDy : 0 ≤ Dn * y := mul_nonneg hD hy
  have b2 : (2 : ℝ) ≤ qp 2 x := by exact_mod_cast nat_le_qp 2 hx
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = M * L * Nv * (Dn * y) * Z₀ := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hL0) hV0) hDy) hZ0
  have bQ : Q ≤ qp (K₀ + K₀ + K₀ + (K₀ + K₂) + K₀) x := by
    rw [hQ]
    exact mul_le_qp hx (mul_le_qp hx (mul_le_qp hx (mul_le_qp hx hB.bM hL0 hB.bL') hV0 hB.bV) hDy
      (mul_le_qp hx hB.bD hy hy2)) hZ0 hB.bZ
  have b : 2 * Q * Real.exp x ≤ qp K₃ x := by
    rw [hK₃]
    exact mul_le_qp hx (mul_le_qp hx b2 hQ0 bQ) (Real.exp_pos x).le (exp_le_qp x)
  have hq := qp_pos K₃ x
  have h2Q : 0 ≤ 2 * Q := by linarith
  rw [← hQ]
  calc 2 * Q * τ₂ ≤ 2 * Q * (qp K₃ x)⁻¹ := mul_le_mul_of_nonneg_left hτ₂ h2Q
    _ ≤ Real.exp (-x) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hq, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos x)]
        exact b

/-! ### The proposition -/

/-- **Proposition 6.8**, for any sufficiently small bound `τ₂` of the pair mismatch.  The main closure exists, its count
is quasi-polynomial, and the total length-weighted error of the localization on any finite set of active cells is at
most `e^{-x} |R|`. -/
theorem prop_6_8 {g : ℕ} (hg : 5 ≤ g) (D₀ : ℝ) (K₀ : ℕ) : ∃ K : ℕ, ∀ {κ 𝒱 𝒢 : Type} [Nonempty 𝒱] [Nonempty 𝒢]
    {tg : 𝒱 → TagT} (S : Dat κ 𝒱 𝒢) {u₀ : Fin 4} {Hh M Nv : ℕ} {x Dn n₀ Z₀ Hm : ℝ},
    S.Ok tg u₀ g Hh M Nv D₀ Dn n₀ Z₀ Hm → Budget K₀ x S.L S.P Hh M Nv Dn n₀ Z₀ →
      ∃ (τ : ℝ) (nn : ℕ → ℝ) (cat : List Bool → List (Lab tg)) (ge : List Bool → Fin Nv → 𝒢), 0 < τ ∧ τ ≤ Real.exp (-x) ∧
        1 / τ ≤ qp K x ∧ (∀ w ∈ S.Act, ∀ G ∈ S.gr w, ∃ i, ge w i = G) ∧
        (S.clo tg (Nat.clog 2 S.L) ge).Closed D₀ Dn τ n₀ nn cat ∧ nn (S.L + 4) ≤ qp K x ∧
        ∀ {Ht : ℕ} {τ₂ : ℝ}, (∀ v, facC (tg v).1 Hh 2 ≤ Ht) → 0 ≤ τ₂ → τ₂ ≤ (qp K x)⁻¹ → S.Mis tg g Ht D₀ τ₂ →
          ∀ E : Finset (List Bool), (∀ w ∈ E, w ∈ S.Act) →
            ∑ w ∈ E, cr S.r w * ‖(S.loc w (cat w)).F (S.z w) - S.total u₀ (Nat.clog 2 S.L) w (cat w)‖ ≤
              Real.exp (-x) * S.r := by
  obtain ⟨K₁, h1⟩ := bud1 K₀
  obtain ⟨K₂, h67⟩ := lemma_6_7 hg D₀ K₁
  obtain ⟨K₃, h2⟩ := bud2 K₀ K₂
  refine ⟨K₁ + (K₂ + K₃), ?_⟩
  intro κ 𝒱 𝒢 _ _ tg S u₀ Hh M Nv x Dn n₀ Z₀ Hm hS hB
  have hx := hB.hx
  have hDp := hS.dn_pos
  have hLp : 0 < S.L := by
    have := hS.hL
    omega
  -- the enumeration of the current groups
  have hge : ∀ w, ∃ f : Fin Nv → 𝒢, w ∈ S.Act → ∀ G ∈ S.gr w, ∃ i, f i = G := fun w => by
    by_cases hw : w ∈ S.Act
    · obtain ⟨f, hf⟩ := enum_ex (S.gr w) (hS.grc w hw)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => Classical.arbitrary 𝒢, fun hh => absurd hh hw⟩
  choose ge hge' using hge
  obtain ⟨τ, hτ, hτ1, hSz⟩ := h1 hB hS.hL hDp
  haveI : Nonempty (Nm (Nat.clog 2 S.L) S.L S.P Nv) :=
    ⟨((0 : Fin 4), fun _ => none, Sum.inl (⟨0, hLp⟩, ⟨0, hS.hP⟩))⟩
  obtain ⟨nn, cat, hC, hnn⟩ := h67 (S.clo tg (Nat.clog 2 S.L) ge) (Dat.clo_ok hS (Nat.clog 2 S.L) ge) hSz
  -- the tolerance is below the accuracy
  have hτe : τ ≤ Real.exp (-x) := by
    have hL0 : (1 : ℝ) ≤ S.L := by exact_mod_cast hS.hL
    have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hB.hM
    have hV1 : (1 : ℝ) ≤ 1 + 4 * Nv := by linarith [(Nat.cast_nonneg Nv : (0 : ℝ) ≤ Nv)]
    have q1 : (1 : ℝ) ≤ M * S.L * (1 + 4 * Nv) * Z₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM0 hL0) hV1) hB.hZ
    have q2 : (1 : ℝ) ≤ 2 * (M * S.L * (1 + 4 * Nv) * Z₀) := by linarith
    calc τ = 1 * τ := (one_mul τ).symm
      _ ≤ 2 * (M * S.L * (1 + 4 * Nv) * Z₀) * τ := mul_le_mul_of_nonneg_right q2 hτ.le
      _ = Real.exp (-x) := hτ1
  refine ⟨τ, nn, cat, ge, hτ, hτe, hSz.bτ.trans (qp_mono (Nat.le_add_right _ _) hx), hge', hC, hnn.trans (qp_mono (by omega) hx), ?_⟩
  intro Ht τ₂ hHt hτ₂ hτ₂' hM E hE
  obtain ⟨y, hy⟩ : ∃ y, y = nn (S.L + 1) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    have h3 := hC.mono (Nat.zero_le (S.L + 1))
    rw [hC.start, ← hy] at h3
    linarith [hB.hn]
  have hy2 : y ≤ qp K₂ x := by
    rw [hy]
    exact (hC.mono (by omega : S.L + 1 ≤ S.L + 4)).trans hnn
  have h4 := h2 hB hDp.le hy0 hy2 (hτ₂'.trans (inv_anti₀ (qp_pos K₃ x) (qp_mono (by omega) hx)))
  -- the error at one cell
  obtain ⟨B, hBe⟩ : ∃ B : ℝ, B = S.L * (((1 + 4 * Nv) * τ + Nv * (τ₂ * (Dn * y))) * Z₀) := ⟨_, rfl⟩
  have hV0 : (0 : ℝ) ≤ Nv := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := by
    rw [hBe]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (add_nonneg (mul_nonneg (by linarith) hτ.le)
      (mul_nonneg hV0 (mul_nonneg hτ₂ (mul_nonneg hDp.le hy0)))) (zero_le_one.trans hB.hZ))
  have h5 : ∀ w ∈ E, ‖(S.loc w (cat w)).F (S.z w) - S.total u₀ (Nat.clog 2 S.L) w (cat w)‖ ≤ B := by
    intro w hw
    rw [hBe, hy]
    exact Dat.loc_cell hg hS hB.hn hge' hC hτ.le hHt hM hτ₂ (Nat.le_pow_clog (by norm_num) S.L) (hE w hw)
  refine (act_sum hS.hr hS.act hE hB0 h5).trans (mul_le_mul_of_nonneg_right ?_ hS.hr.le)
  have e : (M : ℝ) * B = (2 * (M * S.L * (1 + 4 * Nv) * Z₀) * τ + 2 * (M * S.L * Nv * (Dn * y) * Z₀) * τ₂) / 2 := by
    rw [hBe]
    ring
  rw [e, hτ1]
  linarith

/-! ### The minimum with `η` -/

/-- The minimum with `η` is subadditive. -/
theorem min_norm_add {η : ℝ} (hη : 0 ≤ η) (a b : ℂ) : min η ‖a + b‖ ≤ min η ‖a‖ + min η ‖b‖ := by
  rcases le_total η ‖a‖ with h1 | h1
  · rw [min_eq_left h1]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min hη (norm_nonneg _)))
  · rcases le_total η ‖b‖ with h2 | h2
    · rw [min_eq_left h2]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min hη (norm_nonneg _)))
    · rw [min_eq_right h1, min_eq_right h2]
      exact (min_le_right _ _).trans (norm_add_le a b)

/-- "Finally, `min(η, ∑_j a_j) ≤ ∑_j min(η, a_j)` for `a_j ≥ 0`, so the minimum can be distributed over the fixed
leaves." -/
theorem min_list {ι : Type*} {η : ℝ} (hη : 0 ≤ η) (f : ι → ℂ) : ∀ l : List ι,
    min η ‖(l.map f).sum‖ ≤ (l.map fun i => min η ‖f i‖).sum
  | [] => by
      show min η ‖(0 : ℂ)‖ ≤ 0
      rw [norm_zero]
      exact min_le_right _ _
  | i :: l => by
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact (min_norm_add hη (f i) (l.map f).sum).trans (add_le_add le_rfl (min_list hη f l))

/-- **The minimum with `η` in (11) may be applied separately per leaf.** -/
theorem prop_6_8_min {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT} {S : Dat κ 𝒱 𝒢} {u₀ : Fin 4} {n : ℕ}
    {cat : List Bool → List (Lab tg)} {E : Finset (List Bool)} {η δ : ℝ} (hη : 0 ≤ η) (hr : 0 < S.r)
    (h : ∑ w ∈ E, cr S.r w * ‖(S.loc w (cat w)).F (S.z w) - S.total u₀ n w (cat w)‖ ≤ δ) :
    ∑ w ∈ E, cr S.r w * min η ‖(S.loc w (cat w)).F (S.z w)‖ ≤ δ + ∑ w ∈ E, cr S.r w *
      ((srch n 1 S.L u₀ none fun _ => []).map fun lf => min η ‖S.part w (cat w) lf‖).sum := by
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (cr_pos hr w).le
  obtain ⟨X, hX⟩ : ∃ X, X = (S.loc w (cat w)).F (S.z w) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = S.total u₀ n w (cat w) := ⟨_, rfl⟩
  have h1 : min η ‖Y‖ ≤ ((srch n 1 S.L u₀ none fun _ => []).map fun lf => min η ‖S.part w (cat w) lf‖).sum := by
    rw [hY]
    exact min_list hη (fun lf => S.part w (cat w) lf) _
  have h2 := min_norm_add hη (X - Y) Y
  rw [sub_add_cancel] at h2
  rw [← hX, ← hY]
  linarith [min_le_right η ‖X - Y‖]

/-! ### The choice of the height of the graph -/

/-- **The conclusion of Lemma 6.1 for two sources in one slot** on every interval of the length at a depth: sources of separated tags are nearly
orthogonal. -/
def Sslot {𝒱 : Type*} (tg : 𝒱 → TagT) (g Hh : ℕ) (len : ℤ → ℝ) (dmax Hed Kd : ℕ) (τ₂ : ℝ) : Prop :=
  ∀ (s : ℤ) (v v' : 𝒱) (i : Fin 4) (F F' : ℝ → ℂ) (a : ℝ), 0 < len s → 1 < TagGraph.dist len dmax Hed Kd s (tg v) (tg v') →
    Src g Hh (tg v).2 i F → Src g Hh (tg v').2 i F' → ‖∫ y in Set.Ico a (a + len s), F y * conj (F' y)‖ ≤ τ₂ * len s

/-- **The conclusion on the main closure** which Section 7 uses: the tolerance `τ` is below `e^{-x}` and at least `1 / qp Kn x`, the current groups
are enumerated, the main closure is closed with the counts `nn`, and separated tags have the mismatch bound `τ₂` at the active cells. -/
def Dat.Mcl {κ 𝒱 𝒢 : Type*} (S : Dat κ 𝒱 𝒢) (tg : 𝒱 → TagT) (g Hh Nv : ℕ) (D₀ Dn n₀ x : ℝ) (Kn : ℕ) (nn : ℕ → ℝ) (cat : List Bool → List (Lab tg))
    (τ₂ : ℝ) : Prop :=
  ∃ (τ : ℝ) (ge : List Bool → Fin Nv → 𝒢) (Ht : ℕ), 0 < τ ∧ τ ≤ Real.exp (-x) ∧ 1 / τ ≤ qp Kn x ∧ nn (S.L + 4) ≤ qp Kn x ∧
    (∀ w ∈ S.Act, ∀ G ∈ S.gr w, ∃ i, ge w i = G) ∧ (S.clo tg (Nat.clog 2 S.L) ge).Closed D₀ Dn τ n₀ nn cat ∧
      (∀ v, facC (tg v).1 Hh 2 ≤ Ht) ∧ S.Mis tg g Ht D₀ τ₂

/-- **Proposition 6.8 (Localization into current groups).**  The exponent `K` depends only on the exponent `K₀` of the
basic budgets (and on the smoothness class and the kernel constant).  The height `H_ed` of the ambient graph is chosen
after the count of the main catalog, by Lemma 6.1; the colours, groups and masks are those of the graph of height
`H_ed`.  Then the main closure can be performed at every active cell, with path counts at most `exp(K(1+x)^K)`, and the
total length-weighted error of the localization is at most `e^{-x} |R|`, uniformly in the number of cells.

The conclusion also records the facts used in Section 7: the length of the lists, the form of the inserted labels, and the mismatch bound `τ₂` of
Lemma 6.1 in one slot, which is small against the count of the catalog times any quasi-polynomial `qp Kx x` given in advance.  The exponent `Kn` of
`Mcl` does not depend on `Kx`. -/
theorem proposition_6_8 {g : ℕ} (hg : 5 ≤ g) (D₀ : ℝ) (K₀ : ℕ) : ∃ Kn : ℕ, ∀ Kx : ℕ, ∃ K : ℕ, ∀ (x : ℝ) (Hh : ℕ), 0 ≤ x → 2 ≤ Hh →
    (Hh : ℝ) ≤ qp K₀ x → ∃ Hed : ℕ, Hh ≤ Hed ∧ (Hed : ℝ) ≤ qp K x ∧
      ∀ {κ 𝒱 𝒢 : Type} [Nonempty 𝒱] [Nonempty 𝒢] {tg : 𝒱 → TagT} (S : Dat κ 𝒱 𝒢) {u₀ : Fin 4} {M Nv : ℕ}
        {Dn n₀ Z₀ Hm : ℝ} {len : ℤ → ℝ} {s₀ : ℤ} {dmax Kd : ℕ}, S.Ok tg u₀ g Hh M Nv D₀ Dn n₀ Z₀ Hm →
        Budget K₀ x S.L S.P Hh M Nv Dn n₀ Z₀ → 1 ≤ Kd → (∀ w ∈ S.Act, len (s₀ + w.length) = cr S.r w) →
        (∀ v, Basic dmax Hed (tg v)) → (∀ w ∈ S.Act, ∀ v v',
          S.d w v v' = TagGraph.dist len dmax Hed Kd (s₀ + w.length) (tg v) (tg v')) →
        ∃ (nn : ℕ → ℝ) (cat : List Bool → List (Lab tg)), nn (S.L + 4) ≤ qp K x ∧ 1 ≤ nn (S.L + 4) ∧
          (∀ b w, cat w <+: cat (b :: w)) ∧ (∀ w R, (cntle Lab.rank R (cat w) : ℝ) ≤ nn R) ∧
          (∀ w, ((cat w).length : ℝ) ≤ nn (S.L + 4)) ∧ (∀ w, ∀ c ∈ cat w, IsRes c.res ∧ c.vtx ∈ S.V w) ∧
          (∃ τ₂ : ℝ, 0 ≤ τ₂ ∧ τ₂ * (qp Kx x * nn (S.L + 4)) ≤ 1 ∧ Sslot tg g Hh len dmax Hed Kd τ₂ ∧
            S.Mcl tg g Hh Nv D₀ Dn n₀ x Kn nn cat τ₂) ∧
          ∀ E : Finset (List Bool), (∀ w ∈ E, w ∈ S.Act) →
            ∑ w ∈ E, cr S.r w * ‖(S.loc w (cat w)).F (S.z w) - S.total u₀ (Nat.clog 2 S.L) w (cat w)‖ ≤
              Real.exp (-x) * S.r := by
  obtain ⟨K₁, hP⟩ := prop_6_8 hg D₀ K₀
  obtain ⟨C, hCq⟩ := facC_quasi
  obtain ⟨K₆, h61⟩ := lemma_6_1 (le_trans (by norm_num) hg : 1 ≤ g) D₀
  refine ⟨K₁, ?_⟩
  intro Kx
  obtain ⟨eC, heC⟩ : ∃ eC : ℕ, eC = C * (K₀ + 1 + 1) ^ C + (K₀ + 1) * C := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℕ, C₁ = 2 + (2 + (eC + 4) + 1) + K₀ := ⟨_, rfl⟩
  obtain ⟨K₅, hK₅⟩ : ∃ K₅ : ℕ, K₅ = Kx + K₁ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℕ, C₂ = C₁ + K₅ := ⟨_, rfl⟩
  obtain ⟨K₇, hK₇⟩ : ∃ K₇ : ℕ, K₇ = K₆ * (C₂ + 1) ^ K₆ + C₂ * K₆ := ⟨_, rfl⟩
  refine ⟨K₁ + K₇, ?_⟩
  intro x Hh hx hHh bH
  have hHh1 : (1 : ℝ) ≤ Hh := by exact_mod_cast (by omega : 1 ≤ Hh)
  -- the common complexity of all columns
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈qp C (Real.log Hh) * 4⌉₊ := ⟨_, rfl⟩
  have hq0 : 0 ≤ qp C (Real.log Hh) * 4 := mul_nonneg (qp_pos _ _).le (by norm_num)
  have hT1 : qp C (Real.log Hh) * 4 ≤ T := by
    rw [hT]
    exact Nat.le_ceil _
  have hT2 : (T : ℝ) ≤ qp C (Real.log Hh) * 4 + 1 := by
    rw [hT]
    exact (Nat.ceil_lt_add_one hq0).le
  have bT : ((T + Hh : ℕ) : ℝ) ≤ qp C₁ x := by
    have h1 := qp_log K₀ C hx le_rfl hx hHh1 bH
    rw [add_zero, ← heC] at h1
    have b4 : (4 : ℝ) ≤ qp 4 x := by exact_mod_cast nat_le_qp 4 hx
    have h2 : qp C (Real.log Hh) * 4 ≤ qp (eC + 4) x := mul_le_qp hx h1 (by norm_num) b4
    rw [Nat.cast_add, hC₁]
    exact add_le_qp hx (hT2.trans (add_le_qp hx h2 (one_le_qp 1 hx))) bH
  have hT3 : 1 ≤ T + Hh := by omega
  -- the mismatch bound
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ₂ : ℝ, τ₂ = (qp K₅ x)⁻¹ := ⟨_, rfl⟩
  have hτ₂0 : 0 < τ₂ := by
    rw [hτ₂]
    exact inv_pos.2 (qp_pos _ _)
  have hτ₂1 : τ₂ ≤ 1 := by
    rw [hτ₂]
    exact inv_le_one_of_one_le₀ (one_le_qp K₅ hx)
  obtain ⟨Hed, e1, e2, e3⟩ := h61 (T + Hh) τ₂ (by omega) hτ₂0 hτ₂1
  refine ⟨Hed, (Nat.le_add_left _ _).trans e1, ?_, ?_⟩
  · -- the height is quasi-polynomial
    have hpos : (0 : ℝ) < ((T + Hh : ℕ) : ℝ) := by exact_mod_cast hT3
    have l1 : Real.log ((T + Hh : ℕ) : ℝ) ≤ C₁ * (1 + x) ^ C₁ := by
      have h1 := Real.log_le_log hpos bT
      unfold qp at h1
      rwa [Real.log_exp] at h1
    have l2 : Real.log (1 / τ₂) = K₅ * (1 + x) ^ K₅ := by
      rw [hτ₂, one_div, inv_inv]
      unfold qp
      exact Real.log_exp _
    have l0 : 0 ≤ Real.log ((T + Hh : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have l3 : 0 ≤ Real.log (1 / τ₂) := Real.log_nonneg ((one_le_div hτ₂0).2 hτ₂1)
    have m1 : (C₁ : ℝ) * (1 + x) ^ C₁ ≤ C₁ * (1 + x) ^ C₂ := exponent_mono le_rfl (by omega) hx
    have m2 : (K₅ : ℝ) * (1 + x) ^ K₅ ≤ K₅ * (1 + x) ^ C₂ := exponent_mono le_rfl (by omega) hx
    have l4 : Real.log ((T + Hh : ℕ) : ℝ) + Real.log (1 / τ₂) ≤ C₂ * (1 + x) ^ C₂ := by
      have e : (C₂ : ℝ) * (1 + x) ^ C₂ = C₁ * (1 + x) ^ C₂ + K₅ * (1 + x) ^ C₂ := by
        rw [← add_mul, ← Nat.cast_add, ← hC₂]
      rw [e, l2]
      exact add_le_add (l1.trans m1) m2
    refine e2.trans ((Decomposition.qp_comp C₂ K₆ hx (add_nonneg l0 l3) l4).trans ?_)
    rw [← hK₇]
    exact qp_mono (Nat.le_add_left _ _) hx
  · intro κ 𝒱 𝒢 _ _ tg S u₀ M Nv Dn n₀ Z₀ Hm len s₀ dmax Kd hS hB hKd hlen hb hd
    obtain ⟨τ, nn, cat, ge, hτ0, hτe, hτq, hge, hC, hnn, hfin⟩ := hP S hS hB
    -- the complexity of the templates
    have hHt : ∀ v, facC (tg v).1 Hh 2 ≤ T + Hh := fun v => by
      have h1 := (hS.tags v).dim
      rw [Fintype.card_fin] at h1
      have h2 := hCq hHh h1 2
      have h3 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h3] at h2
      have h4 : facC (tg v).1 Hh 2 ≤ T := by exact_mod_cast h2.trans hT1
      omega
    have hn1 : 1 ≤ nn (S.L + 4) := by
      have h1 := hC.mono (Nat.zero_le (S.L + 4))
      rw [hC.start] at h1
      exact hB.hn.trans h1
    -- Lemma 6.1 at the active cells
    have hM : S.Mis tg g (T + Hh) D₀ τ₂ := by
      intro w hw v v' hdv σ A B u u' hA hB' tA tB hO
      have hl := hlen w hw
      rw [hd w hw] at hdv
      have h5 := (e3 len dmax Kd (s₀ + w.length) (tg v) (tg v') hKd (by
        rw [hl]
        exact cr_pos hS.hr w) (hb v) (hb v') hdv).2 σ A B (ca S.a S.r w) (S.W w) u u' hA hB' tA tB (by
          rw [hl]
          exact hO)
      rw [hl] at h5
      exact h5
    refine ⟨nn, cat, hnn.trans (qp_mono (Nat.le_add_right _ _) hx), hn1, hC.inherit, fun w R => ?_, fun w => ?_,
      fun w c hc => ⟨(hC.label w c hc).1, (hC.label w c hc).2.2⟩, ⟨τ₂, hτ₂0.le, ?_, ?_, ?_⟩, ?_⟩
    · have h1 := hC.count w R
      linarith [hB.hn]
    · -- all inserted labels have ranks at most `L + 4`
      have h1 := hC.count w (S.L + 4)
      have h4 : cntle Lab.rank (S.L + 4) (cat w) = (cat w).length := by
        refine List.countP_eq_length.2 fun c hc => decide_eq_true ?_
        obtain ⟨nm, _, h5⟩ := (hC.label w c hc).2.1
        rw [← h5]
        exact rkn_le S.L nm.2.2
      rw [h4] at h1
      linarith [hB.hn]
    · -- the choice of `τ₂`
      have h1 : qp Kx x * nn (S.L + 4) ≤ qp K₅ x := by
        rw [hK₅]
        exact (mul_le_mul_of_nonneg_left hnn (qp_pos Kx x).le).trans (Quasi.qp_mul Kx K₁ hx)
      calc τ₂ * (qp Kx x * nn (S.L + 4)) ≤ τ₂ * qp K₅ x := mul_le_mul_of_nonneg_left h1 hτ₂0.le
        _ = 1 := by rw [hτ₂, inv_mul_cancel₀ (qp_pos K₅ x).ne']
    · -- Lemma 6.1 in one slot
      intro s v v' i F F' a hs hdv hF hF'
      obtain ⟨c, A, hc, hA, tA, eF⟩ := src_atom hg (hS.tags v) (hHt v) hF
      obtain ⟨c', A', hc', hA', tA', eF'⟩ := src_atom hg (hS.tags v') (hHt v') hF'
      have h1 := (e3 len dmax Kd s (tg v) (tg v') hKd hs (hb v) (hb v') hdv).1 i A A' a hA hA' tA tA'
      have h2 : ∀ y, F y * conj (F' y) = c * conj c' * (A.eval y * conj (A'.eval y)) := fun y => by
        rw [eF, eF']
        show c * A.eval y * conj (c' * A'.eval y) = _
        rw [map_mul]
        ring
      have h3 : ∫ y in Set.Ico a (a + len s), F y * conj (F' y) =
          c * conj c' * ∫ y in Set.Ico a (a + len s), A.eval y * conj (A'.eval y) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ h2)
      have h4 : ‖c * conj c'‖ ≤ 1 := by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_one₀ hc (norm_nonneg _) hc'
      rw [h3, norm_mul]
      exact (mul_le_mul h4 h1 (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    · exact ⟨τ, ge, T + Hh, hτ0, hτe, hτq, hnn, hge, hC, hHt, hM⟩
    · refine hfin hHt hτ₂0.le ?_ hM
      rw [hτ₂]
      exact inv_anti₀ (qp_pos K₁ x) (qp_mono (by omega) hx)

end

end TrilinearHilbert.Manuscript.Catalog
