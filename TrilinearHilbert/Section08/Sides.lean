/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section07.Proposition7_5
import TrilinearHilbert.Section08.ModeOutputs
import TrilinearHilbert.Section10.ActiveEstimate

/-!
# Section 8: the sides

## Contents

1. The sides of a localized role
2. The sides on the lattice cells: budgets, cuts and the exact split
3. The basic rolling role
4. The sides as vector functions, and Lemma 7.4
5. The sides in the vector space of the helper catalogue
-/

/-!
# The sides of a localized role

At an actual use `(g, s)` the full output `V` of a basic role, taken at its own depth `s`, is the sum of the core part `A` and of the side `S = V - A`.
By the synthesis identity the side is, on the actual cell, the sum of

* the freeze difference between the depth `s` and the frozen depth of its block (Lemma 7.3);
* the error of the lift, which is small because of the choice of the branch offsets (Section 8.1);
* the exact subtotal of the linear-side modes (Proposition 8.9).

So no error term is left outside of the side, and the three square budgets add up.

* `ph_rr`, `ph_cu` — physical coordinates of restrictions and of mode sums;
* `ModeIn.A_loc`, `vs_sd`, **`use_split`** — the decomposition at an actual cell;
* `ModeIn.sdP` — the side along the paths; `cut1`, `cut1_ok` — functions along the paths cut to the cells, and the conditions `SideO`;
* **`sdP_energy`**, **`side_total`** — the square budget of the sides of all groups;
* `lf_off`, **`MSrc.off_total`** — the budget of the errors of the lift; `use_len`, `MSrc.den_total` — the energy of all uses;
* **`ofs_src`** — the choice of the offsets.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Zg Cu uS uS_meas RR_congr RR_sq RR_le vwD varB_73 cell_energy sq_int)
open scoped Classical ENNReal

noncomputable section

/-! ### Physical coordinates -/

section Phys

variable {d : ℕ} {l w : ℝ}

/-- A restriction does not change the physical coordinate on the set. -/
theorem ph_rr {U : Set ℝ} (hU : MeasurableSet U) (F : LV d l w) :
    ∀ᵐ y ∂(volume : Measure ℝ), y ∈ U → Near.ph (RR hU F) y = Near.ph F y := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  filter_upwards [phys_ae hI (RR hU F), phys_ae hI F, (ae_restrict_iff' hI).1 (RR_ae hU F)] with y k1 k2 k3 hy
  show physL (I := Ro l w) measurableSet_Ico d (RR hU F) y = physL (I := Ro l w) measurableSet_Ico d F y
  rw [k1, k2]
  by_cases hR : y ∈ Ro l w
  · rw [Set.indicator_of_mem hR, Set.indicator_of_mem hR]
    have h2 : RR hU F y = F y := (k3 hR).trans (Set.indicator_of_mem hy _)
    rw [h2]
  · rw [Set.indicator_of_notMem hR, Set.indicator_of_notMem hR]

/-- Outside of the set the physical coordinate of a restriction vanishes. -/
theorem ph_rr_out {U : Set ℝ} (hU : MeasurableSet U) (F : LV d l w) :
    ∀ᵐ y ∂(volume : Measure ℝ), y ∉ U → Near.ph (RR hU F) y = 0 := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  filter_upwards [phys_ae hI (RR hU F), (ae_restrict_iff' hI).1 (RR_ae hU F)] with y k1 k3 hy
  show physL (I := Ro l w) measurableSet_Ico d (RR hU F) y = 0
  rw [k1]
  by_cases hR : y ∈ Ro l w
  · rw [Set.indicator_of_mem hR]
    have h2 : RR hU F y = 0 := (k3 hR).trans (Set.indicator_of_notMem hy _)
    rw [h2]
    rfl
  · rw [Set.indicator_of_notMem hR]

/-- **The physical coordinate of a mode sum on a cell.** -/
theorem ph_cu {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
    {hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))} {h : ℕ} {c : ℤ} {M : Finset (Fin d)}
    (hb : Born l w birth h c M) (β : Fin d → ℂ) :
    ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ro l w → gi l w h y = c → Near.ph (cu hΦ h c M β) y = ∑ m ∈ M, β m * φ y m := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  filter_upwards [phys_ae hI (cu hΦ h c M β), (ae_restrict_iff' hI).1 (cu_ae (hΦ := hΦ) hb β)] with y k1 k2 hR hy
  have hyc : y ∈ cS l w h c := hy
  have h1 : cu hΦ h c M β y = ∑ i, (if i ∈ M then β i else 0) • privateColumn φ α i y :=
    (k2 hR).trans (Set.indicator_of_mem hyc _)
  have h2 : (∑ i, (if i ∈ M then β i else 0) • privateColumn φ α i y) 0 = ∑ i, (if i ∈ M then β i else 0) * φ y i :=
    (col_coords φ α (fun i => if i ∈ M then β i else 0) y).1
  show physL (I := Ro l w) measurableSet_Ico d (cu hΦ h c M β) y = _
  rw [k1, Set.indicator_of_mem hR, h1, h2]
  refine Eq.trans (sum_subset (subset_univ M) fun i _ hi => ?_).symm (sum_congr rfl fun i hi => ?_)
  · rw [if_neg hi, zero_mul]
  · rw [if_pos hi]

/-- The energy of a vector function on the root. -/
theorem lv_sq (F : LV d l w) : ∫⁻ y in Ro l w, ENNReal.ofReal (‖F y‖ ^ 2) = ENNReal.ofReal (‖F‖ ^ 2) := by
  rw [L2_norm_sq_integral]
  exact (ofReal_integral_eq_lintegral_ofReal (sq_int F) (ae_of_all _ fun _ => sq_nonneg _)).symm

theorem three_sq (a b c : ℂ) : ‖a + b + c‖ₑ ^ 2 ≤ 3 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 + ‖c‖ₑ ^ 2) := by
  have h1 : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := a) (b := b) (c := c)) 2).trans ?_
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]
  have h2 := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_add (add_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖)) (sq_nonneg ‖c‖),
    ENNReal.ofReal_add (sq_nonneg ‖a‖) (sq_nonneg ‖b‖), ENNReal.ofReal_ofNat, Near.ofReal_nsq, Near.ofReal_nsq, Near.ofReal_nsq,
    Near.ofReal_nsq] at h2
  exact h2

theorem two_sq (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h1 : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h2 := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_add (sq_nonneg ‖a‖) (sq_nonneg ‖b‖), ENNReal.ofReal_ofNat,
    Near.ofReal_nsq, Near.ofReal_nsq, Near.ofReal_nsq] at h2
  exact h2

/-- Restrictions to smaller unions of cells are smaller. -/
theorem cu_mono (n : ℕ) {U U' : Set ℤ} (h : ∀ x ∈ Ro l w, gi l w n x ∈ U → gi l w n x ∈ U') (F : LV d l w) :
    ‖Cu d l w n U F‖ ≤ ‖Cu d l w n U' F‖ := by
  have e : Cu d l w n U F = Cu d l w n U (Cu d l w n U' F) := (RR_sup (uS_meas l w n U) (uS_meas l w n U') (fun x hx hU => h x hx hU) F).symm
  rw [e]
  exact RR_le (uS_meas l w n U) _

/-- A function which is measurable for every cell is measurable along the paths. -/
theorem path_meas (l w : ℝ) (s : ℕ) {E : Type*} [MeasurableSpace E] {G : ℤ → ℝ → E} (h : ∀ c, Measurable (G c)) :
    Measurable fun y => G (gi l w s y) y := by
  have h1 : Measurable fun q : ℤ × ℝ => G q.1 q.2 := measurable_from_prod_countable_right fun c => h c
  exact h1.comp ((gi_measurable l w s).prodMk measurable_id)

end Phys

/-! ### The decomposition at an actual cell -/

section Split

variable {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔦 : ModeIn d' Prim l w 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ}

omit [Fintype 𝒢] in
/-- The core part depends on the cell only. -/
theorem ModeIn.A_loc (H : 𝔦.Ok p X nB S) {g : 𝒢} {s : ℕ} (hs : s ∈ S) {x y : ℝ} (e : gi l w s x = gi l w s y) (j : Fin 4) (t : ℝ) :
    𝔦.A H g s x j t = 𝔦.A H g s y j t := by
  have e1 : gi l w ((stdS p.K).vb (stdB p.K s)) x = gi l w ((stdS p.K).vb (stdB p.K s)) y := gi_coarse H.w0 (lpt_vb H hs) e
  unfold ModeIn.A coreM
  rw [loc_list (𝔐 := (𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) e1, e1]
  refine sum_congr (filter_congr fun m _ => ?_) fun _ _ => rfl
  exact loc_core e1 p.J (1 / 8192) m

omit [Fintype 𝒢] in
/-- The subtotal of the linear-side modes on an actual cell. -/
theorem vs_sd (H : 𝔦.Ok p X nB S) {g : 𝒢} {s : ℕ} {x : ℝ} (hx : 𝔦.Ac g s (gi l w s x)) (j : Fin 4) :
    RR (cS_meas l w s (gi l w s x)) (Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g)
      (stdB p.K s)) =
      cu (H.mΨ j) s (gi l w s x) (sdM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) x
        ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s)))
          (𝔦.β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x)) := by
  have hw := H.w0
  have hs := (H.rg g s _ hx).1
  have hxR : x ∈ Ro l w := ModeIn.Ok.xR H (g := g) (s := s) hx
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = gi l w ((stdS p.K).vb (stdB p.K s)) x := ⟨_, rfl⟩
  have hvx : gi l w ((stdS p.K).vb (stdB p.K s)) x = gi l w ((stdS p.K).vb (stdB p.K s)) (lpt l w ((stdS p.K).vb (stdB p.K s)) c₀) := by
    rw [gi_lpt hw, hc₀]
  have hcI : c₀ ∈ Finset.Ico (0 : ℤ) (2 ^ (stdS p.K).vb (stdB p.K s)) := by
    rw [hc₀]
    exact root_index hw _ hxR
  have hret : 𝔦.ret p.K S g (stdB p.K s) c₀ := by
    rw [hc₀]
    exact ret_of H hx
  have h1 := vs_cell (𝔐 := (𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (Ret := 𝔦.ret p.K S g) (Jm := p.J) (δ := 1 / 8192) (hΨ := H.mΨ j)
    (s := s) (c := gi l w s x) (fun y _ hy => (gi_coarse hw (lpt_vb H hs) hy).trans hc₀.symm) hcI hret (𝔦.β j g)
  rw [h1, ← hc₀]
  have h2 : sdM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) x
      ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s)) =
        sideM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) c₀ := by
    have e1 : (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s) =
        Modes.avl ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (stdB p.K s) c₀ := loc_list hvx
    unfold sdM sideM
    rw [e1]
    exact filter_congr fun m _ => not_congr (loc_core hvx p.J (1 / 8192) m)
  rw [h2]

/-- The output of a group at its own depth. -/
def LiftIn.own (𝔩 : LiftIn d' l w 𝒢) (g : 𝒢) (s : ℕ) : LV 𝔩.d l w := Zfr 𝔩.hΦ 𝔩.θ 𝔩.bm 𝔩.mkf 𝔩.u 𝔩.F g s

/-- The output frozen at the start of the block of the depth `s`. -/
def LiftIn.fz (𝔩 : LiftIn d' l w 𝒢) (K : ℕ) (g : 𝒢) (s : ℕ) : LV 𝔩.d l w := 𝔩.own g ((stdS K).ub (stdB K s))

/-- **The decomposition at an actual cell**: the output `W` minus the core part is the sum of the freeze difference, of the error of the lift, and
of the subtotal of the linear-side modes. -/
theorem use_split {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) (W : LV 𝔩.d l w) (g : 𝒢) (s : ℕ) {c : ℤ}
    (hA : 𝔦.Ac g s c) : ∀ᵐ y ∂(volume : Measure ℝ), gi l w s y = c → Near.ph W y - 𝔦.A H g s y j y =
      Near.ph (W - 𝔩.fz p.K g s) y + (Near.ph (𝔩.fz p.K g s) y - Near.ph (𝔩.Z g ((stdS p.K).ub (stdB p.K s))) y) +
        Near.ph (Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g) (stdB p.K s)) y := by
  have hw := H.w0
  obtain ⟨x, hx⟩ : ∃ x, x = lpt l w s c := ⟨_, rfl⟩
  have hxc : gi l w s x = c := by
    rw [hx]
    exact gi_lpt hw s c
  have hAx : 𝔦.Ac g s (gi l w s x) := by
    rw [hxc]
    exact hA
  have hs := (H.rg g s c hA).1
  have hi := (stdB_ok (Inp.K_facts H.O).1 H.S1 H.S2).lt s hs
  have hv := lpt_vb H hs
  obtain ⟨Lx, hLx⟩ : ∃ Lx, Lx = (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 𝔦.β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x) := ⟨_, rfl⟩
  have h1 := syn_small L hAx
  have h2 := vs_sd H hAx j
  rw [← hLx, ← hB] at h1 h2
  obtain ⟨Co, hCo⟩ : ∃ Co, Co = coreM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) x Lx := ⟨_, rfl⟩
  obtain ⟨Sd, hSd⟩ : ∃ Sd, Sd = sdM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) x Lx := ⟨_, rfl⟩
  rw [← hSd] at h2
  have h3 : cu (H.mΨ j) s (gi l w s x) Lx B - cu (H.mΨ j) s (gi l w s x) Sd B = cu (H.mΨ j) s (gi l w s x) Co B := by
    rw [sub_eq_iff_eq_add, hCo, hSd]
    exact (sum_filter_add_sum_filter_not Lx
      (fun m => (((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).Core p.J (1 / 8192) (stdB p.K s) m) _).symm
  have hb : Born l w (𝔦.birth j) s (gi l w s x) Co := by
    intro m hm y hy h
    rw [hCo] at hm
    have h4 : m ∈ Lx := (mem_filter.1 hm).1
    rw [hLx] at h4
    have e : gi l w ((stdS p.K).ub (stdB p.K s)) y = gi l w ((stdS p.K).ub (stdB p.K s)) x := gi_coarse hw (((stdS p.K).ubvb _).trans hv) h
    refine (ModeIn.mana H j g).born y hy (stdB p.K s) hi m ?_
    rw [e]
    exact h4
  filter_upwards [ph_rr (cS_meas l w s (gi l w s x)) (𝔩.Z g ((stdS p.K).ub (stdB p.K s))),
    ph_rr (cS_meas l w s (gi l w s x)) (Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g)
      (stdB p.K s)),
    ph_cu (hΦ := H.mΨ j) hb B, Near.ph_sub (cu (H.mΨ j) s (gi l w s x) Lx B) (cu (H.mΨ j) s (gi l w s x) Sd B),
    Near.ph_sub W (𝔩.fz p.K g s)] with y k1 k2 k3 k4 k5 hy
  have hym : gi l w s y = gi l w s x := hy.trans hxc.symm
  have hyR : y ∈ Ro l w := ModeIn.Ok.xR H (g := g) (s := s) (by
    rw [hy]
    exact hA)
  have g1 := k1 hym
  have g2 := k2 hym
  rw [h1] at g1
  rw [h2] at g2
  have g3 := k3 hyR hym
  rw [h3, g3, g1, g2] at k4
  have g4 : 𝔦.A H g s y j y = ∑ m ∈ Co, B m * 𝔦.φ j y m := by
    rw [ModeIn.A_loc H hs hym j y, hCo, hLx, hB]
    rfl
  rw [g4, k5, k4]
  ring

/-! ### The side along the paths and on the cells -/

/-- **The side of the role `j`** at the actual use of the depth `s` on the path of `y`. -/
def ModeIn.sdP (𝔦 : ModeIn d' Prim l w 𝒢) (H : 𝔦.Ok p X nB S) (V : 𝒢 → ℕ → ℝ → ℂ) (j : Fin 4) (g : 𝒢) (s : ℕ) (y : ℝ) : ℂ :=
  if 𝔦.Ac g s (gi l w s y) then V g s y - 𝔦.A H g s y j y else 0

/-- A function along the paths, cut to the cell `c`. -/
def cut1 {𝒢 : Type*} (l w : ℝ) (P : 𝒢 → ℕ → ℝ → ℂ) (g : 𝒢) (s : ℕ) (c : ℤ) (y : ℝ) : ℂ := if gi l w s y = c then P g s y else 0

omit [Fintype 𝒢] in
/-- The side along the paths is measurable. -/
theorem sdP_meas (H : 𝔦.Ok p X nB S) {V : 𝒢 → ℕ → ℝ → ℂ} (hV : ∀ g s, Measurable (V g s)) (j : Fin 4) (g : 𝒢) (s : ℕ) :
    Measurable (𝔦.sdP H V j g s) := by
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ → ℂ, G = fun (c : ℤ) y => if 𝔦.Ac g s c then V g s y - 𝔦.A H g s (lpt l w s c) j y else 0 := ⟨_, rfl⟩
  have h1 : ∀ c, Measurable (G c) := by
    intro c
    rw [hG]
    by_cases h : 𝔦.Ac g s c
    · have e : (fun y => if 𝔦.Ac g s c then V g s y - 𝔦.A H g s (lpt l w s c) j y else 0) =
          fun y => V g s y - 𝔦.A H g s (lpt l w s c) j y := funext fun y => if_pos h
      show Measurable fun y => if 𝔦.Ac g s c then V g s y - 𝔦.A H g s (lpt l w s c) j y else 0
      rw [e]
      refine (hV g s).sub ?_
      unfold ModeIn.A
      exact Finset.measurable_fun_sum _ fun m _ => (H.mφ j m).const_mul _
    · have e : (fun y => if 𝔦.Ac g s c then V g s y - 𝔦.A H g s (lpt l w s c) j y else 0) = fun _ => 0 := funext fun y => if_neg h
      show Measurable fun y => if 𝔦.Ac g s c then V g s y - 𝔦.A H g s (lpt l w s c) j y else 0
      rw [e]
      exact measurable_const
  have h2 : 𝔦.sdP H V j g s = fun y => G (gi l w s y) y := by
    funext y
    rw [hG]
    show (if 𝔦.Ac g s (gi l w s y) then V g s y - 𝔦.A H g s y j y else 0) =
      if 𝔦.Ac g s (gi l w s y) then V g s y - 𝔦.A H g s (lpt l w s (gi l w s y)) j y else 0
    by_cases h : 𝔦.Ac g s (gi l w s y)
    · rw [if_pos h, if_pos h, ModeIn.A_loc H (H.rg g s _ h).1 (gi_lpt H.w0 s (gi l w s y)) j y]
    · rw [if_neg h, if_neg h]
  rw [h2]
  exact path_meas l w s h1

omit [Fintype 𝒢] in
/-- **The conditions `SideO`** of the core estimate with one side, for any measurable functions of finite energy along the paths. -/
theorem cut1_ok (H : 𝔦.Ok p X nB S) (fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)) (τ : ℝ) {P : 𝒢 → ℕ → ℝ → ℂ}
    (hP : ∀ g s, Measurable (P g s)) (h2 : ∀ g s, ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≠ ⊤) : SideO (𝔦.gd H fo τ) (cut1 l w P) := by
  have hm : ∀ g s c, Measurable (cut1 l w P g s c) := fun g s c => Measurable.ite (cS_meas l w s c) (hP g s) measurable_const
  refine ⟨fun g s c _ => hm g s c, fun g s c _ y hy => if_neg hy, fun g s c _ => ?_⟩
  refine (Near.Sq2.iff_memLp (hm g s c)).1 ?_
  refine ne_top_of_le_ne_top (h2 g s) (lintegral_mono fun y => ?_)
  show ‖cut1 l w P g s c y‖ₑ ^ 2 ≤ ‖P g s y‖ₑ ^ 2
  unfold cut1
  by_cases h : gi l w s y = c
  · rw [if_pos h]
  · rw [if_neg h, enorm_zero, zero_pow two_ne_zero]
    exact bot_le

/-! ### The square budget -/

/-- The energy of the errors of the lift at the uses of `g` in the depth `s`. -/
def LiftIn.off (𝔩 : LiftIn d' l w 𝒢) (K : ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (g : 𝒢) (s : ℕ) : ℝ≥0∞ :=
  ∫⁻ y in uS l w s {c | Ac g s c}, ‖Near.ph (𝔩.fz K g s) y - Near.ph (𝔩.Z g ((stdS K).ub (stdB K s))) y‖ₑ ^ 2

/-- **The energy of one side.** -/
theorem sdP_energy {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) (W : 𝒢 → ℕ → LV 𝔩.d l w) (g : 𝒢) (s : ℕ) :
    ∫⁻ y, ‖𝔦.sdP H (fun g s => Near.ph (W g s)) j g s y‖ₑ ^ 2 ≤
      3 * (ENNReal.ofReal (‖Cu 𝔩.d l w s {c | 𝔦.Ac g s c} (W g s - 𝔩.fz p.K g s)‖ ^ 2) + 𝔩.off p.K 𝔦.Ac g s +
        ENNReal.ofReal (‖Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g) (stdB p.K s)‖ ^ 2)) := by
  obtain ⟨U, hU⟩ : ∃ U : Set ℤ, U = {c | 𝔦.Ac g s c} := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 𝔩.fz p.K g s := ⟨_, rfl⟩
  obtain ⟨Zl, hZl⟩ : ∃ Zl, Zl = 𝔩.Z g ((stdS p.K).ub (stdB p.K s)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g) (stdB p.K s) := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f₂ : ℝ → ℝ≥0∞, f₂ = fun y => ‖Near.ph F y - Near.ph Zl y‖ₑ ^ 2 := ⟨_, rfl⟩
  have hoff : 𝔩.off p.K 𝔦.Ac g s = ∫⁻ y in uS l w s U, f₂ y := by
    rw [hU, hf₂, hF, hZl]
    rfl
  rw [hoff, ← hF, ← hQ, ← hU]
  have m1 : Measurable fun y => ‖Near.ph (Cu 𝔩.d l w s U (W g s - F)) y‖ₑ ^ 2 := (Near.ph_ok _).1.enorm.pow_const 2
  have m2 : Measurable f₂ := by
    rw [hf₂]
    exact ((Near.ph_ok F).1.sub (Near.ph_ok Zl).1).enorm.pow_const 2
  have m3 : Measurable fun y => ‖Near.ph Q y‖ₑ ^ 2 := (Near.ph_ok Q).1.enorm.pow_const 2
  have m2' : Measurable ((uS l w s U).indicator f₂) := m2.indicator (uS_meas l w s U)
  have h1 : ∀ᵐ y ∂(volume : Measure ℝ), ∀ c : ℤ, 𝔦.Ac g s c → gi l w s y = c → Near.ph (W g s) y - 𝔦.A H g s y j y =
      Near.ph (W g s - F) y + (Near.ph F y - Near.ph Zl y) + Near.ph Q y := by
    refine ae_all_iff.2 fun c => ?_
    by_cases hA : 𝔦.Ac g s c
    · rw [hF, hZl, hQ]
      filter_upwards [use_split L (W g s) g s hA] with y hy _ h
      exact hy h
    · exact ae_of_all _ fun y h => absurd h hA
  have h2 : ∀ᵐ y ∂(volume : Measure ℝ), ‖𝔦.sdP H (fun g s => Near.ph (W g s)) j g s y‖ₑ ^ 2 ≤
      3 * (‖Near.ph (Cu 𝔩.d l w s U (W g s - F)) y‖ₑ ^ 2 + (uS l w s U).indicator f₂ y + ‖Near.ph Q y‖ₑ ^ 2) := by
    filter_upwards [h1, Near.ph_cut s U (W g s - F)] with y k1 k2
    by_cases hA : 𝔦.Ac g s (gi l w s y)
    · have hy : gi l w s y ∈ U := by
        rw [hU]
        exact hA
      have hy' : y ∈ uS l w s U := hy
      have e : 𝔦.sdP H (fun g s => Near.ph (W g s)) j g s y = Near.ph (W g s) y - 𝔦.A H g s y j y := if_pos hA
      rw [e, k1 _ hA rfl, Set.indicator_of_mem hy', k2 hy, hf₂]
      exact three_sq _ _ _
    · have e : 𝔦.sdP H (fun g s => Near.ph (W g s)) j g s y = 0 := if_neg hA
      rw [e, enorm_zero, zero_pow two_ne_zero]
      exact bot_le
  calc ∫⁻ y, ‖𝔦.sdP H (fun g s => Near.ph (W g s)) j g s y‖ₑ ^ 2
      ≤ ∫⁻ y, 3 * (‖Near.ph (Cu 𝔩.d l w s U (W g s - F)) y‖ₑ ^ 2 + (uS l w s U).indicator f₂ y + ‖Near.ph Q y‖ₑ ^ 2) := lintegral_mono_ae h2
    _ = 3 * ((∫⁻ y, ‖Near.ph (Cu 𝔩.d l w s U (W g s - F)) y‖ₑ ^ 2) + (∫⁻ y in uS l w s U, f₂ y) + ∫⁻ y, ‖Near.ph Q y‖ₑ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_right _ m3, lintegral_add_right _ m2',
          lintegral_indicator (uS_meas l w s U)]
    _ ≤ _ := mul_le_mul_right (add_le_add (add_le_add (Near.ph_sq _) le_rfl) (Near.ph_sq _)) 3

/-- The depths of one block of actual uses. -/
theorem blk_card {K : ℕ} (hK : 1 ≤ K) {S : Finset ℕ} (hS : ∀ s ∈ S, 4 * K ≤ s) (i : ℕ) : (S.filter fun s => stdB K s = i).card ≤ K := by
  have h1 : (S.filter fun s => stdB K s = i) ⊆ Finset.Ico ((i + 4) * K) ((i + 4) * K + K) := by
    intro s hs
    obtain ⟨h2, h3⟩ := mem_filter.1 hs
    obtain ⟨h4, h5, h6⟩ := std_mul hK (hS s h2)
    have h7 : s / K - 4 = i := h3
    have h8 : s / K = i + 4 := by omega
    rw [h8] at h5 h6
    exact Finset.mem_Ico.2 ⟨h5, h6⟩
  refine (card_le_card h1).trans (le_of_eq ?_)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left]

/-- The freeze intervals of the actual depths overlap at most `5 K` times. -/
theorem fz_ov {K : ℕ} (hK : 1 ≤ K) {S : Finset ℕ} (hS : ∀ s ∈ S, 4 * K ≤ s) :
    Side.Ov (κ := S) (fun k => (stdS K).ub (stdB K k.1)) (fun k => k.1) (5 * K) := by
  intro n
  have h1 : ((univ : Finset S).filter fun k => (stdS K).ub (stdB K k.1) ≤ n ∧ n < k.1).card ≤ (Finset.Ico n (n + 5 * K)).card := by
    refine card_le_card_of_injOn (fun k => k.1) (fun k hk => ?_) fun k _ k' _ h => Subtype.ext h
    obtain ⟨_, h2, h3⟩ := mem_filter.1 (mem_coe.1 hk)
    obtain ⟨h4, h5, h6⟩ := std_mul hK (hS k.1 k.2)
    have h7 : (k.1 / K - 4) * K ≤ n := h2
    have h8 : k.1 / K * K = (k.1 / K - 4) * K + 4 * K := by
      rw [← Nat.add_mul]
      congr 1
      omega
    refine mem_coe.2 (Finset.mem_Ico.2 ⟨h3.le, ?_⟩)
    show k.1 < n + 5 * K
    omega
  refine h1.trans (le_of_eq ?_)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left]

/-- The constant of the freeze differences per unit length. -/
def eFz (p : Inp) (b : LBud) : ℝ := ((5 * p.K : ℕ) : ℝ) * (b.Θ ^ 2 * (2 * vwD b.D (b.m + 1) ^ 2 * b.Φ))

/-- **The freeze differences of all uses** (Lemma 7.3). -/
theorem fz_total {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) :
    ∑ g, ∑ s ∈ S, ‖Cu 𝔩.d l w s {c | 𝔦.Ac g s c} (𝔩.own g s - 𝔩.fz p.K g s)‖ ^ 2 ≤ eFz p b * w := by
  have hw := H.w0
  have hK := (Inp.K_facts H.O).1
  obtain ⟨Sep, BΦ, WΦ, τ, Dm, hS⟩ := L.sepd
  have hvb := varB_73 (Use := 𝔩.Use) hw L.D2 𝔩.hΦ 𝔩.θ L.msk hS L.len 𝔩.F
  have h1 : ∑ g, ∑ k : S, ‖Cu 𝔩.d l w k.1 {c | 𝔩.Use g k.1 c} (𝔩.own g k.1 - 𝔩.fz p.K g k.1)‖ ^ 2 ≤
      ((5 * p.K : ℕ) : ℝ) * ((∑ a, ‖𝔩.θ a‖) ^ 2 * (2 * (vwD b.D (b.m + 1) * ‖𝔩.F‖) ^ 2)) :=
    hvb S (fun k => (stdS p.K).ub (stdB p.K k.1)) (fun k => k.1) (5 * p.K) (by omega)
      (fun k => ((stdS p.K).ubvb _).trans (lpt_vb H k.2)) (fz_ov hK H.S1)
  have hc : (0 : ℝ) ≤ 2 * vwD b.D (b.m + 1) ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
  have h2 : ((5 * p.K : ℕ) : ℝ) * ((∑ a, ‖𝔩.θ a‖) ^ 2 * (2 * (vwD b.D (b.m + 1) * ‖𝔩.F‖) ^ 2)) ≤ eFz p b * w := by
    have h3 := mul_le_mul_of_nonneg_left (th_sq L hc) (Nat.cast_nonneg (α := ℝ) (5 * p.K))
    unfold eFz
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_)) <;> ring
  refine le_trans (sum_le_sum fun g _ => ?_) (h1.trans h2)
  rw [← Finset.sum_coe_sort S fun s => ‖Cu 𝔩.d l w s {c | 𝔦.Ac g s c} (𝔩.own g s - 𝔩.fz p.K g s)‖ ^ 2]
  refine sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (cu_mono k.1 (fun x _ hx => ?_) _) 2
  -- an actual use has its certificates
  have hx' : 𝔦.Ac g k.1 (gi l w k.1 x) := hx
  obtain ⟨_, c', _, hc'⟩ := H.rg g k.1 _ hx'
  have h4 : 𝔦.Ac g k.1 (c' : ℤ) := by
    rw [← hc']
    exact hx'
  have h5 := L.use g k.1 c' h4 k.1 le_rfl
  rw [gi_lpt hw, ← hc'] at h5
  exact h5

/-- **The linear sides of all uses** (Proposition 8.9). -/
theorem lin_total {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) :
    ∑ g, ∑ s ∈ S, ‖Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g) (stdB p.K s)‖ ^ 2 ≤
      p.K * eSd p b * w := by
  have hK := (Inp.K_facts H.O).1
  have hbk := stdB_ok hK H.S1 H.S2
  have h1 := mul_le_mul_of_nonneg_left (side_energy L) (Nat.cast_nonneg (α := ℝ) p.K)
  rw [mul_assoc (p.K : ℝ) (eSd p b) w]
  refine le_trans ?_ h1
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun (i : ℕ) => ‖Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g) i‖ ^ 2 :=
    ⟨_, rfl⟩
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    rw [hf]
    exact sq_nonneg _
  have h2 : ∑ s ∈ S, f (stdB p.K s) ≤ p.K * ∑ i ∈ range nB, f i := by
    rw [← sum_fiberwise_of_maps_to (g := stdB p.K) (t := range nB) (fun s hs => mem_range.2 (hbk.lt s hs)) fun s => f (stdB p.K s), mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h3 : ∑ s ∈ S.filter (fun s => stdB p.K s = i), f (stdB p.K s) = ((S.filter fun s => stdB p.K s = i).card : ℝ) * f i := by
      have h4 : ∀ s ∈ S.filter (fun s => stdB p.K s = i), f (stdB p.K s) = f i := fun s hs => congrArg f (mem_filter.1 hs).2
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul]
    rw [h3]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (blk_card hK H.S1 i)) (hf0 i)
  rw [hf] at h2
  exact h2

/-- **The square budget of all sides of a role.** -/
theorem side_total {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) {Er : ℝ≥0∞}
    (hEr : ∑ g, ∑ s ∈ S, 𝔩.off p.K 𝔦.Ac g s ≤ Er) :
    ∑ g, ∑ s ∈ S, ∫⁻ y, ‖𝔦.sdP H (fun g s => Near.ph (𝔩.own g s)) j g s y‖ₑ ^ 2 ≤
      3 * (ENNReal.ofReal (eFz p b * w) + Er + ENNReal.ofReal (p.K * eSd p b * w)) := by
  have to_real : ∀ f : 𝒢 → ℕ → ℝ, (∀ g s, 0 ≤ f g s) → ∑ g, ∑ s ∈ S, ENNReal.ofReal (f g s) = ENNReal.ofReal (∑ g, ∑ s ∈ S, f g s) := by
    intro f hf
    rw [ENNReal.ofReal_sum_of_nonneg fun g _ => sum_nonneg fun s _ => hf g s]
    exact sum_congr rfl fun g _ => (ENNReal.ofReal_sum_of_nonneg fun s _ => hf g s).symm
  refine (sum_le_sum fun g _ => sum_le_sum fun s _ => sdP_energy L 𝔩.own g s).trans ?_
  have e : ∀ f₁ f₂ f₃ : 𝒢 → ℕ → ℝ≥0∞, ∑ g, ∑ s ∈ S, 3 * (f₁ g s + f₂ g s + f₃ g s) =
      3 * (∑ g, ∑ s ∈ S, f₁ g s + ∑ g, ∑ s ∈ S, f₂ g s + ∑ g, ∑ s ∈ S, f₃ g s) := by
    intro f₁ f₂ f₃
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine (le_of_eq (e (fun g s => ENNReal.ofReal (‖Cu 𝔩.d l w s {c | 𝔦.Ac g s c} (𝔩.own g s - 𝔩.fz p.K g s)‖ ^ 2)) (𝔩.off p.K 𝔦.Ac)
    fun g s => ENNReal.ofReal (‖Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g)
      (stdB p.K s)‖ ^ 2))).trans ?_
  refine mul_le_mul_right (add_le_add (add_le_add ?_ hEr) ?_) 3
  · refine (le_of_eq (to_real (fun g s => ‖Cu 𝔩.d l w s {c | 𝔦.Ac g s c} (𝔩.own g s - 𝔩.fz p.K g s)‖ ^ 2) fun _ _ => sq_nonneg _)).trans ?_
    exact ENNReal.ofReal_le_ofReal (fz_total L)
  · refine (le_of_eq (to_real (fun g s => ‖Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g)
      (stdB p.K s)‖ ^ 2) fun _ _ => sq_nonneg _)).trans ?_
    exact ENNReal.ofReal_le_ofReal (lin_total L)

end Split

/-! ### The error of the lift -/

section Off

variable {d d' : ℕ} {l w : ℝ} {φΦ : ℝ → Fin d → ℂ} {φ' : ℝ → Fin d' → ℂ} {αΦ : Fin d → ℝ} {α' : Fin d' → ℝ} {𝔏 : LData d d' φΦ φ' αΦ α'}

/-- The correction of the physical part, with its small factor. -/
theorem qer_le {δc Dm W : ℝ} (H : LBound 𝔏 δc Dm W) (hW : 0 ≤ W) (x : ℝ) (v : ColumnValue d) :
    ‖∑ i, (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * v i.succ)‖ ^ 2 ≤ δc ^ 2 * W * Dm * ‖v‖ ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin d), S = univ.filter fun i => x ∈ 𝔏.Mt i := ⟨_, rfl⟩
  have h1 : ‖∑ i, (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * v i.succ)‖ ≤ ∑ i ∈ S, δc * ((αΦ i)⁻¹ * ‖v i.succ‖) := by
    rw [hS, sum_filter]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    by_cases hx : x ∈ 𝔏.Mt i
    · rw [if_pos hx, Set.indicator_of_mem hx, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (𝔏.αpos i).le]
      exact mul_le_mul_of_nonneg_right (H.err x i hx) (mul_nonneg (inv_nonneg.2 (𝔏.αpos i).le) (norm_nonneg _))
    · rw [if_neg hx, Set.indicator_of_notMem hx, zero_mul, norm_zero]
  have hinv : ∀ i, (αΦ i)⁻¹ ^ 2 ≤ W := by
    intro i
    have hp : 0 < αΦ i ^ 2 := pow_pos (𝔏.αpos i) 2
    rw [inv_pow, inv_le_iff_one_le_mul₀ hp]
    exact H.wt i
  have hc : (S.card : ℝ) ≤ Dm := by
    rw [hS]
    exact H.cnt x
  have hv : ∑ i ∈ S, ‖v i.succ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h2 : ∑ i ∈ S, ‖v i.succ‖ ^ 2 ≤ ∑ i : Fin d, ‖v i.succ‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
    rw [nsq v]
    linarith [sq_nonneg ‖v 0‖]
  have hv0 : 0 ≤ ∑ i ∈ S, ‖v i.succ‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  calc (∑ i ∈ S, δc * ((αΦ i)⁻¹ * ‖v i.succ‖)) ^ 2
      ≤ S.card * ∑ i ∈ S, (δc * ((αΦ i)⁻¹ * ‖v i.succ‖)) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ S.card * ∑ i ∈ S, δc ^ 2 * W * ‖v i.succ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
        calc (δc * ((αΦ i)⁻¹ * ‖v i.succ‖)) ^ 2 = δc ^ 2 * (αΦ i)⁻¹ ^ 2 * ‖v i.succ‖ ^ 2 := by ring
          _ ≤ δc ^ 2 * W * ‖v i.succ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hinv i) (sq_nonneg _)) (sq_nonneg _)
    _ = δc ^ 2 * W * S.card * ∑ i ∈ S, ‖v i.succ‖ ^ 2 := by
        rw [← mul_sum]
        ring
    _ ≤ δc ^ 2 * W * Dm * ‖v‖ ^ 2 := by
        have h0 : 0 ≤ δc ^ 2 * W := mul_nonneg (sq_nonneg _) hW
        have h3 : δc ^ 2 * W * S.card ≤ δc ^ 2 * W * Dm := mul_le_mul_of_nonneg_left hc h0
        exact mul_le_mul h3 hv hv0 (mul_nonneg h0 ((Nat.cast_nonneg _).trans hc))

/-- **The error of the lift**: near the branch cuts it is at most the function itself, elsewhere it has the factor `δc`. -/
theorem lf_off {δc Dm W : ℝ} (H : LBound 𝔏 δc Dm W) (hW : 0 ≤ W) (F : LV d l w) :
    ∫⁻ y, ‖Near.ph F y - Near.ph (RG l w H F) y‖ₑ ^ 2 ≤ 2 * ((∫⁻ y, ENNReal.ofReal ((1 - 𝔏.ζ y ^ 2) ^ 2) * ‖Near.ph F y‖ₑ ^ 2) +
      ENNReal.ofReal (δc ^ 2 * W * Dm) * ENNReal.ofReal (‖F‖ ^ 2)) := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ColumnValue d → ℂ, q = fun x v =>
    ∑ i, (𝔏.Mt i).indicator (fun x => 𝔏.qer x i) x * ((αΦ i : ℂ)⁻¹ * v i.succ) := ⟨_, rfl⟩
  have m1 : Measurable fun y => ENNReal.ofReal ((1 - 𝔏.ζ y ^ 2) ^ 2) * ‖Near.ph F y‖ₑ ^ 2 :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub (𝔏.ζm.pow_const 2)).pow_const 2)).mul ((Near.ph_ok F).1.enorm.pow_const 2)
  have h1 : ∀ᵐ y ∂(volume : Measure ℝ), ‖Near.ph F y - Near.ph (RG l w H F) y‖ₑ ^ 2 ≤
      2 * (ENNReal.ofReal ((1 - 𝔏.ζ y ^ 2) ^ 2) * ‖Near.ph F y‖ₑ ^ 2 +
        (Ro l w).indicator (fun y => ENNReal.ofReal (δc ^ 2 * W * Dm) * ENNReal.ofReal (‖F y‖ ^ 2)) y) := by
    filter_upwards [phys_ae hI F, phys_ae hI (RG l w H F), (ae_restrict_iff' hI).1 (ptL_ae (lf_op H) F)] with y k1 k2 k3
    have e1 : Near.ph F y = (Ro l w).indicator (fun x => F x 0) y := k1
    have e2 : Near.ph (RG l w H F) y = (Ro l w).indicator (fun x => RG l w H F x 0) y := k2
    by_cases hR : y ∈ Ro l w
    · rw [Set.indicator_of_mem hR] at e1 e2 ⊢
      have e3 : RG l w H F y = 𝔏.lf y (F y) := k3 hR
      have e4 : Near.ph (RG l w H F) y = ((𝔏.ζ y ^ 2 : ℝ) : ℂ) * Near.ph F y + q y (F y) := by
        rw [e2, e3, e1, hq]
        rfl
      have e5 : Near.ph F y - Near.ph (RG l w H F) y = ((1 - 𝔏.ζ y ^ 2 : ℝ) : ℂ) * Near.ph F y + -q y (F y) := by
        rw [e4, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [e5]
      refine (two_sq _ _).trans (mul_le_mul_right (add_le_add (le_of_eq ?_) ?_) 2)
      · rw [← Near.ofReal_nsq, ← Near.ofReal_nsq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          ENNReal.ofReal_mul (sq_nonneg _)]
      · rw [← Near.ofReal_nsq, norm_neg, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sq_nonneg _) hW) ((Nat.cast_nonneg _).trans (H.cnt y)))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hq]
        exact qer_le H hW y (F y)
    · rw [Set.indicator_of_notMem hR] at e1 e2 ⊢
      rw [e1, e2, sub_zero, enorm_zero, zero_pow two_ne_zero]
      exact bot_le
  calc ∫⁻ y, ‖Near.ph F y - Near.ph (RG l w H F) y‖ₑ ^ 2
      ≤ ∫⁻ y, 2 * (ENNReal.ofReal ((1 - 𝔏.ζ y ^ 2) ^ 2) * ‖Near.ph F y‖ₑ ^ 2 +
        (Ro l w).indicator (fun y => ENNReal.ofReal (δc ^ 2 * W * Dm) * ENNReal.ofReal (‖F y‖ ^ 2)) y) := lintegral_mono_ae h1
    _ = 2 * ((∫⁻ y, ENNReal.ofReal ((1 - 𝔏.ζ y ^ 2) ^ 2) * ‖Near.ph F y‖ₑ ^ 2) +
        ∫⁻ y in Ro l w, ENNReal.ofReal (δc ^ 2 * W * Dm) * ENNReal.ofReal (‖F y‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left m1, lintegral_indicator hI]
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lv_sq]

end Off

/-! ### The length of all uses -/

section Uses

variable {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢]

/-- **The uses have bounded total length** if the number of uses on a path is bounded. -/
theorem use_len (hw : 0 < w) {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {Mt : ℕ}
    (hM : ∀ x ∈ Ro l w, ∑ g, (S.filter fun s => Ac g s (gi l w s x)).card ≤ Mt) :
    ∑ g, ∑ s ∈ S, ∑ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), (if Ac g s c then gs w s else 0) ≤ Mt * w := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  haveI : IsFiniteMeasure (mur l w) := ⟨by
    show ((volume : Measure ℝ).restrict (Ro l w)) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_Ico_lt_top⟩
  obtain ⟨e, he⟩ : ∃ e : 𝒢 → ℕ → ℤ → ℝ, e = fun g s c => if Ac g s c then 1 else 0 := ⟨_, rfl⟩
  have hint : ∀ g s c, Integrable ((cS l w s c).indicator fun _ => e g s c) (mur l w) := fun g s c =>
    (integrable_const (e g s c)).indicator (cS_meas l w s c)
  have hval : ∀ g, ∀ s, ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), ∫ x, (cS l w s c).indicator (fun _ => e g s c) x ∂(mur l w) =
      if Ac g s c then gs w s else 0 := by
    intro g s c hc
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hc
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    have hn : n < 2 ^ s := by exact_mod_cast h2
    rw [integral_indicator_const _ (cS_meas l w s (n : ℤ)), MSrc.cell_real hw (lpt_root hw hn) (gi_lpt hw s (n : ℤ)), he]
    show gs w s • (if Ac g s (n : ℤ) then (1 : ℝ) else 0) = _
    rw [smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hsum : ∑ g, ∑ s ∈ S, ∑ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), (if Ac g s c then gs w s else 0) =
      ∫ x, ∑ g, ∑ s ∈ S, ∑ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), (cS l w s c).indicator (fun _ => e g s c) x ∂(mur l w) := by
    rw [integral_finsetSum _ fun g _ => integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun c _ => hint g s c]
    refine sum_congr rfl fun g _ => ?_
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun c _ => hint g s c]
    refine sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun c _ => hint g s c]
    exact sum_congr rfl fun c hc => (hval g s c hc).symm
  rw [hsum]
  have hpt : ∀ᵐ x ∂(mur l w), ∑ g, ∑ s ∈ S, ∑ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), (cS l w s c).indicator (fun _ => e g s c) x ≤ (Mt : ℝ) := by
    filter_upwards [ae_restrict_mem hI] with x hx
    have h1 : ∀ g s, ∑ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), (cS l w s c).indicator (fun _ => e g s c) x = if Ac g s (gi l w s x) then 1 else 0 := by
      intro g s
      rw [sum_eq_single (gi l w s x)]
      · have h2 : x ∈ cS l w s (gi l w s x) := rfl
        rw [Set.indicator_of_mem h2, he]
      · intro c _ hc
        have h2 : x ∉ cS l w s c := fun h => hc (Eq.symm h)
        rw [Set.indicator_of_notMem h2]
      · exact fun h2 => absurd (root_index hw s hx) h2
    have h3 : ∑ g, ∑ s ∈ S, ∑ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), (cS l w s c).indicator (fun _ => e g s c) x =
        ((∑ g, (S.filter fun s => Ac g s (gi l w s x)).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_congr rfl fun s _ => h1 g s, Finset.sum_boole]
    rw [h3]
    exact Nat.cast_le.2 (hM x hx)
  have hI2 : Integrable (fun x => ∑ g, ∑ s ∈ S, ∑ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), (cS l w s c).indicator (fun _ => e g s c) x) (mur l w) :=
    integrable_finsetSum _ fun g _ => integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun c _ => hint g s c
  refine (integral_mono_ae hI2 (integrable_const (Mt : ℝ)) hpt).trans (le_of_eq ?_)
  rw [integral_const, smul_eq_mul, mul_comm]
  congr 1
  show (((volume : Measure ℝ).restrict (Ro l w)) Set.univ).toReal = w
  rw [Measure.restrict_apply_univ]
  show (volume (Set.Ico l (l + w))).toReal = w
  rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hw.le]

/-- **The density of the frozen outputs** of a role over the uses of `g`. -/
def LocIn.den (𝔏 : LocIn l w 𝒢) (K : ℕ) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (g : 𝒢) (y : ℝ) : ℝ≥0∞ :=
  ∑ s ∈ S, ‖Near.ph (Cu 𝔏.d l w s {c | Ac g s c} (Zfr 𝔏.hΦ 𝔏.θ 𝔏.bm 𝔏.mkf 𝔏.u 𝔏.F g ((stdS K).ub (stdB K s)))) y‖ₑ ^ 2

omit [Fintype 𝒢] in
theorem den_meas (𝔏 : LocIn l w 𝒢) (K : ℕ) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (g : 𝒢) : Measurable (𝔏.den K S Ac g) :=
  Finset.measurable_fun_sum S fun _ _ => (Near.ph_ok _).1.enorm.pow_const 2

omit [Fintype 𝒢] in
/-- **The choice of the offsets** of all groups and roles.  The densities do not depend on the offsets: they are fixed by the main columns. -/
theorem ofs_src {κ : ℝ} (hκ : 1 ≤ κ) (loc : Fin 4 → LocIn l w 𝒢) (K : ℕ) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (dg : 𝒢 → ℕ)
    (θv : ∀ g, Fin (dg g) → ℝ) : ∃ ρ : ∀ g, Fin 4 → Fin (dg g) → ℝ, (∀ g j i, 0 ≤ ρ g j i ∧ ρ g j i ≤ 1) ∧ ∀ g j,
      ∫⁻ y, ENNReal.ofReal (dfc (dlt κ (dg g)) (ρ g j) fun i => θv g i * y) * (loc j).den K S Ac g y ≤
        ENNReal.ofReal (1 / κ) * ∫⁻ y, (loc j).den K S Ac g y := by
  choose ρ h1 h2 using fun (g : 𝒢) (j : Fin 4) => ofs_ex hκ (θv g) (den_meas (loc j) K S Ac g)
  exact ⟨ρ, h1, h2⟩

end Uses

namespace MSrc

section Budget

variable {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔪 : MSrc l w 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ} {δc WΦ : ℝ} (H : 𝔪.Ok p X Df Dm δc WΦ)
  {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ} {S : Finset ℕ} {b : LBud} {Az : ℝ} {j : Fin 4}

/-- The offsets of the role `j` are chosen well: the defect of the cutoffs is small in the mean over all uses. -/
def OfsOk (𝔪 : MSrc l w 𝒢) (K : ℕ) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (j : Fin 4) (κ : ℝ) : Prop :=
  ∀ g, ∫⁻ y, ENNReal.ofReal ((1 - (𝔪.gau g).ζ j y ^ 2) ^ 2) * (𝔪.loc j).den K S Ac g y ≤
    ENNReal.ofReal (1 / κ) * ∫⁻ y, (𝔪.loc j).den K S Ac g y

omit [Fintype 𝒢] in
/-- The offsets of `ofs_src` satisfy the condition. -/
theorem ofs_ok {κ : ℝ} {K : ℕ} (z : ∀ g, TagPath.Tag (Fin (𝔪.dg g))) (ρ : ∀ g, Fin 4 → Fin (𝔪.dg g) → ℝ)
    (hg : ∀ g, (𝔪.gau g).z = z g ∧ (𝔪.gau g).ρ = ρ g ∧ (𝔪.gau g).δ = dlt κ (𝔪.dg g))
    (hρ : ∀ g j, ∫⁻ y, ENNReal.ofReal (dfc (dlt κ (𝔪.dg g)) (ρ g j) fun i => (z g).θ i * y) * (𝔪.loc j).den K S Ac g y ≤
      ENNReal.ofReal (1 / κ) * ∫⁻ y, (𝔪.loc j).den K S Ac g y) (j : Fin 4) : OfsOk 𝔪 K S Ac j κ := by
  intro g
  obtain ⟨h1, h2, h3⟩ := hg g
  have e : ∀ y, (1 - (𝔪.gau g).ζ j y ^ 2) ^ 2 = dfc (dlt κ (𝔪.dg g)) (ρ g j) fun i => (z g).θ i * y := by
    intro y
    unfold Gau.ζ dfc
    rw [h1, h2, h3]
  have e2 : (fun y => ENNReal.ofReal ((1 - (𝔪.gau g).ζ j y ^ 2) ^ 2) * (𝔪.loc j).den K S Ac g y) =
      fun y => ENNReal.ofReal (dfc (dlt κ (𝔪.dg g)) (ρ g j) fun i => (z g).θ i * y) * (𝔪.loc j).den K S Ac g y :=
    funext fun y => by rw [e y]
  rw [e2]
  exact hρ g j

/-- The energy of the frozen outputs over all uses. -/
def usE (𝔪 : MSrc l w 𝒢) (K : ℕ) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (j : Fin 4) : ℝ :=
  ∑ g, ∑ s ∈ S, ‖Cu (𝔪.loc j).d l w s {c | Ac g s c} (𝔪.out K j g (stdB K s))‖ ^ 2

/-- **The error of the lift over all uses** is at most `2 (1/κ + δc² WΦ Dm)` times the energy of all uses. -/
theorem off_total (hW : 0 ≤ WΦ) {κ : ℝ} (hO : OfsOk 𝔪 p.K S Ac j κ) :
    ∑ g, ∑ s ∈ S, (lift H j).off p.K Ac g s ≤
      2 * ((ENNReal.ofReal (1 / κ) + ENNReal.ofReal (δc ^ 2 * WΦ * Dm)) * ENNReal.ofReal (usE 𝔪 p.K S Ac j)) := by
  obtain ⟨F, hF⟩ : ∃ F : 𝒢 → ℕ → LV (𝔪.loc j).d l w, F = fun g s => Cu (𝔪.loc j).d l w s {c | Ac g s c} (𝔪.out p.K j g (stdB p.K s)) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ENNReal.ofReal (δc ^ 2 * WΦ * Dm) := ⟨_, rfl⟩
  have hden : ∀ g y, (𝔪.loc j).den p.K S Ac g y = ∑ s ∈ S, ‖Near.ph (F g s) y‖ₑ ^ 2 := fun g y => by
    rw [hF]
    rfl
  have hE : ENNReal.ofReal (usE 𝔪 p.K S Ac j) = ∑ g, ∑ s ∈ S, ENNReal.ofReal (‖F g s‖ ^ 2) := by
    unfold usE
    rw [ENNReal.ofReal_sum_of_nonneg fun g _ => sum_nonneg fun s _ => sq_nonneg _, hF]
    exact sum_congr rfl fun g _ => ENNReal.ofReal_sum_of_nonneg fun s _ => sq_nonneg _
  -- one use
  have h1 : ∀ g s, (lift H j).off p.K Ac g s ≤ 2 * ((∫⁻ y, ENNReal.ofReal ((1 - (𝔪.gau g).ζ j y ^ 2) ^ 2) * ‖Near.ph (F g s) y‖ₑ ^ 2) +
      ε * ENNReal.ofReal (‖F g s‖ ^ 2)) := by
    intro g s
    have hU := uS_meas l w s {c | Ac g s c}
    refine le_trans ?_ (le_trans (lf_off (lb H j g) hW (F g s)) (le_of_eq (by
      rw [hε]
      rfl)))
    have e : RG l w (lb H j g) (F g s) = Cu 𝔪.dd l w s {c | Ac g s c} (RG l w (lb H j g) (𝔪.out p.K j g (stdB p.K s))) := by
      rw [hF]
      exact ptL_comm (lf_op (lb H j g)) hU (𝔪.out p.K j g (stdB p.K s))
    refine le_trans ?_ (setLIntegral_le_lintegral (uS l w s {c | Ac g s c}) _)
    refine le_of_eq (lintegral_congr_ae ((ae_restrict_iff' hU).2 ?_))
    filter_upwards [ph_rr hU (𝔪.out p.K j g (stdB p.K s)), ph_rr hU (RG l w (lb H j g) (𝔪.out p.K j g (stdB p.K s)))] with y k1 k2 hy
    have g1 : Near.ph (F g s) y = Near.ph (𝔪.out p.K j g (stdB p.K s)) y := by
      rw [hF]
      exact k1 hy
    have g2 : Near.ph (RG l w (lb H j g) (F g s)) y = Near.ph (RG l w (lb H j g) (𝔪.out p.K j g (stdB p.K s))) y := by
      rw [e]
      exact k2 hy
    rw [g1, g2]
    first | done | rfl
  -- the sum over the depths and the choice of the offset
  have h2 : ∀ g, ∑ s ∈ S, ∫⁻ y, ENNReal.ofReal ((1 - (𝔪.gau g).ζ j y ^ 2) ^ 2) * ‖Near.ph (F g s) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (1 / κ) * ∑ s ∈ S, ENNReal.ofReal (‖F g s‖ ^ 2) := by
    intro g
    have mz : Measurable fun y => ENNReal.ofReal ((1 - (𝔪.gau g).ζ j y ^ 2) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.sub ((gau_ζ_meas (𝔪.gau g) j).pow_const 2)).pow_const 2)
    have mF : ∀ s, Measurable fun y => ‖Near.ph (F g s) y‖ₑ ^ 2 := fun s => (Near.ph_ok _).1.enorm.pow_const 2
    have h3 := hO g
    have e1 : ∫⁻ y, ENNReal.ofReal ((1 - (𝔪.gau g).ζ j y ^ 2) ^ 2) * (𝔪.loc j).den p.K S Ac g y =
        ∑ s ∈ S, ∫⁻ y, ENNReal.ofReal ((1 - (𝔪.gau g).ζ j y ^ 2) ^ 2) * ‖Near.ph (F g s) y‖ₑ ^ 2 := by
      rw [← lintegral_finsetSum S (f := fun s y => ENNReal.ofReal ((1 - (𝔪.gau g).ζ j y ^ 2) ^ 2) * ‖Near.ph (F g s) y‖ₑ ^ 2) fun s _ => mz.mul (mF s)]
      exact lintegral_congr fun y => by rw [hden g y, mul_sum]
    have e2 : ∫⁻ y, (𝔪.loc j).den p.K S Ac g y = ∑ s ∈ S, ∫⁻ y, ‖Near.ph (F g s) y‖ₑ ^ 2 := by
      rw [← lintegral_finsetSum S fun s _ => mF s]
      exact lintegral_congr fun y => hden g y
    rw [e1, e2] at h3
    exact h3.trans (mul_le_mul_right (sum_le_sum fun s _ => Near.ph_sq (F g s)) _)
  calc ∑ g, ∑ s ∈ S, (lift H j).off p.K Ac g s
      ≤ ∑ g, ∑ s ∈ S, 2 * ((∫⁻ y, ENNReal.ofReal ((1 - (𝔪.gau g).ζ j y ^ 2) ^ 2) * ‖Near.ph (F g s) y‖ₑ ^ 2) + ε * ENNReal.ofReal (‖F g s‖ ^ 2)) :=
        sum_le_sum fun g _ => sum_le_sum fun s _ => h1 g s
    _ = 2 * (∑ g, ∑ s ∈ S, (∫⁻ y, ENNReal.ofReal ((1 - (𝔪.gau g).ζ j y ^ 2) ^ 2) * ‖Near.ph (F g s) y‖ₑ ^ 2) +
          ε * ∑ g, ∑ s ∈ S, ENNReal.ofReal (‖F g s‖ ^ 2)) := by
        rw [mul_sum (univ : Finset 𝒢) _ ε, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun g _ => ?_
        rw [mul_sum S _ ε, ← sum_add_distrib, mul_sum]
    _ ≤ 2 * (ENNReal.ofReal (1 / κ) * ∑ g, ∑ s ∈ S, ENNReal.ofReal (‖F g s‖ ^ 2) + ε * ∑ g, ∑ s ∈ S, ENNReal.ofReal (‖F g s‖ ^ 2)) := by
        refine mul_le_mul_right (add_le_add ?_ le_rfl) 2
        rw [mul_sum]
        exact sum_le_sum fun g _ => h2 g
    _ = _ := by rw [← add_mul, hε, hE]

/-- **The energy of all uses**: the frozen outputs are bounded on the actual cells, and the uses have bounded total length. -/
theorem usE_le {nB' : ℕ} (L : 𝔪.Loc H.w0 p nB' S Ac j b Az) (hrg : ∀ g s c, Ac g s c → ∃ c' : ℕ, c' < 2 ^ s ∧ c = c') (S1 : ∀ s ∈ S, 4 * p.K ≤ s)
    (hF : InpB 𝔪 Ac j b.Φ) {Mt : ℕ} (hM : ∀ x ∈ Ro l w, ∑ g, (S.filter fun s => Ac g s (gi l w s x)).card ≤ Mt) :
    usE 𝔪 p.K S Ac j ≤ azB Dm WΦ b * (Mt * w) := by
  have hw := H.w0
  have hK := (Inp.K_facts H.O).1
  have hAz := azB_nonneg H L.Φ0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (use_len hw hM) hAz)
  unfold usE
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [mul_sum, ← cell_energy hw s]
  refine sum_le_sum fun c _ => ?_
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 𝔪.out p.K j g (stdB p.K s) := ⟨_, rfl⟩
  rw [← hZ]
  by_cases hA : Ac g s c
  · rw [if_pos hA]
    obtain ⟨c', h1, h2⟩ := hrg g s c hA
    have hx : lpt l w s c ∈ Ro l w := by
      rw [h2]
      exact lpt_root hw h1
    have hc : gi l w s (lpt l w s c) = c := gi_lpt hw s c
    have hA' : Ac g s (gi l w s (lpt l w s c)) := by
      rw [hc]
      exact hA
    have hu : (stdS p.K).ub (stdB p.K s) ≤ s := by
      obtain ⟨h4, h5, _⟩ := std_mul hK (S1 s hs)
      exact (Nat.mul_le_mul_right p.K (Nat.sub_le (s / p.K) 4)).trans h5
    have h3 := out_amp H L g (stdB p.K s) hu hx (hF g s _ hx hA' _ hu)
    rw [hc, ← hZ] at h3
    have e : RR (cS_meas l w s c) (Cu (𝔪.loc j).d l w s {c | Ac g s c} Z) = RR (cS_meas l w s c) Z :=
      RR_sup (cS_meas l w s c) (uS_meas l w s {c | Ac g s c}) (fun y _ hy => by
        have hy' : gi l w s y = c := hy
        show Ac g s (gi l w s y)
        rw [hy']
        exact hA) Z
    rw [e]
    exact h3
  · rw [if_neg hA, mul_zero]
    have e : RR (cS_meas l w s c) (Cu (𝔪.loc j).d l w s {c | Ac g s c} Z) = 0 := by
      refine Lp.ext ?_
      filter_upwards [RR_ae (cS_meas l w s c) (Cu (𝔪.loc j).d l w s {c | Ac g s c} Z), RR_ae (uS_meas l w s {c | Ac g s c}) Z,
        Lp.coeFn_zero (ColumnValue (𝔪.loc j).d) 2 ((volume : Measure ℝ).restrict (Ro l w))] with y k1 k2 k3
      have k3' : (0 : LV (𝔪.loc j).d l w) y = 0 := k3
      rw [k1, k3']
      by_cases hy : y ∈ cS l w s c
      · have hy' : y ∉ uS l w s {c | Ac g s c} := fun h => hA (by
          have h4 : Ac g s (gi l w s y) := h
          have h5 : gi l w s y = c := hy
          rw [h5] at h4
          exact h4)
        rw [Set.indicator_of_mem hy]
        exact k2.trans (Set.indicator_of_notMem hy' _)
      · rw [Set.indicator_of_notMem hy]
    rw [e, norm_zero, zero_pow two_ne_zero]

/-- The constant of all sides of a role per unit length. -/
def eSide (p : Inp) (b : LBud) (Dm : ℕ) (WΦ δc κ : ℝ) (Mt : ℕ) : ℝ :=
  3 * (eFz p b + 2 * ((1 / κ + δc ^ 2 * WΦ * Dm) * (azB Dm WΦ b * Mt)) + p.K * eSd p b)

/-- **The square budget of the sides of a basic role**: the sum over all groups and all actual depths of the energies of the sides is at most
`eSide · w`. -/
theorem side_bud (L : 𝔪.Loc H.w0 p nB S Ac j b Az) (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (LO : (lift H j).Ok HM j b)
    (hF : InpB 𝔪 Ac j b.Φ) {Mt : ℕ} (hM : ∀ x ∈ Ro l w, ∑ g, (S.filter fun s => Ac g s (gi l w s x)).card ≤ Mt) {κ : ℝ} (hκ : 1 ≤ κ)
    (hO : OfsOk 𝔪 p.K S Ac j κ) :
    ∑ g, ∑ s ∈ S, ∫⁻ y, ‖(𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H j).own g s)) j g s y‖ₑ ^ 2 ≤
      ENNReal.ofReal (eSide p b Dm WΦ δc κ Mt * w) := by
  have hw := H.w0
  have hW := WΦ_nonneg H
  have hrg : ∀ g s c, Ac g s c → ∃ c' : ℕ, c' < 2 ^ s ∧ c = c' := fun g s c h => (HM.rg g s c h).2
  have h1 := usE_le H L hrg HM.S1 hF hM
  have hκ0 : 0 ≤ 1 / κ := one_div_nonneg.2 (zero_le_one.trans hκ)
  have hδ : 0 ≤ δc ^ 2 * WΦ * Dm := mul_nonneg (mul_nonneg (sq_nonneg _) hW) (Nat.cast_nonneg _)
  have hAz := azB_nonneg H L.Φ0
  have hw0 : 0 ≤ azB Dm WΦ b * (Mt * w) := mul_nonneg hAz (mul_nonneg (Nat.cast_nonneg _) hw.le)
  have h2 : ∑ g, ∑ s ∈ S, (lift H j).off p.K Ac g s ≤ ENNReal.ofReal (2 * ((1 / κ + δc ^ 2 * WΦ * Dm) * (azB Dm WΦ b * (Mt * w)))) := by
    refine (off_total H hW hO).trans ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (add_nonneg hκ0 hδ), ENNReal.ofReal_add hκ0 hδ]
    exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _) 2
  refine (side_total LO h2).trans (le_of_eq ?_)
  have k1 : 0 ≤ eFz p b * w := by
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg ?_ L.Φ0))) hw.le
    exact mul_nonneg zero_le_two (sq_nonneg _)
  have k2 : 0 ≤ 2 * ((1 / κ + δc ^ 2 * WΦ * Dm) * (azB Dm WΦ b * (Mt * w))) := mul_nonneg zero_le_two (mul_nonneg (add_nonneg hκ0 hδ) hw0)
  have k3 : 0 ≤ p.K * eSd p b * w := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (eSd_nonneg H.O L.Φ0)) hw.le
  rw [← ENNReal.ofReal_add k1 k2, ← ENNReal.ofReal_add (add_nonneg k1 k2) k3, ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  unfold eSide
  ring

end Budget

end MSrc

end

end TrilinearHilbert.Manuscript.Core

/-!
# The sides on the lattice cells: budgets, cuts and the exact split

The localized mode construction uses the grid cells of the root `Rt`; Section 7 and Section 10 use the cells of the lattice.  Here the sides of
`Section08/Sides.lean` are transferred to the lattice cells.

* `useC`, `sum_useC` — the lattice cells of the actual uses of a group;
* `PSide` — functions along the paths which can be sides; `sdC`, `coC` — the side and the core part on a lattice cell; `sdC_cel`, `coC_cel` — the
  link with the core estimates; `coC_whole` — a role whose whole output is a side has no core part;
* **`side_Bud`** — the square budget of the sides in the form of Section 7;
* `sz3_sd`, **`side_cut`** — first-crossing cuts of small total length after which the square sum of the sides along every path is bounded: this is
  the path hypothesis of the core estimate with one side;
* **`MSrc.sup_bd`** — the outputs are bounded by `Θ² Φ` and the sides by a large constant on all actual cells, without any cut;
* **`basic_split`** — the exact expansion of the localized form for four roles, with the terms which contain at least three sides split at
  the power `p`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Cu uS uS_meas RR_congr RR_le)
open ShortBlock (cell_vol)
open Native (cell_disjoint)
open Near (Ok2 ok2_of ok2_sub s1 s1_eq s1_tri s1_zero cel cel_iff dpt dpt_cel kg Kp psum psum_eq path_cut atU use_sum Spl gsm one4 bx4 pb rst mn
  gsm_split side_rest cost3)
open scoped Classical ENNReal

noncomputable section

/-! ### The cells of the uses -/

section Cells

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*}

theorem cel_scale (L : GridLattice) (Rt : GridCell) (n : ℕ) (m : ℤ) : L.scale (cel L Rt n m).1 = gs (L.scale Rt.1) n :=
  ((Near.grid_ex L Rt).choose_spec n).1

theorem cel_inj {n n' : ℕ} {m m' : ℤ} (h : cel L Rt n m = cel L Rt n' m') : n = n' ∧ m = m' := by
  have h1 : Rt.1 + (n : ℤ) = Rt.1 + (n' : ℤ) := congrArg Prod.fst h
  have h2 : n = n' := by omega
  subst h2
  have h3 : m + kg L Rt n = m' + kg L Rt n := congrArg Prod.snd h
  exact ⟨rfl, by omega⟩

/-- **The lattice cells of the actual uses** of the group `g`. -/
def useC (L : GridLattice) (Rt : GridCell) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (g : 𝒢) : Finset GridCell :=
  S.biUnion fun s => ((Finset.Ico (0 : ℤ) (2 ^ s)).filter fun c => Ac g s c).image (cel L Rt s)

theorem mem_useC {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {g : 𝒢} {I : GridCell} :
    I ∈ useC L Rt S Ac g ↔ ∃ s ∈ S, ∃ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), Ac g s c ∧ cel L Rt s c = I := by
  unfold useC
  rw [mem_biUnion]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨c, hc, h2⟩ := mem_image.1 h
    exact ⟨s, hs, c, (mem_filter.1 hc).1, (mem_filter.1 hc).2, h2⟩
  · rintro ⟨s, hs, c, h1, h2, h3⟩
    exact ⟨s, hs, mem_image.2 ⟨c, mem_filter.2 ⟨h1, h2⟩, h3⟩⟩

/-- Sums over the cells of the uses. -/
theorem sum_useC (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (g : 𝒢) (f : GridCell → ℝ≥0∞) :
    ∑ I ∈ useC L Rt S Ac g, f I = ∑ s ∈ S, ∑ c ∈ (Finset.Ico (0 : ℤ) (2 ^ s)).filter (fun c => Ac g s c), f (cel L Rt s c) := by
  unfold useC
  rw [sum_biUnion]
  · refine sum_congr rfl fun s _ => ?_
    exact sum_image fun c _ c' _ h => (cel_inj h).2
  · intro s _ s' _ hne
    show Disjoint (((Finset.Ico (0 : ℤ) (2 ^ s)).filter fun c => Ac g s c).image (cel L Rt s))
      (((Finset.Ico (0 : ℤ) (2 ^ s')).filter fun c => Ac g s' c).image (cel L Rt s'))
    refine Finset.disjoint_left.2 fun I h1 h2 => hne ?_
    obtain ⟨c, _, h3⟩ := mem_image.1 h1
    obtain ⟨c', _, h4⟩ := mem_image.1 h2
    exact (cel_inj (h3.trans h4.symm)).1

/-- The mass of a cell. -/
theorem s1_mul (L : GridLattice) (f : ℝ → ℂ) (I : GridCell) : ENNReal.ofReal (L.scale I.1) * s1 L f I = ∫⁻ y in cellInterval L I, ‖f y‖ₑ ^ 2 := by
  rw [mul_comm]
  refine (Near.av_mul L (fun y => ENNReal.ofReal (‖f y‖ ^ 2)) I).trans ?_
  exact lintegral_congr fun y => Near.ofReal_nsq (f y)

/-- The size on a cell depends only on the values on the cell. -/
theorem s1_loc (L : GridLattice) {f h : ℝ → ℂ} {I : GridCell} (e : ∀ y ∈ cellInterval L I, f y = h y) : s1 L f I = s1 L h I := by
  have h1 : ∫⁻ y in cellInterval L I, ‖f y‖ₑ ^ 2 = ∫⁻ y in cellInterval L I, ‖h y‖ₑ ^ 2 := by
    refine lintegral_congr_ae ((ae_restrict_iff' (ShortBlock.cell_meas L I)).2 (ae_of_all _ fun y hy => ?_))
    show ‖f y‖ₑ ^ 2 = ‖h y‖ₑ ^ 2
    rw [e y hy]
  rw [s1_eq, s1_eq, h1]

/-- The cells of one depth do not overlap. -/
theorem cells_le (n : ℕ) (T : Finset ℤ) (f : ℝ → ℂ) :
    ∑ c ∈ T, ENNReal.ofReal (L.scale (cel L Rt n c).1) * s1 L f (cel L Rt n c) ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have hdis : (T : Set ℤ).PairwiseDisjoint fun c => cellInterval L (cel L Rt n c) := by
    intro c _ c' _ hne
    exact cell_disjoint L (cel L Rt n c) (cel L Rt n c') rfl fun h => hne (cel_inj h).2
  calc ∑ c ∈ T, ENNReal.ofReal (L.scale (cel L Rt n c).1) * s1 L f (cel L Rt n c)
      = ∑ c ∈ T, ∫⁻ y in cellInterval L (cel L Rt n c), ‖f y‖ₑ ^ 2 := sum_congr rfl fun c _ => s1_mul L f (cel L Rt n c)
    _ = ∫⁻ y in ⋃ c ∈ T, cellInterval L (cel L Rt n c), ‖f y‖ₑ ^ 2 :=
        (lintegral_biUnion_finset hdis (fun c _ => ShortBlock.cell_meas L (cel L Rt n c)) _).symm
    _ ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 := setLIntegral_le_lintegral _ _

end Cells

/-! ### The side and the core part on a lattice cell -/

/-- **Functions along the paths** which can be sides: measurable, and zero at the depths without actual uses. -/
structure PSide {𝒢 : Type*} (S : Finset ℕ) (P : 𝒢 → ℕ → ℝ → ℂ) : Prop where
  ms : ∀ g s, Measurable (P g s)
  van : ∀ g s, s ∉ S → ∀ y, P g s y = 0

section Sides

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {V P : 𝒢 → ℕ → ℝ → ℂ}

/-- **The side on a lattice cell.** -/
def sdC (L : GridLattice) (Rt : GridCell) (P : 𝒢 → ℕ → ℝ → ℂ) (g : 𝒢) (I : GridCell) : ℝ → ℂ := (cellInterval L I).indicator (P g (dpt Rt I))

/-- The core part on a lattice cell: the output minus the side. -/
def coC (L : GridLattice) (Rt : GridCell) (V P : 𝒢 → ℕ → ℝ → ℂ) (g : 𝒢) (I : GridCell) : ℝ → ℂ := fun y =>
  (cellInterval L I).indicator (V g (dpt Rt I)) y - sdC L Rt P g I y

/-- The side on the lattice cell is the side argument of the core estimate. -/
theorem sdC_cel (g : 𝒢) (s : ℕ) (c : ℤ) : sdC L Rt P g (cel L Rt s c) = cut1 (cellLeft L Rt) (L.scale Rt.1) P g s c := by
  funext y
  unfold sdC cut1
  rw [dpt_cel]
  by_cases h : gi (cellLeft L Rt) (L.scale Rt.1) s y = c
  · rw [if_pos h, Set.indicator_of_mem ((cel_iff L Rt s c y).2 h)]
  · rw [if_neg h, Set.indicator_of_notMem fun h1 => h ((cel_iff L Rt s c y).1 h1)]

/-- The energies are finite when their sum is bounded. -/
theorem sdP_fin [Fintype 𝒢] (hP : PSide S P) {E : ℝ≥0∞} (hE : ∑ g, ∑ s ∈ S, ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≤ E) (hE' : E ≠ ⊤) (g : 𝒢) (s : ℕ) :
    ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≠ ⊤ := by
  by_cases hs : s ∈ S
  · refine ne_top_of_le_ne_top hE' (le_trans ?_ hE)
    have h1 : ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≤ ∑ s ∈ S, ∫⁻ y, ‖P g s y‖ₑ ^ 2 :=
      single_le_sum (f := fun s => ∫⁻ y, ‖P g s y‖ₑ ^ 2) (fun _ _ => bot_le) hs
    exact h1.trans (single_le_sum (f := fun g => ∑ s ∈ S, ∫⁻ y, ‖P g s y‖ₑ ^ 2) (fun _ _ => bot_le) (mem_univ g))
  · have h0 : ∀ y, ‖P g s y‖ₑ ^ 2 = 0 := fun y => by rw [hP.van g s hs y, enorm_zero, zero_pow two_ne_zero]
    rw [lintegral_congr h0, lintegral_zero]
    exact ENNReal.zero_ne_top

theorem sdC_ok (hP : PSide S P) (h2 : ∀ g s, ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≠ ⊤) (g : 𝒢) (I : GridCell) : Ok2 (sdC L Rt P g I) := by
  refine ⟨(hP.ms g (dpt Rt I)).indicator (ShortBlock.cell_meas L I), ?_⟩
  refine ne_top_of_le_ne_top (h2 g (dpt Rt I)) (lintegral_mono fun y => ?_)
  show ‖sdC L Rt P g I y‖ₑ ^ 2 ≤ ‖P g (dpt Rt I) y‖ₑ ^ 2
  unfold sdC
  by_cases h : y ∈ cellInterval L I
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, enorm_zero, zero_pow two_ne_zero]
    exact bot_le

theorem ind_ok {f : ℝ → ℂ} (hf : Ok2 f) (I : GridCell) : Ok2 ((cellInterval L I).indicator f) :=
  ok2_of (hf.1.indicator (ShortBlock.cell_meas L I)) (hf.memLp.indicator (ShortBlock.cell_meas L I).nullMeasurableSet)

theorem coC_ok (hV : ∀ g s, Ok2 (V g s)) (hP : PSide S P) (h2 : ∀ g s, ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≠ ⊤) (g : 𝒢) (I : GridCell) : Ok2 (coC L Rt V P g I) :=
  ok2_sub (ind_ok (hV g (dpt Rt I)) I) (sdC_ok hP h2 g I)

/-- On its cell the output is the sum of the core part and of the side. -/
theorem split_cell (g : 𝒢) {I : GridCell} {y : ℝ} (hy : y ∈ cellInterval L I) : V g (dpt Rt I) y - sdC L Rt P g I y = coC L Rt V P g I y := by
  unfold coC
  rw [Set.indicator_of_mem hy]

/-- The size of the core part. -/
theorem coC_sup (hV : ∀ g s, Ok2 (V g s)) (hP : PSide S P) (h2 : ∀ g s, ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≠ ⊤) (g : 𝒢) (I : GridCell) {m : ℝ≥0∞}
    (h3 : s1 L (V g (dpt Rt I)) I ≤ m) (h4 : s1 L (sdC L Rt P g I) I ≤ m) : s1 L (coC L Rt V P g I) I ≤ 4 * m := by
  have hc : Ok2 (coC L Rt V P g I) := coC_ok hV hP h2 g I
  have h5 := s1_tri L hc (hV g (dpt Rt I)) I
  have h6 : s1 L (fun y => V g (dpt Rt I) y - coC L Rt V P g I y) I = s1 L (sdC L Rt P g I) I :=
    s1_loc L fun y hy => by rw [← split_cell g hy, sub_sub_cancel]
  rw [h6] at h5
  refine h5.trans ((add_le_add (mul_le_mul_right h4 2) (mul_le_mul_right h3 2)).trans (le_of_eq ?_))
  ring

/-- **A role whose whole output is a side**: the core part vanishes on the actual cells. -/
theorem coC_whole {g : 𝒢} {s : ℕ} {c : ℤ} (h : ∀ y, gi (cellLeft L Rt) (L.scale Rt.1) s y = c → P g s y = V g s y) {y : ℝ}
    (hy : y ∈ cellInterval L (cel L Rt s c)) : coC L Rt V P g (cel L Rt s c) y = 0 := by
  unfold coC sdC
  rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, dpt_cel, h y ((cel_iff L Rt s c y).1 hy), sub_self]

/-! ### Budgets and cuts -/

variable [Fintype 𝒢]

/-- **The square budget of the sides** in the form of Section 7. -/
theorem side_Bud {E : ℝ} (hE0 : 0 ≤ E) (hE : ∑ g, ∑ s ∈ S, ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1)) :
    Near.Bud L Rt (useC L Rt S Ac) (fun g I => s1 L (sdC L Rt P g I) I) (ENNReal.ofReal E) := by
  unfold Near.Bud
  rw [← ENNReal.ofReal_mul hE0]
  refine le_trans (sum_le_sum fun g _ => ?_) hE
  rw [sum_useC]
  refine sum_le_sum fun s _ => ?_
  refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) (cells_le (L := L) (Rt := Rt) s
    ((Finset.Ico (0 : ℤ) (2 ^ s)).filter fun c => Ac g s c) (P g s))
  congr 1
  refine s1_loc L fun y hy => ?_
  unfold sdC
  rw [Set.indicator_of_mem hy, dpt_cel]

omit [Fintype 𝒢] in
/-- The normalized square of a side argument in the core estimate. -/
theorem sz3_sd (hP : PSide S P) (h2 : ∀ g s, ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≠ ⊤) (g : 𝒢) (s : ℕ) (c : ℤ) (x : ℝ) :
    ENNReal.ofReal (sz3 x (gs (L.scale Rt.1) s) (cut1 (cellLeft L Rt) (L.scale Rt.1) P g s c)) = 16 * s1 L (sdC L Rt P g (cel L Rt s c)) (cel L Rt s c) := by
  obtain ⟨f, hf⟩ : ∃ f, f = sdC L Rt P g (cel L Rt s c) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = gs (L.scale Rt.1) s := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact gs_pos (L.scale_pos Rt.1) s
  have hok : Ok2 f := by
    rw [hf]
    exact sdC_ok hP h2 g _
  have hint : Integrable fun y => ‖f y‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hok.1.aestronglyMeasurable).1 hok.memLp
  rw [← sdC_cel g s c, ← hf, ← hr]
  -- the change of variables
  have h3 : ∫ u, ‖f (x + r * u)‖ ^ 2 = r⁻¹ * ∫ y, ‖f y‖ ^ 2 := by
    have k1 := Measure.integral_comp_mul_left (fun v => ‖f (x + v)‖ ^ 2) r
    have k2 : ∫ v, ‖f (x + v)‖ ^ 2 = ∫ v, ‖f v‖ ^ 2 := integral_add_left_eq_self (fun v => ‖f v‖ ^ 2) x
    rw [k2, abs_of_pos (inv_pos.2 hr0), smul_eq_mul] at k1
    exact k1
  have h4 : ENNReal.ofReal (∫ y, ‖f y‖ ^ 2) = ∫⁻ y, ‖f y‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_congr fun y => Near.ofReal_nsq (f y)
  -- the side vanishes outside of the cell
  have h5 : ∫⁻ y, ‖f y‖ₑ ^ 2 = ∫⁻ y in cellInterval L (cel L Rt s c), ‖f y‖ₑ ^ 2 := by
    rw [← lintegral_indicator (ShortBlock.cell_meas L _)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ cellInterval L (cel L Rt s c)
    · rw [Set.indicator_of_mem hy]
    · have h0 : f y = 0 := by
        rw [hf]
        exact Set.indicator_of_notMem hy _
      rw [Set.indicator_of_notMem hy, h0, enorm_zero, zero_pow two_ne_zero]
  unfold sz3
  rw [h3, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_mul (inv_nonneg.2 hr0.le), h4, h5, s1_eq, cel_scale, ← hr,
    ENNReal.ofReal_inv_of_pos hr0, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]

/-- **The cuts for the sides of one role.**  Outside of cuts of total length at most `|Rt| / t` the square sum of the sides along every path is at
most `16 t E`: this is the hypothesis `hsd` of `core3_data`, for every exceptional set which contains the cuts. -/
theorem side_cut {d' : ℕ} {Prim : Type*} {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} (H : 𝔦.Ok p X nB S)
    (hP : PSide S P) {E : ℝ} (hE0 : 0 < E)
    (hE : ∑ g, ∑ s ∈ S, ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1)) {t : ℝ} (ht : 0 < t)
    (fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)) (τ : ℝ) :
    ∃ 𝒟 : Finset GridCell, 𝒟 ⊆ univ.biUnion (useC L Rt S 𝔦.Ac) ∧
      ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (L.scale Rt.1) / ENNReal.ofReal t ∧
      ∀ E' : Set ℝ, (∀ D ∈ 𝒟, cellInterval L D ⊆ E') → ∀ x, ∑ g, ∑ s ∈ S, (if (𝔦.gd H fo τ).ret E' x g s then
        sz3 x (gs (L.scale Rt.1) s) (cut1 (cellLeft L Rt) (L.scale Rt.1) P g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) else 0) ≤ 16 * (t * E) := by
  have hfin := sdP_fin hP hE ENNReal.ofReal_ne_top
  obtain ⟨a, ha⟩ : ∃ a : 𝒢 → GridCell → ℝ≥0∞, a = fun g I => s1 L (sdC L Rt P g I) I := ⟨_, rfl⟩
  have hB : ∑ g, ∑ I ∈ useC L Rt S 𝔦.Ac g, ENNReal.ofReal (L.scale I.1) * a g I ≤ ENNReal.ofReal E * ENNReal.ofReal (L.scale Rt.1) := by
    rw [ha]
    exact side_Bud hE0.le hE
  obtain ⟨T, hT⟩ : ∃ T, T = univ.biUnion (useC L Rt S 𝔦.Ac) := ⟨_, rfl⟩
  obtain ⟨𝒟, h1, h2, h3⟩ := path_cut T (fun I => ∑ g, atU (useC L Rt S 𝔦.Ac) a I g) (ENNReal.ofReal_pos.2 hE0).ne' ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top ((use_sum T a).trans hB)
  refine ⟨𝒟, by
    rw [← hT]
    exact h1, h2, fun E' hE' x => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : 𝒢 → Finset ℕ, R = fun g => S.filter fun s => (𝔦.gd H fo τ).ret E' x g s := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = T.filter fun I => Kp L 𝒟 I := ⟨_, rfl⟩
  have h4 := h3 T' (by
    rw [hT']
    exact filter_subset _ _) (fun I hI => by
      rw [hT'] at hI
      exact (mem_filter.1 hI).2) x
  rw [psum_eq] at h4
  -- the retained uses along the path are kept cells which contain `x`
  have h5 : ∀ g, ∑ s ∈ R g, a g (cel L Rt s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) ≤
      ∑ I ∈ T'.filter (fun I => x ∈ cellInterval L I), atU (useC L Rt S 𝔦.Ac) a I g := by
    intro g
    obtain ⟨e, he⟩ : ∃ e : ℕ → GridCell, e = fun (s : ℕ) => cel L Rt s (gi (cellLeft L Rt) (L.scale Rt.1) s x) := ⟨_, rfl⟩
    have hinj : ∀ s ∈ R g, ∀ s' ∈ R g, e s = e s' → s = s' := by
      intro s _ s' _ h
      rw [he] at h
      exact (cel_inj h).1
    have hmem : ∀ s ∈ R g, e s ∈ useC L Rt S 𝔦.Ac g ∧ e s ∈ T'.filter (fun I => x ∈ cellInterval L I) := by
      intro s hs
      rw [hR] at hs
      obtain ⟨k1, k2, k3⟩ := mem_filter.1 hs
      have k2' : 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) := k2
      have hx : x ∈ Ro (cellLeft L Rt) (L.scale Rt.1) := ModeIn.Ok.xR H (g := g) (s := s) k2'
      have k4 : e s ∈ useC L Rt S 𝔦.Ac g := mem_useC.2 ⟨s, k1, _, root_index H.w0 s hx, k2', by rw [he]⟩
      have k5 : x ∈ cellInterval L (e s) := by
        rw [he]
        exact (cel_iff L Rt s _ x).2 rfl
      refine ⟨k4, mem_filter.2 ⟨?_, k5⟩⟩
      rw [hT', hT]
      refine mem_filter.2 ⟨mem_biUnion.2 ⟨g, mem_univ g, k4⟩, ?_⟩
      rintro ⟨D, hD, hsub⟩
      refine k3 fun y hy => hE' D hD (hsub ?_)
      rw [he]
      exact (cel_iff L Rt s _ y).2 hy
    calc ∑ s ∈ R g, a g (cel L Rt s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) = ∑ s ∈ R g, atU (useC L Rt S 𝔦.Ac) a (e s) g :=
          sum_congr rfl fun s hs => by
            unfold atU
            rw [if_pos (hmem s hs).1, he]
      _ = ∑ I ∈ (R g).image e, atU (useC L Rt S 𝔦.Ac) a I g := by rw [sum_image hinj]
      _ ≤ _ := sum_le_sum_of_subset fun I hI => by
          obtain ⟨s, hs, rfl⟩ := mem_image.1 hI
          exact (hmem s hs).2
  have h6 : ∑ g, ∑ s ∈ R g, a g (cel L Rt s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) ≤ ENNReal.ofReal t * ENNReal.ofReal E := by
    refine (sum_le_sum fun g _ => h5 g).trans ?_
    rw [sum_comm]
    exact h4
  -- back to real numbers
  have h7 : ∑ g, ∑ s ∈ S, (if (𝔦.gd H fo τ).ret E' x g s then
      sz3 x (gs (L.scale Rt.1) s) (cut1 (cellLeft L Rt) (L.scale Rt.1) P g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) else 0) =
        ∑ g, ∑ s ∈ R g, sz3 x (gs (L.scale Rt.1) s) (cut1 (cellLeft L Rt) (L.scale Rt.1) P g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) := by
    refine sum_congr rfl fun g _ => ?_
    rw [hR]
    exact (sum_filter _ _).symm
  rw [h7]
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (mul_nonneg ht.le hE0.le))).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun g _ => sum_nonneg fun s _ => sz3_nonneg _ _ _, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
    ENNReal.ofReal_mul ht.le, ENNReal.ofReal_ofNat]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h6 16)
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun s _ => sz3_nonneg _ _ _, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sz3_sd hP hfin g s _ x, ha]

/-- The size of a side argument in the core estimate, from its size on the cell. -/
theorem sT0_sd (hP : PSide S P) (h2 : ∀ g s, ∫⁻ y, ‖P g s y‖ₑ ^ 2 ≠ ⊤) {g : 𝒢} {s : ℕ} {c : ℤ} (x : ℝ) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : s1 L (sdC L Rt P g (cel L Rt s c)) (cel L Rt s c) ≤ ENNReal.ofReal m) :
    sT0 x (gs (L.scale Rt.1) s) (cut1 (cellLeft L Rt) (L.scale Rt.1) P g s c) ≤ 4 * Real.sqrt m := by
  have h1 := sz3_sd (L := L) (Rt := Rt) hP h2 g s c x
  have h3 : ENNReal.ofReal (sz3 x (gs (L.scale Rt.1) s) (cut1 (cellLeft L Rt) (L.scale Rt.1) P g s c)) ≤ ENNReal.ofReal (16 * m) := by
    rw [h1, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hm 16
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hm0)).1 h3
  unfold sz3 at h4
  unfold sT0
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  linarith

/-! ### Four roles -/

/-- **The exact split for four roles.**  `V k` are the outputs of the four roles at their own depths and `P k` their sides.  The localized form
is the sum of

* the form of the four core parts,
* the four forms with one side and three core parts,
* the six forms with exactly two sides and the whole complementary outputs,
* the terms with at least three sides, which split at the power `p` after cuts of total length at most `16 |Rt| / t`: their
  cost contains only the bound `mo` of the outputs and `t E`, not the bound `m` of the sides. -/
theorem basic_split {c0 C0 q : ℝ} (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 / 3 ≤ q) (hq1 : q ≤ 1) {wt : GridCell → ℝ → ℝ → ℂ}
    (hw : ∀ g, ∀ I ∈ useC L Rt S Ac g, AdmissibleKernel L I c0 C0 (wt I)) (hR : ∀ g, ∀ I ∈ useC L Rt S Ac g, cellInterval L I ⊆ cellInterval L Rt)
    {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ} (hV : ∀ k g s, Ok2 (V k g s)) (hP : ∀ k, PSide S (P k)) {E : ℝ}
    (hE0 : 0 < E) (hE : ∀ k, ∑ g, ∑ s ∈ S, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1)) {mo m t : ℝ≥0∞}
    (hmO : ∀ k g, ∀ I ∈ useC L Rt S Ac g, s1 L (V k g (dpt Rt I)) I ≤ mo) (hmo : mo ≤ m) (htE : t * ENNReal.ofReal E ≤ mo)
    (hmS : ∀ k g, ∀ I ∈ useC L Rt S Ac g, s1 L (sdC L Rt (P k) g I) I ≤ m) (ht : t ≠ 0 ∧ t ≠ ⊤) :
    (∀ I, gsm (useC L Rt S Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => V k g (dpt Rt I)) I =
      gsm (useC L Rt S Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I) I +
        ∑ o, gsm (useC L Rt S Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
          (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) I +
          ∑ b, gsm (useC L Rt S Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
            (bx4 (pb b) (fun k => sdC L Rt (P k) g I) fun k => V k g (dpt Rt I))) I +
            gsm (useC L Rt S Ac) (rst L wt (fun g I k => sdC L Rt (P k) g I) fun g I k => V k g (dpt Rt I)) I) ∧
    ∃ 𝒟 : Finset GridCell, 𝒟 ⊆ univ.biUnion (useC L Rt S Ac) ∧
      ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ 16 * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
        Spl L 𝒟 (univ.biUnion (useC L Rt S Ac)) q
          (gsm (useC L Rt S Ac) (rst L wt (fun g I k => sdC L Rt (P k) g I) fun g I k => V k g (dpt Rt I))) 0
            (11 * cost3 q t (ENNReal.ofReal (kernelBound C0) * mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal E) (ENNReal.ofReal E) (ENNReal.ofReal E) *
              ENNReal.ofReal (L.scale Rt.1)) := by
  have hfin : ∀ k g s, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≠ ⊤ := fun k => sdP_fin (hP k) (hE k) ENNReal.ofReal_ne_top
  have hS2 : ∀ g I k, Ok2 (sdC L Rt (P k) g I) := fun g I k => sdC_ok (hP k) (hfin k) g I
  have hA2 : ∀ g I k, Ok2 (coC L Rt (V k) (P k) g I) := fun g I k => coC_ok (hV k) (hP k) (hfin k) g I
  have hmV : ∀ k g, ∀ I ∈ useC L Rt S Ac g, s1 L (V k g (dpt Rt I)) I ≤ m := fun k g I hI => (hmO k g I hI).trans hmo
  have hm4 : m ≤ 4 * m := le_mul_of_one_le_left (bot_le) (by norm_num)
  constructor
  · obtain ⟨Ze, h1, h2⟩ := gsm_split (L := L) (U := useC L Rt S Ac) (w := wt) hc0 hC0 hw (S := fun g I k => sdC L Rt (P k) g I)
      (V := fun g I k => V k g (dpt Rt I)) (A := fun g I k => coC L Rt (V k) (P k) g I) hS2 (fun g I k => hV k g (dpt Rt I)) hA2 (m := 4 * m) (ε := 0)
      (fun g I hI k => coC_sup (hV k) (hP k) (hfin k) g I (hmV k g I hI) (hmS k g I hI)) (fun g I hI k => (hmS k g I hI).trans hm4)
      (fun g I hI k => by
        have e : s1 L (mn (V k g (dpt Rt I)) (sdC L Rt (P k) g I)) I = s1 L (coC L Rt (V k) (P k) g I) I := s1_loc L fun y hy => split_cell g hy
        show s1 L (mn (V k g (dpt Rt I)) (sdC L Rt (P k) g I)) I ≤ 4 * m
        rw [e]
        exact coC_sup (hV k) (hP k) (hfin k) g I (hmV k g I hI) (hmS k g I hI))
      fun g I _ k => le_of_eq (s1_zero ((ae_restrict_iff' (ShortBlock.cell_meas L I)).2 (ae_of_all _ fun y hy => split_cell g hy)))
    intro I
    have h3 : Ze I = 0 := by
      have h4 := h2 I
      rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_mul, mul_zero, mul_zero, mul_zero] at h4
      exact enorm_eq_zero.1 (le_antisymm h4 (bot_le))
    have h5 := h1 I
    rw [h3, add_zero] at h5
    exact h5
  · exact side_rest hc0 hC0 hq hq1 hw hR (S := fun g I k => sdC L Rt (P k) g I) (V := fun g I k => V k g (dpt Rt I)) hS2
      (fun g I k => hV k g (dpt Rt I)) (fun g I hI k => hmO k g I hI) htE (fun k => side_Bud hE0.le (hE k))
      ⟨(ENNReal.ofReal_pos.2 hE0).ne', ENNReal.ofReal_ne_top⟩ ht

end Sides

/-! ### The core part of a basic role -/

section Basic

variable {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ}
  {nB : ℕ} {S : Finset ℕ}

theorem sdP_side (H : 𝔦.Ok p X nB S) {V : 𝒢 → ℕ → ℝ → ℂ} (hV : ∀ g s, Measurable (V g s)) (j : Fin 4) : PSide S (𝔦.sdP H V j) where
  ms := sdP_meas H hV j
  van := fun g s hs _ => if_neg fun h => hs (H.rg g s _ h).1

/-- The actual cells lie in the root. -/
theorem use_root (H : 𝔦.Ok p X nB S) (g : 𝒢) : ∀ I ∈ useC L Rt S 𝔦.Ac g, cellInterval L I ⊆ cellInterval L Rt := by
  intro I hI y hy
  obtain ⟨s, _, c, _, hA, rfl⟩ := mem_useC.1 hI
  have h1 : gi (cellLeft L Rt) (L.scale Rt.1) s y = c := (cel_iff L Rt s c y).1 hy
  exact ModeIn.Ok.xR H (g := g) (s := s) (by
    rw [h1]
    exact hA)

/-- **The core part of a basic role on an actual cell** is the frozen coefficient sum over the core modes. -/
theorem coC_cel (H : 𝔦.Ok p X nB S) {V : 𝒢 → ℕ → ℝ → ℂ} (j : Fin 4) {g : 𝒢} {s : ℕ} {c : ℤ} (hA : 𝔦.Ac g s c) {y : ℝ}
    (hy : gi (cellLeft L Rt) (L.scale Rt.1) s y = c) : coC L Rt V (𝔦.sdP H V j) g (cel L Rt s c) y =
      𝔦.A H g s (lpt (cellLeft L Rt) (L.scale Rt.1) s c) j y := by
  have hm : y ∈ cellInterval L (cel L Rt s c) := (cel_iff L Rt s c y).2 hy
  have hA' : 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s y) := by
    rw [hy]
    exact hA
  unfold coC sdC
  rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, dpt_cel]
  unfold ModeIn.sdP
  rw [if_pos hA', sub_sub_cancel]
  exact ModeIn.A_loc H (H.rg g s c hA).1 (hy.trans (gi_lpt H.w0 s c).symm) j y

end Basic

/-! ### The sizes on the actual cells -/

namespace MSrc

section Sup

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {𝔪 : MSrc (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ}
  {δc WΦ : ℝ} (H : 𝔪.Ok p X Df Dm δc WΦ) {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ} {S : Finset ℕ} {b : LBud} {Az : ℝ} {j : Fin 4}

/-- The common bound of the normalized squares of the outputs and of the sides on the actual cells. -/
def mSup (𝔪 : MSrc (cellLeft L Rt) (L.scale Rt.1) 𝒢) (Dm : ℕ) (WΦ : ℝ) (b : LBud) : ℝ :=
  3 * (b.Θ ^ 2 * b.Φ + 4 * azB Dm WΦ b + b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2)

/-- The energy of a physical coordinate on a cell. -/
theorem ph_cell_sq {d : ℕ} {l w : ℝ} (s : ℕ) (c : ℤ) (F : LV d l w) :
    ∫⁻ y in cS l w s c, ‖Near.ph F y‖ₑ ^ 2 ≤ ENNReal.ofReal (‖RR (cS_meas l w s c) F‖ ^ 2) := by
  refine le_trans (le_of_eq ?_) ((setLIntegral_le_lintegral (cS l w s c) _).trans (Near.ph_sq (RR (cS_meas l w s c) F)))
  refine lintegral_congr_ae ((ae_restrict_iff' (cS_meas l w s c)).2 ?_)
  filter_upwards [ph_rr (cS_meas l w s c) F] with y hy h
  show ‖Near.ph F y‖ₑ ^ 2 = ‖Near.ph (RR (cS_meas l w s c) F) y‖ₑ ^ 2
  rw [hy h]

/-- **The outputs and the sides are bounded on all actual cells**: the outputs by the budget `Θ² Φ` of the input, the sides by the budgets of the main
columns.  The second bound is large; it enters the core estimates only in their absolute errors and through its logarithm. -/
theorem sup_bd (L' : 𝔪.Loc H.w0 p nB S Ac j b Az) (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (LO : (lift H j).Ok HM j b) (hF : InpB 𝔪 Ac j b.Φ)
    {g : 𝒢} {I : GridCell} (hI : I ∈ useC L Rt S Ac g) : s1 L (Near.ph ((lift H j).own g (dpt Rt I))) I ≤ ENNReal.ofReal (b.Θ ^ 2 * b.Φ) ∧
      s1 L (sdC L Rt ((𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H j).own g s)) j) g I) I ≤ ENNReal.ofReal (mSup 𝔪 Dm WΦ b) := by
  have hw := H.w0
  obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
  rw [dpt_cel]
  obtain ⟨x, hx⟩ : ∃ x, x = lpt (cellLeft L Rt) (L.scale Rt.1) s c := ⟨_, rfl⟩
  have hxc : gi (cellLeft L Rt) (L.scale Rt.1) s x = c := by
    rw [hx]
    exact gi_lpt hw s c
  have hAx : Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) := by
    rw [hxc]
    exact hA
  have hxR : x ∈ Ro (cellLeft L Rt) (L.scale Rt.1) := ModeIn.Ok.xR HM (g := g) (s := s) hAx
  have hr := gs_pos hw s
  obtain ⟨a1, a2⟩ := core_amp H L' HM LO hF g s x hAx
  have hvs := vs_sd HM hAx j
  have a3 : ‖RR (cS_meas (cellLeft L Rt) (L.scale Rt.1) s (gi (cellLeft L Rt) (L.scale Rt.1) s x))
      (Vs (((𝔪.mode H.w0 p.K Ac).cat j g).md HM.O HM.w0 ((𝔪.mode H.w0 p.K Ac).gau g).ϑ) ((𝔪.mode H.w0 p.K Ac).ret p.K S g) p.J (1 / 8192)
        (HM.mΨ j) ((𝔪.mode H.w0 p.K Ac).β j g) (stdB p.K s))‖ ^ 2 ≤ b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2 * gs (L.scale Rt.1) s := by
    rw [hvs]
    exact a2
  rw [hxc] at a1 a3
  have n1 : 0 ≤ b.Θ ^ 2 * b.Φ := mul_nonneg (sq_nonneg _) L'.Φ0
  have n2 : 0 ≤ 4 * azB Dm WΦ b := mul_nonneg (by norm_num) (azB_nonneg H L'.Φ0)
  have n3 : 0 ≤ b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- the output at its own depth
  obtain ⟨W, hW⟩ : ∃ W, W = (lift H j).own g s := ⟨_, rfl⟩
  have a0 : ‖RR (cS_meas (cellLeft L Rt) (L.scale Rt.1) s c) W‖ ^ 2 ≤ b.Θ ^ 2 * b.Φ * gs (L.scale Rt.1) s := by
    have e1 : RR (cS_meas (cellLeft L Rt) (L.scale Rt.1) s c) W = Cu (𝔪.loc j).d (cellLeft L Rt) (L.scale Rt.1) s {c} W :=
      RR_congr (cS_meas _ _ s c) (uS_meas _ _ s {c}) (fun _ _ => Iff.rfl) W
    have h3 : ‖Cu (𝔪.loc j).d (cellLeft L Rt) (L.scale Rt.1) s {c} W‖ ≤
        (∑ a, ‖(𝔪.loc j).θ a‖) * ‖Cu (𝔪.loc j).d (cellLeft L Rt) (L.scale Rt.1) s {c} (𝔪.loc j).F‖ := by
      rw [hW]
      exact zfr_loc (𝔪.loc j).hΦ hw (𝔪.loc j).θ (fun a G => (L'.fam a G).inh) (fun a i' => (L'.msk a i').inh) (𝔪.loc j).u (𝔪.loc j).F g s {c}
    have h4 := hF g s x hxR hAx s le_rfl
    rw [hxc] at h4
    rw [e1]
    refine (pow_le_pow_left₀ (norm_nonneg _) (h3.trans (mul_le_mul_of_nonneg_right L'.th (norm_nonneg _))) 2).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  -- from a bound of the energy on the cell to the normalized size
  have key : ∀ {f : ℝ → ℂ} {A : ℝ}, 0 ≤ A → ∫⁻ y in cS (cellLeft L Rt) (L.scale Rt.1) s c, ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal (A * gs (L.scale Rt.1) s) →
      s1 L f (Near.cel L Rt s c) ≤ ENNReal.ofReal A := by
    intro f A hA0 h
    have e : cellInterval L (Near.cel L Rt s c) = cS (cellLeft L Rt) (L.scale Rt.1) s c := Set.ext fun y => Near.cel_iff L Rt s c y
    rw [s1_eq, e, cel_scale]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul hA0]
    exact h
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Vs (((𝔪.mode H.w0 p.K Ac).cat j g).md HM.O HM.w0 ((𝔪.mode H.w0 p.K Ac).gau g).ϑ) ((𝔪.mode H.w0 p.K Ac).ret p.K S g) p.J
    (1 / 8192) (HM.mΨ j) ((𝔪.mode H.w0 p.K Ac).β j g) (stdB p.K s) := ⟨_, rfl⟩
  obtain ⟨Zl, hZl⟩ : ∃ Zl, Zl = (lift H j).Z g ((stdS p.K).ub (stdB p.K s)) := ⟨_, rfl⟩
  have b0 := (ph_cell_sq s c W).trans (ENNReal.ofReal_le_ofReal a0)
  have b1 : ∫⁻ y in cS (cellLeft L Rt) (L.scale Rt.1) s c, ‖Near.ph Zl y‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * azB Dm WΦ b * gs (L.scale Rt.1) s) := by
    rw [hZl]
    exact (ph_cell_sq s c _).trans (ENNReal.ofReal_le_ofReal a1)
  have b2 : ∫⁻ y in cS (cellLeft L Rt) (L.scale Rt.1) s c, ‖Near.ph Q y‖ₑ ^ 2 ≤
      ENNReal.ofReal (b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2 * gs (L.scale Rt.1) s) := by
    rw [hQ]
    exact (ph_cell_sq s c _).trans (ENNReal.ofReal_le_ofReal a3)
  constructor
  · rw [← hW]
    exact key n1 b0
  · refine key (mul_nonneg (by norm_num) (add_nonneg (add_nonneg n1 n2) n3)) ?_
    have m1 : Measurable fun y => ‖Near.ph W y‖ₑ ^ 2 := (Near.ph_ok W).1.enorm.pow_const 2
    have m2 : Measurable fun y => ‖Near.ph Zl y‖ₑ ^ 2 := (Near.ph_ok Zl).1.enorm.pow_const 2
    have m3 : Measurable fun y => ‖Near.ph Q y‖ₑ ^ 2 := (Near.ph_ok Q).1.enorm.pow_const 2
    have h5 : ∫⁻ y in cS (cellLeft L Rt) (L.scale Rt.1) s c, ‖sdC L Rt ((𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H j).own g s)) j) g (Near.cel L Rt s c) y‖ₑ ^ 2 ≤
        ∫⁻ y in cS (cellLeft L Rt) (L.scale Rt.1) s c, 3 * (‖Near.ph W y‖ₑ ^ 2 + ‖Near.ph Zl y‖ₑ ^ 2 + ‖Near.ph Q y‖ₑ ^ 2) := by
      refine lintegral_mono_ae ((ae_restrict_iff' (cS_meas _ _ s c)).2 ?_)
      filter_upwards [use_split LO W g s hA, Near.ph_sub W ((lift H j).fz p.K g s)] with y k1 k2 hy
      have hy' : gi (cellLeft L Rt) (L.scale Rt.1) s y = c := hy
      have hAy : (𝔪.mode H.w0 p.K Ac).Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s y) := by
        rw [hy']
        exact hA
      have k3 := k1 hy'
      rw [k2, ← hZl, ← hQ] at k3
      have k4 : sdC L Rt ((𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H j).own g s)) j) g (Near.cel L Rt s c) y = Near.ph W y + -Near.ph Zl y + Near.ph Q y := by
        have k5 : sdC L Rt ((𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H j).own g s)) j) g (Near.cel L Rt s c) y =
            Near.ph ((lift H j).own g s) y - (𝔪.mode H.w0 p.K Ac).A HM g s y j y := by
          rw [sdC_cel]
          unfold cut1 ModeIn.sdP
          rw [if_pos hy', if_pos hAy]
        rw [k5, ← hW, k3]
        ring
      rw [k4]
      refine (three_sq _ _ _).trans (le_of_eq ?_)
      rw [enorm_neg]
    refine h5.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_right _ m3, lintegral_add_right _ m2]
    have h6 := mul_le_mul_right (add_le_add (add_le_add b0 b1) b2) (3 : ℝ≥0∞)
    refine h6.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg n1 hr.le) (mul_nonneg n2 hr.le),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg n1 hr.le) (mul_nonneg n2 hr.le)) (mul_nonneg n3 hr.le), ← ENNReal.ofReal_ofNat 3,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    unfold mSup
    ring

end Sup

end MSrc

end

end TrilinearHilbert.Manuscript.Core

/-!
# The basic rolling role

In a pattern with a rolling argument the root function of this argument depends on the depth: on the cells of depth `s` it is the difference
`U_s` of the delayed and the current fit.  The whole output of this role is a side.  Its square budget has two parts:

* `roll_bess`, **`roll_total`** — at one depth the outputs of all groups are jointly Bessel, so the budget is at most `2 Θ²` times the sum over the
  depths of the energies of `U_s` on the actual cells;
* `int_eq`, `emt_sq`, **`roll_in`** — this sum is at most `K |R|`, by the rolling square estimate (Section 5.3);
* `two_four`, **`roll_cell`**, `roll_sup` — the outputs are bounded on every actual cell;
* `roll_sub`, **`att_roll`**, `att_roll_two` — the rolling argument of a segment, read below the root of an attempt.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Sepd Zg pf pf_nest PP_Cu Cu uS uS_meas RR_congr RR_sq RR_le act_le ball_one avg_rows cell_energy)
open Catalog (act)
open LocalFit (ca cr cr_pos)
open Decomposition (ν0)
open VonNeumann (nrm)
open Sec7 (emt emt_eq glu glu_on glu_mem int_resc cell_gen)
open Near (Ok2 s1 s1_eq cel cel_iff dpt dpt_cel)
open scoped Classical ENNReal

noncomputable section

/-! ### One depth -/

section Bessel

variable {d : ℕ} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))

/-- **The outputs of all groups at one depth**, for any input `F`. -/
theorem roll_bess (hw : 0 < w) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ) {bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)}
    {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)} (hmk : ∀ a j h m, mk a j h (m / 2) ⊆ mk a j (h + 1) m) {Use : 𝒢 → ℕ → ℤ → Prop}
    {Sep : ℕ → Fin d → Fin d → Prop} {B W τ Dm : ℝ} (hS : ∀ a, Sepd l w birth φ α (bm a) Use Sep B W τ Dm) (u : 𝒜 → List (ℕ × Bool)) (F : LV d l w)
    (s : ℕ) {E : 𝒢 → Set ℤ} (hE : ∀ g, ∀ c ∈ E g, Use g s c) {A : Set ℤ} (hA : ∀ g, E g ⊆ A) :
    ∑ g, ‖Cu d l w s (E g) (Zfr hΦ θ bm mk u F g s)‖ ^ 2 ≤ (∑ a, ‖θ a‖) ^ 2 * (2 * ‖Cu d l w s A F‖ ^ 2) := by
  obtain ⟨F', hF'⟩ : ∃ F', F' = Cu d l w s A F := ⟨_, rfl⟩
  have h1 : ∀ a g, Cu d l w s (E g) (Zg hΦ (bm a) (mk a) (u a) F g s) =
      Cu d l w s (E g) (PP hΦ (bm a g) s (act (pf hΦ (mk a) s) (u a) F')) := by
    intro a g
    have e1 : PP hΦ (bm a g) s (act (pf hΦ (mk a) s) (u a) F') = Cu d l w s A (Zg hΦ (bm a) (mk a) (u a) F g s) := by
      rw [hF', act_cu hΦ hw (mk a) s A F (u a), PP_Cu hΦ (bm a g) hw le_rfl A _]
      rfl
    rw [e1]
    exact (RR_sup (uS_meas l w s (E g)) (uS_meas l w s A) (fun x _ hx => hA g hx) _).symm
  have h2 : ∀ a, ∑ g, ‖Cu d l w s (E g) (Zg hΦ (bm a) (mk a) (u a) F g s)‖ ^ 2 ≤ 2 * ‖F'‖ ^ 2 := by
    intro a
    have e2 : ∑ g, ‖Cu d l w s (E g) (Zg hΦ (bm a) (mk a) (u a) F g s)‖ ^ 2 =
        ∑ g, ‖Cu d l w s (E g) (PP hΦ (bm a g) s (act (pf hΦ (mk a) s) (u a) F'))‖ ^ 2 := sum_congr rfl fun g _ => by rw [h1 a g]
    rw [e2]
    refine (ball_one hw hΦ (hS a) hE (act (pf hΦ (mk a) s) (u a) F')).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (act_le (pf_nest hΦ hw (hmk a)) s F' (u a)) 2) zero_le_two
  have h3 := avg_rows θ h2
  rw [hF'] at h3
  refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) h3
  have e : Cu d l w s (E g) (Zfr hΦ θ bm mk u F g s) = ∑ a, θ a • Cu d l w s (E g) (Zg hΦ (bm a) (mk a) (u a) F g s) := by
    unfold Zfr
    rw [map_sum]
    exact sum_congr rfl fun a _ => map_smul _ _ _
  rw [e]

end Bessel

/-! ### The outputs along the paths -/

section Outputs

variable {l w : ℝ} {𝒢 : Type*}

/-- **The output of a rolling role** at the depth `s`; the input `U s` is the one of this depth. -/
def LocIn.rlO (𝔏 : LocIn l w 𝒢) (U : ℕ → LV 𝔏.d l w) (g : 𝒢) (s : ℕ) : LV 𝔏.d l w := Zfr 𝔏.hΦ 𝔏.θ 𝔏.bm 𝔏.mkf 𝔏.u (U s) g s

/-- The output of a rolling role at the actual uses, as a side. -/
def LocIn.rlP (𝔏 : LocIn l w 𝒢) (U : ℕ → LV 𝔏.d l w) (S : Finset ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (g : 𝒢) (s : ℕ) (y : ℝ) : ℂ :=
  if s ∈ S ∧ Ac g s (gi l w s y) then Near.ph (𝔏.rlO U g s) y else 0

/-- The actual cells of the depth `s`. -/
def actC (Ac : 𝒢 → ℕ → ℤ → Prop) (s : ℕ) : Set ℤ := {c | ∃ g, Ac g s c}

variable {𝔏 : LocIn l w 𝒢} {U : ℕ → LV 𝔏.d l w} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}

theorem rlP_side : PSide S (𝔏.rlP U S Ac) where
  ms := fun g s => by
    by_cases hs : s ∈ S
    · obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ → ℂ, G = fun (c : ℤ) y => if s ∈ S ∧ Ac g s c then Near.ph (𝔏.rlO U g s) y else 0 := ⟨_, rfl⟩
      have h1 : ∀ c, Measurable (G c) := by
        intro c
        rw [hG]
        by_cases h : s ∈ S ∧ Ac g s c
        · have e : (fun y => if s ∈ S ∧ Ac g s c then Near.ph (𝔏.rlO U g s) y else 0) = Near.ph (𝔏.rlO U g s) := funext fun y => if_pos h
          show Measurable fun y => if s ∈ S ∧ Ac g s c then Near.ph (𝔏.rlO U g s) y else 0
          rw [e]
          exact (Near.ph_ok _).1
        · have e : (fun y => if s ∈ S ∧ Ac g s c then Near.ph (𝔏.rlO U g s) y else 0) = fun _ => 0 := funext fun y => if_neg h
          show Measurable fun y => if s ∈ S ∧ Ac g s c then Near.ph (𝔏.rlO U g s) y else 0
          rw [e]
          exact measurable_const
      have h2 := path_meas l w s h1
      rw [hG] at h2
      exact h2
    · have e : 𝔏.rlP U S Ac g s = fun _ => 0 := funext fun y => if_neg fun h => hs h.1
      rw [e]
      exact measurable_const
  van := fun g s hs y => if_neg fun h => hs h.1

/-- On an actual cell the side is the whole output. -/
theorem rlP_whole {g : 𝒢} {s : ℕ} {c : ℤ} (hs : s ∈ S) (hA : Ac g s c) (y : ℝ) (hy : gi l w s y = c) :
    𝔏.rlP U S Ac g s y = Near.ph (𝔏.rlO U g s) y := by
  have h : s ∈ S ∧ Ac g s (gi l w s y) := ⟨hs, by
    rw [hy]
    exact hA⟩
  exact if_pos h

/-- **The square budget of a rolling role**, in terms of the energies of the inputs on the actual cells. -/
theorem roll_total [Fintype 𝒢] (hw : 0 < w) (hmk : ∀ a j h m, 𝔏.mkf a j h (m / 2) ⊆ 𝔏.mkf a j (h + 1) m)
    (hS : ∃ (Sep : ℕ → Fin 𝔏.d → Fin 𝔏.d → Prop) (B W τ Dm : ℝ), ∀ a, Sepd l w 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ (𝔏.bm a) 𝔏.Use Sep B W τ Dm) {Θ : ℝ}
    (hθ : ∑ a, ‖𝔏.θ a‖ ≤ Θ) (hU : ∀ g s c, Ac g s c → 𝔏.Use g s c) {Q : ℝ}
    (hQ : ∑ s ∈ S, ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 ≤ Q) :
    ∑ g, ∑ s ∈ S, ∫⁻ y, ‖𝔏.rlP U S Ac g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * Θ ^ 2 * Q) := by
  obtain ⟨Sep, B, W, τ, Dm, hS⟩ := hS
  have h0 : 0 ≤ ∑ a, ‖𝔏.θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ∀ g s, ∫⁻ y, ‖𝔏.rlP U S Ac g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO U g s)‖ ^ 2) := by
    intro g s
    refine le_trans (lintegral_mono_ae ?_) (Near.ph_sq _)
    filter_upwards [Near.ph_cut s {c | Ac g s c} (𝔏.rlO U g s)] with y k1
    by_cases h : s ∈ S ∧ Ac g s (gi l w s y)
    · have e : 𝔏.rlP U S Ac g s y = Near.ph (𝔏.rlO U g s) y := if_pos h
      rw [e, k1 h.2]
    · have e : 𝔏.rlP U S Ac g s y = 0 := if_neg h
      rw [e, enorm_zero, zero_pow two_ne_zero]
      exact bot_le
  have h2 : ∀ s, ∑ g, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO U g s)‖ ^ 2 ≤ 2 * Θ ^ 2 * ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 := by
    intro s
    refine (roll_bess 𝔏.hΦ hw 𝔏.θ hmk hS 𝔏.u (U s) s (E := fun g => {c | Ac g s c}) (fun g c hc => hU g s c hc) (A := actC Ac s)
      fun g c hc => ⟨g, hc⟩).trans ?_
    have h3 := pow_le_pow_left₀ h0 hθ 2
    have h4 : 0 ≤ 2 * ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right h3 h4).trans (le_of_eq ?_)
    ring
  refine (sum_le_sum fun g _ => sum_le_sum fun s _ => h1 g s).trans ?_
  have e : ∑ g, ∑ s ∈ S, ENNReal.ofReal (‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO U g s)‖ ^ 2) =
      ENNReal.ofReal (∑ g, ∑ s ∈ S, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO U g s)‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun g _ => sum_nonneg fun s _ => sq_nonneg _]
    exact sum_congr rfl fun g _ => (ENNReal.ofReal_sum_of_nonneg fun s _ => sq_nonneg _).symm
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sum_comm]
  refine (sum_le_sum fun s _ => h2 s).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hQ (mul_nonneg zero_le_two (sq_nonneg _))

/-- **The output of a rolling role on one cell** is bounded by its input there. -/
theorem roll_cell (hw : 0 < w) (hbm : ∀ a G h m, 𝔏.bm a G h (m / 2) ⊆ 𝔏.bm a G (h + 1) m) (hmk : ∀ a j h m, 𝔏.mkf a j h (m / 2) ⊆ 𝔏.mkf a j (h + 1) m)
    {Θ : ℝ} (hθ : ∑ a, ‖𝔏.θ a‖ ≤ Θ) (g : 𝒢) (s : ℕ) (c : ℤ) {Q : ℝ} (hQ : ‖Cu 𝔏.d l w s {c} (U s)‖ ^ 2 ≤ Q) :
    ‖Cu 𝔏.d l w s {c} (𝔏.rlO U g s)‖ ^ 2 ≤ Θ ^ 2 * Q := by
  have h0 : 0 ≤ ∑ a, ‖𝔏.θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ‖Cu 𝔏.d l w s {c} (𝔏.rlO U g s)‖ ≤ (∑ a, ‖𝔏.θ a‖) * ‖Cu 𝔏.d l w s {c} (U s)‖ := zfr_loc 𝔏.hΦ hw 𝔏.θ hbm hmk 𝔏.u (U s) g s {c}
  refine (pow_le_pow_left₀ (norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hQ (sq_nonneg _)

end Outputs

/-! ### The rolling inputs -/

section Inputs

variable {a r : ℝ}

/-- The mean square of the normalized function, as an integral over the interval. -/
theorem int_eq {A s : ℝ} (hs : 0 < s) (f : ℝ → ℂ) : s * ∫ t, ‖nrm A s f t‖ ^ 2 ∂ν0 = ∫ x in Set.Ico A (A + s), ‖f x‖ ^ 2 := by
  have k := int_resc hs A fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)
  have k1 : ∫ t, ((‖f (A + s * t)‖ ^ 2 : ℝ) : ℂ) ∂ν0 = ((∫ t, ‖f (A + s * t)‖ ^ 2 ∂ν0 : ℝ) : ℂ) := integral_complex_ofReal
  have k2 : ∫ x in Set.Ico A (A + s), ((‖f x‖ ^ 2 : ℝ) : ℂ) = ((∫ x in Set.Ico A (A + s), ‖f x‖ ^ 2 : ℝ) : ℂ) := integral_complex_ofReal
  have k3 : ((∫ t, ‖f (A + s * t)‖ ^ 2 ∂ν0 : ℝ) : ℂ) = ((s⁻¹ : ℝ) : ℂ) * ((∫ x in Set.Ico A (A + s), ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← k1, ← k2]
    exact k
  rw [← Complex.ofReal_mul] at k3
  have k4 : ∫ t, ‖f (A + s * t)‖ ^ 2 ∂ν0 = s⁻¹ * ∫ x in Set.Ico A (A + s), ‖f x‖ ^ 2 := Complex.ofReal_injective k3
  show s * ∫ t, ‖f (A + s * t)‖ ^ 2 ∂ν0 = _
  rw [k4, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

/-- **The energy of the vector function of an input on a cell.** -/
theorem emt_sq (hr : 0 < r) {f : ℝ → ℂ} (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro a r))) (n : ℕ) {c : ℤ}
    (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ n)) (d : ℕ) :
    ‖RR (cS_meas a r n c) (emt d a r f)‖ ^ 2 = ∫ x in Set.Ico (lpt a r n c) (lpt a r n c + gs r n), ‖f x‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hc
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have hm : m < 2 ^ n := by exact_mod_cast h2
  have e0 : cS a r n (m : ℤ) ∩ Ro a r = Set.Ico (lpt a r n (m : ℤ)) (lpt a r n (m : ℤ) + gs r n) := by
    have h3 : cS a r n (m : ℤ) ⊆ Ro a r := Modes.cell_root hr (lpt_root hr hm) (gi_lpt hr n (m : ℤ))
    rw [Set.inter_eq_left.2 h3]
    exact Modes.cell_eq hr n (m : ℤ)
  rw [emt_eq hf, RR_sq (cS_meas a r n (m : ℤ)) (emb d hf), ← e0, ← Measure.restrict_restrict (cS_meas a r n (m : ℤ)),
    ← integral_indicator (cS_meas a r n (m : ℤ))]
  refine integral_congr_ae ?_
  filter_upwards [emb_ae (d := d) hf] with y hy
  by_cases hyc : y ∈ cS a r n (m : ℤ)
  · rw [Set.indicator_of_mem hyc, Set.indicator_of_mem hyc, hy, embL_norm_sq]
  · rw [Set.indicator_of_notMem hyc, Set.indicator_of_notMem hyc]

variable {f : ℝ → ℂ} {L : Bool → List Bool → List (ℝ → ℂ)} {B : ℝ} {Q : ℕ}

/-- The rolling differences are square integrable on the root. -/
theorem rol_root (hB : 1 ≤ B) (hL : Lists L B Q) (K : ℕ) (u : List Bool) :
    MemLp (rol a r f L K u) 2 ((volume : Measure ℝ).restrict (Ro a r)) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ro a r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ico_lt_top⟩
  obtain ⟨C, hC⟩ := dlL_bound (a := a) (r := r) (f := f) hL hB K u
  obtain ⟨C', hC'⟩ := dlL_bound (a := a) (r := r) (f := f) hL hB 0 u
  refine MemLp.of_bound (rol_meas hL u).aestronglyMeasurable (C + C') (ae_of_all _ fun y => ?_)
  exact (norm_sub_le _ _).trans (add_le_add (hC _) (hC' _))

/-- The energy of a glued function on a cell. -/
theorem glu_sq (hr : 0 < r) {v : List Bool → ℝ → ℂ} (hv : ∀ u, MemLp (v u) 2 ((volume : Measure ℝ).restrict (Ro a r))) (s : ℕ) {c : ℤ}
    (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) (d : ℕ) : ‖RR (cS_meas a r s c) (emt d a r (glu a r s v))‖ ^ 2 =
      cr r (wd s c) * ∫ t, ‖nrm (ca a r (wd s c)) (cr r (wd s c)) (v (wd s c)) t‖ ^ 2 ∂ν0 := by
  obtain ⟨g1, g2⟩ := cell_gen (a := a) (r := r) hc
  rw [emt_sq hr (glu_mem hr s hv) s hc d, g1, g2, int_eq (cr_pos hr _)]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  have h1 : glu a r (wd s c).length v x = v (wd s c) x := glu_on hr v hx
  rw [wd_length] at h1
  show ‖glu a r s v x‖ ^ 2 = ‖v (wd s c) x‖ ^ 2
  rw [h1]

/-- **The rolling inputs of all depths** have energy at most `K |R|`. -/
theorem roll_in (hr : 0 < r) (mf : Measurable f) (hB : 1 ≤ B) (hL : Lists L B Q) (h1 : eLpNorm (LocalFit.nw a r [] f) 2 ν0 ≤ 1) (K : ℕ)
    (S : Finset ℕ) (A : ℕ → Set ℤ) (d : ℕ) :
    ∑ s ∈ S, ‖Cu d a r s (A s) (emt d a r (glu a r s fun u => rol a r f L K u))‖ ^ 2 ≤ K * r := by
  obtain ⟨F, hF⟩ : ∃ F : List Bool → ℝ, F = fun u => cr r u * ∫ t, ‖LocalFit.nw a r u (rol a r f L K u) t‖ ^ 2 ∂ν0 := ⟨_, rfl⟩
  have hv := fun u => rol_root (a := a) (r := r) (f := f) hB hL K u
  have h2 : ∀ s, ‖Cu d a r s (A s) (emt d a r (glu a r s fun u => rol a r f L K u))‖ ^ 2 ≤ ∑ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), F (wd s c) := by
    intro s
    refine (pow_le_pow_left₀ (norm_nonneg _) (RR_le (uS_meas a r s (A s)) (emt d a r (glu a r s fun u => rol a r f L K u))) 2).trans ?_
    rw [← cell_energy hr s]
    refine le_of_eq (sum_congr rfl fun c hc => ?_)
    rw [glu_sq hr hv s hc d, hF]
  -- all words of the depths in `S`
  obtain ⟨T, hT⟩ : ∃ T : Finset (Σ _ : ℕ, ℤ), T = S.sigma fun s => Finset.Ico (0 : ℤ) (2 ^ s) := ⟨_, rfl⟩
  have hinj : ∀ x ∈ T, ∀ y ∈ T, wd x.1 x.2 = wd y.1 y.2 → x = y := by
    rintro ⟨s, c⟩ hx ⟨s', c'⟩ hy h
    rw [hT] at hx hy
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 (mem_sigma.1 hx).2
    obtain ⟨b1, b2⟩ := Finset.mem_Ico.1 (mem_sigma.1 hy).2
    have h' : wd s c = wd s' c' := h
    have e1 : s = s' := by
      have h3 := congrArg List.length h'
      rwa [wd_length, wd_length] at h3
    subst e1
    have e2 : c = c' := by
      have h3 := congrArg lIdx h'
      rwa [lIdx_wd s a1 a2, lIdx_wd s b1 b2] at h3
    rw [e2]
  have h4 : ∑ s ∈ S, ∑ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), F (wd s c) = ∑ u ∈ T.image fun x => wd x.1 x.2, F u := by
    rw [sum_image hinj, hT]
    exact (sum_sigma S (fun s => Finset.Ico (0 : ℤ) (2 ^ s)) fun x : Σ _ : ℕ, ℤ => F (wd x.1 x.2)).symm
  refine (sum_le_sum fun s _ => h2 s).trans ?_
  rw [h4, hF]
  refine (rolling_cells hr mf hB hL (LocalFit.mem_of_two h1) K _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
  calc r * ∫ y, ‖LocalFit.nw a r [] f y‖ ^ 2 ∂ν0 ≤ r * 1 := mul_le_mul_of_nonneg_left (LocalFit.sq_of_two h1) hr.le
    _ = r := mul_one r

/-- A normalized norm at most two gives the mean square at most four. -/
theorem two_four {G : ℝ → ℂ} (h : eLpNorm G 2 ν0 ≤ 2) : ∫ y, ‖G y‖ ^ 2 ∂ν0 ≤ 4 := by
  have h1 : eLpNorm ((1 / 2 : ℂ) • G) 2 ν0 ≤ 1 := by
    rw [eLpNorm_const_smul]
    have e : ‖(1 / 2 : ℂ)‖ₑ = ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_norm]
      congr 1
      norm_num
    rw [e]
    refine (mul_le_mul_right h _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h2 := LocalFit.sq_of_two h1
  have h3 : ∫ y, ‖((1 / 2 : ℂ) • G) y‖ ^ 2 ∂ν0 = 1 / 4 * ∫ y, ‖G y‖ ^ 2 ∂ν0 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show ‖(1 / 2 : ℂ) * G y‖ ^ 2 = 1 / 4 * ‖G y‖ ^ 2
    have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, mul_pow, e]
    norm_num
  rw [h3] at h2
  linarith

/-- **The rolling input on one cell.** -/
theorem roll_sup (hr : 0 < r) {v : List Bool → ℝ → ℂ} (hv : ∀ u, MemLp (v u) 2 ((volume : Measure ℝ).restrict (Ro a r))) (s : ℕ) {c : ℤ}
    (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) (d : ℕ) (h : eLpNorm (LocalFit.nw a r (wd s c) (v (wd s c))) 2 ν0 ≤ 2) :
    ‖Cu d a r s {c} (emt d a r (glu a r s v))‖ ^ 2 ≤ 4 * gs r s := by
  have e : Cu d a r s {c} (emt d a r (glu a r s v)) = RR (cS_meas a r s c) (emt d a r (glu a r s v)) :=
    RR_congr (uS_meas a r s {c}) (cS_meas a r s c) (fun _ _ => Iff.rfl) _
  rw [e, glu_sq hr hv s hc d, (cell_gen (a := a) (r := r) hc).2, mul_comm]
  exact mul_le_mul_of_nonneg_right (two_four h) (cr_pos hr _).le

/-- **The rolling argument below the root of an attempt** is the rolling argument of the restricted lists. -/
theorem roll_sub (a r : ℝ) (f : ℝ → ℂ) (L : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (u₀ u : List Bool) :
    rol a r f L K (u ++ u₀) = rol (ca a r u₀) (cr r u₀) f (Lsub L u₀) K u := by
  funext y
  show dlL a r f L K (u ++ u₀) y - dlL a r f L 0 (u ++ u₀) y =
    dlL (ca a r u₀) (cr r u₀) f (Lsub L u₀) K u y - dlL (ca a r u₀) (cr r u₀) f (Lsub L u₀) 0 u y
  rw [dlL_sub, dlL_sub]

end Inputs

/-! ### The rolling argument of an attempt -/

section Attempt

variable {c0 C0 qe Λ η : ℝ} {g K N : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)}
  {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)}
  {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {p : Fin 3} {i : Fin 4}

/-- The rolling argument of a role is a rolling difference of one of the two high inputs. -/
theorem arg_roll (h : Sec10.rl p i) (v : List Bool) :
    (i = 2 ∧ Sec10.arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v = rol (cellLeft L V) (L.scale V.1) (f 2) L₂ K v) ∨
      (i = 3 ∧ Sec10.arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v = rol (cellLeft L V) (L.scale V.1) (f 3) L₃ K v) := by
  have e : Sec10.arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v = Sec10.rar (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v := if_pos h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl ⟨h1, e.trans (if_pos h1)⟩
  · refine Or.inr ⟨h1, e.trans (if_neg ?_)⟩
    rw [h1]
    decide

/-- **The rolling inputs of an attempt** have energy at most `K |Q|` over all depths below the root `Q`. -/
theorem att_roll (hs : Sec10.SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (h : Sec10.rl p i) (hQ : cellInterval L Q ⊆ cellInterval L V)
    (hG : Sec10.wo L V Q ∈ G) (S : Finset ℕ) (A : ℕ → Set ℤ) (d : ℕ) :
    ∑ s ∈ S, ‖Cu d (cellLeft L Q) (L.scale Q.1) s (A s) (emt d (cellLeft L Q) (L.scale Q.1) (glu (cellLeft L Q) (L.scale Q.1) s fun u =>
      Sec10.arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i (u ++ Sec10.wo L V Q)))‖ ^ 2 ≤ K * L.scale Q.1 := by
  have hB : (1 : ℝ) ≤ Real.exp K := Real.one_le_exp (Nat.cast_nonneg K)
  have key : ∀ {h : ℝ → ℂ} {L' : Bool → List Bool → List (ℝ → ℂ)} {Q' : ℕ}, Measurable h → Lists L' (Real.exp K) Q' →
      eLpNorm (LocalFit.nw (cellLeft L V) (L.scale V.1) (Sec10.wo L V Q) h) 2 ν0 ≤ 1 →
      ∑ s ∈ S, ‖Cu d (cellLeft L Q) (L.scale Q.1) s (A s) (emt d (cellLeft L Q) (L.scale Q.1) (glu (cellLeft L Q) (L.scale Q.1) s fun u =>
        rol (cellLeft L V) (L.scale V.1) h L' K (u ++ Sec10.wo L V Q)))‖ ^ 2 ≤ K * L.scale Q.1 := by
    intro h L' Q' mh hL h1
    have e : (fun u => rol (cellLeft L V) (L.scale V.1) h L' K (u ++ Sec10.wo L V Q)) =
        fun u => rol (cellLeft L Q) (L.scale Q.1) h (Lsub L' (Sec10.wo L V Q)) K u := funext fun u => by
      rw [roll_sub, Sec10.ca_wo hQ, Sec10.cr_wo hQ]
    have h2 : eLpNorm (LocalFit.nw (cellLeft L Q) (L.scale Q.1) [] h) 2 ν0 ≤ 1 := by
      have e1 : cr (L.scale Q.1) [] = L.scale Q.1 := by
        unfold LocalFit.cr
        rw [List.length_nil, pow_zero, mul_one]
      have e2 : LocalFit.nw (cellLeft L Q) (L.scale Q.1) [] h = LocalFit.nw (cellLeft L V) (L.scale V.1) (Sec10.wo L V Q) h := by
        show nrm (cellLeft L Q) (cr (L.scale Q.1) []) h =
          nrm (ca (cellLeft L V) (L.scale V.1) (Sec10.wo L V Q)) (cr (L.scale V.1) (Sec10.wo L V Q)) h
        rw [e1, Sec10.ca_wo hQ, Sec10.cr_wo hQ]
      rw [e2]
      exact h1
    rw [e]
    exact roll_in (L.scale_pos Q.1) mh hB (hL.sub (Sec10.wo L V Q)) h2 K S A d
  have hor : i = 2 ∨ i = 3 := h.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  rcases hor with rfl | rfl
  · have e : (fun u => Sec10.arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p 2 (u ++ Sec10.wo L V Q)) =
        fun u => rol (cellLeft L V) (L.scale V.1) (f 2) L₂ K (u ++ Sec10.wo L V Q) := funext fun u =>
      (arg_roll h (u ++ Sec10.wo L V Q)).elim (fun h => h.2) fun h => absurd h.1 (by decide)
    rw [e]
    exact key (hs.data.meas 2) hs.data.h₂ (hs.data.two 2 _ hG)
  · have e : (fun u => Sec10.arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p 3 (u ++ Sec10.wo L V Q)) =
        fun u => rol (cellLeft L V) (L.scale V.1) (f 3) L₃ K (u ++ Sec10.wo L V Q) := funext fun u =>
      (arg_roll h (u ++ Sec10.wo L V Q)).elim (fun h => absurd h.1 (by decide)) fun h => h.2
    rw [e]
    exact key (hs.data.meas 3) hs.data.h₃ (hs.data.two 3 _ hG)

/-- The rolling argument has normalized `L²` norm at most two on the cells of the segment. -/
theorem att_roll_two (hs : Sec10.SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (h : Sec10.rl p i) {v : List Bool} (hv : v ∈ G) :
    eLpNorm (LocalFit.nw (cellLeft L V) (L.scale V.1) v (Sec10.arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v)) 2 ν0 ≤ 2 := by
  have hB : (1 : ℝ) ≤ Real.exp K := Real.one_le_exp (Nat.cast_nonneg K)
  rcases arg_roll (L := L) (V := V) (f := f) (G := G) (M := M) (M' := M') (L₂ := L₂) (L₃ := L₃) (K := K) h v with ⟨_, e⟩ | ⟨_, e⟩
  · rw [e]
    exact Bands.rol_two hB hs.data.h₂ (hs.data.two 2 v hv) (hs.data.d₂ v hv)
  · rw [e]
    exact Bands.rol_two hB hs.data.h₃ (hs.data.two 3 v hv) (hs.data.d₃ v hv)

end Attempt

end

end TrilinearHilbert.Manuscript.Core

/-!
# The sides as vector functions, and Lemma 7.4

For the terms with exactly two sides Section 7 works with vector functions on the root.  The side of a basic role at the depth `s` of the block `i` is
the rolling difference of the output between the start of the block and `s`, plus a function which depends only on the block.  The latter is the frozen
output minus the core part; it contains the error of the lift and the linear-side modes.  This is exactly the form of the basic-`B` slot of Lemma 7.4.

* `ph_add`, `ph_emt`, `emt_energy` — physical coordinates and energies of the functions `(f, 0)`;
* `ModeIn.Ab`, `blkW`, `linF`, **`lin_ae`** — the function which depends only on the block;
* **`lin_energy`** — its square budget: the error of the lift and Proposition 8.9;
* `sideV`, **`side_vec`** — the side as a vector function; its physical coordinate on the actual cells is the side of `Section08/Sides.lean`;
* **`side_basicB`**, **`side_basicU`** — the hypotheses `SideC` of Lemma 7.4 for the basic roles and for the rolling role;
* **`std_blocks`** — the geometry of the blocks.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Sepd Zg Cu uS uS_meas vwD varB_73 VarB SideC Blocks Ov)
open Sec7 (emt emt_eq)
open scoped Classical ENNReal

noncomputable section

/-! ### Vector functions without private coordinates -/

section Vectors

variable {d : ℕ} {l w : ℝ}

theorem ph_add (F G : LV d l w) : ∀ᵐ y ∂(volume : Measure ℝ), Near.ph (F + G) y = Near.ph F y + Near.ph G y := by
  filter_upwards [Near.ph_sub (F + G) G] with y hy
  rw [add_sub_cancel_right] at hy
  rw [hy]
  ring

theorem ph_emt {f : ℝ → ℂ} (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w))) :
    ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ro l w → Near.ph (emt d l w f) y = f y := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  rw [emt_eq hf]
  filter_upwards [phys_ae hI (emb d hf), (ae_restrict_iff' hI).1 (emb_ae (d := d) hf)] with y k1 k2 hR
  show physL (I := Ro l w) measurableSet_Ico d (emb d hf) y = f y
  rw [k1, Set.indicator_of_mem hR, k2 hR, embL_apply, e0_zero, mul_one]

theorem emt_energy {f : ℝ → ℂ} (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w))) :
    ENNReal.ofReal (‖emt d l w f‖ ^ 2) = ∫⁻ y in Ro l w, ‖f y‖ₑ ^ 2 := by
  rw [emt_eq hf, ← lv_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [emb_ae (d := d) hf] with y hy
  show ENNReal.ofReal (‖emb d hf y‖ ^ 2) = ‖f y‖ₑ ^ 2
  rw [hy, embL_norm_sq, Near.ofReal_nsq]

end Vectors

/-! ### The function which depends only on the block -/

section Block

variable {d' : ℕ} {Prim : Type*} {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔦 : ModeIn d' Prim l w 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ}

/-- The core part of the role `j` in the block `i`. -/
def ModeIn.Ab (𝔦 : ModeIn d' Prim l w 𝒢) (H : 𝔦.Ok p X nB S) (g : 𝒢) (i : ℕ) (x : ℝ) (j : Fin 4) (y : ℝ) : ℂ :=
  ∑ m ∈ coreM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) i x ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list i),
    𝔦.β j g i (gi l w ((stdS p.K).vb i) x) m * 𝔦.φ j y m

/-- The actual cells of the block `i`. -/
def blkW (l w : ℝ) (S : Finset ℕ) (K : ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (g : 𝒢) (i : ℕ) : Set ℝ :=
  ⋃ s ∈ S.filter (fun s => stdB K s = i), uS l w s {c | Ac g s c}

omit [Fintype 𝒢] in
theorem mem_blkW {K : ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {g : 𝒢} {i : ℕ} {y : ℝ} :
    y ∈ blkW l w S K Ac g i ↔ ∃ s ∈ S, stdB K s = i ∧ Ac g s (gi l w s y) := by
  unfold blkW
  constructor
  · intro h
    obtain ⟨s, hs, h1⟩ := Set.mem_iUnion₂.1 h
    exact ⟨s, (mem_filter.1 hs).1, (mem_filter.1 hs).2, h1⟩
  · rintro ⟨s, hs, h1, h2⟩
    exact Set.mem_iUnion₂.2 ⟨s, mem_filter.2 ⟨hs, h1⟩, h2⟩

omit [Fintype 𝒢] in
theorem blkW_meas (K : ℕ) (Ac : 𝒢 → ℕ → ℤ → Prop) (g : 𝒢) (i : ℕ) : MeasurableSet (blkW l w S K Ac g i) :=
  Finset.measurableSet_biUnion _ fun s _ => uS_meas l w s _

/-- **The frozen output minus the core part** on the actual cells of the block. -/
def linF (𝔩 : LiftIn d' l w 𝒢) (H : 𝔦.Ok p X nB S) (j : Fin 4) (g : 𝒢) (i : ℕ) (y : ℝ) : ℂ :=
  if y ∈ blkW l w S p.K 𝔦.Ac g i then Near.ph (𝔩.own g ((stdS p.K).ub i)) y - 𝔦.Ab H g i y j y else 0

/-- **The function of the block is the error of the lift plus the linear-side modes.** -/
theorem lin_ae {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) (g : 𝒢) (i : ℕ) :
    ∀ᵐ y ∂(volume : Measure ℝ), linF 𝔩 H j g i y = (blkW l w S p.K 𝔦.Ac g i).indicator (fun y =>
      (Near.ph (𝔩.own g ((stdS p.K).ub i)) y - Near.ph (𝔩.Z g ((stdS p.K).ub i)) y) +
        Near.ph (Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g) i) y) y := by
  obtain ⟨F, hF⟩ : ∃ F, F = 𝔩.own g ((stdS p.K).ub i) := ⟨_, rfl⟩
  have h1 : ∀ᵐ y ∂(volume : Measure ℝ), ∀ s : ℕ, ∀ c : ℤ, stdB p.K s = i → 𝔦.Ac g s c → gi l w s y = c → Near.ph F y - 𝔦.A H g s y j y =
      Near.ph (F - F) y + (Near.ph F y - Near.ph (𝔩.Z g ((stdS p.K).ub i)) y) +
        Near.ph (Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g) i) y := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun c => ?_
    by_cases h : stdB p.K s = i ∧ 𝔦.Ac g s c
    · have h2 := use_split L F g s h.2
      have e : 𝔩.fz p.K g s = F := by
        unfold LiftIn.fz
        rw [h.1, hF]
      rw [e, h.1] at h2
      filter_upwards [h2] with y hy _ _ hc
      exact hy hc
    · exact ae_of_all _ fun y h3 h4 => absurd ⟨h3, h4⟩ h
  filter_upwards [h1, Near.ph_sub F F] with y k1 k2
  unfold linF
  by_cases hy : y ∈ blkW l w S p.K 𝔦.Ac g i
  · obtain ⟨s, _, hb, hA⟩ := mem_blkW.1 hy
    have k3 := k1 s _ hb hA rfl
    have e : 𝔦.A H g s y j y = 𝔦.Ab H g i y j y := by
      rw [← hb]
      rfl
    rw [k2, sub_self, zero_add, e] at k3
    rw [if_pos hy, Set.indicator_of_mem hy, ← hF]
    exact k3
  · rw [if_neg hy, Set.indicator_of_notMem hy]

theorem lin_mem {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) (g : 𝒢) (i : ℕ) :
    MemLp (linF 𝔩 H j g i) 2 (volume : Measure ℝ) := by
  refine (memLp_congr_ae (lin_ae L g i)).2 (MemLp.indicator (blkW_meas p.K 𝔦.Ac g i).nullMeasurableSet ?_)
  exact ((Near.ph_ok _).memLp.sub (Near.ph_ok _).memLp).add (Near.ph_ok _).memLp

/-- The energy of the function of one block. -/
theorem lin_one {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) (g : 𝒢) (i : ℕ) :
    ∫⁻ y, ‖linF 𝔩 H j g i y‖ₑ ^ 2 ≤ 2 * (∑ s ∈ S.filter (fun s => stdB p.K s = i), 𝔩.off p.K 𝔦.Ac g s +
      ENNReal.ofReal (‖Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g) i‖ ^ 2)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g) i := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ≥0∞, f = fun y => ‖Near.ph (𝔩.own g ((stdS p.K).ub i)) y - Near.ph (𝔩.Z g ((stdS p.K).ub i)) y‖ₑ ^ 2 := ⟨_, rfl⟩
  have mf : Measurable f := by
    rw [hf]
    exact ((Near.ph_ok _).1.sub (Near.ph_ok _).1).enorm.pow_const 2
  have mi : ∀ s, Measurable ((uS l w s {c | 𝔦.Ac g s c}).indicator f) := fun s => mf.indicator (uS_meas l w s _)
  have h1 : ∀ᵐ y ∂(volume : Measure ℝ), ‖linF 𝔩 H j g i y‖ₑ ^ 2 ≤
      2 * (∑ s ∈ S.filter (fun s => stdB p.K s = i), (uS l w s {c | 𝔦.Ac g s c}).indicator f y + ‖Near.ph Q y‖ₑ ^ 2) := by
    filter_upwards [lin_ae L g i] with y hy
    rw [hy]
    by_cases hW : y ∈ blkW l w S p.K 𝔦.Ac g i
    · rw [Set.indicator_of_mem hW, ← hQ]
      refine (two_sq _ _).trans (mul_le_mul_right (add_le_add ?_ le_rfl) 2)
      obtain ⟨s, hs, hb, hA⟩ := mem_blkW.1 hW
      have hyU : y ∈ uS l w s {c | 𝔦.Ac g s c} := hA
      have h2 : (uS l w s {c | 𝔦.Ac g s c}).indicator f y = f y := Set.indicator_of_mem hyU f
      have h3 : f y ≤ ∑ s ∈ S.filter (fun s => stdB p.K s = i), (uS l w s {c | 𝔦.Ac g s c}).indicator f y := by
        rw [← h2]
        exact single_le_sum (f := fun s => (uS l w s {c | 𝔦.Ac g s c}).indicator f y) (fun _ _ => bot_le) (mem_filter.2 ⟨hs, hb⟩)
      rw [hf] at h3 ⊢
      exact h3
    · rw [Set.indicator_of_notMem hW, enorm_zero, zero_pow two_ne_zero]
      exact bot_le
  refine (lintegral_mono_ae h1).trans ?_
  have mQ : Measurable fun y => ‖Near.ph Q y‖ₑ ^ 2 := (Near.ph_ok Q).1.enorm.pow_const 2
  have ms : Measurable fun y => ∑ s ∈ S.filter (fun s => stdB p.K s = i), (uS l w s {c | 𝔦.Ac g s c}).indicator f y :=
    Finset.measurable_fun_sum _ fun s _ => mi s
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left ms, lintegral_finsetSum _ fun s _ => mi s, ← hQ]
  refine mul_le_mul_right (add_le_add (le_of_eq (sum_congr rfl fun s hs => ?_)) (Near.ph_sq Q)) 2
  rw [lintegral_indicator (uS_meas l w s _), hf]
  unfold LiftIn.off LiftIn.fz
  rw [(mem_filter.1 hs).2]

/-- **The square budget of the functions of the blocks.** -/
theorem lin_energy {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) {er : ℝ} (her : 0 ≤ er)
    (hEr : ∑ g, ∑ s ∈ S, 𝔩.off p.K 𝔦.Ac g s ≤ ENNReal.ofReal er) :
    ∑ g, ∑ i : Fin nB, ‖emt 𝔩.d l w (linF 𝔩 H j g i)‖ ^ 2 ≤ 2 * (er + eSd p b * w) := by
  have hbk := stdB_ok (Inp.K_facts H.O).1 H.S1 H.S2
  have hsd := mul_nonneg (eSd_nonneg H.O L.Φ0) H.w0.le
  obtain ⟨v, hv⟩ : ∃ v : 𝒢 → ℕ → ℝ, v = fun g i => ‖Vs ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) (𝔦.ret p.K S g) p.J (1 / 8192) (H.mΨ j) (𝔦.β j g) i‖ ^ 2 :=
    ⟨_, rfl⟩
  have hv0 : ∀ g i, 0 ≤ v g i := fun g i => by
    rw [hv]
    exact sq_nonneg _
  have h1 : ∀ g (i : ℕ), ENNReal.ofReal (‖emt 𝔩.d l w (linF 𝔩 H j g i)‖ ^ 2) ≤
      2 * (∑ s ∈ S.filter (fun s => stdB p.K s = i), 𝔩.off p.K 𝔦.Ac g s + ENNReal.ofReal (v g i)) := by
    intro g i
    rw [emt_energy ((lin_mem L g i).restrict (Ro l w)), hv]
    exact (setLIntegral_le_lintegral _ _).trans (lin_one L g i)
  have h2 : ∑ g, ∑ i : Fin nB, ENNReal.ofReal (‖emt 𝔩.d l w (linF 𝔩 H j g i)‖ ^ 2) ≤ 2 * (ENNReal.ofReal er + ENNReal.ofReal (eSd p b * w)) := by
    have h3 : ∀ g, ∑ i : Fin nB, ENNReal.ofReal (‖emt 𝔩.d l w (linF 𝔩 H j g i)‖ ^ 2) ≤
        2 * (∑ s ∈ S, 𝔩.off p.K 𝔦.Ac g s + ∑ i ∈ range nB, ENNReal.ofReal (v g i)) := by
      intro g
      rw [Fin.sum_univ_eq_sum_range (fun i => ENNReal.ofReal (‖emt 𝔩.d l w (linF 𝔩 H j g i)‖ ^ 2)) nB]
      refine (sum_le_sum fun i _ => h1 g i).trans (le_of_eq ?_)
      rw [← mul_sum, sum_add_distrib, sum_fiberwise_of_maps_to (fun s hs => mem_range.2 (hbk.lt s hs)) fun s => 𝔩.off p.K 𝔦.Ac g s]
    refine (sum_le_sum fun g _ => h3 g).trans ?_
    rw [← mul_sum, sum_add_distrib]
    refine mul_le_mul_right (add_le_add hEr ?_) 2
    have h4 : ∑ g, ∑ i ∈ range nB, ENNReal.ofReal (v g i) = ENNReal.ofReal (∑ g, ∑ i ∈ range nB, v g i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun g _ => sum_nonneg fun i _ => hv0 g i]
      exact sum_congr rfl fun g _ => (ENNReal.ofReal_sum_of_nonneg fun i _ => hv0 g i).symm
    rw [h4, hv]
    exact ENNReal.ofReal_le_ofReal (side_energy L)
  have h5 : ∑ g, ∑ i : Fin nB, ENNReal.ofReal (‖emt 𝔩.d l w (linF 𝔩 H j g i)‖ ^ 2) =
      ENNReal.ofReal (∑ g, ∑ i : Fin nB, ‖emt 𝔩.d l w (linF 𝔩 H j g i)‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun g _ => sum_nonneg fun i _ => sq_nonneg _]
    exact sum_congr rfl fun g _ => (ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _).symm
  rw [h5, ← ENNReal.ofReal_add her hsd] at h2
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (add_nonneg her hsd))).1 (h2.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-! ### The sides -/

/-- **The side of a basic role as a vector function**: the rolling difference in the block plus the function of the block. -/
def sideV (𝔩 : LiftIn d' l w 𝒢) (H : 𝔦.Ok p X nB S) (j : Fin 4) (g : 𝒢) (i : Fin nB) (s : ℕ) : LV 𝔩.d l w :=
  (𝔩.own g s - 𝔩.own g ((stdS p.K).ub i)) + emt 𝔩.d l w (linF 𝔩 H j g i)

/-- **Its physical coordinate on the actual cells is the side.** -/
theorem side_vec {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) (g : 𝒢) {i : Fin nB} {s : ℕ}
    (hs : s ∈ S) (hi : stdB p.K s = i) : ∀ᵐ y ∂(volume : Measure ℝ), 𝔦.Ac g s (gi l w s y) →
      Near.ph (sideV 𝔩 H j g i s) y = 𝔦.sdP H (fun g s => Near.ph (𝔩.own g s)) j g s y := by
  filter_upwards [ph_add (𝔩.own g s - 𝔩.own g ((stdS p.K).ub i)) (emt 𝔩.d l w (linF 𝔩 H j g i)),
    Near.ph_sub (𝔩.own g s) (𝔩.own g ((stdS p.K).ub i)), ph_emt (d := 𝔩.d) ((lin_mem L g i).restrict (Ro l w))] with y k1 k2 k3 hA
  have hR : y ∈ Ro l w := ModeIn.Ok.xR H (g := g) (s := s) hA
  have hW : y ∈ blkW l w S p.K 𝔦.Ac g i := mem_blkW.2 ⟨s, hs, hi, hA⟩
  have e1 : linF 𝔩 H j g i y = Near.ph (𝔩.own g ((stdS p.K).ub i)) y - 𝔦.Ab H g i y j y := if_pos hW
  have e2 : 𝔦.sdP H (fun g s => Near.ph (𝔩.own g s)) j g s y = Near.ph (𝔩.own g s) y - 𝔦.A H g s y j y := if_pos hA
  have e3 : 𝔦.A H g s y j y = 𝔦.Ab H g i y j y := by
    rw [← hi]
    rfl
  unfold sideV
  rw [k1, k2, k3 hR, e1, e2, e3]
  ring

/-- The start of the block of actual depths. -/
def bSt (K : ℕ) (i : Fin nB) : ℕ := (i.val + 4) * K

omit [Fintype 𝒢] in
/-- An actual depth lies in its block. -/
theorem in_blk {K s : ℕ} (hK : 1 ≤ K) (h : 4 * K ≤ s) {i : Fin nB} (hi : stdB K s = i) : bSt K i ≤ s ∧ s < bSt K i + K := by
  obtain ⟨h1, h2, h3⟩ := std_mul hK h
  have h4 : s / K - 4 = i.val := hi
  have h5 : i.val + 4 = s / K := by omega
  unfold bSt
  rw [h5]
  exact ⟨h2, h3⟩

/-- **The basic roles satisfy the hypothesis of Lemma 7.4.** -/
theorem side_basicB {𝔩 : LiftIn d' l w 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (L : 𝔩.Ok H j b) {er E₀ : ℝ} (her : 0 ≤ er)
    (hEr : ∑ g, ∑ s ∈ S, 𝔩.off p.K 𝔦.Ac g s ≤ ENNReal.ofReal er) (h1 : 2 * (er + eSd p b * w) ≤ E₀)
    (h2 : 5 * (b.Θ ^ 2 * (2 * vwD b.D (b.m + 1) ^ 2 * b.Φ) * w) ≤ E₀) :
    SideC (fun g s => {c | 𝔦.Ac g s c}) 𝔩.Use (bSt (nB := nB) p.K) (fun i : Fin nB => (stdS p.K).ub i) p.K 5 E₀ (sideV 𝔩 H j) := by
  obtain ⟨Sep, BΦ, WΦ, τ, Dm, hS⟩ := L.sepd
  have hvb : VarB 𝔩.Use 𝔩.own ((∑ a, ‖𝔩.θ a‖) ^ 2 * (2 * (vwD b.D (b.m + 1) * ‖𝔩.F‖) ^ 2)) :=
    varB_73 (Use := 𝔩.Use) H.w0 L.D2 𝔩.hΦ 𝔩.θ L.msk hS L.len 𝔩.F
  refine SideC.basicB 𝔩.own (fun g (i : Fin nB) => emt 𝔩.d l w (linF 𝔩 H j g i)) _ hvb (le_trans ?_ h2) ((lin_energy L her hEr).trans h1)
  have hc : (0 : ℝ) ≤ 2 * vwD b.D (b.m + 1) ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (th_sq L hc) (by norm_num : (0 : ℝ) ≤ 5)
  refine le_trans (le_of_eq ?_) h3
  rw [Nat.cast_ofNat]
  ring

/-- **The rolling role satisfies the hypothesis of Lemma 7.4.** -/
theorem side_basicU (hw : 0 < w) {𝔏 : LocIn l w 𝒢} {U : ℕ → LV 𝔏.d l w} {Ac : 𝒢 → ℕ → ℤ → Prop}
    (hmk : ∀ a j h m, 𝔏.mkf a j h (m / 2) ⊆ 𝔏.mkf a j (h + 1) m)
    (hS : ∃ (Sep : ℕ → Fin 𝔏.d → Fin 𝔏.d → Prop) (B W τ Dm : ℝ), ∀ a, Sepd l w 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ (𝔏.bm a) 𝔏.Use Sep B W τ Dm) {Θ : ℝ}
    (hθ : ∑ a, ‖𝔏.θ a‖ ≤ Θ) (hU : ∀ g s c, Ac g s c → 𝔏.Use g s c) {Q E₀ : ℝ} {K : ℕ}
    (hQ : ∀ S : Finset ℕ, ∑ s ∈ S, ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 ≤ Q) (hE : 2 * Θ ^ 2 * Q ≤ E₀) (Mw : ℕ) :
    SideC (fun g s => {c | Ac g s c}) 𝔏.Use (bSt (nB := nB) K) (fun i : Fin nB => (stdS K).ub i) K Mw E₀ (fun g _ s => 𝔏.rlO U g s) := by
  refine SideC.basicU (𝔏.rlO U) (le_trans ?_ hE)
  obtain ⟨Sep, B, W, τ, Dm, hS⟩ := hS
  have h0 : 0 ≤ ∑ a, ‖𝔏.θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h2 : ∀ s, ∑ g, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO U g s)‖ ^ 2 ≤ 2 * Θ ^ 2 * ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 := by
    intro s
    refine (roll_bess 𝔏.hΦ hw 𝔏.θ hmk hS 𝔏.u (U s) s (E := fun g => {c | Ac g s c}) (fun g c hc => hU g s c hc) (A := actC Ac s)
      fun g c hc => ⟨g, hc⟩).trans ?_
    have h4 : 0 ≤ 2 * ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hθ 2) h4).trans (le_of_eq ?_)
    ring
  -- the depths of the blocks are different
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin nB × ℕ), J = univ ×ˢ range K := ⟨_, rfl⟩
  have hinj : ∀ x ∈ J, ∀ y ∈ J, bSt K x.1 + x.2 = bSt K y.1 + y.2 → x = y := by
    rintro ⟨i, n⟩ hx ⟨i', n'⟩ hy h
    rw [hJ] at hx hy
    have h3 : n < K := mem_range.1 (mem_product.1 hx).2
    have h4 : n' < K := mem_range.1 (mem_product.1 hy).2
    have h5 : (i.val + 4) * K + n = (i'.val + 4) * K + n' := h
    have hK : 0 < K := by omega
    have h6 : i.val + 4 = i'.val + 4 := by
      have k1 : ((i.val + 4) * K + n) / K = i.val + 4 := by
        rw [Nat.add_comm ((i.val + 4) * K) n, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt h3, Nat.zero_add]
      have k2 : ((i'.val + 4) * K + n') / K = i'.val + 4 := by
        rw [Nat.add_comm ((i'.val + 4) * K) n', Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt h4, Nat.zero_add]
      rw [← k1, ← k2, h5]
    have h7 : i = i' := Fin.ext (by omega)
    subst h7
    have h8 : n = n' := Nat.add_left_cancel h5
    rw [h8]
  have h9 : ∑ i : Fin nB, ∑ n ∈ range K, ‖Cu 𝔏.d l w (bSt K i + n) (actC Ac (bSt K i + n)) (U (bSt K i + n))‖ ^ 2 ≤ Q := by
    have k1 := hQ (J.image fun x => bSt K x.1 + x.2)
    rw [sum_image hinj, hJ, sum_product] at k1
    exact k1
  calc ∑ g, ∑ i : Fin nB, ∑ n ∈ range K, ‖Cu 𝔏.d l w (bSt K i + n) {c | Ac g (bSt K i + n) c} (𝔏.rlO U g (bSt K i + n))‖ ^ 2
      = ∑ i : Fin nB, ∑ n ∈ range K, ∑ g, ‖Cu 𝔏.d l w (bSt K i + n) {c | Ac g (bSt K i + n) c} (𝔏.rlO U g (bSt K i + n))‖ ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i : Fin nB, ∑ n ∈ range K, 2 * Θ ^ 2 * ‖Cu 𝔏.d l w (bSt K i + n) (actC Ac (bSt K i + n)) (U (bSt K i + n))‖ ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun n _ => h2 _
    _ = 2 * Θ ^ 2 * ∑ i : Fin nB, ∑ n ∈ range K, ‖Cu 𝔏.d l w (bSt K i + n) (actC Ac (bSt K i + n)) (U (bSt K i + n))‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    _ ≤ 2 * Θ ^ 2 * Q := mul_le_mul_of_nonneg_left h9 (mul_nonneg zero_le_two (sq_nonneg _))

omit [Fintype 𝒢] in
/-- **The geometry of the blocks** for Lemma 7.4: windows of length `5 K`, with overlap at most five. -/
theorem std_blocks {Ac Use : 𝒢 → ℕ → ℤ → Prop} {K : ℕ} (hK : 1 ≤ K) (hact : ∀ g s c, Ac g s c → Use g s c)
    (hcert : ∀ g r t, r ≤ t → ∀ x, Use g t (gi l w t x) → Use g r (gi l w r x)) :
    Blocks l w (fun g s => {c | Ac g s c}) Use (bSt (nB := nB) K) (fun i : Fin nB => (stdS K).ub i) K (5 * K) 5 (Nat.clog 2 K) (Nat.clog 2 (5 * K)) where
  one := by norm_num
  pre := fun i => Nat.mul_le_mul_right K (Nat.le_add_right i.val 4)
  fit := fun i => le_of_eq (by
    show (i.val + 4) * K + K = i.val * K + 5 * K
    ring)
  win := by
    intro n
    have h1 : ((univ : Finset (Fin nB)).filter fun i : Fin nB => (stdS K).ub i ≤ n ∧ n < (stdS K).ub i + 5 * K).card ≤ (Finset.Icc (n / K - 4) (n / K)).card := by
      refine card_le_card_of_injOn (fun i : Fin nB => i.val) (fun (i : Fin nB) hi => ?_) fun (i : Fin nB) _ (i' : Fin nB) _ h => Fin.ext h
      obtain ⟨_, h2, h3⟩ := mem_filter.1 (mem_coe.1 hi)
      have h4 : i.val * K ≤ n := h2
      have h5 : n < (i.val + 5) * K := by
        have h6 : n < i.val * K + 5 * K := h3
        rw [Nat.add_mul]
        exact h6
      have h7 : i.val ≤ n / K := (Nat.le_div_iff_mul_le hK).2 h4
      have h8 : n / K < i.val + 5 := (Nat.div_lt_iff_lt_mul hK).2 h5
      exact mem_coe.2 (Finset.mem_Icc.2 ⟨show n / K - 4 ≤ i.val by omega, h7⟩)
    refine h1.trans ?_
    rw [Nat.card_Icc]
    omega
  lenK := Nat.le_pow_clog (by norm_num) K
  lenN := Nat.le_pow_clog (by norm_num) (5 * K)
  act := fun g s c h => hact g s c h
  cert := hcert

end Block

end

end TrilinearHilbert.Manuscript.Core

/-!
# The sides in the vector space of the helper catalogue

The helper columns have their own labels, so the helper projections act on another space of vector functions than the main ones.  The sides are
moved there: only the physical coordinate is kept.

* `mvL` — the map `F ↦ (F₀, 0)` between the spaces of vector functions with `d` and `d'` labels; it is a contraction and commutes with the
  restrictions to unions of cells: `mv_le`, `mv_cu`; `mv_ph` — it keeps the physical coordinate;
* **`varB_mv`**, **`sideC_mv`** — the conclusion of Lemma 7.3 and the hypotheses `SideC` of Lemma 7.4 pass to the moved functions.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Side (Cu uS uS_meas VarB SideC Ov)
open scoped Classical ENNReal

noncomputable section

section Move

variable {l w : ℝ}

/-- The pointwise map `(v₀, v') ↦ (v₀, 0)`. -/
def mvV (d d' : ℕ) : ColumnValue d →L[ℂ] ColumnValue d' := (embL d').comp (pr0 d)

theorem mvV_apply (d d' : ℕ) (v : ColumnValue d) : mvV d d' v = embL d' (v 0) := rfl

theorem mvV_le (d d' : ℕ) (v : ColumnValue d) : ‖mvV d d' v‖ ≤ ‖v‖ := by
  have h1 : ‖mvV d d' v‖ ^ 2 = ‖v 0‖ ^ 2 := embL_norm_sq d' (v 0)
  have h2 : ‖v 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- **The map which keeps the physical coordinate only.** -/
def mvL (d d' : ℕ) (l w : ℝ) : LV d l w →L[ℂ] LV d' l w := (mvV d d').compLpL 2 ((volume : Measure ℝ).restrict (Ro l w))

variable {d : ℕ}

theorem mv_ae (d' : ℕ) (F : LV d l w) : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), mvL d d' l w F x = embL d' (F x 0) :=
  (mvV d d').coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ).restrict (Ro l w)) F

theorem mv_le (d' : ℕ) (F : LV d l w) : ‖mvL d d' l w F‖ ≤ ‖F‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [mv_ae d' F] with x hx
  rw [hx]
  exact mvV_le d d' (F x)

/-- **The map commutes with the restrictions to unions of cells.** -/
theorem mv_cu (d' : ℕ) (n : ℕ) (S : Set ℤ) (F : LV d l w) : mvL d d' l w (Cu d l w n S F) = Cu d' l w n S (mvL d d' l w F) := by
  refine Lp.ext ?_
  filter_upwards [mv_ae d' (Cu d l w n S F), mv_ae d' F, RR_ae (uS_meas l w n S) F, RR_ae (uS_meas l w n S) (mvL d d' l w F)]
    with x a1 a2 a3 a4
  have a3' : Cu d l w n S F x = (uS l w n S).indicator (fun x => F x) x := a3
  have a4' : Cu d' l w n S (mvL d d' l w F) x = (uS l w n S).indicator (fun x => mvL d d' l w F x) x := a4
  rw [a1, a3', a4']
  by_cases hx : x ∈ uS l w n S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, a2]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    exact map_zero (embL d')

/-- **The physical coordinate is kept.** -/
theorem mv_ph (d' : ℕ) (F : LV d l w) : ∀ᵐ y ∂(volume : Measure ℝ), Near.ph (mvL d d' l w F) y = Near.ph F y := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  filter_upwards [phys_ae hI (mvL d d' l w F), phys_ae hI F, (ae_restrict_iff' hI).1 (mv_ae d' F)] with y k1 k2 k3
  show physL (I := Ro l w) measurableSet_Ico d' (mvL d d' l w F) y = physL (I := Ro l w) measurableSet_Ico d F y
  rw [k1, k2]
  by_cases hy : y ∈ Ro l w
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, k3 hy, embL_apply, e0_zero, mul_one]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

/-- A moved function has zero private coordinates. -/
theorem mv_priv (d' : ℕ) (F : LV d l w) (k : Fin d') : ∀ᵐ y ∂(volume : Measure ℝ), cooL l w d' k.succ (mvL d d' l w F) y = 0 := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  filter_upwards [cooL_ae k.succ (mvL d d' l w F), (ae_restrict_iff' hI).1 (mv_ae d' F)] with y k1 k3
  rw [k1]
  by_cases hy : y ∈ Ro l w
  · rw [Set.indicator_of_mem hy, k3 hy, embL_apply, e0_succ, mul_zero]
  · rw [Set.indicator_of_notMem hy]

variable {𝒢 : Type*} [Fintype 𝒢]

/-- The restriction of a moved function is not larger than that of the function. -/
theorem mv_cut_le (d' : ℕ) (n : ℕ) (S : Set ℤ) (F : LV d l w) : ‖Cu d' l w n S (mvL d d' l w F)‖ ^ 2 ≤ ‖Cu d l w n S F‖ ^ 2 := by
  rw [← mv_cu]
  exact pow_le_pow_left₀ (norm_nonneg _) (mv_le d' _) 2

/-- **The conclusion of Lemma 7.3 for the moved outputs.** -/
theorem varB_mv (d' : ℕ) {Use : 𝒢 → ℕ → ℤ → Prop} {Z : 𝒢 → ℕ → LV d l w} {C : ℝ} (h : VarB Use Z C) :
    VarB Use (fun g s => mvL d d' l w (Z g s)) C := by
  intro κ _ r t M hM hrt hov
  refine le_trans (sum_le_sum fun g _ => sum_le_sum fun k _ => ?_) (h κ r t M hM hrt hov)
  have e : mvL d d' l w (Z g (t k)) - mvL d d' l w (Z g (r k)) = mvL d d' l w (Z g (t k) - Z g (r k)) := (map_sub _ _ _).symm
  show ‖Cu d' l w (t k) {m | Use g (t k) m} (mvL d d' l w (Z g (t k)) - mvL d d' l w (Z g (r k)))‖ ^ 2 ≤ _
  rw [e]
  exact mv_cut_le d' _ _ _

/-- **The hypotheses of Lemma 7.4 for the moved sides.** -/
theorem sideC_mv (d' : ℕ) {ℬ : Type} [Fintype ℬ] {U : 𝒢 → ℕ → Set ℤ} {Use : 𝒢 → ℕ → ℤ → Prop} {b u : ℬ → ℕ} {K Mw : ℕ} {E₀ : ℝ}
    {Sd : 𝒢 → ℬ → ℕ → LV d l w} (h : SideC U Use b u K Mw E₀ Sd) :
    SideC U Use b u K Mw E₀ (fun g β s => mvL d d' l w (Sd g β s)) := by
  cases h with
  | basicU Z hE =>
    exact SideC.basicU (fun g s => mvL d d' l w (Z g s)) ((sum_le_sum fun g _ => sum_le_sum fun β _ => sum_le_sum fun j _ =>
      mv_cut_le d' _ _ _).trans hE)
  | basicB Z V C hZ hC hV =>
    have h1 : SideC U Use b u K Mw E₀ (fun g β s => (mvL d d' l w (Z g s) - mvL d d' l w (Z g (u β))) + mvL d d' l w (V g β)) :=
      SideC.basicB (fun g s => mvL d d' l w (Z g s)) (fun g β => mvL d d' l w (V g β)) C (varB_mv d' hZ) hC
        ((sum_le_sum fun g _ => sum_le_sum fun β _ => pow_le_pow_left₀ (norm_nonneg _) (mv_le d' _) 2).trans hV)
    have e : (fun g β s => mvL d d' l w ((Z g s - Z g (u β)) + V g β)) =
        fun g β s => (mvL d d' l w (Z g s) - mvL d d' l w (Z g (u β))) + mvL d d' l w (V g β) := by
      funext g β s
      rw [map_add, map_sub]
    rw [e]
    exact h1

end Move

end

end TrilinearHilbert.Manuscript.Core
