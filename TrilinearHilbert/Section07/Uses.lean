/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section05.Proposition5_6
import TrilinearHilbert.Section06.Lemma6_9
import TrilinearHilbert.Section06.Proposition6_8
import TrilinearHilbert.Section06.SegmentLocalization
import TrilinearHilbert.Section07.Lemma7_3
import TrilinearHilbert.Section07.Lemma7_4
import TrilinearHilbert.Section07.Proposition7_5
import TrilinearHilbert.Section08.Lemma8_1
import TrilinearHilbert.Section08.Proposition8_9
import TrilinearHilbert.Section10.ActiveEstimate
import TrilinearHilbert.Section10.BaseExpansion

/-!
# Section 7: the uses of the localized forms

## Contents

1. The link between Section 6 and Sections 7-8: one cell
2. Smeared words as coupled averages, and the frozen outputs at one cell
3. Permanent labels for the catalogue of Proposition 6.8
4. The four arguments of Section 6 as functions on the root
5. One attempt of Section 10.1 in the notation of Sections 7 and 8
6. Lemma 6.5 for the groups of one attempt: the separation condition `Sepd`
7. Permanent labels for the helper catalogue
8. Histories of averages and their bands on the root
9. The near-band defects of Lemma 6.9 as coupled band sums on the root
10. The energy of a band stack
11. The transfer steps of a leaf
12. One use of a leaf, with all inputs on the root
13. The helper closure for the sides of a leaf, and the conditions of a use
-/

/-!
# The link between Section 6 and Sections 7-8: one cell

Section 6 works at one normalized cell with vectors `Vec P` (a physical coordinate and private coordinates `P`); Sections 7 and 8 work with the
vector functions `LV d l w` on the whole root, with permanent labels `Fin d`.

* `ae_resc`, `nrm_mem`, `int_resc` — rescaling of a cell to `[0, 1)`;
* `cp` — one coordinate of a vector function on a cell, normalized; `cp_of` — its class when the function is known on the cell;
* **`U`** — the vector of a cell: the physical coordinate, and the private coordinates of the labels which are present there (`lam`);
* `U_gen`, `U_gen_ne` — the image of a column; **`U_inner`** — scalar products with columns, up to the length of the cell;
* **`U_PP`** — the cell map intertwines the root projection `PP` with the projection `Cell.pr` at the cell, whenever the available columns
  correspond to each other (`Mch`);
* **`U_act`** — the same for words of projections and complements.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS cS_meas gi gi_iff gs gs_pos cooL cooL_ae PP PP_symm PP_self gen gen_ae gen_mem Wo)
open Side (PP_mem_Wo pf)
open Modes (lpt)
open Catalog (Vec crd crd_add crd_smul crd_zero sgl sgl_same sgl_ne colv colv_inner colv_phys colv_priv colv_ne one_mem act act_nil
  act_true act_false Cell)
open LocalFit (cls cls_eq cls_inner ColB col_mem nu_int)
open VonNeumann (nrm)
open Decomposition (ν0)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### Rescaling -/

section Resc

variable {r : ℝ}

theorem aff_qmp (hr : r ≠ 0) (a : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (fun t : ℝ => a + r * t) (volume : Measure ℝ) (volume : Measure ℝ) := by
  have h1 : Measure.QuasiMeasurePreserving (fun t : ℝ => r * t) (volume : Measure ℝ) (volume : Measure ℝ) :=
    ⟨measurable_const_mul r, by
      rw [Real.map_volume_mul_left hr]
      exact Measure.smul_absolutelyContinuous⟩
  exact (measurePreserving_add_left (volume : Measure ℝ) a).quasiMeasurePreserving.comp h1

/-- A property of almost all points holds at almost all points of a normalized cell. -/
theorem ae_resc (hr : r ≠ 0) (a : ℝ) {p : ℝ → Prop} (h : ∀ᵐ x ∂(volume : Measure ℝ), p x) : ∀ᵐ t ∂ν0, p (a + r * t) :=
  ae_restrict_of_ae ((aff_qmp hr a).ae h)

/-- The normalization of a square integrable function. -/
theorem nrm_mem (hr : r ≠ 0) (a : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) : MemLp (nrm a r g) 2 ν0 := by
  have hm : AEStronglyMeasurable (fun t : ℝ => (g : ℝ → ℂ) (a + r * t)) (volume : Measure ℝ) :=
    (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving (aff_qmp hr a)
  have h1 : Integrable (fun x => ‖(g : ℝ → ℂ) x‖ ^ 2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have h2 : Integrable (fun x : ℝ => ‖(g : ℝ → ℂ) (a + x)‖ ^ 2) (volume : Measure ℝ) :=
    (measurePreserving_add_left (volume : Measure ℝ) a).integrable_comp_of_integrable h1
  have h3 : Integrable (fun t : ℝ => ‖(g : ℝ → ℂ) (a + r * t)‖ ^ 2) (volume : Measure ℝ) := h2.comp_mul_left' hr
  exact (memLp_two_iff_integrable_sq_norm (hm.mono_measure Measure.restrict_le_self)).2 (h3.mono_measure Measure.restrict_le_self)

/-- **The integral over a normalized cell.** -/
theorem int_resc (hr : 0 < r) (a : ℝ) (g : ℝ → ℂ) :
    ∫ t, g (a + r * t) ∂ν0 = ((r⁻¹ : ℝ) : ℂ) * ∫ x in Set.Ico a (a + r), g x := by
  refine (nu_int fun t => g (a + r * t)).trans ?_
  have h1 : ∫ t in (0 : ℝ)..1, g (a + r * t) = r⁻¹ • ∫ x in (a + r * 0)..(a + r * 1), g x :=
    intervalIntegral.integral_comp_add_mul g hr.ne' a
  rw [h1, mul_zero, add_zero, mul_one, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo, Complex.real_smul]

/-- Almost everywhere equal functions have the same class. -/
theorem cls_ext {f g : ℝ → ℂ} (h : f =ᵐ[ν0] g) : cls f = cls g := by
  by_cases hf : MemLp f 2 ν0
  · have hg : MemLp g 2 ν0 := (memLp_congr_ae h).1 hf
    rw [cls_eq hf, cls_eq hg]
    exact (MemLp.toLp_eq_toLp_iff hf hg).2 h
  · have hg : ¬ MemLp g 2 ν0 := fun h1 => hf ((memLp_congr_ae h).2 h1)
    unfold cls
    rw [dif_neg hf, dif_neg hg]

end Resc

/-! ### The coordinates on a cell -/

section Coord

variable {d : ℕ} {l w : ℝ} {a r : ℝ}

/-- **A coordinate of a vector function on the cell `[a, a + r)`**, normalized. -/
def cp (hr : 0 < r) (a : ℝ) (j : Fin (d + 1)) : LV d l w →ₗ[ℂ] ↥(Lp ℂ 2 ν0) where
  toFun := fun F => cls (nrm a r (cooL l w d j F))
  map_add' := by
    intro F G
    have m1 := nrm_mem hr.ne' a (cooL l w d j (F + G))
    have m2 := nrm_mem hr.ne' a (cooL l w d j F)
    have m3 := nrm_mem hr.ne' a (cooL l w d j G)
    have e : cooL l w d j (F + G) = cooL l w d j F + cooL l w d j G := map_add _ F G
    show cls (nrm a r (cooL l w d j (F + G))) = cls (nrm a r (cooL l w d j F)) + cls (nrm a r (cooL l w d j G))
    rw [cls_eq m1, cls_eq m2, cls_eq m3]
    refine Lp.ext ?_
    filter_upwards [m1.coeFn_toLp, m2.coeFn_toLp, m3.coeFn_toLp, Lp.coeFn_add (m2.toLp _) (m3.toLp _),
      ae_resc hr.ne' a (Lp.coeFn_add (cooL l w d j F) (cooL l w d j G))] with t a1 a2 a3 a4 a5
    rw [a1, a4, Pi.add_apply, a2, a3]
    show (cooL l w d j (F + G) : ℝ → ℂ) (a + r * t) =
      (cooL l w d j F : ℝ → ℂ) (a + r * t) + (cooL l w d j G : ℝ → ℂ) (a + r * t)
    rw [e]
    exact a5
  map_smul' := by
    intro c F
    have m1 := nrm_mem hr.ne' a (cooL l w d j (c • F))
    have m2 := nrm_mem hr.ne' a (cooL l w d j F)
    have e : cooL l w d j (c • F) = c • cooL l w d j F := map_smul _ c F
    show cls (nrm a r (cooL l w d j (c • F))) = c • cls (nrm a r (cooL l w d j F))
    rw [cls_eq m1, cls_eq m2]
    refine Lp.ext ?_
    filter_upwards [m1.coeFn_toLp, m2.coeFn_toLp, Lp.coeFn_smul c (m2.toLp _),
      ae_resc hr.ne' a (Lp.coeFn_smul c (cooL l w d j F))] with t a1 a2 a3 a4
    rw [a1, a3, Pi.smul_apply, a2]
    show (cooL l w d j (c • F) : ℝ → ℂ) (a + r * t) = c • (cooL l w d j F : ℝ → ℂ) (a + r * t)
    rw [e]
    exact a4

theorem cp_eq (hr : 0 < r) (j : Fin (d + 1)) (F : LV d l w) : cp hr a j F = cls (nrm a r (cooL l w d j F)) := rfl

/-- The coordinate of a function which is known on the cell. -/
theorem cp_of (hr : 0 < r) {j : Fin (d + 1)} {F : LV d l w} {f : ℝ → ℂ}
    (h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ico a (a + r) → (cooL l w d j F : ℝ → ℂ) x = f x) :
    cp hr a j F = cls (nrm a r f) := by
  rw [cp_eq]
  refine cls_ext ?_
  filter_upwards [ae_resc hr.ne' a h, ae_restrict_mem measurableSet_Ico] with t h1 h2
  refine h1 ⟨?_, ?_⟩
  · have h3 := mul_nonneg hr.le h2.1
    linarith
  · have h3 : r * t < r * 1 := mul_lt_mul_of_pos_left h2.2 hr
    linarith

end Coord

/-! ### The vector of a cell -/

section CellMap

variable {d : ℕ} {l w : ℝ} {a r : ℝ} {P : Type*}

/-- Coordinates of a finite sum. -/
theorem crd_sum {ι : Type*} (s : Finset ι) (f : ι → Vec P) (q : Option P) : crd (∑ i ∈ s, f i) q = ∑ i ∈ s, crd (f i) q := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact crd_zero q
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, crd_add, ih]

/-- Vectors with the same coordinates are equal. -/
theorem vec_ext {x y : Vec P} (h : ∀ q, crd x q = crd y q) : x = y := lp.ext (funext h)

/-- A vector in the coordinate of a present label. -/
def slo : Option P → ↥(Lp ℂ 2 ν0) → Vec P
  | none, _ => 0
  | some p, φ => sgl (some p) φ

theorem slo_some (p : P) (φ : ↥(Lp ℂ 2 ν0)) : slo (some p) φ = sgl (some p) φ := rfl

theorem slo_none (φ : ↥(Lp ℂ 2 ν0)) : slo (none : Option P) φ = 0 := rfl

theorem slo_phys (q : Option P) (φ : ↥(Lp ℂ 2 ν0)) : crd (slo q φ) none = 0 := by
  rcases q with _ | p
  · rw [slo_none, crd_zero]
  · rw [slo_some, sgl_ne (Option.some_ne_none p).symm]

theorem slo_priv (q : Option P) (φ : ↥(Lp ℂ 2 ν0)) (p : P) : crd (slo q φ) (some p) = if q = some p then φ else 0 := by
  rcases q with _ | p'
  · rw [slo_none, crd_zero, if_neg (Option.some_ne_none p).symm]
  · by_cases h : p' = p
    · rw [h, slo_some, sgl_same, if_pos rfl]
    · have h1 : (some p' : Option P) ≠ some p := fun e => h (Option.some_injective P e)
      rw [slo_some, sgl_ne h1.symm, if_neg h1]

/-- **The vector of the cell `[a, a + r)`**: the physical coordinate, and the private coordinates of the present labels, multiplied by the
unimodular constants `mu` (the private weights of the base columns may be complex). -/
def U (hr : 0 < r) (a : ℝ) (lam : Fin d → Option P) (mu : Fin d → ℂ) (F : LV d l w) : Vec P :=
  sgl none (cp hr a 0 F) + ∑ i : Fin d, slo (lam i) (mu i • cp hr a i.succ F)

theorem U_phys (hr : 0 < r) (lam : Fin d → Option P) (mu : Fin d → ℂ) (F : LV d l w) : crd (U hr a lam mu F) none = cp hr a 0 F := by
  have h1 : ∑ i : Fin d, crd (slo (lam i) (mu i • cp hr a i.succ F)) none = 0 := sum_eq_zero fun i _ => slo_phys _ _
  unfold U
  rw [crd_add, sgl_same, crd_sum, h1, add_zero]

theorem U_priv (hr : 0 < r) (lam : Fin d → Option P) (mu : Fin d → ℂ) (F : LV d l w) (p : P) :
    crd (U hr a lam mu F) (some p) = ∑ i : Fin d, if lam i = some p then mu i • cp hr a i.succ F else 0 := by
  unfold U
  rw [crd_add, sgl_ne (Option.some_ne_none p), zero_add, crd_sum]
  exact sum_congr rfl fun i _ => slo_priv (lam i) _ p

/-- The labels present on the cell have different coordinates. -/
def Inj (lam : Fin d → Option P) : Prop := ∀ i j p, lam i = some p → lam j = some p → i = j

theorem U_priv_one (hr : 0 < r) {lam : Fin d → Option P} (hl : Inj lam) (mu : Fin d → ℂ) (F : LV d l w) {i : Fin d} {p : P} (hi : lam i = some p) :
    crd (U hr a lam mu F) (some p) = mu i • cp hr a i.succ F := by
  rw [U_priv, sum_eq_single i, if_pos hi]
  · intro j _ hj
    exact if_neg fun h => hj (hl j i p h hi)
  · exact fun h => absurd (mem_univ i) h

theorem U_add (hr : 0 < r) (lam : Fin d → Option P) (mu : Fin d → ℂ) (F G : LV d l w) : U hr a lam mu (F + G) = U hr a lam mu F + U hr a lam mu G := by
  refine vec_ext fun q => ?_
  rcases q with _ | p
  · rw [crd_add, U_phys, U_phys, U_phys, map_add]
  · rw [crd_add, U_priv, U_priv, U_priv, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : lam i = some p
    · rw [if_pos h, if_pos h, if_pos h, map_add, smul_add]
    · rw [if_neg h, if_neg h, if_neg h, add_zero]

theorem U_smul (hr : 0 < r) (lam : Fin d → Option P) (mu : Fin d → ℂ) (c : ℂ) (F : LV d l w) : U hr a lam mu (c • F) = c • U hr a lam mu F := by
  refine vec_ext fun q => ?_
  rcases q with _ | p
  · rw [crd_smul, U_phys, U_phys, map_smul]
  · rw [crd_smul, U_priv, U_priv, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : lam i = some p
    · rw [if_pos h, if_pos h, map_smul, smul_comm]
    · rw [if_neg h, if_neg h, smul_zero]

/-- The cell map as a linear map. -/
def Ul (hr : 0 < r) (a : ℝ) (lam : Fin d → Option P) (mu : Fin d → ℂ) : LV d l w →ₗ[ℂ] Vec P where
  toFun := U hr a lam mu
  map_add' := U_add hr lam mu
  map_smul' := U_smul hr lam mu

theorem Ul_apply (hr : 0 < r) (lam : Fin d → Option P) (mu : Fin d → ℂ) (F : LV d l w) : Ul hr a lam mu F = U hr a lam mu F := rfl

end CellMap

/-! ### Columns -/

section Columns

variable {d : ℕ} {l w : ℝ} {P : Type*} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (hw : 0 < w) {h : ℕ} {c : ℤ}

/-- The cell as an interval. -/
theorem cell_ico (hw : 0 < w) (h : ℕ) (c : ℤ) : cS l w h c = Set.Ico (lpt l w h c) (lpt l w h c + gs w h) :=
  Set.ext fun x => gi_iff hw h x c

/-- The coordinates of a column on its cell. -/
theorem gen_coo (hc : cS l w h c ⊆ Ro l w) {i : Fin d} (hb : ∀ x ∈ cS l w h c, x ∈ birth i) (j : Fin (d + 1)) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ cS l w h c → (cooL l w d j (gen hΦ h c i) : ℝ → ℂ) x = privateColumn φ α i x j := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  filter_upwards [cooL_ae j (gen hΦ h c i), (ae_restrict_iff' hI).1 (gen_ae hΦ h c i)] with x a1 a2 hx
  rw [a1, Set.indicator_of_mem (hc hx)]
  show (gen hΦ h c i x) j = _
  rw [a2 (hc hx), Set.indicator_of_mem hx, birth_column_on birth φ α i x (hb x hx)]

/-- A column of another cell vanishes on the cell. -/
theorem gen_coo_ne (hc : cS l w h c ⊆ Ro l w) {m : ℤ} (hm : m ≠ c) (i : Fin d) (j : Fin (d + 1)) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ cS l w h c → (cooL l w d j (gen hΦ h m i) : ℝ → ℂ) x = 0 := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  filter_upwards [cooL_ae j (gen hΦ h m i), (ae_restrict_iff' hI).1 (gen_ae hΦ h m i)] with x a1 a2 hx
  have hx' : x ∉ cS l w h m := fun h1 => hm (Eq.trans (show gi l w h x = m from h1).symm hx)
  rw [a1, Set.indicator_of_mem (hc hx)]
  exact congrArg (fun v : ColumnValue d => v j) ((a2 (hc hx)).trans (Set.indicator_of_notMem hx' _))

/-- The class of a zero function. -/
theorem cls_zero_fun : cls (fun _ : ℝ => (0 : ℂ)) = 0 := by
  have h0 : MemLp (fun _ : ℝ => (0 : ℂ)) 2 ν0 := memLp_const 0
  rw [cls_eq h0]
  exact MemLp.toLp_zero h0

/-- The class of a constant function. -/
theorem cls_const (e : ℂ) : cls (fun _ : ℝ => e) = e • cls fun _ : ℝ => (1 : ℂ) := by
  have h1 := Catalog.cls_mul one_mem e
  rw [← h1]
  exact congrArg cls (funext fun _ => (mul_one e).symm)

/-- **The vector of a column on its cell.** -/
theorem U_gen (hc : cS l w h c ⊆ Ro l w) {lam : Fin d → Option P} (hl : Inj lam) (mu : Fin d → ℂ) {i : Fin d} {p : P} (hi : lam i = some p)
    (hb : ∀ x ∈ cS l w h c, x ∈ birth i) : U (gs_pos hw h) (lpt l w h c) lam mu (gen hΦ h c i) =
      colv (cls (nrm (lpt l w h c) (gs w h) fun x => φ x i)) ((α i : ℂ) * mu i) p := by
  have hr := gs_pos hw h
  have e := cell_ico (l := l) hw h c
  have k0 : cp hr (lpt l w h c) 0 (gen hΦ h c i) = cls (nrm (lpt l w h c) (gs w h) fun x => φ x i) := by
    refine cp_of hr ?_
    filter_upwards [gen_coo hΦ hc hb 0] with x a1 hx
    rw [← e] at hx
    exact a1 hx
  have k1 : ∀ j : Fin d, cp hr (lpt l w h c) j.succ (gen hΦ h c i) =
      if j = i then (α i : ℂ) • cls fun _ : ℝ => (1 : ℂ) else 0 := by
    intro j
    have g1 : cp hr (lpt l w h c) j.succ (gen hΦ h c i) =
        cls (nrm (lpt l w h c) (gs w h) fun _ => if j = i then (α i : ℂ) else 0) := by
      refine cp_of hr ?_
      filter_upwards [gen_coo hΦ hc hb j.succ] with x a1 hx
      rw [← e] at hx
      exact a1 hx
    rw [g1]
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj]
      exact cls_const _
    · rw [if_neg hj, if_neg hj]
      exact cls_zero_fun
  refine vec_ext fun q => ?_
  rcases q with _ | p'
  · rw [U_phys, colv_phys, k0]
  · by_cases hp : p' = p
    · rw [hp, U_priv_one hr hl mu _ hi, colv_priv, k1, if_pos rfl, smul_smul, mul_comm]
    · rw [colv_ne _ _ hp, U_priv]
      refine sum_eq_zero fun j _ => ?_
      by_cases h1 : lam j = some p'
      · have hj : j ≠ i := fun hj => hp (by
          rw [hj, hi] at h1
          exact (Option.some_injective P h1).symm)
        rw [if_pos h1, k1, if_neg hj, smul_zero]
      · rw [if_neg h1]

/-- A column of another cell has the zero vector. -/
theorem U_gen_ne (hc : cS l w h c ⊆ Ro l w) (lam : Fin d → Option P) (mu : Fin d → ℂ) {m : ℤ} (hm : m ≠ c) (i : Fin d) :
    U (gs_pos hw h) (lpt l w h c) lam mu (gen hΦ h m i) = 0 := by
  have hr := gs_pos hw h
  have e := cell_ico (l := l) hw h c
  have k1 : ∀ j : Fin (d + 1), cp hr (lpt l w h c) j (gen hΦ h m i) = 0 := by
    intro j
    have g1 : cp hr (lpt l w h c) j (gen hΦ h m i) = cls (nrm (lpt l w h c) (gs w h) fun _ => 0) := by
      refine cp_of hr ?_
      filter_upwards [gen_coo_ne hΦ hc hm i j] with x a1 hx
      rw [← e] at hx
      exact a1 hx
    rw [g1]
    exact cls_zero_fun
  refine vec_ext fun q => ?_
  rcases q with _ | p'
  · rw [U_phys, k1, crd_zero]
  · rw [U_priv, crd_zero]
    refine sum_eq_zero fun j _ => ?_
    rw [k1, smul_zero]
    exact ite_self 0

/-! ### Scalar products -/

/-- A coordinate is integrable on a bounded interval. -/
theorem coo_int (j : Fin (d + 1)) (F : LV d l w) (a r : ℝ) :
    Integrable (cooL l w d j F : ℝ → ℂ) ((volume : Measure ℝ).restrict (Set.Ico a (a + r))) := by
  have h1 : MemLp (cooL l w d j F : ℝ → ℂ) 2 ((volume : Measure ℝ).restrict (Set.Ico a (a + r))) :=
    (Lp.memLp (cooL l w d j F)).restrict _
  exact h1.integrable one_le_two

/-- The scalar product of a column with a vector function. -/
theorem gen_ip (hc : cS l w h c ⊆ Ro l w) {i : Fin d} (hb : ∀ x ∈ cS l w h c, x ∈ birth i) (F : LV d l w) :
    (inner ℂ (gen hΦ h c i) F : ℂ) =
      ∫ x in cS l w h c, ((cooL l w d 0 F : ℝ → ℂ) x * conj (φ x i) + (α i : ℂ) * (cooL l w d i.succ F : ℝ → ℂ) x) := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  rw [MeasureTheory.L2.inner_def]
  have e1 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), (inner ℂ (gen hΦ h c i x) (F x) : ℂ) = (cS l w h c).indicator
      (fun x => (cooL l w d 0 F : ℝ → ℂ) x * conj (φ x i) + (α i : ℂ) * (cooL l w d i.succ F : ℝ → ℂ) x) x := by
    filter_upwards [gen_ae hΦ h c i, ae_restrict_of_ae (cooL_ae 0 F), ae_restrict_of_ae (cooL_ae i.succ F),
      ae_restrict_mem hI] with x a1 a2 a3 a4
    rw [a1]
    by_cases hx : x ∈ cS l w h c
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, a2, a3, Set.indicator_of_mem a4, Set.indicator_of_mem a4,
        birth_column_on birth φ α i x (hb x hx), PiLp.inner_apply, Fin.sum_univ_succ, Finset.sum_eq_single i]
      · show inner ℂ (φ x i) (F x 0) + inner ℂ (if i = i then (α i : ℂ) else 0) (F x i.succ) = _
        rw [if_pos rfl]
        simp only [RCLike.inner_apply, Complex.conj_ofReal]
        ring
      · intro k _ hk
        show inner ℂ (if k = i then (α i : ℂ) else 0) (F x k.succ) = 0
        rw [if_neg hk, inner_zero_left]
      · exact fun h2 => absurd (Finset.mem_univ _) h2
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, inner_zero_left]
  rw [integral_congr_ae e1, integral_indicator (cS_meas l w h c), Measure.restrict_restrict (cS_meas l w h c),
    Set.inter_eq_left.2 hc]

/-- **Scalar products with a column on the cell**: the cell map divides them by the length of the cell. -/
theorem U_inner (hc : cS l w h c ⊆ Ro l w) {lam : Fin d → Option P} (hl : Inj lam) {mu : Fin d → ℂ} {i : Fin d} {p : P} (hi : lam i = some p)
    (hmu : conj (mu i) * mu i = 1)
    (hb : ∀ x ∈ cS l w h c, x ∈ birth i) {B₀ : ℝ} (hφ : (fun x => φ x i) ∈ ColB B₀) (F : LV d l w) :
    (inner ℂ (colv (cls (nrm (lpt l w h c) (gs w h) fun x => φ x i)) ((α i : ℂ) * mu i) p) (U (gs_pos hw h) (lpt l w h c) lam mu F) : ℂ) =
      (((gs w h)⁻¹ : ℝ) : ℂ) * inner ℂ (gen hΦ h c i) F := by
  have hr := gs_pos hw h
  obtain ⟨a, ha⟩ : ∃ a, a = lpt l w h c := ⟨_, rfl⟩
  have e : cS l w h c = Set.Ico a (a + gs w h) := by
    rw [ha]
    exact cell_ico hw h c
  rw [gen_ip hΦ hc hb F, colv_inner, U_phys, U_priv_one hr hl mu F hi, ← ha, e]
  -- the physical part
  have h1 : (inner ℂ (cls (nrm a (gs w h) fun x => φ x i)) (cp hr a 0 F) : ℂ) =
      (((gs w h)⁻¹ : ℝ) : ℂ) * ∫ x in Set.Ico a (a + gs w h), (cooL l w d 0 F : ℝ → ℂ) x * conj (φ x i) := by
    rw [cp_eq, cls_inner (col_mem hφ a (gs w h)) (nrm_mem hr.ne' a _)]
    exact int_resc hr a fun x => (cooL l w d 0 F : ℝ → ℂ) x * conj (φ x i)
  -- the private part
  have h2 : (inner ℂ (cls fun _ : ℝ => (1 : ℂ)) (cp hr a i.succ F) : ℂ) =
      (((gs w h)⁻¹ : ℝ) : ℂ) * ∫ x in Set.Ico a (a + gs w h), (cooL l w d i.succ F : ℝ → ℂ) x := by
    rw [cp_eq, cls_inner one_mem (nrm_mem hr.ne' a _)]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (int_resc hr a fun x => (cooL l w d i.succ F : ℝ → ℂ) x)
    show (cooL l w d i.succ F : ℝ → ℂ) (a + gs w h * y) * conj (1 : ℂ) = (cooL l w d i.succ F : ℝ → ℂ) (a + gs w h * y)
    rw [map_one, mul_one]
  have i1 : Integrable (fun x => (cooL l w d 0 F : ℝ → ℂ) x * conj (φ x i))
      ((volume : Measure ℝ).restrict (Set.Ico a (a + gs w h))) := by
    have hF := coo_int 0 F a (gs w h)
    refine Integrable.mono' (hF.norm.mul_const B₀) (hF.aestronglyMeasurable.mul
      (Complex.continuous_conj.measurable.comp hφ.1).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hφ.2 x) (norm_nonneg _)
  have i2 : Integrable (fun x => (α i : ℂ) * (cooL l w d i.succ F : ℝ → ℂ) x)
      ((volume : Measure ℝ).restrict (Set.Ico a (a + gs w h))) := (coo_int i.succ F a (gs w h)).const_mul _
  obtain ⟨I₁, hI₁⟩ : ∃ I₁, I₁ = ∫ x in Set.Ico a (a + gs w h), (cooL l w d 0 F : ℝ → ℂ) x * conj (φ x i) := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = ∫ x in Set.Ico a (a + gs w h), (cooL l w d i.succ F : ℝ → ℂ) x := ⟨_, rfl⟩
  rw [inner_smul_right, h1, h2, integral_add i1 i2, integral_const_mul, map_mul, Complex.conj_ofReal, ← hI₁, ← hI₂]
  calc (((gs w h)⁻¹ : ℝ) : ℂ) * I₁ + (α i : ℂ) * conj (mu i) * (mu i * ((((gs w h)⁻¹ : ℝ) : ℂ) * I₂)) =
        (((gs w h)⁻¹ : ℝ) : ℂ) * I₁ + (α i : ℂ) * (conj (mu i) * mu i) * ((((gs w h)⁻¹ : ℝ) : ℂ) * I₂) := by ring
    _ = (((gs w h)⁻¹ : ℝ) : ℂ) * (I₁ + (α i : ℂ) * I₂) := by
      rw [hmu]
      ring

end Columns

/-! ### Projections -/

section Proj

variable {d : ℕ} {l w : ℝ} {P : Type*} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}

/-- **The columns of the mask at the cell are the vectors `𝒮`**, up to nonzero factors. -/
def Mch (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ) (mu : Fin d → ℂ) (a r : ℝ) (lam : Fin d → Option P) (M : Finset (Fin d)) (𝒮 : Set (Vec P)) :
    Prop :=
  (∀ i ∈ M, ∃ p, lam i = some p ∧ ∃ e : ℂ, e ≠ 0 ∧ e • colv (cls (nrm a r fun x => φ x i)) ((α i : ℂ) * mu i) p ∈ 𝒮) ∧
    ∀ u ∈ 𝒮, ∃ i ∈ M, ∃ p, lam i = some p ∧ ∃ e : ℂ, u = e • colv (cls (nrm a r fun x => φ x i)) ((α i : ℂ) * mu i) p

variable (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (hw : 0 < w)

/-- **The cell map intertwines the projections.** -/
theorem U_PP {𝓕 𝒞 : Type*} (S : Cell (Vec P) 𝓕 𝒞) (ls : List 𝒞) (f : 𝓕) {h : ℕ} {c : ℤ} (hc : cS l w h c ⊆ Ro l w)
    {lam : Fin d → Option P} (hl : Inj lam) {mu : Fin d → ℂ} (hmu : ∀ i, conj (mu i) * mu i = 1) {mask : ℕ → ℤ → Finset (Fin d)}
    (hb : ∀ i ∈ mask h c, ∀ x ∈ cS l w h c, x ∈ birth i) {B₀ : ℝ} (hφ : ∀ i, (fun x => φ x i) ∈ ColB B₀)
    (hM : Mch φ α mu (lpt l w h c) (gs w h) lam (mask h c) (S.gen ls f)) (F : LV d l w) :
    U (gs_pos hw h) (lpt l w h c) lam mu (PP hΦ mask h F) = S.pr ls f (U (gs_pos hw h) (lpt l w h c) lam mu F) := by
  haveI := S.rng_proj ls f
  have hr := gs_pos hw h
  -- the range
  have hmem : U hr (lpt l w h c) lam mu (PP hΦ mask h F) ∈ S.rng ls f := by
    have hle : Wo hΦ mask h ≤ (S.rng ls f).comap (Ul hr (lpt l w h c) lam mu) := by
      refine Submodule.span_le.2 ?_
      rintro y ⟨m, i, hi, rfl⟩
      show U hr (lpt l w h c) lam mu (gen hΦ h m i) ∈ S.rng ls f
      by_cases hm : m = c
      · subst hm
        obtain ⟨p, hp, e, he, h1⟩ := hM.1 i hi
        rw [U_gen hΦ hw hc hl mu hp (hb i hi)]
        have h2 := (S.rng ls f).smul_mem e⁻¹ (Submodule.subset_span h1)
        rw [smul_smul, inv_mul_cancel₀ he, one_smul] at h2
        exact h2
      · rw [U_gen_ne hΦ hw hc lam mu hm i]
        exact Submodule.zero_mem _
    exact hle (PP_mem_Wo hΦ mask hw h F)
  -- the orthogonality
  have horth : ∀ y ∈ S.rng ls f, (inner ℂ (U hr (lpt l w h c) lam mu F - U hr (lpt l w h c) lam mu (PP hΦ mask h F)) y : ℂ) = 0 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => (inner ℂ (U hr (lpt l w h c) lam mu F -
      U hr (lpt l w h c) lam mu (PP hΦ mask h F)) y : ℂ) = 0) ?_ ?_ ?_ ?_ hy
    · intro u hu
      obtain ⟨i, hi, p, hp, e, rfl⟩ := hM.2 u hu
      have h1 := U_inner hΦ hw hc hl hp (hmu i) (hb i hi) (hφ i) F
      have h2 := U_inner hΦ hw hc hl hp (hmu i) (hb i hi) (hφ i) (PP hΦ mask h F)
      have h3 : (inner ℂ (gen hΦ h c i) (PP hΦ mask h F) : ℂ) = inner ℂ (gen hΦ h c i) F := by
        rw [← PP_symm hΦ mask h, PP_self hΦ mask (gen_mem hΦ hi)]
      rw [inner_smul_right, ← inner_conj_symm (𝕜 := ℂ), inner_sub_right, h1, h2, h3, sub_self, map_zero, mul_zero]
    · exact inner_zero_right _
    · intro y z _ _ h1 h2
      rw [inner_add_right, h1, h2, add_zero]
    · intro s y _ h1
      rw [inner_smul_right, h1, mul_zero]
  have h9 : (S.rng ls f).starProjection (U hr (lpt l w h c) lam mu F) = U hr (lpt l w h c) lam mu (PP hΦ mask h F) :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth
  exact h9.symm

/-- **The cell map intertwines words of projections and complements.** -/
theorem U_act {𝓕 𝒞 : Type*} (S : Cell (Vec P) 𝓕 𝒞) (ls : List 𝒞) (fil : ℕ → 𝓕) {h : ℕ} {c : ℤ} (hc : cS l w h c ⊆ Ro l w)
    {lam : Fin d → Option P} (hl : Inj lam) {mu : Fin d → ℂ} (hmu : ∀ i, conj (mu i) * mu i = 1) {mk : ℕ → ℕ → ℤ → Finset (Fin d)} {B₀ : ℝ} (hφ : ∀ i, (fun x => φ x i) ∈ ColB B₀)
    (F : LV d l w) : ∀ u : List (ℕ × Bool), (∀ q ∈ u, (∀ i ∈ mk q.1 h c, ∀ x ∈ cS l w h c, x ∈ birth i) ∧
      Mch φ α mu (lpt l w h c) (gs w h) lam (mk q.1 h c) (S.gen ls (fil q.1))) →
      U (gs_pos hw h) (lpt l w h c) lam mu (act (pf hΦ mk h) u F) =
        act (S.pr ls) (u.map fun q => (fil q.1, q.2)) (U (gs_pos hw h) (lpt l w h c) lam mu F)
  | [], _ => rfl
  | (j, true) :: u, H => by
      have ih := U_act S ls fil hc hl hmu hφ F u fun q hq => H q (List.mem_cons_of_mem _ hq)
      obtain ⟨h1, h2⟩ := H (j, true) List.mem_cons_self
      show U (gs_pos hw h) (lpt l w h c) lam mu (PP hΦ (mk j) h (act (pf hΦ mk h) u F)) =
        S.pr ls (fil j) (act (S.pr ls) (u.map fun q => (fil q.1, q.2)) (U (gs_pos hw h) (lpt l w h c) lam mu F))
      rw [U_PP hΦ hw S ls (fil j) hc hl hmu (mask := mk j) h1 hφ h2, ih]
  | (j, false) :: u, H => by
      have ih := U_act S ls fil hc hl hmu hφ F u fun q hq => H q (List.mem_cons_of_mem _ hq)
      obtain ⟨h1, h2⟩ := H (j, false) List.mem_cons_self
      have hs : ∀ x y : LV d l w, U (gs_pos hw h) (lpt l w h c) lam mu (x - y) =
          U (gs_pos hw h) (lpt l w h c) lam mu x - U (gs_pos hw h) (lpt l w h c) lam mu y := fun x y =>
        map_sub (Ul (gs_pos hw h) (lpt l w h c) lam mu) x y
      show U (gs_pos hw h) (lpt l w h c) lam mu (act (pf hΦ mk h) u F - PP hΦ (mk j) h (act (pf hΦ mk h) u F)) =
        act (S.pr ls) (u.map fun q => (fil q.1, q.2)) (U (gs_pos hw h) (lpt l w h c) lam mu F) -
          S.pr ls (fil j) (act (S.pr ls) (u.map fun q => (fil q.1, q.2)) (U (gs_pos hw h) (lpt l w h c) lam mu F))
      rw [hs, U_PP hΦ hw S ls (fil j) hc hl hmu (mask := mk j) h1 hφ h2, ih]

end Proj

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# Smeared words as coupled averages, and the frozen outputs at one cell

* `zw` — a word of smeared letters with a list of pads; **`pads_ex`** — a smeared word of length `n` is an average over finitely many lists of
  pads, with coefficients of total mass at most one which do not depend on the word, on the projections or on the space;
* `Mk0`, `Mk1`, `uu` — the global masks and the word of positions for one list of pads;
* **`U_out`** — at a cell where the global masks are the filters of Section 6, the cell map sends the output `Zfr` of Sections 7-8 to the smeared
  ball filter applied to the smeared history, formula (14).
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS gs gs_pos)
open Side (pf Zg)
open Modes (lpt Zfr)
open Catalog (Vec act act_cons ltr avg smr smr_apply smw smw_cons Cell)
open LocalFit (ColB)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### Averages over lists of pads -/

/-- A word of smeared letters with a list of pads. -/
def zw {𝓕 : Type*} : List ((ℕ → 𝓕) × Bool) → List ℕ → List (𝓕 × Bool)
  | [], _ => []
  | q :: w, ps => (q.1 (ps.headD 0), q.2) :: zw w ps.tail

theorem zw_cons {𝓕 : Type*} (q : (ℕ → 𝓕) × Bool) (w : List ((ℕ → 𝓕) × Bool)) (p : ℕ) (ps : List ℕ) :
    zw (q :: w) (p :: ps) = (q.1 p, q.2) :: zw w ps := rfl

/-- One letter applied to a finite sum. -/
theorem ltr_sum {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 : Type*} (Pr : 𝓕 → X →L[ℂ] X) (f : 𝓕) (b : Bool)
    {ι : Type*} (s : Finset ι) (θ : ι → ℂ) (x : ι → X) : ltr Pr f b (∑ i ∈ s, θ i • x i) = ∑ i ∈ s, θ i • ltr Pr f b (x i) := by
  rw [map_sum]
  exact sum_congr rfl fun i _ => map_smul _ _ _

/-- **A smeared word is an average over lists of pads.** -/
theorem pads_ex {P : ℕ} (hP : 0 < P) : ∀ n : ℕ, ∃ (𝒜 : Type) (_ : Fintype 𝒜) (θ : 𝒜 → ℂ) (pk : 𝒜 → List ℕ),
    (∀ a, (pk a).length = n ∧ ∀ p ∈ pk a, p < P) ∧ ∑ a, ‖θ a‖ ≤ 1 ∧
      ∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 : Type*} (Pr : 𝓕 → X →L[ℂ] X) (w : List ((ℕ → 𝓕) × Bool)),
        w.length = n → ∀ x : X, smw Pr P w x = ∑ a, θ a • act Pr (zw w (pk a)) x
  | 0 => by
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => [], fun _ => ⟨rfl, fun p hp => absurd hp List.not_mem_nil⟩, ?_, ?_⟩
    · rw [Fintype.sum_unique, norm_one]
    · intro X _ _ 𝓕 Pr w hw x
      have e : w = [] := List.length_eq_zero_iff.1 hw
      subst e
      rw [Fintype.sum_unique, one_smul]
      rfl
  | n + 1 => by
    obtain ⟨𝒜, i𝒜, θ, pk, h1, h2, h3⟩ := pads_ex hP n
    refine ⟨Fin P × 𝒜, inferInstance, fun a => (P : ℂ)⁻¹ * θ a.2, fun a => a.1.val :: pk a.2, fun a => ⟨?_, fun p hp => ?_⟩, ?_, ?_⟩
    · rw [List.length_cons, (h1 a.2).1]
    · rcases List.mem_cons.1 hp with h | h
      · rw [h]
        exact a.1.isLt
      · exact (h1 a.2).2 p h
    · have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
      have e : ∀ q : Fin P, ∑ a : 𝒜, ‖(P : ℂ)⁻¹ * θ a‖ = (P : ℝ)⁻¹ * ∑ a : 𝒜, ‖θ a‖ := fun q => by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [norm_mul, norm_inv, Complex.norm_natCast]
      have tot : ∑ a : Fin P × 𝒜, ‖(P : ℂ)⁻¹ * θ a.2‖ = ∑ a, ‖θ a‖ := by
        refine (Fintype.sum_prod_type _).trans ((sum_congr rfl fun q _ => e q).trans ?_)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hP0, one_mul]
      exact tot.le.trans h2
    · intro X _ _ 𝓕 Pr w hw x
      rcases w with _ | ⟨⟨T, b⟩, w⟩
      · exact absurd hw (Nat.succ_ne_zero n).symm
      · have hw' : w.length = n := Nat.succ.inj hw
        rw [smw_cons, smr_apply, h3 Pr w hw' x]
        unfold avg
        rw [Finset.sum_range, smul_sum, Fintype.sum_prod_type]
        refine sum_congr rfl fun q _ => ?_
        rw [ltr_sum, smul_sum]
        refine sum_congr rfl fun a _ => ?_
        show (P : ℂ)⁻¹ • θ a • ltr Pr (T q.val) b (act Pr (zw w (pk a)) x) =
          ((P : ℂ)⁻¹ * θ a) • act Pr ((T q.val, b) :: zw w (pk a)) x
        rw [smul_smul, act_cons]

/-! ### The outputs at one cell -/

/-- The word of positions `k, k + 1, …` with the signs of `w`. -/
def uu {T : Type*} : ℕ → List (T × Bool) → List (ℕ × Bool)
  | _, [] => []
  | k, q :: w => (k, q.2) :: uu (k + 1) w

theorem uu_length {T : Type*} : ∀ (k : ℕ) (w : List (T × Bool)), (uu k w).length = w.length
  | _, [] => rfl
  | k, _ :: w => congrArg Nat.succ (uu_length (k + 1) w)

/-- The letter at a position. -/
def at1 {T : Type*} (t₀ : T) (w : List (T × Bool)) (j : ℕ) : T := ((w[j]?).map Prod.fst).getD t₀

/-- The pad at a position. -/
def pad (ps : List ℕ) (j : ℕ) : ℕ := (ps[j]?).getD 0

/-- The word of positions gives back the word of letters with their pads. -/
theorem uu_map {T 𝓕 : Type*} (t₀ : T) (f : T → ℕ → 𝓕) : ∀ (w : List (T × Bool)) (ps : List ℕ) (k : ℕ) (g : ℕ → 𝓕), ps.length = w.length →
    (∀ j < w.length, g (k + j) = f (at1 t₀ w j) (pad ps j)) →
      (uu k w).map (fun q => (g q.1, q.2)) = zw (w.map fun q => (f q.1, q.2)) ps
  | [], _, _, _, _, _ => rfl
  | q :: w, [], _, _, h, _ => absurd h (Nat.succ_ne_zero w.length).symm
  | q :: w, p :: ps, k, g, h, hg => by
      have h0 : g k = f q.1 p := hg 0 (Nat.succ_pos _)
      have ih := uu_map t₀ f w ps (k + 1) g (Nat.succ.inj h) fun j hj => by
        have h1 := hg (j + 1) (Nat.succ_lt_succ hj)
        have e : k + 1 + j = k + (j + 1) := by omega
        rw [e]
        exact h1
      show (g k, q.2) :: (uu (k + 1) w).map (fun q => (g q.1, q.2)) = (f q.1 p, q.2) :: zw (w.map fun q => (f q.1, q.2)) ps
      rw [h0, ih]

/-- The positions of the word lie in its range. -/
theorem uu_mem {T : Type*} : ∀ (w : List (T × Bool)) (k : ℕ) {q : ℕ × Bool}, q ∈ uu k w → ∃ j < w.length, q.1 = k + j
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: w, k, q, h => by
      have h' : q ∈ (k, x.2) :: uu (k + 1) w := h
      rcases List.mem_cons.1 h' with h1 | h1
      · refine ⟨0, Nat.succ_pos _, ?_⟩
        rw [h1]
        rfl
      · obtain ⟨j, hj, e⟩ := uu_mem w (k + 1) h1
        exact ⟨j + 1, Nat.succ_lt_succ hj, by omega⟩

theorem at1_mem {T : Type*} (t₀ : T) (w : List (T × Bool)) {j : ℕ} (hj : j < w.length) : ∃ q ∈ w, at1 t₀ w j = q.1 := by
  refine ⟨w[j], List.getElem_mem hj, ?_⟩
  exact congrArg (fun o : Option (T × Bool) => (o.map Prod.fst).getD t₀) (List.getElem?_eq_getElem hj)

theorem pad_mem {ps : List ℕ} {j : ℕ} (hj : j < ps.length) : pad ps j ∈ ps := by
  have e : pad ps j = ps[j] := congrArg (fun o : Option ℕ => o.getD 0) (List.getElem?_eq_getElem hj)
  rw [e]
  exact List.getElem_mem hj

section Out

variable {d : ℕ} {l w : ℝ} {P : Type*} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (hw : 0 < w)

/-- **The outputs of Sections 7-8 at one cell.**  `T` are the names of the smeared letters, `mg t p` the global mask of the letter `t` with the
pad `p`, and `f t p` its filter at the cell; `t G` is the name of the ball filter of the group `G`.  When the masks and the filters have the same
columns at the cell, the cell map sends the output to the smeared word at the cell. -/
theorem U_out {𝓕 𝒞 𝒢 T 𝒜 : Type*} [Fintype 𝒜] (S : Cell (Vec P) 𝓕 𝒞) (ls : List 𝒞) {h : ℕ} {c : ℤ}
    (hc : cS l w h c ⊆ Ro l w) {lam : Fin d → Option P} (hl : Inj lam) {mu : Fin d → ℂ} (hmu : ∀ i, conj (mu i) * mu i = 1)
    {B₀ : ℝ} (hφ : ∀ i, (fun x => φ x i) ∈ ColB B₀) (mg : T → ℕ → ℕ → ℤ → Finset (Fin d)) (f : T → ℕ → 𝓕) (t : 𝒢 → T) (t₀ : T)
    (wd : List (T × Bool)) {Np : ℕ} {θ : 𝒜 → ℂ} {pk : 𝒜 → List ℕ} (h1 : ∀ a, (pk a).length = wd.length + 1 ∧ ∀ p ∈ pk a, p < Np)
    (h3 : ∀ w' : List ((ℕ → 𝓕) × Bool), w'.length = wd.length + 1 → ∀ x : Vec P, smw (S.pr ls) Np w' x = ∑ a, θ a • act (S.pr ls) (zw w' (pk a)) x)
    (G : 𝒢) (hM : ∀ t', (t' = t G ∨ ∃ q ∈ wd, t' = q.1) → ∀ p < Np, (∀ i ∈ mg t' p h c, ∀ x ∈ cS l w h c, x ∈ birth i) ∧
      Mch φ α mu (lpt l w h c) (gs w h) lam (mg t' p h c) (S.gen ls (f t' p))) (F : LV d l w) :
    U (gs_pos hw h) (lpt l w h c) lam mu (Zfr hΦ θ (fun a G => mg (t G) (pad (pk a) 0)) (fun a j => mg (at1 t₀ wd j) (pad (pk a) (j + 1)))
      (fun _ => uu 0 wd) F G h) =
        smr (S.pr ls) Np (f (t G)) true (smw (S.pr ls) Np (wd.map fun q => (f q.1, q.2)) (U (gs_pos hw h) (lpt l w h c) lam mu F)) := by
  -- the word with the ball filter in front
  have h4 := h3 ((f (t G), true) :: wd.map fun q => (f q.1, q.2)) (by rw [List.length_cons, List.length_map])
    (U (gs_pos hw h) (lpt l w h c) lam mu F)
  rw [smw_cons] at h4
  rw [h4]
  have e1 : U (gs_pos hw h) (lpt l w h c) lam mu (Zfr hΦ θ (fun a G => mg (t G) (pad (pk a) 0))
      (fun a j => mg (at1 t₀ wd j) (pad (pk a) (j + 1))) (fun _ => uu 0 wd) F G h) =
        ∑ a, θ a • U (gs_pos hw h) (lpt l w h c) lam mu (Zg hΦ (fun G => mg (t G) (pad (pk a) 0))
          (fun j => mg (at1 t₀ wd j) (pad (pk a) (j + 1))) (uu 0 wd) F G h) := by
    have e2 := map_sum (Ul (gs_pos hw h) (lpt l w h c) lam mu) (fun a => θ a • Zg hΦ (fun G => mg (t G) (pad (pk a) 0))
      (fun j => mg (at1 t₀ wd j) (pad (pk a) (j + 1))) (uu 0 wd) F G h) univ
    refine Eq.trans e2 (sum_congr rfl fun a _ => ?_)
    exact map_smul (Ul (gs_pos hw h) (lpt l w h c) lam mu) (θ a) _
  rw [e1]
  refine sum_congr rfl fun a _ => congrArg (fun y => θ a • y) ?_
  obtain ⟨g1, g2⟩ := h1 a
  -- the pads of this choice
  obtain ⟨ps, hps⟩ : ∃ ps, ps = pk a := ⟨_, rfl⟩
  rw [← hps] at g1 g2 ⊢
  rcases ps with _ | ⟨p, ps⟩
  · exact absurd g1 (Nat.succ_ne_zero wd.length).symm
  have g3 : ps.length = wd.length := Nat.succ.inj g1
  have hball := hM (t G) (Or.inl rfl) p (g2 p List.mem_cons_self)
  have hword : ∀ q ∈ uu 0 wd, (∀ i ∈ mg (at1 t₀ wd q.1) (pad (p :: ps) (q.1 + 1)) h c, ∀ x ∈ cS l w h c, x ∈ birth i) ∧
      Mch φ α mu (lpt l w h c) (gs w h) lam (mg (at1 t₀ wd q.1) (pad (p :: ps) (q.1 + 1)) h c)
        (S.gen ls (f (at1 t₀ wd q.1) (pad (p :: ps) (q.1 + 1)))) := by
    intro q hq
    obtain ⟨j, hj, e⟩ := uu_mem wd 0 hq
    have e' : q.1 = j := by omega
    rw [e']
    refine hM _ (Or.inr ?_) _ ?_
    · obtain ⟨q', hq', h5⟩ := at1_mem t₀ wd hj
      exact ⟨q', hq', h5⟩
    · exact g2 _ (List.mem_cons_of_mem _ (pad_mem (ps := ps) (by omega)))
  have a1 := U_act hΦ hw S ls (fun j => f (at1 t₀ wd j) (pad (p :: ps) (j + 1))) hc hl hmu
    (mk := fun j => mg (at1 t₀ wd j) (pad (p :: ps) (j + 1))) hφ F (uu 0 wd) hword
  have a2 := uu_map t₀ f wd ps 0 (fun j => f (at1 t₀ wd j) (pad (p :: ps) (j + 1))) g3 fun j _ => by
    rw [Nat.zero_add]
    rfl
  have a3 := U_PP hΦ hw S ls (f (t G) p) hc hl hmu (mask := mg (t G) p) hball.1 hφ hball.2
    (act (pf hΦ (fun j => mg (at1 t₀ wd j) (pad (p :: ps) (j + 1))) h) (uu 0 wd) F)
  have a4 := a1.trans (congrArg (fun v => act (S.pr ls) v (U (gs_pos hw h) (lpt l w h c) lam mu F)) a2)
  rw [zw_cons, act_cons]
  exact a3.trans (congrArg (fun y => S.pr ls (f (t G) p) y) a4)

end Out

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# Permanent labels for the catalogue of Proposition 6.8

The data `S : Dat` and the closed catalogue `cat` of Section 6 describe the columns cell by cell.  Here they become permanent columns on the root.

* `GN` — the names: a base column, or a position of the catalogue with an inserted label; `Has` — a name is present at a cell;
* `Grow` — the base columns, the catalogue and the masks grow along the paths; `Grow.along`;
* `gls`, `gd`, `gn` — the finitely many names which occur up to the depth `N`, numbered by `Fin gd`;
* `fG`, `wG`, `mG`, `bG` — the functions (base columns multiplied by `min(1, 1/|ε|)`, so that the private weights are at most one), the private
  weights, their phases, and the birth intervals; `hG` — the columns are square integrable;
* `msk` — the global mask of a filter; **`msk_mch`** — at a cell its columns are the columns of the filter of Section 6;
* **`msk_fam`** — the masks satisfy all conditions `Fam` of the operator bounds of Sections 5 and 7;
* **`zf_glob`** — the argument (14) at a cell is the image of one global output `Zfr`; **`part_glob`** — formula (14) with the physical
  coordinates of the global outputs.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS cS_meas gi gi_iff gi_half gi_measurable gs gs_pos wd wd_length lIdx lIdx_wd ca_idx cr_gs root_index Fam)
open Side (pf Zg)
open Modes (lpt Zfr gi_lpt vec_meas)
open Catalog (Vec crd crd_smul colv colv_phys colv_priv colv_ne act act_append act_true act_false smr smw smw_cons Cell Dat Lab Fil Leaf Tg
  oldOf mkCell fv jj)
open LocalFit (ColB ca cr cr_pos cls col_mem L2)
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open TagGraph (TagT)
open Sec6 (sfx sfx_len sfx_self sfx_succ pw pw_len pw_sfx)
open Near (ph ph_ok)
open scoped Classical ComplexConjugate

noncomputable section

variable {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT}

/-! ### Names -/

/-- The names of the columns: a base column, or a position with an inserted label. -/
abbrev GN (κ : Type*) (tg : 𝒱 → TagT) := κ ⊕ (ℕ × Lab tg)

/-- **A name is present at a cell.** -/
def Has (S : Dat κ 𝒱 𝒢) (cat : List Bool → List (Lab tg)) (u : List Bool) : GN κ tg → Prop
  | .inl k => k ∈ S.I u
  | .inr q => (cat u)[q.1]? = some q.2

/-- **The data grow along the paths**, and the base columns are bounded by `B₀`. -/
structure Grow (S : Dat κ 𝒱 𝒢) (cat : List Bool → List (Lab tg)) (B₀ : ℝ) : Prop where
  hr : 0 < S.r
  B1 : 1 ≤ B₀
  I : ∀ b u, S.I u ⊆ S.I (b :: u)
  cat : ∀ b u, cat u <+: cat (b :: u)
  fil : ∀ b u i t p, (S.fil u i t p).mask ⊆ (S.fil (b :: u) i t p).mask
  φ : ∀ k, S.φ k ∈ ColB B₀
  ε : ∀ k, S.ε k ≠ 0

variable {S : Dat κ 𝒱 𝒢} {cat : List Bool → List (Lab tg)} {B₀ : ℝ}

theorem Grow.step (H : Grow S cat B₀) (b : Bool) (u : List Bool) : ∀ {g : GN κ tg}, Has S cat u g → Has S cat (b :: u) g
  | .inl _, h => H.I b u h
  | .inr q, h => by
      obtain ⟨t, ht⟩ := H.cat b u
      have h1 : (cat u)[q.1]? = some q.2 := h
      obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.1 h1
      show (cat (b :: u))[q.1]? = some q.2
      rw [← ht, List.getElem?_append_left h2]
      exact h1

/-- Presence passes to longer words of a path. -/
theorem Grow.along (H : Grow S cat B₀) (u : List Bool) {m n : ℕ} (h : m ≤ n) {g : GN κ tg} (hg : Has S cat (sfx u m) g) :
    Has S cat (sfx u n) g := by
  induction n, h using Nat.le_induction with
  | base => exact hg
  | succ n _ ih =>
    by_cases h1 : n < u.length
    · obtain ⟨b, hb⟩ := sfx_succ u h1
      rw [hb]
      exact H.step b _ ih
    · have e : sfx u (n + 1) = sfx u n := by rw [sfx_self u (by omega : u.length ≤ n), sfx_self u (by omega : u.length ≤ n + 1)]
      rw [e]
      exact ih

/-- The private coordinate of a name at a cell. -/
def co : GN κ tg → κ ⊕ ℕ
  | .inl k => .inl k
  | .inr q => .inr q.1

theorem co_inj {u : List Bool} : ∀ {g g' : GN κ tg}, Has S cat u g → Has S cat u g' → co g = co g' → g = g'
  | .inl k, .inl k', _, _, h => congrArg Sum.inl (Sum.inl_injective h)
  | .inl _, .inr _, _, _, h => absurd h Sum.inl_ne_inr
  | .inr _, .inl _, _, _, h => absurd h Sum.inr_ne_inl
  | .inr q, .inr q', h1, h2, h => by
      have e : q.1 = q'.1 := Sum.inr_injective h
      have h1' : (cat u)[q.1]? = some q.2 := h1
      have h2' : (cat u)[q'.1]? = some q'.2 := h2
      rw [e, h2'] at h1'
      exact congrArg Sum.inr (Prod.ext e (Option.some_injective _ h1').symm)

/-- The scale of a base column: the private weight becomes at most one. -/
def scl (S : Dat κ 𝒱 𝒢) (k : κ) : ℝ := min 1 ‖S.ε k‖⁻¹

theorem scl_pos (H : Grow S cat B₀) (k : κ) : 0 < scl S k := lt_min one_pos (inv_pos.2 (norm_pos_iff.2 (H.ε k)))

theorem scl_le (k : κ) : scl S k ≤ 1 := min_le_left _ _

/-- The function of a name. -/
def nf (S : Dat κ 𝒱 𝒢) : GN κ tg → ℝ → ℂ
  | .inl k => fun y => (scl S k : ℂ) * S.φ k y
  | .inr q => q.2.fn

/-- The private weight of a name. -/
def nw (S : Dat κ 𝒱 𝒢) : GN κ tg → ℝ
  | .inl k => scl S k * ‖S.ε k‖
  | .inr _ => 1

/-- The phase of the private weight. -/
def nm (S : Dat κ 𝒱 𝒢) : GN κ tg → ℂ
  | .inl k => S.ε k / (‖S.ε k‖ : ℂ)
  | .inr _ => 1

theorem nf_col (H : Grow S cat B₀) : ∀ g : GN κ tg, nf S g ∈ ColB B₀
  | .inl k => by
      refine ⟨measurable_const.mul (H.φ k).1, fun y => ?_⟩
      show ‖(scl S k : ℂ) * S.φ k y‖ ≤ B₀
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scl_pos H k).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (scl_le k)).trans ((H.φ k).2 y)
  | .inr q => ⟨q.2.fn_meas, fun y => (q.2.fn_le y).trans H.B1⟩

theorem nm_unit (H : Grow S cat B₀) : ∀ g : GN κ tg, conj (nm S g) * nm S g = 1
  | .inl k => by
      have h0 : (‖S.ε k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (H.ε k))
      show conj (S.ε k / (‖S.ε k‖ : ℂ)) * (S.ε k / (‖S.ε k‖ : ℂ)) = 1
      rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, mul_comm (conj (S.ε k)), Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
        Complex.ofReal_mul]
      exact div_self (mul_ne_zero h0 h0)
  | .inr _ => by
      show conj (1 : ℂ) * 1 = 1
      rw [map_one, mul_one]

/-- The private weights lie between `min(1, |ε|)` and one. -/
theorem nw_le (H : Grow S cat B₀) : ∀ g : GN κ tg, nw S g ≤ 1
  | .inl k => by
      have h0 : 0 < ‖S.ε k‖ := norm_pos_iff.2 (H.ε k)
      show min 1 ‖S.ε k‖⁻¹ * ‖S.ε k‖ ≤ 1
      calc min 1 ‖S.ε k‖⁻¹ * ‖S.ε k‖ ≤ ‖S.ε k‖⁻¹ * ‖S.ε k‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) h0.le
        _ = 1 := inv_mul_cancel₀ h0.ne'
  | .inr _ => le_rfl

theorem nw_ge (H : Grow S cat B₀) {e₀ : ℝ} (h1 : e₀ ≤ 1) (h : ∀ k, e₀ ≤ ‖S.ε k‖) : ∀ g : GN κ tg, e₀ ≤ nw S g
  | .inl k => by
      have h0 : 0 < ‖S.ε k‖ := norm_pos_iff.2 (H.ε k)
      show e₀ ≤ min 1 ‖S.ε k‖⁻¹ * ‖S.ε k‖
      rcases min_choice 1 ‖S.ε k‖⁻¹ with h2 | h2
      · rw [h2, one_mul]
        exact h k
      · rw [h2, inv_mul_cancel₀ h0.ne']
        exact h1
  | .inr _ => h1

/-! ### The numbering -/

variable (S cat) in
/-- The names which may be present at a cell. -/
def here (u : List Bool) : Finset (GN κ tg) :=
  (S.I u).image Sum.inl ∪ ((range (cat u).length) ×ˢ (cat u).toFinset).image Sum.inr

theorem has_here {u : List Bool} : ∀ {g : GN κ tg}, Has S cat u g → g ∈ here S cat u
  | .inl k, h => mem_union_left _ (mem_image.2 ⟨k, h, rfl⟩)
  | .inr q, h => by
      have h1 : (cat u)[q.1]? = some q.2 := h
      obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.1 h1
      exact mem_union_right _ (mem_image.2 ⟨q, mem_product.2 ⟨mem_range.2 h2, List.mem_toFinset.2 (List.mem_of_getElem? h1)⟩, rfl⟩)

/-- The words of length at most `N`. -/
def wrds (N : ℕ) : Finset (List Bool) := (range (N + 1)).biUnion fun h => (Finset.Ico (0 : ℤ) (2 ^ h)).image fun m => wd h m

variable (S cat) in
/-- **The names which occur up to the depth `N`.** -/
def gls (N : ℕ) : Finset (GN κ tg) := (wrds N).biUnion (here S cat)

variable (S cat) in
/-- The number of the permanent labels. -/
def gd (N : ℕ) : ℕ := (gls S cat N).card

variable (S cat) in
/-- The name of a permanent label. -/
def gn (N : ℕ) (i : Fin (gd S cat N)) : GN κ tg := ((gls S cat N).equivFin.symm i).1

theorem gn_inj (N : ℕ) : Function.Injective (gn S cat N) := fun _ _ h =>
  (gls S cat N).equivFin.symm.injective (Subtype.ext h)

/-- Every name present at a cell of depth at most `N` has a number. -/
theorem gn_ex {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) {g : GN κ tg} (hg : Has S cat (wd h m) g) :
    ∃ i, gn S cat N i = g := by
  have h1 : g ∈ gls S cat N := mem_biUnion.2 ⟨wd h m, mem_biUnion.2 ⟨h, mem_range.2 (Nat.lt_succ_of_le hN), mem_image.2 ⟨m, hm, rfl⟩⟩,
    has_here hg⟩
  refine ⟨(gls S cat N).equivFin ⟨g, h1⟩, ?_⟩
  unfold gn
  rw [Equiv.symm_apply_apply]

variable (S cat) in
/-- **The permanent columns**: functions, private weights and phases. -/
def fG (N : ℕ) (y : ℝ) (i : Fin (gd S cat N)) : ℂ := nf S (gn S cat N i) y

variable (S cat) in
def wG (N : ℕ) (i : Fin (gd S cat N)) : ℝ := nw S (gn S cat N i)

variable (S cat) in
def mG (N : ℕ) (i : Fin (gd S cat N)) : ℂ := nm S (gn S cat N i)

variable (S cat) in
/-- The birth intervals. -/
def bG (N : ℕ) (i : Fin (gd S cat N)) : Set ℝ := {x | x ∈ Ro S.a S.r ∧ Has S cat (pw S.a S.r N x) (gn S cat N i)}

variable (S cat) in
/-- The private coordinates at a cell. -/
def lG (N : ℕ) (u : List Bool) (i : Fin (gd S cat N)) : Option (κ ⊕ ℕ) :=
  if Has S cat u (gn S cat N i) then some (co (gn S cat N i)) else none

theorem lG_pos {N : ℕ} {u : List Bool} {i : Fin (gd S cat N)} (h : Has S cat u (gn S cat N i)) :
    lG S cat N u i = some (co (gn S cat N i)) := if_pos h

theorem lG_inj (N : ℕ) (u : List Bool) : Inj (lG S cat N u) := by
  intro i j p hi hj
  have h1 : Has S cat u (gn S cat N i) := by
    by_contra h
    exact Option.some_ne_none p (hi.symm.trans (if_neg h))
  have h2 : Has S cat u (gn S cat N j) := by
    by_contra h
    exact Option.some_ne_none p (hj.symm.trans (if_neg h))
  rw [lG_pos h1] at hi
  rw [lG_pos h2] at hj
  exact gn_inj N (co_inj h1 h2 (Option.some_injective _ (hi.trans hj.symm)))

/-- The birth intervals are measurable. -/
theorem bG_meas (N : ℕ) (i : Fin (gd S cat N)) : MeasurableSet (bG S cat N i) := by
  have h1 : MeasurableSet (Ro S.a S.r) := measurableSet_Ico
  have h2 : MeasurableSet (gi S.a S.r N ⁻¹' {c : ℤ | Has S cat (wd N c) (gn S cat N i)}) :=
    gi_measurable S.a S.r N (MeasurableSet.of_discrete (s := {c : ℤ | Has S cat (wd N c) (gn S cat N i)}))
  exact h1.inter h2

/-- Bounded columns with measurable birth intervals are square integrable. -/
theorem col_l2 {d : ℕ} {l w : ℝ} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ} (hb : ∀ i, MeasurableSet (birth i))
    {B₀ : ℝ} (hB : 0 ≤ B₀) (hφ : ∀ i, (fun x => φ x i) ∈ ColB B₀) (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (i : Fin d) :
    AEStronglyMeasurable (birthColumn birth φ α i) ((volume : Measure ℝ).restrict (Ro l w)) ∧
      ∀ x, ‖privateColumn φ α i x‖ ≤ B₀ + 1 := by
  constructor
  · have h1 : AEStronglyMeasurable (fun x => privateColumn φ α i x) ((volume : Measure ℝ).restrict (Ro l w)) := by
      refine vec_meas fun j => ?_
      refine Fin.cases ?_ (fun k => ?_) j
      · show AEMeasurable (fun x => φ x i) _
        exact (hφ i).1.aemeasurable
      · show AEMeasurable (fun _ : ℝ => if k = i then ((α i : ℝ) : ℂ) else 0) _
        exact aemeasurable_const
    exact h1.indicator (hb i)
  · intro x
    have h1 := MeanZero.col_norm_sq φ α i x
    have h2 : ‖φ x i‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((hφ i).2 x) 2
    have h3 : α i ^ 2 ≤ 1 := pow_le_one₀ (hα i).1 (hα i).2
    refine le_of_sq_le_sq ?_ (by linarith)
    have h4 : (B₀ + 1) ^ 2 = B₀ ^ 2 + 2 * B₀ + 1 := by ring
    rw [h1, h4]
    linarith

theorem fG_col (H : Grow S cat B₀) (N : ℕ) (i : Fin (gd S cat N)) : (fun x => fG S cat N x i) ∈ ColB B₀ := nf_col H _

theorem wG_nonneg (N : ℕ) (i : Fin (gd S cat N)) : 0 ≤ wG S cat N i := by
  unfold wG
  rcases gn S cat N i with k | q
  · exact mul_nonneg (le_min zero_le_one (inv_nonneg.2 (norm_nonneg _))) (norm_nonneg _)
  · exact zero_le_one

theorem hG (H : Grow S cat B₀) (N : ℕ) (i : Fin (gd S cat N)) :
    MemLp (birthColumn (bG S cat N) (fG S cat N) (wG S cat N) i) 2 ((volume : Measure ℝ).restrict (Ro S.a S.r)) :=
  birth_column_memLp ((volume : Measure ℝ).restrict (Ro S.a S.r)) (bG S cat N) (fG S cat N) (wG S cat N) (B₀ + 1)
    (by linarith [H.B1])
    (fun i => (col_l2 (bG_meas N) (by linarith [H.B1] : (0 : ℝ) ≤ B₀) (fG_col H N) (fun j => ⟨wG_nonneg N j, nw_le H _⟩) i).1)
    (fun i => ae_of_all _ fun x _ => (col_l2 (l := S.a) (w := S.r) (bG_meas N) (by linarith [H.B1] : (0 : ℝ) ≤ B₀) (fG_col H N) (fun j => ⟨wG_nonneg N j, nw_le H _⟩) i).2 x) i

/-! ### Global masks -/

/-- A name is admitted by a filter. -/
def Adm (S : Dat κ 𝒱 𝒢) (f : Fil 𝒱) : GN κ tg → Prop
  | .inl k => S.sl k = f.slot ∧ S.vx k ∈ f.mask
  | .inr q => q.2.slot = f.slot ∧ q.2.rank ≤ f.rank ∧ q.2.vtx ∈ f.mask

variable (S cat) in
/-- **The global mask** of the filter of the target `t` with the pad `p` in the slot `i₀`; below the depth `N` it does not change. -/
def msk (N : ℕ) (i₀ : Fin 4) (t : Tg 𝒢) (p : ℕ) (h : ℕ) (m : ℤ) : Finset (Fin (gd S cat N)) :=
  univ.filter fun i => Has S cat (sfx (wd h m) N) (gn S cat N i) ∧ Adm S (S.fil (sfx (wd h m) N) i₀ t p) (gn S cat N i)

/-- The slots and the ranks of the filters do not depend on the cell. -/
theorem fil_step (H : Grow S cat B₀) (b : Bool) (u : List Bool) (i₀ : Fin 4) (t : Tg 𝒢) (p : ℕ) :
    ∀ {g : GN κ tg}, Adm S (S.fil u i₀ t p) g → Adm S (S.fil (b :: u) i₀ t p) g := by
  have h1 : (S.fil u i₀ t p).slot = (S.fil (b :: u) i₀ t p).slot := by
    cases t with
    | cum m => rfl
    | ball G j => rfl
  have h2 : (S.fil u i₀ t p).rank = (S.fil (b :: u) i₀ t p).rank := by
    cases t with
    | cum m => rfl
    | ball G j => rfl
  intro g hg
  rcases g with k | q
  · obtain ⟨a1, a2⟩ := hg
    exact ⟨a1.trans h1, H.fil b u i₀ t p a2⟩
  · obtain ⟨a1, a2, a3⟩ := hg
    exact ⟨a1.trans h1, a2.trans h2.le, H.fil b u i₀ t p a3⟩

/-- **The masks are inherited.** -/
theorem msk_inh (H : Grow S cat B₀) (N : ℕ) (i₀ : Fin 4) (t : Tg 𝒢) (p h : ℕ) (m : ℤ) :
    msk S cat N i₀ t p h (m / 2) ⊆ msk S cat N i₀ t p (h + 1) m := by
  intro i hi
  obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
  refine mem_filter.2 ⟨mem_univ i, ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, wd (h + 1) m = b :: wd h (m / 2) := ⟨_, rfl⟩
  have hl : (wd h (m / 2)).length = h := wd_length _ _
  rw [hb]
  by_cases hN : h + 1 ≤ N
  · have e1 : sfx (wd h (m / 2)) N = wd h (m / 2) := sfx_self _ (by rw [hl]; omega)
    have e2 : sfx (b :: wd h (m / 2)) N = b :: wd h (m / 2) := sfx_self _ (by rw [List.length_cons, hl]; exact hN)
    rw [e1] at h1 h2
    rw [e2]
    exact ⟨H.step b _ h1, fil_step H b _ i₀ t p h2⟩
  · have e1 : sfx (b :: wd h (m / 2)) N = sfx (wd h (m / 2)) N := by
      unfold sfx
      rw [List.length_cons, hl]
      have e2 : h + 1 - N = (h - N) + 1 := by omega
      rw [e2]
      rfl
    rw [e1]
    exact ⟨h1, h2⟩

/-- The columns of a mask are born on the cell. -/
theorem msk_born (H : Grow S cat B₀) (N : ℕ) (i₀ : Fin 4) (t : Tg 𝒢) (p h : ℕ) (m : ℤ) : ∀ i ∈ msk S cat N i₀ t p h m, ∀ x ∈ Ro S.a S.r,
    gi S.a S.r h x = m → x ∈ bG S cat N i := by
  intro i hi x hx hm
  have h1 := (mem_filter.1 hi).2.1
  refine ⟨hx, ?_⟩
  have e : wd h m = pw S.a S.r h x := by
    rw [← hm]
    rfl
  rw [e] at h1
  rcases le_total h N with hN | hN
  · have s1 : sfx (pw S.a S.r h x) N = pw S.a S.r h x := sfx_self _ ((pw_len S.a S.r h x).le.trans hN)
    have s2 : sfx (pw S.a S.r N x) N = pw S.a S.r N x := sfx_self _ (pw_len S.a S.r N x).le
    rw [s1, ← pw_sfx H.hr hx hN] at h1
    have h2 := H.along (pw S.a S.r N x) hN h1
    rwa [s2] at h2
  · rwa [pw_sfx H.hr hx hN] at h1

/-- The number of the columns born at a point. -/
theorem born_card (H : Grow S cat B₀) (N : ℕ) {Dp : ℕ} (hD : ∀ u, (S.I u).card + (cat u).length ≤ Dp) {x : ℝ} :
    (univ.filter fun i => x ∈ bG S cat N i).card ≤ Dp := by
  obtain ⟨u, hu⟩ : ∃ u, u = pw S.a S.r N x := ⟨_, rfl⟩
  have h1 : (univ.filter fun i => x ∈ bG S cat N i).card ≤ ((S.I u).image Sum.inl ∪ (range (cat u).length).image Sum.inr : Finset (κ ⊕ ℕ)).card := by
    refine card_le_card_of_injOn (fun i => co (gn S cat N i)) ?_ ?_
    · intro i hi
      have h2 : Has S cat u (gn S cat N i) := by
        rw [hu]
        exact (mem_filter.1 (mem_coe.1 hi)).2.2
      refine mem_coe.2 ?_
      show co (gn S cat N i) ∈ _
      rcases hg : gn S cat N i with k | q
      · rw [hg] at h2
        exact mem_union_left _ (mem_image.2 ⟨k, h2, rfl⟩)
      · rw [hg] at h2
        have h3 : (cat u)[q.1]? = some q.2 := h2
        obtain ⟨h4, _⟩ := List.getElem?_eq_some_iff.1 h3
        exact mem_union_right _ (mem_image.2 ⟨q.1, mem_range.2 h4, rfl⟩)
    · intro i hi j hj e
      have h2 : Has S cat u (gn S cat N i) := by
        rw [hu]
        exact (mem_filter.1 (mem_coe.1 hi)).2.2
      have h3 : Has S cat u (gn S cat N j) := by
        rw [hu]
        exact (mem_filter.1 (mem_coe.1 hj)).2.2
      exact gn_inj N (co_inj h2 h3 e)
  refine h1.trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  rw [card_range]
  exact hD u

/-- **The masks satisfy the conditions of the operator bounds.** -/
theorem msk_fam (H : Grow S cat B₀) (N : ℕ) {Dp : ℕ} (hD : ∀ u, (S.I u).card + (cat u).length ≤ Dp) {D : ℝ} (hD2 : B₀ + 1 ≤ D) (hDp : (Dp : ℝ) ≤ D)
    (hε : ∀ k, 1 / D ≤ ‖S.ε k‖) (i₀ : Fin 4) (t : Tg 𝒢) (p : ℕ) :
    Fam S.a S.r D (msk S cat N i₀ t p) (bG S cat N) (fG S cat N) (wG S cat N) where
  bm := bG_meas N
  sm := fun i => (col_l2 (bG_meas N) (by linarith [H.B1] : (0 : ℝ) ≤ B₀) (fG_col H N) (fun j => ⟨wG_nonneg N j, nw_le H _⟩) i).1
  low := fun i => nw_ge H ((div_le_one (by linarith [H.B1])).2 (by linarith [H.B1])) hε _
  born := fun h m i hi x hx hm => msk_born H N i₀ t p h m i hi x hx hm
  inh := fun h m => msk_inh H N i₀ t p h m
  path := ae_of_all _ fun x => (Nat.cast_le.2 (born_card H N hD)).trans hDp
  col := fun i => ae_of_all _ fun x _ =>
    ((col_l2 (l := S.a) (w := S.r) (bG_meas N) (by linarith [H.B1] : (0 : ℝ) ≤ B₀) (fG_col H N) (fun j => ⟨wG_nonneg N j, nw_le H _⟩) i).2 x).trans hD2

/-! ### The correspondence at a cell -/

/-- Factors of columns. -/
theorem colv_smul {P : Type*} (e : ℂ) (φ : ↥(Lp ℂ 2 ν0)) (ε : ℂ) (p : P) : e • colv φ ε p = colv (e • φ) (e * ε) p := by
  refine vec_ext fun q => ?_
  rcases q with _ | q
  · rw [crd_smul, colv_phys, colv_phys]
  · by_cases h : q = p
    · rw [h, crd_smul, colv_priv, colv_priv, smul_smul]
    · rw [crd_smul, colv_ne _ _ h, colv_ne _ _ h, smul_zero]

/-- The vector of a base column with its scaled function and weight. -/
theorem base_vec (H : Grow S cat B₀) (k : κ) (a r : ℝ) :
    colv (cls (nrm a r (nf (tg := tg) S (.inl k)))) ((nw (tg := tg) S (.inl k) : ℂ) * nm (tg := tg) S (.inl k)) (Sum.inl k : κ ⊕ ℕ) =
      (scl S k : ℂ) • colv (cls (nrm a r (S.φ k))) (S.ε k) (Sum.inl k) := by
  have h0 : (‖S.ε k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (H.ε k))
  have e1 : cls (nrm a r (nf (tg := tg) S (.inl k))) = (scl S k : ℂ) • cls (nrm a r (S.φ k)) :=
    Catalog.cls_mul (col_mem (H.φ k) a r) (scl S k : ℂ)
  have e2 : (nw (tg := tg) S (.inl k) : ℂ) * nm (tg := tg) S (.inl k) = (scl S k : ℂ) * S.ε k := by
    show ((scl S k * ‖S.ε k‖ : ℝ) : ℂ) * (S.ε k / (‖S.ε k‖ : ℂ)) = (scl S k : ℂ) * S.ε k
    rw [Complex.ofReal_mul, mul_assoc, mul_div_cancel₀ _ h0]
  rw [e1, e2, colv_smul]

/-- **At a cell the columns of the global mask are the columns of the filter of Section 6.** -/
theorem msk_mch (H : Grow S cat B₀) {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (i₀ : Fin 4) (t : Tg 𝒢) (p : ℕ) :
    Mch (fG S cat N) (wG S cat N) (mG S cat N) (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (lG S cat N (wd h m)) (msk S cat N i₀ t p h m)
      ((S.cel tg (wd h m)).gen (cat (wd h m)) (S.fil (wd h m) i₀ t p)) := by
  have hs : sfx (wd h m) N = wd h m := sfx_self _ (by rw [wd_length]; exact hN)
  obtain ⟨u, hu⟩ : ∃ u, u = wd h m := ⟨_, rfl⟩
  have hex : ∀ {g : GN κ tg}, Has S cat u g → ∃ i, gn S cat N i = g := fun {g} hg => gn_ex hN hm (by rwa [hu] at hg)
  have hmem : ∀ i, i ∈ msk S cat N i₀ t p h m ↔ Has S cat u (gn S cat N i) ∧ Adm S (S.fil u i₀ t p) (gn S cat N i) := by
    intro i
    unfold msk
    rw [mem_filter, hs, ← hu]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩
  rw [← hu]
  unfold Mch
  constructor
  · intro i hi
    obtain ⟨h1, h2⟩ := (hmem i).1 hi
    refine ⟨co (gn S cat N i), lG_pos h1, ?_⟩
    show ∃ e : ℂ, e ≠ 0 ∧ e • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf S (gn S cat N i)))) ((nw S (gn S cat N i) : ℂ) * nm S (gn S cat N i))
      (co (gn S cat N i)) ∈ (S.cel tg u).gen (cat u) (S.fil u i₀ t p)
    rcases hg : gn S cat N i with k | q
    · rw [hg] at h1 h2
      have hs0 : (scl S k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (scl_pos H k).ne'
      refine ⟨(scl S k : ℂ)⁻¹, inv_ne_zero hs0, ?_⟩
      have e1 : (scl S k : ℂ)⁻¹ • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf (tg := tg) S (.inl k))))
          ((nw (tg := tg) S (.inl k) : ℂ) * nm (tg := tg) S (.inl k)) (Sum.inl k : κ ⊕ ℕ) =
            colv (cls (nrm (ca S.a S.r u) (cr S.r u) (S.φ k))) (S.ε k) (Sum.inl k) := by
        rw [base_vec H k, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      exact Or.inl ⟨k, h1, h2.1, h2.2, e1⟩
    · rw [hg] at h1 h2
      refine ⟨1, one_ne_zero, ?_⟩
      have e1 : (1 : ℂ) • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf (tg := tg) S (.inr q))))
          ((nw (tg := tg) S (.inr q) : ℂ) * nm (tg := tg) S (.inr q)) (Sum.inr q.1 : κ ⊕ ℕ) =
            colv (cls (nrm (ca S.a S.r u) (cr S.r u) q.2.fn)) 1 (Sum.inr q.1) := by
        rw [one_smul]
        show colv (cls (nrm (ca S.a S.r u) (cr S.r u) q.2.fn)) (((1 : ℝ) : ℂ) * 1) (Sum.inr q.1) = _
        rw [Complex.ofReal_one, mul_one]
      exact Or.inr ⟨q.1, q.2, h1, h2, e1⟩
  · intro y hy
    rcases hy with ⟨k, hk, h1, h2, rfl⟩ | ⟨n, c, hn, h1, rfl⟩
    · have hk' : Has S cat u (Sum.inl k : GN κ tg) := hk
      obtain ⟨i, hi⟩ := hex hk'
      have h3 : Has S cat u (gn S cat N i) := by rwa [hi]
      refine ⟨i, (hmem i).2 ⟨h3, by rw [hi]; exact ⟨h1, h2⟩⟩, co (gn S cat N i), lG_pos h3, (scl S k : ℂ)⁻¹, ?_⟩
      have hs0 : (scl S k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (scl_pos H k).ne'
      show _ = (scl S k : ℂ)⁻¹ • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf S (gn S cat N i)))) ((nw S (gn S cat N i) : ℂ) *
        nm S (gn S cat N i)) (co (gn S cat N i))
      rw [hi]
      show colv (cls (nrm (ca S.a S.r u) (cr S.r u) (S.φ k))) (S.ε k) (Sum.inl k) = (scl S k : ℂ)⁻¹ •
        colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf (tg := tg) S (.inl k)))) ((nw (tg := tg) S (.inl k) : ℂ) * nm (tg := tg) S (.inl k))
          (Sum.inl k : κ ⊕ ℕ)
      rw [base_vec H k, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    · have hk' : Has S cat u (Sum.inr (n, c) : GN κ tg) := hn
      obtain ⟨i, hi⟩ := hex hk'
      have h3 : Has S cat u (gn S cat N i) := by rwa [hi]
      refine ⟨i, (hmem i).2 ⟨h3, by rw [hi]; exact h1⟩, co (gn S cat N i), lG_pos h3, 1, ?_⟩
      show _ = (1 : ℂ) • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf S (gn S cat N i)))) ((nw S (gn S cat N i) : ℂ) *
        nm S (gn S cat N i)) (co (gn S cat N i))
      rw [hi, one_smul]
      show colv (cls (nrm (ca S.a S.r u) (cr S.r u) c.fn)) 1 (Sum.inr n) =
        colv (cls (nrm (ca S.a S.r u) (cr S.r u) c.fn)) (((1 : ℝ) : ℂ) * 1) (Sum.inr n)
      rw [Complex.ofReal_one, mul_one]

/-! ### The cell of a word -/

/-- The cell of a word in the two notations. -/
theorem cell_word (hr : 0 < S.r) {h : ℕ} {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) :
    lpt S.a S.r h m = ca S.a S.r (wd h m) ∧ gs S.r h = cr S.r (wd h m) ∧ cS S.a S.r h m ⊆ Ro S.a S.r := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
  have e1 := lIdx_wd h h1 h2
  have e2 := wd_length h m
  refine ⟨?_, ?_, ?_⟩
  · rw [ca_idx, e1, e2]
    rfl
  · rw [cr_gs, e2]
  · intro x hx
    have h3 : x ∈ LocalFit.CC S.a S.r (wd h m) := by
      rw [MeanZero.cc_iff hr, e1, e2]
      exact hx
    exact MeanZero.cc_sub_root hr _ h3

variable (S cat) in
/-- **The vector of the cell of the word `wd h m`** in the coordinates of Section 6. -/
def UG (hr : 0 < S.r) (N h : ℕ) (m : ℤ) (F : LV (gd S cat N) S.a S.r) : Vec (κ ⊕ ℕ) :=
  U (gs_pos hr h) (lpt S.a S.r h m) (lG S cat N (wd h m)) (mG S cat N) F

/-! ### The global outputs -/

/-- Words of letters with equal operators. -/
theorem act_cong {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 : Type*} {Pr Pr' : 𝓕 → X →L[ℂ] X} (x : X) :
    ∀ v : List (𝓕 × Bool), (∀ q ∈ v, Pr q.1 = Pr' q.1) → act Pr v x = act Pr' v x
  | [], _ => rfl
  | (f, true) :: v, h => by
      have h1 : Pr f = Pr' f := h (f, true) List.mem_cons_self
      rw [act_true, act_true, act_cong x v fun q hq => h q (List.mem_cons_of_mem _ hq), h1]
  | (f, false) :: v, h => by
      have h1 : Pr f = Pr' f := h (f, false) List.mem_cons_self
      rw [act_false, act_false, act_cong x v fun q hq => h q (List.mem_cons_of_mem _ hq), h1]

/-- **A frozen output with a basic word in front of the root function** is one frozen output: the letters of the basic word get the last
positions. -/
theorem Zfr_ext {d : ℕ} {l w : ℝ} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) {𝒜 : Type*} [Fintype 𝒜]
    (θ : 𝒜 → ℂ) (bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)) (mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)) (mk0 : ℕ → ℕ → ℤ → Finset (Fin d))
    (n : ℕ) (u : List (ℕ × Bool)) (hu : ∀ q ∈ u, q.1 < n) (w0 : List (ℕ × Bool)) (F : LV d l w) (G : 𝒢) (h : ℕ) :
    Zfr hΦ θ bm (fun a j => if j < n then mk a j else mk0 (j - n)) (fun _ => u ++ w0.map fun q => (n + q.1, q.2)) F G h =
      Zfr hΦ θ bm mk (fun _ => u) (act (pf hΦ mk0 h) w0 F) G h := by
  refine sum_congr rfl fun a _ => congrArg (fun y => θ a • y) ?_
  refine congrArg (fun y => MeanZero.PP hΦ (bm a G) h y) ?_
  rw [act_append]
  have e1 : act (pf hΦ (fun j => if j < n then mk a j else mk0 (j - n)) h) (w0.map fun q => (n + q.1, q.2)) F =
      act (pf hΦ mk0 h) w0 F := by
    have h1 := Catalog.act_comp (pf hΦ (fun j => if j < n then mk a j else mk0 (j - n)) h) (fun j : ℕ => n + j) F w0
    refine h1.symm.trans (act_cong F w0 fun q _ => ?_)
    have hlt : ¬ n + q.1 < n := by omega
    show MeanZero.PP hΦ (if n + q.1 < n then mk a (n + q.1) else mk0 (n + q.1 - n)) h = MeanZero.PP hΦ (mk0 q.1) h
    rw [if_neg hlt, Nat.add_sub_cancel_left]
  rw [e1]
  refine act_cong _ u fun q hq => ?_
  show MeanZero.PP hΦ (if q.1 < n then mk a q.1 else mk0 (q.1 - n)) h = MeanZero.PP hΦ (mk a q.1) h
  rw [if_pos (hu q hq)]

variable (S cat) in
/-- The masks of the ball filter of the leaf `lf` in the slot `i₀`, for the list `ps` of pads. -/
def bmG (N : ℕ) (lf : Leaf) (i₀ : Fin 4) (ps : List ℕ) (G : 𝒢) : ℕ → ℤ → Finset (Fin (gd S cat N)) :=
  msk S cat N i₀ (.ball G (jj lf i₀)) (pad ps 0)

/-- The word of targets of the leaf. -/
def twd (𝒢 : Type*) (lf : Leaf) (i₀ : Fin 4) : List (Tg 𝒢 × Bool) := (lf.wd i₀).map fun q => (.cum q.1, q.2)

variable (S cat) in
/-- The masks of the history of the leaf. -/
def mkG (N : ℕ) (lf : Leaf) (i₀ : Fin 4) (ps : List ℕ) (j : ℕ) : ℕ → ℤ → Finset (Fin (gd S cat N)) :=
  msk S cat N i₀ (at1 (.cum 0) (twd 𝒢 lf i₀) j) (pad ps (j + 1))

/-- **The argument (14) of Section 6 is the vector of a global frozen output.**  `F` is a vector function on the root whose vector at the cell is
the basic argument. -/
theorem zf_glob (H : Grow S cat B₀) {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (lf : Leaf) (i₀ : Fin 4)
    {𝒜 : Type*} [Fintype 𝒜] {θ : 𝒜 → ℂ} {pk : 𝒜 → List ℕ} (h1 : ∀ a, (pk a).length = (lf.wd i₀).length + 1 ∧ ∀ p ∈ pk a, p < S.P)
    (h3 : ∀ (Pr : Fil 𝒱 → Vec (κ ⊕ ℕ) →L[ℂ] Vec (κ ⊕ ℕ)) (w' : List ((ℕ → Fil 𝒱) × Bool)), w'.length = (lf.wd i₀).length + 1 →
      ∀ x : Vec (κ ⊕ ℕ), smw Pr S.P w' x = ∑ a, θ a • act Pr (zw w' (pk a)) x) (G : 𝒢) (F : LV (gd S cat N) S.a S.r)
    (hF : UG S cat H.hr N h m F = S.z (wd h m) i₀) :
    UG S cat H.hr N h m (Zfr (hG H N) θ (fun a => bmG S cat N lf i₀ (pk a)) (fun a => mkG S cat N lf i₀ (pk a))
      (fun _ => uu 0 (twd 𝒢 lf i₀)) F G h) = (S.loc (wd h m) (cat (wd h m))).zf lf G i₀ := by
  obtain ⟨e1, e2, e3⟩ := cell_word H.hr hm
  have hlen : (twd 𝒢 lf i₀).length = (lf.wd i₀).length := List.length_map _
  have hM : ∀ (t' : Tg 𝒢) (p : ℕ), (∀ i ∈ msk S cat N i₀ t' p h m, ∀ x ∈ cS S.a S.r h m, x ∈ bG S cat N i) ∧
      Mch (fG S cat N) (wG S cat N) (mG S cat N) (lpt S.a S.r h m) (gs S.r h) (lG S cat N (wd h m)) (msk S cat N i₀ t' p h m)
        ((S.cel tg (wd h m)).gen (cat (wd h m)) (S.fil (wd h m) i₀ t' p)) := by
    intro t' p
    refine ⟨fun i hi x hx => msk_born H N i₀ t' p h m i hi x (e3 hx) hx, ?_⟩
    rw [e1, e2]
    exact msk_mch H hN hm i₀ t' p
  have h5 := U_out (hG H N) H.hr (S.cel tg (wd h m)) (cat (wd h m)) e3 (lG_inj N (wd h m)) (mu := mG S cat N) (fun i => nm_unit H _)
    (fG_col H N) (fun t' p => msk S cat N i₀ t' p) (fun t' p => S.fil (wd h m) i₀ t' p) (fun G => .ball G (jj lf i₀)) (.cum 0) (twd 𝒢 lf i₀)
    (Np := S.P) (θ := θ) (pk := pk) (by rw [hlen]; exact h1) (fun w' hw' x => h3 _ w' (by rw [← hlen]; exact hw') x) G
    (fun t' _ p _ => hM t' p) F
  refine Eq.trans h5 ?_
  have h6 : U (gs_pos H.hr h) (lpt S.a S.r h m) (lG S cat N (wd h m)) (mG S cat N) F = S.z (wd h m) i₀ := hF
  have h7 : (twd 𝒢 lf i₀).map (fun q => ((fun p => S.fil (wd h m) i₀ q.1 p), q.2)) =
      (S.loc (wd h m) (cat (wd h m))).wr i₀ (lf.wd i₀) := by
    rw [S.wr_eq (wd h m) (cat (wd h m)) i₀ (lf.wd i₀)]
    unfold twd
    rw [List.map_map]
    first
      | done
      | rfl
  rw [h6]
  show smr ((S.cel tg (wd h m)).pr (cat (wd h m))) S.P (fun p => S.fil (wd h m) i₀ (.ball G (jj lf i₀)) p) true
    (smw ((S.cel tg (wd h m)).pr (cat (wd h m))) S.P ((twd 𝒢 lf i₀).map fun q => ((fun p => S.fil (wd h m) i₀ q.1 p), q.2)) (S.z (wd h m) i₀)) = _
  rw [h7]
  have h8 : (fun p => S.fil (wd h m) i₀ (.ball G (jj lf i₀)) p) = (S.loc (wd h m) (cat (wd h m))).fam i₀ (.ball G (jj lf i₀)) :=
    funext fun p => (S.fam_eq (wd h m) (cat (wd h m)) i₀ (.ball G (jj lf i₀)) p).symm
  rw [h8]
  rfl

/-- The physical coordinate of the vector of a cell. -/
theorem UG_phys (hr : 0 < S.r) (N : ℕ) {h : ℕ} {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (F : LV (gd S cat N) S.a S.r) :
    crd (UG S cat hr N h m F) none = cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (ph F)) := by
  obtain ⟨e1, e2, _⟩ := cell_word hr hm
  rw [← e1, ← e2]
  exact U_phys (gs_pos hr h) (lG S cat N (wd h m)) (mG S cat N) F

/-- **Formula (14) for the global outputs**: the contribution of a leaf at a cell is the sum over the current groups of the local forms of the
physical coordinates of the four outputs. -/
theorem part_glob (H : Grow S cat B₀) {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) {D₀ : ℝ}
    (hW : Admissible (ca S.a S.r (wd h m)) (cr S.r (wd h m)) D₀ (S.W (wd h m))) (lf : Leaf)
    {𝒜 : Fin 4 → Type*} [∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ}
    (h1 : ∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ p ∈ pk i a, p < S.P)
    (h3 : ∀ i (Pr : Fil 𝒱 → Vec (κ ⊕ ℕ) →L[ℂ] Vec (κ ⊕ ℕ)) (w' : List ((ℕ → Fil 𝒱) × Bool)), w'.length = (lf.wd i).length + 1 →
      ∀ x : Vec (κ ⊕ ℕ), smw Pr S.P w' x = ∑ a, θ i a • act Pr (zw w' (pk i a)) x) (F : Fin 4 → LV (gd S cat N) S.a S.r)
    (hF : ∀ i, UG S cat H.hr N h m (F i) = S.z (wd h m) i) :
    S.part (wd h m) (cat (wd h m)) lf = ∑ G ∈ (S.gr (wd h m)).filter (fun G => S.gc G = lf.col),
      LocalForm.HI (cr S.r (wd h m)) (S.W (wd h m)) fun i => ph (Zfr (hG H N) (θ i) (fun a => bmG S cat N lf i (pk i a))
        (fun a => mkG S cat N lf i (pk i a)) (fun _ => uu 0 (twd 𝒢 lf i)) (F i) G h) := by
  refine sum_congr rfl fun G _ => ?_
  have hrw := cr_pos H.hr (wd h m)
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin 4 → LV (gd S cat N) S.a S.r, Z = fun i => Zfr (hG H N) (θ i) (fun a => bmG S cat N lf i (pk i a))
    (fun a => mkG S cat N lf i (pk i a)) (fun _ => uu 0 (twd 𝒢 lf i)) (F i) G h := ⟨_, rfl⟩
  have hz : ∀ i, (S.loc (wd h m) (cat (wd h m))).zf lf G i = UG S cat H.hr N h m (Z i) := fun i => by
    rw [hZ]
    exact (zf_glob H hN hm lf i (h1 i) (h3 i) G (F i) (hF i)).symm
  have hl2 : ∀ i, L2 (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (ph (Z i)) := fun i =>
    ⟨(ph_ok (Z i)).1, nrm_mem hrw.ne' _ (MeanZero.physL (I := Ro S.a S.r) measurableSet_Ico _ (Z i))⟩
  have e1 : (S.loc (wd h m) (cat (wd h m))).F ((S.loc (wd h m) (cat (wd h m))).zf lf G) =
      Catalog.fl (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (S.W (wd h m)) fun i => cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (ph (Z i))) := by
    show Catalog.fl (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (S.W (wd h m))
      (fun i => crd ((S.loc (wd h m) (cat (wd h m))).zf lf G i) none) = _
    refine congrArg (Catalog.fl (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (S.W (wd h m))) (funext fun i => ?_)
    rw [hz i]
    exact UG_phys H.hr N hm (Z i)
  rw [e1, Sec6.fl_cls hrw hW hl2, hZ]

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# The four arguments of Section 6 as functions on the root

At a cell the basic argument of Section 6 is a finite fit on numbered base columns, and the rolling argument has a physical coordinate only.
Here both are images under the cell map `UG` of vector functions on the whole root.

* **`U_eq`** — a vector of the cell with the two properties of an orthogonal projection is the image of the root projection `PP`;
* `mba` — the global mask of the base columns with a property `A`; `mba_fam`, `mba_mch`, **`UG_base`**;
* **`UG_emb`** — the image of a function without private coordinates;
* `glu` — a function given cell by cell at one depth; `glu_on`, `glu_mem`;
* `cv_priv`, `cv_inner`, `bv_mem`, **`fit_orth`** — the finite fit of `Section05/Lemma5_4.lean`, written with numbered columns, is the orthogonal
  projection on the span of the columns.  Equal functions at different places are different columns, as in the fit.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS cS_meas gi gi_iff gs gs_pos cooL cooL_ae PP PP_symm PP_self gen gen_mem Wo wd wd_length emb emb_phys emb_priv Fam
  root_index)
open Side (PP_mem_Wo)
open Modes (lpt)
open Catalog (Vec crd crd_add crd_sub crd_smul crd_zero sgl sgl_same sgl_ne sgl_norm colv colv_inner colv_phys colv_priv colv_ne Dat Lab)
open LocalFit (ColB ca cr cr_pos CC cls col_mem vec vec_length vec_getD syn_vec phys)
open Ridge (syn IsFit)
open VonNeumann (nrm)
open Decomposition (ν0)
open TagGraph (TagT)
open Separate (Dec)
open Sec6 (sfx sfx_len sfx_self pw pw_len pw_sfx pw_of_mem Ky kd kd_cls cv bv bv_phys getD_mem')
open scoped Classical ComplexConjugate

noncomputable section

/-! ### Uniqueness of the projection at a cell -/

section Unique

variable {d : ℕ} {l w : ℝ} {P : Type*} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (hw : 0 < w)

/-- **A vector in the span of the available columns, with a residual orthogonal to them, is the image of the root projection.** -/
theorem U_eq {h : ℕ} {c : ℤ} (hc : cS l w h c ⊆ Ro l w) {lam : Fin d → Option P} (hl : Inj lam) {mu : Fin d → ℂ}
    (hmu : ∀ i, conj (mu i) * mu i = 1) {mask : ℕ → ℤ → Finset (Fin d)} (hb : ∀ i ∈ mask h c, ∀ x ∈ cS l w h c, x ∈ birth i) {B₀ : ℝ}
    (hφ : ∀ i, (fun x => φ x i) ∈ ColB B₀) {𝒮 : Set (Vec P)} (hM : Mch φ α mu (lpt l w h c) (gs w h) lam (mask h c) 𝒮) (F : LV d l w)
    {y : Vec P} (hy : y ∈ Submodule.span ℂ 𝒮) (ho : ∀ u ∈ 𝒮, (inner ℂ (U (gs_pos hw h) (lpt l w h c) lam mu F - y) u : ℂ) = 0) :
    U (gs_pos hw h) (lpt l w h c) lam mu (PP hΦ mask h F) = y := by
  have hr := gs_pos hw h
  -- the image of the projection lies in the span
  have hmem : U hr (lpt l w h c) lam mu (PP hΦ mask h F) ∈ Submodule.span ℂ 𝒮 := by
    have hle : Wo hΦ mask h ≤ (Submodule.span ℂ 𝒮).comap (Ul hr (lpt l w h c) lam mu) := by
      refine Submodule.span_le.2 ?_
      rintro y ⟨m, i, hi, rfl⟩
      show U hr (lpt l w h c) lam mu (gen hΦ h m i) ∈ Submodule.span ℂ 𝒮
      by_cases hm : m = c
      · subst hm
        obtain ⟨p, hp, e, he, h1⟩ := hM.1 i hi
        rw [U_gen hΦ hw hc hl mu hp (hb i hi)]
        have h2 := (Submodule.span ℂ 𝒮).smul_mem e⁻¹ (Submodule.subset_span h1)
        rw [smul_smul, inv_mul_cancel₀ he, one_smul] at h2
        exact h2
      · rw [U_gen_ne hΦ hw hc lam mu hm i]
        exact Submodule.zero_mem _
    exact hle (PP_mem_Wo hΦ mask hw h F)
  -- its residual is orthogonal to the columns
  have horth : ∀ u ∈ 𝒮, (inner ℂ (U hr (lpt l w h c) lam mu F - U hr (lpt l w h c) lam mu (PP hΦ mask h F)) u : ℂ) = 0 := by
    intro u hu
    obtain ⟨i, hi, p, hp, e, rfl⟩ := hM.2 u hu
    have h1 := U_inner hΦ hw hc hl hp (hmu i) (hb i hi) (hφ i) F
    have h2 := U_inner hΦ hw hc hl hp (hmu i) (hb i hi) (hφ i) (PP hΦ mask h F)
    have h3 : (inner ℂ (gen hΦ h c i) (PP hΦ mask h F) : ℂ) = inner ℂ (gen hΦ h c i) F := by
      rw [← PP_symm hΦ mask h, PP_self hΦ mask (gen_mem hΦ hi)]
    rw [inner_smul_right, ← inner_conj_symm (𝕜 := ℂ), inner_sub_right, h1, h2, h3, sub_self, map_zero, mul_zero]
  -- the difference
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = U hr (lpt l w h c) lam mu (PP hΦ mask h F) - y := ⟨_, rfl⟩
  have k1 : ∀ u ∈ 𝒮, (inner ℂ δ u : ℂ) = 0 := by
    intro u hu
    have e : δ = (U hr (lpt l w h c) lam mu F - y) - (U hr (lpt l w h c) lam mu F - U hr (lpt l w h c) lam mu (PP hΦ mask h F)) := by
      rw [hδ]
      abel
    rw [e, inner_sub_left, ho u hu, horth u hu, sub_zero]
  have k2 : ∀ v ∈ Submodule.span ℂ 𝒮, (inner ℂ δ v : ℂ) = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => (inner ℂ δ v : ℂ) = 0) k1 ?_ ?_ ?_ hv
    · exact inner_zero_right _
    · intro v v' _ _ h1 h2
      rw [inner_add_right, h1, h2, add_zero]
    · intro s v _ h1
      rw [inner_smul_right, h1, mul_zero]
  have k3 : δ ∈ Submodule.span ℂ 𝒮 := by
    rw [hδ]
    exact Submodule.sub_mem _ hmem hy
  have k4 : δ = 0 := inner_self_eq_zero.1 (k2 δ k3)
  rw [hδ] at k4
  exact sub_eq_zero.1 k4

theorem slo_zero (q : Option P) : slo q 0 = 0 := by
  rcases q with _ | p
  · exact slo_none 0
  · rw [slo_some]
    refine norm_eq_zero.1 ?_
    rw [sgl_norm, norm_zero]

end Unique

/-! ### Global masks of base columns -/

section Masks

variable {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT} {S : Dat κ 𝒱 𝒢} {cat : List Bool → List (Lab tg)} {B₀ : ℝ}

/-- Presence passes to the children of a cell. -/
theorem has_sfx (H : Grow S cat B₀) (N h : ℕ) (m : ℤ) {g : GN κ tg} (h1 : Has S cat (sfx (wd h (m / 2)) N) g) :
    Has S cat (sfx (wd (h + 1) m) N) g := by
  obtain ⟨b, hb⟩ : ∃ b, wd (h + 1) m = b :: wd h (m / 2) := ⟨_, rfl⟩
  have hl : (wd h (m / 2)).length = h := wd_length _ _
  rw [hb]
  by_cases hN : h + 1 ≤ N
  · have e1 : sfx (wd h (m / 2)) N = wd h (m / 2) := sfx_self _ (by rw [hl]; omega)
    have e2 : sfx (b :: wd h (m / 2)) N = b :: wd h (m / 2) := sfx_self _ (by rw [List.length_cons, hl]; exact hN)
    rw [e1] at h1
    rw [e2]
    exact H.step b _ h1
  · have e1 : sfx (b :: wd h (m / 2)) N = sfx (wd h (m / 2)) N := by
      unfold sfx
      rw [List.length_cons, hl]
      have e2 : h + 1 - N = (h - N) + 1 := by omega
      rw [e2]
      rfl
    rw [e1]
    exact h1

/-- A name present at a cell is present at the end of the paths through the cell. -/
theorem has_born (H : Grow S cat B₀) (N h : ℕ) (m : ℤ) {g : GN κ tg} (h1 : Has S cat (sfx (wd h m) N) g) {x : ℝ} (hx : x ∈ Ro S.a S.r)
    (hm : gi S.a S.r h x = m) : Has S cat (pw S.a S.r N x) g := by
  have e : wd h m = pw S.a S.r h x := by
    rw [← hm]
    rfl
  rw [e] at h1
  rcases le_total h N with hN | hN
  · have s1 : sfx (pw S.a S.r h x) N = pw S.a S.r h x := sfx_self _ ((pw_len S.a S.r h x).le.trans hN)
    have s2 : sfx (pw S.a S.r N x) N = pw S.a S.r N x := sfx_self _ (pw_len S.a S.r N x).le
    rw [s1, ← pw_sfx H.hr hx hN] at h1
    have h2 := H.along (pw S.a S.r N x) hN h1
    rwa [s2] at h2
  · rwa [pw_sfx H.hr hx hN] at h1

variable (S cat) in
/-- **The global mask of the base columns with the property `A`**; below the depth `N` it does not change. -/
def mba (N : ℕ) (A : κ → Prop) (h : ℕ) (m : ℤ) : Finset (Fin (gd S cat N)) :=
  univ.filter fun i => ∃ k, gn S cat N i = (Sum.inl k : GN κ tg) ∧ k ∈ S.I (sfx (wd h m) N) ∧ A k

theorem mba_inh (H : Grow S cat B₀) (N : ℕ) (A : κ → Prop) (h : ℕ) (m : ℤ) : mba S cat N A h (m / 2) ⊆ mba S cat N A (h + 1) m := by
  intro i hi
  obtain ⟨k, h1, h2, h3⟩ := (mem_filter.1 hi).2
  have h2' : Has S cat (sfx (wd h (m / 2)) N) (Sum.inl k : GN κ tg) := h2
  have h4 : Has S cat (sfx (wd (h + 1) m) N) (Sum.inl k : GN κ tg) := has_sfx H N h m h2'
  exact mem_filter.2 ⟨mem_univ i, k, h1, h4, h3⟩

theorem mba_born (H : Grow S cat B₀) (N : ℕ) (A : κ → Prop) (h : ℕ) (m : ℤ) : ∀ i ∈ mba S cat N A h m, ∀ x ∈ Ro S.a S.r,
    gi S.a S.r h x = m → x ∈ bG S cat N i := by
  intro i hi x hx hm
  obtain ⟨k, h1, h2, _⟩ := (mem_filter.1 hi).2
  have h2' : Has S cat (sfx (wd h m) N) (Sum.inl k : GN κ tg) := h2
  have h3 : Has S cat (pw S.a S.r N x) (gn S cat N i) := by
    rw [h1]
    exact has_born H N h m h2' hx hm
  exact ⟨hx, h3⟩

/-- **The masks of base columns satisfy the conditions of the operator bounds.** -/
theorem mba_fam (H : Grow S cat B₀) (N : ℕ) {Dp : ℕ} (hD : ∀ u, (S.I u).card + (cat u).length ≤ Dp) {D : ℝ} (hD2 : B₀ + 1 ≤ D)
    (hDp : (Dp : ℝ) ≤ D) (hε : ∀ k, 1 / D ≤ ‖S.ε k‖) (A : κ → Prop) :
    Fam S.a S.r D (mba S cat N A) (bG S cat N) (fG S cat N) (wG S cat N) :=
  let f0 := msk_fam H N hD hD2 hDp hε 0 (.cum 0) 0
  { bm := f0.bm
    sm := f0.sm
    low := f0.low
    born := fun h m i hi x hx hm => mba_born H N A h m i hi x hx hm
    inh := fun h m => mba_inh H N A h m
    path := f0.path
    col := f0.col }

/-- The vectors of the base columns with the property `A` at a cell. -/
def bS (S : Dat κ 𝒱 𝒢) (A : κ → Prop) (u : List Bool) : Set (Vec (κ ⊕ ℕ)) :=
  {y | ∃ k ∈ S.I u, A k ∧ y = colv (cls (nrm (ca S.a S.r u) (cr S.r u) (S.φ k))) (S.ε k) (Sum.inl k)}

/-- **At a cell the columns of the mask `mba` are the base columns with the property `A`.** -/
theorem mba_mch (H : Grow S cat B₀) {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (A : κ → Prop) :
    Mch (fG S cat N) (wG S cat N) (mG S cat N) (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (lG S cat N (wd h m)) (mba S cat N A h m)
      (bS S A (wd h m)) := by
  have hs : sfx (wd h m) N = wd h m := sfx_self _ (by rw [wd_length]; exact hN)
  obtain ⟨u, hu⟩ : ∃ u, u = wd h m := ⟨_, rfl⟩
  have hmem : ∀ i, i ∈ mba S cat N A h m ↔ ∃ k, gn S cat N i = (Sum.inl k : GN κ tg) ∧ k ∈ S.I u ∧ A k := by
    intro i
    unfold mba
    rw [mem_filter, hs, ← hu]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩
  have hs0 : ∀ k, (scl S k : ℂ) ≠ 0 := fun k => Complex.ofReal_ne_zero.2 (scl_pos H k).ne'
  have key : ∀ k, (scl S k : ℂ)⁻¹ • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf (tg := tg) S (.inl k))))
      ((nw (tg := tg) S (.inl k) : ℂ) * nm (tg := tg) S (.inl k)) (Sum.inl k : κ ⊕ ℕ) =
        colv (cls (nrm (ca S.a S.r u) (cr S.r u) (S.φ k))) (S.ε k) (Sum.inl k) := fun k => by
    rw [base_vec H k, smul_smul, inv_mul_cancel₀ (hs0 k), one_smul]
  rw [← hu]
  unfold Mch
  constructor
  · intro i hi
    obtain ⟨k, hg, h1, h2⟩ := (hmem i).1 hi
    have h3 : Has S cat u (gn S cat N i) := by
      rw [hg]
      exact h1
    refine ⟨co (gn S cat N i), lG_pos h3, (scl S k : ℂ)⁻¹, inv_ne_zero (hs0 k), ?_⟩
    show (scl S k : ℂ)⁻¹ • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf S (gn S cat N i)))) ((nw S (gn S cat N i) : ℂ) *
      nm S (gn S cat N i)) (co (gn S cat N i)) ∈ bS S A u
    rw [hg]
    exact ⟨k, h1, h2, key k⟩
  · rintro y ⟨k, h1, h2, rfl⟩
    have hk' : Has S cat (wd h m) (Sum.inl k : GN κ tg) := by
      rw [← hu]
      exact h1
    obtain ⟨i, hi⟩ := gn_ex hN hm hk'
    have h3 : Has S cat u (gn S cat N i) := by
      rw [hi]
      exact h1
    refine ⟨i, (hmem i).2 ⟨k, hi, h1, h2⟩, co (gn S cat N i), lG_pos h3, (scl S k : ℂ)⁻¹, ?_⟩
    show _ = (scl S k : ℂ)⁻¹ • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf S (gn S cat N i)))) ((nw S (gn S cat N i) : ℂ) *
      nm S (gn S cat N i)) (co (gn S cat N i))
    rw [hi]
    exact (key k).symm

/-- **The image of a projection on base columns** is every vector of the cell with the two properties of the projection. -/
theorem UG_base (H : Grow S cat B₀) {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (A : κ → Prop)
    (F : LV (gd S cat N) S.a S.r) {y : Vec (κ ⊕ ℕ)} (hy : y ∈ Submodule.span ℂ (bS S A (wd h m)))
    (ho : ∀ u ∈ bS S A (wd h m), (inner ℂ (UG S cat H.hr N h m F - y) u : ℂ) = 0) :
    UG S cat H.hr N h m (PP (hG H N) (mba S cat N A) h F) = y := by
  obtain ⟨e1, e2, e3⟩ := cell_word H.hr hm
  have hM : Mch (fG S cat N) (wG S cat N) (mG S cat N) (lpt S.a S.r h m) (gs S.r h) (lG S cat N (wd h m)) (mba S cat N A h m)
      (bS S A (wd h m)) := by
    rw [e1, e2]
    exact mba_mch H hN hm A
  exact U_eq (hG H N) H.hr e3 (lG_inj N (wd h m)) (mu := mG S cat N) (fun i => nm_unit H _) (mask := mba S cat N A)
    (fun i hi x hx => mba_born H N A h m i hi x (e3 hx) hx) (fG_col H N) hM F hy ho

/-- **The image of a function without private coordinates.** -/
theorem UG_emb (hr : 0 < S.r) (N : ℕ) {h : ℕ} {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) {f : ℝ → ℂ}
    (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro S.a S.r))) :
    UG S cat hr N h m (emb (gd S cat N) hf) = sgl none (cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) f)) := by
  obtain ⟨e1, e2, e3⟩ := cell_word hr hm
  have e := cell_ico (l := S.a) hr h m
  have k0 : cp (gs_pos hr h) (lpt S.a S.r h m) 0 (emb (gd S cat N) hf) = cls (nrm (lpt S.a S.r h m) (gs S.r h) f) := by
    refine cp_of (gs_pos hr h) ?_
    filter_upwards [emb_phys (d := gd S cat N) hf] with x a1 hx
    rw [← e] at hx
    rw [a1, Set.indicator_of_mem (e3 hx)]
  have k1 : ∀ j : Fin (gd S cat N), cp (gs_pos hr h) (lpt S.a S.r h m) j.succ (emb (gd S cat N) hf) = 0 := by
    intro j
    have g1 : cp (gs_pos hr h) (lpt S.a S.r h m) j.succ (emb (gd S cat N) hf) = cls (nrm (lpt S.a S.r h m) (gs S.r h) fun _ => 0) := by
      refine cp_of (gs_pos hr h) ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x a1 _
      rw [emb_priv hf j]
      exact a1
    rw [g1]
    exact cls_zero_fun
  have k2 : ∑ i : Fin (gd S cat N), slo (lG S cat N (wd h m) i) (mG S cat N i • cp (gs_pos hr h) (lpt S.a S.r h m) i.succ
      (emb (gd S cat N) hf)) = 0 := sum_eq_zero fun i _ => by rw [k1 i, smul_zero, slo_zero]
  show sgl none (cp (gs_pos hr h) (lpt S.a S.r h m) 0 (emb (gd S cat N) hf)) + ∑ i : Fin (gd S cat N), slo (lG S cat N (wd h m) i)
    (mG S cat N i • cp (gs_pos hr h) (lpt S.a S.r h m) i.succ (emb (gd S cat N) hf)) = _
  rw [k0, k2, add_zero, e1, e2]

/-- The cell map is linear. -/
theorem UG_sub (hr : 0 < S.r) (N h : ℕ) (m : ℤ) (F G : LV (gd S cat N) S.a S.r) :
    UG S cat hr N h m (F - G) = UG S cat hr N h m F - UG S cat hr N h m G :=
  map_sub (Ul (gs_pos hr h) (lpt S.a S.r h m) (lG S cat N (wd h m)) (mG S cat N)) F G

end Masks

/-! ### Functions given cell by cell -/

section Glue

variable {a r : ℝ}

/-- **The function which is `G u` on the cell of every word `u` of length `n`.** -/
def glu (a r : ℝ) (n : ℕ) (G : List Bool → ℝ → ℂ) : ℝ → ℂ := fun x => G (pw a r n x) x

theorem glu_on (hr : 0 < r) (G : List Bool → ℝ → ℂ) {u : List Bool} {x : ℝ} (hx : x ∈ CC a r u) : glu a r u.length G x = G u x := by
  show G (pw a r u.length x) x = G u x
  rw [pw_of_mem hr hx]

/-- On a cell the class of the glued function is the class of its piece. -/
theorem glu_cls (hr : 0 < r) (G : List Bool → ℝ → ℂ) (u : List Bool) :
    cls (nrm (ca a r u) (cr r u) (glu a r u.length G)) = cls (nrm (ca a r u) (cr r u) (G u)) := by
  refine cls_ext ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  have hp := cr_pos hr u
  have h1 := mul_nonneg hp.le ht.1
  have h2 : cr r u * t < cr r u * 1 := mul_lt_mul_of_pos_left ht.2 hp
  have h3 : ca a r u + cr r u * t ∈ CC a r u := ⟨by linarith, by linarith⟩
  exact glu_on hr G h3

theorem glu_mem (hr : 0 < r) (n : ℕ) {G : List Bool → ℝ → ℂ} (hG : ∀ u, MemLp (G u) 2 ((volume : Measure ℝ).restrict (Ro a r))) :
    MemLp (glu a r n G) 2 ((volume : Measure ℝ).restrict (Ro a r)) := by
  have hI : MeasurableSet (Ro a r) := measurableSet_Ico
  have h1 : MemLp (fun x => ∑ m ∈ Finset.Ico (0 : ℤ) (2 ^ n), (cS a r n m).indicator (G (wd n m)) x) 2
      ((volume : Measure ℝ).restrict (Ro a r)) := memLp_finsetSum _ fun m _ => (hG (wd n m)).indicator (cS_meas a r n m).nullMeasurableSet
  refine (memLp_congr_ae ?_).1 h1
  filter_upwards [ae_restrict_mem hI] with x hx
  have h2 : gi a r n x ∈ Finset.Ico (0 : ℤ) (2 ^ n) := root_index hr n hx
  show ∑ m ∈ Finset.Ico (0 : ℤ) (2 ^ n), (cS a r n m).indicator (G (wd n m)) x = glu a r n G x
  rw [sum_eq_single (gi a r n x)]
  · have h3 : x ∈ cS a r n (gi a r n x) := rfl
    rw [Set.indicator_of_mem h3]
    rfl
  · intro m _ hm
    exact Set.indicator_of_notMem (fun h3 => hm (Eq.symm h3)) _
  · exact fun h3 => absurd h2 h3

end Glue

/-! ### The finite fit in numbered columns -/

section Fit

variable {g H : ℕ} {Z a r : ℝ}

/-- The private coordinates of the vector of a numbered base column. -/
theorem cv_priv (k : Ky g H Z) (k₀ : Fin 4 × ℕ × (ℝ → ℂ)) :
    crd (cv g H Z a r k₀) (some (Sum.inl k)) = if k.1 = k₀ then cls (fun _ : ℝ => (1 : ℂ)) else 0 := by
  unfold cv
  by_cases h : Nonempty (Dec g H Z k₀.1 k₀.2.2)
  · rw [dif_pos h, crd_smul]
    by_cases e : k.1 = k₀
    · have e1 : k = ⟨k₀, h⟩ := Subtype.ext e
      rw [if_pos e, e1, colv_priv, smul_smul, mul_inv_cancel₀ (kd (⟨k₀, h⟩ : Ky g H Z)).s0, one_smul]
    · have e1 : (Sum.inl k : Ky g H Z ⊕ ℕ) ≠ Sum.inl ⟨k₀, h⟩ := fun h1 => e (congrArg Subtype.val (Sum.inl_injective h1))
      rw [if_neg e, colv_ne _ _ e1, smul_zero]
  · have e : ¬ k.1 = k₀ := fun e => h (by
      rw [← e]
      exact k.2)
    rw [dif_neg h, crd_zero, if_neg e]

/-- The scalar product with the vector of a numbered base column. -/
theorem cv_inner {B₀ : ℝ} (k : Ky g H Z) (h2 : k.1.2.2 ∈ ColB B₀) (w : Vec (Ky g H Z ⊕ ℕ)) :
    (inner ℂ (cv g H Z a r k.1) w : ℂ) = inner ℂ (cls (nrm a r k.1.2.2)) (crd w none) +
      inner ℂ (cls fun _ : ℝ => (1 : ℂ)) (crd w (some (Sum.inl k))) := by
  have e : cv g H Z a r k.1 = (kd k).s • colv (cls (nrm a r (kd k).A.eval)) (kd k).s⁻¹ (Sum.inl k) := dif_pos k.2
  have e1 : conj (kd k).s * conj (kd k).s⁻¹ = 1 := by rw [← map_mul (starRingEnd ℂ), mul_inv_cancel₀ (kd k).s0, map_one]
  have e2 : conj (kd k).s * (inner ℂ (cls (nrm a r (kd k).A.eval)) (crd w none) : ℂ) = inner ℂ (cls (nrm a r k.1.2.2)) (crd w none) := by
    rw [← inner_smul_left, kd_cls k h2 a r]
  rw [e, inner_smul_left, colv_inner, mul_add, e2, ← mul_assoc, e1, one_mul]

/-- The combination lies in the span of the columns. -/
theorem bv_mem {s : Fin 4} {T : List (ℕ × (ℝ → ℂ))} (c : ℕ → ℂ) {V : Submodule ℂ (Vec (Ky g H Z ⊕ ℕ))}
    (h : ∀ q ∈ T, cv g H Z a r (s, q) ∈ V) : bv g H Z a r s T c ∈ V :=
  Submodule.sum_mem _ fun _ hj => Submodule.smul_mem _ _ (h _ (getD_mem' (mem_range.1 hj)))

theorem one_inner : (inner ℂ (cls fun _ : ℝ => (1 : ℂ)) (cls fun _ : ℝ => (1 : ℂ)) : ℂ) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, Catalog.one_norm_eq]
  norm_num

/-- **The finite fit is an orthogonal projection**: the residual is orthogonal to all numbered columns of the list. -/
theorem fit_orth (hg : 1 ≤ g) {B₀ : ℝ} {T : List (ℕ × (ℝ → ℂ))} (hT : T.Nodup) (hn : ∀ q ∈ T, Bands.Nice g H Z q.2)
    (hB : ∀ q ∈ T, q.2 ∈ ColB B₀) (s : Fin 4) {x : ↥(Lp ℂ 2 ν0)} {c : ℕ → ℂ} (hc : IsFit x (vec a r (T.map Prod.snd)) c)
    {q : ℕ × (ℝ → ℂ)} (hq : q ∈ T) : (inner ℂ (cv g H Z a r (s, q)) (sgl none x - bv g H Z a r s T c) : ℂ) = 0 := by
  by_cases h : Nonempty (Dec g H Z (s, q).1 (s, q).2.2)
  · obtain ⟨k, hk⟩ : ∃ k : Ky g H Z, k = ⟨(s, q), h⟩ := ⟨_, rfl⟩
    have hk1 : k.1 = (s, q) := by rw [hk]
    obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hq
    have hj' : j < (T.map Prod.snd).length := by
      rw [List.length_map]
      exact hj
    have hB' : ∀ ψ ∈ T.map Prod.snd, ψ ∈ ColB B₀ := fun ψ hψ => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hψ
      exact hB q' hq'
    -- the physical coordinate of the residual
    have p0 : crd (sgl none x - bv g H Z a r s T c) none = x - syn (vec a r (T.map Prod.snd)) c := by
      rw [crd_sub, sgl_same, bv_phys hg hn hB, syn_vec hB']
    -- its private coordinate
    have p1 : crd (sgl none x - bv g H Z a r s T c) (some (Sum.inl k)) = -(c j • cls fun _ : ℝ => (1 : ℂ)) := by
      have g1 : crd (bv g H Z a r s T c) (some (Sum.inl k)) = c j • cls fun _ : ℝ => (1 : ℂ) := by
        unfold bv
        rw [Sec6.crd_sum, sum_eq_single j]
        · have g2 : k.1 = (s, T.getD j (0, 0)) := by rw [hk1, List.getD_eq_getElem _ _ hj, hjq]
          rw [crd_smul, cv_priv, if_pos g2]
        · intro i hi hij
          have hi1 := mem_range.1 hi
          have g2 : ¬ k.1 = (s, T.getD i (0, 0)) := by
            intro g3
            rw [hk1, List.getD_eq_getElem _ _ hi1, ← hjq] at g3
            exact hij (hT.getElem_inj_iff.1 (congrArg Prod.snd g3)).symm
          rw [crd_smul, cv_priv, if_neg g2, smul_zero]
        · exact fun g2 => absurd (mem_range.2 hj) g2
      rw [crd_sub, sgl_ne (Option.some_ne_none _), g1, zero_sub]
    -- the orthogonality relation of the fit
    have p2 : (inner ℂ (cls (nrm a r q.2)) (x - syn (vec a r (T.map Prod.snd)) c) : ℂ) = c j := by
      have g1 := hc j (by rw [vec_length]; exact hj')
      have g2 : (vec a r (T.map Prod.snd)).getD j 0 = cls (nrm a r q.2) := by
        rw [vec_getD a r (T.map Prod.snd) hj', List.getD_eq_getElem _ _ hj', List.getElem_map, hjq]
      rwa [g2] at g1
    have p3 : (inner ℂ (cls (nrm a r k.1.2.2)) (x - syn (vec a r (T.map Prod.snd)) c) : ℂ) = c j := by
      rw [hk1]
      exact p2
    have hB2 : k.1.2.2 ∈ ColB B₀ := by
      rw [hk1]
      exact hB q hq
    rw [← hk1, cv_inner k hB2, p0, p1, p3, inner_neg_right, inner_smul_right, one_inner, mul_one, add_neg_cancel]
  · have e : cv g H Z a r (s, q) = 0 := dif_neg h
    rw [e, inner_zero_left]

/-- Splitting of a combination at a place of the list. -/
theorem bv_split (s : Fin 4) (T T' : List (ℕ × (ℝ → ℂ))) (c : ℕ → ℂ) :
    bv g H Z a r s (T ++ T') c = bv g H Z a r s T c + bv g H Z a r s T' fun j => c (T.length + j) := by
  unfold bv
  rw [List.length_append, sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun j _ => ?_)
  · rw [List.getD_append _ _ _ _ (mem_range.1 hj)]
  · rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Only the coefficients at places of the list matter. -/
theorem bv_congr (s : Fin 4) (T : List (ℕ × (ℝ → ℂ))) {c c' : ℕ → ℂ} (h : ∀ j < T.length, c j = c' j) :
    bv g H Z a r s T c = bv g H Z a r s T c' := by
  unfold bv
  exact sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]

theorem bv_neg (s : Fin 4) (T : List (ℕ × (ℝ → ℂ))) (c : ℕ → ℂ) : bv g H Z a r s T (fun j => -c j) = -bv g H Z a r s T c := by
  unfold bv
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => neg_smul _ _

end Fit

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# One attempt of Section 10.1 in the notation of Sections 7 and 8

The data `attD` of an attempt, with the closed catalogue of `attempt_loc`, satisfy the growth conditions `Grow`.  So the permanent labels, the
masks and the operator bounds of `Section07/Uses.lean` and `Section07/Uses.lean` apply to them.

* `cB`, `kd_bd` — a bound for the pure base columns; `dat_fil` — the masks of Section 6 grow along the paths; **`dat_grow`**;
* `dat_eps`, `dat_card` — the private weights and the number of the columns; **`dat_fam`**, **`dat_famb`** — all masks satisfy `Fam` with one
  constant;
* `Abs` — the base columns of a slot, without the older family or only from it; **`fit_glob`** — a finite fit at a cell is a root projection;
* `emt` — the vector `(f, 0)`; `rtA` — **the root function of an argument**: `P_M F - P_{M'} F` for a basic argument, and a function given
  cell by cell without private coordinates for a rolling one;
* **`attz_glob`** — at every cell the argument of Section 6 is the image of its root function;
* **`att_part`** — the contribution of a leaf of (14) at a cell of the attempt is the sum over the current groups of the local forms of the
  physical coordinates of four root outputs `Zfr`.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro PP wd wd_length emb Fam gi rol rol_meas dlL_bound cc_suffix)
open Mask (GroupData)
open Modes (Zfr)
open Catalog (Vec crd sgl colv smw act Dat Lab Leaf Fil Tg)
open LocalFit (ColB ca cr cr_pos CC cf cls col_mem vec phys L2)
open Ridge (IsFit fit_isFit)
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open TagGraph (TagT dist_axioms)
open Separate (Dec)
open Near (ph)
open Sec6 (sfx tgl tgl_mem tgl_len tgl_snd tgl_res tgl_nodup BCol Ky Vy Vx TreeP kd cv bv dL dL_facts pM dM nV ret)
open Sec10 (prt prt_app lsT lsT_snd lsT_len lsT_mem lsT_sub seg_prt attB attz attD rl arg rar arg_ok ca_below wW wW_eq Hs Ms Ys SegSet wo dw
  ca_wo cr_wo iv_wo index_range wo_app wT nrm_local adm_cell DK)
open Bands (Bar hco)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### Bounds for the pure base columns -/

/-- The bound for the pure base columns. -/
def cB (g H : ℕ) : ℝ := (2 * (H : ℝ) + 1) ^ ⌊Real.log H⌋₊ * (H : ℝ) ^ g

theorem one_le_cB {g H : ℕ} (hH : 1 ≤ H) : 1 ≤ cB g H := by
  have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h2 : (1 : ℝ) ≤ 2 * (H : ℝ) + 1 := by linarith
  unfold cB
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) (one_le_pow₀ h1)

theorem kd_bd {g H : ℕ} {Z : ℝ} (k : Ky g H Z) : (kd k).A.eval ∈ ColB (cB g H) := by
  have hcx := (kd k).cx
  have h0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  refine ⟨Detect.cx_measurable hcx, fun y => (hcx.eval_bound y).trans ?_⟩
  unfold cB
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.le_floor hcx.dim)) (pow_nonneg h0 g)

/-! ### The growth conditions -/

section Data

variable {g H : ℕ} {Z : ℝ} {B : BCol g H Z} {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}
  {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Vec (Ky g H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}

theorem sfx_cons (c : Bool) (u : List Bool) : sfx (c :: u) u.length = u := by
  have e : (c :: u).length - u.length = 1 := by
    rw [List.length_cons]
    omega
  unfold sfx
  rw [e, List.drop_one, List.tail_cons]

/-- **The masks of Section 6 grow along the paths**: the vertices are inherited, the colours decrease, and the distances decrease. -/
theorem dat_fil (hd : 36 ≤ T.d) (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2)) (c : Bool) (u : List Bool) (i : Fin 4) (p : ℕ) :
    ∀ t : Tg (ℕ × GroupData), ((B.dat T x y a r W z Act P).fil u i t p).mask ⊆ ((B.dat T x y a r W z Act P).fil (c :: u) i t p).mask := by
  have hs : sfx (c :: u) u.length = u := sfx_cons c u
  have hn : u.length ≤ (c :: u).length := by
    rw [List.length_cons]
    exact Nat.le_succ _
  have hvl := (T.pre c u).subset
  intro t
  cases t with
  | cum m =>
    intro v hv
    obtain ⟨hv1, v', hv', hc, hdist⟩ : v.1 ∈ T.vl u ∧ ∃ v' : Vy (3 * H), v'.1 ∈ T.vl u ∧ T.col x y u v'.1 ≤ m ∧
        TagGraph.dist T.len T.dmax T.Hed T.Kd (T.s₀ + u.length) v.1 v'.1 ≤ 10 * (P : ℝ) * ((T.d ^ 30 - m + 1 : ℕ) : ℝ) + p + 1 := hv
    have h1 : T.col x y (c :: u) v'.1 ≤ m := by
      have h2 := T.col_anti (x := x) (y := y) hd hsize hn (v := v'.1) (by
        rw [hs]
        exact hv')
      rw [hs] at h2
      exact h2.trans hc
    have h3 : TagGraph.dist T.len T.dmax T.Hed T.Kd (T.s₀ + (c :: u).length) v.1 v'.1 ≤
        10 * (P : ℝ) * ((T.d ^ 30 - m + 1 : ℕ) : ℝ) + p + 1 := by
      have h4 : (u.length : ℤ) ≤ ((c :: u).length : ℤ) := by exact_mod_cast hn
      have h5 : T.s₀ + (u.length : ℤ) ≤ T.s₀ + ((c :: u).length : ℤ) := by linarith
      exact ((dist_axioms T.len T.hlen T.dmax T.Hed T.Kd).2.2.2.2 _ _ v.1 v'.1 h5).trans hdist
    show v.1 ∈ T.vl (c :: u) ∧ ∃ v' : Vy (3 * H), v'.1 ∈ T.vl (c :: u) ∧ T.col x y (c :: u) v'.1 ≤ m ∧
        TagGraph.dist T.len T.dmax T.Hed T.Kd (T.s₀ + (c :: u).length) v.1 v'.1 ≤ 10 * (P : ℝ) * ((T.d ^ 30 - m + 1 : ℕ) : ℝ) + p + 1
    exact ⟨hvl hv1, v', hvl hv', h1, h3⟩
  | ball G j =>
    have h1 : ∀ h : ℝ, T.Bm x y u G h ⊆ T.Bm x y (c :: u) G h := fun h => by
      have h2 := T.Bm_mono (x := x) (y := y) hn G h
      rwa [hs] at h2
    intro v hv
    exact h1 _ hv

/-- **The data of a segment grow along the paths**, for every inherited catalogue. -/
theorem dat_grow (hr : 0 < r) (hH : 1 ≤ H) (hd : 36 ≤ T.d) (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))} (hcat : ∀ c u, cat u <+: cat (c :: u)) :
    Grow (B.dat T x y a r W z Act P) cat (cB g H) where
  hr := hr
  B1 := one_le_cB hH
  I := fun c u => B.I_mono c u
  cat := hcat
  fil := fun c u i t p => dat_fil hd hsize c u i p t
  φ := fun k => kd_bd k
  ε := fun k => inv_ne_zero (kd k).s0

/-- The private weights are bounded below. -/
theorem dat_eps {D : ℝ} (hD : max Z 1 ≤ D) (k : Ky g H Z) : 1 / D ≤ ‖(B.dat T x y a r W z Act P).ε k‖ := by
  have h0 : 0 < ‖(kd k).s‖ := norm_pos_iff.2 (kd k).s0
  have h1 : ‖(kd k).s‖ ≤ D := ((kd k).sZ.trans (le_max_left _ _)).trans hD
  show 1 / D ≤ ‖(kd k).s⁻¹‖
  rw [norm_inv, one_div]
  exact inv_anti₀ h0 h1

/-- The number of the columns at a cell. -/
theorem dat_card {Q Nc : ℕ} (hQ : ∀ i w, (B.ls i w).length ≤ Q) {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}
    (hN : ∀ u, (cat u).length ≤ Nc) (u : List Bool) : ((B.dat T x y a r W z Act P).I u).card + (cat u).length ≤ 4 * Q + Nc :=
  Nat.add_le_add (B.card_I fun i => hQ i u) (hN u)

/-- **The masks of all targets satisfy the conditions of the operator bounds**, with one constant. -/
theorem dat_fam {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))} {Q Nc : ℕ} {D : ℝ}
    (G : Grow (B.dat T x y a r W z Act P) cat (cB g H)) (hQ : ∀ i w, (B.ls i w).length ≤ Q) (hN : ∀ u, (cat u).length ≤ Nc)
    (h1 : cB g H + 1 ≤ D) (h2 : ((4 * Q + Nc : ℕ) : ℝ) ≤ D) (h3 : max Z 1 ≤ D) (N : ℕ) (i : Fin 4) (t : Tg (ℕ × GroupData)) (p : ℕ) :
    Fam a r D (msk (B.dat T x y a r W z Act P) cat N i t p) (bG (B.dat T x y a r W z Act P) cat N) (fG (B.dat T x y a r W z Act P) cat N)
      (wG (B.dat T x y a r W z Act P) cat N) :=
  msk_fam G N (dat_card hQ hN) h1 h2 (dat_eps h3) i t p

/-- **The masks of base columns satisfy them with the same constant.** -/
theorem dat_famb {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))} {Q Nc : ℕ} {D : ℝ}
    (G : Grow (B.dat T x y a r W z Act P) cat (cB g H)) (hQ : ∀ i w, (B.ls i w).length ≤ Q) (hN : ∀ u, (cat u).length ≤ Nc)
    (h1 : cB g H + 1 ≤ D) (h2 : ((4 * Q + Nc : ℕ) : ℝ) ≤ D) (h3 : max Z 1 ≤ D) (N : ℕ) (A : Ky g H Z → Prop) :
    Fam a r D (mba (B.dat T x y a r W z Act P) cat N A) (bG (B.dat T x y a r W z Act P) cat N) (fG (B.dat T x y a r W z Act P) cat N)
      (wG (B.dat T x y a r W z Act P) cat N) :=
  mba_fam G N (dat_card hQ hN) h1 h2 (dat_eps h3) A

/-! ### Finite fits as root projections -/

/-- **The base columns of the slot `s`**: those of the older family (`o` true), or the other ones (`o` false). -/
def Abs (s : Fin 4) (o : Prop) (k : Ky g H Z) : Prop := k.1.1 = s ∧ (k.1.2.1 % 3 = 2 ↔ o)

/-- **A finite fit at a cell is the image of a root projection.**  `L'` is the part of the numbered list of the slot `s` which belongs to the
mask, and `c` are the coefficients of the fit of `f` on this part. -/
theorem fit_glob (hg : 1 ≤ g) {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}
    (G : Grow (B.dat T x y a r W z Act P) cat (cB g H)) {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (s : Fin 4)
    (o : Prop) {L' : List (ℕ × (ℝ → ℂ))} (hL : ∀ q, q ∈ L' ↔ q ∈ B.ls s (wd h m) ∧ (q.1 % 3 = 2 ↔ o)) (hT : L'.Nodup) {B₀ : ℝ}
    (hn : ∀ q ∈ L', Bands.Nice g H Z q.2) (hB : ∀ q ∈ L', q.2 ∈ ColB B₀) {f : ℝ → ℂ}
    (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro a r))) {c : ℕ → ℂ}
    (hc : IsFit (cls (nrm (ca a r (wd h m)) (cr r (wd h m)) f)) (vec (ca a r (wd h m)) (cr r (wd h m)) (L'.map Prod.snd)) c) :
    UG (B.dat T x y a r W z Act P) cat G.hr N h m
        (PP (hG G N) (mba (B.dat T x y a r W z Act P) cat N (Abs s o)) h (emb (gd (B.dat T x y a r W z Act P) cat N) hf)) =
      bv g H Z (ca a r (wd h m)) (cr r (wd h m)) s L' c := by
  have hF : UG (B.dat T x y a r W z Act P) cat G.hr N h m (emb (gd (B.dat T x y a r W z Act P) cat N) hf) =
      sgl none (cls (nrm (ca a r (wd h m)) (cr r (wd h m)) f)) := UG_emb G.hr N hm hf
  refine UG_base G hN hm (Abs s o) _ ?_ ?_
  · -- the combination lies in the span
    refine bv_mem c fun q hq => ?_
    obtain ⟨q1, q2⟩ := (hL q).1 hq
    by_cases hne : Nonempty (Dec g H Z (s, q).1 (s, q).2.2)
    · obtain ⟨k, hk⟩ : ∃ k : Ky g H Z, k = ⟨(s, q), hne⟩ := ⟨_, rfl⟩
      have hk1 : k.1 = (s, q) := by rw [hk]
      have e : cv g H Z (ca a r (wd h m)) (cr r (wd h m)) k.1 = (kd k).s •
          colv (cls (nrm (ca a r (wd h m)) (cr r (wd h m)) (kd k).A.eval)) (kd k).s⁻¹ (Sum.inl k) := dif_pos k.2
      have hI : k ∈ B.I (wd h m) := (B.mem_I).2 (by
        rw [hk1]
        exact q1)
      have hA : Abs s o k := by
        unfold Abs
        rw [hk1]
        exact ⟨rfl, q2⟩
      rw [← hk1, e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hI, hA, rfl⟩)
    · have e : cv g H Z (ca a r (wd h m)) (cr r (wd h m)) (s, q) = 0 := dif_neg hne
      rw [e]
      exact Submodule.zero_mem _
  · -- the residual is orthogonal to the columns
    rintro v ⟨k, hk, ⟨h1, h2⟩, rfl⟩
    have hk1 : k.1 = (s, k.1.2) := Prod.ext h1 rfl
    have hq0 : k.1.2 ∈ B.ls k.1.1 (wd h m) := (B.mem_I).1 hk
    have hq : k.1.2 ∈ L' := (hL k.1.2).2 ⟨by rwa [h1] at hq0, h2⟩
    have h3 := fit_orth (a := ca a r (wd h m)) (r := cr r (wd h m)) hg hT hn hB s hc hq
    have e : cv g H Z (ca a r (wd h m)) (cr r (wd h m)) k.1 = (kd k).s •
        colv (cls (nrm (ca a r (wd h m)) (cr r (wd h m)) (kd k).A.eval)) (kd k).s⁻¹ (Sum.inl k) := dif_pos k.2
    rw [← hk1, e, inner_smul_left] at h3
    have h4 : conj (kd k).s ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 (kd k).s0
    have h5 := (mul_eq_zero.1 h3).resolve_left h4
    rw [hF, ← inner_conj_symm (𝕜 := ℂ)]
    show conj (inner ℂ (colv (cls (nrm (ca a r (wd h m)) (cr r (wd h m)) (kd k).A.eval)) (kd k).s⁻¹ (Sum.inl k))
      (sgl none (cls (nrm (ca a r (wd h m)) (cr r (wd h m)) f)) - bv g H Z (ca a r (wd h m)) (cr r (wd h m)) s L' c) : ℂ) = 0
    rw [h5, map_zero]

end Data

/-! ### Root functions of the arguments -/

/-- The vector function `(f, 0)`, for square integrable `f`. -/
def emt (d : ℕ) (l w : ℝ) (f : ℝ → ℂ) : LV d l w := if h : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w)) then emb d h else 0

theorem emt_eq {d : ℕ} {l w : ℝ} {f : ℝ → ℂ} (h : MemLp f 2 ((volume : Measure ℝ).restrict (Ro l w))) : emt d l w f = emb d h := dif_pos h

/-- **The root function of an argument in the slot `s`**, for the cells of depth `h`.  A rolling argument has only a physical coordinate, which
is given cell by cell by `v`; a basic argument is the difference of two root projections of the input `f`. -/
def rtA {g H : ℕ} {Z B₀ : ℝ} {𝒱 𝒢 : Type*} {tg : 𝒱 → TagT} {S : Dat (Ky g H Z) 𝒱 𝒢} {cat : List Bool → List (Lab tg)} (G : Grow S cat B₀) (N : ℕ)
    (s : Fin 4) (roll : Prop) (f : ℝ → ℂ) (v : List Bool → ℝ → ℂ) (h : ℕ) : LV (gd S cat N) S.a S.r :=
  if roll then emt (gd S cat N) S.a S.r (glu S.a S.r h v)
  else PP (hG G N) (mba S cat N (Abs s False)) h (emt (gd S cat N) S.a S.r f) -
    PP (hG G N) (mba S cat N (Abs s True)) h (emt (gd S cat N) S.a S.r f)

/-- A function with normalized norm at most one is square integrable on the interval. -/
theorem mem_cell {A s : ℝ} (hs : 0 < s) {f : ℝ → ℂ} (mf : Measurable f) (h : eLpNorm (nrm A s f) 2 ν0 ≤ 1) :
    MemLp f 2 ((volume : Measure ℝ).restrict (Set.Ico A (A + s))) := by
  rw [nrm_local _ hs mf 2] at h
  have h3 : MemLp f 2 ((ENNReal.ofReal s)⁻¹ • (volume : Measure ℝ).restrict (Set.Ico A (A + s))) := memLp_iff.2 (h.trans_lt ENNReal.one_lt_top)
  refine MemLp.of_measure_le_smul (c := ENNReal.ofReal s) ENNReal.ofReal_ne_top (le_of_eq ?_) h3
  rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, one_smul]

section Attempt

variable {c0 C0 qe Λ η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)}
  {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)}

/-- The inputs are square integrable on the root of the attempt. -/
theorem inp_mem (hs : SegSet c0 C0 qe 5 K N₁ Λ η L V S₀ w σ f Y G M M' L₂ L₃) (hQ : cellInterval L Q ⊆ cellInterval L V) (i : Fin 4) :
    MemLp (f i) 2 ((volume : Measure ℝ).restrict (Ro (cellLeft L Q) (L.scale Q.1))) := by
  have hr := L.scale_pos V.1
  have h1 := mem_cell (cr_pos hr []) (hs.data.meas i) (hs.data.two i [] hs.data.root)
  refine h1.mono_measure (Measure.restrict_mono ?_ le_rfl)
  have e : Ro (cellLeft L Q) (L.scale Q.1) = CC (cellLeft L V) (L.scale V.1) (wo L V Q) := by
    show Set.Ico (cellLeft L Q) (cellLeft L Q + L.scale Q.1) = Set.Ico (ca (cellLeft L V) (L.scale V.1) (wo L V Q))
      (ca (cellLeft L V) (L.scale V.1) (wo L V Q) + cr (L.scale V.1) (wo L V Q))
    rw [ca_wo hQ, cr_wo hQ]
  rw [e]
  exact cc_suffix hr List.nil_suffix

/-- The rolling arguments are square integrable on every interval. -/
theorem roll_mem (hs : SegSet c0 C0 qe 5 K N₁ Λ η L V S₀ w σ f Y G M M' L₂ L₃) {p : Fin 3} {i : Fin 4} (h : rl p i) (v : List Bool) (A s : ℝ) :
    MemLp (arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v) 2 ((volume : Measure ℝ).restrict (Ro A s)) := by
  have hB : (1 : ℝ) ≤ Real.exp K := Real.one_le_exp (Nat.cast_nonneg K)
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ro A s)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ico_lt_top⟩
  have key : ∀ {h : ℝ → ℂ} {L' : Bool → List Bool → List (ℝ → ℂ)} {Q' : ℕ}, MeanZero.Lists L' (Real.exp K) Q' →
      MemLp (rol (cellLeft L V) (L.scale V.1) h L' K v) 2 ((volume : Measure ℝ).restrict (Ro A s)) := by
    intro h L' Q' hL
    obtain ⟨C, hC⟩ := dlL_bound (a := cellLeft L V) (r := L.scale V.1) (f := h) hL hB K v
    obtain ⟨C', hC'⟩ := dlL_bound (a := cellLeft L V) (r := L.scale V.1) (f := h) hL hB 0 v
    refine MemLp.of_bound (rol_meas hL v).aestronglyMeasurable (C + C') (ae_of_all _ fun y => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (hC _) (hC' _))
  have e : arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v = rar (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v := if_pos h
  rw [e]
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · have e' : rar (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v = rol (cellLeft L V) (L.scale V.1) (f 2) L₂ K v := if_pos h1
    rw [e']
    exact key hs.data.h₂
  · have h2 : ¬ i = 2 := by
      rw [h1]
      decide
    have e' : rar (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v = rol (cellLeft L V) (L.scale V.1) (f 3) L₃ K v := if_neg h2
    rw [e']
    exact key hs.data.h₃

/-- The numbered list of a role splits into the columns of the new family and the columns of the older family. -/
theorem lsT_iff (i : Fin 4) (u : List Bool) (q : ℕ × (ℝ → ℂ)) :
    (q ∈ tgl 0 (prt M L₂ L₃ true i u) ++ tgl 1 (prt M L₂ L₃ false i u) ↔ q ∈ lsT M M' L₂ L₃ i u ∧ (q.1 % 3 = 2 ↔ False)) ∧
      (q ∈ tgl 2 (M' i u) ↔ q ∈ lsT M M' L₂ L₃ i u ∧ (q.1 % 3 = 2 ↔ True)) := by
  have h1 : q ∈ tgl 0 (prt M L₂ L₃ true i u) ++ tgl 1 (prt M L₂ L₃ false i u) → ¬ q.1 % 3 = 2 := by
    intro h
    rcases List.mem_append.1 h with h | h
    · have := tgl_res (by norm_num) h
      omega
    · have := tgl_res (by norm_num) h
      omega
  have h2 : q ∈ tgl 2 (M' i u) → q.1 % 3 = 2 := fun h => tgl_res (by norm_num) h
  unfold lsT
  constructor
  · constructor
    · exact fun h => ⟨List.mem_append_left _ h, iff_false_intro (h1 h)⟩
    · rintro ⟨h, h3⟩
      exact (List.mem_append.1 h).resolve_right fun h4 => h3.1 (h2 h4)
  · constructor
    · exact fun h => ⟨List.mem_append_right _ h, iff_true_intro (h2 h)⟩
    · rintro ⟨h, h3⟩
      exact (List.mem_append.1 h).resolve_left fun h4 => h1 h4 (h3.2 trivial)

/-- The columns of the new family are different. -/
theorem new_nodup (i : Fin 4) (u : List Bool) : (tgl 0 (prt M L₂ L₃ true i u) ++ tgl 1 (prt M L₂ L₃ false i u)).Nodup := by
  refine List.Nodup.append (tgl_nodup _ _) (tgl_nodup _ _) ?_
  intro q h1 h2
  have h3 := tgl_res (by norm_num) h1
  have h4 := tgl_res (by norm_num) h2
  omega

variable {m₀ P d1 Hed Kd b : ℕ}

/-- **At every cell the argument of Section 6 is the image of its root function.**  `D` is a set of data on the attempt with root `Q` whose
base columns are those of the segment. -/
theorem attz_glob (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hQ : cellInterval L Q ⊆ cellInterval L V)
    (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3) (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}
    (Gr : Grow (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) {N h : ℕ} (hN : h ≤ N)
    {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (hG : wd h m ++ wo L V Q ∈ G) (s : Fin 4) :
    UG (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat Gr.hr N h m
        (rtA Gr N s (rl p (σ.symm s)) (f (σ.symm s)) (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q)) h) =
      attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p (wd h m) s := by
  have hr := L.scale_pos Q.1
  obtain ⟨i, hi⟩ : ∃ i, i = σ.symm s := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = wd h m ++ wo L V Q := ⟨_, rfl⟩
  obtain ⟨g1, g2⟩ := ca_below hQ (wd h m)
  rw [← hv] at hG g1 g2
  unfold attz
  rw [← hi, ← hv, if_pos hG]
  by_cases hp : rl p i
  · -- a rolling argument
    have hmem : ∀ u, MemLp (arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i (u ++ wo L V Q)) 2
        ((volume : Measure ℝ).restrict (Ro (cellLeft L Q) (L.scale Q.1))) := fun u => roll_mem hs hp _ _ _
    have hgl := glu_mem hr h hmem
    have e : rtA Gr N s (rl p i) (f i) (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i (u ++ wo L V Q)) h =
        emb (gd (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N) hgl :=
      (if_pos hp).trans (emt_eq hgl)
    have h1 := glu_cls (a := cellLeft L Q) hr (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i (u ++ wo L V Q)) (wd h m)
    have h2 := UG_emb (S := attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) (cat := cat) Gr.hr N hm hgl
    rw [wd_length] at h1
    rw [if_pos hp, e]
    refine h2.trans ?_
    show sgl none (cls (nrm (ca (cellLeft L Q) (L.scale Q.1) (wd h m)) (cr (L.scale Q.1) (wd h m))
      (glu (cellLeft L Q) (L.scale Q.1) h fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i (u ++ wo L V Q)))) = _
    rw [h1, hv]
    first
      | done
      | rfl
  · -- a basic argument
    have hf := inp_mem hs hQ i
    have e : rtA Gr N s (rl p i) (f i) (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i (u ++ wo L V Q)) h =
        PP (TrilinearHilbert.Manuscript.Sec7.hG Gr N) (mba _ cat N (Abs s False)) h (emb _ hf) - PP (TrilinearHilbert.Manuscript.Sec7.hG Gr N) (mba _ cat N (Abs s True)) h (emb _ hf) :=
      (if_neg hp).trans (congrArg (fun F => PP (TrilinearHilbert.Manuscript.Sec7.hG Gr N) (mba _ cat N (Abs s False)) h F - PP (TrilinearHilbert.Manuscript.Sec7.hG Gr N) (mba _ cat N (Abs s True)) h F)
        (emt_eq hf))
    rw [if_neg hp, e, UG_sub]
    -- the two lists
    obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = tgl 0 (prt M L₂ L₃ true i v) ++ tgl 1 (prt M L₂ L₃ false i v) := ⟨_, rfl⟩
    obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = tgl 2 (M' i v) := ⟨_, rfl⟩
    have t1 : T₁.map Prod.snd = M i v := by
      rw [hT₁, List.map_append, tgl_snd, tgl_snd, prt_app hs.data.e₂ hs.data.e₃]
    have t2 : T₂.map Prod.snd = M' i v := by rw [hT₂, tgl_snd]
    have l1 : T₁.length = (M i v).length := by rw [← t1, List.length_map]
    have l2 : T₂.length = (M' i v).length := by rw [← t2, List.length_map]
    have hls : (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).ls s (wd h m) = lsT M M' L₂ L₃ i v := by
      show lsT M M' L₂ L₃ (σ.symm s) (wd h m ++ wo L V Q) = _
      rw [← hi, ← hv]
    have k1 : ∀ q, q ∈ T₁ ↔ q ∈ (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).ls s (wd h m) ∧
        (q.1 % 3 = 2 ↔ False) := fun q => by
      rw [hls, hT₁]
      exact (lsT_iff i v q).1
    have k2 : ∀ q, q ∈ T₂ ↔ q ∈ (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).ls s (wd h m) ∧
        (q.1 % 3 = 2 ↔ True) := fun q => by
      rw [hls, hT₂]
      exact (lsT_iff i v q).2
    have s1 : ∀ q ∈ T₁, q.2 ∈ M i v := fun q hq => by
      rw [← t1]
      exact List.mem_map.2 ⟨q, hq, rfl⟩
    have s2 : ∀ q ∈ T₂, q.2 ∈ M' i v := fun q hq => by
      rw [← t2]
      exact List.mem_map.2 ⟨q, hq, rfl⟩
    -- the two fits
    have f1 : IsFit (cls (nrm (ca (cellLeft L Q) (L.scale Q.1) (wd h m)) (cr (L.scale Q.1) (wd h m)) (f i)))
        (vec (ca (cellLeft L Q) (L.scale Q.1) (wd h m)) (cr (L.scale Q.1) (wd h m)) (T₁.map Prod.snd))
          (cf (cellLeft L V) (L.scale V.1) (f i) v (M i v)) := by
      rw [t1, g1, g2]
      exact fit_isFit _ _
    have f2 : IsFit (cls (nrm (ca (cellLeft L Q) (L.scale Q.1) (wd h m)) (cr (L.scale Q.1) (wd h m)) (f i)))
        (vec (ca (cellLeft L Q) (L.scale Q.1) (wd h m)) (cr (L.scale Q.1) (wd h m)) (T₂.map Prod.snd))
          (cf (cellLeft L V) (L.scale V.1) (f i) v (M' i v)) := by
      rw [t2, g1, g2]
      exact fit_isFit _ _
    have p1 := fit_glob (by norm_num : 1 ≤ 5) Gr hN hm s False k1 (by
      rw [hT₁]
      exact new_nodup i v) (fun q hq => hs.data.nice i v q.2 (s1 q hq)) (fun q hq => hs.data.bdd i v q.2 (s1 q hq)) hf f1
    have p2 := fit_glob (by norm_num : 1 ≤ 5) Gr hN hm s True k2 (by
      rw [hT₂]
      exact tgl_nodup _ _) (fun q hq => hs.data.nice' i v q.2 (s2 q hq)) (fun q hq => hs.data.bdd' i v q.2 (s2 q hq)) hf f2
    -- the coefficients
    have c1 : ∀ j < T₁.length, hco G (cellLeft L V) (L.scale V.1) (f i) (M i v) (M' i v) v j = cf (cellLeft L V) (L.scale V.1) (f i) v (M i v) j := by
      intro j hj
      rw [l1] at hj
      unfold hco
      rw [if_pos hG, if_pos hj]
    have c2 : ∀ j < T₂.length, hco G (cellLeft L V) (L.scale V.1) (f i) (M i v) (M' i v) v (T₁.length + j) =
        -cf (cellLeft L V) (L.scale V.1) (f i) v (M' i v) j := by
      intro j hj
      rw [l2] at hj
      have h1 : ¬ (M i v).length + j < (M i v).length := by omega
      unfold hco
      rw [l1, if_pos hG, if_neg h1, Nat.add_sub_cancel_left, if_pos hj]
    have e3 : lsT M M' L₂ L₃ i v = T₁ ++ T₂ := by
      rw [hT₁, hT₂]
      rfl
    rw [e3, bv_split, bv_congr s T₁ c1, bv_congr s T₂ c2, bv_neg, ← sub_eq_add_neg]
    exact congrArg₂ (· - ·) p1 p2

/-- **The contribution of a leaf at a cell of the attempt.**  `θ` and `pk` are the weights and the pads of the smeared words (`pads_ex`).  The sum
runs over the current groups with the colour of the leaf, and the four arguments are the physical coordinates of the root outputs `Zfr`. -/
theorem att_part (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃)
    (hQ : cellInterval L Q ⊆ cellInterval L V) (hSS : S ⊆ S₀) (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) (hd : 10 ≤ dL d1 (Hs m₀ K))
    (p : Fin 3) (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}
    (Gr : Grow (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) {N : ℕ}
    {I : GridCell} (hI : I ∈ S) (hN : dw Q I ≤ N) (lf : Leaf) {𝒜 : Fin 4 → Type*} [∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ}
    {pk : ∀ i, 𝒜 i → List ℕ} (h1 : ∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ p ∈ pk i a, p < P)
    (h3 : ∀ i (Pr : Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), smw Pr P w' x = ∑ a, θ i a • act Pr (zw w' (pk i a)) x) :
    (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟).part (wo L Q I) (cat (wo L Q I)) lf =
      ∑ Γ ∈ ((attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟).gr (wo L Q I)).filter (fun Γ =>
          (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟).gc Γ = lf.col),
        LocalForm.HI (L.scale I.1) (w I) fun s => ph (Zfr (hG Gr N) (θ s)
          (fun a => bmG (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N lf s (pk s a))
          (fun a => mkG (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N lf s (pk s a))
          (fun _ => uu 0 (twd (ℕ × GroupData) lf s))
          (rtA Gr N s (rl p (σ.symm s)) (f (σ.symm s))
            (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q)) (dw Q I)) Γ (dw Q I)) := by
  have hIQ := hSQ I hI
  have hm : gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I) ∈ Finset.Ico (0 : ℤ) (2 ^ dw Q I) := Finset.mem_Ico.2 (index_range hIQ)
  have hu : wo L Q I = wd (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I)) := rfl
  have hword : wd (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I)) ++ wo L V Q ∈ G := by
    rw [← hu, ← wo_app hQ hIQ]
    exact hs.word I (hSS hI)
  have hW : Admissible (ca (cellLeft L Q) (L.scale Q.1) (wo L Q I)) (cr (L.scale Q.1) (wo L Q I)) (DK C0) (wW L Q S w (wo L Q I)) := by
    rw [ca_wo hIQ, cr_wo hIQ, wW_eq hSQ hI]
    exact adm_cell hc0 hC0 (hs.adm I (hSS hI))
  have h4 := part_glob Gr hN hm (D₀ := DK C0) hW lf h1 h3
    (fun s => rtA Gr N s (rl p (σ.symm s)) (f (σ.symm s))
      (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q)) (dw Q I))
    fun s => attz_glob hs hQ hd p X₁ X₂ 𝒟 Gr hN hm hword s
  refine Eq.trans h4 (sum_congr rfl fun Γ _ => ?_)
  show LocalForm.HI (cr (L.scale Q.1) (wo L Q I)) (wW L Q S w (wo L Q I)) _ = _
  rw [cr_wo hIQ, wW_eq hSQ hI]
  first
    | done
    | rfl

/-- The number of vertices at a cell of the tree of an attempt, and its bound in terms of the length of the delays. -/
theorem att_size (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (d1 : ℕ) (u : List Bool) :
    ((((attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).vl u).length : ℕ) : ℝ) <
      (3 / 2 : ℝ) ^ (dL d1 (Hs m₀ K) - 2) := by
  obtain ⟨_, _, f3⟩ := dL_facts d1 (Hs m₀ K)
  have hV1 : 1 ≤ nV (Hs m₀ K) := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨_, k2, _⟩ := Mask.size_hyp hV1 f3
  have hvl : ((attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).vl u).length ≤ nV (Hs m₀ K) :=
    (BCol.vl_len _ fun i => (lsT_len hs.data.e₂ hs.data.e₃ (σ.symm i) (u ++ wo L V Q)).le.trans
      (hs.data.len (σ.symm i) (u ++ wo L V Q))).trans (Nat.le_succ _)
  exact lt_of_le_of_lt (Nat.cast_le.2 hvl) k2

/-- **The data of an attempt grow along the paths.** -/
theorem att_grow (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hH : 2 ≤ Hs m₀ K) (hd : 10 ≤ dL d1 (Hs m₀ K))
    (p : Fin 3) (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))} (hcat : ∀ c u, cat u <+: cat (c :: u)) :
    Grow (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K)) :=
  dat_grow (B := attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q))
    (T := (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree (L.scale Q.1) (dM (Hs m₀ K)) Hed Kd
      (pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd) (x := X₁) (y := X₂) (L.scale_pos Q.1) (by omega) (dL_facts d1 (Hs m₀ K)).2.1
    (fun u => att_size hs d1 u) hcat

end Attempt

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# Lemma 6.5 for the groups of one attempt: the separation condition `Sepd`

The ball masks of the current groups of one colour satisfy all hypotheses `Sepd` of Lemma 6.5, with certificates by later active cells.

* `gbx`, `gbx_card`, **`gp_box`** — the group data of a cell without failure lie in a finite set, whose size is polynomial in the number of
  vertices and in the largest delay; `Gc` — the groups of one colour, a finite type;
* `gp_col` — groups with the same colour number have the same colour data, also on different paths;
* **`tree_sep`** — Lemma 6.4 (3) on the tree: the masks of two groups of one colour on two nested cells, with certificates on possibly
  different branches, are at distance greater than one at the finer cell;
* `Crt` — the certificates; `lsl`, `lvx` — the slot and the vertex of a permanent label; `lab_src` — its function is a source of its tag, up
  to a factor;
* `Sp` — separated labels; `sp_mis` — their columns are nearly orthogonal on every cell;
* **`dat_sepd`** — the hypotheses `Sepd` of Lemma 6.5;
* `sep_small`, `small_of` — the choice of the exponent `Kx` in `attempt_loc` which makes the mismatch bound small enough;
* **`att_sepd`** — `Sepd` for one attempt, from the conclusions of `attempt_loc`.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (Ro gi wd wd_length root_index cc_sub_root)
open Mask (GroupData Color PathData prim high coh selL groupOf groupOf_shift groupOf_col2 colour_metadata2 mark_rng central_of_data pres Central
  InMask mask_separation g_nonneg g2_nonneg)
open Catalog (Dat Lab Fil Tg Sslot)
open LocalFit (ColB ca cr cr_pos CC)
open TagGraph (TagT dist_axioms)
open Separate (IsRes Src)
open Side (Sepd)
open Sec6 (sfx sfx_len sfx_self sfx_sfx pw pw_len pw_sfx pw_mem BCol Ky Vy Vx TreeP kd tree_len dL dL_facts pM dM nV nV_qp d_bound kL poly_qp
  ret)
open Sec10 (seg_prt attB attz attD wW Hs SegSet wo wT sizes lsT_len)
open Quasi (qp qp_mono one_le_qp mul_le_qp add_le_qp nat_le_qp)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### The finite set of the group data -/

/-- The group data with entries below `b`. -/
def gbx (b : ℕ) : Finset GroupData :=
  ((range b ×ˢ Finset.Ico (0 : ℤ) b ×ˢ range b ×ˢ range b ×ˢ range b ×ˢ range b ×ˢ Finset.Ico (0 : ℤ) b) ×ˢ
    (range b ×ˢ range b ×ˢ range b)).image fun q =>
      { col := { round := q.1.1, g := q.1.2.1, level := if q.1.2.2.1 = 0 then none else some (q.1.2.2.1 - 1), l := q.1.2.2.2.1,
                 n := q.1.2.2.2.2.1, hround := q.1.2.2.2.2.2.1, g2 := q.1.2.2.2.2.2.2 }
        z := q.2.1
        a := q.2.2.1
        block := q.2.2.2 }

theorem gbx_card (b : ℕ) : (gbx b).card ≤ b ^ 10 := by
  unfold gbx
  refine card_image_le.trans (le_of_eq ?_)
  have h : (Finset.Ico (0 : ℤ) b).card = b := by rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
  rw [card_product, card_product, card_product, card_product, card_product, card_product, card_product, card_product, card_product, h,
    card_range]
  ring

section Tree

variable {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}

/-- **The group data of a vertex at a cell without failure are bounded.** -/
theorem gp_box (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2)) {w : List Bool} (hw : ¬ T.Bad x y w) {v : TagT}
    (hv : v ∈ T.vl w) {Nv : ℕ} (hN : (T.vl w).length ≤ Nv) : T.gp x y w v ∈ gbx (T.d + Nv + 2) := by
  obtain ⟨h1, h2, h3⟩ := T.av_spec (x := x) (y := y) hv
  have ht := T.time hv
  have n1 : prim (T.Q x y w) (T.idx w v) T.s₀ w.length ≠ none := fun h => hw ⟨_, h3, Or.inl h⟩
  have n2 : high (T.Q x y w) (T.idx w v) T.s₀ w.length ≠ none := fun h => hw ⟨_, h3, Or.inr h⟩
  have hc := T.central hsize hw hv
  have hsz : (T.Q x y w).size (T.s₀ + w.length) ≤ Nv := by
    rw [T.size_at, sfx_self w le_rfl]
    exact hN
  -- the selected data, counted from the admission of the vertex
  obtain ⟨G, hG⟩ : ∃ G, G = T.gp x y w v := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = w.length - T.av w v := ⟨_, rfl⟩
  have hG' : G = groupOf (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀ := by
    rw [ha₀, ← groupOf_shift, ht, hG]
    first
      | done
      | rfl
  rw [← ht, Mask.prim_shift, ← ha₀] at n1
  rw [← ht, Mask.high_shift, ← ha₀] at n2
  obtain ⟨ρ, g, z, ρ', g', a, hx, hy, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := mark_rng (q := T.Q x y w) (fun s => hsize _) h2 n1 n2
  have hd : (T.Q x y w).d0 = T.d := rfl
  rw [hd] at r1 r3 r4 r5 r6 r7 r9
  have q1 : G.col.round = ρ := by
    rw [hG']
    show ((prim (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀).getD (0, 0, 0)).1 = ρ
    rw [hx, Option.getD_some]
  have q2 : G.col.g = g := by
    rw [hG']
    show ((prim (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀).getD (0, 0, 0)).2.1 = g
    rw [hx, Option.getD_some]
  have q3 : G.col.hround = ρ' := by
    rw [hG']
    show ((high (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀).getD (0, 0, 0)).1 = ρ'
    rw [hy, Option.getD_some]
  have q4 : G.col.g2 = g' := by
    rw [hG']
    show ((high (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀).getD (0, 0, 0)).2.1 = g'
    rw [hy, Option.getD_some]
  have q5 : G.col.l = (selL (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀).1 := by
    rw [hG']
    rfl
  have q6 : G.col.n = (selL (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀).2 := by
    rw [hG']
    rfl
  have q7 : G.col.level = if coh (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀ = 0 then none
      else some (coh (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀ - 1) := by
    rw [hG']
    rfl
  rw [← hG] at hc
  have z1 : G.z ≤ Nv := (mem_Icc.1 hc.z_mem).2.trans hsz
  have z2 : G.a ≤ Nv := (mem_Icc.1 hc.a_mem).2.trans hsz
  have z3 : G.block ≤ Nv := by
    have h4 := hc.cohort
    cases h5 : G.col.level with
    | none =>
      rw [h5] at h4
      have h6 : G.block = 0 := h4.2
      omega
    | some e =>
      rw [h5] at h4
      have h6 : (T.Q x y w).size (T.s₀ + w.length) / 2 ^ e = 2 * G.block + 1 := h4.2
      have h7 := Nat.div_le_self ((T.Q x y w).size (T.s₀ + w.length)) (2 ^ e)
      omega
  rw [← hG]
  unfold gbx
  refine mem_image.2 ⟨((G.col.round, G.col.g, coh (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀, G.col.l, G.col.n, G.col.hround, G.col.g2),
    G.z, G.a, G.block), ?_, ?_⟩
  · refine mem_product.2 ⟨mem_product.2 ⟨mem_range.2 ?_, mem_product.2 ⟨Finset.mem_Ico.2 ⟨?_, ?_⟩, mem_product.2 ⟨mem_range.2 ?_,
      mem_product.2 ⟨mem_range.2 ?_, mem_product.2 ⟨mem_range.2 ?_, mem_product.2 ⟨mem_range.2 ?_, Finset.mem_Ico.2 ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩,
      mem_product.2 ⟨mem_range.2 ?_, mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩⟩⟩
    · show G.col.round < T.d + Nv + 2
      omega
    · show 0 ≤ G.col.g
      omega
    · show G.col.g < ((T.d + Nv + 2 : ℕ) : ℤ)
      omega
    · show coh (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀ < T.d + Nv + 2
      omega
    · show G.col.l < T.d + Nv + 2
      omega
    · show G.col.n < T.d + Nv + 2
      omega
    · show G.col.hround < T.d + Nv + 2
      omega
    · show 0 ≤ G.col.g2
      omega
    · show G.col.g2 < ((T.d + Nv + 2 : ℕ) : ℤ)
      omega
    · show G.z < T.d + Nv + 2
      omega
    · show G.a < T.d + Nv + 2
      omega
    · show G.block < T.d + Nv + 2
      omega
  · show (⟨⟨G.col.round, G.col.g, if coh (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀ = 0 then none
      else some (coh (T.Q x y w) (T.idx w v) (T.s₀ + T.av w v) a₀ - 1), G.col.l, G.col.n, G.col.hround, G.col.g2⟩, G.z, G.a, G.block⟩ :
        GroupData) = G
    rw [← q7]
    first
      | done
      | rfl

/-! ### Separation on two nested cells -/

/-- **Groups with equal colour numbers have equal colour data**, also on different paths. -/
theorem gp_col (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2)) {t t' : List Bool} (ht : ¬ T.Bad x y t) (ht' : ¬ T.Bad x y t')
    {v v' : TagT} (hv : v ∈ T.vl t) (hv' : v' ∈ T.vl t') (h : T.col x y t v = T.col x y t' v') :
    (T.gp x y t v).col = (T.gp x y t' v').col := by
  have h2 : Mask.colour (T.Q x y t) (T.idx t v) (T.s₀ + T.av t v) (t.length - T.av t v) =
      Mask.colour (T.Q x y t') (T.idx t' v') (T.s₀ + T.av t' v') (t'.length - T.av t' v') := Nat.succ_injective h
  obtain ⟨_, a2, a3⟩ := T.av_spec (x := x) (y := y) hv
  obtain ⟨_, b2, b3⟩ := T.av_spec (x := x) (y := y) hv'
  have e1 := T.time hv
  have e2 := T.time hv'
  have n1 : prim (T.Q x y t) (T.idx t v) T.s₀ t.length ≠ none := fun h => ht ⟨_, a3, Or.inl h⟩
  have n2 : high (T.Q x y t) (T.idx t v) T.s₀ t.length ≠ none := fun h => ht ⟨_, a3, Or.inr h⟩
  have n1' : prim (T.Q x y t') (T.idx t' v') T.s₀ t'.length ≠ none := fun h => ht' ⟨_, b3, Or.inl h⟩
  have n2' : high (T.Q x y t') (T.idx t' v') T.s₀ t'.length ≠ none := fun h => ht' ⟨_, b3, Or.inr h⟩
  rw [← e1, Mask.prim_shift] at n1
  rw [← e1, Mask.high_shift] at n2
  rw [← e2, Mask.prim_shift] at n1'
  rw [← e2, Mask.high_shift] at n2'
  have hd : (T.Q x y t').d0 = (T.Q x y t).d0 := rfl
  have h3 := groupOf_col2 (p := T.Q x y t) (p' := T.Q x y t') hd (fun s => hsize _) (fun s => hsize _) a2 b2 n1 n2 n1' n2'
    (colour_metadata2 hd h2)
  rw [← groupOf_shift, ← groupOf_shift, e1, e2] at h3
  exact h3

/-- **Lemma 6.4 (3) on the tree.**  The two groups are those of vertices at the cells `t`, `t'` without failure; the masks are taken at the
cells `sfx t' n` and `sfx t' n'` of the path of `t'`, with `n ≤ n'`.  The certificate `t` of the group at the coarser cell may lie on another
branch. -/
theorem tree_sep (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2)) {t t' : List Bool} (ht : ¬ T.Bad x y t) (ht' : ¬ T.Bad x y t')
    {v v' : TagT} (hv : v ∈ T.vl t) (hv' : v' ∈ T.vl t') (hc : T.col x y t v = T.col x y t' v') (hne : T.gp x y t v ≠ T.gp x y t' v')
    {n n' : ℕ} (hn : n ≤ n') (hn' : n' ≤ t'.length) {k k' : ℕ} {R R' : ℝ} (h1 : 1 ≤ R) (h2 : R ≤ T.Hm) (h1' : 1 ≤ R') (h2' : R' ≤ T.Hm)
    {u u' : TagT} (hu : u ∈ T.Bm x y (sfx t' n) (k, T.gp x y t v) R) (hu' : u' ∈ T.Bm x y (sfx t' n') (k', T.gp x y t' v') R') :
    1 < TagGraph.dist T.len T.dmax T.Hed T.Kd (T.s₀ + n') u u' := by
  have hcol := gp_col hsize ht ht' hv hv' hc
  have hu1 := T.central hsize ht' hv'
  -- the masks on the path of `t'`
  have key : ∀ {m : ℕ} {G : ℕ × GroupData} {r : ℝ} {w : TagT}, m ≤ t'.length → w ∈ T.Bm x y (sfx t' m) G r →
      w ∈ T.vl t' ∧ InMask (T.Q x y t') G.2 r (T.s₀ + m) (T.idx t' w) := by
    rintro m G r w hm ⟨hw, hk⟩
    have hl : (sfx t' m).length = m := by
      rw [sfx_len]
      omega
    rw [T.idx_sfx hw, hl] at hk
    exact ⟨(T.vl_pre t' m).subset hw, (T.agree (x := x) (y := y) hm).symm.inMask le_rfl hk⟩
  obtain ⟨m1, m2⟩ := key (hn.trans hn') hu
  obtain ⟨m1', m2'⟩ := key hn' hu'
  have s1 : T.s₀ + (n : ℤ) ≤ T.s₀ + (n' : ℤ) := by omega
  have s2 : T.s₀ + (n' : ℤ) ≤ T.s₀ + (t'.length : ℤ) := by omega
  have h3 := mask_separation (p := T.Q x y t') hne hcol s1 s2 hu1 h1 h2 h1' h2' m2 m2'
  rw [T.tag_idx (x := x) (y := y) m1, T.tag_idx (x := x) (y := y) m1'] at h3
  exact h3

end Tree

/-! ### Labels -/

section Labels

variable {g H : ℕ} {Z : ℝ} {B : BCol g H Z} {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}
  {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Catalog.Vec (Ky g H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}

/-- The slot of a name. -/
def lsl : GN (Ky g H Z) (Subtype.val : Vy (3 * H) → TagT) → Fin 4
  | .inl k => k.1.1
  | .inr q => q.2.slot

/-- The vertex of a name. -/
def lvx : GN (Ky g H Z) (Subtype.val : Vy (3 * H) → TagT) → Vy (3 * H)
  | .inl k => ⟨Sec6.kt k, (kd k).btag⟩
  | .inr q => q.2.vtx

private theorem mem_im {α β : Type*} {d : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β d f s ↔ ∃ a ∈ s, f a = b := Finset.mem_image

private theorem mem_un {α : Type*} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ @Union.union _ (@Finset.instUnion α d) s t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union

private theorem mem_bi {α β : Type*} {d : DecidableEq β} {f : α → Finset β} {s : Finset α} {b : β} :
    b ∈ @Finset.biUnion α β d s f ↔ ∃ a ∈ s, b ∈ f a := Finset.mem_biUnion

/-- **The function of a permanent label is a source of its slot and tag**, up to a factor of modulus at most one. -/
theorem lab_src (hR : ∀ u, ∀ c ∈ cat u, IsRes c.res) (N : ℕ) (i : Fin (gd (B.dat T x y a r W z Act P) cat N)) :
    ∃ (e : ℂ) (F : ℝ → ℂ), ‖e‖ ≤ 1 ∧ Src g (3 * H) (lvx (gn (B.dat T x y a r W z Act P) cat N i)).1.2
      (lsl (gn (B.dat T x y a r W z Act P) cat N i)) F ∧ ∀ y', fG (B.dat T x y a r W z Act P) cat N y' i = e * F y' := by
  have hmem : gn (B.dat T x y a r W z Act P) cat N i ∈ gls (B.dat T x y a r W z Act P) cat N :=
    ((gls (B.dat T x y a r W z Act P) cat N).equivFin.symm i).2
  have hfn : ∀ y', fG (B.dat T x y a r W z Act P) cat N y' i =
      nf (B.dat T x y a r W z Act P) (gn (B.dat T x y a r W z Act P) cat N i) y' := fun _ => rfl
  rcases hg : gn (B.dat T x y a r W z Act P) cat N i with k | q
  · refine ⟨(scl (B.dat T x y a r W z Act P) k : ℂ), (kd k).A.eval, ?_, (kd k).src, fun y' => ?_⟩
    · have h0 : 0 ≤ scl (B.dat T x y a r W z Act P) k := le_min zero_le_one (inv_nonneg.2 (norm_nonneg _))
      rw [Complex.norm_real, Real.norm_of_nonneg h0]
      exact scl_le k
    · rw [hfn, hg]
      first
        | done
        | rfl
  · rw [hg] at hmem
    obtain ⟨u, _, hu⟩ := mem_bi.1 hmem
    have hq : q.2 ∈ cat u := by
      rcases mem_un.1 hu with h | h
      · obtain ⟨k, _, h1⟩ := mem_im.1 h
        exact absurd h1 Sum.inl_ne_inr
      · obtain ⟨q', h1, h2⟩ := mem_im.1 h
        have e : q' = q := Sum.inr_injective h2
        rw [← e]
        exact List.mem_toFinset.1 (mem_product.1 h1).2
    refine ⟨1, q.2.fn, le_of_eq norm_one, Or.inr ⟨q.2.β, q.2.res, hR u q.2 hq, rfl⟩, fun y' => ?_⟩
    rw [hfn, hg, one_mul]
    first
      | done
      | rfl

variable (B x y a r W z Act P cat) in
/-- **Separated labels** at a depth: the same slot, and vertices at distance greater than one. -/
def Sp (N s : ℕ) (i j : Fin (gd (B.dat T x y a r W z Act P) cat N)) : Prop :=
  lsl (gn (B.dat T x y a r W z Act P) cat N i) = lsl (gn (B.dat T x y a r W z Act P) cat N j) ∧
    1 < TagGraph.dist T.len T.dmax T.Hed T.Kd (T.s₀ + s) (lvx (gn (B.dat T x y a r W z Act P) cat N i)).1
      (lvx (gn (B.dat T x y a r W z Act P) cat N j)).1

/-- **The columns of separated labels are nearly orthogonal** on every cell. -/
theorem sp_mis (hr : 0 < r) (hR : ∀ u, ∀ c ∈ cat u, IsRes c.res) (hlen : ∀ u : List Bool, T.len (T.s₀ + u.length) = cr r u) {τ : ℝ}
    (hτ : Sslot (Subtype.val : Vy (3 * H) → TagT) g (3 * H) T.len T.dmax T.Hed T.Kd τ) (N : ℕ)
    (i j : Fin (gd (B.dat T x y a r W z Act P) cat N)) (u : List Bool) (h : Sp B x y a r W z Act P cat N u.length i j) :
    ‖∫ y' in CC a r u, fG (B.dat T x y a r W z Act P) cat N y' i * conj (fG (B.dat T x y a r W z Act P) cat N y' j)‖ ≤ τ * cr r u := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨e, F, k1, k2, k3⟩ := lab_src (x := x) (y := y) (a := a) (r := r) (W := W) (z := z) (Act := Act) (P := P) (T := T) (B := B) hR N i
  obtain ⟨e', F', k1', k2', k3'⟩ := lab_src (x := x) (y := y) (a := a) (r := r) (W := W) (z := z) (Act := Act) (P := P) (T := T) (B := B) hR N j
  rw [← h1] at k2'
  have hp := cr_pos hr u
  have h3 := hτ (T.s₀ + u.length) _ _ _ F F' (ca a r u) (by
    rw [hlen]
    exact hp) h2 k2 k2'
  rw [hlen] at h3
  have h4 : ∀ y', fG (B.dat T x y a r W z Act P) cat N y' i * conj (fG (B.dat T x y a r W z Act P) cat N y' j) =
      e * conj e' * (F y' * conj (F' y')) := fun y' => by
    rw [k3, k3', map_mul]
    ring
  have h5 : ∫ y' in CC a r u, fG (B.dat T x y a r W z Act P) cat N y' i * conj (fG (B.dat T x y a r W z Act P) cat N y' j) =
      e * conj e' * ∫ y' in Set.Ico (ca a r u) (ca a r u + cr r u), F y' * conj (F' y') := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ h4)
  have h6 : ‖e * conj e'‖ ≤ 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_one₀ k1 (norm_nonneg _) k1'
  rw [h5, norm_mul]
  exact (mul_le_mul h6 h3 (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

/-! ### Certificates and the finite set of groups -/

/-- **The groups of the colour `c`** with bounded data: a finite type. -/
abbrev Gc (b' c : ℕ) : Type := {Γ : ℕ × GroupData // Γ.1 = c ∧ Γ.2 ∈ gbx b'}

instance gcFin (b' c : ℕ) : Fintype (Gc b' c) :=
  Fintype.ofInjective (fun Γ : Gc b' c => (⟨Γ.1.2, Γ.2.2⟩ : {G // G ∈ gbx b'})) fun Γ Γ' h =>
    Subtype.ext (Prod.ext (Γ.2.1.trans Γ'.2.1.symm) (congrArg Subtype.val h))

theorem gc_card (b' c : ℕ) : Fintype.card (Gc b' c) ≤ b' ^ 10 := by
  have h1 := Fintype.card_le_of_injective (fun Γ : Gc b' c => (⟨Γ.1.2, Γ.2.2⟩ : {G // G ∈ gbx b'})) fun Γ Γ' h =>
    Subtype.ext (Prod.ext (Γ.2.1.trans Γ'.2.1.symm) (congrArg Subtype.val h))
  exact h1.trans ((Fintype.card_coe (gbx b')).le.trans (gbx_card b'))

/-- **A certificate** for the group `Γ` on the cell `m` of depth `h`: an active cell below it at which `Γ` is a current group. -/
def Crt {κ 𝒱 𝒢 : Type*} (S : Dat κ 𝒱 𝒢) (Γ : 𝒢) (h : ℕ) (m : ℤ) : Prop := ∃ t ∈ S.Act, h ≤ t.length ∧ sfx t h = wd h m ∧ Γ ∈ S.gr t

/-- A certificate for a cell is one for its parent. -/
theorem crt_up {κ 𝒱 𝒢 : Type*} {S : Dat κ 𝒱 𝒢} {Γ : 𝒢} {h : ℕ} {m : ℤ} (hc : Crt S Γ (h + 1) m) : Crt S Γ h (m / 2) := by
  obtain ⟨t, h1, h2, h3, h4⟩ := hc
  refine ⟨t, h1, (Nat.le_succ h).trans h2, ?_, h4⟩
  obtain ⟨c, hb⟩ : ∃ c, wd (h + 1) m = c :: wd h (m / 2) := ⟨_, rfl⟩
  have hl : (wd h (m / 2)).length = h := wd_length _ _
  have h5 := sfx_cons c (wd h (m / 2))
  rw [hl, ← hb, ← h3, sfx_sfx t (by omega : h ≤ h + 1)] at h5
  exact h5

/-- **The groups at active cells are bounded.** -/
theorem gr_box (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2)) (hbad : ∀ w ∈ Act, ¬ T.Bad x y w) {Nv : ℕ}
    (hNv : ∀ w, (T.vl w).length ≤ Nv) {w : List Bool} (hw : w ∈ Act) {Γ : ℕ × GroupData} (hΓ : Γ ∈ (B.dat T x y a r W z Act P).gr w) :
    Γ.2 ∈ gbx (T.d + Nv + 2) := by
  have h1 : Γ ∈ (T.vl w).toFinset.image fun v => (T.col x y w v, T.gp x y w v) := hΓ
  obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
  exact gp_box hsize (hbad w hw) (List.mem_toFinset.1 hv) (hNv w)

/-- **The hypotheses of Lemma 6.5 hold for the groups of one colour**, for the ball masks of a slot `i₀`, a split number `j ≤ 3` and a pad
`p < P`, with the certificates `Crt`.  The mismatch bound `τ` is small against the numbers of groups and columns and against the private
weights. -/
theorem dat_sepd (G : Grow (B.dat T x y a r W z Act P) cat (cB g H)) (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2))
    (hbad : ∀ w ∈ Act, ¬ T.Bad x y w) {N : ℕ} (hAct : ∀ w ∈ Act, w.length ≤ N) (hlen : ∀ u : List Bool, T.len (T.s₀ + u.length) = cr r u)
    (hR : ∀ u, ∀ c ∈ cat u, IsRes c.res) (htop : 20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) + 31 * P ≤ T.Hm) {Nv Q Nc : ℕ}
    (hQ : ∀ i w, (B.ls i w).length ≤ Q) (hN : ∀ u, (cat u).length ≤ Nc) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : Sslot (Subtype.val : Vy (3 * H) → TagT) g (3 * H) T.len T.dmax T.Hed T.Kd τ)
    (hsm : τ * (((T.d + Nv + 2) ^ 10 * (4 * Q + Nc) : ℕ) : ℝ) * max Z 1 ^ 2 ≤ 1) (i₀ : Fin 4) {j p : ℕ} (hj : j ≤ 3) (hp : p < P) (c : ℕ) :
    Sepd (𝒢 := Gc (T.d + Nv + 2) c) a r (bG (B.dat T x y a r W z Act P) cat N) (fG (B.dat T x y a r W z Act P) cat N)
      (wG (B.dat T x y a r W z Act P) cat N) (fun Γ => msk (B.dat T x y a r W z Act P) cat N i₀ (.ball Γ.1 j) p)
      (fun Γ => Crt (B.dat T x y a r W z Act P) Γ.1) (Sp B x y a r W z Act P cat N) (cB g H) (max Z 1 ^ 2) τ
      (((T.d + Nv + 2) ^ 10 * (4 * Q + Nc) : ℕ) : ℝ) where
  col := fun i => fG_col G N i
  inh := fun Γ h m => msk_inh G N i₀ _ p h m
  born := fun Γ h m i hi x' hx hm => msk_born G N i₀ _ p h m i hi x' hx hm
  cert := fun Γ h m => crt_up
  wpos := sq_nonneg _
  wt := by
    intro i
    have h1 : (1 : ℝ) ≤ max Z 1 := le_max_right _ _
    have h0 : (0 : ℝ) < max Z 1 := lt_of_lt_of_le one_pos h1
    have h2 : 1 / max Z 1 ≤ wG (B.dat T x y a r W z Act P) cat N i :=
      nw_ge G ((div_le_one h0).2 h1) (fun k => dat_eps le_rfl k) _
    have h3 : 1 ≤ max Z 1 * wG (B.dat T x y a r W z Act P) cat N i := by
      rw [div_le_iff₀ h0, mul_comm] at h2
      exact h2
    calc (1 : ℝ) ≤ (max Z 1 * wG (B.dat T x y a r W z Act P) cat N i) ^ 2 := one_le_pow₀ h3
      _ = max Z 1 ^ 2 * wG (B.dat T x y a r W z Act P) cat N i ^ 2 := mul_pow _ _ _
  tpos := hτ0
  small := hsm
  irr := by
    rintro s i ⟨_, h⟩
    rw [(dist_axioms T.len T.hlen T.dmax T.Hed T.Kd).2.1] at h
    linarith
  mism := fun i i' u h => sp_mis G.hr hR hlen hτ N i i' u h
  sep := by
    -- the radii are allowed
    have hP1 : (p : ℝ) + 1 ≤ P := by exact_mod_cast hp
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hj3 : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    have hL0 : (0 : ℝ) ≤ ((T.d ^ 30 : ℕ) : ℝ) := Nat.cast_nonneg _
    have m1 : 0 ≤ 20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) := mul_nonneg (by linarith) (by linarith)
    have m2 : 0 ≤ 10 * (j : ℝ) * P := mul_nonneg (by linarith) hP0
    have m3 : 10 * (j : ℝ) * P ≤ 30 * P := mul_le_mul_of_nonneg_right (by linarith) hP0
    have R1 : 1 ≤ 20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) + 10 * j * P + p + 1 := by linarith
    have R2 : 20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) + 10 * j * P + p + 1 ≤ T.Hm := by linarith
    -- a label of a mask at a cell of a certificate
    have lab : ∀ {Γ : Gc (T.d + Nv + 2) c} {h : ℕ} {m : ℤ} {i : Fin (gd (B.dat T x y a r W z Act P) cat N)}, h ≤ N →
        i ∈ msk (B.dat T x y a r W z Act P) cat N i₀ (.ball Γ.1 j) p h m →
          lsl (gn (B.dat T x y a r W z Act P) cat N i) = i₀ ∧ (lvx (gn (B.dat T x y a r W z Act P) cat N i)).1 ∈
            T.Bm x y (wd h m) Γ.1 (20 * (P : ℝ) * (((T.d ^ 30 : ℕ) : ℝ) + 1) + 10 * j * P + p + 1) := by
      intro Γ h m i hh hi
      have hs : sfx (wd h m) N = wd h m := sfx_self _ (by rw [wd_length]; exact hh)
      obtain ⟨_, h2⟩ := (mem_filter.1 hi).2
      rw [hs] at h2
      rcases hg : gn (B.dat T x y a r W z Act P) cat N i with k | q
      · rw [hg] at h2
        exact ⟨h2.1, h2.2⟩
      · rw [hg] at h2
        exact ⟨h2.1, h2.2.2⟩
    -- the ordered case
    have main : ∀ {Γ Γ' : Gc (T.d + Nv + 2) c}, Γ ≠ Γ' → ∀ {i i' : Fin (gd (B.dat T x y a r W z Act P) cat N)} {h h' : ℕ} {m m' : ℤ},
        Crt (B.dat T x y a r W z Act P) Γ.1 h m → i ∈ msk (B.dat T x y a r W z Act P) cat N i₀ (.ball Γ.1 j) p h m →
          Crt (B.dat T x y a r W z Act P) Γ'.1 h' m' → i' ∈ msk (B.dat T x y a r W z Act P) cat N i₀ (.ball Γ'.1 j) p h' m' →
            (∃ x' ∈ Ro a r, gi a r h x' = m ∧ gi a r h' x' = m') → h ≤ h' → Sp B x y a r W z Act P cat N h' i i' := by
      rintro Γ Γ' hne i i' h h' m m' ⟨t, t1, t2, t3, t4⟩ hi ⟨t', t1', t2', t3', t4'⟩ hi' ⟨x', hx, rfl, rfl⟩ hh
      have hh' : h' ≤ N := t2'.trans (hAct t' t1')
      obtain ⟨l1, l2⟩ := lab (hh.trans hh') hi
      obtain ⟨l1', l2'⟩ := lab hh' hi'
      -- both cells lie on the path of the certificate `t'`
      have w1 : wd h (gi a r h x') = sfx t' h := by
        have e1 : sfx (pw a r h' x') h = pw a r h x' := pw_sfx G.hr hx hh
        have e2 : sfx t' h' = pw a r h' x' := t3'
        rw [← e2, sfx_sfx t' hh] at e1
        exact e1.symm
      rw [w1] at l2
      rw [← t3'] at l2'
      obtain ⟨v, hv, hvΓ⟩ := mem_image.1 (show Γ.1 ∈ (T.vl t).toFinset.image fun v => (T.col x y t v, T.gp x y t v) from t4)
      obtain ⟨v', hv', hvΓ'⟩ := mem_image.1 (show Γ'.1 ∈ (T.vl t').toFinset.image fun v => (T.col x y t' v, T.gp x y t' v) from t4')
      have c1 : T.col x y t v = c := (congrArg Prod.fst hvΓ).trans Γ.2.1
      have c2 : T.col x y t' v' = c := (congrArg Prod.fst hvΓ').trans Γ'.2.1
      have hne' : T.gp x y t v ≠ T.gp x y t' v' := by
        intro e
        refine hne (Subtype.ext ?_)
        rw [← hvΓ, ← hvΓ', c1, c2, e]
      rw [← hvΓ] at l2
      rw [← hvΓ'] at l2'
      refine ⟨l1.trans l1'.symm, ?_⟩
      exact tree_sep hsize (hbad t t1) (hbad t' t1') (List.mem_toFinset.1 hv) (List.mem_toFinset.1 hv') (c1.trans c2.symm) hne' hh t2' R1 R2
        R1 R2 l2 l2'
    intro Γ Γ' hne i i' h m h' m' u1 hi u2 hi' hx
    rcases le_total h h' with hh | hh
    · rw [max_eq_right hh]
      exact main hne u1 hi u2 hi' hx hh
    · rw [max_eq_left hh]
      obtain ⟨x', x1, x2, x3⟩ := hx
      obtain ⟨s1, s2⟩ := main (Ne.symm hne) u2 hi' u1 hi ⟨x', x1, x3, x2⟩ hh
      refine ⟨s1.symm, ?_⟩
      rw [(dist_axioms T.len T.hlen T.dmax T.Hed T.Kd).2.2.1]
      exact s2
  cnt := by
    intro y' hy
    refine Nat.cast_le.2 ?_
    have h1 : (univ.filter fun q : Gc (T.d + Nv + 2) c × Fin (gd (B.dat T x y a r W z Act P) cat N) =>
        ∃ h, Crt (B.dat T x y a r W z Act P) q.1.1 h (gi a r h y') ∧
          q.2 ∈ msk (B.dat T x y a r W z Act P) cat N i₀ (.ball q.1.1 j) p h (gi a r h y')) ⊆
        univ ×ˢ univ.filter fun i => y' ∈ bG (B.dat T x y a r W z Act P) cat N i := by
      intro q hq
      obtain ⟨h, _, h2⟩ := (mem_filter.1 hq).2
      exact mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, msk_born G N i₀ _ p h _ q.2 h2 y' hy rfl⟩⟩
    refine (card_le_card h1).trans ?_
    rw [card_product, card_univ]
    exact Nat.mul_le_mul (gc_card _ _) (born_card G N (dat_card hQ hN))

end Labels

/-! ### One attempt -/

/-- The numbers of groups and columns and the private weights of an attempt are quasi-polynomial in the accuracy. -/
theorem sep_small (d1 m : ℕ) : ∃ Kx : ℕ, ∀ (K : ℕ) (x : ℝ), 1 ≤ K → (K : ℝ) ≤ x →
    (((dL d1 (Hs m K) + nV (Hs m K) + 2) ^ 10 * (4 * Hs m K + 1) : ℕ) : ℝ) * max (Real.exp K) 1 ^ 2 ≤ qp Kx x := by
  obtain ⟨k, hk⟩ : ∃ k, k = m + 10 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 + (2 + kL d1 k + (k + 7)) + 2 := ⟨_, rfl⟩
  refine ⟨10 * b + (10 + b) + (k + 7) + (k + k), ?_⟩
  intro K x hK hx
  have hx0 : 0 ≤ x := (Nat.cast_nonneg K).trans hx
  obtain ⟨_, s2, _, s4, _, _⟩ := sizes m hK hx
  rw [← hk] at s2 s4
  have h1 : ((dL d1 (Hs m K) : ℕ) : ℝ) ≤ qp (kL d1 k) x := by
    have h2 : dL d1 (Hs m K) ≤ dL d1 (Hs m K) ^ 30 := Nat.le_self_pow (by norm_num) _
    exact ((Nat.cast_le.2 h2).trans (d_bound d1 hx0 s2)).trans (poly_qp (kL d1 k) x)
  have h2 : ((nV (Hs m K) : ℕ) : ℝ) ≤ qp (k + 7) x := nV_qp hx0 s2
  have h3 : (2 : ℝ) ≤ qp 2 x := by exact_mod_cast nat_le_qp 2 hx0
  have h4 : ((dL d1 (Hs m K) : ℕ) : ℝ) + ((nV (Hs m K) : ℕ) : ℝ) + 2 ≤ qp b x := by
    rw [hb]
    exact add_le_qp hx0 (add_le_qp hx0 h1 h2) h3
  have h5 : (0 : ℝ) ≤ ((dL d1 (Hs m K) : ℕ) : ℝ) + ((nV (Hs m K) : ℕ) : ℝ) + 2 := by positivity
  have h6 : ((10 : ℕ) : ℝ) ≤ ((10 : ℕ) : ℝ) * (1 + x) ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
  have h7 := Catalog.pow_le_qp' (n := 10) hx0 h5 h4 h6
  have h8 : max (Real.exp K) 1 ≤ qp k x := max_le s4 (one_le_qp k hx0)
  have h9 : (0 : ℝ) ≤ max (Real.exp K) 1 := zero_le_one.trans (le_max_right _ _)
  have h10 := mul_le_qp hx0 h8 h9 h8
  have h11 := mul_le_qp hx0 (mul_le_qp hx0 h7 (Nat.cast_nonneg _) h2) (mul_nonneg h9 h9) h10
  refine le_trans (le_of_eq ?_) h11
  have e : ((nV (Hs m K) : ℕ) : ℝ) = ((4 * Hs m K + 1 : ℕ) : ℝ) := rfl
  rw [Nat.cast_mul, ← e, Nat.cast_pow, Nat.cast_add, Nat.cast_add, sq, Nat.cast_ofNat]

/-- The bound with the count `ν` of the catalogue. -/
theorem small_of {τ ν E R : ℝ} {D q Nc : ℕ} (hτ : 0 ≤ τ) (hν : 1 ≤ ν) (hR : 0 ≤ R) (h1 : ((D * (q + 1) : ℕ) : ℝ) * R ≤ E) (hN : (Nc : ℝ) ≤ ν)
    (h : τ * (E * ν) ≤ 1) : τ * ((D * (q + Nc) : ℕ) : ℝ) * R ≤ 1 := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hν0 : 0 ≤ ν := zero_le_one.trans hν
  have h2 : ((D * (q + Nc) : ℕ) : ℝ) ≤ ((D * (q + 1) : ℕ) : ℝ) * ν := by
    have h3 : (q : ℝ) * 1 ≤ q * ν := mul_le_mul_of_nonneg_left hν hq
    have h4 : (q : ℝ) + Nc ≤ (q + 1) * ν := by
      rw [add_mul, one_mul]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hD
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, mul_assoc]
    exact h5
  have h6 : ((D * (q + Nc) : ℕ) : ℝ) * R ≤ E * ν := by
    calc ((D * (q + Nc) : ℕ) : ℝ) * R ≤ ((D * (q + 1) : ℕ) : ℝ) * ν * R := mul_le_mul_of_nonneg_right h2 hR
      _ = ((D * (q + 1) : ℕ) : ℝ) * R * ν := by ring
      _ ≤ E * ν := mul_le_mul_of_nonneg_right h1 hν0
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h6 hτ).trans h

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)}
  {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}

/-- **The groups of one colour of an attempt satisfy the hypotheses of Lemma 6.5.**  The hypotheses `hA`, `hR`, `hν`, `hN`, `hτ0`, `hτ`, `hτE`
are conclusions of `attempt_loc`, for the exponent `Kx` of `sep_small` and `E = qp Kx x`. -/
theorem att_sepd (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}
    (Gr : Grow (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) {N : ℕ}
    (hA : ∀ u ∈ ret (wT L S Q) 𝒟, u.length ≤ N ∧ ¬ ((attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree
      (L.scale Q.1) (dM (Hs m₀ K)) Hed Kd (pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd).Bad X₁ X₂ u)
    (hR : ∀ u, ∀ c ∈ cat u, IsRes c.res) {ν τ E : ℝ} (hν : 1 ≤ ν) (hN : ∀ u, ((cat u).length : ℝ) ≤ ν) (hτ0 : 0 ≤ τ)
    (hτ : Sslot (Subtype.val : Vy (3 * Hs m₀ K) → TagT) 5 (3 * Hs m₀ K) (fun s => L.scale Q.1 * (2 : ℝ) ^ (-s)) (dM (Hs m₀ K)) Hed Kd τ)
    (hE : (((dL d1 (Hs m₀ K) + nV (Hs m₀ K) + 2) ^ 10 * (4 * Hs m₀ K + 1) : ℕ) : ℝ) * max (Real.exp K) 1 ^ 2 ≤ E) (hτE : τ * (E * ν) ≤ 1)
    (i₀ : Fin 4) {j pd : ℕ} (hj : j ≤ 3) (hpd : pd < P) (c : ℕ) :
    Sepd (𝒢 := Gc (dL d1 (Hs m₀ K) + nV (Hs m₀ K) + 2) c) (cellLeft L Q) (L.scale Q.1)
      (bG (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N)
      (fG (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N)
      (wG (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N)
      (fun Γ => msk (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N i₀ (.ball Γ.1 j) pd)
      (fun Γ => Crt (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) Γ.1)
      (Sp (T := (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree (L.scale Q.1) (dM (Hs m₀ K)) Hed Kd
          (pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd) (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)) X₁ X₂
        (cellLeft L Q) (L.scale Q.1) (wW L Q S w) (attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (ret (wT L S Q) 𝒟) P cat N)
      (cB 5 (Hs m₀ K)) (max (Real.exp K) 1 ^ 2) τ
      (((dL d1 (Hs m₀ K) + nV (Hs m₀ K) + 2) ^ 10 * (4 * Hs m₀ K + ⌊ν⌋₊) : ℕ) : ℝ) := by
  have htop : 20 * (P : ℝ) * (((dL d1 (Hs m₀ K) ^ 30 : ℕ) : ℝ) + 1) + 31 * P ≤ ((pM P (dL d1 (Hs m₀ K)) : ℕ) : ℝ) := le_of_eq (by
    unfold pM
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat])
  have hQ : ∀ i u, ((attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).ls i u).length ≤ Hs m₀ K := fun i u =>
    (lsT_len hs.data.e₂ hs.data.e₃ (σ.symm i) (u ++ wo L V Q)).le.trans (hs.data.len (σ.symm i) (u ++ wo L V Q))
  have hsm := small_of (D := (dL d1 (Hs m₀ K) + nV (Hs m₀ K) + 2) ^ 10) (q := 4 * Hs m₀ K) (Nc := ⌊ν⌋₊) hτ0 hν
    (sq_nonneg (max (Real.exp K) 1)) hE (Nat.floor_le (zero_le_one.trans hν)) hτE
  exact dat_sepd (B := attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q))
    (T := (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree (L.scale Q.1) (dM (Hs m₀ K)) Hed Kd
      (pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd) (x := X₁) (y := X₂) (Nv := nV (Hs m₀ K)) (Q := Hs m₀ K) (Nc := ⌊ν⌋₊) Gr
    (fun u => att_size hs d1 u) (fun u hu => (hA u hu).2) (fun u hu => (hA u hu).1) (fun u => tree_len (L.scale Q.1) u) hR htop hQ
    (fun u => Nat.le_floor (hN u)) hτ0 hτ hsm i₀ hj hpd c

end Attempt

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# Permanent labels for the helper catalogue

"Its sources are main columns only.  Its additional bases are the whole side states."  The columns of the helper catalogue at a cell are all the main
columns which are present there, base columns and inserted ones, and the columns inserted by the helper closure.  An inserted main column is known
only through its position in the catalogue of the cell; the permanent names `GN` of `Section07/Uses.lean` identify it along the paths.  With these
names as base columns the main data are again data `Dat`, and everything proved in `Section07/Uses.lean` applies to them.

* `hrs`, `hrs_card` — the names present at a cell; `gsl`, `gvx`, `gph`, `gwt` — slot, vertex, function and private weight of a name;
* `hdat` — the data whose base columns are the names; **`hdat_grow`** — they grow along the paths;
* `co2`, `lH`, `lH_inj` — the private coordinates of the helper space `Vec ((κ ⊕ ℕ) ⊕ ℕ)`;
* **`msk_mchH`** — at a cell the columns of the global mask are the columns of the helper filter with the mask of the main filter;
* `UH` — the vector of a cell in the helper space; **`UH_PP`** — it intertwines the global helper projections with those of `Section06/Lemma6_9.lean`;
* `UH_phys` — its physical coordinate; **`UH_side`** — a function without private coordinates gives the whole side state.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS cS_meas gi gs gs_pos PP wd wd_length cooL)
open Modes (lpt)
open Catalog (Vec crd sgl colv Dat Lab Fil Tg lb lb_some lwt)
open LocalFit (ColB ca cr cr_pos cls)
open VonNeumann (nrm)
open TagGraph (TagT)
open Sec6 (sfx sfx_self)
open Near (ph ph_ok)
open scoped Classical ComplexConjugate

noncomputable section

variable {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT} {S : Dat κ 𝒱 𝒢} {cat hcat : List Bool → List (Lab tg)} {B₀ : ℝ}

/-! ### The names as base columns -/

variable (S cat) in
/-- The names present at a cell. -/
def hrs (u : List Bool) : Finset (GN κ tg) := (here S cat u).filter fun g => Has S cat u g

theorem mem_hrs {u : List Bool} {g : GN κ tg} : g ∈ hrs S cat u ↔ Has S cat u g :=
  ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨has_here h, h⟩⟩

/-- The number of the names present at a cell. -/
theorem hrs_card (u : List Bool) : (hrs S cat u).card ≤ (S.I u).card + (cat u).length := by
  have h1 : (hrs S cat u).card ≤ ((S.I u).image Sum.inl ∪ (range (cat u).length).image Sum.inr : Finset (κ ⊕ ℕ)).card := by
    refine card_le_card_of_injOn co ?_ ?_
    · intro g hg
      have h2 : Has S cat u g := mem_hrs.1 (mem_coe.1 hg)
      refine mem_coe.2 ?_
      rcases g with k | q
      · exact mem_union_left _ (mem_image.2 ⟨k, h2, rfl⟩)
      · have h3 : (cat u)[q.1]? = some q.2 := h2
        obtain ⟨h4, _⟩ := List.getElem?_eq_some_iff.1 h3
        exact mem_union_right _ (mem_image.2 ⟨q.1, mem_range.2 h4, rfl⟩)
    · intro g hg g' hg' e
      exact co_inj (mem_hrs.1 (mem_coe.1 hg)) (mem_hrs.1 (mem_coe.1 hg')) e
  refine h1.trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  rw [card_range]

/-- The slot of a name. -/
def gsl (S : Dat κ 𝒱 𝒢) : GN κ tg → Fin 4
  | .inl k => S.sl k
  | .inr q => q.2.slot

/-- The vertex of a name. -/
def gvx (S : Dat κ 𝒱 𝒢) : GN κ tg → 𝒱
  | .inl k => S.vx k
  | .inr q => q.2.vtx

/-- The function of a name. -/
def gph (S : Dat κ 𝒱 𝒢) : GN κ tg → ℝ → ℂ
  | .inl k => S.φ k
  | .inr q => q.2.fn

/-- The private weight of a name. -/
def gwt (S : Dat κ 𝒱 𝒢) : GN κ tg → ℂ
  | .inl k => S.ε k
  | .inr _ => 1

variable (S cat) in
/-- **The data of the helper catalogue**: the base columns are the names of the main columns. -/
abbrev hdat : Dat (GN κ tg) 𝒱 𝒢 where
  a := S.a
  r := S.r
  W := S.W
  I := hrs S cat
  sl := gsl S
  vx := gvx S
  φ := gph S
  ε := gwt S
  z := fun _ _ => 0
  Act := S.Act
  P := S.P
  L := S.L
  V := S.V
  col := S.col
  d := S.d
  gr := S.gr
  gc := S.gc
  cen := S.cen
  Bm := S.Bm

/-- The filters are the same. -/
theorem hdat_fil (u : List Bool) (i : Fin 4) (t : Tg 𝒢) (p : ℕ) : (hdat S cat).fil u i t p = S.fil u i t p := by
  cases t with
  | cum m => rfl
  | ball G j => rfl

/-- **The data of the helper catalogue grow along the paths.** -/
theorem hdat_grow (H : Grow S cat B₀) (hc : ∀ b u, hcat u <+: hcat (b :: u)) : Grow (hdat S cat) hcat B₀ where
  hr := H.hr
  B1 := H.B1
  I := fun b u g hg => mem_hrs.2 (H.step b u (mem_hrs.1 hg))
  cat := hc
  fil := fun b u i t p => by
    rw [hdat_fil, hdat_fil]
    exact H.fil b u i t p
  φ := fun g => by
    rcases g with k | q
    · exact H.φ k
    · exact ⟨q.2.fn_meas, fun y => (q.2.fn_le y).trans H.B1⟩
  ε := fun g => by
    rcases g with k | q
    · exact H.ε k
    · exact one_ne_zero

/-- The private weights of the names have the same lower bound. -/
theorem hdat_eps {e₀ : ℝ} (h1 : e₀ ≤ 1) (h : ∀ k, e₀ ≤ ‖S.ε k‖) : ∀ g : GN κ tg, e₀ ≤ ‖(hdat S cat).ε g‖
  | .inl k => h k
  | .inr _ => by
      show e₀ ≤ ‖(1 : ℂ)‖
      rw [norm_one]
      exact h1

/-! ### The private coordinates of the helper space -/

/-- The private coordinate of a column of the helper catalogue. -/
def co2 : GN (GN κ tg) tg → (κ ⊕ ℕ) ⊕ ℕ
  | .inl g => .inl (co g)
  | .inr q => .inr q.1

theorem co2_inj {u : List Bool} : ∀ {g g' : GN (GN κ tg) tg}, Has (hdat S cat) hcat u g → Has (hdat S cat) hcat u g' → co2 g = co2 g' → g = g'
  | .inl g, .inl g', h1, h2, h => by
      have e : co g = co g' := Sum.inl_injective h
      exact congrArg Sum.inl (co_inj (mem_hrs.1 h1) (mem_hrs.1 h2) e)
  | .inl _, .inr _, _, _, h => absurd h Sum.inl_ne_inr
  | .inr _, .inl _, _, _, h => absurd h Sum.inr_ne_inl
  | .inr q, .inr q', h1, h2, h => by
      have e : q.1 = q'.1 := Sum.inr_injective h
      have h1' : (hcat u)[q.1]? = some q.2 := h1
      have h2' : (hcat u)[q'.1]? = some q'.2 := h2
      rw [e, h2'] at h1'
      exact congrArg Sum.inr (Prod.ext e (Option.some_injective _ h1').symm)

variable (S cat hcat) in
/-- The private coordinates of the global helper columns at a cell. -/
def lH (N : ℕ) (u : List Bool) (i : Fin (gd (hdat S cat) hcat N)) : Option ((κ ⊕ ℕ) ⊕ ℕ) :=
  if Has (hdat S cat) hcat u (gn (hdat S cat) hcat N i) then some (co2 (gn (hdat S cat) hcat N i)) else none

theorem lH_pos {N : ℕ} {u : List Bool} {i : Fin (gd (hdat S cat) hcat N)} (h : Has (hdat S cat) hcat u (gn (hdat S cat) hcat N i)) :
    lH S cat hcat N u i = some (co2 (gn (hdat S cat) hcat N i)) := if_pos h

theorem lH_inj (N : ℕ) (u : List Bool) : Inj (lH S cat hcat N u) := by
  intro i j p hi hj
  have h1 : Has (hdat S cat) hcat u (gn (hdat S cat) hcat N i) := by
    by_contra h
    exact Option.some_ne_none p (hi.symm.trans (if_neg h))
  have h2 : Has (hdat S cat) hcat u (gn (hdat S cat) hcat N j) := by
    by_contra h
    exact Option.some_ne_none p (hj.symm.trans (if_neg h))
  rw [lH_pos h1] at hi
  rw [lH_pos h2] at hj
  exact gn_inj N (co2_inj h1 h2 (Option.some_injective _ (hi.trans hj.symm)))

/-! ### The columns of the helper catalogue at a cell -/

/-- A name which is present at the cell is the main column with its private coordinate. -/
theorem col_name (v₀ : 𝒱) {u : List Bool} : ∀ {g : GN κ tg}, Has S cat u g → co g ∈ S.hI u (cat u) ∧ S.hsl (cat u) v₀ (co g) = gsl S g ∧
    S.hvx (cat u) v₀ (co g) = gvx S g ∧ S.hph (cat u) v₀ (co g) = gph S g ∧ lwt S.ε (co g) = gwt S g
  | .inl k, h => ⟨inl_mem_disjSum.2 h, rfl, rfl, rfl, rfl⟩
  | .inr q, h => by
      have h1 : (cat u)[q.1]? = some q.2 := h
      obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.1 h1
      have e : lb (cat u) v₀ q.1 = q.2 := lb_some h1
      refine ⟨inr_mem_disjSum.2 (mem_range.2 h2), ?_, ?_, ?_, rfl⟩
      · show (lb (cat u) v₀ q.1).slot = q.2.slot
        rw [e]
      · show (lb (cat u) v₀ q.1).vtx = q.2.vtx
        rw [e]
      · show (lb (cat u) v₀ q.1).fn = q.2.fn
        rw [e]

/-- Every main column at a cell has a name. -/
theorem name_col {u : List Bool} : ∀ {k : κ ⊕ ℕ}, k ∈ S.hI u (cat u) → ∃ g : GN κ tg, Has S cat u g ∧ co g = k
  | .inl k, h => ⟨.inl k, inl_mem_disjSum.1 h, rfl⟩
  | .inr n, h => by
      have h1 : n < (cat u).length := mem_range.1 (inr_mem_disjSum.1 h)
      exact ⟨.inr (n, (cat u)[n]), List.getElem?_eq_getElem h1, rfl⟩

/-- The vector of a base column with its scaled function and weight, in any space of private coordinates. -/
theorem base_vecP (H : Grow S cat B₀) (k : κ) (a r : ℝ) {P : Type*} (p : P) :
    colv (cls (nrm a r (nf (tg := tg) S (.inl k)))) ((nw (tg := tg) S (.inl k) : ℂ) * nm (tg := tg) S (.inl k)) p =
      (scl S k : ℂ) • colv (cls (nrm a r (S.φ k))) (S.ε k) p := by
  have h0 : (‖S.ε k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (H.ε k))
  have e1 : cls (nrm a r (nf (tg := tg) S (.inl k))) = (scl S k : ℂ) • cls (nrm a r (S.φ k)) :=
    Catalog.cls_mul (LocalFit.col_mem (H.φ k) a r) (scl S k : ℂ)
  have e2 : (nw (tg := tg) S (.inl k) : ℂ) * nm (tg := tg) S (.inl k) = (scl S k : ℂ) * S.ε k := by
    show ((scl S k * ‖S.ε k‖ : ℝ) : ℂ) * (S.ε k / (‖S.ε k‖ : ℂ)) = (scl S k : ℂ) * S.ε k
    rw [Complex.ofReal_mul, mul_assoc, mul_div_cancel₀ _ h0]
  rw [e1, e2, colv_smul]

/-- All filters have positive rank. -/
theorem fil_one (S : Dat κ 𝒱 𝒢) (u : List Bool) (i : Fin 4) (t : Tg 𝒢) (p : ℕ) : 1 ≤ (S.fil u i t p).rank := by
  cases t with
  | cum m => exact Nat.le_add_left 1 _
  | ball G j =>
    show 1 ≤ S.L + 1 + j
    omega

/-- **At a cell the columns of the global mask are the columns of the helper filter.**  All helper labels have the rank one. -/
theorem msk_mchH (H : Grow S cat B₀) (hc : ∀ b u, hcat u <+: hcat (b :: u)) (hrk : ∀ u, ∀ c ∈ hcat u, c.rank = 1) (v₀ : 𝒱) {N h : ℕ} (hN : h ≤ N)
    {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (i₀ : Fin 4) (t : Tg 𝒢) (p : ℕ) :
    Mch (fG (hdat S cat) hcat N) (wG (hdat S cat) hcat N) (mG (hdat S cat) hcat N) (ca S.a S.r (wd h m)) (cr S.r (wd h m))
      (lH S cat hcat N (wd h m)) (msk (hdat S cat) hcat N i₀ t p h m)
        ((S.hcel (wd h m) (cat (wd h m)) v₀).gen (hcat (wd h m)) (S.hfil (wd h m) i₀ t p)) := by
  have Hd := hdat_grow (hcat := hcat) H hc
  have hs : sfx (wd h m) N = wd h m := sfx_self _ (by rw [wd_length]; exact hN)
  obtain ⟨u, hu⟩ : ∃ u, u = wd h m := ⟨_, rfl⟩
  have hex : ∀ {g : GN (GN κ tg) tg}, Has (hdat S cat) hcat u g → ∃ i, gn (hdat S cat) hcat N i = g := fun {g} hg =>
    gn_ex hN hm (by rwa [hu] at hg)
  have hsl : (S.fil u i₀ t p).slot = i₀ := S.fil_slot u i₀ t p
  have h1r := fil_one S u i₀ t p
  have hmem : ∀ i, i ∈ msk (hdat S cat) hcat N i₀ t p h m ↔
      Has (hdat S cat) hcat u (gn (hdat S cat) hcat N i) ∧ Adm (hdat S cat) (S.fil u i₀ t p) (gn (hdat S cat) hcat N i) := by
    intro i
    unfold msk
    rw [mem_filter, hs, ← hu, hdat_fil]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩
  rw [← hu]
  unfold Mch
  constructor
  · intro i hi
    obtain ⟨h1, h2⟩ := (hmem i).1 hi
    refine ⟨co2 (gn (hdat S cat) hcat N i), lH_pos h1, ?_⟩
    show ∃ e : ℂ, e ≠ 0 ∧ e • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf (hdat S cat) (gn (hdat S cat) hcat N i))))
      ((nw (hdat S cat) (gn (hdat S cat) hcat N i) : ℂ) * nm (hdat S cat) (gn (hdat S cat) hcat N i)) (co2 (gn (hdat S cat) hcat N i)) ∈
        (S.hcel u (cat u) v₀).gen (hcat u) (S.hfil u i₀ t p)
    rcases hg : gn (hdat S cat) hcat N i with g | q
    · rw [hg] at h1 h2
      have hs0 : (scl (hdat S cat) g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (scl_pos Hd g).ne'
      obtain ⟨c1, c2, c3, c4, c5⟩ := col_name (S := S) (cat := cat) v₀ (mem_hrs.1 h1)
      refine ⟨(scl (hdat S cat) g : ℂ)⁻¹, inv_ne_zero hs0, ?_⟩
      have e1 : (scl (hdat S cat) g : ℂ)⁻¹ • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf (tg := tg) (hdat S cat) (.inl g))))
          ((nw (tg := tg) (hdat S cat) (.inl g) : ℂ) * nm (tg := tg) (hdat S cat) (.inl g)) (Sum.inl (co g) : (κ ⊕ ℕ) ⊕ ℕ) =
            colv (cls (nrm (ca S.a S.r u) (cr S.r u) (S.hph (cat u) v₀ (co g)))) (lwt S.ε (co g)) (Sum.inl (co g)) := by
        rw [base_vecP Hd g, smul_smul, inv_mul_cancel₀ hs0, one_smul, c4, c5]
      have h3 : gsl S g = (S.fil u i₀ t p).slot := h2.1
      have h4 : gvx S g ∈ (S.fil u i₀ t p).mask := h2.2
      exact Or.inl ⟨co g, c1, c2.trans (h3.trans hsl), by
        show S.hvx (cat u) v₀ (co g) ∈ (S.fil u i₀ t p).mask
        rw [c3]
        exact h4, e1⟩
    · rw [hg] at h1 h2
      refine ⟨1, one_ne_zero, ?_⟩
      have e1 : (1 : ℂ) • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf (tg := tg) (hdat S cat) (.inr q))))
          ((nw (tg := tg) (hdat S cat) (.inr q) : ℂ) * nm (tg := tg) (hdat S cat) (.inr q)) (Sum.inr q.1 : (κ ⊕ ℕ) ⊕ ℕ) =
            colv (cls (nrm (ca S.a S.r u) (cr S.r u) q.2.fn)) 1 (Sum.inr q.1) := by
        rw [one_smul]
        show colv (cls (nrm (ca S.a S.r u) (cr S.r u) q.2.fn)) (((1 : ℝ) : ℂ) * 1) (Sum.inr q.1) = _
        rw [Complex.ofReal_one, mul_one]
      have h3 : (hcat u)[q.1]? = some q.2 := h1
      have h4 : q.2.slot = (S.fil u i₀ t p).slot := h2.1
      exact Or.inr ⟨q.1, q.2, h3, ⟨h4.trans hsl, (hrk u q.2 (List.mem_of_getElem? h3)).le, h2.2.2⟩, e1⟩
  · intro y hy
    rcases hy with ⟨k, hk, h1, h2, rfl⟩ | ⟨n, c, hn, h1, rfl⟩
    · obtain ⟨g, hgp, rfl⟩ := name_col hk
      obtain ⟨c1, c2, c3, c4, c5⟩ := col_name (S := S) (cat := cat) v₀ hgp
      have hk' : Has (hdat S cat) hcat u (Sum.inl g : GN (GN κ tg) tg) := mem_hrs.2 hgp
      obtain ⟨i, hi⟩ := hex hk'
      have h3 : Has (hdat S cat) hcat u (gn (hdat S cat) hcat N i) := by rwa [hi]
      have h4 : Adm (hdat S cat) (S.fil u i₀ t p) (Sum.inl g : GN (GN κ tg) tg) := by
        refine ⟨?_, ?_⟩
        · show gsl S g = (S.fil u i₀ t p).slot
          rw [hsl, ← c2]
          exact h1
        · show gvx S g ∈ (S.fil u i₀ t p).mask
          rw [← c3]
          exact h2
      refine ⟨i, (hmem i).2 ⟨h3, by rw [hi]; exact h4⟩, co2 (gn (hdat S cat) hcat N i), lH_pos h3, (scl (hdat S cat) g : ℂ)⁻¹, ?_⟩
      have hs0 : (scl (hdat S cat) g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (scl_pos Hd g).ne'
      show _ = (scl (hdat S cat) g : ℂ)⁻¹ • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf (hdat S cat) (gn (hdat S cat) hcat N i))))
        ((nw (hdat S cat) (gn (hdat S cat) hcat N i) : ℂ) * nm (hdat S cat) (gn (hdat S cat) hcat N i)) (co2 (gn (hdat S cat) hcat N i))
      rw [hi]
      show colv (cls (nrm (ca S.a S.r u) (cr S.r u) (S.hph (cat u) v₀ (co g)))) (lwt S.ε (co g)) (Sum.inl (co g)) =
        (scl (hdat S cat) g : ℂ)⁻¹ • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf (tg := tg) (hdat S cat) (.inl g))))
          ((nw (tg := tg) (hdat S cat) (.inl g) : ℂ) * nm (tg := tg) (hdat S cat) (.inl g)) (Sum.inl (co g) : (κ ⊕ ℕ) ⊕ ℕ)
      rw [base_vecP Hd g, smul_smul, inv_mul_cancel₀ hs0, one_smul, c4, c5]
    · have hk' : Has (hdat S cat) hcat u (Sum.inr (n, c) : GN (GN κ tg) tg) := hn
      obtain ⟨i, hi⟩ := hex hk'
      have h3 : Has (hdat S cat) hcat u (gn (hdat S cat) hcat N i) := by rwa [hi]
      have h4 : Adm (hdat S cat) (S.fil u i₀ t p) (Sum.inr (n, c) : GN (GN κ tg) tg) :=
        ⟨h1.1.trans hsl.symm, (show c.rank ≤ 1 from h1.2.1).trans h1r, h1.2.2⟩
      refine ⟨i, (hmem i).2 ⟨h3, by rw [hi]; exact h4⟩, co2 (gn (hdat S cat) hcat N i), lH_pos h3, 1, ?_⟩
      show _ = (1 : ℂ) • colv (cls (nrm (ca S.a S.r u) (cr S.r u) (nf (hdat S cat) (gn (hdat S cat) hcat N i))))
        ((nw (hdat S cat) (gn (hdat S cat) hcat N i) : ℂ) * nm (hdat S cat) (gn (hdat S cat) hcat N i)) (co2 (gn (hdat S cat) hcat N i))
      rw [hi, one_smul]
      show colv (cls (nrm (ca S.a S.r u) (cr S.r u) c.fn)) 1 (Sum.inr n) =
        colv (cls (nrm (ca S.a S.r u) (cr S.r u) c.fn)) (((1 : ℝ) : ℂ) * 1) (Sum.inr n)
      rw [Complex.ofReal_one, mul_one]

/-! ### The vector of a cell in the helper space -/

variable (S cat hcat) in
/-- **The vector of the cell of the word `wd h m`** in the coordinates of the helper catalogue. -/
def UH (hr : 0 < S.r) (N h : ℕ) (m : ℤ) (F : LV (gd (hdat S cat) hcat N) S.a S.r) : Vec ((κ ⊕ ℕ) ⊕ ℕ) :=
  U (gs_pos hr h) (lpt S.a S.r h m) (lH S cat hcat N (wd h m)) (mG (hdat S cat) hcat N) F

variable (S cat hcat) in
/-- The same map as a linear map. -/
def UHl (hr : 0 < S.r) (N h : ℕ) (m : ℤ) : LV (gd (hdat S cat) hcat N) S.a S.r →ₗ[ℂ] Vec ((κ ⊕ ℕ) ⊕ ℕ) :=
  Ul (gs_pos hr h) (lpt S.a S.r h m) (lH S cat hcat N (wd h m)) (mG (hdat S cat) hcat N)

/-- **The cell map intertwines the global helper projections with the helper projections of Lemma 6.9.** -/
theorem UH_PP (H : Grow S cat B₀) (hc : ∀ b u, hcat u <+: hcat (b :: u)) (hrk : ∀ u, ∀ c ∈ hcat u, c.rank = 1) (v₀ : 𝒱) {N h : ℕ} (hN : h ≤ N)
    {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (i₀ : Fin 4) (t : Tg 𝒢) (p : ℕ) (X : LV (gd (hdat S cat) hcat N) S.a S.r) :
    UHl S cat hcat H.hr N h m (PP (hG (hdat_grow (hcat := hcat) H hc) N) (msk (hdat S cat) hcat N i₀ t p) h X) =
      (S.hcel (wd h m) (cat (wd h m)) v₀).pr (hcat (wd h m)) (S.hfil (wd h m) i₀ t p) (UHl S cat hcat H.hr N h m X) := by
  have Hd := hdat_grow (hcat := hcat) H hc
  obtain ⟨e1, e2, e3⟩ := cell_word H.hr hm
  have hM : Mch (fG (hdat S cat) hcat N) (wG (hdat S cat) hcat N) (mG (hdat S cat) hcat N) (lpt S.a S.r h m) (gs S.r h)
      (lH S cat hcat N (wd h m)) (msk (hdat S cat) hcat N i₀ t p h m)
        ((S.hcel (wd h m) (cat (wd h m)) v₀).gen (hcat (wd h m)) (S.hfil (wd h m) i₀ t p)) := by
    rw [e1, e2]
    exact msk_mchH H hc hrk v₀ hN hm i₀ t p
  exact U_PP (hG Hd N) H.hr (S.hcel (wd h m) (cat (wd h m)) v₀) (hcat (wd h m)) (S.hfil (wd h m) i₀ t p) e3 (lH_inj N (wd h m))
    (mu := mG (hdat S cat) hcat N) (fun i => nm_unit Hd _) (mask := msk (hdat S cat) hcat N i₀ t p)
    (fun i hi x hx => msk_born Hd N i₀ t p h m i hi x (e3 hx) hx) (fG_col Hd N) hM X

/-- The physical coordinate of the vector of a cell. -/
theorem UH_phys (hr : 0 < S.r) (N : ℕ) {h : ℕ} {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (F : LV (gd (hdat S cat) hcat N) S.a S.r) :
    crd (UHl S cat hcat hr N h m F) none = cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (ph F)) := by
  obtain ⟨e1, e2, _⟩ := cell_word hr hm
  rw [← e1, ← e2]
  exact U_phys (gs_pos hr h) (lH S cat hcat N (wd h m)) (mG (hdat S cat) hcat N) F

/-- **A vector function without private coordinates gives a whole side state**: the class of its physical coordinate on the cell. -/
theorem UH_side (hr : 0 < S.r) (N : ℕ) {h : ℕ} {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) {F : LV (gd (hdat S cat) hcat N) S.a S.r}
    (hF : ∀ k : Fin (gd (hdat S cat) hcat N), ∀ᵐ y ∂(volume : Measure ℝ), cooL S.a S.r _ k.succ F y = 0) :
    UHl S cat hcat hr N h m F = sgl none (cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (ph F))) := by
  have k1 : ∀ i : Fin (gd (hdat S cat) hcat N), cp (gs_pos hr h) (lpt S.a S.r h m) i.succ F = 0 := by
    intro i
    have g1 : cp (gs_pos hr h) (lpt S.a S.r h m) i.succ F = cls (nrm (lpt S.a S.r h m) (gs S.r h) fun _ => 0) := by
      refine cp_of (gs_pos hr h) ?_
      filter_upwards [hF i] with y hy _
      exact hy
    rw [g1]
    exact cls_zero_fun
  have k2 : ∑ i : Fin (gd (hdat S cat) hcat N), slo (lH S cat hcat N (wd h m) i) (mG (hdat S cat) hcat N i •
      cp (gs_pos hr h) (lpt S.a S.r h m) i.succ F) = 0 := sum_eq_zero fun i _ => by
    rw [k1 i, smul_zero]
    exact slo_zero _
  have k3 := UH_phys (cat := cat) (hcat := hcat) hr N hm F
  have e : UHl S cat hcat hr N h m F = sgl none (cp (gs_pos hr h) (lpt S.a S.r h m) 0 F) +
      ∑ i : Fin (gd (hdat S cat) hcat N), slo (lH S cat hcat N (wd h m) i) (mG (hdat S cat) hcat N i •
        cp (gs_pos hr h) (lpt S.a S.r h m) i.succ F) := rfl
  rw [e, k2, add_zero, Catalog.sgl_same] at k3
  rw [e, k2, add_zero, k3]

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# Histories of averages and their bands on the root

Lemma 6.9 is an identity at one cell.  Lemmas 7.3 and 7.4 concern vector functions on the root.  Here the words of averaged projections of
Lemma 6.9 are images of coupled averages of words in nested projections on the root, with the same choices of the pads at all depths.

* `PA`, `pθ`, `pks` — the choices of the pads of a word of length `n`, their equal weights, and the lists of pads; **`pads_eq`**;
* `it_act`, `it_tw`, `it_smw`, **`it_band`** — a linear map which intertwines the individual projections intertwines words, coupled averages,
  smeared words and bands;
* `prM` — the individual projections of a slot on the root, indexed by a target and a pad; `prM_nest`, `prM_loc`; `UGl`, `UG_PP`;
* `AtC` — a family of projections on the root has the filters of a slot at a cell; `prM_atC`;
* `hsT` — the history of positive averages on the root; `hsT_le`, `hsT_cu`; **`hsT_main`**, **`hsT_help`**, **`bd_main`**, **`bd_help`** — its vectors and
  those of its bands at a cell are the histories and the bands of Lemma 6.9.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS cS_meas gi gs gs_pos PP wd wd_length)
open Side (pf pf_nest pf_loc Tw Tw_apply Tw_le words_lt Lt Cu)
open Modes (lpt)
open Catalog (Vec crd act act_true act_false act_cons Nest band cut avg smr smr_apply smw smw_cons Trf Dat Lab Fil Tg)
open LocalFit (ColB ca cr cr_pos)
open TagGraph (TagT)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### The choices of the pads -/

/-- The choices of the pads of a word of length `n`. -/
def PA (P : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin P × PA P n

instance paF (P : ℕ) : ∀ n, Fintype (PA P n)
  | 0 => (inferInstance : Fintype Unit)
  | n + 1 =>
    letI := paF P n
    (inferInstance : Fintype (Fin P × PA P n))

/-- The weight of a choice. -/
def pθ (P n : ℕ) (_ : PA P n) : ℂ := ((P : ℂ)⁻¹) ^ n

/-- The list of the pads. -/
def pks (P : ℕ) : ∀ n, PA P n → List ℕ
  | 0, _ => []
  | n + 1, a => a.1.val :: pks P n a.2

theorem pks_len (P : ℕ) : ∀ (n : ℕ) (a : PA P n), (pks P n a).length = n
  | 0, _ => rfl
  | n + 1, a => congrArg Nat.succ (pks_len P n a.2)

/-- The weights have total mass at most one. -/
theorem pθ_sum (P : ℕ) : ∀ n, ∑ a : PA P n, ‖pθ P n a‖ ≤ 1
  | 0 => by
    show ∑ _a : Unit, ‖((P : ℂ)⁻¹) ^ 0‖ ≤ 1
    rw [Fintype.sum_unique, pow_zero, norm_one]
  | n + 1 => by
    have ih := pθ_sum P n
    have e1 : ∑ a : PA P (n + 1), ‖pθ P (n + 1) a‖ = ∑ q : Fin P, ∑ a : PA P n, ‖((P : ℂ)⁻¹) ^ (n + 1)‖ :=
      Fintype.sum_prod_type fun _ : Fin P × PA P n => ‖((P : ℂ)⁻¹) ^ (n + 1)‖
    have e2 : ∑ a : PA P n, ‖((P : ℂ)⁻¹) ^ (n + 1)‖ = (P : ℝ)⁻¹ * ∑ a : PA P n, ‖pθ P n a‖ := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      show ‖((P : ℂ)⁻¹) ^ (n + 1)‖ = (P : ℝ)⁻¹ * ‖((P : ℂ)⁻¹) ^ n‖
      rw [pow_succ, norm_mul, norm_inv, Complex.norm_natCast, mul_comm]
    rw [e1, e2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul, zero_mul]
      exact zero_le_one
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0.ne'), one_mul]
      exact ih

/-- **A smeared word is the average over the choices of its pads.** -/
theorem pads_eq (P : ℕ) {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 : Type*} (Pr : 𝓕 → X →L[ℂ] X) :
    ∀ (w : List ((ℕ → 𝓕) × Bool)) (x : X), smw Pr P w x = ∑ a : PA P w.length, pθ P w.length a • act Pr (zw w (pks P w.length a)) x
  | [], x => by
    show x = ∑ _a : Unit, ((P : ℂ)⁻¹) ^ 0 • x
    rw [Fintype.sum_unique, pow_zero, one_smul]
  | (T, b) :: w, x => by
    have ih := pads_eq P Pr w x
    have e1 : ∑ a : PA P ((T, b) :: w).length, pθ P ((T, b) :: w).length a • act Pr (zw ((T, b) :: w) (pks P ((T, b) :: w).length a)) x =
        ∑ q : Fin P, ∑ a : PA P w.length, ((P : ℂ)⁻¹) ^ (w.length + 1) • act Pr ((T q.val, b) :: zw w (pks P w.length a)) x :=
      Fintype.sum_prod_type fun a : Fin P × PA P w.length =>
        ((P : ℂ)⁻¹) ^ (w.length + 1) • act Pr ((T a.1.val, b) :: zw w (pks P w.length a.2)) x
    rw [smw_cons, smr_apply, ih, e1]
    unfold avg
    rw [Finset.sum_range, smul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [ltr_sum, smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [smul_smul, act_cons]
    refine congrArg (fun c : ℂ => c • Catalog.ltr Pr (T q.val) b (act Pr (zw w (pks P w.length a)) x)) ?_
    show (P : ℂ)⁻¹ * ((P : ℂ)⁻¹) ^ w.length = ((P : ℂ)⁻¹) ^ (w.length + 1)
    rw [pow_succ, mul_comm]

theorem zw_length {𝓕 : Type*} : ∀ (w : List ((ℕ → 𝓕) × Bool)) (ps : List ℕ), (zw w ps).length = w.length
  | [], _ => rfl
  | q :: w, ps => congrArg Nat.succ (zw_length w ps.tail)

/-! ### Maps which intertwine the projections -/

section Inter

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup V] [InnerProductSpace ℂ V] {𝓕 : Type*}
  {T : E →ₗ[ℂ] V} {A : 𝓕 → E →L[ℂ] E} {B : 𝓕 → V →L[ℂ] V}

theorem it_act (h : ∀ f x, T (A f x) = B f (T x)) (x : E) : ∀ v : List (𝓕 × Bool), T (act A v x) = act B v (T x)
  | [] => rfl
  | (f, true) :: v => by
      rw [act_true, act_true, h, it_act h x v]
  | (f, false) :: v => by
      rw [act_false, act_false, map_sub, h, it_act h x v]

/-- Coupled averages of words. -/
theorem it_tw {P : ℕ → 𝓕 → E →L[ℂ] E} {n : ℕ} (h : ∀ f x, T (P n f x) = B f (T x)) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ)
    (v : 𝒜 → List (𝓕 × Bool)) (x : E) : T (Tw θ v P n x) = ∑ a, θ a • act B (v a) (T x) := by
  rw [Tw_apply, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul, it_act h x (v a)]

/-- **Smeared words.** -/
theorem it_smw {P : ℕ → 𝓕 → E →L[ℂ] E} {n : ℕ} (h : ∀ f x, T (P n f x) = B f (T x)) (R : ℕ) (w : List ((ℕ → 𝓕) × Bool)) (x : E) :
    T (Tw (pθ R w.length) (fun a => zw w (pks R w.length a)) P n x) = smw B R w (T x) := by
  rw [it_tw h, pads_eq R B w (T x)]

theorem it_cut (h : ∀ f x, T (A f x) = B f (T x)) (ql : ℕ → 𝓕) (R k : ℕ) (x : E) :
    T (cut (fun p => A (ql p)) R k x) = cut (fun p => B (ql p)) R k (T x) := by
  unfold cut
  by_cases h1 : k = 0
  · rw [if_pos h1, if_pos h1, map_zero]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : k ≤ R
    · rw [if_pos h2, if_pos h2, h]
    · rw [if_neg h2, if_neg h2]

/-- **Bands.** -/
theorem it_band (h : ∀ f x, T (A f x) = B f (T x)) (ql : ℕ → 𝓕) (R i : ℕ) (x : E) :
    T (band (fun p => A (ql p)) R i x) = band (fun p => B (ql p)) R i (T x) := by
  unfold band
  rw [map_sub, it_cut h, it_cut h]

end Inter

/-! ### The individual projections of a slot on the root -/

section Slot

variable {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT} {S : Dat κ 𝒱 𝒢} {cat hcat : List Bool → List (Lab tg)} {B₀ : ℝ}

/-- **The individual projections of the slot `i₀` on the root**, indexed by a target and a pad.  The first argument is the depth. -/
def prM (H : Grow S cat B₀) (N : ℕ) (i₀ : Fin 4) : ℕ → Tg 𝒢 × ℕ → LV (gd S cat N) S.a S.r →L[ℂ] LV (gd S cat N) S.a S.r :=
  pf (hG H N) fun f : Tg 𝒢 × ℕ => msk S cat N i₀ f.1 f.2

theorem prM_nest (H : Grow S cat B₀) (N : ℕ) (i₀ : Fin 4) : Nest (prM H N i₀) :=
  pf_nest (hG H N) H.hr fun f h m => msk_inh H N i₀ f.1 f.2 h m

theorem prM_loc (H : Grow S cat B₀) (N : ℕ) (i₀ : Fin 4) : ∀ n n', n' ≤ n → ∀ (f : Tg 𝒢 × ℕ) (E : Set ℤ) (x : LV (gd S cat N) S.a S.r),
    prM H N i₀ n f (Cu (gd S cat N) S.a S.r n' E x) = Cu (gd S cat N) S.a S.r n' E (prM H N i₀ n f x) :=
  pf_loc H.hr (hG H N) fun f : Tg 𝒢 × ℕ => msk S cat N i₀ f.1 f.2

variable (S cat) in
/-- The vector of a cell in the main space, as a linear map. -/
def UGl (hr : 0 < S.r) (N h : ℕ) (m : ℤ) : LV (gd S cat N) S.a S.r →ₗ[ℂ] Vec (κ ⊕ ℕ) :=
  Ul (gs_pos hr h) (lpt S.a S.r h m) (lG S cat N (wd h m)) (mG S cat N)

theorem UGl_apply (hr : 0 < S.r) (N h : ℕ) (m : ℤ) (F : LV (gd S cat N) S.a S.r) : UGl S cat hr N h m F = UG S cat hr N h m F := rfl

/-- **The cell map intertwines the global projections with those of Section 6.** -/
theorem UG_PP (H : Grow S cat B₀) {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (i₀ : Fin 4) (f : Tg 𝒢 × ℕ)
    (X : LV (gd S cat N) S.a S.r) : UGl S cat H.hr N h m (prM H N i₀ h f X) =
      (S.cel tg (wd h m)).pr (cat (wd h m)) (S.fil (wd h m) i₀ f.1 f.2) (UGl S cat H.hr N h m X) := by
  obtain ⟨e1, e2, e3⟩ := cell_word H.hr hm
  have hM : Mch (fG S cat N) (wG S cat N) (mG S cat N) (lpt S.a S.r h m) (gs S.r h) (lG S cat N (wd h m)) (msk S cat N i₀ f.1 f.2 h m)
      ((S.cel tg (wd h m)).gen (cat (wd h m)) (S.fil (wd h m) i₀ f.1 f.2)) := by
    rw [e1, e2]
    exact msk_mch H hN hm i₀ f.1 f.2
  exact U_PP (hG H N) H.hr (S.cel tg (wd h m)) (cat (wd h m)) (S.fil (wd h m) i₀ f.1 f.2) e3 (lG_inj N (wd h m)) (mu := mG S cat N)
    (fun i => nm_unit H _) (mask := msk S cat N i₀ f.1 f.2) (fun i hi x hx => msk_born H N i₀ f.1 f.2 h m i hi x (e3 hx) hx) (fG_col H N) hM X

/-- The same for the helper projections. -/
theorem UH_pr (H : Grow S cat B₀) (hc : ∀ b u, hcat u <+: hcat (b :: u)) (hrk : ∀ u, ∀ c ∈ hcat u, c.rank = 1) (v₀ : 𝒱) {N h : ℕ} (hN : h ≤ N)
    {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (i₀ : Fin 4) (f : Tg 𝒢 × ℕ) (X : LV (gd (hdat S cat) hcat N) S.a S.r) :
    UHl S cat hcat H.hr N h m (prM (hdat_grow (hcat := hcat) H hc) N i₀ h f X) =
      (S.hcel (wd h m) (cat (wd h m)) v₀).pr (hcat (wd h m)) (S.hfil (wd h m) i₀ f.1 f.2) (UHl S cat hcat H.hr N h m X) :=
  UH_PP H hc hrk v₀ hN hm i₀ f.1 f.2 X

/-! ### Histories of averages on the root -/

/-- **The history of the positive averages `u`** on the function `X`, at the depth `n`. -/
def hsT {d : ℕ} {l w : ℝ} (R : ℕ) (Pr : ℕ → Tg 𝒢 × ℕ → LV d l w →L[ℂ] LV d l w) (u : List (Tg 𝒢)) (n : ℕ) : LV d l w →L[ℂ] LV d l w :=
  Tw (pθ R (Trf.lt u).length) (fun a => zw (Trf.lt u) (pks R (Trf.lt u).length a)) Pr n

theorem lt_length {𝓛 : Type*} (u : List 𝓛) : (Trf.lt u).length = u.length := List.length_map _

/-- The histories have the properties used in Lemma 7.4. -/
theorem hsT_lt {d : ℕ} {l w : ℝ} (R : ℕ) {Pr : ℕ → Tg 𝒢 × ℕ → LV d l w →L[ℂ] LV d l w} (hP : Nest Pr)
    (hloc : ∀ n n', n' ≤ n → ∀ (f : Tg 𝒢 × ℕ) (E : Set ℤ) (x : LV d l w), Pr n f (Cu d l w n' E x) = Cu d l w n' E (Pr n f x))
    (u : List (Tg 𝒢)) {m : ℕ} (hu : u.length ≤ m) (N : ℕ) : Lt (hsT R Pr u) 1 (1 * Side.jw N m) N :=
  words_lt hP hloc _ _ (pθ_sum R _) (fun a => by
    rw [zw_length, lt_length]
    exact hu) N

/-- A history is a contraction. -/
theorem hsT_le {d : ℕ} {l w : ℝ} (R : ℕ) {Pr : ℕ → Tg 𝒢 × ℕ → LV d l w →L[ℂ] LV d l w} (hP : Nest Pr) (u : List (Tg 𝒢)) (n : ℕ) (x : LV d l w) :
    ‖hsT R Pr u n x‖ ≤ ‖x‖ := by
  have h1 := Tw_le hP (pθ R (Trf.lt u).length) (fun a => zw (Trf.lt u) (pks R (Trf.lt u).length a)) (pθ_sum R _) n x
  rwa [one_mul] at h1

/-- A history commutes with the restrictions to unions of cells of smaller depth. -/
theorem hsT_cu {d : ℕ} {l w : ℝ} (R : ℕ) {Pr : ℕ → Tg 𝒢 × ℕ → LV d l w →L[ℂ] LV d l w} (hP : Nest Pr)
    (hloc : ∀ n n', n' ≤ n → ∀ (f : Tg 𝒢 × ℕ) (E : Set ℤ) (x : LV d l w), Pr n f (Cu d l w n' E x) = Cu d l w n' E (Pr n f x))
    (u : List (Tg 𝒢)) {n n' : ℕ} (hn : n' ≤ n) (E : Set ℤ) (x : LV d l w) : hsT R Pr u n (Cu d l w n' E x) = Cu d l w n' E (hsT R Pr u n x) :=
  (hsT_lt R hP hloc u le_rfl 0).loc n n' hn E x

section AtCell

variable {N h : ℕ} {m : ℤ} {v₀ : 𝒱} {sa : Fin 4} {sl : Bool → Fin 4} {y : Vec ((κ ⊕ ℕ) ⊕ ℕ)}
  {Gf : Bool → Vec ((κ ⊕ ℕ) ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] ℂ}

/-- **A family of projections has the filters of the slot `i₀` at the cell**: the cell map intertwines it with the projections of Section 6. -/
def AtC (S : Dat κ 𝒱 𝒢) (cat : List Bool → List (Lab tg)) (hr : 0 < S.r) (N h : ℕ) (m : ℤ) (i₀ : Fin 4)
    (Pr : ℕ → Tg 𝒢 × ℕ → LV (gd S cat N) S.a S.r →L[ℂ] LV (gd S cat N) S.a S.r) : Prop :=
  ∀ (f : Tg 𝒢 × ℕ) (X : LV (gd S cat N) S.a S.r), UGl S cat hr N h m (Pr h f X) =
    (S.cel tg (wd h m)).pr (cat (wd h m)) (S.fil (wd h m) i₀ f.1 f.2) (UGl S cat hr N h m X)

theorem prM_atC (H : Grow S cat B₀) (hN : h ≤ N) (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (i₀ : Fin 4) :
    AtC S cat H.hr N h m i₀ (prM H N i₀) := fun f X => UG_PP H hN hm i₀ f X

/-- **The histories of the cleared slots at a cell.** -/
theorem hsT_main {hr : 0 < S.r} {s : Bool} {Pr : ℕ → Tg 𝒢 × ℕ → LV (gd S cat N) S.a S.r →L[ℂ] LV (gd S cat N) S.a S.r}
    (hP : AtC S cat hr N h m (sl s) Pr) (hl : List (Lab tg)) (u : List (Tg 𝒢))
    {X : LV (gd S cat N) S.a S.r} (hX : UGl S cat hr N h m X = S.z (wd h m) (sl s)) :
    UGl S cat hr N h m (hsT S.P Pr u h X) = (S.trf (wd h m) (cat (wd h m)) hl v₀ y sa sl Gf).hx s u := by
  have h1 := it_smw (T := UGl S cat hr N h m) (P := Pr) (n := h)
    (B := fun f : Tg 𝒢 × ℕ => (S.cel tg (wd h m)).pr (cat (wd h m)) (S.fil (wd h m) (sl s) f.1 f.2)) hP S.P (Trf.lt u) X
  rw [hX] at h1
  exact h1

/-- **The histories of the helper averages at a cell.** -/
theorem hsT_help (H : Grow S cat B₀) (hc : ∀ b u, hcat u <+: hcat (b :: u)) (hrk : ∀ u, ∀ c ∈ hcat u, c.rank = 1) (hN : h ≤ N)
    (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (u : List (Tg 𝒢)) {Y : LV (gd (hdat S cat) hcat N) S.a S.r} (hY : UHl S cat hcat H.hr N h m Y = y) :
    UHl S cat hcat H.hr N h m (hsT S.P (prM (hdat_grow (hcat := hcat) H hc) N sa) u h Y) =
      (S.trf (wd h m) (cat (wd h m)) (hcat (wd h m)) v₀ y sa sl Gf).hy u := by
  have h1 := it_smw (T := UHl S cat hcat H.hr N h m) (P := prM (hdat_grow (hcat := hcat) H hc) N sa) (n := h)
    (B := fun f : Tg 𝒢 × ℕ => (S.hcel (wd h m) (cat (wd h m)) v₀).pr (hcat (wd h m)) (S.hfil (wd h m) sa f.1 f.2))
    (fun f x => UH_pr H hc hrk v₀ hN hm sa f x) S.P (Trf.lt u) Y
  rw [hY] at h1
  exact h1

/-- **The bands of a filter in a cleared slot.** -/
theorem bd_main {hr : 0 < S.r} {s : Bool} {Pr : ℕ → Tg 𝒢 × ℕ → LV (gd S cat N) S.a S.r →L[ℂ] LV (gd S cat N) S.a S.r}
    (hP : AtC S cat hr N h m (sl s) Pr) (hl : List (Lab tg)) (t : Tg 𝒢) (i : ℕ) (X : LV (gd S cat N) S.a S.r) :
    UGl S cat hr N h m (band (fun p => Pr h (t, p)) S.P i X) =
      band ((S.trf (wd h m) (cat (wd h m)) hl v₀ y sa sl Gf).Q s t) S.P i (UGl S cat hr N h m X) :=
  it_band (T := UGl S cat hr N h m) (A := Pr h)
    (B := fun f : Tg 𝒢 × ℕ => (S.cel tg (wd h m)).pr (cat (wd h m)) (S.fil (wd h m) (sl s) f.1 f.2)) hP (fun p => (t, p)) S.P i X

/-- **The bands of a helper filter.** -/
theorem bd_help (H : Grow S cat B₀) (hc : ∀ b u, hcat u <+: hcat (b :: u)) (hrk : ∀ u, ∀ c ∈ hcat u, c.rank = 1) (hN : h ≤ N)
    (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (t : Tg 𝒢) (i : ℕ) (Y : LV (gd (hdat S cat) hcat N) S.a S.r) :
    UHl S cat hcat H.hr N h m (band (fun p => prM (hdat_grow (hcat := hcat) H hc) N sa h (t, p)) S.P i Y) =
      band ((S.trf (wd h m) (cat (wd h m)) (hcat (wd h m)) v₀ y sa sl Gf).K t) S.P i (UHl S cat hcat H.hr N h m Y) :=
  it_band (T := UHl S cat hcat H.hr N h m) (A := prM (hdat_grow (hcat := hcat) H hc) N sa h)
    (B := fun f : Tg 𝒢 × ℕ => (S.hcel (wd h m) (cat (wd h m)) v₀).pr (hcat (wd h m)) (S.hfil (wd h m) sa f.1 f.2))
    (fun f x => UH_pr H hc hrk v₀ hN hm sa f x) (fun p => (t, p)) S.P i Y

end AtCell

end Slot

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# The near-band defects of Lemma 6.9 as coupled band sums on the root

* `v4g`, **`role_ex`**, `role_v4` — the four inputs by role: the banded side, the untouched side, and the two cleared slots;
* `shb`, **`near_off`** — the near-band sum is the sum over the five offsets `j - i ∈ {-2, …, 2}` of coupled sums over the band index, with
  coefficients of size at most `2 / P`; `off_coef`;
* **`g_glob`** — the form of Lemma 6.9 at a cell, for vectors which come from functions on the root;
* **`near_glob`** — a near-band defect of Lemma 6.9 at a cell is the sum over the offsets of the forms `nbf` of Section 7, in which all inputs
  are physical coordinates of functions on the root, given by nested projections with the depth of the cell.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS cS_meas gi gs gs_pos wd wd_length)
open Catalog (Vec crd band cut nearSum bil bil_apply Trf Dat Lab Tg v4 fl)
open LocalFit (ca cr cr_pos cls L2)
open VonNeumann (nrm Admissible)
open TagGraph (TagT)
open Near (ph ph_ok ro fm)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### The inputs by role -/

/-- Four objects in the slots `a`, `i`, `j` and in the remaining one. -/
def v4g {α : Type*} (a i j : Fin 4) (q p r s : α) (k : Fin 4) : α := if k = a then p else if k = i then r else if k = j then s else q

theorem fin4_one : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1 := by decide

/-- **The numbering of the slots by role.** -/
theorem role_ex {sa sb sc sd : Fin 4} (h1 : sa ≠ sb) (h2 : sa ≠ sc) (h3 : sa ≠ sd) (h4 : sb ≠ sc) (h5 : sb ≠ sd) (h6 : sc ≠ sd) :
    ∃ e : Equiv.Perm (Fin 4), e sa = 0 ∧ e sb = 1 ∧ e sc = 2 ∧ e sd = 3 := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 4 → Fin 4, f = ro sa sb sc sd := ⟨_, rfl⟩
  have hinj : Function.Injective f := by
    intro i j hij
    rw [hf] at hij
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd hij h1
        | exact absurd hij h2
        | exact absurd hij h3
        | exact absurd hij h4
        | exact absurd hij h5
        | exact absurd hij h6
        | exact absurd hij.symm h1
        | exact absurd hij.symm h2
        | exact absurd hij.symm h3
        | exact absurd hij.symm h4
        | exact absurd hij.symm h5
        | exact absurd hij.symm h6
  obtain ⟨g, hg⟩ : ∃ g : Equiv.Perm (Fin 4), g = Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj) := ⟨_, rfl⟩
  have hgf : ∀ i, g i = f i := fun i => by
    rw [hg]
    rfl
  have key : ∀ i s, f i = s → g.symm s = i := fun i s h => by
    rw [← h, ← hgf]
    exact g.symm_apply_apply i
  exact ⟨g.symm, key 0 sa (congrFun hf 0), key 1 sb (congrFun hf 1), key 2 sc (congrFun hf 2), key 3 sd (congrFun hf 3)⟩

theorem role_v4 {α : Type*} {sa sb sc sd : Fin 4} {e : Equiv.Perm (Fin 4)} (e0 : e sa = 0) (e1 : e sb = 1) (e2 : e sc = 2) (e3 : e sd = 3)
    (q p r s : α) (k : Fin 4) : v4g sa sc sd q p r s k = ro p q r s (e k) := by
  unfold v4g
  by_cases h1 : k = sa
  · rw [if_pos h1, h1, e0]
    rfl
  · rw [if_neg h1]
    by_cases h2 : k = sc
    · rw [if_pos h2, h2, e2]
      rfl
    · rw [if_neg h2]
      by_cases h3 : k = sd
      · rw [if_pos h3, h3, e3]
        rfl
      · rw [if_neg h3]
        have h4 : e k = 1 := by
          have k0 : e k ≠ 0 := fun h => h1 (e.injective (h.trans e0.symm))
          have k2 : e k ≠ 2 := fun h => h2 (e.injective (h.trans e2.symm))
          have k3 : e k ≠ 3 := fun h => h3 (e.injective (h.trans e3.symm))
          exact fin4_one (e k) k0 k2 k3
        rw [h4]
        rfl

/-! ### The offsets -/

/-- The family `F` shifted by the offset `o - 2`, and zero outside the range `0, …, P`. -/
def shb {α : Type*} [Zero α] (o P : ℕ) (F : ℕ → α) (i : ℕ) : α := if 2 ≤ i + o ∧ i + o ≤ P + 2 then F (i + o - 2) else 0

/-- The coefficient of an offset. -/
def ofc (P : ℕ) (o : Fin 5) : ℂ := (2 - ((o : ℕ) : ℂ)) / (P : ℂ)

/-- **The coefficients have size at most `2 / P`.** -/
theorem off_coef (P : ℕ) (o : Fin 5) : ‖ofc P o‖ ≤ 2 / P := by
  have h1 : ((o : ℕ) : ℝ) ≤ 4 := by
    have h2 : (o : ℕ) ≤ 4 := Nat.lt_succ_iff.1 o.isLt
    exact_mod_cast h2
  have h0 : (0 : ℝ) ≤ ((o : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : (2 : ℂ) - ((o : ℕ) : ℂ) = ((2 - ((o : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  unfold ofc
  rw [norm_div, Complex.norm_natCast, e, Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg P)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

theorem off_one (P i j : ℕ) (c : ℂ) : ∑ o : Fin 5, (if i + (o : ℕ) = j + 2 then ofc P o * c else 0) =
    if Catalog.Near i j then (((i : ℂ) - (j : ℂ)) / (P : ℂ)) * c else 0 := by
  by_cases h : Catalog.Near i j
  · obtain ⟨h1, h2⟩ := h
    have h3 : j + 2 - i < 5 := by omega
    rw [if_pos (show Catalog.Near i j from ⟨h1, h2⟩), sum_eq_single (⟨j + 2 - i, h3⟩ : Fin 5)]
    · have h4 : i + (j + 2 - i) = j + 2 := by omega
      have h5 : (i : ℂ) + ((j + 2 - i : ℕ) : ℂ) = (j : ℂ) + 2 := by
        rw [← Nat.cast_add, h4, Nat.cast_add, Nat.cast_ofNat]
      have h6 : (2 : ℂ) - ((j + 2 - i : ℕ) : ℂ) = (i : ℂ) - (j : ℂ) := by linear_combination -h5
      have h7 : ofc P (⟨j + 2 - i, h3⟩ : Fin 5) = ((i : ℂ) - (j : ℂ)) / (P : ℂ) := by
        show (2 - ((j + 2 - i : ℕ) : ℂ)) / (P : ℂ) = _
        rw [h6]
      refine (if_pos h4).trans ?_
      rw [h7]
    · intro o _ ho
      refine if_neg fun h4 => ho (Fin.ext ?_)
      show (o : ℕ) = j + 2 - i
      omega
    · exact fun h4 => absurd (mem_univ _) h4
  · rw [if_neg h]
    refine sum_eq_zero fun o _ => if_neg fun h4 => h ?_
    have h5 := o.isLt
    exact ⟨by omega, by omega⟩

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- **The near-band sum by offsets.** -/
theorem near_off (B : Y →ₗ[ℂ] X →ₗ[ℂ] ℂ) (K : ℕ → Y →L[ℂ] Y) (Q : ℕ → X →L[ℂ] X) (P : ℕ) (y : Y) (x : X) :
    nearSum B K Q P y x = ∑ o : Fin 5, ofc P o * ∑ i : Fin (P + 1), B (band K P i y) (shb o P (fun j => band Q P j x) i) := by
  have h1 : ∀ (o : Fin 5) (i : ℕ), ofc P o * B (band K P i y) (shb o P (fun j => band Q P j x) i) =
      ∑ j ∈ range (P + 1), if i + (o : ℕ) = j + 2 then ofc P o * B (band K P i y) (band Q P j x) else 0 := by
    intro o i
    by_cases h : 2 ≤ i + (o : ℕ) ∧ i + (o : ℕ) ≤ P + 2
    · have e : shb o P (fun j => band Q P j x) i = band Q P (i + o - 2) x := if_pos h
      rw [e, sum_eq_single (i + (o : ℕ) - 2)]
      · exact (if_pos (by omega)).symm
      · exact fun j _ hj => if_neg (by omega)
      · exact fun h2 => absurd (mem_range.2 (by omega)) h2
    · have e : shb o P (fun j => band Q P j x) i = 0 := if_neg h
      rw [e, map_zero, mul_zero]
      refine (sum_eq_zero fun j hj => if_neg fun h2 => h ?_).symm
      have h3 := mem_range.1 hj
      exact ⟨by omega, by omega⟩
  have h2 : ∀ o : Fin 5, ofc P o * ∑ i : Fin (P + 1), B (band K P i y) (shb o P (fun j => band Q P j x) i) =
      ∑ i ∈ range (P + 1), ∑ j ∈ range (P + 1), if i + (o : ℕ) = j + 2 then ofc P o * B (band K P i y) (band Q P j x) else 0 := by
    intro o
    rw [mul_sum, sum_range fun i => ∑ j ∈ range (P + 1), if i + (o : ℕ) = j + 2 then ofc P o * B (band K P i y) (band Q P j x) else 0]
    exact sum_congr rfl fun i _ => h1 o i
  rw [sum_congr rfl fun o _ => h2 o, sum_comm]
  unfold nearSum
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (off_one P i j (B (band K P i y) (band Q P j x))).symm

/-- Linear maps commute with the shift. -/
theorem shb_map {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V] (T : E →ₗ[ℂ] V) (o P : ℕ) (F : ℕ → E) (i : ℕ) :
    T (shb o P F i) = shb o P (fun j => T (F j)) i := by
  unfold shb
  by_cases h : 2 ≤ i + o ∧ i + o ≤ P + 2
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, map_zero]

/-! ### The form at a cell -/

section Form

variable {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT} {S : Dat κ 𝒱 𝒢} {cat hcat : List Bool → List (Lab tg)} {B₀ : ℝ} {N h : ℕ} {m : ℤ} {v₀ : 𝒱}

/-- The physical coordinates are square integrable on every cell. -/
theorem ph_l2 {d : ℕ} {l w a r : ℝ} (hr : 0 < r) (F : LV d l w) : L2 a r (ph F) :=
  ⟨(ph_ok F).1, nrm_mem hr.ne' _ (MeanZero.physL (I := Ro l w) measurableSet_Ico _ F)⟩

theorem v4_cls {a r : ℝ} (sa sc sd : Fin 4) (fb f1 f2 f3 : ℝ → ℂ) :
    v4 sa sc sd (cls (nrm a r fb)) (cls (nrm a r f1)) (cls (nrm a r f2)) (cls (nrm a r f3)) =
      fun k => cls (nrm a r (v4g sa sc sd fb f1 f2 f3 k)) := by
  funext k
  unfold v4 v4g
  by_cases h1 : k = sa
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : k = sc
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : k = sd
      · rw [if_pos h3, if_pos h3]
      · rw [if_neg h3, if_neg h3]

variable {D₀ : ℝ} {sa sb : Fin 4} {sl : Bool → Fin 4} {fb : ℝ → ℂ} {e : Equiv.Perm (Fin 4)}
  {Gf : Bool → Vec ((κ ⊕ ℕ) ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] ℂ}

/-- **The form of Lemma 6.9 at a cell, on vectors of functions on the root.** -/
theorem g_glob (hr : 0 < S.r) (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h))
    (hW : Admissible (ca S.a S.r (wd h m)) (cr S.r (wd h m)) D₀ (S.W (wd h m))) (hfb : L2 (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)
    (hGf : ∀ s y u φ, Gf s y u φ = fl (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (S.W (wd h m)) (v4 sa (sl s) (sl (!s))
      (cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)) (crd y none) (crd u none) (crd φ none))) {s : Bool}
    (e0 : e sa = 0) (e1 : e sb = 1) (e2 : e (sl s) = 2) (e3 : e (sl (!s)) = 3) (Y : LV (gd (hdat S cat) hcat N) S.a S.r)
    (X X' : LV (gd S cat N) S.a S.r) : Gf s (UHl S cat hcat hr N h m Y) (UGl S cat hr N h m X) (UGl S cat hr N h m X') =
      fm (cr S.r (wd h m)) (S.W (wd h m)) e (ph Y) fb (ph X) (ph X') := by
  have hrw := cr_pos hr (wd h m)
  have k1 := UH_phys (S := S) (cat := cat) (hcat := hcat) hr N hm Y
  have k2 : crd (UGl S cat hr N h m X) none = cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (ph X)) := UG_phys hr N hm X
  have k3 : crd (UGl S cat hr N h m X') none = cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (ph X')) := UG_phys hr N hm X'
  have hl2 : ∀ k, L2 (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (v4g sa (sl s) (sl (!s)) fb (ph Y) (ph X) (ph X') k) := by
    intro k
    unfold v4g
    by_cases h1 : k = sa
    · rw [if_pos h1]
      exact ph_l2 hrw Y
    · rw [if_neg h1]
      by_cases h2 : k = sl s
      · rw [if_pos h2]
        exact ph_l2 hrw X
      · rw [if_neg h2]
        by_cases h3 : k = sl (!s)
        · rw [if_pos h3]
          exact ph_l2 hrw X'
        · rw [if_neg h3]
          exact hfb
  rw [hGf, k1, k2, k3, v4_cls, Sec6.fl_cls hrw hW hl2, HI_eq_fourLinear]
  exact congrArg (fourLinearLocalForm (cr S.r (wd h m)) (S.W (wd h m))) (funext fun k => role_v4 e0 e1 e2 e3 fb (ph Y) (ph X) (ph X') k)

/-- **A near-band defect at a cell**, with all inputs on the root.  `Pc`, `Pd` are any families of projections on the root which have the filters
of the two cleared slots at this cell. -/
theorem near_glob (H : Grow S cat B₀) (hc : ∀ b u, hcat u <+: hcat (b :: u)) (hrk : ∀ u, ∀ c ∈ hcat u, c.rank = 1) (hN : h ≤ N)
    (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (hW : Admissible (ca S.a S.r (wd h m)) (cr S.r (wd h m)) D₀ (S.W (wd h m)))
    (hfb : L2 (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)
    (hGf : ∀ s y u φ, Gf s y u φ = fl (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (S.W (wd h m)) (v4 sa (sl s) (sl (!s))
      (cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)) (crd y none) (crd u none) (crd φ none))) {s : Bool}
    (e0 : e sa = 0) (e1 : e sb = 1) (e2 : e (sl s) = 2) (e3 : e (sl (!s)) = 3) {y : Vec ((κ ⊕ ℕ) ⊕ ℕ)}
    {Y : LV (gd (hdat S cat) hcat N) S.a S.r} (hY : UHl S cat hcat H.hr N h m Y = y)
    {Pc Pd : ℕ → Tg 𝒢 × ℕ → LV (gd S cat N) S.a S.r →L[ℂ] LV (gd S cat N) S.a S.r} (hPc : AtC S cat H.hr N h m (sl s) Pc)
    (hPd : AtC S cat H.hr N h m (sl (!s)) Pd) {X X' : LV (gd S cat N) S.a S.r}
    (hX : UGl S cat H.hr N h m X = S.z (wd h m) (sl s)) (hX' : UGl S cat H.hr N h m X' = S.z (wd h m) (sl (!s))) (t : Tg 𝒢)
    (w u h' : List (Tg 𝒢)) :
    (S.trf (wd h m) (cat (wd h m)) (hcat (wd h m)) v₀ y sa sl Gf).near s t w u h' =
      ∑ o : Fin 5, ofc S.P o * ∑ i : Fin (S.P + 1), fm (cr S.r (wd h m)) (S.W (wd h m)) e
        (ph (band (fun p => prM (hdat_grow (hcat := hcat) H hc) N sa h (t, p)) S.P i (hsT S.P (prM (hdat_grow (hcat := hcat) H hc) N sa) h' h Y))) fb
        (ph (shb o S.P (fun j => band (fun p => Pc h (t, p)) S.P j (hsT S.P Pc w h X)) i))
        (ph (hsT S.P Pd u h X')) := by
  obtain ⟨D, hD⟩ : ∃ D, D = S.trf (wd h m) (cat (wd h m)) (hcat (wd h m)) v₀ y sa sl Gf := ⟨_, rfl⟩
  have a1 : UHl S cat hcat H.hr N h m (hsT S.P (prM (hdat_grow (hcat := hcat) H hc) N sa) h' h Y) = D.hy h' := by
    rw [hD]
    exact hsT_help H hc hrk hN hm h' hY
  have a2 : UGl S cat H.hr N h m (hsT S.P Pc w h X) = D.hx s w := by
    rw [hD]
    exact hsT_main hPc _ w hX
  have a3 : UGl S cat H.hr N h m (hsT S.P Pd u h X') = D.hx (!s) u := by
    rw [hD]
    exact hsT_main hPd _ u hX'
  have b1 : ∀ i, UHl S cat hcat H.hr N h m (band (fun p => prM (hdat_grow (hcat := hcat) H hc) N sa h (t, p)) S.P i
      (hsT S.P (prM (hdat_grow (hcat := hcat) H hc) N sa) h' h Y)) = band (D.K t) S.P i (D.hy h') := by
    intro i
    rw [← a1, hD]
    exact bd_help H hc hrk hN hm t i _
  have b2 : ∀ j, UGl S cat H.hr N h m (band (fun p => Pc h (t, p)) S.P j (hsT S.P Pc w h X)) =
      band (D.Q s t) S.P j (D.hx s w) := by
    intro j
    rw [← a2, hD]
    exact bd_main hPc _ t j _
  have eG : D.G = Gf := by
    rw [hD]
    rfl
  have eP : D.P = S.P := by
    rw [hD]
    rfl
  have h1 : D.near s t w u h' = nearSum (bil (Gf s) (D.hx (!s) u)) (D.K t) (D.Q s t) S.P (D.hy h') (D.hx s w) := by
    unfold Trf.near
    rw [eG, eP]
  rw [← hD, h1, near_off]
  refine sum_congr rfl fun o _ => congrArg (fun c => ofc S.P o * c) (sum_congr rfl fun i _ => ?_)
  have h2 : shb (o : ℕ) S.P (fun j => band (D.Q s t) S.P j (D.hx s w)) (i : ℕ) = UGl S cat H.hr N h m
      (shb (o : ℕ) S.P (fun j => band (fun p => Pc h (t, p)) S.P j (hsT S.P Pc w h X)) (i : ℕ)) := by
    rw [shb_map]
    exact congrArg (fun F => shb (o : ℕ) S.P F (i : ℕ)) (funext fun j => (b2 j).symm)
  rw [bil_apply, h2, ← b1, ← a3]
  exact g_glob H.hr hm hW hfb hGf e0 e1 e2 e3 _ _ _

end Form

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# The energy of a band stack

"Current pad differences are mutually orthogonal projections, so the current local stack norm is bounded."

* `ppn`, `ppn_nest` — the individual projections of the pads, followed by the identity, form a nested family;
* **`band_energy`** — the squares of the norms of all bands of a vector sum to the square of its norm;
* `shb_energy` — the same for the bands shifted by an offset; `band_cu` — bands commute with local restrictions;
* **`pad_nest`** — masks which increase with the pad give nested projections.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS cS_meas gi gs gs_pos PP PP_symm PP_self PP_mem Wc)
open Side (pf Cu)
open Catalog (Nest nest_energy band cut cut_succ cut_top Dat Lab Tg)
open TagGraph (TagT)
open scoped Classical

noncomputable section

section Bands

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {T : ℕ → X →L[ℂ] X} {P : ℕ}

/-- The projections `T_0, …, T_{P-1}` and then the identity. -/
def ppn (T : ℕ → X →L[ℂ] X) (P n : ℕ) (_ : Unit) : X →L[ℂ] X := if n < P then T n else ContinuousLinearMap.id ℂ X

theorem ppn_lt {n : ℕ} (h : n < P) (u : Unit) : ppn T P n u = T n := if_pos h

theorem ppn_ge {n : ℕ} (h : ¬ n < P) (u : Unit) (x : X) : ppn T P n u x = x := by
  have e : ppn T P n u = ContinuousLinearMap.id ℂ X := if_neg h
  rw [e]
  rfl

theorem ppn_nest (hs : ∀ p u v, inner ℂ (T p u) v = inner ℂ u (T p v)) (hi : ∀ p x, T p (T p x) = T p x)
    (hm : ∀ a b, a ≤ b → b < P → ∀ x, T a (T b x) = T a x) : Nest (ppn T P) where
  sym := fun n u x y => by
    by_cases h : n < P
    · rw [ppn_lt h]
      exact hs n x y
    · rw [ppn_ge h, ppn_ge h]
  idem := fun n u x => by
    by_cases h : n < P
    · rw [ppn_lt h]
      exact hi n x
    · rw [ppn_ge h, ppn_ge h]
  nest := fun u a b hab x => by
    by_cases hb : b < P
    · rw [ppn_lt hb, ppn_lt (lt_of_le_of_lt hab hb)]
      exact hm a b hab hb x
    · rw [ppn_ge hb]

theorem cut_ppn {k : ℕ} (hk : k ≤ P) (x : X) : cut T P (k + 1) x = ppn T P k () x := by
  by_cases h : k < P
  · rw [cut_succ h, ppn_lt h]
  · have e : k = P := le_antisymm hk (not_lt.1 h)
    rw [ppn_ge h, e]
    exact cut_top

/-- **The bands of a vector are orthogonal**: their energies sum to the energy of the vector. -/
theorem band_energy (hP : 0 < P) (hs : ∀ p u v, inner ℂ (T p u) v = inner ℂ u (T p v)) (hi : ∀ p x, T p (T p x) = T p x)
    (hm : ∀ a b, a ≤ b → b < P → ∀ x, T a (T b x) = T a x) (x : X) : ∑ i ∈ range (P + 1), ‖band T P i x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hN := ppn_nest hs hi hm
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, E = fun (k : ℕ) => ‖ppn T P k () x‖ ^ 2 := ⟨_, rfl⟩
  have h0 : ‖band T P 0 x‖ ^ 2 = E 0 := by
    have e : band T P 0 x = ppn T P 0 () x := by
      show cut T P (0 + 1) x - cut T P 0 x = _
      rw [cut_ppn (Nat.zero_le P), Catalog.cut_zero, sub_zero]
    rw [e, hE]
  have h1 : ∀ i ∈ range P, ‖band T P (i + 1) x‖ ^ 2 = E (i + 1) - E i := by
    intro i hi'
    have hiP : i < P := mem_range.1 hi'
    have e : band T P (i + 1) x = ppn T P (i + 1) () x - ppn T P i () x := by
      show cut T P (i + 1 + 1) x - cut T P (i + 1) x = _
      rw [cut_ppn (Nat.succ_le_of_lt hiP), cut_ppn hiP.le]
    rw [e, hE]
    exact nest_energy hN () (Nat.le_succ i) x
  have h2 : E P = ‖x‖ ^ 2 := by
    rw [hE]
    show ‖ppn T P P () x‖ ^ 2 = ‖x‖ ^ 2
    rw [ppn_ge (lt_irrefl P)]
  rw [sum_range_succ', h0, sum_congr rfl h1, sum_range_sub E P, h2]
  ring

/-- **The shifted bands** are a part of the bands. -/
theorem shb_energy (o : ℕ) (F : ℕ → X) : ∑ i : Fin (P + 1), ‖shb o P F i‖ ^ 2 ≤ ∑ j ∈ range (P + 1), ‖F j‖ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin (P + 1)), A = univ.filter fun i : Fin (P + 1) => 2 ≤ (i : ℕ) + o ∧ (i : ℕ) + o ≤ P + 2 := ⟨_, rfl⟩
  have h1 : ∑ i : Fin (P + 1), ‖shb o P F i‖ ^ 2 = ∑ i ∈ A, ‖F ((i : ℕ) + o - 2)‖ ^ 2 := by
    rw [hA, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold shb
    by_cases h : 2 ≤ (i : ℕ) + o ∧ (i : ℕ) + o ≤ P + 2
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, norm_zero, zero_pow two_ne_zero]
  have hmem : ∀ i ∈ A, 2 ≤ (i : ℕ) + o ∧ (i : ℕ) + o ≤ P + 2 := fun i hi => by
    rw [hA] at hi
    exact (mem_filter.1 hi).2
  have hinj : ∀ i ∈ A, ∀ i' ∈ A, (i : ℕ) + o - 2 = (i' : ℕ) + o - 2 → i = i' := fun i hi i' hi' h => by
    have k1 := hmem i hi
    have k2 := hmem i' hi'
    exact Fin.ext (by omega)
  rw [h1, ← sum_image (f := fun j => ‖F j‖ ^ 2) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => sq_nonneg _
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
  have k1 := hmem i hi
  exact mem_range.2 (by omega)

/-- Bands commute with maps which commute with the projections. -/
theorem band_comm {R : X →L[ℂ] X} (h : ∀ p x, T p (R x) = R (T p x)) (i : ℕ) (x : X) : band T P i (R x) = R (band T P i x) :=
  (it_band (T := (R : X →ₗ[ℂ] X)) (A := T) (B := T) (fun p x => (h p x).symm) (fun p => p) P i x).symm

end Bands

/-! ### The projections of a slot -/

section Pads

variable {d : ℕ} {l w : ℝ} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))

/-- **Larger masks give larger projections** at every depth. -/
theorem pad_nest {M M' : ℕ → ℤ → Finset (Fin d)} (h : ∀ n m, M n m ⊆ M' n m) (n : ℕ) (x : LV d l w) :
    PP hΦ M n (PP hΦ M' n x) = PP hΦ M n x := by
  have hle : MeanZero.Wo hΦ M n ≤ MeanZero.Wo hΦ M' n := by
    refine Submodule.span_mono ?_
    rintro c ⟨m, i, hi, rfl⟩
    exact ⟨m, i, h n m hi, rfl⟩
  have hle' : Wc hΦ M n ≤ Wc hΦ M' n := Submodule.topologicalClosure_mono hle
  -- the residual of the larger projection is orthogonal to the smaller space
  have key : ∀ y : LV d l w, (inner ℂ (PP hΦ M n (PP hΦ M' n x)) y : ℂ) = inner ℂ (PP hΦ M n x) y := by
    intro y
    have h1 : PP hΦ M' n (PP hΦ M n y) = PP hΦ M n y := PP_self hΦ M' (hle' (PP_mem hΦ M n y))
    rw [PP_symm hΦ M n, PP_symm hΦ M' n, h1, ← PP_symm hΦ M n]
  exact ext_inner_right ℂ key

end Pads

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# The transfer steps of a leaf

The order in which Lemma 6.9 removes the filters of the two cleared slots depends only on the ranks, not on the cell or on the group.  Here the
filters are symbols: the ball filter of the current group, in place of `G`, is `ball ()`.  Every use of the leaf has the same finite list of steps.

* `sbt` — the filter of a symbol for the group `G`; `sbt_rk`; `lw_sbt` — the words of a leaf;
* `Stp`, `runS` — a step: the slot, the filter, the remaining words, and the averages which have been transferred before;
* **`run_sym`** — the near-band defects of `Trf.run` are the defects of the symbolic steps;
* **`stp_mem`** — the words of a step are parts of the words of the leaf, and the lengths are bounded;
* `sgn_sym` — the expansion of the complementary factors;
* **`leaf_69`** — Lemma 6.9 at a use, with the symbolic words and steps.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset
open Catalog (Vec crd Trf Dat Lab Leaf Tg jj fl v4 L2c)
open LocalFit (ca cr)
open TagGraph (TagT)
open scoped Classical

noncomputable section

/-! ### Symbols -/

/-- The filter of a symbol for the group `G`. -/
def sbt {𝒢 : Type*} (G : 𝒢) : Tg Unit → Tg 𝒢
  | .cum m => .cum m
  | .ball _ j => .ball G j

/-- The rank of a symbol, for a search of length `Ls`. -/
def srk (Ls : ℕ) : Tg Unit → ℕ
  | .cum m => Ls - m + 1
  | .ball _ j => Ls + 1 + j

variable {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT}

theorem sbt_rk (S : Dat κ 𝒱 𝒢) (w : List Bool) (l : List (Lab tg)) (G : 𝒢) (t : Tg Unit) : (S.loc w l).trk (sbt G t) = srk S.L t := by
  cases t with
  | cum m => rfl
  | ball _ j => rfl

theorem lw_sbt (lf : Leaf) (G : 𝒢) (i : Fin 4) : Dat.lw lf G i = (Dat.lw lf () i).map fun q => (sbt G q.1, q.2) := by
  unfold Dat.lw
  rw [List.map_cons, List.map_map]
  first
    | done
    | rfl

/-! ### The steps -/

/-- **A transfer step**: the filter `t` leaves the slot `s`, in which the word `w` remains; the other slot has the word `u`; the averages `h` have
been transferred before. -/
structure Stp (𝓛 : Type*) where
  s : Bool
  t : 𝓛
  w : List 𝓛
  u : List 𝓛
  h : List 𝓛

/-- **The steps**, in the order of the ranks: the final word of averages and the list of the steps. -/
def runS {𝓛 : Type*} (rk : 𝓛 → ℕ) : ℕ → List 𝓛 → List 𝓛 → List 𝓛 → List 𝓛 × List (Stp 𝓛)
  | 0, _, _, h' => (h', [])
  | _ + 1, [], [], h' => (h', [])
  | n + 1, t :: w, [], h' => ((runS rk n w [] (t :: h')).1, ⟨false, t, w, [], h'⟩ :: (runS rk n w [] (t :: h')).2)
  | n + 1, [], t :: w, h' => ((runS rk n [] w (t :: h')).1, ⟨true, t, w, [], h'⟩ :: (runS rk n [] w (t :: h')).2)
  | n + 1, t :: w, t' :: w', h' =>
    if rk t' < rk t then ((runS rk n w (t' :: w') (t :: h')).1, ⟨false, t, w, t' :: w', h'⟩ :: (runS rk n w (t' :: w') (t :: h')).2)
    else ((runS rk n (t :: w) w' (t' :: h')).1, ⟨true, t', w', t :: w, h'⟩ :: (runS rk n (t :: w) w' (t' :: h')).2)

section Sym

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {𝓛 𝓛₀ 𝒱' : Type*}

/-- The defect of a symbolic step. -/
def nearS (D : Trf X Y 𝓛 𝒱') (g : 𝓛₀ → 𝓛) (x : Stp 𝓛₀) : ℂ := D.near x.s (g x.t) (x.w.map g) (x.u.map g) (x.h.map g)

/-- **The run with symbolic words.** -/
theorem run_sym (D : Trf X Y 𝓛 𝒱') (g : 𝓛₀ → 𝓛) (rk : 𝓛₀ → ℕ) (hrk : ∀ t, D.rk (g t) = rk t) : ∀ (n : ℕ) (u u' h' : List 𝓛₀),
    D.run n (u.map g) (u'.map g) (h'.map g) = ((runS rk n u u' h').1.map g, ((runS rk n u u' h').2.map (nearS D g)).sum)
  | 0, _, _, _ => rfl
  | _ + 1, [], [], _ => rfl
  | n + 1, t :: w, [], h' => by
      have ih := run_sym D g rk hrk n w [] (t :: h')
      show ((D.run n (w.map g) ([].map g) ((t :: h').map g)).1, D.near false (g t) (w.map g) ([].map g) (h'.map g) +
        (D.run n (w.map g) ([].map g) ((t :: h').map g)).2) = _
      rw [ih]
      rfl
  | n + 1, [], t :: w, h' => by
      have ih := run_sym D g rk hrk n [] w (t :: h')
      show ((D.run n ([].map g) (w.map g) ((t :: h').map g)).1, D.near true (g t) (w.map g) ([].map g) (h'.map g) +
        (D.run n ([].map g) (w.map g) ((t :: h').map g)).2) = _
      rw [ih]
      rfl
  | n + 1, t :: w, t' :: w', h' => by
      by_cases hc : rk t' < rk t
      · have ih := run_sym D g rk hrk n w (t' :: w') (t :: h')
        have hc' : D.rk (g t') < D.rk (g t) := by
          rw [hrk, hrk]
          exact hc
        have e1 : D.run (n + 1) ((t :: w).map g) ((t' :: w').map g) (h'.map g) =
            ((D.run n (w.map g) ((t' :: w').map g) ((t :: h').map g)).1, D.near false (g t) (w.map g) ((t' :: w').map g) (h'.map g) +
              (D.run n (w.map g) ((t' :: w').map g) ((t :: h').map g)).2) := if_pos hc'
        have e2 : runS rk (n + 1) (t :: w) (t' :: w') h' = ((runS rk n w (t' :: w') (t :: h')).1,
            ⟨false, t, w, t' :: w', h'⟩ :: (runS rk n w (t' :: w') (t :: h')).2) := if_pos hc
        rw [e1, e2, ih]
        rfl
      · have ih := run_sym D g rk hrk n (t :: w) w' (t' :: h')
        have hc' : ¬ D.rk (g t') < D.rk (g t) := by
          rw [hrk, hrk]
          exact hc
        have e1 : D.run (n + 1) ((t :: w).map g) ((t' :: w').map g) (h'.map g) =
            ((D.run n ((t :: w).map g) (w'.map g) ((t' :: h').map g)).1, D.near true (g t') (w'.map g) ((t :: w).map g) (h'.map g) +
              (D.run n ((t :: w).map g) (w'.map g) ((t' :: h').map g)).2) := if_neg hc'
        have e2 : runS rk (n + 1) (t :: w) (t' :: w') h' = ((runS rk n (t :: w) w' (t' :: h')).1,
            ⟨true, t', w', t :: w, h'⟩ :: (runS rk n (t :: w) w' (t' :: h')).2) := if_neg hc
        rw [e1, e2, ih]
        rfl

/-- The conditions on the words of a step, for the words `a` in the slot `false` and `a'` in the slot `true`, and the length `m`. -/
structure Stp.In (x : Stp 𝓛₀) (a a' : List 𝓛₀) (m : ℕ) : Prop where
  own : (x.t :: x.w).Sublist (cond x.s a' a)
  oth : x.u.Sublist (cond x.s a a')
  len : x.h.length < m

/-- **The words of the steps are parts of the initial words.** -/
theorem stp_mem (rk : 𝓛₀ → ℕ) {a a' : List 𝓛₀} {m : ℕ} : ∀ (n : ℕ) (u u' h' : List 𝓛₀), u.Sublist a → u'.Sublist a' →
    h'.length + (u.length + u'.length) ≤ m → (∀ x ∈ (runS rk n u u' h').2, x.In a a' m) ∧ (runS rk n u u' h').1.length ≤ m
  | 0, u, u', h', _, _, hm => ⟨fun x hx => absurd hx List.not_mem_nil, (Nat.le_add_right _ _).trans hm⟩
  | _ + 1, [], [], h', _, _, hm => ⟨fun x hx => absurd hx List.not_mem_nil, (Nat.le_add_right _ _).trans hm⟩
  | n + 1, t :: w, [], h', hu, hu', hm => by
      rw [List.length_cons] at hm
      obtain ⟨h1, h2⟩ := stp_mem (m := m) rk n w [] (t :: h') ((List.sublist_cons_self t w).trans hu) hu' (by rw [List.length_cons]; omega)
      refine ⟨fun x hx => ?_, h2⟩
      rcases List.mem_cons.1 hx with h | h
      · rw [h]
        exact ⟨hu, List.nil_sublist _, by show h'.length < m; omega⟩
      · exact h1 x h
  | n + 1, [], t :: w, h', hu, hu', hm => by
      rw [List.length_cons] at hm
      obtain ⟨h1, h2⟩ := stp_mem (m := m) rk n [] w (t :: h') hu ((List.sublist_cons_self t w).trans hu') (by rw [List.length_cons]; omega)
      refine ⟨fun x hx => ?_, h2⟩
      rcases List.mem_cons.1 hx with h | h
      · rw [h]
        exact ⟨hu', List.nil_sublist _, by show h'.length < m; omega⟩
      · exact h1 x h
  | n + 1, t :: w, t' :: w', h', hu, hu', hm => by
      rw [List.length_cons, List.length_cons] at hm
      by_cases hc : rk t' < rk t
      · obtain ⟨h1, h2⟩ := stp_mem (m := m) rk n w (t' :: w') (t :: h') ((List.sublist_cons_self t w).trans hu) hu'
          (by rw [List.length_cons, List.length_cons]; omega)
        have e2 : runS rk (n + 1) (t :: w) (t' :: w') h' = ((runS rk n w (t' :: w') (t :: h')).1,
            ⟨false, t, w, t' :: w', h'⟩ :: (runS rk n w (t' :: w') (t :: h')).2) := if_pos hc
        rw [e2]
        refine ⟨fun x hx => ?_, h2⟩
        rcases List.mem_cons.1 hx with h | h
        · rw [h]
          exact ⟨hu, hu', by show h'.length < m; omega⟩
        · exact h1 x h
      · obtain ⟨h1, h2⟩ := stp_mem (m := m) rk n (t :: w) w' (t' :: h') hu ((List.sublist_cons_self t' w').trans hu')
          (by rw [List.length_cons, List.length_cons]; omega)
        have e2 : runS rk (n + 1) (t :: w) (t' :: w') h' = ((runS rk n (t :: w) w' (t' :: h')).1,
            ⟨true, t', w', t :: w, h'⟩ :: (runS rk n (t :: w) w' (t' :: h')).2) := if_neg hc
        rw [e2]
        refine ⟨fun x hx => ?_, h2⟩
        rcases List.mem_cons.1 hx with h | h
        · rw [h]
          exact ⟨hu', hu, by show h'.length < m; omega⟩
        · exact h1 x h

/-- **The expansion of the complementary factors** of a symbolic word. -/
theorem sgn_sym (g : 𝓛₀ → 𝓛) : ∀ w : List (𝓛₀ × Bool), Trf.sgn (w.map fun q => (g q.1, q.2)) = (Trf.sgn w).map fun q => (q.1, q.2.map g)
  | [] => rfl
  | (t, true) :: w => by
      have ih := sgn_sym g w
      show (Trf.sgn (w.map fun q => (g q.1, q.2))).map (fun q => (q.1, g t :: q.2)) = ((Trf.sgn w).map fun q => (q.1, t :: q.2)).map fun q => (q.1, q.2.map g)
      rw [ih, List.map_map, List.map_map]
      first
        | done
        | rfl
  | (t, false) :: w => by
      have ih := sgn_sym g w
      show Trf.sgn (w.map fun q => (g q.1, q.2)) ++ (Trf.sgn (w.map fun q => (g q.1, q.2))).map (fun q => (-q.1, g t :: q.2)) =
        (Trf.sgn w ++ (Trf.sgn w).map fun q => (-q.1, t :: q.2)).map fun q => (q.1, q.2.map g)
      rw [ih, List.map_append, List.map_map, List.map_map]
      first
        | done
        | rfl

end Sym

/-! ### Lemma 6.9 at a use -/

/-- The words of a term of the expansion in one slot: a sign and a word of averages. -/
def lsg (lf : Leaf) (i : Fin 4) : List (ℂ × List (Tg Unit)) := Trf.sgn (Dat.lw lf () i)

/-- The number of the letters of the two cleared slots. -/
def lnn (lf : Leaf) (sl : Bool → Fin 4) : ℕ := (Dat.lw lf () (sl false)).length + (Dat.lw lf () (sl true)).length

variable {S : Dat κ 𝒱 𝒢} {g Hh M Nv n Ht m : ℕ} {D₀ Dn n₀ Z₀ Hm τ τ₂ : ℝ} {ge : List Bool → Fin Nv → 𝒢}
  {nn nh : ℕ → ℝ} {cat hcat : List Bool → List (Lab tg)} {v₀ : 𝒱} {B : Type} {slb : B → Fin 4}
  {ys : List Bool → B → Vec ((κ ⊕ ℕ) ⊕ ℕ)} {u₀ : Fin 4} {w : List Bool} {lf : Leaf} {G : 𝒢} {b : B}
  {sl : Bool → Fin 4} {sb : Fin 4}

/-- **Lemma 6.9 at a use, with symbolic words and steps.**  `Gf` is the form; the error is that of `lemma_6_9_closed`. -/
theorem leaf_69 (h : S.Use tg g Hh M Nv n Ht m D₀ Dn n₀ Z₀ Hm τ τ₂ ge nn nh cat hcat v₀ slb ys u₀ w lf G b sl sb) (sbv : L2c) :
    ∃ Gf : Bool → Vec ((κ ⊕ ℕ) ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] ℂ,
      (∀ s y u φ, Gf s y u φ = fl (ca S.a S.r w) (cr S.r w) (S.W w)
        (v4 (slb b) (sl s) (sl (!s)) sbv (crd y none) (crd u none) (crd φ none))) ∧
      ‖Gf false (ys w b) ((S.loc w (cat w)).zf lf G (sl false)) ((S.loc w (cat w)).zf lf G (sl true)) -
        ((lsg lf (sl false)).map fun q => ((lsg lf (sl true)).map fun q' => q.1 * q'.1 *
          (Gf false ((S.trf w (cat w) (hcat w) v₀ (ys w b) (slb b) sl Gf).hy ((runS (srk S.L) (lnn lf sl) q.2 q'.2 []).1.map (sbt G)))
            (S.z w (sl false)) (S.z w (sl true)) + ((runS (srk S.L) (lnn lf sl) q.2 q'.2 []).2.map
              (nearS (S.trf w (cat w) (hcat w) v₀ (ys w b) (slb b) sl Gf) (sbt G))).sum)).sum).sum‖ ≤
        2 ^ (Dat.lw lf () (sl false)).length * (2 ^ (Dat.lw lf () (sl true)).length * ((lnn lf sl : ℕ) *
          (S.trf w (cat w) (hcat w) v₀ (ys w b) (slb b) sl Gf).err (fun R => √(Dn * nn R)) (S.L + 4) (√(Dn * nh 1)) τ τ₂ ‖sbv‖)) := by
  obtain ⟨D, ⟨Gf, hD⟩, h1, h2⟩ := Dat.lemma_6_9_closed h sbv
  have eG : D.G = Gf := by
    rw [hD]
    rfl
  refine ⟨Gf, by rw [← eG]; exact h1, ?_⟩
  rw [← hD, ← eG]
  have hl : ∀ i, (Dat.lw lf G i).length = (Dat.lw lf () i).length := fun i => by rw [lw_sbt lf G i, List.length_map]
  have hs : ∀ i, Trf.sgn (Dat.lw lf G i) = (lsg lf i).map fun q => (q.1, q.2.map (sbt G)) := fun i => by
    rw [lw_sbt lf G i]
    exact sgn_sym (sbt G) (Dat.lw lf () i)
  have hrk : ∀ t, D.rk (sbt G t) = srk S.L t := fun t => by
    rw [hD]
    exact sbt_rk S w (cat w) G t
  have hr := run_sym D (sbt G) (srk S.L) hrk
  have hln : (Dat.lw lf G (sl false)).length + (Dat.lw lf G (sl true)).length = lnn lf sl := by
    rw [hl, hl]
    rfl
  rw [hln, hl, hl, hs, hs, List.map_map] at h2
  refine le_trans (le_of_eq (congrArg norm (congrArg₂ (fun a b : ℂ => a - b) rfl (congrArg List.sum (List.map_congr_left fun q _ => ?_))))) h2
  show _ = (((lsg lf (sl true)).map fun q => (q.1, q.2.map (sbt G))).map fun q' => q.1 * q'.1 *
    (D.G false (D.hy (D.run (lnn lf sl) (q.2.map (sbt G)) q'.2 []).1) (S.z w (sl false)) (S.z w (sl true)) +
      (D.run (lnn lf sl) (q.2.map (sbt G)) q'.2 []).2)).sum
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q' _ => ?_)
  show _ = q.1 * q'.1 * (D.G false (D.hy (D.run (lnn lf sl) (q.2.map (sbt G)) (q'.2.map (sbt G)) ([].map (sbt G))).1) (S.z w (sl false))
    (S.z w (sl true)) + (D.run (lnn lf sl) (q.2.map (sbt G)) (q'.2.map (sbt G)) ([].map (sbt G))).2)
  rw [hr (lnn lf sl) q.2 q'.2 []]

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# One use of a leaf, with all inputs on the root

Lemma 6.9 at a use is written with functions on the root only: the form of the two sides and of the two whole outputs is, up to the numerical error,
a finite signed sum of main terms and of near-band sums.  The words, the signs and the steps depend only on the leaf.

* `hcat_rank` — all labels of the helper catalogue have rank one;
* `mnT` — a transferred main term; `nbT` — the near-band sum of one step and one offset;
* **`use_69`** — the expansion at a use;
* `zf_out` — the argument (14) of the slot is the vector of the global output.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS gi gs gs_pos wd wd_length)
open Catalog (Vec crd band Trf Dat Lab Leaf Tg fl v4 L2c)
open LocalFit (ca cr cr_pos cls L2)
open VonNeumann (nrm Admissible)
open TagGraph (TagT)
open Near (ph ph_ok fm)
open scoped Classical ComplexConjugate

noncomputable section

variable {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT} {S : Dat κ 𝒱 𝒢} {cat hcat : List Bool → List (Lab tg)} {B₀ : ℝ} {N : ℕ}

/-- All labels of the helper catalogue have the rank one. -/
theorem hcat_rank {v₀ : 𝒱} {m Nv : ℕ} {ge : List Bool → Fin Nv → 𝒢} {B : Type} {slb : B → Fin 4} {ys : List Bool → B → Vec ((κ ⊕ ℕ) ⊕ ℕ)}
    {D₀ Dn τ n₀ : ℝ} {nh : ℕ → ℝ} (h : (S.hclo cat v₀ m ge slb ys).Closed D₀ Dn τ n₀ nh hcat) : ∀ u, ∀ c ∈ hcat u, c.rank = 1 := by
  intro u c hc
  obtain ⟨nm, _, h5⟩ := (h.label u c hc).2.1
  rw [← h5]
  rfl

/-- **A transferred main term**: the averages `h` act on the side `Y`; `Y'` is the other side, and `X`, `X'` are the whole basic inputs. -/
def mnT {d d' : ℕ} {l w : ℝ} (R : ℕ) (Pa : ℕ → Tg 𝒢 × ℕ → LV d l w →L[ℂ] LV d l w) (r : ℝ) (W : ℝ → ℝ → ℂ) (e : Equiv.Perm (Fin 4)) (G : 𝒢)
    (h : List (Tg Unit)) (s : ℕ) (Y : LV d l w) (fb : ℝ → ℂ) (X X' : LV d' l w) : ℂ :=
  fm r W e (ph (hsT R Pa (h.map (sbt G)) s Y)) fb (ph X) (ph X')

/-- **The near-band sum of the step `x` and the offset `o`**. -/
def nbT {d d' : ℕ} {l w : ℝ} (R : ℕ) (Pa : ℕ → Tg 𝒢 × ℕ → LV d l w →L[ℂ] LV d l w) (Pc Pd : ℕ → Tg 𝒢 × ℕ → LV d' l w →L[ℂ] LV d' l w) (r : ℝ)
    (W : ℝ → ℝ → ℂ) (e : Equiv.Perm (Fin 4)) (G : 𝒢) (x : Stp (Tg Unit)) (o : Fin 5) (s : ℕ) (Y : LV d l w) (fb : ℝ → ℂ) (X X' : LV d' l w) : ℂ :=
  ∑ i : Fin (R + 1), fm r W e (ph (band (fun p => Pa s (sbt G x.t, p)) R i (hsT R Pa (x.h.map (sbt G)) s Y))) fb
    (ph (shb o R (fun j => band (fun p => Pc s (sbt G x.t, p)) R j (hsT R Pc (x.w.map (sbt G)) s X)) i)) (ph (hsT R Pd (x.u.map (sbt G)) s X'))

variable {gg Hh M Nv n Ht mm : ℕ} {D₀ Dn n₀ Z₀ Hm τ τ₂ : ℝ} {ge : List Bool → Fin Nv → 𝒢} {nn nh : ℕ → ℝ} {v₀ : 𝒱} {B : Type} {slb : B → Fin 4}
  {ys : List Bool → B → Vec ((κ ⊕ ℕ) ⊕ ℕ)} {u₀ : Fin 4} {lf : Leaf} {G : 𝒢} {b : B} {sl : Bool → Fin 4} {sb : Fin 4} {h : ℕ} {m : ℤ}

/-- **Lemma 6.9 at a use, on the root.**  `Y` has the vector of the side state `ys w b` at the cell, `fb` is the other side, `X s` have the vectors of the
basic arguments of the cleared slots and `Z s` those of the whole arguments (14). -/
theorem use_69 (H : Grow S cat B₀) (hN : h ≤ N) (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h))
    (hU : S.Use tg gg Hh M Nv n Ht mm D₀ Dn n₀ Z₀ Hm τ τ₂ ge nn nh cat hcat v₀ slb ys u₀ (wd h m) lf G b sl sb)
    {fb : ℝ → ℂ} (hfb : L2 (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb) {e : Bool → Equiv.Perm (Fin 4)}
    (he : ∀ s, e s (slb b) = 0 ∧ e s sb = 1 ∧ e s (sl s) = 2 ∧ e s (sl (!s)) = 3)
    {Y : LV (gd (hdat S cat) hcat N) S.a S.r} (hY : UHl S cat hcat H.hr N h m Y = ys (wd h m) b)
    {Pr : Bool → ℕ → Tg 𝒢 × ℕ → LV (gd S cat N) S.a S.r →L[ℂ] LV (gd S cat N) S.a S.r} (hPr : ∀ s, AtC S cat H.hr N h m (sl s) (Pr s))
    {X Z : Bool → LV (gd S cat N) S.a S.r} (hX : ∀ s, UGl S cat H.hr N h m (X s) = S.z (wd h m) (sl s))
    (hZ : ∀ s, UGl S cat H.hr N h m (Z s) = (S.loc (wd h m) (cat (wd h m))).zf lf G (sl s)) :
    ‖fm (cr S.r (wd h m)) (S.W (wd h m)) (e false) (ph Y) fb (ph (Z false)) (ph (Z true)) -
      ((lsg lf (sl false)).map fun q => ((lsg lf (sl true)).map fun q' => q.1 * q'.1 *
        (mnT S.P (prM (hdat_grow (hcat := hcat) H hU.hH.inherit) N (slb b)) (cr S.r (wd h m)) (S.W (wd h m)) (e false) G
          (runS (srk S.L) (lnn lf sl) q.2 q'.2 []).1 h Y fb (X false) (X true) +
            ((runS (srk S.L) (lnn lf sl) q.2 q'.2 []).2.map fun x => ∑ o : Fin 5, ofc S.P o *
              nbT S.P (prM (hdat_grow (hcat := hcat) H hU.hH.inherit) N (slb b)) (Pr x.s) (Pr (!x.s)) (cr S.r (wd h m)) (S.W (wd h m)) (e x.s) G x o h
                Y fb (X x.s) (X (!x.s))).sum)).sum).sum‖ ≤
      2 ^ (Dat.lw lf () (sl false)).length * (2 ^ (Dat.lw lf () (sl true)).length * ((lnn lf sl : ℕ) *
        (((S.P : ℝ) + 1) ^ 2 * ((8 * τ + 4 * (√(Dn * nn (S.L + 4)) * √(Dn * nh 1) * τ₂)) * (‖ys (wd h m) b‖ *
          ‖cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)‖ * (‖S.z (wd h m) (sl false)‖ * ‖S.z (wd h m) (sl true)‖)))))) := by
  have hc : ∀ b' u, hcat u <+: hcat (b' :: u) := hU.hH.inherit
  have hrk := hcat_rank hU.hH
  have hW := (hU.hS true).ker (wd h m) hU.hw
  obtain ⟨Gf, hGf, h1⟩ := leaf_69 hU (cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb))
  -- the form with the whole outputs
  have k1 : Gf false (ys (wd h m) b) ((S.loc (wd h m) (cat (wd h m))).zf lf G (sl false)) ((S.loc (wd h m) (cat (wd h m))).zf lf G (sl true)) =
      fm (cr S.r (wd h m)) (S.W (wd h m)) (e false) (ph Y) fb (ph (Z false)) (ph (Z true)) := by
    rw [← hY, ← hZ false, ← hZ true]
    exact g_glob (s := false) H.hr hm hW hfb hGf (he false).1 (he false).2.1 (he false).2.2.1 (he false).2.2.2 Y (Z false) (Z true)
  -- the main terms
  have k2 : ∀ u : List (Tg Unit), Gf false ((S.trf (wd h m) (cat (wd h m)) (hcat (wd h m)) v₀ (ys (wd h m) b) (slb b) sl Gf).hy (u.map (sbt G)))
      (S.z (wd h m) (sl false)) (S.z (wd h m) (sl true)) =
        mnT S.P (prM (hdat_grow (hcat := hcat) H hU.hH.inherit) N (slb b)) (cr S.r (wd h m)) (S.W (wd h m)) (e false) G u h Y fb (X false) (X true) := by
    intro u
    have a1 := hsT_help (v₀ := v₀) (sa := slb b) (sl := sl) (Gf := Gf) H hc hrk hN hm (u.map (sbt G)) hY
    rw [← a1, ← hX false, ← hX true]
    exact g_glob (s := false) H.hr hm hW hfb hGf (he false).1 (he false).2.1 (he false).2.2.1 (he false).2.2.2 _ (X false) (X true)
  -- the steps
  have k3 : ∀ x : Stp (Tg Unit), nearS (S.trf (wd h m) (cat (wd h m)) (hcat (wd h m)) v₀ (ys (wd h m) b) (slb b) sl Gf) (sbt G) x =
      ∑ o : Fin 5, ofc S.P o * nbT S.P (prM (hdat_grow (hcat := hcat) H hU.hH.inherit) N (slb b)) (Pr x.s) (Pr (!x.s)) (cr S.r (wd h m))
        (S.W (wd h m)) (e x.s) G x o h Y fb (X x.s) (X (!x.s)) := fun x =>
    near_glob (s := x.s) H hc hrk hN hm hW hfb hGf (he x.s).1 (he x.s).2.1 (he x.s).2.2.1 (he x.s).2.2.2 hY (hPr x.s) (hPr (!x.s)) (hX x.s)
      (hX (!x.s)) (sbt G x.t) (x.w.map (sbt G)) (x.u.map (sbt G)) (x.h.map (sbt G))
  rw [k1] at h1
  refine le_trans (le_of_eq (congrArg norm (congrArg₂ (fun a b : ℂ => a - b) rfl (congrArg List.sum (List.map_congr_left fun q _ => ?_))))) h1
  refine congrArg List.sum (List.map_congr_left fun q' _ => ?_)
  refine congrArg (fun z : ℂ => q.1 * q'.1 * z) ?_
  refine congrArg₂ (fun a b : ℂ => a + b) (k2 _).symm (congrArg List.sum (List.map_congr_left fun x _ => (k3 x).symm))

/-- **The argument (14) of the slot `i₀` is the vector of the history of the leaf** under the ball filter, applied to the basic argument. -/
theorem zf_out (H : Grow S cat B₀) (hN : h ≤ N) (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (i₀ : Fin 4) {𝒜 : Type*} [Fintype 𝒜] {θ : 𝒜 → ℂ} {pk : 𝒜 → List ℕ}
    (h1 : ∀ a, (pk a).length = (lf.wd i₀).length + 1 ∧ ∀ p ∈ pk a, p < S.P)
    (h3 : ∀ (Pr : Catalog.Fil 𝒱 → Vec (κ ⊕ ℕ) →L[ℂ] Vec (κ ⊕ ℕ)) (w' : List ((ℕ → Catalog.Fil 𝒱) × Bool)), w'.length = (lf.wd i₀).length + 1 →
      ∀ x : Vec (κ ⊕ ℕ), Catalog.smw Pr S.P w' x = ∑ a, θ a • Catalog.act Pr (zw w' (pk a)) x) {F : LV (gd S cat N) S.a S.r}
    (hF : UGl S cat H.hr N h m F = S.z (wd h m) i₀) :
    UGl S cat H.hr N h m (Modes.Zfr (hG H N) θ (fun a => bmG S cat N lf i₀ (pk a)) (fun a => mkG S cat N lf i₀ (pk a))
      (fun _ => uu 0 (twd 𝒢 lf i₀)) F G h) = (S.loc (wd h m) (cat (wd h m))).zf lf G i₀ :=
  zf_glob H hN hm lf i₀ h1 h3 G F hF

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# The helper closure for the sides of a leaf, and the conditions of a use

"We perform the closure of Lemma 6.7 a second time, now for the side states": the bases of the helper catalogue are the physical sides of all current groups in
the four slots.

* `TreeP.clos` — Lemma 6.4 (2) for the ball masks of a segment; `dat_tri` — the triangle inequality of the graph distance;
* `hnm_card`, **`bud3`** — the number of the helper histories, and the budget for the second closure;
* `cls_cell` — functions which agree on a cell have the same class there;
* `ysA` — the side state of a current group and a slot at a cell; `ysA_fre`, `ysA_at`, **`UH_ysA`** — a vector function on the root without private
  coordinates, whose physical coordinate is the side on the cell, has the side state as its vector;
* **`side_use`** — the second closure can be performed with a quasi-polynomial count which does not depend on `Kx`; for every active cell, current group,
  leaf and choice of two sides and two basic cleared slots all conditions `Dat.Use` of Lemma 6.9 hold.
-/

namespace TrilinearHilbert.Manuscript.Sec6

open Finset
open Mask (GroupData InMask)
open TagGraph (TagT dist_axioms)

variable {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}

open Classical in
/-- **Lemma 6.4 (2) for the ball masks at a cell without failure.** -/
theorem TreeP.clos (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2)) {w : List Bool} (hw : ¬ T.Bad x y w) {G : ℕ × GroupData}
    (hG : G ∈ (T.vl w).toFinset.image fun v => (T.col x y w v, T.gp x y w v)) {h : ℝ} (h1 : 1 ≤ h) (h2 : h + 1 ≤ T.Hm) {a v : TagT}
    (ha : a ∈ T.Bm x y w G h) (hv : v ∈ T.vl w) (hd : TagGraph.dist T.len T.dmax T.Hed T.Kd (T.s₀ + w.length) v a ≤ 1) :
    v ∈ T.Bm x y w G (h + 1) := by
  obtain ⟨v₁, hv₁, e₁⟩ := mem_image.1 hG
  refine ⟨hv, Catalog.clos_of_path (T.Q x y w) (T.s₀ + w.length) (V := {v | v ∈ T.vl w}) (T.idx w)
    (fun v hv => (T.av_spec (x := x) (y := y) hv).2.2) (T.gp x y w) (T.col x y w) (G := G) ⟨v₁, List.mem_toFinset.1 hv₁, e₁.symm⟩
    (fun v hv => T.central hsize hw hv) h1 h2 ha.2 hv ?_⟩
  show (T.Q x y w).d (T.s₀ + w.length) ((T.Q x y w).tag (T.idx w v)) ((T.Q x y w).tag (T.idx w a)) ≤ 1
  rw [T.tag_idx (x := x) (y := y) hv, T.tag_idx (x := x) (y := y) ha.1]
  exact hd

end TrilinearHilbert.Manuscript.Sec6

namespace TrilinearHilbert.Manuscript.Catalog

open Finset Quasi

/-- The number of the names of the helper histories. -/
theorem hnm_card (m L P Nv : ℕ) : Fintype.card (HNm m L P Nv (Fin Nv × Fin 4)) =
    Nv * 4 * ((L * P + Nv * (4 * P) + 1) ^ m * (L * P + Nv * (4 * P))) := by
  show Fintype.card ((Fin Nv × Fin 4) × (Fin m → Option ((Fin L × Fin P) ⊕ (Fin Nv × Fin 4 × Fin P))) ×
    ((Fin L × Fin P) ⊕ (Fin Nv × Fin 4 × Fin P))) = _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]

/-- **The budget for the second closure.** -/
theorem bud3 (K₀ Kn : ℕ) : ∃ K₁ : ℕ, ∀ {x Dn n₀ Z₀ τ y : ℝ} {L P Hh M Nv : ℕ}, Budget K₀ x L P Hh M Nv Dn n₀ Z₀ → 0 < Dn → 0 < τ →
    1 / τ ≤ qp Kn x → 1 ≤ y → y ≤ qp Kn x →
      Sizes K₁ x Dn τ y Hh M 1 (2 * (Nat.clog 2 L + 1)) (Fintype.card (HNm (2 * (Nat.clog 2 L + 1)) L P Nv (Fin Nv × Fin 4))) := by
  obtain ⟨eT, heT⟩ : ∃ eT : ℕ, eT = 2 + (K₀ + K₀) + (K₀ + (4 + K₀)) := ⟨_, rfl⟩
  obtain ⟨eB, heB⟩ : ∃ eB : ℕ, eB = 2 + eT + 1 := ⟨_, rfl⟩
  obtain ⟨Km, hKm⟩ : ∃ Km : ℕ, Km = 2 * K₀ + 2 := ⟨_, rfl⟩
  obtain ⟨eW, heW⟩ : ∃ eW : ℕ, eW = Km * eB + (Km + eB) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, K₁ = K₀ + Kn + Km + 1 + (K₀ + 4 + (eW + eT)) := ⟨_, rfl⟩
  refine ⟨K₁, ?_⟩
  intro x Dn n₀ Z₀ τ y L P Hh M Nv hB hD hτ hτq hy hyq
  have hx := hB.hx
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hV0 : (0 : ℝ) ≤ Nv := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have h4P : (0 : ℝ) ≤ 4 * P := by linarith
  have b4 : (4 : ℝ) ≤ qp 4 x := by exact_mod_cast nat_le_qp 4 hx
  have b1 : (1 : ℝ) ≤ qp 1 x := one_le_qp 1 hx
  -- the length of the helper words
  have hm : ((2 * (Nat.clog 2 L + 1) : ℕ) : ℝ) ≤ Km * (1 + x) ^ Km := by
    have h1 : Nat.clog 2 L ≤ L := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := L)).le
    have h2 : ((Nat.clog 2 L : ℕ) : ℝ) ≤ K₀ * (1 + x) ^ K₀ := le_trans (by exact_mod_cast h1) hB.bL
    have h3 : (1 : ℝ) ≤ (1 + x) ^ K₀ := one_le_pow₀ (by linarith)
    have h4 : ((2 * (Nat.clog 2 L + 1) : ℕ) : ℝ) ≤ ((2 * K₀ + 2 : ℕ) : ℝ) * (1 + x) ^ K₀ :=
      calc ((2 * (Nat.clog 2 L + 1) : ℕ) : ℝ) = 2 * (((Nat.clog 2 L : ℕ) : ℝ) + 1) := by
            push_cast
            first
              | done
              | ring
        _ ≤ 2 * ((K₀ : ℝ) * (1 + x) ^ K₀ + (1 + x) ^ K₀) := by linarith
        _ = ((2 * K₀ + 2 : ℕ) : ℝ) * (1 + x) ^ K₀ := by
            push_cast
            ring
    refine h4.trans ?_
    rw [← hKm]
    exact exponent_mono le_rfl (by omega) hx
  -- the number of the names
  have hT0 : (0 : ℝ) ≤ (L : ℝ) * P + Nv * (4 * P) := add_nonneg (mul_nonneg hL0 hP0) (mul_nonneg hV0 h4P)
  have hT : (L : ℝ) * P + Nv * (4 * P) ≤ qp eT x := by
    rw [heT]
    exact add_le_qp hx (mul_le_qp hx hB.bL' hP0 hB.bP) (mul_le_qp hx hB.bV h4P (mul_le_qp hx b4 hP0 hB.bP))
  have hT1 : (0 : ℝ) ≤ (L : ℝ) * P + Nv * (4 * P) + 1 := by linarith
  have hbase : (L : ℝ) * P + Nv * (4 * P) + 1 ≤ qp eB x := by
    rw [heB]
    exact add_le_qp hx hT b1
  have hpow : ((L : ℝ) * P + Nv * (4 * P) + 1) ^ (2 * (Nat.clog 2 L + 1)) ≤ qp eW x := by
    rw [heW]
    exact pow_le_qp' hx hT1 hbase hm
  have hN : (Nv : ℝ) * 4 * (((L : ℝ) * P + Nv * (4 * P) + 1) ^ (2 * (Nat.clog 2 L + 1)) * ((L : ℝ) * P + Nv * (4 * P))) ≤
      qp (K₀ + 4 + (eW + eT)) x :=
    mul_le_qp hx (mul_le_qp hx hB.bV (by norm_num) b4) (mul_nonneg (pow_nonneg hT1 _) hT0) (mul_le_qp hx hpow hT0 hT)
  have hcard : ((Fintype.card (HNm (2 * (Nat.clog 2 L + 1)) L P Nv (Fin Nv × Fin 4)) : ℕ) : ℝ) =
      (Nv : ℝ) * 4 * (((L : ℝ) * P + Nv * (4 * P) + 1) ^ (2 * (Nat.clog 2 L + 1)) * ((L : ℝ) * P + Nv * (4 * P))) := by
    rw [hnm_card]
    push_cast
    first
      | done
      | ring
  exact
    { hx := hx
      hD := hD
      hτ := hτ
      hn := hy
      hM := hB.hM
      bH := hB.bH.trans (qp_mono (by omega) hx)
      bM := hB.bM.trans (qp_mono (by omega) hx)
      bN := by
        rw [hcard]
        exact hN.trans (qp_mono (by omega) hx)
      bD := hB.bD.trans (qp_mono (by omega) hx)
      bτ := hτq.trans (qp_mono (by omega) hx)
      bn := hyq.trans (qp_mono (by omega) hx)
      bm := hm.trans (exponent_mono (by omega) (by omega) hx)
      bΛ := by
        have h1 : ((1 : ℕ) : ℝ) * (1 + x) ^ 0 ≤ K₁ * (1 + x) ^ K₁ := exponent_mono (by omega) (Nat.zero_le _) hx
        rwa [pow_zero, mul_one] at h1 }

end TrilinearHilbert.Manuscript.Catalog

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro wd wd_length lIdx lIdx_wd cooL)
open Catalog (Vec Fre crd sgl sgl_ne Dat Lab Leaf Budget srch helper_closed bud3)
open LocalFit (ca cr cr_pos cls CC)
open VonNeumann (nrm)
open Decomposition (ν0)
open TagGraph (TagT dist_axioms)
open Separate (IsRes)
open Mask (GroupData)
open Sec6 (BCol Ky Vy Vx TreeP)
open Near (ph)
open Quasi (qp)
open scoped Classical

noncomputable section

/-! ### The side states -/

/-- **Functions which agree on a cell have the same class there.** -/
theorem cls_cell {a r : ℝ} (hr : 0 < r) (u : List Bool) {f h : ℝ → ℂ} (e : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ CC a r u → f y = h y) :
    cls (nrm (ca a r u) (cr r u) f) = cls (nrm (ca a r u) (cr r u) h) := by
  have hp := cr_pos hr u
  refine cls_ext ?_
  have h1 := ae_resc hp.ne' (ca a r u) (p := fun y => y ∈ CC a r u → f y = h y) e
  have h2 : ∀ᵐ t ∂ν0, t ∈ Set.Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  filter_upwards [h1, h2] with t k1 k2
  refine k1 ⟨?_, ?_⟩
  · have := mul_nonneg hp.le k2.1
    linarith
  · have := mul_lt_mul_of_pos_left k2.2 hp
    linarith

variable {κ 𝒱 𝒢 𝒢' : Type*} {tg : 𝒱 → TagT}

/-- **The side states.**  `ge w` enumerates the current groups at the cell `w`; `𝒢'` are the refined groups, `g0` their current groups, `A` their active
cells; `Sv j G h` is the physical side of the refined group `G` in the slot `j` at the depth `h`. -/
def ysA (κ : Type*) (a r : ℝ) {Nv : ℕ} (ge : List Bool → Fin Nv → 𝒢) (g0 : 𝒢' → 𝒢) (A : 𝒢' → ℕ → ℤ → Prop) (Sv : Fin 4 → 𝒢' → ℕ → ℝ → ℂ)
    (w : List Bool) (b : Fin Nv × Fin 4) : Vec ((κ ⊕ ℕ) ⊕ ℕ) :=
  if h : ∃ G, g0 G = ge w b.1 ∧ A G w.length (lIdx w) then sgl none (cls (nrm (ca a r w) (cr r w) (Sv b.2 h.choose w.length))) else 0

variable {a r : ℝ} {Nv : ℕ} {ge : List Bool → Fin Nv → 𝒢} {g0 : 𝒢' → 𝒢} {A : 𝒢' → ℕ → ℤ → Prop} {Sv : Fin 4 → 𝒢' → ℕ → ℝ → ℂ}

theorem ysA_fre (w : List Bool) (b : Fin Nv × Fin 4) : ysA κ a r ge g0 A Sv w b ∈ Fre (κ ⊕ ℕ) 0 := by
  unfold ysA
  split_ifs
  · exact Catalog.mem_fre.2 fun _ _ => sgl_ne (Option.some_ne_none _) _
  · exact Submodule.zero_mem _

/-- The side state of a refined group at one of its active cells. -/
theorem ysA_at (hu : ∀ G G' h m, A G h m → A G' h m → g0 G = g0 G' → G = G') {G : 𝒢'} {h : ℕ} {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h))
    (hA : A G h m) {k : Fin Nv} (hk : ge (wd h m) k = g0 G) (j : Fin 4) :
    ysA κ a r ge g0 A Sv (wd h m) (k, j) = sgl none (cls (nrm (ca a r (wd h m)) (cr r (wd h m)) (Sv j G h))) := by
  obtain ⟨m1, m2⟩ := Finset.mem_Ico.1 hm
  have e1 := wd_length h m
  have e2 := lIdx_wd h m1 m2
  have hex : ∃ G', g0 G' = ge (wd h m) (k, j).1 ∧ A G' (wd h m).length (lIdx (wd h m)) := by
    refine ⟨G, hk.symm, ?_⟩
    rw [e1, e2]
    exact hA
  have h1 : ysA κ a r ge g0 A Sv (wd h m) (k, j) =
      sgl none (cls (nrm (ca a r (wd h m)) (cr r (wd h m)) (Sv (k, j).2 hex.choose (wd h m).length))) := dif_pos hex
  obtain ⟨h2, h3⟩ := hex.choose_spec
  have key : ∀ G', A G' (wd h m).length (lIdx (wd h m)) → A G' h m := fun G' hh => by rwa [e1, e2] at hh
  have h3 := key _ h3
  have h4 : hex.choose = G := hu _ _ h m h3 hA (h2.trans hk)
  rw [h1, h4, e1]

variable {S : Dat κ 𝒱 𝒢} {cat hcat : List Bool → List (Lab tg)}

/-- **The vector of a side** on the root is its side state. -/
theorem UH_ysA (hr : 0 < S.r) (N : ℕ) (hu : ∀ G G' h m, A G h m → A G' h m → g0 G = g0 G' → G = G') {G : 𝒢'} {h : ℕ} {m : ℤ}
    (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (hA : A G h m) {k : Fin Nv} (hk : ge (wd h m) k = g0 G) (j : Fin 4)
    {F : LV (gd (hdat S cat) hcat N) S.a S.r} (hF : ∀ i : Fin (gd (hdat S cat) hcat N), ∀ᵐ y ∂(volume : Measure ℝ), cooL S.a S.r _ i.succ F y = 0)
    (e : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ CC S.a S.r (wd h m) → ph F y = Sv j G h y) :
    UHl S cat hcat hr N h m F = ysA κ S.a S.r ge g0 A Sv (wd h m) (k, j) := by
  rw [UH_side hr N hm hF, ysA_at hu hm hA hk j, cls_cell hr (wd h m) e]

/-! ### The conditions of a use -/

/-- **The helper closure and the conditions of Lemma 6.9.**  The exponent `Kh` depends only on the exponents `K₀` of the basic budgets and `Kn` of the main
closure, and on the constant of the kernels. -/
theorem side_use (D₀ : ℝ) (K₀ Kn : ℕ) : ∃ Kh : ℕ, ∀ {H : ℕ} {Z : ℝ} {B : BCol 5 H Z} {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ} {a r : ℝ}
    {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Vec (Ky 5 H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ} {u₁ : Fin 4} {M Nv : ℕ}
    {Dn n₀ Z₀ Hm X : ℝ}, (∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2)) → (∀ w ∈ Act, ¬ T.Bad x y w) → Hm ≤ T.Hm →
    (BCol.dat B T x y a r W z Act P).Ok Subtype.val u₁ 5 (3 * H) M Nv D₀ Dn n₀ Z₀ Hm → Budget K₀ X (T.d ^ 30) P (3 * H) M Nv Dn n₀ Z₀ →
    ∀ {nn : ℕ → ℝ} {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))} {τ₂ : ℝ}, 0 ≤ τ₂ → 1 ≤ nn (T.d ^ 30 + 4) →
    (BCol.dat B T x y a r W z Act P).Mcl Subtype.val 5 (3 * H) Nv D₀ Dn n₀ X Kn nn cat τ₂ →
    ∀ (v₀ : Vy (3 * H)) {𝒢' : Type} (g0 : 𝒢' → ℕ × GroupData) (A : 𝒢' → ℕ → ℤ → Prop) (Sv : Fin 4 → 𝒢' → ℕ → ℝ → ℂ),
    ∃ (nh : ℕ → ℝ) (hcat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))) (ge : List Bool → Fin Nv → ℕ × GroupData) (Ht : ℕ) (τ : ℝ),
      (∀ b u, hcat u <+: hcat (b :: u)) ∧ nh 1 ≤ qp Kh X ∧ 0 < τ ∧ τ ≤ Real.exp (-X) ∧
      (∀ w ∈ Act, ∀ Γ ∈ (BCol.dat B T x y a r W z Act P).gr w, ∃ i, ge w i = Γ) ∧
      ∀ {u₀ : Fin 4} {w : List Bool} {lf : Leaf} {Γ : ℕ × GroupData} (k : Fin Nv) {j sb : Fin 4} {sl : Bool → Fin 4},
        (∀ s, (BCol.dat B T x y a r W z Act P).Ok Subtype.val (sl s) 5 (3 * H) M Nv D₀ Dn n₀ Z₀ Hm) → w ∈ Act →
        lf ∈ srch (Nat.clog 2 (T.d ^ 30)) 1 (T.d ^ 30) u₀ none (fun _ => []) → Γ ∈ (BCol.dat B T x y a r W z Act P).gr w → j ≠ sb → (∀ s, sl s ≠ j) →
        (∀ s, sl s ≠ sb) → sl false ≠ sl true →
        (BCol.dat B T x y a r W z Act P).Use Subtype.val 5 (3 * H) M Nv (Nat.clog 2 (T.d ^ 30)) Ht (2 * (Nat.clog 2 (T.d ^ 30) + 1)) D₀ Dn n₀ Z₀ Hm τ τ₂
          ge nn nh cat hcat v₀ (fun b : Fin Nv × Fin 4 => b.2) (ysA (Ky 5 H Z) a r ge g0 A Sv) u₀ w lf Γ (k, j) sl sb := by
  obtain ⟨K₁, h3⟩ := bud3 K₀ Kn
  obtain ⟨Kh, hcl⟩ := helper_closed (g := 5) le_rfl D₀ K₁
  refine ⟨Kh, ?_⟩
  intro H Z B T b Dm x y a r W z Act P u₁ M Nv Dn n₀ Z₀ Hm X hsize hbad hHm hOk hB nn cat τ₂ hτ₂ hn1 hM v₀ 𝒢' g0 A Sv
  obtain ⟨τ, ge, Ht, m1, m2, m3, m4, m5, m6, m7, m8⟩ := hM
  -- the base set is not empty
  by_cases hNv : Nv = 0
  · -- there are no current groups
    refine ⟨fun _ => 0, fun _ => [], ge, Ht, τ, fun _ _ => List.prefix_refl _, (Quasi.qp_pos Kh X).le, m1, m2, m5, ?_⟩
    intro u₀ w lf Γ k
    subst hNv
    exact k.elim0
  haveI : Nonempty (Fin Nv × Fin 4) := ⟨(⟨0, Nat.pos_of_ne_zero hNv⟩, 0)⟩
  have hres : ∀ w, ∀ c ∈ cat w, IsRes c.res := fun w c hc => (m6.label w c hc).1
  obtain ⟨nh, hcat, q1, q2⟩ := hcl (B := Fin Nv × Fin 4) (BCol.dat B T x y a r W z Act P) hOk hres v₀ ge (fun b : Fin Nv × Fin 4 => b.2)
    (ys := ysA (Ky 5 H Z) a r ge g0 A Sv) (fun w b => ysA_fre w b) (h3 hB hOk.dn_pos m1 m3 hn1 m4)
  refine ⟨nh, hcat, ge, Ht, τ, q1.inherit, q2, m1, m2, m5, ?_⟩
  intro u₀ w lf Γ k j sb sl k1 k2 k3 k4 k5 k6 k7 k8
  exact
    { hg := le_rfl
      hS := k1
      hn₀ := hB.hn
      hge := m5
      hC := m6
      hH := q1
      hτ := m1.le
      hτ₂ := hτ₂
      hHt := m7
      hM := m8
      hw := k2
      hn := Nat.le_pow_clog (by norm_num) (T.d ^ 30)
      hm := le_rfl
      hlf := k3
      hG := k4
      dab := k5
      dsa := k6
      dsb := k7
      dft := k8
      tri := fun v v' v'' => (dist_axioms T.len T.hlen T.dmax T.Hed T.Kd).2.2.2.1 (T.s₀ + w.length) v.1 v'.1 v''.1
      clos := fun h h1 h2 a' ha v hv hd => Sec6.TreeP.clos hsize (hbad w k2) k4 h1 (h2.trans hHm) ha hv hd }

end

end TrilinearHilbert.Manuscript.Sec7
