/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section05.Corollary5_2
import TrilinearHilbert.Section05.Lemma5_3_Telescope

/-!
# Lemma 5.3 (pp. 32-33): delayed predictor replacement, estimate (7)

## Contents

1. Lemma 5.3 (pp. 32-33): conditional expectations on a dyadic grid, and one error row
2. Lemma 5.3 (p. 33): the part of the kernel with a quadratic phase
3. Lemma 5.3 (pp. 32-33): delayed predictor replacement, estimate (7)
4. Lemma 5.3 (p. 32): the concrete column spaces
5. Lemma 5.3 (p. 32): replacement in both positions
-/

/-!
# Lemma 5.3 (pp. 32-33): conditional expectations on a dyadic grid, and one error row

The grid of depth `h` has the points `l + j w / 2^h`.  The conditional expectation `EE l w h` is the
orthogonal projection of `L²(ℝ)` on (the closure of) the functions constant on the cells of depth `h`.

* `grid_nested` — these projections are nested, in the sense of `Section05/Lemma5_3_Telescope.lean`;
* `EE_cut` — they commute with the restriction to a cell of smaller depth;
* `Bm` — a bump on a cell: supported in it, with Lipschitz constant `A / r`;
* `EE_near`, `EE_mean` — `‖ω - E_h ω‖ ≤ A 2^{-(h-n)} √r` for a bump on a cell of depth `n`, and `E_n ω = 0`
  when `∫ ω = 0`;
* **`row_bound`**, **`row_bound_mean`** — the residual moment `∫ D_H ω` in terms of the localized
  increments, from the telescoping representation.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset SquareFunction

noncomputable section

/-- `L²(ℝ)`. -/
abbrev V2 : Type := Lp ℂ 2 (volume : Measure ℝ)

/-! ### The grid -/

/-- The step of the grid of depth `h`. -/
def gs (w : ℝ) (h : ℕ) : ℝ := w / 2 ^ h

/-- The index of the cell of `x`. -/
def gi (l w : ℝ) (h : ℕ) (x : ℝ) : ℤ := ⌊(x - l) / gs w h⌋

theorem gs_pos {w : ℝ} (hw : 0 < w) (h : ℕ) : 0 < gs w h := by
  unfold gs
  positivity

theorem gs_succ (w : ℝ) (h : ℕ) : gs w h = 2 * gs w (h + 1) := by
  unfold gs
  have h0 : (2 : ℝ) ^ h ≠ 0 := pow_ne_zero h two_ne_zero
  rw [pow_succ]
  first
    | (field_simp; done)
    | (field_simp; ring)

theorem gi_measurable (l w : ℝ) (h : ℕ) : Measurable (gi l w h) :=
  Int.measurable_floor.comp ((measurable_id.sub_const l).div_const (gs w h))

theorem gi_iff {l w : ℝ} (hw : 0 < w) (h : ℕ) (x : ℝ) (j : ℤ) :
    gi l w h x = j ↔ x ∈ Set.Ico (l + j * gs w h) (l + j * gs w h + gs w h) := by
  have hp := gs_pos hw h
  unfold gi
  rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem gi_half {l w : ℝ} (hw : 0 < w) (h : ℕ) (x : ℝ) : gi l w h x = gi l w (h + 1) x / 2 := by
  have hp := gs_pos hw (h + 1)
  set m := gi l w (h + 1) x with hm
  have h1 := (gi_iff hw (h + 1) x m).1 hm.symm
  rw [gi_iff hw h x, gs_succ w h]
  have h2 : 2 * (m / 2) ≤ m := by omega
  have h3 : m ≤ 2 * (m / 2) + 1 := by omega
  have h2' : 2 * ((m / 2 : ℤ) : ℝ) ≤ m := by exact_mod_cast h2
  have h3' : (m : ℝ) ≤ 2 * ((m / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h3
  have h4 := mul_le_mul_of_nonneg_right h2' hp.le
  have h5 := mul_le_mul_of_nonneg_right h3' hp.le
  constructor
  · linarith [h1.1]
  · linarith [h1.2]

/-- The coarse index is a function of the fine one. -/
theorem gi_dep {l w : ℝ} (hw : 0 < w) {n h : ℕ} (hn : n ≤ h) :
    ∃ ρ : ℤ → ℤ, ∀ x, gi l w n x = ρ (gi l w h x) := by
  induction h, hn using Nat.le_induction with
  | base => exact ⟨id, fun _ => rfl⟩
  | succ h _ ih =>
    obtain ⟨ρ, hρ⟩ := ih
    exact ⟨fun m => ρ (m / 2), fun x => by rw [hρ x, gi_half hw h x]⟩

/-! ### Conditional expectations -/

/-- Functions constant on the cells of depth `h`. -/
def Uo (l w : ℝ) (h : ℕ) : Submodule ℂ V2 where
  carrier := {f | ∃ φ : ℤ → ℂ, ∀ᵐ x ∂(volume : Measure ℝ), f x = φ (gi l w h x)}
  zero_mem' := ⟨fun _ => 0, by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
    rw [hx]
    rfl⟩
  add_mem' := by
    rintro f g ⟨φ, hf⟩ ⟨φ', hg⟩
    refine ⟨fun m => φ m + φ' m, ?_⟩
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]
  smul_mem' := by
    rintro c f ⟨φ, hf⟩
    refine ⟨fun m => c * φ m, ?_⟩
    filter_upwards [hf, Lp.coeFn_smul c f] with x h1 h2
    rw [h2, Pi.smul_apply, h1, smul_eq_mul]

/-- The closed subspace of depth `h`. -/
def Uc (l w : ℝ) (h : ℕ) : Submodule ℂ V2 := (Uo l w h).topologicalClosure

instance (l w : ℝ) (h : ℕ) : CompleteSpace (Uc l w h) :=
  inferInstanceAs (CompleteSpace (Uo l w h).topologicalClosure)

/-- **The conditional expectation** on the cells of depth `h`. -/
def EE (l w : ℝ) (h : ℕ) : V2 →L[ℂ] V2 := (Uc l w h).starProjection

theorem Uc_mono {l w : ℝ} (hw : 0 < w) (h : ℕ) : Uc l w h ≤ Uc l w (h + 1) := by
  refine Submodule.topologicalClosure_mono ?_
  rintro f ⟨φ, hf⟩
  refine ⟨fun m => φ (m / 2), ?_⟩
  filter_upwards [hf] with x hx
  rw [hx, gi_half hw h x]

theorem EE_mem (l w : ℝ) (h : ℕ) (x : V2) : EE l w h x ∈ Uc l w h :=
  Submodule.starProjection_apply_mem (Uc l w h) x

theorem EE_self {l w : ℝ} {h : ℕ} {x : V2} (hx : x ∈ Uc l w h) : EE l w h x = x :=
  Submodule.starProjection_eq_self_iff.2 hx

theorem EE_symm (l w : ℝ) (h : ℕ) (x y : V2) : inner ℂ (EE l w h x) y = inner ℂ x (EE l w h y) :=
  Submodule.inner_starProjection_left_eq_right (Uc l w h) x y

theorem EE_eq {l w : ℝ} {h : ℕ} {u v : V2} (hv : v ∈ Uc l w h)
    (ho : ∀ y ∈ Uc l w h, inner ℂ (u - v) y = 0) : EE l w h u = v :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv ho

/-- **The expectations are nested.** -/
theorem grid_nested {l w : ℝ} (hw : 0 < w) : Predictor.Nested fun h => (EE l w h : V2 →ₗ[ℂ] V2) where
  symm := fun h x y => EE_symm l w h x y
  idem := fun h x => EE_self (EE_mem l w h x)
  down := fun h x => by
    show EE l w h (EE l w (h + 1) x) = EE l w h x
    refine (EE_eq (EE_mem l w h x) fun y hy => ?_)
    have h1 : inner ℂ (EE l w (h + 1) x) y = inner ℂ x y := by
      rw [EE_symm, EE_self (Uc_mono hw h hy)]
    have h2 : inner ℂ (EE l w h x) y = inner ℂ x y := by rw [EE_symm, EE_self hy]
    rw [inner_sub_left, h1, h2, sub_self]
  up := fun h x => EE_self (Uc_mono hw h (EE_mem l w h x))

/-! ### Restriction to a cell -/

/-- The indicator of a cell as a multiplier. -/
theorem cell_mult (a r : ℝ) : Mult ((Cl a r).indicator fun _ => (1 : ℂ)) where
  meas := measurable_const.indicator measurableSet_Ioo
  le_one := fun y => by
    by_cases h : y ∈ Cl a r
    · rw [Set.indicator_of_mem h, norm_one]
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact zero_le_one

/-- Restriction to a cell. -/
def Xc (a r : ℝ) : V2 →L[ℂ] V2 := mulL (cell_mult a r)

theorem Xc_ae (a r : ℝ) (f : V2) : ∀ᵐ y ∂(volume : Measure ℝ), Xc a r f y = (Cl a r).indicator (fun y => f y) y := by
  filter_upwards [mulL_ae (cell_mult a r) f] with y hy
  refine hy.trans ?_
  by_cases h : y ∈ Cl a r
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]

theorem Xc_symm (a r : ℝ) (f g : V2) : inner ℂ (Xc a r f) g = inner ℂ f (Xc a r g) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Xc_ae a r f, Xc_ae a r g] with y h1 h2
  rw [h1, h2]
  by_cases h : y ∈ Cl a r
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, inner_zero_left, inner_zero_right]

theorem Xc_norm (a r : ℝ) (f : V2) : ‖Xc a r f‖ = En (Cl a r) fun y => f y := by
  have h1 : ‖Xc a r f‖ ^ 2 = ∫ y in Cl a r, ‖f y‖ ^ 2 := by
    rw [L2_norm_sq_integral, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Xc_ae a r f] with y hy
    show ‖Xc a r f y‖ ^ 2 = (Cl a r).indicator (fun y => ‖f y‖ ^ 2) y
    rw [hy]
    by_cases h : y ∈ Cl a r
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero, zero_pow two_ne_zero]
  unfold En
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

/-- The left end is negligible. -/
theorem ae_ne_pt (a : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
  rw [ae_iff]
  have e : {x : ℝ | ¬ x ≠ a} = {a} := by
    ext x
    show ¬ x ≠ a ↔ x = a
    exact not_not
  rw [e]
  exact Real.volume_singleton

theorem mem_cl_iff {l w : ℝ} (hw : 0 < w) (n : ℕ) (j : ℤ) {x : ℝ} (hx : x ≠ l + j * gs w n) :
    x ∈ Cl (l + j * gs w n) (gs w n) ↔ gi l w n x = j := by
  rw [gi_iff hw]
  constructor
  · intro h
    exact ⟨h.1.le, h.2⟩
  · intro h
    exact ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩

/-- **Expectations commute with the restriction to a coarser cell.** -/
theorem EE_cut {l w : ℝ} (hw : 0 < w) {n h : ℕ} (hn : n ≤ h) (j : ℤ) (f : V2) :
    EE l w h (Xc (l + j * gs w n) (gs w n) f) = Xc (l + j * gs w n) (gs w n) (EE l w h f) := by
  set a := l + j * gs w n with ha
  set r := gs w n with hr
  have hmap : ∀ u ∈ Uc l w h, Xc a r u ∈ Uc l w h := by
    intro u hu
    refine map_mem_closure (Xc a r).continuous hu ?_
    rintro v ⟨φ, hv⟩
    obtain ⟨ρ, hρ⟩ := gi_dep (l := l) hw hn
    refine ⟨fun m => if ρ m = j then φ m else 0, ?_⟩
    filter_upwards [hv, Xc_ae a r v, ae_ne_pt a] with x h1 h2 h3
    rw [h2]
    show _ = if ρ (gi l w h x) = j then φ (gi l w h x) else 0
    rw [← hρ x]
    by_cases hx : x ∈ Cl a r
    · rw [Set.indicator_of_mem hx, if_pos ((mem_cl_iff hw n j h3).1 hx), h1]
    · rw [Set.indicator_of_notMem hx, if_neg fun e => hx ((mem_cl_iff hw n j h3).2 e)]
  refine EE_eq (hmap _ (EE_mem l w h f)) fun y hy => ?_
  rw [← map_sub, Xc_symm, inner_sub_left, EE_symm, EE_self (hmap y hy), sub_self]

/-! ### Bumps -/

/-- **A bump** on the cell `(a, a + r)`. -/
structure Bm (a r A : ℝ) (g : ℝ → ℂ) : Prop where
  meas : Measurable g
  supp : ∀ x, x ∉ Cl a r → g x = 0
  lip : ∀ x y, ‖g x - g y‖ ≤ A / r * |x - y|

variable {a r A : ℝ} {g : ℝ → ℂ}

theorem Bm.A_nonneg (h : Bm a r A g) (hr : 0 < r) : 0 ≤ A := by
  have h1 := (norm_nonneg _).trans (h.lip 1 0)
  rw [sub_zero, abs_one, mul_one] at h1
  have h2 := mul_nonneg h1 hr.le
  rwa [div_mul_cancel₀ _ hr.ne'] at h2

theorem Bm.le (h : Bm a r A g) (hr : 0 < r) (x : ℝ) : ‖g x‖ ≤ A := by
  have hA := h.A_nonneg hr
  by_cases hx : x ∈ Cl a r
  · have h1 := h.lip x a
    rw [h.supp a fun h2 => lt_irrefl a h2.1, sub_zero] at h1
    have h2 : |x - a| ≤ r := by
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (div_nonneg hA hr.le)).trans (le_of_eq ?_))
    exact div_mul_cancel₀ _ hr.ne'
  · rw [h.supp x hx, norm_zero]
    exact hA

theorem Bm.conj (h : Bm a r A g) : Bm a r A fun x => (starRingEnd ℂ) (g x) where
  meas := Complex.continuous_conj.measurable.comp h.meas
  supp := fun x hx => by
    show (starRingEnd ℂ) (g x) = 0
    rw [h.supp x hx, map_zero]
  lip := fun x y => by
    show ‖(starRingEnd ℂ) (g x) - (starRingEnd ℂ) (g y)‖ ≤ _
    rw [← map_sub, Complex.norm_conj]
    exact h.lip x y

/-- Bounded functions supported in the half-open cell are in `L²`, with norm at most `c √r`. -/
theorem box_mem {a r c : ℝ} (hc : 0 ≤ c) {u : ℝ → ℂ} (mu : Measurable u)
    (h0 : ∀ x, x ∉ Set.Ico a (a + r) → u x = 0) (hb : ∀ x, ‖u x‖ ≤ c) :
    MemLp u 2 (volume : Measure ℝ) := by
  have h1 : MemLp ((Set.Ico a (a + r)).indicator fun _ => c) 2 (volume : Measure ℝ) :=
    memLp_indicator_const (μ := (volume : Measure ℝ)) 2 measurableSet_Ico.nullMeasurableSet c (Or.inr (by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top))
  refine h1.of_le mu.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Set.Ico a (a + r)
  · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hc]
    exact hb x
  · rw [h0 x hx, norm_zero]
    exact norm_nonneg _

theorem box_norm {a r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) {u : V2}
    (h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Ico a (a + r) → u x = 0)
    (hb : ∀ᵐ x ∂(volume : Measure ℝ), ‖u x‖ ≤ c) : ‖u‖ ≤ c * Real.sqrt r := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (Real.sqrt_nonneg _))
  rw [L2_norm_sq_integral, mul_pow, Real.sq_sqrt hr]
  have hint : Integrable ((Set.Ico a (a + r)).indicator fun _ : ℝ => c ^ 2) :=
    (integrable_indicator_iff measurableSet_Ico).2
      ((continuous_const.integrableOn_Icc (a := a) (b := a + r)).mono_set Set.Ico_subset_Icc_self)
  have hle : ∀ᵐ x ∂(volume : Measure ℝ), ‖u x‖ ^ 2 ≤ (Set.Ico a (a + r)).indicator (fun _ => c ^ 2) x := by
    filter_upwards [h0, hb] with x h1 h2
    by_cases hx : x ∈ Set.Ico a (a + r)
    · rw [Set.indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    · rw [Set.indicator_of_notMem hx, h1 hx, norm_zero, zero_pow two_ne_zero]
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint hle).trans (le_of_eq ?_)
  rw [integral_indicator measurableSet_Ico, integral_const, smul_eq_mul]
  have hv : ((volume : Measure ℝ).restrict (Set.Ico a (a + r))).real Set.univ = r := by
    show ((volume : Measure ℝ).restrict (Set.Ico a (a + r)) Set.univ).toReal = r
    rw [Measure.restrict_apply_univ, Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hr]
  rw [hv, mul_comm]

theorem Bm.mem (h : Bm a r A g) (hr : 0 < r) : MemLp g 2 (volume : Measure ℝ) :=
  box_mem (h.A_nonneg hr) h.meas (fun x hx => h.supp x fun h1 => hx (Set.Ioo_subset_Ico_self h1))
    (h.le hr)

/-- The bump as an element of `L²`. -/
def Bm.lp (h : Bm a r A g) (hr : 0 < r) : V2 := (h.mem hr).toLp g

theorem Bm.lp_ae (h : Bm a r A g) (hr : 0 < r) : ∀ᵐ x ∂(volume : Measure ℝ), h.lp hr x = g x :=
  (h.mem hr).coeFn_toLp

theorem Bm.lp_norm (h : Bm a r A g) (hr : 0 < r) : ‖h.lp hr‖ ≤ A * Real.sqrt r := by
  refine box_norm (a := a) hr.le (h.A_nonneg hr) ?_ ?_
  · filter_upwards [h.lp_ae hr] with x hx h1
    rw [hx]
    exact h.supp x fun h2 => h1 (Set.Ioo_subset_Ico_self h2)
  · filter_upwards [h.lp_ae hr] with x hx
    rw [hx]
    exact h.le hr x

theorem Bm.lp_cut (h : Bm a r A g) (hr : 0 < r) : Xc a r (h.lp hr) = h.lp hr := by
  refine Lp.ext ?_
  filter_upwards [Xc_ae a r (h.lp hr), h.lp_ae hr] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ Cl a r
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, h2, h.supp x hx]

/-- **Bumps are close to their expectations.** -/
theorem EE_near {l w : ℝ} (hw : 0 < w) {n h : ℕ} (hn : n ≤ h) (j : ℤ)
    (hg : Bm (l + j * gs w n) (gs w n) A g) :
    ‖hg.lp (gs_pos hw n) - EE l w h (hg.lp (gs_pos hw n))‖ ≤
      A * (1 / 2) ^ (h - n) * Real.sqrt (gs w n) := by
  have hr := gs_pos hw n
  set r := gs w n with hrd
  set a := l + j * r with ha
  set ω := hg.lp hr with hω
  have hA := hg.A_nonneg hr
  have hδ := gs_pos hw h
  have hrat : gs w h = r * (1 / 2) ^ (h - n) := by
    rw [hrd]
    unfold gs
    have e : (2 : ℝ) ^ h = 2 ^ n * 2 ^ (h - n) := by rw [← pow_add, Nat.add_sub_cancel' hn]
    rw [e, one_div, inv_pow, ← div_div, div_eq_mul_inv]
  -- the step function
  set φ : ℤ → ℂ := fun m => g (l + m * gs w h) with hφ
  set u : ℝ → ℂ := fun x => φ (gi l w h x) with hu
  have mu : Measurable u := (measurable_from_top (f := φ)).comp (gi_measurable l w h)
  obtain ⟨ρ, hρ⟩ := gi_dep (l := l) hw hn
  have hpt : ∀ x, x ∈ Set.Ico (l + gi l w h x * gs w h) (l + gi l w h x * gs w h + gs w h) := fun x =>
    (gi_iff hw h x _).1 rfl
  -- the grid point is in the same coarse cell
  have hsame : ∀ x, gi l w n (l + gi l w h x * gs w h) = gi l w n x := by
    intro x
    rw [hρ, hρ]
    congr 1
    rw [gi_iff hw h]
    exact ⟨le_rfl, by linarith⟩
  have h0u : ∀ x, x ∉ Set.Ico a (a + r) → u x = 0 := by
    intro x hx
    refine hg.supp _ fun h1 => hx ?_
    have h2 : gi l w n (l + gi l w h x * gs w h) = j :=
      (gi_iff hw n _ j).2 (Set.Ioo_subset_Ico_self h1)
    exact (gi_iff hw n x j).1 ((hsame x).symm.trans h2)
  have hub : ∀ x, ‖u x‖ ≤ A := fun x => hg.le hr _
  have memu := box_mem hA mu h0u hub
  set v : V2 := memu.toLp u with hv
  have hvU : v ∈ Uc l w h := by
    refine Submodule.le_topologicalClosure _ ⟨φ, ?_⟩
    filter_upwards [memu.coeFn_toLp] with x hx
    rw [hx]
  -- best approximation
  have hbest : ‖ω - EE l w h ω‖ ≤ ‖ω - v‖ := by
    have h1 := Submodule.starProjection_minimal (U := Uc l w h) ω
    have h2 : ‖ω - EE l w h ω‖ = ⨅ x : Uc l w h, ‖ω - x‖ := h1
    rw [h2]
    exact ciInf_le ⟨0, by
      rintro _ ⟨x, rfl⟩
      exact norm_nonneg _⟩ (⟨v, hvU⟩ : Uc l w h)
  refine hbest.trans ?_
  have hc0 : 0 ≤ A * (1 / 2) ^ (h - n) := by positivity
  refine box_norm (a := a) hr.le hc0 ?_ ?_
  · filter_upwards [hg.lp_ae hr, memu.coeFn_toLp, Lp.coeFn_sub ω v] with x h1 h2 h3 hx
    rw [h3, Pi.sub_apply, h1, h2, h0u x hx, hg.supp x fun h4 => hx (Set.Ioo_subset_Ico_self h4), sub_self]
  · filter_upwards [hg.lp_ae hr, memu.coeFn_toLp, Lp.coeFn_sub ω v] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
    refine (hg.lip x _).trans ?_
    have h4 := hpt x
    have h5 : |x - (l + gi l w h x * gs w h)| ≤ gs w h := by
      rw [abs_of_nonneg (by linarith [h4.1])]
      linarith [h4.2]
    refine (mul_le_mul_of_nonneg_left h5 (div_nonneg hA hr.le)).trans (le_of_eq ?_)
    rw [hrat, ← mul_assoc, div_mul_cancel₀ _ hr.ne']

/-- **Mean-zero bumps have zero expectation on their own cell.** -/
theorem EE_mean {l w : ℝ} (hw : 0 < w) (n : ℕ) (j : ℤ) (hg : Bm (l + j * gs w n) (gs w n) A g)
    (h0 : ∫ x, g x = 0) : EE l w n (hg.lp (gs_pos hw n)) = 0 := by
  have hr := gs_pos hw n
  refine EE_eq (Submodule.zero_mem _) fun y hy => ?_
  rw [sub_zero]
  -- orthogonality to the step functions, then to their closure
  have hU : ∀ u ∈ Uo l w n, inner ℂ (hg.lp hr) u = 0 := by
    rintro u ⟨φ, hu⟩
    rw [MeasureTheory.L2.inner_def]
    have e : ∫ x, inner ℂ (hg.lp hr x) (u x) = ∫ x, φ j * (starRingEnd ℂ) (g x) := by
      refine integral_congr_ae ?_
      filter_upwards [hg.lp_ae hr, hu, ae_ne_pt (l + j * gs w n)] with x h1 h2 h3
      rw [h1, h2, RCLike.inner_apply]
      by_cases hx : x ∈ Cl (l + j * gs w n) (gs w n)
      · rw [(mem_cl_iff hw n j h3).1 hx]
      · rw [hg.supp x hx, map_zero, mul_zero, mul_zero]
    rw [e, integral_const_mul]
    have e2 : ∫ x, (starRingEnd ℂ) (g x) = (starRingEnd ℂ) (∫ x, g x) := integral_conj
    rw [e2, h0, map_zero, mul_zero]
  have hcl : IsClosed {y : V2 | inner ℂ (hg.lp hr) y = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact closure_minimal (s := (Uo l w n : Set V2)) (fun u hu => hU u hu) hcl hy

/-! ### One error row -/

/-- A localized pairing. -/
theorem loc_pair (a r : ℝ) (x y : V2) (hy : Xc a r y = y) :
    ‖(inner ℂ x y : ℂ)‖ ≤ En (Cl a r) (fun z => x z) * ‖y‖ := by
  have e : inner ℂ x y = inner ℂ (Xc a r x) y := by rw [Xc_symm, hy]
  rw [e, ← Xc_norm]
  exact norm_inner_le_norm _ _

/-- The offset terms of the telescoping representation, on one cell. -/
def offT (l w : ℝ) (D : ℕ → V2) (a r : ℝ) (H n M : ℕ) : ℝ :=
  ∑ i ∈ range M, (1 / 2 : ℝ) ^ (H + i - n) *
    (En (Cl a r) (fun y => (D (H + i) - D (H + i + 1) : V2) y) +
      2 * En (Cl a r) fun y => (EE l w (H + i + 1) (D (H + i + 1)) - EE l w (H + i) (D (H + i)) : V2) y)

/-- **One row**: the residual moment against a bump on a cell of depth `n`, for the residual at depth
`H ≥ n`.  The number `M` of telescoping steps is arbitrary. -/
theorem row_bound {l w : ℝ} (hw : 0 < w) {n H : ℕ} (hn : n ≤ H) (j : ℤ)
    (hg : Bm (l + j * gs w n) (gs w n) A g) (D : ℕ → V2) (M : ℕ) :
    ‖(inner ℂ (D H) (hg.lp (gs_pos hw n)) : ℂ) -
        inner ℂ (EE l w H (D H)) (hg.lp (gs_pos hw n))‖ ≤
      A * Real.sqrt (gs w n) * (offT l w D (l + j * gs w n) (gs w n) H n M +
        (1 / 2) ^ (H + M - n) * ‖D (H + M)‖) := by
  have hr := gs_pos hw n
  set r := gs w n with hrd
  set a := l + j * r with ha
  set ω := hg.lp hr with hω
  have hA := hg.A_nonneg hr
  have hs := Real.sqrt_nonneg r
  have hcutE : ∀ h, n ≤ h → Xc a r (EE l w h ω) = EE l w h ω := by
    intro h hh
    rw [← EE_cut hw hh j ω, hg.lp_cut hr]
  have hnear : ∀ h, n ≤ h → ‖ω - EE l w h ω‖ ≤ A * (1 / 2) ^ (h - n) * Real.sqrt r := fun h hh =>
    EE_near hw hh j hg
  have hcut1 : ∀ h, n ≤ h → Xc a r (ω - EE l w h ω) = ω - EE l w h ω := by
    intro h hh
    rw [map_sub, hg.lp_cut hr, hcutE h hh]
  have hcut2 : ∀ h, n ≤ h → Xc a r (EE l w (h + 1) ω - EE l w h ω) = EE l w (h + 1) ω - EE l w h ω := by
    intro h hh
    rw [map_sub, hcutE (h + 1) (by omega), hcutE h hh]
  have hnear2 : ∀ h, n ≤ h → ‖EE l w (h + 1) ω - EE l w h ω‖ ≤ 2 * (A * (1 / 2) ^ (h - n) * Real.sqrt r) := by
    intro h hh
    have e : EE l w (h + 1) ω - EE l w h ω = (ω - EE l w h ω) - (ω - EE l w (h + 1) ω) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hnear h hh
    have h2 := hnear (h + 1) (by omega)
    have h3 : (1 / 2 : ℝ) ^ (h + 1 - n) ≤ (1 / 2) ^ (h - n) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hA) hs
    linarith
  have key := Predictor.telescope (grid_nested (l := l) hw) D ω H M
  have key' : (inner ℂ (D H) ω : ℂ) - inner ℂ (EE l w H (D H)) ω =
      ∑ i ∈ range M, ((inner ℂ (D (H + i) - D (H + i + 1)) (ω - EE l w (H + i) ω) : ℂ) +
        inner ℂ (EE l w (H + i + 1) (D (H + i + 1)) - EE l w (H + i) (D (H + i)))
          (EE l w (H + i + 1) ω - EE l w (H + i) ω)) +
        inner ℂ (D (H + M)) (ω - EE l w (H + M) ω) := by
    have h1 : (inner ℂ (D H) ω : ℂ) = inner ℂ (EE l w H (D H)) ω +
        ∑ i ∈ range M, ((inner ℂ (D (H + i) - D (H + i + 1)) (ω - EE l w (H + i) ω) : ℂ) +
          inner ℂ (EE l w (H + i + 1) (D (H + i + 1)) - EE l w (H + i) (D (H + i)))
            (EE l w (H + i + 1) ω - EE l w (H + i) ω)) +
          inner ℂ (D (H + M)) (ω - EE l w (H + M) ω) := key
    rw [h1]
    ring
  rw [key']
  refine (norm_add_le _ _).trans ?_
  rw [mul_add]
  refine add_le_add ((norm_sum_le _ _).trans ?_) ?_
  · unfold offT
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hh : n ≤ H + i := by omega
    refine (norm_add_le _ _).trans ?_
    have h1 := (loc_pair a r (D (H + i) - D (H + i + 1)) _ (hcut1 _ hh)).trans
      (mul_le_mul_of_nonneg_left (hnear _ hh) (En_nonneg _ _))
    have h2 := (loc_pair a r (EE l w (H + i + 1) (D (H + i + 1)) - EE l w (H + i) (D (H + i))) _
      (hcut2 _ hh)).trans (mul_le_mul_of_nonneg_left (hnear2 _ hh) (En_nonneg _ _))
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring
  · refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hnear _ (by omega)) (norm_nonneg _)).trans (le_of_eq ?_)
    ring

/-- The first term, for a general bump. -/
theorem row_first {l w : ℝ} (hw : 0 < w) {n : ℕ} (H : ℕ) (j : ℤ)
    (hg : Bm (l + j * gs w n) (gs w n) A g) (D : ℕ → V2) :
    ‖(inner ℂ (EE l w H (D H)) (hg.lp (gs_pos hw n)) : ℂ)‖ ≤ A * Real.sqrt (gs w n) *
      En (Cl (l + j * gs w n) (gs w n)) fun y => (EE l w H (D H) : V2) y := by
  have hr := gs_pos hw n
  refine (loc_pair _ _ _ _ (hg.lp_cut hr)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hg.lp_norm hr) (En_nonneg _ _)

/-- **The first term, for a mean-zero bump**: successive increments of the expectations. -/
theorem row_first_mean {l w : ℝ} (hw : 0 < w) (n K : ℕ) (j : ℤ)
    (hg : Bm (l + j * gs w n) (gs w n) A g) (h0 : ∫ x, g x = 0) (D : ℕ → V2) :
    ‖(inner ℂ (EE l w (n + K) (D (n + K))) (hg.lp (gs_pos hw n)) : ℂ)‖ ≤ A * Real.sqrt (gs w n) *
      ∑ i ∈ range K, En (Cl (l + j * gs w n) (gs w n)) fun y =>
        (EE l w (n + i + 1) (D (n + i + 1)) - EE l w (n + i) (D (n + i)) : V2) y := by
  have hr := gs_pos hw n
  set ω := hg.lp hr with hω
  have hz : (inner ℂ (EE l w n (D n)) ω : ℂ) = 0 := by
    rw [EE_symm, EE_mean hw n j hg h0, inner_zero_right]
  have hsum : EE l w (n + K) (D (n + K)) = EE l w n (D n) + ∑ i ∈ range K,
      (EE l w (n + i + 1) (D (n + i + 1)) - EE l w (n + i) (D (n + i))) := by
    have h1 := sum_range_sub (fun i => EE l w (n + i) (D (n + i))) K
    have h2 : ∑ i ∈ range K, (EE l w (n + i + 1) (D (n + i + 1)) - EE l w (n + i) (D (n + i))) =
        EE l w (n + K) (D (n + K)) - EE l w (n + 0) (D (n + 0)) := h1
    rw [h2, add_zero]
    abel
  rw [hsum, inner_add_left, hz, zero_add, sum_inner, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (loc_pair _ _ _ _ (hg.lp_cut hr)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hg.lp_norm hr) (En_nonneg _ _)

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.3 (p. 33): the part of the kernel with a quadratic phase

For the difference kernel `w (e(λ t²) - 1)` the paper expands in tensor products.  Here one integrates in
`y_j` last: for fixed `y_j` the kernel is, as a function of `y_i`, a bump on the interval with constant
`O(D |λ| r²)`, and a row bound for such bumps suffices.

* `slice` — the form as an integral over `y_j` of a pairing in `y_i`, for any bounded kernel;
* `ck_lip` — the kernel in the coordinates `(y_i, y_j)` is Lipschitz in `y_i`;
* `quad_bump` — the slices are bumps, with constant `quadK D λ r`;
* **`quad_form`** — the bound of the form by a row bound.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction

noncomputable section

/-! ### Slicing a form -/

/-- **Integrating in `y_j` last.** -/
theorem slice {a r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a r E W) {i j : Fin 4} (hij : i ≠ j)
    {f g : ℝ → ℂ} (mf : Measurable f) (mg : Measurable g) (hf : MemLp f 2 (volume : Measure ℝ))
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    LocalForm.HI r W (two i j f g) = (((r ^ 2)⁻¹ : ℝ) : ℂ) * ((|(-gap i j)⁻¹| : ℝ) : ℂ) *
      ∫ y, (∫ u, W (y - ((j : ℕ) : ℝ) * ((y - u) / gap i j)) ((y - u) / gap i j) * f u) * g y := by
  have hg0 := gap_ne hij
  set Φ : ℝ × ℝ → ℂ := fun p => W p.1 p.2 *
    (f (p.1 + ((i : ℕ) : ℝ) * p.2) * g (p.1 + ((j : ℕ) : ℝ) * p.2)) with hΦ
  have iΦ : Integrable Φ ((volume : Measure ℝ).prod volume) := form_int hW hij mf mg hf hg
  have s1 : ∀ s : ℝ, Measurable fun p : ℝ × ℝ => p.1 + s * p.2 := fun s =>
    measurable_fst.add (measurable_const.mul measurable_snd)
  have mΦ : Measurable Φ := hW.meas.mul ((mf.comp (s1 _)).mul (mg.comp (s1 _)))
  -- the shear `x = y - j t`
  set Ψ : ℝ × ℝ → ℂ := fun p => Φ (p.1 + -((j : ℕ) : ℝ) * p.2, p.2) with hΨ
  have mΨ : Measurable Ψ := mΦ.comp ((s1 _).prodMk measurable_snd)
  have iΦ' := (integrable_prod_iff' mΦ.aestronglyMeasurable).1 iΦ
  have iΨ : Integrable Ψ ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff' mΨ.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [iΦ'.1] with t ht
      exact ht.comp_add_right (-((j : ℕ) : ℝ) * t)
    · refine iΦ'.2.congr (ae_of_all _ fun t => ?_)
      exact (integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun x => ‖Φ (x, t)‖)
        (-((j : ℕ) : ℝ) * t)).symm
  have e1 : ∫ x, ∫ t, Φ (x, t) = ∫ y, ∫ t, Ψ (y, t) := by
    rw [integral_integral_swap (f := fun x t => Φ (x, t)) iΦ,
      integral_integral_swap (f := fun y t => Ψ (y, t)) iΨ]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact (integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun x => Φ (x, t))
      (-((j : ℕ) : ℝ) * t)).symm
  have e2 : ∀ y, ∫ t, Ψ (y, t) = ((|(-gap i j)⁻¹| : ℝ) : ℂ) *
      ((∫ u, W (y - ((j : ℕ) : ℝ) * ((y - u) / gap i j)) ((y - u) / gap i j) * f u) * g y) := by
    intro y
    set φ : ℝ → ℂ := fun u => W (y - ((j : ℕ) : ℝ) * ((y - u) / gap i j)) ((y - u) / gap i j) * f u * g y
      with hφ
    have h1 := int_sub φ (s := -gap i j) y
    have h2 : ∀ t, Ψ (y, t) = φ (y + -gap i j * t) := by
      intro t
      have e3 : (y - (y + -gap i j * t)) / gap i j = t := by
        have : y - (y + -gap i j * t) = t * gap i j := by ring
        rw [this, mul_div_cancel_right₀ _ hg0]
      have e4 : y + -((j : ℕ) : ℝ) * t + ((i : ℕ) : ℝ) * t = y + -gap i j * t := by
        unfold gap
        ring
      have e5 : y + -((j : ℕ) : ℝ) * t + ((j : ℕ) : ℝ) * t = y := by ring
      have e6 : y + -((j : ℕ) : ℝ) * t = y - ((j : ℕ) : ℝ) * t := by ring
      show W (y + -((j : ℕ) : ℝ) * t) t * (f (y + -((j : ℕ) : ℝ) * t + ((i : ℕ) : ℝ) * t) *
          g (y + -((j : ℕ) : ℝ) * t + ((j : ℕ) : ℝ) * t)) =
        W (y - ((j : ℕ) : ℝ) * ((y - (y + -gap i j * t)) / gap i j))
          ((y - (y + -gap i j * t)) / gap i j) * f (y + -gap i j * t) * g y
      rw [e3, e4, e5, e6, mul_assoc]
    rw [integral_congr_ae (ae_of_all _ h2), h1, Complex.real_smul]
    congr 1
    exact integral_mul_const _ _
  rw [form_two hij f g]
  have e7 : ∫ x, ∫ t, W x t * (f (x + ((i : ℕ) : ℝ) * t) * g (x + ((j : ℕ) : ℝ) * t)) =
      ∫ y, ((|(-gap i j)⁻¹| : ℝ) : ℂ) * ((∫ u, W (y - ((j : ℕ) : ℝ) * ((y - u) / gap i j))
        ((y - u) / gap i j) * f u) * g y) := e1.trans (integral_congr_ae (ae_of_all _ e2))
  rw [e7, integral_const_mul, mul_assoc]

/-! ### The kernel in the coordinates -/

variable {a r c D : ℝ} {w : ℝ → ℝ → ℂ} {i j : Fin 4}

/-- **Lipschitz in the first coordinate.** -/
theorem ck_lip (hr : 0 < r) (h : i ≠ j) (hw : SK a r c D w) (v u u' : ℝ) :
    ‖ck a r i j w (u, v) - ck a r i j w (u', v)‖ ≤ 8 ^ 8 * D * |u - u'| := by
  have hsm : Sm (ck a r i j w) := by
    rw [ck_eq]
    exact hw.smooth.comp_aff (a, 0) (chL r i j)
  have hd : ∀ s : ℝ, HasDerivAt (fun s => ck a r i j w (s, v))
      (VonNeumann.dir (1, 0) (ck a r i j w) (s, v)) s := by
    intro s
    have h1 : HasFDerivAt (ck a r i j w) (fderiv ℝ (ck a r i j w) (s, v)) (s, v) :=
      (hsm.diff (s, v)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s, v)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s v)
    exact h1.comp_hasDerivAt s h2
  have hb : ∀ s, ‖VonNeumann.dir (1, 0) (ck a r i j w) (s, v)‖ ≤ 8 ^ 8 * D := by
    intro s
    have hl : Basic [((1 : ℝ), (0 : ℝ))] := by
      intro z hz
      exact Or.inl (List.mem_singleton.1 hz)
    exact ck_bd hr h hw hl (by simp) (s, v)
  have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => ck a r i j w (s, v))
    (s := Set.univ) (x := u') (y := u) (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hb s)
    convex_univ (Set.mem_univ _) (Set.mem_univ _)
  rwa [Real.norm_eq_abs] at h3

/-- The constant of the slices. -/
def quadK (D lam r : ℝ) : ℝ := 6 * Real.pi * (8 ^ 8 * D) * (|lam| * r ^ 2)

/-- The slices of the difference kernel. -/
def slc (w : ℝ → ℝ → ℂ) (i j : Fin 4) (lam y u : ℝ) : ℂ :=
  w (y - ((j : ℕ) : ℝ) * ((y - u) / gap i j)) ((y - u) / gap i j) *
    (ee (lam * ((y - u) / gap i j) ^ 2) - 1)

theorem slc_ck (hr : 0 < r) (h : i ≠ j) (lam y u : ℝ) : slc w i j lam y u =
    ck a r i j w ((u - a) / r, (y - a) / r) * (ee (lam * ((y - u) / gap i j) ^ 2) - 1) := by
  have hg0 := gap_ne h
  have h1 := ck_line (a := a) (w := w) hr h u ((y - u) / gap i j)
  have e1 : u + gap i j * ((y - u) / gap i j) = y := by
    rw [mul_div_cancel₀ _ hg0]
    ring
  rw [e1] at h1
  rw [h1]
  unfold slc
  congr 2
  have e2 : (y - u) / gap i j * gap i j = y - u := div_mul_cancel₀ _ hg0
  unfold gap at e2 ⊢
  linarith

/-- **The slices are bumps.** -/
theorem quad_bump (hr : 0 < r) (hc : 0 < c) (h : i ≠ j) (hw : SK a r c D w) (lam y : ℝ) :
    Bm a r (quadK D lam r) (slc w i j lam y) := by
  have hD := hw.D_nonneg
  have hπ := Real.pi_pos
  have hg1 := gap_abs h
  have hgp : 0 < |gap i j| := by linarith
  have hcr := mul_pos hc hr
  set k : ℝ → ℂ := fun u => ck a r i j w ((u - a) / r, (y - a) / r) with hk
  set e : ℝ → ℂ := fun u => ee (lam * ((y - u) / gap i j) ^ 2) - 1 with he
  have hs : ∀ u, slc w i j lam y u = k u * e u := fun u => slc_ck hr h lam y u
  have hB0 : 0 ≤ 8 ^ 8 * D := by positivity
  -- where the kernel is nonzero
  have hsupp : ∀ u, k u ≠ 0 → u ∈ Cl a r ∧ |(y - u) / gap i j| ≤ r := by
    intro u hu
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := ck_supp hr h hw _ hu
    rw [le_div_iff₀ hr] at h1 h3
    rw [div_le_iff₀ hr] at h2 h4
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_div, div_le_iff₀ hgp]
    have h5 : |y - u| ≤ r := by
      rw [abs_le]
      constructor <;> linarith
    exact h5.trans (le_mul_of_one_le_right hr.le hg1)
  have hkb : ∀ u, ‖k u‖ ≤ 8 ^ 8 * D := fun u =>
    ck_bd hr h hw (l := []) (fun _ h => absurd h List.not_mem_nil) (by simp) _
  have hkl : ∀ u u', ‖k u - k u'‖ ≤ 8 ^ 8 * D / r * |u - u'| := by
    intro u u'
    refine (ck_lip hr h hw _ _ _).trans (le_of_eq ?_)
    have e1 : (u - a) / r - (u' - a) / r = (u - u') / r := by ring
    rw [e1, abs_div, abs_of_pos hr]
    ring
  have heb : ∀ u, k u ≠ 0 → ‖e u‖ ≤ 2 * Real.pi * (|lam| * r ^ 2) := by
    intro u hu
    refine (ee_sub_one _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_mul, abs_of_nonneg (sq_nonneg ((y - u) / gap i j)), ← sq_abs ((y - u) / gap i j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hsupp u hu).2 2) (abs_nonneg _)
  have hel : ∀ u u', k u ≠ 0 → k u' ≠ 0 → ‖e u - e u'‖ ≤ 4 * Real.pi * (|lam| * r) * |u - u'| := by
    intro u u' hu hu'
    set t := (y - u) / gap i j with ht
    set t' := (y - u') / gap i j with ht'
    have h1 : e u - e u' = ee (lam * t' ^ 2) * (ee (lam * t ^ 2 - lam * t' ^ 2) - 1) := by
      show ee (lam * t ^ 2) - 1 - (ee (lam * t' ^ 2) - 1) = _
      have h2 : ee (lam * t ^ 2) = ee (lam * t' ^ 2) * ee (lam * t ^ 2 - lam * t' ^ 2) := by
        rw [← ee_add]
        congr 1
        ring
      rw [h2]
      ring
    rw [h1, norm_mul, ee_norm, one_mul]
    refine (ee_sub_one _).trans ?_
    have h3 : lam * t ^ 2 - lam * t' ^ 2 = lam * ((t - t') * (t + t')) := by ring
    have h4 : |t - t'| ≤ |u - u'| := by
      have h5 : t - t' = -(u - u') / gap i j := by
        rw [ht, ht']
        ring
      rw [h5, abs_div, abs_neg, div_le_iff₀ hgp]
      exact le_mul_of_one_le_right (abs_nonneg _) hg1
    have h6 : |t + t'| ≤ 2 * r := by
      refine (abs_add_le _ _).trans ?_
      linarith [(hsupp u hu).2, (hsupp u' hu').2]
    rw [h3, abs_mul, abs_mul]
    have h7 : |t - t'| * |t + t'| ≤ |u - u'| * (2 * r) :=
      mul_le_mul h4 h6 (abs_nonneg _) (abs_nonneg _)
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (abs_nonneg lam))
      (by positivity : 0 ≤ 2 * Real.pi)
    refine h8.trans (le_of_eq ?_)
    ring
  have hrr : quadK D lam r / r = 6 * Real.pi * (8 ^ 8 * D) * (|lam| * r) := by
    unfold quadK
    have := hr.ne'
    first
      | (field_simp; done)
      | (field_simp; ring)
  -- one of the two values vanishes
  have hone : ∀ u u', k u ≠ 0 → k u' = 0 → ‖k u * e u‖ ≤ quadK D lam r / r * |u - u'| := by
    intro u u' hu hu'
    have h1 := hkl u u'
    rw [hu', sub_zero] at h1
    rw [norm_mul, hrr]
    refine (mul_le_mul h1 (heb u hu) (norm_nonneg _) (by positivity)).trans ?_
    have h2 : 8 ^ 8 * D / r * |u - u'| * (2 * Real.pi * (|lam| * r ^ 2)) =
        2 * Real.pi * (8 ^ 8 * D) * (|lam| * r) * |u - u'| := by
      have := hr.ne'
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [h2]
    have h3 : 0 ≤ Real.pi * (8 ^ 8 * D) * (|lam| * r) * |u - u'| := by positivity
    linarith
  refine ⟨?_, fun u hu => ?_, fun u u' => ?_⟩
  · -- measurability
    have mk : Continuous k := (ck_cont hw).comp
      (((continuous_id.sub continuous_const).div_const r).prodMk continuous_const)
    have me : Continuous e := (ee_continuous.comp (continuous_const.mul
      (((continuous_const.sub continuous_id).div_const (gap i j)).pow 2))).sub continuous_const
    have e1 : slc w i j lam y = fun u => k u * e u := funext hs
    rw [e1]
    exact (mk.mul me).measurable
  · rw [hs]
    by_contra h0
    exact hu (hsupp u (left_ne_zero_of_mul h0)).1
  · rw [hs, hs]
    by_cases h1 : k u = 0
    · by_cases h2 : k u' = 0
      · rw [h1, h2, zero_mul, zero_mul, sub_zero, norm_zero, hrr]
        positivity
      · rw [h1, zero_mul, zero_sub, norm_neg, abs_sub_comm]
        exact hone u' u h2 h1
    · by_cases h2 : k u' = 0
      · rw [h2, zero_mul, sub_zero]
        exact hone u u' h1 h2
      · have e1 : k u * e u - k u' * e u' = k u * (e u - e u') + (k u - k u') * e u' := by ring
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h3 := mul_le_mul (hkb u) (hel u u' h1 h2) (norm_nonneg _) hB0
        have h4 := mul_le_mul (hkl u u') (heb u' h2) (norm_nonneg _) (by positivity)
        refine (add_le_add h3 h4).trans (le_of_eq ?_)
        rw [hrr]
        have := hr.ne'
        first
          | (field_simp; done)
          | (field_simp; ring)

/-- **The form with the difference kernel.**  If the pairings of `Z` with bumps on the interval are at
most `A √r T`, then `r |H_I| ≤ quadK · T · ‖G‖_{2,I}`. -/
theorem quad_form (hr : 0 < r) (hc : 0 < c) (h : i ≠ j) (hw : SK a r c D w) (lam : ℝ)
    (Z G : V2) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ {A : ℝ} {b : ℝ → ℂ}, Bm a r A b → ‖∫ u, b u * Z u‖ ≤ A * Real.sqrt r * T) :
    r * ‖LocalForm.HI r (fun x t => w x t * (ee (lam * t ^ 2) - 1)) (two i j (fun y => Z y) fun y => G y)‖ ≤
      quadK D lam r * T * En (Cl a r) fun y => G y := by
  have hD := hw.D_nonneg
  have hπ := Real.pi_pos
  have hK0 : 0 ≤ quadK D lam r := by
    unfold quadK
    positivity
  have me : Measurable fun t : ℝ => ee (lam * t ^ 2) - 1 :=
    ((ee_continuous.comp (continuous_const.mul (continuous_id.pow 2))).sub continuous_const).measurable
  have hker : Ker a r (D * 2) fun x t => w x t * (ee (lam * t ^ 2) - 1) :=
    hw.ker hr hc me zero_le_two fun t _ => (norm_sub_le _ _).trans (le_of_eq (by
      rw [ee_norm, norm_one]
      norm_num))
  rw [slice hker h (lp_meas Z) (lp_meas G) (Lp.memLp Z) (Lp.memLp G), norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (abs_nonneg _)]
  have hg1 : |(-gap i j)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_neg]
    exact inv_le_one_of_one_le₀ (gap_abs h)
  set S := ∫ y, (∫ u, w (y - ((j : ℕ) : ℝ) * ((y - u) / gap i j)) ((y - u) / gap i j) *
    (ee (lam * ((y - u) / gap i j) ^ 2) - 1) * Z u) * G y with hS
  have hb : ‖S‖ ≤ quadK D lam r * Real.sqrt r * T * ∫ y in Cl a r, ‖G y‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
    have hint : Integrable ((Cl a r).indicator fun y => quadK D lam r * Real.sqrt r * T * ‖G y‖) :=
      (integrable_indicator_iff measurableSet_Ioo).2
        ((Integrable.norm (cl_int a r (Lp.memLp G))).const_mul _)
    refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) hint (ae_of_all _ fun y => ?_)
    show ‖(∫ u, slc w i j lam y u * Z u) * G y‖ ≤ _
    rw [norm_mul]
    by_cases hy : y ∈ Cl a r
    · rw [Set.indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_right (hT (quad_bump hr hc h hw lam y)) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hy]
      have h0 : ∀ u, slc w i j lam y u = 0 := by
        intro u
        by_contra h1
        have h2 := hker.supp _ _ h1 j
        have e1 : y - ((j : ℕ) : ℝ) * ((y - u) / gap i j) + ((j : ℕ) : ℝ) * ((y - u) / gap i j) = y := by
          ring
        rw [e1] at h2
        exact hy h2
      have h3 : ∫ u, slc w i j lam y u * Z u = 0 := by
        have h4 : ∀ u, slc w i j lam y u * Z u = 0 := fun u => by rw [h0 u, zero_mul]
        rw [integral_congr_ae (ae_of_all _ h4), integral_zero]
      rw [h3, norm_zero, zero_mul]
  have h1 := l1_le a hr (Lp.memLp G)
  have hKT : 0 ≤ quadK D lam r * Real.sqrt r * T :=
    mul_nonneg (mul_nonneg hK0 (Real.sqrt_nonneg _)) hT0
  have h2 := hb.trans (mul_le_mul_of_nonneg_left h1 hKT)
  have hss : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have h3 : ‖S‖ ≤ r * (quadK D lam r * T * En (Cl a r) fun y => G y) := by
    refine h2.trans (le_of_eq ?_)
    calc quadK D lam r * Real.sqrt r * T * (Real.sqrt r * En (Cl a r) fun y => G y) =
        Real.sqrt r * Real.sqrt r * (quadK D lam r * T * En (Cl a r) fun y => G y) := by ring
      _ = _ := by rw [hss]
  show r * ((r ^ 2)⁻¹ * |(-gap i j)⁻¹| * ‖S‖) ≤ _
  have hri : 0 ≤ (r ^ 2)⁻¹ := by positivity
  have h4 : (r ^ 2)⁻¹ * |(-gap i j)⁻¹| * ‖S‖ ≤
      (r ^ 2)⁻¹ * (r * (quadK D lam r * T * En (Cl a r) fun y => G y)) := by
    refine mul_le_mul ?_ h3 (norm_nonneg _) hri
    exact mul_le_of_le_one_right hri hg1
  refine (mul_le_mul_of_nonneg_left h4 hr.le).trans (le_of_eq ?_)
  have h5 : r * ((r ^ 2)⁻¹ * r) = 1 := by
    have := hr.ne'
    first
      | (field_simp; done)
      | (field_simp; ring)
  calc r * ((r ^ 2)⁻¹ * (r * (quadK D lam r * T * En (Cl a r) fun y => G y))) =
      r * ((r ^ 2)⁻¹ * r) * (quadK D lam r * T * En (Cl a r) fun y => G y) := by ring
    _ = _ := by rw [h5, one_mul]

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.3 (pp. 32-33): delayed predictor replacement, estimate (7)

* `Res` — a sequence of residuals `D_h`, times the multiplier: increments of square energy `X²`,
  expectations `μ_h = E_h D_h` of size `e X` with increments of square energy `(e X)²`, `e = √ε`;
* `mink` — the triangle inequality in `ℓ²` over the intervals;
* `Cells` — the intervals are cells of a dyadic grid;
* `energy_all`, `energy_depth` — the error rows, over all scales and at one depth;
* `rowE_res` — the rows of the error satisfy the square-function estimate with constant
  `(K₀ e + 6 · 2^{-K₀}) X`;
* **`estimate_7`** — estimate (7), for one term `e(λ t²)`;
* **`res_of_predictor`**, `col_of_column` — the residuals of a nested family of projections containing
  the predictor column have the properties `Res`;
* `rolling_energy` — rolling projection differences are energy sequences, for the sequential
  replacement in the two positions.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset SquareFunction ScaleSum SchwartzMap Filter

noncomputable section

/-! ### Residuals -/

/-- **Residuals.** -/
structure Res (l w : ℝ) (D : ℕ → V2) (X e : ℝ) : Prop where
  inc : ∀ L, ∑ h ∈ range L, ‖D h - D (h + 1)‖ ^ 2 ≤ X ^ 2
  mom : ∀ L, ∑ h ∈ range L, ‖EE l w (h + 1) (D (h + 1)) - EE l w h (D h)‖ ^ 2 ≤ (e * X) ^ 2
  top : ∀ h, ‖EE l w h (D h)‖ ≤ e * X
  bdd : ∀ h, ‖D h‖ ≤ X

/-! ### The triangle inequality -/

theorem mink2 {ρ : Type*} (R : Finset ρ) {f g : ρ → ℝ} {a b : ℝ} (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : ∑ r ∈ R, f r ^ 2 ≤ a ^ 2) (h2 : ∑ r ∈ R, g r ^ 2 ≤ b ^ 2) :
    ∑ r ∈ R, (f r + g r) ^ 2 ≤ (a + b) ^ 2 := by
  have h3 := cs_rows R (w := fun _ => 1) (x := f) (y := g) (fun _ => zero_le_one) hf hg ha hb
    (by simpa only [one_mul] using h1) (by simpa only [one_mul] using h2)
  simp only [one_mul] at h3
  have e : ∑ r ∈ R, (f r + g r) ^ 2 = ∑ r ∈ R, f r ^ 2 + 2 * ∑ r ∈ R, f r * g r + ∑ r ∈ R, g r ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [e]
  nlinarith

/-- **Minkowski's inequality** for finitely many offsets. -/
theorem mink {ρ : Type*} (R : Finset ρ) {f : ℕ → ρ → ℝ} {b : ℕ → ℝ} (hf : ∀ o r, 0 ≤ f o r)
    (hb : ∀ o, 0 ≤ b o) (h : ∀ o, ∑ r ∈ R, f o r ^ 2 ≤ b o ^ 2) (M : ℕ) :
    ∑ r ∈ R, (∑ o ∈ range M, f o r) ^ 2 ≤ (∑ o ∈ range M, b o) ^ 2 := by
  induction M with
  | zero =>
    simp only [range_zero, sum_empty]
    exact (sum_eq_zero fun _ _ => zero_pow two_ne_zero).le.trans (sq_nonneg _)
  | succ M ih =>
    simp only [sum_range_succ]
    exact mink2 R (fun r => sum_nonneg fun o _ => hf o r) (hf M) (sum_nonneg fun o _ => hb o) (hb M) ih
      (h M)

theorem sq_smul {ρ : Type*} (R : Finset ρ) {f : ρ → ℝ} {b c : ℝ} (h : ∑ r ∈ R, f r ^ 2 ≤ b ^ 2) :
    ∑ r ∈ R, (c * f r) ^ 2 ≤ (c * b) ^ 2 := by
  have e : ∑ r ∈ R, (c * f r) ^ 2 = c ^ 2 * ∑ r ∈ R, f r ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun r _ => mul_pow _ _ _
  rw [e, mul_pow]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg c)

/-! ### Cells -/

variable {κ : Type*}

/-- **Cells of the grid**: the interval `(n, k)` is the cell with index `m n k` at depth `dp n`; different
scales have different depths. -/
structure Cells (l w : ℝ) (N : Finset ℤ) (J : ℤ → Finset κ) (q : ℤ → ℝ) (a : ℤ → κ → ℝ) (dp : ℤ → ℕ)
    (m : ℤ → κ → ℤ) : Prop where
  size : ∀ n ∈ N, q n = gs w (dp n)
  pos : ∀ n ∈ N, ∀ k ∈ J n, a n k = l + m n k * gs w (dp n)
  inj : ∀ n ∈ N, ∀ n' ∈ N, dp n = dp n' → n = n'
  disj : ∀ n k k', k ≠ k' → Disjoint (Cl (a n k) (q n)) (Cl (a n k') (q n))

variable {l w : ℝ} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {a : ℤ → κ → ℝ} {dp : ℤ → ℕ}
  {m : ℤ → κ → ℤ}

/-- Energy of a sequence of functions, read at depth offset `o`, over all intervals. -/
theorem Cells.energy (hC : Cells l w N J q a dp m) {x : ℕ → V2} {B : ℝ}
    (hx : ∀ L, ∑ h ∈ range L, ‖x h‖ ^ 2 ≤ B ^ 2) (o : ℕ) :
    ∑ p ∈ N.sigma J, En (Cl (a p.1 p.2) (q p.1)) (fun y => x (dp p.1 + o) y) ^ 2 ≤ B ^ 2 := by
  classical
  rw [sum_sigma]
  have h1 : ∀ n ∈ N, ∑ k ∈ J n, En (Cl (a n k) (q n)) (fun y => x (dp n + o) y) ^ 2 ≤
      ‖x (dp n + o)‖ ^ 2 := by
    intro n _
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => En_sq _ _)) ?_
    exact fixed_energy (J n) (fun _ => measurableSet_Ioo) (hC.disj n) (x (dp n + o))
  refine (sum_le_sum h1).trans ?_
  have hinj : ∀ n ∈ N, ∀ n' ∈ N, dp n + o = dp n' + o → n = n' := fun n hn n' hn' h =>
    hC.inj n hn n' hn' (Nat.add_right_cancel h)
  have h2 : ∑ n ∈ N, ‖x (dp n + o)‖ ^ 2 = ∑ h ∈ N.image fun n => dp n + o, ‖x h‖ ^ 2 :=
    (sum_image (f := fun h => ‖x h‖ ^ 2) fun n hn n' hn' h => hinj n hn n' hn' h).symm
  rw [h2]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun h hh => mem_range.2 ?_) fun _ _ _ => sq_nonneg _)
    (hx ((N.image fun n => dp n + o).sup id + 1))
  exact Nat.lt_succ_of_le (le_sup (f := id) hh)

/-- Energy at one depth. -/
theorem Cells.depth (hC : Cells l w N J q a dp m) (n : ℤ) (x : V2) {B : ℝ} (hx : ‖x‖ ≤ B) :
    ∑ k ∈ J n, En (Cl (a n k) (q n)) (fun y => x y) ^ 2 ≤ B ^ 2 := by
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => En_sq _ _)) ?_
  exact (fixed_energy (J n) (fun _ => measurableSet_Ioo) (hC.disj n) x).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx 2)

/-! ### The error rows -/

/-- The terms with depth offset at least `K`, on one cell of depth `d`. -/
def tailT (l w : ℝ) (D : ℕ → V2) (a r : ℝ) (d K M : ℕ) (X : ℝ) : ℝ :=
  offT l w D a r (d + K) d M + (1 / 2) ^ (K + M) * X

/-- The successive expectation increments, on one cell. -/
def headT (l w : ℝ) (D : ℕ → V2) (a r : ℝ) (d K : ℕ) : ℝ :=
  ∑ i ∈ range K, En (Cl a r) fun y => (EE l w (d + i + 1) (D (d + i + 1)) - EE l w (d + i) (D (d + i)) : V2) y

theorem tailT_nonneg (D : ℕ → V2) (a r : ℝ) (d K M : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    0 ≤ tailT l w D a r d K M X := by
  unfold tailT offT
  refine add_nonneg (sum_nonneg fun i _ => mul_nonneg (by positivity) (add_nonneg (En_nonneg _ _)
    (mul_nonneg zero_le_two (En_nonneg _ _)))) (by positivity)

theorem headT_nonneg (D : ℕ → V2) (a r : ℝ) (d K : ℕ) : 0 ≤ headT l w D a r d K :=
  sum_nonneg fun _ _ => En_nonneg _ _

/-- The sum of the geometric weights. -/
theorem weights (K M : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∑ i ∈ range M, (1 / 2 : ℝ) ^ (K + i) * b ≤ 2 * (1 / 2) ^ K * b := by
  have h1 := Predictor.half_geom M
  have e : ∑ i ∈ range M, (1 / 2 : ℝ) ^ (K + i) * b = (1 / 2) ^ K * b * ∑ i ∈ range M, (1 / 2 : ℝ) ^ i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq (by ring))

/-- The offset terms over an arbitrary family of cells, from bounds for each offset. -/
theorem off_sum {ρ : Type*} (R : Finset ρ) (D : ℕ → V2) (al rl : ρ → ℝ) (d : ρ → ℕ) (K M : ℕ) {X e : ℝ}
    (hX : 0 ≤ X) (he : 0 ≤ e) (he1 : e ≤ 1)
    (h1 : ∀ o, ∑ p ∈ R, En (Cl (al p) (rl p)) (fun y => (D (d p + o) - D (d p + o + 1) : V2) y) ^ 2 ≤ X ^ 2)
    (h2 : ∀ o, ∑ p ∈ R, En (Cl (al p) (rl p)) (fun y => (EE l w (d p + o + 1) (D (d p + o + 1)) -
      EE l w (d p + o) (D (d p + o)) : V2) y) ^ 2 ≤ (e * X) ^ 2) :
    ∑ p ∈ R, tailT l w D (al p) (rl p) (d p) K M X ^ 2 ≤
      (6 * (1 / 2) ^ K * X + ((R.card : ℝ) + 1) * ((1 / 2) ^ (K + M) * X)) ^ 2 := by
  have heX : e * X ≤ X := mul_le_of_le_one_left hX he1
  have heX0 : 0 ≤ e * X := mul_nonneg he hX
  set f : ℕ → ρ → ℝ := fun i p => (1 / 2 : ℝ) ^ (K + i) *
    (En (Cl (al p) (rl p)) (fun y => (D (d p + (K + i)) - D (d p + (K + i) + 1) : V2) y) +
      2 * En (Cl (al p) (rl p)) fun y => (EE l w (d p + (K + i) + 1) (D (d p + (K + i) + 1)) -
        EE l w (d p + (K + i)) (D (d p + (K + i))) : V2) y) with hf
  have hf0 : ∀ i p, 0 ≤ f i p := fun i p => mul_nonneg (by positivity) (add_nonneg (En_nonneg _ _)
    (mul_nonneg zero_le_two (En_nonneg _ _)))
  have hfb : ∀ i, ∑ p ∈ R, f i p ^ 2 ≤ ((1 / 2 : ℝ) ^ (K + i) * (3 * X)) ^ 2 := by
    intro i
    refine (sq_smul R (mink2 R (fun p => En_nonneg _ _) (fun p => mul_nonneg zero_le_two (En_nonneg _ _))
      hX (mul_nonneg zero_le_two heX0) (h1 (K + i)) (sq_smul R (h2 (K + i))))).trans ?_
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) 2
  have hoff : ∀ p, offT l w D (al p) (rl p) (d p + K) (d p) M = ∑ i ∈ range M, f i p := by
    intro p
    unfold offT
    refine sum_congr rfl fun i _ => ?_
    have e1 : d p + K + i - d p = K + i := by omega
    have e2 : d p + K + i = d p + (K + i) := by omega
    show (1 / 2 : ℝ) ^ (d p + K + i - d p) * _ = (1 / 2 : ℝ) ^ (K + i) * _
    rw [e1, e2]
  have hA : ∑ p ∈ R, offT l w D (al p) (rl p) (d p + K) (d p) M ^ 2 ≤ (6 * (1 / 2) ^ K * X) ^ 2 := by
    have h3 := mink R hf0 (fun i => by positivity) hfb M
    refine le_trans (le_of_eq (sum_congr rfl fun p _ => by rw [hoff p])) (h3.trans ?_)
    refine pow_le_pow_left₀ (sum_nonneg fun i _ => by positivity) ?_ 2
    exact (weights K M (by positivity : 0 ≤ 3 * X)).trans (le_of_eq (by ring))
  have hBc : ∑ _p ∈ R, ((1 / 2 : ℝ) ^ (K + M) * X) ^ 2 ≤
      (((R.card : ℝ) + 1) * ((1 / 2) ^ (K + M) * X)) ^ 2 := by
    rw [sum_const, nsmul_eq_mul, mul_pow ((R.card : ℝ) + 1)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
    nlinarith
  have hoff0 : ∀ p, 0 ≤ offT l w D (al p) (rl p) (d p + K) (d p) M := fun p => by
    rw [hoff p]
    exact sum_nonneg fun i _ => hf0 i p
  exact mink2 R hoff0 (fun _ => by positivity) (by positivity) (by positivity) hA hBc

theorem Res.nonneg {D : ℕ → V2} {X e : ℝ} (hD : Res l w D X e) : 0 ≤ X :=
  (norm_nonneg _).trans (hD.bdd 0)

/-- **The error rows over all scales.** -/
theorem energy_all (hC : Cells l w N J q a dp m) {D : ℕ → V2} {X e : ℝ} (hD : Res l w D X e)
    (he : 0 ≤ e) (he1 : e ≤ 1) (K M : ℕ) :
    ∑ p ∈ N.sigma J, (headT l w D (a p.1 p.2) (q p.1) (dp p.1) K +
      tailT l w D (a p.1 p.2) (q p.1) (dp p.1) K M X) ^ 2 ≤
      (K * (e * X) + (6 * (1 / 2) ^ K * X +
        (((N.sigma J).card : ℝ) + 1) * ((1 / 2) ^ (K + M) * X))) ^ 2 := by
  have hX := hD.nonneg
  have heX : 0 ≤ e * X := mul_nonneg he hX
  have h2 := fun o => hC.energy (x := fun h => EE l w (h + 1) (D (h + 1)) - EE l w h (D h)) hD.mom o
  have h1 := fun o => hC.energy (x := fun h => D h - D (h + 1)) hD.inc o
  refine mink2 _ (fun p => headT_nonneg D _ _ _ K) (fun p => tailT_nonneg D _ _ _ K M hX)
    (by positivity) (by positivity) ?_
    (off_sum (N.sigma J) D (fun p => a p.1 p.2) (fun p => q p.1) (fun p => dp p.1) K M hX he he1 h1 h2)
  have h3 := mink (N.sigma J) (f := fun i p => En (Cl (a p.1 p.2) (q p.1)) fun y =>
    (EE l w (dp p.1 + i + 1) (D (dp p.1 + i + 1)) - EE l w (dp p.1 + i) (D (dp p.1 + i)) : V2) y)
    (b := fun _ => e * X) (fun _ _ => En_nonneg _ _) (fun _ => heX) h2 K
  refine h3.trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

/-- **The error rows at one depth**, with the expectation itself in place of its increments. -/
theorem energy_depth (hC : Cells l w N J q a dp m) {D : ℕ → V2} {X e : ℝ} (hD : Res l w D X e)
    (he : 0 ≤ e) (he1 : e ≤ 1) (K M : ℕ) (n : ℤ) :
    ∑ k ∈ J n, (En (Cl (a n k) (q n)) (fun y => (EE l w (dp n + K) (D (dp n + K)) : V2) y) +
      tailT l w D (a n k) (q n) (dp n) K M X) ^ 2 ≤
      (e * X + (6 * (1 / 2) ^ K * X + (((J n).card : ℝ) + 1) * ((1 / 2) ^ (K + M) * X))) ^ 2 := by
  have hX := hD.nonneg
  have heX : 0 ≤ e * X := mul_nonneg he hX
  have hone : ∀ {x : ℕ → V2} {B : ℝ}, 0 ≤ B → (∀ L, ∑ h ∈ range L, ‖x h‖ ^ 2 ≤ B ^ 2) → ∀ h, ‖x h‖ ≤ B := by
    intro x B hB hx h
    refine le_of_sq_le_sq (le_trans ?_ (hx (h + 1))) hB
    exact single_le_sum (f := fun h => ‖x h‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 (Nat.lt_succ_self h))
  refine mink2 _ (fun k => En_nonneg _ _) (fun k => tailT_nonneg D _ _ _ K M hX) heX (by positivity)
    (hC.depth n _ (hD.top _))
    (off_sum (J n) D (fun k => a n k) (fun _ => q n) (fun _ => dp n) K M hX he he1 (fun o => ?_) fun o => ?_)
  · exact hC.depth n _ (hone (x := fun h => D h - D (h + 1)) hX hD.inc _)
  · exact hC.depth n _ (hone (x := fun h => EE l w (h + 1) (D (h + 1)) - EE l w h (D h)) heX hD.mom _)

/-! ### Pairings with bumps -/

/-- The bilinear pairing with a bump. -/
theorem pair_inner {a r A : ℝ} {b : ℝ → ℂ} (hb : Bm a r A b) (hr : 0 < r) (Z : V2) :
    ‖∫ u, b u * Z u‖ = ‖(inner ℂ Z (hb.conj.lp hr) : ℂ)‖ := by
  rw [norm_inner_symm, MeasureTheory.L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hb.conj.lp_ae hr] with u hu
  rw [hu, RCLike.inner_apply]
  show b u * Z u = Z u * (starRingEnd ℂ) ((starRingEnd ℂ) (b u))
  rw [Complex.conj_conj, mul_comm]

/-- **A row of the error**, for a general bump. -/
theorem pair_gen (hw : 0 < w) (d K M : ℕ) (j : ℤ) {A : ℝ} {b : ℝ → ℂ}
    (hb : Bm (l + j * gs w d) (gs w d) A b) {D : ℕ → V2} {X e : ℝ} (hD : Res l w D X e) :
    ‖∫ u, b u * D (d + K) u‖ ≤ A * Real.sqrt (gs w d) *
      (En (Cl (l + j * gs w d) (gs w d)) (fun y => (EE l w (d + K) (D (d + K)) : V2) y) +
        tailT l w D (l + j * gs w d) (gs w d) d K M X) := by
  have hr := gs_pos hw d
  have hA := hb.A_nonneg hr
  rw [pair_inner hb hr]
  have h1 := row_bound hw (Nat.le_add_right d K) j hb.conj D M
  have h2 := row_first hw (d + K) j hb.conj D
  have h3 : ‖(inner ℂ (D (d + K)) (hb.conj.lp hr) : ℂ)‖ ≤
      ‖(inner ℂ (EE l w (d + K) (D (d + K))) (hb.conj.lp hr) : ℂ)‖ +
        ‖(inner ℂ (D (d + K)) (hb.conj.lp hr) : ℂ) -
          inner ℂ (EE l w (d + K) (D (d + K))) (hb.conj.lp hr)‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [add_sub_cancel]
  refine h3.trans ((add_le_add h2 h1).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (mul_nonneg hA (Real.sqrt_nonneg _))
  unfold tailT
  have e1 : d + K + M - d = K + M := by omega
  rw [e1]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hD.bdd _) (by positivity))

/-- **A row of the error**, for a mean-zero bump. -/
theorem pair_mean (hw : 0 < w) (d K M : ℕ) (j : ℤ) {A : ℝ} {b : ℝ → ℂ}
    (hb : Bm (l + j * gs w d) (gs w d) A b) (h0 : ∫ u, b u = 0) {D : ℕ → V2} {X e : ℝ}
    (hD : Res l w D X e) :
    ‖∫ u, b u * D (d + K) u‖ ≤ A * Real.sqrt (gs w d) *
      (headT l w D (l + j * gs w d) (gs w d) d K + tailT l w D (l + j * gs w d) (gs w d) d K M X) := by
  have hr := gs_pos hw d
  have hA := hb.A_nonneg hr
  have h0' : ∫ u, (starRingEnd ℂ) (b u) = 0 := by
    have h1 : ∫ u, (starRingEnd ℂ) (b u) = (starRingEnd ℂ) (∫ u, b u) := integral_conj
    rw [h1, h0, map_zero]
  rw [pair_inner hb hr]
  have h1 := row_bound hw (Nat.le_add_right d K) j hb.conj D M
  have h2 := row_first_mean hw d K j hb.conj h0' D
  have h3 : ‖(inner ℂ (D (d + K)) (hb.conj.lp hr) : ℂ)‖ ≤
      ‖(inner ℂ (EE l w (d + K) (D (d + K))) (hb.conj.lp hr) : ℂ)‖ +
        ‖(inner ℂ (D (d + K)) (hb.conj.lp hr) : ℂ) -
          inner ℂ (EE l w (d + K) (D (d + K))) (hb.conj.lp hr)‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [add_sub_cancel]
  refine h3.trans ((add_le_add h2 h1).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (mul_nonneg hA (Real.sqrt_nonneg _))
  unfold tailT
  have e1 : d + K + M - d = K + M := by omega
  rw [e1]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hD.bdd _) (by positivity))

/-! ### The linear part -/

/-- The functions `ω` of the square-function estimate are mean-zero bumps. -/
theorem bump_of_bumps {a r A : ℝ} (hr : 0 < r) {Ω : 𝓢(ℝ, ℂ)} (h0 : ∀ y, y ∉ Cl a r → Ω y = 0)
    (h2 : ∀ y, ‖dd (dd Ω) y‖ ≤ A / r) : Bm a r A (fun y => dd Ω y) ∧ ∫ y, dd Ω y = 0 := by
  refine ⟨⟨(dd Ω).continuous.measurable, fun y hy => dd_off Ω (lt_add_of_pos_right a hr) h0 hy,
    fun x y => ?_⟩, ?_⟩
  · have hd : ∀ s, HasDerivAt (fun y => dd Ω y) (dd (dd Ω) s) s := fun s =>
      ((dd Ω).differentiable s).hasDerivAt
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => dd Ω y)
      (s := Set.univ) (x := y) (y := x) (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => h2 s)
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
    rwa [Real.norm_eq_abs] at h3
  · exact integral_eq_zero_of_hasDerivAt_of_integrable (f := fun y => Ω y)
      (fun x => (Ω.differentiable x).hasDerivAt) (dd Ω).integrable Ω.integrable

/-- The limit of many telescoping steps. -/
theorem limit_sq {S u v : ℝ} (K : ℕ) (h : ∀ M : ℕ, S ≤ (u + v * (1 / 2) ^ (K + M)) ^ 2) : S ≤ u ^ 2 := by
  have h1 : Tendsto (fun M : ℕ => (1 / 2 : ℝ) ^ (K + M)) atTop (nhds 0) := by
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ((1 / 2 : ℝ) ^ K)
    rw [mul_zero] at h2
    exact h2.congr fun M => (pow_add _ _ _).symm
  have h3 := ((h1.const_mul v).const_add u).pow 2
  rw [mul_zero, add_zero] at h3
  exact ge_of_tendsto' h3 h

/-- **The square-function estimate for the error**, for the single center `0`. -/
theorem rowE_res (hw : 0 < w) (hC : Cells l w N J q a dp m) {D : ℕ → V2} {X e : ℝ}
    (hD : Res l w D X e) (he : 0 ≤ e) (he1 : e ≤ 1) (K : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    RowE N q (fun _ => {0}) J (fun n k => Cl (a n k) (q n)) B ((K * e + 6 * (1 / 2) ^ K) * X)
      fun n _ => D (dp n + K) := by
  intro A hA Ω hΩ
  have hX := hD.nonneg
  -- one interval
  have hrow : ∀ n ∈ N, ∀ k ∈ J n, ∀ M : ℕ, (q n)⁻¹ * ‖rowW (Ω n k) 0 fun y => D (dp n + K) y‖ ^ 2 ≤
      A ^ 2 * (headT l w D (a n k) (q n) (dp n) K + tailT l w D (a n k) (q n) (dp n) K M X) ^ 2 := by
    intro n hn k hk M
    have hqn : 0 < q n := by
      rw [hC.size n hn]
      exact gs_pos hw _
    obtain ⟨b1, b2⟩ := bump_of_bumps hqn ((hΩ n).v0 k) ((hΩ n).b2 k)
    have e1 : rowW (Ω n k) 0 (fun y => D (dp n + K) y) = ∫ u, dd (Ω n k) u * D (dp n + K) u := by
      unfold rowW
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      show dd (Ω n k) u * (ee (0 * u) * D (dp n + K) u) = _
      have e2 : ee (0 * u) = 1 := by
        rw [zero_mul]
        unfold ee
        rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      rw [e2, one_mul]
    rw [hC.pos n hn k hk, hC.size n hn] at b1
    have h1 := pair_mean hw (dp n) K M (m n k) b1 b2 hD
    rw [← hC.pos n hn k hk, ← hC.size n hn] at h1
    rw [e1]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hqn.le] at h2
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hqn.le)).trans (le_of_eq ?_)
    have h3 : (q n)⁻¹ * q n = 1 := inv_mul_cancel₀ hqn.ne'
    calc (q n)⁻¹ * (A ^ 2 * q n * (headT l w D (a n k) (q n) (dp n) K +
          tailT l w D (a n k) (q n) (dp n) K M X) ^ 2) = (q n)⁻¹ * q n * (A ^ 2 *
          (headT l w D (a n k) (q n) (dp n) K + tailT l w D (a n k) (q n) (dp n) K M X) ^ 2) := by ring
      _ = _ := by rw [h3, one_mul]
  -- all intervals
  set S := ∑ n ∈ N, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) 0 fun y => D (dp n + K) y‖ ^ 2 with hS
  have hSM : ∀ M : ℕ, S ≤ (A * ((K * e + 6 * (1 / 2) ^ K) * X) +
      A * ((((N.sigma J).card : ℝ) + 1) * X) * (1 / 2) ^ (K + M)) ^ 2 := by
    intro M
    refine (sum_le_sum fun n hn => sum_le_sum fun k hk => hrow n hn k hk M).trans ?_
    have h1 := energy_all hC hD he he1 K M
    rw [sum_sigma] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg A)
    rw [mul_sum] at h2
    simp only [mul_sum] at h2 ⊢
    refine h2.trans (le_of_eq ?_)
    ring
  have hS1 : S ≤ (A * ((K * e + 6 * (1 / 2) ^ K) * X)) ^ 2 := limit_sq K hSM
  have hS2 : S ≤ 50 * A ^ 2 * B * ((K * e + 6 * (1 / 2) ^ K) * X) ^ 2 := by
    refine hS1.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [sq_nonneg A]
  constructor
  · simp only [sum_singleton]
    exact hS2
  · simp only [sum_singleton, neg_zero]
    exact hS2

/-- **Estimate (7) of Lemma 5.3.**  `D h` are the residuals of the predictor construction, multiplied
by `ψ_a` (see `res_of_predictor`), with constants `X` and `e = √ε`.  On the interval `(n, k)`, a cell of
depth `dp n`, the input in slot `i` is the residual at depth `dp n + K`: this is the error made when
`F_a` is replaced by its projection on the partition at depth `dp n + K`.  The other input is
admissible with constant `Y`, and `|λ| |I|² ≤ M`.  The absolute length-weighted sum is at most
`C D₀ (1 + M) (2^{-K} + (1 + K) √ε) X Y`. -/
theorem estimate_7 [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l w : ℝ} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {a : ℤ → κ → ℝ}
      {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, 0 < w → Cells l w N J q a dp m → (∀ n, 0 < q n) →
      (∀ n, q (n + 1) ≤ q n / 2) → ∀ {D₀ : ℝ} {kr : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D₀ →
      (∀ n k, SK (a n k) (q n) c D₀ (kr n k)) → ∀ {i j : Fin 4}, i ≠ j →
      ∀ {D : ℕ → V2} {X e : ℝ}, Res l w D X e → 0 ≤ e → e ≤ 1 →
      ∀ {G : ℤ → κ → V2} {Y : ℝ}, 0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
      DepE N J (fun n k => Cl (a n k) (q n)) Y G → ∀ (K : ℕ) (lam : ℝ) {M : ℝ}, 0 ≤ M →
      (∀ n ∈ N, |lam| * q n ^ 2 ≤ M) →
        ∑ n ∈ N, ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t * ee (lam * t ^ 2))
          (two i j (fun y => D (dp n + K) y) fun y => G n k y)‖ ≤
          C * D₀ * (1 + M) * ((1 / 2) ^ K + (1 + K) * e) * (X * Y) := by
  obtain ⟨C₁, c0, hlin⟩ := linear_seq (κ := κ) hc hc2
  have hπ := Real.pi_pos
  set B := 80 * (((Fintype.card Unit : ℝ) + 1) * (Real.logb 2 (Tiny.sepC (Option Unit) 1) + 2)) with hB
  have hB1 : 1 ≤ B := by
    have h1 : 0 ≤ Real.logb 2 (Tiny.sepC (Option Unit) 1) := Real.logb_nonneg (by norm_num) (sepC_one _ _)
    have h2 : (0 : ℝ) ≤ Fintype.card Unit := Nat.cast_nonneg _
    rw [hB]
    nlinarith
  refine ⟨6 * (C₁ * 8 ^ 8 * B) + 144 * Real.pi * 8 ^ 8, by positivity, ?_⟩
  intro l w N J q a dp m hw hC hq0 hq D₀ kr hD₀ hkr i j hij D X e hD he he1 G Y hY hG hGd K lam M hM hlam
  have hX := hD.nonneg
  have hXY : 0 ≤ X * Y := mul_nonneg hX hY
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hhK : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  set θ := (1 / 2 : ℝ) ^ K + (1 + K) * e with hθ
  have hθ0 : 0 ≤ θ := by positivity
  -- the kernel without the quadratic phase
  have hmult : ∀ ξ, ∑ n ∈ N, ∑ ν ∈ ({0} : Finset ℝ), mw (q n * (ξ - ν)) ≤ B :=
    multiplicity (I := Unit) (H := 1) le_rfl (fun _ => 0) hq0 hq N (fun _ => {0})
      (fun n _ ν hν => by
        rw [mem_singleton.1 hν]
        exact cat_zero _ le_rfl)
      (fun n _ x hx y hy hxy => absurd ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm) hxy)
  have L1 : ∑ n ∈ N, ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t)
      (two i j (fun y => D (dp n + K) y) fun y => G n k y)‖ ≤
      6 * (C₁ * 8 ^ 8 * B) * D₀ * θ * (X * Y) := by
    have hB0 : 0 ≤ B := by linarith
    have h1 := hlin hq0 hC.disj (k := fun n _ k => ck (a n k) (q n) i j (kr n k)) (D := 8 ^ 8 * D₀)
      (by positivity) (fun n _ k => ck_MZ (hq0 n) hc.le hij (hkr n k)) hB0
      (F := fun n _ => D (dp n + K)) (G := G) (X := (K * e + 6 * (1 / 2) ^ K) * X) (Y := Y)
      (by positivity) hY (rowE_res hw hC hD he he1 K hB1) (hG (fun _ => {0}) B (by linarith) hmult)
    simp only [sum_singleton] at h1
    have hpt : ∀ n ∈ N, ∀ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t)
        (two i j (fun y => D (dp n + K) y) fun y => G n k y)‖ ≤
        (q n)⁻¹ * ‖cellForm (ck (a n k) (q n) i j (kr n k)) (a n k) (q n) 0
          (fun y => D (dp n + K) y) fun y => G n k y‖ := by
      intro n _ k _
      have hr := hq0 n
      have h2 := form_cell hr hc hij (hkr n k) 0 (lp_meas (D (dp n + K))) (lp_meas (G n k))
        (cl_int (a n k) (q n) (Lp.memLp _)) (cl_int (a n k) (q n) (Lp.memLp _))
      have e1 : (fun x t => kr n k x t * ee (0 * t)) = fun x t => kr n k x t := by
        funext x t
        have e2 : ee (0 * t) = 1 := by
          rw [zero_mul]
          unfold ee
          rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        rw [e2, mul_one]
      rw [e1, zero_div, neg_zero] at h2
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      set Z := ‖cellForm (ck (a n k) (q n) i j (kr n k)) (a n k) (q n) 0
        (fun y => D (dp n + K) y) fun y => G n k y‖ with hZ
      have hZ0 : 0 ≤ Z := norm_nonneg _
      have hg1 : |(gap i j)⁻¹| ≤ 1 := by
        rw [abs_inv]
        exact inv_le_one_of_one_le₀ (gap_abs hij)
      have hq1 : q n * (q n ^ 2)⁻¹ = (q n)⁻¹ := by
        have := hr.ne'
        first
          | (field_simp; done)
          | (field_simp; ring)
      calc q n * ((q n ^ 2)⁻¹ * |(gap i j)⁻¹| * Z) = q n * (q n ^ 2)⁻¹ * (|(gap i j)⁻¹| * Z) := by ring
        _ = (q n)⁻¹ * (|(gap i j)⁻¹| * Z) := by rw [hq1]
        _ ≤ (q n)⁻¹ * Z := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hZ0 hg1)
            (inv_nonneg.2 hr.le)
    refine (sum_le_sum fun n hn => sum_le_sum fun k hk => hpt n hn k hk).trans (h1.trans ?_)
    have h3 : (K * e + 6 * (1 / 2) ^ K) * X * Y ≤ 6 * θ * (X * Y) := by
      have h4 : K * e + 6 * (1 / 2 : ℝ) ^ K ≤ 6 * θ := by
        have h5 : 0 ≤ K * e := mul_nonneg hK0 he
        rw [hθ]
        linarith
      have h6 := mul_le_mul_of_nonneg_right h4 hXY
      linarith
    have h7 : 0 ≤ C₁ * (8 ^ 8 * D₀) * B := by positivity
    refine (mul_le_mul_of_nonneg_left h3 h7).trans (le_of_eq ?_)
    ring
  -- the difference kernel
  have L2 : ∑ n ∈ N, ∑ k ∈ J n, q n * ‖LocalForm.HI (q n)
      (fun x t => kr n k x t * (ee (lam * t ^ 2) - 1))
      (two i j (fun y => D (dp n + K) y) fun y => G n k y)‖ ≤
      144 * Real.pi * 8 ^ 8 * D₀ * M * θ * (X * Y) := by
    -- one depth
    have hdep : ∀ n ∈ N, ∑ k ∈ J n, q n * ‖LocalForm.HI (q n)
        (fun x t => kr n k x t * (ee (lam * t ^ 2) - 1))
        (two i j (fun y => D (dp n + K) y) fun y => G n k y)‖ ≤
        quadK D₀ lam (q n) * (6 * θ * X) * Y := by
      intro n hn
      have hr := hq0 n
      have hQ0 : 0 ≤ quadK D₀ lam (q n) := by
        unfold quadK
        positivity
      set S := ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t * (ee (lam * t ^ 2) - 1))
        (two i j (fun y => D (dp n + K) y) fun y => G n k y)‖ with hS
      have hS0 : 0 ≤ S := sum_nonneg fun k _ => mul_nonneg hr.le (norm_nonneg _)
      have hSM : ∀ M' : ℕ, S ≤ quadK D₀ lam (q n) * ((e * X + 6 * (1 / 2) ^ K * X +
          (((J n).card : ℝ) + 1) * X * (1 / 2) ^ (K + M')) * Y) := by
        intro M'
        set T : κ → ℝ := fun k => En (Cl (a n k) (q n))
          (fun y => (EE l w (dp n + K) (D (dp n + K)) : V2) y) +
            tailT l w D (a n k) (q n) (dp n) K M' X with hT
        have hT0 : ∀ k, 0 ≤ T k := fun k => add_nonneg (En_nonneg _ _) (tailT_nonneg D _ _ _ K M' hX)
        have h1 : ∀ k ∈ J n, q n * ‖LocalForm.HI (q n)
            (fun x t => kr n k x t * (ee (lam * t ^ 2) - 1))
            (two i j (fun y => D (dp n + K) y) fun y => G n k y)‖ ≤
            quadK D₀ lam (q n) * T k * En (Cl (a n k) (q n)) fun y => G n k y := by
          intro k hk
          refine quad_form hr hc hij (hkr n k) lam (D (dp n + K)) (G n k) (hT0 k) fun {A b} hb => ?_
          rw [hC.pos n hn k hk, hC.size n hn] at hb
          have h2 := pair_gen hw (dp n) K M' (m n k) hb hD
          rw [← hC.pos n hn k hk, ← hC.size n hn] at h2
          exact h2
        refine (sum_le_sum h1).trans ?_
        have h3 := cs_rows (J n) (w := fun _ => 1) (x := T)
          (y := fun k => En (Cl (a n k) (q n)) fun y => G n k y) (fun _ => zero_le_one) hT0
          (fun _ => En_nonneg _ _) (X := e * X + (6 * (1 / 2) ^ K * X +
            (((J n).card : ℝ) + 1) * ((1 / 2) ^ (K + M') * X))) (Y := Y) (by positivity) hY
          (by
            simp only [one_mul]
            exact energy_depth hC hD he he1 K M' n)
          (by
            exact le_trans (le_of_eq (sum_congr rfl fun k _ => (one_mul _).trans (En_sq _ _))) (hGd n hn))
        simp only [one_mul] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 hQ0
        rw [mul_sum] at h4
        refine le_trans (le_of_eq (sum_congr rfl fun k _ => mul_assoc _ _ _)) (h4.trans (le_of_eq ?_))
        ring
      -- letting `M'` tend to infinity
      have hlim : S ≤ quadK D₀ lam (q n) * ((e * X + 6 * (1 / 2) ^ K * X) * Y) := by
        have h1 : Tendsto (fun M' : ℕ => (1 / 2 : ℝ) ^ (K + M')) atTop (nhds 0) := by
          have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul ((1 / 2 : ℝ) ^ K)
          rw [mul_zero] at h2
          exact h2.congr fun M' => (pow_add _ _ _).symm
        have h3 := (((h1.const_mul ((((J n).card : ℝ) + 1) * X)).const_add
          (e * X + 6 * (1 / 2) ^ K * X)).mul_const Y).const_mul (quadK D₀ lam (q n))
        rw [mul_zero, add_zero] at h3
        exact ge_of_tendsto' h3 hSM
      refine hlim.trans ?_
      have h5 : (e * X + 6 * (1 / 2) ^ K * X) * Y ≤ 6 * θ * X * Y := by
        have h6 : e + 6 * (1 / 2 : ℝ) ^ K ≤ 6 * θ := by
          have h7 : 0 ≤ K * e := mul_nonneg hK0 he
          rw [hθ]
          linarith
        have h8 := mul_le_mul_of_nonneg_right h6 hXY
        linarith
      refine (mul_le_mul_of_nonneg_left h5 hQ0).trans (le_of_eq (by ring))
    refine (sum_le_sum hdep).trans ?_
    -- the sum over the scales
    have hgeo : ∑ n ∈ N, |lam| * q n ^ 2 ≤ 4 * M := by
      refine scale_geom (b := fun n => |lam| * q n ^ 2) (fun n => by positivity) (fun n => ?_) N hM hlam
      have h2 : q (n + 1) ^ 2 ≤ (q n / 2) ^ 2 := pow_le_pow_left₀ (hq0 _).le (hq n) 2
      have h3 : 0 ≤ |lam| * q n ^ 2 := by positivity
      calc |lam| * q (n + 1) ^ 2 ≤ |lam| * (q n / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = |lam| * q n ^ 2 / 4 := by ring
        _ ≤ |lam| * q n ^ 2 / 2 := by linarith
    have e1 : ∑ n ∈ N, quadK D₀ lam (q n) * (6 * θ * X) * Y =
        36 * Real.pi * 8 ^ 8 * D₀ * θ * (X * Y) * ∑ n ∈ N, |lam| * q n ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      unfold quadK
      ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans (le_of_eq (by ring))
  -- together
  have hsplit : ∀ n ∈ N, ∀ k ∈ J n, q n *
      ‖LocalForm.HI (q n) (fun x t => kr n k x t * ee (lam * t ^ 2))
        (two i j (fun y => D (dp n + K) y) fun y => G n k y)‖ ≤
      q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t)
        (two i j (fun y => D (dp n + K) y) fun y => G n k y)‖ +
      q n * ‖LocalForm.HI (q n) (fun x t => kr n k x t * (ee (lam * t ^ 2) - 1))
        (two i j (fun y => D (dp n + K) y) fun y => G n k y)‖ := by
    intro n _ k _
    have me : Measurable fun t : ℝ => ee (lam * t ^ 2) - 1 :=
      ((ee_continuous.comp (continuous_const.mul (continuous_id.pow 2))).sub continuous_const).measurable
    have k1 : Ker (a n k) (q n) (D₀ * 1) fun x t => kr n k x t := by
      have h1 := (hkr n k).ker (hq0 n) hc (q := fun _ => 1) measurable_const zero_le_one
        fun t _ => (norm_one).le
      simp only [mul_one] at h1 ⊢
      exact h1
    have k2 : Ker (a n k) (q n) (D₀ * 2) fun x t => kr n k x t * (ee (lam * t ^ 2) - 1) :=
      (hkr n k).ker (hq0 n) hc me zero_le_two fun t _ => (norm_sub_le _ _).trans (le_of_eq (by
        rw [ee_norm, norm_one]
        norm_num))
    have e1 : (fun x t => kr n k x t * ee (lam * t ^ 2)) = fun x t =>
        kr n k x t + kr n k x t * (ee (lam * t ^ 2) - 1) := by
      funext x t
      ring
    rw [e1, form_add k1 k2 hij (lp_meas _) (lp_meas _) (Lp.memLp _) (Lp.memLp _), ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hq0 n).le
  refine (sum_le_sum fun n hn => sum_le_sum fun k hk => hsplit n hn k hk).trans ?_
  simp only [sum_add_distrib]
  refine (add_le_add L1 L2).trans ?_
  have p1 : 0 ≤ 6 * (C₁ * 8 ^ 8 * B) * D₀ * M * θ * (X * Y) := by
    have hB0 : 0 ≤ B := by linarith
    positivity
  have p2 : 0 ≤ 144 * Real.pi * 8 ^ 8 * D₀ * θ * (X * Y) := by positivity
  have p3 : (6 * (C₁ * 8 ^ 8 * B) + 144 * Real.pi * 8 ^ 8) * D₀ * (1 + M) * θ * (X * Y) =
      6 * (C₁ * 8 ^ 8 * B) * D₀ * θ * (X * Y) + 144 * Real.pi * 8 ^ 8 * D₀ * M * θ * (X * Y) +
        (6 * (C₁ * 8 ^ 8 * B) * D₀ * M * θ * (X * Y) + 144 * Real.pi * 8 ^ 8 * D₀ * θ * (X * Y)) := by
    ring
  rw [p3]
  linarith

/-! ### The residuals of a predictor -/

section Predictor

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- Increments of nested projections are orthogonal: their square energies add up. -/
theorem proj_energy {P : ℕ → 𝓗 →ₗ[ℂ] 𝓗} (hP : Predictor.Nested P) (F : 𝓗) (L : ℕ) :
    ∑ h ∈ range L, ‖P (h + 1) F - P h F‖ ^ 2 ≤ ‖F‖ ^ 2 ∧ ‖P L F‖ ≤ ‖F‖ := by
  have hle : ∀ h, ‖P h F‖ ≤ ‖F‖ := by
    intro h
    have h1 : (‖P h F‖ : ℝ) ^ 2 = RCLike.re (inner ℂ F (P h F) : ℂ) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (P h F), hP.symm, hP.idem]
    have h2 : RCLike.re (inner ℂ F (P h F) : ℂ) ≤ ‖F‖ * ‖P h F‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    by_cases h0 : ‖P h F‖ = 0
    · rw [h0]
      exact norm_nonneg _
    · have h3 : 0 < ‖P h F‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  -- Pythagoras for one step
  have hstep : ∀ h, ‖P (h + 1) F - P h F‖ ^ 2 = ‖P (h + 1) F‖ ^ 2 - ‖P h F‖ ^ 2 := by
    intro h
    have h1 : (inner ℂ (P (h + 1) F) (P h F) : ℂ) = inner ℂ (P h F) (P h F) := by
      rw [hP.symm, hP.up, hP.symm h, hP.idem]
    have h2 := norm_sub_sq (𝕜 := ℂ) (P (h + 1) F) (P h F)
    rw [h1, inner_self_eq_norm_sq] at h2
    rw [h2]
    ring
  refine ⟨?_, hle L⟩
  rw [sum_congr rfl fun h _ => hstep h, sum_range_sub fun h => ‖P h F‖ ^ 2]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hle L) 2
  have h2 := sq_nonneg ‖P 0 F‖
  linarith

/-- **The residuals of a predictor.**  `𝓗` is the space of functions with private coordinates; `phys`
and `priv` are the physical coordinate and the private coordinate of the predictor, of norm at most
one; `P h` are the nested projections of the column family at depth `h`.

`col` states that the family contains the predictor column `Φ = (ψ̄, √ε e_p)` on every cell of depth `h`:
the residual `F - P_h F` is orthogonal to `Φ u` for every `u` constant on the cells.  `cst` states that the
private coordinate of a projection is constant on the cells.  The input has no private component.

Then the residuals `ψ (f - (P_h F)_phys)` satisfy `Res` with `X = 2‖F‖` and `e = √ε`: the identity
`E_h(ψ (f - (P_h F)_phys)) = √ε (P_h F)_p` is the predictor identity of the paper. -/
theorem res_of_predictor (l w : ℝ) {P : ℕ → 𝓗 →ₗ[ℂ] 𝓗} (hP : Predictor.Nested P)
    {phys priv : 𝓗 →ₗ[ℂ] V2} (hph : ∀ x, ‖phys x‖ ≤ ‖x‖) (hpr : ∀ x, ‖priv x‖ ≤ ‖x‖) {ψ : ℝ → ℂ}
    (hψ : Mult ψ) (F : 𝓗) {ε : ℝ} (hε : 0 ≤ ε)
    (col : ∀ h, ∀ u ∈ Uc l w h, inner ℂ (mulL hψ (phys (F - P h F))) u =
      inner ℂ (((Real.sqrt ε : ℝ) : ℂ) • priv (P h F)) u)
    (cst : ∀ h, priv (P h F) ∈ Uc l w h) :
    Res l w (fun h => mulL hψ (phys (F - P h F))) (2 * ‖F‖) (Real.sqrt ε) := by
  have hs := Real.sqrt_nonneg ε
  have hF := norm_nonneg F
  -- the predictor identity
  have hid : ∀ h, EE l w h (mulL hψ (phys (F - P h F))) = ((Real.sqrt ε : ℝ) : ℂ) • priv (P h F) :=
    fun h => EE_eq (Submodule.smul_mem _ _ (cst h)) fun u hu => by
      rw [inner_sub_left, col h u hu, sub_self]
  have hsn : ∀ x : V2, ‖((Real.sqrt ε : ℝ) : ℂ) • x‖ = Real.sqrt ε * ‖x‖ := fun x => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]
  have hinc : ∀ h, ‖mulL hψ (phys (F - P h F)) - mulL hψ (phys (F - P (h + 1) F))‖ ≤
      ‖P (h + 1) F - P h F‖ := by
    intro h
    rw [← map_sub, ← map_sub]
    have e : F - P h F - (F - P (h + 1) F) = P (h + 1) F - P h F := by abel
    rw [e]
    exact (mulL_norm hψ _).trans (hph _)
  have h2F : ‖F‖ ^ 2 ≤ (2 * ‖F‖) ^ 2 := pow_le_pow_left₀ hF (by linarith) 2
  refine ⟨fun L => ?_, fun L => ?_, fun h => ?_, fun h => ?_⟩
  · refine (sum_le_sum fun h _ => pow_le_pow_left₀ (norm_nonneg _) (hinc h) 2).trans ?_
    exact (proj_energy hP F L).1.trans h2F
  · have h1 : ∀ h ∈ range L, ‖EE l w (h + 1) (mulL hψ (phys (F - P (h + 1) F))) -
        EE l w h (mulL hψ (phys (F - P h F)))‖ ^ 2 ≤ Real.sqrt ε ^ 2 * ‖P (h + 1) F - P h F‖ ^ 2 := by
      intro h _
      rw [hid, hid, ← smul_sub, ← map_sub, hsn, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpr _) 2) (sq_nonneg _)
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, mul_pow]
    exact mul_le_mul_of_nonneg_left ((proj_energy hP F L).1.trans h2F) (sq_nonneg _)
  · show ‖EE l w h (mulL hψ (phys (F - P h F)))‖ ≤ _
    rw [hid, hsn]
    refine mul_le_mul_of_nonneg_left ((hpr _).trans ((proj_energy hP F h).2.trans ?_)) hs
    linarith
  · refine (mulL_norm hψ _).trans ((hph _).trans ((norm_sub_le _ _).trans ?_))
    linarith [(proj_energy hP F h).2]

/-- **The hypothesis `col` from the predictor column.**  `Co u` is the function `Φ u`, where `Φ` is the
column `(ψ̄, √ε e_p)`: its pairing with `x` is `⟨ψ x_phys, u⟩ + √ε ⟨x_priv, u⟩`.  If `Φ u` belongs to the
range of `P h` for all `u` constant on the cells of depth `h`, and the input has no private component,
then `col` holds. -/
theorem col_of_column (l w : ℝ) {P : ℕ → 𝓗 →ₗ[ℂ] 𝓗} (hP : Predictor.Nested P)
    {phys priv : 𝓗 →ₗ[ℂ] V2} {ψ : ℝ → ℂ} (hψ : Mult ψ) (F : 𝓗) (hF : priv F = 0) {ε : ℝ} (Co : V2 → 𝓗)
    (hCo : ∀ x u, inner ℂ x (Co u) = (inner ℂ (mulL hψ (phys x)) u : ℂ) +
      inner ℂ (((Real.sqrt ε : ℝ) : ℂ) • priv x) u)
    (hr : ∀ h, ∀ u ∈ Uc l w h, P h (Co u) = Co u) (h : ℕ) (u : V2) (hu : u ∈ Uc l w h) :
    (inner ℂ (mulL hψ (phys (F - P h F))) u : ℂ) =
      inner ℂ (((Real.sqrt ε : ℝ) : ℂ) • priv (P h F)) u := by
  have h1 : (inner ℂ (F - P h F) (Co u) : ℂ) = 0 := by
    rw [inner_sub_left, hP.symm, hr h u hu, sub_self]
  rw [hCo] at h1
  have h2 : priv (F - P h F) = -priv (P h F) := by rw [map_sub, hF, zero_sub]
  rw [h2, smul_neg, inner_neg_left] at h1
  exact add_neg_eq_zero.1 h1

end Predictor

/-! ### Sequential replacement -/

/-- **Rolling differences are energy sequences** (sequential replacement, p. 33): the differences
`P_{h+K} F - P_h F`, read at the depths of the scales, have square energy at most `(K ‖F‖)²`. -/
theorem rolling_energy {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {P : ℕ → 𝓗 →ₗ[ℂ] 𝓗} (hP : Predictor.Nested P) (F : 𝓗) (N : Finset ℤ) {dp : ℤ → ℕ}
    (inj : ∀ n ∈ N, ∀ n' ∈ N, dp n = dp n' → n = n') (K : ℕ) :
    ∑ n ∈ N, ‖P (dp n + K) F - P (dp n) F‖ ^ 2 ≤ (K * ‖F‖) ^ 2 := by
  classical
  have h1 : ∀ n, ‖P (dp n + K) F - P (dp n) F‖ ≤
      ∑ o ∈ range K, ‖P (dp n + o + 1) F - P (dp n + o) F‖ := by
    intro n
    have h2 : P (dp n + K) F - P (dp n) F = ∑ o ∈ range K, (P (dp n + o + 1) F - P (dp n + o) F) :=
      (sum_range_sub (fun o => P (dp n + o) F) K).symm
    rw [h2]
    exact norm_sum_le _ _
  refine (sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (h1 n) 2).trans ?_
  have h3 := mink N (f := fun o n => ‖P (dp n + o + 1) F - P (dp n + o) F‖) (b := fun _ => ‖F‖)
    (fun _ _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun o => ?_) K
  · refine h3.trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  · have hinj : ∀ n ∈ N, ∀ n' ∈ N, dp n + o = dp n' + o → n = n' := fun n hn n' hn' h =>
      inj n hn n' hn' (Nat.add_right_cancel h)
    have h4 : ∑ n ∈ N, ‖P (dp n + o + 1) F - P (dp n + o) F‖ ^ 2 =
        ∑ h ∈ N.image fun n => dp n + o, ‖P (h + 1) F - P h F‖ ^ 2 :=
      (sum_image (f := fun h => ‖P (h + 1) F - P h F‖ ^ 2) fun n hn n' hn' h =>
        hinj n hn n' hn' h).symm
    rw [h4]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun h hh => mem_range.2 ?_) fun _ _ _ => sq_nonneg _)
      (proj_energy hP F ((N.image fun n => dp n + o).sup id + 1)).1
    exact Nat.lt_succ_of_le (le_sup (f := id) hh)

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.3 (p. 32): the concrete column spaces

The columns are vector-valued functions `Φ i` on the root interval `I = [l, l + w)`, with values in
`ℂ^{1+d}`: the zeroth coordinate is physical, the others are private.  At depth `h` the family on the cell
with index `m` is selected by `mask h m`, and the families are inherited by the children.

* `nested_of_mono` — projections on increasing subspaces are nested;
* `cooL` — a coordinate, extended by zero;
* `PP` — the direct sum of the local projections at depth `h`, as the projection on the closed span of all
  selected columns cut to the cells; `PP_nested`;
* `PCol` — the predictor column `(ψ̄, √ε e_p)`; `pcol_birth`: birth-supported private columns are of this
  form;
* **`res_columns`** — the residuals satisfy the hypotheses `Res` of estimate (7);
* **`local_proj`** — on a cell, `PP h` is the project's local projection `columnProjection` of the masked
  columns.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction

noncomputable section

/-! ### Nested projections -/

/-- **Projections on increasing subspaces are nested.** -/
theorem nested_of_mono {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (W : ℕ → Submodule ℂ 𝓗) [∀ h, (W h).HasOrthogonalProjection] (hW : ∀ h, W h ≤ W (h + 1)) :
    Predictor.Nested fun h => ((W h).starProjection : 𝓗 →ₗ[ℂ] 𝓗) := by
  have hmem : ∀ h x, (W h).starProjection x ∈ W h := fun h x => Submodule.starProjection_apply_mem (W h) x
  have hself : ∀ h {x}, x ∈ W h → (W h).starProjection x = x := fun h _ hx =>
    Submodule.starProjection_eq_self_iff.2 hx
  have hsymm : ∀ h x y, inner ℂ ((W h).starProjection x) y = inner ℂ x ((W h).starProjection y) :=
    fun h x y => Submodule.inner_starProjection_left_eq_right (W h) x y
  refine ⟨hsymm, fun h x => hself h (hmem h x), fun h x => ?_, fun h x => hself (h + 1) (hW h (hmem h x))⟩
  show (W h).starProjection ((W (h + 1)).starProjection x) = (W h).starProjection x
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hmem h x) fun y hy => ?_
  have h1 : inner ℂ ((W (h + 1)).starProjection x) y = inner ℂ x y := by
    rw [hsymm, hself (h + 1) (hW h hy)]
  have h2 : inner ℂ ((W h).starProjection x) y = inner ℂ x y := by rw [hsymm, hself h hy]
  rw [inner_sub_left, h1, h2, sub_self]

/-! ### Coordinates -/

/-- The root interval. -/
abbrev Ro (l w : ℝ) : Set ℝ := Set.Ico l (l + w)

/-- Vector-valued `L²` on the root. -/
abbrev LV (d : ℕ) (l w : ℝ) : Type := Lp (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Ro l w))

/-- The coordinate `j`. -/
def prj (d : ℕ) (j : Fin (d + 1)) : ColumnValue d →L[ℂ] ℂ := EuclideanSpace.proj j

/-- **A coordinate**, extended by zero. -/
def cooL (l w : ℝ) (d : ℕ) (j : Fin (d + 1)) : LV d l w →L[ℂ] V2 :=
  (extL (measurableSet_Ico : MeasurableSet (Ro l w))).comp
    ((prj d j).compLpL 2 ((volume : Measure ℝ).restrict (Ro l w)))

theorem cooL_zero (l w : ℝ) (d : ℕ) :
    cooL l w d 0 = physL (measurableSet_Ico : MeasurableSet (Ro l w)) d := rfl

variable {d : ℕ} {l w : ℝ}

theorem cooL_ae (j : Fin (d + 1)) (g : LV d l w) :
    ∀ᵐ x ∂(volume : Measure ℝ), cooL l w d j g x = (Ro l w).indicator (fun x => g x j) x := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  set h := (prj d j).compLpL 2 ((volume : Measure ℝ).restrict (Ro l w)) g with hh
  have h1 := (ae_restrict_iff' hI).1
    ((prj d j).coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ).restrict (Ro l w)) g)
  filter_upwards [ext_ae hI h, h1] with x a1 a2
  show (ext_mem hI h).toLp ((Ro l w).indicator fun x => h x) x = _
  rw [a1]
  by_cases hx : x ∈ Ro l w
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact a2 hx
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

theorem cooL_norm (j : Fin (d + 1)) (g : LV d l w) : ‖cooL l w d j g‖ ≤ ‖g‖ := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  set h := (prj d j).compLpL 2 ((volume : Measure ℝ).restrict (Ro l w)) g with hh
  have h1 : ‖extLin hI h‖ ≤ ‖h‖ := (ext_norm hI h).trans (le_of_eq (one_mul _))
  refine le_trans h1 (Lp.norm_le_norm_of_ae_le ?_)
  filter_upwards [(prj d j).coeFn_compLpL (p := 2)
    (μ := (volume : Measure ℝ).restrict (Ro l w)) g] with x hx
  have h2 : h x = g x j := hx
  rw [h2]
  exact PiLp.norm_apply_le (g x) j

/-! ### Cutting vector-valued functions -/

/-- Restriction to a set as a linear map. -/
def rrLin {A : Set ℝ} (hA : MeasurableSet A) : LV d l w →ₗ[ℂ] LV d l w where
  toFun F := restrictL2 _ A hA F
  map_add' F G := by
    refine Lp.ext ?_
    filter_upwards [restrict_ae _ A hA (F + G), restrict_ae _ A hA F, restrict_ae _ A hA G,
      Lp.coeFn_add F G, Lp.coeFn_add (restrictL2 _ A hA F) (restrictL2 _ A hA G)]
      with x a1 a2 a3 a4 a5
    rw [a1, a5, Pi.add_apply, a2, a3]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, a4]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero]
  map_smul' c F := by
    refine Lp.ext ?_
    filter_upwards [restrict_ae _ A hA (c • F), restrict_ae _ A hA F, Lp.coeFn_smul c F,
      Lp.coeFn_smul c (restrictL2 _ A hA F)] with x a1 a2 a3 a4
    rw [a1, RingHom.id_apply, a4, Pi.smul_apply, a2]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, a3]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

theorem rr_norm {A : Set ℝ} (hA : MeasurableSet A) (F : LV d l w) : ‖rrLin hA F‖ ≤ 1 * ‖F‖ := by
  rw [one_mul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [restrict_ae _ A hA F] with x hx
  show ‖restrictL2 _ A hA F x‖ ≤ ‖F x‖
  rw [hx]
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

/-- **Restriction to a set.** -/
def RR {A : Set ℝ} (hA : MeasurableSet A) : LV d l w →L[ℂ] LV d l w :=
  (rrLin hA).mkContinuous 1 (rr_norm hA)

theorem RR_ae {A : Set ℝ} (hA : MeasurableSet A) (F : LV d l w) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), RR hA F x = A.indicator (fun x => F x) x :=
  restrict_ae _ A hA F

theorem RR_symm {A : Set ℝ} (hA : MeasurableSet A) (F G : LV d l w) :
    inner ℂ (RR hA F) G = inner ℂ F (RR hA G) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [RR_ae hA F, RR_ae hA G] with x h1 h2
  rw [h1, h2]
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, inner_zero_left, inner_zero_right]

/-! ### The column spaces -/

/-- The cell with index `m` at depth `h`. -/
def cS (l w : ℝ) (h : ℕ) (m : ℤ) : Set ℝ := {x | gi l w h x = m}

theorem cS_meas (l w : ℝ) (h : ℕ) (m : ℤ) : MeasurableSet (cS l w h m) :=
  gi_measurable l w h (measurableSet_singleton m)

variable {Φ : Fin d → ℝ → ColumnValue d}
  (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w)))

/-- A column cut to a cell. -/
def gen (h : ℕ) (m : ℤ) (i : Fin d) : LV d l w :=
  ((hΦ i).indicator (cS_meas l w h m).nullMeasurableSet).toLp ((cS l w h m).indicator (Φ i))

theorem gen_ae (h : ℕ) (m : ℤ) (i : Fin d) : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)),
    gen hΦ h m i x = (cS l w h m).indicator (Φ i) x :=
  ((hΦ i).indicator (cS_meas l w h m).nullMeasurableSet).coeFn_toLp

variable (mask : ℕ → ℤ → Finset (Fin d))

/-- The span of the selected columns at depth `h`. -/
def Wo (h : ℕ) : Submodule ℂ (LV d l w) :=
  Submodule.span ℂ {c | ∃ m, ∃ i ∈ mask h m, c = gen hΦ h m i}

/-- Its closure. -/
def Wc (h : ℕ) : Submodule ℂ (LV d l w) := (Wo hΦ mask h).topologicalClosure

instance (h : ℕ) : CompleteSpace (Wc hΦ mask h) :=
  inferInstanceAs (CompleteSpace (Wo hΦ mask h).topologicalClosure)

/-- **The direct sum of the local projections at depth `h`.** -/
def PP (h : ℕ) : LV d l w →L[ℂ] LV d l w := (Wc hΦ mask h).starProjection

theorem PP_mem (h : ℕ) (F : LV d l w) : PP hΦ mask h F ∈ Wc hΦ mask h :=
  Submodule.starProjection_apply_mem (Wc hΦ mask h) F

theorem PP_symm (h : ℕ) (F G : LV d l w) :
    inner ℂ (PP hΦ mask h F) G = inner ℂ F (PP hΦ mask h G) :=
  Submodule.inner_starProjection_left_eq_right (Wc hΦ mask h) F G

theorem PP_self {h : ℕ} {F : LV d l w} (hF : F ∈ Wc hΦ mask h) : PP hΦ mask h F = F :=
  Submodule.starProjection_eq_self_iff.2 hF

variable {mask}

theorem gen_mem {h : ℕ} {m : ℤ} {i : Fin d} (hi : i ∈ mask h m) :
    gen hΦ h m i ∈ Wc hΦ mask h :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, i, hi, rfl⟩)

/-- A cell is the union of its two children. -/
theorem gen_split (hw : 0 < w) (h : ℕ) (m : ℤ) (i : Fin d) :
    gen hΦ h m i = gen hΦ (h + 1) (2 * m) i + gen hΦ (h + 1) (2 * m + 1) i := by
  refine Lp.ext ?_
  filter_upwards [gen_ae hΦ h m i, gen_ae hΦ (h + 1) (2 * m) i, gen_ae hΦ (h + 1) (2 * m + 1) i,
    Lp.coeFn_add (gen hΦ (h + 1) (2 * m) i) (gen hΦ (h + 1) (2 * m + 1) i)] with x a1 a2 a3 a4
  rw [a1, a4, Pi.add_apply, a2, a3]
  have h1 := gi_half (l := l) hw h x
  have e1 : ∀ (h' : ℕ) (k : ℤ), x ∈ cS l w h' k ↔ gi l w h' x = k := fun _ _ => Iff.rfl
  by_cases c0 : gi l w (h + 1) x = 2 * m
  · have h2 : gi l w h x = m := by omega
    have h3 : ¬ gi l w (h + 1) x = 2 * m + 1 := by omega
    rw [Set.indicator_of_mem ((e1 _ _).2 h2), Set.indicator_of_mem ((e1 _ _).2 c0),
      Set.indicator_of_notMem fun hx => h3 ((e1 _ _).1 hx), add_zero]
  · by_cases c1 : gi l w (h + 1) x = 2 * m + 1
    · have h2 : gi l w h x = m := by omega
      rw [Set.indicator_of_mem ((e1 _ _).2 h2), Set.indicator_of_notMem fun hx => c0 ((e1 _ _).1 hx),
        Set.indicator_of_mem ((e1 _ _).2 c1), zero_add]
    · have h2 : ¬ gi l w h x = m := by omega
      rw [Set.indicator_of_notMem fun hx => h2 ((e1 _ _).1 hx),
        Set.indicator_of_notMem fun hx => c0 ((e1 _ _).1 hx),
        Set.indicator_of_notMem fun hx => c1 ((e1 _ _).1 hx), add_zero]

/-- **Inherited families give increasing spaces.** -/
theorem Wc_mono (hw : 0 < w) (hin : ∀ h m, mask h (m / 2) ⊆ mask (h + 1) m) (h : ℕ) :
    Wc hΦ mask h ≤ Wc hΦ mask (h + 1) := by
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro c ⟨m, i, hi, rfl⟩
  have h0 : (2 * m) / 2 = m := by omega
  have h1 : (2 * m + 1) / 2 = m := by omega
  have i0 : i ∈ mask (h + 1) (2 * m) := hin h (2 * m) (by rw [h0]; exact hi)
  have i1 : i ∈ mask (h + 1) (2 * m + 1) := hin h (2 * m + 1) (by rw [h1]; exact hi)
  show gen hΦ h m i ∈ Wo hΦ mask (h + 1)
  rw [gen_split hΦ hw]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨2 * m, i, i0, rfl⟩)
    (Submodule.subset_span ⟨2 * m + 1, i, i1, rfl⟩)

theorem PP_nested (hw : 0 < w) (hin : ∀ h m, mask h (m / 2) ⊆ mask (h + 1) m) :
    Predictor.Nested fun h => (PP hΦ mask h : LV d l w →ₗ[ℂ] LV d l w) :=
  nested_of_mono (Wc hΦ mask) (Wc_mono hΦ hw hin)

/-! ### The predictor column -/

/-- **The predictor column** with label `p`: on the root it is `(ψ̄, √ε e_p)`, and the other columns have no
component in the private direction `p`. -/
structure PCol (l w : ℝ) (Φ : Fin d → ℝ → ColumnValue d) (p : Fin d) (ψ : ℝ → ℂ) (ε : ℝ) : Prop where
  phys : ∀ x ∈ Ro l w, Φ p x 0 = (starRingEnd ℂ) (ψ x)
  self : ∀ x ∈ Ro l w, Φ p x p.succ = ((Real.sqrt ε : ℝ) : ℂ)
  other : ∀ x ∈ Ro l w, ∀ j, j ≠ p → Φ p x j.succ = 0
  cross : ∀ x ∈ Ro l w, ∀ i, i ≠ p → Φ i x p.succ = 0

/-- Birth-supported private columns: `p` is born on the whole root, with physical coordinate `ψ̄` and
private weight `√ε`. -/
theorem pcol_birth {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {a : Fin d → ℝ} {p : Fin d} {ψ : ℝ → ℂ}
    {ε : ℝ} (hb : Ro l w ⊆ birth p) (hφ : ∀ x ∈ Ro l w, φ x p = (starRingEnd ℂ) (ψ x))
    (ha : a p = Real.sqrt ε) : PCol l w (birthColumn birth φ a) p ψ ε where
  phys := fun x hx => by
    rw [birth_column_on birth φ a p x (hb hx)]
    show φ x p = _
    exact hφ x hx
  self := fun x hx => by
    rw [birth_column_on birth φ a p x (hb hx)]
    show (if p = p then (a p : ℂ) else 0) = _
    rw [if_pos rfl, ha]
  other := fun x hx j hj => by
    rw [birth_column_on birth φ a p x (hb hx)]
    show (if j = p then (a p : ℂ) else 0) = 0
    rw [if_neg hj]
  cross := fun x _ i hi => by
    by_cases h : x ∈ birth i
    · rw [birth_column_on birth φ a i x h]
      show (if p = i then (a i : ℂ) else 0) = 0
      rw [if_neg (Ne.symm hi)]
    · rw [birth_column_off birth φ a i x h]
      rfl

/-- The root is the cell of index `0` at depth `0`. -/
theorem root_iff (hw : 0 < w) (x : ℝ) : x ∈ Ro l w ↔ gi l w 0 x = 0 := by
  rw [gi_iff hw]
  have e : gs w 0 = w := by
    unfold gs
    rw [pow_zero, div_one]
  rw [e, Int.cast_zero, zero_mul, add_zero]

/-- The indices of the cells in the root. -/
theorem root_index (hw : 0 < w) (h : ℕ) {x : ℝ} (hx : x ∈ Ro l w) :
    gi l w h x ∈ Finset.Ico (0 : ℤ) (2 ^ h) := by
  have hp := gs_pos hw h
  have e : (2 : ℝ) ^ h * gs w h = w := by
    unfold gs
    exact mul_div_cancel₀ w (pow_ne_zero h two_ne_zero)
  refine Finset.mem_Ico.2 ⟨Int.floor_nonneg.2 (div_nonneg (by linarith [hx.1]) hp.le), Int.floor_lt.2 ?_⟩
  push_cast
  rw [div_lt_iff₀ hp, e]
  linarith [hx.2]

variable {p : Fin d} {ψ : ℝ → ℂ} {ε : ℝ}

/-- **Private coordinates of projections are constant on the cells.** -/
theorem priv_cst (hw : 0 < w) (hP : PCol l w Φ p ψ ε) (h : ℕ) (F : LV d l w) :
    cooL l w d p.succ (PP hΦ mask h F) ∈ Uc l w h := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  have hgen : Wo hΦ mask h ≤ (Uo l w h).comap (cooL l w d p.succ : LV d l w →ₗ[ℂ] V2) := by
    refine Submodule.span_le.2 ?_
    rintro c ⟨m, i, _, rfl⟩
    obtain ⟨ρ, hρ⟩ := gi_dep (l := l) hw (Nat.zero_le h)
    show cooL l w d p.succ (gen hΦ h m i) ∈ Uo l w h
    refine ⟨fun k => if ρ k = 0 then (if k = m then (if i = p then ((Real.sqrt ε : ℝ) : ℂ) else 0) else 0)
      else 0, ?_⟩
    filter_upwards [cooL_ae p.succ (gen hΦ h m i), (ae_restrict_iff' hI).1 (gen_ae hΦ h m i)] with x a1 a2
    rw [a1]
    show _ = if ρ (gi l w h x) = 0 then (if gi l w h x = m then
      (if i = p then ((Real.sqrt ε : ℝ) : ℂ) else 0) else 0) else 0
    rw [← hρ x]
    by_cases hx : x ∈ Ro l w
    · rw [Set.indicator_of_mem hx, if_pos ((root_iff hw x).1 hx), a2 hx]
      by_cases hm : gi l w h x = m
      · have hm' : x ∈ cS l w h m := hm
        rw [Set.indicator_of_mem hm', if_pos hm]
        by_cases hi : i = p
        · rw [if_pos hi, hi]
          exact hP.self x hx
        · rw [if_neg hi]
          exact hP.cross x hx i hi
      · have hm' : x ∉ cS l w h m := hm
        rw [Set.indicator_of_notMem hm', if_neg hm]
        rfl
    · rw [Set.indicator_of_notMem hx, if_neg fun e => hx ((root_iff hw x).2 e)]
  exact map_mem_closure (cooL l w d p.succ).continuous (PP_mem hΦ mask h F) fun y hy => hgen hy

/-- The pairing with the predictor column times a function constant on the cells. -/
theorem col_pair (hw : 0 < w) (hP : PCol l w Φ p ψ ε) (hψ : Mult ψ) (h : ℕ)
    (hp : ∀ m, p ∈ mask h m) {u : V2} (hu : u ∈ Uo l w h) : ∃ c ∈ Wc hΦ mask h, ∀ X : LV d l w,
      (inner ℂ X c : ℂ) = inner ℂ (mulL hψ (cooL l w d 0 X)) u +
        inner ℂ (((Real.sqrt ε : ℝ) : ℂ) • cooL l w d p.succ X) u := by
  classical
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  obtain ⟨f, hf⟩ := hu
  set R := Finset.Ico (0 : ℤ) (2 ^ h) with hR
  set c : LV d l w := ∑ m ∈ R, f m • gen hΦ h m p with hc
  refine ⟨c, Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (gen_mem hΦ (hp m)), fun X => ?_⟩
  -- the function `c` is `u Φ_p` on the root
  have hsum : ∀ S : Finset ℤ, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)),
      (∑ m ∈ S, f m • gen hΦ h m p : LV d l w) x = ∑ m ∈ S, f m • (cS l w h m).indicator (Φ p) x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Ro l w))] with x hx
      rw [Finset.sum_empty, Finset.sum_empty, hx]
      rfl
    | insert m S hm ih =>
      filter_upwards [ih, gen_ae hΦ h m p, Lp.coeFn_smul (f m) (gen hΦ h m p),
        Lp.coeFn_add (f m • gen hΦ h m p) (∑ m ∈ S, f m • gen hΦ h m p)] with x a1 a2 a3 a4
      rw [Finset.sum_insert hm, Finset.sum_insert hm, a4, Pi.add_apply, a3, Pi.smul_apply, a2, a1]
  have hcx : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ro l w → c x = u x • Φ p x := by
    filter_upwards [(ae_restrict_iff' hI).1 (hsum R), hf] with x a1 a2 hx
    rw [a1 hx, a2, Finset.sum_eq_single (gi l w h x)]
    · have h1 : x ∈ cS l w h (gi l w h x) := rfl
      rw [Set.indicator_of_mem h1]
    · intro m _ hm
      have h1 : x ∉ cS l w h m := fun e => hm (Eq.symm e)
      rw [Set.indicator_of_notMem h1, smul_zero]
    · exact fun h1 => absurd (root_index hw h hx) h1
  rw [← inner_add_left, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_indicator hI]
  refine integral_congr_ae ?_
  filter_upwards [hcx, mulL_ae hψ (cooL l w d 0 X), cooL_ae 0 X, cooL_ae p.succ X,
    Lp.coeFn_smul ((Real.sqrt ε : ℝ) : ℂ) (cooL l w d p.succ X),
    Lp.coeFn_add (mulL hψ (cooL l w d 0 X)) (((Real.sqrt ε : ℝ) : ℂ) • cooL l w d p.succ X)]
    with x a1 a2 a3 a4 a5 a6
  rw [a6, Pi.add_apply, a2, a3, a5, Pi.smul_apply, a4]
  by_cases hx : x ∈ Ro l w
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, a1 hx,
      PiLp.inner_apply, Fin.sum_univ_succ, Finset.sum_eq_single p]
    · show inner ℂ (X x 0) (u x * Φ p x 0) + inner ℂ (X x p.succ) (u x * Φ p x p.succ) =
        inner ℂ (ψ x * X x 0 + ((Real.sqrt ε : ℝ) : ℂ) * X x p.succ) (u x)
      rw [hP.phys x hx, hP.self x hx, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply, map_add,
        map_mul, map_mul, Complex.conj_ofReal]
      ring
    · intro j _ hj
      show inner ℂ (X x j.succ) (u x * Φ p x j.succ) = 0
      rw [hP.other x hx j hj, mul_zero, inner_zero_right]
    · exact fun h1 => absurd (Finset.mem_univ p) h1
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero,
      smul_zero, add_zero, inner_zero_left]

/-- **The residuals of the column spaces satisfy the hypotheses of estimate (7).**  The families are
inherited, contain the predictor column `p` everywhere, and the input `F` has no component in the
private direction `p`. -/
theorem res_columns (hw : 0 < w) (hin : ∀ h m, mask h (m / 2) ⊆ mask (h + 1) m)
    (hP : PCol l w Φ p ψ ε) (hp : ∀ h m, p ∈ mask h m) (hψ : Mult ψ) (hε : 0 ≤ ε) (F : LV d l w)
    (hF : cooL l w d p.succ F = 0) :
    Res l w (fun h => mulL hψ (cooL l w d 0 (F - PP hΦ mask h F))) (2 * ‖F‖) (Real.sqrt ε) := by
  refine res_of_predictor l w (PP_nested hΦ hw hin) (phys := (cooL l w d 0 : LV d l w →ₗ[ℂ] V2))
    (priv := (cooL l w d p.succ : LV d l w →ₗ[ℂ] V2)) (cooL_norm 0) (cooL_norm p.succ) hψ F hε ?_
    (fun h => priv_cst hΦ hw hP h F)
  intro h u hu
  -- both sides are continuous in `u`
  have hcl : IsClosed {u : V2 | (inner ℂ (mulL hψ (cooL l w d 0 (F - PP hΦ mask h F))) u : ℂ) =
      inner ℂ (((Real.sqrt ε : ℝ) : ℂ) • cooL l w d p.succ (PP hΦ mask h F)) u} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  refine closure_minimal (fun u hu => ?_) hcl hu
  obtain ⟨c, hcW, hc⟩ := col_pair hΦ hw hP hψ h (hp h) hu
  have h1 : (inner ℂ (F - PP hΦ mask h F) c : ℂ) = 0 := by
    rw [inner_sub_left, PP_symm, PP_self hΦ mask hcW, sub_self]
  rw [hc] at h1
  have h2 : cooL l w d p.succ (F - PP hΦ mask h F) = -cooL l w d p.succ (PP hΦ mask h F) := by
    rw [map_sub, hF, zero_sub]
  rw [h2, smul_neg, inner_neg_left] at h1
  exact add_neg_eq_zero.1 h1

/-! ### The local projections of the project -/

/-- **On a cell, `PP h` is the local projection on the masked columns.**  `A` is any measurable set which
agrees with the cell `m` on the root. -/
theorem local_proj {h : ℕ} {m : ℤ} {A : Set ℝ} (hA : MeasurableSet A)
    (hAm : ∀ x ∈ Ro l w, x ∈ A ↔ gi l w h x = m) (Mk : ℕ → Finset (Fin d)) (k : ℕ)
    (hM : Mk k = mask h m) (F : LV d l w) :
    columnProjection (localColumns ((volume : Measure ℝ).restrict (Ro l w)) A hA Mk Φ hΦ k) F =
      RR hA (PP hΦ mask h F) := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  set lc := localColumns ((volume : Measure ℝ).restrict (Ro l w)) A hA Mk Φ hΦ k with hlc
  -- the local columns
  have hcol : ∀ i, lc i = if i ∈ mask h m then gen hΦ h m i else 0 := by
    intro i
    refine Lp.ext ?_
    have h1 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), lc i x = stageMasked A (Mk k) Φ i x :=
      (masked_memLp ((volume : Measure ℝ).restrict (Ro l w)) A hA (Mk k) Φ hΦ i).coeFn_toLp
    filter_upwards [h1, gen_ae hΦ h m i, ae_restrict_mem hI,
      Lp.coeFn_zero (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Ro l w))] with x a1 a2 a3 a4
    rw [a1]
    unfold stageMasked
    rw [hM]
    by_cases hi : i ∈ mask h m
    · rw [if_pos hi, if_pos hi, a2]
      by_cases hx : x ∈ A
      · have h2 : x ∈ cS l w h m := (hAm x a3).1 hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem h2]
      · have h2 : x ∉ cS l w h m := fun e => hx ((hAm x a3).2 e)
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem h2]
    · rw [if_neg hi, if_neg hi, a4]
  -- the restriction of the generators
  have hres : ∀ m' i, RR hA (gen hΦ h m' i) = if m' = m then gen hΦ h m i else 0 := by
    intro m' i
    refine Lp.ext ?_
    filter_upwards [RR_ae hA (gen hΦ h m' i), gen_ae hΦ h m' i, gen_ae hΦ h m i, ae_restrict_mem hI,
      Lp.coeFn_zero (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Ro l w))] with x a1 a2 a3 a4 a5
    rw [a1]
    by_cases hx : x ∈ A
    · have hg : gi l w h x = m := (hAm x a4).1 hx
      rw [Set.indicator_of_mem hx, a2]
      by_cases hm : m' = m
      · rw [if_pos hm, a3, hm]
      · have h2 : x ∉ cS l w h m' := fun e => hm (e.symm.trans hg)
        rw [if_neg hm, a5, Set.indicator_of_notMem h2]
        rfl
    · have h2 : x ∉ cS l w h m := fun e => hx ((hAm x a4).2 e)
      rw [Set.indicator_of_notMem hx]
      by_cases hm : m' = m
      · rw [if_pos hm, a3, Set.indicator_of_notMem h2]
      · rw [if_neg hm, a5]
        rfl
  unfold columnProjection
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy => ?_
  · -- the restriction of the projection lies in the local span
    have hle : Wo hΦ mask h ≤ (columnSpan lc).comap ((RR hA : LV d l w →L[ℂ] LV d l w) : LV d l w →ₗ[ℂ] LV d l w) := by
      refine Submodule.span_le.2 ?_
      rintro c ⟨m', i, hi, rfl⟩
      show RR hA (gen hΦ h m' i) ∈ columnSpan lc
      rw [hres]
      by_cases hm : m' = m
      · rw [if_pos hm]
        have h3 : i ∈ mask h m := hm ▸ hi
        refine Submodule.subset_span ⟨i, ?_⟩
        rw [hcol, if_pos h3]
      · rw [if_neg hm]
        exact Submodule.zero_mem _
    have hcl : IsClosed (columnSpan lc : Set (LV d l w)) :=
      Submodule.closed_of_finiteDimensional _
    have h3 := map_mem_closure (t := (columnSpan lc : Set (LV d l w))) (RR hA).continuous (PP_mem hΦ mask h F) fun y hy => hle hy
    exact hcl.closure_subset h3
  · -- orthogonality to the local columns
    refine Submodule.span_induction (p := fun y _ => (inner ℂ (F - RR hA (PP hΦ mask h F)) y : ℂ) = 0)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      rw [hcol]
      by_cases hi : i ∈ mask h m
      · rw [if_pos hi, inner_sub_left, RR_symm, hres, if_pos rfl, PP_symm,
          PP_self hΦ mask (gen_mem hΦ hi), sub_self]
      · rw [if_neg hi, inner_zero_right]
    · exact inner_zero_right _
    · intro y z _ _ h1 h2
      rw [inner_add_right, h1, h2, add_zero]
    · intro c y _ h1
      rw [inner_smul_right, h1, mul_zero]

/-- The coordinates of a restriction. -/
theorem coo_cut (hw : 0 < w) {h : ℕ} {m : ℤ} {A : Set ℝ} (hA : MeasurableSet A)
    (hAm : ∀ x ∈ Ro l w, x ∈ A ↔ gi l w h x = m) (j : Fin (d + 1)) (F : LV d l w) :
    cooL l w d j (RR hA F) = Xc (l + m * gs w h) (gs w h) (cooL l w d j F) := by
  have hI : MeasurableSet (Ro l w) := measurableSet_Ico
  refine Lp.ext ?_
  filter_upwards [cooL_ae j (RR hA F), cooL_ae j F, Xc_ae (l + m * gs w h) (gs w h) (cooL l w d j F),
    (ae_restrict_iff' hI).1 (RR_ae hA F), ae_ne_pt (l + m * gs w h)] with x a1 a2 a3 a4 a5
  rw [a1, a3]
  by_cases hx : x ∈ Ro l w
  · rw [Set.indicator_of_mem hx, a4 hx]
    by_cases hxA : x ∈ A
    · have h1 := (mem_cl_iff hw h m a5).2 ((hAm x hx).1 hxA)
      rw [Set.indicator_of_mem hxA, Set.indicator_of_mem h1, a2, Set.indicator_of_mem hx]
    · have h1 : x ∉ Cl (l + m * gs w h) (gs w h) := fun e =>
        hxA ((hAm x hx).2 ((mem_cl_iff hw h m a5).1 e))
      rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem h1]
      rfl
  · rw [Set.indicator_of_notMem hx]
    by_cases h1 : x ∈ Cl (l + m * gs w h) (gs w h)
    · rw [Set.indicator_of_mem h1, a2, Set.indicator_of_notMem hx]
    · rw [Set.indicator_of_notMem h1]

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.3 (p. 32): replacement in both positions

* `wIdx`, `leaf_idx`, `cell_iff` — the cells of the project's binary words are the cells of the grid;
* `Fam` — the hypotheses of the compression lemma for a family of birth-supported private columns;
* **`fam_comp`** — the current projections form a sequence of class (2) of Lemma 5.1;
* **`cur_inp`** — so do the delayed projections: they are the current projection plus a rolling
  difference, which has square energy at most `(K₀ ‖F‖)²`;
* **`replace_one`** — estimate (7) for one position;
* **`replace_two`** — sequential replacement in positions `a, b`.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction

noncomputable section

/-! ### Binary words and grid indices -/

/-- The index of the cell of a binary word. -/
def wIdx (p : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | k + 1 => 2 * wIdx p k + if p k = true then 1 else 0

theorem wIdx_succ (p : ℕ → Bool) (k : ℕ) :
    wIdx p (k + 1) = 2 * wIdx p k + if p k = true then 1 else 0 := rfl

theorem wIdx_half (p : ℕ → Bool) (k : ℕ) : wIdx p (k + 1) / 2 = wIdx p k := by
  rw [wIdx_succ]
  by_cases h : p k = true
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

theorem wIdx_congr {p p' : ℕ → Bool} : ∀ {k : ℕ}, (∀ i < k, p i = p' i) → wIdx p k = wIdx p' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [wIdx_succ, wIdx_succ, wIdx_congr fun i hi => h i (hi.trans (Nat.lt_succ_self k)),
      h k (Nat.lt_succ_self k)]

theorem anc_idx {L : ℕ} (e : ℕ) (p : Fin L → Bool) :
    wIdx (wordPath (wordAncestor e p)) e = wIdx (wordPath p) e := by
  refine wIdx_congr fun i hi => ?_
  unfold wordPath
  by_cases h : i < L
  · rw [dif_pos h, dif_pos h]
    show (if i < e then p ⟨i, h⟩ else false) = _
    rw [if_pos hi]
  · rw [dif_neg h, dif_neg h]

/-- The left endpoint of the cell of a word. -/
theorem path_eq (l w : ℝ) (p : ℕ → Bool) (k : ℕ) :
    pathLeft l w p k = l + (wIdx p k : ℝ) * gs w k := by
  induction k with
  | zero =>
    show l = l + ((0 : ℤ) : ℝ) * gs w 0
    rw [Int.cast_zero, zero_mul, add_zero]
  | succ k ih =>
    have hW : stageWidth w (k + 1) = gs w (k + 1) := rfl
    show (if p k = true then pathLeft l w p k + stageWidth w (k + 1) else pathLeft l w p k) = _
    rw [wIdx_succ]
    by_cases h : p k = true
    · rw [if_pos h, if_pos h, ih, hW, gs_succ w k]
      push_cast
      ring
    · rw [if_neg h, if_neg h, ih, gs_succ w k]
      push_cast
      ring

variable {l w : ℝ}

/-- The index of the leaf word of a point is its grid index. -/
theorem leaf_idx (hw : 0 < w) (M : ℕ) (k : Fin (M + 1)) {x : ℝ} (hx : x ∈ Ro l w) :
    gi l w k x = wIdx (wordPath (realLeaf l w (M + 1) x)) k := by
  have h : x ∈ cellAt l w M k x ∩ Set.Ico l (l + w) := ⟨rfl, hx⟩
  rw [cell_eq l hw M k x, path_eq] at h
  exact (gi_iff hw k x _).2 h

/-- **The cells of words are the cells of the grid.** -/
theorem cell_iff (hw : 0 < w) (M : ℕ) (k : Fin (M + 1)) {x y : ℝ} (hx : x ∈ Ro l w) (hy : y ∈ Ro l w) :
    x ∈ cellAt l w M k y ↔ gi l w k x = gi l w k y := by
  rw [leaf_idx hw M k hy]
  constructor
  · intro h1
    have h2 : x ∈ cellAt l w M k y ∩ Set.Ico l (l + w) := ⟨h1, hx⟩
    rw [cell_eq l hw M k y, path_eq] at h2
    exact (gi_iff hw k x _).2 h2
  · intro h1
    have h2 := (gi_iff hw k x _).1 h1
    have h3 : x ∈ cellAt l w M k y ∩ Set.Ico l (l + w) := by
      rw [cell_eq l hw M k y, path_eq]
      exact h2
    exact h3.1

/-! ### Families of columns -/

open Classical in
/-- **A family of birth-supported private columns** subject to the budget `D`: the selected columns are
born, the families are inherited, at most `D` columns are born at a point, the columns have size at most
`D` and private weights at least `1/D`. -/
structure Fam (l w D : ℝ) {d : ℕ} (mask : ℕ → ℤ → Finset (Fin d)) (birth : Fin d → Set ℝ)
    (φ : ℝ → Fin d → ℂ) (α : Fin d → ℝ) : Prop where
  bm : ∀ i, MeasurableSet (birth i)
  sm : ∀ i, AEStronglyMeasurable (birthColumn birth φ α i) ((volume : Measure ℝ).restrict (Ro l w))
  low : ∀ i, 1 / D ≤ α i
  born : ∀ h m, ∀ i ∈ mask h m, ∀ x ∈ Ro l w, gi l w h x = m → x ∈ birth i
  inh : ∀ h m, mask h (m / 2) ⊆ mask (h + 1) m
  path : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)),
    ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D
  col : ∀ i, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)),
    x ∈ birth i → ‖privateColumn φ α i x‖ ≤ D

variable {d : ℕ} {mask : ℕ → ℤ → Finset (Fin d)} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ}
  {α : Fin d → ℝ} {D : ℝ}

theorem Fam.mem (h : Fam l w D mask birth φ α) (hD : 2 ≤ D) :
    ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)) :=
  birth_column_memLp _ birth φ α D (by linarith) h.sm h.col

/-- The word of a single projection. -/
def w1 : List (ℕ × Bool) := [(0, false)]

/-- The constant of the compression lemma for one projection. -/
def CD (D : ℝ) : ℝ := (stageBase D w1.length) ^ (2 * (w1.length + 1))

theorem CD_nonneg {D : ℝ} (hD : 2 ≤ D) : 0 ≤ CD D := by
  have h := (base_bounds D hD w1.length w1.length le_rfl).1
  exact pow_nonneg (by linarith) _

theorem leaf_cell_meas (hw : 0 < w) (M k : ℕ) (y : ℝ) : MeasurableSet (cellAt l w M k y) :=
  cell_measurable (realLeaf l w (M + 1)) (real_leaf_measurable l w hw (M + 1))
    wordAncestor k _

/-- The word of a single projection is the local projection. -/
theorem word_one (hw : 0 < w) (M : ℕ) (z : LV d l w)
    (mk : ℕ → ℕ → (Fin (M + 1) → Bool) → Finset (Fin d))
    (hact : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
    (k : Fin (M + 1)) (x : ℝ) :
    birthWord l w hw M ((volume : Measure ℝ).restrict (Ro l w)) z mk birth φ α hact k x w1 =
      columnProjection (localColumns ((volume : Measure ℝ).restrict (Ro l w)) (cellAt l w M k x)
        (leaf_cell_meas hw M k x)
        (fun j => mk k.val j (wordAncestor k.val (realLeaf l w (M + 1) x)))
        (birthColumn birth φ α) hact 0) z := rfl

variable {κ : Type*} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {a : ℤ → κ → ℝ} {dp : ℤ → ℕ}
  {m : ℤ → κ → ℤ}

theorem comp_congr {S : ℤ → κ → Set ℝ} {X : ℝ} {Z Z' : ℤ → κ → V2} (h : CompE N J S X Z)
    (he : ∀ n ∈ N, ∀ k ∈ J n, Z n k = Z' n k) : CompE N J S X Z' := by
  intro C T h1 h2
  refine le_trans (le_of_eq ?_) (h C T h1 h2)
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun k hk => ?_
  rw [he n hn k hk]

/-- The use intervals are cells of the root. -/
def InRoot (N : Finset ℤ) (J : ℤ → Finset κ) (dp : ℤ → ℕ) (m : ℤ → κ → ℤ) : Prop :=
  ∀ n ∈ N, ∀ k ∈ J n, 0 ≤ m n k ∧ m n k < 2 ^ dp n

theorem cell_root (hw : 0 < w) (hC : Cells l w N J q a dp m) (hR : InRoot N J dp m) {n : ℤ} (hn : n ∈ N)
    {k : κ} (hk : k ∈ J n) {x : ℝ} (hx : x ∈ Cl (a n k) (q n)) :
    x ∈ Ro l w ∧ gi l w (dp n) x = m n k := by
  have hp := gs_pos hw (dp n)
  have e : (2 : ℝ) ^ dp n * gs w (dp n) = w := by
    unfold gs
    exact mul_div_cancel₀ w (pow_ne_zero _ two_ne_zero)
  have h0 : (0 : ℝ) ≤ (m n k : ℝ) := by exact_mod_cast (hR n hn k hk).1
  have h1 : (m n k : ℝ) + 1 ≤ 2 ^ dp n := by
    have h2 : m n k + 1 ≤ 2 ^ dp n := by have := (hR n hn k hk).2; omega
    exact_mod_cast h2
  have hx' : a n k < x ∧ x < a n k + q n := hx
  rw [hC.pos n hn k hk, hC.size n hn] at hx'
  have h3 := mul_nonneg h0 hp.le
  have h4 := mul_le_mul_of_nonneg_right h1 hp.le
  rw [e, add_mul, one_mul] at h4
  exact ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩, (gi_iff hw (dp n) x (m n k)).2 ⟨hx'.1.le, hx'.2⟩⟩

/-- **Current projections satisfy the compression lemma.** -/
theorem fam_comp (hw : 0 < w) (hC : Cells l w N J q a dp m) (hR : InRoot N J dp m)
    (hq0 : ∀ n, 0 < q n) (hD : 2 ≤ D) (hF : Fam l w D mask birth φ α) (F : LV d l w) :
    CompE N J (fun n k => Cl (a n k) (q n)) (CD D * ‖F‖) fun n k =>
      Xc (a n k) (q n) (cooL l w d 0 (PP (hF.mem hD) mask (dp n) F)) := by
  classical
  set M := N.sup dp with hM
  have hle : ∀ n ∈ N, dp n ≤ M := fun n hn => Finset.le_sup (f := dp) hn
  obtain ⟨dep, hdep⟩ : ∃ dep : ℤ → κ → Fin (M + 1), ∀ n ∈ N, ∀ k, (dep n k).val = dp n :=
    ⟨fun n _ => ⟨min (dp n) M, Nat.lt_succ_of_le (min_le_right _ _)⟩, fun n hn _ => min_eq_left (hle n hn)⟩
  set pt : ℤ → κ → ℝ := fun n k => a n k + q n / 2 with hpt
  have hptC : ∀ n k, pt n k ∈ Cl (a n k) (q n) := fun n k => by
    have := hq0 n
    show a n k < a n k + q n / 2 ∧ a n k + q n / 2 < a n k + q n
    constructor <;> linarith
  set mk : ℕ → ℕ → (Fin (M + 1) → Bool) → Finset (Fin d) := fun e _ p => mask e (wIdx (wordPath p) e)
    with hmk
  have hbirth : ∀ e j c i, e ≤ M → i ∈ mk e j c →
      {x | wordAncestor e (realLeaf l w (M + 1) x) = c} ∩ Set.Ico l (l + w) ⊆ birth i := by
    rintro e j c i he hi x ⟨hx1, hx2⟩
    have hx1' : wordAncestor e (realLeaf l w (M + 1) x) = c := hx1
    have h1 : wIdx (wordPath c) e = wIdx (wordPath (realLeaf l w (M + 1) x)) e := by
      rw [← hx1', anc_idx]
    have h2 : gi l w e x = wIdx (wordPath (realLeaf l w (M + 1) x)) e :=
      leaf_idx hw M ⟨e, Nat.lt_succ_of_le he⟩ hx2
    exact hF.born e _ i hi x hx2 (h2.trans h1.symm)
  have hinh : ∀ e e', e ≤ e' → ∀ j (p : Fin (M + 1) → Bool), e ≤ M → e' ≤ M →
      mk e j (wordAncestor e p) ⊆ mk e' j (wordAncestor e' p) := by
    intro e e' hee j p hM1 hM2
    clear hM1 hM2
    show mask e (wIdx (wordPath (wordAncestor e p)) e) ⊆
      mask e' (wIdx (wordPath (wordAncestor e' p)) e')
    rw [anc_idx, anc_idx]
    induction e', hee using Nat.le_induction with
    | base => exact fun _ h => h
    | succ e' _ ih =>
      refine ih.trans ?_
      have h1 := hF.inh e' (wIdx (wordPath p) (e' + 1))
      rw [wIdx_half] at h1
      exact h1
  have hS : ∀ n ∈ N, ∀ k ∈ J n, Cl (a n k) (q n) ⊆ cellAt l w M (dep n k) (pt n k) := by
    intro n hn k hk x hx
    obtain ⟨h1, h2⟩ := cell_root hw hC hR hn hk hx
    obtain ⟨h3, h4⟩ := cell_root hw hC hR hn hk (hptC n k)
    refine (cell_iff hw M (dep n k) h1 h3).2 ?_
    rw [hdep n hn k, h2, h4]
  have h := comp_projection l w hw M F mk (fun e _ => e ≤ M) birth hF.bm φ α hF.sm D hD hF.low
    hbirth hinh hF.path hF.col w1 (N := N) (J := J) (S := fun n k => Cl (a n k) (q n)) dep pt hS
    (fun n _ k _ => Nat.le_of_lt_succ (dep n k).isLt)
  refine comp_congr h fun n hn k hk => ?_
  obtain ⟨h3, h4⟩ := cell_root hw hC hR hn hk (hptC n k)
  have hA := leaf_cell_meas (l := l) hw M (dep n k) (pt n k)
  have hAm : ∀ x ∈ Ro l w, x ∈ cellAt l w M (dep n k) (pt n k) ↔ gi l w (dp n) x = m n k := by
    intro x hx
    rw [cell_iff hw M (dep n k) hx h3, hdep n hn k, h4]
  have hmask : mk (dep n k).val 0 (wordAncestor (dep n k).val (realLeaf l w (M + 1) (pt n k))) =
      mask (dp n) (m n k) := by
    show mask (dep n k).val (wIdx (wordPath (wordAncestor (dep n k).val
      (realLeaf l w (M + 1) (pt n k)))) (dep n k).val) = _
    rw [anc_idx, ← leaf_idx hw M (dep n k) h3, hdep n hn k, h4]
  have e1 := local_proj (hF.mem hD) (mask := mask) hA hAm
    (fun j => mk (dep n k).val j (wordAncestor (dep n k).val (realLeaf l w (M + 1) (pt n k))))
    0 hmask F
  have e2 := coo_cut hw hA hAm 0 (PP (hF.mem hD) mask (dp n) F)
  rw [← hC.pos n hn k hk, ← hC.size n hn] at e2
  have e3 := (word_one hw M F mk (hF.mem hD) (dep n k) (pt n k)).trans e1
  exact (congrArg (fun g => cooL l w d 0 g) e3).trans e2

/-- The energy of a function on disjoint intervals. -/
theorem xc_energy {r : ℝ} (J₀ : Finset κ) {b : κ → ℝ}
    (hd : ∀ k k', k ≠ k' → Disjoint (Cl (b k) r) (Cl (b k') r)) (F : V2) :
    ∑ k ∈ J₀, ‖Xc (b k) r F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    (fixed_energy J₀ (S := fun k => Cl (b k) r) (fun _ => measurableSet_Ioo) hd F)
  have hm : MeasurableSet (Cl (b k) r) := measurableSet_Ioo
  rw [← cut_sq hm F]
  congr 2
  refine Lp.ext ?_
  filter_upwards [Xc_ae (b k) r F, restrict_ae volume (Cl (b k) r) hm F] with x h1 h2
  exact h1.trans h2.symm

/-- **Delayed projections are admissible opponents**: a delayed projection is the current projection plus
a rolling difference. -/
theorem cur_inp (hw : 0 < w) (hC : Cells l w N J q a dp m) (hR : InRoot N J dp m)
    (hq0 : ∀ n, 0 < q n) (hD : 2 ≤ D) (hF : Fam l w D mask birth φ α) (F : LV d l w) (K : ℕ) :
    Inp N q J a (2 * (CD D * ‖F‖ + K * ‖F‖)) fun n k =>
      Xc (a n k) (q n) (cooL l w d 0 (PP (hF.mem hD) mask (dp n + K) F)) := by
  have hΦ := hF.mem hD
  have e : (fun n k => Xc (a n k) (q n) (cooL l w d 0 (PP hΦ mask (dp n + K) F))) = fun n k =>
      Xc (a n k) (q n) (cooL l w d 0 (PP hΦ mask (dp n) F)) +
        Xc (a n k) (q n) (cooL l w d 0 (PP hΦ mask (dp n + K) F - PP hΦ mask (dp n) F)) := by
    funext n k
    rw [← map_add, ← map_add, add_sub_cancel]
  rw [e]
  intro ψ hh
  refine inp_add (F := fun n k => Xc (a n k) (q n) (cooL l w d 0 (PP hΦ mask (dp n) F)))
    (G := fun n k => Xc (a n k) (q n) (cooL l w d 0 (PP hΦ mask (dp n + K) F - PP hΦ mask (dp n) F))) hq0 (mul_nonneg (CD_nonneg hD) (norm_nonneg _))
    (mul_nonneg (Nat.cast_nonneg K) (norm_nonneg F))
    (inp_comp hq0 hC.disj (fam_comp hw hC hR hq0 hD hF F)) (inp_energy hq0 a ?_) hh
  refine le_trans (Finset.sum_le_sum fun n _ => ?_)
    (rolling_energy (PP_nested hΦ hw hF.inh) F N (dp := dp) hC.inj K)
  refine (xc_energy (J n) (b := a n) (hC.disj n) _).trans ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (cooL_norm 0 _) 2

/-! ### Forms -/

theorem two_swap {i j : Fin 4} (h : i ≠ j) (f g : ℝ → ℂ) : two i j f g = two j i g f := by
  funext k
  unfold two
  by_cases h1 : k = i
  · rw [if_pos h1, if_neg fun h2 : k = j => h (h1.symm.trans h2), if_pos h1]
  · rw [if_neg h1, if_neg h1]

/-- The form is linear in the first input. -/
theorem form_sub {a₀ r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a₀ r E W) {i j : Fin 4} (hij : i ≠ j)
    (u v g : V2) : LocalForm.HI r W (two i j (fun y => u y) fun y => g y) -
      LocalForm.HI r W (two i j (fun y => v y) fun y => g y) =
        LocalForm.HI r W (two i j (fun y => (u - v) y) fun y => g y) := by
  have hu := Lp.memLp u
  have hv := Lp.memLp v
  have hg := Lp.memLp g
  have mu := lp_meas u
  have mv := lp_meas v
  have mg := lp_meas g
  have ae1 : (fun y => (u - v) y) =ᵐ[volume] fun y => u y - v y := Lp.coeFn_sub u v
  rw [form_congr hW hij (lp_meas (u - v)) (mu.sub mv) mg mg (Lp.memLp (u - v)) hg ae1
      (Filter.EventuallyEq.refl _ _),
    form_prod hW hij mu mg hu hg, form_prod hW hij mv mg hv hg,
    form_prod hW hij (mu.sub mv) mg (hu.sub hv) hg, ← mul_sub,
    ← integral_sub (form_int hW hij mu mg hu hg) (form_int hW hij mv mg hv hg)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  show W p.1 p.2 * (u _ * g _) - W p.1 p.2 * (v _ * g _) = W p.1 p.2 * ((u _ - v _) * g _)
  ring

/-- The form only depends on the first input on the interval. -/
theorem form_loc {a₀ r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a₀ r E W) {i j : Fin 4} (hij : i ≠ j)
    {u v : V2} (g : V2) (h : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Cl a₀ r → u y = v y) :
    LocalForm.HI r W (two i j (fun y => u y) fun y => g y) =
      LocalForm.HI r W (two i j (fun y => v y) fun y => g y) := by
  have hm : MeasurableSet (Cl a₀ r) := measurableSet_Ioo
  rw [form_cut hW.supp hij (fun y => u y) fun y => g y, form_cut hW.supp hij (fun y => v y) fun y => g y]
  refine form_congr hW hij ((lp_meas u).indicator hm) ((lp_meas v).indicator hm)
    ((lp_meas g).indicator hm) ((lp_meas g).indicator hm) ((Lp.memLp u).indicator hm.nullMeasurableSet)
    ((Lp.memLp g).indicator hm.nullMeasurableSet) ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards [h] with y hy
  by_cases h1 : y ∈ Cl a₀ r
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1]
    exact hy h1
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1]

/-- The kernel with a quadratic phase. -/
theorem quad_ker {a₀ r c D₀ : ℝ} {k : ℝ → ℝ → ℂ} (hk : SK a₀ r c D₀ k) (hr : 0 < r) (hc : 0 < c)
    (lam : ℝ) : Ker a₀ r (D₀ * 1) fun x t => k x t * ee (lam * t ^ 2) :=
  hk.ker hr hc (q := fun t => ee (lam * t ^ 2))
    (show Continuous fun t : ℝ => ee (lam * t ^ 2) from ee_continuous.comp (continuous_const.mul (continuous_id.pow 2))).measurable zero_le_one
    fun _ _ => (ee_norm _).le

/-! ### One position -/

/-- **Delayed predictor replacement in one position** (Lemma 5.3, estimate (7)).  The family in position
`i` contains the predictor column on all cells; the other position carries an admissible sequence.  The
input is replaced on a use interval of depth `dp n` by its projection at depth `dp n + K₀`. -/
theorem replace_one [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l w : ℝ} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {a : ℤ → κ → ℝ}
      {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, 0 < w → Cells l w N J q a dp m → (∀ n, 0 < q n) →
      (∀ n, q (n + 1) ≤ q n / 2) → ∀ {D₀ : ℝ} {kr : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D₀ →
      (∀ n k, SK (a n k) (q n) c D₀ (kr n k)) → ∀ {i j : Fin 4}, i ≠ j →
      ∀ {d : ℕ} {Φ : Fin d → ℝ → ColumnValue d}
        (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w)))
        {mask : ℕ → ℤ → Finset (Fin d)}, (∀ h m, mask h (m / 2) ⊆ mask (h + 1) m) →
      ∀ {p : Fin d} {ψ : ℝ → ℂ} {ε : ℝ}, PCol l w Φ p ψ ε → (∀ h m, p ∈ mask h m) →
      ∀ (hψ : Mult ψ), 0 ≤ ε → ε ≤ 1 → ∀ (F : LV d l w), cooL l w d p.succ F = 0 →
      ∀ {G : ℤ → κ → V2} {Y : ℝ}, 0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
      DepE N J (fun n k => Cl (a n k) (q n)) Y G → ∀ (K : ℕ) (lam : ℝ) {M : ℝ}, 0 ≤ M →
      (∀ n ∈ N, |lam| * q n ^ 2 ≤ M) →
        ∑ n ∈ N, ∑ k ∈ J n, q n *
          ‖LocalForm.HI (q n) (fun x t => kr n k x t * ee (lam * t ^ 2))
              (two i j (fun y => mulL hψ (cooL l w d 0 F) y) fun y => G n k y) -
            LocalForm.HI (q n) (fun x t => kr n k x t * ee (lam * t ^ 2))
              (two i j (fun y => mulL hψ (cooL l w d 0 (PP hΦ mask (dp n + K) F)) y) fun y => G n k y)‖ ≤
          C * D₀ * (1 + M) * ((1 / 2) ^ K + (1 + K) * Real.sqrt ε) * (2 * ‖F‖ * Y) := by
  obtain ⟨C, hC0, hC⟩ := estimate_7 (κ := κ) hc hc2
  refine ⟨C, hC0, ?_⟩
  intro l w N J q a dp m hw hCe hq0 hq D₀ kr hD₀ hkr i j hij d Φ hΦ mask hin p ψ ε hP hp hψ hε hε1 F hF
    G Y hY hG hGd K lam M hM hlam
  have hres := res_columns hΦ hw hin hP hp hψ hε F hF
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 hε1
  have h := hC hw hCe hq0 hq hD₀ hkr hij hres (Real.sqrt_nonneg ε) hs1 hY hG hGd K lam hM hlam
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  rw [form_sub (quad_ker (hkr n k) (hq0 n) hc lam) hij, ← map_sub, ← map_sub]

/-! ### Two positions -/

/-- **Sequential replacement in positions `a, b`** (Lemma 5.3).  Both positions carry families of columns
subject to the budget `D`, each containing its predictor column on all cells.  Both inputs are replaced by
their projections at the delayed depth. -/
theorem replace_two [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l w : ℝ} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {a : ℤ → κ → ℝ}
      {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, 0 < w → Cells l w N J q a dp m → InRoot N J dp m →
      (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∀ {D₀ : ℝ} {kr : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D₀ →
      (∀ n k, SK (a n k) (q n) c D₀ (kr n k)) → ∀ {i j : Fin 4}, i ≠ j → ∀ {D : ℝ} (hD : 2 ≤ D),
      -- the family in the first position
      ∀ {d : ℕ} {mask : ℕ → ℤ → Finset (Fin d)} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ}
        {α : Fin d → ℝ} (hA : Fam l w D mask birth φ α) {p : Fin d} {ψ : ℝ → ℂ} {ε : ℝ},
      PCol l w (birthColumn birth φ α) p ψ ε → (∀ h m, p ∈ mask h m) → ∀ (hψ : Mult ψ),
      0 ≤ ε → ε ≤ 1 → ∀ (F : LV d l w), cooL l w d p.succ F = 0 →
      -- the family in the second position
      ∀ {d' : ℕ} {mask' : ℕ → ℤ → Finset (Fin d')} {birth' : Fin d' → Set ℝ} {φ' : ℝ → Fin d' → ℂ}
        {α' : Fin d' → ℝ} (hB : Fam l w D mask' birth' φ' α') {p' : Fin d'} {ψ' : ℝ → ℂ} {ε' : ℝ},
      PCol l w (birthColumn birth' φ' α') p' ψ' ε' → (∀ h m, p' ∈ mask' h m) → ∀ (hψ' : Mult ψ'),
      0 ≤ ε' → ε' ≤ 1 → ∀ (G : LV d' l w), cooL l w d' p'.succ G = 0 →
      ∀ (K : ℕ) (lam : ℝ) {M : ℝ}, 0 ≤ M → (∀ n ∈ N, |lam| * q n ^ 2 ≤ M) →
        ∑ n ∈ N, ∑ k ∈ J n, q n *
          ‖LocalForm.HI (q n) (fun x t => kr n k x t * ee (lam * t ^ 2))
              (two i j (fun y => mulL hψ (cooL l w d 0 F) y) fun y => mulL hψ' (cooL l w d' 0 G) y) -
            LocalForm.HI (q n) (fun x t => kr n k x t * ee (lam * t ^ 2))
              (two i j (fun y => mulL hψ (cooL l w d 0 (PP (hA.mem hD) mask (dp n + K) F)) y)
                fun y => mulL hψ' (cooL l w d' 0 (PP (hB.mem hD) mask' (dp n + K) G)) y)‖ ≤
          C * D₀ * (1 + M) * (1 + CD D + K) *
            ((1 / 2) ^ K + (1 + K) * (Real.sqrt ε + Real.sqrt ε')) * (‖F‖ * ‖G‖) := by
  obtain ⟨C, hC0, hC⟩ := replace_one (κ := κ) hc hc2
  refine ⟨4 * C, by positivity, ?_⟩
  intro l w N J q a dp m hw hCe hR hq0 hq D₀ kr hD₀ hkr i j hij D hD d mask birth φ α hA p ψ ε hP hp hψ
    hε hε1 F hF d' mask' birth' φ' α' hB p' ψ' ε' hP' hp' hψ' hε' hε1' G hG K lam M hM hlam
  have hcd := CD_nonneg hD
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  -- first position against the fixed function
  have i1 := inp_fixed (N := N) hq0 J hCe.disj (cooL l w d' 0 G) hψ'
  have h1 := hC hw hCe hq0 hq hD₀ hkr hij (hA.mem hD) hA.inh hP hp hψ hε hε1 F hF (norm_nonneg _) i1.1
    i1.2 K lam hM hlam
  -- second position against the delayed projections
  have i2 := cur_inp hw hCe hR hq0 hD hA F K hψ
  have hY2 : 0 ≤ 2 * (CD D * ‖F‖ + K * ‖F‖) := by positivity
  have h2 := hC hw hCe hq0 hq hD₀ hkr hij.symm (hB.mem hD) hB.inh hP' hp' hψ' hε' hε1' G hG hY2 i2.1
    i2.2 K lam hM hlam
  -- the opponent only matters on the interval
  have hloc : ∀ n k, ∀ Z : V2, LocalForm.HI (q n) (fun x t => kr n k x t * ee (lam * t ^ 2))
      (two i j (fun y => mulL hψ (cooL l w d 0 (PP (hA.mem hD) mask (dp n + K) F)) y) fun y => Z y) =
      LocalForm.HI (q n) (fun x t => kr n k x t * ee (lam * t ^ 2)) (two j i (fun y => Z y) fun y =>
        mulL hψ (Xc (a n k) (q n) (cooL l w d 0 (PP (hA.mem hD) mask (dp n + K) F))) y) := by
    intro n k Z
    rw [← two_swap hij]
    refine form_loc (quad_ker (hkr n k) (hq0 n) hc lam) hij Z ?_
    set A := cooL l w d 0 (PP (hA.mem hD) mask (dp n + K) F) with hAdef
    filter_upwards [mulL_ae hψ A, mulL_ae hψ (Xc (a n k) (q n) A), Xc_ae (a n k) (q n) A]
      with y b1 b2 b3 hy
    rw [b1, b2, b3, Set.indicator_of_mem hy]
  have hsum : ∑ n ∈ N, ∑ k ∈ J n, q n *
      ‖LocalForm.HI (q n) (fun x t => kr n k x t * ee (lam * t ^ 2))
          (two i j (fun y => mulL hψ (cooL l w d 0 F) y) fun y => mulL hψ' (cooL l w d' 0 G) y) -
        LocalForm.HI (q n) (fun x t => kr n k x t * ee (lam * t ^ 2))
          (two i j (fun y => mulL hψ (cooL l w d 0 (PP (hA.mem hD) mask (dp n + K) F)) y)
            fun y => mulL hψ' (cooL l w d' 0 (PP (hB.mem hD) mask' (dp n + K) G)) y)‖ ≤
      C * D₀ * (1 + M) * ((1 / 2) ^ K + (1 + K) * Real.sqrt ε) * (2 * ‖F‖ * ‖cooL l w d' 0 G‖) +
        C * D₀ * (1 + M) * ((1 / 2) ^ K + (1 + K) * Real.sqrt ε') *
          (2 * ‖G‖ * (2 * (CD D * ‖F‖ + K * ‖F‖))) := by
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hq0 n).le
    rw [← hloc n k (mulL hψ' (cooL l w d' 0 G)),
      ← hloc n k (mulL hψ' (cooL l w d' 0 (PP (hB.mem hD) mask' (dp n + K) G)))]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  refine hsum.trans ?_
  -- arithmetic
  have hs := Real.sqrt_nonneg ε
  have hs' := Real.sqrt_nonneg ε'
  have hF0 := norm_nonneg F
  have hG0 := norm_nonneg G
  have hT : 0 ≤ C * D₀ * (1 + M) := by positivity
  have hG1 : ‖cooL l w d' 0 G‖ ≤ ‖G‖ := cooL_norm 0 G
  set T := C * D₀ * (1 + M) with hTdef
  set θ := (1 / 2 : ℝ) ^ K + (1 + K) * (Real.sqrt ε + Real.sqrt ε') with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have t1 : (1 / 2 : ℝ) ^ K + (1 + K) * Real.sqrt ε ≤ θ := by
    rw [hθ]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + K) hs'
    linarith [mul_add (1 + (K : ℝ)) (Real.sqrt ε) (Real.sqrt ε')]
  have t2 : (1 / 2 : ℝ) ^ K + (1 + K) * Real.sqrt ε' ≤ θ := by
    rw [hθ]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + K) hs
    linarith [mul_add (1 + (K : ℝ)) (Real.sqrt ε) (Real.sqrt ε')]
  have s1 : T * ((1 / 2) ^ K + (1 + K) * Real.sqrt ε) * (2 * ‖F‖ * ‖cooL l w d' 0 G‖) ≤
      T * θ * (2 * ‖F‖ * ‖G‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_left t1 hT) (mul_le_mul_of_nonneg_left hG1 (by positivity))
      (by positivity) (mul_nonneg hT hθ0)
  have s2 : T * ((1 / 2) ^ K + (1 + K) * Real.sqrt ε') * (2 * ‖G‖ * (2 * (CD D * ‖F‖ + K * ‖F‖))) ≤
      T * θ * (2 * ‖G‖ * (2 * (CD D * ‖F‖ + K * ‖F‖))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t2 hT) (by positivity)
  have s3 : 0 ≤ T * θ * (‖F‖ * ‖G‖) := by positivity
  have e : 4 * C * D₀ * (1 + M) * (1 + CD D + K) * θ * (‖F‖ * ‖G‖) =
      T * θ * (2 * ‖F‖ * ‖G‖) + T * θ * (2 * ‖G‖ * (2 * (CD D * ‖F‖ + K * ‖F‖))) +
        2 * (T * θ * (‖F‖ * ‖G‖)) := by
    rw [hTdef]
    ring
  rw [e]
  linarith

end

end TrilinearHilbert.Manuscript.MeanZero
