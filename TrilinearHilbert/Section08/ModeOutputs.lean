/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.ModeCounting
import TrilinearHilbert.Section08.ModeExistence
import TrilinearHilbert.Section09.Equation33

/-!
# Section 8: localized outputs of the modes

## Contents

1. Section 8.1: the choice of the branch offsets
2. The amplitudes of the frozen outputs on small cells
3. The heights for one attempt
4. The localized outputs of one attempt satisfy `Loc`
5. The input of the mode construction for the attempts of Section 10.1
6. All conditions `Loc` for the outputs of an attempt
-/

/-!
# Section 8.1: the choice of the branch offsets

The cutoffs `ζ^ρ` differ from one only near the branch cuts, whose width is `dlt κ d`.  For a uniformly random offset the mean of
`(1 - (ζ^ρ)²)²` is at most `1/κ` at every point.  So there is one offset for which the integral of this defect against a given density is at
most `1/κ` times the integral of the density.  The density is the sum of the squared frozen outputs over all actual uses of a group.

* `defect_le`, **`cut_avg`** — the mean of the defect;
* **`ofs_ex`** — the choice of the offset.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Modes Freq
open scoped Classical ENNReal

noncomputable section

variable {d : ℕ}

/-- The squared defect of a cutoff. -/
def dfc (δ : ℝ) (ρ u : Fin d → ℝ) : ℝ := (1 - zt δ ρ u ^ 2) ^ 2

theorem defect_le (δ : ℝ) (ρ u : Fin d → ℝ) : dfc δ ρ u ≤ 2 * (1 - zt δ ρ u) := by
  have h0 := zt_nonneg (δ := δ) ρ u
  have h1 := zt_le_one (δ := δ) ρ u
  obtain ⟨z, hz⟩ : ∃ z, z = zt δ ρ u := ⟨_, rfl⟩
  unfold dfc
  rw [← hz] at h0 h1 ⊢
  have h2 : 0 ≤ 1 - z ^ 2 := by nlinarith
  have h3 : 1 - z ^ 2 ≤ 1 := by nlinarith
  have h4 : (1 - z ^ 2) ^ 2 ≤ 1 - z ^ 2 := by nlinarith
  have h5 : 1 - z ^ 2 ≤ 2 * (1 - z) := by nlinarith
  exact h4.trans h5

theorem dfc_meas (δ : ℝ) (θ : Fin d → ℝ) : Measurable fun q : (Fin d → ℝ) × ℝ => dfc δ q.1 fun i => θ i * q.2 := by
  have h1 : Measurable fun q : (Fin d → ℝ) × ℝ => ((zt δ q.1 (fun i => θ i * q.2) : ℝ) : ℂ) :=
    zt_meas (Y := fun y i => θ i * y) fun i => measurable_const.mul measurable_id
  have h2 : Measurable fun q : (Fin d → ℝ) × ℝ => zt δ q.1 fun i => θ i * q.2 := by
    have h3 := Complex.measurable_re.comp h1
    exact h3
  exact (measurable_const.sub (h2.pow_const 2)).pow_const 2

/-- **The mean of the defect** over the offsets. -/
theorem cut_avg {κ : ℝ} (hκ : 1 ≤ κ) (u : Fin d → ℝ) : ∫⁻ ρ, ENNReal.ofReal (dfc (dlt κ d) ρ u) ∂(ofs d) ≤ ENNReal.ofReal (1 / κ) := by
  obtain ⟨h0, h4, h1, h8⟩ := dlt_ok hκ d
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dlt κ d := ⟨_, rfl⟩
  rw [← hδ] at h0 h4 h1 h8 ⊢
  have hm : Measurable fun ρ : Fin d → ℝ => zt δ ρ u := by
    have k1 := Complex.measurable_re.comp ((zt_meas (δ := δ) (Ω := ℝ) (Y := fun _ i => u i) fun i => measurable_const).comp
      (measurable_id.prodMk (measurable_const (a := (0 : ℝ)))))
    exact k1
  have hint : Integrable (fun ρ : Fin d → ℝ => zt δ ρ u) (ofs d) := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ρ => ?_)
    rw [Real.norm_eq_abs]
    exact zt_abs ρ u
  have hint2 : Integrable (fun ρ : Fin d → ℝ => 2 * (1 - zt δ ρ u)) (ofs d) := ((integrable_const (1 : ℝ)).sub hint).const_mul 2
  have hpos : ∀ ρ : Fin d → ℝ, 0 ≤ 2 * (1 - zt δ ρ u) := fun ρ => mul_nonneg zero_le_two (sub_nonneg.2 (zt_le_one ρ u))
  have hmean : ∫ ρ, 2 * (1 - zt δ ρ u) ∂(ofs d) = 2 * (1 - ctM δ ^ d) := by
    rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hint, zt_mean h0 h1 u]
    simp only [integral_const, probReal_univ, one_smul]
  have hlow : 1 - 4 * δ * d ≤ ctM δ ^ d := by
    have k1 : (1 : ℝ) + d * (-(4 * δ)) ≤ (1 + -(4 * δ)) ^ d := one_add_mul_le_pow (by linarith) d
    have k2 : (1 + -(4 * δ)) ^ d ≤ ctM δ ^ d := pow_le_pow_left₀ (by linarith) (by linarith [ctM_low h0 h4]) d
    have e : (1 : ℝ) + d * (-(4 * δ)) = 1 - 4 * δ * d := by ring
    rw [e] at k1
    exact k1.trans k2
  calc ∫⁻ ρ, ENNReal.ofReal (dfc δ ρ u) ∂(ofs d) ≤ ∫⁻ ρ, ENNReal.ofReal (2 * (1 - zt δ ρ u)) ∂(ofs d) :=
        lintegral_mono fun ρ => ENNReal.ofReal_le_ofReal (defect_le δ ρ u)
    _ = ENNReal.ofReal (∫ ρ, 2 * (1 - zt δ ρ u) ∂(ofs d)) := (ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ hpos)).symm
    _ ≤ ENNReal.ofReal (1 / κ) := by
        rw [hmean]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : 8 * δ * d = 2 * (4 * δ * d) := by ring
        rw [e] at h8
        linarith

/-- **The choice of the offset** for one density `h`. -/
theorem ofs_ex {κ : ℝ} (hκ : 1 ≤ κ) (θ : Fin d → ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) : ∃ ρ : Fin d → ℝ, (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) ∧
    ∫⁻ y, ENNReal.ofReal (dfc (dlt κ d) ρ fun i => θ i * y) * h y ≤ ENNReal.ofReal (1 / κ) * ∫⁻ y, h y := by
  have hm : Measurable fun q : (Fin d → ℝ) × ℝ => ENNReal.ofReal (dfc (dlt κ d) q.1 fun i => θ i * q.2) * h q.2 :=
    (ENNReal.measurable_ofReal.comp (dfc_meas (dlt κ d) θ)).mul (hh.comp measurable_snd)
  obtain ⟨f, hf⟩ : ∃ f : (Fin d → ℝ) → ℝ≥0∞, f = fun ρ => ∫⁻ y, ENNReal.ofReal (dfc (dlt κ d) ρ fun i => θ i * y) * h y := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    exact hm.lintegral_prod_right'
  have hN : (ofs d) {ρ | ¬ ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1} = 0 := ofs_cube d
  obtain ⟨ρ, h1, h2⟩ := exists_notMem_null_le_lintegral hfm.aemeasurable hN
  refine ⟨ρ, not_not.1 h1, ?_⟩
  have h3 : f ρ = ∫⁻ y, ENNReal.ofReal (dfc (dlt κ d) ρ fun i => θ i * y) * h y := by rw [hf]
  rw [← h3]
  refine h2.trans ?_
  rw [hf]
  have h4 : ∫⁻ ρ, (∫⁻ y, ENNReal.ofReal (dfc (dlt κ d) ρ fun i => θ i * y) * h y) ∂(ofs d) =
      ∫⁻ y, (∫⁻ ρ, ENNReal.ofReal (dfc (dlt κ d) ρ fun i => θ i * y) * h y ∂(ofs d)) := lintegral_lintegral_swap hm.aemeasurable
  rw [h4, ← lintegral_const_mul _ hh]
  refine lintegral_mono fun y => ?_
  have h5 : Measurable fun ρ : Fin d → ℝ => ENNReal.ofReal (dfc (dlt κ d) ρ fun i => θ i * y) := by
    have k1 := (dfc_meas (dlt κ d) θ).comp (measurable_id.prodMk (measurable_const (a := y)))
    exact ENNReal.measurable_ofReal.comp k1
  show ∫⁻ ρ, ENNReal.ofReal (dfc (dlt κ d) ρ fun i => θ i * y) * h y ∂(ofs d) ≤ ENNReal.ofReal (1 / κ) * h y
  rw [lintegral_mul_const _ h5]
  exact mul_le_mul_left (cut_avg hκ _) _

end

end TrilinearHilbert.Manuscript.Core

/-!
# The amplitudes of the frozen outputs on small cells

The core estimates see the amplitudes only through their logarithms.  So no stopping is needed for them: a bound by the budgets of the main
columns is enough, and it holds on every retained cell.  On the cell `I'` where the output is frozen all projections act inside `I'`, so the
normalized square of the output is at most that of the input.  The private coordinates then bound the coefficients of the output on `I'`, and
these coefficients bound the output on every smaller cell, however small it is.

* `gen_sq_le`, **`cu_sq_le`** — a combination of columns on a cell is bounded by its coefficient sum;
* `act_cu`, **`zfr_loc`** — the frozen output on a cell of its own depth depends only on the input there;
* `MSrc.out_amp` — the bound on smaller cells; `MSrc.InpB` — the condition on the input; **`MSrc.loc_full`** — the hypothesis `amp` of `Loc` follows from the other ones;
* **`MSrc.core_amp`** — the two amplitude hypotheses of `core4_data` and `core3_data`;
* `MSrc.out_zero`, `MSrc.out_inv` — the output vanishes where the largest mask is empty.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Sepd pf Zg pf_nest PP_Cu Cu uS uS_meas RR_congr RR_sq P_le act_le)
open Catalog (act act_true act_false)
open scoped Classical

noncomputable section

/-! ### Combinations of columns -/

section Combination

variable {d : ℕ} {l w : ℝ}

/-- One column on a cell. -/
theorem gen_sq_le {Φ : Fin d → ℝ → ColumnValue d} (hΦ : ∀ i, MemLp (Φ i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (hw : 0 < w) {h : ℕ}
    {c : ℤ} {x₀ : ℝ} (hx : x₀ ∈ Ro l w) (hc : gi l w h x₀ = c) (i : Fin d) {D : ℝ}
    (hb : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), ‖Φ i x‖ ≤ D) : ‖gen hΦ h c i‖ ^ 2 ≤ D ^ 2 * gs w h := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ro l w)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ico_lt_top⟩
  have h1 : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), ‖gen hΦ h c i x‖ ^ 2 ≤ (cS l w h c).indicator (fun _ => D ^ 2) x := by
    filter_upwards [gen_ae hΦ h c i, hb] with x a1 a2
    rw [a1]
    by_cases hxc : x ∈ cS l w h c
    · rw [Set.indicator_of_mem hxc, Set.indicator_of_mem hxc]
      exact pow_le_pow_left₀ (norm_nonneg _) a2 2
    · rw [Set.indicator_of_notMem hxc, Set.indicator_of_notMem hxc, norm_zero, zero_pow two_ne_zero]
  have h2 : Integrable ((cS l w h c).indicator fun _ => D ^ 2) ((volume : Measure ℝ).restrict (Ro l w)) :=
    (integrable_const _).indicator (cS_meas l w h c)
  have e : ((volume : Measure ℝ).restrict (Ro l w)).real (cS l w h c) = gs w h := MSrc.cell_real hw hx hc
  rw [L2_norm_sq_integral]
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) h2 h1).trans (le_of_eq ?_)
  rw [integral_indicator_const _ (cS_meas l w h c), e, smul_eq_mul, mul_comm]

/-- **A combination of columns on a cell is bounded by its coefficient sum.** -/
theorem cu_sq_le {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
    (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) (hw : 0 < w) {h : ℕ} {c : ℤ} {x₀ : ℝ}
    (hx : x₀ ∈ Ro l w) (hc : gi l w h x₀ = c) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ i, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), x ∈ birth i → ‖privateColumn φ α i x‖ ≤ D) (M : Finset (Fin d))
    (β : Fin d → ℂ) {A : ℝ} (hA : ∑ m ∈ M, ‖β m‖ ≤ A) : ‖cu hΦ h c M β‖ ^ 2 ≤ A ^ 2 * D ^ 2 * gs w h := by
  have hg := gs_pos hw h
  have h0 : 0 ≤ ∑ m ∈ M, ‖β m‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hb' : ∀ i, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ro l w)), ‖birthColumn birth φ α i x‖ ≤ D := by
    intro i
    filter_upwards [hb i] with x a1
    show ‖(birth i).indicator (privateColumn φ α i) x‖ ≤ D
    by_cases hxb : x ∈ birth i
    · rw [Set.indicator_of_mem hxb]
      exact a1 hxb
    · rw [Set.indicator_of_notMem hxb, norm_zero]
      exact hD
  have h1 : ∀ m, ‖gen hΦ h c m‖ ≤ Real.sqrt (D ^ 2 * gs w h) := fun m => Real.le_sqrt_of_sq_le (gen_sq_le hΦ hw hx hc m (hb' m))
  have h2 : ‖cu hΦ h c M β‖ ≤ A * Real.sqrt (D ^ 2 * gs w h) := by
    unfold cu
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun m _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h1 m) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg _) hg.le), mul_assoc]

end Combination

/-! ### Frozen outputs on cells of their own depth -/

section Local

variable {d : ℕ} {l w : ℝ} {𝒢 : Type*} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w)))

/-- **The words of projections act cell by cell.** -/
theorem act_cu (hw : 0 < w) (mk : ℕ → ℕ → ℤ → Finset (Fin d)) (n : ℕ) (E : Set ℤ) (F : LV d l w) :
    ∀ u : List (ℕ × Bool), act (pf hΦ mk n) u (Cu d l w n E F) = Cu d l w n E (act (pf hΦ mk n) u F)
  | [] => rfl
  | (j, true) :: u => by
      rw [act_true, act_true, act_cu hw mk n E F u]
      exact PP_Cu hΦ (mk j) hw le_rfl E _
  | (j, false) :: u => by
      rw [act_false, act_false, act_cu hw mk n E F u, map_sub]
      exact congrArg (fun y => Cu d l w n E (act (pf hΦ mk n) u F) - y) (PP_Cu hΦ (mk j) hw le_rfl E _)

/-- **The frozen output on cells of its own depth depends only on the input there.** -/
theorem zfr_loc (hw : 0 < w) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ) {bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)}
    {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)} (hbm : ∀ a G h m, bm a G h (m / 2) ⊆ bm a G (h + 1) m)
    (hmk : ∀ a j h m, mk a j h (m / 2) ⊆ mk a j (h + 1) m) (u : 𝒜 → List (ℕ × Bool)) (F : LV d l w) (G : 𝒢) (n : ℕ) (E : Set ℤ) :
    ‖Cu d l w n E (Zfr hΦ θ bm mk u F G n)‖ ≤ (∑ a, ‖θ a‖) * ‖Cu d l w n E F‖ := by
  have h1 : ∀ a, ‖Cu d l w n E (θ a • Zg hΦ (bm a) (mk a) (u a) F G n)‖ ≤ ‖θ a‖ * ‖Cu d l w n E F‖ := by
    intro a
    rw [map_smul, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have e : Cu d l w n E (Zg hΦ (bm a) (mk a) (u a) F G n) = pf hΦ (bm a) n G (act (pf hΦ (mk a) n) (u a) (Cu d l w n E F)) := by
      rw [act_cu hΦ hw (mk a) n E F (u a)]
      exact (PP_Cu hΦ (bm a G) hw le_rfl E _).symm
    rw [e]
    exact (P_le (pf_nest hΦ hw (hbm a)) n G _).trans (act_le (pf_nest hΦ hw (hmk a)) n _ (u a))
  unfold Zfr
  rw [map_sum, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun a _ => h1 a)

end Local

/-! ### The bound on smaller cells -/

namespace MSrc

variable {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔪 : MSrc l w 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ} {δc WΦ : ℝ}
  (H : 𝔪.Ok p X Df Dm δc WΦ) {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ} {S : Finset ℕ} {b : LBud} {Az : ℝ} {j : Fin 4}

/-- The mean square of the frozen outputs, in terms of the budgets of the main columns only. -/
def azB (Dm : ℕ) (WΦ : ℝ) (b : LBud) : ℝ := Dm * WΦ * (b.Θ ^ 2 * b.Φ) * b.D ^ 2

include H in
theorem azB_nonneg (hΦ : 0 ≤ b.Φ) : 0 ≤ azB Dm WΦ b :=
  mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (WΦ_nonneg H)) (mul_nonneg (sq_nonneg _) hΦ)) (sq_nonneg _)

/-- **The frozen output on every smaller cell** is bounded in the mean, uniformly in the size of the cell. -/
theorem out_amp {nB' : ℕ} (L : 𝔪.Loc H.w0 p nB' S Ac j b Az) (g : 𝒢) (i : ℕ) {s : ℕ} (hs : (stdS p.K).ub i ≤ s) {x : ℝ} (hx : x ∈ Ro l w)
    (hF : ‖Cu (𝔪.loc j).d l w ((stdS p.K).ub i) {gi l w ((stdS p.K).ub i) x} (𝔪.loc j).F‖ ^ 2 ≤ b.Φ * gs w ((stdS p.K).ub i)) :
    ‖RR (cS_meas l w s (gi l w s x)) (𝔪.out p.K j g i)‖ ^ 2 ≤ azB Dm WΦ b * gs w s := by
  have hw := H.w0
  have hW := WΦ_nonneg H
  rcases isEmpty_or_nonempty (Fin (𝔪.loc j).nA) with hE | hA
  · have e0 : 𝔪.out p.K j g i = 0 := by
      unfold MSrc.out Zfr
      exact sum_eq_zero fun q _ => hE.elim q
    rw [e0, map_zero, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (azB_nonneg H L.Φ0) (gs_pos hw s).le
  obtain ⟨n, hn⟩ : ∃ n, n = (stdS p.K).ub i := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = gi l w n x := ⟨_, rfl⟩
  have hout : 𝔪.out p.K j g i = Zfr (𝔪.loc j).hΦ (𝔪.loc j).θ (𝔪.loc j).bm (𝔪.loc j).mkf (𝔪.loc j).u (𝔪.loc j).F g n := by
    rw [hn]
    rfl
  rw [← hn] at hs hF
  rw [← hc₀] at hF
  rw [hout]
  obtain ⟨Zo, hZo⟩ : ∃ Zo, Zo = Zfr (𝔪.loc j).hΦ (𝔪.loc j).θ (𝔪.loc j).bm (𝔪.loc j).mkf (𝔪.loc j).u (𝔪.loc j).F g n := ⟨_, rfl⟩
  rw [← hZo]
  have hg := gs_pos hw n
  -- the coefficients on the frozen cell
  obtain ⟨β, b1, b2⟩ := zfr_cell hw (𝔪.loc j).hΦ (𝔪.loc j).θ (𝔪.loc j).bm (𝔪.loc j).mkf (𝔪.loc j).u (𝔪.loc j).F g (n := n) (h := n)
    (c₀ := c₀) (c := c₀) fun _ _ h => h
  rw [← hZo] at b2
  have hborn : Born l w (𝔪.loc j).birthΦ n c₀ (pads (𝔪.loc j).bm g n c₀) := by
    intro k hk y hy hc
    obtain ⟨a, _, ha⟩ := mem_biUnion.1 hk
    exact (L.fam a g).born _ _ k ha y hy hc
  have hcard : ((pads (𝔪.loc j).bm g n c₀).card : ℝ) ≤ Dm := by
    have h1 := H.crd j g x hx n
    rw [← hc₀] at h1
    exact Nat.cast_le.2 ((card_le_card (L.pad g n c₀)).trans h1)
  have h1 := cu_low (hΦ := (𝔪.loc j).hΦ) hborn hW (fun k _ => H.αW j k) β
  rw [cell_real hw hx hc₀.symm, ← b2] at h1
  -- the output on the frozen cell
  have h2 : ‖RR (cS_meas l w n c₀) Zo‖ ^ 2 ≤ b.Θ ^ 2 * b.Φ * gs w n := by
    have e1 : RR (cS_meas l w n c₀) Zo = Cu (𝔪.loc j).d l w n {c₀} Zo :=
      RR_congr (cS_meas l w n c₀) (uS_meas l w n {c₀}) (fun _ _ => Iff.rfl) Zo
    have h3 : ‖Cu (𝔪.loc j).d l w n {c₀} Zo‖ ≤ (∑ a, ‖(𝔪.loc j).θ a‖) * ‖Cu (𝔪.loc j).d l w n {c₀} (𝔪.loc j).F‖ := by
      rw [hZo]
      exact zfr_loc (𝔪.loc j).hΦ hw (𝔪.loc j).θ (fun a G => (L.fam a G).inh) (fun a i' => (L.msk a i').inh) (𝔪.loc j).u (𝔪.loc j).F g n {c₀}
    have h4 : 0 ≤ ∑ a, ‖(𝔪.loc j).θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
    rw [e1]
    refine (pow_le_pow_left₀ (norm_nonneg _) (h3.trans (mul_le_mul_of_nonneg_right L.th (norm_nonneg _))) 2).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hF (sq_nonneg _)
  -- the coefficient sum
  have h5 : (∑ m ∈ pads (𝔪.loc j).bm g n c₀, ‖β m‖) ^ 2 ≤ Dm * WΦ * (b.Θ ^ 2 * b.Φ) := by
    refine le_of_mul_le_mul_left (h1.trans ?_) hg
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hcard hW) h2 (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hW)).trans (le_of_eq ?_)
    ring
  have h6 : 0 ≤ (Dm : ℝ) * WΦ * (b.Θ ^ 2 * b.Φ) := (sq_nonneg _).trans h5
  -- the smaller cell
  have hsub : ∀ y ∈ Ro l w, gi l w s y = gi l w s x → gi l w n y = c₀ := fun y _ h => by
    rw [hc₀]
    exact gi_coarse hw hs h
  have e2 : RR (cS_meas l w s (gi l w s x)) Zo = cu (𝔪.loc j).hΦ s (gi l w s x) (pads (𝔪.loc j).bm g n c₀) β := by
    rw [← RR_sup (cS_meas l w s (gi l w s x)) (cS_meas l w n c₀) (fun y hy h => hsub y hy h) Zo, b2, rr_cu_small hsub, if_pos rfl]
  have hD : 0 ≤ b.D := by linarith [L.D2]
  rw [e2]
  unfold azB
  refine (cu_sq_le (𝔪.loc j).hΦ hw hx rfl hD (L.fam hA.some g).col _ β (Real.le_sqrt_of_sq_le h5)).trans (le_of_eq ?_)
  rw [Real.sq_sqrt h6]

/-- The frozen output vanishes on the cells where the masks are empty. -/
theorem out_zero (hw : 0 < w) (K : ℕ) (g : 𝒢) (i : ℕ) {c : ℤ} (h0 : pads (𝔪.loc j).bm g ((stdS K).ub i) c = ∅) :
    RR (cS_meas l w ((stdS K).ub i) c) (𝔪.out K j g i) = 0 := by
  obtain ⟨β, _, b2⟩ := zfr_cell hw (𝔪.loc j).hΦ (𝔪.loc j).θ (𝔪.loc j).bm (𝔪.loc j).mkf (𝔪.loc j).u (𝔪.loc j).F g (n := (stdS K).ub i)
    (h := (stdS K).ub i) (c₀ := c) (c := c) fun _ _ h => h
  refine Eq.trans b2 ?_
  rw [h0]
  exact sum_empty

/-- **A group without matched columns in the role `j` has no output there**: the frozen output vanishes on all smaller cells. -/
theorem out_inv {nB' : ℕ} (L : 𝔪.Loc H.w0 p nB' S Ac j b Az) (g : 𝒢) (i : ℕ) {s : ℕ} (hs : (stdS p.K).ub i ≤ s) {x : ℝ}
    (h0 : 𝔪.mt j g ((stdS p.K).ub i) (gi l w ((stdS p.K).ub i) x) = ∅) :
    RR (cS_meas l w s (gi l w s x)) (𝔪.out p.K j g i) = 0 := by
  have h1 : pads (𝔪.loc j).bm g ((stdS p.K).ub i) (gi l w ((stdS p.K).ub i) x) = ∅ :=
    subset_empty.1 ((L.pad g _ _).trans (subset_empty.2 h0))
  have hsub : ∀ y ∈ Ro l w, y ∈ cS l w s (gi l w s x) → y ∈ cS l w ((stdS p.K).ub i) (gi l w ((stdS p.K).ub i) x) :=
    fun y _ h => gi_coarse H.w0 hs h
  rw [← RR_sup (cS_meas l w s (gi l w s x)) (cS_meas l w ((stdS p.K).ub i) (gi l w ((stdS p.K).ub i) x)) hsub (𝔪.out p.K j g i),
    out_zero H.w0 p.K g i h1, map_zero]

/-- The condition on the input: normalized mean squares at most `Φ` on all cells which contain an actual use. -/
def InpB (𝔪 : MSrc l w 𝒢) (Ac : 𝒢 → ℕ → ℤ → Prop) (j : Fin 4) (Φ : ℝ) : Prop :=
  ∀ g s x, x ∈ Ro l w → Ac g s (gi l w s x) → ∀ n ≤ s, ‖Cu (𝔪.loc j).d l w n {gi l w n x} (𝔪.loc j).F‖ ^ 2 ≤ Φ * gs w n

/-- **The amplitude hypothesis of `Loc` follows from the other ones** when the input is bounded on the cells with actual uses.  `L` is taken for
no block at all, where the hypotheses `ng` and `amp` are empty. -/
theorem loc_full (L : 𝔪.Loc H.w0 p 0 S Ac j b 0) (hrg : ∀ g s c, Ac g s c → ∃ c' : ℕ, c' < 2 ^ s ∧ c = c') (S1 : ∀ s ∈ S, 4 * p.K ≤ s)
    (hF : InpB 𝔪 Ac j b.Φ) (htop : nB * p.K ≤ 𝔪.N)
    (hng : ∀ x ∈ Ro l w, (univ.filter fun g => ∃ i < nB, (𝔪.mode H.w0 p.K Ac).ret p.K S g i (gi l w ((stdS p.K).vb i) x)).card ≤ b.NG) :
    𝔪.Loc H.w0 p nB S Ac j b (azB Dm WΦ b) where
  D2 := L.D2
  fam := L.fam
  sepd := L.sepd
  msk := L.msk
  len := L.len
  th := L.th
  nF := L.nF
  Φ0 := L.Φ0
  use := L.use
  pad := L.pad
  top := htop
  ng := hng
  Az0 := azB_nonneg H L.Φ0
  amp := by
    rintro g i c _ ⟨s, hs, hb, c', hA, hc⟩
    have hw := H.w0
    have hK := (Inp.K_facts H.O).1
    obtain ⟨c₁, hc1, hc2⟩ := hrg g s _ hA
    have hx : lpt l w s (c' : ℤ) ∈ Ro l w := lpt_root hw (by
      have h1 : c' = c₁ := by exact_mod_cast hc2
      rw [h1]
      exact hc1)
    -- the block of the actual use
    have hvb : (stdS p.K).vb i ≤ s := by
      have h1 := (std_mul hK (S1 s hs)).1
      have h2 : s / p.K * p.K ≤ s := Nat.div_mul_le_self s p.K
      have h3 : i + 2 ≤ s / p.K := by
        have h4 : s / p.K - 4 = i := hb
        omega
      exact (Nat.mul_le_mul_right p.K h3).trans h2
    have hub : (stdS p.K).ub i ≤ (stdS p.K).vb i := (stdS p.K).ubvb i
    have hA' : Ac g s (gi l w s (lpt l w s (c' : ℤ))) := by
      rw [gi_lpt hw]
      exact hA
    have h5 := out_amp H L g i hub hx (hF g s _ hx hA' _ (hub.trans hvb))
    rw [hc] at h5
    exact h5

/-- The mode columns are bounded. -/
theorem mode_col (m : Fin 𝔪.dd) (x : ℝ) : ‖privateColumn 𝔪.φM (fun _ => 𝔪.α₀) m x‖ ≤ 1 + |𝔪.α₀| := by
  have h1 := col_norm_sq 𝔪.φM (fun _ => 𝔪.α₀) m x
  have h2 : ‖𝔪.φM x m‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (φM_one 𝔪 x m)
  refine le_of_sq_le_sq ?_ (add_nonneg zero_le_one (abs_nonneg _))
  rw [h1]
  have h3 : (1 + |𝔪.α₀|) ^ 2 = 1 + 2 * |𝔪.α₀| + 𝔪.α₀ ^ 2 := by
    rw [← sq_abs 𝔪.α₀]
    ring
  rw [h3]
  linarith [abs_nonneg 𝔪.α₀]

/-- **The two amplitude hypotheses of the core estimates** hold at every actual use, with `A₁ = 4 azB` for the lifted frozen outputs and
`A₂ = Bβ² (1 + α₀)²` for the linear sides. -/
theorem core_amp (L : 𝔪.Loc H.w0 p nB S Ac j b Az) (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (LO : (lift H j).Ok HM j b)
    (hF : InpB 𝔪 Ac j b.Φ) (g : 𝒢) (s : ℕ) (x : ℝ) (hx : Ac g s (gi l w s x)) :
    ‖RR (cS_meas l w s (gi l w s x)) ((lift H j).Z g ((stdS p.K).ub (stdB p.K s)))‖ ^ 2 ≤ 4 * azB Dm WΦ b * gs w s ∧
    ‖cu (HM.mΨ j) s (gi l w s x) (sdM ((𝔪.cat H.w0 j g).md HM.O HM.w0 (𝔪.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) x
      ((((𝔪.cat H.w0 j g).md HM.O HM.w0 (𝔪.gau g).ϑ).sy x).list (stdB p.K s)))
        ((𝔪.mode H.w0 p.K Ac).β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x))‖ ^ 2 ≤
          b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2 * gs w s := by
  have hw := H.w0
  have hxR : x ∈ Ro l w := HM.xR (g := g) (s := s) hx
  have hs := (HM.rg g s _ hx).1
  have hv := lpt_vb HM hs
  have hu : (stdS p.K).ub (stdB p.K s) ≤ s := ((stdS p.K).ubvb _).trans hv
  constructor
  · -- the lift commutes with the restriction
    have h1 := out_amp H L g (stdB p.K s) hu hxR (hF g s x hxR hx _ hu)
    have e : RR (cS_meas l w s (gi l w s x)) ((lift H j).Z g ((stdS p.K).ub (stdB p.K s))) =
        RG l w (lb H j g) (RR (cS_meas l w s (gi l w s x)) (𝔪.out p.K j g (stdB p.K s))) :=
      (ptL_comm (lf_op (lb H j g)) (cS_meas l w s (gi l w s x)) (𝔪.out p.K j g (stdB p.K s))).symm
    have h2 : ‖RG l w (lb H j g) (RR (cS_meas l w s (gi l w s x)) (𝔪.out p.K j g (stdB p.K s)))‖ ≤
        2 * ‖RR (cS_meas l w s (gi l w s x)) (𝔪.out p.K j g (stdB p.K s))‖ := ptL_norm (lf_op (lb H j g)) _
    rw [e]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [mul_pow]
    linarith
  · have hb : stdB p.K s < nB := (stdB_ok (Inp.K_facts H.O).1 HM.S1 HM.S2).lt s hs
    have h1 := LO.co g (stdB p.K s) _ hb (ret_of HM hx)
    have h3 : Modes.avl ((𝔪.cat H.w0 j g).md HM.O HM.w0 (𝔪.gau g).ϑ) (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x) =
        (((𝔪.cat H.w0 j g).md HM.O HM.w0 (𝔪.gau g).ϑ).sy x).list (stdB p.K s) := by
      show (((𝔪.cat H.w0 j g).md HM.O HM.w0 (𝔪.gau g).ϑ).sy (lpt l w ((stdS p.K).vb (stdB p.K s))
        (gi l w ((stdS p.K).vb (stdB p.K s)) x))).list (stdB p.K s) = _
      exact loc_list (gi_lpt HM.w0 _ _)
    have h4 : ∑ m ∈ (((𝔪.cat H.w0 j g).md HM.O HM.w0 (𝔪.gau g).ϑ).sy x).list (stdB p.K s),
        ‖(𝔪.mode H.w0 p.K Ac).β j g (stdB p.K s) (gi l w ((stdS p.K).vb (stdB p.K s)) x) m‖ ≤ b.Bβ := by
      rw [← h3]
      exact h1
    refine cu_sq_le (HM.mΨ j) hw hxR rfl (add_nonneg zero_le_one (abs_nonneg _)) (fun m => ae_of_all _ fun y _ => mode_col m y) _ _ ?_
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans h4

end MSrc

end

end TrilinearHilbert.Manuscript.Core

/-!
# The heights for one attempt

`srcG_ok` needs one height `Ht` which bounds the complexity of the columns and the height of Lemma 6.2 for the paths to the primary centres.  The
lengths of these paths are polynomial in the number `P` of the pads, so `Ht` is quasipolynomial in `x + P`, where `x` is the accuracy of the
localization (Section 10.3 of the paper: `log D_* ≤ C (1 + k + P)^C`).

* `po_nmul`, `path_qp` — the height `pathH` is quasipolynomial when the length and the dimension are polynomial;
* `facC_mono` — the constant of the factors grows with the dimension;
* **`ht_ex`** — the choice of `Ht`.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset
open TagPath (pathH log_pathH)
open Chart (facC facC_quasi)
open Core (QP PO pol)
open Sec6 (Vy dL dL_facts dM pM kL d_bound)
open Sec10 (Hs sizes)
open Quasi (qp qp_mono one_le_qp mul_le_qp nat_le_qp)

noncomputable section

theorem po_nmul {ι : Type*} {X : ι → ℝ} (hX : ∀ i, 0 ≤ X i) {m n : ι → ℕ} (hm : PO X fun i => (m i : ℝ)) (hn : PO X fun i => (n i : ℝ)) :
    PO X fun i => ((m i * n i : ℕ) : ℝ) :=
  Core.PO.mono (Core.PO.mul hX hm hn fun _ => Nat.cast_nonneg _) fun i => (Nat.cast_mul (m i) (n i)).le

/-- **The endpoint height of Lemma 6.2** along paths of polynomial length. -/
theorem path_qp {ι : Type*} {X : ι → ℝ} (hX : ∀ i, 0 ≤ X i) {L N H : ι → ℕ} (hL : PO X fun i => (L i : ℝ)) (hN : PO X fun i => (N i : ℝ))
    (hH : QP X fun i => (H i : ℝ)) (h1 : ∀ i, 1 ≤ H i) : QP X fun i => ((pathH (L i) (N i) (H i) : ℕ) : ℝ) := by
  have L0 : ∀ i, (0 : ℝ) ≤ L i := fun i => Nat.cast_nonneg _
  have N0 : ∀ i, (0 : ℝ) ≤ N i := fun i => Nat.cast_nonneg _
  have H0 : ∀ i, (0 : ℝ) ≤ H i := fun i => Nat.cast_nonneg _
  have a1 : QP X fun i => (L i : ℝ) + 2 := Core.QP.add hX hL.qp (Core.QP.const hX 2)
  have a2 : QP X fun i => (N i : ℝ) + 2 := Core.QP.add hX hN.qp (Core.QP.const hX 2)
  have a3 : QP X fun i => (H i : ℝ) + 2 := Core.QP.add hX hH (Core.QP.const hX 2)
  have a4 : QP X fun i => ((L i : ℝ) + 2) * ((N i : ℝ) + 2) * ((H i : ℝ) + 2) :=
    Core.QP.mul hX (Core.QP.mul hX a1 a2 fun i => by linarith [N0 i]) a3 fun i => by linarith [H0 i]
  have one : ∀ i, 1 ≤ ((L i : ℝ) + 2) * ((N i : ℝ) + 2) * ((H i : ℝ) + 2) := fun i =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith [L0 i]) (by linarith [N0 i])) (by linarith [H0 i])
  have a5 : PO X fun i => Real.log (((L i : ℝ) + 2) * ((N i : ℝ) + 2) * ((H i : ℝ) + 2)) :=
    Core.QP.lg a4 fun i => lt_of_lt_of_le one_pos (one i)
  have b1 : PO X fun i => (N i : ℝ) + 1 := Core.PO.add hX hN (Core.PO.const hX 1)
  have b0 : ∀ i, (0 : ℝ) ≤ (N i : ℝ) + 1 := fun i => by linarith [N0 i]
  have b2 : PO X fun i => ((N i : ℝ) + 1) * ((N i : ℝ) + 1) := Core.PO.mul hX b1 b1 b0
  have b3 : PO X fun i => ((N i : ℝ) + 1) * ((N i : ℝ) + 1) * (((N i : ℝ) + 1) * ((N i : ℝ) + 1)) :=
    Core.PO.mul hX b2 b2 fun i => mul_nonneg (b0 i) (b0 i)
  have b4 : PO X fun i => 60 * (((N i : ℝ) + 1) * ((N i : ℝ) + 1) * (((N i : ℝ) + 1) * ((N i : ℝ) + 1))) :=
    Core.PO.mul hX (Core.PO.const hX 60) b3 fun i => mul_nonneg (mul_nonneg (b0 i) (b0 i)) (mul_nonneg (b0 i) (b0 i))
  obtain ⟨C, hC⟩ := Core.PO.mul hX b4 a5 fun i => Real.log_nonneg (one i)
  refine ⟨C, fun i => ?_⟩
  have e : 60 * (((N i : ℝ) + 1) * ((N i : ℝ) + 1) * (((N i : ℝ) + 1) * ((N i : ℝ) + 1))) = 60 * ((N i : ℝ) + 1) ^ 4 := by ring
  have h2 : Real.log ((pathH (L i) (N i) (H i) : ℕ) : ℝ) ≤ C * (1 + X i) ^ C := by
    refine (log_pathH (h1 i)).trans ?_
    rw [← e]
    exact hC i
  exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 h2)

/-- The constant of the factors grows with the dimension. -/
theorem facC_mono {d d' : ℕ} (h : d ≤ d') (H n : ℕ) : facC d H n ≤ facC d' H n := by
  unfold facC
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 28 (Nat.pow_le_pow_right (by norm_num) h))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) 1)) _

/-- **The choice of the height.**  `K` is the logarithmic length, `x ≥ K` the accuracy and `P` the number of the pads.  The constant `C` depends
only on the absolute constants of the localization. -/
theorem ht_ex (m d1 K₁ : ℕ) : ∃ C : ℕ, ∀ (K P : ℕ) (x : ℝ), 1 ≤ K → (K : ℝ) ≤ x → ∀ Hed : ℕ, 1 ≤ Hed → (Hed : ℝ) ≤ qp K₁ x →
    ∃ Ht : ℕ, 1 ≤ Ht ∧ 3 * Hs m K ≤ Ht ∧ (∀ v : Vy (3 * Hs m K), facC v.1.1 (3 * Hs m K) 2 ≤ Ht) ∧
      pathH (Lw (dL d1 (Hs m K)) (pM P (dL d1 (Hs m K)))) ((Lw (dL d1 (Hs m K)) (pM P (dL d1 (Hs m K))) + 2) * dM (Hs m K)) Hed ≤ Ht ∧
      (Ht : ℝ) ≤ qp C (x + P) ∧ ((dM (Hs m K) + dM (Hs m K) : ℕ) : ℝ) ≤ pol C (x + P) := by
  -- the parameters as one family
  obtain ⟨X, hXe⟩ : ∃ X : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1} → ℝ,
      X = fun i => i.1.2.2.1 + (i.1.2.1 : ℝ) := ⟨_, rfl⟩
  have x0 : ∀ i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1}, 0 ≤ i.1.2.2.1 :=
    fun i => (Nat.cast_nonneg _).trans i.2.2.1
  have xX : ∀ (i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1}), i.1.2.2.1 ≤ X i := fun i => by
    rw [hXe]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hX : ∀ (i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1}), 0 ≤ X i := fun i => (x0 i).trans (xX i)
  -- bounds in terms of `x` are bounds in terms of `X`
  have up : ∀ (c : ℕ) (i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1}), (c : ℝ) * (1 + i.1.2.2.1) ^ c ≤ c * (1 + X i) ^ c := fun c i =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [x0 i]) (by linarith [xX i]) c) (Nat.cast_nonneg _)
  have upq : ∀ (c : ℕ) (i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1}), qp c i.1.2.2.1 ≤ qp c (X i) := fun c i => Real.exp_le_exp.2 (up c i)
  have hP : PO X fun i => ((i.1.2.1 : ℕ) : ℝ) := by
    refine ⟨1, fun i => ?_⟩
    rw [Nat.cast_one, one_mul, pow_one, hXe]
    show (i.1.2.1 : ℝ) ≤ 1 + (i.1.2.2.1 + (i.1.2.1 : ℝ))
    linarith [x0 i]
  have hHs : ∀ (i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1}), ((Hs m i.1.1 : ℕ) : ℝ) ≤ qp (m + 10) i.1.2.2.1 := fun i => (sizes m i.2.1 i.2.2.1).2.1
  have hHs2 : ∀ (i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1}), 2 ≤ Hs m i.1.1 := fun i => (sizes m i.2.1 i.2.2.1).1
  have q1 : QP X fun i => ((3 * Hs m i.1.1 : ℕ) : ℝ) :=
    Core.QP.nmul hX (Core.QP.nat hX 3) ⟨m + 10, fun i => (hHs i).trans (upq _ i)⟩
  have pos3 : ∀ (i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1}), (0 : ℝ) < ((3 * Hs m i.1.1 : ℕ) : ℝ) := fun i => Nat.cast_pos.2 (by have := hHs2 i; omega)
  have lg : PO X fun i => Real.log ((3 * Hs m i.1.1 : ℕ) : ℝ) := Core.QP.lg q1 pos3
  have lg0 : ∀ (i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1}), 0 ≤ Real.log ((3 * Hs m i.1.1 : ℕ) : ℝ) := fun i => Real.log_natCast_nonneg _
  have dMl : ∀ (i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1}), ((dM (Hs m i.1.1) : ℕ) : ℝ) ≤ Real.log ((3 * Hs m i.1.1 : ℕ) : ℝ) := fun i => Nat.floor_le (lg0 i)
  have p1 : PO X fun i => ((dM (Hs m i.1.1) : ℕ) : ℝ) := Core.PO.mono lg dMl
  -- the length of the delays
  have p30 : PO X fun i => (((dL d1 (Hs m i.1.1)) ^ 30 : ℕ) : ℝ) :=
    ⟨kL d1 (m + 10), fun i => (d_bound d1 (x0 i) (hHs i)).trans (up _ i)⟩
  have one_d : ∀ i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1},
      1 ≤ dL d1 (Hs m i.1.1) := fun i => le_trans (by norm_num) (dL_facts d1 (Hs m i.1.1)).2.1
  have p01 : PO X fun i => ((dL d1 (Hs m i.1.1) : ℕ) : ℝ) :=
    Core.PO.mono p30 fun i => Nat.cast_le.2 (Nat.le_self_pow (by norm_num) _)
  have p10 : PO X fun i => (((dL d1 (Hs m i.1.1)) ^ 10 : ℕ) : ℝ) :=
    Core.PO.mono p30 fun i => Nat.cast_le.2 (Nat.pow_le_pow_right (one_d i) (by norm_num))
  -- the largest pad and the length of the paths
  have hm : PO X fun i => ((pM i.1.2.1 (dL d1 (Hs m i.1.1)) : ℕ) : ℝ) :=
    Core.PO.nadd hX (po_nmul hX (po_nmul hX (Core.PO.nat hX 20) hP) (Core.PO.nadd hX p30 (Core.PO.nat hX 1))) (po_nmul hX (Core.PO.nat hX 31) hP)
  have hm1 : PO X fun i => ((pM i.1.2.1 (dL d1 (Hs m i.1.1)) + 1 : ℕ) : ℝ) := Core.PO.nadd hX hm (Core.PO.nat hX 1)
  have hl : PO X fun i => ((Lw (dL d1 (Hs m i.1.1)) (pM i.1.2.1 (dL d1 (Hs m i.1.1))) : ℕ) : ℝ) :=
    Core.PO.nadd hX (po_nmul hX (Core.PO.nadd hX p01 (Core.PO.nat hX 1)) (po_nmul hX (po_nmul hX p10 (po_nmul hX (Core.PO.nat hX 100) hm1)) hm1)) hm
  have hn : PO X fun i => (((Lw (dL d1 (Hs m i.1.1)) (pM i.1.2.1 (dL d1 (Hs m i.1.1))) + 2) * dM (Hs m i.1.1) : ℕ) : ℝ) :=
    po_nmul hX (Core.PO.nadd hX hl (Core.PO.nat hX 2)) p1
  have q2 := path_qp hX (H := fun i => i.1.2.2.2) hl hn ⟨K₁, fun i => i.2.2.2.2.trans (upq _ i)⟩ fun i => i.2.2.2.1
  -- the complexity of the columns
  obtain ⟨C₁, hC₁⟩ := facC_quasi
  obtain ⟨c, hc⟩ := lg
  have q3 : QP X fun i => ((facC (dM (Hs m i.1.1)) (3 * Hs m i.1.1) 2 : ℕ) : ℝ) := by
    have h1 : QP X fun i => qp C₁ (Real.log ((3 * Hs m i.1.1 : ℕ) : ℝ)) :=
      ⟨C₁ * (c + 1) ^ C₁ + c * C₁, fun i => Quasi.qp_comp C₁ (c + 1) c (hX i) (lg0 i) (by
        have h2 : (1 : ℝ) ≤ (1 + X i) ^ c := one_le_pow₀ (by linarith [hX i])
        have h3 := hc i
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith)⟩
    refine Core.QP.mono (Core.QP.mul hX h1 (Core.QP.const hX (2 ^ 2)) fun _ => by positivity) fun i => ?_
    exact hC₁ (by have := hHs2 i; omega) (dMl i) 2
  -- the sum
  have q4 := Core.QP.nadd hX (Core.QP.nadd hX (Core.QP.nadd hX q1 q3) q2) (Core.QP.nat hX 1)
  obtain ⟨C₂, hC₂⟩ := q4
  obtain ⟨C₃, hC₃⟩ := Core.PO.nadd hX p1 p1
  refine ⟨C₂ + C₃, ?_⟩
  intro K P x hK hx Hed hH1 hH2
  obtain ⟨i, hi⟩ : ∃ i : {q : ℕ × ℕ × ℝ × ℕ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ (q.2.2.2 : ℝ) ≤ qp K₁ q.2.2.1},
      i = ⟨(K, P, x, Hed), hK, hx, hH1, hH2⟩ := ⟨_, rfl⟩
  have eX : X i = x + P := by
    rw [hXe, hi]
  have h0 : 0 ≤ x + (P : ℝ) := by
    rw [← eX]
    exact hX i
  have r1 := hC₂ i
  have r2 := hC₃ i
  rw [eX] at r1 r2
  subst hi
  obtain ⟨Ht, hHt⟩ : ∃ Ht : ℕ, Ht = 3 * Hs m K + facC (dM (Hs m K)) (3 * Hs m K) 2 + pathH (Lw (dL d1 (Hs m K)) (pM P (dL d1 (Hs m K))))
      ((Lw (dL d1 (Hs m K)) (pM P (dL d1 (Hs m K))) + 2) * dM (Hs m K)) Hed + 1 := ⟨_, rfl⟩
  refine ⟨Ht, by omega, by omega, fun v => ?_, by omega, ?_, ?_⟩
  · have hv : (v.1.1 : ℝ) ≤ Real.log ((3 * Hs m K : ℕ) : ℝ) := by
      have h1 := v.2.dim
      rwa [Fintype.card_fin] at h1
    have h2 : v.1.1 ≤ dM (Hs m K) := Nat.le_floor hv
    have h3 := facC_mono h2 (3 * Hs m K) 2
    omega
  · rw [hHt]
    exact r1.trans (qp_mono (Nat.le_add_right _ _) h0)
  · refine r2.trans ?_
    have h1 : (1 : ℝ) ≤ 1 + (x + P) := by linarith
    have h2 : ((C₃ : ℕ) : ℝ) ≤ ((C₂ + C₃ : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_add_left _ _)
    exact mul_le_mul h2 (pow_le_pow_right₀ h1 (Nat.le_add_left _ _)) (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# The localized outputs of one attempt satisfy `Loc`

* `zfr_equiv`, `zfr_sub`, **`zfr_two`** — the difference of the two root projections of a basic argument is absorbed into the history: one frozen
  output whose family of averages is doubled;
* **`ug_gat`**, `ug_zgat` — on a cell with the inherited property the restricted masks give the same outputs as the original ones;
* `hi_ug` — the local form at a cell depends only on the vectors of the cell;
* `AcZ` — the active cells of a refined group; `acz_use` — they give certificates at all ancestors;
* **`gz_sum`** — at an active cell the sum over the current groups of one colour is the sum over the refined groups which are active there;
* `lcG`, **`lc_out`** — the localized outputs of a leaf, with a root function which does not depend on the cell;
* **`leaf_ref`** — formula (14) as a sum over the refined groups;
* **`srcG_loc`** — the conditions `Loc` of Section 8; the bound of the frozen outputs, the number of the retained groups on a path, and the
  size of the root function are left as hypotheses here; see `Section08/ModeOutputs.lean`.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS cS_meas gi gi_half gs gs_pos PP wd wd_length Fam)
open Mask (GroupData)
open Modes (lpt Zfr gi_lpt lpt_root pads)
open Catalog (Vec crd act act_sub Dat Lab Fil Leaf Tg jj smw)
open LocalFit (ColB ca cr cr_pos cls L2)
open VonNeumann (nrm Admissible)
open TagGraph (TagT)
open Separate (IsRes)
open Side (Sepd pf Zg)
open Sec6 (sfx sfx_len sfx_self pw pw_len pw_sfx BCol Ky Vy Vx TreeP kd tg0)
open Near (ph ph_ok)
open Chart (Atom)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### Linear operations on frozen outputs -/

section Words

variable {𝒢 : Type*} {d : ℕ} {l w : ℝ} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  (hΦ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))) {𝒜 ℬ : Type*} [Fintype 𝒜] [Fintype ℬ]

/-- The family of averages may be renumbered. -/
theorem zfr_equiv (e : ℬ ≃ 𝒜) (θ : 𝒜 → ℂ) (bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)) (mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d))
    (u : 𝒜 → List (ℕ × Bool)) (F : LV d l w) (G : 𝒢) (h : ℕ) :
    Zfr hΦ (fun b => θ (e b)) (fun b => bm (e b)) (fun b => mk (e b)) (fun b => u (e b)) F G h = Zfr hΦ θ bm mk u F G h :=
  Equiv.sum_comp e fun a => θ a • Zg hΦ (bm a) (mk a) (u a) F G h

theorem zfr_sub (θ : 𝒜 → ℂ) (bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)) (mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d))
    (u : 𝒜 → List (ℕ × Bool)) (F F' : LV d l w) (G : 𝒢) (h : ℕ) :
    Zfr hΦ θ bm mk u (F - F') G h = Zfr hΦ θ bm mk u F G h - Zfr hΦ θ bm mk u F' G h := by
  have h1 : ∀ a, θ a • Zg hΦ (bm a) (mk a) (u a) (F - F') G h =
      θ a • Zg hΦ (bm a) (mk a) (u a) F G h - θ a • Zg hΦ (bm a) (mk a) (u a) F' G h := by
    intro a
    rw [← smul_sub]
    refine congrArg (fun y => θ a • y) ?_
    show PP hΦ (bm a G) h (act (pf hΦ (mk a) h) (u a) (F - F')) =
      PP hΦ (bm a G) h (act (pf hΦ (mk a) h) (u a) F) - PP hΦ (bm a G) h (act (pf hΦ (mk a) h) (u a) F')
    rw [act_sub, map_sub]
  unfold Zfr
  rw [sum_congr rfl fun a _ => h1 a, sum_sub_distrib]

/-- The sign of the two projections. -/
def sg (b : Bool) : ℂ := cond b (-1) 1

theorem sg_norm (b : Bool) : ‖sg b‖ = 1 := by
  cases b with
  | false => exact norm_one
  | true => exact (norm_neg (1 : ℂ)).trans norm_one

/-- The masks of a history of length `n` with one more letter at the end, which depends on the second index. -/
def mkb (n : ℕ) (mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)) (m0 : Bool → ℕ → ℤ → Finset (Fin d)) (q : 𝒜 × Bool) (j : ℕ) : ℕ → ℤ → Finset (Fin d) :=
  if j < n then mk q.1 j else m0 q.2

omit [Fintype 𝒜] in
theorem mkb_fam {D : ℝ} {n : ℕ} {mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d)} {m0 : Bool → ℕ → ℤ → Finset (Fin d)}
    (h1 : ∀ a j, Fam l w D (mk a j) birth φ α) (h2 : ∀ b, Fam l w D (m0 b) birth φ α) (q : 𝒜 × Bool) (j : ℕ) :
    Fam l w D (mkb n mk m0 q j) birth φ α := by
  unfold mkb
  by_cases h : j < n
  · rw [if_pos h]
    exact h1 q.1 j
  · rw [if_neg h]
    exact h2 q.2

/-- **The difference of two projections in front of the root function is absorbed into the history.** -/
theorem zfr_two (θ : 𝒜 → ℂ) (bm : 𝒜 → 𝒢 → ℕ → ℤ → Finset (Fin d)) (mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin d))
    (m0 : Bool → ℕ → ℤ → Finset (Fin d)) (n : ℕ) (u : List (ℕ × Bool)) (hu : ∀ q ∈ u, q.1 < n) (F : LV d l w) (G : 𝒢) (h : ℕ) :
    Zfr hΦ θ bm mk (fun _ => u) (PP hΦ (m0 false) h F - PP hΦ (m0 true) h F) G h =
      Zfr hΦ (fun q : 𝒜 × Bool => sg q.2 * θ q.1) (fun q => bm q.1) (mkb n mk m0) (fun _ => u ++ [(n, true)]) F G h := by
  have key : ∀ b : Bool, Zfr hΦ θ bm (fun a j => if j < n then mk a j else m0 b) (fun _ => u ++ [(n, true)]) F G h =
      Zfr hΦ θ bm mk (fun _ => u) (PP hΦ (m0 b) h F) G h := fun b => Zfr_ext hΦ θ bm mk (fun _ => m0 b) n u hu [(0, true)] F G h
  have alg : ∀ (t : ℂ) (X Y : LV d l w), t • X - t • Y = ((-1) * t) • Y + ((1 : ℂ) * t) • X := by
    intro t X Y
    rw [neg_one_mul, one_mul, neg_smul, sub_eq_add_neg, add_comm]
  rw [zfr_sub, ← key false, ← key true]
  have e1 : Zfr hΦ (fun q : 𝒜 × Bool => sg q.2 * θ q.1) (fun q => bm q.1) (mkb n mk m0) (fun _ => u ++ [(n, true)]) F G h =
      ∑ a, ∑ b, (sg b * θ a) • Zg hΦ (bm a) (mkb n mk m0 (a, b)) (u ++ [(n, true)]) F G h :=
    Fintype.sum_prod_type fun q : 𝒜 × Bool => (sg q.2 * θ q.1) • Zg hΦ (bm q.1) (mkb n mk m0 q) (u ++ [(n, true)]) F G h
  have e2 : Zfr hΦ θ bm (fun a j => if j < n then mk a j else m0 false) (fun _ => u ++ [(n, true)]) F G h -
      Zfr hΦ θ bm (fun a j => if j < n then mk a j else m0 true) (fun _ => u ++ [(n, true)]) F G h =
        ∑ a, (θ a • Zg hΦ (bm a) (mkb n mk m0 (a, false)) (u ++ [(n, true)]) F G h -
          θ a • Zg hΦ (bm a) (mkb n mk m0 (a, true)) (u ++ [(n, true)]) F G h) := (sum_sub_distrib _ _).symm
  rw [e1, e2]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  exact alg _ _ _

end Words

/-! ### Outputs with restricted masks -/

section Gated

variable {κ 𝒱 𝒢 𝒢' : Type*} {tg : 𝒱 → TagT} {S : Dat κ 𝒱 𝒢} {cat : List Bool → List (Lab tg)} {B₀ : ℝ}

/-- The vector of a frozen output at a cell. -/
theorem ug_zfr (H : Grow S cat B₀) (N h : ℕ) (m : ℤ) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ)
    (bm : 𝒜 → 𝒢' → ℕ → ℤ → Finset (Fin (gd S cat N))) (mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin (gd S cat N))) (u : 𝒜 → List (ℕ × Bool))
    (F : LV (gd S cat N) S.a S.r) (G : 𝒢') (n : ℕ) : UG S cat H.hr N h m (Zfr (hG H N) θ bm mk u F G n) =
      ∑ a, θ a • UG S cat H.hr N h m (Zg (hG H N) (bm a) (mk a) (u a) F G n) := by
  have h1 := map_sum (Ul (gs_pos H.hr h) (lpt S.a S.r h m) (lG S cat N (wd h m)) (mG S cat N))
    (fun a => θ a • Zg (hG H N) (bm a) (mk a) (u a) F G n) univ
  refine Eq.trans h1 (sum_congr rfl fun a _ => ?_)
  exact map_smul (Ul (gs_pos H.hr h) (lpt S.a S.r h m) (lG S cat N (wd h m)) (mG S cat N)) (θ a) _

/-- **On a cell with the property the restriction of a mask does not change the projection.** -/
theorem ug_gat (H : Grow S cat B₀) {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) {C : List Bool → Prop}
    (hC : C (wd h m)) (i₀ : Fin 4) (t : Tg 𝒢) (p : ℕ) (X : LV (gd S cat N) S.a S.r) :
    UG S cat H.hr N h m (PP (hG H N) (gat C N (msk S cat N i₀ t p)) h X) = UG S cat H.hr N h m (PP (hG H N) (msk S cat N i₀ t p) h X) := by
  obtain ⟨e1, e2, e3⟩ := cell_word H.hr hm
  have hs : sfx (wd h m) N = wd h m := sfx_self _ (by rw [wd_length]; exact hN)
  have hc : C (sfx (wd h m) N) := by
    rw [hs]
    exact hC
  have hg : gat C N (msk S cat N i₀ t p) h m = msk S cat N i₀ t p h m := by
    unfold gat
    exact if_pos hc
  have hM : Mch (fG S cat N) (wG S cat N) (mG S cat N) (lpt S.a S.r h m) (gs S.r h) (lG S cat N (wd h m)) (msk S cat N i₀ t p h m)
      ((S.cel tg (wd h m)).gen (cat (wd h m)) (S.fil (wd h m) i₀ t p)) := by
    rw [e1, e2]
    exact msk_mch H hN hm i₀ t p
  have hb : ∀ i ∈ msk S cat N i₀ t p h m, ∀ x ∈ cS S.a S.r h m, x ∈ bG S cat N i := fun i hi x hx =>
    msk_born H N i₀ t p h m i hi x (e3 hx) hx
  have k1 := U_PP (hG H N) H.hr (S.cel tg (wd h m)) (cat (wd h m)) (S.fil (wd h m) i₀ t p) e3 (lG_inj N (wd h m)) (mu := mG S cat N)
    (fun i => nm_unit H _) (mask := msk S cat N i₀ t p) hb (fG_col H N) hM X
  have k2 := U_PP (hG H N) H.hr (S.cel tg (wd h m)) (cat (wd h m)) (S.fil (wd h m) i₀ t p) e3 (lG_inj N (wd h m)) (mu := mG S cat N)
    (fun i => nm_unit H _) (mask := gat C N (msk S cat N i₀ t p)) (by rw [hg]; exact hb) (fG_col H N) (by rw [hg]; exact hM) X
  exact k2.trans k1.symm

/-- The same for the frozen outputs, for masks which are restricted group by group. -/
theorem ug_zgat (H : Grow S cat B₀) {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (C : 𝒢' → List Bool → Prop)
    {G : 𝒢'} (hC : C G (wd h m)) (i₀ : Fin 4) (t : 𝒢' → Tg 𝒢) {𝒜 : Type*} [Fintype 𝒜] (p : 𝒜 → ℕ) (θ : 𝒜 → ℂ)
    (mk : 𝒜 → ℕ → ℕ → ℤ → Finset (Fin (gd S cat N))) (u : 𝒜 → List (ℕ × Bool)) (F : LV (gd S cat N) S.a S.r) :
    UG S cat H.hr N h m (Zfr (hG H N) θ (fun a G => gat (C G) N (msk S cat N i₀ (t G) (p a))) mk u F G h) =
      UG S cat H.hr N h m (Zfr (hG H N) θ (fun a G => msk S cat N i₀ (t G) (p a)) mk u F G h) := by
  rw [ug_zfr H, ug_zfr H]
  refine sum_congr rfl fun a _ => congrArg (fun y => θ a • y) ?_
  exact ug_gat H hN hm hC i₀ (t G) (p a) (act (pf (hG H N) (mk a) h) (u a) F)

/-- **The local form at a cell depends only on the vectors of the cell.** -/
theorem hi_ug (hr : 0 < S.r) {N h : ℕ} {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) {D₀ : ℝ} {W : ℝ → ℝ → ℂ}
    (hW : Admissible (ca S.a S.r (wd h m)) (cr S.r (wd h m)) D₀ W) {Z Z' : Fin 4 → LV (gd S cat N) S.a S.r}
    (hZ : ∀ i, UG S cat hr N h m (Z i) = UG S cat hr N h m (Z' i)) :
    LocalForm.HI (cr S.r (wd h m)) W (fun i => ph (Z i)) = LocalForm.HI (cr S.r (wd h m)) W fun i => ph (Z' i) := by
  have hrw := cr_pos hr (wd h m)
  have hl2 : ∀ X : LV (gd S cat N) S.a S.r, L2 (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (ph X) := fun X =>
    ⟨(ph_ok X).1, nrm_mem hrw.ne' _ (MeanZero.physL (I := Ro S.a S.r) measurableSet_Ico _ X)⟩
  have h1 := Sec6.fl_cls hrw hW (f := fun i => ph (Z i)) fun i => hl2 (Z i)
  have h2 := Sec6.fl_cls hrw hW (f := fun i => ph (Z' i)) fun i => hl2 (Z' i)
  refine h1.symm.trans (Eq.trans ?_ h2)
  refine congrArg (Catalog.fl (ca S.a S.r (wd h m)) (cr S.r (wd h m)) W) (funext fun i => ?_)
  show cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (ph (Z i))) = cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) (ph (Z' i)))
  rw [← UG_phys hr N hm (Z i), ← UG_phys hr N hm (Z' i), hZ i]

end Gated

/-! ### Active cells of the refined groups -/

section Active

variable {H : ℕ} {Z : ℝ} {B : BCol 5 H Z} {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}
  {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Catalog.Vec (Ky 5 H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}

/-- **The active cells of a refined group.** -/
def AcZ {κ 𝒱 : Type*} (S : Dat κ 𝒱 (ℕ × GroupData)) {T : TreeP} {H N b' c : ℕ} (G : Gz T H N b' c) (h : ℕ) (m : ℤ) : Prop :=
  m ∈ Finset.Ico (0 : ℤ) (2 ^ h) ∧ wd h m ∈ S.Act ∧ G.1.1 ∈ S.gr (wd h m) ∧ Czg G (wd h m)

/-- **An active cell certifies the use of the group at all its ancestors.** -/
theorem acz_use {κ 𝒱 : Type*} {S : Dat κ 𝒱 (ℕ × GroupData)} {T : TreeP} {H N b' c : ℕ} (hr : 0 < r) {G : Gz T H N b' c} {s c' : ℕ}
    (h : AcZ S G s (c' : ℤ)) {n : ℕ} (hn : n ≤ s) : CrtZ S G n (gi a r n (lpt a r s (c' : ℤ))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : c' < 2 ^ s := by
    have := (Finset.mem_Ico.1 h1).2
    exact_mod_cast this
  have hx := lpt_root (l := a) hr hc
  have e1 : pw a r s (lpt a r s (c' : ℤ)) = wd s (c' : ℤ) := congrArg (wd s) (gi_lpt hr s (c' : ℤ))
  have e2 := pw_sfx hr hx hn
  rw [e1] at e2
  exact ⟨wd s (c' : ℤ), h2, by rw [wd_length]; exact hn, e2, h3, h4⟩

/-- **The sum over the current groups of one colour is the sum over the active refined groups.** -/
theorem gz_sum (hT : T.vl = B.vl) (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2)) {Nv : ℕ} (hNv : ∀ u, (T.vl u).length ≤ Nv)
    {N h : ℕ} (hN : h ≤ N) {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (hA : wd h m ∈ Act) (hbad : ¬ T.Bad x y (wd h m)) (c : ℕ)
    (f : ℕ × GroupData → ℂ) :
    ∑ Γ ∈ ((BCol.dat B T x y a r W z Act P).gr (wd h m)).filter (fun Γ => (BCol.dat B T x y a r W z Act P).gc Γ = c), f Γ =
      ∑ G ∈ univ.filter (fun G : Gz T H N (T.d + Nv + 2) c => AcZ (BCol.dat B T x y a r W z Act P) G h m), f G.1.1 := by
  symm
  refine sum_nbij (fun G => G.1.1) ?_ ?_ ?_ fun G _ => rfl
  · intro G hG
    exact mem_filter.2 ⟨(mem_filter.1 hG).2.2.2.1, G.1.2.1⟩
  · intro G hG G' hG' e
    have c1 : Cz T G.1.1.2.z G.2.1.1 (wd h m) := (mem_filter.1 (mem_coe.1 hG)).2.2.2.2
    have c2 : Cz T G'.1.1.2.z G'.2.1.1 (wd h m) := (mem_filter.1 (mem_coe.1 hG')).2.2.2.2
    have e' : G.1.1 = G'.1.1 := e
    rw [← e'] at c2
    exact Prod.ext (Subtype.ext e') (Subtype.ext (Subtype.ext (cz_uniq c1 c2)))
  · intro Γ hΓ
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hΓ)
    have h1' : Γ ∈ (T.vl (wd h m)).toFinset.image fun v => (T.col x y (wd h m) v, T.gp x y (wd h m) v) := h1
    have h2' : Γ.1 = c := h2
    obtain ⟨v, hv, hvΓ⟩ := mem_image.1 h1'
    have hv' : v ∈ T.vl (wd h m) := List.mem_toFinset.1 hv
    have g1 : Γ.2 = T.gp x y (wd h m) v := (congrArg Prod.snd hvΓ).symm
    have g2 : Γ.2 ∈ gbx (T.d + Nv + 2) := by
      rw [g1]
      exact gp_box hsize hbad hv' (hNv _)
    -- the primary centre
    have hz := (T.central hsize hbad hv').z_mem
    rw [← g1, T.size_at, sfx_self (wd h m) le_rfl] at hz
    obtain ⟨z1, z2⟩ := mem_Icc.1 hz
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = (T.vl (wd h m)).getD (Γ.2.z - 1) tg0 := ⟨_, rfl⟩
    have hC : Cz T Γ.2.z v₀ (wd h m) := ⟨z1, z2, hv₀.symm⟩
    have hmem := cz_mem hC
    have hB : v₀ ∈ (B.I (wd h m)).image Sec6.kt := by
      have h3 := hmem
      rw [hT] at h3
      exact (B.mem_vl _).1 h3
    obtain ⟨k, _, hk⟩ := mem_image.1 hB
    have hBt : Separate.Btag (3 * H) v₀.2 := by
      rw [← hk]
      exact (kd k).btag
    have hvt : v₀ ∈ vts T N := mem_biUnion.2 ⟨wd h m, mem_biUnion.2 ⟨h, mem_range.2 (Nat.lt_succ_of_le hN), mem_image.2 ⟨m, hm, rfl⟩⟩,
      List.mem_toFinset.2 hmem⟩
    refine ⟨(⟨Γ, h2', g2⟩, ⟨⟨v₀, hBt⟩, hvt⟩), mem_coe.2 (mem_filter.2 ⟨mem_univ _, hm, hA, h1, hC⟩), rfl⟩

/-! ### The outputs of a leaf -/

/-- The numbers of the doubled family. -/
def eB (𝒜 : Type*) [Fintype 𝒜] : Fin (Fintype.card (𝒜 × Bool)) ≃ 𝒜 × Bool := (Fintype.equivFin (𝒜 × Bool)).symm

/-- The word of a leaf in the slot `i`, followed by the letter of the two root projections. -/
def uB (lf : Leaf) (i : Fin 4) : List (ℕ × Bool) := uu 0 (twd (ℕ × GroupData) lf i) ++ [((lf.wd i).length, true)]

variable (B x y a r W z Act P cat) in
/-- The masks of the two root projections. -/
def m0B (N : ℕ) (i : Fin 4) (o : Bool) : ℕ → ℤ → Finset (Fin (gd (BCol.dat B T x y a r W z Act P) cat N)) :=
  mba (BCol.dat B T x y a r W z Act P) cat N (Abs i (cond o True False))

/-- **The localized outputs of the leaf `lf` in the slot `i`** for the refined groups.  `θ`, `pk` are the weights and the pads of the smeared
words, and `F` is the vector function of the input on the root. -/
def lcG (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) (N b' c : ℕ) (lf : Leaf) (i : Fin 4) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ)
    (pk : 𝒜 → List ℕ) (F : LV (gd (BCol.dat B T x y a r W z Act P) cat N) a r) : Core.LocIn a r (Gz T H N b' c) :=
  locG Gr N b' c i (jj lf i) (nA := Fintype.card (𝒜 × Bool)) (fun q => sg (eB 𝒜 q).2 * θ (eB 𝒜 q).1) (fun q => pk (eB 𝒜 q).1)
    (fun q => mkb (lf.wd i).length (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (m0B B x y a r W z Act P cat N i)
      (eB 𝒜 q)) (fun _ => uB lf i) F

theorem uu_lt (lf : Leaf) (i : Fin 4) : ∀ q ∈ uu 0 (twd (ℕ × GroupData) lf i), q.1 < (lf.wd i).length := by
  intro q hq
  obtain ⟨j, hj, e⟩ := uu_mem _ 0 hq
  have hl : (twd (ℕ × GroupData) lf i).length = (lf.wd i).length := List.length_map _
  omega

/-- **On an active cell the output of a refined group is the output of the group**, with the two root projections of the input. -/
theorem lc_out (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) {N h b' c : ℕ} (hN : h ≤ N) {m : ℤ}
    (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (lf : Leaf) (i : Fin 4) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ) (pk : 𝒜 → List ℕ)
    (F : LV (gd (BCol.dat B T x y a r W z Act P) cat N) a r) {G : Gz T H N b' c} (hC : Czg G (wd h m)) :
    UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m (Zfr (lcG Gr N b' c lf i θ pk F).hΦ (lcG Gr N b' c lf i θ pk F).θ
      (lcG Gr N b' c lf i θ pk F).bm (lcG Gr N b' c lf i θ pk F).mkf (lcG Gr N b' c lf i θ pk F).u (lcG Gr N b' c lf i θ pk F).F G h) =
    UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m (Zfr (hG Gr N) θ (fun a' => bmG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a'))
      (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (fun _ => uu 0 (twd (ℕ × GroupData) lf i))
        (PP (hG Gr N) (mba (BCol.dat B T x y a r W z Act P) cat N (Abs i False)) h F -
          PP (hG Gr N) (mba (BCol.dat B T x y a r W z Act P) cat N (Abs i True)) h F) G.1.1 h) := by
  have s1 := zfr_equiv (hG Gr N) (eB 𝒜) (fun q => sg q.2 * θ q.1)
    (fun q (G : Gz T H N b' c) => gat (Czg G) N (msk (BCol.dat B T x y a r W z Act P) cat N i (.ball G.1.1 (jj lf i)) (pad (pk q.1) 0)))
    (mkb (lf.wd i).length (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (m0B B x y a r W z Act P cat N i))
    (fun _ => uB lf i) F G h
  have s2 := ug_zgat Gr hN hm (fun G : Gz T H N b' c => Czg G) hC i (fun G => .ball G.1.1 (jj lf i)) (fun q : 𝒜 × Bool => pad (pk q.1) 0)
    (fun q => sg q.2 * θ q.1)
    (mkb (lf.wd i).length (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (m0B B x y a r W z Act P cat N i))
    (fun _ => uB lf i) F
  have s3 := zfr_two (hG Gr N) θ
    (fun a' (G : Gz T H N b' c) => msk (BCol.dat B T x y a r W z Act P) cat N i (.ball G.1.1 (jj lf i)) (pad (pk a') 0))
    (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (m0B B x y a r W z Act P cat N i) (lf.wd i).length
    (uu 0 (twd (ℕ × GroupData) lf i)) (uu_lt lf i) F G h
  have t1 := congrArg (UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m) s1
  have t3 := congrArg (UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m) s3.symm
  exact t1.trans (s2.trans t3)

/-- **Formula (14) over the refined groups.**  `Fx i` are root functions with the vectors of the basic arguments at the cell; `Zo i G` is any
function with the vector of the output of the group `G`: the output `lcG` for a basic argument (`lc_out`), and the output with the root function
of the cell for a rolling argument. -/
theorem leaf_ref (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) (hT : T.vl = B.vl)
    (hsize : ∀ u, ((T.vl u).length : ℝ) < (3 / 2 : ℝ) ^ (T.d - 2)) {Nv : ℕ} (hNv : ∀ u, (T.vl u).length ≤ Nv) {N h : ℕ} (hN : h ≤ N) {m : ℤ}
    (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (hA : wd h m ∈ Act) (hbad : ¬ T.Bad x y (wd h m)) {D₀ : ℝ}
    (hW : Admissible (ca a r (wd h m)) (cr r (wd h m)) D₀ (W (wd h m))) (lf : Leaf) {𝒜 : Fin 4 → Type*} [∀ i, Fintype (𝒜 i)]
    {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ} (h1 : ∀ i a', (pk i a').length = (lf.wd i).length + 1 ∧ ∀ p ∈ pk i a', p < P)
    (h3 : ∀ i (Pr : Fil (Vy (3 * H)) → Vec (Ky 5 H Z ⊕ ℕ) →L[ℂ] Vec (Ky 5 H Z ⊕ ℕ)) (w' : List ((ℕ → Fil (Vy (3 * H))) × Bool)),
      w'.length = (lf.wd i).length + 1 → ∀ x' : Vec (Ky 5 H Z ⊕ ℕ), smw Pr P w' x' = ∑ a', θ i a' • act Pr (zw w' (pk i a')) x')
    (Fx : Fin 4 → LV (gd (BCol.dat B T x y a r W z Act P) cat N) a r)
    (hF : ∀ i, UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m (Fx i) = z (wd h m) i)
    (Zo : Fin 4 → Gz T H N (T.d + Nv + 2) lf.col → LV (gd (BCol.dat B T x y a r W z Act P) cat N) a r)
    (hZ : ∀ i G, Czg G (wd h m) → UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m (Zo i G) =
      UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m (Zfr (hG Gr N) (θ i)
        (fun a' => bmG (BCol.dat B T x y a r W z Act P) cat N lf i (pk i a')) (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk i a'))
        (fun _ => uu 0 (twd (ℕ × GroupData) lf i)) (Fx i) G.1.1 h)) :
    (BCol.dat B T x y a r W z Act P).part (wd h m) (cat (wd h m)) lf =
      ∑ G ∈ univ.filter (fun G : Gz T H N (T.d + Nv + 2) lf.col => AcZ (BCol.dat B T x y a r W z Act P) G h m),
        LocalForm.HI (cr r (wd h m)) (W (wd h m)) fun i => ph (Zo i G) := by
  refine (part_glob Gr hN hm hW lf h1 h3 Fx hF).trans ?_
  refine (gz_sum hT hsize hNv hN hm hA hbad lf.col _).trans (sum_congr rfl fun G hG => ?_)
  have hC : Czg G (wd h m) := (mem_filter.1 hG).2.2.2.2
  exact (hi_ug Gr.hr hm hW fun i => hZ i G hC).symm

/-! ### The conditions `Loc` -/

theorem pad_lt {n : ℕ} {ps : List ℕ} (h : ps.length = n + 1 ∧ ∀ p ∈ ps, p < P) (j : ℕ) (hj : j < n + 1) : pad ps j < P :=
  h.2 _ (pad_mem (by rw [h.1]; exact hj))

theorem jj_le (lf : Leaf) (i : Fin 4) : jj lf i ≤ 3 := Nat.lt_succ_iff.1 ((Equiv.swap (0 : Fin 4) (Catalog.third lf.up lf.lo)).symm i).isLt

/-- **The conditions `Loc` of Section 8 for the outputs of one leaf.**  `hsep` is the conclusion of `dat_sepd`; `ex`, `gau`, `α₀` are those of
`msrc_ex`.  The hypotheses `hng`, `hamp` and `hFn` are removed in `Section08/ModeOutputs.lean`. -/
theorem srcG_loc (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) {N b' : ℕ} (lf : Leaf) {𝒜 : Fin 4 → Type*} [∀ i, Fintype (𝒜 i)]
    {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ} (h1 : ∀ i a', (pk i a').length = (lf.wd i).length + 1 ∧ ∀ p ∈ pk i a', p < P)
    (h2 : ∀ i, ∑ a', ‖θ i a'‖ ≤ 1) (F : Fin 4 → LV (gd (BCol.dat B T x y a r W z Act P) cat N) a r)
    (i₀ : Fin (gd (BCol.dat B T x y a r W z Act P) cat N))
    (at₁ : ∀ i : Fin (gd (BCol.dat B T x y a r W z Act P) cat N), Atom (Fin (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1.1))
    (ρ : ∀ G : Gz T H N b' lf.col, Fin 4 → Fin G.2.1.1.1 → ℝ) {𝔰 : Core.Src a r (Gz T H N b' lf.col)}
    (h𝔰 : 𝔰 = srcG (fun j => lcG Gr N b' lf.col lf j (θ j) (pk j) (F j)) (fun _ => rfl) i₀ (fun j => jj lf j) at₁ ρ)
    (gau : ∀ g, Freq.Gau (𝔰.dg g)) (ex : Core.Adr (fun j => (𝔰.loc j).d) (Gz T H N b' lf.col) 𝔰.N → Modes.FExp) (α₀ : ℝ)
    -- the budgets
    {p : Core.Inp} {nB : ℕ} {Sd : Finset ℕ} {Ac : Gz T H N b' lf.col → ℕ → ℤ → Prop} {bd : Core.LBud} {Az : ℝ} {Q Nc : ℕ}
    (hQ : ∀ i u, (B.ls i u).length ≤ Q) (hNc : ∀ u, (cat u).length ≤ Nc) (d0 : 2 ≤ bd.D) (d1 : cB 5 H + 1 ≤ bd.D)
    (d2 : ((4 * Q + Nc : ℕ) : ℝ) ≤ bd.D) (d3 : max Z 1 ≤ bd.D) (hm1 : ∀ i, (lf.wd i).length + 1 ≤ bd.m) (hΘ : 2 ≤ bd.Θ) (hΦ0 : 0 ≤ bd.Φ)
    (hsep : ∀ i : Fin 4, ∃ (Sep : ℕ → Fin (gd (BCol.dat B T x y a r W z Act P) cat N) → Fin (gd (BCol.dat B T x y a r W z Act P) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' lf.col) a r (bG (BCol.dat B T x y a r W z Act P) cat N)
        (fG (BCol.dat B T x y a r W z Act P) cat N) (wG (BCol.dat B T x y a r W z Act P) cat N)
        (fun Γ => msk (BCol.dat B T x y a r W z Act P) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (BCol.dat B T x y a r W z Act P) Γ.1) Sep BΦ W' τ M₀)
    (hAc : ∀ G s c, Ac G s c → AcZ (BCol.dat B T x y a r W z Act P) G s c) (htop : nB * p.K ≤ N)
    -- the pruning
    (hFn : ∀ j, ‖F j‖ ^ 2 ≤ bd.Φ * r) (hAz : 0 ≤ Az)
    (hng : ∀ x' ∈ Ro a r, (univ.filter fun g => ∃ i < nB, ((𝔰.toM gau ex α₀).mode Gr.hr p.K Ac).ret p.K Sd g i
      (gi a r ((Core.stdS p.K).vb i) x')).card ≤ bd.NG) (j : Fin 4)
    (hamp : ∀ g i c, i < nB → ((𝔰.toM gau ex α₀).mode Gr.hr p.K Ac).ret p.K Sd g i c →
      ‖MeanZero.RR (cS_meas a r ((Core.stdS p.K).vb i) c) ((𝔰.toM gau ex α₀).out p.K j g i)‖ ^ 2 ≤ Az * gs r ((Core.stdS p.K).vb i)) :
    (𝔰.toM gau ex α₀).Loc Gr.hr p nB Sd Ac j bd Az := by
  subst h𝔰
  have hr : 0 < r := Gr.hr
  have hfam : ∀ (i : Fin 4) (t : Tg (ℕ × GroupData)) (q : ℕ), Fam a r bd.D (msk (BCol.dat B T x y a r W z Act P) cat N i t q)
      (bG (BCol.dat B T x y a r W z Act P) cat N) (fG (BCol.dat B T x y a r W z Act P) cat N) (wG (BCol.dat B T x y a r W z Act P) cat N) :=
    fun i t q => dat_fam Gr hQ hNc d1 d2 d3 N i t q
  have hfamb : ∀ (i : Fin 4) (o : Bool), Fam a r bd.D (m0B B x y a r W z Act P cat N i o) (bG (BCol.dat B T x y a r W z Act P) cat N)
      (fG (BCol.dat B T x y a r W z Act P) cat N) (wG (BCol.dat B T x y a r W z Act P) cat N) :=
    fun i o => dat_famb Gr hQ hNc d1 d2 d3 N (Abs i (cond o True False))
  have hpad : ∀ q : Fin (Fintype.card (𝒜 j × Bool)), pad (pk j (eB (𝒜 j) q).1) 0 < P := fun q => pad_lt (h1 j _) 0 (Nat.succ_pos _)
  refine
    { D2 := d0
      fam := fun q G => ?_
      sepd := ?_
      msk := fun q i => ?_
      len := fun q => ?_
      th := ?_
      nF := hFn j
      Φ0 := hΦ0
      use := fun G s c h n hn => ?_
      pad := fun G n c => ?_
      top := htop
      ng := hng
      Az0 := hAz
      amp := hamp }
  · have k : Fam a r bd.D (gat (Czg G) N (msk (BCol.dat B T x y a r W z Act P) cat N j (.ball G.1.1 (jj lf j)) (pad (pk j (eB (𝒜 j) q).1) 0)))
        (bG (BCol.dat B T x y a r W z Act P) cat N) (fG (BCol.dat B T x y a r W z Act P) cat N) (wG (BCol.dat B T x y a r W z Act P) cat N) :=
      gat_fam (cz_step _ _) (hfam j _ _) N
    exact k
  · obtain ⟨Sep, BΦ, W', τ, M₀, hS⟩ := hsep j
    refine ⟨Sep, BΦ, W', τ, M₀, fun q => ?_⟩
    have k := gz_sepd (T := T) (H := H) (N := N) hr
      (bm := fun Γ => msk (BCol.dat B T x y a r W z Act P) cat N j (.ball Γ.1 (jj lf j)) (pad (pk j (eB (𝒜 j) q).1) 0)) (hS (jj_le lf j) (hpad q))
    exact k
  · have k := mkb_fam (n := (lf.wd j).length) (mk := fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf j (pk j a'))
      (m0 := m0B B x y a r W z Act P cat N j) (fun a' i' => hfam j _ _) (hfamb j) (eB (𝒜 j) q) i
    exact k
  · show (uB lf j).length ≤ bd.m
    have e : (uB lf j).length = (lf.wd j).length + 1 := by
      unfold uB
      rw [List.length_append, uu_length]
      show ((lf.wd j).map _).length + 1 = _
      rw [List.length_map]
    rw [e]
    exact hm1 j
  · show ∑ q : Fin (Fintype.card (𝒜 j × Bool)), ‖sg (eB (𝒜 j) q).2 * θ j (eB (𝒜 j) q).1‖ ≤ bd.Θ
    have e1 := Equiv.sum_comp (eB (𝒜 j)) fun q : 𝒜 j × Bool => ‖sg q.2 * θ j q.1‖
    have e2 : ∑ q : 𝒜 j × Bool, ‖sg q.2 * θ j q.1‖ = ∑ a', (‖θ j a'‖ + ‖θ j a'‖) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a' _ => ?_
      rw [Fintype.sum_bool, norm_mul, norm_mul, sg_norm, sg_norm, one_mul]
    rw [e1, e2, sum_add_distrib]
    linarith [h2 j]
  · have k : CrtZ (BCol.dat B T x y a r W z Act P) G n (gi a r n (lpt a r s (c : ℤ))) := acz_use hr (hAc G s c h) hn
    exact k
  · intro i hi
    obtain ⟨q, _, hq⟩ := mem_biUnion.1 hi
    exact mem_map.2 ⟨i, pad_mtG N b' lf.col j (jj lf j) G (hpad q) n c hq, rfl⟩

end Active

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# The input of the mode construction for the attempts of Section 10.1

* `tree_gs` — the lengths of the tree of an attempt;
* `bud_ex` — one constant for all budgets, in terms of the parameter `x + P`;
* **`att_src`** — for every leaf of the catalog of an attempt the localized outputs satisfy `Src.Ok`, with constants which depend only on those of
  `attempt_loc`; the cap `Kd` of the graph distance has to be at least the length `Lw` of the paths of Lemma 6.4;
* `att_sep` — the separation hypothesis of `srcG_loc` for an attempt, from `att_sepd`.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV gs wd wd_length)
open Mask (GroupData)
open Catalog (Lab Leaf Sslot jj)
open TagGraph (TagT)
open TagPath (pathH)
open Chart (Atom facC)
open Separate (IsRes)
open Side (Sepd)
open Sec6 (Vy Vx dL dL_facts dM pM nV tree_len ret)
open Sec10 (seg_prt attB attz attD wW Hs SegSet wo wT sizes lsT_len)
open Quasi (qp qp_mono one_le_qp mul_le_qp add_le_qp nat_le_qp)
open scoped Classical

noncomputable section

/-- The lengths of the tree of an attempt. -/
theorem tree_gs (r : ℝ) (n : ℕ) : r * (2 : ℝ) ^ (-(0 + (n : ℤ))) = gs r n := by
  unfold gs
  rw [zero_add, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- **One constant for all budgets.** -/
theorem bud_ex (m d1 K₁ : ℕ) : ∃ C : ℕ, ∀ (K P : ℕ) (x : ℝ), 1 ≤ K → (K : ℝ) ≤ x → ∀ Hed : ℕ, 3 * Hs m K ≤ Hed → (Hed : ℝ) ≤ qp K₁ x →
    ∃ Ht : ℕ, 1 ≤ Ht ∧ 3 * Hs m K ≤ Ht ∧ (∀ v : Vy (3 * Hs m K), facC v.1.1 (3 * Hs m K) 2 ≤ Ht) ∧
      pathH (Lw (dL d1 (Hs m K)) (pM P (dL d1 (Hs m K)))) ((Lw (dL d1 (Hs m K)) (pM P (dL d1 (Hs m K))) + 2) * dM (Hs m K)) Hed ≤ Ht ∧
      (Ht : ℝ) ≤ qp C (x + P) ∧ ((dM (Hs m K) + dM (Hs m K) : ℕ) : ℝ) ≤ Core.pol C (x + P) ∧ max (Real.exp K) 1 ≤ qp C (x + P) ∧
      ∀ ν : ℝ, 0 ≤ ν → ν ≤ qp K₁ x → ((4 * Hs m K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ qp C (x + P) := by
  obtain ⟨C₁, hC₁⟩ := ht_ex m d1 K₁
  refine ⟨C₁ + (2 + (4 + (m + 10)) + K₁), ?_⟩
  intro K P x hK hx Hed hH hH2
  have hx0 : 0 ≤ x := (Nat.cast_nonneg K).trans hx
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hy : 0 ≤ x + (P : ℝ) := add_nonneg hx0 hP0
  obtain ⟨s1, s2, _, s4, _, _⟩ := sizes m hK hx
  have s1' : 2 ≤ Hs m K := s1
  have s2' : ((Hs m K : ℕ) : ℝ) ≤ qp (m + 10) x := s2
  have up : ∀ c : ℕ, qp c x ≤ qp c (x + P) := fun c => Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) c) (Nat.cast_nonneg _))
  obtain ⟨Ht, h1, h2, h3, h4, h5, h6⟩ := hC₁ K P x hK hx Hed (by omega) hH2
  refine ⟨Ht, h1, h2, h3, h4, h5.trans (qp_mono (by omega) hy), h6.trans ?_, ?_, ?_⟩
  · have e1 : (1 : ℝ) ≤ 1 + (x + P) := by linarith
    have e2 : ((C₁ : ℕ) : ℝ) ≤ ((C₁ + (2 + (4 + (m + 10)) + K₁) : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_add_right _ _)
    exact mul_le_mul e2 (pow_le_pow_right₀ e1 (Nat.le_add_right _ _)) (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  · refine max_le ?_ (one_le_qp _ hy)
    exact (s4.trans (up _)).trans (qp_mono (by omega) hy)
  · intro ν hν0 hν
    have k1 : ((4 : ℕ) : ℝ) * ((Hs m K : ℕ) : ℝ) ≤ qp (4 + (m + 10)) x := mul_le_qp hx0 (nat_le_qp 4 hx0) (Nat.cast_nonneg _) s2'
    have k2 := add_le_qp hx0 k1 ((Nat.floor_le hν0).trans hν)
    have e : ((4 * Hs m K + ⌊ν⌋₊ : ℕ) : ℝ) = ((4 : ℕ) : ℝ) * ((Hs m K : ℕ) : ℝ) + ((⌊ν⌋₊ : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul]
    rw [e]
    exact (k2.trans (up _)).trans (qp_mono (by omega) hy)

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}

/-- **The localized outputs of every leaf of an attempt satisfy `Src.Ok`**, for one height `Ht` of the attempt. -/
theorem att_src (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}
    (Gr : Grow (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (hP : 0 < P)
    (hR : ∀ u, ∀ c ∈ cat u, IsRes c.res) {ν : ℝ} (hN : ∀ u, ((cat u).length : ℝ) ≤ ν) (hHed : 3 * Hs m₀ K ≤ Hed) (hH1 : 1 ≤ Hed)
    (hKd : Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K))) ≤ Kd)
    -- the budgets, from `bud_ex`
    {Ht C : ℕ} {y₀ : ℝ} (hy : 0 ≤ y₀) (g1 : 1 ≤ Ht) (g2 : 3 * Hs m₀ K ≤ Ht) (g3 : ∀ v : Vy (3 * Hs m₀ K), facC v.1.1 (3 * Hs m₀ K) 2 ≤ Ht)
    (g4 : pathH (Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K)))) ((Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K))) + 2) * dM (Hs m₀ K)) Hed ≤ Ht)
    (g5 : (Ht : ℝ) ≤ qp C y₀) (g6 : ((dM (Hs m₀ K) + dM (Hs m₀ K) : ℕ) : ℝ) ≤ Core.pol C y₀) (g7 : max (Real.exp K) 1 ≤ qp C y₀)
    (g8 : ((4 * Hs m₀ K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ qp C y₀) (N b' : ℕ)
    (i₀ : Fin (gd (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N)) :
    ∃ at₁ : ∀ i : Fin (gd (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N),
        Atom (Fin (lvx (gn (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N i)).1.1),
      ∀ (lf : Leaf) {𝒜 : Fin 4 → Type*} [∀ i, Fintype (𝒜 i)] (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ)
        (F : Fin 4 → LV (gd (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N) (cellLeft L Q) (L.scale Q.1))
        (ρ : ∀ Γ : Gz ((attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree (L.scale Q.1) (dM (Hs m₀ K)) Hed Kd
          (pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd) (Hs m₀ K) N b' lf.col, Fin 4 → Fin Γ.2.1.1.1 → ℝ),
        (∀ Γ j i, 0 ≤ ρ Γ j i ∧ ρ Γ j i ≤ 1) →
          (srcG (B := attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q))
            (T := (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree (L.scale Q.1) (dM (Hs m₀ K)) Hed Kd
              (pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd) (x := X₁) (y := X₂) (a := cellLeft L Q) (r := L.scale Q.1) (W := wW L Q S w)
            (z := attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (Act := ret (wT L S Q) 𝒟) (P := P) (cat := cat)
            (fun j => lcG (B := attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q))
              (T := (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree (L.scale Q.1) (dM (Hs m₀ K)) Hed Kd
                (pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd) Gr N b' lf.col lf j (θ j) (pk j) (F j))
            (fun _ => rfl) i₀ (fun j => jj lf j) at₁ ρ).Ok C y₀ Ht (4 * Hs m₀ K + ⌊ν⌋₊) := by
  have hQ : ∀ i u, ((attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).ls i u).length ≤ Hs m₀ K := fun i u =>
    (lsT_len hs.data.e₂ hs.data.e₃ (σ.symm i) (u ++ wo L V Q)).le.trans (hs.data.len (σ.symm i) (u ++ wo L V Q))
  have hat := fun i => lab_atom (B := attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q))
    (T := (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree (L.scale Q.1) (dM (Hs m₀ K)) Hed Kd
      (pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd) (x := X₁) (y := X₂) (a := cellLeft L Q) (r := L.scale Q.1) (W := wW L Q S w)
    (z := attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (Act := ret (wT L S Q) 𝒟) (P := P) hR g3 N i
  choose at₁ hat₁ using hat
  refine ⟨at₁, ?_⟩
  intro lf 𝒜 _ θ pk F ρ hρ
  have htop : 20 * (P : ℝ) * (((dL d1 (Hs m₀ K) ^ 30 : ℕ) : ℝ) + 1) + 31 * P ≤ ((pM P (dL d1 (Hs m₀ K)) : ℕ) : ℝ) := le_of_eq (by
    unfold pM
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat])
  exact srcG_ok (B := attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q))
    (T := (attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree (L.scale Q.1) (dM (Hs m₀ K)) Hed Kd
      (pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd) (x := X₁) (y := X₂) Gr (fun _ _ _ => rfl) (fun _ _ => rfl) i₀ (fun j => jj_le lf j) hat₁ hρ
    (fun n => tree_gs (L.scale Q.1) n) hP htop
    (fun v => Nat.le_floor (by
      have h1 := v.2.dim
      rwa [Fintype.card_fin] at h1)) hHed hH1 hKd g4 g2 g1
    (dat_card (B := attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)) hQ fun u => Nat.le_floor (hN u)) hy g6 g5 g8 g7

/-- **The separation hypothesis of `srcG_loc`** for an attempt, with its multiplicity. -/
theorem att_sep (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}
    (Gr : Grow (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) {N : ℕ}
    (hA : ∀ u ∈ ret (wT L S Q) 𝒟, u.length ≤ N ∧ ¬ ((attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)).tree
      (L.scale Q.1) (dM (Hs m₀ K)) Hed Kd (pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd).Bad X₁ X₂ u)
    (hR : ∀ u, ∀ c ∈ cat u, IsRes c.res) {ν τ E : ℝ} (hν : 1 ≤ ν) (hN : ∀ u, ((cat u).length : ℝ) ≤ ν) (hτ0 : 0 ≤ τ)
    (hτ : Sslot (Subtype.val : Vy (3 * Hs m₀ K) → TagT) 5 (3 * Hs m₀ K) (fun s => L.scale Q.1 * (2 : ℝ) ^ (-s)) (dM (Hs m₀ K)) Hed Kd τ)
    (hE : (((dL d1 (Hs m₀ K) + nV (Hs m₀ K) + 2) ^ 10 * (4 * Hs m₀ K + 1) : ℕ) : ℝ) * max (Real.exp K) 1 ^ 2 ≤ E) (hτE : τ * (E * ν) ≤ 1)
    (c : ℕ) (i : Fin 4) :
    ∃ (Sep : ℕ → Fin (gd (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N) →
        Fin (gd (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N) → Prop) (BΦ W' τ' : ℝ),
      ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc (dL d1 (Hs m₀ K) + nV (Hs m₀ K) + 2) c) (cellLeft L Q) (L.scale Q.1)
        (bG (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N)
        (fG (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N)
        (wG (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q)
        (fun Γ => Crt (attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ'
          (((dL d1 (Hs m₀ K) + nV (Hs m₀ K) + 2) ^ 10 * (4 * Hs m₀ K + ⌊ν⌋₊) : ℕ) : ℝ) :=
  ⟨_, _, _, _, fun {_ _} hj hq => att_sepd hs hd p X₁ X₂ 𝒟 Gr hA hR hν hN hτ0 hτ hE hτE i hj hq c⟩

end Attempt

end

end TrilinearHilbert.Manuscript.Sec7

/-!
# All conditions `Loc` for the outputs of an attempt

* `int_cell`, **`emt_cell`** — an input with normalized `L²` norm at most one on a cell;
* **`ng_le`** — the number of the retained groups on a path, when only the uses are kept at which some matched mask of the frozen cell is not
  empty; at the other uses all four frozen outputs vanish (`MSrc.out_inv`);
* **`srcG_full`** — `srcG_loc` without the hypotheses `hng` and `hamp`;
* `att_word`, `att_cell`, **`att_inpB`**, `att_nF` — the inputs of an attempt satisfy the remaining conditions, with `Φ = 1`;
* **`stop_set`**, `stop_union` — the exceptional set of Proposition 8.12 as stopped cells of the attempt.
-/

namespace TrilinearHilbert.Manuscript.Sec7

open Finset MeasureTheory
open MeanZero (LV Ro cS cS_meas gi gs gs_pos wd wd_length lIdx lIdx_wd ca_idx cr_gs root_index emb emb_ae embL_norm_sq emb_sq)
open Mask (GroupData)
open Modes (lpt gi_lpt gi_coarse)
open Catalog (Lab Leaf Tg jj)
open LocalFit (ca cr cr_pos cls cls_coe cls_norm_le)
open VonNeumann (nrm)
open Decomposition (ν0)
open TagGraph (TagT)
open Chart (Atom)
open Side (Sepd Cu uS uS_meas RR_sq)
open Sec6 (sfx sfx_suffix pw pw_sfx BCol Ky Vy Vx TreeP ret)
open Sec10 (SegSet wo wT wo_app)
open scoped Classical

noncomputable section

/-! ### Inputs on cells -/

/-- The mean square on an interval in terms of the normalized function. -/
theorem int_cell {A s : ℝ} (hs : 0 < s) {f : ℝ → ℂ} (h : eLpNorm (nrm A s f) 2 ν0 ≤ 1) : ∫ x in Set.Ico A (A + s), ‖f x‖ ^ 2 ≤ s := by
  have hm : MemLp (nrm A s f) 2 ν0 := LocalFit.mem_of_two h
  have c1 := cls_norm_le hm h
  have c2 : ‖cls (nrm A s f)‖ ^ 2 = ∫ t, ‖f (A + s * t)‖ ^ 2 ∂ν0 := by
    rw [L2_norm_sq_integral]
    refine integral_congr_ae ?_
    filter_upwards [cls_coe hm] with t ht
    rw [ht]
    rfl
  have k := int_resc hs A fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)
  have k1 : ∫ t, ((‖f (A + s * t)‖ ^ 2 : ℝ) : ℂ) ∂ν0 = ((∫ t, ‖f (A + s * t)‖ ^ 2 ∂ν0 : ℝ) : ℂ) := integral_complex_ofReal
  have k2 : ∫ x in Set.Ico A (A + s), ((‖f x‖ ^ 2 : ℝ) : ℂ) = ((∫ x in Set.Ico A (A + s), ‖f x‖ ^ 2 : ℝ) : ℂ) := integral_complex_ofReal
  have k3 : ((∫ t, ‖f (A + s * t)‖ ^ 2 ∂ν0 : ℝ) : ℂ) = ((s⁻¹ : ℝ) : ℂ) * ((∫ x in Set.Ico A (A + s), ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← k1, ← k2]
    exact k
  rw [← Complex.ofReal_mul] at k3
  have k4 : ∫ t, ‖f (A + s * t)‖ ^ 2 ∂ν0 = s⁻¹ * ∫ x in Set.Ico A (A + s), ‖f x‖ ^ 2 := Complex.ofReal_injective k3
  have k5 : s⁻¹ * ∫ x in Set.Ico A (A + s), ‖f x‖ ^ 2 ≤ 1 := by
    rw [← k4, ← c2]
    exact pow_le_one₀ (norm_nonneg _) c1
  have k6 := mul_le_mul_of_nonneg_left k5 hs.le
  rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_one] at k6

/-- **The vector function of an input on a cell** where the input is normalized. -/
theorem emt_cell {a r : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : MemLp f 2 ((volume : Measure ℝ).restrict (Ro a r))) {n : ℕ} {x : ℝ}
    (hx : x ∈ Ro a r) (h : eLpNorm (nrm (lpt a r n (gi a r n x)) (gs r n) f) 2 ν0 ≤ 1) (d : ℕ) :
    ‖Cu d a r n {gi a r n x} (emt d a r f)‖ ^ 2 ≤ gs r n := by
  have hg := gs_pos hr n
  have hmem : MeasurableSet (uS a r n {gi a r n x}) := uS_meas a r n _
  have e0 : uS a r n {gi a r n x} ∩ Ro a r = Set.Ico (lpt a r n (gi a r n x)) (lpt a r n (gi a r n x) + gs r n) := by
    have h1 : cS a r n (gi a r n x) ⊆ Ro a r := Modes.cell_root hr hx rfl
    have h2 : cS a r n (gi a r n x) ∩ Ro a r = cS a r n (gi a r n x) := Set.inter_eq_left.2 h1
    exact h2.trans (Modes.cell_eq hr n (gi a r n x))
  have e1 : ‖Cu d a r n {gi a r n x} (emt d a r f)‖ ^ 2 =
      ∫ y, (uS a r n {gi a r n x}).indicator (fun y => ‖f y‖ ^ 2) y ∂((volume : Measure ℝ).restrict (Ro a r)) := by
    rw [emt_eq hf]
    refine (RR_sq hmem (emb d hf)).trans (integral_congr_ae ?_)
    filter_upwards [emb_ae (d := d) hf] with y hy
    by_cases hyc : y ∈ uS a r n {gi a r n x}
    · rw [Set.indicator_of_mem hyc, Set.indicator_of_mem hyc, hy, embL_norm_sq]
    · rw [Set.indicator_of_notMem hyc, Set.indicator_of_notMem hyc]
  rw [e1, integral_indicator hmem, Measure.restrict_restrict hmem, e0]
  exact int_cell hg h

/-- The cell of a word, for any root. -/
theorem cell_gen {a r : ℝ} {h : ℕ} {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) :
    lpt a r h m = ca a r (wd h m) ∧ gs r h = cr r (wd h m) := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
  have e1 := lIdx_wd h h1 h2
  have e2 := wd_length h m
  constructor
  · rw [ca_idx, e1, e2]
    rfl
  · rw [cr_gs, e2]

/-! ### The groups on a path -/

section Count

variable {H : ℕ} {Z : ℝ} {B : BCol 5 H Z} {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}
  {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Catalog.Vec (Ky 5 H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}

variable (B x y a r W z Act P cat) in
/-- **The visible uses**: active cells of the group at which some matched mask of the frozen cell of the block is not empty. -/
def AcV (N b' : ℕ) (lf : Leaf) (K : ℕ) (G : Gz T H N b' lf.col) (s : ℕ) (c : ℤ) : Prop :=
  AcZ (BCol.dat B T x y a r W z Act P) G s c ∧ ∃ j : Fin 4,
    (mtG B x y a r W z Act P cat N b' lf.col j (jj lf j) G ((Core.stdS K).ub (Core.stdB K s))
      (gi a r ((Core.stdS K).ub (Core.stdB K s)) (lpt a r s c))).Nonempty

/-- The frozen depth of the block of an actual depth lies above it. -/
theorem ub_le {K s : ℕ} (hK : 1 ≤ K) (h : 4 * K ≤ s) : (Core.stdS K).ub (Core.stdB K s) ≤ s := by
  have h1 := (Core.std_mul hK h).2.1
  have h2 : s / K - 4 ≤ s / K := Nat.sub_le _ _
  exact (Nat.mul_le_mul_right K h2).trans h1

set_option maxHeartbeats 2000000 in
/-- Cardinalities of filters for arbitrary decidability instances. -/
private theorem card_filter_dec {α : Type*} [Fintype α] {p q : α → Prop} {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ a, p a → q a) :
    (@Finset.filter α p dp univ).card ≤ (@Finset.filter α q dq univ).card :=
  Finset.card_le_card fun a ha => Finset.mem_filter.2 ⟨mem_univ a, h a (Finset.mem_filter.1 ha).2⟩

/-- **The number of the retained groups on a path.**  `M₀` is the bound `cnt` of Lemma 6.5 for the largest masks of the four roles. -/
theorem ng_le (hr : 0 < r) {N b' : ℕ} {lf : Leaf} {K nB : ℕ} (hK : 1 ≤ K) {Sd : Finset ℕ} (S1 : ∀ s ∈ Sd, 4 * K ≤ s)
    {Ac : Gz T H N b' lf.col → ℕ → ℤ → Prop} (hAc : ∀ G s c, Ac G s c → AcV B x y a r W z Act P cat N b' lf K G s c) {M₀ : ℝ} {NG : ℕ}
    (hc : ∀ j : Fin 4, ∀ y' ∈ Ro a r, ((univ.filter fun q : Gz T H N b' lf.col × Fin (gd (BCol.dat B T x y a r W z Act P) cat N) =>
      ∃ h, CrtZ (BCol.dat B T x y a r W z Act P) q.1 h (gi a r h y') ∧
        q.2 ∈ mtG B x y a r W z Act P cat N b' lf.col j (jj lf j) q.1 h (gi a r h y')).card : ℝ) ≤ M₀)
    (hNG : 4 * M₀ ≤ NG) {x' : ℝ} (hx : x' ∈ Ro a r) :
    (univ.filter fun G : Gz T H N b' lf.col => ∃ i < nB, ∃ s ∈ Sd, Core.stdB K s = i ∧ ∃ c' : ℕ, Ac G s c' ∧
      gi a r ((Core.stdS K).vb i) (lpt a r s (c' : ℤ)) = gi a r ((Core.stdS K).vb i) x').card ≤ NG := by
  obtain ⟨A, hA⟩ : ∃ A : Fin 4 → Finset (Gz T H N b' lf.col × Fin (gd (BCol.dat B T x y a r W z Act P) cat N)), A = fun j =>
      univ.filter fun q => ∃ h, CrtZ (BCol.dat B T x y a r W z Act P) q.1 h (gi a r h x') ∧
        q.2 ∈ mtG B x y a r W z Act P cat N b' lf.col j (jj lf j) q.1 h (gi a r h x') := ⟨_, rfl⟩
  have hcA : ∀ j, ((A j).card : ℝ) ≤ M₀ := fun j => by
    rw [hA]
    exact hc j x' hx
  have hsub : (univ.filter fun G : Gz T H N b' lf.col => ∃ i < nB, ∃ s ∈ Sd, Core.stdB K s = i ∧ ∃ c' : ℕ, Ac G s c' ∧
      gi a r ((Core.stdS K).vb i) (lpt a r s (c' : ℤ)) = gi a r ((Core.stdS K).vb i) x') ⊆ univ.biUnion fun j => (A j).image Prod.fst := by
    intro G hG
    obtain ⟨i, _, s, hs, hb, c', hAG, he⟩ := (mem_filter.1 hG).2
    obtain ⟨hZ, j, k, hk⟩ := hAc G s c' hAG
    have hu := ub_le hK (S1 s hs)
    rw [hb] at hk hu
    have e : gi a r ((Core.stdS K).ub i) (lpt a r s (c' : ℤ)) = gi a r ((Core.stdS K).ub i) x' := gi_coarse hr ((Core.stdS K).ubvb i) he
    have hC := acz_use (a := a) hr hZ hu
    rw [e] at hk hC
    refine mem_biUnion.2 ⟨j, mem_univ j, mem_image.2 ⟨(G, k), ?_, rfl⟩⟩
    rw [hA]
    exact mem_filter.2 ⟨mem_univ _, (Core.stdS K).ub i, hC, hk⟩
  have h1 : ((univ.biUnion fun j => (A j).image Prod.fst).card : ℝ) ≤ NG := by
    have h2 : (univ.biUnion fun j => (A j).image Prod.fst).card ≤ ∑ j, (A j).card :=
      card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le)
    have h3 : ((∑ j, (A j).card : ℕ) : ℝ) ≤ 4 * M₀ := by
      rw [Nat.cast_sum]
      refine (sum_le_sum fun j _ => hcA j).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ((Nat.cast_le.2 h2).trans h3).trans hNG
  exact (card_le_card hsub).trans (Nat.cast_le.1 h1)

set_option maxHeartbeats 2000000 in
/-- **All conditions `Loc` for the outputs of one leaf**, for the visible uses.  `hsep` is the conclusion of `att_sepd`, `H𝔪` that of `msrc_ex`,
and the inputs satisfy `hFn`, `hF`.  No cells have been removed. -/
theorem srcG_full (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) {N b' : ℕ} (lf : Leaf) {𝒜 : Fin 4 → Type*} [∀ i, Fintype (𝒜 i)]
    {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ} (h1 : ∀ i a', (pk i a').length = (lf.wd i).length + 1 ∧ ∀ p ∈ pk i a', p < P)
    (h2 : ∀ i, ∑ a', ‖θ i a'‖ ≤ 1) (F : Fin 4 → LV (gd (BCol.dat B T x y a r W z Act P) cat N) a r)
    (i₀ : Fin (gd (BCol.dat B T x y a r W z Act P) cat N))
    (at₁ : ∀ i : Fin (gd (BCol.dat B T x y a r W z Act P) cat N), Atom (Fin (lvx (gn (BCol.dat B T x y a r W z Act P) cat N i)).1.1))
    (ρ : ∀ G : Gz T H N b' lf.col, Fin 4 → Fin G.2.1.1.1 → ℝ) {𝔰 : Core.Src a r (Gz T H N b' lf.col)}
    (h𝔰 : 𝔰 = srcG (fun j => lcG Gr N b' lf.col lf j (θ j) (pk j) (F j)) (fun _ => rfl) i₀ (fun j => jj lf j) at₁ ρ)
    (gau : ∀ g, Freq.Gau (𝔰.dg g)) (ex : Core.Adr (fun j => (𝔰.loc j).d) (Gz T H N b' lf.col) 𝔰.N → Modes.FExp) (α₀ : ℝ)
    {p : Core.Inp} {X : ℝ} {Df Dt : ℕ} {δc WΦ : ℝ} (H𝔪 : (𝔰.toM gau ex α₀).Ok p X Df Dt δc WΦ)
    -- the budgets
    {nB : ℕ} {Sd : Finset ℕ} {Ac : Gz T H N b' lf.col → ℕ → ℤ → Prop} {bd : Core.LBud} {Q Nc : ℕ}
    (hQ : ∀ i u, (B.ls i u).length ≤ Q) (hNc : ∀ u, (cat u).length ≤ Nc) (d0 : 2 ≤ bd.D) (d1 : cB 5 H + 1 ≤ bd.D)
    (d2 : ((4 * Q + Nc : ℕ) : ℝ) ≤ bd.D) (d3 : max Z 1 ≤ bd.D) (hm1 : ∀ i, (lf.wd i).length + 1 ≤ bd.m) (hΘ : 2 ≤ bd.Θ) (hΦ0 : 0 ≤ bd.Φ)
    (hP : 0 < P) {M₀ : ℝ}
    (hsep : ∀ i : Fin 4, ∃ (Sep : ℕ → Fin (gd (BCol.dat B T x y a r W z Act P) cat N) → Fin (gd (BCol.dat B T x y a r W z Act P) cat N) → Prop)
      (BΦ W' τ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' lf.col) a r (bG (BCol.dat B T x y a r W z Act P) cat N)
        (fG (BCol.dat B T x y a r W z Act P) cat N) (wG (BCol.dat B T x y a r W z Act P) cat N)
        (fun Γ => msk (BCol.dat B T x y a r W z Act P) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (BCol.dat B T x y a r W z Act P) Γ.1) Sep BΦ W' τ M₀)
    (hNG : 4 * M₀ ≤ bd.NG)
    -- the uses
    (hAc : ∀ G s c, Ac G s c → AcV B x y a r W z Act P cat N b' lf p.K G s c) (hrg : ∀ G s c, Ac G s c → ∃ c' : ℕ, c' < 2 ^ s ∧ c = c')
    (S1 : ∀ s ∈ Sd, 4 * p.K ≤ s) (htop : nB * p.K ≤ N)
    -- the inputs
    (hFn : ∀ j, ‖F j‖ ^ 2 ≤ bd.Φ * r) (j : Fin 4) (hF : Core.MSrc.InpB (𝔰.toM gau ex α₀) Ac j bd.Φ) :
    (𝔰.toM gau ex α₀).Loc H𝔪.w0 p nB Sd Ac j bd (Core.MSrc.azB Dt WΦ bd) := by
  have hr : 0 < r := Gr.hr
  have hK := (Core.Inp.K_facts H𝔪.O).1
  have hsep' : ∀ i : Fin 4, ∃ (Sep : ℕ → Fin (gd (BCol.dat B T x y a r W z Act P) cat N) →
      Fin (gd (BCol.dat B T x y a r W z Act P) cat N) → Prop) (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P →
        Sepd (𝒢 := Gc b' lf.col) a r (bG (BCol.dat B T x y a r W z Act P) cat N) (fG (BCol.dat B T x y a r W z Act P) cat N)
          (wG (BCol.dat B T x y a r W z Act P) cat N) (fun Γ => msk (BCol.dat B T x y a r W z Act P) cat N i (.ball Γ.1 j) q)
          (fun Γ => Crt (BCol.dat B T x y a r W z Act P) Γ.1) Sep BΦ W' τ M₀ := by
    intro i
    obtain ⟨Sep, BΦ, W', τ, hS⟩ := hsep i
    exact ⟨Sep, BΦ, W', τ, M₀, hS⟩
  -- the conditions for no block at all
  have L0 : (𝔰.toM gau ex α₀).Loc H𝔪.w0 p 0 Sd Ac j bd 0 :=
    srcG_loc Gr lf h1 h2 F i₀ at₁ ρ h𝔰 gau ex α₀ hQ hNc d0 d1 d2 d3 hm1 hΘ hΦ0 hsep' (fun G s c h => (hAc G s c h).1)
      ((Nat.zero_mul p.K).le.trans (Nat.zero_le N)) hFn le_rfl
      (fun x' _ => (card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ hq => by
        obtain ⟨i, hi, _⟩ := hq
        exact Nat.not_lt_zero i hi)).le.trans (Nat.zero_le _)) j
      fun g i c hi => absurd hi (Nat.not_lt_zero i)
  -- the counts for the largest masks
  have hcnt : ∀ i : Fin 4, ∀ y' ∈ Ro a r, ((univ.filter fun q : Gz T H N b' lf.col × Fin (gd (BCol.dat B T x y a r W z Act P) cat N) =>
      ∃ h, CrtZ (BCol.dat B T x y a r W z Act P) q.1 h (gi a r h y') ∧
        q.2 ∈ mtG B x y a r W z Act P cat N b' lf.col i (jj lf i) q.1 h (gi a r h y')).card : ℝ) ≤ M₀ := by
    intro i y' hy
    obtain ⟨Sep, BΦ, W', τ, hS⟩ := hsep i
    have k := gz_sepd (T := T) (H := H) (N := N) hr
      (bm := fun Γ => msk (BCol.dat B T x y a r W z Act P) cat N i (.ball Γ.1 (jj lf i)) (P - 1)) (hS (jj_le lf i) (Nat.sub_lt hP one_pos))
    exact k.cnt y' hy
  subst h𝔰
  exact Core.MSrc.loc_full H𝔪 L0 hrg S1 hF htop fun x' hx =>
    (card_filter_dec fun g hg => hg).trans (ng_le (nB := nB) hr hK S1 hAc hcnt hNG hx)

end Count

/-! ### The inputs of an attempt -/

section Inputs

variable {c0 C0 qe Λ η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)}

/-- The words of the segment are closed under passing to an ancestor. -/
theorem suf_mem (hp : ∀ (c : Bool) (u : List Bool), c :: u ∈ G → u ∈ G) {u v : List Bool} (h : v <:+ u) (hu : u ∈ G) : v ∈ G := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact hu
  | cons c t ih => exact ih (hp c _ hu)

/-- The active words of an attempt belong to the segment. -/
theorem att_word (hs : SegSet c0 C0 qe 5 K N₁ Λ η L V S₀ w σ f Y G M M' L₂ L₃) (hQ : cellInterval L Q ⊆ cellInterval L V) (hSS : S ⊆ S₀)
    (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) {𝒟 : Finset (List Bool)} {t : List Bool} (ht : t ∈ ret (wT L S Q) 𝒟) :
    t ++ wo L V Q ∈ G := by
  obtain ⟨⟨I, hI, rfl⟩, _⟩ := ht
  rw [← wo_app hQ (hSQ I hI)]
  exact hs.word I (hSS hI)

/-- **The inputs are normalized on all cells which contain a word of the segment.** -/
theorem att_cell (hs : SegSet c0 C0 qe 5 K N₁ Λ η L V S₀ w σ f Y G M M' L₂ L₃) (hQ : cellInterval L Q ⊆ cellInterval L V) (i : Fin 4) {x : ℝ}
    (hx : x ∈ Ro (cellLeft L Q) (L.scale Q.1)) {s : ℕ} (hG : wd s (gi (cellLeft L Q) (L.scale Q.1) s x) ++ wo L V Q ∈ G) {n : ℕ} (hn : n ≤ s)
    (d : ℕ) : ‖Cu d (cellLeft L Q) (L.scale Q.1) n {gi (cellLeft L Q) (L.scale Q.1) n x} (emt d (cellLeft L Q) (L.scale Q.1) (f i))‖ ^ 2 ≤
      gs (L.scale Q.1) n := by
  have hr := L.scale_pos Q.1
  refine emt_cell hr (inp_mem hs hQ i) hx ?_ d
  obtain ⟨e1, e2⟩ := cell_gen (a := cellLeft L Q) (r := L.scale Q.1) (root_index hr n hx)
  obtain ⟨g1, g2⟩ := Sec10.ca_below hQ (wd n (gi (cellLeft L Q) (L.scale Q.1) n x))
  rw [e1, e2, g1, g2]
  refine hs.data.two i _ (suf_mem hs.parent ?_ hG)
  -- the ancestor
  have h1 : sfx (pw (cellLeft L Q) (L.scale Q.1) s x) n = pw (cellLeft L Q) (L.scale Q.1) n x := pw_sfx hr hx hn
  obtain ⟨t, ht⟩ := sfx_suffix (pw (cellLeft L Q) (L.scale Q.1) s x) n
  rw [h1] at ht
  refine ⟨t, ?_⟩
  rw [← List.append_assoc]
  exact congrArg (· ++ wo L V Q) ht

/-- **The condition `InpB` for an attempt**, with `Φ = 1`. -/
theorem att_inpB (hs : SegSet c0 C0 qe 5 K N₁ Λ η L V S₀ w σ f Y G M M' L₂ L₃) (hQ : cellInterval L Q ⊆ cellInterval L V) (hSS : S ⊆ S₀)
    (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) {𝒟 : Finset (List Bool)} {𝒢 : Type*} {𝔪 : Core.MSrc (cellLeft L Q) (L.scale Q.1) 𝒢}
    {Ac : 𝒢 → ℕ → ℤ → Prop} {j i : Fin 4} (hF : (𝔪.loc j).F = emt (𝔪.loc j).d (cellLeft L Q) (L.scale Q.1) (f i))
    (hAc : ∀ g s c, Ac g s c → wd s c ∈ ret (wT L S Q) 𝒟) : Core.MSrc.InpB 𝔪 Ac j 1 := by
  intro g s x hx hA n hn
  rw [hF, one_mul]
  exact att_cell hs hQ i hx (att_word hs hQ hSS hSQ (hAc g s _ hA)) hn _

/-- The norm of the inputs on the root of the attempt. -/
theorem att_nF (hs : SegSet c0 C0 qe 5 K N₁ Λ η L V S₀ w σ f Y G M M' L₂ L₃) (hQ : cellInterval L Q ⊆ cellInterval L V)
    (hG : wo L V Q ∈ G) (i : Fin 4) (d : ℕ) : ‖emt d (cellLeft L Q) (L.scale Q.1) (f i)‖ ^ 2 ≤ 1 * L.scale Q.1 := by
  have hr := L.scale_pos Q.1
  obtain ⟨g1, g2⟩ := Sec10.ca_below hQ []
  have h1 : eLpNorm (nrm (ca (cellLeft L Q) (L.scale Q.1) []) (cr (L.scale Q.1) []) (f i)) 2 ν0 ≤ 1 := by
    rw [g1, g2]
    exact hs.data.two i _ hG
  have e1 : cr (L.scale Q.1) [] = L.scale Q.1 := by
    show L.scale Q.1 * (1 / 2) ^ 0 = L.scale Q.1
    rw [pow_zero, mul_one]
  have e2 : ca (cellLeft L Q) (L.scale Q.1) [] = cellLeft L Q := by
    have h2 : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) (2 ^ 0) := Finset.mem_Ico.2 ⟨le_rfl, by norm_num⟩
    have h3 := (cell_gen (a := cellLeft L Q) (r := L.scale Q.1) h2).1
    have h4 : wd 0 (0 : ℤ) = [] := rfl
    rw [h4] at h3
    rw [← h3]
    show cellLeft L Q + ((0 : ℤ) : ℝ) * gs (L.scale Q.1) 0 = cellLeft L Q
    rw [Int.cast_zero, zero_mul, add_zero]
  rw [e1, e2] at h1
  rw [emt_eq (inp_mem hs hQ i), emb_sq, one_mul]
  exact int_cell hr h1

end Inputs

/-! ### The stopped cells of an exceptional set -/

section Stops

variable {L : GridLattice} {Q : GridCell}

/-- **An exceptional set of an attempt as stopped cells.**  Outside stopped cells of total length at most `e |Q|` no cell of `S` is contained in
the set `E`.  This is applied to the exceptional set of Proposition 8.12 (`tops_ex`). -/
theorem stop_set {e : ℝ} (he0 : 0 ≤ e) (he : e < 1) (S : Finset GridCell) (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) {E : Set ℝ}
    (hE : (Modes.mur (cellLeft L Q) (L.scale Q.1)) E ≤ ENNReal.ofReal (e * L.scale Q.1)) :
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ e * L.scale Q.1 ∧
      ∀ I ∈ S, (¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J) →
        ¬ (cS (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (cellLeft L I)) ⊆ E) := by
  have hr := L.scale_pos Q.1
  obtain ⟨g, hg⟩ : ∃ g : GridCell → ℕ × ℤ, g = fun I => (Sec10.dw Q I, gi (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (cellLeft L I)) := ⟨_, rfl⟩
  have hrange : ∀ J ∈ S.image g, ∃ c : ℕ, c < 2 ^ J.1 ∧ J.2 = c := by
    intro J hJ
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hJ
    obtain ⟨h1, h2⟩ := Sec10.index_range (hSQ I hI)
    rw [hg]
    refine ⟨(gi (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (cellLeft L I)).toNat, ?_, (Int.toNat_of_nonneg h1).symm⟩
    have h3 := Int.toNat_of_nonneg h1
    have h4 : (((gi (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (cellLeft L I)).toNat : ℕ) : ℤ) < ((2 ^ Sec10.dw Q I : ℕ) : ℤ) := by
      rw [h3, Nat.cast_pow, Nat.cast_ofNat]
      exact h2
    exact Int.ofNat_lt.1 h4
  obtain ⟨St₀, s1, _, s3, s4⟩ := Sec10.stop_cells hr (mul_nonneg he0 hr.le) hE (S.image g) hrange
  -- the words of the maximal cells
  have hinj : Set.InjOn (fun J : ℕ × ℤ => wd J.1 J.2) (St₀ : Set (ℕ × ℤ)) := by
    intro J hJ J' hJ' h
    obtain ⟨c, hc, ec⟩ := hrange J (s1 (mem_coe.1 hJ))
    obtain ⟨c', hc', ec'⟩ := hrange J' (s1 (mem_coe.1 hJ'))
    have h' : wd J.1 J.2 = wd J'.1 J'.2 := h
    have l1 : J.1 = J'.1 := by
      have h1 := congrArg List.length h'
      rwa [wd_length, wd_length] at h1
    have l2 : J.2 = J'.2 := by
      have h1 := congrArg lIdx h'
      rwa [lIdx_wd J.1 (by rw [ec]; exact Int.natCast_nonneg c) (by rw [ec]; exact_mod_cast hc),
        lIdx_wd J'.1 (by rw [ec']; exact Int.natCast_nonneg c') (by rw [ec']; exact_mod_cast hc')] at h1
    exact Prod.ext l1 l2
  have hsum : ∑ v ∈ St₀.image (fun J : ℕ × ℤ => wd J.1 J.2), cr (L.scale Q.1) v ≤ e * L.scale Q.1 := by
    rw [sum_image hinj]
    refine le_trans (le_of_eq (sum_congr rfl fun J _ => ?_)) s3
    rw [cr_gs, wd_length]
  obtain ⟨St, t1, t2, t3⟩ := Sec10.stop_words he _ hsum
  refine ⟨St, t1, t2, fun I hI hno hIE => ?_⟩
  obtain ⟨J, hJ, j1, j2⟩ := s4 (g I) (mem_image_of_mem g hI) (by rw [hg]; exact hIE)
  refine t3 I (hSQ I hI) hno (wd J.1 J.2) (mem_image_of_mem (fun J : ℕ × ℤ => wd J.1 J.2) hJ) ?_
  -- the word of the maximal cell is a suffix of the word of `I`
  rw [hg] at j1 j2
  have hx : cellLeft L I ∈ Ro (cellLeft L Q) (L.scale Q.1) := hSQ I hI (Sec10.left_mem_iv L I)
  have h1 : gi (cellLeft L Q) (L.scale Q.1) J.1 (cellLeft L I) = J.2 := j2 rfl
  have h2 := pw_sfx hr hx j1
  have h3 : pw (cellLeft L Q) (L.scale Q.1) J.1 (cellLeft L I) = wd J.1 J.2 := congrArg (wd J.1) h1
  rw [h3] at h2
  rw [← h2]
  exact sfx_suffix _ _

/-- Two families of stopped cells together. -/
theorem stop_union {e e' : ℝ} {St St' : Finset GridCell} (h1 : ∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1)
    (h1' : ∀ J ∈ St', cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) (h2 : ∑ J ∈ St, L.scale J.1 ≤ e * L.scale Q.1)
    (h2' : ∑ J ∈ St', L.scale J.1 ≤ e' * L.scale Q.1) :
    (∀ J ∈ St ∪ St', cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St ∪ St', L.scale J.1 ≤ (e + e') * L.scale Q.1 ∧
      ∀ I : GridCell, (¬ ∃ J ∈ St ∪ St', cellInterval L I ⊆ cellInterval L J) →
        (¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J) ∧ ¬ ∃ J ∈ St', cellInterval L I ⊆ cellInterval L J := by
  refine ⟨fun J hJ => (mem_union.1 hJ).elim (h1 J) (h1' J), ?_, fun I hI => ⟨?_, ?_⟩⟩
  · have h3 : ∑ J ∈ St ∪ St', L.scale J.1 ≤ ∑ J ∈ St, L.scale J.1 + ∑ J ∈ St', L.scale J.1 := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun J _ => (L.scale_pos J.1).le)
    rw [add_mul]
    linarith
  · rintro ⟨J, hJ, h⟩
    exact hI ⟨J, mem_union_left _ hJ, h⟩
  · rintro ⟨J, hJ, h⟩
    exact hI ⟨J, mem_union_right _ hJ, h⟩

end Stops

end

end TrilinearHilbert.Manuscript.Sec7
