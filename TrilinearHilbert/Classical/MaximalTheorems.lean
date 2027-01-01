/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section07.Lemma7_1

/-!
# The weighted maximal theorem and Rubio de Francia extrapolation

## Contents

1. The maximal function of a weighted measure on the line
2. The scalar weighted maximal theorem
3. `A_p` weights: products of `A_1` weights and prescribed characteristics
4. The extrapolation theorem of Rubio de Francia
-/

/-!
# The maximal function of a weighted measure on the line

* `thin_cover` — a finite family of intervals has a subfamily with the same union and overlap at most two;
* `avgM`, `maxM` — averages and the maximal function over rational intervals, for a measure `μ` on `ℝ`;
* `weakM` — the weak type (1,1) estimate, with a constant that does not depend on `μ`;
* **`strongM`** — the strong type `(p,p)` estimate for `p > 1`, with a constant that depends on `p` only.
-/

namespace TrilinearHilbert.Manuscript.Classic

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

/-! ### Real powers -/

theorem rpow_anti {a b : ℝ≥0∞} (h : a ≤ b) {y : ℝ} (hy : y ≤ 0) : b ^ y ≤ a ^ y := by
  have e : ∀ c : ℝ≥0∞, c ^ y = (c ^ (-y))⁻¹ := fun c => by rw [← ENNReal.rpow_neg, neg_neg]
  rw [e a, e b]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h (by linarith))

/-- Cancellation of a finite positive factor. -/
theorem cancel {a b z : ℝ≥0∞} (h0 : z ≠ 0) (ht : z ≠ ⊤) (h : a * z ≤ b * z) : a ≤ b := by
  have e : ∀ c : ℝ≥0∞, c * z * z⁻¹ = c := fun c => by rw [mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one]
  have h1 : a * z * z⁻¹ ≤ b * z * z⁻¹ := mul_le_mul' h le_rfl
  rwa [e, e] at h1

/-! ### The covering lemma -/

/-- **Overlap at most two**: a finite family of intervals has a subfamily with the same union in which no point lies in three intervals. -/
theorem thin_cover {ι : Type*} (a b : ι → ℝ) (F : Finset ι) : ∃ G : Finset ι, G ⊆ F ∧ (∀ x, ∀ i ∈ F, x ∈ Icc (a i) (b i) → ∃ j ∈ G, x ∈ Icc (a j) (b j)) ∧
    ∀ x, (G.filter fun i => x ∈ Icc (a i) (b i)).card ≤ 2 := by
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases h : ∀ x, (F.filter fun i => x ∈ Icc (a i) (b i)).card ≤ 2
    · exact ⟨F, Finset.Subset.refl F, fun x i hi hx => ⟨i, hi, hx⟩, h⟩
    · obtain ⟨x, hx⟩ := not_forall.1 h
      obtain ⟨T, hT⟩ : ∃ T, T = F.filter fun i => x ∈ Icc (a i) (b i) := ⟨_, rfl⟩
      rw [← hT] at hx
      have hTm : ∀ i ∈ T, i ∈ F ∧ x ∈ Icc (a i) (b i) := fun i hi => by
        rw [hT] at hi
        exact Finset.mem_filter.1 hi
      have hne : T.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨l, hl, hlm⟩ := Finset.exists_min_image T a hne
      obtain ⟨r, hr, hrm⟩ := Finset.exists_max_image T b hne
      have c1 : T.card - 1 ≤ (T.erase l).card := Finset.pred_card_le_card_erase
      have c2 : (T.erase l).card - 1 ≤ ((T.erase l).erase r).card := Finset.pred_card_le_card_erase
      obtain ⟨k, hk⟩ : ((T.erase l).erase r).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨kr, hk⟩ := Finset.mem_erase.1 hk
      obtain ⟨kl, hkT⟩ := Finset.mem_erase.1 hk
      obtain ⟨hkF, hkx⟩ := hTm k hkT
      obtain ⟨G, g1, g2, g3⟩ := ih (F.erase k) (Finset.erase_ssubset hkF)
      refine ⟨G, g1.trans (Finset.erase_subset k F), fun z i hi hz => ?_, g3⟩
      by_cases hik : i = k
      · rw [hik] at hz
        have xl := (hTm l hl).2
        have xr := (hTm r hr).2
        rcases le_total z x with hzx | hzx
        · exact g2 z l (Finset.mem_erase.2 ⟨kl.symm, (hTm l hl).1⟩) ⟨(hlm k hkT).trans hz.1, hzx.trans xl.2⟩
        · exact g2 z r (Finset.mem_erase.2 ⟨kr.symm, (hTm r hr).1⟩) ⟨xr.1.trans hzx, hz.2.trans (hrm k hkT)⟩
      · exact g2 z i (Finset.mem_erase.2 ⟨hik, hi⟩) hz

/-! ### Averages and the maximal function -/

/-- The average over a closed interval. -/
def avgM (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ := (μ (Icc a b))⁻¹ * ∫⁻ x in Icc a b, f x ∂μ

/-- **The maximal function** over rational intervals. -/
def maxM (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ⨆ c : ℚ × ℚ, if (c.1 : ℝ) < (c.2 : ℝ) ∧ y ∈ Icc (c.1 : ℝ) (c.2 : ℝ) then avgM μ f (c.1 : ℝ) (c.2 : ℝ) else 0

/-- Intervals have positive finite measure. -/
def Fat (μ : Measure ℝ) : Prop := ∀ a b : ℝ, a < b → μ (Icc a b) ≠ 0 ∧ μ (Icc a b) ≠ ⊤

variable {μ : Measure ℝ} {f g : ℝ → ℝ≥0∞}

theorem le_maxM (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) {c : ℚ × ℚ} (hc : (c.1 : ℝ) < (c.2 : ℝ)) {y : ℝ} (hy : y ∈ Icc (c.1 : ℝ) (c.2 : ℝ)) :
    avgM μ f (c.1 : ℝ) (c.2 : ℝ) ≤ maxM μ f y := by
  have h := le_iSup (fun c : ℚ × ℚ => if (c.1 : ℝ) < (c.2 : ℝ) ∧ y ∈ Icc (c.1 : ℝ) (c.2 : ℝ) then avgM μ f (c.1 : ℝ) (c.2 : ℝ) else 0) c
  exact (le_of_eq (if_pos ⟨hc, hy⟩).symm).trans h

theorem maxM_le {y : ℝ} {S : ℝ≥0∞} (h : ∀ c : ℚ × ℚ, (c.1 : ℝ) < (c.2 : ℝ) → y ∈ Icc (c.1 : ℝ) (c.2 : ℝ) → avgM μ f (c.1 : ℝ) (c.2 : ℝ) ≤ S) :
    maxM μ f y ≤ S := by
  refine iSup_le fun c => ?_
  by_cases hc : (c.1 : ℝ) < (c.2 : ℝ) ∧ y ∈ Icc (c.1 : ℝ) (c.2 : ℝ)
  · rw [if_pos hc]
    exact h c hc.1 hc.2
  · rw [if_neg hc]
    exact zero_le

theorem avgM_mono (h : ∀ x, f x ≤ g x) (a b : ℝ) : avgM μ f a b ≤ avgM μ g a b := mul_le_mul' le_rfl (lintegral_mono h)

theorem maxM_mono (h : ∀ x, f x ≤ g x) (y : ℝ) : maxM μ f y ≤ maxM μ g y :=
  maxM_le fun _ hc hy => (avgM_mono h _ _).trans (le_maxM μ g hc hy)

theorem maxM_meas (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) : Measurable (maxM μ f) := by
  unfold maxM
  refine Measurable.iSup fun c => ?_
  by_cases hc : (c.1 : ℝ) < (c.2 : ℝ)
  · have e : (fun y => if (c.1 : ℝ) < (c.2 : ℝ) ∧ y ∈ Icc (c.1 : ℝ) (c.2 : ℝ) then avgM μ f (c.1 : ℝ) (c.2 : ℝ) else 0) =
        (Icc (c.1 : ℝ) (c.2 : ℝ)).indicator fun _ => avgM μ f (c.1 : ℝ) (c.2 : ℝ) := by
      funext y
      by_cases hy : y ∈ Icc (c.1 : ℝ) (c.2 : ℝ)
      · rw [if_pos ⟨hc, hy⟩, indicator_of_mem hy]
      · rw [if_neg fun h => hy h.2, indicator_of_notMem hy]
    rw [e]
    exact measurable_const.indicator measurableSet_Icc
  · have e : (fun y => if (c.1 : ℝ) < (c.2 : ℝ) ∧ y ∈ Icc (c.1 : ℝ) (c.2 : ℝ) then avgM μ f (c.1 : ℝ) (c.2 : ℝ) else 0) = fun _ => 0 := by
      funext y
      rw [if_neg fun h => hc h.1]
    rw [e]
    exact measurable_const

/-- The mass of an interval with a large average. -/
theorem mass_of_avg (hμ : Fat μ) {a b : ℝ} (hab : a < b) {lam : ℝ≥0∞} (h : lam < avgM μ f a b) : lam * μ (Icc a b) ≤ ∫⁻ x in Icc a b, f x ∂μ := by
  obtain ⟨h0, ht⟩ := hμ a b hab
  have h1 : lam * μ (Icc a b) ≤ avgM μ f a b * μ (Icc a b) := mul_le_mul' h.le le_rfl
  refine h1.trans (le_of_eq ?_)
  unfold avgM
  rw [mul_right_comm, ENNReal.inv_mul_cancel h0 ht, one_mul]

/-! ### The weak type estimate -/

/-- A finite union of intervals with large averages. -/
theorem weak_fin (hμ : Fat μ) (hf : Measurable f) {lam : ℝ≥0∞} {ι : Type*} (a b : ι → ℝ) (F : Finset ι) (hab : ∀ i ∈ F, a i < b i)
    (h : ∀ i ∈ F, lam < avgM μ f (a i) (b i)) : lam * μ (⋃ i ∈ F, Icc (a i) (b i)) ≤ 2 * ∫⁻ x, f x ∂μ := by
  obtain ⟨G, g1, g2, g3⟩ := thin_cover a b F
  have hsub : (⋃ i ∈ F, Icc (a i) (b i)) ⊆ ⋃ j ∈ G, Icc (a j) (b j) := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨j, hj, hx⟩ := g2 x i hi hx
    exact mem_iUnion₂.2 ⟨j, hj, hx⟩
  have h1 : μ (⋃ j ∈ G, Icc (a j) (b j)) ≤ ∑ j ∈ G, μ (Icc (a j) (b j)) := measure_biUnion_finset_le G _
  have h2 : ∑ j ∈ G, lam * μ (Icc (a j) (b j)) ≤ ∑ j ∈ G, ∫⁻ x, (Icc (a j) (b j)).indicator f x ∂μ := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [lintegral_indicator measurableSet_Icc]
    exact mass_of_avg hμ (hab j (g1 hj)) (h j (g1 hj))
  have h3 : ∀ x, ∑ j ∈ G, (Icc (a j) (b j)).indicator f x ≤ 2 * f x := fun x => by
    have e1 : ∑ j ∈ G, (Icc (a j) (b j)).indicator f x = ∑ j ∈ G.filter (fun i => x ∈ Icc (a i) (b i)), f x := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => indicator_apply _ _ _
    rw [e1, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul' ?_ le_rfl
    exact_mod_cast g3 x
  calc lam * μ (⋃ i ∈ F, Icc (a i) (b i)) ≤ lam * ∑ j ∈ G, μ (Icc (a j) (b j)) := mul_le_mul' le_rfl ((measure_mono hsub).trans h1)
    _ = ∑ j ∈ G, lam * μ (Icc (a j) (b j)) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ G, ∫⁻ x, (Icc (a j) (b j)).indicator f x ∂μ := h2
    _ = ∫⁻ x, ∑ j ∈ G, (Icc (a j) (b j)).indicator f x ∂μ := (lintegral_finsetSum G fun j _ => hf.indicator measurableSet_Icc).symm
    _ ≤ ∫⁻ x, 2 * f x ∂μ := lintegral_mono h3
    _ = 2 * ∫⁻ x, f x ∂μ := lintegral_const_mul 2 hf

/-- Continuity from below along the finite subunions. -/
theorem meas_union (μ : Measure ℝ) {ι : Type*} [Countable ι] (S : ι → Set ℝ) {B : ℝ≥0∞} (h : ∀ F : Finset ι, μ (⋃ i ∈ F, S i) ≤ B) : μ (⋃ i, S i) ≤ B := by
  obtain ⟨U, hU⟩ : ∃ U : Finset ι → Set ℝ, U = fun F => ⋃ i ∈ F, S i := ⟨_, rfl⟩
  have hm : ∀ F G : Finset ι, F ⊆ G → U F ⊆ U G := fun F G hFG x hx => by
    rw [hU] at hx ⊢
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨i, hFG hi, hx⟩
  have hsub : (⋃ i, S i) ⊆ ⋃ F, U F := fun x hx => by
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨{i}, ?_⟩
    rw [hU]
    exact mem_iUnion₂.2 ⟨i, Finset.mem_singleton_self i, hx⟩
  have hd : Directed (· ⊆ ·) U := fun F G => ⟨F ∪ G, hm _ _ Finset.subset_union_left, hm _ _ Finset.subset_union_right⟩
  refine (measure_mono hsub).trans ?_
  rw [hd.measure_iUnion]
  refine iSup_le fun F => ?_
  rw [hU]
  exact h F

/-- **The weak type (1,1) estimate.** -/
theorem weakM (hμ : Fat μ) (hf : Measurable f) {lam : ℝ≥0∞} (h0 : lam ≠ 0) (ht : lam ≠ ⊤) :
    μ {x | lam < maxM μ f x} ≤ 3 * lam⁻¹ * ∫⁻ x, f x ∂μ := by
  have hsub : {x | lam < maxM μ f x} ⊆ ⋃ c : {c : ℚ × ℚ // (c.1 : ℝ) < (c.2 : ℝ) ∧ lam < avgM μ f (c.1 : ℝ) (c.2 : ℝ)},
      Icc (c.1.1 : ℝ) (c.1.2 : ℝ) := by
    intro x hx
    have hx' : lam < maxM μ f x := hx
    obtain ⟨c, hc⟩ := lt_iSup_iff.1 hx'
    by_cases h : (c.1 : ℝ) < (c.2 : ℝ) ∧ x ∈ Icc (c.1 : ℝ) (c.2 : ℝ)
    · rw [if_pos h] at hc
      exact mem_iUnion.2 ⟨⟨c, h.1, hc⟩, h.2⟩
    · rw [if_neg h] at hc
      exact (not_lt_zero hc).elim
  refine (measure_mono hsub).trans (meas_union μ _ fun F => ?_)
  have h1 := weak_fin hμ hf (fun c : {c : ℚ × ℚ // (c.1 : ℝ) < (c.2 : ℝ) ∧ lam < avgM μ f (c.1 : ℝ) (c.2 : ℝ)} => (c.1.1 : ℝ)) (fun c => (c.1.2 : ℝ)) F
    (fun c _ => c.2.1) (fun c _ => c.2.2)
  have h2 := mul_le_mul' (le_refl lam⁻¹) h1
  rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul] at h2
  refine h2.trans ?_
  have e : lam⁻¹ * (2 * ∫⁻ x, f x ∂μ) = 2 * lam⁻¹ * ∫⁻ x, f x ∂μ := by ring
  rw [e]
  exact mul_le_mul' (mul_le_mul' (by norm_num) le_rfl) le_rfl

/-! ### The strong type estimate -/

theorem maxM_bound (hμ : Fat μ) {A : ℝ≥0∞} (hA : ∀ x, f x ≤ A) (y : ℝ) : maxM μ f y ≤ A := by
  refine maxM_le fun c hc _ => ?_
  obtain ⟨h0, ht⟩ := hμ _ _ hc
  have h1 : ∫⁻ x in Icc (c.1 : ℝ) (c.2 : ℝ), f x ∂μ ≤ A * μ (Icc (c.1 : ℝ) (c.2 : ℝ)) := by
    rw [← setLIntegral_const]
    exact lintegral_mono hA
  refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
  rw [mul_comm A, ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]

theorem maxM_add (hf : Measurable f) (g : ℝ → ℝ≥0∞) (y : ℝ) : maxM μ (fun x => f x + g x) y ≤ maxM μ f y + maxM μ g y := by
  refine maxM_le fun c hc hy => ?_
  have e : avgM μ (fun x => f x + g x) (c.1 : ℝ) (c.2 : ℝ) = avgM μ f (c.1 : ℝ) (c.2 : ℝ) + avgM μ g (c.1 : ℝ) (c.2 : ℝ) := by
    unfold avgM
    rw [lintegral_add_left hf, mul_add]
  rw [e]
  exact add_le_add (le_maxM μ f hc hy) (le_maxM μ g hc hy)

/-- The weak type estimate with the mass of the large values only. -/
theorem tailM (hμ : Fat μ) (hf : Measurable f) {t : ℝ} (ht : 0 < t) : μ {x | ENNReal.ofReal t < maxM μ f x} ≤
    3 * (ENNReal.ofReal (t / 2))⁻¹ * ∫⁻ x in {x | ENNReal.ofReal (t / 2) < f x}, f x ∂μ := by
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = ENNReal.ofReal (t / 2) := ⟨_, rfl⟩
  have t2 : 0 < t / 2 := by linarith
  have l0 : lam ≠ 0 := by
    rw [hlam]
    exact (ENNReal.ofReal_pos.2 t2).ne'
  have lt : lam ≠ ⊤ := by
    rw [hlam]
    exact ENNReal.ofReal_ne_top
  rw [← hlam]
  have hS : MeasurableSet {x | lam < f x} := measurableSet_lt measurable_const hf
  obtain ⟨g, hg⟩ : ∃ g, g = {x | lam < f x}.indicator f := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    exact hf.indicator hS
  have hle : ∀ x, f x ≤ lam + g x := fun x => by
    by_cases hx : lam < f x
    · have e : g x = f x := by
        rw [hg]
        exact indicator_of_mem (s := {x | lam < f x}) hx f
      rw [e]
      exact le_add_self
    · exact (not_lt.1 hx).trans le_self_add
  have hsub : {x | ENNReal.ofReal t < maxM μ f x} ⊆ {x | lam < maxM μ g x} := by
    intro x hx
    have hx' : ENNReal.ofReal t < maxM μ f x := hx
    show lam < maxM μ g x
    by_contra hn
    have h1 := (maxM_mono (μ := μ) hle x).trans (maxM_add (measurable_const : Measurable fun _ : ℝ => lam) g x)
    have h2 := h1.trans (add_le_add (maxM_bound hμ (fun _ => le_refl lam) x) (not_lt.1 hn))
    have e : lam + lam = ENNReal.ofReal t := by
      rw [hlam, ← ENNReal.ofReal_add t2.le t2.le]
      congr 1
      ring
    rw [e] at h2
    exact absurd hx' (not_lt.2 h2)
  refine (measure_mono hsub).trans ((weakM hμ hgm l0 lt).trans (le_of_eq ?_))
  rw [hg, lintegral_indicator hS]

/-- The strong type estimate for bounded functions. -/
theorem strong_bdd (hμ : Fat μ) {p : ℝ} (hp : 1 < p) (hf : Measurable f) {A : ℝ≥0∞} (hAt : A ≠ ⊤) (hA : ∀ x, f x ≤ A) :
    ∫⁻ x, maxM μ f x ^ p ∂μ ≤ strongMaximalConstant p * ∫⁻ x, f x ^ p ∂μ := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => (maxM μ f x).toReal := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun x => 2 * (f x).toReal := ⟨_, rfl⟩
  have Mt : ∀ x, maxM μ f x ≠ ⊤ := fun x => ((maxM_bound hμ hA x).trans_lt (lt_top_iff_ne_top.2 hAt)).ne
  have ft : ∀ x, f x ≠ ⊤ := fun x => ((hA x).trans_lt (lt_top_iff_ne_top.2 hAt)).ne
  have eF : ∀ x, ENNReal.ofReal (F x) = maxM μ f x := fun x => by
    rw [hF]
    exact ENNReal.ofReal_toReal (Mt x)
  have eG : ∀ x, ENNReal.ofReal (G x) = 2 * f x := fun x => by
    rw [hG]
    show ENNReal.ofReal (2 * (f x).toReal) = _
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal (ft x), ENNReal.ofReal_ofNat]
  have F0 : ∀ x, 0 ≤ F x := fun x => by
    rw [hF]
    exact ENNReal.toReal_nonneg
  have G0 : ∀ x, 0 ≤ G x := fun x => by
    rw [hG]
    exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have Fm : Measurable F := by
    rw [hF]
    exact (maxM_meas μ f).ennreal_toReal
  have Gm : Measurable G := by
    rw [hG]
    exact measurable_const.mul hf.ennreal_toReal
  have lF : ∀ t : ℝ, 0 < t → {x | t < F x} = {x | ENNReal.ofReal t < maxM μ f x} := fun t ht => by
    ext x
    show t < F x ↔ ENNReal.ofReal t < maxM μ f x
    rw [← eF x]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).symm
  have lG : ∀ t : ℝ, 0 < t → {x | t < G x} = {x | ENNReal.ofReal (t / 2) < f x} := fun t ht => by
    ext x
    show t < G x ↔ ENNReal.ofReal (t / 2) < f x
    have e : f x = ENNReal.ofReal (f x).toReal := (ENNReal.ofReal_toReal (ft x)).symm
    rw [e, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith : 0 ≤ t / 2), hG]
    show t < 2 * (f x).toReal ↔ t / 2 < (f x).toReal
    constructor <;> intro h <;> linarith
  obtain ⟨ν, hν⟩ : ∃ ν, ν = μ.withDensity f := ⟨_, rfl⟩
  have p1 : 0 < p - 1 := by linarith
  have hd : ∀ t : ℝ, 0 < t → μ {x | t < F x} * ENNReal.ofReal (t ^ (p - 1)) ≤ 6 * (ν {x | t < G x} * ENNReal.ofReal (t ^ (p - 2))) := fun t ht => by
    have hS : MeasurableSet {x | ENNReal.ofReal (t / 2) < f x} := measurableSet_lt measurable_const hf
    rw [lF t ht, lG t ht, hν, withDensity_apply _ hS]
    refine (mul_le_mul' (tailM hμ hf ht) le_rfl).trans (le_of_eq ?_)
    rw [mul_right_comm, tail_factor p t ht]
    ring
  have c1 := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := F) (Filter.Eventually.of_forall F0) Fm.aemeasurable (by linarith : 0 < p)
  have c2 := lintegral_rpow_eq_lintegral_meas_lt_mul ν (f := G) (Filter.Eventually.of_forall G0) Gm.aemeasurable p1
  have e2 : p - 1 - 1 = p - 2 := by ring
  rw [e2] at c2
  have q0 : ENNReal.ofReal (p - 1) ≠ 0 := (ENNReal.ofReal_pos.2 p1).ne'
  have c3 : ∫⁻ t in Ioi (0 : ℝ), ν {x | t < G x} * ENNReal.ofReal (t ^ (p - 2)) = (ENNReal.ofReal (p - 1))⁻¹ * ∫⁻ x, ENNReal.ofReal (G x ^ (p - 1)) ∂ν := by
    rw [c2, ← mul_assoc, ENNReal.inv_mul_cancel q0 ENNReal.ofReal_ne_top, one_mul]
  have c4 : ∫⁻ x, ENNReal.ofReal (G x ^ (p - 1)) ∂ν = (2 : ℝ≥0∞) ^ (p - 1) * ∫⁻ x, f x ^ p ∂μ := by
    have hm : Measurable fun x => ENNReal.ofReal (G x ^ (p - 1)) := ENNReal.measurable_ofReal.comp (Gm.pow_const _)
    rw [hν, lintegral_withDensity_eq_lintegral_mul μ hf hm, ← lintegral_const_mul _ (hf.pow_const p)]
    refine lintegral_congr fun x => ?_
    show f x * ENNReal.ofReal (G x ^ (p - 1)) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg (G0 x) p1.le, eG, ENNReal.mul_rpow_of_nonneg _ _ p1.le]
    have e3 : f x ^ p = f x * f x ^ (p - 1) := by
      have e4 : f x ^ (1 + (p - 1)) = f x ^ (1 : ℝ) * f x ^ (p - 1) := ENNReal.rpow_add_of_nonneg _ _ zero_le_one p1.le
      rwa [ENNReal.rpow_one, add_sub_cancel] at e4
    rw [e3]
    ring
  have c0 : ∀ x, ENNReal.ofReal (F x ^ p) = maxM μ f x ^ p := fun x => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (F0 x) (by linarith), eF]
  calc ∫⁻ x, maxM μ f x ^ p ∂μ = ∫⁻ x, ENNReal.ofReal (F x ^ p) ∂μ := lintegral_congr fun x => (c0 x).symm
    _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {x | t < F x} * ENNReal.ofReal (t ^ (p - 1)) := c1
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), 6 * (ν {x | t < G x} * ENNReal.ofReal (t ^ (p - 2))) :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht => hd t ht)
    _ = strongMaximalConstant p * ∫⁻ x, f x ^ p ∂μ := by
        rw [lintegral_const_mul' _ _ (by norm_num : (6 : ℝ≥0∞) ≠ ⊤), c3, c4]
        unfold strongMaximalConstant
        ring

theorem maxM_iSup {g : ℕ → ℝ → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) (hm : Monotone g) (y : ℝ) :
    maxM μ (fun x => ⨆ n, g n x) y ≤ ⨆ n, maxM μ (g n) y := by
  refine maxM_le fun c hc hy => ?_
  unfold avgM
  rw [lintegral_iSup hg hm, ENNReal.mul_iSup]
  exact iSup_le fun n => (le_maxM μ (g n) hc hy).trans (le_iSup (fun n => maxM μ (g n) y) n)

/-- **The strong type estimate** for the maximal function of a measure; the constant depends on `p` only. -/
theorem strongM (hμ : Fat μ) {p : ℝ} (hp : 1 < p) (hf : Measurable f) : ∫⁻ x, maxM μ f x ^ p ∂μ ≤ strongMaximalConstant p * ∫⁻ x, f x ^ p ∂μ := by
  have p0 : 0 < p := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ → ℝ≥0∞, g = fun (n : ℕ) x => min (f x) (n : ℝ≥0∞) := ⟨_, rfl⟩
  have gm : ∀ n, Measurable (g n) := fun n => by
    rw [hg]
    exact hf.min measurable_const
  have gmono : Monotone g := fun i j hij x => by
    rw [hg]
    exact min_le_min le_rfl (Nat.cast_le.2 hij)
  have gs : f = fun x => ⨆ n, g n x := by
    funext x
    rw [hg]
    exact (trunc_sup (f x)).symm
  have h1 : ∀ x, maxM μ f x ^ p ≤ ⨆ n, maxM μ (g n) x ^ p := fun x => by
    rw [← rpow_iSup _ p p0]
    refine ENNReal.rpow_le_rpow ?_ p0.le
    have h2 := maxM_iSup (μ := μ) gm gmono x
    rwa [← gs] at h2
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_iSup (fun n => (maxM_meas μ (g n)).pow_const p) fun i j hij x => ENNReal.rpow_le_rpow (maxM_mono (gmono hij) x) p0.le]
  refine iSup_le fun n => ?_
  have h3 : ∀ x, g n x ≤ (n : ℝ≥0∞) := fun x => by
    rw [hg]
    exact min_le_right _ _
  have h4 : ∀ x, g n x ≤ f x := fun x => by
    rw [hg]
    exact min_le_left _ _
  exact (strong_bdd hμ hp (gm n) (ENNReal.natCast_ne_top n) h3).trans (mul_le_mul' le_rfl (lintegral_mono fun x => ENNReal.rpow_le_rpow (h4 x) p0.le))

end

end TrilinearHilbert.Manuscript.Classic

/-!
# The scalar weighted maximal theorem

The proof of Lerner: for `v ∈ A_p`, `σ = v^{-1/(p-1)}` and an interval `Q`,

`(avg_Q f)^{p-1} ≤ [v] · (1/v(Q)) ∫_Q M_σ(f/σ)^{p-1}`,

so that `(M f)^{p-1} ≤ [v] · M_v(M_σ(f/σ)^{p-1} / v)`; the maximal functions of the measures `v dx` and `σ dx` are bounded with constants which do not depend on
the weight.

* `fat_wt` — a weight gives a measure with positive finite intervals;
* `lerner` — the pointwise estimate;
* **`max_wt`** — the weighted estimate with an explicit constant;
* **`scalar_input`** — the statement `WeightedMaximalBound`.
-/

namespace TrilinearHilbert.Manuscript.Classic

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

/-- The dual weight. -/
def dl (p : ℝ) (v : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ := v y ^ (-1 / (p - 1))

theorem dl_meas {p : ℝ} {v : ℝ → ℝ≥0∞} (hv : Measurable v) : Measurable (dl p v) := hv.pow_const _

theorem dl_ok {p : ℝ} {v : ℝ → ℝ≥0∞} {y : ℝ} (h : 0 < v y ∧ v y < ⊤) : 0 < dl p v y ∧ dl p v y < ⊤ :=
  ⟨ENNReal.rpow_pos h.1 h.2.ne, lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero h.1.ne' h.2.ne)⟩

theorem len_ne {a b : ℝ} (h : a < b) : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 h)).ne'

theorem vol_ne {a b : ℝ} (h : a < b) : (volume : Measure ℝ) (Icc a b) ≠ 0 := by
  rw [Real.volume_Icc]
  exact len_ne h

/-- The integral of an almost everywhere positive function over an interval is positive. -/
theorem wint_ne {w : ℝ → ℝ≥0∞} (hw : Measurable w) (h0 : ∀ᵐ y ∂(volume : Measure ℝ), 0 < w y) {a b : ℝ} (hab : a < b) : ∫⁻ y in Icc a b, w y ≠ 0 := by
  intro h
  have h1 := (lintegral_eq_zero_iff hw).1 h
  obtain ⟨x, _, h2, h3⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (vol_ne hab) (h1.and (ae_restrict_of_ae h0))
  rw [h2] at h3
  exact absurd h3 (lt_irrefl _)

/-- **A weight gives a measure with positive finite intervals.** -/
theorem fat_wt {w : ℝ → ℝ≥0∞} (hw : Measurable w) (h0 : ∀ᵐ y ∂(volume : Measure ℝ), 0 < w y) (hi : ∀ a b : ℝ, a < b → ∫⁻ y in Icc a b, w y < ⊤) :
    Fat (volume.withDensity w) := fun a b hab => by
  rw [withDensity_apply _ measurableSet_Icc]
  exact ⟨wint_ne hw h0 hab, (hi a b hab).ne⟩

/-- The average of a quotient by the weight. -/
theorem avg_quot {w f : ℝ → ℝ≥0∞} (hw : Measurable w) (h0 : ∀ᵐ y ∂(volume : Measure ℝ), 0 < w y ∧ w y < ⊤) (hf : Measurable f) (a b : ℝ) :
    avgM (volume.withDensity w) (fun x => f x * (w x)⁻¹) a b = (∫⁻ y in Icc a b, w y)⁻¹ * ∫⁻ y in Icc a b, f y := by
  unfold avgM
  rw [withDensity_apply _ measurableSet_Icc, setLIntegral_withDensity_eq_setLIntegral_mul volume hw
    (show Measurable (fun x => f x * (w x)⁻¹) from hf.mul hw.inv) measurableSet_Icc]
  congr 1
  refine setLIntegral_congr_fun_ae measurableSet_Icc (h0.mono fun x hx _ => ?_)
  show w x * (f x * (w x)⁻¹) = f x
  rw [mul_left_comm, ENNReal.mul_inv_cancel hx.1.ne' hx.2.ne, mul_one]

/-- The characteristic bounds every interval. -/
theorem char_le {p : ℝ} {v : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b) : (ENNReal.ofReal (b - a))⁻¹ * (∫⁻ y in Icc a b, v y) *
    ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, dl p v y) ^ (p - 1) ≤ apCharacteristic p v :=
  le_sSup ⟨a, b, hab, rfl⟩

/-- **Lerner's pointwise estimate.** -/
theorem lerner {p : ℝ} {v f : ℝ → ℝ≥0∞} (hv : ApWeight p v) (hf : Measurable f) (y : ℝ) : hlMaximal f y ^ (p - 1) ≤ apCharacteristic p v *
    maxM (volume.withDensity v) (fun x => maxM (volume.withDensity (dl p v)) (fun x => f x * (dl p v x)⁻¹) x ^ (p - 1) * (v x)⁻¹) y := by
  obtain ⟨hp, hvm, hva, hvi, _⟩ := hv
  have t0 : 0 < p - 1 := by linarith
  have hsm : Measurable (dl p v) := dl_meas hvm
  have hsa : ∀ᵐ y ∂(volume : Measure ℝ), 0 < dl p v y ∧ dl p v y < ⊤ := hva.mono fun y h => dl_ok h
  obtain ⟨N, hN⟩ : ∃ N, N = maxM (volume.withDensity (dl p v)) fun x => f x * (dl p v x)⁻¹ := ⟨_, rfl⟩
  have hNm : Measurable N := by
    rw [hN]
    exact maxM_meas _ _
  obtain ⟨R, hR⟩ : ∃ R, R = apCharacteristic p v * maxM (volume.withDensity v) (fun x => N x ^ (p - 1) * (v x)⁻¹) y := ⟨_, rfl⟩
  rw [← hN, ← hR, maximal_eq_rat]
  unfold ratMaximal
  rw [rpow_iSup _ _ t0]
  refine iSup_le fun c => ?_
  by_cases hc : (c.1 : ℝ) < (c.2 : ℝ) ∧ y ∈ Icc (c.1 : ℝ) (c.2 : ℝ)
  swap
  · rw [if_neg hc, ENNReal.zero_rpow_of_pos t0]
    exact zero_le
  rw [if_pos hc]
  obtain ⟨hab, hy⟩ := hc
  obtain ⟨L, hL⟩ : ∃ L, L = ENNReal.ofReal ((c.2 : ℝ) - (c.1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∫⁻ x in Icc (c.1 : ℝ) (c.2 : ℝ), v x := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∫⁻ x in Icc (c.1 : ℝ) (c.2 : ℝ), dl p v x := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ x in Icc (c.1 : ℝ) (c.2 : ℝ), f x := ⟨_, rfl⟩
  have L0 : L ≠ 0 := by
    rw [hL]
    exact len_ne hab
  have Lt : L ≠ ⊤ := by
    rw [hL]
    exact ENNReal.ofReal_ne_top
  have V0 : V ≠ 0 := by
    rw [hV]
    exact wint_ne hvm (hva.mono fun _ h => h.1) hab
  have Vt : V ≠ ⊤ := by
    rw [hV]
    exact (hvi _ _ hab).1.ne
  have S0 : S ≠ 0 := by
    rw [hS]
    exact wint_ne hsm (hsa.mono fun _ h => h.1) hab
  have St : S ≠ ⊤ := by
    rw [hS]
    exact (hvi _ _ hab).2.ne
  have h1 : ∀ x ∈ Icc (c.1 : ℝ) (c.2 : ℝ), S⁻¹ * I ≤ N x := fun x hx => by
    have g1 := le_maxM (volume.withDensity (dl p v)) (fun x => f x * (dl p v x)⁻¹) hab hx
    rwa [avg_quot hsm hsa hf, ← hS, ← hI, ← hN] at g1
  have h2 : L * (S⁻¹ * I) ^ (p - 1) ≤ ∫⁻ x in Icc (c.1 : ℝ) (c.2 : ℝ), N x ^ (p - 1) := by
    have g1 : L * (S⁻¹ * I) ^ (p - 1) = ∫⁻ _ in Icc (c.1 : ℝ) (c.2 : ℝ), (S⁻¹ * I) ^ (p - 1) := by
      rw [setLIntegral_const, Real.volume_Icc, ← hL, mul_comm]
    rw [g1]
    exact setLIntegral_mono' measurableSet_Icc fun x hx => ENNReal.rpow_le_rpow (h1 x hx) t0.le
  have h3 := le_maxM (volume.withDensity v) (fun x => N x ^ (p - 1) * (v x)⁻¹) hab hy
  rw [avg_quot hvm hva (hNm.pow_const _), ← hV] at h3
  have h4 := char_le (p := p) (v := v) hab
  rw [← hL, ← hV, ← hS] at h4
  have e1 : L⁻¹ * I = L⁻¹ * S * (S⁻¹ * I) := by
    have g1 : L⁻¹ * S * (S⁻¹ * I) = L⁻¹ * (S * S⁻¹) * I := by ring
    rw [g1, ENNReal.mul_inv_cancel S0 St, mul_one]
  have e2 : (L⁻¹ * S) ^ (p - 1) = L⁻¹ * V * (L⁻¹ * S) ^ (p - 1) * (V⁻¹ * L) := by
    have g1 : L⁻¹ * V * (L⁻¹ * S) ^ (p - 1) * (V⁻¹ * L) = (L⁻¹ * L) * (V * V⁻¹) * (L⁻¹ * S) ^ (p - 1) := by ring
    rw [g1, ENNReal.inv_mul_cancel L0 Lt, ENNReal.mul_inv_cancel V0 Vt, one_mul, one_mul]
  unfold intervalAverage
  rw [← hL, ← hI, e1, ENNReal.mul_rpow_of_nonneg _ _ t0.le, e2, hR]
  calc L⁻¹ * V * (L⁻¹ * S) ^ (p - 1) * (V⁻¹ * L) * (S⁻¹ * I) ^ (p - 1) =
        L⁻¹ * V * (L⁻¹ * S) ^ (p - 1) * (V⁻¹ * (L * (S⁻¹ * I) ^ (p - 1))) := by ring
    _ ≤ apCharacteristic p v * (V⁻¹ * ∫⁻ x in Icc (c.1 : ℝ) (c.2 : ℝ), N x ^ (p - 1)) := mul_le_mul' h4 (mul_le_mul' le_rfl h2)
    _ ≤ _ := mul_le_mul' le_rfl h3

/-- A weight times a power of its inverse. -/
theorem mul_inv_rpow {x : ℝ≥0∞} (h0 : x ≠ 0) (ht : x ≠ ⊤) (q : ℝ) : x * x⁻¹ ^ q = x ^ (1 - q) := by
  rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, sub_eq_add_neg, ENNReal.rpow_add 1 (-q) h0 ht, ENNReal.rpow_one]

/-- The constant of the weighted maximal theorem without the characteristic. -/
def KK (p : ℝ) : ℝ≥0∞ := strongMaximalConstant (p / (p - 1)) * strongMaximalConstant p

theorem cj_gt {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (by linarith)]
  linarith

theorem KK_top {p : ℝ} (hp : 1 < p) : KK p ≠ ⊤ :=
  ENNReal.mul_ne_top (strong_constant_finite _ (cj_gt hp)).ne (strong_constant_finite p hp).ne

/-- **The weighted maximal theorem** with an explicit constant. -/
theorem max_wt {p : ℝ} {v f : ℝ → ℝ≥0∞} (hv : ApWeight p v) (hf : Measurable f) {k : ℝ≥0∞} (hk : apCharacteristic p v ≤ k) :
    ∫⁻ y, hlMaximal f y ^ p * v y ≤ k ^ (p / (p - 1)) * KK p * ∫⁻ y, f y ^ p * v y := by
  have hl := lerner hv hf
  obtain ⟨hp, hvm, hva, hvi, _⟩ := hv
  have t0 : 0 < p - 1 := by linarith
  have p0 : 0 < p := by linarith
  have hq := cj_gt hp
  have q0 : 0 < p / (p - 1) := by linarith
  have hsm : Measurable (dl p v) := dl_meas hvm
  have hsa : ∀ᵐ y ∂(volume : Measure ℝ), 0 < dl p v y ∧ dl p v y < ⊤ := hva.mono fun y h => dl_ok h
  have fv := fat_wt hvm (hva.mono fun _ h => h.1) fun a b h => (hvi a b h).1
  have fs := fat_wt hsm (hsa.mono fun _ h => h.1) fun a b h => (hvi a b h).2
  obtain ⟨N, hN⟩ : ∃ N, N = maxM (volume.withDensity (dl p v)) fun x => f x * (dl p v x)⁻¹ := ⟨_, rfl⟩
  have hNm : Measurable N := by
    rw [hN]
    exact maxM_meas _ _
  rw [← hN] at hl
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ≥0∞, G = fun x => N x ^ (p - 1) * (v x)⁻¹ := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact (hNm.pow_const _).mul hvm.inv
  rw [← hG] at hl
  have ep : (p - 1) * (p / (p - 1)) = p := mul_div_cancel₀ p t0.ne'
  -- the pointwise estimate
  have s1 : ∀ y, hlMaximal f y ^ p ≤ k ^ (p / (p - 1)) * maxM (volume.withDensity v) G y ^ (p / (p - 1)) := fun y => by
    have g1 := ENNReal.rpow_le_rpow ((hl y).trans (mul_le_mul' hk le_rfl)) q0.le
    rwa [← ENNReal.rpow_mul, ep, ENNReal.mul_rpow_of_nonneg _ _ q0.le] at g1
  -- the measures as densities
  have d1 : ∀ {w F : ℝ → ℝ≥0∞}, Measurable w → Measurable F → ∫⁻ y, F y * w y = ∫⁻ y, F y ∂volume.withDensity w := fun hw hF => by
    rw [lintegral_withDensity_eq_lintegral_mul volume hw hF]
    exact lintegral_congr fun y => mul_comm _ _
  have Mm := (maxM_meas (volume.withDensity v) G).pow_const (p / (p - 1))
  have s2 : ∫⁻ y, hlMaximal f y ^ p * v y ≤ k ^ (p / (p - 1)) * ∫⁻ y, maxM (volume.withDensity v) G y ^ (p / (p - 1)) ∂volume.withDensity v := by
    rw [d1 hvm ((maximal_measurable f).pow_const p), ← lintegral_const_mul _ Mm]
    exact lintegral_mono s1
  have s3 := strongM fv hq hGm
  have s4 : ∫⁻ y, G y ^ (p / (p - 1)) ∂volume.withDensity v = ∫⁻ y, N y ^ p ∂volume.withDensity (dl p v) := by
    rw [← d1 hvm (hGm.pow_const _), ← d1 hsm (hNm.pow_const _)]
    refine lintegral_congr_ae (hva.mono fun y hy => ?_)
    have g1 : 1 - p / (p - 1) = -1 / (p - 1) := by
      rw [eq_div_iff t0.ne', sub_mul, div_mul_cancel₀ _ t0.ne']
      ring
    show G y ^ (p / (p - 1)) * v y = N y ^ p * dl p v y
    rw [hG]
    show (N y ^ (p - 1) * (v y)⁻¹) ^ (p / (p - 1)) * v y = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ q0.le, ← ENNReal.rpow_mul, ep, mul_assoc, mul_comm _ (v y), mul_inv_rpow hy.1.ne' hy.2.ne, g1]
    rfl
  have s5 := strongM fs hp (hf.mul hsm.inv)
  have s6 : ∫⁻ y, (f y * (dl p v y)⁻¹) ^ p ∂volume.withDensity (dl p v) = ∫⁻ y, f y ^ p * v y := by
    rw [← d1 hsm (show Measurable (fun y => (f y * (dl p v y)⁻¹) ^ p) from
      (hf.mul hsm.inv).pow_const p)]
    refine lintegral_congr_ae (hva.mono fun y hy => ?_)
    have hs := dl_ok (p := p) hy
    show (f y * (dl p v y)⁻¹) ^ p * dl p v y = f y ^ p * v y
    rw [ENNReal.mul_rpow_of_nonneg _ _ p0.le, mul_assoc, mul_comm _ (dl p v y), mul_inv_rpow hs.1.ne' hs.2.ne]
    congr 1
    unfold dl
    have g1 : -1 / (p - 1) * (1 - p) = 1 := by
      have g2 : 1 - p = -(p - 1) := by ring
      rw [g2, div_mul_eq_mul_div, neg_mul_neg, one_mul, div_self t0.ne']
    rw [← ENNReal.rpow_mul, g1, ENNReal.rpow_one]
  have s5' : ∫⁻ y, N y ^ p ∂volume.withDensity (dl p v) ≤ strongMaximalConstant p * ∫⁻ y, f y ^ p * v y := by
    rw [← s6, hN]
    exact s5
  rw [s4] at s3
  refine s2.trans ((mul_le_mul' le_rfl (s3.trans (mul_le_mul' le_rfl s5'))).trans (le_of_eq ?_))
  unfold KK
  ring

/-- **The scalar weighted maximal theorem.** -/
theorem scalar_input : WeightedMaximalBound := fun p hp => by
  refine ⟨fun k => k ^ (p / (p - 1)) * KK p, fun k hk => ?_, fun v hv U V hUV => ?_⟩
  · exact lt_top_iff_ne_top.2 (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith [cj_gt hp]) hk.ne) (KK_top hp))
  · rw [hUV.2]
    exact max_wt hv hUV.1 le_rfl

end

end TrilinearHilbert.Manuscript.Classic

/-!
# `A_p` weights: products of `A_1` weights and prescribed characteristics

* `a1_prod` — if `M r_i ≤ c_i r_i`, then `r_1^{1-p} r_2` is an `A_p` weight with characteristic at most `c_1^{p-1} c_2`;
* `cmp_wt` — the characteristic of comparable weights;
* `unit_ho` — Hölder's inequality on an interval of length one;
* **`reg_wt`** — a weight of characteristic at most `B` is comparable to a weight of characteristic exactly `max B 1`.  The constant function in
  `WeightedFamilyBound` is not assumed to be monotone or locally bounded, so that a bound for weights of characteristic *at most* `B` needs this step;
* **`fam_unif`** — the resulting uniform bound of a family.
-/

namespace TrilinearHilbert.Manuscript.Classic

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

/-! ### Products of `A_1` weights -/

theorem ap_int {p : ℝ} {v : ℝ → ℝ≥0∞} {a b : ℝ} : intervalAverage v a b * intervalAverage (fun y => v y ^ (-1 / (p - 1))) a b ^ (p - 1) =
    (ENNReal.ofReal (b - a))⁻¹ * (∫⁻ y in Icc a b, v y) * ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, dl p v y) ^ (p - 1) := rfl

/-- The average of a constant times a function is at most the constant times the average. -/
theorem avg_le {f g : ℝ → ℝ≥0∞} {a b : ℝ} {k : ℝ≥0∞} (hg : Measurable g) (h : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Icc a b → f y ≤ k * g y) :
    ∫⁻ y in Icc a b, f y ≤ k * ∫⁻ y in Icc a b, g y := by
  rw [← lintegral_const_mul k hg]
  exact setLIntegral_mono_ae' measurableSet_Icc h

/-- **Products of `A_1` weights.** -/
theorem a1_prod {p : ℝ} (hp : 1 < p) {r₁ r₂ : ℝ → ℝ≥0∞} {c₁ c₂ : ℝ≥0∞} (m₁ : Measurable r₁) (m₂ : Measurable r₂) (p₁ : ∀ y, 0 < r₁ y) (p₂ : ∀ y, 0 < r₂ y)
    (t₁ : ∀ᵐ y ∂(volume : Measure ℝ), r₁ y < ⊤) (t₂ : ∀ᵐ y ∂(volume : Measure ℝ), r₂ y < ⊤) (h₁ : ∀ y, hlMaximal r₁ y ≤ c₁ * r₁ y)
    (h₂ : ∀ y, hlMaximal r₂ y ≤ c₂ * r₂ y) (c₁0 : c₁ ≠ 0) (c₁t : c₁ ≠ ⊤) (c₂0 : c₂ ≠ 0) (c₂t : c₂ ≠ ⊤) :
    ApWeight p (fun y => r₁ y ^ (1 - p) * r₂ y) ∧ apCharacteristic p (fun y => r₁ y ^ (1 - p) * r₂ y) ≤ c₁ ^ (p - 1) * c₂ := by
  have t0 : 0 < p - 1 := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ≥0∞, w = fun y => r₁ y ^ (1 - p) * r₂ y := ⟨_, rfl⟩
  rw [← hw]
  have wm : Measurable w := by
    rw [hw]
    exact (m₁.pow_const _).mul m₂
  -- the average of an `A_1` weight
  have key : ∀ (r : ℝ → ℝ≥0∞) (c : ℝ≥0∞), Measurable r → (∀ y, 0 < r y) → (∀ᵐ y ∂(volume : Measure ℝ), r y < ⊤) → (∀ y, hlMaximal r y ≤ c * r y) →
      c ≠ 0 → c ≠ ⊤ → ∀ a b : ℝ, a < b → (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, r y ≠ 0 ∧ (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, r y ≠ ⊤ ∧
        ∀ y ∈ Icc a b, c⁻¹ * ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, r y) ≤ r y := by
    intro r c rm r0 rt hr c0 ct a b hab
    have g1 : ∀ y ∈ Icc a b, (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, r y ≤ c * r y := fun y hy =>
      (le_sSup ⟨a, b, hab, hy.1, hy.2, rfl⟩ : _ ≤ hlMaximal r y).trans (hr y)
    refine ⟨mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (wint_ne rm (Filter.Eventually.of_forall r0) hab), ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, hyt⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (vol_ne hab) (ae_restrict_of_ae rt)
      exact ((g1 y hy).trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 ct) hyt)).ne
    · refine (mul_le_mul' le_rfl (g1 y hy)).trans (le_of_eq ?_)
      rw [← mul_assoc, ENNReal.inv_mul_cancel c0 ct, one_mul]
  -- one interval
  have one : ∀ a b : ℝ, a < b → ∃ m₁' m₂' : ℝ≥0∞, m₁' ≠ 0 ∧ m₁' ≠ ⊤ ∧ m₂' ≠ 0 ∧ m₂' ≠ ⊤ ∧
      (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, w y ≤ (c₁⁻¹ * m₁') ^ (1 - p) * m₂' ∧
      (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, dl p w y ≤ (c₂⁻¹ * m₂') ^ (-1 / (p - 1)) * m₁' := by
    intro a b hab
    obtain ⟨a1, a2, a3⟩ := key r₁ c₁ m₁ p₁ t₁ h₁ c₁0 c₁t a b hab
    obtain ⟨b1, b2, b3⟩ := key r₂ c₂ m₂ p₂ t₂ h₂ c₂0 c₂t a b hab
    obtain ⟨L, hL⟩ : ∃ L, L = (ENNReal.ofReal (b - a))⁻¹ := ⟨_, rfl⟩
    rw [← hL] at a1 a2 a3 b1 b2 b3 ⊢
    refine ⟨_, _, a1, a2, b1, b2, ?_, ?_⟩
    · have g1 : ∫⁻ y in Icc a b, w y ≤ (c₁⁻¹ * (L * ∫⁻ y in Icc a b, r₁ y)) ^ (1 - p) * ∫⁻ y in Icc a b, r₂ y := by
        refine avg_le m₂ (Filter.Eventually.of_forall fun y hy => ?_)
        rw [hw]
        exact mul_le_mul' (rpow_anti (a3 y hy) (by linarith)) le_rfl
      refine (mul_le_mul' le_rfl g1).trans (le_of_eq ?_)
      ring
    · have g1 : ∫⁻ y in Icc a b, dl p w y ≤ (c₂⁻¹ * (L * ∫⁻ y in Icc a b, r₂ y)) ^ (-1 / (p - 1)) * ∫⁻ y in Icc a b, r₁ y := by
        refine avg_le m₁ (t₁.mono fun y ht hy => ?_)
        have e1 : dl p w y = r₁ y * r₂ y ^ (-1 / (p - 1)) := by
          unfold dl
          rw [hw]
          show (r₁ y ^ (1 - p) * r₂ y) ^ (-1 / (p - 1)) = _
          have n1 : r₁ y ^ (1 - p) ≠ 0 := (ENNReal.rpow_pos (p₁ y) ht.ne).ne'
          have e2 : (1 - p) * (-1 / (p - 1)) = 1 := by
            have g2 : (1 - p) * (-1 / (p - 1)) = (p - 1) / (p - 1) := by ring
            rw [g2, div_self t0.ne']
          rw [ENNReal.mul_rpow_of_ne_zero n1 (p₂ y).ne', ← ENNReal.rpow_mul, e2, ENNReal.rpow_one]
        rw [e1, mul_comm]
        exact mul_le_mul' (rpow_anti (b3 y hy) (div_nonpos_of_nonpos_of_nonneg (by norm_num) t0.le)) le_rfl
      refine (mul_le_mul' le_rfl g1).trans (le_of_eq ?_)
      ring
  have i1 : c₁⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 c₁t
  have i1t : c₁⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 c₁0
  have i2 : c₂⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 c₂t
  have i2t : c₂⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 c₂0
  have hchar : apCharacteristic p w ≤ c₁ ^ (p - 1) * c₂ := by
    refine sSup_le ?_
    rintro z ⟨a, b, hab, rfl⟩
    obtain ⟨u, v, u0, ut, v0, vt, g1, g2⟩ := one a b hab
    rw [ap_int]
    refine (mul_le_mul' g1 (ENNReal.rpow_le_rpow g2 t0.le)).trans (le_of_eq ?_)
    have e1 : -1 / (p - 1) * (p - 1) = -1 := div_mul_cancel₀ _ t0.ne'
    have e2 : (c₁⁻¹ * u) ^ (1 - p) = c₁ ^ (p - 1) * (u ^ (p - 1))⁻¹ := by
      have e3 : 1 - p = -(p - 1) := by ring
      rw [e3, ENNReal.rpow_neg, ENNReal.mul_rpow_of_nonneg _ _ t0.le, ENNReal.inv_rpow,
        ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg t0.le c₁t))) (Or.inr (ENNReal.rpow_pos (pos_iff_ne_zero.2 u0) ut).ne'), inv_inv]
    have e4 : (c₂⁻¹ * v) ^ (-1 : ℝ) = c₂ * v⁻¹ := by
      rw [ENNReal.rpow_neg_one, ENNReal.mul_inv (Or.inl i2) (Or.inr v0), inv_inv]
    rw [ENNReal.mul_rpow_of_nonneg _ _ t0.le, ← ENNReal.rpow_mul, e1, e2, e4]
    have k1 : (u ^ (p - 1))⁻¹ * u ^ (p - 1) = 1 :=
      ENNReal.inv_mul_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.2 u0) ut).ne' (ENNReal.rpow_ne_top_of_nonneg t0.le ut)
    have k2 : v * v⁻¹ = 1 := ENNReal.mul_inv_cancel v0 vt
    calc c₁ ^ (p - 1) * (u ^ (p - 1))⁻¹ * v * (c₂ * v⁻¹ * u ^ (p - 1)) = c₁ ^ (p - 1) * c₂ * ((u ^ (p - 1))⁻¹ * u ^ (p - 1)) * (v * v⁻¹) := by ring
      _ = c₁ ^ (p - 1) * c₂ := by rw [k1, k2, mul_one, mul_one]
  refine ⟨⟨hp, wm, ?_, fun a b hab => ?_, hchar.trans_lt ?_⟩, hchar⟩
  · filter_upwards [t₁, t₂] with y y1 y2
    rw [hw]
    exact ⟨ENNReal.mul_pos (ENNReal.rpow_pos (p₁ y) y1.ne).ne' (p₂ y).ne',
      ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero (p₁ y).ne' y1.ne)) y2⟩
  · obtain ⟨u, v, u0, ut, v0, vt, g1, g2⟩ := one a b hab
    have fin : ∀ {I Z : ℝ≥0∞}, (ENNReal.ofReal (b - a))⁻¹ * I ≤ Z → Z ≠ ⊤ → I < ⊤ := fun {I Z} h hZ => by
      have g3 := (ENNReal.inv_mul_le_iff (len_ne hab) ENNReal.ofReal_ne_top).1 h
      exact g3.trans_lt (lt_top_iff_ne_top.2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ))
    exact ⟨fin g1 (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero (mul_ne_zero i1 u0) (ENNReal.mul_ne_top i1t ut)) vt),
      fin g2 (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero (mul_ne_zero i2 v0) (ENNReal.mul_ne_top i2t vt)) ut)⟩
  · exact lt_top_iff_ne_top.2 (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg t0.le c₁t) c₂t)

/-! ### Comparable weights -/

/-- A finite positive factor in a real power. -/
theorem cmul_rpow {c : ℝ≥0∞} (c0 : c ≠ 0) (ct : c ≠ ⊤) (x : ℝ≥0∞) (y : ℝ) : (c * x) ^ y = c ^ y * x ^ y := by
  rw [ENNReal.mul_rpow_eq_ite, if_neg]
  rintro ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩
  · exact c0 h
  · exact ct h

/-- **Comparable weights** have comparable characteristics. -/
theorem cmp_wt {p : ℝ} {w₁ w₂ : ℝ → ℝ≥0∞} (hw : ApWeight p w₁) (m₂ : Measurable w₂) {θ : ℝ≥0∞} (θ1 : 1 ≤ θ) (θt : θ ≠ ⊤) (h1 : ∀ y, w₁ y ≤ w₂ y)
    (h2 : ∀ y, w₂ y ≤ θ * w₁ y) : ApWeight p w₂ ∧ apCharacteristic p w₂ ≤ θ * apCharacteristic p w₁ ∧
      apCharacteristic p w₁ ≤ θ * apCharacteristic p w₂ := by
  obtain ⟨hp, m₁, ha, hi, hc⟩ := hw
  have t0 : 0 < p - 1 := by linarith
  have θ0 : θ ≠ 0 := (zero_lt_one.trans_le θ1).ne'
  have r0 : -1 / (p - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) t0.le
  have d1 : ∀ y, dl p w₂ y ≤ dl p w₁ y := fun y => rpow_anti (h1 y) r0
  have d2 : ∀ y, dl p w₁ y ≤ θ ^ (-(-1 / (p - 1))) * dl p w₂ y := fun y => by
    have g1 := rpow_anti (h2 y) r0
    rw [cmul_rpow θ0 θt] at g1
    refine le_trans (le_of_eq ?_) (mul_le_mul' (le_refl (θ ^ (-(-1 / (p - 1))))) g1)
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ θ0 θt, neg_add_cancel, ENNReal.rpow_zero, one_mul]
    rfl
  have i1 : ∀ a b, ∫⁻ y in Icc a b, w₂ y ≤ θ * ∫⁻ y in Icc a b, w₁ y := fun a b => avg_le m₁ (Filter.Eventually.of_forall fun y _ => h2 y)
  have c1 : apCharacteristic p w₂ ≤ θ * apCharacteristic p w₁ := by
    refine sSup_le ?_
    rintro z ⟨a, b, hab, rfl⟩
    rw [ap_int]
    refine (mul_le_mul' (mul_le_mul' le_rfl (i1 a b)) (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lintegral_mono d1)) t0.le)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul' (le_refl θ) (char_le (p := p) (v := w₁) hab))
    ring
  have c2 : apCharacteristic p w₁ ≤ θ * apCharacteristic p w₂ := by
    refine sSup_le ?_
    rintro z ⟨a, b, hab, rfl⟩
    rw [ap_int]
    have g1 : ∫⁻ y in Icc a b, dl p w₁ y ≤ θ ^ (-(-1 / (p - 1))) * ∫⁻ y in Icc a b, dl p w₂ y :=
      avg_le (dl_meas m₂) (Filter.Eventually.of_forall fun y _ => d2 y)
    have g2 : ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, dl p w₁ y) ^ (p - 1) ≤ θ * ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, dl p w₂ y) ^ (p - 1) := by
      refine (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl g1) t0.le).trans (le_of_eq ?_)
      have e1 : -(-1 / (p - 1)) * (p - 1) = 1 := by
        rw [neg_mul, div_mul_cancel₀ _ t0.ne', neg_neg]
      rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ t0.le, ← ENNReal.rpow_mul, e1, ENNReal.rpow_one]
    refine (mul_le_mul' (mul_le_mul' le_rfl (lintegral_mono h1)) g2).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul' (le_refl θ) (char_le (p := p) (v := w₂) hab))
    ring
  refine ⟨⟨hp, m₂, ha.mono fun y hy => ⟨hy.1.trans_le (h1 y), (h2 y).trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 θt) hy.2)⟩, fun a b hab => ⟨?_, ?_⟩, ?_⟩, c1, c2⟩
  · exact (i1 a b).trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 θt) (hi a b hab).1)
  · exact (lintegral_mono d1).trans_lt (hi a b hab).2
  · exact c1.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 θt) hc)

/-! ### A weight with a prescribed characteristic -/

/-- **Hölder's inequality on an interval of length one.** -/
theorem unit_ho {p : ℝ} {w : ℝ → ℝ≥0∞} (hw : ApWeight p w) {a b : ℝ} (hab : b - a = 1) :
    1 ≤ (∫⁻ y in Icc a b, w y) * (∫⁻ y in Icc a b, dl p w y) ^ (p - 1) := by
  obtain ⟨hp, m, ha, _, _⟩ := hw
  have t0 : 0 < p - 1 := by linarith
  have p0 : 0 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp
  obtain ⟨q, hq⟩ : ∃ q, q = p / (p - 1) := ⟨_, rfl⟩
  have hpq' : p.HolderConjugate q := by
    rw [hq]
    exact hpq
  have q0 : 0 < q := by
    rw [hq]
    exact div_pos p0 t0
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc a b)) hpq' (f := fun y => w y ^ (1 / p)) (g := fun y => w y ^ (-(1 / p)))
    (m.pow_const _).aemeasurable (m.pow_const _).aemeasurable
  have e1 : ∫⁻ y in Icc a b, ((fun y => w y ^ (1 / p)) * fun y => w y ^ (-(1 / p))) y = 1 := by
    have g1 : ∫⁻ y in Icc a b, ((fun y => w y ^ (1 / p)) * fun y => w y ^ (-(1 / p))) y = ∫⁻ _ in Icc a b, 1 := by
      refine setLIntegral_congr_fun_ae measurableSet_Icc (ha.mono fun y hy _ => ?_)
      show w y ^ (1 / p) * w y ^ (-(1 / p)) = 1
      rw [← ENNReal.rpow_add _ _ hy.1.ne' hy.2.ne, add_neg_cancel, ENNReal.rpow_zero]
    rw [g1, setLIntegral_const, Real.volume_Icc, hab, ENNReal.ofReal_one, one_mul]
  have e2 : ∀ y, (w y ^ (1 / p)) ^ p = w y := fun y => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one]
  have e3 : ∀ y, (w y ^ (-(1 / p))) ^ q = dl p w y := fun y => by
    unfold dl
    rw [← ENNReal.rpow_mul]
    congr 1
    have g1 : -(1 / p) * q = -(p / p) / (p - 1) := by
      rw [hq]
      ring
    rw [g1, div_self p0.ne']
  rw [e1] at h1
  have h2 : (1 : ℝ≥0∞) ≤ (∫⁻ y in Icc a b, w y) ^ (1 / p) * (∫⁻ y in Icc a b, dl p w y) ^ (1 / q) := by
    refine h1.trans (le_of_eq ?_)
    congr 2
    · exact lintegral_congr e2
    · exact lintegral_congr e3
  have h3 := ENNReal.rpow_le_rpow h2 p0.le
  have e4 : 1 / q * p = p - 1 := by
    rw [hq, one_div_div, div_mul_cancel₀ _ p0.ne']
  rwa [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ p0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one, e4] at h3

/-- The weight multiplied by `t` on the unit interval. -/
def Wt (w : ℝ → ℝ≥0∞) (t : ℝ) (y : ℝ) : ℝ≥0∞ := (if y ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal t else 1) * w y

theorem Wt_meas {w : ℝ → ℝ≥0∞} (hw : Measurable w) (t : ℝ) : Measurable (Wt w t) := by
  have h : Measurable fun y : ℝ => if y ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal t else 1 := Measurable.ite measurableSet_Icc measurable_const measurable_const
  exact h.mul hw

theorem Wt_mono (w : ℝ → ℝ≥0∞) {s t : ℝ} (h : s ≤ t) (y : ℝ) : Wt w s y ≤ Wt w t y := by
  unfold Wt
  refine mul_le_mul' ?_ le_rfl
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · rw [if_pos hy, if_pos hy]
    exact ENNReal.ofReal_le_ofReal h
  · rw [if_neg hy, if_neg hy]

theorem Wt_le (w : ℝ → ℝ≥0∞) {s t : ℝ} (hs : 0 < s) (h : s ≤ t) (y : ℝ) : Wt w t y ≤ ENNReal.ofReal (t / s) * Wt w s y := by
  have h1 : 1 ≤ t / s := (one_le_div hs).2 h
  unfold Wt
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · rw [if_pos hy, if_pos hy, ← ENNReal.ofReal_mul (by linarith), div_mul_cancel₀ _ hs.ne']
  · rw [if_neg hy, if_neg hy, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1

theorem Wt_one (w : ℝ → ℝ≥0∞) : Wt w 1 = w := by
  funext y
  unfold Wt
  rw [ENNReal.ofReal_one, ite_self, one_mul]

/-- The constant in the lower bound of the characteristic. -/
def ρ₀ (p : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (3 - 0))⁻¹ * (ENNReal.ofReal (3 - 0))⁻¹ ^ (p - 1)

theorem ρ₀_ok (p : ℝ) : ρ₀ p ≠ 0 ∧ ρ₀ p ≠ ⊤ := by
  have h0 : (ENNReal.ofReal (3 - 0))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have ht : (ENNReal.ofReal (3 - 0))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (len_ne (by norm_num))
  exact ⟨mul_ne_zero h0 (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) ht).ne', ENNReal.mul_ne_top ht (ENNReal.rpow_ne_top_of_ne_zero h0 ht)⟩

/-- **The characteristic grows with `t`.** -/
theorem Wt_char {p : ℝ} {w : ℝ → ℝ≥0∞} (hw : ApWeight p w) {B : ℝ≥0∞} (hB : apCharacteristic p w ≤ B) (t : ℝ) :
    ENNReal.ofReal t * (ρ₀ p * ρ₀ p) ≤ apCharacteristic p (Wt w t) * B := by
  have u1 := unit_ho hw (a := 0) (b := 1) (by norm_num)
  have u2 := unit_ho hw (a := 2) (b := 3) (by norm_num)
  obtain ⟨hp, m, ha, hi, hc⟩ := hw
  have t0 : 0 < p - 1 := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = (ENNReal.ofReal ((3 : ℝ) - 0))⁻¹ := ⟨_, rfl⟩
  have hρ : ρ₀ p = L * L ^ (p - 1) := by
    rw [hL]
    rfl
  obtain ⟨a, ha'⟩ : ∃ a, a = ∫⁻ y in Icc (0 : ℝ) 1, w y := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ∫⁻ y in Icc (0 : ℝ) 1, dl p w y := ⟨_, rfl⟩
  obtain ⟨a', ha''⟩ : ∃ a', a' = ∫⁻ y in Icc (2 : ℝ) 3, w y := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = ∫⁻ y in Icc (2 : ℝ) 3, dl p w y := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∫⁻ y in Icc (0 : ℝ) 3, w y := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∫⁻ y in Icc (0 : ℝ) 3, dl p w y := ⟨_, rfl⟩
  rw [← ha', ← hs] at u1
  rw [← ha'', ← hs'] at u2
  have i1 : Icc (0 : ℝ) 1 ⊆ Icc 0 3 := Icc_subset_Icc le_rfl (by norm_num)
  have i2 : Icc (2 : ℝ) 3 ⊆ Icc 0 3 := Icc_subset_Icc (by norm_num) le_rfl
  have k1 : a' ≤ W := by
    rw [ha'', hW]
    exact lintegral_mono_set i2
  have k2 : s ≤ S := by
    rw [hs, hS]
    exact lintegral_mono_set i1
  have h3 : (0 : ℝ) < 3 := by norm_num
  have c1 : ρ₀ p * (W * S ^ (p - 1)) ≤ B := by
    have g1 := (char_le (p := p) (v := w) h3).trans hB
    rw [← hL, ← hW, ← hS, ENNReal.mul_rpow_of_nonneg _ _ t0.le] at g1
    refine le_trans (le_of_eq ?_) g1
    rw [hρ]
    ring
  have c2 : ENNReal.ofReal t * (ρ₀ p * (a * s' ^ (p - 1))) ≤ apCharacteristic p (Wt w t) := by
    have g1 := char_le (p := p) (v := Wt w t) h3
    rw [← hL] at g1
    refine le_trans ?_ g1
    have g2 : ENNReal.ofReal t * a ≤ ∫⁻ y in Icc (0 : ℝ) 3, Wt w t y := by
      rw [ha', ← lintegral_const_mul _ m]
      refine le_trans (setLIntegral_mono' measurableSet_Icc fun y hy => ?_) (lintegral_mono_set i1)
      unfold Wt
      rw [if_pos hy]
    have g3 : s' ≤ ∫⁻ y in Icc (0 : ℝ) 3, dl p (Wt w t) y := by
      rw [hs']
      refine le_trans (setLIntegral_mono' measurableSet_Icc fun y hy => ?_) (lintegral_mono_set i2)
      have g4 : ¬ y ∈ Icc (0 : ℝ) 1 := fun h => by linarith [h.2, hy.1]
      unfold dl Wt
      rw [if_neg g4, one_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul' (mul_le_mul' (le_refl L) g2) (ENNReal.rpow_le_rpow (mul_le_mul' (le_refl L) g3) t0.le))
    rw [ENNReal.mul_rpow_of_nonneg _ _ t0.le, hρ]
    ring
  have c3 : (1 : ℝ≥0∞) ≤ a * s' ^ (p - 1) * (W * S ^ (p - 1)) := by
    have g1 : (1 : ℝ≥0∞) ≤ a * s ^ (p - 1) * (a' * s' ^ (p - 1)) := by
      have g2 := mul_le_mul' u1 u2
      rwa [one_mul] at g2
    refine g1.trans ?_
    have g3 : a * s ^ (p - 1) * (a' * s' ^ (p - 1)) = a * s' ^ (p - 1) * (a' * s ^ (p - 1)) := by ring
    rw [g3]
    exact mul_le_mul' le_rfl (mul_le_mul' k1 (ENNReal.rpow_le_rpow k2 t0.le))
  calc ENNReal.ofReal t * (ρ₀ p * ρ₀ p) = ENNReal.ofReal t * (ρ₀ p * ρ₀ p) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal t * (ρ₀ p * ρ₀ p) * (a * s' ^ (p - 1) * (W * S ^ (p - 1))) := mul_le_mul' le_rfl c3
    _ = ENNReal.ofReal t * (ρ₀ p * (a * s' ^ (p - 1))) * (ρ₀ p * (W * S ^ (p - 1))) := by ring
    _ ≤ apCharacteristic p (Wt w t) * B := mul_le_mul' c2 c1

/-- **A weight with a prescribed characteristic**, comparable to the given one. -/
theorem reg_wt (p : ℝ) {B : ℝ≥0∞} (B1 : 1 ≤ B) (Bt : B ≠ ⊤) : ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ ∀ w, ApWeight p w → apCharacteristic p w ≤ B →
    ∃ w', ApWeight p w' ∧ apCharacteristic p w' = B ∧ (∀ y, w y ≤ w' y) ∧ ∀ y, w' y ≤ T * w y := by
  obtain ⟨ρ0, ρt⟩ := ρ₀_ok p
  have r0 : ρ₀ p * ρ₀ p ≠ 0 := mul_ne_zero ρ0 ρ0
  have rt : ρ₀ p * ρ₀ p ≠ ⊤ := ENNReal.mul_ne_top ρt ρt
  have B0 : B ≠ 0 := (zero_lt_one.trans_le B1).ne'
  obtain ⟨T, hT⟩ : ∃ T, T = B * B * (ρ₀ p * ρ₀ p)⁻¹ + 1 := ⟨_, rfl⟩
  have Tt : T ≠ ⊤ := by
    rw [hT]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top Bt Bt) (ENNReal.inv_ne_top.2 r0), ENNReal.one_ne_top⟩
  have T1 : 1 ≤ T := by
    rw [hT]
    exact le_add_self
  refine ⟨T, Tt, fun w hw hwB => ?_⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = T.toReal := ⟨_, rfl⟩
  have eτ : ENNReal.ofReal τ = T := by
    rw [hτ]
    exact ENNReal.ofReal_toReal Tt
  have τ1 : 1 ≤ τ := by
    rw [hτ, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono Tt T1
  have m := hw.2.1
  -- the family
  have hA : ∀ s : ℝ, 1 ≤ s → ApWeight p (Wt w s) := fun s hs => by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (s / 1) := by
      rw [div_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hs
    have h2 := cmp_wt hw (Wt_meas m s) h1 ENNReal.ofReal_ne_top (fun y => by
      have g1 := Wt_mono w hs y
      rwa [Wt_one] at g1) (fun y => by
      have g1 := Wt_le w one_pos hs y
      rwa [Wt_one] at g1)
    exact h2.1
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s => (apCharacteristic p (Wt w s)).toReal := ⟨_, rfl⟩
  have φt : ∀ s, 1 ≤ s → apCharacteristic p (Wt w s) ≠ ⊤ := fun s hs => (hA s hs).2.2.2.2.ne
  have φ0 : ∀ s, 0 ≤ φ s := fun s => by
    rw [hφ]
    exact ENNReal.toReal_nonneg
  have two : ∀ s t : ℝ, 1 ≤ s → s ≤ t → φ t ≤ t / s * φ s ∧ φ s ≤ t / s * φ t := fun s t hs hst => by
    have s0 : 0 < s := by linarith
    have q1 : 1 ≤ t / s := (one_le_div s0).2 hst
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (t / s) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal q1
    obtain ⟨_, c1, c2⟩ := cmp_wt (hA s hs) (Wt_meas m t) h1 ENNReal.ofReal_ne_top (Wt_mono w hst) (Wt_le w s0 hst)
    have conv : ∀ {x y : ℝ≥0∞}, y ≠ ⊤ → x ≤ ENNReal.ofReal (t / s) * y → x.toReal ≤ t / s * y.toReal := fun {x y} hy h => by
      have g1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at g1
    rw [hφ]
    exact ⟨conv (φt s hs) c1, conv (φt t (hs.trans hst)) c2⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = τ * φ 1 := ⟨_, rfl⟩
  have Φ0 : 0 ≤ Φ := by
    rw [hΦ]
    exact mul_nonneg (by linarith) (φ0 1)
  have φΦ : ∀ s, 1 ≤ s → s ≤ τ → φ s ≤ Φ := fun s h1 h2 => by
    have g1 := (two 1 s le_rfl h1).1
    rw [div_one] at g1
    rw [hΦ]
    exact g1.trans (mul_le_mul_of_nonneg_right h2 (φ0 1))
  have lip : ∀ s t : ℝ, 1 ≤ s → s ≤ t → t ≤ τ → |φ s - φ t| ≤ Φ * (t - s) := fun s t hs hst ht => by
    have s0 : 0 < s := by linarith
    obtain ⟨g1, g2⟩ := two s t hs hst
    have g3 : t / s - 1 ≤ t - s := by
      have g4 : t / s - 1 = (t - s) / s := by rw [sub_div, div_self s0.ne']
      rw [g4]
      exact div_le_self (by linarith) hs
    have g5 : 0 ≤ t / s - 1 := by linarith [(one_le_div s0).2 hst]
    have b1 := φΦ s hs (hst.trans ht)
    have b2 := φΦ t (hs.trans hst) ht
    have f1 : ∀ x : ℝ, 0 ≤ x → x ≤ Φ → (t / s - 1) * x ≤ Φ * (t - s) := fun x x0 hx => by
      rw [mul_comm Φ]
      exact mul_le_mul g3 hx x0 (by linarith)
    have f2 := f1 _ (φ0 s) b1
    have f3 := f1 _ (φ0 t) b2
    rw [abs_le]
    constructor <;> linarith
  have cont : ContinuousOn φ (Icc 1 τ) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal Φ) fun s hs t ht => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ Φ0]
    rcases le_total s t with h | h
    · rw [abs_sub_comm s t, abs_of_nonneg (by linarith : 0 ≤ t - s)]
      exact lip s t hs.1 h ht.2
    · rw [abs_sub_comm (φ s), abs_of_nonneg (by linarith : 0 ≤ s - t)]
      exact lip t s ht.1 h hs.2
  -- the end points
  have e1 : φ 1 ≤ B.toReal := by
    rw [hφ]
    show (apCharacteristic p (Wt w 1)).toReal ≤ _
    rw [Wt_one]
    exact ENNReal.toReal_mono Bt hwB
  have e2 : B.toReal ≤ φ τ := by
    rw [hφ]
    refine ENNReal.toReal_mono (φt τ τ1) (cancel B0 Bt ?_)
    refine le_trans ?_ (Wt_char hw hwB τ)
    rw [eτ, hT, add_mul, mul_assoc (B * B), ENNReal.inv_mul_cancel r0 rt, mul_one]
    exact le_self_add
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc τ1 cont ⟨e1, e2⟩
  refine ⟨Wt w t, hA t ht.1, ?_, fun y => ?_, fun y => ?_⟩
  · rw [hφ] at hφt
    exact (ENNReal.toReal_eq_toReal_iff' (φt t ht.1) Bt).1 hφt
  · have g1 := Wt_mono w ht.1 y
    rwa [Wt_one] at g1
  · have g1 := Wt_le w one_pos ht.1 y
    rw [Wt_one, div_one] at g1
    refine g1.trans (mul_le_mul' ?_ le_rfl)
    rw [← eτ]
    exact ENNReal.ofReal_le_ofReal ht.2

/-- **The uniform bound of a family** for all weights of characteristic at most `B`. -/
theorem fam_unif {p : ℝ} {F : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop} (hF : WeightedFamilyBound p F) {B : ℝ≥0∞} (Bt : B ≠ ⊤) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ w, ApWeight p w → apCharacteristic p w ≤ B → ∀ U V, F U V → ∫⁻ y, U y ^ p * w y ≤ D * ∫⁻ y, V y ^ p * w y := by
  obtain ⟨C, hC, h⟩ := hF
  have B't : max B 1 ≠ ⊤ := (max_lt (lt_top_iff_ne_top.2 Bt) ENNReal.one_lt_top).ne
  obtain ⟨T, Tt, hT⟩ := reg_wt p (le_max_right B 1) B't
  have Ct := (hC _ (lt_top_iff_ne_top.2 B't)).ne
  refine ⟨C (max B 1) * T, ENNReal.mul_ne_top Ct Tt, fun w hw hwB U V hUV => ?_⟩
  obtain ⟨w', a1, a2, a3, a4⟩ := hT w hw (hwB.trans (le_max_left _ _))
  have h1 := h w' a1 U V hUV
  rw [a2] at h1
  have h2 : ∫⁻ y, V y ^ p * w' y ≤ T * ∫⁻ y, V y ^ p * w y := by
    rw [← lintegral_const_mul' _ _ Tt]
    refine lintegral_mono fun y => ?_
    refine (mul_le_mul' le_rfl (a4 y)).trans (le_of_eq ?_)
    ring
  calc ∫⁻ y, U y ^ p * w y ≤ ∫⁻ y, U y ^ p * w' y := lintegral_mono fun y => mul_le_mul' le_rfl (a3 y)
    _ ≤ C (max B 1) * ∫⁻ y, V y ^ p * w' y := h1
    _ ≤ C (max B 1) * (T * ∫⁻ y, V y ^ p * w y) := mul_le_mul' le_rfl h2
    _ = C (max B 1) * T * ∫⁻ y, V y ^ p * w y := (mul_assoc _ _ _).symm

end

end TrilinearHilbert.Manuscript.Classic

/-!
# The extrapolation theorem of Rubio de Francia

* `itM`, `rR` — the iterates of the maximal function and the sum `R f = ∑ (4K)^{-n} M^n f`; `rR_a1`, **`rR_nm`** — `M (R f) ≤ 4K R f` and the bound of the norm;
* `pos_max` — the maximal function of a nonzero function is positive;
* `core_fin` — the estimate for a pair of measurable functions, if the left side is finite; `core_ex` — in general;
* `mino` — measurable minorants, for pairs of functions which are not measurable;
* **`rdf_input`** — the statement `RubioDeFranciaExtrapolation`.
-/

namespace TrilinearHilbert.Manuscript.Classic

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

/-! ### The iteration -/

/-- The iterates of the maximal function. -/
def itM (f : ℝ → ℝ≥0∞) : ℕ → ℝ → ℝ≥0∞
  | 0 => f
  | n + 1 => hlMaximal (itM f n)

theorem itM_meas {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∀ n, Measurable (itM f n)
  | 0 => hf
  | n + 1 => maximal_measurable (itM f n)

/-- **The iteration of Rubio de Francia.** -/
def rR (K : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ := ∑' n : ℕ, (4 * K)⁻¹ ^ n * itM f n y

theorem rR_meas (K : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (rR K f) :=
  Measurable.tsum fun n => measurable_const.mul (itM_meas hf n)

theorem le_rR (K : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (y : ℝ) : f y ≤ rR K f y := by
  have h := ENNReal.le_tsum (f := fun n : ℕ => (4 * K)⁻¹ ^ n * itM f n y) 0
  refine le_trans (le_of_eq ?_) h
  show f y = (4 * K)⁻¹ ^ 0 * f y
  rw [pow_zero, one_mul]

/-- The maximal function of a series. -/
theorem max_tsum {c : ℕ → ℝ≥0∞} {g : ℕ → ℝ → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) (y : ℝ) :
    hlMaximal (fun x => ∑' n, c n * g n x) y ≤ ∑' n, c n * hlMaximal (g n) y := by
  refine sSup_le ?_
  rintro z ⟨a, b, hab, ha, hb, rfl⟩
  have e : ∫⁻ x in Icc a b, ∑' n, c n * g n x = ∑' n, c n * ∫⁻ x in Icc a b, g n x := by
    have m : ∀ n, AEMeasurable (fun x => c n * g n x) (volume.restrict (Icc a b)) :=
      fun n => (measurable_const.mul (hg n)).aemeasurable
    rw [lintegral_tsum m]
    exact tsum_congr fun n => lintegral_const_mul _ (hg n)
  rw [e, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (le_sSup ⟨a, b, hab, ha, hb, rfl⟩)

/-- **The sum is an `A_1` weight.** -/
theorem rR_a1 {K : ℝ≥0∞} (K0 : K ≠ 0) (Kt : K ≠ ⊤) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (y : ℝ) : hlMaximal (rR K f) y ≤ 4 * K * rR K f y := by
  have k0 : 4 * K ≠ 0 := mul_ne_zero (by norm_num) K0
  have kt : 4 * K ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) Kt
  refine (max_tsum (c := fun n => (4 * K)⁻¹ ^ n) (itM_meas hf) y).trans ?_
  have e : ∀ n : ℕ, (4 * K)⁻¹ ^ n * hlMaximal (itM f n) y = 4 * K * ((4 * K)⁻¹ ^ (n + 1) * itM f (n + 1) y) := fun n => by
    show _ = 4 * K * ((4 * K)⁻¹ ^ (n + 1) * hlMaximal (itM f n) y)
    have g1 : 4 * K * ((4 * K)⁻¹ ^ (n + 1) * hlMaximal (itM f n) y) = 4 * K * (4 * K)⁻¹ * ((4 * K)⁻¹ ^ n * hlMaximal (itM f n) y) := by
      rw [pow_succ]
      ring
    rw [g1, ENNReal.mul_inv_cancel k0 kt, one_mul]
  rw [tsum_congr e, ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective fun n => (4 * K)⁻¹ ^ n * itM f n y)

theorem pow_swap (x : ℝ≥0∞) (p : ℝ) (n : ℕ) : (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]

theorem two_inv_pow (n : ℕ) : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

/-- An elementary form of the convexity of powers. -/
theorem sum_pow {p : ℝ} (hp : 1 ≤ p) (a : ℕ → ℝ≥0∞) : (∑' n, (4 : ℝ≥0∞)⁻¹ ^ n * a n) ^ p ≤ 2 ^ p * ∑' n, (2 : ℝ≥0∞)⁻¹ ^ n * a n ^ p := by
  have p0 : 0 < p := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' n, (2 : ℝ≥0∞)⁻¹ ^ n * a n ^ p := ⟨_, rfl⟩
  have h1 : ∀ n, a n ≤ 2 ^ n * S ^ (1 / p) := fun n => by
    have g1 : (2 : ℝ≥0∞)⁻¹ ^ n * a n ^ p ≤ S := by
      rw [hS]
      exact ENNReal.le_tsum (f := fun n => (2 : ℝ≥0∞)⁻¹ ^ n * a n ^ p) n
    have g2 : a n ^ p ≤ 2 ^ n * S := by
      have g3 := mul_le_mul' (le_refl ((2 : ℝ≥0∞) ^ n)) g1
      rwa [← mul_assoc, two_inv_pow, one_mul] at g3
    have g4 := ENNReal.rpow_le_rpow g2 (one_div_nonneg.2 p0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel p0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 p0.le)] at g4
    refine g4.trans (mul_le_mul' ?_ le_rfl)
    have g5 : (1 : ℝ≥0∞) ≤ 2 ^ n := one_le_pow_of_one_le' (by norm_num) n
    calc ((2 : ℝ≥0∞) ^ n) ^ (1 / p) ≤ ((2 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le g5 ((div_le_one p0).2 hp)
      _ = 2 ^ n := ENNReal.rpow_one _
  have e4 : ∀ n : ℕ, (4 : ℝ≥0∞)⁻¹ ^ n * 2 ^ n = 2⁻¹ ^ n := fun n => by
    have g1 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    have g2 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
      rw [g1]
      exact ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))
    rw [← mul_pow, g2, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have h2 : ∑' n, (4 : ℝ≥0∞)⁻¹ ^ n * a n ≤ 2 * S ^ (1 / p) := by
    calc ∑' n, (4 : ℝ≥0∞)⁻¹ ^ n * a n ≤ ∑' n, (2 : ℝ≥0∞)⁻¹ ^ n * S ^ (1 / p) := by
          refine ENNReal.tsum_le_tsum fun n => (mul_le_mul' le_rfl (h1 n)).trans (le_of_eq ?_)
          rw [← mul_assoc, e4]
      _ = 2 * S ^ (1 / p) := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  have h3 := ENNReal.rpow_le_rpow h2 p0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ p0.le, ← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one, hS] at h3

/-- **The norm of the sum.** -/
theorem rR_nm {p : ℝ} (hp : 1 ≤ p) {K : ℝ≥0∞} (K0 : K ≠ 0) (Kt : K ≠ ⊤) {ω f : ℝ → ℝ≥0∞} (hω : Measurable ω) (hf : Measurable f)
    (hM : ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ y, hlMaximal g y ^ p * ω y ≤ K ^ p * ∫⁻ y, g y ^ p * ω y) :
    ∫⁻ y, rR K f y ^ p * ω y ≤ 2 ^ p * 2 * ∫⁻ y, f y ^ p * ω y := by
  have p0 : 0 ≤ p := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = ∫⁻ y, f y ^ p * ω y := ⟨_, rfl⟩
  have h1 : ∀ n, ∫⁻ y, itM f n y ^ p * ω y ≤ (K ^ p) ^ n * X := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_mul, hX]
      exact le_rfl
    | succ n ih =>
      refine (hM _ (itM_meas hf n)).trans ((mul_le_mul' le_rfl ih).trans (le_of_eq ?_))
      rw [pow_succ]
      ring
  have h2 : ∀ y, rR K f y ^ p ≤ 2 ^ p * ∑' n, (2 : ℝ≥0∞)⁻¹ ^ n * (K⁻¹ ^ n * itM f n y) ^ p := fun y => by
    refine le_trans (le_of_eq ?_) (sum_pow hp fun n => K⁻¹ ^ n * itM f n y)
    unfold rR
    congr 1
    refine tsum_congr fun n => ?_
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_pow, mul_assoc]
  have m1 : ∀ n, Measurable fun y => (K⁻¹ ^ n * itM f n y) ^ p := fun n => (measurable_const.mul (itM_meas hf n)).pow_const p
  have h3 : ∀ n, ∫⁻ y, (K⁻¹ ^ n * itM f n y) ^ p * ω y ≤ X := fun n => by
    have e1 : ∫⁻ y, (K⁻¹ ^ n * itM f n y) ^ p * ω y = (K⁻¹ ^ n) ^ p * ∫⁻ y, itM f n y ^ p * ω y := by
      rw [← lintegral_const_mul _ (show Measurable (fun y => itM f n y ^ p * ω y) from
        ((itM_meas hf n).pow_const p).mul hω)]
      refine lintegral_congr fun y => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ p0, mul_assoc]
    rw [e1]
    refine (mul_le_mul' le_rfl (h1 n)).trans (le_of_eq ?_)
    rw [pow_swap, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ p0, ← mul_pow, ENNReal.inv_mul_cancel K0 Kt, one_pow, ENNReal.one_rpow, one_mul]
  have h4 : ∫⁻ y, (∑' n, (2 : ℝ≥0∞)⁻¹ ^ n * (K⁻¹ ^ n * itM f n y) ^ p) * ω y ≤ 2 * X := by
    have e1 : ∀ y, (∑' n, (2 : ℝ≥0∞)⁻¹ ^ n * (K⁻¹ ^ n * itM f n y) ^ p) * ω y = ∑' n, (2 : ℝ≥0∞)⁻¹ ^ n * ((K⁻¹ ^ n * itM f n y) ^ p * ω y) := fun y => by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun n => mul_assoc _ _ _
    have m3 : ∀ n, Measurable (fun y => (K⁻¹ ^ n * itM f n y) ^ p * ω y) :=
      fun n => (m1 n).mul hω
    have m4 : ∀ n : ℕ, AEMeasurable
        (fun y => (2 : ℝ≥0∞)⁻¹ ^ n * ((K⁻¹ ^ n * itM f n y) ^ p * ω y)) volume :=
      fun n => (measurable_const.mul (m3 n)).aemeasurable
    rw [lintegral_congr e1, lintegral_tsum m4]
    calc ∑' n, ∫⁻ y, (2 : ℝ≥0∞)⁻¹ ^ n * ((K⁻¹ ^ n * itM f n y) ^ p * ω y) ≤ ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n * X := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [lintegral_const_mul _ (m3 n)]
          exact mul_le_mul' le_rfl (h3 n)
      _ = 2 * X := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  have m2 : Measurable fun y => (∑' n, (2 : ℝ≥0∞)⁻¹ ^ n * (K⁻¹ ^ n * itM f n y) ^ p) * ω y :=
    (Measurable.tsum fun n => measurable_const.mul (m1 n)).mul hω
  calc ∫⁻ y, rR K f y ^ p * ω y ≤ ∫⁻ y, 2 ^ p * ((∑' n, (2 : ℝ≥0∞)⁻¹ ^ n * (K⁻¹ ^ n * itM f n y) ^ p) * ω y) := lintegral_mono fun y => by
        refine (mul_le_mul' (h2 y) le_rfl).trans (le_of_eq (mul_assoc _ _ _))
    _ = 2 ^ p * ∫⁻ y, (∑' n, (2 : ℝ≥0∞)⁻¹ ^ n * (K⁻¹ ^ n * itM f n y) ^ p) * ω y := lintegral_const_mul _ m2
    _ ≤ 2 ^ p * (2 * X) := mul_le_mul' le_rfl h4
    _ = 2 ^ p * 2 * ∫⁻ y, f y ^ p * ω y := by rw [← mul_assoc, hX]

/-! ### Positivity and constants -/

/-- **The maximal function of a nonzero function is positive.** -/
theorem pos_max {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h : ¬ f =ᵐ[volume] 0) (y : ℝ) : 0 < hlMaximal f y := by
  rw [pos_iff_ne_zero]
  intro h0
  apply h
  rw [← lintegral_eq_zero_iff hf]
  have h1 : ∀ n : ℕ, volume.withDensity f (Icc (y - (n + 1)) (y + (n + 1))) = 0 := fun n => by
    have n0 : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
    have hab : y - (n + 1) < y + (n + 1) := by linarith
    have g1 : (ENNReal.ofReal (y + (n + 1) - (y - (n + 1))))⁻¹ * ∫⁻ x in Icc (y - (n + 1)) (y + (n + 1)), f x ≤ hlMaximal f y :=
      le_sSup ⟨_, _, hab, by linarith, by linarith, rfl⟩
    rw [h0] at g1
    rw [withDensity_apply _ measurableSet_Icc]
    rcases mul_eq_zero.1 (le_antisymm g1 zero_le) with g2 | g2
    · exact absurd g2 (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    · exact g2
  have h2 : (⋃ n : ℕ, Icc (y - ((n : ℝ) + 1)) (y + (n + 1))) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x - y|
    obtain ⟨g1, g2⟩ := abs_le.1 hn
    exact mem_iUnion.2 ⟨n, by linarith, by linarith⟩
  have h3 : volume.withDensity f univ = 0 := by
    rw [← h2]
    exact measure_iUnion_null h1
  rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h3

/-- The norm of the maximal operator. -/
def nM (p : ℝ) (k : ℝ≥0∞) : ℝ≥0∞ := (k ^ (p / (p - 1)) * KK p) ^ (1 / p) + 1

theorem nM_ok {p : ℝ} (hp : 1 < p) {k : ℝ≥0∞} (hk : k ≠ ⊤) : nM p k ≠ 0 ∧ nM p k ≠ ⊤ := by
  have g1 : (k ^ (p / (p - 1)) * KK p) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 (by linarith)) (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith [cj_gt hp]) hk) (KK_top hp))
  exact ⟨(zero_lt_one.trans_le le_add_self).ne', ENNReal.add_ne_top.2 ⟨g1, ENNReal.one_ne_top⟩⟩

theorem nM_wt {p : ℝ} {v : ℝ → ℝ≥0∞} (hv : ApWeight p v) {k : ℝ≥0∞} (hk : apCharacteristic p v ≤ k) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, hlMaximal g y ^ p * v y ≤ nM p k ^ p * ∫⁻ y, g y ^ p * v y := by
  have p0 : 0 < p := by linarith [hv.1]
  refine (max_wt hv hg hk).trans (mul_le_mul' ?_ le_rfl)
  have g1 : ((k ^ (p / (p - 1)) * KK p) ^ (1 / p)) ^ p = k ^ (p / (p - 1)) * KK p := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one]
  rw [← g1]
  exact ENNReal.rpow_le_rpow le_self_add p0.le

/-- **The dual weight** is a weight for the dual exponent. -/
theorem dual_wt {p : ℝ} {v : ℝ → ℝ≥0∞} (hv : ApWeight p v) : ApWeight (p / (p - 1)) (dl p v) ∧
    apCharacteristic (p / (p - 1)) (dl p v) ≤ apCharacteristic p v ^ (1 / (p - 1)) := by
  obtain ⟨hp, m, ha, hi, hc⟩ := hv
  have t0 : 0 < p - 1 := by linarith
  have e1 : p / (p - 1) - 1 = 1 / (p - 1) := by
    rw [div_sub_one t0.ne']
    congr 1
    ring
  have e2 : ∀ y, dl p v y ^ (-1 / (p / (p - 1) - 1)) = v y := fun y => by
    unfold dl
    have g1 : -1 / (p - 1) * (-1 / (p / (p - 1) - 1)) = 1 := by
      rw [e1, div_div_eq_mul_div, div_one, neg_mul, one_mul, div_mul_eq_mul_div, neg_mul_neg, one_mul, div_self t0.ne']
    rw [← ENNReal.rpow_mul, g1, ENNReal.rpow_one]
  have hchar : apCharacteristic (p / (p - 1)) (dl p v) ≤ apCharacteristic p v ^ (1 / (p - 1)) := by
    refine sSup_le ?_
    rintro z ⟨a, b, hab, rfl⟩
    unfold intervalAverage
    rw [lintegral_congr e2, e1]
    have g1 := ENNReal.rpow_le_rpow (char_le (p := p) (v := v) hab) (one_div_nonneg.2 t0.le)
    refine le_trans (le_of_eq ?_) g1
    rw [ENNReal.mul_rpow_of_nonneg ((ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in Icc a b, v y) _ (one_div_nonneg.2 t0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel t0.ne', ENNReal.rpow_one, mul_comm]
  refine ⟨⟨cj_gt hp, dl_meas m, ha.mono fun y hy => dl_ok hy, fun a b hab => ⟨(hi a b hab).2, ?_⟩, ?_⟩, hchar⟩
  · rw [lintegral_congr e2]
    exact (hi a b hab).1
  · exact hchar.trans_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 t0.le) hc.ne)

theorem char_one {p : ℝ} : apCharacteristic p (fun _ => 1) ≤ 1 := by
  refine sSup_le ?_
  rintro z ⟨a, b, hab, rfl⟩
  simp only [ENNReal.one_rpow, average_one a b hab, mul_one, le_refl]

/-! ### The estimate for one pair -/

/-- The characteristic of the auxiliary weights. -/
def cB (p p₀ : ℝ) (k : ℝ≥0∞) : ℝ≥0∞ := max ((4 * nM p k) ^ (p₀ - 1) * (4 * nM (p / (p - 1)) (k ^ (1 / (p - 1))))) 1

/-- The norm of the extrapolated estimate. -/
def cN (p p₀ : ℝ) (D : ℝ≥0∞) : ℝ≥0∞ := D ^ (1 / p₀) * ((2 ^ p * 2) ^ (1 / p) * (2 ^ (p / (p - 1)) * 2) ^ (1 / (p / (p - 1))))

theorem two_top {p : ℝ} (hp : 0 ≤ p) : (2 : ℝ≥0∞) ^ p * 2 ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp (by norm_num)) (by norm_num)

/-- **The estimate for a pair of measurable functions**, if the left side is finite. -/
theorem core_fin {p p₀ : ℝ} (hp₀ : 1 < p₀) {v u g : ℝ → ℝ≥0∞} (hv : ApWeight p v) {k D : ℝ≥0∞} (hk : apCharacteristic p v ≤ k) (kt : k ≠ ⊤) (Dt : D ≠ ⊤)
    (hu : Measurable u) (hg : Measurable g)
    (H : ∀ w, ApWeight p₀ w → apCharacteristic p₀ w ≤ cB p p₀ k → ∫⁻ y, u y ^ p₀ * w y ≤ D * ∫⁻ y, g y ^ p₀ * w y)
    (Xt : ∫⁻ y, u y ^ p * v y ≠ ⊤) (Yt : ∫⁻ y, g y ^ p * v y ≠ ⊤) : ∫⁻ y, u y ^ p * v y ≤ cN p p₀ D ^ p * ∫⁻ y, g y ^ p * v y := by
  obtain ⟨hσ, hσc⟩ := dual_wt hv
  have hv' := hv
  obtain ⟨hp, vm, va, _, _⟩ := hv'
  have t0 : 0 < p - 1 := by linarith
  have p0 : 0 < p := by linarith
  have s0 : 0 < p₀ - 1 := by linarith
  have q00 : 0 < p₀ := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = p / (p - 1) := ⟨_, rfl⟩
  have q1 : 1 < q := by
    rw [hq]
    exact cj_gt hp
  have q0 : 0 < q := by linarith
  have hpq : p.HolderConjugate q := by
    rw [hq]
    exact Real.HolderConjugate.conjExponent hp
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = p₀ / (p₀ - 1) := ⟨_, rfl⟩
  have hpq₀ : p₀.HolderConjugate q₀ := by
    rw [hq₀]
    exact Real.HolderConjugate.conjExponent hp₀
  obtain ⟨X, hX⟩ : ∃ X, X = ∫⁻ y, u y ^ p * v y := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫⁻ y, g y ^ p * v y := ⟨_, rfl⟩
  rw [← hX] at Xt ⊢
  rw [← hY] at Yt ⊢
  by_cases X0 : X = 0
  · rw [X0]
    exact zero_le
  -- a power weighted function which vanishes
  have van : ∀ {f : ℝ → ℝ≥0∞} {a : ℝ}, Measurable f → 0 < a → f =ᵐ[volume] 0 → ∀ w : ℝ → ℝ≥0∞, ∫⁻ y, f y ^ a * w y = 0 := fun {f a} _ ha h w => by
    have e : (fun y => f y ^ a * w y) =ᵐ[volume] fun _ => 0 := h.mono fun y hy => by
      show f y ^ a * w y = 0
      rw [hy]
      show (0 : ℝ≥0∞) ^ a * w y = 0
      rw [ENNReal.zero_rpow_of_pos ha, zero_mul]
    rw [lintegral_congr_ae e, lintegral_zero]
  -- the function on the right does not vanish
  have gn : ¬ g =ᵐ[volume] 0 := fun h => by
    have h1 := H (fun _ => 1) (one_ap p₀ hp₀) (char_one.trans (le_max_right _ _))
    rw [van hg q00 h fun _ => 1, mul_zero] at h1
    have h2 := (lintegral_eq_zero_iff ((hu.pow_const p₀).mul (measurable_const : Measurable fun _ : ℝ => (1 : ℝ≥0∞)))).1 (le_antisymm h1 zero_le)
    have h3 : u =ᵐ[volume] 0 := h2.mono fun y hy => by
      have h4 : u y ^ p₀ * 1 = 0 := hy
      rw [mul_one, ENNReal.rpow_eq_zero_iff] at h4
      rcases h4 with h4 | h4
      · exact h4.1
      · exact absurd h4.2 (not_lt.2 q00.le)
    exact X0 (hX.trans (van hu p0 h3 v))
  -- the two `A_1` weights
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ≥0∞, h = fun y => u y ^ (p - 1) * v y := ⟨_, rfl⟩
  have hm : Measurable h := by
    rw [hh]
    exact (hu.pow_const _).mul vm
  have uh : ∀ y, u y ^ p * v y = u y * h y := fun y => by
    have g1 : u y ^ (1 + (p - 1)) = u y ^ (1 : ℝ) * u y ^ (p - 1) := ENNReal.rpow_add_of_nonneg _ _ zero_le_one t0.le
    rw [ENNReal.rpow_one, add_sub_cancel] at g1
    rw [g1, hh, mul_assoc]
  have hn : ¬ h =ᵐ[volume] 0 := fun h0 => by
    apply X0
    have e : (fun y => u y * h y) =ᵐ[volume] fun _ => 0 := h0.mono fun y hy => by
      show u y * h y = 0
      rw [hy]
      exact mul_zero _
    rw [hX, lintegral_congr uh, lintegral_congr_ae e, lintegral_zero]
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = nM p k := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = nM q (k ^ (1 / (p - 1))) := ⟨_, rfl⟩
  have kt' : k ^ (1 / (p - 1)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 t0.le) kt
  obtain ⟨K₁0, K₁t⟩ := nM_ok hp kt
  obtain ⟨K₂0, K₂t⟩ := nM_ok q1 kt'
  rw [← hK₁] at K₁0 K₁t
  rw [← hK₂] at K₂0 K₂t
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = rR K₁ g := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, r₂ = rR K₂ h := ⟨_, rfl⟩
  have m₁ : Measurable r₁ := by
    rw [hr₁]
    exact rR_meas _ hg
  have m₂ : Measurable r₂ := by
    rw [hr₂]
    exact rR_meas _ hm
  have g₁ : ∀ y, g y ≤ r₁ y := by
    rw [hr₁]
    exact le_rR _ _
  have g₂ : ∀ y, h y ≤ r₂ y := by
    rw [hr₂]
    exact le_rR _ _
  have a₁ : ∀ y, hlMaximal r₁ y ≤ 4 * K₁ * r₁ y := by
    rw [hr₁]
    exact rR_a1 K₁0 K₁t hg
  have a₂ : ∀ y, hlMaximal r₂ y ≤ 4 * K₂ * r₂ y := by
    rw [hr₂]
    exact rR_a1 K₂0 K₂t hm
  have c₁0 : 4 * K₁ ≠ 0 := mul_ne_zero (by norm_num) K₁0
  have c₁t : 4 * K₁ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) K₁t
  have c₂0 : 4 * K₂ ≠ 0 := mul_ne_zero (by norm_num) K₂0
  have c₂t : 4 * K₂ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) K₂t
  have pos : ∀ {f r : ℝ → ℝ≥0∞} {c : ℝ≥0∞}, Measurable f → ¬ f =ᵐ[volume] 0 → (∀ y, f y ≤ r y) → (∀ y, hlMaximal r y ≤ c * r y) → ∀ y, 0 < r y :=
    fun {f r c} fm fn h1 h2 y => by
      have g1 := (pos_max fm fn y).trans_le ((maximal_mono _ _ h1 y).trans (h2 y))
      rw [pos_iff_ne_zero] at g1 ⊢
      exact right_ne_zero_of_mul g1
  have p₁ := pos hg gn g₁ a₁
  have p₂ := pos hm hn g₂ a₂
  -- the norms
  have n₁ : ∫⁻ y, r₁ y ^ p * v y ≤ 2 ^ p * 2 * Y := by
    rw [hr₁, hY, hK₁]
    rw [hK₁] at K₁0 K₁t
    exact rR_nm hp.le K₁0 K₁t vm hg (nM_wt hv hk)
  have n₂ : ∫⁻ y, r₂ y ^ q * dl p v y ≤ 2 ^ q * 2 * X := by
    have e1 : ∫⁻ y, h y ^ q * dl p v y = X := by
      rw [hX]
      refine lintegral_congr_ae (va.mono fun y hy => ?_)
      show h y ^ q * dl p v y = u y ^ p * v y
      have e2 : (p - 1) * q = p := by
        rw [hq]
        exact mul_div_cancel₀ p t0.ne'
      have e3 : v y ^ q * dl p v y = v y := by
        unfold dl
        have e4 : q + -1 / (p - 1) = 1 := by
          rw [hq, ← add_div, ← sub_eq_add_neg]
          exact div_self t0.ne'
        rw [← ENNReal.rpow_add _ _ hy.1.ne' hy.2.ne, e4, ENNReal.rpow_one]
      rw [hh]
      show (u y ^ (p - 1) * v y) ^ q * dl p v y = _
      rw [ENNReal.mul_rpow_of_nonneg _ _ q0.le, ← ENNReal.rpow_mul, e2, mul_assoc, e3]
    rw [← e1, hr₂]
    have hσ' : ApWeight q (dl p v) := by
      rw [hq]
      exact hσ
    have hσc' : apCharacteristic q (dl p v) ≤ k ^ (1 / (p - 1)) := by
      rw [hq]
      exact hσc.trans (ENNReal.rpow_le_rpow hk (one_div_nonneg.2 t0.le))
    rw [hK₂] at K₂0 K₂t ⊢
    exact rR_nm q1.le K₂0 K₂t (dl_meas vm) hm (nM_wt hσ' hσc')
  -- finiteness almost everywhere
  have fin : ∀ {r w : ℝ → ℝ≥0∞} {a : ℝ}, Measurable r → Measurable w → 0 < a → (∀ᵐ y ∂(volume : Measure ℝ), 0 < w y) → ∫⁻ y, r y ^ a * w y ≠ ⊤ →
      ∀ᵐ y ∂(volume : Measure ℝ), r y < ⊤ := fun {r w a} rm wm ha w0 hf => by
    filter_upwards [ae_lt_top ((rm.pow_const a).mul wm) hf, w0] with y y1 y2
    rw [lt_top_iff_ne_top]
    intro y3
    have y4 : r y ^ a * w y < ⊤ := y1
    rw [y3, ENNReal.top_rpow_of_pos ha, ENNReal.top_mul y2.ne'] at y4
    exact lt_irrefl _ y4
  have t₁ := fin m₁ vm p0 (va.mono fun _ h => h.1) (n₁.trans_lt (lt_top_iff_ne_top.2 (ENNReal.mul_ne_top (two_top p0.le) Yt))).ne
  have t₂ := fin m₂ (dl_meas vm) q0 (va.mono fun _ h => (dl_ok h).1) (n₂.trans_lt (lt_top_iff_ne_top.2 (ENNReal.mul_ne_top (two_top q0.le) Xt))).ne
  -- the auxiliary weight
  obtain ⟨hw, hwc⟩ := a1_prod hp₀ m₁ m₂ p₁ p₂ t₁ t₂ a₁ a₂ c₁0 c₁t c₂0 c₂t
  have hwB : apCharacteristic p₀ (fun y => r₁ y ^ (1 - p₀) * r₂ y) ≤ cB p p₀ k := by
    refine hwc.trans ?_
    unfold cB
    rw [hK₁, hK₂, hq]
    exact le_max_left _ _
  have H1 := H _ hw hwB
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫⁻ y, r₁ y * r₂ y := ⟨_, rfl⟩
  have H2 : ∫⁻ y, g y ^ p₀ * (r₁ y ^ (1 - p₀) * r₂ y) ≤ J := by
    rw [hJ]
    refine lintegral_mono_ae (t₁.mono fun y ht => ?_)
    rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    refine (mul_le_mul' (ENNReal.rpow_le_rpow (g₁ y) q00.le) le_rfl).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_add _ _ (p₁ y).ne' ht.ne, add_sub_cancel, ENNReal.rpow_one]
  -- the first use of Hölder's inequality
  have i0 : 1 / p₀ + 1 / q₀ = 1 := by
    rw [hq₀, one_div_div, ← add_div, add_sub_cancel]
    exact div_self q00.ne'
  have ho1 : X ≤ D ^ (1 / p₀) * J := by
    have g1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq₀ (f := fun y => (u y ^ p₀ * (r₁ y ^ (1 - p₀) * r₂ y)) ^ (1 / p₀))
      (g := fun y => (r₁ y * r₂ y) ^ (1 / q₀)) (((hu.pow_const _).mul ((m₁.pow_const _).mul m₂)).pow_const _).aemeasurable ((m₁.mul m₂).pow_const _).aemeasurable
    have q₀0 : 0 < q₀ := by
      rw [hq₀]
      exact div_pos q00 s0
    have e1 : ∀ y, ((u y ^ p₀ * (r₁ y ^ (1 - p₀) * r₂ y)) ^ (1 / p₀)) ^ p₀ = u y ^ p₀ * (r₁ y ^ (1 - p₀) * r₂ y) := fun y => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel q00.ne', ENNReal.rpow_one]
    have e2 : ∀ y, ((r₁ y * r₂ y) ^ (1 / q₀)) ^ q₀ = r₁ y * r₂ y := fun y => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel q₀0.ne', ENNReal.rpow_one]
    have g2 : X ≤ ∫⁻ y, ((fun y => (u y ^ p₀ * (r₁ y ^ (1 - p₀) * r₂ y)) ^ (1 / p₀)) * fun y => (r₁ y * r₂ y) ^ (1 / q₀)) y := by
      rw [hX]
      refine lintegral_mono_ae ?_
      filter_upwards [t₁, t₂] with y y1 y2
      rw [uh]
      refine (mul_le_mul' le_rfl (g₂ y)).trans (le_of_eq ?_)
      show u y * r₂ y = (u y ^ p₀ * (r₁ y ^ (1 - p₀) * r₂ y)) ^ (1 / p₀) * (r₁ y * r₂ y) ^ (1 / q₀)
      have b1 : 0 ≤ 1 / p₀ := one_div_nonneg.2 q00.le
      have b2 : 0 ≤ 1 / q₀ := one_div_nonneg.2 q₀0.le
      have b3 : (1 - p₀) * (1 / p₀) + 1 / q₀ = 0 := by
        have b4 : (1 - p₀) * (1 / p₀) + 1 / q₀ = (1 / p₀ + 1 / q₀) - p₀ * (1 / p₀) := by ring
        rw [b4, i0, mul_one_div_cancel q00.ne', sub_self]
      rw [ENNReal.mul_rpow_of_nonneg _ _ b1, ENNReal.mul_rpow_of_nonneg _ _ b1, ENNReal.mul_rpow_of_nonneg _ _ b2, ← ENNReal.rpow_mul,
        mul_one_div_cancel q00.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul]
      have b5 : u y * (r₁ y ^ ((1 - p₀) * (1 / p₀)) * r₂ y ^ (1 / p₀)) * (r₁ y ^ (1 / q₀) * r₂ y ^ (1 / q₀)) =
          u y * ((r₁ y ^ ((1 - p₀) * (1 / p₀)) * r₁ y ^ (1 / q₀)) * (r₂ y ^ (1 / p₀) * r₂ y ^ (1 / q₀))) := by ring
      rw [b5, ← ENNReal.rpow_add _ _ (p₁ y).ne' y1.ne, ← ENNReal.rpow_add _ _ (p₂ y).ne' y2.ne, b3, i0, ENNReal.rpow_zero, ENNReal.rpow_one, one_mul]
    have g3 := g2.trans g1
    rw [lintegral_congr e1, lintegral_congr e2, ← hJ] at g3
    refine g3.trans ((mul_le_mul' (ENNReal.rpow_le_rpow (H1.trans (mul_le_mul' le_rfl H2)) (one_div_nonneg.2 q00.le)) le_rfl).trans (le_of_eq ?_))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 q00.le), mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.2 q00.le) (one_div_nonneg.2 q₀0.le), i0, ENNReal.rpow_one]
  -- the second use
  have i1 : 1 / p + 1 / q = 1 := by
    rw [hq, one_div_div, ← add_div, add_sub_cancel]
    exact div_self p0.ne'
  have ho2 : J ≤ (2 ^ p * 2 * Y) ^ (1 / p) * (2 ^ q * 2 * X) ^ (1 / q) := by
    have g1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq (f := fun y => r₁ y * v y ^ (1 / p)) (g := fun y => r₂ y * v y ^ (-(1 / p)))
      (m₁.mul (vm.pow_const _)).aemeasurable (m₂.mul (vm.pow_const _)).aemeasurable
    have e0 : J = ∫⁻ y, ((fun y => r₁ y * v y ^ (1 / p)) * fun y => r₂ y * v y ^ (-(1 / p))) y := by
      rw [hJ]
      refine lintegral_congr_ae (va.mono fun y hy => ?_)
      show r₁ y * r₂ y = r₁ y * v y ^ (1 / p) * (r₂ y * v y ^ (-(1 / p)))
      have b1 : r₁ y * v y ^ (1 / p) * (r₂ y * v y ^ (-(1 / p))) = r₁ y * r₂ y * (v y ^ (1 / p) * v y ^ (-(1 / p))) := by ring
      rw [b1, ← ENNReal.rpow_add _ _ hy.1.ne' hy.2.ne, add_neg_cancel, ENNReal.rpow_zero, mul_one]
    have e1 : ∀ y, (r₁ y * v y ^ (1 / p)) ^ p = r₁ y ^ p * v y := fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ p0.le, ← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one]
    have e2 : ∀ y, (r₂ y * v y ^ (-(1 / p))) ^ q = r₂ y ^ q * dl p v y := fun y => by
      unfold dl
      have b1 : -(1 / p) * q = -1 / (p - 1) := by
        have b2 : -(1 / p) * q = -(p / p) / (p - 1) := by
          rw [hq]
          ring
        rw [b2, div_self p0.ne']
      rw [ENNReal.mul_rpow_of_nonneg _ _ q0.le, ← ENNReal.rpow_mul, b1]
    rw [← e0, lintegral_congr e1, lintegral_congr e2] at g1
    exact g1.trans (mul_le_mul' (ENNReal.rpow_le_rpow n₁ (one_div_nonneg.2 p0.le)) (ENNReal.rpow_le_rpow n₂ (one_div_nonneg.2 q0.le)))
  -- together
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X ^ (1 / q) := ⟨_, rfl⟩
  have Z0 : Z ≠ 0 := by
    rw [hZ]
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 X0) Xt).ne'
  have Zt : Z ≠ ⊤ := by
    rw [hZ]
    exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 q0.le) Xt
  have eX : X = X ^ (1 / p) * Z := by
    rw [hZ, ← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.2 p0.le) (one_div_nonneg.2 q0.le), i1, ENNReal.rpow_one]
  have f1 : X ^ (1 / p) * Z ≤ cN p p₀ D * Y ^ (1 / p) * Z := by
    rw [← eX]
    refine (ho1.trans (mul_le_mul' le_rfl ho2)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 p0.le), ENNReal.mul_rpow_of_nonneg (2 ^ q * 2) _ (one_div_nonneg.2 q0.le), ← hZ]
    unfold cN
    rw [← hq]
    ring
  have f2 := ENNReal.rpow_le_rpow (cancel Z0 Zt f1) p0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ p0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at f2

/-- **The estimate for a pair of measurable functions.** -/
theorem core_ex {p p₀ : ℝ} (hp₀ : 1 < p₀) {v u g : ℝ → ℝ≥0∞} (hv : ApWeight p v) {k D : ℝ≥0∞} (hk : apCharacteristic p v ≤ k) (kt : k ≠ ⊤) (Dt : D ≠ ⊤)
    (hu : Measurable u) (hg : Measurable g)
    (H : ∀ w, ApWeight p₀ w → apCharacteristic p₀ w ≤ cB p p₀ k → ∫⁻ y, u y ^ p₀ * w y ≤ D * ∫⁻ y, g y ^ p₀ * w y)
    (Yt : ∫⁻ y, g y ^ p * v y ≠ ⊤) : ∫⁻ y, u y ^ p * v y ≤ cN p p₀ D ^ p * ∫⁻ y, g y ^ p * v y := by
  have p0 : 0 < p := by linarith [hv.1]
  have vm := hv.2.1
  obtain ⟨un, hun⟩ : ∃ un : ℕ → ℝ → ℝ≥0∞, un = fun n : ℕ => (Icc (-(n : ℝ)) n).indicator fun x => min (u x) (n : ℝ≥0∞) := ⟨_, rfl⟩
  have um : ∀ n, Measurable (un n) := fun n => by
    rw [hun]
    exact (hu.min measurable_const).indicator measurableSet_Icc
  have ule : ∀ n x, un n x ≤ u x := fun n x => by
    rw [hun]
    exact (indicator_le_self _ _ x).trans (min_le_left _ _)
  have umono : Monotone un := fun a b hab x => by
    rw [hun]
    show (Icc (-(a : ℝ)) a).indicator (fun x => min (u x) (a : ℝ≥0∞)) x ≤ (Icc (-(b : ℝ)) b).indicator (fun x => min (u x) (b : ℝ≥0∞)) x
    have h1 : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    by_cases hx : x ∈ Icc (-(a : ℝ)) a
    · have hx' : x ∈ Icc (-(b : ℝ)) b := ⟨by linarith [hx.1], hx.2.trans h1⟩
      rw [indicator_of_mem hx, indicator_of_mem hx']
      exact min_le_min le_rfl (Nat.cast_le.2 hab)
    · rw [indicator_of_notMem hx]
      exact zero_le
  have usup : ∀ x, u x ≤ ⨆ n, un n x := fun x => by
    rw [← trunc_sup (u x)]
    refine iSup_le fun n => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    have h1 : (N : ℝ) ≤ (max n N : ℕ) := Nat.cast_le.2 (le_max_right n N)
    have hx : x ∈ Icc (-((max n N : ℕ) : ℝ)) (max n N : ℕ) := by
      obtain ⟨g1, g2⟩ := abs_le.1 (hN.trans h1)
      exact ⟨g1, g2⟩
    refine le_trans ?_ (le_iSup (fun n => un n x) (max n N))
    rw [hun]
    show _ ≤ (Icc (-((max n N : ℕ) : ℝ)) (max n N : ℕ)).indicator (fun x => min (u x) ((max n N : ℕ) : ℝ≥0∞)) x
    rw [indicator_of_mem hx]
    exact min_le_min le_rfl (Nat.cast_le.2 (le_max_left n N))
  have h1 : ∀ n, ∫⁻ y, un n y ^ p * v y ≤ cN p p₀ D ^ p * ∫⁻ y, g y ^ p * v y := fun n => by
    refine core_fin hp₀ hv hk kt Dt (um n) hg (fun w hw hwB => (lintegral_mono fun y => mul_le_mul' (ENNReal.rpow_le_rpow (ule n y) (by linarith)) le_rfl).trans
      (H w hw hwB)) ?_ Yt
    have g1 : ∫⁻ y, un n y ^ p * v y ≤ ∫⁻ y in Icc (-((n : ℝ) + 1)) (n + 1), (n : ℝ≥0∞) ^ p * v y := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Icc (-(n : ℝ)) n
      · have hy' : y ∈ Icc (-((n : ℝ) + 1)) (n + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [indicator_of_mem hy', hun]
        show (Icc (-(n : ℝ)) n).indicator (fun x => min (u x) (n : ℝ≥0∞)) y ^ p * v y ≤ _
        rw [indicator_of_mem hy]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (min_le_right _ _) p0.le) le_rfl
      · have e : un n y = 0 := by
          rw [hun]
          exact indicator_of_notMem hy _
        rw [e, ENNReal.zero_rpow_of_pos p0, zero_mul]
        exact zero_le
    refine (g1.trans_lt ?_).ne
    rw [lintegral_const_mul _ vm]
    have n0 : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg p0.le (ENNReal.natCast_ne_top n)) (hv.2.2.2.1 _ _ (by linarith)).1
  have h2 : ∀ y, u y ^ p * v y ≤ ⨆ n, un n y ^ p * v y := fun y => by
    rw [← ENNReal.iSup_mul, ← rpow_iSup _ p p0]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (usup y) p0.le) le_rfl
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_iSup (fun n => (show Measurable (fun y => un n y ^ p * v y) from
    ((um n).pow_const p).mul vm)) fun a b hab y => mul_le_mul' (ENNReal.rpow_le_rpow (umono hab y) p0.le) le_rfl]
  exact iSup_le h1

/-! ### Functions which are not measurable -/

/-- **Measurable minorants** with the same weighted integral. -/
theorem mino {p : ℝ} (hp : 0 < p) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (wa : ∀ᵐ y ∂(volume : Measure ℝ), 0 < w y ∧ w y < ⊤) (U : ℝ → ℝ≥0∞) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y ∂(volume : Measure ℝ), g y ≤ U y) ∧ ∫⁻ y, g y ^ p * w y = ∫⁻ y, U y ^ p * w y := by
  obtain ⟨φ, m, h1, h2⟩ := exists_measurable_le_lintegral_eq volume fun y => U y ^ p * w y
  refine ⟨fun y => (φ y * (w y)⁻¹) ^ (1 / p), (m.mul hw.inv).pow_const _, wa.mono fun y hy => ?_, ?_⟩
  · have g1 : φ y * (w y)⁻¹ ≤ U y ^ p := by
      refine (mul_le_mul' (h1 y) le_rfl).trans (le_of_eq ?_)
      show U y ^ p * w y * (w y)⁻¹ = _
      rw [mul_assoc, ENNReal.mul_inv_cancel hy.1.ne' hy.2.ne, mul_one]
    have g2 := ENNReal.rpow_le_rpow g1 (one_div_nonneg.2 hp.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at g2
  · rw [h2]
    refine lintegral_congr_ae (wa.mono fun y hy => ?_)
    show ((φ y * (w y)⁻¹) ^ (1 / p)) ^ p * w y = φ y
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, mul_assoc, ENNReal.inv_mul_cancel hy.1.ne' hy.2.ne, mul_one]

/-- **A minorant with the full finite integral for one weight** has the full integral for all weights. -/
theorem mino_all {p p₀ : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) {v g V : ℝ → ℝ≥0∞} (vm : Measurable v) (va : ∀ᵐ y ∂(volume : Measure ℝ), 0 < v y ∧ v y < ⊤)
    (hg : Measurable g) (hgV : ∀ᵐ y ∂(volume : Measure ℝ), g y ≤ V y) (hi : ∫⁻ y, g y ^ p * v y = ∫⁻ y, V y ^ p * v y) (ht : ∫⁻ y, g y ^ p * v y ≠ ⊤)
    {w : ℝ → ℝ≥0∞} (wm : Measurable w) (wa : ∀ᵐ y ∂(volume : Measure ℝ), 0 < w y ∧ w y < ⊤) : ∫⁻ y, V y ^ p₀ * w y ≤ ∫⁻ y, g y ^ p₀ * w y := by
  obtain ⟨g', m', h1, h2⟩ := mino hp₀ wm wa V
  rw [← h2]
  have mm : Measurable fun y => max (g y) (g' y) := hg.max m'
  have h3 : ∀ y, g y ^ p * v y ≤ max (g y) (g' y) ^ p * v y := fun y => mul_le_mul' (ENNReal.rpow_le_rpow (le_max_left _ _) hp.le) le_rfl
  have h4 : ∫⁻ y, max (g y) (g' y) ^ p * v y ≤ ∫⁻ y, g y ^ p * v y := by
    rw [hi]
    refine lintegral_mono_ae ?_
    filter_upwards [hgV, h1] with y y1 y2
    exact mul_le_mul' (ENNReal.rpow_le_rpow (max_le y1 y2) hp.le) le_rfl
  have h5 := ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall h3) ht ((mm.pow_const p).mul vm).aemeasurable h4
  refine lintegral_mono_ae ?_
  filter_upwards [h5, va] with y y1 y2
  refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ hp₀.le) le_rfl
  have g1 : max (g y) (g' y) ^ p ≤ g y ^ p := cancel y2.1.ne' y2.2.ne (le_of_eq y1.symm)
  exact (le_max_right _ _).trans ((ENNReal.rpow_le_rpow_iff hp).1 g1)

/-! ### The theorem -/

/-- **The extrapolation theorem of Rubio de Francia.** -/
theorem rdf_input : RubioDeFranciaExtrapolation := by
  intro F p₀ p hp₀ hp hF
  have p0 : 0 < p := by linarith
  have q00 : 0 < p₀ := by linarith
  have hq := cj_gt hp
  have t0 : 0 < p - 1 := by linarith
  have key : ∀ k : ℝ≥0∞, k ≠ ⊤ → ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ v, ApWeight p v → apCharacteristic p v ≤ k → ∀ U V, F U V →
      ∫⁻ y, U y ^ p * v y ≤ c * ∫⁻ y, V y ^ p * v y := by
    intro k kt
    have b1 := (nM_ok hp kt).2
    have b2 := (nM_ok hq (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 t0.le) kt : k ^ (1 / (p - 1)) ≠ ⊤)).2
    have Bt : cB p p₀ k ≠ ⊤ := by
      refine (max_lt (lt_top_iff_ne_top.2 ?_) ENNReal.one_lt_top).ne
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.mul_ne_top (by norm_num) b1)) (ENNReal.mul_ne_top (by norm_num) b2)
    obtain ⟨D, Dt, hD⟩ := fam_unif hF Bt
    have Nt : cN p p₀ D ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 q00.le) Dt) (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 p0.le) (two_top p0.le)) (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 (by linarith)) (two_top (by linarith))))
    refine ⟨cN p p₀ D ^ p + 1, ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg p0.le Nt, ENNReal.one_ne_top⟩, fun v hv hk U V hUV => ?_⟩
    obtain ⟨_, vm, va, _, _⟩ := id hv
    by_cases hVt : ∫⁻ y, V y ^ p * v y = ⊤
    · rw [hVt, ENNReal.mul_top (zero_lt_one.trans_le le_add_self).ne']
      exact le_top
    obtain ⟨u, um, u1, u2⟩ := mino p0 vm va U
    obtain ⟨g, gm, g1, g2⟩ := mino p0 vm va V
    rw [← u2, ← g2]
    rw [← g2] at hVt
    refine (core_ex hp₀ hv hk kt Dt um gm (fun w hw hwB => ?_) hVt).trans (mul_le_mul' le_self_add le_rfl)
    calc ∫⁻ y, u y ^ p₀ * w y ≤ ∫⁻ y, U y ^ p₀ * w y := lintegral_mono_ae (u1.mono fun y hy => mul_le_mul' (ENNReal.rpow_le_rpow hy q00.le) le_rfl)
      _ ≤ D * ∫⁻ y, V y ^ p₀ * w y := hD w hw hwB U V hUV
      _ ≤ D * ∫⁻ y, g y ^ p₀ * w y := mul_le_mul' le_rfl (mino_all p0 q00 vm va gm g1 g2 hVt hw.2.1 hw.2.2.1)
  refine ⟨fun k => if h : k ≠ ⊤ then Classical.choose (key k h) else ⊤, fun k hk => ?_, fun v hv U V hUV => ?_⟩
  · show (if h : k ≠ ⊤ then Classical.choose (key k h) else ⊤) < ⊤
    rw [dif_pos hk.ne]
    exact lt_top_iff_ne_top.2 (Classical.choose_spec (key k hk.ne)).1
  · have hk := hv.2.2.2.2.ne
    show weightedPower p v U ≤ (if h : apCharacteristic p v ≠ ⊤ then Classical.choose (key _ h) else ⊤) * weightedPower p v V
    rw [dif_pos hk]
    exact (Classical.choose_spec (key _ hk)).2 v hv le_rfl U V hUV

end

end TrilinearHilbert.Manuscript.Classic
