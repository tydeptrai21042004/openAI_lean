/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section02.OuterReduction
import TrilinearHilbert.Section03.Lemma3_5
import TrilinearHilbert.Section06.Lemma6_1
import TrilinearHilbert.Section07.Lemma7_1
import TrilinearHilbert.Section10.BaseExpansion

/-!
# Lemma 7.2 (pp. 53–57): the short-block comparison

## Contents

1. Lemma 7.2 (pp. 54–55): the local masses on the sampling windows
2. Lemma 7.2 (pp. 54–57): absolute progression estimates on the slow lattice and the fast torus
3. Lemma 7.2 (p. 54): replacing the kernel by a sampled value
4. Lemma 7.2 (p. 55): the quadratic randomization on the fast torus
5. Lemma 7.2 (p. 54): the slow lattice and the fast torus
6. Lemma 7.2 (pp. 54–55): the sampled form and the first replacement
7. Lemma 7.2 (p. 56): the return to the continuous form by bursts
8. Lemma 7.2 (pp. 55–56): the randomized sampled form is bounded by the burst forms
9. Lemma 7.2 (pp. 54–57): clipping, bursts, positions and exponents
10. Lemma 7.2 (pp. 54–56): the lattice-times-torus estimates and the clipping error
11. Lemma 7.2 (pp. 54–56): the bound for one summation interval
12. Lemma 7.2 (p. 55): Minkowski's inequality in the random signs
13. Lemma 7.2 (pp. 54–55): the local masses of the sampled functions, and the approximation
14. Lemma 7.2 (pp. 55–56): the mean over the signs of the errors of one interval
15. Lemma 7.2 (pp. 54–56): the sum of the errors over the intervals and the depths
16. Lemma 7.2 (pp. 56–57): the Hölder inequalities of the last step
17. Lemma 7.2 (pp. 56–57): the constant `C_N(q)` and Lemma 7.1 for the burst inputs
18. Lemma 7.2 (p. 57): the mixed norms of the burst inputs
19. Lemma 7.2 (pp. 54–57): the bound for one rectangle of leaf depths
20. Lemma 7.2 (pp. 54–57): the sum over the intervals of one rectangle
21. Lemma 7.2 (p. 54): the rectangles of leaf depths
22. Lemma 7.2 (p. 54): the levels and positions of the rectangles, and the masks
23. Lemma 7.2 (pp. 54–57): the assembly for normalized inputs
24. Lemma 7.2 (pp. 53–57): the short-block comparison
-/

/-!
# Lemma 7.2 (pp. 54–55): the local masses on the sampling windows

The density `z` stands for the squared norm of one input.

* `cover_mass` — disjoint leaves with normalized mass at most one, all contained in a set `B`, have total mass at most `|B|`;
  this gives `M_{j,I} ≤ C |I|`;
* **`window_mass`** — "disjoint leaves meeting a window of length `O(δ)` have total length at most `O(δ) + 2 r_t`", hence the
  mass on the window of leaves of length at most `r` is at most `D + 2r`: this is `e_j(n)² ≤ C` for a regular slot
  (`regular_mass`, with the constant `m + 2/β` for `δ = β r`);
* `overlap_mass`, **`lattice_mass`** — the windows `[δ(n+a), δ(n+a+m))` cover each point exactly `m` times, so
  `∑_n ∫_{W_n} z = m ∫ z`: the bounds `∑_I M_{j,I} ≤ C|E_j|` and `δ ∑_n e_j(n)² ≤ C|E_j|`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-! ### Disjoint leaves -/

section Leaves

variable {ι : Type*} {S : Finset ι} {J : ι → Set ℝ} {z : ℝ → ℝ≥0∞}

/-- Disjoint leaves of normalized mass at most one inside `B`. -/
theorem cover_mass (hd : (S : Set ι).PairwiseDisjoint J) (hm : ∀ i ∈ S, MeasurableSet (J i))
    (hz : ∀ i ∈ S, ∫⁻ y in J i, z y ≤ volume (J i)) {B : Set ℝ} (hB : ∀ i ∈ S, J i ⊆ B) :
    ∫⁻ y in ⋃ i ∈ S, J i, z y ≤ volume B := by
  calc ∫⁻ y in ⋃ i ∈ S, J i, z y = ∑ i ∈ S, ∫⁻ y in J i, z y := lintegral_biUnion_finset hd hm z
    _ ≤ ∑ i ∈ S, volume (J i) := Finset.sum_le_sum hz
    _ = volume (⋃ i ∈ S, J i) := (measure_biUnion_finset hd hm).symm
    _ ≤ volume B := measure_mono (iUnion₂_subset hB)

/-- **The mass of short leaves on a window.** -/
theorem window_mass {a ℓ : ι → ℝ} (hd : (S : Set ι).PairwiseDisjoint fun i => Ico (a i) (a i + ℓ i)) {r : ℝ}
    (hr : ∀ i ∈ S, ℓ i ≤ r) (hz : ∀ i ∈ S, ∫⁻ y in Ico (a i) (a i + ℓ i), z y ≤ volume (Ico (a i) (a i + ℓ i)))
    (w D : ℝ) : ∫⁻ y in Ico w (w + D) ∩ ⋃ i ∈ S, Ico (a i) (a i + ℓ i), z y ≤ ENNReal.ofReal (D + 2 * r) := by
  classical
  obtain ⟨S', hS'⟩ : ∃ S', S' = S.filter fun i => (Ico w (w + D) ∩ Ico (a i) (a i + ℓ i)).Nonempty := ⟨_, rfl⟩
  have hsub : S' ⊆ S := by
    rw [hS']
    exact Finset.filter_subset _ _
  have hcov : Ico w (w + D) ∩ ⋃ i ∈ S, Ico (a i) (a i + ℓ i) ⊆ ⋃ i ∈ S', Ico (a i) (a i + ℓ i) := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy'
    refine mem_iUnion₂.2 ⟨i, ?_, hyi⟩
    rw [hS', Finset.mem_filter]
    exact ⟨hi, y, hy, hyi⟩
  have hB : ∀ i ∈ S', Ico (a i) (a i + ℓ i) ⊆ Ico (w - r) (w + D + r) := by
    intro i hi y hy
    rw [hS', Finset.mem_filter] at hi
    obtain ⟨hiS, u, hu, hui⟩ := hi
    have h1 := hr i hiS
    have h2 := hy.1
    have h3 := hy.2
    have h4 := hu.1
    have h5 := hu.2
    have h6 := hui.1
    have h7 := hui.2
    exact ⟨by linarith, by linarith⟩
  have key := cover_mass (z := z) (hd.subset (Finset.coe_subset.2 hsub)) (fun i _ => measurableSet_Ico)
    (fun i hi => hz i (hsub hi)) hB
  refine (lintegral_mono_set hcov).trans (key.trans (le_of_eq ?_))
  rw [Real.volume_Ico]
  congr 1
  ring

/-- For a regular slot, with `δ = β r` and windows of length `m δ`, the mass on a window is at most `(m + 2/β) δ`. -/
theorem regular_mass {a ℓ : ι → ℝ} (hd : (S : Set ι).PairwiseDisjoint fun i => Ico (a i) (a i + ℓ i)) {r β : ℝ}
    (hβ : 0 < β) (hr : ∀ i ∈ S, ℓ i ≤ r)
    (hz : ∀ i ∈ S, ∫⁻ y in Ico (a i) (a i + ℓ i), z y ≤ volume (Ico (a i) (a i + ℓ i))) (w m : ℝ) :
    ∫⁻ y in Ico w (w + m * (β * r)) ∩ ⋃ i ∈ S, Ico (a i) (a i + ℓ i), z y ≤ ENNReal.ofReal ((m + 2 / β) * (β * r)) := by
  refine (window_mass hd hr hz w (m * (β * r))).trans (le_of_eq ?_)
  congr 1
  have h : 2 / β * β = 2 := div_mul_cancel₀ 2 hβ.ne'
  calc m * (β * r) + 2 * r = m * (β * r) + (2 / β * β) * r := by rw [h]
    _ = (m + 2 / β) * (β * r) := by ring

end Leaves

/-! ### Overlapping windows -/

/-- Windows which cover each point at most `M` times. -/
theorem overlap_mass {ν : Type*} [Countable ν] {W : ν → Set ℝ} (hW : ∀ n, MeasurableSet (W n)) {z : ℝ → ℝ≥0∞}
    (hz : Measurable z) {M : ℝ≥0∞} (hM : ∀ y, ∑' n, (W n).indicator (fun _ => (1 : ℝ≥0∞)) y ≤ M) :
    ∑' n, ∫⁻ y in W n, z y ≤ M * ∫⁻ y, z y := by
  have e : ∀ n, ∫⁻ y in W n, z y = ∫⁻ y, (W n).indicator (fun _ => (1 : ℝ≥0∞)) y * z y := by
    intro n
    rw [← lintegral_indicator (hW n)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ W n
    · rw [indicator_of_mem hy, indicator_of_mem hy, one_mul]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  have m1 : ∀ n, AEMeasurable (fun y => (W n).indicator (fun _ => (1 : ℝ≥0∞)) y * z y) volume := fun n =>
    ((measurable_const.indicator (hW n)).mul hz).aemeasurable
  calc ∑' n, ∫⁻ y in W n, z y = ∑' n, ∫⁻ y, (W n).indicator (fun _ => (1 : ℝ≥0∞)) y * z y := tsum_congr e
    _ = ∫⁻ y, ∑' n, (W n).indicator (fun _ => (1 : ℝ≥0∞)) y * z y := (lintegral_tsum m1).symm
    _ ≤ ∫⁻ y, M * z y := by
        refine lintegral_mono fun y => ?_
        show ∑' n, (W n).indicator (fun _ => (1 : ℝ≥0∞)) y * z y ≤ M * z y
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (hM y) _
    _ = M * ∫⁻ y, z y := lintegral_const_mul _ hz

/-- The window with index `n`. -/
def win (δ a : ℝ) (m : ℕ) (n : ℤ) : Set ℝ := Ico (δ * (n + a)) (δ * (n + a + m))

theorem win_iff {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (m : ℕ) (n : ℤ) (y : ℝ) :
    y ∈ win δ a m n ↔ n ∈ Finset.Ioc (⌊y / δ - a⌋ - m) ⌊y / δ - a⌋ := by
  have hy : δ * (y / δ) = y := mul_div_cancel₀ y hδ.ne'
  have h1 : δ * (n + a) ≤ y ↔ n ≤ ⌊y / δ - a⌋ := by
    rw [Int.le_floor]
    constructor
    · intro h
      have h2 : (n : ℝ) + a ≤ y / δ := by
        rw [le_div_iff₀ hδ, mul_comm]
        exact h
      linarith
    · intro h
      have h2 : (n : ℝ) + a ≤ y / δ := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
      rwa [hy] at h3
  have h4 : y < δ * (n + a + m) ↔ ⌊y / δ - a⌋ - m < n := by
    rw [sub_lt_iff_lt_add, Int.floor_lt]
    push_cast
    constructor
    · intro h
      have h2 : y / δ < n + a + m := by
        rw [div_lt_iff₀ hδ, mul_comm]
        exact h
      linarith
    · intro h
      have h2 : y / δ < n + a + m := by linarith
      have h3 := mul_lt_mul_of_pos_left h2 hδ
      rwa [hy] at h3
  rw [Finset.mem_Ioc]
  constructor
  · intro h
    exact ⟨h4.1 h.2, h1.1 h.1⟩
  · intro h
    exact ⟨h1.2 h.2, h4.2 h.1⟩

/-- Each point lies in exactly `m` windows. -/
theorem win_count {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (m : ℕ) (y : ℝ) :
    ∑' n : ℤ, (win δ a m n).indicator (fun _ => (1 : ℝ≥0∞)) y = m := by
  obtain ⟨T, hT⟩ : ∃ T, T = Finset.Ioc (⌊y / δ - a⌋ - (m : ℤ)) ⌊y / δ - a⌋ := ⟨_, rfl⟩
  have hiff : ∀ n : ℤ, y ∈ win δ a m n ↔ n ∈ T := by
    intro n
    rw [hT]
    exact win_iff hδ a m n y
  have h0 : ∀ n ∉ T, (win δ a m n).indicator (fun _ => (1 : ℝ≥0∞)) y = 0 := fun n hn =>
    indicator_of_notMem (fun h => hn ((hiff n).1 h)) _
  have h1 : ∀ n ∈ T, (win δ a m n).indicator (fun _ => (1 : ℝ≥0∞)) y = 1 := fun n hn =>
    indicator_of_mem ((hiff n).2 hn) _
  have hc : T.card = m := by
    rw [hT, Int.card_Ioc, sub_sub_cancel, Int.toNat_natCast]
  rw [tsum_eq_sum h0, Finset.sum_congr rfl h1, Finset.sum_const, hc, nsmul_eq_mul, mul_one]

/-- **The masses of all windows.** -/
theorem lattice_mass {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (m : ℕ) {z : ℝ → ℝ≥0∞} (hz : Measurable z) :
    ∑' n : ℤ, ∫⁻ y in win δ a m n, z y ≤ m * ∫⁻ y, z y :=
  overlap_mass (fun _ => measurableSet_Ico) hz fun y => (win_count hδ a m y).le

/-- `∑ e_n⁴ ≤ C ∑ e_n²` when `e_n² ≤ C`; here `x_n = e_n²`. -/
theorem fourth_from_second {ν : Type*} {x : ν → ℝ≥0∞} {C : ℝ≥0∞} (h : ∀ n, x n ≤ C) :
    ∑' n, x n ^ 2 ≤ C * ∑' n, x n := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [sq]
  exact mul_le_mul_left (h n) _

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 54–57): absolute progression estimates on the slow lattice and the fast torus

"Here and below the lattice form bounds follow from the same pair-coordinate argument as Lemma 2.1. For two different
progression slots the integer pair map is injective onto its image, and the pair map on the connected torus is
Haar-surjective."

Both statements are used here through one property of an invariant measure `μ` on a commutative group:
`∫ ψ(k t) dt ≤ ∫ ψ` for every integer `k ≠ 0` (`Dil`). It holds on `ℤ` (`dil_int`: multiplication by `k` is injective), on the
circle (`dil_circle`: it preserves the Haar measure) and on their product (`dil_prod`). With

  `Λ(P) = ∫∫ P₀(x) P₁(x + t) P₂(x + 2t) P₃(x + 3t) dt dx`:

* `pair_le` — the pair-coordinate bound for two different slots;
* **`prog_two`** — `Λ(P) ≤ ∏ ‖P_j‖₂` (exponents `2,2,2,2`), used for the sampling errors;
* **`prog_three`** — `Λ(P) ≤ ‖P_a‖₁ ∏_{j≠a} ‖P_j‖₃` (exponents `1,3,3,3`), used for the clipping error.

All functions are measurable with values in `[0, ∞]`, so there are no integrability conditions.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory MeasureTheory.Measure
open scoped ENNReal

noncomputable section

instance unit_pos : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-! ### Dilations -/

/-- Integer dilations are measurable and do not increase integrals. -/
structure Dil {G : Type*} [AddCommGroup G] [MeasurableSpace G] (μ : Measure G) : Prop where
  meas : ∀ k : ℤ, Measurable fun t : G => k • t
  le : ∀ k : ℤ, k ≠ 0 → ∀ ψ : G → ℝ≥0∞, Measurable ψ → ∫⁻ t, ψ (k • t) ∂μ ≤ ∫⁻ t, ψ t ∂μ

theorem dil_int : Dil (count : Measure ℤ) where
  meas _ := Measurable.of_discrete
  le k hk ψ _ := by
    have hinj : Function.Injective fun t : ℤ => k • t := by
      intro x y h
      have h' : k * x = k * y := h
      exact mul_left_cancel₀ hk h'
    rw [lintegral_count, lintegral_count]
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj ψ

theorem dil_circle : Dil (volume : Measure (AddCircle (1 : ℝ))) where
  meas k := (continuous_zsmul k).measurable
  le k hk ψ hψ := ((measurePreserving_zsmul (volume : Measure (AddCircle (1 : ℝ))) hk).lintegral_comp hψ).le

theorem dil_prod {G H : Type*} [AddCommGroup G] [MeasurableSpace G] [AddCommGroup H] [MeasurableSpace H]
    {μ : Measure G} {ν : Measure H} [SFinite μ] [SFinite ν] (hμ : Dil μ) (hν : Dil ν) : Dil (μ.prod ν) where
  meas k := ((hμ.meas k).comp measurable_fst).prodMk ((hν.meas k).comp measurable_snd)
  le k hk ψ hψ := by
    have hm : Measurable fun z : G × H => ψ (k • z.1, k • z.2) :=
      hψ.comp (((hμ.meas k).comp measurable_fst).prodMk ((hν.meas k).comp measurable_snd))
    calc ∫⁻ z, ψ (k • z) ∂(μ.prod ν) = ∫⁻ x, ∫⁻ y, ψ (k • x, k • y) ∂ν ∂μ :=
          lintegral_prod (fun z : G × H => ψ (k • z.1, k • z.2)) hm.aemeasurable
      _ ≤ ∫⁻ x, ∫⁻ y, ψ (k • x, y) ∂ν ∂μ :=
          lintegral_mono fun x => hν.le k hk (fun y => ψ (k • x, y)) (hψ.comp measurable_prodMk_left)
      _ ≤ ∫⁻ x, ∫⁻ y, ψ (x, y) ∂ν ∂μ := hμ.le k hk (fun x => ∫⁻ y, ψ (x, y) ∂ν) hψ.lintegral_prod_right'
      _ = ∫⁻ z, ψ z ∂(μ.prod ν) := (lintegral_prod _ hψ.aemeasurable).symm

/-- The slow lattice times the fast torus. -/
theorem dil_slow_fast : Dil ((count : Measure ℤ).prod (volume : Measure (AddCircle (1 : ℝ)))) :=
  dil_prod dil_int dil_circle

/-! ### Two slots -/

section Pairs

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure G} [SFinite μ]
  [μ.IsAddLeftInvariant]

theorem slot_meas (h : Dil μ) (j : ℤ) : Measurable fun p : G × G => p.2 + j • p.1 :=
  measurable_snd.add ((h.meas j).comp measurable_fst)

/-- **The pair-coordinate bound** for two different slots. -/
theorem pair_le (h : Dil μ) {i j : ℤ} (hij : i ≠ j) {φ ψ : G → ℝ≥0∞} (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫⁻ p : G × G, φ (p.2 + i • p.1) * ψ (p.2 + j • p.1) ∂(μ.prod μ) ≤ (∫⁻ x, φ x ∂μ) * ∫⁻ x, ψ x ∂μ := by
  have hk : j - i ≠ 0 := sub_ne_zero.2 (Ne.symm hij)
  have m1 : Measurable fun p : G × G => φ (p.2 + i • p.1) * ψ (p.2 + j • p.1) :=
    (hφ.comp (slot_meas h i)).mul (hψ.comp (slot_meas h j))
  have m2 : Measurable fun p : G × G => φ p.2 * ψ (p.2 + (j - i) • p.1) :=
    (hφ.comp measurable_snd).mul (hψ.comp (slot_meas h (j - i)))
  have shift : ∀ t : G, ∫⁻ x, φ (x + i • t) * ψ (x + j • t) ∂μ = ∫⁻ x, φ x * ψ (x + (j - i) • t) ∂μ := by
    intro t
    rw [← lintegral_add_right_eq_self (μ := μ) (fun x => φ x * ψ (x + (j - i) • t)) (i • t)]
    refine lintegral_congr fun x => ?_
    have e : x + i • t + (j - i) • t = x + j • t := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    show φ (x + i • t) * ψ (x + j • t) = φ (x + i • t) * ψ (x + i • t + (j - i) • t)
    rw [e]
  have inner : ∀ x : G, ∫⁻ t, φ x * ψ (x + (j - i) • t) ∂μ ≤ φ x * ∫⁻ y, ψ y ∂μ := by
    intro x
    have m3 : Measurable fun y : G => ψ (x + y) := hψ.comp (measurable_const_add x)
    have m4 : Measurable fun t : G => ψ (x + (j - i) • t) := m3.comp (h.meas (j - i))
    calc ∫⁻ t, φ x * ψ (x + (j - i) • t) ∂μ = φ x * ∫⁻ t, ψ (x + (j - i) • t) ∂μ := lintegral_const_mul _ m4
      _ ≤ φ x * ∫⁻ y, ψ (x + y) ∂μ := mul_le_mul_right (h.le (j - i) hk (fun y => ψ (x + y)) m3) _
      _ = φ x * ∫⁻ y, ψ y ∂μ := by rw [lintegral_add_left_eq_self ψ x]
  calc ∫⁻ p : G × G, φ (p.2 + i • p.1) * ψ (p.2 + j • p.1) ∂(μ.prod μ)
      = ∫⁻ t, ∫⁻ x, φ (x + i • t) * ψ (x + j • t) ∂μ ∂μ := lintegral_prod _ m1.aemeasurable
    _ = ∫⁻ t, ∫⁻ x, φ x * ψ (x + (j - i) • t) ∂μ ∂μ := lintegral_congr shift
    _ = ∫⁻ x, ∫⁻ t, φ x * ψ (x + (j - i) • t) ∂μ ∂μ :=
        lintegral_lintegral_swap (f := fun t x => φ x * ψ (x + (j - i) • t)) m2.aemeasurable
    _ ≤ ∫⁻ x, φ x * ∫⁻ y, ψ y ∂μ ∂μ := lintegral_mono inner
    _ = (∫⁻ x, φ x ∂μ) * ∫⁻ x, ψ x ∂μ := lintegral_mul_const _ hφ

/-! ### Four slots -/

/-- The index of a slot as an integer. -/
def sl (j : Fin 4) : ℤ := ((j : ℕ) : ℤ)

theorem sl_ne {i j : Fin 4} (h : i ≠ j) : sl i ≠ sl j := by
  intro hh
  apply h
  have h1 : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := hh
  exact Fin.ext (by exact_mod_cast h1)

/-- The absolute progression integral. -/
def Lam (μ : Measure G) (P : Fin 4 → G → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p : G × G, ∏ j, P j (p.2 + sl j • p.1) ∂(μ.prod μ)

theorem root_two (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem root_three (x : ℝ≥0∞) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Exponents `2,2,2,2`.** The pairs `(0,1)` and `(2,3)` are used. -/
theorem prog_two (h : Dil μ) {P : Fin 4 → G → ℝ≥0∞} (hP : ∀ j, Measurable (P j)) :
    Lam μ P ≤ ∏ j, (∫⁻ x, P j x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → G × G → ℝ≥0∞, T = fun j p => P j (p.2 + sl j • p.1) := ⟨_, rfl⟩
  have mT : ∀ j, Measurable (T j) := by
    intro j
    rw [hT]
    exact (hP j).comp (slot_meas h (sl j))
  have mTT : ∀ i j, AEMeasurable (fun p => T i p ^ 2 * T j p ^ 2) (μ.prod μ) := fun i j =>
    (((mT i).pow_const 2).mul ((mT j).pow_const 2)).aemeasurable
  have pr : ∀ i j : Fin 4, i ≠ j → ∫⁻ p, T i p ^ 2 * T j p ^ 2 ∂(μ.prod μ) ≤
      (∫⁻ x, P i x ^ 2 ∂μ) * ∫⁻ x, P j x ^ 2 ∂μ := by
    intro i j hij
    rw [hT]
    exact pair_le h (sl_ne hij) ((hP i).pow_const 2) ((hP j).pow_const 2)
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have conj2 : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have e1 : Lam μ P = ∫⁻ p, (T 0 p * T 1 p) * (T 2 p * T 3 p) ∂(μ.prod μ) := by
    unfold Lam
    refine lintegral_congr fun p => ?_
    rw [Fin.prod_univ_four, hT]
    simp only [mul_assoc]
  have e2 : ∀ i j, ∫⁻ p, (T i p * T j p) ^ (2 : ℝ) ∂(μ.prod μ) = ∫⁻ p, T i p ^ 2 * T j p ^ 2 ∂(μ.prod μ) := by
    intro i j
    refine lintegral_congr fun p => ?_
    rw [ENNReal.rpow_two, mul_pow]
  have hold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ) conj2 ((mT 0).mul (mT 1)).aemeasurable
    ((mT 2).mul (mT 3)).aemeasurable
  have hold' : ∫⁻ p, (T 0 p * T 1 p) * (T 2 p * T 3 p) ∂(μ.prod μ) ≤
      (∫⁻ p, (T 0 p * T 1 p) ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / 2 : ℝ) *
        (∫⁻ p, (T 2 p * T 3 p) ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / 2 : ℝ) := hold
  rw [e2, e2] at hold'
  have q1 := ENNReal.rpow_le_rpow (pr 0 1 (by decide)) half
  have q2 := ENNReal.rpow_le_rpow (pr 2 3 (by decide)) half
  rw [ENNReal.mul_rpow_of_nonneg _ _ half] at q1 q2
  rw [e1, Fin.prod_univ_four]
  refine hold'.trans ((mul_le_mul' q1 q2).trans (le_of_eq ?_))
  simp only [mul_assoc]

/-- `∏_{j ≠ a} (A B_j)^{1/3} = A ∏_{j ≠ a} B_j^{1/3}`. -/
theorem prod_three (a : Fin 4) (A : ℝ≥0∞) (B : Fin 4 → ℝ≥0∞) :
    ∏ j ∈ univ.erase a, (A * B j) ^ (1 / 3 : ℝ) = A * ∏ j ∈ univ.erase a, B j ^ (1 / 3 : ℝ) := by
  have h3 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hc : (univ.erase a : Finset (Fin 4)).card = 3 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  have e : ∀ j ∈ univ.erase a, (A * B j) ^ (1 / 3 : ℝ) = A ^ (1 / 3 : ℝ) * B j ^ (1 / 3 : ℝ) :=
    fun j _ => ENNReal.mul_rpow_of_nonneg _ _ h3
  have eA : (A ^ (1 / 3 : ℝ)) ^ 3 = A := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [prod_congr rfl e, prod_mul_distrib, prod_const, hc, eA]

/-- **Exponents `1,3,3,3`**, with the exponent one in the slot `a`. -/
theorem prog_three (h : Dil μ) {P : Fin 4 → G → ℝ≥0∞} (hP : ∀ j, Measurable (P j)) (a : Fin 4) :
    Lam μ P ≤ (∫⁻ x, P a x ∂μ) * ∏ j ∈ univ.erase a, (∫⁻ x, P j x ^ 3 ∂μ) ^ (1 / 3 : ℝ) := by
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → G × G → ℝ≥0∞, T = fun j p => P j (p.2 + sl j • p.1) := ⟨_, rfl⟩
  have mT : ∀ j, Measurable (T j) := by
    intro j
    rw [hT]
    exact (hP j).comp (slot_meas h (sl j))
  have h3 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hc : (univ.erase a : Finset (Fin 4)).card = 3 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  have pr : ∀ j ∈ univ.erase a, ∫⁻ p, T a p * T j p ^ 3 ∂(μ.prod μ) ≤ (∫⁻ x, P a x ∂μ) * ∫⁻ x, P j x ^ 3 ∂μ := by
    intro j hj
    have hij : a ≠ j := (ne_of_mem_erase hj).symm
    rw [hT]
    exact pair_le h (sl_ne hij) (hP a) ((hP j).pow_const 3)
  have e1 : Lam μ P = ∫⁻ p, ∏ j ∈ univ.erase a, (T a p * T j p ^ 3) ^ (1 / 3 : ℝ) ∂(μ.prod μ) := by
    unfold Lam
    refine lintegral_congr fun p => ?_
    have e2 : ∏ j ∈ univ.erase a, (T j p ^ 3) ^ (1 / 3 : ℝ) = ∏ j ∈ univ.erase a, T j p :=
      prod_congr rfl fun j _ => root_three _
    rw [prod_three a (T a p) fun j => T j p ^ 3, e2, mul_prod_erase univ (fun j => T j p) (mem_univ a), hT]
  have hsum : ∑ _j ∈ univ.erase a, (1 / 3 : ℝ) = 1 := by
    rw [sum_const, hc]
    norm_num
  rw [e1, ← prod_three a (∫⁻ x, P a x ∂μ) fun j => ∫⁻ x, P j x ^ 3 ∂μ]
  refine (ENNReal.lintegral_prod_norm_pow_le (univ.erase a) (f := fun j p => T a p * T j p ^ 3)
    (p := fun _ => (1 / 3 : ℝ)) (fun j _ => ((mT a).mul ((mT j).pow_const 3)).aemeasurable) hsum fun _ _ => h3).trans ?_
  exact Finset.prod_le_prod fun j hj => ENNReal.rpow_le_rpow (pr j hj) h3

end Pairs

/-! ### The probability torus -/

/-- On the circle, the `L²` norm is at most the `L⁴` norm, so `prog_two` also gives the fast estimate with the exponents
`(p_*,4,4,4)` or `(4,4,4,4)` of the last step. -/
theorem circle_norm_mono {φ : AddCircle (1 : ℝ) → ℝ≥0∞} (hφ : Measurable φ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∫⁻ x, φ x ^ p) ^ (1 / p) ≤ (∫⁻ x, φ x ^ q) ^ (1 / q) := by
  haveI : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le hp hpq (volume : Measure (AddCircle (1 : ℝ)))
    hφ.aestronglyMeasurable
  exact h

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (p. 54): replacing the kernel by a sampled value

* `ker_lip` — the kernel of an interval of length `r` varies by at most `6 D δ / r` when both variables move by at most `δ`:
  "the difference of the kernels is `O(δ/r_s)`";
* `dil_real` — integer dilations on `ℝ`, so that the absolute progression estimates apply on the line;
* **`replace_err`** — if the difference is at most `κ` and is supported where the four coordinates lie in `J`, then
  `∫∫ |difference| ∏ |z_j(x + jt)| ≤ κ ∏ (∫_J |z_j|²)^{1/2}`;
* `prog_integrable` — the four-fold product of square-integrable inputs is integrable on the plane;
* **`cell_int`** — `∫∫ Ψ((x - δn₀)/δ, (x + t - δn₁)/δ) = δ² ∫∫ Ψ`, for every function `Ψ`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open VonNeumann (Admissible)
open scoped ENNReal

noncomputable section

/-! ### The kernel -/

/-- **The variation of an admissible kernel.** -/
theorem ker_lip {a r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) {w : ℝ → ℝ → ℂ} (hw : Admissible a r D w) {δ x x' t t' : ℝ}
    (hx : |x - x'| ≤ δ) (ht : |t - t'| ≤ δ) : ‖w x t - w x' t'‖ ≤ 6 * D * (δ / r) := by
  have h := Separate.adm_lip (Detect.nW_adm hr hw) ((x - a) / r) ((x' - a) / r) (t / r) (t' / r)
  have e : ∀ x t : ℝ, w (a + r * ((x - a) / r)) (r * (t / r)) = w x t := by
    intro x t
    rw [mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne', add_sub_cancel]
  have h' : ‖w (a + r * ((x - a) / r)) (r * (t / r)) - w (a + r * ((x' - a) / r)) (r * (t' / r))‖ ≤
      2 * D * |(x - a) / r - (x' - a) / r| + 3 * D * |t / r - t' / r| := h
  rw [e, e] at h'
  have e1 : (x - a) / r - (x' - a) / r = (x - x') / r := by ring
  have e2 : t / r - t' / r = (t - t') / r := by ring
  have b1 : |(x - x') / r| ≤ δ / r := by
    rw [abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right hx hr.le
  have b2 : |(t - t') / r| ≤ δ / r := by
    rw [abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right ht hr.le
  rw [e1, e2] at h'
  have hδ : 0 ≤ δ / r := (abs_nonneg _).trans b1
  have c1 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 2 * D)
  have c2 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 3 * D)
  have c3 : 0 ≤ D * (δ / r) := mul_nonneg hD hδ
  linarith

/-! ### The line -/

theorem dil_real : Dil (volume : Measure ℝ) where
  meas k := by
    have e : (fun t : ℝ => k • t) = fun t => (k : ℝ) * t := funext fun t => zsmul_eq_mul t k
    rw [e]
    exact measurable_const_mul (k : ℝ)
  le k hk ψ hψ := by
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    have e : ∫⁻ t, ψ (k • t) = ∫⁻ t, ψ ((k : ℝ) * t) := lintegral_congr fun t => by rw [zsmul_eq_mul]
    rw [e, LocalForm.lintegral_comp_mul_real hk' hψ]
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h2 : ENNReal.ofReal |(k : ℝ)⁻¹| ≤ 1 := by
      rw [abs_inv]
      exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ h1)
    calc ENNReal.ofReal |(k : ℝ)⁻¹| * ∫⁻ s, ψ s ≤ 1 * ∫⁻ s, ψ s := mul_le_mul_left h2 _
      _ = ∫⁻ s, ψ s := one_mul _

/-- The coordinate `x + jt`. -/
def yj (j : Fin 4) (p : ℝ × ℝ) : ℝ := p.1 + (sl j : ℝ) * p.2

theorem yj_meas (j : Fin 4) : Measurable (yj j) :=
  measurable_fst.add (measurable_const.mul measurable_snd)

/-- The absolute progression estimate on the plane, with the exponents `2,2,2,2`. -/
theorem plane_two {P : Fin 4 → ℝ → ℝ≥0∞} (hP : ∀ j, Measurable (P j)) :
    ∫⁻ p : ℝ × ℝ, ∏ j, P j (yj j p) ≤ ∏ j, (∫⁻ y, P j y ^ 2) ^ (1 / 2 : ℝ) := by
  refine le_of_eq_of_le ?_ (prog_two dil_real hP)
  unfold Lam
  rw [← lintegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    fun p : ℝ × ℝ => ∏ j, P j (p.2 + sl j • p.1)]
  refine lintegral_congr fun p => prod_congr rfl fun j _ => ?_
  show P j (p.1 + (sl j : ℝ) * p.2) = P j (p.1 + sl j • p.2)
  rw [zsmul_eq_mul]

/-- **The error of a replacement.** -/
theorem replace_err {v : ℝ × ℝ → ℝ≥0∞} {κ : ℝ≥0∞} {J : Set ℝ} (hJ : MeasurableSet J) (hv : ∀ p, v p ≤ κ)
    (hs : ∀ p, v p ≠ 0 → ∀ j, yj j p ∈ J) {P : Fin 4 → ℝ → ℝ≥0∞} (hP : ∀ j, Measurable (P j)) :
    ∫⁻ p : ℝ × ℝ, v p * ∏ j, P j (yj j p) ≤ κ * ∏ j, (∫⁻ y in J, P j y ^ 2) ^ (1 / 2 : ℝ) := by
  have mQ : ∀ j, Measurable (J.indicator (P j)) := fun j => (hP j).indicator hJ
  have mprod : Measurable fun p : ℝ × ℝ => ∏ j, J.indicator (P j) (yj j p) :=
    Finset.measurable_prod _ fun j _ => (mQ j).comp (yj_meas j)
  calc ∫⁻ p : ℝ × ℝ, v p * ∏ j, P j (yj j p) ≤ ∫⁻ p : ℝ × ℝ, κ * ∏ j, J.indicator (P j) (yj j p) := by
        refine lintegral_mono fun p => ?_
        show v p * ∏ j, P j (yj j p) ≤ κ * ∏ j, J.indicator (P j) (yj j p)
        by_cases h : v p = 0
        · rw [h, zero_mul]
          exact zero_le
        · have e : ∏ j, J.indicator (P j) (yj j p) = ∏ j, P j (yj j p) :=
            prod_congr rfl fun j _ => Set.indicator_of_mem (hs p h j) _
          rw [e]
          exact mul_le_mul_left (hv p) _
    _ = κ * ∫⁻ p : ℝ × ℝ, ∏ j, J.indicator (P j) (yj j p) := lintegral_const_mul _ mprod
    _ ≤ κ * ∏ j, (∫⁻ y, J.indicator (P j) y ^ 2) ^ (1 / 2 : ℝ) := mul_le_mul_right (plane_two mQ) _
    _ = κ * ∏ j, (∫⁻ y in J, P j y ^ 2) ^ (1 / 2 : ℝ) := by
        congr 1
        refine prod_congr rfl fun j _ => ?_
        congr 1
        rw [← lintegral_indicator hJ]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ J
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_pow two_ne_zero]

theorem enorm_prod4 (u : Fin 4 → ℂ) : ‖∏ j, u j‖ₑ = ∏ j, ‖u j‖ₑ := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four, enorm_mul, enorm_mul, enorm_mul]

theorem prog_meas {z : Fin 4 → ℝ → ℂ} (hz : ∀ j, Measurable (z j)) :
    Measurable fun p : ℝ × ℝ => ∏ j, z j (yj j p) :=
  Finset.measurable_prod _ fun j _ => (hz j).comp (yj_meas j)

/-- **The product of four square-integrable inputs is integrable on the plane.** -/
theorem prog_integrable {z : Fin 4 → ℝ → ℂ} (hz : ∀ j, Measurable (z j)) (hf : ∀ j, ∫⁻ y, ‖z j y‖ₑ ^ 2 ≠ ⊤) :
    Integrable fun p : ℝ × ℝ => ∏ j, z j (yj j p) := by
  refine ⟨(prog_meas hz).aestronglyMeasurable, ?_⟩
  show ∫⁻ p : ℝ × ℝ, ‖∏ j, z j (yj j p)‖ₑ < ⊤
  have e : ∫⁻ p : ℝ × ℝ, ‖∏ j, z j (yj j p)‖ₑ = ∫⁻ p : ℝ × ℝ, ∏ j, ‖z j (yj j p)‖ₑ :=
    lintegral_congr fun p => enorm_prod4 _
  rw [e]
  refine (plane_two (P := fun j y => ‖z j y‖ₑ) fun j => (hz j).enorm).trans_lt ?_
  exact ENNReal.prod_lt_top fun j _ => ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf j)

/-! ### Cells -/

/-- **The change of variables on one cell.** -/
theorem cell_int {δ : ℝ} (hδ : 0 < δ) (c : ℝ × ℝ) (Ψ : ℝ × ℝ → ℂ) :
    ∫ p : ℝ × ℝ, Ψ (p.1 / δ - c.1, (p.1 + p.2) / δ - c.2) = ((δ ^ 2 : ℝ) : ℂ) * ∫ p, Ψ p := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℂ, g = fun q => Ψ (δ⁻¹ • q - c) := ⟨_, rfl⟩
  have h1 : ∫ p : ℝ × ℝ, g (p.1, p.1 + p.2) = ∫ q, g q :=
    (measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding g
  have h2 : ∫ q : ℝ × ℝ, g q = |((δ⁻¹) ^ Module.finrank ℝ (ℝ × ℝ))⁻¹| • ∫ q, Ψ (q - c) := by
    rw [hg]
    exact Measure.integral_comp_smul volume (fun q => Ψ (q - c)) δ⁻¹
  have h3 : ∫ q, Ψ (q - c) = ∫ q, Ψ q := integral_sub_right_eq_self Ψ c
  have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have e : ∀ p : ℝ × ℝ, Ψ (p.1 / δ - c.1, (p.1 + p.2) / δ - c.2) = g (p.1, p.1 + p.2) := by
    intro p
    rw [hg]
    show Ψ (p.1 / δ - c.1, (p.1 + p.2) / δ - c.2) = Ψ (δ⁻¹ * p.1 - c.1, δ⁻¹ * (p.1 + p.2) - c.2)
    rw [div_eq_inv_mul, div_eq_inv_mul]
  rw [integral_congr_ae (ae_of_all _ e), h1, h2, h3, hd, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg δ),
    Complex.real_smul]

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (p. 55): the quadratic randomization on the fast torus

The torus of the manuscript has length `T₀`; here it is rescaled to the circle `ℝ/ℤ`, and the randomization parameter
`γ ∈ ℝ/3ℤ` is written `γ = 3g` with `g ∈ ℝ/ℤ`. The phase `e(γ m²/c_j)`, `c = (-1,3,-3,1)`, becomes `e(κ_j m² g)` with the
integers `κ = (-3,1,-1,3)` (`kap`).

* `tp s f` — the trigonometric polynomial with frequencies in `s` and coefficients `f`; `evo κ g f` — the coefficients after
  the unitary map `U_g`;
* `parseval` — the `L²` norm, and `evo_mass`: it is unchanged by `U_g`;
* **`evo_prog`** — "the fast progression integral is unchanged when all four factors are replaced by `U_{j,γ} F_j`";
* **`evo_fourth`** — `E_g ∫ |U_g F|⁴ ≤ 2 ‖F‖₂⁴`;
* **`tp_dense`** — trigonometric polynomials are dense in `L²`, for the passage to limits.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory AddCircle
open scoped ENNReal ComplexConjugate

noncomputable section

/-- The circle `ℝ/ℤ`. -/
abbrev Cir := AddCircle (1 : ℝ)

instance cir_prob : IsProbabilityMeasure (volume : Measure Cir) :=
  ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩

/-! ### Characters -/

/-- The character `x ↦ e(m x)`. -/
def ch (m : ℤ) (x : Cir) : ℂ := fourier m x

theorem ch_cont (m : ℤ) : Continuous (ch m) := (fourier m).continuous

theorem ch_zero (x : Cir) : ch 0 x = 1 := fourier_zero

theorem ch_idx (m n : ℤ) (x : Cir) : ch (m + n) x = ch m x * ch n x := fourier_add

theorem ch_conj (m : ℤ) (x : Cir) : conj (ch m x) = ch (-m) x := fourier_neg.symm

theorem ch_norm (m : ℤ) (x : Cir) : ‖ch m x‖ = 1 := Circle.norm_coe _

theorem ch_slot (m k : ℤ) (x t : Cir) : ch m (x + k • t) = ch m x * ch (m * k) t := by
  show ((toCircle (m • (x + k • t)) : Circle) : ℂ) = (toCircle (m • x) : Circle) * (toCircle ((m * k) • t) : Circle)
  rw [smul_add, smul_smul, toCircle_add, Circle.coe_mul]

theorem cint {f : Cir → ℂ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem ch_int (m : ℤ) : ∫ x, ch m x = if m = 0 then 1 else 0 := by
  by_cases h : m = 0
  · rw [if_pos h, h]
    have e : (fun x : Cir => ch 0 x) = fun _ => (1 : ℂ) := funext ch_zero
    rw [e, integral_const, probReal_univ, one_smul]
  · rw [if_neg h]
    exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index h one_pos)

theorem sum_int {ι : Type*} (S : Finset ι) (A : ι → ℂ) (k : ι → ℤ) :
    ∫ x, ∑ i ∈ S, A i * ch (k i) x = ∑ i ∈ S, if k i = 0 then A i else 0 := by
  rw [integral_finsetSum (f := fun i x => A i * ch (k i) x) S fun i _ => cint (continuous_const.mul (ch_cont (k i)))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, ch_int, mul_ite, mul_one, mul_zero]

theorem sum_int_two {ι : Type*} (S : Finset ι) (A : ι → ℂ) (p k : ι → ℤ) :
    ∫ t, ∫ x, ∑ i ∈ S, A i * (ch (p i) t * ch (k i) x) = ∑ i ∈ S, if k i = 0 ∧ p i = 0 then A i else 0 := by
  have h1 : ∀ t : Cir, ∫ x, ∑ i ∈ S, A i * (ch (p i) t * ch (k i) x) =
      ∑ i ∈ S, (if k i = 0 then A i else 0) * ch (p i) t := by
    intro t
    have e : (fun x : Cir => ∑ i ∈ S, A i * (ch (p i) t * ch (k i) x)) =
        fun x => ∑ i ∈ S, (A i * ch (p i) t) * ch (k i) x :=
      funext fun x => sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [e, sum_int S (fun i => A i * ch (p i) t) k]
    refine sum_congr rfl fun i _ => ?_
    rw [ite_mul, zero_mul]
  have e2 : (fun t : Cir => ∫ x, ∑ i ∈ S, A i * (ch (p i) t * ch (k i) x)) =
      fun t => ∑ i ∈ S, (if k i = 0 then A i else 0) * ch (p i) t := funext h1
  rw [e2, sum_int S (fun i => if k i = 0 then A i else 0) p]
  refine sum_congr rfl fun i _ => ?_
  by_cases hk : k i = 0
  · by_cases hp : p i = 0
    · rw [if_pos hp, if_pos hk, if_pos ⟨hk, hp⟩]
    · rw [if_neg hp, if_neg fun h => hp h.2]
  · rw [if_neg fun h : k i = 0 ∧ p i = 0 => hk h.1, if_neg hk, ite_self]

/-! ### Trigonometric polynomials -/

def tp (s : Finset ℤ) (f : ℤ → ℂ) (x : Cir) : ℂ := ∑ m ∈ s, f m * ch m x

/-- The coefficients of `U_g F`. -/
def evo (κ : ℤ) (g : Cir) (f : ℤ → ℂ) (m : ℤ) : ℂ := ch (κ * m ^ 2) g * f m

theorem tp_cont (s : Finset ℤ) (f : ℤ → ℂ) : Continuous (tp s f) :=
  continuous_finsetSum s fun m _ => continuous_const.mul (ch_cont m)

/-- `U_g F(x)` is jointly continuous in `g` and `x`. -/
theorem evo_cont (s : Finset ℤ) (κ : ℤ) (f : ℤ → ℂ) : Continuous fun p : Cir × Cir => tp s (evo κ p.1 f) p.2 :=
  continuous_finsetSum s fun m _ =>
    (((ch_cont (κ * m ^ 2)).comp continuous_fst).mul continuous_const).mul ((ch_cont m).comp continuous_snd)

theorem evo_norm (κ : ℤ) (g : Cir) (f : ℤ → ℂ) (m : ℤ) : ‖evo κ g f m‖ = ‖f m‖ := by
  unfold evo
  rw [norm_mul, ch_norm, one_mul]

theorem tp_sub (s : Finset ℤ) (f f' : ℤ → ℂ) (x : Cir) : tp s (fun m => f m - f' m) x = tp s f x - tp s f' x := by
  unfold tp
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun m _ => sub_mul _ _ _

theorem prod_two {α β : Type*} (s : Finset α) (t : Finset β) (u : α → ℂ) (v : β → ℂ) :
    (∑ a ∈ s, u a) * ∑ b ∈ t, v b = ∑ p ∈ s ×ˢ t, u p.1 * v p.2 := by
  rw [sum_mul_sum, sum_product]

theorem prod_four {α : Type*} (s₀ s₁ s₂ s₃ : Finset α) (u₀ u₁ u₂ u₃ : α → ℂ) :
    (∑ a ∈ s₀, u₀ a) * (∑ a ∈ s₁, u₁ a) * (∑ a ∈ s₂, u₂ a) * (∑ a ∈ s₃, u₃ a) =
      ∑ p ∈ s₀ ×ˢ s₁ ×ˢ s₂ ×ˢ s₃, u₀ p.1 * u₁ p.2.1 * u₂ p.2.2.1 * u₃ p.2.2.2 := by
  have h1 := prod_two s₂ s₃ u₂ u₃
  have h2 := prod_two s₁ (s₂ ×ˢ s₃) u₁ fun q => u₂ q.1 * u₃ q.2
  have h3 := prod_two s₀ (s₁ ×ˢ s₂ ×ˢ s₃) u₀ fun q => u₁ q.1 * (u₂ q.2.1 * u₃ q.2.2)
  calc (∑ a ∈ s₀, u₀ a) * (∑ a ∈ s₁, u₁ a) * (∑ a ∈ s₂, u₂ a) * (∑ a ∈ s₃, u₃ a)
      = (∑ a ∈ s₀, u₀ a) * ((∑ a ∈ s₁, u₁ a) * ((∑ a ∈ s₂, u₂ a) * (∑ a ∈ s₃, u₃ a))) := by ring
    _ = (∑ a ∈ s₀, u₀ a) * ((∑ a ∈ s₁, u₁ a) * ∑ q ∈ s₂ ×ˢ s₃, u₂ q.1 * u₃ q.2) := by rw [h1]
    _ = (∑ a ∈ s₀, u₀ a) * ∑ q ∈ s₁ ×ˢ s₂ ×ˢ s₃, u₁ q.1 * (u₂ q.2.1 * u₃ q.2.2) := congrArg _ h2
    _ = ∑ p ∈ s₀ ×ˢ s₁ ×ˢ s₂ ×ˢ s₃, u₀ p.1 * (u₁ p.2.1 * (u₂ p.2.2.1 * u₃ p.2.2.2)) := h3
    _ = _ := sum_congr rfl fun p _ => by ring

theorem tp_conj (s : Finset ℤ) (f : ℤ → ℂ) (x : Cir) : conj (tp s f x) = ∑ m ∈ s, conj (f m) * ch (-m) x := by
  unfold tp
  rw [map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [map_mul, ch_conj]

/-! ### The `L²` norm -/

/-- **Parseval's identity** for trigonometric polynomials. -/
theorem parseval (s : Finset ℤ) (f : ℤ → ℂ) : ∫ x, ‖tp s f x‖ ^ 2 = ∑ m ∈ s, ‖f m‖ ^ 2 := by
  have e : ∀ x : Cir, ((‖tp s f x‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ s ×ˢ s, (f p.1 * conj (f p.2)) * ch (p.1 + -p.2) x := by
    intro x
    have h1 : ((‖tp s f x‖ ^ 2 : ℝ) : ℂ) = tp s f x * conj (tp s f x) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have h2 := prod_two s s (fun m => f m * ch m x) fun m => conj (f m) * ch (-m) x
    rw [h1, tp_conj]
    refine h2.trans (sum_congr rfl fun p _ => ?_)
    rw [ch_idx]
    ring
  have h : ((∫ x, ‖tp s f x‖ ^ 2 : ℝ) : ℂ) = ((∑ m ∈ s, ‖f m‖ ^ 2 : ℝ) : ℂ) := by
    calc ((∫ x, ‖tp s f x‖ ^ 2 : ℝ) : ℂ) = ∫ x, ((‖tp s f x‖ ^ 2 : ℝ) : ℂ) := integral_complex_ofReal.symm
      _ = ∫ x, ∑ p ∈ s ×ˢ s, (f p.1 * conj (f p.2)) * ch (p.1 + -p.2) x := integral_congr_ae (ae_of_all _ e)
      _ = ∑ p ∈ s ×ˢ s, if p.1 + -p.2 = 0 then f p.1 * conj (f p.2) else 0 :=
          sum_int (s ×ˢ s) (fun p => f p.1 * conj (f p.2)) fun p => p.1 + -p.2
      _ = ∑ a ∈ s, ∑ b ∈ s, if a + -b = 0 then f a * conj (f b) else 0 := sum_product _ _ _
      _ = ∑ a ∈ s, ((‖f a‖ ^ 2 : ℝ) : ℂ) := by
          refine sum_congr rfl fun a ha => ?_
          rw [sum_eq_single a, if_pos (add_neg_cancel a), Complex.mul_conj', Complex.ofReal_pow]
          · intro b _ hb
            rw [if_neg]
            intro h0
            exact hb (by omega)
          · exact fun h0 => absurd ha h0
      _ = ((∑ m ∈ s, ‖f m‖ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
  exact Complex.ofReal_injective h

/-- **The maps `U_g` are unitary.** -/
theorem evo_mass (s : Finset ℤ) (κ : ℤ) (g : Cir) (f : ℤ → ℂ) :
    ∫ x, ‖tp s (evo κ g f) x‖ ^ 2 = ∫ x, ‖tp s f x‖ ^ 2 := by
  rw [parseval, parseval]
  exact sum_congr rfl fun m _ => by rw [evo_norm]

/-! ### The progression integral -/

/-- `κ_j = 3/c_j` for `c = (-1, 3, -3, 1)`. -/
def kap : Fin 4 → ℤ := ![-3, 1, -1, 3]

/-- The two resonance conditions force `∑ κ_j m_j² = 0`. -/
theorem kap_res {a b c d : ℤ} (h0 : a + b + c + d = 0) (h1 : a * sl 0 + b * sl 1 + c * sl 2 + d * sl 3 = 0) :
    kap 0 * a ^ 2 + kap 1 * b ^ 2 + kap 2 * c ^ 2 + kap 3 * d ^ 2 = 0 := by
  have h2 : a * 0 + b * 1 + c * 2 + d * 3 = 0 := h1
  show -3 * a ^ 2 + 1 * b ^ 2 + -1 * c ^ 2 + 3 * d ^ 2 = 0
  have ea : a = c + 2 * d := by omega
  have eb : b = -2 * c - 3 * d := by omega
  rw [ea, eb]
  ring

theorem prog_expand (s : Fin 4 → Finset ℤ) (f : Fin 4 → ℤ → ℂ) (x t : Cir) :
    ∏ j, tp (s j) (f j) (x + sl j • t) =
      ∑ p ∈ s 0 ×ˢ s 1 ×ˢ s 2 ×ˢ s 3, (f 0 p.1 * f 1 p.2.1 * f 2 p.2.2.1 * f 3 p.2.2.2) *
        (ch (p.1 * sl 0 + p.2.1 * sl 1 + p.2.2.1 * sl 2 + p.2.2.2 * sl 3) t *
          ch (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) x) := by
  rw [Fin.prod_univ_four]
  refine (prod_four (s 0) (s 1) (s 2) (s 3) (fun m => f 0 m * ch m (x + sl 0 • t)) (fun m => f 1 m * ch m (x + sl 1 • t))
    (fun m => f 2 m * ch m (x + sl 2 • t)) fun m => f 3 m * ch m (x + sl 3 • t)).trans (sum_congr rfl fun p _ => ?_)
  simp only [ch_slot, ch_idx]
  ring

theorem prog_int (s : Fin 4 → Finset ℤ) (f : Fin 4 → ℤ → ℂ) :
    ∫ t, ∫ x, ∏ j, tp (s j) (f j) (x + sl j • t) =
      ∑ p ∈ s 0 ×ˢ s 1 ×ˢ s 2 ×ˢ s 3, if p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 ∧
        p.1 * sl 0 + p.2.1 * sl 1 + p.2.2.1 * sl 2 + p.2.2.2 * sl 3 = 0 then
          f 0 p.1 * f 1 p.2.1 * f 2 p.2.2.1 * f 3 p.2.2.2 else 0 := by
  simp only [prog_expand]
  exact sum_int_two (s 0 ×ˢ s 1 ×ˢ s 2 ×ˢ s 3) (fun p => f 0 p.1 * f 1 p.2.1 * f 2 p.2.2.1 * f 3 p.2.2.2)
    (fun p => p.1 * sl 0 + p.2.1 * sl 1 + p.2.2.1 * sl 2 + p.2.2.2 * sl 3)
    fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2

/-- **The fast progression integral is unchanged** when the four factors are replaced by `U_{j,g} F_j`, for every `g`. -/
theorem evo_prog (s : Fin 4 → Finset ℤ) (f : Fin 4 → ℤ → ℂ) (g : Cir) :
    ∫ t, ∫ x, ∏ j, tp (s j) (evo (kap j) g (f j)) (x + sl j • t) = ∫ t, ∫ x, ∏ j, tp (s j) (f j) (x + sl j • t) := by
  rw [prog_int s fun j => evo (kap j) g (f j), prog_int s f]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0 ∧
      p.1 * sl 0 + p.2.1 * sl 1 + p.2.2.1 * sl 2 + p.2.2.2 * sl 3 = 0
  · rw [if_pos h, if_pos h]
    have h1 : ch (kap 0 * p.1 ^ 2) g * ch (kap 1 * p.2.1 ^ 2) g * ch (kap 2 * p.2.2.1 ^ 2) g *
        ch (kap 3 * p.2.2.2 ^ 2) g = 1 := by
      rw [← ch_idx, ← ch_idx, ← ch_idx, kap_res h.1 h.2, ch_zero]
    unfold evo
    calc ch (kap 0 * p.1 ^ 2) g * f 0 p.1 * (ch (kap 1 * p.2.1 ^ 2) g * f 1 p.2.1) *
          (ch (kap 2 * p.2.2.1 ^ 2) g * f 2 p.2.2.1) * (ch (kap 3 * p.2.2.2 ^ 2) g * f 3 p.2.2.2)
        = (ch (kap 0 * p.1 ^ 2) g * ch (kap 1 * p.2.1 ^ 2) g * ch (kap 2 * p.2.2.1 ^ 2) g *
            ch (kap 3 * p.2.2.2 ^ 2) g) * (f 0 p.1 * f 1 p.2.1 * f 2 p.2.2.1 * f 3 p.2.2.2) := by ring
      _ = f 0 p.1 * f 1 p.2.1 * f 2 p.2.2.1 * f 3 p.2.2.2 := by rw [h1, one_mul]
  · rw [if_neg h, if_neg h]

/-! ### The fourth moment -/

theorem four_expand (s : Finset ℤ) (κ : ℤ) (f : ℤ → ℂ) (g x : Cir) :
    ((‖tp s (evo κ g f) x‖ ^ 4 : ℝ) : ℂ) =
      ∑ p ∈ s ×ˢ s ×ˢ s ×ˢ s, (f p.1 * f p.2.1 * conj (f p.2.2.1) * conj (f p.2.2.2)) *
        (ch (κ * p.1 ^ 2 + κ * p.2.1 ^ 2 + -(κ * p.2.2.1 ^ 2) + -(κ * p.2.2.2 ^ 2)) g *
          ch (p.1 + p.2.1 + -p.2.2.1 + -p.2.2.2) x) := by
  obtain ⟨z, hz⟩ : ∃ z, z = tp s (evo κ g f) x := ⟨_, rfl⟩
  have h1 : ((‖z‖ ^ 4 : ℝ) : ℂ) = z * z * conj z * conj z := by
    have h2 : z * conj z = ((‖z‖ : ℝ) : ℂ) ^ 2 := Complex.mul_conj' z
    calc ((‖z‖ ^ 4 : ℝ) : ℂ) = (((‖z‖ : ℝ) : ℂ) ^ 2) ^ 2 := by
          rw [Complex.ofReal_pow]
          ring
      _ = (z * conj z) ^ 2 := by rw [h2]
      _ = z * z * conj z * conj z := by ring
  have h3 : conj z = ∑ m ∈ s, conj (evo κ g f m) * ch (-m) x := by rw [hz, tp_conj]
  have h4 : z = ∑ m ∈ s, evo κ g f m * ch m x := hz
  have h5 := prod_four s s s s (fun m => evo κ g f m * ch m x) (fun m => evo κ g f m * ch m x)
    (fun m => conj (evo κ g f m) * ch (-m) x) fun m => conj (evo κ g f m) * ch (-m) x
  have h6 : z * z * conj z * conj z = ∑ p ∈ s ×ˢ s ×ˢ s ×ˢ s, evo κ g f p.1 * ch p.1 x * (evo κ g f p.2.1 * ch p.2.1 x) *
      (conj (evo κ g f p.2.2.1) * ch (-p.2.2.1) x) * (conj (evo κ g f p.2.2.2) * ch (-p.2.2.2) x) := by
    calc z * z * conj z * conj z = (∑ m ∈ s, evo κ g f m * ch m x) * (∑ m ∈ s, evo κ g f m * ch m x) *
          (∑ m ∈ s, conj (evo κ g f m) * ch (-m) x) * (∑ m ∈ s, conj (evo κ g f m) * ch (-m) x) := by rw [← h4, ← h3]
      _ = _ := h5
  rw [← hz, h1, h6]
  refine sum_congr rfl fun p _ => ?_
  unfold evo
  simp only [map_mul, ch_conj, ch_idx]
  ring

/-- **The fourth moment**: `E_g ∫ |U_g F|⁴ ≤ 2 (∑ |f_m|²)²`, with no dependence on the number of frequencies. -/
theorem evo_fourth (s : Finset ℤ) {κ : ℤ} (hκ : κ ≠ 0) (f : ℤ → ℂ) :
    ∫ g, ∫ x, ‖tp s (evo κ g f) x‖ ^ 4 ≤ 2 * (∑ m ∈ s, ‖f m‖ ^ 2) ^ 2 := by
  have h : ((∫ g, ∫ x, ‖tp s (evo κ g f) x‖ ^ 4 : ℝ) : ℂ) =
      ∑ p ∈ s ×ˢ s ×ˢ s ×ˢ s, if p.1 + p.2.1 + -p.2.2.1 + -p.2.2.2 = 0 ∧
        κ * p.1 ^ 2 + κ * p.2.1 ^ 2 + -(κ * p.2.2.1 ^ 2) + -(κ * p.2.2.2 ^ 2) = 0 then
          f p.1 * f p.2.1 * conj (f p.2.2.1) * conj (f p.2.2.2) else 0 := by
    have e : ∀ g : Cir, ((∫ x, ‖tp s (evo κ g f) x‖ ^ 4 : ℝ) : ℂ) =
        ∫ x, ∑ p ∈ s ×ˢ s ×ˢ s ×ˢ s, (f p.1 * f p.2.1 * conj (f p.2.2.1) * conj (f p.2.2.2)) *
          (ch (κ * p.1 ^ 2 + κ * p.2.1 ^ 2 + -(κ * p.2.2.1 ^ 2) + -(κ * p.2.2.2 ^ 2)) g *
            ch (p.1 + p.2.1 + -p.2.2.1 + -p.2.2.2) x) := fun g =>
      (integral_complex_ofReal (f := fun x => ‖tp s (evo κ g f) x‖ ^ 4)).symm.trans
        (integral_congr_ae (ae_of_all _ fun x => four_expand s κ f g x))
    refine (integral_complex_ofReal (f := fun g => ∫ x, ‖tp s (evo κ g f) x‖ ^ 4)).symm.trans
      ((integral_congr_ae (ae_of_all _ e)).trans ?_)
    exact sum_int_two (s ×ˢ s ×ˢ s ×ˢ s) (fun p => f p.1 * f p.2.1 * conj (f p.2.2.1) * conj (f p.2.2.2))
      (fun p => κ * p.1 ^ 2 + κ * p.2.1 ^ 2 + -(κ * p.2.2.1 ^ 2) + -(κ * p.2.2.2 ^ 2))
      fun p => p.1 + p.2.1 + -p.2.2.1 + -p.2.2.2
  have hr := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at hr
  rw [hr]
  refine le_of_eq_of_le ?_ (complex_fourth_mass s f)
  rw [sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  show (if a + b + -c + -d = 0 ∧ κ * a ^ 2 + κ * b ^ 2 + -(κ * c ^ 2) + -(κ * d ^ 2) = 0 then
      f a * f b * conj (f c) * conj (f d) else 0).re = if fourthMomentResonant a b c d then (f a * f b * star (f c * f d)).re else 0
  have hiff : (a + b + -c + -d = 0 ∧ κ * a ^ 2 + κ * b ^ 2 + -(κ * c ^ 2) + -(κ * d ^ 2) = 0) ↔ fourthMomentResonant a b c d := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      have h3 : κ * (a ^ 2 + b ^ 2 - (c ^ 2 + d ^ 2)) = 0 := by
        rw [← h2]
        ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hκ)
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      have h3 : κ * a ^ 2 + κ * b ^ 2 + -(κ * c ^ 2) + -(κ * d ^ 2) = κ * ((a ^ 2 + b ^ 2) - (c ^ 2 + d ^ 2)) := by ring
      rw [h3, h2, sub_self, mul_zero]
  by_cases hv : fourthMomentResonant a b c d
  · rw [if_pos (hiff.2 hv), if_pos hv]
    congr 1
    have h4 : star (f c * f d) = conj (f c) * conj (f d) := map_mul (starRingEnd ℂ) (f c) (f d)
    rw [h4]
    ring
  · rw [if_neg fun hh => hv (hiff.1 hh), if_neg hv, Complex.zero_re]

theorem kap_ne : ∀ j : Fin 4, kap j ≠ 0 := by
  decide

/-! ### Density -/

theorem vol_haar : (volume : Measure Cir) = haarAddCircle := by
  rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- **Trigonometric polynomials are dense in `L²`.** -/
theorem tp_dense {F : Cir → ℂ} (hF : MemLp F 2 (volume : Measure Cir)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s f, eLpNorm (fun x => F x - tp s f x) 2 (volume : Measure Cir) < ε := by
  rw [vol_haar] at hF ⊢
  have hlim : Filter.Tendsto (fun s : Finset ℤ => ∑ i ∈ s, fourierCoeff (hF.toLp F) i • fourierLp 2 i)
      (SummationFilter.unconditional ℤ).filter (nhds (hF.toLp F)) := hasSum_fourier_series_L2 (hF.toLp F)
  obtain ⟨s, hs⟩ := (hlim.eventually (Metric.eball_mem_nhds (hF.toLp F) hε)).exists
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = fourierCoeff (hF.toLp F) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : C(Cir, ℂ), G = ∑ i ∈ s, c i • fourier i := ⟨_, rfl⟩
  have eG : ∀ x, G x = tp s c x := by
    intro x
    rw [hG, ContinuousMap.sum_apply]
    rfl
  have eL : ∑ i ∈ s, c i • fourierLp 2 i = ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ G := by
    rw [hG, map_sum]
    exact sum_congr rfl fun i _ => (map_smul _ _ _).symm
  refine ⟨s, c, ?_⟩
  have hs' : edist (∑ i ∈ s, c i • fourierLp 2 i) (hF.toLp F) < ε := by
    rw [hc]
    exact hs
  rw [eL, edist_comm, edist_eq_enorm_sub, Lp.enorm_def] at hs'
  refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hs'
  filter_upwards [Lp.coeFn_sub (hF.toLp F) (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ G), hF.coeFn_toLp,
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) haarAddCircle G] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, eG]

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (p. 54): the slow lattice and the fast torus

With `y₀ = δ(n₀ + u)`, `y₁ = δ(n₁ + v)` the other coordinates are `y_j = δ(n_j + w_j)`, `n_j = n₀ + j(n₁ - n₀)` (`nn`) and
`w_j = u + j(v - u)`. The torus has length `T₀ = 16`; it is rescaled to `ℝ/ℤ`, so that the fast variable is `w = 16 rep ω`,
where `rep ω ∈ (-1/2, 1/2]` is the representative of `ω`.

* `lft` — the functions `F_j(n, ω)` of the manuscript: in the slots `0, 1` they are cut to `0 ≤ w < 1`;
* `lift_point`, `lift_int` — "the first two factors restrict `u, v` to `[0,1)`, and the other lifts do not wrap around the
  torus";
* **`lift_cell`** — "the fast Haar progression integral then reproduces the original integral" of one lattice cell;
* **`lift_mass`** — the `L²` norm of `F_j(n, ·)` is bounded by the mass on the sampling window `win δ (-8) 16 n`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-! ### Representatives -/

/-- The representative of a point of the circle in `(-1/2, 1/2]`. -/
def rep (ω : Cir) : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) ω : ℝ)

/-- The interval of the representatives. -/
def rI : Set ℝ := Set.Ioc (-1 / 2) (-1 / 2 + 1)

theorem rep_mem (ω : Cir) : rep ω ∈ rI := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) ω).2

theorem coe_rep (ω : Cir) : ((rep ω : ℝ) : Cir) = ω := AddCircle.coe_equivIoc

theorem rep_coe {x : ℝ} (hx : x ∈ rI) : rep (x : Cir) = x := AddCircle.equivIoc_coe_of_mem hx

theorem rep_mp : MeasurePreserving rep (volume : Measure Cir) (volume.restrict rI) :=
  (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc 1)

theorem rep_emb : MeasurableEmbedding rep :=
  (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comp
    (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)).measurableEmbedding

/-! ### The functions on the torus -/

/-- `n_j = n₀ + j(n₁ - n₀)`. -/
def nn (n : ℤ × ℤ) (j : Fin 4) : ℤ := n.1 + sl j * (n.2 - n.1)

/-- `F_j(n, ω)`. -/
def lft (z : ℝ → ℂ) (δ : ℝ) (j : Fin 4) (n : ℤ) (ω : Cir) : ℂ :=
  if (sl j < 2 → 16 * rep ω ∈ Set.Ico (0 : ℝ) 1) then z (δ * (n + 16 * rep ω)) else 0

/-- The product on one cell, in the coordinates `(u, v)`. -/
def cel (z : Fin 4 → ℝ → ℂ) (δ : ℝ) (n : ℤ × ℤ) (q : ℝ × ℝ) : ℂ :=
  if q.1 ∈ Set.Ico (0 : ℝ) 1 ∧ q.2 ∈ Set.Ico (0 : ℝ) 1 then
    ∏ j, z j (δ * (nn n j + (q.1 + (sl j : ℝ) * (q.2 - q.1)))) else 0

theorem sl_bd (j : Fin 4) : (0 : ℝ) ≤ (sl j : ℝ) ∧ (sl j : ℝ) ≤ 3 := by
  have h1 : 0 ≤ sl j := Int.natCast_nonneg _
  have h2 : sl j ≤ 3 := by
    have h3 := j.isLt
    show ((j : ℕ) : ℤ) ≤ 3
    omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem sl_mul (j : Fin 4) {s d : ℝ} (hs : |s| ≤ d) : |(sl j : ℝ) * s| ≤ 3 * d := by
  rw [abs_mul, abs_of_nonneg (sl_bd j).1]
  exact mul_le_mul (sl_bd j).2 hs (abs_nonneg _) (by norm_num)

/-- **The lifts do not wrap around the torus.** -/
theorem lift_point (z : Fin 4 → ℝ → ℂ) (δ : ℝ) (n : ℤ × ℤ) (p : Cir × Cir) :
    ∏ j, lft (z j) δ j (nn n j) (p.2 + sl j • p.1) = cel z δ n (16 * rep p.2, 16 * rep (p.2 + p.1)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = rep p.2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = rep (p.2 + p.1) := ⟨_, rfl⟩
  have e0 : p.2 + sl 0 • p.1 = p.2 := by
    show p.2 + (0 : ℤ) • p.1 = p.2
    rw [zero_smul, add_zero]
  have e1 : p.2 + sl 1 • p.1 = p.2 + p.1 := by
    show p.2 + (1 : ℤ) • p.1 = p.2 + p.1
    rw [one_smul]
  rw [← ha, ← hb]
  unfold cel
  dsimp only
  by_cases h : 16 * a ∈ Set.Ico (0 : ℝ) 1 ∧ 16 * b ∈ Set.Ico (0 : ℝ) 1
  · rw [if_pos h]
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h
    refine prod_congr rfl fun j _ => ?_
    have hab : |b - a| ≤ 1 / 16 := abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨c1, c2⟩ := abs_le.1 (sl_mul j hab)
    have hmem : a + (sl j : ℝ) * (b - a) ∈ rI := ⟨by linarith, by linarith⟩
    have hp2 : p.2 = ((a : ℝ) : Cir) := by rw [ha, coe_rep]
    have hp1 : p.1 = ((b - a : ℝ) : Cir) := by
      have h1 : p.2 + p.1 = ((b : ℝ) : Cir) := by rw [hb, coe_rep]
      rw [AddCircle.coe_sub, ← h1, ← hp2, add_sub_cancel_left]
    have ept : p.2 + sl j • p.1 = ((a + (sl j : ℝ) * (b - a) : ℝ) : Cir) := by
      rw [hp2, hp1, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]
    have hrep : rep (p.2 + sl j • p.1) = a + (sl j : ℝ) * (b - a) := by rw [ept, rep_coe hmem]
    have e16 : 16 * (a + (sl j : ℝ) * (b - a)) = 16 * a + (sl j : ℝ) * (16 * b - 16 * a) := by ring
    unfold lft
    rw [if_pos, hrep, e16]
    intro hj
    rw [hrep, e16]
    have hj0 : 0 ≤ sl j := Int.natCast_nonneg _
    have hj' : sl j = 0 ∨ sl j = 1 := by omega
    rcases hj' with h0 | h0
    · rw [h0, Int.cast_zero, zero_mul, add_zero]
      exact ⟨a1, a2⟩
    · rw [h0, Int.cast_one, one_mul, add_sub_cancel]
      exact ⟨b1, b2⟩
  · rw [if_neg h]
    by_cases h0 : 16 * a ∈ Set.Ico (0 : ℝ) 1
    · refine prod_eq_zero (mem_univ (1 : Fin 4)) ?_
      unfold lft
      rw [e1, ← hb, if_neg]
      intro hh
      exact h ⟨h0, hh (by decide)⟩
    · refine prod_eq_zero (mem_univ (0 : Fin 4)) ?_
      unfold lft
      rw [e0, ← ha, if_neg]
      intro hh
      exact h0 (hh (by decide))

/-- The fast integral in the coordinates `(u, v)`. -/
theorem lift_int {Ψ : ℝ × ℝ → ℂ} (hΨ : ∀ q, ¬(q.1 ∈ Set.Ico (0 : ℝ) 1 ∧ q.2 ∈ Set.Ico (0 : ℝ) 1) → Ψ q = 0) :
    ∫ q, Ψ q = 256 * ∫ p : Cir × Cir, Ψ (16 * rep p.2, 16 * rep (p.2 + p.1)) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℂ, g = fun q => Ψ ((16 : ℝ) • q) := ⟨_, rfl⟩
  have h1 : ∫ p : Cir × Cir, g (rep p.2, rep (p.2 + p.1)) = ∫ q : Cir × Cir, g (rep q.1, rep q.2) :=
    (measurePreserving_prod_add_swap (volume : Measure Cir) (volume : Measure Cir)).integral_comp
      (MeasurableEquiv.prodComm.trans (MeasurableEquiv.shearAddRight Cir)).measurableEmbedding
      fun q : Cir × Cir => g (rep q.1, rep q.2)
  have h2 : ∫ q : Cir × Cir, g (rep q.1, rep q.2) = ∫ q, g q ∂((volume.restrict rI).prod (volume.restrict rI)) :=
    (rep_mp.prod rep_mp).integral_comp (rep_emb.prodMap rep_emb) g
  have h3 : ∫ q in rI ×ˢ rI, g q ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      ∫ q, g q ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
    rw [hg]
    refine hΨ _ fun hh => hq ?_
    have k1 : 0 ≤ 16 * q.1 ∧ 16 * q.1 < 1 := hh.1
    have k2 : 0 ≤ 16 * q.2 ∧ 16 * q.2 < 1 := hh.2
    exact ⟨⟨by linarith [k1.1], by linarith [k1.2]⟩, ⟨by linarith [k2.1], by linarith [k2.2]⟩⟩
  have h4 : ∫ q : ℝ × ℝ, g q = |((16 : ℝ) ^ Module.finrank ℝ (ℝ × ℝ))⁻¹| • ∫ q, Ψ q := by
    rw [hg]
    exact Measure.integral_comp_smul volume Ψ 16
  have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have h5 : ∫ p : Cir × Cir, Ψ (16 * rep p.2, 16 * rep (p.2 + p.1)) = |((16 : ℝ) ^ 2)⁻¹| • ∫ q, Ψ q := by
    have e : ∫ p : Cir × Cir, Ψ (16 * rep p.2, 16 * rep (p.2 + p.1)) =
        ∫ p : Cir × Cir, g (rep p.2, rep (p.2 + p.1)) := by
      subst hg
      rfl
    rw [e, h1, h2, Measure.prod_restrict, h3, ← hd]
    exact h4
  have h6 : |((16 : ℝ) ^ 2)⁻¹| = 1 / 256 := by
    rw [abs_of_nonneg (by positivity)]
    norm_num
  rw [h5, h6, Complex.real_smul, ← mul_assoc]
  have h7 : (256 : ℂ) * ((1 / 256 : ℝ) : ℂ) = 1 := by
    push_cast
    norm_num
  rw [h7, one_mul]

/-! ### One cell -/

/-- `x ∈ δ(n₀ + [0,1))` and `x + t ∈ δ(n₁ + [0,1))`. -/
def InCell (δ : ℝ) (n : ℤ × ℤ) (p : ℝ × ℝ) : Prop :=
  p.1 / δ - n.1 ∈ Set.Ico (0 : ℝ) 1 ∧ (p.1 + p.2) / δ - n.2 ∈ Set.Ico (0 : ℝ) 1

theorem cel_eq {δ : ℝ} (hδ : 0 < δ) (z : Fin 4 → ℝ → ℂ) (n : ℤ × ℤ) (p : ℝ × ℝ) :
    cel z δ n (p.1 / δ - n.1, (p.1 + p.2) / δ - n.2) = if InCell δ n p then ∏ j, z j (yj j p) else 0 := by
  unfold cel
  dsimp only
  have hc : (p.1 / δ - (n.1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (p.1 + p.2) / δ - (n.2 : ℝ) ∈ Set.Ico (0 : ℝ) 1) ↔ InCell δ n p :=
    Iff.rfl
  by_cases h : InCell δ n p
  · rw [if_pos h, if_pos (hc.2 h)]
    refine prod_congr rfl fun j _ => ?_
    congr 1
    show δ * ((nn n j : ℝ) + (p.1 / δ - n.1 + (sl j : ℝ) * ((p.1 + p.2) / δ - n.2 - (p.1 / δ - n.1)))) =
      p.1 + (sl j : ℝ) * p.2
    have k1 : δ * (p.1 / δ) = p.1 := mul_div_cancel₀ _ hδ.ne'
    have k2 : δ * ((p.1 + p.2) / δ) = p.1 + p.2 := mul_div_cancel₀ _ hδ.ne'
    unfold nn
    push_cast
    linear_combination (1 - (sl j : ℝ)) * k1 + (sl j : ℝ) * k2
  · rw [if_neg h, if_neg fun hh => h (hc.1 hh)]

/-- **The fast progression integral reproduces the original integral on one cell.** -/
theorem lift_cell {δ : ℝ} (hδ : 0 < δ) (z : Fin 4 → ℝ → ℂ) (n : ℤ × ℤ) :
    ∫ p : ℝ × ℝ, (if InCell δ n p then ∏ j, z j (yj j p) else 0) =
      ((256 * δ ^ 2 : ℝ) : ℂ) * ∫ p : Cir × Cir, ∏ j, lft (z j) δ j (nn n j) (p.2 + sl j • p.1) := by
  have h1 : ∫ p : ℝ × ℝ, (if InCell δ n p then ∏ j, z j (yj j p) else 0) =
      ∫ p : ℝ × ℝ, cel z δ n (p.1 / δ - n.1, (p.1 + p.2) / δ - n.2) :=
    integral_congr_ae (ae_of_all _ fun p => (cel_eq hδ z n p).symm)
  have h2 := cell_int hδ ((n.1 : ℝ), (n.2 : ℝ)) (cel z δ n)
  have h3 : ∫ q, cel z δ n q = 256 * ∫ p : Cir × Cir, cel z δ n (16 * rep p.2, 16 * rep (p.2 + p.1)) :=
    lift_int fun q hq => if_neg hq
  have h4 : ∫ p : Cir × Cir, ∏ j, lft (z j) δ j (nn n j) (p.2 + sl j • p.1) =
      ∫ p : Cir × Cir, cel z δ n (16 * rep p.2, 16 * rep (p.2 + p.1)) :=
    integral_congr_ae (ae_of_all _ (lift_point z δ n))
  rw [h1, h4]
  refine h2.trans ?_
  rw [h3]
  push_cast
  ring

/-! ### The masses -/

theorem lft_meas {z : ℝ → ℂ} (hz : Measurable z) (δ : ℝ) (j : Fin 4) (n : ℤ) : Measurable (lft z δ j n) := by
  have mr : Measurable rep := rep_emb.measurable
  have m16 : Measurable fun ω : Cir => 16 * rep ω := measurable_const.mul mr
  have hset : MeasurableSet {ω : Cir | sl j < 2 → 16 * rep ω ∈ Set.Ico (0 : ℝ) 1} := by
    by_cases hj : sl j < 2
    · have e : {ω : Cir | sl j < 2 → 16 * rep ω ∈ Set.Ico (0 : ℝ) 1} = (fun ω => 16 * rep ω) ⁻¹' Set.Ico (0 : ℝ) 1 :=
        Set.ext fun ω => ⟨fun h => h hj, fun h _ => h⟩
      rw [e]
      exact m16 measurableSet_Ico
    · have e : {ω : Cir | sl j < 2 → 16 * rep ω ∈ Set.Ico (0 : ℝ) 1} = Set.univ :=
        Set.ext fun ω => ⟨fun _ => Set.mem_univ _, fun _ h => absurd h hj⟩
      rw [e]
      exact MeasurableSet.univ
  exact Measurable.ite hset (hz.comp (measurable_const.mul (measurable_const.add m16))) measurable_const

/-- **The mass of `F_j(n, ·)`** is bounded by the mass on the sampling window. -/
theorem lift_mass {δ : ℝ} (hδ : 0 < δ) {z : ℝ → ℂ} (hz : Measurable z) (j : Fin 4) (n : ℤ) :
    ∫⁻ ω, ‖lft z δ j n ω‖ₑ ^ 2 ≤ ENNReal.ofReal (16 * δ)⁻¹ * ∫⁻ y in win δ (-8) 16 n, ‖z y‖ₑ ^ 2 := by
  obtain ⟨W, hW⟩ : ∃ W : Set ℝ, W = Set.Ioc (δ * (n + (-8 : ℝ))) (δ * (n + (-8 : ℝ) + (16 : ℕ))) := ⟨_, rfl⟩
  have mW : MeasurableSet W := by
    rw [hW]
    exact measurableSet_Ioc
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ≥0∞, ψ = W.indicator fun y => ‖z y‖ₑ ^ 2 := ⟨_, rfl⟩
  have mψ : Measurable ψ := by
    rw [hψ]
    exact (hz.enorm.pow_const 2).indicator mW
  have hc : (16 * δ : ℝ) ≠ 0 := (by linarith : 0 < 16 * δ).ne'
  have h1 : ∀ ω : Cir, ‖lft z δ j n ω‖ₑ ^ 2 ≤ ψ (δ * n + 16 * δ * rep ω) := by
    intro ω
    have hr1 : -1 / 2 < rep ω := (rep_mem ω).1
    have hr2 : rep ω ≤ -1 / 2 + 1 := (rep_mem ω).2
    have e : δ * n + 16 * δ * rep ω = δ * (n + 16 * rep ω) := by ring
    have hmem : δ * (n + 16 * rep ω) ∈ W := by
      rw [hW]
      push_cast
      exact ⟨mul_lt_mul_of_pos_left (by linarith) hδ, mul_le_mul_of_nonneg_left (by linarith) hδ.le⟩
    rw [e, hψ, Set.indicator_of_mem hmem]
    unfold lft
    by_cases hh : sl j < 2 → 16 * rep ω ∈ Set.Ico (0 : ℝ) 1
    · rw [if_pos hh]
    · rw [if_neg hh, enorm_zero, zero_pow two_ne_zero]
      exact zero_le
  have m2 : Measurable fun s : ℝ => ψ (δ * n + 16 * δ * s) :=
    mψ.comp (measurable_const.add (measurable_const.mul measurable_id))
  have m3 : Measurable fun s : ℝ => ψ (δ * n + s) := mψ.comp (measurable_const_add _)
  calc ∫⁻ ω, ‖lft z δ j n ω‖ₑ ^ 2 ≤ ∫⁻ ω : Cir, ψ (δ * n + 16 * δ * rep ω) := lintegral_mono h1
    _ = ∫⁻ s in rI, ψ (δ * n + 16 * δ * s) := rep_mp.lintegral_comp m2
    _ ≤ ∫⁻ s, ψ (δ * n + 16 * δ * s) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal |(16 * δ)⁻¹| * ∫⁻ s, ψ (δ * n + s) :=
        LocalForm.lintegral_comp_mul_real (g := fun s => ψ (δ * n + s)) hc m3
    _ = ENNReal.ofReal (16 * δ)⁻¹ * ∫⁻ y in win δ (-8) 16 n, ‖z y‖ₑ ^ 2 := by
        rw [abs_of_nonneg (by positivity), lintegral_add_left_eq_self ψ (δ * n), hψ, lintegral_indicator mW, hW]
        congr 1
        unfold win
        exact setLIntegral_congr Ico_ae_eq_Ioc.symm

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 54–55): the sampled form and the first replacement

`w` is the kernel of an interval `I = [a, a + r)` whose support has the margin `μ`, and `4 δ < μ`.

* `ctr` — the value of the kernel at the slow coordinates `(δn₀, δ(n₁ - n₀))`;
* `lam` — the fast progression integral of the functions `F_j(n_j, ·)`;
* `sampled_point` — the sampled form is the original one with the kernel evaluated at the slow coordinates;
* `box`, `box_spec` — a finite set of slow pairs which contains all those met by the kernel;
* **`slow_fast`** — the original form differs from `256 δ² ∑_n w(ctr n) Λ(F(n))` by at most
  `(6 D δ/r) ∏_j (∫_{core} |z_j|²)^{1/2}`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open VonNeumann (Admissible)
open scoped ENNReal Classical

noncomputable section

/-- The kernel at the slow coordinates. -/
def ctr (w : ℝ → ℝ → ℂ) (δ : ℝ) (n : ℤ × ℤ) : ℂ := w (δ * n.1) (δ * (n.2 - n.1))

/-- The fast progression integral. -/
def lam (F : Fin 4 → ℤ → Cir → ℂ) (n : ℤ × ℤ) : ℂ :=
  ∫ p : Cir × Cir, ∏ j, F j (nn n j) (p.2 + sl j • p.1)

/-- The slow pair of a point. -/
def sp (δ : ℝ) (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1 / δ⌋, ⌊(p.1 + p.2) / δ⌋)

theorem inCell_iff (δ : ℝ) (n : ℤ × ℤ) (p : ℝ × ℝ) : InCell δ n p ↔ n = sp δ p := by
  have key : ∀ (y : ℝ) (k : ℤ), y - k ∈ Set.Ico (0 : ℝ) 1 ↔ k = ⌊y⌋ := by
    intro y k
    constructor
    · intro h
      have h1 : 0 ≤ y - k := h.1
      have h2 : y - k < 1 := h.2
      exact (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
    · intro h
      obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 h.symm
      exact ⟨by linarith, by linarith⟩
  unfold InCell sp
  rw [key, key, Prod.ext_iff]

/-- The slow coordinates are close to the original ones. -/
theorem sp_near {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < 1 ∧ 0 ≤ v ∧ v < 1 ∧ p.1 = δ * (sp δ p).1 + δ * u ∧
      p.2 = δ * ((sp δ p).2 - (sp δ p).1) + δ * (v - u) := by
  obtain ⟨h1, h2⟩ := (inCell_iff δ (sp δ p) p).2 rfl
  have k1 : δ * (p.1 / δ) = p.1 := mul_div_cancel₀ _ hδ.ne'
  have k2 : δ * ((p.1 + p.2) / δ) = p.1 + p.2 := mul_div_cancel₀ _ hδ.ne'
  refine ⟨p.1 / δ - (sp δ p).1, (p.1 + p.2) / δ - (sp δ p).2, h1.1, h1.2, h2.1, h2.2, ?_, ?_⟩
  · linear_combination -k1
  · linear_combination k1 - k2

variable {a r D δ μ : ℝ} {w : ℝ → ℝ → ℂ}

/-- The support condition with the margin `μ`. -/
def Marg (a r μ : ℝ) (w : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, w x t ≠ 0 → ∀ j, a + μ ≤ yj j (x, t) ∧ yj j (x, t) ≤ a + r - μ

/-- The part of `I` where the four coordinates of both kernels lie. -/
def core (a r μ δ : ℝ) : Set ℝ := Set.Icc (a + μ - 4 * δ) (a + r - μ + 4 * δ)

theorem core_meas (a r μ δ : ℝ) : MeasurableSet (core a r μ δ) := measurableSet_Icc

/-- The kernel varies little between a point and nearby slow coordinates. -/
theorem ctr_near_of (hr : 0 < r) (hD : 0 ≤ D) (hw : Admissible a r D w) (hδ : 0 < δ) {p : ℝ × ℝ} {n : ℤ × ℤ} {u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v - u| ≤ 1) (e1 : p.1 = δ * n.1 + δ * u) (e2 : p.2 = δ * (n.2 - n.1) + δ * (v - u)) :
    ‖w p.1 p.2 - ctr w δ n‖ ≤ 6 * D * (δ / r) := by
  refine ker_lip hr hD hw ?_ ?_
  · have e : p.1 - δ * n.1 = δ * u := by linarith
    rw [e, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le hu
  · have e : p.2 - δ * (n.2 - n.1) = δ * (v - u) := by linarith
    rw [e, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le hv

/-- "This observation remains valid after the small coordinate enlargements": the four coordinates stay in
the smaller interval `core`. -/
theorem near_mem_of (hδ : 0 < δ) (hs : Marg a r μ w) {p : ℝ × ℝ} {n : ℤ × ℤ} {u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v - u| ≤ 1) (e1 : p.1 = δ * n.1 + δ * u) (e2 : p.2 = δ * (n.2 - n.1) + δ * (v - u))
    (h : w p.1 p.2 - ctr w δ n ≠ 0) (j : Fin 4) : yj j p ∈ core a r μ δ := by
  by_cases h0 : w p.1 p.2 = 0
  · have h1 : w (δ * n.1) (δ * (n.2 - n.1)) ≠ 0 := by
      intro h2
      apply h
      show w p.1 p.2 - w (δ * n.1) (δ * (n.2 - n.1)) = 0
      rw [h0, h2, sub_zero]
    obtain ⟨b1, b2⟩ := hs _ _ h1 j
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    obtain ⟨c1, c2⟩ := abs_le.1 (sl_mul j hv)
    have e : yj j p = yj j (δ * n.1, δ * (n.2 - n.1)) + δ * (u + (sl j : ℝ) * (v - u)) := by
      show p.1 + (sl j : ℝ) * p.2 = δ * n.1 + (sl j : ℝ) * (δ * (n.2 - n.1)) + δ * (u + (sl j : ℝ) * (v - u))
      linear_combination e1 + (sl j : ℝ) * e2
    have d1 : δ * (-4) ≤ δ * (u + (sl j : ℝ) * (v - u)) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have d2 : δ * (u + (sl j : ℝ) * (v - u)) ≤ δ * 4 := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨b1, b2⟩ := hs _ _ h0 j
    have b1' : a + μ ≤ yj j p := b1
    have b2' : yj j p ≤ a + r - μ := b2
    exact ⟨by linarith, by linarith⟩

/-- **The variation of the kernel on one cell.** -/
theorem ctr_near (hr : 0 < r) (hD : 0 ≤ D) (hw : Admissible a r D w) (hδ : 0 < δ) (p : ℝ × ℝ) :
    ‖w p.1 p.2 - ctr w δ (sp δ p)‖ ≤ 6 * D * (δ / r) := by
  obtain ⟨u, v, u0, u1, v0, v1, e1, e2⟩ := sp_near hδ p
  exact ctr_near_of hr hD hw hδ (abs_le.2 ⟨by linarith, u1.le⟩) (abs_le.2 ⟨by linarith, by linarith⟩) e1 e2

theorem near_mem (hδ : 0 < δ) (hs : Marg a r μ w) {p : ℝ × ℝ}
    (h : w p.1 p.2 - ctr w δ (sp δ p) ≠ 0) (j : Fin 4) : yj j p ∈ core a r μ δ := by
  obtain ⟨u, v, u0, u1, v0, v1, e1, e2⟩ := sp_near hδ p
  exact near_mem_of hδ hs (abs_le.2 ⟨by linarith, u1.le⟩) (abs_le.2 ⟨by linarith, by linarith⟩) e1 e2 h j

/-! ### The finite set of slow pairs -/

/-- The slow pairs which can occur. -/
def box (a r δ : ℝ) : Finset (ℤ × ℤ) := Finset.Icc ⌊a / δ⌋ ⌈(a + r) / δ⌉ ×ˢ Finset.Icc ⌊a / δ⌋ ⌈(a + r) / δ⌉

theorem box_spec (hδ : 0 < δ) (hμ : 4 * δ < μ) (hs : Marg a r μ w) {n : ℤ × ℤ} (hn : n ∉ box a r δ) : ctr w δ n = 0 := by
  by_contra h
  apply hn
  have h0 := hs _ _ h 0
  have h1 := hs _ _ h 1
  have e0 : yj 0 (δ * (n.1 : ℝ), δ * ((n.2 : ℝ) - n.1)) = δ * n.1 := by
    show δ * (n.1 : ℝ) + ((0 : ℤ) : ℝ) * (δ * ((n.2 : ℝ) - n.1)) = δ * n.1
    rw [Int.cast_zero, zero_mul, add_zero]
  have e1 : yj 1 (δ * (n.1 : ℝ), δ * ((n.2 : ℝ) - n.1)) = δ * n.2 := by
    show δ * (n.1 : ℝ) + ((1 : ℤ) : ℝ) * (δ * ((n.2 : ℝ) - n.1)) = δ * n.2
    rw [Int.cast_one]
    ring
  rw [e0] at h0
  rw [e1] at h1
  have key : ∀ k : ℤ, a + μ ≤ δ * k ∧ δ * k ≤ a + r - μ → k ∈ Finset.Icc ⌊a / δ⌋ ⌈(a + r) / δ⌉ := by
    rintro k ⟨k1, k2⟩
    have l1 : a / δ ≤ k := by
      rw [div_le_iff₀ hδ, mul_comm]
      linarith
    have l2 : (k : ℝ) ≤ (a + r) / δ := by
      rw [le_div_iff₀ hδ, mul_comm]
      linarith
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast (Int.floor_le (a / δ)).trans l1, by exact_mod_cast l2.trans (Int.le_ceil ((a + r) / δ))⟩
  exact Finset.mem_product.2 ⟨key _ h0, key _ h1⟩

/-! ### The replacement -/

/-- **The sampled form pointwise.** -/
theorem sampled_point (hδ : 0 < δ) (hμ : 4 * δ < μ) (hs : Marg a r μ w) (z : Fin 4 → ℝ → ℂ) (p : ℝ × ℝ) :
    ∑ n ∈ box a r δ, ctr w δ n * (if InCell δ n p then ∏ j, z j (yj j p) else 0) =
      ctr w δ (sp δ p) * ∏ j, z j (yj j p) := by
  rw [sum_eq_single (sp δ p)]
  · rw [if_pos ((inCell_iff δ (sp δ p) p).2 rfl)]
  · intro n _ hn
    rw [if_neg fun h => hn ((inCell_iff δ n p).1 h), mul_zero]
  · intro h
    rw [box_spec hδ hμ hs h, zero_mul]

theorem lam_lft (hδ : 0 < δ) (z : Fin 4 → ℝ → ℂ) (n : ℤ × ℤ) :
    ∫ p : ℝ × ℝ, (if InCell δ n p then ∏ j, z j (yj j p) else 0) =
      ((256 * δ ^ 2 : ℝ) : ℂ) * lam (fun j => lft (z j) δ j) n := lift_cell hδ z n

/-- **The passage to the slow lattice and the fast torus.** -/
theorem slow_fast (hr : 0 < r) (hD : 0 ≤ D) (hw : Admissible a r D w) (hδ : 0 < δ) (hμ : 4 * δ < μ) (hs : Marg a r μ w)
    {z : Fin 4 → ℝ → ℂ} (hz : ∀ j, Measurable (z j)) (hf : ∀ j, ∫⁻ y, ‖z j y‖ₑ ^ 2 ≠ ⊤) :
    ‖(∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, z j (yj j p)) -
        ((256 * δ ^ 2 : ℝ) : ℂ) * ∑ n ∈ box a r δ, ctr w δ n * lam (fun j => lft (z j) δ j) n‖ₑ ≤
      ENNReal.ofReal (6 * D * (δ / r)) * ∏ j, (∫⁻ y in core a r μ δ, ‖z j y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have iZ := prog_integrable hz hf
  have iF : Integrable fun p : ℝ × ℝ => w p.1 p.2 * ∏ j, z j (yj j p) :=
    iZ.bdd_mul hw.smooth.continuous.aestronglyMeasurable (ae_of_all _ hw.b0)
  have mC : ∀ n, MeasurableSet {p : ℝ × ℝ | InCell δ n p} := by
    intro n
    have m1 : Measurable fun p : ℝ × ℝ => p.1 / δ - (n.1 : ℝ) := (measurable_fst.div_const δ).sub_const _
    have m2 : Measurable fun p : ℝ × ℝ => (p.1 + p.2) / δ - (n.2 : ℝ) :=
      ((measurable_fst.add measurable_snd).div_const δ).sub_const _
    exact (m1 measurableSet_Ico).inter (m2 measurableSet_Ico)
  have iE : ∀ n, Integrable fun p : ℝ × ℝ => if InCell δ n p then ∏ j, z j (yj j p) else 0 := by
    intro n
    refine iZ.mono (Measurable.ite (mC n) (prog_meas hz) measurable_const).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    show ‖if InCell δ n p then ∏ j, z j (yj j p) else 0‖ ≤ ‖∏ j, z j (yj j p)‖
    by_cases h : InCell δ n p
    · rw [if_pos h]
    · rw [if_neg h, norm_zero]
      exact norm_nonneg _
  have iT : ∀ n ∈ box a r δ, Integrable fun p : ℝ × ℝ => ctr w δ n * (if InCell δ n p then ∏ j, z j (yj j p) else 0) :=
    fun n _ => (iE n).const_mul _
  have hsum : ∫ p : ℝ × ℝ, ∑ n ∈ box a r δ, ctr w δ n * (if InCell δ n p then ∏ j, z j (yj j p) else 0) =
      ((256 * δ ^ 2 : ℝ) : ℂ) * ∑ n ∈ box a r δ, ctr w δ n * lam (fun j => lft (z j) δ j) n := by
    rw [integral_finsetSum _ iT, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, lam_lft hδ]
    ring
  rw [← hsum, ← integral_sub iF (integrable_finsetSum _ iT)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hpt : ∀ p : ℝ × ℝ, ‖w p.1 p.2 * ∏ j, z j (yj j p) -
      ∑ n ∈ box a r δ, ctr w δ n * (if InCell δ n p then ∏ j, z j (yj j p) else 0)‖ₑ =
        ‖w p.1 p.2 - ctr w δ (sp δ p)‖ₑ * ∏ j, ‖z j (yj j p)‖ₑ := by
    intro p
    rw [sampled_point hδ hμ hs, ← sub_mul, enorm_mul, enorm_prod4]
  rw [lintegral_congr hpt]
  refine replace_err (v := fun p => ‖w p.1 p.2 - ctr w δ (sp δ p)‖ₑ) (P := fun j y => ‖z j y‖ₑ) (core_meas a r μ δ)
    (fun p => ?_) (fun p hp j => near_mem hδ hs (enorm_ne_zero.1 hp) j) fun j => (hz j).enorm
  show ‖w p.1 p.2 - ctr w δ (sp δ p)‖ₑ ≤ ENNReal.ofReal (6 * D * (δ / r))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (ctr_near hr hD hw hδ p)

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (p. 56): the return to the continuous form by bursts

For a function `Γ` on the lattice, `brs c δ Γ (y) = ∑_n Γ(n) 1_{|y - δn| < cδ}` (written with the nearest integer).

* `pol c` — the offset polygon `{(a₀, a₁) : |(1-j)a₀ + j a₁| < c, 0 ≤ j ≤ 3}`; `pol_pos`, `pol_finite` — its area is
  positive and finite;
* `brs_point` — "if a real progression meets four such bursts, then the integer centers satisfy exactly
  `n_j = (1-j) n₀ + j n₁`";
* `brs_cell` — the integral on the bursts of one slow pair is the fixed area times `δ²` times the product;
* **`burst_form`** — the continuous form of the bursts differs from `area · δ² ∑_n w(ctr n) ∏ Γ_j(n_j)` by at most
  `(6 D δ/r) ∏_j (∫_I |g_j|²)^{1/2}`: "this second replacement has the same summed error bound as the first one";
* **`brs_mass`** — the integral over `J` of a function of `g_j` is at most `2cδ ∑ Γ` over the indices which meet `J`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open VonNeumann (Admissible)
open scoped ENNReal Classical

noncomputable section

/-- The burst function. -/
def brs (c δ : ℝ) (Γ : ℤ → ℂ) (y : ℝ) : ℂ := if |y / δ - round (y / δ)| < c then Γ (round (y / δ)) else 0

/-- The offset polygon. -/
def pol (c : ℝ) : Set (ℝ × ℝ) := {q | ∀ j : Fin 4, |q.1 + (sl j : ℝ) * (q.2 - q.1)| < c}

/-! ### Rounding -/

theorem round_unique {y : ℝ} {k : ℤ} (h : |y - k| < 1 / 2) : round y = k := by
  have h1 := abs_sub_round y
  obtain ⟨a1, a2⟩ := abs_lt.1 h
  obtain ⟨b1, b2⟩ := abs_le.1 h1
  have c1 : ((round y : ℤ) : ℝ) < (k : ℝ) + 1 := by linarith
  have c2 : (k : ℝ) < ((round y : ℤ) : ℝ) + 1 := by linarith
  have d1 : round y < k + 1 := by exact_mod_cast c1
  have d2 : k < round y + 1 := by exact_mod_cast c2
  omega

/-- The nearest slow pair. -/
def rd (δ : ℝ) (p : ℝ × ℝ) : ℤ × ℤ := (round (p.1 / δ), round ((p.1 + p.2) / δ))

/-- The offsets of a point from a slow pair. -/
def ofs (δ : ℝ) (n : ℤ × ℤ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / δ - n.1, (p.1 + p.2) / δ - n.2)

theorem ofs_slot {δ : ℝ} (n : ℤ × ℤ) (p : ℝ × ℝ) (j : Fin 4) :
    yj j p / δ - nn n j = (ofs δ n p).1 + (sl j : ℝ) * ((ofs δ n p).2 - (ofs δ n p).1) := by
  show (p.1 + (sl j : ℝ) * p.2) / δ - (nn n j : ℝ) =
    p.1 / δ - n.1 + (sl j : ℝ) * ((p.1 + p.2) / δ - n.2 - (p.1 / δ - n.1))
  unfold nn
  push_cast
  ring

theorem yj_zero (p : ℝ × ℝ) : yj 0 p = p.1 := by
  show p.1 + ((0 : ℤ) : ℝ) * p.2 = p.1
  rw [Int.cast_zero, zero_mul, add_zero]

theorem yj_one (p : ℝ × ℝ) : yj 1 p = p.1 + p.2 := by
  show p.1 + ((1 : ℤ) : ℝ) * p.2 = p.1 + p.2
  rw [Int.cast_one, one_mul]

theorem nn_zero (n : ℤ × ℤ) : nn n 0 = n.1 := by
  show n.1 + (0 : ℤ) * (n.2 - n.1) = n.1
  ring

theorem nn_one (n : ℤ × ℤ) : nn n 1 = n.2 := by
  show n.1 + (1 : ℤ) * (n.2 - n.1) = n.2
  ring

variable {c δ : ℝ}

/-- A point in the polygon of `n` has the nearest integers `n_j`. -/
theorem pol_round (hc : c ≤ 1 / 20) {n : ℤ × ℤ} {p : ℝ × ℝ} (h : ofs δ n p ∈ pol c) (j : Fin 4) :
    round (yj j p / δ) = nn n j ∧ |yj j p / δ - round (yj j p / δ)| < c := by
  have h1 : |yj j p / δ - nn n j| < c := by
    rw [ofs_slot]
    exact h j
  have h2 := round_unique (h1.trans (by linarith : c < 1 / 2))
  exact ⟨h2, by rwa [h2]⟩

theorem pol_rd (hc : c ≤ 1 / 20) {n : ℤ × ℤ} {p : ℝ × ℝ} (h : ofs δ n p ∈ pol c) : n = rd δ p := by
  have h0 := (pol_round hc h 0).1
  have h1 := (pol_round hc h 1).1
  rw [yj_zero, nn_zero] at h0
  rw [yj_one, nn_one] at h1
  exact Prod.ext h0.symm h1.symm

/-- **Exact integer centers.** -/
theorem rd_pol (hc : c ≤ 1 / 20) {p : ℝ × ℝ} (h : ∀ j, |yj j p / δ - round (yj j p / δ)| < c) : ofs δ (rd δ p) p ∈ pol c := by
  have h0 := h 0
  have h1 := h 1
  rw [yj_zero] at h0
  rw [yj_one] at h1
  have a0 : |(ofs δ (rd δ p) p).1| < c := h0
  have a1 : |(ofs δ (rd δ p) p).2| < c := h1
  intro j
  have hd : |(ofs δ (rd δ p) p).2 - (ofs δ (rd δ p) p).1| ≤ 2 * c := by
    obtain ⟨x1, x2⟩ := abs_lt.1 a0
    obtain ⟨y1, y2⟩ := abs_lt.1 a1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨x1, x2⟩ := abs_lt.1 a0
  obtain ⟨z1, z2⟩ := abs_le.1 (sl_mul j hd)
  have h2 : |yj j p / δ - nn (rd δ p) j| < 1 / 2 := by
    rw [ofs_slot]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have h3 := h j
  rw [round_unique h2, ofs_slot] at h3
  exact h3

/-- **The product of the four bursts.** -/
theorem brs_point (hc : c ≤ 1 / 20) (Γ : Fin 4 → ℤ → ℂ) (p : ℝ × ℝ) :
    ∏ j, brs c δ (Γ j) (yj j p) = if ofs δ (rd δ p) p ∈ pol c then ∏ j, Γ j (nn (rd δ p) j) else 0 := by
  by_cases h : ofs δ (rd δ p) p ∈ pol c
  · rw [if_pos h]
    refine prod_congr rfl fun j _ => ?_
    obtain ⟨h1, h2⟩ := pol_round hc h j
    unfold brs
    rw [if_pos h2, h1]
  · rw [if_neg h]
    have h1 : ¬∀ j, |yj j p / δ - round (yj j p / δ)| < c := fun hh => h (rd_pol hc hh)
    obtain ⟨j, hj⟩ := not_forall.1 h1
    refine prod_eq_zero (mem_univ j) ?_
    unfold brs
    rw [if_neg hj]

/-! ### The polygon -/

theorem pol_open (c : ℝ) : IsOpen (pol c) := by
  have e : pol c = ⋂ j : Fin 4, {q : ℝ × ℝ | |q.1 + (sl j : ℝ) * (q.2 - q.1)| < c} := by
    ext q
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [e]
  refine isOpen_iInter_of_finite fun j => isOpen_lt ?_ continuous_const
  exact (continuous_fst.add (continuous_const.mul (continuous_snd.sub continuous_fst))).abs

theorem pol_pos (hc : 0 < c) : 0 < (volume : Measure (ℝ × ℝ)) (pol c) := by
  refine (pol_open c).measure_pos volume ⟨(0, 0), fun j => ?_⟩
  show |(0 : ℝ) + (sl j : ℝ) * (0 - 0)| < c
  rw [sub_zero, mul_zero, add_zero, abs_zero]
  exact hc

theorem pol_sub (c : ℝ) : pol c ⊆ Set.Icc (-c) c ×ˢ Set.Icc (-c) c := by
  intro q hq
  have h0 : |q.1 + ((0 : ℤ) : ℝ) * (q.2 - q.1)| < c := hq 0
  have h1 : |q.1 + ((1 : ℤ) : ℝ) * (q.2 - q.1)| < c := hq 1
  rw [Int.cast_zero, zero_mul, add_zero] at h0
  rw [Int.cast_one, one_mul, add_sub_cancel] at h1
  exact ⟨⟨(abs_lt.1 h0).1.le, (abs_lt.1 h0).2.le⟩, ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩⟩

theorem pol_finite (c : ℝ) : (volume : Measure (ℝ × ℝ)) (pol c) ≠ ⊤ :=
  ((measure_mono (pol_sub c)).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne

/-- The area of the polygon. -/
def ar (c : ℝ) : ℝ := (volume : Measure (ℝ × ℝ)).real (pol c)

theorem ar_pos (hc : 0 < c) : 0 < ar c := ENNReal.toReal_pos (pol_pos hc).ne' (pol_finite c)

/-- **The integral on the bursts of one slow pair.** -/
theorem brs_cell (hδ : 0 < δ) (n : ℤ × ℤ) (C : ℂ) :
    ∫ p : ℝ × ℝ, (if ofs δ n p ∈ pol c then C else 0) = ((ar c * δ ^ 2 : ℝ) : ℂ) * C := by
  have h1 := cell_int hδ ((n.1 : ℝ), (n.2 : ℝ)) ((pol c).indicator fun _ => C)
  have e : ∀ p : ℝ × ℝ, (if ofs δ n p ∈ pol c then C else 0) = (pol c).indicator (fun _ => C) (p.1 / δ - n.1, (p.1 + p.2) / δ - n.2) :=
    fun p => by
      by_cases h : ofs δ n p ∈ pol c
      · rw [if_pos h]
        exact (Set.indicator_of_mem (s := pol c) h (fun _ => C)).symm
      · rw [if_neg h]
        exact (Set.indicator_of_notMem (s := pol c) h (fun _ => C)).symm
  have h2 : ∫ q : ℝ × ℝ, (pol c).indicator (fun _ => C) q = ((ar c : ℝ) : ℂ) * C := by
    rw [integral_indicator (pol_open c).measurableSet, setIntegral_const, Complex.real_smul]
    rfl
  rw [integral_congr_ae (ae_of_all _ e)]
  refine h1.trans ?_
  rw [h2]
  push_cast
  ring

/-! ### The replacement -/

/-- The offsets from the nearest slow pair. -/
theorem rd_near (hδ : 0 < δ) (p : ℝ × ℝ) :
    ∃ u v : ℝ, |u| ≤ 1 ∧ |v - u| ≤ 1 ∧ p.1 = δ * (rd δ p).1 + δ * u ∧
      p.2 = δ * ((rd δ p).2 - (rd δ p).1) + δ * (v - u) := by
  have h1 : |p.1 / δ - (rd δ p).1| ≤ 1 / 2 := abs_sub_round _
  have h2 : |(p.1 + p.2) / δ - (rd δ p).2| ≤ 1 / 2 := abs_sub_round _
  have k1 : δ * (p.1 / δ) = p.1 := mul_div_cancel₀ _ hδ.ne'
  have k2 : δ * ((p.1 + p.2) / δ) = p.1 + p.2 := mul_div_cancel₀ _ hδ.ne'
  obtain ⟨x1, x2⟩ := abs_le.1 h1
  obtain ⟨y1, y2⟩ := abs_le.1 h2
  refine ⟨p.1 / δ - (rd δ p).1, (p.1 + p.2) / δ - (rd δ p).2, h1.trans (by norm_num),
    abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · linear_combination -k1
  · linear_combination k1 - k2

theorem brs_meas (c δ : ℝ) (Γ : ℤ → ℂ) : Measurable (brs c δ Γ) := by
  have m1 : Measurable fun y : ℝ => y / δ := measurable_id.div_const δ
  have m2 : Measurable fun y : ℝ => round (y / δ) := by
    have e : (fun y : ℝ => round (y / δ)) = fun y => ⌊y / δ + 1 / 2⌋ := funext fun y => round_eq _
    rw [e]
    exact Int.measurable_floor.comp (m1.add_const _)
  have m3 : Measurable fun y : ℝ => ((round (y / δ) : ℤ) : ℝ) := Measurable.of_discrete.comp m2
  have m4 : Measurable fun y : ℝ => |y / δ - round (y / δ)| := continuous_abs.measurable.comp (m1.sub m3)
  exact Measurable.ite (measurableSet_lt m4 measurable_const) (Measurable.of_discrete.comp m2) measurable_const

variable {a r D μ : ℝ} {w : ℝ → ℝ → ℂ}

/-- **The return to the continuous form.** -/
theorem burst_form (hr : 0 < r) (hD : 0 ≤ D) (hw : Admissible a r D w) (hδ : 0 < δ) (hμ : 4 * δ < μ) (hs : Marg a r μ w)
    (hc : c ≤ 1 / 20) (Γ : Fin 4 → ℤ → ℂ) (hf : ∀ j, ∫⁻ y, ‖brs c δ (Γ j) y‖ₑ ^ 2 ≠ ⊤) :
    ‖(∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, brs c δ (Γ j) (yj j p)) -
        ((ar c * δ ^ 2 : ℝ) : ℂ) * ∑ n ∈ box a r δ, ctr w δ n * ∏ j, Γ j (nn n j)‖ₑ ≤
      ENNReal.ofReal (6 * D * (δ / r)) *
        ∏ j, (∫⁻ y in core a r μ δ, ‖brs c δ (Γ j) y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hz : ∀ j, Measurable (brs c δ (Γ j)) := fun j => brs_meas c δ (Γ j)
  have iZ := prog_integrable hz hf
  have iF : Integrable fun p : ℝ × ℝ => w p.1 p.2 * ∏ j, brs c δ (Γ j) (yj j p) :=
    iZ.bdd_mul hw.smooth.continuous.aestronglyMeasurable (ae_of_all _ hw.b0)
  have cofs : ∀ n, Continuous (ofs δ n) := fun n =>
    ((continuous_fst.div_const δ).sub continuous_const).prodMk
      (((continuous_fst.add continuous_snd).div_const δ).sub continuous_const)
  have mC : ∀ n, MeasurableSet {p : ℝ × ℝ | ofs δ n p ∈ pol c} := fun n => ((pol_open c).preimage (cofs n)).measurableSet
  -- the cell of `n` agrees with the product of the bursts there
  have cell_eq : ∀ (n : ℤ × ℤ) (p : ℝ × ℝ), (if ofs δ n p ∈ pol c then ∏ j, Γ j (nn n j) else 0) =
      if ofs δ n p ∈ pol c then ∏ j, brs c δ (Γ j) (yj j p) else 0 := by
    intro n p
    by_cases h : ofs δ n p ∈ pol c
    · rw [if_pos h, if_pos h, brs_point hc, ← pol_rd hc h, if_pos h]
    · rw [if_neg h, if_neg h]
  have iE : ∀ n, Integrable fun p : ℝ × ℝ => if ofs δ n p ∈ pol c then ∏ j, Γ j (nn n j) else 0 := by
    intro n
    refine iZ.mono (Measurable.ite (mC n) measurable_const measurable_const).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    show ‖if ofs δ n p ∈ pol c then ∏ j, Γ j (nn n j) else 0‖ ≤ ‖∏ j, brs c δ (Γ j) (yj j p)‖
    rw [cell_eq n p]
    by_cases h : ofs δ n p ∈ pol c
    · rw [if_pos h]
    · rw [if_neg h, norm_zero]
      exact norm_nonneg _
  have iT : ∀ n ∈ box a r δ, Integrable fun p : ℝ × ℝ =>
      ctr w δ n * (if ofs δ n p ∈ pol c then ∏ j, Γ j (nn n j) else 0) := fun n _ => (iE n).const_mul _
  have hsum : ∫ p : ℝ × ℝ, ∑ n ∈ box a r δ, ctr w δ n * (if ofs δ n p ∈ pol c then ∏ j, Γ j (nn n j) else 0) =
      ((ar c * δ ^ 2 : ℝ) : ℂ) * ∑ n ∈ box a r δ, ctr w δ n * ∏ j, Γ j (nn n j) := by
    rw [integral_finsetSum _ iT, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, brs_cell hδ]
    ring
  have hpoint : ∀ p : ℝ × ℝ, ∑ n ∈ box a r δ, ctr w δ n * (if ofs δ n p ∈ pol c then ∏ j, Γ j (nn n j) else 0) =
      ctr w δ (rd δ p) * ∏ j, brs c δ (Γ j) (yj j p) := by
    intro p
    rw [brs_point hc, sum_eq_single (rd δ p)]
    · intro n _ hn
      rw [if_neg fun h => hn (pol_rd hc h), mul_zero]
    · intro h
      rw [box_spec hδ hμ hs h, zero_mul]
  rw [← hsum, ← integral_sub iF (integrable_finsetSum _ iT)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hpt : ∀ p : ℝ × ℝ, ‖w p.1 p.2 * ∏ j, brs c δ (Γ j) (yj j p) -
      ∑ n ∈ box a r δ, ctr w δ n * (if ofs δ n p ∈ pol c then ∏ j, Γ j (nn n j) else 0)‖ₑ =
        ‖w p.1 p.2 - ctr w δ (rd δ p)‖ₑ * ∏ j, ‖brs c δ (Γ j) (yj j p)‖ₑ := by
    intro p
    rw [hpoint, ← sub_mul, enorm_mul, enorm_prod4]
  rw [lintegral_congr hpt]
  refine replace_err (v := fun p => ‖w p.1 p.2 - ctr w δ (rd δ p)‖ₑ) (P := fun j y => ‖brs c δ (Γ j) y‖ₑ) (core_meas a r μ δ)
    (fun p => ?_) (fun p hp j => ?_) fun j => (hz j).enorm
  · show ‖w p.1 p.2 - ctr w δ (rd δ p)‖ₑ ≤ ENNReal.ofReal (6 * D * (δ / r))
    obtain ⟨u, v, hu, hv, e1, e2⟩ := rd_near hδ p
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ctr_near_of hr hD hw hδ hu hv e1 e2)
  · obtain ⟨u, v, hu, hv, e1, e2⟩ := rd_near hδ p
    exact near_mem_of hδ hs hu hv e1 e2 (enorm_ne_zero.1 hp) j

/-! ### The masses of the bursts -/

/-- The index `n` meets `J`. -/
def Meets (c δ : ℝ) (J : Set ℝ) (n : ℤ) : Prop := ∃ y ∈ J, |y / δ - n| < c

/-- **The mass of the bursts on `J`**, for any function `φ` of the values with `φ 0 = 0`. -/
theorem brs_mass (hδ : 0 < δ) {J : Set ℝ} (hJ : MeasurableSet J) (Γ : ℤ → ℂ) {φ : ℂ → ℝ≥0∞} (h0 : φ 0 = 0) :
    ∫⁻ y in J, φ (brs c δ Γ y) ≤ ENNReal.ofReal (2 * c * δ) * ∑' n : ℤ, if Meets c δ J n then φ (Γ n) else 0 := by
  obtain ⟨X, hX⟩ : ∃ X : ℤ → ℝ≥0∞, X = fun (n : ℤ) => if Meets c δ J n then φ (Γ n) else 0 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℤ → Set ℝ, W = fun (n : ℤ) => Set.Ioo (δ * (n - c)) (δ * (n + c)) := ⟨_, rfl⟩
  have mW : ∀ n, MeasurableSet (W n) := by
    intro n
    rw [hW]
    exact measurableSet_Ioo
  have hmem : ∀ (n : ℤ) (y : ℝ), |y / δ - n| < c → y ∈ W n := by
    intro n y h
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    have k : δ * (y / δ) = y := mul_div_cancel₀ _ hδ.ne'
    have h3 : δ * (n - c) < δ * (y / δ) := mul_lt_mul_of_pos_left (by linarith) hδ
    have h4 : δ * (y / δ) < δ * (n + c) := mul_lt_mul_of_pos_left (by linarith) hδ
    rw [k] at h3 h4
    rw [hW]
    exact ⟨h3, h4⟩
  have hpt : ∀ y, J.indicator (fun y => φ (brs c δ Γ y)) y ≤ ∑' n, (W n).indicator (fun _ => X n) y := by
    intro y
    by_cases hy : y ∈ J
    · rw [Set.indicator_of_mem hy]
      unfold brs
      by_cases h : |y / δ - round (y / δ)| < c
      · rw [if_pos h]
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (round (y / δ)))
        rw [Set.indicator_of_mem (hmem _ y h), hX]
        exact (if_pos ⟨y, hy, h⟩).symm
      · rw [if_neg h, h0]
        exact zero_le
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  have hvol : ∀ n, volume (W n) = ENNReal.ofReal (2 * c * δ) := by
    intro n
    rw [hW]
    show volume (Set.Ioo (δ * (n - c)) (δ * (n + c))) = ENNReal.ofReal (2 * c * δ)
    rw [Real.volume_Ioo]
    congr 1
    ring
  calc ∫⁻ y in J, φ (brs c δ Γ y) = ∫⁻ y, J.indicator (fun y => φ (brs c δ Γ y)) y := (lintegral_indicator hJ _).symm
    _ ≤ ∫⁻ y, ∑' n, (W n).indicator (fun _ => X n) y := lintegral_mono hpt
    _ = ∑' n, ∫⁻ y, (W n).indicator (fun _ => X n) y :=
        lintegral_tsum fun n => (measurable_const.indicator (mW n)).aemeasurable
    _ = ∑' n, ENNReal.ofReal (2 * c * δ) * X n := by
        refine tsum_congr fun n => ?_
        rw [lintegral_indicator (mW n), setLIntegral_const, hvol n, mul_comm]
    _ = ENNReal.ofReal (2 * c * δ) * ∑' n, X n := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (2 * c * δ) * ∑' n : ℤ, if Meets c δ J n then φ (Γ n) else 0 := by rw [hX]

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 55–56): the randomized sampled form is bounded by the burst forms

* **`lam_evo`** — the fast progression integral is unchanged by the unitary maps, for trigonometric polynomials on every
  slow index;
* `inv_mass` — the total local mass of functions `G_j(n, ω)` over the indices which meet `I`;
* `burst_err` — the errors of `burst_form`, integrated over the torus, are at most `(6Dδ/r) ∏ (2cδ ∑_n ‖G_j(n,·)‖₂²)^{1/2}`:
  "the lattice-times-torus pairwise estimate … uses the same masses";
* **`burst_avg`** — `|area · δ² ∑_n w(ctr n) Λ(G(n))| ≤ ∫ |∫∫ w ∏ g_j| + error`, the integral being over the fast torus.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open VonNeumann (Admissible)
open scoped ENNReal Classical

noncomputable section

theorem cint_two {f : Cir × Cir → ℂ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The point of the slot `j` on the torus. -/
def tj (j : Fin 4) (p : Cir × Cir) : Cir := p.2 + sl j • p.1

theorem tj_cont (j : Fin 4) : Continuous (tj j) := continuous_snd.add ((continuous_zsmul (sl j)).comp continuous_fst)

theorem slot_cont {G : Fin 4 → ℤ → Cir → ℂ} (hG : ∀ j n, Continuous (G j n)) (n : ℤ × ℤ) :
    Continuous fun p : Cir × Cir => ∏ j, G j (nn n j) (tj j p) :=
  continuous_finsetProd _ fun j _ => (hG j (nn n j)).comp (tj_cont j)

/-- **The randomization does not change the fast progression integral.** -/
theorem lam_evo (s : Fin 4 → ℤ → Finset ℤ) (f : Fin 4 → ℤ → ℤ → ℂ) (g : Cir) (n : ℤ × ℤ) :
    lam (fun j m => tp (s j m) (evo (kap j) g (f j m))) n = lam (fun j m => tp (s j m) (f j m)) n := by
  have e : ∀ f' : Fin 4 → ℤ → ℤ → ℂ, lam (fun j m => tp (s j m) (f' j m)) n =
      ∫ t, ∫ x, ∏ j, tp (s j (nn n j)) (f' j (nn n j)) (x + sl j • t) := by
    intro f'
    have hc : Continuous fun p : Cir × Cir => ∏ j, tp (s j (nn n j)) (f' j (nn n j)) (p.2 + sl j • p.1) :=
      slot_cont (G := fun j m => tp (s j m) (f' j m)) (fun j m => tp_cont _ _) n
    exact integral_prod _ (cint_two hc)
  rw [e fun j m => evo (kap j) g (f j m), e f]
  exact evo_prog (fun j => s j (nn n j)) (fun j => f j (nn n j)) g

variable {a r D δ μ c : ℝ} {w : ℝ → ℝ → ℂ}

/-- The local mass at the point `ω`. -/
def ptm (c δ : ℝ) (J : Set ℝ) (F : ℤ → Cir → ℂ) (ω : Cir) : ℝ≥0∞ :=
  ∑' n : ℤ, if Meets c δ J n then ‖F n ω‖ₑ ^ 2 else 0

/-- The total local mass. -/
def tom (c δ : ℝ) (J : Set ℝ) (F : ℤ → Cir → ℂ) : ℝ≥0∞ :=
  ∑' n : ℤ, if Meets c δ J n then ∫⁻ ω, ‖F n ω‖ₑ ^ 2 else 0

theorem ptm_term (c δ : ℝ) (J : Set ℝ) {F : ℤ → Cir → ℂ} (hF : ∀ n, Measurable (F n)) (n : ℤ) :
    Measurable fun ω : Cir => if Meets c δ J n then ‖F n ω‖ₑ ^ 2 else 0 := by
  by_cases h : Meets c δ J n
  · simp only [if_pos h]
    exact (hF n).enorm.pow_const 2
  · simp only [if_neg h]
    exact measurable_const

theorem ptm_meas (c δ : ℝ) (J : Set ℝ) {F : ℤ → Cir → ℂ} (hF : ∀ n, Measurable (F n)) : Measurable (ptm c δ J F) :=
  Measurable.ennreal_tsum fun n => ptm_term c δ J hF n

theorem ptm_int (c δ : ℝ) (J : Set ℝ) {F : ℤ → Cir → ℂ} (hF : ∀ n, Measurable (F n)) :
    ∫⁻ ω, ptm c δ J F ω = tom c δ J F := by
  unfold ptm tom
  rw [lintegral_tsum fun n => (ptm_term c δ J hF n).aemeasurable]
  refine tsum_congr fun n => ?_
  by_cases h : Meets c δ J n
  · simp only [if_pos h]
  · simp only [if_neg h, lintegral_zero]

theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The errors of the second replacement, averaged over the fast torus. -/
theorem burst_err (A : ℝ≥0∞) (J : Set ℝ) {G : Fin 4 → ℤ → Cir → ℂ} (hG : ∀ j n, Measurable (G j n)) :
    ∫⁻ p : Cir × Cir, ∏ j, (A * ptm c δ J (G j) (tj j p)) ^ (1 / 2 : ℝ) ≤
      ∏ j, (A * tom c δ J (G j)) ^ (1 / 2 : ℝ) := by
  have hm : ∀ j, Measurable fun ω => (A * ptm c δ J (G j) ω) ^ (1 / 2 : ℝ) := fun j =>
    ((ptm_meas c δ J (hG j)).const_mul A).pow_const _
  refine (prog_two dil_circle hm).trans (le_of_eq (prod_congr rfl fun j _ => ?_))
  congr 1
  simp only [half_sq]
  rw [lintegral_const_mul _ (ptm_meas c δ J (hG j)), ptm_int c δ J (hG j)]

/-- **The sampled form is bounded by the average of the burst forms.** -/
theorem burst_avg (hr : 0 < r) (hD : 0 ≤ D) (hw : Admissible a r D w) (hδ : 0 < δ) (hμ : 4 * δ < μ) (hs : Marg a r μ w)
    (hc : c ≤ 1 / 20) {G : Fin 4 → ℤ → Cir → ℂ} (hG : ∀ j n, Continuous (G j n)) {B : Finset ℤ}
    (hB : ∀ j, ∀ n ∉ B, ∀ ω, G j n ω = 0) :
    ‖((ar c * δ ^ 2 : ℝ) : ℂ) * ∑ n ∈ box a r δ, ctr w δ n * lam G n‖ₑ ≤
      (∫⁻ p : Cir × Cir, ‖∫ q : ℝ × ℝ, w q.1 q.2 * ∏ j, brs c δ (fun n => G j n (tj j p)) (yj j q)‖ₑ) +
        ENNReal.ofReal (6 * D * (δ / r)) *
          ∏ j, (ENNReal.ofReal (2 * c * δ) * tom c δ (core a r μ δ) (G j)) ^ (1 / 2 : ℝ) := by
  have hGm : ∀ j n, Measurable (G j n) := fun j n => (hG j n).measurable
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have φ0 : ‖(0 : ℂ)‖ₑ ^ 2 = 0 := by rw [enorm_zero, zero_pow two_ne_zero]
  obtain ⟨S, hS⟩ : ∃ S : Cir × Cir → ℂ, S = fun p =>
    ((ar c * δ ^ 2 : ℝ) : ℂ) * ∑ n ∈ box a r δ, ctr w δ n * ∏ j, G j (nn n j) (tj j p) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Cir × Cir → ℂ, H = fun p =>
    ∫ q : ℝ × ℝ, w q.1 q.2 * ∏ j, brs c δ (fun n => G j n (tj j p)) (yj j q) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Cir × Cir → ℝ≥0∞, E = fun p =>
    ∏ j, (ENNReal.ofReal (2 * c * δ) * ptm c δ (core a r μ δ) (G j) (tj j p)) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hint : ((ar c * δ ^ 2 : ℝ) : ℂ) * ∑ n ∈ box a r δ, ctr w δ n * lam G n = ∫ p, S p := by
    have h1 : ∀ n ∈ box a r δ, Integrable fun p : Cir × Cir => ctr w δ n * ∏ j, G j (nn n j) (tj j p) :=
      fun n _ => (cint_two (slot_cont hG n)).const_mul _
    have h2 : ∫ p, S p = ∫ p : Cir × Cir, ((ar c * δ ^ 2 : ℝ) : ℂ) *
        ∑ n ∈ box a r δ, ctr w δ n * ∏ j, G j (nn n j) (tj j p) := by rw [hS]
    rw [h2, integral_const_mul, integral_finsetSum _ h1]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul]
    rfl
  -- finiteness of the masses of the bursts
  have hfin : ∀ p j, ∫⁻ y, ‖brs c δ (fun n => G j n (tj j p)) y‖ₑ ^ 2 ≠ ⊤ := by
    intro p j
    have h1 := brs_mass (c := c) hδ MeasurableSet.univ (fun n => G j n (tj j p)) (φ := fun x => ‖x‖ₑ ^ 2) φ0
    rw [Measure.restrict_univ] at h1
    refine (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)).ne
    have h2 : ∀ n ∉ B, (if Meets c δ Set.univ n then ‖G j n (tj j p)‖ₑ ^ 2 else 0) = 0 := by
      intro n hn
      rw [hB j n hn, φ0, ite_self]
    rw [tsum_eq_sum h2]
    refine ENNReal.sum_lt_top.2 fun n _ => ?_
    by_cases h : Meets c δ Set.univ n
    · rw [if_pos h]
      exact ENNReal.pow_lt_top enorm_lt_top
    · rw [if_neg h]
      exact ENNReal.zero_lt_top
  have hpt : ∀ p, ‖S p‖ₑ ≤ ‖H p‖ₑ + ENNReal.ofReal (6 * D * (δ / r)) * E p := by
    intro p
    have h1 := burst_form hr hD hw hδ hμ hs hc (fun j n => G j n (tj j p)) (hfin p)
    have h2 : ∏ j, (∫⁻ y in core a r μ δ, ‖brs c δ (fun n => G j n (tj j p)) y‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ E p := by
      rw [hE]
      exact Finset.prod_le_prod fun j _ => ENNReal.rpow_le_rpow
        (brs_mass hδ (core_meas a r μ δ) (fun n => G j n (tj j p)) (φ := fun x => ‖x‖ₑ ^ 2) φ0) half
    have h3 : ‖H p - S p‖ₑ ≤ ENNReal.ofReal (6 * D * (δ / r)) * E p := by
      refine le_trans ?_ (mul_le_mul_right h2 _)
      rw [hH, hS]
      exact h1
    have h4 : S p = H p - (H p - S p) := (sub_sub_cancel _ _).symm
    calc ‖S p‖ₑ = ‖H p - (H p - S p)‖ₑ := by rw [← h4]
      _ ≤ ‖H p‖ₑ + ‖H p - S p‖ₑ := enorm_sub_le
      _ ≤ _ := add_le_add_right h3 _
  have mE : Measurable E := by
    rw [hE]
    exact Finset.measurable_prod _ fun j _ =>
      (((ptm_meas c δ _ (hGm j)).comp (tj_cont j).measurable).const_mul _).pow_const _
  have hEint : ∫⁻ p, E p ≤
      ∏ j, (ENNReal.ofReal (2 * c * δ) * tom c δ (core a r μ δ) (G j)) ^ (1 / 2 : ℝ) := by
    rw [hE]
    exact burst_err _ _ hGm
  rw [hint]
  calc ‖∫ p, S p‖ₑ ≤ ∫⁻ p, ‖S p‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ p, (‖H p‖ₑ + ENNReal.ofReal (6 * D * (δ / r)) * E p) := lintegral_mono hpt
    _ = (∫⁻ p, ‖H p‖ₑ) + ∫⁻ p, ENNReal.ofReal (6 * D * (δ / r)) * E p := lintegral_add_right _ (mE.const_mul _)
    _ = (∫⁻ p, ‖H p‖ₑ) + ENNReal.ofReal (6 * D * (δ / r)) * ∫⁻ p, E p := by rw [lintegral_const_mul _ mE]
    _ ≤ _ := by
        rw [hH]
        exact add_le_add_right (mul_le_mul_right hEint _) _

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 54–57): clipping, bursts, positions and exponents

* `clp` — "clip `G_a` radially at `A`"; `clp_err`, `clp_pow` — the `L¹` error and the `L^p` bound of a clipped function;
* `burst_exact` — "if a real progression meets four such bursts, then the integer centers satisfy exactly
  `n_j = (1 - j) n₀ + j n₁`";
* `sampling_sum` — `∑_{s<t} δ/r_s ≤ β` for `δ = β r_t`;
* `exp_star`, `exp_other`, `exp_sum` — the spatial exponents `p_* = 2 + 2(q - 2)` and `p_j = 2p_*/(p_* - 2)`;
* **`position_sum`** — `∑_ι |E_{a,ι}|^{1/p} |E_{b,ι}|^{1/p} ≤ J^{1-2/p} (∑|E_{a,ι}|)^{1/p} (∑|E_{b,ι}|)^{1/p}`;
* **`power_K`** — the resulting power of `K + 2` is at most `(K + 2)^{11(q-2)}`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory

noncomputable section

/-! ### Clipping -/

/-- Radial clipping at the height `A`. -/
def clp (A : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ A then z else ((A / ‖z‖ : ℝ) : ℂ) * z

section Clip

variable {A : ℝ} {z : ℂ}

theorem clp_small (h : ‖z‖ ≤ A) : clp A z = z := if_pos h

theorem clp_large (h : A < ‖z‖) : clp A z = ((A / ‖z‖ : ℝ) : ℂ) * z := if_neg (not_le.2 h)

theorem clp_large_norm (hA : 0 < A) (h : A < ‖z‖) : ‖clp A z‖ = A := by
  have hz : 0 < ‖z‖ := hA.trans h
  rw [clp_large h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hA hz).le, div_mul_cancel₀ _ hz.ne']

theorem clp_le (hA : 0 < A) : ‖clp A z‖ ≤ A := by
  rcases le_or_gt ‖z‖ A with h | h
  · rw [clp_small h]
    exact h
  · exact (clp_large_norm hA h).le

theorem clp_le_self (hA : 0 < A) : ‖clp A z‖ ≤ ‖z‖ := by
  rcases le_or_gt ‖z‖ A with h | h
  · rw [clp_small h]
  · rw [clp_large_norm hA h]
    exact h.le

theorem clp_sub (hA : 0 < A) : ‖z - clp A z‖ ≤ A⁻¹ * ‖z‖ ^ 2 := by
  rcases le_or_gt ‖z‖ A with h | h
  · rw [clp_small h, sub_self, norm_zero]
    exact mul_nonneg (inv_pos.2 hA).le (sq_nonneg _)
  · have hz : 0 < ‖z‖ := hA.trans h
    have hq : A / ‖z‖ ≤ 1 := (div_le_one hz).2 h.le
    have e : z - clp A z = ((1 - A / ‖z‖ : ℝ) : ℂ) * z := by
      rw [clp_large h, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    have h1 : ‖z - clp A z‖ ≤ ‖z‖ := by
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left hz.le (by linarith [div_pos hA hz])
    refine h1.trans ?_
    rw [← div_eq_inv_mul, le_div_iff₀ hA, pow_two]
    exact mul_le_mul_of_nonneg_left h.le hz.le

theorem clp_rpow (hA : 0 < A) {p : ℝ} (hp : 2 ≤ p) : ‖clp A z‖ ^ p ≤ A ^ (p - 2) * ‖z‖ ^ 2 := by
  rcases eq_or_lt_of_le (norm_nonneg (clp A z)) with h | h
  · rw [← h, Real.zero_rpow (by linarith)]
    exact mul_nonneg (Real.rpow_nonneg hA.le _) (sq_nonneg _)
  · have e : ‖clp A z‖ ^ p = ‖clp A z‖ ^ (p - 2) * ‖clp A z‖ ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add h]
      congr 1
      ring
    rw [e]
    exact mul_le_mul (Real.rpow_le_rpow h.le (clp_le hA) (by linarith))
      (pow_le_pow_left₀ h.le (clp_le_self hA) 2) (sq_nonneg _) (Real.rpow_nonneg hA.le _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}

/-- **The `L¹` error of clipping**: `‖G - G^A‖₁ ≤ A⁻¹ ‖G‖₂²`. -/
theorem clp_err (hA : 0 < A) (hf : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ∫ x, ‖f x - clp A (f x)‖ ∂μ ≤ A⁻¹ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hf.const_mul _)
    (ae_of_all _ fun _ => clp_sub hA)

/-- **The `L^p` bound of a clipped function**: `‖G^A‖_p^p ≤ A^{p-2} ‖G‖₂²`. -/
theorem clp_pow (hA : 0 < A) {p : ℝ} (hp : 2 ≤ p) (hf : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ∫ x, ‖clp A (f x)‖ ^ p ∂μ ≤ A ^ (p - 2) * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _) (hf.const_mul _)
    (ae_of_all _ fun _ => clp_rpow hA hp)

end Clip

/-! ### Bursts -/

/-- **A progression which meets four bursts has exact integer centers.** -/
theorem burst_exact {δ c y t : ℝ} (hδ : 0 < δ) (hc : c ≤ 1 / 20) {n₀ n₁ n₂ n₃ : ℤ} (h0 : |y - δ * n₀| < c * δ)
    (h1 : |y + t - δ * n₁| < c * δ) (h2 : |y + 2 * t - δ * n₂| < c * δ) (h3 : |y + 3 * t - δ * n₃| < c * δ) :
    n₂ = -n₀ + 2 * n₁ ∧ n₃ = -2 * n₀ + 3 * n₁ := by
  have hcδ : c * δ ≤ 1 / 20 * δ := mul_le_mul_of_nonneg_right hc hδ.le
  obtain ⟨a0, b0⟩ := abs_lt.1 h0
  obtain ⟨a1, b1⟩ := abs_lt.1 h1
  obtain ⟨a2, b2⟩ := abs_lt.1 h2
  obtain ⟨a3, b3⟩ := abs_lt.1 h3
  have key : ∀ m : ℤ, δ * m < δ → -δ < δ * m → m = 0 := by
    intro m u1 u2
    have v1 : (m : ℝ) < 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hδ.le
      linarith
    have v2 : (-1 : ℝ) < m := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hδ.le
      linarith
    have w1 : m < 1 := by exact_mod_cast v1
    have w2 : -1 < m := by exact_mod_cast v2
    omega
  have e2 := key (n₂ + n₀ - 2 * n₁) (by push_cast; linarith) (by push_cast; linarith)
  have e3 := key (n₃ + 2 * n₀ - 3 * n₁) (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨by omega, by omega⟩

/-! ### Summation over the depths -/

/-- **The sampling errors are summable**: with interval lengths `r_s = r₀ 2^{-s}` and `δ = β r_t`, the sum of `δ/r_s` over
the depths `s < t` is at most `β`. -/
theorem sampling_sum {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) : ∑ s ∈ range t, β * (1 / 2 : ℝ) ^ (t - s) ≤ β := by
  have h : ∀ t : ℕ, ∑ s ∈ range t, (1 / 2 : ℝ) ^ (t - s) = 1 - (1 / 2) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have e : ∑ s ∈ range t, (1 / 2 : ℝ) ^ (t + 1 - s) = (1 / 2) * ∑ s ∈ range t, (1 / 2 : ℝ) ^ (t - s) := by
        rw [mul_sum]
        refine sum_congr rfl fun s hs => ?_
        have hs' := mem_range.1 hs
        rw [show t + 1 - s = (t - s) + 1 by omega, pow_succ, mul_comm]
      rw [sum_range_succ, e, ih, show t + 1 - t = 1 by omega, pow_one, pow_succ]
      ring
  rw [← mul_sum, h]
  have h1 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  exact mul_le_of_le_one_right hβ (by linarith)

/-! ### Exponents -/

section Exponents

variable {q : ℝ}

/-- `p_* = 2 + 2(q - 2)` lies above `q` and `2`. -/
theorem exp_star (hq : 2 < q) : q < 2 + 2 * (q - 2) ∧ 2 < 2 + 2 * (q - 2) := ⟨by linarith, by linarith⟩

/-- `p_j = 2p_*/(p_* - 2) = 2(q-1)/(q-2)` lies above `q` for `2 < q < 3`. -/
theorem exp_other (hq : 2 < q) (hq3 : q < 3) : q < 2 * (2 + 2 * (q - 2)) / ((2 + 2 * (q - 2)) - 2) := by
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hq3)]

/-- The four reciprocals sum to one. -/
theorem exp_sum (hq : 2 < q) : 2 * (1 / (2 + 2 * (q - 2))) +
    2 * (1 / (2 * (2 + 2 * (q - 2)) / ((2 + 2 * (q - 2)) - 2))) = 1 := by
  obtain ⟨p, hp⟩ : ∃ p, p = 2 + 2 * (q - 2) := ⟨_, rfl⟩
  have h1 : p ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  rw [← hp, one_div_div]
  have e : 2 * (1 / p) + 2 * ((p - 2) / (2 * p)) = (2 + (p - 2)) / p := by
    have e1 : 2 * ((p - 2) / (2 * p)) = (p - 2) / p := by rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
    rw [e1, mul_one_div, ← add_div]
  rw [e, add_sub_cancel, div_self h1]

/-- `1 - 2/p_* = (q-2)/(q-1)`. -/
theorem exp_gap (hq : 2 < q) : 1 - 2 / (2 + 2 * (q - 2)) = (q - 2) / (q - 1) := by
  have h1 : q - 1 ≠ 0 := (by linarith : (0 : ℝ) < q - 1).ne'
  have e : 2 + 2 * (q - 2) = 2 * (q - 1) := by ring
  rw [e, div_mul_cancel_left₀ two_ne_zero, eq_div_iff h1, sub_mul, inv_mul_cancel₀ h1]
  ring

/-- **The power of `K + 2`**: the clipping height `A = (K+2)^{10}` and the number of positions together cost at most
`(K + 2)^{11(q-2)}`. -/
theorem power_K (hq : 2 < q) {K : ℝ} (hK : 0 ≤ K) :
    ((K + 2) ^ 10) ^ ((q - 2) / (q - 1)) * (K + 2) ^ ((q - 2) / (q - 1)) ≤ (K + 2) ^ (11 * (q - 2)) := by
  have h0 : 0 < K + 2 := by linarith
  have h1 : (q - 2) / (q - 1) ≤ q - 2 := div_le_self (by linarith) (by linarith)
  have e : ((K + 2) ^ 10) ^ ((q - 2) / (q - 1)) = (K + 2) ^ (10 * ((q - 2) / (q - 1))) := by
    have e1 : (K + 2) ^ 10 = (K + 2) ^ (10 : ℝ) := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [e1, ← Real.rpow_mul h0.le]
  rw [e, ← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

end Exponents

/-! ### Summation over the positions -/

theorem sqrt_rpow {x p : ℝ} (hx : 0 ≤ x) : √x ^ (2 / p) = x ^ (1 / p) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

/-- **Designated disjointness and Hölder.** -/
theorem position_sum {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {p : ℝ}
    (hp : 2 ≤ p) : ∑ i ∈ s, x i ^ (1 / p) * y i ^ (1 / p) ≤
      (s.card : ℝ) ^ (1 - 2 / p) * ((∑ i ∈ s, x i) ^ (1 / p) * (∑ i ∈ s, y i) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have h2p : 0 ≤ 2 / p := by positivity
  have hpp : p / 2 * (2 / p) = 1 := by
    rw [div_mul_div_comm, mul_comm p 2]
    exact div_self (mul_pos two_pos hp0).ne'
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, u = fun i => √(x i) * √(y i) := ⟨_, rfl⟩
  have hue : ∀ i, u i = √(x i) * √(y i) := fun i => by rw [hu]
  have hu0 : ∀ i, 0 ≤ u i := fun i => by
    rw [hue]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 : ∀ i, x i ^ (1 / p) * y i ^ (1 / p) = u i ^ (2 / p) := fun i => by
    rw [hue, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), sqrt_rpow (hx i), sqrt_rpow (hy i)]
  have hX : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
  have hY : 0 ≤ ∑ i ∈ s, y i := sum_nonneg fun i _ => hy i
  -- Cauchy–Schwarz
  have h2 : ∑ i ∈ s, u i ≤ √(∑ i ∈ s, x i) * √(∑ i ∈ s, y i) := by
    have h : ∑ i ∈ s, √(x i) * √(y i) ≤ √(∑ i ∈ s, √(x i) ^ 2) * √(∑ i ∈ s, √(y i) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(x i)) fun i => √(y i)
    have e1 : ∑ i ∈ s, √(x i) ^ 2 = ∑ i ∈ s, x i := sum_congr rfl fun i _ => Real.sq_sqrt (hx i)
    have e2 : ∑ i ∈ s, √(y i) ^ 2 = ∑ i ∈ s, y i := sum_congr rfl fun i _ => Real.sq_sqrt (hy i)
    rw [e1, e2] at h
    rw [hu]
    exact h
  -- concavity
  have h3 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s) (f := fun i => u i ^ (2 / p)) (p := p / 2)
    (by linarith) fun i _ => Real.rpow_nonneg (hu0 i) _
  have e3 : ∀ i, (u i ^ (2 / p)) ^ (p / 2) = u i := fun i => by
    rw [← Real.rpow_mul (hu0 i), mul_comm, hpp, Real.rpow_one]
  have e4 : ∑ i ∈ s, (u i ^ (2 / p)) ^ (p / 2) = ∑ i ∈ s, u i := sum_congr rfl fun i _ => e3 i
  have h4 : (∑ i ∈ s, u i ^ (2 / p)) ^ (p / 2) ≤
      (s.card : ℝ) ^ (p / 2 - 1) * (√(∑ i ∈ s, x i) * √(∑ i ∈ s, y i)) := by
    rw [← e4] at h2
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hS : 0 ≤ ∑ i ∈ s, u i ^ (2 / p) := sum_nonneg fun i _ => Real.rpow_nonneg (hu0 i) _
  have h5 := Real.rpow_le_rpow (Real.rpow_nonneg hS _) h4 h2p
  rw [← Real.rpow_mul hS, hpp, Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ← Real.rpow_mul (Nat.cast_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), sqrt_rpow hX,
    sqrt_rpow hY, show (p / 2 - 1) * (2 / p) = 1 - 2 / p by rw [sub_mul, one_mul, hpp]] at h5
  rw [sum_congr rfl fun i _ => h1 i]
  exact h5

/-- The masks of the designated slots lie in the root, so the sum over the positions is at most `J^{1-2/p} |R|^{2/p}`. -/
theorem position_root {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {p R : ℝ}
    (hp : 2 ≤ p) (hR : 0 < R) (hxR : ∑ i ∈ s, x i ≤ R) (hyR : ∑ i ∈ s, y i ≤ R) :
    ∑ i ∈ s, x i ^ (1 / p) * y i ^ (1 / p) ≤ (s.card : ℝ) ^ (1 - 2 / p) * R ^ (2 / p) := by
  have h1p : 0 ≤ 1 / p := by positivity
  refine (position_sum s x y hx hy hp).trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have e : R ^ (2 / p) = R ^ (1 / p) * R ^ (1 / p) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  rw [e]
  exact mul_le_mul (Real.rpow_le_rpow (sum_nonneg fun i _ => hx i) hxR h1p)
    (Real.rpow_le_rpow (sum_nonneg fun i _ => hy i) hyR h1p)
    (Real.rpow_nonneg (sum_nonneg fun i _ => hy i) _) (Real.rpow_nonneg hR.le _)

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 54–56): the lattice-times-torus estimates and the clipping error

* `ctr_meets` — only the indices whose burst meets the inner interval are used;
* **`lat_two`**, **`lat_three`** — the absolute progression estimates on the slow lattice times the fast torus, with the
  exponents `2,2,2,2` and `1,3,3,3`, restricted to those indices;
* `prod_sub_le`, **`lam_sub_two`** — the change of `∑ w Λ(F(n))` when all four functions are replaced;
* **`lam_sub_three`** — the change when only the slot `a` is replaced (the clipping of the heavy slot);
* **`tp_bessel`** — approximation in `L²` by trigonometric polynomials whose `L²` norm is not larger;
* `tp_two`, `tp_four`, **`tp_cube`** — `E_g ∫ |U_g F|³ ≤ m + 2m²`, `m = ‖F‖₂²`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open scoped ENNReal Classical

noncomputable section

variable {a r D δ μ c : ℝ} {w : ℝ → ℝ → ℂ}

/-! ### The indices which are used -/

theorem ctr_meets (hδ : 0 < δ) (hc : 0 < c) (hs : Marg a r μ w) {n : ℤ × ℤ} (h : ctr w δ n ≠ 0) (j : Fin 4) :
    Meets c δ (core a r μ δ) (nn n j) := by
  obtain ⟨b1, b2⟩ := hs _ _ h j
  have e : yj j (δ * (n.1 : ℝ), δ * ((n.2 : ℝ) - n.1)) = δ * (nn n j : ℝ) := by
    show δ * (n.1 : ℝ) + (sl j : ℝ) * (δ * ((n.2 : ℝ) - n.1)) = δ * (nn n j : ℝ)
    unfold nn
    push_cast
    ring
  rw [e] at b1 b2
  refine ⟨δ * (nn n j : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
  rw [mul_div_cancel_left₀ _ hδ.ne', sub_self, abs_zero]
  exact hc

/-- Restriction of a function of the slow index to the indices which meet `J`. -/
def rst (c δ : ℝ) (J : Set ℝ) (A : ℤ → ℝ≥0∞) (k : ℤ) : ℝ≥0∞ := if Meets c δ J k then A k else 0

theorem rst_of {J : Set ℝ} {A : ℤ → ℝ≥0∞} {k : ℤ} (h : Meets c δ J k) : rst c δ J A k = A k := if_pos h

/-- A power with `φ 0 = 0` commutes with the restriction. -/
theorem rst_map (J : Set ℝ) (A : ℤ → ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞) (h0 : φ 0 = 0) (k : ℤ) :
    φ (rst c δ J A k) = rst c δ J (fun k => φ (A k)) k := by
  unfold rst
  by_cases h : Meets c δ J k
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, h0]

/-! ### The lattice sum -/

/-- **The pair maps on the lattice are injective.** -/
theorem lat_sum (B : Finset (ℤ × ℤ)) (A : Fin 4 → ℤ → ℝ≥0∞) :
    ∑ n ∈ B, ∏ j, A j (nn n j) ≤ Lam (Measure.count : Measure ℤ) A := by
  have mf : Measurable fun p : ℤ × ℤ => ∏ j, A j (p.2 + sl j • p.1) := Measurable.of_discrete
  have hinj : Function.Injective fun n : ℤ × ℤ => (n.2 - n.1, n.1) := by
    intro n m h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1' : n.2 - n.1 = m.2 - m.1 := h1
    have h2' : n.1 = m.1 := h2
    exact Prod.ext h2' (by omega)
  have e : Lam (Measure.count : Measure ℤ) A = ∑' p : ℤ × ℤ, ∏ j, A j (p.2 + sl j • p.1) := by
    unfold Lam
    rw [lintegral_prod _ mf.aemeasurable, lintegral_count, ENNReal.tsum_prod']
    exact tsum_congr fun t => lintegral_count _
  rw [e]
  calc ∑ n ∈ B, ∏ j, A j (nn n j) ≤ ∑' n : ℤ × ℤ, ∏ j, A j (nn n j) := ENNReal.sum_le_tsum B
    _ = ∑' n : ℤ × ℤ, (fun p : ℤ × ℤ => ∏ j, A j (p.2 + sl j • p.1)) (n.2 - n.1, n.1) := by
        refine tsum_congr fun n => prod_congr rfl fun j _ => ?_
        show A j (n.1 + sl j * (n.2 - n.1)) = A j (n.1 + sl j • (n.2 - n.1))
        rw [smul_eq_mul]
    _ ≤ ∑' p : ℤ × ℤ, ∏ j, A j (p.2 + sl j • p.1) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun p : ℤ × ℤ => ∏ j, A j (p.2 + sl j • p.1)

/-- The common step of the two estimates: a bound `∏ A_j(n_j)` on the torus is summed over the slow pairs. -/
theorem lat_step (hδ : 0 < δ) (hc : 0 < c) (hs : Marg a r μ w) (hD : ∀ x t, ‖w x t‖ ≤ D) (B : Finset (ℤ × ℤ))
    {X : ℤ × ℤ → ℝ≥0∞} {A : Fin 4 → ℤ → ℝ≥0∞} (hX : ∀ n, X n ≤ ∏ j, A j (nn n j)) :
    ∑ n ∈ B, ‖ctr w δ n‖ₑ * X n ≤
      ENNReal.ofReal D * Lam (Measure.count : Measure ℤ) fun j => rst c δ (core a r μ δ) (A j) := by
  calc ∑ n ∈ B, ‖ctr w δ n‖ₑ * X n ≤ ∑ n ∈ B, ENNReal.ofReal D * ∏ j, rst c δ (core a r μ δ) (A j) (nn n j) := by
        refine sum_le_sum fun n _ => ?_
        by_cases h : ctr w δ n = 0
        · rw [h, enorm_zero, zero_mul]
          exact zero_le
        · have e : ∏ j, rst c δ (core a r μ δ) (A j) (nn n j) = ∏ j, A j (nn n j) :=
            prod_congr rfl fun j _ => rst_of (ctr_meets hδ hc hs h j)
          rw [e]
          refine mul_le_mul' ?_ (hX n)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hD _ _)
    _ = ENNReal.ofReal D * ∑ n ∈ B, ∏ j, rst c δ (core a r μ δ) (A j) (nn n j) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_right (lat_sum B fun j => rst c δ (core a r μ δ) (A j)) _

theorem third_cube (x : ℝ≥0∞) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Exponents `2,2,2,2` on the lattice times the torus.** -/
theorem lat_two (hδ : 0 < δ) (hc : 0 < c) (hs : Marg a r μ w) (hD : ∀ x t, ‖w x t‖ ≤ D) (B : Finset (ℤ × ℤ))
    {Φ : Fin 4 → ℤ → Cir → ℝ≥0∞} (hΦ : ∀ j k, Measurable (Φ j k)) :
    ∑ n ∈ B, ‖ctr w δ n‖ₑ * ∫⁻ p : Cir × Cir, ∏ j, Φ j (nn n j) (tj j p) ≤
      ENNReal.ofReal D * ∏ j, (∑' k, rst c δ (core a r μ δ) (fun k => ∫⁻ ω, Φ j k ω ^ 2) k) ^ (1 / 2 : ℝ) := by
  have h1 : ∀ n : ℤ × ℤ, ∫⁻ p : Cir × Cir, ∏ j, Φ j (nn n j) (tj j p) ≤
      ∏ j, (fun j k => (∫⁻ ω, Φ j k ω ^ 2) ^ (1 / 2 : ℝ)) j (nn n j) := fun n =>
    prog_two dil_circle (P := fun j => Φ j (nn n j)) fun j => hΦ j _
  refine (lat_step (A := fun j k => (∫⁻ ω, Φ j k ω ^ 2) ^ (1 / 2 : ℝ)) hδ hc hs hD B h1).trans (mul_le_mul_right ?_ _)
  refine (prog_two dil_int fun j => Measurable.of_discrete).trans (le_of_eq (prod_congr rfl fun j _ => ?_))
  rw [lintegral_count]
  congr 1
  refine tsum_congr fun k => ?_
  rw [rst_map (c := c) (δ := δ) (core a r μ δ) (fun k => (∫⁻ ω, Φ j k ω ^ 2) ^ (1 / 2 : ℝ)) (fun x => x ^ 2)
    (zero_pow two_ne_zero) k]
  simp only [half_sq]

/-- **Exponents `1,3,3,3` on the lattice times the torus**, with the exponent one in the slot `b`. -/
theorem lat_three (hδ : 0 < δ) (hc : 0 < c) (hs : Marg a r μ w) (hD : ∀ x t, ‖w x t‖ ≤ D) (B : Finset (ℤ × ℤ))
    {Φ : Fin 4 → ℤ → Cir → ℝ≥0∞} (hΦ : ∀ j k, Measurable (Φ j k)) (b : Fin 4) :
    ∑ n ∈ B, ‖ctr w δ n‖ₑ * ∫⁻ p : Cir × Cir, ∏ j, Φ j (nn n j) (tj j p) ≤
      ENNReal.ofReal D * ((∑' k, rst c δ (core a r μ δ) (fun k => ∫⁻ ω, Φ b k ω) k) *
        ∏ j ∈ univ.erase b, (∑' k, rst c δ (core a r μ δ) (fun k => ∫⁻ ω, Φ j k ω ^ 3) k) ^ (1 / 3 : ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Fin 4 → ℤ → ℝ≥0∞, A = fun j k =>
    if j = b then ∫⁻ ω, Φ j k ω else (∫⁻ ω, Φ j k ω ^ 3) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have Ab : ∀ k, A b k = ∫⁻ ω, Φ b k ω := by
    intro k
    rw [hA]
    exact if_pos rfl
  have Aj : ∀ j ≠ b, ∀ k, A j k = (∫⁻ ω, Φ j k ω ^ 3) ^ (1 / 3 : ℝ) := by
    intro j hj k
    rw [hA]
    exact if_neg hj
  have h1 : ∀ n : ℤ × ℤ, ∫⁻ p : Cir × Cir, ∏ j, Φ j (nn n j) (tj j p) ≤ ∏ j, A j (nn n j) := by
    intro n
    refine (prog_three dil_circle (P := fun j => Φ j (nn n j)) (fun j => hΦ j _) b).trans (le_of_eq ?_)
    rw [← mul_prod_erase univ (fun j => A j (nn n j)) (mem_univ b), Ab]
    congr 1
    exact prod_congr rfl fun j hj => (Aj j (ne_of_mem_erase hj) _).symm
  refine (lat_step (A := A) hδ hc hs hD B h1).trans (mul_le_mul_right ?_ _)
  refine (prog_three dil_int (fun j => Measurable.of_discrete) b).trans (mul_le_mul' (le_of_eq ?_) (le_of_eq ?_))
  · rw [lintegral_count]
    refine tsum_congr fun k => ?_
    unfold rst
    rw [Ab]
  · refine prod_congr rfl fun j hj => ?_
    rw [lintegral_count]
    congr 1
    refine tsum_congr fun k => ?_
    rw [rst_map (c := c) (δ := δ) (core a r μ δ) (A j) (fun x => x ^ 3) (zero_pow three_ne_zero) k]
    show (if Meets c δ (core a r μ δ) k then A j k ^ 3 else 0) =
      if Meets c δ (core a r μ δ) k then ∫⁻ ω, Φ j k ω ^ 3 else 0
    rw [Aj j (ne_of_mem_erase hj), third_cube]

/-! ### Replacing the functions -/

theorem prod_sub_le (u v : Fin 4 → ℂ) :
    ‖∏ j, u j - ∏ j, v j‖ₑ ≤ ∑ i, ∏ j, if j = i then ‖u j - v j‖ₑ else max ‖u j‖ₑ ‖v j‖ₑ := by
  obtain ⟨m, hm⟩ : ∃ m : Fin 4 → ℝ≥0∞, m = fun j => max ‖u j‖ₑ ‖v j‖ₑ := ⟨_, rfl⟩
  have hu : ∀ j, ‖u j‖ₑ ≤ m j := fun j => by
    rw [hm]
    exact le_max_left _ _
  have hv : ∀ j, ‖v j‖ₑ ≤ m j := fun j => by
    rw [hm]
    exact le_max_right _ _
  have e : ∏ j, u j - ∏ j, v j = (u 0 - v 0) * u 1 * u 2 * u 3 + v 0 * (u 1 - v 1) * u 2 * u 3 +
      v 0 * v 1 * (u 2 - v 2) * u 3 + v 0 * v 1 * v 2 * (u 3 - v 3) := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    ring
  have r0 : (∏ j, if j = (0 : Fin 4) then ‖u j - v j‖ₑ else m j) = ‖u 0 - v 0‖ₑ * m 1 * m 2 * m 3 := by
    rw [Fin.prod_univ_four, if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have r1 : (∏ j, if j = (1 : Fin 4) then ‖u j - v j‖ₑ else m j) = m 0 * ‖u 1 - v 1‖ₑ * m 2 * m 3 := by
    rw [Fin.prod_univ_four, if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide)]
  have r2 : (∏ j, if j = (2 : Fin 4) then ‖u j - v j‖ₑ else m j) = m 0 * m 1 * ‖u 2 - v 2‖ₑ * m 3 := by
    rw [Fin.prod_univ_four, if_neg (by decide), if_neg (by decide), if_pos rfl, if_neg (by decide)]
  have r3 : (∏ j, if j = (3 : Fin 4) then ‖u j - v j‖ₑ else m j) = m 0 * m 1 * m 2 * ‖u 3 - v 3‖ₑ := by
    rw [Fin.prod_univ_four, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have er : ∑ i, ∏ j, (if j = i then ‖u j - v j‖ₑ else max ‖u j‖ₑ ‖v j‖ₑ) =
      ‖u 0 - v 0‖ₑ * m 1 * m 2 * m 3 + m 0 * ‖u 1 - v 1‖ₑ * m 2 * m 3 + m 0 * m 1 * ‖u 2 - v 2‖ₑ * m 3 +
        m 0 * m 1 * m 2 * ‖u 3 - v 3‖ₑ := by
    rw [← r0, ← r1, ← r2, ← r3, hm]
    exact Fin.sum_univ_four _
  rw [e, er]
  have t0 : ‖(u 0 - v 0) * u 1 * u 2 * u 3‖ₑ ≤ ‖u 0 - v 0‖ₑ * m 1 * m 2 * m 3 := by
    rw [enorm_mul, enorm_mul, enorm_mul]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (hu 1)) (hu 2)) (hu 3)
  have t1 : ‖v 0 * (u 1 - v 1) * u 2 * u 3‖ₑ ≤ m 0 * ‖u 1 - v 1‖ₑ * m 2 * m 3 := by
    rw [enorm_mul, enorm_mul, enorm_mul]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hv 0) le_rfl) (hu 2)) (hu 3)
  have t2 : ‖v 0 * v 1 * (u 2 - v 2) * u 3‖ₑ ≤ m 0 * m 1 * ‖u 2 - v 2‖ₑ * m 3 := by
    rw [enorm_mul, enorm_mul, enorm_mul]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hv 0) (hv 1)) le_rfl) (hu 3)
  have t3 : ‖v 0 * v 1 * v 2 * (u 3 - v 3)‖ₑ ≤ m 0 * m 1 * m 2 * ‖u 3 - v 3‖ₑ := by
    rw [enorm_mul, enorm_mul, enorm_mul]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hv 0) (hv 1)) (hv 2)) le_rfl
  exact (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
    (add_le_add ((enorm_add_le _ _).trans (add_le_add t0 t1)) t2)) t3)

/-- The products which occur are integrable on the torus. -/
theorem slot_integrable {F : Fin 4 → ℤ → Cir → ℂ} (hF : ∀ j k, Measurable (F j k)) (hf : ∀ j k, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2 ≠ ⊤)
    (n : ℤ × ℤ) : Integrable fun p : Cir × Cir => ∏ j, F j (nn n j) (tj j p) := by
  have m1 : Measurable fun p : Cir × Cir => ∏ j, F j (nn n j) (tj j p) :=
    Finset.measurable_prod _ fun j _ => (hF j _).comp (tj_cont j).measurable
  refine ⟨m1.aestronglyMeasurable, ?_⟩
  show ∫⁻ p : Cir × Cir, ‖∏ j, F j (nn n j) (tj j p)‖ₑ < ⊤
  have e : ∫⁻ p : Cir × Cir, ‖∏ j, F j (nn n j) (tj j p)‖ₑ = ∫⁻ p : Cir × Cir, ∏ j, ‖F j (nn n j) (tj j p)‖ₑ :=
    lintegral_congr fun p => enorm_prod4 _
  rw [e]
  refine (prog_two dil_circle (P := fun j ω => ‖F j (nn n j) ω‖ₑ) fun j => (hF j _).enorm).trans_lt ?_
  exact ENNReal.prod_lt_top fun j _ => ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf j _)

/-- The difference of two sampled forms is bounded by an absolute form. -/
theorem lam_sub_le {F F' : Fin 4 → ℤ → Cir → ℂ} (hF : ∀ j k, Measurable (F j k)) (hF' : ∀ j k, Measurable (F' j k))
    (hf : ∀ j k, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2 ≠ ⊤) (hf' : ∀ j k, ∫⁻ ω, ‖F' j k ω‖ₑ ^ 2 ≠ ⊤) (B : Finset (ℤ × ℤ)) :
    ‖(∑ n ∈ B, ctr w δ n * lam F n) - ∑ n ∈ B, ctr w δ n * lam F' n‖ₑ ≤
      ∑ n ∈ B, ‖ctr w δ n‖ₑ * ∫⁻ p : Cir × Cir, ‖∏ j, F j (nn n j) (tj j p) - ∏ j, F' j (nn n j) (tj j p)‖ₑ := by
  rw [← sum_sub_distrib]
  refine (enorm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← mul_sub, enorm_mul]
  refine mul_le_mul_right ?_ _
  have e : lam F n - lam F' n = ∫ p : Cir × Cir, (∏ j, F j (nn n j) (tj j p) - ∏ j, F' j (nn n j) (tj j p)) :=
    (integral_sub (slot_integrable hF hf n) (slot_integrable hF' hf' n)).symm
  rw [e]
  exact enorm_integral_le_lintegral_enorm _

/-- The mass of a family of functions over the used indices. -/
def tm (c δ : ℝ) (J : Set ℝ) (F : ℤ → Cir → ℂ) : ℝ≥0∞ := ∑' k, rst c δ J (fun k => ∫⁻ ω, ‖F k ω‖ₑ ^ 2) k

theorem tm_eq (J : Set ℝ) (F : ℤ → Cir → ℂ) : tom c δ J F = tm c δ J F := rfl

theorem rst_mono (J : Set ℝ) {A A' : ℤ → ℝ≥0∞} (h : ∀ k, A k ≤ A' k) (k : ℤ) : rst c δ J A k ≤ rst c δ J A' k := by
  unfold rst
  by_cases hk : Meets c δ J k
  · rw [if_pos hk, if_pos hk]
    exact h k
  · rw [if_neg hk, if_neg hk]

theorem rst_add (J : Set ℝ) (A A' : ℤ → ℝ≥0∞) (k : ℤ) :
    rst c δ J (fun k => A k + A' k) k = rst c δ J A k + rst c δ J A' k := by
  unfold rst
  by_cases hk : Meets c δ J k
  · rw [if_pos hk, if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk, if_neg hk, add_zero]

theorem max_sq (x y : ℝ≥0∞) : max x y ^ 2 ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact le_add_self
  · rw [max_eq_left h]
    exact le_self_add

/-- **Replacing all four functions**, with the exponents `2,2,2,2`. -/
theorem lam_sub_two (hδ : 0 < δ) (hc : 0 < c) (hs : Marg a r μ w) (hD : ∀ x t, ‖w x t‖ ≤ D) (B : Finset (ℤ × ℤ))
    {F F' : Fin 4 → ℤ → Cir → ℂ} (hF : ∀ j k, Measurable (F j k)) (hF' : ∀ j k, Measurable (F' j k))
    (hf : ∀ j k, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2 ≠ ⊤) (hf' : ∀ j k, ∫⁻ ω, ‖F' j k ω‖ₑ ^ 2 ≠ ⊤) :
    ‖(∑ n ∈ B, ctr w δ n * lam F n) - ∑ n ∈ B, ctr w δ n * lam F' n‖ₑ ≤
      ENNReal.ofReal D * ∑ i, ∏ j, (if j = i then tm c δ (core a r μ δ) (fun k ω => F j k ω - F' j k ω) else
        tm c δ (core a r μ δ) (F j) + tm c δ (core a r μ δ) (F' j)) ^ (1 / 2 : ℝ) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin 4 → Fin 4 → ℤ → Cir → ℝ≥0∞, Φ = fun i j k ω =>
    if j = i then ‖F j k ω - F' j k ω‖ₑ else max ‖F j k ω‖ₑ ‖F' j k ω‖ₑ := ⟨_, rfl⟩
  have mΦ : ∀ i j k, Measurable (Φ i j k) := by
    intro i j k
    rw [hΦ]
    by_cases h : j = i
    · simp only [if_pos h]
      exact ((hF j k).sub (hF' j k)).enorm
    · simp only [if_neg h]
      exact (hF j k).enorm.max (hF' j k).enorm
  have mp : ∀ i (n : ℤ × ℤ), Measurable fun p : Cir × Cir => ∏ j, Φ i j (nn n j) (tj j p) := fun i n =>
    Finset.measurable_prod _ fun j _ => (mΦ i j _).comp (tj_cont j).measurable
  refine (lam_sub_le hF hF' hf hf' B).trans ?_
  calc ∑ n ∈ B, ‖ctr w δ n‖ₑ * ∫⁻ p : Cir × Cir, ‖∏ j, F j (nn n j) (tj j p) - ∏ j, F' j (nn n j) (tj j p)‖ₑ
      ≤ ∑ n ∈ B, ‖ctr w δ n‖ₑ * ∑ i, ∫⁻ p : Cir × Cir, ∏ j, Φ i j (nn n j) (tj j p) := by
        refine sum_le_sum fun n _ => mul_le_mul_right ?_ _
        rw [← lintegral_finsetSum _ fun i _ => mp i n]
        refine lintegral_mono fun p => ?_
        rw [hΦ]
        exact prod_sub_le _ _
    _ = ∑ i, ∑ n ∈ B, ‖ctr w δ n‖ₑ * ∫⁻ p : Cir × Cir, ∏ j, Φ i j (nn n j) (tj j p) := by
        simp only [mul_sum]
        exact sum_comm
    _ ≤ ∑ i, ENNReal.ofReal D * ∏ j, (∑' k, rst c δ (core a r μ δ) (fun k => ∫⁻ ω, Φ i j k ω ^ 2) k) ^ (1 / 2 : ℝ) :=
        sum_le_sum fun i _ => lat_two hδ hc hs hD B (mΦ i)
    _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_right (sum_le_sum fun i _ => Finset.prod_le_prod fun j _ => ?_) _
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        by_cases h : j = i
        · rw [if_pos h]
          refine ENNReal.tsum_le_tsum fun k => rst_mono _ (fun k => le_of_eq ?_) k
          rw [hΦ]
          simp only [if_pos h]
        · rw [if_neg h]
          unfold tm
          rw [← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun k => ?_
          rw [← rst_add]
          refine rst_mono _ (fun k => ?_) k
          show ∫⁻ ω, Φ i j k ω ^ 2 ≤ (∫⁻ ω, ‖F j k ω‖ₑ ^ 2) + ∫⁻ ω, ‖F' j k ω‖ₑ ^ 2
          rw [← lintegral_add_left ((hF j k).enorm.pow_const 2)]
          refine lintegral_mono fun ω => ?_
          rw [hΦ]
          simp only [if_neg h]
          exact max_sq _ _

/-- **Replacing one function**, with the exponents `1,3,3,3`: the clipping error. -/
theorem lam_sub_three (hδ : 0 < δ) (hc : 0 < c) (hs : Marg a r μ w) (hD : ∀ x t, ‖w x t‖ ≤ D) (B : Finset (ℤ × ℤ))
    {F F' : Fin 4 → ℤ → Cir → ℂ} (hF : ∀ j k, Measurable (F j k)) (hF' : ∀ j k, Measurable (F' j k))
    (hf : ∀ j k, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2 ≠ ⊤) (hf' : ∀ j k, ∫⁻ ω, ‖F' j k ω‖ₑ ^ 2 ≠ ⊤) (b : Fin 4)
    (hb : ∀ j ≠ b, F' j = F j) :
    ‖(∑ n ∈ B, ctr w δ n * lam F n) - ∑ n ∈ B, ctr w δ n * lam F' n‖ₑ ≤
      ENNReal.ofReal D * ((∑' k, rst c δ (core a r μ δ) (fun k => ∫⁻ ω, ‖F b k ω - F' b k ω‖ₑ) k) *
        ∏ j ∈ univ.erase b, (∑' k, rst c δ (core a r μ δ) (fun k => ∫⁻ ω, ‖F j k ω‖ₑ ^ 3) k) ^ (1 / 3 : ℝ)) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin 4 → ℤ → Cir → ℝ≥0∞, Φ = fun j k ω =>
    if j = b then ‖F j k ω - F' j k ω‖ₑ else ‖F j k ω‖ₑ := ⟨_, rfl⟩
  have Φb : ∀ k ω, Φ b k ω = ‖F b k ω - F' b k ω‖ₑ := by
    intro k ω
    rw [hΦ]
    exact if_pos rfl
  have Φj : ∀ j ≠ b, ∀ k ω, Φ j k ω = ‖F j k ω‖ₑ := by
    intro j hj k ω
    rw [hΦ]
    exact if_neg hj
  have mΦ : ∀ j k, Measurable (Φ j k) := by
    intro j k
    by_cases h : j = b
    · rw [h, show Φ b k = fun ω => ‖F b k ω - F' b k ω‖ₑ from funext (Φb k)]
      exact ((hF b k).sub (hF' b k)).enorm
    · rw [show Φ j k = fun ω => ‖F j k ω‖ₑ from funext (Φj j h k)]
      exact (hF j k).enorm
  refine (lam_sub_le hF hF' hf hf' B).trans ?_
  have hpt : ∀ (n : ℤ × ℤ) (p : Cir × Cir), ‖∏ j, F j (nn n j) (tj j p) - ∏ j, F' j (nn n j) (tj j p)‖ₑ =
      ∏ j, Φ j (nn n j) (tj j p) := by
    intro n p
    have e1 : ∏ j ∈ univ.erase b, F' j (nn n j) (tj j p) = ∏ j ∈ univ.erase b, F j (nn n j) (tj j p) :=
      prod_congr rfl fun j hj => by rw [hb j (ne_of_mem_erase hj)]
    have e2 : ∏ j ∈ univ.erase b, Φ j (nn n j) (tj j p) = ∏ j ∈ univ.erase b, ‖F j (nn n j) (tj j p)‖ₑ :=
      prod_congr rfl fun j hj => Φj j (ne_of_mem_erase hj) _ _
    have e3 : ‖∏ j ∈ univ.erase b, F j (nn n j) (tj j p)‖ₑ = ∏ j ∈ univ.erase b, ‖F j (nn n j) (tj j p)‖ₑ := by
      rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _]
      exact prod_congr rfl fun j _ => ofReal_norm _
    rw [← mul_prod_erase univ (fun j => F j (nn n j) (tj j p)) (mem_univ b),
      ← mul_prod_erase univ (fun j => F' j (nn n j) (tj j p)) (mem_univ b),
      ← mul_prod_erase univ (fun j => Φ j (nn n j) (tj j p)) (mem_univ b), e1, e2, ← sub_mul, enorm_mul, e3, Φb]
  have e4 : ∑ n ∈ B, ‖ctr w δ n‖ₑ * ∫⁻ p : Cir × Cir, ‖∏ j, F j (nn n j) (tj j p) - ∏ j, F' j (nn n j) (tj j p)‖ₑ =
      ∑ n ∈ B, ‖ctr w δ n‖ₑ * ∫⁻ p : Cir × Cir, ∏ j, Φ j (nn n j) (tj j p) :=
    sum_congr rfl fun n _ => by rw [lintegral_congr (hpt n)]
  rw [e4]
  refine (lat_three hδ hc hs hD B mΦ b).trans (le_of_eq ?_)
  have e5 : ∏ j ∈ univ.erase b, (∑' k, rst c δ (core a r μ δ) (fun k => ∫⁻ ω, Φ j k ω ^ 3) k) ^ (1 / 3 : ℝ) =
      ∏ j ∈ univ.erase b, (∑' k, rst c δ (core a r μ δ) (fun k => ∫⁻ ω, ‖F j k ω‖ₑ ^ 3) k) ^ (1 / 3 : ℝ) :=
    prod_congr rfl fun j hj => by simp only [Φj j (ne_of_mem_erase hj)]
  rw [e5]
  simp only [Φb]

/-! ### Trigonometric polynomials -/

/-- **Approximation without increasing the `L²` norm** (partial sums of the Fourier series). -/
theorem tp_bessel {F : Cir → ℂ} (hF : MemLp F 2 (volume : Measure Cir)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (f : ℤ → ℂ), eLpNorm (fun x => F x - tp s f x) 2 (volume : Measure Cir) < ε ∧
      ∑ m ∈ s, ‖f m‖ ^ 2 ≤ ∫ x, ‖F x‖ ^ 2 := by
  rw [vol_haar] at hF ⊢
  have hlim : Filter.Tendsto (fun s : Finset ℤ => ∑ i ∈ s, fourierCoeff (hF.toLp F) i • fourierLp 2 i)
      (SummationFilter.unconditional ℤ).filter (nhds (hF.toLp F)) := hasSum_fourier_series_L2 (hF.toLp F)
  obtain ⟨s, hs⟩ := (hlim.eventually (Metric.eball_mem_nhds (hF.toLp F) hε)).exists
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = fourierCoeff (hF.toLp F) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : C(Cir, ℂ), G = ∑ i ∈ s, c i • fourier i := ⟨_, rfl⟩
  have eG : ∀ x, G x = tp s c x := by
    intro x
    rw [hG, ContinuousMap.sum_apply]
    rfl
  have eL : ∑ i ∈ s, c i • fourierLp 2 i = ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G := by
    rw [hG, map_sum]
    exact sum_congr rfl fun i _ => (map_smul _ _ _).symm
  refine ⟨s, c, ?_, ?_⟩
  · have hs' : edist (∑ i ∈ s, c i • fourierLp 2 i) (hF.toLp F) < ε := by
      rw [hc]
      exact hs
    rw [eL, edist_comm, edist_eq_enorm_sub, Lp.enorm_def] at hs'
    refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hs'
    filter_upwards [Lp.coeFn_sub (hF.toLp F) (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G),
      hF.coeFn_toLp, ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle G] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, eG]
  · have h1 := _root_.sum_le_hasSum s (fun i _ => sq_nonneg ‖fourierCoeff (hF.toLp F) i‖) (hasSum_sq_fourierCoeff (hF.toLp F))
    have h2 : ∫ t : Cir, ‖(hF.toLp F : Cir → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle =
        ∫ t : Cir, ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]
    rw [h2] at h1
    rw [hc]
    exact h1

/-- The integral of a power of a continuous function on the circle. -/
theorem cir_pow {f : Cir → ℂ} (hf : Continuous f) (k : ℕ) : ∫⁻ x, ‖f x‖ₑ ^ k = ENNReal.ofReal (∫ x, ‖f x‖ ^ k) := by
  have hi : Integrable fun x => ‖f x‖ ^ k :=
    (hf.norm.pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The square of the `L²` norm of a trigonometric polynomial. -/
def nsq (s : Finset ℤ) (f : ℤ → ℂ) : ℝ≥0∞ := ENNReal.ofReal (∑ m ∈ s, ‖f m‖ ^ 2)

theorem tp_two (s : Finset ℤ) (f : ℤ → ℂ) : ∫⁻ x, ‖tp s f x‖ₑ ^ 2 = nsq s f := by
  rw [cir_pow (tp_cont s f) 2, parseval]
  rfl

theorem evo_two (s : Finset ℤ) (κ : ℤ) (g : Cir) (f : ℤ → ℂ) : ∫⁻ x, ‖tp s (evo κ g f) x‖ₑ ^ 2 = nsq s f := by
  rw [cir_pow (tp_cont s _) 2, evo_mass, parseval]
  rfl

theorem tp_four (s : Finset ℤ) {κ : ℤ} (hκ : κ ≠ 0) (f : ℤ → ℂ) :
    ∫⁻ g, ∫⁻ x, ‖tp s (evo κ g f) x‖ₑ ^ 4 ≤ 2 * nsq s f ^ 2 := by
  have hj : Integrable (fun p : Cir × Cir => ‖tp s (evo κ p.1 f) p.2‖ ^ 4)
      ((volume : Measure Cir).prod (volume : Measure Cir)) :=
    ((evo_cont s κ f).norm.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : 0 ≤ ∑ m ∈ s, ‖f m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc ∫⁻ g, ∫⁻ x, ‖tp s (evo κ g f) x‖ₑ ^ 4 = ∫⁻ g, ENNReal.ofReal (∫ x, ‖tp s (evo κ g f) x‖ ^ 4) :=
        lintegral_congr fun g => cir_pow (tp_cont s _) 4
    _ = ENNReal.ofReal (∫ g, ∫ x, ‖tp s (evo κ g f) x‖ ^ 4) :=
        (ofReal_integral_eq_lintegral_ofReal hj.integral_prod_left
          (ae_of_all _ fun g => integral_nonneg fun x => pow_nonneg (norm_nonneg _) _)).symm
    _ ≤ ENNReal.ofReal (2 * (∑ m ∈ s, ‖f m‖ ^ 2) ^ 2) := ENNReal.ofReal_le_ofReal (evo_fourth s hκ f)
    _ = 2 * nsq s f ^ 2 := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow h0, ENNReal.ofReal_ofNat]
        rfl

theorem cube_le (x : ℝ≥0∞) : x ^ 3 ≤ x ^ 2 + x ^ 4 := by
  rcases le_total x 1 with h | h
  · exact (pow_le_pow_right_of_le_one' h (by norm_num)).trans le_self_add
  · exact (pow_le_pow_right' h (by norm_num)).trans le_add_self

/-- **The third moment.** -/
theorem tp_cube (s : Finset ℤ) {κ : ℤ} (hκ : κ ≠ 0) (f : ℤ → ℂ) :
    ∫⁻ g, ∫⁻ x, ‖tp s (evo κ g f) x‖ₑ ^ 3 ≤ nsq s f + 2 * nsq s f ^ 2 := by
  calc ∫⁻ g, ∫⁻ x, ‖tp s (evo κ g f) x‖ₑ ^ 3 ≤ ∫⁻ g : Cir, (nsq s f + ∫⁻ x, ‖tp s (evo κ g f) x‖ₑ ^ 4) := by
        refine lintegral_mono fun g => ?_
        show ∫⁻ x, ‖tp s (evo κ g f) x‖ₑ ^ 3 ≤ nsq s f + ∫⁻ x, ‖tp s (evo κ g f) x‖ₑ ^ 4
        rw [← evo_two s κ g f, ← lintegral_add_left ((tp_cont s _).measurable.enorm.pow_const 2)]
        exact lintegral_mono fun x => cube_le _
    _ = nsq s f + ∫⁻ g, ∫⁻ x, ‖tp s (evo κ g f) x‖ₑ ^ 4 := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add_right (tp_four s hκ f) _

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 54–56): the bound for one summation interval

* `clp_cont` — radial clipping is continuous;
* `Ev`, `Gc` — the randomized functions `U_{j,g} F_j`, and the same with the heavy slot clipped at the height `A`;
* `third`, `third_mean` — the mean over `g` of the local `L³` factors of the regular slots;
* **`clip_err`** — the clipping error of one interval for one `g`;
* **`one_poly`** — for trigonometric polynomials, `|area · δ² ∑ w Λ(F)|` is at most the mean of the burst forms over the fast
  torus and `g`, plus the error of the second replacement, plus the clipping error;
* **`one_interval`** — the same for the original form, with the error of the first replacement and of the approximation.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open VonNeumann (Admissible)
open scoped ENNReal Classical

noncomputable section

/-! ### Clipping -/

theorem clp_eq {A : ℝ} (hA : 0 < A) (z : ℂ) : clp A z = ((A / max A ‖z‖ : ℝ) : ℂ) * z := by
  rcases le_or_gt ‖z‖ A with h | h
  · rw [clp_small h, max_eq_left h, div_self hA.ne', Complex.ofReal_one, one_mul]
  · rw [clp_large h, max_eq_right h.le]

theorem clp_cont {A : ℝ} (hA : 0 < A) : Continuous (clp A) := by
  have e : clp A = fun z => ((A / max A ‖z‖ : ℝ) : ℂ) * z := funext (clp_eq hA)
  rw [e]
  have h1 : Continuous fun z : ℂ => A / max A ‖z‖ :=
    continuous_const.div (continuous_const.max continuous_norm) fun z => (lt_max_of_lt_left hA).ne'
  exact (Complex.continuous_ofReal.comp h1).mul continuous_id

theorem clp_enorm {A : ℝ} (hA : 0 < A) (z : ℂ) : ‖clp A z‖ₑ ≤ ‖z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (clp_le_self hA)

theorem clp_sub_enorm {A : ℝ} (hA : 0 < A) (z : ℂ) : ‖z - clp A z‖ₑ ≤ ENNReal.ofReal A⁻¹ * ‖z‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.2 hA.le)]
  exact ENNReal.ofReal_le_ofReal (clp_sub hA)

/-! ### The randomized functions -/

variable {a r D δ μ c A : ℝ} {w : ℝ → ℝ → ℂ} {s : Fin 4 → ℤ → Finset ℤ} {f : Fin 4 → ℤ → ℤ → ℂ}

/-- `U_{j,g} F_j(k, ω)`. -/
def Ev (s : Fin 4 → ℤ → Finset ℤ) (f : Fin 4 → ℤ → ℤ → ℂ) (g : Cir) (j : Fin 4) (k : ℤ) (ω : Cir) : ℂ :=
  tp (s j k) (evo (kap j) g (f j k)) ω

/-- The same functions with the heavy slot clipped. -/
def Gc (A : ℝ) (ho : Option (Fin 4)) (s : Fin 4 → ℤ → Finset ℤ) (f : Fin 4 → ℤ → ℤ → ℂ) (g : Cir) (j : Fin 4) (k : ℤ)
    (ω : Cir) : ℂ := if ho = some j then clp A (Ev s f g j k ω) else Ev s f g j k ω

theorem Ev_cont (g : Cir) (j : Fin 4) (k : ℤ) : Continuous (Ev s f g j k) := tp_cont _ _

theorem Gc_cont (hA : 0 < A) (ho : Option (Fin 4)) (g : Cir) (j : Fin 4) (k : ℤ) : Continuous (Gc A ho s f g j k) := by
  by_cases h : ho = some j
  · have e : Gc A ho s f g j k = fun ω => clp A (Ev s f g j k ω) := funext fun ω => if_pos h
    rw [e]
    exact (clp_cont hA).comp (Ev_cont g j k)
  · have e : Gc A ho s f g j k = Ev s f g j k := funext fun ω => if_neg h
    rw [e]
    exact Ev_cont g j k

theorem Gc_le (hA : 0 < A) (ho : Option (Fin 4)) (g : Cir) (j : Fin 4) (k : ℤ) (ω : Cir) :
    ‖Gc A ho s f g j k ω‖ₑ ≤ ‖Ev s f g j k ω‖ₑ := by
  unfold Gc
  by_cases h : ho = some j
  · rw [if_pos h]
    exact clp_enorm hA _
  · rw [if_neg h]

/-- The mass `m_j(k)`. -/
def ms (s : Fin 4 → ℤ → Finset ℤ) (f : Fin 4 → ℤ → ℤ → ℂ) (j : Fin 4) (k : ℤ) : ℝ≥0∞ := nsq (s j k) (f j k)

theorem Ev_mass (g : Cir) (j : Fin 4) (k : ℤ) : ∫⁻ ω, ‖Ev s f g j k ω‖ₑ ^ 2 = ms s f j k := evo_two _ _ g _

theorem Gc_mass (hA : 0 < A) (ho : Option (Fin 4)) (g : Cir) (j : Fin 4) (k : ℤ) :
    ∫⁻ ω, ‖Gc A ho s f g j k ω‖ₑ ^ 2 ≤ ms s f j k := by
  rw [← Ev_mass g j k]
  exact lintegral_mono fun ω => pow_le_pow_left' (Gc_le hA ho g j k ω) 2

theorem ms_ne (j : Fin 4) (k : ℤ) : ms s f j k ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The sampled form. -/
def smf (a r δ : ℝ) (w : ℝ → ℝ → ℂ) (F : Fin 4 → ℤ → Cir → ℂ) : ℂ := ∑ n ∈ box a r δ, ctr w δ n * lam F n

/-- **The sampled form is unchanged by the randomization.** -/
theorem smf_evo (g : Cir) : smf a r δ w (Ev s f g) = smf a r δ w fun j k => tp (s j k) (f j k) := by
  unfold smf
  refine sum_congr rfl fun n _ => ?_
  rw [show lam (Ev s f g) n = lam (fun j k => tp (s j k) (f j k)) n from lam_evo s f g n]

/-! ### The clipping error -/

/-- The local `L³` factor of the slot `j`. -/
def third (c δ : ℝ) (J : Set ℝ) (s : Fin 4 → ℤ → Finset ℤ) (f : Fin 4 → ℤ → ℤ → ℂ) (j : Fin 4) (g : Cir) : ℝ≥0∞ :=
  ∑' k, rst c δ J (fun k => ∫⁻ ω, ‖Ev s f g j k ω‖ₑ ^ 3) k

theorem cube_meas (j : Fin 4) (k : ℤ) : Measurable fun g : Cir => ∫⁻ ω, ‖Ev s f g j k ω‖ₑ ^ 3 := by
  have h : Measurable fun p : Cir × Cir => ‖tp (s j k) (evo (kap j) p.1 (f j k)) p.2‖ₑ ^ 3 :=
    (evo_cont (s j k) (kap j) (f j k)).measurable.enorm.pow_const 3
  exact h.lintegral_prod_right'

theorem rst_meas {J : Set ℝ} {X : Cir → ℤ → ℝ≥0∞} (h : ∀ k, Measurable fun g => X g k) (k : ℤ) :
    Measurable fun g => rst c δ J (X g) k := by
  unfold rst
  by_cases hk : Meets c δ J k
  · simp only [if_pos hk]
    exact h k
  · simp only [if_neg hk]
    exact measurable_const

theorem third_meas (J : Set ℝ) (j : Fin 4) : Measurable (third c δ J s f j) :=
  Measurable.ennreal_tsum fun k => rst_meas (X := fun g k => ∫⁻ ω, ‖Ev s f g j k ω‖ₑ ^ 3) (fun k => cube_meas j k) k

/-- **The mean of the local `L³` factors.** -/
theorem third_mean (J : Set ℝ) (j : Fin 4) :
    ∫⁻ g, third c δ J s f j g ≤ ∑' k, rst c δ J (fun k => ms s f j k + 2 * ms s f j k ^ 2) k := by
  unfold third
  rw [lintegral_tsum fun k =>
    (rst_meas (X := fun g k => ∫⁻ ω, ‖Ev s f g j k ω‖ₑ ^ 3) (fun k => cube_meas j k) k).aemeasurable]
  refine ENNReal.tsum_le_tsum fun k => ?_
  unfold rst
  by_cases hk : Meets c δ J k
  · simp only [if_pos hk]
    exact tp_cube (s j k) (kap_ne j) (f j k)
  · refine le_trans (le_of_eq ?_) zero_le
    simp only [if_neg hk, lintegral_zero]

/-- The clipping error for one `g`; it is zero if no slot is heavy. -/
def cer (A c δ : ℝ) (J : Set ℝ) (ho : Option (Fin 4)) (s : Fin 4 → ℤ → Finset ℤ) (f : Fin 4 → ℤ → ℤ → ℂ) (g : Cir) :
    ℝ≥0∞ :=
  match ho with
  | none => 0
  | some b => ENNReal.ofReal A⁻¹ * (∑' k, rst c δ J (ms s f b) k) * ∏ j ∈ univ.erase b, third c δ J s f j g ^ (1 / 3 : ℝ)

/-- The mean of the clipping error. -/
def cmn (A c δ : ℝ) (J : Set ℝ) (ho : Option (Fin 4)) (s : Fin 4 → ℤ → Finset ℤ) (f : Fin 4 → ℤ → ℤ → ℂ) : ℝ≥0∞ :=
  match ho with
  | none => 0
  | some b => ENNReal.ofReal A⁻¹ * (∑' k, rst c δ J (ms s f b) k) *
      ∏ j ∈ univ.erase b, (∑' k, rst c δ J (fun k => ms s f j k + 2 * ms s f j k ^ 2) k) ^ (1 / 3 : ℝ)

theorem cer_meas (J : Set ℝ) (ho : Option (Fin 4)) : Measurable (cer A c δ J ho s f) := by
  cases ho with
  | none => exact measurable_const
  | some b =>
    exact (Finset.measurable_prod _ fun j _ => (third_meas J j).pow_const _).const_mul _

/-- Hölder's inequality in `g` for the three regular slots. -/
theorem cer_mean (J : Set ℝ) (ho : Option (Fin 4)) : ∫⁻ g, cer A c δ J ho s f g ≤ cmn A c δ J ho s f := by
  cases ho with
  | none =>
    show ∫⁻ _ : Cir, (0 : ℝ≥0∞) ≤ 0
    rw [lintegral_zero]
  | some b =>
    have hc : (univ.erase b : Finset (Fin 4)).card = 3 := by
      rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
    have h3 : (0 : ℝ) ≤ 1 / 3 := by norm_num
    have hsum : ∑ _j ∈ univ.erase b, (1 / 3 : ℝ) = 1 := by
      rw [sum_const, hc]
      norm_num
    have mprod : Measurable fun g => ∏ j ∈ univ.erase b, third c δ J s f j g ^ (1 / 3 : ℝ) :=
      Finset.measurable_prod _ fun j _ => (third_meas J j).pow_const _
    show ∫⁻ g, ENNReal.ofReal A⁻¹ * (∑' k, rst c δ J (ms s f b) k) * ∏ j ∈ univ.erase b, third c δ J s f j g ^ (1 / 3 : ℝ) ≤
      ENNReal.ofReal A⁻¹ * (∑' k, rst c δ J (ms s f b) k) *
        ∏ j ∈ univ.erase b, (∑' k, rst c δ J (fun k => ms s f j k + 2 * ms s f j k ^ 2) k) ^ (1 / 3 : ℝ)
    rw [lintegral_const_mul _ mprod]
    refine mul_le_mul_right ?_ _
    refine (ENNReal.lintegral_prod_norm_pow_le (univ.erase b) (f := fun j g => third c δ J s f j g)
      (p := fun _ => (1 / 3 : ℝ)) (fun j _ => (third_meas J j).aemeasurable) hsum fun _ _ => h3).trans ?_
    exact Finset.prod_le_prod fun j _ => ENNReal.rpow_le_rpow (third_mean J j) h3

/-- **The clipping error of one interval.** -/
theorem clip_err (hA : 0 < A) (hδ : 0 < δ) (hc : 0 < c) (hs : Marg a r μ w) (hD : ∀ x t, ‖w x t‖ ≤ D)
    (ho : Option (Fin 4)) (g : Cir) :
    ‖smf a r δ w (Ev s f g) - smf a r δ w (Gc A ho s f g)‖ₑ ≤
      ENNReal.ofReal D * cer A c δ (core a r μ δ) ho s f g := by
  cases ho with
  | none =>
    have e : Gc A none s f g = Ev s f g := by
      funext j k ω
      exact if_neg (by simp)
    rw [e, sub_self, enorm_zero]
    exact zero_le
  | some b =>
    have hf : ∀ j k, ∫⁻ ω, ‖Ev s f g j k ω‖ₑ ^ 2 ≠ ⊤ := fun j k => by
      rw [Ev_mass]
      exact ms_ne j k
    have hf' : ∀ j k, ∫⁻ ω, ‖Gc A (some b) s f g j k ω‖ₑ ^ 2 ≠ ⊤ := fun j k =>
      ((Gc_mass hA (some b) g j k).trans_lt (ms_ne j k).lt_top).ne
    have hne : ∀ j ≠ b, Gc A (some b) s f g j = Ev s f g j := by
      intro j hj
      funext k ω
      refine if_neg fun h => hj ?_
      exact (Option.some.inj h).symm
    refine (lam_sub_three hδ hc hs hD (box a r δ) (fun j k => (Ev_cont g j k).measurable)
      (fun j k => (Gc_cont hA (some b) g j k).measurable) hf hf' b hne).trans (mul_le_mul_right ?_ _)
    show (∑' k, rst c δ (core a r μ δ) (fun k => ∫⁻ ω, ‖Ev s f g b k ω - Gc A (some b) s f g b k ω‖ₑ) k) *
        ∏ j ∈ univ.erase b, third c δ (core a r μ δ) s f j g ^ (1 / 3 : ℝ) ≤
      ENNReal.ofReal A⁻¹ * (∑' k, rst c δ (core a r μ δ) (ms s f b) k) *
        ∏ j ∈ univ.erase b, third c δ (core a r μ δ) s f j g ^ (1 / 3 : ℝ)
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    unfold rst
    by_cases hk : Meets c δ (core a r μ δ) k
    · rw [if_pos hk, if_pos hk, ← Ev_mass g b k, ← lintegral_const_mul _ ((Ev_cont g b k).measurable.enorm.pow_const 2)]
      refine lintegral_mono fun ω => ?_
      have e : Gc A (some b) s f g b k ω = clp A (Ev s f g b k ω) := if_pos rfl
      rw [e]
      exact clp_sub_enorm hA _
    · rw [if_neg hk, if_neg hk, mul_zero]

/-! ### One interval, for trigonometric polynomials -/

/-- The burst form for one `g` and one point of the fast torus. -/
def bfm (c δ : ℝ) (w : ℝ → ℝ → ℂ) (G : Fin 4 → ℤ → Cir → ℂ) (p : Cir × Cir) : ℂ :=
  ∫ q : ℝ × ℝ, w q.1 q.2 * ∏ j, brs c δ (fun n => G j n (tj j p)) (yj j q)

/-- **The bound for one interval**, for trigonometric polynomials. -/
theorem one_poly (hr : 0 < r) (hD : 0 ≤ D) (hw : Admissible a r D w) (hδ : 0 < δ) (hμ : 4 * δ < μ) (hs : Marg a r μ w)
    (hc0 : 0 < c) (hc : c ≤ 1 / 20) (hA : 0 < A) (ho : Option (Fin 4)) {B : Finset ℤ} (hB : ∀ j, ∀ k ∉ B, s j k = ∅) :
    ENNReal.ofReal (ar c * δ ^ 2) * ‖smf a r δ w fun j k => tp (s j k) (f j k)‖ₑ ≤
      (∫⁻ g, ∫⁻ p, ‖bfm c δ w (Gc A ho s f g) p‖ₑ) +
        (ENNReal.ofReal (6 * D * (δ / r)) *
          ∏ j, (ENNReal.ofReal (2 * c * δ) * ∑' k, rst c δ (core a r μ δ) (ms s f j) k) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (ar c * δ ^ 2) * (ENNReal.ofReal D * cmn A c δ (core a r μ δ) ho s f)) := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0∞, V = ENNReal.ofReal (6 * D * (δ / r)) *
    ∏ j, (ENNReal.ofReal (2 * c * δ) * ∑' k, rst c δ (core a r μ δ) (ms s f j) k) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ar c * δ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (ar_pos hc0).le (sq_nonneg _)
  rw [← hV, ← hK]
  have hz : ∀ g j, ∀ k ∉ B, ∀ ω, Gc A ho s f g j k ω = 0 := by
    intro g j k hk ω
    have h0 : Ev s f g j k ω = 0 := by
      unfold Ev tp
      rw [hB j k hk, sum_empty]
    have h1 := Gc_le (s := s) (f := f) hA ho g j k ω
    rw [h0, enorm_zero] at h1
    exact enorm_eq_zero.1 (le_antisymm h1 zero_le)
  have key : ∀ g : Cir, ENNReal.ofReal K * ‖smf a r δ w fun j k => tp (s j k) (f j k)‖ₑ ≤
      (∫⁻ p, ‖bfm c δ w (Gc A ho s f g) p‖ₑ) +
        (V + ENNReal.ofReal K * (ENNReal.ofReal D * cer A c δ (core a r μ δ) ho s f g)) := by
    intro g
    have h1 := clip_err (s := s) (f := f) hA hδ hc0 hs (fun x t => hw.b0 (x, t)) ho g
    have h2 := burst_avg hr hD hw hδ hμ hs hc (Gc_cont (s := s) (f := f) hA ho g) (hz g)
    have h3 : ‖((K : ℝ) : ℂ) * smf a r δ w (Gc A ho s f g)‖ₑ ≤ (∫⁻ p, ‖bfm c δ w (Gc A ho s f g) p‖ₑ) + V := by
      rw [hK]
      refine h2.trans (add_le_add_right ?_ _)
      rw [hV]
      refine mul_le_mul_right (Finset.prod_le_prod fun j _ => ENNReal.rpow_le_rpow (mul_le_mul_right ?_ _) (by norm_num)) _
      exact ENNReal.tsum_le_tsum fun k => rst_mono _ (fun k => Gc_mass hA ho g j k) k
    have h4 : ‖((K : ℝ) : ℂ)‖ₑ = ENNReal.ofReal K := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hK0]
    rw [enorm_mul, h4] at h3
    rw [← smf_evo g]
    have h5 : ‖smf a r δ w (Ev s f g)‖ₑ ≤ ‖smf a r δ w (Gc A ho s f g)‖ₑ +
        ENNReal.ofReal D * cer A c δ (core a r μ δ) ho s f g := by
      have e : smf a r δ w (Ev s f g) = smf a r δ w (Gc A ho s f g) +
          (smf a r δ w (Ev s f g) - smf a r δ w (Gc A ho s f g)) := (add_sub_cancel _ _).symm
      calc ‖smf a r δ w (Ev s f g)‖ₑ = ‖smf a r δ w (Gc A ho s f g) +
            (smf a r δ w (Ev s f g) - smf a r δ w (Gc A ho s f g))‖ₑ := by rw [← e]
        _ ≤ ‖smf a r δ w (Gc A ho s f g)‖ₑ + ‖smf a r δ w (Ev s f g) - smf a r δ w (Gc A ho s f g)‖ₑ := enorm_add_le _ _
        _ ≤ _ := add_le_add_right h1 _
    calc ENNReal.ofReal K * ‖smf a r δ w (Ev s f g)‖ₑ ≤ ENNReal.ofReal K * (‖smf a r δ w (Gc A ho s f g)‖ₑ +
          ENNReal.ofReal D * cer A c δ (core a r μ δ) ho s f g) := mul_le_mul_right h5 _
      _ = ENNReal.ofReal K * ‖smf a r δ w (Gc A ho s f g)‖ₑ +
          ENNReal.ofReal K * (ENNReal.ofReal D * cer A c δ (core a r μ δ) ho s f g) := mul_add _ _ _
      _ ≤ _ := by
          rw [← add_assoc]
          exact add_le_add_left h3 _
  have mY : Measurable fun g => ENNReal.ofReal K * (ENNReal.ofReal D * cer A c δ (core a r μ δ) ho s f g) :=
    ((cer_meas (core a r μ δ) ho).const_mul _).const_mul _
  calc ENNReal.ofReal K * ‖smf a r δ w fun j k => tp (s j k) (f j k)‖ₑ
      = ∫⁻ _ : Cir, ENNReal.ofReal K * ‖smf a r δ w fun j k => tp (s j k) (f j k)‖ₑ := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ g, ((∫⁻ p, ‖bfm c δ w (Gc A ho s f g) p‖ₑ) +
          (V + ENNReal.ofReal K * (ENNReal.ofReal D * cer A c δ (core a r μ δ) ho s f g))) := lintegral_mono key
    _ = (∫⁻ g, ∫⁻ p, ‖bfm c δ w (Gc A ho s f g) p‖ₑ) +
          ∫⁻ g, (V + ENNReal.ofReal K * (ENNReal.ofReal D * cer A c δ (core a r μ δ) ho s f g)) :=
        lintegral_add_right _ (measurable_const.add mY)
    _ = (∫⁻ g, ∫⁻ p, ‖bfm c δ w (Gc A ho s f g) p‖ₑ) +
          (V + ENNReal.ofReal K * (ENNReal.ofReal D * ∫⁻ g, cer A c δ (core a r μ δ) ho s f g)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ ((cer_meas (core a r μ δ) ho).const_mul _), lintegral_const_mul _ (cer_meas _ ho)]
    _ ≤ _ := add_le_add_right (add_le_add_right (mul_le_mul_right (mul_le_mul_right (cer_mean _ ho) _) _) _) _

/-! ### One interval, for the original inputs -/

/-- The error of the approximation by trigonometric polynomials. -/
def aer (c δ : ℝ) (J : Set ℝ) (F F' : Fin 4 → ℤ → Cir → ℂ) : ℝ≥0∞ :=
  ∑ i, ∏ j, (if j = i then tm c δ J (fun k ω => F j k ω - F' j k ω) else tm c δ J (F j) + tm c δ J (F' j)) ^ (1 / 2 : ℝ)

/-- **The bound for one summation interval.** -/
theorem one_interval (hr : 0 < r) (hD : 0 ≤ D) (hw : Admissible a r D w) (hδ : 0 < δ) (hμ : 4 * δ < μ) (hs : Marg a r μ w)
    (hc0 : 0 < c) (hc : c ≤ 1 / 20) (hA : 0 < A) (ho : Option (Fin 4)) {B : Finset ℤ} (hB : ∀ j, ∀ k ∉ B, s j k = ∅)
    {z : Fin 4 → ℝ → ℂ} (hz : ∀ j, Measurable (z j)) (hf : ∀ j, ∫⁻ y, ‖z j y‖ₑ ^ 2 ≠ ⊤) :
    ‖∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, z j (yj j p)‖ₑ ≤
      ENNReal.ofReal (6 * D * (δ / r)) * ∏ j, (∫⁻ y in core a r μ δ, ‖z j y‖ₑ ^ 2) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (256 * δ ^ 2) * (ENNReal.ofReal D *
          aer c δ (core a r μ δ) (fun j => lft (z j) δ j) fun j k => tp (s j k) (f j k)) +
        ENNReal.ofReal (256 / ar c) * ((∫⁻ g, ∫⁻ p, ‖bfm c δ w (Gc A ho s f g) p‖ₑ) +
          (ENNReal.ofReal (6 * D * (δ / r)) *
            ∏ j, (ENNReal.ofReal (2 * c * δ) * ∑' k, rst c δ (core a r μ δ) (ms s f j) k) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (ar c * δ ^ 2) * (ENNReal.ofReal D * cmn A c δ (core a r μ δ) ho s f))) := by
  have har := ar_pos hc0
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → ℤ → Cir → ℂ, L = fun j => lft (z j) δ j := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → ℤ → Cir → ℂ, P = fun j k => tp (s j k) (f j k) := ⟨_, rfl⟩
  have h1 := slow_fast hr hD hw hδ hμ hs hz hf
  have h3 := one_poly (s := s) (f := f) hr hD hw hδ hμ hs hc0 hc hA ho hB
  have mL : ∀ j k, Measurable (L j k) := fun j k => by
    rw [hL]
    exact lft_meas (hz j) δ j k
  have mP : ∀ j k, Measurable (P j k) := fun j k => by
    rw [hP]
    exact (tp_cont _ _).measurable
  have fL : ∀ j k, ∫⁻ ω, ‖L j k ω‖ₑ ^ 2 ≠ ⊤ := fun j k => by
    rw [hL]
    refine ((lift_mass hδ (hz j) j k).trans_lt ?_).ne
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral _ _).trans_lt (hf j).lt_top)
  have fP : ∀ j k, ∫⁻ ω, ‖P j k ω‖ₑ ^ 2 ≠ ⊤ := fun j k => by
    rw [hP]
    show ∫⁻ ω, ‖tp (s j k) (f j k) ω‖ₑ ^ 2 ≠ ⊤
    rw [tp_two]
    exact ENNReal.ofReal_ne_top
  have h2 : ‖smf a r δ w L - smf a r δ w P‖ₑ ≤ ENNReal.ofReal D * aer c δ (core a r μ δ) L P :=
    lam_sub_two hδ hc0 hs (fun x t => hw.b0 (x, t)) (box a r δ) mL mP fL fP
  rw [← hL, ← hP]
  rw [← hP] at h3
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = ∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, z j (yj j p) := ⟨_, rfl⟩
  have h1' : ‖X - ((256 * δ ^ 2 : ℝ) : ℂ) * smf a r δ w L‖ₑ ≤
      ENNReal.ofReal (6 * D * (δ / r)) * ∏ j, (∫⁻ y in core a r μ δ, ‖z j y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [hX, hL]
    exact h1
  rw [← hX]
  have hq : ‖((256 * δ ^ 2 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (256 * δ ^ 2) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have e : X = (X - ((256 * δ ^ 2 : ℝ) : ℂ) * smf a r δ w L) +
      ((256 * δ ^ 2 : ℝ) : ℂ) * (smf a r δ w L - smf a r δ w P) + ((256 * δ ^ 2 : ℝ) : ℂ) * smf a r δ w P := by ring
  have hscale : ENNReal.ofReal (256 * δ ^ 2) = ENNReal.ofReal (256 / ar c) * ENNReal.ofReal (ar c * δ ^ 2) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) har.le)]
    rw [← mul_assoc, div_mul_cancel₀ _ har.ne']
  calc ‖X‖ₑ = ‖(X - ((256 * δ ^ 2 : ℝ) : ℂ) * smf a r δ w L) +
        ((256 * δ ^ 2 : ℝ) : ℂ) * (smf a r δ w L - smf a r δ w P) + ((256 * δ ^ 2 : ℝ) : ℂ) * smf a r δ w P‖ₑ := by
        rw [← e]
    _ ≤ ‖X - ((256 * δ ^ 2 : ℝ) : ℂ) * smf a r δ w L‖ₑ +
          ‖((256 * δ ^ 2 : ℝ) : ℂ) * (smf a r δ w L - smf a r δ w P)‖ₑ + ‖((256 * δ ^ 2 : ℝ) : ℂ) * smf a r δ w P‖ₑ :=
        (enorm_add_le _ _).trans (add_le_add_left (enorm_add_le _ _) _)
    _ ≤ _ := by
        refine add_le_add (add_le_add h1' ?_) ?_
        · rw [enorm_mul, hq]
          exact mul_le_mul_right h2 _
        · rw [enorm_mul, hq, hscale, mul_assoc]
          exact mul_le_mul_right h3 _

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (p. 55): Minkowski's inequality in the random signs

"Minkowski and the pointwise sign moment hypothesis give, for every needed finite `a`,
`(E_σ ‖F_j^σ(n,·)‖₂^a)^{1/a} ≤ C_a e_j(n)`."

The exponents needed are `a = 4` and `a = 8`; in terms of the squared norms they are the second and the fourth moments.

* `mink_two`, `mink_four` — `‖∫ u(σ, y) dy‖_{L^p_σ} ≤ ∫ ‖u(·, y)‖_{L^p_σ} dy` for `p = 2, 4`;
* **`mass_two`**, **`mass_four`** — if `E u(σ,y)^p ≤ (C U(y))^p` at every `y`, then `E (∫ u)^p ≤ (C ∫ U)^p`;
* **`holder_four`** — `E ∏_j X_j^{1/2} ≤ ∏_j (E X_j²)^{1/4}`, Hölder's inequality in the shared random variable.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open scoped ENNReal

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [SFinite P] {ν : Measure Y} [SFinite ν]

/-- The Cauchy–Schwarz inequality. -/
theorem cs_two {X X' : Ω → ℝ≥0∞} (hX : Measurable X) (hX' : Measurable X') :
    ∫⁻ σ, X σ * X' σ ∂P ≤ (∫⁻ σ, X σ ^ 2 ∂P) ^ (1 / 2 : ℝ) * (∫⁻ σ, X' σ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hX.aemeasurable hX'.aemeasurable
  have h' : ∫⁻ σ, X σ * X' σ ∂P ≤
      (∫⁻ σ, X σ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ σ, X' σ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := h
  simpa only [ENNReal.rpow_two] using h'

/-- **Minkowski's inequality for `p = 2`.** -/
theorem mink_two {u : Ω → Y → ℝ≥0∞} (hu : Measurable (Function.uncurry u)) :
    ∫⁻ σ, ((∫⁻ y, u σ y ∂ν) ^ 2) ∂P ≤ (∫⁻ y, (∫⁻ σ, u σ y ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂ν) ^ 2 := by
  obtain ⟨R, hR⟩ : ∃ R : Y → ℝ≥0∞, R = fun y => (∫⁻ σ, u σ y ^ 2 ∂P) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have mx : ∀ y, Measurable fun σ => u σ y := fun y => hu.comp measurable_prodMk_right
  have my : ∀ σ, Measurable (u σ) := fun σ => hu.comp measurable_prodMk_left
  have mR : Measurable R := by
    rw [hR]
    have h1 : Measurable fun p : Y × Ω => u p.2 p.1 ^ 2 := (hu.comp measurable_swap).pow_const 2
    exact h1.lintegral_prod_right'.pow_const _
  have mI : Measurable fun σ => ∫⁻ y, u σ y ∂ν := hu.lintegral_prod_right'
  have e1 : ∀ σ, (∫⁻ y, u σ y ∂ν) ^ 2 = ∫⁻ y, u σ y * ∫⁻ y', u σ y' ∂ν ∂ν := by
    intro σ
    rw [lintegral_mul_const _ (my σ), sq]
  have m1 : Measurable (Function.uncurry fun (σ : Ω) (y : Y) => u σ y * ∫⁻ y', u σ y' ∂ν) :=
    hu.mul (mI.comp measurable_fst)
  -- for fixed `y`
  have h1 : ∀ y, ∫⁻ σ, u σ y * ∫⁻ y', u σ y' ∂ν ∂P ≤ R y * ∫⁻ y', R y' ∂ν := by
    intro y
    have m2 : Measurable (Function.uncurry fun (σ : Ω) (y' : Y) => u σ y * u σ y') :=
      ((mx y).comp measurable_fst).mul hu
    calc ∫⁻ σ, u σ y * ∫⁻ y', u σ y' ∂ν ∂P = ∫⁻ σ, ∫⁻ y', u σ y * u σ y' ∂ν ∂P :=
          lintegral_congr fun σ => (lintegral_const_mul _ (my σ)).symm
      _ = ∫⁻ y', ∫⁻ σ, u σ y * u σ y' ∂P ∂ν := lintegral_lintegral_swap m2.aemeasurable
      _ ≤ ∫⁻ y', R y * R y' ∂ν := by
          refine lintegral_mono fun y' => ?_
          rw [hR]
          exact cs_two (mx y) (mx y')
      _ = R y * ∫⁻ y', R y' ∂ν := lintegral_const_mul _ mR
  calc ∫⁻ σ, ((∫⁻ y, u σ y ∂ν) ^ 2) ∂P = ∫⁻ σ, ∫⁻ y, u σ y * ∫⁻ y', u σ y' ∂ν ∂ν ∂P := lintegral_congr e1
    _ = ∫⁻ y, ∫⁻ σ, u σ y * ∫⁻ y', u σ y' ∂ν ∂P ∂ν := lintegral_lintegral_swap m1.aemeasurable
    _ ≤ ∫⁻ y, R y * ∫⁻ y', R y' ∂ν ∂ν := lintegral_mono h1
    _ = (∫⁻ y, R y ∂ν) ^ 2 := by rw [lintegral_mul_const _ mR, sq]
    _ = (∫⁻ y, (∫⁻ σ, u σ y ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂ν) ^ 2 := by rw [hR]

/-- **Minkowski's inequality for `p = 4`**, from the case `p = 2` on the product space. -/
theorem mink_four {u : Ω → Y → ℝ≥0∞} (hu : Measurable (Function.uncurry u)) :
    ∫⁻ σ, ((∫⁻ y, u σ y ∂ν) ^ 4) ∂P ≤ (∫⁻ y, (∫⁻ σ, u σ y ^ 4 ∂P) ^ (1 / 4 : ℝ) ∂ν) ^ 4 := by
  have my : ∀ σ, Measurable (u σ) := fun σ => hu.comp measurable_prodMk_left
  have mx : ∀ y, Measurable fun σ => u σ y := fun y => hu.comp measurable_prodMk_right
  have m1 : Measurable (Function.uncurry fun (σ : Ω) (q : Y × Y) => u σ q.1 * u σ q.2) :=
    (hu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have mR : Measurable fun y => (∫⁻ σ, u σ y ^ 4 ∂P) ^ (1 / 4 : ℝ) := by
    have h1 : Measurable fun p : Y × Ω => u p.2 p.1 ^ 4 := (hu.comp measurable_swap).pow_const 4
    exact h1.lintegral_prod_right'.pow_const _
  have e1 : ∀ σ, (∫⁻ y, u σ y ∂ν) ^ 4 = (∫⁻ q : Y × Y, u σ q.1 * u σ q.2 ∂(ν.prod ν)) ^ 2 := by
    intro σ
    rw [lintegral_prod_mul (my σ).aemeasurable (my σ).aemeasurable]
    ring
  have h1 : ∀ q : Y × Y, (∫⁻ σ, (u σ q.1 * u σ q.2) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      (∫⁻ σ, u σ q.1 ^ 4 ∂P) ^ (1 / 4 : ℝ) * (∫⁻ σ, u σ q.2 ^ 4 ∂P) ^ (1 / 4 : ℝ) := by
    intro q
    have h2 := cs_two (P := P) ((mx q.1).pow_const 2) ((mx q.2).pow_const 2)
    have e2 : ∀ x : ℝ≥0∞, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
    simp only [e2, ← mul_pow] at h2
    have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h3
    have e3 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
    rwa [e3] at h3
  calc ∫⁻ σ, ((∫⁻ y, u σ y ∂ν) ^ 4) ∂P = ∫⁻ σ, ((∫⁻ q : Y × Y, u σ q.1 * u σ q.2 ∂(ν.prod ν)) ^ 2) ∂P := lintegral_congr e1
    _ ≤ (∫⁻ q : Y × Y, (∫⁻ σ, (u σ q.1 * u σ q.2) ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂(ν.prod ν)) ^ 2 := mink_two m1
    _ ≤ (∫⁻ q : Y × Y, (∫⁻ σ, u σ q.1 ^ 4 ∂P) ^ (1 / 4 : ℝ) * (∫⁻ σ, u σ q.2 ^ 4 ∂P) ^ (1 / 4 : ℝ) ∂(ν.prod ν)) ^ 2 :=
        pow_le_pow_left' (lintegral_mono h1) 2
    _ = (∫⁻ y, (∫⁻ σ, u σ y ^ 4 ∂P) ^ (1 / 4 : ℝ) ∂ν) ^ 4 := by
        rw [lintegral_prod_mul (f := fun y => (∫⁻ σ, u σ y ^ 4 ∂P) ^ (1 / 4 : ℝ))
          (g := fun y => (∫⁻ σ, u σ y ^ 4 ∂P) ^ (1 / 4 : ℝ)) mR.aemeasurable mR.aemeasurable]
        ring

/-- **The second moment of a mass.** -/
theorem mass_two {u : Ω → Y → ℝ≥0∞} (hu : Measurable (Function.uncurry u)) {U : Y → ℝ≥0∞} (hU : Measurable U) {C : ℝ≥0∞}
    (h : ∀ y, ∫⁻ σ, u σ y ^ 2 ∂P ≤ (C * U y) ^ 2) :
    ∫⁻ σ, ((∫⁻ y, u σ y ∂ν) ^ 2) ∂P ≤ (C * ∫⁻ y, U y ∂ν) ^ 2 := by
  refine (mink_two hu).trans (pow_le_pow_left' ?_ 2)
  rw [← lintegral_const_mul _ hU]
  refine lintegral_mono fun y => ?_
  refine (ENNReal.rpow_le_rpow (h y) (by norm_num)).trans (le_of_eq (root_two _))

/-- **The fourth moment of a mass.** -/
theorem mass_four {u : Ω → Y → ℝ≥0∞} (hu : Measurable (Function.uncurry u)) {U : Y → ℝ≥0∞} (hU : Measurable U) {C : ℝ≥0∞}
    (h : ∀ y, ∫⁻ σ, u σ y ^ 4 ∂P ≤ (C * U y) ^ 4) :
    ∫⁻ σ, ((∫⁻ y, u σ y ∂ν) ^ 4) ∂P ≤ (C * ∫⁻ y, U y ∂ν) ^ 4 := by
  refine (mink_four hu).trans (pow_le_pow_left' ?_ 4)
  rw [← lintegral_const_mul _ hU]
  refine lintegral_mono fun y => ?_
  refine (ENNReal.rpow_le_rpow (h y) (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Hölder's inequality with four equal exponents.** -/
theorem holder_four {X : Fin 4 → Ω → ℝ≥0∞} (hX : ∀ j, Measurable (X j)) :
    ∫⁻ σ, ∏ j, X j σ ^ (1 / 2 : ℝ) ∂P ≤ ∏ j, (∫⁻ σ, X j σ ^ 2 ∂P) ^ (1 / 4 : ℝ) := by
  have e : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) = (x ^ 2) ^ (1 / 4 : ℝ) := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsum : ∑ _j : Fin 4, (1 / 4 : ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin]
    norm_num
  have h1 : ∫⁻ σ, ∏ j, X j σ ^ (1 / 2 : ℝ) ∂P = ∫⁻ σ, ∏ j, (X j σ ^ 2) ^ (1 / 4 : ℝ) ∂P :=
    lintegral_congr fun σ => prod_congr rfl fun j _ => e _
  rw [h1]
  exact ENNReal.lintegral_prod_norm_pow_le univ (f := fun j σ => X j σ ^ 2) (p := fun _ => (1 / 4 : ℝ))
    (fun j _ => ((hX j).pow_const 2).aemeasurable) hsum fun _ _ => by norm_num

/-- **The product of four random masses**: `E ∏ (∫ u_j)^{1/2} ≤ C² ∏ (∫ U_j)^{1/2}`. -/
theorem mass_prod {u : Fin 4 → Ω → Y → ℝ≥0∞} (hu : ∀ j, Measurable (Function.uncurry (u j))) {U : Fin 4 → Y → ℝ≥0∞}
    (hU : ∀ j, Measurable (U j)) {C : ℝ≥0∞} (h : ∀ j y, ∫⁻ σ, u j σ y ^ 2 ∂P ≤ (C * U j y) ^ 2) :
    ∫⁻ σ, (∏ j, (∫⁻ y, u j σ y ∂ν) ^ (1 / 2 : ℝ)) ∂P ≤ C ^ 2 * ∏ j, (∫⁻ y, U j y ∂ν) ^ (1 / 2 : ℝ) := by
  have hm : ∀ j, Measurable fun σ => ∫⁻ y, u j σ y ∂ν := fun j => (hu j).lintegral_prod_right'
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have e4 : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have eC : (C ^ (1 / 2 : ℝ)) ^ 4 = C ^ 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]
    norm_num
  refine (holder_four hm).trans ?_
  calc ∏ j, (∫⁻ σ, ((∫⁻ y, u j σ y ∂ν) ^ 2) ∂P) ^ (1 / 4 : ℝ) ≤ ∏ j, C ^ (1 / 2 : ℝ) * (∫⁻ y, U j y ∂ν) ^ (1 / 2 : ℝ) := by
        refine Finset.prod_le_prod fun j _ => ?_
        refine (ENNReal.rpow_le_rpow (mass_two (hu j) (hU j) (h j)) (by norm_num)).trans (le_of_eq ?_)
        rw [e4, ENNReal.mul_rpow_of_nonneg _ _ half]
    _ = C ^ 2 * ∏ j, (∫⁻ y, U j y ∂ν) ^ (1 / 2 : ℝ) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, eC]

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 54–55): the local masses of the sampled functions, and the approximation

* `win_sub`, `rst_win` — "all the required windows are inside `I`": the windows of the used indices have total mass at most
  `16 ∫_I`;
* `emass`, `lft_emass` — the mass `e(k)` on one window;
* **`mass_sum`** — `∑_k m_j(k) ≤ δ⁻¹ ∫_I |z_j|²` over the used indices;
* `aer_le`, **`approx_ex`** — trigonometric polynomials with masses not larger than those of the given functions, such that the
  error of the approximation is at most any prescribed `η > 0` for all intervals and kernels at once.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open scoped ENNReal Classical

noncomputable section

variable {a r δ μ c : ℝ}

/-- The windows of the used indices lie in `I`. -/
theorem win_sub (hδ : 0 < δ) (hc : c ≤ 1) (hμ : 13 * δ ≤ μ) {k : ℤ} (hk : Meets c δ (core a r μ δ) k) :
    win δ (-8) 16 k ⊆ Set.Ico a (a + r) := by
  obtain ⟨y, ⟨h1, h2⟩, h3⟩ := hk
  obtain ⟨h4, h5⟩ := abs_lt.1 h3
  have e : δ * (y / δ) = y := mul_div_cancel₀ _ hδ.ne'
  have h6 : δ * (k : ℝ) ≤ δ * (y / δ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have h7 : δ * (y / δ - 1) ≤ δ * (k : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  rw [mul_add, e] at h6
  rw [mul_sub, e] at h7
  intro x hx
  have h8 : δ * ((k : ℝ) + -8) ≤ x := hx.1
  have h9 : x < δ * ((k : ℝ) + -8 + ((16 : ℕ) : ℝ)) := hx.2
  push_cast at h9
  rw [mul_add] at h8
  rw [mul_add, mul_add] at h9
  exact ⟨by linarith, by linarith⟩

theorem rst_win (hδ : 0 < δ) (hc : c ≤ 1) (hμ : 13 * δ ≤ μ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∑' k, rst c δ (core a r μ δ) (fun k => ∫⁻ y in win δ (-8) 16 k, φ y) k ≤ 16 * ∫⁻ y in Set.Ico a (a + r), φ y := by
  have mψ : Measurable ((Set.Ico a (a + r)).indicator φ) := hφ.indicator measurableSet_Ico
  have h1 : ∀ k : ℤ, rst c δ (core a r μ δ) (fun k => ∫⁻ y in win δ (-8) 16 k, φ y) k ≤
      ∫⁻ y in win δ (-8) 16 k, (Set.Ico a (a + r)).indicator φ y := by
    intro k
    unfold rst
    by_cases hk : Meets c δ (core a r μ δ) k
    · rw [if_pos hk]
      refine le_of_eq (setLIntegral_congr_fun measurableSet_Ico fun y hy => ?_)
      exact (Set.indicator_of_mem (win_sub hδ hc hμ hk hy) φ).symm
    · rw [if_neg hk]
      exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ((lattice_mass hδ (-8) 16 mψ).trans (le_of_eq ?_))
  rw [lintegral_indicator measurableSet_Ico]
  norm_num

/-- The normalized mass on the window with index `k`. -/
def emass (δ : ℝ) (φ : ℝ → ℝ≥0∞) (k : ℤ) : ℝ≥0∞ := ENNReal.ofReal (16 * δ)⁻¹ * ∫⁻ y in win δ (-8) 16 k, φ y

theorem lft_emass (hδ : 0 < δ) {z : ℝ → ℂ} (hz : Measurable z) (j : Fin 4) (k : ℤ) :
    ∫⁻ ω, ‖lft z δ j k ω‖ₑ ^ 2 ≤ emass δ (fun y => ‖z y‖ₑ ^ 2) k := lift_mass hδ hz j k

theorem emass_sum (hδ : 0 < δ) (hc : c ≤ 1) (hμ : 13 * δ ≤ μ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∑' k, rst c δ (core a r μ δ) (emass δ φ) k ≤ ENNReal.ofReal δ⁻¹ * ∫⁻ y in Set.Ico a (a + r), φ y := by
  have e1 : ∀ k, rst c δ (core a r μ δ) (emass δ φ) k =
      ENNReal.ofReal (16 * δ)⁻¹ * rst c δ (core a r μ δ) (fun k => ∫⁻ y in win δ (-8) 16 k, φ y) k := by
    intro k
    unfold rst emass
    by_cases hk : Meets c δ (core a r μ δ) k
    · rw [if_pos hk, if_pos hk]
    · rw [if_neg hk, if_neg hk, mul_zero]
  have e2 : ENNReal.ofReal (16 * δ)⁻¹ * 16 = ENNReal.ofReal δ⁻¹ := by
    have h16 : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := (ENNReal.ofReal_ofNat 16).symm
    rw [h16, ← ENNReal.ofReal_mul (inv_nonneg.2 (by linarith) : (0 : ℝ) ≤ (16 * δ)⁻¹)]
    congr 1
    rw [mul_inv, mul_comm ((16 : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
  rw [tsum_congr e1, ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (rst_win hδ hc hμ hφ) _).trans (le_of_eq ?_)
  rw [← mul_assoc, e2]

variable {s : Fin 4 → ℤ → Finset ℤ} {f : Fin 4 → ℤ → ℤ → ℂ}

/-- **The masses of the used indices.** -/
theorem mass_sum (hδ : 0 < δ) (hc : c ≤ 1) (hμ : 13 * δ ≤ μ) {z : Fin 4 → ℝ → ℂ} (hz : ∀ j, Measurable (z j))
    (hm : ∀ j k, ms s f j k ≤ ∫⁻ ω, ‖lft (z j) δ j k ω‖ₑ ^ 2) (j : Fin 4) :
    ∑' k, rst c δ (core a r μ δ) (ms s f j) k ≤ ENNReal.ofReal δ⁻¹ * ∫⁻ y in Set.Ico a (a + r), ‖z j y‖ₑ ^ 2 := by
  refine le_trans (ENNReal.tsum_le_tsum fun k => ?_) (emass_sum hδ hc hμ ((hz j).enorm.pow_const 2))
  exact rst_mono _ (fun k => (hm j k).trans (lft_emass hδ (hz j) j k)) k

/-! ### Approximation -/

/-- A bound for the error of the approximation. -/
theorem aer_le (J : Set ℝ) {F F' : Fin 4 → ℤ → Cir → ℂ} {x L : ℝ≥0∞}
    (hd : ∀ j, tm c δ J (fun k ω => F j k ω - F' j k ω) ≤ x) (hL : ∀ j, tm c δ J (F j) + tm c δ J (F' j) ≤ L) :
    aer c δ J F F' ≤ 4 * (x ^ (1 / 2 : ℝ) * (L ^ (1 / 2 : ℝ)) ^ 3) := by
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hc : ∀ i : Fin 4, (univ.erase i : Finset (Fin 4)).card = 3 := by
    intro i
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have h1 : ∀ i : Fin 4, (∏ j, (if j = i then tm c δ J (fun k ω => F j k ω - F' j k ω) else
      tm c δ J (F j) + tm c δ J (F' j)) ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) * (L ^ (1 / 2 : ℝ)) ^ 3 := by
    intro i
    rw [← mul_prod_erase univ (fun j => (if j = i then tm c δ J (fun k ω => F j k ω - F' j k ω) else
      tm c δ J (F j) + tm c δ J (F' j)) ^ (1 / 2 : ℝ)) (mem_univ i), if_pos rfl]
    refine mul_le_mul' (ENNReal.rpow_le_rpow (hd i) half) ?_
    calc ∏ j ∈ univ.erase i, (if j = i then tm c δ J (fun k ω => F j k ω - F' j k ω) else
          tm c δ J (F j) + tm c δ J (F' j)) ^ (1 / 2 : ℝ) ≤ ∏ _j ∈ univ.erase i, L ^ (1 / 2 : ℝ) := by
          refine Finset.prod_le_prod fun j hj => ENNReal.rpow_le_rpow ?_ half
          rw [if_neg (ne_of_mem_erase hj)]
          exact hL j
      _ = (L ^ (1 / 2 : ℝ)) ^ 3 := by rw [prod_const, hc i]
  unfold aer
  refine (sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- A mass over the used indices, of functions which vanish outside `B`. -/
theorem tm_le (J : Set ℝ) {G : ℤ → Cir → ℂ} {B : Finset ℤ} (hB : ∀ k ∉ B, ∀ ω, G k ω = 0) :
    tm c δ J G ≤ ∑ k ∈ B, ∫⁻ ω, ‖G k ω‖ₑ ^ 2 := by
  have h1 : ∀ k, rst c δ J (fun k => ∫⁻ ω, ‖G k ω‖ₑ ^ 2) k ≤ ∫⁻ ω, ‖G k ω‖ₑ ^ 2 := by
    intro k
    unfold rst
    by_cases hk : Meets c δ J k
    · rw [if_pos hk]
    · rw [if_neg hk]
      exact zero_le
  have h2 : ∀ k ∉ B, ∫⁻ ω, ‖G k ω‖ₑ ^ 2 = 0 := by
    intro k hk
    have e : ∀ ω, ‖G k ω‖ₑ ^ 2 = 0 := fun ω => by rw [hB k hk ω, enorm_zero, zero_pow two_ne_zero]
    rw [lintegral_congr e, lintegral_zero]
  exact (ENNReal.tsum_le_tsum h1).trans (le_of_eq (tsum_eq_sum h2))

theorem eLp_sq {G : Cir → ℂ} (hG : Measurable G) : ∫⁻ ω, ‖G ω‖ₑ ^ 2 = eLpNorm G 2 (volume : Measure Cir) ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hG.aestronglyMeasurable, ENNReal.toReal_ofNat,
    half_sq]
  exact lintegral_congr fun ω => (ENNReal.rpow_two _).symm

theorem mem_two {G : Cir → ℂ} (hG : Measurable G) (hf : ∫⁻ ω, ‖G ω‖ₑ ^ 2 ≠ ⊤) : MemLp G 2 (volume : Measure Cir) := by
  rw [eLp_sq hG] at hf
  show eLpNorm G 2 (volume : Measure Cir) < ⊤
  refine lt_top_iff_ne_top.2 fun h => hf ?_
  rw [h]
  simp

/-- One function: an approximation with a mass which is not larger. -/
theorem approx_one {G : Cir → ℂ} (hG : Measurable G) (hf : ∫⁻ ω, ‖G ω‖ₑ ^ 2 ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (t : Finset ℤ) (h : ℤ → ℂ), ∫⁻ ω, ‖G ω - tp t h ω‖ₑ ^ 2 ≤ ε ^ 2 ∧ nsq t h ≤ ∫⁻ ω, ‖G ω‖ₑ ^ 2 := by
  have hm := mem_two hG hf
  obtain ⟨t, h, h1, h2⟩ := tp_bessel hm hε
  refine ⟨t, h, ?_, ?_⟩
  · refine (le_of_eq (eLp_sq (hG.sub (tp_cont t h).measurable))).trans ?_
    exact pow_le_pow_left' h1.le 2
  · have hi : Integrable fun ω => ‖G ω‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hm
    have e : ∫⁻ ω, ‖G ω‖ₑ ^ 2 = ENNReal.ofReal (∫ ω, ‖G ω‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [e]
    exact ENNReal.ofReal_le_ofReal h2

/-- **The approximation**, uniform in the intervals and kernels. -/
theorem approx_ex {F : Fin 4 → ℤ → Cir → ℂ} (hF : ∀ j k, Measurable (F j k)) (hf : ∀ j k, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2 ≠ ⊤)
    {B : Finset ℤ} (hB : ∀ j, ∀ k ∉ B, ∀ ω, F j k ω = 0) {η : ℝ≥0∞} (hη : 0 < η) (hη' : η ≠ ⊤) :
    ∃ (s : Fin 4 → ℤ → Finset ℤ) (f : Fin 4 → ℤ → ℤ → ℂ), (∀ j, ∀ k ∉ B, s j k = ∅) ∧
      (∀ j k, ms s f j k ≤ ∫⁻ ω, ‖F j k ω‖ₑ ^ 2) ∧
      ∀ (c δ : ℝ) (J : Set ℝ), aer c δ J F (fun j k => tp (s j k) (f j k)) ≤ η := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0∞, L = 1 + ∑ j, ((∑ k ∈ B, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2) + ∑ k ∈ B, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2) := ⟨_, rfl⟩
  have hLt : L ≠ ⊤ := by
    rw [hL]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩
    refine (ENNReal.sum_lt_top.2 fun j _ => ?_).ne
    have h1 : ∑ k ∈ B, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2 < ⊤ := ENNReal.sum_lt_top.2 fun k _ => (hf j k).lt_top
    exact ENNReal.add_lt_top.2 ⟨h1, h1⟩
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact le_self_add
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0∞, W = 4 * (L ^ (1 / 2 : ℝ)) ^ 3 := ⟨_, rfl⟩
  have hLp : 0 < L ^ (1 / 2 : ℝ) := ENNReal.rpow_pos (zero_lt_one.trans_le hL1) hLt
  have hW0 : W ≠ 0 := by
    rw [hW]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hLp.ne')
  have hWt : W ≠ ⊤ := by
    rw [hW]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hLt))
  obtain ⟨x, hx⟩ : ∃ x : ℝ≥0∞, x = (η / W) ^ 2 := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact pow_ne_zero 2 (ENNReal.div_pos hη.ne' hWt).ne'
  have hxt : x ≠ ⊤ := by
    rw [hx]
    exact ENNReal.pow_ne_top (ENNReal.div_ne_top hη' hW0)
  obtain ⟨N, hN⟩ : ∃ N : ℝ≥0∞, N = (B.card : ℝ≥0∞) + 1 := ⟨_, rfl⟩
  have hNt : N ≠ ⊤ := by
    rw [hN]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
  have hN0 : N ≠ 0 := by
    rw [hN]
    exact (zero_lt_one.trans_le le_add_self).ne'
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ≥0∞, ε = (x / N) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact ENNReal.rpow_pos (ENNReal.div_pos hx0 hNt) (ENNReal.div_ne_top hxt hN0)
  have hε2 : (B.card : ℝ≥0∞) * ε ^ 2 ≤ x := by
    rw [hε, half_sq]
    refine le_trans (mul_le_mul_left ?_ _) (ENNReal.mul_div_le (a := N) (b := x))
    rw [hN]
    exact le_self_add
  choose t h h1 h2 using fun j k => approx_one (hF j k) (hf j k) hε0
  obtain ⟨s, hs⟩ : ∃ s : Fin 4 → ℤ → Finset ℤ, s = fun j k => if k ∈ B then t j k else ∅ := ⟨_, rfl⟩
  have sin : ∀ j, ∀ k ∈ B, s j k = t j k := fun j k hk => by
    rw [hs]
    exact if_pos hk
  have sout : ∀ j, ∀ k ∉ B, s j k = ∅ := fun j k hk => by
    rw [hs]
    exact if_neg hk
  have hmass : ∀ j k, ms s h j k ≤ ∫⁻ ω, ‖F j k ω‖ₑ ^ 2 := by
    intro j k
    unfold ms
    by_cases hk : k ∈ B
    · rw [sin j k hk]
      exact h2 j k
    · rw [sout j k hk]
      unfold nsq
      rw [sum_empty, ENNReal.ofReal_zero]
      exact zero_le
  have tout : ∀ j, ∀ k ∉ B, ∀ ω, tp (s j k) (h j k) ω = 0 := by
    intro j k hk ω
    unfold tp
    rw [sout j k hk, sum_empty]
  refine ⟨s, h, sout, hmass, fun c δ J => ?_⟩
  have hd : ∀ j, tm c δ J (fun k ω => F j k ω - tp (s j k) (h j k) ω) ≤ x := by
    intro j
    refine (tm_le J (B := B) fun k hk ω => ?_).trans ?_
    · rw [hB j k hk ω, tout j k hk ω, sub_zero]
    · calc ∑ k ∈ B, ∫⁻ ω, ‖F j k ω - tp (s j k) (h j k) ω‖ₑ ^ 2 ≤ ∑ _k ∈ B, ε ^ 2 := by
            refine sum_le_sum fun k hk => ?_
            rw [sin j k hk]
            exact h1 j k
        _ = (B.card : ℝ≥0∞) * ε ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ x := hε2
  have hLb : ∀ j, tm c δ J (F j) + tm c δ J (fun k => tp (s j k) (h j k)) ≤ L := by
    intro j
    have k1 : tm c δ J (F j) ≤ ∑ k ∈ B, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2 := tm_le J (hB j)
    have k2 : tm c δ J (fun k => tp (s j k) (h j k)) ≤ ∑ k ∈ B, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2 := by
      refine (tm_le J (tout j)).trans (sum_le_sum fun k _ => ?_)
      rw [tp_two]
      exact hmass j k
    refine (add_le_add k1 k2).trans ?_
    rw [hL]
    refine le_trans ?_ le_add_self
    exact single_le_sum (f := fun j => (∑ k ∈ B, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2) + ∑ k ∈ B, ∫⁻ ω, ‖F j k ω‖ₑ ^ 2)
      (fun _ _ => zero_le) (mem_univ j)
  refine (aer_le J hd hLb).trans ?_
  have e1 : x ^ (1 / 2 : ℝ) = η / W := by rw [hx, root_two]
  rw [e1]
  calc 4 * (η / W * (L ^ (1 / 2 : ℝ)) ^ 3) = η / W * (4 * (L ^ (1 / 2 : ℝ)) ^ 3) := mul_left_comm _ _ _
    _ = η / W * W := by rw [← hW]
    _ ≤ η := by
        rw [mul_comm]
        exact ENNReal.mul_div_le

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 55–56): the mean over the signs of the errors of one interval

`z σ j` are the random inputs; `V j` stands for the squared norm `‖z_j(y)‖²` of the deterministic input. The moment
hypotheses used are the fourth and the eighth one, written for the squares:
`E (|z_j^σ(y)|²)^p ≤ (C V_j(y))^p` for `p = 2, 4`.

* **`err_mean`** — the error of the first replacement: `E ∏ (∫_J |z_j^σ|²)^{1/2} ≤ C² ∏ (∫_J V_j)^{1/2}`;
* `err_two` — the error of the second replacement is bounded by the same expression, for every `σ`;
* `emass_two`, `emass_four` — the moments of the mass on one window;
* `third_two` — the local third-power factor of a regular slot;
* **`cmn_mean`** — the mean of the clipping error.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open scoped ENNReal Classical

noncomputable section

variable {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : Measure Ω} [SFinite P]
  {a r δ μ c A : ℝ} {z : Ω → Fin 4 → ℝ → ℂ} {V : Fin 4 → ℝ → ℝ≥0∞} {C R : ℝ≥0∞}

theorem sq_meas (hz : ∀ σ j, Measurable (z σ j)) (j : Fin 4) :
    Measurable (Function.uncurry fun (σ : Ω) (y : ℝ) => ‖z σ j y‖ₑ ^ 2) :=
  measurable_from_prod_countable_right fun σ => (hz σ j).enorm.pow_const 2

/-- **The first error**, averaged over the signs. -/
theorem err_mean (hz : ∀ σ j, Measurable (z σ j)) (hV : ∀ j, Measurable (V j))
    (h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2) (J : Set ℝ) :
    ∫⁻ σ, (∏ j, (∫⁻ y in J, ‖z σ j y‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ∂P ≤ C ^ 2 * ∏ j, (∫⁻ y in J, V j y) ^ (1 / 2 : ℝ) :=
  mass_prod (ν := (volume : Measure ℝ).restrict J) (u := fun j σ y => ‖z σ j y‖ₑ ^ 2) (sq_meas hz) hV h2

/-- **The second error** is bounded by the same expression as the first one. -/
theorem err_two (hδ : 0 < δ) (hc0 : 0 < c) (hc : c ≤ 1 / 20) (hμ : 13 * δ ≤ μ) {x : Fin 4 → ℝ → ℂ}
    (hx : ∀ j, Measurable (x j)) {s : Fin 4 → ℤ → Finset ℤ} {f : Fin 4 → ℤ → ℤ → ℂ}
    (hm : ∀ j k, ms s f j k ≤ ∫⁻ ω, ‖lft (x j) δ j k ω‖ₑ ^ 2) :
    ∏ j, (ENNReal.ofReal (2 * c * δ) * ∑' k, rst c δ (core a r μ δ) (ms s f j) k) ^ (1 / 2 : ℝ) ≤
      ∏ j, (∫⁻ y in Set.Ico a (a + r), ‖x j y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  refine Finset.prod_le_prod fun j _ => ENNReal.rpow_le_rpow ?_ (by norm_num)
  have h1 := mass_sum (a := a) (r := r) hδ (by linarith : c ≤ 1) hμ hx hm j
  have h2 : ENNReal.ofReal (2 * c * δ) * ENNReal.ofReal δ⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_inv_cancel₀ hδ.ne', mul_one]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  calc ENNReal.ofReal (2 * c * δ) * ∑' k, rst c δ (core a r μ δ) (ms s f j) k ≤
        ENNReal.ofReal (2 * c * δ) * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in Set.Ico a (a + r), ‖x j y‖ₑ ^ 2) :=
        mul_le_mul_right h1 _
    _ = (ENNReal.ofReal (2 * c * δ) * ENNReal.ofReal δ⁻¹) * ∫⁻ y in Set.Ico a (a + r), ‖x j y‖ₑ ^ 2 :=
        (mul_assoc _ _ _).symm
    _ ≤ 1 * ∫⁻ y in Set.Ico a (a + r), ‖x j y‖ₑ ^ 2 := mul_le_mul_left h2 _
    _ = ∫⁻ y in Set.Ico a (a + r), ‖x j y‖ₑ ^ 2 := one_mul _

/-! ### The mass on one window -/

theorem emass_two (hz : ∀ σ j, Measurable (z σ j)) (hV : ∀ j, Measurable (V j))
    (h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2) (j : Fin 4) (k : ℤ) :
    ∫⁻ σ, emass δ (fun y => ‖z σ j y‖ₑ ^ 2) k ^ 2 ∂P ≤ (C * emass δ (V j) k) ^ 2 := by
  have h1 := mass_two (P := P) (ν := (volume : Measure ℝ).restrict (win δ (-8) 16 k)) (sq_meas hz j) (hV j) (h2 j)
  unfold emass
  simp only [mul_pow]
  rw [lintegral_const_mul _ Measurable.of_discrete]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  ring

theorem emass_four (hz : ∀ σ j, Measurable (z σ j)) (hV : ∀ j, Measurable (V j))
    (h4 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 4 ∂P ≤ (C * V j y) ^ 4) (j : Fin 4) (k : ℤ) :
    ∫⁻ σ, emass δ (fun y => ‖z σ j y‖ₑ ^ 2) k ^ 4 ∂P ≤ (C * emass δ (V j) k) ^ 4 := by
  have h1 := mass_four (P := P) (ν := (volume : Measure ℝ).restrict (win δ (-8) 16 k)) (sq_meas hz j) (hV j) (h4 j)
  unfold emass
  simp only [mul_pow]
  rw [lintegral_const_mul _ Measurable.of_discrete]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  ring

theorem add_sq_four (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 4 * x ^ 2 + 4 * y ^ 2 := by
  have h1 : x + y ≤ 2 * max x y := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (x + y) ^ 2 ≤ (2 * max x y) ^ 2 := pow_le_pow_left' h1 2
    _ = 4 * max x y ^ 2 := by ring
    _ ≤ 4 * (x ^ 2 + y ^ 2) := mul_le_mul_right (max_sq x y) _
    _ = 4 * x ^ 2 + 4 * y ^ 2 := mul_add _ _ _

/-- The second moment of `m + 2m²` on a window of a regular slot. -/
theorem quad_two (hz : ∀ σ j, Measurable (z σ j)) (hV : ∀ j, Measurable (V j))
    (h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2)
    (h4 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 4 ∂P ≤ (C * V j y) ^ 4) (j : Fin 4) (k : ℤ) (hR : emass δ (V j) k ≤ R) :
    ∫⁻ σ, (emass δ (fun y => ‖z σ j y‖ₑ ^ 2) k + 2 * emass δ (fun y => ‖z σ j y‖ₑ ^ 2) k ^ 2) ^ 2 ∂P ≤
      ((2 * C + 4 * C ^ 2 * R) * emass δ (V j) k) ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : Ω → ℝ≥0∞, q = fun σ => emass δ (fun y => ‖z σ j y‖ₑ ^ 2) k := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = emass δ (V j) k := ⟨_, rfl⟩
  have k2 : ∫⁻ σ, q σ ^ 2 ∂P ≤ (C * e) ^ 2 := by
    rw [hq, he]
    exact emass_two hz hV h2 j k
  have k4 : ∫⁻ σ, q σ ^ 4 ∂P ≤ (C * e) ^ 4 := by
    rw [hq, he]
    exact emass_four hz hV h4 j k
  have hR' : e ≤ R := by
    rw [he]
    exact hR
  have h1 : ∫⁻ σ, (q σ + 2 * q σ ^ 2) ^ 2 ∂P ≤ ((2 * C + 4 * C ^ 2 * R) * e) ^ 2 := by
    calc ∫⁻ σ, (q σ + 2 * q σ ^ 2) ^ 2 ∂P ≤ ∫⁻ σ, (4 * q σ ^ 2 + 16 * q σ ^ 4) ∂P := by
          refine lintegral_mono fun σ => (add_sq_four _ _).trans (le_of_eq ?_)
          show 4 * q σ ^ 2 + 4 * (2 * q σ ^ 2) ^ 2 = 4 * q σ ^ 2 + 16 * q σ ^ 4
          ring
      _ = 4 * ∫⁻ σ, q σ ^ 2 ∂P + 16 * ∫⁻ σ, q σ ^ 4 ∂P := by
          rw [lintegral_add_left Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete,
            lintegral_const_mul _ Measurable.of_discrete]
      _ ≤ 4 * (C * e) ^ 2 + 16 * (C * e) ^ 4 := add_le_add (mul_le_mul_right k2 _) (mul_le_mul_right k4 _)
      _ = 4 * C ^ 2 * e ^ 2 + 16 * C ^ 4 * e ^ 2 * e ^ 2 := by ring
      _ ≤ 4 * C ^ 2 * e ^ 2 + 16 * C ^ 4 * e ^ 2 * R ^ 2 :=
          add_le_add_right (mul_le_mul_right (pow_le_pow_left' hR' 2) _) _
      _ ≤ 4 * C ^ 2 * e ^ 2 + 16 * C ^ 4 * e ^ 2 * R ^ 2 + 16 * C ^ 3 * R * e ^ 2 := le_self_add
      _ = ((2 * C + 4 * C ^ 2 * R) * e) ^ 2 := by ring
  rw [hq, he] at h1
  exact h1

/-- **The local third-power factor of a regular slot.** -/
theorem third_two (hδ : 0 < δ) (hc : c ≤ 1) (hμ : 13 * δ ≤ μ) (hz : ∀ σ j, Measurable (z σ j)) (hV : ∀ j, Measurable (V j))
    (h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2)
    (h4 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 4 ∂P ≤ (C * V j y) ^ 4) {s : Ω → Fin 4 → ℤ → Finset ℤ}
    {f : Ω → Fin 4 → ℤ → ℤ → ℂ} (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2) (j : Fin 4)
    (hR : ∀ k, emass δ (V j) k ≤ R) :
    ∫⁻ σ, (∑' k, rst c δ (core a r μ δ) (fun k => ms (s σ) (f σ) j k + 2 * ms (s σ) (f σ) j k ^ 2) k) ^ 2 ∂P ≤
      ((2 * C + 4 * C ^ 2 * R) * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in Set.Ico a (a + r), V j y)) ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : Ω → ℤ → ℝ≥0∞, u = fun σ k => rst c δ (core a r μ δ)
    (fun k => emass δ (fun y => ‖z σ j y‖ₑ ^ 2) k + 2 * emass δ (fun y => ‖z σ j y‖ₑ ^ 2) k ^ 2) k := ⟨_, rfl⟩
  have h1 : ∀ σ, ∑' k, rst c δ (core a r μ δ) (fun k => ms (s σ) (f σ) j k + 2 * ms (s σ) (f σ) j k ^ 2) k ≤
      ∑' k, u σ k := by
    intro σ
    rw [hu]
    refine ENNReal.tsum_le_tsum fun k => rst_mono _ (fun k => ?_) k
    have h3 := (hm σ j k).trans (lft_emass hδ (hz σ j) j k)
    exact add_le_add h3 (mul_le_mul_right (pow_le_pow_left' h3 2) _)
  have mu : Measurable (Function.uncurry u) := measurable_from_prod_countable_right fun σ => Measurable.of_discrete
  have h5 : ∀ k : ℤ, ∫⁻ σ, u σ k ^ 2 ∂P ≤ ((2 * C + 4 * C ^ 2 * R) * rst c δ (core a r μ δ) (emass δ (V j)) k) ^ 2 := by
    intro k
    rw [hu]
    by_cases hk : Meets c δ (core a r μ δ) k
    · simp only [rst, if_pos hk]
      exact quad_two hz hV h2 h4 j k (hR k)
    · simp only [rst, if_neg hk]
      refine le_trans (le_of_eq ?_) zero_le
      rw [zero_pow two_ne_zero, lintegral_zero]
  have h6 := mass_two (P := P) (ν := (Measure.count : Measure ℤ)) mu
    (U := rst c δ (core a r μ δ) (emass δ (V j))) Measurable.of_discrete h5
  simp only [lintegral_count] at h6
  refine (lintegral_mono fun σ => pow_le_pow_left' (h1 σ) 2).trans (h6.trans (pow_le_pow_left' ?_ 2))
  exact mul_le_mul_right (emass_sum hδ hc hμ (hV j)) _

/-! ### The clipping error -/

/-- Hölder's inequality with the exponent `2` for the heavy slot and `6` for each of the three regular ones. -/
theorem holder_clip {S : Ω → ℝ≥0∞} {T : Fin 4 → Ω → ℝ≥0∞} (b : Fin 4) :
    ∫⁻ σ, S σ * ∏ j ∈ univ.erase b, T j σ ^ (1 / 3 : ℝ) ∂P ≤
      (∫⁻ σ, S σ ^ 2 ∂P) ^ (1 / 2 : ℝ) * ∏ j ∈ univ.erase b, (∫⁻ σ, T j σ ^ 2 ∂P) ^ (1 / 6 : ℝ) := by
  obtain ⟨F, hF⟩ : ∃ F : Fin 4 → Ω → ℝ≥0∞, F = fun j σ => if j = b then S σ ^ 2 else T j σ ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → ℝ, p = fun j => if j = b then 1 / 2 else 1 / 6 := ⟨_, rfl⟩
  have Fb : ∀ σ, F b σ = S σ ^ 2 := fun σ => by
    rw [hF]
    exact if_pos rfl
  have Fj : ∀ j ≠ b, ∀ σ, F j σ = T j σ ^ 2 := fun j hj σ => by
    rw [hF]
    exact if_neg hj
  have pb : p b = 1 / 2 := by
    rw [hp]
    exact if_pos rfl
  have pj : ∀ j ≠ b, p j = 1 / 6 := fun j hj => by
    rw [hp]
    exact if_neg hj
  have hc : (univ.erase b : Finset (Fin 4)).card = 3 := by
    rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
  have hsum : ∑ j, p j = 1 := by
    rw [← add_sum_erase univ p (mem_univ b), pb, sum_congr rfl fun j hj => pj j (ne_of_mem_erase hj), sum_const, hc]
    norm_num
  have hpos : ∀ j ∈ (univ : Finset (Fin 4)), 0 ≤ p j := by
    intro j _
    by_cases h : j = b
    · rw [h, pb]
      norm_num
    · rw [pj j h]
      norm_num
  have six : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 6 : ℝ) = x ^ (1 / 3 : ℝ) := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h1 : ∀ σ, S σ * ∏ j ∈ univ.erase b, T j σ ^ (1 / 3 : ℝ) = ∏ j, F j σ ^ p j := by
    intro σ
    rw [← mul_prod_erase univ (fun j => F j σ ^ p j) (mem_univ b), Fb, pb, root_two]
    refine congrArg (S σ * ·) (prod_congr rfl fun j hj => ?_)
    rw [Fj j (ne_of_mem_erase hj), pj j (ne_of_mem_erase hj), six]
  have h2 : (∫⁻ σ, S σ ^ 2 ∂P) ^ (1 / 2 : ℝ) * ∏ j ∈ univ.erase b, (∫⁻ σ, T j σ ^ 2 ∂P) ^ (1 / 6 : ℝ) =
      ∏ j, (∫⁻ σ, F j σ ∂P) ^ p j := by
    rw [← mul_prod_erase univ (fun j => (∫⁻ σ, F j σ ∂P) ^ p j) (mem_univ b), pb, lintegral_congr Fb]
    refine congrArg ((∫⁻ σ, S σ ^ 2 ∂P) ^ (1 / 2 : ℝ) * ·) (prod_congr rfl fun j hj => ?_)
    rw [pj j (ne_of_mem_erase hj), lintegral_congr (Fj j (ne_of_mem_erase hj))]
  rw [lintegral_congr h1, h2]
  exact ENNReal.lintegral_prod_norm_pow_le univ (fun j _ => Measurable.of_discrete.aemeasurable) hsum hpos

/-- **The mean of the clipping error of one interval.** -/
theorem cmn_mean (hδ : 0 < δ) (hc : c ≤ 1) (hμ : 13 * δ ≤ μ) (hz : ∀ σ j, Measurable (z σ j)) (hV : ∀ j, Measurable (V j))
    (h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2)
    (h4 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 4 ∂P ≤ (C * V j y) ^ 4) {s : Ω → Fin 4 → ℤ → Finset ℤ}
    {f : Ω → Fin 4 → ℤ → ℤ → ℂ} (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2) (b : Fin 4)
    (hR : ∀ j ≠ b, ∀ k, emass δ (V j) k ≤ R) :
    ∫⁻ σ, cmn A c δ (core a r μ δ) (some b) (s σ) (f σ) ∂P ≤
      ENNReal.ofReal A⁻¹ * ((C * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in Set.Ico a (a + r), V b y)) *
        ∏ j ∈ univ.erase b, ((2 * C + 4 * C ^ 2 * R) *
          (ENNReal.ofReal δ⁻¹ * ∫⁻ y in Set.Ico a (a + r), V j y)) ^ (1 / 3 : ℝ)) := by
  obtain ⟨S, hS⟩ : ∃ S : Ω → ℝ≥0∞, S = fun σ => ∑' k, rst c δ (core a r μ δ) (ms (s σ) (f σ) b) k := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → Ω → ℝ≥0∞, T = fun j σ =>
    ∑' k, rst c δ (core a r μ δ) (fun k => ms (s σ) (f σ) j k + 2 * ms (s σ) (f σ) j k ^ 2) k := ⟨_, rfl⟩
  have e1 : ∀ σ, cmn A c δ (core a r μ δ) (some b) (s σ) (f σ) =
      ENNReal.ofReal A⁻¹ * (S σ * ∏ j ∈ univ.erase b, T j σ ^ (1 / 3 : ℝ)) := by
    intro σ
    rw [hS, hT]
    exact mul_assoc _ _ _
  have hS2 : (∫⁻ σ, S σ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in Set.Ico a (a + r), V b y) := by
    have k1 : ∫⁻ σ, S σ ^ 2 ∂P ≤ (C * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in Set.Ico a (a + r), V b y)) ^ 2 := by
      have k2 := mass_two (P := P) (ν := (volume : Measure ℝ).restrict (Set.Ico a (a + r))) (sq_meas hz b) (hV b) (h2 b)
      calc ∫⁻ σ, S σ ^ 2 ∂P ≤ ∫⁻ σ, (ENNReal.ofReal δ⁻¹ ^ 2 * (∫⁻ y in Set.Ico a (a + r), ‖z σ b y‖ₑ ^ 2) ^ 2) ∂P := by
            refine lintegral_mono fun σ => ?_
            show S σ ^ 2 ≤ ENNReal.ofReal δ⁻¹ ^ 2 * (∫⁻ y in Set.Ico a (a + r), ‖z σ b y‖ₑ ^ 2) ^ 2
            rw [← mul_pow, hS]
            exact pow_le_pow_left' (mass_sum hδ hc hμ (hz σ) (hm σ) b) 2
        _ = ENNReal.ofReal δ⁻¹ ^ 2 * ∫⁻ σ, ((∫⁻ y in Set.Ico a (a + r), ‖z σ b y‖ₑ ^ 2) ^ 2) ∂P :=
            lintegral_const_mul _ Measurable.of_discrete
        _ ≤ ENNReal.ofReal δ⁻¹ ^ 2 * (C * ∫⁻ y in Set.Ico a (a + r), V b y) ^ 2 := mul_le_mul_right k2 _
        _ = (C * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in Set.Ico a (a + r), V b y)) ^ 2 := by ring
    exact (ENNReal.rpow_le_rpow k1 (by norm_num)).trans (le_of_eq (root_two _))
  have six : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 6 : ℝ) = x ^ (1 / 3 : ℝ) := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hT2 : ∀ j ∈ univ.erase b, (∫⁻ σ, T j σ ^ 2 ∂P) ^ (1 / 6 : ℝ) ≤ ((2 * C + 4 * C ^ 2 * R) *
      (ENNReal.ofReal δ⁻¹ * ∫⁻ y in Set.Ico a (a + r), V j y)) ^ (1 / 3 : ℝ) := by
    intro j hj
    have k1 := third_two (P := P) (a := a) (r := r) hδ hc hμ hz hV h2 h4 hm j (hR j (ne_of_mem_erase hj))
    rw [hT, ← six]
    exact ENNReal.rpow_le_rpow k1 (by norm_num)
  rw [lintegral_congr e1, lintegral_const_mul _ Measurable.of_discrete]
  exact mul_le_mul_right ((holder_clip b).trans (mul_le_mul' hS2 (Finset.prod_le_prod hT2))) _

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 54–56): the sum of the errors over the intervals and the depths

* `cs_fin` — the Cauchy–Schwarz inequality for finite sums;
* `depth_mass` — disjoint intervals: `∑_I ∫_I φ ≤ ∫ φ`;
* **`depth_cs`** — `∑_I κ(depth I) x_I^{1/2} y_I^{1/2} ≤ (∑_s κ(s)) X^{1/2} Y^{1/2}`;
* `four_mass` — `∏_j M_j^{1/2} ≤ B M_a^{1/2} M_b^{1/2}` when the other two masses are at most `B`;
* **`errs_sum`** — the errors of the two replacements cost at most `6 D C² Q β |E_a|^{1/2} |E_b|^{1/2}`;
* **`clip_sum`** — the clipping errors cost at most a constant times `A⁻¹` times the number of depths times the mass of the
  heavy slot.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open scoped ENNReal

noncomputable section

theorem cs_fin {ι : Type*} (S : Finset ι) (x y : ι → ℝ≥0∞) :
    ∑ i ∈ S, x i ^ (1 / 2 : ℝ) * y i ^ (1 / 2 : ℝ) ≤ (∑ i ∈ S, x i) ^ (1 / 2 : ℝ) * (∑ i ∈ S, y i) ^ (1 / 2 : ℝ) := by
  have h : ∑ i ∈ S, x i ^ (1 / 2 : ℝ) * y i ^ (1 / 2 : ℝ) ≤
      (∑ i ∈ S, (x i ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑ i ∈ S, (y i ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    ENNReal.inner_le_Lp_mul_Lq S (fun i => x i ^ (1 / 2 : ℝ)) (fun i => y i ^ (1 / 2 : ℝ)) Real.HolderConjugate.two_two
  simpa only [ENNReal.rpow_two, half_sq] using h

/-- Disjoint intervals. -/
theorem depth_mass {ι : Type*} (S : Finset ι) {J : ι → Set ℝ} (hJ : ∀ i ∈ S, MeasurableSet (J i))
    (hd : (S : Set ι).PairwiseDisjoint J) (φ : ℝ → ℝ≥0∞) : ∑ i ∈ S, ∫⁻ y in J i, φ y ≤ ∫⁻ y, φ y := by
  rw [← lintegral_biUnion_finset hd hJ φ]
  exact setLIntegral_le_lintegral _ _

/-- **Summation over the intervals of all depths.** -/
theorem depth_cs {ι : Type*} (S : Finset ι) (dep : ι → ℕ) {t : ℕ} (ht : ∀ i ∈ S, dep i < t) (κ : ℕ → ℝ≥0∞)
    {x y : ι → ℝ≥0∞} {X Y : ℝ≥0∞} (hx : ∀ n, ∑ i ∈ S.filter fun i => dep i = n, x i ≤ X)
    (hy : ∀ n, ∑ i ∈ S.filter fun i => dep i = n, y i ≤ Y) :
    ∑ i ∈ S, κ (dep i) * (x i ^ (1 / 2 : ℝ) * y i ^ (1 / 2 : ℝ)) ≤
      (∑ n ∈ range t, κ n) * (X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [← sum_fiberwise_of_maps_to (t := range t) (g := dep) fun i hi => mem_range.2 (ht i hi), sum_mul]
  refine sum_le_sum fun n _ => ?_
  calc ∑ i ∈ S.filter fun i => dep i = n, κ (dep i) * (x i ^ (1 / 2 : ℝ) * y i ^ (1 / 2 : ℝ))
      = ∑ i ∈ S.filter fun i => dep i = n, κ n * (x i ^ (1 / 2 : ℝ) * y i ^ (1 / 2 : ℝ)) :=
        sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
    _ = κ n * ∑ i ∈ S.filter fun i => dep i = n, x i ^ (1 / 2 : ℝ) * y i ^ (1 / 2 : ℝ) := (mul_sum _ _ _).symm
    _ ≤ κ n * (X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul_right ((cs_fin _ x y).trans ?_) _
        exact mul_le_mul' (ENNReal.rpow_le_rpow (hx n) half) (ENNReal.rpow_le_rpow (hy n) half)

/-- The same summation without a second factor: each depth contributes at most `X`. -/
theorem depth_one {ι : Type*} (S : Finset ι) (dep : ι → ℕ) {t₀ t : ℕ} (ht : ∀ i ∈ S, dep i ∈ Finset.Ico t₀ t)
    {x : ι → ℝ≥0∞} {X : ℝ≥0∞} (hx : ∀ n, ∑ i ∈ S.filter fun i => dep i = n, x i ≤ X) :
    ∑ i ∈ S, x i ≤ ((t - t₀ : ℕ) : ℝ≥0∞) * X := by
  rw [← sum_fiberwise_of_maps_to (t := Finset.Ico t₀ t) (g := dep) ht]
  refine (sum_le_sum fun n _ => hx n).trans (le_of_eq ?_)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]

theorem four_mass {M : Fin 4 → ℝ≥0∞} {B : ℝ≥0∞} (hB : ∀ j, M j ≤ B) {a b : Fin 4} (hab : a ≠ b) :
    ∏ j, M j ^ (1 / 2 : ℝ) ≤ B * (M a ^ (1 / 2 : ℝ) * M b ^ (1 / 2 : ℝ)) := by
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hb : b ∈ (univ : Finset (Fin 4)).erase a := mem_erase.2 ⟨hab.symm, mem_univ b⟩
  have hc : (((univ : Finset (Fin 4)).erase a).erase b).card = 2 := by
    rw [card_erase_of_mem hb, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  rw [← mul_prod_erase univ (fun j => M j ^ (1 / 2 : ℝ)) (mem_univ a),
    ← mul_prod_erase (univ.erase a) (fun j => M j ^ (1 / 2 : ℝ)) hb]
  have h1 : ∏ j ∈ (univ.erase a).erase b, M j ^ (1 / 2 : ℝ) ≤ B := by
    calc ∏ j ∈ (univ.erase a).erase b, M j ^ (1 / 2 : ℝ) ≤ ∏ _j ∈ (univ.erase a).erase b, B ^ (1 / 2 : ℝ) :=
          Finset.prod_le_prod fun j _ => ENNReal.rpow_le_rpow (hB j) half
      _ = B := by rw [prod_const, hc, half_sq]
  calc M a ^ (1 / 2 : ℝ) * (M b ^ (1 / 2 : ℝ) * ∏ j ∈ (univ.erase a).erase b, M j ^ (1 / 2 : ℝ))
      ≤ M a ^ (1 / 2 : ℝ) * (M b ^ (1 / 2 : ℝ) * B) := mul_le_mul_right (mul_le_mul_right h1 _) _
    _ = B * (M a ^ (1 / 2 : ℝ) * M b ^ (1 / 2 : ℝ)) := by ring

theorem three_mass {M : Fin 4 → ℝ≥0∞} {B : ℝ≥0∞} (b : Fin 4) (hB : ∀ j ≠ b, M j ≤ B) :
    ∏ j ∈ univ.erase b, M j ^ (1 / 3 : ℝ) ≤ B := by
  have hc : (univ.erase b : Finset (Fin 4)).card = 3 := by
    rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
  calc ∏ j ∈ univ.erase b, M j ^ (1 / 3 : ℝ) ≤ ∏ _j ∈ univ.erase b, B ^ (1 / 3 : ℝ) :=
        Finset.prod_le_prod fun j hj => ENNReal.rpow_le_rpow (hB j (ne_of_mem_erase hj)) (by norm_num)
    _ = B := by rw [prod_const, hc, third_cube]

/-! ### The two sums -/

section Sums

variable {ι : Type*} {S : Finset ι} {dep : ι → ℕ} {l : ι → ℝ} {r₀ β δ D A : ℝ} {t : ℕ} {V : Fin 4 → ℝ → ℝ≥0∞}
  {C C₁ Q : ℝ≥0∞}

/-- The length of an interval of depth `n`. -/
def rl (r₀ : ℝ) (n : ℕ) : ℝ := r₀ * (1 / 2) ^ n

theorem rl_pos (h : 0 < r₀) (n : ℕ) : 0 < rl r₀ n := mul_pos h (by positivity)

/-- `δ/r_s = β 2^{-(t-s)}` for `δ = β r_t`. -/
theorem rl_ratio (h : 0 < r₀) {n : ℕ} (hn : n < t) : β * rl r₀ t / rl r₀ n = β * (1 / 2) ^ (t - n) := by
  have e : rl r₀ t = rl r₀ n * (1 / 2) ^ (t - n) := by
    unfold rl
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hn.le]
  rw [e, ← mul_assoc, mul_right_comm, mul_div_assoc, div_self (rl_pos h n).ne', mul_one]

/-- The intervals of the family. -/
def iv (l : ι → ℝ) (dep : ι → ℕ) (r₀ : ℝ) (i : ι) : Set ℝ := Set.Ico (l i) (l i + rl r₀ (dep i))

theorem level_mass (hd : ∀ n, ((S.filter fun i => dep i = n : Finset ι) : Set ι).PairwiseDisjoint (iv l dep r₀))
    (φ : ℝ → ℝ≥0∞) (n : ℕ) : ∑ i ∈ S.filter fun i => dep i = n, ∫⁻ y in iv l dep r₀ i, φ y ≤ ∫⁻ y, φ y :=
  depth_mass _ (fun _ _ => measurableSet_Ico) (hd n) φ

/-- **The errors of the two kernel replacements, summed over all intervals.** -/
theorem errs_sum (hr₀ : 0 < r₀) (hβ : 0 ≤ β) (hD : 0 ≤ D) (ht : ∀ i ∈ S, dep i < t)
    (hd : ∀ n, ((S.filter fun i => dep i = n : Finset ι) : Set ι).PairwiseDisjoint (iv l dep r₀))
    (hQ : ∀ i ∈ S, ∀ j, ∫⁻ y in iv l dep r₀ i, V j y ≤ Q * ENNReal.ofReal (rl r₀ (dep i))) {a b : Fin 4} (hab : a ≠ b) :
    ∑ i ∈ S, ENNReal.ofReal (rl r₀ (dep i))⁻¹ * (ENNReal.ofReal (6 * D * (β * rl r₀ t / rl r₀ (dep i))) *
        (C ^ 2 * ∏ j, (∫⁻ y in iv l dep r₀ i, V j y) ^ (1 / 2 : ℝ))) ≤
      ENNReal.ofReal (6 * D * β) * (C ^ 2 * Q) * ((∫⁻ y, V a y) ^ (1 / 2 : ℝ) * (∫⁻ y, V b y) ^ (1 / 2 : ℝ)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℝ≥0∞, κ = fun (n : ℕ) =>
    ENNReal.ofReal (6 * D * (β * (1 / 2) ^ (t - n))) * (C ^ 2 * Q) := ⟨_, rfl⟩
  have h1 : ∀ i ∈ S, ENNReal.ofReal (rl r₀ (dep i))⁻¹ * (ENNReal.ofReal (6 * D * (β * rl r₀ t / rl r₀ (dep i))) *
      (C ^ 2 * ∏ j, (∫⁻ y in iv l dep r₀ i, V j y) ^ (1 / 2 : ℝ))) ≤
        κ (dep i) * ((∫⁻ y in iv l dep r₀ i, V a y) ^ (1 / 2 : ℝ) * (∫⁻ y in iv l dep r₀ i, V b y) ^ (1 / 2 : ℝ)) := by
    intro i hi
    have hr := rl_pos hr₀ (dep i)
    have h2 := four_mass (M := fun j => ∫⁻ y in iv l dep r₀ i, V j y) (hQ i hi) hab
    have h3 : ENNReal.ofReal (rl r₀ (dep i))⁻¹ * ENNReal.ofReal (rl r₀ (dep i)) = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
    rw [rl_ratio hr₀ (ht i hi), hκ]
    obtain ⟨E, hE⟩ : ∃ E, E = ENNReal.ofReal (6 * D * (β * (1 / 2) ^ (t - dep i))) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = (∫⁻ y in iv l dep r₀ i, V a y) ^ (1 / 2 : ℝ) * (∫⁻ y in iv l dep r₀ i, V b y) ^ (1 / 2 : ℝ) :=
      ⟨_, rfl⟩
    have h2' : ∏ j, (∫⁻ y in iv l dep r₀ i, V j y) ^ (1 / 2 : ℝ) ≤ Q * ENNReal.ofReal (rl r₀ (dep i)) * W := by
      rw [hW]
      exact h2
    show ENNReal.ofReal (rl r₀ (dep i))⁻¹ * (ENNReal.ofReal (6 * D * (β * (1 / 2) ^ (t - dep i))) *
        (C ^ 2 * ∏ j, (∫⁻ y in iv l dep r₀ i, V j y) ^ (1 / 2 : ℝ))) ≤
      ENNReal.ofReal (6 * D * (β * (1 / 2) ^ (t - dep i))) * (C ^ 2 * Q) *
        ((∫⁻ y in iv l dep r₀ i, V a y) ^ (1 / 2 : ℝ) * (∫⁻ y in iv l dep r₀ i, V b y) ^ (1 / 2 : ℝ))
    rw [← hE, ← hW]
    calc ENNReal.ofReal (rl r₀ (dep i))⁻¹ * (E * (C ^ 2 * ∏ j, (∫⁻ y in iv l dep r₀ i, V j y) ^ (1 / 2 : ℝ))) ≤
          ENNReal.ofReal (rl r₀ (dep i))⁻¹ * (E * (C ^ 2 * (Q * ENNReal.ofReal (rl r₀ (dep i)) * W))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right h2' _) _) _
      _ = (ENNReal.ofReal (rl r₀ (dep i))⁻¹ * ENNReal.ofReal (rl r₀ (dep i))) * (E * (C ^ 2 * Q) * W) := by ring
      _ = E * (C ^ 2 * Q) * W := by rw [h3, one_mul]
  refine (sum_le_sum h1).trans ((depth_cs S dep ht κ (level_mass hd (V a)) (level_mass hd (V b))).trans
    (mul_le_mul_left ?_ _))
  simp only [hκ]
  rw [← sum_mul]
  refine mul_le_mul_left ?_ _
  have h0 : ∀ n ∈ range t, 0 ≤ 6 * D * (β * (1 / 2 : ℝ) ^ (t - n)) := fun n _ => by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg h0, ← mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sampling_sum hβ t) (by positivity))

/-- **The clipping errors, summed over all intervals** with depths in `[t₀, t)`; `b` is the heavy slot. -/
theorem clip_sum (hr₀ : 0 < r₀) (hδ : 0 < δ) (hD : 0 ≤ D) {t₀ : ℕ} (ht : ∀ i ∈ S, dep i ∈ Finset.Ico t₀ t)
    (hd : ∀ n, ((S.filter fun i => dep i = n : Finset ι) : Set ι).PairwiseDisjoint (iv l dep r₀))
    (hQ : ∀ i ∈ S, ∀ j, ∫⁻ y in iv l dep r₀ i, V j y ≤ Q * ENNReal.ofReal (rl r₀ (dep i))) (b : Fin 4) :
    ∑ i ∈ S, ENNReal.ofReal (rl r₀ (dep i))⁻¹ * (ENNReal.ofReal (256 * δ ^ 2) * (ENNReal.ofReal D *
        (ENNReal.ofReal A⁻¹ * ((C * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in iv l dep r₀ i, V b y)) *
          ∏ j ∈ univ.erase b, (C₁ * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in iv l dep r₀ i, V j y)) ^ (1 / 3 : ℝ))))) ≤
      ENNReal.ofReal (256 * D) * ENNReal.ofReal A⁻¹ * (C * C₁ * Q) * (((t - t₀ : ℕ) : ℝ≥0∞) * ∫⁻ y, V b y) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ENNReal.ofReal (256 * D) * ENNReal.ofReal A⁻¹ * (C * C₁ * Q) := ⟨_, rfl⟩
  have hδ' : ENNReal.ofReal (256 * δ ^ 2) * ENNReal.ofReal D * (ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ⁻¹) =
      ENNReal.ofReal (256 * D) := by
    have hi : 0 ≤ δ⁻¹ := inv_nonneg.2 hδ.le
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hi, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h := mul_inv_cancel₀ hδ.ne'
    linear_combination 256 * D * (δ * δ⁻¹ + 1) * h
  have h1 : ∀ i ∈ S, ENNReal.ofReal (rl r₀ (dep i))⁻¹ * (ENNReal.ofReal (256 * δ ^ 2) * (ENNReal.ofReal D *
      (ENNReal.ofReal A⁻¹ * ((C * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in iv l dep r₀ i, V b y)) *
        ∏ j ∈ univ.erase b, (C₁ * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in iv l dep r₀ i, V j y)) ^ (1 / 3 : ℝ))))) ≤
      Λ * ∫⁻ y in iv l dep r₀ i, V b y := by
    intro i hi
    have hr := rl_pos hr₀ (dep i)
    have h3 : ENNReal.ofReal (rl r₀ (dep i))⁻¹ * ENNReal.ofReal (rl r₀ (dep i)) = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
    have h2 : ∏ j ∈ univ.erase b, (C₁ * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in iv l dep r₀ i, V j y)) ^ (1 / 3 : ℝ) ≤
        C₁ * (ENNReal.ofReal δ⁻¹ * (Q * ENNReal.ofReal (rl r₀ (dep i)))) :=
      three_mass (M := fun j => C₁ * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in iv l dep r₀ i, V j y)) b fun j _ =>
        mul_le_mul_right (mul_le_mul_right (hQ i hi j) _) _
    calc ENNReal.ofReal (rl r₀ (dep i))⁻¹ * (ENNReal.ofReal (256 * δ ^ 2) * (ENNReal.ofReal D *
          (ENNReal.ofReal A⁻¹ * ((C * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in iv l dep r₀ i, V b y)) *
            ∏ j ∈ univ.erase b, (C₁ * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in iv l dep r₀ i, V j y)) ^ (1 / 3 : ℝ))))) ≤
          ENNReal.ofReal (rl r₀ (dep i))⁻¹ * (ENNReal.ofReal (256 * δ ^ 2) * (ENNReal.ofReal D *
          (ENNReal.ofReal A⁻¹ * ((C * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in iv l dep r₀ i, V b y)) *
            (C₁ * (ENNReal.ofReal δ⁻¹ * (Q * ENNReal.ofReal (rl r₀ (dep i))))))))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right h2 _) _) _) _) _
      _ = (ENNReal.ofReal (rl r₀ (dep i))⁻¹ * ENNReal.ofReal (rl r₀ (dep i))) *
          ((ENNReal.ofReal (256 * δ ^ 2) * ENNReal.ofReal D * (ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ⁻¹)) *
            ENNReal.ofReal A⁻¹ * (C * C₁ * Q) * ∫⁻ y in iv l dep r₀ i, V b y) := by ring
      _ = Λ * ∫⁻ y in iv l dep r₀ i, V b y := by rw [h3, one_mul, hδ', hΛ]
  rw [← hΛ]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_right (depth_one S dep ht (level_mass hd (V b))) _

end Sums

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 56–57): the Hölder inequalities of the last step

"The fast progression Hölder estimate, followed by Hölder of exponent four in `(γ, σ)` and spatial Hölder with the exponents
`p_j`, bounds the last display by `C_q C_N(q) ∏_j ‖M_q g_j‖_{L^{p_j}_y L⁴_{γ,σ} L^{h_j}_w}`."

* `fnm`, `rnm`, `mnm` — the norms in the fast variable, then in the random variables, then in space;
* **`main_holder`** — the inequality above, for all nonnegative measurable functions, with fast exponents `h_j ≥ 2`;
* `brs_norm`, **`brs_space`** — the mixed norm of a burst input is at most `(2cδ ∑_n A(n)^p)^{1/p}`, where `A(n)` is the
  norm in the fast and random variables at the index `n`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open scoped ENNReal Classical

noncomputable section

variable {Θ : Type*} [MeasurableSpace Θ] {τ : Measure Θ} [SFinite τ]

/-- The norm in the fast variable. -/
def fnm (h : ℝ) (φ : Cir → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ ω, φ ω ^ h) ^ (1 / h)

/-- The norm in the fast variable, then `L⁴` in the random variables. -/
def rnm (τ : Measure Θ) (h : ℝ) (φ : Θ → Cir → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ θ, fnm h (φ θ) ^ (4 : ℝ) ∂τ) ^ (1 / 4 : ℝ)

/-- The full mixed norm. -/
def mnm (τ : Measure Θ) (p h : ℝ) (φ : ℝ → Θ → Cir → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ y, rnm τ h (φ y) ^ p) ^ (1 / p)

theorem fnm_meas {X : Type*} [MeasurableSpace X] (h : ℝ) {φ : X → Cir → ℝ≥0∞} (hφ : Measurable (Function.uncurry φ)) :
    Measurable fun x => fnm h (φ x) :=
  (hφ.pow_const h).lintegral_prod_right'.pow_const _

theorem rnm_meas (h : ℝ) {φ : ℝ → Θ → Cir → ℝ≥0∞} (hφ : Measurable fun q : (ℝ × Θ) × Cir => φ q.1.1 q.1.2 q.2) :
    Measurable fun y => rnm τ h (φ y) := by
  have h1 : Measurable fun x : ℝ × Θ => fnm h (φ x.1 x.2) := fnm_meas (X := ℝ × Θ) (φ := fun x => φ x.1 x.2) h hφ
  exact (h1.pow_const (4 : ℝ)).lintegral_prod_right'.pow_const _

/-- The fast estimate with exponents at least two. -/
theorem fast_holder {φ : Fin 4 → Cir → ℝ≥0∞} (hφ : ∀ j, Measurable (φ j)) {h : Fin 4 → ℝ} (hh : ∀ j, 2 ≤ h j) :
    ∫⁻ p : Cir × Cir, ∏ j, φ j (tj j p) ≤ ∏ j, fnm (h j) (φ j) := by
  refine (prog_two dil_circle hφ).trans (Finset.prod_le_prod fun j _ => ?_)
  have h1 := circle_norm_mono (hφ j) (by norm_num : (0 : ℝ) < 2) (hh j)
  unfold fnm
  simpa only [ENNReal.rpow_two] using h1

/-- **The three Hölder inequalities.** -/
theorem main_holder {φ : Fin 4 → ℝ → Θ → Cir → ℝ≥0∞}
    (hφ : ∀ j, Measurable fun q : (ℝ × Θ) × Cir => φ j q.1.1 q.1.2 q.2) {h p : Fin 4 → ℝ} (hh : ∀ j, 2 ≤ h j)
    (hp : ∀ j, 0 < p j) (hsum : ∑ j, 1 / p j = 1) :
    ∫⁻ y, ∫⁻ θ, (∫⁻ q : Cir × Cir, ∏ j, φ j y θ (tj j q)) ∂τ ≤ ∏ j, mnm τ (p j) (h j) (φ j) := by
  have m1 : ∀ j y θ, Measurable (φ j y θ) := fun j y θ => by
    have b := (hφ j).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Cir => ((y, θ), ω))
    exact b
  have m2 : ∀ j y, Measurable (Function.uncurry (φ j y)) := fun j y =>
    (hφ j).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have m3 : ∀ j y, Measurable fun θ => fnm (h j) (φ j y θ) := fun j y => fnm_meas (h j) (m2 j y)
  have hsum4 : ∑ _j : Fin 4, (1 / 4 : ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin]
    norm_num
  have root4 : ∀ x : ℝ≥0∞, (x ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = x := by
    intro x
    rw [← ENNReal.rpow_mul]
    norm_num
  -- the fast variable and the random variables
  have h1 : ∀ y, ∫⁻ θ, (∫⁻ q : Cir × Cir, ∏ j, φ j y θ (tj j q)) ∂τ ≤ ∏ j, rnm τ (h j) (φ j y) := by
    intro y
    calc ∫⁻ θ, (∫⁻ q : Cir × Cir, ∏ j, φ j y θ (tj j q)) ∂τ ≤ ∫⁻ θ, ∏ j, fnm (h j) (φ j y θ) ∂τ :=
          lintegral_mono fun θ => fast_holder (fun j => m1 j y θ) hh
      _ = ∫⁻ θ, ∏ j, (fnm (h j) (φ j y θ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ∂τ :=
          lintegral_congr fun θ => prod_congr rfl fun j _ => (root4 _).symm
      _ ≤ ∏ j, (∫⁻ θ, fnm (h j) (φ j y θ) ^ (4 : ℝ) ∂τ) ^ (1 / 4 : ℝ) :=
          ENNReal.lintegral_prod_norm_pow_le univ (f := fun j θ => fnm (h j) (φ j y θ) ^ (4 : ℝ))
            (p := fun _ => (1 / 4 : ℝ)) (fun j _ => ((m3 j y).pow_const (4 : ℝ)).aemeasurable) hsum4
            fun _ _ => by norm_num
  have rootp : ∀ (j : Fin 4) (x : ℝ≥0∞), (x ^ p j) ^ (1 / p j) = x := by
    intro j x
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (hp j).ne', ENNReal.rpow_one]
  -- the spatial variable
  calc ∫⁻ y, ∫⁻ θ, (∫⁻ q : Cir × Cir, ∏ j, φ j y θ (tj j q)) ∂τ ≤ ∫⁻ y, ∏ j, rnm τ (h j) (φ j y) := lintegral_mono h1
    _ = ∫⁻ y, ∏ j, (rnm τ (h j) (φ j y) ^ p j) ^ (1 / p j) :=
        lintegral_congr fun y => prod_congr rfl fun j _ => (rootp j _).symm
    _ ≤ ∏ j, (∫⁻ y, rnm τ (h j) (φ j y) ^ p j) ^ (1 / p j) :=
        ENNReal.lintegral_prod_norm_pow_le univ (f := fun j y => rnm τ (h j) (φ j y) ^ p j) (p := fun j => 1 / p j)
          (fun j _ => ((rnm_meas (h j) (hφ j)).pow_const (p j)).aemeasurable) hsum
          fun j _ => (one_div_pos.2 (hp j)).le

/-! ### Burst inputs -/

variable {c δ : ℝ}

theorem fnm_zero {h : ℝ} (hh : 0 < h) : fnm h (fun _ => 0) = 0 := by
  unfold fnm
  simp only [ENNReal.zero_rpow_of_pos hh, lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 hh)]

theorem rnm_zero {h : ℝ} (hh : 0 < h) : rnm τ h (fun _ _ => 0) = 0 := by
  unfold rnm
  simp only [fnm_zero hh, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4), lintegral_zero,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

/-- The norm of a burst input at the point `y`. -/
theorem brs_norm {h : ℝ} (hh : 0 < h) (G : ℤ → Θ → Cir → ℂ) (y : ℝ) :
    rnm τ h (fun θ ω => ‖brs c δ (fun n => G n θ ω) y‖ₑ) =
      if |y / δ - round (y / δ)| < c then rnm τ h (fun θ ω => ‖G (round (y / δ)) θ ω‖ₑ) else 0 := by
  by_cases hy : |y / δ - round (y / δ)| < c
  · rw [if_pos hy]
    have e : (fun θ ω => ‖brs c δ (fun n => G n θ ω) y‖ₑ) = fun θ ω => ‖G (round (y / δ)) θ ω‖ₑ := by
      funext θ ω
      unfold brs
      rw [if_pos hy]
    rw [e]
  · rw [if_neg hy]
    have e : (fun (θ : Θ) (ω : Cir) => ‖brs c δ (fun n => G n θ ω) y‖ₑ) = fun _ _ => 0 := by
      funext θ ω
      unfold brs
      rw [if_neg hy, enorm_zero]
    rw [e, rnm_zero hh]

/-- **The mixed norm of a burst input.** -/
theorem brs_space (hδ : 0 < δ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h) (G : ℤ → Θ → Cir → ℂ) :
    mnm τ p h (fun y θ ω => ‖brs c δ (fun n => G n θ ω) y‖ₑ) ≤
      (ENNReal.ofReal (2 * c * δ) * ∑' n, rnm τ h (fun θ ω => ‖G n θ ω‖ₑ) ^ p) ^ (1 / p) := by
  refine ENNReal.rpow_le_rpow ?_ (one_div_pos.2 hp).le
  obtain ⟨X, hX⟩ : ∃ X : ℤ → ℝ≥0∞, X = fun (n : ℤ) => rnm τ h (fun θ ω => ‖G n θ ω‖ₑ) ^ p := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℤ → Set ℝ, W = fun (n : ℤ) => Set.Ioo (δ * (n - c)) (δ * (n + c)) := ⟨_, rfl⟩
  have mW : ∀ n, MeasurableSet (W n) := by
    intro n
    rw [hW]
    exact measurableSet_Ioo
  have hpt : ∀ y, rnm τ h (fun θ ω => ‖brs c δ (fun n => G n θ ω) y‖ₑ) ^ p ≤ ∑' n, (W n).indicator (fun _ => X n) y := by
    intro y
    rw [brs_norm hh]
    by_cases hy : |y / δ - round (y / δ)| < c
    · rw [if_pos hy]
      have hmem : y ∈ W (round (y / δ)) := by
        obtain ⟨h1, h2⟩ := abs_lt.1 hy
        have k : δ * (y / δ) = y := mul_div_cancel₀ _ hδ.ne'
        have h3 : δ * ((round (y / δ) : ℤ) - c) < δ * (y / δ) := mul_lt_mul_of_pos_left (by linarith) hδ
        have h4 : δ * (y / δ) < δ * ((round (y / δ) : ℤ) + c) := mul_lt_mul_of_pos_left (by linarith) hδ
        rw [k] at h3 h4
        rw [hW]
        exact ⟨h3, h4⟩
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (round (y / δ)))
      rw [Set.indicator_of_mem hmem, hX]
    · rw [if_neg hy, ENNReal.zero_rpow_of_pos hp]
      exact zero_le
  have hvol : ∀ n, volume (W n) = ENNReal.ofReal (2 * c * δ) := by
    intro n
    rw [hW]
    show volume (Set.Ioo (δ * ((n : ℝ) - c)) (δ * (n + c))) = ENNReal.ofReal (2 * c * δ)
    rw [Real.volume_Ioo]
    congr 1
    ring
  calc ∫⁻ y, rnm τ h (fun θ ω => ‖brs c δ (fun n => G n θ ω) y‖ₑ) ^ p ≤ ∫⁻ y, ∑' n, (W n).indicator (fun _ => X n) y :=
        lintegral_mono hpt
    _ = ∑' n, ∫⁻ y, (W n).indicator (fun _ => X n) y :=
        lintegral_tsum fun n => (measurable_const.indicator (mW n)).aemeasurable
    _ = ∑' n, ENNReal.ofReal (2 * c * δ) * X n := by
        refine tsum_congr fun n => ?_
        rw [lintegral_indicator (mW n), setLIntegral_const, hvol n, mul_comm]
    _ = ENNReal.ofReal (2 * c * δ) * ∑' n, X n := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (2 * c * δ) * ∑' n, rnm τ h (fun θ ω => ‖G n θ ω‖ₑ) ^ p := by rw [hX]

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 56–57): the constant `C_N(q)` and Lemma 7.1 for the burst inputs

* `form_prod`, `cell_form` — the local form as an integral over the plane;
* `marg_of` — the support margin of an admissible kernel;
* `brs_inputs` — burst inputs are compactly supported and in every `L^q`;
* **`cn_plane`** — the definition of `C_N(q)` for plane integrals;
* `sum_lint_le` — finite sums of lower integrals;
* `main_point`, **`main_iter`** — "it remains to bound `C_N(q) ∫ ∫ E ∏ M_q g_j`": the averaged burst forms of all intervals;
* **`max_mixed`** — Lemma 7.1 for `M_q`, in the order of norms `L^p_y L⁴_θ L^h_ω`. It is derived from the
  scalar weighted maximal theorem and Rubio de Francia extrapolation, which are proved in `Classical/`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open VonNeumann (Admissible)
open Native (outerDensity)
open scoped ENNReal Classical

noncomputable section

/-! ### The form as an integral over the plane -/

theorem pc_eq (x t : ℝ) (j : Fin 4) : progressionCoordinate x t j = yj j (x, t) := by
  show x + ((j : ℕ) : ℝ) * t = x + ((((j : ℕ) : ℤ)) : ℝ) * t
  rw [Int.cast_natCast]

theorem form_prod {a r D : ℝ} {w : ℝ → ℝ → ℂ} (hw : Admissible a r D w) {z : Fin 4 → ℝ → ℂ} (hz : ∀ j, Measurable (z j))
    (hf : ∀ j, ∫⁻ y, ‖z j y‖ₑ ^ 2 ≠ ⊤) :
    fourLinearLocalForm r w z = (r : ℂ)⁻¹ ^ 2 * ∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, z j (yj j p) := by
  have hi : Integrable (fun p : ℝ × ℝ => w p.1 p.2 * ∏ j, z j (yj j p)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (prog_integrable hz hf).bdd_mul hw.smooth.continuous.aestronglyMeasurable (ae_of_all _ hw.b0)
  have h1 : ∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, z j (yj j p) = ∫ x, ∫ t, w x t * ∏ j, z j (yj j (x, t)) := integral_prod _ hi
  rw [h1]
  unfold fourLinearLocalForm
  simp only [pc_eq]

theorem cell_form {a r D : ℝ} (hr : 0 < r) {w : ℝ → ℝ → ℂ} (hw : Admissible a r D w) {z : Fin 4 → ℝ → ℂ}
    (hz : ∀ j, Measurable (z j)) (hf : ∀ j, ∫⁻ y, ‖z j y‖ₑ ^ 2 ≠ ⊤) :
    ENNReal.ofReal r * ENNReal.ofReal ‖fourLinearLocalForm r w z‖ =
      ENNReal.ofReal r⁻¹ * ‖∫ p : ℝ × ℝ, w p.1 p.2 * ∏ j, z j (yj j p)‖ₑ := by
  rw [form_prod hw hz hf, ← ofReal_norm, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), norm_mul,
    norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
  congr 1
  have h := mul_inv_cancel₀ hr.ne'
  rw [sq, ← mul_assoc, ← mul_assoc, h, one_mul]

theorem marg_of {L : GridLattice} {I : GridCell} {c0 C0 : ℝ} {w : ℝ → ℝ → ℂ} (hw : AdmissibleKernel L I c0 C0 w) :
    Marg (cellLeft L I) (L.scale I.1) (c0 * L.scale I.1) w := by
  intro x t h j
  have h1 := hw.2.1 x t h j
  rw [pc_eq] at h1
  exact h1

/-! ### Burst inputs are admissible inputs -/

theorem brs_bound {c δ : ℝ} {Γ : ℤ → ℂ} {B : Finset ℤ} (hB : ∀ n ∉ B, Γ n = 0) (y : ℝ) :
    ‖brs c δ Γ y‖ ≤ ∑ n ∈ B, ‖Γ n‖ := by
  have h0 : 0 ≤ ∑ n ∈ B, ‖Γ n‖ := sum_nonneg fun _ _ => norm_nonneg _
  unfold brs
  by_cases h : |y / δ - round (y / δ)| < c
  · rw [if_pos h]
    by_cases hn : round (y / δ) ∈ B
    · exact single_le_sum (f := fun n => ‖Γ n‖) (fun _ _ => norm_nonneg _) hn
    · rw [hB _ hn, norm_zero]
      exact h0
  · rw [if_neg h, norm_zero]
    exact h0

/-- A bounded interval which contains the support of the bursts. -/
theorem brs_supp {c δ : ℝ} (hδ : 0 < δ) (hc : c ≤ 1) {B : Finset ℤ} :
    ∃ M : ℝ, ∀ Γ : ℤ → ℂ, (∀ n ∉ B, Γ n = 0) → ∀ y ∉ Set.Icc (-M) M, brs c δ Γ y = 0 := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ n ∈ B, |(n : ℝ)| ≤ T :=
    ⟨∑ n ∈ B, |(n : ℝ)|, fun n hn => single_le_sum (f := fun n : ℤ => |(n : ℝ)|) (fun _ _ => abs_nonneg _) hn⟩
  refine ⟨δ * (T + 1), fun Γ hB y hy => ?_⟩
  unfold brs
  by_cases h : |y / δ - round (y / δ)| < c
  · rw [if_pos h]
    refine hB _ fun hn => hy ?_
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    obtain ⟨h3, h4⟩ := abs_le.1 (hT _ hn)
    have k : δ * (y / δ) = y := mul_div_cancel₀ _ hδ.ne'
    have h5 : δ * (y / δ) ≤ δ * (T + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have h6 : δ * (-(T + 1)) ≤ δ * (y / δ) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    rw [k] at h5 h6
    exact ⟨by linarith, h5⟩
  · rw [if_neg h]

theorem brs_inputs {c δ q : ℝ} (hδ : 0 < δ) (hc : c ≤ 1) {B : Finset ℤ} {Γ : Fin 4 → ℤ → ℂ} (hB : ∀ j, ∀ n ∉ B, Γ j n = 0) :
    CompactInputs q fun j => brs c δ (Γ j) := by
  obtain ⟨M, hM⟩ := brs_supp (B := B) hδ hc
  intro j
  have h0 := hM (Γ j) (hB j)
  refine ⟨HasCompactSupport.intro isCompact_Icc h0, ?_⟩
  have e : (Set.Icc (-M) M).indicator (brs c δ (Γ j)) = brs c δ (Γ j) := by
    funext y
    by_cases hy : y ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, h0 y hy]
  show MemLp (brs c δ (Γ j)) (ENNReal.ofReal q) volume
  rw [← e, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-M) M)) :=
    ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound (brs_meas c δ (Γ j)).aestronglyMeasurable (∑ n ∈ B, ‖Γ j n‖) (ae_of_all _ (brs_bound (hB j)))

theorem brs_l2 {c δ : ℝ} (hδ : 0 < δ) {B : Finset ℤ} {Γ : ℤ → ℂ} (hB : ∀ n ∉ B, Γ n = 0) :
    ∫⁻ y, ‖brs c δ Γ y‖ₑ ^ 2 ≠ ⊤ := by
  have φ0 : ‖(0 : ℂ)‖ₑ ^ 2 = 0 := by rw [enorm_zero, zero_pow two_ne_zero]
  have h1 := brs_mass (c := c) hδ MeasurableSet.univ Γ (φ := fun x => ‖x‖ₑ ^ 2) φ0
  rw [Measure.restrict_univ] at h1
  refine (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)).ne
  have h2 : ∀ n ∉ B, (if Meets c δ Set.univ n then ‖Γ n‖ₑ ^ 2 else 0) = 0 := by
    intro n hn
    rw [hB n hn, φ0, ite_self]
  rw [tsum_eq_sum h2]
  refine ENNReal.sum_lt_top.2 fun n _ => ?_
  by_cases h : Meets c δ Set.univ n
  · rw [if_pos h]
    exact ENNReal.pow_lt_top enorm_lt_top
  · rw [if_neg h]
    exact ENNReal.zero_lt_top

/-! ### The constant `C_N(q)` -/

variable {L : GridLattice} {S : Finset GridCell} {N : ℕ} {c0 C0 q : ℝ} {w : GridCell → ℝ → ℝ → ℂ}

/-- **The definition of `C_N(q)`, for plane integrals.** The summand `1` covers an infinite maximal integral. -/
theorem cn_plane (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 ≤ q) (hN : CellDepthRange S N)
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) {g : Fin 4 → ℝ → ℂ} (hg : CompactInputs q g)
    (mg : ∀ j, Measurable (g j)) (h2 : ∀ j, ∫⁻ y, ‖g j y‖ₑ ^ 2 ≠ ⊤) :
    ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, g j (yj j p)‖ₑ ≤
      (1 + localFormConstant c0 C0 q N) * cellMaximalIntegral q g := by
  have e : ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, g j (yj j p)‖ₑ =
      localFormSum L S w g :=
    sum_congr rfl fun I hI => (cell_form (L.scale_pos I.1) (admissible_of_gridCell hc0 hC0 (hw I hI)) mg h2).symm
  rw [e]
  by_cases ht : cellMaximalIntegral q g = ⊤
  · have h1 : (1 + localFormConstant c0 C0 q N) ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
    rw [ht, ENNReal.mul_top h1]
    exact le_top
  · exact (Native.CN_spec_finite_native c0 C0 q hc0 hq N L S w g hN hw hg ht).trans (mul_le_mul_left le_add_self _)

/-- Finite sums of lower integrals, with no measurability. -/
theorem sum_lint_le {X ι : Type*} [MeasurableSpace X] (ν : Measure X) (T : Finset ι) {k : ι → ℝ≥0∞} (hk : ∀ i, k i ≠ ⊤)
    (F : ι → X → ℝ≥0∞) : ∑ i ∈ T, k i * ∫⁻ x, F i x ∂ν ≤ ∫⁻ x, ∑ i ∈ T, k i * F i x ∂ν := by
  induction T using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact zero_le
  | insert i T hi ih =>
    rw [sum_insert hi, ← lintegral_const_mul' _ _ (hk i)]
    refine (add_le_add_right ih _).trans ((le_lintegral_add _ _).trans (le_of_eq ?_))
    exact lintegral_congr fun x => by rw [sum_insert hi]

/-! ### Joint measurability -/

section Joint

variable {X : Type*} [MeasurableSpace X] {c δ : ℝ}

theorem brs_joint {H : ℤ → X → ℂ} (hH : ∀ n, Measurable (H n)) :
    Measurable fun p : ℝ × X => brs c δ (fun n => H n p.2) p.1 := by
  have m1 : Measurable fun y : ℝ => y / δ := measurable_id.div_const δ
  have m2 : Measurable fun y : ℝ => round (y / δ) := by
    have e : (fun y : ℝ => round (y / δ)) = fun y => ⌊y / δ + 1 / 2⌋ := funext fun y => round_eq _
    rw [e]
    exact Int.measurable_floor.comp (m1.add_const _)
  have m3 : Measurable fun y : ℝ => |y / δ - round (y / δ)| := by
    have m4 : Measurable fun y : ℝ => ((round (y / δ) : ℤ) : ℝ) := Measurable.of_discrete.comp m2
    exact continuous_abs.measurable.comp (m1.sub m4)
  have m5 : Measurable fun p : ℤ × X => H p.1 p.2 := measurable_from_prod_countable_right hH
  have m6 : Measurable fun p : ℝ × X => H (round (p.1 / δ)) p.2 :=
    m5.comp ((m2.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.ite (measurableSet_lt (m3.comp measurable_fst) measurable_const) m6 measurable_const

theorem dens_eq (q : ℝ) (hq : 0 ≤ q) (g : ℝ → ℂ) (y : ℝ) : outerDensity q g y = ‖g y‖ₑ ^ q := by
  show ENNReal.ofReal (Real.rpow ‖g y‖ q) = ‖g y‖ₑ ^ q
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq]
  rfl

theorem mq_joint {q : ℝ} (hq : 0 < q) {F : X → ℝ → ℂ} (hF : Measurable fun p : ℝ × X => F p.2 p.1) :
    Measurable fun p : ℝ × X => cellMaximal q (F p.2) p.1 := by
  have h1 : Measurable fun p : ℝ × X => outerDensity q (F p.2) p.1 := by
    have e : (fun p : ℝ × X => outerDensity q (F p.2) p.1) = fun p => ‖F p.2 p.1‖ₑ ^ q := funext fun p => dens_eq q hq.le _ _
    rw [e]
    exact hF.enorm.pow_const q
  have h2 := param_maximal_measurable (fun y x => outerDensity q (F x) y) h1
  have e : (fun p : ℝ × X => cellMaximal q (F p.2) p.1) = fun p => hlMaximal (fun y => outerDensity q (F p.2) y) p.1 ^ q⁻¹ :=
    funext fun p => Native.mq_eq_maximal_root q hq (F p.2) p.1
  rw [e]
  exact h2.pow_const _

end Joint

/-! ### The averaged burst forms -/

section Average

variable {Θ : Type*} [MeasurableSpace Θ] {τ : Measure Θ} [SFinite τ] {c δ : ℝ} {G : Fin 4 → ℤ → Θ → Cir → ℂ}

/-- `M_q g_j` as a function of the point, the random variables and the fast variable. -/
def mqf (q c δ : ℝ) (G : Fin 4 → ℤ → Θ → Cir → ℂ) (j : Fin 4) (y : ℝ) (θ : Θ) (ω : Cir) : ℝ≥0∞ :=
  cellMaximal q (brs c δ fun n => G j n θ ω) y

theorem mqf_meas (hq : 0 < q) (mG : ∀ j n, Measurable fun p : Θ × Cir => G j n p.1 p.2) (j : Fin 4) :
    Measurable fun p : (ℝ × Θ) × Cir => mqf q c δ G j p.1.1 p.1.2 p.2 := by
  have h1 : Measurable fun p : ℝ × (Θ × Cir) => brs c δ (fun n => G j n p.2.1 p.2.2) p.1 :=
    brs_joint (H := fun n (x : Θ × Cir) => G j n x.1 x.2) (mG j)
  have h2 := mq_joint hq (F := fun (x : Θ × Cir) => brs c δ fun n => G j n x.1 x.2) h1
  exact h2.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem slot_joint (hq : 0 < q) (mG : ∀ j n, Measurable fun p : Θ × Cir => G j n p.1 p.2) :
    Measurable fun x : (ℝ × Θ) × (Cir × Cir) => ∏ j, mqf q c δ G j x.1.1 x.1.2 (tj j x.2) :=
  Finset.measurable_prod _ fun j _ =>
    (mqf_meas (c := c) (δ := δ) hq mG j).comp (measurable_fst.prodMk ((tj_cont j).measurable.comp measurable_snd))

/-- The burst forms of all intervals, averaged over the fast torus, for fixed random variables. -/
theorem main_point (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 ≤ q) (hN : CellDepthRange S N)
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) (hδ : 0 < δ) (hc : c ≤ 1)
    (mG : ∀ j n, Measurable fun p : Θ × Cir => G j n p.1 p.2) {B : Finset ℤ} (hB : ∀ j, ∀ n ∉ B, ∀ θ ω, G j n θ ω = 0)
    (θ : Θ) : ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ∫⁻ p, ‖bfm c δ (w I) (fun j n => G j n θ) p‖ₑ ≤
      (1 + localFormConstant c0 C0 q N) * ∫⁻ y, ∫⁻ p : Cir × Cir, ∏ j, mqf q c δ G j y θ (tj j p) := by
  have hk : ∀ I : GridCell, ENNReal.ofReal (L.scale I.1)⁻¹ ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hCt : (1 + localFormConstant c0 C0 q N) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (Native.CN_finite_native c0 C0 q hc0 hq N).ne⟩
  have hq0 : 0 < q := by linarith
  have mF := slot_joint (c := c) (δ := δ) hq0 mG
  have h1 : ∀ p, ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ‖bfm c δ (w I) (fun j n => G j n θ) p‖ₑ ≤
      (1 + localFormConstant c0 C0 q N) * ∫⁻ y, ∏ j, mqf q c δ G j y θ (tj j p) := by
    intro p
    exact cn_plane hc0 hC0 hq hN hw (g := fun j => brs c δ fun n => G j n θ (tj j p))
      (brs_inputs hδ hc fun j n hn => hB j n hn θ (tj j p)) (fun j => brs_meas c δ _)
      fun j => brs_l2 hδ fun n hn => hB j n hn θ (tj j p)
  have m1 : Measurable (Function.uncurry fun (p : Cir × Cir) (y : ℝ) => ∏ j, mqf q c δ G j y θ (tj j p)) :=
    mF.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  calc ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ∫⁻ p, ‖bfm c δ (w I) (fun j n => G j n θ) p‖ₑ
      ≤ ∫⁻ p, ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ‖bfm c δ (w I) (fun j n => G j n θ) p‖ₑ :=
        sum_lint_le _ S hk fun I p => ‖bfm c δ (w I) (fun j n => G j n θ) p‖ₑ
    _ ≤ ∫⁻ p : Cir × Cir, (1 + localFormConstant c0 C0 q N) * ∫⁻ y, ∏ j, mqf q c δ G j y θ (tj j p) := lintegral_mono h1
    _ = (1 + localFormConstant c0 C0 q N) * ∫⁻ p : Cir × Cir, ∫⁻ y, ∏ j, mqf q c δ G j y θ (tj j p) := lintegral_const_mul' _ _ hCt
    _ = (1 + localFormConstant c0 C0 q N) * ∫⁻ y, ∫⁻ p : Cir × Cir, ∏ j, mqf q c δ G j y θ (tj j p) := by
        rw [lintegral_lintegral_swap (f := fun (p : Cir × Cir) (y : ℝ) => ∏ j, mqf q c δ G j y θ (tj j p)) m1.aemeasurable]

theorem inner_joint (hq : 0 < q) (mG : ∀ j n, Measurable fun p : Θ × Cir => G j n p.1 p.2) :
    Measurable (Function.uncurry fun (θ : Θ) (y : ℝ) => ∫⁻ p : Cir × Cir, ∏ j, mqf q c δ G j y θ (tj j p)) := by
  have h3 := (slot_joint (c := c) (δ := δ) hq mG).lintegral_prod_right' (ν := (volume : Measure (Cir × Cir)))
  exact h3.comp measurable_swap

/-- **The main term**: the burst forms of all intervals, averaged over the fast torus, `g` and the signs. -/
theorem main_iter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {G : Fin 4 → ℤ → Ω × Cir → Cir → ℂ}
    (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 ≤ q) (hN : CellDepthRange S N)
    (hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) (hδ : 0 < δ) (hc : c ≤ 1)
    (mG : ∀ j n, Measurable fun p : (Ω × Cir) × Cir => G j n p.1 p.2) {B : Finset ℤ}
    (hB : ∀ j, ∀ n ∉ B, ∀ θ ω, G j n θ ω = 0) :
    ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ *
        ∫⁻ σ, (∫⁻ g, ∫⁻ p, ‖bfm c δ (w I) (fun j n => G j n (σ, g)) p‖ₑ) ∂P ≤
      (1 + localFormConstant c0 C0 q N) *
        ∫⁻ y, ∫⁻ θ, (∫⁻ p : Cir × Cir, ∏ j, mqf q c δ G j y θ (tj j p)) ∂(P.prod (volume : Measure Cir)) := by
  have hk : ∀ I : GridCell, ENNReal.ofReal (L.scale I.1)⁻¹ ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hCt : (1 + localFormConstant c0 C0 q N) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (Native.CN_finite_native c0 C0 q hc0 hq N).ne⟩
  have hq0 : 0 < q := by linarith
  have m2 := inner_joint (c := c) (δ := δ) hq0 mG
  have m3 : Measurable fun θ : Ω × Cir => ∫⁻ y, ∫⁻ p : Cir × Cir, ∏ j, mqf q c δ G j y θ (tj j p) := m2.lintegral_prod_right'
  calc ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ∫⁻ σ, (∫⁻ g, ∫⁻ p, ‖bfm c δ (w I) (fun j n => G j n (σ, g)) p‖ₑ) ∂P
      ≤ ∫⁻ σ, (∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ∫⁻ g, ∫⁻ p, ‖bfm c δ (w I) (fun j n => G j n (σ, g)) p‖ₑ) ∂P :=
        sum_lint_le P S hk fun I σ => ∫⁻ g, ∫⁻ p, ‖bfm c δ (w I) (fun j n => G j n (σ, g)) p‖ₑ
    _ ≤ ∫⁻ σ, (∫⁻ g, ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ∫⁻ p, ‖bfm c δ (w I) (fun j n => G j n (σ, g)) p‖ₑ) ∂P :=
        lintegral_mono fun σ => sum_lint_le _ S hk fun I g => ∫⁻ p, ‖bfm c δ (w I) (fun j n => G j n (σ, g)) p‖ₑ
    _ ≤ ∫⁻ σ, (∫⁻ g, (1 + localFormConstant c0 C0 q N) * ∫⁻ y, ∫⁻ p : Cir × Cir, ∏ j, mqf q c δ G j y (σ, g) (tj j p)) ∂P :=
        lintegral_mono fun σ => lintegral_mono fun g => main_point hc0 hC0 hq hN hw hδ hc mG hB (σ, g)
    _ = ∫⁻ σ, ((1 + localFormConstant c0 C0 q N) * ∫⁻ g, ∫⁻ y, ∫⁻ p : Cir × Cir, ∏ j, mqf q c δ G j y (σ, g) (tj j p)) ∂P :=
        lintegral_congr fun σ => lintegral_const_mul' _ _ hCt
    _ = (1 + localFormConstant c0 C0 q N) * ∫⁻ σ, (∫⁻ g, ∫⁻ y, ∫⁻ p : Cir × Cir, ∏ j, mqf q c δ G j y (σ, g) (tj j p)) ∂P :=
        lintegral_const_mul' _ _ hCt
    _ = (1 + localFormConstant c0 C0 q N) *
          ∫⁻ θ, (∫⁻ y, ∫⁻ p : Cir × Cir, ∏ j, mqf q c δ G j y θ (tj j p)) ∂(P.prod (volume : Measure Cir)) := by
        rw [lintegral_prod _ m3.aemeasurable]
    _ = _ := by
        rw [lintegral_lintegral_swap
          (f := fun (θ : Ω × Cir) (y : ℝ) => ∫⁻ p : Cir × Cir, ∏ j, mqf q c δ G j y θ (tj j p)) m2.aemeasurable]

end Average

/-! ### Lemma 7.1 for the operator `M_q` -/

theorem mnm_mag {Θ : Type*} [MeasurableSpace Θ] (τ : Measure Θ) (p h : ℝ) (φ : ℝ → Θ → Cir → ℝ≥0∞) :
    mnm τ p h φ = mixedMagnitude (volume : Measure ℝ) τ (volume : Measure Cir) p 4 h φ := rfl

theorem weighted_one {Θ : Type*} [MeasurableSpace Θ] (τ : Measure Θ) (r s t : ℝ) (g : ℝ → Θ → Cir → ℝ≥0∞) :
    weightedMixedNorm τ (volume : Measure Cir) r s t (fun _ => 1) g =
      mixedMagnitude (volume : Measure ℝ) τ (volume : Measure Cir) r s t g := by
  unfold weightedMixedNorm weightedPower mixedMagnitude
  simp only [mul_one]
  rfl

/-- **Lemma 7.1 for `M_q`**, without weight, in the order of norms of the last step. -/
theorem max_mixed (hscalar : WeightedMaximalBound) (hextrap : RubioDeFranciaExtrapolation) {q p h : ℝ} (hq : 0 < q)
    (hp : q < p) (h4 : q < 4) (hh : q < h) :
    ∃ Cm : ℝ≥0∞, Cm ≠ ⊤ ∧ ∀ (Θ : Type) [MeasurableSpace Θ] (τ : Measure Θ) [IsFiniteMeasure τ] (F : Θ × Cir → ℝ → ℂ),
      (Measurable fun x : ℝ × (Θ × Cir) => F x.2 x.1) →
      mnm τ p h (fun y θ ω => cellMaximal q (F (θ, ω)) y) ≤ Cm * mnm τ p h (fun y θ ω => ‖F (θ, ω) y‖ₑ) := by
  have k1 : 1 < p / q := (one_lt_div hq).2 hp
  have k2 : 1 < 4 / q := (one_lt_div hq).2 h4
  have k3 : 1 < h / q := (one_lt_div hq).2 hh
  obtain ⟨C, hC, hb⟩ := lemma_7_1 (p / q) (4 / q) (h / q) hscalar hextrap k1 k2 k3
  have hap := one_ap (p / q) k1
  obtain ⟨K, hK⟩ : ∃ K, K = C (apCharacteristic (p / q) fun _ => 1) := ⟨_, rfl⟩
  have hKt : K ≠ ⊤ := by
    rw [hK]
    exact (hC _ hap.2.2.2.2).ne
  refine ⟨K ^ (1 / q), ENNReal.rpow_ne_top_of_nonneg (by positivity) hKt, ?_⟩
  intro Θ _ τ _ F hF
  have mg : Measurable fun x : ℝ × Θ × Cir => ‖F (x.2.1, x.2.2) x.1‖ₑ ^ q := hF.enorm.pow_const q
  have h1 := hb Θ Cir τ (volume : Measure Cir) (fun _ => 1) (fun y θ ω => ‖F (θ, ω) y‖ₑ ^ q) hap mg
  rw [← hK, weighted_one, weighted_one] at h1
  have e1 : hlMaximalY (fun y θ ω => ‖F (θ, ω) y‖ₑ ^ q) = fun y θ ω => cellMaximal q (F (θ, ω)) y ^ q := by
    funext y θ ω
    rw [Native.mq_eq_maximal_root q hq (F (θ, ω)) y, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    show hlMaximal (fun x => ‖F (θ, ω) x‖ₑ ^ q) y = hlMaximal (outerDensity q (F (θ, ω))) y
    congr 1
    funext x
    exact (dens_eq q hq.le _ _).symm
  have hp0 : 0 < p := hq.trans hp
  have hh0 : 0 < h := hq.trans hh
  rw [e1, mixed_magnitude_power _ _ _ p 4 h q hp0 (by norm_num) hh0 hq,
    mixed_magnitude_power _ _ _ p 4 h q hp0 (by norm_num) hh0 hq, ← mnm_mag, ← mnm_mag] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1 / q)
  have rq : ∀ x : ℝ≥0∞, (x ^ q) ^ (1 / q) = x := by
    intro x
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), rq, rq] at h2
  exact h2

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (p. 57): the mixed norms of the burst inputs

The random variables are `θ = (σ, g)`, with the measure `P × dg`.

* `jensen` — `E X^a ≤ (E X²)^{a/2}` for `0 < a ≤ 2`;
* `Gs`, `Gs_meas` — the randomized (and clipped) functions as functions of `(σ, g)` and the fast variable;
* **`reg_rnm`** — a regular slot: `(E ∫ |G(n)|⁴)^{1/4}`, to the power `p`, is at most `κ e(n)`, by the fourth-moment estimate;
* **`heavy_rnm`** — the heavy slot: "clipping and unitarity give `‖G_a(n,·)‖_{p_*} ≤ A^{1-2/p_*} ‖F_a(n,·)‖₂^{2/p_*}`";
* **`slot_reg`**, **`slot_heavy`** — `‖g_j‖ ≤ C|E_j|^{1/p_j}` and `‖g_a‖ ≤ C A^{1-2/p_*}|E_a|^{1/p_*}`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open scoped ENNReal Classical

noncomputable section

variable {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Monotonicity of the norms on a probability space. -/
theorem jensen {X : Ω → ℝ≥0∞} {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    ∫⁻ σ, X σ ^ a ∂P ≤ (∫⁻ σ, X σ ^ 2 ∂P) ^ (a / 2) := by
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le (f := X) ha ha2 P Measurable.of_discrete.aestronglyMeasurable
  have h' : (∫⁻ σ, X σ ^ a ∂P) ^ (1 / a) ≤ (∫⁻ σ, X σ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := h
  have h2 := ENNReal.rpow_le_rpow h' ha.le
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel ha.ne', ENNReal.rpow_one] at h2
  simp only [ENNReal.rpow_two] at h2
  have e : 1 / (2 : ℝ) * a = a / 2 := by ring
  rwa [e] at h2

variable {δ c A : ℝ} {z : Ω → Fin 4 → ℝ → ℂ} {V : Fin 4 → ℝ → ℝ≥0∞} {C R : ℝ≥0∞}
  {s : Ω → Fin 4 → ℤ → Finset ℤ} {f : Ω → Fin 4 → ℤ → ℤ → ℂ}

/-- The randomized functions, with the heavy slot clipped. -/
def Gs (A : ℝ) (ho : Option (Fin 4)) (s : Ω → Fin 4 → ℤ → Finset ℤ) (f : Ω → Fin 4 → ℤ → ℤ → ℂ) (j : Fin 4) (n : ℤ)
    (θ : Ω × Cir) (ω : Cir) : ℂ := Gc A ho (s θ.1) (f θ.1) θ.2 j n ω

theorem Gs_meas (hA : 0 < A) (ho : Option (Fin 4)) (j : Fin 4) (n : ℤ) :
    Measurable fun p : (Ω × Cir) × Cir => Gs A ho s f j n p.1 p.2 := by
  have h1 : Measurable fun p : Ω × (Cir × Cir) => Gc A ho (s p.1) (f p.1) p.2.1 j n p.2.2 := by
    refine measurable_from_prod_countable_right fun σ => ?_
    have h2 : Measurable fun q : Cir × Cir => Ev (s σ) (f σ) q.1 j n q.2 := (evo_cont (s σ j n) (kap j) (f σ j n)).measurable
    by_cases h : ho = some j
    · have e : (fun q : Cir × Cir => Gc A ho (s σ) (f σ) q.1 j n q.2) = fun q => clp A (Ev (s σ) (f σ) q.1 j n q.2) :=
        funext fun q => if_pos h
      show Measurable fun q : Cir × Cir => Gc A ho (s σ) (f σ) q.1 j n q.2
      rw [e]
      exact (clp_cont hA).measurable.comp h2
    · have e : (fun q : Cir × Cir => Gc A ho (s σ) (f σ) q.1 j n q.2) = fun q => Ev (s σ) (f σ) q.1 j n q.2 :=
        funext fun q => if_neg h
      show Measurable fun q : Cir × Cir => Gc A ho (s σ) (f σ) q.1 j n q.2
      rw [e]
      exact h2
  have b : Measurable fun q : (Ω × Cir) × Cir => (q.1.1, (q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have c := h1.comp b
  exact c

/-- The integral over `(σ, g)` as an iterated integral. -/
theorem theta_int {Φ : Ω × Cir → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ θ, Φ θ ∂(P.prod (volume : Measure Cir)) = ∫⁻ σ, (∫⁻ g, Φ (σ, g)) ∂P := lintegral_prod _ hΦ.aemeasurable

/-- The moments of the masses `m_j(n)`. -/
theorem ms_two (hδ : 0 < δ) (hz : ∀ σ j, Measurable (z σ j)) (hV : ∀ j, Measurable (V j))
    (h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2)
    (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2) (j : Fin 4) (n : ℤ) :
    ∫⁻ σ, ms (s σ) (f σ) j n ^ 2 ∂P ≤ (C * emass δ (V j) n) ^ 2 :=
  (lintegral_mono fun σ => pow_le_pow_left' ((hm σ j n).trans (lft_emass hδ (hz σ j) j n)) 2).trans
    (emass_two hz hV h2 j n)

/-- The constant of a regular slot. -/
def kr (C R : ℝ≥0∞) (p : ℝ) : ℝ≥0∞ := (2 * C ^ 2) ^ (p / 4) * R ^ (p / 2 - 1)

/-- **A regular slot at one index.** -/
theorem reg_rnm (hA : 0 < A) (hδ : 0 < δ) (hz : ∀ σ j, Measurable (z σ j)) (hV : ∀ j, Measurable (V j))
    (h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2)
    (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2) {ho : Option (Fin 4)} {j : Fin 4}
    (hj : ho ≠ some j) (n : ℤ) (hR : emass δ (V j) n ≤ R) {p : ℝ} (hp : 2 ≤ p) :
    rnm (P.prod (volume : Measure Cir)) 4 (fun θ ω => ‖Gs A ho s f j n θ ω‖ₑ) ^ p ≤ kr C R p * emass δ (V j) n := by
  obtain ⟨e, he⟩ : ∃ e, e = emass δ (V j) n := ⟨_, rfl⟩
  have four : ∀ x : ℝ≥0∞, x ^ (4 : ℝ) = x ^ 4 := fun x => by
    rw [← ENNReal.rpow_natCast]
    norm_num
  have h4 : ∀ θ : Ω × Cir, fnm 4 (fun ω => ‖Gs A ho s f j n θ ω‖ₑ) ^ (4 : ℝ) = ∫⁻ ω, ‖Gs A ho s f j n θ ω‖ₑ ^ 4 := by
    intro θ
    unfold fnm
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    exact lintegral_congr fun ω => four _
  have mI : Measurable fun θ : Ω × Cir => ∫⁻ ω, ‖Gs A ho s f j n θ ω‖ₑ ^ 4 :=
    ((Gs_meas (s := s) (f := f) hA ho j n).enorm.pow_const 4).lintegral_prod_right'
  have h5 : ∫⁻ θ, fnm 4 (fun ω => ‖Gs A ho s f j n θ ω‖ₑ) ^ (4 : ℝ) ∂(P.prod (volume : Measure Cir)) ≤ 2 * (C * e) ^ 2 := by
    rw [lintegral_congr h4, theta_int mI]
    calc ∫⁻ σ, (∫⁻ g, ∫⁻ ω, ‖Gs A ho s f j n (σ, g) ω‖ₑ ^ 4) ∂P ≤ ∫⁻ σ, 2 * ms (s σ) (f σ) j n ^ 2 ∂P := by
          refine lintegral_mono fun σ => ?_
          have e1 : ∀ g ω, Gs A ho s f j n (σ, g) ω = tp (s σ j n) (evo (kap j) g (f σ j n)) ω := fun g ω => if_neg hj
          simp only [e1]
          exact tp_four (s σ j n) (kap_ne j) (f σ j n)
      _ = 2 * ∫⁻ σ, ms (s σ) (f σ) j n ^ 2 ∂P := lintegral_const_mul _ Measurable.of_discrete
      _ ≤ 2 * (C * e) ^ 2 := by
          rw [he]
          exact mul_le_mul_right (ms_two hδ hz hV h2 hm j n) _
  have p4 : 0 ≤ p / 4 := by linarith
  have h6 : rnm (P.prod (volume : Measure Cir)) 4 (fun θ ω => ‖Gs A ho s f j n θ ω‖ₑ) ^ p ≤ (2 * (C * e) ^ 2) ^ (p / 4) := by
    unfold rnm
    rw [← ENNReal.rpow_mul]
    have e2 : 1 / 4 * p = p / 4 := by ring
    rw [e2]
    exact ENNReal.rpow_le_rpow h5 p4
  rw [← he] at hR ⊢
  refine h6.trans ?_
  have e3 : 2 * (C * e) ^ 2 = 2 * C ^ 2 * e ^ 2 := by ring
  have e4 : (e ^ 2) ^ (p / 4) = e ^ (p / 2 - 1) * e := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have e5 : ((2 : ℕ) : ℝ) * (p / 4) = (p / 2 - 1) + 1 := by
      push_cast
      ring
    rw [e5, ENNReal.rpow_add_of_nonneg (p / 2 - 1) 1 (by linarith) zero_le_one, ENNReal.rpow_one]
  rw [e3, ENNReal.mul_rpow_of_nonneg _ _ p4, e4]
  unfold kr
  calc (2 * C ^ 2) ^ (p / 4) * (e ^ (p / 2 - 1) * e) ≤ (2 * C ^ 2) ^ (p / 4) * (R ^ (p / 2 - 1) * e) :=
        mul_le_mul_right (mul_le_mul_left (ENNReal.rpow_le_rpow hR (by linarith)) _) _
    _ = (2 * C ^ 2) ^ (p / 4) * R ^ (p / 2 - 1) * e := (mul_assoc _ _ _).symm

/-- **The heavy slot at one index.** -/
theorem heavy_rnm (hA : 0 < A) (hδ : 0 < δ) (hz : ∀ σ j, Measurable (z σ j)) (hV : ∀ j, Measurable (V j))
    (h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2)
    (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2) (j : Fin 4) (n : ℤ) {p : ℝ} (hp : 2 ≤ p) :
    rnm (P.prod (volume : Measure Cir)) p (fun θ ω => ‖Gs A (some j) s f j n θ ω‖ₑ) ^ p ≤
      ENNReal.ofReal (A ^ (p - 2)) * C * emass δ (V j) n := by
  obtain ⟨e, he⟩ : ∃ e, e = emass δ (V j) n := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = ENNReal.ofReal (A ^ (p - 2)) := ⟨_, rfl⟩
  have hp0 : 0 < p := by linarith
  have h1 : ∀ θ : Ω × Cir, fnm p (fun ω => ‖Gs A (some j) s f j n θ ω‖ₑ) ≤ (α * ms (s θ.1) (f θ.1) j n) ^ (1 / p) := by
    intro θ
    refine ENNReal.rpow_le_rpow ?_ (one_div_pos.2 hp0).le
    rw [← Ev_mass (s := s θ.1) (f := f θ.1) θ.2 j n, ← lintegral_const_mul _ ((Ev_cont _ _ _).measurable.enorm.pow_const 2)]
    refine lintegral_mono fun ω => ?_
    have e1 : Gs A (some j) s f j n θ ω = clp A (Ev (s θ.1) (f θ.1) θ.2 j n ω) := if_pos rfl
    show ‖Gs A (some j) s f j n θ ω‖ₑ ^ p ≤ α * ‖Ev (s θ.1) (f θ.1) θ.2 j n ω‖ₑ ^ 2
    rw [e1, hα, ← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    exact ENNReal.ofReal_le_ofReal (clp_rpow hA hp)
  have h4 : ∫⁻ θ, fnm p (fun ω => ‖Gs A (some j) s f j n θ ω‖ₑ) ^ (4 : ℝ) ∂(P.prod (volume : Measure Cir)) ≤
      (α * (C * e)) ^ (4 / p) := by
    have m1 : Measurable fun θ : Ω × Cir => (α * ms (s θ.1) (f θ.1) j n) ^ (4 / p) :=
      (Measurable.of_discrete (f := fun σ : Ω => (α * ms (s σ) (f σ) j n) ^ (4 / p))).comp measurable_fst
    calc ∫⁻ θ, fnm p (fun ω => ‖Gs A (some j) s f j n θ ω‖ₑ) ^ (4 : ℝ) ∂(P.prod (volume : Measure Cir)) ≤
          ∫⁻ θ, (α * ms (s θ.1) (f θ.1) j n) ^ (4 / p) ∂(P.prod (volume : Measure Cir)) := by
          refine lintegral_mono fun θ => ?_
          refine (ENNReal.rpow_le_rpow (h1 θ) (by norm_num : (0 : ℝ) ≤ 4)).trans (le_of_eq ?_)
          rw [← ENNReal.rpow_mul]
          congr 1
          ring
      _ = ∫⁻ σ, (α * ms (s σ) (f σ) j n) ^ (4 / p) ∂P := by
          rw [theta_int m1]
          refine lintegral_congr fun σ => ?_
          show ∫⁻ _ : Cir, (α * ms (s σ) (f σ) j n) ^ (4 / p) = (α * ms (s σ) (f σ) j n) ^ (4 / p)
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ (∫⁻ σ, (α * ms (s σ) (f σ) j n) ^ 2 ∂P) ^ (4 / p / 2) :=
          jensen (by positivity) (by rw [div_le_iff₀ hp0]; linarith)
      _ ≤ ((α * (C * e)) ^ 2) ^ (4 / p / 2) := by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          simp only [mul_pow]
          rw [lintegral_const_mul _ Measurable.of_discrete, ← mul_pow C e 2, he]
          exact mul_le_mul_right (ms_two hδ hz hV h2 hm j n) _
      _ = (α * (C * e)) ^ (4 / p) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          congr 1
          push_cast
          ring
  rw [← he, ← hα]
  unfold rnm
  calc ((∫⁻ θ, fnm p (fun ω => ‖Gs A (some j) s f j n θ ω‖ₑ) ^ (4 : ℝ) ∂(P.prod (volume : Measure Cir))) ^ (1 / 4 : ℝ)) ^ p ≤
        (((α * (C * e)) ^ (4 / p)) ^ (1 / 4 : ℝ)) ^ p :=
        ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow h4 (by norm_num)) hp0.le
    _ = α * (C * e) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have e1 : 4 / p * (1 / 4) * p = 1 := by
          have h := mul_inv_cancel₀ hp0.ne'
          rw [div_eq_mul_inv]
          linear_combination h
        rw [show 4 / p * (1 / 4 * p) = 1 by rw [← mul_assoc]; exact e1, ENNReal.rpow_one]
    _ = α * C * e := (mul_assoc _ _ _).symm

/-! ### Summation over the lattice -/

theorem emass_all (hδ : 0 < δ) (hc0 : 0 < c) (hc : c ≤ 1 / 20) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ENNReal.ofReal (2 * c * δ) * ∑' n, emass δ φ n ≤ ∫⁻ y, φ y := by
  have h1 : ∑' n, emass δ φ n ≤ ENNReal.ofReal (16 * δ)⁻¹ * (16 * ∫⁻ y, φ y) := by
    unfold emass
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ((lattice_mass hδ (-8) 16 hφ).trans (le_of_eq ?_)) _
    norm_num
  have h2 : ENNReal.ofReal (2 * c * δ) * (ENNReal.ofReal (16 * δ)⁻¹ * 16) ≤ 1 := by
    have h16 : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := (ENNReal.ofReal_ofNat 16).symm
    rw [h16, ← ENNReal.ofReal_mul (inv_nonneg.2 (by linarith) : (0 : ℝ) ≤ (16 * δ)⁻¹),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_one.2 ?_
    have h := mul_inv_cancel₀ hδ.ne'
    have e : 2 * c * δ * ((16 * δ)⁻¹ * 16) = 2 * c := by
      rw [mul_inv]
      linear_combination 2 * c * h
    rw [e]
    linarith
  calc ENNReal.ofReal (2 * c * δ) * ∑' n, emass δ φ n ≤
        ENNReal.ofReal (2 * c * δ) * (ENNReal.ofReal (16 * δ)⁻¹ * (16 * ∫⁻ y, φ y)) := mul_le_mul_right h1 _
    _ = (ENNReal.ofReal (2 * c * δ) * (ENNReal.ofReal (16 * δ)⁻¹ * 16)) * ∫⁻ y, φ y := by ring
    _ ≤ 1 * ∫⁻ y, φ y := mul_le_mul_left h2 _
    _ = ∫⁻ y, φ y := one_mul _

theorem sum_step (hδ : 0 < δ) (hc0 : 0 < c) (hc : c ≤ 1 / 20) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {X : ℤ → ℝ≥0∞} {κ : ℝ≥0∞}
    (h : ∀ n, X n ≤ κ * emass δ φ n) {p : ℝ} (hp : 0 < p) :
    (ENNReal.ofReal (2 * c * δ) * ∑' n, X n) ^ (1 / p) ≤ (κ * ∫⁻ y, φ y) ^ (1 / p) := by
  refine ENNReal.rpow_le_rpow ?_ (one_div_pos.2 hp).le
  calc ENNReal.ofReal (2 * c * δ) * ∑' n, X n ≤ ENNReal.ofReal (2 * c * δ) * (κ * ∑' n, emass δ φ n) := by
        rw [← ENNReal.tsum_mul_left (a := κ)]
        exact mul_le_mul_right (ENNReal.tsum_le_tsum h) _
    _ = κ * (ENNReal.ofReal (2 * c * δ) * ∑' n, emass δ φ n) := mul_left_comm _ _ _
    _ ≤ κ * ∫⁻ y, φ y := mul_le_mul_right (emass_all hδ hc0 hc hφ) _

/-- **The mixed norm of a regular slot.** -/
theorem slot_reg (hA : 0 < A) (hδ : 0 < δ) (hc0 : 0 < c) (hc : c ≤ 1 / 20) (hz : ∀ σ j, Measurable (z σ j))
    (hV : ∀ j, Measurable (V j)) (h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2)
    (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2) {ho : Option (Fin 4)} {j : Fin 4}
    (hj : ho ≠ some j) (hR : ∀ n, emass δ (V j) n ≤ R) {p : ℝ} (hp : 2 ≤ p) :
    mnm (P.prod (volume : Measure Cir)) p 4 (fun y θ ω => ‖brs c δ (fun n => Gs A ho s f j n θ ω) y‖ₑ) ≤
      (kr C R p * ∫⁻ y, V j y) ^ (1 / p) :=
  (brs_space hδ (by linarith) (by norm_num) fun n θ ω => Gs A ho s f j n θ ω).trans
    (sum_step hδ hc0 hc (hV j) (fun n => reg_rnm hA hδ hz hV h2 hm hj n (hR n) hp) (by linarith))

/-- **The mixed norm of the heavy slot.** -/
theorem slot_heavy (hA : 0 < A) (hδ : 0 < δ) (hc0 : 0 < c) (hc : c ≤ 1 / 20) (hz : ∀ σ j, Measurable (z σ j))
    (hV : ∀ j, Measurable (V j)) (h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2)
    (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2) (j : Fin 4) {p : ℝ} (hp : 2 ≤ p) :
    mnm (P.prod (volume : Measure Cir)) p p (fun y θ ω => ‖brs c δ (fun n => Gs A (some j) s f j n θ ω) y‖ₑ) ≤
      (ENNReal.ofReal (A ^ (p - 2)) * C * ∫⁻ y, V j y) ^ (1 / p) :=
  (brs_space hδ (by linarith) (by linarith) fun n θ ω => Gs A (some j) s f j n θ ω).trans
    (sum_step hδ hc0 hc (hV j) (fun n => heavy_rnm hA hδ hz hV h2 hm j n hp) (by linarith))

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 54–57): the bound for one rectangle of leaf depths

* `scale_rl`, `iv_eq` — the cells of the dyadic lattice in the notation of `Section07/Lemma7_2.lean`;
* `structure BHyp` — the data of one rectangle: the summation intervals have depth `< t` below `d₀`; the inputs are masked;
  every slot has normalized mass at most one on the intervals; every slot which is not heavy satisfies the window bound;
* `slot_any`, **`main_prod`** — the product of the four mixed norms;
* **`split_point`** — the four kinds of terms for one interval and one choice of the signs.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open VonNeumann (Admissible)
open scoped ENNReal Classical

noncomputable section

/-! ### The lattice -/

theorem scale_rl (L : GridLattice) (d : ℤ) (n : ℕ) : L.scale (d + n) = rl (L.scale d) n := by
  induction n with
  | zero =>
    unfold rl
    rw [Nat.cast_zero, add_zero, pow_zero, mul_one]
  | succ n ih =>
    have h := L.half_scale (d + n)
    have e : d + ((n + 1 : ℕ) : ℤ) = d + n + 1 := by
      push_cast
      ring
    rw [e, h, ih]
    unfold rl
    rw [pow_succ]
    ring

/-- The depth relative to `d₀`. -/
def dp (d₀ : ℤ) (I : GridCell) : ℕ := (I.1 - d₀).toNat

theorem dp_eq {d₀ : ℤ} {I : GridCell} (h : d₀ ≤ I.1) : d₀ + (dp d₀ I : ℤ) = I.1 := by
  unfold dp
  omega

theorem scale_dp (L : GridLattice) {d₀ : ℤ} {I : GridCell} (h : d₀ ≤ I.1) : rl (L.scale d₀) (dp d₀ I) = L.scale I.1 := by
  rw [← scale_rl, dp_eq h]

theorem iv_eq (L : GridLattice) {d₀ : ℤ} {I : GridCell} (h : d₀ ≤ I.1) :
    iv (cellLeft L) (dp d₀) (L.scale d₀) I = cellInterval L I := by
  unfold iv cellInterval
  rw [scale_dp L h]

/-! ### The data -/

/-- The data of one rectangle. -/
structure BHyp {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (d₀ : ℤ) (t N : ℕ) (c0 C0 δ : ℝ) (z : Ω → Fin 4 → ℝ → ℂ) (V : Fin 4 → ℝ → ℝ≥0∞)
    (C R : ℝ≥0∞) (ho : Option (Fin 4)) (a b : Fin 4) : Prop where
  hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)
  hN : CellDepthRange S N
  hd : ∀ I ∈ S, d₀ ≤ I.1 ∧ I.1 < d₀ + t
  hz : ∀ σ j, Measurable (z σ j)
  hV : ∀ j, Measurable (V j)
  h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2
  h4 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 4 ∂P ≤ (C * V j y) ^ 4
  hf : ∀ σ j, ∫⁻ y, ‖z σ j y‖ₑ ^ 2 ≠ ⊤
  hB : ∃ B : Finset ℤ, ∀ σ j, ∀ k ∉ B, ∀ ω, lft (z σ j) δ j k ω = 0
  hQ : ∀ I ∈ S, ∀ j, ∫⁻ y in cellInterval L I, V j y ≤ ENNReal.ofReal (L.scale I.1)
  hR : ∀ j, ho ≠ some j → ∀ k, emass δ (V j) k ≤ R
  hh : ho = none ∨ ho = some a
  hab : a ≠ b

/-! ### The product of the mixed norms -/

section Product

variable {ps po : ℝ} {a b : Fin 4}

/-- The spatial exponents. -/
def px (ps po : ℝ) (a b j : Fin 4) : ℝ := if j = a ∨ j = b then ps else po

/-- The fast exponents. -/
def hx (ps : ℝ) (ho : Option (Fin 4)) (j : Fin 4) : ℝ := if ho = some j then ps else 4

/-- A product over the four slots, with the two designated ones separated. -/
theorem prod_ab {M : Type*} [CommMonoid M] (hab : a ≠ b) (F : Fin 4 → M) :
    ∏ j, F j = F a * (F b * ∏ j ∈ (univ.erase a).erase b, F j) := by
  have hb : b ∈ (univ : Finset (Fin 4)).erase a := mem_erase.2 ⟨hab.symm, mem_univ b⟩
  rw [mul_prod_erase (univ.erase a) F hb, mul_prod_erase univ F (mem_univ a)]

theorem card_ab (hab : a ≠ b) : (((univ : Finset (Fin 4)).erase a).erase b).card = 2 := by
  have hb : b ∈ (univ : Finset (Fin 4)).erase a := mem_erase.2 ⟨hab.symm, mem_univ b⟩
  rw [card_erase_of_mem hb, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]

theorem px_a : px ps po a b a = ps := if_pos (Or.inl rfl)

theorem px_b : px ps po a b b = ps := if_pos (Or.inr rfl)

theorem px_o {j : Fin 4} (hj : j ∈ ((univ : Finset (Fin 4)).erase a).erase b) : px ps po a b j = po := by
  have h1 := ne_of_mem_erase hj
  have h2 := ne_of_mem_erase (mem_of_mem_erase hj)
  exact if_neg fun h => h.elim h2 h1

theorem px_sum (hab : a ≠ b) (h : 2 * (1 / ps) + 2 * (1 / po) = 1) : ∑ j, 1 / px ps po a b j = 1 := by
  have hb : b ∈ (univ : Finset (Fin 4)).erase a := mem_erase.2 ⟨hab.symm, mem_univ b⟩
  have e : ∑ j ∈ (univ.erase a).erase b, 1 / px ps po a b j = ∑ _j ∈ (univ.erase a).erase b, 1 / po :=
    sum_congr rfl fun j hj => by rw [px_o hj]
  rw [← add_sum_erase univ (fun j => 1 / px ps po a b j) (mem_univ a),
    ← add_sum_erase (univ.erase a) (fun j => 1 / px ps po a b j) hb, px_a, px_b, e, sum_const, card_ab hab, nsmul_eq_mul]
  push_cast
  linarith

/-- The product of the masses, when every mass is at most `ρ`. -/
theorem mass_px (hpo : 0 < po) (hab : a ≠ b) {M : Fin 4 → ℝ≥0∞} {ρ : ℝ≥0∞} (hM : ∀ j, M j ≤ ρ) :
    ∏ j, M j ^ (1 / px ps po a b j) ≤ M a ^ (1 / ps) * M b ^ (1 / ps) * ρ ^ (2 / po) := by
  rw [prod_ab hab fun j => M j ^ (1 / px ps po a b j), px_a, px_b, ← mul_assoc]
  refine mul_le_mul_right ?_ _
  calc ∏ j ∈ (univ.erase a).erase b, M j ^ (1 / px ps po a b j) ≤ ∏ _j ∈ (univ.erase a).erase b, ρ ^ (1 / po) := by
        refine Finset.prod_le_prod fun j hj => ?_
        rw [px_o hj]
        exact ENNReal.rpow_le_rpow (hM j) (one_div_pos.2 hpo).le
    _ = ρ ^ (2 / po) := by
        rw [prod_const, card_ab hab, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        push_cast
        ring

theorem heavy_prod (ho : Option (Fin 4)) {x : ℝ≥0∞} (hx1 : 1 ≤ x) : ∏ j : Fin 4, (if ho = some j then x else 1) ≤ x := by
  cases ho with
  | none =>
    refine le_trans (le_of_eq ?_) hx1
    exact prod_eq_one fun j _ => if_neg (by simp)
  | some k =>
    have e : ∏ j ∈ univ.erase k, (if (some k : Option (Fin 4)) = some j then x else 1) = 1 :=
      prod_eq_one fun j hj => if_neg fun h => ne_of_mem_erase hj (Option.some.inj h).symm
    refine le_of_eq ?_
    rw [← mul_prod_erase univ (fun j => if (some k : Option (Fin 4)) = some j then x else 1) (mem_univ k), e, if_pos rfl,
      mul_one]

theorem root_le {κ : ℝ≥0∞} (hκ : 1 ≤ κ) {p : ℝ} (hp : 1 ≤ p) : κ ^ (1 / p) ≤ κ := by
  calc κ ^ (1 / p) ≤ κ ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le hκ ((div_le_one (by linarith)).2 hp)
    _ = κ := ENNReal.rpow_one κ

end Product

/-! ### The main term of one rectangle -/

section Main

variable {Ω : Type} [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : GridLattice} {S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ} {d₀ : ℤ} {t N : ℕ} {c0 C0 δ c A : ℝ}
  {z : Ω → Fin 4 → ℝ → ℂ} {V : Fin 4 → ℝ → ℝ≥0∞} {C R : ℝ≥0∞} {ho : Option (Fin 4)} {a b : Fin 4}
  {s : Ω → Fin 4 → ℤ → Finset ℤ} {f : Ω → Fin 4 → ℤ → ℤ → ℂ} {ps po q : ℝ} {Cm κ : ℝ≥0∞}

/-- The conclusion of Lemma 7.1 for one pair of exponents, with the constant `Cm`. -/
def MaxIn (q p h : ℝ) (Cm : ℝ≥0∞) : Prop :=
  ∀ (Θ : Type) [MeasurableSpace Θ] (τ : Measure Θ) [IsFiniteMeasure τ] (F : Θ × Cir → ℝ → ℂ),
    (Measurable fun x : ℝ × (Θ × Cir) => F x.2 x.1) →
      mnm τ p h (fun y θ ω => cellMaximal q (F (θ, ω)) y) ≤ Cm * mnm τ p h (fun y θ ω => ‖F (θ, ω) y‖ₑ)

/-- **One slot**, regular or heavy. -/
theorem slot_any (H : BHyp P L S w d₀ t N c0 C0 δ z V C R ho a b) (hA : 1 ≤ A) (hδ : 0 < δ) (hc0 : 0 < c)
    (hc : c ≤ 1 / 20) (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2) (hps : 2 ≤ ps) (hpo : 2 ≤ po)
    (hκ : 1 ≤ κ) (k1 : kr C R ps ≤ κ) (k2 : kr C R po ≤ κ) (k3 : C ≤ κ) (m1 : MaxIn q ps 4 Cm) (m2 : MaxIn q po 4 Cm)
    (m3 : MaxIn q ps ps Cm) (j : Fin 4) :
    mnm (P.prod (volume : Measure Cir)) (px ps po a b j) (hx ps ho j) (mqf q c δ (Gs A ho s f) j) ≤
      Cm * κ * ((if ho = some j then ENNReal.ofReal (A ^ (ps - 2)) ^ (1 / ps) else 1) *
        (∫⁻ y, V j y) ^ (1 / px ps po a b j)) := by
  have hA0 : 0 < A := by linarith
  have mF : Measurable fun x : ℝ × ((Ω × Cir) × Cir) => brs c δ (fun n => Gs A ho s f j n x.2.1 x.2.2) x.1 :=
    brs_joint (H := fun n (x : (Ω × Cir) × Cir) => Gs A ho s f j n x.1 x.2) (Gs_meas hA0 ho j)
  -- Lemma 7.1
  have step : ∀ {p h : ℝ}, MaxIn q p h Cm → mnm (P.prod (volume : Measure Cir)) p h (mqf q c δ (Gs A ho s f) j) ≤
      Cm * mnm (P.prod (volume : Measure Cir)) p h (fun y θ ω => ‖brs c δ (fun n => Gs A ho s f j n θ ω) y‖ₑ) := by
    intro p h hin
    exact hin (Ω × Cir) (P.prod (volume : Measure Cir)) (fun x => brs c δ fun n => Gs A ho s f j n x.1 x.2) mF
  have mono : ∀ {p : ℝ}, 2 ≤ p → ∀ {x κ' M : ℝ≥0∞}, κ' ≤ κ → (x * κ' * M) ^ (1 / p) ≤ κ * (x ^ (1 / p) * M ^ (1 / p)) := by
    intro p hp x κ' M hκ'
    have hp' : 0 ≤ 1 / p := one_div_nonneg.2 (by linarith)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp', ENNReal.mul_rpow_of_nonneg _ _ hp']
    calc x ^ (1 / p) * κ' ^ (1 / p) * M ^ (1 / p) ≤ x ^ (1 / p) * κ * M ^ (1 / p) :=
          mul_le_mul_left (mul_le_mul_right ((ENNReal.rpow_le_rpow hκ' hp').trans (root_le hκ (by linarith))) _) _
      _ = κ * (x ^ (1 / p) * M ^ (1 / p)) := by ring
  by_cases hj : ho = some j
  · have hja : j = a := by
      rcases H.hh with h | h
      · rw [h] at hj
        exact absurd hj (by simp)
      · rw [h] at hj
        exact (Option.some.inj hj).symm
    have e1 : px ps po a b j = ps := if_pos (Or.inl hja)
    have e2 : hx ps ho j = ps := if_pos hj
    rw [e1, e2, if_pos hj, mul_assoc]
    refine (step m3).trans (mul_le_mul_right ?_ _)
    rw [hj]
    exact (slot_heavy hA0 hδ hc0 hc H.hz H.hV H.h2 hm j hps).trans (mono hps k3)
  · have e2 : hx ps ho j = 4 := if_neg hj
    rw [e2, if_neg hj, one_mul, mul_assoc]
    by_cases hab : j = a ∨ j = b
    · have e1 : px ps po a b j = ps := if_pos hab
      rw [e1]
      refine (step m1).trans (mul_le_mul_right ?_ _)
      refine (slot_reg hA0 hδ hc0 hc H.hz H.hV H.h2 hm hj (H.hR j hj) hps).trans ?_
      have h := mono hps (x := 1) (M := ∫⁻ y, V j y) k1
      rwa [one_mul, ENNReal.one_rpow, one_mul] at h
    · have e1 : px ps po a b j = po := if_neg hab
      rw [e1]
      refine (step m2).trans (mul_le_mul_right ?_ _)
      refine (slot_reg hA0 hδ hc0 hc H.hz H.hV H.h2 hm hj (H.hR j hj) hpo).trans ?_
      have h := mono hpo (x := 1) (M := ∫⁻ y, V j y) k2
      rwa [one_mul, ENNReal.one_rpow, one_mul] at h

/-- **The product of the four mixed norms.** -/
theorem main_prod (H : BHyp P L S w d₀ t N c0 C0 δ z V C R ho a b) (hA : 1 ≤ A) (hδ : 0 < δ) (hc0 : 0 < c)
    (hc : c ≤ 1 / 20) (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2) (hq : 0 < q) (hps : 2 ≤ ps)
    (hpo : 2 ≤ po) (hsum : 2 * (1 / ps) + 2 * (1 / po) = 1) (hκ : 1 ≤ κ) (k1 : kr C R ps ≤ κ) (k2 : kr C R po ≤ κ)
    (k3 : C ≤ κ) (m1 : MaxIn q ps 4 Cm) (m2 : MaxIn q po 4 Cm) (m3 : MaxIn q ps ps Cm) {ρ : ℝ≥0∞}
    (hρ : ∀ j, ∫⁻ y, V j y ≤ ρ) :
    ∫⁻ y, ∫⁻ θ, (∫⁻ p : Cir × Cir, ∏ j, mqf q c δ (Gs A ho s f) j y θ (tj j p)) ∂(P.prod (volume : Measure Cir)) ≤
      (Cm * κ) ^ 4 * (ENNReal.ofReal (A ^ (ps - 2)) ^ (1 / ps) *
        ((∫⁻ y, V a y) ^ (1 / ps) * (∫⁻ y, V b y) ^ (1 / ps) * ρ ^ (2 / po))) := by
  have hA0 : 0 < A := by linarith
  have hpx : ∀ j, 0 < px ps po a b j := by
    intro j
    unfold px
    split_ifs <;> linarith
  have hhx : ∀ j, 2 ≤ hx ps ho j := by
    intro j
    unfold hx
    split_ifs
    · exact hps
    · norm_num
  have hα : 1 ≤ ENNReal.ofReal (A ^ (ps - 2)) ^ (1 / ps) := by
    refine ENNReal.one_le_rpow ?_ (one_div_pos.2 (by linarith))
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hA (by linarith))
  refine (main_holder (φ := mqf q c δ (Gs A ho s f)) (mqf_meas hq (Gs_meas hA0 ho)) hhx hpx (px_sum H.hab hsum)).trans ?_
  calc ∏ j, mnm (P.prod (volume : Measure Cir)) (px ps po a b j) (hx ps ho j) (mqf q c δ (Gs A ho s f) j)
      ≤ ∏ j, Cm * κ * ((if ho = some j then ENNReal.ofReal (A ^ (ps - 2)) ^ (1 / ps) else 1) *
          (∫⁻ y, V j y) ^ (1 / px ps po a b j)) :=
        Finset.prod_le_prod fun j _ => slot_any H hA hδ hc0 hc hm hps hpo hκ k1 k2 k3 m1 m2 m3 j
    _ = (Cm * κ) ^ 4 * ((∏ j, if ho = some j then ENNReal.ofReal (A ^ (ps - 2)) ^ (1 / ps) else 1) *
          ∏ j, (∫⁻ y, V j y) ^ (1 / px ps po a b j)) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_mul_distrib]
    _ ≤ _ := mul_le_mul_right (mul_le_mul' (heavy_prod ho hα)
          (mass_px (by linarith) H.hab (M := fun j => ∫⁻ y, V j y) hρ)) _

/-! ### All terms of one rectangle -/

theorem kb_nonneg (h : 1 ≤ C0) : 0 ≤ kernelBound C0 := Real.rpow_nonneg (by linarith) _

/-- The four terms for one interval and one `σ`. -/
theorem split_point (H : BHyp P L S w d₀ t N c0 C0 δ z V C R ho a b) (hc1 : 0 < c0) (hC0 : 1 ≤ C0) (hA : 0 < A)
    (hδ : 0 < δ) (hc0 : 0 < c) (hc : c ≤ 1 / 20) (h13 : ∀ I ∈ S, 13 * δ ≤ c0 * L.scale I.1) {B : Finset ℤ}
    (hB : ∀ σ j, ∀ k ∉ B, s σ j k = ∅) (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2)
    {η : ℝ≥0∞} (hη : ∀ σ (J : Set ℝ), aer c δ J (fun j => lft (z σ j) δ j) (fun j k => tp (s σ j k) (f σ j k)) ≤ η)
    {I : GridCell} (hI : I ∈ S) (σ : Ω) :
    ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, z σ j (yj j p)‖ₑ ≤
      ENNReal.ofReal (256 / ar c) * (∫⁻ g, ∫⁻ p, ‖bfm c δ (w I) (fun j n => Gs A ho s f j n (σ, g)) p‖ₑ) +
      (1 + ENNReal.ofReal (256 / ar c)) * (ENNReal.ofReal (6 * kernelBound C0 * (δ / L.scale I.1)) *
        ∏ j, (∫⁻ y in cellInterval L I, ‖z σ j y‖ₑ ^ 2) ^ (1 / 2 : ℝ)) +
      ENNReal.ofReal (256 * δ ^ 2) * (ENNReal.ofReal (kernelBound C0) *
        cmn A c δ (core (cellLeft L I) (L.scale I.1) (c0 * L.scale I.1) δ) ho (s σ) (f σ)) +
      ENNReal.ofReal (256 * δ ^ 2) * (ENNReal.ofReal (kernelBound C0) * η) := by
  have hr := L.scale_pos I.1
  have hw' := admissible_of_gridCell hc1 hC0 (H.hw I hI)
  have hμ13 := h13 I hI
  have har := ar_pos hc0
  have h1 := one_interval (s := s σ) (f := f σ) hr (kb_nonneg hC0) hw' hδ (by linarith) (marg_of (H.hw I hI)) hc0 hc hA ho
    (hB σ) (H.hz σ) (H.hf σ)
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∏ j, (∫⁻ y in cellInterval L I, ‖z σ j y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hY1 : ∏ j, (∫⁻ y in core (cellLeft L I) (L.scale I.1) (c0 * L.scale I.1) δ, ‖z σ j y‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ Y := by
    rw [hY]
    refine Finset.prod_le_prod fun j _ => ENNReal.rpow_le_rpow (lintegral_mono_set ?_) half
    rintro y ⟨y1, y2⟩
    exact ⟨by linarith, by linarith⟩
  have hY2 := err_two (a := cellLeft L I) (r := L.scale I.1) hδ hc0 hc hμ13 (H.hz σ) (hm σ)
  have hY2' : ∏ j, (ENNReal.ofReal (2 * c * δ) *
      ∑' k, rst c δ (core (cellLeft L I) (L.scale I.1) (c0 * L.scale I.1) δ) (ms (s σ) (f σ) j) k) ^ (1 / 2 : ℝ) ≤ Y := by
    rw [hY]
    exact hY2
  have hscale : ENNReal.ofReal (256 / ar c) * ENNReal.ofReal (ar c * δ ^ 2) = ENNReal.ofReal (256 * δ ^ 2) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) har.le), ← mul_assoc, div_mul_cancel₀ _ har.ne']
  rw [← hY]
  obtain ⟨E, hE⟩ : ∃ E, E = ENNReal.ofReal (6 * kernelBound C0 * (δ / L.scale I.1)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ENNReal.ofReal (256 / ar c) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∫⁻ g, ∫⁻ p, ‖bfm c δ (w I) (fun j n => Gs A ho s f j n (σ, g)) p‖ₑ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = cmn A c δ (core (cellLeft L I) (L.scale I.1) (c0 * L.scale I.1) δ) ho (s σ) (f σ) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ENNReal.ofReal (256 * δ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Dk, hDk⟩ : ∃ Dk, Dk = ENNReal.ofReal (kernelBound C0) := ⟨_, rfl⟩
  have hXd : ∫⁻ g, ∫⁻ p, ‖bfm c δ (w I) (Gc A ho (s σ) (f σ) g) p‖ₑ = X := by
    rw [hX]
    rfl
  rw [hXd, ← hE, ← hT, ← hQ, ← hZ, ← hDk] at h1
  rw [← hT, ← hZ] at hscale
  rw [← hE, ← hT, ← hX, ← hQ, ← hZ, ← hDk]
  refine h1.trans ?_
  calc _ ≤ E * Y + Z * (Dk * η) + T * (X + (E * Y + ENNReal.ofReal (ar c * δ ^ 2) * (Dk * Q))) :=
        add_le_add (add_le_add (mul_le_mul_right hY1 _) (mul_le_mul_right (mul_le_mul_right (hη σ _) _) _))
          (mul_le_mul_right (add_le_add_right (add_le_add_left (mul_le_mul_right hY2' _) _) _) _)
    _ = T * X + (1 + T) * (E * Y) + T * ENNReal.ofReal (ar c * δ ^ 2) * (Dk * Q) + Z * (Dk * η) := by ring
    _ = T * X + (1 + T) * (E * Y) + Z * (Dk * Q) + Z * (Dk * η) := by rw [hscale]

end Main

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 54–57): the sum over the intervals of one rectangle

* `block_mean` — the four terms of one interval, averaged over the signs;
* **`block_bound`** — for one rectangle of leaf depths,
  `E ∑_I |I| |H_I| ≤ (main term) + (replacement errors) + (clipping error)`, with the main term containing `1 + C_N(q)`.
  The error of the approximation by trigonometric polynomials is arbitrary and has disappeared.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open VonNeumann (Admissible)
open scoped ENNReal NNReal Classical

noncomputable section

variable {Ω : Type} [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : GridLattice} {S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ} {d₀ : ℤ} {t N : ℕ} {c0 C0 δ c A : ℝ}
  {z : Ω → Fin 4 → ℝ → ℂ} {V : Fin 4 → ℝ → ℝ≥0∞} {C R : ℝ≥0∞} {ho : Option (Fin 4)} {a b : Fin 4}
  {s : Ω → Fin 4 → ℤ → Finset ℤ} {f : Ω → Fin 4 → ℤ → ℤ → ℂ} {ps po q : ℝ} {Cm κ : ℝ≥0∞}

/-- The mean of the clipping error of one interval, with zero if no slot is heavy. -/
def cbd (A δ : ℝ) (C R : ℝ≥0∞) (V : Fin 4 → ℝ → ℝ≥0∞) (J : Set ℝ) (a : Fin 4) : ℝ≥0∞ :=
  ENNReal.ofReal A⁻¹ * ((C * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in J, V a y)) *
    ∏ j ∈ univ.erase a, ((2 * C + 4 * C ^ 2 * R) * (ENNReal.ofReal δ⁻¹ * ∫⁻ y in J, V j y)) ^ (1 / 3 : ℝ))

/-- **The four terms of one interval, averaged over the signs.** -/
theorem block_mean (H : BHyp P L S w d₀ t N c0 C0 δ z V C R ho a b) (hc1 : 0 < c0) (hC0 : 1 ≤ C0) (hA : 0 < A)
    (hδ : 0 < δ) (hc0 : 0 < c) (hc : c ≤ 1 / 20) (h13 : ∀ I ∈ S, 13 * δ ≤ c0 * L.scale I.1) {B : Finset ℤ}
    (hB : ∀ σ j, ∀ k ∉ B, s σ j k = ∅) (hm : ∀ σ j k, ms (s σ) (f σ) j k ≤ ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2)
    {η : ℝ≥0∞} (hη : ∀ σ (J : Set ℝ), aer c δ J (fun j => lft (z σ j) δ j) (fun j k => tp (s σ j k) (f σ j k)) ≤ η)
    {I : GridCell} (hI : I ∈ S) :
    ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, z σ j (yj j p)‖ₑ) ∂P ≤
      ENNReal.ofReal (256 / ar c) *
        (∫⁻ σ, (∫⁻ g, ∫⁻ p, ‖bfm c δ (w I) (fun j n => Gs A ho s f j n (σ, g)) p‖ₑ) ∂P) +
      (1 + ENNReal.ofReal (256 / ar c)) * (ENNReal.ofReal (6 * kernelBound C0 * (δ / L.scale I.1)) *
        (C ^ 2 * ∏ j, (∫⁻ y in cellInterval L I, V j y) ^ (1 / 2 : ℝ))) +
      ENNReal.ofReal (256 * δ ^ 2) * (ENNReal.ofReal (kernelBound C0) * cbd A δ C R V (cellInterval L I) a) +
      ENNReal.ofReal (256 * δ ^ 2) * (ENNReal.ofReal (kernelBound C0) * η) := by
  have h1 := fun σ => split_point H hc1 hC0 hA hδ hc0 hc h13 hB hm hη hI σ
  have hY : ∫⁻ σ, (∏ j, (∫⁻ y in cellInterval L I, ‖z σ j y‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ∂P ≤
      C ^ 2 * ∏ j, (∫⁻ y in cellInterval L I, V j y) ^ (1 / 2 : ℝ) := err_mean H.hz H.hV H.h2 _
  have hQ : ∫⁻ σ, cmn A c δ (core (cellLeft L I) (L.scale I.1) (c0 * L.scale I.1) δ) ho (s σ) (f σ) ∂P ≤
      cbd A δ C R V (cellInterval L I) a := by
    rcases H.hh with h | h
    · rw [h]
      show ∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P ≤ _
      rw [lintegral_zero]
      exact zero_le
    · have hR : ∀ j ≠ a, ∀ k, emass δ (V j) k ≤ R := by
        intro j hj k
        refine H.hR j ?_ k
        rw [h]
        exact fun hh => hj (Option.some.inj hh).symm
      rw [h]
      exact cmn_mean hδ (by linarith) (h13 I hI) H.hz H.hV H.h2 H.h4 hm a hR
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
    lintegral_add_left Measurable.of_discrete, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete,
    lintegral_const_mul _ Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete,
    lintegral_const_mul _ Measurable.of_discrete]
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right hY _) _))
    (mul_le_mul_right (mul_le_mul_right hQ _) _)) le_rfl

/-- **The bound for one rectangle of leaf depths.** -/
theorem block_bound {β : ℝ} (H : BHyp P L S w d₀ t N c0 C0 (β * L.scale (d₀ + t)) z V C R ho a b) (hc1 : 0 < c0)
    (hC0 : 1 ≤ C0) (hβ : 0 < β) (hβc : 13 * β ≤ c0) (hA : 1 ≤ A) (hc0 : 0 < c) (hc : c ≤ 1 / 20) (hq : 2 ≤ q)
    (hps : 2 ≤ ps) (hpo : 2 ≤ po) (hsum : 2 * (1 / ps) + 2 * (1 / po) = 1) (hκ : 1 ≤ κ) (k1 : kr C R ps ≤ κ)
    (k2 : kr C R po ≤ κ) (k3 : C ≤ κ) (m1 : MaxIn q ps 4 Cm) (m2 : MaxIn q po 4 Cm) (m3 : MaxIn q ps ps Cm) {ρ : ℝ≥0∞}
    (hρ : ∀ j, ∫⁻ y, V j y ≤ ρ) :
    ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, z σ j (yj j p)‖ₑ) ∂P ≤
      ENNReal.ofReal (256 / ar c) * ((1 + localFormConstant c0 C0 q N) * ((Cm * κ) ^ 4 * (ENNReal.ofReal (A ^ (ps - 2)) ^ (1 / ps) *
        ((∫⁻ y, V a y) ^ (1 / ps) * (∫⁻ y, V b y) ^ (1 / ps) * ρ ^ (2 / po))))) +
      (1 + ENNReal.ofReal (256 / ar c)) * (ENNReal.ofReal (6 * kernelBound C0 * β) * (C ^ 2 * 1) *
        ((∫⁻ y, V a y) ^ (1 / 2 : ℝ) * (∫⁻ y, V b y) ^ (1 / 2 : ℝ))) +
      ENNReal.ofReal (256 * kernelBound C0) * ENNReal.ofReal A⁻¹ * (C * (2 * C + 4 * C ^ 2 * R) * 1) *
        (((t - 0 : ℕ) : ℝ≥0∞) * ∫⁻ y, V a y) := by
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = β * L.scale (d₀ + t) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδe]
    exact mul_pos hβ (L.scale_pos _)
  have hA0 : 0 < A := by linarith
  have hkb := kb_nonneg hC0
  rw [← hδe] at H
  have hr0 : 0 < L.scale d₀ := L.scale_pos d₀
  have hdep : ∀ I ∈ S, dp d₀ I < t := by
    intro I hI
    have h := H.hd I hI
    unfold dp
    omega
  have hδr : δ = β * rl (L.scale d₀) t := by rw [hδe, scale_rl]
  -- the intervals are long
  have h13 : ∀ I ∈ S, 13 * δ ≤ c0 * L.scale I.1 := by
    intro I hI
    have e1 := scale_dp L (H.hd I hI).1
    have h2 : rl (L.scale d₀) t ≤ rl (L.scale d₀) (dp d₀ I) := by
      unfold rl
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hdep I hI).le) hr0.le
    rw [e1] at h2
    have hrt := rl_pos hr0 t
    have hrI := L.scale_pos I.1
    calc 13 * δ = 13 * β * rl (L.scale d₀) t := by
          rw [hδr]
          ring
      _ ≤ c0 * rl (L.scale d₀) t := mul_le_mul_of_nonneg_right hβc hrt.le
      _ ≤ c0 * L.scale I.1 := mul_le_mul_of_nonneg_left h2 hc1.le
  refine ENNReal.le_of_forall_pos_le_add fun ζ hζ _ => ?_
  -- the accuracy of the approximation
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ≥0∞, Λ = ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ *
    (ENNReal.ofReal (256 * δ ^ 2) * ENNReal.ofReal (kernelBound C0)) := ⟨_, rfl⟩
  have hΛt : Λ + 1 ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.one_ne_top⟩
    rw [hΛ]
    refine (ENNReal.sum_lt_top.2 fun I _ => ?_).ne
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hΛ0 : Λ + 1 ≠ 0 := (zero_lt_one.trans_le le_add_self).ne'
  obtain ⟨η, hη⟩ : ∃ η : ℝ≥0∞, η = (ζ : ℝ≥0∞) / (Λ + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact ENNReal.div_pos (ENNReal.coe_pos.2 hζ).ne' hΛt
  have hηt : η ≠ ⊤ := by
    rw [hη]
    exact ENNReal.div_ne_top ENNReal.coe_ne_top hΛ0
  have hΛη : Λ * η ≤ ζ := by
    rw [hη]
    exact (mul_le_mul_left le_self_add _).trans (ENNReal.mul_div_le (a := Λ + 1) (b := (ζ : ℝ≥0∞)))
  obtain ⟨B, hB⟩ := H.hB
  have fL : ∀ σ j k, ∫⁻ ω, ‖lft (z σ j) δ j k ω‖ₑ ^ 2 ≠ ⊤ := fun σ j k => by
    refine ((lift_mass hδ (H.hz σ j) j k).trans_lt ?_).ne
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral _ _).trans_lt (H.hf σ j).lt_top)
  choose s f hs hm haer using fun σ => approx_ex (F := fun j => lft (z σ j) δ j) (fun j k => lft_meas (H.hz σ j) δ j k)
    (fL σ) (hB σ) hη0 hηt
  have hη' : ∀ σ (J : Set ℝ), aer c δ J (fun j => lft (z σ j) δ j) (fun j k => tp (s σ j k) (f σ j k)) ≤ η :=
    fun σ J => haer σ c δ J
  have hmean := fun I (hI : I ∈ S) => block_mean H hc1 hC0 hA0 hδ hc0 hc h13 hs hm hη' hI
  -- the main term
  have hGz : ∀ j, ∀ n ∉ B, ∀ θ ω, Gs A ho s f j n θ ω = 0 := by
    intro j n hn θ ω
    have h0 : Ev (s θ.1) (f θ.1) θ.2 j n ω = 0 := by
      unfold Ev tp
      rw [hs θ.1 j n hn, sum_empty]
    have h1 := Gc_le (s := s θ.1) (f := f θ.1) hA0 ho θ.2 j n ω
    rw [h0, enorm_zero] at h1
    exact enorm_eq_zero.1 (le_antisymm h1 zero_le)
  have T1 := (main_iter (q := q) (G := Gs A ho s f) (P := P) hc1 hC0 hq H.hN H.hw hδ (by linarith : c ≤ 1)
    (Gs_meas hA0 ho) hGz).trans (mul_le_mul_right (main_prod H hA hδ hc0 hc hm (by linarith) hps hpo hsum hκ k1 k2 k3
      m1 m2 m3 hρ) _)
  -- the replacement errors
  have hdis : ∀ n, ((S.filter fun I => dp d₀ I = n : Finset GridCell) : Set GridCell).PairwiseDisjoint
      (iv (cellLeft L) (dp d₀) (L.scale d₀)) := by
    intro n I hI J hJ hIJ
    obtain ⟨hI1, hI2⟩ := mem_filter.1 (mem_coe.1 hI)
    obtain ⟨hJ1, hJ2⟩ := mem_filter.1 (mem_coe.1 hJ)
    have hI3 := (H.hd I hI1).1
    have hJ3 := (H.hd J hJ1).1
    show Disjoint (iv (cellLeft L) (dp d₀) (L.scale d₀) I) (iv (cellLeft L) (dp d₀) (L.scale d₀) J)
    rw [iv_eq L hI3, iv_eq L hJ3]
    refine Native.cell_disjoint L I J ?_ hIJ
    rw [← dp_eq hI3, ← dp_eq hJ3, hI2, hJ2]
  have hQ : ∀ I ∈ S, ∀ j, ∫⁻ y in iv (cellLeft L) (dp d₀) (L.scale d₀) I, V j y ≤
      1 * ENNReal.ofReal (rl (L.scale d₀) (dp d₀ I)) := by
    intro I hI j
    rw [iv_eq L (H.hd I hI).1, scale_dp L (H.hd I hI).1, one_mul]
    exact H.hQ I hI j
  have T2 := errs_sum (S := S) (l := cellLeft L) (C := C) (V := V) hr0 hβ.le hkb hdep hdis hQ H.hab
  have T3 := clip_sum (S := S) (l := cellLeft L) (C := C) (C₁ := 2 * C + 4 * C ^ 2 * R) (V := V) (A := A) (t₀ := 0) hr0 hδ hkb
    (fun I hI => Finset.mem_Ico.2 ⟨Nat.zero_le _, hdep I hI⟩) hdis hQ a
  have T2' : ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * (ENNReal.ofReal (6 * kernelBound C0 * (δ / L.scale I.1)) *
      (C ^ 2 * ∏ j, (∫⁻ y in cellInterval L I, V j y) ^ (1 / 2 : ℝ))) ≤
        ENNReal.ofReal (6 * kernelBound C0 * β) * (C ^ 2 * 1) *
          ((∫⁻ y, V a y) ^ (1 / 2 : ℝ) * (∫⁻ y, V b y) ^ (1 / 2 : ℝ)) := by
    refine le_trans (le_of_eq (sum_congr rfl fun I hI => ?_)) T2
    rw [iv_eq L (H.hd I hI).1, scale_dp L (H.hd I hI).1, hδr]
  have T3' : ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * (ENNReal.ofReal (256 * δ ^ 2) * (ENNReal.ofReal (kernelBound C0) *
      cbd A δ C R V (cellInterval L I) a)) ≤
        ENNReal.ofReal (256 * kernelBound C0) * ENNReal.ofReal A⁻¹ * (C * (2 * C + 4 * C ^ 2 * R) * 1) *
          (((t - 0 : ℕ) : ℝ≥0∞) * ∫⁻ y, V a y) := by
    refine le_trans (le_of_eq (sum_congr rfl fun I hI => ?_)) T3
    rw [iv_eq L (H.hd I hI).1, scale_dp L (H.hd I hI).1]
    rfl
  -- the sum
  obtain ⟨U, hU⟩ : ∃ U : GridCell → ℝ≥0∞, U = fun I =>
    ∫⁻ σ, (∫⁻ g, ∫⁻ p, ‖bfm c δ (w I) (fun j n => Gs A ho s f j n (σ, g)) p‖ₑ) ∂P := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : GridCell → ℝ≥0∞, W = fun I => ENNReal.ofReal (6 * kernelBound C0 * (δ / L.scale I.1)) *
    (C ^ 2 * ∏ j, (∫⁻ y in cellInterval L I, V j y) ^ (1 / 2 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : GridCell → ℝ≥0∞, Z = fun I => ENNReal.ofReal (256 * δ ^ 2) *
    (ENNReal.ofReal (kernelBound C0) * cbd A δ C R V (cellInterval L I) a) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ENNReal.ofReal (256 / ar c) := ⟨_, rfl⟩
  rw [← hT]
  have hterm : ∀ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ *
      ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, z σ j (yj j p)‖ₑ) ∂P ≤
        T * (ENNReal.ofReal (L.scale I.1)⁻¹ * U I) + (1 + T) * (ENNReal.ofReal (L.scale I.1)⁻¹ * W I) +
          ENNReal.ofReal (L.scale I.1)⁻¹ * Z I + ENNReal.ofReal (L.scale I.1)⁻¹ *
            (ENNReal.ofReal (256 * δ ^ 2) * ENNReal.ofReal (kernelBound C0)) * η := by
    intro I hI
    refine (mul_le_mul_right (hmean I hI) _).trans (le_of_eq ?_)
    simp only [hU, hW, hZ, hT]
    ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← hΛ]
  have T1' : ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * U I ≤ (1 + localFormConstant c0 C0 q N) *
      ((Cm * κ) ^ 4 * (ENNReal.ofReal (A ^ (ps - 2)) ^ (1 / ps) *
        ((∫⁻ y, V a y) ^ (1 / ps) * (∫⁻ y, V b y) ^ (1 / ps) * ρ ^ (2 / po)))) := by
    rw [hU]
    exact T1
  refine add_le_add (add_le_add (add_le_add (mul_le_mul_right T1' _) (mul_le_mul_right ?_ _)) ?_) hΛη
  · rw [hW]
    exact T2'
  · rw [hZ]
    exact T3'

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (p. 54): the rectangles of leaf depths

"Partition all four-tuples of leaf depths as follows.  If the minimum `t` occurs in at least two slots, specify its set
of attaining slots.  Those slots have depth `t`, and all the others have depth greater than `t`. …  If the minimum is
unique, designate its slot `a`.  The minimum and the second minimum have a unique smallest dyadic index interval whose
lower and upper halves, denoted `L`, `U`, contain them respectively.  Specify the nonempty set of slots other than `a`
whose depth lies in `U`; all remaining slots have depth greater than every index in `U`. …  This gives a disjoint
partition into rectangles of leaf masks."

* `Rct` — the rectangles; `Rct.msk` — the condition on the depth in one slot, so that a rectangle is a product;
* `level_ex`, `level_unique` — the smallest dyadic interval separating two indices;
* **`rct_partition`** — every four-tuple lies in exactly one valid rectangle;
* `level_lt` — there are at most `m` levels if the depths are below `2^m`; `pos_lt` — and at most `2^m` positions;
* `reg_ge` — every slot except possibly `a` has depth at least the start `t` of the upper half;
* `mask_disj_a`, `mask_disj_b`, `tie_disj` — the designated masks are disjoint as the position varies.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset

/-- A rectangle: a common minimum `t` on the set `A`, or a unique minimum in the slot `a`, the dyadic interval of length
`2^(e+1)` at the position `c`, and the set `B` of the other slots with depth in its upper half. -/
inductive Rct where
  | tie (t : ℕ) (A : Finset (Fin 4))
  | uni (a : Fin 4) (e c : ℕ) (B : Finset (Fin 4))

/-- The condition of a rectangle on the depth `x` in the slot `j`. -/
def Rct.msk : Rct → Fin 4 → ℕ → Prop
  | .tie t A, j, x => if j ∈ A then x = t else t < x
  | .uni a e c B, j, x => if j = a then x / 2 ^ e = 2 * c else if j ∈ B then x / 2 ^ e = 2 * c + 1 else
      2 * c + 1 < x / 2 ^ e

/-- The rectangles which are used. -/
def Rct.Valid : Rct → Prop
  | .tie _ A => 2 ≤ A.card
  | .uni a _ _ B => a ∉ B ∧ B.Nonempty

/-! ### The smallest dyadic interval -/

theorem level_up {x y e : ℕ} (h : x / 2 ^ e = y / 2 ^ e) {e' : ℕ} (he : e ≤ e') : x / 2 ^ e' = y / 2 ^ e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem half_split {u v : ℕ} (h1 : u ≤ v) (h2 : u ≠ v) (h3 : u / 2 = v / 2) :
    u = 2 * (u / 2) ∧ v = 2 * (u / 2) + 1 := by
  omega

theorem level_ex {x y : ℕ} (h : x < y) : ∃ e c, x / 2 ^ e = 2 * c ∧ y / 2 ^ e = 2 * c + 1 := by
  have hex : ∃ n, x / 2 ^ n = y / 2 ^ n :=
    ⟨y, by rw [Nat.div_eq_of_lt (h.trans Nat.lt_two_pow_self), Nat.div_eq_of_lt Nat.lt_two_pow_self]⟩
  obtain ⟨n, h1, h2⟩ : ∃ n, x / 2 ^ n = y / 2 ^ n ∧ ∀ k < n, x / 2 ^ k ≠ y / 2 ^ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  cases n with
  | zero =>
    rw [pow_zero, Nat.div_one, Nat.div_one] at h1
    exact absurd h1 h.ne
  | succ e =>
    have h3 := h2 e (Nat.lt_succ_self e)
    have h4 : x / 2 ^ e ≤ y / 2 ^ e := Nat.div_le_div_right h.le
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
    exact ⟨e, x / 2 ^ e / 2, half_split h4 h3 h1⟩

theorem level_half {x y e c : ℕ} (h1 : x / 2 ^ e = 2 * c) (h2 : y / 2 ^ e = 2 * c + 1) :
    x / 2 ^ (e + 1) = y / 2 ^ (e + 1) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1, h2]
  omega

theorem level_unique {x y e c e' c' : ℕ} (h1 : x / 2 ^ e = 2 * c) (h2 : y / 2 ^ e = 2 * c + 1)
    (h1' : x / 2 ^ e' = 2 * c') (h2' : y / 2 ^ e' = 2 * c' + 1) : e = e' ∧ c = c' := by
  have he : e = e' := by
    rcases lt_trichotomy e e' with h | h | h
    · have h3 := level_up (level_half h1 h2) (Nat.succ_le_of_lt h)
      omega
    · exact h
    · have h3 := level_up (level_half h1' h2') (Nat.succ_le_of_lt h)
      omega
  subst he
  exact ⟨rfl, by omega⟩

/-! ### Consequences of membership -/

section Mem

variable {k : Fin 4 → ℕ} {a : Fin 4} {e c : ℕ} {B : Finset (Fin 4)}

theorem uni_a (h : ∀ j, (Rct.uni a e c B).msk j (k j)) : k a / 2 ^ e = 2 * c := by
  have h1 : (if a = a then k a / 2 ^ e = 2 * c else if a ∈ B then k a / 2 ^ e = 2 * c + 1 else
    2 * c + 1 < k a / 2 ^ e) := h a
  rwa [if_pos rfl] at h1

theorem uni_mem (h : ∀ j, (Rct.uni a e c B).msk j (k j)) {j : Fin 4} (hj : j ≠ a) :
    (j ∈ B ∧ k j / 2 ^ e = 2 * c + 1) ∨ (j ∉ B ∧ 2 * c + 1 < k j / 2 ^ e) := by
  have h1 : (if j = a then k j / 2 ^ e = 2 * c else if j ∈ B then k j / 2 ^ e = 2 * c + 1 else
    2 * c + 1 < k j / 2 ^ e) := h j
  rw [if_neg hj] at h1
  by_cases hB : j ∈ B
  · rw [if_pos hB] at h1
    exact Or.inl ⟨hB, h1⟩
  · rw [if_neg hB] at h1
    exact Or.inr ⟨hB, h1⟩

theorem uni_ge (h : ∀ j, (Rct.uni a e c B).msk j (k j)) {j : Fin 4} (hj : j ≠ a) : 2 * c + 1 ≤ k j / 2 ^ e := by
  rcases uni_mem h hj with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

/-- The slot `a` has the strictly smallest depth. -/
theorem uni_lt (h : ∀ j, (Rct.uni a e c B).msk j (k j)) {j : Fin 4} (hj : j ≠ a) : k a < k j := by
  by_contra hcon
  have h1 : k j / 2 ^ e ≤ k a / 2 ^ e := Nat.div_le_div_right (not_lt.1 hcon)
  have h2 := uni_a h
  have h3 := uni_ge h hj
  omega

/-- Any slot with the second smallest depth is in the upper half. -/
theorem uni_second (h : ∀ j, (Rct.uni a e c B).msk j (k j)) (hv : (Rct.uni a e c B).Valid) {b : Fin 4} (hb : b ≠ a)
    (hmin : ∀ j, j ≠ a → k b ≤ k j) : k b / 2 ^ e = 2 * c + 1 := by
  obtain ⟨ha, j, hj⟩ : a ∉ B ∧ B.Nonempty := hv
  have hja : j ≠ a := fun hh => ha (hh ▸ hj)
  have h1 : k b / 2 ^ e ≤ k j / 2 ^ e := Nat.div_le_div_right (hmin j hja)
  have h2 := uni_ge h hb
  rcases uni_mem h hja with ⟨_, h3⟩ | ⟨h3, _⟩
  · omega
  · exact absurd hj h3

variable {t : ℕ} {A : Finset (Fin 4)}

theorem tie_mem (h : ∀ j, (Rct.tie t A).msk j (k j)) (j : Fin 4) : (j ∈ A ∧ k j = t) ∨ (j ∉ A ∧ t < k j) := by
  have h1 : (if j ∈ A then k j = t else t < k j) := h j
  by_cases hA : j ∈ A
  · rw [if_pos hA] at h1
    exact Or.inl ⟨hA, h1⟩
  · rw [if_neg hA] at h1
    exact Or.inr ⟨hA, h1⟩

theorem tie_iff (h : ∀ j, (Rct.tie t A).msk j (k j)) (j : Fin 4) : j ∈ A ↔ k j = t := by
  rcases tie_mem h j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact ⟨fun h3 => absurd h3 h1, fun h3 => absurd h3 h2.ne'⟩

theorem tie_ge (h : ∀ j, (Rct.tie t A).msk j (k j)) (j : Fin 4) : t ≤ k j := by
  rcases tie_mem h j with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

theorem tie_nonempty (hv : (Rct.tie t A).Valid) : A.Nonempty := by
  have h : 2 ≤ A.card := hv
  exact card_pos.1 (by omega)

/-- A common minimum and a unique minimum exclude each other. -/
theorem tie_uni (h : ∀ j, (Rct.tie t A).msk j (k j)) (hv : (Rct.tie t A).Valid)
    (h' : ∀ j, (Rct.uni a e c B).msk j (k j)) : False := by
  have h1 : 1 < A.card := hv
  obtain ⟨j, hj, hja⟩ := exists_mem_ne h1 a
  have h2 := (tie_iff h j).1 hj
  have h3 := uni_lt h' hja
  have h4 := tie_ge h a
  omega

end Mem

/-! ### The partition -/

theorem rct_exists (k : Fin 4 → ℕ) : ∃ ρ : Rct, ρ.Valid ∧ ∀ j, ρ.msk j (k j) := by
  obtain ⟨a, _, ha⟩ := exists_min_image (univ : Finset (Fin 4)) k univ_nonempty
  by_cases hc : 2 ≤ (univ.filter fun j => k j = k a).card
  · refine ⟨.tie (k a) (univ.filter fun j => k j = k a), hc, fun j => ?_⟩
    show if j ∈ univ.filter (fun j => k j = k a) then k j = k a else k a < k j
    by_cases hj : k j = k a
    · rw [if_pos (mem_filter.2 ⟨mem_univ j, hj⟩)]
      exact hj
    · rw [if_neg (show ¬ j ∈ univ.filter (fun j => k j = k a) from fun hh => hj (mem_filter.1 hh).2)]
      exact lt_of_le_of_ne (ha j (mem_univ j)) (Ne.symm hj)
  · have hlt : ∀ j, j ≠ a → k a < k j := fun j hj => by
      refine lt_of_le_of_ne (ha j (mem_univ j)) fun hh => hc ?_
      exact one_lt_card.2 ⟨j, mem_filter.2 ⟨mem_univ j, hh.symm⟩, a, mem_filter.2 ⟨mem_univ a, rfl⟩, hj⟩
    have hne : (univ.erase a : Finset (Fin 4)).Nonempty :=
      card_pos.1 (by rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]; norm_num)
    obtain ⟨b, hb, hmin⟩ := exists_min_image (univ.erase a) k hne
    have hba := ne_of_mem_erase hb
    obtain ⟨e, c, h1, h2⟩ := level_ex (hlt b hba)
    refine ⟨.uni a e c (univ.filter fun j => j ≠ a ∧ k j / 2 ^ e = 2 * c + 1),
      ⟨fun hh => (mem_filter.1 hh).2.1 rfl, b, mem_filter.2 ⟨mem_univ b, hba, h2⟩⟩, fun j => ?_⟩
    show if j = a then k j / 2 ^ e = 2 * c else
      if j ∈ univ.filter (fun j => j ≠ a ∧ k j / 2 ^ e = 2 * c + 1) then k j / 2 ^ e = 2 * c + 1 else
        2 * c + 1 < k j / 2 ^ e
    by_cases hj : j = a
    · rw [if_pos hj, hj]
      exact h1
    · rw [if_neg hj]
      have h3 : k b / 2 ^ e ≤ k j / 2 ^ e := Nat.div_le_div_right (hmin j (mem_erase.2 ⟨hj, mem_univ j⟩))
      by_cases h4 : k j / 2 ^ e = 2 * c + 1
      · rw [if_pos (mem_filter.2 ⟨mem_univ j, hj, h4⟩)]
        exact h4
      · rw [if_neg fun hh => h4 (mem_filter.1 hh).2.2]
        omega

theorem rct_unique {k : Fin 4 → ℕ} {ρ ρ' : Rct} (hv : ρ.Valid) (h : ∀ j, ρ.msk j (k j)) (hv' : ρ'.Valid)
    (h' : ∀ j, ρ'.msk j (k j)) : ρ = ρ' := by
  cases ρ with
  | tie t A =>
    cases ρ' with
    | tie t' A' =>
      obtain ⟨j, hj⟩ := tie_nonempty hv
      obtain ⟨j', hj'⟩ := tie_nonempty hv'
      have h1 := (tie_iff h j).1 hj
      have h2 := (tie_iff h' j').1 hj'
      have h3 := tie_ge h j'
      have h4 := tie_ge h' j
      have ht : t = t' := by omega
      subst ht
      have hA : A = A' := by
        ext i
        rw [tie_iff h i, tie_iff h' i]
      rw [hA]
    | uni a e c B => exact (tie_uni h hv h').elim
  | uni a e c B =>
    cases ρ' with
    | tie t' A' => exact (tie_uni h' hv' h).elim
    | uni a' e' c' B' =>
      have ha : a = a' := by
        by_contra hne
        have h1 := uni_lt h (Ne.symm hne)
        have h2 := uni_lt h' hne
        omega
      subst ha
      have hne : (univ.erase a : Finset (Fin 4)).Nonempty :=
        card_pos.1 (by rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]; norm_num)
      obtain ⟨b, hb, hmin⟩ := exists_min_image (univ.erase a) k hne
      have hba := ne_of_mem_erase hb
      have hmin' : ∀ j, j ≠ a → k b ≤ k j := fun j hj => hmin j (mem_erase.2 ⟨hj, mem_univ j⟩)
      obtain ⟨he, hc⟩ := level_unique (uni_a h) (uni_second h hv hba hmin') (uni_a h') (uni_second h' hv' hba hmin')
      subst he
      subst hc
      have hB : B = B' := by
        have haB : a ∉ B := hv.1
        have haB' : a ∉ B' := hv'.1
        ext i
        by_cases hi : i = a
        · rw [hi]
          exact ⟨fun hh => absurd hh haB, fun hh => absurd hh haB'⟩
        · rcases uni_mem h hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases uni_mem h' hi with ⟨h3, _⟩ | ⟨_, h4⟩
            · exact ⟨fun _ => h3, fun _ => h1⟩
            · omega
          · rcases uni_mem h' hi with ⟨_, h4⟩ | ⟨h3, _⟩
            · omega
            · exact ⟨fun hh => absurd hh h1, fun hh => absurd hh h3⟩
      rw [hB]

/-- **The rectangles partition all four-tuples of leaf depths.** -/
theorem rct_partition (k : Fin 4 → ℕ) : ∃! ρ : Rct, ρ.Valid ∧ ∀ j, ρ.msk j (k j) := by
  obtain ⟨ρ, h1, h2⟩ := rct_exists k
  exact ⟨ρ, ⟨h1, h2⟩, fun ρ' h => rct_unique h.1 h.2 h1 h2⟩

/-! ### Levels and positions -/

section Count

variable {k : Fin 4 → ℕ} {a : Fin 4} {e c m : ℕ} {B : Finset (Fin 4)}

theorem upper_le (h : ∀ j, (Rct.uni a e c B).msk j (k j)) (hv : (Rct.uni a e c B).Valid) (hk : ∀ j, k j < 2 ^ m) :
    (2 * c + 1) * 2 ^ e < 2 ^ m := by
  obtain ⟨ha, j, hj⟩ : a ∉ B ∧ B.Nonempty := hv
  have h1 := uni_ge h (fun hh => ha (hh ▸ hj) : j ≠ a)
  exact ((Nat.le_div_iff_mul_le (Nat.two_pow_pos e)).1 h1).trans_lt (hk j)

/-- **There are at most `m` length levels.** -/
theorem level_lt (h : ∀ j, (Rct.uni a e c B).msk j (k j)) (hv : (Rct.uni a e c B).Valid) (hk : ∀ j, k j < 2 ^ m) :
    e < m := by
  have h1 := upper_le h hv hk
  have h2 : 2 ^ e ≤ (2 * c + 1) * 2 ^ e := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (h2.trans_lt h1)

/-- **There are at most `2^m` positions.** -/
theorem pos_lt (h : ∀ j, (Rct.uni a e c B).msk j (k j)) (hv : (Rct.uni a e c B).Valid) (hk : ∀ j, k j < 2 ^ m) :
    c < 2 ^ m := by
  have h1 := upper_le h hv hk
  have h2 : (2 * c + 1) * 1 ≤ (2 * c + 1) * 2 ^ e := Nat.mul_le_mul_left _ (Nat.two_pow_pos e)
  omega

/-- **The regular slots**: every slot except possibly `a` has depth at least `t = min U = (2c + 1) 2^e`. -/
theorem reg_ge (h : ∀ j, (Rct.uni a e c B).msk j (k j)) {j : Fin 4} (hj : j ≠ a) : (2 * c + 1) * 2 ^ e ≤ k j :=
  (Nat.le_div_iff_mul_le (Nat.two_pow_pos e)).1 (uni_ge h hj)

end Count

/-- The masks of the slot `a` are disjoint as the position varies. -/
theorem mask_disj_a {a : Fin 4} {e c c' x : ℕ} {B B' : Finset (Fin 4)} (h : (Rct.uni a e c B).msk a x)
    (h' : (Rct.uni a e c' B').msk a x) : c = c' := by
  have h1 : (if a = a then x / 2 ^ e = 2 * c else if a ∈ B then x / 2 ^ e = 2 * c + 1 else 2 * c + 1 < x / 2 ^ e) := h
  have h2 : (if a = a then x / 2 ^ e = 2 * c' else if a ∈ B' then x / 2 ^ e = 2 * c' + 1 else
    2 * c' + 1 < x / 2 ^ e) := h'
  rw [if_pos rfl] at h1 h2
  omega

/-- The masks of a designated slot `b` of the upper half are disjoint as the position varies. -/
theorem mask_disj_b {a b : Fin 4} {e c c' x : ℕ} {B : Finset (Fin 4)} (hb : b ∈ B) (hba : b ≠ a)
    (h : (Rct.uni a e c B).msk b x) (h' : (Rct.uni a e c' B).msk b x) : c = c' := by
  have h1 : (if b = a then x / 2 ^ e = 2 * c else if b ∈ B then x / 2 ^ e = 2 * c + 1 else 2 * c + 1 < x / 2 ^ e) := h
  have h2 : (if b = a then x / 2 ^ e = 2 * c' else if b ∈ B then x / 2 ^ e = 2 * c' + 1 else
    2 * c' + 1 < x / 2 ^ e) := h'
  rw [if_neg hba, if_pos hb] at h1 h2
  omega

/-- The masks of an attaining slot are disjoint as the common minimum varies. -/
theorem tie_disj {b : Fin 4} {t t' x : ℕ} {A : Finset (Fin 4)} (hb : b ∈ A) (h : (Rct.tie t A).msk b x)
    (h' : (Rct.tie t' A).msk b x) : t = t' := by
  have h1 : (if b ∈ A then x = t else t < x) := h
  have h2 : (if b ∈ A then x = t' else t' < x) := h'
  rw [if_pos hb] at h1 h2
  omega

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (p. 54): the levels and positions of the rectangles, and the masks

* `Lev`, `rk`, `st` — a length level with its assignment of slots, the rectangle at the position `i`, and its first depth `t`;
* `des` — the designated slots `a ≠ b` and the possible heavy slot of a level;
* `Levs`, `Levs_card`, `Pos` — `O(1 + log(K+2))` levels, and at most `K + 1` positions for each;
* **`part_sum`** — the disjoint partition into rectangles, for products;
* `structure Leaf` — the leaves: disjoint cells which cover the root, in the depths `d₀, …, d₀ + K`;
* `Em` — the union of the leaves selected in a slot; **`mask_sum`** — the partition of a product of four inputs;
* `root_mass`, **`pos_mass`** — designated disjointness: `∑_ι ∫_{E_{a,ι}} V ≤ |R|`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-! ### Levels -/

abbrev Lev := Finset (Fin 4) ⊕ (Fin 4 × ℕ × Finset (Fin 4))

/-- The rectangle of a level at the position `i`. -/
def rk : Lev → ℕ → Rct
  | .inl A, i => .tie i A
  | .inr x, i => .uni x.1 x.2.1 i x.2.2

/-- The first depth `t` of the regular slots. -/
def st : Lev → ℕ → ℕ
  | .inl _, i => i
  | .inr x, i => (2 * i + 1) * 2 ^ x.2.1

/-- The levels which are used. -/
def LV : Lev → Prop
  | .inl A => 2 ≤ A.card
  | .inr x => x.1 ∉ x.2.2 ∧ x.2.2.Nonempty

theorem rk_valid {l : Lev} (h : LV l) (i : ℕ) : (rk l i).Valid := by
  cases l with
  | inl A => exact h
  | inr x => exact h

theorem st_ge (l : Lev) (i : ℕ) : i ≤ st l i := by
  cases l with
  | inl A => exact le_rfl
  | inr x =>
    show i ≤ (2 * i + 1) * 2 ^ x.2.1
    have h1 : (2 * i + 1) * 1 ≤ (2 * i + 1) * 2 ^ x.2.1 := Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
    omega

/-- **The designated slots.** -/
theorem des {l : Lev} (h : LV l) : ∃ (a b : Fin 4) (ho : Option (Fin 4)), a ≠ b ∧ (ho = none ∨ ho = some a) ∧
    (∀ i i' x, (rk l i).msk a x → (rk l i').msk a x → i = i') ∧
    (∀ i i' x, (rk l i).msk b x → (rk l i').msk b x → i = i') ∧
    (∀ i x, (rk l i).msk a x → x ≤ st l i) ∧
    ∀ i x j, ho ≠ some j → (rk l i).msk j x → st l i ≤ x := by
  cases l with
  | inl A =>
    have hA : 2 ≤ A.card := h
    obtain ⟨a, ha⟩ : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < A.card) a
    refine ⟨a, b, none, hba.symm, Or.inl rfl, fun i i' x h1 h2 => tie_disj ha h1 h2, fun i i' x h1 h2 => tie_disj hb h1 h2,
      fun i x h1 => ?_, fun i x j _ h1 => ?_⟩
    · have h2 : (if a ∈ A then x = i else i < x) := h1
      rw [if_pos ha] at h2
      exact h2.le
    · have h2 : (if j ∈ A then x = i else i < x) := h1
      by_cases hj : j ∈ A
      · rw [if_pos hj] at h2
        exact h2.ge
      · rw [if_neg hj] at h2
        exact h2.le
  | inr y =>
    obtain ⟨a, e, B⟩ := y
    obtain ⟨haB, b, hb⟩ : a ∉ B ∧ B.Nonempty := h
    have hba : b ≠ a := fun hh => haB (hh ▸ hb)
    refine ⟨a, b, some a, hba.symm, Or.inr rfl, fun i i' x h1 h2 => mask_disj_a h1 h2, fun i i' x h1 h2 =>
      mask_disj_b hb hba h1 h2, fun i x h1 => ?_, fun i x j hj h1 => ?_⟩
    · have h2 : (if a = a then x / 2 ^ e = 2 * i else if a ∈ B then x / 2 ^ e = 2 * i + 1 else 2 * i + 1 < x / 2 ^ e) := h1
      rw [if_pos rfl] at h2
      have h3 : x / 2 ^ e < 2 * i + 1 := by omega
      exact ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).1 h3).le
    · have hja : j ≠ a := fun hh => hj (by rw [hh])
      have h2 : (if j = a then x / 2 ^ e = 2 * i else if j ∈ B then x / 2 ^ e = 2 * i + 1 else 2 * i + 1 < x / 2 ^ e) := h1
      rw [if_neg hja] at h2
      have h3 : 2 * i + 1 ≤ x / 2 ^ e := by
        by_cases hjB : j ∈ B
        · rw [if_pos hjB] at h2
          omega
        · rw [if_neg hjB] at h2
          omega
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos e)).1 h3

/-- The number of values of the exponent `e`. -/
def eN (K : ℕ) : ℕ := Nat.log 2 (K + 1) + 1

def Levs (K : ℕ) : Finset Lev :=
  ((univ : Finset (Fin 4)).powerset.filter fun A => 2 ≤ A.card).disjSum
    (((univ : Finset (Fin 4)) ×ˢ range (eN K) ×ˢ (univ : Finset (Fin 4)).powerset).filter fun x => x.1 ∉ x.2.2 ∧ x.2.2.Nonempty)

theorem Levs_LV {K : ℕ} {l : Lev} (h : l ∈ Levs K) : LV l := by
  cases l with
  | inl A => exact (mem_filter.1 (inl_mem_disjSum.1 h)).2
  | inr x => exact (mem_filter.1 (inr_mem_disjSum.1 h)).2

/-- **The number of levels.** -/
theorem Levs_card (K : ℕ) : (Levs K).card ≤ 16 + 64 * eN K := by
  have hp : ((univ : Finset (Fin 4)).powerset).card = 16 := by
    rw [card_powerset, card_univ, Fintype.card_fin]
    norm_num
  unfold Levs
  rw [card_disjSum]
  refine add_le_add ((card_filter_le _ _).trans hp.le) ((card_filter_le _ _).trans (le_of_eq ?_))
  rw [card_product, card_product, card_range, hp, card_univ, Fintype.card_fin]
  ring

/-- The positions of a level. -/
def Pos (K : ℕ) (l : Lev) : Finset ℕ := (range (K + 1)).filter fun i => st l i ≤ K

theorem Pos_card (K : ℕ) (l : Lev) : (Pos K l).card ≤ K + 1 := (card_filter_le _ _).trans (card_range _).le

/-- Every four-tuple of depths occurs at exactly one level and position. -/
theorem lev_unique {K : ℕ} {k : Fin 4 → ℕ} (hk : ∀ j, k j ≤ K) :
    ∃ l ∈ Levs K, ∃ i ∈ Pos K l, (∀ j, (rk l i).msk j (k j)) ∧
      ∀ l' ∈ Levs K, ∀ i', (∀ j, (rk l' i').msk j (k j)) → l' = l ∧ i' = i := by
  obtain ⟨ρ, ⟨hv, hm⟩, hu⟩ := rct_partition k
  have fin : ∀ l i, rk l i = ρ → l ∈ Levs K → ∃ l ∈ Levs K, ∃ i ∈ Pos K l, (∀ j, (rk l i).msk j (k j)) ∧
      ∀ l' ∈ Levs K, ∀ i', (∀ j, (rk l' i').msk j (k j)) → l' = l ∧ i' = i := by
    intro l i hl hlm
    have hm' : ∀ j, (rk l i).msk j (k j) := by
      rw [hl]
      exact hm
    obtain ⟨a, b, ho, hab, hho, -, -, -, h4⟩ := des (Levs_LV hlm)
    have hb : ho ≠ some b := by
      rcases hho with h | h
      · rw [h]
        simp
      · rw [h]
        exact fun hh => hab (Option.some.inj hh)
    have hst : st l i ≤ K := (h4 i (k b) b hb (hm' b)).trans (hk b)
    refine ⟨l, hlm, i, ?_, hm', ?_⟩
    · refine mem_filter.2 ⟨mem_range.2 ?_, hst⟩
      have := st_ge l i
      omega
    · intro l' hl' i' hm2
      have h5 : rk l' i' = rk l i := (hu _ ⟨rk_valid (Levs_LV hl') i', hm2⟩).trans hl.symm
      cases l with
      | inl A =>
        cases l' with
        | inl A' =>
          have h6 : Rct.tie i' A' = Rct.tie i A := h5
          obtain ⟨h7, h8⟩ := Rct.tie.inj h6
          exact ⟨by rw [h8], h7⟩
        | inr x' =>
          have h6 : Rct.uni x'.1 x'.2.1 i' x'.2.2 = Rct.tie i A := h5
          exact absurd h6 (by simp)
      | inr x =>
        cases l' with
        | inl A' =>
          have h6 : Rct.tie i' A' = Rct.uni x.1 x.2.1 i x.2.2 := h5
          exact absurd h6 (by simp)
        | inr x' =>
          have h6 : Rct.uni x'.1 x'.2.1 i' x'.2.2 = Rct.uni x.1 x.2.1 i x.2.2 := h5
          obtain ⟨h7, h8, h9, h10⟩ := Rct.uni.inj h6
          exact ⟨congrArg Sum.inr (Prod.ext h7 (Prod.ext h8 h10)), h9⟩
  cases hρ : ρ with
  | tie t A =>
    refine fin (.inl A) t hρ.symm ?_
    rw [hρ] at hv
    exact inl_mem_disjSum.2 (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hv⟩)
  | uni a e c B =>
    refine fin (.inr (a, e, B)) c hρ.symm ?_
    rw [hρ] at hv hm
    have hv' : a ∉ B ∧ B.Nonempty := hv
    obtain ⟨b, hb⟩ := hv'.2
    have hba : b ≠ a := fun hh => hv'.1 (hh ▸ hb)
    have h1 : (2 * c + 1) * 2 ^ e ≤ K := (reg_ge hm hba).trans (hk b)
    have h2 : 2 ^ e ≤ K + 1 := by
      have h3 : 1 * 2 ^ e ≤ (2 * c + 1) * 2 ^ e := Nat.mul_le_mul_right _ (by omega)
      omega
    have h4 : e ∈ range (eN K) := mem_range.2 (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) h2))
    exact inr_mem_disjSum.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_univ a, mem_product.2 ⟨h4, mem_powerset.2 (subset_univ _)⟩⟩, hv'⟩)

/-- **The partition into rectangles, for products.** -/
theorem part_sum {K : ℕ} {k : Fin 4 → ℕ} (hk : ∀ j, k j ≤ K) (u : Fin 4 → ℂ) :
    ∑ l ∈ Levs K, ∑ i ∈ Pos K l, ∏ j, (if (rk l i).msk j (k j) then u j else 0) = ∏ j, u j := by
  obtain ⟨l, hl, i, hi, hm, hu⟩ := lev_unique hk
  have zero : ∀ l' ∈ Levs K, ∀ i', ¬(l' = l ∧ i' = i) → ∏ j, (if (rk l' i').msk j (k j) then u j else 0) = 0 := by
    intro l' hl' i' hne
    have h1 : ¬∀ j, (rk l' i').msk j (k j) := fun h => hne (hu l' hl' i' h)
    obtain ⟨j, hj⟩ := not_forall.1 h1
    exact prod_eq_zero (mem_univ j) (if_neg hj)
  rw [sum_eq_single_of_mem l hl fun l' hl' hne => sum_eq_zero fun i' _ => zero l' hl' i' fun h => hne h.1,
    sum_eq_single_of_mem i hi fun i' _ hne => zero l hl i' fun h => hne h.2]
  exact prod_congr rfl fun j _ => if_pos (hm j)

/-! ### Leaves -/

/-- The leaves of the tree piece. -/
structure Leaf (L : GridLattice) (𝓛 : Finset GridCell) (Rt : GridCell) (d₀ : ℤ) (K : ℕ) : Prop where
  sub : ∀ J ∈ 𝓛, cellInterval L J ⊆ cellInterval L Rt
  cov : ∀ y ∈ cellInterval L Rt, ∃ J ∈ 𝓛, y ∈ cellInterval L J
  dis : (𝓛 : Set GridCell).PairwiseDisjoint (cellInterval L)
  dep : ∀ J ∈ 𝓛, d₀ ≤ J.1 ∧ J.1 ≤ d₀ + K

theorem cell_meas (L : GridLattice) (I : GridCell) : MeasurableSet (cellInterval L I) := measurableSet_Ico

theorem cell_vol (L : GridLattice) (I : GridCell) : volume (cellInterval L I) = ENNReal.ofReal (L.scale I.1) := by
  unfold cellInterval
  rw [Real.volume_Ico, add_sub_cancel_left]

variable {L : GridLattice} {𝓛 : Finset GridCell} {Rt : GridCell} {d₀ : ℤ} {K : ℕ}

theorem Leaf.uniq (H : Leaf L 𝓛 Rt d₀ K) {J J' : GridCell} (hJ : J ∈ 𝓛) (hJ' : J' ∈ 𝓛) {y : ℝ} (h : y ∈ cellInterval L J)
    (h' : y ∈ cellInterval L J') : J = J' := by
  by_contra hne
  exact Set.disjoint_left.1 (H.dis (mem_coe.2 hJ) (mem_coe.2 hJ') hne) h h'

theorem Leaf.dp_le (H : Leaf L 𝓛 Rt d₀ K) {J : GridCell} (hJ : J ∈ 𝓛) : dp d₀ J ≤ K := by
  have h := H.dep J hJ
  unfold dp
  omega

/-- The union of the leaves selected by a rectangle in the slot `j`. -/
def Em (L : GridLattice) (𝓛 : Finset GridCell) (d₀ : ℤ) (ρ : Rct) (j : Fin 4) : Set ℝ :=
  ⋃ J ∈ 𝓛.filter fun J => ρ.msk j (dp d₀ J), cellInterval L J

theorem Em_meas (ρ : Rct) (j : Fin 4) : MeasurableSet (Em L 𝓛 d₀ ρ j) :=
  Finset.measurableSet_biUnion _ fun J _ => cell_meas L J

theorem Leaf.mem_Em (H : Leaf L 𝓛 Rt d₀ K) {J : GridCell} (hJ : J ∈ 𝓛) {y : ℝ} (hy : y ∈ cellInterval L J) (ρ : Rct)
    (j : Fin 4) : y ∈ Em L 𝓛 d₀ ρ j ↔ ρ.msk j (dp d₀ J) := by
  constructor
  · intro h
    obtain ⟨J', hJ', hy'⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨h1, h2⟩ := mem_filter.1 hJ'
    rw [H.uniq hJ h1 hy hy']
    exact h2
  · intro h
    exact Set.mem_iUnion₂.2 ⟨J, mem_filter.2 ⟨hJ, h⟩, hy⟩

theorem Leaf.Em_sub (H : Leaf L 𝓛 Rt d₀ K) (ρ : Rct) (j : Fin 4) : Em L 𝓛 d₀ ρ j ⊆ cellInterval L Rt :=
  Set.iUnion₂_subset fun J hJ => H.sub J (mem_filter.1 hJ).1

/-- **The partition of a product of four inputs.** -/
theorem Leaf.mask_sum (H : Leaf L 𝓛 Rt d₀ K) (z : Fin 4 → ℝ → ℂ) {y : Fin 4 → ℝ} (hy : ∀ j, y j ∈ cellInterval L Rt) :
    ∑ l ∈ Levs K, ∑ i ∈ Pos K l, ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z j) (y j) = ∏ j, z j (y j) := by
  choose J hJ hyJ using fun j => H.cov (y j) (hy j)
  rw [← part_sum (k := fun j => dp d₀ (J j)) (fun j => H.dp_le (hJ j)) fun j => z j (y j)]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have hiff := H.mem_Em (hJ j) (hyJ j) (rk l i) j
  by_cases h : (rk l i).msk j (dp d₀ (J j))
  · rw [if_pos h, Set.indicator_of_mem (hiff.2 h)]
  · rw [if_neg h, Set.indicator_of_notMem fun hh => h (hiff.1 hh)]

/-! ### Masses -/

variable {V : ℝ → ℝ≥0∞}

/-- The mass on a set which is a union of leaves contained in `B`. -/
theorem Leaf.sel_mass (H : Leaf L 𝓛 Rt d₀ K) (hV : ∀ J ∈ 𝓛, ∫⁻ y in cellInterval L J, V y ≤ ENNReal.ofReal (L.scale J.1))
    {T : Finset GridCell} (hT : T ⊆ 𝓛) {B : Set ℝ} (hB : ∀ J ∈ T, cellInterval L J ⊆ B) :
    ∫⁻ y in ⋃ J ∈ T, cellInterval L J, V y ≤ volume B :=
  cover_mass (H.dis.subset (coe_subset.2 hT)) (fun J _ => cell_meas L J)
    (fun J hJ => by
      rw [cell_vol]
      exact hV J (hT hJ)) hB

theorem Leaf.root_mass (H : Leaf L 𝓛 Rt d₀ K)
    (hV : ∀ J ∈ 𝓛, ∫⁻ y in cellInterval L J, V y ≤ ENNReal.ofReal (L.scale J.1)) :
    ∫⁻ y in cellInterval L Rt, V y ≤ ENNReal.ofReal (L.scale Rt.1) := by
  rw [← cell_vol]
  refine (lintegral_mono_set fun y hy => ?_).trans (H.sel_mass hV (Subset.refl 𝓛) H.sub)
  obtain ⟨J, hJ, hy'⟩ := H.cov y hy
  exact Set.mem_iUnion₂.2 ⟨J, hJ, hy'⟩

theorem ind_int {E : Set ℝ} (hE : MeasurableSet E) (V : ℝ → ℝ≥0∞) : ∫⁻ y, E.indicator V y = ∫⁻ y in E, V y :=
  lintegral_indicator hE V

theorem Leaf.Em_mass (H : Leaf L 𝓛 Rt d₀ K)
    (hV : ∀ J ∈ 𝓛, ∫⁻ y in cellInterval L J, V y ≤ ENNReal.ofReal (L.scale J.1)) (ρ : Rct) (j : Fin 4) :
    ∫⁻ y, (Em L 𝓛 d₀ ρ j).indicator V y ≤ ENNReal.ofReal (L.scale Rt.1) := by
  rw [ind_int (Em_meas ρ j)]
  exact (lintegral_mono_set (H.Em_sub ρ j)).trans (H.root_mass hV)

/-- **Designated disjointness.** -/
theorem Leaf.pos_mass (H : Leaf L 𝓛 Rt d₀ K) (mV : Measurable V)
    (hV : ∀ J ∈ 𝓛, ∫⁻ y in cellInterval L J, V y ≤ ENNReal.ofReal (L.scale J.1)) {l : Lev} {j : Fin 4}
    (hd : ∀ i i' x, (rk l i).msk j x → (rk l i').msk j x → i = i') (T : Finset ℕ) :
    ∑ i ∈ T, ∫⁻ y, (Em L 𝓛 d₀ (rk l i) j).indicator V y ≤ ENNReal.ofReal (L.scale Rt.1) := by
  rw [← lintegral_finsetSum T fun i _ => mV.indicator (Em_meas (rk l i) j)]
  refine le_trans (lintegral_mono fun y => ?_) ((ind_int (cell_meas L Rt) V).le.trans (H.root_mass hV))
  show ∑ i ∈ T, (Em L 𝓛 d₀ (rk l i) j).indicator V y ≤ (cellInterval L Rt).indicator V y
  by_cases h : ∃ i ∈ T, y ∈ Em L 𝓛 d₀ (rk l i) j
  · obtain ⟨i, hi, hy⟩ := h
    have hyR := H.Em_sub _ _ hy
    obtain ⟨J, hJ, hyJ⟩ := H.cov y hyR
    have hm := (H.mem_Em hJ hyJ (rk l i) j).1 hy
    rw [sum_eq_single_of_mem i hi fun i' _ hne => Set.indicator_of_notMem
      (fun hh => hne (hd i' i _ ((H.mem_Em hJ hyJ (rk l i') j).1 hh) hm)) V, Set.indicator_of_mem hy, Set.indicator_of_mem hyR]
  · rw [sum_eq_zero fun i hi => Set.indicator_of_notMem (fun hh => h ⟨i, hi, hh⟩) V]
    exact zero_le

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 54–57): the assembly for normalized inputs

* `pos_enn` — designated disjointness and Hölder, in `[0, ∞]`;
* `structure SHyp` — the hypotheses of Lemma 7.2 for inputs normalized to `s_j = 1`;
* **`rect_hyp`** — the masked inputs of one rectangle satisfy the hypotheses of `block_bound`: the depth restriction `s < t`,
  the normalized masses, and the window bound of the regular slots;
* `rect_zero` — "if `s ≥ t`, one of the selected leaves cannot meet the summation interval";
* `form_split` — the form is at most the sum over the rectangles;
* the sums over the positions and the levels are in `Section07/Lemma7_2.lean`.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open VonNeumann (Admissible)
open scoped ENNReal Classical

noncomputable section

/-- **Designated disjointness and Hölder**, in `[0, ∞]`. -/
theorem pos_enn (T : Finset ℕ) (x y : ℕ → ℝ≥0∞) {p : ℝ} (hp : 2 < p) {X Y : ℝ≥0∞} (hx : ∑ i ∈ T, x i ≤ X)
    (hy : ∑ i ∈ T, y i ≤ Y) : ∑ i ∈ T, x i ^ (1 / p) * y i ^ (1 / p) ≤
      (T.card : ℝ≥0∞) ^ (1 - 2 / p) * (X ^ (1 / p) * Y ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : 1 < p / 2 := by linarith
  have hr := Real.HolderConjugate.conjExponent h1
  obtain ⟨r, hr'⟩ : ∃ r, r = (p / 2).conjExponent := ⟨_, rfl⟩
  rw [← hr'] at hr
  have e1 : 1 / r = 1 - 2 / p := by
    have h2 := hr.inv_add_inv_eq_one
    have h3 : (p / 2)⁻¹ = 2 / p := by rw [inv_div]
    rw [h3] at h2
    rw [one_div]
    linarith
  have e2 : 1 / (p / 2) = 2 / p := one_div_div _ _
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ≥0∞, u = fun (i : ℕ) => x i ^ (1 / 2 : ℝ) * y i ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have e3 : ∀ i, x i ^ (1 / p) * y i ^ (1 / p) = 1 * u i ^ (2 / p) := by
    intro i
    rw [hu, one_mul]
    show x i ^ (1 / p) * y i ^ (1 / p) = (x i ^ (1 / 2 : ℝ) * y i ^ (1 / 2 : ℝ)) ^ (2 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have e4 : 1 / 2 * (2 / p) = 1 / p := by ring
    rw [e4]
  have h2 : ∑ i ∈ T, 1 * u i ^ (2 / p) ≤ (∑ _i ∈ T, (1 : ℝ≥0∞) ^ r) ^ (1 / r) *
      (∑ i ∈ T, (u i ^ (2 / p)) ^ (p / 2)) ^ (1 / (p / 2)) :=
    ENNReal.inner_le_Lp_mul_Lq T (fun _ => 1) (fun i => u i ^ (2 / p)) hr.symm
  have e5 : ∀ i, (u i ^ (2 / p)) ^ (p / 2) = u i := by
    intro i
    rw [← ENNReal.rpow_mul]
    have e6 : 2 / p * (p / 2) = 1 := by
      have h := mul_inv_cancel₀ hp0.ne'
      rw [div_eq_mul_inv]
      linear_combination h
    rw [e6, ENNReal.rpow_one]
  simp only [e5, ENNReal.one_rpow, e1, e2] at h2
  rw [sum_const, nsmul_eq_mul, mul_one] at h2
  have h3 : ∑ i ∈ T, u i ≤ X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := by
    rw [hu]
    exact (cs_fin T x y).trans (mul_le_mul' (ENNReal.rpow_le_rpow hx half) (ENNReal.rpow_le_rpow hy half))
  calc ∑ i ∈ T, x i ^ (1 / p) * y i ^ (1 / p) = ∑ i ∈ T, 1 * u i ^ (2 / p) := sum_congr rfl fun i _ => e3 i
    _ ≤ (T.card : ℝ≥0∞) ^ (1 - 2 / p) * (∑ i ∈ T, u i) ^ (2 / p) := h2
    _ ≤ (T.card : ℝ≥0∞) ^ (1 - 2 / p) * (X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) ^ (2 / p) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow h3 (by positivity)) _
    _ = (T.card : ℝ≥0∞) ^ (1 - 2 / p) * (X ^ (1 / p) * Y ^ (1 / p)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have e4 : 1 / 2 * (2 / p) = 1 / p := by ring
        rw [e4]

/-! ### The hypotheses -/

/-- The hypotheses of Lemma 7.2 for normalized inputs which vanish outside the root. `V j` is `‖z_j(y)‖²`. -/
structure SHyp {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (L : GridLattice) (𝓛 S : Finset GridCell) (Rt : GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (d₀ : ℤ) (K N : ℕ) (c0 C0 : ℝ) (z : Ω → Fin 4 → ℝ → ℂ) (V : Fin 4 → ℝ → ℝ≥0∞) (C : ℝ≥0∞) :
    Prop where
  lf : Leaf L 𝓛 Rt d₀ K
  hw : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)
  hN : CellDepthRange S N
  hd : ∀ I ∈ S, d₀ ≤ I.1 ∧ I.1 < d₀ + K
  hsub : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Rt
  hlf : ∀ I ∈ S, ∀ J ∈ 𝓛, ∀ y, y ∈ cellInterval L I → y ∈ cellInterval L J → I.1 < J.1
  hz : ∀ σ j, Measurable (z σ j)
  hz0 : ∀ σ j, ∀ y ∉ cellInterval L Rt, z σ j y = 0
  hV : ∀ j, Measurable (V j)
  h2 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 ∂P ≤ (C * V j y) ^ 2
  h4 : ∀ j y, ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ 4 ∂P ≤ (C * V j y) ^ 4
  hf : ∀ σ j, ∫⁻ y, ‖z σ j y‖ₑ ^ 2 ≠ ⊤
  hm : ∀ J ∈ 𝓛, ∀ j, ∫⁻ y in cellInterval L J, V j y ≤ ENNReal.ofReal (L.scale J.1)

variable {Ω : Type} [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : GridLattice} {𝓛 S : Finset GridCell} {Rt : GridCell} {w : GridCell → ℝ → ℝ → ℂ} {d₀ : ℤ} {K N : ℕ} {c0 C0 β A : ℝ}
  {z : Ω → Fin 4 → ℝ → ℂ} {V : Fin 4 → ℝ → ℝ≥0∞} {C : ℝ≥0∞}

/-! ### One rectangle -/

theorem scale_mono (L : GridLattice) {d : ℤ} {J : GridCell} {t : ℕ} (h : d ≤ J.1) (ht : t ≤ dp d J) :
    L.scale J.1 ≤ L.scale (d + t) := by
  rw [← scale_dp L h, scale_rl]
  unfold rl
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht) (L.scale_pos d).le

/-- Functions on the torus vanish for indices far from the support. -/
theorem lft_out {δ x₀ x₁ : ℝ} (hδ : 0 < δ) {y : ℝ → ℂ} (hy : ∀ u ∉ Set.Ico x₀ x₁, y u = 0) (j : Fin 4) {k : ℤ}
    (hk : k ∉ Finset.Icc (⌊x₀ / δ⌋ - 9) (⌈x₁ / δ⌉ + 9)) (ω : Cir) : lft y δ j k ω = 0 := by
  unfold lft
  by_cases h : sl j < 2 → 16 * rep ω ∈ Set.Ico (0 : ℝ) 1
  · rw [if_pos h]
    refine hy _ fun hmem => hk ?_
    have r1 : -1 / 2 < rep ω := (rep_mem ω).1
    have r2 : rep ω ≤ -1 / 2 + 1 := (rep_mem ω).2
    have h1 : x₀ / δ ≤ k + 16 * rep ω := by
      rw [div_le_iff₀ hδ, mul_comm]
      exact hmem.1
    have h2 : (k : ℝ) + 16 * rep ω < x₁ / δ := by
      rw [lt_div_iff₀ hδ, mul_comm]
      exact hmem.2
    have h3 := Int.floor_le (x₀ / δ)
    have h4 := Int.le_ceil (x₁ / δ)
    rw [Finset.mem_Icc]
    constructor
    · have h5 : ((⌊x₀ / δ⌋ - 9 : ℤ) : ℝ) ≤ (k : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h5
    · have h5 : (k : ℝ) ≤ ((⌈x₁ / δ⌉ + 9 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h5
  · rw [if_neg h]

/-- The window bound of a slot whose leaves have depth at least `t`. -/
theorem win_reg (H : Leaf L 𝓛 Rt d₀ K) (hβ : 0 < β) {U : ℝ → ℝ≥0∞}
    (hU : ∀ J ∈ 𝓛, ∫⁻ y in cellInterval L J, U y ≤ ENNReal.ofReal (L.scale J.1)) {ρ : Rct} {j : Fin 4} {t : ℕ}
    (ht : ∀ x, ρ.msk j x → t ≤ x) (k : ℤ) :
    emass (β * L.scale (d₀ + t)) ((Em L 𝓛 d₀ ρ j).indicator U) k ≤ ENNReal.ofReal (1 + 1 / (8 * β)) := by
  have hr := L.scale_pos (d₀ + t)
  obtain ⟨r, hr'⟩ : ∃ r, r = L.scale (d₀ + t) := ⟨_, rfl⟩
  rw [← hr'] at hr ⊢
  have hδ : 0 < β * r := mul_pos hβ hr
  obtain ⟨T, hT⟩ : ∃ T, T = 𝓛.filter fun J => ρ.msk j (dp d₀ J) := ⟨_, rfl⟩
  have hTs : T ⊆ 𝓛 := by
    rw [hT]
    exact filter_subset _ _
  have h1 := window_mass (S := T) (a := cellLeft L) (ℓ := fun J => L.scale J.1) (z := U) (r := r)
    (H.dis.subset (coe_subset.2 hTs)) (fun J hJ => by
      rw [hT] at hJ
      obtain ⟨hJ1, hJ2⟩ := mem_filter.1 hJ
      rw [hr']
      exact scale_mono L (H.dep J hJ1).1 (ht _ hJ2))
    (fun J hJ => (hU J (hTs hJ)).trans (cell_vol L J).ge) (β * r * (k + -8)) (16 * (β * r))
  have e1 : ∫⁻ y in win (β * r) (-8) 16 k, (Em L 𝓛 d₀ ρ j).indicator U y ≤ ENNReal.ofReal (16 * (β * r) + 2 * r) := by
    have e2 : ∫⁻ y in win (β * r) (-8) 16 k, (Em L 𝓛 d₀ ρ j).indicator U y =
        ∫⁻ y in win (β * r) (-8) 16 k ∩ Em L 𝓛 d₀ ρ j, U y := by
      rw [lintegral_indicator (Em_meas ρ j), Measure.restrict_restrict (Em_meas ρ j), Set.inter_comm]
    have e3 : win (β * r) (-8) 16 k = Set.Ico (β * r * (k + -8)) (β * r * (k + -8) + 16 * (β * r)) := by
      unfold win
      congr 1
      push_cast
      ring
    rw [e2, e3]
    unfold Em
    rw [← hT]
    exact h1
  unfold emass
  refine (mul_le_mul_right e1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (by linarith))]
  congr 1
  have h2 : 16 * (β * r) ≠ 0 := (by linarith : 0 < 16 * (β * r)).ne'
  have h3 : 8 * β ≠ 0 := (by linarith : 0 < 8 * β).ne'
  rw [inv_mul_eq_div, div_eq_iff h2, add_mul, one_mul]
  congr 1
  have h4 : 1 / (8 * β) * (16 * (β * r)) = (1 / (8 * β) * (8 * β)) * (2 * r) := by ring
  rw [h4, one_div_mul_cancel h3, one_mul]

/-- **The masked inputs of one rectangle.** -/
theorem rect_hyp (H : SHyp P L 𝓛 S Rt w d₀ K N c0 C0 z V C) (hβ : 0 < β) {l : Lev} {a b : Fin 4} {ho : Option (Fin 4)}
    (hab : a ≠ b) (hho : ho = none ∨ ho = some a) (hreg : ∀ i x j, ho ≠ some j → (rk l i).msk j x → st l i ≤ x) (i : ℕ) :
    BHyp P L (S.filter fun I => dp d₀ I < st l i) w d₀ (st l i) N c0 C0 (β * L.scale (d₀ + st l i))
      (fun σ j => (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j)) (fun j => (Em L 𝓛 d₀ (rk l i) j).indicator (V j)) C
      (ENNReal.ofReal (1 + 1 / (8 * β))) ho a b := by
  have hδ : 0 < β * L.scale (d₀ + st l i) := mul_pos hβ (L.scale_pos _)
  have ind : ∀ (j : Fin 4) (y : ℝ) (σ : Ω), y ∉ Em L 𝓛 d₀ (rk l i) j →
      ‖(Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) y‖ₑ ^ 2 = 0 := by
    intro j y σ hy
    rw [Set.indicator_of_notMem hy, enorm_zero, zero_pow two_ne_zero]
  have mom : ∀ (j : Fin 4) (y : ℝ) (n : ℕ), n ≠ 0 → ∫⁻ σ, (‖z σ j y‖ₑ ^ 2) ^ n ∂P ≤ (C * V j y) ^ n →
      ∫⁻ σ, (‖(Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) y‖ₑ ^ 2) ^ n ∂P ≤
        (C * (Em L 𝓛 d₀ (rk l i) j).indicator (V j) y) ^ n := by
    intro j y n hn h
    by_cases hy : y ∈ Em L 𝓛 d₀ (rk l i) j
    · simp only [Set.indicator_of_mem hy]
      exact h
    · simp only [ind j y _ hy, zero_pow hn, lintegral_zero]
      exact zero_le
  refine ⟨fun I hI => H.hw I (mem_filter.1 hI).1, ?_, fun I hI => ?_, fun σ j => (H.hz σ j).indicator (Em_meas _ j),
    fun j => (H.hV j).indicator (Em_meas _ j), fun j y => mom j y 2 two_ne_zero (H.h2 j y),
    fun j y => mom j y 4 four_ne_zero (H.h4 j y), fun σ j => ?_, ?_, fun I hI j => ?_, fun j hj k => ?_, hho, hab⟩
  · obtain ⟨n, hn⟩ := H.hN
    exact ⟨n, fun I hI => hn I (mem_filter.1 hI).1⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hI
    have h3 := (H.hd I h1).1
    unfold dp at h2
    exact ⟨h3, by omega⟩
  · refine ((lintegral_mono fun y => ?_).trans_lt (H.hf σ j).lt_top).ne
    show ‖(Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) y‖ₑ ^ 2 ≤ ‖z σ j y‖ₑ ^ 2
    by_cases hy : y ∈ Em L 𝓛 d₀ (rk l i) j
    · rw [Set.indicator_of_mem hy]
    · rw [ind j y σ hy]
      exact zero_le
  · refine ⟨_, fun σ j k hk ω => lft_out (x₀ := cellLeft L Rt) (x₁ := cellLeft L Rt + L.scale Rt.1) hδ (fun u hu => ?_) j hk ω⟩
    exact Set.indicator_of_notMem (fun h => hu (H.lf.Em_sub _ _ h)) _
  · obtain ⟨hI1, -⟩ := mem_filter.1 hI
    obtain ⟨T, hT⟩ : ∃ T, T = 𝓛.filter fun J => cellInterval L J ⊆ cellInterval L I := ⟨_, rfl⟩
    have hTs : T ⊆ 𝓛 := by
      rw [hT]
      exact filter_subset _ _
    have h1 := H.lf.sel_mass (V := V j) (fun J hJ => H.hm J hJ j) hTs (B := cellInterval L I) fun J hJ => by
      rw [hT] at hJ
      exact (mem_filter.1 hJ).2
    rw [cell_vol] at h1
    rw [lintegral_indicator (Em_meas _ j), Measure.restrict_restrict (Em_meas _ j)]
    refine (lintegral_mono_set ?_).trans h1
    rintro y ⟨hy, hyI⟩
    obtain ⟨J, hJ, hyJ⟩ := H.lf.cov y (H.hsub I hI1 hyI)
    refine Set.mem_iUnion₂.2 ⟨J, ?_, hyJ⟩
    rw [hT]
    refine mem_filter.2 ⟨hJ, ?_⟩
    exact Native.cell_subset_of_overlap L J I (H.hlf I hI1 J hJ y hyI hyJ).le ⟨y, hyJ, hyI⟩
  · exact win_reg H.lf hβ (fun J hJ => H.hm J hJ j) (fun x hx => hreg i x j hj hx) k

/-- **The deep summation intervals do not contribute.** -/
theorem rect_zero (H : SHyp P L 𝓛 S Rt w d₀ K N c0 C0 z V C) (hc0 : 0 < c0) {l : Lev} {a : Fin 4}
    (ha : ∀ i x, (rk l i).msk a x → x ≤ st l i) {i : ℕ} {I : GridCell} (hI : I ∈ S) (hn : ¬dp d₀ I < st l i) (σ : Ω) :
    ∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p) = 0 := by
  have h0 : ∀ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p) = 0 := by
    intro p
    by_cases hw : w I p.1 p.2 = 0
    · rw [hw, zero_mul]
    · have hyI : yj a p ∈ cellInterval L I := by
        have h1 : cellLeft L I + c0 * L.scale I.1 ≤ yj a p ∧ yj a p ≤ cellLeft L I + L.scale I.1 - c0 * L.scale I.1 :=
          marg_of (H.hw I hI) p.1 p.2 hw a
        have h2 : 0 < c0 * L.scale I.1 := mul_pos hc0 (L.scale_pos _)
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hz : (Em L 𝓛 d₀ (rk l i) a).indicator (z σ a) (yj a p) = 0 := by
        refine Set.indicator_of_notMem (fun h => hn ?_) _
        obtain ⟨J, hJ, hyJ⟩ := H.lf.cov _ (H.hsub I hI hyI)
        have h3 := ha i _ ((H.lf.mem_Em hJ hyJ (rk l i) a).1 h)
        have h4 := H.hlf I hI J hJ _ hyI hyJ
        have h5 := (H.hd I hI).1
        unfold dp at h3 ⊢
        omega
      rw [prod_eq_zero (mem_univ a) hz, mul_zero]
  rw [integral_congr_ae (ae_of_all _ h0), integral_zero]

/-- **The form is at most the sum over the rectangles.** -/
theorem form_split (H : SHyp P L 𝓛 S Rt w d₀ K N c0 C0 z V C) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) {I : GridCell} (hI : I ∈ S)
    (σ : Ω) : ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, z σ j (yj j p)‖ₑ ≤ ∑ l ∈ Levs K, ∑ i ∈ Pos K l,
      ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p)‖ₑ := by
  have hw' := admissible_of_gridCell hc0 hC0 (H.hw I hI)
  have hint : ∀ l i, Integrable fun p : ℝ × ℝ =>
      w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p) := by
    intro l i
    refine (prog_integrable (z := fun j => (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j))
      (fun j => (H.hz σ j).indicator (Em_meas _ j)) fun j => ?_).bdd_mul hw'.smooth.continuous.aestronglyMeasurable
        (ae_of_all _ hw'.b0)
    refine ((lintegral_mono fun y => ?_).trans_lt (H.hf σ j).lt_top).ne
    show ‖(Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) y‖ₑ ^ 2 ≤ ‖z σ j y‖ₑ ^ 2
    by_cases hy : y ∈ Em L 𝓛 d₀ (rk l i) j
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, enorm_zero, zero_pow two_ne_zero]
      exact zero_le
  have hpt : ∀ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, z σ j (yj j p) = ∑ l ∈ Levs K, ∑ i ∈ Pos K l,
      w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p) := by
    intro p
    simp only [← mul_sum]
    by_cases hw : w I p.1 p.2 = 0
    · rw [hw, zero_mul, zero_mul]
    · congr 1
      refine (H.lf.mask_sum (z σ) (y := fun j => yj j p) fun j => H.hsub I hI ?_).symm
      have h1 : cellLeft L I + c0 * L.scale I.1 ≤ yj j p ∧ yj j p ≤ cellLeft L I + L.scale I.1 - c0 * L.scale I.1 :=
        marg_of (H.hw I hI) p.1 p.2 hw j
      have h2 : 0 < c0 * L.scale I.1 := mul_pos hc0 (L.scale_pos _)
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => hint l i]
  refine (enorm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [integral_finsetSum _ fun i _ => hint l i]
  exact enorm_sum_le _ _

end

end TrilinearHilbert.Manuscript.ShortBlock

/-!
# Lemma 7.2 (pp. 53–57): the short-block comparison

For `2 < q < 3`, a finite dyadic tree piece with root `R` whose summation intervals lie in at most `K` consecutive depths, and
random scalar inputs `z_j^σ` with moments controlled by deterministic inputs `z_j` with `‖z_j‖_{2,L} ≤ s_j` on every leaf `L`,

  `E ∑_I |I| |H_I(z^σ)| ≤ C (1 + C_N(q)) (1 + log(K+2)) (K+2)^{11(q-2)} |R| ∏ s_j`.

* `consts` — the constants: Lemma 7.1 at the exponents used;
* **`level_bound`** — one length level, summed over its positions;
* **`short_one`** — normalized inputs;
* `structure Short` — the hypotheses of the lemma in the notation of the manuscript;
* **`lemma_7_2`** — Lemma 7.2.

On the statement:
* the absolute values are inside the sum over `I`, which is stronger than (16): arbitrary measurable signs `|ε_I(σ)| ≤ 1` and any
  subcollection of the internal intervals are covered;
* the deterministic inputs enter only through their norms `n_j(y) = ‖z_j(y)‖`;
* the moments used are the fourth and the eighth one;
* `σ` ranges over a countable probability space on which every set is measurable (in the applications, finitely many signs);
* `WeightedMaximalBound` and `RubioDeFranciaExtrapolation` are the two theorems cited in the proof of Lemma 7.1.
-/

namespace TrilinearHilbert.Manuscript.ShortBlock

open Finset MeasureTheory
open VonNeumann (Admissible)
open scoped ENNReal NNReal Classical

noncomputable section

/-! ### Constants -/

theorem maxIn_mono {q p h : ℝ} {C C' : ℝ≥0∞} (hC : C ≤ C') (H : MaxIn q p h C) : MaxIn q p h C' :=
  fun Θ _ τ _ F hF => (H Θ τ F hF).trans (mul_le_mul_left hC _)

theorem kr_ne {C R : ℝ≥0∞} (hC : C ≠ ⊤) (hR : R ≠ ⊤) {p : ℝ} (hp : 2 ≤ p) : kr C R p ≠ ⊤ := by
  unfold kr
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ?_) (ENNReal.rpow_ne_top_of_nonneg (by linarith) hR)
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC)

/-- **The constants**, from Lemma 7.1 at the pairs of exponents `(p_*, 4)`, `(p_o, 4)` and `(p_*, p_*)`. -/
theorem consts (hscalar : WeightedMaximalBound) (hextrap : RubioDeFranciaExtrapolation) {q : ℝ} (hq : 2 < q)
    (hq3 : q < 3) {C R : ℝ≥0∞} (hC : C ≠ ⊤) (hR : R ≠ ⊤) :
    ∃ Cm κ : ℝ≥0∞, Cm ≠ ⊤ ∧ κ ≠ ⊤ ∧ 1 ≤ κ ∧ C ≤ κ ∧ kr C R (2 + 2 * (q - 2)) ≤ κ ∧
      kr C R (2 * (2 + 2 * (q - 2)) / ((2 + 2 * (q - 2)) - 2)) ≤ κ ∧ MaxIn q (2 + 2 * (q - 2)) 4 Cm ∧
      MaxIn q (2 * (2 + 2 * (q - 2)) / ((2 + 2 * (q - 2)) - 2)) 4 Cm ∧ MaxIn q (2 + 2 * (q - 2)) (2 + 2 * (q - 2)) Cm := by
  have hq0 : 0 < q := by linarith
  have h4 : q < 4 := by linarith
  have h1 := (exp_star hq).1
  have h2 := exp_other hq hq3
  obtain ⟨c1, t1, m1⟩ := max_mixed hscalar hextrap hq0 h1 h4 h4
  obtain ⟨c2, t2, m2⟩ := max_mixed hscalar hextrap hq0 h2 h4 h4
  obtain ⟨c3, t3, m3⟩ := max_mixed hscalar hextrap hq0 h1 h4 h1
  have k1 := kr_ne hC hR (exp_star hq).2.le
  have k2 := kr_ne hC hR (hq.trans h2).le
  refine ⟨c1 + c2 + c3, 1 + C + kr C R (2 + 2 * (q - 2)) + kr C R (2 * (2 + 2 * (q - 2)) / ((2 + 2 * (q - 2)) - 2)),
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t1, t2⟩, t3⟩,
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩, k1⟩, k2⟩, ?_, ?_, ?_, ?_,
    maxIn_mono ?_ m1, maxIn_mono ?_ m2, maxIn_mono ?_ m3⟩
  · exact (le_self_add.trans le_self_add).trans le_self_add
  · exact (le_add_self.trans le_self_add).trans le_self_add
  · exact le_add_self.trans le_self_add
  · exact le_add_self
  · exact le_self_add.trans le_self_add
  · exact le_add_self.trans le_self_add
  · exact le_add_self

/-- The power of `K + 2` in the statement. -/
def pwr (q : ℝ) (K : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2)))

theorem one_le_pwr {q : ℝ} (hq : 2 < q) (K : ℕ) : 1 ≤ pwr q K := by
  unfold pwr
  rw [← ENNReal.ofReal_one]
  have h : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith) (by linarith))

/-- **The clipping height and the number of positions.** -/
theorem clip_pos {q : ℝ} (hq : 2 < q) (K : ℕ) {n : ℕ} (hn : n ≤ K + 1) :
    ENNReal.ofReal ((((K : ℝ) + 2) ^ 10) ^ ((2 + 2 * (q - 2)) - 2)) ^ (1 / (2 + 2 * (q - 2))) *
      (n : ℝ≥0∞) ^ (1 - 2 / (2 + 2 * (q - 2))) ≤ pwr q K := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hK2 : (0 : ℝ) < (K : ℝ) + 2 := by linarith
  have hA : (0 : ℝ) ≤ ((K : ℝ) + 2) ^ 10 := (pow_pos hK2 10).le
  have hp : (0 : ℝ) < 2 + 2 * (q - 2) := by linarith
  have e := exp_gap hq
  have hg : 0 ≤ (q - 2) / (q - 1) := div_nonneg (by linarith) (by linarith)
  have e1 : ((2 + 2 * (q - 2)) - 2) * (1 / (2 + 2 * (q - 2))) = (q - 2) / (q - 1) := by
    rw [← e, sub_mul, mul_one_div_cancel hp.ne']
    ring
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA _) (one_div_pos.2 hp).le, ← Real.rpow_mul hA, e1, e]
  have h1 : (n : ℝ≥0∞) ^ ((q - 2) / (q - 1)) ≤ ENNReal.ofReal (((K : ℝ) + 2) ^ ((q - 2) / (q - 1))) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hK2.le hg]
    refine ENNReal.rpow_le_rpow ?_ hg
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (n : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_le.2 hn
    push_cast at h2
    linarith
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
  exact ENNReal.ofReal_le_ofReal (power_K hq hK)

/-- `ρ^{1/p} ρ^{1/p} ρ^{2/p_o} = ρ`. -/
theorem rho_pow {ρ : ℝ≥0∞} {ps po : ℝ} (hps : 0 < ps) (hpo : 0 < po) (hsum : 2 * (1 / ps) + 2 * (1 / po) = 1) :
    ρ ^ (1 / ps) * ρ ^ (1 / ps) * ρ ^ (2 / po) = ρ := by
  have h1 : 0 ≤ 1 / ps := (one_div_pos.2 hps).le
  have h2 : 0 ≤ 2 / po := by positivity
  rw [← ENNReal.rpow_add_of_nonneg _ _ h1 h1, ← ENNReal.rpow_add_of_nonneg _ _ (add_nonneg h1 h1) h2]
  have e : 1 / ps + 1 / ps + 2 / po = 1 := by
    have h3 : 2 / po = 2 * (1 / po) := by ring
    rw [h3]
    linarith
  rw [e, ENNReal.rpow_one]

/-! ### One length level -/

variable {Ω : Type} [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : GridLattice} {𝓛 S : Finset GridCell} {Rt : GridCell} {w : GridCell → ℝ → ℝ → ℂ} {d₀ : ℤ} {K N : ℕ} {c0 C0 q : ℝ}
  {z : Ω → Fin 4 → ℝ → ℂ} {V : Fin 4 → ℝ → ℝ≥0∞} {C Cm κ : ℝ≥0∞}

/-- The constant `R` of the window bound. -/
def Rc (c0 : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 + 1 / (8 * (c0 / 13)))

/-- The constant of one level. -/
def lvc (c0 C0 : ℝ) (C Cm κ : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (256 / ar (1 / 20)) * (Cm * κ) ^ 4 +
    (1 + ENNReal.ofReal (256 / ar (1 / 20))) * (ENNReal.ofReal (6 * kernelBound C0 * (c0 / 13)) * (C ^ 2 * 1)) +
    ENNReal.ofReal (256 * kernelBound C0) * (C * (2 * C + 4 * C ^ 2 * Rc c0) * 1)

theorem lvc_ne {c0 C0 : ℝ} (hC : C ≠ ⊤) (hCm : Cm ≠ ⊤) (hκ : κ ≠ ⊤) : lvc c0 C0 C Cm κ ≠ ⊤ := by
  have t : ∀ x : ℝ, ENNReal.ofReal x ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hR : Rc c0 ≠ ⊤ := t _
  unfold lvc
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩
  · exact ENNReal.mul_ne_top (t _) (ENNReal.pow_ne_top (ENNReal.mul_ne_top hCm hκ))
  · exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, t _⟩)
      (ENNReal.mul_ne_top (t _) (ENNReal.mul_ne_top (ENNReal.pow_ne_top hC) ENNReal.one_ne_top))
  · refine ENNReal.mul_ne_top (t _) (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ?_) ENNReal.one_ne_top)
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hC, ?_⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC)) hR

/-- **One length level, summed over its positions.** -/
theorem level_bound (H : SHyp P L 𝓛 S Rt w d₀ K N c0 C0 z V C) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 < q) (hq3 : q < 3)
    (hκ : 1 ≤ κ) (k3 : C ≤ κ) (k1 : kr C (Rc c0) (2 + 2 * (q - 2)) ≤ κ)
    (k2 : kr C (Rc c0) (2 * (2 + 2 * (q - 2)) / ((2 + 2 * (q - 2)) - 2)) ≤ κ) (m1 : MaxIn q (2 + 2 * (q - 2)) 4 Cm)
    (m2 : MaxIn q (2 * (2 + 2 * (q - 2)) / ((2 + 2 * (q - 2)) - 2)) 4 Cm) (m3 : MaxIn q (2 + 2 * (q - 2)) (2 + 2 * (q - 2)) Cm)
    {l : Lev} (hl : LV l) :
    ∑ i ∈ Pos K l, ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ *
        ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p)‖ₑ) ∂P ≤
      lvc c0 C0 C Cm κ * ((1 + localFormConstant c0 C0 q N) * (pwr q K * ENNReal.ofReal (L.scale Rt.1))) := by
  obtain ⟨a, b, ho, hab, hho, ha, hb, ha', hreg⟩ := des hl
  obtain ⟨ps, hps⟩ : ∃ ps, ps = 2 + 2 * (q - 2) := ⟨_, rfl⟩
  obtain ⟨po, hpo⟩ : ∃ po, po = 2 * ps / (ps - 2) := ⟨_, rfl⟩
  have hps2 : 2 < ps := by
    rw [hps]
    linarith
  have hpo2 : 2 < po := by
    rw [hpo, hps]
    exact hq.trans (exp_other hq hq3)
  have hsum : 2 * (1 / ps) + 2 * (1 / po) = 1 := by
    rw [hpo, hps]
    exact exp_sum hq
  rw [← hps] at k1 k2 m1 m2 m3
  rw [← hpo] at k2 m2
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((K : ℝ) + 2) ^ 10 := ⟨_, rfl⟩
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hKA : (K : ℝ) + 2 ≤ A := by
    rw [hA]
    exact le_self_pow₀ (by linarith) (by norm_num)
  have hA1 : 1 ≤ A := by linarith
  have hβ : 0 < c0 / 13 := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Fin 4 → ℝ≥0∞, M = fun (i : ℕ) j => ∫⁻ y, (Em L 𝓛 d₀ (rk l i) j).indicator (V j) y := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ENNReal.ofReal (L.scale Rt.1) := ⟨_, rfl⟩
  have hMρ : ∀ i j, M i j ≤ ρ := by
    intro i j
    rw [hM, hρ]
    exact H.lf.Em_mass (fun J hJ => H.hm J hJ j) _ _
  have hMa : ∑ i ∈ Pos K l, M i a ≤ ρ := by
    rw [hM, hρ]
    exact H.lf.pos_mass (H.hV a) (fun J hJ => H.hm J hJ a) ha _
  have hMb : ∑ i ∈ Pos K l, M i b ≤ ρ := by
    rw [hM, hρ]
    exact H.lf.pos_mass (H.hV b) (fun J hJ => H.hm J hJ b) hb _
  obtain ⟨T, hT⟩ : ∃ T, T = ENNReal.ofReal (256 / ar (1 / 20)) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 1 + localFormConstant c0 C0 q N := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = ENNReal.ofReal (A ^ (ps - 2)) ^ (1 / ps) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ENNReal.ofReal (6 * kernelBound C0 * (c0 / 13)) * (C ^ 2 * 1) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = C * (2 * C + 4 * C ^ 2 * Rc c0) * 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ENNReal.ofReal (256 * kernelBound C0) := ⟨_, rfl⟩
  -- one position
  have hpos : ∀ i ∈ Pos K l, ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ *
      ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p)‖ₑ) ∂P ≤
        T * (n * ((Cm * κ) ^ 4 * (α * (M i a ^ (1 / ps) * M i b ^ (1 / ps) * ρ ^ (2 / po))))) +
        (1 + T) * (E * (M i a ^ (1 / 2 : ℝ) * M i b ^ (1 / 2 : ℝ))) + G * ENNReal.ofReal A⁻¹ * F * ((K : ℝ≥0∞) * M i a) := by
    intro i hi
    have hst : st l i ≤ K := (mem_filter.1 hi).2
    have h1 := block_bound (c := 1 / 20) (A := A) (ps := ps) (po := po) (q := q) (Cm := Cm) (κ := κ) (ρ := ρ)
      (rect_hyp H hβ hab hho hreg i) hc0 hC0 hβ (by linarith) hA1 (by norm_num) le_rfl hq.le hps2.le hpo2.le hsum hκ k1 k2 k3
      m1 m2 m3 fun j => by
        have h2 := hMρ i j
        rw [hM] at h2
        exact h2
    have h3 : ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ *
        ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p)‖ₑ) ∂P =
          ∑ I ∈ S.filter fun I => dp d₀ I < st l i, ENNReal.ofReal (L.scale I.1)⁻¹ *
            ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p)‖ₑ) ∂P := by
      refine (sum_subset (filter_subset _ S) fun I hI hI' => ?_).symm
      have h4 : ¬dp d₀ I < st l i := fun h => hI' (mem_filter.2 ⟨hI, h⟩)
      have h5 : ∀ σ, ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p)‖ₑ = 0 := by
        intro σ
        rw [rect_zero H hc0 ha' hI h4 σ, enorm_zero]
      rw [lintegral_congr h5, lintegral_zero, mul_zero]
    rw [h3]
    refine h1.trans ?_
    have e1 : ∫⁻ y, (Em L 𝓛 d₀ (rk l i) a).indicator (V a) y = M i a := by rw [hM]
    have e2 : ∫⁻ y, (Em L 𝓛 d₀ (rk l i) b).indicator (V b) y = M i b := by rw [hM]
    have e3 : ENNReal.ofReal (1 + 1 / (8 * (c0 / 13))) = Rc c0 := rfl
    beta_reduce
    rw [e1, e2, e3, ← hT, ← hn, ← hα, ← hE, ← hF, ← hG]
    refine add_le_add le_rfl (mul_le_mul_right (mul_le_mul_left ?_ _) _)
    exact Nat.cast_le.2 (by omega)
  refine (sum_le_sum hpos).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  -- the main term
  have s1 : ∑ i ∈ Pos K l, T * (n * ((Cm * κ) ^ 4 * (α * (M i a ^ (1 / ps) * M i b ^ (1 / ps) * ρ ^ (2 / po))))) ≤
      T * (Cm * κ) ^ 4 * (n * (pwr q K * ρ)) := by
    have h1 := pos_enn (Pos K l) (fun i => M i a) (fun i => M i b) hps2 hMa hMb
    have h2 : α * ((Pos K l).card : ℝ≥0∞) ^ (1 - 2 / ps) ≤ pwr q K := by
      rw [hα, hA, hps]
      exact clip_pos hq K (Pos_card K l)
    have h3 := rho_pow (ρ := ρ) (by linarith : 0 < ps) (by linarith : 0 < po) hsum
    calc ∑ i ∈ Pos K l, T * (n * ((Cm * κ) ^ 4 * (α * (M i a ^ (1 / ps) * M i b ^ (1 / ps) * ρ ^ (2 / po)))))
        = ∑ i ∈ Pos K l, (T * (Cm * κ) ^ 4 * n * α * ρ ^ (2 / po)) * (M i a ^ (1 / ps) * M i b ^ (1 / ps)) :=
          sum_congr rfl fun i _ => by ring
      _ = (T * (Cm * κ) ^ 4 * n * α * ρ ^ (2 / po)) * ∑ i ∈ Pos K l, M i a ^ (1 / ps) * M i b ^ (1 / ps) :=
          (mul_sum _ _ _).symm
      _ ≤ (T * (Cm * κ) ^ 4 * n * α * ρ ^ (2 / po)) *
            (((Pos K l).card : ℝ≥0∞) ^ (1 - 2 / ps) * (ρ ^ (1 / ps) * ρ ^ (1 / ps))) := mul_le_mul_right h1 _
      _ = T * (Cm * κ) ^ 4 * (n * ((α * ((Pos K l).card : ℝ≥0∞) ^ (1 - 2 / ps)) *
            (ρ ^ (1 / ps) * ρ ^ (1 / ps) * ρ ^ (2 / po)))) := by ring
      _ ≤ T * (Cm * κ) ^ 4 * (n * (pwr q K * ρ)) := by
          rw [h3]
          exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_left h2 _) _) _
  have hone : ρ ≤ n * (pwr q K * ρ) := by
    have h1 : 1 ≤ n := by
      rw [hn]
      exact le_self_add
    calc ρ = 1 * (1 * ρ) := by rw [one_mul, one_mul]
      _ ≤ n * (pwr q K * ρ) := mul_le_mul' h1 (mul_le_mul_left (one_le_pwr hq K) _)
  have hρρ : ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) = ρ := by rw [← sq, half_sq]
  -- the replacement errors
  have s2 : ∑ i ∈ Pos K l, (1 + T) * (E * (M i a ^ (1 / 2 : ℝ) * M i b ^ (1 / 2 : ℝ))) ≤
      (1 + T) * E * (n * (pwr q K * ρ)) := by
    have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 := (cs_fin (Pos K l) (fun i => M i a) fun i => M i b).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hMa half) (ENNReal.rpow_le_rpow hMb half))
    rw [hρρ] at h1
    calc ∑ i ∈ Pos K l, (1 + T) * (E * (M i a ^ (1 / 2 : ℝ) * M i b ^ (1 / 2 : ℝ)))
        = ∑ i ∈ Pos K l, (1 + T) * E * (M i a ^ (1 / 2 : ℝ) * M i b ^ (1 / 2 : ℝ)) :=
          sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      _ = (1 + T) * E * ∑ i ∈ Pos K l, M i a ^ (1 / 2 : ℝ) * M i b ^ (1 / 2 : ℝ) := (mul_sum _ _ _).symm
      _ ≤ (1 + T) * E * (n * (pwr q K * ρ)) := mul_le_mul_right (h1.trans hone) _
  -- the clipping errors
  have hAK : ENNReal.ofReal A⁻¹ * (K : ℝ≥0∞) ≤ 1 := by
    have hA0 : 0 < A := by linarith
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 hA0.le), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div]
    exact (div_le_one hA0).2 (by linarith)
  have s3 : ∑ i ∈ Pos K l, G * ENNReal.ofReal A⁻¹ * F * ((K : ℝ≥0∞) * M i a) ≤ G * F * (n * (pwr q K * ρ)) := by
    calc ∑ i ∈ Pos K l, G * ENNReal.ofReal A⁻¹ * F * ((K : ℝ≥0∞) * M i a)
        = ∑ i ∈ Pos K l, G * F * (ENNReal.ofReal A⁻¹ * (K : ℝ≥0∞)) * M i a := sum_congr rfl fun i _ => by ring
      _ = G * F * (ENNReal.ofReal A⁻¹ * (K : ℝ≥0∞)) * ∑ i ∈ Pos K l, M i a := (mul_sum _ _ _).symm
      _ ≤ G * F * 1 * (n * (pwr q K * ρ)) := mul_le_mul' (mul_le_mul_right hAK _) (hMa.trans hone)
      _ = G * F * (n * (pwr q K * ρ)) := by rw [mul_one]
  refine (add_le_add (add_le_add s1 s2) s3).trans (le_of_eq ?_)
  unfold lvc
  rw [← hT, ← hE, ← hF, ← hG, ← hn, ← hρ]
  ring

/-! ### All levels -/

theorem levs_log (K : ℕ) : ((Levs K).card : ℝ≥0∞) ≤ ENNReal.ofReal (128 * (1 + Real.log ((K : ℝ) + 2))) := by
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ((Levs K).card : ℝ) ≤ ((16 + 64 * eN K : ℕ) : ℝ) := Nat.cast_le.2 (Levs_card K)
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h2 : (Nat.log 2 (K + 1) : ℝ) ≤ 2 * Real.log ((K : ℝ) + 2) := by
    have h3 : (2 : ℕ) ^ Nat.log 2 (K + 1) ≤ K + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero K)
    have h4 : (2 : ℝ) ^ Nat.log 2 (K + 1) ≤ (K : ℝ) + 2 := by
      have h5 : ((2 ^ Nat.log 2 (K + 1) : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_le.2 h3
      push_cast at h5
      linarith
    have h6 := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at h6
    have h7 := Real.log_two_gt_d9
    have h8 : (0 : ℝ) ≤ (Nat.log 2 (K + 1) : ℝ) := Nat.cast_nonneg _
    have h9 : (Nat.log 2 (K + 1) : ℝ) * (1 / 2) ≤ (Nat.log 2 (K + 1) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) h8
    linarith
  unfold eN at h1
  push_cast at h1
  linarith

/-- **The bound for normalized inputs.** -/
theorem short_one (H : SHyp P L 𝓛 S Rt w d₀ K N c0 C0 z V C) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 < q) (hq3 : q < 3)
    (hκ : 1 ≤ κ) (k3 : C ≤ κ) (k1 : kr C (Rc c0) (2 + 2 * (q - 2)) ≤ κ)
    (k2 : kr C (Rc c0) (2 * (2 + 2 * (q - 2)) / ((2 + 2 * (q - 2)) - 2)) ≤ κ) (m1 : MaxIn q (2 + 2 * (q - 2)) 4 Cm)
    (m2 : MaxIn q (2 * (2 + 2 * (q - 2)) / ((2 + 2 * (q - 2)) - 2)) 4 Cm)
    (m3 : MaxIn q (2 + 2 * (q - 2)) (2 + 2 * (q - 2)) Cm) :
    ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ * ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, z σ j (yj j p)‖ₑ) ∂P ≤
      ENNReal.ofReal (128 * (1 + Real.log ((K : ℝ) + 2))) *
        (lvc c0 C0 C Cm κ * ((1 + localFormConstant c0 C0 q N) * (pwr q K * ENNReal.ofReal (L.scale Rt.1)))) := by
  obtain ⟨X, hX⟩ : ∃ X : GridCell → Lev → ℕ → ℝ≥0∞, X = fun I l i => ENNReal.ofReal (L.scale I.1)⁻¹ *
    ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p)‖ₑ) ∂P := ⟨_, rfl⟩
  have h1 : ∀ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ *
      ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, z σ j (yj j p)‖ₑ) ∂P ≤ ∑ l ∈ Levs K, ∑ i ∈ Pos K l, X I l i := by
    intro I hI
    have h2 := lintegral_mono (μ := P) fun σ => form_split H hc0 hC0 hI σ
    rw [lintegral_finsetSum _ fun l _ => Measurable.of_discrete] at h2
    have h3 : ∀ l ∈ Levs K, ∫⁻ σ, (∑ i ∈ Pos K l,
        ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p)‖ₑ) ∂P =
          ∑ i ∈ Pos K l, ∫⁻ σ,
            ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, (Em L 𝓛 d₀ (rk l i) j).indicator (z σ j) (yj j p)‖ₑ ∂P :=
      fun l _ => lintegral_finsetSum _ fun i _ => Measurable.of_discrete
    rw [sum_congr rfl h3] at h2
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum, hX]
  have h4 : ∑ I ∈ S, ∑ l ∈ Levs K, ∑ i ∈ Pos K l, X I l i = ∑ l ∈ Levs K, ∑ i ∈ Pos K l, ∑ I ∈ S, X I l i := by
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_comm
  refine (sum_le_sum h1).trans ?_
  rw [h4]
  have h5 : ∀ l ∈ Levs K, ∑ i ∈ Pos K l, ∑ I ∈ S, X I l i ≤
      lvc c0 C0 C Cm κ * ((1 + localFormConstant c0 C0 q N) * (pwr q K * ENNReal.ofReal (L.scale Rt.1))) := by
    intro l hl
    rw [hX]
    exact level_bound H hc0 hC0 hq hq3 hκ k3 k1 k2 m1 m2 m3 (Levs_LV hl)
  refine (sum_le_sum h5).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (levs_log K) _

/-! ### Lemma 7.2 -/

/-- **The hypotheses of Lemma 7.2.** `𝓛` are the leaves, `S` the internal summation intervals (any subcollection), `n j` is the
norm of the deterministic input, `s j` its size. -/
structure Short {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (L : GridLattice) (𝓛 S : Finset GridCell) (Rt : GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (d₀ : ℤ) (K N : ℕ) (c0 C0 : ℝ) (z : Ω → Fin 4 → ℝ → ℂ) (n : Fin 4 → ℝ → ℝ≥0∞) (s : Fin 4 → ℝ≥0)
    (M : ℝ≥0∞) : Prop where
  /-- the leaves partition the root and lie in the block of depths or one depth below it -/
  leaf : Leaf L 𝓛 Rt d₀ K
  /-- the summation intervals lie in `K` consecutive depths … -/
  depth : ∀ I ∈ S, d₀ ≤ I.1 ∧ I.1 < d₀ + K
  /-- … and in the original range of at most `N` depths -/
  range : CellDepthRange S N
  sub : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Rt
  /-- the leaf containing a point of a summation interval is a strict descendant of it -/
  desc : ∀ I ∈ S, ∀ J ∈ 𝓛, ∀ y, y ∈ cellInterval L I → y ∈ cellInterval L J → I.1 < J.1
  ker : ∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)
  meas : ∀ σ j, Measurable (z σ j)
  nmeas : ∀ j, Measurable (n j)
  /-- `‖z_j‖_{2,L} ≤ s_j` for every leaf -/
  size : ∀ J ∈ 𝓛, ∀ j, ∫⁻ y in cellInterval L J, n j y ^ 2 ≤ (s j : ℝ≥0∞) ^ 2 * ENNReal.ofReal (L.scale J.1)
  /-- the moment hypothesis for `a = 4` and `a = 8` -/
  mom4 : ∀ j y, ∫⁻ σ, ‖z σ j y‖ₑ ^ 4 ∂P ≤ (M * n j y) ^ 4
  mom8 : ∀ j y, ∫⁻ σ, ‖z σ j y‖ₑ ^ 8 ∂P ≤ (M * n j y) ^ 8

variable {n : Fin 4 → ℝ → ℝ≥0∞} {s : Fin 4 → ℝ≥0} {M : ℝ≥0∞}

/-- Almost every choice of the signs gives square-integrable inputs on the root. -/
theorem Short.fin_ae (H : Short P L 𝓛 S Rt w d₀ K N c0 C0 z n s M) (hM : M ≠ ⊤) :
    ∀ᵐ σ ∂P, ∀ j, ∫⁻ y in cellInterval L Rt, ‖z σ j y‖ₑ ^ 2 ≠ ⊤ := by
  rw [ae_all_iff]
  intro j
  have h1 := mass_two (P := P) (ν := (volume : Measure ℝ).restrict (cellInterval L Rt)) (C := M ^ 2)
    (U := fun y => n j y ^ 2) (sq_meas H.meas j) ((H.nmeas j).pow_const 2) (fun y => by
      have e : ∀ σ, (‖z σ j y‖ₑ ^ 2) ^ 2 = ‖z σ j y‖ₑ ^ 4 := fun σ => by ring
      rw [lintegral_congr e]
      refine (H.mom4 j y).trans (le_of_eq ?_)
      ring)
  have h2 : ∫⁻ y in cellInterval L Rt, n j y ^ 2 < ⊤ := by
    have h3 : ∫⁻ y in cellInterval L Rt, n j y ^ 2 ≤ ∑ J ∈ 𝓛, ∫⁻ y in cellInterval L J, n j y ^ 2 := by
      rw [← lintegral_biUnion_finset H.leaf.dis (fun J _ => cell_meas L J) fun y => n j y ^ 2]
      refine lintegral_mono_set fun y hy => ?_
      obtain ⟨J, hJ, hyJ⟩ := H.leaf.cov y hy
      exact Set.mem_iUnion₂.2 ⟨J, hJ, hyJ⟩
    refine h3.trans_lt (ENNReal.sum_lt_top.2 fun J hJ => (H.size J hJ j).trans_lt ?_)
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ENNReal.ofReal_lt_top
  have h4 : ∫⁻ σ, ((∫⁻ y in cellInterval L Rt, ‖z σ j y‖ₑ ^ 2) ^ 2) ∂P ≠ ⊤ :=
    (h1.trans_lt (ENNReal.pow_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top hM.lt_top) h2))).ne
  filter_upwards [ae_lt_top Measurable.of_discrete h4] with σ hσ hcon
  rw [hcon] at hσ
  simp at hσ

/-- The normalized inputs: divided by `u j`, cut to the root, and set to zero for the exceptional signs. -/
def nzd (L : GridLattice) (Rt : GridCell) (z : Ω → Fin 4 → ℝ → ℂ) (u : Fin 4 → ℝ≥0) (σ : Ω) (j : Fin 4) (y : ℝ) : ℂ :=
  if (∀ j, ∫⁻ y in cellInterval L Rt, ‖z σ j y‖ₑ ^ 2 ≠ ⊤) then
    (cellInterval L Rt).indicator (fun y => (((u j : ℝ)⁻¹ : ℝ) : ℂ) * z σ j y) y else 0

theorem nzd_le (L : GridLattice) (Rt : GridCell) (z : Ω → Fin 4 → ℝ → ℂ) (u : Fin 4 → ℝ≥0) (σ : Ω) (j : Fin 4) (y : ℝ) :
    ‖nzd L Rt z u σ j y‖ₑ ≤ ENNReal.ofReal (u j : ℝ)⁻¹ * ‖z σ j y‖ₑ := by
  unfold nzd
  split_ifs with h
  · by_cases hy : y ∈ cellInterval L Rt
    · rw [Set.indicator_of_mem hy, enorm_mul, ← ofReal_norm (((u j : ℝ)⁻¹ : ℝ) : ℂ), Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg (u j)))]
    · rw [Set.indicator_of_notMem hy, enorm_zero]
      exact zero_le
  · rw [enorm_zero]
    exact zero_le

/-- **The normalized inputs satisfy the hypotheses of `short_one`.** -/
theorem Short.normalize (H : Short P L 𝓛 S Rt w d₀ K N c0 C0 z n s M) {u : Fin 4 → ℝ≥0} (hu : ∀ j, 0 < u j)
    (hsu : ∀ j, s j ≤ u j) :
    SHyp P L 𝓛 S Rt w d₀ K N c0 C0 (nzd L Rt z u) (fun j y => (ENNReal.ofReal (u j : ℝ)⁻¹ * n j y) ^ 2) (M ^ 2) := by
  have mom : ∀ (j : Fin 4) (y : ℝ) (k : ℕ), ∫⁻ σ, ‖z σ j y‖ₑ ^ (2 * k) ∂P ≤ (M * n j y) ^ (2 * k) →
      ∫⁻ σ, (‖nzd L Rt z u σ j y‖ₑ ^ 2) ^ k ∂P ≤ (M ^ 2 * (ENNReal.ofReal (u j : ℝ)⁻¹ * n j y) ^ 2) ^ k := by
    intro j y k h
    calc ∫⁻ σ, (‖nzd L Rt z u σ j y‖ₑ ^ 2) ^ k ∂P ≤ ∫⁻ σ, ENNReal.ofReal (u j : ℝ)⁻¹ ^ (2 * k) * ‖z σ j y‖ₑ ^ (2 * k) ∂P := by
          refine lintegral_mono fun σ => ?_
          show (‖nzd L Rt z u σ j y‖ₑ ^ 2) ^ k ≤ ENNReal.ofReal (u j : ℝ)⁻¹ ^ (2 * k) * ‖z σ j y‖ₑ ^ (2 * k)
          rw [← pow_mul, ← mul_pow]
          exact pow_le_pow_left' (nzd_le L Rt z u σ j y) _
      _ = ENNReal.ofReal (u j : ℝ)⁻¹ ^ (2 * k) * ∫⁻ σ, ‖z σ j y‖ₑ ^ (2 * k) ∂P := lintegral_const_mul _ Measurable.of_discrete
      _ ≤ ENNReal.ofReal (u j : ℝ)⁻¹ ^ (2 * k) * (M * n j y) ^ (2 * k) := mul_le_mul_right h _
      _ = (M ^ 2 * (ENNReal.ofReal (u j : ℝ)⁻¹ * n j y) ^ 2) ^ k := by
          rw [← mul_pow, ← mul_pow, ← pow_mul]
          congr 1
          ring
  refine ⟨H.leaf, H.ker, H.range, H.depth, H.sub, H.desc, fun σ j => ?_, fun σ j y hy => ?_, fun j => ?_,
    fun j y => mom j y 2 (H.mom4 j y), fun j y => mom j y 4 (H.mom8 j y), fun σ j => ?_, fun J hJ j => ?_⟩
  · by_cases h : ∀ j, ∫⁻ y in cellInterval L Rt, ‖z σ j y‖ₑ ^ 2 ≠ ⊤
    · have e : nzd L Rt z u σ j = (cellInterval L Rt).indicator fun y => (((u j : ℝ)⁻¹ : ℝ) : ℂ) * z σ j y :=
        funext fun y => if_pos h
      rw [e]
      exact ((H.meas σ j).const_mul _).indicator (cell_meas L Rt)
    · have e : nzd L Rt z u σ j = fun _ => 0 := funext fun y => if_neg h
      rw [e]
      exact measurable_const
  · unfold nzd
    split_ifs
    · exact Set.indicator_of_notMem hy _
    · rfl
  · exact ((H.nmeas j).const_mul _).pow_const 2
  · by_cases h : ∀ j, ∫⁻ y in cellInterval L Rt, ‖z σ j y‖ₑ ^ 2 ≠ ⊤
    · have h1 : ∀ y, ‖nzd L Rt z u σ j y‖ₑ ^ 2 ≤
          (cellInterval L Rt).indicator (fun y => ENNReal.ofReal (u j : ℝ)⁻¹ ^ 2 * ‖z σ j y‖ₑ ^ 2) y := by
        intro y
        by_cases hy : y ∈ cellInterval L Rt
        · rw [Set.indicator_of_mem hy, ← mul_pow]
          exact pow_le_pow_left' (nzd_le L Rt z u σ j y) 2
        · have e : nzd L Rt z u σ j y = 0 := by
            unfold nzd
            rw [if_pos h, Set.indicator_of_notMem hy]
          rw [e, enorm_zero, zero_pow two_ne_zero]
          exact zero_le
      refine ((lintegral_mono h1).trans_lt ?_).ne
      rw [lintegral_indicator (cell_meas L Rt), lintegral_const_mul _ ((H.meas σ j).enorm.pow_const 2)]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (h j).lt_top
    · have h1 : ∀ y, ‖nzd L Rt z u σ j y‖ₑ ^ 2 = 0 := by
        intro y
        have e : nzd L Rt z u σ j y = 0 := by
          unfold nzd
          rw [if_neg h]
        rw [e, enorm_zero, zero_pow two_ne_zero]
      rw [lintegral_congr h1, lintegral_zero]
      exact ENNReal.zero_ne_top
  · simp only [mul_pow]
    rw [lintegral_const_mul _ ((H.nmeas j).pow_const 2)]
    refine (mul_le_mul_right (H.size J hJ j) _).trans ?_
    have hu0 : (0 : ℝ) < u j := NNReal.coe_pos.2 (hu j)
    have h1 : ENNReal.ofReal (u j : ℝ)⁻¹ * (s j : ℝ≥0∞) ≤ 1 := by
      calc ENNReal.ofReal (u j : ℝ)⁻¹ * (s j : ℝ≥0∞) ≤ ENNReal.ofReal (u j : ℝ)⁻¹ * (u j : ℝ≥0∞) :=
            mul_le_mul_right (ENNReal.coe_le_coe.2 (hsu j)) _
        _ = 1 := by
            rw [← ENNReal.ofReal_coe_nnreal (p := u j), ← ENNReal.ofReal_mul (inv_nonneg.2 hu0.le), inv_mul_cancel₀ hu0.ne',
              ENNReal.ofReal_one]
    calc ENNReal.ofReal (u j : ℝ)⁻¹ ^ 2 * ((s j : ℝ≥0∞) ^ 2 * ENNReal.ofReal (L.scale J.1)) =
          (ENNReal.ofReal (u j : ℝ)⁻¹ * (s j : ℝ≥0∞)) ^ 2 * ENNReal.ofReal (L.scale J.1) := by ring
      _ ≤ 1 ^ 2 * ENNReal.ofReal (L.scale J.1) := mul_le_mul_left (pow_le_pow_left' h1 2) _
      _ = ENNReal.ofReal (L.scale J.1) := by rw [one_pow, one_mul]

/-- For non-exceptional signs the form is `∏ u_j` times the form of the normalized inputs. -/
theorem Short.form_nzd (H : Short P L 𝓛 S Rt w d₀ K N c0 C0 z n s M) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) {u : Fin 4 → ℝ≥0}
    (hu : ∀ j, 0 < u j) (hsu : ∀ j, s j ≤ u j) {I : GridCell} (hI : I ∈ S) {σ : Ω}
    (hσ : ∀ j, ∫⁻ y in cellInterval L Rt, ‖z σ j y‖ₑ ^ 2 ≠ ⊤) :
    ENNReal.ofReal (L.scale I.1) * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) (z σ)‖ =
      (∏ j, (u j : ℝ≥0∞)) *
        (ENNReal.ofReal (L.scale I.1)⁻¹ * ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, nzd L Rt z u σ j (yj j p)‖ₑ) := by
  have hN := H.normalize hu hsu
  have hw := admissible_of_gridCell hc0 hC0 (H.ker I hI)
  rw [← cell_form (L.scale_pos I.1) hw (fun j => hN.hz σ j) fun j => hN.hf σ j]
  have e : fourLinearLocalForm (L.scale I.1) (w I) (z σ) =
      ((∏ j, (u j : ℝ) : ℝ) : ℂ) * fourLinearLocalForm (L.scale I.1) (w I) (nzd L Rt z u σ) := by
    have hpt : ∀ x t, w I x t * ∏ j, z σ j (progressionCoordinate x t j) =
        ((∏ j, (u j : ℝ) : ℝ) : ℂ) * (w I x t * ∏ j, nzd L Rt z u σ j (progressionCoordinate x t j)) := by
      intro x t
      by_cases h0 : w I x t = 0
      · rw [h0, zero_mul, zero_mul, mul_zero]
      · have h1 : ∀ j, z σ j (progressionCoordinate x t j) =
            ((u j : ℝ) : ℂ) * nzd L Rt z u σ j (progressionCoordinate x t j) := by
          intro j
          have h2 := (H.ker I hI).2.1 x t h0 j
          have h3 : 0 < c0 * L.scale I.1 := mul_pos hc0 (L.scale_pos _)
          have h4 : progressionCoordinate x t j ∈ cellInterval L Rt :=
            H.sub I hI ⟨by linarith [h2.1], by linarith [h2.2]⟩
          have hu0 : ((u j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (NNReal.coe_pos.2 (hu j)).ne'
          unfold nzd
          rw [if_pos hσ, Set.indicator_of_mem h4, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
        rw [prod_congr rfl fun j _ => h1 j, prod_mul_distrib, Complex.ofReal_prod]
        ring
    unfold fourLinearLocalForm
    simp only [hpt, integral_const_mul]
    ring
  have hp : (0 : ℝ) ≤ ∏ j, (u j : ℝ) := prod_nonneg fun j _ => (u j).2
  have e2 : ENNReal.ofReal (∏ j, (u j : ℝ)) = ∏ j, (u j : ℝ≥0∞) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ => NNReal.coe_nonneg (u j)]
    exact prod_congr rfl fun j _ => ENNReal.ofReal_coe_nnreal
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp, ENNReal.ofReal_mul hp, e2, mul_left_comm]

/-- **Lemma 7.2 (Short-block comparison).** -/
theorem lemma_7_2 (hscalar : WeightedMaximalBound) (hextrap : RubioDeFranciaExtrapolation) {q c0 C0 : ℝ} (hq : 2 < q)
    (hq3 : q < 3) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ Cq : ℝ≥0∞, Cq ≠ ⊤ ∧ ∀ (Ω : Type) [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (L : GridLattice) (𝓛 S : Finset GridCell) (Rt : GridCell) (w : GridCell → ℝ → ℝ → ℂ) (d₀ : ℤ)
      (K N : ℕ) (z : Ω → Fin 4 → ℝ → ℂ) (n : Fin 4 → ℝ → ℝ≥0∞) (s : Fin 4 → ℝ≥0),
      Short P L 𝓛 S Rt w d₀ K N c0 C0 z n s M →
        ∫⁻ σ, ∑ I ∈ S, ENNReal.ofReal (L.scale I.1) * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) (z σ)‖ ∂P ≤
          (1 + localFormConstant c0 C0 q N) * Cq * ENNReal.ofReal (1 + Real.log ((K : ℝ) + 2)) *
            ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2))) * ENNReal.ofReal (L.scale Rt.1) * ∏ j, (s j : ℝ≥0∞) := by
  have hC : M ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hM
  obtain ⟨Cm, κ, hCm, hκt, hκ, k3, k1, k2, m1, m2, m3⟩ :=
    consts hscalar hextrap hq hq3 hC (ENNReal.ofReal_ne_top : Rc c0 ≠ ⊤)
  have hlv := lvc_ne (c0 := c0) (C0 := C0) hC hCm hκt
  refine ⟨ENNReal.ofReal 128 * lvc c0 C0 (M ^ 2) Cm κ, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlv, ?_⟩
  intro Ω _ _ _ P _ L 𝓛 S Rt w d₀ K N z n s H
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ≥0∞, Bd = (1 + localFormConstant c0 C0 q N) * (ENNReal.ofReal 128 * lvc c0 C0 (M ^ 2) Cm κ) *
    ENNReal.ofReal (1 + Real.log ((K : ℝ) + 2)) * ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2))) *
      ENNReal.ofReal (L.scale Rt.1) := ⟨_, rfl⟩
  rw [← hBd]
  have hBt : Bd ≠ ⊤ := by
    rw [hBd]
    have t : ∀ x : ℝ, ENNReal.ofReal x ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) (t _)) (t _)) (t _)
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (Native.CN_finite_native c0 C0 q hc0 hq.le N).ne⟩
    · exact ENNReal.mul_ne_top (t _) hlv
  -- sizes which are positive
  have key : ∀ ε : ℝ≥0, 0 < ε →
      ∫⁻ σ, ∑ I ∈ S, ENNReal.ofReal (L.scale I.1) * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) (z σ)‖ ∂P ≤
        Bd * ∏ j, ((s j + ε : ℝ≥0) : ℝ≥0∞) := by
    intro ε hε
    obtain ⟨u, hu⟩ : ∃ u : Fin 4 → ℝ≥0, u = fun j => s j + ε := ⟨_, rfl⟩
    have hu0 : ∀ j, 0 < u j := fun j => by
      rw [hu]
      exact hε.trans_le le_add_self
    have hsu : ∀ j, s j ≤ u j := fun j => by
      rw [hu]
      exact le_self_add
    have hN := H.normalize hu0 hsu
    have h1 := short_one hN hc0 hC0 hq hq3 hκ k3 k1 k2 m1 m2 m3
    have h2 : ∫⁻ σ, ∑ I ∈ S, ENNReal.ofReal (L.scale I.1) *
        ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) (z σ)‖ ∂P =
          ∫⁻ σ, (∑ I ∈ S, (∏ j, (u j : ℝ≥0∞)) * (ENNReal.ofReal (L.scale I.1)⁻¹ *
            ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, nzd L Rt z u σ j (yj j p)‖ₑ)) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [H.fin_ae hM] with σ hσ
      exact sum_congr rfl fun I hI => H.form_nzd hc0 hC0 hu0 hsu hI hσ
    have h3 : ∫⁻ σ, (∑ I ∈ S, (∏ j, (u j : ℝ≥0∞)) * (ENNReal.ofReal (L.scale I.1)⁻¹ *
        ‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, nzd L Rt z u σ j (yj j p)‖ₑ)) ∂P =
          (∏ j, (u j : ℝ≥0∞)) * ∑ I ∈ S, ENNReal.ofReal (L.scale I.1)⁻¹ *
            ∫⁻ σ, (‖∫ p : ℝ × ℝ, w I p.1 p.2 * ∏ j, nzd L Rt z u σ j (yj j p)‖ₑ) ∂P := by
      rw [lintegral_finsetSum _ fun I _ => Measurable.of_discrete, mul_sum]
      refine sum_congr rfl fun I _ => ?_
      rw [lintegral_const_mul _ Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete]
    rw [h2, h3]
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    have e1 : ENNReal.ofReal (128 * (1 + Real.log ((K : ℝ) + 2))) =
        ENNReal.ofReal 128 * ENNReal.ofReal (1 + Real.log ((K : ℝ) + 2)) := ENNReal.ofReal_mul (by norm_num)
    have e2 : ∏ j, ((s j + ε : ℝ≥0) : ℝ≥0∞) = ∏ j, (u j : ℝ≥0∞) := by rw [hu]
    rw [e1, e2, hBd]
    unfold pwr
    ring
  -- `ε → 0`
  obtain ⟨g, hg⟩ : ∃ g : ℝ≥0 → ℝ≥0, g = fun ε => Bd.toNNReal * ∏ j, (s j + ε) := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]
    exact continuous_const.mul (continuous_finsetProd _ fun j _ => continuous_const.add continuous_id)
  have eg : ∀ ε : ℝ≥0, ((g ε : ℝ≥0) : ℝ≥0∞) = Bd * ∏ j, ((s j + ε : ℝ≥0) : ℝ≥0∞) := by
    intro ε
    rw [hg]
    show ((Bd.toNNReal * ∏ j, (s j + ε) : ℝ≥0) : ℝ≥0∞) = Bd * ∏ j, ((s j + ε : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hBt, ENNReal.ofNNReal_finsetProd]
  have hlim : Filter.Tendsto (fun ε : ℝ≥0 => ((g ε : ℝ≥0) : ℝ≥0∞)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((g 0 : ℝ≥0) : ℝ≥0∞)) :=
    ((ENNReal.continuous_coe.comp hgc).tendsto 0).mono_left nhdsWithin_le_nhds
  have e0 : ((g 0 : ℝ≥0) : ℝ≥0∞) = Bd * ∏ j, (s j : ℝ≥0∞) := by
    rw [eg 0]
    simp only [add_zero]
  rw [← e0]
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [eg ε]
  exact key ε hε

end

end TrilinearHilbert.Manuscript.ShortBlock
