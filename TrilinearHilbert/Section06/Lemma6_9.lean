/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section06.Proposition6_8

/-!
# Lemma 6.9 (Outgoing filters and near-band defects), pp. 50–52

## Contents

1. Lemma 6.9 (pp. 50–51): the transfer of one filter
2. Lemma 6.9 (pp. 50–51): removal of all filters at one cell
3. Lemma 6.9 (Outgoing filters and near-band defects), pp. 50–52
4. Lemma 6.9 (pp. 48, 50): the helper closure and the names of its histories
5. Lemma 6.9 (pp. 50–52), for the closed catalogs
-/

/-!
# Lemma 6.9 (pp. 50–51): the transfer of one filter

For the outgoing projections `Q_1, …, Q_P` of the slot `c` and the helper projections `K_1, …, K_P` of the slot `a`, put
`Q_0 = 0`, `Q_{P+1} = 1`, and let `band i` be the difference `Q_{i+1} - Q_i`, `0 ≤ i ≤ P`.

* `cut`, `band` — the bands; `band_sum`, `band_avg` — "the positive average has weight `(P - p + 1)/P` on band `p`";
* **`band_transfer`** — equation (15), with the terminal bands;
* `band_dom`, `band_res` — a low band is a difference of primals, a high band is a difference of residuals;
* `far_pair` — one far pair of bands; **`transfer_far`** — "only `|p - q| ≤ 2` need be retained".
-/

namespace TrilinearHilbert.Manuscript.Catalog

open Finset
open scoped Classical

noncomputable section

/-! ### Bands -/

section Bands

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `Q_0 = 0`, `Q_k` for `1 ≤ k ≤ P`, and `Q_k = 1` for `k > P`; here `Q_k = T (k - 1)`. -/
def cut (T : ℕ → E →L[ℂ] E) (P k : ℕ) (x : E) : E := if k = 0 then 0 else if k ≤ P then T (k - 1) x else x

/-- The band between two consecutive projections. -/
def band (T : ℕ → E →L[ℂ] E) (P i : ℕ) (x : E) : E := cut T P (i + 1) x - cut T P i x

variable {T : ℕ → E →L[ℂ] E} {P : ℕ} {x : E}

theorem cut_zero : cut T P 0 x = 0 := if_pos rfl

theorem cut_succ {p : ℕ} (hp : p < P) : cut T P (p + 1) x = T p x := by
  unfold cut
  rw [if_neg (Nat.succ_ne_zero p), if_pos (Nat.succ_le_of_lt hp), Nat.add_sub_cancel]

theorem cut_top : cut T P (P + 1) x = x := by
  unfold cut
  rw [if_neg (Nat.succ_ne_zero P), if_neg (by omega)]

theorem band_sum : ∑ i ∈ range (P + 1), band T P i x = x := by
  have h : ∑ i ∈ range (P + 1), (cut T P (i + 1) x - cut T P i x) = cut T P (P + 1) x - cut T P 0 x :=
    sum_range_sub (fun k => cut T P k x) (P + 1)
  rw [cut_top, cut_zero, sub_zero] at h
  exact h

/-- Summation by parts. -/
theorem abel_sum (e : ℕ → E) : ∀ n : ℕ, ∑ i ∈ range (n + 1), ((n : ℂ) - (i : ℂ)) • (e (i + 1) - e i) =
    ∑ p ∈ range n, e (p + 1) - (n : ℂ) • e 0
  | 0 => by simp
  | n + 1 => by
      have h1 := abel_sum e n
      have h2 := sum_range_sub e (n + 1)
      have h3 : ∑ i ∈ range (n + 1), (((n + 1 : ℕ) : ℂ) - (i : ℂ)) • (e (i + 1) - e i) =
          ∑ i ∈ range (n + 1), ((n : ℂ) - (i : ℂ)) • (e (i + 1) - e i) + ∑ i ∈ range (n + 1), (e (i + 1) - e i) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have h4 : ((n + 1 : ℕ) : ℂ) - (i : ℂ) = ((n : ℂ) - (i : ℂ)) + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        rw [h4, add_smul, one_smul]
      have h5 : ((n + 1 : ℕ) : ℂ) • e 0 = (n : ℂ) • e 0 + e 0 := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [sum_range_succ _ (n + 1), sub_self, zero_smul, add_zero, h3, h1, h2, h5, sum_range_succ _ n]
      abel

/-- **The weights of a positive average on the bands.** -/
theorem band_avg (hP : 0 < P) : avg P (fun p => T p x) =
    ∑ i ∈ range (P + 1), (((P : ℂ) - (i : ℂ)) / (P : ℂ)) • band T P i x := by
  have h : ∑ i ∈ range (P + 1), ((P : ℂ) - (i : ℂ)) • (cut T P (i + 1) x - cut T P i x) =
      ∑ p ∈ range P, cut T P (p + 1) x - (P : ℂ) • cut T P 0 x := abel_sum (fun k => cut T P k x) P
  have h1 : ∑ p ∈ range P, cut T P (p + 1) x = ∑ p ∈ range P, T p x :=
    sum_congr rfl fun p hp => cut_succ (mem_range.1 hp)
  rw [cut_zero, smul_zero, sub_zero, h1] at h
  unfold avg
  rw [← h, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, div_eq_inv_mul]
  first
    | done
    | rfl

theorem cut_norm (hT : ∀ p x, ‖T p x‖ ≤ ‖x‖) (k : ℕ) : ‖cut T P k x‖ ≤ ‖x‖ := by
  unfold cut
  split_ifs
  · rw [norm_zero]
    exact norm_nonneg _
  · exact hT _ _
  · exact le_rfl

theorem band_norm (hT : ∀ p x, ‖T p x‖ ≤ ‖x‖) (i : ℕ) : ‖band T P i x‖ ≤ 2 * ‖x‖ := by
  have h1 := norm_sub_le (cut T P (i + 1) x) (cut T P i x)
  have h2 := cut_norm (P := P) (x := x) hT (i + 1)
  have h3 := cut_norm (P := P) (x := x) hT i
  unfold band
  linarith

theorem dom_zero (S : Set E) (B : ℝ) (hB : 0 ≤ B) : Dom S B 0 := fun Λ M hM _ => by
  rw [map_zero, norm_zero]
  exact mul_nonneg hB hM

/-- **A band below `P` is a difference of primals.** -/
theorem band_dom {S : Set E} {B : ℝ} (hB : 0 ≤ B) {i : ℕ} (hi : i < P) (h : ∀ p ≤ i, Dom S B (T p x)) :
    Dom S (2 * B) (band T P i x) := by
  have h1 : Dom S B (cut T P (i + 1) x) := by
    rw [cut_succ hi]
    exact h i le_rfl
  have h2 : Dom S B (cut T P i x) := by
    cases i with
    | zero =>
      rw [cut_zero]
      exact dom_zero S B hB
    | succ k =>
      rw [cut_succ (by omega)]
      exact h k (Nat.le_succ k)
  intro Λ M hM hΛ
  have h3 := h1 Λ M hM hΛ
  have h4 := h2 Λ M hM hΛ
  unfold band
  rw [map_sub]
  have h5 := norm_sub_le (Λ (cut T P (i + 1) x)) (Λ (cut T P i x))
  linarith

/-- **A band above zero is a difference of residuals.** -/
theorem band_res (Λ : E →ₗ[ℂ] ℂ) {β : ℝ} (hβ : 0 ≤ β) {i : ℕ} (hi : 1 ≤ i) (hiP : i ≤ P)
    (h : ∀ p < P, i ≤ p + 1 → ‖Λ (x - T p x)‖ ≤ β) : ‖Λ (band T P i x)‖ ≤ 2 * β := by
  have h1 : ‖Λ (x - cut T P i x)‖ ≤ β := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [cut_succ (by omega)]
    exact h k (by omega) le_rfl
  have h2 : ‖Λ (x - cut T P (i + 1) x)‖ ≤ β := by
    rcases Nat.lt_or_ge i P with h3 | h3
    · rw [cut_succ h3]
      exact h i h3 (Nat.le_succ i)
    · have h4 : i = P := le_antisymm hiP h3
      rw [h4, cut_top, sub_self, map_zero, norm_zero]
      exact hβ
  have e : band T P i x = (x - cut T P i x) - (x - cut T P (i + 1) x) := by
    unfold band
    abel
  rw [e, map_sub]
  have h5 := norm_sub_le (Λ (x - cut T P i x)) (Λ (x - cut T P (i + 1) x))
  linarith

end Bands

/-! ### The transfer -/

section Transfer

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem weighted_transfer (B : Y →ₗ[ℂ] X →ₗ[ℂ] ℂ) (s : Finset ℕ) (a : ℕ → Y) (c : ℕ → X) (u v : ℕ → ℂ) :
    B (∑ i ∈ s, a i) (∑ j ∈ s, v j • c j) - B (∑ i ∈ s, u i • a i) (∑ j ∈ s, c j) =
      ∑ i ∈ s, ∑ j ∈ s, (v j - u i) * B (a i) (c j) := by
  have t1 : ∀ (b : ℕ → Y) (w : X), B (∑ i ∈ s, b i) w = ∑ i ∈ s, B (b i) w := fun b w => by
    rw [map_sum, LinearMap.sum_apply]
  rw [t1, t1, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, map_sum, smul_eq_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

variable {K : ℕ → Y →L[ℂ] Y} {Q : ℕ → X →L[ℂ] X} {P : ℕ} {y : Y} {x : X}

/-- **Equation (15)**, including the terminal complementary bands. -/
theorem band_transfer (hP : 0 < P) (B : Y →ₗ[ℂ] X →ₗ[ℂ] ℂ) :
    B y (avg P fun p => Q p x) - B (avg P fun p => K p y) x = ∑ i ∈ range (P + 1), ∑ j ∈ range (P + 1),
      (((i : ℂ) - (j : ℂ)) / (P : ℂ)) * B (band K P i y) (band Q P j x) := by
  have h : B (∑ i ∈ range (P + 1), band K P i y)
        (∑ j ∈ range (P + 1), (((P : ℂ) - (j : ℂ)) / (P : ℂ)) • band Q P j x) -
      B (∑ i ∈ range (P + 1), (((P : ℂ) - (i : ℂ)) / (P : ℂ)) • band K P i y) (∑ j ∈ range (P + 1), band Q P j x) =
      ∑ i ∈ range (P + 1), ∑ j ∈ range (P + 1), (((P : ℂ) - (j : ℂ)) / (P : ℂ) - ((P : ℂ) - (i : ℂ)) / (P : ℂ)) *
        B (band K P i y) (band Q P j x) :=
    weighted_transfer B (range (P + 1)) (fun i => band K P i y) (fun j => band Q P j x) (fun i => ((P : ℂ) - (i : ℂ)) / (P : ℂ)) fun j => ((P : ℂ) - (j : ℂ)) / (P : ℂ)
  rw [band_sum, band_sum, ← band_avg hP, ← band_avg hP] at h
  rw [h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : ((P : ℂ) - (j : ℂ)) / (P : ℂ) - ((P : ℂ) - (i : ℂ)) / (P : ℂ) = ((i : ℂ) - (j : ℂ)) / (P : ℂ) := by
    rw [← sub_div]
    congr 1
    ring
  rw [e]

/-- The near pairs of bands. -/
def Near (i j : ℕ) : Prop := i ≤ j + 2 ∧ j ≤ i + 2

/-- **The near-band defect.** -/
def nearSum (B : Y →ₗ[ℂ] X →ₗ[ℂ] ℂ) (K : ℕ → Y →L[ℂ] Y) (Q : ℕ → X →L[ℂ] X) (P : ℕ) (y : Y) (x : X) : ℂ :=
  ∑ i ∈ range (P + 1), ∑ j ∈ range (P + 1),
    if Near i j then (((i : ℂ) - (j : ℂ)) / (P : ℂ)) * B (band K P i y) (band Q P j x) else 0

/-- **One far pair.**  If the helper band is higher, the lower outgoing band is expanded in its sources; if the outgoing
band is higher, its two residuals are bounded directly. -/
theorem far_pair (B : Y →ₗ[ℂ] X →ₗ[ℂ] ℂ) {S : ℕ → Set X} {Nc β₁ β₂ : ℝ} (hN : 0 ≤ Nc) (h1 : 0 ≤ β₁) (h2 : 0 ≤ β₂)
    (hD : ∀ p < P, Dom (S p) Nc (Q p x)) (hS : ∀ p p', p ≤ p' → S p ⊆ S p')
    (hT : ∀ p < P, ∀ φ ∈ S p, ‖B (y - K p y) φ‖ ≤ β₁)
    (hR : ∀ i, ∀ p < P, i + 1 ≤ p → ‖B (band K P i y) (x - Q p x)‖ ≤ β₂) {i j : ℕ} (hi : i ≤ P) (hj : j ≤ P)
    (hij : ¬ Near i j) : ‖B (band K P i y) (band Q P j x)‖ ≤ 4 * Nc * β₁ + 2 * β₂ := by
  have h4 : 0 ≤ 4 * Nc * β₁ := mul_nonneg (mul_nonneg (by norm_num) hN) h1
  have hc : j + 2 < i ∨ i + 2 < j := by
    by_contra hcon
    exact hij ⟨by omega, by omega⟩
  rcases hc with hc | hc
  · have d1 : Dom (S j) (2 * Nc) (band Q P j x) := band_dom hN (by omega) fun p hp =>
      (hD p (by omega)).mono (hS p j hp) le_rfl
    have d2 := d1 (B (band K P i y)) (2 * β₁) (by linarith) fun φ hφ =>
      band_res (T := K) (x := y) (B.flip φ) h1 (by omega) hi fun p hp hip => hT p hp φ (hS j p (by omega) hφ)
    calc _ ≤ 2 * Nc * (2 * β₁) := d2
      _ = 4 * Nc * β₁ := by ring
      _ ≤ _ := by linarith
  · have d2 := band_res (T := Q) (x := x) (B (band K P i y)) h2 (by omega) hj fun p hp hjp => hR i p hp (by omega)
    linarith

/-- **Only the near bands need be retained.** -/
theorem transfer_far (hP : 0 < P) (B : Y →ₗ[ℂ] X →ₗ[ℂ] ℂ) {S : ℕ → Set X} {Nc β₁ β₂ : ℝ} (hN : 0 ≤ Nc) (h1 : 0 ≤ β₁)
    (h2 : 0 ≤ β₂) (hD : ∀ p < P, Dom (S p) Nc (Q p x)) (hS : ∀ p p', p ≤ p' → S p ⊆ S p')
    (hT : ∀ p < P, ∀ φ ∈ S p, ‖B (y - K p y) φ‖ ≤ β₁)
    (hR : ∀ i, ∀ p < P, i + 1 ≤ p → ‖B (band K P i y) (x - Q p x)‖ ≤ β₂) :
    ‖B y (avg P fun p => Q p x) - (B (avg P fun p => K p y) x + nearSum B K Q P y x)‖ ≤
      ((P : ℝ) + 1) ^ 2 * (4 * Nc * β₁ + 2 * β₂) := by
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * Nc * β₁ + 2 * β₂ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN) h1) (by linarith)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have e : B y (avg P fun p => Q p x) - (B (avg P fun p => K p y) x + nearSum B K Q P y x) =
      ∑ i ∈ range (P + 1), ∑ j ∈ range (P + 1),
        if Near i j then 0 else (((i : ℂ) - (j : ℂ)) / (P : ℂ)) * B (band K P i y) (band Q P j x) := by
    rw [← sub_sub, band_transfer hP B]
    unfold nearSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : Near i j
    · rw [if_pos h, if_pos h, sub_self]
    · rw [if_neg h, if_neg h, sub_zero]
  have hone : ∀ i ∈ range (P + 1), ∀ j ∈ range (P + 1),
      ‖if Near i j then 0 else (((i : ℂ) - (j : ℂ)) / (P : ℂ)) * B (band K P i y) (band Q P j x)‖ ≤ C := by
    intro i hi j hj
    have hi' : i ≤ P := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hj' : j ≤ P := Nat.lt_succ_iff.1 (mem_range.1 hj)
    by_cases h : Near i j
    · rw [if_pos h, norm_zero]
      exact hC0
    · have hw : ‖((i : ℂ) - (j : ℂ)) / (P : ℂ)‖ ≤ 1 := by
        have e1 : (i : ℂ) - (j : ℂ) = (((i : ℝ) - (j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [norm_div, Complex.norm_natCast, div_le_one hP0, e1, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have a1 : (i : ℝ) ≤ P := by exact_mod_cast hi'
        have a2 : (j : ℝ) ≤ P := by exact_mod_cast hj'
        have a3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have a4 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        exact ⟨by linarith, by linarith⟩
      rw [if_neg h, norm_mul, hC]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (far_pair B hN h1 h2 hD hS hT hR hi' hj' h)
  rw [e, ← hC]
  calc _ ≤ ∑ i ∈ range (P + 1), ∑ j ∈ range (P + 1), C :=
        (norm_sum_le _ _).trans (sum_le_sum fun i hi => (norm_sum_le _ _).trans (sum_le_sum fun j hj => hone i hi j hj))
    _ = ((P : ℝ) + 1) ^ 2 * C := by
        rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

end Transfer

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Lemma 6.9 (pp. 50–51): removal of all filters at one cell

The slots `a`, `b` carry the side states; `b` never changes, so it is part of the form.  The other two slots are
indexed by `Bool`; `G s y u φ` is the form with `y` in the slot `a`, `u` in the slot `s` and `φ` in the other slot.
The slot `a` may live in another space, since the helper columns have their own private coordinates.

* `Trf` — the data; `Trf.hx`, `Trf.hy` — histories of positive averages in the slots `c`, `d` and in the slot `a`;
* `Trf.Ok` — the hypotheses: the primal expansions, the main and the helper version of (13) for all individual
  histories, neighbour closure of the masks, and the pair mismatch;
* `res_hist` — the tests hold for averaged histories;
* `beta_two` — the near and the far sources of the other slot;
* **`step`** — the transfer of one filter; `Trf.run` — "remove the larger rank among the current outermost filters";
* **`run_bound`** — all filters are removed; `sgn` — the expansion of the complementary factors;
* **`lemma_6_9_cell`** — Lemma 6.9 at one cell and group.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open Finset
open scoped Classical

noncomputable section

/-- The data of a transfer at one cell and one group. -/
structure Trf (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] (𝓛 𝒱 : Type*) where
  /-- the outgoing individual projections of the slot, the filter and the pad -/
  Q : Bool → 𝓛 → ℕ → X →L[ℂ] X
  /-- the helper projections with the same masks and pads -/
  K : 𝓛 → ℕ → Y →L[ℂ] Y
  G : Bool → Y →ₗ[ℂ] X →ₗ[ℂ] X →ₗ[ℂ] ℂ
  /-- the basic inputs -/
  z : Bool → X
  /-- the side state -/
  y : Y
  P : ℕ
  rk : 𝓛 → ℕ
  Mk : 𝓛 → ℕ → Set 𝒱
  V : Set 𝒱
  d : 𝒱 → 𝒱 → ℝ
  /-- the pure main sources -/
  So : Bool → ℕ → 𝒱 → Set X
  /-- the pure sources of the helper ranges -/
  Ho : 𝒱 → Set Y

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  {𝓛 𝒱 : Type*}

namespace Trf

/-- The smeared letters of a word of positive averages. -/
def lt (u : List 𝓛) : List ((ℕ → 𝓛 × ℕ) × Bool) := u.map fun t => (fun p => (t, p), true)

/-- The history of positive averages in the slot `s`. -/
def hx (D : Trf X Y 𝓛 𝒱) (s : Bool) (u : List 𝓛) : X := smw (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) D.P (lt u) (D.z s)

/-- The history of helper averages on the side state. -/
def hy (D : Trf X Y 𝓛 𝒱) (h : List 𝓛) : Y := smw (fun f : 𝓛 × ℕ => D.K f.1 f.2) D.P (lt h) D.y

theorem hx_cons (D : Trf X Y 𝓛 𝒱) (s : Bool) (t : 𝓛) (u : List 𝓛) :
    D.hx s (t :: u) = avg D.P fun p => D.Q s t p (D.hx s u) :=
  smr_apply (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) D.P (fun p => (t, p)) true (D.hx s u)

theorem hy_cons (D : Trf X Y 𝓛 𝒱) (t : 𝓛) (h : List 𝓛) : D.hy (t :: h) = avg D.P fun p => D.K t p (D.hy h) :=
  smr_apply (fun f : 𝓛 × ℕ => D.K f.1 f.2) D.P (fun p => (t, p)) true (D.hy h)

/-- **The hypotheses.**  `ls s` is the list of the filters in the slot `s`, the outermost first; `N ρ` bounds the primal
coefficients of rank `ρ`; `R₀` is the largest main rank, and `Nh` bounds the helper coefficients; `cb` is the norm of the
fixed argument in the slot `b`; `m` bounds the length of the helper histories. -/
structure Ok (D : Trf X Y 𝓛 𝒱) (ls : Bool → List 𝓛) (N : ℕ → ℝ) (R₀ m : ℕ) (Nh τ τ₂ cb : ℝ) : Prop where
  hP : 0 < D.P
  swap : ∀ y u φ, D.G true y u φ = D.G false y φ u
  cx : ∀ s, Ctr fun f : 𝓛 × ℕ => D.Q s f.1 f.2
  cy : Ctr fun f : 𝓛 × ℕ => D.K f.1 f.2
  Npos : ∀ ρ, 0 < N ρ
  Nmono : Monotone N
  hNh : 0 ≤ Nh
  hτ : 0 ≤ τ
  hτ₂ : 0 ≤ τ₂
  hcb : 0 ≤ cb
  one : ∀ s, ∀ t ∈ ls s, 1 ≤ D.rk t
  top : ∀ s, ∀ t ∈ ls s, D.rk t ≤ R₀
  /-- "Positive ranks are distinct." -/
  dist : ∀ t ∈ ls false, ∀ t' ∈ ls true, D.rk t ≠ D.rk t'
  len : (ls false).length + (ls true).length ≤ m
  maskV : ∀ s, ∀ t ∈ ls s, ∀ p, D.Mk t p ⊆ D.V
  mono : ∀ t p p', p ≤ p' → D.Mk t p ⊆ D.Mk t p'
  /-- neighbour closure: the triangle inequality for a cumulative mask, Lemma 6.4 (2) for a ball mask -/
  nbr : ∀ s, ∀ t ∈ ls s, ∀ p, p + 1 < D.P → ∀ w ∈ D.Mk t p, ∀ v ∈ D.V, D.d v w ≤ 1 → v ∈ D.Mk t (p + 1)
  src : ∀ s, ∀ t ∈ ls s, ∀ p < D.P, ∀ x : X,
    Dom {φ | ∃ ρ ≤ D.rk t, ∃ v ∈ D.Mk t p, φ ∈ D.So s ρ v} (N (D.rk t) * ‖x‖) (D.Q s t p x)
  base : ∀ s, Dom {φ | ∃ v ∈ D.V, φ ∈ D.So s 0 v} (N 0 * ‖D.z s‖) (D.z s)
  hsrc : ∀ s, ∀ t ∈ ls s, ∀ p < D.P, ∀ y : Y, Dom {ψ | ∃ v ∈ D.Mk t p, ψ ∈ D.Ho v} (Nh * ‖y‖) (D.K t p y)
  /-- the main version of (13), on the inner histories -/
  mtest : ∀ s t w, (t :: w).Sublist (ls s) → ∀ p < D.P, ∀ v, Pick D.P (lt w) v → ∀ ρ < D.rk t, ∀ a ∈ D.Mk t p,
    ∀ φ ∈ D.So (!s) ρ a, ∀ y : Y, ‖D.G s y (ltr (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) (t, p) false
      (act (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) v (D.z s))) φ‖ ≤ τ / N (D.rk t - 1) * ‖D.z s‖ * (‖y‖ * cb)
  /-- the helper version of (13) -/
  htest : ∀ s, ∀ t ∈ ls s, ∀ h : List 𝓛, h.length < m → (∀ t' ∈ h, t' ∈ ls false ∨ t' ∈ ls true) → ∀ p < D.P,
    ∀ v, Pick D.P (lt h) v → ∀ ρ ≤ D.rk t, ∀ a ∈ D.Mk t p, ∀ φ ∈ D.So s ρ a, ∀ x : X,
      ‖D.G s (ltr (fun f : 𝓛 × ℕ => D.K f.1 f.2) (t, p) false (act (fun f : 𝓛 × ℕ => D.K f.1 f.2) v D.y)) φ x‖ ≤
        τ / N R₀ * ‖D.y‖ * (‖x‖ * cb)
  /-- the pair mismatch, Lemma 6.1 -/
  mis : ∀ s ρ a a', 1 < D.d a a' → ∀ φ ∈ D.So (!s) ρ a, ∀ ψ ∈ D.Ho a', ∀ x : X,
    ‖D.G s ψ x φ‖ ≤ τ₂ * (‖x‖ * cb)

end Trf

/-- **The tests hold for averaged histories.** -/
theorem res_hist {E 𝓕 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Pr : 𝓕 → E →L[ℂ] E) {P : ℕ} {x : E}
    (Λ : E →ₗ[ℂ] ℂ) {B : ℝ} (hB : 0 ≤ B) (f : 𝓕) (w : List ((ℕ → 𝓕) × Bool))
    (h : ∀ v, Pick P w v → ‖Λ (ltr Pr f false (act Pr v x))‖ ≤ B) :
    ‖Λ (smw Pr P w x - Pr f (smw Pr P w x))‖ ≤ B := by
  have h1 : smw Pr P w x ∈ {y | ltr Pr f false y ∈ {y | ‖Λ y‖ ≤ B}} :=
    smw_mem Pr w _ ((avC_ball Λ hB).pre (ltr Pr f false)) h
  exact h1

/-- The bilinear form of one step, with the argument of the other slot fixed. -/
def bil (G : Y →ₗ[ℂ] X →ₗ[ℂ] X →ₗ[ℂ] ℂ) (x' : X) : Y →ₗ[ℂ] X →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun y u => G y u x')
    (fun y y' u => by rw [map_add, LinearMap.add_apply, LinearMap.add_apply])
    (fun c y u => by rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply])
    (fun y u u' => by rw [map_add, LinearMap.add_apply])
    (fun c y u => by rw [map_smul, LinearMap.smul_apply])

theorem bil_apply (G : Y →ₗ[ℂ] X →ₗ[ℂ] X →ₗ[ℂ] ℂ) (x' : X) (y : Y) (u : X) : bil G x' y u = G y u x' := rfl

namespace Trf

variable {D : Trf X Y 𝓛 𝒱} {ls : Bool → List 𝓛} {N : ℕ → ℝ} {R₀ m : ℕ} {Nh τ τ₂ cb : ℝ}

theorem hx_norm (h : D.Ok ls N R₀ m Nh τ τ₂ cb) (s : Bool) (u : List 𝓛) : ‖D.hx s u‖ ≤ ‖D.z s‖ :=
  smw_norm (h.cx s) D.P (D.z s) (lt u)

theorem hy_norm (h : D.Ok ls N R₀ m Nh τ τ₂ cb) (u : List 𝓛) : ‖D.hy u‖ ≤ ‖D.y‖ :=
  smw_norm h.cy D.P D.y (lt u)

/-- **The other slot** is a combination of main sources of rank strictly below the outgoing rank `r`: "regarding an
unfiltered basic input as rank zero". -/
theorem other_dom (h : D.Ok ls N R₀ m Nh τ τ₂ cb) (s : Bool) {u : List 𝓛} (hu : u.Sublist (ls s)) {r : ℕ} (hr : 1 ≤ r)
    (hlt : ∀ t w, u = t :: w → D.rk t < r) :
    Dom {φ | ∃ ρ < r, ∃ v ∈ D.V, φ ∈ D.So s ρ v} (N (r - 1) * ‖D.z s‖) (D.hx s u) := by
  cases u with
  | nil =>
    refine (h.base s).mono ?_ (mul_le_mul_of_nonneg_right (h.Nmono (Nat.zero_le _)) (norm_nonneg _))
    rintro φ ⟨v, hv, hφ⟩
    exact ⟨0, hr, v, hv, hφ⟩
  | cons t w =>
    have ht : t ∈ ls s := hu.subset List.mem_cons_self
    have hrt := hlt t w rfl
    rw [D.hx_cons]
    refine dom_avg (mul_nonneg (h.Npos _).le (norm_nonneg _)) fun p hp => ?_
    refine (h.src s t ht p hp (D.hx s w)).mono ?_
      (mul_le_mul (h.Nmono (by omega)) (hx_norm h s w) (norm_nonneg _) (h.Npos _).le)
    rintro φ ⟨ρ, hρ, v, hv, hφ⟩
    exact ⟨ρ, by omega, v, h.maskV s t ht p hv, hφ⟩

/-- **The outgoing band is higher**: expand the other slot.  A near source is in the next mask and is killed by the main
test; a far source is separated from all sources of the helper band. -/
theorem beta_two (h : D.Ok ls N R₀ m Nh τ τ₂ cb) {s : Bool} {t : 𝓛} {w u h' : List 𝓛}
    (hw : (t :: w).Sublist (ls s)) (hu : u.Sublist (ls (!s))) (hlt : ∀ t' w', u = t' :: w' → D.rk t' < D.rk t)
    (i p : ℕ) (hp : p < D.P) (hip : i + 1 ≤ p) :
    ‖D.G s (band (D.K t) D.P i (D.hy h')) (D.hx s w - D.Q s t p (D.hx s w)) (D.hx (!s) u)‖ ≤
      (2 * τ + 2 * (N R₀ * Nh * τ₂)) * (‖D.y‖ * cb * (‖D.z s‖ * ‖D.z (!s)‖)) := by
  have ht : t ∈ ls s := hw.subset List.mem_cons_self
  have hr := h.one s t ht
  obtain ⟨A, hA⟩ : ∃ A, A = band (D.K t) D.P i (D.hy h') := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = D.hx s w - D.Q s t p (D.hx s w) := ⟨_, rfl⟩
  have hAn : ‖A‖ ≤ 2 * ‖D.y‖ := by
    rw [hA]
    have h1 := band_norm (T := D.K t) (P := D.P) (x := D.hy h') (fun q y => h.cy (t, q) true y) i
    linarith [hy_norm h h']
  have hxn : ‖x‖ ≤ ‖D.z s‖ := by
    rw [hx]
    exact (h.cx s (t, p) false (D.hx s w)).trans (hx_norm h s w)
  have hNr := h.Npos (D.rk t - 1)
  have hθ : 0 ≤ τ / N (D.rk t - 1) := div_nonneg h.hτ hNr.le
  have hy0 := norm_nonneg D.y
  have hz0 := norm_nonneg (D.z s)
  have hcb := h.hcb
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = τ / N (D.rk t - 1) * ‖D.z s‖ * (2 * ‖D.y‖ * cb) := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = 2 * (Nh * ‖D.y‖) * (τ₂ * (‖D.z s‖ * cb)) := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by
    rw [hM₁]
    exact mul_nonneg (mul_nonneg hθ hz0) (mul_nonneg (by linarith) hcb)
  have hτz : 0 ≤ τ₂ * (‖D.z s‖ * cb) := mul_nonneg h.hτ₂ (mul_nonneg hz0 hcb)
  have hNy : 0 ≤ Nh * ‖D.y‖ := mul_nonneg h.hNh hy0
  have hM₂0 : 0 ≤ M₂ := by
    rw [hM₂]
    exact mul_nonneg (by linarith) hτz
  -- the bound for one source of the other slot
  have key : ∀ φ ∈ {φ | ∃ ρ < D.rk t, ∃ v ∈ D.V, φ ∈ D.So (!s) ρ v}, ‖D.G s A x φ‖ ≤ M₁ + M₂ := by
    rintro φ ⟨ρ, hρ, v, hv, hφ⟩
    by_cases hnear : ∃ a ∈ D.Mk t i, D.d v a ≤ 1
    · obtain ⟨a, ha, hda⟩ := hnear
      have hvm : v ∈ D.Mk t p := h.mono t (i + 1) p hip (h.nbr s t ht i (by omega) a ha v hv hda)
      have h1 := res_hist (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) (P := D.P) (x := D.z s) ((bil (D.G s) φ) A)
        (mul_nonneg (mul_nonneg hθ hz0) (mul_nonneg (norm_nonneg A) hcb)) (t, p) (lt w)
        fun q hq => h.mtest s t w hw p hp q hq ρ hρ v hvm φ hφ A
      have h2 : ‖D.G s A x φ‖ ≤ τ / N (D.rk t - 1) * ‖D.z s‖ * (‖A‖ * cb) := by
        rw [hx]
        exact h1
      have h3 : τ / N (D.rk t - 1) * ‖D.z s‖ * (‖A‖ * cb) ≤ M₁ := by
        rw [hM₁]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAn hcb) (mul_nonneg hθ hz0)
      linarith
    · have hD : Dom {ψ | ∃ a ∈ D.Mk t i, ψ ∈ D.Ho a} (2 * (Nh * ‖D.y‖)) A := by
        rw [hA]
        refine band_dom hNy (by omega) fun q hq => ?_
        refine (h.hsrc s t ht q (by omega) (D.hy h')).mono ?_ (mul_le_mul_of_nonneg_left (hy_norm h h') h.hNh)
        rintro ψ ⟨a, ha, hψ⟩
        exact ⟨a, h.mono t q i hq ha, hψ⟩
      have h1 := hD ((bil (D.G s) φ).flip x) (τ₂ * (‖D.z s‖ * cb)) hτz (by
        rintro ψ ⟨a, ha, hψ⟩
        have hsep : 1 < D.d v a := by
          by_contra hcon
          exact hnear ⟨a, ha, not_lt.1 hcon⟩
        exact (h.mis s ρ v a hsep φ hφ ψ hψ x).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxn hcb) h.hτ₂))
      have h2 : ‖D.G s A x φ‖ ≤ M₂ := by
        rw [hM₂]
        exact h1
      linarith
  have fin := other_dom h (!s) hu hr hlt (D.G s A x) (M₁ + M₂) (add_nonneg hM₁0 hM₂0) key
  rw [← hA, ← hx]
  refine fin.trans ?_
  have e1 : N (D.rk t - 1) * (τ / N (D.rk t - 1)) = τ := mul_div_cancel₀ _ hNr.ne'
  have hNN : N (D.rk t - 1) ≤ N R₀ := h.Nmono (by
    have := h.top s t ht
    omega)
  have hz1 := norm_nonneg (D.z (!s))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖D.y‖ * cb * (‖D.z s‖ * ‖D.z (!s)‖) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact mul_nonneg (mul_nonneg hy0 hcb) (mul_nonneg hz0 hz1)
  rw [← hZ]
  have hNτ : N (D.rk t - 1) * (Nh * τ₂) ≤ N R₀ * (Nh * τ₂) :=
    mul_le_mul_of_nonneg_right hNN (mul_nonneg h.hNh h.hτ₂)
  calc N (D.rk t - 1) * ‖D.z (!s)‖ * (M₁ + M₂) =
        (2 * (N (D.rk t - 1) * (τ / N (D.rk t - 1))) + 2 * (N (D.rk t - 1) * (Nh * τ₂))) * Z := by
        rw [hM₁, hM₂, hZ]
        ring
    _ ≤ (2 * τ + 2 * (N R₀ * Nh * τ₂)) * Z := by
        rw [e1]
        refine mul_le_mul_of_nonneg_right ?_ hZ0
        linarith

/-- The near-band defect of one step: the filter `t` is transferred from the slot `s` with the inner history `w`, when
the other slot has the history `u` and the helper averages `h'` have already been transferred. -/
def near (D : Trf X Y 𝓛 𝒱) (s : Bool) (t : 𝓛) (w u h' : List 𝓛) : ℂ :=
  nearSum (bil (D.G s) (D.hx (!s) u)) (D.K t) (D.Q s t) D.P (D.hy h') (D.hx s w)

/-- The numerical error of one step. -/
def err (D : Trf X Y 𝓛 𝒱) (N : ℕ → ℝ) (R₀ : ℕ) (Nh τ τ₂ cb : ℝ) : ℝ :=
  ((D.P : ℝ) + 1) ^ 2 * ((8 * τ + 4 * (N R₀ * Nh * τ₂)) * (‖D.y‖ * cb * (‖D.z false‖ * ‖D.z true‖)))

/-- **The transfer of one filter.** -/
theorem step (h : D.Ok ls N R₀ m Nh τ τ₂ cb) {s : Bool} {t : 𝓛} {w u h' : List 𝓛} (hw : (t :: w).Sublist (ls s))
    (hu : u.Sublist (ls (!s))) (hlt : ∀ t' w', u = t' :: w' → D.rk t' < D.rk t) (hm : h'.length < m)
    (hh : ∀ t' ∈ h', t' ∈ ls false ∨ t' ∈ ls true) :
    ‖D.G s (D.hy h') (D.hx s (t :: w)) (D.hx (!s) u) -
        (D.G s (D.hy (t :: h')) (D.hx s w) (D.hx (!s) u) + D.near s t w u h')‖ ≤ D.err N R₀ Nh τ τ₂ cb := by
  have ht : t ∈ ls s := hw.subset List.mem_cons_self
  have hy0 := norm_nonneg D.y
  have hz0 := norm_nonneg (D.z s)
  have hz1 := norm_nonneg (D.z (!s))
  have hcb := h.hcb
  have hNR := h.Npos R₀
  have hNt := h.Npos (D.rk t)
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁, β₁ = τ / N R₀ * ‖D.y‖ * (‖D.z (!s)‖ * cb) := ⟨_, rfl⟩
  obtain ⟨β₂, hβ₂⟩ : ∃ β₂, β₂ = (2 * τ + 2 * (N R₀ * Nh * τ₂)) * (‖D.y‖ * cb * (‖D.z s‖ * ‖D.z (!s)‖)) := ⟨_, rfl⟩
  have hθ : 0 ≤ τ / N R₀ := div_nonneg h.hτ hNR.le
  have h1 : 0 ≤ β₁ := by
    rw [hβ₁]
    exact mul_nonneg (mul_nonneg hθ hy0) (mul_nonneg hz1 hcb)
  have hE : 0 ≤ N R₀ * Nh * τ₂ := mul_nonneg (mul_nonneg hNR.le h.hNh) h.hτ₂
  have hZ0 : 0 ≤ ‖D.y‖ * cb * (‖D.z s‖ * ‖D.z (!s)‖) := mul_nonneg (mul_nonneg hy0 hcb) (mul_nonneg hz0 hz1)
  have h2 : 0 ≤ β₂ := by
    rw [hβ₂]
    exact mul_nonneg (by linarith [h.hτ]) hZ0
  have hNc : 0 ≤ N (D.rk t) * ‖D.z s‖ := mul_nonneg hNt.le hz0
  have key := transfer_far (K := D.K t) (Q := D.Q s t) (y := D.hy h') (x := D.hx s w) h.hP
    (bil (D.G s) (D.hx (!s) u)) (S := fun p => {φ | ∃ ρ ≤ D.rk t, ∃ v ∈ D.Mk t p, φ ∈ D.So s ρ v}) hNc h1 h2
    (fun p hp => (h.src s t ht p hp (D.hx s w)).mono (fun φ hφ => hφ)
      (mul_le_mul_of_nonneg_left (hx_norm h s w) hNt.le))
    (fun p p' hpp => by
      rintro φ ⟨ρ, hρ, v, hv, hφ⟩
      exact ⟨ρ, hρ, v, h.mono t p p' hpp hv, hφ⟩)
    (fun p hp => by
      rintro φ ⟨ρ, hρ, v, hv, hφ⟩
      have h3 := res_hist (fun f : 𝓛 × ℕ => D.K f.1 f.2) (P := D.P) (x := D.y)
        ((bil (D.G s) (D.hx (!s) u)).flip φ)
        (mul_nonneg (mul_nonneg hθ hy0) (mul_nonneg (norm_nonneg (D.hx (!s) u)) hcb)) (t, p) (lt h')
        fun q hq => h.htest s t ht h' hm hh p hp q hq ρ hρ v hv φ hφ (D.hx (!s) u)
      have h4 : ‖(bil (D.G s) (D.hx (!s) u)) (D.hy h' - D.K t p (D.hy h')) φ‖ ≤
          τ / N R₀ * ‖D.y‖ * (‖D.hx (!s) u‖ * cb) := h3
      refine h4.trans ?_
      rw [hβ₁]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hx_norm h (!s) u) hcb) (mul_nonneg hθ hy0))
    (fun i p hp hip => by
      rw [hβ₂, bil_apply]
      exact beta_two h hw hu hlt i p hp hip)
  rw [D.hx_cons, D.hy_cons]
  have key' : ‖D.G s (D.hy h') (avg D.P fun p => D.Q s t p (D.hx s w)) (D.hx (!s) u) -
      (D.G s (avg D.P fun p => D.K t p (D.hy h')) (D.hx s w) (D.hx (!s) u) + D.near s t w u h')‖ ≤
        ((D.P : ℝ) + 1) ^ 2 * (4 * (N (D.rk t) * ‖D.z s‖) * β₁ + 2 * β₂) := key
  refine key'.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have e0 : ‖D.z false‖ * ‖D.z true‖ = ‖D.z s‖ * ‖D.z (!s)‖ := by
    cases s with
    | false => rfl
    | true => exact mul_comm _ _
  rw [e0]
  have e1 : N (D.rk t) * (τ / N R₀) ≤ τ := by
    have h3 : N (D.rk t) ≤ N R₀ := h.Nmono (h.top s t ht)
    have h4 : N R₀ * (τ / N R₀) = τ := mul_div_cancel₀ _ hNR.ne'
    have h5 := mul_le_mul_of_nonneg_right h3 hθ
    linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖D.y‖ * cb * (‖D.z s‖ * ‖D.z (!s)‖) := ⟨_, rfl⟩
  rw [← hZ] at hZ0 hβ₂ ⊢
  have e2 : 4 * (N (D.rk t) * ‖D.z s‖) * β₁ = 4 * (N (D.rk t) * (τ / N R₀)) * Z := by
    rw [hβ₁, hZ]
    ring
  have e3 : N (D.rk t) * (τ / N R₀) * Z ≤ τ * Z := mul_le_mul_of_nonneg_right e1 hZ0
  rw [e2, hβ₂]
  linarith

/-! ### The iteration -/

/-- **The iteration**, with a bound for the number of steps: the word of the transferred helper averages and the sum of
the near-band defects.  The word depends only on the ranks. -/
def run (D : Trf X Y 𝓛 𝒱) : ℕ → List 𝓛 → List 𝓛 → List 𝓛 → List 𝓛 × ℂ
  | 0, _, _, h' => (h', 0)
  | _ + 1, [], [], h' => (h', 0)
  | n + 1, t :: w, [], h' => ((D.run n w [] (t :: h')).1, D.near false t w [] h' + (D.run n w [] (t :: h')).2)
  | n + 1, [], t :: w, h' => ((D.run n [] w (t :: h')).1, D.near true t w [] h' + (D.run n [] w (t :: h')).2)
  | n + 1, t :: w, t' :: w', h' =>
    if D.rk t' < D.rk t then
      ((D.run n w (t' :: w') (t :: h')).1, D.near false t w (t' :: w') h' + (D.run n w (t' :: w') (t :: h')).2)
    else ((D.run n (t :: w) w' (t' :: h')).1, D.near true t' w' (t :: w) h' + (D.run n (t :: w) w' (t' :: h')).2)

/-- The form of a state. -/
def st (D : Trf X Y 𝓛 𝒱) (u u' h' : List 𝓛) : ℂ := D.G false (D.hy h') (D.hx false u) (D.hx true u')

theorem succ_mul' (n : ℕ) (E : ℝ) : E + n * E = ((n + 1 : ℕ) : ℝ) * E := by
  rw [Nat.cast_add, Nat.cast_one]
  ring

theorem chain {a b c d e : ℂ} {E₁ E₂ : ℝ} (h1 : ‖a - (b + c)‖ ≤ E₁) (h2 : ‖b - (d + e)‖ ≤ E₂) :
    ‖a - (d + (c + e))‖ ≤ E₁ + E₂ := by
  have e1 : a - (d + (c + e)) = (a - (b + c)) + (b - (d + e)) := by ring
  rw [e1]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem err_nonneg (h : D.Ok ls N R₀ m Nh τ τ₂ cb) : 0 ≤ D.err N R₀ Nh τ τ₂ cb := by
  have h1 : 0 ≤ N R₀ * Nh * τ₂ := mul_nonneg (mul_nonneg (h.Npos _).le h.hNh) h.hτ₂
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith [h.hτ])
    (mul_nonneg (mul_nonneg (norm_nonneg _) h.hcb) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

/-- A step in the slot `false`, for the form of a state. -/
theorem step_f (h : D.Ok ls N R₀ m Nh τ τ₂ cb) {t : 𝓛} {w u h' : List 𝓛} (hw : (t :: w).Sublist (ls false))
    (hu : u.Sublist (ls true)) (hlt : ∀ t' w', u = t' :: w' → D.rk t' < D.rk t) (hm : h'.length < m)
    (hh : ∀ t' ∈ h', t' ∈ ls false ∨ t' ∈ ls true) :
    ‖D.st (t :: w) u h' - (D.st w u (t :: h') + D.near false t w u h')‖ ≤ D.err N R₀ Nh τ τ₂ cb :=
  step h (s := false) hw hu hlt hm hh

/-- A step in the slot `true`, for the form of a state. -/
theorem step_t (h : D.Ok ls N R₀ m Nh τ τ₂ cb) {t : 𝓛} {w u h' : List 𝓛} (hw : (t :: w).Sublist (ls true))
    (hu : u.Sublist (ls false)) (hlt : ∀ t' w', u = t' :: w' → D.rk t' < D.rk t) (hm : h'.length < m)
    (hh : ∀ t' ∈ h', t' ∈ ls false ∨ t' ∈ ls true) :
    ‖D.st u (t :: w) h' - (D.st u w (t :: h') + D.near true t w u h')‖ ≤ D.err N R₀ Nh τ τ₂ cb := by
  have h1 := step h (s := true) hw hu hlt hm hh
  rw [h.swap, h.swap] at h1
  exact h1

theorem mem_grow {t : 𝓛} {h' : List 𝓛} (ht : t ∈ ls false ∨ t ∈ ls true)
    (hh : ∀ t' ∈ h', t' ∈ ls false ∨ t' ∈ ls true) : ∀ t' ∈ t :: h', t' ∈ ls false ∨ t' ∈ ls true := by
  intro t' ht'
  rcases List.mem_cons.1 ht' with h1 | h1
  · rw [h1]
    exact ht
  · exact hh t' h1

/-- **All positive filters can be removed**, one at a time.  The final main term has the whole basic inputs. -/
theorem run_bound (h : D.Ok ls N R₀ m Nh τ τ₂ cb) : ∀ (n : ℕ) (u u' h' : List 𝓛), u.Sublist (ls false) →
    u'.Sublist (ls true) → u.length + u'.length ≤ n → h'.length + (u.length + u'.length) ≤ m →
      (∀ t ∈ h', t ∈ ls false ∨ t ∈ ls true) →
        ‖D.st u u' h' - (D.st [] [] (D.run n u u' h').1 + (D.run n u u' h').2)‖ ≤ n * D.err N R₀ Nh τ τ₂ cb
  | 0, u, u', h', _, _, hn, _, _ => by
      have e1 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have e2 : u' = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [e1, e2, Nat.cast_zero, zero_mul]
      show ‖D.st [] [] h' - (D.st [] [] h' + 0)‖ ≤ 0
      rw [add_zero, sub_self, norm_zero]
  | n + 1, [], [], h', _, _, _, _, _ => by
      show ‖D.st [] [] h' - (D.st [] [] h' + 0)‖ ≤ ((n + 1 : ℕ) : ℝ) * D.err N R₀ Nh τ τ₂ cb
      rw [add_zero, sub_self, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (err_nonneg h)
  | n + 1, t :: w, [], h', hu, hu', hn, hm, hh => by
      rw [List.length_cons] at hn hm
      have h1 := step_f h hu hu' (fun _ _ hc => absurd hc (List.cons_ne_nil _ _).symm) (by omega) hh
      have h2 := run_bound h n w [] (t :: h') ((List.sublist_cons_self t w).trans hu) hu' (by omega)
        (by rw [List.length_cons]; omega) (mem_grow (Or.inl (hu.subset List.mem_cons_self)) hh)
      refine le_trans ?_ (le_of_eq (succ_mul' n (D.err N R₀ Nh τ τ₂ cb)))
      exact chain h1 h2
  | n + 1, [], t :: w, h', hu, hu', hn, hm, hh => by
      rw [List.length_cons] at hn hm
      have h1 := step_t h hu' hu (fun _ _ hc => absurd hc (List.cons_ne_nil _ _).symm) (by omega) hh
      have h2 := run_bound h n [] w (t :: h') hu ((List.sublist_cons_self t w).trans hu') (by omega)
        (by rw [List.length_cons]; omega) (mem_grow (Or.inr (hu'.subset List.mem_cons_self)) hh)
      refine le_trans ?_ (le_of_eq (succ_mul' n (D.err N R₀ Nh τ τ₂ cb)))
      exact chain h1 h2
  | n + 1, t :: w, t' :: w', h', hu, hu', hn, hm, hh => by
      have ht : t ∈ ls false := hu.subset List.mem_cons_self
      have ht' : t' ∈ ls true := hu'.subset List.mem_cons_self
      rw [List.length_cons, List.length_cons] at hn hm
      by_cases hc : D.rk t' < D.rk t
      · have h1 := step_f h hu hu' (fun _ _ he => by
          rw [← (List.cons.inj he).1]
          exact hc) (by omega) hh
        have h2 := run_bound h n w (t' :: w') (t :: h') ((List.sublist_cons_self t w).trans hu) hu'
          (by rw [List.length_cons]; omega) (by rw [List.length_cons, List.length_cons]; omega)
          (mem_grow (Or.inl ht) hh)
        have e : D.run (n + 1) (t :: w) (t' :: w') h' = ((D.run n w (t' :: w') (t :: h')).1,
            D.near false t w (t' :: w') h' + (D.run n w (t' :: w') (t :: h')).2) := if_pos hc
        rw [e]
        refine le_trans ?_ (le_of_eq (succ_mul' n (D.err N R₀ Nh τ τ₂ cb)))
        exact chain h1 h2
      · have hne := h.dist t ht t' ht'
        have h1 := step_t h hu' hu (fun _ _ he => by
          rw [← (List.cons.inj he).1]
          omega) (by omega) hh
        have h2 := run_bound h n (t :: w) w' (t' :: h') hu ((List.sublist_cons_self t' w').trans hu')
          (by rw [List.length_cons]; omega) (by rw [List.length_cons, List.length_cons]; omega)
          (mem_grow (Or.inr ht') hh)
        have e : D.run (n + 1) (t :: w) (t' :: w') h' = ((D.run n (t :: w) w' (t' :: h')).1,
            D.near true t' w' (t :: w) h' + (D.run n (t :: w) w' (t' :: h')).2) := if_neg hc
        rw [e]
        refine le_trans ?_ (le_of_eq (succ_mul' n (D.err N R₀ Nh τ τ₂ cb)))
        exact chain h1 h2

/-! ### Complementary factors -/

/-- The expansion of the factors `1 - Q` of a word: signs and words of positive averages. -/
def sgn : List (𝓛 × Bool) → List (ℂ × List 𝓛)
  | [] => [(1, [])]
  | (t, true) :: w => (sgn w).map fun q => (q.1, t :: q.2)
  | (t, false) :: w => sgn w ++ (sgn w).map fun q => (-q.1, t :: q.2)

theorem sgn_len : ∀ w : List (𝓛 × Bool), (sgn w).length ≤ 2 ^ w.length
  | [] => le_of_eq rfl
  | (t, true) :: w => by
      show ((sgn w).map fun q => (q.1, t :: q.2)).length ≤ 2 ^ (w.length + 1)
      rw [List.length_map, pow_succ]
      have := sgn_len w
      omega
  | (t, false) :: w => by
      show (sgn w ++ (sgn w).map fun q => (-q.1, t :: q.2)).length ≤ 2 ^ (w.length + 1)
      rw [List.length_append, List.length_map, pow_succ]
      have := sgn_len w
      omega

/-- The signs have modulus one, and the words are words of filters of the given word. -/
theorem sgn_mem : ∀ (w : List (𝓛 × Bool)), ∀ q ∈ sgn w, ‖q.1‖ = 1 ∧ q.2.Sublist (w.map Prod.fst)
  | [], q, hq => by
      rw [List.mem_singleton.1 hq]
      exact ⟨norm_one, List.nil_sublist _⟩
  | (t, true) :: w, q, hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨h1, h2⟩ := sgn_mem w q' hq'
      exact ⟨h1, h2.cons_cons t⟩
  | (t, false) :: w, q, hq => by
      rcases List.mem_append.1 hq with h3 | h3
      · obtain ⟨h1, h2⟩ := sgn_mem w q h3
        exact ⟨h1, h2.cons t⟩
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h3
        obtain ⟨h1, h2⟩ := sgn_mem w q' hq'
        exact ⟨(norm_neg q'.1).trans h1, h2.cons_cons t⟩

/-- The history of averages and complements in the slot `s`. -/
def hw (D : Trf X Y 𝓛 𝒱) (s : Bool) (w : List (𝓛 × Bool)) : X :=
  smw (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) D.P (w.map fun q => (fun p => (q.1, p), q.2)) (D.z s)

theorem lsum_map {ι E F : Type*} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F] (T : E →ₗ[ℂ] F)
    (f : ι → E) : ∀ l : List ι, T (l.map f).sum = (l.map fun i => T (f i)).sum
  | [] => map_zero T
  | i :: l => by
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, map_add, lsum_map T f l]

theorem lsum_neg {E : Type*} [AddCommGroup E] (l : List E) : (l.map fun x => -x).sum = -l.sum := by
  induction l with
  | nil => exact neg_zero.symm
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, neg_add]

/-- **The expansion of the complementary factors.** -/
theorem hw_sum (hP : 0 < D.P) (s : Bool) : ∀ w : List (𝓛 × Bool),
    D.hw s w = ((sgn w).map fun q => q.1 • D.hx s q.2).sum
  | [] => by
      show D.z s = (1 : ℂ) • D.z s + 0
      rw [one_smul, add_zero]
  | (t, b) :: w => by
      obtain ⟨A, hA⟩ : ∃ A : X →L[ℂ] X, A = smr (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) D.P (fun p => (t, p)) true := ⟨_, rfl⟩
      have ih := hw_sum hP s w
      have hAs : A (D.hw s w) = ((sgn w).map fun q => q.1 • D.hx s (t :: q.2)).sum := by
        rw [ih]
        refine (lsum_map A.toLinearMap (fun q : ℂ × List 𝓛 => q.1 • D.hx s q.2) (sgn w)).trans ?_
        congr 1
        refine List.map_congr_left fun q _ => ?_
        show A (q.1 • D.hx s q.2) = q.1 • D.hx s (t :: q.2)
        rw [map_smul, hA]
        first
          | done
          | rfl
      cases b with
      | true =>
        have e : D.hw s ((t, true) :: w) = A (D.hw s w) := by
          rw [hA]
          rfl
        rw [e, hAs]
        show _ = (((sgn w).map fun q => (q.1, t :: q.2)).map fun q => q.1 • D.hx s q.2).sum
        rw [List.map_map]
        first
          | done
          | rfl
      | false =>
        have e : D.hw s ((t, false) :: w) = D.hw s w - A (D.hw s w) := by
          rw [hA]
          exact (smr_compl (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) hP (fun p => (t, p)) (D.hw s w)).symm
        rw [e, hAs]
        show _ = ((sgn w ++ (sgn w).map fun q => (-q.1, t :: q.2)).map fun q => q.1 • D.hx s q.2).sum
        rw [List.map_append, List.sum_append, ← ih, List.map_map, sub_eq_add_neg, ← lsum_neg, List.map_map]
        congr 2
        refine List.map_congr_left fun q _ => ?_
        show -(q.1 • D.hx s (t :: q.2)) = (-q.1) • D.hx s (t :: q.2)
        rw [neg_smul]

/-- **Lemma 6.9 (Outgoing filters) at one cell and group.**  The words `wc`, `wd` are the whole histories of the two
slots.  After the expansion of the complementary factors there are at most `2^{|wc|} 2^{|wd|}` terms.  In each of them
the main term is the form of `D_{a,s} S_a`, `S_b` and the whole basic inputs, with a word of at most `|wc| + |wd|` helper
averages, and the defect is a sum of near-band terms of the form (15) with `|p - q| ≤ 2`. -/
theorem lemma_6_9_cell {wc wd : List (𝓛 × Bool)}
    (h : D.Ok (fun s => cond s (wd.map Prod.fst) (wc.map Prod.fst)) N R₀ m Nh τ τ₂ cb) :
    ‖D.G false D.y (D.hw false wc) (D.hw true wd) - ((sgn wc).map fun q => ((sgn wd).map fun q' => q.1 * q'.1 *
        (D.G false (D.hy (D.run (wc.length + wd.length) q.2 q'.2 []).1) (D.z false) (D.z true) +
          (D.run (wc.length + wd.length) q.2 q'.2 []).2)).sum).sum‖ ≤
      2 ^ wc.length * (2 ^ wd.length * ((wc.length + wd.length : ℕ) * D.err N R₀ Nh τ τ₂ cb)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = wc.length + wd.length := ⟨_, rfl⟩
  have hlen : n ≤ m := by
    have h1 := h.len
    have h2 : (wc.map Prod.fst).length + (wd.map Prod.fst).length ≤ m := h1
    rw [List.length_map, List.length_map] at h2
    omega
  have hE : 0 ≤ (n : ℝ) * D.err N R₀ Nh τ τ₂ cb := mul_nonneg (Nat.cast_nonneg _) (err_nonneg h)
  rw [← hn]
  -- the exact expansion
  have e : D.G false D.y (D.hw false wc) (D.hw true wd) =
      ((sgn wc).map fun q => ((sgn wd).map fun q' => q.1 * q'.1 * D.st q.2 q'.2 []).sum).sum := by
    rw [hw_sum h.hP false wc, hw_sum h.hP true wd]
    refine (lsum_map ((D.G false D.y).flip ((sgn wd).map fun q => q.1 • D.hx true q.2).sum)
      (fun q : ℂ × List 𝓛 => q.1 • D.hx false q.2) (sgn wc)).trans ?_
    congr 1
    refine List.map_congr_left fun q _ => ?_
    refine (lsum_map (D.G false D.y (q.1 • D.hx false q.2)) (fun q : ℂ × List 𝓛 => q.1 • D.hx true q.2)
      (sgn wd)).trans ?_
    congr 1
    refine List.map_congr_left fun q' _ => ?_
    show D.G false D.y (q.1 • D.hx false q.2) (q'.1 • D.hx true q'.2) = q.1 * q'.1 * D.st q.2 q'.2 []
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    show q'.1 * (q.1 * D.st q.2 q'.2 []) = q.1 * q'.1 * D.st q.2 q'.2 []
    ring
  rw [e]
  have h1 := list_sum_le (B := 2 ^ wd.length * ((n : ℝ) * D.err N R₀ Nh τ τ₂ cb)) (sgn wc)
    (f := fun q => ((sgn wd).map fun q' => q.1 * q'.1 * D.st q.2 q'.2 []).sum)
    (g := fun q => ((sgn wd).map fun q' => q.1 * q'.1 *
      (D.G false (D.hy (D.run n q.2 q'.2 []).1) (D.z false) (D.z true) + (D.run n q.2 q'.2 []).2)).sum)
    fun q hq => by
      obtain ⟨c1, s1⟩ := sgn_mem wc q hq
      have h2 := list_sum_le (B := (n : ℝ) * D.err N R₀ Nh τ τ₂ cb) (sgn wd)
        (f := fun q' => q.1 * q'.1 * D.st q.2 q'.2 [])
        (g := fun q' => q.1 * q'.1 *
          (D.G false (D.hy (D.run n q.2 q'.2 []).1) (D.z false) (D.z true) + (D.run n q.2 q'.2 []).2))
        fun q' hq' => by
          obtain ⟨c2, s2⟩ := sgn_mem wd q' hq'
          have l1 := s1.length_le
          have l2 := s2.length_le
          rw [List.length_map] at l1 l2
          have h3 := run_bound h n q.2 q'.2 [] s1 s2 (by omega) (by rw [List.length_nil]; omega)
            fun _ ht => absurd ht List.not_mem_nil
          show ‖q.1 * q'.1 * D.st q.2 q'.2 [] - q.1 * q'.1 * (D.st [] [] (D.run n q.2 q'.2 []).1 +
            (D.run n q.2 q'.2 []).2)‖ ≤ (n : ℝ) * D.err N R₀ Nh τ τ₂ cb
          rw [← mul_sub, norm_mul, norm_mul, c1, c2, one_mul, one_mul]
          exact h3
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hE)
      exact_mod_cast sgn_len wd
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hE))
  exact_mod_cast sgn_len wc

end Trf

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Lemma 6.9 (Outgoing filters and near-band defects), pp. 50–52

"At a use of (14), suppose slots `a`, `b` are fixed side states `S_a`, `S_b`, chosen independently of the helper catalog.
Suppose the other two slots have whole arguments `Z_{c,G,s}`, `Z_{d,G,s}` with basic inputs `B_c`, `B_d`.  Expand every
factor `1 - Q` in slots `c`, `d` as the difference of the identity and a positive average.  In each resulting term, all
positive filters on these two slots can be removed, one at a time, by transferring corresponding helper averages to slot
`a`.  The main term at the end is `H_I(D_{a,s} S_a, S_b, B_c, B_d)`, where `D_{a,s}` is a product of helper averages of
length `O(log L)`."

Here the form of the cell is evaluated on the physical parts: the side state `S_a` is a vector function with the helper
private coordinates, `S_b` enters through its class, and the main slots carry vector functions with the main private
coordinates.

* `v4` — the four arguments; `tri` — the form as a trilinear map; `tri_ex` — it exists;
* `fl_two`, `fl_pair` — a test with normalized spectators bounds the form with arbitrary spectators;
* `Trf.Pre` — the hypotheses on the projections and masks; `Trf.Phys` — the physical tests given by the main and helper
  closures (Lemma 6.7) and by Lemma 6.1;
* `Trf.ok_of` — they give the hypotheses `Trf.Ok`; **`Trf.lemma_6_9`** — the statement at one cell and group.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open MeasureTheory Finset
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open LocalFit (FF Opp L2 cls perm01)

noncomputable section

/-- The normalized classes on a cell. -/
abbrev L2c : Type := ↥(Lp ℂ 2 ν0)

/-! ### Four arguments -/

/-- `p` in the slot `a`, `r` in the slot `i`, `s` in the slot `j`, and `q` in the remaining slot. -/
def v4 (a i j : Fin 4) (q p r s : L2c) (k : Fin 4) : L2c :=
  if k = a then p else if k = i then r else if k = j then s else q

section V4

variable {a i j : Fin 4} {q p r s : L2c}

theorem v4_at_a : v4 a i j q p r s a = p := by
  unfold v4
  exact if_pos rfl

theorem v4_at_i (hia : i ≠ a) : v4 a i j q p r s i = r := by
  unfold v4
  rw [if_neg hia, if_pos rfl]

theorem v4_at_j (hja : j ≠ a) (hji : j ≠ i) : v4 a i j q p r s j = s := by
  unfold v4
  rw [if_neg hja, if_neg hji, if_pos rfl]

theorem v4_at_o {o : Fin 4} (hoa : o ≠ a) (hoi : o ≠ i) (hoj : o ≠ j) : v4 a i j q p r s o = q := by
  unfold v4
  rw [if_neg hoa, if_neg hoi, if_neg hoj]

theorem v4_a : v4 a i j q p r s = Function.update (v4 a i j q 0 r s) a p := by
  funext k
  rw [Function.update_apply]
  unfold v4
  by_cases h1 : k = a
  · simp only [if_pos h1]
  · simp only [if_neg h1]

theorem v4_i (hia : i ≠ a) : v4 a i j q p r s = Function.update (v4 a i j q p 0 s) i r := by
  funext k
  rw [Function.update_apply]
  unfold v4
  by_cases h2 : k = i
  · have h1 : k ≠ a := fun h => hia (h2.symm.trans h)
    simp only [if_pos h2, if_neg h1]
  · simp only [if_neg h2]

theorem v4_j (hja : j ≠ a) (hji : j ≠ i) : v4 a i j q p r s = Function.update (v4 a i j q p r 0) j s := by
  funext k
  rw [Function.update_apply]
  unfold v4
  by_cases h3 : k = j
  · have h1 : k ≠ a := fun h => hja (h3.symm.trans h)
    have h2 : k ≠ i := fun h => hji (h3.symm.trans h)
    simp only [if_pos h3, if_neg h1, if_neg h2]
  · simp only [if_neg h3]

theorem v4_swap (hij : i ≠ j) : v4 a i j q p r s = v4 a j i q p s r := by
  funext k
  unfold v4
  by_cases h1 : k = a
  · simp only [if_pos h1]
  · simp only [if_neg h1]
    by_cases h2 : k = i
    · have h3 : k ≠ j := fun h => hij (h2.symm.trans h)
      simp only [if_pos h2, if_neg h3]
    · by_cases h3 : k = j
      · simp only [if_neg h2, if_pos h3]
      · simp only [if_neg h2, if_neg h3]

end V4

/-! ### The trilinear form -/

section Tri

variable {F : (Fin 4 → L2c) → ℂ} {a i j : Fin 4} {q : L2c}

theorem va (hF : Four F) (p r s : L2c) : F (v4 a i j q p r s) = hF.lin (v4 a i j q 0 r s) a p := by
  rw [hF.lin_apply, ← v4_a]

theorem vi (hF : Four F) (hia : i ≠ a) (p r s : L2c) : F (v4 a i j q p r s) = hF.lin (v4 a i j q p 0 s) i r := by
  rw [hF.lin_apply, ← v4_i hia]

theorem vj (hF : Four F) (hja : j ≠ a) (hji : j ≠ i) (p r s : L2c) :
    F (v4 a i j q p r s) = hF.lin (v4 a i j q p r 0) j s := by
  rw [hF.lin_apply, ← v4_j hja hji]

/-- **The form as a trilinear map** of the vector functions in the slots `a`, `i`, `j`. -/
def tri (hF : Four F) {Qx Qy : Type*} (q : L2c) (hia : i ≠ a) (hja : j ≠ a) (hji : j ≠ i) :
    Vec Qy →ₗ[ℂ] Vec Qx →ₗ[ℂ] Vec Qx →ₗ[ℂ] ℂ where
  toFun y := LinearMap.mk₂ ℂ (fun u φ => F (v4 a i j q (crd y none) (crd u none) (crd φ none)))
    (fun u u' φ => by
      rw [vi hF hia, vi hF hia (crd y none) (crd u none), vi hF hia (crd y none) (crd u' none), crd_add, map_add])
    (fun c u φ => by
      rw [vi hF hia, vi hF hia (crd y none) (crd u none), crd_smul, map_smul])
    (fun u φ φ' => by
      rw [vj hF hja hji, vj hF hja hji (crd y none) (crd u none) (crd φ none),
        vj hF hja hji (crd y none) (crd u none) (crd φ' none), crd_add, map_add])
    (fun c u φ => by
      rw [vj hF hja hji, vj hF hja hji (crd y none) (crd u none) (crd φ none), crd_smul, map_smul])
  map_add' y y' := LinearMap.ext fun u => LinearMap.ext fun φ => by
    show F (v4 a i j q (crd (y + y') none) (crd u none) (crd φ none)) =
      F (v4 a i j q (crd y none) (crd u none) (crd φ none)) + F (v4 a i j q (crd y' none) (crd u none) (crd φ none))
    rw [va hF, va hF (crd y none), va hF (crd y' none), crd_add, map_add]
  map_smul' c y := LinearMap.ext fun u => LinearMap.ext fun φ => by
    show F (v4 a i j q (crd (c • y) none) (crd u none) (crd φ none)) =
      c • F (v4 a i j q (crd y none) (crd u none) (crd φ none))
    rw [va hF, va hF (crd y none), crd_smul, map_smul]

end Tri

section Form

variable {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ}

theorem fl_four (hr : 0 < r) (hw : Admissible a r D₀ W) : Four (fl a r W) :=
  ⟨fun x l y y' => fl_sub hr hw x l y y', fun x l c y => fl_smul hr hw x l c y⟩

theorem not_ne {sl : Bool → Fin 4} (h : sl false ≠ sl true) (s : Bool) : sl (!s) ≠ sl s := by
  cases s with
  | false => exact h.symm
  | true => exact h

/-- **The form of the transfer exists** as a trilinear map in each of the two orders of the slots `c`, `d`. -/
theorem tri_ex (hr : 0 < r) (hw : Admissible a r D₀ W) {Qx Qy : Type*} {sl : Bool → Fin 4} {sa : Fin 4} (q : L2c)
    (h1 : ∀ s, sl s ≠ sa) (h2 : sl false ≠ sl true) :
    ∃ G : Bool → Vec Qy →ₗ[ℂ] Vec Qx →ₗ[ℂ] Vec Qx →ₗ[ℂ] ℂ, ∀ s y u φ,
      G s y u φ = fl a r W (v4 sa (sl s) (sl (!s)) q (crd y none) (crd u none) (crd φ none)) :=
  ⟨fun s => tri (fl_four hr hw) q (h1 s) (h1 (!s)) (not_ne h2 s), fun _ _ _ _ => rfl⟩

/-- A test with normalized spectators bounds the form with arbitrary spectators. -/
theorem fl_two (hr : 0 < r) (hw : Admissible a r D₀ W) {B : ℝ} (σ : Equiv.Perm (Fin 4)) (yv : Fin 4 → L2c)
    {f f' : ℝ → ℂ} (hf : L2 a r f) (hf' : L2 a r f') (e0 : yv (σ 0) = cls (nrm a r f))
    (e1 : yv (σ 1) = cls (nrm a r f')) (h : ∀ u u' : ℝ → ℂ, Opp a r D₀ W u u' → ‖FF r W σ f f' u u'‖ ≤ B) :
    ‖fl a r W yv‖ ≤ B * (‖yv (σ 2)‖ * ‖yv (σ 3)‖) := by
  refine fl_scale hr hw σ yv fun p q hp hq => ?_
  have k1 := FF_class hr hw σ (lft_l2 (a := a) hr (cls (nrm a r f))) hf (lft_l2 hr (cls (nrm a r f')))
    (lft_l2 hr p) (lft_l2 hr q) (cls_lft hr (cls (nrm a r f)))
  have k2 := FF_class₂ hr hw σ hf (lft_l2 (a := a) hr (cls (nrm a r f'))) hf' (lft_l2 hr p) (lft_l2 hr q)
    (cls_lft hr (cls (nrm a r f')))
  rw [e0, e1, k1, k2]
  exact h _ _ (opp_lft hr hw hp hq)

theorem erase4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (univ.erase c).erase d = ({a, b} : Finset (Fin 4)) := by decide

/-- **The tested pair in the slots `e₀`, `e₁`**; the bound has the norms of the other two arguments. -/
theorem fl_pair (hr : 0 < r) (hw : Admissible a r D₀ W) {B : ℝ} {e0 e1 e2 e3 : Fin 4} (h01 : e0 ≠ e1)
    (h02 : e0 ≠ e2) (h03 : e0 ≠ e3) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) (yv : Fin 4 → L2c)
    {f f' : ℝ → ℂ} (hf : L2 a r f) (hf' : L2 a r f') (h0 : yv e0 = cls (nrm a r f)) (h1 : yv e1 = cls (nrm a r f'))
    (h : ∀ σ : Equiv.Perm (Fin 4), σ 0 = e0 → σ 1 = e1 → ∀ u u' : ℝ → ℂ, Opp a r D₀ W u u' →
      ‖FF r W σ f f' u u'‖ ≤ B) : ‖fl a r W yv‖ ≤ B * (‖yv e2‖ * ‖yv e3‖) := by
  obtain ⟨σ, hσ0, hσ1⟩ := perm01 h01
  have k := fl_two hr hw σ yv hf hf' (by rw [hσ0]; exact h0) (by rw [hσ1]; exact h1) (h σ hσ0 hσ1)
  have e : ‖yv (σ 2)‖ * ‖yv (σ 3)‖ = ‖yv e2‖ * ‖yv e3‖ := by
    rw [← oth_two yv σ, hσ0, hσ1]
    unfold oth
    rw [erase4 e2 e3 e0 e1 h23 h02.symm h12.symm h03.symm h13.symm h01, prod_pair h23]
  rw [e] at k
  exact k

end Form

/-! ### The hypotheses -/

namespace Trf

variable {Qx Qy 𝓛 𝒱 : Type*}

/-- **The hypotheses on the projections and the masks**, as in `Trf.Ok`. -/
structure Pre (D : Trf (Vec Qx) (Vec Qy) 𝓛 𝒱) (ls : Bool → List 𝓛) (N : ℕ → ℝ) (R₀ m : ℕ) (Nh τ τ₂ : ℝ) : Prop where
  hP : 0 < D.P
  cx : ∀ s, Ctr fun f : 𝓛 × ℕ => D.Q s f.1 f.2
  cy : Ctr fun f : 𝓛 × ℕ => D.K f.1 f.2
  Npos : ∀ ρ, 0 < N ρ
  Nmono : Monotone N
  hNh : 0 ≤ Nh
  hτ : 0 ≤ τ
  hτ₂ : 0 ≤ τ₂
  one : ∀ s, ∀ t ∈ ls s, 1 ≤ D.rk t
  top : ∀ s, ∀ t ∈ ls s, D.rk t ≤ R₀
  dist : ∀ t ∈ ls false, ∀ t' ∈ ls true, D.rk t ≠ D.rk t'
  len : (ls false).length + (ls true).length ≤ m
  maskV : ∀ s, ∀ t ∈ ls s, ∀ p, D.Mk t p ⊆ D.V
  mono : ∀ t p p', p ≤ p' → D.Mk t p ⊆ D.Mk t p'
  nbr : ∀ s, ∀ t ∈ ls s, ∀ p, p + 1 < D.P → ∀ w ∈ D.Mk t p, ∀ v ∈ D.V, D.d v w ≤ 1 → v ∈ D.Mk t (p + 1)
  src : ∀ s, ∀ t ∈ ls s, ∀ p < D.P, ∀ x : Vec Qx,
    Dom {φ | ∃ ρ ≤ D.rk t, ∃ v ∈ D.Mk t p, φ ∈ D.So s ρ v} (N (D.rk t) * ‖x‖) (D.Q s t p x)
  base : ∀ s, Dom {φ | ∃ v ∈ D.V, φ ∈ D.So s 0 v} (N 0 * ‖D.z s‖) (D.z s)
  hsrc : ∀ s, ∀ t ∈ ls s, ∀ p < D.P, ∀ y : Vec Qy,
    Dom {ψ | ∃ v ∈ D.Mk t p, ψ ∈ D.Ho v} (Nh * ‖y‖) (D.K t p y)

/-- **The physical tests.**  The form is that of the cell `[a, a + r)`, with the side state in the slot `sa`, the class
`sbv` of `S_b` in the slot `sb`, and the two main slots `sl false`, `sl true`.  `mt` is the main test (13) for the
histories of the slots `c`, `d`; `ht` is the helper test on the side state; `mm` is Lemma 6.1 for a main source and a
helper source with separated tags.  All of them are stated with normalized spectators, as in `Closure.Tested`. -/
structure Phys (D : Trf (Vec Qx) (Vec Qy) 𝓛 𝒱) (ls : Bool → List 𝓛) (N : ℕ → ℝ) (R₀ m : ℕ) (a r D₀ : ℝ)
    (W : ℝ → ℝ → ℂ) (sl : Bool → Fin 4) (sa sb : Fin 4) (sbv : L2c) (τ τ₂ : ℝ) : Prop where
  hr : 0 < r
  hw : Admissible a r D₀ W
  dab : sa ≠ sb
  dsa : ∀ s, sl s ≠ sa
  dsb : ∀ s, sl s ≠ sb
  dft : sl false ≠ sl true
  form : ∀ s y u φ, D.G s y u φ = fl a r W (v4 sa (sl s) (sl (!s)) sbv (crd y none) (crd u none) (crd φ none))
  mt : ∀ s t w, (t :: w).Sublist (ls s) → ∀ p < D.P, ∀ v, Pick D.P (lt w) v → ∀ ρ < D.rk t, ∀ a' ∈ D.Mk t p,
    ∀ φ ∈ D.So (!s) ρ a', ∃ F : ℝ → ℂ, L2 a r F ∧ crd φ none = cls (nrm a r F) ∧
      ∀ σ : Equiv.Perm (Fin 4), σ 0 = sl (!s) → σ 1 = sl s → ∀ u u' : ℝ → ℂ, Opp a r D₀ W u u' →
        ‖FF r W σ F (lft a r (crd (ltr (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) (t, p) false
          (act (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) v (D.z s))) none)) u u'‖ ≤ τ / N (D.rk t - 1) * ‖D.z s‖
  ht : ∀ s, ∀ t ∈ ls s, ∀ h : List 𝓛, h.length < m → (∀ t' ∈ h, t' ∈ ls false ∨ t' ∈ ls true) → ∀ p < D.P,
    ∀ v, Pick D.P (lt h) v → ∀ ρ ≤ D.rk t, ∀ a' ∈ D.Mk t p, ∀ φ ∈ D.So s ρ a', ∃ F : ℝ → ℂ, L2 a r F ∧
      crd φ none = cls (nrm a r F) ∧ ∀ σ : Equiv.Perm (Fin 4), σ 0 = sl s → σ 1 = sa → ∀ u u' : ℝ → ℂ,
        Opp a r D₀ W u u' → ‖FF r W σ F (lft a r (crd (ltr (fun f : 𝓛 × ℕ => D.K f.1 f.2) (t, p) false
          (act (fun f : 𝓛 × ℕ => D.K f.1 f.2) v D.y)) none)) u u'‖ ≤ τ / N R₀ * ‖D.y‖
  mm : ∀ s ρ a₁ a₂, 1 < D.d a₁ a₂ → ∀ φ ∈ D.So (!s) ρ a₁, ∀ ψ ∈ D.Ho a₂, ∃ F F' : ℝ → ℂ, L2 a r F ∧ L2 a r F' ∧
    crd φ none = cls (nrm a r F) ∧ crd ψ none = cls (nrm a r F') ∧ ∀ σ : Equiv.Perm (Fin 4), σ 0 = sl (!s) →
      σ 1 = sa → ∀ u u' : ℝ → ℂ, Opp a r D₀ W u u' → ‖FF r W σ F F' u u'‖ ≤ τ₂

variable {D : Trf (Vec Qx) (Vec Qy) 𝓛 𝒱} {ls : Bool → List 𝓛} {N : ℕ → ℝ} {R₀ m : ℕ} {Nh τ τ₂ a r D₀ : ℝ}
  {W : ℝ → ℝ → ℂ} {sl : Bool → Fin 4} {sa sb : Fin 4} {sbv : L2c}

/-- **The physical tests give the hypotheses of the transfer.** -/
theorem ok_of (h0 : D.Pre ls N R₀ m Nh τ τ₂) (hP : D.Phys ls N R₀ m a r D₀ W sl sa sb sbv τ τ₂) :
    D.Ok ls N R₀ m Nh τ τ₂ ‖sbv‖ := by
  have nd := not_ne hP.dft
  exact
    { hP := h0.hP
      swap := fun y u φ => by
        rw [hP.form, hP.form]
        exact congrArg (fl a r W) (v4_swap hP.dft.symm)
      cx := h0.cx
      cy := h0.cy
      Npos := h0.Npos
      Nmono := h0.Nmono
      hNh := h0.hNh
      hτ := h0.hτ
      hτ₂ := h0.hτ₂
      hcb := norm_nonneg _
      one := h0.one
      top := h0.top
      dist := h0.dist
      len := h0.len
      maskV := h0.maskV
      mono := h0.mono
      nbr := h0.nbr
      src := h0.src
      base := h0.base
      hsrc := h0.hsrc
      mtest := by
        intro s t w hw p hp v hv ρ hρ a' ha φ hφ y
        obtain ⟨F, hF, eF, hT⟩ := hP.mt s t w hw p hp v hv ρ hρ a' ha φ hφ
        obtain ⟨R, hR⟩ : ∃ R, R = ltr (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) (t, p) false
            (act (fun f : 𝓛 × ℕ => D.Q s f.1 f.2) v (D.z s)) := ⟨_, rfl⟩
        rw [← hR] at hT ⊢
        rw [hP.form]
        have hB : 0 ≤ τ / N (D.rk t - 1) * ‖D.z s‖ := mul_nonneg (div_nonneg h0.hτ (h0.Npos _).le) (norm_nonneg _)
        have k := fl_pair hP.hr hP.hw (e0 := sl (!s)) (e1 := sl s) (e2 := sa) (e3 := sb) (nd s) (hP.dsa (!s))
          (hP.dsb (!s)) (hP.dsa s) (hP.dsb s) hP.dab
          (v4 sa (sl s) (sl (!s)) sbv (crd y none) (crd R none) (crd φ none)) hF (lft_l2 hP.hr (crd R none))
          (by rw [v4_at_j (hP.dsa (!s)) (nd s)]; exact eF)
          (by rw [v4_at_i (hP.dsa s)]; exact (cls_lft hP.hr _).symm) hT
        rw [v4_at_a, v4_at_o hP.dab.symm (hP.dsb s).symm (hP.dsb (!s)).symm] at k
        exact k.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (crd_norm y none) (norm_nonneg _)) hB)
      htest := by
        intro s t ht h' hm hh p hp v hv ρ hρ a' ha φ hφ x
        obtain ⟨F, hF, eF, hT⟩ := hP.ht s t ht h' hm hh p hp v hv ρ hρ a' ha φ hφ
        obtain ⟨R, hR⟩ : ∃ R, R = ltr (fun f : 𝓛 × ℕ => D.K f.1 f.2) (t, p) false
            (act (fun f : 𝓛 × ℕ => D.K f.1 f.2) v D.y) := ⟨_, rfl⟩
        rw [← hR] at hT ⊢
        rw [hP.form]
        have hB : 0 ≤ τ / N R₀ * ‖D.y‖ := mul_nonneg (div_nonneg h0.hτ (h0.Npos _).le) (norm_nonneg _)
        have k := fl_pair hP.hr hP.hw (e0 := sl s) (e1 := sa) (e2 := sl (!s)) (e3 := sb) (hP.dsa s) (nd s).symm
          (hP.dsb s) (hP.dsa (!s)).symm hP.dab (hP.dsb (!s))
          (v4 sa (sl s) (sl (!s)) sbv (crd R none) (crd φ none) (crd x none)) hF (lft_l2 hP.hr (crd R none))
          (by rw [v4_at_i (hP.dsa s)]; exact eF) (by rw [v4_at_a]; exact (cls_lft hP.hr _).symm) hT
        rw [v4_at_j (hP.dsa (!s)) (nd s), v4_at_o hP.dab.symm (hP.dsb s).symm (hP.dsb (!s)).symm] at k
        exact k.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (crd_norm x none) (norm_nonneg _)) hB)
      mis := by
        intro s ρ a₁ a₂ hd φ hφ ψ hψ x
        obtain ⟨F, F', hF, hF', eF, eF', hT⟩ := hP.mm s ρ a₁ a₂ hd φ hφ ψ hψ
        rw [hP.form]
        have k := fl_pair hP.hr hP.hw (e0 := sl (!s)) (e1 := sa) (e2 := sl s) (e3 := sb) (hP.dsa (!s)) (nd s)
          (hP.dsb (!s)) (hP.dsa s).symm hP.dab (hP.dsb s)
          (v4 sa (sl s) (sl (!s)) sbv (crd ψ none) (crd x none) (crd φ none)) hF hF'
          (by rw [v4_at_j (hP.dsa (!s)) (nd s)]; exact eF) (by rw [v4_at_a]; exact eF') hT
        rw [v4_at_i (hP.dsa s), v4_at_o hP.dab.symm (hP.dsb s).symm (hP.dsb (!s)).symm] at k
        exact k.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (crd_norm x none) (norm_nonneg _))
          h0.hτ₂) }

/-- **Lemma 6.9 (Outgoing filters and near-band defects)** at one cell and group.  `wc`, `wd` are the whole histories of
the slots `c`, `d` (projections and complements, the outermost first).  After the expansion of the complementary
factors, every term is the main term `H_I(D_{a,s} S_a, S_b, B_c, B_d)` with a word `D_{a,s}` of at most `|wc| + |wd|`
helper averages, plus the retained near-band defects (15) with `|p - q| ≤ 2`; the discarded far bands cost at most
`(P + 1)² (8τ₃ + 4 N_{R₀} N_h τ₂) ‖S_a‖ ‖S_b‖ ‖B_c‖ ‖B_d‖` per step. -/
theorem lemma_6_9 {wc wd : List (𝓛 × Bool)}
    (h0 : D.Pre (fun s => cond s (wd.map Prod.fst) (wc.map Prod.fst)) N R₀ m Nh τ τ₂)
    (hP : D.Phys (fun s => cond s (wd.map Prod.fst) (wc.map Prod.fst)) N R₀ m a r D₀ W sl sa sb sbv τ τ₂) :
    ‖D.G false D.y (D.hw false wc) (D.hw true wd) - ((sgn wc).map fun q => ((sgn wd).map fun q' => q.1 * q'.1 *
        (D.G false (D.hy (D.run (wc.length + wd.length) q.2 q'.2 []).1) (D.z false) (D.z true) +
          (D.run (wc.length + wd.length) q.2 q'.2 []).2)).sum).sum‖ ≤
      2 ^ wc.length * (2 ^ wd.length * ((wc.length + wd.length : ℕ) * D.err N R₀ Nh τ τ₂ ‖sbv‖)) :=
  lemma_6_9_cell (ok_of h0 hP)

end Trf

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Lemma 6.9 (pp. 48, 50): the helper closure and the names of its histories

"There is also a helper rank `L + 5`, constructed after the side states in Section 7 are fixed.  Its sources are main
columns only.  Its additional bases are the whole side states."

* `ltr_comp`, `act_comp`, `pick_map`, `smw_comp` — histories indexed by targets and pads, or by filters;
* `lb`, `Dat.hsl`, `Dat.hvx`, `Dat.hph`, `Dat.hI` — all main columns at a cell as one family of old columns;
* `Dat.hclo` — the helper closure: one new rank, and all positive words of at most `m` filters on the side states;
* `hclo_ok`, **`helper_closed`** — Lemma 6.7 applies to it;
* `tn_ex`, `code_ex`, `hname_ex` — every individual helper history has a name;
* `srch_dis` — "each cumulative rank was inserted in exactly one slot at one search split".
-/

namespace TrilinearHilbert.Manuscript.Catalog

open MeasureTheory Finset Quasi
open TagGraph (TagT)
open LocalFit (ca cr cr_pos)
open Separate (IsRes Src)
open scoped Classical

noncomputable section

/-! ### Change of the index of the filters -/

section Comp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {𝓕 𝓖 𝓛 : Type*}

theorem ltr_comp (Pr : 𝓕 → X →L[ℂ] X) (g : 𝓖 → 𝓕) (f : 𝓖) (b : Bool) :
    ltr (fun f => Pr (g f)) f b = ltr Pr (g f) b := by
  cases b with
  | true => rfl
  | false => rfl

theorem act_comp (Pr : 𝓕 → X →L[ℂ] X) (g : 𝓖 → 𝓕) (x : X) : ∀ v : List (𝓖 × Bool),
    act (fun f => Pr (g f)) v x = act Pr (v.map fun q => (g q.1, q.2)) x
  | [] => rfl
  | (f, b) :: v => by
      have h1 : act (fun f => Pr (g f)) ((f, b) :: v) x = ltr (fun f => Pr (g f)) f b (act (fun f => Pr (g f)) v x) :=
        act_cons _ f b v x
      have h2 : act Pr ((g f, b) :: v.map fun q => (g q.1, q.2)) x =
          ltr Pr (g f) b (act Pr (v.map fun q => (g q.1, q.2)) x) := act_cons _ _ _ _ _
      rw [h1, ltr_comp, act_comp Pr g x v]
      exact h2.symm

theorem smw_comp (Pr : 𝓕 → X →L[ℂ] X) (g : 𝓛 → ℕ → 𝓕) (P : ℕ) (x : X) : ∀ w : List (𝓛 × Bool),
    smw (fun f : 𝓛 × ℕ => Pr (g f.1 f.2)) P (w.map fun q => (fun p => (q.1, p), q.2)) x =
      smw Pr P (w.map fun q => (g q.1, q.2)) x
  | [] => rfl
  | (t, b) :: w => by
      have e : smr (fun f : 𝓛 × ℕ => Pr (g f.1 f.2)) P (fun p => (t, p)) b = smr Pr P (g t) b := by
        unfold smr
        congr 1
      show smr (fun f : 𝓛 × ℕ => Pr (g f.1 f.2)) P (fun p => (t, p)) b
          (smw (fun f : 𝓛 × ℕ => Pr (g f.1 f.2)) P (w.map fun q => (fun p => (q.1, p), q.2)) x) =
        smr Pr P (g t) b (smw Pr P (w.map fun q => (g q.1, q.2)) x)
      rw [e, smw_comp Pr g P x w]

theorem pick_map (g : 𝓛 → ℕ → 𝓕) {P : ℕ} : ∀ (w : List 𝓛) (v : List ((𝓛 × ℕ) × Bool)), Pick P (Trf.lt w) v →
    Pick P (w.map fun t => (g t, true)) (v.map fun q => (g q.1.1 q.1.2, q.2))
  | [], v, h => by
      have h1 : v = [] := h
      rw [h1]
      exact (rfl : ([] : List (𝓕 × Bool)) = [])
  | t :: w, v, h => by
      obtain ⟨p, hp, v', hv', hv⟩ := h
      rw [hv]
      exact ⟨p, hp, _, pick_map g w v' hv', rfl⟩

end Comp

/-! ### The main columns as old columns -/

/-- The label at a position of the list; beyond the list, a fixed template at the vertex `v₀`. -/
def lb {𝒱 : Type*} {tg : 𝒱 → TagT} (l : List (Lab tg)) (v₀ : 𝒱) (n : ℕ) : Lab tg :=
  (l[n]?).getD ⟨0, 0, v₀, 0, fun _ => 0⟩

section Labels

variable {𝒱 : Type*} {tg : 𝒱 → TagT} {l : List (Lab tg)} {v₀ : 𝒱}

theorem lb_some {n : ℕ} {c : Lab tg} (h : l[n]? = some c) : lb l v₀ n = c := by
  unfold lb
  rw [h]
  rfl

theorem lb_res (hl : ∀ c ∈ l, IsRes c.res) (n : ℕ) : IsRes (lb l v₀ n).res := by
  rcases h : l[n]? with _ | c
  · have e : lb l v₀ n = ⟨0, 0, v₀, 0, fun _ => 0⟩ := by
      unfold lb
      rw [h]
      rfl
    rw [e]
    exact fun _ => ⟨le_rfl, by norm_num⟩
  · rw [lb_some h]
    exact hl c (List.mem_of_getElem? h)

end Labels

/-- The names of an individual filter: a target and a pad. -/
abbrev Tn (L P Nv : ℕ) : Type := (Fin L × Fin P) ⊕ (Fin Nv × Fin 4 × Fin P)

/-- The names of the helper histories: a base, a positive word, and a target. -/
abbrev HNm (m L P Nv : ℕ) (B : Type) : Type := B × (Fin m → Option (Tn L P Nv)) × Tn L P Nv

theorem code_ex {𝒢 : Type*} {L P Nv : ℕ} (ge : Fin Nv → 𝒢) : ∀ (h : List (Tg 𝒢)) (v : List ((Tg 𝒢 × ℕ) × Bool)),
    (∀ t ∈ h, ∀ p < P, ∃ q : Tn L P Nv, tgn ge q = t ∧ pdn q = p) → Pick P (Trf.lt h) v →
      ∃ c : List (Tn L P Nv), c.length = h.length ∧ v = c.map fun q => ((tgn ge q, pdn q), true)
  | [], _, _, hv => ⟨[], rfl, hv⟩
  | t :: h, v, ht, hv => by
      obtain ⟨p, hp, v', hv', e⟩ := hv
      obtain ⟨c, hc, hc'⟩ := code_ex ge h v' (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht')) hv'
      obtain ⟨q, h1, h2⟩ := ht t List.mem_cons_self p hp
      refine ⟨q :: c, by rw [List.length_cons, List.length_cons, hc], ?_⟩
      rw [e, hc', List.map_cons]
      show ((t, p), true) :: _ = ((tgn ge q, pdn q), true) :: _
      rw [h1, h2]

namespace Dat

variable {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT}

def hsl (S : Dat κ 𝒱 𝒢) (l : List (Lab tg)) (v₀ : 𝒱) : κ ⊕ ℕ → Fin 4
  | .inl k => S.sl k
  | .inr n => (lb l v₀ n).slot

def hvx (S : Dat κ 𝒱 𝒢) (l : List (Lab tg)) (v₀ : 𝒱) : κ ⊕ ℕ → 𝒱
  | .inl k => S.vx k
  | .inr n => (lb l v₀ n).vtx

def hph (S : Dat κ 𝒱 𝒢) (l : List (Lab tg)) (v₀ : 𝒱) : κ ⊕ ℕ → ℝ → ℂ
  | .inl k => S.φ k
  | .inr n => (lb l v₀ n).fn

/-- All main columns at a cell. -/
def hI (S : Dat κ 𝒱 𝒢) (w : List Bool) (l : List (Lab tg)) : Finset (κ ⊕ ℕ) := (S.I w).disjSum (range l.length)

/-- The helper filter with the mask of a main filter. -/
def hfil (S : Dat κ 𝒱 𝒢) (w : List Bool) (i : Fin 4) (t : Tg 𝒢) (p : ℕ) : Fil 𝒱 := ⟨i, 1, (S.fil w i t p).mask⟩

theorem fil_mask (S : Dat κ 𝒱 𝒢) (w : List Bool) (i i' : Fin 4) (t : Tg 𝒢) (p : ℕ) :
    (S.fil w i t p).mask = (S.fil w i' t p).mask := by
  cases t with
  | cum m => rfl
  | ball G j => rfl

/-- The columns of the helper catalog at a cell. -/
def hcel (S : Dat κ 𝒱 𝒢) (w : List Bool) (l : List (Lab tg)) (v₀ : 𝒱) :
    Cell (Vec ((κ ⊕ ℕ) ⊕ ℕ)) (Fil 𝒱) (Lab tg) :=
  mkCell (ca S.a S.r w) (cr S.r w)
    (oldOf (ca S.a S.r w) (cr S.r w) (S.hI w l) (S.hsl l v₀) (S.hvx l v₀) (S.hph l v₀) (lwt S.ε) id)
    (oldOf_finite (ca S.a S.r w) (cr S.r w) (S.hI w l) (S.hsl l v₀) (S.hvx l v₀) (S.hph l v₀) (lwt S.ε) id)

/-- **The helper closure.**  `ys w b` are the side states, in the slots `slb b`. -/
def hclo (S : Dat κ 𝒱 𝒢) (cat : List Bool → List (Lab tg)) (v₀ : 𝒱) (m : ℕ) {Nv : ℕ}
    (ge : List Bool → Fin Nv → 𝒢) {B : Type} (slb : B → Fin 4) (ys : List Bool → B → Vec ((κ ⊕ ℕ) ⊕ ℕ)) :
    Closure (κ ⊕ ℕ) (HNm m S.L S.P Nv B) tg where
  a := S.a
  r := S.r
  old w := oldOf (ca S.a S.r w) (cr S.r w) (S.hI w (cat w)) (S.hsl (cat w) v₀) (S.hvx (cat w) v₀)
    (S.hph (cat w) v₀) (lwt S.ε) id
  fin w := oldOf_finite (ca S.a S.r w) (cr S.r w) (S.hI w (cat w)) (S.hsl (cat w) v₀) (S.hvx (cat w) v₀)
    (S.hph (cat w) v₀) (lwt S.ε) id
  src w i v := {f | ∃ k ∈ S.hI w (cat w), S.hsl (cat w) v₀ k = i ∧ S.hvx (cat w) v₀ k = v ∧ f = S.hph (cat w) v₀ k}
  hist w nm := ⟨S.hfil w (slb nm.1) (tgn (ge w) nm.2.2) (pdn nm.2.2),
    (wdl nm.2.1).map fun q : Tn S.L S.P Nv => (S.hfil w (slb nm.1) (tgn (ge w) q) (pdn q), true), ys w nm.1⟩
  slh nm := slb nm.1
  rkh _ := 1
  Act := S.Act
  vis := S.V

section Helper

variable {S : Dat κ 𝒱 𝒢} {g Hh : ℕ}

/-- Every member of the family of main columns is an admissible source. -/
theorem hsrcs (hs : ∀ k, Src g Hh (tg (S.vx k)).2 (S.sl k) (S.φ k)) {l : List (Lab tg)} (hl : ∀ c ∈ l, IsRes c.res)
    (v₀ : 𝒱) : ∀ k, Src g Hh (tg (S.hvx l v₀ k)).2 (S.hsl l v₀ k) (S.hph l v₀ k)
  | .inl k => hs k
  | .inr n => Or.inr ⟨(lb l v₀ n).β, (lb l v₀ n).res, lb_res hl n, rfl⟩

theorem hclo_ok {u₀ : Fin 4} {M Nv : ℕ} {D₀ Dn n₀ Z₀ Hm : ℝ} (h : S.Ok tg u₀ g Hh M Nv D₀ Dn n₀ Z₀ Hm)
    {cat : List Bool → List (Lab tg)} (hcat : ∀ w, ∀ c ∈ cat w, IsRes c.res) (v₀ : 𝒱) (m : ℕ)
    (ge : List Bool → Fin Nv → 𝒢) {B : Type} (slb : B → Fin 4) {ys : List Bool → B → Vec ((κ ⊕ ℕ) ⊕ ℕ)}
    (hy : ∀ w b, ys w b ∈ Fre (κ ⊕ ℕ) 0) : (S.hclo cat v₀ m ge slb ys).Ok g Hh M 1 m where
  hr := h.hr
  tags := h.tags
  fresh w f x hx := oldOf_fre (ca S.a S.r w) (cr S.r w) (S.hI w (cat w)) (S.hsl (cat w) v₀) (S.hvx (cat w) v₀)
    (S.hph (cat w) v₀) (lwt S.ε) id f x hx
  srcs := by
    rintro w i v f ⟨k, _, rfl, rfl, rfl⟩
    exact hsrcs h.srcs (hcat w) v₀ k
  base w nm := hy w nm.1
  slot _ _ := rfl
  rank _ _ := rfl
  one _ := le_rfl
  top _ := le_rfl
  word w nm := by
    show ((wdl nm.2.1).map fun q : Tn S.L S.P Nv =>
      (S.hfil w (slb nm.1) (tgn (ge w) q) (pdn q), true)).length ≤ m
    rw [List.length_map]
    exact wdl_len nm.2.1
  act := h.act
  vmono := h.vmono
  vmask w nm := S.fil_sub (h.bsub w) (slb nm.1) (tgn (ge w) nm.2.2) (pdn nm.2.2)

/-- Every individual filter of a valid target has a name. -/
theorem tn_ex {Nv : ℕ} {ge : Fin Nv → 𝒢} {w : List Bool} (hge : ∀ G ∈ S.gr w, ∃ i, ge i = G) (l : List (Lab tg))
    {t : Tg 𝒢} (ht : (S.loc w l).val t) {p : ℕ} (hp : p < S.P) :
    ∃ q : Tn S.L S.P Nv, tgn ge q = t ∧ pdn q = p := by
  cases t with
  | cum m =>
    obtain ⟨h1, h2⟩ : 1 ≤ m ∧ m ≤ S.L := ht
    refine ⟨.inl (⟨m - 1, by omega⟩, ⟨p, hp⟩), ?_, rfl⟩
    show Tg.cum (m - 1 + 1) = Tg.cum m
    rw [Nat.sub_add_cancel h1]
  | ball G j =>
    obtain ⟨h1, h2⟩ : G ∈ S.gr w ∧ j < 4 := ht
    obtain ⟨i, hi⟩ := hge G h1
    refine ⟨.inr (i, ⟨j, h2⟩, ⟨p, hp⟩), ?_, rfl⟩
    show Tg.ball (ge i) j = Tg.ball G j
    rw [hi]

/-- **Every individual helper history has a name.** -/
theorem hname_ex (S : Dat κ 𝒱 𝒢) (cat : List Bool → List (Lab tg)) (v₀ : 𝒱) (m : ℕ) {Nv : ℕ}
    (ge : List Bool → Fin Nv → 𝒢) {B : Type} (slb : B → Fin 4) (ys : List Bool → B → Vec ((κ ⊕ ℕ) ⊕ ℕ))
    {w : List Bool} (hge : ∀ G ∈ S.gr w, ∃ i, ge w i = G) (b : B) {t : Tg 𝒢} (ht : (S.loc w (cat w)).val t) {p : ℕ}
    (hp : p < S.P) {h : List (Tg 𝒢)} (hm : h.length ≤ m) (hh : ∀ t' ∈ h, (S.loc w (cat w)).val t')
    {v : List ((Tg 𝒢 × ℕ) × Bool)} (hv : Pick S.P (Trf.lt h) v) :
    ∃ nm : HNm m S.L S.P Nv B, (S.hclo cat v₀ m ge slb ys).hist w nm =
      ⟨S.hfil w (slb b) t p, v.map fun q => (S.hfil w (slb b) q.1.1 q.1.2, q.2), ys w b⟩ := by
  obtain ⟨c, hc, hvc⟩ := code_ex (L := S.L) (ge w) h v (fun t' ht' p' hp' => tn_ex hge (cat w) (hh t' ht') hp') hv
  obtain ⟨f, hf⟩ := wdl_surj m c (by
    rw [hc]
    exact hm)
  obtain ⟨q, h1, h2⟩ := tn_ex hge (cat w) ht hp
  have hw : ((wdl f).map fun q : Tn S.L S.P Nv => (S.hfil w (slb b) (tgn (ge w) q) (pdn q), true)) =
      v.map fun q => (S.hfil w (slb b) q.1.1 q.1.2, q.2) := by
    rw [hf, hvc, List.map_map]
    first
      | done
      | rfl
  refine ⟨(b, f, q), ?_⟩
  show (⟨S.hfil w (slb b) (tgn (ge w) q) (pdn q), (wdl f).map fun q : Tn S.L S.P Nv =>
    (S.hfil w (slb b) (tgn (ge w) q) (pdn q), true), ys w b⟩ : Hist (Vec ((κ ⊕ ℕ) ⊕ ℕ)) (Fil 𝒱)) = _
  rw [hw, h1, h2]

end Helper

end Dat

/-- **The helper closure can be performed** with a quasi-polynomial count: Lemma 6.7 with the count `n₀` of all main
columns as the initial count, and one new rank. -/
theorem helper_closed {g : ℕ} (hg : 5 ≤ g) (D₀ : ℝ) (K₀ : ℕ) : ∃ K : ℕ, ∀ {κ 𝒱 𝒢 B : Type} [Fintype B] [Nonempty B]
    {tg : 𝒱 → TagT} (S : Dat κ 𝒱 𝒢) {u₀ : Fin 4} {Hh M Nv m : ℕ} {Dn n₁ Z₀ Hm : ℝ},
    S.Ok tg u₀ g Hh M Nv D₀ Dn n₁ Z₀ Hm → ∀ {cat : List Bool → List (Lab tg)}, (∀ w, ∀ c ∈ cat w, IsRes c.res) →
      ∀ (v₀ : 𝒱) (ge : List Bool → Fin Nv → 𝒢) (slb : B → Fin 4) {ys : List Bool → B → Vec ((κ ⊕ ℕ) ⊕ ℕ)},
        (∀ w b, ys w b ∈ Fre (κ ⊕ ℕ) 0) → ∀ {x τ n₀ : ℝ},
          Sizes K₀ x Dn τ n₀ Hh M 1 m (Fintype.card (HNm m S.L S.P Nv B)) →
            ∃ (nh : ℕ → ℝ) (hcat : List Bool → List (Lab tg)),
              (S.hclo cat v₀ m ge slb ys).Closed D₀ Dn τ n₀ nh hcat ∧ nh 1 ≤ qp K x := by
  obtain ⟨K, hK⟩ := lemma_6_7 hg D₀ K₀
  refine ⟨K, ?_⟩
  intro κ 𝒱 𝒢 B _ _ tg S u₀ Hh M Nv m Dn n₁ Z₀ Hm hS cat hcat v₀ ge slb ys hy x τ n₀ hSz
  haveI : Nonempty 𝒱 := ⟨v₀⟩
  have hL : 0 < S.L := by
    have := hS.hL
    omega
  haveI : Nonempty (HNm m S.L S.P Nv B) :=
    ⟨(Classical.arbitrary B, fun _ => none, Sum.inl (⟨0, hL⟩, ⟨0, hS.hP⟩))⟩
  exact hK (S.hclo cat v₀ m ge slb ys) (Dat.hclo_ok hS hcat v₀ m ge slb hy) hSz

/-! ### The ranks of a leaf -/

theorem addl_mem {B : Fin 4 → List (ℕ × Bool)} {c l : Fin 4} {q q' : ℕ × Bool} (h : q' ∈ addl B c q l) :
    (q' = q ∧ l = c) ∨ q' ∈ B l := by
  by_cases hl : l = c
  · rw [hl, addl_self] at h
    rcases List.mem_cons.1 h with h1 | h1
    · exact Or.inl ⟨h1, hl⟩
    · rw [hl]
      exact Or.inr h1
  · rw [addl_ne B hl] at h
    exact Or.inr h

/-- The splits already used lie outside the current range, and different slots have different splits. -/
structure Dis (a b : ℕ) (B : Fin 4 → List (ℕ × Bool)) : Prop where
  out : ∀ l, ∀ q ∈ B l, q.1 < a ∨ b ≤ q.1
  dif : ∀ l l', l ≠ l' → ∀ q ∈ B l, ∀ q' ∈ B l', q.1 ≠ q'.1

theorem Dis.add {a b a' b' m : ℕ} {B : Fin 4 → List (ℕ × Bool)} (h : Dis a b B) (h1 : a ≤ m) (h2 : m < b)
    (ha : a ≤ a') (hb : b' ≤ b) (hm : m < a' ∨ b' ≤ m) (c : Fin 4) (x : Bool) : Dis a' b' (addl B c (m, x)) where
  out l q hq := by
    rcases addl_mem hq with ⟨h3, _⟩ | h3
    · rw [h3]
      exact hm
    · rcases h.out l q h3 with h4 | h4
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  dif l l' hl q hq q' hq' := by
    rcases addl_mem hq with ⟨h3, h4⟩ | h3
    · rcases addl_mem hq' with ⟨_, h6⟩ | h5
      · exact absurd (h4.trans h6.symm) hl
      · have h7 := h.out l' q' h5
        rw [h3]
        show m ≠ q'.1
        omega
    · rcases addl_mem hq' with ⟨h5, _⟩ | h5
      · have h7 := h.out l q h3
        rw [h5]
        show q.1 ≠ m
        omega
      · exact h.dif l l' hl q h3 q' h5

/-- **Different slots of a leaf have different splits.** -/
theorem srch_dis : ∀ (n a b : ℕ) (u : Fin 4) (lo : Option (Fin 4)) (B : Fin 4 → List (ℕ × Bool)), Dis a b B →
    ∀ lf ∈ srch n a b u lo B, ∀ l l', l ≠ l' → ∀ q ∈ lf.wd l, ∀ q' ∈ lf.wd l', q.1 ≠ q'.1
  | 0, a, b, u, lo, B, h, lf, hlf => by
      have e : lf = ⟨a, u, lo, B⟩ := List.mem_singleton.1 hlf
      rw [e]
      exact h.dif
  | n + 1, a, b, u, lo, B, h, lf, hlf => by
      by_cases hab : a < b
      · rw [srch_lt hab] at hlf
        rcases List.mem_append.1 hlf with h1 | h1
        · exact srch_dis n _ _ _ _ _ (h.add (by omega) (by omega) le_rfl (by omega) (Or.inr le_rfl) _ _) lf h1
        · exact srch_dis n _ _ _ _ _ (h.add (by omega) (by omega) (by omega) le_rfl (Or.inl (by omega)) _ _) lf h1
      · rw [srch_ge hab] at hlf
        have e : lf = ⟨a, u, lo, B⟩ := List.mem_singleton.1 hlf
        rw [e]
        exact h.dif

theorem dis_nil (a b : ℕ) : Dis a b fun _ => [] :=
  ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ _ _ _ h => absurd h List.not_mem_nil⟩

end

end TrilinearHilbert.Manuscript.Catalog

/-!
# Lemma 6.9 (pp. 50–52), for the closed catalogs

The main closure of Proposition 6.8 and the helper closure give all hypotheses of `Trf.lemma_6_9` at every actual use of
formula (14).

* `Dat.trf` — the transfer data at a use: the cell `w`, a leaf, a current group `G`, and a side state;
* `Dat.lw` — the whole histories of (14): one ball filter on the cumulative history of the leaf; `lw_zf`;
* `Dat.Use` — a use: both closures are closed, the slots are distinct, and the masks are closed under neighbours;
  `clos_of_path` — Lemma 6.4 (2) gives the latter;
* `Dat.phys_of` — the physical tests hold; `Dat.pre_of` — the hypotheses on the projections and the masks hold;
* **`lemma_6_9_closed`** — Lemma 6.9 at a use, without assumed tests.
-/

namespace TrilinearHilbert.Manuscript.Catalog

open MeasureTheory Finset
open Chart (facC)
open TagGraph (TagT)
open LocalFit (FF Opp ca cr cr_pos)
open Separate (IsRes)
open scoped Classical

noncomputable section

/-- The place of the ball filter of the slot `l` in the insertion order of a leaf. -/
def jj (lf : Leaf) (l : Fin 4) : ℕ := ((Equiv.swap (0 : Fin 4) (third lf.up lf.lo)).symm l).val

/-- **Lemma 6.4 (2) gives the neighbour closure** of the ball masks in the setting of `geo_of_path`. -/
theorem clos_of_path {𝒱 τ : Type*} (p : Mask.PathData τ) (s : ℤ) {V : Set 𝒱} (idx : 𝒱 → ℕ)
    (hV : ∀ v ∈ V, idx v ∈ Icc 1 (p.size s)) (gp : 𝒱 → Mask.GroupData) (col : 𝒱 → ℕ) {G : ℕ × Mask.GroupData}
    (hG : ∃ v ∈ V, G = (col v, gp v)) (hcen : ∀ v ∈ V, Mask.Central p (gp v) s (idx v)) {h : ℝ} (h1 : 1 ≤ h)
    (h2 : h + 1 ≤ p.Hmax) {a v : 𝒱} (ha : Mask.InMask p G.2 h s (idx a)) (hv : v ∈ V)
    (hd : p.d s (p.tag (idx v)) (p.tag (idx a)) ≤ 1) : Mask.InMask p G.2 (h + 1) s (idx v) := by
  obtain ⟨x, hx, rfl⟩ := hG
  refine Mask.mask_neighbor_closure (hcen x hx) h1 h2 ha (hV v hv) ?_
  rw [p.d_symm]
  exact hd

namespace Dat

variable {κ 𝒱 𝒢 : Type*} {tg : 𝒱 → TagT}

/-- **The transfer data** at the cell `w`, for the main columns `l`, the helper columns `hl` and the side state `y`. -/
def trf (S : Dat κ 𝒱 𝒢) (w : List Bool) (l hl : List (Lab tg)) (v₀ : 𝒱) (y : Vec ((κ ⊕ ℕ) ⊕ ℕ)) (sa : Fin 4)
    (sl : Bool → Fin 4) (Gf : Bool → Vec ((κ ⊕ ℕ) ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] ℂ) :
    Trf (Vec (κ ⊕ ℕ)) (Vec ((κ ⊕ ℕ) ⊕ ℕ)) (Tg 𝒢) 𝒱 where
  Q s t p := (S.cel tg w).pr l (S.fil w (sl s) t p)
  K t p := (S.hcel w l v₀).pr hl (S.hfil w sa t p)
  G := Gf
  z s := S.z w (sl s)
  y := y
  P := S.P
  rk := (S.loc w l).trk
  Mk t p := (S.fil w 0 t p).mask
  V := S.V w
  d := S.d w
  So s := (S.loc w l).So (sl s)
  Ho v := {ψ | ∃ ρ, ψ ∈ Cso (ca S.a S.r w) (cr S.r w) (S.hI w l) (S.hsl l v₀) (S.hvx l v₀) (S.hph l v₀) (lwt S.ε) hl
    sa ρ v}

/-- The whole history of (14) in the slot `i`. -/
def lw (lf : Leaf) (G : 𝒢) (i : Fin 4) : List (Tg 𝒢 × Bool) :=
  (.ball G (jj lf i), true) :: (lf.wd i).map fun q => (.cum q.1, q.2)

theorem lw_fst (lf : Leaf) (G : 𝒢) (i : Fin 4) :
    (lw lf G i).map Prod.fst = .ball G (jj lf i) :: (lf.wd i).map fun q => .cum q.1 := by
  unfold lw
  rw [List.map_cons, List.map_map]
  first
    | done
    | rfl

/-- **The whole arguments are those of formula (14).** -/
theorem lw_zf (S : Dat κ 𝒱 𝒢) (w : List Bool) (l hl : List (Lab tg)) (v₀ : 𝒱) (y : Vec ((κ ⊕ ℕ) ⊕ ℕ)) (sa : Fin 4)
    (sl : Bool → Fin 4) (Gf : Bool → Vec ((κ ⊕ ℕ) ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] ℂ) (lf : Leaf)
    (G : 𝒢) (s : Bool) :
    (S.trf w l hl v₀ y sa sl Gf).hw s (lw lf G (sl s)) = (S.loc w l).zf lf G (sl s) := by
  have h1 := smw_comp ((S.cel tg w).pr l) (S.fil w (sl s)) S.P (S.z w (sl s)) (lw lf G (sl s))
  have h2 : (S.trf w l hl v₀ y sa sl Gf).hw s (lw lf G (sl s)) =
      smw ((S.cel tg w).pr l) S.P ((lw lf G (sl s)).map fun q => (S.fil w (sl s) q.1, q.2)) (S.z w (sl s)) := h1
  have h3 : ((lf.wd (sl s)).map fun q : ℕ × Bool => ((.cum q.1 : Tg 𝒢), q.2)).map
      (fun q => (S.fil w (sl s) q.1, q.2)) = (S.loc w l).wr (sl s) (lf.wd (sl s)) := by
    rw [S.wr_eq, List.map_map]
    first
      | done
      | rfl
  rw [h2]
  show smr ((S.cel tg w).pr l) S.P (S.fil w (sl s) (.ball G (jj lf (sl s)))) true (smw ((S.cel tg w).pr l) S.P
    (((lf.wd (sl s)).map fun q : ℕ × Bool => ((.cum q.1 : Tg 𝒢), q.2)).map fun q => (S.fil w (sl s) q.1, q.2))
      (S.z w (sl s))) = _
  rw [h3]
  rfl

/-- **An actual use** of a term of (14), with the slots `sl false`, `sl true` to be cleared and the side states in the
slots `slb b` and `sb`. -/
structure Use (S : Dat κ 𝒱 𝒢) (tg : 𝒱 → TagT) (g Hh M Nv n Ht m : ℕ) (D₀ Dn n₀ Z₀ Hm τ τ₂ : ℝ)
    (ge : List Bool → Fin Nv → 𝒢) (nn nh : ℕ → ℝ) (cat hcat : List Bool → List (Lab tg)) (v₀ : 𝒱) {B : Type}
    (slb : B → Fin 4) (ys : List Bool → B → Vec ((κ ⊕ ℕ) ⊕ ℕ)) (u₀ : Fin 4) (w : List Bool) (lf : Leaf) (G : 𝒢)
    (b : B) (sl : Bool → Fin 4) (sb : Fin 4) : Prop where
  hg : 5 ≤ g
  /-- the hypotheses of Proposition 6.8; both cleared slots have basic coarse inputs -/
  hS : ∀ s, S.Ok tg (sl s) g Hh M Nv D₀ Dn n₀ Z₀ Hm
  hn₀ : 1 ≤ n₀
  hge : ∀ w ∈ S.Act, ∀ G ∈ S.gr w, ∃ i, ge w i = G
  /-- the main closure, and the helper closure over all its columns -/
  hC : (S.clo tg n ge).Closed D₀ Dn τ n₀ nn cat
  hH : (S.hclo cat v₀ m ge slb ys).Closed D₀ Dn τ (nn (S.L + 4)) nh hcat
  hτ : 0 ≤ τ
  hτ₂ : 0 ≤ τ₂
  hHt : ∀ v, facC (tg v).1 Hh 2 ≤ Ht
  hM : S.Mis tg g Ht D₀ τ₂
  hw : w ∈ S.Act
  hn : S.L ≤ 2 ^ n
  hm : 2 * (n + 1) ≤ m
  hlf : lf ∈ srch n 1 S.L u₀ none fun _ => []
  hG : G ∈ S.gr w
  dab : slb b ≠ sb
  dsa : ∀ s, sl s ≠ slb b
  dsb : ∀ s, sl s ≠ sb
  dft : sl false ≠ sl true
  tri : ∀ v v' v'', S.d w v v'' ≤ S.d w v v' + S.d w v' v''
  clos : ∀ h : ℝ, 1 ≤ h → h + 1 ≤ Hm → ∀ a ∈ S.Bm w G h, ∀ v ∈ S.V w, S.d w v a ≤ 1 → v ∈ S.Bm w G (h + 1)

/-- The filters of the two cleared slots. -/
def lss (lf : Leaf) (G : 𝒢) (sl : Bool → Fin 4) (s : Bool) : List (Tg 𝒢) :=
  cond s ((lw lf G (sl true)).map Prod.fst) ((lw lf G (sl false)).map Prod.fst)

theorem lss_eq (lf : Leaf) (G : 𝒢) (sl : Bool → Fin 4) (s : Bool) :
    lss lf G sl s = .ball G (jj lf (sl s)) :: (lf.wd (sl s)).map fun q => .cum q.1 := by
  cases s with
  | false => exact lw_fst lf G (sl false)
  | true => exact lw_fst lf G (sl true)

theorem sub_tail {α : Type*} {t c : α} {w l : List α} (h : (t :: w).Sublist (c :: l)) : w.Sublist l := by
  cases h with
  | cons _ h1 => exact (List.sublist_cons_self t w).trans h1
  | cons_cons _ h1 => exact h1

section AtUse

variable {S : Dat κ 𝒱 𝒢} {g Hh M Nv n Ht m : ℕ} {D₀ Dn n₀ Z₀ Hm τ τ₂ : ℝ} {ge : List Bool → Fin Nv → 𝒢}
  {nn nh : ℕ → ℝ} {cat hcat : List Bool → List (Lab tg)} {v₀ : 𝒱} {B : Type} {slb : B → Fin 4}
  {ys : List Bool → B → Vec ((κ ⊕ ℕ) ⊕ ℕ)} {u₀ : Fin 4} {w : List Bool} {lf : Leaf} {G : 𝒢} {b : B}
  {sl : Bool → Fin 4} {sb : Fin 4}
  {Gf : Bool → Vec ((κ ⊕ ℕ) ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] Vec (κ ⊕ ℕ) →ₗ[ℂ] ℂ}

theorem Use.inv (h : S.Use tg g Hh M Nv n Ht m D₀ Dn n₀ Z₀ Hm τ τ₂ ge nn nh cat hcat v₀ slb ys u₀ w lf G b sl sb) :
    SInv S.L n u₀ 0 lf.col lf.col lf.up lf.lo lf.wd :=
  srch_inv n 1 S.L u₀ none (fun _ => []) (srch_init (h.hS true).hL h.hn u₀) lf h.hlf

/-- All filters of a use are valid targets. -/
theorem Use.valid (h : S.Use tg g Hh M Nv n Ht m D₀ Dn n₀ Z₀ Hm τ τ₂ ge nn nh cat hcat v₀ slb ys u₀ w lf G b sl sb)
    {s : Bool} {t : Tg 𝒢} (ht : t ∈ lss lf G sl s) : (S.loc w (cat w)).val t := by
  rw [lss_eq] at ht
  rcases List.mem_cons.1 ht with h1 | h1
  · rw [h1]
    exact ⟨h.hG, ((Equiv.swap (0 : Fin 4) (third lf.up lf.lo)).symm (sl s)).isLt⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h1
    exact h.inv.lets (sl s) q hq

theorem Use.res (h : S.Use tg g Hh M Nv n Ht m D₀ Dn n₀ Z₀ Hm τ τ₂ ge nn nh cat hcat v₀ slb ys u₀ w lf G b sl sb) :
    ∀ c ∈ cat w, IsRes c.res := fun c hc => (h.hC.label w c hc).1

/-- **The physical tests hold at every use.** -/
theorem phys_of (h : S.Use tg g Hh M Nv n Ht m D₀ Dn n₀ Z₀ Hm τ τ₂ ge nn nh cat hcat v₀ slb ys u₀ w lf G b sl sb)
    {sbv : L2c} (hGf : ∀ s y u φ, Gf s y u φ = fl (ca S.a S.r w) (cr S.r w) (S.W w)
      (v4 (slb b) (sl s) (sl (!s)) sbv (crd y none) (crd u none) (crd φ none))) :
    (S.trf w (cat w) (hcat w) v₀ (ys w b) (slb b) sl Gf).Phys (lss lf G sl) (fun R => √(Dn * nn R)) (S.L + 4) m
      (ca S.a S.r w) (cr S.r w) D₀ (S.W w) sl (slb b) sb sbv τ τ₂ where
  hr := cr_pos (h.hS true).hr w
  hw := (h.hS true).ker w h.hw
  dab := h.dab
  dsa := h.dsa
  dsb := h.dsb
  dft := h.dft
  form := hGf
  mt := by
    intro s t w' hw' p hp v hv ρ hρ a' ha φ hφ
    have ht : (S.loc w (cat w)).val t := h.valid (hw'.subset List.mem_cons_self)
    rw [lss_eq] at hw'
    obtain ⟨ms, hms, rfl⟩ := List.sublist_map_iff.1 (sub_tail hw')
    have hv1 := pick_map (S.fil w (sl s)) _ v hv
    have e1 : ((ms.map fun q : ℕ × Bool => (.cum q.1 : Tg 𝒢)).map fun t => (S.fil w (sl s) t, true)) =
        (ms.map fun q : ℕ × Bool => (q.1, true)).map fun q => (S.fil w (sl s) (.cum q.1), q.2) := by
      rw [List.map_map, List.map_map]
      first
        | done
        | rfl
    have hv2 : Pick S.P ((ms.map fun q : ℕ × Bool => (q.1, true)).map fun q => (S.fil w (sl s) (.cum q.1), q.2))
        (v.map fun q => (S.fil w (sl s) q.1.1 q.1.2, q.2)) := by
      rw [← e1]
      exact hv1
    have hlen : (ms.map fun q : ℕ × Bool => (q.1, true)).length ≤ n := by
      rw [List.length_map]
      have h1 := hms.length_le
      have h2 := h.inv.len (sl s)
      omega
    obtain ⟨nm, hnm, hrk⟩ := S.name_ex tg n ge (h.hge w h.hw) (cat w) (sl s) ht hp hlen (fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact h.inv.lets (sl s) q' (hms.subset hq')) hv2
    have hφ1 : φ ∈ Cso (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε (cat w) (sl (!s)) ρ a' := hφ
    obtain ⟨F, f1, f2, f3⟩ := so_phys (tg := tg) (sl := S.sl) (vx := S.vx) (φ := S.φ) (h.hS true).srcs h.res hφ1
    refine ⟨F, src_l2 f1 _ _, f2, fun σ h0 h1 u u' hO => ?_⟩
    have e2 : act (fun f : Tg 𝒢 × ℕ => (S.cel tg w).pr (cat w) (S.fil w (sl s) f.1 f.2)) v (S.z w (sl s)) =
        act ((S.cel tg w).pr (cat w)) (v.map fun q => (S.fil w (sl s) q.1.1 q.1.2, q.2)) (S.z w (sl s)) :=
      act_comp ((S.cel tg w).pr (cat w)) (fun f : Tg 𝒢 × ℕ => S.fil w (sl s) f.1 f.2) (S.z w (sl s)) v
    have hrsd : (S.clo tg n ge).rsd w (cat w) nm = lft (ca S.a S.r w) (cr S.r w)
        (crd (ltr (fun f : Tg 𝒢 × ℕ => (S.cel tg w).pr (cat w) (S.fil w (sl s) f.1 f.2)) (t, p) false
          (act (fun f : Tg 𝒢 × ℕ => (S.cel tg w).pr (cat w) (S.fil w (sl s) f.1 f.2)) v (S.z w (sl s)))) none) := by
      unfold Closure.rsd
      rw [hnm, ltr_false, e2]
      first
        | done
        | rfl
    have k := h.hC.test w h.hw nm σ a' F (S.W w) u u'
    rw [hrsd, hrk, hnm] at k
    have ha' : a' ∈ (S.fil w (sl s) t p).mask := by
      rw [S.fil_mask w (sl s) 0 t p]
      exact ha
    have hav : (S.clo tg n ge).Avail w (cat w) (σ 0) ((S.loc w (cat w)).trk t) a' F := by
      rw [h0]
      rcases f3 with h2 | ⟨c, hc, c1, c2, c3, c4⟩
      · exact Or.inl h2
      · exact Or.inr ⟨c, hc, c1, c2, by rw [c3]; exact hρ, c4⟩
    exact k (h1.trans (S.fil_slot w (sl s) t p).symm) ha' hav hO
  ht := by
    intro s t ht h' hm hh p hp v hv ρ _ a' ha φ hφ
    obtain ⟨nm, hnm⟩ := S.hname_ex cat v₀ m ge slb ys (h.hge w h.hw) b (h.valid ht) hp hm.le
      (fun t' ht' => (hh t' ht').elim (fun h1 => h.valid (s := false) h1) fun h1 => h.valid (s := true) h1) hv
    have hφ1 : φ ∈ Cso (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε (cat w) (sl s) ρ a' := hφ
    obtain ⟨F, f1, f2, f3⟩ := so_phys (tg := tg) (sl := S.sl) (vx := S.vx) (φ := S.φ) (h.hS true).srcs h.res hφ1
    refine ⟨F, src_l2 f1 _ _, f2, fun σ h0 h1 u u' hO => ?_⟩
    have e2 : act (fun f : Tg 𝒢 × ℕ => (S.hcel w (cat w) v₀).pr (hcat w) (S.hfil w (slb b) f.1 f.2)) v (ys w b) =
        act ((S.hcel w (cat w) v₀).pr (hcat w)) (v.map fun q => (S.hfil w (slb b) q.1.1 q.1.2, q.2)) (ys w b) :=
      act_comp ((S.hcel w (cat w) v₀).pr (hcat w)) (fun f : Tg 𝒢 × ℕ => S.hfil w (slb b) f.1 f.2) (ys w b) v
    have hrsd : (S.hclo cat v₀ m ge slb ys).rsd w (hcat w) nm = lft (ca S.a S.r w) (cr S.r w)
        (crd (ltr (fun f : Tg 𝒢 × ℕ => (S.hcel w (cat w) v₀).pr (hcat w) (S.hfil w (slb b) f.1 f.2)) (t, p) false
          (act (fun f : Tg 𝒢 × ℕ => (S.hcel w (cat w) v₀).pr (hcat w) (S.hfil w (slb b) f.1 f.2)) v (ys w b)))
            none) := by
      unfold Closure.rsd
      rw [hnm, ltr_false, e2]
      first
        | done
        | rfl
    have k := h.hH.test w h.hw nm σ a' F (S.W w) u u'
    rw [hrsd, hnm] at k
    have ha' : a' ∈ (S.fil w (slb b) t p).mask := by
      rw [S.fil_mask w (slb b) 0 t p]
      exact ha
    have hav : (S.hclo cat v₀ m ge slb ys).Avail w (hcat w) (σ 0) 1 a' F := by
      rw [h0]
      refine Or.inl ?_
      rcases f3 with ⟨k, hk, c1, c2, c3⟩ | ⟨c, hc, c1, c2, _, c4⟩
      · exact ⟨.inl k, inl_mem_disjSum.2 hk, c1, c2, c3⟩
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
        obtain ⟨hi', _⟩ := List.getElem?_eq_some_iff.1 hi
        have e : lb (cat w) v₀ i = c := lb_some hi
        refine ⟨.inr i, inr_mem_disjSum.2 (mem_range.2 hi'), ?_, ?_, ?_⟩
        · show (lb (cat w) v₀ i).slot = sl s
          rw [e]
          exact c1
        · show (lb (cat w) v₀ i).vtx = a'
          rw [e]
          exact c2
        · show F = (lb (cat w) v₀ i).fn
          rw [e]
          exact c4
    have k1 := k h1 ha' hav hO
    have e3 : tol τ Dn nh 1 = τ / √(Dn * nn (S.L + 4)) := by
      show τ / √(Dn * nh 0) = τ / √(Dn * nn (S.L + 4))
      rw [h.hH.start]
    have k2 : ‖FF (cr S.r w) (S.W w) σ F (lft (ca S.a S.r w) (cr S.r w)
        (crd (ltr (fun f : Tg 𝒢 × ℕ => (S.hcel w (cat w) v₀).pr (hcat w) (S.hfil w (slb b) f.1 f.2)) (t, p) false
          (act (fun f : Tg 𝒢 × ℕ => (S.hcel w (cat w) v₀).pr (hcat w) (S.hfil w (slb b) f.1 f.2)) v (ys w b)))
            none)) u u'‖ ≤ tol τ Dn nh 1 * ‖ys w b‖ := k1
    rw [e3] at k2
    exact k2
  mm := by
    rintro s ρ a₁ a₂ hd φ hφ ψ ⟨ρ', hψ⟩
    have hφ1 : φ ∈ Cso (ca S.a S.r w) (cr S.r w) (S.I w) S.sl S.vx S.φ S.ε (cat w) (sl (!s)) ρ a₁ := hφ
    obtain ⟨F, f1, f2, _⟩ := so_phys (tg := tg) (sl := S.sl) (vx := S.vx) (φ := S.φ) (h.hS true).srcs h.res hφ1
    obtain ⟨F', f1', f2', _⟩ := so_phys (tg := tg) (sl := S.hsl (cat w) v₀) (vx := S.hvx (cat w) v₀)
      (φ := S.hph (cat w) v₀) (hsrcs (h.hS true).srcs h.res v₀) (fun c hc => (h.hH.label w c hc).1) hψ
    obtain ⟨c, A, hc, hA, tA, eA⟩ := src_atom h.hg ((h.hS true).tags a₁) (h.hHt a₁) f1
    obtain ⟨c', A', hc', hA', tA', eA'⟩ := src_atom h.hg ((h.hS true).tags a₂) (h.hHt a₂) f1'
    refine ⟨F, F', src_l2 f1 _ _, src_l2 f1' _ _, f2, f2', fun σ h0 h1 u u' hO => ?_⟩
    rw [← h0] at tA
    rw [← h1] at tA'
    rw [eA, eA']
    exact FF_scal σ hc hc' (h.hM w h.hw a₁ a₂ hd σ A A' u u' hA hA' tA tA' hO)

/-- **The hypotheses on the projections and the masks hold at every use.** -/
theorem pre_of (h : S.Use tg g Hh M Nv n Ht m D₀ Dn n₀ Z₀ Hm τ τ₂ ge nn nh cat hcat v₀ slb ys u₀ w lf G b sl sb) :
    (S.trf w (cat w) (hcat w) v₀ (ys w b) (slb b) sl Gf).Pre (lss lf G sl) (fun R => √(Dn * nn R)) (S.L + 4) m
      (√(Dn * nh 1)) τ τ₂ := by
  have hL := fun s => loc_ok h.hg (h.hS s) h.hn₀ h.hge h.hC h.hτ h.hHt h.hM h.hτ₂ h.hw
  have hO := h.hS true
  have hgeo := hO.geo w h.hw
  obtain ⟨e₀, he, he1, hD, hε⟩ := hO.priv
  have hP1 : (0 : ℝ) ≤ S.P := Nat.cast_nonneg _
  -- the number of all main columns
  have hcard : ((S.hI w (cat w)).card : ℝ) + cntle Lab.rank 1 (hcat w) ≤ nh 1 := by
    have h1 := h.hH.count w 1
    have h2 := h.hC.count w (S.L + 4)
    have h3 := hO.cols w h.hw
    have h4 : cntle Lab.rank (S.L + 4) (cat w) = (cat w).length := by
      refine List.countP_eq_length.2 fun c hc => decide_eq_true ?_
      obtain ⟨nm, _, h5⟩ := (h.hC.label w c hc).2.1
      rw [← h5]
      exact rkn_le S.L nm.2.2
    have h5 : ((S.hI w (cat w)).card : ℝ) = (S.I w).card + (cat w).length := by
      unfold hI
      rw [card_disjSum, card_range, Nat.cast_add]
    rw [h4] at h2
    rw [h5]
    linarith
  have hlen : ∀ s, (lss lf G sl s).length ≤ n + 1 := fun s => by
    rw [lss_eq, List.length_cons, List.length_map]
    have := h.inv.len (sl s)
    omega
  exact
    { hP := hO.hP
      cx := fun s f x y => by
        have e := ltr_comp ((S.cel tg w).pr (cat w)) (fun f : Tg 𝒢 × ℕ => S.fil w (sl s) f.1 f.2) f x
        exact le_of_eq_of_le (congrArg (fun T : Vec (κ ⊕ ℕ) →L[ℂ] Vec (κ ⊕ ℕ) => ‖T y‖) e)
          ((S.cel tg w).ctr (cat w) (S.fil w (sl s) f.1 f.2) x y)
      cy := fun f x y => by
        have e := ltr_comp ((S.hcel w (cat w) v₀).pr (hcat w)) (fun f : Tg 𝒢 × ℕ => S.hfil w (slb b) f.1 f.2) f x
        exact le_of_eq_of_le (congrArg (fun T : Vec ((κ ⊕ ℕ) ⊕ ℕ) →L[ℂ] Vec ((κ ⊕ ℕ) ⊕ ℕ) => ‖T y‖) e)
          ((S.hcel w (cat w) v₀).ctr (hcat w) (S.hfil w (slb b) f.1 f.2) x y)
      Npos := (hL true).Npos
      Nmono := (hL true).Nmono
      hNh := Real.sqrt_nonneg _
      hτ := h.hτ
      hτ₂ := h.hτ₂
      one := fun s t _ => by
        cases t with
        | cum k => exact Nat.le_add_left 1 _
        | ball G' j =>
          show 1 ≤ S.L + 1 + j
          omega
      top := fun s t ht => by
        have hv := h.valid ht
        cases t with
        | cum k =>
          show S.L - k + 1 ≤ S.L + 4
          omega
        | ball G' j =>
          have hj : j < 4 := hv.2
          show S.L + 1 + j ≤ S.L + 4
          omega
      dist := fun t ht t' ht' => by
        rw [lss_eq] at ht ht'
        rcases List.mem_cons.1 ht with h1 | h1
        · rcases List.mem_cons.1 ht' with h2 | h2
          · rw [h1, h2]
            show S.L + 1 + jj lf (sl false) ≠ S.L + 1 + jj lf (sl true)
            have h3 : jj lf (sl false) ≠ jj lf (sl true) := fun hh =>
              h.dft ((Equiv.swap (0 : Fin 4) (third lf.up lf.lo)).symm.injective (Fin.ext hh))
            omega
          · obtain ⟨q', _, rfl⟩ := List.mem_map.1 h2
            rw [h1]
            show S.L + 1 + jj lf (sl false) ≠ S.L - q'.1 + 1
            have h3 := h.inv.lets (sl true) q' (by assumption)
            omega
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h1
          have h3 := h.inv.lets (sl false) q hq
          rcases List.mem_cons.1 ht' with h2 | h2
          · rw [h2]
            show S.L - q.1 + 1 ≠ S.L + 1 + jj lf (sl true)
            omega
          · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h2
            show S.L - q.1 + 1 ≠ S.L - q'.1 + 1
            have h4 := h.inv.lets (sl true) q' hq'
            have h5 := srch_dis n 1 S.L u₀ none (fun _ => []) (dis_nil 1 S.L) lf h.hlf _ _ h.dft q hq q' hq'
            omega
      len := by
        have h1 := hlen false
        have h2 := hlen true
        have h3 := h.hm
        omega
      maskV := fun s t _ p => S.fil_sub (hO.bsub w) 0 t p
      mono := fun t p p' hpp => by
        have hc : (p : ℝ) ≤ p' := by exact_mod_cast hpp
        cases t with
        | cum k =>
          rintro v ⟨hv, v', hv', h1, h2⟩
          exact ⟨hv, v', hv', h1, h2.trans (by linarith)⟩
        | ball G' j => exact hgeo.bmono G' _ _ (by linarith)
      nbr := fun s t ht p hp a ha v hv hda => by
        have ec : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
        rw [lss_eq] at ht
        rcases List.mem_cons.1 ht with h1 | h1
        · rw [h1] at ha ⊢
          have ha1 : a ∈ S.Bm w G (20 * S.P * ((S.L : ℝ) + 1) + 10 * (jj lf (sl s) : ℕ) * S.P + p + 1) := ha
          have hj : jj lf (sl s) ≤ 3 :=
            Nat.lt_succ_iff.1 ((Equiv.swap (0 : Fin 4) (third lf.up lf.lo)).symm (sl s)).isLt
          have hj1 : ((jj lf (sl s) : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hj
          have hj0 : (0 : ℝ) ≤ ((jj lf (sl s) : ℕ) : ℝ) := Nat.cast_nonneg _
          have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
          have hp1 : (p : ℝ) + 2 ≤ S.P := by exact_mod_cast (show p + 2 ≤ S.P from hp)
          have h2 : 0 ≤ 20 * (S.P : ℝ) * ((S.L : ℝ) + 1) := by positivity
          have h3 : 0 ≤ 10 * ((jj lf (sl s) : ℕ) : ℝ) * S.P := by positivity
          have h4 : 10 * ((jj lf (sl s) : ℕ) : ℝ) * S.P ≤ 30 * S.P :=
            mul_le_mul_of_nonneg_right (by linarith) hP1
          have h5 := h.clos _ (by linarith) (by linarith [hO.top]) a ha1 v hv hda
          refine hgeo.bmono G _ _ ?_ h5
          rw [ec]
          linarith
        · obtain ⟨q, _, rfl⟩ := List.mem_map.1 h1
          obtain ⟨_, v', hv', h2, h3⟩ := ha
          refine ⟨hv, v', hv', h2, (h.tri v a v').trans ?_⟩
          rw [ec]
          have hda1 : S.d w v a ≤ 1 := hda
          linarith [hda1, h3]
      src := fun s t _ p _ x => by
        refine ((hL s).src (S.fil w (sl s) t p) x).mono ?_ (le_of_eq ?_)
        · rintro φ ⟨ρ, hρ, v, hv, hφ⟩
          rw [S.fil_slot] at hφ
          rw [S.fil_mask w (sl s) 0 t p] at hv
          refine ⟨ρ, ?_, v, hv, hφ⟩
          cases t with
          | cum k => exact hρ
          | ball G' j => exact hρ
        · cases t with
          | cum k => rfl
          | ball G' j => rfl
      base := fun s => by
        refine (hL s).base.mono ?_ le_rfl
        rintro φ ⟨ρ, hρ, v, hv, hφ⟩
        have h1 : ρ = 0 := Nat.le_zero.1 hρ
        rw [h1] at hφ
        exact ⟨v, hv, hφ⟩
      hsrc := fun s t _ p _ y => by
        have hε' : ∀ k ∈ S.hI w (cat w), e₀ ≤ ‖lwt S.ε k‖ := fun k _ => by
          rcases k with k | i
          · exact hε k
          · show e₀ ≤ ‖(1 : ℂ)‖
            rw [norm_one]
            exact he1
        have h1 := rng_dom (tg := tg) (a := ca S.a S.r w) (r := cr S.r w) (I := S.hI w (cat w))
          (sl := S.hsl (cat w) v₀) (vx := S.hvx (cat w) v₀) (φ := S.hph (cat w) v₀) (ε := lwt S.ε) (l := hcat w)
          (hf := oldOf_finite (ca S.a S.r w) (cr S.r w) (S.hI w (cat w)) (S.hsl (cat w) v₀) (S.hvx (cat w) v₀)
            (S.hph (cat w) v₀) (lwt S.ε) id) he he1 hε' hD (f := S.hfil w (slb b) t p) (q := nh 1) hcard
          (x := (S.hcel w (cat w) v₀).pr (hcat w) (S.hfil w (slb b) t p) y)
          ((S.hcel w (cat w) v₀).pr_mem (hcat w) (S.hfil w (slb b) t p) y)
        refine h1.mono ?_ (mul_le_mul_of_nonneg_left
          ((S.hcel w (cat w) v₀).pr_norm (hcat w) (S.hfil w (slb b) t p) y) (Real.sqrt_nonneg _))
        rintro ψ ⟨ρ, _, v, hv, hψ⟩
        have hv1 : v ∈ (S.fil w (slb b) t p).mask := hv
        rw [S.fil_mask w (slb b) 0 t p] at hv1
        exact ⟨v, hv1, ρ, hψ⟩ }

/-- **Lemma 6.9 (Outgoing filters and near-band defects) at an actual use of (14)**, for the closed main and helper
catalogs.  The two cleared slots have the whole arguments of (14).  After the expansion of the complementary factors,
every term is the form of `D_{a,s} S_a`, `S_b` and the whole basic inputs, plus its near-band defects; the word `D_{a,s}`
has at most `2(n + 1)` helper averages and depends only on the leaf. -/
theorem lemma_6_9_closed
    (h : S.Use tg g Hh M Nv n Ht m D₀ Dn n₀ Z₀ Hm τ τ₂ ge nn nh cat hcat v₀ slb ys u₀ w lf G b sl sb) (sbv : L2c) :
    ∃ D : Trf (Vec (κ ⊕ ℕ)) (Vec ((κ ⊕ ℕ) ⊕ ℕ)) (Tg 𝒢) 𝒱,
      (∃ Gf, D = S.trf w (cat w) (hcat w) v₀ (ys w b) (slb b) sl Gf) ∧
      (∀ s y u φ, D.G s y u φ = fl (ca S.a S.r w) (cr S.r w) (S.W w)
        (v4 (slb b) (sl s) (sl (!s)) sbv (crd y none) (crd u none) (crd φ none))) ∧
      ‖D.G false (ys w b) ((S.loc w (cat w)).zf lf G (sl false)) ((S.loc w (cat w)).zf lf G (sl true)) -
        ((Trf.sgn (lw lf G (sl false))).map fun q => ((Trf.sgn (lw lf G (sl true))).map fun q' => q.1 * q'.1 *
          (D.G false (D.hy (D.run ((lw lf G (sl false)).length + (lw lf G (sl true)).length) q.2 q'.2 []).1)
            (S.z w (sl false)) (S.z w (sl true)) +
              (D.run ((lw lf G (sl false)).length + (lw lf G (sl true)).length) q.2 q'.2 []).2)).sum).sum‖ ≤
        2 ^ (lw lf G (sl false)).length * (2 ^ (lw lf G (sl true)).length *
          (((lw lf G (sl false)).length + (lw lf G (sl true)).length : ℕ) *
            D.err (fun R => √(Dn * nn R)) (S.L + 4) (√(Dn * nh 1)) τ τ₂ ‖sbv‖)) := by
  obtain ⟨Gf, hGf⟩ := tri_ex (Qx := κ ⊕ ℕ) (Qy := (κ ⊕ ℕ) ⊕ ℕ) (cr_pos (h.hS true).hr w) ((h.hS true).ker w h.hw) sbv
    h.dsa h.dft
  obtain ⟨D, hD⟩ : ∃ D, D = S.trf w (cat w) (hcat w) v₀ (ys w b) (slb b) sl Gf := ⟨_, rfl⟩
  have hDG : ∀ s y u φ, D.G s y u φ = fl (ca S.a S.r w) (cr S.r w) (S.W w)
      (v4 (slb b) (sl s) (sl (!s)) sbv (crd y none) (crd u none) (crd φ none)) := by
    rw [hD]
    exact hGf
  have h1 := Trf.lemma_6_9 (D := S.trf w (cat w) (hcat w) v₀ (ys w b) (slb b) sl Gf)
    (wc := lw lf G (sl false)) (wd := lw lf G (sl true)) (pre_of h) (phys_of h hGf)
  rw [lw_zf S w (cat w) (hcat w) v₀ (ys w b) (slb b) sl Gf lf G false,
    lw_zf S w (cat w) (hcat w) v₀ (ys w b) (slb b) sl Gf lf G true, ← hD] at h1
  refine ⟨D, ⟨Gf, hD⟩, hDG, ?_⟩
  have e1 : D.y = ys w b := by
    rw [hD]
    rfl
  have e2 : ∀ s, D.z s = S.z w (sl s) := fun s => by
    rw [hD]
    rfl
  rw [e1, e2, e2] at h1
  exact h1

end AtUse

end Dat

end

end TrilinearHilbert.Manuscript.Catalog
