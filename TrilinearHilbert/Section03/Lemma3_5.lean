/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section04.CubeForms
import TrilinearHilbert.Section04.Tools
import TrilinearHilbert.Section08.Lemma8_2_and_8_4_to_8_6

/-!
# Lemma 3.5: height bins

## Contents

1. Lemma 3.5 (1) of the manuscript (p. 13): height bins
2. Lemma 3.5 (2) and (3) of the manuscript (p. 13)
3. Lemma 3.5 of the manuscript (p. 13): explicit constant and the two additions
4. Fourth moment
5. Lemma 3.5: covers by packets
-/

/-!
# Lemma 3.5 (1) of the manuscript (p. 13): height bins

Let `E = {|a·ξ| : a of height at most H, a·ξ ≠ 0}` for a finite family of coefficient
vectors.  With `R = sepC I H` (the separation factor of `Tiny.separated_card`):

* `greedy_cover`: a finite set of positive reals in which every `R`-separated chain has at
  most `d` elements is covered by at most `d` intervals `[c, R c]` with `c ∈ E`;
* `height_bins_cover`: **(1), first part** — `E` lies in at most `d = card I` intervals of
  logarithmic length `log₂ R`;
* `height_bins_count`: **(1), second part** — `E` meets at most `d (log₂ R + 2)` dyadic bins.

`log₂ R` is polynomial in `d` and `log(2H)` (via `Cramer.cst`); parts (2) and (3) are in
`Section03/Lemma3_5.lean`.
-/

namespace TrilinearHilbert.Manuscript.Tiny

open Finset Cramer
open scoped Classical

noncomputable section

/-- `R`-separation of a finite set of reals. -/
def Sep (R : ℝ) (S : Finset ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x < y → R * x < y

/-- The greedy cover by separated left endpoints. -/
theorem greedy_aux (R : ℝ) (hR : 1 ≤ R) : ∀ (n : ℕ) (E : Finset ℝ), E.card ≤ n →
    (∀ x ∈ E, 0 < x) → ∃ S ⊆ E, Sep R S ∧ ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c := by
  intro n
  induction n with
  | zero =>
    intro E hE _
    have h0 : E = ∅ := card_eq_zero.mp (Nat.le_zero.mp hE)
    refine ⟨∅, empty_subset _, fun x hx => absurd hx (notMem_empty x), fun x hx => ?_⟩
    rw [h0] at hx
    exact absurd hx (notMem_empty x)
  | succ n ih =>
    intro E hE hpos
    by_cases hne : E.Nonempty
    · set s := E.min' hne with hs
      have hsE : s ∈ E := min'_mem E hne
      have hsle : ∀ x ∈ E, s ≤ x := fun x hx => min'_le E x hx
      set E' := E.filter (fun x => R * s < x) with hE'
      have hss : E' ⊂ E := by
        refine filter_ssubset.mpr ⟨s, hsE, ?_⟩
        show ¬ R * s < s
        intro h2
        have h1 := hpos s hsE
        nlinarith
      have hcard : E'.card ≤ n := by
        have h1 := card_lt_card hss
        omega
      obtain ⟨S', hS'E, hS'sep, hS'cov⟩ := ih E' hcard fun x hx => hpos x (mem_filter.mp hx).1
      have hsS' : s ∉ S' := by
        intro h
        have h1 : R * s < s := (mem_filter.mp (hS'E h)).2
        have h2 := hpos s hsE
        nlinarith
      refine ⟨insert s S', ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hsE
        · exact (mem_filter.mp (hS'E hx)).1
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx'
        · rcases mem_insert.mp hy with rfl | hy'
          · exact absurd hxy (lt_irrefl _)
          · exact (mem_filter.mp (hS'E hy')).2
        · rcases mem_insert.mp hy with rfl | hy'
          · have h1 := hsle x (mem_filter.mp (hS'E hx')).1
            exact absurd hxy (not_lt.mpr h1)
          · exact hS'sep x hx' y hy' hxy
      · intro x hx
        by_cases h : x ≤ R * s
        · exact ⟨s, mem_insert_self s S', hsle x hx, h⟩
        · obtain ⟨c, hc, h1, h2⟩ := hS'cov x (mem_filter.mpr ⟨hx, not_le.mp h⟩)
          exact ⟨c, mem_insert_of_mem hc, h1, h2⟩
    · have h0 : E = ∅ := not_nonempty_iff_eq_empty.mp hne
      refine ⟨∅, empty_subset _, fun x hx => absurd hx (notMem_empty x), fun x hx => ?_⟩
      rw [h0] at hx
      exact absurd hx (notMem_empty x)

theorem greedy_cover {R : ℝ} (hR : 1 ≤ R) (E : Finset ℝ) (hpos : ∀ x ∈ E, 0 < x) {d : ℕ}
    (hchain : ∀ S ⊆ E, Sep R S → S.card ≤ d) :
    ∃ S ⊆ E, S.card ≤ d ∧ ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c := by
  obtain ⟨S, hSE, hsep, hcov⟩ := greedy_aux R hR E.card E le_rfl hpos
  exact ⟨S, hSE, hchain S hSE hsep, hcov⟩

variable {I : Type*} [Fintype I]

/-- The nonzero evaluation magnitudes of a finite family of coefficient vectors. -/
def evals (Θ : I → ℝ) (A : Finset (I → ℚ)) : Finset ℝ :=
  (A.filter fun a => ev Θ a ≠ 0).image fun a => |ev Θ a|

theorem evals_pos (Θ : I → ℝ) (A : Finset (I → ℚ)) : ∀ x ∈ evals Θ A, 0 < x := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact abs_pos.mpr (mem_filter.mp ha).2

theorem one_le_sepC (H : ℕ) : (1 : ℝ) ≤ sepC I H := by
  unfold sepC
  have h : (0 : ℝ) ≤ (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) := by positivity
  linarith

/-- Separated chains of evaluations have at most `card I` elements. -/
theorem evals_chain {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (A : Finset (I → ℚ))
    (hA : ∀ a ∈ A, VH H a) : ∀ S ⊆ evals Θ A, Sep (sepC I H) S → S.card ≤ Fintype.card I := by
  intro S hSE hsep
  have hpick : ∀ x ∈ evals Θ A, ∃ a : I → ℚ, VH H a ∧ ev Θ a ≠ 0 ∧ |ev Θ a| = x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2⟩ := mem_filter.mp ha
    exact ⟨a, hA a h1, h2, rfl⟩
  choose! pick hpick using hpick
  set e := S.orderEmbOfFin rfl
  let v : ℕ → I → ℚ := fun n => if h : n < S.card then pick (e ⟨n, h⟩) else 0
  have hv : ∀ n (h : n < S.card), v n = pick (e ⟨n, h⟩) := fun n h => dif_pos h
  have hmem : ∀ n (h : n < S.card), e ⟨n, h⟩ ∈ evals Θ A :=
    fun n h => hSE (S.orderEmbOfFin_mem rfl ⟨n, h⟩)
  have h := separated_card hH Θ v (range S.card) (fun i hi => by
      have h1 := mem_range.mp hi
      rw [hv i h1]
      exact (hpick _ (hmem i h1)).1)
    (fun i hi => by
      have h1 := mem_range.mp hi
      rw [hv i h1]
      exact abs_pos.mpr (hpick _ (hmem i h1)).2.1)
    (fun i hi j hj hij => by
      have h1 := mem_range.mp hi
      have h2 := mem_range.mp hj
      rw [hv i h1, hv j h2, (hpick _ (hmem i h1)).2.2, (hpick _ (hmem j h2)).2.2]
      have h3 : e ⟨i, h1⟩ < e ⟨j, h2⟩ := e.strictMono (Fin.mk_lt_mk.mpr hij)
      exact hsep _ (S.orderEmbOfFin_mem rfl _) _ (S.orderEmbOfFin_mem rfl _) h3)
  rwa [card_range] at h

/-- **Lemma 3.5 (1), cover.**  The nonzero evaluation magnitudes lie in at most `d` intervals
`[c, R c]`, `R = sepC I H`; in logarithmic scale each has length `log₂ R`. -/
theorem height_bins_cover {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (A : Finset (I → ℚ))
    (hA : ∀ a ∈ A, VH H a) :
    ∃ S ⊆ evals Θ A, S.card ≤ Fintype.card I ∧
      ∀ x ∈ evals Θ A, ∃ c ∈ S, c ≤ x ∧ x ≤ sepC I H * c :=
  greedy_cover (one_le_sepC H) _ (evals_pos Θ A) (evals_chain hH Θ A hA)

/-- The dyadic bin of a positive real. -/
def bin (x : ℝ) : ℤ := ⌊Real.logb 2 x⌋

/-- One interval `[c, R c]` meets at most `log₂ R + 2` dyadic bins. -/
theorem bins_in_interval {R c : ℝ} (hR : 1 ≤ R) (hc : 0 < c) (T : Finset ℝ)
    (hT : ∀ x ∈ T, c ≤ x ∧ x ≤ R * c) :
    ((T.image bin).card : ℝ) ≤ Real.logb 2 R + 2 := by
  have hsub : T.image bin ⊆ Icc (bin c) ⌊Real.logb 2 c + Real.logb 2 R⌋ := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨h1, h2⟩ := hT x hx
    have hx0 : 0 < x := lt_of_lt_of_le hc h1
    refine mem_Icc.mpr ⟨Int.floor_le_floor (Real.logb_le_logb_of_le (by norm_num) hc h1), ?_⟩
    have h3 : Real.logb 2 x ≤ Real.logb 2 (R * c) :=
      Real.logb_le_logb_of_le (by norm_num) hx0 h2
    rw [Real.logb_mul (by intro h0; linarith) hc.ne'] at h3
    exact Int.floor_le_floor (by linarith)
  have hL : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR
  have hle : bin c ≤ ⌊Real.logb 2 c + Real.logb 2 R⌋ + 1 :=
    (Int.floor_le_floor (by linarith : Real.logb 2 c ≤ Real.logb 2 c + Real.logb 2 R)).trans
      (Int.le_add_one le_rfl)
  have h1 := card_le_card hsub
  have h2 := Int.card_Icc_of_le _ _ hle
  have h3 : (((Icc (bin c) ⌊Real.logb 2 c + Real.logb 2 R⌋).card : ℤ) : ℝ) =
      ((⌊Real.logb 2 c + Real.logb 2 R⌋ : ℤ) : ℝ) + 1 - ((bin c : ℤ) : ℝ) := by
    rw [h2]
    push_cast
    ring
  have h4 : ((⌊Real.logb 2 c + Real.logb 2 R⌋ : ℤ) : ℝ) ≤ Real.logb 2 c + Real.logb 2 R :=
    Int.floor_le _
  have h5 : Real.logb 2 c < ((bin c : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h6 : ((T.image bin).card : ℝ) ≤ ((Icc (bin c) ⌊Real.logb 2 c + Real.logb 2 R⌋).card : ℝ) := by
    exact_mod_cast h1
  have h7 : ((Icc (bin c) ⌊Real.logb 2 c + Real.logb 2 R⌋).card : ℝ) =
      (((Icc (bin c) ⌊Real.logb 2 c + Real.logb 2 R⌋).card : ℤ) : ℝ) :=
    (Int.cast_natCast _).symm
  rw [h7, h3] at h6
  linarith

/-- **Lemma 3.5 (1), bins.**  The nonzero evaluation magnitudes meet at most
`d (log₂ R + 2)` dyadic bins, `d = card I`, `R = sepC I H`. -/
theorem height_bins_count {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (A : Finset (I → ℚ))
    (hA : ∀ a ∈ A, VH H a) :
    (((evals Θ A).image bin).card : ℝ) ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + 2) := by
  obtain ⟨S, hSE, hcard, hcov⟩ := height_bins_cover hH Θ A hA
  have hR := one_le_sepC (I := I) H
  have hL : 0 ≤ Real.logb 2 (sepC I H) + 2 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hR
    linarith
  -- each element is assigned to one interval of the cover
  let T : ℝ → Finset ℝ := fun c =>
    (evals Θ A).filter fun x => c ≤ x ∧ x ≤ sepC I H * c
  have hsub : (evals Θ A).image bin ⊆ S.biUnion fun c => (T c).image bin := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨c, hc, h1, h2⟩ := hcov x hx
    exact mem_biUnion.mpr ⟨c, hc, mem_image_of_mem _ (mem_filter.mpr ⟨hx, h1, h2⟩)⟩
  have h1 : ((S.biUnion fun c => (T c).image bin).card : ℝ) ≤
      ∑ c ∈ S, (((T c).image bin).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  have h2 : ∀ c ∈ S, (((T c).image bin).card : ℝ) ≤ Real.logb 2 (sepC I H) + 2 := by
    intro c hc
    exact bins_in_interval hR (evals_pos Θ A c (hSE hc)) (T c) fun x hx => (mem_filter.mp hx).2
  have h3 := card_le_card hsub
  have h3' : (((evals Θ A).image bin).card : ℝ) ≤
      ((S.biUnion fun c => (T c).image bin).card : ℝ) := by exact_mod_cast h3
  have h4 : ∑ c ∈ S, (((T c).image bin).card : ℝ) ≤
      (S.card : ℝ) * (Real.logb 2 (sepC I H) + 2) := by
    have h5 := sum_le_sum h2
    rwa [sum_const, nsmul_eq_mul] at h5
  have h6 : (S.card : ℝ) * (Real.logb 2 (sepC I H) + 2) ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL
  linarith

end

end TrilinearHilbert.Manuscript.Tiny

/-!
# Lemma 3.5 (2) and (3) of the manuscript (p. 13)

Scales are `q n = r_n^ℓ`, with `r_n = r₀ 2^{-n}` and `ℓ ∈ {1,2}`; all that is used is
`q n > 0` and `q (n+1) ≤ q n / 2`.  Sums over `n ∈ ℤ` are stated for every finite set `N`
of scales, which gives the bound for the full sum.

* `window_count`: at most `log₂ W + 1` scales have `q n ∈ [A, A W]`;
* `geom_tail`: the scales with `q n ≤ B` add up to at most `2B`;
* `scales_count` — **(2)**: at most `d (log₂ R + log₂(β/α) + 1)` scales `n` have some
  `x ∈ E` with `α ≤ q n · x ≤ β`;
* `scale_sum` — **(3)**: for any choice of one admissible value per scale (in particular the
  maximum), `Σ_n max{q n x : x ∈ E, q n x ≤ ε} ≤ d (log₂ R + 3) ε`.

Here `d = card I` and `R = sepC I H`.

This has the printed form `C(d+1)^4 (log(2B) + log(2β/α))` once `log₂ R = O(d³ log 2B)`.
-/

namespace TrilinearHilbert.Manuscript.Tiny

open Finset Cramer
open scoped Classical

noncomputable section

section Scales

variable {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2)

include hq in
theorem q_decay (n : ℤ) (k : ℕ) : q (n + k) ≤ q n / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : n + ((k + 1 : ℕ) : ℤ) = n + (k : ℤ) + 1 := by push_cast; ring
    rw [e]
    calc q (n + (k : ℤ) + 1) ≤ q (n + k) / 2 := hq _
      _ ≤ q n / 2 ^ k / 2 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = q n / 2 ^ (k + 1) := by rw [pow_succ, div_div]

/-- The offsets from the least element are distinct naturals. -/
theorem offset_inj {T : Finset ℤ} {n0 : ℤ} (h : ∀ n ∈ T, n0 ≤ n) :
    Set.InjOn (fun n => (n - n0).toNat) (T : Set ℤ) := by
  intro n hn m hm hnm
  have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr (h n hn))
  have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr (h m hm))
  have h3 : ((n - n0).toNat : ℤ) = ((m - n0).toNat : ℤ) := congrArg _ hnm
  omega

theorem offset_eq {n0 n : ℤ} (h : n0 ≤ n) : n = n0 + ((n - n0).toNat : ℕ) := by
  have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  omega

include hq0 hq in
/-- **Window count.** -/
theorem window_count (N : Finset ℤ) {A W : ℝ} (hA : 0 < A) (hW : 1 ≤ W) :
    ((N.filter fun n => A ≤ q n ∧ q n ≤ A * W).card : ℝ) ≤ Real.logb 2 W + 1 := by
  set T := N.filter fun n => A ≤ q n ∧ q n ≤ A * W
  have hL : 0 ≤ Real.logb 2 W := Real.logb_nonneg (by norm_num) hW
  by_cases hne : T.Nonempty
  · set n0 := T.min' hne
    have hmin : ∀ n ∈ T, n0 ≤ n := fun n hn => min'_le T n hn
    have hn0 := (mem_filter.mp (min'_mem T hne)).2
    have hbound : ∀ n ∈ T, (n - n0).toNat ≤ ⌊Real.logb 2 W⌋₊ := by
      intro n hn
      set k := (n - n0).toNat
      have h1 := q_decay hq n0 k
      have h2 : n = n0 + (k : ℤ) := offset_eq (hmin n hn)
      have h3 := (mem_filter.mp hn).2.1
      rw [← h2] at h1
      have hk : (0 : ℝ) < 2 ^ k := by positivity
      have h4 : A * 2 ^ k ≤ A * W := by
        have h5 : A ≤ A * W / 2 ^ k := h3.trans (h1.trans
          (div_le_div_of_nonneg_right hn0.2 hk.le))
        rw [le_div_iff₀ hk] at h5
        linarith
      have h6 : (2 : ℝ) ^ k ≤ W := le_of_mul_le_mul_left h4 hA
      refine Nat.le_floor ?_
      refine (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr ?_
      rw [Real.rpow_natCast]
      exact h6
    have h1 : T.card = (T.image fun n => (n - n0).toNat).card :=
      (card_image_of_injOn (offset_inj hmin)).symm
    have h2 : T.image (fun n => (n - n0).toNat) ⊆ range (⌊Real.logb 2 W⌋₊ + 1) := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (hbound n hn))
    have h3 := card_le_card h2
    rw [card_range, ← h1] at h3
    have h4 : (T.card : ℝ) ≤ (⌊Real.logb 2 W⌋₊ : ℝ) + 1 := by exact_mod_cast h3
    have h5 := Nat.floor_le hL
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    linarith

theorem geo_half (M : ℕ) : ∑ k ∈ range M, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ M := by
  induction M with
  | zero => rw [range_zero, sum_empty, pow_zero]; ring
  | succ M ih => rw [sum_range_succ, ih, pow_succ]; ring

include hq0 hq in
/-- **Geometric tail.** -/
theorem geom_tail (N : Finset ℤ) {B : ℝ} (hB : 0 < B) :
    ∑ n ∈ N.filter (fun n => q n ≤ B), q n ≤ 2 * B := by
  set T := N.filter fun n => q n ≤ B
  by_cases hne : T.Nonempty
  · set n0 := T.min' hne
    have hmin : ∀ n ∈ T, n0 ≤ n := fun n hn => min'_le T n hn
    have hn0 := (mem_filter.mp (min'_mem T hne)).2
    set φ : ℤ → ℕ := fun n => (n - n0).toNat
    have h1 : ∀ n ∈ T, q n ≤ B * (1 / 2 : ℝ) ^ φ n := by
      intro n hn
      have h2 := q_decay hq n0 (φ n)
      have h3 : n = n0 + (φ n : ℤ) := offset_eq (hmin n hn)
      rw [← h3] at h2
      have hk : (0 : ℝ) < 2 ^ φ n := by positivity
      calc q n ≤ q n0 / 2 ^ φ n := h2
        _ ≤ B / 2 ^ φ n := div_le_div_of_nonneg_right hn0 hk.le
        _ = B * (1 / 2 : ℝ) ^ φ n := by rw [div_pow, one_pow]; ring
    set M := (T.image φ).sup id + 1
    have hsub : T.image φ ⊆ range M := by
      intro k hk
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk))
    calc ∑ n ∈ T, q n ≤ ∑ n ∈ T, B * (1 / 2 : ℝ) ^ φ n := sum_le_sum h1
      _ = ∑ k ∈ T.image φ, B * (1 / 2 : ℝ) ^ k :=
          (sum_image (f := fun k => B * (1 / 2 : ℝ) ^ k)
            fun n hn m hm h => offset_inj hmin hn hm h).symm
      _ ≤ ∑ k ∈ range M, B * (1 / 2 : ℝ) ^ k :=
          sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg hB.le (by positivity)
      _ = B * (2 - 2 * (1 / 2 : ℝ) ^ M) := by rw [← mul_sum, geo_half]
      _ ≤ 2 * B := by
          have : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
          nlinarith
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    linarith

end Scales

variable {I : Type*} [Fintype I]

/-- **Lemma 3.5 (2).** -/
theorem scales_count {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (A : Finset (I → ℚ))
    (hA : ∀ a ∈ A, VH H a) {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2)
    (N : Finset ℤ) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ((N.filter fun n => ∃ x ∈ evals Θ A, α ≤ q n * x ∧ q n * x ≤ β).card : ℝ) ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + Real.logb 2 (β / α) + 1) := by
  obtain ⟨S, hSE, hcard, hcov⟩ := height_bins_cover hH Θ A hA
  set R := sepC I H
  have hR : 1 ≤ R := one_le_sepC H
  have hβα : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  set W := R * (β / α)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hR hβα
  have hR0 : R ≠ 0 := by intro h0; linarith
  have hα0 : α ≠ 0 := hα.ne'
  have hlogW : Real.logb 2 W = Real.logb 2 R + Real.logb 2 (β / α) :=
    Real.logb_mul (by intro h0; linarith) (by intro h0; linarith)
  let Win : ℝ → Finset ℤ := fun c =>
    N.filter fun n => α / (R * c) ≤ q n ∧ q n ≤ α / (R * c) * W
  have hsub : (N.filter fun n => ∃ x ∈ evals Θ A, α ≤ q n * x ∧ q n * x ≤ β) ⊆ S.biUnion Win := by
    intro n hn
    obtain ⟨hnN, x, hx, h1, h2⟩ := mem_filter.mp hn
    obtain ⟨c, hc, h3, h4⟩ := hcov x hx
    have hc0 : 0 < c := evals_pos Θ A c (hSE hc)
    have hRc : 0 < R * c := mul_pos (by linarith) hc0
    have hqn := hq0 n
    refine mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hnN, ?_, ?_⟩⟩
    · rw [div_le_iff₀ hRc]
      calc α ≤ q n * x := h1
        _ ≤ q n * (R * c) := mul_le_mul_of_nonneg_left h4 hqn.le
    · have e : α / (R * c) * W = β / c := by
        show α / (R * c) * (R * (β / α)) = β / c
        have hc0' : c ≠ 0 := hc0.ne'
        first
          | (field_simp; done)
          | (field_simp; ring)
      rw [e, le_div_iff₀ hc0]
      calc q n * c ≤ q n * x := mul_le_mul_of_nonneg_left h3 hqn.le
        _ ≤ β := h2
  have h1 := card_le_card hsub
  have h2 : ((S.biUnion Win).card : ℝ) ≤ ∑ c ∈ S, ((Win c).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  have h3 : ∀ c ∈ S, ((Win c).card : ℝ) ≤ Real.logb 2 W + 1 := by
    intro c hc
    have hc0 : 0 < c := evals_pos Θ A c (hSE hc)
    exact window_count hq0 hq N (div_pos hα (mul_pos (by linarith) hc0)) hW
  have h4 := sum_le_sum h3
  rw [sum_const, nsmul_eq_mul] at h4
  have hL : 0 ≤ Real.logb 2 W + 1 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hW
    linarith
  have h5 : (S.card : ℝ) * (Real.logb 2 W + 1) ≤ (Fintype.card I : ℝ) * (Real.logb 2 W + 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL
  have h6 : (((N.filter fun n => ∃ x ∈ evals Θ A, α ≤ q n * x ∧ q n * x ≤ β).card : ℕ) : ℝ) ≤
      ((S.biUnion Win).card : ℝ) := by exact_mod_cast h1
  rw [hlogW] at h4 h5
  linarith

/-- **Lemma 3.5 (3).**  `f n` is either `0` or a value `q n · x ≤ ε` with `x ∈ E`; the maximum
of the paper is one such choice. -/
theorem scale_sum {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (A : Finset (I → ℚ))
    (hA : ∀ a ∈ A, VH H a) {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2)
    (N : Finset ℤ) {ε : ℝ} (hε : 0 < ε) (f : ℤ → ℝ)
    (hf : ∀ n, f n = 0 ∨ ∃ x ∈ evals Θ A, f n = q n * x ∧ q n * x ≤ ε) :
    ∑ n ∈ N, f n ≤ (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + 3) * ε := by
  obtain ⟨S, hSE, hcard, hcov⟩ := height_bins_cover hH Θ A hA
  set R := sepC I H
  have hR : 1 ≤ R := one_le_sepC H
  have hLR : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR
  have hR0 : R ≠ 0 := by intro h0; linarith
  -- the majorant attached to one interval `[c, R c]`
  let h : ℝ → ℤ → ℝ := fun c n =>
    (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) +
      (if q n ≤ ε / (R * c) then q n * (R * c) else 0)
  have hnn : ∀ c ∈ S, ∀ n, 0 ≤ h c n := by
    intro c hc n
    have hc0 : 0 < c := evals_pos Θ A c (hSE hc)
    have hqn := hq0 n
    have a1 : (0 : ℝ) ≤ if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0 := by
      split_ifs
      · exact hε.le
      · exact le_rfl
    have a2 : (0 : ℝ) ≤ if q n ≤ ε / (R * c) then q n * (R * c) else 0 := by
      split_ifs
      · exact (mul_pos hqn (mul_pos (by linarith) hc0)).le
      · exact le_rfl
    exact add_nonneg a1 a2
  have hdom : ∀ n, f n ≤ ∑ c ∈ S, h c n := by
    intro n
    rcases hf n with h0 | ⟨x, hx, hfx, hxe⟩
    · rw [h0]
      exact sum_nonneg fun c hc => hnn c hc n
    · obtain ⟨c, hc, h3, h4⟩ := hcov x hx
      have hc0 : 0 < c := evals_pos Θ A c (hSE hc)
      have hRc : 0 < R * c := mul_pos (by linarith) hc0
      have hqn := hq0 n
      refine le_trans ?_ (single_le_sum (fun c hc => hnn c hc n) hc)
      have hle : q n * x ≤ q n * (R * c) := mul_le_mul_of_nonneg_left h4 hqn.le
      by_cases hsmall : q n ≤ ε / (R * c)
      · have a1 : (0 : ℝ) ≤ if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0 := by
          split_ifs
          · exact hε.le
          · exact le_rfl
        show f n ≤ (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) +
          (if q n ≤ ε / (R * c) then q n * (R * c) else 0)
        rw [if_pos hsmall, hfx]
        linarith
      · have hwin : ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R := by
          refine ⟨(not_le.mp hsmall).le, ?_⟩
          have e : ε / (R * c) * R = ε / c := by
            have hc0' : c ≠ 0 := hc0.ne'
            first
              | (field_simp; done)
              | (field_simp; ring)
          rw [e, le_div_iff₀ hc0]
          calc q n * c ≤ q n * x := mul_le_mul_of_nonneg_left h3 hqn.le
            _ ≤ ε := hxe
        show f n ≤ (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) +
          (if q n ≤ ε / (R * c) then q n * (R * c) else 0)
        rw [if_pos hwin, if_neg hsmall, add_zero, hfx]
        exact hxe
  -- one interval contributes at most `(log₂ R + 3) ε`
  have hone : ∀ c ∈ S, ∑ n ∈ N, h c n ≤ (Real.logb 2 R + 3) * ε := by
    intro c hc
    have hc0 : 0 < c := evals_pos Θ A c (hSE hc)
    have hRc : 0 < R * c := mul_pos (by linarith) hc0
    have hB : 0 < ε / (R * c) := div_pos hε hRc
    rw [sum_add_distrib]
    have s1 : ∑ n ∈ N, (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) =
        ((N.filter fun n => ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R).card : ℝ) * ε := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    have s2 : ∑ n ∈ N, (if q n ≤ ε / (R * c) then q n * (R * c) else 0) =
        (∑ n ∈ N.filter (fun n => q n ≤ ε / (R * c)), q n) * (R * c) := by
      rw [← sum_filter, sum_mul]
    have b1 := window_count hq0 hq N hB hR
    have b2 := geom_tail hq0 hq N hB
    rw [s1, s2]
    have b3 : ((N.filter fun n => ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R).card : ℝ) * ε ≤
        (Real.logb 2 R + 1) * ε := mul_le_mul_of_nonneg_right b1 hε.le
    have b4 : (∑ n ∈ N.filter (fun n => q n ≤ ε / (R * c)), q n) * (R * c) ≤
        2 * (ε / (R * c)) * (R * c) := mul_le_mul_of_nonneg_right b2 hRc.le
    have b5 : 2 * (ε / (R * c)) * (R * c) = 2 * ε := by
      rw [mul_assoc, div_mul_cancel₀ ε hRc.ne']
    linarith
  calc ∑ n ∈ N, f n ≤ ∑ n ∈ N, ∑ c ∈ S, h c n := sum_le_sum fun n _ => hdom n
    _ = ∑ c ∈ S, ∑ n ∈ N, h c n := sum_comm
    _ ≤ ∑ _c ∈ S, (Real.logb 2 R + 3) * ε := sum_le_sum hone
    _ = (S.card : ℝ) * ((Real.logb 2 R + 3) * ε) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card I : ℝ) * ((Real.logb 2 R + 3) * ε) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by linarith) hε.le)
    _ = (Fintype.card I : ℝ) * (Real.logb 2 R + 3) * ε := by ring

end

end TrilinearHilbert.Manuscript.Tiny

/-!
# Lemma 3.5 of the manuscript (p. 13): explicit constant and the two additions

* `cst_le`, `sepC_le`, `logb_sepC_le`: the separation factor `R = sepC I H` satisfies
  `log₂ R ≤ 5 (d+1)³ log₂(2H)`, i.e. `O(d³ log(2B))` as in the proof on p. 14.
* `bins_of_cover`, `scales_of_cover`, `sum_of_cover`: the three counting conclusions for any
  finite set covered by `d` intervals `[c, R c]`.
* `cover_approx`: a set whose elements are within a factor `K` above elements of a covered
  set is covered by the same intervals, with factor `R K`.
* **Suprema of finitely many evaluations** (`sup_mem_evals`): a nonzero maximum of finitely
  many evaluation magnitudes is itself an evaluation magnitude, so all conclusions apply.
* **Euclidean norms with `h` coordinates** (`euclid_between`, `euclid_cover`): such a norm is
  within the factor `√h` above one evaluation magnitude, so the conclusions hold with `R`
  replaced by `R √h`; this adds `d log₂ √h ≤ d log₂ h` to the bounds.
-/

namespace TrilinearHilbert.Manuscript.Tiny

open Finset Cramer
open scoped Classical

noncomputable section

/-! ### The explicit size of `R` -/

theorem cst_le (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : cst d H ≤ (2 * H) ^ (4 * d ^ 2 + 2 * d) := by
  set Z := 2 * H with hZ
  have hHZ : H ≤ Z := by omega
  have hd1 : d + 1 ≤ Z ^ d :=
    (Nat.lt_two_pow_self (n := d)).trans_le (Nat.pow_le_pow_left (by omega) d)
  have hfac : d.factorial ≤ (d + 1) ^ d :=
    (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left (by omega) d)
  have hHd : H ^ d ≤ Z ^ d := Nat.pow_le_pow_left hHZ d
  calc cst d H = H ^ d * (H ^ d * (d.factorial * ((d + 1) * (H ^ d * H ^ d)) ^ d)) := rfl
    _ ≤ Z ^ d * (Z ^ d * ((Z ^ d) ^ d * (Z ^ d * (Z ^ d * Z ^ d)) ^ d)) :=
        Nat.mul_le_mul hHd (Nat.mul_le_mul hHd (Nat.mul_le_mul
          (hfac.trans (Nat.pow_le_pow_left hd1 d))
          (Nat.pow_le_pow_left (Nat.mul_le_mul hd1 (Nat.mul_le_mul hHd hHd)) d)))
    _ = Z ^ (4 * d ^ 2 + 2 * d) := by ring

variable {I : Type*} [Fintype I]

theorem sepC_le {H : ℕ} (hH : 1 ≤ H) :
    sepC I H ≤ (((2 * H) ^ (5 * (Fintype.card I + 1) ^ 3) : ℕ) : ℝ) := by
  set d := Fintype.card I with hd
  set Z := 2 * H with hZ
  have hZ1 : 1 ≤ Z := by omega
  have hc1 := one_le_cst d hH
  have h1 : d * cst d H + 1 ≤ (d + 1) * cst d H := by
    calc d * cst d H + 1 ≤ d * cst d H + cst d H := Nat.add_le_add_left hc1 _
      _ = (d + 1) * cst d H := by ring
  have h2 : (d + 1) * cst d H ≤ Z ^ d * Z ^ (4 * d ^ 2 + 2 * d) :=
    Nat.mul_le_mul ((Nat.lt_two_pow_self (n := d)).trans_le (Nat.pow_le_pow_left (by omega) d))
      (cst_le d hH)
  have h3 : Z ^ d * Z ^ (4 * d ^ 2 + 2 * d) ≤ Z ^ (5 * (d + 1) ^ 3) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hZ1 (by nlinarith [Nat.zero_le (d ^ 3), Nat.zero_le (d ^ 2)])
  have h4 : d * cst d H + 1 ≤ Z ^ (5 * (d + 1) ^ 3) := h1.trans (h2.trans h3)
  have h5 : sepC I H = ((d * cst d H + 1 : ℕ) : ℝ) := by
    unfold sepC
    norm_cast
  rw [h5]
  exact_mod_cast h4

/-- **`log₂ R = O(d³ log(2H))`.** -/
theorem logb_sepC_le {H : ℕ} (hH : 1 ≤ H) :
    Real.logb 2 (sepC I H) ≤ 5 * ((Fintype.card I : ℝ) + 1) ^ 3 * Real.logb 2 (2 * H) := by
  have h1 := sepC_le (I := I) hH
  have h2 := one_le_sepC (I := I) H
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h1
  rw [Nat.cast_pow, Real.logb_pow] at h3
  push_cast at h3
  exact h3

/-! ### The conclusions for any covered set -/

section Cover

variable {E : Finset ℝ} {R : ℝ} {S : Finset ℝ} {d : ℕ}

theorem bins_of_cover (hR : 1 ≤ R) (hS0 : ∀ c ∈ S, 0 < c) (hcard : S.card ≤ d)
    (hcov : ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c) :
    ((E.image bin).card : ℝ) ≤ (d : ℝ) * (Real.logb 2 R + 2) := by
  have hL : 0 ≤ Real.logb 2 R + 2 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hR
    linarith
  let T : ℝ → Finset ℝ := fun c => E.filter fun x => c ≤ x ∧ x ≤ R * c
  have hsub : E.image bin ⊆ S.biUnion fun c => (T c).image bin := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨c, hc, h1, h2⟩ := hcov x hx
    exact mem_biUnion.mpr ⟨c, hc, mem_image_of_mem _ (mem_filter.mpr ⟨hx, h1, h2⟩)⟩
  have h1 : ((S.biUnion fun c => (T c).image bin).card : ℝ) ≤
      ∑ c ∈ S, (((T c).image bin).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  have h2 : ∀ c ∈ S, (((T c).image bin).card : ℝ) ≤ Real.logb 2 R + 2 := fun c hc =>
    bins_in_interval hR (hS0 c hc) (T c) fun x hx => (mem_filter.mp hx).2
  have h3 : ((E.image bin).card : ℝ) ≤ ((S.biUnion fun c => (T c).image bin).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have h4 := sum_le_sum h2
  rw [sum_const, nsmul_eq_mul] at h4
  have h5 : (S.card : ℝ) * (Real.logb 2 R + 2) ≤ (d : ℝ) * (Real.logb 2 R + 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL
  linarith

theorem scales_of_cover (hR : 1 ≤ R) (hS0 : ∀ c ∈ S, 0 < c) (hcard : S.card ≤ d)
    (hcov : ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c) {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n)
    (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ((N.filter fun n => ∃ x ∈ E, α ≤ q n * x ∧ q n * x ≤ β).card : ℝ) ≤
      (d : ℝ) * (Real.logb 2 R + Real.logb 2 (β / α) + 1) := by
  have hβα : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  set W := R * (β / α)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hR hβα
  have hlogW : Real.logb 2 W = Real.logb 2 R + Real.logb 2 (β / α) :=
    Real.logb_mul (by intro h0; linarith) (by intro h0; linarith)
  have hR0 : R ≠ 0 := by intro h0; linarith
  have hα0 : α ≠ 0 := hα.ne'
  let Win : ℝ → Finset ℤ := fun c =>
    N.filter fun n => α / (R * c) ≤ q n ∧ q n ≤ α / (R * c) * W
  have hsub : (N.filter fun n => ∃ x ∈ E, α ≤ q n * x ∧ q n * x ≤ β) ⊆ S.biUnion Win := by
    intro n hn
    obtain ⟨hnN, x, hx, h1, h2⟩ := mem_filter.mp hn
    obtain ⟨c, hc, h3, h4⟩ := hcov x hx
    have hc0 : 0 < c := hS0 c hc
    have hRc : 0 < R * c := mul_pos (by linarith) hc0
    have hqn := hq0 n
    refine mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hnN, ?_, ?_⟩⟩
    · rw [div_le_iff₀ hRc]
      calc α ≤ q n * x := h1
        _ ≤ q n * (R * c) := mul_le_mul_of_nonneg_left h4 hqn.le
    · have e : α / (R * c) * W = β / c := by
        show α / (R * c) * (R * (β / α)) = β / c
        have hc0' : c ≠ 0 := hc0.ne'
        first
          | (field_simp; done)
          | (field_simp; ring)
      rw [e, le_div_iff₀ hc0]
      calc q n * c ≤ q n * x := mul_le_mul_of_nonneg_left h3 hqn.le
        _ ≤ β := h2
  have h1 := card_le_card hsub
  have h2 : ((S.biUnion Win).card : ℝ) ≤ ∑ c ∈ S, ((Win c).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  have h3 : ∀ c ∈ S, ((Win c).card : ℝ) ≤ Real.logb 2 W + 1 := fun c hc =>
    window_count hq0 hq N (div_pos hα (mul_pos (by linarith) (hS0 c hc))) hW
  have h4 := sum_le_sum h3
  rw [sum_const, nsmul_eq_mul] at h4
  have hL : 0 ≤ Real.logb 2 W + 1 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hW
    linarith
  have h5 : (S.card : ℝ) * (Real.logb 2 W + 1) ≤ (d : ℝ) * (Real.logb 2 W + 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL
  have h6 : (((N.filter fun n => ∃ x ∈ E, α ≤ q n * x ∧ q n * x ≤ β).card : ℕ) : ℝ) ≤
      ((S.biUnion Win).card : ℝ) := by exact_mod_cast h1
  rw [hlogW] at h4 h5
  linarith

theorem sum_of_cover (hR : 1 ≤ R) (hS0 : ∀ c ∈ S, 0 < c) (hcard : S.card ≤ d)
    (hcov : ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c) {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n)
    (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {ε : ℝ} (hε : 0 < ε) (f : ℤ → ℝ)
    (hf : ∀ n, f n = 0 ∨ ∃ x ∈ E, f n = q n * x ∧ q n * x ≤ ε) :
    ∑ n ∈ N, f n ≤ (d : ℝ) * (Real.logb 2 R + 3) * ε := by
  have hLR : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR
  have hR0 : R ≠ 0 := by intro h0; linarith
  let h : ℝ → ℤ → ℝ := fun c n =>
    (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) +
      (if q n ≤ ε / (R * c) then q n * (R * c) else 0)
  have hnn : ∀ c ∈ S, ∀ n, 0 ≤ h c n := by
    intro c hc n
    have hc0 := hS0 c hc
    have hqn := hq0 n
    have a1 : (0 : ℝ) ≤ if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0 := by
      split_ifs
      · exact hε.le
      · exact le_rfl
    have a2 : (0 : ℝ) ≤ if q n ≤ ε / (R * c) then q n * (R * c) else 0 := by
      split_ifs
      · exact (mul_pos hqn (mul_pos (by linarith) hc0)).le
      · exact le_rfl
    exact add_nonneg a1 a2
  have hdom : ∀ n, f n ≤ ∑ c ∈ S, h c n := by
    intro n
    rcases hf n with h0 | ⟨x, hx, hfx, hxe⟩
    · rw [h0]
      exact sum_nonneg fun c hc => hnn c hc n
    · obtain ⟨c, hc, h3, h4⟩ := hcov x hx
      have hc0 := hS0 c hc
      have hqn := hq0 n
      refine le_trans ?_ (single_le_sum (fun c hc => hnn c hc n) hc)
      have hle : q n * x ≤ q n * (R * c) := mul_le_mul_of_nonneg_left h4 hqn.le
      by_cases hsmall : q n ≤ ε / (R * c)
      · have a1 : (0 : ℝ) ≤ if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0 := by
          split_ifs
          · exact hε.le
          · exact le_rfl
        show f n ≤ (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) +
          (if q n ≤ ε / (R * c) then q n * (R * c) else 0)
        rw [if_pos hsmall, hfx]
        linarith
      · have hwin : ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R := by
          refine ⟨(not_le.mp hsmall).le, ?_⟩
          have e : ε / (R * c) * R = ε / c := by
            have hc0' : c ≠ 0 := hc0.ne'
            first
              | (field_simp; done)
              | (field_simp; ring)
          rw [e, le_div_iff₀ hc0]
          calc q n * c ≤ q n * x := mul_le_mul_of_nonneg_left h3 hqn.le
            _ ≤ ε := hxe
        show f n ≤ (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) +
          (if q n ≤ ε / (R * c) then q n * (R * c) else 0)
        rw [if_pos hwin, if_neg hsmall, add_zero, hfx]
        exact hxe
  have hone : ∀ c ∈ S, ∑ n ∈ N, h c n ≤ (Real.logb 2 R + 3) * ε := by
    intro c hc
    have hc0 := hS0 c hc
    have hRc : 0 < R * c := mul_pos (by linarith) hc0
    have hB : 0 < ε / (R * c) := div_pos hε hRc
    rw [sum_add_distrib]
    have s1 : ∑ n ∈ N, (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) =
        ((N.filter fun n => ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R).card : ℝ) * ε := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    have s2 : ∑ n ∈ N, (if q n ≤ ε / (R * c) then q n * (R * c) else 0) =
        (∑ n ∈ N.filter (fun n => q n ≤ ε / (R * c)), q n) * (R * c) := by
      rw [← sum_filter, sum_mul]
    have b1 := window_count hq0 hq N hB hR
    have b2 := geom_tail hq0 hq N hB
    rw [s1, s2]
    have b3 : ((N.filter fun n => ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R).card : ℝ) * ε ≤
        (Real.logb 2 R + 1) * ε := mul_le_mul_of_nonneg_right b1 hε.le
    have b4 : (∑ n ∈ N.filter (fun n => q n ≤ ε / (R * c)), q n) * (R * c) ≤
        2 * (ε / (R * c)) * (R * c) := mul_le_mul_of_nonneg_right b2 hRc.le
    have b5 : 2 * (ε / (R * c)) * (R * c) = 2 * ε := by
      rw [mul_assoc, div_mul_cancel₀ ε hRc.ne']
    linarith
  calc ∑ n ∈ N, f n ≤ ∑ n ∈ N, ∑ c ∈ S, h c n := sum_le_sum fun n _ => hdom n
    _ = ∑ c ∈ S, ∑ n ∈ N, h c n := sum_comm
    _ ≤ ∑ _c ∈ S, (Real.logb 2 R + 3) * ε := sum_le_sum hone
    _ = (S.card : ℝ) * ((Real.logb 2 R + 3) * ε) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * ((Real.logb 2 R + 3) * ε) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by linarith) hε.le)
    _ = (d : ℝ) * (Real.logb 2 R + 3) * ε := by ring

/-- Values within a factor `K` above a covered set are covered with factor `R K`. -/
theorem cover_approx {E' : Finset ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hcov : ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c)
    (happ : ∀ v ∈ E', ∃ u ∈ E, u ≤ v ∧ v ≤ K * u) :
    ∀ v ∈ E', ∃ c ∈ S, c ≤ v ∧ v ≤ (R * K) * c := by
  intro v hv
  obtain ⟨u, hu, h1, h2⟩ := happ v hv
  obtain ⟨c, hc, h3, h4⟩ := hcov u hu
  refine ⟨c, hc, h3.trans h1, ?_⟩
  calc v ≤ K * u := h2
    _ ≤ K * (R * c) := mul_le_mul_of_nonneg_left h4 hK
    _ = (R * K) * c := by ring

end Cover

/-! ### Suprema of several evaluations -/

/-- A nonzero maximum of finitely many evaluation magnitudes is an evaluation magnitude. -/
theorem sup_mem_evals (Θ : I → ℝ) (A : Finset (I → ℚ)) (T : Finset (I → ℚ)) (hTA : T ⊆ A)
    (hT : T.Nonempty) :
    ∃ a ∈ T, (∀ b ∈ T, |ev Θ b| ≤ |ev Θ a|) ∧ (ev Θ a ≠ 0 → |ev Θ a| ∈ evals Θ A) := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image T (fun b => |ev Θ b|) hT
  exact ⟨a, ha, hmax, fun h0 => mem_image.mpr ⟨a, mem_filter.mpr ⟨hTA ha, h0⟩, rfl⟩⟩

/-! ### Euclidean norms of evaluation vectors -/

/-- A Euclidean norm of `h` numbers is between their largest absolute value and `√h` times it. -/
theorem euclid_between {h : ℕ} (hh : 1 ≤ h) (y : Fin h → ℝ) :
    ∃ j, |y j| ≤ Real.sqrt (∑ i, y i ^ 2) ∧ Real.sqrt (∑ i, y i ^ 2) ≤ Real.sqrt h * |y j| := by
  have hne : (univ : Finset (Fin h)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j, _, hmax⟩ := exists_max_image univ (fun i => |y i|) hne
  have hsum0 : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  refine ⟨j, ?_, ?_⟩
  · rw [Real.le_sqrt (abs_nonneg _) hsum0, sq_abs]
    exact single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
  · have h1 : ∑ i, y i ^ 2 ≤ (h : ℝ) * |y j| ^ 2 := by
      calc ∑ i, y i ^ 2 ≤ ∑ _i : Fin h, |y j| ^ 2 := sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hmax i (mem_univ i)) 2
        _ = (h : ℝ) * |y j| ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc Real.sqrt (∑ i, y i ^ 2) ≤ Real.sqrt ((h : ℝ) * |y j| ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt h * |y j| := by
          rw [Real.sqrt_mul (Nat.cast_nonneg h), Real.sqrt_sq (abs_nonneg _)]

/-- The Euclidean norm of the evaluations of a family of `h` coefficient vectors. -/
def enorm (Θ : I → ℝ) {h : ℕ} (a : Fin h → I → ℚ) : ℝ := Real.sqrt (∑ i, ev Θ (a i) ^ 2)

/-- The nonzero Euclidean norms for a finite set of families. -/
def enorms (Θ : I → ℝ) {h : ℕ} (Y : Finset (Fin h → I → ℚ)) : Finset ℝ :=
  (Y.filter fun a => enorm Θ a ≠ 0).image (enorm Θ)

/-- All coefficient vectors occurring in the families. -/
def coords {h : ℕ} (Y : Finset (Fin h → I → ℚ)) : Finset (I → ℚ) := Y.biUnion fun a => univ.image a

/-- Each nonzero Euclidean norm is within the factor `√h` above an evaluation magnitude. -/
theorem enorms_approx (Θ : I → ℝ) {h : ℕ} (hh : 1 ≤ h) (Y : Finset (Fin h → I → ℚ)) :
    ∀ v ∈ enorms Θ Y, ∃ u ∈ evals Θ (coords Y), u ≤ v ∧ v ≤ Real.sqrt h * u := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  obtain ⟨haY, hne⟩ := mem_filter.mp ha
  obtain ⟨j, h1', h2'⟩ := euclid_between hh fun i => ev Θ (a i)
  have h1 : |ev Θ (a j)| ≤ Real.sqrt (∑ i, ev Θ (a i) ^ 2) := h1'
  have h2 : Real.sqrt (∑ i, ev Θ (a i) ^ 2) ≤ Real.sqrt h * |ev Θ (a j)| := h2'
  have hj : ev Θ (a j) ≠ 0 := by
    intro h0
    apply hne
    have h3 : Real.sqrt (∑ i, ev Θ (a i) ^ 2) ≤ 0 := by
      rw [h0, abs_zero, mul_zero] at h2
      exact h2
    exact le_antisymm h3 (Real.sqrt_nonneg _)
  refine ⟨|ev Θ (a j)|, mem_image.mpr ⟨a j, mem_filter.mpr ⟨?_, hj⟩, rfl⟩, h1, h2⟩
  exact mem_biUnion.mpr ⟨a, haY, mem_image_of_mem _ (mem_univ j)⟩

theorem one_le_sqrt_nat {h : ℕ} (hh : 1 ≤ h) : (1 : ℝ) ≤ Real.sqrt h := by
  rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg h), one_pow]
  exact_mod_cast hh

/-- **Euclidean norms, cover.**  `d` intervals with factor `R √h`. -/
theorem euclid_cover {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {h : ℕ} (hh : 1 ≤ h)
    (Y : Finset (Fin h → I → ℚ)) (hY : ∀ a ∈ Y, ∀ i, VH H (a i)) :
    ∃ S : Finset ℝ, (∀ c ∈ S, 0 < c) ∧ S.card ≤ Fintype.card I ∧
      ∀ v ∈ enorms Θ Y, ∃ c ∈ S, c ≤ v ∧ v ≤ (sepC I H * Real.sqrt h) * c := by
  have hA : ∀ a ∈ coords Y, VH H a := by
    intro b hb
    obtain ⟨a, haY, hb'⟩ := mem_biUnion.mp hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb'
    exact hY a haY i
  obtain ⟨S, hSE, hcard, hcov⟩ := height_bins_cover hH Θ (coords Y) hA
  exact ⟨S, fun c hc => evals_pos Θ _ c (hSE hc), hcard,
    cover_approx (Real.sqrt_nonneg _) hcov (enorms_approx Θ hh Y)⟩

/-- **Euclidean norms, bins**: at most `d (log₂ R + log₂ √h + 2)` dyadic bins. -/
theorem euclid_bins {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {h : ℕ} (hh : 1 ≤ h)
    (Y : Finset (Fin h → I → ℚ)) (hY : ∀ a ∈ Y, ∀ i, VH H (a i)) :
    (((enorms Θ Y).image bin).card : ℝ) ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) + 2) := by
  obtain ⟨S, hS0, hcard, hcov⟩ := euclid_cover hH Θ hh Y hY
  have hR := one_le_sepC (I := I) H
  have hs := one_le_sqrt_nat hh
  have h1 := bins_of_cover (one_le_mul_of_one_le_of_one_le hR hs) hS0 hcard hcov
  have hlog : Real.logb 2 (sepC I H * Real.sqrt h) =
      Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) :=
    Real.logb_mul (by intro h0; linarith) (by intro h0; linarith)
  rw [hlog] at h1
  linarith

/-- **Euclidean norms, scales.** -/
theorem euclid_scales {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {h : ℕ} (hh : 1 ≤ h)
    (Y : Finset (Fin h → I → ℚ)) (hY : ∀ a ∈ Y, ∀ i, VH H (a i)) {q : ℤ → ℝ}
    (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) :
    ((N.filter fun n => ∃ x ∈ enorms Θ Y, α ≤ q n * x ∧ q n * x ≤ β).card : ℝ) ≤
      (Fintype.card I : ℝ) *
        (Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) + Real.logb 2 (β / α) + 1) := by
  obtain ⟨S, hS0, hcard, hcov⟩ := euclid_cover hH Θ hh Y hY
  have hR := one_le_sepC (I := I) H
  have hs := one_le_sqrt_nat hh
  have h1 := scales_of_cover (one_le_mul_of_one_le_of_one_le hR hs) hS0 hcard hcov hq0 hq N hα hαβ
  have hlog : Real.logb 2 (sepC I H * Real.sqrt h) =
      Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) :=
    Real.logb_mul (by intro h0; linarith) (by intro h0; linarith)
  rw [hlog] at h1
  exact h1

/-- **Euclidean norms, sum of maxima.** -/
theorem euclid_sum {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {h : ℕ} (hh : 1 ≤ h)
    (Y : Finset (Fin h → I → ℚ)) (hY : ∀ a ∈ Y, ∀ i, VH H (a i)) {q : ℤ → ℝ}
    (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {ε : ℝ} (hε : 0 < ε)
    (f : ℤ → ℝ) (hf : ∀ n, f n = 0 ∨ ∃ x ∈ enorms Θ Y, f n = q n * x ∧ q n * x ≤ ε) :
    ∑ n ∈ N, f n ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) + 3) * ε := by
  obtain ⟨S, hS0, hcard, hcov⟩ := euclid_cover hH Θ hh Y hY
  have hR := one_le_sepC (I := I) H
  have hs := one_le_sqrt_nat hh
  have h1 := sum_of_cover (one_le_mul_of_one_le_of_one_le hR hs) hS0 hcard hcov hq0 hq N hε f hf
  have hlog : Real.logb 2 (sepC I H * Real.sqrt h) =
      Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) :=
    Real.logb_mul (by intro h0; linarith) (by intro h0; linarith)
  rw [hlog] at h1
  exact h1

/-- `log₂ √h ≤ log₂ h`, so the additions are at most `d log₂ h`, as stated in the paper. -/
theorem logb_sqrt_le {h : ℕ} (hh : 1 ≤ h) :
    Real.logb 2 (Real.sqrt h) ≤ Real.logb 2 h := by
  have h1 := one_le_sqrt_nat hh
  have h2 : Real.sqrt h ≤ h := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg h)]
    have h3 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) h2

end

end TrilinearHilbert.Manuscript.Tiny

/-!
# Fourth moment

Lemma 7.2, p.55. Finite resonant Fourier coefficient sum: the two
pairings bound its mass by twice the squared L² coefficient energy.

## Main declarations

* Definitions: `fourthMomentResonant`.
* Results: `integer_resonance`, `resonant_fourth_mass`, `resonant_complex_product`, `complex_fourth_mass`.
-/

noncomputable section
namespace TrilinearHilbert
open scoped BigOperators

/-- Exact selection rule for the two Fourier averages. -/
def fourthMomentResonant (a b c d : ℤ) : Prop :=
  a+b = c+d ∧ a^2+b^2 = c^2+d^2

instance (a b c d : ℤ) : Decidable (fourthMomentResonant a b c d) := by
  unfold fourthMomentResonant
  infer_instance

theorem integer_resonance (a b c d : ℤ) (h : fourthMomentResonant a b c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  obtain ⟨hs,hq⟩ := h
  have hs' : (a:ℝ)+(b:ℝ) = (c:ℝ)+(d:ℝ) := by exact_mod_cast hs
  have hq' : (a:ℝ)^2+(b:ℝ)^2 = (c:ℝ)^2+(d:ℝ)^2 := by exact_mod_cast hq
  rcases fourth_moment_pairings _ _ _ _ hs' hq' with h | h
  · left
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · right
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- Bound the complete finite resonant sum, including repeated indices. The diagonal is counted at most twice; no
number-of-modes loss. -/
theorem resonant_fourth_mass (s : Finset ℤ) (w : ℤ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
      if fourthMomentResonant a b c d then w a*w b else 0) ≤
        2*(∑ a ∈ s, w a)^2 := by
  classical
  have hpoint (a b c d : ℤ) (ha : a ∈ s) (hb : b ∈ s) :
      (if fourthMomentResonant a b c d then w a*w b else 0) ≤
      (if c=a ∧ d=b then w a*w b else 0) +
      (if c=b ∧ d=a then w a*w b else 0) := by
    have hn := mul_nonneg (hw a ha) (hw b hb)
    by_cases h : fourthMomentResonant a b c d
    · rcases integer_resonance a b c d h with ⟨hc,hd⟩ | ⟨hd,hc⟩
      · subst c; subst d
        simp only [if_pos h, eq_self, true_and, and_true, if_true]
        split_ifs <;> linarith
      · subst c; subst d
        simp only [if_pos h, eq_self, true_and, and_true, if_true]
        split_ifs <;> linarith
    · rw [if_neg h]
      split_ifs <;> linarith
  have hpair (a b : ℤ) (ha : a ∈ s) (hb : b ∈ s) :
      (∑ c ∈ s, ∑ d ∈ s,
        ((if c=a ∧ d=b then w a*w b else 0) +
        (if c=b ∧ d=a then w a*w b else 0))) = 2*(w a*w b) := by
    have hsingle (u v : ℤ) (hu : u ∈ s) (hv : v ∈ s) :
        (∑ c ∈ s, ∑ d ∈ s, if c=u ∧ d=v then w a*w b else 0) = w a*w b := by
      rw [Finset.sum_eq_single u]
      · simp only [eq_self, true_and]
        rw [Finset.sum_eq_single v]
        · simp
        · intro j _ hj
          simp [hj]
        · intro h
          exact (h hv).elim
      · intro j _ hj
        simp [hj]
      · intro h
        exact (h hu).elim
    simp only [Finset.sum_add_distrib]
    rw [hsingle a b ha hb, hsingle b a hb ha]
    ring

  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
        ((if c=a ∧ d=b then w a*w b else 0) +
        (if c=b ∧ d=a then w a*w b else 0)) := by
      exact Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb =>
        Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun d _ => hpoint a b c d ha hb))))
    _ = ∑ a ∈ s, ∑ b ∈ s, 2*(w a*w b) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_congr rfl (fun b hb => hpair a b ha hb)
    _ = _ := by
      calc
        _ = ∑ a ∈ s, 2*(w a*(∑ b ∈ s, w b)) := by
          apply Finset.sum_congr rfl
          intro a _
          simp only [Finset.mul_sum]
        _ = 2*(∑ a ∈ s, w a*(∑ b ∈ s, w b)) := by
          simp only [Finset.mul_sum]
        _ = 2*((∑ a ∈ s, w a)*(∑ b ∈ s, w b)) := by
          rw [Finset.sum_mul]
        _ = _ := by ring

/-- On resonance the complex Fourier product equals the positive
coefficient weight used above. -/
theorem resonant_complex_product (f : ℤ → ℂ) (a b c d : ℤ)
    (h : fourthMomentResonant a b c d) :
    f a*f b*star (f c*f d) = ((‖f a‖^2*‖f b‖^2 : ℝ) : ℂ) := by
  rcases integer_resonance a b c d h with ⟨hc,hd⟩ | ⟨hd,hc⟩
  · subst c; subst d
    rw [energy_star_self, norm_mul]
    push_cast <;> ring
  · subst c; subst d
    rw [mul_comm (f b) (f a), energy_star_self, norm_mul]
    push_cast <;> ring

/-- Fourier-polynomial fourth-moment coefficient bound after both
orthogonality selections have been applied. -/
theorem complex_fourth_mass (s : Finset ℤ) (f : ℤ → ℂ) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
      if fourthMomentResonant a b c d then (f a*f b*star (f c*f d)).re else 0) ≤
        2*(∑ a ∈ s, ‖f a‖^2)^2 := by
  have he : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
      if fourthMomentResonant a b c d then (f a*f b*star (f c*f d)).re else 0) =
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
        if fourthMomentResonant a b c d then ‖f a‖^2*‖f b‖^2 else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    split_ifs with h
    · rw [resonant_complex_product f a b c d h]
      norm_cast
    · rfl
  rw [he]
  exact resonant_fourth_mass s (fun a => ‖f a‖^2) (by intro a ha; positivity)

end TrilinearHilbert

end

/-!
# Lemma 3.5: covers by packets

Finite separated covers, and the consequence for integer scales.

## Main declarations

* Results: `separated_net`, `separated_scale_count`, `no_bounded_relation_at_maximum`.
-/

namespace TrilinearHilbert
open scoped BigOperators

/-- Construct a maximal separated net by finite insertion. Unlike a
preassigned collection of intervals, both the centers and the covering
property are obtained from the input finite set. -/
theorem separated_net (S : Finset ℝ) (W : ℝ) (hW : 0 ≤ W) :
    ∃ P : Finset ℝ, P ⊆ S ∧
      (∀ x ∈ S, ∃ y ∈ P, |x-y| ≤ W) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → W < |x-y|) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨P, hPS, hc, hs⟩ := ih
    by_cases h : ∃ y ∈ P, |a-y| ≤ W
    · refine ⟨P, ?_, ?_, hs⟩
      · intro x hx
        exact Finset.mem_insert_of_mem (hPS hx)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h
        · exact hc x hx
    · refine ⟨insert a P, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hPS hx)
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hx
        · exact ⟨a, Finset.mem_insert_self _ _, by simpa [hxa] using hW⟩
        · obtain ⟨y, hy, hxy⟩ := hc x hx
          exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩
      · intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with hxa | hx
        · rcases Finset.mem_insert.mp hy with hya | hy
          · exact (hne (hxa.trans hya.symm)).elim
          · rw [hxa]
            exact lt_of_not_ge (fun hh => h ⟨y, hy, hh⟩)
        · rcases Finset.mem_insert.mp hy with hya | hy
          · rw [hya, abs_sub_comm]
            exact lt_of_not_ge (fun hh => h ⟨x, hx, hh⟩)
          · exact hs x hx y hy hne

/-- A dimension/packing bound on separated centers now implies a bound
for the full family of integer scales; the annulus width is paid per center. All coordinates here are
logarithms, so a common shift is harmless. -/
theorem separated_scale_count (S : Finset ℝ) (W U : ℝ) (d : ℕ)
    (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hpack : ∀ P : Finset ℝ, P ⊆ S →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → W < |x-y|) → P.card ≤ d)
    (N : Finset ℤ)
    (hN : ∀ n ∈ N, ∃ x ∈ S, (n:ℝ) ≤ x ∧ x ≤ (n:ℝ)+U) :
    (N.card : ℝ) ≤ (d:ℝ)*(2*W+U+1) := by
  obtain ⟨P, hPS, hc, hs⟩ := separated_net S W hW
  have hcard : (P.card : ℝ) ≤ (d:ℝ) := by exact_mod_cast hpack P hPS hs
  have hcover : ∀ n ∈ N, ∃ p ∈ P, p-W-U ≤ (n:ℝ) ∧ (n:ℝ) ≤ p+W := by
    intro n hn
    obtain ⟨x, hx, h1, h2⟩ := hN n hn
    obtain ⟨p, hp, hab⟩ := hc x hx
    rw [abs_le] at hab
    exact ⟨p, hp, by linarith, by linarith⟩
  have h := corrected_packet_count P (fun p => p-W-U) (fun p => p+W)
    (2*W) U N (by linarith) hU (by intro p hp; linarith)
    (by intro p hp; linarith) hcover
  exact h.trans (mul_le_mul_of_nonneg_right hcard (by linarith))

/-- A bounded integer dependence cannot involve a dominating last value. -/
theorem no_bounded_relation_at_maximum {I : Type*} [DecidableEq I]
    (s : Finset I) (j : I) (hj : j ∈ s) (c : I → ℤ) (v : I → ℝ)
    (H M : ℝ) (hH : 0 ≤ H) (hM : 0 ≤ M) (hc : c j ≠ 0)
    (hcoeff : ∀ i ∈ s, |(c i:ℝ)| ≤ H)
    (hval : ∀ i ∈ s.erase j, |v i| ≤ M)
    (hgap : (s.erase j).card * H * M < |v j|) :
    (∑ i ∈ s, (c i:ℝ)*v i) ≠ 0 := by
  apply dominant_integer_relation s j hj c v H M hH hM hc _ hgap
  intro i hi
  exact ⟨hcoeff i (Finset.mem_of_mem_erase hi), hval i hi⟩

end TrilinearHilbert
