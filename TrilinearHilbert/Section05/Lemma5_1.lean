/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section03.Lemma3_4
import TrilinearHilbert.Section03.Lemma3_5
import TrilinearHilbert.Section04.Lemma4_11
import TrilinearHilbert.Section04.Lemma4_12
import TrilinearHilbert.Section04.Lemma4_6
import TrilinearHilbert.Section05.Lemma5_3_Telescope
import TrilinearHilbert.Section05.Lemma5_5
import TrilinearHilbert.Section10.BaseExpansion

/-!
# Lemma 5.1

## Contents

1. Lemma 5.1 (p. 31): the frequency multiplicity of the retained rows
2. Lemma 5.1 (p. 31): the square-function estimate
3. Lemma 5.1 (pp. 30–31): exceptional scales and clumps of centers
4. Lemma 5.1 (p. 31): the combined coefficient of a clump
5. Lemma 5.1 (p. 31): the mean-zero bumps
6. Lemma 5.1 (p. 31): the kernel as a sum of tensor products of mean-zero bumps
7. Lemma 5.1 (p. 31): the scale sum for the linear clumps
8. Lemma 5.1 (pp. 29-31): admissible sequences of inputs
9. Lemma 5.1 (p. 31): the kernel in the coordinates `(y_i, y_j)`
10. Lemma 5.1: from the project's kernels and forms to the two-coordinate form
11. Lemma 5.1 (pp. 29-31): projection sequences are admissible
12. Lemma 5.1 (pp. 30-31): absolute bounds at each depth, the tail, and the assembly
13. Lemma 5.1 (pp. 30-31): the scale sum for a finite catalog
14. Lemma 5.1 (p. 30): the finite catalog of an atom at one scale
15. Lemma 5.1 (p. 30): the single-scale bound and the change of cutoff
16. Lemma 5.1 (p. 30): a scale sum for one separated term
-/

/-!
# Lemma 5.1 (p. 31): the frequency multiplicity of the retained rows

At every retained scale `n` there is an interval length `q n` and a finite set `C n` of centers,
separated by at least `1/q n`.  For a frequency `ξ` the rows see `ξ` through the weight
`mw(q n (ξ - ν))`, `mw(s) = s²/(1 + s⁴)`.

* `sep_card` — separated points in an interval;
* `bins_sum` — if for every `ℓ` at most `B` scales have a center with `2^ℓ ≤ q n |ξ - ν| ≤ 2^(ℓ+1)`,
  then `∑_n ∑_{ν ∈ C n} mw(q n (ξ - ν)) ≤ 80 B`, uniformly in the number of scales;
* `scales_of_heights` — the height bins (Lemma 3.5) give such a `B` for centers that are evaluations of
  bounded height: "applied to the original horizontal parameters, the fixed modulation, and `ξ`";
* `multiplicity` — the two together.

The paper says that the total multiplicity of the shell `ℓ` is `poly(K)(1 + 2^ℓ)`; this is that count,
already summed against the weight.
-/

namespace TrilinearHilbert.Manuscript.ScaleSum

open Finset Tiny Cramer
open scoped Classical

noncomputable section

/-- The weight `s²/(1 + s⁴)`. -/
def mw (s : ℝ) : ℝ := s ^ 2 / (1 + s ^ 4)

theorem mw_nonneg (s : ℝ) : 0 ≤ mw s := by
  unfold mw
  positivity

theorem mw_abs (s : ℝ) : mw |s| = mw s := by
  unfold mw
  have h4 : |s| ^ 4 = s ^ 4 := by
    calc |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
      _ = (s ^ 2) ^ 2 := by rw [sq_abs]
      _ = s ^ 4 := by ring
  rw [sq_abs, h4]

theorem mw_le_sq (s : ℝ) : mw s ≤ s ^ 2 := by
  unfold mw
  exact div_le_self (sq_nonneg s) (by linarith [pow_nonneg (sq_nonneg s) 2, (by ring : (s ^ 2) ^ 2 = s ^ 4)])

theorem mw_le_inv {s : ℝ} (hs : 0 < s) : mw s ≤ (s ^ 2)⁻¹ := by
  unfold mw
  have h1 : 0 < s ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h1]
  have e : s ^ 2 * s ^ 2 = s ^ 4 := by ring
  linarith

theorem mw_zero : mw 0 = 0 := by
  unfold mw
  norm_num

/-! ### Separated points -/

/-- Points of `[c - R, c + R]` with pairwise distances at least `d`. -/
theorem sep_card {S : Finset ℝ} {c R d : ℝ} (hd : 0 < d) (hR : 0 ≤ R)
    (hS : ∀ x ∈ S, |c - x| ≤ R) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ |x - y|) :
    (S.card : ℝ) ≤ 2 * R / d + 1 := by
  set φ : ℝ → ℕ := fun x => ⌊(x - (c - R)) / d⌋₊ with hφ
  have hx0 : ∀ x ∈ S, 0 ≤ (x - (c - R)) / d := fun x hx => by
    have := abs_le.1 (hS x hx)
    exact div_nonneg (by linarith) hd.le
  have hmaps : ∀ x ∈ S, φ x ∈ range (⌊2 * R / d⌋₊ + 1) := fun x hx => by
    rw [mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    have := abs_le.1 (hS x hx)
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hinj : Set.InjOn φ (S : Set ℝ) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    have a1 := Nat.floor_le (hx0 x hx)
    have a2 := Nat.lt_floor_add_one ((x - (c - R)) / d)
    have b1 := Nat.floor_le (hx0 y hy)
    have b2 := Nat.lt_floor_add_one ((y - (c - R)) / d)
    have e : ⌊(x - (c - R)) / d⌋₊ = ⌊(y - (c - R)) / d⌋₊ := hxy
    rw [e] at a1 a2
    have e1 : (x - (c - R)) / d - (y - (c - R)) / d = (x - y) / d := by ring
    have h2 : |(x - y) / d| < 1 := by
      rw [← e1, abs_lt]
      constructor <;> linarith
    rw [abs_div, abs_of_pos hd, div_lt_one hd] at h2
    linarith
  have h1 := card_le_card_of_injOn φ hmaps hinj
  rw [card_range] at h1
  calc (S.card : ℝ) ≤ ((⌊2 * R / d⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (⌊2 * R / d⌋₊ : ℝ) + 1 := by push_cast; rfl
    _ ≤ 2 * R / d + 1 := by linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ 2 * R) hd.le)]

/-! ### Dyadic sums over all integers -/

theorem int_geom (T : Finset ℤ) : ∑ l ∈ T, (1 / 2 : ℝ) ^ l.natAbs ≤ 4 := by
  set N := T.sup Int.natAbs + 1 with hN
  have hmaps : ∀ l ∈ T, l.natAbs ∈ range N := fun l hl => by
    rw [mem_range, hN]
    exact Nat.lt_succ_of_le (le_sup (f := Int.natAbs) hl)
  rw [← sum_fiberwise_of_maps_to (g := Int.natAbs) hmaps]
  have h1 : ∀ n ∈ range N, ∑ l ∈ T.filter (fun l => l.natAbs = n), (1 / 2 : ℝ) ^ l.natAbs ≤
      2 * (1 / 2 : ℝ) ^ n := by
    intro n _
    have h2 : T.filter (fun l => l.natAbs = n) ⊆ {(n : ℤ), -(n : ℤ)} := by
      intro l hl
      have h3 := (mem_filter.1 hl).2
      rw [mem_insert, mem_singleton, ← h3]
      exact Int.natAbs_eq l
    have h4 : ((T.filter fun l => l.natAbs = n).card : ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card h2).trans card_le_two
    calc ∑ l ∈ T.filter (fun l => l.natAbs = n), (1 / 2 : ℝ) ^ l.natAbs
        = ∑ l ∈ T.filter (fun l => l.natAbs = n), (1 / 2 : ℝ) ^ n :=
          sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]
      _ = ((T.filter fun l => l.natAbs = n).card : ℝ) * (1 / 2 : ℝ) ^ n := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  linarith [Predictor.half_geom N]

/-! ### The sum over the retained scales -/

/-- The dyadic index of a positive number. -/
def dy (s : ℝ) : ℤ := Int.log 2 s

theorem dy_le {s : ℝ} (hs : 0 < s) : (2 : ℝ) ^ dy s ≤ s := by
  have h := Int.zpow_log_le_self (b := 2) (by norm_num) hs
  exact_mod_cast h

theorem lt_dy (s : ℝ) : s < (2 : ℝ) ^ (dy s + 1) := by
  have h := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) s
  exact_mod_cast h

/-- The weight on the shell `ℓ`, against the number of separated centers in it. -/
theorem shell_weight {s : ℝ} (hs : 0 < s) :
    mw s * (4 * (2 : ℝ) ^ dy s + 1) ≤ 20 * (1 / 2 : ℝ) ^ (dy s).natAbs := by
  set l := dy s with hl
  have h1 := dy_le hs
  have h2 := lt_dy s
  rw [← hl] at h1 h2
  rw [zpow_add_one₀ (by norm_num)] at h2
  have hp : (0 : ℝ) < 2 ^ l := zpow_pos (by norm_num) l
  rcases le_or_gt 0 l with h0 | h0
  · have e : (1 / 2 : ℝ) ^ l.natAbs = ((2 : ℝ) ^ l)⁻¹ := by
      have e1 : l = (l.natAbs : ℤ) := (Int.natAbs_of_nonneg h0).symm
      conv_rhs => rw [e1, zpow_natCast]
      rw [one_div, inv_pow]
    have h1l : (1 : ℝ) ≤ 2 ^ l := one_le_zpow₀ (by norm_num) h0
    rw [e]
    have h3 : mw s ≤ (((2 : ℝ) ^ l) ^ 2)⁻¹ :=
      (mw_le_inv hs).trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le h1 2))
    calc mw s * (4 * 2 ^ l + 1) ≤ (((2 : ℝ) ^ l) ^ 2)⁻¹ * (5 * 2 ^ l) :=
          mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      _ = 5 * ((2 : ℝ) ^ l)⁻¹ := by
          field_simp
      _ ≤ 20 * ((2 : ℝ) ^ l)⁻¹ :=
          mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.2 hp.le)
  · have e : (1 / 2 : ℝ) ^ l.natAbs = (2 : ℝ) ^ l := by
      have e1 : l = -(l.natAbs : ℤ) := by
        rcases Int.natAbs_eq l with h | h
        · have h' : (0 : ℤ) ≤ (l.natAbs : ℤ) := Int.natCast_nonneg _
          linarith
        · exact h
      conv_rhs => rw [e1, zpow_neg, zpow_natCast]
      rw [one_div, inv_pow]
    have h1l : (2 : ℝ) ^ l ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) h0.le
    rw [e]
    have h3 : mw s ≤ 4 * (2 : ℝ) ^ l := by
      refine (mw_le_sq s).trans ?_
      calc s ^ 2 ≤ ((2 : ℝ) ^ l * 2) ^ 2 := pow_le_pow_left₀ hs.le h2.le 2
        _ = 4 * ((2 : ℝ) ^ l * 2 ^ l) := by ring
        _ ≤ 4 * ((2 : ℝ) ^ l * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1l hp.le) (by norm_num)
        _ = 4 * (2 : ℝ) ^ l := by ring
    calc mw s * (4 * 2 ^ l + 1) ≤ 4 * (2 : ℝ) ^ l * 5 :=
          mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      _ = 20 * (2 : ℝ) ^ l := by ring

/-- **The multiplicity bound.** -/
theorem bins_sum {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {C : ℤ → Finset ℝ}
    (hsep : ∀ n ∈ N, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → (q n)⁻¹ ≤ |x - y|) {ξ B : ℝ}
    (hB : ∀ l : ℤ, ((N.filter fun n => ∃ ν ∈ C n, (2 : ℝ) ^ l ≤ q n * |ξ - ν| ∧
      q n * |ξ - ν| ≤ (2 : ℝ) ^ (l + 1)).card : ℝ) ≤ B) :
    ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤ 80 * B := by
  -- pairs (scale, center) with nonzero distance
  set Pi : Finset (Σ _ : ℤ, ℝ) := N.sigma C with hPi
  set s : (Σ _ : ℤ, ℝ) → ℝ := fun p => q p.1 * |ξ - p.2| with hs
  set Q := Pi.filter fun p => p.2 ≠ ξ with hQ
  have hsQ : ∀ p ∈ Q, 0 < s p := fun p hp =>
    mul_pos (hq _) (abs_pos.2 (sub_ne_zero.2 (Ne.symm (mem_filter.1 hp).2)))
  have h1 : ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) = ∑ p ∈ Q, mw (s p) := by
    have e1 : ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) = ∑ p ∈ Pi, mw (s p) := by
      rw [hPi, sum_sigma]
      refine sum_congr rfl fun n _ => sum_congr rfl fun ν _ => ?_
      show mw (q n * (ξ - ν)) = mw (q n * |ξ - ν|)
      rw [← mw_abs, abs_mul, abs_of_pos (hq n)]
    rw [e1, hQ]
    symm
    apply sum_filter_of_ne
    intro p _ hp h
    refine hp ?_
    show mw (q p.1 * |ξ - p.2|) = 0
    rw [h, sub_self, abs_zero, mul_zero, mw_zero]
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) (hB 0)
  set T := Q.image fun p => dy (s p) with hT
  have hmaps : ∀ p ∈ Q, dy (s p) ∈ T := fun p hp => mem_image_of_mem _ hp
  rw [h1, ← sum_fiberwise_of_maps_to (g := fun p => dy (s p)) hmaps]
  have h2 : ∀ l ∈ T, ∑ p ∈ Q.filter (fun p => dy (s p) = l), mw (s p) ≤
      B * (20 * (1 / 2 : ℝ) ^ l.natAbs) := by
    intro l _
    -- the scales that occur
    set Nl := N.filter fun n => ∃ ν ∈ C n, (2 : ℝ) ^ l ≤ q n * |ξ - ν| ∧
      q n * |ξ - ν| ≤ (2 : ℝ) ^ (l + 1) with hNl
    set Ql := Q.filter fun p => dy (s p) = l with hQl
    have hp2 : (0 : ℝ) < 2 ^ l := zpow_pos (by norm_num) l
    have hmem : ∀ p ∈ Ql, p.1 ∈ N ∧ p.2 ∈ C p.1 ∧ 0 < s p ∧ dy (s p) = l := fun p hp => by
      obtain ⟨a1, a2⟩ := mem_filter.1 hp
      have a3 := mem_sigma.1 (mem_filter.1 a1).1
      exact ⟨a3.1, a3.2, hsQ p a1, a2⟩
    have hbd : ∀ p ∈ Ql, (2 : ℝ) ^ l ≤ s p ∧ s p < (2 : ℝ) ^ (l + 1) := fun p hp => by
      obtain ⟨_, _, a3, a4⟩ := hmem p hp
      have b1 := dy_le a3
      have b2 := lt_dy (s p)
      rw [a4] at b1 b2
      exact ⟨b1, b2⟩
    have hsub : Ql ⊆ Nl.sigma fun n => (C n).filter fun ν => |ξ - ν| ≤ (2 : ℝ) ^ (l + 1) / q n := by
      intro p hp
      obtain ⟨a1, a2, _, _⟩ := hmem p hp
      obtain ⟨b1, b2⟩ := hbd p hp
      refine mem_sigma.2 ⟨mem_filter.2 ⟨a1, p.2, a2, b1, b2.le⟩, mem_filter.2 ⟨a2, ?_⟩⟩
      rw [le_div_iff₀ (hq _), mul_comm]
      exact b2.le
    have hcard : (Ql.card : ℝ) ≤ B * (4 * (2 : ℝ) ^ l + 1) := by
      have c1 : (Ql.card : ℝ) ≤ ∑ n ∈ Nl,
          (((C n).filter fun ν => |ξ - ν| ≤ (2 : ℝ) ^ (l + 1) / q n).card : ℝ) := by
        have c2 := card_le_card hsub
        rw [card_sigma] at c2
        exact_mod_cast c2
      refine c1.trans ?_
      have c3 : ∀ n ∈ Nl, (((C n).filter fun ν => |ξ - ν| ≤ (2 : ℝ) ^ (l + 1) / q n).card : ℝ) ≤
          4 * (2 : ℝ) ^ l + 1 := by
        intro n hn
        have hnN := (mem_filter.1 hn).1
        have hqn := hq n
        have c4 := sep_card (S := (C n).filter fun ν => |ξ - ν| ≤ (2 : ℝ) ^ (l + 1) / q n)
          (inv_pos.2 hqn) (div_nonneg (zpow_nonneg (by norm_num) _) hqn.le)
          (fun x hx => (mem_filter.1 hx).2)
          (fun x hx y hy hxy => hsep n hnN x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 hxy)
        refine c4.trans (le_of_eq ?_)
        rw [zpow_add_one₀ (by norm_num), div_inv_eq_mul]
        have hqn0 := hqn.ne'
        first
          | (field_simp; done)
          | (field_simp; ring)
      refine (sum_le_sum c3).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hB l) (by positivity)
    have hterm : ∀ p ∈ Ql, mw (s p) ≤ 20 * (1 / 2 : ℝ) ^ l.natAbs / (4 * (2 : ℝ) ^ l + 1) := by
      intro p hp
      obtain ⟨_, _, a3, a4⟩ := hmem p hp
      have b := shell_weight a3
      rw [a4] at b
      rwa [le_div_iff₀ (by positivity)]
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    have h5 : (4 * (2 : ℝ) ^ l + 1) ≠ 0 := by positivity
    rw [mul_assoc, mul_div_cancel₀ _ h5]
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum, ← mul_sum]
  have h3 := int_geom T
  calc B * (20 * ∑ l ∈ T, (1 / 2 : ℝ) ^ l.natAbs) ≤ B * (20 * 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num)) hB0
    _ = 80 * B := by ring

/-! ### Height bins -/

variable {I : Type*} [Fintype I]

theorem BH_neg {H : ℕ} {x : ℚ} (h : BH H x) : BH H (-x) := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  refine ⟨-p, q, h1, h2, by rwa [abs_neg], ?_⟩
  rw [h4]
  push_cast
  ring

theorem BH_one {H : ℕ} (hH : 1 ≤ H) : BH H 1 :=
  ⟨1, 1, one_pos, hH, by rw [abs_one]; exact_mod_cast hH, by norm_num⟩

/-- **The number of scales on which some center is at distance about `2^ℓ/q n` from `ξ`.** -/
theorem scales_of_heights {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n)
    (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) (C : ℤ → Finset ℝ)
    (hC : ∀ n ∈ N, ∀ ν ∈ C n, ∃ b : I → ℚ, VH H b ∧ ν = ev Θ b) (ξ : ℝ) (l : ℤ) :
    ((N.filter fun n => ∃ ν ∈ C n, (2 : ℝ) ^ l ≤ q n * |ξ - ν| ∧
      q n * |ξ - ν| ≤ (2 : ℝ) ^ (l + 1)).card : ℝ) ≤
      ((Fintype.card I : ℝ) + 1) * (Real.logb 2 (sepC (Option I) H) + 2) := by
  set Θ' : Option I → ℝ := fun o => o.elim ξ Θ with hΘ'
  -- the difference vectors
  have hvec : ∀ n ∈ N, ∀ ν ∈ C n, ∃ b : Option I → ℚ, VH H b ∧ ξ - ν = ev Θ' b := by
    intro n hn ν hν
    obtain ⟨b, hb, rfl⟩ := hC n hn ν hν
    refine ⟨fun o => o.elim 1 fun i => -b i, fun o => ?_, ?_⟩
    · cases o with
      | none => exact BH_one hH
      | some i => exact BH_neg (hb i)
    · unfold ev
      rw [Fintype.sum_option]
      show ξ - _ = ((1 : ℚ) : ℝ) * ξ + ∑ i, ((-b i : ℚ) : ℝ) * Θ i
      rw [Rat.cast_one, one_mul, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring
  choose! bv hbv1 hbv2 using hvec
  set A : Finset (Option I → ℚ) := (N.sigma C).image fun p => bv p.1 p.2 with hA
  have hAH : ∀ a ∈ A, VH H a := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
    have hp' := mem_sigma.1 hp
    exact hbv1 p.1 hp'.1 p.2 hp'.2
  have hp2 : (0 : ℝ) < 2 ^ l := zpow_pos (by norm_num) l
  have hle : (2 : ℝ) ^ l ≤ 2 ^ (l + 1) := by
    rw [zpow_add_one₀ (by norm_num)]
    linarith
  have h1 := scales_count hH Θ' A hAH hq0 hq N hp2 hle
  have hlog : Real.logb 2 ((2 : ℝ) ^ (l + 1) / 2 ^ l) = 1 := by
    rw [zpow_add_one₀ (by norm_num), mul_div_cancel_left₀ _ hp2.ne',
      Real.logb_self_eq_one (by norm_num)]
  rw [hlog, Fintype.card_option] at h1
  push_cast at h1
  have h2 : (N.filter fun n => ∃ ν ∈ C n, (2 : ℝ) ^ l ≤ q n * |ξ - ν| ∧
      q n * |ξ - ν| ≤ (2 : ℝ) ^ (l + 1)) ⊆
      N.filter fun n => ∃ x ∈ evals Θ' A, (2 : ℝ) ^ l ≤ q n * x ∧ q n * x ≤ (2 : ℝ) ^ (l + 1) := by
    intro n hn
    obtain ⟨hnN, ν, hν, a1, a2⟩ := mem_filter.1 hn
    refine mem_filter.2 ⟨hnN, |ξ - ν|, ?_, a1, a2⟩
    have hne : ev Θ' (bv n ν) ≠ 0 := by
      rw [← hbv2 n hnN ν hν]
      intro h0
      rw [h0, abs_zero, mul_zero] at a1
      linarith
    rw [hbv2 n hnN ν hν]
    exact mem_image.2 ⟨bv n ν, mem_filter.2
      ⟨mem_image.2 ⟨⟨n, ν⟩, mem_sigma.2 ⟨hnN, hν⟩, rfl⟩, hne⟩, rfl⟩
  have h3 : ((N.filter fun n => ∃ ν ∈ C n, (2 : ℝ) ^ l ≤ q n * |ξ - ν| ∧
      q n * |ξ - ν| ≤ (2 : ℝ) ^ (l + 1)).card : ℝ) ≤ ((N.filter fun n => ∃ x ∈ evals Θ' A,
        (2 : ℝ) ^ l ≤ q n * x ∧ q n * x ≤ (2 : ℝ) ^ (l + 1)).card : ℝ) := by
    exact_mod_cast card_le_card h2
  linarith

/-- **Multiplicity of the retained rows**: polynomial in the number of parameters and in the logarithm
of the height, uniformly in the number of scales. -/
theorem multiplicity {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n)
    (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) (C : ℤ → Finset ℝ)
    (hC : ∀ n ∈ N, ∀ ν ∈ C n, ∃ b : I → ℚ, VH H b ∧ ν = ev Θ b)
    (hsep : ∀ n ∈ N, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → (q n)⁻¹ ≤ |x - y|) (ξ : ℝ) :
    ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤
      80 * (((Fintype.card I : ℝ) + 1) * (Real.logb 2 (sepC (Option I) H) + 2)) :=
  bins_sum hq0 hsep fun l => scales_of_heights hH Θ hq0 hq N C hC ξ l

end

end TrilinearHilbert.Manuscript.ScaleSum

/-!
# Lemma 5.1 (p. 31): the square-function estimate

The rows are `W_{I,ν} F = |I|^{-1/2} ∫ e(νy) ω_I(y) F(y) dy`, where `ω_I` is a mean-zero bump on `I`,
written here as the derivative of a bump `Ω_I` supported in `I`.

* `Bumps` — bumps on disjoint sets of measure at most `r`: `|Ω| ≤ A r`, `|Ω''| ≤ A/r`;
* `disj_sq` — orthogonality of functions with disjoint supports;
* `pairing` — `∫ h e(ν·) ĝ = ∫ ĥ(ξ) g(ξ + ν) dξ`;
* `weight_identity` — `|ĥ(ξ)|² = mw(r ξ) (r²/(4π²) |(h')^(ξ)|² + (4π²/r²) |Ĥ(ξ)|²)` for `h = H'`; this is
  the Poincaré inequality for small frequencies and the integration by parts for large ones at once;
* `one_center` — the rows of one scale and one center are bounded by `50 A² r ∫ mw(r(ξ-ν)) |g|²`;
* `bessel_schwartz`, `bessel_L2` — **the Bessel estimate**, jointly over scales, intervals and centers,
  for a multiplicity bound `S`;
* **`bessel_heights`** — with the multiplicity from the height bins: the squared bound is polynomial in
  the number of parameters and in the logarithm of the height, uniformly in the number of scales.

The paper splits the input into shells `|ξ + ν| ≍ 2^ℓ/|I|` and sums the row norms over `ℓ`.  The weight
`mw` replaces the splitting, and no square root of the multiplicity is needed.  The fixed bounded
multiplier `ψ` of the paper is part of `F` here.
-/

namespace TrilinearHilbert.Manuscript.SquareFunction

open MeasureTheory Finset ScaleSum SchwartzMap FourierTransform Real
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ### Disjoint supports -/

variable {κ : Type*}

theorem disj_sq {S : κ → Set ℝ} (hSm : ∀ k, MeasurableSet (S k))
    (hdis : ∀ k l, k ≠ l → Disjoint (S k) (S l)) {r B : ℝ} (hr : 0 ≤ r)
    (hvol : ∀ k, volume (S k) ≤ ENNReal.ofReal r) {φ : κ → ℝ → ℂ} (hB : ∀ k y, ‖φ k y‖ ≤ B)
    (hv : ∀ k y, y ∉ S k → φ k y = 0) (J : Finset κ) (a : κ → ℂ) :
    ∫ y, ‖∑ k ∈ J, a k * φ k y‖ ^ 2 ≤ B ^ 2 * r * ∑ k ∈ J, ‖a k‖ ^ 2 := by
  have hfin : ∀ k, volume (S k) ≠ ⊤ := fun k => ((hvol k).trans_lt ENNReal.ofReal_lt_top).ne
  have hi : ∀ k ∈ J, Integrable ((S k).indicator fun _ : ℝ => ‖a k‖ ^ 2 * B ^ 2) := fun k _ =>
    (integrable_indicator_iff (hSm k)).2 (integrableOn_const (hfin k))
  have hpt : ∀ y, ‖∑ k ∈ J, a k * φ k y‖ ^ 2 ≤
      ∑ k ∈ J, (S k).indicator (fun _ : ℝ => ‖a k‖ ^ 2 * B ^ 2) y := by
    intro y
    have hnn : ∀ k ∈ J, 0 ≤ (S k).indicator (fun _ : ℝ => ‖a k‖ ^ 2 * B ^ 2) y := fun k _ =>
      Set.indicator_nonneg (fun _ _ => by positivity) y
    by_cases h : ∃ k ∈ J, y ∈ S k
    · obtain ⟨k, hk, hy⟩ := h
      have e : ∑ l ∈ J, a l * φ l y = a k * φ k y := by
        refine sum_eq_single k (fun l _ hl => ?_) fun h => absurd hk h
        have : y ∉ S l := fun hy' => Set.disjoint_left.1 (hdis l k hl) hy' hy
        rw [hv l y this, mul_zero]
      rw [e, norm_mul, mul_pow]
      refine le_trans ?_ (single_le_sum
        (f := fun k => (S k).indicator (fun _ : ℝ => ‖a k‖ ^ 2 * B ^ 2) y) hnn hk)
      show ‖a k‖ ^ 2 * ‖φ k y‖ ^ 2 ≤ (S k).indicator (fun _ : ℝ => ‖a k‖ ^ 2 * B ^ 2) y
      rw [Set.indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB k y) 2) (sq_nonneg _)
    · have e : ∑ l ∈ J, a l * φ l y = 0 := sum_eq_zero fun l hl => by
        rw [hv l y fun hy => h ⟨l, hl, hy⟩, mul_zero]
      rw [e, norm_zero, zero_pow two_ne_zero]
      exact sum_nonneg hnn
  calc ∫ y, ‖∑ k ∈ J, a k * φ k y‖ ^ 2
      ≤ ∫ y, ∑ k ∈ J, (S k).indicator (fun _ : ℝ => ‖a k‖ ^ 2 * B ^ 2) y :=
        integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_finsetSum J hi)
          (ae_of_all _ hpt)
    _ = ∑ k ∈ J, volume.real (S k) • (‖a k‖ ^ 2 * B ^ 2) := by
        rw [integral_finsetSum J hi]
        exact sum_congr rfl fun k _ => integral_indicator_const _ (hSm k)
    _ ≤ ∑ k ∈ J, r * (‖a k‖ ^ 2 * B ^ 2) := by
        refine sum_le_sum fun k _ => ?_
        rw [smul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact ENNReal.toReal_le_of_le_ofReal hr (hvol k)
    _ = B ^ 2 * r * ∑ k ∈ J, ‖a k‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring

/-! ### Fourier transforms of Schwartz functions -/

/-- `e(x) = exp(2πix)`. -/
def ee (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

theorem ee_norm (x : ℝ) : ‖ee x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ee_continuous : Continuous ee := by
  unfold ee
  fun_prop

theorem ft_eq (g : ℝ → ℂ) (y : ℝ) : 𝓕 g y = ∫ v : ℝ, ee (-(v * y)) * g v := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  show Complex.exp (((-2 * π * v * y : ℝ) : ℂ) * Complex.I) • g v = _
  unfold ee
  rw [smul_eq_mul]
  congr 3
  ring

/-- The translate `g(· + ν)`. -/
def tr (ν : ℝ) (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ (-ν) g

theorem tr_apply (ν : ℝ) (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) : tr ν g ξ = g (ξ + ν) := by
  show g (ξ - -ν) = g (ξ + ν)
  rw [sub_neg_eq_add]

theorem ft_tr (ν : ℝ) (g : 𝓢(ℝ, ℂ)) (y : ℝ) : 𝓕 (tr ν g) y = ee (ν * y) * 𝓕 g y := by
  have e1 : 𝓕 (tr ν g) y = ∫ v : ℝ, ee (-(v * y)) * g (v + ν) := by
    refine (ft_eq (fun v => tr ν g v) y).trans ?_
    exact integral_congr_ae (ae_of_all _ fun v => by
      show ee (-(v * y)) * tr ν g v = ee (-(v * y)) * g (v + ν)
      rw [tr_apply])
  have e2 : 𝓕 g y = ∫ v : ℝ, ee (-(v * y)) * g v := ft_eq (fun v => g v) y
  have e3 := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun v : ℝ => ee (ν * y) * (ee (-(v * y)) * g v)) ν
  rw [e1, e2, ← integral_const_mul, ← e3]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  show ee (-(v * y)) * g (v + ν) = ee (ν * y) * (ee (-((v + ν) * y)) * g (v + ν))
  rw [← mul_assoc, ← ee_add]
  congr 2
  ring

/-- **The pairing** in frequency space. -/
theorem pairing (h g : 𝓢(ℝ, ℂ)) (ν : ℝ) :
    ∫ y, h y * (ee (ν * y) * 𝓕 g y) = ∫ ξ, 𝓕 h ξ * g (ξ + ν) := by
  have h1 := integral_fourier_mul_eq h (tr ν g)
  calc ∫ y, h y * (ee (ν * y) * 𝓕 g y) = ∫ y, h y * 𝓕 (tr ν g) y :=
        integral_congr_ae (ae_of_all _ fun y => by
          show h y * (ee (ν * y) * 𝓕 g y) = h y * 𝓕 (tr ν g) y
          rw [ft_tr])
    _ = ∫ ξ, 𝓕 h ξ * tr ν g ξ := h1.symm
    _ = _ := integral_congr_ae (ae_of_all _ fun ξ => by
          show 𝓕 h ξ * tr ν g ξ = 𝓕 h ξ * g (ξ + ν)
          rw [tr_apply])

/-- The derivative, as a Schwartz function. -/
def dd (H : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := derivCLM ℂ ℂ H

theorem dd_apply (H : 𝓢(ℝ, ℂ)) (y : ℝ) : dd H y = deriv H y := rfl

theorem ft_dd (H : 𝓢(ℝ, ℂ)) (ξ : ℝ) : 𝓕 (dd H) ξ = (2 * π * Complex.I * ξ) * 𝓕 H ξ := by
  have h := congrFun (Real.fourier_deriv (f := fun y => H y) H.integrable H.differentiable
    (dd H).integrable) ξ
  exact h

theorem ft_dd_norm (H : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ‖𝓕 (dd H) ξ‖ = 2 * π * |ξ| * ‖𝓕 H ξ‖ := by
  rw [ft_dd, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_one]
  congr 3
  norm_num

/-- The quantity controlled by `H` and `H''`. -/
def kap (r : ℝ) (H : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ℝ :=
  r ^ 2 / (4 * π ^ 2) * ‖𝓕 (dd (dd H)) ξ‖ ^ 2 + 4 * π ^ 2 / r ^ 2 * ‖𝓕 H ξ‖ ^ 2

theorem kap_nonneg (r : ℝ) (H : 𝓢(ℝ, ℂ)) (ξ : ℝ) : 0 ≤ kap r H ξ := by
  unfold kap
  positivity

theorem weight_identity {r : ℝ} (hr : 0 < r) (H : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    ‖𝓕 (dd H) ξ‖ ^ 2 = mw (r * ξ) * kap r H ξ := by
  unfold kap mw
  rw [ft_dd_norm (dd H), ft_dd_norm H]
  set x := ‖𝓕 H ξ‖ with hx
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hr0 : r ≠ 0 := hr.ne'
  have h1 : (1 + (r * ξ) ^ 4) ≠ 0 := by positivity
  have h2 : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
  have e1 : (2 * π * |ξ| * x) ^ 2 = 4 * π ^ 2 * ξ ^ 2 * x ^ 2 := by
    rw [mul_pow, mul_pow, h2]
    ring
  have e2 : (2 * π * |ξ| * (2 * π * |ξ| * x)) ^ 2 = 16 * π ^ 4 * ξ ^ 4 * x ^ 2 := by
    calc (2 * π * |ξ| * (2 * π * |ξ| * x)) ^ 2 = 16 * π ^ 4 * (|ξ| ^ 2) ^ 2 * x ^ 2 := by ring
      _ = 16 * π ^ 4 * ξ ^ 4 * x ^ 2 := by
          rw [h2]
          ring
  rw [e1, e2]
  have e3 : r ^ 2 / (4 * π ^ 2) * (16 * π ^ 4 * ξ ^ 4 * x ^ 2) + 4 * π ^ 2 / r ^ 2 * x ^ 2 =
      4 * π ^ 2 * x ^ 2 / r ^ 2 * (1 + (r * ξ) ^ 4) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e3, div_mul_eq_mul_div, eq_div_iff h1]
  first
    | (field_simp; done)
    | (field_simp; ring)

theorem sq_int (f : 𝓢(ℝ, ℂ)) : Integrable fun y => ‖f y‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).1 (f.memLp 2)

theorem kap_int (r : ℝ) (H : 𝓢(ℝ, ℂ)) : Integrable (kap r H) :=
  ((sq_int (𝓕 (dd (dd H)))).const_mul _).add ((sq_int (𝓕 H)).const_mul _)

theorem kap_integral (r : ℝ) (H : 𝓢(ℝ, ℂ)) : ∫ ξ, kap r H ξ =
    r ^ 2 / (4 * π ^ 2) * (∫ y, ‖dd (dd H) y‖ ^ 2) + 4 * π ^ 2 / r ^ 2 * ∫ y, ‖H y‖ ^ 2 := by
  have h := integral_add ((sq_int (𝓕 (dd (dd H)))).const_mul (r ^ 2 / (4 * π ^ 2)))
    ((sq_int (𝓕 H)).const_mul (4 * π ^ 2 / r ^ 2))
  rw [integral_const_mul, integral_const_mul, integral_norm_sq_fourier, integral_norm_sq_fourier] at h
  exact h

theorem mw_le_one (s : ℝ) : mw s ≤ 1 := by
  unfold mw
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg (s ^ 2)]

theorem mw_continuous : Continuous mw := by
  unfold mw
  exact (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 4)) fun s => by
    show (1 : ℝ) + s ^ 4 ≠ 0
    positivity

theorem mw_int (r ν : ℝ) (g : 𝓢(ℝ, ℂ)) : Integrable fun ξ => mw (r * (ξ - ν)) * ‖g ξ‖ ^ 2 := by
  refine (sq_int g).mono' ?_ (ae_of_all _ fun ξ => ?_)
  · exact ((mw_continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      (g.continuous.norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (mw_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (mw_le_one _)

/-- Weighted arithmetic–geometric mean. -/
theorem amgm {x b m k l : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hl : 0 < l) (hx : x ^ 2 = m * k) :
    x * b ≤ l / 2 * k + 1 / (2 * l) * (m * b ^ 2) := by
  have h0 : 0 ≤ l / 2 * k + 1 / (2 * l) * (m * b ^ 2) := by positivity
  refine le_of_sq_le_sq ?_ h0
  have h1 : (l / 2 * k) * (1 / (2 * l) * (m * b ^ 2)) = (x * b) ^ 2 / 4 := by
    rw [mul_pow, hx]
    have := hl.ne'
    first
      | (field_simp; done)
      | (field_simp; ring)
  nlinarith [sq_nonneg (l / 2 * k - 1 / (2 * l) * (m * b ^ 2))]

/-- One combined bump against the input. -/
theorem one_bump {r : ℝ} (hr : 0 < r) (H g : 𝓢(ℝ, ℂ)) (ν : ℝ) {l : ℝ} (hl : 0 < l) :
    ‖∫ y, dd H y * (ee (ν * y) * 𝓕 g y)‖ ≤
      l / 2 * (r ^ 2 / (4 * π ^ 2) * (∫ y, ‖dd (dd H) y‖ ^ 2) + 4 * π ^ 2 / r ^ 2 * ∫ y, ‖H y‖ ^ 2) +
        1 / (2 * l) * ∫ ξ, mw (r * (ξ - ν)) * ‖g ξ‖ ^ 2 := by
  have hsh : ∫ ξ, mw (r * ξ) * ‖g (ξ + ν)‖ ^ 2 = ∫ ξ, mw (r * (ξ - ν)) * ‖g ξ‖ ^ 2 := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun ξ : ℝ => mw (r * (ξ - ν)) * ‖g ξ‖ ^ 2) ν]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    show mw (r * ξ) * ‖g (ξ + ν)‖ ^ 2 = mw (r * (ξ + ν - ν)) * ‖g (ξ + ν)‖ ^ 2
    rw [add_sub_cancel_right]
  have hi2 : Integrable fun ξ => mw (r * ξ) * ‖g (ξ + ν)‖ ^ 2 := by
    have h := (mw_int r ν g).comp_add_right ν
    refine h.congr (ae_of_all _ fun ξ => ?_)
    show mw (r * (ξ + ν - ν)) * ‖g (ξ + ν)‖ ^ 2 = mw (r * ξ) * ‖g (ξ + ν)‖ ^ 2
    rw [add_sub_cancel_right]
  have hi1 := kap_int r H
  rw [pairing, ← kap_integral, ← hsh, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ => norm_nonneg _)
    ((hi1.const_mul _).add (hi2.const_mul _)) (ae_of_all _ fun ξ => ?_)
  show ‖𝓕 (dd H) ξ * g (ξ + ν)‖ ≤
    l / 2 * kap r H ξ + 1 / (2 * l) * (mw (r * ξ) * ‖g (ξ + ν)‖ ^ 2)
  rw [norm_mul]
  exact amgm (mw_nonneg _) (kap_nonneg r H ξ) hl (weight_identity hr H ξ)

/-! ### One scale and one center -/

/-- Bumps `Ω k` on disjoint sets of measure at most `r`. -/
structure Bumps (S : κ → Set ℝ) (A r : ℝ) (Ω : κ → 𝓢(ℝ, ℂ)) : Prop where
  meas : ∀ k, MeasurableSet (S k)
  disj : ∀ k l, k ≠ l → Disjoint (S k) (S l)
  vol : ∀ k, volume (S k) ≤ ENNReal.ofReal r
  b0 : ∀ k y, ‖Ω k y‖ ≤ A * r
  v0 : ∀ k y, y ∉ S k → Ω k y = 0
  b2 : ∀ k y, ‖dd (dd (Ω k)) y‖ ≤ A / r
  v2 : ∀ k y, y ∉ S k → dd (dd (Ω k)) y = 0

/-- The row without its normalization: `∫ e(νy) ω(y) F(y) dy`, `ω = Ω'`. -/
def rowW (Ω : 𝓢(ℝ, ℂ)) (ν : ℝ) (F : ℝ → ℂ) : ℂ := ∫ y, dd Ω y * (ee (ν * y) * F y)

theorem comb_apply (J : Finset κ) (a : κ → ℂ) (Ω : κ → 𝓢(ℝ, ℂ)) (y : ℝ) :
    (∑ k ∈ J, a k • Ω k) y = ∑ k ∈ J, a k * Ω k y := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    first
      | rfl
      | (rw [sum_empty, sum_empty]; rfl)
  | insert k J hk ih =>
    rw [sum_insert hk, sum_insert hk, ← ih]
    rfl

theorem dd_comb (J : Finset κ) (a : κ → ℂ) (Ω : κ → 𝓢(ℝ, ℂ)) :
    dd (∑ k ∈ J, a k • Ω k) = ∑ k ∈ J, a k • dd (Ω k) := by
  unfold dd
  rw [map_sum]
  exact sum_congr rfl fun k _ => map_smul _ _ _

theorem row_int (Ω : 𝓢(ℝ, ℂ)) (ν : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Integrable fun y => dd Ω y * (ee (ν * y) * g y) := by
  have h1 : MemLp (fun y => ee (ν * y) * g y) 2 (volume : Measure ℝ) := by
    refine MemLp.of_le (g.memLp 2 volume) ?_ (ae_of_all _ fun y => ?_)
    · exact ((ee_continuous.comp (continuous_const.mul continuous_id)).mul
        g.continuous).aestronglyMeasurable
    · rw [norm_mul, ee_norm, one_mul]
  exact ((dd Ω).memLp 2).integrable_mul h1

/-- **The rows of one scale and one center.** -/
theorem one_center {S : κ → Set ℝ} {A r : ℝ} (hA : 0 < A) (hr : 0 < r) {Ω : κ → 𝓢(ℝ, ℂ)}
    (hΩ : Bumps S A r Ω) (J : Finset κ) (ν : ℝ) (g : 𝓢(ℝ, ℂ)) :
    ∑ k ∈ J, ‖rowW (Ω k) ν fun y => 𝓕 g y‖ ^ 2 ≤
      50 * A ^ 2 * r * ∫ ξ, mw (r * (ξ - ν)) * ‖g ξ‖ ^ 2 := by
  set W : κ → ℂ := fun k => rowW (Ω k) ν fun y => 𝓕 g y with hW
  set X := ∑ k ∈ J, ‖W k‖ ^ 2 with hX
  set M := ∫ ξ, mw (r * (ξ - ν)) * ‖g ξ‖ ^ 2 with hM
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  set H : 𝓢(ℝ, ℂ) := ∑ k ∈ J, conj (W k) • Ω k with hH
  have hc : ∑ k ∈ J, ‖conj (W k)‖ ^ 2 = X := sum_congr rfl fun k _ => by rw [Complex.norm_conj]
  -- duality
  have h1 : ∫ y, dd H y * (ee (ν * y) * 𝓕 g y) = (X : ℂ) := by
    have e1 : ∀ y, dd H y * (ee (ν * y) * 𝓕 g y) =
        ∑ k ∈ J, conj (W k) * (dd (Ω k) y * (ee (ν * y) * 𝓕 g y)) := by
      intro y
      rw [hH, dd_comb, comb_apply J (fun k => conj (W k)) (fun k => dd (Ω k)) y, sum_mul]
      exact sum_congr rfl fun k _ => mul_assoc _ _ _
    rw [integral_congr_ae (ae_of_all _ e1),
      integral_finsetSum J fun k _ => (row_int (Ω k) ν (𝓕 g)).const_mul _, hX, Complex.ofReal_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    show conj (W k) * W k = _
    rw [Complex.conj_mul', Complex.ofReal_pow]
  -- the two energies
  have h2 : ∫ y, ‖H y‖ ^ 2 ≤ (A * r) ^ 2 * r * X := by
    rw [← hc]
    have h := disj_sq hΩ.meas hΩ.disj hr.le hΩ.vol (φ := fun k y => Ω k y) hΩ.b0 hΩ.v0 J
      fun k => conj (W k)
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_))) h
    show ‖H y‖ ^ 2 = ‖∑ k ∈ J, conj (W k) * Ω k y‖ ^ 2
    rw [hH, comb_apply]
  have h3 : ∫ y, ‖dd (dd H) y‖ ^ 2 ≤ (A / r) ^ 2 * r * X := by
    rw [← hc]
    have h := disj_sq hΩ.meas hΩ.disj hr.le hΩ.vol (φ := fun k y => dd (dd (Ω k)) y) hΩ.b2 hΩ.v2 J
      fun k => conj (W k)
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_))) h
    show ‖dd (dd H) y‖ ^ 2 = ‖∑ k ∈ J, conj (W k) * dd (dd (Ω k)) y‖ ^ 2
    rw [hH, dd_comb, dd_comb J (fun k => conj (W k)) fun k => dd (Ω k),
      comb_apply J (fun k => conj (W k)) fun k => dd (dd (Ω k))]
  set K := 50 * A ^ 2 * r with hK
  have hK0 : 0 < K := by positivity
  have hπ3 : 3 < π := Real.pi_gt_three
  have hπ4 : π < 3.15 := Real.pi_lt_d2
  have hen : r ^ 2 / (4 * π ^ 2) * (∫ y, ‖dd (dd H) y‖ ^ 2) +
      4 * π ^ 2 / r ^ 2 * ∫ y, ‖H y‖ ^ 2 ≤ K * X := by
    have c1 : r ^ 2 / (4 * π ^ 2) ≤ r ^ 2 := by
      refine div_le_self (sq_nonneg r) ?_
      nlinarith
    have c2 : 4 * π ^ 2 / r ^ 2 ≤ 49 / r ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg r)
      nlinarith
    have d1 : r ^ 2 / (4 * π ^ 2) * ∫ y, ‖dd (dd H) y‖ ^ 2 ≤ r ^ 2 * ((A / r) ^ 2 * r * X) :=
      mul_le_mul c1 h3 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg r)
    have d2 : 4 * π ^ 2 / r ^ 2 * ∫ y, ‖H y‖ ^ 2 ≤ 49 / r ^ 2 * ((A * r) ^ 2 * r * X) :=
      mul_le_mul c2 h2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    have hr0 : r ≠ 0 := hr.ne'
    have e1 : r ^ 2 * ((A / r) ^ 2 * r * X) = A ^ 2 * r * X := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    have e2 : 49 / r ^ 2 * ((A * r) ^ 2 * r * X) = 49 * (A ^ 2 * r * X) := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    have e3 : K * X = 50 * (A ^ 2 * r * X) := by
      rw [hK]
      ring
    linarith
  have h4 : X ≤ K⁻¹ / 2 * (r ^ 2 / (4 * π ^ 2) * (∫ y, ‖dd (dd H) y‖ ^ 2) +
      4 * π ^ 2 / r ^ 2 * ∫ y, ‖H y‖ ^ 2) + 1 / (2 * K⁻¹) * M := by
    have h := one_bump hr H g ν (inv_pos.2 hK0)
    rw [h1, Complex.norm_real, Real.norm_of_nonneg hX0] at h
    exact h
  have h5 : K⁻¹ / 2 * (r ^ 2 / (4 * π ^ 2) * (∫ y, ‖dd (dd H) y‖ ^ 2) +
      4 * π ^ 2 / r ^ 2 * ∫ y, ‖H y‖ ^ 2) ≤ X / 2 := by
    refine (mul_le_mul_of_nonneg_left hen (by positivity)).trans (le_of_eq ?_)
    have := hK0.ne'
    first
      | (field_simp; done)
      | (field_simp; ring)
  have h6 : 1 / (2 * K⁻¹) * M = K * M / 2 := by
    have := hK0.ne'
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [h6] at h4
  linarith

/-! ### All scales -/

/-- **The Bessel estimate** for Schwartz inputs, from a bound for the multiplicity. -/
theorem bessel_schwartz {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {C : ℤ → Finset ℝ}
    {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {A : ℝ} (hA : 0 < A) {Ω : ℤ → κ → 𝓢(ℝ, ℂ)}
    (hΩ : ∀ n, Bumps (S n) A (q n) (Ω n)) {B : ℝ}
    (hB : ∀ ξ, ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤ B) (F : 𝓢(ℝ, ℂ)) :
    ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) ν fun y => F y‖ ^ 2 ≤
      50 * A ^ 2 * B * ∫ y, ‖F y‖ ^ 2 := by
  set g : 𝓢(ℝ, ℂ) := 𝓕⁻ F with hg
  have hFg : 𝓕 g = F := FourierTransform.fourier_fourierInv_eq F
  have hnorm : ∫ ξ, ‖g ξ‖ ^ 2 = ∫ y, ‖F y‖ ^ 2 := by
    rw [← integral_norm_sq_fourier g, hFg]
  have h1 : ∀ n ∈ N, ∀ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) ν fun y => F y‖ ^ 2 ≤
      50 * A ^ 2 * ∫ ξ, mw (q n * (ξ - ν)) * ‖g ξ‖ ^ 2 := by
    intro n _ ν _
    have h2 := one_center hA (hq n) (hΩ n) (J n) ν g
    rw [hFg] at h2
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hq n).le)).trans (le_of_eq ?_)
    have := (hq n).ne'
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hi : ∀ n ∈ N, Integrable fun ξ => ∑ ν ∈ C n, mw (q n * (ξ - ν)) * ‖g ξ‖ ^ 2 := fun n _ =>
    integrable_finsetSum _ fun ν _ => mw_int (q n) ν g
  calc ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) ν fun y => F y‖ ^ 2
      ≤ ∑ n ∈ N, ∑ ν ∈ C n, 50 * A ^ 2 * ∫ ξ, mw (q n * (ξ - ν)) * ‖g ξ‖ ^ 2 :=
        sum_le_sum fun n hn => sum_le_sum fun ν hν => h1 n hn ν hν
    _ = 50 * A ^ 2 * ∫ ξ, ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) * ‖g ξ‖ ^ 2 := by
        rw [integral_finsetSum N hi, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [integral_finsetSum _ fun ν _ => mw_int (q n) ν g, mul_sum]
    _ ≤ 50 * A ^ 2 * ∫ ξ, B * ‖g ξ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine integral_mono (integrable_finsetSum N hi) ((sq_int g).const_mul B) fun ξ => ?_
        show ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) * ‖g ξ‖ ^ 2 ≤ B * ‖g ξ‖ ^ 2
        have e : ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) * ‖g ξ‖ ^ 2 =
            (∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν))) * ‖g ξ‖ ^ 2 := by
          rw [sum_mul]
          exact sum_congr rfl fun n _ => (sum_mul _ _ _).symm
        rw [e]
        exact mul_le_mul_of_nonneg_right (hB ξ) (sq_nonneg _)
    _ = 50 * A ^ 2 * B * ∫ y, ‖F y‖ ^ 2 := by
        rw [integral_const_mul, hnorm]
        ring

/-! ### Extension to `L²` -/

/-- The vector representing a row. -/
def rowVec (Ω : 𝓢(ℝ, ℂ)) (ν : ℝ) : ℝ → ℂ := fun y => conj (dd Ω y * ee (ν * y))

theorem rowVec_mem (Ω : 𝓢(ℝ, ℂ)) (ν : ℝ) : MemLp (rowVec Ω ν) 2 (volume : Measure ℝ) := by
  refine MemLp.of_le ((dd Ω).memLp 2 volume) ?_ (ae_of_all _ fun y => ?_)
  · exact (Complex.continuous_conj.comp ((dd Ω).continuous.mul
      (ee_continuous.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · show ‖conj (dd Ω y * ee (ν * y))‖ ≤ ‖dd Ω y‖
    rw [Complex.norm_conj, norm_mul, ee_norm, mul_one]

theorem rowW_inner (Ω : 𝓢(ℝ, ℂ)) (ν : ℝ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    rowW Ω ν (fun y => F y) = inner ℂ ((rowVec_mem Ω ν).toLp (rowVec Ω ν)) F := by
  rw [MeasureTheory.L2.inner_def]
  unfold rowW
  refine integral_congr_ae ?_
  filter_upwards [(rowVec_mem Ω ν).coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply]
  show dd Ω y * (ee (ν * y) * F y) = F y * conj (conj (dd Ω y * ee (ν * y)))
  rw [Complex.conj_conj]
  ring

/-- **The square-function estimate of Lemma 5.1**, for all inputs in `L²`, jointly over scales,
intervals and centers. -/
theorem bessel_L2 {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {C : ℤ → Finset ℝ}
    {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {A : ℝ} (hA : 0 < A) {Ω : ℤ → κ → 𝓢(ℝ, ℂ)}
    (hΩ : ∀ n, Bumps (S n) A (q n) (Ω n)) {B : ℝ}
    (hB : ∀ ξ, ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤ B) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) ν fun y => F y‖ ^ 2 ≤
      50 * A ^ 2 * B * ‖F‖ ^ 2 := by
  have hd : DenseRange (toLpCLM ℝ (E := ℝ) ℂ 2 (volume : Measure ℝ)) :=
    denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hd.induction_on (p := fun F : Lp ℂ 2 (volume : Measure ℝ) =>
    ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) ν fun y => F y‖ ^ 2 ≤
      50 * A ^ 2 * B * ‖F‖ ^ 2) F ?_ fun f => ?_
  · refine isClosed_le ?_ (continuous_const.mul (continuous_norm.pow 2))
    refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun ν _ =>
      continuous_finsetSum _ fun k _ => continuous_const.mul (Continuous.pow (Continuous.norm ?_) 2)
    have h : Continuous fun F : Lp ℂ 2 (volume : Measure ℝ) =>
        (inner ℂ ((rowVec_mem (Ω n k) ν).toLp (rowVec (Ω n k) ν)) F : ℂ) :=
      (innerSL ℂ ((rowVec_mem (Ω n k) ν).toLp (rowVec (Ω n k) ν))).continuous
    exact h.congr fun F => (rowW_inner (Ω n k) ν F).symm
  · have hcoe := f.coeFn_toLp 2 (volume : Measure ℝ)
    have e1 : ∀ n ν k, rowW (Ω n k) ν (fun y => (f.toLp 2 (volume : Measure ℝ) : ℝ → ℂ) y) =
        rowW (Ω n k) ν fun y => f y := by
      intro n ν k
      unfold rowW
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with y hy
      rw [hy]
    have e2 : ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
      have h1 : (inner ℂ (f.toLp 2 (volume : Measure ℝ)) (f.toLp 2 (volume : Measure ℝ)) : ℂ) =
          ((‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [MeasureTheory.L2.inner_def] at h1
      have h2 : ∫ y, (inner ℂ ((f.toLp 2 (volume : Measure ℝ) : ℝ → ℂ) y)
          ((f.toLp 2 (volume : Measure ℝ) : ℝ → ℂ) y) : ℂ) = ((∫ y, ‖f y‖ ^ 2 : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae ?_
        filter_upwards [hcoe] with y hy
        rw [hy, RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
      rw [h2] at h1
      exact (Complex.ofReal_injective h1).symm
    show ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ *
      ‖rowW (Ω n k) ν (fun y => (f.toLp 2 (volume : Measure ℝ) : ℝ → ℂ) y)‖ ^ 2 ≤
        50 * A ^ 2 * B * ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2
    rw [e2]
    refine le_trans (le_of_eq ?_) (bessel_schwartz (J := J) hq hA hΩ hB f)
    exact sum_congr rfl fun n _ => sum_congr rfl fun ν _ => sum_congr rfl fun k _ => by rw [e1]

/-- **The square-function estimate with the height bins.**  The centers at each scale are
evaluations of rational vectors of height at most `H` at one real vector `Θ`, and are separated by
`1/q n`.  The bound does not depend on the number of scales, intervals or centers. -/
theorem bessel_heights {I : Type*} [Fintype I] {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {q : ℤ → ℝ}
    (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) (C : ℤ → Finset ℝ)
    (hC : ∀ n ∈ N, ∀ ν ∈ C n, ∃ b : I → ℚ, Cramer.VH H b ∧ ν = Tiny.ev Θ b)
    (hsep : ∀ n ∈ N, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → (q n)⁻¹ ≤ |x - y|)
    {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {A : ℝ} (hA : 0 < A) {Ω : ℤ → κ → 𝓢(ℝ, ℂ)}
    (hΩ : ∀ n, Bumps (S n) A (q n) (Ω n)) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) ν fun y => F y‖ ^ 2 ≤
      50 * A ^ 2 * (80 * (((Fintype.card I : ℝ) + 1) *
        (Real.logb 2 (Tiny.sepC (Option I) H) + 2))) * ‖F‖ ^ 2 :=
  bessel_L2 hq0 hA hΩ (fun ξ => multiplicity hH Θ hq0 hq N C hC hsep ξ) F

end

end TrilinearHilbert.Manuscript.SquareFunction

/-!
# Lemma 5.1 (pp. 30–31): exceptional scales and clumps of centers

The catalog of linear frequencies is a finite set `E` of evaluations `ev Θ b` of rational vectors of
height at most `H` at one real vector `Θ`; it does not depend on the scale.

* `intermediate_card` — few scales have a pair of centers with `ε ≤ q n |x - y| ≤ 1/ε`: these are the
  exceptional scales;
* `clump` — at every other scale, being at distance at most `ε/q n` is an equivalence relation, so the
  centers have representatives: diameter at most `ε/q n`, separation at least `ε⁻¹/q n`.  Since tiny
  distances are transitive here, the connected components of the paper are not needed;
* `tiny_sum` — the largest tiny distance at each scale has sum at most `ε · poly`;
* **`main_scales`** — all of this together, with the square-function estimate for the rows whose
  centers are the representatives.
-/

namespace TrilinearHilbert.Manuscript.SquareFunction

open MeasureTheory Finset ScaleSum SchwartzMap Tiny Cramer
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I]

theorem BH_sub {H : ℕ} {x y : ℚ} (hx : BH H x) (hy : BH H y) : BH (2 * H ^ 2) (x - y) := by
  obtain ⟨p, q, h1, h2, h3, rfl⟩ := hx
  obtain ⟨p', q', h1', h2', h3', rfl⟩ := hy
  have hqz : (q : ℤ) ≤ H := by exact_mod_cast h2
  have hqz' : (q' : ℤ) ≤ H := by exact_mod_cast h2'
  have hH0 : (0 : ℤ) ≤ H := Int.natCast_nonneg H
  refine ⟨p * q' - p' * q, q * q', Nat.mul_pos h1 h1', ?_, ?_, ?_⟩
  · calc q * q' ≤ H * H := Nat.mul_le_mul h2 h2'
      _ ≤ 2 * H ^ 2 := by nlinarith
  · have e1 : |p * (q' : ℤ)| ≤ H * H := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q')]
      exact mul_le_mul h3 hqz' (Int.natCast_nonneg q') hH0
    have e2 : |p' * (q : ℤ)| ≤ H * H := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
      exact mul_le_mul h3' hqz (Int.natCast_nonneg q) hH0
    have e3 := abs_sub (p * (q' : ℤ)) (p' * q)
    push_cast
    nlinarith
  · have hq : (q : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
    have hq' : (q' : ℚ) ≠ 0 := by exact_mod_cast h1'.ne'
    push_cast
    rw [div_sub_div _ _ hq hq', mul_comm (q : ℚ) (p' : ℚ)]

/-- A finite catalog of evaluations of height at most `H`. -/
def Cat (Θ : I → ℝ) (H : ℕ) (E : Finset ℝ) : Prop := ∀ x ∈ E, ∃ b : I → ℚ, VH H b ∧ x = ev Θ b

theorem ev_sub (Θ : I → ℝ) (b b' : I → ℚ) : ev Θ (fun i => b i - b' i) = ev Θ b - ev Θ b' := by
  unfold ev
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- The nonzero distances of a catalog are evaluation magnitudes. -/
theorem dist_evals {Θ : I → ℝ} {H : ℕ} {E : Finset ℝ} (hE : Cat Θ H E) :
    ∃ A : Finset (I → ℚ), (∀ a ∈ A, VH (2 * H ^ 2) a) ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y → |x - y| ∈ evals Θ A := by
  have hE' : ∀ x ∈ E, ∃ b : I → ℚ, VH H b ∧ x = ev Θ b := hE
  choose! b hb1 hb2 using hE'
  refine ⟨(E ×ˢ E).image fun p => fun i => b p.1 i - b p.2 i, fun a ha => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
    have hp' := mem_product.1 hp
    exact fun i => BH_sub (hb1 p.1 hp'.1 i) (hb1 p.2 hp'.2 i)
  · have e : ev Θ (fun i => b x i - b y i) = x - y := by
      rw [ev_sub, ← hb2 x hx, ← hb2 y hy]
    refine mem_image.2 ⟨fun i => b x i - b y i, mem_filter.2
      ⟨mem_image.2 ⟨(x, y), mem_product.2 ⟨hx, hy⟩, rfl⟩, ?_⟩, ?_⟩
    · rw [e]
      exact sub_ne_zero.2 hxy
    · show |ev Θ (fun i => b x i - b y i)| = |x - y|
      rw [e]

theorem two_sq_pos {H : ℕ} (hH : 1 ≤ H) : 1 ≤ 2 * H ^ 2 := by nlinarith

/-- A scale with a pair of centers at intermediate distance. -/
def Mid (E : Finset ℝ) (q : ℤ → ℝ) (ε : ℝ) (n : ℤ) : Prop :=
  ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ ε ≤ q n * |x - y| ∧ q n * |x - y| ≤ ε⁻¹

/-- **The number of exceptional scales.** -/
theorem intermediate_card {Θ : I → ℝ} {H : ℕ} (hH : 1 ≤ H) {E : Finset ℝ} (hE : Cat Θ H E)
    {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((N.filter (Mid E q ε)).card : ℝ) ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I (2 * H ^ 2)) + 2 * Real.logb 2 ε⁻¹ + 1) := by
  obtain ⟨A, hA, hd⟩ := dist_evals hE
  have hle : ε ≤ ε⁻¹ := hε1.trans ((one_le_inv₀ hε).2 hε1)
  have h1 := scales_count (two_sq_pos hH) Θ A hA hq0 hq N hε hle
  have hlog : Real.logb 2 (ε⁻¹ / ε) = 2 * Real.logb 2 ε⁻¹ := by
    have e : ε⁻¹ / ε = ε⁻¹ ^ 2 := by
      rw [div_eq_mul_inv, sq]
    rw [e, Real.logb_pow]
    norm_num
  rw [hlog] at h1
  refine le_trans ?_ h1
  have h2 : N.filter (Mid E q ε) ⊆
      N.filter fun n => ∃ x ∈ evals Θ A, ε ≤ q n * x ∧ q n * x ≤ ε⁻¹ := by
    intro n hn
    obtain ⟨hnN, x, hx, y, hy, hxy, a1, a2⟩ := mem_filter.1 hn
    exact mem_filter.2 ⟨hnN, |x - y|, hd x hx y hy hxy, a1, a2⟩
  exact_mod_cast card_le_card h2

/-- **Clumps.**  At a scale without intermediate distances the centers have representatives. -/
theorem clump {E : Finset ℝ} {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {n : ℤ} (hn : ¬ Mid E q ε n) : ∃ ρ : ℝ → ℝ, (∀ x ∈ E, ρ x ∈ E ∧ q n * |x - ρ x| ≤ ε) ∧
      ∀ x ∈ E, ∀ y ∈ E, ρ x ≠ ρ y → ε⁻¹ ≤ q n * |ρ x - ρ y| := by
  have hq := hq0 n
  have h2 : 2 * ε < ε⁻¹ := by
    have h3 : (2 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε, ← one_div]
      exact hε1
    linarith
  -- the dichotomy
  have hdi : ∀ x ∈ E, ∀ y ∈ E, q n * |x - y| < ε ∨ ε⁻¹ < q n * |x - y| := by
    intro x hx y hy
    by_cases hxy : x = y
    · left
      rw [hxy, sub_self, abs_zero, mul_zero]
      exact hε
    · by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact hn ⟨x, hx, y, hy, hxy, hc.1, hc.2⟩
  have htr : ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, q n * |x - y| < ε → q n * |y - z| < ε →
      q n * |x - z| < ε := by
    intro x hx y hy z hz h3 h4
    refine (hdi x hx z hz).resolve_right fun h5 => ?_
    have h6 := mul_le_mul_of_nonneg_left (abs_sub_le x y z) hq.le
    rw [mul_add] at h6
    linarith
  have hself : ∀ x : ℝ, q n * |x - x| < ε := fun x => by
    rw [sub_self, abs_zero, mul_zero]
    exact hε
  have hsym : ∀ x y : ℝ, q n * |x - y| < ε → q n * |y - x| < ε := fun x y h => by
    rwa [abs_sub_comm]
  -- the least element of each class
  set cl : ℝ → Finset ℝ := fun x => E.filter fun y => q n * |x - y| < ε with hcl
  have hne : ∀ x ∈ E, (cl x).Nonempty := fun x hx => ⟨x, mem_filter.2 ⟨hx, hself x⟩⟩
  refine ⟨fun x => if h : (cl x).Nonempty then (cl x).min' h else x, fun x hx => ?_,
    fun x hx y hy hxy => ?_⟩
  · have h3 : (if h : (cl x).Nonempty then (cl x).min' h else x) = (cl x).min' (hne x hx) :=
      dif_pos (hne x hx)
    have h4 := mem_filter.1 ((cl x).min'_mem (hne x hx))
    show (if h : (cl x).Nonempty then (cl x).min' h else x) ∈ E ∧
      q n * |x - (if h : (cl x).Nonempty then (cl x).min' h else x)| ≤ ε
    rw [h3]
    exact ⟨h4.1, h4.2.le⟩
  · have e1 : (if h : (cl x).Nonempty then (cl x).min' h else x) = (cl x).min' (hne x hx) :=
      dif_pos (hne x hx)
    have e2 : (if h : (cl y).Nonempty then (cl y).min' h else y) = (cl y).min' (hne y hy) :=
      dif_pos (hne y hy)
    have hxy' : (if h : (cl x).Nonempty then (cl x).min' h else x) ≠
      (if h : (cl y).Nonempty then (cl y).min' h else y) := hxy
    show ε⁻¹ ≤ q n * |(if h : (cl x).Nonempty then (cl x).min' h else x) -
      (if h : (cl y).Nonempty then (cl y).min' h else y)|
    rw [e1, e2] at hxy' ⊢
    have m1 := mem_filter.1 ((cl x).min'_mem (hne x hx))
    have m2 := mem_filter.1 ((cl y).min'_mem (hne y hy))
    refine ((hdi _ m1.1 _ m2.1).resolve_left fun h5 => hxy' ?_).le
    -- the classes coincide
    have h6 : q n * |x - y| < ε :=
      htr x hx _ m1.1 y hy m1.2 (htr _ m1.1 _ m2.1 y hy h5 (hsym _ _ m2.2))
    have h7 : cl x = cl y := by
      refine filter_congr fun z hz => ⟨fun h8 => ?_, fun h8 => ?_⟩
      · exact htr y hy x hx z hz (hsym _ _ h6) h8
      · exact htr x hx y hy z hz h6 h8
    have h8 : ∀ (s t : Finset ℝ) (hs : s.Nonempty) (ht : t.Nonempty), s = t → s.min' hs = t.min' ht := by
      intro s t hs ht hst
      subst hst
      rfl
    exact h8 _ _ _ _ h7

/-- **The tiny distances are summable over the scales.** -/
theorem tiny_sum {Θ : I → ℝ} {H : ℕ} (hH : 1 ≤ H) {E : Finset ℝ} (hE : Cat Θ H E)
    {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {ε : ℝ}
    (hε : 0 < ε) : ∃ f : ℤ → ℝ, (∀ n, 0 ≤ f n) ∧
      (∀ n, ∀ x ∈ E, ∀ y ∈ E, q n * |x - y| ≤ ε → q n * |x - y| ≤ f n) ∧
      ∑ n ∈ N, f n ≤ (Fintype.card I : ℝ) * (Real.logb 2 (sepC I (2 * H ^ 2)) + 3) * ε := by
  obtain ⟨A, hA, hd⟩ := dist_evals hE
  have hex : ∀ n, ∃ m : ℝ, 0 ≤ m ∧
      (∀ x ∈ E, ∀ y ∈ E, q n * |x - y| ≤ ε → q n * |x - y| ≤ m) ∧
        (m = 0 ∨ ∃ x ∈ evals Θ A, m = q n * x ∧ q n * x ≤ ε) := by
    intro n
    set T := (E ×ˢ E).filter fun p => p.1 ≠ p.2 ∧ q n * |p.1 - p.2| ≤ ε with hT
    by_cases hne : T.Nonempty
    · obtain ⟨p, hp, hmax⟩ := exists_max_image T (fun p => q n * |p.1 - p.2|) hne
      obtain ⟨hp1, hp2, hp3⟩ := mem_filter.1 hp
      have hp1' := mem_product.1 hp1
      refine ⟨q n * |p.1 - p.2|, mul_nonneg (hq0 n).le (abs_nonneg _), fun x hx y hy h => ?_,
        Or.inr ⟨|p.1 - p.2|, hd _ hp1'.1 _ hp1'.2 hp2, rfl, hp3⟩⟩
      by_cases hxy : x = y
      · rw [hxy, sub_self, abs_zero, mul_zero]
        exact mul_nonneg (hq0 n).le (abs_nonneg _)
      · exact hmax (x, y) (mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy, h⟩)
    · refine ⟨0, le_rfl, fun x hx y hy h => ?_, Or.inl rfl⟩
      by_cases hxy : x = y
      · rw [hxy, sub_self, abs_zero, mul_zero]
      · exact absurd ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy, h⟩⟩ hne
  choose f hf1 hf2 hf3 using hex
  exact ⟨f, hf1, hf2, scale_sum (two_sq_pos hH) Θ A hA hq0 hq N hε f hf3⟩

/-- **The retained scales of Lemma 5.1.**  For a catalog of centers and a threshold `ε ≤ 1/2` there are
few exceptional scales; at every other scale the centers have representatives within `ε/q n`; the
replacement distances are summable over scales; and the rows centered at the representatives satisfy
the square-function estimate.  No bound depends on the number of scales or of centers. -/
theorem main_scales {κ : Type*} {Θ : I → ℝ} {H : ℕ} (hH : 1 ≤ H) {E : Finset ℝ} (hE : Cat Θ H E)
    {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (X : Finset ℤ) (ρ : ℤ → ℝ → ℝ) (f : ℤ → ℝ), X ⊆ N ∧
      (X.card : ℝ) ≤ (Fintype.card I : ℝ) *
        (Real.logb 2 (sepC I (2 * H ^ 2)) + 2 * Real.logb 2 ε⁻¹ + 1) ∧
      (∀ n ∈ N \ X, ∀ x ∈ E, ρ n x ∈ E ∧ q n * |x - ρ n x| ≤ f n ∧ f n ≤ ε) ∧
      (∀ n ∈ N \ X, ∀ x ∈ E, ∀ y ∈ E, ρ n x ≠ ρ n y → ε⁻¹ ≤ q n * |ρ n x - ρ n y|) ∧
      ∑ n ∈ N \ X, f n ≤ (Fintype.card I : ℝ) * (Real.logb 2 (sepC I (2 * H ^ 2)) + 3) * ε ∧
      ∀ {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {A : ℝ}, 0 < A → ∀ {Ω : ℤ → κ → 𝓢(ℝ, ℂ)},
        (∀ n, Bumps (S n) A (q n) (Ω n)) → ∀ F : Lp ℂ 2 (volume : Measure ℝ),
        ∑ n ∈ N \ X, ∑ ν ∈ E.image (ρ n), ∑ k ∈ J n,
          (q n)⁻¹ * ‖rowW (Ω n k) ν fun y => F y‖ ^ 2 ≤
          50 * A ^ 2 * (80 * (((Fintype.card I : ℝ) + 1) *
            (Real.logb 2 (sepC (Option I) H) + 2))) * ‖F‖ ^ 2 := by
  set X := N.filter (Mid E q ε) with hX
  have hgood : ∀ n ∈ N \ X, ¬ Mid E q ε n := fun n hn hm =>
    (mem_sdiff.1 hn).2 (mem_filter.2 ⟨(mem_sdiff.1 hn).1, hm⟩)
  have hex : ∀ n, ∃ ρ : ℝ → ℝ, n ∈ N \ X → (∀ x ∈ E, ρ x ∈ E ∧ q n * |x - ρ x| ≤ ε) ∧
      ∀ x ∈ E, ∀ y ∈ E, ρ x ≠ ρ y → ε⁻¹ ≤ q n * |ρ x - ρ y| := by
    intro n
    by_cases hn : n ∈ N \ X
    · obtain ⟨ρ, h1, h2⟩ := clump hq0 hε hε1 (hgood n hn)
      exact ⟨ρ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨id, fun h => absurd h hn⟩
  choose ρ hρ using hex
  obtain ⟨f, hf0, hf1, hf2⟩ := tiny_sum hH hE hq0 hq (N \ X) hε
  -- truncating at `ε` changes nothing
  refine ⟨X, ρ, fun n => min (f n) ε, filter_subset _ _,
    intermediate_card hH hE hq0 hq N hε (by linarith), fun n hn x hx => ?_, fun n hn => (hρ n hn).2,
      (sum_le_sum fun n _ => min_le_left _ _).trans hf2, ?_⟩
  · obtain ⟨h1, h2⟩ := (hρ n hn).1 x hx
    exact ⟨h1, le_min (hf1 n x hx _ h1 h2) h2, min_le_right _ _⟩
  · intro J S A hA Ω hΩ F
    refine bessel_heights hH Θ hq0 hq (N \ X) (fun n => E.image (ρ n)) (fun n hn ν hν => ?_)
      (fun n hn x hx y hy hxy => ?_) hA hΩ F
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hν
      exact hE _ ((hρ n hn).1 x hx).1
    · obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
      have h1 := (hρ n hn).2 x' hx' y' hy' hxy
      have h2 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
      rw [inv_eq_one_div, div_le_iff₀ (hq0 n), mul_comm]
      linarith

end

end TrilinearHilbert.Manuscript.SquareFunction

/-!
# Lemma 5.1 (p. 31): the combined coefficient of a clump

"Test `Q` at the frequency of a clump.  The other clumps are far away, so the test recovers the sum of
the coefficients in the clump; the Fourier supremum of `Q` bounds it."

* `Zt` — the transform of the cutoff `ζ`; `Zt_near`, `Zt_far` — it is Lipschitz, and at most `M/|ξ|`;
* **`clump_coeff`** — if the frequencies of the clump are within `ε/r` of `ν` and the others at least
  `ε⁻¹/r` away, then `|∑_{clump} c_s| · |∫ ζ| ≤ A + M ε ∑ |c_s|`, where `A` bounds the Fourier
  supremum at scale `r`;
* `phase_diff` — replacing a frequency of the clump by `ν` costs at most `2π r|γ - ν|` for `|t| ≤ r`.
-/

namespace TrilinearHilbert.Manuscript.SquareFunction

open MeasureTheory SchwartzMap FourierTransform

noncomputable section

/-- `∫ ζ(u) e(ξu) du`. -/
def Zt (ζ : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ℂ := ∫ u, ζ u * ee (ξ * u)

theorem ee_sub_one (x : ℝ) : ‖ee x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  have e : ee x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold ee
    rw [mul_comm]
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- Replacing the frequency `γ` by `ν`. -/
theorem phase_diff (γ ν : ℝ) {r t : ℝ} (ht : |t| ≤ r) :
    ‖ee (γ * t) - ee (ν * t)‖ ≤ 2 * Real.pi * (r * |γ - ν|) := by
  have e : ee (γ * t) - ee (ν * t) = ee (ν * t) * (ee ((γ - ν) * t) - 1) := by
    have h : γ * t = ν * t + (γ - ν) * t := by ring
    rw [h, ee_add]
    ring
  rw [e, norm_mul, ee_norm, one_mul]
  refine (ee_sub_one _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

theorem mul_ee_int (ζ : 𝓢(ℝ, ℂ)) (ξ : ℝ) : Integrable fun u => ζ u * ee (ξ * u) := by
  refine ζ.integrable.norm.mono' ?_ (ae_of_all _ fun u => ?_)
  · exact (ζ.continuous.mul (ee_continuous.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  · rw [norm_mul, ee_norm, mul_one]

/-- The first absolute moment of the cutoff. -/
def mom (ζ : 𝓢(ℝ, ℂ)) : ℝ := ∫ u, |u| * ‖ζ u‖

theorem mom_int (ζ : 𝓢(ℝ, ℂ)) : Integrable fun u : ℝ => |u| * ‖ζ u‖ := by
  refine (ζ.integrable_pow_mul (volume : Measure ℝ) 1).congr (ae_of_all _ fun u => ?_)
  show ‖u‖ ^ 1 * ‖ζ u‖ = |u| * ‖ζ u‖
  rw [pow_one, Real.norm_eq_abs]

/-- **Near zero.** -/
theorem Zt_near (ζ : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ‖Zt ζ ξ - ∫ u, ζ u‖ ≤ 2 * Real.pi * mom ζ * |ξ| := by
  unfold Zt mom
  rw [← integral_sub (mul_ee_int ζ ξ) ζ.integrable]
  refine (norm_integral_le_integral_norm _).trans ?_
  have e : 2 * Real.pi * (∫ u, |u| * ‖ζ u‖) * |ξ| = ∫ u, 2 * Real.pi * |ξ| * (|u| * ‖ζ u‖) := by
    rw [integral_const_mul]
    ring
  rw [e]
  refine integral_mono ((mul_ee_int ζ ξ).sub ζ.integrable).norm ((mom_int ζ).const_mul _) fun u => ?_
  show ‖ζ u * ee (ξ * u) - ζ u‖ ≤ 2 * Real.pi * |ξ| * (|u| * ‖ζ u‖)
  have e1 : ζ u * ee (ξ * u) - ζ u = ζ u * (ee (ξ * u) - 1) := by ring
  rw [e1, norm_mul]
  calc ‖ζ u‖ * ‖ee (ξ * u) - 1‖ ≤ ‖ζ u‖ * (2 * Real.pi * |ξ * u|) :=
        mul_le_mul_of_nonneg_left (ee_sub_one _) (norm_nonneg _)
    _ = 2 * Real.pi * |ξ| * (|u| * ‖ζ u‖) := by
        rw [abs_mul]
        ring

/-- **Away from zero.** -/
theorem Zt_far (ζ : 𝓢(ℝ, ℂ)) (ξ : ℝ) : |ξ| * ‖Zt ζ ξ‖ ≤ ∫ u, ‖dd ζ u‖ := by
  have e : Zt ζ ξ = 𝓕 ζ (-ξ) := by
    refine Eq.trans ?_ (ft_eq (fun u => ζ u) (-ξ)).symm
    unfold Zt
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show ζ u * ee (ξ * u) = ee (-(u * -ξ)) * ζ u
    rw [mul_comm]
    congr 2
    ring
  have h1 := ft_dd_norm ζ (-ξ)
  rw [abs_neg, ← e] at h1
  have h2 : ‖𝓕 (dd ζ) (-ξ)‖ ≤ ∫ u, ‖dd ζ u‖ := by
    have e2 : 𝓕 (dd ζ) (-ξ) = ∫ u, ee (-(u * -ξ)) * dd ζ u := ft_eq (fun u => dd ζ u) (-ξ)
    rw [e2]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show ‖ee (-(u * -ξ)) * dd ζ u‖ = ‖dd ζ u‖
    rw [norm_mul, ee_norm, one_mul]
  rw [h1] at h2
  have hπ := Real.pi_gt_three
  have h3 : 0 ≤ |ξ| * ‖Zt ζ ξ‖ := by positivity
  calc |ξ| * ‖Zt ζ ξ‖ ≤ 2 * Real.pi * (|ξ| * ‖Zt ζ ξ‖) := le_mul_of_one_le_left h3 (by linarith)
    _ = 2 * Real.pi * |ξ| * ‖Zt ζ ξ‖ := by ring
    _ ≤ _ := h2

/-- The constant of the cutoff. -/
def Mz (ζ : 𝓢(ℝ, ℂ)) : ℝ := 2 * Real.pi * mom ζ + ∫ u, ‖dd ζ u‖

/-- **The combined coefficient of a clump.** -/
theorem clump_coeff {ι : Type*} [DecidableEq ι] (ζ : 𝓢(ℝ, ℂ)) (S K : Finset ι) (hK : K ⊆ S)
    (c : ι → ℂ) (γ : ι → ℝ) (ν : ℝ) {r ε A : ℝ} (hε : 0 < ε)
    (hnear : ∀ s ∈ K, |r * (γ s - ν)| ≤ ε) (hfar : ∀ s ∈ S \ K, ε⁻¹ ≤ |r * (γ s - ν)|)
    (hA : ∀ ξ : ℝ, ‖∫ u, (∑ s ∈ S, c s * ee (γ s * (r * u))) * ζ u * ee (-(ξ * u))‖ ≤ A) :
    ‖∑ s ∈ K, c s‖ * ‖∫ u, ζ u‖ ≤ A + Mz ζ * ε * ∑ s ∈ S, ‖c s‖ := by
  have hm0 : 0 ≤ mom ζ := integral_nonneg fun u => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hd0 : 0 ≤ ∫ u, ‖dd ζ u‖ := integral_nonneg fun u => norm_nonneg _
  have hπ := Real.pi_pos
  -- the test at the frequency `ν`
  have htest : ∫ u, (∑ s ∈ S, c s * ee (γ s * (r * u))) * ζ u * ee (-(r * ν * u)) =
      ∑ s ∈ S, c s * Zt ζ (r * (γ s - ν)) := by
    have e : ∀ u : ℝ, (∑ s ∈ S, c s * ee (γ s * (r * u))) * ζ u * ee (-(r * ν * u)) =
        ∑ s ∈ S, c s * (ζ u * ee (r * (γ s - ν) * u)) := by
      intro u
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      have e1 : r * (γ s - ν) * u = γ s * (r * u) + -(r * ν * u) := by ring
      rw [e1, ee_add]
      ring
    rw [integral_congr_ae (ae_of_all _ e),
      integral_finsetSum S fun s _ => (mul_ee_int ζ (r * (γ s - ν))).const_mul (c s)]
    exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  have h1 := hA (r * ν)
  rw [htest] at h1
  -- the errors
  set W := ∫ u, ζ u with hW
  set er : ι → ℂ := fun s => if s ∈ K then c s * (Zt ζ (r * (γ s - ν)) - W) else
    c s * Zt ζ (r * (γ s - ν)) with her
  have hsplit : ∑ s ∈ S, c s * Zt ζ (r * (γ s - ν)) = (∑ s ∈ K, c s) * W + ∑ s ∈ S, er s := by
    have e1 : (∑ s ∈ K, c s) * W = ∑ s ∈ S, if s ∈ K then c s * W else 0 := by
      rw [Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 hK]
    rw [e1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    show _ = _ + if s ∈ K then c s * (Zt ζ (r * (γ s - ν)) - W) else c s * Zt ζ (r * (γ s - ν))
    by_cases hs : s ∈ K
    · rw [if_pos hs, if_pos hs]
      ring
    · rw [if_neg hs, if_neg hs, zero_add]
  have her1 : ∀ s ∈ S, ‖er s‖ ≤ Mz ζ * ε * ‖c s‖ := by
    intro s hs
    show ‖if s ∈ K then c s * (Zt ζ (r * (γ s - ν)) - W) else c s * Zt ζ (r * (γ s - ν))‖ ≤ _
    have hc0 := norm_nonneg (c s)
    by_cases hsK : s ∈ K
    · rw [if_pos hsK, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hc0
      refine (Zt_near ζ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hnear s hsK) (by positivity)).trans ?_
      unfold Mz
      exact mul_le_mul_of_nonneg_right (by linarith) hε.le
    · rw [if_neg hsK, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hc0
      have h2 := hfar s (Finset.mem_sdiff.2 ⟨hs, hsK⟩)
      have h3 := Zt_far ζ (r * (γ s - ν))
      have hz := norm_nonneg (Zt ζ (r * (γ s - ν)))
      have h4 : ε⁻¹ * ‖Zt ζ (r * (γ s - ν))‖ ≤ ∫ u, ‖dd ζ u‖ :=
        (mul_le_mul_of_nonneg_right h2 hz).trans h3
      rw [inv_mul_le_iff₀ hε] at h4
      refine h4.trans ?_
      unfold Mz
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (mul_nonneg zero_le_two hπ.le) hm0])
        hε.le
  have h5 : ‖∑ s ∈ S, er s‖ ≤ Mz ζ * ε * ∑ s ∈ S, ‖c s‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum her1).trans (le_of_eq ?_))
    rw [Finset.mul_sum]
  have h6 : (∑ s ∈ K, c s) * W = (∑ s ∈ S, c s * Zt ζ (r * (γ s - ν))) - ∑ s ∈ S, er s := by
    rw [hsplit]
    ring
  rw [← norm_mul, h6]
  exact (norm_sub_le _ _).trans (add_le_add h1 h5)

end

end TrilinearHilbert.Manuscript.SquareFunction

/-!
# Lemma 5.1 (p. 31): the mean-zero bumps

* `Cut` — a smooth cutoff supported in `(0,1)`, equal to one on `[c, 1-c]`; `cut_exists`;
* `omm` — `ω_m = η e(m·/16)` corrected by a multiple of `η` so that its integral vanishes; `omm_size`,
  `omm_deriv_size` — `|ω_m| ≤ (1+L)²`, `|ω_m'| ≤ (1+L)² (1+|m|)`;
* `exists_primitive` — a smooth function supported in `(0,1)` with integral zero is the derivative of
  one supported there;
* `exists_bump` — its transport to `[a, a+r)`, as a Schwartz function with the bounds needed for the
  square-function estimate.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory SquareFunction SchwartzMap Set
open scoped ContDiff

noncomputable section

/-- A smooth cutoff on `(0,1)`. -/
structure Cut (c L : ℝ) (η : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ η
  supp : ∀ u, η u ≠ 0 → u ∈ Ioo (0 : ℝ) 1
  one : ∀ u ∈ Icc c (1 - c), η u = 1
  le_one : ∀ u, ‖η u‖ ≤ 1
  der : ∀ u, ‖deriv η u‖ ≤ L
  int_ne : ∫ u, η u ≠ 0
  int_inv : ‖(∫ u, η u)⁻¹‖ ≤ L

theorem compact_of_supp {f : ℝ → ℂ} (h : ∀ u, f u ≠ 0 → u ∈ Ioo (0 : ℝ) 1) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun u hu => by
    by_contra h0
    exact hu (Ioo_subset_Icc_self (h u h0))

theorem cut_exists {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) : ∃ (L : ℝ) (η : ℝ → ℂ), 0 ≤ L ∧ Cut c L η := by
  let b : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 2 - c
      rOut := 1 / 2 - c / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  set η : ℝ → ℂ := fun u => ((b u : ℝ) : ℂ) with hη
  have hsm : ContDiff ℝ ∞ η := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hsupp : ∀ u, η u ≠ 0 → u ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    have h1 : b u ≠ 0 := fun h => hu (by
      show ((b u : ℝ) : ℂ) = 0
      rw [h, Complex.ofReal_zero])
    have h2 : dist u (1 / 2) < 1 / 2 - c / 2 := by
      by_contra h3
      exact h1 (b.zero_of_le_dist (not_lt.1 h3))
    rw [Real.dist_eq, abs_lt] at h2
    constructor <;> linarith [h2.1, h2.2]
  have hone : ∀ u ∈ Icc c (1 - c), η u = 1 := by
    intro u hu
    have h1 : b u = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      show -(1 / 2 - c) ≤ u - 1 / 2 ∧ u - 1 / 2 ≤ 1 / 2 - c
      constructor <;> linarith [hu.1, hu.2])
    show ((b u : ℝ) : ℂ) = 1
    rw [h1, Complex.ofReal_one]
  have hle : ∀ u, ‖η u‖ ≤ 1 := fun u => by
    show ‖((b u : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  have hcs := compact_of_supp hsupp
  have hd : Continuous (deriv η) := (contDiff_infty_iff_deriv.1 hsm).2.continuous
  obtain ⟨L₁, hL₁⟩ := hd.bounded_above_of_compact_support hcs.deriv
  -- the integral is positive
  have hint : ∫ u, η u = ((∫ u, b u : ℝ) : ℂ) := integral_complex_ofReal
  have hbpos : 0 < ∫ u, b u := b.integral_pos
  have hne : ∫ u, η u ≠ 0 := by
    rw [hint]
    exact Complex.ofReal_ne_zero.2 hbpos.ne'
  refine ⟨max L₁ ‖(∫ u, η u)⁻¹‖, η, le_max_of_le_right (norm_nonneg _), hsm, hsupp, hone, hle,
    fun u => (hL₁ u).trans (le_max_left _ _), hne, le_max_right _ _⟩

/-! ### The functions `ω_m` -/

/-- `e(mu/16)`. -/
def ch (m : ℤ) (u : ℝ) : ℂ := ee ((m : ℝ) / 16 * u)

theorem ch_norm (m : ℤ) (u : ℝ) : ‖ch m u‖ = 1 := ee_norm _

theorem ch_smooth (m : ℤ) : ContDiff ℝ ∞ (ch m) := by
  unfold ch ee
  refine Complex.contDiff_exp.comp ?_
  refine ContDiff.mul ?_ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.mul contDiff_id))

theorem ch_deriv (m : ℤ) (u : ℝ) :
    HasDerivAt (ch m) (((2 * Real.pi * ((m : ℝ) / 16) : ℝ) : ℂ) * Complex.I * ch m u) u := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * ((m : ℝ) / 16 * u)) (2 * Real.pi * ((m : ℝ) / 16)) u := by
    have h := ((hasDerivAt_id' u).const_mul ((m : ℝ) / 16)).const_mul (2 * Real.pi)
    rwa [mul_one] at h
  have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
  refine h2.congr_deriv ?_
  show Complex.exp _ * _ = _ * ch m u
  unfold ch ee
  ring

/-- `η e(m·/16)`. -/
def phm (η : ℝ → ℂ) (m : ℤ) (u : ℝ) : ℂ := η u * ch m u

/-- `ω_m`, with integral zero. -/
def omm (η : ℝ → ℂ) (m : ℤ) (u : ℝ) : ℂ := phm η m u - (∫ s, phm η m s) * (∫ s, η s)⁻¹ * η u

section Sizes

variable {c L : ℝ} {η : ℝ → ℂ} (hη : Cut c L η)

include hη

theorem phm_smooth (m : ℤ) : ContDiff ℝ ∞ (phm η m) := hη.smooth.mul (ch_smooth m)

theorem phm_supp (m : ℤ) : ∀ u, phm η m u ≠ 0 → u ∈ Ioo (0 : ℝ) 1 := fun u h =>
  hη.supp u (left_ne_zero_of_mul h)

theorem phm_le (m : ℤ) (u : ℝ) : ‖phm η m u‖ ≤ 1 := by
  unfold phm
  rw [norm_mul, ch_norm, mul_one]
  exact hη.le_one u

omit hη in
/-- Functions supported in `(0,1)` are integrated over `[0,1]`. -/
theorem int01 {f : ℝ → ℂ} (h : ∀ u, f u ≠ 0 → u ∈ Ioo (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..1, f u = ∫ u, f u :=
  intervalIntegral.integral_eq_integral_of_support_subset fun u hu => Ioo_subset_Ioc_self (h u hu)

omit hη in
theorem int01_le {f : ℝ → ℂ} (h : ∀ u, f u ≠ 0 → u ∈ Ioo (0 : ℝ) 1) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) :
    ‖∫ u, f u‖ ≤ B := by
  rw [← int01 h]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := f)
    (C := B) fun u _ => hB u
  rwa [sub_zero, abs_one, mul_one] at h1

omit hη in
theorem int_of_supp {f : ℝ → ℂ} (h : ∀ u, f u ≠ 0 → u ∈ Ioo (0 : ℝ) 1) (hc : Continuous f) :
    Integrable f := hc.integrable_of_hasCompactSupport (compact_of_supp h)

theorem omm_smooth (m : ℤ) : ContDiff ℝ ∞ (omm η m) :=
  (phm_smooth hη m).sub (contDiff_const.mul hη.smooth)

theorem omm_supp (m : ℤ) : ∀ u, omm η m u ≠ 0 → u ∈ Ioo (0 : ℝ) 1 := by
  intro u hu
  by_contra h
  have h0 : η u = 0 := by
    by_contra h1
    exact h (hη.supp u h1)
  refine hu ?_
  unfold omm phm
  rw [h0, zero_mul, mul_zero, sub_zero]

theorem omm_mean (m : ℤ) : ∫ u, omm η m u = 0 := by
  unfold omm
  rw [integral_sub (int_of_supp (phm_supp hη m) (phm_smooth hη m).continuous)
    ((int_of_supp hη.supp hη.smooth.continuous).const_mul _), integral_const_mul, mul_assoc,
    inv_mul_cancel₀ hη.int_ne, mul_one, sub_self]

theorem coeff_le (hL : 0 ≤ L) (m : ℤ) : ‖(∫ s, phm η m s) * (∫ s, η s)⁻¹‖ ≤ L := by
  rw [norm_mul]
  calc _ ≤ 1 * L := mul_le_mul (int01_le (phm_supp hη m) (phm_le hη m)) hη.int_inv (norm_nonneg _)
        zero_le_one
    _ = L := one_mul L

theorem omm_size (hL : 0 ≤ L) (m : ℤ) (u : ℝ) : ‖omm η m u‖ ≤ (1 + L) ^ 2 := by
  unfold omm
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(∫ s, phm η m s) * (∫ s, η s)⁻¹ * η u‖ ≤ L := by
    rw [norm_mul]
    calc _ ≤ L * 1 := mul_le_mul (coeff_le hη hL m) (hη.le_one u) (norm_nonneg _) hL
      _ = L := mul_one L
  have h2 := phm_le hη m u
  nlinarith

theorem omm_deriv_size (hL : 0 ≤ L) (m : ℤ) (u : ℝ) :
    ‖deriv (omm η m) u‖ ≤ (1 + L) ^ 2 * (1 + |(m : ℝ)|) := by
  have hd : HasDerivAt η (deriv η u) u :=
    ((contDiff_infty_iff_deriv.1 hη.smooth).1 u).hasDerivAt
  have h1 : HasDerivAt (omm η m) (deriv η u * ch m u +
      η u * (((2 * Real.pi * ((m : ℝ) / 16) : ℝ) : ℂ) * Complex.I * ch m u) -
        (∫ s, phm η m s) * (∫ s, η s)⁻¹ * deriv η u) u :=
    (hd.mul (ch_deriv m u)).sub (hd.const_mul _)
  rw [h1.deriv]
  have a1 : ‖deriv η u * ch m u‖ ≤ L := by
    rw [norm_mul, ch_norm, mul_one]
    exact hη.der u
  have a2 : ‖η u * (((2 * Real.pi * ((m : ℝ) / 16) : ℝ) : ℂ) * Complex.I * ch m u)‖ ≤ |(m : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, ch_norm, Complex.norm_I, mul_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hπ := Real.pi_lt_d2
    have h0 := abs_nonneg (m : ℝ)
    calc ‖η u‖ * (2 * Real.pi * (|(m : ℝ)| / 16)) ≤ 1 * (2 * Real.pi * (|(m : ℝ)| / 16)) :=
          mul_le_mul_of_nonneg_right (hη.le_one u) (by positivity)
      _ ≤ |(m : ℝ)| := by nlinarith
  have a3 : ‖(∫ s, phm η m s) * (∫ s, η s)⁻¹ * deriv η u‖ ≤ L * L := by
    rw [norm_mul]
    exact mul_le_mul (coeff_le hη hL m) (hη.der u) (norm_nonneg _) hL
  have a4 := norm_add_le (deriv η u * ch m u)
    (η u * (((2 * Real.pi * ((m : ℝ) / 16) : ℝ) : ℂ) * Complex.I * ch m u))
  refine (norm_sub_le _ _).trans ?_
  have h0 := abs_nonneg (m : ℝ)
  have b1 : |(m : ℝ)| ≤ (1 + L) ^ 2 * |(m : ℝ)| :=
    le_mul_of_one_le_left h0 (by nlinarith)
  nlinarith

end Sizes

/-! ### Primitives and transport -/

theorem deriv_supp0 {f : ℝ → ℂ} (h : ∀ u, f u ≠ 0 → u ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∉ Icc (0 : ℝ) 1) : deriv f u = 0 := by
  have h1 : f =ᶠ[nhds u] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with v hv
    by_contra h2
    exact hv (Ioo_subset_Icc_self (h v h2))
  rw [h1.deriv_eq, deriv_const]

/-- The derivative also vanishes at the two ends, by continuity. -/
theorem deriv_supp {f : ℝ → ℂ} (h : ∀ u, f u ≠ 0 → u ∈ Ioo (0 : ℝ) 1) (hc : Continuous (deriv f))
    {u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) : deriv f u = 0 := by
  have hcl : IsClosed {v : ℝ | deriv f v = 0} := isClosed_eq hc continuous_const
  by_cases h1 : u ≤ 0
  · have h2 : closure (Iio (0 : ℝ)) ⊆ {v : ℝ | deriv f v = 0} :=
      closure_minimal (fun v hv => deriv_supp0 h fun h3 => not_lt.2 h3.1 hv) hcl
    rw [closure_Iio] at h2
    exact h2 h1
  · have h2 : closure (Ioi (1 : ℝ)) ⊆ {v : ℝ | deriv f v = 0} :=
      closure_minimal (fun v hv => deriv_supp0 h fun h3 => not_lt.2 h3.2 hv) hcl
    rw [closure_Ioi] at h2
    refine h2 ?_
    by_contra h3
    exact hu ⟨not_le.1 h1, not_le.1 h3⟩

/-- **The primitive** of a mean-zero function supported in `(0,1)`. -/
theorem exists_primitive {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ u, f u ≠ 0 → u ∈ Ioo (0 : ℝ) 1) (h0 : ∫ u, f u = 0) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) :
    ∃ P : ℝ → ℂ, ContDiff ℝ ∞ P ∧ (∀ u, HasDerivAt P (f u) u) ∧ (∀ u, u ∉ Ioo (0 : ℝ) 1 → P u = 0) ∧
      ∀ u, ‖P u‖ ≤ B := by
  have hc := hf.continuous
  set P : ℝ → ℂ := fun u => ∫ s in (0 : ℝ)..u, f s with hP
  have hd : ∀ u, HasDerivAt P (f u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hz : ∀ s, s ∉ Ioo (0 : ℝ) 1 → f s = 0 := fun s hs => by
    by_contra h1
    exact hs (h s h1)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hout : ∀ u, u ∉ Ioo (0 : ℝ) 1 → P u = 0 := by
    intro u hu
    show ∫ s in (0 : ℝ)..u, f s = 0
    by_cases h1 : u ≤ 0
    · have e : ∫ s in (0 : ℝ)..u, f s = ∫ s in (0 : ℝ)..u, (0 : ℂ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_ge h1] at hs
        exact hz s fun h2 => by linarith [h2.1, hs.2]
      rw [e, intervalIntegral.integral_zero]
    · have h2 : 1 ≤ u := by
        by_contra h3
        exact hu ⟨not_le.1 h1, not_le.1 h3⟩
      have e : ∫ s in (1 : ℝ)..u, f s = 0 := by
        have e1 : ∫ s in (1 : ℝ)..u, f s = ∫ s in (1 : ℝ)..u, (0 : ℂ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le h2] at hs
          exact hz s fun h4 => by linarith [h4.2, hs.1]
        rw [e1, intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
        (hc.intervalIntegrable 1 u), e, int01 h, h0, add_zero]
  refine ⟨P, contDiff_infty_iff_deriv.2 ⟨fun u => (hd u).differentiableAt, ?_⟩, hd, hout, fun u => ?_⟩
  · have e : deriv P = f := funext fun u => (hd u).deriv
    rw [e]
    exact hf
  · by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u) (f := f)
        (C := B) fun s _ => hB s
      rw [sub_zero, abs_of_pos hu.1] at h1
      exact h1.trans (mul_le_of_le_one_right hB0 hu.2.le)
    · rw [hout u hu, norm_zero]
      exact hB0

/-- **Transport to `[a, a + r)`.** -/
theorem exists_bump {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h : ∀ u, f u ≠ 0 → u ∈ Ioo (0 : ℝ) 1)
    (h0 : ∫ u, f u = 0) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) (hB' : ∀ u, ‖deriv f u‖ ≤ B) (a : ℝ) {r : ℝ}
    (hr : 0 < r) : ∃ Ω : 𝓢(ℝ, ℂ), (∀ y, dd Ω y = f ((y - a) / r)) ∧ (∀ y, ‖Ω y‖ ≤ B * r) ∧
      (∀ y, y ∉ Ioo a (a + r) → Ω y = 0) ∧ (∀ y, ‖dd (dd Ω) y‖ ≤ B / r) ∧
        ∀ y, y ∉ Ioo a (a + r) → dd (dd Ω) y = 0 := by
  obtain ⟨P, p1, p2, p3, p4⟩ := exists_primitive hf h h0 hB
  have hr0 : r ≠ 0 := hr.ne'
  have hmem : ∀ y, y ∉ Ioo a (a + r) → (y - a) / r ∉ Ioo (0 : ℝ) 1 := by
    intro y hy h1
    refine hy ⟨?_, ?_⟩
    · have := h1.1
      rw [lt_div_iff₀ hr, zero_mul] at this
      linarith
    · have := h1.2
      rw [div_lt_iff₀ hr, one_mul] at this
      linarith
  set F : ℝ → ℂ := fun y => (r : ℂ) * P ((y - a) / r) with hF
  have haff : ContDiff ℝ ∞ fun y : ℝ => (y - a) / r := (contDiff_id.sub contDiff_const).div_const r
  have hFs : ContDiff ℝ ∞ F := contDiff_const.mul (p1.comp haff)
  have hFz : ∀ y, y ∉ Ioo a (a + r) → F y = 0 := fun y hy => by
    show (r : ℂ) * P ((y - a) / r) = 0
    rw [p3 _ (hmem y hy), mul_zero]
  have hFc : HasCompactSupport F := HasCompactSupport.intro (isCompact_Icc (a := a) (b := a + r))
    fun y hy => hFz y fun h1 => hy (Ioo_subset_Icc_self h1)
  have hadiv : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y - a) / r) (1 / r) y := fun y =>
    ((hasDerivAt_id' y).sub_const a).div_const r
  have hF' : ∀ y, HasDerivAt F (f ((y - a) / r)) y := by
    intro y
    have h1 := ((p2 ((y - a) / r)).scomp y (hadiv y)).const_mul (r : ℂ)
    refine h1.congr_deriv ?_
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hr0,
      Complex.ofReal_one, one_mul]
  have hdf : ∀ u, HasDerivAt f (deriv f u) u := fun u =>
    ((contDiff_infty_iff_deriv.1 hf).1 u).hasDerivAt
  have hF'' : ∀ y, HasDerivAt (fun y => f ((y - a) / r)) (((1 / r : ℝ) : ℂ) * deriv f ((y - a) / r)) y :=
    fun y => ((hdf ((y - a) / r)).scomp y (hadiv y)).congr_deriv (Complex.real_smul)
  set Ω : 𝓢(ℝ, ℂ) := hFc.toSchwartzMap hFs with hΩ
  have hd1 : ∀ y, dd Ω y = f ((y - a) / r) := fun y => (hF' y).deriv
  have hd2 : ∀ y, dd (dd Ω) y = ((1 / r : ℝ) : ℂ) * deriv f ((y - a) / r) := by
    intro y
    have e : (fun y => dd Ω y) = fun y => f ((y - a) / r) := funext hd1
    show deriv (fun y => dd Ω y) y = _
    rw [e]
    exact (hF'' y).deriv
  refine ⟨Ω, hd1, fun y => ?_, hFz, fun y => ?_, fun y hy => ?_⟩
  · show ‖(r : ℂ) * P ((y - a) / r)‖ ≤ B * r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (p4 _) hr.le
  · rw [hd2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hB' _) hr.le
  · rw [hd2, deriv_supp h (contDiff_infty_iff_deriv.1 hf).2.continuous (hmem y hy), mul_zero]

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1 (p. 31): the kernel as a sum of tensor products of mean-zero bumps

A kernel on `[0,1]²`, supported in `[c, 1-c]²`, with zero integral in each variable while the other is
fixed.

* `MZ` — these kernels, with the derivative bounds used;
* `A2_four` — the double Fourier coefficients are at most `q(m)² q(n)² D`: four integrations by parts in
  each variable;
* `tensor_cut` — the Fourier series multiplied by the cutoffs, on the whole plane;
* **`tensor_mean_zero`** — `k(u,v) = ∑ c_{mn} ω_m(u) ω_n(v)`, absolutely convergent;
* `form_series` — the bilinear form of `k` as the sum of products of one-variable integrals.

The paper expands the double primitive of the kernel and differentiates.  Here the kernel itself is
expanded, and the mean of each factor is then removed; this changes nothing because the kernel has
zero marginals.  No primitive in two variables is needed.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory VonNeumann Set SquareFunction
open scoped ENNReal

noncomputable section

/-- Kernels on the unit square with zero marginals. -/
structure MZ (c D : ℝ) (k : ℝ × ℝ → ℂ) : Prop where
  good : Good 8 k
  supp : ∀ p, k p ≠ 0 → p.1 ∈ Icc c (1 - c) ∧ p.2 ∈ Icc c (1 - c)
  b00 : ∀ p, ‖k p‖ ≤ D
  b10 : ∀ p, ‖Dxx k p‖ ≤ D
  b01 : ∀ p, ‖Dtt k p‖ ≤ D
  b11 : ∀ p, ‖Dtt (Dxx k) p‖ ≤ D
  b20 : ∀ p, ‖Dxx (Dxx k) p‖ ≤ D
  b02 : ∀ p, ‖Dtt (Dtt k) p‖ ≤ D
  b22 : ∀ p, ‖Dtt (Dtt (Dxx (Dxx k))) p‖ ≤ D
  mx : ∀ v, ∫ u, k (u, v) = 0
  mt : ∀ u, ∫ v, k (u, v) = 0

theorem A2_x4 {F : ℝ × ℝ → ℂ} (hF : Good 4 F) {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    ‖A2 F m n‖ ≤ q m ^ 2 * ‖A2 (Dxx (Dxx F)) m n‖ := by
  have h2 : Good 2 F := hF.of_le (by norm_num)
  have h3 : Good 2 (Dxx F) := (hF.dir (k := 3) (1, 0)).dir (1, 0)
  rw [A2_x h2 hm, A2_x h3 hm, norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [sq (q m)]
  exact mul_self_le_mul_self (norm_nonneg _) (om_inv_le hm)

theorem A2_t4 {F : ℝ × ℝ → ℂ} (hF : Good 4 F) (m : ℤ) {n : ℤ} (hn : n ≠ 0) :
    ‖A2 F m n‖ ≤ q n ^ 2 * ‖A2 (Dtt (Dtt F)) m n‖ := by
  have h2 : Good 2 F := hF.of_le (by norm_num)
  have h3 : Good 2 (Dtt F) := (hF.dir (k := 3) (0, 1)).dir (0, 1)
  rw [A2_t h2 m hn, A2_t h3 m hn, norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [sq (q n)]
  exact mul_self_le_mul_self (norm_nonneg _) (om_inv_le hn)

/-- **Decay of the coefficients.** -/
theorem A2_four {c D : ℝ} {k : ℝ × ℝ → ℂ} (hk : MZ c D k) (m n : ℤ) :
    ‖A2 k m n‖ ≤ q m ^ 2 * (q n ^ 2 * D) := by
  have hq0 : q 0 = 1 := if_pos rfl
  have g4 : Good 4 k := hk.good.of_le (by norm_num)
  have g4' : Good 4 (Dxx (Dxx k)) :=
    ((((hk.good.dir (k := 7) (1, 0)).dir (k := 6) (1, 0)).dir (k := 5) (1, 0)).dir (k := 4) (1, 0))
  by_cases hm : m = 0
  · rw [hm, hq0, one_pow, one_mul]
    by_cases hn : n = 0
    · rw [hn, hq0, one_pow, one_mul]
      exact A2_triv hk.b00 0 0
    · exact (A2_t4 g4 0 hn).trans
        (mul_le_mul_of_nonneg_left (A2_triv hk.b02 0 n) (sq_nonneg _))
  · refine (A2_x4 g4 hm n).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    by_cases hn : n = 0
    · rw [hn, hq0, one_pow, one_mul]
      exact A2_triv hk.b20 m 0
    · exact (A2_t4 g4' m hn).trans
        (mul_le_mul_of_nonneg_left (A2_triv hk.b22 m n) (sq_nonneg _))

/-- The weight `q(m)² (1 + |m|)`. -/
def wt (m : ℤ) : ℝ := q m ^ 2 * (1 + |(m : ℝ)|)

theorem wt_nonneg (m : ℤ) : 0 ≤ wt m := by
  unfold wt
  positivity

theorem wt_le (m : ℤ) : wt m ≤ 32 * q m := by
  unfold wt
  by_cases hm : m = 0
  · have hq0 : q 0 = 1 := if_pos rfl
    rw [hm, hq0, Int.cast_zero, abs_zero]
    norm_num
  · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have h : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
      exact_mod_cast h
    have e : q m = 16 / |(m : ℝ)| ^ 2 := by
      unfold q
      rw [if_neg hm, sq_abs]
    have hq : q m * (1 + |(m : ℝ)|) ≤ 32 := by
      rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc q m ^ 2 * (1 + |(m : ℝ)|) = q m * (1 + |(m : ℝ)|) * q m := by ring
      _ ≤ 32 * q m := mul_le_mul_of_nonneg_right hq (q_nonneg m)

theorem wt_summable : Summable wt :=
  Summable.of_nonneg_of_le wt_nonneg wt_le (q_summable.mul_left 32)

theorem wt_sum : ∑' m, wt m ≤ 32 * Cq := by
  unfold Cq
  rw [← tsum_mul_left]
  exact wt_summable.tsum_le_tsum wt_le (q_summable.mul_left 32)

theorem sq_le_wt (m : ℤ) : q m ^ 2 ≤ wt m := by
  unfold wt
  exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [abs_nonneg (m : ℝ)])

theorem D_nonneg {c D : ℝ} {k : ℝ × ℝ → ℂ} (hk : MZ c D k) : 0 ≤ D :=
  (norm_nonneg _).trans (hk.b00 0)

theorem wt2_summable (D : ℝ) : Summable fun p : ℤ × ℤ => D * (wt p.1 * wt p.2) :=
  (wt_summable.mul_of_nonneg wt_summable wt_nonneg wt_nonneg).mul_left D

theorem coeff_wt {c D : ℝ} {k : ℝ × ℝ → ℂ} (hk : MZ c D k) (p : ℤ × ℤ) :
    ‖A2 k p.1 p.2‖ ≤ D * (wt p.1 * wt p.2) := by
  have hD := D_nonneg hk
  calc ‖A2 k p.1 p.2‖ ≤ q p.1 ^ 2 * (q p.2 ^ 2 * D) := A2_four hk p.1 p.2
    _ = D * (q p.1 ^ 2 * q p.2 ^ 2) := by ring
    _ ≤ D * (wt p.1 * wt p.2) := mul_le_mul_of_nonneg_left
        (mul_le_mul (sq_le_wt _) (sq_le_wt _) (sq_nonneg _) (wt_nonneg _)) hD

theorem coeff_summable {c D : ℝ} {k : ℝ × ℝ → ℂ} (hk : MZ c D k) :
    Summable fun p : ℤ × ℤ => ‖A2 k p.1 p.2‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (coeff_wt hk) (wt2_summable D)

/-! ### Integrating a series term by term -/

theorem series_int {b : ℤ × ℤ → ℂ} (hb : Summable fun p => ‖b p‖) {ψ : ℤ × ℤ → ℝ → ℂ}
    (hi : ∀ p, Integrable (ψ p)) {M : ℝ} (hM : ∀ p, ∫ x, ‖ψ p x‖ ≤ M) {K : ℝ → ℂ}
    (hK : ∀ x, HasSum (fun p => b p * ψ p x) (K x)) :
    HasSum (fun p => b p * ∫ x, ψ p x) (∫ x, K x) := by
  have h1 : Summable fun p => ∫ x, ‖b p * ψ p x‖ := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun x => norm_nonneg _) (fun p => ?_)
      (hb.mul_right M)
    have e : ∫ x, ‖b p * ψ p x‖ = ‖b p‖ * ∫ x, ‖ψ p x‖ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => norm_mul _ _)
    rw [e]
    exact mul_le_mul_of_nonneg_left (hM p) (norm_nonneg _)
  have h2 := hasSum_integral_of_summable_integral_norm
    (F := fun (p : ℤ × ℤ) (x : ℝ) => b p * ψ p x) (fun p => (hi p).const_mul (b p)) h1
  have e1 : (fun p => ∫ x, b p * ψ p x) = fun p => b p * ∫ x, ψ p x :=
    funext fun p => integral_const_mul _ _
  have e2 : ∫ x, (∑' p, b p * ψ p x) = ∫ x, K x :=
    integral_congr_ae (ae_of_all _ fun x => (hK x).tsum_eq)
  rw [e2] at h2
  rw [← e1]
  exact h2

variable [Fact ((0 : ℝ) < 16)] {c D L : ℝ} {k : ℝ × ℝ → ℂ} {η : ℝ → ℂ}

theorem fourier_ch (m : ℤ) (x : ℝ) : (fourier m (x : AddCircle (16 : ℝ)) : ℂ) = ch m x := by
  rw [fourier_coe_apply]
  unfold ch ee
  congr 1
  push_cast
  ring

/-- **The series with cutoffs**, on the whole plane. -/
theorem tensor_cut (hk : MZ c D k) (hη : Cut c L η) (u v : ℝ) :
    HasSum (fun p : ℤ × ℤ => A2 k p.1 p.2 * (phm η p.1 u * phm η p.2 v)) (k (u, v)) := by
  by_cases h : η u = 0 ∨ η v = 0
  · -- both sides vanish
    have hz : k (u, v) = 0 := by
      by_contra h0
      obtain ⟨h1, h2⟩ := hk.supp _ h0
      rcases h with h | h
      · rw [hη.one u h1] at h
        exact one_ne_zero h
      · rw [hη.one v h2] at h
        exact one_ne_zero h
    have e : (fun p : ℤ × ℤ => A2 k p.1 p.2 * (phm η p.1 u * phm η p.2 v)) = fun _ => 0 := by
      funext p
      unfold phm
      rcases h with h | h
      · rw [h, zero_mul, zero_mul, mul_zero]
      · rw [h, zero_mul, mul_zero, mul_zero]
    rw [e, hz]
    exact hasSum_zero
  · rw [not_or] at h
    have hu := hη.supp u h.1
    have hv := hη.supp v h.2
    have bu : u ∈ box := mem_box (by linarith [hu.1]) (by linarith [hu.2])
    have bv : v ∈ box := mem_box (by linarith [hv.1]) (by linarith [hv.2])
    have hser := kernel_series (hk.good.of_le (by norm_num : 4 ≤ 8)) hk.b00 hk.b10 hk.b01 hk.b11 bu bv
    have hsum : Summable fun p : ℤ × ℤ => A2 k p.1 p.2 *
        (fourier p.1 (u : AddCircle (16 : ℝ)) * fourier p.2 (v : AddCircle (16 : ℝ))) := by
      refine Summable.of_norm_bounded (coeff_summable hk) fun p => ?_
      rw [norm_mul, norm_mul, fourier_ch, fourier_ch, ch_norm, ch_norm, one_mul, mul_one]
    have h1 := (hsum.hasSum.mul_left (η u * η v))
    rw [← hser] at h1
    have e1 : η u * η v * k (u, v) = k (u, v) := by
      by_cases h0 : k (u, v) = 0
      · rw [h0, mul_zero]
      · obtain ⟨h2, h3⟩ := hk.supp _ h0
        rw [hη.one u h2, hη.one v h3, one_mul, one_mul]
    rw [e1] at h1
    have e2 : (fun p : ℤ × ℤ => A2 k p.1 p.2 * (phm η p.1 u * phm η p.2 v)) =
        fun p : ℤ × ℤ => η u * η v * (A2 k p.1 p.2 *
          (fourier p.1 (u : AddCircle (16 : ℝ)) * fourier p.2 (v : AddCircle (16 : ℝ)))) := by
      funext p
      rw [fourier_ch, fourier_ch]
      unfold phm
      ring
    rw [e2]
    exact h1

omit [Fact ((0 : ℝ) < 16)] in
theorem norm_int01_le {f : ℝ → ℂ} (h : ∀ u, f u ≠ 0 → u ∈ Ioo (0 : ℝ) 1) {B : ℝ}
    (hB : ∀ u, ‖f u‖ ≤ B) : ∫ u, ‖f u‖ ≤ B := by
  have h1 := int01_le (f := fun u => ((‖f u‖ : ℝ) : ℂ)) (fun u hu => h u fun h0 => hu (by
    show ((‖f u‖ : ℝ) : ℂ) = 0
    rw [h0, norm_zero, Complex.ofReal_zero])) (B := B) fun u => by
      rw [Complex.norm_real, norm_norm]
      exact hB u
  rw [integral_complex_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun u => norm_nonneg _)] at h1
  exact h1

/-- **The tensor decomposition into mean-zero bumps.** -/
theorem tensor_mean_zero (hk : MZ c D k) (hη : Cut c L η) (hL : 0 ≤ L) (u v : ℝ) :
    HasSum (fun p : ℤ × ℤ => A2 k p.1 p.2 * (omm η p.1 u * omm η p.2 v)) (k (u, v)) := by
  have hb := coeff_summable hk
  have hphi : ∀ m, Integrable (phm η m) := fun m =>
    int_of_supp (phm_supp hη m) (phm_smooth hη m).continuous
  have hphn : ∀ m, ∫ x, ‖phm η m x‖ ≤ 1 := fun m => norm_int01_le (phm_supp hη m) (phm_le hη m)
  -- removing the mean in the first variable
  have step1 : ∀ u v, HasSum (fun p : ℤ × ℤ => A2 k p.1 p.2 * (omm η p.1 u * phm η p.2 v))
      (k (u, v)) := by
    intro u v
    have h1 : HasSum (fun p : ℤ × ℤ => A2 k p.1 p.2 * ∫ x, phm η p.1 x * phm η p.2 v)
        (∫ x, k (x, v)) := by
      refine series_int hb (ψ := fun p x => phm η p.1 x * phm η p.2 v) (M := 1)
        (fun p => (hphi p.1).mul_const _) (fun p => ?_) fun x => tensor_cut hk hη x v
      have e : ∫ x, ‖phm η p.1 x * phm η p.2 v‖ = (∫ x, ‖phm η p.1 x‖) * ‖phm η p.2 v‖ := by
        rw [← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun x => norm_mul _ _)
      rw [e]
      exact mul_le_one₀ (hphn p.1) (norm_nonneg _) (phm_le hη p.2 v)
    rw [hk.mx v] at h1
    have h2 := (tensor_cut hk hη u v).sub (h1.mul_left ((∫ s, η s)⁻¹ * η u))
    rw [mul_zero, sub_zero] at h2
    refine h2.congr_fun fun p => ?_
    show A2 k p.1 p.2 * (omm η p.1 u * phm η p.2 v) = A2 k p.1 p.2 * (phm η p.1 u * phm η p.2 v) -
      (∫ s, η s)⁻¹ * η u * (A2 k p.1 p.2 * ∫ x, phm η p.1 x * phm η p.2 v)
    rw [integral_mul_const]
    unfold omm
    ring
  -- and in the second
  have h1 : HasSum (fun p : ℤ × ℤ => A2 k p.1 p.2 * ∫ x, omm η p.1 u * phm η p.2 x)
      (∫ x, k (u, x)) := by
    refine series_int hb (ψ := fun p x => omm η p.1 u * phm η p.2 x) (M := (1 + L) ^ 2)
      (fun p => (hphi p.2).const_mul _) (fun p => ?_) fun x => step1 u x
    have e : ∫ x, ‖omm η p.1 u * phm η p.2 x‖ = ‖omm η p.1 u‖ * ∫ x, ‖phm η p.2 x‖ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => norm_mul _ _)
    rw [e]
    calc _ ≤ (1 + L) ^ 2 * 1 := mul_le_mul (omm_size hη hL p.1 u) (hphn p.2)
          (integral_nonneg fun _ => norm_nonneg _) (sq_nonneg _)
      _ = (1 + L) ^ 2 := mul_one _
  rw [hk.mt u] at h1
  have h2 := (step1 u v).sub (h1.mul_left ((∫ s, η s)⁻¹ * η v))
  rw [mul_zero, sub_zero] at h2
  refine h2.congr_fun fun p => ?_
  show A2 k p.1 p.2 * (omm η p.1 u * omm η p.2 v) = A2 k p.1 p.2 * (omm η p.1 u * phm η p.2 v) -
    (∫ s, η s)⁻¹ * η v * (A2 k p.1 p.2 * ∫ x, omm η p.1 u * phm η p.2 x)
  rw [integral_const_mul]
  generalize omm η p.1 u = z
  unfold omm
  ring

/-! ### The bilinear form -/

/-- **The form as a series of products.**  `F, G` are such that all the one-variable products are
integrable with uniformly bounded integrals; this holds for `F, G ∈ L²`. -/
theorem form_series (hk : MZ c D k) (hη : Cut c L η) (hL : 0 ≤ L) (a : ℝ) (r : ℝ) (a' r' : ℝ)
    {F G : ℝ → ℂ} {M M' : ℝ}
    (hF : ∀ m, Integrable fun x => omm η m ((x - a) / r) * F x)
    (hF' : ∀ m, ∫ x, ‖omm η m ((x - a) / r) * F x‖ ≤ M)
    (hG : ∀ m, Integrable fun y => omm η m ((y - a') / r') * G y)
    (hG' : ∀ m, ∫ y, ‖omm η m ((y - a') / r') * G y‖ ≤ M') :
    HasSum (fun p : ℤ × ℤ => A2 k p.1 p.2 * ((∫ x, omm η p.1 ((x - a) / r) * F x) *
        ∫ y, omm η p.2 ((y - a') / r') * G y))
      (∫ y, (∫ x, k ((x - a) / r, (y - a') / r') * F x) * G y) := by
  have hb := coeff_summable hk
  have hM : 0 ≤ M := (integral_nonneg fun _ => norm_nonneg _).trans (hF' 0)
  -- the inner integral
  have h1 : ∀ y, HasSum (fun p : ℤ × ℤ => A2 k p.1 p.2 *
      ((∫ x, omm η p.1 ((x - a) / r) * F x) * (omm η p.2 ((y - a') / r') * G y)))
        ((∫ x, k ((x - a) / r, (y - a') / r') * F x) * G y) := by
    intro y
    have h2 : HasSum (fun p : ℤ × ℤ => A2 k p.1 p.2 *
        ∫ x, omm η p.1 ((x - a) / r) * F x * omm η p.2 ((y - a') / r'))
        (∫ x, k ((x - a) / r, (y - a') / r') * F x) := by
      refine series_int hb
        (ψ := fun p x => omm η p.1 ((x - a) / r) * F x * omm η p.2 ((y - a') / r'))
        (M := M * (1 + L) ^ 2) (fun p => (hF p.1).mul_const _) (fun p => ?_) fun x => ?_
      · have e : ∫ x, ‖omm η p.1 ((x - a) / r) * F x * omm η p.2 ((y - a') / r')‖ =
            (∫ x, ‖omm η p.1 ((x - a) / r) * F x‖) * ‖omm η p.2 ((y - a') / r')‖ := by
          rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun x => norm_mul _ _)
        rw [e]
        exact mul_le_mul (hF' p.1) (omm_size hη hL _ _) (norm_nonneg _) hM
      · have h3 := (tensor_mean_zero hk hη hL ((x - a) / r) ((y - a') / r')).mul_right (F x)
        refine h3.congr_fun fun p => ?_
        ring
    have h4 := h2.mul_right (G y)
    refine h4.congr_fun fun p => ?_
    show A2 k p.1 p.2 * ((∫ x, omm η p.1 ((x - a) / r) * F x) * (omm η p.2 ((y - a') / r') * G y)) =
      A2 k p.1 p.2 * (∫ x, omm η p.1 ((x - a) / r) * F x * omm η p.2 ((y - a') / r')) * G y
    rw [integral_mul_const]
    ring
  -- the outer integral
  have h5 := series_int hb
    (ψ := fun p y => (∫ x, omm η p.1 ((x - a) / r) * F x) * (omm η p.2 ((y - a') / r') * G y))
    (M := M * M') (fun p => (hG p.2).const_mul _) (fun p => ?_) h1
  · refine h5.congr_fun fun p => ?_
    show A2 k p.1 p.2 * ((∫ x, omm η p.1 ((x - a) / r) * F x) *
        ∫ y, omm η p.2 ((y - a') / r') * G y) = A2 k p.1 p.2 *
      ∫ y, (∫ x, omm η p.1 ((x - a) / r) * F x) * (omm η p.2 ((y - a') / r') * G y)
    rw [integral_const_mul]
  · have e : ∫ y, ‖(∫ x, omm η p.1 ((x - a) / r) * F x) * (omm η p.2 ((y - a') / r') * G y)‖ =
        ‖∫ x, omm η p.1 ((x - a) / r) * F x‖ * ∫ y, ‖omm η p.2 ((y - a') / r') * G y‖ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => norm_mul _ _)
    rw [e]
    exact mul_le_mul ((norm_integral_le_integral_norm _).trans (hF' p.1)) (hG' p.2)
      (integral_nonneg fun _ => norm_nonneg _) hM

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1 (p. 31): the scale sum for the linear clumps

At every retained scale `n` there are finitely many centers `ν`, and on every interval of length `q n`
in a disjoint family a kernel with zero marginals.  The form with kernel `k_I(x,y) e(νx) e(-νy)` is
summed absolutely over all scales, centers and intervals.

* `rows_neg` — the square-function estimate for the reflected centers;
* `cs_rows` — Cauchy–Schwarz over the two families of rows;
* `row_series` — the form on one interval as a series of products of rows;
* `RowE` — inputs, possibly changing with the interval, whose rows satisfy the square-function
  estimate: `rowE_fixed` (one input), `rowE_energy` (energy sequences, class (3) of the paper),
  `RowE.add` (sums);
* **`linear_seq`**, `linear_scales` — the sum is at most `C₁ D B X Y`, where `B` bounds the multiplicity
  of the centers, `X, Y` are the constants of the inputs, and `C₁` depends only on the margin `c`;
* **`linear_heights`** — with `B` from the height bins.

Projection sequences, class (2) of the paper, are covered in `Section05/Lemma5_1.lean`.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset VonNeumann SquareFunction ScaleSum SchwartzMap

noncomputable section

variable {κ : Type*}

/-- Reflected centers have the same multiplicity. -/
theorem mult_neg {N : Finset ℤ} {q : ℤ → ℝ} {C : ℤ → Finset ℝ} {B : ℝ}
    (hB : ∀ ξ, ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤ B) (ξ : ℝ) :
    ∑ n ∈ N, ∑ ν ∈ (C n).image (fun ν => -ν), mw (q n * (ξ - ν)) ≤ B := by
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) (hB (-ξ))
  rw [sum_image fun x _ y _ h => neg_injective h]
  refine sum_congr rfl fun ν _ => ?_
  rw [← mw_abs, ← mw_abs (q n * (-ξ - ν))]
  congr 1
  rw [← abs_neg (q n * (-ξ - ν))]
  congr 1
  ring

theorem rows_neg {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {C : ℤ → Finset ℝ}
    {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {A : ℝ} (hA : 0 < A) {Ω : ℤ → κ → 𝓢(ℝ, ℂ)}
    (hΩ : ∀ n, Bumps (S n) A (q n) (Ω n)) {B : ℝ}
    (hB : ∀ ξ, ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤ B) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) (-ν) fun y => F y‖ ^ 2 ≤
      50 * A ^ 2 * B * ‖F‖ ^ 2 := by
  have h := bessel_L2 (J := J) hq hA hΩ (mult_neg hB) F
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) h
  rw [sum_image fun x _ y _ h => neg_injective h]

/-- **Admissible inputs for the scale sum.**  The rows of the inputs `F n k` satisfy the
square-function estimate with constant `X`, for the centers `ν` and for `-ν`. -/
def RowE (N : Finset ℤ) (q : ℤ → ℝ) (C : ℤ → Finset ℝ) (J : ℤ → Finset κ) (S : ℤ → κ → Set ℝ)
    (B X : ℝ) (F : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ {A : ℝ}, 0 < A → ∀ {Ω : ℤ → κ → 𝓢(ℝ, ℂ)}, (∀ n, Bumps (S n) A (q n) (Ω n)) →
    (∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) ν fun y => F n k y‖ ^ 2 ≤
      50 * A ^ 2 * B * X ^ 2) ∧
    ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) (-ν) fun y => F n k y‖ ^ 2 ≤
      50 * A ^ 2 * B * X ^ 2

/-- A fixed input. -/
theorem rowE_fixed {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {C : ℤ → Finset ℝ}
    {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {B : ℝ}
    (hB : ∀ ξ, ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤ B) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    RowE N q C J S B ‖F‖ fun _ _ => F := by
  intro A hA Ω hΩ
  exact ⟨bessel_L2 hq hA hΩ hB F, rows_neg hq hA hΩ hB F⟩

/-- **Energy sequences**: inputs `Z n k` with `∑ ‖Z n k‖² ≤ X²`.  The square-function estimate is
applied to each interval separately, and the energies are added. -/
theorem rowE_energy {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {C : ℤ → Finset ℝ}
    {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {B : ℝ}
    (hB : ∀ ξ, ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤ B)
    {Z : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X : ℝ}
    (hZ : ∑ n ∈ N, ∑ k ∈ J n, ‖Z n k‖ ^ 2 ≤ X ^ 2) : RowE N q C J S B X Z := by
  intro A hA Ω hΩ
  have hB0 : 0 ≤ B := (sum_nonneg fun n _ => sum_nonneg fun ν _ => mw_nonneg _).trans (hB 0)
  -- one scale only
  have hB1 : ∀ n ∈ N, ∀ ξ, ∑ m ∈ ({n} : Finset ℤ), ∑ ν ∈ C m, mw (q m * (ξ - ν)) ≤ B := by
    intro n hn ξ
    refine le_trans (sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.2 hn) fun m _ _ =>
      sum_nonneg fun ν _ => mw_nonneg _) (hB ξ)
  have hone : ∀ n ∈ N, ∀ k ∈ J n,
      (∑ ν ∈ C n, (q n)⁻¹ * ‖rowW (Ω n k) ν fun y => Z n k y‖ ^ 2 ≤ 50 * A ^ 2 * B * ‖Z n k‖ ^ 2) ∧
      ∑ ν ∈ C n, (q n)⁻¹ * ‖rowW (Ω n k) (-ν) fun y => Z n k y‖ ^ 2 ≤
        50 * A ^ 2 * B * ‖Z n k‖ ^ 2 := by
    intro n hn k _
    have h1 := bessel_L2 (J := fun _ => {k}) hq hA hΩ (hB1 n hn) (Z n k)
    have h2 := rows_neg (J := fun _ => {k}) hq hA hΩ (hB1 n hn) (Z n k)
    simp only [sum_singleton] at h1 h2
    exact ⟨h1, h2⟩
  have hc0 : 0 ≤ 50 * A ^ 2 * B := by positivity
  have hsum : ∑ n ∈ N, ∑ k ∈ J n, 50 * A ^ 2 * B * ‖Z n k‖ ^ 2 ≤ 50 * A ^ 2 * B * X ^ 2 := by
    have e : ∑ n ∈ N, ∑ k ∈ J n, 50 * A ^ 2 * B * ‖Z n k‖ ^ 2 =
        50 * A ^ 2 * B * ∑ n ∈ N, ∑ k ∈ J n, ‖Z n k‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => (mul_sum _ _ _).symm
    rw [e]
    exact mul_le_mul_of_nonneg_left hZ hc0
  constructor
  · refine le_trans (sum_le_sum fun n hn => ?_) hsum
    rw [sum_comm]
    exact sum_le_sum fun k hk => (hone n hn k hk).1
  · refine le_trans (sum_le_sum fun n hn => ?_) hsum
    rw [sum_comm]
    exact sum_le_sum fun k hk => (hone n hn k hk).2

/-- The rows are linear in the input. -/
theorem rowW_add (Ω : 𝓢(ℝ, ℂ)) (ν : ℝ) (F G : Lp ℂ 2 (volume : Measure ℝ)) :
    rowW Ω ν (fun y => (F + G : Lp ℂ 2 (volume : Measure ℝ)) y) =
      rowW Ω ν (fun y => F y) + rowW Ω ν fun y => G y := by
  rw [rowW_inner, rowW_inner, rowW_inner, inner_add_right]

/-- **Sums of two admissible inputs.** -/
theorem RowE.add {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {C : ℤ → Finset ℝ}
    {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {B X Y : ℝ} (hB : 0 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (hF : RowE N q C J S B X F)
    (hG : RowE N q C J S B Y G) : RowE N q C J S B (2 * (X + Y)) fun n k => F n k + G n k := by
  intro A hA Ω hΩ
  have hc0 : 0 ≤ 50 * A ^ 2 * B := by positivity
  have hpt : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have key : ∀ s : ℝ → ℝ, (∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ *
      ‖rowW (Ω n k) (s ν) fun y => (F n k + G n k : Lp ℂ 2 (volume : Measure ℝ)) y‖ ^ 2) ≤
      2 * (∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) (s ν) fun y => F n k y‖ ^ 2) +
      2 * ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) (s ν) fun y => G n k y‖ ^ 2 := by
    intro s
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n _ => sum_le_sum fun ν _ => sum_le_sum fun k _ => ?_
    rw [rowW_add]
    have h1 := mul_le_mul_of_nonneg_left (hpt (rowW (Ω n k) (s ν) fun y => F n k y)
      (rowW (Ω n k) (s ν) fun y => G n k y)) (inv_nonneg.2 (hq n).le)
    linarith
  have hfin : 2 * (50 * A ^ 2 * B * X ^ 2) + 2 * (50 * A ^ 2 * B * Y ^ 2) ≤
      50 * A ^ 2 * B * (2 * (X + Y)) ^ 2 := by
    have h1 : 2 * X ^ 2 + 2 * Y ^ 2 ≤ (2 * (X + Y)) ^ 2 := by
      nlinarith [mul_nonneg hX hY, sq_nonneg X, sq_nonneg Y]
    have h2 := mul_le_mul_of_nonneg_left h1 hc0
    linarith
  obtain ⟨f1, f2⟩ := hF hA hΩ
  obtain ⟨g1, g2⟩ := hG hA hΩ
  exact ⟨(key fun ν => ν).trans (by linarith), (key fun ν => -ν).trans (by linarith)⟩

/-- **Cauchy–Schwarz over the rows.** -/
theorem cs_rows {ρ : Type*} (R : Finset ρ) {w x y : ρ → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) {X Y : ℝ} (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : ∑ i ∈ R, w i * x i ^ 2 ≤ X ^ 2)
    (hY : ∑ i ∈ R, w i * y i ^ 2 ≤ Y ^ 2) : ∑ i ∈ R, w i * (x i * y i) ≤ X * Y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hX0 hY0)
  have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul R (r := fun i => w i * (x i * y i))
    (f := fun i => w i * x i ^ 2) (g := fun i => w i * y i ^ 2)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    fun i _ => by ring
  refine h.trans ?_
  rw [mul_pow]
  exact mul_le_mul hX hY (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg X)

/-- The product of a bump with an `L²` function, dominated on the interval. -/
theorem bump_dom {η : ℝ → ℂ} {c L : ℝ} (hη : Cut c L η) (hL : 0 ≤ L) {a r : ℝ} (hr : 0 < r)
    (F : Lp ℂ 2 (volume : Measure ℝ)) (ν : ℝ) :
    ∃ M : ℝ, ∀ m : ℤ, Integrable (fun x => omm η m ((x - a) / r) * (ee (ν * x) * F x)) ∧
      ∫ x, ‖omm η m ((x - a) / r) * (ee (ν * x) * F x)‖ ≤ M := by
  set S := Set.Ioo a (a + r) with hS
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ, hS, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hF : Integrable (fun x => F x) (volume.restrict S) :=
    ((Lp.memLp F).restrict S).integrable (by norm_num)
  have hdom : Integrable (S.indicator fun x => (1 + L) ^ 2 * ‖F x‖) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (hF.norm.const_mul _)
  have hpt : ∀ (m : ℤ) (x : ℝ), ‖omm η m ((x - a) / r) * (ee (ν * x) * F x)‖ ≤
      S.indicator (fun x => (1 + L) ^ 2 * ‖F x‖) x := by
    intro m x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, norm_mul, norm_mul, ee_norm, one_mul]
      exact mul_le_mul_of_nonneg_right (omm_size hη hL m _) (norm_nonneg _)
    · have h0 : omm η m ((x - a) / r) = 0 := by
        by_contra h1
        have h2 := omm_supp hη m _ h1
        refine hx ⟨?_, ?_⟩
        · have := h2.1
          rw [lt_div_iff₀ hr, zero_mul] at this
          linarith
        · have := h2.2
          rw [div_lt_iff₀ hr, one_mul] at this
          linarith
      rw [Set.indicator_of_notMem hx, h0, zero_mul, norm_zero]
  refine ⟨∫ x, S.indicator (fun x => (1 + L) ^ 2 * ‖F x‖) x, fun m => ?_⟩
  have hmeas : AEStronglyMeasurable (fun x => omm η m ((x - a) / r) * (ee (ν * x) * F x)) volume := by
    refine AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul ?_ (Lp.aestronglyMeasurable F))
    · exact ((omm_smooth hη m).continuous.comp
        ((continuous_id.sub continuous_const).div_const r)).aestronglyMeasurable
    · exact (ee_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hi : Integrable (fun x => omm η m ((x - a) / r) * (ee (ν * x) * F x)) :=
    hdom.mono' hmeas (ae_of_all _ (hpt m))
  exact ⟨hi, integral_mono hi.norm hdom (hpt m)⟩

/-- The value of the form on one interval, with center `ν`. -/
def cellForm (k : ℝ × ℝ → ℂ) (a r ν : ℝ) (F G : ℝ → ℂ) : ℂ :=
  ∫ y, (∫ x, k ((x - a) / r, (y - a) / r) * (ee (ν * x) * F x)) * (ee (-ν * y) * G y)

variable [Fact ((0 : ℝ) < 16)]

/-- **One interval.** -/
theorem row_series {c D L : ℝ} {k : ℝ × ℝ → ℂ} {η : ℝ → ℂ} (hk : MZ c D k) (hη : Cut c L η)
    (hL : 0 ≤ L) {a r : ℝ} (hr : 0 < r) (ν : ℝ) (F G : Lp ℂ 2 (volume : Measure ℝ))
    {Ω : ℤ → 𝓢(ℝ, ℂ)} (hΩ : ∀ m y, dd (Ω m) y = omm η m ((y - a) / r)) :
    HasSum (fun p : ℤ × ℤ => A2 k p.1 p.2 * (rowW (Ω p.1) ν (fun y => F y) *
      rowW (Ω p.2) (-ν) fun y => G y)) (cellForm k a r ν (fun y => F y) fun y => G y) := by
  obtain ⟨M, hM⟩ := bump_dom hη hL (a := a) hr F ν
  obtain ⟨M', hM'⟩ := bump_dom hη hL (a := a) hr G (-ν)
  have h := form_series hk hη hL a r a r (F := fun x => ee (ν * x) * F x)
    (G := fun y => ee (-ν * y) * G y) (fun m => (hM m).1) (fun m => (hM m).2)
      (fun m => (hM' m).1) fun m => (hM' m).2
  refine h.congr_fun fun p => ?_
  have e1 : rowW (Ω p.1) ν (fun y => F y) =
      ∫ x, omm η p.1 ((x - a) / r) * (ee (ν * x) * F x) :=
    integral_congr_ae (ae_of_all _ fun x => by
      show dd (Ω p.1) x * _ = _
      rw [hΩ])
  have e2 : rowW (Ω p.2) (-ν) (fun y => G y) =
      ∫ x, omm η p.2 ((x - a) / r) * (ee (-ν * x) * G x) :=
    integral_congr_ae (ae_of_all _ fun x => by
      show dd (Ω p.2) x * _ = _
      rw [hΩ])
  rw [e1, e2]

/-- **The scale sum for linear clumps**, with inputs that may change with the interval. -/
theorem linear_seq {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → ∀ {C : ℤ → Finset ℝ} {J : ℤ → Finset κ}
      {a : ℤ → κ → ℝ}, (∀ n i j, i ≠ j →
        Disjoint (Set.Ioo (a n i) (a n i + q n)) (Set.Ioo (a n j) (a n j + q n))) →
      ∀ {D : ℝ} {k : ℤ → ℝ → κ → ℝ × ℝ → ℂ}, 0 ≤ D → (∀ n ν i, MZ c D (k n ν i)) →
      ∀ {B : ℝ}, 0 ≤ B → ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y →
      RowE N q C J (fun n i => Set.Ioo (a n i) (a n i + q n)) B X F →
      RowE N q C J (fun n i => Set.Ioo (a n i) (a n i + q n)) B Y G →
        ∑ n ∈ N, ∑ ν ∈ C n, ∑ i ∈ J n, (q n)⁻¹ *
          ‖cellForm (k n ν i) (a n i) (q n) ν (fun y => F n i y) fun y => G n i y‖ ≤
            C₁ * D * B * (X * Y) := by
  obtain ⟨L, η, hL, hη⟩ := cut_exists hc hc2
  refine ⟨50 * (1 + L) ^ 4 * (32 * Cq) ^ 2, by positivity, ?_⟩
  intro N q hq C J a hdis D k hD hk B hB0 F G X Y hX hY hF hG
  -- the bumps
  set Am : ℤ → ℝ := fun m => (1 + L) ^ 2 * (1 + |(m : ℝ)|) with hAm
  have hAm0 : ∀ m, 0 < Am m := fun m => by
    show 0 < (1 + L) ^ 2 * (1 + |(m : ℝ)|)
    positivity
  have hsize : ∀ m u, ‖omm η m u‖ ≤ Am m := fun m u =>
    (omm_size hη hL m u).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith [abs_nonneg (m : ℝ)]))
  have hex := fun (m : ℤ) (n : ℤ) (i : κ) => exists_bump (omm_smooth hη m) (omm_supp hη m)
    (omm_mean hη m) (hsize m) (omm_deriv_size hη hL m) (a n i) (hq n)
  choose Ω o1 o2 o3 o4 o5 using hex
  have hΩ : ∀ m n, Bumps (fun i => Set.Ioo (a n i) (a n i + q n)) (Am m) (q n) (Ω m n) := fun m n =>
    { meas := fun i => measurableSet_Ioo
      disj := hdis n
      vol := fun i => by
        rw [Real.volume_Ioo, add_sub_cancel_left]
      b0 := o2 m n
      v0 := o3 m n
      b2 := o4 m n
      v2 := o5 m n }
  -- all rows as one finite set
  set R : Finset (Σ _ : ℤ, ℝ × κ) := N.sigma fun n => C n ×ˢ J n with hR
  have hflat : ∀ f : ℤ → ℝ → κ → ℝ, ∑ n ∈ N, ∑ ν ∈ C n, ∑ i ∈ J n, f n ν i =
      ∑ p ∈ R, f p.1 p.2.1 p.2.2 := by
    intro f
    rw [hR, sum_sigma]
    exact sum_congr rfl fun n _ => (sum_product (C n) (J n) fun x => f n x.1 x.2).symm
  set W : ℤ → (Σ _ : ℤ, ℝ × κ) → ℂ := fun m p => rowW (Ω m p.1 p.2.2) p.2.1 fun y => F p.1 p.2.2 y with hW
  set W' : ℤ → (Σ _ : ℤ, ℝ × κ) → ℂ := fun m p => rowW (Ω m p.1 p.2.2) (-p.2.1) fun y =>
    G p.1 p.2.2 y with hW'
  set T : (Σ _ : ℤ, ℝ × κ) → ℂ := fun p =>
    cellForm (k p.1 p.2.1 p.2.2) (a p.1 p.2.2) (q p.1) p.2.1 (fun y => F p.1 p.2.2 y)
      fun y => G p.1 p.2.2 y with hT
  have hser : ∀ p, HasSum (fun s : ℤ × ℤ => A2 (k p.1 p.2.1 p.2.2) s.1 s.2 * (W s.1 p * W' s.2 p))
      (T p) := fun p =>
    row_series (Ω := fun m => Ω m p.1 p.2.2) (hk p.1 p.2.1 p.2.2) hη hL (hq p.1) p.2.1
      (F p.1 p.2.2) (G p.1 p.2.2)
      fun m y => o1 m p.1 p.2.2 y
  -- the rows of one pair of indices
  have hpair : ∀ s : ℤ × ℤ, ∑ p ∈ R, (q p.1)⁻¹ * (‖W s.1 p‖ * ‖W' s.2 p‖) ≤
      50 * Am s.1 * Am s.2 * B * (X * Y) := by
    intro s
    set β := Real.sqrt (50 * B) with hβ
    have hβ2 : β ^ 2 = 50 * B := Real.sq_sqrt (by positivity)
    have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
    have h1 : ∑ p ∈ R, (q p.1)⁻¹ * ‖W s.1 p‖ ^ 2 ≤ (β * Am s.1 * X) ^ 2 := by
      have h := (hF (hAm0 s.1) (hΩ s.1)).1
      rw [hflat fun n ν i => (q n)⁻¹ * ‖rowW (Ω s.1 n i) ν fun y => F n i y‖ ^ 2] at h
      refine h.trans (le_of_eq ?_)
      rw [show (β * Am s.1 * X) ^ 2 = β ^ 2 * Am s.1 ^ 2 * X ^ 2 by ring, hβ2]
      ring
    have h2 : ∑ p ∈ R, (q p.1)⁻¹ * ‖W' s.2 p‖ ^ 2 ≤ (β * Am s.2 * Y) ^ 2 := by
      have h := (hG (hAm0 s.2) (hΩ s.2)).2
      rw [hflat fun n ν i => (q n)⁻¹ * ‖rowW (Ω s.2 n i) (-ν) fun y => G n i y‖ ^ 2] at h
      refine h.trans (le_of_eq ?_)
      rw [show (β * Am s.2 * Y) ^ 2 = β ^ 2 * Am s.2 ^ 2 * Y ^ 2 by ring, hβ2]
      ring
    refine (cs_rows R (w := fun p => (q p.1)⁻¹) (x := fun p => ‖W s.1 p‖) (y := fun p => ‖W' s.2 p‖)
      (fun p => inv_nonneg.2 (hq p.1).le) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg hβ0 (hAm0 _).le) hX)
      (mul_nonneg (mul_nonneg hβ0 (hAm0 _).le) hY) h1 h2).trans (le_of_eq ?_)
    calc β * Am s.1 * X * (β * Am s.2 * Y) = β ^ 2 * (Am s.1 * Am s.2 * (X * Y)) := by ring
      _ = _ := by
          rw [hβ2]
          ring
  -- phases
  have hph : ∀ p, ∃ z : ℂ, ‖z‖ = 1 ∧ ((‖T p‖ : ℝ) : ℂ) = z * T p := fun p =>
    RCLike.exists_norm_eq_mul_self (T p)
  choose z hz1 hz2 using hph
  have htot : HasSum (fun s : ℤ × ℤ => ∑ p ∈ R, (((q p.1)⁻¹ : ℝ) : ℂ) * z p *
      (A2 (k p.1 p.2.1 p.2.2) s.1 s.2 * (W s.1 p * W' s.2 p)))
      (∑ p ∈ R, (((q p.1)⁻¹ : ℝ) : ℂ) * z p * T p) :=
    hasSum_sum fun p _ => (hser p).mul_left _
  have hval : ∑ p ∈ R, (((q p.1)⁻¹ : ℝ) : ℂ) * z p * T p =
      ((∑ p ∈ R, (q p.1)⁻¹ * ‖T p‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_assoc, ← hz2 p, ← Complex.ofReal_mul]
  rw [hval] at htot
  set E₀ := 50 * (1 + L) ^ 4 * B * D * (X * Y) with hE₀
  have hE0 : 0 ≤ E₀ := by positivity
  have hbd : ∀ s : ℤ × ℤ, ‖∑ p ∈ R, (((q p.1)⁻¹ : ℝ) : ℂ) * z p *
      (A2 (k p.1 p.2.1 p.2.2) s.1 s.2 * (W s.1 p * W' s.2 p))‖ ≤ E₀ * (wt s.1 * wt s.2) := by
    intro s
    set Q := VonNeumann.q s.1 ^ 2 * (VonNeumann.q s.2 ^ 2 * D) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ p ∈ R, ‖(((q p.1)⁻¹ : ℝ) : ℂ) * z p *
        (A2 (k p.1 p.2.1 p.2.2) s.1 s.2 * (W s.1 p * W' s.2 p))‖ ≤
        Q * ((q p.1)⁻¹ * (‖W s.1 p‖ * ‖W' s.2 p‖)) := by
      intro p _
      rw [norm_mul, norm_mul, hz1, mul_one, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (hq p.1).le)]
      have h2 := A2_four (hk p.1 p.2.1 p.2.2) s.1 s.2
      have h3 : 0 ≤ (q p.1)⁻¹ * (‖W s.1 p‖ * ‖W' s.2 p‖) :=
        mul_nonneg (inv_nonneg.2 (hq p.1).le) (by positivity)
      calc (q p.1)⁻¹ * (‖A2 (k p.1 p.2.1 p.2.2) s.1 s.2‖ * (‖W s.1 p‖ * ‖W' s.2 p‖))
          = ‖A2 (k p.1 p.2.1 p.2.2) s.1 s.2‖ * ((q p.1)⁻¹ * (‖W s.1 p‖ * ‖W' s.2 p‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 h3
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hpair s) hQ0).trans (le_of_eq ?_)
    show VonNeumann.q s.1 ^ 2 * (VonNeumann.q s.2 ^ 2 * D) *
      (50 * ((1 + L) ^ 2 * (1 + |(s.1 : ℝ)|)) * ((1 + L) ^ 2 * (1 + |(s.2 : ℝ)|)) * B *
        (X * Y)) = 50 * (1 + L) ^ 4 * B * D * (X * Y) *
          (VonNeumann.q s.1 ^ 2 * (1 + |(s.1 : ℝ)|) * (VonNeumann.q s.2 ^ 2 * (1 + |(s.2 : ℝ)|)))
    ring
  have hg : HasSum (fun s : ℤ × ℤ => E₀ * (wt s.1 * wt s.2)) (E₀ * ((∑' m, wt m) * ∑' m, wt m)) :=
    (wt_summable.hasSum.mul wt_summable.hasSum
      (wt_summable.mul_of_nonneg wt_summable wt_nonneg wt_nonneg)).mul_left E₀
  have hfin := htot.norm_le_of_bounded hg hbd
  have hnn : 0 ≤ ∑ p ∈ R, (q p.1)⁻¹ * ‖T p‖ :=
    sum_nonneg fun p _ => mul_nonneg (inv_nonneg.2 (hq p.1).le) (norm_nonneg _)
  rw [Complex.norm_real, Real.norm_of_nonneg hnn] at hfin
  rw [hflat fun n ν i => (q n)⁻¹ *
    ‖cellForm (k n ν i) (a n i) (q n) ν (fun y => F n i y) fun y => G n i y‖]
  refine hfin.trans ?_
  have hw0 : 0 ≤ ∑' m, wt m := tsum_nonneg wt_nonneg
  have hw := wt_sum
  calc E₀ * ((∑' m, wt m) * ∑' m, wt m) ≤ E₀ * ((32 * Cq) * (32 * Cq)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hw hw hw0 (hw0.trans hw)) hE0
    _ = 50 * (1 + L) ^ 4 * (32 * Cq) ^ 2 * D * B * (X * Y) := by
        rw [hE₀]
        ring

/-- **The scale sum for linear clumps**, for two fixed inputs. -/
theorem linear_scales {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → ∀ {C : ℤ → Finset ℝ} {J : ℤ → Finset κ}
      {a : ℤ → κ → ℝ}, (∀ n i j, i ≠ j →
        Disjoint (Set.Ioo (a n i) (a n i + q n)) (Set.Ioo (a n j) (a n j + q n))) →
      ∀ {D : ℝ} {k : ℤ → ℝ → κ → ℝ × ℝ → ℂ}, 0 ≤ D → (∀ n ν i, MZ c D (k n ν i)) →
      ∀ {B : ℝ}, (∀ ξ, ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤ B) →
      ∀ F G : Lp ℂ 2 (volume : Measure ℝ),
        ∑ n ∈ N, ∑ ν ∈ C n, ∑ i ∈ J n, (q n)⁻¹ *
          ‖cellForm (k n ν i) (a n i) (q n) ν (fun y => F y) fun y => G y‖ ≤
            C₁ * D * B * (‖F‖ * ‖G‖) := by
  obtain ⟨C₁, h0, h1⟩ := linear_seq (κ := κ) hc hc2
  refine ⟨C₁, h0, ?_⟩
  intro N q hq C J a hdis D k hD hk B hB F G
  have hB0 : 0 ≤ B := (sum_nonneg fun n _ => sum_nonneg fun ν _ => mw_nonneg _).trans (hB 0)
  exact h1 hq hdis hD hk hB0 (F := fun _ _ => F) (G := fun _ _ => G) (norm_nonneg _) (norm_nonneg _)
    (rowE_fixed hq hB F) (rowE_fixed hq hB G)

/-- **The scale sum with the height bins**: the bound is polynomial in the number of parameters and in
the logarithm of the height, uniformly in the number of scales, centers and intervals. -/
theorem linear_heights {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {I : Type} [Fintype I] {H : ℕ}, 1 ≤ H → ∀ (Θ : I → ℝ) {N : Finset ℤ} {q : ℤ → ℝ},
      (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) → ∀ {C : ℤ → Finset ℝ} {J : ℤ → Finset κ}
      {a : ℤ → κ → ℝ}, (∀ n i j, i ≠ j →
        Disjoint (Set.Ioo (a n i) (a n i + q n)) (Set.Ioo (a n j) (a n j + q n))) →
      (∀ n ∈ N, ∀ ν ∈ C n, ∃ b : I → ℚ, Cramer.VH H b ∧ ν = Tiny.ev Θ b) →
      (∀ n ∈ N, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → (q n)⁻¹ ≤ |x - y|) →
      ∀ {D : ℝ} {k : ℤ → ℝ → κ → ℝ × ℝ → ℂ}, 0 ≤ D → (∀ n ν i, MZ c D (k n ν i)) →
      ∀ F G : Lp ℂ 2 (volume : Measure ℝ),
        ∑ n ∈ N, ∑ ν ∈ C n, ∑ i ∈ J n, (q n)⁻¹ *
          ‖cellForm (k n ν i) (a n i) (q n) ν (fun y => F y) fun y => G y‖ ≤
            C₁ * D * (((Fintype.card I : ℝ) + 1) * (Real.logb 2 (Tiny.sepC (Option I) H) + 2)) *
              (‖F‖ * ‖G‖) := by
  obtain ⟨C₁, h0, h1⟩ := linear_scales (κ := κ) hc hc2
  refine ⟨C₁ * 80, mul_nonneg h0 (by norm_num), ?_⟩
  intro I _ H hH Θ N q hq0 hq C J a hdis hC hsep D k hD hk F G
  refine (h1 hq0 hdis hD hk (fun ξ => multiplicity hH Θ hq0 hq N C hC hsep ξ) F G).trans
    (le_of_eq ?_)
  ring

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1 (pp. 29-31): admissible sequences of inputs

The paper allows three classes of inputs `F_I`: a fixed function, projections `P_I F` of a fixed
function, and energy sequences.  What the scale sum uses is the square-function estimate for the rows,
for every finite family of separated centers.

* `Adm` — this property, with constant `X`;
* `adm_fixed` — class (1), `X = ‖F‖`;
* `adm_energy` — class (3), `∑ ‖Z_I‖² ≤ X²`;
* `CompE` — the conclusion of the compression lemma (Lemma 3.4) for the sequence: every contractive
  family of local scalar rows, applied to `Z_I`, has square sum at most `X²`;
* **`adm_comp`** — `CompE` implies `Adm`: the rows of Lemma 5.1, normalized, are such a family;
* `Adm.add` — sums;
* **`linear_heights_seq`** — the scale sum for linear clumps with admissible inputs.

That a projection sequence satisfies `CompE`, with `X` polynomial in `log D`, is Lemma 3.4; see
`comp_projection` in `Section05/Lemma5_1.lean`.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset VonNeumann SquareFunction ScaleSum SchwartzMap

noncomputable section

variable {κ : Type*}

/-- **Admissible sequences**: the square-function estimate for every family of centers. -/
def Adm (N : Finset ℤ) (q : ℤ → ℝ) (J : ℤ → Finset κ) (S : ℤ → κ → Set ℝ) (X : ℝ)
    (F : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ (C : ℤ → Finset ℝ) (B : ℝ), 0 < B → (∀ ξ, ∑ n ∈ N, ∑ ν ∈ C n, mw (q n * (ξ - ν)) ≤ B) →
    RowE N q C J S B X F

theorem adm_fixed {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) (J : ℤ → Finset κ)
    (S : ℤ → κ → Set ℝ) (F : Lp ℂ 2 (volume : Measure ℝ)) : Adm N q J S ‖F‖ fun _ _ => F := by
  intro C B _ hB
  exact rowE_fixed hq hB F

theorem adm_energy {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {J : ℤ → Finset κ}
    (S : ℤ → κ → Set ℝ) {Z : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X : ℝ}
    (hZ : ∑ n ∈ N, ∑ k ∈ J n, ‖Z n k‖ ^ 2 ≤ X ^ 2) : Adm N q J S X Z := by
  intro C B _ hB
  exact rowE_energy hq hB hZ

/-- Fewer scales. -/
theorem adm_subset {N N' : Finset ℤ} {q : ℤ → ℝ} {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {X : ℝ}
    {F : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (h : N' ⊆ N) (hF : Adm N q J S X F) :
    Adm N' q J S X F := by
  intro C B hB0 hB A hA Ω hΩ
  -- no centers at the other scales
  set C' : ℤ → Finset ℝ := fun n => if n ∈ N' then C n else ∅ with hC'
  have hsum : ∀ f : ℤ → ℝ → ℝ, ∑ n ∈ N, ∑ ν ∈ C' n, f n ν = ∑ n ∈ N', ∑ ν ∈ C n, f n ν := by
    intro f
    have h1 : ∑ n ∈ N', ∑ ν ∈ C' n, f n ν = ∑ n ∈ N, ∑ ν ∈ C' n, f n ν :=
      sum_subset h fun n _ hn => by
        show ∑ ν ∈ (if n ∈ N' then C n else ∅), f n ν = 0
        rw [if_neg hn, sum_empty]
    rw [← h1]
    refine sum_congr rfl fun n hn => ?_
    show ∑ ν ∈ (if n ∈ N' then C n else ∅), f n ν = _
    rw [if_pos hn]
  have h2 := hF C' B hB0 (fun ξ => (hsum fun n ν => mw (q n * (ξ - ν))).trans_le (hB ξ)) hA hΩ
  exact ⟨(hsum fun n ν => ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) ν fun y => F n k y‖ ^ 2).symm.trans_le
      h2.1,
    (hsum fun n ν => ∑ k ∈ J n, (q n)⁻¹ * ‖rowW (Ω n k) (-ν) fun y => F n k y‖ ^ 2).symm.trans_le
      h2.2⟩

theorem Adm.add {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {J : ℤ → Finset κ}
    {S : ℤ → κ → Set ℝ} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (hF : Adm N q J S X F) (hG : Adm N q J S Y G) :
    Adm N q J S (2 * (X + Y)) fun n k => F n k + G n k := by
  intro C B hB0 hB
  exact RowE.add hq hB0.le hX hY (hF C B hB0 hB) (hG C B hB0 hB)

/-- **The conclusion of the compression lemma** for a sequence `Z`: a finite family of scalar rows
`T n ν k`, local to `S n k` and jointly contractive on `L²`, has square sum at most `X²` on `Z`. -/
def CompE (N : Finset ℤ) (J : ℤ → Finset κ) (S : ℤ → κ → Set ℝ) (X : ℝ)
    (Z : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ (C : ℤ → Finset ℝ) (T : ℤ → ℝ → κ → (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ)),
    (∀ n ν k, ∀ g g' : Lp ℂ 2 (volume : Measure ℝ),
      (∀ᵐ y ∂(volume : Measure ℝ), y ∈ S n k → g y = g' y) → T n ν k g = T n ν k g') →
    (∀ g : Lp ℂ 2 (volume : Measure ℝ),
      ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, ‖T n ν k g‖ ^ 2 ≤ ‖g‖ ^ 2) →
    ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, ‖T n ν k (Z n k)‖ ^ 2 ≤ X ^ 2

/-- The derivative of a smooth function vanishes off the open interval outside which it vanishes. -/
theorem dd_off (Ω : 𝓢(ℝ, ℂ)) {a b : ℝ} (hab : a < b) (h : ∀ y, y ∉ Set.Ioo a b → Ω y = 0) {y : ℝ}
    (hy : y ∉ Set.Ioo a b) : dd Ω y = 0 := by
  have hcl : IsClosed {v : ℝ | dd Ω v = 0} := isClosed_eq (dd Ω).continuous continuous_const
  have hopen : ∀ U : Set ℝ, IsOpen U → (∀ v ∈ U, Ω v = 0) → U ⊆ {v : ℝ | dd Ω v = 0} := by
    intro U hU h0 v hv
    have h1 : (fun x => Ω x) =ᶠ[nhds v] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hv] with x hx
      exact h0 x hx
    show dd Ω v = 0
    rw [dd_apply]
    exact h1.deriv_eq.trans (deriv_const _ _)
  by_cases h1 : y ≤ a
  · have h2 : closure (Set.Iio a) ⊆ {v : ℝ | dd Ω v = 0} :=
      closure_minimal (hopen _ isOpen_Iio fun v hv => h v fun h3 => lt_asymm h3.1 hv) hcl
    rw [closure_Iio] at h2
    exact h2 h1
  · have h2 : closure (Set.Ioi b) ⊆ {v : ℝ | dd Ω v = 0} :=
      closure_minimal (hopen _ isOpen_Ioi fun v hv => h v fun h3 => lt_asymm h3.2 hv) hcl
    rw [closure_Ioi] at h2
    refine h2 ?_
    by_contra h3
    exact hy ⟨not_le.1 h1, not_le.1 h3⟩

/-- Rows are local. -/
theorem rowW_local (Ω : 𝓢(ℝ, ℂ)) (ν : ℝ) {a b : ℝ} (hab : a < b)
    (h : ∀ y, y ∉ Set.Ioo a b → Ω y = 0) {f g : ℝ → ℂ}
    (hfg : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Set.Ioo a b → f y = g y) : rowW Ω ν f = rowW Ω ν g := by
  unfold rowW
  refine integral_congr_ae ?_
  filter_upwards [hfg] with y hy
  by_cases hm : y ∈ Set.Ioo a b
  · rw [hy hm]
  · rw [dd_off Ω hab h hm, zero_mul, zero_mul]

/-- **Lemma 3.4 gives admissibility.** -/
theorem adm_comp {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {J : ℤ → Finset κ}
    {a : ℤ → κ → ℝ} {Z : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X : ℝ}
    (hZ : CompE N J (fun n k => Set.Ioo (a n k) (a n k + q n)) X Z) :
    Adm N q J (fun n k => Set.Ioo (a n k) (a n k + q n)) X Z := by
  intro C B hB0 hB A hA Ω hΩ
  set M := 50 * A ^ 2 * B with hM
  have hM0 : 0 < M := by positivity
  -- the normalized rows
  have key : ∀ s : ℝ → ℝ, (∀ g : Lp ℂ 2 (volume : Measure ℝ), ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n,
      (q n)⁻¹ * ‖rowW (Ω n k) (s ν) fun y => g y‖ ^ 2 ≤ M * ‖g‖ ^ 2) →
      ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n,
        (q n)⁻¹ * ‖rowW (Ω n k) (s ν) fun y => Z n k y‖ ^ 2 ≤ M * X ^ 2 := by
    intro s hs
    set T : ℤ → ℝ → κ → (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ) := fun n ν k =>
      ((Real.sqrt ((q n)⁻¹ / M) : ℝ) : ℂ) •
        innerSL ℂ ((rowVec_mem (Ω n k) (s ν)).toLp (rowVec (Ω n k) (s ν))) with hT
    have hval : ∀ n ν k, ∀ g : Lp ℂ 2 (volume : Measure ℝ), T n ν k g =
        ((Real.sqrt ((q n)⁻¹ / M) : ℝ) : ℂ) * rowW (Ω n k) (s ν) fun y => g y := by
      intro n ν k g
      rw [rowW_inner]
      rfl
    have hsq : ∀ n ν k, ∀ g : Lp ℂ 2 (volume : Measure ℝ), ‖T n ν k g‖ ^ 2 =
        M⁻¹ * ((q n)⁻¹ * ‖rowW (Ω n k) (s ν) fun y => g y‖ ^ 2) := by
      intro n ν k g
      have h0 : 0 ≤ (q n)⁻¹ / M := div_nonneg (inv_nonneg.2 (hq n).le) hM0.le
      rw [hval, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt h0, div_eq_mul_inv]
      ring
    have hflat : ∀ G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ),
        ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, ‖T n ν k (G n k)‖ ^ 2 =
          M⁻¹ * ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n,
            (q n)⁻¹ * ‖rowW (Ω n k) (s ν) fun y => G n k y‖ ^ 2 := by
      intro G
      simp only [mul_sum]
      exact sum_congr rfl fun n _ => sum_congr rfl fun ν _ => sum_congr rfl fun k _ => hsq n ν k _
    have h1 := hZ C T (fun n ν k g g' hg => by
      rw [hval, hval]
      congr 1
      exact rowW_local (Ω n k) (s ν) (lt_add_of_pos_right _ (hq n)) ((hΩ n).v0 k) hg) (fun g => by
        rw [hflat fun _ _ => g, inv_mul_le_iff₀ hM0]
        exact hs g)
    rw [hflat Z, inv_mul_le_iff₀ hM0] at h1
    exact h1
  exact ⟨key (fun ν => ν) fun g => bessel_L2 hq hA hΩ hB g,
    key (fun ν => -ν) fun g => rows_neg hq hA hΩ hB g⟩

variable [Fact ((0 : ℝ) < 16)]

/-- **The scale sum for linear clumps with admissible inputs.** -/
theorem linear_heights_seq {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {I : Type} [Fintype I] {H : ℕ}, 1 ≤ H → ∀ (Θ : I → ℝ) {N : Finset ℤ} {q : ℤ → ℝ},
      (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) → ∀ {C : ℤ → Finset ℝ} {J : ℤ → Finset κ}
      {a : ℤ → κ → ℝ}, (∀ n i j, i ≠ j →
        Disjoint (Set.Ioo (a n i) (a n i + q n)) (Set.Ioo (a n j) (a n j + q n))) →
      (∀ n ∈ N, ∀ ν ∈ C n, ∃ b : I → ℚ, Cramer.VH H b ∧ ν = Tiny.ev Θ b) →
      (∀ n ∈ N, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → (q n)⁻¹ ≤ |x - y|) →
      ∀ {D : ℝ} {k : ℤ → ℝ → κ → ℝ × ℝ → ℂ}, 0 ≤ D → (∀ n ν i, MZ c D (k n ν i)) →
      ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y →
      Adm N q J (fun n i => Set.Ioo (a n i) (a n i + q n)) X F →
      Adm N q J (fun n i => Set.Ioo (a n i) (a n i + q n)) Y G →
        ∑ n ∈ N, ∑ ν ∈ C n, ∑ i ∈ J n, (q n)⁻¹ *
          ‖cellForm (k n ν i) (a n i) (q n) ν (fun y => F n i y) fun y => G n i y‖ ≤
            C₁ * D * (((Fintype.card I : ℝ) + 1) * (Real.logb 2 (Tiny.sepC (Option I) H) + 2)) *
              (X * Y) := by
  obtain ⟨C₁, h0, h1⟩ := linear_seq (κ := κ) hc hc2
  refine ⟨C₁ * 80, mul_nonneg h0 (by norm_num), ?_⟩
  intro I _ H hH Θ N q hq0 hq C J a hdis hC hsep D k hD hk F G X Y hX hY hF hG
  have hs1 : 1 ≤ Tiny.sepC (Option I) H := by
    unfold Tiny.sepC
    exact le_add_of_nonneg_left (by positivity)
  have hlog : 0 ≤ Real.logb 2 (Tiny.sepC (Option I) H) := Real.logb_nonneg (by norm_num) hs1
  have hB0 : 0 < 80 * (((Fintype.card I : ℝ) + 1) *
      (Real.logb 2 (Tiny.sepC (Option I) H) + 2)) := by positivity
  have hB := fun ξ => multiplicity hH Θ hq0 hq N C hC hsep ξ
  refine (h1 hq0 hdis hD hk hB0.le hX hY (hF C _ hB0 hB) (hG C _ hB0 hB)).trans (le_of_eq ?_)
  ring

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1 (p. 31): the kernel in the coordinates `(y_i, y_j)`

"Make the fixed change of coordinates `(x,t) ↦ (y_a, y_b)`.  In these coordinates `w_I` has zero
integral in either variable while the other is fixed."

* `dirs` — iterated directional derivatives; `dirs_comp` — under an affine change of variables;
  `dirs_vec` — arbitrary directions from the coordinate directions;
* `SK` — the kernels of Section 2 on `[a, a+r)`: smooth, supported with margin `c r`, with the four
  one-point marginals zero, and `r^n |∂^n w| ≤ D` for `n ≤ 8`, in any order of differentiation;
* `ck` — the kernel at `y_i = a + r u`, `y_j = a + r v`;
* **`ck_MZ`** — it belongs to the class `MZ`, with constant `8^8 D`.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory VonNeumann Set

noncomputable section

/-- Iterated directional derivatives; the head of the list is taken last. -/
def dirs : List (ℝ × ℝ) → (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ
  | [], F => F
  | v :: l, F => dir v (dirs l F)

/-- Smooth functions on the plane. -/
def Sm (F : ℝ × ℝ → ℂ) : Prop := ∀ n : ℕ, ContDiff ℝ n F

theorem Sm.dir {F : ℝ × ℝ → ℂ} (h : Sm F) (v : ℝ × ℝ) : Sm (VonNeumann.dir v F) := fun n =>
  dir_smooth (k := n) (h (n + 1)) v

theorem Sm.dirs {F : ℝ × ℝ → ℂ} (h : Sm F) : ∀ l, Sm (MeanZero.dirs l F)
  | [] => h
  | v :: l => (Sm.dirs h l).dir v

theorem Sm.diff {F : ℝ × ℝ → ℂ} (h : Sm F) : Differentiable ℝ F :=
  (h 1).differentiable (by norm_num)

theorem dirs_append (l m : List (ℝ × ℝ)) (F : ℝ × ℝ → ℂ) : dirs (l ++ m) F = dirs l (dirs m F) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    show dir v (dirs (l ++ m) F) = dir v (dirs l (dirs m F))
    rw [ih]

/-! ### Linearity in the direction and in the function -/

theorem dir_vec {F : ℝ × ℝ → ℂ} (v : ℝ × ℝ) :
    dir v F = fun p => (v.1 : ℂ) * dir (1, 0) F p + (v.2 : ℂ) * dir (0, 1) F p := by
  funext p
  show fderiv ℝ F p v = (v.1 : ℂ) * fderiv ℝ F p (1, 0) + (v.2 : ℂ) * fderiv ℝ F p (0, 1)
  have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext
    · show v.1 = v.1 * 1 + v.2 * 0
      ring
    · show v.2 = v.1 * 0 + v.2 * 1
      ring
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem dir_lin {F G : ℝ × ℝ → ℂ} (hF : Sm F) (hG : Sm G) (s t : ℂ) (v : ℝ × ℝ) :
    dir v (fun p => s * F p + t * G p) = fun p => s * dir v F p + t * dir v G p := by
  funext p
  have h1 : HasFDerivAt (fun p => s * F p + t * G p) (s • fderiv ℝ F p + t • fderiv ℝ G p) p :=
    ((hF.diff p).hasFDerivAt.const_mul s).add ((hG.diff p).hasFDerivAt.const_mul t)
  show fderiv ℝ (fun p => s * F p + t * G p) p v = _
  rw [h1.fderiv]
  rfl

theorem Sm.lin {F G : ℝ × ℝ → ℂ} (hF : Sm F) (hG : Sm G) (s t : ℂ) :
    Sm fun p => s * F p + t * G p := fun n =>
  (contDiff_const.mul (hF n)).add (contDiff_const.mul (hG n))

theorem dirs_lin {F G : ℝ × ℝ → ℂ} (hF : Sm F) (hG : Sm G) (s t : ℂ) : ∀ l : List (ℝ × ℝ),
    dirs l (fun p => s * F p + t * G p) = fun p => s * dirs l F p + t * dirs l G p
  | [] => rfl
  | v :: l => by
      show dir v (dirs l fun p => s * F p + t * G p) = _
      rw [dirs_lin hF hG s t l]
      exact dir_lin (hF.dirs l) (hG.dirs l) s t v

/-- The two coordinate directions. -/
def Basic (l : List (ℝ × ℝ)) : Prop := ∀ v ∈ l, v = (1, 0) ∨ v = (0, 1)

/-- **Arbitrary directions.**  If the derivatives of order `n ≤ N` in coordinate directions are at most
`D r^{-n}`, those in directions with entries at most `4r` are at most `8^n D`. -/
theorem dirs_vec {H : ℝ × ℝ → ℂ} (hH : Sm H) {N : ℕ} {D r : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hb : ∀ l, Basic l → l.length ≤ N → ∀ p, ‖dirs l H p‖ ≤ D * r⁻¹ ^ l.length) :
    ∀ l : List (ℝ × ℝ), (∀ v ∈ l, |v.1| ≤ 4 * r ∧ |v.2| ≤ 4 * r) → ∀ m, Basic m →
      m.length + l.length ≤ N → ∀ p, ‖dirs (m ++ l) H p‖ ≤ D * 8 ^ l.length * r⁻¹ ^ m.length
  | [], _, m, hm, hN, p => by
      rw [List.append_nil, List.length_nil, pow_zero, mul_one]
      exact hb m hm (by simpa using hN) p
  | v :: l, hl, m, hm, hN, p => by
      have hv := hl v List.mem_cons_self
      have hl' : ∀ v ∈ l, |v.1| ≤ 4 * r ∧ |v.2| ≤ 4 * r := fun u hu => hl u (List.mem_cons_of_mem v hu)
      have hS := hH.dirs l
      -- split the direction `v`
      have e : dirs (m ++ v :: l) H = fun p => (v.1 : ℂ) * dirs (m ++ [((1 : ℝ), (0 : ℝ))] ++ l) H p +
          (v.2 : ℂ) * dirs (m ++ [((0 : ℝ), (1 : ℝ))] ++ l) H p := by
        rw [dirs_append]
        show dirs m (dir v (dirs l H)) = _
        rw [dir_vec v, dirs_lin (hS.dir (1, 0)) (hS.dir (0, 1)) _ _ m]
        funext p
        simp only [List.append_assoc, dirs_append]
        rfl
      have hlen : (v :: l).length = l.length + 1 := rfl
      rw [hlen] at hN ⊢
      have hb1 : ∀ w : ℝ × ℝ, (w = (1, 0) ∨ w = (0, 1)) →
          ‖dirs (m ++ [w] ++ l) H p‖ ≤ D * 8 ^ l.length * r⁻¹ ^ (m.length + 1) := by
        intro w hw
        have hm' : Basic (m ++ [w]) := by
          intro u hu
          rcases List.mem_append.1 hu with h | h
          · exact hm u h
          · rw [List.mem_singleton.1 h]
            exact hw
        have hlm : (m ++ [w]).length = m.length + 1 := by simp
        have h := dirs_vec hH hr hD hb l hl' (m ++ [w]) hm' (by rw [hlm]; omega) p
        rwa [hlm] at h
      set X := D * 8 ^ l.length * r⁻¹ ^ (m.length + 1) with hX
      have hX0 : 0 ≤ X := (norm_nonneg _).trans (hb1 (1, 0) (Or.inl rfl))
      rw [e]
      show ‖(v.1 : ℂ) * dirs (m ++ [((1 : ℝ), (0 : ℝ))] ++ l) H p +
        (v.2 : ℂ) * dirs (m ++ [((0 : ℝ), (1 : ℝ))] ++ l) H p‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h4 : 0 ≤ 4 * r := by linarith
      have c1 := mul_le_mul hv.1 (hb1 (1, 0) (Or.inl rfl)) (norm_nonneg _) h4
      have c2 := mul_le_mul hv.2 (hb1 (0, 1) (Or.inr rfl)) (norm_nonneg _) h4
      have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      have e2 : 4 * r * X + 4 * r * X = D * 8 ^ (l.length + 1) * r⁻¹ ^ m.length := by
        calc 4 * r * X + 4 * r * X = 8 * D * 8 ^ l.length * r⁻¹ ^ m.length * (r * r⁻¹) := by
              rw [hX, pow_succ]
              ring
          _ = D * 8 ^ (l.length + 1) * r⁻¹ ^ m.length := by
              rw [hrr, pow_succ]
              ring
      linarith

/-! ### Affine changes of variables -/

/-- `p ↦ p₀ + A p`. -/
def affL (p₀ : ℝ × ℝ) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ := p₀ + A p

theorem dir_comp {H : ℝ × ℝ → ℂ} (hH : Sm H) (p₀ : ℝ × ℝ) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (v : ℝ × ℝ) :
    dir v (fun p => H (affL p₀ A p)) = fun p => dir (A v) H (affL p₀ A p) := by
  funext p
  have h1 : HasFDerivAt (affL p₀ A) A p := (A.hasFDerivAt (x := p)).const_add p₀
  have h2 := ((hH.diff (affL p₀ A p)).hasFDerivAt).comp p h1
  show fderiv ℝ (fun p => H (affL p₀ A p)) p v = fderiv ℝ H (affL p₀ A p) (A v)
  have h3 : fderiv ℝ (fun p => H (affL p₀ A p)) p = (fderiv ℝ H (affL p₀ A p)).comp A := h2.fderiv
  rw [h3]
  rfl

theorem dirs_comp {H : ℝ × ℝ → ℂ} (hH : Sm H) (p₀ : ℝ × ℝ) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    ∀ l : List (ℝ × ℝ), dirs l (fun p => H (affL p₀ A p)) = fun p => dirs (l.map A) H (affL p₀ A p)
  | [] => rfl
  | v :: l => by
      show dir v (dirs l fun p => H (affL p₀ A p)) = _
      rw [dirs_comp hH p₀ A l]
      exact dir_comp (hH.dirs (l.map A)) p₀ A v

theorem Sm.comp_aff {H : ℝ × ℝ → ℂ} (hH : Sm H) (p₀ : ℝ × ℝ) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    Sm fun p => H (affL p₀ A p) := fun n =>
  (hH n).comp (contDiff_const.add A.contDiff)

/-! ### The kernels of Section 2 -/

/-- Kernels on `[a, a + r)` with margin `c` and constant `D`: the three conditions of Section 2, with
derivatives up to order eight in any order of differentiation. -/
structure SK (a r c D : ℝ) (w : ℝ → ℝ → ℂ) : Prop where
  smooth : Sm fun p : ℝ × ℝ => w p.1 p.2
  supp : ∀ x t, w x t ≠ 0 → ∀ j : Fin 4,
    a + c * r ≤ x + ((j : ℕ) : ℝ) * t ∧ x + ((j : ℕ) : ℝ) * t ≤ a + r - c * r
  marg : ∀ (u : ℝ) (j : Fin 4), ∫ t, w (u - ((j : ℕ) : ℝ) * t) t = 0
  bd : ∀ l, Basic l → l.length ≤ 8 → ∀ p,
    ‖dirs l (fun p : ℝ × ℝ => w p.1 p.2) p‖ ≤ D * r⁻¹ ^ l.length

/-- `j - i` as a real number. -/
def gap (i j : Fin 4) : ℝ := ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)

theorem gap_abs {i j : Fin 4} (h : i ≠ j) : 1 ≤ |gap i j| := by
  have h0 : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≠ 0 := sub_ne_zero.2 fun h' =>
    h (Fin.ext (by exact_mod_cast h'.symm))
  have h1 : (1 : ℤ) ≤ |((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)| := Int.one_le_abs h0
  unfold gap
  exact_mod_cast h1

theorem gap_ne {i j : Fin 4} (h : i ≠ j) : gap i j ≠ 0 := fun h0 => by
  have h1 := gap_abs h
  rw [h0, abs_zero] at h1
  linarith

/-- The step `t` from the normalized values `u` at slot `i` and `v` at slot `j`. -/
def tt (r : ℝ) (i j : Fin 4) (u v : ℝ) : ℝ := r / gap i j * (v - u)

/-- The kernel at `y_i = a + r u`, `y_j = a + r v`. -/
def ck (a r : ℝ) (i j : Fin 4) (w : ℝ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  w (a + r * p.1 - ((i : ℕ) : ℝ) * tt r i j p.1 p.2) (tt r i j p.1 p.2)

section Coord

variable {a r c D : ℝ} {w : ℝ → ℝ → ℂ} {i j : Fin 4}

theorem slot_i (u v : ℝ) :
    a + r * u - ((i : ℕ) : ℝ) * tt r i j u v + ((i : ℕ) : ℝ) * tt r i j u v = a + r * u := by ring

theorem slot_j (h : i ≠ j) (u v : ℝ) :
    a + r * u - ((i : ℕ) : ℝ) * tt r i j u v + ((j : ℕ) : ℝ) * tt r i j u v = a + r * v := by
  have h0 := gap_ne h
  have e : gap i j * tt r i j u v = r * (v - u) := by
    unfold tt
    rw [← mul_assoc, mul_div_cancel₀ _ h0]
  calc _ = a + r * u + gap i j * tt r i j u v := by
        unfold gap
        ring
    _ = a + r * v := by
        rw [e]
        ring

/-- The linear part of the change of variables. -/
def chL (r : ℝ) (i j : Fin 4) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (r • ContinuousLinearMap.fst ℝ ℝ ℝ - (((i : ℕ) : ℝ) * (r / gap i j)) •
    (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      ((r / gap i j) • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem chL_apply (p : ℝ × ℝ) : chL r i j p =
    (r * p.1 - ((i : ℕ) : ℝ) * (r / gap i j) * (p.2 - p.1), r / gap i j * (p.2 - p.1)) := rfl

theorem ck_eq : ck a r i j w =
    fun p => (fun p : ℝ × ℝ => w p.1 p.2) (affL (a, 0) (chL r i j) p) := by
  funext p
  show w _ _ = w ((a, (0 : ℝ)) + chL r i j p).1 ((a, (0 : ℝ)) + chL r i j p).2
  rw [chL_apply]
  show w _ _ = w (a + (r * p.1 - ((i : ℕ) : ℝ) * (r / gap i j) * (p.2 - p.1)))
    (0 + r / gap i j * (p.2 - p.1))
  unfold tt
  congr 1
  · ring
  · ring

/-- The images of the coordinate directions have entries at most `4r`. -/
theorem chL_size (hr : 0 < r) (h : i ≠ j) {v : ℝ × ℝ} (hv : v = (1, 0) ∨ v = (0, 1)) :
    |(chL r i j v).1| ≤ 4 * r ∧ |(chL r i j v).2| ≤ 4 * r := by
  have hg := gap_abs h
  have hg0 : 0 < |gap i j| := by linarith
  have h1 : |r / gap i j| ≤ r := by
    rw [abs_div, abs_of_pos hr]
    exact div_le_self hr.le hg
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hi3 : ((i : ℕ) : ℝ) ≤ 3 := by
    have := i.isLt
    exact_mod_cast (by omega : (i : ℕ) ≤ 3)
  have h2 : |((i : ℕ) : ℝ) * (r / gap i j)| ≤ 3 * r := by
    rw [abs_mul, abs_of_nonneg hi0]
    exact mul_le_mul hi3 h1 (abs_nonneg _) (by norm_num)
  have b1 := abs_le.1 h1
  have b2 := abs_le.1 h2
  rcases hv with rfl | rfl
  · rw [chL_apply]
    constructor
    · show |r * 1 - ((i : ℕ) : ℝ) * (r / gap i j) * (0 - 1)| ≤ 4 * r
      rw [abs_le]
      constructor <;> linarith [b2.1, b2.2]
    · show |r / gap i j * (0 - 1)| ≤ 4 * r
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2]
  · rw [chL_apply]
    constructor
    · show |r * 0 - ((i : ℕ) : ℝ) * (r / gap i j) * (1 - 0)| ≤ 4 * r
      rw [abs_le]
      constructor <;> linarith [b2.1, b2.2]
    · show |r / gap i j * (1 - 0)| ≤ 4 * r
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2]

theorem SK.D_nonneg (hw : SK a r c D w) : 0 ≤ D := by
  have h := (norm_nonneg _).trans (hw.bd [] (fun _ h => absurd h List.not_mem_nil) (by simp) 0)
  rwa [List.length_nil, pow_zero, mul_one] at h

/-- Derivatives of the kernel in the new coordinates. -/
theorem ck_bd (hr : 0 < r) (h : i ≠ j) (hw : SK a r c D w) {l : List (ℝ × ℝ)} (hl : Basic l)
    (hlen : l.length ≤ 8) (p : ℝ × ℝ) : ‖dirs l (ck a r i j w) p‖ ≤ 8 ^ 8 * D := by
  have hD := hw.D_nonneg
  rw [ck_eq, dirs_comp hw.smooth (a, 0) (chL r i j) l]
  have h1 := dirs_vec hw.smooth hr hD hw.bd (l.map (chL r i j)) (fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact chL_size hr h (hl u hu)) [] (fun _ h => absurd h List.not_mem_nil)
    (by rw [List.length_nil, List.length_map, zero_add]; exact hlen) (affL (a, 0) (chL r i j) p)
  rw [List.nil_append, List.length_nil, pow_zero, mul_one, List.length_map] at h1
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlen) hD

theorem ck_supp (hr : 0 < r) (h : i ≠ j) (hw : SK a r c D w) (p : ℝ × ℝ) (hp : ck a r i j w p ≠ 0) :
    p.1 ∈ Icc c (1 - c) ∧ p.2 ∈ Icc c (1 - c) := by
  have h1 := hw.supp _ _ hp i
  have h2 := hw.supp _ _ hp j
  rw [slot_i] at h1
  rw [slot_j h] at h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_of_mul_le_mul_left (by linarith [h1.1] : r * c ≤ r * p.1) hr
  · exact le_of_mul_le_mul_left (by linarith [h1.2] : r * p.1 ≤ r * (1 - c)) hr
  · exact le_of_mul_le_mul_left (by linarith [h2.1] : r * c ≤ r * p.2) hr
  · exact le_of_mul_le_mul_left (by linarith [h2.2] : r * p.2 ≤ r * (1 - c)) hr

/-- An affine substitution on the line. -/
theorem int_affine (g : ℝ → ℂ) {s : ℝ} (hs : s ≠ 0) (b : ℝ) (h0 : ∫ t, g t = 0) :
    ∫ u, g (s * u + b) = 0 := by
  have h1 := Measure.integral_comp_mul_left (fun t => g (t + b)) s
  have h2 := integral_add_right_eq_self (μ := (volume : Measure ℝ)) g b
  rw [h1, h2, h0, smul_zero]

/-- **The kernel in the coordinates `(y_i, y_j)`.** -/
theorem ck_MZ (hr : 0 < r) (hc : 0 ≤ c) (h : i ≠ j) (hw : SK a r c D w) :
    MZ c (8 ^ 8 * D) (ck a r i j w) := by
  have hsm : Sm (ck a r i j w) := by
    rw [ck_eq]
    exact hw.smooth.comp_aff (a, 0) (chL r i j)
  have hsupp := ck_supp (c := c) (D := D) hr h hw
  have hb : ∀ l : List (ℝ × ℝ), Basic l → l.length ≤ 8 → ∀ p,
      ‖dirs l (ck a r i j w) p‖ ≤ 8 ^ 8 * D := fun l h1 h2 p => ck_bd hr h hw h1 h2 p
  have hg := gap_ne h
  have hs : r / gap i j ≠ 0 := div_ne_zero hr.ne' hg
  have bx : ((1 : ℝ), (0 : ℝ)) = (1, 0) ∨ ((1 : ℝ), (0 : ℝ)) = (0, 1) := Or.inl rfl
  have bt : ((0 : ℝ), (1 : ℝ)) = (1, 0) ∨ ((0 : ℝ), (1 : ℝ)) = (0, 1) := Or.inr rfl
  have bnil : Basic [] := fun _ h => absurd h List.not_mem_nil
  have bcons : ∀ {v : ℝ × ℝ} {l : List (ℝ × ℝ)}, (v = (1, 0) ∨ v = (0, 1)) → Basic l → Basic (v :: l) := by
    intro v l hv hl u hu
    rcases List.mem_cons.1 hu with rfl | h1
    · exact hv
    · exact hl u h1
  refine
    { good := ⟨hsm 8, ?_⟩
      supp := hsupp
      b00 := hb [] bnil (by simp)
      b10 := hb [(1, 0), (1, 0)] (bcons bx (bcons bx bnil)) (by simp)
      b01 := hb [(0, 1), (0, 1)] (bcons bt (bcons bt bnil)) (by simp)
      b11 := hb [(0, 1), (0, 1), (1, 0), (1, 0)]
        (bcons bt (bcons bt (bcons bx (bcons bx bnil)))) (by simp)
      b20 := hb [(1, 0), (1, 0), (1, 0), (1, 0)]
        (bcons bx (bcons bx (bcons bx (bcons bx bnil)))) (by simp)
      b02 := hb [(0, 1), (0, 1), (0, 1), (0, 1)]
        (bcons bt (bcons bt (bcons bt (bcons bt bnil)))) (by simp)
      b22 := hb [(0, 1), (0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0), (1, 0)]
        (bcons bt (bcons bt (bcons bt (bcons bt (bcons bx (bcons bx (bcons bx (bcons bx bnil))))))))
        (by simp)
      mx := fun v => ?_
      mt := fun u => ?_ }
  · -- the support is in `[-1,1]²`
    refine closure_minimal (fun p hp => ?_) (isClosed_Icc.prod isClosed_Icc)
    obtain ⟨h1, h2⟩ := hsupp p hp
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  · -- `y_j` fixed
    have h1 := int_affine (fun t => w (a + r * v - ((j : ℕ) : ℝ) * t) t) (neg_ne_zero.2 hs)
      (r / gap i j * v) (hw.marg (a + r * v) j)
    refine Eq.trans ?_ h1
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have e1 : -(r / gap i j) * u + r / gap i j * v = tt r i j u v := by
      unfold tt
      ring
    have e2 := slot_j (a := a) (r := r) h u v
    show w (a + r * u - ((i : ℕ) : ℝ) * tt r i j u v) (tt r i j u v) =
      w (a + r * v - ((j : ℕ) : ℝ) * (-(r / gap i j) * u + r / gap i j * v))
        (-(r / gap i j) * u + r / gap i j * v)
    rw [e1]
    congr 1
    linarith
  · -- `y_i` fixed
    have h1 := int_affine (fun t => w (a + r * u - ((i : ℕ) : ℝ) * t) t) hs (-(r / gap i j * u))
      (hw.marg (a + r * u) i)
    refine Eq.trans ?_ h1
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have e1 : r / gap i j * v + -(r / gap i j * u) = tt r i j u v := by
      unfold tt
      ring
    show w (a + r * u - ((i : ℕ) : ℝ) * tt r i j u v) (tt r i j u v) =
      w (a + r * u - ((i : ℕ) : ℝ) * (r / gap i j * v + -(r / gap i j * u)))
        (r / gap i j * v + -(r / gap i j * u))
    rw [e1]

end Coord

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1: from the project's kernels and forms to the two-coordinate form

* `dir_comm`, `dirs_sort` — the order of differentiation does not matter;
* `dirs_partial` — iterated coordinate derivatives are the mixed partials `kernelPartial`;
* **`SK_of_admissible`** — a kernel satisfying the three conditions of Section 2 (`AdmissibleKernel`) is in the
  class `SK`, with constant `D₈ = (10 C₀)^{10 C₀}`;
* `change_vars` — `∬ w(x,t) f(x+it) g(x+jt) dx dt = |j-i|⁻¹ ∬ k(y_i,y_j) f(y_i) g(y_j) dy_i dy_j`;
* **`form_cell`** — a form `H_I` with inputs `f, g` in slots `i ≠ j`, the constant one in the others, and
  the extra factor `e(νt)`, in terms of `cellForm` with center `-ν/(j-i)`;
* **`scale_sum_seq`**, `scale_sum_forms` — the absolute scale sum `∑ |I| |H_I|` for linear clumps, for
  these forms, with admissible sequences of inputs and with two fixed inputs.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory VonNeumann Set SquareFunction

noncomputable section

/-! ### Order of differentiation -/

theorem dir_comm {F : ℝ × ℝ → ℂ} (hF : Sm F) (u v : ℝ × ℝ) : dir v (dir u F) = dir u (dir v F) := by
  funext p
  have hd : ∀ y, HasFDerivAt F (fderiv ℝ F y) y := fun y => (hF.diff y).hasFDerivAt
  have h2 : ContDiff ℝ (1 : ℕ) (fderiv ℝ F) := (hF 2).fderiv_right (by norm_num)
  have hx : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
    (h2.differentiable (by norm_num) p).hasFDerivAt
  have hs := second_derivative_symmetric hd hx
  have key : ∀ a b : ℝ × ℝ, dir b (dir a F) p = fderiv ℝ (fderiv ℝ F) p b a := by
    intro a b
    have h := hx.clm_apply (hasFDerivAt_const a p)
    show fderiv ℝ (fun y => fderiv ℝ F y a) p b = _
    rw [h.fderiv]
    show fderiv ℝ F p ((0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) b) + fderiv ℝ (fderiv ℝ F) p b a = _
    rw [ContinuousLinearMap.zero_apply, map_zero, zero_add]
  rw [key, key]
  exact hs v u

/-- Moving a derivative past `b` derivatives in the direction `t`. -/
theorem dirs_move {F : ℝ × ℝ → ℂ} (hF : Sm F) (u v : ℝ × ℝ) : ∀ b : ℕ,
    dir u (dirs (List.replicate b v) F) = dirs (List.replicate b v) (dir u F)
  | 0 => rfl
  | b + 1 => by
      show dir u (dir v (dirs (List.replicate b v) F)) = dir v (dirs (List.replicate b v) (dir u F))
      rw [dir_comm (hF.dirs _) v u, dirs_move hF u v b]

/-- **Sorting**: first all derivatives in `x`, then all in `t`. -/
theorem dirs_sort {F : ℝ × ℝ → ℂ} (hF : Sm F) : ∀ l, Basic l → ∃ a b : ℕ, a + b = l.length ∧
    dirs l F = dirs (List.replicate b (0, 1)) (dirs (List.replicate a (1, 0)) F)
  | [], _ => ⟨0, 0, rfl, rfl⟩
  | v :: l, h => by
      obtain ⟨a, b, h1, h2⟩ := dirs_sort hF l fun u hu => h u (List.mem_cons_of_mem v hu)
      rcases h v List.mem_cons_self with rfl | rfl
      · refine ⟨a + 1, b, by rw [List.length_cons, ← h1]; omega, ?_⟩
        show dir (1, 0) (dirs l F) = dirs (List.replicate b (0, 1))
          (dir (1, 0) (dirs (List.replicate a (1, 0)) F))
        rw [h2, dirs_move (hF.dirs _)]
      · refine ⟨a, b + 1, by rw [List.length_cons, ← h1]; omega, ?_⟩
        show dir (0, 1) (dirs l F) = dir (0, 1) (dirs (List.replicate b (0, 1))
          (dirs (List.replicate a (1, 0)) F))
        rw [h2]

theorem dirs_x {F : ℝ × ℝ → ℂ} (hF : Sm F) (t : ℝ) : ∀ a : ℕ,
    (fun x => dirs (List.replicate a (1, 0)) F (x, t)) = iteratedDeriv a fun x => F (x, t)
  | 0 => iteratedDeriv_zero.symm
  | a + 1 => by
      rw [iteratedDeriv_succ, ← dirs_x hF t a]
      funext x
      exact (deriv_x (hF.dirs (List.replicate a (1, 0))).diff x t).deriv.symm

theorem dirs_t {F : ℝ × ℝ → ℂ} (hF : Sm F) (x : ℝ) : ∀ b : ℕ,
    (fun t => dirs (List.replicate b (0, 1)) F (x, t)) = iteratedDeriv b fun t => F (x, t)
  | 0 => iteratedDeriv_zero.symm
  | b + 1 => by
      rw [iteratedDeriv_succ, ← dirs_t hF x b]
      funext t
      exact (deriv_t (hF.dirs (List.replicate b (0, 1))).diff x t).deriv.symm

theorem dirs_partial {w : ℝ → ℝ → ℂ} (hw : Sm fun p : ℝ × ℝ => w p.1 p.2) (a b : ℕ) (x t : ℝ) :
    dirs (List.replicate b (0, 1)) (dirs (List.replicate a (1, 0)) fun p : ℝ × ℝ => w p.1 p.2) (x, t) =
      kernelPartial a b w x t := by
  refine (congrFun (dirs_t (hw.dirs (List.replicate a (1, 0))) x b) t).trans ?_
  unfold kernelPartial
  congr 1
  funext s
  exact congrFun (dirs_x hw s a) x

/-- The bound for derivatives of order at most eight. -/
def D8 (C0 : ℝ) : ℝ := (C0 * 10) ^ (C0 * 10)

theorem D8_mono {C0 s : ℝ} (hC : 1 ≤ C0) (h2 : 2 ≤ s) (h10 : s ≤ 10) :
    (C0 * s) ^ (C0 * s) ≤ D8 C0 := by
  have h1 : 1 ≤ C0 * s := by nlinarith
  have hle : C0 * s ≤ C0 * 10 := mul_le_mul_of_nonneg_left h10 (by linarith)
  exact (Real.rpow_le_rpow (by linarith) hle (by linarith)).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hle)

/-- **The kernels of the final reduction are in the class `SK`.** -/
theorem SK_of_admissible {L : GridLattice} {I : GridCell} {c0 C0 : ℝ} (hC : 1 ≤ C0) {w : ℝ → ℝ → ℂ}
    (h : AdmissibleKernel L I c0 C0 w) : SK (cellLeft L I) (L.scale I.1) c0 (D8 C0) w := by
  obtain ⟨hs, hsupp, hmarg, hder⟩ := h
  have hr0 : 0 < L.scale I.1 := L.scale_pos I.1
  refine ⟨hs, fun x t hne j => hsupp x t hne j, fun u j => (hmarg u j).2, fun l hl hlen p => ?_⟩
  obtain ⟨a, b, hab, e⟩ := dirs_sort (F := fun p : ℝ × ℝ => w p.1 p.2) hs l hl
  obtain ⟨x, t⟩ := p
  rw [e, dirs_partial hs a b x t, ← hab]
  refine (hder a b x t).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.2 hr0.le) _)
  have hcast : (a : ℝ) + (b : ℝ) ≤ 8 := by
    have h1 : a + b ≤ 8 := hab.trans_le hlen
    exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by positivity
  exact D8_mono hC (by linarith) (by linarith)

/-! ### The change of variables -/

section Change

variable {a r c D : ℝ} {w : ℝ → ℝ → ℂ} {i j : Fin 4}

/-- The integrand in the coordinates `(y, y') = (y_i, y_j)`. -/
def Kf (a r : ℝ) (i j : Fin 4) (w : ℝ → ℝ → ℂ) (f g : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ck a r i j w ((p.1 - a) / r, (p.2 - a) / r) * f p.1 * g p.2

/-- On the line `y' = y + (j-i)t`. -/
theorem ck_line (hr : 0 < r) (h : i ≠ j) (y t : ℝ) :
    ck a r i j w ((y - a) / r, (y + gap i j * t - a) / r) = w (y - ((i : ℕ) : ℝ) * t) t := by
  have hg := gap_ne h
  have hr0 := hr.ne'
  have e1 : tt r i j ((y - a) / r) ((y + gap i j * t - a) / r) = t := by
    unfold tt
    have e2 : (y + gap i j * t - a) / r - (y - a) / r = gap i j * t / r := by ring
    rw [e2, div_mul_div_comm, mul_comm r, mul_div_mul_right _ _ hr0, mul_div_cancel_left₀ _ hg]
  have e3 : a + r * ((y - a) / r) = y := by
    rw [mul_div_cancel₀ _ hr0]
    ring
  show w (a + r * ((y - a) / r) - ((i : ℕ) : ℝ) * tt r i j ((y - a) / r) ((y + gap i j * t - a) / r))
    (tt r i j ((y - a) / r) ((y + gap i j * t - a) / r)) = _
  rw [e1, e3]

theorem ck_cont (hw : SK a r c D w) : Continuous (ck a r i j w) := by
  rw [ck_eq]
  exact ((hw.smooth.comp_aff (a, 0) (chL r i j)) 0).continuous

/-- Integrability in the coordinates `(y_i, y_j)`. -/
theorem Kf_int (hr : 0 < r) (hc : 0 < c) (h : i ≠ j) (hw : SK a r c D w) {f g : ℝ → ℂ}
    (mf : Measurable f) (mg : Measurable g) (hf : IntegrableOn f (Ioo a (a + r)))
    (hg : IntegrableOn g (Ioo a (a + r))) :
    Integrable (Kf a r i j w f g) ((volume : Measure ℝ).prod volume) := by
  set S := Ioo a (a + r) with hS
  have hD := hw.D_nonneg
  have f1 : Integrable (S.indicator f) := (integrable_indicator_iff measurableSet_Ioo).2 hf
  have g1 : Integrable (S.indicator g) := (integrable_indicator_iff measurableSet_Ioo).2 hg
  have hdom := (f1.norm.mul_prod g1.norm).const_mul (8 ^ 8 * D)
  have hcm : Continuous fun p : ℝ × ℝ => ck a r i j w ((p.1 - a) / r, (p.2 - a) / r) :=
    (ck_cont hw).comp (((continuous_fst.sub continuous_const).div_const r).prodMk
      ((continuous_snd.sub continuous_const).div_const r))
  have hm : Measurable (Kf a r i j w f g) :=
    (hcm.measurable.mul (mf.comp measurable_fst)).mul (mg.comp measurable_snd)
  have hin : ∀ y : ℝ, (y - a) / r ∈ Icc c (1 - c) → y ∈ S := by
    intro y hy
    have h1 := hy.1
    have h2 := hy.2
    rw [le_div_iff₀ hr] at h1
    rw [div_le_iff₀ hr] at h2
    have h3 := mul_pos hc hr
    exact ⟨by linarith, by linarith⟩
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  show ‖ck a r i j w ((p.1 - a) / r, (p.2 - a) / r) * f p.1 * g p.2‖ ≤
    8 ^ 8 * D * (‖S.indicator f p.1‖ * ‖S.indicator g p.2‖)
  by_cases h0 : ck a r i j w ((p.1 - a) / r, (p.2 - a) / r) = 0
  · rw [h0, zero_mul, zero_mul, norm_zero]
    positivity
  · obtain ⟨h1, h2⟩ := ck_supp hr h hw _ h0
    rw [indicator_of_mem (hin _ h1), indicator_of_mem (hin _ h2), norm_mul, norm_mul,
      mul_assoc ‖ck a r i j w ((p.1 - a) / r, (p.2 - a) / r)‖]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact ck_bd hr h hw (l := []) (fun _ h => absurd h List.not_mem_nil) (by simp) _

/-- An affine substitution, for the Bochner integral. -/
theorem int_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ℝ → E) {s : ℝ}
    (y : ℝ) : ∫ t, φ (y + s * t) = |s⁻¹| • ∫ x, φ x := by
  rw [Measure.integral_comp_mul_left (fun t => φ (y + t)) s]
  congr 1
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ)) φ y
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun t => by
    show φ (y + t) = φ (t + y)
    rw [add_comm])

theorem integrable_sub {φ : ℝ → ℂ} (h : Integrable φ) {s : ℝ} (hs : s ≠ 0) (y : ℝ) :
    Integrable fun t => φ (y + s * t) := by
  have h1 : Integrable fun t => φ (t + y) := h.comp_add_right y
  have h2 : Integrable fun t => φ (y + t) := h1.congr (ae_of_all _ fun t => by
    show φ (t + y) = φ (y + t)
    rw [add_comm])
  exact (integrable_comp_mul_left_iff (fun t => φ (y + t)) hs).2 h2

/-- **The change of variables.** -/
theorem change_vars (hr : 0 < r) (hc : 0 < c) (h : i ≠ j) (hw : SK a r c D w) {f g : ℝ → ℂ}
    (mf : Measurable f) (mg : Measurable g) (hf : IntegrableOn f (Ioo a (a + r)))
    (hg : IntegrableOn g (Ioo a (a + r))) :
    ∫ x, ∫ t, w x t * (f (x + ((i : ℕ) : ℝ) * t) * g (x + ((j : ℕ) : ℝ) * t)) =
      ((|(gap i j)⁻¹| : ℝ) : ℂ) *
        ∫ y', (∫ y, ck a r i j w ((y - a) / r, (y' - a) / r) * f y) * g y' := by
  have hg0 := gap_ne h
  have hK := Kf_int hr hc h hw mf mg hf hg
  set K := Kf a r i j w f g with hKdef
  have hKm : Measurable K := by
    have hcm : Continuous fun p : ℝ × ℝ => ck a r i j w ((p.1 - a) / r, (p.2 - a) / r) :=
      (ck_cont hw).comp (((continuous_fst.sub continuous_const).div_const r).prodMk
        ((continuous_snd.sub continuous_const).div_const r))
    exact (hcm.measurable.mul (mf.comp measurable_fst)).mul (mg.comp measurable_snd)
  -- the integrand along `y' = y + (j-i) t`
  set Ψ : ℝ × ℝ → ℂ := fun p => K (p.1, p.1 + gap i j * p.2) with hΨ
  have hΨm : Measurable Ψ :=
    hKm.comp (measurable_fst.prodMk (measurable_fst.add (measurable_const.mul measurable_snd)))
  have hKi := (integrable_prod_iff hKm.aestronglyMeasurable).1 hK
  have hΨi : Integrable Ψ ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hΨm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hKi.1] with y hy
      exact integrable_sub hy hg0 y
    · refine (hKi.2.const_mul |(gap i j)⁻¹|).congr (ae_of_all _ fun y => ?_)
      show |(gap i j)⁻¹| * ∫ y', ‖K (y, y')‖ = ∫ t, ‖K (y, y + gap i j * t)‖
      rw [int_sub (fun y' => ‖K (y, y')‖) y, smul_eq_mul]
  -- the original integrand
  set Φ : ℝ × ℝ → ℂ := fun p => Ψ (p.1 + ((i : ℕ) : ℝ) * p.2, p.2) with hΦ
  have hΦm : Measurable Φ :=
    hΨm.comp ((measurable_fst.add (measurable_const.mul measurable_snd)).prodMk measurable_snd)
  have hΨi' := (integrable_prod_iff' hΨm.aestronglyMeasurable).1 hΨi
  have hΦi : Integrable Φ ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff' hΦm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hΨi'.1] with t ht
      exact ht.comp_add_right (((i : ℕ) : ℝ) * t)
    · refine hΨi'.2.congr (ae_of_all _ fun t => ?_)
      exact (integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun y => ‖Ψ (y, t)‖)
        (((i : ℕ) : ℝ) * t)).symm
  have hΦe : ∀ x t, Φ (x, t) =
      w x t * (f (x + ((i : ℕ) : ℝ) * t) * g (x + ((j : ℕ) : ℝ) * t)) := by
    intro x t
    set y := x + ((i : ℕ) : ℝ) * t with hy
    have e1 : y + gap i j * t = x + ((j : ℕ) : ℝ) * t := by
      rw [hy]
      unfold gap
      ring
    have e2 : y - ((i : ℕ) : ℝ) * t = x := by
      rw [hy]
      ring
    show ck a r i j w ((y - a) / r, (y + gap i j * t - a) / r) * f y * g (y + gap i j * t) = _
    rw [ck_line hr h, e1, e2, mul_assoc]
  calc ∫ x, ∫ t, w x t * (f (x + ((i : ℕ) : ℝ) * t) * g (x + ((j : ℕ) : ℝ) * t))
      = ∫ x, ∫ t, Φ (x, t) := integral_congr_ae (ae_of_all _ fun x =>
        integral_congr_ae (ae_of_all _ fun t => (hΦe x t).symm))
    _ = ∫ t, ∫ x, Φ (x, t) := integral_integral_swap (f := fun x t => Φ (x, t)) hΦi
    _ = ∫ t, ∫ y, Ψ (y, t) := integral_congr_ae (ae_of_all _ fun t =>
        integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun y => Ψ (y, t)) (((i : ℕ) : ℝ) * t))
    _ = ∫ y, ∫ t, Ψ (y, t) := (integral_integral_swap (f := fun y t => Ψ (y, t)) hΨi).symm
    _ = ∫ y, ((|(gap i j)⁻¹| : ℝ) : ℂ) * ∫ y', K (y, y') := integral_congr_ae (ae_of_all _ fun y => by
        show ∫ t, K (y, y + gap i j * t) = ((|(gap i j)⁻¹| : ℝ) : ℂ) * ∫ y', K (y, y')
        rw [int_sub (fun y' => K (y, y')) y, Complex.real_smul])
    _ = ((|(gap i j)⁻¹| : ℝ) : ℂ) * ∫ y, ∫ y', K (y, y') := integral_const_mul _ _
    _ = ((|(gap i j)⁻¹| : ℝ) : ℂ) * ∫ y', ∫ y, K (y, y') := by
        rw [integral_integral_swap (f := fun y y' => K (y, y')) hK]
    _ = _ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y' => ?_)
        show ∫ y, ck a r i j w ((y - a) / r, (y' - a) / r) * f y * g y' = _
        exact integral_mul_const _ _

end Change

/-! ### The forms -/

/-- The inputs `f, g` in slots `i ≠ j` and the constant one elsewhere. -/
def two (i j : Fin 4) (f g : ℝ → ℂ) : Fin 4 → ℝ → ℂ := fun k =>
  if k = i then f else if k = j then g else fun _ => 1

theorem form_two {r : ℝ} {W : ℝ → ℝ → ℂ} {i j : Fin 4} (h : i ≠ j) (f g : ℝ → ℂ) :
    LocalForm.HI r W (two i j f g) = (((r ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, W x t *
      (f (x + ((i : ℕ) : ℝ) * t) * g (x + ((j : ℕ) : ℝ) * t)) := by
  obtain ⟨σ, h0, h1⟩ := LocalFit.perm01 h
  have hne : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 → two i j f g (σ k) = fun _ => 1 := by
    intro k k0 k1
    unfold two
    rw [if_neg fun e => k0 (σ.injective (e.trans h0.symm)),
      if_neg fun e => k1 (σ.injective (e.trans h1.symm))]
  have e0 : two i j f g (σ 0) = f := by
    unfold two
    rw [if_pos h0]
  have e1 : two i j f g (σ 1) = g := by
    unfold two
    rw [h1, if_neg (Ne.symm h), if_pos rfl]
  rw [LocalFit.form_eq_FF r W σ, e0, e1, hne 2 (by decide) (by decide), hne 3 (by decide) (by decide),
    LocalFit.FF_prod, h0, h1]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
  show W x t * (f _ * g _ * 1 * 1) = W x t * (f _ * g _)
  rw [mul_one, mul_one]

/-- **A form with a linear phase, in the two coordinates.**  Since `(j-i)t = y_j - y_i`, the factor
`e(νt)` splits into `e(-ν y_i/(j-i)) e(ν y_j/(j-i))`. -/
theorem form_cell {a r c D : ℝ} {w : ℝ → ℝ → ℂ} {i j : Fin 4} (hr : 0 < r) (hc : 0 < c) (h : i ≠ j)
    (hw : SK a r c D w) (ν : ℝ) {f g : ℝ → ℂ} (mf : Measurable f) (mg : Measurable g)
    (hf : IntegrableOn f (Ioo a (a + r))) (hg : IntegrableOn g (Ioo a (a + r))) :
    LocalForm.HI r (fun x t => w x t * ee (ν * t)) (two i j f g) =
      (((r ^ 2)⁻¹ * |(gap i j)⁻¹| : ℝ) : ℂ) * cellForm (ck a r i j w) a r (-(ν / gap i j)) f g := by
  have hg0 := gap_ne h
  set μ := -(ν / gap i j) with hμ
  have hmod : ∀ (s : ℝ) {F : ℝ → ℂ}, Measurable F → IntegrableOn F (Ioo a (a + r)) →
      Measurable (fun x => ee (s * x) * F x) ∧ IntegrableOn (fun x => ee (s * x) * F x) (Ioo a (a + r)) := by
    intro s F mF hF
    have m1 : Measurable fun x : ℝ => ee (s * x) :=
      (ee_continuous.comp (continuous_const.mul continuous_id)).measurable
    refine ⟨m1.mul mF, ?_⟩
    refine Integrable.mono' (g := fun x => ‖F x‖) hF.norm (m1.mul mF).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    show ‖ee (s * x) * F x‖ ≤ ‖F x‖
    rw [norm_mul, ee_norm, one_mul]
  have h1 := change_vars hr hc h hw (hmod μ mf hf).1 (hmod (-μ) mg hg).1 (hmod μ mf hf).2
    (hmod (-μ) mg hg).2
  have h0 := form_two (r := r) (W := fun x t => w x t * ee (ν * t)) h f g
  have e : ∫ x, ∫ t, w x t * ee (ν * t) * (f (x + ((i : ℕ) : ℝ) * t) * g (x + ((j : ℕ) : ℝ) * t)) =
      ∫ x, ∫ t, w x t * (ee (μ * (x + ((i : ℕ) : ℝ) * t)) * f (x + ((i : ℕ) : ℝ) * t) *
        (ee (-μ * (x + ((j : ℕ) : ℝ) * t)) * g (x + ((j : ℕ) : ℝ) * t))) := by
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
    have e1 : ν * t = μ * (x + ((i : ℕ) : ℝ) * t) + -μ * (x + ((j : ℕ) : ℝ) * t) := by
      have e2 : ν = -μ * gap i j := by
        rw [hμ, neg_neg, div_mul_cancel₀ _ hg0]
      calc ν * t = -μ * gap i j * t := by rw [← e2]
        _ = _ := by
            unfold gap
            ring
    show w x t * ee (ν * t) * (f _ * g _) = w x t * (ee _ * f _ * (ee _ * g _))
    rw [e1, ee_add]
    ring
  refine h0.trans ((congrArg (fun X : ℂ => (((r ^ 2)⁻¹ : ℝ) : ℂ) * X) (e.trans h1)).trans ?_)
  show (((r ^ 2)⁻¹ : ℝ) : ℂ) * (((|(gap i j)⁻¹| : ℝ) : ℂ) * _) = _
  rw [← mul_assoc, ← Complex.ofReal_mul]
  rfl

/-- **The absolute scale sum for linear clumps**, for the forms `H_I` themselves.  At scale `n` the
interval `i` is `[a n i, a n i + q n)`, its kernel may depend on the center, and the factor `e(νt)` has
`ν` in a finite set `C n` of evaluations of height at most `H`, separated by `3/q n`.  The inputs may
change with the interval, as long as they are admissible. -/
theorem scale_sum_seq {κ : Type*} [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {I : Type} [Fintype I] {H : ℕ}, 1 ≤ H → ∀ (Θ : I → ℝ) {N : Finset ℤ} {q : ℤ → ℝ},
      (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) → ∀ {C : ℤ → Finset ℝ} {J : ℤ → Finset κ}
      {a : ℤ → κ → ℝ}, (∀ n k l, k ≠ l →
        Disjoint (Ioo (a n k) (a n k + q n)) (Ioo (a n l) (a n l + q n))) →
      (∀ n ∈ N, ∀ ν ∈ C n, ∃ b : I → ℚ, Cramer.VH H b ∧ ν = Tiny.ev Θ b) →
      (∀ n ∈ N, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → 3 * (q n)⁻¹ ≤ |x - y|) →
      ∀ {D : ℝ} {w : ℤ → ℝ → κ → ℝ → ℝ → ℂ}, 0 ≤ D →
      (∀ n ν k, SK (a n k) (q n) c D (w n ν k)) → ∀ {i j : Fin 4}, i ≠ j →
      ∀ {f g : ℤ → κ → ℝ → ℂ}, (∀ n k, Measurable (f n k)) → (∀ n k, Measurable (g n k)) →
      ∀ (hf : ∀ n k, MemLp (f n k) 2 (volume : Measure ℝ))
        (hg : ∀ n k, MemLp (g n k) 2 (volume : Measure ℝ)) {X Y : ℝ}, 0 ≤ X → 0 ≤ Y →
      Adm N q J (fun n k => Ioo (a n k) (a n k + q n)) X (fun n k => (hf n k).toLp (f n k)) →
      Adm N q J (fun n k => Ioo (a n k) (a n k + q n)) Y (fun n k => (hg n k).toLp (g n k)) →
        ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, q n *
          ‖LocalForm.HI (q n) (fun x t => w n ν k x t * ee (ν * t)) (two i j (f n k) (g n k))‖ ≤
            C₁ * D * (((Fintype.card I : ℝ) + 1) * (Real.logb 2 (Tiny.sepC (Option I) H) + 2)) *
              (X * Y) := by
  obtain ⟨C₁, h0, h1⟩ := linear_heights_seq (κ := κ) hc hc2
  refine ⟨C₁ * 8 ^ 8, mul_nonneg h0 (by norm_num), ?_⟩
  intro I _ H hH Θ N q hq0 hq C J a hdis hC hsep D w hD hw i j hij f g mf mg hf hg X Y hX hY hF hG
  have hg0 := gap_ne hij
  have hg1 := gap_abs hij
  have hgp : 0 < |gap i j| := by linarith
  have hg3 : |gap i j| ≤ 3 := by
    have a1 : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have a2 : ((j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    have b1 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have b2 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    unfold gap
    rw [abs_le]
    constructor <;> linarith
  -- the centers `-ν/(j-i)`
  set τ : ℝ → ℝ := fun ν => -(ν / gap i j) with hτ
  have hτi : ∀ x y, τ x = τ y → x = y := by
    intro x y hxy
    have h2 : x / gap i j = y / gap i j := neg_injective hxy
    exact (div_left_inj' hg0).1 h2
  set τ' : ℝ → ℝ := fun μ => -(μ * gap i j) with hτ'
  have hττ : ∀ ν, τ' (τ ν) = ν := by
    intro ν
    show -(-(ν / gap i j) * gap i j) = ν
    rw [neg_mul, neg_neg, div_mul_cancel₀ _ hg0]
  have hC' : ∀ n ∈ N, ∀ μ ∈ (C n).image τ, ∃ b : I → ℚ, Cramer.VH H b ∧
      μ = Tiny.ev (fun k => -(Θ k / gap i j)) b := by
    intro n hn μ hμ
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hμ
    obtain ⟨b, hb, e⟩ := hC n hn ν hν
    refine ⟨b, hb, ?_⟩
    show -(ν / gap i j) = _
    rw [e]
    unfold Tiny.ev
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsep' : ∀ n ∈ N, ∀ x ∈ (C n).image τ, ∀ y ∈ (C n).image τ, x ≠ y → (q n)⁻¹ ≤ |x - y| := by
    intro n hn x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    have h2 := hsep n hn x' hx' y' hy' fun e => hxy (by rw [e])
    have e : τ x' - τ y' = -((x' - y') / gap i j) := by
      show -(x' / gap i j) - -(y' / gap i j) = _
      ring
    rw [e, abs_neg, abs_div, le_div_iff₀ hgp]
    have h3 : 0 < (q n)⁻¹ := inv_pos.2 (hq0 n)
    nlinarith [mul_nonneg h3.le (sub_nonneg.2 hg3)]
  have h2 := h1 hH (fun k => -(Θ k / gap i j)) hq0 hq (J := J) hdis hC' hsep'
    (k := fun n μ k => ck (a n k) (q n) i j (w n (τ' μ) k)) (mul_nonneg (by norm_num) hD)
    (fun n μ k => ck_MZ (hq0 n) hc.le hij (hw n (τ' μ) k)) hX hY hF hG
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (h2.trans (le_of_eq (by ring)))
  rw [Finset.sum_image fun x _ y _ h => hτi x y h]
  refine Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun k _ => ?_
  -- one interval
  have hio : ∀ {F : ℝ → ℂ}, MemLp F 2 (volume : Measure ℝ) →
      IntegrableOn F (Ioo (a n k) (a n k + q n)) := by
    intro F hF
    have hfin : IsFiniteMeasure (volume.restrict (Ioo (a n k) (a n k + q n))) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
    exact (hF.restrict (Ioo (a n k) (a n k + q n))).integrable (by norm_num)
  rw [form_cell (hq0 n) hc hij (hw n ν k) ν (mf n k) (mg n k)
    (hio (hf n k)) (hio (hg n k)), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hcell : cellForm (ck (a n k) (q n) i j (w n (τ' (τ ν)) k)) (a n k) (q n) (τ ν)
      (fun y => (hf n k).toLp (f n k) y) (fun y => (hg n k).toLp (g n k) y) =
      cellForm (ck (a n k) (q n) i j (w n ν k)) (a n k) (q n) (-(ν / gap i j))
        (f n k) (g n k) := by
    rw [hττ]
    unfold cellForm
    refine integral_congr_ae ?_
    filter_upwards [(hg n k).coeFn_toLp] with y hy
    rw [hy]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hf n k).coeFn_toLp] with x hx
    rw [hx]
  show q n * ((q n ^ 2)⁻¹ * |(gap i j)⁻¹| *
    ‖cellForm (ck (a n k) (q n) i j (w n ν k)) (a n k) (q n) (-(ν / gap i j)) (f n k) (g n k)‖) ≤
    (q n)⁻¹ * ‖cellForm (ck (a n k) (q n) i j (w n (τ' (τ ν)) k)) (a n k) (q n) (τ ν)
      (fun y => (hf n k).toLp (f n k) y) (fun y => (hg n k).toLp (g n k) y)‖
  rw [hcell]
  set Z := ‖cellForm (ck (a n k) (q n) i j (w n ν k)) (a n k) (q n) (-(ν / gap i j)) (f n k) (g n k)‖ with hZ
  have hZ0 : 0 ≤ Z := norm_nonneg _
  have hq1 : q n * (q n ^ 2)⁻¹ = (q n)⁻¹ := by
    have := (hq0 n).ne'
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hgi : |(gap i j)⁻¹| ≤ 1 := by
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ hg1
  calc q n * ((q n ^ 2)⁻¹ * |(gap i j)⁻¹| * Z) = q n * (q n ^ 2)⁻¹ * (|(gap i j)⁻¹| * Z) := by ring
    _ = (q n)⁻¹ * (|(gap i j)⁻¹| * Z) := by rw [hq1]
    _ ≤ (q n)⁻¹ * Z := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hZ0 hgi)
        (inv_nonneg.2 (hq0 n).le)

/-- **The absolute scale sum for linear clumps**, for two fixed inputs. -/
theorem scale_sum_forms {κ : Type*} [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {I : Type} [Fintype I] {H : ℕ}, 1 ≤ H → ∀ (Θ : I → ℝ) {N : Finset ℤ} {q : ℤ → ℝ},
      (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) → ∀ {C : ℤ → Finset ℝ} {J : ℤ → Finset κ}
      {a : ℤ → κ → ℝ}, (∀ n k l, k ≠ l →
        Disjoint (Ioo (a n k) (a n k + q n)) (Ioo (a n l) (a n l + q n))) →
      (∀ n ∈ N, ∀ ν ∈ C n, ∃ b : I → ℚ, Cramer.VH H b ∧ ν = Tiny.ev Θ b) →
      (∀ n ∈ N, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → 3 * (q n)⁻¹ ≤ |x - y|) →
      ∀ {D : ℝ} {w : ℤ → ℝ → κ → ℝ → ℝ → ℂ}, 0 ≤ D →
      (∀ n ν k, SK (a n k) (q n) c D (w n ν k)) → ∀ {i j : Fin 4}, i ≠ j →
      ∀ {f g : ℝ → ℂ}, Measurable f → Measurable g → ∀ (hf : MemLp f 2 (volume : Measure ℝ))
        (hg : MemLp g 2 (volume : Measure ℝ)),
        ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, q n *
          ‖LocalForm.HI (q n) (fun x t => w n ν k x t * ee (ν * t)) (two i j f g)‖ ≤
            C₁ * D * (((Fintype.card I : ℝ) + 1) * (Real.logb 2 (Tiny.sepC (Option I) H) + 2)) *
              (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
  obtain ⟨C₁, h0, h1⟩ := scale_sum_seq (κ := κ) hc hc2
  refine ⟨C₁, h0, ?_⟩
  intro I _ H hH Θ N q hq0 hq C J a hdis hC hsep D w hD hw i j hij f g mf mg hf hg
  exact h1 hH Θ hq0 hq hdis hC hsep hD hw hij (f := fun _ _ => f) (g := fun _ _ => g)
    (fun _ _ => mf) (fun _ _ => mg) (fun _ _ => hf) (fun _ _ => hg) (norm_nonneg _) (norm_nonneg _)
    (adm_fixed hq0 J _ (hf.toLp f)) (adm_fixed hq0 J _ (hg.toLp g))

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1 (pp. 29-31): projection sequences are admissible

Lemma 3.4 is proved in the project (`lemma_3_4`) for vector-valued functions on a
dyadic root interval, with cells given by Boolean words.  Here it is applied to the physical coordinate
of a projection sequence, with the intervals of Lemma 5.1.

* `extL` — extension by zero from an interval to the line;
* `physL` — the physical (zeroth) coordinate, extended by zero; its norm is at most one;
* `cell_eq` — the cell of a point at a given depth is a half-open dyadic interval;
* **`comp_projection`** — a sequence of local projection products satisfies `CompE`, with the constant of
  Lemma 3.4; with `adm_comp` it is admissible: class (2) of the paper;
* `DepE`, `dep_fixed`, `dep_energy`, `dep_comp`, `dep_add` — the energy bound at each single depth, for
  the three classes and for sums.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset VonNeumann SquareFunction ScaleSum SchwartzMap

noncomputable section

/-! ### Extension by zero -/

theorem ext_mem {I : Set ℝ} (hI : MeasurableSet I) (g : Lp ℂ 2 (volume.restrict I)) :
    MemLp (I.indicator fun x => g x) 2 (volume : Measure ℝ) :=
  (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp g)

theorem ext_ae {I : Set ℝ} (hI : MeasurableSet I) (g : Lp ℂ 2 (volume.restrict I)) :
    ∀ᵐ x ∂(volume : Measure ℝ), (ext_mem hI g).toLp (I.indicator fun x => g x) x =
      I.indicator (fun x => g x) x := (ext_mem hI g).coeFn_toLp

/-- Extension by zero as a linear map. -/
def extLin {I : Set ℝ} (hI : MeasurableSet I) :
    Lp ℂ 2 (volume.restrict I) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun g := (ext_mem hI g).toLp (I.indicator fun x => g x)
  map_add' g h := by
    refine Lp.ext ?_
    have h1 := (ae_restrict_iff' hI).1 (Lp.coeFn_add g h)
    filter_upwards [ext_ae hI (g + h), ext_ae hI g, ext_ae hI h, h1,
      Lp.coeFn_add ((ext_mem hI g).toLp (I.indicator fun x => g x))
        ((ext_mem hI h).toLp (I.indicator fun x => h x))] with x a1 a2 a3 a4 a5
    rw [a1, a5, Pi.add_apply, a2, a3]
    by_cases hx : x ∈ I
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, a4 hx]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero]
  map_smul' c g := by
    refine Lp.ext ?_
    have h1 := (ae_restrict_iff' hI).1 (Lp.coeFn_smul c g)
    filter_upwards [ext_ae hI (c • g), ext_ae hI g, h1,
      Lp.coeFn_smul c ((ext_mem hI g).toLp (I.indicator fun x => g x))] with x a1 a2 a3 a4
    rw [a1, RingHom.id_apply, a4, Pi.smul_apply, a2]
    by_cases hx : x ∈ I
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, a3 hx]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

theorem ext_norm {I : Set ℝ} (hI : MeasurableSet I) (g : Lp ℂ 2 (volume.restrict I)) :
    ‖extLin hI g‖ ≤ 1 * ‖g‖ := by
  rw [one_mul]
  refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg _)
  rw [L2_norm_sq_integral, L2_norm_sq_integral, ← integral_indicator hI]
  refine integral_congr_ae ?_
  filter_upwards [ext_ae hI g] with x hx
  show ‖(ext_mem hI g).toLp (I.indicator fun x => g x) x‖ ^ 2 = I.indicator (fun x => ‖g x‖ ^ 2) x
  rw [hx]
  by_cases h : x ∈ I
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero, zero_pow two_ne_zero]

/-- **Extension by zero.** -/
def extL {I : Set ℝ} (hI : MeasurableSet I) :
    Lp ℂ 2 (volume.restrict I) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (extLin hI).mkContinuous 1 (ext_norm hI)

/-- The zeroth coordinate. -/
def pr0 (d : ℕ) : ColumnValue d →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin (d + 1))

/-- **The physical coordinate**, extended by zero. -/
def physL {I : Set ℝ} (hI : MeasurableSet I) (d : ℕ) :
    Lp (ColumnValue d) 2 (volume.restrict I) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (extL hI).comp ((pr0 d).compLpL 2 (volume.restrict I))

theorem phys_ae {I : Set ℝ} (hI : MeasurableSet I) {d : ℕ}
    (g : Lp (ColumnValue d) 2 (volume.restrict I)) :
    ∀ᵐ x ∂(volume : Measure ℝ), physL hI d g x = I.indicator (fun x => g x 0) x := by
  set h := (pr0 d).compLpL 2 (volume.restrict I) g with hh
  have h1 := (ae_restrict_iff' hI).1
    ((pr0 d).coeFn_compLpL (p := 2)
      (μ := volume.restrict I) g)
  filter_upwards [ext_ae hI h, h1] with x a1 a2
  show (ext_mem hI h).toLp (I.indicator fun x => h x) x = _
  rw [a1]
  by_cases hx : x ∈ I
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact a2 hx
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

theorem phys_norm {I : Set ℝ} (hI : MeasurableSet I) {d : ℕ}
    (g : Lp (ColumnValue d) 2 (volume.restrict I)) : ‖physL hI d g‖ ≤ ‖g‖ := by
  set h := (pr0 d).compLpL 2 (volume.restrict I) g with hh
  have h1 : ‖extLin hI h‖ ≤ ‖h‖ := (ext_norm hI h).trans (le_of_eq (one_mul _))
  refine le_trans h1 (Lp.norm_le_norm_of_ae_le ?_)
  filter_upwards [(pr0 d).coeFn_compLpL (p := 2)
    (μ := volume.restrict I) g] with x hx
  have h2 : h x = g x 0 := hx
  rw [h2]
  exact PiLp.norm_apply_le (g x) 0

/-! ### Cells -/

/-- The cell at depth `k` of the leaf of `y`, in the tree with `M + 1` generations over
`[l, l + w)`. -/
def cellAt (l w : ℝ) (M k : ℕ) (y : ℝ) : Set ℝ :=
  {x | wordAncestor k (realLeaf l w (M + 1) x) =
    wordAncestor k (realLeaf l w (M + 1) y)}

/-- **Cells are half-open dyadic intervals** of length `w / 2^k`. -/
theorem cell_eq (l : ℝ) {w : ℝ} (hw : 0 < w) (M : ℕ) (k : Fin (M + 1)) (y : ℝ) :
    cellAt l w M k y ∩ Set.Ico l (l + w) =
      Set.Ico (pathLeft l w (wordPath (realLeaf l w (M + 1) y)) k)
        (pathLeft l w (wordPath (realLeaf l w (M + 1) y)) k + stageWidth w k) :=
  real_fiber_inter l w hw k k.isLt.le (realLeaf l w (M + 1) y)

/-! ### Lemma 3.4 for the rows of Lemma 5.1 -/

variable {κ : Type*}

open Classical in
/-- **Projection sequences satisfy the conclusion of the compression lemma.**  The interval `(n, k)` is
the cell of the point `pt n k` at depth `dep n k`; the sequence is the physical coordinate of the local
projection word applied to `z`.  The hypotheses on the columns are those of Lemma 3.4: birth sets, at
most `D` births at a point, columns of size at most `D`, private weights at least `1/D`, inherited
masks. -/
theorem comp_projection {d : ℕ} (l w : ℝ) (hw : 0 < w) (M : ℕ)
    (z : Lp (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Set.Ico l (l + w))))
    (mask : ℕ → ℕ → (Fin (M + 1) → Bool) → Finset (Fin d))
    (active : ℕ → (Fin (M + 1) → Bool) → Prop)
    (birth : Fin d → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin d → ℂ) (ε : Fin d → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (birthColumn birth φ ε i)
      ((volume : Measure ℝ).restrict (Set.Ico l (l + w))))
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1 / D ≤ ε i)
    (hbirth : ∀ e j c i, active e c → i ∈ mask e j c →
      {x | wordAncestor e (realLeaf l w (M + 1) x) = c} ∩ Set.Ico l (l + w) ⊆ birth i)
    (hinherit : ∀ e e', e ≤ e' → ∀ j (p : Fin (M + 1) → Bool),
      active e (wordAncestor e p) → active e' (wordAncestor e' p) →
      mask e j (wordAncestor e p) ⊆ mask e' j (wordAncestor e' p))
    (hpath : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ico l (l + w))),
      ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ico l (l + w))),
      x ∈ birth i → ‖privateColumn φ ε i x‖ ≤ D)
    (word : List (ℕ × Bool)) {N : Finset ℤ} {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ}
    (dep : ℤ → κ → Fin (M + 1)) (pt : ℤ → κ → ℝ)
    (hS : ∀ n ∈ N, ∀ k ∈ J n, S n k ⊆ cellAt l w M (dep n k) (pt n k))
    (hactive : ∀ n ∈ N, ∀ k ∈ J n, active (dep n k).val
      (wordAncestor (dep n k).val (realLeaf l w (M + 1) (pt n k)))) :
    CompE N J S ((stageBase D word.length) ^ (2 * (word.length + 1)) * ‖z‖) fun n k =>
      physL measurableSet_Ico d (birthWord l w hw M _ z mask birth φ ε
        (birth_column_memLp _ birth φ ε D (by linarith) hm hcol) (dep n k) (pt n k) word) := by
  intro C T hloc hT
  have mI : MeasurableSet (Set.Ico l (l + w)) := measurableSet_Ico
  -- all rows as one finite type
  set R : Finset (Σ _ : ℤ, ℝ × κ) := N.sigma fun n => C n ×ˢ J n with hR
  have hflat : ∀ f : ℤ → ℝ → κ → ℝ, ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, f n ν k =
      ∑ r : R, f r.1.1 r.1.2.1 r.1.2.2 := by
    intro f
    rw [sum_coe_sort R fun p => f p.1 p.2.1 p.2.2, hR, sum_sigma]
    exact sum_congr rfl fun n _ => (sum_product (C n) (J n) fun x => f n x.1 x.2).symm
  have hRN : ∀ r : R, r.1.1 ∈ N ∧ r.1.2.2 ∈ J r.1.1 := by
    intro r
    have h1 := mem_sigma.1 r.2
    exact ⟨h1.1, (mem_product.1 h1.2).2⟩
  set B : R → (Lp (ColumnValue d) 2 ((volume : Measure ℝ).restrict (Set.Ico l (l + w))) →L[ℂ] ℂ) := fun r =>
    (T r.1.1 r.1.2.1 r.1.2.2).comp (physL mI d) with hB
  have hBc : ∀ g, ∑ r, ‖B r g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    intro g
    have h1 := hT (physL mI d g)
    rw [hflat fun n ν k => ‖T n ν k (physL mI d g)‖ ^ 2] at h1
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (phys_norm mI g) 2)
  have hBl : ∀ r g, B r (restrictL2 (volume.restrict (Set.Ico l (l + w)))
      {x | wordAncestor (dep r.1.1 r.1.2.2).val (realLeaf l w (M + 1) x) =
        wordAncestor (dep r.1.1 r.1.2.2).val (realLeaf l w (M + 1) (pt r.1.1 r.1.2.2))}
      (cell_measurable (realLeaf l w (M + 1)) (real_leaf_measurable l w hw (M + 1))
        wordAncestor _ _) g) = B r g := by
    intro r g
    refine hloc _ _ _ _ _ ?_
    have h1 := (ae_restrict_iff' mI).1 (restrict_ae (volume.restrict (Set.Ico l (l + w)))
      {x | wordAncestor (dep r.1.1 r.1.2.2).val (realLeaf l w (M + 1) x) =
        wordAncestor (dep r.1.1 r.1.2.2).val (realLeaf l w (M + 1) (pt r.1.1 r.1.2.2))}
      (cell_measurable (realLeaf l w (M + 1)) (real_leaf_measurable l w hw (M + 1))
        wordAncestor _ _) g)
    filter_upwards [phys_ae mI (restrictL2 (volume.restrict (Set.Ico l (l + w))) _ (cell_measurable
      (realLeaf l w (M + 1)) (real_leaf_measurable l w hw (M + 1)) wordAncestor
      (dep r.1.1 r.1.2.2).val (wordAncestor (dep r.1.1 r.1.2.2).val
        (realLeaf l w (M + 1) (pt r.1.1 r.1.2.2)))) g), phys_ae mI g, h1] with y a1 a2 a3 hy
    refine Eq.trans a1 (Eq.trans ?_ a2.symm)
    by_cases hyI : y ∈ (Set.Ico l (l + w))
    · rw [Set.indicator_of_mem hyI, Set.indicator_of_mem hyI, a3 hyI,
        Set.indicator_of_mem (s := {x | wordAncestor (dep r.1.1 r.1.2.2).val (realLeaf l w (M + 1) x) =
          wordAncestor (dep r.1.1 r.1.2.2).val (realLeaf l w (M + 1) (pt r.1.1 r.1.2.2))}) (hS _ (hRN r).1 _ (hRN r).2 hy)]
    · rw [Set.indicator_of_notMem hyI, Set.indicator_of_notMem hyI]
  have key := lemma_3_4 (Row := R) (Y := fun _ => ℂ) l w hw M
    (volume.restrict (Set.Ico l (l + w))) rfl z mask active birth hb φ ε hm D hD hε hbirth hinherit hpath hcol word
    (fun r => dep r.1.1 r.1.2.2) (fun r => pt r.1.1 r.1.2.2)
    (fun r => hactive _ (hRN r).1 _ (hRN r).2) B hBc hBl
  refine (le_of_eq (hflat fun n ν k => ‖T n ν k (physL mI d (birthWord l w hw M (volume.restrict (Set.Ico l (l + w))) z mask birth
    φ ε (birth_column_memLp _ birth φ ε D (by linarith) hm hcol) (dep n k) (pt n k) word))‖ ^ 2)).trans ?_
  exact (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans key)).1 key

/-! ### Energy at one depth -/

/-- **The energy bound at each depth**: `∑_k ∫_{S n k} |F n k|² ≤ X²`. -/
def DepE (N : Finset ℤ) (J : ℤ → Finset κ) (S : ℤ → κ → Set ℝ) (X : ℝ)
    (F : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ n ∈ N, ∑ k ∈ J n, ∫ y in S n k, ‖F n k y‖ ^ 2 ≤ X ^ 2

theorem sq_integrable (F : Lp ℂ 2 (volume : Measure ℝ)) : Integrable fun y => ‖F y‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)

theorem loc_le (F : Lp ℂ 2 (volume : Measure ℝ)) (S : Set ℝ) :
    ∫ y in S, ‖F y‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  rw [L2_norm_sq_integral]
  exact setIntegral_le_integral (sq_integrable F) (ae_of_all _ fun y => sq_nonneg _)

/-- A fixed input, on disjoint sets. -/
theorem fixed_energy (J : Finset κ) {S : κ → Set ℝ} (hm : ∀ k, MeasurableSet (S k))
    (hd : ∀ k l, k ≠ l → Disjoint (S k) (S l)) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ∑ k ∈ J, ∫ y in S k, ‖F y‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  have h := integral_biUnion_finset (μ := (volume : Measure ℝ)) (f := fun y => ‖F y‖ ^ 2) J
    (fun k _ => hm k) (fun k _ l _ hkl => hd k l hkl) fun k _ => (sq_integrable F).integrableOn
  rw [← h]
  exact loc_le F _

theorem dep_fixed {N : Finset ℤ} (J : ℤ → Finset κ) {S : ℤ → κ → Set ℝ}
    (hm : ∀ n k, MeasurableSet (S n k)) (hd : ∀ n k l, k ≠ l → Disjoint (S n k) (S n l))
    (F : Lp ℂ 2 (volume : Measure ℝ)) : DepE N J S ‖F‖ fun _ _ => F := by
  intro n _
  exact fixed_energy (J n) (hm n) (hd n) F

theorem dep_energy {N : Finset ℤ} {J : ℤ → Finset κ} (S : ℤ → κ → Set ℝ)
    {Z : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X : ℝ}
    (hZ : ∑ n ∈ N, ∑ k ∈ J n, ‖Z n k‖ ^ 2 ≤ X ^ 2) : DepE N J S X Z := by
  intro n hn
  refine (sum_le_sum fun k _ => loc_le (Z n k) (S n k)).trans (le_trans ?_ hZ)
  exact single_le_sum (f := fun n => ∑ k ∈ J n, ‖Z n k‖ ^ 2)
    (fun m _ => sum_nonneg fun k _ => sq_nonneg _) hn

theorem dep_add {N : Finset ℤ} {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {X Y : ℝ} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (hF : DepE N J S X F)
    (hG : DepE N J S Y G) : DepE N J S (2 * (X + Y)) fun n k => F n k + G n k := by
  intro n hn
  have h1 : ∀ k ∈ J n, ∫ y in S n k, ‖(F n k + G n k : Lp ℂ 2 (volume : Measure ℝ)) y‖ ^ 2 ≤
      2 * (∫ y in S n k, ‖F n k y‖ ^ 2) + 2 * ∫ y in S n k, ‖G n k y‖ ^ 2 := by
    intro k _
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((sq_integrable (F n k)).integrableOn.const_mul 2)
        ((sq_integrable (G n k)).integrableOn.const_mul 2)]
    refine integral_mono_ae (sq_integrable (F n k + G n k)).integrableOn
      (((sq_integrable (F n k)).integrableOn.const_mul 2).add
        ((sq_integrable (G n k)).integrableOn.const_mul 2)) ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (F n k) (G n k))] with y hy
    show ‖(F n k + G n k : Lp ℂ 2 (volume : Measure ℝ)) y‖ ^ 2 ≤
      2 * ‖F n k y‖ ^ 2 + 2 * ‖G n k y‖ ^ 2
    rw [hy, Pi.add_apply]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F n k y) (G n k y)) 2
    nlinarith [sq_nonneg (‖F n k y‖ - ‖G n k y‖)]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h3 := hF n hn
  have h4 := hG n hn
  nlinarith [mul_nonneg hX hY, sq_nonneg X, sq_nonneg Y]

/-- Restriction to a set. -/
def cutL {S : Set ℝ} (hS : MeasurableSet S) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) := restrictL2 volume S hS g

theorem cut_sq {S : Set ℝ} (hS : MeasurableSet S) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖cutL hS g‖ ^ 2 = ∫ y in S, ‖g y‖ ^ 2 := by
  rw [L2_norm_sq_integral, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [restrict_ae volume S hS g] with x hx
  show ‖restrictL2 volume S hS g x‖ ^ 2 = S.indicator (fun x => ‖g x‖ ^ 2) x
  rw [hx]
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero, zero_pow two_ne_zero]

/-- The inner product with a restricted vector only sees the restriction. -/
theorem cut_inner {S : Set ℝ} (hS : MeasurableSet S) (g g' h : Lp ℂ 2 (volume : Measure ℝ))
    (hg : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ S → g y = g' y) :
    inner ℂ (cutL hS h) g = inner ℂ (cutL hS h) g' := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [restrict_ae volume S hS h, hg] with y a1 a2
  show inner ℂ (restrictL2 volume S hS h y) (g y) = inner ℂ (restrictL2 volume S hS h y) (g' y)
  by_cases hy : y ∈ S
  · rw [a2 hy]
  · rw [a1, Set.indicator_of_notMem hy, inner_zero_left, inner_zero_left]

theorem cut_self {S : Set ℝ} (hS : MeasurableSet S) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ y ∂(volume : Measure ℝ), y ∈ S → g y = cutL hS g y := by
  filter_upwards [restrict_ae volume S hS g] with y a1 hy
  show g y = restrictL2 volume S hS g y
  rw [a1, Set.indicator_of_mem hy]

/-- **The compression conclusion bounds the energy at each depth**: test it with the normalized
restrictions of the sequence itself. -/
theorem dep_comp {N : Finset ℤ} {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ}
    (hm : ∀ n k, MeasurableSet (S n k)) (hd : ∀ n k l, k ≠ l → Disjoint (S n k) (S n l)) {X : ℝ}
    {Z : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (hZ : CompE N J S X Z) : DepE N J S X Z := by
  classical
  intro n hn
  set v : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ) := fun m k => cutL (hm m k) (Z m k) with hv
  set T : ℤ → ℝ → κ → (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ) := fun m _ k =>
    ((‖v m k‖⁻¹ : ℝ) : ℂ) • innerSL ℂ (v m k) with hT
  have hval : ∀ m ν k g, T m ν k g = ((‖v m k‖⁻¹ : ℝ) : ℂ) * inner ℂ (v m k) g :=
    fun _ _ _ _ => rfl
  have hloc : ∀ m ν k, ∀ g g' : Lp ℂ 2 (volume : Measure ℝ),
      (∀ᵐ y ∂(volume : Measure ℝ), y ∈ S m k → g y = g' y) → T m ν k g = T m ν k g' := by
    intro m ν k g g' hg
    rw [hval m ν k g, hval m ν k g', cut_inner (hm m k) g g' (Z m k) hg]
  set C : ℤ → Finset ℝ := fun m => if m = n then {0} else ∅ with hC
  have hsum : ∀ f : ℤ → κ → ℝ, ∑ m ∈ N, ∑ _ν ∈ C m, ∑ k ∈ J m, f m k = ∑ k ∈ J n, f n k := by
    intro f
    rw [sum_eq_single n]
    · show ∑ _ν ∈ (if n = n then ({0} : Finset ℝ) else ∅), ∑ k ∈ J n, f n k = _
      rw [if_pos rfl, sum_singleton]
    · intro m _ hmn
      show ∑ _ν ∈ (if m = n then ({0} : Finset ℝ) else ∅), ∑ k ∈ J m, f m k = 0
      rw [if_neg hmn, sum_empty]
    · exact fun h => absurd hn h
  have hcon : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      ∑ m ∈ N, ∑ ν ∈ C m, ∑ k ∈ J m, ‖T m ν k g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    intro g
    refine le_trans (le_of_eq (hsum fun m k => ‖T m 0 k g‖ ^ 2)) ?_
    refine le_trans (sum_le_sum fun k _ => ?_) (fixed_energy (J n) (hm n) (hd n) g)
    have h1 : inner ℂ (v n k) g = inner ℂ (v n k) (cutL (hm n k) g) :=
      cut_inner (hm n k) _ _ (Z n k) (cut_self (hm n k) g)
    rw [← cut_sq (hm n k) g, hval n 0 k g, h1]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (v n k) (cutL (hm n k) g)
    by_cases h0 : ‖v n k‖ = 0
    · rw [h0, inv_zero, zero_mul]
      exact norm_nonneg _
    · have h3 : 0 < ‖v n k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [inv_mul_le_iff₀ h3]
      exact h2
  have h1 := hZ C T hloc hcon
  have h2 := (hsum fun m k => ‖T m 0 k (Z m k)‖ ^ 2).symm.trans_le h1
  refine le_trans (sum_le_sum fun k _ => le_of_eq ?_) h2
  have h3 : inner ℂ (v n k) (Z n k) = inner ℂ (v n k) (v n k) :=
    cut_inner (hm n k) _ _ (Z n k) (cut_self (hm n k) (Z n k))
  rw [← cut_sq (hm n k) (Z n k), hval n 0 k (Z n k), h3, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), norm_pow]
  show ‖v n k‖ ^ 2 = (‖v n k‖⁻¹ * ‖((‖v n k‖ : ℝ) : ℂ)‖ ^ 2) ^ 2
  rw [Complex.norm_real, norm_norm]
  by_cases h0 : ‖v n k‖ = 0
  · rw [h0]
    norm_num
  · have h4 : ‖v n k‖⁻¹ * ‖v n k‖ ^ 2 = ‖v n k‖ := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    rw [h4]

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1 (pp. 30-31): absolute bounds at each depth, the tail, and the assembly

* `abs_form` — `|H_I| ≤ r⁻¹ E ‖f‖_{2,I} ‖g‖_{2,I}` for a kernel of size `E`;
* `form_sum` — `H_I` is linear in the kernel;
* **`depth_sum`** — Cauchy–Schwarz over the intervals of each depth;
* **`small_sum`** — a kernel `w · e` with `|e| ≤ η_n` at scale `n` contributes at most `D ∑ η_n X Y`: the
  replacement errors, and the quadratic part of the tail;
* `scale_geom` — `∑ |λ| r² ≤ 4 M` over the scales with `|λ| r² ≤ M`;
* **`one_pair`** — the scale sum for one frequency pair `e(λt² + γt)`, uniformly in `λ, γ`;
* **`tail_sum`** — for a sum of such pairs, with the absolute coefficients: the pooled tail;
* **`lemma_5_1_assembled`** — the bound (5), for a function `Q` which at the ordinary scales is a sum of
  separated clumps with coefficients of size `α`, a tail and a small remainder, and at the exceptional
  scales satisfies the single-scale bound.  Producing this decomposition from Lemmas 4.3, 4.4 and 4.6 is
  not done here.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset VonNeumann SquareFunction ScaleSum SchwartzMap
open scoped ENNReal

noncomputable section

/-! ### One interval -/

/-- The `L²` norm on a set. -/
def En (S : Set ℝ) (f : ℝ → ℂ) : ℝ := Real.sqrt (∫ y in S, ‖f y‖ ^ 2)

theorem En_nonneg (S : Set ℝ) (f : ℝ → ℂ) : 0 ≤ En S f := Real.sqrt_nonneg _

theorem En_sq (S : Set ℝ) (f : ℝ → ℂ) : En S f ^ 2 = ∫ y in S, ‖f y‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- The interval of a cell. -/
abbrev Cl (a r : ℝ) : Set ℝ := Set.Ioo a (a + r)

theorem cl_finite (a r : ℝ) : IsFiniteMeasure ((volume : Measure ℝ).restrict (Cl a r)) := ⟨by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top⟩

theorem cl_int (a r : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    IntegrableOn f (Cl a r) := by
  have hfin := cl_finite a r
  exact (hf.restrict (Cl a r)).integrable (by norm_num)

/-- `(∫_I |f|)² ≤ |I| ∫_I |f|²`, by integrating `(|f| - m)² ≥ 0`. -/
theorem l1_le (a : ℝ) {r : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    ∫ y in Cl a r, ‖f y‖ ≤ Real.sqrt r * En (Cl a r) f := by
  have hfin := cl_finite a r
  have i1 : Integrable (fun y => ‖f y‖) (volume.restrict (Cl a r)) :=
    Integrable.norm (cl_int a r hf)
  have i2 : Integrable (fun y => ‖f y‖ ^ 2) (volume.restrict (Cl a r)) :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).restrict
  set m := ∫ y in Cl a r, ‖f y‖ with hm
  set e := ∫ y in Cl a r, ‖f y‖ ^ 2 with he
  have hvol : ∫ _y in Cl a r, (m / r) ^ 2 = r * (m / r) ^ 2 := by
    rw [integral_const, smul_eq_mul]
    congr 1
    show ((volume : Measure ℝ).restrict (Cl a r) Set.univ).toReal = r
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, add_sub_cancel_left,
      ENNReal.toReal_ofReal hr.le]
  have h0 : 0 ≤ ∫ y in Cl a r, (‖f y‖ - m / r) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∫ y in Cl a r, (‖f y‖ - m / r) ^ 2 = e - 2 * (m / r) * m + r * (m / r) ^ 2 := by
    have e1 : ∀ y, (‖f y‖ - m / r) ^ 2 = ‖f y‖ ^ 2 - 2 * (m / r) * ‖f y‖ + (m / r) ^ 2 := fun y => by
      ring
    rw [integral_congr_ae (ae_of_all _ e1),
      integral_add (f := fun y => ‖f y‖ ^ 2 - 2 * (m / r) * ‖f y‖) (i2.sub (i1.const_mul _))
        (integrable_const _), integral_sub (g := fun y => 2 * (m / r) * ‖f y‖) i2 (i1.const_mul _),
      integral_const_mul, hvol]
  rw [h1] at h0
  have h2 : m ^ 2 ≤ r * e := by
    have e2 : e - 2 * (m / r) * m + r * (m / r) ^ 2 = e - m ^ 2 / r := by
      have := hr.ne'
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [e2] at h0
    have h3 : m ^ 2 / r ≤ e := by linarith
    rw [div_le_iff₀ hr] at h3
    linarith
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (En_nonneg _ _))
  rw [mul_pow, Real.sq_sqrt hr.le, En_sq]
  exact h2

/-- A bounded measurable kernel supported on a cell. -/
structure Ker (a r E : ℝ) (W : ℝ → ℝ → ℂ) : Prop where
  meas : Measurable fun p : ℝ × ℝ => W p.1 p.2
  bd : ∀ x t, ‖W x t‖ ≤ E
  supp : ∀ x t, W x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Cl a r

theorem two_fst {i j : Fin 4} (f g : ℝ → ℂ) : two i j f g i = f := if_pos rfl

theorem two_snd {i j : Fin 4} (h : i ≠ j) (f g : ℝ → ℂ) : two i j f g j = g := by
  show (if j = i then f else if j = j then g else fun _ => 1) = g
  rw [if_neg (Ne.symm h), if_pos rfl]

theorem two_other {i j k : Fin 4} (hi : k ≠ i) (hj : k ≠ j) (f g : ℝ → ℂ) :
    two i j f g k = fun _ => 1 := by
  show (if k = i then f else if k = j then g else fun _ => 1) = _
  rw [if_neg hi, if_neg hj]

/-- **The absolute bound of a form.** -/
theorem abs_form {a r E : ℝ} (hr : 0 < r) {W : ℝ → ℝ → ℂ} (hW : Ker a r E W) {i j : Fin 4}
    (h : i ≠ j) {f g : ℝ → ℂ} (mf : Measurable f) (mg : Measurable g)
    (hf : MemLp f 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ)) :
    ‖LocalForm.HI r W (two i j f g)‖ ≤ r⁻¹ * E * (En (Cl a r) f * En (Cl a r) g) := by
  have hE : 0 ≤ E := (norm_nonneg _).trans (hW.bd 0 0)
  have h1 := LocalForm.HI_two_L1 r hr W (two i j f g) (Cl a r) measurableSet_Ioo h (ENNReal.ofReal E) 1
    (fun x t => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hW.bd x t)) hW.supp
    (fun k hk hk' y => by
      have e : two i j f g k y = 1 := congrFun (two_other hk hk' f g) y
      have e1 : ‖two i j f g k y‖ₑ = 1 := by
        rw [e, ← ofReal_norm, norm_one, ENNReal.ofReal_one]
      exact e1.le)
    (by rw [two_fst]; exact mf) (by rw [two_snd h]; exact mg)
  rw [two_fst, two_snd h, ← ofReal_integral_norm_eq_lintegral_enorm (cl_int a r hf),
    ← ofReal_integral_norm_eq_lintegral_enorm (cl_int a r hg)] at h1
  set mf' := ∫ y in Cl a r, ‖f y‖ with hmf
  set mg' := ∫ y in Cl a r, ‖g y‖ with hmg
  have f0 : 0 ≤ mf' := integral_nonneg fun _ => norm_nonneg _
  have g0 : 0 ≤ mg' := integral_nonneg fun _ => norm_nonneg _
  have hri : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  have hG0 : 0 ≤ |(((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))⁻¹| := abs_nonneg _
  have hG1 : |(((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))⁻¹| ≤ 1 := by
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ (gap_abs h)
  rw [one_pow, mul_one, ← ENNReal.ofReal_mul hE, ← ENNReal.ofReal_mul hri, ← ENNReal.ofReal_mul hri,
    ← ENNReal.ofReal_mul (mul_nonneg hE hG0),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hE hG0) (mul_nonneg hri f0)), ← ofReal_norm] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (mul_nonneg hE hG0) (mul_nonneg hri f0)) (mul_nonneg hri g0))).1 h1
  refine h2.trans ?_
  have hsf := l1_le a hr hf
  have hsg := l1_le a hr hg
  have hs : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have h3 : mf' * mg' ≤ r * (En (Cl a r) f * En (Cl a r) g) := by
    calc mf' * mg' ≤ (Real.sqrt r * En (Cl a r) f) * (Real.sqrt r * En (Cl a r) g) :=
          mul_le_mul hsf hsg g0 (mul_nonneg (Real.sqrt_nonneg _) (En_nonneg _ _))
      _ = (Real.sqrt r * Real.sqrt r) * (En (Cl a r) f * En (Cl a r) g) := by ring
      _ = _ := by rw [hs]
  have h4 : E * |(((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))⁻¹| ≤ E := mul_le_of_le_one_right hE hG1
  have h5 : 0 ≤ r⁻¹ * r⁻¹ * (mf' * mg') := by positivity
  have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  calc E * |(((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))⁻¹| * (r⁻¹ * mf') * (r⁻¹ * mg')
      = E * |(((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))⁻¹| * (r⁻¹ * r⁻¹ * (mf' * mg')) := by ring
    _ ≤ E * (r⁻¹ * r⁻¹ * (mf' * mg')) := mul_le_mul_of_nonneg_right h4 h5
    _ ≤ E * (r⁻¹ * r⁻¹ * (r * (En (Cl a r) f * En (Cl a r) g))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (mul_nonneg hri hri)) hE
    _ = r⁻¹ * E * (r⁻¹ * r * (En (Cl a r) f * En (Cl a r) g)) := by ring
    _ = _ := by rw [hrr, one_mul]

/-! ### Linearity in the kernel -/

/-- The integrand of a form is integrable on the plane. -/
theorem form_int {a r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a r E W) {i j : Fin 4} (h : i ≠ j)
    {f g : ℝ → ℂ} (mf : Measurable f) (mg : Measurable g) (hf : MemLp f 2 (volume : Measure ℝ))
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ => W p.1 p.2 *
      (f (p.1 + ((i : ℕ) : ℝ) * p.2) * g (p.1 + ((j : ℕ) : ℝ) * p.2)))
      ((volume : Measure ℝ).prod volume) := by
  have s1 : ∀ s : ℝ, Measurable fun p : ℝ × ℝ => p.1 + s * p.2 := fun s =>
    measurable_fst.add (measurable_const.mul measurable_snd)
  have hm : Measurable fun p : ℝ × ℝ => W p.1 p.2 *
      (f (p.1 + ((i : ℕ) : ℝ) * p.2) * g (p.1 + ((j : ℕ) : ℝ) * p.2)) :=
    hW.meas.mul ((mf.comp (s1 _)).mul (mg.comp (s1 _)))
  refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
  set F : ℝ → ℝ≥0∞ := (Cl a r).indicator fun y => ‖f y‖ₑ with hF
  set G : ℝ → ℝ≥0∞ := (Cl a r).indicator fun y => ‖g y‖ₑ with hG
  have mF : Measurable F := mf.enorm.indicator measurableSet_Ioo
  have mG : Measurable G := mg.enorm.indicator measurableSet_Ioo
  have hji : ((j : ℕ) : ℝ) ≠ ((i : ℕ) : ℝ) := fun e => h (Fin.ext (by exact_mod_cast e.symm))
  have hcore := LocalForm.progression_two_L1 hji (f := fun y => ENNReal.ofReal E * F y) (g := G)
    (mF.const_mul _) mG
  rw [lintegral_prod _ hm.enorm.aemeasurable]
  have hle : ∫⁻ x, ∫⁻ t, ‖W x t * (f (x + ((i : ℕ) : ℝ) * t) * g (x + ((j : ℕ) : ℝ) * t))‖ₑ ≤
      ∫⁻ x, ∫⁻ t, ENNReal.ofReal E * F (x + ((i : ℕ) : ℝ) * t) * G (x + ((j : ℕ) : ℝ) * t) := by
    refine lintegral_mono fun x => lintegral_mono fun t => ?_
    show ‖W x t * (f (x + ((i : ℕ) : ℝ) * t) * g (x + ((j : ℕ) : ℝ) * t))‖ₑ ≤
      ENNReal.ofReal E * F (x + ((i : ℕ) : ℝ) * t) * G (x + ((j : ℕ) : ℝ) * t)
    by_cases h0 : W x t = 0
    · rw [h0, zero_mul, enorm_zero]
      exact zero_le
    · have hb : ‖W x t‖ₑ ≤ ENNReal.ofReal E := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hW.bd x t)
      rw [hF, hG, Set.indicator_of_mem (hW.supp x t h0 i), Set.indicator_of_mem (hW.supp x t h0 j),
        enorm_mul, enorm_mul, mul_assoc]
      exact mul_le_mul' hb le_rfl
  refine lt_of_le_of_lt hle (lt_of_eq_of_lt hcore ?_)
  · have fin : ∀ {u : ℝ → ℂ}, MemLp u 2 (volume : Measure ℝ) →
        ∫⁻ y, (Cl a r).indicator (fun y => ‖u y‖ₑ) y < ⊤ := by
      intro u hu
      rw [lintegral_indicator measurableSet_Ioo]
      exact hasFiniteIntegral_iff_enorm.1 (Integrable.hasFiniteIntegral (cl_int a r hu))
    show ENNReal.ofReal |(((j : ℕ) : ℝ) - ((i : ℕ) : ℝ))⁻¹| * (∫⁻ y, ENNReal.ofReal E * F y) *
      ∫⁻ y, G y < ⊤
    rw [lintegral_const_mul _ mF]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fin hf))) (fin hg)

/-- A form as an integral over the plane. -/
theorem form_prod {a r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a r E W) {i j : Fin 4} (h : i ≠ j)
    {f g : ℝ → ℂ} (mf : Measurable f) (mg : Measurable g) (hf : MemLp f 2 (volume : Measure ℝ))
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    LocalForm.HI r W (two i j f g) = (((r ^ 2)⁻¹ : ℝ) : ℂ) *
      ∫ p : ℝ × ℝ, W p.1 p.2 * (f (p.1 + ((i : ℕ) : ℝ) * p.2) * g (p.1 + ((j : ℕ) : ℝ) * p.2))
        ∂((volume : Measure ℝ).prod volume) := by
  rw [form_two h f g, integral_prod _ (form_int hW h mf mg hf hg)]

/-- **Linearity.** -/
theorem form_sum {a r : ℝ} {ι : Type*} (T : Finset ι) (c : ι → ℂ) {W : ι → ℝ → ℝ → ℂ} {E : ι → ℝ}
    (hW : ∀ s ∈ T, Ker a r (E s) (W s)) {i j : Fin 4} (h : i ≠ j) {f g : ℝ → ℂ} (mf : Measurable f)
    (mg : Measurable g) (hf : MemLp f 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ)) :
    LocalForm.HI r (fun x t => ∑ s ∈ T, c s * W s x t) (two i j f g) =
      ∑ s ∈ T, c s * LocalForm.HI r (W s) (two i j f g) := by
  have hK : Ker a r (∑ s ∈ T, ‖c s‖ * E s) fun x t => ∑ s ∈ T, c s * W s x t :=
    { meas := Finset.measurable_fun_sum T fun s hs => (hW s hs).meas.const_mul (c s)
      bd := fun x t => (norm_sum_le _ _).trans (sum_le_sum fun s hs => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hW s hs).bd x t) (norm_nonneg _))
      supp := fun x t h0 k => by
        obtain ⟨s, hs, h1⟩ := exists_ne_zero_of_sum_ne_zero h0
        exact (hW s hs).supp x t (right_ne_zero_of_mul h1) k }
  have hr : ∑ s ∈ T, c s * LocalForm.HI r (W s) (two i j f g) =
      ∑ s ∈ T, c s * ((((r ^ 2)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, W s p.1 p.2 *
        (f (p.1 + ((i : ℕ) : ℝ) * p.2) * g (p.1 + ((j : ℕ) : ℝ) * p.2))
          ∂((volume : Measure ℝ).prod volume)) :=
    sum_congr rfl fun s hs => congrArg (fun u => c s * u) (form_prod (hW s hs) h mf mg hf hg)
  rw [form_prod hK h mf mg hf hg, hr]
  have e : ∀ p : ℝ × ℝ, (∑ s ∈ T, c s * W s p.1 p.2) *
      (f (p.1 + ((i : ℕ) : ℝ) * p.2) * g (p.1 + ((j : ℕ) : ℝ) * p.2)) =
      ∑ s ∈ T, c s * (W s p.1 p.2 *
        (f (p.1 + ((i : ℕ) : ℝ) * p.2) * g (p.1 + ((j : ℕ) : ℝ) * p.2))) := by
    intro p
    rw [sum_mul]
    exact sum_congr rfl fun s _ => mul_assoc _ _ _
  rw [integral_congr_ae (ae_of_all _ e),
    integral_finsetSum T fun s hs => (form_int (hW s hs) h mf mg hf hg).const_mul (c s), mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_const_mul]
  ring

/-- Two kernels. -/
theorem form_add {a r E E' : ℝ} {W W' : ℝ → ℝ → ℂ} (hW : Ker a r E W) (hW' : Ker a r E' W')
    {i j : Fin 4} (h : i ≠ j) {f g : ℝ → ℂ} (mf : Measurable f) (mg : Measurable g)
    (hf : MemLp f 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ)) :
    LocalForm.HI r (fun x t => W x t + W' x t) (two i j f g) =
      LocalForm.HI r W (two i j f g) + LocalForm.HI r W' (two i j f g) := by
  have hK : Ker a r (E + E') fun x t => W x t + W' x t :=
    { meas := hW.meas.add hW'.meas
      bd := fun x t => (norm_add_le _ _).trans (add_le_add (hW.bd x t) (hW'.bd x t))
      supp := fun x t h0 k => by
        by_cases h1 : W x t = 0
        · refine hW'.supp x t (fun h2 => h0 ?_) k
          rw [h1, h2, add_zero]
        · exact hW.supp x t h1 k }
  rw [form_prod hK h mf mg hf hg, form_prod hW h mf mg hf hg, form_prod hW' h mf mg hf hg, ← mul_add,
    ← integral_add (form_int hW h mf mg hf hg) (form_int hW' h mf mg hf hg)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun p => add_mul _ _ _)

/-! ### Kernels of the class `SK` times bounded functions -/

theorem SK.time {a r c D : ℝ} {w : ℝ → ℝ → ℂ} (hw : SK a r c D w) (hr : 0 < r) (hc : 0 < c) {x t : ℝ}
    (h : w x t ≠ 0) : |t| ≤ r := by
  have h0 := hw.supp x t h 0
  have h1 := hw.supp x t h 1
  have e0 : x + (((0 : Fin 4) : ℕ) : ℝ) * t = x := by
    rw [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  have e1 : x + (((1 : Fin 4) : ℕ) : ℝ) * t = x + t := by
    have h2 : (((1 : Fin 4) : ℕ) : ℝ) = 1 := by
      show ((1 : ℕ) : ℝ) = 1
      exact Nat.cast_one
    rw [h2, one_mul]
  rw [e0] at h0
  rw [e1] at h1
  have := mul_pos hc hr
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- `w(x,t) q(t)` with `|q| ≤ E` for `|t| ≤ r`. -/
theorem SK.ker {a r c D : ℝ} {w : ℝ → ℝ → ℂ} (hw : SK a r c D w) (hr : 0 < r) (hc : 0 < c) {q : ℝ → ℂ}
    (mq : Measurable q) {E : ℝ} (hE : 0 ≤ E) (hq : ∀ t, |t| ≤ r → ‖q t‖ ≤ E) :
    Ker a r (D * E) fun x t => w x t * q t where
  meas := (hw.smooth 0).continuous.measurable.mul (mq.comp measurable_snd)
  bd := fun x t => by
    have hD := hw.D_nonneg
    by_cases h : w x t = 0
    · rw [h, zero_mul, norm_zero]
      exact mul_nonneg hD hE
    · have h1 := hw.bd [] (fun _ h => absurd h List.not_mem_nil) (by simp) (x, t)
      rw [List.length_nil, pow_zero, mul_one] at h1
      rw [norm_mul]
      exact mul_le_mul h1 (hq t (hw.time hr hc h)) (norm_nonneg _) hD
  supp := fun x t h j => by
    have h1 := hw.supp x t (left_ne_zero_of_mul h) j
    have := mul_pos hc hr
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem ee_quad_meas (lam γ : ℝ) : Measurable fun t : ℝ => ee (lam * t ^ 2) * ee (γ * t) :=
  ((ee_continuous.comp (continuous_const.mul (continuous_id.pow 2))).mul
    (ee_continuous.comp (continuous_const.mul continuous_id))).measurable

theorem ee_lin_meas (γ : ℝ) : Measurable fun t : ℝ => ee (γ * t) :=
  (ee_continuous.comp (continuous_const.mul continuous_id)).measurable

/-! ### Sums over depths -/

variable {κ : Type*}

/-- **Cauchy–Schwarz at each depth.** -/
theorem depth_sum {N : Finset ℤ} {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {X Y : ℝ} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (hF : DepE N J S X F)
    (hG : DepE N J S Y G) {T : ℤ → κ → ℝ} {b : ℤ → ℝ} (hb : ∀ n ∈ N, 0 ≤ b n)
    (h : ∀ n ∈ N, ∀ k ∈ J n, T n k ≤ b n * (En (S n k) (fun y => F n k y) *
      En (S n k) fun y => G n k y)) :
    ∑ n ∈ N, ∑ k ∈ J n, T n k ≤ (∑ n ∈ N, b n) * (X * Y) := by
  rw [sum_mul]
  refine sum_le_sum fun n hn => (sum_le_sum (h n hn)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hb n hn)
  have hcs := cs_rows (J n) (w := fun _ => 1) (x := fun k => En (S n k) fun y => F n k y)
    (y := fun k => En (S n k) fun y => G n k y) (fun _ => zero_le_one) (fun _ => En_nonneg _ _)
    (fun _ => En_nonneg _ _) hX hY
    (by
      exact le_trans (le_of_eq (sum_congr rfl fun k _ => (one_mul _).trans (En_sq _ _))) (hF n hn))
    (by
      exact le_trans (le_of_eq (sum_congr rfl fun k _ => (one_mul _).trans (En_sq _ _))) (hG n hn))
  exact le_trans (le_of_eq (sum_congr rfl fun k _ => (one_mul _).symm)) hcs

/-- Adding three bounds over all intervals. -/
theorem three_sum (N : Finset ℤ) (J : ℤ → Finset κ) {u a b e : ℤ → κ → ℝ} {α : ℝ}
    (h : ∀ n ∈ N, ∀ k ∈ J n, u n k ≤ α * a n k + b n k + e n k) :
    ∑ n ∈ N, ∑ k ∈ J n, u n k ≤ α * (∑ n ∈ N, ∑ k ∈ J n, a n k) + (∑ n ∈ N, ∑ k ∈ J n, b n k) +
      ∑ n ∈ N, ∑ k ∈ J n, e n k := by
  refine (sum_le_sum fun n hn => sum_le_sum (h n hn)).trans (le_of_eq ?_)
  simp only [mul_sum, sum_add_distrib]

/-- The height-bin factor is nonnegative. -/
theorem hb_nonneg (I : Type) [Fintype I] (H : ℕ) :
    0 ≤ ((Fintype.card I : ℝ) + 1) * (Real.logb 2 (Tiny.sepC (Option I) H) + 2) := by
  have hs1 : 1 ≤ Tiny.sepC (Option I) H := by
    unfold Tiny.sepC
    exact le_add_of_nonneg_left (by positivity)
  have hlog : 0 ≤ Real.logb 2 (Tiny.sepC (Option I) H) := Real.logb_nonneg (by norm_num) hs1
  positivity

/-- Elements of `L²` have measurable representatives. -/
theorem lp_meas (F : Lp ℂ 2 (volume : Measure ℝ)) : Measurable fun y => F y :=
  (Lp.stronglyMeasurable F).measurable

/-- **Small factors.**  At scale `n` the kernel is multiplied by a function of `t` of size `η n`. -/
theorem small_sum {c : ℝ} (hc : 0 < c) {N : Finset ℤ} {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n)
    {J : ℤ → Finset κ} {a : ℤ → κ → ℝ} {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ} (hD : 0 ≤ D)
    (hw : ∀ n k, SK (a n k) (q n) c D (w n k)) {i j : Fin 4} (hij : i ≠ j) {η : ℤ → ℝ}
    (hη : ∀ n ∈ N, 0 ≤ η n) {e : ℤ → κ → ℝ → ℂ} (me : ∀ n k, Measurable (e n k))
    (he : ∀ n ∈ N, ∀ k ∈ J n, ∀ t, |t| ≤ q n → ‖e n k t‖ ≤ η n)
    {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hF : DepE N J (fun n k => Cl (a n k) (q n)) X F)
    (hG : DepE N J (fun n k => Cl (a n k) (q n)) Y G) :
    ∑ n ∈ N, ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n k x t * e n k t)
      (two i j (fun y => F n k y) fun y => G n k y)‖ ≤ D * (∑ n ∈ N, η n) * (X * Y) := by
  rw [mul_sum]
  refine depth_sum hX hY hF hG (fun n hn => mul_nonneg hD (hη n hn)) fun n hn k hk => ?_
  have h1 := abs_form (hq0 n) ((hw n k).ker (hq0 n) hc (me n k) (hη n hn) (he n hn k hk)) hij
    (lp_meas (F n k)) (lp_meas (G n k)) (Lp.memLp (F n k)) (Lp.memLp (G n k))
  refine (mul_le_mul_of_nonneg_left h1 (hq0 n).le).trans (le_of_eq ?_)
  have h2 : q n * (q n)⁻¹ = 1 := mul_inv_cancel₀ (hq0 n).ne'
  calc q n * ((q n)⁻¹ * (D * η n) * (En (Cl (a n k) (q n)) (fun y => F n k y) *
        En (Cl (a n k) (q n)) fun y => G n k y)) =
      q n * (q n)⁻¹ * (D * η n * (En (Cl (a n k) (q n)) (fun y => F n k y) *
        En (Cl (a n k) (q n)) fun y => G n k y)) := by ring
    _ = _ := by rw [h2, one_mul]

/-! ### The scales of one quadratic coefficient -/

/-- **A geometric sum over scales.** -/
theorem scale_geom {b : ℤ → ℝ} (hb0 : ∀ n, 0 ≤ b n) (hb : ∀ n, b (n + 1) ≤ b n / 2) (N : Finset ℤ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ n ∈ N, b n ≤ M) : ∑ n ∈ N, b n ≤ 4 * M := by
  rcases N.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    linarith
  set n₀ := N.min' hne with hn₀
  have hdec : ∀ m : ℕ, b (n₀ + m) ≤ M * (1 / 2) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, add_zero, pow_zero, mul_one]
      exact h n₀ (N.min'_mem hne)
    | succ m ih =>
      have e : n₀ + ((m + 1 : ℕ) : ℤ) = n₀ + (m : ℤ) + 1 := by
        push_cast
        ring
      rw [e, pow_succ]
      refine (hb _).trans ?_
      linarith
  have h1 : ∀ n ∈ N, b n ≤ M * (1 / 2) ^ (n - n₀).natAbs := by
    intro n hn
    have h2 : n₀ ≤ n := N.min'_le n hn
    have e : n = n₀ + ((n - n₀).natAbs : ℤ) := by omega
    calc b n = b (n₀ + ((n - n₀).natAbs : ℤ)) := by rw [← e]
      _ ≤ _ := hdec _
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h3 := int_geom (N.image fun n => n - n₀)
  have hinj : ∀ x y : ℤ, x - n₀ = y - n₀ → x = y := fun x y hxy => by omega
  rw [sum_image fun x _ y _ hxy => hinj x y hxy] at h3
  calc M * ∑ n ∈ N, (1 / 2 : ℝ) ^ (n - n₀).natAbs ≤ M * 4 := mul_le_mul_of_nonneg_left h3 hM
    _ = 4 * M := mul_comm _ _

/-! ### One frequency pair -/

/-- The scale sum of `scale_sum_seq` for elements of `L²`. -/
theorem scale_sum_lp [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {I : Type} [Fintype I] {H : ℕ}, 1 ≤ H → ∀ (Θ : I → ℝ) {N : Finset ℤ} {q : ℤ → ℝ},
      (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) → ∀ {C : ℤ → Finset ℝ} {J : ℤ → Finset κ}
      {a : ℤ → κ → ℝ}, (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      (∀ n ∈ N, ∀ ν ∈ C n, ∃ b : I → ℚ, Cramer.VH H b ∧ ν = Tiny.ev Θ b) →
      (∀ n ∈ N, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → 3 * (q n)⁻¹ ≤ |x - y|) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      ∀ {i j : Fin 4}, i ≠ j → ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X →
      0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) X F →
      Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
        ∑ n ∈ N, ∑ ν ∈ C n, ∑ k ∈ J n, q n *
          ‖LocalForm.HI (q n) (fun x t => w n k x t * ee (ν * t))
            (two i j (fun y => F n k y) fun y => G n k y)‖ ≤
            C₁ * D * (((Fintype.card I : ℝ) + 1) * (Real.logb 2 (Tiny.sepC (Option I) H) + 2)) *
              (X * Y) := by
  obtain ⟨C₁, h0, h1⟩ := scale_sum_seq (κ := κ) hc hc2
  refine ⟨C₁, h0, ?_⟩
  intro I _ H hH Θ N q hq0 hq C J a hdis hC hsep D w hD hw i j hij F G X Y hX hY hF hG
  have e : ∀ F : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ),
      (fun n k => (Lp.memLp (F n k)).toLp (fun y => F n k y)) = F := by
    intro F
    funext n k
    exact Lp.toLp_coeFn _ _
  exact h1 hH Θ hq0 hq hdis hC hsep hD (w := fun n _ k => w n k) (fun n _ k => hw n k) hij
    (f := fun n k y => F n k y) (g := fun n k y => G n k y)
    (fun n k => lp_meas (F n k)) (fun n k => lp_meas (G n k)) (fun n k => Lp.memLp (F n k))
    (fun n k => Lp.memLp (G n k)) hX hY (by
      show Adm N q J _ X fun n k => (Lp.memLp (F n k)).toLp (fun y => F n k y)
      rw [e F]
      exact hF) (by
      show Adm N q J _ Y fun n k => (Lp.memLp (G n k)).toLp (fun y => G n k y)
      rw [e G]
      exact hG)

/-- **One frequency pair**, uniformly in the pair: `e(λt² + γt)` over scales with `|λ| r² ≤ M`. -/
theorem one_pair [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
    ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∀ {J : ℤ → Finset κ} {a : ℤ → κ → ℝ},
      (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      ∀ {i j : Fin 4}, i ≠ j → ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X →
      0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) X F →
      Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
      DepE N J (fun n k => Cl (a n k) (q n)) X F → DepE N J (fun n k => Cl (a n k) (q n)) Y G →
      ∀ (lam γ : ℝ) {M : ℝ}, 0 ≤ M → (∀ n ∈ N, |lam| * q n ^ 2 ≤ M) →
        ∑ n ∈ N, ∑ k ∈ J n, q n *
          ‖LocalForm.HI (q n) (fun x t => w n k x t * (ee (lam * t ^ 2) * ee (γ * t)))
            (two i j (fun y => F n k y) fun y => G n k y)‖ ≤ C₂ * (1 + M) * D * (X * Y) := by
  obtain ⟨C₁, h0, h1⟩ := scale_sum_lp (κ := κ) hc hc2
  set L := ((Fintype.card Unit : ℝ) + 1) * (Real.logb 2 (Tiny.sepC (Option Unit) 1) + 2) with hL
  have hL0 : 0 ≤ L := hb_nonneg Unit 1
  have hπ := Real.pi_pos
  refine ⟨C₁ * L + 8 * Real.pi, by positivity, ?_⟩
  intro N q hq0 hq J a hdis D w hD hw i j hij F G X Y hX hY hF hG hF' hG' lam γ M hM hlam
  -- the linear part
  have hlin := h1 (I := Unit) (H := 1) le_rfl (fun _ => γ) hq0 hq (C := fun _ => {γ}) (J := J) hdis
    (fun n _ ν hν => ⟨fun _ => 1, fun _ => ⟨1, 1, one_pos, le_rfl, by norm_num, by norm_num⟩, by
      rw [mem_singleton.1 hν]
      show γ = ∑ _i : Unit, ((1 : ℚ) : ℝ) * γ
      rw [Fintype.sum_unique, Rat.cast_one, one_mul]⟩)
    (fun n _ x hx y hy hxy => absurd ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm) hxy)
    hD hw hij hX hY hF hG
  simp only [sum_singleton] at hlin
  -- the quadratic part
  have hb : ∑ n ∈ N, |lam| * q n ^ 2 ≤ 4 * M := by
    refine scale_geom (b := fun n => |lam| * q n ^ 2) (fun n => by positivity) (fun n => ?_) N hM hlam
    have h2 : q (n + 1) ^ 2 ≤ (q n / 2) ^ 2 := pow_le_pow_left₀ (hq0 _).le (hq n) 2
    have h3 : 0 ≤ |lam| * q n ^ 2 := by positivity
    calc |lam| * q (n + 1) ^ 2 ≤ |lam| * (q n / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |lam| * q n ^ 2 / 4 := by ring
      _ ≤ |lam| * q n ^ 2 / 2 := by linarith
  have mq : Measurable fun t : ℝ => (ee (lam * t ^ 2) - 1) * ee (γ * t) :=
    (((ee_continuous.comp (continuous_const.mul (continuous_id.pow 2))).sub continuous_const).mul
      (ee_continuous.comp (continuous_const.mul continuous_id))).measurable
  have hqb : ∀ n t, |t| ≤ q n → ‖(ee (lam * t ^ 2) - 1) * ee (γ * t)‖ ≤
      2 * Real.pi * (|lam| * q n ^ 2) := by
    intro n t ht
    rw [norm_mul, ee_norm, mul_one]
    refine (ee_sub_one _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hquad := small_sum hc hq0 hD hw hij (η := fun n => 2 * Real.pi * (|lam| * q n ^ 2))
    (fun n _ => by positivity) (e := fun _ _ t => (ee (lam * t ^ 2) - 1) * ee (γ * t))
    (fun _ _ => mq) (fun n _ k _ t ht => hqb n t ht) hX hY hF' hG'
  -- together
  have hsplit : ∀ n ∈ N, ∀ k ∈ J n, q n *
      ‖LocalForm.HI (q n) (fun x t => w n k x t * (ee (lam * t ^ 2) * ee (γ * t)))
        (two i j (fun y => F n k y) fun y => G n k y)‖ ≤
      q n * ‖LocalForm.HI (q n) (fun x t => w n k x t * ee (γ * t))
        (two i j (fun y => F n k y) fun y => G n k y)‖ +
      q n * ‖LocalForm.HI (q n) (fun x t => w n k x t * ((ee (lam * t ^ 2) - 1) * ee (γ * t)))
        (two i j (fun y => F n k y) fun y => G n k y)‖ := by
    intro n _ k _
    have k1 := (hw n k).ker (hq0 n) hc (ee_lin_meas γ) zero_le_one fun t _ => (ee_norm _).le
    have k2 := (hw n k).ker (hq0 n) hc mq (by positivity : 0 ≤ 2 * Real.pi * (|lam| * q n ^ 2))
      (hqb n)
    have e : (fun x t => w n k x t * (ee (lam * t ^ 2) * ee (γ * t))) = fun x t =>
        w n k x t * ee (γ * t) + w n k x t * ((ee (lam * t ^ 2) - 1) * ee (γ * t)) := by
      funext x t
      ring
    rw [e, form_add k1 k2 hij (lp_meas (F n k)) (lp_meas (G n k)) (Lp.memLp (F n k))
      (Lp.memLp (G n k)), ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hq0 n).le
  refine (sum_le_sum fun n hn => sum_le_sum fun k hk => hsplit n hn k hk).trans ?_
  simp only [sum_add_distrib]
  refine (add_le_add hlin hquad).trans ?_
  rw [← mul_sum]
  have hXY : 0 ≤ X * Y := mul_nonneg hX hY
  have h4 : D * (2 * Real.pi * ∑ n ∈ N, |lam| * q n ^ 2) ≤ D * (2 * Real.pi * (4 * M)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) hD
  have h5 := mul_le_mul_of_nonneg_right h4 hXY
  have h6 : 0 ≤ C₁ * L * M * D * (X * Y) := by positivity
  have h7 : 0 ≤ 8 * Real.pi * D * (X * Y) := by positivity
  calc C₁ * D * L * (X * Y) + D * (2 * Real.pi * ∑ n ∈ N, |lam| * q n ^ 2) * (X * Y)
      ≤ C₁ * D * L * (X * Y) + D * (2 * Real.pi * (4 * M)) * (X * Y) := add_le_add le_rfl h5
    _ ≤ C₁ * D * L * (X * Y) + D * (2 * Real.pi * (4 * M)) * (X * Y) +
        (C₁ * L * M * D * (X * Y) + 8 * Real.pi * D * (X * Y)) := by linarith
    _ = (C₁ * L + 8 * Real.pi) * (1 + M) * D * (X * Y) := by ring

/-- **The pooled tail in the scale-sum norm** (p. 30).  The coefficients may depend on the scale and
the interval; only their absolute envelope enters. -/
theorem tail_sum [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
    ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∀ {J : ℤ → Finset κ} {a : ℤ → κ → ℝ},
      (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      ∀ {i j : Fin 4}, i ≠ j → ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X →
      0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) X F →
      Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
      DepE N J (fun n k => Cl (a n k) (q n)) X F → DepE N J (fun n k => Cl (a n k) (q n)) Y G →
      ∀ {ι : Type} (T : Finset ι) (lam γ : ι → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ s ∈ T, ∀ n ∈ N, |lam s| * q n ^ 2 ≤ M) → ∀ (z : ℤ → κ → ι → ℂ) {zb : ι → ℝ},
      (∀ s ∈ T, 0 ≤ zb s) → (∀ n ∈ N, ∀ k ∈ J n, ∀ s ∈ T, ‖z n k s‖ ≤ zb s) →
        ∑ n ∈ N, ∑ k ∈ J n, q n *
          ‖LocalForm.HI (q n) (fun x t => w n k x t *
            ∑ s ∈ T, z n k s * (ee (lam s * t ^ 2) * ee (γ s * t)))
            (two i j (fun y => F n k y) fun y => G n k y)‖ ≤
              C₂ * (1 + M) * D * (∑ s ∈ T, zb s) * (X * Y) := by
  obtain ⟨C₂, h0, h1⟩ := one_pair (κ := κ) hc hc2
  refine ⟨C₂, h0, ?_⟩
  intro N q hq0 hq J a hdis D w hD hw i j hij F G X Y hX hY hF hG hF' hG' ι T lam γ M hM hlam z zb hzb hz
  set A : ℤ → κ → ι → ℝ := fun n k s => q n *
    ‖LocalForm.HI (q n) (fun x t => w n k x t * (ee (lam s * t ^ 2) * ee (γ s * t)))
      (two i j (fun y => F n k y) fun y => G n k y)‖ with hA
  have hpt : ∀ n ∈ N, ∀ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n k x t *
      ∑ s ∈ T, z n k s * (ee (lam s * t ^ 2) * ee (γ s * t)))
      (two i j (fun y => F n k y) fun y => G n k y)‖ ≤ ∑ s ∈ T, zb s * A n k s := by
    intro n hn k hk
    have hq := (hq0 n).le
    have k1 : ∀ s ∈ T, Ker (a n k) (q n) (D * 1)
        fun x t => w n k x t * (ee (lam s * t ^ 2) * ee (γ s * t)) := fun s _ =>
      (hw n k).ker (hq0 n) hc (ee_quad_meas (lam s) (γ s)) zero_le_one fun t _ => by
        rw [norm_mul, ee_norm, ee_norm, one_mul]
    have e : (fun x t => w n k x t * ∑ s ∈ T, z n k s * (ee (lam s * t ^ 2) * ee (γ s * t))) =
        fun x t => ∑ s ∈ T, z n k s * (w n k x t * (ee (lam s * t ^ 2) * ee (γ s * t))) := by
      funext x t
      rw [mul_sum]
      exact sum_congr rfl fun s _ => mul_left_comm _ _ _
    rw [e, form_sum T (z n k) k1 hij (lp_meas (F n k)) (lp_meas (G n k)) (Lp.memLp (F n k))
      (Lp.memLp (G n k))]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hz n hn k hk s hs) (mul_nonneg hq (norm_nonneg _))
  refine (sum_le_sum fun n hn => sum_le_sum fun k hk => hpt n hn k hk).trans ?_
  have hswap : ∑ n ∈ N, ∑ k ∈ J n, ∑ s ∈ T, zb s * A n k s =
      ∑ s ∈ T, zb s * ∑ n ∈ N, ∑ k ∈ J n, A n k s := by
    have e1 : ∀ n ∈ N, ∑ k ∈ J n, ∑ s ∈ T, zb s * A n k s = ∑ s ∈ T, ∑ k ∈ J n, zb s * A n k s :=
      fun n _ => sum_comm
    rw [sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun n _ => (mul_sum _ _ _).symm
  rw [hswap]
  have h2 : ∀ s ∈ T, zb s * ∑ n ∈ N, ∑ k ∈ J n, A n k s ≤ zb s * (C₂ * (1 + M) * D * (X * Y)) :=
    fun s hs => mul_le_mul_of_nonneg_left
      (h1 hq0 hq hdis hD hw hij hX hY hF hG hF' hG' (lam s) (γ s) hM (hlam s hs)) (hzb s hs)
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [← sum_mul]
  ring

/-! ### The assembly -/

/-- **Lemma 5.1, from the decomposition of `Q`.**  The scales `N` split into the ordinary ones and the
exceptional ones `Ex`.  The function `Q n` may depend on the scale.  At an ordinary
scale `n`, for `|t| ≤ q n`, `Q n t = ∑_{ν ∈ C n} A n ν e(νt) + ∑_{s ∈ T} z n s e(λ_s t² + γ_s t) + R n t`:
clumps with separated representatives of bounded height and `|A n ν| ≤ α`, a tail with envelope `zb`,
and a remainder of size `η n`.  At an exceptional scale the single-scale bound with constant `β` holds
(first part of Lemma 4.6).  Then the absolute scale sum is at most
`(C (α L + (1 + M) ∑ zb) D + D ∑ η + β |Ex|) X Y`. -/
theorem lemma_5_1_assembled [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
    ∀ {I : Type} [Fintype I] {H : ℕ}, 1 ≤ H → ∀ (Θ : I → ℝ) {N Ex : Finset ℤ} {q : ℤ → ℝ},
      Disjoint N Ex → (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∀ {C : ℤ → Finset ℝ} {J : ℤ → Finset κ} {a : ℤ → κ → ℝ},
      (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      (∀ n ∈ N, ∀ ν ∈ C n, ∃ b : I → ℚ, Cramer.VH H b ∧ ν = Tiny.ev Θ b) →
      (∀ n ∈ N, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → 3 * (q n)⁻¹ ≤ |x - y|) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      ∀ {i j : Fin 4}, i ≠ j → ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X →
      0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) X F →
      Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
      DepE (N ∪ Ex) J (fun n k => Cl (a n k) (q n)) X F →
      DepE (N ∪ Ex) J (fun n k => Cl (a n k) (q n)) Y G →
      ∀ {ι : Type} (T : Finset ι) (lam γ : ι → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ s ∈ T, ∀ n ∈ N, |lam s| * q n ^ 2 ≤ M) → ∀ (z : ℤ → ι → ℂ) {zb : ι → ℝ},
      (∀ s ∈ T, 0 ≤ zb s) → (∀ n ∈ N, ∀ s ∈ T, ‖z n s‖ ≤ zb s) →
      ∀ (A : ℤ → ℝ → ℂ) {α : ℝ}, 0 ≤ α → (∀ n ∈ N, ∀ ν ∈ C n, ‖A n ν‖ ≤ α) →
      ∀ {R : ℤ → ℝ → ℂ}, (∀ n, Measurable (R n)) → ∀ {η : ℤ → ℝ}, (∀ n ∈ N, 0 ≤ η n) →
      (∀ n ∈ N, ∀ t, |t| ≤ q n → ‖R n t‖ ≤ η n) → ∀ {Q : ℤ → ℝ → ℂ},
      (∀ n ∈ N, ∀ t, |t| ≤ q n → Q n t = (∑ ν ∈ C n, A n ν * ee (ν * t)) +
        (∑ s ∈ T, z n s * (ee (lam s * t ^ 2) * ee (γ s * t))) + R n t) →
      ∀ {β : ℝ}, 0 ≤ β → (∀ n ∈ Ex, ∀ k ∈ J n, q n * ‖LocalForm.HI (q n)
        (fun x t => w n k x t * Q n t) (two i j (fun y => F n k y) fun y => G n k y)‖ ≤
          β * (En (Cl (a n k) (q n)) (fun y => F n k y) * En (Cl (a n k) (q n)) fun y => G n k y)) →
        ∑ n ∈ N ∪ Ex, ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n k x t * Q n t)
          (two i j (fun y => F n k y) fun y => G n k y)‖ ≤
          (C₃ * D * (α * (((Fintype.card I : ℝ) + 1) *
              (Real.logb 2 (Tiny.sepC (Option I) H) + 2)) + (1 + M) * ∑ s ∈ T, zb s) +
            D * (∑ n ∈ N, η n) + β * (Ex.card : ℝ)) * (X * Y) := by
  obtain ⟨C₁, c0, h1⟩ := scale_sum_lp (κ := κ) hc hc2
  obtain ⟨C₂, c0', h2⟩ := tail_sum (κ := κ) hc hc2
  refine ⟨C₁ + C₂, add_nonneg c0 c0', ?_⟩
  intro I _ H hH Θ N Ex q hNE hq0 hq C J a hdis hC hsep D w hD hw i j hij F G X Y hX hY hF hG hFd hGd ι T
    lam γ M hM hlam z zb hzb hz A α hα hA R mR η hη hR Q hQ β hβ hEx
  have hFN : DepE N J (fun n k => Cl (a n k) (q n)) X F := fun n hn => hFd n (mem_union_left _ hn)
  have hGN : DepE N J (fun n k => Cl (a n k) (q n)) Y G := fun n hn => hGd n (mem_union_left _ hn)
  have hFE : DepE Ex J (fun n k => Cl (a n k) (q n)) X F := fun n hn => hFd n (mem_union_right _ hn)
  have hGE : DepE Ex J (fun n k => Cl (a n k) (q n)) Y G := fun n hn => hGd n (mem_union_right _ hn)
  set L := ((Fintype.card I : ℝ) + 1) * (Real.logb 2 (Tiny.sepC (Option I) H) + 2) with hL
  have hXY : 0 ≤ X * Y := mul_nonneg hX hY
  -- the exceptional scales
  have hexc := depth_sum hX hY hFE hGE (b := fun _ => β) (fun _ _ => hβ) hEx
  rw [sum_const, nsmul_eq_mul] at hexc
  -- the three parts at the ordinary scales
  have hmain := h1 hH Θ hq0 hq hdis hC hsep hD hw hij hX hY hF hG
  have htail := h2 hq0 hq hdis hD hw hij hX hY hF hG hFN hGN T lam γ hM hlam (fun n _ s => z n s) hzb
    fun n hn _ _ s hs => hz n hn s hs
  have hrem := small_sum hc hq0 hD hw hij hη (e := fun n _ => R n) (fun n _ => mR n)
    (fun n hn _ _ => hR n hn) hX hY hFN hGN
  have hsplit : ∀ n ∈ N, ∀ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n k x t * Q n t)
      (two i j (fun y => F n k y) fun y => G n k y)‖ ≤
      α * (∑ ν ∈ C n, q n * ‖LocalForm.HI (q n) (fun x t => w n k x t * ee (ν * t))
        (two i j (fun y => F n k y) fun y => G n k y)‖) +
      q n * ‖LocalForm.HI (q n) (fun x t => w n k x t *
        ∑ s ∈ T, z n s * (ee (lam s * t ^ 2) * ee (γ s * t)))
        (two i j (fun y => F n k y) fun y => G n k y)‖ +
      q n * ‖LocalForm.HI (q n) (fun x t => w n k x t * R n t)
        (two i j (fun y => F n k y) fun y => G n k y)‖ := by
    intro n hn k _
    have hqn := (hq0 n).le
    have m1 := lp_meas (F n k)
    have m2 := lp_meas (G n k)
    have l1 := Lp.memLp (F n k)
    have l2 := Lp.memLp (G n k)
    -- the kernels
    have kν : ∀ ν ∈ C n, Ker (a n k) (q n) (D * 1) fun x t => w n k x t * ee (ν * t) := fun ν _ =>
      (hw n k).ker (hq0 n) hc (ee_lin_meas ν) zero_le_one fun t _ => (ee_norm _).le
    have ka : Ker (a n k) (q n) (D * ∑ ν ∈ C n, ‖A n ν‖)
        fun x t => w n k x t * ∑ ν ∈ C n, A n ν * ee (ν * t) :=
      (hw n k).ker (hq0 n) hc (Finset.measurable_fun_sum _ fun ν _ => (ee_lin_meas ν).const_mul _)
        (sum_nonneg fun ν _ => norm_nonneg _) fun t _ => (norm_sum_le _ _).trans
          (sum_le_sum fun ν _ => by rw [norm_mul, ee_norm, mul_one])
    have kt : Ker (a n k) (q n) (D * ∑ s ∈ T, ‖z n s‖)
        fun x t => w n k x t * ∑ s ∈ T, z n s * (ee (lam s * t ^ 2) * ee (γ s * t)) :=
      (hw n k).ker (hq0 n) hc
        (Finset.measurable_fun_sum _ fun s _ => (ee_quad_meas (lam s) (γ s)).const_mul _)
        (sum_nonneg fun s _ => norm_nonneg _) fun t _ => (norm_sum_le _ _).trans
          (sum_le_sum fun s _ => by rw [norm_mul, norm_mul, ee_norm, ee_norm, mul_one, mul_one])
    have kr := (hw n k).ker (hq0 n) hc (mR n) (hη n hn) (hR n hn)
    have kat : Ker (a n k) (q n) (D * (∑ ν ∈ C n, ‖A n ν‖) + D * ∑ s ∈ T, ‖z n s‖)
        fun x t => w n k x t * (∑ ν ∈ C n, A n ν * ee (ν * t)) +
          w n k x t * ∑ s ∈ T, z n s * (ee (lam s * t ^ 2) * ee (γ s * t)) :=
      { meas := ka.meas.add kt.meas
        bd := fun x t => (norm_add_le _ _).trans (add_le_add (ka.bd x t) (kt.bd x t))
        supp := fun x t h0 l => by
          by_cases h3 : w n k x t = 0
          · exact absurd (show w n k x t * (∑ ν ∈ C n, A n ν * ee (ν * t)) + w n k x t *
              (∑ s ∈ T, z n s * (ee (lam s * t ^ 2) * ee (γ s * t))) = 0 by
              rw [h3, zero_mul, zero_mul, add_zero]) h0
          · have h4 := (hw n k).supp x t h3 l
            have h5 := mul_pos hc (hq0 n)
            exact ⟨by linarith [h4.1], by linarith [h4.2]⟩ }
    have e : (fun x t => w n k x t * Q n t) = fun x t =>
        (w n k x t * (∑ ν ∈ C n, A n ν * ee (ν * t)) +
          w n k x t * ∑ s ∈ T, z n s * (ee (lam s * t ^ 2) * ee (γ s * t))) + w n k x t * R n t := by
      funext x t
      by_cases h3 : w n k x t = 0
      · rw [h3]
        ring
      · rw [hQ n hn t ((hw n k).time (hq0 n) hc h3)]
        ring
    have e' : (fun x t => w n k x t * ∑ ν ∈ C n, A n ν * ee (ν * t)) =
        fun x t => ∑ ν ∈ C n, A n ν * (w n k x t * ee (ν * t)) := by
      funext x t
      rw [mul_sum]
      exact sum_congr rfl fun ν _ => mul_left_comm _ _ _
    rw [e, form_add kat kr hij m1 m2 l1 l2, form_add ka kt hij m1 m2 l1 l2, e',
      form_sum (C n) (A n) kν hij m1 m2 l1 l2]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
      hqn).trans ?_
    rw [mul_add, mul_add]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hqn).trans ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun ν hν => ?_
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hA n hn ν hν) (mul_nonneg hqn (norm_nonneg _))
  have hord := three_sum N J hsplit
  have hcomm : ∑ n ∈ N, ∑ k ∈ J n, ∑ ν ∈ C n, q n *
      ‖LocalForm.HI (q n) (fun x t => w n k x t * ee (ν * t))
        (two i j (fun y => F n k y) fun y => G n k y)‖ ≤ C₁ * D * L * (X * Y) := by
    refine le_trans (le_of_eq (sum_congr rfl fun n _ => sum_comm)) hmain
  rw [sum_union hNE]
  have hL0 : 0 ≤ L := hb_nonneg I H
  have hZ0 : 0 ≤ ∑ s ∈ T, zb s := sum_nonneg hzb
  have b1 := mul_le_mul_of_nonneg_left hcomm hα
  have x1 : 0 ≤ C₁ * D * ((1 + M) * ∑ s ∈ T, zb s) * (X * Y) := by positivity
  have x2 : 0 ≤ C₂ * D * (α * L) * (X * Y) := by positivity
  refine (add_le_add (hord.trans (add_le_add (add_le_add b1 htail) hrem)) hexc).trans ?_
  calc α * (C₁ * D * L * (X * Y)) + C₂ * (1 + M) * D * (∑ s ∈ T, zb s) * (X * Y) +
        D * (∑ n ∈ N, η n) * (X * Y) + (Ex.card : ℝ) * β * (X * Y)
      ≤ α * (C₁ * D * L * (X * Y)) + C₂ * (1 + M) * D * (∑ s ∈ T, zb s) * (X * Y) +
        D * (∑ n ∈ N, η n) * (X * Y) + (Ex.card : ℝ) * β * (X * Y) +
        (C₁ * D * ((1 + M) * ∑ s ∈ T, zb s) * (X * Y) + C₂ * D * (α * L) * (X * Y)) :=
          le_add_of_nonneg_right (add_nonneg x1 x2)
    _ = _ := by ring

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1 (pp. 30-31): the scale sum for a finite catalog

At each scale the kernel is multiplied by a finite sum of `e(λ t² + γ t)`, whose frequencies are
evaluations of bounded height, with total coefficient mass at most `Mz`.  If the Fourier transform of
the sum, tested against one fixed cutoff, is at most `A`, then the absolute scale sum is at most `A`
times a polynomial in the logarithms.

* `expS` — the finite sum;
* `clump_fourier` — removing the small quadratic phases changes the test by a small amount;
* **`one_scale`** — at an ordinary scale the sum is a sum over clumps with coefficients `O(A)`, up to
  a small error;
* `quad_small` — at an ordinary scale the quadratic coefficients are small;
* **`catalog_sum`** — the scale sum.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset VonNeumann SquareFunction ScaleSum SchwartzMap

noncomputable section

/-- A finite sum of quadratic characters. -/
def expS (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ T, z p * (ee (p.1 * t ^ 2) * ee (p.2 * t))

/-- The sum with the quadratic phases removed. -/
def linS (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ) (t : ℝ) : ℂ := ∑ p ∈ T, z p * ee (p.2 * t)

theorem quad_cont (p : ℝ × ℝ) : Continuous fun t : ℝ => ee (p.1 * t ^ 2) * ee (p.2 * t) :=
  (ee_continuous.comp (continuous_const.mul (continuous_id.pow 2))).mul
    (ee_continuous.comp (continuous_const.mul continuous_id))

theorem expS_cont (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ) : Continuous (expS T z) :=
  continuous_finsetSum T fun p _ => continuous_const.mul (quad_cont p)

theorem linS_cont (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ) : Continuous (linS T z) :=
  continuous_finsetSum T fun p _ => continuous_const.mul
    (ee_continuous.comp (continuous_const.mul continuous_id))

theorem expS_le (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ) (t : ℝ) : ‖expS T z t‖ ≤ ∑ p ∈ T, ‖z p‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun p _ => le_of_eq (by
    rw [norm_mul, norm_mul, ee_norm, ee_norm, one_mul, mul_one]))

theorem linS_le (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ) (t : ℝ) : ‖linS T z t‖ ≤ ∑ p ∈ T, ‖z p‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun p _ => le_of_eq (by rw [norm_mul, ee_norm, mul_one]))

/-- Bounded continuous functions times the cutoff are integrable. -/
theorem test_int (Z : 𝓢(ℝ, ℂ)) {g : ℝ → ℂ} (hg : Continuous g) {B : ℝ} (hB : ∀ u, ‖g u‖ ≤ B)
    (ξ : ℝ) : Integrable fun u => g u * Z u * ee (-(ξ * u)) := by
  refine (Z.integrable.norm.const_mul B).mono' ?_ (ae_of_all _ fun u => ?_)
  · exact ((hg.mul Z.continuous).mul (ee_continuous.comp
      (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
  · show ‖g u * Z u * ee (-(ξ * u))‖ ≤ B * ‖Z u‖
    rw [norm_mul, norm_mul, ee_norm, mul_one]
    exact mul_le_mul_of_nonneg_right (hB u) (norm_nonneg _)

/-- The difference of the two sums where the quadratic phases are small. -/
theorem quad_drop (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ) {r e t : ℝ} (he : 0 ≤ e)
    (h : ∀ p ∈ T, |p.1| * r ^ 2 ≤ e) (ht : |t| ≤ r) :
    ‖linS T z t - expS T z t‖ ≤ 2 * Real.pi * e * ∑ p ∈ T, ‖z p‖ := by
  have hπ := Real.pi_pos
  unfold linS expS
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  have e1 : z p * ee (p.2 * t) - z p * (ee (p.1 * t ^ 2) * ee (p.2 * t)) =
      z p * (ee (p.2 * t) * -(ee (p.1 * t ^ 2) - 1)) := by ring
  rw [e1, norm_mul, norm_mul, ee_norm, one_mul, norm_neg, mul_comm ‖z p‖]
  refine mul_le_mul_of_nonneg_right ((ee_sub_one _).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (h p hp)
  rw [← sq_abs t]
  exact pow_le_pow_left₀ (abs_nonneg _) ht 2

/-- **The Fourier test without the quadratic phases.** -/
theorem clump_fourier (Z : 𝓢(ℝ, ℂ)) (hZ : ∀ u, Z u ≠ 0 → |u| ≤ 1) (T : Finset (ℝ × ℝ))
    (z : ℝ × ℝ → ℂ) {r e A : ℝ} (hr : 0 < r) (he : 0 ≤ e) (h : ∀ p ∈ T, |p.1| * r ^ 2 ≤ e)
    (hA : ∀ ξ : ℝ, ‖∫ u, expS T z (r * u) * Z u * ee (-(ξ * u))‖ ≤ A) (ξ : ℝ) :
    ‖∫ u, linS T z (r * u) * Z u * ee (-(ξ * u))‖ ≤
      A + 2 * Real.pi * e * (∑ p ∈ T, ‖z p‖) * ∫ u, ‖Z u‖ := by
  set m := ∑ p ∈ T, ‖z p‖ with hm
  have hm0 : 0 ≤ m := sum_nonneg fun _ _ => norm_nonneg _
  have hπ := Real.pi_pos
  have cr : Continuous fun u : ℝ => r * u := continuous_const.mul continuous_id
  have i1 := test_int Z ((expS_cont T z).comp cr) (fun u => expS_le T z (r * u)) ξ
  have i2 := test_int Z ((linS_cont T z).comp cr) (fun u => linS_le T z (r * u)) ξ
  have e1 : ∫ u, linS T z (r * u) * Z u * ee (-(ξ * u)) =
      (∫ u, expS T z (r * u) * Z u * ee (-(ξ * u))) +
        ∫ u, (linS T z (r * u) * Z u * ee (-(ξ * u)) - expS T z (r * u) * Z u * ee (-(ξ * u))) := by
    have h1 : ∫ u, (linS T z (r * u) * Z u * ee (-(ξ * u)) - expS T z (r * u) * Z u *
        ee (-(ξ * u))) = (∫ u, linS T z (r * u) * Z u * ee (-(ξ * u))) -
          ∫ u, expS T z (r * u) * Z u * ee (-(ξ * u)) := integral_sub i2 i1
    rw [h1]
    ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add (hA ξ) ?_)
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (i2.sub i1).norm (Z.integrable.norm.const_mul _) fun u => ?_
  show ‖linS T z (r * u) * Z u * ee (-(ξ * u)) - expS T z (r * u) * Z u * ee (-(ξ * u))‖ ≤
    2 * Real.pi * e * m * ‖Z u‖
  have e2 : linS T z (r * u) * Z u * ee (-(ξ * u)) - expS T z (r * u) * Z u * ee (-(ξ * u)) =
      (linS T z (r * u) - expS T z (r * u)) * Z u * ee (-(ξ * u)) := by ring
  rw [e2, norm_mul, norm_mul, ee_norm, mul_one]
  by_cases h0 : Z u = 0
  · rw [h0, norm_zero, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right (quad_drop T z he h ?_) (norm_nonneg _)
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hZ u h0)

/-- The constant of the cutoff in the clump bound. -/
def CZ (Z : 𝓢(ℝ, ℂ)) : ℝ := 4 * Real.pi * (∫ u, ‖Z u‖) + 2 * Mz Z

theorem Mz_nonneg (Z : 𝓢(ℝ, ℂ)) : 0 ≤ Mz Z := by
  have h1 : 0 ≤ mom Z := integral_nonneg fun u => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have h2 : 0 ≤ ∫ u, ‖dd Z u‖ := integral_nonneg fun u => norm_nonneg _
  have h3 := Real.pi_pos
  unfold Mz
  positivity

theorem CZ_nonneg (Z : 𝓢(ℝ, ℂ)) : 0 ≤ CZ Z := by
  have h1 : 0 ≤ ∫ u, ‖Z u‖ := integral_nonneg fun u => norm_nonneg _
  have h2 := Mz_nonneg Z
  have h3 := Real.pi_pos
  unfold CZ
  positivity

/-- The coefficient of the clump of `ν`. -/
def clc (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ) (ρ : ℝ → ℝ) (ν : ℝ) : ℂ :=
  ∑ p ∈ T.filter (fun p => ρ p.2 = ν), z p

/-- **One ordinary scale.** -/
theorem one_scale (Z : 𝓢(ℝ, ℂ)) (hZ : ∀ u, Z u ≠ 0 → |u| ≤ 1) (hZ1 : ∫ u, Z u = 1)
    (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ) (ρ : ℝ → ℝ) {r ε f f₂ M A : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 4) (hf : 0 ≤ f) (hfε : f ≤ ε) (hf₂ : 0 ≤ f₂) (hf₂ε : f₂ ≤ ε)
    (h1 : ∀ p ∈ T, r * |p.2 - ρ p.2| ≤ f)
    (h2 : ∀ p ∈ T, ∀ p' ∈ T, ρ p.2 ≠ ρ p'.2 → ε⁻¹ ≤ r * |ρ p.2 - ρ p'.2|)
    (h3 : ∀ p ∈ T, |p.1| * r ^ 2 ≤ 2 * f₂) (hz : ∑ p ∈ T, ‖z p‖ ≤ M)
    (hA : ∀ ξ : ℝ, ‖∫ u, expS T z (r * u) * Z u * ee (-(ξ * u))‖ ≤ A) :
    (∀ ν ∈ T.image (fun p => ρ p.2), ‖clc T z ρ ν‖ ≤ A + ε * M * CZ Z) ∧
      ∀ t, |t| ≤ r → ‖expS T z t - ∑ ν ∈ T.image (fun p => ρ p.2), clc T z ρ ν * ee (ν * t)‖ ≤
        2 * Real.pi * M * (2 * f₂ + f) := by
  have hπ := Real.pi_pos
  set m := ∑ p ∈ T, ‖z p‖ with hm
  have hm0 : 0 ≤ m := sum_nonneg fun _ _ => norm_nonneg _
  have hZ0 : 0 ≤ ∫ u, ‖Z u‖ := integral_nonneg fun u => norm_nonneg _
  constructor
  · intro ν hν
    obtain ⟨p₀, hp₀, hν'⟩ := mem_image.1 hν
    have hν0 : ρ p₀.2 = ν := hν'
    have hA' := clump_fourier Z hZ T z hr (by positivity : 0 ≤ 2 * f₂) h3 hA
    have hnear : ∀ p ∈ T.filter (fun p => ρ p.2 = ν), |r * (p.2 - ν)| ≤ 2 * ε := by
      intro p hp
      obtain ⟨hpT, hpν⟩ := mem_filter.1 hp
      have k := h1 p hpT
      rw [hpν] at k
      rw [abs_mul, abs_of_pos hr]
      linarith
    have hfar : ∀ p ∈ T \ T.filter (fun p => ρ p.2 = ν), (2 * ε)⁻¹ ≤ |r * (p.2 - ν)| := by
      intro p hp
      obtain ⟨hpT, hpK⟩ := mem_sdiff.1 hp
      have hne : ρ p.2 ≠ ρ p₀.2 := fun e => hpK (mem_filter.2 ⟨hpT, e.trans hν0⟩)
      have k := h2 p hpT p₀ hp₀ hne
      have k' := h1 p hpT
      rw [hν0] at k
      have tri : |ρ p.2 - ν| ≤ |p.2 - ρ p.2| + |p.2 - ν| := by
        have e : ρ p.2 - ν = -(p.2 - ρ p.2) + (p.2 - ν) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
      have k3 := mul_le_mul_of_nonneg_left tri hr.le
      rw [mul_add] at k3
      rw [abs_mul, abs_of_pos hr]
      have k4 : 4 ≤ ε⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hε]
        linarith
      have k5 : (2 * ε)⁻¹ = ε⁻¹ / 2 := by
        rw [mul_inv]
        ring
      rw [k5]
      linarith
    have key := clump_coeff Z T (T.filter fun p => ρ p.2 = ν) (filter_subset _ _) z (fun p => p.2) ν
      (r := r) (ε := 2 * ε) (by positivity) hnear hfar hA'
    rw [hZ1, norm_one, mul_one] at key
    refine key.trans ?_
    have k1 : 2 * Real.pi * (2 * f₂) * m * (∫ u, ‖Z u‖) ≤
        2 * Real.pi * (2 * ε) * M * ∫ u, ‖Z u‖ := by
      refine mul_le_mul_of_nonneg_right ?_ hZ0
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hz hm0
        (by positivity)
    have k2 : Mz Z * (2 * ε) * m ≤ Mz Z * (2 * ε) * M :=
      mul_le_mul_of_nonneg_left hz (mul_nonneg (Mz_nonneg Z) (by positivity))
    have k3 : 2 * Real.pi * (2 * ε) * M * (∫ u, ‖Z u‖) + Mz Z * (2 * ε) * M = ε * M * CZ Z := by
      unfold CZ
      ring
    linarith
  · intro t ht
    -- regroup the clumps
    have hgroup : ∑ ν ∈ T.image (fun p => ρ p.2), clc T z ρ ν * ee (ν * t) =
        ∑ p ∈ T, z p * ee (ρ p.2 * t) := by
      rw [← sum_fiberwise_of_maps_to (s := T) (t := T.image fun p => ρ p.2) (g := fun p => ρ p.2)
        (fun p hp => mem_image_of_mem _ hp) (fun p => z p * ee (ρ p.2 * t))]
      refine sum_congr rfl fun ν _ => ?_
      unfold clc
      rw [sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.1 hp).2]
    have k1 := quad_drop T z (by positivity : 0 ≤ 2 * f₂) h3 ht
    have k2 : ‖linS T z t - ∑ p ∈ T, z p * ee (ρ p.2 * t)‖ ≤ 2 * Real.pi * f * m := by
      unfold linS
      rw [← sum_sub_distrib, hm, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
      rw [← mul_sub, norm_mul, mul_comm ‖z p‖]
      refine mul_le_mul_of_nonneg_right ((phase_diff _ _ ht).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (h1 p hp) (by positivity)
    rw [hgroup]
    have e : expS T z t - ∑ p ∈ T, z p * ee (ρ p.2 * t) =
        -(linS T z t - expS T z t) + (linS T z t - ∑ p ∈ T, z p * ee (ρ p.2 * t)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    refine (add_le_add k1 k2).trans ?_
    have k3 : 2 * Real.pi * (2 * f₂) * m + 2 * Real.pi * f * m = 2 * Real.pi * (2 * f₂ + f) * m := by
      ring
    rw [k3]
    refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans (le_of_eq (by ring))

/-- **The quadratic coefficients are small at an ordinary scale.** -/
theorem quad_small {ρ : ℝ → ℝ} {x R ε f M : ℝ} (hR : 0 < R) (hε1 : ε ≤ 1 / 4) (hM : 1 ≤ M)
    (hεM : 4 * M ≤ ε⁻¹) (hx : R * |x - ρ x| ≤ f) (h0 : R * |0 - ρ 0| ≤ f) (hf : f ≤ ε)
    (hsep : ρ x ≠ ρ 0 → ε⁻¹ ≤ R * |ρ x - ρ 0|) (hb : |x| * R ≤ M) : |x| * R ≤ 2 * f := by
  by_cases h : ρ x = ρ 0
  · have e : x = (x - ρ x) + -(0 - ρ 0) := by
      rw [h]
      ring
    have h1 : |x| ≤ |x - ρ x| + |0 - ρ 0| := by
      calc |x| = |(x - ρ x) + -(0 - ρ 0)| := by rw [← e]
        _ ≤ |x - ρ x| + |-(0 - ρ 0)| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have h2 := mul_le_mul_of_nonneg_right h1 hR.le
    linarith
  · exfalso
    have h1 : |ρ x - ρ 0| ≤ |x - ρ x| + |x| + |0 - ρ 0| := by
      have e : ρ x - ρ 0 = -(x - ρ x) + x + (0 - ρ 0) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
      rw [abs_neg]
    have h2 := mul_le_mul_of_nonneg_left h1 hR.le
    have h3 := hsep h
    have h4 : R * (|x - ρ x| + |x| + |0 - ρ 0|) = R * |x - ρ x| + |x| * R + R * |0 - ρ 0| := by ring
    linarith

/-! ### The scale sum -/

/-- The number of exceptional scales, with room to spare. -/
def Ct (d : Type) [Fintype d] (H : ℕ) (ε : ℝ) : ℝ :=
  (Fintype.card d : ℝ) * (Real.logb 2 (Tiny.sepC d (2 * H ^ 2)) + 2 * Real.logb 2 ε⁻¹ + 3)

theorem sepC_one (d : Type) [Fintype d] (H : ℕ) : 1 ≤ Tiny.sepC d H := by
  unfold Tiny.sepC
  exact le_add_of_nonneg_left (by positivity)

theorem Ct_parts (d : Type) [Fintype d] (H : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ Ct d H ε ∧
    (Fintype.card d : ℝ) * (Real.logb 2 (Tiny.sepC d (2 * H ^ 2)) + 2 * Real.logb 2 ε⁻¹ + 1) ≤
      Ct d H ε ∧
    (Fintype.card d : ℝ) * (Real.logb 2 (Tiny.sepC d (2 * H ^ 2)) + 3) * ε ≤ Ct d H ε * ε := by
  have h1 : 0 ≤ Real.logb 2 (Tiny.sepC d (2 * H ^ 2)) :=
    Real.logb_nonneg (by norm_num) (sepC_one d _)
  have h2 : 0 ≤ Real.logb 2 ε⁻¹ := Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).2 hε1)
  have h3 : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  unfold Ct
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (by linarith) h3,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h3) hε.le⟩

variable {κ : Type*}

/-- Zero belongs to every catalog. -/
theorem cat_zero {d : Type} [Fintype d] (Θ : d → ℝ) {H : ℕ} (hH : 1 ≤ H) :
    ∃ b : d → ℚ, Cramer.VH H b ∧ (0 : ℝ) = Tiny.ev Θ b := by
  refine ⟨fun _ => 0, fun _ => ⟨0, 1, one_pos, hH, by
    rw [abs_zero]
    exact Int.natCast_nonneg H, by norm_num⟩, ?_⟩
  show (0 : ℝ) = ∑ i, ((0 : ℚ) : ℝ) * Θ i
  refine (sum_eq_zero fun i _ => ?_).symm
  rw [Rat.cast_zero, zero_mul]

/-- **The scale sum for a finite catalog.**  `T n` is the finite set of frequency pairs `(λ, γ)` at scale
`n`; `λ` and `γ` are evaluations of height at most `H` at `Θ₂` and `Θ`; the coefficients have total
mass at most `M`, and `|λ| q_n² ≤ B` with `1 ≤ B`, `B A ≤ M`.  `A` bounds the Fourier test, and each single form is at most
`β A` times the local norms. -/
theorem catalog_sum [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) (Z : 𝓢(ℝ, ℂ))
    (hZ : ∀ u, Z u ≠ 0 → |u| ≤ 1) (hZ1 : ∫ u, Z u = 1) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧
    ∀ {I I₂ : Type} [Fintype I] [Fintype I₂] {H : ℕ}, 1 ≤ H → ∀ (Θ : I → ℝ) (Θ₂ : I₂ → ℝ)
      {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∀ {J : ℤ → Finset κ} {a : ℤ → κ → ℝ},
      (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      ∀ {i j : Fin 4}, i ≠ j → ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X →
      0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) X F →
      Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
      DepE N J (fun n k => Cl (a n k) (q n)) X F → DepE N J (fun n k => Cl (a n k) (q n)) Y G →
      ∀ {M B A β : ℝ}, 1 ≤ B → 0 < A → B * A ≤ M → 0 ≤ β →
      ∀ {T : ℤ → Finset (ℝ × ℝ)} {z : ℤ → ℝ × ℝ → ℂ},
      (∀ n ∈ N, ∀ p ∈ T n, (∃ b : I₂ → ℚ, Cramer.VH H b ∧ p.1 = Tiny.ev Θ₂ b) ∧
        (∃ b : I → ℚ, Cramer.VH H b ∧ p.2 = Tiny.ev Θ b) ∧ |p.1| * q n ^ 2 ≤ B) →
      (∀ n ∈ N, ∑ p ∈ T n, ‖z n p‖ ≤ M) →
      (∀ n ∈ N, ∀ ξ : ℝ, ‖∫ u, expS (T n) (z n) (q n * u) * Z u * ee (-(ξ * u))‖ ≤ A) →
      (∀ n ∈ N, ∀ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n k x t * expS (T n) (z n) t)
        (two i j (fun y => F n k y) fun y => G n k y)‖ ≤
          β * A * (En (Cl (a n k) (q n)) (fun y => F n k y) *
            En (Cl (a n k) (q n)) fun y => G n k y)) →
        ∑ n ∈ N, ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n k x t * expS (T n) (z n) t)
          (two i j (fun y => F n k y) fun y => G n k y)‖ ≤
          C₄ * (D + β) * A * (((Fintype.card I : ℝ) + 1) *
              (Real.logb 2 (Tiny.sepC (Option I) H) + 2) +
            Ct I H (A / (4 * M)) + Ct I₂ H (A / (4 * M))) * (X * Y) := by
  classical
  obtain ⟨C₃, c0, h51⟩ := lemma_5_1_assembled (κ := κ) hc hc2
  have hπ := Real.pi_pos
  have hCZ := CZ_nonneg Z
  refine ⟨C₃ * (1 + CZ Z / 4) + Real.pi + 1, by positivity, ?_⟩
  intro I I₂ _ _ H hH Θ Θ₂ N q hq0 hq J a hdis D w hD hw i j hij F G X Y hX hY hF hG hFd hGd M B A β hB
    hA0 hBA hβ T z hT hz hA hform
  have hAM : A ≤ M := (le_mul_of_one_le_left hA0.le hB).trans hBA
  have hM0 : 0 < M := lt_of_lt_of_le hA0 hAM
  set ε := A / (4 * M) with hεdef
  have hε : 0 < ε := by positivity
  have hεM : ε * M = A / 4 := by
    rw [hεdef]
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hε1 : ε ≤ 1 / 4 := by
    rw [hεdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hεi : 4 * B ≤ ε⁻¹ := by
    have h1 : ε⁻¹ = 4 * M / A := by
      rw [hεdef, inv_div]
    rw [h1, le_div_iff₀ hA0]
    linarith
  -- the two catalogs
  set E : Finset ℝ := insert 0 (N.biUnion fun n => (T n).image Prod.snd) with hE
  set E₂ : Finset ℝ := insert 0 (N.biUnion fun n => (T n).image Prod.fst) with hE₂
  have hEmem : ∀ n ∈ N, ∀ p ∈ T n, p.2 ∈ E := fun n hn p hp =>
    mem_insert_of_mem (mem_biUnion.2 ⟨n, hn, mem_image_of_mem _ hp⟩)
  have hE₂mem : ∀ n ∈ N, ∀ p ∈ T n, p.1 ∈ E₂ := fun n hn p hp =>
    mem_insert_of_mem (mem_biUnion.2 ⟨n, hn, mem_image_of_mem _ hp⟩)
  have h0E : (0 : ℝ) ∈ E := mem_insert_self _ _
  have h0E₂ : (0 : ℝ) ∈ E₂ := mem_insert_self _ _
  have hcat : Cat Θ H E := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact cat_zero Θ hH
    · obtain ⟨n, hn, hx'⟩ := mem_biUnion.1 hx
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx'
      exact (hT n hn p hp).2.1
  have hcat₂ : Cat Θ₂ H E₂ := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact cat_zero Θ₂ hH
    · obtain ⟨n, hn, hx'⟩ := mem_biUnion.1 hx
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx'
      exact (hT n hn p hp).1
  have hq20 : ∀ n, 0 < q n ^ 2 := fun n => pow_pos (hq0 n) 2
  have hq2 : ∀ n, q (n + 1) ^ 2 ≤ q n ^ 2 / 2 := by
    intro n
    have h1 := pow_le_pow_left₀ (hq0 (n + 1)).le (hq n) 2
    have h2 := (hq20 n).le
    have h3 : (q n / 2) ^ 2 = q n ^ 2 / 4 := by ring
    linarith
  obtain ⟨X₁, ρ, f, x1, x2, x3, x4, x5, -⟩ := main_scales (κ := κ) hH hcat hq0 hq N hε (by linarith)
  obtain ⟨X₂, ρ₂, f₂, y1, y2, y3, y4, y5, -⟩ := main_scales (κ := κ) hH hcat₂ (q := fun n => q n ^ 2)
    hq20 hq2 N hε (by linarith)
  obtain ⟨u1, u2, u3⟩ := Ct_parts I H hε (by linarith)
  obtain ⟨v1, v2, v3⟩ := Ct_parts I₂ H hε (by linarith)
  set K₁ := Ct I H ε with hK₁
  set K₂ := Ct I₂ H ε with hK₂
  set L := ((Fintype.card I : ℝ) + 1) * (Real.logb 2 (Tiny.sepC (Option I) H) + 2) with hL
  have hL0 : 0 ≤ L := hb_nonneg I H
  have hf0 : ∀ n ∈ N \ X₁, 0 ≤ f n := fun n hn =>
    (mul_nonneg (hq0 n).le (abs_nonneg _)).trans (x3 n hn 0 h0E).2.1
  have hf₂0 : ∀ n ∈ N \ X₂, 0 ≤ f₂ n := fun n hn =>
    (mul_nonneg (hq20 n).le (abs_nonneg _)).trans (y3 n hn 0 h0E₂).2.1
  set Ex := X₁ ∪ X₂ with hEx
  have hExN : Ex ⊆ N := union_subset x1 y1
  have hNN : (N \ Ex) ∪ Ex = N := sdiff_union_of_subset hExN
  have s1 : N \ Ex ⊆ N \ X₁ := sdiff_subset_sdiff (Subset.refl N) subset_union_left
  have s2 : N \ Ex ⊆ N \ X₂ := sdiff_subset_sdiff (Subset.refl N) subset_union_right
  have s0 : ∀ n ∈ N \ Ex, n ∈ N := fun n hn => (mem_sdiff.1 hn).1
  -- the ordinary scales
  have hsc : ∀ n ∈ N \ Ex,
      (∀ ν ∈ (T n).image (fun p => ρ n p.2), ‖clc (T n) (z n) (ρ n) ν‖ ≤ A + ε * M * CZ Z) ∧
      ∀ t, |t| ≤ q n → ‖expS (T n) (z n) t - ∑ ν ∈ (T n).image (fun p => ρ n p.2),
        clc (T n) (z n) (ρ n) ν * ee (ν * t)‖ ≤ 2 * Real.pi * M * (2 * f₂ n + f n) := by
    intro n hn
    have hnN := s0 n hn
    refine one_scale Z hZ hZ1 (T n) (z n) (ρ n) (hq0 n) hε hε1 (hf0 n (s1 hn))
      (x3 n (s1 hn) 0 h0E).2.2 (hf₂0 n (s2 hn)) (y3 n (s2 hn) 0 h0E₂).2.2
      (fun p hp => (x3 n (s1 hn) _ (hEmem n hnN p hp)).2.1)
      (fun p hp p' hp' => x4 n (s1 hn) _ (hEmem n hnN p hp) _ (hEmem n hnN p' hp'))
      (fun p hp => ?_) (hz n hnN) (hA n hnN)
    exact quad_small (ρ := ρ₂ n) (hq20 n) hε1 hB hεi (y3 n (s2 hn) _ (hE₂mem n hnN p hp)).2.1
      (y3 n (s2 hn) 0 h0E₂).2.1 (y3 n (s2 hn) 0 h0E₂).2.2
      (y4 n (s2 hn) _ (hE₂mem n hnN p hp) 0 h0E₂) (hT n hnN p hp).2.2
  have hα : 0 ≤ A + ε * M * CZ Z := by positivity
  set R : ℤ → ℝ → ℂ := fun n t => expS (T n) (z n) t - ∑ ν ∈ (T n).image (fun p => ρ n p.2),
    clc (T n) (z n) (ρ n) ν * ee (ν * t) with hR
  have mR : ∀ n, Measurable (R n) := fun n =>
    (expS_cont _ _).measurable.sub (Finset.measurable_fun_sum _ fun ν _ => (ee_lin_meas ν).const_mul _)
  have hFd' : DepE ((N \ Ex) ∪ Ex) J (fun n k => Cl (a n k) (q n)) X F := by
    rw [hNN]
    exact hFd
  have hGd' : DepE ((N \ Ex) ∪ Ex) J (fun n k => Cl (a n k) (q n)) Y G := by
    rw [hNN]
    exact hGd
  have hsub : ∀ {X' : ℝ} {F' : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)},
      Adm N q J (fun n k => Cl (a n k) (q n)) X' F' →
      Adm (N \ Ex) q J (fun n k => Cl (a n k) (q n)) X' F' := fun h => adm_subset sdiff_subset h
  have hη0 : ∀ n ∈ N \ Ex, 0 ≤ 2 * Real.pi * M * (2 * f₂ n + f n) := by
    intro n hn
    have a1 := hf0 n (s1 hn)
    have a2 := hf₂0 n (s2 hn)
    positivity
  have main := h51 hH Θ (N := N \ Ex) (Ex := Ex) (sdiff_disjoint) hq0 hq
    (C := fun n => (T n).image fun p => ρ n p.2) (J := J) hdis
    (fun n hn ν hν => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hν
      exact hcat _ (x3 n (s1 hn) _ (hEmem n (s0 n hn) p hp)).1)
    (fun n hn x hx y hy hxy => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hy
      have k1 := x4 n (s1 hn) _ (hEmem n (s0 n hn) p hp) _ (hEmem n (s0 n hn) p' hp') hxy
      show 3 * (q n)⁻¹ ≤ |ρ n p.2 - ρ n p'.2|
      rw [← div_eq_mul_inv, div_le_iff₀ (hq0 n), mul_comm]
      linarith)
    hD hw hij hX hY (hsub hF) (hsub hG) hFd' hGd' (ι := Unit) ∅ (fun _ => 0) (fun _ => 0)
    (M := 0) le_rfl (fun s hs => absurd hs (notMem_empty s)) (fun _ _ => 0) (zb := fun _ => 0)
    (fun s hs => absurd hs (notMem_empty s)) (fun _ _ s hs => absurd hs (notMem_empty s))
    (fun n => clc (T n) (z n) (ρ n)) hα (fun n hn => (hsc n hn).1) (R := R) mR
    (η := fun n => 2 * Real.pi * M * (2 * f₂ n + f n)) hη0 (fun n hn => (hsc n hn).2)
    (Q := fun n => expS (T n) (z n)) (fun n _ t _ => by
      rw [sum_empty, add_zero]
      show expS (T n) (z n) t = _ + (expS (T n) (z n) t - _)
      ring)
    (β := β * A) (mul_nonneg hβ hA0.le) (fun n hn => hform n (hExN hn))
  rw [hNN, sum_empty, mul_zero, add_zero] at main
  refine main.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hX hY))
  show C₃ * D * ((A + ε * M * CZ Z) * L) + D * (∑ n ∈ N \ Ex, 2 * Real.pi * M * (2 * f₂ n + f n)) +
    β * A * (Ex.card : ℝ) ≤ (C₃ * (1 + CZ Z / 4) + Real.pi + 1) * (D + β) * A * (L + K₁ + K₂)
  -- the three contributions
  have t1 : ∑ n ∈ N \ Ex, 2 * Real.pi * M * (2 * f₂ n + f n) ≤ Real.pi * A * (K₁ + K₂) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    have a1 : ∑ n ∈ N \ Ex, f n ≤ K₁ * ε :=
      ((sum_le_sum_of_subset_of_nonneg s1 fun n hn _ => hf0 n hn).trans x5).trans u3
    have a2 : ∑ n ∈ N \ Ex, f₂ n ≤ K₂ * ε :=
      ((sum_le_sum_of_subset_of_nonneg s2 fun n hn _ => hf₂0 n hn).trans y5).trans v3
    have a3 : 2 * (∑ n ∈ N \ Ex, f₂ n) + ∑ n ∈ N \ Ex, f n ≤ 2 * (K₁ + K₂) * ε := by
      have a4 : 0 ≤ K₁ * ε := mul_nonneg u1 hε.le
      linarith
    refine (mul_le_mul_of_nonneg_left a3 (by positivity)).trans (le_of_eq ?_)
    calc 2 * Real.pi * M * (2 * (K₁ + K₂) * ε) = 4 * Real.pi * (K₁ + K₂) * (ε * M) := by ring
      _ = _ := by
          rw [hεM]
          ring
  have t2 : (Ex.card : ℝ) ≤ K₁ + K₂ := by
    have a1 : (Ex.card : ℝ) ≤ (X₁.card : ℝ) + X₂.card := by exact_mod_cast card_union_le X₁ X₂
    linarith [x2.trans u2, y2.trans v2]
  have t3 : A + ε * M * CZ Z = A * (1 + CZ Z / 4) := by
    rw [hεM]
    ring
  rw [t3]
  have b1 : D * ∑ n ∈ N \ Ex, 2 * Real.pi * M * (2 * f₂ n + f n) ≤ D * (Real.pi * A * (K₁ + K₂)) :=
    mul_le_mul_of_nonneg_left t1 hD
  have b2 : β * A * (Ex.card : ℝ) ≤ β * A * (K₁ + K₂) :=
    mul_le_mul_of_nonneg_left t2 (mul_nonneg hβ hA0.le)
  set g := C₃ * (1 + CZ Z / 4) with hg
  have hg0 : 0 ≤ g := by positivity
  have hAn := hA0.le
  have r1 : 0 ≤ g * D * A * (K₁ + K₂) := by positivity
  have r2 : 0 ≤ g * β * A * (L + K₁ + K₂) := by positivity
  have r3 : 0 ≤ Real.pi * D * A * L := by positivity
  have r4 : 0 ≤ Real.pi * β * A * (L + K₁ + K₂) := by positivity
  have r5 : 0 ≤ D * A * (L + K₁ + K₂) := by positivity
  have r6 : 0 ≤ β * A * L := by positivity
  have e1 : C₃ * D * (A * (1 + CZ Z / 4) * L) = g * D * A * L := by
    rw [hg]
    ring
  have e2 : (g + Real.pi + 1) * (D + β) * A * (L + K₁ + K₂) =
      g * D * A * L + D * (Real.pi * A * (K₁ + K₂)) + β * A * (K₁ + K₂) +
        (g * D * A * (K₁ + K₂) + g * β * A * (L + K₁ + K₂) + Real.pi * D * A * L +
          Real.pi * β * A * (L + K₁ + K₂) + D * A * (L + K₁ + K₂) + β * A * L) := by ring
  rw [e1, e2]
  linarith

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1 (p. 30): the finite catalog of an atom at one scale

If the Fourier test of `Q` at scale `r` is at least `δ`, then for `|t| ≤ r` the atom `Q(t)` is within
`ε` of a finite sum of `e(λ t² + γ t)`.  The frequencies are evaluations, of height at most `X`, of two
real vectors that depend on the atom only, not on the scale, on `δ` or on `ε`.

* `lamS_ev` — the effective quadratic coefficient `λ*` is linear in the entries of the projection
  matrix, so it is an evaluation of the vector `ThQ`;
* `gather` — repeated frequencies are added;
* **`atom_level`** — the statement above, from the second part of Lemma 4.6.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset Matrix SquareFunction Chart Quasi TagPath Weyl

noncomputable section

variable {ι : Type} [Fintype ι]

/-! ### The effective quadratic coefficient -/

/-- `λ*` for the projection `P`. -/
def lamS (Q : Atom ι) (P : Matrix ι ι ℚ) : ℝ :=
  Q.lam + (1 / 2 * bf Q.C Q.θ Q.θ + 1 / 2 * sk Q.C (Q.θ - rm P *ᵥ Q.θ) (rm P *ᵥ Q.θ))

/-- The parameters of the quadratic coefficients. -/
def ThQ (Q : Atom ι) : Option (ι × ι) → ℝ
  | none => Q.lam + 1 / 2 * bf Q.C Q.θ Q.θ
  | some p => 1 / 2 * (((∑ i, Q.θ i * (Q.C i p.1 : ℝ)) - ∑ i, (Q.C p.1 i : ℝ) * Q.θ i) * Q.θ p.2)

/-- The parameters of the linear frequencies. -/
def ThL (Q : Atom ι) : Option ι → ℝ
  | none => Q.β
  | some i => Q.θ i

/-- The coefficients of `λ*`. -/
def coQ (P : Matrix ι ι ℚ) : Option (ι × ι) → ℚ
  | none => 1
  | some p => P p.1 p.2

/-- The coefficients of a linear frequency. -/
def coL (σ : ι → ℚ) : Option ι → ℚ
  | none => 1
  | some i => σ i

theorem bf_right_sum (C P : Matrix ι ι ℚ) (x : ι → ℝ) :
    bf C x (rm P *ᵥ x) = ∑ j, ∑ k, (P j k : ℝ) * ((∑ i, x i * (C i j : ℝ)) * x k) := by
  rw [bf_eq_sum, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hu : (rm P *ᵥ x) j = ∑ k, (P j k : ℝ) * x k := rfl
  have h1 : ∑ a, x a * ((C a j : ℝ) * (rm P *ᵥ x) j) =
      (∑ i, x i * (C i j : ℝ)) * (rm P *ᵥ x) j := by
    rw [sum_mul]
    exact sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  rw [h1, hu, mul_sum]
  exact sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem bf_left_sum (C P : Matrix ι ι ℚ) (x : ι → ℝ) :
    bf C (rm P *ᵥ x) x = ∑ j, ∑ k, (P j k : ℝ) * ((∑ i, (C j i : ℝ) * x i) * x k) := by
  rw [bf_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  have hu : (rm P *ᵥ x) j = ∑ k, (P j k : ℝ) * x k := rfl
  rw [← mul_sum, hu, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- **`λ*` is an evaluation** of `ThQ`, with the entries of the projection as coefficients. -/
theorem lamS_ev (Q : Atom ι) (P : Matrix ι ι ℚ) : lamS Q P = Tiny.ev (ThQ Q) (coQ P) := by
  have h1 : sk Q.C (Q.θ - rm P *ᵥ Q.θ) (rm P *ᵥ Q.θ) =
      bf Q.C Q.θ (rm P *ᵥ Q.θ) - bf Q.C (rm P *ᵥ Q.θ) Q.θ := by
    unfold sk
    rw [bf_sub_left, bf_sub_right]
    ring
  unfold lamS Tiny.ev
  rw [h1, bf_right_sum, bf_left_sum, Fintype.sum_option, Fintype.sum_prod_type]
  show _ = ((1 : ℚ) : ℝ) * (Q.lam + 1 / 2 * bf Q.C Q.θ Q.θ) + ∑ j, ∑ k, (P j k : ℝ) *
    (1 / 2 * (((∑ i, Q.θ i * (Q.C i j : ℝ)) - ∑ i, (Q.C j i : ℝ) * Q.θ i) * Q.θ k))
  rw [Rat.cast_one, one_mul, ← sum_sub_distrib, mul_sum, add_assoc]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem linear_ev (Q : Atom ι) (σ : ι → ℚ) :
    Q.β + ∑ i, (σ i : ℝ) * Q.θ i = Tiny.ev (ThL Q) (coL σ) := by
  unfold Tiny.ev
  rw [Fintype.sum_option]
  show _ = ((1 : ℚ) : ℝ) * Q.β + ∑ i, (σ i : ℝ) * Q.θ i
  rw [Rat.cast_one, one_mul]

theorem bh_one {X : ℕ} (hX : 1 ≤ X) : Cramer.BH X 1 :=
  ⟨1, 1, one_pos, hX, by
    rw [abs_one]
    exact_mod_cast hX, by norm_num⟩

/-! ### Repeated frequencies -/

/-- **Repeated frequencies are added.** -/
theorem gather {K : Type} [Fintype K] (d : K → ℂ) (φ : K → ℝ × ℝ) :
    ∃ z : ℝ × ℝ → ℂ, (∑ p ∈ univ.image φ, ‖z p‖ ≤ ∑ k, ‖d k‖) ∧
      ∀ t, expS (univ.image φ) z t = ∑ k, d k * (ee ((φ k).1 * t ^ 2) * ee ((φ k).2 * t)) := by
  classical
  have hmap : ∀ k ∈ (univ : Finset K), φ k ∈ univ.image φ := fun k hk => mem_image_of_mem _ hk
  refine ⟨fun p => ∑ k ∈ univ.filter (fun k => φ k = p), d k, ?_, fun t => ?_⟩
  · rw [← sum_fiberwise_of_maps_to hmap (fun k => ‖d k‖)]
    exact sum_le_sum fun p _ => norm_sum_le _ _
  · rw [← sum_fiberwise_of_maps_to hmap
      (fun k => d k * (ee ((φ k).1 * t ^ 2) * ee ((φ k).2 * t)))]
    unfold expS
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [(mem_filter.1 hk).2]

/-! ### The atom at one scale -/

/-- The zero kernel is admissible. -/
theorem adm_zero (a r : ℝ) (H : ℕ) : VonNeumann.Admissible a r H fun _ _ => 0 := by
  have h1 : ∀ v : ℝ × ℝ, VonNeumann.dir v (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0 := by
    intro v
    funext p
    show fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℂ)) p v = 0
    rw [fderiv_fun_const]
    rfl
  have hx : VonNeumann.Dxx (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0 := by
    unfold VonNeumann.Dxx
    rw [h1, h1]
  have ht : VonNeumann.Dtt (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0 := by
    unfold VonNeumann.Dtt
    rw [h1, h1]
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  refine ⟨contDiff_const, fun x t h => absurd rfl h, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · show ‖(0 : ℂ)‖ ≤ H
    rwa [norm_zero]
  · rw [hx]
    show r ^ 2 * ‖(0 : ℂ)‖ ≤ H
    rwa [norm_zero, mul_zero]
  · rw [ht]
    show r ^ 2 * ‖(0 : ℂ)‖ ≤ H
    rwa [norm_zero, mul_zero]
  · rw [hx, ht]
    show r ^ 4 * ‖(0 : ℂ)‖ ≤ H
    rwa [norm_zero, mul_zero]

/-- **The catalog of an atom at one scale.** -/
theorem atom_level [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ K₁ : ℕ, ∀ {ι : Type} [Fintype ι] {H : ℕ} {Qt : Atom ι} {ζ : ℝ → ℂ} {r δ ε : ℝ},
      Cx g H Qt → 0 < r → Continuous ζ → (∀ u, ‖ζ u‖ ≤ H) →
      (∀ u u', ‖ζ u - ζ u'‖ ≤ H * ‖u - u'‖) → (∀ u, ρ < ‖u‖ → ζ u = 0) →
      0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 →
      (∃ ξ : ℝ, 3 * δ / 4 ≤ ‖Weyl.ft (fun u => ζ u * Qt.eval (r * u)) ξ‖) →
      ∃ (X : ℕ) (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ), 1 ≤ X ∧
        (X : ℝ) ≤ qp K₁ (Real.log H + Real.log (1 / δ) + Real.log (1 / ε)) ∧
        (∀ p ∈ T, (∃ b, Cramer.VH X b ∧ p.1 = Tiny.ev (ThQ Qt) b) ∧
          (∃ b, Cramer.VH X b ∧ p.2 = Tiny.ev (ThL Qt) b) ∧ |p.1| * r ^ 2 ≤ X) ∧
        ∑ p ∈ T, ‖z p‖ ≤ X ∧ ∀ t, |t| ≤ r → ‖Qt.eval t - expS T z t‖ ≤ ε := by
  obtain ⟨K₀, h46⟩ := lemma_4_6_second hg hρ
  refine ⟨2 + K₀ + 1, ?_⟩
  intro ι _ H Qt ζ r δ ε hQt hr cζ hζ hζL hζ0 hδ hδ1 hε hε1 hbig
  obtain ⟨X₀, Ps, hX, hPs, hlam, ⟨K, hK, c, p, s, _, hc, hps, happ⟩, _⟩ :=
    h46 (a := 0) (w := fun _ _ => 0) hQt hr (adm_zero 0 r H) cζ hζ hζL hζ0 hδ hδ1 hε hε1 hbig
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (le_trans (by norm_num) hQt.base : 1 ≤ H)
  have hy : 0 ≤ Real.log H + Real.log (1 / δ) + Real.log (1 / ε) :=
    add_nonneg (add_nonneg (Real.log_nonneg hH1) (Real.log_nonneg ((one_le_div hδ).2 hδ1)))
      (Real.log_nonneg ((one_le_div hε).2 hε1))
  have hX01 : (X₀ : ℝ) ≤ ((X₀ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hps' : ∀ k, ∃ σ : ι → ℚ, p k = 0 ∧ (∀ i, Cramer.BH X₀ (σ i)) ∧
      s k = ∑ i, (σ i : ℝ) * (r * Qt.θ i) := by
    intro k
    obtain ⟨h0, σ, h1, h2⟩ := hps k
    exact ⟨σ, h0, h1, h2⟩
  choose σ hp0 hσ hs using hps'
  set lam := lamS Qt Ps with hlamdef
  set φ : K → ℝ × ℝ := fun k => (lam, Qt.β + ∑ i, (σ k i : ℝ) * Qt.θ i) with hφ
  obtain ⟨z, hz1, hz2⟩ := gather (fun k => Qt.c * c k) φ
  refine ⟨X₀ + 1, univ.image φ, z, Nat.le_add_left 1 X₀, ?_, fun P hP => ?_, ?_, fun t ht => ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact add_le_qp hy hX (one_le_qp 1 hy)
  · obtain ⟨k, _, rfl⟩ := mem_image.1 hP
    refine ⟨⟨coQ Ps, fun o => ?_, lamS_ev Qt Ps⟩, ⟨coL (σ k), fun o => ?_, linear_ev Qt (σ k)⟩, ?_⟩
    · rcases o with _ | o
      · exact bh_one (Nat.le_add_left 1 X₀)
      · exact (hPs o.1 o.2).mono (Nat.le_succ X₀)
    · rcases o with _ | o
      · exact bh_one (Nat.le_add_left 1 X₀)
      · exact (hσ k o).mono (Nat.le_succ X₀)
    · show |lam| * r ^ 2 ≤ _
      have h1 : |r ^ 2 * lam| ≤ X₀ := hlam
      rw [abs_mul, abs_of_nonneg (sq_nonneg r), mul_comm] at h1
      exact h1.trans hX01
  · refine hz1.trans (le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (hc.trans hX01))
    rw [norm_mul, hQt.unit, one_mul]
  · -- the atom at `t = r v`
    have hr0 := hr.ne'
    set v := t / r with hv
    have hrv : r * v = t := mul_div_cancel₀ t hr0
    have hv1 : |v| ≤ 1 := by
      rw [hv, abs_div, abs_of_pos hr, div_le_one hr]
      exact ht
    set q2 := 1 / 2 * bf Qt.C (r • Qt.θ) (r • Qt.θ) +
      1 / 2 * sk Qt.C (r • Qt.θ - rm Ps *ᵥ (r • Qt.θ)) (rm Ps *ᵥ (r • Qt.θ)) with hq2
    set R := ep (-(v ^ 2 * q2)) * ∑' n, termU Qt.χ Qt.C (v • (r • Qt.θ)) n with hR
    have h1 : ‖R - ∑ k, c k * ep (p k * 0 + s k * v)‖ ≤ ε := happ 0 v hv1
    have hq2l : r ^ 2 * lam = r ^ 2 * Qt.lam + q2 := by
      rw [hlamdef, hq2, mulVec_smul, ← smul_sub, Weyl.bf_smul_left, Weyl.bf_smul_right,
        Weyl.sk_smul_left, Weyl.sk_smul_right]
      unfold lamS
      ring
    have hhv : Qt.hv t = v • (r • Qt.θ) := by
      funext i
      show Qt.θ i * t = v * (r * Qt.θ i)
      rw [← hrv]
      ring
    -- the two exact identities
    have e1 : Qt.eval t = Qt.c * (ee (lam * t ^ 2) * ee (Qt.β * t)) * R := by
      unfold Atom.eval
      rw [hhv, hR]
      have e2 : ep (Qt.lam * t ^ 2 + Qt.β * t) =
          ep (lam * t ^ 2) * ep (Qt.β * t) * ep (-(v ^ 2 * q2)) := by
        rw [← ep_add, ← ep_add]
        congr 1
        have e3 : lam * t ^ 2 = v ^ 2 * (r ^ 2 * lam) := by
          rw [← hrv]
          ring
        rw [e3, hq2l, ← hrv]
        ring
      show Qt.c * ep (Qt.lam * t ^ 2 + Qt.β * t) * _ =
        Qt.c * (ep (lam * t ^ 2) * ep (Qt.β * t)) * (ep (-(v ^ 2 * q2)) * _)
      rw [e2]
      ring
    have e4 : expS (univ.image φ) z t = Qt.c * (ee (lam * t ^ 2) * ee (Qt.β * t)) *
        ∑ k, c k * ep (p k * 0 + s k * v) := by
      rw [hz2, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      show Qt.c * c k * (ee (lam * t ^ 2) * ee ((Qt.β + ∑ i, (σ k i : ℝ) * Qt.θ i) * t)) =
        Qt.c * (ee (lam * t ^ 2) * ee (Qt.β * t)) * (c k * ee (p k * 0 + s k * v))
      have e5 : p k * 0 + s k * v = (∑ i, (σ k i : ℝ) * Qt.θ i) * t := by
        rw [mul_zero, zero_add, hs k, ← hrv, sum_mul, sum_mul]
        exact sum_congr rfl fun i _ => by ring
      rw [e5, add_mul, ee_add]
      ring
    rw [e1, e4, ← mul_sub, norm_mul, norm_mul, norm_mul, hQt.unit, ee_norm, ee_norm, one_mul, one_mul,
      one_mul]
    exact h1

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1 (p. 30): the single-scale bound and the change of cutoff

* `tst` — the Fourier test `∫ Q(ru) ζ(u) e(-ξu) du` of Lemma 5.1; `tst_exp`, `tst_ft` — the forms used
  in the two parts of Lemma 4.6;
* `el_two`, `nrm_two` — the normalized `L²` norm on an interval;
* **`single_scale`** — the first part of Lemma 4.6 for two inputs in `L²`:
  `|H_I| ≤ 16 C_q² D A r⁻¹ ‖f‖_{2,I} ‖g‖_{2,I}`;
* `inner_cut` — a Schwartz function supported in `[-1,1]` with integral one;
* **`test_shrink`** — replacing the cutoff `ζ` by `Z` costs a constant factor.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Set SquareFunction SchwartzMap FourierTransform
open scoped ENNReal ContDiff

noncomputable section

/-! ### The Fourier test -/

/-- The Fourier test of `Q` at scale `r`. -/
def tst (Q ζ : ℝ → ℂ) (r ξ : ℝ) : ℂ := ∫ u, Q (r * u) * ζ u * ee (-(ξ * u))

theorem tst_exp (Q ζ : ℝ → ℂ) (r ξ : ℝ) :
    ∫ u, Q (r * u) * ζ u * Complex.exp (-(2 * Real.pi * Complex.I * ξ * u)) = tst Q ζ r ξ := by
  unfold tst
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show Q (r * u) * ζ u * Complex.exp (-(2 * Real.pi * Complex.I * ξ * u)) =
    Q (r * u) * ζ u * ee (-(ξ * u))
  congr 1
  unfold ee
  congr 1
  push_cast
  ring

theorem tst_ft (Q ζ : ℝ → ℂ) (r ξ : ℝ) :
    Weyl.ft (fun u => ζ u * Q (r * u)) ξ = tst Q ζ r ξ := by
  unfold Weyl.ft tst
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show Chart.ep (-inner ℝ u ξ) * (ζ u * Q (r * u)) = Q (r * u) * ζ u * ee (-(ξ * u))
  have hin : inner ℝ u ξ = ξ * u := by
    first
      | rfl
      | (simp only [RCLike.inner_apply, conj_trivial]; done)
      | (simp only [RCLike.inner_apply, conj_trivial]; ring)
  rw [hin]
  show ee (-(ξ * u)) * (ζ u * Q (r * u)) = _
  ring

/-! ### Normalized norms -/

theorem el_two {ν : Measure ℝ} {h : ℝ → ℂ} (hh : MemLp h 2 ν) :
    eLpNorm h 2 ν = ENNReal.ofReal (Real.sqrt (∫ y, ‖h y‖ ^ 2 ∂ν)) := by
  have h1 : ‖hh.toLp h‖ = (eLpNorm h 2 ν).toReal := Lp.norm_toLp h hh
  have h2 : ‖hh.toLp h‖ ^ 2 = ∫ y, ‖h y‖ ^ 2 ∂ν := by
    rw [L2_norm_sq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with y hy
    rw [hy]
  rw [← h2, Real.sqrt_sq (norm_nonneg _), h1, ENNReal.ofReal_toReal hh.ne]

/-- The normalized norm of an input cut to its interval. -/
theorem nrm_two (a : ℝ) {r : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (mf : Measurable f)
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    eLpNorm (VonNeumann.nrm a r ((Cl a r).indicator f)) 2 (volume.restrict (Ico 0 1)) ≤
      ENNReal.ofReal (Real.sqrt r⁻¹ * En (Cl a r) f) := by
  set F : ℝ → ℂ := (Cl a r).indicator f with hF
  have mF : Measurable F := mf.indicator measurableSet_Ioo
  have hF2 : MemLp F 2 (volume : Measure ℝ) := hf.indicator measurableSet_Ioo.nullMeasurableSet
  have hsq : Integrable fun y => ‖F y‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm mF.aestronglyMeasurable).1 hF2
  have hsub : Integrable fun y => ‖F (a + r * y)‖ ^ 2 := by
    have h1 : Integrable fun t => ‖F (t + a)‖ ^ 2 := hsq.comp_add_right a
    have h2 : Integrable fun t => ‖F (a + t)‖ ^ 2 := h1.congr (ae_of_all _ fun t => by
      show ‖F (t + a)‖ ^ 2 = ‖F (a + t)‖ ^ 2
      rw [add_comm])
    exact (integrable_comp_mul_left_iff (fun t => ‖F (a + t)‖ ^ 2) hr.ne').2 h2
  have mG : Measurable (VonNeumann.nrm a r F) :=
    mF.comp (measurable_const.add (measurable_const.mul measurable_id))
  have hG : MemLp (VonNeumann.nrm a r F) 2 (volume.restrict (Ico (0 : ℝ) 1)) :=
    ((memLp_two_iff_integrable_sq_norm mG.aestronglyMeasurable).2 hsub).restrict _
  rw [el_two hG]
  refine ENNReal.ofReal_le_ofReal ?_
  have hE : Real.sqrt r⁻¹ * En (Cl a r) f = Real.sqrt (r⁻¹ * ∫ y in Cl a r, ‖f y‖ ^ 2) :=
    (Real.sqrt_mul (inv_nonneg.2 hr.le) _).symm
  rw [hE]
  refine Real.sqrt_le_sqrt ?_
  have h3 : ∫ y in Ico (0 : ℝ) 1, ‖VonNeumann.nrm a r F y‖ ^ 2 ≤ ∫ y, ‖F (a + r * y)‖ ^ 2 :=
    setIntegral_le_integral hsub (ae_of_all _ fun y => sq_nonneg _)
  refine h3.trans (le_of_eq ?_)
  rw [int_sub (fun y => ‖F y‖ ^ 2) a, smul_eq_mul, abs_of_pos (inv_pos.2 hr),
    ← integral_indicator measurableSet_Ioo]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show ‖(Cl a r).indicator f y‖ ^ 2 = (Cl a r).indicator (fun y => ‖f y‖ ^ 2) y
  by_cases hy : y ∈ Cl a r
  · rw [indicator_of_mem hy, indicator_of_mem hy]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, norm_zero, zero_pow two_ne_zero]

/-- The form only sees the inputs on the interval. -/
theorem form_cut {a r : ℝ} {W : ℝ → ℝ → ℂ}
    (hW : ∀ x t, W x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Cl a r) {i j : Fin 4} (h : i ≠ j)
    (f g : ℝ → ℂ) : LocalForm.HI r W (two i j f g) =
      LocalForm.HI r W (two i j ((Cl a r).indicator f) ((Cl a r).indicator g)) := by
  rw [form_two h, form_two h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
  show W x t * (f _ * g _) = W x t * ((Cl a r).indicator f _ * (Cl a r).indicator g _)
  by_cases h0 : W x t = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [indicator_of_mem (hW x t h0 i), indicator_of_mem (hW x t h0 j)]

/-- **The single-scale bound** (first part of Lemma 4.6). -/
theorem single_scale {a r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) {w : ℝ → ℝ → ℂ}
    (hw : VonNeumann.Admissible a r D w) {Q ζ : ℝ → ℂ} (mQ : Measurable Q) (mζ : Measurable ζ)
    {MQ Mζ : ℝ} (hQ : ∀ t, ‖Q t‖ ≤ MQ) (hζ : ∀ u, ‖ζ u‖ ≤ Mζ) (hζ1 : ∀ u, |u| ≤ 1 → ζ u = 1)
    (hζ0 : ∀ u, 2 < |u| → ζ u = 0) {A : ℝ} (hA : ∀ ξ, ‖tst Q ζ r ξ‖ ≤ A) {i j : Fin 4} (h : i ≠ j)
    {f g : ℝ → ℂ} (mf : Measurable f) (mg : Measurable g) (hf : MemLp f 2 (volume : Measure ℝ))
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    ‖LocalForm.HI r (fun x t => w x t * Q t) (two i j f g)‖ ≤
      16 * VonNeumann.Cq ^ 2 * D * A * r⁻¹ * (En (Cl a r) f * En (Cl a r) g) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  obtain ⟨σ, h0, h1⟩ := LocalFit.perm01 h
  set f' := (Cl a r).indicator f with hf'
  set g' := (Cl a r).indicator g with hg'
  have mf' : Measurable f' := mf.indicator measurableSet_Ioo
  have mg' : Measurable g' := mg.indicator measurableSet_Ioo
  have e0 : two i j f' g' (σ 0) = f' := by rw [h0, two_fst]
  have e1 : two i j f' g' (σ 1) = g' := by rw [h1, two_snd h]
  have hoth : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 → two i j f' g' (σ k) = fun _ => 1 := fun k k0 k1 =>
    two_other (fun e => k0 (σ.injective (e.trans h0.symm)))
      (fun e => k1 (σ.injective (e.trans h1.symm))) f' g'
  have hall : ∀ k, Measurable (two i j f' g' k) := by
    intro k
    unfold two
    split_ifs
    · exact mf'
    · exact mg'
    · exact measurable_const
  have hoff : ∀ (u : ℝ → ℂ) (x : ℝ), x ∉ Ico a (a + r) → (Cl a r).indicator u x = 0 := fun u x hx =>
    indicator_of_notMem (fun h2 => hx (Ioo_subset_Ico_self h2)) _
  have nf := nrm_two a hr mf hf
  have ng := nrm_two a hr mg hg
  haveI : Fact ((0:ℝ) < 16) := ⟨by norm_num⟩
  have key := VonNeumann.lemma_4_6_first hr hw mQ mζ hQ hζ hζ1
    (fun u hu => hζ0 u (by
      by_contra h2
      have h3 := abs_le.1 (not_lt.1 h2)
      exact hu (VonNeumann.mem_box (by linarith [h3.1]) (by linarith [h3.2]))))
    (A := A) (fun ξ => by
      rw [tst_exp]
      exact hA ξ) σ (two i j f' g') hall
    (fun x hx => by
      rw [e0]
      exact hoff f x hx)
    (fun x hx => by
      rw [e1]
      exact hoff g x hx)
    (by
      rw [e0]
      exact lt_of_le_of_lt nf ENNReal.ofReal_lt_top)
    (by
      rw [e1]
      exact lt_of_le_of_lt ng ENNReal.ofReal_lt_top)
    (hoth 2 (by decide) (by decide)) (hoth 3 (by decide) (by decide))
  rw [e0, e1] at key
  have hCq := Weyl.Cq_nonneg
  set u := Real.sqrt r⁻¹ * En (Cl a r) f with hu
  set v := Real.sqrt r⁻¹ * En (Cl a r) g with hv
  have hu0 : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) (En_nonneg _ _)
  have hv0 : 0 ≤ v := mul_nonneg (Real.sqrt_nonneg _) (En_nonneg _ _)
  have hc : (256 : ℝ≥0∞) = ENNReal.ofReal 256 := by
    rw [ENNReal.ofReal_ofNat]
  have key2 : ‖LocalForm.HI r (fun x t => w x t * Q t) (two i j f' g')‖ₑ ≤
      ENNReal.ofReal (256 * (VonNeumann.Cq ^ 2 * D * (A / 16 * (u * v)))) := by
    refine key.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 256),
      ENNReal.ofReal_mul (by positivity : 0 ≤ VonNeumann.Cq ^ 2 * D),
      ENNReal.ofReal_mul (by positivity : 0 ≤ A / 16), ENNReal.ofReal_mul hu0, hc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' nf ng)))
  have key3 := Detect.toR (by positivity) key2
  rw [form_cut (fun x t hne => hw.supp x t (left_ne_zero_of_mul hne)) h f g]
  refine key3.trans (le_of_eq ?_)
  have hs : Real.sqrt r⁻¹ * Real.sqrt r⁻¹ = r⁻¹ := Real.mul_self_sqrt (inv_nonneg.2 hr.le)
  calc 256 * (VonNeumann.Cq ^ 2 * D * (A / 16 * (u * v))) =
        16 * VonNeumann.Cq ^ 2 * D * A * (Real.sqrt r⁻¹ * Real.sqrt r⁻¹) *
          (En (Cl a r) f * En (Cl a r) g) := by
        rw [hu, hv]
        ring
    _ = _ := by rw [hs]

/-! ### The inner cutoff -/

/-- **A Schwartz function supported in `[-1,1]` with integral one.** -/
theorem inner_cut : ∃ Z : 𝓢(ℝ, ℂ), (∀ u, Z u ≠ 0 → |u| ≤ 1) ∧ ∫ u, Z u = 1 := by
  obtain ⟨L, η, _, hη⟩ := cut_exists (c := 1 / 4) (by norm_num) (by norm_num)
  set F : ℝ → ℂ := fun u => (∫ v, η v)⁻¹ * η u with hF
  have hs : ContDiff ℝ ∞ F := contDiff_const.mul hη.smooth
  have hsupp : ∀ u, F u ≠ 0 → u ∈ Ioo (0 : ℝ) 1 := fun u hu => hη.supp u (right_ne_zero_of_mul hu)
  set Z : 𝓢(ℝ, ℂ) := (compact_of_supp hsupp).toSchwartzMap hs with hZ
  refine ⟨Z, fun u hu => ?_, ?_⟩
  · have h1 := hsupp u hu
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  · show ∫ u, (∫ v, η v)⁻¹ * η u = 1
    rw [integral_const_mul, inv_mul_cancel₀ hη.int_ne]

/-- **Changing the cutoff.**  `Z` is supported where `ζ = 1`. -/
theorem test_shrink {Z : 𝓢(ℝ, ℂ)} (hZ : ∀ u, Z u ≠ 0 → |u| ≤ 1) {ζ : ℝ → ℂ} (cζ : Continuous ζ)
    (hζ1 : ∀ u, |u| ≤ 1 → ζ u = 1) (hζ0 : ∀ u, 2 < |u| → ζ u = 0) {Q : ℝ → ℂ} (cQ : Continuous Q)
    (r : ℝ) {A : ℝ} (hA : ∀ ξ, ‖tst Q ζ r ξ‖ ≤ A) (ξ : ℝ) :
    ‖∫ u, Q (r * u) * Z u * ee (-(ξ * u))‖ ≤ A * ∫ v, ‖(𝓕⁻ Z : 𝓢(ℝ, ℂ)) v‖ := by
  set h : 𝓢(ℝ, ℂ) := 𝓕⁻ Z with hh
  have hinv : ∀ u, Z u = ∫ v, ee (-(v * u)) * h v := by
    intro u
    have h1 : 𝓕 h = Z := FourierTransform.fourier_fourierInv_eq Z
    have h2 : 𝓕 h u = ∫ v, ee (-(v * u)) * h v := SquareFunction.ft_eq (fun v => h v) u
    rw [← h2, h1]
  set G : ℝ → ℂ := fun u => Q (r * u) * ζ u with hG
  have cG : Continuous G := (cQ.comp (continuous_const.mul continuous_id)).mul cζ
  have hGc : HasCompactSupport G := HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    fun u hu => by
      show Q (r * u) * ζ u = 0
      rw [hζ0 u (by
        by_contra h2
        exact hu (abs_le.1 (not_lt.1 h2))), mul_zero]
  have iG : Integrable G := cG.integrable_of_hasCompactSupport hGc
  set K : ℝ → ℝ → ℂ := fun u v => G u * h v * ee (-((ξ + v) * u)) with hK
  have hKi : Integrable (Function.uncurry K) ((volume : Measure ℝ).prod volume) := by
    refine (iG.norm.mul_prod h.integrable.norm).mono' ?_ (ae_of_all _ fun p => ?_)
    · have c1 : Continuous fun p : ℝ × ℝ => G p.1 * h p.2 * ee (-((ξ + p.2) * p.1)) :=
        ((cG.comp continuous_fst).mul (h.continuous.comp continuous_snd)).mul
          (ee_continuous.comp ((continuous_const.add continuous_snd).mul continuous_fst).neg)
      exact c1.aestronglyMeasurable
    · show ‖G p.1 * h p.2 * ee (-((ξ + p.2) * p.1))‖ ≤ ‖G p.1‖ * ‖h p.2‖
      rw [norm_mul, norm_mul, ee_norm, mul_one]
  have e1 : ∫ u, Q (r * u) * Z u * ee (-(ξ * u)) = ∫ u, ∫ v, K u v := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show Q (r * u) * Z u * ee (-(ξ * u)) = ∫ v, G u * h v * ee (-((ξ + v) * u))
    have e2 : Q (r * u) * Z u = G u * Z u := by
      show _ = Q (r * u) * ζ u * Z u
      by_cases h0 : Z u = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [hζ1 u (hZ u h0), mul_one]
    have e3 : ∀ v, G u * h v * ee (-((ξ + v) * u)) = G u * ee (-(ξ * u)) * (ee (-(v * u)) * h v) := by
      intro v
      have e4 : -((ξ + v) * u) = -(ξ * u) + -(v * u) := by ring
      rw [e4, ee_add]
      ring
    rw [integral_congr_ae (ae_of_all _ e3), integral_const_mul, ← hinv u, e2]
    ring
  rw [e1, integral_integral_swap hKi]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  have e5 : ∀ v, ∫ u, K u v = h v * tst Q ζ r (ξ + v) := by
    intro v
    unfold tst
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show Q (r * u) * ζ u * h v * ee (-((ξ + v) * u)) =
      h v * (Q (r * u) * ζ u * ee (-((ξ + v) * u)))
    ring
  refine integral_mono_of_nonneg (ae_of_all _ fun v => norm_nonneg _) (h.integrable.norm.const_mul A)
    (ae_of_all _ fun v => ?_)
  show ‖∫ u, K u v‖ ≤ A * ‖h v‖
  rw [e5 v, norm_mul, mul_comm ‖h v‖]
  exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Lemma 5.1 (p. 30): a scale sum for one separated term

The scales are those with `e^{-m-1} < A_r ≤ e^{-m}`.  At each of them the atom `Q` is approximated by
finite catalogs with errors `e^{-m} 2^{-k}`, `k = 0, 1, 2, …` (`atom_level`).  The first catalog and the
differences of consecutive ones have Fourier tests of size `O(e^{-m} 2^{-k})`, so `catalog_sum`
applies to each, and the bounds are summable in `k`.  This replaces the pooled tail of Lemma 4.4 used in
the paper; the statement proved is the same.

* `kpoly` — the logarithmic factors of `catalog_sum` are polynomial in `1 + m + k + log H`;
* `expS_sub` — the difference of two catalogs is a catalog;
* `level_sum` — `catalog_sum` for the level `k`;
* `telescope` — the triangle inequality over the levels, at one interval;
* **`atom_levels`** — the catalogs of all levels, and the bounds for each level;
* **`trunc_level`** — replacing `Q` by its catalog at level `K`;
* **`lemma_5_1`** — the bound (5).
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset SquareFunction SchwartzMap Chart Quasi
open scoped FourierTransform

noncomputable section

/-! ### The logarithmic factors -/

/-- The height available at level `k`. -/
def hgtL (K₁ H m k : ℕ) : ℕ := ⌈qp K₁ (Real.log H + (m + 1) + (m + k))⌉₊

/-- The factor of `catalog_sum` for the parameters of an atom. -/
def facL (ι : Type) [Fintype ι] (K₁ H m k : ℕ) : ℝ :=
  ((Fintype.card (Option ι) : ℝ) + 1) *
      (Real.logb 2 (Tiny.sepC (Option (Option ι)) (hgtL K₁ H m k)) + 2) +
    Ct (Option ι) (hgtL K₁ H m k) (Real.exp (-(m : ℝ)) * (1 / 2) ^ k / (8 * hgtL K₁ H m k)) +
    Ct (Option (ι × ι)) (hgtL K₁ H m k) (Real.exp (-(m : ℝ)) * (1 / 2) ^ k / (8 * hgtL K₁ H m k))

theorem hgtL_pos (K₁ H m k : ℕ) : 1 ≤ hgtL K₁ H m k := Nat.one_le_ceil_iff.2 (qp_pos _ _)

theorem logb_le {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * Real.log x := by
  have h1 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 := Real.log_nonneg hx
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **The factors are polynomial.** -/
theorem kpoly (K₁ : ℕ) : ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {H : ℕ} (m k : ℕ),
    1 ≤ H → (Fintype.card ι : ℝ) ≤ Real.log H →
      facL ι K₁ H m k ≤ C * (1 + Real.log H + m + k) ^ p := by
  set b : ℝ := 1 + K₁ * 2 ^ K₁ with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨3 * 9 ^ 4 * (19 + 24 * b), K₁ + 9, by positivity, ?_⟩
  intro ι _ H m k hH hd
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlH := Real.log_nonneg hH1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set S := 1 + Real.log H + m + k with hS
  have hS1 : 1 ≤ S := by linarith
  set X := hgtL K₁ H m k with hX
  have hX1 : 1 ≤ X := hgtL_pos K₁ H m k
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  set y := Real.log H + (m + 1) + (m + k) with hy
  have hy0 : 0 ≤ y := by linarith
  have hy2 : 1 + y ≤ 2 * S := by linarith
  -- the height
  have hlX : Real.log X ≤ b * S ^ K₁ := by
    have h1 : (X : ℝ) ≤ 2 * qp K₁ y := by
      have h2 := (Nat.ceil_lt_add_one (qp_pos K₁ y).le).le
      have h3 := one_le_qp K₁ hy0
      show ((⌈qp K₁ y⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have h4 : Real.log X ≤ Real.log 2 + K₁ * (1 + y) ^ K₁ := by
      refine (Real.log_le_log (by linarith) h1).trans (le_of_eq ?_)
      rw [Real.log_mul two_ne_zero (qp_pos _ _).ne']
      unfold qp
      rw [Real.log_exp]
    have h5 : (1 + y) ^ K₁ ≤ 2 ^ K₁ * S ^ K₁ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hy2 _
    have h6 : (K₁ : ℝ) * (1 + y) ^ K₁ ≤ K₁ * (2 ^ K₁ * S ^ K₁) :=
      mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
    have h7 : 1 ≤ S ^ K₁ := one_le_pow₀ hS1
    have h8 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    calc Real.log X ≤ 1 * S ^ K₁ + K₁ * (2 ^ K₁ * S ^ K₁) := by linarith
      _ = b * S ^ K₁ := by
          rw [hb]
          ring
  set u := Real.logb 2 X with hu
  have hu0 : 0 ≤ u := Real.logb_nonneg (by norm_num) hX1'
  have hu1 : u ≤ 2 * b * S ^ K₁ := (logb_le hX1').trans (by linarith)
  -- the dimensions
  set d := (Fintype.card ι : ℝ) with hdd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set e := (d + 3) ^ 2 with he
  have he1 : 1 ≤ e := one_le_pow₀ (by linarith)
  have heS : e ≤ 9 * S ^ 2 := by
    have h1 : d + 3 ≤ 3 * S := by linarith
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ d + 3) h1 2
    calc e ≤ (3 * S) ^ 2 := h2
      _ = _ := by ring
  have c1 : (Fintype.card (Option ι) : ℝ) = d + 1 := by
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
  have c2 : (Fintype.card (Option (Option ι)) : ℝ) = d + 2 := by
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, c1]
    ring
  have c3 : (Fintype.card (Option (ι × ι)) : ℝ) = d ^ 2 + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  -- the logarithms
  have two_log : ∀ {x : ℝ}, 0 < x → Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
    intro x hx
    rw [Real.logb_mul two_ne_zero hx.ne', Real.logb_self_eq_one (by norm_num)]
  have hX0 : (0 : ℝ) < X := by linarith
  have l1 : Real.logb 2 (2 * (X : ℝ)) = 1 + u := two_log hX0
  have l2 : Real.logb 2 (2 * ((2 * X ^ 2 : ℕ) : ℝ)) = 2 + 2 * u := by
    push_cast
    have g1 : (0 : ℝ) < (X : ℝ) ^ 2 := by positivity
    have g2 : (0 : ℝ) < 2 * (X : ℝ) ^ 2 := by positivity
    rw [two_log g2, two_log g1, Real.logb_pow]
    push_cast
    ring
  have hsep : ∀ {I : Type} [Fintype I] {H' : ℕ} {v : ℝ}, 1 ≤ H' → (Fintype.card I : ℝ) + 1 ≤ e →
      Real.logb 2 (2 * (H' : ℝ)) ≤ v → 0 ≤ v → Real.logb 2 (Tiny.sepC I H') ≤ 5 * e ^ 3 * v := by
    intro I _ H' v hH' hI hv hv0
    refine (Tiny.logb_sepC_le (I := I) hH').trans ?_
    have h1 : ((Fintype.card I : ℝ) + 1) ^ 3 ≤ e ^ 3 := pow_le_pow_left₀ (by positivity) hI 3
    have h2 : 0 ≤ Real.logb 2 (2 * (H' : ℝ)) := by
      have : (1 : ℝ) ≤ H' := by exact_mod_cast hH'
      exact Real.logb_nonneg (by norm_num) (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hv h2 (by positivity)
  have hX2 : 1 ≤ 2 * X ^ 2 := by nlinarith
  have q1 : d + 2 + 1 ≤ e := by
    rw [he]
    nlinarith
  have q2 : d + 1 + 1 ≤ e := by linarith
  have q3 : d ^ 2 + 1 + 1 ≤ e := by
    rw [he]
    nlinarith
  have s1 : Real.logb 2 (Tiny.sepC (Option (Option ι)) X) ≤ 5 * e ^ 3 * (1 + u) :=
    hsep hX1 (by rw [c2]; exact q1) (le_of_eq l1) (by linarith)
  have s2 : Real.logb 2 (Tiny.sepC (Option ι) (2 * X ^ 2)) ≤ 5 * e ^ 3 * (2 + 2 * u) :=
    hsep hX2 (by rw [c1]; exact q2) (le_of_eq l2) (by linarith)
  have s3 : Real.logb 2 (Tiny.sepC (Option (ι × ι)) (2 * X ^ 2)) ≤ 5 * e ^ 3 * (2 + 2 * u) :=
    hsep hX2 (by rw [c3]; exact q3) (le_of_eq l2) (by linarith)
  -- the threshold
  set η := Real.exp (-(m : ℝ)) * (1 / 2) ^ k / (8 * (X : ℝ)) with hη
  have l3 : Real.logb 2 η⁻¹ ≤ u + 3 * S := by
    have e1 : η⁻¹ = 2 * (2 * (2 * (X * (Real.exp (m : ℝ) * 2 ^ k)))) := by
      rw [hη, inv_div, div_eq_mul_inv, mul_inv, Real.exp_neg, inv_inv, one_div, inv_pow, inv_inv]
      ring
    have hp : (0 : ℝ) < Real.exp (m : ℝ) * 2 ^ k := by positivity
    have g1 : 0 < (X : ℝ) * (Real.exp (m : ℝ) * 2 ^ k) := mul_pos hX0 hp
    have g2 : 0 < 2 * ((X : ℝ) * (Real.exp (m : ℝ) * 2 ^ k)) := by positivity
    have g3 : 0 < 2 * (2 * ((X : ℝ) * (Real.exp (m : ℝ) * 2 ^ k))) := by positivity
    have g4 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    rw [e1, two_log g3, two_log g2, two_log g1,
      Real.logb_mul hX0.ne' hp.ne', Real.logb_mul (Real.exp_pos (m : ℝ)).ne' g4,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have h1 := logb_le (Real.one_le_exp hm)
    rw [Real.log_exp] at h1
    linarith
  have l30 : 0 ≤ u + 3 * S := by linarith
  -- one factor `Ct`
  have he0 : 0 ≤ e := by linarith
  have hct : ∀ {c s : ℝ}, 0 ≤ c → c ≤ e → s ≤ 5 * e ^ 3 * (2 + 2 * u) →
      c * (s + 2 * Real.logb 2 η⁻¹ + 3) ≤ e * (5 * e ^ 3 * (2 + 2 * u) + 2 * (u + 3 * S) + 3) := by
    intro c s hc hce hs
    have h1 : s + 2 * Real.logb 2 η⁻¹ + 3 ≤ 5 * e ^ 3 * (2 + 2 * u) + 2 * (u + 3 * S) + 3 := by linarith
    have h2 : 0 ≤ 5 * e ^ 3 * (2 + 2 * u) + 2 * (u + 3 * S) + 3 := by positivity
    exact (mul_le_mul_of_nonneg_left h1 hc).trans (mul_le_mul_of_nonneg_right hce h2)
  set W := e * (5 * e ^ 3 * (2 + 2 * u) + 2 * (u + 3 * S) + 3) with hW
  have t1 : (d + 1 + 1) * (Real.logb 2 (Tiny.sepC (Option (Option ι)) X) + 2) ≤ W := by
    have h1 : 0 ≤ Real.logb 2 (Tiny.sepC (Option (Option ι)) X) + 2 := by
      have := Real.logb_nonneg (b := 2) (by norm_num) (sepC_one (Option (Option ι)) X)
      linarith
    refine mul_le_mul q2 ?_ h1 he0
    have h2 : 0 ≤ 5 * e ^ 3 * (1 + u) := by positivity
    have h3 : 5 * e ^ 3 * (2 + 2 * u) = 2 * (5 * e ^ 3 * (1 + u)) := by ring
    rw [h3]
    linarith
  have t2 : Ct (Option ι) X η ≤ W := by
    unfold Ct
    rw [c1]
    exact hct (by linarith) (by linarith) s2
  have t3 : Ct (Option (ι × ι)) X η ≤ W := by
    unfold Ct
    rw [c3]
    exact hct (by positivity) (by linarith) s3
  have htot : facL ι K₁ H m k ≤ 3 * W := by
    show ((Fintype.card (Option ι) : ℝ) + 1) *
      (Real.logb 2 (Tiny.sepC (Option (Option ι)) X) + 2) + Ct (Option ι) X η +
        Ct (Option (ι × ι)) X η ≤ 3 * W
    rw [c1]
    linarith
  refine htot.trans ?_
  -- collecting powers of `S`
  have he3 : 1 ≤ e ^ 3 := one_le_pow₀ he1
  have w1 : 5 * e ^ 3 * (2 + 2 * u) + 2 * (u + 3 * S) + 3 ≤ e ^ 3 * (19 * S + 12 * u) := by
    have h1 : 0 ≤ 2 * u + 6 * S + 3 := by linarith
    have h2 := le_mul_of_one_le_left h1 he3
    have h3 : 13 ≤ 13 * S := by linarith
    have h4 : e ^ 3 * (13 + 6 * S + 12 * u) ≤ e ^ 3 * (19 * S + 12 * u) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 : 5 * e ^ 3 * (2 + 2 * u) + e ^ 3 * (2 * u + 6 * S + 3) = e ^ 3 * (13 + 6 * S + 12 * u) := by
      ring
    linarith
  have w2 : 19 * S + 12 * u ≤ (19 + 24 * b) * S ^ (K₁ + 1) := by
    have h1 : S ≤ S ^ (K₁ + 1) := le_self_pow₀ hS1 (Nat.succ_ne_zero _)
    have h2 : S ^ K₁ ≤ S ^ (K₁ + 1) := pow_le_pow_right₀ hS1 (Nat.le_succ _)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 24 * b)
    linarith
  have w3 : e ^ 4 ≤ 9 ^ 4 * S ^ 8 := by
    refine (pow_le_pow_left₀ he0 heS 4).trans (le_of_eq ?_)
    ring
  calc 3 * W ≤ 3 * (e * (e ^ 3 * (19 * S + 12 * u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w1 he0) (by norm_num)
    _ = 3 * (e ^ 4 * (19 * S + 12 * u)) := by ring
    _ ≤ 3 * (9 ^ 4 * S ^ 8 * ((19 + 24 * b) * S ^ (K₁ + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul w3 w2 (by positivity) (by positivity)
    _ = 3 * 9 ^ 4 * (19 + 24 * b) * S ^ (K₁ + 9) := by ring

/-! ### Differences of catalogs -/

/-- **The difference of two catalogs.** -/
theorem expS_sub (T T' : Finset (ℝ × ℝ)) (z z' : ℝ × ℝ → ℂ) : ∃ z'' : ℝ × ℝ → ℂ,
    (∀ t, expS (T ∪ T') z'' t = expS T z t - expS T' z' t) ∧
      ∑ p ∈ T ∪ T', ‖z'' p‖ ≤ ∑ p ∈ T, ‖z p‖ + ∑ p ∈ T', ‖z' p‖ := by
  classical
  have k1 : ∀ {M : Type} [AddCommMonoid M] (f : ℝ × ℝ → M),
      ∑ p ∈ T ∪ T', (if p ∈ T then f p else 0) = ∑ p ∈ T, f p := by
    intro M _ f
    rw [← sum_filter, filter_mem_eq_inter, union_inter_cancel_left]
  have k2 : ∀ {M : Type} [AddCommMonoid M] (f : ℝ × ℝ → M),
      ∑ p ∈ T ∪ T', (if p ∈ T' then f p else 0) = ∑ p ∈ T', f p := by
    intro M _ f
    rw [← sum_filter, filter_mem_eq_inter, union_inter_cancel_right]
  refine ⟨fun p => (if p ∈ T then z p else 0) - if p ∈ T' then z' p else 0, fun t => ?_, ?_⟩
  · unfold expS
    rw [← k1 (fun p => z p * (ee (p.1 * t ^ 2) * ee (p.2 * t))),
      ← k2 (fun p => z' p * (ee (p.1 * t ^ 2) * ee (p.2 * t))), ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h1 : p ∈ T <;> by_cases h2 : p ∈ T'
    · beta_reduce
      rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]
      ring
    · beta_reduce
      rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]
      ring
    · beta_reduce
      rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      ring
    · beta_reduce
      rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      ring
  · rw [← k1 fun p => ‖z p‖, ← k2 fun p => ‖z' p‖, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · by_cases h1 : p ∈ T
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1, norm_zero]
    · by_cases h1 : p ∈ T'
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1, norm_zero]

/-! ### One level -/

variable {κ : Type*}

/-- **One level.**  `catalog_sum`, when the test is at most `B₁ e^{-m} 2^{-k}` and the heights are those of
level `k`. -/
theorem level_sum [Fact ((0 : ℝ) < 16)] {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) (Z : 𝓢(ℝ, ℂ))
    (hZ : ∀ u, Z u ≠ 0 → |u| ≤ 1) (hZ1 : ∫ u, Z u = 1) {B₁ : ℝ} (hB₁ : 1 ≤ B₁) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧
    ∀ {ι : Type} [Fintype ι] (K₁ H m k : ℕ) (Qt : Atom ι)
      {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∀ {J : ℤ → Finset κ} {a : ℤ → κ → ℝ},
      (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      ∀ {i j : Fin 4}, i ≠ j → ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X →
      0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) X F →
      Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
      DepE N J (fun n k => Cl (a n k) (q n)) X F → DepE N J (fun n k => Cl (a n k) (q n)) Y G →
      ∀ {β : ℝ}, 0 ≤ β → ∀ {T : ℤ → Finset (ℝ × ℝ)} {z : ℤ → ℝ × ℝ → ℂ},
      (∀ n ∈ N, ∀ p ∈ T n, (∃ b, Cramer.VH (hgtL K₁ H m k) b ∧ p.1 = Tiny.ev (ThQ Qt) b) ∧
        (∃ b, Cramer.VH (hgtL K₁ H m k) b ∧ p.2 = Tiny.ev (ThL Qt) b) ∧
          |p.1| * q n ^ 2 ≤ hgtL K₁ H m k) →
      (∀ n ∈ N, ∑ p ∈ T n, ‖z n p‖ ≤ 2 * (hgtL K₁ H m k : ℝ)) →
      (∀ n ∈ N, ∀ ξ : ℝ, ‖∫ u, expS (T n) (z n) (q n * u) * Z u * ee (-(ξ * u))‖ ≤
        B₁ * (Real.exp (-(m : ℝ)) * (1 / 2) ^ k)) →
      (∀ n ∈ N, ∀ l ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * expS (T n) (z n) t)
        (two i j (fun y => F n l y) fun y => G n l y)‖ ≤ β * (B₁ * (Real.exp (-(m : ℝ)) * (1 / 2) ^ k)) *
          (En (Cl (a n l) (q n)) (fun y => F n l y) * En (Cl (a n l) (q n)) fun y => G n l y)) →
        ∑ n ∈ N, ∑ l ∈ J n, q n *
          ‖LocalForm.HI (q n) (fun x t => w n l x t * expS (T n) (z n) t)
            (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
          C₄ * (D + β) * (B₁ * (Real.exp (-(m : ℝ)) * (1 / 2) ^ k)) * facL ι K₁ H m k * (X * Y) := by
  obtain ⟨C₄, h0, h1⟩ := catalog_sum (κ := κ) hc hc2 Z hZ hZ1
  refine ⟨C₄, h0, ?_⟩
  intro ι _ K₁ H m k Qt N q hq0 hq J a hdis D w hD hw i j hij F G X Y hX hY hF hG hFd hGd β hβ T z hT hz
    hA hform
  set Xh := hgtL K₁ H m k with hXh
  have hXp : 1 ≤ Xh := hgtL_pos K₁ H m k
  have hXr : (1 : ℝ) ≤ Xh := by exact_mod_cast hXp
  set s := Real.exp (-(m : ℝ)) * (1 / 2 : ℝ) ^ k with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    have a1 : Real.exp (-(m : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg m))
    have a2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_one₀ a1 (by positivity) a2
  have hB0 : 0 < B₁ := by linarith
  have hres := h1 hXp (ThL Qt) (ThQ Qt) hq0 hq hdis hD hw hij hX hY hF hG hFd hGd
    (M := 2 * Xh * B₁) (B := Xh) (A := B₁ * s) (β := β) hXr (mul_pos hB0 hs0) (by
      have a1 : (Xh : ℝ) * (B₁ * s) ≤ Xh * (B₁ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs1 hB0.le) (by linarith)
      have a2 : 0 ≤ (Xh : ℝ) * B₁ := by positivity
      linarith) hβ hT (fun n hn => (hz n hn).trans
        (le_mul_of_one_le_right (by linarith) hB₁)) hA hform
  have he : B₁ * s / (4 * (2 * Xh * B₁)) = s / (8 * Xh) := by
    have b1 := hB0.ne'
    have b2 : (Xh : ℝ) ≠ 0 := by linarith
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [he] at hres
  exact hres

/-! ### The levels at one interval -/

/-- **Telescoping over the levels.** -/
theorem telescope {a r c D : ℝ} {w : ℝ → ℝ → ℂ} (hw : SK a r c D w) (hr : 0 < r) (hc : 0 < c)
    {i j : Fin 4} (hij : i ≠ j) (F G : Lp ℂ 2 (volume : Measure ℝ)) (P Δ : ℕ → ℝ → ℂ)
    (cP : ∀ k, Continuous (P k)) (cΔ : ∀ k, Continuous (Δ k)) {bP bΔ : ℕ → ℝ}
    (hP : ∀ k t, ‖P k t‖ ≤ bP k) (hΔ : ∀ k t, ‖Δ k t‖ ≤ bΔ k)
    (h : ∀ k t, Δ k t = P (k + 1) t - P k t) (K : ℕ) :
    ‖LocalForm.HI r (fun x t => w x t * P K t) (two i j (fun y => F y) fun y => G y)‖ ≤
      ‖LocalForm.HI r (fun x t => w x t * P 0 t) (two i j (fun y => F y) fun y => G y)‖ +
        ∑ k ∈ range K,
          ‖LocalForm.HI r (fun x t => w x t * Δ k t) (two i j (fun y => F y) fun y => G y)‖ := by
  induction K with
  | zero => rw [sum_range_zero, add_zero]
  | succ K ih =>
    have k1 := hw.ker hr hc (cP K).measurable ((norm_nonneg _).trans (hP K 0)) fun t _ => hP K t
    have k2 := hw.ker hr hc (cΔ K).measurable ((norm_nonneg _).trans (hΔ K 0)) fun t _ => hΔ K t
    have e : (fun x t => w x t * P (K + 1) t) = fun x t => w x t * P K t + w x t * Δ K t := by
      funext x t
      rw [h K t]
      ring
    rw [e, form_add k1 k2 hij (lp_meas F) (lp_meas G) (Lp.memLp F) (Lp.memLp G), sum_range_succ,
      ← add_assoc]
    exact (norm_add_le _ _).trans (add_le_add ih le_rfl)

/-! ### The lemma -/

/-- The geometric sum of the polynomial factors. -/
theorem geom_poly (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ℝ) (K : ℕ), 1 ≤ S →
    ∑ k ∈ range K, (1 / 2 : ℝ) ^ k * (S + k) ^ p ≤ C * S ^ p := by
  have hsum : Summable fun k : ℕ => ((k : ℝ) ^ p + 1) * (1 / 2 : ℝ) ^ k := by
    have h1 : Summable fun k : ℕ => (k : ℝ) ^ p * (1 / 2 : ℝ) ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one p (by
        rw [Real.norm_of_nonneg (by norm_num)]
        norm_num)
    have h2 : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h1.add h2).congr fun k => by ring
  set C := ∑' k : ℕ, ((k : ℝ) ^ p + 1) * (1 / 2 : ℝ) ^ k with hC
  have hC0 : 0 ≤ C := tsum_nonneg fun k => by positivity
  refine ⟨2 ^ p * C, by positivity, fun S K hS => ?_⟩
  have hpt : ∀ k ∈ range K, (1 / 2 : ℝ) ^ k * (S + k) ^ p ≤
      2 ^ p * S ^ p * (((k : ℝ) ^ p + 1) * (1 / 2 : ℝ) ^ k) := by
    intro k _
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : S + k ≤ 2 * S * max (k : ℝ) 1 := by
      have a1 : (1 : ℝ) ≤ max (k : ℝ) 1 := le_max_right _ _
      have a2 : (k : ℝ) ≤ max (k : ℝ) 1 := le_max_left _ _
      have a3 : S ≤ S * max (k : ℝ) 1 := le_mul_of_one_le_right (by linarith) a1
      have a4 : max (k : ℝ) 1 ≤ S * max (k : ℝ) 1 := le_mul_of_one_le_left (by linarith) hS
      linarith
    have h2 : (max (k : ℝ) 1) ^ p ≤ (k : ℝ) ^ p + 1 := by
      rcases le_total (k : ℝ) 1 with h | h
      · rw [max_eq_right h, one_pow]
        linarith [pow_nonneg hk p]
      · rw [max_eq_left h]
        linarith
    have h3 : (S + k) ^ p ≤ 2 ^ p * S ^ p * ((k : ℝ) ^ p + 1) := by
      refine (pow_le_pow_left₀ (by linarith) h1 p).trans ?_
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc (1 / 2 : ℝ) ^ k * (S + k) ^ p ≤ (1 / 2 : ℝ) ^ k * (2 ^ p * S ^ p * ((k : ℝ) ^ p + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum]
  have h4 : ∑ k ∈ range K, ((k : ℝ) ^ p + 1) * (1 / 2 : ℝ) ^ k ≤ C :=
    hsum.sum_le_tsum _ fun k _ => by positivity
  calc 2 ^ p * S ^ p * ∑ k ∈ range K, ((k : ℝ) ^ p + 1) * (1 / 2 : ℝ) ^ k ≤ 2 ^ p * S ^ p * C :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

theorem hgtL_mono (K₁ H m : ℕ) {k l : ℕ} (h : k ≤ l) : hgtL K₁ H m k ≤ hgtL K₁ H m l := by
  refine Nat.ceil_le_ceil (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have h1 : (k : ℝ) ≤ l := by exact_mod_cast h
  have h2 : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- The bound at level `k`. -/
def lvB (C D : ℝ) (H m p k : ℕ) (E : ℝ) : ℝ :=
  C * D * Real.exp (-(m : ℝ)) * ((1 / 2 : ℝ) ^ k * (1 + Real.log H + m + k) ^ p) * E

/-- **The approximation levels of an atom** at the scales with `e^{-m-1} < A_r ≤ e^{-m}`.  The catalogs
`T n k`, `z n k` depend on the atom and the scales only, not on the inputs.  The level `k` has error
`e^{-m} 2^{-k}`; the first catalog and the differences of consecutive ones satisfy the scale-sum
bounds `lvB`. -/
theorem atom_levels [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ (K₁ : ℕ) (C : ℝ) (p : ℕ), 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] {H : ℕ} (m : ℕ) {Qt : Atom ι}, Cx g H Qt → Detect.LZ ≤ H →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      (∀ n ∈ N, ∀ ξ, ‖tst Qt.eval bump0 (q n) ξ‖ ≤ Real.exp (-(m : ℝ))) →
      (∀ n ∈ N, ∃ ξ, Real.exp (-((m : ℝ) + 1)) < ‖tst Qt.eval bump0 (q n) ξ‖) →
      ∃ (T : ℤ → ℕ → Finset (ℝ × ℝ)) (z : ℤ → ℕ → ℝ × ℝ → ℂ),
      (∀ n ∈ N, ∀ k, (∀ p ∈ T n k, (∃ b, Cramer.VH (hgtL K₁ H m k) b ∧ p.1 = Tiny.ev (ThQ Qt) b) ∧
          (∃ b, Cramer.VH (hgtL K₁ H m k) b ∧ p.2 = Tiny.ev (ThL Qt) b) ∧
            |p.1| * q n ^ 2 ≤ hgtL K₁ H m k) ∧
        ∑ p ∈ T n k, ‖z n k p‖ ≤ hgtL K₁ H m k ∧
        ∀ t, |t| ≤ q n → ‖Qt.eval t - expS (T n k) (z n k) t‖ ≤ Real.exp (-(m : ℝ)) * (1 / 2) ^ k) ∧
      ∀ {J : ℤ → Finset κ} {a : ℤ → κ → ℝ},
      (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      (∀ n k, VonNeumann.Admissible (a n k) (q n) D (w n k)) →
      ∀ {i j : Fin 4}, i ≠ j → ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X →
      0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) X F →
      Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
      DepE N J (fun n k => Cl (a n k) (q n)) X F → DepE N J (fun n k => Cl (a n k) (q n)) Y G →
        ∑ n ∈ N, ∑ l ∈ J n, q n *
          ‖LocalForm.HI (q n) (fun x t => w n l x t * expS (T n 0) (z n 0) t)
            (two i j (fun y => F n l y) fun y => G n l y)‖ ≤ lvB C D H m p 0 (X * Y) ∧
        ∀ k : ℕ, ∑ n ∈ N, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n l x t *
            (expS (T n (k + 1)) (z n (k + 1)) t - expS (T n k) (z n k) t))
            (two i j (fun y => F n l y) fun y => G n l y)‖ ≤ lvB C D H m p (k + 1) (X * Y) := by
  obtain ⟨Z, hZ, hZ1⟩ := inner_cut
  obtain ⟨K₁, hatom⟩ := atom_level hg (ρ := 2) zero_le_two
  set bZ := ∫ u, ‖Z u‖ with hbZ
  set bF := ∫ v, ‖(𝓕⁻ Z : 𝓢(ℝ, ℂ)) v‖ with hbF
  have hbZ0 : 0 ≤ bZ := integral_nonneg fun _ => norm_nonneg _
  have hbF0 : 0 ≤ bF := integral_nonneg fun _ => norm_nonneg _
  set B₁ := 1 + bF + 3 * bZ with hB₁
  have hB1 : 1 ≤ B₁ := by linarith
  obtain ⟨C₄, c40, hlevel⟩ := level_sum (κ := κ) hc hc2 Z hZ hZ1 hB1
  obtain ⟨C₅, p, c50, hpoly⟩ := kpoly K₁
  have hCq := Weyl.Cq_nonneg
  set β₀ := 16 * VonNeumann.Cq ^ 2 + 3 with hβ₀
  have hβ0 : 0 ≤ β₀ := by positivity
  refine ⟨K₁, C₄ * (1 + β₀) * B₁ * C₅, p, by positivity, ?_⟩
  intro ι _ H m Qt hQt hLZ N q hq0 hq hup hlow
  have hH2 := hQt.base
  have hH1 : 1 ≤ H := by omega
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  set σ := Real.exp (-(m : ℝ)) with hσ
  have hσ0 : 0 < σ := Real.exp_pos _
  have hσ1 : σ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg m))
  set s : ℕ → ℝ := fun k => σ * (1 / 2) ^ k with hs
  have hs0 : ∀ k, 0 < s k := fun k => by
    show 0 < σ * (1 / 2) ^ k
    positivity
  have hs1 : ∀ k, s k ≤ 1 := fun k =>
    mul_le_one₀ hσ1 (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hss : ∀ k, s k = 2 * s (k + 1) := fun k => by
    show σ * (1 / 2) ^ k = 2 * (σ * (1 / 2) ^ (k + 1))
    rw [pow_succ]
    ring
  have cQ : Continuous Qt.eval := Weyl.eval_continuous Qt (hQt.gev.1 0).continuous hQt.supp
  -- the catalogs
  have hcat : ∀ (n : ℤ) (k : ℕ), ∃ (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ), n ∈ N →
      (∀ p ∈ T, (∃ b, Cramer.VH (hgtL K₁ H m k) b ∧ p.1 = Tiny.ev (ThQ Qt) b) ∧
        (∃ b, Cramer.VH (hgtL K₁ H m k) b ∧ p.2 = Tiny.ev (ThL Qt) b) ∧
          |p.1| * q n ^ 2 ≤ hgtL K₁ H m k) ∧
      ∑ p ∈ T, ‖z p‖ ≤ hgtL K₁ H m k ∧ ∀ t, |t| ≤ q n → ‖Qt.eval t - expS T z t‖ ≤ s k := by
    intro n k
    by_cases hn : n ∈ N
    · set δ := Real.exp (-((m : ℝ) + 1)) with hδ
      have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH1
      obtain ⟨ξ, hξ⟩ := hlow n hn
      obtain ⟨X₀, T, z, x1, x2, x3, x4, x5⟩ := hatom (ζ := bump0) (r := q n) (δ := δ) (ε := s k) hQt
        (hq0 n) Detect.bump0_cont (fun u => (Detect.bump0_le u).trans hHR)
        (fun u u' => (Detect.bump0_lip u u').trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hLZ) (norm_nonneg _)))
        (fun u hu => by
          by_contra h0
          exact absurd (bump0_support h0) (not_le.2 hu))
        (Real.exp_pos _) hδ1 (hs0 k) (hs1 k) ⟨ξ, by
          rw [tst_ft]
          have h1 : 0 < δ := Real.exp_pos _
          linarith⟩
      have hle : X₀ ≤ hgtL K₁ H m k := by
        have h1 : Real.log (1 / δ) = m + 1 := by
          rw [one_div, Real.log_inv, hδ, Real.log_exp]
          ring
        have h2 : Real.log (1 / s k) ≤ m + k := by
          rw [one_div, Real.log_inv]
          show -Real.log (σ * (1 / 2) ^ k) ≤ _
          rw [Real.log_mul hσ0.ne' (by positivity), hσ, Real.log_exp, Real.log_pow, one_div, Real.log_inv]
          have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
          linarith
        have h5 : (X₀ : ℝ) ≤ qp K₁ (Real.log H + (m + 1) + (m + k)) := by
          refine x2.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
          have h6 : 0 ≤ Real.log (1 / s k) := Real.log_nonneg ((one_le_div (hs0 k)).2 (hs1 k))
          rw [h1]
          have h7 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          exact pow_le_pow_left₀ (by linarith) (by linarith) _
        have h8 : (X₀ : ℝ) ≤ (hgtL K₁ H m k : ℝ) := h5.trans (Nat.le_ceil _)
        exact_mod_cast h8
      have hle' : (X₀ : ℝ) ≤ hgtL K₁ H m k := by exact_mod_cast hle
      refine ⟨T, z, fun _ => ⟨fun p hp => ?_, x4.trans hle', x5⟩⟩
      obtain ⟨⟨b, b1, b2⟩, ⟨b', b1', b2'⟩, b3⟩ := x3 p hp
      exact ⟨⟨b, fun o => (b1 o).mono hle, b2⟩, ⟨b', fun o => (b1' o).mono hle, b2'⟩, b3.trans hle'⟩
    · exact ⟨∅, fun _ => 0, fun h => absurd h hn⟩
  choose T z hTz using hcat
  have hdiff := fun (n : ℤ) (k : ℕ) => expS_sub (T n (k + 1)) (T n k) (z n (k + 1)) (z n k)
  choose z' hz'1 hz'2 using hdiff
  set P : ℤ → ℕ → ℝ → ℂ := fun n k => expS (T n k) (z n k) with hP
  set Δ : ℤ → ℕ → ℝ → ℂ := fun n k => expS (T n (k + 1) ∪ T n k) (z' n k) with hΔ
  have hΔe : ∀ n k t, Δ n k t = P n (k + 1) t - P n k t := fun n k t => hz'1 n k t
  -- the size of the differences
  have hΔs : ∀ n ∈ N, ∀ k t, |t| ≤ q n → ‖Δ n k t‖ ≤ 3 * s (k + 1) := by
    intro n hn k t ht
    have h1 := (hTz n (k + 1) hn).2.2 t ht
    have h2 := (hTz n k hn).2.2 t ht
    have e : Δ n k t = (Qt.eval t - P n k t) - (Qt.eval t - P n (k + 1) t) := by
      rw [hΔe]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
    rw [hss k]
    ring
  refine ⟨T, z, fun n hn k => hTz n k hn, ?_⟩
  intro J a hdis D w hD hw hwA i j hij F G X Y hX hY hF hG hFd hGd
  have hXY : 0 ≤ X * Y := mul_nonneg hX hY
  -- a function small for `|t| ≤ r` has a small test
  have hsmall : ∀ {r e : ℝ} {f : ℝ → ℂ}, 0 < r → 0 ≤ e → (∀ t, |t| ≤ r → ‖f t‖ ≤ e) → ∀ ξ : ℝ,
      ‖∫ u, f (r * u) * Z u * ee (-(ξ * u))‖ ≤ e * bZ := by
    intro r e f hr he hf ξ
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [hbZ, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) (Z.integrable.norm.const_mul e)
      (ae_of_all _ fun u => ?_)
    show ‖f (r * u) * Z u * ee (-(ξ * u))‖ ≤ e * ‖Z u‖
    rw [norm_mul, norm_mul, ee_norm, mul_one]
    by_cases h0 : Z u = 0
    · rw [h0, norm_zero, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right (hf _ ?_) (norm_nonneg _)
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (hZ u h0)
  -- forms with a small factor
  have hform : ∀ (n : ℤ) (l : κ) {e : ℝ} {f : ℝ → ℂ}, Measurable f → 0 ≤ e →
      (∀ t, |t| ≤ q n → ‖f t‖ ≤ e) → q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * f t)
        (two i j (fun y => F n l y) fun y => G n l y)‖ ≤ D * e *
          (En (Cl (a n l) (q n)) (fun y => F n l y) * En (Cl (a n l) (q n)) fun y => G n l y) := by
    intro n l e f mf he hf
    have h1 := abs_form (hq0 n) ((hw n l).ker (hq0 n) hc mf he hf) hij (lp_meas (F n l))
      (lp_meas (G n l)) (Lp.memLp (F n l)) (Lp.memLp (G n l))
    refine (mul_le_mul_of_nonneg_left h1 (hq0 n).le).trans (le_of_eq ?_)
    have h2 : q n * (q n)⁻¹ = 1 := mul_inv_cancel₀ (hq0 n).ne'
    calc q n * ((q n)⁻¹ * (D * e) * (En (Cl (a n l) (q n)) (fun y => F n l y) *
          En (Cl (a n l) (q n)) fun y => G n l y)) =
        q n * (q n)⁻¹ * (D * e * (En (Cl (a n l) (q n)) (fun y => F n l y) *
          En (Cl (a n l) (q n)) fun y => G n l y)) := by ring
      _ = _ := by rw [h2, one_mul]
  have hEE : ∀ (n : ℤ) (l : κ), 0 ≤ En (Cl (a n l) (q n)) (fun y => F n l y) *
      En (Cl (a n l) (q n)) fun y => G n l y := fun n l => mul_nonneg (En_nonneg _ _) (En_nonneg _ _)
  -- adding two kernels
  have hadd : ∀ (n : ℤ) (l : κ) {f f₁ f₂ : ℝ → ℂ} {b₁ b₂ : ℝ}, Continuous f₁ → Continuous f₂ →
      0 ≤ b₁ → 0 ≤ b₂ → (∀ t, |t| ≤ q n → ‖f₁ t‖ ≤ b₁) → (∀ t, |t| ≤ q n → ‖f₂ t‖ ≤ b₂) →
      (∀ t, f t = f₁ t + f₂ t) →
      q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * f t)
        (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
      q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * f₁ t)
        (two i j (fun y => F n l y) fun y => G n l y)‖ +
      q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * f₂ t)
        (two i j (fun y => F n l y) fun y => G n l y)‖ := by
    intro n l f f₁ f₂ b₁ b₂ c₁ c₂ hb₁ hb₂ h₁ h₂ he
    have k1 := (hw n l).ker (hq0 n) hc c₁.measurable hb₁ h₁
    have k2 := (hw n l).ker (hq0 n) hc c₂.measurable hb₂ h₂
    have e : (fun x t => w n l x t * f t) = fun x t => w n l x t * f₁ t + w n l x t * f₂ t := by
      funext x t
      rw [he t]
      ring
    rw [e, form_add k1 k2 hij (lp_meas (F n l)) (lp_meas (G n l)) (Lp.memLp (F n l))
      (Lp.memLp (G n l)), ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hq0 n).le
  obtain ⟨MQ, hMQ⟩ : ∃ MQ : ℝ, ∀ t, ‖Qt.eval t‖ ≤ MQ := ⟨_, fun t => hQt.eval_bound t⟩
  have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hMQ 0)
  -- the first level
  have hD0 : 0 ≤ D * β₀ := mul_nonneg hD hβ0
  have L0 := hlevel K₁ H m 0 Qt hq0 hq hdis hD hw hij hX hY hF hG hFd hGd (β := D * β₀) hD0
    (T := fun n => T n 0) (z := fun n => z n 0) (fun n hn => (hTz n 0 hn).1)
    (fun n hn => (hTz n 0 hn).2.1.trans (by
      have : (0 : ℝ) ≤ hgtL K₁ H m 0 := Nat.cast_nonneg _
      linarith))
    (fun n hn ξ => by
      have a1 := test_shrink hZ Detect.bump0_cont (fun u hu => bump0_one hu) (fun u hu => by
        by_contra h0
        exact absurd (bump0_support h0) (not_le.2 hu)) cQ (q n) (hup n hn) ξ
      have a2 := hsmall (f := fun t => P n 0 t - Qt.eval t) (hq0 n) (hs0 0).le (fun t ht => by
        rw [norm_sub_rev]
        exact (hTz n 0 hn).2.2 t ht) ξ
      have cr : Continuous fun u : ℝ => q n * u := continuous_const.mul continuous_id
      have i1 := test_int Z (cQ.comp cr) (fun u => hMQ (q n * u)) ξ
      have i2 := test_int Z ((expS_cont (T n 0) (z n 0)).comp cr)
        (fun u => expS_le (T n 0) (z n 0) (q n * u)) ξ
      have a3 : ∫ u, expS (T n 0) (z n 0) (q n * u) * Z u * ee (-(ξ * u)) =
          (∫ u, Qt.eval (q n * u) * Z u * ee (-(ξ * u))) +
            ∫ u, (P n 0 (q n * u) - Qt.eval (q n * u)) * Z u * ee (-(ξ * u)) := by
        have a4 : ∫ u, (P n 0 (q n * u) - Qt.eval (q n * u)) * Z u * ee (-(ξ * u)) =
            (∫ u, expS (T n 0) (z n 0) (q n * u) * Z u * ee (-(ξ * u))) -
              ∫ u, Qt.eval (q n * u) * Z u * ee (-(ξ * u)) := by
          refine Eq.trans ?_ (integral_sub i2 i1)
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          show (expS (T n 0) (z n 0) (q n * u) - Qt.eval (q n * u)) * Z u * ee (-(ξ * u)) =
            expS (T n 0) (z n 0) (q n * u) * Z u * ee (-(ξ * u)) -
              Qt.eval (q n * u) * Z u * ee (-(ξ * u))
          ring
        rw [a4]
        ring
      show ‖∫ u, expS (T n 0) (z n 0) (q n * u) * Z u * ee (-(ξ * u))‖ ≤ B₁ * s 0
      rw [a3]
      refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
      have a5 : s 0 = σ := by
        show σ * (1 / 2) ^ 0 = σ
        rw [pow_zero, mul_one]
      show σ * bF + s 0 * bZ ≤ B₁ * s 0
      rw [a5]
      have a6 : 0 ≤ σ * bZ := by positivity
      have a7 : B₁ * σ = σ * bF + σ * bZ + (σ + 2 * (σ * bZ)) := by
        rw [hB₁]
        ring
      rw [a7]
      linarith)
    (fun n hn l hl => by
      have a1 := single_scale (hq0 n) hD (hwA n l) cQ.measurable Detect.bump0_cont.measurable hMQ
        Detect.bump0_le (fun u hu => bump0_one hu) (fun u hu => by
          by_contra h0
          exact absurd (bump0_support h0) (not_le.2 hu)) (hup n hn) hij (lp_meas (F n l))
        (lp_meas (G n l)) (Lp.memLp (F n l)) (Lp.memLp (G n l))
      have hdf : ∀ t, |t| ≤ q n → ‖P n 0 t - Qt.eval t‖ ≤ s 0 := fun t ht => by
        rw [norm_sub_rev]
        exact (hTz n 0 hn).2.2 t ht
      have cdf : Continuous fun t => P n 0 t - Qt.eval t := (expS_cont _ _).sub cQ
      have a2 := hform n l cdf.measurable (hs0 0).le hdf
      have a3 := hadd n l (f := P n 0) cQ cdf hMQ0 (hs0 0).le (fun t _ => hMQ t) hdf fun t =>
        (add_sub_cancel _ _).symm
      have a4 := mul_le_mul_of_nonneg_left a1 (hq0 n).le
      set EE := En (Cl (a n l) (q n)) (fun y => F n l y) * En (Cl (a n l) (q n)) fun y => G n l y
        with hEEd
      have hE0 : 0 ≤ EE := hEE n l
      have a5 : s 0 = σ := by
        show σ * (1 / 2) ^ 0 = σ
        rw [pow_zero, mul_one]
      have h2 : q n * (q n)⁻¹ = 1 := mul_inv_cancel₀ (hq0 n).ne'
      have a6 : q n * (16 * VonNeumann.Cq ^ 2 * D * σ * (q n)⁻¹ * EE) =
          16 * VonNeumann.Cq ^ 2 * D * σ * EE := by
        calc _ = q n * (q n)⁻¹ * (16 * VonNeumann.Cq ^ 2 * D * σ * EE) := by ring
          _ = _ := by rw [h2, one_mul]
      rw [a6] at a4
      show q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * P n 0 t) _‖ ≤ D * β₀ * (B₁ * s 0) * EE
      refine a3.trans ((add_le_add a4 a2).trans ?_)
      rw [a5]
      have a7 : 16 * VonNeumann.Cq ^ 2 * D * σ * EE + D * σ * EE ≤ D * β₀ * σ * EE := by
        have a8 : D * β₀ * σ * EE = 16 * VonNeumann.Cq ^ 2 * D * σ * EE + D * σ * EE +
            2 * (D * σ * EE) := by
          rw [hβ₀]
          ring
        have a9 : 0 ≤ D * σ * EE := by positivity
        rw [a8]
        linarith
      refine a7.trans (mul_le_mul_of_nonneg_right ?_ hE0)
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hσ0.le hB1) hD0)
  -- the differences
  have L1 := fun k : ℕ => hlevel K₁ H m (k + 1) Qt hq0 hq hdis hD hw hij hX hY hF hG hFd hGd
    (β := D * β₀) hD0 (T := fun n => T n (k + 1) ∪ T n k) (z := fun n => z' n k)
    (fun n hn P' hP' => by
      rcases mem_union.1 hP' with h1 | h1
      · exact (hTz n (k + 1) hn).1 P' h1
      · obtain ⟨⟨b, b1, b2⟩, ⟨b', b1', b2'⟩, b3⟩ := (hTz n k hn).1 P' h1
        have hle := hgtL_mono K₁ H m (Nat.le_succ k)
        exact ⟨⟨b, fun o => (b1 o).mono hle, b2⟩, ⟨b', fun o => (b1' o).mono hle, b2'⟩,
          b3.trans (by exact_mod_cast hle)⟩)
    (fun n hn => by
      have hle : (hgtL K₁ H m k : ℝ) ≤ hgtL K₁ H m (k + 1) := by
        exact_mod_cast hgtL_mono K₁ H m (Nat.le_succ k)
      have h1 := (hTz n (k + 1) hn).2.1
      have h2 := (hTz n k hn).2.1
      have h3 := hz'2 n k
      show ∑ p ∈ T n (k + 1) ∪ T n k, ‖z' n k p‖ ≤ 2 * (hgtL K₁ H m (k + 1) : ℝ)
      linarith)
    (fun n hn ξ => by
      have h1 := hs0 (k + 1)
      refine (hsmall (f := Δ n k) (hq0 n) (by linarith : 0 ≤ 3 * s (k + 1)) (hΔs n hn k) ξ).trans ?_
      show 3 * s (k + 1) * bZ ≤ B₁ * s (k + 1)
      have h2 : B₁ * s (k + 1) = 3 * s (k + 1) * bZ + s (k + 1) * (1 + bF) := by
        rw [hB₁]
        ring
      have h3 : 0 ≤ s (k + 1) * (1 + bF) := mul_nonneg h1.le (by linarith)
      rw [h2]
      linarith)
    (fun n hn l hl => by
      have h1 := hs0 (k + 1)
      refine (hform n l (expS_cont _ _).measurable (by linarith : 0 ≤ 3 * s (k + 1))
        (hΔs n hn k)).trans (mul_le_mul_of_nonneg_right ?_ (hEE n l))
      show D * (3 * s (k + 1)) ≤ D * β₀ * (B₁ * s (k + 1))
      have h2 : 3 ≤ β₀ * B₁ := by
        have h3 : 3 ≤ β₀ := by
          have : 0 ≤ 16 * VonNeumann.Cq ^ 2 := by positivity
          linarith
        exact h3.trans (le_mul_of_one_le_right hβ0 hB1)
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h1.le) hD
      refine h4.trans (le_of_eq ?_)
      ring)
  -- the bound of the level `k`
  have hbd : ∀ k : ℕ, C₄ * (D + D * β₀) * (B₁ * (Real.exp (-(m : ℝ)) * (1 / 2) ^ k)) *
      facL ι K₁ H m k * (X * Y) ≤ lvB (C₄ * (1 + β₀) * B₁ * C₅) D H m p k (X * Y) := by
    intro k
    have h1 := hpoly (ι := ι) m k hH1 hQt.dim
    have h2 : 0 ≤ C₄ * (D + D * β₀) * (B₁ * (Real.exp (-(m : ℝ)) * (1 / 2) ^ k)) := by positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) hXY).trans (le_of_eq ?_)
    unfold lvB
    ring
  refine ⟨L0.trans (hbd 0), fun k => ?_⟩
  refine le_trans (le_of_eq ?_) ((L1 k).trans (hbd (k + 1)))
  refine sum_congr rfl fun n _ => sum_congr rfl fun l _ => ?_
  have e : (fun x t => w n l x t * (expS (T n (k + 1)) (z n (k + 1)) t - expS (T n k) (z n k) t)) =
      fun x t => w n l x t * expS (T n (k + 1) ∪ T n k) (z' n k) t := by
    funext x t
    rw [hz'1 n k t]
  rw [e]

/-- **Truncation at level `K`.**  Consequence of the level bounds: replacing the function `Q` by its
catalog at level `K` costs `O(e^{-m} 2^{-K})` in the absolute scale-sum norm. -/
theorem trunc_level {c : ℝ} (hc : 0 < c) (p : ℕ) :
    ∃ C₆ : ℝ, 0 ≤ C₆ ∧ ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) →
      ∀ {J : ℤ → Finset κ} {a : ℤ → κ → ℝ} {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D →
      (∀ n k, SK (a n k) (q n) c D (w n k)) → ∀ {i j : Fin 4}, i ≠ j →
      ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y →
      DepE N J (fun n k => Cl (a n k) (q n)) X F → DepE N J (fun n k => Cl (a n k) (q n)) Y G →
      ∀ {Q : ℝ → ℂ} {P : ℤ → ℕ → ℝ → ℂ} {bP : ℤ → ℕ → ℝ}, Continuous Q → (∀ n k, Continuous (P n k)) →
      (∀ n k t, ‖P n k t‖ ≤ bP n k) → ∀ {C : ℝ} {H m : ℕ}, 0 ≤ C →
      (∀ n ∈ N, ∀ k t, |t| ≤ q n → ‖Q t - P n k t‖ ≤ Real.exp (-(m : ℝ)) * (1 / 2) ^ k) →
      (∀ k : ℕ, ∑ n ∈ N, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n)
        (fun x t => w n l x t * (P n (k + 1) t - P n k t))
          (two i j (fun y => F n l y) fun y => G n l y)‖ ≤ lvB C D H m p (k + 1) (X * Y)) →
      ∀ K : ℕ, ∑ n ∈ N, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * (Q t - P n K t))
          (two i j (fun y => F n l y) fun y => G n l y)‖ ≤ lvB (C * C₆) D H m p K (X * Y) := by
  obtain ⟨C₆, c60, hgeom⟩ := geom_poly p
  refine ⟨C₆, c60, ?_⟩
  intro N q hq0 J a D w hD hw i j hij F G X Y hX hY hFd hGd Q P bP cQ cP hbP C H m hC hQP hlev K
  have hXY : 0 ≤ X * Y := mul_nonneg hX hY
  set σ := Real.exp (-(m : ℝ)) with hσ
  have hσ0 : 0 < σ := Real.exp_pos _
  set S₁ := 1 + Real.log H + m + K with hS₁
  have hS1 : 1 ≤ S₁ := by
    have h1 : 0 ≤ Real.log H := Real.log_natCast_nonneg H
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  set V := C * D * σ * (1 / 2) ^ K * (X * Y) with hV
  have hV0 : 0 ≤ V := by positivity
  -- the levels `K, K+1, …` and their differences
  have hfin : ∀ M : ℕ, ∑ n ∈ N, ∑ l ∈ J n, q n *
      ‖LocalForm.HI (q n) (fun x t => w n l x t * (Q t - P n K t))
        (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
      V * (C₆ * S₁ ^ p) + D * ((N.card : ℝ) * (σ * (1 / 2) ^ (K + M))) * (X * Y) := by
    intro M
    have hpt : ∀ n ∈ N, ∀ l ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * (Q t - P n K t))
        (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
        (∑ k ∈ range M, q n * ‖LocalForm.HI (q n)
          (fun x t => w n l x t * (P n (K + k + 1) t - P n (K + k) t))
          (two i j (fun y => F n l y) fun y => G n l y)‖) +
        q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * (Q t - P n (K + M) t))
          (two i j (fun y => F n l y) fun y => G n l y)‖ := by
      intro n hn l _
      have hqn := (hq0 n).le
      have hbn : ∀ k, 0 ≤ bP n k := fun k => (norm_nonneg _).trans (hbP n k 0)
      -- the differences from level `K`
      have a2 := telescope (hw n l) (hq0 n) hc hij (F n l) (G n l)
        (fun k t => P n (K + k) t - P n K t) (fun k t => P n (K + k + 1) t - P n (K + k) t)
        (fun k => (cP _ _).sub (cP _ _)) (fun k => (cP _ _).sub (cP _ _))
        (bP := fun k => bP n (K + k) + bP n K) (bΔ := fun k => bP n (K + k + 1) + bP n (K + k))
        (fun k t => (norm_sub_le _ _).trans (add_le_add (hbP _ _ _) (hbP _ _ _)))
        (fun k t => (norm_sub_le _ _).trans (add_le_add (hbP _ _ _) (hbP _ _ _)))
        (fun k t => by
          show P n (K + k + 1) t - P n (K + k) t =
            P n (K + (k + 1)) t - P n K t - (P n (K + k) t - P n K t)
          rw [← add_assoc]
          ring) M
      have a0 : LocalForm.HI (q n) (fun x t => w n l x t * (P n (K + 0) t - P n K t))
          (two i j (fun y => F n l y) fun y => G n l y) = 0 := by
        have e : (fun x t => w n l x t * (P n (K + 0) t - P n K t)) = fun _ _ => 0 := by
          funext x t
          rw [add_zero, sub_self, mul_zero]
        rw [e, form_two hij]
        simp only [zero_mul, integral_zero, mul_zero]
      have a1 : ‖LocalForm.HI (q n) (fun x t => w n l x t * (P n (K + M) t - P n K t))
          (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
          ∑ k ∈ range M, ‖LocalForm.HI (q n)
            (fun x t => w n l x t * (P n (K + k + 1) t - P n (K + k) t))
            (two i j (fun y => F n l y) fun y => G n l y)‖ := by
        refine a2.trans (le_of_eq ?_)
        show ‖LocalForm.HI (q n) (fun x t => w n l x t * (P n (K + 0) t - P n K t))
          (two i j (fun y => F n l y) fun y => G n l y)‖ + _ = _
        rw [a0, norm_zero, zero_add]
      -- adding the remainder
      have k1 := (hw n l).ker (hq0 n) hc ((cP n (K + M)).sub (cP n K)).measurable
        (add_nonneg (hbn (K + M)) (hbn K)) fun t _ =>
          (norm_sub_le _ _).trans (add_le_add (hbP _ _ t) (hbP _ _ t))
      have k2 := (hw n l).ker (hq0 n) hc (cQ.sub (cP n (K + M))).measurable
        (by positivity : 0 ≤ σ * (1 / 2) ^ (K + M)) fun t ht => hQP n hn (K + M) t ht
      have e : (fun x t => w n l x t * (Q t - P n K t)) = fun x t =>
          w n l x t * (P n (K + M) t - P n K t) + w n l x t * (Q t - P n (K + M) t) := by
        funext x t
        ring
      rw [e, form_add (W := fun x t => w n l x t * (P n (K + M) t - P n K t)) (W' := fun x t => w n l x t * (Q t - P n (K + M) t)) k1 k2 hij (lp_meas (F n l)) (lp_meas (G n l)) (Lp.memLp (F n l))
        (Lp.memLp (G n l)), ← mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a1 le_rfl)) hqn
    refine (sum_le_sum fun n hn => sum_le_sum fun l hl => hpt n hn l hl).trans ?_
    simp only [sum_add_distrib]
    have r1 := small_sum hc hq0 hD hw hij (η := fun _ => σ * (1 / 2) ^ (K + M))
      (fun _ _ => by positivity) (e := fun n _ t => Q t - P n (K + M) t)
      (fun n _ => (cQ.sub (cP _ _)).measurable) (fun n hn _ _ t ht => hQP n hn (K + M) t ht) hX hY
      hFd hGd
    rw [sum_const, nsmul_eq_mul] at r1
    refine add_le_add ?_ r1
    have r2 : ∑ n ∈ N, ∑ l ∈ J n, ∑ k ∈ range M, q n * ‖LocalForm.HI (q n)
          (fun x t => w n l x t * (P n (K + k + 1) t - P n (K + k) t))
          (two i j (fun y => F n l y) fun y => G n l y)‖ =
        ∑ k ∈ range M, ∑ n ∈ N, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n)
          (fun x t => w n l x t * (P n (K + k + 1) t - P n (K + k) t))
          (two i j (fun y => F n l y) fun y => G n l y)‖ := by
      rw [sum_comm]
      exact sum_congr rfl fun n _ => sum_comm
    rw [r2]
    have r3 : ∀ k ∈ range M, ∑ n ∈ N, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n)
          (fun x t => w n l x t * (P n (K + k + 1) t - P n (K + k) t))
          (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
        V * ((1 / 2 : ℝ) ^ (k + 1) * (S₁ + ((k + 1 : ℕ) : ℝ)) ^ p) := by
      intro k _
      refine (hlev (K + k)).trans (le_of_eq ?_)
      unfold lvB
      have e1 : 1 + Real.log H + m + ((K + k + 1 : ℕ) : ℝ) = S₁ + ((k + 1 : ℕ) : ℝ) := by
        rw [hS₁]
        push_cast
        ring
      have e2 : (1 / 2 : ℝ) ^ (K + k + 1) = (1 / 2) ^ K * (1 / 2) ^ (k + 1) := by
        rw [add_assoc, pow_add]
      rw [e1, e2, hV]
      ring
    have r5 := mul_le_mul_of_nonneg_left (hgeom S₁ (M + 1) hS1) hV0
    rw [sum_range_succ', mul_add, mul_sum] at r5
    refine (sum_le_sum r3).trans (le_trans ?_ r5)
    refine le_add_of_nonneg_right (mul_nonneg hV0 ?_)
    positivity
  have hlim : ∑ n ∈ N, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n)
      (fun x t => w n l x t * (Q t - P n K t))
      (two i j (fun y => F n l y) fun y => G n l y)‖ ≤ V * (C₆ * S₁ ^ p) := by
    refine le_of_forall_pos_le_add fun e he => ?_
    set A := D * (N.card : ℝ) * σ * (X * Y) + 1 with hA
    have hA0 : 0 < A := by
      have : 0 ≤ D * (N.card : ℝ) * σ * (X * Y) := by positivity
      linarith
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos he hA0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine (hfin M).trans (add_le_add le_rfl ?_)
    have h1 : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
    have h0 : (1 / 2 : ℝ) ^ (K + M) ≤ (1 / 2) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left M K)
    have h2 : D * ((N.card : ℝ) * (σ * (1 / 2) ^ (K + M))) * (X * Y) ≤ A * (1 / 2) ^ M := by
      have h3 : 0 ≤ D * (N.card : ℝ) * σ * (X * Y) := by positivity
      have e1 : D * ((N.card : ℝ) * (σ * (1 / 2) ^ (K + M))) * (X * Y) =
          D * (N.card : ℝ) * σ * (X * Y) * (1 / 2) ^ (K + M) := by ring
      rw [e1]
      exact (mul_le_mul_of_nonneg_left h0 h3).trans (mul_le_mul_of_nonneg_right (by linarith) h1)
    refine h2.trans ?_
    rw [lt_div_iff₀ hA0, mul_comm] at hM
    exact hM.le
  refine hlim.trans (le_of_eq ?_)
  unfold lvB
  rw [hV]
  ring

/-- **Lemma 5.1.**  `Q` is an atom of complexity at most `H`, in `t`; the scales `N` have
`e^{-m-1} < A_r ≤ e^{-m}`, where `A_r` is the supremum of the Fourier test with the cutoff `bump0`.  The
two inputs are admissible sequences (`Adm` and `DepE`; see `adm_fixed`, `adm_energy`, `adm_comp` and
`dep_fixed`, `dep_energy`, `dep_comp`), with constants `X` and `Y`.  Then the absolute scale sum is at
most `e^{-m} (1 + m + log H)^p`, up to a constant, times `X Y`.  Neither the constant nor `p` depends on
the number of scales or of intervals.  The bounded multipliers `ψ_a, ψ_b` of the paper are part of the
inputs. -/
theorem lemma_5_1 [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] {H : ℕ} (m : ℕ) {Qt : Atom ι}, Cx g H Qt → Detect.LZ ≤ H →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      (∀ n ∈ N, ∀ ξ, ‖tst Qt.eval bump0 (q n) ξ‖ ≤ Real.exp (-(m : ℝ))) →
      (∀ n ∈ N, ∃ ξ, Real.exp (-((m : ℝ) + 1)) < ‖tst Qt.eval bump0 (q n) ξ‖) →
      ∀ {J : ℤ → Finset κ} {a : ℤ → κ → ℝ},
      (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      (∀ n k, VonNeumann.Admissible (a n k) (q n) D (w n k)) →
      ∀ {i j : Fin 4}, i ≠ j → ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X →
      0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) X F →
      Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
      DepE N J (fun n k => Cl (a n k) (q n)) X F → DepE N J (fun n k => Cl (a n k) (q n)) Y G →
        ∑ n ∈ N, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * Qt.eval t)
          (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
          C * D * Real.exp (-(m : ℝ)) * (1 + Real.log H + m) ^ p * (X * Y) := by
  obtain ⟨K₁, C, p, hC, hlv⟩ := atom_levels (κ := κ) hg hc hc2
  obtain ⟨C₆, c60, htr⟩ := trunc_level (κ := κ) hc p
  refine ⟨C + C * C₆, p, by positivity, ?_⟩
  intro ι _ H m Qt hQt hLZ N q hq0 hq hup hlow J a hdis D w hD hw hwA i j hij F G X Y hX hY hF hG hFd hGd
  obtain ⟨T, z, hTz, hin⟩ := hlv m hQt hLZ hq0 hq hup hlow
  obtain ⟨L0, L1⟩ := hin hdis hD hw hwA hij hX hY hF hG hFd hGd
  have cQ : Continuous Qt.eval := Weyl.eval_continuous Qt (hQt.gev.1 0).continuous hQt.supp
  have htr' := htr hq0 hD hw hij hX hY hFd hGd cQ (P := fun n k => expS (T n k) (z n k))
    (bP := fun n k => ∑ p ∈ T n k, ‖z n k p‖) (fun n k => expS_cont _ _)
    (fun n k t => expS_le _ _ t) hC (fun n hn k t ht => (hTz n hn k).2.2 t ht) L1 0
  have hpt : ∀ n ∈ N, ∀ l ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * Qt.eval t)
      (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
      q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * expS (T n 0) (z n 0) t)
        (two i j (fun y => F n l y) fun y => G n l y)‖ +
      q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * (Qt.eval t - expS (T n 0) (z n 0) t))
        (two i j (fun y => F n l y) fun y => G n l y)‖ := by
    intro n hn l _
    have k1 := (hw n l).ker (hq0 n) hc (expS_cont (T n 0) (z n 0)).measurable
      (sum_nonneg fun _ _ => norm_nonneg _) fun t _ => expS_le (T n 0) (z n 0) t
    have k2 := (hw n l).ker (hq0 n) hc (cQ.sub (expS_cont (T n 0) (z n 0))).measurable
      (by positivity : 0 ≤ Real.exp (-(m : ℝ)) * (1 / 2) ^ 0) fun t ht => (hTz n hn 0).2.2 t ht
    have e : (fun x t => w n l x t * Qt.eval t) = fun x t => w n l x t * expS (T n 0) (z n 0) t +
        w n l x t * (Qt.eval t - expS (T n 0) (z n 0) t) := by
      funext x t
      ring
    rw [e, form_add (W := fun x t => w n l x t * expS (T n 0) (z n 0) t) (W' := fun x t => w n l x t * (Qt.eval t - expS (T n 0) (z n 0) t)) k1 k2 hij (lp_meas (F n l)) (lp_meas (G n l)) (Lp.memLp (F n l))
      (Lp.memLp (G n l)), ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hq0 n).le
  refine (sum_le_sum fun n hn => sum_le_sum fun l hl => hpt n hn l hl).trans ?_
  simp only [sum_add_distrib]
  refine (add_le_add L0 htr').trans (le_of_eq ?_)
  unfold lvB
  rw [Nat.cast_zero, add_zero, pow_zero]
  ring

end

end TrilinearHilbert.Manuscript.MeanZero
