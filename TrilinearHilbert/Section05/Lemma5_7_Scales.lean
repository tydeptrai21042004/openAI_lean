/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section03.Lemma3_5
import TrilinearHilbert.Section04.Lemma4_3
import TrilinearHilbert.Section04.Lemma4_6
import TrilinearHilbert.Section05.Lemma5_1

/-!
# Lemma 5.7: gap scales and chart expansion

## Contents

1. Lemma 5.7 (p. 37): the chart expansion, uniformly in the horizontal position
2. Lemma 5.7 (pp. 37–38): the gap scales and the marginal cancellation
3. Lemma 5.7 (pp. 37–38): one gap scale
4. Lemma 5.7 (pp. 37–38): the number of active scales of a chart
5. Lemma 5.7 (p. 37): products of chart atoms in several variables
6. Lemma 5.7 (p. 38), last step, and Proposition 5.8 (p. 38): dyadic bands and minima
7. Lemma 4.2 for charts in several variables (p. 15)
-/

/-!
# Lemma 5.7 (p. 37): the chart expansion, uniformly in the horizontal position

`chart_app` of `Section04/Lemma4_6.lean` expands a chart along one line `u = tθ`.  In Lemma 5.7 the horizontal
position is a linear function of three variables.  Here the expansion is stated for all `u` with `|Q u| ≤ S` at
once: the coefficients and the rational frequencies do not depend on `u`.

* **`chart_unif`** — the uniform expansion, from Lemma 4.4;
* **`chart_level`** — the same with all constants chosen: count, height and mass at most `qp K y`.
-/

namespace TrilinearHilbert.Manuscript.Weyl

open MeasureTheory Finset Matrix TagPath Cramer Chart Quasi Reduction
open scoped Classical Real

noncomputable section

variable {ι : Type} [Fintype ι]

/-- **The chart expansion for all horizontal positions.** -/
theorem chart_unif {g H K S q₀ P L : ℕ} (hg : 5 ≤ g) {C Q : Matrix ι ι ℚ}
    (hCH : ∀ i j, BH H (C i j)) (hQ : ∀ i j, BH K (Q i j))
    (hiso : ∀ x x' : ι → ℝ, sk C (x - rm Q *ᵥ x) (x' - rm Q *ᵥ x') = 0) (hH : 1 ≤ H) (hq : 1 ≤ q₀)
    (hP : 1 ≤ P) (hqQ : ∀ i j, ∃ z : ℤ, (q₀ : ℚ) * Q i j = z)
    (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z) (hPL : 2 * P ∣ L) (hL : 4 * rad4 S H < L)
    (hS : 1 ≤ S) {χ : (ι → ℝ) → ℂ} (hχ : Gev g H χ) (hs : Supp χ H) (n₀ : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (σ : J → ι → ℚ),
      (∀ j i, BH (hgt4 (Fintype.card ι) H K S q₀ P L n₀) (σ j i)) ∧
      ∑ j, ‖c j‖ ≤ pairs4 (Fintype.card ι) H K S q₀ L * (2 * mass4 g (Fintype.card ι) H K S q₀ L) ∧
      ∀ u : ι → ℝ, (∀ i, |(rm Q *ᵥ u) i| ≤ S) →
        ‖ep (-(1 / 2 * bf C u u + 1 / 2 * sk C (u - rm Q *ᵥ u) (rm Q *ᵥ u))) * ∑' n, termU χ C u n -
          ∑ j, c j * ep (∑ i, (σ j i : ℝ) * u i)‖ ≤
        pairs4 (Fintype.card ι) H K S q₀ L * (2 * mass4 g (Fintype.card ι) H K S q₀ L / 2 ^ n₀) := by
  set D := Fintype.card ι with hD
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hA0 : 0 ≤ ampK D H K S q₀ := zero_le_one.trans (one_le_ampK hH hq)
  have hcardJ : Fintype.card (ι ⊕ ι) = D + D := by rw [Fintype.card_sum]
  have hmass : 0 ≤ mass4 g D H K S q₀ L := shellK_nonneg (mul_nonneg hA0 hL0.le) _ _
  obtain ⟨KK, hKK⟩ : ∃ KK, KK = kbox ι (nk D H K S q₀) ×ˢ res ι L := ⟨_, rfl⟩
  -- one pair `(k, a)`
  have hone : ∀ z ∈ KK, ∃ c : (Fin (Fintype.card (ι ⊕ ι) + 1) → ℤ) → ℂ,
      ∑ ν ∈ zbox (Fintype.card (ι ⊕ ι) + 1) n₀, ‖c ν‖ ≤ 2 * mass4 g D H K S q₀ L ∧
      ∀ u : ι → ℝ, ‖ep (-(1 / 2 * sk C (u - rm Q *ᵥ u) ((1 / (q₀ : ℝ)) • lat z.1))) *
          amp4 C Q χ S q₀ z.1 (fun j => (L : ℝ) * (pt4 Q L u z.2 j - (round (pt4 Q L u z.2 j) : ℝ))) -
        ∑ ν ∈ zbox (Fintype.card (ι ⊕ ι) + 1) n₀, c ν * ep (∑ i, ((freq C Q q₀ L z.1
          (fun j => ν (emb (Sum.inl j))) (fun j => ν (emb (Sum.inr j))) i : ℚ) : ℝ) * u i)‖ ≤
        2 * mass4 g D H K S q₀ L / 2 ^ n₀ := by
    rintro ⟨k, a⟩ hka
    have hgev := amp4_gev hg hCH hQ hχ hs hH hS hq k
    obtain ⟨c, c1, c2⟩ := box_expansion (by omega : 1 ≤ g) hA0 hgev
      (R := rad4 S H) (L := L) (fun z hz j => amp4_support hS hs hz j) hL
    have c1' : ∀ n, ∑ v : PhaseShell (Fintype.card (ι ⊕ ι) + 1) n, ‖c v.1‖ ≤
        mass4 g D H K S q₀ L / ((2 : ℝ) ^ n) ^ 2 := by
      intro n
      have h := c1 2 n
      have e : shellK g (ampK D H K S q₀ * L) (Fintype.card (ι ⊕ ι)) 2 = mass4 g D H K S q₀ L := by
        unfold mass4
        rw [hcardJ]
      rw [e] at h
      exact h
    have key : ∀ (u : ι → ℝ), HasSum (fun ν => c ν *
        (ep (-(1 / 2 * sk C (u - rm Q *ᵥ u) ((1 / (q₀ : ℝ)) • lat k))) *
          ∏ j, ep ((ν (emb j) : ℝ) * pt4 Q L u a j)))
        (ep (-(1 / 2 * sk C (u - rm Q *ᵥ u) ((1 / (q₀ : ℝ)) • lat k))) *
          amp4 C Q χ S q₀ k fun j => (L : ℝ) * (pt4 Q L u a j - (round (pt4 Q L u a j) : ℝ))) := by
      intro u
      exact ((c2 (pt4 Q L u a)).mul_left _).congr_fun fun ν => mul_left_comm _ _ _
    have hnorm : ∀ (u : ι → ℝ) (ν : Fin (Fintype.card (ι ⊕ ι) + 1) → ℤ),
        ‖ep (-(1 / 2 * sk C (u - rm Q *ᵥ u) ((1 / (q₀ : ℝ)) • lat k))) *
          ∏ j, ep ((ν (emb j) : ℝ) * pt4 Q L u a j)‖ = 1 := by
      intro u ν
      rw [ep_sum, norm_mul, ep_norm, ep_norm, one_mul]
    refine ⟨fun ν => c ν * ep (-∑ j, (ν (emb (Sum.inr j)) : ℝ) * (a j / L)), ?_, fun u => ?_⟩
    · refine le_trans (le_of_eq (sum_congr rfl fun ν _ => ?_))
        (trunc_series hmass c1' n₀ (hnorm 0) (key 0)).1
      show ‖c ν * ep (-∑ j, (ν (emb (Sum.inr j)) : ℝ) * (a j / L))‖ = _
      rw [norm_mul, ep_norm, mul_one]
    · have h1 := (trunc_series hmass c1' n₀ (hnorm u) (key u)).2
      refine le_trans (le_of_eq ?_) h1
      congr 2
      refine sum_congr rfl fun ν _ => ?_
      show c ν * ep (-∑ j, (ν (emb (Sum.inr j)) : ℝ) * (a j / L)) * ep (∑ i, ((freq C Q q₀ L k
        (fun j => ν (emb (Sum.inl j))) (fun j => ν (emb (Sum.inr j))) i : ℚ) : ℝ) * u i) = _
      rw [ep_sum, mul_assoc, ← ep_add, ← ep_add]
      congr 2
      rw [freq_apply C Q q₀ L k (fun j => ν (emb (Sum.inl j))) (fun j => ν (emb (Sum.inr j))) u]
      have e2 : ∑ j : ι ⊕ ι, (ν (emb j) : ℝ) * pt4 Q L u a j =
          ∑ i, (ν (emb (Sum.inl i)) : ℝ) * ((rm Q *ᵥ u) i / L) +
            (∑ j, (ν (emb (Sum.inr j)) : ℝ) * (u j / L) - ∑ j, (ν (emb (Sum.inr j)) : ℝ) * (a j / L)) := by
        rw [Fintype.sum_sum_type, ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        show (ν (emb (Sum.inr j)) : ℝ) * ((u j - a j) / L) = _
        ring
      rw [e2]
      ring
  choose c hc1 hc2 using hone
  have hcard : KK.card = pairs4 D H K S q₀ L := by
    rw [hKK, card_product, kbox_card, res_card]
    rfl
  have hν : ∀ (ν : zbox (Fintype.card (ι ⊕ ι) + 1) n₀) (j : ι ⊕ ι),
      |((ν.1 (emb j) : ℤ) : ℝ)| ≤ ((2 ^ n₀ : ℕ) : ℝ) := by
    intro ν j
    push_cast
    exact zbox_mem ν.2 _
  refine ⟨KK × zbox (Fintype.card (ι ⊕ ι) + 1) n₀, inferInstance,
    fun p => ep (-(1 / 2 * bf C (lat p.1.1.2) (lat p.1.1.2))) * c p.1.1 p.1.2 p.2.1,
    fun p => freq C Q q₀ L p.1.1.1 (fun j => p.2.1 (emb (Sum.inl j))) (fun j => p.2.1 (emb (Sum.inr j))),
    fun p i => ?_, ?_, fun u hu => ?_⟩
  · have hz : ∀ z ∈ KK, ∀ j, |z.1 j| ≤ (nk D H K S q₀ : ℤ) := by
      intro z h
      rw [hKK] at h
      exact mem_kbox.1 (mem_product.1 h).1
    have hk := hz p.1.1 p.1.2
    exact freq_height hCH hQ hq hP hL1 hqQ hC (N := nk D H K S q₀) (V := 2 ^ n₀)
      (fun j => by exact_mod_cast hk j) (fun j => hν p.2 _) (fun j => hν p.2 _) i
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ z : KK, ∑ ν : zbox (Fintype.card (ι ⊕ ι) + 1) n₀,
        ‖ep (-(1 / 2 * bf C (lat z.1.2) (lat z.1.2))) * c z.1 z.2 ν.1‖ ≤ 2 * mass4 g D H K S q₀ L := by
      intro z
      refine le_trans (le_of_eq ?_) (hc1 z.1 z.2)
      rw [← sum_coe_sort (zbox (Fintype.card (ι ⊕ ι) + 1) n₀) fun ν => ‖c z.1 z.2 ν‖]
      exact sum_congr rfl fun ν _ => by rw [norm_mul, ep_norm, one_mul]
    refine (sum_le_sum fun z _ => h1 z).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, hcard]
  · have hid := lemma_4_4 hQ hiso hq hqQ hC hPL hL hS hs u hu
    have heq : ep (-(1 / 2 * bf C u u + 1 / 2 * sk C (u - rm Q *ᵥ u) (rm Q *ᵥ u))) *
        ∑' n, termU χ C u n = ∑ z : KK,
          ep (-(1 / 2 * bf C (lat z.1.2) (lat z.1.2))) *
            (ep (-(1 / 2 * sk C (u - rm Q *ᵥ u) ((1 / (q₀ : ℝ)) • lat z.1.1))) *
              amp4 C Q χ S q₀ z.1.1 fun j =>
                (L : ℝ) * (pt4 Q L u z.1.2 j - (round (pt4 Q L u z.1.2 j) : ℝ))) := by
      rw [sum_coe_sort KK fun z => ep (-(1 / 2 * bf C (lat z.2) (lat z.2))) *
        (ep (-(1 / 2 * sk C (u - rm Q *ᵥ u) ((1 / (q₀ : ℝ)) • lat z.1))) *
          amp4 C Q χ S q₀ z.1 fun j =>
            (L : ℝ) * (pt4 Q L u z.2 j - (round (pt4 Q L u z.2 j) : ℝ)))]
      rw [hid, ← hD, ← mul_assoc, ← ep_add, neg_add_cancel, ep_zero, one_mul, hKK]
      refine Eq.trans ?_ (sum_product _ _ _).symm
      exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => mul_assoc _ _ _
    rw [heq, Fintype.sum_prod_type, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ z : KK, ‖ep (-(1 / 2 * bf C (lat z.1.2) (lat z.1.2))) *
        (ep (-(1 / 2 * sk C (u - rm Q *ᵥ u) ((1 / (q₀ : ℝ)) • lat z.1.1))) *
          amp4 C Q χ S q₀ z.1.1 fun j =>
            (L : ℝ) * (pt4 Q L u z.1.2 j - (round (pt4 Q L u z.1.2 j) : ℝ))) -
        ∑ ν : zbox (Fintype.card (ι ⊕ ι) + 1) n₀,
          ep (-(1 / 2 * bf C (lat z.1.2) (lat z.1.2))) * c z.1 z.2 ν.1 *
            ep (∑ i, ((freq C Q q₀ L z.1.1 (fun j => ν.1 (emb (Sum.inl j)))
              (fun j => ν.1 (emb (Sum.inr j))) i : ℚ) : ℝ) * u i)‖ ≤
        2 * mass4 g D H K S q₀ L / 2 ^ n₀ := by
      intro z
      have h2 := hc2 z.1 z.2 u
      have h3 : ∑ ν : zbox (Fintype.card (ι ⊕ ι) + 1) n₀,
          ep (-(1 / 2 * bf C (lat z.1.2) (lat z.1.2))) * c z.1 z.2 ν.1 *
            ep (∑ i, ((freq C Q q₀ L z.1.1 (fun j => ν.1 (emb (Sum.inl j)))
              (fun j => ν.1 (emb (Sum.inr j))) i : ℚ) : ℝ) * u i) =
          ep (-(1 / 2 * bf C (lat z.1.2) (lat z.1.2))) *
            ∑ ν ∈ zbox (Fintype.card (ι ⊕ ι) + 1) n₀, c z.1 z.2 ν *
              ep (∑ i, ((freq C Q q₀ L z.1.1 (fun j => ν (emb (Sum.inl j)))
                (fun j => ν (emb (Sum.inr j))) i : ℚ) : ℝ) * u i) := by
        rw [mul_sum, ← sum_coe_sort (zbox (Fintype.card (ι ⊕ ι) + 1) n₀)]
        exact sum_congr rfl fun ν _ => mul_assoc _ _ _
      rw [h3, ← mul_sub, norm_mul, ep_norm, one_mul]
      exact h2
    refine (sum_le_sum fun z _ => h1 z).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, hcard]

/-- **The expansion with all constants chosen.**  `T` bounds the height of the projection and the slow
component, and every number `X ≥ qp K y` bounds the heights and the mass. -/
theorem chart_level {g : ℕ} (hg : 5 ≤ g) (c₁ : ℕ) : ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {H T : ℕ}
    {C Ps : Matrix ι ι ℚ} {χ : (ι → ℝ) → ℂ} {ε y : ℝ}, 2 ≤ H → (Fintype.card ι : ℝ) ≤ Real.log H →
    (∀ i j, BH H (C i j)) → Supp χ H → Gev g H χ → (∀ i j, BH T (Ps i j)) →
    (∀ x x' : ι → ℝ, sk C (x - rm Ps *ᵥ x) (x' - rm Ps *ᵥ x') = 0) → 1 ≤ T → (T : ℝ) ≤ qp c₁ y →
    0 < ε → 0 ≤ y → Real.log H ≤ y → 1 / ε ≤ qp c₁ y → ∀ {X : ℕ}, qp K y ≤ X →
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (σ : J → ι → ℚ), (∀ j i, BH X (σ j i)) ∧
      ∑ j, ‖c j‖ ≤ X ∧ ∀ u : ι → ℝ, (∀ i, |(rm Ps *ᵥ u) i| ≤ T) →
        ‖ep (-(1 / 2 * bf C u u + 1 / 2 * sk C (u - rm Ps *ᵥ u) (rm Ps *ᵥ u))) * ∑' n, termU χ C u n -
          ∑ j, c j * ep (∑ i, (σ j i : ℝ) * u i)‖ ≤ ε := by
  -- the constant bounding all integer parameters
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = c₁ + 1 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = 1 * c₀ + c₀ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 * c₂ + c₂ + 1 := ⟨_, rfl⟩
  obtain ⟨C₃, b3⟩ := (((((q4_const (c := c) zero_le_two).mul q4_per).mul (q4_q.mul q4_q)).mul
    q4_P).mul ((((q4_D.mul (((q4_const zero_le_two).mul (q4_X g)).mul q4_T)).add
      ((q4_const zero_le_two).mul (q4_X g))).add (q4_D.mul (((q4_const zero_le_one).add q4_T).mul
        (q4_D.mul (((q4_const zero_le_two).mul q4_H).mul q4_nk))))).add
          (q4_const zero_le_one))).bd
  obtain ⟨C₅, b5⟩ := (q4_A1 (c := c) g).bd
  refine ⟨C₃ + C₅, ?_⟩
  intro ι _ H T C Ps χ ε y hH2 hdim hCH hs hχ hPsT hiso hT1 hTq hε hy0 hlogH hεq X hX
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hD : (Fintype.card ι : ℝ) ≤ y := hdim.trans hlogH
  have hHq : (H : ℝ) ≤ qp 1 y := by
    refine (le_qp_log (by omega)).trans (Real.exp_le_exp.2 ?_)
    rw [Nat.cast_one, one_mul, one_mul, pow_one, pow_one]
    linarith
  have hDl : (Fintype.card ι : ℝ) ≤ ((1 : ℕ) : ℝ) * (1 + y) := by
    rw [Nat.cast_one, one_mul]
    linarith
  have sq_bound : ∀ {B : ℕ}, (B : ℝ) ≤ qp c₀ y → ∀ {P : ℕ}, P ≤ B ^ Fintype.card (ι × ι) →
      (P : ℝ) ≤ qp c y := by
    intro B hB P hP
    have h1 := pow_le_qp hy0 (Nat.cast_nonneg B) hB hDl
    rw [← hc₂] at h1
    have h2 := pow_le_qp hy0 (pow_nonneg (Nat.cast_nonneg B) _) h1 hDl
    rw [← hc] at h2
    refine le_trans ?_ h2
    rw [← pow_mul, ← Fintype.card_prod]
    exact_mod_cast hP
  have hTq' : (T : ℝ) ≤ qp c₀ y := hTq.trans (qp_mono (by omega) hy0)
  obtain ⟨P, hP, hPH, hPC⟩ := exists_period hCH
  obtain ⟨q₀, hq, hqT, hqQ⟩ := exists_period hPsT
  obtain ⟨p, hp⟩ : ∃ p : Par4 c, p = ⟨Fintype.card ι, H, T, q₀, P, ε, y, hy0, hD,
    hHq.trans (qp_mono (by omega) hy0), hTq.trans (qp_mono (by omega) hy0), sq_bound hTq' hqT,
    sq_bound (hHq.trans (qp_mono (by omega) hy0)) hPH, hε, hεq.trans (qp_mono (by omega) hy0)⟩ := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = per4 H T P := ⟨_, rfl⟩
  have hPL : 2 * P ∣ L := by
    rw [hLdef]
    exact Dvd.intro _ rfl
  have hL : 4 * rad4 T H < L := by
    rw [hLdef]
    show 4 * rad4 T H < 2 * P * (4 * rad4 T H + 1)
    calc 4 * rad4 T H < 1 * (4 * rad4 T H + 1) := by omega
      _ ≤ 2 * P * (4 * rad4 T H + 1) := Nat.mul_le_mul_right _ (by omega)
  have hA₁ : pA1 g p = pairs4 D H T T q₀ L * (2 * mass4 g D H T T q₀ L) := by
    rw [hp, hLdef, hDdef]
    rfl
  have hA₁0 : 0 ≤ pA1 g p := (q4_A1 g).nonneg p
  have hA₂0 : 0 ≤ pA2 g p := (q4_A2 g).nonneg p
  have hXdef : pX g p = 1 + (4 * (H : ℝ) + 4) * (1 / ε) * (pA1 g p + pA1 g p * pA2 g p) := by
    rw [hp]
    rfl
  have hε0 : 0 ≤ 1 / ε := (one_div_pos.2 hε).le
  have hA12 : 0 ≤ pA1 g p * pA2 g p := mul_nonneg hA₁0 hA₂0
  have hX1 : 1 / ε * pA1 g p ≤ pX g p := by
    have h1 : 0 ≤ 1 / ε * pA1 g p := mul_nonneg hε0 hA₁0
    have h2 : 0 ≤ 1 / ε * (pA1 g p * pA2 g p) := mul_nonneg hε0 hA12
    have h3 : 1 / ε * pA1 g p ≤ (4 * (H : ℝ) + 4) * (1 / ε * pA1 g p) :=
      le_mul_of_one_le_left h1 (by linarith)
    have h4 : 0 ≤ (4 * (H : ℝ) + 4) * (1 / ε * (pA1 g p * pA2 g p)) := mul_nonneg (by linarith) h2
    rw [hXdef]
    have e : (4 * (H : ℝ) + 4) * (1 / ε) * (pA1 g p + pA1 g p * pA2 g p) =
        (4 * (H : ℝ) + 4) * (1 / ε * pA1 g p) + (4 * (H : ℝ) + 4) * (1 / ε * (pA1 g p * pA2 g p)) := by
      ring
    linarith
  have hX2 : 1 ≤ pX g p := by
    rw [hXdef]
    have : 0 ≤ (4 * (H : ℝ) + 4) * (1 / ε) * (pA1 g p + pA1 g p * pA2 g p) :=
      mul_nonneg (mul_nonneg (by linarith) hε0) (by linarith)
    linarith
  obtain ⟨n₀, hn1, hn2⟩ := exists_two_pow hX2
  have h2n0 : (0 : ℝ) < 2 ^ n₀ := by positivity
  obtain ⟨J, hJ, cc, σ, o1, o2, o3⟩ := chart_unif hg hCH hPsT hiso (by omega) hq hP hqQ hPC hPL hL hT1 hχ hs n₀
  rw [← hDdef] at o1 o2 o3
  have q3 := qp_mono (Nat.le_add_right C₃ C₅) hy0
  have q5 := qp_mono (Nat.le_add_left C₅ C₃) hy0
  have ypy : p.y = y := by rw [hp]
  have n2n' : (((2 : ℕ) ^ n₀ : ℕ) : ℝ) ≤ 2 * pX g p := by
    push_cast
    exact hn2
  have hgt : ((hgt4 D H T T q₀ P L n₀ : ℕ) : ℝ) ≤ qp C₃ y := by
    have h0 := b3 p
    rw [ypy] at h0
    refine le_trans ?_ h0
    have e : ((hgt4 D H T T q₀ P L n₀ : ℕ) : ℝ) = 2 * (L : ℝ) * ((q₀ : ℝ) * q₀) * P *
        ((D : ℝ) * ((((2 : ℕ) ^ n₀ : ℕ) : ℝ) * T) + (((2 : ℕ) ^ n₀ : ℕ) : ℝ) +
          D * ((1 + (T : ℝ)) * (D * (2 * (H : ℝ) * (nk D H T T q₀ : ℕ)))) + 1) := by
      unfold hgt4 fden fabs
      push_cast
      ring
    have h1 : (D : ℝ) * ((((2 : ℕ) ^ n₀ : ℕ) : ℝ) * T) ≤ D * (2 * pX g p * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n2n' (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have h2 : 2 * (L : ℝ) * ((q₀ : ℝ) * q₀) * P *
        ((D : ℝ) * ((((2 : ℕ) ^ n₀ : ℕ) : ℝ) * T) + (((2 : ℕ) ^ n₀ : ℕ) : ℝ) +
          D * ((1 + (T : ℝ)) * (D * (2 * (H : ℝ) * (nk D H T T q₀ : ℕ)))) + 1) ≤
        2 * (L : ℝ) * ((q₀ : ℝ) * q₀) * P * ((D : ℝ) * (2 * pX g p * T) + 2 * pX g p +
          D * ((1 + (T : ℝ)) * (D * (2 * (H : ℝ) * (nk D H T T q₀ : ℕ)))) + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h1 n2n') le_rfl) le_rfl)
        (by positivity)
    rw [e]
    refine h2.trans (le_of_eq ?_)
    rw [hp, hLdef, hDdef]
  have hgX : hgt4 D H T T q₀ P L n₀ ≤ X := by
    have h1 := (hgt.trans q3).trans hX
    exact_mod_cast h1
  refine ⟨J, hJ, cc, σ, fun j i => (o1 j i).mono hgX, ?_, fun u hu => (o3 u hu).trans ?_⟩
  · refine o2.trans ?_
    rw [← hA₁]
    have h0 := b5 p
    rw [ypy] at h0
    exact (h0.trans q5).trans hX
  · have h1 : (pairs4 D H T T q₀ L : ℝ) * (2 * mass4 g D H T T q₀ L / 2 ^ n₀) = pA1 g p / 2 ^ n₀ := by
      rw [hA₁]
      ring
    rw [h1, div_le_iff₀ h2n0]
    have h2 := mul_le_mul_of_nonneg_left (hX1.trans hn1) hε.le
    have h3 : ε * (1 / ε * pA1 g p) = pA1 g p := by
      rw [← mul_assoc, mul_one_div_cancel hε.ne', one_mul]
    rwa [h3] at h2

end

end TrilinearHilbert.Manuscript.Weyl

/-!
# Lemma 5.7 (pp. 37–38): the gap scales and the marginal cancellation

After Lemmas 4.3 and 4.4 the squared transpose norm at a fixed path point is a finite combination of
exponentials in the scaled variables `(h, t, t')`.  Its effective quadratic entries are `r² a·χ*` and its
`t`-frequencies are `r a·χ*`, with `a` rational of bounded height and `χ*` fixed along the path.

* `int_ball` — the integral of a bounded function supported in `[-R, R]`;
* `Mean0` — a smooth compactly supported kernel in `t` with integral zero;
* `tiny_freq`, `large_freq` — the integral against `e(βt)` for `|β| ≤ τ` (the exact marginal) and for
  `|β| ≥ 1/τ` (one integration by parts);
* **`gap_term`**, **`gap_sum`** — a finite combination of `e(ρ_i(t) + β_i t)` with every `β_i` tiny or large
  and every `ρ_i` nearly constant has integral `O(τ ∑ |c_i|)`;
* **`gap_scales`** — outside `O(d₁(…) + d₂(…))` scales all linear frequencies `r a·Θ` are tiny or large, and
  all quadratic entries `r² a·Θ` which are below the large threshold are tiny.

The remaining part of the lemma is the combination of the six atoms into one chart, to which Lemmas 4.3 and
4.4 are applied.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset Weyl
open Tiny (ev evals sepC scales_count)
open Cramer (VH)
open Chart (ep ep_norm ep_add ep_hasDerivAt)
open scoped Classical Real

noncomputable section

/-! ### Integrals over a bounded interval -/

theorem int_ball {G : ℝ → ℂ} {R M : ℝ} (hR : 0 ≤ R) (h0 : ∀ t, R < |t| → G t = 0) (hM : ∀ t, ‖G t‖ ≤ M) :
    ‖∫ t, G t‖ ≤ 2 * R * M := by
  have h1 : ∫ t in Set.Icc (-R) R, G t = ∫ t, G t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => h0 t (by
      by_contra h2
      exact ht (abs_le.1 (not_lt.1 h2)))
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-R) R) (f := G) (C := M)
    isCompact_Icc.measure_lt_top fun t _ => hM t
  rw [h1, Real.volume_real_Icc_of_le (by linarith)] at h2
  refine h2.trans (le_of_eq ?_)
  ring

/-- A smooth kernel in the variable `t`, supported in `[-R, R]`, with integral zero. -/
structure Mean0 (R M : ℝ) (k k' : ℝ → ℂ) : Prop where
  hR : 0 ≤ R
  hM : 0 ≤ M
  der : ∀ t, HasDerivAt k (k' t) t
  cont : Continuous k'
  supp : ∀ t, R < |t| → k t = 0
  supp' : ∀ t, R < |t| → k' t = 0
  bd : ∀ t, ‖k t‖ ≤ M
  bd' : ∀ t, ‖k' t‖ ≤ M
  mean : ∫ t, k t = 0

variable {R M : ℝ} {k k' : ℝ → ℂ}

theorem Mean0.contk (hk : Mean0 R M k k') : Continuous k :=
  continuous_iff_continuousAt.2 fun t => (hk.der t).continuousAt

/-- A continuous function supported in `[-R, R]` is integrable. -/
theorem int_of_supp {G : ℝ → ℂ} (hG : Continuous G) (h0 : ∀ t, R < |t| → G t = 0) : Integrable G := by
  refine hG.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) ?_)
  intro t ht
  refine h0 t ?_
  by_contra h2
  exact ht (abs_le.1 (not_lt.1 h2))

/-- **A nearly constant phase**: the exact marginal gives the smallness. -/
theorem tiny_freq (hk : Mean0 R M k k') {ψ : ℝ → ℝ} (hψ : Continuous ψ) {s τ : ℝ}
    (h : ∀ t, |t| ≤ R → |ψ t - s| ≤ τ) : ‖∫ t, ep (ψ t) * k t‖ ≤ 2 * R * (2 * π * τ * M) := by
  have hint : Integrable fun t => ep (ψ t) * k t :=
    int_of_supp ((ep_continuous.comp hψ).mul hk.contk) fun t ht => by rw [hk.supp t ht, mul_zero]
  have hint' : Integrable fun t => ep s * k t := (int_of_supp hk.contk hk.supp).const_mul _
  have e : ∫ t, ep (ψ t) * k t = ∫ t, (ep (ψ t) - ep s) * k t := by
    have h1 : ∫ t, (ep (ψ t) * k t - ep s * k t) = (∫ t, ep (ψ t) * k t) - ∫ t, ep s * k t :=
      integral_sub hint hint'
    have h2 : ∫ t, ep s * k t = 0 := by rw [integral_const_mul, hk.mean, mul_zero]
    rw [h2, sub_zero] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun t => (sub_mul _ _ _).symm)
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (h 0 (by rw [abs_zero]; exact hk.hR))
  rw [e]
  refine int_ball hk.hR (fun t ht => by rw [hk.supp t ht, mul_zero]) fun t => ?_
  by_cases ht : |t| ≤ R
  · rw [norm_mul]
    refine mul_le_mul ((ep_lipschitz _ _).trans ?_) (hk.bd t) (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (h t ht) (by positivity)
  · rw [hk.supp t (not_le.1 ht), mul_zero, norm_zero]
    have := hk.hM
    positivity

theorem ep_mul_der (β t : ℝ) :
    HasDerivAt (fun t => ep (β * t)) (((2 * π * β : ℝ) : ℂ) * Complex.I * ep (β * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => β * t) β t := by
    have h2 := (hasDerivAt_id t).const_mul β
    rw [mul_one] at h2
    exact h2
  have h3 : HasDerivAt (ep ∘ fun t : ℝ => β * t) (β • (((2 * π : ℝ) : ℂ) * Complex.I * ep (β * t))) t :=
    HasDerivAt.scomp (h := fun t : ℝ => β * t) t (ep_hasDerivAt (β * t)) h1
  have e : β • (((2 * π : ℝ) : ℂ) * Complex.I * ep (β * t)) =
      ((2 * π * β : ℝ) : ℂ) * Complex.I * ep (β * t) := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [e] at h3
  exact h3

/-- **A large frequency**: one integration by parts. -/
theorem large_freq (hk : Mean0 R M k k') {β τ : ℝ} (hτ : 0 < τ) (h : τ⁻¹ ≤ |β|) :
    ‖∫ t, ep (β * t) * k t‖ ≤ 2 * R * (τ * M) := by
  have hc : Continuous fun t => ep (β * t) := ep_continuous.comp (continuous_const.mul continuous_id)
  have hβ : 0 < |β| := (inv_pos.2 hτ).trans_le h
  have i1 : Integrable fun t => ep (β * t) * k t :=
    int_of_supp (hc.mul hk.contk) fun t ht => by rw [hk.supp t ht, mul_zero]
  have i2 : Integrable fun t => ep (β * t) * k' t :=
    int_of_supp (hc.mul hk.cont) fun t ht => by rw [hk.supp' t ht, mul_zero]
  set z : ℂ := ((2 * π * β : ℝ) : ℂ) * Complex.I with hz
  have h1 : ∫ t, (z * ep (β * t) * k t + ep (β * t) * k' t) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => ep (β * t) * k t)
      (fun t => (ep_mul_der β t).mul (hk.der t)) ?_ i1
    have h2 : (fun t => z * ep (β * t) * k t + ep (β * t) * k' t) =
        fun t => z * (ep (β * t) * k t) + ep (β * t) * k' t := funext fun t => by rw [mul_assoc]
    rw [h2]
    exact (i1.const_mul z).add i2
  have h3 : z * ∫ t, ep (β * t) * k t = -∫ t, ep (β * t) * k' t := by
    have h4 : ∫ t, (z * ep (β * t) * k t + ep (β * t) * k' t) =
        z * (∫ t, ep (β * t) * k t) + ∫ t, ep (β * t) * k' t := by
      rw [← integral_const_mul, ← integral_add (i1.const_mul z) i2]
      exact integral_congr_ae (ae_of_all _ fun t => by
        show z * ep (β * t) * k t + _ = z * (ep (β * t) * k t) + _
        rw [mul_assoc])
    rw [h4] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hzn : ‖z‖ = 2 * π * |β| := by
    rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have h5 : ‖z‖ * ‖∫ t, ep (β * t) * k t‖ ≤ 2 * R * M := by
    rw [← norm_mul, h3, norm_neg]
    refine int_ball hk.hR (fun t ht => by rw [hk.supp' t ht, mul_zero]) fun t => ?_
    rw [norm_mul, ep_norm, one_mul]
    exact hk.bd' t
  have h6 : τ⁻¹ ≤ ‖z‖ := by
    rw [hzn]
    have h7 : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    calc τ⁻¹ ≤ |β| := h
      _ = 1 * |β| := (one_mul _).symm
      _ ≤ 2 * π * |β| := mul_le_mul_of_nonneg_right h7 (abs_nonneg _)
  have h8 : τ⁻¹ * ‖∫ t, ep (β * t) * k t‖ ≤ 2 * R * M :=
    (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)).trans h5
  calc ‖∫ t, ep (β * t) * k t‖ = τ * (τ⁻¹ * ‖∫ t, ep (β * t) * k t‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    _ ≤ τ * (2 * R * M) := mul_le_mul_of_nonneg_left h8 hτ.le
    _ = 2 * R * (τ * M) := by ring

/-! ### One exponential on a gap scale -/

/-- **One term**: the phase `ρ` is nearly constant, and the linear frequency is tiny or large. -/
theorem gap_term (hk : Mean0 R M k k') {ρ : ℝ → ℝ} (hρ : Continuous ρ) {s β τ : ℝ} (hτ : 0 < τ)
    (h1 : ∀ t, |t| ≤ R → |ρ t - s| ≤ τ) (h2 : |β| ≤ τ ∨ τ⁻¹ ≤ |β|) :
    ‖∫ t, ep (ρ t + β * t) * k t‖ ≤ 2 * R * (2 * π * (1 + R) * τ * M + τ * M) := by
  have hR := hk.hR
  have hM := hk.hM
  have hRM : 0 ≤ 2 * R := by linarith
  have hτM : 0 ≤ τ * M := mul_nonneg hτ.le hM
  rcases h2 with h2 | h2
  · have h3 : ‖∫ t, ep (ρ t + β * t) * k t‖ ≤ 2 * R * (2 * π * ((1 + R) * τ) * M) := by
      refine tiny_freq hk (hρ.add (continuous_const.mul continuous_id)) (s := s) fun t ht => ?_
      have h4 : |β * t| ≤ τ * R := by
        rw [abs_mul]
        exact mul_le_mul h2 ht (abs_nonneg _) hτ.le
      calc |ρ t + β * t - s| = |ρ t - s + β * t| := by
            congr 1
            ring
        _ ≤ |ρ t - s| + |β * t| := abs_add_le _ _
        _ ≤ τ + τ * R := add_le_add (h1 t ht) h4
        _ = (1 + R) * τ := by ring
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hRM)
    have e : 2 * π * ((1 + R) * τ) * M = 2 * π * (1 + R) * τ * M := by ring
    linarith
  · -- the slowly varying part is frozen first
    have hc : Continuous fun t => ep (β * t) := ep_continuous.comp (continuous_const.mul continuous_id)
    have i1 : Integrable fun t => ep (ρ t + β * t) * k t :=
      int_of_supp ((ep_continuous.comp (hρ.add (continuous_const.mul continuous_id))).mul hk.contk)
        fun t ht => by rw [hk.supp t ht, mul_zero]
    have i2 : Integrable fun t => ep s * (ep (β * t) * k t) :=
      (int_of_supp (hc.mul hk.contk) fun t ht => by
        show ep (β * t) * k t = 0
        rw [hk.supp t ht, mul_zero]).const_mul _
    have h3 : ‖∫ t, (ep (ρ t + β * t) * k t - ep s * (ep (β * t) * k t))‖ ≤ 2 * R * (2 * π * τ * M) := by
      refine int_ball hR (fun t ht => by rw [hk.supp t ht, mul_zero, mul_zero, mul_zero, sub_zero])
        fun t => ?_
      by_cases ht : |t| ≤ R
      · have e : ep (ρ t + β * t) * k t - ep s * (ep (β * t) * k t) =
            (ep (ρ t) - ep s) * (ep (β * t) * k t) := by
          rw [ep_add]
          ring
        rw [e, norm_mul, norm_mul, ep_norm, one_mul]
        refine mul_le_mul ((ep_lipschitz _ _).trans ?_) (hk.bd t) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (h1 t ht) (by positivity)
      · rw [hk.supp t (not_le.1 ht), mul_zero, mul_zero, mul_zero, sub_zero, norm_zero]
        positivity
    have h4 : ‖∫ t, ep s * (ep (β * t) * k t)‖ ≤ 2 * R * (τ * M) := by
      rw [integral_const_mul, norm_mul, ep_norm, one_mul]
      exact large_freq hk hτ h2
    have h5 : ∫ t, ep (ρ t + β * t) * k t =
        (∫ t, (ep (ρ t + β * t) * k t - ep s * (ep (β * t) * k t))) + ∫ t, ep s * (ep (β * t) * k t) := by
      rw [integral_sub i1 i2, sub_add_cancel]
    rw [h5]
    refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hRM
    have h6 : 0 ≤ 2 * π * R * τ * M := by positivity
    have e : 2 * π * (1 + R) * τ * M = 2 * π * τ * M + 2 * π * R * τ * M := by ring
    linarith

/-- **The truncated expansion on a gap scale.** -/
theorem gap_sum (hk : Mean0 R M k k') {ι : Type*} (S : Finset ι) (c : ι → ℂ) {ρ : ι → ℝ → ℝ}
    (hρ : ∀ i ∈ S, Continuous (ρ i)) {s β : ι → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (h1 : ∀ i ∈ S, ∀ t, |t| ≤ R → |ρ i t - s i| ≤ τ) (h2 : ∀ i ∈ S, |β i| ≤ τ ∨ τ⁻¹ ≤ |β i|) :
    ‖∫ t, (∑ i ∈ S, c i * ep (ρ i t + β i * t)) * k t‖ ≤
      (∑ i ∈ S, ‖c i‖) * (2 * R * (2 * π * (1 + R) * τ * M + τ * M)) := by
  have hi : ∀ i ∈ S, Integrable fun t => c i * (ep (ρ i t + β i * t) * k t) := fun i hi =>
    (int_of_supp ((ep_continuous.comp ((hρ i hi).add (continuous_const.mul continuous_id))).mul hk.contk)
      fun t ht => by
        show ep (ρ i t + β i * t) * k t = 0
        rw [hk.supp t ht, mul_zero]).const_mul _
  have e : ∫ t, (∑ i ∈ S, c i * ep (ρ i t + β i * t)) * k t =
      ∑ i ∈ S, c i * ∫ t, ep (ρ i t + β i * t) * k t := by
    have h3 : (fun t => (∑ i ∈ S, c i * ep (ρ i t + β i * t)) * k t) =
        fun t => ∑ i ∈ S, c i * (ep (ρ i t + β i * t) * k t) := funext fun t => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [h3, integral_finsetSum S hi]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi' => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (gap_term hk (hρ i hi') hτ (h1 i hi') (h2 i hi')) (norm_nonneg _)

/-! ### The gap scales -/

variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]

/-- One family of evaluations: outside the exceptional scales each value is at most `τ` or at least `1/τ`. -/
theorem gap_one {H : ℕ} (hH : 1 ≤ H) (Θ : I₁ → ℝ) (A : Finset (I₁ → ℚ)) (hA : ∀ a ∈ A, VH H a) {q : ℤ → ℝ}
    (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ E ⊆ N, (E.card : ℝ) ≤ (Fintype.card I₁ : ℝ) * (Real.logb 2 (sepC I₁ H) + Real.logb 2 (τ⁻¹ / τ) + 1) ∧
      ∀ n ∈ N, n ∉ E → ∀ a ∈ A, |q n * ev Θ a| ≤ τ ∨ τ⁻¹ ≤ |q n * ev Θ a| := by
  have hle : τ ≤ τ⁻¹ := hτ1.trans ((one_le_inv₀ hτ).2 hτ1)
  refine ⟨N.filter fun n => ∃ x ∈ evals Θ A, τ ≤ q n * x ∧ q n * x ≤ τ⁻¹, Finset.filter_subset _ _,
    scales_count hH Θ A hA hq0 hq N hτ hle, fun n hn hnE a ha => ?_⟩
  by_cases h0 : ev Θ a = 0
  · refine Or.inl ?_
    rw [h0, mul_zero, abs_zero]
    exact hτ.le
  · have hx : |ev Θ a| ∈ evals Θ A :=
      Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, h0⟩, rfl⟩
    rw [abs_mul, abs_of_pos (hq0 n)]
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hnE (Finset.mem_filter.2 ⟨hn, |ev Θ a|, hx, h.1.le, h.2.le⟩)

/-- **The gap scales**: outside few scales every linear frequency `r a·Θ₁` is tiny or large, and every
quadratic entry `r² a·Θ₂` below the large threshold is tiny. -/
theorem gap_scales {H : ℕ} (hH : 1 ≤ H) (Θ₁ : I₁ → ℝ) (Θ₂ : I₂ → ℝ) (A₁ : Finset (I₁ → ℚ))
    (A₂ : Finset (I₂ → ℚ)) (hA₁ : ∀ a ∈ A₁, VH H a) (hA₂ : ∀ a ∈ A₂, VH H a) {q : ℤ → ℝ}
    (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ E ⊆ N, (E.card : ℝ) ≤
        (Fintype.card I₁ : ℝ) * (Real.logb 2 (sepC I₁ H) + Real.logb 2 (τ⁻¹ / τ) + 1) +
          (Fintype.card I₂ : ℝ) * (Real.logb 2 (sepC I₂ H) + Real.logb 2 (τ⁻¹ / τ) + 1) ∧
      ∀ n ∈ N, n ∉ E → (∀ a ∈ A₁, |q n * ev Θ₁ a| ≤ τ ∨ τ⁻¹ ≤ |q n * ev Θ₁ a|) ∧
        ∀ a ∈ A₂, |q n ^ 2 * ev Θ₂ a| < τ⁻¹ → |q n ^ 2 * ev Θ₂ a| ≤ τ := by
  obtain ⟨E₁, s1, c1, g1⟩ := gap_one hH Θ₁ A₁ hA₁ hq0 hq N hτ hτ1
  have hq2 : ∀ n, q (n + 1) ^ 2 ≤ q n ^ 2 / 2 := by
    intro n
    have h1 := pow_le_pow_left₀ (hq0 (n + 1)).le (hq n) 2
    have h2 : (q n / 2) ^ 2 = q n ^ 2 / 4 := by ring
    have h3 : 0 ≤ q n ^ 2 := sq_nonneg _
    rw [h2] at h1
    linarith
  obtain ⟨E₂, s2, c2, g2⟩ := gap_one hH Θ₂ A₂ hA₂ (q := fun n => q n ^ 2) (fun n => pow_pos (hq0 n) 2)
    hq2 N hτ hτ1
  refine ⟨E₁ ∪ E₂, Finset.union_subset s1 s2, ?_, fun n hn hnE => ?_⟩
  · have h1 : ((E₁ ∪ E₂).card : ℝ) ≤ (E₁.card : ℝ) + E₂.card := by
      exact_mod_cast Finset.card_union_le E₁ E₂
    linarith
  · rw [Finset.mem_union, not_or] at hnE
    exact ⟨g1 n hn hnE.1, fun a ha h => (g2 n hn hnE.2 a ha).resolve_right (not_le.2 h)⟩

end

end TrilinearHilbert.Manuscript.Bands

/-!
# Lemma 5.7 (pp. 37–38): one gap scale

The variables are `v = (t, q)` in `ℝ × Y`, where `t` is the variable of the exact marginal and `Y` holds the
other scaled variables (`(h, t')` in the paper).  A chart in `v` at scale `r` has the effective form
`r² Λ*`, tested here on finitely many vectors: the `t`-direction `e`, a basis `w_i` of `Y`, and `w_i + e`.

* `effB_scale`, `effB_add`, `effB_symm`, `effB_lamS` — the effective form is bilinear and symmetric, and
  its diagonal values are the evaluations of `Section05/Lemma5_1.lean`;
* `tst`, `atm` — the test vectors and the atoms carrying their parameters;
* `eff_line` — if the diagonal values are at most `τ`, the effective phase varies in `t` by `O(τ)`;
* `int_slice` — the integral over `ℝ × Y`, slice by slice;
* **`scale_small`** — on a gap scale the integral of the chart against a kernel with zero marginal in `t` is
  small.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset Matrix TagPath Cramer Weyl
open Chart (ep ep_norm ep_add Atom termU Supp Gev)
open MeanZero (lamS)
open scoped Classical Real

noncomputable section

/-! ### The effective form -/

section Form

variable {ι : Type} [Fintype ι] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (C : Matrix ι ι ℚ) (V : X →ₗ[ℝ] (ι → ℝ)) (P : Matrix ι ι ℚ)

theorem slo_add (z e : X) : slo P V (z + e) = slo P V z + slo P V e := by
  unfold slo
  rw [map_add, mulVec_add]

theorem fas_add (z e : X) : fas P V (z + e) = fas P V z + fas P V e := by
  unfold fas
  rw [slo_add, map_add]
  abel

/-- The effective form is additive in the second variable. -/
theorem effB_add (z e e' : X) : effB B C V P z (e + e') = effB B C V P z e + effB B C V P z e' := by
  unfold effB
  rw [slo_add, fas_add, map_add, map_add, Identities.bf_add_right', Identities.bf_add_left', sk_add_right,
    sk_add_left]
  ring

variable {B} in
/-- The effective form is symmetric. -/
theorem effB_symm (hB : ∀ x y, B x y = B y x) (z e : X) : effB B C V P z e = effB B C V P e z := by
  unfold effB
  rw [hB z e]
  ring

/-- The diagonal values: `Λ*(z,z)` is the coefficient `λ*` of the chart restricted to the line `ℝ z`. -/
theorem effB_diag (z : X) : effB B C V P z z =
    B z z + (1 / 2 * bf C (V z) (V z) + 1 / 2 * sk C (V z - rm P *ᵥ V z) (rm P *ᵥ V z)) := by
  unfold effB fas slo
  ring

theorem effB_scale (r : ℝ) (z e : X) :
    effB (r ^ 2 • B) C (r • V) P z e = r ^ 2 * effB B C V P z e := by
  have h1 : ∀ x, (r • V) x = r • V x := fun _ => rfl
  have h2 : ∀ x, slo P (r • V) x = r • slo P V x := by
    intro x
    unfold slo
    rw [h1, mulVec_smul]
  have h3 : ∀ x, fas P (r • V) x = r • fas P V x := by
    intro x
    unfold fas
    rw [h1, h2, smul_sub]
  unfold effB
  rw [h1, h1, h2, h2, h3, h3, bf_smul_left, bf_smul_right, bf_smul_left, bf_smul_right, sk_smul_left,
    sk_smul_right, sk_smul_left, sk_smul_right]
  show r ^ 2 * B z e + _ + _ = _
  ring

end Form

/-! ### Test vectors -/

section Test

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The space of the variables `(t, q)`. -/
abbrev Sp (Y : Type*) : Type _ := WithLp 2 (ℝ × Y)

/-- The point `(t, q)`. -/
def pt (t : ℝ) (q : Y) : Sp Y := WithLp.toLp 2 (t, q)

/-- The `t`-direction. -/
def ev0 (Y : Type*) [NormedAddCommGroup Y] : Sp Y := pt 1 0

theorem pt_eq (t : ℝ) (q : Y) : pt t q = t • ev0 Y + pt 0 q := by
  unfold ev0 pt
  rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
  congr 1
  refine Prod.ext ?_ ?_
  · show t = t * 1 + 0
    ring
  · show q = t • (0 : Y) + q
    rw [smul_zero, zero_add]

theorem pt_norm_sq (t : ℝ) (q : Y) : ‖pt t q‖ ^ 2 = t ^ 2 + ‖q‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (pt t q)
  rw [h]
  show ‖t‖ ^ 2 + ‖q‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]

theorem pt_fst (t : ℝ) (q : Y) : |t| ≤ ‖pt t q‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [pt_norm_sq]
  linarith [sq_nonneg ‖q‖]

theorem pt_snd (t : ℝ) (q : Y) : ‖q‖ ≤ ‖pt t q‖ := by
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [pt_norm_sq]
  linarith [sq_nonneg t]

theorem ev0_norm : ‖ev0 Y‖ = 1 := by
  have h := pt_norm_sq (1 : ℝ) (0 : Y)
  rw [norm_zero, one_pow, zero_pow two_ne_zero, add_zero] at h
  have h0 := norm_nonneg (ev0 Y)
  have h1 : ‖ev0 Y‖ ^ 2 = 1 := h
  nlinarith

/-- The orthonormal basis of `Y`. -/
def bas (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] :
    OrthonormalBasis (Fin (Module.finrank ℝ Y)) ℝ Y := stdOrthonormalBasis ℝ Y

/-- The test vectors: `e`, `w_i`, and `w_i + e`. -/
def tst (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] :
    Option (Fin (Module.finrank ℝ Y) × Bool) → Sp Y
  | none => ev0 Y
  | some (i, false) => pt 0 (bas Y i)
  | some (i, true) => pt 0 (bas Y i) + ev0 Y

theorem wi_norm (i : Fin (Module.finrank ℝ Y)) : ‖pt 0 (bas Y i)‖ = 1 := by
  have h := pt_norm_sq (0 : ℝ) (bas Y i)
  rw [(bas Y).norm_eq_one i, one_pow, zero_pow two_ne_zero, zero_add] at h
  nlinarith [norm_nonneg (pt 0 (bas Y i))]

theorem tst_norm : ∀ k, ‖tst Y k‖ ≤ 2
  | none => by
      show ‖ev0 Y‖ ≤ 2
      rw [ev0_norm]
      norm_num
  | some (i, false) => by
      show ‖pt 0 (bas Y i)‖ ≤ 2
      rw [wi_norm]
      norm_num
  | some (i, true) => by
      show ‖pt 0 (bas Y i) + ev0 Y‖ ≤ 2
      refine (norm_add_le _ _).trans ?_
      rw [wi_norm, ev0_norm]
      norm_num

theorem pt_sum (q : Y) : pt 0 q = ∑ i, (bas Y).repr q i • pt 0 (bas Y i) := by
  have h : ∀ (s : Finset (Fin (Module.finrank ℝ Y))) (c : Fin (Module.finrank ℝ Y) → ℝ),
      pt 0 (∑ i ∈ s, c i • bas Y i) = ∑ i ∈ s, c i • pt 0 (bas Y i) := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      unfold pt
      rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
      congr 1
      refine Prod.ext ?_ rfl
      show (0 : ℝ) = c a * 0 + 0
      ring
  rw [← h, (bas Y).sum_repr q]

theorem repr_le (q : Y) (i : Fin (Module.finrank ℝ Y)) : |(bas Y).repr q i| ≤ ‖q‖ := by
  rw [OrthonormalBasis.repr_apply_apply]
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [(bas Y).norm_eq_one i, one_mul]

variable {ι : Type} [Fintype ι] {B : Sp Y →ₗ[ℝ] Sp Y →ₗ[ℝ] ℝ} {C : Matrix ι ι ℚ}
  {V : Sp Y →ₗ[ℝ] (ι → ℝ)} {P : Matrix ι ι ℚ}

/-- **The variation of the effective phase in `t`.** -/
theorem eff_line (hB : ∀ x y, B x y = B y x) {τ : ℝ} (hτ : ∀ k, |effB B C V P (tst Y k) (tst Y k)| ≤ τ)
    (q : Y) : ∃ α γ : ℝ, |α| ≤ τ ∧ |γ| ≤ 3 * Module.finrank ℝ Y * ‖q‖ * τ ∧
      ∀ t, effB B C V P (pt t q) (pt t q) = effB B C V P (pt 0 q) (pt 0 q) + (α * t ^ 2 + γ * t) := by
  have hsy := effB_symm (B := B) C V P hB
  -- the mixed values with the basis
  have hmix : ∀ i, |effB B C V P (ev0 Y) (pt 0 (bas Y i))| ≤ 3 / 2 * τ := by
    intro i
    have h1 := abs_le.1 (hτ none)
    have h2 := abs_le.1 (hτ (some (i, false)))
    have h3 := abs_le.1 (hτ (some (i, true)))
    have e : effB B C V P (tst Y (some (i, true))) (tst Y (some (i, true))) =
        effB B C V P (tst Y (some (i, false))) (tst Y (some (i, false))) +
          2 * effB B C V P (ev0 Y) (pt 0 (bas Y i)) + effB B C V P (tst Y none) (tst Y none) := by
      show effB B C V P (pt 0 (bas Y i) + ev0 Y) (pt 0 (bas Y i) + ev0 Y) =
        effB B C V P (pt 0 (bas Y i)) (pt 0 (bas Y i)) +
          2 * effB B C V P (ev0 Y) (pt 0 (bas Y i)) + effB B C V P (ev0 Y) (ev0 Y)
      rw [effB_add, hsy (pt 0 (bas Y i) + ev0 Y) (pt 0 (bas Y i)), hsy (pt 0 (bas Y i) + ev0 Y) (ev0 Y),
        effB_add, effB_add, hsy (pt 0 (bas Y i)) (ev0 Y)]
      ring
    rw [e] at h3
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hsum : ∀ (s : Finset (Fin (Module.finrank ℝ Y))) (c : Fin (Module.finrank ℝ Y) → ℝ),
      effB B C V P (ev0 Y) (∑ i ∈ s, c i • pt 0 (bas Y i)) =
        ∑ i ∈ s, c i * effB B C V P (ev0 Y) (pt 0 (bas Y i)) := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 := effB_smul B C V P 0 (ev0 Y) (0 : Sp Y)
      rwa [smul_zero, zero_mul] at h0
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, effB_add, effB_smul, ih]
  refine ⟨effB B C V P (ev0 Y) (ev0 Y), 2 * effB B C V P (ev0 Y) (pt 0 q), hτ none, ?_, fun t => ?_⟩
  · rw [pt_sum q, hsum, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h1 : |∑ i, (bas Y).repr q i * effB B C V P (ev0 Y) (pt 0 (bas Y i))| ≤
        ∑ _i : Fin (Module.finrank ℝ Y), ‖q‖ * (3 / 2 * τ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (repr_le q i) (hmix i) (abs_nonneg _) (norm_nonneg _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have e : 3 * (Module.finrank ℝ Y : ℝ) * ‖q‖ * τ =
        2 * ((Module.finrank ℝ Y : ℝ) * (‖q‖ * (3 / 2 * τ))) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 zero_le_two
  · rw [pt_eq t q, effB_add, hsy (t • ev0 Y + pt 0 q) (t • ev0 Y), hsy (t • ev0 Y + pt 0 q) (pt 0 q),
      effB_add, effB_add, effB_smul, hsy (t • ev0 Y) (ev0 Y), hsy (t • ev0 Y) (pt 0 q), effB_smul, effB_smul,
      hsy (pt 0 q) (ev0 Y)]
    ring

end Test

/-! ### Integration over `(t, q)` -/

section Slice

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem int_slice {G : Sp Y → ℂ} (hG : Integrable G) : ∫ v, G v = ∫ q, ∫ t, G (pt t q) := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : ℝ × Y → Sp Y) := WithLp.volume_preserving_toLp ℝ Y
  have hem : MeasurableEmbedding (WithLp.toLp 2 : ℝ × Y → Sp Y) :=
    (MeasurableEquiv.toLp 2 (ℝ × Y)).measurableEmbedding
  have h1 : ∫ p : ℝ × Y, G (WithLp.toLp 2 p) = ∫ v, G v := hmp.integral_comp hem G
  have h2 : Integrable (fun p : ℝ × Y => G (WithLp.toLp 2 p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb hem).2 hG
  rw [← h1]
  exact integral_prod_symm _ h2

theorem pt_cont (q : Y) : Continuous fun t : ℝ => pt t q :=
  (WithLp.prod_continuous_toLp 2 ℝ Y).comp (continuous_id.prodMk continuous_const)

/-- A slicewise bound, for a function supported in a ball. -/
theorem slice_bound {G : Sp Y → ℂ} (hG : Integrable G) {ρ A : ℝ} (h0 : ∀ v, ρ < ‖v‖ → G v = 0)
    (hA : ∀ q, ‖∫ t, G (pt t q)‖ ≤ A) : ‖∫ v, G v‖ ≤ A * vb Y ρ := by
  rw [int_slice hG]
  refine (norm_integral_le_integral_norm _).trans (int_le (fun q hq => ?_) fun q => ?_)
  · have h1 : ∫ t, G (pt t q) = 0 := integral_eq_zero_of_ae (ae_of_all _ fun t =>
      h0 _ (hq.trans_le (pt_snd t q)))
    rw [h1, norm_zero]
  · rw [abs_of_nonneg (norm_nonneg _)]
    exact hA q

end Slice

/-! ### One scale -/

section Scale

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type} [Fintype ι]

/-- The constant of `scale_small`. -/
def gapC (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (ρ : ℝ) : ℝ :=
  1 + ρ ^ 2 + 3 * Module.finrank ℝ Y * ρ * ρ

theorem one_le_gapC {ρ : ℝ} (hρ : 0 ≤ ρ) : 1 ≤ gapC Y ρ := by
  unfold gapC
  have h1 : 0 ≤ 3 * (Module.finrank ℝ Y : ℝ) * ρ * ρ := by positivity
  linarith [sq_nonneg ρ]

/-- **A gap scale.**  `J, c, σ` is an expansion of the chart up to `ε`; the effective form is at most `τ` on the
test vectors; every `t`-frequency is tiny or large.  Then the integral is small. -/
theorem scale_small {B : Sp Y →ₗ[ℝ] Sp Y →ₗ[ℝ] ℝ} (hB : ∀ x y, B x y = B y x) (b : Sp Y →ₗ[ℝ] ℝ)
    (V : Sp Y →ₗ[ℝ] (ι → ℝ)) {C P : Matrix ι ι ℚ} {χ : (ι → ℝ) → ℂ} (cχ : Continuous χ) {H : ℕ}
    (hs : Supp χ H) {ϑ : Sp Y → ℂ} (cϑ : Continuous ϑ) {ρ M : ℝ} (hM : ∀ v, ‖ϑ v‖ ≤ M)
    (hϑ : ∀ v, ρ < ‖v‖ → ϑ v = 0) (hm : ∀ q, ∃ k', Mean0 ρ M (fun t => ϑ (pt t q)) k') {T : ℝ}
    (hslow : ∀ v, ‖v‖ ≤ ρ → ∀ i, |(rm P *ᵥ V v) i| ≤ T) {J : Type} [Fintype J] {c : J → ℂ} {σ : J → ι → ℚ}
    {ε : ℝ} (happ : ∀ u : ι → ℝ, (∀ i, |(rm P *ᵥ u) i| ≤ T) →
      ‖ep (-(1 / 2 * bf C u u + 1 / 2 * sk C (u - rm P *ᵥ u) (rm P *ᵥ u))) * ∑' n, termU χ C u n -
        ∑ j, c j * ep (∑ i, (σ j i : ℝ) * u i)‖ ≤ ε) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ∀ k, |effB B C V P (tst Y k) (tst Y k)| ≤ τ)
    (hlin : ∀ j, |b (ev0 Y) + ∑ i, (σ j i : ℝ) * V (ev0 Y) i| ≤ τ ∨
      τ⁻¹ ≤ |b (ev0 Y) + ∑ i, (σ j i : ℝ) * V (ev0 Y) i|) :
    ‖∫ v, ϑ v * mchart B b V C χ v‖ ≤ M * ε * vb (Sp Y) ρ +
      (∑ j, ‖c j‖) * (2 * ρ * (2 * π * (1 + ρ) * (gapC Y ρ * τ) * M + gapC Y ρ * τ * M)) * vb Y ρ := by
  obtain ⟨_, hk0⟩ := hm 0
  have hρ : 0 ≤ ρ := hk0.hR
  have hM0 : 0 ≤ M := hk0.hM
  have hg1 : 1 ≤ gapC Y ρ := one_le_gapC hρ
  have hτ' : 0 < gapC Y ρ * τ := mul_pos (by linarith) hτ0
  have cV : Continuous V := V.continuous_of_finiteDimensional
  have cb : Continuous b := b.continuous_of_finiteDimensional
  have cBB : Continuous fun v => B v v := by
    obtain ⟨B', hB'⟩ : ∃ B' : Sp Y →ₗ[ℝ] (Sp Y →L[ℝ] ℝ), ∀ v e, B' v e = B v e :=
      ⟨(LinearMap.toContinuousLinearMap : (Sp Y →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Sp Y →L[ℝ] ℝ)).toLinearMap ∘ₗ B,
        fun _ _ => rfl⟩
    have h1 : Continuous fun v => B' v v :=
      (LinearMap.continuous_of_finiteDimensional B').clm_apply continuous_id
    refine h1.congr fun v => hB' v v
  -- the main part of the chart
  obtain ⟨F, hF⟩ : ∃ F : Sp Y → ℂ, F = fun v => ep (effB B C V P v v + b v) *
      ∑ j, c j * ep (∑ i, (σ j i : ℝ) * V v i) := ⟨_, rfl⟩
  have cE : Continuous fun v => effB B C V P v v := by
    have h1 : (fun v => effB B C V P v v) = fun v => B v v + (1 / 2 * bf C (V v) (V v) +
        1 / 2 * sk C (V v - rm P *ᵥ V v) (rm P *ᵥ V v)) := funext fun v => effB_diag B C V P v
    have cP : Continuous fun v => rm P *ᵥ V v :=
      (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (rm P))).comp cV
    have cbf : ∀ {f h : Sp Y → ι → ℝ}, Continuous f → Continuous h → Continuous fun v => bf C (f v) (h v) := by
      intro f h hf hh
      have e : (fun v => bf C (f v) (h v)) = fun v => ∑ i, ∑ j, f v i * ((C i j : ℝ) * h v j) :=
        funext fun v => bf_eq_sum C (f v) (h v)
      rw [e]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((continuous_apply i).comp hf).mul (continuous_const.mul ((continuous_apply j).comp hh))
    rw [h1]
    unfold sk
    exact cBB.add ((continuous_const.mul (cbf cV cV)).add (continuous_const.mul
      ((cbf (cV.sub cP) cP).sub (cbf cP (cV.sub cP)))))
  have cF : Continuous F := by
    rw [hF]
    refine (ep_continuous.comp (cE.add cb)).mul (continuous_finsetSum _ fun j _ => continuous_const.mul
      (ep_continuous.comp (continuous_finsetSum _ fun i _ => continuous_const.mul
        ((continuous_apply i).comp cV))))
  have cch : Continuous fun v => mchart B b V C χ v := by
    unfold mchart
    exact (ep_continuous.comp (cBB.add cb)).mul ((chart_continuous cχ hs C).comp cV)
  -- the error of the expansion
  have herr : ∀ v, ‖v‖ ≤ ρ → ‖mchart B b V C χ v - F v‖ ≤ ε := by
    intro v hv
    have h1 := happ (V v) (hslow v hv)
    set q2 := 1 / 2 * bf C (V v) (V v) + 1 / 2 * sk C (V v - rm P *ᵥ V v) (rm P *ᵥ V v) with hq2
    have e1 : mchart B b V C χ v = ep (effB B C V P v v + b v) *
        (ep (-q2) * ∑' n, termU χ C (V v) n) := by
      unfold mchart
      rw [← mul_assoc, ← ep_add, effB_diag, ← hq2]
      congr 2
      ring
    rw [e1, hF]
    show ‖ep (effB B C V P v v + b v) * (ep (-q2) * ∑' n, termU χ C (V v) n) -
      ep (effB B C V P v v + b v) * ∑ j, c j * ep (∑ i, (σ j i : ℝ) * V v i)‖ ≤ ε
    rw [← mul_sub, norm_mul, ep_norm, one_mul]
    exact h1
  have i1 : Integrable fun v => ϑ v * mchart B b V C χ v :=
    (cϑ.mul cch).integrable_of_hasCompactSupport (ball_compact (r := ρ) fun v hv => by
      show ϑ v * _ = 0
      rw [hϑ v hv, zero_mul])
  have i2 : Integrable fun v => ϑ v * F v :=
    (cϑ.mul cF).integrable_of_hasCompactSupport (ball_compact (r := ρ) fun v hv => by
      show ϑ v * _ = 0
      rw [hϑ v hv, zero_mul])
  have e0 : ∫ v, ϑ v * mchart B b V C χ v = (∫ v, (ϑ v * mchart B b V C χ v - ϑ v * F v)) + ∫ v, ϑ v * F v := by
    rw [integral_sub i1 i2, sub_add_cancel]
  rw [e0]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the error
    refine (norm_integral_le_integral_norm _).trans (int_le (fun v hv => ?_) fun v => ?_)
    · rw [hϑ v hv, zero_mul, zero_mul, sub_zero, norm_zero]
    · rw [abs_of_nonneg (norm_nonneg _), ← mul_sub, norm_mul]
      by_cases hv : ‖v‖ ≤ ρ
      · exact mul_le_mul (hM v) (herr v hv) (norm_nonneg _) hM0
      · rw [hϑ v (not_le.1 hv), norm_zero, zero_mul]
        have h1 := (norm_nonneg _).trans (herr 0 (by rw [norm_zero]; exact hρ))
        exact mul_nonneg hM0 h1
  · -- the main part, slice by slice
    refine slice_bound i2 (fun v hv => by rw [hϑ v hv, zero_mul]) fun q => ?_
    obtain ⟨k', hk⟩ := hm q
    by_cases hq : ‖q‖ ≤ ρ
    swap
    · have h1 : ∫ t, ϑ (pt t q) * F (pt t q) = 0 := integral_eq_zero_of_ae (ae_of_all _ fun t => by
        show ϑ (pt t q) * F (pt t q) = 0
        rw [hϑ _ ((not_le.1 hq).trans_le (pt_snd t q)), zero_mul])
      have hA : ∀ κ : ℝ, 0 ≤ κ → 0 ≤ (∑ j, ‖c j‖) * (2 * ρ * (2 * π * (1 + ρ) * κ * M + κ * M)) :=
        fun κ hκ => by positivity
      rw [h1, norm_zero]
      exact hA _ hτ'.le
    obtain ⟨α, γ, hα, hγ, hline⟩ := eff_line hB hτ q
    set E₀ := effB B C V P (pt 0 q) (pt 0 q) with hE₀
    have hbt : ∀ t, b (pt t q) = t * b (ev0 Y) + b (pt 0 q) := by
      intro t
      rw [pt_eq t q, map_add, map_smul, smul_eq_mul]
    have hVt : ∀ t i, V (pt t q) i = t * V (ev0 Y) i + V (pt 0 q) i := by
      intro t i
      rw [pt_eq t q, map_add, map_smul]
      rfl
    set s : J → ℝ := fun j => E₀ + b (pt 0 q) + ∑ i, (σ j i : ℝ) * V (pt 0 q) i with hsdef
    set β : J → ℝ := fun j => b (ev0 Y) + ∑ i, (σ j i : ℝ) * V (ev0 Y) i with hβ
    have e1 : ∀ t, ϑ (pt t q) * F (pt t q) =
        (∑ j, c j * ep ((s j + (α * t ^ 2 + γ * t)) + β j * t)) * ϑ (pt t q) := by
      intro t
      rw [hF, mul_comm]
      congr 1
      show ep (effB B C V P (pt t q) (pt t q) + b (pt t q)) *
        ∑ j, c j * ep (∑ i, (σ j i : ℝ) * V (pt t q) i) = _
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, ← ep_add]
      congr 2
      have h1 : ∑ i, (σ j i : ℝ) * V (pt t q) i =
          (∑ i, (σ j i : ℝ) * V (ev0 Y) i) * t + ∑ i, (σ j i : ℝ) * V (pt 0 q) i := by
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [hVt]
        ring
      rw [h1, hline t, hbt t, hsdef, hβ]
      show _ = (E₀ + b (pt 0 q) + ∑ i, (σ j i : ℝ) * V (pt 0 q) i) + (α * t ^ 2 + γ * t) +
        (b (ev0 Y) + ∑ i, (σ j i : ℝ) * V (ev0 Y) i) * t
      ring
    have e2 : ∫ t, ϑ (pt t q) * F (pt t q) =
        ∫ t, (∑ j, c j * ep ((s j + (α * t ^ 2 + γ * t)) + β j * t)) * ϑ (pt t q) :=
      integral_congr_ae (ae_of_all _ e1)
    rw [e2]
    refine gap_sum hk univ c (ρ := fun j t => s j + (α * t ^ 2 + γ * t)) (fun j _ => ?_) (s := s) (β := β)
      hτ' (fun j _ t ht => ?_) fun j _ => ?_
    · exact continuous_const.add ((continuous_const.mul (continuous_pow 2)).add
        (continuous_const.mul continuous_id))
    · have h1 : s j + (α * t ^ 2 + γ * t) - s j = α * t ^ 2 + γ * t := by ring
      show |s j + (α * t ^ 2 + γ * t) - s j| ≤ _
      rw [h1]
      have h2 : |α * t ^ 2| ≤ τ * ρ ^ 2 := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul hα (pow_le_pow_left₀ (abs_nonneg _) ht 2) (by positivity) hτ0.le
      have h3 : |γ * t| ≤ 3 * Module.finrank ℝ Y * ρ * τ * ρ := by
        rw [abs_mul]
        refine mul_le_mul (hγ.trans ?_) ht (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity)) hτ0.le
      refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
      unfold gapC
      have e : (1 + ρ ^ 2 + 3 * (Module.finrank ℝ Y : ℝ) * ρ * ρ) * τ =
          τ + (τ * ρ ^ 2 + 3 * Module.finrank ℝ Y * ρ * τ * ρ) := by ring
      rw [e]
      linarith
    · have hle : τ ≤ gapC Y ρ * τ := le_mul_of_one_le_left hτ0.le hg1
      rcases hlin j with h | h
      · exact Or.inl (h.trans hle)
      · exact Or.inr ((inv_anti₀ hτ0 hle).trans h)

end Scale

end

end TrilinearHilbert.Manuscript.Bands

/-!
# Lemma 5.7 (pp. 37–38): the number of active scales of a chart

* `pb`, `IsP` — polynomial bounds in `y = log H + log(1/δ)`;
* `vh_all` — the finitely many rational vectors of bounded height;
* `atz` — the atom that carries the parameters of the chart on the line through a test vector;
* **`path_core`** — for a fixed chart in `(t, q)` of complexity `H` and kernels with zero marginal in `t`, at
  most `K (1 + log H + log(1/δ))^K` scales have an integral of size at least `δ`.  The bound does not
  depend on the quadratic, linear and horizontal parameters.

The proof follows the paper: Lemma 4.3 at Fourier frequency zero, Lemma 4.4 with an error small compared with
`δ`, and the gap scales of Lemma 3.5.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset Matrix TagPath Cramer Weyl Quasi
open Chart (ep ep_norm ep_add ep_zero Atom termU Supp Gev)
open MeanZero (lamS ThQ ThL coQ coL lamS_ev linear_ev bh_one)
open Tiny (ev sepC logb_sepC_le one_le_sepC)
open scoped Classical Real

noncomputable section

/-! ### Polynomial bounds -/

/-- `C (1 + y)^C`. -/
def pb (C : ℕ) (y : ℝ) : ℝ := C * (1 + y) ^ C

theorem pb_nonneg (C : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ pb C y :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)

/-- A nonnegative function of polynomial growth on `[0, ∞)`. -/
structure IsP (f : ℝ → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ y → 0 ≤ f y
  bd : ∃ K : ℕ, ∀ y, 0 ≤ y → f y ≤ pb K y

theorem IsP.add {f h : ℝ → ℝ} (hf : IsP f) (hh : IsP h) : IsP fun y => f y + h y := by
  obtain ⟨K, hK⟩ := hf.bd
  obtain ⟨K', hK'⟩ := hh.bd
  refine ⟨fun y hy => add_nonneg (hf.nonneg y hy) (hh.nonneg y hy), K + K', fun y hy => ?_⟩
  have h1 := exponent_mono (le_refl K) (Nat.le_add_right K K') hy
  have h2 := exponent_mono (le_refl K') (Nat.le_add_left K' K) hy
  have e : pb (K + K') y = K * (1 + y) ^ (K + K') + K' * (1 + y) ^ (K + K') := by
    unfold pb
    rw [Nat.cast_add, add_mul]
  rw [e]
  exact add_le_add ((hK y hy).trans h1) ((hK' y hy).trans h2)

theorem IsP.mul {f h : ℝ → ℝ} (hf : IsP f) (hh : IsP h) : IsP fun y => f y * h y := by
  obtain ⟨K, hK⟩ := hf.bd
  obtain ⟨K', hK'⟩ := hh.bd
  refine ⟨fun y hy => mul_nonneg (hf.nonneg y hy) (hh.nonneg y hy), K * K' + (K + K'), fun y hy => ?_⟩
  have h1 := mul_le_mul (hK y hy) (hK' y hy) (hh.nonneg y hy) (pb_nonneg K hy)
  have e : pb K y * pb K' y = ((K * K' : ℕ) : ℝ) * (1 + y) ^ (K + K') := by
    unfold pb
    rw [Nat.cast_mul, pow_add]
    ring
  rw [e] at h1
  exact h1.trans (exponent_mono (Nat.le_add_right _ _) (Nat.le_add_left _ _) hy)

theorem isP_const {c : ℝ} (hc : 0 ≤ c) : IsP fun _ => c := by
  refine ⟨fun _ _ => hc, ⌈c⌉₊, fun y hy => (Nat.le_ceil c).trans ?_⟩
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))

theorem isP_id : IsP fun y => y := by
  refine ⟨fun _ hy => hy, 1, fun y hy => ?_⟩
  unfold pb
  rw [Nat.cast_one, one_mul, pow_one]
  linarith

theorem isP_pb (C : ℕ) : IsP (pb C) := ⟨fun _ hy => pb_nonneg C hy, C, fun _ _ => le_rfl⟩

/-- Binary logarithms of quasipolynomial numbers. -/
theorem logb_le_pb {x y : ℝ} {C : ℕ} (hx : 1 ≤ x) (hxC : x ≤ qp C y) : Real.logb 2 x ≤ 2 * pb C y := by
  have h1 : Real.log x ≤ pb C y := by
    have h2 := Real.log_le_log (by linarith) hxC
    unfold qp at h2
    rwa [Real.log_exp] at h2
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h3 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4 : 0 < Real.log 2 := by linarith
  unfold Real.logb
  rw [div_le_iff₀ h4]
  have h5 : Real.log x ≤ 2 * Real.log x * Real.log 2 := by
    calc Real.log x = 2 * Real.log x * (1 / 2) := by ring
      _ ≤ 2 * Real.log x * Real.log 2 := mul_le_mul_of_nonneg_left h3 (by linarith)
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ h4.le)
  linarith

/-! ### Rational vectors of bounded height -/

theorem vh_all (I : Type) [Fintype I] (X : ℕ) : ∃ A : Finset (I → ℚ), ∀ a, a ∈ A ↔ VH X a := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℚ, ∀ x, x ∈ S ↔ BH X x := by
    refine ⟨((Icc (-(X : ℤ)) X ×ˢ range (X + 1)).image fun p => (p.1 : ℚ) / (p.2 : ℚ)).filter (BH X),
      fun x => ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩⟩
    obtain ⟨p, q, _, hq, hp, rfl⟩ := h
    exact mem_image.2 ⟨(p, q), mem_product.2 ⟨mem_Icc.2 (abs_le.1 hp), mem_range.2 (Nat.lt_succ_of_le hq)⟩, rfl⟩
  refine ⟨Fintype.piFinset fun _ => S, fun a => ?_⟩
  rw [Fintype.mem_piFinset]
  exact ⟨fun h i => (hS _).1 (h i), fun h i => (hS _).2 (h i)⟩

/-! ### The chart at a scale -/

section Core

variable {ι : Type} [Fintype ι] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem mchart_scale (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (b : X →ₗ[ℝ] ℝ) (V : X →ₗ[ℝ] (ι → ℝ)) (C : Matrix ι ι ℚ)
    (χ : (ι → ℝ) → ℂ) (r : ℝ) (v : X) :
    mchart B b V C χ (r • v) = mchart (r ^ 2 • B) (r • b) (r • V) C χ v := by
  have h1 : V (r • v) = (r • V) v := map_smul V r v
  have h2 : B (r • v) (r • v) + b (r • v) = (r ^ 2 • B) v v + (r • b) v := by
    rw [map_smul, map_smul, map_smul]
    show r * (r * B v v) + r * b v = r ^ 2 * B v v + r * b v
    ring
  unfold mchart
  rw [h1, h2]

/-- The parameters of the chart on the line through `z`. -/
def atz (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (b : X →ₗ[ℝ] ℝ) (V : X →ₗ[ℝ] (ι → ℝ)) (C : Matrix ι ι ℚ)
    (χ : (ι → ℝ) → ℂ) (z : X) : Atom ι :=
  { lam := B z z, β := b z, θ := V z, C := C, χ := χ, c := 1 }

theorem atz_lam (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (b : X →ₗ[ℝ] ℝ) (V : X →ₗ[ℝ] (ι → ℝ)) (C : Matrix ι ι ℚ)
    (χ : (ι → ℝ) → ℂ) (P : Matrix ι ι ℚ) (z : X) :
    effB B C V P z z = ev (ThQ (atz B b V C χ z)) (coQ P) := by
  rw [← lamS_ev, effB_diag]
  rfl

end Core

theorem one_div_le_qp {δ y : ℝ} (hδ : 0 < δ) (h : Real.log (1 / δ) ≤ y) : 1 / δ ≤ qp 1 y := by
  have h0 : 0 < 1 / δ := one_div_pos.2 hδ
  calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log h0).symm
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ?_
      rw [Nat.cast_one, one_mul, pow_one]
      linarith

theorem nat_le_qp_log {H : ℕ} {y : ℝ} (hH : 1 ≤ H) (h : Real.log H ≤ y) : (H : ℝ) ≤ qp 1 y := by
  refine (le_qp_log hH).trans (Real.exp_le_exp.2 ?_)
  rw [Nat.cast_one, one_mul, one_mul, pow_one, pow_one]
  linarith

section Count

/-- **Lemma 5.7, the count for a chart.** -/
theorem path_core (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} (hg : 5 ≤ g) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {H : ℕ} {B : Sp Y →ₗ[ℝ] Sp Y →ₗ[ℝ] ℝ} {b : Sp Y →ₗ[ℝ] ℝ}
      {V : Sp Y →ₗ[ℝ] (ι → ℝ)} {C : Matrix ι ι ℚ} {χ : (ι → ℝ) → ℂ}, 2 ≤ H →
      (Fintype.card ι : ℝ) ≤ Real.log H → (∀ i j, BH H (C i j)) → Supp χ H → Gev g H χ →
      (∀ x y, B x y = B y x) → ∀ {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∀ (N : Finset ℤ) {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {ϑ : ℤ → Sp Y → ℂ}, (∀ n ∈ N, Continuous (ϑ n)) →
      (∀ n ∈ N, ∀ v, ‖ϑ n v‖ ≤ H) → (∀ n ∈ N, ∀ v v', ‖ϑ n v - ϑ n v'‖ ≤ H * ‖v - v'‖) →
      (∀ n ∈ N, ∀ v, ρ < ‖v‖ → ϑ n v = 0) →
      (∀ n ∈ N, ∀ y, ∃ k', Mean0 ρ H (fun t => ϑ n (pt t y)) k') →
      (∀ n ∈ N, δ ≤ ‖∫ v, ϑ n v * mchart B b V C χ (q n • v)‖) →
      (N.card : ℝ) ≤ pb K (Real.log H + Real.log (1 / δ)) := by
  obtain ⟨K₁, h43⟩ := lemma_4_3 (Sp Y) g hρ
  -- fixed natural numbers
  obtain ⟨nρ, hnρ⟩ : ∃ n : ℕ, 1 + ρ ≤ n := ⟨_, Nat.le_ceil _⟩
  obtain ⟨vX, hvX⟩ : ∃ n : ℕ, vb (Sp Y) ρ ≤ n := ⟨_, Nat.le_ceil _⟩
  obtain ⟨G, hG⟩ : ∃ n : ℕ, gapC Y ρ * (2 * ρ * (2 * π * (1 + ρ) + 1)) * vb Y ρ ≤ n := ⟨_, Nat.le_ceil _⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = 2 + (K₁ + nρ) + 1 := ⟨_, rfl⟩
  obtain ⟨cε, hcε⟩ : ∃ c, c = 4 * (vX + 1) + 1 + 1 := ⟨_, rfl⟩
  obtain ⟨K₂, h44⟩ := chart_level hg (c₁ + cε)
  obtain ⟨cX, hcX⟩ : ∃ c, c = 2 + (2 + K₂ + 1) + c₁ := ⟨_, rfl⟩
  obtain ⟨cτ, hcτ⟩ : ∃ c, c = 4 * (G + 1) + cX + 1 + 1 := ⟨_, rfl⟩
  -- the bound for one family of evaluations
  obtain ⟨Fa, hFa⟩ : ∃ Fa : ℝ → ℝ, Fa = fun y => (1 + y + y * y) *
      (5 * ((1 + y + y * y + 1) * ((1 + y + y * y + 1) * (1 + y + y * y + 1))) * (2 * pb (2 + cX) y) +
        2 * pb (cτ + cτ) y + 1) := ⟨_, rfl⟩
  have pd : IsP fun y => 1 + y + y * y := ((isP_const zero_le_one).add isP_id).add (isP_id.mul isP_id)
  have pd1 := pd.add (isP_const zero_le_one)
  have pF : IsP Fa := by
    rw [hFa]
    exact pd.mul ((((isP_const (by norm_num : (0 : ℝ) ≤ 5)).mul (pd1.mul (pd1.mul pd1))).mul
      ((isP_const zero_le_two).mul (isP_pb _))).add ((isP_const zero_le_two).mul (isP_pb _)) |>.add
        (isP_const zero_le_one))
  obtain ⟨K, hK⟩ := ((isP_const (Nat.cast_nonneg (Fintype.card (Option (Fin (Module.finrank ℝ Y) × Bool)) + 1) :
    (0 : ℝ) ≤ ((Fintype.card (Option (Fin (Module.finrank ℝ Y) × Bool)) + 1 : ℕ) : ℝ))).mul pF).bd
  refine ⟨K, ?_⟩
  intro ι _ H B b V C χ hH2 hdim hCH hs hχ hB q hq0 hq N δ hδ hδ1 ϑ cϑ hϑH hϑL hϑ0 hmean hbig
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log H + Real.log (1 / δ) := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 ≤ y := by rw [hy]; exact add_nonneg hlogH hlogδ
  have hHy : Real.log H ≤ y := by rw [hy]; linarith
  have hHq : (H : ℝ) ≤ qp 1 y := nat_le_qp_log (by omega) hHy
  have hδq : 1 / δ ≤ qp 1 y := one_div_le_qp hδ (by rw [hy]; linarith)
  -- `T`
  have hqp1 : 1 ≤ qp K₁ y := one_le_qp K₁ hy0
  have hnρ1 : (1 : ℝ) ≤ nρ := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = ⌈qp K₁ y * nρ⌉₊ := ⟨_, rfl⟩
  have hTge : qp K₁ y * nρ ≤ T := by rw [hT]; exact Nat.le_ceil _
  have hTqp : qp K₁ y ≤ T := (le_mul_of_one_le_right (by linarith) hnρ1).trans hTge
  have hTr1 : (1 : ℝ) ≤ T := hqp1.trans hTqp
  have hT1 : 1 ≤ T := by exact_mod_cast hTr1
  have hTq : (T : ℝ) ≤ qp c₁ y := by
    rw [hT, hc₁]
    refine (Nat.ceil_lt_add_one (mul_nonneg (qp_pos _ _).le (Nat.cast_nonneg _))).le.trans ?_
    exact add_le_qp hy0 (mul_le_qp hy0 le_rfl (Nat.cast_nonneg _) (nat_le_qp nρ hy0)) (one_le_qp 1 hy0)
  -- `ε`
  have hvX1 : (0 : ℝ) < vX + 1 := by positivity
  have hH0 : (0 : ℝ) < H := by linarith
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = δ / (4 * (vX + 1) * H) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; positivity
  have hεq : 1 / ε ≤ qp (c₁ + cε) y := by
    have e : 1 / ε = ((4 * (vX + 1) : ℕ) : ℝ) * H * (1 / δ) := by
      rw [hεd, one_div_div]
      push_cast
      ring
    rw [e]
    refine (mul_le_qp hy0 (mul_le_qp hy0 (nat_le_qp _ hy0) hH0.le hHq) (one_div_pos.2 hδ).le hδq).trans ?_
    rw [← hcε]
    exact qp_mono (Nat.le_add_left _ _) hy0
  -- `XX`
  obtain ⟨XX, hXX⟩ : ∃ XX, XX = ⌈qp K₂ y⌉₊ + T := ⟨_, rfl⟩
  have hTX : T ≤ XX := by rw [hXX]; exact Nat.le_add_left _ _
  have hTXr : (T : ℝ) ≤ XX := by exact_mod_cast hTX
  have hX1 : 1 ≤ XX := hT1.trans hTX
  have hX1r : (1 : ℝ) ≤ XX := by exact_mod_cast hX1
  have hK₂X : qp K₂ y ≤ XX := by
    rw [hXX, Nat.cast_add]
    linarith [Nat.le_ceil (qp K₂ y)]
  have hXXq : (XX : ℝ) ≤ qp cX y := by
    rw [hXX, hcX, Nat.cast_add]
    refine add_le_qp hy0 ?_ hTq
    exact (Nat.ceil_lt_add_one (qp_pos _ _).le).le.trans (add_le_qp hy0 le_rfl (one_le_qp 1 hy0))
  -- `τ`
  have hG1 : (0 : ℝ) < G + 1 := by positivity
  have hX0 : (0 : ℝ) < XX := by linarith
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = δ / (4 * (G + 1) * XX * H) := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτd]; positivity
  have hτi : τ⁻¹ = ((4 * (G + 1) : ℕ) : ℝ) * XX * H * (1 / δ) := by
    rw [hτd, inv_div]
    push_cast
    ring
  have hG4 : (4 : ℝ) ≤ ((4 * (G + 1) : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  have hδ1' : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
  have hτbig : 4 * (XX : ℝ) * 2 ≤ τ⁻¹ := by
    have hH2r : (2 : ℝ) ≤ H := by exact_mod_cast hH2
    have h1 : 4 * (XX : ℝ) ≤ ((4 * (G + 1) : ℕ) : ℝ) * XX := mul_le_mul_of_nonneg_right hG4 hX0.le
    have h2 : 4 * (XX : ℝ) * 2 ≤ ((4 * (G + 1) : ℕ) : ℝ) * XX * H :=
      mul_le_mul h1 hH2r zero_le_two (by positivity)
    rw [hτi]
    exact h2.trans (le_mul_of_one_le_right (by positivity) hδ1')
  have hτi1 : 1 ≤ τ⁻¹ := by linarith
  have hτ1 : τ ≤ 1 := (one_le_inv₀ hτ).1 hτi1
  have hτq : τ⁻¹ ≤ qp cτ y := by
    rw [hτi, hcτ]
    exact mul_le_qp hy0 (mul_le_qp hy0 (mul_le_qp hy0 (nat_le_qp _ hy0) hX0.le hXXq) hH0.le hHq)
      (one_div_pos.2 hδ).le hδq
  -- the exceptional scales
  obtain ⟨A₂, hA₂⟩ := vh_all (Option (ι × ι)) XX
  obtain ⟨A₁, hA₁⟩ := vh_all (Option ι) XX
  have hq2 : ∀ n, q (n + 1) ^ 2 ≤ q n ^ 2 / 2 := by
    intro n
    have h1 := pow_le_pow_left₀ (hq0 (n + 1)).le (hq n) 2
    have h2 : (q n / 2) ^ 2 = q n ^ 2 / 4 := by ring
    have h3 : 0 ≤ q n ^ 2 := sq_nonneg _
    rw [h2] at h1
    linarith
  have hEk := fun k : Option (Fin (Module.finrank ℝ Y) × Bool) =>
    gap_one hX1 (ThQ (atz B b V C χ (tst Y k))) A₂ (fun a ha => (hA₂ a).1 ha) (q := fun n => q n ^ 2)
      (fun n => pow_pos (hq0 n) 2) hq2 N hτ hτ1
  choose Ek _ hEc hEg using hEk
  obtain ⟨E₁, _, hE1c, hE1g⟩ := gap_one hX1 (ThL (atz B b V C χ (ev0 Y))) A₁ (fun a ha => (hA₁ a).1 ha)
    hq0 hq N hτ hτ1
  -- the size of one exceptional set
  have hDy : (Fintype.card ι : ℝ) ≤ y := hdim.trans hHy
  have hD0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hfam : ∀ (I : Type) [Fintype I], (Fintype.card I : ℝ) ≤ 1 + y + y * y →
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I XX) + Real.logb 2 (τ⁻¹ / τ) + 1) ≤ Fa y := by
    intro I _ hI
    have hI0 : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
    have hyy : 0 ≤ 1 + y + y * y := hI0.trans hI
    have h1 : Real.logb 2 (2 * (XX : ℝ)) ≤ 2 * pb (2 + cX) y :=
      logb_le_pb (by linarith) (mul_le_qp hy0 (nat_le_qp 2 hy0) hX0.le hXXq)
    have h2 : Real.logb 2 (τ⁻¹ / τ) ≤ 2 * pb (cτ + cτ) y := by
      rw [div_eq_mul_inv]
      refine logb_le_pb ?_ (mul_le_qp hy0 hτq (inv_pos.2 hτ).le hτq)
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ τ⁻¹ * τ⁻¹ := mul_le_mul hτi1 hτi1 zero_le_one (by linarith)
    have h30 : 0 ≤ Real.logb 2 (2 * (XX : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
    have h3 := logb_sepC_le (I := I) hX1
    have h4 : ((Fintype.card I : ℝ) + 1) ^ 3 ≤
        (1 + y + y * y + 1) * ((1 + y + y * y + 1) * (1 + y + y * y + 1)) := by
      have h5 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (Fintype.card I : ℝ) + 1)
        (by linarith : (Fintype.card I : ℝ) + 1 ≤ 1 + y + y * y + 1) 3
      refine h5.trans (le_of_eq ?_)
      ring
    have h40 : 0 ≤ (1 + y + y * y + 1) * ((1 + y + y * y + 1) * (1 + y + y * y + 1)) := by
      have : 0 ≤ 1 + y + y * y + 1 := by linarith
      positivity
    have h6 : Real.logb 2 (sepC I XX) ≤
        5 * ((1 + y + y * y + 1) * ((1 + y + y * y + 1) * (1 + y + y * y + 1))) * (2 * pb (2 + cX) y) :=
      h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) h1 h30 (by linarith))
    have h7 : 0 ≤ Real.logb 2 (sepC I XX) := Real.logb_nonneg (by norm_num) (one_le_sepC XX)
    have h8 : 0 ≤ Real.logb 2 (τ⁻¹ / τ) := by
      refine Real.logb_nonneg (by norm_num) ?_
      rw [div_eq_mul_inv]
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ τ⁻¹ * τ⁻¹ := mul_le_mul hτi1 hτi1 zero_le_one (by linarith)
    rw [hFa]
    beta_reduce
    exact mul_le_mul hI (by linarith) (by linarith) hyy
  have hc2 : (Fintype.card (Option (ι × ι)) : ℝ) ≤ 1 + y + y * y := by
    rw [Fintype.card_option, Fintype.card_prod, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    have := mul_le_mul hDy hDy hD0 hy0
    linarith
  have hc1 : (Fintype.card (Option ι) : ℝ) ≤ 1 + y + y * y := by
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
    have := mul_nonneg hy0 hy0
    linarith
  -- every scale is exceptional
  have hsub : N ⊆ E₁ ∪ univ.biUnion Ek := by
    intro n hn
    by_contra hnE
    rw [mem_union, not_or] at hnE
    have hnk : ∀ k, n ∉ Ek k := fun k h => hnE.2 (mem_biUnion.2 ⟨k, mem_univ k, h⟩)
    obtain ⟨r, hr⟩ : ∃ r, r = q n := ⟨_, rfl⟩
    -- Lemma 4.3 at frequency zero
    have hint : (fun v => ϑ n v * mchart B b V C χ (q n • v)) =
        fun v => ϑ n v * mchart (r ^ 2 • B) (r • b) (r • V) C χ v := funext fun v => by
      rw [mchart_scale, hr]
    have hbn := hbig n hn
    rw [hint] at hbn
    have hft : ∃ ξ₀, 3 * δ / 4 ≤ ‖ft (fun z => ϑ n z * mchart (r ^ 2 • B) (r • b) (r • V) C χ z) ξ₀‖ := by
      refine ⟨0, le_trans (by linarith) (hbn.trans (le_of_eq ?_))⟩
      congr 1
      unfold ft
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show _ = ep (-inner ℝ z (0 : Sp Y)) * _
      rw [inner_zero_right, neg_zero, ep_zero, one_mul]
    have hB' : ∀ x z, (r ^ 2 • B) x z = (r ^ 2 • B) z x := fun x z => by
      show r ^ 2 * B x z = r ^ 2 * B z x
      rw [hB]
    obtain ⟨Ps, H', hH', _, _, hPs, hiso, hslow, heff⟩ := h43 hH2 hdim hCH hs hχ hB' (cϑ n hn) (hϑH n hn)
      (hϑL n hn) (hϑ0 n hn) hδ hδ1 hft
    rw [← hy] at hH' hslow heff
    have hPsT : ∀ i j, BH T (Ps i j) := fun i j => (hPs i j).mono (by
      have h1 : (H' : ℝ) ≤ T := hH'.trans hTqp
      exact_mod_cast h1)
    -- Lemma 4.4
    obtain ⟨J, hJ, c, σ, hσ, hc, happ⟩ := h44 hH2 hdim hCH hs hχ hPsT hiso hT1
      (hTq.trans (qp_mono (Nat.le_add_right _ _) hy0)) hε hy0 hHy hεq hK₂X
    -- the slow component
    have hslow' : ∀ v, ‖v‖ ≤ ρ → ∀ i, |(rm Ps *ᵥ (r • V) v) i| ≤ T := by
      intro v hv i
      refine (hslow v i).trans (le_trans ?_ hTge)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    -- the effective form is tiny
    have htiny : ∀ k, |effB (r ^ 2 • B) C (r • V) Ps (tst Y k) (tst Y k)| ≤ τ := by
      intro k
      have h1 : |q n ^ 2 * ev (ThQ (atz B b V C χ (tst Y k))) (coQ Ps)| ≤ τ ∨
          τ⁻¹ ≤ |q n ^ 2 * ev (ThQ (atz B b V C χ (tst Y k))) (coQ Ps)| :=
        hEg k n hn (hnk k) (coQ Ps) ((hA₂ _).2 fun o => by
          rcases o with _ | o
          · exact bh_one hX1
          · exact (hPsT o.1 o.2).mono hTX)
      have e : q n ^ 2 * ev (ThQ (atz B b V C χ (tst Y k))) (coQ Ps) =
          effB (r ^ 2 • B) C (r • V) Ps (tst Y k) (tst Y k) := by
        rw [← atz_lam, effB_scale, hr]
      rw [e] at h1
      refine h1.resolve_right (not_le.2 ?_)
      have h2 := heff (tst Y k) (tst Y k)
      have h3 := tst_norm k
      have h4 : qp K₁ y * ‖tst Y k‖ * ‖tst Y k‖ ≤ T * 2 * 2 :=
        mul_le_mul (mul_le_mul hTqp h3 (norm_nonneg _) (by linarith)) h3 (norm_nonneg _) (by linarith)
      linarith
    -- the linear frequencies
    have hlin : ∀ j, |(r • b) (ev0 Y) + ∑ i, (σ j i : ℝ) * (r • V) (ev0 Y) i| ≤ τ ∨
        τ⁻¹ ≤ |(r • b) (ev0 Y) + ∑ i, (σ j i : ℝ) * (r • V) (ev0 Y) i| := by
      intro j
      have h1 : |q n * ev (ThL (atz B b V C χ (ev0 Y))) (coL (σ j))| ≤ τ ∨
          τ⁻¹ ≤ |q n * ev (ThL (atz B b V C χ (ev0 Y))) (coL (σ j))| :=
        hE1g n hn hnE.1 (coL (σ j)) ((hA₁ _).2 fun o => by
          rcases o with _ | o
          · exact bh_one hX1
          · exact hσ j o)
      have e : q n * ev (ThL (atz B b V C χ (ev0 Y))) (coL (σ j)) =
          (r • b) (ev0 Y) + ∑ i, (σ j i : ℝ) * (r • V) (ev0 Y) i := by
        rw [← linear_ev, mul_add, mul_sum, ← hr]
        show r * b (ev0 Y) + ∑ i, r * ((σ j i : ℝ) * V (ev0 Y) i) =
          r * b (ev0 Y) + ∑ i, (σ j i : ℝ) * (r * V (ev0 Y) i)
        congr 1
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      rwa [e] at h1
    have cχ : Continuous χ := (hχ.1 0).continuous
    have hsm := scale_small hB' (r • b) (r • V) cχ hs (cϑ n hn) (hϑH n hn) (hϑ0 n hn) (hmean n hn) hslow'
      happ hτ htiny hlin
    -- the numbers
    have hvX0 : 0 ≤ vb (Sp Y) ρ := vb_nonneg _
    have hvY0 : 0 ≤ vb Y ρ := vb_nonneg _
    have t1 : (H : ℝ) * ε * vb (Sp Y) ρ ≤ δ / 4 := by
      have h1 : (H : ℝ) * ε * vb (Sp Y) ρ ≤ H * ε * (vX + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine h1.trans (le_of_eq ?_)
      have a1 := hvX1.ne'
      have a2 := hH0.ne'
      rw [hεd]
      first
        | (field_simp; done)
        | (field_simp; ring)
    have t2 : (∑ j, ‖c j‖) * (2 * ρ * (2 * π * (1 + ρ) * (gapC Y ρ * τ) * H + gapC Y ρ * τ * H)) * vb Y ρ ≤
        δ / 4 := by
      have e : (∑ j, ‖c j‖) * (2 * ρ * (2 * π * (1 + ρ) * (gapC Y ρ * τ) * H + gapC Y ρ * τ * H)) * vb Y ρ =
          (∑ j, ‖c j‖) * (τ * H) * (gapC Y ρ * (2 * ρ * (2 * π * (1 + ρ) + 1)) * vb Y ρ) := by ring
      rw [e]
      have hg0 : 0 ≤ gapC Y ρ := zero_le_one.trans (one_le_gapC hρ)
      have h0 : 0 ≤ gapC Y ρ * (2 * ρ * (2 * π * (1 + ρ) + 1)) * vb Y ρ := by positivity
      have h1 : (∑ j, ‖c j‖) * (τ * H) * (gapC Y ρ * (2 * ρ * (2 * π * (1 + ρ) + 1)) * vb Y ρ) ≤
          XX * (τ * H) * (G + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) (by linarith) h0 (by positivity)
      refine h1.trans (le_of_eq ?_)
      have a1 := hG1.ne'
      have a2 := hH0.ne'
      have a3 := hX0.ne'
      rw [hτd]
      first
        | (field_simp; done)
        | (field_simp; ring)
    linarith
  -- the count
  have h1 : (N.card : ℝ) ≤ (E₁.card : ℝ) + ∑ k, ((Ek k).card : ℝ) := by
    have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    exact_mod_cast h2
  have h2 : ∑ k, ((Ek k).card : ℝ) ≤
      (Fintype.card (Option (Fin (Module.finrank ℝ Y) × Bool)) : ℝ) * Fa y := by
    refine (sum_le_sum fun k _ => (hEc k).trans (hfam _ hc2)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h3 := hE1c.trans (hfam _ hc1)
  refine le_trans ?_ (hK y hy0)
  show (N.card : ℝ) ≤ ((Fintype.card (Option (Fin (Module.finrank ℝ Y) × Bool)) + 1 : ℕ) : ℝ) * Fa y
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  linarith

end Count

end

end TrilinearHilbert.Manuscript.Bands

/-!
# Lemma 5.7 (p. 37): products of chart atoms in several variables

"The six atoms combine into the multivariable chart setting of Lemma 4.3."

* `IsCh g H F` — `F` is a unimodular constant times a multivariable chart of complexity at most `H`;
* `IsCh.atom` — an atom composed with a linear functional;
* `tsum_mul`, `IsCh.mul` — products, from the product rule of Lemma 4.2.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset Matrix TagPath Cramer Weyl
open Chart (ep ep_norm ep_add Atom termU Supp Gev Cx lat qf qf_blocks summable_term)
open scoped Classical Real

noncomputable section

/-- A unimodular constant times a multivariable chart of complexity at most `H`. -/
def IsCh {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (g H : ℕ) (F : X → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (b : X →ₗ[ℝ] ℝ) (V : X →ₗ[ℝ] (ι → ℝ))
    (a : Atom ι), Cx g H a ∧ (∀ x y, B x y = B y x) ∧ ∀ v, F v = a.c * mchart B b V a.C a.χ v

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem IsCh.mono {g H H' : ℕ} (h : H ≤ H') {F : X → ℂ} (hF : IsCh g H F) : IsCh g H' F := by
  obtain ⟨ι, hι, B, b, V, a, ha, hB, he⟩ := hF
  exact ⟨ι, hι, B, b, V, a, ha.mono h, hB, he⟩

/-- **An atom of a linear functional.** -/
theorem IsCh.atom {ι : Type} [Fintype ι] {g H : ℕ} {a : Atom ι} (ha : Cx g H a) (ℓ : X →ₗ[ℝ] ℝ) :
    IsCh g H fun v => a.eval (ℓ v) := by
  refine ⟨ι, inferInstance, a.lam • (LinearMap.mul ℝ ℝ).compl₁₂ ℓ ℓ, a.β • ℓ,
    (LinearMap.toSpanSingleton ℝ (ι → ℝ) a.θ) ∘ₗ ℓ, a, ha, fun x y => ?_, fun v => ?_⟩
  · show a.lam * (ℓ x * ℓ y) = a.lam * (ℓ y * ℓ x)
    ring
  · have h1 : a.hv (ℓ v) = ((LinearMap.toSpanSingleton ℝ (ι → ℝ) a.θ) ∘ₗ ℓ) v := by
      funext i
      show a.θ i * ℓ v = ℓ v * a.θ i
      ring
    unfold Atom.eval
    beta_reduce
    rw [h1, mul_assoc]
    show a.c * (ep (a.lam * ℓ v ^ 2 + a.β * ℓ v) * _) = a.c * (ep (a.lam * (ℓ v * ℓ v) + a.β * ℓ v) * _)
    rw [sq]
    first
      | done
      | rfl

/-- **The lattice sums multiply.** -/
theorem tsum_mul {ι κ : Type} [Fintype ι] [Fintype κ] (a : Atom ι) (b : Atom κ) {R S : ℝ} (ha : Supp a.χ R)
    (hb : Supp b.χ S) (u : ι → ℝ) (w : κ → ℝ) :
    (∑' n, termU a.χ a.C u n) * ∑' n, termU b.χ b.C w n =
      ∑' n, termU (a.mul b).χ (a.mul b).C (Sum.elim u w) n := by
  obtain ⟨e, he⟩ : ∃ e, e = Equiv.sumArrowEquivProdArrow ι κ ℤ := ⟨_, rfl⟩
  have hterm : ∀ n : ι ⊕ κ → ℤ, termU (a.mul b).χ (a.mul b).C (Sum.elim u w) n =
      termU a.χ a.C u (e n).1 * termU b.χ b.C w (e n).2 := by
    intro n
    rw [he]
    have e1 : (fun i => (Sum.elim u w - lat n) (Sum.inl i)) =
        u - lat (Equiv.sumArrowEquivProdArrow ι κ ℤ n).1 := rfl
    have e2 : (fun j => (Sum.elim u w - lat n) (Sum.inr j)) =
        w - lat (Equiv.sumArrowEquivProdArrow ι κ ℤ n).2 := rfl
    have e3 : (fun i => (Sum.elim u w : ι ⊕ κ → ℝ) (Sum.inl i)) = u := rfl
    have e4 : (fun j => (Sum.elim u w : ι ⊕ κ → ℝ) (Sum.inr j)) = w := rfl
    unfold termU
    show a.χ (fun i => (Sum.elim u w - lat n) (Sum.inl i)) *
        b.χ (fun j => (Sum.elim u w - lat n) (Sum.inr j)) *
        ep (qf (Matrix.fromBlocks a.C 0 0 b.C) (Sum.elim u w) (Sum.elim u w - lat n)) = _
    rw [qf_blocks, e1, e2, e3, e4, ep_add]
    ring
  rw [tsum_congr hterm, Equiv.tsum_eq e (fun z => termU a.χ a.C u z.1 * termU b.χ b.C w z.2)]
  exact tsum_mul_tsum_of_summable_norm (summable_term ha a.C u) (summable_term hb b.C w)

/-- **Products of charts.** -/
theorem IsCh.mul {g H K : ℕ} (hg : 1 ≤ g) {F G : X → ℂ} (hF : IsCh g H F) (hG : IsCh g K G) :
    IsCh g (4 * H * K) fun v => F v * G v := by
  obtain ⟨ι, hι, B, b, V, a, ha, hB, he⟩ := hF
  obtain ⟨κ, hκ, B', b', V', a', ha', hB', he'⟩ := hG
  refine ⟨ι ⊕ κ, inferInstance, B + B', b + b',
    { toFun := fun v => Sum.elim (V v) (V' v)
      map_add' := fun x y => by
        funext i
        rcases i with i | i
        · show V (x + y) i = V x i + V y i
          rw [map_add]
          rfl
        · show V' (x + y) i = V' x i + V' y i
          rw [map_add]
          rfl
      map_smul' := fun s x => by
        funext i
        rcases i with i | i
        · show V (s • x) i = s * V x i
          rw [map_smul]
          rfl
        · show V' (s • x) i = s * V' x i
          rw [map_smul]
          rfl },
    a.mul a', ha.mul hg ha', fun x y => ?_, fun v => ?_⟩
  · show B x y + B' x y = B y x + B' y x
    rw [hB, hB']
  · beta_reduce
    rw [he, he']
    unfold mchart
    show a.c * (ep (B v v + b v) * _) * (a'.c * (ep (B' v v + b' v) * _)) =
      a.c * a'.c * (ep (B v v + B' v v + (b v + b' v)) *
        ∑' n, termU (a.mul a').χ (a.mul a').C (Sum.elim (V v) (V' v)) n)
    rw [← tsum_mul a a' ha.supp ha'.supp (V v) (V' v)]
    have e : B v v + B' v v + (b v + b' v) = (B v v + b v) + (B' v v + b' v) := by ring
    rw [e, ep_add (B v v + b v)]
    ring

end

end TrilinearHilbert.Manuscript.Bands

/-!
# Lemma 5.7 (p. 38), last step, and Proposition 5.8 (p. 38): dyadic bands and minima

* `band_sum` — the end of the proof of Lemma 5.7: "Apply that count to the successive bands
  `2^{−n−1}δ < A_I ≤ 2^{−n}δ`, using threshold `2^{−n−1}δ`." If along a path the number of
  scales with `A_I > δ/2^{n+1}` is at most `F(δ/2^{n+1})` for every `n`, then
  `∑_{A_I ≤ δ} A_I ≤ ∑_n 2^{−n}δ · F(δ/2^{n+1})`.
* `min_sum_le` — Proposition 5.8: "For nonnegative quantities, `min(η, ∑ a_j) ≤ ∑ min(η, a_j)`."
-/

namespace TrilinearHilbert.Manuscript.Bands

open Finset
open scoped ENNReal

noncomputable section

/-- The dyadic band of a value `0 < a ≤ δ`. -/
def band (δ a : ℝ) : ℕ := ⌊Real.logb 2 (δ / a)⌋₊

theorem band_upper {δ a : ℝ} (ha : 0 < a) (haδ : a ≤ δ) : a ≤ δ / 2 ^ band δ a := by
  have hδ : 0 < δ := ha.trans_le haδ
  have h1 : 1 ≤ δ / a := (one_le_div ha).2 haδ
  have h0 : 0 ≤ Real.logb 2 (δ / a) := Real.logb_nonneg one_lt_two h1
  have hfl : ((band δ a : ℕ) : ℝ) ≤ Real.logb 2 (δ / a) := Nat.floor_le h0
  have hp : (2 : ℝ) ^ ((band δ a : ℕ) : ℝ) ≤ δ / a :=
    (Real.le_logb_iff_rpow_le one_lt_two (div_pos hδ ha)).1 hfl
  rw [Real.rpow_natCast] at hp
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ ha, mul_comm] at hp
  exact hp

theorem band_lower {δ a : ℝ} (ha : 0 < a) (haδ : a ≤ δ) : δ / 2 ^ (band δ a + 1) < a := by
  have hδ : 0 < δ := ha.trans_le haδ
  have hlt : Real.logb 2 (δ / a) < ((band δ a + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (Real.logb 2 (δ / a))
    push_cast
    exact this
  have hp : δ / a < (2 : ℝ) ^ ((band δ a + 1 : ℕ) : ℝ) :=
    (Real.logb_lt_iff_lt_rpow one_lt_two (div_pos hδ ha)).1 hlt
  rw [Real.rpow_natCast] at hp
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ ha, mul_comm] at hp
  exact hp

/-- **Summing over dyadic bands.** -/
theorem band_sum {ι : Type*} (s : Finset ι) (A : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i)
    (F : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hcount : ∀ n : ℕ, ((s.filter fun i => δ / 2 ^ (n + 1) < A i).card : ℝ) ≤
      F (δ / 2 ^ (n + 1))) :
    ENNReal.ofReal (∑ i ∈ s.filter (fun i => A i ≤ δ), A i) ≤
      ∑' n : ℕ, ENNReal.ofReal (δ / 2 ^ n * F (δ / 2 ^ (n + 1))) := by
  set s₁ := s.filter fun i => A i ≤ δ with hs₁
  set s₂ := s₁.filter fun i => A i ≠ 0 with hs₂
  have hpos : ∀ i ∈ s₂, 0 < A i ∧ A i ≤ δ := by
    intro i hi
    rw [hs₂, Finset.mem_filter, hs₁, Finset.mem_filter] at hi
    exact ⟨lt_of_le_of_ne (hA i hi.1.1) (Ne.symm hi.2), hi.1.2⟩
  have hF0 : ∀ n : ℕ, 0 ≤ F (δ / 2 ^ (n + 1)) := fun n =>
    le_trans (Nat.cast_nonneg _) (hcount n)
  set t := s₂.image (fun i => band δ (A i)) with ht
  have e1 : ∑ i ∈ s₁, A i = ∑ i ∈ s₂, A i := (Finset.sum_filter_ne_zero s₁).symm
  have e2 : ∑ i ∈ s₂, A i = ∑ n ∈ t, ∑ i ∈ s₂ with band δ (A i) = n, A i :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) A).symm
  have hfib : ∀ n ∈ t, ∑ i ∈ s₂ with band δ (A i) = n, A i ≤ δ / 2 ^ n * F (δ / 2 ^ (n + 1)) := by
    intro n _
    have hsub : (s₂.filter fun i => band δ (A i) = n) ⊆
        s.filter fun i => δ / 2 ^ (n + 1) < A i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hi2 := hpos i hi.1
      have hs : i ∈ s := by
        have h := hi.1
        rw [hs₂, Finset.mem_filter, hs₁, Finset.mem_filter] at h
        exact h.1.1
      rw [Finset.mem_filter]
      refine ⟨hs, ?_⟩
      have := band_lower hi2.1 hi2.2
      rw [hi.2] at this
      exact this
    calc ∑ i ∈ s₂ with band δ (A i) = n, A i
        ≤ ∑ i ∈ s₂ with band δ (A i) = n, δ / 2 ^ n := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_filter] at hi
          have hi2 := hpos i hi.1
          have := band_upper hi2.1 hi2.2
          rw [hi.2] at this
          exact this
      _ = ((s₂.filter fun i => band δ (A i) = n).card : ℝ) * (δ / 2 ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((s.filter fun i => δ / 2 ^ (n + 1) < A i).card : ℝ) * (δ / 2 ^ n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
            (div_pos hδ (by positivity)).le
      _ ≤ F (δ / 2 ^ (n + 1)) * (δ / 2 ^ n) :=
          mul_le_mul_of_nonneg_right (hcount n) (div_pos hδ (by positivity)).le
      _ = δ / 2 ^ n * F (δ / 2 ^ (n + 1)) := mul_comm _ _
  calc ENNReal.ofReal (∑ i ∈ s₁, A i)
      ≤ ENNReal.ofReal (∑ n ∈ t, δ / 2 ^ n * F (δ / 2 ^ (n + 1))) := by
        rw [e1, e2]
        exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum hfib)
    _ = ∑ n ∈ t, ENNReal.ofReal (δ / 2 ^ n * F (δ / 2 ^ (n + 1))) :=
        ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (div_pos hδ (by positivity)).le (hF0 n)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (δ / 2 ^ n * F (δ / 2 ^ (n + 1))) := ENNReal.sum_le_tsum _

/-- `min(η, a + b) ≤ min(η, a) + min(η, b)` for nonnegative `η, a, b`. -/
theorem min_add_le {η a b : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min η (a + b) ≤ min η a + min η b := by
  have hmb : 0 ≤ min η b := le_min hη hb
  rcases le_total η a with h1 | h1
  · rw [min_eq_left h1]
    linarith [min_le_left η (a + b)]
  · rw [min_eq_right h1]
    rcases le_total η b with h2 | h2
    · rw [min_eq_left h2]
      linarith [min_le_left η (a + b)]
    · rw [min_eq_right h2]
      exact min_le_right _ _

/-- **Proposition 5.8**: `min(η, ∑ a_j) ≤ ∑ min(η, a_j)` for nonnegative `a_j` and `η ≥ 0`. -/
theorem min_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) {η : ℝ} (hη : 0 ≤ η) :
    min η (∑ j ∈ s, a j) ≤ ∑ j ∈ s, min η (a j) := by
  revert ha
  induction s using Finset.induction_on with
  | empty => intro _; simp [hη]
  | insert i s hi ih =>
    intro ha
    have ha' : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc min η (a i + ∑ j ∈ s, a j) ≤ min η (a i) + min η (∑ j ∈ s, a j) :=
          min_add_le hη (ha i (Finset.mem_insert_self i s)) (Finset.sum_nonneg ha')
      _ ≤ min η (a i) + ∑ j ∈ s, min η (a j) := add_le_add le_rfl (ih ha')

end

end TrilinearHilbert.Manuscript.Bands

/-!
# Lemma 4.2 for charts in several variables (p. 15)

"The same statement holds for the multivariable charts introduced below."  `IsCh g H F` says that `F` is a
unimodular constant times a chart `e(B(z,z) + b(z)) ∑ χ(Vz - n) e((Vz)ᵀC(Vz - n))` of complexity at most `H`.

* `IsCh.conj`: complex conjugation, with the same complexity;
* `IsCh.comp_linear`: linear changes of the argument, in particular rescaling, with the same complexity;
* `IsCh.translate`: translation by any vector, with a complexity which does not depend on the vector;
* `IsCh.mul` (`Section05/Lemma5_7_Scales.lean`): products;
* **`lemma_4_2_multivariable`**: the four statements together.

The proof of the translation is the one of the paper: `Vh = m₀ + a₀` with `m₀ ∈ P ℤ^d` and `0 ≤ a₀ < P`.  The amplitude
is the one of `Atom.translate` for the atom with `θ = Vh`, translated by `1`, so its bounds are those of `Cx.translate`.
-/

namespace TrilinearHilbert.Manuscript.Bands

open Finset Weyl
open Chart (ep ep_norm ep_add ep_neg ep_sub_int Atom termU Cx lat lat_add qf qf_neg qf_add_left qf_add_right qf_sub_right
  qf_smul_left qf_smul_right a0 m0 kk qf_m0_int exists_period transH)
open scoped Classical Real

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Conjugation.** -/
theorem IsCh.conj {g H : ℕ} {F : X → ℂ} (hF : IsCh g H F) : IsCh g H fun v => (starRingEnd ℂ) (F v) := by
  obtain ⟨ι, hι, B, b, V, a, ha, hB, he⟩ := hF
  refine ⟨ι, hι, -B, -b, V, a.conj, ha.conj, fun x y => ?_, fun v => ?_⟩
  · show -(B x y) = -(B y x)
    rw [hB]
  · have hterm : ∀ n, (starRingEnd ℂ) (termU a.χ a.C (V v) n) = termU a.conj.χ a.conj.C (V v) n := by
      intro n
      unfold termU
      rw [map_mul, ep_neg]
      show _ = (starRingEnd ℂ) (a.χ (V v - lat n)) * ep (qf (-a.C) (V v) (V v - lat n))
      rw [qf_neg]
    show (starRingEnd ℂ) (F v) = (starRingEnd ℂ) a.c * mchart (-B) (-b) V a.conj.C a.conj.χ v
    rw [he v]
    unfold mchart
    rw [map_mul, map_mul, ep_neg, Complex.conj_tsum, tsum_congr hterm]
    show (starRingEnd ℂ) a.c * (ep (-(B v v + b v)) * _) = (starRingEnd ℂ) a.c * (ep (-(B v v) + -(b v)) * _)
    rw [neg_add]

/-- **Linear changes of the argument.**  Only `B`, `b` and `V` change; they are unrestricted. -/
theorem IsCh.comp_linear {g H : ℕ} {F : X → ℂ} (hF : IsCh g H F) (A : Y →ₗ[ℝ] X) : IsCh g H fun v => F (A v) := by
  obtain ⟨ι, hι, B, b, V, a, ha, hB, he⟩ := hF
  exact ⟨ι, hι, B.compl₁₂ A A, b.comp A, V.comp A, a, ha, fun x y => hB (A x) (A y), fun v => he (A v)⟩

/-- The complexity of a translate; it is quasipolynomial in `H`. -/
def transM (H : ℕ) : ℕ := transH ⌊Real.log H⌋₊ (H ^ ⌊Real.log H⌋₊ ^ 2) H

/-- **Translation.** -/
theorem IsCh.translate {g H : ℕ} (hg : 1 ≤ g) {F : X → ℂ} (hF : IsCh g H F) (h : X) :
    IsCh g (transM H) fun v => F (v + h) := by
  obtain ⟨ι, hι, B, b, V, a, ha, hB, he⟩ := hF
  obtain ⟨P, hP, hPH, hPC⟩ := exists_period ha.height
  -- the atom with horizontal vector `V h`, translated by `1`
  obtain ⟨a', ha'⟩ : ∃ a' : Atom ι, a' = { a with θ := V h } := ⟨_, rfl⟩
  have hχ' : a'.χ = a.χ := by rw [ha']
  have hC' : a'.C = a.C := by rw [ha']
  have hθ' : a'.θ = V h := by rw [ha']
  have hcx : Cx g H a' := by
    rw [ha']
    exact ⟨ha.base, ha.dim, ha.height, ha.supp, ha.gev, ha.unit⟩
  have ht := hcx.translate hg hP 1
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = a0 a' 1 P := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = m0 a' 1 P := ⟨_, rfl⟩
  have hVh : V h = M0 + A0 := by
    funext i
    rw [hA0, hM0]
    show V h i = m0 a' 1 P i + (a'.θ i * 1 - m0 a' 1 P i)
    rw [hθ']
    ring
  have hMl : M0 = lat fun i => (P : ℤ) * kk a' 1 P i := by
    funext i
    rw [hM0]
    show (P : ℝ) * (kk a' 1 P i : ℝ) = (((P : ℤ) * kk a' 1 P i : ℤ) : ℝ)
    push_cast
    rfl
  -- one summand, after the reindexing `n = n' + P k`
  have hterm : ∀ (u : ι → ℝ) (n : ι → ℤ), termU a.χ a.C (u + M0 + A0) (n + fun i => (P : ℤ) * kk a' 1 P i) =
      termU (a'.translate 1 P).χ a.C u n * (ep (qf a.C u A0 + qf a.C M0 u) * ep (qf a.C M0 A0)) := by
    intro u n
    have e1 : u + M0 + A0 - lat (n + fun i => (P : ℤ) * kk a' 1 P i) = (u - lat n) + A0 := by
      rw [lat_add, ← hMl]
      abel
    obtain ⟨z, hz⟩ : ∃ z : ℤ, qf a.C M0 (lat n) = z := by
      have h1 := qf_m0_int (a := a') (h := 1) (P := P) (by rw [hC']; exact hPC) n
      rwa [hC', ← hM0] at h1
    have e2 : qf a.C (u + M0 + A0) ((u - lat n) + A0) =
        qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u) + qf a.C M0 A0 + qf a.C A0 ((u - lat n) + A0) - (z : ℝ) := by
      rw [← hz]
      simp only [qf_add_left, qf_add_right, qf_sub_right]
      ring
    have e3 : (a'.translate 1 P).χ (u - lat n) = a.χ (u - lat n + A0) * ep (qf a.C A0 (u - lat n + A0)) := by
      show a'.χ (u - lat n + a0 a' 1 P) * ep (qf a'.C (a0 a' 1 P) (u - lat n + a0 a' 1 P)) = _
      rw [hχ', hC', ← hA0]
    unfold termU
    rw [e1, e2, e3, ep_sub_int,
      ep_add (qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u) + qf a.C M0 A0) (qf a.C A0 ((u - lat n) + A0)),
      ep_add (qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u)) (qf a.C M0 A0),
      ep_add (qf a.C u (u - lat n)) (qf a.C u A0 + qf a.C M0 u)]
    ring
  have hsum : ∀ v, ∑' n, termU a.χ a.C (V (v + h)) n =
      (∑' n, termU (a'.translate 1 P).χ a.C (V v) n) * (ep (qf a.C (V v) A0 + qf a.C M0 (V v)) * ep (qf a.C M0 A0)) := by
    intro v
    have e1 : V (v + h) = V v + M0 + A0 := by rw [map_add, hVh, add_assoc]
    rw [e1, ← Equiv.tsum_eq (Equiv.addRight fun i => (P : ℤ) * kk a' 1 P i) (termU a.χ a.C (V v + M0 + A0)), ← tsum_mul_right]
    exact tsum_congr fun n => hterm (V v) n
  -- the new linear phase
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => qf a.C x A0 + qf a.C M0 x
      map_add' := fun x y => by
        show qf a.C (x + y) A0 + qf a.C M0 (x + y) = qf a.C x A0 + qf a.C M0 x + (qf a.C y A0 + qf a.C M0 y)
        rw [qf_add_left, qf_add_right]
        ring
      map_smul' := fun t x => by
        have e : t • x = fun i => x i * t := funext fun i => mul_comm t (x i)
        show qf a.C (t • x) A0 + qf a.C M0 (t • x) = t * (qf a.C x A0 + qf a.C M0 x)
        rw [e, qf_smul_left, qf_smul_right]
        ring }
  -- the complexity bound does not depend on `h`
  have hbd : transH (Fintype.card ι) P H ≤ transM H := by
    have hd : Fintype.card ι ≤ ⌊Real.log H⌋₊ := Nat.le_floor ha.dim
    have hH0 : 0 < H := lt_of_lt_of_le two_pos ha.base
    have hP' : P ≤ H ^ ⌊Real.log H⌋₊ ^ 2 := by
      refine hPH.trans (Nat.pow_le_pow_right hH0 ?_)
      rw [Fintype.card_prod, sq]
      exact Nat.mul_le_mul hd hd
    unfold transM transH
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hd 2) hP')) _)) hP'
  have hcx' : Cx g (transM H) { a'.translate 1 P with C := a.C, c := a.c * ep (B h h + b h + qf a.C M0 A0) } := by
    refine Cx.mono hbd ⟨ht.base, ht.dim, ?_, ht.supp, ht.gev, ?_⟩
    · have h1 := ht.height
      rwa [show (a'.translate 1 P).C = a.C from hC'] at h1
    · show ‖a.c * ep _‖ = 1
      rw [norm_mul, ep_norm, ha.unit, mul_one]
  refine ⟨ι, hι, B, b + (2 : ℝ) • B h + L.comp V, V, _, hcx', hB, fun v => ?_⟩
  show F (v + h) = a.c * ep (B h h + b h + qf a.C M0 A0) *
    (ep (B v v + (b v + 2 * B h v + (qf a.C (V v) A0 + qf a.C M0 (V v)))) *
      ∑' n, termU (a'.translate 1 P).χ a.C (V v) n)
  rw [he (v + h)]
  unfold mchart
  have h1 : B (v + h) (v + h) + b (v + h) = (B v v + b v + 2 * B h v) + (B h h + b h) := by
    rw [map_add B, map_add b]
    simp only [LinearMap.add_apply, map_add]
    rw [hB v h]
    ring
  have h2 : B v v + (b v + 2 * B h v + (qf a.C (V v) A0 + qf a.C M0 (V v))) =
      (B v v + b v + 2 * B h v) + (qf a.C (V v) A0 + qf a.C M0 (V v)) := by ring
  rw [hsum, h1, h2, ep_add (B v v + b v + 2 * B h v) (B h h + b h), ep_add (B h h + b h) (qf a.C M0 A0),
    ep_add (B v v + b v + 2 * B h v) (qf a.C (V v) A0 + qf a.C M0 (V v))]
  ring

/-- **Lemma 4.2 for multivariable charts**: conjugation, products, affine changes of the argument. -/
theorem lemma_4_2_multivariable {g H K : ℕ} (hg : 1 ≤ g) {F G : X → ℂ} (hF : IsCh g H F) (hG : IsCh g K G) :
    (IsCh g H fun v => (starRingEnd ℂ) (F v)) ∧ (IsCh g (4 * H * K) fun v => F v * G v) ∧
      ∀ (A : Y →ₗ[ℝ] X) (h : X), IsCh g (transM H) fun v => F (A v + h) :=
  ⟨hF.conj, hF.mul hg hG, fun A h => (hF.translate hg h).comp_linear A⟩

end

end TrilinearHilbert.Manuscript.Bands
