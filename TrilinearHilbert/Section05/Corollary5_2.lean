/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section04.Lemma4_12
import TrilinearHilbert.Section05.Lemma5_1

/-!
# Corollary 5.2 (pp. 31-32): a finite predictor list

## Contents

1. Corollary 5.2 (pp. 31-32), one term: all Fourier bands together
2. Corollary 5.2 (pp. 31-32): fixed multipliers, and a series of separated terms
3. Corollary 5.2 (pp. 31-32): a finite predictor list
-/

/-!
# Corollary 5.2 (pp. 31-32), one term: all Fourier bands together

* `form_smul` — a constant factor of the kernel;
* `band` — a scale at which the Fourier test of `Q` does not vanish belongs to exactly one band
  `e^{-m-1} < A_r ≤ e^{-m}`, when `|Q| ≤ 1/4`;
* **`atom_all_bands`** — an atom `Q` with `|Q| ≤ 1` can be replaced, at every scale, by a finite sum of
  `e(λ t² + γ t)` from one list, with total error `O(2^{-M} (1 + M + log H)^p)` in the absolute
  scale-sum norm.  The bands `m ≥ M` are discarded; the others are truncated at level `M`.
  For `M = 0` nothing is subtracted, and this is Lemma 5.1 summed over all bands.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset SquareFunction SchwartzMap Chart Quasi

noncomputable section

/-! ### Constant factors -/

theorem form_smul (r : ℝ) (c : ℂ) (W : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) :
    LocalForm.HI r (fun x t => c * W x t) z = c * LocalForm.HI r W z := by
  unfold LocalForm.HI
  have h1 : ∀ x, ∫ t, c * W x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) =
      c * ∫ t, W x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) := by
    intro x
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => mul_assoc _ _ _)
  rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul]
  ring

theorem expS_smul (T : Finset (ℝ × ℝ)) (z : ℝ × ℝ → ℂ) (c : ℂ) (t : ℝ) :
    expS T (fun p => c * z p) t = c * expS T z t := by
  unfold expS
  rw [mul_sum]
  exact sum_congr rfl fun p _ => mul_assoc _ _ _

/-! ### Bands -/

/-- The Fourier test is at most `4` times the bound of `Q`. -/
theorem tst_le {Q : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b) (hQ : ∀ t, ‖Q t‖ ≤ b) (r ξ : ℝ) :
    ‖tst Q bump0 r ξ‖ ≤ 4 * b := by
  unfold tst
  have hdom : ∀ u, ‖Q (r * u) * bump0 u * ee (-(ξ * u))‖ ≤ (Set.Icc (-2 : ℝ) 2).indicator (fun _ => b) u := by
    intro u
    rw [norm_mul, norm_mul, ee_norm, mul_one]
    by_cases hu : u ∈ Set.Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem hu]
      calc ‖Q (r * u)‖ * ‖bump0 u‖ ≤ b * 1 :=
            mul_le_mul (hQ _) (Detect.bump0_le u) (norm_nonneg _) hb
        _ = b := mul_one b
    · have h0 : bump0 u = 0 := by
        by_contra h
        exact hu (abs_le.1 (bump0_support h))
      rw [Set.indicator_of_notMem hu, h0, norm_zero, mul_zero]
  have hint : Integrable ((Set.Icc (-2 : ℝ) 2).indicator fun _ => b) := by
    refine (integrable_indicator_iff measurableSet_Icc).2 ?_
    exact continuous_const.integrableOn_Icc
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) hint (ae_of_all _ hdom)).trans ?_
  rw [integral_indicator measurableSet_Icc, integral_const, smul_eq_mul]
  have hv : ((volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) 2)).real Set.univ = 4 := by
    show ((volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) 2) Set.univ).toReal = 4
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  rw [hv]

/-- **Bands.** -/
theorem band {Q : ℝ → ℂ} (hQ : ∀ t, ‖Q t‖ ≤ 1 / 4) (r : ℝ) :
    ∃ m : ℕ, (∀ ξ, tst Q bump0 r ξ = 0) ∨ ((∀ ξ, ‖tst Q bump0 r ξ‖ ≤ Real.exp (-(m : ℝ))) ∧
      ∃ ξ, Real.exp (-((m : ℝ) + 1)) < ‖tst Q bump0 r ξ‖) := by
  have h1 : ∀ ξ, ‖tst Q bump0 r ξ‖ ≤ 1 := fun ξ =>
    (tst_le (by norm_num) hQ r ξ).trans (le_of_eq (by norm_num))
  have hbdd : BddAbove (Set.range fun ξ => ‖tst Q bump0 r ξ‖) := ⟨1, by
    rintro _ ⟨ξ, rfl⟩
    exact h1 ξ⟩
  set a := ⨆ ξ, ‖tst Q bump0 r ξ‖ with ha
  have hle : ∀ ξ, ‖tst Q bump0 r ξ‖ ≤ a := fun ξ => le_ciSup hbdd ξ
  have ha1 : a ≤ 1 := ciSup_le h1
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hle 0)
  rcases ha0.eq_or_lt with h0 | hpos
  · refine ⟨0, Or.inl fun ξ => norm_le_zero_iff.1 ?_⟩
    rw [h0]
    exact hle ξ
  · have hl : 0 ≤ -Real.log a := neg_nonneg.2 (Real.log_nonpos ha0 ha1)
    refine ⟨⌊-Real.log a⌋₊, Or.inr ⟨fun ξ => (hle ξ).trans ?_, ?_⟩⟩
    · have h2 := Nat.floor_le hl
      calc a = Real.exp (Real.log a) := (Real.exp_log hpos).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    · have h2 := Nat.lt_floor_add_one (-Real.log a)
      have h3 : Real.exp (-(((⌊-Real.log a⌋₊ : ℕ) : ℝ) + 1)) < a := by
        calc Real.exp (-(((⌊-Real.log a⌋₊ : ℕ) : ℝ) + 1)) < Real.exp (Real.log a) :=
              Real.exp_lt_exp.2 (by linarith)
          _ = a := Real.exp_log hpos
      exact exists_lt_of_lt_ciSup h3

/-! ### Heights -/

theorem hgtL_mono2 (K₁ H : ℕ) {m m' k k' : ℕ} (hm : m ≤ m') (hk : k ≤ k') :
    hgtL K₁ H m k ≤ hgtL K₁ H m' k' := by
  refine Nat.ceil_le_ceil (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have h1 : (k : ℝ) ≤ k' := by exact_mod_cast hk
  have h1' : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have h2 : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem exp_le_half (m : ℕ) : Real.exp (-(m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ two_pos ?_
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

variable {κ : Type*}

theorem dep_subset {N N' : Finset ℤ} {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {X : ℝ}
    {F : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (h : N' ⊆ N) (hF : DepE N J S X F) :
    DepE N' J S X F := fun n hn => hF n (h hn)

/-- **All bands together.** -/
theorem atom_all_bands [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) : ∃ (K₁ : ℕ) (C : ℝ) (p : ℕ), 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] {H : ℕ} (M : ℕ) {Qt : Atom ι}, Cx g H Qt → Detect.LZ ≤ H →
      (∀ t, ‖Qt.eval t‖ ≤ 1) →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∃ (T : ℤ → Finset (ℝ × ℝ)) (z : ℤ → ℝ × ℝ → ℂ),
      (∀ n ∈ N, (∀ p ∈ T n, (∃ b, Cramer.VH (hgtL K₁ H M M) b ∧ p.1 = Tiny.ev (ThQ Qt) b) ∧
          (∃ b, Cramer.VH (hgtL K₁ H M M) b ∧ p.2 = Tiny.ev (ThL Qt) b) ∧
            |p.1| * q n ^ 2 ≤ hgtL K₁ H M M) ∧
        ∑ p ∈ T n, ‖z n p‖ ≤ 4 * (hgtL K₁ H M M : ℝ)) ∧
      (M = 0 → ∀ n, T n = ∅) ∧
      ∀ {J : ℤ → Finset κ} {a : ℤ → κ → ℝ},
      (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      (∀ n k, VonNeumann.Admissible (a n k) (q n) D (w n k)) →
      ∀ {i j : Fin 4}, i ≠ j → ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X →
      0 ≤ Y → Adm N q J (fun n k => Cl (a n k) (q n)) X F →
      Adm N q J (fun n k => Cl (a n k) (q n)) Y G →
      DepE N J (fun n k => Cl (a n k) (q n)) X F → DepE N J (fun n k => Cl (a n k) (q n)) Y G →
        ∑ n ∈ N, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n)
          (fun x t => w n l x t * (Qt.eval t - expS (T n) (z n) t))
          (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
          C * D * ((1 / 2 : ℝ) ^ M * (1 + Real.log H + M) ^ p) * (X * Y) := by
  classical
  obtain ⟨K₁, C, p, hC, hlv⟩ := atom_levels (κ := κ) hg hc hc2
  obtain ⟨C₅, p', hC₅, h51⟩ := lemma_5_1 (κ := κ) hg hc hc2
  obtain ⟨C₆, c60, htr⟩ := trunc_level (κ := κ) hc p
  obtain ⟨C₇, c70, hge⟩ := geom_poly p
  obtain ⟨C₈, c80, hge'⟩ := geom_poly p'
  refine ⟨K₁, 4 * (C * C₆ * C₇ + C₅ * C₈), p + p', by positivity, ?_⟩
  intro ι _ H M Qt hQt hLZ hQ1 N q hq0 hq
  set Q' : Atom ι := Qt.shrink (1 / 4) with hQ'
  have hcx : Cx g H Q' := hQt.shrink (by norm_num) (by norm_num)
  have hev : ∀ t, Q'.eval t = ((1 / 4 : ℝ) : ℂ) * Qt.eval t := fun t => eval_shrink (1 / 4) Qt t
  have hev4 : ∀ t, Qt.eval t = 4 * Q'.eval t := by
    intro t
    rw [hev]
    push_cast
    ring
  have hQ4 : ∀ t, ‖Q'.eval t‖ ≤ 1 / 4 := by
    intro t
    rw [hev, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have := hQ1 t
    linarith
  have cQ : Continuous Q'.eval := Weyl.eval_continuous Q' (hcx.gev.1 0).continuous hcx.supp
  -- the bands
  choose μ hμ using fun n : ℤ => band hQ4 (q n)
  set ZZ : ℤ → Prop := fun n => ∀ ξ, tst Q'.eval bump0 (q n) ξ = 0 with hZZ
  set Nb : ℕ → Finset ℤ := fun m => (N.filter fun n => ¬ ZZ n).filter fun n => μ n = m with hNb
  have hNbm : ∀ m n, n ∈ Nb m → n ∈ N ∧ ¬ ZZ n ∧ μ n = m := by
    intro m n hn
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact ⟨h3, h4, h2⟩
  have hNbN : ∀ m, Nb m ⊆ N := fun m n hn => (hNbm m n hn).1
  have hup : ∀ m, ∀ n ∈ Nb m, ∀ ξ, ‖tst Q'.eval bump0 (q n) ξ‖ ≤ Real.exp (-(m : ℝ)) := by
    intro m n hn
    obtain ⟨_, h2, h3⟩ := hNbm m n hn
    rw [← h3]
    exact ((hμ n).resolve_left h2).1
  have hlow : ∀ m, ∀ n ∈ Nb m, ∃ ξ, Real.exp (-((m : ℝ) + 1)) < ‖tst Q'.eval bump0 (q n) ξ‖ := by
    intro m n hn
    obtain ⟨_, h2, h3⟩ := hNbm m n hn
    rw [← h3]
    exact ((hμ n).resolve_left h2).2
  choose T₀ z₀ hTz hin using fun m : ℕ => hlv m hcx hLZ hq0 hq (hup m) (hlow m)
  -- the list
  set T : ℤ → Finset (ℝ × ℝ) := fun n => if ZZ n ∨ M ≤ μ n then ∅ else T₀ (μ n) n M with hT
  set z : ℤ → ℝ × ℝ → ℂ := fun n P => 4 * z₀ (μ n) n M P with hz
  have T0 : ∀ n, ZZ n ∨ M ≤ μ n → T n = ∅ := fun n h => if_pos h
  have T1 : ∀ n, ¬ (ZZ n ∨ M ≤ μ n) → T n = T₀ (μ n) n M := fun n h => if_neg h
  refine ⟨T, z, fun n hn => ?_, fun h0 n => T0 n (Or.inr (by omega)), ?_⟩
  · by_cases h : ZZ n ∨ M ≤ μ n
    · rw [T0 n h]
      refine ⟨fun P hP => absurd hP (notMem_empty P), ?_⟩
      rw [sum_empty]
      positivity
    · rw [T1 n h]
      have h1 := not_or.1 h
      have hnb : n ∈ Nb (μ n) := mem_filter.2 ⟨mem_filter.2 ⟨hn, h1.1⟩, rfl⟩
      obtain ⟨t1, t2, _⟩ := hTz (μ n) n hnb M
      have hle : hgtL K₁ H (μ n) M ≤ hgtL K₁ H M M :=
        hgtL_mono2 K₁ H (not_le.1 h1.2).le le_rfl
      have hle' : (hgtL K₁ H (μ n) M : ℝ) ≤ hgtL K₁ H M M := by exact_mod_cast hle
      refine ⟨fun P hP => ?_, ?_⟩
      · obtain ⟨⟨b, b1, b2⟩, ⟨b', b1', b2'⟩, b3⟩ := t1 P hP
        exact ⟨⟨b, fun o => (b1 o).mono hle, b2⟩, ⟨b', fun o => (b1' o).mono hle, b2'⟩,
          b3.trans hle'⟩
      · have e : ∑ P ∈ T₀ (μ n) n M, ‖z n P‖ = 4 * ∑ P ∈ T₀ (μ n) n M, ‖z₀ (μ n) n M P‖ := by
          rw [mul_sum]
          refine sum_congr rfl fun P _ => ?_
          show ‖(4 : ℂ) * z₀ (μ n) n M P‖ = _
          rw [norm_mul]
          norm_num
        rw [e]
        linarith [t2.trans hle']
  intro J a hdis D w hD hw hwA i j hij F G X Y hX hY hF hG hFd hGd
  have hXY : 0 ≤ X * Y := mul_nonneg hX hY
  set S := 1 + Real.log H + M with hS
  have hS1 : 1 ≤ S := by
    have h1 : 0 ≤ Real.log H := Real.log_natCast_nonneg H
    have h2 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  -- the contribution of one scale
  set f : ℤ → ℝ := fun n => ∑ l ∈ J n, q n * ‖LocalForm.HI (q n)
    (fun x t => w n l x t * (Qt.eval t - expS (T n) (z n) t))
    (two i j (fun y => F n l y) fun y => G n l y)‖ with hf
  have hscale : ∀ (n : ℤ) (l : κ) (P : ℝ → ℂ), (∀ t, Qt.eval t - expS (T n) (z n) t = 4 * P t) →
      q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * (Qt.eval t - expS (T n) (z n) t))
        (two i j (fun y => F n l y) fun y => G n l y)‖ =
      4 * (q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * P t)
        (two i j (fun y => F n l y) fun y => G n l y)‖) := by
    intro n l P hP
    have e : (fun x t => w n l x t * (Qt.eval t - expS (T n) (z n) t)) =
        fun x t => (4 : ℂ) * (w n l x t * P t) := by
      funext x t
      rw [hP t]
      ring
    rw [e, form_smul, norm_mul]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]
    ring
  have hempty : ∀ n, ZZ n ∨ M ≤ μ n → ∀ t, Qt.eval t - expS (T n) (z n) t = 4 * Q'.eval t := by
    intro n h t
    rw [T0 n h]
    unfold expS
    rw [sum_empty, sub_zero, hev4]
  -- the scales where the test vanishes
  have hz0 : ∀ n ∈ N.filter ZZ, f n = 0 := by
    intro n hn
    have hn' := (mem_filter.1 hn).2
    refine sum_eq_zero fun l _ => ?_
    rw [hscale n l Q'.eval (hempty n (Or.inl hn'))]
    have h1 := single_scale (hq0 n) hD (hwA n l) cQ.measurable Detect.bump0_cont.measurable hQ4
      Detect.bump0_le (fun u hu => bump0_one hu) (fun u hu => by
        by_contra h0
        exact absurd (bump0_support h0) (not_le.2 hu)) (A := 0) (fun ξ => by
          rw [hn' ξ, norm_zero]) hij (lp_meas (F n l)) (lp_meas (G n l)) (Lp.memLp (F n l))
      (Lp.memLp (G n l))
    rw [mul_zero, zero_mul, zero_mul] at h1
    rw [le_antisymm h1 (norm_nonneg _), mul_zero, mul_zero]
  -- the bands `m < M`
  have hlowb : ∀ m ∈ range M, ∑ n ∈ Nb m, f n ≤
      4 * (C * C₆) * D * (X * Y) * (1 / 2) ^ M * ((1 / 2 : ℝ) ^ m * (S + m) ^ p) := by
    intro m hm
    have hmM := mem_range.1 hm
    obtain ⟨_, L1⟩ := hin m hdis hD hw hwA hij hX hY (adm_subset (hNbN m) hF) (adm_subset (hNbN m) hG)
      (dep_subset (hNbN m) hFd) (dep_subset (hNbN m) hGd)
    have h1 := htr hq0 hD hw hij hX hY (dep_subset (hNbN m) hFd) (dep_subset (hNbN m) hGd) cQ
      (P := fun n k => expS (T₀ m n k) (z₀ m n k)) (bP := fun n k => ∑ P ∈ T₀ m n k, ‖z₀ m n k P‖)
      (fun n k => expS_cont _ _) (fun n k t => expS_le _ _ t) hC
      (fun n hn k t ht => (hTz m n hn k).2.2 t ht) L1 M
    have h2 : ∑ n ∈ Nb m, f n = 4 * ∑ n ∈ Nb m, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n)
        (fun x t => w n l x t * (Q'.eval t - expS (T₀ m n M) (z₀ m n M) t))
        (two i j (fun y => F n l y) fun y => G n l y)‖ := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => hscale n l _ fun t => ?_
      obtain ⟨_, k2, k3⟩ := hNbm m n hn
      have k4 : T n = T₀ m n M := by
        rw [T1 n (not_or.2 ⟨k2, by rw [k3]; exact not_le.2 hmM⟩), k3]
      have k5 : z n = fun P => 4 * z₀ m n M P := by
        show (fun P => 4 * z₀ (μ n) n M P) = _
        rw [k3]
      rw [k4, k5, expS_smul, hev4]
      ring
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    unfold lvB
    have e1 : 1 + Real.log H + m + M = S + m := by
      rw [hS]
      ring
    rw [e1]
    have h3 := exp_le_half m
    have h4 : 0 ≤ (S + m) ^ p := by positivity
    have h5 : 0 ≤ 4 * (C * C₆) * D * (X * Y) * (1 / 2) ^ M * (S + m) ^ p := by positivity
    have h6 := mul_le_mul_of_nonneg_left h3 h5
    refine le_trans (le_of_eq ?_) (h6.trans (le_of_eq ?_))
    · ring
    · ring
  -- the bands `m ≥ M`
  have hhigh : ∀ j' : ℕ, ∑ n ∈ Nb (M + j'), f n ≤
      4 * C₅ * D * (X * Y) * (1 / 2) ^ M * ((1 / 2 : ℝ) ^ j' * (S + j') ^ p') := by
    intro j'
    set m := M + j' with hm
    have h1 := h51 m hcx hLZ hq0 hq (hup m) (hlow m) hdis hD hw hwA hij hX hY
      (adm_subset (hNbN m) hF) (adm_subset (hNbN m) hG) (dep_subset (hNbN m) hFd)
      (dep_subset (hNbN m) hGd)
    have h2 : ∑ n ∈ Nb m, f n = 4 * ∑ n ∈ Nb m, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n)
        (fun x t => w n l x t * Q'.eval t) (two i j (fun y => F n l y) fun y => G n l y)‖ := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [mul_sum]
      obtain ⟨_, _, k3⟩ := hNbm m n hn
      refine sum_congr rfl fun l _ => hscale n l _ (hempty n (Or.inr ?_))
      rw [k3, hm]
      exact Nat.le_add_right M j'
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    have e1 : 1 + Real.log H + (m : ℝ) = S + j' := by
      rw [hS, hm, Nat.cast_add]
      ring
    have e2 : (1 / 2 : ℝ) ^ m = (1 / 2) ^ M * (1 / 2) ^ j' := by rw [hm, pow_add]
    rw [e1]
    have h3 := exp_le_half m
    rw [e2] at h3
    have h5 : 0 ≤ 4 * C₅ * D * (X * Y) * (S + j') ^ p' := by positivity
    have h6 := mul_le_mul_of_nonneg_left h3 h5
    refine le_trans (le_of_eq ?_) (h6.trans (le_of_eq ?_))
    · ring
    · ring
  -- summing over the bands
  set R := (N.sup μ) + 1 with hR
  have hsplit : ∑ n ∈ N, f n = ∑ m ∈ range (M + R), ∑ n ∈ Nb m, f n := by
    have h1 : ∑ n ∈ N, f n = ∑ n ∈ N.filter ZZ, f n + ∑ n ∈ N.filter (fun n => ¬ ZZ n), f n :=
      (sum_filter_add_sum_filter_not N ZZ f).symm
    rw [h1, sum_eq_zero hz0, zero_add]
    refine (sum_fiberwise_of_maps_to (g := μ) (fun n hn => ?_) f).symm
    have h2 : μ n ≤ N.sup μ := le_sup (mem_filter.1 hn).1
    rw [mem_range]
    omega
  show ∑ n ∈ N, f n ≤ _
  rw [hsplit, sum_range_add]
  have b1 : ∑ m ∈ range M, ∑ n ∈ Nb m, f n ≤
      4 * (C * C₆) * D * (X * Y) * (1 / 2) ^ M * (C₇ * S ^ p) := by
    refine (sum_le_sum hlowb).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hge S M hS1) (by positivity)
  have b2 : ∑ j' ∈ range R, ∑ n ∈ Nb (M + j'), f n ≤
      4 * C₅ * D * (X * Y) * (1 / 2) ^ M * (C₈ * S ^ p') := by
    refine (sum_le_sum fun j' _ => hhigh j').trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hge' S R hS1) (by positivity)
  have p1 : S ^ p ≤ S ^ (p + p') := pow_le_pow_right₀ hS1 (Nat.le_add_right p p')
  have p2 : S ^ p' ≤ S ^ (p + p') := pow_le_pow_right₀ hS1 (Nat.le_add_left p' p)
  have b3 := mul_le_mul_of_nonneg_left p1
    (by positivity : 0 ≤ 4 * (C * C₆) * D * (X * Y) * (1 / 2) ^ M * C₇)
  have b4 := mul_le_mul_of_nonneg_left p2
    (by positivity : 0 ≤ 4 * C₅ * D * (X * Y) * (1 / 2) ^ M * C₈)
  calc _ ≤ 4 * (C * C₆) * D * (X * Y) * (1 / 2) ^ M * (C₇ * S ^ p) +
        4 * C₅ * D * (X * Y) * (1 / 2) ^ M * (C₈ * S ^ p') := add_le_add b1 b2
    _ ≤ 4 * (C * C₆) * D * (X * Y) * (1 / 2) ^ M * C₇ * S ^ (p + p') +
        4 * C₅ * D * (X * Y) * (1 / 2) ^ M * C₈ * S ^ (p + p') := by linarith
    _ = _ := by ring

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Corollary 5.2 (pp. 31-32): fixed multipliers, and a series of separated terms

* `mulL` — multiplication of an input by a fixed function of size at most one;
* `Inp` — inputs which stay admissible under all such multiplications; `inp_fixed`, `inp_energy`,
  `inp_comp`, `inp_add`: the three classes of the paper, and sums;
* `form_mul` — a factor `ψ_a(y_a) ψ_b(y_b)` of the kernel can be moved to the inputs;
* `form_hasSum` — a form as an absolutely convergent series;
* **`series_pred`** — if `U(x,t) = ∑ c ψ_a(y_a) ψ_b(y_b) Q(t)`, then in the absolute scale-sum norm `U`
  can be replaced by the terms `s ∈ 𝒜`, with each `Q` replaced by a finite sum of `e(λ t² + γ t)`.
  The error is `2^{-M} ∑_{𝒜} |c| (1 + M + log H)^p + ∑_{not 𝒜} |c| (1 + log H)^p`, times `D X Y`.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset SquareFunction ScaleSum SchwartzMap Chart Quasi

noncomputable section

/-! ### Multipliers -/

/-- A fixed multiplier of size at most one. -/
structure Mult (ψ : ℝ → ℂ) : Prop where
  meas : Measurable ψ
  le_one : ∀ y, ‖ψ y‖ ≤ 1

theorem mul_mem {ψ : ℝ → ℂ} (h : Mult ψ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun y => ψ y * F y) 2 (volume : Measure ℝ) := by
  refine (Lp.memLp F).of_le (h.meas.mul (lp_meas F)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.le_one y)

theorem mul_ae {ψ : ℝ → ℂ} (h : Mult ψ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ y ∂(volume : Measure ℝ), (mul_mem h F).toLp (fun y => ψ y * F y) y = ψ y * F y :=
  (mul_mem h F).coeFn_toLp

/-- Multiplication as a linear map. -/
def mulLin {ψ : ℝ → ℂ} (h : Mult ψ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun F := (mul_mem h F).toLp (fun y => ψ y * F y)
  map_add' F G := by
    refine Lp.ext ?_
    filter_upwards [mul_ae h (F + G), mul_ae h F, mul_ae h G, Lp.coeFn_add F G,
      Lp.coeFn_add ((mul_mem h F).toLp (fun y => ψ y * F y))
        ((mul_mem h G).toLp (fun y => ψ y * G y))] with y a1 a2 a3 a4 a5
    rw [a1, a5, Pi.add_apply, a2, a3, a4, Pi.add_apply]
    ring
  map_smul' c F := by
    refine Lp.ext ?_
    filter_upwards [mul_ae h (c • F), mul_ae h F, Lp.coeFn_smul c F,
      Lp.coeFn_smul c ((mul_mem h F).toLp (fun y => ψ y * F y))] with y a1 a2 a3 a4
    rw [a1, RingHom.id_apply, a4, Pi.smul_apply, a2, a3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

theorem mul_norm {ψ : ℝ → ℂ} (h : Mult ψ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖mulLin h F‖ ≤ 1 * ‖F‖ := by
  rw [one_mul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [mul_ae h F] with y hy
  show ‖(mul_mem h F).toLp (fun y => ψ y * F y) y‖ ≤ ‖F y‖
  rw [hy, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.le_one y)

/-- **Multiplication by a fixed function.** -/
def mulL {ψ : ℝ → ℂ} (h : Mult ψ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (mulLin h).mkContinuous 1 (mul_norm h)

theorem mulL_ae {ψ : ℝ → ℂ} (h : Mult ψ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ y ∂(volume : Measure ℝ), mulL h F y = ψ y * F y := mul_ae h F

theorem mulL_norm {ψ : ℝ → ℂ} (h : Mult ψ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖mulL h F‖ ≤ ‖F‖ := (mul_norm h F).trans (le_of_eq (one_mul _))

/-! ### Inputs that admit multipliers -/

variable {κ : Type*}

/-- **Admissible inputs with multipliers.** -/
def Inp (N : Finset ℤ) (q : ℤ → ℝ) (J : ℤ → Finset κ) (a : ℤ → κ → ℝ) (X : ℝ)
    (F : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ {ψ : ℝ → ℂ} (h : Mult ψ),
    Adm N q J (fun n k => Cl (a n k) (q n)) X (fun n k => mulL h (F n k)) ∧
      DepE N J (fun n k => Cl (a n k) (q n)) X fun n k => mulL h (F n k)

theorem adm_le {N : Finset ℤ} {q : ℤ → ℝ} {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {X X' : ℝ}
    (h0 : 0 ≤ X) (h : X ≤ X') {F : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (hF : Adm N q J S X F) :
    Adm N q J S X' F := by
  intro C B hB0 hB A hA Ω hΩ
  have h1 := hF C B hB0 hB hA hΩ
  have h2 : 50 * A ^ 2 * B * X ^ 2 ≤ 50 * A ^ 2 * B * X' ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) (by positivity)
  exact ⟨h1.1.trans h2, h1.2.trans h2⟩

theorem dep_le {N : Finset ℤ} {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {X X' : ℝ}
    (h0 : 0 ≤ X) (h : X ≤ X') {F : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (hF : DepE N J S X F) :
    DepE N J S X' F := fun n hn => (hF n hn).trans (pow_le_pow_left₀ h0 h 2)

/-- Class (1): a fixed input. -/
theorem inp_fixed {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) (J : ℤ → Finset κ)
    {a : ℤ → κ → ℝ} (hd : ∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n)))
    (F : Lp ℂ 2 (volume : Measure ℝ)) : Inp N q J a ‖F‖ fun _ _ => F := by
  intro ψ h
  exact ⟨adm_le (norm_nonneg _) (mulL_norm h F) (adm_fixed hq J _ (mulL h F)),
    dep_le (norm_nonneg _) (mulL_norm h F) (dep_fixed J (fun _ _ => measurableSet_Ioo) hd (mulL h F))⟩

/-- Class (3): an energy sequence. -/
theorem inp_energy {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {J : ℤ → Finset κ}
    (a : ℤ → κ → ℝ) {Z : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X : ℝ}
    (hZ : ∑ n ∈ N, ∑ k ∈ J n, ‖Z n k‖ ^ 2 ≤ X ^ 2) : Inp N q J a X Z := by
  intro ψ h
  have h1 : ∑ n ∈ N, ∑ k ∈ J n, ‖mulL h (Z n k)‖ ^ 2 ≤ X ^ 2 :=
    (sum_le_sum fun n _ => sum_le_sum fun k _ =>
      pow_le_pow_left₀ (norm_nonneg _) (mulL_norm h (Z n k)) 2).trans hZ
  exact ⟨adm_energy hq _ h1, dep_energy _ h1⟩

/-- The compression conclusion is stable under multipliers. -/
theorem comp_mul {N : Finset ℤ} {J : ℤ → Finset κ} {S : ℤ → κ → Set ℝ} {X : ℝ}
    {Z : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (hZ : CompE N J S X Z) {ψ : ℝ → ℂ} (h : Mult ψ) :
    CompE N J S X fun n k => mulL h (Z n k) := by
  intro C T hloc hT
  refine hZ C (fun n ν k => (T n ν k).comp (mulL h)) (fun n ν k g g' hg => ?_) fun g => ?_
  · refine hloc n ν k _ _ ?_
    filter_upwards [mulL_ae h g, mulL_ae h g', hg] with y a1 a2 a3 hy
    refine Eq.trans a1 (Eq.trans ?_ a2.symm)
    rw [a3 hy]
  · exact (hT (mulL h g)).trans (pow_le_pow_left₀ (norm_nonneg _) (mulL_norm h g) 2)

/-- Class (2): sequences satisfying the conclusion of Lemma 3.4, such as projections. -/
theorem inp_comp {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {J : ℤ → Finset κ}
    {a : ℤ → κ → ℝ} (hd : ∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n)))
    {Z : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X : ℝ}
    (hZ : CompE N J (fun n k => Cl (a n k) (q n)) X Z) : Inp N q J a X Z := by
  intro ψ h
  exact ⟨adm_comp hq (comp_mul hZ h), dep_comp (fun _ _ => measurableSet_Ioo) hd (comp_mul hZ h)⟩

theorem inp_add {N : Finset ℤ} {q : ℤ → ℝ} (hq : ∀ n, 0 < q n) {J : ℤ → Finset κ}
    {a : ℤ → κ → ℝ} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} (hF : Inp N q J a X F) (hG : Inp N q J a Y G) :
    Inp N q J a (2 * (X + Y)) fun n k => F n k + G n k := by
  intro ψ h
  have e : (fun n k => mulL h (F n k + G n k)) = fun n k => mulL h (F n k) + mulL h (G n k) := by
    funext n k
    exact map_add _ _ _
  rw [e]
  exact ⟨Adm.add hq hX hY (hF h).1 (hG h).1, dep_add hX hY (hF h).2 (hG h).2⟩

/-! ### Moving multipliers to the inputs -/

/-- Forms only depend on the classes of the inputs. -/
theorem form_congr {a r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a r E W) {i j : Fin 4} (hij : i ≠ j)
    {f f' g g' : ℝ → ℂ} (mf : Measurable f) (mf' : Measurable f') (mg : Measurable g)
    (mg' : Measurable g') (hf : MemLp f 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ))
    (ef : f =ᵐ[volume] f') (eg : g =ᵐ[volume] g') :
    LocalForm.HI r W (two i j f g) = LocalForm.HI r W (two i j f' g') := by
  have hf' : MemLp f' 2 (volume : Measure ℝ) := (memLp_congr_ae ef).1 hf
  have hg' : MemLp g' 2 (volume : Measure ℝ) := (memLp_congr_ae eg).1 hg
  -- change one input at a time; the difference has norm zero on the interval
  have zero_left : ∀ {u v : ℝ → ℂ}, Measurable u → Measurable v → MemLp u 2 (volume : Measure ℝ) →
      MemLp v 2 (volume : Measure ℝ) → (En (Cl a r) u = 0 ∨ En (Cl a r) v = 0) → 0 < r →
      LocalForm.HI r W (two i j u v) = 0 := by
    intro u v mu mv hu hv h0 hr
    have h1 := abs_form hr hW hij mu mv hu hv
    have h2 : En (Cl a r) u * En (Cl a r) v = 0 := by
      rcases h0 with h0 | h0
      · rw [h0, zero_mul]
      · rw [h0, mul_zero]
    rw [h2, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  have en0 : ∀ {u v : ℝ → ℂ}, u =ᵐ[volume] v → En (Cl a r) (fun y => u y - v y) = 0 := by
    intro u v h
    unfold En
    have h1 : ∫ y in Cl a r, ‖u y - v y‖ ^ 2 = ∫ _y in Cl a r, (0 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae h] with y hy
      rw [hy, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [h1, integral_zero, Real.sqrt_zero]
  by_cases hr : 0 < r
  · have split : ∀ {u u' v v' : ℝ → ℂ}, Measurable u → Measurable u' → Measurable v → Measurable v' →
        MemLp u 2 (volume : Measure ℝ) → MemLp u' 2 (volume : Measure ℝ) →
        MemLp v 2 (volume : Measure ℝ) → MemLp v' 2 (volume : Measure ℝ) →
        LocalForm.HI r W (two i j u v) - LocalForm.HI r W (two i j u' v') =
          LocalForm.HI r W (two i j (fun y => u y - u' y) v) +
            LocalForm.HI r W (two i j u' fun y => v y - v' y) := by
      intro u u' v v' mu mu' mv mv' hu hu' hv hv'
      rw [form_prod hW hij mu mv hu hv, form_prod hW hij mu' mv' hu' hv',
        form_prod (f := fun y => u y - u' y) hW hij (mu.sub mu') mv (hu.sub hu') hv, form_prod (g := fun y => v y - v' y) hW hij mu' (mv.sub mv') hu'
          (hv.sub hv'), ← mul_sub, ← mul_add,
        ← integral_sub (form_int hW hij mu mv hu hv) (form_int hW hij mu' mv' hu' hv'),
        ← integral_add (form_int (f := fun y => u y - u' y) hW hij (mu.sub mu') mv (hu.sub hu') hv)
          (form_int (g := fun y => v y - v' y) hW hij mu' (mv.sub mv') hu' (hv.sub hv'))]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show W p.1 p.2 * (u _ * v _) - W p.1 p.2 * (u' _ * v' _) =
        W p.1 p.2 * ((u _ - u' _) * v _) + W p.1 p.2 * (u' _ * (v _ - v' _))
      ring
    have h1 := split mf mf' mg mg' hf hf' hg hg'
    rw [zero_left (u := fun y => f y - f' y) (mf.sub mf') mg (hf.sub hf') hg (Or.inl (en0 ef)) hr,
      zero_left (v := fun y => g y - g' y) mf' (mg.sub mg') hf' (hg.sub hg') (Or.inr (en0 eg)) hr, add_zero] at h1
    exact sub_eq_zero.1 h1
  · -- an empty interval
    have hempty : ∀ x t, W x t = 0 := by
      intro x t
      by_contra h0
      have h1 := hW.supp x t h0 0
      exact hr (by linarith [h1.1, h1.2])
    rw [form_two hij, form_two hij]
    simp only [hempty, zero_mul]

/-- **A separated factor of the kernel moves to the inputs.** -/
theorem form_mul {a r E : ℝ} {W : ℝ → ℝ → ℂ} (hW : Ker a r E W) {i j : Fin 4} (hij : i ≠ j)
    {ψ ψ' : ℝ → ℂ} (h : Mult ψ) (h' : Mult ψ') (F G : Lp ℂ 2 (volume : Measure ℝ)) :
    LocalForm.HI r (fun x t => W x t * (ψ (x + ((i : ℕ) : ℝ) * t) * ψ' (x + ((j : ℕ) : ℝ) * t)))
        (two i j (fun y => F y) fun y => G y) =
      LocalForm.HI r W (two i j (fun y => mulL h F y) fun y => mulL h' G y) := by
  have h1 : LocalForm.HI r (fun x t => W x t * (ψ (x + ((i : ℕ) : ℝ) * t) *
      ψ' (x + ((j : ℕ) : ℝ) * t))) (two i j (fun y => F y) fun y => G y) =
      LocalForm.HI r W (two i j (fun y => ψ y * F y) fun y => ψ' y * G y) := by
    rw [form_two hij, form_two hij]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
    show W x t * (ψ _ * ψ' _) * (F _ * G _) = W x t * (ψ _ * F _ * (ψ' _ * G _))
    ring
  rw [h1]
  exact form_congr hW hij (h.meas.mul (lp_meas F)) (lp_meas _) (h'.meas.mul (lp_meas G)) (lp_meas _)
    (mul_mem h F) (mul_mem h' G) ((mulL_ae h F).mono fun _ hy => hy.symm)
    ((mulL_ae h' G).mono fun _ hy => hy.symm)

/-! ### Series of kernels -/

/-- `w(x,t) V(x,t)` for a bounded measurable factor. -/
theorem SK.ker2 {a r c D : ℝ} {w : ℝ → ℝ → ℂ} (hw : SK a r c D w) (hr : 0 < r) (hc : 0 < c)
    {V : ℝ → ℝ → ℂ} (mV : Measurable fun p : ℝ × ℝ => V p.1 p.2) {E : ℝ} (hV : ∀ x t, ‖V x t‖ ≤ E) :
    Ker a r (D * E) fun x t => w x t * V x t where
  meas := (hw.smooth 0).continuous.measurable.mul mV
  bd := fun x t => by
    have hD := hw.D_nonneg
    have h1 := hw.bd [] (fun _ h => absurd h List.not_mem_nil) (by simp) (x, t)
    rw [List.length_nil, pow_zero, mul_one] at h1
    rw [norm_mul]
    exact mul_le_mul h1 (hV x t) (norm_nonneg _) hD
  supp := fun x t h j => by
    have h1 := hw.supp x t (left_ne_zero_of_mul h) j
    have := mul_pos hc hr
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **A form as a series.** -/
theorem form_hasSum {𝒮 : Type*} [Countable 𝒮] {a r c D : ℝ} {w : ℝ → ℝ → ℂ} (hw : SK a r c D w)
    (hr : 0 < r) (hc : 0 < c) {V : 𝒮 → ℝ → ℝ → ℂ} {U : ℝ → ℝ → ℂ} {b : 𝒮 → ℝ} {bU : ℝ}
    (mV : ∀ s, Measurable fun p : ℝ × ℝ => V s p.1 p.2) (mU : Measurable fun p : ℝ × ℝ => U p.1 p.2)
    (hV : ∀ s x t, ‖V s x t‖ ≤ b s) (hU : ∀ x t, ‖U x t‖ ≤ bU) (hb : Summable b)
    (h : ∀ x t, HasSum (fun s => V s x t) (U x t)) {i j : Fin 4} (hij : i ≠ j)
    (F G : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun s => LocalForm.HI r (fun x t => w x t * V s x t) (two i j (fun y => F y) fun y => G y))
      (LocalForm.HI r (fun x t => w x t * U x t) (two i j (fun y => F y) fun y => G y)) := by
  have m1 := lp_meas F
  have m2 := lp_meas G
  have l1 := Lp.memLp F
  have l2 := Lp.memLp G
  -- the integrands
  set g : ℝ × ℝ → ℂ := fun p => w p.1 p.2 *
    (F (p.1 + ((i : ℕ) : ℝ) * p.2) * G (p.1 + ((j : ℕ) : ℝ) * p.2)) with hg
  have one : Ker a r (D * 1) fun x t => w x t * (1 : ℂ) :=
    hw.ker2 hr hc (V := fun _ _ => 1) measurable_const fun _ _ => (norm_one).le
  have ig : Integrable g ((volume : Measure ℝ).prod volume) := by
    refine (form_int one hij m1 m2 l1 l2).congr (ae_of_all _ fun p => ?_)
    show w p.1 p.2 * 1 * (F _ * G _) = w p.1 p.2 * (F _ * G _)
    rw [mul_one]
  have iV := fun s => form_int (hw.ker2 hr hc (mV s) (hV s)) hij m1 m2 l1 l2
  have hnorm : ∀ s, ∫ p : ℝ × ℝ, ‖w p.1 p.2 * V s p.1 p.2 *
      (F (p.1 + ((i : ℕ) : ℝ) * p.2) * G (p.1 + ((j : ℕ) : ℝ) * p.2))‖
        ∂((volume : Measure ℝ).prod volume) ≤ b s * ∫ p, ‖g p‖ ∂((volume : Measure ℝ).prod volume) := by
    intro s
    rw [← integral_const_mul]
    refine integral_mono (iV s).norm (ig.norm.const_mul _) fun p => ?_
    show ‖w p.1 p.2 * V s p.1 p.2 * (F _ * G _)‖ ≤ b s * ‖w p.1 p.2 * (F _ * G _)‖
    have e : w p.1 p.2 * V s p.1 p.2 * (F (p.1 + ((i : ℕ) : ℝ) * p.2) *
        G (p.1 + ((j : ℕ) : ℝ) * p.2)) = V s p.1 p.2 * (w p.1 p.2 *
          (F (p.1 + ((i : ℕ) : ℝ) * p.2) * G (p.1 + ((j : ℕ) : ℝ) * p.2))) := by ring
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_right (hV s p.1 p.2) (norm_nonneg _)
  have hs := hasSum_integral_of_summable_integral_norm (μ := (volume : Measure ℝ).prod volume)
    (F := fun s (p : ℝ × ℝ) => w p.1 p.2 * V s p.1 p.2 *
      (F (p.1 + ((i : ℕ) : ℝ) * p.2) * G (p.1 + ((j : ℕ) : ℝ) * p.2))) iV
    (Summable.of_nonneg_of_le (fun s => integral_nonneg fun p => norm_nonneg _) hnorm
      (hb.mul_right _))
  have hval : ∀ p : ℝ × ℝ, ∑' s, w p.1 p.2 * V s p.1 p.2 *
      (F (p.1 + ((i : ℕ) : ℝ) * p.2) * G (p.1 + ((j : ℕ) : ℝ) * p.2)) =
      w p.1 p.2 * U p.1 p.2 * (F (p.1 + ((i : ℕ) : ℝ) * p.2) * G (p.1 + ((j : ℕ) : ℝ) * p.2)) :=
    fun p => (((h p.1 p.2).mul_left (w p.1 p.2)).mul_right _).tsum_eq
  rw [integral_congr_ae (ae_of_all _ hval)] at hs
  rw [form_prod (hw.ker2 hr hc mU hU) hij m1 m2 l1 l2]
  refine (hs.mul_left (((r ^ 2)⁻¹ : ℝ) : ℂ)).congr_fun fun s => ?_
  exact form_prod (hw.ker2 hr hc (mV s) (hV s)) hij m1 m2 l1 l2

/-! ### The replacement -/

/-- **Replacing a series of separated terms** by finitely many of them, with `Q` replaced by finite sums
of quadratic characters.  The index `s` runs over a countable set, `k` over a finite one. -/
theorem series_pred [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ (K₁ : ℕ) (C : ℝ) (p : ℕ), 0 ≤ C ∧
    ∀ {ι 𝒮 𝒦 : Type} [Fintype ι] [Countable 𝒮] (𝒜 : Finset 𝒮) (Ks : Finset 𝒦) (M : ℕ)
      {Q : 𝒮 → 𝒦 → Atom ι} {Hs : 𝒮 → 𝒦 → ℕ} {ψ ψ' : 𝒮 → 𝒦 → ℝ → ℂ} {b : 𝒮 → 𝒦 → ℂ},
      (∀ s k, Cx g (Hs s k) (Q s k)) → (∀ s k, Detect.LZ ≤ Hs s k) →
      (∀ s k t, ‖(Q s k).eval t‖ ≤ 1) → (∀ s k, Mult (ψ s k)) → (∀ s k, Mult (ψ' s k)) →
      Summable (fun s => ∑ k ∈ Ks, ‖b s k‖ * (1 + Real.log (Hs s k)) ^ p) →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      -- the finite sums, depending on the scale but not on the inputs
      ∃ (T : 𝒮 → 𝒦 → ℤ → Finset (ℝ × ℝ)) (z : 𝒮 → 𝒦 → ℤ → ℝ × ℝ → ℂ),
      (∀ s k, ∀ n ∈ N, (∀ P ∈ T s k n,
          (∃ β, Cramer.VH (hgtL K₁ (Hs s k) M M) β ∧ P.1 = Tiny.ev (ThQ (Q s k)) β) ∧
          (∃ β, Cramer.VH (hgtL K₁ (Hs s k) M M) β ∧ P.2 = Tiny.ev (ThL (Q s k)) β) ∧
            |P.1| * q n ^ 2 ≤ hgtL K₁ (Hs s k) M M) ∧
        ∑ P ∈ T s k n, ‖z s k n P‖ ≤ 4 * (hgtL K₁ (Hs s k) M M : ℝ)) ∧
      ∀ {i j : Fin 4}, i ≠ j → ∀ {U : ℝ → ℝ → ℂ} {bU : ℝ}, Measurable (fun P : ℝ × ℝ => U P.1 P.2) →
      (∀ x t, ‖U x t‖ ≤ bU) →
      (∀ x t, HasSum (fun s => ∑ k ∈ Ks, b s k * (ψ s k (x + ((i : ℕ) : ℝ) * t) *
        ψ' s k (x + ((j : ℕ) : ℝ) * t) * (Q s k).eval t)) (U x t)) →
      ∀ {J : ℤ → Finset κ} {a : ℤ → κ → ℝ},
      (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      (∀ n k, VonNeumann.Admissible (a n k) (q n) D (w n k)) →
      ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y →
      Inp N q J a X F → Inp N q J a Y G →
        ∑ n ∈ N, ∑ l ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * U x t)
            (two i j (fun y => F n l y) fun y => G n l y) -
          ∑ s ∈ 𝒜, ∑ k ∈ Ks, b s k * LocalForm.HI (q n)
            (fun x t => w n l x t * (ψ s k (x + ((i : ℕ) : ℝ) * t) * ψ' s k (x + ((j : ℕ) : ℝ) * t) *
              expS (T s k n) (z s k n) t)) (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
          C * D * ((1 / 2 : ℝ) ^ M * ∑ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ * (1 + Real.log (Hs s k) + M) ^ p +
            ∑' s : {s // s ∉ 𝒜}, ∑ k ∈ Ks, ‖b s.1 k‖ * (1 + Real.log (Hs s.1 k)) ^ p) * (X * Y) := by
  classical
  obtain ⟨K₁, C, p, hC, hat⟩ := atom_all_bands (κ := κ) hg hc hc2
  refine ⟨K₁, C, p, hC, ?_⟩
  intro ι 𝒮 𝒦 _ _ 𝒜 Ks M Q Hs ψ ψ' b hQ hLZ hQ1 hψ hψ' hsumm N q hq0 hq
  choose T z hTz _ hbd using fun s k => hat M (hQ s k) (hLZ s k) (hQ1 s k) (N := N) hq0 hq
  choose T₀ z₀ _ hT₀ hfull using fun s k => hat 0 (hQ s k) (hLZ s k) (hQ1 s k) (N := N) hq0 hq
  refine ⟨T, z, hTz, ?_⟩
  intro i j hij U bU mU hU hexp J a hdis D w hD hw hwA F G X Y hX hY hF hG
  have hXY : 0 ≤ X * Y := mul_nonneg hX hY
  have cQ : ∀ s k, Continuous (Q s k).eval := fun s k =>
    Weyl.eval_continuous (Q s k) ((hQ s k).gev.1 0).continuous (hQ s k).supp
  have hlog : ∀ s k, 0 ≤ Real.log (Hs s k) := fun s k => Real.log_natCast_nonneg _
  -- the forms with the multipliers moved to the inputs
  set A : 𝒮 → 𝒦 → ℤ → κ → ℂ := fun s k n l => LocalForm.HI (q n)
    (fun x t => w n l x t * (Q s k).eval t)
    (two i j (fun y => mulL (hψ s k) (F n l) y) fun y => mulL (hψ' s k) (G n l) y) with hA
  set B : 𝒮 → 𝒦 → ℤ → κ → ℂ := fun s k n l => LocalForm.HI (q n)
    (fun x t => w n l x t * expS (T s k n) (z s k n) t)
    (two i j (fun y => mulL (hψ s k) (F n l) y) fun y => mulL (hψ' s k) (G n l) y) with hB
  set E : 𝒮 → 𝒦 → ℤ → κ → ℂ := fun s k n l => LocalForm.HI (q n)
    (fun x t => w n l x t * ((Q s k).eval t - expS (T s k n) (z s k n) t))
    (two i j (fun y => mulL (hψ s k) (F n l) y) fun y => mulL (hψ' s k) (G n l) y) with hE
  have kQ : ∀ s k n l, Ker (a n l) (q n) (D * 1) fun x t => w n l x t * (Q s k).eval t :=
    fun s k n l => (hw n l).ker (hq0 n) hc (cQ s k).measurable zero_le_one fun t _ => hQ1 s k t
  have kT : ∀ s k n l, Ker (a n l) (q n) (D * ∑ P ∈ T s k n, ‖z s k n P‖)
      fun x t => w n l x t * expS (T s k n) (z s k n) t := fun s k n l =>
    (hw n l).ker (hq0 n) hc (expS_cont _ _).measurable (sum_nonneg fun _ _ => norm_nonneg _)
      fun t _ => expS_le _ _ t
  have hAB : ∀ s k n l, A s k n l = B s k n l + E s k n l := by
    intro s k n l
    have k3 : Ker (a n l) (q n) (D * (1 + ∑ P ∈ T s k n, ‖z s k n P‖))
        fun x t => w n l x t * ((Q s k).eval t - expS (T s k n) (z s k n) t) :=
      (hw n l).ker (hq0 n) hc ((cQ s k).sub (expS_cont _ _)).measurable
        (add_nonneg zero_le_one (sum_nonneg fun _ _ => norm_nonneg _)) fun t _ =>
          (norm_sub_le _ _).trans (add_le_add (hQ1 s k t) (expS_le _ _ t))
    have h1 := form_add (kT s k n l) k3 hij (lp_meas (mulL (hψ s k) (F n l)))
      (lp_meas (mulL (hψ' s k) (G n l))) (Lp.memLp _) (Lp.memLp _)
    refine Eq.trans ?_ h1
    show LocalForm.HI (q n) (fun x t => w n l x t * (Q s k).eval t) _ = _
    congr 1
    funext x t
    ring
  -- the bounds of Lemma 5.1, in absolute scale-sum norm
  have bE : ∀ s k, ∑ n ∈ N, ∑ l ∈ J n, q n * ‖E s k n l‖ ≤
      C * D * ((1 / 2 : ℝ) ^ M * (1 + Real.log (Hs s k) + M) ^ p) * (X * Y) := fun s k =>
    hbd s k hdis hD hw hwA hij hX hY (hF (hψ s k)).1 (hG (hψ' s k)).1 (hF (hψ s k)).2 (hG (hψ' s k)).2
  have bA : ∀ s k, ∑ n ∈ N, ∑ l ∈ J n, q n * ‖A s k n l‖ ≤
      C * D * (1 + Real.log (Hs s k)) ^ p * (X * Y) := by
    intro s k
    have h1 := hfull s k hdis hD hw hwA hij hX hY (hF (hψ s k)).1 (hG (hψ' s k)).1 (hF (hψ s k)).2
      (hG (hψ' s k)).2
    have e : ∀ n l, (fun x t => w n l x t * ((Q s k).eval t - expS (T₀ s k n) (z₀ s k n) t)) =
        fun x t => w n l x t * (Q s k).eval t := by
      intro n l
      funext x t
      rw [hT₀ s k rfl n]
      unfold expS
      rw [sum_empty, sub_zero]
    simp only [e] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Nat.cast_zero, add_zero, pow_zero, one_mul]
  -- one interval: the series
  set β : 𝒮 → ℝ := fun s => ∑ k ∈ Ks, ‖b s k‖ with hβ
  have hone : ∀ s k, 1 ≤ (1 + Real.log (Hs s k)) ^ p := fun s k =>
    one_le_pow₀ (by linarith [hlog s k])
  have hβs : Summable β := by
    refine Summable.of_nonneg_of_le (fun s => sum_nonneg fun k _ => norm_nonneg _) (fun s => ?_) hsumm
    exact sum_le_sum fun k _ => le_mul_of_one_le_right (norm_nonneg _) (hone s k)
  have mV : ∀ s k, Measurable fun P : ℝ × ℝ => ψ s k (P.1 + ((i : ℕ) : ℝ) * P.2) *
      ψ' s k (P.1 + ((j : ℕ) : ℝ) * P.2) * (Q s k).eval P.2 := by
    intro s k
    have m0 : ∀ c' : ℝ, Measurable fun P : ℝ × ℝ => P.1 + c' * P.2 := fun c' =>
      measurable_fst.add (measurable_const.mul measurable_snd)
    exact (((hψ s k).meas.comp (m0 _)).mul ((hψ' s k).meas.comp (m0 _))).mul
      ((cQ s k).measurable.comp measurable_snd)
  have hV1 : ∀ s k x t, ‖ψ s k (x + ((i : ℕ) : ℝ) * t) * ψ' s k (x + ((j : ℕ) : ℝ) * t) *
      (Q s k).eval t‖ ≤ 1 := by
    intro s k x t
    rw [norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ ((hψ s k).le_one _) (norm_nonneg _) ((hψ' s k).le_one _))
      (norm_nonneg _) (hQ1 s k t)
  have hser : ∀ n l, HasSum (fun s => ∑ k ∈ Ks, b s k * A s k n l)
      (LocalForm.HI (q n) (fun x t => w n l x t * U x t)
        (two i j (fun y => F n l y) fun y => G n l y)) := by
    intro n l
    have h1 := form_hasSum (hw n l) (hq0 n) hc (V := fun s x t => ∑ k ∈ Ks, b s k *
      (ψ s k (x + ((i : ℕ) : ℝ) * t) * ψ' s k (x + ((j : ℕ) : ℝ) * t) * (Q s k).eval t)) (b := β)
      (fun s => Finset.measurable_fun_sum _ fun k _ => (mV s k).const_mul (b s k)) mU
      (fun s x t => (norm_sum_le _ _).trans (sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hV1 s k x t))) hU hβs hexp hij (F n l) (G n l)
    refine h1.congr_fun fun s => ?_
    -- one index `s`
    have k4 : ∀ k ∈ Ks, Ker (a n l) (q n) (D * 1) fun x t => w n l x t *
        (ψ s k (x + ((i : ℕ) : ℝ) * t) * ψ' s k (x + ((j : ℕ) : ℝ) * t) * (Q s k).eval t) :=
      fun k _ => (hw n l).ker2 (hq0 n) hc (mV s k) (hV1 s k)
    have e1 : (fun x t => w n l x t * ∑ k ∈ Ks, b s k * (ψ s k (x + ((i : ℕ) : ℝ) * t) *
        ψ' s k (x + ((j : ℕ) : ℝ) * t) * (Q s k).eval t)) = fun x t => ∑ k ∈ Ks, b s k *
          (w n l x t * (ψ s k (x + ((i : ℕ) : ℝ) * t) * ψ' s k (x + ((j : ℕ) : ℝ) * t) *
            (Q s k).eval t)) := by
      funext x t
      rw [mul_sum]
      exact sum_congr rfl fun k _ => mul_left_comm _ _ _
    show ∑ k ∈ Ks, b s k * A s k n l = LocalForm.HI (q n) (fun x t => w n l x t * ∑ k ∈ Ks, b s k *
      (ψ s k (x + ((i : ℕ) : ℝ) * t) * ψ' s k (x + ((j : ℕ) : ℝ) * t) * (Q s k).eval t)) _
    rw [e1, form_sum Ks (b s) k4 hij (lp_meas (F n l)) (lp_meas (G n l)) (Lp.memLp _) (Lp.memLp _)]
    refine sum_congr rfl fun k _ => congrArg (fun u => b s k * u) ?_
    refine Eq.trans (form_mul (kQ s k n l) hij (hψ s k) (hψ' s k) (F n l) (G n l)).symm ?_
    congr 1
    funext x t
    ring
  have hBf : ∀ s k n l, LocalForm.HI (q n) (fun x t => w n l x t * (ψ s k (x + ((i : ℕ) : ℝ) * t) *
      ψ' s k (x + ((j : ℕ) : ℝ) * t) * expS (T s k n) (z s k n) t))
      (two i j (fun y => F n l y) fun y => G n l y) = B s k n l := by
    intro s k n l
    refine Eq.trans ?_ (form_mul (kT s k n l) hij (hψ s k) (hψ' s k) (F n l) (G n l))
    congr 1
    funext x t
    ring
  -- a crude bound, for summability
  have hcrude : ∀ s k n l, ‖A s k n l‖ ≤ (q n)⁻¹ * (D * 1) * (‖F n l‖ * ‖G n l‖) := by
    intro s k n l
    have h1 := abs_form (hq0 n) (kQ s k n l) hij (lp_meas (mulL (hψ s k) (F n l)))
      (lp_meas (mulL (hψ' s k) (G n l))) (Lp.memLp _) (Lp.memLp _)
    have en : ∀ (u : Lp ℂ 2 (volume : Measure ℝ)), En (Cl (a n l) (q n)) (fun y => u y) ≤ ‖u‖ := by
      intro u
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [En_sq]
      exact loc_le u _
    refine h1.trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (inv_nonneg.2 (hq0 n).le) (mul_nonneg hD zero_le_one)))
    exact mul_le_mul ((en _).trans (mulL_norm _ _)) ((en _).trans (mulL_norm _ _)) (En_nonneg _ _)
      (norm_nonneg _)
  -- the terms outside `𝒜`
  set R : ℤ → κ → {s // s ∉ 𝒜} → ℝ := fun n l s => ∑ k ∈ Ks, ‖b s.1 k‖ * ‖A s.1 k n l‖ with hR
  have hRs : ∀ n l, Summable (R n l) := by
    intro n l
    refine Summable.of_nonneg_of_le (fun s => sum_nonneg fun k _ => by positivity) (fun s => ?_)
      ((hβs.subtype fun s => s ∉ 𝒜).mul_right ((q n)⁻¹ * (D * 1) * (‖F n l‖ * ‖G n l‖)))
    show ∑ k ∈ Ks, ‖b s.1 k‖ * ‖A s.1 k n l‖ ≤ (∑ k ∈ Ks, ‖b s.1 k‖) * _
    rw [sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcrude s.1 k n l) (norm_nonneg _)
  -- one interval
  have hpt : ∀ n ∈ N, ∀ l ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n l x t * U x t)
        (two i j (fun y => F n l y) fun y => G n l y) -
      ∑ s ∈ 𝒜, ∑ k ∈ Ks, b s k * LocalForm.HI (q n)
        (fun x t => w n l x t * (ψ s k (x + ((i : ℕ) : ℝ) * t) * ψ' s k (x + ((j : ℕ) : ℝ) * t) *
          expS (T s k n) (z s k n) t)) (two i j (fun y => F n l y) fun y => G n l y)‖ ≤
      (∑ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ * (q n * ‖E s k n l‖)) + q n * ∑' s, R n l s := by
    intro n _ l _
    have hqn := (hq0 n).le
    have h1 := (hser n l).tsum_eq
    have h2 := (hser n l).summable.sum_add_tsum_subtype_compl 𝒜
    have e1 : LocalForm.HI (q n) (fun x t => w n l x t * U x t)
          (two i j (fun y => F n l y) fun y => G n l y) -
        ∑ s ∈ 𝒜, ∑ k ∈ Ks, b s k * LocalForm.HI (q n)
          (fun x t => w n l x t * (ψ s k (x + ((i : ℕ) : ℝ) * t) * ψ' s k (x + ((j : ℕ) : ℝ) * t) *
            expS (T s k n) (z s k n) t)) (two i j (fun y => F n l y) fun y => G n l y) =
        (∑ s ∈ 𝒜, ∑ k ∈ Ks, b s k * E s k n l) +
          ∑' s : {s // s ∉ 𝒜}, ∑ k ∈ Ks, b s.1 k * A s.1 k n l := by
      rw [← h1, ← h2]
      have e2 : ∑ s ∈ 𝒜, ∑ k ∈ Ks, b s k * LocalForm.HI (q n)
          (fun x t => w n l x t * (ψ s k (x + ((i : ℕ) : ℝ) * t) * ψ' s k (x + ((j : ℕ) : ℝ) * t) *
            expS (T s k n) (z s k n) t)) (two i j (fun y => F n l y) fun y => G n l y) =
          ∑ s ∈ 𝒜, ∑ k ∈ Ks, b s k * B s k n l :=
        sum_congr rfl fun s _ => sum_congr rfl fun k _ => by rw [hBf]
      have e3 : ∑ s ∈ 𝒜, ∑ k ∈ Ks, b s k * A s k n l =
          (∑ s ∈ 𝒜, ∑ k ∈ Ks, b s k * B s k n l) + ∑ s ∈ 𝒜, ∑ k ∈ Ks, b s k * E s k n l := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [hAB, mul_add]
      rw [e2, e3]
      ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hqn).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hqn)
    · refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun s _ =>
        norm_sum_le _ _)) hqn).trans (le_of_eq ?_)
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [norm_mul, mul_left_comm]
    · refine tsum_of_norm_bounded (hRs n l).hasSum fun s => ?_
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact sum_congr rfl fun k _ => norm_mul _ _
  refine (sum_le_sum fun n hn => sum_le_sum fun l hl => hpt n hn l hl).trans ?_
  simp only [sum_add_distrib]
  -- the kept terms
  have f1 : ∑ n ∈ N, ∑ l ∈ J n, ∑ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ * (q n * ‖E s k n l‖) ≤
      C * D * ((1 / 2 : ℝ) ^ M * ∑ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ * (1 + Real.log (Hs s k) + M) ^ p) *
        (X * Y) := by
    have e1 : ∑ n ∈ N, ∑ l ∈ J n, ∑ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ * (q n * ‖E s k n l‖) =
        ∑ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ * ∑ n ∈ N, ∑ l ∈ J n, q n * ‖E s k n l‖ := by
      have e2 : ∀ n ∈ N, ∑ l ∈ J n, ∑ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ * (q n * ‖E s k n l‖) =
          ∑ s ∈ 𝒜, ∑ k ∈ Ks, ∑ l ∈ J n, ‖b s k‖ * (q n * ‖E s k n l‖) := by
        intro n _
        rw [sum_comm]
        exact sum_congr rfl fun s _ => sum_comm
      rw [sum_congr rfl e2, sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun n _ => (mul_sum _ _ _).symm
    rw [e1]
    refine (sum_le_sum fun s _ => sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (bE s k) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    ring
  -- the discarded terms
  have f2 : ∑ n ∈ N, ∑ l ∈ J n, q n * ∑' s, R n l s ≤
      C * D * (∑' s : {s // s ∉ 𝒜}, ∑ k ∈ Ks, ‖b s.1 k‖ * (1 + Real.log (Hs s.1 k)) ^ p) *
        (X * Y) := by
    have s1 : HasSum (fun s : {s // s ∉ 𝒜} => ∑ n ∈ N, ∑ l ∈ J n, q n * R n l s)
        (∑ n ∈ N, ∑ l ∈ J n, q n * ∑' s, R n l s) :=
      hasSum_sum fun n _ => hasSum_sum fun l _ => (hRs n l).hasSum.mul_left (q n)
    have s2 : Summable fun s : {s // s ∉ 𝒜} => ∑ k ∈ Ks, ‖b s.1 k‖ * (1 + Real.log (Hs s.1 k)) ^ p :=
      hsumm.subtype fun s => s ∉ 𝒜
    refine hasSum_le (fun s => ?_) s1 ((s2.hasSum.mul_left (C * D)).mul_right (X * Y))
    have e1 : ∑ n ∈ N, ∑ l ∈ J n, q n * R n l s =
        ∑ k ∈ Ks, ‖b s.1 k‖ * ∑ n ∈ N, ∑ l ∈ J n, q n * ‖A s.1 k n l‖ := by
      have e2 : ∀ n ∈ N, ∑ l ∈ J n, q n * R n l s =
          ∑ k ∈ Ks, ‖b s.1 k‖ * ∑ l ∈ J n, q n * ‖A s.1 k n l‖ := by
        intro n _
        have e3 : ∀ l ∈ J n, q n * R n l s = ∑ k ∈ Ks, ‖b s.1 k‖ * (q n * ‖A s.1 k n l‖) := by
          intro l _
          show q n * ∑ k ∈ Ks, ‖b s.1 k‖ * ‖A s.1 k n l‖ = _
          rw [mul_sum]
          exact sum_congr rfl fun k _ => mul_left_comm _ _ _
        rw [sum_congr rfl e3, sum_comm]
        exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
      rw [sum_congr rfl e2, sum_comm]
      exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    rw [e1]
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bA s.1 k) (norm_nonneg _)).trans
      (le_of_eq ?_)
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  refine (add_le_add f1 f2).trans (le_of_eq ?_)
  ring

end

end TrilinearHilbert.Manuscript.MeanZero

/-!
# Corollary 5.2 (pp. 31-32): a finite predictor list

The product of two low atoms, in the slots `i₁, i₂`, is expanded by Lemma 4.5 into terms
`c ψ_a(y_a) ψ_b(y_b) Q(t)`.  Shells `T = 2^N` with `N ≥ M` are discarded, and in the others `Q` is
replaced by finite sums of `e(λ t² + γ t)`.

* `pair_five` — the size of the separated factors, used to normalize them;
* `shell_sum` — sums over the terms, grouped by shells;
* `weighted_mass` — the coefficient mass against a power of the logarithm of the complexity;
* **`corollary_5_2`** — the finite list and the error, at most
  `2^{-M} E (1 + log(E + LZ) + M)^p D X Y` up to a constant, with `E = qp C₀ (log H)`.
-/

namespace TrilinearHilbert.Manuscript.MeanZero

open MeasureTheory Finset SquareFunction SchwartzMap Chart Quasi

noncomputable section

section Pair

variable {ι κ' : Type} [Fintype ι] [Fintype κ']

/-! ### The separated factors -/

theorem five_mul {a : Atom ι} {b : Atom κ'} {p : ι → ℤ} {p' : κ' → ℤ} (h1 : a.χ = wave p)
    (h2 : a.c = 1) (h3 : b.χ = wave p') (h4 : b.c = 1) (y : ℝ) :
    ‖(a.mul b).eval y‖ ≤ 5 ^ (Fintype.card ι + Fintype.card κ') := by
  have s1 : Supp a.χ 2 := by
    rw [h1]
    exact wave_supp p
  have s2 : Supp b.χ 2 := by
    rw [h3]
    exact wave_supp p'
  rw [← eval_mul a b s1 s2 y, norm_mul, pow_add]
  exact mul_le_mul (eval_le_five h1 h2 y) (eval_le_five h3 h4 y) (norm_nonneg _) (by positivity)

/-- The normalizing factor. -/
def nf (ι κ' : Type) [Fintype ι] [Fintype κ'] : ℝ := ((5 : ℝ) ^ (Fintype.card ι + Fintype.card κ'))⁻¹

theorem nf_pos : 0 < nf ι κ' := by
  unfold nf
  positivity

theorem nf_le_one : nf ι κ' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem nf_cube : (125 : ℝ) ^ Fintype.card ι * 125 ^ Fintype.card κ' * (nf ι κ' * (nf ι κ' * nf ι κ')) = 1 := by
  have h5 : (5 : ℝ) ^ (Fintype.card ι + Fintype.card κ') ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : (125 : ℝ) ^ Fintype.card ι * 125 ^ Fintype.card κ' =
      5 ^ (Fintype.card ι + Fintype.card κ') * (5 ^ (Fintype.card ι + Fintype.card κ') *
        5 ^ (Fintype.card ι + Fintype.card κ')) := by
    rw [← pow_add, ← mul_pow, ← mul_pow]
    norm_num
  unfold nf
  rw [h1]
  set v := (5 : ℝ) ^ (Fintype.card ι + Fintype.card κ') with hv
  have h2 : v * v⁻¹ = 1 := mul_inv_cancel₀ h5
  calc v * (v * v) * (v⁻¹ * (v⁻¹ * v⁻¹)) = (v * v⁻¹) * ((v * v⁻¹) * (v * v⁻¹)) := by ring
    _ = 1 := by rw [h2, mul_one, mul_one]

/-- A normalized factor has size at most one. -/
theorem nf_eval {a : Atom (ι ⊕ κ')} (h : ∀ y, ‖a.eval y‖ ≤ 5 ^ (Fintype.card ι + Fintype.card κ'))
    (y : ℝ) : ‖(a.shrink (nf ι κ')).eval y‖ ≤ 1 := by
  have hp : (0 : ℝ) < 5 ^ (Fintype.card ι + Fintype.card κ') := by positivity
  rw [eval_shrink, norm_mul, Complex.norm_real, Real.norm_of_nonneg nf_pos.le]
  unfold nf
  rw [inv_mul_le_iff₀ hp, mul_one]
  exact h y

theorem pairA_five (φ : Atom ι) (φ' : Atom κ') (i i' a b : ℤ) (ki : ι → ℤ) (ki' : κ' → ℤ)
    (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ) (ν' : Fin (Fintype.card (T3 κ') + 1) → ℤ) (y : ℝ) :
    ‖(pairA φ φ' i i' a b ki ki' ν ν').eval y‖ ≤ 5 ^ (Fintype.card ι + Fintype.card κ') :=
  five_mul (a := atomA φ i a b ki fun j => ν (emb (inA j)))
    (b := atomA φ' i' a b ki' fun j => ν' (emb (inA j))) rfl rfl rfl rfl y

theorem pairB_five (φ : Atom ι) (φ' : Atom κ') (i i' a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (k' : (κ' → ℤ) × (κ' → ℤ)) (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ)
    (ν' : Fin (Fintype.card (T3 κ') + 1) → ℤ) (y : ℝ) :
    ‖(pairB φ φ' i i' a b k k' ν ν').eval y‖ ≤ 5 ^ (Fintype.card ι + Fintype.card κ') :=
  five_mul (a := atomB φ i a b k.1 k.2 fun j => ν (emb (inB j)))
    (b := atomB φ' i' a b k'.1 k'.2 fun j => ν' (emb (inB j))) rfl rfl rfl rfl y

theorem pairT_five (φ : Atom ι) (φ' : Atom κ') (i i' a b : ℤ)
    (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ) (ν' : Fin (Fintype.card (T3 κ') + 1) → ℤ) (y : ℝ) :
    ‖(pairT φ φ' i i' a b ν ν').eval y‖ ≤ 5 ^ (Fintype.card ι + Fintype.card κ') :=
  five_mul (a := atomT φ i a b fun j => ν (emb (inT j)))
    (b := atomT φ' i' a b fun j => ν' (emb (inT j))) rfl rfl rfl rfl y

/-- The algebra of the normalization. -/
theorem norm_alg (e v u a b c : ℂ) (h : v * (u * (u * u)) = 1) :
    e * v * (u * a * (u * b) * (u * c)) = e * (a * (b * c)) := by
  linear_combination (e * a * b * c) * h

/-- The Fourier indices of the terms of the expansion. -/
abbrev SI (ι κ' : Type) [Fintype ι] [Fintype κ'] : Type :=
  (Fin (Fintype.card (T3 ι) + 1) → ℤ) × (Fin (Fintype.card (T3 κ') + 1) → ℤ)

/-- The discrete choices of the terms of the expansion. -/
abbrev KI (ι κ' : Type) : Type := ((ι → ℤ) × (ι → ℤ)) × ((κ' → ℤ) × (κ' → ℤ))

/-! ### Shells -/

variable {d d' : ℕ}

/-- The larger of the two shell indices. -/
def shl (s : (Fin d → ℤ) × (Fin d' → ℤ)) : ℕ := max (shellIndex s.1) (shellIndex s.2)

/-- A shell as a finite set. -/
def Sh (d n : ℕ) : Finset (Fin d → ℤ) :=
  (univ : Finset (PhaseShell d n)).map (Function.Embedding.subtype _)

theorem mem_Sh {n : ℕ} {v : Fin d → ℤ} : v ∈ Sh d n ↔ shellIndex v = n := by
  unfold Sh
  rw [mem_map]
  constructor
  · rintro ⟨u, _, rfl⟩
    exact u.2
  · intro h
    exact ⟨⟨v, h⟩, mem_univ _, rfl⟩

theorem sum_Sh (n : ℕ) (f : (Fin d → ℤ) → ℝ) : ∑ v ∈ Sh d n, f v = ∑ v : PhaseShell d n, f v.1 := by
  unfold Sh
  rw [sum_map]
  rfl

/-- **Sums over the terms by shells.** -/
theorem shell_sum {w₁ : (Fin d → ℤ) → ℝ} {w₂ : (Fin d' → ℤ) → ℝ} (h₁ : ∀ v, 0 ≤ w₁ v)
    (h₂ : ∀ v, 0 ≤ w₂ v) {m₁ m₂ : ℕ → ℝ} (e₁ : ∀ n, ∑ v ∈ Sh d n, w₁ v ≤ m₁ n)
    (e₂ : ∀ n, ∑ v ∈ Sh d' n, w₂ v ≤ m₂ n) {D : ℝ}
    (hm : ∀ N : ℕ, ∑ m ∈ (range (N + 1) ×ˢ range (N + 1)).filter (fun m => max m.1 m.2 = N),
      m₁ m.1 * m₂ m.2 ≤ D / ((2 : ℝ) ^ N) ^ 100) {G : ℕ → ℝ} (hG : ∀ N, 0 ≤ G N)
    (𝒜 : Finset ((Fin d → ℤ) × (Fin d' → ℤ))) :
    ∑ s ∈ 𝒜, w₁ s.1 * w₂ s.2 * G (shl s) ≤
      ∑ N ∈ 𝒜.image shl, G N * (D / ((2 : ℝ) ^ N) ^ 100) := by
  classical
  have m1 : ∀ n, 0 ≤ m₁ n := fun n => (sum_nonneg fun v _ => h₁ v).trans (e₁ n)
  have m2 : ∀ n, 0 ≤ m₂ n := fun n => (sum_nonneg fun v _ => h₂ v).trans (e₂ n)
  rw [← sum_fiberwise_of_maps_to (g := shl) (fun s hs => mem_image_of_mem shl hs)
    (fun s => w₁ s.1 * w₂ s.2 * G (shl s))]
  refine sum_le_sum fun N _ => ?_
  have e : ∑ s ∈ 𝒜.filter (fun s => shl s = N), w₁ s.1 * w₂ s.2 * G (shl s) =
      G N * ∑ s ∈ 𝒜.filter (fun s => shl s = N), w₁ s.1 * w₂ s.2 := by
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [(mem_filter.1 hs).2, mul_comm]
  rw [e]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hm N)) (hG N)
  -- one value of the maximum
  set idx : (Fin d → ℤ) × (Fin d' → ℤ) → ℕ × ℕ := fun s =>
    (shellIndex s.1, shellIndex s.2) with hidx
  have hmap : ∀ s ∈ 𝒜.filter (fun s => shl s = N), idx s ∈
      (range (N + 1) ×ˢ range (N + 1)).filter fun m => max m.1 m.2 = N := by
    intro s hs
    have h3 : max (shellIndex s.1) (shellIndex s.2) = N := (mem_filter.1 hs).2
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, h3⟩
    · show shellIndex s.1 < N + 1
      omega
    · show shellIndex s.2 < N + 1
      omega
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun m _ => ?_
  have hsub : (𝒜.filter fun s => shl s = N).filter (fun s => idx s = m) ⊆ Sh d m.1 ×ˢ Sh d' m.2 := by
    intro s hs
    have h3 : idx s = m := (mem_filter.1 hs).2
    rw [← h3]
    exact mem_product.2 ⟨mem_Sh.2 rfl, mem_Sh.2 rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => mul_nonneg (h₁ _) (h₂ _)).trans ?_
  rw [sum_product' (Sh d m.1) (Sh d' m.2) fun x y => w₁ x * w₂ y, ← sum_mul_sum]
  exact mul_le_mul (e₁ m.1) (e₂ m.2) (sum_nonneg fun v _ => h₂ v) (m1 m.1)

end Pair

/-! ### The mass against powers of the logarithm -/

/-- **Weighted mass**: the shells from `N₀` on. -/
theorem weighted_mass (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {D S : ℝ} (N₀ : ℕ) (B : Finset ℕ), 0 ≤ D → 1 ≤ S →
    (∀ N ∈ B, N₀ ≤ N) →
      ∑ N ∈ B, (S + 2 * N) ^ p * (D / ((2 : ℝ) ^ N) ^ 100) ≤ C * D * S ^ p * (1 / 2) ^ N₀ := by
  obtain ⟨C, hC, h⟩ := geom_poly p
  refine ⟨2 ^ p * C, by positivity, fun {D S} N₀ B hD hS hB => ?_⟩
  have hpt : ∀ N ∈ B, (S + 2 * N) ^ p * (D / ((2 : ℝ) ^ N) ^ 100) ≤
      2 ^ p * D * (1 / 2) ^ N₀ * ((1 / 2 : ℝ) ^ N * (S + N) ^ p) := by
    intro N hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (S + 2 * N) ^ p ≤ 2 ^ p * (S + N) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) p
    have h2 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have h3 : D / ((2 : ℝ) ^ N) ^ 100 ≤ D * ((1 / 2) ^ N₀ * (1 / 2) ^ N) := by
      have h4 : ((2 : ℝ) ^ N) ^ 2 ≤ (2 ^ N) ^ 100 := pow_le_pow_right₀ h2 (by norm_num)
      have h5 : (1 / 2 : ℝ) ^ N ≤ (1 / 2) ^ N₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (hB N hN)
      have h6 : (((2 : ℝ) ^ N) ^ 100)⁻¹ ≤ (1 / 2) ^ N * (1 / 2) ^ N := by
        refine (inv_anti₀ (by positivity) h4).trans (le_of_eq ?_)
        rw [one_div, inv_pow, sq, mul_inv]
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (h6.trans ?_) hD
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    calc (S + 2 * N) ^ p * (D / ((2 : ℝ) ^ N) ^ 100) ≤
          2 ^ p * (S + N) ^ p * (D * ((1 / 2) ^ N₀ * (1 / 2) ^ N)) :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum]
  have hsub : ∑ N ∈ B, (1 / 2 : ℝ) ^ N * (S + N) ^ p ≤
      ∑ N ∈ range (B.sup id + 1), (1 / 2 : ℝ) ^ N * (S + N) ^ p := by
    refine sum_le_sum_of_subset_of_nonneg (fun N hN => mem_range.2 ?_) fun N _ _ => by positivity
    exact Nat.lt_succ_of_le (le_sup (f := id) hN)
  refine (mul_le_mul_of_nonneg_left (hsub.trans (h S _ hS)) (by positivity)).trans (le_of_eq ?_)
  ring

/-! ### The corollary -/

variable {κ : Type*}

theorem fin_gap (i j : Fin 4) : |((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)| ≤ 3 := by
  have h1 := i.isLt
  have h2 := j.isLt
  rw [abs_le]
  constructor <;> omega

/-! ### The number of terms -/

/-- A bound for the number of terms with shell index below `M`; `n` is the total dimension. -/
def LN (M H n : ℕ) : ℕ := (2 ^ (M + 1) + 1) ^ (3 * n + 2) * (2 * H + 11) ^ (2 * n)

theorem shell_box {n M : ℕ} {v : Fin n → ℤ} (h : shellIndex v < M) :
    v ∈ Fintype.piFinset fun _ : Fin n => Icc (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ) := by
  refine Fintype.mem_piFinset.2 fun j => ?_
  have h1 := coordinate_bound (⟨v, rfl⟩ : PhaseShell n (shellIndex v)) j
  have h2 : 2 ^ (shellIndex v + 1) ≤ 2 ^ M := Nat.pow_le_pow_right two_pos h
  have h3 : (v j).natAbs < 2 ^ M := lt_of_lt_of_le h1 h2
  rw [mem_Icc]
  constructor <;> omega

theorem box_num (n M : ℕ) :
    (Fintype.piFinset fun _ : Fin n => Icc (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ)).card =
      (2 ^ (M + 1) + 1) ^ n := by
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  rw [pow_succ]
  omega

theorem cube_num (ι : Type) [Fintype ι] (H : ℕ) : (cube ι H).card = (2 * H + 11) ^ Fintype.card ι := by
  classical
  unfold cube
  rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]
  congr 1
  omega

theorem term_num {ι κ' : Type} [Fintype ι] [Fintype κ'] {H M : ℕ} {𝒜 : Finset (SI ι κ')}
    (h : ∀ s ∈ 𝒜, shl s < M) :
    (𝒜 ×ˢ ((cube ι H ×ˢ cube ι H) ×ˢ (cube κ' H ×ˢ cube κ' H))).card ≤
      LN M H (Fintype.card ι + Fintype.card κ') := by
  have h1 : 𝒜 ⊆ (Fintype.piFinset fun _ : Fin (Fintype.card (T3 ι) + 1) =>
      Icc (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ)) ×ˢ
        Fintype.piFinset fun _ : Fin (Fintype.card (T3 κ') + 1) =>
          Icc (-((2 ^ M : ℕ) : ℤ)) ((2 ^ M : ℕ) : ℤ) := fun s hs =>
    mem_product.2 ⟨shell_box ((le_max_left _ _).trans_lt (h s hs)),
      shell_box ((le_max_right _ _).trans_lt (h s hs))⟩
  have h2 := card_le_card h1
  rw [card_product, box_num, box_num, ← pow_add] at h2
  rw [card_product, card_product, card_product, card_product, cube_num, cube_num, ← pow_add, ← pow_add,
    ← pow_add]
  unfold LN
  have e1 : Fintype.card (T3 ι) + 1 + (Fintype.card (T3 κ') + 1) =
      3 * (Fintype.card ι + Fintype.card κ') + 2 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
    ring
  have e2 : Fintype.card ι + Fintype.card ι + (Fintype.card κ' + Fintype.card κ') =
      2 * (Fintype.card ι + Fintype.card κ') := by ring
  rw [e1] at h2
  rw [e2]
  exact Nat.mul_le_mul_right _ h2

/-- **Corollary 5.2 (a finite predictor list).**  Let `φ₁, φ₂` be atoms of complexity at most `H`, in the
slots `i₁, i₂`, and let `i ≠ j` be the two other slots (any two different slots are allowed).  For every
`M` there is a finite list `𝓛` of pairs of atoms `ψ_i, ψ_j` with sizes at most one and coefficients `b`,
and at each scale `n` finite sums `expS (T l n) (z l n)` of `e(λ t² + γ t)`, such that:

* the atoms have complexity at most `H₁ ≤ E 4^M + LZ`, where `E = qp C₀ (log H)`, and `∑ |b| ≤ C E`;
* `λ, γ` are evaluations of height at most `X = hgtL K₁ H₁ M M` of vectors which do not depend on the
  scale, `|λ| |I|² ≤ X`, and the coefficients at each scale have total mass at most `4 X`;
* for all admissible inputs, replacing `φ₁(y_{i₁}) φ₂(y_{i₂})` by the list costs at most
  `C D E (1 + log(E + LZ) + M)^p 2^{-M} X₁ Y₁` in the absolute length-weighted scale sum.

The list does not depend on the inputs nor on the intervals. -/
theorem corollary_5_2 [Fact ((0 : ℝ) < 16)] {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) : ∃ (C₀ K₁ : ℕ) (C : ℝ) (p : ℕ), 0 ≤ C ∧
    ∀ {ι κ' : Type} [Fintype ι] [Fintype κ'] {H : ℕ} (M : ℕ) {φ₁ : Atom ι} {φ₂ : Atom κ'},
      Cx g H φ₁ → Cx g H φ₂ → ∀ (i₁ i₂ : Fin 4) {i j : Fin 4}, i ≠ j →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∃ (𝓛 : Type) (_ : Fintype 𝓛) (H₁ : ℕ) (Ai Aj Q : 𝓛 → Atom (ι ⊕ κ')) (b : 𝓛 → ℂ)
        (T : 𝓛 → ℤ → Finset (ℝ × ℝ)) (z : 𝓛 → ℤ → ℝ × ℝ → ℂ),
      (H₁ : ℝ) ≤ qp C₀ (Real.log H) * 4 ^ M + Detect.LZ ∧
      ∑ l, ‖b l‖ ≤ C * qp C₀ (Real.log H) ∧
      Fintype.card 𝓛 ≤ LN M H (Fintype.card ι + Fintype.card κ') ∧
      (∀ l, Cx g H₁ (Ai l) ∧ Cx g H₁ (Aj l) ∧ (∀ y, ‖(Ai l).eval y‖ ≤ 1) ∧
        ∀ y, ‖(Aj l).eval y‖ ≤ 1) ∧
      (∀ l, ∀ n ∈ N, (∀ P ∈ T l n,
          (∃ β, Cramer.VH (hgtL K₁ H₁ M M) β ∧ P.1 = Tiny.ev (ThQ (Q l)) β) ∧
          (∃ β, Cramer.VH (hgtL K₁ H₁ M M) β ∧ P.2 = Tiny.ev (ThL (Q l)) β) ∧
            |P.1| * q n ^ 2 ≤ hgtL K₁ H₁ M M) ∧
        ∑ P ∈ T l n, ‖z l n P‖ ≤ 4 * (hgtL K₁ H₁ M M : ℝ)) ∧
      ∀ {J : ℤ → Finset κ} {a : ℤ → κ → ℝ},
      (∀ n k l, k ≠ l → Disjoint (Cl (a n k) (q n)) (Cl (a n l) (q n))) →
      ∀ {D : ℝ} {w : ℤ → κ → ℝ → ℝ → ℂ}, 0 ≤ D → (∀ n k, SK (a n k) (q n) c D (w n k)) →
      (∀ n k, VonNeumann.Admissible (a n k) (q n) D (w n k)) →
      ∀ {F G : ℤ → κ → Lp ℂ 2 (volume : Measure ℝ)} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y →
      Inp N q J a X F → Inp N q J a Y G →
        ∑ n ∈ N, ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (fun x t => w n k x t *
              (φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)))
            (two i j (fun y => F n k y) fun y => G n k y) -
          ∑ l, b l * LocalForm.HI (q n) (fun x t => w n k x t *
              ((Ai l).eval (x + ((i : ℕ) : ℝ) * t) * (Aj l).eval (x + ((j : ℕ) : ℝ) * t) *
                expS (T l n) (z l n) t)) (two i j (fun y => F n k y) fun y => G n k y)‖ ≤
          C * D * (qp C₀ (Real.log H) *
            (1 + Real.log (qp C₀ (Real.log H) + Detect.LZ) + M) ^ p * (1 / 2) ^ M) * (X * Y) := by
  classical
  obtain ⟨C₀, h45⟩ := lemma_4_5 hg
  obtain ⟨K₁, C, p, hC, hser⟩ := series_pred (κ := κ) hg hc hc2
  obtain ⟨C₇, c70, hw7⟩ := weighted_mass p
  obtain ⟨C₈, c80, hw8⟩ := weighted_mass 0
  refine ⟨C₀, K₁, 2 * C * C₇ + C₈, p, by positivity, ?_⟩
  intro ι κ' _ _ H M φ₁ φ₂ hφ₁ hφ₂ i₁ i₂ i j hij N q hq0 hq
  have hij' : ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) := fun e => hij (Fin.ext (by exact_mod_cast e))
  obtain ⟨c₁, c₂, hexp, hmass, hcx⟩ := h45 hφ₁ hφ₂ (i := ((i₁ : ℕ) : ℤ)) (i' := ((i₂ : ℕ) : ℤ))
    (a := ((i : ℕ) : ℤ)) (b := ((j : ℕ) : ℤ)) hij' (fin_gap i j) (fin_gap i i₁) (fin_gap j i₁)
    (fin_gap i i₂) (fin_gap j i₂)
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  set E := qp C₀ (Real.log H) with hE
  have hE1 : 1 ≤ E := one_le_qp C₀ hlogH
  have hLZ : (0 : ℝ) ≤ Detect.LZ := Nat.cast_nonneg _
  choose Hc hHc hcx' using hcx
  -- the index sets
  set Ks : Finset (KI ι κ') := (cube ι H ×ˢ cube ι H) ×ˢ (cube κ' H ×ˢ cube κ' H) with hKs
  have hl : ∀ s : SI ι κ', shellIndex s.1 ≤ shl s := fun s => le_max_left _ _
  have hr : ∀ s : SI ι κ', shellIndex s.2 ≤ shl s := fun s => le_max_right _ _
  set Hs : SI ι κ' → KI ι κ' → ℕ := fun s _ => Hc (shl s) (shellIndex s.1) (shellIndex s.2) (hl s) (hr s) +
    Detect.LZ with hHs
  set A : SI ι κ' → KI ι κ' → Atom (ι ⊕ κ') := fun s k => (pairA φ₁ φ₂ ((i₁ : ℕ) : ℤ) ((i₂ : ℕ) : ℤ)
    ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) k.1.1 k.2.1 s.1 s.2).shrink (nf ι κ') with hA
  set B : SI ι κ' → KI ι κ' → Atom (ι ⊕ κ') := fun s k => (pairB φ₁ φ₂ ((i₁ : ℕ) : ℤ) ((i₂ : ℕ) : ℤ)
    ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) k.1 k.2 s.1 s.2).shrink (nf ι κ') with hB
  set Q : SI ι κ' → KI ι κ' → Atom (ι ⊕ κ') := fun s _ => (pairT φ₁ φ₂ ((i₁ : ℕ) : ℤ) ((i₂ : ℕ) : ℤ)
    ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) s.1 s.2).shrink (nf ι κ') with hQ
  set b : SI ι κ' → KI ι κ' → ℂ := fun s k => φ₁.c * φ₂.c * (c₁ k.1 s.1 * c₂ k.2 s.2) *
    ((125 ^ Fintype.card ι * 125 ^ Fintype.card κ' : ℝ) : ℂ) with hb
  -- complexity and size
  have hcA : ∀ s k, Cx g (Hs s k) (A s k) ∧ Cx g (Hs s k) (B s k) ∧ Cx g (Hs s k) (Q s k) := by
    intro s k
    obtain ⟨x1, x2, x3⟩ := hcx' (shl s) (shellIndex s.1) (shellIndex s.2) (hl s) (hr s)
      ⟨s.1, rfl⟩ ⟨s.2, rfl⟩ k.1 k.2
    have hle := Nat.le_add_right (Hc (shl s) (shellIndex s.1) (shellIndex s.2) (hl s) (hr s))
      Detect.LZ
    exact ⟨(x1.mono hle).shrink nf_pos.le nf_le_one, (x2.mono hle).shrink nf_pos.le nf_le_one,
      (x3.mono hle).shrink nf_pos.le nf_le_one⟩
  have oA : ∀ s k y, ‖(A s k).eval y‖ ≤ 1 := fun s k => nf_eval (pairA_five _ _ _ _ _ _ _ _ _ _)
  have oB : ∀ s k y, ‖(B s k).eval y‖ ≤ 1 := fun s k => nf_eval (pairB_five _ _ _ _ _ _ _ _ _ _)
  have oQ : ∀ s k y, ‖(Q s k).eval y‖ ≤ 1 := fun s k => nf_eval (pairT_five _ _ _ _ _ _ _ _)
  have mA : ∀ s k, Mult (A s k).eval := fun s k => ⟨Detect.cx_measurable (hcA s k).1, oA s k⟩
  have mB : ∀ s k, Mult (B s k).eval := fun s k => ⟨Detect.cx_measurable (hcA s k).2.1, oB s k⟩
  have hLZs : ∀ s k, Detect.LZ ≤ Hs s k := fun s k => Nat.le_add_left _ _
  have hHsb : ∀ s k, (Hs s k : ℝ) ≤ E * (2 ^ shl s) ^ 2 + Detect.LZ := by
    intro s k
    show ((Hc (shl s) (shellIndex s.1) (shellIndex s.2) (hl s) (hr s) + Detect.LZ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    exact add_le_add (hHc _ _ _ _ _) le_rfl
  set S₀ := 1 + Real.log (E + Detect.LZ) with hS₀
  have hEL : 1 ≤ E + Detect.LZ := by linarith
  have hS1 : 1 ≤ S₀ := by linarith [Real.log_nonneg hEL]
  have hS00 : 0 ≤ S₀ := by linarith
  have hlogHs : ∀ s k, 1 + Real.log (Hs s k) ≤ S₀ + 2 * shl s := by
    intro s k
    have h1 : (1 : ℝ) ≤ (2 ^ shl s) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have h2 : (Hs s k : ℝ) ≤ (E + Detect.LZ) * (2 ^ shl s) ^ 2 := by
      refine (hHsb s k).trans ?_
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hLZ h1)
    have h3 : 0 < (Hs s k : ℝ) := by
      have h4 := (hcA s k).1.base
      exact_mod_cast (by omega : 0 < Hs s k)
    have h5 := Real.log_le_log h3 h2
    have h6 : Real.log ((E + Detect.LZ) * (2 ^ shl s) ^ 2) =
        Real.log (E + Detect.LZ) + 2 * (shl s * Real.log 2) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [h6] at h5
    have h7 : (shl s : ℝ) * Real.log 2 ≤ shl s * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)
    linarith
  -- the coefficient mass
  set w₁ : (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℝ := fun v =>
    ∑ k ∈ cube ι H ×ˢ cube ι H, ‖c₁ k v‖ * 125 ^ Fintype.card ι with hw₁
  set w₂ : (Fin (Fintype.card (T3 κ') + 1) → ℤ) → ℝ := fun v =>
    ∑ k ∈ cube κ' H ×ˢ cube κ' H, ‖c₂ k v‖ * 125 ^ Fintype.card κ' with hw₂
  have w10 : ∀ v, 0 ≤ w₁ v := fun v => sum_nonneg fun _ _ => by positivity
  have w20 : ∀ v, 0 ≤ w₂ v := fun v => sum_nonneg fun _ _ => by positivity
  have hbm : ∀ s : SI ι κ', ∑ k ∈ Ks, ‖b s k‖ = w₁ s.1 * w₂ s.2 := by
    intro s
    have e1 : ∀ k : KI ι κ', ‖b s k‖ = ‖c₁ k.1 s.1‖ * 125 ^ Fintype.card ι *
        (‖c₂ k.2 s.2‖ * 125 ^ Fintype.card κ') := by
      intro k
      show ‖φ₁.c * φ₂.c * (c₁ k.1 s.1 * c₂ k.2 s.2) * _‖ = _
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hφ₁.unit, hφ₂.unit, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      ring
    rw [sum_congr rfl fun k _ => e1 k, hKs,
      sum_product' (cube ι H ×ˢ cube ι H) (cube κ' H ×ˢ cube κ' H) fun x y =>
        ‖c₁ x s.1‖ * 125 ^ Fintype.card ι * (‖c₂ y s.2‖ * 125 ^ Fintype.card κ'), ← sum_mul_sum]
  have msh1 : ∀ n, ∑ v ∈ Sh _ n, w₁ v ≤ shellMass H c₁ n := by
    intro n
    rw [sum_Sh]
    show ∑ v : PhaseShell _ n, ∑ k ∈ cube ι H ×ˢ cube ι H, ‖c₁ k v.1‖ * 125 ^ Fintype.card ι ≤ _
    rw [sum_comm]
    exact le_rfl
  have msh2 : ∀ n, ∑ v ∈ Sh _ n, w₂ v ≤ shellMass H c₂ n := by
    intro n
    rw [sum_Sh]
    show ∑ v : PhaseShell _ n, ∑ k ∈ cube κ' H ×ˢ cube κ' H, ‖c₂ k v.1‖ * 125 ^ Fintype.card κ' ≤ _
    rw [sum_comm]
    exact le_rfl
  have hsh : ∀ {G : ℕ → ℝ}, (∀ N, 0 ≤ G N) → ∀ 𝒜 : Finset (SI ι κ'),
      ∑ s ∈ 𝒜, w₁ s.1 * w₂ s.2 * G (shl s) ≤ ∑ N ∈ 𝒜.image shl, G N * (E / ((2 : ℝ) ^ N) ^ 100) :=
    fun hG 𝒜 => shell_sum w10 w20 msh1 msh2 hmass hG 𝒜
  -- weights with a shift `M'`
  have hwt : ∀ (M' : ℕ) (𝒜 : Finset (SI ι κ')) (N₀ : ℕ), (∀ s ∈ 𝒜, N₀ ≤ shl s) →
      ∑ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ * (1 + Real.log (Hs s k) + M') ^ p ≤
        C₇ * E * (S₀ + M') ^ p * (1 / 2) ^ N₀ := by
    intro M' 𝒜 N₀ h𝒜
    have hM' : (0 : ℝ) ≤ M' := Nat.cast_nonneg M'
    have h1 : ∀ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ * (1 + Real.log (Hs s k) + M') ^ p ≤
        w₁ s.1 * w₂ s.2 * (S₀ + M' + 2 * (shl s : ℝ)) ^ p := by
      intro s _
      rw [← hbm s, sum_mul]
      refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h2 := hlogHs s k
      have h3 : 0 ≤ Real.log (Hs s k) := Real.log_natCast_nonneg _
      exact pow_le_pow_left₀ (by linarith) (by linarith) p
    refine (sum_le_sum h1).trans ?_
    have h4 := hsh (G := fun N => (S₀ + M' + 2 * (N : ℝ)) ^ p) (fun N => by positivity) 𝒜
    refine h4.trans ?_
    refine hw7 N₀ _ (by linarith) (by linarith) fun N hN => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hN
    exact h𝒜 s hs
  -- the shells below `M`
  set 𝒜 : Finset (SI ι κ') := (range M ×ˢ range M).biUnion fun m => Sh _ m.1 ×ˢ Sh _ m.2 with h𝒜
  have mem𝒜 : ∀ s : SI ι κ', s ∈ 𝒜 ↔ shl s < M := by
    intro s
    rw [h𝒜, mem_biUnion]
    constructor
    · rintro ⟨m, hm, hs⟩
      obtain ⟨m1, m2⟩ := mem_product.1 hm
      obtain ⟨s1, s2⟩ := mem_product.1 hs
      rw [mem_range] at m1 m2
      rw [mem_Sh] at s1 s2
      show max (shellIndex s.1) (shellIndex s.2) < M
      rw [s1, s2]
      exact max_lt m1 m2
    · intro h
      exact ⟨(shellIndex s.1, shellIndex s.2),
        mem_product.2 ⟨mem_range.2 ((hl s).trans_lt h), mem_range.2 ((hr s).trans_lt h)⟩,
        mem_product.2 ⟨mem_Sh.2 rfl, mem_Sh.2 rfl⟩⟩
  have hterm0 : ∀ s : SI ι κ', 0 ≤ ∑ k ∈ Ks, ‖b s k‖ * (1 + Real.log (Hs s k)) ^ p := fun s =>
    sum_nonneg fun k _ => mul_nonneg (norm_nonneg _)
      (pow_nonneg (by linarith [Real.log_natCast_nonneg (Hs s k)]) _)
  have hwt0 : ∀ (𝒜' : Finset (SI ι κ')) (N₀ : ℕ), (∀ s ∈ 𝒜', N₀ ≤ shl s) →
      ∑ s ∈ 𝒜', ∑ k ∈ Ks, ‖b s k‖ * (1 + Real.log (Hs s k)) ^ p ≤
        C₇ * E * S₀ ^ p * (1 / 2) ^ N₀ := by
    intro 𝒜' N₀ h
    have h1 := hwt 0 𝒜' N₀ h
    simp only [Nat.cast_zero, add_zero] at h1
    exact h1
  have hsumm : Summable fun s : SI ι κ' => ∑ k ∈ Ks, ‖b s k‖ * (1 + Real.log (Hs s k)) ^ p :=
    summable_of_sum_le hterm0 fun 𝒜' => hwt0 𝒜' 0 fun s _ => Nat.zero_le _
  -- the series theorem
  obtain ⟨T, z, hT, hmain⟩ := hser 𝒜 Ks M (fun s k => (hcA s k).2.2) hLZs oQ mA mB hsumm (N := N)
    hq0 hq
  set H₁ : ℕ := (𝒜 ×ˢ Ks).sup (fun l => Hs l.1 l.2) with hH₁
  have hHle : ∀ l : {l // l ∈ 𝒜 ×ˢ Ks}, Hs l.1.1 l.1.2 ≤ H₁ := fun l =>
    le_sup (f := fun l : SI ι κ' × KI ι κ' => Hs l.1 l.2) l.2
  have hgle : ∀ {H' : ℕ}, 1 ≤ H' → H' ≤ H₁ → hgtL K₁ H' M M ≤ hgtL K₁ H₁ M M := by
    intro H' h0 h1
    refine Nat.ceil_le_ceil (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    have h2 : Real.log H' ≤ Real.log H₁ :=
      Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h1)
    have h3 : 0 ≤ Real.log H' := Real.log_natCast_nonneg H'
    have h4 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hlist : ∀ f : SI ι κ' → KI ι κ' → ℂ, ∑ s ∈ 𝒜, ∑ k ∈ Ks, f s k =
      ∑ l : {l // l ∈ 𝒜 ×ˢ Ks}, f l.1.1 l.1.2 := by
    intro f
    rw [sum_coe_sort (𝒜 ×ˢ Ks) fun l => f l.1 l.2]
    exact (sum_product' 𝒜 Ks f).symm
  have hlistR : ∀ f : SI ι κ' → KI ι κ' → ℝ, ∑ s ∈ 𝒜, ∑ k ∈ Ks, f s k =
      ∑ l : {l // l ∈ 𝒜 ×ˢ Ks}, f l.1.1 l.1.2 := by
    intro f
    rw [sum_coe_sort (𝒜 ×ˢ Ks) fun l => f l.1 l.2]
    exact (sum_product' 𝒜 Ks f).symm
  refine ⟨{l // l ∈ 𝒜 ×ˢ Ks}, inferInstance, H₁, fun l => A l.1.1 l.1.2, fun l => B l.1.1 l.1.2,
    fun l => Q l.1.1 l.1.2, fun l => b l.1.1 l.1.2, fun l => T l.1.1 l.1.2, fun l => z l.1.1 l.1.2,
    ?_, ?_, ?_, fun l => ?_, fun l n hn => ?_, ?_⟩
  · -- the complexity
    have h1 : ∀ l ∈ 𝒜 ×ˢ Ks, (Hs l.1 l.2 : ℝ) ≤ E * 4 ^ M + Detect.LZ := by
      intro l hl'
      have h2 := (mem𝒜 l.1).1 (mem_product.1 hl').1
      refine (hHsb l.1 l.2).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) le_rfl)
      have h3 : ((2 : ℝ) ^ shl l.1) ^ 2 = 4 ^ shl l.1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h3]
      exact pow_le_pow_right₀ (by norm_num) h2.le
    rcases (𝒜 ×ˢ Ks).eq_empty_or_nonempty with he | hne
    · rw [hH₁, he, sup_empty]
      show ((0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_zero]
      positivity
    · obtain ⟨l, hl1, hl2⟩ := exists_mem_eq_sup (𝒜 ×ˢ Ks) hne fun l => Hs l.1 l.2
      rw [hH₁, hl2]
      exact h1 l hl1
  · -- the coefficients
    rw [← hlistR fun s k => ‖b s k‖]
    have h1 : ∑ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ = ∑ s ∈ 𝒜, w₁ s.1 * w₂ s.2 * (fun _ : ℕ => (1 : ℝ)) (shl s) :=
      sum_congr rfl fun s _ => by
        show _ = w₁ s.1 * w₂ s.2 * 1
        rw [mul_one, hbm]
    rw [h1]
    refine (hsh (G := fun _ => 1) (fun _ => zero_le_one) 𝒜).trans ?_
    have h2 := hw8 (D := E) (S := 1) 0 (𝒜.image shl) (by linarith) le_rfl fun N _ => Nat.zero_le N
    simp only [pow_zero, one_mul, mul_one] at h2
    refine le_trans (le_of_eq (sum_congr rfl fun N _ => one_mul _)) (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (mul_nonneg zero_le_two hC) c70])
      (by linarith)
  · -- the number of terms
    rw [Fintype.card_coe, hKs]
    exact term_num fun s hs => (mem𝒜 s).1 hs
  · exact ⟨(hcA _ _).1.mono (hHle l), (hcA _ _).2.1.mono (hHle l), oA _ _, oB _ _⟩
  · obtain ⟨t1, t2⟩ := hT l.1.1 l.1.2 n hn
    have h1 : 1 ≤ Hs l.1.1 l.1.2 := by
      have := (hcA l.1.1 l.1.2).1.base
      omega
    have hle := hgle h1 (hHle l)
    have hle' : (hgtL K₁ (Hs l.1.1 l.1.2) M M : ℝ) ≤ hgtL K₁ H₁ M M := by exact_mod_cast hle
    refine ⟨fun P hP => ?_, t2.trans (by linarith)⟩
    obtain ⟨⟨β, b1, b2⟩, ⟨β', b1', b2'⟩, b3⟩ := t1 P hP
    exact ⟨⟨β, fun o => (b1 o).mono hle, b2⟩, ⟨β', fun o => (b1' o).mono hle, b2'⟩, b3.trans hle'⟩
  -- the error
  intro J a hdis D w hD hw hwA F G X Y hX hY hF hG
  have hXY : 0 ≤ X * Y := mul_nonneg hX hY
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, ∀ y, ‖φ₁.eval y‖ ≤ B₁ := ⟨_, fun y => hφ₁.eval_bound y⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : ℝ, ∀ y, ‖φ₂.eval y‖ ≤ B₂ := ⟨_, fun y => hφ₂.eval_bound y⟩
  have m0 : ∀ c' : ℝ, Measurable fun P : ℝ × ℝ => P.1 + c' * P.2 := fun c' =>
    measurable_fst.add (measurable_const.mul measurable_snd)
  have key := hmain hij (U := fun x t => φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) *
      φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)) (bU := B₁ * B₂)
    (((Detect.cx_measurable hφ₁).comp (m0 _)).mul ((Detect.cx_measurable hφ₂).comp (m0 _)))
    (fun x t => by
      rw [norm_mul]
      exact mul_le_mul (hB₁ _) (hB₂ _) (norm_nonneg _) ((norm_nonneg _).trans (hB₁ 0)))
    (fun x t => by
      have h1 := hexp x t
      simp only [Int.cast_natCast] at h1
      refine h1.congr_fun fun s => ?_
      rw [hKs, sum_product' (cube ι H ×ˢ cube ι H) (cube κ' H ×ˢ cube κ' H) fun k k' =>
        b s (k, k') * ((A s (k, k')).eval (x + ((i : ℕ) : ℝ) * t) *
          (B s (k, k')).eval (x + ((j : ℕ) : ℝ) * t) * (Q s (k, k')).eval t)]
      refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
      show φ₁.c * φ₂.c * (c₁ k s.1 * c₂ k' s.2) *
        ((125 ^ Fintype.card ι * 125 ^ Fintype.card κ' : ℝ) : ℂ) *
        ((Atom.shrink (nf ι κ') _).eval _ * (Atom.shrink (nf ι κ') _).eval _ *
          (Atom.shrink (nf ι κ') _).eval _) = _
      have h2 : ((125 ^ Fintype.card ι * 125 ^ Fintype.card κ' : ℝ) : ℂ) *
          ((nf ι κ' : ℂ) * ((nf ι κ' : ℂ) * (nf ι κ' : ℂ))) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, nf_cube,
          Complex.ofReal_one]
      rw [eval_shrink, eval_shrink, eval_shrink, norm_alg _ _ _ _ _ _ h2]
      unfold pairTerm
      simp only [Int.cast_natCast])
    hdis hD hw hwA hX hY hF hG
  -- the list as a sum over one finite type
  have hform : ∀ n k, ‖LocalForm.HI (q n) (fun x t => w n k x t *
        (φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)))
        (two i j (fun y => F n k y) fun y => G n k y) -
      ∑ l : {l // l ∈ 𝒜 ×ˢ Ks}, b l.1.1 l.1.2 * LocalForm.HI (q n) (fun x t => w n k x t *
        ((A l.1.1 l.1.2).eval (x + ((i : ℕ) : ℝ) * t) * (B l.1.1 l.1.2).eval (x + ((j : ℕ) : ℝ) * t) *
          expS (T l.1.1 l.1.2 n) (z l.1.1 l.1.2 n) t)) (two i j (fun y => F n k y) fun y => G n k y)‖ =
      ‖LocalForm.HI (q n) (fun x t => w n k x t *
        (φ₁.eval (x + ((i₁ : ℕ) : ℝ) * t) * φ₂.eval (x + ((i₂ : ℕ) : ℝ) * t)))
        (two i j (fun y => F n k y) fun y => G n k y) -
      ∑ s ∈ 𝒜, ∑ k' ∈ Ks, b s k' * LocalForm.HI (q n) (fun x t => w n k x t *
        ((A s k').eval (x + ((i : ℕ) : ℝ) * t) * (B s k').eval (x + ((j : ℕ) : ℝ) * t) *
          expS (T s k' n) (z s k' n) t)) (two i j (fun y => F n k y) fun y => G n k y)‖ := by
    intro n k
    rw [hlist fun s k' => b s k' * LocalForm.HI (q n) (fun x t => w n k x t *
      ((A s k').eval (x + ((i : ℕ) : ℝ) * t) * (B s k').eval (x + ((j : ℕ) : ℝ) * t) *
        expS (T s k' n) (z s k' n) t)) (two i j (fun y => F n k y) fun y => G n k y)]
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => sum_congr rfl fun k _ =>
    congrArg (fun u => q n * u) (hform n k))) (key.trans ?_)
  -- the two error terms
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hh : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
  have v1 : ∑ s ∈ 𝒜, ∑ k ∈ Ks, ‖b s k‖ * (1 + Real.log (Hs s k) + M) ^ p ≤ C₇ * E * (S₀ + M) ^ p := by
    have h1 := hwt M 𝒜 0 fun s _ => Nat.zero_le _
    rwa [pow_zero, mul_one] at h1
  have v2 : ∑' s : {s // s ∉ 𝒜}, ∑ k ∈ Ks, ‖b s.1 k‖ * (1 + Real.log (Hs s.1 k)) ^ p ≤
      C₇ * E * (S₀ + M) ^ p * (1 / 2) ^ M := by
    have h1 : Summable fun s : {s // s ∉ 𝒜} => ∑ k ∈ Ks, ‖b s.1 k‖ * (1 + Real.log (Hs s.1 k)) ^ p :=
      hsumm.subtype fun s => s ∉ 𝒜
    refine hasSum_le_of_sum_le h1.hasSum fun u => ?_
    have h2 : ∑ s ∈ u, ∑ k ∈ Ks, ‖b s.1 k‖ * (1 + Real.log (Hs s.1 k)) ^ p =
        ∑ s ∈ u.map (Function.Embedding.subtype _), ∑ k ∈ Ks, ‖b s k‖ * (1 + Real.log (Hs s k)) ^ p := by
      rw [sum_map]
      rfl
    rw [h2]
    refine (hwt0 _ M fun s hs => ?_).trans ?_
    · obtain ⟨s', _, rfl⟩ := mem_map.1 hs
      exact not_lt.1 fun h3 => s'.2 ((mem𝒜 _).2 h3)
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hh
      exact pow_le_pow_left₀ hS00 (by linarith) p
  have v3 := mul_le_mul_of_nonneg_left v1 hh
  have v4 : 0 ≤ C * D := mul_nonneg hC hD
  have v5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add v3 v2) v4) hXY
  refine v5.trans ?_
  have v6 : 0 ≤ C₈ * D * (E * (S₀ + M) ^ p * (1 / 2) ^ M) * (X * Y) := by positivity
  have v7 : (2 * C * C₇ + C₈) * D * (E * (S₀ + M) ^ p * (1 / 2) ^ M) * (X * Y) =
      C * D * ((1 / 2) ^ M * (C₇ * E * (S₀ + M) ^ p) + C₇ * E * (S₀ + M) ^ p * (1 / 2) ^ M) * (X * Y) +
        C₈ * D * (E * (S₀ + M) ^ p * (1 / 2) ^ M) * (X * Y) := by ring
  rw [v7]
  exact le_add_of_nonneg_right v6

end

end TrilinearHilbert.Manuscript.MeanZero
