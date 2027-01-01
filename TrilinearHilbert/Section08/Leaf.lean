/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.ModeOutputs
import TrilinearHilbert.Section08.PairBlocks
import TrilinearHilbert.Section08.SidePairs
import TrilinearHilbert.Section08.Sides

/-!
# Section 8: the estimate for one leaf, and the sum over the leaves

## Contents

1. The estimate of one leaf outside of one family of stopped cells
2. The estimate of one leaf, for the mode construction
3. The sum over the leaves of an attempt
4. The remaining uses of an attempt
5. The whole outputs of an attempt
6. The square budgets of the sides at their uses
7. Counts and choices for a leaf of an attempt
8. The visible uses of one leaf of an attempt
9. The invisible uses of one leaf of an attempt
10. The mode construction for one leaf of an attempt
11. The sum over the leaves of an attempt
12. The numerical conditions for the leaves of an attempt
13. One attempt
14. The small overhead of Section 10.3
-/

/-!
# The estimate of one leaf outside of one family of stopped cells

* `iv_grid`, **`cut_set`** — the exceptional set of Proposition 8.12 and all first-crossing cuts become one family of stopped cells;
* `mur_all`, `err_sum` — the additive errors of the core estimates, summed over all uses;
* `gsm_zero` — group sums of forms with a factor which vanishes on the actual cells;
* **`leaf_bound`** — for one leaf, with four basic roles or with one rolling role: the sum of `|I| min(η, |H_I|)` over the kept cells is bounded by
  the core terms, the terms with one side, the terms with at least three sides, **and the terms with exactly two sides**.  The last ones enter
  through the hypothesis `hpair`; they are the subject of Proposition 7.5.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Near (Ok2 s1 cel cel_iff dpt dpt_cel Kp Spl spl_add spl_mono gsm gsm_congr one4 one4_o one4_ne bx4 pb rst cost3 cell_total)
open scoped Classical ENNReal

noncomputable section

/-! ### One family of stopped cells -/

section Stop

variable {L : GridLattice} {Q : GridCell}

/-- A cell inside the root, as a grid cell of the root. -/
theorem iv_grid {I : GridCell} (hI : cellInterval L I ⊆ cellInterval L Q) :
    cS (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (cellLeft L I)) = cellInterval L I := by
  have h := Sec10.depth_le hI
  have h1 := Sec10.left_index L h
  have h2 := Sec10.scale_gs L h
  ext y
  show gi (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) y = gi (cellLeft L Q) (L.scale Q.1) (Sec10.dw Q I) (cellLeft L I) ↔ _
  rw [gi_iff (L.scale_pos Q.1), h2, ← h1]
  first | done | exact Iff.rfl

/-- **The common stopped cells.**  `E₀` is an exceptional set of measure at most `e |Q|`, and `𝒟` a family of cuts of total length at most
`e' |Q|`. -/
theorem cut_set {e e' : ℝ} (he0 : 0 ≤ e) (he0' : 0 ≤ e') (he : e + e' < 1) (S : Finset GridCell)
    (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) {E₀ : Set ℝ} (hE : (mur (cellLeft L Q) (L.scale Q.1)) E₀ ≤ ENNReal.ofReal (e * L.scale Q.1))
    (𝒟 : Finset GridCell) (hD : ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (e' * L.scale Q.1)) :
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ (e + e') * L.scale Q.1 ∧
      ∀ I ∈ S, (¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J) →
        ¬ (cellInterval L I ⊆ E₀ ∪ ⋃ D ∈ 𝒟, cellInterval L D) ∧ Kp L 𝒟 I := by
  have hr := (L.scale_pos Q.1).le
  have hm : (mur (cellLeft L Q) (L.scale Q.1)) (E₀ ∪ ⋃ D ∈ 𝒟, cellInterval L D) ≤ ENNReal.ofReal ((e + e') * L.scale Q.1) := by
    refine (measure_union_le _ _).trans ?_
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg he0 hr) (mul_nonneg he0' hr)]
    refine add_le_add hE (le_trans ?_ hD)
    refine (measure_biUnion_finset_le 𝒟 fun D => cellInterval L D).trans (sum_le_sum fun D _ => ?_)
    refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
    exact ShortBlock.cell_vol L D
  obtain ⟨St, h1, h2, h3⟩ := Sec7.stop_set (add_nonneg he0 he0') he S hSQ hm
  refine ⟨St, h1, h2, fun I hI hno => ?_⟩
  have h4 := h3 I hI hno
  rw [iv_grid (hSQ I hI)] at h4
  refine ⟨h4, ?_⟩
  rintro ⟨D, hD', hsub⟩
  exact h4 fun y hy => Or.inr (Set.mem_iUnion₂.2 ⟨D, hD', hsub hy⟩)

end Stop

/-! ### The additive errors -/

section Errors

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}

theorem mur_all (l : ℝ) {w : ℝ} (hw : 0 < w) : ((mur l w) Set.univ).toReal = w := by
  show (((volume : Measure ℝ).restrict (Ro l w)) Set.univ).toReal = w
  rw [Measure.restrict_apply_univ]
  show (volume (Set.Ico l (l + w))).toReal = w
  rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hw.le]

/-- **The additive errors of the core estimates** over all uses; `Mt` bounds the number of the uses on a path. -/
theorem err_sum {T : Finset GridCell} (hT : T ⊆ univ.biUnion (useC L Rt S Ac)) {Mt : ℕ}
    (hM : ∀ x ∈ Ro (cellLeft L Rt) (L.scale Rt.1), ∑ g, (S.filter fun s => Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)).card ≤ Mt) (Er : ℝ) :
    ∑ I ∈ T.image (gco L Rt), ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) I.1 I.2)).toReal *
      (((univ.filter fun g => Ac g I.1 I.2).card : ℝ) * Er + 0) ≤ |Er| * Mt * L.scale Rt.1 := by
  have hw := L.scale_pos Rt.1
  obtain ⟨X, hX⟩ : ∃ X : ℕ × ℤ → ℝ, X = fun q => ∑ g, if Ac g q.1 q.2 then gs (L.scale Rt.1) q.1 else 0 := ⟨_, rfl⟩
  have hX0 : ∀ q, 0 ≤ X q := fun q => by
    rw [hX]
    refine sum_nonneg fun g _ => ?_
    by_cases h : Ac g q.1 q.2
    · rw [if_pos h]
      exact (gs_pos hw _).le
    · rw [if_neg h]
  -- the cells as pairs
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Σ _ : ℕ, ℤ), J = S.sigma fun s => Finset.Ico (0 : ℤ) (2 ^ s) := ⟨_, rfl⟩
  have hsub : T.image (gco L Rt) ⊆ J.image fun x => (x.1, x.2) := by
    intro q hq
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hq
    obtain ⟨g, _, h1⟩ := mem_biUnion.1 (hT hI)
    obtain ⟨s, hs, c, hc, _, rfl⟩ := mem_useC.1 h1
    rw [gco_cel, hJ]
    exact mem_image.2 ⟨⟨s, c⟩, mem_sigma.2 ⟨hs, hc⟩, rfl⟩
  have hterm : ∀ q ∈ T.image (gco L Rt), ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) q.1 q.2)).toReal *
      (((univ.filter fun g => Ac g q.1 q.2).card : ℝ) * Er + 0) ≤ |Er| * X q := by
    intro q hq
    obtain ⟨⟨s, c⟩, hx, rfl⟩ := mem_image.1 (hsub hq)
    rw [hJ] at hx
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 (mem_sigma.1 hx).2
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h1
    have hc : c = (n : ℤ) := hn
    subst hc
    have hn2 : n < 2 ^ s := by
      have h3 : (n : ℤ) < 2 ^ s := h2
      exact_mod_cast h3
    have h3 : ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) s (n : ℤ))).toReal = gs (L.scale Rt.1) s :=
      MSrc.cell_real hw (lpt_root hw hn2) (gi_lpt hw s (n : ℤ))
    have h4 : X (s, (n : ℤ)) = gs (L.scale Rt.1) s * ((univ.filter fun g => Ac g s (n : ℤ)).card : ℝ) := by
      rw [hX]
      show ∑ g, (if Ac g s (n : ℤ) then gs (L.scale Rt.1) s else 0) = _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    show ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) s (n : ℤ))).toReal *
      (((univ.filter fun g => Ac g s (n : ℤ)).card : ℝ) * Er + 0) ≤ |Er| * X (s, (n : ℤ))
    rw [h3, h4, add_zero]
    have h5 : 0 ≤ gs (L.scale Rt.1) s * ((univ.filter fun g => Ac g s (n : ℤ)).card : ℝ) := mul_nonneg (gs_pos hw s).le (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_abs_self Er) h5)
    ring
  have hinj : ∀ x ∈ J, ∀ y ∈ J, ((x.1, x.2) : ℕ × ℤ) = (y.1, y.2) → x = y := by
    rintro ⟨s, c⟩ _ ⟨s', c'⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1' : s = s' := h1
    have h2' : c = c' := h2
    rw [h1', h2']
  have hall : ∑ q ∈ T.image (gco L Rt), X q ≤ Mt * L.scale Rt.1 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hX0 q).trans ?_
    rw [sum_image hinj, hJ, sum_sigma]
    refine le_trans (le_of_eq ?_) (use_len hw hM)
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c _ => congrFun hX (s, c)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hall (abs_nonneg Er)

/-- **Forms with a factor which vanishes on the actual cells** do not contribute. -/
theorem gsm_zero {c0 C0 : ℝ} (hc0 : 0 < c0) {wt : GridCell → ℝ → ℝ → ℂ} (hw : ∀ g, ∀ I ∈ useC L Rt S Ac g, AdmissibleKernel L I c0 C0 (wt I))
    {z : 𝒢 → GridCell → Fin 4 → ℝ → ℂ} (k : Fin 4) (h : ∀ g, ∀ I ∈ useC L Rt S Ac g, ∀ y ∈ cellInterval L I, z g I k y = 0) (I : GridCell) :
    gsm (useC L Rt S Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) (z g I)) I = 0 := by
  refine sum_eq_zero fun g _ => ?_
  by_cases hI : I ∈ useC L Rt S Ac g
  · rw [if_pos hI]
    exact form_zero hc0 (hw g I hI) _ k (h g I hI)
  · rw [if_neg hI]

end Errors

/-! ### One leaf -/

/-- The bound of the core term per unit length. -/
def b4 (p : Inp) (C C0 θ η Cp τ A Am Bβ : ℝ) (K Dd Mt : ℕ) : ℝ :=
  η ^ (θ * (1 - p0)) * ((hup (1 / 8192) p.J ×ˢ Fintype.piFinset fun _ : Fin 4 => tySet p.D).card *
    cQ p0 θ (128 * cK K (kD C0 K)) (cPl C p.dm p.H) Cp (bx A).toNat Dd) +
  |Er4 K (kD C0 K) p.U p.ε (p.Cf / 2 ^ p.n₀ + p.pr / 2) p.Cf τ Am Bβ (hup (1 / 8192) p.J).card p.D| * Mt

/-- The bound of a term with one side per unit length. -/
def b3 (p : Inp) (C C0 θ η Cp τ A Sb Am Bβ : ℝ) (A₃ Dd Mt : ℕ) : ℝ :=
  η ^ (θ * (1 - p0)) * ((hup (1 / 8192) p.J ×ˢ Fintype.piFinset fun _ : Fin 3 => tySet p.D).card *
    cQ p0 θ (256 * cE3 (A₃ + 1) A₃ (kD C0 (A₃ + 1 + (A₃ + 2)))) (cPl C p.dm p.H) Cp (bx A).toNat Dd) +
  |Er3 A₃ p.I₀ (kD C0 (A₃ + 1 + (A₃ + 2))) p.U p.ε (p.Cf / 2 ^ p.n₀ + p.pr / 2) p.Cf τ Sb Am Bβ (hup (1 / 8192) p.J).card p.D| * Mt

/-- **The estimate of one leaf.**  `ro` is the rolling role, if there is one: its whole output is a side.  `E₀` is the exceptional set of
`tops_ex`.  The terms with exactly two sides are taken as a hypothesis `hpair`, with their own cuts `𝒟p`. -/
theorem leaf_bound : ∃ C₁ C₂ Cres : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < Cres ∧ ∀ {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*}
    [Fintype 𝒢] [Nonempty (Fin d')] {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S)
    {𝔩 : Fin 4 → LiftIn d' (cellLeft L Rt) (L.scale Rt.1) 𝒢} {b : LBud} (_ : ∀ j, (𝔩 j).Ok H j b),
    Cres * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr →
    ∀ {fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)} (hfo : ∀ g, ∀ ρ : Fin 4 → Fin (𝔦.dg g) → ℝ,
      (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) → (fo g ρ).Ok { 𝔦.gau g with ρ := ρ } (p.Cf / 2 ^ p.n₀) (2 ^ p.n₀) p.Cf)
      {τ : ℝ} (hτ : 0 < τ) {E₀ : Set ℝ} {Dd K A₃ : ℕ} {Cp₀ Cp θ η A₁ A₂ A E m t e₀ e₁ mo : ℝ},
    -- the exceptional set of Proposition 8.12
    (∀ j, ∀ h ∈ hup (1 / 8192) p.J, ∀ t ∈ tySet p.D, ∀ e ∈ Icc (bx τ) (bx A),
      (𝔦.gd H fo τ).Top nB (ModeIn.gd_ok H hfo hτ).bkO (dEnd p nB) E₀ Cp₀ b.NT j h t e) →
    (mur (cellLeft L Rt) (L.scale Rt.1)) E₀ ≤ ENNReal.ofReal (e₀ * L.scale Rt.1) → Cp₀ ≤ Cp → 16 * (t * E) ≤ Cp →
    1 ≤ Cp → (b.NT : ℝ) ≤ tw (2 * Dd) → 0 < θ → θ ≤ 1 / 240 → 0 < η → 1 ≤ K → 0 ≤ b.Bβ → aMx p b A₁ A₂ ≤ A →
    (∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) → ∀ j,
      ‖RR (cS_meas (cellLeft L Rt) (L.scale Rt.1) s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) ((𝔩 j).Z g ((stdS p.K).ub (stdB p.K s)))‖ ^ 2 ≤
        A₁ * gs (L.scale Rt.1) s) →
    (∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) → ∀ j, ‖cu (H.mΨ j) s (gi (cellLeft L Rt) (L.scale Rt.1) s x)
      (sdM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) x
        ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s)))
          (𝔦.β j g (stdB p.K s) (gi (cellLeft L Rt) (L.scale Rt.1) ((stdS p.K).vb (stdB p.K s)) x))‖ ^ 2 ≤ A₂ * gs (L.scale Rt.1) s) →
    -- the outputs `V`, the sides `P`, and the rolling role `ro`
    ∀ {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ}, (∀ k g s, Ok2 (V k g s)) → (∀ k, PSide S (P k)) → ∀ ro : Option (Fin 4),
    (∀ k, ro ≠ some k → P k = 𝔦.sdP H (V k) k) →
    (∀ k, ro = some k → ∀ g s c, s ∈ S → 𝔦.Ac g s c → ∀ y, gi (cellLeft L Rt) (L.scale Rt.1) s y = c → P k g s y = V k g s y) →
    -- the square budgets and the sizes
    0 < E → (∀ k, ∑ g, ∑ s ∈ S, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1)) → 0 ≤ m → 4 * Real.sqrt m ≤ A →
    (∀ k g, ∀ I ∈ useC L Rt S 𝔦.Ac g, s1 L (V k g (dpt Rt I)) I ≤ ENNReal.ofReal mo) → mo ≤ m → t * E ≤ mo →
    (∀ k g, ∀ I ∈ useC L Rt S 𝔦.Ac g, s1 L (sdC L Rt (P k) g I) I ≤ ENNReal.ofReal m) →
    ∀ {Mt : ℕ}, (∀ x ∈ Ro (cellLeft L Rt) (L.scale Rt.1),
      ∑ g, (S.filter fun s => 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)).card ≤ Mt) →
    -- the kernels and the power
    ∀ {c0 C0 q : ℝ}, 0 < c0 → 1 ≤ C0 → 2 / 3 ≤ q → q ≤ 1 → ∀ {wt : GridCell → ℝ → ℝ → ℂ},
    (∀ g, ∀ I ∈ useC L Rt S 𝔦.Ac g, AdmissibleKernel L I c0 C0 (wt I)) →
    -- the terms with exactly two sides
    ∀ {𝒟p : Finset GridCell} {Ab Pw : ℝ≥0∞}, ∑ D ∈ 𝒟p, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (e₁ * L.scale Rt.1) →
    Spl L 𝒟p (univ.biUnion (useC L Rt S 𝔦.Ac)) q (fun I => ∑ b, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
      (bx4 (pb b) (fun k => sdC L Rt (P k) g I) fun k => V k g (dpt Rt I))) I) Ab Pw →
    0 < t → 0 ≤ e₀ → 0 ≤ e₁ → e₀ + (20 / t + e₁) < 1 → ∀ T ⊆ univ.biUnion (useC L Rt S 𝔦.Ac),
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Rt ∧ Rt.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (e₀ + (20 / t + e₁)) * L.scale Rt.1 ∧
      ∑ I ∈ T.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J), ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η)
        ‖gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => V k g (dpt Rt I)) I‖ₑ ≤
        ENNReal.ofReal (b4 p C₁ C0 θ η Cp τ A (aMx p b A₁ A₂) b.Bβ K Dd Mt * L.scale Rt.1) +
          4 * ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b A₁ A₂) b.Bβ A₃ Dd Mt * L.scale Rt.1) +
          (Ab + ENNReal.ofReal η ^ (1 - q) * (Pw + 11 * cost3 q (ENNReal.ofReal t) (ENNReal.ofReal (kernelBound C0) *
            ENNReal.ofReal mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal E) (ENNReal.ofReal E) (ENNReal.ofReal E) * ENNReal.ofReal (L.scale Rt.1))) := by
  obtain ⟨C₁, R₁, hC₁, hR₁, HP4⟩ := core4_lat
  obtain ⟨C₂, R₂, hC₂, hR₂, HP3⟩ := core3_lat
  refine ⟨C₁, C₂, max R₁ R₂, hC₁, hC₂, lt_of_lt_of_le hR₁ (le_max_left _ _), ?_⟩
  intro d' Prim L Rt 𝒢 _ _ 𝔦 p X nB S H 𝔩 b hL hcr fo hfo τ hτ E₀ Dd K A₃ Cp₀ Cp θ η A₁ A₂ A E m t e₀ e₁ mo HT hE₀ hCp₀ hCpt hCp hNT hθ hθ1 hη hK hBβ
    hAA hZ hV V P hV2 hP ro hB hW hE0 hE hm0 hmA hmO hmo htE hmS Mt hM c0 C0 q hc0 hC0 hq hq1 wt hw 𝒟p Ab Pw hDp hpair ht he₀ he₁ he T hT
  have hwd := L.scale_pos Rt.1
  have hsq : 0 ≤ ((p.dm : ℝ) + 1) ^ 2 := sq_nonneg _
  have hcr1 : R₁ * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr := (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq).trans hcr
  have hcr2 : R₂ * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr := (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq).trans hcr
  have hq0 : 0 < q := by linarith
  -- the cuts of the sides and of the terms with at least three sides
  choose 𝒟s a1 a2 a3 using fun k => side_cut H (hP k) hE0 (hE k) ht fo τ
  obtain ⟨hid, 𝒟r, _, r2, r3⟩ := basic_split hc0 hC0 hq hq1 hw (use_root H) hV2 hP hE0 hE hmO (ENNReal.ofReal_le_ofReal hmo) (by
      rw [← ENNReal.ofReal_mul ht.le]
      exact ENNReal.ofReal_le_ofReal htE) hmS (t := ENNReal.ofReal t) ⟨(ENNReal.ofReal_pos.2 ht).ne', ENNReal.ofReal_ne_top⟩
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟, 𝒟 = univ.biUnion 𝒟s ∪ 𝒟r ∪ 𝒟p := ⟨_, rfl⟩
  have hwt : ENNReal.ofReal (L.scale Rt.1) / ENNReal.ofReal t = ENNReal.ofReal (L.scale Rt.1 / t) := (ENNReal.ofReal_div_of_pos ht).symm
  have hlen : ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal ((20 / t + e₁) * L.scale Rt.1) := by
    have hq1' : 0 ≤ L.scale Rt.1 / t := div_nonneg hwd.le ht.le
    have k1 : ∑ D ∈ univ.biUnion 𝒟s, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (4 * (L.scale Rt.1 / t)) := by
      have k2 := Near.biU_len (L := L) 𝒟s (x := ENNReal.ofReal (L.scale Rt.1 / t)) fun k => (a2 k).trans (le_of_eq hwt)
      rw [Fintype.card_fin, Nat.cast_ofNat] at k2
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
      exact k2
    have k3 : ∑ D ∈ 𝒟r, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (16 * (L.scale Rt.1 / t)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_ofNat, ← hwt]
      exact r2
    rw [h𝒟]
    refine (Near.union_len _ _ _).trans ((add_le_add ((Near.union_len _ _ _).trans (add_le_add k1 k3)) hDp).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hq1') (mul_nonneg (by norm_num) hq1'),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by norm_num) hq1') (mul_nonneg (by norm_num) hq1')) (mul_nonneg he₁ hwd.le)]
    congr 1
    ring
  -- the stopped cells
  have hTR : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L Rt := fun I hI => by
    obtain ⟨g, _, h1⟩ := mem_biUnion.1 (hT hI)
    exact use_root H g I h1
  obtain ⟨St, t1, t2, t3⟩ := cut_set he₀ (add_nonneg (div_nonneg (by norm_num) ht.le) he₁) he T hTR hE₀ 𝒟 hlen
  refine ⟨St, t1, t2, ?_⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = E₀ ∪ ⋃ D ∈ 𝒟, cellInterval L D := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = T.filter fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J := ⟨_, rfl⟩
  rw [← hT']
  have hTT : T' ⊆ univ.biUnion (useC L Rt S 𝔦.Ac) := by
    rw [hT']
    exact (filter_subset _ _).trans hT
  have hkeep : ∀ I ∈ T', ¬ (cellInterval L I ⊆ E') ∧ Kp L 𝒟 I := by
    intro I hI
    rw [hT'] at hI
    rw [hE']
    exact t3 I (mem_filter.1 hI).1 (mem_filter.1 hI).2
  have hwT : ∀ I ∈ T', AdmissibleKernel L I c0 C0 (wt I) := fun I hI => by
    obtain ⟨g, _, h1⟩ := mem_biUnion.1 (hTT hI)
    exact hw g I h1
  have hEE : E₀ ⊆ E' := by
    rw [hE']
    exact Set.subset_union_left
  have hDE : ∀ k, ∀ D ∈ 𝒟s k, cellInterval L D ⊆ E' := by
    intro k D hD y hy
    rw [hE', h𝒟]
    exact Or.inr (Set.mem_iUnion₂.2 ⟨D, mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨k, mem_univ k, hD⟩)), hy⟩)
  have HT' : ∀ j, ∀ h ∈ hup (1 / 8192) p.J, ∀ t ∈ tySet p.D, ∀ e ∈ Icc (bx τ) (bx A),
      (𝔦.gd H fo τ).Top nB (ModeIn.gd_ok H hfo hτ).bkO (dEnd p nB) E' Cp b.NT j h t e := fun j h hh t ht e he =>
    GData.Top.mono (𝔅 := p.bud X nB) (HT j h hh t ht e he) hEE hCp₀
  have hfin : ∀ k g s, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≠ ⊤ := fun k => sdP_fin (hP k) (hE k) ENNReal.ofReal_ne_top
  -- the core part of the rolling role vanishes
  have hzero : ∀ k, ro = some k → ∀ g, ∀ I ∈ useC L Rt S 𝔦.Ac g, ∀ y ∈ cellInterval L I, coC L Rt (V k) (P k) g I y = 0 := by
    intro k hk g I hI y hy
    obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
    exact coC_whole (hW k hk g s c hs hA) hy
  have hnull : ∀ B : ℝ≥0∞, ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖(0 : ℂ)‖ₑ ≤ B := by
    intro B
    refine le_trans (le_of_eq (sum_eq_zero fun I _ => ?_)) bot_le
    rw [enorm_zero, min_eq_right zero_le, mul_zero]
  -- four core parts
  have c4 : ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖gsm (useC L Rt S 𝔦.Ac) (fun g I =>
      fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I) I‖ₑ ≤
        ENNReal.ofReal (b4 p C₁ C0 θ η Cp τ A (aMx p b A₁ A₂) b.Bβ K Dd Mt * L.scale Rt.1) := by
    cases hro : ro with
    | none =>
      have hB' : ∀ k, P k = 𝔦.sdP H (V k) k := fun k => hB k (by
        rw [hro]
        exact nofun)
      refine (HP4 H hL hcr1 hfo hτ HT' hCp hNT hθ hθ1 hη hK hBβ hAA hZ hV hB' hTT (fun I hI => (hkeep I hI).1) hc0 hC0 hwT).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mur_all (cellLeft L Rt) hwd]
      refine (add_le_add le_rfl (err_sum hTT hM _)).trans (le_of_eq ?_)
      unfold b4
      ring
    | some k =>
      have e : ∀ I, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I) I = 0 :=
        gsm_zero hc0 hw (z := fun g I k => coC L Rt (V k) (P k) g I) k (hzero k hro)
      refine le_trans (le_of_eq (sum_congr rfl fun I _ => ?_)) (hnull _)
      rw [e I]
  -- one side and three core parts
  have c3 : ∀ o, ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖gsm (useC L Rt S 𝔦.Ac) (fun g I =>
      fourLinearLocalForm (L.scale I.1) (wt I) (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) I‖ₑ ≤
        ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b A₁ A₂) b.Bβ A₃ Dd Mt * L.scale Rt.1) := by
    intro o
    by_cases ho : ∃ k, k ≠ o ∧ ro = some k
    · obtain ⟨k, hko, hk⟩ := ho
      have e : ∀ I, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
          (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) I = 0 :=
        gsm_zero hc0 hw (z := fun g I => one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I) k fun g I hI y hy => by
          show one4 o (fun k => sdC L Rt (P k) g I) (fun k => coC L Rt (V k) (P k) g I) k y = 0
          rw [one4_ne hko]
          exact hzero k hk g I hI y hy
      refine le_trans (le_of_eq (sum_congr rfl fun I _ => ?_)) (hnull _)
      rw [e I]
    · have hB' : ∀ k, k ≠ o → P k = 𝔦.sdP H (V k) k := fun k hk => hB k fun h => ho ⟨k, hk, h⟩
      have hsd := fun x => (a3 o E' (hDE o) x).trans hCpt
      have hSb : ∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) → sT0 x (gs (L.scale Rt.1) s)
          (cut1 (cellLeft L Rt) (L.scale Rt.1) (P o) g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) ≤ 4 * Real.sqrt m := by
        intro g s x hA
        have hx : x ∈ Ro (cellLeft L Rt) (L.scale Rt.1) := ModeIn.Ok.xR H (g := g) (s := s) hA
        exact sT0_sd (hP o) (hfin o) x hm0 (hmS o g _ (mem_useC.2 ⟨s, (H.rg g s _ hA).1, _, root_index hwd s hx, hA, rfl⟩))
      refine (HP3 (A₃ := A₃) H hL hcr2 hfo hτ o HT' hCp hNT hθ hθ1 hη hBβ hAA (mul_nonneg (by norm_num) (Real.sqrt_nonneg m)) hmA hZ hV hB' (hP o).ms (hfin o)
        hsd hSb hTT (fun I hI => (hkeep I hI).1) hc0 hC0 hwT).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mur_all (cellLeft L Rt) hwd]
      refine (add_le_add le_rfl (err_sum hTT hM _)).trans (le_of_eq ?_)
      unfold b3
      ring
  -- the assembly at the cells
  have hDr : 𝒟r ⊆ 𝒟 := by
    rw [h𝒟]
    exact subset_union_right.trans subset_union_left
  have hDpp : 𝒟p ⊆ 𝒟 := by
    rw [h𝒟]
    exact subset_union_right
  have hs := spl_add hq0 hq1 (spl_mono hDpp hpair) (spl_mono hDr r3)
  obtain ⟨Zc, hZc⟩ : ∃ Zc : Option (Fin 4) → GridCell → ℂ, Zc = fun o => match o with
      | none => gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I)
      | some o => gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
          (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ Bc : Option (Fin 4) → ℝ≥0∞, Bc = fun o => match o with
      | none => ENNReal.ofReal (b4 p C₁ C0 θ η Cp τ A (aMx p b A₁ A₂) b.Bβ K Dd Mt * L.scale Rt.1)
      | some _ => ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b A₁ A₂) b.Bβ A₃ Dd Mt * L.scale Rt.1) := ⟨_, rfl⟩
  have h9 : ∀ I, ∑ o ∈ (univ : Finset (Option (Fin 4))), Zc o I =
      gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I) I +
        ∑ o, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
          (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) I := by
    intro I
    rw [Fintype.sum_option, hZc]
  have hfinal := cell_total hq0 hq1 (univ : Finset (Option (Fin 4))) (Zc := Zc) (Ze := fun _ => 0) (Er := 0) (η := ENNReal.ofReal η) hTT
    (fun I hI => (hkeep I hI).2)
    (Z := gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => V k g (dpt Rt I))) (fun I _ => by
      refine (hid I).trans ?_
      rw [h9 I]
      exact (add_assoc _ _ _).trans (add_zero _).symm) hs (Bc := Bc) (fun o _ => by
      rw [hZc, hBc]
      cases o with
      | none => exact c4
      | some o => exact c3 o) (le_of_eq (sum_eq_zero fun I _ => by
      show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ = 0
      rw [enorm_zero, mul_zero]))
  refine hfinal.trans (le_of_eq ?_)
  have hsum : ∑ o : Option (Fin 4), Bc o = ENNReal.ofReal (b4 p C₁ C0 θ η Cp τ A (aMx p b A₁ A₂) b.Bβ K Dd Mt * L.scale Rt.1) +
      4 * ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b A₁ A₂) b.Bβ A₃ Dd Mt * L.scale Rt.1) := by
    rw [Fintype.sum_option, hBc]
    congr 1
    show ∑ _o : Fin 4, ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b A₁ A₂) b.Bβ A₃ Dd Mt * L.scale Rt.1) = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hsum]
  show _ + (Ab + 0 + _) + 0 = _
  rw [add_zero, add_zero]

end

end TrilinearHilbert.Manuscript.Core

/-!
# The estimate of one leaf, for the mode construction

* `leaf_empty` — `leaf_bound` when there are no modes at all: every core part vanishes;
* `MSrc.vOut`, `MSrc.vSid` — the whole outputs and the sides of the four slots; a rolling slot `ro`, with its own localization `Λ`, is a side as a whole;
* `vOut_ok`, `vSid_side`, `vSid_bud`, `vSid_sup` — their measurability, square budgets and sizes;
* **`msrc_leaf`** — `leaf_bound` for the modes of `MSrc.mode`: the exceptional set comes from `tops_ex`, the Fourier series from `fo_ex`, the lifts from
  `lift_ok`, the amplitudes from `core_amp`, the budgets of the sides from `side_bud` and `roll_total`.  What remains are the numerical conditions, the
  offsets `OfsOk`, the bounds of the inputs, and the terms with exactly two sides.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Sepd Cu)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel Kp Spl gsm one4 bx4 pb spl_mono spl_add cell_total cost3 union_len)
open scoped Classical ENNReal

noncomputable section

/-! ### No modes -/

/-- **The estimate of one leaf without modes.** -/
theorem leaf_empty {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] [IsEmpty (Fin d')]
    {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S) {η E m t e₀ e₁ mo : ℝ}
    {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ} (hV2 : ∀ k g s, Ok2 (V k g s)) (hP : ∀ k, PSide S (P k)) (ro : Option (Fin 4))
    (hB : ∀ k, ro ≠ some k → P k = 𝔦.sdP H (V k) k)
    (hW : ∀ k, ro = some k → ∀ g s c, s ∈ S → 𝔦.Ac g s c → ∀ y, gi (cellLeft L Rt) (L.scale Rt.1) s y = c → P k g s y = V k g s y)
    (hE0 : 0 < E) (hE : ∀ k, ∑ g, ∑ s ∈ S, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1))
    (hmO : ∀ k g, ∀ I ∈ useC L Rt S 𝔦.Ac g, s1 L (V k g (dpt Rt I)) I ≤ ENNReal.ofReal mo) (hmo : mo ≤ m) (htE : t * E ≤ mo)
    (hmS : ∀ k g, ∀ I ∈ useC L Rt S 𝔦.Ac g, s1 L (sdC L Rt (P k) g I) I ≤ ENNReal.ofReal m) {c0 C0 q : ℝ} (hc0 : 0 < c0) (hC0 : 1 ≤ C0)
    (hq : 2 / 3 ≤ q) (hq1 : q ≤ 1) {wt : GridCell → ℝ → ℝ → ℂ} (hw : ∀ g, ∀ I ∈ useC L Rt S 𝔦.Ac g, AdmissibleKernel L I c0 C0 (wt I))
    {𝒟p : Finset GridCell} {Ab Pw : ℝ≥0∞} (hDp : ∑ D ∈ 𝒟p, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (e₁ * L.scale Rt.1))
    (hpair : Spl L 𝒟p (univ.biUnion (useC L Rt S 𝔦.Ac)) q (fun I => ∑ b, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
      (bx4 (pb b) (fun k => sdC L Rt (P k) g I) fun k => V k g (dpt Rt I))) I) Ab Pw)
    (ht : 0 < t) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (he : e₀ + (20 / t + e₁) < 1) {T : Finset GridCell} (hT : T ⊆ univ.biUnion (useC L Rt S 𝔦.Ac)) :
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Rt ∧ Rt.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (e₀ + (20 / t + e₁)) * L.scale Rt.1 ∧
      ∑ I ∈ T.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J), ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η)
        ‖gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => V k g (dpt Rt I)) I‖ₑ ≤
          Ab + ENNReal.ofReal η ^ (1 - q) * (Pw + 11 * cost3 q (ENNReal.ofReal t) (ENNReal.ofReal (kernelBound C0) *
            ENNReal.ofReal mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal E) (ENNReal.ofReal E) (ENNReal.ofReal E) * ENNReal.ofReal (L.scale Rt.1)) := by
  have hwd := L.scale_pos Rt.1
  have hq0 : 0 < q := by linarith
  obtain ⟨hid, 𝒟r, _, r2, r3⟩ := basic_split hc0 hC0 hq hq1 hw (use_root H) hV2 hP hE0 hE hmO (ENNReal.ofReal_le_ofReal hmo) (by
      rw [← ENNReal.ofReal_mul ht.le]
      exact ENNReal.ofReal_le_ofReal htE) hmS (t := ENNReal.ofReal t) ⟨(ENNReal.ofReal_pos.2 ht).ne', ENNReal.ofReal_ne_top⟩
  have hwt : ENNReal.ofReal (L.scale Rt.1) / ENNReal.ofReal t = ENNReal.ofReal (L.scale Rt.1 / t) := (ENNReal.ofReal_div_of_pos ht).symm
  have hq1' : 0 ≤ L.scale Rt.1 / t := div_nonneg hwd.le ht.le
  -- the cuts
  have hlen : ∑ D ∈ 𝒟r ∪ 𝒟p, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal ((20 / t + e₁) * L.scale Rt.1) := by
    have k3 : ∑ D ∈ 𝒟r, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (20 * (L.scale Rt.1 / t)) := by
      refine r2.trans ?_
      rw [hwt, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 20), ENNReal.ofReal_ofNat]
      exact mul_le_mul_left (by norm_num) _
    refine (union_len _ _ _).trans ((add_le_add k3 hDp).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hq1') (mul_nonneg he₁ hwd.le)]
    congr 1
    ring
  have hTR : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L Rt := fun I hI => by
    obtain ⟨g, _, h1⟩ := mem_biUnion.1 (hT hI)
    exact use_root H g I h1
  obtain ⟨St, t1, t2, t3⟩ := cut_set he₀ (add_nonneg (div_nonneg (by norm_num) ht.le) he₁) he T hTR (E₀ := ∅) (by
    rw [measure_empty]
    exact bot_le) (𝒟r ∪ 𝒟p) hlen
  refine ⟨St, t1, t2, ?_⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = T.filter fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J := ⟨_, rfl⟩
  rw [← hT']
  have hTT : T' ⊆ univ.biUnion (useC L Rt S 𝔦.Ac) := by
    rw [hT']
    exact (filter_subset _ _).trans hT
  have hkeep : ∀ I ∈ T', Kp L (𝒟r ∪ 𝒟p) I := by
    intro I hI
    rw [hT'] at hI
    exact (t3 I (mem_filter.1 hI).1 (mem_filter.1 hI).2).2
  -- the core parts vanish
  have hzero : ∀ k g, ∀ I ∈ useC L Rt S 𝔦.Ac g, ∀ y ∈ cellInterval L I, coC L Rt (V k) (P k) g I y = 0 := by
    intro k g I hI y hy
    obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
    by_cases hk : ro = some k
    · exact coC_whole (hW k hk g s c hs hA) hy
    · rw [hB k hk, coC_cel H k hA ((cel_iff L Rt s c y).1 hy)]
      unfold ModeIn.A
      exact sum_eq_zero fun m _ => isEmptyElim m
  have c4 : ∀ I, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I) I = 0 :=
    gsm_zero hc0 hw (z := fun g I k => coC L Rt (V k) (P k) g I) 0 (hzero 0)
  have c3 : ∀ o I, gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
      (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) I = 0 := by
    intro o
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ≠ o := exists_ne o
    refine gsm_zero hc0 hw (z := fun g I => one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I) k fun g I hI y hy => ?_
    show one4 o (fun k => sdC L Rt (P k) g I) (fun k => coC L Rt (V k) (P k) g I) k y = 0
    have e1 : one4 o (fun k => sdC L Rt (P k) g I) (fun k => coC L Rt (V k) (P k) g I) k = coC L Rt (V k) (P k) g I := if_neg hk
    rw [e1]
    exact hzero k g I hI y hy
  -- the assembly
  have hs := spl_add hq0 hq1 (spl_mono subset_union_right hpair) (spl_mono subset_union_left r3)
  have hfinal := cell_total hq0 hq1 (∅ : Finset (Fin 4)) (Zc := fun _ _ => 0) (Bc := fun _ => 0) (Ze := fun _ => 0) (Er := 0) (η := ENNReal.ofReal η) hTT hkeep
    (Z := gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => V k g (dpt Rt I))) (fun I _ => by
      have e1 := hid I
      rw [c4 I, sum_congr rfl fun o _ => c3 o I, sum_const_zero, zero_add, zero_add] at e1
      refine e1.trans ?_
      rw [sum_empty]
      exact ((add_zero _).trans (zero_add _)).symm) hs
    (fun o ho => absurd ho (notMem_empty o)) (le_of_eq (sum_eq_zero fun I _ => by
      show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ = 0
      rw [enorm_zero, mul_zero]))
  refine hfinal.trans (le_of_eq ?_)
  rw [sum_empty, zero_add, add_zero, add_zero]

/-! ### The outputs and the sides -/

namespace MSrc

section Outs

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {𝔪 : MSrc (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ}
  {δc WΦ : ℝ} (H : 𝔪.Ok p X Df Dm δc WΦ) {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ} {S : Finset ℕ} {b : LBud} {Az : ℝ}

/-- **The whole outputs of the slots.**  `Λ` is the localization of the rolling slot, and `U` are its inputs by depth. -/
def vOut (ro : Option (Fin 4)) (Λ : Fin 4 → LocIn (cellLeft L Rt) (L.scale Rt.1) 𝒢) (U : ∀ k, ℕ → LV (Λ k).d (cellLeft L Rt) (L.scale Rt.1)) (k : Fin 4) (g : 𝒢) (s : ℕ) : ℝ → ℂ :=
  if ro = some k then Near.ph ((Λ k).rlO (U k) g s) else Near.ph ((lift H k).own g s)

/-- **The sides of the slots.** -/
def vSid (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (ro : Option (Fin 4)) (Λ : Fin 4 → LocIn (cellLeft L Rt) (L.scale Rt.1) 𝒢) (U : ∀ k, ℕ → LV (Λ k).d (cellLeft L Rt) (L.scale Rt.1)) (k : Fin 4) :
    𝒢 → ℕ → ℝ → ℂ :=
  if ro = some k then (Λ k).rlP (U k) S Ac else (𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H k).own g s)) k

variable {ro : Option (Fin 4)} {Λ : Fin 4 → LocIn (cellLeft L Rt) (L.scale Rt.1) 𝒢}
  {U : ∀ k, ℕ → LV (Λ k).d (cellLeft L Rt) (L.scale Rt.1)}

theorem vOut_ro {k : Fin 4} (h : ro = some k) (g : 𝒢) (s : ℕ) : vOut H ro Λ U k g s = Near.ph ((Λ k).rlO (U k) g s) := if_pos h

theorem vOut_ba {k : Fin 4} (h : ro ≠ some k) (g : 𝒢) (s : ℕ) : vOut H ro Λ U k g s = Near.ph ((lift H k).own g s) := if_neg h

theorem vOut_ok (k : Fin 4) (g : 𝒢) (s : ℕ) : Ok2 (vOut H ro Λ U k g s) := by
  unfold vOut
  by_cases h : ro = some k
  · rw [if_pos h]
    exact Near.ph_ok _
  · rw [if_neg h]
    exact Near.ph_ok _

variable (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S)

theorem vSid_ro {k : Fin 4} (h : ro = some k) : vSid H HM ro Λ U k = (Λ k).rlP (U k) S Ac := if_pos h

theorem vSid_ba {k : Fin 4} (h : ro ≠ some k) : vSid H HM ro Λ U k = (𝔪.mode H.w0 p.K Ac).sdP HM (vOut H ro Λ U k) k := by
  have e : vOut H ro Λ U k = fun g s => Near.ph ((lift H k).own g s) := funext fun g => funext fun s => vOut_ba H h g s
  rw [e]
  exact if_neg h

theorem vSid_side (k : Fin 4) : PSide S (vSid H HM ro Λ U k) := by
  by_cases h : ro = some k
  · rw [vSid_ro H HM h]
    exact rlP_side
  · rw [vSid_ba H HM h]
    exact sdP_side HM (fun g s => (vOut_ok H k g s).1) k

/-- On an actual cell the side of the rolling slot is the whole output. -/
theorem vSid_whole {k : Fin 4} (h : ro = some k) (g : 𝒢) (s : ℕ) (c : ℤ) (hs : s ∈ S) (hA : Ac g s c) (y : ℝ)
    (hy : gi (cellLeft L Rt) (L.scale Rt.1) s y = c) : vSid H HM ro Λ U k g s y = vOut H ro Λ U k g s y := by
  rw [vSid_ro H HM h, vOut_ro H h]
  exact rlP_whole hs hA y hy

variable (L0 : ∀ j, 𝔪.Loc H.w0 p nB S Ac j b Az) (LO : ∀ j, (lift H j).Ok HM j b) (hF : ∀ j, InpB 𝔪 Ac j b.Φ)

include L0 LO hF in
/-- **The square budgets of the sides.** -/
theorem vSid_bud {Mt : ℕ} (hM : ∀ x ∈ Ro (cellLeft L Rt) (L.scale Rt.1), ∑ g, (S.filter fun s => Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)).card ≤ Mt)
    {κ : ℝ} (hκ : 1 ≤ κ) (hO : ∀ j, OfsOk 𝔪 p.K S Ac j κ) (hS : ∀ k, ro = some k → ∃ (Sep : ℕ → Fin (Λ k).d → Fin (Λ k).d → Prop) (B W τ Dr : ℝ), ∀ a,
      Sepd (cellLeft L Rt) (L.scale Rt.1) (Λ k).birthΦ (Λ k).φΦ (Λ k).αΦ ((Λ k).bm a) (Λ k).Use Sep B W τ Dr)
    (hθ : ∀ k, ro = some k → ∑ a, ‖(Λ k).θ a‖ ≤ b.Θ) (hmk : ∀ k a j h m, (Λ k).mkf a j h (m / 2) ⊆ (Λ k).mkf a j (h + 1) m)
    (hU : ∀ k g s c, Ac g s c → (Λ k).Use g s c) {Qr : ℝ}
    (hQr : ∀ k, ro = some k → ∑ s ∈ S, ‖Cu (Λ k).d (cellLeft L Rt) (L.scale Rt.1) s (actC Ac s) (U k s)‖ ^ 2 ≤ Qr * L.scale Rt.1) {E : ℝ}
    (hE1 : eSide p b Dm WΦ δc κ Mt ≤ E) (hE2 : 2 * b.Θ ^ 2 * Qr ≤ E) (k : Fin 4) :
    ∑ g, ∑ s ∈ S, ∫⁻ y, ‖vSid H HM ro Λ U k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1) := by
  have hw := L.scale_pos Rt.1
  by_cases h : ro = some k
  · rw [vSid_ro H HM h]
    refine (roll_total hw (hmk k) (hS k h) (hθ k h) (hU k) (hQr k h)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc 2 * b.Θ ^ 2 * (Qr * L.scale Rt.1) = 2 * b.Θ ^ 2 * Qr * L.scale Rt.1 := by ring
      _ ≤ E * L.scale Rt.1 := mul_le_mul_of_nonneg_right hE2 hw.le
  · have e : vSid H HM ro Λ U k = (𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H k).own g s)) k := if_neg h
    rw [e]
    exact (side_bud H (L0 k) HM (LO k) (hF k) hM hκ (hO k)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hE1 hw.le))

include L0 LO hF in
/-- **The sizes of the outputs and of the sides** on the actual cells. -/
theorem vSid_sup (hθ : ∀ k, ro = some k → ∑ a, ‖(Λ k).θ a‖ ≤ b.Θ) (hbm : ∀ k a G h m, (Λ k).bm a G h (m / 2) ⊆ (Λ k).bm a G (h + 1) m)
    (hmk : ∀ k a j h m, (Λ k).mkf a j h (m / 2) ⊆ (Λ k).mkf a j (h + 1) m)
    (hUs : ∀ k, ro = some k → ∀ g s c, Ac g s c → ‖Cu (Λ k).d (cellLeft L Rt) (L.scale Rt.1) s {c} (U k s)‖ ^ 2 ≤ 4 * gs (L.scale Rt.1) s) {m mo : ℝ}
    (hm1 : mSup 𝔪 Dm WΦ b ≤ m) (hm2 : 4 * b.Θ ^ 2 ≤ mo) (hm3 : b.Θ ^ 2 * b.Φ ≤ mo) (hmo : mo ≤ m) (k : Fin 4) (g : 𝒢) {I : GridCell} (hI : I ∈ useC L Rt S Ac g) :
    s1 L (vOut H ro Λ U k g (dpt Rt I)) I ≤ ENNReal.ofReal mo ∧ s1 L (sdC L Rt (vSid H HM ro Λ U k) g I) I ≤ ENNReal.ofReal m := by
  have hw := L.scale_pos Rt.1
  by_cases h : ro = some k
  · have key : s1 L (vOut H ro Λ U k g (dpt Rt I)) I ≤ ENNReal.ofReal mo := by
      obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
      rw [vOut_ro H h, dpt_cel]
      have k1 := roll_cell hw (hbm k) (hmk k) (hθ k h) g s c (hUs k h g s c hA)
      have e : b.Θ ^ 2 * (4 * gs (L.scale Rt.1) s) = 4 * b.Θ ^ 2 * gs (L.scale Rt.1) s := by ring
      rw [e] at k1
      exact (s1_cu k1).trans (ENNReal.ofReal_le_ofReal hm2)
    refine ⟨key, le_trans (le_of_eq ?_) (key.trans (ENNReal.ofReal_le_ofReal hmo))⟩
    obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
    refine s1_loc L fun y hy => ?_
    unfold sdC
    rw [Set.indicator_of_mem hy, dpt_cel]
    exact vSid_whole H HM h g s c hs hA y ((cel_iff L Rt s c y).1 hy)
  · obtain ⟨k1, k2⟩ := sup_bd H (L0 k) HM (LO k) (hF k) hI
    have e : vSid H HM ro Λ U k = (𝔪.mode H.w0 p.K Ac).sdP HM (fun g s => Near.ph ((lift H k).own g s)) k := if_neg h
    rw [vOut_ba H h, e]
    exact ⟨k1.trans (ENNReal.ofReal_le_ofReal hm3), k2.trans (ENNReal.ofReal_le_ofReal hm1)⟩

end Outs

/-! ### The leaf -/

/-- **The estimate of one leaf for the mode construction.** -/
theorem msrc_leaf : ∃ C₁ C₂ Cres : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < Cres ∧ ∀ {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢]
    {𝔪 : MSrc (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ} {δc WΦ : ℝ} (H : 𝔪.Ok p X Df Dm δc WΦ) {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ}
    {S : Finset ℕ} {b : LBud} {Az : ℝ} (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (_ : ∀ j, 𝔪.Loc H.w0 p nB S Ac j b Az)
    (_ : ∀ j, InpB 𝔪 Ac j b.Φ), Cres * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr → b.ρ = 2 → Real.sqrt (Dm * WΦ * Az) * Df ≤ b.Bβ → b.NG * p.D ≤ b.NT →
    -- the multiplicity, the offsets and the masks
    ∀ {Mt : ℕ}, (∀ x ∈ Ro (cellLeft L Rt) (L.scale Rt.1), ∑ g, (S.filter fun s => Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)).card ≤ Mt) →
    ∀ {κ : ℝ}, 1 ≤ κ → (∀ j, OfsOk 𝔪 p.K S Ac j κ) → 
    -- the rolling slot
    ∀ (ro : Option (Fin 4)) (Λ : Fin 4 → LocIn (cellLeft L Rt) (L.scale Rt.1) 𝒢) (U : ∀ k, ℕ → LV (Λ k).d (cellLeft L Rt) (L.scale Rt.1)) {Qr : ℝ},
    (∀ k, ro = some k → ∃ (Sep : ℕ → Fin (Λ k).d → Fin (Λ k).d → Prop) (B W τ Dr : ℝ), ∀ a,
      Sepd (cellLeft L Rt) (L.scale Rt.1) (Λ k).birthΦ (Λ k).φΦ (Λ k).αΦ ((Λ k).bm a) (Λ k).Use Sep B W τ Dr) →
    (∀ k, ro = some k → ∑ a, ‖(Λ k).θ a‖ ≤ b.Θ) → (∀ k a G h m, (Λ k).bm a G h (m / 2) ⊆ (Λ k).bm a G (h + 1) m) →
    (∀ k a j h m, (Λ k).mkf a j h (m / 2) ⊆ (Λ k).mkf a j (h + 1) m) → (∀ k g s c, Ac g s c → (Λ k).Use g s c) →
    (∀ k, ro = some k → ∑ s ∈ S, ‖Cu (Λ k).d (cellLeft L Rt) (L.scale Rt.1) s (actC Ac s) (U k s)‖ ^ 2 ≤ Qr * L.scale Rt.1) →
    (∀ k, ro = some k → ∀ g s c, Ac g s c → ‖Cu (Λ k).d (cellLeft L Rt) (L.scale Rt.1) s {c} (U k s)‖ ^ 2 ≤ 4 * gs (L.scale Rt.1) s) →
    -- the numerical conditions
    ∀ {τ ε θ η E m t e₁ A Cp mo : ℝ} {Dd K A₃ : ℕ}, 0 < τ → 0 < ε → 32 * ((8 * (p.κ ^ 2 * (p.D * p.W)) + p.e₀) * b.Bβ ^ 2) ≤ τ ^ 2 →
    eSide p b Dm WΦ δc κ Mt ≤ E → 2 * b.Θ ^ 2 * Qr ≤ E → 0 < E → mSup 𝔪 Dm WΦ b ≤ m → 4 * b.Θ ^ 2 ≤ mo → b.Θ ^ 2 * b.Φ ≤ mo → mo ≤ m → t * E ≤ mo → 0 ≤ m → 4 * Real.sqrt m ≤ A →
    aMx p b (4 * azB Dm WΦ b) (b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2) ≤ A → cTop p b τ A ε ≤ Cp → 16 * (t * E) ≤ Cp → 1 ≤ Cp → (b.NT : ℝ) ≤ tw (2 * Dd) →
    0 < θ → θ ≤ 1 / 240 → 0 < η → 1 ≤ K → 0 ≤ b.Bβ →
    -- the kernels, the power and the terms with exactly two sides
    ∀ {c0 C0 q : ℝ}, 0 < c0 → 1 ≤ C0 → 2 / 3 ≤ q → q ≤ 1 → ∀ {wt : GridCell → ℝ → ℝ → ℂ},
    (∀ g, ∀ I ∈ useC L Rt S Ac g, AdmissibleKernel L I c0 C0 (wt I)) →
    ∀ {𝒟p : Finset GridCell} {Ab Pw : ℝ≥0∞}, ∑ D ∈ 𝒟p, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (e₁ * L.scale Rt.1) →
    Spl L 𝒟p (univ.biUnion (useC L Rt S Ac)) q (fun I => ∑ b', gsm (useC L Rt S Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
      (bx4 (pb b') (fun k => sdC L Rt (vSid H HM ro Λ U k) g I) fun k => vOut H ro Λ U k g (dpt Rt I))) I) Ab Pw →
    0 < t → 0 ≤ e₁ → 4 * ε + (20 / t + e₁) < 1 → ∀ T ⊆ univ.biUnion (useC L Rt S Ac),
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Rt ∧ Rt.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (4 * ε + (20 / t + e₁)) * L.scale Rt.1 ∧
      ∑ I ∈ T.filter (fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J), ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η)
        ‖gsm (useC L Rt S Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => vOut H ro Λ U k g (dpt Rt I)) I‖ₑ ≤
        ENNReal.ofReal (b4 p C₁ C0 θ η Cp τ A (aMx p b (4 * azB Dm WΦ b) (b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2)) b.Bβ K Dd Mt * L.scale Rt.1) +
          4 * ENNReal.ofReal (b3 p C₂ C0 θ η Cp τ A (4 * Real.sqrt m) (aMx p b (4 * azB Dm WΦ b) (b.Bβ ^ 2 * (1 + |𝔪.α₀|) ^ 2)) b.Bβ A₃ Dd Mt *
            L.scale Rt.1) +
          (Ab + ENNReal.ofReal η ^ (1 - q) * (Pw + 11 * cost3 q (ENNReal.ofReal t) (ENNReal.ofReal (kernelBound C0) *
            ENNReal.ofReal mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal E) (ENNReal.ofReal E) (ENNReal.ofReal E) * ENNReal.ofReal (L.scale Rt.1))) := by
  obtain ⟨C₁, C₂, Cres, h1, h2, h3, LB⟩ := leaf_bound
  refine ⟨C₁, C₂, Cres, h1, h2, h3, ?_⟩
  intro L Rt 𝒢 _ 𝔪 p X Df Dm δc WΦ H Ac nB S b Az HM L0 hF hcr hρ hBβ hNT Mt hM κ hκ hO ro Λ U Qr hSr hθr hbm hmk hUse hQr hUs τ ε θ η E m t e₁ A Cp mo Dd K A₃
    hτ hε thr hE1 hE2 hE0 hm1 hm2 hm3 hmo htE hm0 hmA hAA hCp hCpt hCp1 hDd hθ hθ1 hη hK hB0 c0 C0 q hc0 hC0 hq hq1 wt hw 𝒟p Ab Pw hDp hpair ht he₁ he T hT
  have LO : ∀ j, (lift H j).Ok HM j b := fun j => lift_ok H (L0 j) HM hρ hBβ hNT
  have hE := vSid_bud H HM L0 LO hF (ro := ro) (Λ := Λ) (U := U) hM hκ hO hSr hθr hmk hUse hQr hE1 hE2
  have hsup := fun k g I (hI : I ∈ useC L Rt S Ac g) => vSid_sup H HM L0 LO hF (ro := ro) (Λ := Λ) (U := U) hθr hbm hmk hUs hm1 hm2 hm3 hmo k g hI
  have hB' : ∀ k, ro ≠ some k → vSid H HM ro Λ U k = (𝔪.mode H.w0 p.K Ac).sdP HM (vOut H ro Λ U k) k := fun k hk => vSid_ba H HM hk
  have hW' : ∀ k, ro = some k → ∀ g s c, s ∈ S → Ac g s c → ∀ y, gi (cellLeft L Rt) (L.scale Rt.1) s y = c → vSid H HM ro Λ U k g s y = vOut H ro Λ U k g s y :=
    fun k hk g s c hs hA y hy => vSid_whole H HM hk g s c hs hA y hy
  by_cases hd : Nonempty (Fin 𝔪.dd)
  · haveI := hd
    obtain ⟨fo, hfo⟩ := ModeIn.fo_ex HM
    obtain ⟨E₀, e1, e2⟩ := tops_ex HM LO hfo hτ (A := A) hε thr
    exact LB HM (𝔩 := fun j => lift H j) LO hcr hfo hτ e2 e1 hCp hCpt hCp1 hDd hθ hθ1 hη hK hB0 hAA (fun g s x hx j => (core_amp H (L0 j) HM (LO j) (hF j) g s x hx).1)
      (fun g s x hx j => (core_amp H (L0 j) HM (LO j) (hF j) g s x hx).2) (vOut_ok H) (vSid_side H HM) ro hB' hW' hE0 hE hm0 hmA (fun k g I hI => (hsup k g I hI).1) hmo htE
      (fun k g I hI => (hsup k g I hI).2) hM hc0 hC0 hq hq1 hw hDp hpair ht (mul_nonneg (by norm_num) hε.le) he₁ he T hT
  · haveI : IsEmpty (Fin 𝔪.dd) := not_nonempty_iff.1 hd
    obtain ⟨St, s1', s2, s3⟩ := leaf_empty HM (η := η) (vOut_ok H) (vSid_side H HM) ro hB' hW' hE0 hE (fun k g I hI => (hsup k g I hI).1) hmo htE
      (fun k g I hI => (hsup k g I hI).2) hc0 hC0 hq hq1 hw hDp hpair ht (e₀ := 4 * ε) (mul_nonneg (by norm_num) hε.le) he₁ he hT
    exact ⟨St, s1', s2, s3.trans le_add_self⟩

end MSrc

end

end TrilinearHilbert.Manuscript.Core

/-!
# The sum over the leaves of an attempt

* `off_mono` — more stopped cells leave fewer cells;
* **`leaves_sum`** — if every leaf has the estimate of `leaf_bound` outside its own stopped cells, then the total form, which is the sum of the leaves up to
  a numerical error, has the sum of the bounds outside the union of all stopped cells and of the cells `St₀` stopped by the attempt;
* **`leaves_real`** — the same in the form of the conclusion of `RetainedBound`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Near (min_add4 min_esum)
open scoped Classical ENNReal

noncomputable section

variable {L : GridLattice} {Q : GridCell}

/-- The cells of `T` outside the stopped cells. -/
def offS (L : GridLattice) (T St : Finset GridCell) : Finset GridCell := T.filter fun I => ¬ ∃ J ∈ St, cellInterval L I ⊆ cellInterval L J

theorem off_mono {T St St' : Finset GridCell} (h : St ⊆ St') : offS L T St' ⊆ offS L T St := by
  intro I hI
  obtain ⟨h1, h2⟩ := mem_filter.1 hI
  exact mem_filter.2 ⟨h1, fun ⟨J, hJ, hs⟩ => h2 ⟨J, h hJ, hs⟩⟩

/-- The length of a finite union of families of cells. -/
theorem bi_len {Λ : Type*} (St : Λ → Finset GridCell) (F : Finset Λ) : ∑ J ∈ F.biUnion St, L.scale J.1 ≤ ∑ l ∈ F, ∑ J ∈ St l, L.scale J.1 := by
  induction F using Finset.induction_on with
  | empty => exact le_rfl
  | insert l F hl ih =>
    rw [biUnion_insert, sum_insert hl]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun J _ => (L.scale_pos J.1).le)

/-- **The sum over the leaves.** -/
theorem leaves_sum {Λ : Type*} (F : Finset Λ) {T St₀ : Finset GridCell} {Z er : GridCell → ℂ} {z : Λ → GridCell → ℂ} {η Er : ℝ≥0∞} {B : Λ → ℝ≥0∞} {a a₀ : ℝ}
    (h0 : ∀ J ∈ St₀, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) (h0' : ∑ J ∈ St₀, L.scale J.1 ≤ a₀ * L.scale Q.1)
    (hZ : ∀ I ∈ offS L T St₀, Z I = ∑ l ∈ F, z l I + er I) (her : ∑ I ∈ offS L T St₀, ENNReal.ofReal (L.scale I.1) * ‖er I‖ₑ ≤ Er)
    (h : ∀ l ∈ F, ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ a * L.scale Q.1 ∧
      ∑ I ∈ offS L (offS L T St₀) St, ENNReal.ofReal (L.scale I.1) * min η ‖z l I‖ₑ ≤ B l) :
    ∃ St : Finset GridCell, St₀ ⊆ St ∧ (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (a₀ + F.card * a) * L.scale Q.1 ∧
      ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ ∑ l ∈ F, B l + Er := by
  choose! St h1 h2 h3 using h
  have hp : ∀ J : GridCell, 0 ≤ L.scale J.1 := fun J => (L.scale_pos J.1).le
  refine ⟨St₀ ∪ F.biUnion St, subset_union_left, ?_, ?_, ?_⟩
  · intro J hJ
    rcases mem_union.1 hJ with hJ | hJ
    · exact h0 J hJ
    · obtain ⟨l, hl, hJ⟩ := mem_biUnion.1 hJ
      exact h1 l hl J hJ
  · have two : ∀ A B' : Finset GridCell, ∑ J ∈ A ∪ B', L.scale J.1 ≤ ∑ J ∈ A, L.scale J.1 + ∑ J ∈ B', L.scale J.1 := by
      intro A B'
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun J _ => hp J)
    have k1 : ∑ J ∈ F.biUnion St, L.scale J.1 ≤ ∑ l ∈ F, ∑ J ∈ St l, L.scale J.1 := bi_len St F
    have k3 := two St₀ (F.biUnion St)
    have k4 : ∑ l ∈ F, ∑ J ∈ St l, L.scale J.1 ≤ F.card * (a * L.scale Q.1) := by
      refine (sum_le_card_nsmul F _ (a * L.scale Q.1) h2).trans (le_of_eq ?_)
      rw [nsmul_eq_mul]
    refine k3.trans ((add_le_add h0' (k1.trans k4)).trans (le_of_eq ?_))
    ring
  · -- one cell
    have s0 : offS L T (St₀ ∪ F.biUnion St) ⊆ offS L T St₀ := off_mono subset_union_left
    have c1 : ∀ I ∈ offS L T (St₀ ∪ F.biUnion St), ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤
        ∑ l ∈ F, ENNReal.ofReal (L.scale I.1) * min η ‖z l I‖ₑ + ENNReal.ofReal (L.scale I.1) * ‖er I‖ₑ := by
      intro I hI
      rw [hZ I (s0 hI), ← mul_sum, ← mul_add]
      refine mul_le_mul_right ?_ _
      refine (min_le_min le_rfl (enorm_add_le _ _)).trans ((min_add4 η _ _).trans (add_le_add (min_esum η F fun l => z l I) (min_le_right _ _)))
    refine (sum_le_sum c1).trans ?_
    rw [sum_add_distrib, sum_comm]
    refine add_le_add (sum_le_sum fun l hl => le_trans ?_ (h3 l hl)) ((sum_le_sum_of_subset s0).trans her)
    refine sum_le_sum_of_subset fun I hI => ?_
    obtain ⟨g1, g2⟩ := mem_filter.1 hI
    exact mem_filter.2 ⟨s0 hI, fun ⟨J, hJ, hs⟩ => g2 ⟨J, mem_union_right _ (mem_biUnion.2 ⟨l, hl, hJ⟩), hs⟩⟩

/-- **The passage to real sums**, as in the conclusion of `RetainedBound`. -/
theorem leaves_real {T : Finset GridCell} {Z : GridCell → ℂ} {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (h : ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖Z I‖ₑ ≤ ENNReal.ofReal B) : ∑ I ∈ T, L.scale I.1 * min η ‖Z I‖ ≤ B := by
  have e : ∀ I ∈ T, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖Z I‖ₑ = ENNReal.ofReal (L.scale I.1 * min η ‖Z I‖) := by
    intro I _
    rw [ENNReal.ofReal_mul (L.scale_pos I.1).le, ← ofReal_norm, ENNReal.ofReal_min]
  rw [sum_congr rfl e, ← ENNReal.ofReal_sum_of_nonneg fun I _ => mul_nonneg (L.scale_pos I.1).le (le_min hη (norm_nonneg _))] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h

end

end TrilinearHilbert.Manuscript.Core

/-!
# The remaining uses of an attempt

* `use_below` — the cells of the uses lie in the root;
* `fz_loc` — Lemma 7.3 for the freeze differences of a localized output, without modes;
* `fz_zero` — where no matched mask of the frozen cell is present, the frozen output vanishes;
* **`inv_bud`** — hence the whole outputs at such *invisible* uses have the budget of the freeze differences;
* **`inv_spl`** — uses at which all four whole outputs are sides;
* `spl_stop` — a splitting with cuts as an estimate outside stopped cells;
* **`shallow`** — the cells of small depth, estimated trivially.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Modes MeanZero
open Side (Sepd Cu uS uS_meas varB_73 vwD)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel Kp Spl gsm gsm_congr spl_congr tr4 tri_slot tri_spl min_add4 cost3 depth_len)
open scoped Classical ENNReal

noncomputable section

section Uses

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}

theorem use_below (g : 𝒢) : ∀ I ∈ useC L Rt S Ac g, cellInterval L I ⊆ cellInterval L Rt := by
  intro I hI
  obtain ⟨s, _, c, hc, _, rfl⟩ := mem_useC.1 hI
  exact (wo_cel hc).1

end Uses

/-! ### The freeze differences -/

theorem ph_zero_ae (d : ℕ) (l w : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ), Near.ph (0 : LV d l w) y = 0 := by
  have h1 : Near.ph (0 : LV d l w) = fun y => (0 : Lp ℂ 2 (volume : Measure ℝ)) y := by
    funext y
    exact congrArg (fun G : Lp ℂ 2 (volume : Measure ℝ) => G y) (map_zero (physL (I := Ro l w) measurableSet_Ico d))
  rw [h1]
  exact Lp.coeFn_zero ℂ 2 volume

section Freeze

variable {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔏 : LocIn l w 𝒢} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}

/-- **Lemma 7.3 for the freeze differences.** -/
theorem fz_loc (hw : 0 < w) {D Θ Φ : ℝ} {m K : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    (hS : ∃ (Sep : ℕ → Fin 𝔏.d → Fin 𝔏.d → Prop) (B W τ Dm : ℝ), ∀ a, Sepd l w 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ (𝔏.bm a) 𝔏.Use Sep B W τ Dm)
    (hmk : ∀ a i, Fam l w D (𝔏.mkf a i) 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ) (hu : ∀ a, (𝔏.u a).length ≤ m) (hθ : ∑ a, ‖𝔏.θ a‖ ≤ Θ) (hF : ‖𝔏.F‖ ^ 2 ≤ Φ * w)
    (S1 : ∀ s ∈ S, 4 * K ≤ s) (hU : ∀ g s c, Ac g s c → 𝔏.Use g s c) :
    ∑ g, ∑ s ∈ S, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K s)))‖ ^ 2 ≤
      ((5 * K : ℕ) : ℝ) * (Θ ^ 2 * (2 * vwD D (m + 1) ^ 2 * Φ)) * w := by
  obtain ⟨Sep, BΦ, WΦ, τ, Dm, hS⟩ := hS
  have hvb := varB_73 (Use := 𝔏.Use) hw hD 𝔏.hΦ 𝔏.θ hmk hS hu 𝔏.F
  have h1 : ∑ g, ∑ k : S, ‖Cu 𝔏.d l w k.1 {c | 𝔏.Use g k.1 c} (𝔏.rlO (fun _ => 𝔏.F) g k.1 - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K k.1)))‖ ^ 2 ≤
      ((5 * K : ℕ) : ℝ) * ((∑ a, ‖𝔏.θ a‖) ^ 2 * (2 * (vwD D (m + 1) * ‖𝔏.F‖) ^ 2)) :=
    hvb S (fun k => (stdS K).ub (stdB K k.1)) (fun k => k.1) (5 * K) (by omega) (fun k => Sec7.ub_le hK (S1 k.1 k.2)) (fz_ov hK S1)
  have h0 : 0 ≤ ∑ a, ‖𝔏.θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h2 : (∑ a, ‖𝔏.θ a‖) ^ 2 * (2 * (vwD D (m + 1) * ‖𝔏.F‖) ^ 2) ≤ Θ ^ 2 * (2 * vwD D (m + 1) ^ 2 * Φ) * w := by
    have h3 := pow_le_pow_left₀ h0 hθ 2
    have h4 : 2 * (vwD D (m + 1) * ‖𝔏.F‖) ^ 2 ≤ 2 * vwD D (m + 1) ^ 2 * (Φ * w) := by
      have h5 : (0 : ℝ) ≤ 2 * vwD D (m + 1) ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
      calc 2 * (vwD D (m + 1) * ‖𝔏.F‖) ^ 2 = 2 * vwD D (m + 1) ^ 2 * ‖𝔏.F‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hF h5
    refine (mul_le_mul h3 h4 (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  refine le_trans (sum_le_sum fun g _ => ?_) (h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (le_of_eq (by ring))))
  rw [← Finset.sum_coe_sort S fun s => ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K s)))‖ ^ 2]
  exact sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (cu_mono k.1 (fun x _ hx => hU g k.1 _ hx) _) 2

/-- **The frozen output vanishes** on a cell where no matched mask of its ancestor is present. -/
theorem fz_zero (hw : 0 < w) (U : ℕ → LV 𝔏.d l w) (g : 𝒢) {n s : ℕ} {c : ℤ} (hn : n ≤ s)
    (h : pads 𝔏.bm g n (gi l w n (lpt l w s c)) = ∅) : RR (cS_meas l w s c) (𝔏.rlO U g n) = 0 := by
  obtain ⟨β, _, h2⟩ := zfr_cell hw 𝔏.hΦ 𝔏.θ 𝔏.bm 𝔏.mkf 𝔏.u (U n) g (n := n) (h := s) (c₀ := gi l w n (lpt l w s c)) (c := c) fun x _ hx =>
    gi_coarse hw hn (hx.trans (gi_lpt hw s c).symm)
  refine h2.trans ?_
  rw [h]
  exact sum_empty

/-- **The whole outputs at invisible uses.** -/
theorem inv_bud (hw : 0 < w) {D Θ Φ : ℝ} {m K : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    (hS : ∃ (Sep : ℕ → Fin 𝔏.d → Fin 𝔏.d → Prop) (B W τ Dm : ℝ), ∀ a, Sepd l w 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ (𝔏.bm a) 𝔏.Use Sep B W τ Dm)
    (hmk : ∀ a i, Fam l w D (𝔏.mkf a i) 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ) (hu : ∀ a, (𝔏.u a).length ≤ m) (hθ : ∑ a, ‖𝔏.θ a‖ ≤ Θ) (hF : ‖𝔏.F‖ ^ 2 ≤ Φ * w)
    (S1 : ∀ s ∈ S, 4 * K ≤ s) (hU : ∀ g s c, Ac g s c → 𝔏.Use g s c)
    (hinv : ∀ g s c, Ac g s c → pads 𝔏.bm g ((stdS K).ub (stdB K s)) (gi l w ((stdS K).ub (stdB K s)) (lpt l w s c)) = ∅) :
    ∑ g, ∑ s ∈ S, ∫⁻ y, ‖𝔏.rlP (fun _ => 𝔏.F) S Ac g s y‖ₑ ^ 2 ≤
      ENNReal.ofReal (((5 * K : ℕ) : ℝ) * (Θ ^ 2 * (2 * vwD D (m + 1) ^ 2 * Φ)) * w) := by
  have h1 : ∀ g, ∀ s ∈ S, ∫⁻ y, ‖𝔏.rlP (fun _ => 𝔏.F) S Ac g s y‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K s)))‖ ^ 2) := by
    intro g s hs
    obtain ⟨n, hn⟩ : ∃ n, n = (stdS K).ub (stdB K s) := ⟨_, rfl⟩
    have hns : n ≤ s := by
      rw [hn]
      exact Sec7.ub_le hK (S1 s hs)
    rw [← hn]
    -- the frozen output vanishes almost everywhere on the actual cells
    have k0 : ∀ c : ℤ, ∀ᵐ y ∂(volume : Measure ℝ), Ac g s c → gi l w s y = c → Near.ph (𝔏.rlO (fun _ => 𝔏.F) g n) y = 0 := by
      intro c
      by_cases hc : Ac g s c
      · have k1 := fz_zero (𝔏 := 𝔏) hw (fun _ => 𝔏.F) g hns (by
          have := hinv g s c hc
          rw [← hn] at this
          exact this)
        filter_upwards [ph_rr (cS_meas l w s c) (𝔏.rlO (fun _ => 𝔏.F) g n), ph_zero_ae 𝔏.d l w] with y a1 a2 _ hy
        rw [← a1 hy, k1]
        exact a2
      · exact Filter.Eventually.of_forall fun y h => absurd h hc
    refine le_trans (lintegral_mono_ae ?_) (Near.ph_sq _)
    filter_upwards [Near.ph_cut s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g n), ae_all_iff.2 k0,
      Near.ph_sub (𝔏.rlO (fun _ => 𝔏.F) g s) (𝔏.rlO (fun _ => 𝔏.F) g n)] with y a1 a2 a3
    by_cases h : s ∈ S ∧ Ac g s (gi l w s y)
    · have e : 𝔏.rlP (fun _ => 𝔏.F) S Ac g s y = Near.ph (𝔏.rlO (fun _ => 𝔏.F) g s) y := if_pos h
      rw [e, a1 h.2, a3, a2 _ h.2 rfl, sub_zero]
    · have e : 𝔏.rlP (fun _ => 𝔏.F) S Ac g s y = 0 := if_neg h
      rw [e, enorm_zero, zero_pow two_ne_zero]
      exact bot_le
  refine (sum_le_sum fun g _ => sum_le_sum fun s hs => h1 g s hs).trans ?_
  have e : ∑ g, ∑ s ∈ S, ENNReal.ofReal (‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K s)))‖ ^ 2) =
      ENNReal.ofReal (∑ g, ∑ s ∈ S, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO (fun _ => 𝔏.F) g s - 𝔏.rlO (fun _ => 𝔏.F) g ((stdS K).ub (stdB K s)))‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun g _ => sum_nonneg fun s _ => sq_nonneg _]
    exact sum_congr rfl fun g _ => (ENNReal.ofReal_sum_of_nonneg fun s _ => sq_nonneg _).symm
  rw [e]
  exact ENNReal.ofReal_le_ofReal (fz_loc hw hK hD hS hmk hu hθ hF S1 hU)

end Freeze

/-! ### Four sides -/

section Four

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}

/-- **Uses at which all four whole outputs are sides.** -/
theorem inv_spl {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ} (hP : ∀ k, PSide S (P k)) {E : ℝ} {m : ℝ≥0∞} (hE0 : 0 < E)
    (hE : ∀ k, ∑ g, ∑ s ∈ S, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1))
    (hW : ∀ k g s c, s ∈ S → Ac g s c → ∀ y, gi (cellLeft L Rt) (L.scale Rt.1) s y = c → P k g s y = V k g s y)
    (hm : ∀ k g, ∀ I ∈ useC L Rt S Ac g, s1 L (V k g (dpt Rt I)) I ≤ m) {c0 C0 q : ℝ} (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 / 3 ≤ q)
    {wt : GridCell → ℝ → ℝ → ℂ} (hw : ∀ g, ∀ I ∈ useC L Rt S Ac g, AdmissibleKernel L I c0 C0 (wt I)) {t : ℝ≥0∞} (ht : t ≠ 0 ∧ t ≠ ⊤) :
    ∃ 𝒟 : Finset GridCell, ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ 3 * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
      Spl L 𝒟 (univ.biUnion (useC L Rt S Ac)) q (gsm (useC L Rt S Ac) fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
        fun k => V k g (dpt Rt I)) 0 (cost3 q t (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ))
          (ENNReal.ofReal E) (ENNReal.ofReal E) (ENNReal.ofReal E) * ENNReal.ofReal (L.scale Rt.1)) := by
  have hEn : ENNReal.ofReal E ≠ 0 ∧ ENNReal.ofReal E ≠ ⊤ := ⟨(ENNReal.ofReal_pos.2 hE0).ne', ENNReal.ofReal_ne_top⟩
  have hPf : ∀ k g s, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≠ ⊤ := fun k => sdP_fin (hP k) (hE k) ENNReal.ofReal_ne_top
  -- on the cells of the uses the side is the whole output
  have hcell : ∀ k g, ∀ I ∈ useC L Rt S Ac g, ∀ y ∈ cellInterval L I, V k g (dpt Rt I) y = sdC L Rt (P k) g I y := by
    intro k g I hI y hy
    obtain ⟨s, hs, c, _, hA, rfl⟩ := mem_useC.1 hI
    unfold sdC
    rw [Set.indicator_of_mem hy, dpt_cel]
    exact (hW k g s c hs hA y ((cel_iff L Rt s c y).1 hy)).symm
  have hmS : ∀ g, ∀ I ∈ useC L Rt S Ac g, ∀ k, s1 L (sdC L Rt (P k) g I) I ≤ m := fun g I hI k =>
    le_trans (le_of_eq (s1_loc L (hcell k g I hI)).symm) (hm k g I hI)
  obtain ⟨𝒟, _, a2, a3⟩ := tri_spl (use_below (L := L) (Rt := Rt) (S := S) (Ac := Ac)) hq (tri_slot (Rt := Rt) hc0 hC0 hw
    (S := fun g I k => sdC L Rt (P k) g I) (V := fun g I k => sdC L Rt (P k) g I)
    (fun g I k => sdC_ok (hP k) (hPf k) g I) (fun g I k => sdC_ok (hP k) (hPf k) g I) hmS (fun k => side_Bud hE0.le (hE k)) 3) hEn hEn hEn ht
  refine ⟨𝒟, a2, spl_congr (fun I _ => gsm_congr (fun g I hI => ?_) I) a3⟩
  refine form_loc hc0 (hw g I hI) _ fun k y hy => ?_
  have e : tr4 3 (fun k => sdC L Rt (P k) g I) (fun k => sdC L Rt (P k) g I) k = sdC L Rt (P k) g I := ite_self _
  exact (hcell k g I hI y hy).trans (congrFun e y).symm

end Four

/-! ### Stopped cells -/

section Stops

variable {L : GridLattice} {Q : GridCell}

/-- **A splitting with cuts as an estimate outside stopped cells.** -/
theorem spl_stop {U 𝒟 : Finset GridCell} {q e : ℝ} {Z : GridCell → ℂ} {Ab Pw : ℝ≥0∞} {η : ℝ≥0∞} (hq : 0 < q) (hq1 : q ≤ 1) (h : Spl L 𝒟 U q Z Ab Pw)
    (hU : ∀ I ∈ U, cellInterval L I ⊆ cellInterval L Q) (hD : ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ ENNReal.ofReal (e * L.scale Q.1)) (he0 : 0 ≤ e)
    (he : e < 1) (T : Finset GridCell) (hT : T ⊆ U) :
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ e * L.scale Q.1 ∧
      ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ Ab + η ^ (1 - q) * Pw := by
  obtain ⟨St, t1, t2, t3⟩ := cut_set (Q := Q) (e := 0) le_rfl he0 (by linarith) T (fun I hI => hU I (hT hI)) (E₀ := ∅) (by
    rw [measure_empty]
    exact bot_le) 𝒟 hD
  rw [zero_add] at t2
  refine ⟨St, t1, t2, ?_⟩
  have hs : offS L T St ⊆ U := (filter_subset _ _).trans hT
  have hfinal := Near.cell_total hq hq1 (∅ : Finset (Fin 4)) (Z := Z) (Zs := Z) (Zc := fun _ _ => 0) (Bc := fun _ => 0) (Ze := fun _ => 0) (Er := 0)
    (η := η) hs (fun I hI => (t3 I (mem_filter.1 hI).1 (mem_filter.1 hI).2).2) (fun I _ => by
      rw [sum_empty]
      exact ((add_zero _).trans (zero_add _)).symm) h (fun o ho => absurd ho (notMem_empty o)) (le_of_eq (sum_eq_zero fun I _ => by
      show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ = 0
      rw [enorm_zero, mul_zero]))
  refine hfinal.trans (le_of_eq ?_)
  rw [sum_empty, zero_add, add_zero]

/-- **An estimate on the cells of the uses is an estimate on all cells**: the sums over the groups vanish elsewhere. -/
theorem stop_all {𝒢 : Type*} [Fintype 𝒢] {U : 𝒢 → Finset GridCell} {z : 𝒢 → GridCell → ℂ} {η B : ℝ≥0∞} (T St : Finset GridCell)
    (h : ∑ I ∈ offS L (T ∩ univ.biUnion U) St, ENNReal.ofReal (L.scale I.1) * min η ‖gsm U z I‖ₑ ≤ B) :
    ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min η ‖gsm U z I‖ₑ ≤ B := by
  refine le_trans (le_of_eq (sum_subset (fun I hI => ?_) fun I hI hn => ?_).symm) h
  · obtain ⟨h1, h2⟩ := mem_filter.1 hI
    exact mem_filter.2 ⟨(mem_inter.1 h1).1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hI
    have h3 : gsm U z I = 0 := by
      refine sum_eq_zero fun g _ => if_neg fun hg => hn ?_
      exact mem_filter.2 ⟨mem_inter.2 ⟨h1, mem_biUnion.2 ⟨g, mem_univ g, hg⟩⟩, h2⟩
    rw [h3, enorm_zero, min_eq_right zero_le, mul_zero]

/-- **The cells of depth less than `n` below the root**, estimated trivially. -/
theorem shallow {T : Finset GridCell} (hT : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L Q) {n : ℕ} (hn : ∀ I ∈ T, I.1 < Q.1 + n) (Z : GridCell → ℂ) (η : ℝ≥0∞) :
    ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ n * η * ENNReal.ofReal (L.scale Q.1) := by
  have h1 := depth_len (T := T) (J := Q) (d₀ := Q.1) (K := n) (fun I hI => ⟨Sec10.depth_le (hT I hI), hn I hI⟩) hT
  calc ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * η :=
        sum_le_sum fun I _ => mul_le_mul_right (min_le_left _ _) _
    _ = (∑ I ∈ T, ENNReal.ofReal (L.scale I.1)) * η := (sum_mul _ _ _).symm
    _ ≤ n * ENNReal.ofReal (L.scale Q.1) * η := mul_le_mul_left h1 _
    _ = n * η * ENNReal.ofReal (L.scale Q.1) := by ring

end Stops

end

end TrilinearHilbert.Manuscript.Core

/-!
# The whole outputs of an attempt

* `lcR` — the localized outputs of a slot without the two root projections of a basic argument; **`lr_out`** — their vectors at a use;
* `atR`, `roU` — the localization and the inputs of a rolling slot; `roU_ph`;
* `roU_sum`, `roU_cell` — the budget and the size of the inputs of a rolling slot;
* `atR_sepd`, `atR_th`, `atR_mk`, `atR_bm`, `atR_use` — the conditions of `msrc_leaf` for the localization of a rolling slot;
* `vA` — the whole outputs of the four slots;
* **`part_eq`** — the contribution of a leaf at a cell of the attempt, as a sum over the refined groups active there;
* `vis`, **`part_split`** — the visible and the invisible uses, and the contribution of the leaf as two sums over groups.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg jj)
open Side (Sepd Cu)
open TagGraph (TagT)
open VonNeumann (nrm)
open LocalFit (ca cr cr_pos)
open Decomposition (ν0)
open Near (Ok2 cel cel_iff dpt dpt_cel ph ph_ok gsm)
open Sec6 (BCol Ky Vy Vx TreeP ret dL nV)
open Sec7 (emt glu Grow Gz Gc Czg CrtZ AcZ cB bG wG msk Crt gat gat_inh cz_step gz_sepd pad pad_lt jj_le bmG mkG twd uu lcG rtA leaf_ref acz_uniq mtG attz_glob)
open Sec10 (SegSet wo wT dw wo_app wW wW_eq ca_below rl arg Hs ca_wo cr_wo index_range adm_cell)
open Modes (Zfr pads lpt gi_lpt)
open scoped Classical ENNReal

noncomputable section

/-! ### The localization of a rolling slot -/

section Rolling

variable {H : ℕ} {Z : ℝ} {B : BCol 5 H Z} {T : TreeP} {b Dm : ℕ} {x y : Fin T.d → Vx b Dm → ℕ}
  {a r : ℝ} {W : List Bool → ℝ → ℝ → ℂ} {z : List Bool → Fin 4 → Catalog.Vec (Ky 5 H Z ⊕ ℕ)} {Act : Set (List Bool)} {P : ℕ}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * H) → TagT))}

/-- A numbering of the choices of pads. -/
def eA (𝒜 : Type*) [Fintype 𝒜] : Fin (Fintype.card 𝒜) ≃ 𝒜 := (Fintype.equivFin 𝒜).symm

/-- **The localized outputs of a slot without root projections**; the input is the one of the depth. -/
def lcR (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) (N b' c : ℕ) (lf : Leaf) (i : Fin 4) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ)
    (pk : 𝒜 → List ℕ) : LocIn a r (Gz T H N b' c) :=
  Sec7.locG Gr N b' c i (jj lf i) (nA := Fintype.card 𝒜) (fun q => θ (eA 𝒜 q)) (fun q => pk (eA 𝒜 q))
    (fun q => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk (eA 𝒜 q))) (fun _ => uu 0 (twd (ℕ × GroupData) lf i)) 0

/-- **The vectors of the outputs at a use.** -/
theorem lr_out (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) {N h b' c : ℕ} (hN : h ≤ N) {m : ℤ}
    (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (lf : Leaf) (i : Fin 4) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ) (pk : 𝒜 → List ℕ)
    (U : ℕ → LV (Sec7.gd (BCol.dat B T x y a r W z Act P) cat N) a r) {G : Gz T H N b' c} (hC : Czg G (wd h m)) :
    Sec7.UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m ((lcR Gr N b' c lf i θ pk).rlO U G h) =
      Sec7.UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m (Zfr (Sec7.hG Gr N) θ
        (fun a' => bmG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a'))
        (fun _ => uu 0 (twd (ℕ × GroupData) lf i)) (U h) G.1.1 h) := by
  have s1 := Sec7.zfr_equiv (Sec7.hG Gr N) (eA 𝒜) θ
    (fun a' (G : Gz T H N b' c) => gat (Czg G) N (msk (BCol.dat B T x y a r W z Act P) cat N i (.ball G.1.1 (jj lf i)) (pad (pk a') 0)))
    (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (fun _ => uu 0 (twd (ℕ × GroupData) lf i)) (U h) G h
  have s2 := Sec7.ug_zgat Gr hN hm (fun G : Gz T H N b' c => Czg G) hC i (fun G => .ball G.1.1 (jj lf i)) (fun a' : 𝒜 => pad (pk a') 0) θ
    (fun a' => mkG (BCol.dat B T x y a r W z Act P) cat N lf i (pk a')) (fun _ => uu 0 (twd (ℕ × GroupData) lf i)) (U h)
  exact (congrArg (Sec7.UG (BCol.dat B T x y a r W z Act P) cat Gr.hr N h m) s1).trans s2

variable (Gr : Grow (BCol.dat B T x y a r W z Act P) cat (cB 5 H)) {N b' c : ℕ} {lf : Leaf} {i : Fin 4} {𝒜 : Type*} [Fintype 𝒜] {θ : 𝒜 → ℂ}
  {pk : 𝒜 → List ℕ}

theorem lcR_sepd (h1 : ∀ a', (pk a').length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk a', q < P)
    (hsep : ∃ (Sep : ℕ → Fin (Sec7.gd (BCol.dat B T x y a r W z Act P) cat N) → Fin (Sec7.gd (BCol.dat B T x y a r W z Act P) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' c) a r (bG (BCol.dat B T x y a r W z Act P) cat N)
        (Sec7.fG (BCol.dat B T x y a r W z Act P) cat N) (wG (BCol.dat B T x y a r W z Act P) cat N)
        (fun Γ => msk (BCol.dat B T x y a r W z Act P) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (BCol.dat B T x y a r W z Act P) Γ.1) Sep BΦ W' τ M₀) :
    ∃ (Sep : ℕ → Fin (lcR Gr N b' c lf i θ pk).d → Fin (lcR Gr N b' c lf i θ pk).d → Prop) (B₁ W₁ τ Dr : ℝ), ∀ q,
      Sepd a r (lcR Gr N b' c lf i θ pk).birthΦ (lcR Gr N b' c lf i θ pk).φΦ (lcR Gr N b' c lf i θ pk).αΦ ((lcR Gr N b' c lf i θ pk).bm q)
        (lcR Gr N b' c lf i θ pk).Use Sep B₁ W₁ τ Dr := by
  obtain ⟨Sep, BΦ, W', τ, M₀, hS⟩ := hsep
  refine ⟨Sep, BΦ, W', τ, M₀, fun q => ?_⟩
  exact gz_sepd (T := T) (H := H) (N := N) Gr.hr (bm := fun Γ => msk (BCol.dat B T x y a r W z Act P) cat N i (.ball Γ.1 (jj lf i)) (pad (pk (eA 𝒜 q)) 0))
    (hS (jj_le lf i) (pad_lt (h1 (eA 𝒜 q)) 0 (Nat.succ_pos _)))

theorem lcR_th {Θ : ℝ} (h2 : ∑ a', ‖θ a'‖ ≤ Θ) : ∑ q, ‖(lcR Gr N b' c lf i θ pk).θ q‖ ≤ Θ :=
  (le_of_eq (Equiv.sum_comp (eA 𝒜) fun a' => ‖θ a'‖)).trans h2

theorem lcR_bm (q : Fin (lcR Gr N b' c lf i θ pk).nA) (G : Gz T H N b' c) (h : ℕ) (m : ℤ) :
    (lcR Gr N b' c lf i θ pk).bm q G h (m / 2) ⊆ (lcR Gr N b' c lf i θ pk).bm q G (h + 1) m :=
  gat_inh (cz_step _ _) N (Sec7.msk_inh Gr N i (.ball G.1.1 (jj lf i)) (pad (pk (eA 𝒜 q)) 0)) h m

theorem lcR_mk (q : Fin (lcR Gr N b' c lf i θ pk).nA) (j h : ℕ) (m : ℤ) :
    (lcR Gr N b' c lf i θ pk).mkf q j h (m / 2) ⊆ (lcR Gr N b' c lf i θ pk).mkf q j (h + 1) m := Sec7.msk_inh Gr N i _ _ h m

end Rolling

/-! ### The slots of an attempt -/

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
  {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

/-- The localization of the slot `s` of an attempt, if it is rolling. -/
abbrev atR (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N b' c : ℕ) (lf : Leaf) (s : Fin 4) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ)
    (pk : 𝒜 → List ℕ) : LocIn (cellLeft L Q) (L.scale Q.1) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' c) :=
  lcR (B := atB hs Q) (T := atT P Hed Kd hs Q hd) (x := X₁) (y := X₂) (a := cellLeft L Q) (r := L.scale Q.1) (W := wW L Q S w)
    (z := Sec10.attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (Act := ret (wT L S Q) 𝒟) (P := P) Gr N b' c lf s θ pk

/-- **The inputs of a rolling slot** by depth, with no private coordinates. -/
def roU (L : GridLattice) (V Q : GridCell) (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ → ℂ) (G : Set (List Bool)) (M M' : Fin 4 → List Bool → List (ℝ → ℂ))
    (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (p : Fin 3) (d : ℕ) (s : Fin 4) (h : ℕ) : LV d (cellLeft L Q) (L.scale Q.1) :=
  emt d (cellLeft L Q) (L.scale Q.1) (glu (cellLeft L Q) (L.scale Q.1) h fun u =>
    arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q))

include hs in
/-- The budget of the inputs of a rolling slot. -/
theorem roU_sum (hQ : cellInterval L Q ⊆ cellInterval L V) (hGQ : wo L V Q ∈ G) {s : Fin 4} (hr : rl p (σ.symm s)) (d : ℕ) (Sd : Finset ℕ) (A : ℕ → Set ℤ) :
    ∑ h ∈ Sd, ‖Cu d (cellLeft L Q) (L.scale Q.1) h (A h) (roU L V Q σ f G M M' L₂ L₃ K p d s h)‖ ^ 2 ≤ K * L.scale Q.1 :=
  att_roll hs hr hQ hGQ Sd A d

include hs in
/-- The size of the inputs of a rolling slot at a use. -/
theorem roU_cell (hQ : cellInterval L Q ⊆ cellInterval L V) {s : Fin 4} (hr : rl p (σ.symm s)) (d : ℕ) {h : ℕ} {m : ℤ}
    (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (hG : wd h m ++ wo L V Q ∈ G) :
    ‖Cu d (cellLeft L Q) (L.scale Q.1) h {m} (roU L V Q σ f G M M' L₂ L₃ K p d s h)‖ ^ 2 ≤ 4 * gs (L.scale Q.1) h := by
  refine roll_sup (L.scale_pos Q.1) (fun u => Sec7.roll_mem hs hr _ _ _) h hm d ?_
  obtain ⟨g1, g2⟩ := ca_below hQ (wd h m)
  have k := att_roll_two hs hr hG
  unfold LocalFit.nw at k ⊢
  rw [g1, g2]
  exact k

/-- **The whole outputs of the four slots** for the refined groups. -/
def vA (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N b' : ℕ) (lf : Leaf) {𝒜 : Fin 4 → Type*} [∀ i, Fintype (𝒜 i)]
    (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ) (s : Fin 4) (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (h : ℕ) :
    LV (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (cellLeft L Q) (L.scale Q.1) :=
  if rl p (σ.symm s) then (atR Gr N b' lf.col lf s (θ s) (pk s)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ s) Γ h else atV Gr N b' lf.col lf s (θ s) (pk s) Γ h

/-- The number of the groups of a tag. -/
abbrev nb (d1 m₀ K : ℕ) : ℕ := dL d1 (Hs m₀ K) + nV (Hs m₀ K) + 2

/-- **The contribution of a leaf at a cell of the attempt.** -/
theorem part_eq (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hQ : cellInterval L Q ⊆ cellInterval L V) (hSS : S ⊆ S₀) (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q)
    (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (hbad : ∀ u ∈ ret (wT L S Q) 𝒟, ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u) {N : ℕ}
    {I : GridCell} (hI : I ∈ S) (hr : wo L Q I ∈ ret (wT L S Q) 𝒟) (hN : dw Q I ≤ N) (lf : Leaf) {𝒜 : Fin 4 → Type*} [∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ}
    {pk : ∀ i, 𝒜 i → List ℕ} (h1 : ∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P)
    (h3 : ∀ i (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ i a • Catalog.act Pr (Sec7.zw w' (pk i a)) x) :
    (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).part (wo L Q I) (cat (wo L Q I)) lf =
      ∑ Γ ∈ univ.filter (fun Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N (nb d1 m₀ K) lf.col =>
          AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I))),
        fourLinearLocalForm (L.scale I.1) (w I) fun s => ph (vA Gr N (nb d1 m₀ K) lf θ pk s Γ (dw Q I)) := by
  have hIQ := hSQ I hI
  have hm : gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I) ∈ Finset.Ico (0 : ℤ) (2 ^ dw Q I) := Finset.mem_Ico.2 (index_range hIQ)
  have hword : wd (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I)) ++ wo L V Q ∈ G := Sec7.att_word hs hQ hSS hSQ hr
  have hW : VonNeumann.Admissible (ca (cellLeft L Q) (L.scale Q.1) (wo L Q I)) (cr (L.scale Q.1) (wo L Q I)) (Sec10.DK C0) (wW L Q S w (wo L Q I)) := by
    rw [ca_wo hIQ, cr_wo hIQ, wW_eq hSQ hI]
    exact adm_cell hc0 hC0 (hs.adm I (hSS hI))
  have hvl : ∀ u, ((atB hs Q).vl u).length ≤ nV (Hs m₀ K) := fun u =>
    (BCol.vl_len _ fun i => (Sec10.lsT_len hs.data.e₂ hs.data.e₃ (σ.symm i) (u ++ wo L V Q)).le.trans
      (hs.data.len (σ.symm i) (u ++ wo L V Q))).trans (Nat.le_succ _)
  have hF := fun s => attz_glob hs hQ hd p X₁ X₂ 𝒟 Gr hN hm hword s
  have k := leaf_ref (B := atB hs Q) (T := atT P Hed Kd hs Q hd) (x := X₁) (y := X₂) (a := cellLeft L Q) (r := L.scale Q.1) (W := wW L Q S w)
    (z := Sec10.attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (Act := ret (wT L S Q) 𝒟) (P := P) Gr rfl (Sec7.att_size hs d1) hvl hN hm hr
    (hbad _ hr) (D₀ := Sec10.DK C0) hW lf h1 h3 (fun s => rtA Gr N s (rl p (σ.symm s)) (f (σ.symm s))
      (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q)) (dw Q I)) hF
    (fun s Γ => vA Gr N (nb d1 m₀ K) lf θ pk s Γ (dw Q I)) (fun s Γ hC => by
      by_cases hrl : rl p (σ.symm s)
      · have e1 : vA Gr N (nb d1 m₀ K) lf θ pk s Γ (dw Q I) =
            (atR Gr N (nb d1 m₀ K) lf.col lf s (θ s) (pk s)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ s) Γ (dw Q I) := if_pos hrl
        have e2 : rtA Gr N s (rl p (σ.symm s)) (f (σ.symm s)) (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q)) (dw Q I) =
            roU L V Q σ f G M M' L₂ L₃ K p _ s (dw Q I) := if_pos hrl
        rw [e1, e2]
        exact lr_out Gr hN hm lf s (θ s) (pk s) (roU L V Q σ f G M M' L₂ L₃ K p _ s) hC
      · have e1 : vA Gr N (nb d1 m₀ K) lf θ pk s Γ (dw Q I) = atV Gr N (nb d1 m₀ K) lf.col lf s (θ s) (pk s) Γ (dw Q I) := if_neg hrl
        have e2 : rtA Gr N s (rl p (σ.symm s)) (f (σ.symm s)) (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q)) (dw Q I) =
            xsF (Sec7.hG Gr N) (atM P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N s) (emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm s))) (dw Q I) := if_neg hrl
        rw [e1, e2]
        exact Sec7.lc_out Gr hN hm lf s (θ s) (pk s) (emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm s))) hC)
  refine Eq.trans k (sum_congr rfl fun Γ _ => ?_)
  rw [← HI_eq_fourLinear]
  show LocalForm.HI (cr (L.scale Q.1) (wo L Q I)) (wW L Q S w (wo L Q I)) _ = _
  rw [cr_wo hIQ, wW_eq hSQ hI]
  rfl

/-! ### Visible and invisible uses -/

/-- **A use is visible** if some matched mask of the frozen cell of its block is present. -/
def vis (P Hed Kd : ℕ) (S : Finset GridCell) (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (Q : GridCell)
    (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3) (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    (cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))) (N b' : ℕ) (lf : Leaf) (Kb : ℕ)
    (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (h : ℕ) (m : ℤ) : Prop :=
  ∃ j : Fin 4, (mtG (atB hs Q) X₁ X₂ (cellLeft L Q) (L.scale Q.1) (wW L Q S w) (Sec10.attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p)
    (ret (wT L S Q) 𝒟) P cat N b' lf.col j (jj lf j) Γ ((stdS Kb).ub (stdB Kb h))
      (gi (cellLeft L Q) (L.scale Q.1) ((stdS Kb).ub (stdB Kb h)) (lpt (cellLeft L Q) (L.scale Q.1) h m))).Nonempty

/-- The uses of the leaf in the depths `Sd`, the visible ones (`o` true) or the invisible ones. -/
def acO (P Hed Kd : ℕ) (S : Finset GridCell) (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (Q : GridCell)
    (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3) (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    (cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))) (N b' : ℕ) (lf : Leaf) (Kb : ℕ) (Sd : Finset ℕ) (o : Bool)
    (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (h : ℕ) (m : ℤ) : Prop :=
  h ∈ Sd ∧ AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ h m ∧ (vis P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Γ h m ↔ o = true)

/-- **The contribution of the leaf as a sum over visible and invisible uses.** -/
theorem part_split {N b' Kb : ℕ} {lf : Leaf} {Sd : Finset ℕ} {I : GridCell} (hIQ : cellInterval L I ⊆ cellInterval L Q) (hI : dw Q I ∈ Sd)
    (z : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → GridCell → ℂ) :
    ∑ Γ ∈ univ.filter (fun Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col =>
        AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I))), z Γ I =
      gsm (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Sd true)) z I +
        gsm (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Sd false)) z I := by
  have hm : gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I) ∈ Finset.Ico (0 : ℤ) (2 ^ dw Q I) := Finset.mem_Ico.2 (index_range hIQ)
  have hcel : cel L Q (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I)) = I := by
    obtain ⟨h1, h2⟩ := wo_cel (L := L) (Q := Q) hm
    exact Sec10.wo_inj h1 hIQ h2
  have key : ∀ (o : Bool) Γ, I ∈ useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Sd o) Γ ↔
      AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I)) ∧
        (vis P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I)) ↔ o = true) := by
    intro o Γ
    constructor
    · intro h
      obtain ⟨s, _, c, _, hA, e⟩ := mem_useC.1 h
      obtain ⟨e1, e2⟩ := cel_inj (e.trans hcel.symm)
      rw [← e2, ← e1]
      exact hA.2
    · intro h
      exact mem_useC.2 ⟨_, hI, _, hm, ⟨hI, h.1, h.2⟩, hcel⟩
  rw [sum_filter]
  unfold gsm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun Γ _ => ?_
  by_cases hA : AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I))
  · rw [if_pos hA]
    by_cases hv : vis P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf Kb Γ (dw Q I) (gi (cellLeft L Q) (L.scale Q.1) (dw Q I) (cellLeft L I))
    · rw [if_pos ((key true Γ).2 ⟨hA, iff_of_true hv rfl⟩), if_neg fun h => Bool.false_ne_true (((key false Γ).1 h).2.1 hv), add_zero]
    · rw [if_neg fun h => hv (((key true Γ).1 h).2.2 rfl), if_pos ((key false Γ).2 ⟨hA, iff_of_false hv Bool.false_ne_true⟩), zero_add]
  · rw [if_neg hA, if_neg fun h => hA ((key true Γ).1 h).1, if_neg fun h => hA ((key false Γ).1 h).1, add_zero]

end Attempt

end

end TrilinearHilbert.Manuscript.Core

/-!
# The square budgets of the sides at their uses

* `bU_sum` — the sum over the groups, the blocks and the uses of a block as a sum over the actual depths and cells;
* **`uen_roll`** — the condition `UEn` of Proposition 7.5 for a rolling slot;
* **`uen_basic`** — the condition `UEn` for the sides of a basic slot;
* `off_real` — the energy of the errors of the lifts as a real number.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Side (Sepd Cu uS uS_meas VarB SideC Blocks Ov)
open Near (Ok2 cel dpt dpt_cel)
open Sec7 (emt)
open scoped Classical ENNReal

noncomputable section

section Sums

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {K nB : ℕ}

/-- **The uses of all blocks**, by depth and cell. -/
theorem bU_sum (f : 𝒢 × Fin nB → GridCell → ℝ) : ∑ p : 𝒢 × Fin nB, ∑ I ∈ bU L Rt S Ac K p, f p I =
    ∑ g, ∑ s ∈ S, ∑ c ∈ (Finset.Ico (0 : ℤ) (2 ^ s)).filter (fun c => Ac g s c), ∑ i : Fin nB, if stdB K s = i then f (g, i) (cel L Rt s c) else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  have h1 : ∀ i : Fin nB, ∑ I ∈ bU L Rt S Ac K (g, i), f (g, i) I = ∑ I ∈ useC L Rt S Ac g, if stdB K (dpt Rt I) = i then f (g, i) I else 0 := fun i =>
    sum_filter _ _
  rw [sum_congr rfl fun i _ => h1 i, sum_comm]
  unfold useC
  rw [sum_biUnion]
  · refine sum_congr rfl fun s _ => ?_
    rw [sum_image fun c _ c' _ h => (cel_inj h).2]
    refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
    rw [dpt_cel]
  · intro s _ s' _ hne
    refine disjoint_left.2 fun I h2 h3 => hne ?_
    obtain ⟨c, _, e⟩ := mem_image.1 h2
    obtain ⟨c', _, e'⟩ := mem_image.1 h3
    exact (cel_inj (e.trans e'.symm)).1

/-- The condition `UEn` from a bound of the real sum. -/
theorem uen_of {d : ℕ} {F : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)} {B : ℝ}
    (h : ∑ g, ∑ s ∈ S, ∑ c ∈ (Finset.Ico (0 : ℤ) (2 ^ s)).filter (fun c => Ac g s c), ∑ i : Fin nB,
      (if stdB K s = i then ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} (F g i s)‖ ^ 2 else 0) ≤ B * L.scale Rt.1) : UEn Rt S Ac K F B := by
  have k := bU_sum (L := L) (Rt := Rt) (S := S) (Ac := Ac) (K := K) (nB := nB) fun p I => ‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I)
    {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2
  have e : ∑ p : 𝒢 × Fin nB, ∑ I ∈ bU L Rt S Ac K p, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I)
      {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2 ≤ B * L.scale Rt.1 := by
    refine (le_of_eq (k.trans ?_)).trans h
    refine sum_congr rfl fun g _ => sum_congr rfl fun s _ => sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
    show (if stdB K s = i then ‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt (cel L Rt s c))
      {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt (cel L Rt s c)) (cellLeft L (cel L Rt s c))} (F g i (dpt Rt (cel L Rt s c)))‖ ^ 2 else 0) = _
    rw [dpt_cel, (Near.cel_iff L Rt s c _).1 (left_mem L _)]
  unfold UEn
  have e2 : ∀ p : 𝒢 × Fin nB, ∑ I ∈ bU L Rt S Ac K p, ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I)
      {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2) = ENNReal.ofReal (∑ I ∈ bU L Rt S Ac K p,
        ‖Cu d (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) {gi (cellLeft L Rt) (L.scale Rt.1) (dpt Rt I) (cellLeft L I)} (F p.1 p.2 (dpt Rt I))‖ ^ 2) :=
    fun p => (ENNReal.ofReal_sum_of_nonneg fun I _ => sq_nonneg _).symm
  rw [sum_congr rfl fun p _ => e2 p, ← ENNReal.ofReal_sum_of_nonneg fun p _ => sum_nonneg fun I _ => sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal e

/-- One block index at most. -/
theorem blk_one (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : ∑ i : Fin nB, (if stdB K s = i then x else 0) ≤ x := by
  by_cases h : stdB K s < nB
  · rw [sum_eq_single (⟨stdB K s, h⟩ : Fin nB) (fun i _ hi => if_neg fun e => hi (Fin.ext e.symm)) fun h' => absurd (mem_univ _) h', if_pos rfl]
  · refine le_trans (le_of_eq (sum_eq_zero fun i _ => if_neg fun e => h ?_)) hx
    rw [e]
    exact i.2

/-- The energies on the cells of the uses of one depth. -/
theorem use_cells {d : ℕ} {l w : ℝ} {g : 𝒢} (s : ℕ) (T : Finset ℤ) (F : LV d l w) :
    ∑ c ∈ T.filter (fun c => Ac g s c), ‖Cu d l w s {c} F‖ ^ 2 ≤ ‖Cu d l w s {c | Ac g s c} F‖ ^ 2 := by
  rw [sum_filter]
  exact cu_cells s {c | Ac g s c} T F

/-- **A side which does not depend on the block**, in particular a rolling slot. -/
theorem uen_roll {d : ℕ} {F : 𝒢 → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)} {B : ℝ}
    (h : ∑ g, ∑ s ∈ S, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c | Ac g s c} (F g s)‖ ^ 2 ≤ B * L.scale Rt.1) :
    UEn Rt S Ac K (fun g (_ : Fin nB) s => F g s) B := by
  refine uen_of ((sum_le_sum fun g _ => sum_le_sum fun s _ => ?_).trans h)
  exact (sum_le_sum fun c _ => blk_one s (sq_nonneg _)).trans (use_cells s _ (F g s))

end Sums

/-! ### Basic slots -/

section Basic

variable {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ}
  {nB : ℕ} {S : Finset ℕ}

/-- **The sides of a basic slot.** -/
theorem uen_basic {𝔩 : LiftIn d' (cellLeft L Rt) (L.scale Rt.1) 𝒢} {H : 𝔦.Ok p X nB S} {j : Fin 4} {b : LBud} (LO : 𝔩.Ok H j b) {er : ℝ} (her : 0 ≤ er)
    (hEr : ∑ g, ∑ s ∈ S, 𝔩.off p.K 𝔦.Ac g s ≤ ENNReal.ofReal (er * L.scale Rt.1)) :
    UEn Rt S 𝔦.Ac p.K (sideV (nB := nB) 𝔩 H j) (2 * (eFz p b + p.K * (2 * (er + eSd p b)))) := by
  have hw := L.scale_pos Rt.1
  have hK := (Inp.K_facts H.O).1
  obtain ⟨A, hA⟩ : ∃ A : 𝒢 → ℕ → LV 𝔩.d (cellLeft L Rt) (L.scale Rt.1), A = fun g s => 𝔩.own g s - 𝔩.fz p.K g s := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : 𝒢 → ℕ → LV 𝔩.d (cellLeft L Rt) (L.scale Rt.1), E = fun g i => emt 𝔩.d (cellLeft L Rt) (L.scale Rt.1) (linF 𝔩 H j g i) := ⟨_, rfl⟩
  have a1 : ∑ g, ∑ s ∈ S, ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c | 𝔦.Ac g s c} (A g s)‖ ^ 2 ≤ eFz p b * L.scale Rt.1 := by
    rw [hA]
    exact fz_total LO
  have a2 : ∑ g, ∑ i : Fin nB, ‖E g i‖ ^ 2 ≤ 2 * (er * L.scale Rt.1 + eSd p b * L.scale Rt.1) := by
    rw [hE]
    exact lin_energy LO (mul_nonneg her hw.le) hEr
  -- one use
  have k1 : ∀ g s c, ∑ i : Fin nB, (if stdB p.K s = i then ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (sideV 𝔩 H j g i s)‖ ^ 2 else 0) ≤
      2 * (‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (A g s)‖ ^ 2 + ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (E g (stdB p.K s))‖ ^ 2) := by
    intro g s c
    refine (sum_le_sum fun i _ => ?_).trans (blk_one (K := p.K) (nB := nB) s (mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    by_cases h : stdB p.K s = i
    · rw [if_pos h, if_pos h]
      have e : sideV 𝔩 H j g i s = A g s + E g (stdB p.K s) := by
        rw [hA, hE]
        show (𝔩.own g s - 𝔩.own g ((stdS p.K).ub i)) + emt 𝔩.d _ _ (linF 𝔩 H j g i) = (𝔩.own g s - 𝔩.own g ((stdS p.K).ub (stdB p.K s))) + _
        rw [h]
      rw [e, map_add]
      have h2 := norm_add_le (Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (A g s)) (Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (E g (stdB p.K s)))
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (A g s)‖ - ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (E g (stdB p.K s))‖)]
    · rw [if_neg h, if_neg h]
  have hbk := stdB_ok hK H.S1 H.S2
  -- the linear parts, over the depths of the blocks
  have k2 : ∀ g, ∑ s ∈ S, ‖E g (stdB p.K s)‖ ^ 2 ≤ p.K * ∑ i : Fin nB, ‖E g i‖ ^ 2 := by
    intro g
    obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, φ = fun (i : ℕ) => ‖E g i‖ ^ 2 := ⟨_, rfl⟩
    have h0 : ∀ i, 0 ≤ φ i := fun i => by
      rw [hφ]
      exact sq_nonneg _
    have h1 : ∑ s ∈ S, φ (stdB p.K s) ≤ p.K * ∑ i ∈ range nB, φ i := by
      rw [← sum_fiberwise_of_maps_to (g := stdB p.K) (t := range nB) (fun s hs => mem_range.2 (hbk.lt s hs)) fun s => φ (stdB p.K s), mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h4 : ∀ s ∈ S.filter (fun s => stdB p.K s = i), φ (stdB p.K s) = φ i := fun s hs => congrArg φ (mem_filter.1 hs).2
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (blk_card hK H.S1 i)) (h0 i)
    rw [← Fin.sum_univ_eq_sum_range φ nB] at h1
    rw [hφ] at h1
    exact h1
  refine uen_of ?_
  have k3 : ∀ g, ∀ s ∈ S, ∑ c ∈ (Finset.Ico (0 : ℤ) (2 ^ s)).filter (fun c => 𝔦.Ac g s c), ∑ i : Fin nB,
      (if stdB p.K s = i then ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c} (sideV 𝔩 H j g i s)‖ ^ 2 else 0) ≤
        2 * (‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c | 𝔦.Ac g s c} (A g s)‖ ^ 2 + ‖E g (stdB p.K s)‖ ^ 2) := by
    intro g s _
    refine (sum_le_sum fun c _ => k1 g s c).trans ?_
    rw [← mul_sum, sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (use_cells s _ (A g s)) (cu_all s _ (E g (stdB p.K s)))) zero_le_two
  refine (sum_le_sum fun g _ => sum_le_sum fun s hs => k3 g s hs).trans ?_
  have k4 : ∑ g, ∑ s ∈ S, 2 * (‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c | 𝔦.Ac g s c} (A g s)‖ ^ 2 + ‖E g (stdB p.K s)‖ ^ 2) =
      2 * (∑ g, ∑ s ∈ S, ‖Cu 𝔩.d (cellLeft L Rt) (L.scale Rt.1) s {c | 𝔦.Ac g s c} (A g s)‖ ^ 2 + ∑ g, ∑ s ∈ S, ‖E g (stdB p.K s)‖ ^ 2) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← sum_add_distrib, mul_sum]
  have k5 : ∑ g, ∑ s ∈ S, ‖E g (stdB p.K s)‖ ^ 2 ≤ p.K * (2 * (er * L.scale Rt.1 + eSd p b * L.scale Rt.1)) := by
    refine (sum_le_sum fun g _ => k2 g).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)
  rw [k4]
  refine (mul_le_mul_of_nonneg_left (add_le_add a1 k5) zero_le_two).trans (le_of_eq ?_)
  ring

end Basic

namespace MSrc

variable {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔪 : MSrc l w 𝒢} {p : Inp} {X : ℝ} {Df Dm : ℕ} {δc WΦ : ℝ} (H : 𝔪.Ok p X Df Dm δc WΦ)
  {Ac : 𝒢 → ℕ → ℤ → Prop} {nB : ℕ} {S : Finset ℕ} {b : LBud} {Az : ℝ} {j : Fin 4}

/-- The energy of the errors of the lifts per unit length. -/
def eOf (Dm : ℕ) (WΦ δc κ : ℝ) (b : LBud) (Mt : ℕ) : ℝ := 2 * ((1 / κ + δc ^ 2 * WΦ * Dm) * (azB Dm WΦ b * Mt))

theorem off_real (L : 𝔪.Loc H.w0 p nB S Ac j b Az) (HM : (𝔪.mode H.w0 p.K Ac).Ok p X nB S) (hF : InpB 𝔪 Ac j b.Φ) {Mt : ℕ}
    (hM : ∀ x ∈ Ro l w, ∑ g, (S.filter fun s => Ac g s (gi l w s x)).card ≤ Mt) {κ : ℝ} (hκ : 1 ≤ κ) (hO : OfsOk 𝔪 p.K S Ac j κ) :
    0 ≤ eOf Dm WΦ δc κ b Mt ∧ ∑ g, ∑ s ∈ S, (lift H j).off p.K Ac g s ≤ ENNReal.ofReal (eOf Dm WΦ δc κ b Mt * w) := by
  have hw := H.w0
  have hW := WΦ_nonneg H
  have h1 := usE_le H L (fun g s c h => (HM.rg g s c h).2) HM.S1 hF hM
  have hκ0 : 0 ≤ 1 / κ := one_div_nonneg.2 (zero_le_one.trans hκ)
  have hδ : 0 ≤ δc ^ 2 * WΦ * Dm := mul_nonneg (mul_nonneg (sq_nonneg _) hW) (Nat.cast_nonneg _)
  have hAz := azB_nonneg H L.Φ0
  refine ⟨mul_nonneg zero_le_two (mul_nonneg (add_nonneg hκ0 hδ) (mul_nonneg hAz (Nat.cast_nonneg _))), (off_total H hW hO).trans ?_⟩
  have e : eOf Dm WΦ δc κ b Mt * w = 2 * ((1 / κ + δc ^ 2 * WΦ * Dm) * (azB Dm WΦ b * (Mt * w))) := by
    unfold eOf
    ring
  rw [e, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (add_nonneg hκ0 hδ), ENNReal.ofReal_add hκ0 hδ]
  exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _) 2

end MSrc

end

end TrilinearHilbert.Manuscript.Core

/-!
# Counts and choices for a leaf of an attempt

* `roS` — the rolling slot of a pattern;
* `act_cnt`, `gr_cnt`, **`mt_bd`** — the number of the uses at a point is at most the number of the active depths times the number of the groups;
* `vol_use` — the total length of the unions of the uses;
* `roll_en` — the energies of the outputs of a rolling slot;
* `dr_mono` — the depth range of a smaller set.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Modes MeanZero
open Mask (GroupData)
open Side (Sepd Cu)
open Near (cel)
open Sec6 (pw TreeP)
open Sec7 (Gz AcZ acz_uniq)
open Sec10 (rl)
open Catalog (actc Dat)
open scoped Classical ENNReal

noncomputable section

/-! ### The rolling slot -/

/-- The slot of the rolling role of a pattern, if there is one. -/
def roS (p : Fin 3) (σ : Equiv.Perm (Fin 4)) : Option (Fin 4) := if p = 1 then some (σ 2) else if p = 2 then some (σ 3) else none

theorem roS_iff (p : Fin 3) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) : roS p σ = some k ↔ rl p (σ.symm k) := by
  have e : ∀ i, (σ i = k ↔ σ.symm k = i) := fun i => ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  unfold roS rl
  by_cases h1 : p = 1
  · have h2 : p ≠ 2 := by
      rw [h1]
      decide
    rw [if_pos h1, Option.some.injEq, e]
    exact ⟨fun h => Or.inl ⟨h, h1⟩, fun h => h.elim (fun h => h.1) fun h => absurd h.2 h2⟩
  · by_cases h2 : p = 2
    · rw [if_neg h1, if_pos h2, Option.some.injEq, e]
      exact ⟨fun h => Or.inr ⟨h, h2⟩, fun h => h.elim (fun h => absurd h.2 h1) fun h => h.1⟩
    · rw [if_neg h1, if_neg h2]
      exact ⟨nofun, fun h => h.elim (fun h => absurd h.2 h1) fun h => absurd h.2 h2⟩

/-! ### Counts -/

theorem act_cnt {a r : ℝ} (hr : 0 < r) (Act : Set (List Bool)) (x : ℝ) : ∀ n : ℕ, ((range (n + 1)).filter fun s => pw a r s x ∈ Act).card ≤ actc Act (pw a r n x)
  | 0 => by
    show _ ≤ (if ([] : List Bool) ∈ Act then 1 else 0)
    by_cases h : ([] : List Bool) ∈ Act
    · rw [if_pos h]
      exact (card_filter_le _ _).trans (le_of_eq (card_range 1))
    · rw [if_neg h]
      refine le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun s hs hp => h ?_))
      have h1 : s = 0 := by
        have := mem_range.1 hs
        omega
      subst h1
      exact hp
  | n + 1 => by
    have e : pw a r (n + 1) x = decide (gi a r (n + 1) x % 2 = 1) :: pw a r n x := by
      show decide (gi a r (n + 1) x % 2 = 1) :: wd n (gi a r (n + 1) x / 2) = decide (gi a r (n + 1) x % 2 = 1) :: wd n (gi a r n x)
      rw [gi_half hr n x]
    have ih := act_cnt (a := a) hr Act x n
    have h1 : ((range (n + 1 + 1)).filter fun s => pw a r s x ∈ Act).card ≤
        (if pw a r (n + 1) x ∈ Act then 1 else 0) + ((range (n + 1)).filter fun s => pw a r s x ∈ Act).card := by
      rw [card_filter, card_filter, sum_range_succ]
      exact le_of_eq (add_comm _ _)
    refine h1.trans ?_
    rw [e]
    exact add_le_add le_rfl ih

section Groups

variable {κ 𝒱 : Type*} {D : Dat κ 𝒱 (ℕ × GroupData)} {T : TreeP} {H N b' c : ℕ}

/-- The refined groups active at a cell are at most as many as the groups there. -/
theorem gr_cnt {Ac : Gz T H N b' c → ℕ → ℤ → Prop} (hAc : ∀ G s m, Ac G s m → AcZ D G s m) (s : ℕ) (m : ℤ) :
    (univ.filter fun G => Ac G s m).card ≤ (D.gr (wd s m)).card := by
  refine card_le_card_of_injOn (fun G => G.1.1) (fun G hG => ?_) fun G hG G' hG' e => ?_
  · exact mem_coe.2 (hAc G s m (mem_filter.1 (mem_coe.1 hG)).2).2.2.1
  · exact acz_uniq G G' s m (hAc G s m (mem_filter.1 (mem_coe.1 hG)).2) (hAc G' s m (mem_filter.1 (mem_coe.1 hG')).2) e

/-- **The multiplicity of the uses.** -/
theorem mt_bd {a r : ℝ} (hr : 0 < r) {Ac : Gz T H N b' c → ℕ → ℤ → Prop} (hAc : ∀ G s m, Ac G s m → AcZ D G s m) {M Nv : ℕ} (hM : ∀ u, actc D.Act u ≤ M)
    (hNv : ∀ u ∈ D.Act, (D.gr u).card ≤ Nv) (Sd : Finset ℕ) (x : ℝ) : ∑ G, (Sd.filter fun s => Ac G s (gi a r s x)).card ≤ Nv * M := by
  have h1 : ∑ G, (Sd.filter fun s => Ac G s (gi a r s x)).card = ∑ s ∈ Sd, (univ.filter fun G => Ac G s (gi a r s x)).card := by
    simp only [card_filter]
    exact sum_comm
  have h2 : ∀ s ∈ Sd, (univ.filter fun G => Ac G s (gi a r s x)).card ≤ if pw a r s x ∈ D.Act then Nv else 0 := by
    intro s _
    by_cases h : pw a r s x ∈ D.Act
    · rw [if_pos h]
      exact (gr_cnt hAc s _).trans (hNv _ h)
    · rw [if_neg h]
      exact le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun G _ hG => h (hAc G s _ hG).2.1))
  rw [h1]
  refine (sum_le_sum h2).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  refine Nat.mul_le_mul_left Nv (le_trans (card_le_card fun s hs => ?_) ((act_cnt (a := a) hr D.Act x (Sd.sup id)).trans (hM _)))
  obtain ⟨h3, h4⟩ := mem_filter.1 hs
  exact mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) h3)), h4⟩

end Groups

/-! ### Lengths and energies -/

section Lengths

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {K nB : ℕ}

/-- **The total length of the unions of the uses** of all groups and blocks. -/
theorem vol_use {Mt : ℕ} (hM : ∀ x ∈ Ro (cellLeft L Rt) (L.scale Rt.1), ∑ g, (S.filter fun s => Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)).card ≤ Mt) :
    ∑ q : 𝒢 × Fin nB, volume (⋃ I ∈ bU L Rt S Ac K q, cellInterval L I) ≤ ENNReal.ofReal (Mt * L.scale Rt.1) := by
  have h1 : ∀ q : 𝒢 × Fin nB, volume (⋃ I ∈ bU L Rt S Ac K q, cellInterval L I) ≤ ENNReal.ofReal (∑ I ∈ bU L Rt S Ac K q, L.scale I.1) := by
    intro q
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun I _ => (L.scale_pos I.1).le]
    exact sum_congr rfl fun I _ => ShortBlock.cell_vol L I
  refine (sum_le_sum fun q _ => h1 q).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => sum_nonneg fun I _ => (L.scale_pos I.1).le]
  refine ENNReal.ofReal_le_ofReal ((le_of_eq (bU_sum (K := K) (nB := nB) fun _ I => L.scale I.1)).trans (le_trans ?_ (use_len (L.scale_pos Rt.1) hM)))
  refine sum_le_sum fun g _ => sum_le_sum fun s _ => ?_
  rw [← sum_filter]
  refine sum_le_sum fun c _ => (blk_one s (L.scale_pos _).le).trans (le_of_eq ?_)
  exact cel_scale L Rt s c

theorem dr_mono {S₀ T : Finset GridCell} {N : ℕ} (h : CellDepthRange S₀ N) (hT : T ⊆ S₀) : CellDepthRange T N := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun I hI => hn I (hT hI)⟩

end Lengths

/-- **The energies of the outputs of a rolling slot** at the uses. -/
theorem roll_en {l w : ℝ} {𝒢 : Type*} [Fintype 𝒢] {𝔏 : LocIn l w 𝒢} {U : ℕ → LV 𝔏.d l w} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} (hw : 0 < w)
    (hmk : ∀ a j h m, 𝔏.mkf a j h (m / 2) ⊆ 𝔏.mkf a j (h + 1) m)
    (hS : ∃ (Sep : ℕ → Fin 𝔏.d → Fin 𝔏.d → Prop) (B W τ Dm : ℝ), ∀ a, Sepd l w 𝔏.birthΦ 𝔏.φΦ 𝔏.αΦ (𝔏.bm a) 𝔏.Use Sep B W τ Dm) {Θ : ℝ}
    (hθ : ∑ a, ‖𝔏.θ a‖ ≤ Θ) (hU : ∀ g s c, Ac g s c → 𝔏.Use g s c) {Q : ℝ} (hQ : ∑ s ∈ S, ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 ≤ Q) :
    ∑ g, ∑ s ∈ S, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO U g s)‖ ^ 2 ≤ 2 * Θ ^ 2 * Q := by
  obtain ⟨Sep, B, W, τ, Dm, hS⟩ := hS
  have h0 : 0 ≤ ∑ a, ‖𝔏.θ a‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h2 : ∀ s, ∑ g, ‖Cu 𝔏.d l w s {c | Ac g s c} (𝔏.rlO U g s)‖ ^ 2 ≤ 2 * Θ ^ 2 * ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 := by
    intro s
    refine (roll_bess 𝔏.hΦ hw 𝔏.θ hmk hS 𝔏.u (U s) s (E := fun g => {c | Ac g s c}) (fun g c hc => hU g s c hc) (A := actC Ac s)
      fun g c hc => ⟨g, hc⟩).trans ?_
    have h4 : 0 ≤ 2 * ‖Cu 𝔏.d l w s (actC Ac s) (U s)‖ ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hθ 2) h4).trans (le_of_eq ?_)
    ring
  rw [sum_comm]
  refine (sum_le_sum fun s _ => h2 s).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hQ (mul_nonneg zero_le_two (sq_nonneg _))

end

end TrilinearHilbert.Manuscript.Core

/-!
# The visible uses of one leaf of an attempt

* `atS` — the source of the mode construction for a leaf of an attempt;
* `eBa`, `eEa` — the constants of the square budgets of the sides;
* **`att_vis`** — `msrc_leaf` and `att_hpair` together: the estimate of the cell sums over the visible uses of one leaf.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg Budget srch jj)
open Side (Cu SideC nst Sepd)
open TagGraph (TagT)
open LocalFit (ca cr cr_pos)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel ph ph_ok Spl L72 nb19 cost3 bx4 pb gsm)
open Sec6 (BCol Ky Vy Vx TreeP ret dL nV)
open Sec7 (emt Grow lnn Gz Gc Czg CrtZ AcZ cB bG wG msk Crt srcG)
open Chart (Atom)
open Sec10 (SegSet wo wT dw wW rl Hs Ys)
open Quasi (qp)
open scoped Classical ENNReal NNReal

noncomputable section

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
  {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

/-- **The source of the mode construction** for the leaf `lf` of an attempt. -/
abbrev atS (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N b' : ℕ) (lf : Leaf) {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)]
    (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ) (i₀ : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N))
    (at₁ : ∀ i : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N), Atom (Fin (Sec7.lvx (Sec7.gn (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i)).1.1))
    (ρ : ∀ Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col, Fin 4 → Fin Γ.2.1.1.1 → ℝ) :
    Src (cellLeft L Q) (L.scale Q.1) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) :=
  srcG (B := atB hs Q) (T := atT P Hed Kd hs Q hd) (x := X₁) (y := X₂) (a := cellLeft L Q) (r := L.scale Q.1) (W := wW L Q S w)
    (z := Sec10.attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (Act := ret (wT L S Q) 𝒟) (P := P) (cat := cat)
    (fun j => atL Gr N b' lf.col lf j (θ j) (pk j)) (fun _ => rfl) i₀ (fun j => jj lf j) at₁ ρ

end Attempt

/-- The offsets of `ofs_src` satisfy the condition, for sources. -/
theorem ofs_okS {l w : ℝ} {𝒢 : Type*} {𝔰 : Src l w 𝒢} {gau : ∀ g, Gau (𝔰.dg g)} {ex : Adr (fun j => (𝔰.loc j).d) 𝒢 𝔰.N → FExp} {α₀ κ : ℝ}
    {K : ℕ} {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop}
    (hg : ∀ g, (gau g).z = 𝔰.z g ∧ (gau g).ρ = 𝔰.ρ g ∧ (gau g).δ = dlt κ (𝔰.dg g))
    (hρ : ∀ g j, ∫⁻ y, ENNReal.ofReal (dfc (dlt κ (𝔰.dg g)) (𝔰.ρ g j) fun i => (𝔰.z g).θ i * y) * (𝔰.loc j).den K S Ac g y ≤
      ENNReal.ofReal (1 / κ) * ∫⁻ y, (𝔰.loc j).den K S Ac g y) (j : Fin 4) : MSrc.OfsOk (𝔰.toM gau ex α₀) K S Ac j κ :=
  MSrc.ofs_ok (𝔪 := 𝔰.toM gau ex α₀) 𝔰.z 𝔰.ρ hg hρ j

/-- The constant of the square budgets of the sides per unit length. -/
def eBa (pI : Inp) (bd : LBud) (Dm : ℕ) (WΦ δc κ : ℝ) (Mt K : ℕ) : ℝ :=
  MSrc.eSide pI bd Dm WΦ δc κ Mt + 2 * (eFz pI bd + pI.K * (2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd))) + 2 * bd.Θ ^ 2 * K

/-- The constant of the energies of the fixed side stacks per unit length. -/
def eEa (pI : Inp) (bd : LBud) (Dm : ℕ) (WΦ δc κ : ℝ) (Mt K : ℕ) : ℝ :=
  2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd) + 5 * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ)) + 2 * bd.Θ ^ 2 * K

theorem nEa_mul (R K m : ℕ) (Θ e w : ℝ) : nEa R K m Θ (e * w) = nEa R K m Θ e * w := by
  unfold nEa
  ring

/-- **The estimate of the visible uses of one leaf of an attempt.** -/
theorem att_vis (Dk : ℝ) (K₀ Kn : ℕ) : ∃ (C₁ C₂ Cres : ℝ) (Kh : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < Cres ∧
    ∀ {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell}
    {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
    {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
    (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))},
    cellInterval L Q ⊆ cellInterval L V → wo L V Q ∈ G → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) →
    ∀ (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))),
    -- the conditions of the attempt
    (∀ u ∈ ret (wT L S Q) 𝒟, ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u) →
    ∀ {Hm : ℝ} {Mz Nv : ℕ} {Dn n₀ Z₀ X : ℝ}, Hm ≤ (atT P Hed Kd hs Q hd).Hm → 0 < Dn →
    (∀ i : Fin 4, ¬ rl p i → (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Ok Subtype.val (σ i) 5 (3 * Hs m₀ K) Mz Nv Dk Dn n₀ Z₀ Hm) →
    Budget K₀ X ((dL d1 (Hs m₀ K)) ^ 30) P (3 * Hs m₀ K) Mz Nv Dn n₀ Z₀ → ∀ {nn : ℕ → ℝ} {τ₂ : ℝ}, 0 ≤ τ₂ → 1 ≤ nn ((dL d1 (Hs m₀ K)) ^ 30 + 4) →
    (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Mcl Subtype.val 5 (3 * Hs m₀ K) Nv Dk Dn n₀ X Kn nn cat τ₂ → Vy (3 * Hs m₀ K) →
    ∀ {u₀ : Fin 4} {lf : Leaf}, lf ∈ srch (Nat.clog 2 ((dL d1 (Hs m₀ K)) ^ 30)) 1 ((dL d1 (Hs m₀ K)) ^ 30) u₀ none (fun _ => []) →
    -- the averages
    ∀ {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ},
    (∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P) → (∀ i, ∑ a, ‖θ i a‖ ≤ 1) →
    (∀ i (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ i a • Catalog.act Pr (Sec7.zw w' (pk i a)) x) →
    -- the mode construction
    ∀ {N b' : ℕ} {i₀ : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)}
      {at₁ : ∀ i : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N), Atom (Fin (Sec7.lvx (Sec7.gn (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i)).1.1)}
      {ρ : ∀ Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col, Fin 4 → Fin Γ.2.1.1.1 → ℝ}
      {gau : ∀ g, Gau ((atS Gr N b' lf θ pk i₀ at₁ ρ).dg g)}
      {ex : Adr (fun j => ((atS Gr N b' lf θ pk i₀ at₁ ρ).loc j).d) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (atS Gr N b' lf θ pk i₀ at₁ ρ).N → FExp}
      {α₀ : ℝ} {pI : Inp} {Xg : ℝ} {Df Dm : ℕ} {δc WΦ : ℝ} (H : ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀).Ok pI Xg Df Dm δc WΦ)
      {Sd : Finset ℕ} {nB : ℕ} {bd : LBud},
    (∀ s ∈ Sd, 4 * pI.K ≤ s) → (∀ s ∈ Sd, s < (nB + 4) * pI.K) → (∀ s ∈ Sd, s ≤ N) →
    (∀ j, ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀).Loc H.w0 pI nB Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) j bd (MSrc.azB Dm WΦ bd)) →
    -- the catalogues
    ∀ {Qn Nc : ℕ}, (∀ i u, ((atB hs Q).ls i u).length ≤ Qn) → (∀ u, (cat u).length ≤ Nc) → cB 5 (Hs m₀ K) + 1 ≤ bd.D →
    ((4 * Qn + Nc : ℕ) : ℝ) ≤ bd.D → max (Real.exp K) 1 ≤ bd.D →
    (∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀) →
    -- the multiplicity and the offsets
    ∀ {Mt : ℕ}, (∀ x ∈ Ro (cellLeft L Q) (L.scale Q.1), ∑ g, (Sd.filter fun s =>
      acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s (gi (cellLeft L Q) (L.scale Q.1) s x)).card ≤ Mt) → ∀ {κ : ℝ}, 1 ≤ κ →
    (∀ j, MSrc.OfsOk ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀) pI.K Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) j κ) →
    -- the numerical conditions of the core estimates
    bd.Φ = 1 → bd.Θ = 2 → bd.ρ = 2 → Cres * ((pI.dm : ℝ) + 1) ^ 2 ≤ pI.cr → Real.sqrt (Dm * WΦ * MSrc.azB Dm WΦ bd) * Df ≤ bd.Bβ → bd.NG * pI.D ≤ bd.NT →
    ∀ {τ ε θ' m t Ac₀ Cp e₁ ηm mo : ℝ} {Dd Kt A₃ : ℕ}, 0 < τ → 0 < ε → 32 * ((8 * (pI.κ ^ 2 * (pI.D * pI.W)) + pI.e₀) * bd.Bβ ^ 2) ≤ τ ^ 2 →
    MSrc.mSup ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀) Dm WΦ bd ≤ m → 16 ≤ mo → mo ≤ m → t * eBa pI bd Dm WΦ δc κ Mt K ≤ mo → 4 * Real.sqrt m ≤ Ac₀ →
    aMx pI bd (4 * MSrc.azB Dm WΦ bd) (bd.Bβ ^ 2 * (1 + |α₀|) ^ 2) ≤ Ac₀ → cTop pI bd τ Ac₀ ε ≤ Cp →
    16 * (t * eBa pI bd Dm WΦ δc κ Mt K) ≤ Cp → 1 ≤ Cp → (bd.NT : ℝ) ≤ tw (2 * Dd) → 0 < θ' → θ' ≤ 1 / 240 → 0 < ηm → 1 ≤ Kt → 0 ≤ bd.Bβ →
    0 < eBa pI bd Dm WΦ δc κ Mt K → 0 < t → 0 ≤ e₁ → 4 * ε + (20 / t + e₁) < 1 →
    -- the numerical conditions of the terms with two sides
    ∀ {pe q : ℝ} {Cq : ℝ≥0∞}, L72 q c0 C0 4 Cq → 0 < c0 → 1 ≤ C0 → 2 / 3 ≤ pe → pe ≤ 1 → 1 ≤ K → 2 ≤ P → ∀ {nc : ℕ},
    nst (Nat.clog 2 pI.K) (Nat.clog 2 (5 * pI.K)) ≤ nc → ∀ {E Mn tp : ℝ≥0}, E ≠ 0 → 1 ≤ Mn → 1 ≤ tp →
    (∀ β, nc * (nc * nEa P pI.K (lnn lf (slb β)) 1 (eEa pI bd Dm WΦ δc κ Mt K)) ≤ ((P : ℝ≥0) : ℝ) * E) →
    nc * (nc * eEa pI bd Dm WΦ δc κ Mt K) ≤ E → (nc : ℝ) * (nc * (Mt : ℝ)) ≤ Mn →
    ∀ {ℓ Ab Pw : ℝ≥0∞},
    (∀ β, (7 * Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb β)) + 3 * (Fintype.card (TT lf (slb β)) * 2)) * (ENNReal.ofReal (L.scale Q.1) / tp) ≤ ℓ) →
    3 * (ENNReal.ofReal (L.scale Q.1) / tp) ≤ ℓ → 6 * ℓ ≤ ENNReal.ofReal (e₁ * L.scale Q.1) →
    (∀ β, (Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb β)) * nb19 q c0 C0 pI.K N₁ Cq (ENNReal.ofReal 4) (P : ℝ≥0) E Mn tp +
      (ENNReal.ofReal (epsC lf (slb β) P (Real.exp (-X)) τ₂ (√(Dn * nn ((dL d1 (Hs m₀ K)) ^ 30 + 4))) (√(Dn * qp Kh X)) (Ys m₀ K)) +
        Fintype.card (TT lf (slb β)) * ENNReal.ofReal η) * (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K) * ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (L.scale Q.1) ≤ Ab) →
    (∀ β, (Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb β)) * cost3 pe tp (ENNReal.ofReal (kernelBound C0) * (4 * ENNReal.ofReal 4))
        (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
          ((ENNReal.ofReal 4 + pI.K) * ENNReal.ofReal (bdC bd.D (lnn lf (slb β)) pI.K P)) +
      (Fintype.card (TT lf (slb β)) * 2) * cost3 pe tp (ENNReal.ofReal (kernelBound C0) * 4 ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
        (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal K)) * ENNReal.ofReal (L.scale Q.1) ≤ Pw) →
    cost3 pe tp (ENNReal.ofReal (kernelBound C0) * ENNReal.ofReal mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
      (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) * ENNReal.ofReal (L.scale Q.1) ≤ Pw →
    ∀ T ⊆ univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true)),
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (4 * ε + (20 / t + e₁)) * L.scale Q.1 ∧
      ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal ηm)
        ‖gsm (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true)) (fun g I => fourLinearLocalForm (L.scale I.1) (w I)
          fun k => ph (vA Gr N b' lf θ pk k g (dpt Q I))) I‖ₑ ≤
        ENNReal.ofReal (b4 pI C₁ C0 θ' ηm Cp τ Ac₀ (aMx pI bd (4 * MSrc.azB Dm WΦ bd) (bd.Bβ ^ 2 * (1 + |α₀|) ^ 2)) bd.Bβ Kt Dd Mt * L.scale Q.1) +
          4 * ENNReal.ofReal (b3 pI C₂ C0 θ' ηm Cp τ Ac₀ (4 * Real.sqrt m) (aMx pI bd (4 * MSrc.azB Dm WΦ bd) (bd.Bβ ^ 2 * (1 + |α₀|) ^ 2)) bd.Bβ A₃ Dd Mt *
            L.scale Q.1) +
          (6 * Ab + ENNReal.ofReal ηm ^ (1 - pe) * (6 * Pw + 11 * cost3 pe (ENNReal.ofReal t) (ENNReal.ofReal (kernelBound C0) *
            ENNReal.ofReal mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
              (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) * ENNReal.ofReal (L.scale Q.1))) := by
  obtain ⟨C₁, C₂, Cres, g1, g2, g3, ML⟩ := MSrc.msrc_leaf
  obtain ⟨Kh, HP⟩ := att_hpair Dk K₀ Kn
  refine ⟨C₁, C₂, Cres, Kh, g1, g2, g3, ?_⟩
  intro c0 C0 qe η K N₁ L V Q S₀ S w σ f Y G M M' L₂ L₃ m₀ P d1 Hed Kd b hs hd p X₁ X₂ 𝒟 cat hQ hGQ hSS hSQ Gr hbad Hm Mz Nv Dn n₀ Z₀ X hHm hDn hOk
    hBud nn τ₂ hτ₂ hnn hMcl v₀ u₀ lf hlf 𝒜 _ θ pk h1 h2 h3 N b' i₀ at₁ ρ gau ex α₀ pI Xg Df Dm δc WΦ H Sd nB bd S1 S2 S3 L0 Qn Nc hQn hNc hD1 hD2 hD3 hsep
    Mt hM κ hκ hO hΦ hΘ hρ hcr hBβ hNT τ ε θ' m t Ac₀ Cp e₁ ηm mo Dd Kt A₃ hτ hε thr hm1 hm2 hmo htE hmA hAA hCp hCpt hCp1 hDd hθ hθ1 hη hKt hB0 hBa ht he₁ he
    pe q Cq h72 hc0 hC0 hq hq1 hK hP nc hnc E Mn tp hE hMn htp kA kB kM ℓ Ab Pw b1 b2 b2' b3' b4' b5 T hT
  have hw := L.scale_pos Q.1
  -- the actual uses
  have a1 : ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c → AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g s c :=
    fun g s c h => h.2.1
  have a2 : ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c → s ∈ Sd ∧ ∃ c' : ℕ, c' < 2 ^ s ∧ c = c' := by
    intro g s c h
    obtain ⟨c1, c2⟩ := Finset.mem_Ico.1 h.2.1.1
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le c1
    refine ⟨h.1, n, ?_, hn⟩
    rw [hn] at c2
    exact_mod_cast c2
  have a3 : ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c → CrtZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g s c :=
    fun g s c h => Sec7.acz_crt h.2.1
  have a4 : ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c → wd s c ∈ ret (wT L S Q) 𝒟 := fun g s c h => h.2.1.2.1
  have HM := MSrc.mode_ok H (Ac := acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) (nB := nB) S1 S2 a2
  have hKb := (Inp.K_facts H.O).1
  have hlt : ∀ s ∈ Sd, stdB pI.K s < nB := (stdB_ok hKb S1 S2).lt
  -- the inputs
  have hF : ∀ j, MSrc.InpB ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀) (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) j bd.Φ := by
    intro j
    rw [hΦ]
    exact Sec7.att_inpB hs hQ hSS hSQ (i := σ.symm j) rfl a4
  have LO : ∀ j, (MSrc.lift H j).Ok HM j bd := fun j => MSrc.lift_ok H (L0 j) HM hρ hBβ hNT
  have hoff := fun j => MSrc.off_real H (L0 j) HM (hF j) hM hκ (hO j)
  -- the constants of the sides
  have c0' : 0 ≤ MSrc.eOf Dm WΦ δc κ bd Mt := (hoff 0).1
  have hΦ0 : 0 ≤ bd.Φ := (L0 0).Φ0
  have c1 : 0 ≤ eSd pI bd := eSd_nonneg H.O hΦ0
  have c2 : 0 ≤ eFz pI bd := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hΦ0))
  have c3 : 0 ≤ 2 * bd.Θ ^ 2 * (K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  have c4 : 0 ≤ (pI.K : ℝ) := Nat.cast_nonneg _
  have c5 : 0 ≤ 2 * (eFz pI bd + pI.K * (2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd))) :=
    mul_nonneg zero_le_two (add_nonneg c2 (mul_nonneg c4 (mul_nonneg zero_le_two (add_nonneg c0' c1))))
  have c6 : 0 ≤ 5 * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ)) :=
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hΦ0))
  have c7 : 0 ≤ MSrc.eSide pI bd Dm WΦ δc κ Mt := by
    have e : MSrc.eSide pI bd Dm WΦ δc κ Mt = 3 * (eFz pI bd + MSrc.eOf Dm WΦ δc κ bd Mt + pI.K * eSd pI bd) := rfl
    rw [e]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg c2 c0') (mul_nonneg c4 c1))
  have B1 : MSrc.eSide pI bd Dm WΦ δc κ Mt ≤ eBa pI bd Dm WΦ δc κ Mt K := by
    unfold eBa
    linarith
  have B2 : 2 * (eFz pI bd + pI.K * (2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd))) ≤ eBa pI bd Dm WΦ δc κ Mt K := by
    unfold eBa
    linarith
  have B3 : 2 * bd.Θ ^ 2 * (K : ℝ) ≤ eBa pI bd Dm WΦ δc κ Mt K := by
    unfold eBa
    linarith
  have A0 : 0 ≤ eEa pI bd Dm WΦ δc κ Mt K := by
    unfold eEa
    linarith
  -- the rolling slot
  have hSr := fun k => lcR_sepd Gr (h1 k) (hsep k) (θ := θ k)
  have hθr : ∀ k, ∑ a, ‖(atR Gr N b' lf.col lf k (θ k) (pk k)).θ a‖ ≤ bd.Θ := fun k => lcR_th Gr ((h2 k).trans (by
    rw [hΘ]
    norm_num))
  have hbr : ∀ k a Γ h m, (atR Gr N b' lf.col lf k (θ k) (pk k)).bm a Γ h (m / 2) ⊆ (atR Gr N b' lf.col lf k (θ k) (pk k)).bm a Γ (h + 1) m :=
    fun k a Γ h m => lcR_bm Gr a Γ h m
  have hmr : ∀ k a j h m, (atR Gr N b' lf.col lf k (θ k) (pk k)).mkf a j h (m / 2) ⊆ (atR Gr N b' lf.col lf k (θ k) (pk k)).mkf a j (h + 1) m :=
    fun k a j h m => lcR_mk Gr a j h m
  have hQr : ∀ k, rl p (σ.symm k) → ∀ (D : Finset ℕ) (A : ℕ → Set ℤ), ∑ s ∈ D, ‖Cu (atR Gr N b' lf.col lf k (θ k) (pk k)).d (cellLeft L Q) (L.scale Q.1) s (A s)
      (roU L V Q σ f G M M' L₂ L₃ K p (atR Gr N b' lf.col lf k (θ k) (pk k)).d k s)‖ ^ 2 ≤ K * L.scale Q.1 := fun k hk D A => roU_sum (hs := hs) hQ hGQ hk _ D A
  have hUr : ∀ k, rl p (σ.symm k) → ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c →
      ‖Cu (atR Gr N b' lf.col lf k (θ k) (pk k)).d (cellLeft L Q) (L.scale Q.1) s {c}
        (roU L V Q σ f G M M' L₂ L₃ K p (atR Gr N b' lf.col lf k (θ k) (pk k)).d k s)‖ ^ 2 ≤ 4 * gs (L.scale Q.1) s := fun k hk g s c hA =>
    roU_cell (hs := hs) hQ hk _ hA.2.1.1 (Sec7.att_word hs hQ hSS hSQ (a4 g s c hA))
  have hro := roS_iff p σ
  -- the whole outputs
  have hV : ∀ k g s, MSrc.vOut H (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) k g s =
      ph (vA Gr N b' lf θ pk k g s) := by
    intro k g s
    by_cases hk : rl p (σ.symm k)
    · have e : vA Gr N b' lf θ pk k g s = (atR Gr N b' lf.col lf k (θ k) (pk k)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ k) g s := if_pos hk
      rw [MSrc.vOut_ro H ((hro k).2 hk), e]
      rfl
    · have e : vA Gr N b' lf θ pk k g s = atV Gr N b' lf.col lf k (θ k) (pk k) g s := if_neg hk
      rw [MSrc.vOut_ba H fun h => hk ((hro k).1 h), e]
      rfl
  -- the budgets and the sizes of the sides
  have hE' := MSrc.vSid_bud H HM L0 LO hF (ro := roS p σ) (Λ := fun k => atR Gr N b' lf.col lf k (θ k) (pk k))
    (U := fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) hM hκ hO (fun k _ => hSr k) (fun k _ => hθr k) hmr (fun k g s c h => a3 g s c h) (Qr := K)
    (fun k hk => hQr k ((hro k).1 hk) Sd _) B1 B3
  have hsup := fun k g I (hI : I ∈ useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) g) =>
    MSrc.vSid_sup H HM L0 LO hF (ro := roS p σ) (Λ := fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (U := fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k)
      (fun k _ => hθr k) hbr hmr (fun k hk => hUr k ((hro k).1 hk)) hm1 (by
        rw [hΘ]
        linarith) (by
        rw [hΘ, hΦ]
        linarith) hmo k g hI
  -- the side functions with fixed vectors
  obtain ⟨Ps, hPs⟩ : ∃ Ps : ∀ _ : Fin 4, Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → Fin nB → ℕ →
      LV (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (cellLeft L Q) (L.scale Q.1), Ps = fun k => if rl p (σ.symm k) then
        fun g _ s => (atR Gr N b' lf.col lf k (θ k) (pk k)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ k) g s else sideV (nB := nB) (MSrc.lift H k) HM k := ⟨_, rfl⟩
  have pR : ∀ {k}, rl p (σ.symm k) → Ps k = fun g _ s => (atR Gr N b' lf.col lf k (θ k) (pk k)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ k) g s := fun hk => by
    rw [hPs]
    exact if_pos hk
  have pB : ∀ {k}, ¬ rl p (σ.symm k) → Ps k = sideV (nB := nB) (MSrc.lift H k) HM k := fun hk => by
    rw [hPs]
    exact if_neg hk
  have hSC : ∀ k, SideC (fun g s => {c | acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c})
      (fun g => CrtZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g) (bSt (nB := nB) pI.K) (fun i : Fin nB => (stdS pI.K).ub i) pI.K 5
        (eEa pI bd Dm WΦ δc κ Mt K * L.scale Q.1) (Ps k) := by
    intro k
    by_cases hk : rl p (σ.symm k)
    · rw [pR hk]
      refine side_basicU (𝔏 := atR Gr N b' lf.col lf k (θ k) (pk k)) hw (hmr k) (hSr k) (hθr k) a3 (fun D => hQr k hk D _) ?_ 5
      have e : 2 * bd.Θ ^ 2 * ((K : ℝ) * L.scale Q.1) = 2 * bd.Θ ^ 2 * K * L.scale Q.1 := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hw.le
      unfold eEa
      linarith
    · rw [pB hk]
      refine side_basicB (LO k) (mul_nonneg c0' hw.le) (hoff k).2 ?_ ?_
      · have e : 2 * (MSrc.eOf Dm WΦ δc κ bd Mt * L.scale Q.1 + eSd pI bd * L.scale Q.1) = 2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd) * L.scale Q.1 := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ hw.le
        unfold eEa
        linarith
      · have e : 5 * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ) * L.scale Q.1) =
            5 * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ)) * L.scale Q.1 := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ hw.le
        have c8 : 0 ≤ 2 * (MSrc.eOf Dm WΦ δc κ bd Mt + eSd pI bd) := mul_nonneg zero_le_two (add_nonneg c0' c1)
        unfold eEa
        linarith
  have uen_le : ∀ {B' : ℝ} {F' : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → Fin nB → ℕ →
      LV (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (cellLeft L Q) (L.scale Q.1)}, B' ≤ eBa pI bd Dm WΦ δc κ Mt K →
      UEn Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) pI.K F' B' →
        UEn Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) pI.K F' (eBa pI bd Dm WΦ δc κ Mt K) :=
    fun hB h => le_trans h (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB hw.le))
  have hUE : ∀ k, UEn Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) pI.K (Ps k) (eBa pI bd Dm WΦ δc κ Mt K) := by
    intro k
    by_cases hk : rl p (σ.symm k)
    · rw [pR hk]
      refine uen_le B3 (uen_roll ?_)
      refine (roll_en (𝔏 := atR Gr N b' lf.col lf k (θ k) (pk k)) hw (hmr k) (hSr k) (hθr k) a3 (hQr k hk Sd _)).trans (le_of_eq ?_)
      ring
    · rw [pB hk]
      exact uen_le B2 (uen_basic (LO k) c0' (hoff k).2)
  -- the side functions are the sides on the cells of the uses
  have hAP : ∀ k g, ∀ s ∈ Sd, ∀ c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true g s c → ∀ᵐ y ∂(volume : Measure ℝ),
      y ∈ cellInterval L (cel L Q s c) → sdSt pI.K nB (fun j g i s => ph (Ps j g i s)) k g s y =
        MSrc.vSid H HM (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) k g s y := by
    intro k g s hsS c hA
    have e0 := sdSt_eq (fun j g i s => ph (Ps j g i s)) k g (i := ⟨stdB pI.K s, hlt s hsS⟩) (s := s) rfl
    rw [e0]
    by_cases hk : rl p (σ.symm k)
    · refine Filter.Eventually.of_forall fun y hy => ?_
      rw [MSrc.vSid_ro H HM ((hro k).2 hk), pR hk]
      exact (rlP_whole hsS hA y ((cel_iff L Q s c y).1 hy)).symm
    · rw [MSrc.vSid_ba H HM fun h => hk ((hro k).1 h), pB hk]
      have e1 : MSrc.vOut H (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) k =
          fun g s => ph ((MSrc.lift H k).own g s) := funext fun g => funext fun s => MSrc.vOut_ba H (fun h => hk ((hro k).1 h)) g s
      rw [e1]
      filter_upwards [side_vec (LO k) g (i := ⟨stdB pI.K s, hlt s hsS⟩) hsS rfl] with y hy hyc
      refine hy ?_
      rw [(cel_iff L Q s c y).1 hyc]
      exact hA
  -- the terms with exactly two sides
  have hrg : ∀ r, CellDepthRange (bU (nB := nB) L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) pI.K r) N₁ := fun r =>
    dr_mono hs.depths fun I hI => by
      obtain ⟨s, _, c, hA, rfl, hcI, _⟩ := mem_bU.1 hI
      exact hSS (act_cel hSQ hcI (a4 _ s c hA))
  obtain ⟨𝒟p, d1', d2⟩ := HP hs hd p X₁ X₂ 𝒟 hQ hGQ hSS hSQ Gr hbad hHm hDn hOk hBud hτ₂ hnn hMcl v₀ hlf hK hKb hP S1 hlt S3 a1 hrg (L0 0).D2 hQn hNc
    hD1 hD2 hD3 hsep h1 h3 (mul_nonneg A0 hw.le) hBa hSC hUE
    (V' := MSrc.vOut H (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k))
    (P' := MSrc.vSid H HM (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k))
    (MSrc.vOut_ok H) (MSrc.vSid_side H HM) (fun k hk g s => by
      rw [hV k g s]
      exact congrArg ph (if_neg hk)) hAP (fun k hk => MSrc.vSid_whole H HM ((hro k).2 hk)) hE' (fun k g I hI => (hsup k g I hI).1) h72 hc0 hC0 hq hq1 hnc hE
    hMn htp (fun β => by
      rw [nEa_mul]
      have e : (nc : ℝ) * (nc * (nEa P pI.K (lnn lf (slb β)) 1 (eEa pI bd Dm WΦ δc κ Mt K) * L.scale Q.1)) =
        nc * (nc * nEa P pI.K (lnn lf (slb β)) 1 (eEa pI bd Dm WΦ δc κ Mt K)) * L.scale Q.1 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (kA β) hw.le) (by
      have e : (nc : ℝ) * (nc * (eEa pI bd Dm WΦ δc κ Mt K * L.scale Q.1)) = nc * (nc * eEa pI bd Dm WΦ δc κ Mt K) * L.scale Q.1 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right kB hw.le) (vol_use hM) (Nat.cast_nonneg _) kM b1 b2 b3' b4' b5
  -- the leaf
  have hadm : ∀ g, ∀ I ∈ useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) g, AdmissibleKernel L I c0 C0 (w I) := by
    intro g I hI
    obtain ⟨s, _, c, hcI, hA, rfl⟩ := mem_useC.1 hI
    exact hs.adm _ (hSS (act_cel hSQ hcI (a4 g s c hA)))
  obtain ⟨St, s1', s2, s3⟩ := ML H HM L0 hF hcr hρ hBβ hNT hM hκ hO (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k))
    (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) (fun k _ => hSr k) (fun k _ => hθr k) hbr hmr (fun k g s c h => a3 g s c h) (Qr := K)
    (fun k hk => hQr k ((hro k).1 hk) Sd _) (fun k hk => hUr k ((hro k).1 hk)) hτ hε thr B1 B3 hBa hm1 (by
      rw [hΘ]
      linarith) (by
      rw [hΘ, hΦ]
      linarith) hmo htE (by linarith) hmA hAA hCp hCpt hCp1 (A₃ := A₃) hDd hθ hθ1 hη hKt hB0 hc0 hC0 hq hq1 hadm (d1'.trans b2') d2 ht he₁ he T hT
  refine ⟨St, s1', s2, le_trans (le_of_eq (sum_congr rfl fun I _ => ?_)) s3⟩
  have e : (fun (g : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) I => fourLinearLocalForm (L.scale I.1) (w I)
      fun k => ph (vA Gr N b' lf θ pk k g (dpt Q I))) = fun g I => fourLinearLocalForm (L.scale I.1) (w I)
        fun k => MSrc.vOut H (roS p σ) (fun k => atR Gr N b' lf.col lf k (θ k) (pk k)) (fun k => roU L V Q σ f G M M' L₂ L₃ K p _ k) k g (dpt Q I) := by
    funext g I
    exact congrArg (fourLinearLocalForm (L.scale I.1) (w I)) (funext fun k => (hV k g (dpt Q I)).symm)
  rw [e]

end

end TrilinearHilbert.Manuscript.Core

/-!
# The invisible uses of one leaf of an attempt

* `emt_use` — the size of a basic input at a use;
* `vA_cell` — the size of the whole outputs at a use;
* `cutV` — the whole outputs at the uses, as sides;
* `eIa` — the constant of their budget;
* **`att_inv`** — at the invisible uses all four whole outputs are sides, and the cell sums have a powered bound only.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg jj)
open Side (Cu Sepd)
open TagGraph (TagT)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel ph ph_ok Spl cost3 gsm)
open Sec6 (BCol Ky Vy Vx TreeP ret dL nV)
open Sec7 (emt Grow Gz Gc Czg CrtZ AcZ cB bG wG msk Crt)
open Chart (Atom)
open Sec10 (SegSet wo wT dw wW rl Hs)
open scoped Classical ENNReal NNReal

noncomputable section

/-- The constant of the budgets at the invisible uses per unit length. -/
def eIa (Kb : ℕ) (bd : LBud) (K : ℕ) : ℝ := ((5 * Kb : ℕ) : ℝ) * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ)) + 2 * bd.Θ ^ 2 * K

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
  {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

include hs in
/-- **A basic input at a use** is normalized. -/
theorem emt_use (hQ : cellInterval L Q ⊆ cellInterval L V) (i : Fin 4) {s : ℕ} {c : ℤ} (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) (hG : wd s c ++ wo L V Q ∈ G) (d : ℕ) :
    ‖Cu d (cellLeft L Q) (L.scale Q.1) s {c} (emt d (cellLeft L Q) (L.scale Q.1) (f i))‖ ^ 2 ≤ gs (L.scale Q.1) s := by
  have hr := L.scale_pos Q.1
  obtain ⟨c₁, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Ico.1 hc).1
  have c2 : c₁ < 2 ^ s := by exact_mod_cast (Finset.mem_Ico.1 hc).2
  have x1 := lpt_root (l := cellLeft L Q) hr c2
  have x2 := gi_lpt (l := cellLeft L Q) hr s (c₁ : ℤ)
  have x3 := Sec7.att_cell hs hQ i x1 (s := s) (by
    rw [x2]
    exact hG) (le_refl s) d
  rw [x2] at x3
  exact x3

variable {Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))} {N b' : ℕ} {lf : Leaf} {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)]
  {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ}

/-- **The whole outputs at a use** are bounded. -/
theorem vA_cell (hQ : cellInterval L Q ⊆ cellInterval L V) (h2 : ∀ i, ∑ a, ‖θ i a‖ ≤ 1) {bd : LBud} (hΘ : bd.Θ = 2)
    (hf : ∀ j a Γ, Fam (cellLeft L Q) (L.scale Q.1) bd.D ((atL Gr N b' lf.col lf j (θ j) (pk j)).bm a Γ) (atL Gr N b' lf.col lf j (θ j) (pk j)).birthΦ
      (atL Gr N b' lf.col lf j (θ j) (pk j)).φΦ (atL Gr N b' lf.col lf j (θ j) (pk j)).αΦ)
    (hk : ∀ j a i, Fam (cellLeft L Q) (L.scale Q.1) bd.D ((atL Gr N b' lf.col lf j (θ j) (pk j)).mkf a i) (atL Gr N b' lf.col lf j (θ j) (pk j)).birthΦ
      (atL Gr N b' lf.col lf j (θ j) (pk j)).φΦ (atL Gr N b' lf.col lf j (θ j) (pk j)).αΦ)
    (ht : ∀ j, ∑ a, ‖(atL Gr N b' lf.col lf j (θ j) (pk j)).θ a‖ ≤ bd.Θ) (k : Fin 4) (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) {s : ℕ} {c : ℤ}
    (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) (hG : wd s c ++ wo L V Q ∈ G) :
    ‖Cu _ (cellLeft L Q) (L.scale Q.1) s {c} (vA Gr N b' lf θ pk k Γ s)‖ ^ 2 ≤ 16 * gs (L.scale Q.1) s := by
  have hr := L.scale_pos Q.1
  have hg := gs_pos hr s
  by_cases hrl : rl p (σ.symm k)
  · have e : vA Gr N b' lf θ pk k Γ s = (atR Gr N b' lf.col lf k (θ k) (pk k)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ k) Γ s := if_pos hrl
    rw [e]
    refine (roll_cell (𝔏 := atR Gr N b' lf.col lf k (θ k) (pk k)) hr (lcR_bm Gr) (lcR_mk Gr) (lcR_th Gr (h2 k)) Γ s c
      (roU_cell (hs := hs) hQ hrl _ hc hG)).trans ?_
    nlinarith
  · have e : vA Gr N b' lf θ pk k Γ s = (atL Gr N b' lf.col lf k (θ k) (pk k)).rlO (fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) Γ s := if_neg hrl
    rw [e]
    have kk : ‖Cu (atL Gr N b' lf.col lf k (θ k) (pk k)).d (cellLeft L Q) (L.scale Q.1) s {c} (atL Gr N b' lf.col lf k (θ k) (pk k)).F‖ ^ 2 ≤ gs (L.scale Q.1) s := emt_use (hs := hs) hQ (σ.symm k) hc hG (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
    refine (roll_cell (𝔏 := atL Gr N b' lf.col lf k (θ k) (pk k)) hr (fun a Γ h m => (hf k a Γ).inh h m) (fun a j h m => (hk k a j).inh h m) (ht k) Γ s c (U := fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) (Q := gs (L.scale Q.1) s)
      kk).trans ?_
    rw [hΘ]
    nlinarith

/-- **The whole outputs at the uses**, as sides. -/
def cutV (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N b' : ℕ) (lf : Leaf) {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)]
    (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ) (Sd : Finset ℕ) (Ac : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℤ → Prop) (k : Fin 4) :
    Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℝ → ℂ :=
  if rl p (σ.symm k) then (atR Gr N b' lf.col lf k (θ k) (pk k)).rlP (roU L V Q σ f G M M' L₂ L₃ K p _ k) Sd Ac
  else (atL Gr N b' lf.col lf k (θ k) (pk k)).rlP (fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) Sd Ac

theorem cutV_side (Sd : Finset ℕ) (Ac : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℤ → Prop) (k : Fin 4) : PSide Sd (cutV Gr N b' lf θ pk Sd Ac k) := by
  unfold cutV
  by_cases h : rl p (σ.symm k)
  · rw [if_pos h]
    exact rlP_side
  · rw [if_neg h]
    exact rlP_side

theorem cutV_whole {Sd : Finset ℕ} {Ac : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℤ → Prop} (k : Fin 4)
    (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (s : ℕ) (c : ℤ) (hsS : s ∈ Sd) (hA : Ac Γ s c) (y : ℝ)
    (hy : gi (cellLeft L Q) (L.scale Q.1) s y = c) : cutV Gr N b' lf θ pk Sd Ac k Γ s y = ph (vA Gr N b' lf θ pk k Γ s) y := by
  by_cases h : rl p (σ.symm k)
  · have e1 : cutV Gr N b' lf θ pk Sd Ac k = (atR Gr N b' lf.col lf k (θ k) (pk k)).rlP (roU L V Q σ f G M M' L₂ L₃ K p _ k) Sd Ac := if_pos h
    have e2 : vA Gr N b' lf θ pk k Γ s = (atR Gr N b' lf.col lf k (θ k) (pk k)).rlO (roU L V Q σ f G M M' L₂ L₃ K p _ k) Γ s := if_pos h
    rw [e1, e2]
    exact rlP_whole hsS hA y hy
  · have e1 : cutV Gr N b' lf θ pk Sd Ac k = (atL Gr N b' lf.col lf k (θ k) (pk k)).rlP (fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) Sd Ac := if_neg h
    have e2 : vA Gr N b' lf θ pk k Γ s = (atL Gr N b' lf.col lf k (θ k) (pk k)).rlO (fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) Γ s := if_neg h
    rw [e1, e2]
    exact rlP_whole hsS hA y hy

variable {i₀ : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)}
  {at₁ : ∀ i : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N), Atom (Fin (Sec7.lvx (Sec7.gn (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i)).1.1)}
  {ρ : ∀ Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col, Fin 4 → Fin Γ.2.1.1.1 → ℝ}
  {gau : ∀ g, Gau ((atS Gr N b' lf θ pk i₀ at₁ ρ).dg g)}
  {ex : Adr (fun j => ((atS Gr N b' lf θ pk i₀ at₁ ρ).loc j).d) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (atS Gr N b' lf θ pk i₀ at₁ ρ).N → FExp}
  {α₀ : ℝ} {pI : Inp} {nB : ℕ} {Sd : Finset ℕ} {bd : LBud} {Az : ℝ}

/-- **The invisible uses of one leaf.**  `L0` are the conditions of the localized outputs, as for the visible uses. -/
theorem att_inv (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hQ : cellInterval L Q ⊆ cellInterval L V) (hGQ : wo L V Q ∈ G) (hSS : S ⊆ S₀)
    (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) (h1 : ∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P)
    (h2 : ∀ i, ∑ a, ‖θ i a‖ ≤ 1) {hw0 : 0 < L.scale Q.1} (hKb : 1 ≤ pI.K) (S1 : ∀ s ∈ Sd, 4 * pI.K ≤ s)
    (L0 : ∀ j, ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀).Loc hw0 pI nB Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd true) j bd Az)
    (hΘ : bd.Θ = 2)
    (hsep : ∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀)
    (hE : 0 < eIa pI.K bd K) {m : ℝ} (hm : 16 ≤ m) {pe : ℝ} (hq : 2 / 3 ≤ pe) {t : ℝ≥0∞} (ht : t ≠ 0 ∧ t ≠ ⊤) :
    ∃ 𝒞 : Finset GridCell, ∑ J ∈ 𝒞, ENNReal.ofReal (L.scale J.1) ≤ 3 * (ENNReal.ofReal (L.scale Q.1) / t) ∧
      Spl L 𝒞 (univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false))) pe
        (gsm (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false)) fun g I => fourLinearLocalForm (L.scale I.1) (w I)
          fun k => ph (vA Gr N b' lf θ pk k g (dpt Q I))) 0
        (cost3 pe t (ENNReal.ofReal (kernelBound C0) * ENNReal.ofReal m ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eIa pI.K bd K)) (ENNReal.ofReal (eIa pI.K bd K))
          (ENNReal.ofReal (eIa pI.K bd K)) * ENNReal.ofReal (L.scale Q.1)) := by
  have hw := L.scale_pos Q.1
  -- the uses
  have a3 : ∀ g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false g s c → CrtZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g s c :=
    fun g s c h => Sec7.acz_crt h.2.1
  have a4 : ∀ {g s c}, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false g s c → wd s c ++ wo L V Q ∈ G := fun h =>
    Sec7.att_word hs hQ hSS hSQ h.2.1.2.1
  -- the matched masks are empty
  have hinv : ∀ k g s c, acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false g s c → pads (atL Gr N b' lf.col lf k (θ k) (pk k)).bm g
      ((stdS pI.K).ub (stdB pI.K s)) (gi (cellLeft L Q) (L.scale Q.1) ((stdS pI.K).ub (stdB pI.K s)) (lpt (cellLeft L Q) (L.scale Q.1) s c)) = ∅ := by
    intro k g s c hA
    have hv : ¬ vis P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K g s c := fun h => Bool.false_ne_true (hA.2.2.1 h)
    have k1 := (L0 k).pad g ((stdS pI.K).ub (stdB pI.K s)) (gi (cellLeft L Q) (L.scale Q.1) ((stdS pI.K).ub (stdB pI.K s)) (lpt (cellLeft L Q) (L.scale Q.1) s c))
    refine eq_empty_iff_forall_notMem.2 fun i hi => ?_
    obtain ⟨i', hi', _⟩ := mem_map.1 (k1 hi)
    exact hv ⟨k, i', hi'⟩
  have c3 : 0 ≤ 2 * bd.Θ ^ 2 * (K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  have c2 : 0 ≤ ((5 * pI.K : ℕ) : ℝ) * (bd.Θ ^ 2 * (2 * Side.vwD bd.D (bd.m + 1) ^ 2 * bd.Φ)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (L0 0).Φ0))
  -- the budgets
  have hbud : ∀ k, ∑ g, ∑ s ∈ Sd, ∫⁻ y, ‖cutV Gr N b' lf θ pk Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) k g s y‖ₑ ^ 2 ≤
      ENNReal.ofReal (eIa pI.K bd K * L.scale Q.1) := by
    intro k
    by_cases h : rl p (σ.symm k)
    · have e : cutV Gr N b' lf θ pk Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) k = (atR Gr N b' lf.col lf k (θ k) (pk k)).rlP
          (roU L V Q σ f G M M' L₂ L₃ K p _ k) Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) := if_pos h
      rw [e]
      refine (roll_total (𝔏 := atR Gr N b' lf.col lf k (θ k) (pk k)) hw (lcR_mk Gr) (lcR_sepd Gr (h1 k) (hsep k)) (lcR_th Gr ((h2 k).trans (by
        rw [hΘ]
        norm_num : (1 : ℝ) ≤ bd.Θ))) a3 (roU_sum (hs := hs) hQ hGQ h _ Sd _)).trans (ENNReal.ofReal_le_ofReal ?_)
      have e2 : 2 * bd.Θ ^ 2 * ((K : ℝ) * L.scale Q.1) = 2 * bd.Θ ^ 2 * K * L.scale Q.1 := by ring
      rw [e2]
      refine mul_le_mul_of_nonneg_right ?_ hw.le
      unfold eIa
      linarith
    · have e : cutV Gr N b' lf θ pk Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) k = (atL Gr N b' lf.col lf k (θ k) (pk k)).rlP
          (fun _ => (atL Gr N b' lf.col lf k (θ k) (pk k)).F) Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) := if_neg h
      rw [e]
      refine (inv_bud (𝔏 := atL Gr N b' lf.col lf k (θ k) (pk k)) hw hKb (L0 k).D2 (L0 k).sepd (L0 k).msk (L0 k).len (L0 k).th (L0 k).nF S1 a3 (hinv k)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw.le))
      unfold eIa
      linarith
  -- the kernels
  have hadm : ∀ g, ∀ I ∈ useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf pI.K Sd false) g, AdmissibleKernel L I c0 C0 (w I) := by
    intro g I hI
    obtain ⟨s, _, c, hcI, hA, rfl⟩ := mem_useC.1 hI
    exact hs.adm _ (hSS (act_cel hSQ hcI hA.2.1.2.1))
  exact inv_spl (V := fun k g s => ph (vA Gr N b' lf θ pk k g s)) (cutV_side Sd _) hE hbud (fun k g s c hsS hA y hy => cutV_whole k g s c hsS hA y hy)
    (fun k g I hI => by
      obtain ⟨s, _, c, hcI, hA, rfl⟩ := mem_useC.1 hI
      show s1 L (ph (vA Gr N b' lf θ pk k g (dpt Q (cel L Q s c)))) (cel L Q s c) ≤ ENNReal.ofReal m
      rw [dpt_cel]
      exact (s1_cu (vA_cell hQ h2 hΘ (fun j => (L0 j).fam) (fun j => (L0 j).msk) (fun j => (L0 j).th) k g hcI (a4 hA))).trans (ENNReal.ofReal_le_ofReal hm))
    hc0 hC0 hq hadm ht

end Attempt

end

end TrilinearHilbert.Manuscript.Core

/-!
# The mode construction for one leaf of an attempt

* `gd_ex` — an active group forces a main column to exist;
* **`att_data`** — the offsets, the gauges, the expansions of Lemma 8.1 and all conditions `Loc`, for one leaf of an attempt.  The accuracy `κ` of the
  gauges is chosen after the budget `c₀` of the source, and the tolerances `cr, e₀, κ₀` after the budget `C` of the modes.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg jj)
open Side (Cu Sepd)
open TagGraph (TagT)
open TagPath (pathH)
open Sec6 (BCol Ky Vy Vx TreeP ret dL dM nV pM)
open Sec7 (Grow Gz Gc Czg CrtZ AcZ cB bG wG msk Crt Lw)
open Chart (Atom facC)
open Separate (IsRes)
open Sec10 (SegSet wo wT dw wW rl Hs)
open Quasi (qp)
open scoped Classical ENNReal NNReal

noncomputable section

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
  {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

/-- **An active group forces a main column to exist.** -/
theorem gd_ex {N b' c : ℕ} {Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' c} {h : ℕ} {m : ℤ} (hN : h ≤ N)
    (hA : AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ h m) : Nonempty (Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)) := by
  have h1 : Γ.2.1.1 ∈ (atB hs Q).vl (wd h m) := Sec7.cz_mem (T := atT P Hed Kd hs Q hd) hA.2.2.2
  have h2 := (BCol.mem_vl (B := atB hs Q) (wd h m)).1 h1
  obtain ⟨k, hk, _⟩ := mem_image.1 h2
  obtain ⟨i, _⟩ := Sec7.gn_ex (S := atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) (cat := cat) hN hA.1 (g := Sum.inl k) hk
  exact ⟨i⟩

set_option maxHeartbeats 2000000 in
/-- **The mode construction for one leaf of an attempt.** -/
theorem att_data (c₀ c : ℕ) (hcc : c₀ ≤ c) : ∃ C : ℕ, c ≤ C ∧ ∀ {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell}
    {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
    {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
    (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))} (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))),
    cellInterval L Q ⊆ cellInterval L V → wo L V Q ∈ G → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) → 0 < P →
    -- the catalogue and the heights of the attempt, as in `att_src`
    (∀ u, ∀ c ∈ cat u, IsRes c.res) → ∀ {ν : ℝ}, (∀ u, ((cat u).length : ℝ) ≤ ν) → 3 * Hs m₀ K ≤ Hed → 1 ≤ Hed →
    Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K))) ≤ Kd → ∀ {Ht : ℕ} {y : ℝ}, 0 ≤ y → 1 ≤ Ht → 3 * Hs m₀ K ≤ Ht →
    (∀ v : Vy (3 * Hs m₀ K), facC v.1.1 (3 * Hs m₀ K) 2 ≤ Ht) →
    pathH (Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K)))) ((Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K))) + 2) * dM (Hs m₀ K)) Hed ≤ Ht →
    (Ht : ℝ) ≤ qp c₀ y → ((dM (Hs m₀ K) + dM (Hs m₀ K) : ℕ) : ℝ) ≤ pol c₀ y → max (Real.exp K) 1 ≤ qp c₀ y → ((4 * Hs m₀ K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ qp c₀ y →
    -- the leaf
    ∀ {lf : Leaf} {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ},
    (∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P) → (∀ i, ∑ a, ‖θ i a‖ ≤ 1) →
    -- the parameters of the modes
    ∀ {κ : ℝ}, 1 ≤ κ → κ ≤ qp c y → ∀ {Mm : ℝ} {dq I₀ : ℕ} {cr e₀ U₀ κ₀ : ℝ}, 1 ≤ Mm → ((4 * Hs m₀ K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ Mm →
    dM (Hs m₀ K) + dM (Hs m₀ K) ≤ dq → 0 ≤ cr → 0 < e₀ → 0 < κ₀ →
    -- the budgets of the localized outputs, the separation and the depths
    ∀ {N b' Qn Nc : ℕ} {bd : LBud}, (∀ i u, ((atB hs Q).ls i u).length ≤ Qn) → (∀ u, (cat u).length ≤ Nc) → 2 ≤ bd.D → cB 5 (Hs m₀ K) + 1 ≤ bd.D →
    ((4 * Qn + Nc : ℕ) : ℝ) ≤ bd.D → max (Real.exp K) 1 ≤ bd.D → (∀ i, (lf.wd i).length + 1 ≤ bd.m) → bd.Θ = 2 → bd.Φ = 1 →
    ∀ {M₀ : ℝ}, (∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀) →
    4 * M₀ ≤ bd.NG → ∀ {Sd : Finset ℕ} {nB : ℕ}, (∀ s ∈ Sd, 4 * (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K ≤ s) → nB * (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K ≤ N →
    ∀ i₀ : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N),
    ∃ (at₁ : ∀ i : Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N), Atom (Fin (Sec7.lvx (Sec7.gn (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i)).1.1))
      (ρ : ∀ Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col, Fin 4 → Fin Γ.2.1.1.1 → ℝ) (gau : ∀ g, Gau ((atS Gr N b' lf θ pk i₀ at₁ ρ).dg g))
      (ex : Adr (fun j => ((atS Gr N b' lf θ pk i₀ at₁ ρ).loc j).d) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (atS Gr N b' lf θ pk i₀ at₁ ρ).N → FExp)
      (α₀ : ℝ) (Df : ℕ) (δc WΦ : ℝ) (H : ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀).Ok (stdI C y Mm dq I₀ cr e₀ U₀ κ₀) (3 * Ht) Df (4 * Hs m₀ K + ⌊ν⌋₊) δc WΦ),
      0 ≤ δc ∧ δc ≤ 1 / κ ∧ |α₀| ≤ 1 ∧ (Df : ℝ) ≤ qp C y ∧ 0 ≤ WΦ ∧ WΦ ≤ qp (c₀ + c₀) y ∧
        (∀ j, ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀).Loc H.w0 (stdI C y Mm dq I₀ cr e₀ U₀ κ₀) nB Sd
          (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd true) j bd (MSrc.azB (4 * Hs m₀ K + ⌊ν⌋₊) WΦ bd)) ∧
        ∀ j, MSrc.OfsOk ((atS Gr N b' lf θ pk i₀ at₁ ρ).toM gau ex α₀) (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd
          (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd true) j κ := by
  obtain ⟨C, hcC, HM⟩ := msrc_ex c₀ c hcc
  refine ⟨C, hcC, ?_⟩
  intro c0 C0 qe η K N₁ L V Q S₀ S w σ f Y G M M' L₂ L₃ m₀ P d1 Hed Kd b hs hd p X₁ X₂ 𝒟 cat Gr hQ hGQ hSS hSQ hP hR ν hν hHed hH1 hKd Ht y hy g1 g2 g3 g4
    g5 g6 g7 g8 lf 𝒜 _ θ pk h1 h2 κ hκ1 hκ2 Mm dq I₀ cr e₀ U₀ κ₀ hMm hDMm hdq r0 r1 r2 N b' Qn Nc bd hQn hNc d0 d1' d2 d3 hm1 hΘ hΦ M₀ hsep hNG Sd nB S1 htop i₀
  have hw := L.scale_pos Q.1
  -- the atoms and the offsets
  obtain ⟨at₁, HS⟩ := Sec7.att_src hs hd p X₁ X₂ 𝒟 Gr hP hR hν hHed hH1 hKd hy g1 g2 g3 g4 g5 g6 g7 g8 N b' i₀
  obtain ⟨ρ, ρ1, ρ2⟩ := ofs_src hκ1 (fun j => atL Gr N b' lf.col lf j (θ j) (pk j)) (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd
    (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N b' lf (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd true) (fun Γ => Γ.2.1.1.1) fun Γ i => Γ.2.1.1.2.θ i
  have hS : (atS Gr N b' lf θ pk i₀ at₁ ρ).Ok c₀ y Ht (4 * Hs m₀ K + ⌊ν⌋₊) := HS lf θ pk (fun j => Sec7.emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm j))) ρ ρ1
  have hdm : ∀ v : Vy (3 * Hs m₀ K), v.1.1 ≤ dM (Hs m₀ K) := fun v => Nat.le_floor (by
    have h1 := v.2.dim
    rwa [Fintype.card_fin] at h1)
  have hdims : ∀ q g, (atS Gr N b' lf θ pk i₀ at₁ ρ).pd q + (atS Gr N b' lf θ pk i₀ at₁ ρ).dg g ≤ dq := fun q g =>
    (Nat.add_le_add (hdm (Sec7.lvx (Sec7.gn (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N q.2))) (hdm g.2.1)).trans hdq
  obtain ⟨gau, ex, α₀, Df, δc, WΦ, e1, e2, e3, e4, e5, e6, H⟩ := HM (atS Gr N b' lf θ pk i₀ at₁ ρ) y Ht (4 * Hs m₀ K + ⌊ν⌋₊) hS Mm dq hMm hDMm hdims I₀ cr e₀ U₀ κ₀ r0 r1 r2 κ hκ1 hκ2
  refine ⟨at₁, ρ, gau, ex, α₀, Df, δc, WΦ, H, H.δ0, e2, abs_le.2 ⟨le_trans (by norm_num) H.α0.le, e3⟩, e4, e5, e6, fun j => ?_, fun j => ?_⟩
  · -- the conditions of the localized outputs
    refine Sec7.srcG_full Gr lf h1 h2 (fun j => Sec7.emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm j))) i₀ at₁ ρ rfl gau ex α₀ H hQn hNc d0 d1' d2 d3 hm1 hΘ.ge
      (by rw [hΦ]; exact zero_le_one) hP hsep hNG (fun Γ s m hA => ⟨hA.2.1, hA.2.2.2 rfl⟩) (fun Γ s m hA => ?_) S1 htop (fun j => ?_) j ?_
    · obtain ⟨c1, c2⟩ := Finset.mem_Ico.1 hA.2.1.1
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le c1
      refine ⟨n, ?_, hn⟩
      rw [hn] at c2
      exact_mod_cast c2
    · rw [hΦ]
      exact Sec7.att_nF hs hQ hGQ (σ.symm j) _
    · rw [hΦ]
      exact Sec7.att_inpB hs hQ hSS hSQ (i := σ.symm j) rfl fun Γ s m hA => hA.2.1.2.1
  · exact ofs_okS (𝔰 := atS Gr N b' lf θ pk i₀ at₁ ρ) (fun Γ => ⟨(e1 Γ).1, (e1 Γ).2.1, (e1 Γ).2.2.2⟩) ρ2 j

end Attempt

end

end TrilinearHilbert.Manuscript.Core

/-!
# The sum over the leaves of an attempt

* `leafE` — the estimate of the visible or of the invisible uses of one leaf outside stopped cells;
* `total_eq` — formula (14) at a cell of the attempt as a sum over the leaves and the two kinds of uses;
* **`leafE_of`**, `leafE_none` — the estimate of a leaf from those of its visible and invisible uses, and the case without main columns;
* **`att_sum`** — the active form of an attempt outside stopped cells, from the estimates of the leaves: the cells of small depth are estimated trivially,
  and the error of Proposition 6.8 is added.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg srch)
open TagGraph (TagT)
open Near (dpt ph gsm)
open Sec6 (Ky Vy Vx TreeP ret dL nV)
open Sec7 (Grow cB)
open Sec10 (SegSet wo wT dw rl Hs actF depth_le dw_add wo_length)
open scoped Classical ENNReal

noncomputable section

section Attempt

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
  {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

/-- The cell sum of the visible (`o` true) or invisible uses of a leaf. -/
def leafZ (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N Kb : ℕ) (Sd : Finset ℕ) (lf : Leaf) {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)]
    (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ) (o : Bool) : GridCell → ℂ :=
  gsm (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf Kb Sd o)) fun g I => fourLinearLocalForm (L.scale I.1) (w I)
    fun k => ph (vA Gr N (nb d1 m₀ K) lf θ pk k g (dpt Q I))

/-- **The estimate of one leaf**: averages which represent the leaf, and for both kinds of uses a bound `B` outside stopped cells of length `a |Q|`,
for every set `T` of cells. -/
def leafE (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N Kb : ℕ) (Sd : Finset ℕ) (ηm : ℝ≥0∞) (a : ℝ) (B : ℝ≥0∞) (lf : Leaf) : Prop :=
  ∃ (𝒜 : Fin 4 → Type) (_ : ∀ i, Fintype (𝒜 i)) (θ : ∀ i, 𝒜 i → ℂ) (pk : ∀ i, 𝒜 i → List ℕ),
    (∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P) ∧
    (∀ i (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ i a • Catalog.act Pr (Sec7.zw w' (pk i a)) x) ∧
    ∀ (o : Bool) (T : Finset GridCell), ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ a * L.scale Q.1 ∧
      ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min ηm ‖leafZ Gr N Kb Sd lf θ pk o I‖ₑ ≤ B

/-- **The two kinds of uses give the estimate of the leaf.**  `hv` is the conclusion of `att_vis`, `hi` that of `att_inv`. -/
theorem leafE_of {Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))} {N Kb : ℕ} {Sd : Finset ℕ}
    {ηm B : ℝ≥0∞} {a : ℝ} {lf : Leaf} {𝒜 : Fin 4 → Type} [i𝒜 : ∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ}
    (h1 : ∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P)
    (h3 : ∀ i (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ i a • Catalog.act Pr (Sec7.zw w' (pk i a)) x)
    (hv : ∀ T ⊆ univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf Kb Sd true)), ∃ St : Finset GridCell,
      (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧ ∑ J ∈ St, L.scale J.1 ≤ a * L.scale Q.1 ∧
        ∑ I ∈ offS L T St, ENNReal.ofReal (L.scale I.1) * min ηm ‖leafZ Gr N Kb Sd lf θ pk true I‖ₑ ≤ B)
    {pe : ℝ} {Pw : ℝ≥0∞} (hq : 0 < pe) (hq1 : pe ≤ 1) (hi : ∃ 𝒞 : Finset GridCell, ∑ J ∈ 𝒞, ENNReal.ofReal (L.scale J.1) ≤ ENNReal.ofReal (a * L.scale Q.1) ∧
      Near.Spl L 𝒞 (univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf Kb Sd false))) pe (leafZ Gr N Kb Sd lf θ pk false) 0 Pw)
    (ha : 0 ≤ a) (ha1 : a < 1) (hB : ηm ^ (1 - pe) * Pw ≤ B) : leafE Gr N Kb Sd ηm a B lf := by
  refine ⟨𝒜, i𝒜, θ, pk, h1, h3, fun o T => ?_⟩
  cases o with
  | true =>
    obtain ⟨St, k1, k2, k3⟩ := hv (T ∩ univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf Kb Sd true))) inter_subset_right
    exact ⟨St, k1, k2, stop_all T St k3⟩
  | false =>
    obtain ⟨𝒞, c1, c2⟩ := hi
    obtain ⟨St, k1, k2, k3⟩ := spl_stop hq hq1 c2 (fun I hI => by
      obtain ⟨g, _, hg⟩ := mem_biUnion.1 hI
      exact use_below g I hg) c1 ha ha1 (T ∩ univ.biUnion (useC L Q Sd (acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf Kb Sd false))) inter_subset_right
    refine ⟨St, k1, k2, stop_all T St (k3.trans ?_)⟩
    rw [zero_add]
    exact hB

set_option maxHeartbeats 2000000 in
/-- **An attempt without main columns** has no uses. -/
theorem leafE_none {Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))} {N Kb : ℕ} {Sd : Finset ℕ} (hN : ∀ s ∈ Sd, s ≤ N)
    (hg : ¬ Nonempty (Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N))) (hP : 0 < P) {ηm B : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) (lf : Leaf) :
    leafE Gr N Kb Sd ηm a B lf := by
  choose 𝒜 i𝒜 θ pk h1 _ h3 using fun i : Fin 4 => Sec7.pads_ex hP ((lf.wd i).length + 1)
  refine ⟨𝒜, i𝒜, θ, pk, h1, fun i Pr w' hw' x => h3 i Pr w' hw' x, fun o T => ⟨∅, fun J hJ => absurd hJ (notMem_empty J), ?_, ?_⟩⟩
  · rw [sum_empty]
    exact mul_nonneg ha (L.scale_pos Q.1).le
  · refine le_trans (le_of_eq (sum_eq_zero fun I _ => ?_)) bot_le
    have h0 : leafZ Gr N Kb Sd lf θ pk o I = 0 := by
      refine sum_eq_zero fun g _ => if_neg fun hI => hg ?_
      obtain ⟨s, hsS, c, _, hA, _⟩ := mem_useC.1 hI
      exact gd_ex (cat := cat) (hN s hsS) hA.2.1
    rw [h0, enorm_zero, min_eq_right zero_le, mul_zero]

set_option maxHeartbeats 2000000 in
/-- **The active form of an attempt**, from the estimates of its leaves.  `St₀` are the stopped cells of `attempt_loc`. -/
theorem att_sum (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hQ : cellInterval L Q ⊆ cellInterval L V) (hSS : S ⊆ S₀) (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q)
    (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (hbad : ∀ u ∈ ret (wT L S Q) 𝒟, ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u)
    -- the conclusions of `attempt_loc`
    {St₀ : Finset GridCell} {a₀ ex : ℝ} (hSt : ∀ J ∈ St₀, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) (hSt' : ∑ J ∈ St₀, L.scale J.1 ≤ a₀ * L.scale Q.1)
    (hret : ∀ I ∈ S, (¬ ∃ J ∈ St₀, cellInterval L I ⊆ cellInterval L J) → wo L Q I ∈ ret (wT L S Q) 𝒟) {n : ℕ}
    (herr : ∑ I ∈ S.filter (fun I => ¬ ∃ J ∈ St₀, cellInterval L I ⊆ cellInterval L J), L.scale I.1 * ‖actF L V w σ f G M M' L₂ L₃ K p I -
      (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).total (σ 0) n (wo L Q I) (cat (wo L Q I))‖ ≤ ex * L.scale Q.1)
    -- the depths
    {N Kb : ℕ} {Sd : Finset ℕ} (hSd : ∀ I ∈ S, 4 * Kb ≤ dw Q I → dw Q I ∈ Sd) (hN : ∀ s ∈ Sd, s ≤ N)
    -- the leaves
    {ηm B : ℝ≥0∞} {a : ℝ} (hL : ∀ lf ∈ srch n 1 ((dL d1 (Hs m₀ K)) ^ 30) (σ 0) none (fun _ => []), leafE Gr N Kb Sd ηm a B lf) :
    ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧
      ∑ J ∈ St, L.scale J.1 ≤ (a₀ + ((srch n 1 ((dL d1 (Hs m₀ K)) ^ 30) (σ 0) none (fun _ => [])).length * 2 : ℕ) * a) * L.scale Q.1 ∧
      ∑ I ∈ offS L S St, ENNReal.ofReal (L.scale I.1) * min ηm ‖actF L V w σ f G M M' L₂ L₃ K p I‖ₑ ≤
        ((srch n 1 ((dL d1 (Hs m₀ K)) ^ 30) (σ 0) none (fun _ => [])).length * 2 : ℕ) * B + ENNReal.ofReal (ex * L.scale Q.1) +
          (4 * Kb : ℕ) * ηm * ENNReal.ofReal (L.scale Q.1) := by
  obtain ⟨Lf, hLf⟩ : ∃ Lf, Lf = srch n 1 ((dL d1 (Hs m₀ K)) ^ 30) (σ 0) none (fun _ => []) := ⟨_, rfl⟩
  rw [← hLf] at hL ⊢
  choose 𝒜 i𝒜 θ pk h1 h3 hE using fun i : Fin Lf.length => hL Lf[i.1] (List.getElem_mem i.2)
  -- the deep cells
  obtain ⟨T, hT⟩ : ∃ T, T = S.filter fun I => 4 * Kb ≤ dw Q I := ⟨_, rfl⟩
  have hTS : T ⊆ S := by
    rw [hT]
    exact filter_subset _ _
  have hoff : ∀ I ∈ offS L T St₀, I ∈ S ∧ dw Q I ∈ Sd ∧ wo L Q I ∈ ret (wT L S Q) 𝒟 := by
    intro I hI
    obtain ⟨g1, g2⟩ := mem_filter.1 hI
    have g3 := g1
    rw [hT] at g3
    obtain ⟨g4, g5⟩ := mem_filter.1 g3
    exact ⟨g4, hSd I g4 g5, hret I g4 g2⟩
  -- formula (14) at a cell
  have htot : ∀ I ∈ offS L T St₀, (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).total (σ 0) n (wo L Q I) (cat (wo L Q I)) =
      ∑ q : Fin Lf.length × Bool, leafZ Gr N Kb Sd Lf[q.1.1] (θ q.1) (pk q.1) q.2 I := by
    intro I hI
    obtain ⟨g1, g2, g3⟩ := hoff I hI
    have e1 : (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).total (σ 0) n (wo L Q I) (cat (wo L Q I)) =
        (Lf.map fun lf => (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).part (wo L Q I) (cat (wo L Q I)) lf).sum := by
      rw [hLf]
      rfl
    rw [e1, ← Fin.sum_univ_fun_getElem, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have e2 := part_eq (hs := hs) (hd := hd) (p := p) (X₁ := X₁) (X₂ := X₂) (𝒟 := 𝒟) hc0 hC0 hQ hSS hSQ Gr hbad g1 g3 (hN _ g2) Lf[i.1] (h1 i) (h3 i)
    have hdp : dpt Q I = dw Q I := rfl
    have hz : ∀ Γ : Sec7.Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N (nb d1 m₀ K) Lf[i.1].col, fourLinearLocalForm (L.scale I.1) (w I) (fun s => ph (vA Gr N (nb d1 m₀ K) Lf[i.1] (θ i) (pk i) s Γ (dw Q I))) =
        (fun (g : Sec7.Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N (nb d1 m₀ K) Lf[i.1].col) (I : GridCell) => fourLinearLocalForm (L.scale I.1) (w I) fun k => ph (vA Gr N (nb d1 m₀ K) Lf[i.1] (θ i) (pk i) k g (dpt Q I))) Γ I := fun _ => by
      beta_reduce
      rw [hdp]
    rw [Fintype.sum_bool]
    refine e2.trans ((sum_congr rfl fun Γ _ => hz Γ).trans ?_)
    exact part_split (hs := hs) (hd := hd) (p := p) (X₁ := X₁) (X₂ := X₂) (𝒟 := 𝒟) (cat := cat) (P := P) (Hed := Hed) (Kd := Kd) (S := S)
      (N := N) (b' := nb d1 m₀ K) (Kb := Kb) (lf := Lf[i.1]) (hSQ I g1) g2
      (fun (g : Sec7.Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N (nb d1 m₀ K) Lf[i.1].col) (I : GridCell) =>
        fourLinearLocalForm (L.scale I.1) (w I) fun k => ph (vA Gr N (nb d1 m₀ K) Lf[i.1] (θ i) (pk i) k g (dpt Q I)))
  -- the error of Proposition 6.8
  have her : ∑ I ∈ offS L T St₀, ENNReal.ofReal (L.scale I.1) * ‖actF L V w σ f G M M' L₂ L₃ K p I -
      (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).total (σ 0) n (wo L Q I) (cat (wo L Q I))‖ₑ ≤ ENNReal.ofReal (ex * L.scale Q.1) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal herr)
    rw [ENNReal.ofReal_sum_of_nonneg fun I _ => mul_nonneg (L.scale_pos I.1).le (norm_nonneg _)]
    refine le_trans (sum_le_sum fun I _ => ?_) (sum_le_sum_of_subset (filter_subset_filter _ hTS))
    rw [ENNReal.ofReal_mul (L.scale_pos I.1).le, ofReal_norm]
  obtain ⟨St, k0, k1, k2, k3⟩ := leaves_sum (univ : Finset (Fin Lf.length × Bool)) (T := T) (Z := actF L V w σ f G M M' L₂ L₃ K p)
    (er := fun I => actF L V w σ f G M M' L₂ L₃ K p I - (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).total (σ 0) n (wo L Q I) (cat (wo L Q I)))
    (z := fun q => leafZ Gr N Kb Sd Lf[q.1.1] (θ q.1) (pk q.1) q.2) (η := ηm) (B := fun _ => B) hSt hSt' (fun I hI => by
      rw [← htot I hI]
      exact (add_sub_cancel _ _).symm) her fun q _ => hE q.1 q.2 (offS L T St₀)
  have hcard : (univ : Finset (Fin Lf.length × Bool)).card = Lf.length * 2 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [hcard] at k2
  rw [sum_const, hcard, nsmul_eq_mul] at k3
  refine ⟨St, k1, k2, ?_⟩
  -- the deep and the shallow cells
  rw [← sum_filter_add_sum_filter_not (offS L S St) fun I => 4 * Kb ≤ dw Q I]
  refine add_le_add (le_trans (sum_le_sum_of_subset fun I hI => ?_) k3) ?_
  · obtain ⟨g1, g2⟩ := mem_filter.1 hI
    obtain ⟨g3, g4⟩ := mem_filter.1 g1
    refine mem_filter.2 ⟨?_, g4⟩
    rw [hT]
    exact mem_filter.2 ⟨g3, g2⟩
  · refine shallow (Q := Q) (n := 4 * Kb) (fun I hI => hSQ I (mem_filter.1 (mem_filter.1 hI).1).1) (fun I hI => ?_) _ ηm
    obtain ⟨g1, g2⟩ := mem_filter.1 hI
    have g3 := dw_add (depth_le (hSQ I (mem_filter.1 g1).1))
    have g4 : dw Q I < 4 * Kb := not_le.1 g2
    omega

end Attempt

end

end TrilinearHilbert.Manuscript.Core

/-!
# The numerical conditions for the leaves of an attempt

* `LPar` — the free parameters in the estimate of one leaf;
* `LeafNum` — all numerical conditions of `att_vis` and `att_inv`, without the length of the root cell;
* **`att_leafE`** — the estimate of a leaf from `att_data`, `att_vis`, `att_inv` under these conditions.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg Budget srch jj)
open Side (Cu SideC nst Sepd)
open TagGraph (TagT)
open TagPath (pathH)
open LocalFit (ca cr cr_pos)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel ph ph_ok Spl L72 nb19 cost3 bx4 pb gsm)
open Sec6 (BCol Ky Vy Vx TreeP ret dL dM nV pM)
open Sec7 (emt Grow lnn Gz Gc Czg CrtZ AcZ cB bG wG msk Crt srcG Lw)
open Chart (Atom facC)
open Separate (IsRes)
open Sec10 (SegSet wo wT dw wW rl Hs Ys)
open Quasi (qp)
open scoped Classical ENNReal NNReal

noncomputable section

/-- The free parameters in the estimate of a leaf. -/
structure LPar where
  τ : ℝ
  ε : ℝ
  θ : ℝ
  t : ℝ
  Ac : ℝ
  Cp : ℝ
  m : ℝ
  mo : ℝ
  Dd : ℕ
  Kt : ℕ
  A₃ : ℕ
  nc : ℕ
  nl : ℕ
  E : ℝ≥0
  Mn : ℝ≥0
  tp : ℝ≥0
  Ab : ℝ≥0∞
  Pw : ℝ≥0∞

/-- The square of the amplitude bound of the frozen outputs. -/
def mSq (bd : LBud) (Dm : ℕ) (WΦ α₀ : ℝ) : ℝ := 3 * (bd.Θ ^ 2 * bd.Φ + 4 * MSrc.azB Dm WΦ bd + bd.Bβ ^ 2 * (1 + |α₀|) ^ 2)

/-- The bound for the amplitudes at the active cells. -/
def aTop (pI : Inp) (bd : LBud) (Dm : ℕ) (WΦ α₀ : ℝ) : ℝ := aMx pI bd (4 * MSrc.azB Dm WΦ bd) (bd.Bβ ^ 2 * (1 + |α₀|) ^ 2)

/-- **The numerical conditions for one leaf.**  `Bc, Bh` are the bounds of the two catalogues, `X` is the accuracy of the attempt, `a` bounds the
relative length of the stopped cells and `B` is the bound per unit length. -/
structure LeafNum (C₁ C₂ Cres c0 C0 pe q : ℝ) (Cq : ℝ≥0∞) (K m₀ N₁ P Ls : ℕ) (η X τ₂ Bc Bh : ℝ) (pI : Inp) (bd : LBud) (Dm Mt : ℕ) (κ α₀ : ℝ) (Df : ℕ)
    (δc WΦ : ℝ) (lf : Leaf) (o : LPar) (a ηm : ℝ) (B : ℝ≥0∞) : Prop where
  res : Cres * ((pI.dm : ℝ) + 1) ^ 2 ≤ pI.cr
  bβ : Real.sqrt (Dm * WΦ * MSrc.azB Dm WΦ bd) * Df ≤ bd.Bβ
  bβ0 : 0 ≤ bd.Bβ
  nt : bd.NG * pI.D ≤ bd.NT
  τ0 : 0 < o.τ
  ε0 : 0 < o.ε
  thr : 32 * ((8 * (pI.κ ^ 2 * (pI.D * pI.W)) + pI.e₀) * bd.Bβ ^ 2) ≤ o.τ ^ 2
  sup : mSq bd Dm WΦ α₀ ≤ o.m
  m16 : 16 ≤ o.mo
  mo1 : o.mo ≤ o.m
  moE : o.t * eBa pI bd Dm WΦ δc κ Mt K ≤ o.mo
  mA : 4 * Real.sqrt o.m ≤ o.Ac
  aA : aTop pI bd Dm WΦ α₀ ≤ o.Ac
  top : cTop pI bd o.τ o.Ac o.ε ≤ o.Cp
  sq : 16 * (o.t * eBa pI bd Dm WΦ δc κ Mt K) ≤ o.Cp
  Cp1 : 1 ≤ o.Cp
  dd : (bd.NT : ℝ) ≤ tw (2 * o.Dd)
  θ0 : 0 < o.θ
  θ1 : o.θ ≤ 1 / 240
  kt : 1 ≤ o.Kt
  e0 : 0 < eBa pI bd Dm WΦ δc κ Mt K
  i0 : 0 < eIa pI.K bd K
  t0 : 0 < o.t
  a1 : a < 1
  len : 4 * o.ε + (20 / o.t + 6 * o.nl / o.tp) ≤ a
  cfg : nst (Nat.clog 2 pI.K) (Nat.clog 2 (5 * pI.K)) ≤ o.nc
  E0 : o.E ≠ 0
  Mn1 : 1 ≤ o.Mn
  tp1 : 1 ≤ o.tp
  En : ∀ β, o.nc * (o.nc * nEa P pI.K (lnn lf (slb β)) 1 (eEa pI bd Dm WΦ δc κ Mt K)) ≤ ((P : ℝ≥0) : ℝ) * o.E
  Ee : o.nc * (o.nc * eEa pI bd Dm WΦ δc κ Mt K) ≤ o.E
  mu : (o.nc : ℝ) * (o.nc * (Mt : ℝ)) ≤ o.Mn
  nl : ∀ β, 7 * Fintype.card (JJ Ls lf (slb β)) + 3 * (Fintype.card (TT lf (slb β)) * 2) ≤ o.nl
  nl3 : 3 ≤ o.nl
  ab : ∀ β, Fintype.card (JJ Ls lf (slb β)) * nb19 q c0 C0 pI.K N₁ Cq (ENNReal.ofReal 4) (P : ℝ≥0) o.E o.Mn o.tp +
      (ENNReal.ofReal (epsC lf (slb β) P (Real.exp (-X)) τ₂ Bc Bh (Ys m₀ K)) + Fintype.card (TT lf (slb β)) * ENNReal.ofReal η) *
        (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K) * ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) ^ (1 / 2 : ℝ) ≤ o.Ab
  pw : ∀ β, Fintype.card (JJ Ls lf (slb β)) * cost3 pe o.tp (ENNReal.ofReal (kernelBound C0) * (4 * ENNReal.ofReal 4))
        (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
          ((ENNReal.ofReal 4 + pI.K) * ENNReal.ofReal (bdC bd.D (lnn lf (slb β)) pI.K P)) +
      (Fintype.card (TT lf (slb β)) * 2) * cost3 pe o.tp (ENNReal.ofReal (kernelBound C0) * 4 ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
        (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal K) ≤ o.Pw
  pw3 : cost3 pe o.tp (ENNReal.ofReal (kernelBound C0) * ENNReal.ofReal o.mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
      (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) ≤ o.Pw
  fin : ENNReal.ofReal (b4 pI C₁ C0 o.θ ηm o.Cp o.τ o.Ac (aTop pI bd Dm WΦ α₀) bd.Bβ o.Kt o.Dd Mt) +
      4 * ENNReal.ofReal (b3 pI C₂ C0 o.θ ηm o.Cp o.τ o.Ac (4 * Real.sqrt o.m) (aTop pI bd Dm WΦ α₀) bd.Bβ o.A₃ o.Dd Mt) +
      (6 * o.Ab + ENNReal.ofReal ηm ^ (1 - pe) * (6 * o.Pw + 11 * cost3 pe (ENNReal.ofReal o.t) (ENNReal.ofReal (kernelBound C0) *
        ENNReal.ofReal o.mo ^ (1 / 2 : ℝ)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)) (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K))
          (ENNReal.ofReal (eBa pI bd Dm WΦ δc κ Mt K)))) ≤ B
  inv : ENNReal.ofReal ηm ^ (1 - pe) * cost3 pe (ENNReal.ofReal o.t) (ENNReal.ofReal (kernelBound C0) * ENNReal.ofReal o.mo ^ (1 / 2 : ℝ))
      (ENNReal.ofReal (eIa pI.K bd K)) (ENNReal.ofReal (eIa pI.K bd K)) (ENNReal.ofReal (eIa pI.K bd K)) ≤ B

section Attempt

/-- `n (w / t) = (n w) / t` between the two number systems. -/
theorem len_cast (n : ℕ) (w : ℝ) {t : ℝ≥0} (ht : 1 ≤ t) : 6 * ((n : ℝ≥0∞) * (ENNReal.ofReal w / t)) = ENNReal.ofReal (6 * n / t * w) := by
  have t0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (NNReal.coe_le_coe.2 ht)
  have e1 : 6 * (n : ℝ) / t * w = 6 * ((n : ℝ) * (w / t)) := by ring
  have h6 : (0 : ℝ) ≤ 6 := by norm_num
  rw [e1, ENNReal.ofReal_mul h6, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_div_of_pos t0, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]

/-- **The estimate of one leaf of an attempt.**  The parameters of the modes and of the budgets are fixed first; the numerical conditions have to hold for
all values of the quantities which `att_data` produces. -/
theorem att_leafE (Dk : ℝ) (K₀ Kn : ℕ) : ∃ (C₁ C₂ Cres : ℝ) (Kh : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < Cres ∧ ∀ c₀ c : ℕ, c₀ ≤ c → ∃ C : ℕ, c ≤ C ∧
    ∀ {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell}
    {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
    {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
    (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))} (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))),
    0 < c0 → 1 ≤ C0 → 1 ≤ K → 2 ≤ P →
    cellInterval L Q ⊆ cellInterval L V → wo L V Q ∈ G → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) →
    -- the conditions of the attempt
    (∀ u ∈ ret (wT L S Q) 𝒟, ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u) →
    ∀ {Hm : ℝ} {Mz Nv : ℕ} {Dn n₀ Z₀ X : ℝ}, Hm ≤ (atT P Hed Kd hs Q hd).Hm → 0 < Dn →
    (∀ i : Fin 4, ¬ rl p i → (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Ok Subtype.val (σ i) 5 (3 * Hs m₀ K) Mz Nv Dk Dn n₀ Z₀ Hm) →
    Budget K₀ X ((dL d1 (Hs m₀ K)) ^ 30) P (3 * Hs m₀ K) Mz Nv Dn n₀ Z₀ → ∀ {nn : ℕ → ℝ} {τ₂ : ℝ}, 0 ≤ τ₂ → 1 ≤ nn ((dL d1 (Hs m₀ K)) ^ 30 + 4) →
    (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Mcl Subtype.val 5 (3 * Hs m₀ K) Nv Dk Dn n₀ X Kn nn cat τ₂ → Vy (3 * Hs m₀ K) →
    -- the catalogue and the heights, as in `att_src`
    (∀ u, ∀ c ∈ cat u, IsRes c.res) → ∀ {ν : ℝ}, (∀ u, ((cat u).length : ℝ) ≤ ν) → 3 * Hs m₀ K ≤ Hed → 1 ≤ Hed →
    Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K))) ≤ Kd → ∀ {Ht : ℕ} {y : ℝ}, 0 ≤ y → 1 ≤ Ht → 3 * Hs m₀ K ≤ Ht →
    (∀ v : Vy (3 * Hs m₀ K), facC v.1.1 (3 * Hs m₀ K) 2 ≤ Ht) →
    pathH (Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K)))) ((Lw (dL d1 (Hs m₀ K)) (pM P (dL d1 (Hs m₀ K))) + 2) * dM (Hs m₀ K)) Hed ≤ Ht →
    (Ht : ℝ) ≤ qp c₀ y → ((dM (Hs m₀ K) + dM (Hs m₀ K) : ℕ) : ℝ) ≤ pol c₀ y → max (Real.exp K) 1 ≤ qp c₀ y → ((4 * Hs m₀ K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ qp c₀ y →
    -- the leaf
    ∀ {u₀ : Fin 4} {lf : Leaf}, lf ∈ srch (Nat.clog 2 ((dL d1 (Hs m₀ K)) ^ 30)) 1 ((dL d1 (Hs m₀ K)) ^ 30) u₀ none (fun _ => []) →
    -- the parameters of the modes and of the budgets
    ∀ {κ : ℝ}, 1 ≤ κ → κ ≤ qp c y → ∀ {Mm : ℝ} {dq I₀ : ℕ} {cr e₀ U₀ κ₀ : ℝ}, 1 ≤ Mm → ((4 * Hs m₀ K + ⌊ν⌋₊ : ℕ) : ℝ) ≤ Mm →
    dM (Hs m₀ K) + dM (Hs m₀ K) ≤ dq → 0 ≤ cr → 0 < e₀ → 0 < κ₀ → 1 ≤ (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K →
    ∀ {N Qn Nc : ℕ} {bd : LBud}, (∀ i u, ((atB hs Q).ls i u).length ≤ Qn) → (∀ u, (cat u).length ≤ Nc) → 2 ≤ bd.D → cB 5 (Hs m₀ K) + 1 ≤ bd.D →
    ((4 * Qn + Nc : ℕ) : ℝ) ≤ bd.D → max (Real.exp K) 1 ≤ bd.D → (∀ i, (lf.wd i).length + 1 ≤ bd.m) → bd.Θ = 2 → bd.Φ = 1 → bd.ρ = 2 →
    ∀ {M₀ : ℝ}, (∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc (nb d1 m₀ K) lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀) →
    4 * M₀ ≤ bd.NG → ∀ {Sd : Finset ℕ} {nB : ℕ}, (∀ s ∈ Sd, 4 * (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K ≤ s) →
    (∀ s ∈ Sd, s < (nB + 4) * (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K) → (∀ s ∈ Sd, s ≤ N) → nB * (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K ≤ N →
    ∀ {Mt : ℕ}, (∀ x ∈ Ro (cellLeft L Q) (L.scale Q.1), ∑ g, (Sd.filter fun s =>
      acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m₀ K) lf (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd true g s (gi (cellLeft L Q) (L.scale Q.1) s x)).card ≤ Mt) →
    -- the numerical conditions
    ∀ {pe q : ℝ} {Cq : ℝ≥0∞}, L72 q c0 C0 4 Cq → 2 / 3 ≤ pe → pe ≤ 1 → ∀ {a ηm : ℝ} {B : ℝ≥0∞}, 0 < ηm →
    (∀ (α₀ : ℝ) (Df : ℕ) (δc WΦ : ℝ), 0 ≤ δc → δc ≤ 1 / κ → |α₀| ≤ 1 → (Df : ℝ) ≤ qp C y → 0 ≤ WΦ → WΦ ≤ qp (c₀ + c₀) y →
      ∃ o : LPar, LeafNum C₁ C₂ Cres c0 C0 pe q Cq K m₀ N₁ P ((dL d1 (Hs m₀ K)) ^ 30) η X τ₂ (√(Dn * nn ((dL d1 (Hs m₀ K)) ^ 30 + 4))) (√(Dn * qp Kh X))
        (stdI C y Mm dq I₀ cr e₀ U₀ κ₀) bd (4 * Hs m₀ K + ⌊ν⌋₊) Mt κ α₀ Df δc WΦ lf o a ηm B) →
    leafE Gr N (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K Sd (ENNReal.ofReal ηm) a (B * ENNReal.ofReal (L.scale Q.1)) lf := by
  obtain ⟨C₁, C₂, Cres, Kh, hC₁, hC₂, hCr, hvis⟩ := att_vis Dk K₀ Kn
  refine ⟨C₁, C₂, Cres, Kh, hC₁, hC₂, hCr, fun c₀ c hcc => ?_⟩
  obtain ⟨C, hC, hdat⟩ := att_data c₀ c hcc
  refine ⟨C, hC, ?_⟩
  intro c0 C0 qe η K N₁ L V Q S₀ S w σ f Y G M M' L₂ L₃ m₀ P d1 Hed Kd b hs hd p X₁ X₂ 𝒟 cat Gr hc0 hC0 hK hP hQ hGQ hSS hSQ hbad Hm Mz Nv Dn n₀ Z₀ X hHm hDn hOk
    hBud nn τ₂ hτ₂ hnn hMcl v₀ hR ν hν hHed hH1 hKd Ht y hy g1 g2 g3 g4 g5 g6 g7 g8 u₀ lf hlf κ hκ hκ' Mm dq I₀ cr e₀ U₀ κ₀ hMm hDMm hdq r0 r1 r2 hKb N Qn Nc bd hQn hNc
    b2 b3' b4' b5 b6 bΘ bΦ bρ M₀ hsep hNG Sd nB S1 S2 S3 S4 Mt hMt pe q Cq h72 hpe hpe1 a ηm B hη hnum
  have hw : 0 < L.scale Q.1 := L.scale_pos Q.1
  have hP0 : 0 < P := by omega
  -- the averages
  choose 𝒜 i𝒜 θ pk h1 h2 h3 using fun i : Fin 4 => Sec7.pads_ex hP0 ((lf.wd i).length + 1)
  -- the size of the stopped cells is nonnegative
  obtain ⟨o', ho'⟩ := hnum 0 0 0 0 le_rfl (div_nonneg one_pos.le (one_pos.le.trans hκ)) (by rw [abs_zero]; exact one_pos.le) (by
    rw [Nat.cast_zero]
    exact (Quasi.qp_pos _ _).le) le_rfl (Quasi.qp_pos _ _).le
  have ha : 0 ≤ a := by
    refine le_trans ?_ ho'.len
    have k1 := ho'.ε0
    have k2 := ho'.t0
    have k3 : (0 : ℝ) ≤ o'.tp := o'.tp.coe_nonneg
    positivity
  by_cases hg : Nonempty (Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N))
  swap
  · exact leafE_none S3 hg hP0 ha lf
  obtain ⟨i₀⟩ := hg
  obtain ⟨at₁, ρ, gau, ex, α₀, Df, δc, WΦ, H, q0, q1, q2, q3, q4, q5, hL, hO⟩ := hdat hs hd p X₁ X₂ 𝒟 Gr hQ hGQ hSS hSQ hP0 hR hν hHed hH1 hKd hy g1 g2 g3 g4 g5 g6
    g7 g8 (lf := lf) (θ := θ) (pk := pk) h1 h2 hκ hκ' (I₀ := I₀) (U₀ := U₀) hMm hDMm hdq r0 r1 r2 (N := N) (b' := nb d1 m₀ K) hQn hNc b2 b3' b4' b5 b6 bΘ bΦ hsep hNG S1 S4 i₀
  obtain ⟨o, ho⟩ := hnum α₀ Df δc WΦ q0 q1 q2 q3 q4 q5
  have hsep' : ∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc (nb d1 m₀ K) lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀ := by
    intro i
    obtain ⟨Sep, BΦ, W', τ, h⟩ := hsep i
    exact ⟨Sep, BΦ, W', τ, M₀, h⟩
  have tp0 : (0 : ℝ) < o.tp := lt_of_lt_of_le one_pos (NNReal.coe_le_coe.2 ho.tp1)
  have e0 : 0 ≤ 6 * (o.nl : ℝ) / o.tp := by positivity
  have ht0 := ho.t0
  have h19 : 0 ≤ 20 / o.t := by positivity
  have hε0 := ho.ε0
  -- the visible uses
  have hv := hvis hs hd p X₁ X₂ 𝒟 hQ hGQ hSS hSQ Gr hbad hHm hDn hOk hBud hτ₂ hnn hMcl v₀ hlf h1 h2 (fun i Pr w' hw' x => h3 i Pr w' hw' x) (A₃ := o.A₃) (H := H) (gau := gau) (ex := ex) S1 S2 S3 hL hQn hNc b3' b4' b5
    hsep' hMt hκ hO bΦ bΘ bρ ho.res ho.bβ ho.nt ho.τ0 ho.ε0 ho.thr ho.sup ho.m16 ho.mo1 ho.moE ho.mA ho.aA ho.top ho.sq ho.Cp1 ho.dd ho.θ0 ho.θ1 hη ho.kt ho.bβ0 ho.e0 ho.t0 e0
    (lt_of_le_of_lt ho.len ho.a1) h72 hc0 hC0 hpe hpe1 hK hP ho.cfg ho.E0 ho.Mn1 ho.tp1 ho.En ho.Ee ho.mu
    (ℓ := (o.nl : ℝ≥0∞) * (ENNReal.ofReal (L.scale Q.1) / o.tp)) (Ab := o.Ab * ENNReal.ofReal (L.scale Q.1)) (Pw := o.Pw * ENNReal.ofReal (L.scale Q.1))
    (fun β => by
      have k1 : ((7 * Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb β)) + 3 * (Fintype.card (TT lf (slb β)) * 2) : ℕ) : ℝ≥0∞) ≤ (o.nl : ℕ) :=
        Nat.cast_le.2 (ho.nl β)
      push_cast at k1
      exact mul_le_mul_left k1 _)
    (by
      have k1 : ((3 : ℕ) : ℝ≥0∞) ≤ (o.nl : ℕ) := Nat.cast_le.2 ho.nl3
      push_cast at k1
      exact mul_le_mul_left k1 _)
    (le_of_eq (len_cast o.nl (L.scale Q.1) ho.tp1)) (fun β => mul_le_mul_left (ho.ab β) _) (fun β => mul_le_mul_left (ho.pw β) _) (mul_le_mul_left ho.pw3 _)
  -- the invisible uses
  have hi := att_inv (gau := gau) (ex := ex) (α₀ := α₀) (i₀ := i₀) (at₁ := at₁) (ρ := ρ) hc0 hC0 hQ hGQ hSS hSQ h1 h2 (hw0 := H.w0) hKb S1 hL bΘ hsep' ho.i0 ho.m16 hpe
    (t := ENNReal.ofReal o.t) ⟨(ENNReal.ofReal_pos.2 ho.t0).ne', ENNReal.ofReal_ne_top⟩
  refine leafE_of (Gr := Gr) h1 (fun i Pr w' hw' x => h3 i Pr w' hw' x) (fun T hT => ?_) (pe := pe) (by linarith) hpe1 ?_ ha ho.a1 ?_
    (Pw := cost3 pe (ENNReal.ofReal o.t) (ENNReal.ofReal (kernelBound C0) * ENNReal.ofReal o.mo ^ (1 / 2 : ℝ))
      (ENNReal.ofReal (eIa (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K bd K)) (ENNReal.ofReal (eIa (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K bd K))
        (ENNReal.ofReal (eIa (stdI C y Mm dq I₀ cr e₀ U₀ κ₀).K bd K)) * ENNReal.ofReal (L.scale Q.1))
  · obtain ⟨St, k1, k2, k3⟩ := hv T hT
    refine ⟨St, k1, k2.trans (mul_le_mul_of_nonneg_right ho.len hw.le), le_trans k3 ?_⟩
    refine le_trans (le_of_eq ?_) (mul_le_mul_left ho.fin (ENNReal.ofReal (L.scale Q.1)))
    rw [ENNReal.ofReal_mul' hw.le, ENNReal.ofReal_mul' hw.le]
    unfold aTop
    ring
  · obtain ⟨𝒞, c1, c2⟩ := hi
    refine ⟨𝒞, c1.trans ?_, c2⟩
    have k3 : 3 / o.t ≤ a := by
      refine le_trans ?_ ho.len
      have k4 : 3 / o.t ≤ 20 / o.t := div_le_div_of_nonneg_right (by norm_num) ht0.le
      linarith
    have k5 : (3 : ℝ≥0∞) * (ENNReal.ofReal (L.scale Q.1) / ENNReal.ofReal o.t) = ENNReal.ofReal (3 / o.t * L.scale Q.1) := by
      have h30 : (0 : ℝ) ≤ 3 := by norm_num
      have e1 : 3 / o.t * L.scale Q.1 = 3 * (L.scale Q.1 / o.t) := by ring
      rw [e1, ENNReal.ofReal_mul h30, ENNReal.ofReal_div_of_pos ht0, ENNReal.ofReal_ofNat]
    rw [k5]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right k3 hw.le)
  · rw [← mul_assoc]
    exact mul_le_mul_left ho.inv _

end Attempt

end

end TrilinearHilbert.Manuscript.Core

/-!
# One attempt

* `vy_ex` — a vertex; `sepE_qp` — the size of the constant in the separation of the clusters of an attempt;
* `AttNum` — the numerical conditions for all leaves of an attempt, for all values of the quantities which `attempt_loc` and `att_data` produce;
* **`att_one`** — `attempt_loc`, `att_leafE` and `att_sum` together: the active form of an attempt outside stopped cells, under `AttNum`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Catalog (Vec Dat Lab Leaf Tg Budget srch srch_len srch_inv srch_init)
open Side (Sepd)
open TagGraph (TagT)
open TagPath (pathH)
open Near (L72)
open Sec6 (Ky Vy Vx ret dL dL_facts dM nV pM tg0 kB kL d_bound nV_qp poly_qp budget_of)
open Sec7 (Grow Gc cB bG wG msk Crt Lw att_grow att_sep bud_ex)
open Sec10 (SegSet wo wT dw rl rl_0 Hs Ys Ms actF DK attempt_loc sizes depth_le dw_add wo_length lsT_len)
open Quasi (qp qp_mono one_le_qp qp_pos)
open scoped Classical ENNReal NNReal

noncomputable section

/-- There is a vertex. -/
theorem vy_ex {H : ℕ} (hH : 2 ≤ H) : Nonempty (Vy H) := by
  refine ⟨⟨tg0, ⟨hH, ?_, fun i _ => i.elim0⟩⟩⟩
  show ((Fintype.card (Fin 0) : ℕ) : ℝ) ≤ Real.log (H : ℝ)
  rw [Fintype.card_fin, Nat.cast_zero]
  exact Real.log_natCast_nonneg _

/-- The constant in the separation of the clusters is quasipolynomial. -/
theorem sepE_qp (m d1 : ℕ) : ∃ C : ℕ, ∀ (K : ℕ) (x : ℝ), 1 ≤ K → (K : ℝ) ≤ x →
    (((dL d1 (Hs m K) + nV (Hs m K) + 2) ^ 10 * (4 * Hs m K + 1) : ℕ) : ℝ) * max (Real.exp K) 1 ^ 2 ≤ qp C x := by
  obtain ⟨X, hX⟩ : ∃ X : {q : ℕ × ℝ // 1 ≤ q.1 ∧ (q.1 : ℝ) ≤ q.2} → ℝ, X = fun i => i.1.2 := ⟨_, rfl⟩
  have x0 : ∀ i, 0 ≤ X i := fun i => by
    rw [hX]
    exact (Nat.cast_nonneg _).trans i.2.2
  have hH : QP X fun i => ((Hs m i.1.1 : ℕ) : ℝ) := ⟨m + 10, fun i => by
    rw [hX]
    exact (sizes m i.2.1 i.2.2).2.1⟩
  have hd : QP X fun i => ((dL d1 (Hs m i.1.1) : ℕ) : ℝ) := by
    refine ⟨kL d1 (m + 10), fun i => ?_⟩
    have h1 : ((dL d1 (Hs m i.1.1) : ℕ) : ℝ) ≤ (((dL d1 (Hs m i.1.1)) ^ 30 : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_self_pow (by norm_num) _)
    have h2 : ((Hs m i.1.1 : ℕ) : ℝ) ≤ qp (m + 10) (X i) := by
      rw [hX]
      exact (sizes m i.2.1 i.2.2).2.1
    exact (h1.trans (d_bound d1 (x0 i) h2)).trans (poly_qp _ _)
  have hV : QP X fun i => ((nV (Hs m i.1.1) : ℕ) : ℝ) := by
    refine ⟨m + 10 + 7, fun i => nV_qp (x0 i) ?_⟩
    rw [hX]
    exact (sizes m i.2.1 i.2.2).2.1
  have hE : QP X fun i => max (Real.exp (i.1.1 : ℝ)) 1 := by
    refine QP.max x0 ⟨m + 10, fun i => ?_⟩ (QP.const x0 1)
    rw [hX]
    exact (sizes m i.2.1 i.2.2).2.2.2.1
  have h1 := QP.npow x0 (QP.nadd x0 (QP.nadd x0 hd hV) (QP.nat x0 2)) (PO.nat x0 10)
  have h2 := QP.nadd x0 (QP.nmul x0 (QP.nat x0 4) hH) (QP.nat x0 1)
  obtain ⟨C, hC⟩ := QP.mul x0 (QP.nmul x0 h1 h2) (QP.sq x0 hE (fun i => zero_le_one.trans (le_max_right _ _)) 2) fun i => sq_nonneg _
  refine ⟨C, fun K x hK hx => ?_⟩
  have h := hC ⟨(K, x), hK, hx⟩
  rw [hX] at h
  exact h

/-- **The numerical conditions for all leaves of an attempt.** -/
def AttNum (C₁ C₂ Cres c0 C0 pe q : ℝ) (Cq : ℝ≥0∞) (m d1 Kh Kx K₁ c₀ C K N₁ P : ℕ) (η x : ℝ) (pI : Inp) (bd : LBud) (κ a ηm : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ (ν τ₂ : ℝ), 1 ≤ ν → ν ≤ qp K₁ x → 0 ≤ τ₂ → τ₂ * (qp Kx x * ν) ≤ 1 →
    ∀ (u₀ : Fin 4) (lf : Leaf), lf ∈ srch (Nat.clog 2 ((dL d1 (Hs m K)) ^ 30)) 1 ((dL d1 (Hs m K)) ^ 30) u₀ none (fun _ => []) →
    ∀ (α₀ : ℝ) (Df : ℕ) (δc WΦ : ℝ), 0 ≤ δc → δc ≤ 1 / κ → |α₀| ≤ 1 → (Df : ℝ) ≤ qp C (x + P) → 0 ≤ WΦ → WΦ ≤ qp (c₀ + c₀) (x + P) →
      ∃ o : LPar, LeafNum C₁ C₂ Cres c0 C0 pe q Cq K m N₁ P ((dL d1 (Hs m K)) ^ 30) η x τ₂ (√(max (Real.exp K) 1 ^ 2 * ν)) (√(max (Real.exp K) 1 ^ 2 * qp Kh x))
        pI bd (4 * Hs m K + ⌊ν⌋₊) (nV (Hs m K) * Ms m K) κ α₀ Df δc WΦ lf o a ηm B

/-- **One attempt.**  The constants are chosen in the order of the quantifiers; the numerical conditions `AttNum` are the only hypothesis on the
parameters which is left. -/
theorem att_one {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ (C₁ C₂ Cres : ℝ) (d1 Kh Kx₀ : ℕ),
    0 < C₁ ∧ 0 < C₂ ∧ 0 < Cres ∧ ∀ Kx : ℕ, Kx₀ ≤ Kx → ∃ K₁ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∃ C : ℕ, c ≤ C ∧
    ∀ (K P : ℕ) (x : ℝ), 1 ≤ K → (K : ℝ) ≤ x → 2 ≤ P → (P : ℝ) ≤ Real.exp x →
    -- the parameters of the modes and of the budgets
    ∀ {κ : ℝ}, 1 ≤ κ → κ ≤ qp c (x + P) → ∀ {Mm : ℝ} {dq I₀ : ℕ} {cr e₀ U₀ κ₀ : ℝ}, 1 ≤ Mm → 4 * (Hs m K : ℝ) + qp K₁ x ≤ Mm →
    dM (Hs m K) + dM (Hs m K) ≤ dq → 0 ≤ cr → 0 < e₀ → 0 < κ₀ → 1 ≤ (stdI C (x + P) Mm dq I₀ cr e₀ U₀ κ₀).K →
    ∀ {bd : LBud}, 2 ≤ bd.D → cB 5 (Hs m K) + 1 ≤ bd.D → 4 * (Hs m K : ℝ) + qp K₁ x ≤ bd.D → max (Real.exp K) 1 ≤ bd.D →
    Nat.clog 2 ((dL d1 (Hs m K)) ^ 30) + 1 ≤ bd.m → bd.Θ = 2 → bd.Φ = 1 → bd.ρ = 2 →
    4 * (((dL d1 (Hs m K) + nV (Hs m K) + 2) ^ 10 * (4 * Hs m K + ⌊qp K₁ x⌋₊) : ℕ) : ℝ) ≤ bd.NG →
    ∀ {qe η pe q : ℝ} {Cq : ℝ≥0∞} {N₁ : ℕ}, L72 q c0 C0 4 Cq → 2 / 3 ≤ pe → pe ≤ 1 → ∀ {a ηm : ℝ} {B : ℝ≥0∞}, 0 ≤ a → 0 < ηm →
    AttNum C₁ C₂ Cres c0 C0 pe q Cq m d1 Kh Kx K₁ c₀ C K N₁ P η x (stdI C (x + P) Mm dq I₀ cr e₀ U₀ κ₀) bd κ a ηm B →
    ∀ {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ}
      {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)},
      SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m) η L V S₀ w σ f Y G M M' L₂ L₃ →
      cellInterval L Q ⊆ cellInterval L V → wo L V Q ∈ G → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) → ∀ p : Fin 3,
      ∃ St : Finset GridCell, (∀ J ∈ St, cellInterval L J ⊆ cellInterval L Q ∧ Q.1 < J.1) ∧
        ∑ J ∈ St, L.scale J.1 ≤ (ε + ((dL d1 (Hs m K)) ^ 30 * 2 : ℕ) * a) * L.scale Q.1 ∧
        ∑ I ∈ offS L S St, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal ηm) ‖actF L V w σ f G M M' L₂ L₃ K p I‖ₑ ≤
          (((dL d1 (Hs m K)) ^ 30 * 2 : ℕ) * B + ENNReal.ofReal (Real.exp (-x)) + (4 * (stdI C (x + P) Mm dq I₀ cr e₀ U₀ κ₀).K : ℕ) * ENNReal.ofReal ηm) *
            ENNReal.ofReal (L.scale Q.1) := by
  obtain ⟨d1, Kn, hatt⟩ := attempt_loc hc0 hC0 m hε hε1
  obtain ⟨C₁, C₂, Cres, Kh, hC₁, hC₂, hCr, hleaf⟩ := att_leafE (DK C0) (kB d1 (m + 10)) Kn
  obtain ⟨Kx₀, hKx₀⟩ := sepE_qp m d1
  refine ⟨C₁, C₂, Cres, d1, Kh, Kx₀, hC₁, hC₂, hCr, fun Kx hKx => ?_⟩
  obtain ⟨K₁, hatt⟩ := hatt Kx
  obtain ⟨c₀, hbud⟩ := bud_ex m d1 K₁
  refine ⟨K₁, c₀, fun c hc => ?_⟩
  obtain ⟨C, hC, hleaf⟩ := hleaf c₀ c hc
  refine ⟨C, hC, ?_⟩
  intro K P x hK hx hP hPx κ hκ hκ' Mm dq I₀ cr e₀ U₀ κ₀ hMm hDMm hdq r0 r1 r2 hKb bd b2 b3 b4 b5 b6 bΘ bΦ bρ bN qe η pe q Cq N₁ h72 hpe hpe1 a ηm B ha hη hnum
    L V Q S₀ S w σ f Y G M M' L₂ L₃ hs hQ hGQ hSS hSQ p
  have hx0 : 0 ≤ x := (Nat.cast_nonneg K).trans hx
  have hP0 : 0 < P := by omega
  have hy : 0 ≤ x + (P : ℝ) := add_nonneg hx0 (Nat.cast_nonneg P)
  have hw : 0 < L.scale Q.1 := L.scale_pos Q.1
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes m hK hx
  have s1' : 2 ≤ Hs m K := s1
  -- the attempt
  have hd36 := (dL_facts d1 (Hs m K)).2.1
  have hd : 10 ≤ dL d1 (Hs m K) := by omega
  obtain ⟨Hed, u1, u2, hatt⟩ := hatt K P x hK hx hP0 hPx
  have u1' : 1 ≤ Hed := by omega
  obtain ⟨Kd, hKd⟩ : ∃ Kd, Kd = max 1 (Lw (dL d1 (Hs m K)) (pM P (dL d1 (Hs m K)))) := ⟨_, rfl⟩
  have hKd1 : 1 ≤ Kd := by
    rw [hKd]
    exact le_max_left _ _
  have hKd2 : Lw (dL d1 (Hs m K)) (pM P (dL d1 (Hs m K))) ≤ Kd := by
    rw [hKd]
    exact le_max_right _ _
  obtain ⟨b, X₁, X₂, 𝒟, St₀, t1, t2, hret, hfail, hOk, nn, cat, v1, v2, hcat, _, hlen, hres, ⟨τ₂, w1, w2, w3, hMcl⟩, herr⟩ :=
    hatt hd Kd hKd1 hs hQ hSS hSQ p
  obtain ⟨Ht, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hbud K P x hK hx Hed u1 u2
  have hν0 : 0 ≤ nn ((dL d1 (Hs m K)) ^ 30 + 4) := zero_le_one.trans v2
  have Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m K)) := att_grow hs s1' hd p X₁ X₂ 𝒟 hcat
  obtain ⟨v₀⟩ := vy_ex (H := 3 * Hs m K) (by omega)
  have hOk0 := hOk 0 (rl_0 p)
  -- the budget
  have hY1 : 1 ≤ Ys m K := by
    have h1 : (0 : ℝ) ≤ (Hs m K : ℝ) * (Real.exp K + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.exp_pos (K : ℝ)])
    unfold Ys
    linarith
  have hM1 : 1 ≤ Ms m K := Nat.ceil_pos.2 (Real.exp_pos _)
  have hBud : Budget (kB d1 (m + 10)) x ((dL d1 (Hs m K)) ^ 30) P (3 * Hs m K) (Ms m K) (nV (Hs m K)) (max (Real.exp K) 1 ^ 2) (nV (Hs m K)) (Ys m K ^ 4) :=
    budget_of d1 hx0 hM1 hY1 s2 s2 (hPx.trans s5) s3 s4 s6
  have hDn : 0 < max (Real.exp (K : ℝ)) 1 ^ 2 := pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) 2
  -- the depths
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℕ, b₁ = S.sup fun I => dw Q I := ⟨_, rfl⟩
  have hdb : ∀ I ∈ S, dw Q I ≤ b₁ := fun I hI => by
    rw [hb₁]
    exact le_sup (f := fun I => dw Q I) hI
  obtain ⟨Kb, hKbe⟩ : ∃ Kb, Kb = (stdI C (x + P) Mm dq I₀ cr e₀ U₀ κ₀).K := ⟨_, rfl⟩
  have hKb' : 1 ≤ Kb := by
    rw [hKbe]
    exact hKb
  obtain ⟨Sd, hSd⟩ : ∃ Sd, Sd = (range (b₁ + 1)).filter fun s => 4 * Kb ≤ s := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (b₁ + 4) * Kb := ⟨_, rfl⟩
  have hbN : b₁ + 4 ≤ N := by
    rw [hN]
    exact Nat.le_mul_of_pos_right _ hKb'
  have S1 : ∀ s ∈ Sd, 4 * Kb ≤ s := fun s hs' => by
    rw [hSd] at hs'
    exact (mem_filter.1 hs').2
  have S0 : ∀ s ∈ Sd, s ≤ b₁ := fun s hs' => by
    rw [hSd] at hs'
    have := mem_range.1 (mem_filter.1 hs').1
    omega
  have S2 : ∀ s ∈ Sd, s < (b₁ + 4) * Kb := fun s hs' => by
    have := S0 s hs'
    rw [← hN]
    omega
  have S3 : ∀ s ∈ Sd, s ≤ N := fun s hs' => by
    have := S0 s hs'
    omega
  have S4 : b₁ * Kb ≤ N := by
    rw [hN]
    exact Nat.mul_le_mul_right _ (by omega)
  -- the separation
  have hA : ∀ u ∈ ret (wT L S Q) 𝒟, u.length ≤ N ∧ ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u := by
    intro u hu
    refine ⟨?_, (hfail u hu).2⟩
    obtain ⟨I, hI, e⟩ := hu.1
    have h1 := hdb I hI
    rw [← e, wo_length]
    omega
  have hEν : τ₂ * ((((dL d1 (Hs m K) + nV (Hs m K) + 2) ^ 10 * (4 * Hs m K + 1) : ℕ) : ℝ) * max (Real.exp K) 1 ^ 2 * nn ((dL d1 (Hs m K)) ^ 30 + 4)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hν0) w1) w2
    exact (hKx₀ K x hK hx).trans (qp_mono hKx hx0)
  have hR : ∀ u, ∀ c ∈ cat u, Separate.IsRes c.res := fun u c hc' => (hres u c hc').1
  have hsep := fun (c : ℕ) (i : Fin 4) => att_sep hs hd p X₁ X₂ 𝒟 Gr hA hR v2 hlen w1 w3 le_rfl hEν c i
  -- the numbers of columns
  have hQn : ∀ i u, ((atB hs Q).ls i u).length ≤ Hs m K := fun i u =>
    (lsT_len hs.data.e₂ hs.data.e₃ (σ.symm i) (u ++ wo L V Q)).le.trans (hs.data.len (σ.symm i) (u ++ wo L V Q))
  have hNc : ∀ u, (cat u).length ≤ ⌊nn ((dL d1 (Hs m K)) ^ 30 + 4)⌋₊ := fun u => Nat.le_floor (hlen u)
  have hD' : ((4 * Hs m K + ⌊nn ((dL d1 (Hs m K)) ^ 30 + 4)⌋₊ : ℕ) : ℝ) ≤ 4 * (Hs m K : ℝ) + qp K₁ x := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h1 := (Nat.floor_le hν0).trans v1
    linarith
  have hD := hD'.trans b4
  have hNG : 4 * (((dL d1 (Hs m K) + nV (Hs m K) + 2) ^ 10 * (4 * Hs m K + ⌊nn ((dL d1 (Hs m K)) ^ 30 + 4)⌋₊) : ℕ) : ℝ) ≤ bd.NG := by
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.floor_le_floor v1) _))) (by norm_num)) bN
  -- the leaves
  have hL1 : 1 ≤ (dL d1 (Hs m K)) ^ 30 := Nat.one_le_pow _ _ (by omega)
  have hlf : ∀ lf ∈ srch (Nat.clog 2 ((dL d1 (Hs m K)) ^ 30)) 1 ((dL d1 (Hs m K)) ^ 30) (σ 0) none (fun _ => []),
      leafE Gr N Kb Sd (ENNReal.ofReal ηm) a (B * ENNReal.ofReal (L.scale Q.1)) lf := by
    intro lf hlf
    have hwd : ∀ i, (lf.wd i).length + 1 ≤ bd.m := fun i => by
      have h1 := (srch_inv _ 1 _ (σ 0) none _ (srch_init hL1 (Nat.le_pow_clog one_lt_two _) (σ 0)) lf hlf).len i
      omega
    have hMt : ∀ x' ∈ Ro (cellLeft L Q) (L.scale Q.1), ∑ g, (Sd.filter fun s =>
        acO P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (nb d1 m K) lf Kb Sd true g s (gi (cellLeft L Q) (L.scale Q.1) s x')).card ≤ nV (Hs m K) * Ms m K := fun x' _ =>
      mt_bd (D := atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) hw (fun _ _ _ h => h.2.1) hOk0.act hOk0.grc Sd x'
    rw [hKbe] at S1 S2 S4 hMt ⊢
    exact hleaf hs hd p X₁ X₂ 𝒟 Gr hc0 hC0 hK hP hQ hGQ hSS hSQ (fun u hu => (hfail u hu).2) le_rfl hDn hOk hBud w1 v2 hMcl v₀ hR hlen u1 u1' hKd2 hy g1 g2 g3 g4 g5 g6
      g7 (g8 _ hν0 v1) hlf hκ hκ' hMm (hD'.trans hDMm) hdq r0 r1 r2 hKb hQn hNc b2 b3 hD b5 hwd bΘ bΦ bρ (hsep lf.col) hNG S1 S2 S3 S4 hMt h72 hpe hpe1 hη
      (hnum _ τ₂ v2 v1 w1 w2 (σ 0) lf hlf)
  -- the sum
  obtain ⟨St, k1, k2, k3⟩ := att_sum hc0 hC0 hQ hSS hSQ Gr (fun u hu => (hfail u hu).2) t1 t2 hret herr (N := N) (Kb := Kb) (Sd := Sd) (fun I hI h4 => by
    rw [hSd]
    exact mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hdb I hI)), h4⟩) S3 hlf
  have hcnt : (srch (Nat.clog 2 ((dL d1 (Hs m K)) ^ 30)) 1 ((dL d1 (Hs m K)) ^ 30) (σ 0) none (fun _ => [])).length ≤ (dL d1 (Hs m K)) ^ 30 := by
    have h := srch_len (Nat.clog 2 ((dL d1 (Hs m K)) ^ 30)) 1 ((dL d1 (Hs m K)) ^ 30) (σ 0) none (fun _ => []) hL1
    omega
  have hcnt2 := Nat.mul_le_mul_right 2 hcnt
  refine ⟨St, k1, k2.trans (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcnt2) ha) _) hw.le), k3.trans ?_⟩
  rw [← hKbe, add_mul, add_mul, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc _ B _]
  exact add_le_add_left (add_le_add_left (mul_le_mul_left (Nat.cast_le.2 hcnt2) _) _) _

end

end TrilinearHilbert.Manuscript.Core

/-!
# The small overhead of Section 10.3

The scale `ℓ` is the logarithm of the accuracy: `QP ℓ f` says that `f` is a small overhead, `f ≤ exp(C (1 + ℓ)^C)`.

* `cw_ov`, `vw_ov`, `cGo_ov`, `cTo_ov` — the constants of the product projections depend on the budget `D` of the main columns through its logarithm only;
* `cC_ov` — the length of the chains of linked events depends on the logarithm of the number of primaries at a cell and on the dimension only;
* `eOf_le`, `eSd_le` — the errors of the offsets and of almost orthogonality are at most `1`;
* **`eEa_ov`** — the energy of the fixed side stacks is a small overhead: neither the block length nor the number `P` of pads enters;
* `eBa_le`, `eIa_le` — the full square budgets of the sides are at most the block length times a small overhead;
* **`nb19_le`** — the near-band estimate in the form of (37).
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset
open Modes
open Side (cwD vwD cwD_nonneg vwD_nonneg)
open Quasi (qp qp_mono one_le_qp qp_pos)
open Near (nb19 Knb Ucap lgc)
open Side (jw)
open scoped Classical ENNReal NNReal

noncomputable section

section Fam

variable {ι : Type*} {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) {D : ι → ℝ} (hD : ∀ i, 2 ≤ D i) (hL : QP ℓ fun i => Real.log (2 * D i)) {m : ι → ℕ}
  (hm : PO ℓ fun i => (m i : ℝ))

include hℓ hD hL hm in
theorem base_ov : QP ℓ fun i => stageBase (D i) (m i) := by
  have h0 : ∀ i, 0 ≤ Real.log (2 * D i) := fun i => Real.log_nonneg (by linarith [hD i])
  have h1 : QP ℓ fun i => ((m i : ℝ) + 1) ^ 3 := QP.sq hℓ (QP.add hℓ hm.qp (QP.const hℓ 1)) (fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one) 3
  exact QP.mul hℓ (QP.mul hℓ (QP.const hℓ 2048) h1 fun i => pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) 3) hL h0

include hℓ hD hL hm in
theorem cw_ov : QP ℓ fun i => cwD (D i) (m i) := by
  have h2 : PO ℓ fun i => ((2 * (m i + 1) : ℕ) : ℝ) := by
    refine PO.mono (PO.mul hℓ (PO.const hℓ 2) (PO.add hℓ hm (PO.const hℓ 1)) fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one) fun i => le_of_eq ?_
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact QP.pow hℓ (base_ov hℓ hD hL hm) (fun i => by linarith [(base_bounds (D i) (hD i) (m i) (m i) le_rfl).1]) h2

/-- The constants grow with the length of the word. -/
theorem cwD_mono {D : ℝ} (hD : 2 ≤ D) {j m : ℕ} (h : j ≤ m) : cwD D j ≤ cwD D m := by
  have h1 := (base_bounds D hD j j le_rfl).1
  have h0 : 0 ≤ Real.log (2 * D) := Real.log_nonneg (by linarith)
  have h2 : stageBase D j ≤ stageBase D m := by
    have h3 : ((j : ℝ) + 1) ^ 3 ≤ ((m : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_le_add (Nat.cast_le.2 h) le_rfl) 3
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) h0
  unfold cwD
  exact (pow_le_pow_left₀ (by linarith) h2 _).trans (pow_le_pow_right₀ (by linarith) (by omega))

include hℓ hD hL hm in
theorem vw_ov : QP ℓ fun i => vwD (D i) (m i + 1) := by
  have h1 : QP ℓ fun i => ((m i : ℝ) + 1) * cwD (D i) (m i) :=
    QP.mul hℓ (QP.add hℓ hm.qp (QP.const hℓ 1)) (cw_ov hℓ hD hL hm) fun i => cwD_nonneg (hD i) _
  refine QP.mono h1 fun i => ?_
  have h2 : vwD (D i) (m i + 1) ≤ ∑ _j ∈ range (m i + 1), cwD (D i) (m i) :=
    sum_le_sum fun j hj => cwD_mono (hD i) (Nat.lt_succ_iff.1 (mem_range.1 hj))
  refine h2.trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

include hℓ hD hL hm in
theorem cGo_ov {c : ι → ℕ} (hc : QP ℓ fun i => (c i : ℝ)) : QP ℓ fun i => cGo (c i) 2 (D i) (m i) := by
  have h1 : QP ℓ fun i => cwD (D i) 1 := cw_ov hℓ hD hL (m := fun _ => 1) (PO.nat hℓ 1)
  have h2 : QP ℓ fun i => 10 * ((c i : ℝ) + 1) := QP.mul hℓ (QP.const hℓ 10) (QP.add hℓ hc (QP.const hℓ 1)) fun i => add_nonneg (Nat.cast_nonneg _) zero_le_one
  have h3 := QP.sq hℓ h1 (fun i => cwD_nonneg (hD i) _) 2
  have h4 := QP.sq hℓ (vw_ov hℓ hD hL hm) (fun i => vwD_nonneg (hD i) _) 2
  have h5 := QP.mul hℓ (QP.mul hℓ (QP.mul hℓ (QP.const hℓ 2) h2 fun i => mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
    (QP.const hℓ ((2 : ℝ) ^ 2)) fun _ => by norm_num) h3 fun i => sq_nonneg _
  exact QP.mul hℓ (QP.mul hℓ (QP.const hℓ 2) h5 fun i => mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (by norm_num)
    (add_nonneg (Nat.cast_nonneg _) zero_le_one))) (by norm_num)) (sq_nonneg _)) h4 fun i => sq_nonneg _

include hℓ hD hL hm in
theorem cTo_ov : QP ℓ fun i => cTo 2 (D i) (m i) := by
  have h1 : QP ℓ fun i => cwD (D i) 1 := cw_ov hℓ hD hL (m := fun _ => 1) (PO.nat hℓ 1)
  have h3 := QP.sq hℓ h1 (fun i => cwD_nonneg (hD i) _) 2
  have h4 := QP.sq hℓ (vw_ov hℓ hD hL hm) (fun i => vwD_nonneg (hD i) _) 2
  have h5 := QP.mul hℓ (QP.const hℓ (2 * (2 : ℝ) ^ 2)) h3 fun i => sq_nonneg _
  exact QP.mul hℓ (QP.mul hℓ (QP.const hℓ 2) h5 fun i => mul_nonneg (by norm_num) (sq_nonneg _)) h4 fun i => sq_nonneg _

include hℓ in
/-- **The length of the chains of linked events** is a small overhead. -/
theorem cC_ov {p : ι → Inp} (hM1 : ∀ i, 1 ≤ (p i).M) (hM : QP ℓ fun i => Real.log (p i).M) (hd : QP ℓ fun i => ((p i).dm : ℝ)) :
    QP ℓ fun i => ((p i).cC : ℝ) := by
  have M0 : ∀ i, 0 ≤ Real.log (p i).M := fun i => Real.log_nonneg (hM1 i)
  have h1 : QP ℓ fun i => ((⌊Real.logb (11 / 10) (p i).M⌋ : ℤ) : ℝ) := by
    refine QP.mono (QP.mul hℓ (QP.const hℓ (1 / Real.log (11 / 10))) hM M0) fun i => (Int.floor_le _).trans (le_of_eq ?_)
    unfold Real.logb
    rw [one_div_mul_eq_div]
  have h2 : QP ℓ fun i => harm ⌊(p i).M⌋₊ :=
    QP.mono (QP.add hℓ (QP.const hℓ 1) hM) fun i => harmonic_le_one_add_log (p i).M (hM1 i)
  have h3 : QP ℓ fun i => (1 / 10 : ℝ)⁻¹ * (4 * ((p i).dm : ℝ)) :=
    QP.mul hℓ (QP.const hℓ _) (QP.mul hℓ (QP.const hℓ 4) hd fun _ => Nat.cast_nonneg _) fun _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have h4 := QP.add hℓ h1 (QP.mul hℓ h3 h2 fun _ => harm_nonneg _)
  have L0 : ∀ i, (0 : ℝ) ≤ ((⌊Real.logb (11 / 10) (p i).M⌋ : ℤ) : ℝ) := fun i =>
    Int.cast_nonneg (Int.floor_nonneg.2 (Real.logb_nonneg (by norm_num) (hM1 i)))
  exact QP.ceil hℓ (QP.mul hℓ (QP.const hℓ (2 / (1 / 8192 : ℝ))) h4 fun i => add_nonneg (L0 i)
    (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (harm_nonneg _)))

include hℓ hm in
/-- The constant of the product jumps. -/
theorem jw_ov {K : ι → ℕ} (hK : QP ℓ fun i => ((Nat.clog 2 (K i + 1) : ℕ) : ℝ)) : QP ℓ fun i => jw (K i) (m i + 1) := by
  have hv : ∀ i, dyadicLength (K i) = ((Nat.clog 2 (K i + 1) : ℕ) : ℝ) + 1 := fun _ => rfl
  have hb : QP ℓ fun i => 1 + dyadicLength (K i) := QP.add hℓ (QP.const hℓ 1) (QP.add hℓ hK (QP.const hℓ 1))
  have b1 : ∀ i, 1 ≤ 1 + dyadicLength (K i) := fun i => by
    rw [hv]
    have h : (0 : ℝ) ≤ ((Nat.clog 2 (K i + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h1 := QP.mul hℓ (QP.add hℓ hm.qp (QP.const hℓ 1)) (QP.pow hℓ hb (fun i => zero_le_one.trans (b1 i)) hm) fun i =>
    pow_nonneg (zero_le_one.trans (b1 i)) _
  refine QP.mono h1 fun i => ?_
  have h2 : jw (K i) (m i + 1) ≤ ∑ _j ∈ range (m i + 1), (1 + dyadicLength (K i)) ^ m i :=
    sum_le_sum fun j hj => pow_le_pow_right₀ (b1 i) (Nat.lt_succ_iff.1 (mem_range.1 hj))
  refine h2.trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end Fam

/-! ### The small errors -/

/-- **The error of the offsets** is at most one, if the accuracy `κ` of the gauges beats the mean square of the frozen outputs. -/
theorem eOf_le {Dm Mt : ℕ} {WΦ δc κ : ℝ} {b : LBud} (hκ : 1 ≤ κ) (h0 : 0 ≤ δc) (hδ : δc ≤ 1 / κ) (hW : 0 ≤ WΦ) (hA : 0 ≤ MSrc.azB Dm WΦ b)
    (h : 2 * ((1 + WΦ * Dm) * (MSrc.azB Dm WΦ b * Mt)) ≤ κ) : MSrc.eOf Dm WΦ δc κ b Mt ≤ 1 := by
  have k0 : 0 < κ := by linarith
  have hWD : 0 ≤ WΦ * Dm := mul_nonneg hW (Nat.cast_nonneg _)
  have hAM : 0 ≤ MSrc.azB Dm WΦ b * Mt := mul_nonneg hA (Nat.cast_nonneg _)
  have k1 : 1 / κ ≤ 1 := (div_le_one k0).2 hκ
  have k2 : δc ^ 2 ≤ 1 / κ := by
    rw [sq]
    calc δc * δc ≤ 1 / κ * 1 := mul_le_mul hδ (hδ.trans k1) h0 (one_div_pos.2 k0).le
      _ = 1 / κ := mul_one _
  have k3 : 1 / κ + δc ^ 2 * WΦ * Dm ≤ 1 / κ * (1 + WΦ * Dm) := by
    rw [mul_assoc, mul_add, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right k2 hWD)
  unfold MSrc.eOf
  calc 2 * ((1 / κ + δc ^ 2 * WΦ * Dm) * (MSrc.azB Dm WΦ b * Mt)) ≤ 2 * (1 / κ * (1 + WΦ * Dm) * (MSrc.azB Dm WΦ b * Mt)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k3 hAM) zero_le_two
    _ = 1 / κ * (2 * ((1 + WΦ * Dm) * (MSrc.azB Dm WΦ b * Mt))) := by ring
    _ ≤ 1 / κ * κ := mul_le_mul_of_nonneg_left h (one_div_pos.2 k0).le
    _ = 1 := one_div_mul_cancel k0.ne'

/-- The small overhead in the energy of the linear sides. -/
def gSd (p : Inp) (b : LBud) : ℝ := 4 * (b.Θ ^ 2 * (cGo p.cC b.ρ b.D b.m * b.Φ)) + 1

theorem eSd_le {p : Inp} {b : LBud} (h : 4 * (p.κ ^ 2 * (p.D * p.W) * b.Bβ ^ 2 * ((b.NG * (10 * (p.cC + 1) * p.D) : ℕ) : ℝ)) ≤ 1) : eSd p b ≤ gSd p b :=
  add_le_add le_rfl h

/-- The small overhead in the freeze differences. -/
def gFz (b : LBud) : ℝ := 5 * (b.Θ ^ 2 * (2 * vwD b.D (b.m + 1) ^ 2 * b.Φ))

/-- The energies of the fixed side stacks, without the small errors. -/
def gEa (p : Inp) (b : LBud) (K : ℕ) : ℝ := 2 * (1 + gSd p b) + gFz b + 2 * b.Θ ^ 2 * K

theorem gSd_nonneg (p : Inp) {b : LBud} (hΦ : 0 ≤ b.Φ) : 1 ≤ gSd p b :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg (cGo_nonneg _ _ _ _) hΦ)))

theorem gFz_nonneg {b : LBud} (hΦ : 0 ≤ b.Φ) : 0 ≤ gFz b :=
  mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hΦ))

theorem gEa_one (p : Inp) {b : LBud} (hΦ : 0 ≤ b.Φ) (K : ℕ) : 4 ≤ gEa p b K := by
  have h1 := gSd_nonneg p hΦ
  have h2 := gFz_nonneg hΦ
  have h3 : 0 ≤ 2 * b.Θ ^ 2 * (K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  unfold gEa
  linarith

theorem eEa_le {p : Inp} {b : LBud} {Dm Mt K : ℕ} {WΦ δc κ : ℝ} (h1 : MSrc.eOf Dm WΦ δc κ b Mt ≤ 1) (h2 : eSd p b ≤ gSd p b) :
    eEa p b Dm WΦ δc κ Mt K ≤ gEa p b K := by
  unfold eEa gEa gFz
  linarith

/-- **The full square budgets** are the block length times the small overhead. -/
theorem eBa_le {p : Inp} {b : LBud} {Dm Mt K : ℕ} {WΦ δc κ : ℝ} (hΦ : 0 ≤ b.Φ) (h1 : MSrc.eOf Dm WΦ δc κ b Mt ≤ 1) (h2 : eSd p b ≤ gSd p b) :
    eBa p b Dm WΦ δc κ Mt K ≤ 9 * ((p.K : ℝ) + 1) * gEa p b K := by
  have k0 : (0 : ℝ) ≤ p.K := Nat.cast_nonneg _
  have g1 := gSd_nonneg p hΦ
  have g2 := gFz_nonneg hΦ
  have g3 : 0 ≤ 2 * b.Θ ^ 2 * (K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  have e1 : eFz p b = p.K * gFz b := by
    unfold eFz gFz
    rw [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have e2 : MSrc.eSide p b Dm WΦ δc κ Mt = 3 * (eFz p b + MSrc.eOf Dm WΦ δc κ b Mt + p.K * eSd p b) := rfl
  have k1 : (p.K : ℝ) * eSd p b ≤ p.K * gSd p b := mul_le_mul_of_nonneg_left h2 k0
  have k2 : (p.K : ℝ) * MSrc.eOf Dm WΦ δc κ b Mt ≤ p.K * 1 := mul_le_mul_of_nonneg_left h1 k0
  have k3 : 0 ≤ (p.K : ℝ) * gFz b := mul_nonneg k0 g2
  have k4 : (p.K : ℝ) * 1 ≤ p.K * gSd p b := mul_le_mul_of_nonneg_left g1 k0
  have k5 : 0 ≤ (p.K : ℝ) * (2 * b.Θ ^ 2 * K) := mul_nonneg k0 g3
  have e3 : eBa p b Dm WΦ δc κ Mt K = 3 * (p.K * gFz b + MSrc.eOf Dm WΦ δc κ b Mt + p.K * eSd p b) +
      2 * (p.K * gFz b) + 4 * (p.K * MSrc.eOf Dm WΦ δc κ b Mt) + 4 * (p.K * eSd p b) + 2 * b.Θ ^ 2 * K := by
    unfold eBa
    rw [e2, e1]
    ring
  have e4 : 9 * ((p.K : ℝ) + 1) * gEa p b K = 18 * p.K + 18 * (p.K * gSd p b) + 9 * (p.K * gFz b) + 9 * (p.K * (2 * b.Θ ^ 2 * K)) +
      18 + 18 * gSd p b + 9 * gFz b + 9 * (2 * b.Θ ^ 2 * K) := by
    unfold gEa
    ring
  rw [e3, e4]
  linarith

theorem eIa_le {p : Inp} {b : LBud} {K : ℕ} (hΦ : 0 ≤ b.Φ) : eIa p.K b K ≤ ((p.K : ℝ) + 1) * gEa p b K := by
  have k0 : (0 : ℝ) ≤ p.K := Nat.cast_nonneg _
  have g1 := gSd_nonneg p hΦ
  have g2 := gFz_nonneg hΦ
  have g3 : 0 ≤ 2 * b.Θ ^ 2 * (K : ℝ) := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _)
  have e1 : eIa p.K b K = p.K * gFz b + 2 * b.Θ ^ 2 * K := by
    unfold eIa gFz
    rw [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have e2 : ((p.K : ℝ) + 1) * gEa p b K = p.K * gFz b + 2 * b.Θ ^ 2 * K + (p.K * (2 * (1 + gSd p b)) + p.K * (2 * b.Θ ^ 2 * K) + 2 * (1 + gSd p b) + gFz b) := by
    unfold gEa
    ring
  rw [e1, e2]
  exact le_add_of_nonneg_right (add_nonneg (add_nonneg (add_nonneg (mul_nonneg k0 (by linarith)) (mul_nonneg k0 g3)) (by linarith)) g2)

/-- **The energy of the fixed side stacks is a small overhead.** -/
theorem gEa_ov {ι : Type*} {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) {p : ι → Inp} {b : ι → LBud} (hD : ∀ i, 2 ≤ (b i).D)
    (hL : QP ℓ fun i => Real.log (2 * (b i).D)) (hm : PO ℓ fun i => ((b i).m : ℝ)) (hΘ : ∀ i, (b i).Θ = 2) (hΦ : ∀ i, (b i).Φ = 1) (hρ : ∀ i, (b i).ρ = 2)
    (hM1 : ∀ i, 1 ≤ (p i).M) (hM : QP ℓ fun i => Real.log (p i).M) (hd : QP ℓ fun i => ((p i).dm : ℝ)) {K : ι → ℕ} (hK : QP ℓ fun i => (K i : ℝ)) :
    QP ℓ fun i => gEa (p i) (b i) (K i) := by
  have h1 := cGo_ov hℓ hD hL hm (cC_ov hℓ hM1 hM hd)
  have h2 := QP.sq hℓ (vw_ov hℓ hD hL hm) (fun i => vwD_nonneg (hD i) _) 2
  have h3 := QP.add hℓ (QP.add hℓ (QP.add hℓ (QP.const hℓ 4) (QP.mul hℓ (QP.const hℓ 32) h1 fun _ => cGo_nonneg _ _ _ _))
    (QP.mul hℓ (QP.const hℓ 40) h2 fun _ => sq_nonneg _)) (QP.mul hℓ (QP.const hℓ 8) hK fun _ => Nat.cast_nonneg _)
  refine QP.mono h3 fun i => le_of_eq ?_
  unfold gEa gSd gFz
  rw [hΘ i, hΦ i, hρ i]
  ring

/-! ### The near-band estimate -/

/-- **The near-band estimate at power one**, in the form of (37): the block length enters through its logarithm and through the power `11 (q - 2)`. -/
theorem nb19_le {q c0 C0 : ℝ} {K N : ℕ} {Cq : ℝ≥0∞} {P E Mn t : ℝ≥0} {G : ℝ} (h1 : 1 + Real.log ((K : ℝ) + 2) ≤ G) (h2 : ((Ucap t Mn E : ℝ≥0) : ℝ) ≤ G) :
    nb19 q c0 C0 K N Cq (ENNReal.ofReal 4) P E Mn t ≤
      4096 * Cq * ((1 + localFormConstant c0 C0 q N) * ((P : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * (ENNReal.ofReal (G ^ 2) * ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2)))))) := by
  have g0 : 0 ≤ G := (NNReal.coe_nonneg _).trans h2
  have k1 : ENNReal.ofReal (1 + Real.log ((K : ℝ) + 2)) ≤ ENNReal.ofReal G := ENNReal.ofReal_le_ofReal h1
  have k2 : ((Ucap t Mn E : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal G := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h2
  have k3 : ENNReal.ofReal (G ^ 2) = ENNReal.ofReal G * ENNReal.ofReal G := by
    rw [sq, ENNReal.ofReal_mul g0]
  have k4 : (64 : ℝ≥0∞) * (4 * ENNReal.ofReal 4) = 1024 := by
    rw [ENNReal.ofReal_ofNat]
    norm_num
  unfold nb19 Knb
  rw [k3, k4]
  calc 4 * ((1 + localFormConstant c0 C0 q N) * Cq * ENNReal.ofReal (1 + Real.log ((K : ℝ) + 2)) * ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2))) * 1024) *
        ((Ucap t Mn E : ℝ≥0) : ℝ≥0∞) * (P : ℝ≥0∞) ^ (-(1 / 2) : ℝ) ≤
      4 * ((1 + localFormConstant c0 C0 q N) * Cq * ENNReal.ofReal G * ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2))) * 1024) * ENNReal.ofReal G *
        (P : ℝ≥0∞) ^ (-(1 / 2) : ℝ) :=
        mul_le_mul_left (mul_le_mul' (mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right k1 _) _) _) _) k2) _
    _ = 4 * 1024 * Cq * ((1 + localFormConstant c0 C0 q N) * ((P : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * (ENNReal.ofReal G * ENNReal.ofReal G *
          ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2)))))) := by ring
    _ = _ := by norm_num

end

end TrilinearHilbert.Manuscript.Core
