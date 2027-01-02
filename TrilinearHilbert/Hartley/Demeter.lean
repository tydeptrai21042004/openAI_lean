/-
Copyright (c) 2027 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Defs
import TrilinearHilbert.Hartley.Transfer

/-!
# Unboundedness near `p = 1`

* **`demeter`** — the theorem of Demeter: for `1 < p < 1 + log 2 / log 12` the trilinear Hilbert transform with slopes `1, 2, 3` is not
  bounded from `L^p × L^p × L^p` to `L^(p/3)`;
* **`hartley_unbounded_even`** — Corollary 13: the same for the operator of Hartley type, already on even functions.

The example: every integer with digits `-3, …, 8` in base `12` is `2 u - v`, where `u` has digits `0, 2, 4`, `v` has digits
`0, 1, 2, 3`, and then `2 v - u` has digits `-4, -2, 0, 2, 4, 6`.  So `12 ^ k` consecutive integers need only `3 ^ k`, `4 ^ k` and
`6 ^ k` values of the three functions, and `3 * 4 * 6 = 72`.
-/

noncomputable section

namespace TrilinearHilbert.Hartley

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap ContDiff

/-! ### The digits -/

theorem digits (k : ℕ) : ∃ (S : ℤ) (U V W : Finset ℤ), 0 ≤ S ∧ 11 * S + 1 = 12 ^ k ∧ U.card ≤ 3 ^ k ∧ V.card ≤ 4 ^ k ∧ W.card ≤ 6 ^ k ∧
    (∀ u ∈ U, 0 ≤ u ∧ u ≤ 4 * S) ∧ (∀ v ∈ V, 0 ≤ v ∧ v ≤ 3 * S) ∧
      ∀ n : ℤ, -(3 * S) ≤ n → n ≤ 8 * S → ∃ u ∈ U, ∃ v ∈ V, n = 2 * u - v ∧ 2 * v - u ∈ W := by
  induction k with
  | zero =>
    refine ⟨0, {0}, {0}, {0}, le_rfl, by norm_num, by simp, by simp, by simp, by simp, by simp, fun n h1 h2 => ?_⟩
    obtain rfl : n = 0 := by omega
    exact ⟨0, by simp, 0, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨S, U, V, W, hS, e, cU, cV, cW, bU, bV, h⟩ := ih
    let dU : Finset ℤ := {0, 2, 4}
    let dV : Finset ℤ := {0, 1, 2, 3}
    let dW : Finset ℤ := {-4, -2, 0, 2, 4, 6}
    let ext : Finset ℤ → Finset ℤ → Finset ℤ := fun A D => (A ×ˢ D).image fun z => 12 * z.1 + z.2
    have cext : ∀ A D : Finset ℤ, (ext A D).card ≤ A.card * D.card := fun A D =>
      Finset.card_image_le.trans (by rw [Finset.card_product])
    have mext : ∀ {A D : Finset ℤ} {a d : ℤ}, a ∈ A → d ∈ D → 12 * a + d ∈ ext A D := fun {A D a d} ha hd =>
      Finset.mem_image.2 ⟨(a, d), Finset.mem_product.2 ⟨ha, hd⟩, rfl⟩
    have iext : ∀ {A D : Finset ℤ} {z : ℤ}, z ∈ ext A D → ∃ a ∈ A, ∃ d ∈ D, 12 * a + d = z := fun {A D z} hz => by
      obtain ⟨⟨a, d⟩, h1, h2⟩ := Finset.mem_image.1 hz
      exact ⟨a, (Finset.mem_product.1 h1).1, d, (Finset.mem_product.1 h1).2, h2⟩
    refine ⟨12 * S + 1, ext U dU, ext V dV, ext W dW, by omega, by rw [pow_succ]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (cext U dU).trans ?_
      rw [pow_succ]; exact Nat.mul_le_mul cU (by decide)
    · refine (cext V dV).trans ?_
      rw [pow_succ]; exact Nat.mul_le_mul cV (by decide)
    · refine (cext W dW).trans ?_
      rw [pow_succ]; exact Nat.mul_le_mul cW (by decide)
    · intro u hu
      obtain ⟨a, ha, d, hd, rfl⟩ := iext hu
      have h1 := bU a ha
      have h2 : d = 0 ∨ d = 2 ∨ d = 4 := by simpa [dU] using hd
      omega
    · intro v hv
      obtain ⟨a, ha, d, hd, rfl⟩ := iext hv
      have h1 := bV a ha
      have h2 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by simpa [dV] using hd
      omega
    · intro n h1 h2
      obtain ⟨u, hu, v, hv, e1, e2⟩ := h ((n + 3) / 12) (by omega) (by omega)
      have dig : ∀ x : ℤ, -3 ≤ x → x ≤ 8 → ∃ a ∈ dU, ∃ b ∈ dV, x = 2 * a - b ∧ 2 * b - a ∈ dW := by
        intro x hx1 hx2
        interval_cases x <;> decide
      obtain ⟨a, ha, b, hb, e3, e4⟩ := dig (n - 12 * ((n + 3) / 12)) (by omega) (by omega)
      refine ⟨12 * u + a, mext hu ha, 12 * v + b, mext hv hb, by omega, ?_⟩
      have := mext (A := W) (D := dW) e2 e4
      rwa [show 12 * (2 * v - u) + (2 * b - a) = 2 * (12 * v + b) - (12 * u + a) by ring] at this

/-! ### A smooth function which is `1` near a finite set -/

/-- `1` at distance `≤ 1/4` from `S`, `0` at distance `> 1/2` from `S`. -/
def bump (S : Finset ℝ) (y : ℝ) : ℝ := 1 - ∏ s ∈ S, (1 - chi (4 * (y - s)))

theorem bump_prod_mem (S : Finset ℝ) (y : ℝ) : 0 ≤ ∏ s ∈ S, (1 - chi (4 * (y - s))) ∧ ∏ s ∈ S, (1 - chi (4 * (y - s))) ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => sub_nonneg.2 (chi_le _),
    Finset.prod_le_one₀ (fun _ _ => sub_nonneg.2 (chi_le _)) fun _ _ => sub_le_self _ (chi_nonneg _)⟩

theorem bump_nonneg (S : Finset ℝ) (y : ℝ) : 0 ≤ bump S y := sub_nonneg.2 (bump_prod_mem S y).2

theorem bump_le (S : Finset ℝ) (y : ℝ) : bump S y ≤ 1 := sub_le_self _ (bump_prod_mem S y).1

theorem bump_one {S : Finset ℝ} {y s : ℝ} (hs : s ∈ S) (h : |y - s| ≤ 1 / 4) : bump S y = 1 := by
  have e : 1 - chi (4 * (y - s)) = 0 := by
    rw [chi_one, sub_self]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  rw [bump, Finset.prod_eq_zero hs e, sub_zero]

theorem bump_near {S : Finset ℝ} {y : ℝ} (h : bump S y ≠ 0) : ∃ s ∈ S, |y - s| ≤ 1 / 2 := by
  by_contra hc
  push Not at hc
  refine h ?_
  rw [bump, Finset.prod_eq_one, sub_self]
  intro s hs
  rw [chi_zero, sub_zero]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hc s hs]

theorem bump_smooth (S : Finset ℝ) : ContDiff ℝ ∞ (bump S) := by
  unfold bump
  refine contDiff_const.sub (contDiff_prod fun s _ => contDiff_const.sub (chi_smooth.comp ?_))
  fun_prop

theorem bump_support (S : Finset ℝ) : HasCompactSupport (bump S) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -((∑ s ∈ S, |s|) + 1)) (b := (∑ s ∈ S, |s|) + 1)) fun y hy => ?_
  by_contra h
  obtain ⟨s, hs, h1⟩ := bump_near h
  have h2 : |s| ≤ ∑ s ∈ S, |s| := Finset.single_le_sum (fun _ _ => abs_nonneg _) hs
  refine hy (abs_le.1 ?_)
  calc |y| = |(y - s) + s| := by ring_nf
    _ ≤ |y - s| + |s| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- The bump function as a Schwartz function. -/
def sbump (S : Finset ℝ) : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun y => (bump S y : ℂ))
    ((bump_support S).comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp (bump_smooth S))

theorem sbump_apply (S : Finset ℝ) (y : ℝ) : sbump S y = (bump S y : ℂ) := rfl

theorem sbump_norm (S : Finset ℝ) {p : ℝ} (hp : 0 < p) :
    eLpNorm (sbump S) (ENNReal.ofReal p) volume ≤ (S.card : ℝ≥0∞) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    (sbump S).continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ y, ‖sbump S y‖ₑ ^ p ≤ ∫⁻ y, ∑ s ∈ S, (Icc (s - 1 / 2) (s + 1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
        refine lintegral_mono fun y => ?_
        show ‖sbump S y‖ₑ ^ p ≤ ∑ s ∈ S, (Icc (s - 1 / 2) (s + 1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) y
        by_cases h : bump S y = 0
        · rw [sbump_apply, h, Complex.ofReal_zero, enorm_zero, ENNReal.zero_rpow_of_pos hp]; exact zero_le
        · obtain ⟨s, hs, h1⟩ := bump_near h
          have h2 : y ∈ Icc (s - 1 / 2) (s + 1 / 2) := by
            have := abs_le.1 h1
            constructor <;> linarith [this.1, this.2]
          have h3 : ‖sbump S y‖ₑ ≤ 1 := by
            rw [sbump_apply, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg S y), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (bump_le S y)
          calc _ ≤ 1 := ENNReal.rpow_le_one h3 hp.le
            _ = (Icc (s - 1 / 2) (s + 1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) y := (indicator_of_mem h2 (fun _ => (1 : ℝ≥0∞))).symm
            _ ≤ _ := Finset.single_le_sum (f := fun s => (Icc (s - 1 / 2) (s + 1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) y)
                (fun _ _ => zero_le) hs
    _ = ∑ s ∈ S, volume (Icc (s - 1 / 2) (s + 1 / 2)) := by
        rw [lintegral_finsetSum _ fun s _ => measurable_const.indicator measurableSet_Icc]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_one]
    _ = S.card := by
        have one : ∀ s ∈ S, volume (Icc (s - 1 / 2) (s + 1 / 2)) = 1 := fun s _ => by
          rw [Real.volume_Icc, ← ENNReal.ofReal_one]; congr 1; ring
        rw [Finset.sum_congr rfl one]
        simp

/-! ### The lower bound at one scale -/

/-- The set of the integers of `A`, moved by `c`. -/
def moved (A : Finset ℤ) (c : ℝ) : Finset ℝ := A.image fun a : ℤ => (a : ℝ) + c

theorem moved_card (A : Finset ℤ) (c : ℝ) : (moved A c).card ≤ A.card := Finset.card_image_le

/-- At one scale `N = 12 ^ k`, the bound with constant `C` fails unless `(N / 8) ^ (3 / p) / (48 N) ≤ C * 72 ^ (k / p)`. -/
theorem one_scale {p : ℝ} (hp : 0 < p) {C : ℝ≥0} (h : PVBound (trunc ![1, 2, 3]) (fun _ => ENNReal.ofReal p) (ENNReal.ofReal (p / 3)) C)
    (k : ℕ) : ((12 : ℝ) ^ k / 8) ^ (3 / p) / (48 * 12 ^ k) ≤ C * ((72 : ℝ) ^ k) ^ (1 / p) := by
  obtain ⟨S, U, V, W, hS, eS, cU, cV, cW, bU, bV, hn⟩ := digits k
  set N : ℝ := 12 ^ k with hNdef
  have eN : 11 * (S : ℝ) + 1 = N := by rw [hNdef]; exact_mod_cast eS
  have S0 : (0 : ℝ) ≤ S := by exact_mod_cast hS
  have N1 : 1 ≤ N := by linarith
  let F : Fin 3 → Finset ℝ := ![moved U (-(3 * N)), moved V (-(6 * N)), moved W (-(9 * N))]
  let f : Fin 3 → 𝓢(ℝ, ℂ) := fun j => sbump (F j)
  have hb : ∀ j, (![1, 2, 3] : Fin 3 → ℝ) j ≠ 0 := by intro j; fin_cases j <;> simp
  obtain ⟨g, hg, hnorm⟩ := h f trivial
  have gT : g = T ![1, 2, 3] fun j => f j := funext fun x => tendsto_nhds_unique (hg x) (tendsto_T f hb x)
  have mg : AEStronglyMeasurable g volume := by rw [gT]; exact (T_meas f _).aestronglyMeasurable
  -- the real integrand
  let H : ℝ → ℝ → ℝ := fun x t => (bump (F 0) (x - t) * bump (F 1) (x - 2 * t) * bump (F 2) (x - 3 * t)) / t
  have hH : ∀ x t, (∏ j, f j (x - (![1, 2, 3] : Fin 3 → ℝ) j * t)) / (t : ℂ) = (H x t : ℂ) := by
    intro x t
    rw [Fin.prod_univ_three]
    show sbump (F 0) (x - 1 * t) * sbump (F 1) (x - 2 * t) * sbump (F 2) (x - 3 * t) / (t : ℂ) = _
    rw [one_mul, sbump_apply, sbump_apply, sbump_apply]
    simp only [H]
    push_cast
    rfl
  have pos : ∀ x t : ℝ, -(3 * (S : ℝ)) - 1 ≤ x → 0 ≤ H x t := by
    intro x t hx
    by_cases h0 : bump (F 0) (x - t) = 0
    · simp [H, h0]
    · obtain ⟨s, hs, h1⟩ := bump_near h0
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (show s ∈ moved U (-(3 * N)) from hs)
      have h2 := bU u hu
      have h3 : (u : ℝ) ≤ 4 * S := by exact_mod_cast h2.2
      have h4 := (abs_le.1 h1).2
      have ht : 0 ≤ t := by linarith
      exact div_nonneg (mul_nonneg (mul_nonneg (bump_nonneg _ _) (bump_nonneg _ _)) (bump_nonneg _ _)) ht
  -- the lower bound at the points near the integers
  have low : ∀ n : ℤ, -(3 * S) ≤ n → n ≤ 8 * S → ∀ x : ℝ, |x - n| ≤ 1 / 16 → 1 / (48 * N) ≤ ‖g x‖ := by
    intro n n1 n2 x hx
    obtain ⟨u, hu, v, hv, e1, e2⟩ := hn n n1 n2
    have bu := bU u hu
    have bv := bV v hv
    have bu1 : (0 : ℝ) ≤ u := by exact_mod_cast bu.1
    have bu2 : (u : ℝ) ≤ 4 * S := by exact_mod_cast bu.2
    have bv1 : (0 : ℝ) ≤ v := by exact_mod_cast bv.1
    have bv2 : (v : ℝ) ≤ 3 * S := by exact_mod_cast bv.2
    have en : (n : ℝ) = 2 * u - v := by exact_mod_cast e1
    have nn1 : -(3 * (S : ℝ)) ≤ n := by exact_mod_cast n1
    have hx' := abs_le.1 hx
    let t0 : ℝ := u - v + 3 * N
    have t1 : 2 * N ≤ t0 := by show 2 * N ≤ (u : ℝ) - v + 3 * N; linarith
    have t2 : t0 ≤ 5 * N := by show (u : ℝ) - v + 3 * N ≤ 5 * N; linarith
    have onJ : ∀ t ∈ Icc (t0 - 1 / 16) (t0 + 1 / 16), 1 / (6 * N) ≤ H x t := by
      intro t ht
      have a1 := ht.1
      have a2 := ht.2
      have tpos : 0 < t := by linarith
      have b0 : bump (F 0) (x - t) = 1 := by
        refine bump_one (S := F 0) (s := (u : ℝ) + -(3 * N)) (Finset.mem_image.2 ⟨u, hu, rfl⟩) ?_
        rw [abs_le]
        constructor <;> simp only [t0] at a1 a2 <;> linarith [hx'.1, hx'.2]
      have b1 : bump (F 1) (x - 2 * t) = 1 := by
        refine bump_one (S := F 1) (s := (v : ℝ) + -(6 * N)) (Finset.mem_image.2 ⟨v, hv, rfl⟩) ?_
        rw [abs_le]
        constructor <;> simp only [t0] at a1 a2 <;> linarith [hx'.1, hx'.2]
      have b2 : bump (F 2) (x - 3 * t) = 1 := by
        refine bump_one (S := F 2) (s := ((2 * v - u : ℤ) : ℝ) + -(9 * N)) (Finset.mem_image.2 ⟨2 * v - u, e2, rfl⟩) ?_
        push_cast
        rw [abs_le]
        constructor <;> simp only [t0] at a1 a2 <;> linarith [hx'.1, hx'.2]
      show 1 / (6 * N) ≤ bump (F 0) (x - t) * bump (F 1) (x - 2 * t) * bump (F 2) (x - 3 * t) / t
      rw [b0, b1, b2, one_mul, one_mul]
      exact one_div_le_one_div_of_le tpos (by linarith)
    have main : ∀ δ ∈ Ioo (0 : ℝ) 1, 1 / (48 * N) ≤ ‖trunc ![1, 2, 3] (fun j => f j) x δ‖ := by
      intro δ hδ
      obtain ⟨K, hK⟩ := nice_prod f x hb
      have ic := hK.cut_integrable hδ.1
      simp only [hH] at ic
      have ir : Integrable (H x) (volume.restrict {t : ℝ | δ < |t|}) := ic.re
      have sub : Icc (t0 - 1 / 16) (t0 + 1 / 16) ⊆ {t : ℝ | δ < |t|} := fun t ht => by
        have a1 := ht.1
        have : δ < t := by linarith [hδ.2]
        exact this.trans_le (le_abs_self t)
      have e : trunc ![1, 2, 3] (fun j => f j) x δ = ((∫ t in {t : ℝ | δ < |t|}, H x t : ℝ) : ℂ) := by
        unfold trunc
        simp only [hH]
        exact integral_ofReal
      have x1 : -(3 * (S : ℝ)) - 1 ≤ x := by linarith [hx'.1]
      have q0 : 0 ≤ ∫ t in {t : ℝ | δ < |t|}, H x t := integral_nonneg fun t => pos x t x1
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q0]
      calc 1 / (48 * N) = ∫ _t in Icc (t0 - 1 / 16) (t0 + 1 / 16), 1 / (6 * N) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
            have : N ≠ 0 := by positivity
            field_simp
            ring
        _ ≤ ∫ t in Icc (t0 - 1 / 16) (t0 + 1 / 16), H x t :=
            setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc])) (IntegrableOn.mono_set ir sub) measurableSet_Icc onJ
        _ ≤ _ := setIntegral_mono_set ir (Eventually.of_forall fun t => pos x t x1) (Eventually.of_forall sub)
    refine ge_of_tendsto (hg x).norm ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    exact main δ hδ
  -- the lower bound of the norm
  let E : ℤ → Set ℝ := fun n => Icc ((n : ℝ) - 1 / 16) (n + 1 / 16)
  let I : Finset ℤ := Finset.Icc (-(3 * S)) (8 * S)
  have cI : (I.card : ℝ≥0∞) = ENNReal.ofReal N := by
    have h1 : I.card = 12 ^ k := by
      have h2 : ((8 * S + 1 - -(3 * S)).toNat : ℤ) = 12 ^ k := by rw [Int.toNat_of_nonneg (by omega)]; omega
      rw [Int.card_Icc]; exact_mod_cast h2
    rw [h1, hNdef, ← ENNReal.ofReal_natCast]; push_cast; rfl
  have vE : volume (⋃ n ∈ I, E n) = ENNReal.ofReal (N / 8) := by
    rw [measure_biUnion_finset ?_ fun n _ => measurableSet_Icc]
    · have : ∀ n ∈ I, volume (E n) = ENNReal.ofReal (1 / 8) := fun n _ => by
        show volume (Icc _ _) = _
        rw [Real.volume_Icc]; congr 1; ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, cI, ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    · intro m _ n _ hmn
      refine Set.disjoint_left.2 fun x h1 h2 => hmn ?_
      have a : |(m : ℝ) - n| < 1 := by
        rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have b : |m - n| < 1 := by exact_mod_cast a
      have := Int.abs_lt_one_iff.1 b
      omega
  have p3 : 0 < p / 3 := by positivity
  have lower : ENNReal.ofReal ((N / 8) ^ (3 / p) / (48 * N)) ≤ eLpNorm g (ENNReal.ofReal (p / 3)) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 p3).ne' ENNReal.ofReal_ne_top mg, ENNReal.toReal_ofReal p3.le]
    have c : (ENNReal.ofReal (1 / (48 * N))) ^ (p / 3) * ENNReal.ofReal (N / 8) ≤ ∫⁻ x, ‖g x‖ₑ ^ (p / 3) := by
      rw [← vE, ← setLIntegral_const]
      refine le_trans ?_ (setLIntegral_le_lintegral (⋃ n ∈ I, E n) _)
      refine setLIntegral_mono' (Finset.measurableSet_biUnion _ fun n _ => measurableSet_Icc) fun x hx => ?_
      simp only [mem_iUnion] at hx
      obtain ⟨n, hnI, hxn⟩ := hx
      have h1 := Finset.mem_Icc.1 hnI
      refine ENNReal.rpow_le_rpow ?_ p3.le
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (low n h1.1 h1.2 x ?_)
      rw [abs_le]; constructor <;> linarith [hxn.1, hxn.2]
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow c (by positivity))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel p3.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show 1 / (p / 3) = 3 / p by field_simp]
    ring
  -- the upper bound of the norms
  have card_le : ∀ (A : Finset ℤ) (c : ℝ) (m : ℕ), A.card ≤ m →
      eLpNorm (sbump (moved A c)) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ((m : ℝ) ^ (1 / p)) := fun A c m hA => by
    refine (sbump_norm _ hp).trans ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ENNReal.ofReal_natCast]
    exact ENNReal.rpow_le_rpow (by exact_mod_cast (moved_card A c).trans hA) (by positivity)
  have upper : ∏ j, eLpNorm (f j) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (((72 : ℝ) ^ k) ^ (1 / p)) := by
    rw [Fin.prod_univ_three]
    have h0 : eLpNorm (f 0) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (((3 ^ k : ℕ) : ℝ) ^ (1 / p)) := card_le U _ _ cU
    have h1 : eLpNorm (f 1) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (((4 ^ k : ℕ) : ℝ) ^ (1 / p)) := card_le V _ _ cV
    have h2 : eLpNorm (f 2) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (((6 ^ k : ℕ) : ℝ) ^ (1 / p)) := card_le W _ _ cW
    refine (mul_le_mul' (mul_le_mul' h0 h1) h2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    push_cast
    rw [← mul_pow, ← mul_pow]
    norm_num
  have fin := lower.trans (hnorm.trans (mul_le_mul_right upper (C : ℝ≥0∞)))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at fin
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 fin

/-- **The theorem of Demeter.** -/
theorem demeter {p : ℝ} (h1 : 1 < p) (h2 : p < 1 + Real.log 2 / Real.log 12) (C : ℝ≥0) :
    ¬ PVBound (trunc ![1, 2, 3]) (fun _ => ENNReal.ofReal p) (ENNReal.ofReal (p / 3)) C := by
  intro h
  have p0 : 0 < p := by linarith
  have l12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  let ρ : ℝ := 12 ^ (3 / p - 1) / 72 ^ (1 / p)
  have hρ : 1 < ρ := by
    show 1 < (12 : ℝ) ^ (3 / p - 1) / 72 ^ (1 / p)
    rw [one_lt_div (by positivity), ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_rpow (by norm_num)]
    have e72 : Real.log 72 = 2 * Real.log 12 - Real.log 2 := by
      have : (72 : ℝ) = 12 ^ 2 / 2 := by norm_num
      rw [this, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have h3 : (p - 1) * Real.log 12 < Real.log 2 := by rw [← lt_div_iff₀ l12]; linarith
    rw [e72, show 1 / p * (2 * Real.log 12 - Real.log 2) = (2 * Real.log 12 - Real.log 2) / p by ring,
      show (3 / p - 1) * Real.log 12 = ((3 - p) * Real.log 12) / p by field_simp]
    exact (div_lt_div_iff_of_pos_right p0).2 (by linarith)
  have bound : ∀ k : ℕ, ρ ^ k ≤ C * 48 * 8 ^ (3 / p) := by
    intro k
    have h3 := one_scale p0 h k
    have a : (0 : ℝ) < 12 ^ k := by positivity
    have e1 : ρ ^ k = ((12 : ℝ) ^ k) ^ (3 / p) / 12 ^ k / (72 ^ k) ^ (1 / p) := by
      show ((12 : ℝ) ^ (3 / p - 1) / 72 ^ (1 / p)) ^ k = _
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        mul_comm (3 / p - 1), mul_comm (1 / p), Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast,
        Real.rpow_natCast, Real.rpow_sub_one a.ne']
    rw [Real.div_rpow a.le (by norm_num)] at h3
    have b : (0 : ℝ) < 8 ^ (3 / p) := by positivity
    have c : (0 : ℝ) < ((72 : ℝ) ^ k) ^ (1 / p) := by positivity
    rw [e1, div_le_iff₀ c]
    calc ((12 : ℝ) ^ k) ^ (3 / p) / 12 ^ k = (((12 : ℝ) ^ k) ^ (3 / p) / 8 ^ (3 / p) / (48 * 12 ^ k)) * (48 * 8 ^ (3 / p)) := by
          field_simp
      _ ≤ (C * (72 ^ k) ^ (1 / p)) * (48 * 8 ^ (3 / p)) := by gcongr
      _ = _ := by ring
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρ).eventually_gt_atTop (C * 48 * 8 ^ (3 / p))).exists
  exact absurd (bound k) (not_le.2 hk)

/-- The exponent in the form of Demeter. -/
theorem demeter_exponent : 1 + Real.logb 6 2 / (1 + Real.logb 6 2) = 1 + Real.log 2 / Real.log 12 := by
  have l6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : Real.log 12 = Real.log 6 + Real.log 2 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [Real.logb, e]
  field_simp

/-- **Corollary 13**: near `p = 1` the operator of Hartley type is not bounded, already on even functions. -/
theorem hartley_unbounded_even {p : ℝ} (h1 : 1 < p) (h2 : p < 1 + Real.log 2 / Real.log 12) (C : ℝ≥0) :
    ¬ PVBoundOn (HasParity (Finset.univ : Finset (Fin 3))) (truncHar ![1, 2, 3]) (fun _ => ENNReal.ofReal p)
      (ENNReal.ofReal (p / 3)) C := by
  intro h
  have p0 : 0 < p := by linarith
  have ha : ∀ j, 0 < (![1, 2, 3] : Fin 3 → ℝ) j := by intro j; fin_cases j <;> simp
  have hi : Function.Injective (![1, 2, 3] : Fin 3 → ℝ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  have hs : ∑ _j : Fin 3, (ENNReal.ofReal p)⁻¹ = (ENNReal.ofReal (p / 3))⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_inv_of_pos p0,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  have h3 := transfer_lower_parity ha hi (fun _ => (ENNReal.ofReal_pos.2 p0).ne') (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top hs Finset.univ h
  have e : (fun j => sg (Finset.univ : Finset (Fin 3)) j * (![1, 2, 3] : Fin 3 → ℝ) j) = ![1, 2, 3] := funext fun j => by simp [sg]
  rw [e] at h3
  exact demeter h1 h2 C h3

/-- Corollary 13 without the restriction to even functions. -/
theorem hartley_unbounded {p : ℝ} (h1 : 1 < p) (h2 : p < 1 + Real.log 2 / Real.log 12) (C : ℝ≥0) :
    ¬ PVBound (truncHar ![1, 2, 3]) (fun _ => ENNReal.ofReal p) (ENNReal.ofReal (p / 3)) C :=
  fun h => hartley_unbounded_even h1 h2 C fun f _ => h f trivial

end TrilinearHilbert.Hartley

end
