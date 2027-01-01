/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section04.Lemma4_3
import TrilinearHilbert.Section04.Lemma4_5
import TrilinearHilbert.Section06.Lemma6_6
import TrilinearHilbert.Section08.Lemma8_11_and_8_12
import TrilinearHilbert.Section08.Lemma8_2_and_8_4_to_8_6
import TrilinearHilbert.Section09.Lemma9_1
import TrilinearHilbert.Section09.Lemma9_1_Counting
import TrilinearHilbert.Section09.Proposition9_3_GroupSums
import TrilinearHilbert.Statement.Theorem1_1

/-!
# Proposition 9.2

## Contents

1. Section 9.2 (p. 79): the torus `H` and the Haar estimate
2. The finite expansions of Section 9.2 (pp. 79-80)
3. The Fourier transform of an admissible kernel (pp. 79-80)
4. The frequency test for four core roles (pp. 79-80)
5. The frequency test for three core roles (pp. 80-81)
6. Equation (32): the frequency test for three core roles and one side role (pp. 80-81)
7. Equation (30) (p. 79): torus amplitudes against the local size
8. The first successful height (Section 9.1, p. 78, and the end of Section 9.2, p. 81)
9. Proposition 9.2 (pp. 87-88): the data of the sparse-count lemma
-/

/-!
# Section 9.2 (p. 79): the torus `H` and the Haar estimate

The connected torus `H = (K_B ∩ ℤ^d)^⊥` is represented by `T^k` and a surjection `π : ℤ^d → ℤ^k` with kernel
`K_B ∩ ℤ^d`: the restriction to `H` of the character `n` is the character `π n` of `T^k`.

* `exists_proj` — such a `π` exists for every saturated sublattice;
* `ch λ`, `ch_int` — characters and their orthogonality;
* `shear` — for `a ≠ b` the pair `(u + a v, u + b v)` has independent Haar distributed coordinates;
* **`haar4`** — `∫∫ ∏_{j<4} |h_j(u + a_j v)| ≤ ∏ ‖h_j‖₂` (by Cauchy-Schwarz and pairwise independence, instead of the
  multilinear interpolation of the paper);
* `tp`, `tp_sq` — trigonometric polynomials and Parseval;
* `coef4` — a double Fourier coefficient of `R ∏ g_j(u + a_j v)`;
* `coef3` — the `ℓ²` bound for the horizontal coefficients of `D_m`.
-/

namespace TrilinearHilbert.Manuscript.Freq

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

/-! ### The projection to the characters of `H` -/

/-- **The dual of the quotient**: a saturated sublattice of `ℤ^d` is the kernel of a surjection onto some `ℤ^k`. -/
theorem exists_proj {d : ℕ} (K : Submodule ℤ (Fin d → ℤ)) (hsat : ∀ (n : ℤ) (x : Fin d → ℤ), n ≠ 0 → n • x ∈ K → x ∈ K) :
    ∃ (k : ℕ) (π : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)), LinearMap.ker π = K ∧ Function.Surjective π := by
  haveI : Module.IsTorsionFree ℤ ((Fin d → ℤ) ⧸ K) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun n q hq => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
    by_cases hn : n = 0
    · exact Or.inl hn
    · refine Or.inr ?_
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
      exact (Submodule.Quotient.mk_eq_zero K).2 (hsat n x hn hq)
  obtain ⟨k, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := (Fin d → ℤ) ⧸ K)
  refine ⟨k, b.equivFun.toLinearMap.comp K.mkQ, ?_, ?_⟩
  · rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
  · exact b.equivFun.surjective.comp (Submodule.mkQ_surjective K)

/-! ### Characters -/

/-- The circle `ℝ/ℤ`. -/
abbrev T1 : Type := AddCircle (1 : ℝ)

/-- The torus `T^k`. -/
abbrev Tor (k : ℕ) : Type := Fin k → T1

/-- Haar probability on `T^k`. -/
def hm (k : ℕ) : Measure (Tor k) := Measure.pi fun _ => AddCircle.haarAddCircle

instance (k : ℕ) : IsProbabilityMeasure (hm k) := by
  unfold hm
  infer_instance

instance (k : ℕ) : (hm k).IsAddLeftInvariant := by
  unfold hm
  infer_instance

variable {k : ℕ}

/-- The character `λ`. -/
def ch (lam : Fin k → ℤ) (u : Tor k) : ℂ := ∏ i, fourier (lam i) (u i)

theorem fourier_pt_add (n : ℤ) (x y : T1) : (fourier n (x + y) : ℂ) = fourier n x * fourier n y := by
  rw [fourier_apply, fourier_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourier_pt_smul (n m : ℤ) (x : T1) : (fourier n (m • x) : ℂ) = fourier (n * m) x := by
  rw [fourier_apply, fourier_apply, mul_smul]

theorem ch_pt_add (lam : Fin k → ℤ) (u v : Tor k) : ch lam (u + v) = ch lam u * ch lam v := by
  unfold ch
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => fourier_pt_add _ _ _

theorem ch_pt_smul (lam : Fin k → ℤ) (m : ℤ) (u : Tor k) : ch lam (m • u) = ch (m • lam) u := by
  unfold ch
  refine prod_congr rfl fun i _ => ?_
  show (fourier (lam i) (m • u i) : ℂ) = fourier (m * lam i) (u i)
  rw [fourier_pt_smul, mul_comm]

theorem ch_add (lam mu : Fin k → ℤ) (u : Tor k) : ch (lam + mu) u = ch lam u * ch mu u := by
  unfold ch
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => fourier_add

theorem ch_zero (u : Tor k) : ch (0 : Fin k → ℤ) u = 1 := by
  unfold ch
  exact prod_eq_one fun i _ => fourier_zero

theorem ch_neg (lam : Fin k → ℤ) (u : Tor k) : ch (-lam) u = conj (ch lam u) := by
  unfold ch
  rw [map_prod]
  exact prod_congr rfl fun i _ => fourier_neg

theorem ch_norm (lam : Fin k → ℤ) (u : Tor k) : ‖ch lam u‖ = 1 := by
  unfold ch
  rw [norm_prod]
  refine prod_eq_one fun i _ => ?_
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem ch_cont (lam : Fin k → ℤ) : Continuous (ch lam) := by
  unfold ch
  exact continuous_finsetProd _ fun i _ => (fourier (lam i)).continuous.comp (continuous_apply i)

theorem fourier_int (n : ℤ) : ∫ x : T1, (fourier n x : ℂ) ∂AddCircle.haarAddCircle = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · rw [if_pos hn, hn]
    have h1 : ∀ x : T1, (fourier (0 : ℤ) x : ℂ) = 1 := fun x => fourier_zero
    rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_const, probReal_univ, one_smul]
  · rw [if_neg hn]
    exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hn zero_lt_one)

/-- **Orthogonality**: a nontrivial character has mean zero. -/
theorem ch_int (lam : Fin k → ℤ) : ∫ u, ch lam u ∂(hm k) = if lam = 0 then 1 else 0 := by
  unfold ch hm
  rw [integral_fintype_prod_eq_prod (fun i (x : T1) => (fourier (lam i) x : ℂ))]
  by_cases h : lam = 0
  · rw [if_pos h, h]
    refine prod_eq_one fun i _ => ?_
    rw [fourier_int]
    exact if_pos rfl
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine prod_eq_zero (mem_univ i) ?_
    rw [fourier_int]
    exact if_neg hi

/-! ### Independence of two progression coordinates -/

theorem smul_mp {n : ℤ} (hn : n ≠ 0) : MeasurePreserving (fun u : Tor k => n • u) (hm k) (hm k) :=
  measurePreserving_pi (fun _ => AddCircle.haarAddCircle) (fun _ => AddCircle.haarAddCircle)
    fun _ => Measure.measurePreserving_zsmul AddCircle.haarAddCircle hn

theorem smul_meas (n : ℤ) : Measurable fun u : Tor k => n • u := (continuous_zsmul n).measurable

/-- **For `a ≠ b` the map `(u, v) ↦ (u + a v, u + b v)` preserves Haar measure** on `H²`. -/
theorem shear {a b : ℤ} (hab : a ≠ b) :
    MeasurePreserving (fun p : Tor k × Tor k => (p.1 + a • p.2, p.1 + b • p.2)) ((hm k).prod (hm k))
      ((hm k).prod (hm k)) := by
  have h1 : MeasurePreserving (fun p : Tor k × Tor k => (p.1, a • p.1 + p.2)) ((hm k).prod (hm k))
      ((hm k).prod (hm k)) :=
    (MeasurePreserving.id (hm k)).skew_product (g := fun v u => a • v + u)
      (((smul_meas a).comp measurable_fst).add measurable_snd)
      (Filter.Eventually.of_forall fun v => map_add_left_eq_self (hm k) (a • v))
  have hc : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h2 : MeasurePreserving (fun p : Tor k × Tor k => (p.1, p.1 + (b - a) • p.2)) ((hm k).prod (hm k))
      ((hm k).prod (hm k)) :=
    (MeasurePreserving.id (hm k)).skew_product (g := fun u v => u + (b - a) • v)
      (measurable_fst.add ((smul_meas (b - a)).comp measurable_snd))
      (Filter.Eventually.of_forall fun u => ((measurePreserving_add_left (hm k) u).comp (smul_mp hc)).map_eq)
  have hs : MeasurePreserving (Prod.swap : Tor k × Tor k → Tor k × Tor k) ((hm k).prod (hm k)) ((hm k).prod (hm k)) :=
    Measure.measurePreserving_swap
  have h3 := h2.comp (hs.comp (h1.comp hs))
  have e : (fun p : Tor k × Tor k => (p.1 + a • p.2, p.1 + b • p.2)) =
      (fun p : Tor k × Tor k => (p.1, p.1 + (b - a) • p.2)) ∘
        (Prod.swap ∘ ((fun p : Tor k × Tor k => (p.1, a • p.1 + p.2)) ∘ Prod.swap)) := by
    funext p
    show (p.1 + a • p.2, p.1 + b • p.2) = (a • p.2 + p.1, a • p.2 + p.1 + (b - a) • p.2)
    refine Prod.ext (add_comm _ _) ?_
    show p.1 + b • p.2 = a • p.2 + p.1 + (b - a) • p.2
    rw [sub_smul]
    abel
  rw [e]
  exact h3

theorem holder22 : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two

/-- The `L²` norm on `H`. -/
def Nn (f : Tor k → ℂ) : ℝ≥0∞ := (∫⁻ u, ‖f u‖ₑ ^ (2 : ℝ) ∂(hm k)) ^ (1 / 2 : ℝ)

theorem pair_int {a b : ℤ} (hab : a ≠ b) {f g : Tor k → ℂ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, (‖f (p.1 + a • p.2)‖ₑ * ‖g (p.1 + b • p.2)‖ₑ) ^ (2 : ℝ) ∂((hm k).prod (hm k))) ^ (1 / 2 : ℝ) =
      Nn f * Nn g := by
  have hf2 : Measurable fun u => ‖f u‖ₑ ^ (2 : ℝ) := hf.enorm.pow_const _
  have hg2 : Measurable fun u => ‖g u‖ₑ ^ (2 : ℝ) := hg.enorm.pow_const _
  have h1 : ∫⁻ p, (‖f (p.1 + a • p.2)‖ₑ * ‖g (p.1 + b • p.2)‖ₑ) ^ (2 : ℝ) ∂((hm k).prod (hm k)) =
      ∫⁻ q : Tor k × Tor k, ‖f q.1‖ₑ ^ (2 : ℝ) * ‖g q.2‖ₑ ^ (2 : ℝ) ∂((hm k).prod (hm k)) := by
    rw [← (shear (k := k) hab).lintegral_comp (f := fun q : Tor k × Tor k => ‖f q.1‖ₑ ^ (2 : ℝ) * ‖g q.2‖ₑ ^ (2 : ℝ)) ((hf2.comp measurable_fst).mul (hg2.comp measurable_snd))]
    refine lintegral_congr fun p => ?_
    exact ENNReal.mul_rpow_of_nonneg _ _ zero_le_two
  rw [h1, lintegral_prod_mul hf2.aemeasurable hg2.aemeasurable, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rfl

theorem arg_meas (a : ℤ) : Measurable fun p : Tor k × Tor k => p.1 + a • p.2 :=
  measurable_fst.add ((smul_meas a).comp measurable_snd)

/-- **The Haar estimate for the progression form.** -/
theorem haar4 {a : Fin 4 → ℤ} (h01 : a 0 ≠ a 1) (h23 : a 2 ≠ a 3) {h : Fin 4 → Tor k → ℂ} (hh : ∀ j, Measurable (h j)) :
    ∫⁻ p, ∏ j, ‖h j (p.1 + a j • p.2)‖ₑ ∂((hm k).prod (hm k)) ≤ ∏ j, Nn (h j) := by
  have hm' : ∀ j, Measurable fun p : Tor k × Tor k => ‖h j (p.1 + a j • p.2)‖ₑ := fun j =>
    ((hh j).comp (arg_meas (a j))).enorm
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ((hm k).prod (hm k)) holder22
    (f := fun p => ‖h 0 (p.1 + a 0 • p.2)‖ₑ * ‖h 1 (p.1 + a 1 • p.2)‖ₑ)
    (g := fun p => ‖h 2 (p.1 + a 2 • p.2)‖ₑ * ‖h 3 (p.1 + a 3 • p.2)‖ₑ)
    ((hm' 0).mul (hm' 1)).aemeasurable ((hm' 2).mul (hm' 3)).aemeasurable
  rw [pair_int h01 (hh 0) (hh 1), pair_int h23 (hh 2) (hh 3)] at h1
  rw [Fin.prod_univ_four]
  refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) (h1.trans (le_of_eq ?_))
  · rw [Fin.prod_univ_four, mul_assoc (‖h 0 (p.1 + a 0 • p.2)‖ₑ * ‖h 1 (p.1 + a 1 • p.2)‖ₑ)]
    rfl
  · rw [mul_assoc (Nn (h 0) * Nn (h 1))]

/-- A bounded multiplier may be inserted. -/
theorem haar4_mult {a : Fin 4 → ℤ} (h01 : a 0 ≠ a 1) (h23 : a 2 ≠ a 3) {h : Fin 4 → Tor k → ℂ}
    (hh : ∀ j, Measurable (h j)) {R : Tor k × Tor k → ℂ} {C : ℝ} (hR : ∀ p, ‖R p‖ ≤ C) :
    ‖∫ p, R p * ∏ j, h j (p.1 + a j • p.2) ∂((hm k).prod (hm k))‖ₑ ≤ ENNReal.ofReal C * ∏ j, Nn (h j) := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hm' : Measurable fun p : Tor k × Tor k => ∏ j, ‖h j (p.1 + a j • p.2)‖ₑ :=
    Finset.measurable_fun_prod _ fun j _ => ((hh j).comp (arg_meas (a j))).enorm
  calc ∫⁻ p, ‖R p * ∏ j, h j (p.1 + a j • p.2)‖ₑ ∂((hm k).prod (hm k))
      ≤ ∫⁻ p, ENNReal.ofReal C * ∏ j, ‖h j (p.1 + a j • p.2)‖ₑ ∂((hm k).prod (hm k)) := by
        refine lintegral_mono fun p => ?_
        have h1 : ‖R p‖ₑ ≤ ENNReal.ofReal C := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hR p)
        have h2 : ‖∏ j, h j (p.1 + a j • p.2)‖ₑ = ∏ j, ‖h j (p.1 + a j • p.2)‖ₑ := by
          rw [Fin.prod_univ_four, Fin.prod_univ_four, enorm_mul, enorm_mul, enorm_mul]
        show ‖R p * ∏ j, h j (p.1 + a j • p.2)‖ₑ ≤ _
        rw [enorm_mul, h2]
        exact mul_le_mul' h1 le_rfl
    _ = ENNReal.ofReal C * ∫⁻ p, ∏ j, ‖h j (p.1 + a j • p.2)‖ₑ ∂((hm k).prod (hm k)) := lintegral_const_mul _ hm'
    _ ≤ _ := mul_le_mul' le_rfl (haar4 h01 h23 hh)

/-! ### Trigonometric polynomials -/

/-- The trigonometric polynomial `∑_{j ∈ s} c_j e(λ_j · u)`. -/
def tp {J : Type*} (s : Finset J) (c : J → ℂ) (lam : J → Fin k → ℤ) (u : Tor k) : ℂ := ∑ j ∈ s, c j * ch (lam j) u

/-- The total coefficient of the character `μ`. -/
def cof {J : Type*} (s : Finset J) (c : J → ℂ) (lam : J → Fin k → ℤ) (mu : Fin k → ℤ) : ℂ :=
  ∑ j ∈ s.filter fun j => lam j = mu, c j

variable {J : Type*} {s : Finset J} {c : J → ℂ} {lam : J → Fin k → ℤ}

theorem tp_cont (s : Finset J) (c : J → ℂ) (lam : J → Fin k → ℤ) : Continuous (tp s c lam) := by
  unfold tp
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (ch_cont _)

/-- Grouping by characters. -/
theorem tp_group {S : Finset (Fin k → ℤ)} (hS : ∀ j ∈ s, lam j ∈ S) (u : Tor k) :
    tp s c lam u = ∑ mu ∈ S, cof s c lam mu * ch mu u := by
  unfold tp cof
  rw [← sum_fiberwise_of_maps_to hS]
  refine sum_congr rfl fun mu _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [(mem_filter.1 hj).2]

theorem cont_int {f : Tor k → ℂ} (hf : Continuous f) : Integrable f (hm k) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf.norm).bddAbove
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun u => hC (Set.mem_range_self u))

/-- **Parseval** for finite sums of distinct characters. -/
theorem parseval_fin (S : Finset (Fin k → ℤ)) (e : (Fin k → ℤ) → ℂ) :
    ∫ u, ‖∑ mu ∈ S, e mu * ch mu u‖ ^ 2 ∂(hm k) = ∑ mu ∈ S, ‖e mu‖ ^ 2 := by
  have h1 : ∀ u : Tor k, (((‖∑ mu ∈ S, e mu * ch mu u‖ ^ 2 : ℝ)) : ℂ) =
      ∑ mu ∈ S, ∑ nu ∈ S, e mu * conj (e nu) * ch (mu + -nu) u := by
    intro u
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun mu _ => sum_congr rfl fun nu _ => ?_
    rw [map_mul, ch_add, ch_neg]
    ring
  have h2 : ((∫ u, ‖∑ mu ∈ S, e mu * ch mu u‖ ^ 2 ∂(hm k) : ℝ) : ℂ) = ((∑ mu ∈ S, ‖e mu‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, integral_congr_ae (Filter.Eventually.of_forall h1)]
    have hi : ∀ mu nu : Fin k → ℤ, Integrable (fun u => e mu * conj (e nu) * ch (mu + -nu) u) (hm k) := fun mu nu =>
      cont_int (continuous_const.mul (ch_cont _))
    rw [integral_finsetSum _ fun mu _ => integrable_finsetSum _ fun nu _ => hi mu nu, Complex.ofReal_sum]
    refine sum_congr rfl fun mu hmu => ?_
    rw [integral_finsetSum _ fun nu _ => hi mu nu]
    have h3 : ∀ nu ∈ S, ∫ u, e mu * conj (e nu) * ch (mu + -nu) u ∂(hm k) =
        if mu = nu then ((‖e mu‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro nu _
      rw [integral_const_mul, ch_int]
      by_cases h : mu = nu
      · have h0 : mu + -nu = 0 := by rw [h, add_neg_cancel]
        rw [if_pos h, if_pos h0, mul_one, ← h, Complex.mul_conj', Complex.ofReal_pow]
      · have h0 : ¬ mu + -nu = 0 := fun h0 => h (add_neg_eq_zero.1 h0)
        rw [if_neg h, if_neg h0, mul_zero]
    rw [sum_congr rfl h3, sum_ite_eq S mu, if_pos hmu]
  exact_mod_cast h2

/-- The `ℓ²` size of the coefficients on `H`. -/
def l2c (s : Finset J) (c : J → ℂ) (lam : J → Fin k → ℤ) : ℝ := Real.sqrt (∑ mu ∈ s.image lam, ‖cof s c lam mu‖ ^ 2)

theorem l2c_nonneg : 0 ≤ l2c s c lam := Real.sqrt_nonneg _

theorem l2c_sq : l2c s c lam ^ 2 = ∑ mu ∈ s.image lam, ‖cof s c lam mu‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- The norm of a continuous function through its square integral. -/
theorem Nn_of_int {f : Tor k → ℂ} (hf : Continuous f) {A : ℝ} (hA : 0 ≤ A) (h : ∫ u, ‖f u‖ ^ 2 ∂(hm k) = A ^ 2) :
    Nn f = ENNReal.ofReal A := by
  have h1 : ∫⁻ u, ‖f u‖ₑ ^ (2 : ℝ) ∂(hm k) = ENNReal.ofReal (A ^ 2) := by
    obtain ⟨C, hC⟩ := (isCompact_range hf.norm).bddAbove
    have hi : Integrable (fun u => ‖f u‖ ^ 2) (hm k) := by
      refine Integrable.of_bound (hf.norm.pow 2).measurable.aestronglyMeasurable (C ^ 2)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC (Set.mem_range_self u)) 2
    rw [← h, ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun u => sq_nonneg _)]
    refine lintegral_congr fun u => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  unfold Nn
  rw [h1, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg A) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hA]

theorem tp_norm : Nn (tp s c lam) = ENNReal.ofReal (l2c s c lam) := by
  refine Nn_of_int (tp_cont s c lam) l2c_nonneg ?_
  rw [l2c_sq, ← parseval_fin]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
    show ‖tp s c lam u‖ ^ 2 = _
    rw [tp_group (fun j hj => mem_image_of_mem lam hj) u])

/-! ### Coefficients of the product -/

section Product

variable {Jt : Fin 4 → Type*} {S : ∀ j, Finset (Jt j)} {cs : ∀ j, Jt j → ℂ} {ls : ∀ j, Jt j → Fin k → ℤ}
  {R : Tor k × Tor k → ℂ} {C : ℝ}

/-- **One coefficient, four core roles.** -/
theorem coef4 {a : Fin 4 → ℤ} (h01 : a 0 ≠ a 1) (h23 : a 2 ≠ a 3) (hC : 0 ≤ C) (hR : ∀ p, ‖R p‖ ≤ C)
    (n m : Fin k → ℤ) :
    ‖∫ p, (R p * ∏ j, tp (S j) (cs j) (ls j) (p.1 + a j • p.2)) * (ch n p.1 * ch m p.2) ∂((hm k).prod (hm k))‖ ≤
      C * ∏ j, l2c (S j) (cs j) (ls j) := by
  have h1 := haar4_mult h01 h23 (h := fun j => tp (S j) (cs j) (ls j)) (fun j => (tp_cont _ _ _).measurable)
    (R := fun p => R p * (ch n p.1 * ch m p.2)) (C := C) fun p => by
      show ‖R p * (ch n p.1 * ch m p.2)‖ ≤ C
      rw [norm_mul, norm_mul, ch_norm, ch_norm, one_mul, mul_one]
      exact hR p
  have h2 : ∏ j, Nn (tp (S j) (cs j) (ls j)) = ENNReal.ofReal (∏ j, l2c (S j) (cs j) (ls j)) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ => l2c_nonneg]
    exact prod_congr rfl fun j _ => tp_norm
  have h3 : ∫ p, (R p * ∏ j, tp (S j) (cs j) (ls j) (p.1 + a j • p.2)) * (ch n p.1 * ch m p.2) ∂((hm k).prod (hm k)) =
      ∫ p, R p * (ch n p.1 * ch m p.2) * ∏ j, tp (S j) (cs j) (ls j) (p.1 + a j • p.2) ∂((hm k).prod (hm k)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p => by
      show (R p * ∏ j, tp (S j) (cs j) (ls j) (p.1 + a j • p.2)) * (ch n p.1 * ch m p.2) =
        R p * (ch n p.1 * ch m p.2) * ∏ j, tp (S j) (cs j) (ls j) (p.1 + a j • p.2)
      ring)
  rw [h3]
  have h4 := h1
  rw [h2, ← ENNReal.ofReal_mul hC, ← ofReal_norm] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (prod_nonneg fun j _ => l2c_nonneg))).1 h4

/-- **The horizontal coefficients, three core roles.**  Let the side role be `l`, so that `a_l = 0`.  If `F` is the product
of the multiplier and the three core polynomials and `E μ = ∫∫ F ch(-μ)(u) ch(m)(v)`, then for every finite set of characters
the `ℓ²` norm of `E` is at most `C ∏_{j ≠ l} ‖g_j‖₂`. -/
theorem coef3 {a : Fin 4 → ℤ} (ha : Function.Injective a) {l : Fin 4} (hal : a l = 0) (hC : 0 ≤ C)
    (hRc : Continuous R) (hR : ∀ p, ‖R p‖ ≤ C) (m : Fin k → ℤ) (Λ : Finset (Fin k → ℤ)) :
    Real.sqrt (∑ mu ∈ Λ, ‖∫ p, (R p * ∏ j ∈ univ.erase l, tp (S j) (cs j) (ls j) (p.1 + a j • p.2)) *
      (ch (-mu) p.1 * ch m p.2) ∂((hm k).prod (hm k))‖ ^ 2) ≤ C * ∏ j ∈ univ.erase l, l2c (S j) (cs j) (ls j) := by
  obtain ⟨F, hF⟩ : ∃ F : Tor k × Tor k → ℂ, ∀ p, F p = R p * ∏ j ∈ univ.erase l, tp (S j) (cs j) (ls j) (p.1 + a j • p.2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : (Fin k → ℤ) → ℂ, ∀ mu, E mu = ∫ p, F p * (ch (-mu) p.1 * ch m p.2) ∂((hm k).prod (hm k)) :=
    ⟨_, fun _ => rfl⟩
  have hE' : ∀ mu, ∫ p, (R p * ∏ j ∈ univ.erase l, tp (S j) (cs j) (ls j) (p.1 + a j • p.2)) *
      (ch (-mu) p.1 * ch m p.2) ∂((hm k).prod (hm k)) = E mu := fun mu => by
    rw [hE]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
      show _ = F p * (ch (-mu) p.1 * ch m p.2)
      rw [hF])
  have hE2 : ∑ mu ∈ Λ, ‖∫ p, (R p * ∏ j ∈ univ.erase l, tp (S j) (cs j) (ls j) (p.1 + a j • p.2)) *
      (ch (-mu) p.1 * ch m p.2) ∂((hm k).prod (hm k))‖ ^ 2 = ∑ mu ∈ Λ, ‖E mu‖ ^ 2 :=
    sum_congr rfl fun mu _ => by rw [hE' mu]
  rw [hE2]
  -- the dual function
  obtain ⟨A, hA⟩ : ∃ A, A = Real.sqrt (∑ mu ∈ Λ, ‖E mu‖ ^ 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact Real.sqrt_nonneg _
  have hAsq : A ^ 2 = ∑ mu ∈ Λ, ‖E mu‖ ^ 2 := by
    rw [hA]
    exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨W, hW⟩ : ∃ W : Tor k → ℂ, ∀ u, W u = ∑ mu ∈ Λ, conj (E mu) * ch (-mu) u := ⟨_, fun _ => rfl⟩
  have hWc : Continuous W := by
    rw [show W = fun u => ∑ mu ∈ Λ, conj (E mu) * ch (-mu) u from funext hW]
    exact continuous_finsetSum _ fun mu _ => continuous_const.mul (ch_cont _)
  have hWn : Nn W = ENNReal.ofReal A := by
    refine Nn_of_int hWc hA0 ?_
    have h1 : ∀ u, W u = ∑ nu ∈ Λ.image (fun mu => -mu), conj (E (-nu)) * ch nu u := by
      intro u
      rw [hW, sum_image fun x _ y _ hxy => neg_injective hxy]
      exact sum_congr rfl fun mu _ => by rw [neg_neg]
    have h1' : ∀ u, ‖W u‖ ^ 2 = ‖∑ nu ∈ Λ.image (fun mu => -mu), conj (E (-nu)) * ch nu u‖ ^ 2 := fun u => by rw [h1]
    rw [integral_congr_ae (Filter.Eventually.of_forall h1'), parseval_fin, hAsq,
      sum_image fun x _ y _ hxy => neg_injective hxy]
    exact sum_congr rfl fun mu _ => by rw [neg_neg, RCLike.norm_conj]
  -- pairing with the dual function gives the sum of squares
  have hFc : Continuous F := by
    rw [show F = fun p => R p * ∏ j ∈ univ.erase l, tp (S j) (cs j) (ls j) (p.1 + a j • p.2) from funext hF]
    refine hRc.mul (continuous_finsetProd _ fun j _ => (tp_cont _ _ _).comp ?_)
    exact continuous_fst.add ((continuous_zsmul (a j)).comp continuous_snd)
  have hint : ∀ mu : Fin k → ℤ, Integrable (fun p => conj (E mu) * (F p * (ch (-mu) p.1 * ch m p.2)))
      ((hm k).prod (hm k)) := by
    intro mu
    have hc : Continuous fun p : Tor k × Tor k => conj (E mu) * (F p * (ch (-mu) p.1 * ch m p.2)) :=
      continuous_const.mul (hFc.mul (((ch_cont _).comp continuous_fst).mul ((ch_cont _).comp continuous_snd)))
    obtain ⟨B, hB⟩ := (isCompact_range hc.norm).bddAbove
    exact Integrable.of_bound hc.measurable.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun u => hB (Set.mem_range_self u))
  have h2 : ∫ p, R p * ch m p.2 * (W p.1 * ∏ j ∈ univ.erase l, tp (S j) (cs j) (ls j) (p.1 + a j • p.2))
      ∂((hm k).prod (hm k)) = ((A ^ 2 : ℝ) : ℂ) := by
    have e1 : ∀ p : Tor k × Tor k, R p * ch m p.2 *
        (W p.1 * ∏ j ∈ univ.erase l, tp (S j) (cs j) (ls j) (p.1 + a j • p.2)) =
          ∑ mu ∈ Λ, conj (E mu) * (F p * (ch (-mu) p.1 * ch m p.2)) := by
      intro p
      rw [hW, hF, sum_mul, mul_sum]
      exact sum_congr rfl fun mu _ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e1), integral_finsetSum _ fun mu _ => hint mu, hAsq,
      Complex.ofReal_sum]
    refine sum_congr rfl fun mu _ => ?_
    rw [integral_const_mul, ← hE, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  -- the four-factor estimate, with the dual function in the side role
  obtain ⟨g, hg⟩ : ∃ g : Fin 4 → Tor k → ℂ, ∀ j, g j = if j = l then W else tp (S j) (cs j) (ls j) := ⟨_, fun _ => rfl⟩
  have hgl : g l = W := by rw [hg, if_pos rfl]
  have hgj : ∀ j ∈ univ.erase l, g j = tp (S j) (cs j) (ls j) := fun j hj => by rw [hg, if_neg (ne_of_mem_erase hj)]
  have hgm : ∀ j, Measurable (g j) := by
    intro j
    by_cases hj : j = l
    · rw [hj, hgl]
      exact hWc.measurable
    · rw [hgj j (mem_erase.2 ⟨hj, mem_univ j⟩)]
      exact (tp_cont _ _ _).measurable
  have h3 := haar4_mult (h := g) (ha.ne (by decide)) (ha.ne (by decide)) hgm (R := fun p => R p * ch m p.2) (C := C)
    fun p => by
      show ‖R p * ch m p.2‖ ≤ C
      rw [norm_mul, ch_norm, mul_one]
      exact hR p
  have h4 : ∀ p : Tor k × Tor k, ∏ j, g j (p.1 + a j • p.2) =
      W p.1 * ∏ j ∈ univ.erase l, tp (S j) (cs j) (ls j) (p.1 + a j • p.2) := by
    intro p
    rw [← mul_prod_erase univ _ (mem_univ l), hgl, hal, zero_smul, add_zero]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [hgj j hj])
  have h5 : ∏ j, Nn (g j) = ENNReal.ofReal (A * ∏ j ∈ univ.erase l, l2c (S j) (cs j) (ls j)) := by
    rw [← mul_prod_erase univ _ (mem_univ l), hgl, hWn, ENNReal.ofReal_mul hA0,
      ENNReal.ofReal_prod_of_nonneg fun j _ => l2c_nonneg]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [hgj j hj, tp_norm])
  have hP0 : 0 ≤ ∏ j ∈ univ.erase l, l2c (S j) (cs j) (ls j) := prod_nonneg fun j _ => l2c_nonneg
  have h6 : ∫ p, R p * ch m p.2 * ∏ j, g j (p.1 + a j • p.2) ∂((hm k).prod (hm k)) = ((A ^ 2 : ℝ) : ℂ) := by
    rw [← h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
      show R p * ch m p.2 * ∏ j, g j (p.1 + a j • p.2) = _
      rw [h4])
  have h7 : ‖((A ^ 2 : ℝ) : ℂ)‖ₑ ≤ ENNReal.ofReal C * ∏ j, Nn (g j) := by
    rw [← h6]
    exact h3
  rw [h5, ← ENNReal.ofReal_mul hC, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg A),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (mul_nonneg hA0 hP0))] at h7
  rw [← hA]
  rcases hA0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hC hP0
  · refine le_of_mul_le_mul_left ?_ h0
    calc A * A = A ^ 2 := (sq A).symm
      _ ≤ C * (A * ∏ j ∈ univ.erase l, l2c (S j) (cs j) (ls j)) := h7
      _ = A * (C * ∏ j ∈ univ.erase l, l2c (S j) (cs j) (ls j)) := by ring

end Product

end

end TrilinearHilbert.Manuscript.Freq

/-!
# The finite expansions of Section 9.2 (pp. 79-80)

The four selected arguments have the form `e(γ_j (y_j - x_*)) g_j(ξ (y_j - x_*))` with finite trigonometric polynomials
`g_j`, and the progression multiplier is a finite trigonometric polynomial `R(u, v)`.

* `structure Pol` — coefficients and integer frequencies of `R` and of the `g_j`;
* `Pol.dd`, `Pol.NN`, `Pol.MM` — coefficient and frequency pair of a term of the expanded product, on the progression with
  slopes `s_j = j - l'`;
* `torus_expand` — the product on `H²`; `line_expand` — the same product on the line;
* `coset_sum` — the sum of the coefficients in one pair of cosets is a Fourier coefficient on `H²`;
* **`coset4`**, **`coset3`** — the bounds by `C ∏ ‖g_j‖_{L²(H)}` for four core roles, and in `ℓ²` for three;
* `structure Gap` — the tiny/huge alternative (23) for the integer shifts.
-/

namespace TrilinearHilbert.Manuscript.Freq

open MeasureTheory Finset
open Chart
open scoped Classical ComplexConjugate

noncomputable section

/-! ### Shifts -/

variable {d k : ℕ}

theorem sh_add (n m : Fin d → ℤ) (ξ : Fin d → ℝ) : progressionShift (n + m) ξ = progressionShift n ξ + progressionShift m ξ := by
  unfold progressionShift
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Int.cast_add]
  ring

theorem sh_smul (a : ℤ) (n : Fin d → ℤ) (ξ : Fin d → ℝ) : progressionShift (a • n) ξ = (a : ℝ) * progressionShift n ξ := by
  unfold progressionShift
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  ring

theorem sh_neg (n : Fin d → ℤ) (ξ : Fin d → ℝ) : progressionShift (-n) ξ = -progressionShift n ξ := by
  have h := sh_smul (-1) n ξ
  rw [neg_one_smul, Int.cast_neg, Int.cast_one, neg_one_mul] at h
  exact h

theorem sh_sub (n m : Fin d → ℤ) (ξ : Fin d → ℝ) : progressionShift (n - m) ξ = progressionShift n ξ - progressionShift m ξ := by
  rw [sub_eq_add_neg, sh_add, sh_neg, sub_eq_add_neg]

theorem sh_sum {J : Type*} (s : Finset J) (n : J → Fin d → ℤ) (ξ : Fin d → ℝ) :
    progressionShift (∑ j ∈ s, n j) ξ = ∑ j ∈ s, progressionShift (n j) ξ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    unfold progressionShift
    exact sum_eq_zero fun i _ => by rw [Pi.zero_apply, Int.cast_zero, zero_mul]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, sh_add, ih]

theorem bd_sub {n m : Fin d → ℤ} {A B : ℝ} (hn : progressionShiftBound n A) (hm : progressionShiftBound m B) :
    progressionShiftBound (n - m) (A + B) := by
  intro i
  rw [Pi.sub_apply, Int.cast_sub, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add (hn i) (hm i)

/-- **The tiny/huge alternative** (23) for the pure shifts, at a scale of length `r`: the kernel of `π` consists of the
tiny frequencies. -/
structure Gap (π : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (ξ : Fin d → ℝ) (r B ε U : ℝ) : Prop where
  tiny : ∀ n, progressionShiftBound n B → π n = 0 → r * |progressionShift n ξ| ≤ ε
  huge : ∀ n, progressionShiftBound n B → π n ≠ 0 → U < r * |progressionShift n ξ|

/-! ### Characters of sums -/

theorem ch_sum {J : Type*} (s : Finset J) (lam : J → Fin k → ℤ) (u : Tor k) :
    ch (∑ j ∈ s, lam j) u = ∏ j ∈ s, ch (lam j) u := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty, ch_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ch_add, ih]

/-! ### The product -/

/-- **The data of the four trigonometric polynomials and of the multiplier.** -/
structure Pol (d : ℕ) (Jt : Fin 4 → Type) (K : Type) where
  S : ∀ j, Finset (Jt j)
  c : ∀ j, Jt j → ℂ
  n : ∀ j, Jt j → Fin d → ℤ
  RS : Finset K
  b : K → ℂ
  nr : K → Fin d → ℤ
  mr : K → Fin d → ℤ

variable {Jt : Fin 4 → Type} {K : Type} (P : Pol d Jt K)

/-- The terms of the product. -/
def Pol.ix : Finset (K × ∀ j, Jt j) := P.RS ×ˢ Fintype.piFinset P.S

/-- The coefficient of a term. -/
def Pol.dd (a : K × ∀ j, Jt j) : ℂ := P.b a.1 * ∏ j, P.c j (a.2 j)

/-- The first frequency of a term. -/
def Pol.NN (a : K × ∀ j, Jt j) : Fin d → ℤ := P.nr a.1 + ∑ j, P.n j (a.2 j)

/-- The second frequency of a term, for the slopes `s`. -/
def Pol.MM (s : Fin 4 → ℤ) (a : K × ∀ j, Jt j) : Fin d → ℤ := P.mr a.1 + ∑ j, s j • P.n j (a.2 j)

/-- The multiplier on `H²`. -/
def Pol.RH (π : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (p : Tor k × Tor k) : ℂ :=
  ∑ ρ ∈ P.RS, P.b ρ * (ch (π (P.nr ρ)) p.1 * ch (π (P.mr ρ)) p.2)

/-- The multiplier on the line. -/
def Pol.RL (ξ : Fin d → ℝ) (z t : ℝ) : ℂ :=
  ∑ ρ ∈ P.RS, P.b ρ * (ep (progressionShift (P.nr ρ) ξ * z) * ep (progressionShift (P.mr ρ) ξ * t))

/-- A polynomial on the line. -/
def Pol.gl (ξ : Fin d → ℝ) (j : Fin 4) (z : ℝ) : ℂ := ∑ i ∈ P.S j, P.c j i * ep (progressionShift (P.n j i) ξ * z)

/-- The total absolute coefficient. -/
def Pol.mass : ℝ := (∑ ρ ∈ P.RS, ‖P.b ρ‖) * ∏ j, ∑ i ∈ P.S j, ‖P.c j i‖

theorem dd_mass : ∑ a ∈ P.ix, ‖P.dd a‖ = P.mass := by
  unfold Pol.ix Pol.mass
  rw [sum_product, sum_mul]
  refine sum_congr rfl fun ρ _ => ?_
  rw [prod_univ_sum, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  unfold Pol.dd
  rw [norm_mul, norm_prod]

theorem mass_nonneg : 0 ≤ P.mass := by
  rw [← dd_mass]
  exact sum_nonneg fun _ _ => norm_nonneg _

variable {P}

/-- **The product on `H²`.** -/
theorem torus_expand (π : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (s : Fin 4 → ℤ) (p : Tor k × Tor k) :
    P.RH π p * ∏ j, tp (P.S j) (P.c j) (fun i => π (P.n j i)) (p.1 + s j • p.2) =
      ∑ a ∈ P.ix, P.dd a * (ch (π (P.NN a)) p.1 * ch (π (P.MM s a)) p.2) := by
  unfold Pol.RH tp Pol.ix
  rw [prod_univ_sum, sum_mul, sum_product]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have h1 : ∀ j, P.c j (f j) * ch (π (P.n j (f j))) (p.1 + s j • p.2) =
      P.c j (f j) * (ch (π (P.n j (f j))) p.1 * ch (π (s j • P.n j (f j))) p.2) := fun j => by
    rw [ch_pt_add, ch_pt_smul, map_smul]
  have h2 : ch (π (P.NN (ρ, f))) p.1 = ch (π (P.nr ρ)) p.1 * ∏ j, ch (π (P.n j (f j))) p.1 := by
    unfold Pol.NN
    rw [map_add, map_sum, ch_add, ch_sum]
  have h3 : ch (π (P.MM s (ρ, f))) p.2 = ch (π (P.mr ρ)) p.2 * ∏ j, ch (π (s j • P.n j (f j))) p.2 := by
    unfold Pol.MM
    rw [map_add, map_sum, ch_add, ch_sum]
  rw [prod_congr rfl fun j _ => h1 j, prod_mul_distrib, prod_mul_distrib, h2, h3]
  unfold Pol.dd
  ring

/-- **The product on the line.** -/
theorem line_expand (ξ : Fin d → ℝ) (s : Fin 4 → ℤ) (z t : ℝ) :
    P.RL ξ z t * ∏ j, P.gl ξ j (z + (s j : ℝ) * t) =
      ∑ a ∈ P.ix, P.dd a * (ep (progressionShift (P.NN a) ξ * z) * ep (progressionShift (P.MM s a) ξ * t)) := by
  unfold Pol.RL Pol.gl Pol.ix
  rw [prod_univ_sum, sum_mul, sum_product]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have h1 : ∀ j, P.c j (f j) * ep (progressionShift (P.n j (f j)) ξ * (z + (s j : ℝ) * t)) =
      P.c j (f j) * (ep (progressionShift (P.n j (f j)) ξ * z) * ep (progressionShift (s j • P.n j (f j)) ξ * t)) := fun j => by
    rw [sh_smul, ← ep_add]
    congr 2
    ring
  have h2 : ep (progressionShift (P.NN (ρ, f)) ξ * z) =
      ep (progressionShift (P.nr ρ) ξ * z) * ∏ j, ep (progressionShift (P.n j (f j)) ξ * z) := by
    unfold Pol.NN
    rw [sh_add, sh_sum, add_mul, ep_add, sum_mul, ep_sum]
  have h3 : ep (progressionShift (P.MM s (ρ, f)) ξ * t) =
      ep (progressionShift (P.mr ρ) ξ * t) * ∏ j, ep (progressionShift (s j • P.n j (f j)) ξ * t) := by
    unfold Pol.MM
    rw [sh_add, sh_sum, add_mul, ep_add, sum_mul, ep_sum]
  rw [prod_congr rfl fun j _ => h1 j, prod_mul_distrib, prod_mul_distrib, h2, h3]
  unfold Pol.dd
  ring

/-! ### Coefficients in one coset pair -/

theorem pair_ch (lam mu : Fin k → ℤ) :
    ∫ p : Tor k × Tor k, ch lam p.1 * ch mu p.2 ∂((hm k).prod (hm k)) = if lam = 0 ∧ mu = 0 then 1 else 0 := by
  rw [integral_prod_mul (ch lam) (ch mu), ch_int, ch_int]
  by_cases h1 : lam = 0
  · by_cases h2 : mu = 0
    · have h3 : lam = 0 ∧ mu = 0 := ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3, one_mul]
    · have h3 : ¬ (lam = 0 ∧ mu = 0) := fun h => h2 h.2
      rw [if_neg h2, if_neg h3, mul_zero]
  · have h3 : ¬ (lam = 0 ∧ mu = 0) := fun h => h1 h.1
    rw [if_neg h1, if_neg h3, zero_mul]

theorem ch2_int (lam mu : Fin k → ℤ) (c : ℂ) :
    Integrable (fun p : Tor k × Tor k => c * (ch lam p.1 * ch mu p.2)) ((hm k).prod (hm k)) := by
  have hc : Continuous fun p : Tor k × Tor k => c * (ch lam p.1 * ch mu p.2) :=
    continuous_const.mul (((ch_cont _).comp continuous_fst).mul ((ch_cont _).comp continuous_snd))
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable ‖c‖ (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_mul, ch_norm, ch_norm, mul_one, mul_one]

/-- **The sum of the coefficients in one pair of cosets.** -/
theorem coset_sum (π : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (s : Fin 4 → ℤ) (n₀ m₀ : Fin k → ℤ) :
    ∑ a ∈ P.ix.filter (fun a => π (P.NN a) = n₀ ∧ π (P.MM s a) = m₀), P.dd a =
      ∫ p, (P.RH π p * ∏ j, tp (P.S j) (P.c j) (fun i => π (P.n j i)) (p.1 + s j • p.2)) *
        (ch (-n₀) p.1 * ch (-m₀) p.2) ∂((hm k).prod (hm k)) := by
  have h1 : ∀ p : Tor k × Tor k,
      (P.RH π p * ∏ j, tp (P.S j) (P.c j) (fun i => π (P.n j i)) (p.1 + s j • p.2)) * (ch (-n₀) p.1 * ch (-m₀) p.2) =
        ∑ a ∈ P.ix, P.dd a * (ch (π (P.NN a) + -n₀) p.1 * ch (π (P.MM s a) + -m₀) p.2) := by
    intro p
    rw [torus_expand, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [ch_add, ch_add]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_finsetSum _ fun a _ => ch2_int _ _ _, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, pair_ch]
  by_cases h : π (P.NN a) = n₀ ∧ π (P.MM s a) = m₀
  · have h' : π (P.NN a) + -n₀ = 0 ∧ π (P.MM s a) + -m₀ = 0 :=
      ⟨by rw [h.1, add_neg_cancel], by rw [h.2, add_neg_cancel]⟩
    rw [if_pos h, if_pos h', mul_one]
  · have h' : ¬ (π (P.NN a) + -n₀ = 0 ∧ π (P.MM s a) + -m₀ = 0) := fun h2 =>
      h ⟨add_neg_eq_zero.1 h2.1, add_neg_eq_zero.1 h2.2⟩
    rw [if_neg h, if_neg h', mul_zero]

/-- The torus amplitude of a role, the number `a'_j` of (30). -/
def Pol.amp (P : Pol d Jt K) (π : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (j : Fin 4) : ℝ :=
  l2c (P.S j) (P.c j) fun i => π (P.n j i)

/-- **Four core roles**: the retained coset pair. -/
theorem coset4 (π : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) {s : Fin 4 → ℤ} (hs : Function.Injective s) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ p, ‖P.RH π p‖ ≤ C) (n₀ m₀ : Fin k → ℤ) :
    ‖∑ a ∈ P.ix.filter (fun a => π (P.NN a) = n₀ ∧ π (P.MM s a) = m₀), P.dd a‖ ≤ C * ∏ j, P.amp π j := by
  rw [coset_sum]
  exact coef4 (hs.ne (by decide)) (hs.ne (by decide)) hC hR (-n₀) (-m₀)

theorem rh_cont (π : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) : Continuous (P.RH π) := by
  unfold Pol.RH
  exact continuous_finsetSum _ fun ρ _ =>
    continuous_const.mul (((ch_cont _).comp continuous_fst).mul ((ch_cont _).comp continuous_snd))

/-- **Three core roles**: the horizontal coefficients in the retained coset of the second variable, in `ℓ²`.  In the side
role `l`, where `s l = 0`, the polynomial is the constant one. -/
theorem coset3 (π : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) {s : Fin 4 → ℤ} (hs : Function.Injective s) {l : Fin 4}
    (hl : s l = 0) (hside : ∀ u, tp (P.S l) (P.c l) (fun i => π (P.n l i)) u = 1) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ p, ‖P.RH π p‖ ≤ C) (m₀ : Fin k → ℤ) (Λ : Finset (Fin k → ℤ)) :
    Real.sqrt (∑ mu ∈ Λ, ‖∑ a ∈ P.ix.filter (fun a => π (P.NN a) = mu ∧ π (P.MM s a) = m₀), P.dd a‖ ^ 2) ≤
      C * ∏ j ∈ univ.erase l, P.amp π j := by
  have h1 : ∀ mu ∈ Λ, ‖∑ a ∈ P.ix.filter (fun a => π (P.NN a) = mu ∧ π (P.MM s a) = m₀), P.dd a‖ ^ 2 =
      ‖∫ p, (P.RH π p * ∏ j ∈ univ.erase l, tp (P.S j) (P.c j) (fun i => π (P.n j i)) (p.1 + s j • p.2)) *
        (ch (-mu) p.1 * ch (-m₀) p.2) ∂((hm k).prod (hm k))‖ ^ 2 := by
    intro mu _
    rw [coset_sum]
    have h2 : ∀ p : Tor k × Tor k,
        (P.RH π p * ∏ j, tp (P.S j) (P.c j) (fun i => π (P.n j i)) (p.1 + s j • p.2)) *
          (ch (-mu) p.1 * ch (-m₀) p.2) =
        (P.RH π p * ∏ j ∈ univ.erase l, tp (P.S j) (P.c j) (fun i => π (P.n j i)) (p.1 + s j • p.2)) *
          (ch (-mu) p.1 * ch (-m₀) p.2) := by
      intro p
      rw [← mul_prod_erase univ (fun j => tp (P.S j) (P.c j) (fun i => π (P.n j i)) (p.1 + s j • p.2)) (mem_univ l),
        hside, one_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall h2)]
  rw [sum_congr rfl h1]
  exact coef3 hs hl hC (rh_cont π) hR (-m₀) Λ

end

end TrilinearHilbert.Manuscript.Freq

/-!
# The Fourier transform of an admissible kernel (pp. 79-80)

In normalized coordinates the kernel is `W(h, t) = w(a + r h, r t)`, supported in `|h|, |t| ≤ 1`.

* `one_dim` — `(2π|q|)^n |∫ f(x) e(qx) dx| ≤ 2 sup |f^{(n)}|`;
* `FW W q τ = ∫∫ W(h, t) e(q h + τ t)`, `fw_swap`;
* `fw_zero` — the four vanishing marginals: the transform vanishes on the lines `τ = j q`;
* **`fw_bound`** — `|Ŵ(q, τ)| ≤ C_L D min(1, |τ - j q|) max(1, |q|, |τ|)^{-L}`, the bound `C_L μ ν^{-L}`;
* `fw_lip` — the Lipschitz bound used to move the frequencies of a coset to the reference;
* `ker_of_admissible` — the admissible kernels of the project give such a `W`.
-/

namespace TrilinearHilbert.Manuscript.Freq

open MeasureTheory Finset
open Chart
open Weyl (ep_continuous ep_lipschitz)
open scoped Real FourierTransform

noncomputable section

/-! ### One dimension -/

theorem iter_out {f : ℝ → ℂ} (hs : ∀ x, 1 < |x| → f x = 0) : ∀ (n : ℕ) (x : ℝ), 1 < |x| → iteratedDeriv n f x = 0
  | 0, x, hx => by
    rw [iteratedDeriv_zero]
    exact hs x hx
  | n + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv n f =ᶠ[nhds x] fun _ => (0 : ℂ) := by
      have hO : IsOpen {y : ℝ | 1 < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hO.mem_nhds hx] with y hy
      exact iter_out hs n y hy
    rw [h1.deriv_eq, deriv_const]

theorem cpt_int {g : ℝ → ℂ} (hc : Continuous g) (hs : ∀ x, 1 < |x| → g x = 0) : Integrable g := by
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => ?_)
  refine hs x (not_le.1 fun h => hx ?_)
  exact abs_le.1 h

/-- A function supported in `[-1, 1]` and bounded by `C` has integral at most `2C`. -/
theorem cpt_bd {g : ℝ → ℂ} (hs : ∀ x, 1 < |x| → g x = 0) {C : ℝ} (hC : ∀ x, |x| ≤ 1 → ‖g x‖ ≤ C) : ‖∫ x, g x‖ ≤ 2 * C := by
  have h1 : ∫ x in Set.Icc (-1 : ℝ) 1, g x = ∫ x, g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hs x (not_le.1 fun h => hx (abs_le.1 h))
  rw [← h1]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (s := Set.Icc (-1 : ℝ) 1)
    (isCompact_Icc.measure_lt_top) fun x hx => hC x (abs_le.2 hx)
  have h3 : (volume : Measure ℝ).real (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [h3] at h2
  linarith

theorem ft_ep (f : ℝ → ℂ) (q : ℝ) : 𝓕 f (-q) = ∫ x, f x * ep (q * x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e : -2 * π * x * -q = 2 * π * (q * x) := by ring
  show Complex.exp (((-2 * π * x * -q : ℝ) : ℂ) * Complex.I) • f x = f x * ep (q * x)
  rw [e, smul_eq_mul, mul_comm]
  rfl

/-- **Integration by parts `n` times.** -/
theorem one_dim {f : ℝ → ℂ} (hf : ∀ n : ℕ, ContDiff ℝ n f) (hs : ∀ x, 1 < |x| → f x = 0) {n : ℕ} {D : ℝ}
    (hD : ∀ x, ‖iteratedDeriv n f x‖ ≤ D) (q : ℝ) : (2 * π * |q|) ^ n * ‖∫ x, f x * ep (q * x)‖ ≤ 2 * D := by
  have hi : ∀ m : ℕ, Integrable (iteratedDeriv m f) := fun m =>
    cpt_int ((hf m).continuous_iteratedDeriv m le_rfl) fun x hx => iter_out hs m x hx
  have h1 := congrFun (Real.fourier_iteratedDeriv (f := f) (N := (n : ℕ∞)) (n := n) (by exact_mod_cast hf n)
    (fun m _ => hi m) le_rfl) (-q)
  have h2 : ‖𝓕 (iteratedDeriv n f) (-q)‖ ≤ 2 * D := by
    rw [ft_ep]
    refine cpt_bd (fun x hx => ?_) fun x _ => ?_
    · rw [iter_out hs n x hx, zero_mul]
    · rw [norm_mul, ep_norm, mul_one]
      exact hD x
  rw [h1] at h2
  have h3 : ‖(2 * (π : ℂ) * Complex.I * ((-q : ℝ) : ℂ)) ^ n • 𝓕 f (-q)‖ = (2 * π * |q|) ^ n * ‖∫ x, f x * ep (q * x)‖ := by
    have e : 2 * (π : ℂ) * Complex.I * ((-q : ℝ) : ℂ) = ((2 * π * -q : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_smul, norm_pow, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos Real.two_pi_pos, ft_ep]
  rw [← h3]
  exact h2

/-! ### Two dimensions -/

/-- **The class of normalized kernels.** -/
structure Ker (L : ℕ) (D : ℝ) (W : ℝ → ℝ → ℂ) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n fun p : ℝ × ℝ => W p.1 p.2
  supph : ∀ h t, 1 < |h| → W h t = 0
  suppt : ∀ h t, 1 < |t| → W h t = 0
  dh : ∀ n ≤ L, ∀ h t, ‖iteratedDeriv n (fun x => W x t) h‖ ≤ D
  dt : ∀ n ≤ L, ∀ h t, ‖iteratedDeriv n (fun x => W h x) t‖ ≤ D
  zero : ∀ (j : Fin 4) (u : ℝ), ∫ t, W (u - (j.val : ℝ) * t) t = 0

/-- The conditions without the marginals, which are symmetric in the two variables. -/
structure Ker' (L : ℕ) (D : ℝ) (W : ℝ → ℝ → ℂ) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n fun p : ℝ × ℝ => W p.1 p.2
  supph : ∀ h t, 1 < |h| → W h t = 0
  suppt : ∀ h t, 1 < |t| → W h t = 0
  dh : ∀ n ≤ L, ∀ h t, ‖iteratedDeriv n (fun x => W x t) h‖ ≤ D
  dt : ∀ n ≤ L, ∀ h t, ‖iteratedDeriv n (fun x => W h x) t‖ ≤ D

variable {L : ℕ} {D : ℝ} {W : ℝ → ℝ → ℂ}

theorem Ker.weak (H : Ker L D W) : Ker' L D W := ⟨H.smooth, H.supph, H.suppt, H.dh, H.dt⟩

theorem Ker'.swap (H : Ker' L D W) : Ker' L D fun t h => W h t where
  smooth := fun n => (H.smooth n).comp (contDiff_snd.prodMk contDiff_fst)
  supph := fun h t hh => H.suppt t h hh
  suppt := fun h t hh => H.supph t h hh
  dh := fun n hn h t => H.dt n hn t h
  dt := fun n hn h t => H.dh n hn t h

theorem Ker'.cont (H : Ker' L D W) : Continuous fun p : ℝ × ℝ => W p.1 p.2 := (H.smooth 0).continuous

theorem Ker'.slice (H : Ker' L D W) (t : ℝ) (n : ℕ) : ContDiff ℝ n fun x => W x t :=
  (H.smooth n).comp (contDiff_id.prodMk contDiff_const)

theorem Ker'.D0 (H : Ker' L D W) : 0 ≤ D := (norm_nonneg _).trans (H.dh 0 (Nat.zero_le L) 0 0)

/-- The transform `∫∫ W(h, t) e(q h + τ t)`. -/
def FW (W : ℝ → ℝ → ℂ) (q τ : ℝ) : ℂ := ∫ t, (∫ h, W h t * ep (q * h)) * ep (τ * t)

/-- The inner transform against a bounded function of `t`. -/
theorem two_dim (H : Ker' L D W) {n : ℕ} (hn : n ≤ L) (q : ℝ) {m : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ t, |t| ≤ 1 → ‖m t‖ ≤ B) : (2 * π * |q|) ^ n * ‖∫ t, (∫ h, W h t * ep (q * h)) * m t‖ ≤ 4 * D * B := by
  obtain ⟨X, hX⟩ : ∃ X, X = (2 * π * |q|) ^ n := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact pow_nonneg (mul_nonneg Real.two_pi_pos.le (abs_nonneg q)) n
  rw [← hX]
  have h1 : X * ‖∫ t, (∫ h, W h t * ep (q * h)) * m t‖ = ‖∫ t, (X : ℂ) * ((∫ h, W h t * ep (q * h)) * m t)‖ := by
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0]
  rw [h1]
  have h2 := cpt_bd (g := fun t => (X : ℂ) * ((∫ h, W h t * ep (q * h)) * m t)) (C := 2 * D * B)
    (fun t ht => by
      have e : ∀ h, W h t * ep (q * h) = 0 := fun h => by rw [H.suppt h t ht, zero_mul]
      show (X : ℂ) * ((∫ h, W h t * ep (q * h)) * m t) = 0
      rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_zero, zero_mul, mul_zero])
    (fun t ht => by
      show ‖(X : ℂ) * ((∫ h, W h t * ep (q * h)) * m t)‖ ≤ 2 * D * B
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0, ← mul_assoc]
      have h3 := one_dim (H.slice t) (fun x hx => H.supph x t hx) (fun x => H.dh n hn x t) q
      rw [← hX] at h3
      exact mul_le_mul h3 (hm t ht) (norm_nonneg _) (mul_nonneg zero_le_two H.D0))
  linarith

theorem prod_int (H : Ker' L D W) {m : ℝ × ℝ → ℂ} (hm : Continuous m) :
    Integrable (fun p : ℝ × ℝ => W p.2 p.1 * m p) ((volume : Measure ℝ).prod volume) := by
  have hc : Continuous fun p : ℝ × ℝ => W p.2 p.1 * m p := (H.cont.comp (continuous_snd.prodMk continuous_fst)).mul hm
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) fun p hp => ?_)
  show W p.2 p.1 * m p = 0
  by_cases h1 : 1 < |p.1|
  · rw [H.suppt _ _ h1, zero_mul]
  · by_cases h2 : 1 < |p.2|
    · rw [H.supph _ _ h2, zero_mul]
    · exact absurd (Set.mk_mem_prod (abs_le.1 (not_lt.1 h1)) (abs_le.1 (not_lt.1 h2))) hp

/-- Fubini. -/
theorem fw_swap (H : Ker' L D W) (q τ : ℝ) : FW W q τ = FW (fun t h => W h t) τ q := by
  unfold FW
  have h1 : ∀ t, (∫ h, W h t * ep (q * h)) * ep (τ * t) = ∫ h, W h t * (ep (q * h) * ep (τ * t)) := by
    intro t
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h => mul_assoc _ _ _)
  have h2 : ∀ h, (∫ t, W h t * ep (τ * t)) * ep (q * h) = ∫ t, W h t * (ep (q * h) * ep (τ * t)) := by
    intro h
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
      show W h t * ep (τ * t) * ep (q * h) = W h t * (ep (q * h) * ep (τ * t))
      ring)
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_congr_ae (Filter.Eventually.of_forall h2)]
  have hm : Continuous fun p : ℝ × ℝ => ep (q * p.2) * ep (τ * p.1) :=
    (ep_continuous.comp (continuous_const.mul continuous_snd)).mul (ep_continuous.comp (continuous_const.mul continuous_fst))
  exact integral_integral_swap (f := fun t h => W h t * (ep (q * h) * ep (τ * t))) (prod_int H hm)

/-- Decay in the first variable. -/
theorem fw_dec (H : Ker' L D W) {n : ℕ} (hn : n ≤ L) (q τ : ℝ) : (2 * π * |q|) ^ n * ‖FW W q τ‖ ≤ 4 * D := by
  have h := two_dim H hn q (m := fun t => ep (τ * t)) zero_le_one fun t _ => (ep_norm _).le
  rw [mul_one] at h
  exact h

theorem pow_two_pi {q : ℝ} (n : ℕ) : |q| ^ n ≤ (2 * π * |q|) ^ n := by
  refine pow_le_pow_left₀ (abs_nonneg q) ?_ n
  have h : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  calc |q| = 1 * |q| := (one_mul _).symm
    _ ≤ 2 * π * |q| := mul_le_mul_of_nonneg_right h (abs_nonneg q)

/-- The size `ν = max(1, |q|, |τ|)`. -/
def nu (q τ : ℝ) : ℝ := max 1 (max |q| |τ|)

theorem one_le_nu (q τ : ℝ) : 1 ≤ nu q τ := le_max_left _ _

/-- **Rapid decay**. -/
theorem fw_decay (H : Ker' L D W) (q τ : ℝ) : nu q τ ^ L * ‖FW W q τ‖ ≤ 4 * D := by
  have h0 := fw_dec H (Nat.zero_le L) q τ
  rw [pow_zero, one_mul] at h0
  have h1 : |q| ^ L * ‖FW W q τ‖ ≤ 4 * D :=
    (mul_le_mul_of_nonneg_right (pow_two_pi L) (norm_nonneg _)).trans (fw_dec H le_rfl q τ)
  have h2 : |τ| ^ L * ‖FW W q τ‖ ≤ 4 * D := by
    rw [fw_swap H]
    exact (mul_le_mul_of_nonneg_right (pow_two_pi L) (norm_nonneg _)).trans (fw_dec H.swap le_rfl τ q)
  unfold nu
  rcases max_choice (1 : ℝ) (max |q| |τ|) with h | h
  · rw [h, one_pow, one_mul]
    exact h0
  · rw [h]
    rcases max_choice |q| |τ| with h' | h'
    · rw [h']
      exact h1
    · rw [h']
      exact h2

/-- **The transform vanishes on the four lines.** -/
theorem fw_zero (H : Ker L D W) (j : Fin 4) (q : ℝ) : FW W q ((j.val : ℝ) * q) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (j.val : ℝ) := ⟨_, rfl⟩
  have hz := H.zero j
  rw [← ha] at hz ⊢
  unfold FW
  -- the line coordinate
  have h1 : ∀ t, (∫ h, W h t * ep (q * h)) * ep (a * q * t) = ∫ u, W (u - a * t) t * ep (q * u) := by
    intro t
    rw [← integral_sub_right_eq_self (fun h => W h t * ep (q * h)) (a * t), ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show W (u - a * t) t * ep (q * (u - a * t)) * ep (a * q * t) = W (u - a * t) t * ep (q * u)
    rw [mul_assoc, ← ep_add]
    congr 2
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
  have hc : Continuous fun p : ℝ × ℝ => W (p.2 - a * p.1) p.1 * ep (q * p.2) :=
    (H.weak.cont.comp ((continuous_snd.sub (continuous_const.mul continuous_fst)).prodMk continuous_fst)).mul
      (ep_continuous.comp (continuous_const.mul continuous_snd))
  have hi : Integrable (Function.uncurry fun t u => W (u - a * t) t * ep (q * u)) ((volume : Measure ℝ).prod volume) := by
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -(1 + |a|)) (b := 1 + |a|))) fun p hp => ?_)
    show W (p.2 - a * p.1) p.1 * ep (q * p.2) = 0
    by_cases h2 : 1 < |p.1|
    · rw [H.suppt _ _ h2, zero_mul]
    · by_cases h3 : 1 < |p.2 - a * p.1|
      · rw [H.supph _ _ h3, zero_mul]
      · refine absurd (Set.mk_mem_prod (abs_le.1 (not_lt.1 h2)) (abs_le.1 ?_)) hp
        have h4 : p.2 = (p.2 - a * p.1) + a * p.1 := by ring
        calc |p.2| = |(p.2 - a * p.1) + a * p.1| := by rw [← h4]
          _ ≤ |p.2 - a * p.1| + |a * p.1| := abs_add_le _ _
          _ ≤ 1 + |a| * 1 := by
              rw [abs_mul]
              exact add_le_add (not_lt.1 h3) (mul_le_mul_of_nonneg_left (not_lt.1 h2) (abs_nonneg a))
          _ = 1 + |a| := by rw [mul_one]
  rw [integral_integral_swap hi]
  have h5 : ∀ u, (∫ t, W (u - a * t) t * ep (q * u)) = 0 := fun u => by rw [integral_mul_const, hz u, zero_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall h5), integral_zero]

/-- The inner transform is continuous with compact support; hence the outer integrals split. -/
theorem inner_int (H : Ker' L D W) (q τ : ℝ) : Integrable fun t => (∫ h, W h t * ep (q * h)) * ep (τ * t) := by
  have hm : Continuous fun p : ℝ × ℝ => ep (q * p.2) * ep (τ * p.1) :=
    (ep_continuous.comp (continuous_const.mul continuous_snd)).mul (ep_continuous.comp (continuous_const.mul continuous_fst))
  have h1 := (prod_int H hm).integral_prod_left
  refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
  show (∫ h, W h t * (ep (q * h) * ep (τ * t))) = (∫ h, W h t * ep (q * h)) * ep (τ * t)
  rw [← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun h => (mul_assoc _ _ _).symm)

/-- A difference in the second frequency. -/
theorem fw_sub (H : Ker' L D W) (q τ τ' : ℝ) {n : ℕ} (hn : n ≤ L) :
    (2 * π * |q|) ^ n * ‖FW W q τ - FW W q τ'‖ ≤ 4 * D * (2 * π * |τ - τ'|) := by
  have h1 : FW W q τ - FW W q τ' = ∫ t, (∫ h, W h t * ep (q * h)) * (ep (τ * t) - ep (τ' * t)) := by
    unfold FW
    rw [← integral_sub (inner_int H q τ) (inner_int H q τ')]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (mul_sub _ _ _).symm)
  rw [h1]
  refine two_dim H hn q (mul_nonneg Real.two_pi_pos.le (abs_nonneg _)) fun t ht => ?_
  refine (ep_lipschitz _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ht

/-- **The Lipschitz bound.** -/
theorem fw_lip (H : Ker' L D W) (q τ q' τ' : ℝ) :
    ‖FW W q τ - FW W q' τ'‖ ≤ 8 * π * D * (|q - q'| + |τ - τ'|) := by
  have h1 := fw_sub H q τ τ' (Nat.zero_le L)
  have h2 := fw_sub H.swap τ' q q' (Nat.zero_le L)
  rw [← fw_swap H, ← fw_swap H] at h2
  rw [pow_zero, one_mul] at h1 h2
  calc ‖FW W q τ - FW W q' τ'‖ = ‖(FW W q τ - FW W q τ') + (FW W q τ' - FW W q' τ')‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖FW W q τ - FW W q τ'‖ + ‖FW W q τ' - FW W q' τ'‖ := norm_add_le _ _
    _ ≤ 4 * D * (2 * π * |τ - τ'|) + 4 * D * (2 * π * |q - q'|) := add_le_add h1 h2
    _ = _ := by ring

/-- The constant of the kernel bound. -/
def cK (L : ℕ) (D : ℝ) : ℝ := 8 * π * 4 ^ L * D

theorem cK_nonneg (hD : 0 ≤ D) : 0 ≤ cK L D := by
  unfold cK
  positivity

/-- **The reference value**: `|Ŵ(q, τ)| ≤ C min(1, |τ - jq|) ν^{-L}` for each of the four lines. -/
theorem fw_bound (H : Ker L D W) (j : Fin 4) (q τ : ℝ) :
    nu q τ ^ L * ‖FW W q τ‖ ≤ cK L D * min 1 |τ - (j.val : ℝ) * q| := by
  have hD := H.weak.D0
  have h4 : (1 : ℝ) ≤ 4 ^ L := one_le_pow₀ (by norm_num)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |τ - (j.val : ℝ) * q| := ⟨_, rfl⟩
  rw [← hδ]
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    exact abs_nonneg _
  rcases le_or_gt 1 δ with h1 | h1
  · rw [min_eq_left h1, mul_one]
    refine (fw_decay H.weak q τ).trans ?_
    unfold cK
    have h5 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
    have h6 : 1 ≤ π * 4 ^ L := one_le_mul_of_one_le_of_one_le h5 h4
    nlinarith [mul_le_mul_of_nonneg_right h6 hD]
  · rw [min_eq_right h1.le]
    -- compare with the point of the line
    have hz := fw_zero H j q
    have e : FW W q τ = FW W q τ - FW W q ((j.val : ℝ) * q) := by rw [hz, sub_zero]
    have g1 : ∀ n ≤ L, |q| ^ n * ‖FW W q τ‖ ≤ 8 * π * D * δ := by
      intro n hn
      have g2 := fw_sub H.weak q τ ((j.val : ℝ) * q) hn
      rw [← e, ← hδ] at g2
      refine (mul_le_mul_of_nonneg_right (pow_two_pi n) (norm_nonneg _)).trans (g2.trans (le_of_eq ?_))
      ring
    have g3 : max 1 |q| ^ L * ‖FW W q τ‖ ≤ 8 * π * D * δ := by
      rcases max_choice (1 : ℝ) |q| with h | h
      · rw [h, one_pow, ← pow_zero |q|]
        exact g1 0 (Nat.zero_le L)
      · rw [h]
        exact g1 L le_rfl
    have hj : (j.val : ℝ) ≤ 3 := by
      have : j.val ≤ 3 := Nat.lt_succ_iff.1 j.isLt
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have g4 : nu q τ ≤ 4 * max 1 |q| := by
      have m1 := le_max_left (1 : ℝ) |q|
      have m2 := le_max_right (1 : ℝ) |q|
      have m3 : |τ| ≤ δ + 3 * |q| := by
        calc |τ| = |(τ - (j.val : ℝ) * q) + (j.val : ℝ) * q| := by rw [sub_add_cancel]
          _ ≤ |τ - (j.val : ℝ) * q| + |(j.val : ℝ) * q| := abs_add_le _ _
          _ ≤ δ + 3 * |q| := by
              rw [← hδ, abs_mul, abs_of_nonneg hj0]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hj (abs_nonneg q))
      unfold nu
      refine max_le (by linarith) (max_le (by linarith) (by linarith))
    have hn0 : 0 ≤ nu q τ := zero_le_one.trans (one_le_nu q τ)
    calc nu q τ ^ L * ‖FW W q τ‖ ≤ (4 * max 1 |q|) ^ L * ‖FW W q τ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn0 g4 L) (norm_nonneg _)
      _ = 4 ^ L * (max 1 |q| ^ L * ‖FW W q τ‖) := by
          rw [mul_pow]
          ring
      _ ≤ 4 ^ L * (8 * π * D * δ) := mul_le_mul_of_nonneg_left g3 (zero_le_one.trans h4)
      _ = cK L D * δ := by
          unfold cK
          ring

/-! ### The kernels of the project -/

/-- The normalized kernel. -/
def nW (a r : ℝ) (w : ℝ → ℝ → ℂ) (h t : ℝ) : ℂ := w (a + r * h) (r * t)

/-- **An admissible kernel, normalized at a point `x₀` of its cell.** -/
theorem ker_of_admissible {Lt : GridLattice} {I : GridCell} {c0 C0 : ℝ} (hc0 : 0 < c0) (hC : 1 ≤ C0) {w : ℝ → ℝ → ℂ}
    (h : AdmissibleKernel Lt I c0 C0 w) {x₀ : ℝ} (hx₀ : cellLeft Lt I ≤ x₀) (hx₁ : x₀ ≤ cellLeft Lt I + Lt.scale I.1) (L : ℕ) :
    Ker L ((C0 * (L + 2)) ^ (C0 * (L + 2))) (nW x₀ (Lt.scale I.1) w) := by
  obtain ⟨hs, hsupp, hmar, hder⟩ := h
  obtain ⟨r, hr⟩ : ∃ r, r = Lt.scale I.1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = cellLeft Lt I := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Lt.scale_pos I.1
  rw [← hr, ← ha] at hsupp
  rw [← ha] at hx₀
  rw [← hr, ← ha] at hx₁
  rw [← hr] at hder ⊢
  have hcr : 0 < c0 * r := mul_pos hc0 hr0
  -- the support
  have key : ∀ x t, nW x₀ r w x t ≠ 0 → |x| ≤ 1 ∧ |t| ≤ 1 := by
    intro x t hne
    obtain ⟨p1, p2⟩ := hsupp _ _ hne 0
    obtain ⟨p3, p4⟩ := hsupp _ _ hne 1
    unfold progressionCoordinate at p1 p2 p3 p4
    have e0 : (((0 : Fin 4).val : ℕ) : ℝ) = 0 := Nat.cast_zero
    have e1 : (((1 : Fin 4).val : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [e0, zero_mul, add_zero] at p1 p2
    rw [e1, one_mul] at p3 p4
    have q1 : r * (-1) ≤ r * x := by linarith
    have q2 : r * x ≤ r * 1 := by linarith
    have q3 : r * t ≤ r * 1 := by linarith
    have q4 : r * (-1) ≤ r * t := by linarith
    exact ⟨abs_le.2 ⟨le_of_mul_le_mul_left q1 hr0, le_of_mul_le_mul_left q2 hr0⟩,
      abs_le.2 ⟨le_of_mul_le_mul_left q4 hr0, le_of_mul_le_mul_left q3 hr0⟩⟩
  -- monotonicity of the Gevrey constants
  have hmono : ∀ n ≤ L, (C0 * ((n : ℝ) + 2)) ^ (C0 * ((n : ℝ) + 2)) ≤ (C0 * (L + 2)) ^ (C0 * (L + 2)) := by
    intro n hn
    have h1 : (n : ℝ) ≤ L := by exact_mod_cast hn
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : C0 * ((n : ℝ) + 2) ≤ C0 * (L + 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : 1 ≤ C0 * ((n : ℝ) + 2) := one_le_mul_of_one_le_of_one_le hC (by linarith)
    exact (Real.rpow_le_rpow (by linarith) h3 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (h4.trans h3) h3)
  have hscale : ∀ n ≤ L, ∀ z : ℂ, ‖z‖ ≤ r⁻¹ ^ n * (C0 * ((n : ℝ) + 2)) ^ (C0 * ((n : ℝ) + 2)) →
      ‖(r ^ n : ℝ) • z‖ ≤ (C0 * (L + 2)) ^ (C0 * (L + 2)) := by
    intro n hn z hz
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0.le n
    rw [norm_smul, Real.norm_of_nonneg hrn]
    refine le_trans ?_ (hmono n hn)
    calc r ^ n * ‖z‖ ≤ r ^ n * (r⁻¹ ^ n * (C0 * ((n : ℝ) + 2)) ^ (C0 * ((n : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hz hrn
      _ = _ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow, one_mul]
  refine ⟨fun n => ?_, fun x t hx => ?_, fun x t hx => ?_, fun n hn x t => ?_, fun n hn x t => ?_, fun j u => ?_⟩
  · exact (hs n).comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (contDiff_const.mul contDiff_snd))
  · by_contra hne
    exact absurd (key x t hne).1 (not_le.2 hx)
  · by_contra hne
    exact absurd (key x t hne).2 (not_le.2 hx)
  · -- derivatives in the anchor variable
    have hsm : ContDiff ℝ n fun y => w (x₀ + y) (r * t) :=
      (hs n).comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)
    have e1 : iteratedDeriv n (fun y => nW x₀ r w y t) x = (r ^ n : ℝ) • iteratedDeriv n (fun y => w (x₀ + y) (r * t)) (r * x) :=
      congrFun (iteratedDeriv_comp_const_smul (f := fun y => w (x₀ + y) (r * t)) hsm r) x
    have e2 : iteratedDeriv n (fun y => w (x₀ + y) (r * t)) (r * x) = iteratedDeriv n (fun y => w y (r * t)) (x₀ + r * x) :=
      congrFun (iteratedDeriv_comp_const_add n (fun y => w y (r * t)) x₀) (r * x)
    rw [e1, e2]
    refine hscale n hn _ ?_
    have h1 := hder n 0 (x₀ + r * x) (r * t)
    unfold kernelPartial at h1
    rw [iteratedDeriv_zero, Nat.cast_zero, add_zero, add_zero] at h1
    exact h1
  · -- derivatives in the difference variable
    have hsm : ContDiff ℝ n fun y => w (x₀ + r * x) y := (hs n).comp (contDiff_const.prodMk contDiff_id)
    have e1 : iteratedDeriv n (fun y => nW x₀ r w x y) t = (r ^ n : ℝ) • iteratedDeriv n (fun y => w (x₀ + r * x) y) (r * t) :=
      congrFun (iteratedDeriv_comp_const_smul (f := fun y => w (x₀ + r * x) y) hsm r) t
    rw [e1]
    refine hscale n hn _ ?_
    have h1 := hder 0 n (x₀ + r * x) (r * t)
    unfold kernelPartial at h1
    have e3 : (fun s => iteratedDeriv 0 (fun u => w u s) (x₀ + r * x)) = fun s => w (x₀ + r * x) s :=
      funext fun s => by rw [iteratedDeriv_zero]
    rw [e3, Nat.cast_zero, zero_add, zero_add] at h1
    exact h1
  · -- the marginals
    have h1 : ∀ t, nW x₀ r w (u - (j.val : ℝ) * t) t =
        (fun s => w ((x₀ + r * u) - (j.val : ℝ) * s) s) (r * t) := by
      intro t
      show w (x₀ + r * (u - (j.val : ℝ) * t)) (r * t) = w ((x₀ + r * u) - (j.val : ℝ) * (r * t)) (r * t)
      congr 1
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h1),
      Measure.integral_comp_mul_left (fun s => w ((x₀ + r * u) - (j.val : ℝ) * s) s) r, (hmar (x₀ + r * u) j).2, smul_zero]

end

end TrilinearHilbert.Manuscript.Freq

/-!
# The frequency test for four core roles (pp. 79-80)

* `form_expand` — the normalized local form is `∑_a d_a Ŵ(r (Q + N_a·ξ), r (T + M_a·ξ))`;
* `Ref4` — a moderate reference pair, chosen from the shift box only;
* **`test_four`** — if a reference exists, the form is at most `C_L μ ν^{-L} ∏ a'_j` plus an error that is a small multiple of
  the absolute coefficient sums;
* `test_none` — without a reference the form is an error;
* `mu_small` — a tuple with `|τ - jq| < U₀⁻¹` for some `j` is also an error.
-/

namespace TrilinearHilbert.Manuscript.Freq

open MeasureTheory Finset
open Chart
open Weyl (ep_continuous ep_lipschitz)
open scoped Classical Real

noncomputable section

variable {d k : ℕ} {Jt : Fin 4 → Type} {K : Type} {P : Pol d Jt K} {L : ℕ} {D : ℝ} {W : ℝ → ℝ → ℂ}

/-- The slopes of the progression seen from the role `0`. -/
def s0 (j : Fin 4) : ℤ := (j.val : ℤ)

theorem s0_inj : Function.Injective s0 := fun i j h => Fin.ext (by
  unfold s0 at h
  exact_mod_cast h)

/-! ### The expansion of the form -/

/-- **The normalized local form of four selected arguments.** -/
def frm (P : Pol d Jt K) (W : ℝ → ℝ → ℂ) (ξ : Fin d → ℝ) (r Q T : ℝ) : ℂ :=
  ∫ t, ∫ h, W h t * ((ep (r * Q * h) * ep (r * T * t)) *
    (P.RL ξ (r * h) (r * t) * ∏ j, P.gl ξ j (r * h + (s0 j : ℝ) * (r * t))))

theorem form_expand (H : Ker' L D W) (ξ : Fin d → ℝ) (r Q T : ℝ) :
    frm P W ξ r Q T =
      ∑ a ∈ P.ix, P.dd a * FW W (r * (Q + progressionShift (P.NN a) ξ)) (r * (T + progressionShift (P.MM s0 a) ξ)) := by
  unfold frm
  obtain ⟨qa, hqa⟩ : ∃ qa : (K × ∀ j, Jt j) → ℝ, ∀ a, qa a = r * (Q + progressionShift (P.NN a) ξ) := ⟨_, fun _ => rfl⟩
  obtain ⟨ta, hta⟩ : ∃ ta : (K × ∀ j, Jt j) → ℝ, ∀ a, ta a = r * (T + progressionShift (P.MM s0 a) ξ) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ t h, W h t * ((ep (r * Q * h) * ep (r * T * t)) *
      (P.RL ξ (r * h) (r * t) * ∏ j, P.gl ξ j (r * h + (s0 j : ℝ) * (r * t)))) =
        ∑ a ∈ P.ix, P.dd a * (W h t * (ep (qa a * h) * ep (ta a * t))) := by
    intro t h
    rw [line_expand, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have e1 : ep (qa a * h) = ep (r * Q * h) * ep (progressionShift (P.NN a) ξ * (r * h)) := by
      rw [← ep_add, hqa]
      congr 1
      ring
    have e2 : ep (ta a * t) = ep (r * T * t) * ep (progressionShift (P.MM s0 a) ξ * (r * t)) := by
      rw [← ep_add, hta]
      congr 1
      ring
    rw [e1, e2]
    ring
  have h2 : ∀ t, (∫ h, W h t * ((ep (r * Q * h) * ep (r * T * t)) *
      (P.RL ξ (r * h) (r * t) * ∏ j, P.gl ξ j (r * h + (s0 j : ℝ) * (r * t))))) =
        ∑ a ∈ P.ix, P.dd a * ((∫ h, W h t * ep (qa a * h)) * ep (ta a * t)) := by
    intro t
    have hi' : ∀ a ∈ P.ix, Integrable fun h => P.dd a * (W h t * (ep (qa a * h) * ep (ta a * t))) := fun a _ => by
      refine Integrable.const_mul (cpt_int ?_ fun h hh => ?_) _
      · exact ((H.slice t 0).continuous).mul ((ep_continuous.comp (continuous_const.mul continuous_id)).mul continuous_const)
      · rw [H.supph h t hh, zero_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall (h1 t)), integral_finsetSum _ hi']
    refine sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, ← integral_mul_const]
    exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun h => (mul_assoc _ _ _).symm))
  rw [integral_congr_ae (Filter.Eventually.of_forall h2),
    integral_finsetSum _ fun a _ => (inner_int H (qa a) (ta a)).const_mul (P.dd a)]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, hqa, hta]
  rfl

/-! ### The sampling argument -/

theorem nu_large {q τ U : ℝ} (hU : 0 ≤ U) (h : ¬ (|q| ≤ U ∧ |τ| ≤ U)) : U ≤ nu q τ := by
  unfold nu
  by_cases h1 : |q| ≤ U
  · have h2 : U < |τ| := not_le.1 fun h2 => h ⟨h1, h2⟩
    exact h2.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (not_le.1 h1).le.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- A frequency pair outside the moderate range. -/
theorem fw_tail (H : Ker' L D W) {q τ U : ℝ} (hU : 1 ≤ U) (h : ¬ (|q| ≤ U ∧ |τ| ≤ U)) :
    ‖FW W q τ‖ ≤ 4 * D / U ^ L := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  rw [le_div_iff₀ (pow_pos hU0 L), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU0.le (nu_large hU0.le h) L) (norm_nonneg _)).trans (fw_decay H q τ)

/-- **Sampling at a moderate reference.** -/
theorem sample {I : Type*} (s : Finset I) (dd : I → ℂ) (q τ : I → ℝ) (R : I → Prop) (H : Ker' L D W) {q₀ τ₀ ε U A : ℝ}
    (hε : 0 ≤ ε) (hU : 1 ≤ U) (hin : ∀ a ∈ s, R a → |q a - q₀| ≤ ε ∧ |τ a - τ₀| ≤ ε)
    (hout : ∀ a ∈ s, ¬ R a → ¬ (|q a| ≤ U ∧ |τ a| ≤ U)) (hA : ‖∑ a ∈ s.filter R, dd a‖ ≤ A) :
    ‖∑ a ∈ s, dd a * FW W (q a) (τ a)‖ ≤
      A * ‖FW W q₀ τ₀‖ + (16 * π * D * ε + 4 * D / U ^ L) * ∑ a ∈ s, ‖dd a‖ := by
  have hD := H.D0
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hT : 0 ≤ 4 * D / U ^ L := div_nonneg (by linarith) (pow_pos hU0 L).le
  have h1 : ∑ a ∈ s, dd a * FW W (q a) (τ a) = (∑ a ∈ s.filter R, dd a) * FW W q₀ τ₀ +
      ∑ a ∈ s, dd a * (if R a then FW W (q a) (τ a) - FW W q₀ τ₀ else FW W (q a) (τ a)) := by
    rw [sum_mul, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : R a
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h, zero_add]
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases h : R a
    · rw [if_pos h]
      obtain ⟨g1, g2⟩ := hin a ha h
      have h8 : 0 ≤ 8 * π * D := by positivity
      calc ‖FW W (q a) (τ a) - FW W q₀ τ₀‖ ≤ 8 * π * D * (|q a - q₀| + |τ a - τ₀|) := fw_lip H _ _ _ _
        _ ≤ 8 * π * D * (ε + ε) := mul_le_mul_of_nonneg_left (add_le_add g1 g2) h8
        _ = 16 * π * D * ε := by ring
        _ ≤ _ := le_add_of_nonneg_right hT
    · rw [if_neg h]
      have h' : 0 ≤ 16 * π * D * ε := by positivity
      exact (fw_tail H hU (hout a ha h)).trans (le_add_of_nonneg_left h')

/-- The distance to the four lines. -/
def dl4 (q τ : ℝ) : ℝ := univ.inf' ⟨(0 : Fin 4), mem_univ 0⟩ fun j : Fin 4 => |τ - (j.val : ℝ) * q|

theorem dl4_le (q τ : ℝ) (j : Fin 4) : dl4 q τ ≤ |τ - (j.val : ℝ) * q| := inf'_le _ (mem_univ j)

theorem dl4_nonneg (q τ : ℝ) : 0 ≤ dl4 q τ := le_inf' _ _ fun _ _ => abs_nonneg _

/-- **The bound `C μ ν^{-L}`** with `μ = min(1, min_j |τ - jq|)` and `ν = max(1, |q|, |τ|)`, equation (31). -/
theorem fw_mu (H : Ker L D W) (q τ : ℝ) : ‖FW W q τ‖ ≤ cK L D * min 1 (dl4 q τ) / nu q τ ^ L := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' ⟨(0 : Fin 4), mem_univ 0⟩ fun j : Fin 4 => |τ - (j.val : ℝ) * q|
  have hj' : dl4 q τ = |τ - (j.val : ℝ) * q| := hj
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le (one_le_nu q τ)) L), hj', mul_comm]
  exact fw_bound H j q τ

/-- **A reference pair** in the shift box, in the moderate range. -/
structure Ref4 (ξ : Fin d → ℝ) (r Q T B U : ℝ) (n₀ m₀ : Fin d → ℤ) : Prop where
  bn : progressionShiftBound n₀ B
  bm : progressionShiftBound m₀ B
  mq : |r * (Q + progressionShift n₀ ξ)| ≤ U
  mt : |r * (T + progressionShift m₀ ξ)| ≤ U

/-- Frequencies in a retained coset are close to the reference, the others are not moderate. -/
theorem coset_near {π' : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)} {ξ : Fin d → ℝ} {r B ε U : ℝ} (hr : 0 < r)
    (hG : Gap π' ξ r (B + B) ε (2 * U)) {n n₀ : Fin d → ℤ} (hn : progressionShiftBound n B) (hn₀ : progressionShiftBound n₀ B) (Q : ℝ)
    (hq₀ : |r * (Q + progressionShift n₀ ξ)| ≤ U) :
    (π' n = π' n₀ → |r * (Q + progressionShift n ξ) - r * (Q + progressionShift n₀ ξ)| ≤ ε) ∧
      (π' n ≠ π' n₀ → U < |r * (Q + progressionShift n ξ)|) := by
  have hb := bd_sub hn hn₀
  have e1 : r * (Q + progressionShift n ξ) - r * (Q + progressionShift n₀ ξ) = r * progressionShift (n - n₀) ξ := by
    rw [sh_sub]
    ring
  have e2 : |r * progressionShift (n - n₀) ξ| = r * |progressionShift (n - n₀) ξ| := by rw [abs_mul, abs_of_pos hr]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [e1, e2]
    exact hG.tiny _ hb (by rw [map_sub, h, sub_self])
  · have h1 := hG.huge _ hb (by rw [map_sub]; exact sub_ne_zero.2 h)
    rw [← e2, ← e1] at h1
    have h2 : |r * (Q + progressionShift n ξ) - r * (Q + progressionShift n₀ ξ)| ≤
        |r * (Q + progressionShift n ξ)| + |r * (Q + progressionShift n₀ ξ)| := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
    linarith

/-- All frequencies of the expanded product lie in the shift box. -/
def Pol.Box (P : Pol d Jt K) (s : Fin 4 → ℤ) (B : ℝ) : Prop :=
  ∀ a ∈ P.ix, progressionShiftBound (P.NN a) B ∧ progressionShiftBound (P.MM s a) B

/-- The additive error of one test, relative to the absolute coefficient sums. -/
def errF (L : ℕ) (D ε U : ℝ) : ℝ := 16 * π * D * ε + 4 * D / U ^ L

/-- **The frequency test, four core roles.** -/
theorem test_four (H : Ker L D W) {π' : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)} {ξ : Fin d → ℝ} {r Q T B ε U C : ℝ} (hr : 0 < r)
    (hε : 0 ≤ ε) (hU : 1 ≤ U) (hG : Gap π' ξ r (B + B) ε (2 * U)) (hbox : P.Box s0 B) (hC : 0 ≤ C)
    (hR : ∀ p, ‖P.RH π' p‖ ≤ C) {n₀ m₀ : Fin d → ℤ} (href : Ref4 ξ r Q T B U n₀ m₀) :
    ‖frm P W ξ r Q T‖ ≤ C * (∏ j, P.amp π' j) *
      (cK L D * min 1 (dl4 (r * (Q + progressionShift n₀ ξ)) (r * (T + progressionShift m₀ ξ))) /
        nu (r * (Q + progressionShift n₀ ξ)) (r * (T + progressionShift m₀ ξ)) ^ L) + errF L D ε U * P.mass := by
  have hA0 : 0 ≤ C * ∏ j, P.amp π' j := mul_nonneg hC (prod_nonneg fun j _ => l2c_nonneg)
  rw [form_expand H.weak]
  have h1 := sample (A := C * ∏ j, P.amp π' j) (W := W) P.ix P.dd (fun a => r * (Q + progressionShift (P.NN a) ξ))
    (fun a => r * (T + progressionShift (P.MM s0 a) ξ)) (fun a => π' (P.NN a) = π' n₀ ∧ π' (P.MM s0 a) = π' m₀) H.weak
    (q₀ := r * (Q + progressionShift n₀ ξ)) (τ₀ := r * (T + progressionShift m₀ ξ)) hε hU
    (fun a ha hR' => ⟨(coset_near hr hG (hbox a ha).1 href.bn Q href.mq).1 hR'.1,
      (coset_near hr hG (hbox a ha).2 href.bm T href.mt).1 hR'.2⟩)
    (fun a ha hR' hmod => by
      by_cases h : π' (P.NN a) = π' n₀
      · have h2 : π' (P.MM s0 a) ≠ π' m₀ := fun h2 => hR' ⟨h, h2⟩
        exact absurd hmod.2 (not_le.2 ((coset_near hr hG (hbox a ha).2 href.bm T href.mt).2 h2))
      · exact absurd hmod.1 (not_le.2 ((coset_near hr hG (hbox a ha).1 href.bn Q href.mq).2 h)))
    (by convert coset4 π' s0_inj hC hR (π' n₀) (π' m₀))
  rw [dd_mass] at h1
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (fw_mu H _ _) hA0) le_rfl)

/-- **Without a moderate pair in the box the form is an error.** -/
theorem test_none (H : Ker L D W) {ξ : Fin d → ℝ} {r Q T B ε U : ℝ} (hε : 0 ≤ ε) (hU : 1 ≤ U) (hbox : P.Box s0 B)
    (hno : ∀ n₀ m₀, ¬ Ref4 ξ r Q T B U n₀ m₀) : ‖frm P W ξ r Q T‖ ≤ errF L D ε U * P.mass := by
  have hD := H.weak.D0
  rw [form_expand H.weak, ← dd_mass, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 := fw_tail H.weak (q := r * (Q + progressionShift (P.NN a) ξ)) (τ := r * (T + progressionShift (P.MM s0 a) ξ)) hU fun h =>
    hno (P.NN a) (P.MM s0 a) ⟨(hbox a ha).1, (hbox a ha).2, h.1, h.2⟩
  have h2 : 0 ≤ 16 * π * D * ε := by positivity
  exact h1.trans (le_add_of_nonneg_left h2)

/-- **A tuple close to one of the four vanishing lines is an error as well.** -/
theorem mu_small (H : Ker L D W) {q τ U : ℝ} (hU : 1 ≤ U) (h : dl4 q τ < 1 / U) : ‖FW W q τ‖ ≤ cK L D / U := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hc := cK_nonneg (L := L) H.weak.D0
  have hn : 1 ≤ nu q τ ^ L := one_le_pow₀ (one_le_nu q τ)
  refine (fw_mu H q τ).trans ?_
  have h1 : cK L D * min 1 (dl4 q τ) ≤ cK L D / U := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h.le) hc
  exact (div_le_self (mul_nonneg hc (le_min zero_le_one (dl4_nonneg q τ))) hn).trans h1

end

end TrilinearHilbert.Manuscript.Freq

/-!
# The frequency test for three core roles (pp. 80-81)

The side role is `l`.  In the variable `h` of its own argument the form is `∫ σ(h) ∑_a d_a V_{β_a}(h) e(q_a h) dh`.

* `schur` — Schur's inequality for a finite relation with bounded rows and columns;
* `row_card`, `col_card` — `O(Λ)` nonzero entries in a shell of radius `Λ`;
* `win` — the window of integers of (32), defined by the whole shift box, hence independent of the mode masks;
* `shell_sum` — the matrix of remaining pairings, summed over dyadic shells;
* `approx1` — finite Fourier sums of the side function;
* `anc_form` — the transform in the coordinates of the anchor `l`;
* **`test_three`** — the bound (32).
-/

namespace TrilinearHilbert.Manuscript.Freq

open MeasureTheory Finset
open Chart
open Weyl (ep_continuous ep_lipschitz)
open scoped Classical Real

noncomputable section

/-! ### Schur's inequality -/

theorem schur {M N : Type*} (s : Finset M) (t : Finset N) (R : M → N → Prop) (x : M → ℝ) (y : N → ℝ) (hx : ∀ m, 0 ≤ x m)
    (hy : ∀ n, 0 ≤ y n) {c₁ c₂ : ℝ} (h₁ : ∀ m ∈ s, ((t.filter fun n => R m n).card : ℝ) ≤ c₁)
    (h₂ : ∀ n ∈ t, ((s.filter fun m => R m n).card : ℝ) ≤ c₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∑ m ∈ s, ∑ n ∈ t, (if R m n then x m * y n else 0) ≤
      Real.sqrt (c₁ * c₂) * (Real.sqrt (∑ m ∈ s.filter (fun m => ∃ n ∈ t, R m n), x m ^ 2) *
        Real.sqrt (∑ n ∈ t, y n ^ 2)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ m ∈ s.filter (fun m => ∃ n ∈ t, R m n), x m ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ n ∈ t, y n ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [← hX, ← hY]
  -- the related pairs
  have e1 : ∑ m ∈ s, ∑ n ∈ t, (if R m n then x m * y n else 0) =
      ∑ p ∈ (s ×ˢ t).filter (fun p => R p.1 p.2), x p.1 * y p.2 := by
    rw [sum_filter, sum_product]
  have e2 : ∑ p ∈ (s ×ˢ t).filter (fun p => R p.1 p.2), x p.1 ^ 2 ≤ c₁ * X := by
    rw [sum_filter, sum_product, hX, mul_sum, sum_filter]
    refine sum_le_sum fun m hm => ?_
    dsimp only
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases h : ∃ n ∈ t, R m n
    · rw [if_pos h]
      exact mul_le_mul_of_nonneg_right (h₁ m hm) (sq_nonneg _)
    · rw [if_neg h]
      have h0 : t.filter (fun n => R m n) = ∅ := filter_eq_empty_iff.2 fun n hn hR => h ⟨n, hn, hR⟩
      rw [h0, card_empty, Nat.cast_zero, zero_mul]
  have e3 : ∑ p ∈ (s ×ˢ t).filter (fun p => R p.1 p.2), y p.2 ^ 2 ≤ c₂ * Y := by
    rw [sum_filter, sum_product, sum_comm, hY, mul_sum]
    refine sum_le_sum fun n hn => ?_
    dsimp only
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h₂ n hn) (sq_nonneg _)
  rw [e1]
  have h3 := sum_mul_sq_le_sq_mul_sq ((s ×ˢ t).filter (fun p => R p.1 p.2)) (fun p => x p.1) (fun p => y p.2)
  have h4 : (∑ p ∈ (s ×ˢ t).filter (fun p => R p.1 p.2), x p.1 * y p.2) ^ 2 ≤ (c₁ * c₂) * (X * Y) := by
    calc (∑ p ∈ (s ×ˢ t).filter (fun p => R p.1 p.2), x p.1 * y p.2) ^ 2 ≤ _ := h3
      _ ≤ (c₁ * X) * (c₂ * Y) := mul_le_mul e2 e3 (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hc₁ hX0)
      _ = _ := by ring
  rw [← Real.sqrt_mul hX0, ← Real.sqrt_mul (mul_nonneg hc₁ hc₂)]
  exact Real.le_sqrt_of_sq_le h4

/-! ### Counting -/

/-- Integers in an interval. -/
theorem int_card (s : Finset ℤ) {a b : ℝ} (hab : a ≤ b) (h : ∀ m ∈ s, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b) :
    (s.card : ℝ) ≤ b - a + 1 := by
  have h1 : s ⊆ Finset.Icc ⌈a⌉ ⌊b⌋ := fun m hm =>
    Finset.mem_Icc.2 ⟨Int.ceil_le.2 (h m hm).1, Int.le_floor.2 (h m hm).2⟩
  have h2 : (s.card : ℝ) ≤ ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) := by
    have h3 := card_le_card h1
    rw [Int.card_Icc] at h3
    exact_mod_cast h3
  refine h2.trans ?_
  have h4 : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) = max (((⌊b⌋ + 1 - ⌈a⌉ : ℤ)) : ℝ) 0 := by
    rw [← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max, Int.cast_zero]
  rw [h4]
  refine max_le ?_ (by linarith)
  push_cast
  linarith [Int.floor_le b, Int.le_ceil a]

/-- Rows: the integers `m` with `|m/16 + q| ≤ Λ`. -/
theorem row_card (s : Finset ℤ) (q : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ((s.filter fun m : ℤ => |(m : ℝ) / 16 + q| ≤ Λ).card : ℝ) ≤ 33 * Λ := by
  have h := int_card (s.filter fun m : ℤ => |(m : ℝ) / 16 + q| ≤ Λ) (a := 16 * (-Λ - q)) (b := 16 * (Λ - q))
    (by linarith) fun m hm => by
      have h1 := abs_le.1 (mem_filter.1 hm).2
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  linarith

/-- Columns: a set of reals separated by more than one. -/
theorem col_card {N : Type*} (t : Finset N) (q : N → ℝ) (hsep : ∀ n ∈ t, ∀ n' ∈ t, n ≠ n' → 1 < |q n - q n'|) (x : ℝ)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) : ((t.filter fun n => |x + q n| ≤ Λ).card : ℝ) ≤ 3 * Λ := by
  obtain ⟨u, hu⟩ : ∃ u, u = t.filter fun n => |x + q n| ≤ Λ := ⟨_, rfl⟩
  rw [← hu]
  rcases u.eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty, Nat.cast_zero]
    linarith
  obtain ⟨n₀, hn₀, hmin⟩ := exists_min_image u q h0
  have hinj : Set.InjOn (fun n => ⌊q n - q n₀⌋) (u : Set N) := by
    intro n hn n' hn' h
    rw [mem_coe, hu, mem_filter] at hn hn'
    by_contra hne
    have h1 := hsep n hn.1 n' hn'.1 hne
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h
    rw [sub_sub_sub_cancel_right] at h2
    linarith
  have h1 := int_card (u.image fun n => ⌊q n - q n₀⌋) (a := 0) (b := 2 * Λ) (by linarith) fun m hm => by
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
    have h5 := hmin n hn
    rw [hu, mem_filter] at hn hn₀
    have h2 := abs_le.1 hn.2
    have h2' := abs_le.1 hn₀.2
    have h3 := Int.floor_le (q n - q n₀)
    have h4 : (0 : ℝ) ≤ ⌊q n - q n₀⌋ := by exact_mod_cast Int.floor_nonneg.2 (sub_nonneg.2 h5)
    exact ⟨h4, by linarith [h2.2, h2'.1]⟩
  rw [card_image_of_injOn hinj] at h1
  linarith

/-! ### The windows and the shells -/

variable {d k : ℕ}

/-- **The window** of (32): the integers `m` with `|m/16 + r (Q + n·ξ)| ≤ Λ` for some `n` in the shift box. -/
def win (ξ : Fin d → ℝ) (r Q B Λ : ℝ) (m : ℤ) : Prop :=
  ∃ n : Fin d → ℤ, progressionShiftBound n B ∧ |(m : ℝ) / 16 + r * (Q + progressionShift n ξ)| ≤ Λ

theorem win_mono {ξ : Fin d → ℝ} {r Q B Λ Λ' : ℝ} (h : Λ ≤ Λ') {m : ℤ} (hm : win ξ r Q B Λ m) : win ξ r Q B Λ' m := by
  obtain ⟨n, hn, hx⟩ := hm
  exact ⟨n, hn, hx.trans h⟩

/-- The mass of a square summable sequence in the window, the number `b_Λ²` before averaging. -/
def wmass (ξ : Fin d → ℝ) (r Q B Λ : ℝ) (c : ℤ → ℂ) : ℝ := ∑' m : ℤ, if win ξ r Q B Λ m then ‖c m‖ ^ 2 else 0

theorem wmass_sum {ξ : Fin d → ℝ} {r Q B Λ : ℝ} {c : ℤ → ℂ} (hc : Summable fun m => ‖c m‖ ^ 2) :
    Summable fun m : ℤ => if win ξ r Q B Λ m then ‖c m‖ ^ 2 else 0 := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hc
  · split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact sq_nonneg _

theorem wmass_le {ξ : Fin d → ℝ} {r Q B Λ : ℝ} {c : ℤ → ℂ} (hc : Summable fun m => ‖c m‖ ^ 2) :
    wmass ξ r Q B Λ c ≤ ∑' m, ‖c m‖ ^ 2 := by
  refine (wmass_sum hc).tsum_le_tsum (fun m => ?_) hc
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

theorem wmass_nonneg {ξ : Fin d → ℝ} {r Q B Λ : ℝ} {c : ℤ → ℂ} : 0 ≤ wmass ξ r Q B Λ c :=
  tsum_nonneg fun m => by
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl

/-- A finite part of the window. -/
theorem win_part {ξ : Fin d → ℝ} {r Q B Λ : ℝ} {c : ℤ → ℂ} (hc : Summable fun m => ‖c m‖ ^ 2) (s : Finset ℤ)
    {R : ℤ → Prop} (hR : ∀ m ∈ s, R m → win ξ r Q B Λ m) : ∑ m ∈ s.filter R, ‖c m‖ ^ 2 ≤ wmass ξ r Q B Λ c := by
  have h1 : ∑ m ∈ s.filter R, ‖c m‖ ^ 2 = ∑ m ∈ s.filter R, (if win ξ r Q B Λ m then ‖c m‖ ^ 2 else 0) :=
    sum_congr rfl fun m hm => by rw [if_pos (hR m (mem_filter.1 hm).1 (mem_filter.1 hm).2)]
  rw [h1]
  refine (wmass_sum hc).sum_le_tsum _ fun m _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- One dyadic shell of a weight `max(1, |x|)^{-(A+2)}`. -/
theorem weight_shell (A : ℕ) (x : ℝ) : ∃ i : ℕ, |x| ≤ 2 ^ i ∧ (max 1 |x| ^ (A + 2))⁻¹ ≤ 2 ^ (A + 2) * ((2 : ℝ) ^ i)⁻¹ ^ (A + 2) := by
  by_cases h : |x| ≤ 1
  · refine ⟨0, by rw [pow_zero]; exact h, ?_⟩
    rw [max_eq_left h, one_pow, inv_one, pow_zero, inv_one, one_pow, mul_one]
    exact one_le_pow₀ one_le_two
  · have h1 : 1 < |x| := not_le.1 h
    obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near h1.le one_lt_two
    refine ⟨i + 1, hi2.le, ?_⟩
    have h2 : (0 : ℝ) < 2 ^ i := by positivity
    have h3 : (2 : ℝ) ^ i ≤ max 1 |x| := hi1.trans (le_max_right _ _)
    have h4 : (max 1 |x| ^ (A + 2))⁻¹ ≤ (((2 : ℝ) ^ i) ^ (A + 2))⁻¹ :=
      inv_anti₀ (pow_pos h2 _) (pow_le_pow_left₀ h2.le h3 _)
    refine h4.trans (le_of_eq ?_)
    have h5 : (2 : ℝ) * ((2 : ℝ) ^ (i + 1))⁻¹ = ((2 : ℝ) ^ i)⁻¹ := by
      rw [pow_succ, mul_inv]
      ring
    rw [← mul_pow, h5, inv_pow]

/-- **The sum over the shells.**  The entries are at most `X max(1, |m/16 + q_ν|)^{-(A+2)}`; the frequencies `q_ν` are
`1`-separated and of the form `r (Q + n·ξ)` with `n` in the box.  The result is the sum over `Λ = 2^i < 2^I` of
`Λ^{-A} b_Λ` and a tail `2^{-I}`. -/
theorem shell_sum {N : Type*} (s : Finset ℤ) (t : Finset N) (c : ℤ → ℂ) (e : N → ℂ) (q : N → ℝ) (Kn : ℤ → N → ℂ)
    {ξ : Fin d → ℝ} {r Q B X : ℝ} (A : ℕ) (hX : 0 ≤ X)
    (hsep : ∀ n ∈ t, ∀ n' ∈ t, n ≠ n' → 1 < |q n - q n'|)
    (hq : ∀ n ∈ t, ∃ v : Fin d → ℤ, progressionShiftBound v B ∧ q n = r * (Q + progressionShift v ξ))
    (hK : ∀ m ∈ s, ∀ n ∈ t, ‖Kn m n‖ ≤ X * (max 1 |(m : ℝ) / 16 + q n| ^ (A + 2))⁻¹)
    (hc : Summable fun m => ‖c m‖ ^ 2) (I : ℕ) :
    ‖∑ m ∈ s, ∑ n ∈ t, c m * e n * Kn m n‖ ≤
      10 * 2 ^ (A + 2) * X * Real.sqrt (∑ n ∈ t, ‖e n‖ ^ 2) *
        (∑ i ∈ range I, ((2 : ℝ) ^ i)⁻¹ ^ (A + 1) * Real.sqrt (wmass ξ r Q B (2 ^ i) c) +
          2 * ((2 : ℝ) ^ I)⁻¹ * Real.sqrt (∑' m, ‖c m‖ ^ 2)) := by
  -- the shell of an entry
  choose ish h1 h2 using fun x : ℝ => weight_shell A x
  obtain ⟨sh, hsh⟩ : ∃ sh : ℤ → N → ℕ, ∀ m n, sh m n = ish ((m : ℝ) / 16 + q n) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ m ∈ s, ∀ n ∈ t, sh m n < J := by
    obtain ⟨J, hJ⟩ := ((s ×ˢ t).image fun p => sh p.1 p.2).bddAbove
    exact ⟨J + 1, fun m hm n hn => Nat.lt_succ_of_le (hJ (mem_coe.2 (mem_image.2 ⟨(m, n), mem_product.2 ⟨hm, hn⟩, rfl⟩)))⟩
  obtain ⟨J', hJ'⟩ : ∃ J', J' = max I J := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.sqrt (∑ n ∈ t, ‖e n‖ ^ 2) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact Real.sqrt_nonneg _
  obtain ⟨T, hT⟩ : ∃ T, T = Real.sqrt (∑' m, ‖c m‖ ^ 2) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact Real.sqrt_nonneg _
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i, g i = ((2 : ℝ) ^ i)⁻¹ ^ (A + 1) * Real.sqrt (wmass ξ r Q B (2 ^ i) c) := ⟨_, fun _ => rfl⟩
  -- one shell
  have h3 : ∀ i, ∑ m ∈ s, ∑ n ∈ t, (if sh m n = i then ‖c m‖ * ‖e n‖ else 0) ≤
      10 * 2 ^ i * (Real.sqrt (wmass ξ r Q B (2 ^ i) c) * E) := by
    intro i
    have hΛ : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    have a1 : ∀ m n, sh m n = i → |(m : ℝ) / 16 + q n| ≤ 2 ^ i := fun m n h => by
      have a2 := h1 ((m : ℝ) / 16 + q n)
      rw [← hsh, h] at a2
      exact a2
    have a3 := schur s t (fun m n => sh m n = i) (fun m => ‖c m‖) (fun n => ‖e n‖) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) (c₁ := 3 * 2 ^ i) (c₂ := 33 * 2 ^ i)
      (fun m _ => le_trans (by
        exact Nat.cast_le.2 <| le_trans (le_of_eq (by congr)) (card_le_card (s := t.filter fun n => sh m n = i) (t := t.filter fun n => |(m : ℝ) / 16 + q n| ≤ 2 ^ i) fun n hn => mem_filter.2 ⟨(mem_filter.1 hn).1, a1 m n (mem_filter.1 hn).2⟩))
          (col_card t q hsep ((m : ℝ) / 16) hΛ))
      (fun n _ => le_trans (by
        exact Nat.cast_le.2 <| le_trans (le_of_eq (by congr)) (card_le_card (s := s.filter fun m => sh m n = i) (t := s.filter fun m : ℤ => |(m : ℝ) / 16 + q n| ≤ 2 ^ i) fun m hm => mem_filter.2 ⟨(mem_filter.1 hm).1, a1 m n (mem_filter.1 hm).2⟩))
          (row_card s (q n) hΛ)) (by positivity) (by positivity)
    refine (le_of_eq (sum_congr rfl fun m _ => sum_congr rfl fun n _ => by congr)).trans (a3.trans ?_)
    have a4 : ∑ m ∈ s.filter (fun m => ∃ n ∈ t, sh m n = i), ‖c m‖ ^ 2 ≤ wmass ξ r Q B (2 ^ i) c := by
      refine (le_of_eq (sum_congr (by congr) fun _ _ => rfl)).trans (win_part hc s (R := fun m => ∃ n ∈ t, sh m n = i) fun m _ hm => ?_)
      obtain ⟨n, hn, h⟩ := hm
      obtain ⟨v, hv, hqv⟩ := hq n hn
      exact ⟨v, hv, by rw [← hqv]; exact a1 m n h⟩
    have a5 : Real.sqrt (3 * 2 ^ i * (33 * 2 ^ i)) ≤ 10 * 2 ^ i := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have a6 : (0 : ℝ) ≤ (2 ^ i) ^ 2 := sq_nonneg _
      nlinarith
    rw [← hE]
    exact mul_le_mul a5 (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((le_of_eq (sum_congr (by congr) fun _ _ => rfl)).trans a4)) hE0)
      (mul_nonneg (Real.sqrt_nonneg _) hE0) (by positivity)
  -- all entries
  have h4 : ∀ m ∈ s, ∀ n ∈ t, ‖c m * e n * Kn m n‖ ≤ ∑ i ∈ range J',
      X * (2 ^ (A + 2) * ((2 : ℝ) ^ i)⁻¹ ^ (A + 2)) * (if sh m n = i then ‖c m‖ * ‖e n‖ else 0) := by
    intro m hm n hn
    have b1 : sh m n ∈ range J' := by
      rw [hJ', mem_range]
      exact (hJ m hm n hn).trans_le (le_max_right _ _)
    have b2 : ∑ i ∈ range J', X * (2 ^ (A + 2) * ((2 : ℝ) ^ i)⁻¹ ^ (A + 2)) * (if sh m n = i then ‖c m‖ * ‖e n‖ else 0) =
        X * (2 ^ (A + 2) * ((2 : ℝ) ^ sh m n)⁻¹ ^ (A + 2)) * (‖c m‖ * ‖e n‖) := by
      rw [sum_eq_single_of_mem (sh m n) b1]
      · rw [if_pos rfl]
      · intro i _ hi
        rw [if_neg (Ne.symm hi), mul_zero]
    rw [b2, norm_mul, norm_mul, mul_comm (‖c m‖ * ‖e n‖)]
    refine mul_le_mul_of_nonneg_right ((hK m hm n hn).trans (mul_le_mul_of_nonneg_left ?_ hX))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hsh]
    exact h2 _
  have h5 : ‖∑ m ∈ s, ∑ n ∈ t, c m * e n * Kn m n‖ ≤ ∑ i ∈ range J', 10 * 2 ^ (A + 2) * X * E * g i := by
    calc ‖∑ m ∈ s, ∑ n ∈ t, c m * e n * Kn m n‖ ≤ ∑ m ∈ s, ∑ n ∈ t, ‖c m * e n * Kn m n‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun m _ => norm_sum_le _ _)
      _ ≤ ∑ m ∈ s, ∑ n ∈ t, ∑ i ∈ range J',
            X * (2 ^ (A + 2) * ((2 : ℝ) ^ i)⁻¹ ^ (A + 2)) * (if sh m n = i then ‖c m‖ * ‖e n‖ else 0) :=
          sum_le_sum fun m hm => sum_le_sum fun n hn => h4 m hm n hn
      _ = ∑ i ∈ range J', X * (2 ^ (A + 2) * ((2 : ℝ) ^ i)⁻¹ ^ (A + 2)) *
            ∑ m ∈ s, ∑ n ∈ t, (if sh m n = i then ‖c m‖ * ‖e n‖ else 0) := by
          have c1 : ∀ m ∈ s, ∑ n ∈ t, ∑ i ∈ range J',
              X * (2 ^ (A + 2) * ((2 : ℝ) ^ i)⁻¹ ^ (A + 2)) * (if sh m n = i then ‖c m‖ * ‖e n‖ else 0) =
                ∑ i ∈ range J', ∑ n ∈ t,
                  X * (2 ^ (A + 2) * ((2 : ℝ) ^ i)⁻¹ ^ (A + 2)) * (if sh m n = i then ‖c m‖ * ‖e n‖ else 0) :=
            fun m _ => sum_comm
          rw [sum_congr rfl c1, sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun m _ => (mul_sum _ _ _).symm
      _ ≤ ∑ i ∈ range J', 10 * 2 ^ (A + 2) * X * E * g i := by
          refine sum_le_sum fun i _ => ?_
          have d1 : (0 : ℝ) < 2 ^ i := by positivity
          have d2 : 0 ≤ X * (2 ^ (A + 2) * ((2 : ℝ) ^ i)⁻¹ ^ (A + 2)) := by positivity
          refine (mul_le_mul_of_nonneg_left (h3 i) d2).trans (le_of_eq ?_)
          rw [hg, pow_succ (((2 : ℝ) ^ i)⁻¹) (A + 1)]
          have d3 : ((2 : ℝ) ^ i)⁻¹ * 2 ^ i = 1 := inv_mul_cancel₀ d1.ne'
          calc X * (2 ^ (A + 2) * (((2 : ℝ) ^ i)⁻¹ ^ (A + 1) * ((2 : ℝ) ^ i)⁻¹)) *
                (10 * 2 ^ i * (Real.sqrt (wmass ξ r Q B (2 ^ i) c) * E))
              = (((2 : ℝ) ^ i)⁻¹ * 2 ^ i) * (10 * 2 ^ (A + 2) * X * E *
                  (((2 : ℝ) ^ i)⁻¹ ^ (A + 1) * Real.sqrt (wmass ξ r Q B (2 ^ i) c))) := by ring
            _ = _ := by rw [d3, one_mul]
  -- the high shells
  have h6 : ∑ i ∈ range J', g i ≤ ∑ i ∈ range I, g i + 2 * ((2 : ℝ) ^ I)⁻¹ * T := by
    have hIJ : I ≤ J' := by
      rw [hJ']
      exact le_max_left _ _
    rw [← sum_range_add_sum_Ico g hIJ]
    refine add_le_add le_rfl ?_
    have k1 : ∀ i ∈ Finset.Ico I J', g i ≤ ((2 : ℝ) ^ I)⁻¹ * (1 / 2) ^ (i - I) * T := by
      intro i hi
      have hi' := (Finset.mem_Ico.1 hi).1
      have k2 : ((2 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have k3 : (0 : ℝ) ≤ ((2 : ℝ) ^ i)⁻¹ := by positivity
      have k4 : ((2 : ℝ) ^ i)⁻¹ ^ (A + 1) ≤ ((2 : ℝ) ^ i)⁻¹ := by
        rw [pow_succ]
        exact mul_le_of_le_one_left k3 (pow_le_one₀ k3 k2)
      have k5 : ((2 : ℝ) ^ i)⁻¹ = ((2 : ℝ) ^ I)⁻¹ * (1 / 2) ^ (i - I) := by
        have k6 : (2 : ℝ) ^ i = 2 ^ I * 2 ^ (i - I) := by rw [← pow_add, Nat.add_sub_cancel' hi']
        rw [k6, mul_inv, one_div, inv_pow]
      rw [hg, hT, ← k5]
      exact mul_le_mul k4 (Real.sqrt_le_sqrt (wmass_le hc)) (Real.sqrt_nonneg _) k3
    refine (sum_le_sum k1).trans ?_
    rw [← sum_mul, ← mul_sum, sum_Ico_eq_sum_range]
    have k7 : ∑ i ∈ range (J' - I), ((1 : ℝ) / 2) ^ (I + i - I) ≤ 2 := by
      have k8 : ∑ i ∈ range (J' - I), ((1 : ℝ) / 2) ^ (I + i - I) = ∑ i ∈ range (J' - I), ((1 : ℝ) / 2) ^ i :=
        sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
      rw [k8]
      exact sum_geometric_two_le _
    have k9 : (0 : ℝ) ≤ ((2 : ℝ) ^ I)⁻¹ := by positivity
    calc ((2 : ℝ) ^ I)⁻¹ * (∑ i ∈ range (J' - I), ((1 : ℝ) / 2) ^ (I + i - I)) * T ≤ ((2 : ℝ) ^ I)⁻¹ * 2 * T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k7 k9) hT0
      _ = 2 * ((2 : ℝ) ^ I)⁻¹ * T := by ring
  have h7 : ∑ i ∈ range I, ((2 : ℝ) ^ i)⁻¹ ^ (A + 1) * Real.sqrt (wmass ξ r Q B (2 ^ i) c) = ∑ i ∈ range I, g i :=
    sum_congr rfl fun i _ => (hg i).symm
  rw [← hE, ← hT, h7]
  refine h5.trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h6 (by positivity)

/-! ### The side function -/

/-- The Fourier coefficients of the side function on the box of length sixteen. -/
def cS16 (σ : ℝ → ℂ) (m : ℤ) : ℂ := ∫ x, σ x * ep (-((m : ℝ) / 16) * x)

/-- The hypotheses on the side function `σ(u) = S'(x_* + r u)`: square integrable, supported in `[θ, θ + 1)`. -/
structure SideF (σ : ℝ → ℂ) (θ : ℝ) : Prop where
  lo : -1 ≤ θ
  hi : θ ≤ 0
  van : ∀ y, y ∉ Set.Ico θ (θ + 1) → σ y = 0
  mem : MemLp σ 2 (volume : Measure ℝ)

variable {σ : ℝ → ℂ} {θ : ℝ}

/-- **Parseval** for the side function. -/
theorem side_parseval (H : SideF σ θ) : HasSum (fun m : ℤ => ‖cS16 σ m‖ ^ 2) (16 * ∫ y, ‖σ y‖ ^ 2) := by
  have hsub : ∀ y, y ∉ Set.Ioc (-8 : ℝ) 8 → σ y = 0 := fun y hy => H.van y fun h =>
    hy ⟨by linarith [h.1, H.lo], by linarith [h.2, H.hi]⟩
  have h1 := Separate.parseval_box (H.mem.mono_measure (Measure.restrict_le_self (s := Set.Ioc (-8 : ℝ) 8)))
  have h2 : ∫ y in Set.Ioc (-8 : ℝ) 8, ‖σ y‖ ^ 2 = ∫ y, ‖σ y‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hsub y hy, norm_zero, zero_pow two_ne_zero]
  rw [h2] at h1
  refine h1.congr_fun fun m => ?_
  have h3 : ∫ y in Set.Ioc (-8 : ℝ) 8, σ y * ep (-((m : ℝ) / 16) * y) = cS16 σ m :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hsub y hy, zero_mul]
  rw [h3]

/-- The finite Fourier sum. -/
def sm (σ : ℝ → ℂ) (s : Finset ℤ) (y : ℝ) : ℂ := ∑ m ∈ s, 1 / 16 * cS16 σ m * ep ((m : ℝ) / 16 * y)

theorem sm_cont (s : Finset ℤ) : Continuous (sm σ s) := by
  unfold sm
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (ep_continuous.comp (continuous_const.mul continuous_id))

/-- **Finite Fourier sums approximate the side function on `[-1, 1]`.** -/
theorem approx1 (H : SideF σ θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℤ, ∫ y in Set.Icc (-1 : ℝ) 1, ‖σ y - sm σ s y‖ ^ 2 ≤ ε := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℂ, ∀ y, Z y = σ (y + θ) := ⟨_, fun _ => rfl⟩
  have hZf : Z = fun y => σ (y + θ) := funext hZ
  have h0 : ∀ y, y ∉ Set.Ico (0 : ℝ) 1 → Z y = 0 := fun y hy => by
    rw [hZ]
    exact H.van _ fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  have hZm : MemLp Z 2 (volume : Measure ℝ) := by
    rw [hZf]
    exact H.mem.comp_measurePreserving (measurePreserving_add_right volume θ)
  obtain ⟨s, hs⟩ := Separate.approx16 h0 hZm hε
  refine ⟨s, ?_⟩
  -- the coefficients of the translate
  have h1 : ∀ m : ℤ, ∫ x, Z x * ep (-((m : ℝ) / 16) * x) = ep ((m : ℝ) / 16 * θ) * cS16 σ m := by
    intro m
    unfold cS16
    rw [← integral_const_mul,
      ← integral_add_right_eq_self (fun x => ep ((m : ℝ) / 16 * θ) * (σ x * ep (-((m : ℝ) / 16) * x))) θ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show Z x * ep (-((m : ℝ) / 16) * x) = ep ((m : ℝ) / 16 * θ) * (σ (x + θ) * ep (-((m : ℝ) / 16) * (x + θ)))
    have e : ep (-((m : ℝ) / 16) * x) = ep ((m : ℝ) / 16 * θ) * ep (-((m : ℝ) / 16) * (x + θ)) := by
      rw [← ep_add]
      congr 1
      ring
    rw [hZ, e]
    ring
  have h2 : ∀ y, Z y - ∑ m ∈ s, 1 / 16 * (∫ x, Z x * ep (-((m : ℝ) / 16) * x)) * ep ((m : ℝ) / 16 * y) =
      σ (y + θ) - sm σ s (y + θ) := by
    intro y
    unfold sm
    rw [hZ]
    refine congrArg _ (sum_congr rfl fun m _ => ?_)
    have e : ep ((m : ℝ) / 16 * (y + θ)) = ep ((m : ℝ) / 16 * θ) * ep ((m : ℝ) / 16 * y) := by
      rw [← ep_add]
      congr 1
      ring
    rw [h1, e]
    ring
  have h3 : ∫ y in Set.Ioc (-8 : ℝ) 8, ‖σ (y + θ) - sm σ s (y + θ)‖ ^ 2 ≤ ε := by
    refine le_trans (le_of_eq ?_) hs
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      show ‖σ (y + θ) - sm σ s (y + θ)‖ ^ 2 = _
      rw [← h2 y])
  -- translate back and restrict
  have hmem : MemLp (fun y => σ y - sm σ s y) 2 ((volume : Measure ℝ).restrict (Set.Ioc (-8 + θ) (8 + θ))) := by
    refine (H.mem.mono_measure Measure.restrict_le_self).sub ?_
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (-8 + θ) (8 + θ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine MemLp.of_bound (sm_cont s).aestronglyMeasurable (∑ m ∈ s, ‖1 / 16 * cS16 σ m‖)
      (Filter.Eventually.of_forall fun y => ?_)
    unfold sm
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    rw [norm_mul, ep_norm, mul_one]
  have h4 : ∫ y in Set.Ioc (-8 : ℝ) 8, ‖σ (y + θ) - sm σ s (y + θ)‖ ^ 2 =
      ∫ y in Set.Ioc (-8 + θ) (8 + θ), ‖σ y - sm σ s y‖ ^ 2 := by
    have e1 : ∀ y, (Set.Ioc (-8 : ℝ) 8).indicator (fun y => ‖σ (y + θ) - sm σ s (y + θ)‖ ^ 2) y =
        (Set.Ioc (-8 + θ) (8 + θ)).indicator (fun y => ‖σ y - sm σ s y‖ ^ 2) (y + θ) := by
      intro y
      by_cases hy : y ∈ Set.Ioc (-8 : ℝ) 8
      · have hy' : y + θ ∈ Set.Ioc (-8 + θ) (8 + θ) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      · have hy' : y + θ ∉ Set.Ioc (-8 + θ) (8 + θ) := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      integral_congr_ae (Filter.Eventually.of_forall e1),
      integral_add_right_eq_self (fun y => (Set.Ioc (-8 + θ) (8 + θ)).indicator (fun y => ‖σ y - sm σ s y‖ ^ 2) y) θ]
  rw [h4] at h3
  refine le_trans (setIntegral_mono_set hmem.norm.integrable_sq (Filter.Eventually.of_forall fun y => sq_nonneg _)
    (Filter.Eventually.of_forall ?_)) h3
  intro y hy
  exact ⟨by linarith [hy.1, H.hi], by linarith [hy.2, H.lo]⟩

/-! ### The pairing with one pair of frequencies -/

variable {L : ℕ} {D : ℝ} {W : ℝ → ℝ → ℂ}

/-- The pairing of `σ` with `e(q u + β t)`, in the variable `u` of the side role `l`. -/
def JJ (W : ℝ → ℝ → ℂ) (l : Fin 4) (σ : ℝ → ℂ) (q β : ℝ) : ℂ :=
  ∫ t, ∫ u, W (u - (l.val : ℝ) * t) t * σ u * (ep (q * u) * ep (β * t))

/-- The kernel is supported where all four coordinates stay in `[-1, 1]`. -/
def Supp4 (W : ℝ → ℝ → ℂ) : Prop := ∀ (j : Fin 4) (u t : ℝ), 1 < |u| → W (u - (j.val : ℝ) * t) t = 0

theorem ker_le (H : Ker' L D W) (h t : ℝ) : ‖W h t‖ ≤ D := by
  have h1 := H.dh 0 (Nat.zero_le L) h t
  rwa [iteratedDeriv_zero] at h1

/-- An integral against a bounded function. -/
theorem JJ_bd (H : Ker' L D W) (hS : Supp4 W) (l : Fin 4) {η : ℝ → ℂ} (hη : IntegrableOn η (Set.Icc (-1) 1))
    {m : ℝ → ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B) (hm : ∀ t u, |t| ≤ 1 → |u| ≤ 1 → ‖m t u‖ ≤ B) :
    ‖∫ t, ∫ u, W (u - (l.val : ℝ) * t) t * η u * m t u‖ ≤ 2 * (D * B * ∫ u in Set.Icc (-1 : ℝ) 1, ‖η u‖) := by
  refine cpt_bd (fun t ht => ?_) fun t ht => ?_
  · have e : ∀ u, W (u - (l.val : ℝ) * t) t * η u * m t u = 0 := fun u => by rw [H.suppt _ t ht, zero_mul, zero_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_zero]
  · have h1 : ∫ u in Set.Icc (-1 : ℝ) 1, W (u - (l.val : ℝ) * t) t * η u * m t u =
        ∫ u, W (u - (l.val : ℝ) * t) t * η u * m t u :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
        rw [hS l u t (not_le.1 fun h => hu (abs_le.1 h)), zero_mul, zero_mul]
    rw [← h1, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hη.norm.const_mul (D * B)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [norm_mul, norm_mul]
    have hD := H.D0
    calc ‖W (u - (l.val : ℝ) * t) t‖ * ‖η u‖ * ‖m t u‖ ≤ D * ‖η u‖ * B :=
          mul_le_mul (mul_le_mul_of_nonneg_right (ker_le H _ _) (norm_nonneg _)) (hm t u ht (abs_le.2 hu)) (norm_nonneg _)
            (mul_nonneg hD (norm_nonneg _))
      _ = D * B * ‖η u‖ := by ring

/-- The continuous factor of the pairing. -/
theorem JJ_inner_int (H : Ker' L D W) (hS : Supp4 W) (l : Fin 4) {η : ℝ → ℂ} (hη : Integrable η) (q β t : ℝ) :
    Integrable fun u => W (u - (l.val : ℝ) * t) t * η u * (ep (q * u) * ep (β * t)) := by
  have hc : Continuous fun u => W (u - (l.val : ℝ) * t) t * (ep (q * u) * ep (β * t)) :=
    (H.cont.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).mul
      ((ep_continuous.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have h1 := hη.bdd_mul (c := D) hc.aestronglyMeasurable (Filter.Eventually.of_forall fun u => by
    rw [norm_mul, norm_mul, ep_norm, ep_norm, mul_one, mul_one]
    exact ker_le H _ _)
  refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
  show W (u - (l.val : ℝ) * t) t * (ep (q * u) * ep (β * t)) * η u =
    W (u - (l.val : ℝ) * t) t * η u * (ep (q * u) * ep (β * t))
  ring

/-- The pairing as an absolutely convergent double integral. -/
theorem JJ_prod_int (H : Ker' L D W) (l : Fin 4) {η : ℝ → ℂ} (hη : Integrable η) (q β : ℝ) :
    Integrable (fun p : ℝ × ℝ => W (p.2 - (l.val : ℝ) * p.1) p.1 * η p.2 * (ep (q * p.2) * ep (β * p.1)))
      ((volume : Measure ℝ).prod volume) := by
  have hI : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun _ => (1 : ℂ)) (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have h0 := hI.mul_prod hη
  have hc : Continuous fun p : ℝ × ℝ => W (p.2 - (l.val : ℝ) * p.1) p.1 * (ep (q * p.2) * ep (β * p.1)) :=
    (H.cont.comp ((continuous_snd.sub (continuous_const.mul continuous_fst)).prodMk continuous_fst)).mul
      ((ep_continuous.comp (continuous_const.mul continuous_snd)).mul
        (ep_continuous.comp (continuous_const.mul continuous_fst)))
  have h1 := h0.bdd_mul (c := D) hc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
    rw [norm_mul, norm_mul, ep_norm, ep_norm, mul_one, mul_one]
    exact ker_le H _ _)
  refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
  show W (p.2 - (l.val : ℝ) * p.1) p.1 * (ep (q * p.2) * ep (β * p.1)) *
      ((Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℂ)) p.1 * η p.2) =
    W (p.2 - (l.val : ℝ) * p.1) p.1 * η p.2 * (ep (q * p.2) * ep (β * p.1))
  by_cases h : p.1 ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem h]
    ring
  · rw [H.suppt _ _ (not_le.1 fun h' => h (abs_le.1 h')), zero_mul, zero_mul, zero_mul, zero_mul]

/-- The outer integrand of the pairing is integrable. -/
theorem JJ_outer_int (H : Ker' L D W) (l : Fin 4) {η : ℝ → ℂ} (hη : Integrable η) (q β : ℝ) :
    Integrable fun t => ∫ u, W (u - (l.val : ℝ) * t) t * η u * (ep (q * u) * ep (β * t)) :=
  (JJ_prod_int H l hη q β).integral_prod_left

theorem SideF.int (H : SideF σ θ) : Integrable σ := by
  have h1 : IntegrableOn σ (Set.Ico θ (θ + 1)) := by
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ico θ (θ + 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
    exact (H.mem.mono_measure Measure.restrict_le_self).integrable one_le_two
  refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h1
  by_contra h
  exact hy (H.van y h)

/-- **(J1) Lipschitz dependence on the frequencies.** -/
theorem JJ_lip (H : Ker' L D W) (hS : Supp4 W) (l : Fin 4) (hσ : SideF σ θ) (q β q' β' : ℝ) :
    ‖JJ W l σ q β - JJ W l σ q' β'‖ ≤
      2 * (D * (2 * π * (|q - q'| + |β - β'|)) * ∫ u in Set.Icc (-1 : ℝ) 1, ‖σ u‖) := by
  have hi := hσ.int
  have h1 : JJ W l σ q β - JJ W l σ q' β' =
      ∫ t, ∫ u, W (u - (l.val : ℝ) * t) t * σ u * (ep (q * u) * ep (β * t) - ep (q' * u) * ep (β' * t)) := by
    unfold JJ
    rw [← integral_sub (JJ_outer_int H l hi q β) (JJ_outer_int H l hi q' β')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show (∫ u, W (u - (l.val : ℝ) * t) t * σ u * (ep (q * u) * ep (β * t))) -
      (∫ u, W (u - (l.val : ℝ) * t) t * σ u * (ep (q' * u) * ep (β' * t))) = _
    rw [← integral_sub (JJ_inner_int H hS l hi q β t) (JJ_inner_int H hS l hi q' β' t)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => (mul_sub _ _ _).symm)
  rw [h1]
  refine JJ_bd H hS l hi.integrableOn (by positivity) fun t u ht hu => ?_
  rw [← ep_add, ← ep_add]
  refine (ep_lipschitz _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le)
  have e : q * u + β * t - (q' * u + β' * t) = (q - q') * u + (β - β') * t := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu) (mul_le_of_le_one_right (abs_nonneg _) ht)

/-- **The transform in the anchor `l`**: a pure exponential in the side role. -/
theorem anc_form (H : Ker' L D W) (l : Fin 4) (ω β : ℝ) :
    ∫ t, ∫ u, W (u - (l.val : ℝ) * t) t * (ep (ω * u) * ep (β * t)) = FW W ω (β + (l.val : ℝ) * ω) := by
  unfold FW
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show (∫ u, W (u - (l.val : ℝ) * t) t * (ep (ω * u) * ep (β * t))) =
    (∫ h, W h t * ep (ω * h)) * ep ((β + (l.val : ℝ) * ω) * t)
  rw [← integral_mul_const, ← integral_sub_right_eq_self
    (fun h => W h t * ep (ω * h) * ep ((β + (l.val : ℝ) * ω) * t)) ((l.val : ℝ) * t)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show W (u - (l.val : ℝ) * t) t * (ep (ω * u) * ep (β * t)) =
    W (u - (l.val : ℝ) * t) t * ep (ω * (u - (l.val : ℝ) * t)) * ep ((β + (l.val : ℝ) * ω) * t)
  rw [mul_assoc, ← ep_add, ← ep_add]
  congr 2
  ring

/-- The size `max(1, |β|)`. -/
def nu1 (β : ℝ) : ℝ := max 1 |β|

theorem one_le_nu1 (β : ℝ) : 1 ≤ nu1 β := le_max_left _ _

/-- The factor `μ ν^{-L₁}` of (32), with its constant. -/
def X3 (L₁ A : ℕ) (D β : ℝ) : ℝ := cK (L₁ + (A + 2)) D * 4 ^ L₁ * (min 1 |β| / nu1 β ^ L₁)

theorem X3_nonneg {L₁ A : ℕ} (hD : 0 ≤ D) (β : ℝ) : 0 ≤ X3 L₁ A D β := by
  unfold X3
  have h1 := cK_nonneg (L := L₁ + (A + 2)) hD
  have h2 : 0 < nu1 β := zero_lt_one.trans_le (one_le_nu1 β)
  have h3 : 0 ≤ min 1 |β| := le_min zero_le_one (abs_nonneg _)
  positivity

/-- **The matrix entries** decay in the horizontal frequency and carry the factor `μ ν^{-L₁}`. -/
theorem anc_bound {L₁ A : ℕ} (H : Ker (L₁ + (A + 2)) D W) (l : Fin 4) (ω β : ℝ) :
    ‖FW W ω (β + (l.val : ℝ) * ω)‖ ≤ X3 L₁ A D β * (max 1 |ω| ^ (A + 2))⁻¹ := by
  have h1 := fw_bound H l ω (β + (l.val : ℝ) * ω)
  rw [add_sub_cancel_right] at h1
  have hl : (l.val : ℝ) ≤ 3 := by
    have : l.val ≤ 3 := Nat.lt_succ_iff.1 l.isLt
    exact_mod_cast this
  have hl0 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
  obtain ⟨n, hn⟩ : ∃ n, n = nu ω (β + (l.val : ℝ) * ω) := ⟨_, rfl⟩
  rw [← hn] at h1
  have n1 : max 1 |ω| ≤ n := by
    rw [hn]
    unfold nu
    exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have n2 : nu1 β ≤ 4 * n := by
    have m1 : 1 ≤ n := (le_max_left _ _).trans n1
    have m2 : |ω| ≤ n := (le_max_right _ _).trans n1
    have m3 : |β + (l.val : ℝ) * ω| ≤ n := by
      rw [hn]
      unfold nu
      exact (le_max_right _ _).trans (le_max_right _ _)
    unfold nu1
    refine max_le (by linarith) ?_
    have e : β = (β + (l.val : ℝ) * ω) + -((l.val : ℝ) * ω) := by ring
    calc |β| = |(β + (l.val : ℝ) * ω) + -((l.val : ℝ) * ω)| := by rw [← e]
      _ ≤ |β + (l.val : ℝ) * ω| + |-((l.val : ℝ) * ω)| := abs_add_le _ _
      _ ≤ n + 3 * n := by
          rw [abs_neg, abs_mul, abs_of_nonneg hl0]
          exact add_le_add m3 (mul_le_mul hl m2 (abs_nonneg _) (by norm_num))
      _ = 4 * n := by ring
  have hν : 0 < nu1 β := zero_lt_one.trans_le (one_le_nu1 β)
  have hω : (0 : ℝ) < max 1 |ω| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 : nu1 β ^ L₁ * max 1 |ω| ^ (A + 2) ≤ 4 ^ L₁ * n ^ (L₁ + (A + 2)) := by
    calc nu1 β ^ L₁ * max 1 |ω| ^ (A + 2) ≤ (4 * n) ^ L₁ * n ^ (A + 2) :=
          mul_le_mul (pow_le_pow_left₀ hν.le n2 _) (pow_le_pow_left₀ hω.le n1 _) (pow_pos hω _).le
            (pow_nonneg (hν.le.trans n2) _)
      _ = 4 ^ L₁ * n ^ (L₁ + (A + 2)) := by
          rw [mul_pow, pow_add n L₁]
          ring
  have h3 : ‖FW W ω (β + (l.val : ℝ) * ω)‖ * (nu1 β ^ L₁ * max 1 |ω| ^ (A + 2)) ≤
      cK (L₁ + (A + 2)) D * 4 ^ L₁ * min 1 |β| := by
    calc _ ≤ ‖FW W ω (β + (l.val : ℝ) * ω)‖ * (4 ^ L₁ * n ^ (L₁ + (A + 2))) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 4 ^ L₁ * (n ^ (L₁ + (A + 2)) * ‖FW W ω (β + (l.val : ℝ) * ω)‖) := by ring
      _ ≤ 4 ^ L₁ * (cK (L₁ + (A + 2)) D * min 1 |β|) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hpos : 0 < nu1 β ^ L₁ * max 1 |ω| ^ (A + 2) := mul_pos (pow_pos hν _) (pow_pos hω _)
  have h4 := (le_div_iff₀ hpos).2 h3
  refine h4.trans (le_of_eq ?_)
  unfold X3
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

/-- **(J2) The pairing as a limit of finite sums over the Fourier coefficients**, uniformly in the frequencies. -/
theorem JJ_approx (H : Ker' L D W) (hS : Supp4 W) (l : Fin 4) (hσ : SideF σ θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℤ, ∀ q β, ‖JJ W l σ q β - ∑ m ∈ s, 1 / 16 * cS16 σ m *
      FW W ((m : ℝ) / 16 + q) (β + (l.val : ℝ) * ((m : ℝ) / 16 + q))‖ ≤ ε := by
  have hD := H.D0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (ε / (4 * (D + 1))) ^ 2 := ⟨_, rfl⟩
  have hD1 : 0 < 4 * (D + 1) := by linarith
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact pow_pos (div_pos hε hD1) 2
  obtain ⟨s, hs⟩ := approx1 hσ hδ0
  refine ⟨s, fun q β => ?_⟩
  have hi := hσ.int
  -- the finite sum is the pairing with the finite Fourier sum
  have hterm : ∀ m : ℤ, ∀ t, ∫ u, W (u - (l.val : ℝ) * t) t * (ep (((m : ℝ) / 16 + q) * u) * ep (β * t)) =
      ∫ u, W (u - (l.val : ℝ) * t) t * ep ((m : ℝ) / 16 * u) * (ep (q * u) * ep (β * t)) := by
    intro m t
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show W (u - (l.val : ℝ) * t) t * (ep (((m : ℝ) / 16 + q) * u) * ep (β * t)) = _
    rw [add_mul, ep_add]
    ring
  -- cut the finite sum to `[-1, 1]`
  obtain ⟨η, hη⟩ : ∃ η : ℝ → ℂ, ∀ u, η u = (Set.Icc (-1 : ℝ) 1).indicator (sm σ s) u := ⟨_, fun _ => rfl⟩
  have hηi : Integrable η := by
    rw [show η = (Set.Icc (-1 : ℝ) 1).indicator (sm σ s) from funext hη]
    exact (integrable_indicator_iff measurableSet_Icc).2 ((sm_cont s).continuousOn.integrableOn_compact isCompact_Icc)
  have hcut : ∀ t u, W (u - (l.val : ℝ) * t) t * η u = W (u - (l.val : ℝ) * t) t * sm σ s u := by
    intro t u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [hη, Set.indicator_of_mem hu]
    · rw [hS l u t (not_le.1 fun h => hu (abs_le.1 h)), zero_mul, zero_mul]
  have h1 : ∑ m ∈ s, 1 / 16 * cS16 σ m * FW W ((m : ℝ) / 16 + q) (β + (l.val : ℝ) * ((m : ℝ) / 16 + q)) =
      ∫ t, ∫ u, W (u - (l.val : ℝ) * t) t * η u * (ep (q * u) * ep (β * t)) := by
    -- one exponential, cut to `[-1, 1]`
    have c1 : ∀ m : ℤ, Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun u => ep ((m : ℝ) / 16 * u)) := fun m =>
      (integrable_indicator_iff measurableSet_Icc).2
        ((ep_continuous.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact isCompact_Icc)
    have c2 : ∀ m : ℤ, FW W ((m : ℝ) / 16 + q) (β + (l.val : ℝ) * ((m : ℝ) / 16 + q)) =
        ∫ t, ∫ u, W (u - (l.val : ℝ) * t) t * (Set.Icc (-1 : ℝ) 1).indicator (fun u => ep ((m : ℝ) / 16 * u)) u *
          (ep (q * u) * ep (β * t)) := by
      intro m
      rw [← anc_form H l]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      refine (hterm m t).trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
      show W (u - (l.val : ℝ) * t) t * ep ((m : ℝ) / 16 * u) * (ep (q * u) * ep (β * t)) = _
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · beta_reduce
        rw [Set.indicator_of_mem hu]
      · beta_reduce
        rw [hS l u t (not_le.1 fun h => hu (abs_le.1 h)), zero_mul, zero_mul, zero_mul, zero_mul]
    have c3 : ∀ t u, W (u - (l.val : ℝ) * t) t * η u * (ep (q * u) * ep (β * t)) =
        ∑ m ∈ s, 1 / 16 * cS16 σ m * (W (u - (l.val : ℝ) * t) t *
          (Set.Icc (-1 : ℝ) 1).indicator (fun u => ep ((m : ℝ) / 16 * u)) u * (ep (q * u) * ep (β * t))) := by
      intro t u
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · rw [hcut]
        unfold sm
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun m _ => ?_
        rw [Set.indicator_of_mem hu]
        ring
      · have e0 := hS l u t (not_le.1 fun h => hu (abs_le.1 h))
        rw [e0, zero_mul, zero_mul]
        refine (sum_eq_zero fun m _ => ?_).symm
        rw [zero_mul, zero_mul, mul_zero]
    have c4 : ∀ t, ∫ u, W (u - (l.val : ℝ) * t) t * η u * (ep (q * u) * ep (β * t)) =
        ∑ m ∈ s, 1 / 16 * cS16 σ m * ∫ u, W (u - (l.val : ℝ) * t) t *
          (Set.Icc (-1 : ℝ) 1).indicator (fun u => ep ((m : ℝ) / 16 * u)) u * (ep (q * u) * ep (β * t)) := by
      intro t
      rw [integral_congr_ae (Filter.Eventually.of_forall (c3 t)),
        integral_finsetSum _ fun m _ => (JJ_inner_int H hS l (c1 m) q β t).const_mul _]
      exact sum_congr rfl fun m _ => integral_const_mul _ _
    rw [integral_congr_ae (Filter.Eventually.of_forall c4),
      integral_finsetSum _ fun m _ => (JJ_outer_int H l (c1 m) q β).const_mul _]
    refine sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, ← c2]
  -- the difference
  have h2 : JJ W l σ q β - ∑ m ∈ s, 1 / 16 * cS16 σ m *
      FW W ((m : ℝ) / 16 + q) (β + (l.val : ℝ) * ((m : ℝ) / 16 + q)) =
        ∫ t, ∫ u, W (u - (l.val : ℝ) * t) t * (σ u - η u) * (ep (q * u) * ep (β * t)) := by
    rw [h1]
    unfold JJ
    rw [← integral_sub (JJ_outer_int H l hi q β) (JJ_outer_int H l hηi q β)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show (∫ u, W (u - (l.val : ℝ) * t) t * σ u * (ep (q * u) * ep (β * t))) -
      (∫ u, W (u - (l.val : ℝ) * t) t * η u * (ep (q * u) * ep (β * t))) = _
    rw [← integral_sub (JJ_inner_int H hS l hi q β t) (JJ_inner_int H hS l hηi q β t)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show W (u - (l.val : ℝ) * t) t * σ u * (ep (q * u) * ep (β * t)) -
      W (u - (l.val : ℝ) * t) t * η u * (ep (q * u) * ep (β * t)) = _
    ring
  rw [h2]
  have h3 := JJ_bd H hS l (η := fun u => σ u - η u) (hi.sub hηi).integrableOn (B := 1)
    (m := fun t u => ep (q * u) * ep (β * t)) zero_le_one fun t u _ _ => by
      rw [norm_mul, ep_norm, ep_norm, one_mul]
  refine h3.trans ?_
  -- the `L¹` norm by the `L²` norm
  have h4 : ∫ u in Set.Icc (-1 : ℝ) 1, ‖σ u - η u‖ ≤ 2 * (ε / (4 * (D + 1))) := by
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = ε / (4 * (D + 1)) := ⟨_, rfl⟩
    have hκ0 : 0 < κ := by
      rw [hκ]
      exact div_pos hε hD1
    rw [← hκ] at hδ ⊢
    have k0 : ∀ u ∈ Set.Icc (-1 : ℝ) 1, η u = sm σ s u := fun u hu => by rw [hη, Set.indicator_of_mem hu]
    have k1 : IntegrableOn (fun u => ‖σ u - sm σ s u‖ ^ 2) (Set.Icc (-1 : ℝ) 1) := by
      have a1 : MemLp (sm σ s) 2 ((volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) := by
        haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
        refine MemLp.of_bound (sm_cont s).aestronglyMeasurable (∑ m ∈ s, ‖1 / 16 * cS16 σ m‖)
          (Filter.Eventually.of_forall fun y => ?_)
        unfold sm
        refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
        rw [norm_mul, ep_norm, mul_one]
      exact ((hσ.mem.mono_measure Measure.restrict_le_self).sub a1).norm.integrable_sq
    have k2 : IntegrableOn (fun _ : ℝ => κ / 2) (Set.Icc (-1 : ℝ) 1) :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have k3 : (volume : Measure ℝ).real (Set.Icc (-1 : ℝ) 1) = 2 := by
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    calc ∫ u in Set.Icc (-1 : ℝ) 1, ‖σ u - η u‖
        ≤ ∫ u in Set.Icc (-1 : ℝ) 1, (1 / (2 * κ) * ‖σ u - sm σ s u‖ ^ 2 + κ / 2) := by
          refine setIntegral_mono_on (hi.sub hηi).norm.integrableOn ((k1.const_mul _).add k2) measurableSet_Icc
            fun u hu => ?_
          rw [k0 u hu]
          obtain ⟨x, hx⟩ : ∃ x, x = ‖σ u - sm σ s u‖ := ⟨_, rfl⟩
          rw [← hx]
          have k3' : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ0.ne'
          have k4 : 1 / (2 * κ) * x ^ 2 + κ / 2 - x = (x - κ) ^ 2 / (2 * κ) := by
            linear_combination (x - κ / 2) * k3'
          have k5 : 0 ≤ (x - κ) ^ 2 / (2 * κ) := div_nonneg (sq_nonneg _) (by linarith)
          linarith
      _ = 1 / (2 * κ) * (∫ u in Set.Icc (-1 : ℝ) 1, ‖σ u - sm σ s u‖ ^ 2) + 2 * (κ / 2) := by
          rw [integral_add (k1.const_mul _) k2, integral_const_mul, setIntegral_const, k3, smul_eq_mul]
      _ ≤ 1 / (2 * κ) * κ ^ 2 + 2 * (κ / 2) := by
          rw [← hδ]
          exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl
      _ ≤ 2 * κ := by
          have k3' : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ0.ne'
          have k6 : 1 / (2 * κ) * κ ^ 2 = κ / 2 := by
            linear_combination (κ / 2) * k3'
          rw [k6]
          linarith
  calc 2 * (D * 1 * ∫ u in Set.Icc (-1 : ℝ) 1, ‖σ u - η u‖) ≤ 2 * (D * 1 * (2 * (ε / (4 * (D + 1))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by linarith)) zero_le_two
    _ = ε * (D / (D + 1)) := by
        rw [← div_div]
        ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith)) hε.le
    _ = ε := mul_one ε

end

end TrilinearHilbert.Manuscript.Freq

/-!
# Equation (32): the frequency test for three core roles and one side role (pp. 80-81)

* `JJ_main` — the pairing with a `1`-separated horizontal sequence, summed over the shells;
* `JJ_single` — one pair of frequencies;
* `frmS`, `side_expand` — the local form with a side function and its expansion;
* `Ref3` — a reference for the second frequency, chosen from the shift box only;
* **`test_three`** — equation (32);
* `test_none3` — without a reference the form is an error;
* `avg_shell` — the average over the fresh offset and Cauchy-Schwarz.
-/

namespace TrilinearHilbert.Manuscript.Freq

open MeasureTheory Finset
open Chart
open Weyl (ep_continuous ep_lipschitz)
open scoped Classical Real

noncomputable section

variable {d k : ℕ} {W : ℝ → ℝ → ℂ} {D : ℝ} {L₁ A : ℕ} {σ : ℝ → ℂ} {θ : ℝ}

/-- The total size `(∑_m |Ŝ(m)|²)^{1/2}` of the side function. -/
def sT (σ : ℝ → ℂ) : ℝ := Real.sqrt (∑' m : ℤ, ‖cS16 σ m‖ ^ 2)

theorem sT_nonneg : 0 ≤ sT σ := Real.sqrt_nonneg _

theorem sT_eq (hσ : SideF σ θ) : sT σ = 4 * Real.sqrt (∫ y, ‖σ y‖ ^ 2) := by
  unfold sT
  rw [(side_parseval hσ).tsum_eq, Real.sqrt_mul (by norm_num)]
  congr 1
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The sum over the shells in (32). -/
def shS (ξ : Fin d → ℝ) (r Q B : ℝ) (A I : ℕ) (σ : ℝ → ℂ) : ℝ :=
  ∑ i ∈ range I, ((2 : ℝ) ^ i)⁻¹ ^ (A + 1) * Real.sqrt (wmass ξ r Q B (2 ^ i) (cS16 σ)) + 2 * ((2 : ℝ) ^ I)⁻¹ * sT σ

theorem shS_nonneg {ξ : Fin d → ℝ} {r Q B : ℝ} {I : ℕ} : 0 ≤ shS ξ r Q B A I σ := by
  unfold shS
  have h := sT_nonneg (σ := σ)
  positivity

/-- **The remaining matrix**, for one second frequency. -/
theorem JJ_main (H : Ker (L₁ + (A + 2)) D W) (hS : Supp4 W) (l : Fin 4) (hσ : SideF σ θ) {N : Type*} (t : Finset N)
    (e : N → ℂ) (q : N → ℝ) {ξ : Fin d → ℝ} {r Q B : ℝ} (hsep : ∀ n ∈ t, ∀ n' ∈ t, n ≠ n' → 1 < |q n - q n'|)
    (hq : ∀ n ∈ t, ∃ v : Fin d → ℤ, progressionShiftBound v B ∧ q n = r * (Q + progressionShift v ξ)) (β : ℝ) (I : ℕ) :
    ‖∑ n ∈ t, e n * JJ W l σ (q n) β‖ ≤
      10 * 2 ^ (A + 2) * X3 L₁ A D β * Real.sqrt (∑ n ∈ t, ‖e n‖ ^ 2) * shS ξ r Q B A I σ := by
  have hX := X3_nonneg (L₁ := L₁) (A := A) H.weak.D0 β
  have hc : Summable fun m : ℤ => ‖cS16 σ m‖ ^ 2 := (side_parseval hσ).summable
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 10 * 2 ^ (A + 2) * X3 L₁ A D β * Real.sqrt (∑ n ∈ t, ‖e n‖ ^ 2) * shS ξ r Q B A I σ := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hX) (Real.sqrt_nonneg _)) shS_nonneg
  rw [← hY]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = ∑ n ∈ t, ‖e n‖ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E1 := by
    rw [hE1]
    exact sum_nonneg fun _ _ => norm_nonneg _
  have hε' : 0 < ε / (E1 + 1) := div_pos hε (by linarith)
  obtain ⟨s, hs⟩ := JJ_approx H.weak hS l hσ hε'
  obtain ⟨Kn, hKn⟩ : ∃ Kn : ℤ → N → ℂ, ∀ m n, Kn m n = FW W ((m : ℝ) / 16 + q n) (β + (l.val : ℝ) * ((m : ℝ) / 16 + q n)) :=
    ⟨_, fun _ _ => rfl⟩
  have h1 : ∑ n ∈ t, e n * JJ W l σ (q n) β =
      ∑ n ∈ t, e n * (JJ W l σ (q n) β - ∑ m ∈ s, 1 / 16 * cS16 σ m * Kn m n) +
        1 / 16 * ∑ m ∈ s, ∑ n ∈ t, cS16 σ m * e n * Kn m n := by
    have h2 : 1 / 16 * ∑ m ∈ s, ∑ n ∈ t, cS16 σ m * e n * Kn m n =
        ∑ n ∈ t, e n * ∑ m ∈ s, 1 / 16 * cS16 σ m * Kn m n := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun m _ => by ring
    rw [h2, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have h3 : ‖∑ n ∈ t, e n * (JJ W l σ (q n) β - ∑ m ∈ s, 1 / 16 * cS16 σ m * Kn m n)‖ ≤ ε := by
    calc _ ≤ ∑ n ∈ t, ‖e n‖ * (ε / (E1 + 1)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h4 := hs (q n) β
          have h5 : ∑ m ∈ s, 1 / 16 * cS16 σ m * Kn m n = ∑ m ∈ s, 1 / 16 * cS16 σ m *
              FW W ((m : ℝ) / 16 + q n) (β + (l.val : ℝ) * ((m : ℝ) / 16 + q n)) :=
            sum_congr rfl fun m _ => by rw [hKn]
          rw [h5]
          exact h4
      _ = E1 * (ε / (E1 + 1)) := by rw [← sum_mul, ← hE1]
      _ ≤ (E1 + 1) * (ε / (E1 + 1)) := mul_le_mul_of_nonneg_right (by linarith) hε'.le
      _ = ε := mul_div_cancel₀ ε (by linarith : (0 : ℝ) < E1 + 1).ne'
  have h6 := shell_sum s t (cS16 σ) e q Kn (ξ := ξ) (r := r) (Q := Q) (B := B) A hX hsep hq (fun m _ n _ => by
    rw [hKn]
    exact anc_bound H l _ _) hc I
  have h7 : ‖(1 / 16 : ℂ) * ∑ m ∈ s, ∑ n ∈ t, cS16 σ m * e n * Kn m n‖ ≤ Y := by
    have h8 : ‖(1 / 16 : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_one, Complex.norm_ofNat]
      norm_num
    rw [norm_mul]
    have h9 : ‖∑ m ∈ s, ∑ n ∈ t, cS16 σ m * e n * Kn m n‖ ≤ Y := by
      rw [hY]
      exact h6
    exact (mul_le_of_le_one_left (norm_nonneg _) h8).trans h9
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- One pair of frequencies. -/
theorem JJ_single (H : Ker (L₁ + (A + 2)) D W) (hS : Supp4 W) (l : Fin 4) (hσ : SideF σ θ) (q β : ℝ) :
    ‖JJ W l σ q β‖ ≤ 10 * 2 ^ (A + 2) * X3 L₁ A D β * (2 * sT σ) := by
  have h := JJ_main (d := 0) H hS l hσ ({()} : Finset Unit) (fun _ => 1) (fun _ => q) (ξ := fun _ => 0) (r := 1) (Q := q)
    (B := 0) (fun n _ n' _ hne => absurd (Subsingleton.elim n n') hne)
    (fun _ _ => ⟨0, fun i => i.elim0, by
      have e : progressionShift (0 : Fin 0 → ℤ) (fun _ => (0 : ℝ)) = 0 := by
        unfold progressionShift
        exact Fin.sum_univ_zero _
      rw [e]
      ring⟩) β 0
  have e1 : shS (d := 0) (fun _ => 0) 1 q 0 A 0 σ = 2 * sT σ := by
    unfold shS
    rw [range_zero, sum_empty, pow_zero, inv_one, zero_add, mul_one]
  rw [e1, sum_singleton, sum_singleton, one_mul, norm_one, one_pow, Real.sqrt_one, mul_one] at h
  exact h

/-! ### The form with a side function -/

variable {Jt : Fin 4 → Type} {K : Type} {P : Pol d Jt K}

/-- The slopes seen from the role `l`. -/
def sl4 (l j : Fin 4) : ℤ := (j.val : ℤ) - (l.val : ℤ)

theorem sl4_inj (l : Fin 4) : Function.Injective (sl4 l) := fun i j h => Fin.ext (by
  unfold sl4 at h
  omega)

theorem sl4_self (l : Fin 4) : sl4 l l = 0 := sub_self _

/-- **The normalized local form with a side function**, in the variable of the side role.  The factor of `P` in the role `l`
is the constant one. -/
def frmS (P : Pol d Jt K) (W : ℝ → ℝ → ℂ) (ξ : Fin d → ℝ) (r Q T : ℝ) (l : Fin 4) (σ : ℝ → ℂ) : ℂ :=
  ∫ t, ∫ u, W (u - (l.val : ℝ) * t) t * σ u * ((ep (r * Q * u) * ep (r * T * t)) *
    (P.RL ξ (r * u) (r * t) * ∏ j, P.gl ξ j (r * u + (sl4 l j : ℝ) * (r * t))))

theorem side_expand {L : ℕ} (H : Ker' L D W) (hS : Supp4 W) (hσ : SideF σ θ) (ξ : Fin d → ℝ) (r Q T : ℝ) (l : Fin 4) :
    frmS P W ξ r Q T l σ =
      ∑ a ∈ P.ix, P.dd a * JJ W l σ (r * (Q + progressionShift (P.NN a) ξ)) (r * (T + progressionShift (P.MM (sl4 l) a) ξ)) := by
  have hi := hσ.int
  unfold frmS
  obtain ⟨qa, hqa⟩ : ∃ qa : (K × ∀ j, Jt j) → ℝ, ∀ a, qa a = r * (Q + progressionShift (P.NN a) ξ) := ⟨_, fun _ => rfl⟩
  obtain ⟨ta, hta⟩ : ∃ ta : (K × ∀ j, Jt j) → ℝ, ∀ a, ta a = r * (T + progressionShift (P.MM (sl4 l) a) ξ) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ t u, W (u - (l.val : ℝ) * t) t * σ u * ((ep (r * Q * u) * ep (r * T * t)) *
      (P.RL ξ (r * u) (r * t) * ∏ j, P.gl ξ j (r * u + (sl4 l j : ℝ) * (r * t)))) =
        ∑ a ∈ P.ix, P.dd a * (W (u - (l.val : ℝ) * t) t * σ u * (ep (qa a * u) * ep (ta a * t))) := by
    intro t u
    rw [line_expand, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have e1 : ep (qa a * u) = ep (r * Q * u) * ep (progressionShift (P.NN a) ξ * (r * u)) := by
      rw [← ep_add, hqa]
      congr 1
      ring
    have e2 : ep (ta a * t) = ep (r * T * t) * ep (progressionShift (P.MM (sl4 l) a) ξ * (r * t)) := by
      rw [← ep_add, hta]
      congr 1
      ring
    rw [e1, e2]
    ring
  have h2 : ∀ t, (∫ u, W (u - (l.val : ℝ) * t) t * σ u * ((ep (r * Q * u) * ep (r * T * t)) *
      (P.RL ξ (r * u) (r * t) * ∏ j, P.gl ξ j (r * u + (sl4 l j : ℝ) * (r * t))))) =
        ∑ a ∈ P.ix, P.dd a * ∫ u, W (u - (l.val : ℝ) * t) t * σ u * (ep (qa a * u) * ep (ta a * t)) := by
    intro t
    rw [integral_congr_ae (Filter.Eventually.of_forall (h1 t)),
      integral_finsetSum _ fun a _ => (JJ_inner_int H hS l hi (qa a) (ta a) t).const_mul (P.dd a)]
    exact sum_congr rfl fun a _ => integral_const_mul _ _
  rw [integral_congr_ae (Filter.Eventually.of_forall h2),
    integral_finsetSum _ fun a _ => (JJ_outer_int H l hi (qa a) (ta a)).const_mul (P.dd a)]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, hqa, hta]
  rfl

/-- **A reference for the second frequency.** -/
structure Ref3 (ξ : Fin d → ℝ) (r T B U : ℝ) (m₀ : Fin d → ℤ) : Prop where
  bm : progressionShiftBound m₀ B
  mt : |r * (T + progressionShift m₀ ξ)| ≤ U

/-- The tail of the factor `X3`. -/
theorem X3_tail (hD : 0 ≤ D) {β U : ℝ} (hU : 1 ≤ U) (h : U < |β|) :
    X3 L₁ A D β ≤ cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁ := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have h1 : U ≤ nu1 β := h.le.trans (le_max_right _ _)
  have h2 : min 1 |β| / nu1 β ^ L₁ ≤ 1 / U ^ L₁ :=
    div_le_div₀ zero_le_one (min_le_left _ _) (pow_pos hU0 _) (pow_le_pow_left₀ hU0.le h1 _)
  unfold X3
  calc cK (L₁ + (A + 2)) D * 4 ^ L₁ * (min 1 |β| / nu1 β ^ L₁) ≤ cK (L₁ + (A + 2)) D * 4 ^ L₁ * (1 / U ^ L₁) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (cK_nonneg hD) (by positivity))
    _ = _ := by ring

/-- The additive error of one test with a side function, relative to the absolute coefficient sums. -/
def errS (L₁ A : ℕ) (D ε U : ℝ) (σ : ℝ → ℂ) : ℝ :=
  8 * π * D * ε * (∫ u in Set.Icc (-1 : ℝ) 1, ‖σ u‖) +
    20 * 2 ^ (A + 2) * (cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁) * sT σ

/-- **Equation (32): the frequency test, three core roles.** -/
theorem test_three (H : Ker (L₁ + (A + 2)) D W) (hS : Supp4 W) (hσ : SideF σ θ) {l : Fin 4}
    {π' : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)} {ξ : Fin d → ℝ} {r Q T B ε U C : ℝ} (hr : 0 < r)
    (hε : 0 ≤ ε) (hU : 1 ≤ U) (hG : Gap π' ξ r (B + B) ε (2 * U)) (hbox : P.Box (sl4 l) B)
    (hside : ∀ u, tp (P.S l) (P.c l) (fun i => π' (P.n l i)) u = 1) (hC : 0 ≤ C)
    (hR : ∀ p, ‖P.RH π' p‖ ≤ C) {m₀ : Fin d → ℤ} (href : Ref3 ξ r T B U m₀) (I : ℕ) :
    ‖frmS P W ξ r Q T l σ‖ ≤ 10 * 2 ^ (A + 2) * X3 L₁ A D (r * (T + progressionShift m₀ ξ)) *
      (C * ∏ j ∈ univ.erase l, P.amp π' j) * shS ξ r Q B A I σ + errS L₁ A D ε U σ * P.mass := by
  have hD := H.weak.D0
  rw [side_expand H.weak hS hσ]
  obtain ⟨qa, hqa⟩ : ∃ qa : (K × ∀ j, Jt j) → ℝ, ∀ a, qa a = r * (Q + progressionShift (P.NN a) ξ) := ⟨_, fun _ => rfl⟩
  obtain ⟨ta, hta⟩ : ∃ ta : (K × ∀ j, Jt j) → ℝ, ∀ a, ta a = r * (T + progressionShift (P.MM (sl4 l) a) ξ) := ⟨_, fun _ => rfl⟩
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, β₀ = r * (T + progressionShift m₀ ξ) := ⟨_, rfl⟩
  rw [← hβ₀]
  have e0 : ∑ a ∈ P.ix, P.dd a * JJ W l σ (r * (Q + progressionShift (P.NN a) ξ)) (r * (T + progressionShift (P.MM (sl4 l) a) ξ)) =
      ∑ a ∈ P.ix, P.dd a * JJ W l σ (qa a) (ta a) := sum_congr rfl fun a _ => by rw [hqa, hta]
  rw [e0]
  -- the retained cosets and their references
  obtain ⟨Rr, hRr⟩ : ∃ Rr : Finset (K × ∀ j, Jt j), Rr = P.ix.filter fun a => π' (P.MM (sl4 l) a) = π' m₀ := ⟨_, rfl⟩
  have hRm : ∀ a, a ∈ Rr ↔ a ∈ P.ix ∧ π' (P.MM (sl4 l) a) = π' m₀ := fun a => by rw [hRr, mem_filter]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Finset (Fin k → ℤ), Λ = Rr.image fun a => π' (P.NN a) := ⟨_, rfl⟩
  have hrep : ∀ ν : Fin k → ℤ, ∃ n : Fin d → ℤ, ν ∈ Λ → progressionShiftBound n B ∧ π' n = ν := by
    intro ν
    by_cases h : ν ∈ Λ
    · rw [hΛ] at h
      obtain ⟨a, ha, he⟩ := mem_image.1 h
      exact ⟨P.NN a, fun _ => ⟨(hbox a ((hRm a).1 ha).1).1, he⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose rn hrn using hrep
  obtain ⟨qr, hqr⟩ : ∃ qr : (Fin k → ℤ) → ℝ, ∀ ν, qr ν = r * (Q + progressionShift (rn ν) ξ) := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : (Fin k → ℤ) → ℂ, ∀ ν, e ν =
      ∑ a ∈ P.ix.filter (fun a => π' (P.NN a) = ν ∧ π' (P.MM (sl4 l) a) = π' m₀), P.dd a := ⟨_, fun _ => rfl⟩
  -- closeness of the retained frequencies
  have near2 : ∀ a ∈ Rr, |ta a - β₀| ≤ ε := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := (hRm a).1 ha
    have h1 := (coset_near hr hG (hbox a ha1).2 href.bm T href.mt).1 ha2
    rw [hta, hβ₀]
    exact h1
  have near1 : ∀ a ∈ Rr, |qa a - qr (π' (P.NN a))| ≤ ε := by
    intro a ha
    obtain ⟨ha1, _⟩ := (hRm a).1 ha
    have hm : π' (P.NN a) ∈ Λ := by
      rw [hΛ]
      exact mem_image_of_mem _ ha
    obtain ⟨g1, g2⟩ := hrn _ hm
    have h2 : π' (P.NN a - rn (π' (P.NN a))) = 0 := by rw [map_sub, g2, sub_self]
    have h3 := hG.tiny _ (bd_sub (hbox a ha1).1 g1) h2
    have h4 : qa a - qr (π' (P.NN a)) = r * progressionShift (P.NN a - rn (π' (P.NN a))) ξ := by
      rw [hqa, hqr, sh_sub]
      ring
    rw [h4, abs_mul, abs_of_pos hr]
    exact h3
  have far : ∀ a ∈ P.ix, a ∉ Rr → U < |ta a| := by
    intro a ha hn
    have h1 : π' (P.MM (sl4 l) a) ≠ π' m₀ := fun h => hn ((hRm a).2 ⟨ha, h⟩)
    rw [hta]
    exact (coset_near hr hG (hbox a ha).2 href.bm T href.mt).2 h1
  -- the separated references
  have hsep : ∀ ν ∈ Λ, ∀ ν' ∈ Λ, ν ≠ ν' → 1 < |qr ν - qr ν'| := by
    intro ν hν ν' hν' hne
    obtain ⟨g1, g2⟩ := hrn ν hν
    obtain ⟨g3, g4⟩ := hrn ν' hν'
    have h2 : π' (rn ν - rn ν') ≠ 0 := by
      rw [map_sub, g2, g4]
      exact sub_ne_zero.2 hne
    have h3 := hG.huge _ (bd_sub g1 g3) h2
    have h4 : qr ν - qr ν' = r * progressionShift (rn ν - rn ν') ξ := by
      rw [hqr, hqr, sh_sub]
      ring
    rw [h4, abs_mul, abs_of_pos hr]
    linarith
  -- the main term
  have hmain := JJ_main H hS l hσ Λ e qr (ξ := ξ) (r := r) (Q := Q) (B := B) hsep
    (fun ν hν => ⟨rn ν, (hrn ν hν).1, hqr ν⟩) β₀ I
  have hco : Real.sqrt (∑ ν ∈ Λ, ‖e ν‖ ^ 2) ≤ C * ∏ j ∈ univ.erase l, P.amp π' j := by
    have h1 := coset3 (P := P) π' (sl4_inj l) (sl4_self l) hside hC hR (π' m₀) Λ
    have h2 : ∑ ν ∈ Λ, ‖e ν‖ ^ 2 = ∑ mu ∈ Λ,
        ‖∑ a ∈ P.ix.filter (fun a => π' (P.NN a) = mu ∧ π' (P.MM (sl4 l) a) = π' m₀), P.dd a‖ ^ 2 :=
      sum_congr rfl fun ν _ => by rw [he]
    rw [h2]
    exact h1
  -- the decomposition
  have hdec : ∑ a ∈ P.ix, P.dd a * JJ W l σ (qa a) (ta a) = ∑ ν ∈ Λ, e ν * JJ W l σ (qr ν) β₀ +
      ∑ a ∈ P.ix, P.dd a * (if a ∈ Rr then JJ W l σ (qa a) (ta a) - JJ W l σ (qr (π' (P.NN a))) β₀
        else JJ W l σ (qa a) (ta a)) := by
    have h1 : ∑ ν ∈ Λ, e ν * JJ W l σ (qr ν) β₀ = ∑ a ∈ Rr, P.dd a * JJ W l σ (qr (π' (P.NN a))) β₀ := by
      have h2 : ∀ a ∈ Rr, π' (P.NN a) ∈ Λ := fun a ha => by
        rw [hΛ]
        exact mem_image_of_mem _ ha
      rw [← sum_fiberwise_of_maps_to h2]
      refine sum_congr rfl fun ν _ => ?_
      rw [he, sum_mul]
      refine sum_congr ?_ fun a ha => ?_
      · ext a
        rw [mem_filter, mem_filter, hRm]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
      · rw [(mem_filter.1 ha).2]
    have h3 : ∑ a ∈ Rr, P.dd a * JJ W l σ (qr (π' (P.NN a))) β₀ =
        ∑ a ∈ P.ix, if a ∈ Rr then P.dd a * JJ W l σ (qr (π' (P.NN a))) β₀ else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext a
      rw [mem_filter]
      exact ⟨fun h => ⟨((hRm a).1 h).1, h⟩, fun h => h.2⟩
    rw [h1, h3, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a ∈ Rr
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h, zero_add]
  rw [hdec]
  refine (norm_add_le _ _).trans (add_le_add (hmain.trans ?_) ?_)
  · have hX := X3_nonneg (L₁ := L₁) (A := A) hD β₀
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hco (mul_nonneg (by positivity) hX)) shS_nonneg
  · have hN1 : 0 ≤ ∫ u in Set.Icc (-1 : ℝ) 1, ‖σ u‖ := integral_nonneg fun _ => norm_nonneg _
    have hT := sT_nonneg (σ := σ)
    have hU0 : 0 < U := zero_lt_one.trans_le hU
    have hc0 := cK_nonneg (L := L₁ + (A + 2)) hD
    rw [← dd_mass, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold errS
    by_cases h : a ∈ Rr
    · rw [if_pos h]
      have h1 := JJ_lip H.weak hS l hσ (qa a) (ta a) (qr (π' (P.NN a))) β₀
      refine (h1.trans ?_).trans (le_add_of_nonneg_right (by positivity))
      have h2 : |qa a - qr (π' (P.NN a))| + |ta a - β₀| ≤ 2 * ε := by linarith [near1 a h, near2 a h]
      calc 2 * (D * (2 * π * (|qa a - qr (π' (P.NN a))| + |ta a - β₀|)) * ∫ u in Set.Icc (-1 : ℝ) 1, ‖σ u‖)
          ≤ 2 * (D * (2 * π * (2 * ε)) * ∫ u in Set.Icc (-1 : ℝ) 1, ‖σ u‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 Real.two_pi_pos.le) hD) hN1) zero_le_two
        _ = _ := by ring
    · rw [if_neg h]
      have h1 := JJ_single H hS l hσ (qa a) (ta a)
      have h2 := X3_tail (L₁ := L₁) (A := A) hD hU (far a ha h)
      refine (h1.trans ?_).trans (le_add_of_nonneg_left (by positivity))
      calc 10 * 2 ^ (A + 2) * X3 L₁ A D (ta a) * (2 * sT σ)
          ≤ 10 * 2 ^ (A + 2) * (cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁) * (2 * sT σ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (mul_nonneg zero_le_two hT)
        _ = _ := by ring

/-- **Without a reference the form is an error.** -/
theorem test_none3 (H : Ker (L₁ + (A + 2)) D W) (hS : Supp4 W) (hσ : SideF σ θ) {l : Fin 4} {ξ : Fin d → ℝ}
    {r Q T B ε U : ℝ} (hε : 0 ≤ ε) (hU : 1 ≤ U) (hbox : P.Box (sl4 l) B) (hno : ∀ m₀, ¬ Ref3 ξ r T B U m₀) :
    ‖frmS P W ξ r Q T l σ‖ ≤ errS L₁ A D ε U σ * P.mass := by
  have hD := H.weak.D0
  have hN1 : 0 ≤ ∫ u in Set.Icc (-1 : ℝ) 1, ‖σ u‖ := integral_nonneg fun _ => norm_nonneg _
  have hT := sT_nonneg (σ := σ)
  rw [side_expand H.weak hS hσ, ← dd_mass, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h0 : U < |r * (T + progressionShift (P.MM (sl4 l) a) ξ)| := not_le.1 fun h => hno _ ⟨(hbox a ha).2, h⟩
  have h1 := JJ_single H hS l hσ (r * (Q + progressionShift (P.NN a) ξ)) (r * (T + progressionShift (P.MM (sl4 l) a) ξ))
  have h2 := X3_tail (L₁ := L₁) (A := A) hD hU h0
  unfold errS
  refine (h1.trans ?_).trans (le_add_of_nonneg_left (by positivity))
  calc 10 * 2 ^ (A + 2) * X3 L₁ A D (r * (T + progressionShift (P.MM (sl4 l) a) ξ)) * (2 * sT σ)
      ≤ 10 * 2 ^ (A + 2) * (cK (L₁ + (A + 2)) D * 4 ^ L₁ / U ^ L₁) * (2 * sT σ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (mul_nonneg zero_le_two hT)
    _ = _ := by ring

/-- **The average over the fresh offset**: `E b ≤ (E b²)^{1/2}` in each shell. -/
theorem avg_shell {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] {b : Ω → ℝ}
    (hb0 : ∀ ω, 0 ≤ b ω) (hb : MemLp b 2 Pr) : ∫ ω, b ω ∂Pr ≤ Real.sqrt (∫ ω, b ω ^ 2 ∂Pr) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hi : Integrable b Pr := hb.integrable one_le_two
  have hi2 : Integrable (fun ω => b ω ^ 2) Pr := hb.integrable_sq
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω, b ω ∂Pr := ⟨_, rfl⟩
  have h1 : 0 ≤ ∫ ω, (b ω - m) ^ 2 ∂Pr := integral_nonneg fun _ => sq_nonneg _
  have h2 : ∫ ω, (b ω - m) ^ 2 ∂Pr = (∫ ω, b ω ^ 2 ∂Pr) - 2 * m * m + m ^ 2 := by
    have e : ∀ ω, (b ω - m) ^ 2 = b ω ^ 2 - 2 * m * b ω + m ^ 2 := fun ω => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e),
      integral_add (f := fun ω => b ω ^ 2 - 2 * m * b ω) (hi2.sub (hi.const_mul (2 * m))) (integrable_const _), integral_sub hi2 (hi.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← hm]
  rw [← hm]
  nlinarith

/-- **The kernels of the project have the support property.** -/
theorem supp4_of_admissible {Lt : GridLattice} {Ic : GridCell} {c0 C0 : ℝ} (hc0 : 0 < c0) {w : ℝ → ℝ → ℂ}
    (h : AdmissibleKernel Lt Ic c0 C0 w) {x₀ : ℝ} (hx₀ : cellLeft Lt Ic ≤ x₀) (hx₁ : x₀ ≤ cellLeft Lt Ic + Lt.scale Ic.1) :
    Supp4 (nW x₀ (Lt.scale Ic.1) w) := by
  intro j u t hu
  by_contra hne
  have hr0 : 0 < Lt.scale Ic.1 := Lt.scale_pos Ic.1
  obtain ⟨p1, p2⟩ := h.2.1 _ _ hne j
  unfold progressionCoordinate at p1 p2
  have e : x₀ + Lt.scale Ic.1 * (u - (j.val : ℝ) * t) + (j.val : ℝ) * (Lt.scale Ic.1 * t) = x₀ + Lt.scale Ic.1 * u := by
    ring
  rw [e] at p1 p2
  have hcr : 0 < c0 * Lt.scale Ic.1 := mul_pos hc0 hr0
  have q1 : Lt.scale Ic.1 * u ≤ Lt.scale Ic.1 * 1 := by linarith
  have q2 : Lt.scale Ic.1 * (-1) ≤ Lt.scale Ic.1 * u := by linarith
  exact absurd (abs_le.2 ⟨le_of_mul_le_mul_left q2 hr0, le_of_mul_le_mul_left q1 hr0⟩) (not_le.2 hu)

end

end TrilinearHilbert.Manuscript.Freq

/-!
# Equation (30) (p. 79): torus amplitudes against the local size

* `avg_tiny`, `avg_huge` — the mean of an exponential over an interval, in the two cases of the gap (23);
* `l2c_double` — the `L²(H)` square as a double sum over pairs of equal characters;
* **`amp_compare`** — the mean square over `I` and the mean square over `H` differ by at most `ε (∑ |c_j|)²`;
* `amp_phys` — the same with an approximate physical argument;
* `phys_le` — the physical coordinate of an augmented subtotal;
* **`amp_30`** — equation (30): `‖g‖²_{L²(H)} ≤ 4 ∑_D (‖A_D‖²_{2,I} + e₀ (∑_{m ∈ D} |α_m|)²)`.
-/

namespace TrilinearHilbert.Manuscript.Freq

open MeasureTheory Finset
open Chart MeanZero Side Modes
open Weyl (ep_continuous ep_lipschitz)
open scoped ENNReal ComplexConjugate Real

noncomputable section

/-! ### Means of exponentials -/

theorem ep_shift_cont (ν x : ℝ) : Continuous fun y => ep (ν * (y - x)) :=
  ep_continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))

theorem ico_int {f : ℝ → ℂ} (hf : Continuous f) (a r : ℝ) : IntegrableOn f (Set.Ico a (a + r)) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self

theorem ico_real {a r : ℝ} (hr : 0 < r) : (volume : Measure ℝ).real (Set.Ico a (a + r)) = r := by
  rw [measureReal_def, Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hr.le]

/-- A tiny frequency. -/
theorem avg_tiny {ν x a r τ : ℝ} (hr : 0 < r) (hx : x ∈ Set.Ico a (a + r)) (hν : |ν| * r ≤ τ) :
    ‖(∫ y in Set.Ico a (a + r), ep (ν * (y - x))) - (r : ℂ)‖ ≤ 2 * π * τ * r := by
  have h1 : (∫ _y in Set.Ico a (a + r), (1 : ℂ)) = (r : ℂ) := by
    rw [setIntegral_const, ico_real hr]
    show (r : ℝ) • (1 : ℂ) = (r : ℂ)
    rw [Complex.real_smul, mul_one]
  have h2 : (∫ y in Set.Ico a (a + r), ep (ν * (y - x))) - (r : ℂ) =
      ∫ y in Set.Ico a (a + r), (ep (ν * (y - x)) - 1) := by
    rw [← h1]
    exact (integral_sub (ico_int (ep_shift_cont ν x) a r) (ico_int continuous_const a r)).symm
  rw [h2]
  have h3 : ∀ y ∈ Set.Ico a (a + r), ‖ep (ν * (y - x)) - 1‖ ≤ 2 * π * τ := by
    intro y hy
    have h4 := ep_lipschitz (ν * (y - x)) 0
    rw [ep_zero, sub_zero, abs_mul] at h4
    have h5 : |y - x| ≤ r := abs_le.2 ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩
    have h6 : |ν| * |y - x| ≤ τ := (mul_le_mul_of_nonneg_left h5 (abs_nonneg ν)).trans hν
    exact h4.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
  have h7 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (s := Set.Ico a (a + r))
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) h3
  rwa [ico_real hr] at h7

/-- A huge frequency. -/
theorem avg_huge {ν x a r T : ℝ} (hr : 0 < r) (hT : 0 < T) (hν : T ≤ |ν| * r) :
    ‖∫ y in Set.Ico a (a + r), ep (ν * (y - x))‖ ≤ 1 / T * r := by
  have hκ : 0 < T / r := div_pos hT hr
  have h1 := phase_bound (a := 0) (b := ν) (u := a) (v := a + r) (κ := T / r) (by linarith) hκ
    (fun y _ => by
      have e : 2 * 0 * y + ν = ν := by ring
      rw [e, div_le_iff₀ hr]
      exact hν)
    (by
      have e : |2 * (0 : ℝ)| * (a + r - a) = 0 := by rw [mul_zero, abs_zero, zero_mul]
      rw [e]
      exact hκ.le)
  have h2 : ∀ y, ep (ν * (y - x)) = ep (-(ν * x)) * ep (0 * y ^ 2 + ν * y) := by
    intro y
    rw [← ep_add]
    congr 1
    ring
  have h3 : (∫ y in Set.Ico a (a + r), ep (ν * (y - x))) =
      ep (-(ν * x)) * ∫ y in Set.Ico a (a + r), ep (0 * y ^ 2 + ν * y) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall h2)
  rw [h3, norm_mul, ep_norm, one_mul]
  refine h1.trans (le_of_eq ?_)
  rw [one_div_div, div_mul_eq_mul_div, one_mul]

/-! ### The two mean squares -/

variable {J : Type*} {s : Finset J} {c : J → ℂ} {k : ℕ} {lam : J → Fin k → ℤ}

/-- The square on the torus as a double sum. -/
theorem l2c_double : ((l2c s c lam ^ 2 : ℝ) : ℂ) =
    ∑ j ∈ s, ∑ j' ∈ s, c j * conj (c j') * (if lam j' = lam j then 1 else 0) := by
  rw [l2c_sq, Complex.ofReal_sum]
  have h1 : ∀ mu ∈ s.image lam, ((‖cof s c lam mu‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ s.filter fun j => lam j = mu, c j * conj (cof s c lam (lam j)) := by
    intro mu _
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    have h2 : ∑ j ∈ s.filter (fun j => lam j = mu), c j * conj (cof s c lam (lam j)) =
        ∑ j ∈ s.filter (fun j => lam j = mu), c j * conj (cof s c lam mu) :=
      sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
    rw [h2, ← sum_mul]
    rfl
  rw [sum_congr rfl h1, sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem lam hj)]
  refine sum_congr rfl fun j _ => ?_
  unfold cof
  rw [map_sum, mul_sum, sum_filter]
  refine sum_congr rfl fun j' _ => ?_
  by_cases h : lam j' = lam j
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

/-- The demodulated finite sum on the line. -/
def ln (s : Finset J) (c : J → ℂ) (ν : J → ℝ) (x y : ℝ) : ℂ := ∑ j ∈ s, c j * ep (ν j * (y - x))

theorem ln_cont (s : Finset J) (c : J → ℂ) (ν : J → ℝ) (x : ℝ) : Continuous (ln s c ν x) := by
  unfold ln
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (ep_shift_cont _ _)

theorem ln_double (c : J → ℂ) (ν : J → ℝ) (x a r : ℝ) :
    ((∫ y in Set.Ico a (a + r), ‖ln s c ν x y‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ s, ∑ j' ∈ s, c j * conj (c j') * ∫ y in Set.Ico a (a + r), ep ((ν j - ν j') * (y - x)) := by
  have h1 : ∀ y, ((‖ln s c ν x y‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ s, ∑ j' ∈ s, c j * conj (c j') * ep ((ν j - ν j') * (y - x)) := by
    intro y
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold ln
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
    rw [map_mul, ep_neg, show (ν j - ν j') * (y - x) = ν j * (y - x) + -(ν j' * (y - x)) by ring, ep_add]
    ring
  have hi : ∀ j j' : J, IntegrableOn (fun y => c j * conj (c j') * ep ((ν j - ν j') * (y - x))) (Set.Ico a (a + r)) :=
    fun j j' => ico_int (continuous_const.mul (ep_shift_cont _ _)) a r
  rw [← integral_complex_ofReal, integral_congr_ae (Filter.Eventually.of_forall h1),
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hi j j']
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun j' _ => hi j j']
  exact sum_congr rfl fun j' _ => integral_const_mul _ _

/-- **The comparison of the two mean squares**, under the tiny/huge alternative for all differences. -/
theorem amp_compare {ν : J → ℝ} {x a r τ T ε : ℝ} (hr : 0 < r) (hx : x ∈ Set.Ico a (a + r)) (hT : 0 < T)
    (hgap : ∀ j ∈ s, ∀ j' ∈ s, (lam j' = lam j ∧ |ν j - ν j'| * r ≤ τ) ∨ (lam j' ≠ lam j ∧ T ≤ |ν j - ν j'| * r))
    (h₁ : 2 * π * τ ≤ ε) (h₂ : 1 / T ≤ ε) :
    |(∫ y in Set.Ico a (a + r), ‖ln s c ν x y‖ ^ 2) - r * l2c s c lam ^ 2| ≤ ε * r * (∑ j ∈ s, ‖c j‖) ^ 2 := by
  have h1 : (((∫ y in Set.Ico a (a + r), ‖ln s c ν x y‖ ^ 2) - r * l2c s c lam ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ s, ∑ j' ∈ s, c j * conj (c j') *
        ((∫ y in Set.Ico a (a + r), ep ((ν j - ν j') * (y - x))) - (r : ℂ) * (if lam j' = lam j then 1 else 0)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, ln_double, l2c_double, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j' _ => by ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h1, sq, sum_mul_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j' hj' => ?_)
  have h2 : ‖(∫ y in Set.Ico a (a + r), ep ((ν j - ν j') * (y - x))) - (r : ℂ) * (if lam j' = lam j then 1 else 0)‖ ≤
      ε * r := by
    rcases hgap j hj j' hj' with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · rw [if_pos g1, mul_one]
      exact (avg_tiny hr hx g2).trans (mul_le_mul_of_nonneg_right h₁ hr.le)
    · rw [if_neg g1, mul_zero, sub_zero]
      exact (avg_huge hr hT g2).trans (mul_le_mul_of_nonneg_right h₂ hr.le)
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  calc ‖c j‖ * ‖c j'‖ * _ ≤ ‖c j‖ * ‖c j'‖ * (ε * r) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ε * r * (‖c j‖ * ‖c j'‖) := by ring

/-- **With an approximate physical argument** `P`, as in (29). -/
theorem amp_phys {ν : J → ℝ} {x a r τ T ε ε' A B : ℝ} (hr : 0 < r) (hx : x ∈ Set.Ico a (a + r)) (hT : 0 < T)
    (hgap : ∀ j ∈ s, ∀ j' ∈ s, (lam j' = lam j ∧ |ν j - ν j'| * r ≤ τ) ∨ (lam j' ≠ lam j ∧ T ≤ |ν j - ν j'| * r))
    (h₁ : 2 * π * τ ≤ ε) (h₂ : 1 / T ≤ ε) (hA : ∑ j ∈ s, ‖c j‖ ≤ A) {P : ℝ → ℂ}
    (hP : ∀ y ∈ Set.Ico a (a + r), ‖ln s c ν x y‖ ≤ ‖P y‖ + ε' * A)
    (hPi : IntegrableOn (fun y => ‖P y‖ ^ 2) (Set.Ico a (a + r)))
    (hB : ∫ y in Set.Ico a (a + r), ‖P y‖ ^ 2 ≤ r * B) :
    l2c s c lam ^ 2 ≤ 2 * B + (2 * ε' ^ 2 + ε) * A ^ 2 := by
  have h1 := (abs_le.1 (amp_compare (c := c) (lam := lam) hr hx hT hgap h₁ h₂)).1
  have hε : 0 ≤ ε := (one_div_pos.2 hT).le.trans h₂
  have h2 : (∑ j ∈ s, ‖c j‖) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hA 2
  have h3 : ∫ y in Set.Ico a (a + r), ‖ln s c ν x y‖ ^ 2 ≤ 2 * (r * B) + r * (2 * ε' ^ 2 * A ^ 2) := by
    have hc : IntegrableOn (fun _ : ℝ => 2 * ε' ^ 2 * A ^ 2) (Set.Ico a (a + r)) :=
      integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    have hl : IntegrableOn (fun y => ‖ln s c ν x y‖ ^ 2) (Set.Ico a (a + r)) :=
      (((ln_cont s c ν x).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ico_subset_Icc_self
    calc ∫ y in Set.Ico a (a + r), ‖ln s c ν x y‖ ^ 2
        ≤ ∫ y in Set.Ico a (a + r), (2 * ‖P y‖ ^ 2 + 2 * ε' ^ 2 * A ^ 2) := by
          refine setIntegral_mono_on hl ((hPi.const_mul 2).add hc) measurableSet_Ico fun y hy => ?_
          have h4 := pow_le_pow_left₀ (norm_nonneg _) (hP y hy) 2
          nlinarith [sq_nonneg (‖P y‖ - ε' * A)]
      _ = 2 * (∫ y in Set.Ico a (a + r), ‖P y‖ ^ 2) + r * (2 * ε' ^ 2 * A ^ 2) := by
          rw [integral_add (hPi.const_mul 2) hc, integral_const_mul, setIntegral_const, ico_real hr, smul_eq_mul]
      _ ≤ _ := by linarith
  have h5 : ε * r * (∑ j ∈ s, ‖c j‖) ^ 2 ≤ ε * r * A ^ 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hε hr.le)
  have h6 : r * l2c s c lam ^ 2 ≤ r * (2 * B + (2 * ε' ^ 2 + ε) * A ^ 2) := by
    calc r * l2c s c lam ^ 2 ≤ 2 * (r * B) + r * (2 * ε' ^ 2 * A ^ 2) + ε * r * A ^ 2 := by linarith
      _ = r * (2 * B + (2 * ε' ^ 2 + ε) * A ^ 2) := by ring
  exact le_of_mul_le_mul_left h6 hr

/-! ### The local size -/

variable {d : ℕ} {l w : ℝ} {birth : Fin d → Set ℝ} {φ : ℝ → Fin d → ℂ} {α : Fin d → ℝ}
  {hΨ : ∀ i, MemLp (birthColumn birth φ α i) 2 ((volume : Measure ℝ).restrict (Ro l w))}

/-- The physical coordinate of a subtotal. -/
def phy (φ : ℝ → Fin d → ℂ) (M : Finset (Fin d)) (β : Fin d → ℂ) (y : ℝ) : ℂ := ∑ m ∈ M, β m * φ y m

/-- **Discarding the private coordinates.** -/
theorem phys_le (hw : 0 < w) {h : ℕ} {c : ℤ} {M : Finset (Fin d)} (hb : Born l w birth h c M)
    (hroot : cS l w h c ⊆ Ro l w) (β : Fin d → ℂ) (hm : Measurable fun y => phy φ M β y) :
    IntegrableOn (fun y => ‖phy φ M β y‖ ^ 2) (cS l w h c) ∧
      ∫ y in cS l w h c, ‖phy φ M β y‖ ^ 2 ≤ ‖cu hΨ h c M β‖ ^ 2 := by
  have hi : Integrable (fun y => ‖cu hΨ h c M β y‖ ^ 2) (mur l w) := (Lp.memLp (cu hΨ h c M β)).norm.integrable_sq
  have h1 : ∀ᵐ y ∂(mur l w), y ∈ cS l w h c → ‖phy φ M β y‖ ^ 2 ≤ ‖cu hΨ h c M β y‖ ^ 2 := by
    filter_upwards [cu_ae (hΦ := hΨ) hb β] with y hy hyc
    rw [hy, Set.indicator_of_mem hyc, Side.syn_sq φ α (fun i => if i ∈ M then β i else 0) y]
    have h2 : ∑ i, (if i ∈ M then β i else 0) * φ y i = phy φ M β y := by
      refine Eq.trans (sum_subset (subset_univ M) fun i _ hi => ?_).symm ?_
      · rw [if_neg hi, zero_mul]
      · exact sum_congr rfl fun i hi => by rw [if_pos hi]
    rw [h2]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hrs : (mur l w).restrict (cS l w h c) = (volume : Measure ℝ).restrict (cS l w h c) := by
    rw [Measure.restrict_restrict (cS_meas l w h c), Set.inter_eq_left.2 hroot]
  have h3 : ∀ᵐ y ∂((mur l w).restrict (cS l w h c)), ‖phy φ M β y‖ ^ 2 ≤ ‖cu hΨ h c M β y‖ ^ 2 :=
    (ae_restrict_iff' (cS_meas l w h c)).2 h1
  have h4 : Integrable (fun y => ‖phy φ M β y‖ ^ 2) ((mur l w).restrict (cS l w h c)) := by
    refine hi.restrict.mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [h3] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hy
  have h5 : IntegrableOn (fun y => ‖phy φ M β y‖ ^ 2) (cS l w h c) := by
    unfold IntegrableOn
    rw [← hrs]
    exact h4
  refine ⟨h5, ?_⟩
  rw [L2_norm_sq_integral, ← hrs]
  calc ∫ y, ‖phy φ M β y‖ ^ 2 ∂((mur l w).restrict (cS l w h c))
      ≤ ∫ y, ‖cu hΨ h c M β y‖ ^ 2 ∂((mur l w).restrict (cS l w h c)) := integral_mono_ae h4 hi.restrict h3
    _ ≤ ∫ y, ‖cu hΨ h c M β y‖ ^ 2 ∂(mur l w) :=
        setIntegral_le_integral hi (Filter.Eventually.of_forall fun y => sq_nonneg _)

/-- **Equation (30).**  The selected modes are the union of the (separated) sets `M D`, `D ∈ t`, and the physical selected
argument is approximated by the line restriction of the torus polynomial. -/
theorem amp_30 (hw : 0 < w) {D : Type*} {t : Finset D} {M : D → Finset (Fin d)} {h : ℕ} {c' : ℤ} {κ W : ℝ} {N : ℕ}
    (hb : ∀ j ∈ t, Born l w birth h c' (M j)) (hd : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Disjoint (M j) (M j'))
    (hcr : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Pair l w φ κ h c' (M j) h c' (M j')) (hκ : 0 ≤ κ) (hW : 0 ≤ W)
    (hα : ∀ m, 1 ≤ W * α m ^ 2) (hN : ∀ j ∈ t, (M j).card ≤ N) (ht : t.card ≤ N) (hsm : κ * (N * (N * W)) ≤ 1)
    (hroot : cS l w h c' ⊆ Ro l w) (hφ : ∀ m, Measurable fun y => φ y m) (β : Fin d → ℂ)
    -- the torus polynomial
    {ν : J → ℝ} {x τ T ε ε' Cs : ℝ} (hx : x ∈ cS l w h c') (hT : 0 < T)
    (hgap : ∀ j ∈ s, ∀ j' ∈ s,
      (lam j' = lam j ∧ |ν j - ν j'| * gs w h ≤ τ) ∨ (lam j' ≠ lam j ∧ T ≤ |ν j - ν j'| * gs w h))
    (h₁ : 2 * π * τ ≤ ε) (h₂ : 1 / T ≤ ε) (hCs : 0 ≤ Cs)
    (hc : ∑ j ∈ s, ‖c j‖ ≤ Cs * ∑ m ∈ t.biUnion M, ‖β m‖)
    (hP : ∀ y ∈ cS l w h c', ‖ln s c ν x y‖ ≤ ‖phy φ (t.biUnion M) β y‖ + ε' * (Cs * ∑ m ∈ t.biUnion M, ‖β m‖))
    {e₀ : ℝ} (he : (2 * ε' ^ 2 + ε) * (Cs ^ 2 * N) ≤ 4 * e₀) :
    l2c s c lam ^ 2 ≤ 4 * ∑ j ∈ t, (‖cu hΨ h c' (M j) β‖ ^ 2 / gs w h + e₀ * (∑ m ∈ M j, ‖β m‖) ^ 2) := by
  have hg := gs_pos hw h
  have hbU : Born l w birth h c' (t.biUnion M) := by
    intro m hm
    obtain ⟨j, hj, hmj⟩ := mem_biUnion.1 hm
    exact hb j hj m hmj
  have hcm : Measurable fun y => phy φ (t.biUnion M) β y :=
    Finset.measurable_fun_sum _ fun m _ => (hφ m).const_mul (β m)
  obtain ⟨p1, p2⟩ := phys_le (hΨ := hΨ) hw hbU hroot β hcm
  have hcell := Modes.cell_eq (l := l) hw h c'
  rw [hcell] at hx p1 p2 hP
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ m ∈ t.biUnion M, ‖β m‖ := ⟨_, rfl⟩
  rw [← hA] at hc hP
  obtain ⟨B, hB⟩ : ∃ B, B = ‖cu hΨ h c' (t.biUnion M) β‖ ^ 2 := ⟨_, rfl⟩
  have h1 := amp_phys (c := c) (lam := lam) (B := B / gs w h) hg hx hT hgap h₁ h₂ hc hP p1 (by
    rw [mul_div_cancel₀ _ hg.ne', hB]
    exact p2)
  have h2 : B ≤ 2 * ∑ j ∈ t, ‖cu hΨ h c' (M j) β‖ ^ 2 := by
    rw [hB]
    exact fam_up (hΨ := hΨ) hb hd hcr hκ hW hα hN ht hsm
  have h3 : A ^ 2 ≤ N * ∑ j ∈ t, (∑ m ∈ M j, ‖β m‖) ^ 2 := by
    rw [hA, ell_union (β := β) hd]
    have htN : (t.card : ℝ) ≤ N := by exact_mod_cast ht
    exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right htN (sum_nonneg fun _ _ => sq_nonneg _))
  have hε : 0 ≤ 2 * ε' ^ 2 + ε :=
    add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) ((one_div_pos.2 hT).le.trans h₂)
  have hS : 0 ≤ ∑ j ∈ t, (∑ m ∈ M j, ‖β m‖) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : (2 * ε' ^ 2 + ε) * (Cs * A) ^ 2 ≤ 4 * (e₀ * ∑ j ∈ t, (∑ m ∈ M j, ‖β m‖) ^ 2) := by
    calc (2 * ε' ^ 2 + ε) * (Cs * A) ^ 2 = (2 * ε' ^ 2 + ε) * Cs ^ 2 * A ^ 2 := by ring
      _ ≤ (2 * ε' ^ 2 + ε) * Cs ^ 2 * (N * ∑ j ∈ t, (∑ m ∈ M j, ‖β m‖) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hε (sq_nonneg _))
      _ = (2 * ε' ^ 2 + ε) * (Cs ^ 2 * N) * ∑ j ∈ t, (∑ m ∈ M j, ‖β m‖) ^ 2 := by ring
      _ ≤ 4 * e₀ * ∑ j ∈ t, (∑ m ∈ M j, ‖β m‖) ^ 2 := mul_le_mul_of_nonneg_right he hS
      _ = _ := by ring
  have h5 : B / gs w h ≤ 2 * ∑ j ∈ t, ‖cu hΨ h c' (M j) β‖ ^ 2 / gs w h := by
    rw [← sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 hg.le
  rw [sum_add_distrib, ← mul_sum]
  linarith

end

end TrilinearHilbert.Manuscript.Freq

/-!
# The first successful height (Section 9.1, p. 78, and the end of Section 9.2, p. 81)

Heights are sampled independently and uniformly from a finite range `Hs`.  A tuple of core modes, one for each of `m` roles,
succeeds at a height if all its roles are good there.

* `first_fail` — a failed trial is assigned to its first failing role;
* `mk`, `mask_split` — for a fixed assignment the conditions form a product mask on the modes of each role;
* **`first_success`** — the exact identity: every pure tuple has total first-success weight one;
* `mask_mean` — the mean of the mask of one component is at most `(2δ)^{n_j}`;
* **`mask_holder`** — `E ∏ a'_j ≤ C^m (2δ)^{n/m} ∏ σ_j`;
* `mask_total` — the sum over the assignments and over `n`.
-/

namespace TrilinearHilbert.Manuscript.Mask1

open Finset
open scoped Classical

noncomputable section

variable {m : ℕ} {Hh : Type*} (Hs : Finset Hh)

/-- The indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := if_pos h

theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  unfold ind
  split_ifs
  · exact le_rfl
  · exact zero_le_one

/-- **The first failing role.** -/
theorem first_fail (g : Fin m → Prop) : ind (¬ ∀ j, g j) = ∑ j, ind (¬ g j ∧ ∀ i < j, g i) := by
  by_cases h : ∀ j, g j
  · rw [ind_false (not_not.2 h)]
    exact (sum_eq_zero fun j _ => ind_false fun h' => h'.1 (h j)).symm
  · rw [ind_true h]
    have h1 : (univ.filter fun j => ¬ g j).Nonempty := by
      obtain ⟨j, hj⟩ := not_forall.1 h
      exact ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ = (univ.filter fun j => ¬ g j).min' h1 := ⟨_, rfl⟩
    have h2 : ¬ g j₀ := by
      rw [hj₀]
      exact (mem_filter.1 (min'_mem _ h1)).2
    have h3 : ∀ i < j₀, g i := fun i hi => by
      by_contra hc
      have h4 := min'_le (univ.filter fun j => ¬ g j) i (mem_filter.2 ⟨mem_univ i, hc⟩)
      rw [← hj₀] at h4
      exact absurd hi (not_lt.2 h4)
    rw [sum_eq_single j₀]
    · exact (ind_true ⟨h2, h3⟩).symm
    · intro j _ hj
      refine ind_false fun h' => ?_
      rcases lt_or_gt_of_ne hj with h5 | h5
      · exact h'.1 (h3 j h5)
      · exact h2 (h'.2 j₀ h5)
    · exact fun h0 => absurd (mem_univ j₀) h0

/-- The condition in role `j` at a trial assigned to the role `i`. -/
def cnd (good : Hh → Prop) (i j : Fin m) (h : Hh) : ℝ := if j = i then ind (¬ good h) else if j < i then ind (good h) else 1

theorem cnd_nonneg (good : Hh → Prop) (i j : Fin m) (h : Hh) : 0 ≤ cnd good i j h := by
  unfold cnd
  split_ifs
  · exact ind_nonneg _
  · exact ind_nonneg _
  · exact zero_le_one

theorem cnd_le_one (good : Hh → Prop) (i j : Fin m) (h : Hh) : cnd good i j h ≤ 1 := by
  unfold cnd
  split_ifs
  · exact ind_le_one _
  · exact ind_le_one _
  · exact le_rfl

/-- One trial as a product over the roles. -/
theorem trial_split (good : Fin m → Hh → Prop) (i : Fin m) (h : Hh) :
    ind (¬ good i h ∧ ∀ i' < i, good i' h) = ∏ j, cnd (good j) i j h := by
  by_cases hp : ¬ good i h ∧ ∀ i' < i, good i' h
  · rw [ind_true hp]
    refine (prod_eq_one fun j _ => ?_).symm
    unfold cnd
    by_cases h1 : j = i
    · rw [if_pos h1, h1, ind_true hp.1]
    · rw [if_neg h1]
      by_cases h2 : j < i
      · rw [if_pos h2, ind_true (hp.2 j h2)]
      · rw [if_neg h2]
  · rw [ind_false hp]
    by_cases h1 : good i h
    · refine (prod_eq_zero (mem_univ i) ?_).symm
      unfold cnd
      rw [if_pos rfl, ind_false (not_not.2 h1)]
    · have h2 : ∃ i' < i, ¬ good i' h := by
        by_contra hc
        exact hp ⟨h1, fun i' hi' => by_contra fun h3 => hc ⟨i', hi', h3⟩⟩
      obtain ⟨i', hi', h3⟩ := h2
      refine (prod_eq_zero (mem_univ i') ?_).symm
      unfold cnd
      rw [if_neg hi'.ne, if_pos hi', ind_false h3]

/-- **The mask of role `j`**: the assignment `φ` of the failed trials, their heights `η` and the final height `h`. -/
def mk {n : ℕ} (good : Hh → Prop) (φ : Fin n → Fin m) (η : Fin n → Hh) (h : Hh) (j : Fin m) : ℝ :=
  (∏ i, cnd good (φ i) j (η i)) * ind (good h)

theorem mk_nonneg {n : ℕ} (good : Hh → Prop) (φ : Fin n → Fin m) (η : Fin n → Hh) (h : Hh) (j : Fin m) :
    0 ≤ mk good φ η h j := mul_nonneg (prod_nonneg fun _ _ => cnd_nonneg _ _ _ _) (ind_nonneg _)

theorem ind_forall (g : Fin m → Prop) : ind (∀ j, g j) = ∏ j, ind (g j) := by
  by_cases h : ∀ j, g j
  · rw [ind_true h]
    exact (prod_eq_one fun j _ => ind_true (h j)).symm
  · rw [ind_false h]
    obtain ⟨j, hj⟩ := not_forall.1 h
    exact (prod_eq_zero (mem_univ j) (ind_false hj)).symm

/-- **For a fixed assignment the conditions form a product mask.** -/
theorem mask_split {n : ℕ} (good : Fin m → Hh → Prop) (η : Fin n → Hh) (h : Hh) :
    (∏ i, ind (¬ ∀ j, good j (η i))) * ind (∀ j, good j h) = ∑ φ : Fin n → Fin m, ∏ j, mk (good j) φ η h j := by
  have h1 : ∏ i, ind (¬ ∀ j, good j (η i)) = ∑ φ : Fin n → Fin m, ∏ i, ∏ j, cnd (good j) (φ i) j (η i) := by
    have h2 : ∀ i, ind (¬ ∀ j, good j (η i)) = ∑ a : Fin m, ∏ j, cnd (good j) a j (η i) := fun i => by
      rw [first_fail fun j => good j (η i)]
      exact sum_congr rfl fun a _ => trial_split good a (η i)
    have h3 : (Fintype.piFinset fun _ : Fin n => (univ : Finset (Fin m))) = univ :=
      eq_univ_of_forall fun f => Fintype.mem_piFinset.2 fun i => mem_univ (f i)
    rw [prod_congr rfl fun i _ => h2 i, prod_univ_sum, h3]
  rw [h1, sum_mul]
  refine sum_congr rfl fun φ _ => ?_
  unfold mk
  rw [ind_forall fun j => good j h, prod_comm, ← prod_mul_distrib]

/-! ### Expectations over the sampled heights -/

/-- The histories of `n` failed trials. -/
def hist (n : ℕ) : Finset (Fin n → Hh) := Fintype.piFinset fun _ => Hs

/-- The normalized weight of a history together with a final height. -/
def wt (n : ℕ) : ℝ := ((Hs.card : ℝ)⁻¹) ^ (n + 1)

/-- The mean of a product over the trials. -/
theorem hist_prod {n : ℕ} (v : Fin n → Hh → ℝ) :
    ((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, ∏ i, v i (η i) = ∏ i, ((Hs.card : ℝ)⁻¹ * ∑ h ∈ Hs, v i h) := by
  unfold hist
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_univ_sum]

/-- The fraction of the heights with a given property. -/
def frac (p : Hh → Prop) : ℝ := (Hs.card : ℝ)⁻¹ * ∑ h ∈ Hs, ind (p h)

variable {Hs}

theorem frac_nonneg (p : Hh → Prop) : 0 ≤ frac Hs p :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => ind_nonneg _)

theorem frac_compl (hne : Hs.Nonempty) (p : Hh → Prop) : frac Hs p = 1 - frac Hs fun h => ¬ p h := by
  have hc : (Hs.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 hne).ne'
  have h1 : ∑ h ∈ Hs, ind (p h) + ∑ h ∈ Hs, ind (¬ p h) = Hs.card := by
    rw [← sum_add_distrib]
    have h2 : ∀ h ∈ Hs, ind (p h) + ind (¬ p h) = 1 := fun h _ => by
      by_cases hp : p h
      · rw [ind_true hp, ind_false (not_not.2 hp), add_zero]
      · rw [ind_false hp, ind_true hp, zero_add]
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_one]
  have h3 : frac Hs p + frac Hs (fun h => ¬ p h) = 1 := by
    unfold frac
    rw [← mul_add, h1, inv_mul_cancel₀ hc]
  linarith

/-- The total weight of first success at the trial `n + 1`. -/
theorem success_weight (hne : Hs.Nonempty) (n : ℕ) (g : Hh → Prop) :
    wt Hs n * ∑ η ∈ hist Hs n, ∑ h ∈ Hs, (∏ i, ind (¬ g (η i))) * ind (g h) =
      (frac Hs fun h => ¬ g h) ^ n * (1 - frac Hs fun h => ¬ g h) := by
  have h1 : ∑ η ∈ hist Hs n, ∑ h ∈ Hs, (∏ i, ind (¬ g (η i))) * ind (g h) =
      (∑ η ∈ hist Hs n, ∏ i, ind (¬ g (η i))) * ∑ h ∈ Hs, ind (g h) := by
    rw [sum_mul]
    exact sum_congr rfl fun η _ => (mul_sum _ _ _).symm
  have h2 := hist_prod Hs (n := n) fun _ h => ind (¬ g h)
  have h3 : ∏ _i : Fin n, ((Hs.card : ℝ)⁻¹ * ∑ h ∈ Hs, ind (¬ g h)) = (frac Hs fun h => ¬ g h) ^ n := by
    rw [prod_const, card_univ, Fintype.card_fin]
    rfl
  rw [h1, ← frac_compl hne g, ← h3, ← h2]
  unfold wt frac
  rw [pow_succ]
  ring

/-- **The first-success rule is an exact identity** for a finite sum over pure tuples `τ`. -/
theorem first_success (hne : Hs.Nonempty) {Tt : Type*} (S : Finset Tt) (good : Tt → Fin m → Hh → Prop) (G : Tt → ℂ)
    (hlt : ∀ τ ∈ S, (frac Hs fun h => ¬ ∀ j, good τ j h) < 1) :
    HasSum (fun n : ℕ => ∑ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs,
      (wt Hs n : ℂ) * ∑ τ ∈ S, ((∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * G τ) (∑ τ ∈ S, G τ) := by
  have h1 : ∀ n : ℕ, (∑ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs,
      (wt Hs n : ℂ) * ∑ τ ∈ S, ((∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * G τ) =
        ∑ τ ∈ S, (((frac Hs fun h => ¬ ∀ j, good τ j h) ^ n * (1 - frac Hs fun h => ¬ ∀ j, good τ j h) : ℝ) : ℂ) * G τ := by
    intro n
    have h2 : ∀ τ ∈ S, (((frac Hs fun h => ¬ ∀ j, good τ j h) ^ n * (1 - frac Hs fun h => ¬ ∀ j, good τ j h) : ℝ) : ℂ) * G τ =
        ∑ φ : Fin n → Fin m, ∑ η ∈ hist Hs n, ∑ h ∈ Hs, (wt Hs n : ℂ) * (((∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * G τ) := by
      intro τ _
      have hw : (frac Hs fun h => ¬ ∀ j, good τ j h) ^ n * (1 - frac Hs fun h => ¬ ∀ j, good τ j h) =
          wt Hs n * ∑ η ∈ hist Hs n, ∑ h ∈ Hs, (∏ i, ind (¬ ∀ j, good τ j (η i))) * ind (∀ j, good τ j h) :=
        (success_weight hne n fun h => ∀ j, good τ j h).symm
      rw [hw]
      have h3 : ∀ η ∈ hist Hs n, ∀ h ∈ Hs, (∏ i, ind (¬ ∀ j, good τ j (η i))) * ind (∀ j, good τ j h) =
          ∑ φ : Fin n → Fin m, ∏ j, mk (good τ j) φ η h j := fun η _ h _ => mask_split (good τ) η h
      have h3' : ∑ η ∈ hist Hs n, ∑ h ∈ Hs, (∏ i, ind (¬ ∀ j, good τ j (η i))) * ind (∀ j, good τ j h) =
          ∑ η ∈ hist Hs n, ∑ h ∈ Hs, ∑ φ : Fin n → Fin m, ∏ j, mk (good τ j) φ η h j :=
        sum_congr rfl fun η hη => sum_congr rfl fun h hh => h3 η hη h hh
      rw [h3']
      -- pull the sums out and reorder them
      have h5 : ((wt Hs n * ∑ η ∈ hist Hs n, ∑ h ∈ Hs, ∑ φ : Fin n → Fin m, ∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * G τ =
          ∑ η ∈ hist Hs n, ∑ h ∈ Hs, ∑ φ : Fin n → Fin m,
            (wt Hs n : ℂ) * (((∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * G τ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum, sum_mul]
        refine sum_congr rfl fun η _ => ?_
        rw [Complex.ofReal_sum, mul_sum, sum_mul]
        refine sum_congr rfl fun h _ => ?_
        rw [Complex.ofReal_sum, mul_sum, sum_mul]
        exact sum_congr rfl fun φ _ => mul_assoc _ _ _
      rw [h5]
      have h6 : ∀ η ∈ hist Hs n, ∑ h ∈ Hs, ∑ φ : Fin n → Fin m,
          (wt Hs n : ℂ) * (((∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * G τ) =
            ∑ φ : Fin n → Fin m, ∑ h ∈ Hs, (wt Hs n : ℂ) * (((∏ j, mk (good τ j) φ η h j : ℝ) : ℂ) * G τ) :=
        fun η _ => sum_comm
      rw [sum_congr rfl h6]
      exact sum_comm
    refine Eq.symm ((sum_congr rfl h2).trans ?_)
    rw [sum_comm]
    refine sum_congr rfl fun φ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun η _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum]
  have h4 : ∀ τ ∈ S, HasSum (fun n : ℕ =>
      (((frac Hs fun h => ¬ ∀ j, good τ j h) ^ n * (1 - frac Hs fun h => ¬ ∀ j, good τ j h) : ℝ) : ℂ) * G τ) (G τ) := by
    intro τ hτ
    obtain ⟨f, hf⟩ : ∃ f, f = frac Hs fun h => ¬ ∀ j, good τ j h := ⟨_, rfl⟩
    have hf1 : f < 1 := by
      rw [hf]
      exact hlt τ hτ
    have hf0 : 0 ≤ f := by
      rw [hf]
      exact frac_nonneg _
    rw [← hf]
    have h5 := (hasSum_geometric_of_lt_one hf0 hf1).mul_right (1 - f)
    rw [inv_mul_cancel₀ (sub_pos.2 hf1).ne'] at h5
    have h6 : HasSum (fun n : ℕ => ((f ^ n * (1 - f) : ℝ) : ℂ)) ((1 : ℝ) : ℂ) := Complex.hasSum_ofReal.2 h5
    have h7 := h6.mul_right (G τ)
    rw [Complex.ofReal_one, one_mul] at h7
    exact h7
  exact (hasSum_sum h4).congr_fun fun n => h1 n

/-! ### The moments of the masked amplitudes -/

/-- The number of failed trials assigned to the role `j`. -/
def nj {n : ℕ} (φ : Fin n → Fin m) (j : Fin m) : ℕ := (univ.filter fun i => φ i = j).card

theorem nj_sum {n : ℕ} (φ : Fin n → Fin m) : ∑ j, nj φ j = n := by
  unfold nj
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin m))) (f := φ)
    fun i _ => mem_coe.2 (mem_univ (φ i))
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm

/-- **The mean of the failure conditions of one component** is at most `(2δ)^{n_j}`. -/
theorem mask_mean (hne : Hs.Nonempty) {n : ℕ} (φ : Fin n → Fin m) (j : Fin m) (bad : Hh → Prop) {δ : ℝ}
    (hδ : frac Hs bad ≤ δ) :
    ((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, ∏ i, (if φ i = j then ind (bad (η i)) else 1) ≤ δ ^ nj φ j := by
  have hc : (Hs.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 hne).ne'
  have h1 := hist_prod Hs (n := n) fun i h => if φ i = j then ind (bad h) else 1
  rw [h1]
  have h2 : ∀ i : Fin n, (Hs.card : ℝ)⁻¹ * ∑ h ∈ Hs, (if φ i = j then ind (bad h) else 1) =
      if φ i = j then frac Hs bad else 1 := by
    intro i
    by_cases h : φ i = j
    · have h3 : ∀ x ∈ Hs, (if φ i = j then ind (bad x) else 1) = ind (bad x) := fun x _ => if_pos h
      rw [if_pos h, sum_congr rfl h3]
      rfl
    · have h3 : ∀ x ∈ Hs, (if φ i = j then ind (bad x) else (1 : ℝ)) = 1 := fun x _ => if_neg h
      rw [if_neg h, sum_congr rfl h3, sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc]
  rw [prod_congr rfl fun i _ => h2 i, prod_ite, prod_const, prod_const_one, mul_one]
  exact pow_le_pow_left₀ (frac_nonneg _) hδ _

/-- The second moment of a masked amplitude: `a² ≤ ∑_D s_D 1[D selected]`, where a selected component fails at all trials
assigned to the role. -/
theorem second_moment (hne : Hs.Nonempty) {n : ℕ} (φ : Fin n → Fin m) (j : Fin m) {Dd : Type*} (t : Finset Dd)
    (sz : Dd → ℝ) (hsz : ∀ D ∈ t, 0 ≤ sz D) (bad : Dd → Hh → Prop) {δ σ2 : ℝ} (hδ : ∀ D ∈ t, frac Hs (bad D) ≤ δ)
    (hσ : ∑ D ∈ t, sz D ≤ σ2) (a : (Fin n → Hh) → ℝ)
    (ha : ∀ η ∈ hist Hs n, a η ^ 2 ≤ ∑ D ∈ t, sz D * ∏ i, (if φ i = j then ind (bad D (η i)) else 1)) (hδ0 : 0 ≤ δ) :
    ((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, a η ^ 2 ≤ δ ^ nj φ j * σ2 := by
  have hw : 0 ≤ ((Hs.card : ℝ)⁻¹) ^ n := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) n
  calc ((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, a η ^ 2
      ≤ ((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, ∑ D ∈ t, sz D * ∏ i, (if φ i = j then ind (bad D (η i)) else 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum ha) hw
    _ = ∑ D ∈ t, sz D * (((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, ∏ i, (if φ i = j then ind (bad D (η i)) else 1)) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun D _ => ?_
        rw [← mul_sum]
        ring
    _ ≤ ∑ D ∈ t, sz D * δ ^ nj φ j :=
        sum_le_sum fun D hD => mul_le_mul_of_nonneg_left (mask_mean hne φ j (bad D) (hδ D hD)) (hsz D hD)
    _ = δ ^ nj φ j * ∑ D ∈ t, sz D := by rw [← sum_mul, mul_comm]
    _ ≤ δ ^ nj φ j * σ2 := mul_le_mul_of_nonneg_left hσ (pow_nonneg hδ0 _)

/-- **Hölder with `m` factors.**  The amplitudes `a_j(η)` are bounded by `σ_j` and have second moments `δ^{n_j} σ_j²`. -/
theorem mask_holder {n : ℕ} (hm : 2 ≤ m) (φ : Fin n → Fin m) (a : Fin m → (Fin n → Hh) → ℝ) (σ : Fin m → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (ha0 : ∀ j, ∀ η ∈ hist Hs n, 0 ≤ a j η) (ha : ∀ j, ∀ η ∈ hist Hs n, a j η ≤ σ j)
    (hσ : ∀ j, 0 ≤ σ j) (h2 : ∀ j, ((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, a j η ^ 2 ≤ δ ^ nj φ j * σ j ^ 2) :
    ((Hs.card : ℝ)⁻¹) ^ n * ∑ η ∈ hist Hs n, ∏ j, a j η ≤ (δ ^ ((1 : ℝ) / m)) ^ n * ∏ j, σ j := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = ((Hs.card : ℝ)⁻¹) ^ n := ⟨_, rfl⟩
  have hω0 : 0 ≤ ω := by
    rw [hω]
    exact pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) n
  rw [← hω]
  -- the moments of order `m`
  have h3 : ∀ j, ∑ η ∈ hist Hs n, ω * a j η ^ m ≤ δ ^ nj φ j * σ j ^ m := by
    intro j
    have e : m = (m - 2) + 2 := by omega
    calc ∑ η ∈ hist Hs n, ω * a j η ^ m ≤ ∑ η ∈ hist Hs n, σ j ^ (m - 2) * (ω * a j η ^ 2) := by
          refine sum_le_sum fun η hη => ?_
          have h4 : a j η ^ m ≤ σ j ^ (m - 2) * a j η ^ 2 := by
            calc a j η ^ m = a j η ^ (m - 2) * a j η ^ 2 := by rw [← pow_add, ← e]
              _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha0 j η hη) (ha j η hη) _) (sq_nonneg _)
          calc ω * a j η ^ m ≤ ω * (σ j ^ (m - 2) * a j η ^ 2) := mul_le_mul_of_nonneg_left h4 hω0
            _ = _ := by ring
      _ = σ j ^ (m - 2) * (ω * ∑ η ∈ hist Hs n, a j η ^ 2) := by
          rw [← mul_sum]
          exact congrArg _ (mul_sum _ _ _).symm
      _ ≤ σ j ^ (m - 2) * (δ ^ nj φ j * σ j ^ 2) := by
          rw [hω]
          exact mul_le_mul_of_nonneg_left (h2 j) (pow_nonneg (hσ j) _)
      _ = δ ^ nj φ j * (σ j ^ (m - 2) * σ j ^ 2) := by ring
      _ = δ ^ nj φ j * σ j ^ m := by rw [← pow_add, ← e]
  -- the generalized Hölder inequality
  have h5 := Core.group_sum (univ : Finset (Fin m)) (hist Hs n) (fun j η => ω * a j η ^ m) (fun _ => (1 : ℝ) / m)
    (fun j _ η hη => mul_nonneg hω0 (pow_nonneg (ha0 j η hη) m)) (fun _ _ => (one_div_pos.2 hmR).le) (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hmR.ne'])
  have root : ∀ x : ℝ, 0 ≤ x → (x ^ m) ^ ((1 : ℝ) / m) = x := fun x hx => by
    rw [one_div]
    exact Real.pow_rpow_inv_natCast hx hm0
  have h6 : ∀ η ∈ hist Hs n, ∏ j, (ω * a j η ^ m) ^ ((1 : ℝ) / m) = ω * ∏ j, a j η := by
    intro η hη
    have h7 : ∀ j ∈ (univ : Finset (Fin m)), (ω * a j η ^ m) ^ ((1 : ℝ) / m) = ω ^ ((1 : ℝ) / m) * a j η := fun j _ => by
      rw [Real.mul_rpow hω0 (pow_nonneg (ha0 j η hη) m), root _ (ha0 j η hη)]
    rw [prod_congr rfl h7, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, one_div,
      Real.rpow_inv_natCast_pow hω0 hm0]
  rw [sum_congr rfl h6, ← mul_sum] at h5
  refine h5.trans ?_
  have h8 : ∀ j ∈ (univ : Finset (Fin m)), (∑ η ∈ hist Hs n, ω * a j η ^ m) ^ ((1 : ℝ) / m) ≤
      (δ ^ ((1 : ℝ) / m)) ^ nj φ j * σ j := by
    intro j _
    have h9 : 0 ≤ ∑ η ∈ hist Hs n, ω * a j η ^ m :=
      sum_nonneg fun η hη => mul_nonneg hω0 (pow_nonneg (ha0 j η hη) m)
    refine (Real.rpow_le_rpow h9 (h3 j) (one_div_pos.2 hmR).le).trans (le_of_eq ?_)
    rw [Real.mul_rpow (pow_nonneg hδ _) (pow_nonneg (hσ j) _), root _ (hσ j), ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul hδ, ← Real.rpow_mul hδ, mul_comm ((nj φ j : ℕ) : ℝ)]
  refine (prod_le_prod₀ (fun j _ => Real.rpow_nonneg (sum_nonneg fun η hη =>
    mul_nonneg hω0 (pow_nonneg (ha0 j η hη) m)) _) h8).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, nj_sum]

/-- **The sum over the assignments of `n` failures and over `n`** is bounded once `m (2δ)^{1/m} ≤ 1/2`. -/
theorem mask_total {δ Y : ℝ} (hδ : 0 ≤ δ) (hY : 0 ≤ Y) (hsm : (m : ℝ) * δ ^ ((1 : ℝ) / m) ≤ 1 / 2) (Nn : ℕ) :
    ∑ n ∈ range Nn, ∑ _φ : Fin n → Fin m, (δ ^ ((1 : ℝ) / m)) ^ n * Y ≤ 2 * Y := by
  have h0 : 0 ≤ (m : ℝ) * δ ^ ((1 : ℝ) / m) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hδ _)
  have h1 : ∀ n ∈ range Nn, ∑ _φ : Fin n → Fin m, (δ ^ ((1 : ℝ) / m)) ^ n * Y ≤ (1 / 2 : ℝ) ^ n * Y := by
    intro n _
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hsm n) hY
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le Nn) hY

end

end TrilinearHilbert.Manuscript.Mask1

/-!
# Proposition 9.2 (pp. 87-88): the data of the sparse-count lemma

* `hor_gap` — the gap (23) of a nonexceptional primary gives, for the integer shifts in the Fourier box, a projection `π` with
  the tiny/huge alternative (`Freq.Gap`): the kernel of `π` is `K_B ∩ ℤ^d`;
* `pure_gap` — the wide pure-shift gap of Lemma 9.1;
* `sep_of_25` — equation (25) in the coordinates `ζ = ξ/36`;
* `structure Cfg` — the tested label tuples of one group, for fixed height, types, bands and bins; `Cfg.Ok`;
* `annulus` — equation (35), from the tests (31) and from the test in three core roles;
* `win_disjoint`, `side_count` — disjoint windows and Parseval: the incidence budget of the side role;
* **`prop_9_2`** — both inequalities of (34), with `p₀ = 1 - 1/4160`.
-/

namespace TrilinearHilbert.Manuscript.Freq

open MeasureTheory Finset
open Chart Cramer
open MeanZero (gs gs_pos)
open scoped Classical

noncomputable section

/-! ### The gap of a nonexceptional primary -/

variable {d : ℕ} {I : Type*} [Fintype I]

/-- The rational vector `n / L`. -/
def rv (Lq : ℕ) (n : Fin d → ℤ) : Fin d → ℚ := fun i => (n i : ℚ) / (Lq : ℚ)

theorem rv_add (Lq : ℕ) (n m : Fin d → ℤ) : rv Lq (n + m) = rv Lq n + rv Lq m := by
  funext i
  show ((n i + m i : ℤ) : ℚ) / Lq = (n i : ℚ) / Lq + (m i : ℚ) / Lq
  rw [Int.cast_add, add_div]

theorem rv_smul (Lq : ℕ) (a : ℤ) (n : Fin d → ℤ) : rv Lq (a • n) = (a : ℚ) • rv Lq n := by
  funext i
  show ((a • n i : ℤ) : ℚ) / Lq = (a : ℚ) * ((n i : ℚ) / Lq)
  rw [smul_eq_mul, Int.cast_mul, mul_div_assoc]

theorem rv_zero (Lq : ℕ) : rv Lq (0 : Fin d → ℤ) = 0 := by
  funext i
  show (((0 : ℤ)) : ℚ) / Lq = 0
  rw [Int.cast_zero, zero_div]

/-- The integer vectors in the rational tiny space. -/
def tinyZ (Lq : ℕ) (V : Submodule ℚ (Fin d → ℚ)) : Submodule ℤ (Fin d → ℤ) where
  carrier := {n | rv Lq n ∈ V}
  add_mem' := fun {n m} hn hm => by
    show rv Lq (n + m) ∈ V
    rw [rv_add]
    exact V.add_mem hn hm
  zero_mem' := by
    show rv Lq 0 ∈ V
    rw [rv_zero]
    exact V.zero_mem
  smul_mem' := fun a n hn => by
    show rv Lq (a • n) ∈ V
    rw [rv_smul]
    exact V.smul_mem _ hn

theorem tinyZ_sat (Lq : ℕ) (V : Submodule ℚ (Fin d → ℚ)) (a : ℤ) (n : Fin d → ℤ) (ha : a ≠ 0) (h : a • n ∈ tinyZ Lq V) :
    n ∈ tinyZ Lq V := by
  have h1 : rv Lq (a • n) ∈ V := h
  rw [rv_smul] at h1
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have h2 := V.smul_mem ((a : ℚ)⁻¹) h1
  rw [smul_smul, inv_mul_cancel₀ ha', one_smul] at h2
  exact h2

/-- **The projection `π` and the tiny/huge alternative from (23).**  `φ` embeds the horizontal coordinates in the parameter
space of the primary, and the shifts in the box have height at most `H`. -/
theorem hor_gap (φ : (Fin d → ℚ) →ₗ[ℚ] (I → ℚ)) (hφ : Function.Injective φ) {H : ℕ} (hH : 1 ≤ H) {T rV rT : ℝ} {Θ : I → ℝ}
    (hrT : 0 < rT) (hrV : rT ≤ rV) (hT : Tiny.sepC I H ≤ T) (hT0 : 0 < T) (hgap : Tiny.Gap H T rV rT Θ) {ξ : Fin d → ℝ}
    {Lq : ℕ} (hev : ∀ n : Fin d → ℤ, Tiny.ev Θ (φ (rv Lq n)) = progressionShift n ξ) {B : ℝ}
    (hbox : ∀ n, progressionShiftBound n B → VH H (φ (rv Lq n))) :
    ∃ (k : ℕ) (pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)), Function.Surjective pr ∧
      ∀ r ε U : ℝ, rT ≤ r → r ≤ rV → T⁻¹ ≤ ε → U < T → Gap pr ξ r B ε U := by
  obtain ⟨k, pr, hker, hsur⟩ := exists_proj (tinyZ Lq (Tiny.tinySpan φ H T rV Θ)) (tinyZ_sat Lq _)
  refine ⟨k, pr, hsur, fun r ε U h1 h2 h3 h4 => ⟨fun n hn h0 => ?_, fun n hn h0 => ?_⟩⟩
  · have hr0 : 0 < r := hrT.trans_le h1
    have hrV0 : 0 < rV := hrT.trans_le hrV
    have hm : rv Lq n ∈ Tiny.tinySpan φ H T rV Θ := by
      have h5 : n ∈ LinearMap.ker pr := LinearMap.mem_ker.2 h0
      rw [hker] at h5
      exact h5
    have h6 := Tiny.tiny_of_mem φ hφ hH hrT hrV hT hgap (hbox n hn) hm
    rw [hev] at h6
    calc r * |progressionShift n ξ| ≤ rV * (T⁻¹ / rV) := mul_le_mul h2 h6 (abs_nonneg _) hrV0.le
      _ = T⁻¹ := mul_div_cancel₀ _ hrV0.ne'
      _ ≤ ε := h3
  · have hr0 : 0 < r := hrT.trans_le h1
    have hm : ¬ |Tiny.ev Θ (φ (rv Lq n))| ≤ T⁻¹ / rV := by
      intro h5
      have h6 : n ∈ tinyZ Lq (Tiny.tinySpan φ H T rV Θ) := Tiny.mem_tinySpan (hbox n hn) h5
      rw [← hker] at h6
      exact h0 (LinearMap.mem_ker.1 h6)
    have h7 := (hgap _ (hbox n hn)).resolve_left hm
    rw [hev] at h7
    calc U < T := h4
      _ = rT * (T / rT) := (mul_div_cancel₀ _ hrT.ne').symm
      _ ≤ r * |progressionShift n ξ| := mul_le_mul h1 h7 (div_pos hT0 hrT).le hr0.le

/-- **The pure-shift gap** of Lemma 9.1 at a depth inside the block. -/
theorem pure_gap (φ : (Fin d → ℚ) →ₗ[ℚ] (I → ℚ)) {H : ℕ} {T rV rT : ℝ} {Θ : I → ℝ} (hrT : 0 < rT)
    (hgap : Tiny.Gap H T rV rT Θ) {ζ : Fin d → ℝ} {Lq : ℕ}
    (hev : ∀ n : Fin d → ℤ, Tiny.ev Θ (φ (rv Lq n)) = progressionShift n ζ) {Qb : ℝ}
    (hbox : ∀ n, progressionShiftBound n Qb → VH H (φ (rv Lq n))) {r μ ν : ℝ} (h1 : rT ≤ r) (h2 : r ≤ rV) (hT : 0 < T)
    (hμ : 1000 < μ * T) (hν : 1000 * ν < T) (n : Fin d → ℤ) (hn : progressionShiftBound n Qb) :
    ¬ (μ * (1 / r) / 1000 ≤ |progressionShift n ζ| ∧ |progressionShift n ζ| ≤ 1000 * ν * (1 / r)) := by
  have hr0 : 0 < r := hrT.trans_le h1
  have hi : 0 < 1 / r := one_div_pos.2 hr0
  rintro ⟨g1, g2⟩
  have h3 := hgap _ (hbox n hn)
  rw [hev] at h3
  rcases h3 with h | h
  · have h4 : T⁻¹ / rV ≤ T⁻¹ * (1 / r) := by
      rw [← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left (inv_pos.2 hT).le hr0 h2
    have h5 : T⁻¹ < μ / 1000 := by
      rw [inv_eq_one_div, div_lt_div_iff₀ hT (by norm_num)]
      linarith
    have h6 : T⁻¹ * (1 / r) < μ / 1000 * (1 / r) := mul_lt_mul_of_pos_right h5 hi
    have h7 : μ * (1 / r) / 1000 = μ / 1000 * (1 / r) := by ring
    linarith
  · have h4 : T * (1 / r) ≤ T / rT := by
      rw [← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left hT.le hrT h1
    have h5 : 1000 * ν * (1 / r) < T * (1 / r) := mul_lt_mul_of_pos_right hν hi
    linarith

/-! ### Separation -/

/-- **Equation (25) in the coordinates of Lemma 9.1.**  `ϑ/6^h` is the vector of the shifts at height `h`, and
`ζ = 6^(δ) ϑ/6^h` with `δ = Δ - 2`. -/
theorem sep_of_25 {ϑ : Fin d → ℝ} {h δ : ℕ} {E Qb Sg R x : ℝ} (hQ : 6 ^ δ * Qb ≤ E)
    (h25 : ∀ n : Fin d → ℤ, progressionShiftBound n E → Sg * R < |x + progressionShift n fun i => ϑ i / 6 ^ h|) (n : Fin d → ℤ)
    (hn : progressionShiftBound n Qb) : Sg * R < |x + progressionShift n fun i => 6 ^ δ * (ϑ i / 6 ^ h)| := by
  have h1 := h25 (((6 ^ δ : ℕ) : ℤ) • n) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
    have e : |(((6 ^ δ : ℕ) : ℤ) : ℝ)| = 6 ^ δ := by
      rw [Int.cast_natCast, Nat.cast_pow, abs_of_nonneg (by positivity)]
      norm_num
    rw [e]
    exact (mul_le_mul_of_nonneg_left (hn i) (by positivity)).trans hQ
  have h2 : progressionShift (((6 ^ δ : ℕ) : ℤ) • n) (fun i => ϑ i / 6 ^ h) = progressionShift n fun i => 6 ^ δ * (ϑ i / 6 ^ h) := by
    rw [sh_smul, Int.cast_natCast, Nat.cast_pow]
    unfold progressionShift
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [h2] at h1
  exact h1

/-! ### The configuration -/

/-- **The tested label tuples of one group**, at a fixed path point, height, types, frequency bands and amplitude bins.  A
label is identified with its instantaneous frequency at the path point. -/
structure Cfg (d : ℕ) where
  core : Finset (Fin 4)
  lab : Fin 4 → Finset ℝ
  scl : Finset ℕ
  tup : ℕ → Finset ProgressionTuple
  bS : ℕ → ℝ

/-- The horizontal vector of Lemma 9.1. -/
def ze (ξ : Fin d → ℝ) (i : Fin d) : ℝ := ξ i / 36

theorem ze_shift (ξ : Fin d → ℝ) (n : Fin d → ℤ) : 36 * progressionShift n (ze ξ) = progressionShift n ξ := by
  unfold progressionShift ze
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The input of the finite lemma. -/
def Cfg.D (𝒞 : Cfg d) (w : ℝ) (ξ : Fin d → ℝ) (μ ν B Qb Sg M Lc : ℝ) : ProgressionFamily d where
  core := 𝒞.core
  labels := 𝒞.lab
  scales := 𝒞.scl.image fun s : ℕ => (s : ℤ)
  tuples := fun z => 𝒞.tup z.toNat
  zeta := ze ξ
  R0 := 1 / w
  M := M
  L := Lc
  B := 4 * B
  μ := μ
  ν := 4 * ν
  Q := Qb
  Sig := Sg
  sideBudget := fun z => 𝒞.bS z.toNat

/-- **What the frequency tests, (25) and (23) give.** -/
structure Cfg.Ok (𝒞 : Cfg d) (w : ℝ) (ξ : Fin d → ℝ) (μ ν B Qb Sg : ℝ) : Prop where
  cores : 𝒞.core = univ ∨ ∃ l, 𝒞.core = univ.erase l
  w0 : 0 < w
  μ0 : 0 < μ
  μ1 : μ ≤ 1
  ν1 : 1 ≤ ν
  B1 : 1 ≤ B
  lab : ∀ s ∈ 𝒞.scl, ∀ a ∈ 𝒞.tup s, (∀ i ∈ 𝒞.core, a i ∈ 𝒞.lab i) ∧ ∀ i ∉ 𝒞.core, a i = 0
  /-- equation (25) -/
  sep : ∀ i ∈ 𝒞.core, ∀ s ∈ 𝒞.scl, ∀ t ∈ 𝒞.scl, ∀ a ∈ 𝒞.tup s, ∀ b ∈ 𝒞.tup t, a i ≠ b i →
    ∀ n : Fin d → ℤ, progressionShiftBound n Qb → Sg * max (1 / gs w s) (1 / gs w t) < |a i - b i + progressionShift n (ze ξ)|
  /-- the tests (31), four core roles -/
  four : 𝒞.core = univ → ∀ s ∈ 𝒞.scl, ∀ a ∈ 𝒞.tup s, ∃ n m : Fin d → ℤ, progressionShiftBound n B ∧ progressionShiftBound m B ∧
    μ ≤ dl4 (gs w s * (∑ j, a j + progressionShift n ξ)) (gs w s * (∑ j : Fin 4, (j.val : ℝ) * a j + progressionShift m ξ)) ∧
    nu (gs w s * (∑ j, a j + progressionShift n ξ)) (gs w s * (∑ j : Fin 4, (j.val : ℝ) * a j + progressionShift m ξ)) ≤ ν
  /-- the test of the second frequency, three core roles -/
  three : ∀ l, 𝒞.core = univ.erase l → ∀ s ∈ 𝒞.scl, ∀ a ∈ 𝒞.tup s, ∃ m : Fin d → ℤ, progressionShiftBound m B ∧
    μ ≤ |gs w s * (∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * a j + progressionShift m ξ)| ∧
    |gs w s * (∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * a j + progressionShift m ξ)| ≤ ν
  /-- the pure-shift gap at every occupied depth -/
  gap : ∀ s ∈ 𝒞.scl, (𝒞.tup s).Nonempty → ∀ n : Fin d → ℤ, progressionShiftBound n Qb →
    ¬ (μ * (1 / gs w s) / 1000 ≤ |progressionShift n (ze ξ)| ∧ |progressionShift n (ze ξ)| ≤ 1000 * (4 * ν) * (1 / gs w s))
  /-- the incidence budget of the side role -/
  b0 : ∀ s ∈ 𝒞.scl, 0 ≤ 𝒞.bS s
  inc : ∀ l, 𝒞.core = univ.erase l → ∀ s ∈ 𝒞.scl, ∀ i ∈ 𝒞.core, ∀ a ∈ 𝒞.lab i,
    (((𝒞.tup s).filter fun t => t i = a).card : ℝ) ≤ 𝒞.bS s

section Derive

variable {𝒞 : Cfg d} {w : ℝ} {ξ : Fin d → ℝ} {μ ν B Qb Sg M Lc : ℝ}

theorem radius_eq (hw : 0 < w) (s : ℕ) : (𝒞.D w ξ μ ν B Qb Sg M Lc).radius (s : ℤ) = 1 / gs w s := by
  show 1 / w * (2 : ℝ) ^ ((s : ℕ) : ℤ) = 1 / (w / 2 ^ s)
  rw [zpow_natCast, one_div_div, one_div, inv_mul_eq_div]

/-- A set of three roles omitting `l` is the complement of `l`. -/
theorem triple_eq {T : Finset (Fin 4)} (hT : T.card = 3) {l : Fin 4} (hl : l ∉ T) : T = univ.erase l := by
  refine eq_of_subset_of_card_le (fun i hi => mem_erase.2 ⟨fun e => hl (e ▸ hi), mem_univ i⟩) ?_
  rw [card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin, hT]

/-- The sum over a triple is the sum over all roles, since the coefficient of the excluded role is zero. -/
theorem triple_sum (l : Fin 4) (a : ProgressionTuple) :
    ∑ i ∈ univ.erase l, ((i.val : ℝ) - (l.val : ℝ)) * a i = ∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * a j := by
  rw [← add_sum_erase univ (fun j : Fin 4 => ((j.val : ℝ) - (l.val : ℝ)) * a j) (mem_univ l), sub_self, zero_mul, zero_add]

/-- **Equation (35).** -/
theorem annulus (H : 𝒞.Ok w ξ μ ν B Qb Sg) {s : ℕ} (hs : s ∈ 𝒞.scl) {a : ProgressionTuple} (ha : a ∈ 𝒞.tup s) {T : Finset (Fin 4)}
    (hTc : T ⊆ 𝒞.core) (hT : T.card = 3) {l : Fin 4} (hl : l ∉ T) :
    ∃ n : Fin d → ℤ, progressionShiftBound n (4 * B) ∧
      μ * (1 / gs w s) ≤ |(∑ i ∈ T, ((i.val : ℝ) - (l.val : ℝ)) * a i) + 36 * progressionShift n (ze ξ)| ∧
      |(∑ i ∈ T, ((i.val : ℝ) - (l.val : ℝ)) * a i) + 36 * progressionShift n (ze ξ)| ≤ 4 * ν * (1 / gs w s) := by
  have hg := gs_pos H.w0 s
  have hTe := triple_eq hT hl
  have hB := H.B1
  have hν := H.ν1
  -- from a test at normalized scale one
  have key : ∀ n : Fin d → ℤ, progressionShiftBound n (4 * B) → ∀ X : ℝ,
      X = ∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * a j + progressionShift n ξ → μ ≤ |gs w s * X| → |gs w s * X| ≤ 4 * ν →
      ∃ n : Fin d → ℤ, progressionShiftBound n (4 * B) ∧
        μ * (1 / gs w s) ≤ |(∑ i ∈ T, ((i.val : ℝ) - (l.val : ℝ)) * a i) + 36 * progressionShift n (ze ξ)| ∧
        |(∑ i ∈ T, ((i.val : ℝ) - (l.val : ℝ)) * a i) + 36 * progressionShift n (ze ξ)| ≤ 4 * ν * (1 / gs w s) := by
    intro n hn X hX h1 h2
    refine ⟨n, hn, ?_⟩
    rw [ze_shift, hTe, triple_sum, ← hX]
    rw [abs_mul, abs_of_pos hg] at h1 h2
    constructor
    · rw [mul_one_div, div_le_iff₀ hg, mul_comm]
      exact h1
    · rw [mul_one_div, le_div_iff₀ hg, mul_comm]
      exact h2
  by_cases hc : 𝒞.core = univ
  · obtain ⟨n, m, hn, hm, h1, h2⟩ := H.four hc s hs a ha
    obtain ⟨q, hq⟩ : ∃ q, q = gs w s * (∑ j, a j + progressionShift n ξ) := ⟨_, rfl⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = gs w s * (∑ j : Fin 4, (j.val : ℝ) * a j + progressionShift m ξ) := ⟨_, rfl⟩
    rw [← hq, ← hτ] at h1 h2
    have hl3 : (l.val : ℝ) ≤ 3 := by
      have : l.val ≤ 3 := Nat.lt_succ_iff.1 l.isLt
      exact_mod_cast this
    have hl0 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
    have hbd : progressionShiftBound (m - ((l.val : ℕ) : ℤ) • n) (4 * B) := by
      have h3 : progressionShiftBound (((l.val : ℕ) : ℤ) • n) (3 * B) := fun i => by
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg hl0]
        exact mul_le_mul hl3 (hn i) (abs_nonneg _) (by norm_num)
      intro i
      refine (bd_sub hm h3 i).trans (by linarith)
    have hval : gs w s * (∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * a j + progressionShift (m - ((l.val : ℕ) : ℤ) • n) ξ) =
        τ - (l.val : ℝ) * q := by
      have h4 : ∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * a j =
          ∑ j : Fin 4, (j.val : ℝ) * a j - (l.val : ℝ) * ∑ j, a j := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [h4, sh_sub, sh_smul, Int.cast_natCast, hτ, hq]
      ring
    refine key _ hbd _ rfl ?_ ?_
    · rw [hval]
      exact h1.trans (dl4_le q τ l)
    · rw [hval]
      have m1 : |q| ≤ nu q τ := (le_max_left _ _).trans (le_max_right _ _)
      have m2 : |τ| ≤ nu q τ := (le_max_right _ _).trans (le_max_right _ _)
      calc |τ - (l.val : ℝ) * q| = |τ + -((l.val : ℝ) * q)| := by rw [sub_eq_add_neg]
        _ ≤ |τ| + |-((l.val : ℝ) * q)| := abs_add_le _ _
        _ = |τ| + (l.val : ℝ) * |q| := by rw [abs_neg, abs_mul, abs_of_nonneg hl0]
        _ ≤ ν + 3 * ν := add_le_add (m2.trans h2) (mul_le_mul hl3 (m1.trans h2) (abs_nonneg _) (by norm_num))
        _ = 4 * ν := by ring
  · obtain ⟨l', hl'⟩ := H.cores.resolve_left hc
    have he : l = l' := by
      have h3 : T = univ.erase l' := triple_eq hT fun h => by
        have h4 := hTc h
        rw [hl'] at h4
        exact (mem_erase.1 h4).1 rfl
      by_contra hne
      have h5 : l ∈ univ.erase l' := mem_erase.2 ⟨hne, mem_univ l⟩
      rw [← h3] at h5
      exact hl h5
    rw [← he] at hl'
    obtain ⟨m, hm, h1, h2⟩ := H.three l hl' s hs a ha
    exact key m (fun i => (hm i).trans (by linarith)) _ rfl h1 (h2.trans (by linarith))

/-- **The frequency tests of the project's finite lemma.** -/
theorem Cfg.Ok.tests (H : 𝒞.Ok w ξ μ ν B Qb Sg) (hQ : 288 * B ≤ Qb) (hS : 8 * ν ≤ Sg) :
    FrequencyTests (𝒞.D w ξ μ ν B Qb Sg M Lc) where
  core_card := by
    show 𝒞.core.card = 3 ∨ 𝒞.core.card = 4
    rcases H.cores with h | ⟨l, h⟩
    · right
      rw [h, card_univ, Fintype.card_fin]
    · left
      rw [h, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]
  radius_pos := one_div_pos.2 H.w0
  mu_pos := H.μ0
  mu_le := H.μ1
  nu_ge := by
    show 1 ≤ 4 * ν
    linarith [H.ν1]
  B_ge := by
    show 1 ≤ 4 * B
    linarith [H.B1]
  tuple_labels := fun z hz a ha => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    exact H.lab s hs a ha
  separated := fun i hi z hz z' hz' a ha b hb hab n hn => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz'
    rw [radius_eq H.w0, radius_eq H.w0]
    exact H.sep i hi s hs t ht a ha b hb hab n hn
  annular := fun z hz a ha T hTc hT l hl => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    rw [radius_eq H.w0]
    exact annulus H hs ha hTc hT hl
  shift_margin := by
    show 72 * (4 * B) ≤ Qb
    linarith
  separation_margin := by
    show 2 * (4 * ν) ≤ Sg
    linarith

/-- The size `M_i^G`: the number of labels of a core role, the square budget of the side role. -/
def Cfg.sz (𝒞 : Cfg d) (i : Fin 4) : ℝ := if i ∈ 𝒞.core then ((𝒞.lab i).card : ℝ) else ∑ s ∈ 𝒞.scl, 𝒞.bS s

/-- The number of tested tuples at a depth. -/
def Cfg.N (𝒞 : Cfg d) (s : ℕ) : ℝ := ((𝒞.tup s).card : ℝ)

theorem Cfg.N_nonneg (𝒞 : Cfg d) (s : ℕ) : 0 ≤ 𝒞.N s := Nat.cast_nonneg _

/-- A sum over the scales of the finite lemma. -/
theorem scl_sum (f : ℝ → ℝ) :
    ∑ z ∈ (𝒞.D w ξ μ ν B Qb Sg M Lc).scales, f ((𝒞.D w ξ μ ν B Qb Sg M Lc).count z : ℝ) = ∑ s ∈ 𝒞.scl, f (𝒞.N s) := by
  show ∑ z ∈ 𝒞.scl.image (fun s : ℕ => (s : ℤ)), f ((𝒞.tup z.toNat).card : ℝ) = _
  rw [sum_image fun s _ t _ h => Nat.cast_injective (R := ℤ) h]
  rfl

theorem scl_bud : ∑ z ∈ (𝒞.D w ξ μ ν B Qb Sg M Lc).scales, (𝒞.D w ξ μ ν B Qb Sg M Lc).sideBudget z = ∑ s ∈ 𝒞.scl, 𝒞.bS s := by
  show ∑ z ∈ 𝒞.scl.image (fun s : ℕ => (s : ℤ)), 𝒞.bS z.toNat = _
  rw [sum_image fun s _ t _ h => Nat.cast_injective (R := ℤ) h]
  rfl

/-- All hypotheses of Lemma 9.1. -/
theorem Cfg.Ok.sparse (H : 𝒞.Ok w ξ μ ν B Qb Sg) {Cres : ℝ} {Bn : ℕ} (hBn : 1 ≤ Bn) (hBB : 4 * B ≤ Bn)
    (hQ : 288 * B ≤ Qb) (hS : 8 * ν ≤ Sg) (hL : heightBudget d Bn μ (4 * ν) ≤ Lc) (hM : 1 ≤ M)
    (hsz : ∀ i, 𝒞.sz i ≤ M) (hQr : Cres * ((d : ℝ) + 1) ^ 2 * (4 * B) ≤ Qb) (hSr : Cres * ((d : ℝ) + 1) ^ 2 * (4 * ν) ≤ Sg) :
    SparseHypotheses (𝒞.D w ξ μ ν B Qb Sg M Lc) Cres 1000 := by
  have side : 𝒞.core.card = 3 → ∃ l, 𝒞.core = univ.erase l := by
    intro h
    rcases H.cores with h' | h'
    · rw [h', card_univ, Fintype.card_fin] at h
      omega
    · exact h'
  refine sparse_hypotheses _ (H.tests hQ hS) Cres Bn hBn hBB hL hM (fun i hi => ?_) (fun z hz => ?_) (fun hc => ?_)
    (fun hc z hz i hi a ha => ?_) (fun z hz hne n hn => ?_) hQr hSr
  · have h1 := hsz i
    unfold Cfg.sz at h1
    rw [if_pos (show i ∈ 𝒞.core from hi)] at h1
    exact h1
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    exact H.b0 s hs
  · obtain ⟨l, hl⟩ := side hc
    have h1 := hsz l
    unfold Cfg.sz at h1
    have h2 : l ∉ 𝒞.core := fun h => by
      rw [hl] at h
      exact (mem_erase.1 h).1 rfl
    rw [if_neg h2] at h1
    rw [scl_bud]
    exact h1
  · obtain ⟨l, hl⟩ := side hc
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    have h1 := H.inc l hl s hs i hi a ha
    refine le_trans (le_of_eq ?_) h1
    unfold labelIncidence
    refine congrArg _ (congrArg Finset.card ?_)
    ext t
    rw [mem_filter, mem_filter]
    exact Iff.rfl
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    rw [radius_eq H.w0]
    exact H.gap s hs hne n hn

end Derive

/-! ### The incidence budget of the side role -/

/-- **Two tuples with a common core label and overlapping windows coincide** in a further core role `j`. -/
theorem win_disjoint {ξ : Fin d → ℝ} {r ν Λ B Qb Sg : ℝ} (hr : 0 < r) {l j k' : Fin 4} (hjk : j ≠ k') {t t' : ProgressionTuple}
    -- the other roles agree
    (hQ : ∑ i, t i - ∑ i, t' i = (t j - t' j) + (t k' - t' k'))
    (hTe : ∑ i : Fin 4, ((i.val : ℝ) - (l.val : ℝ)) * t i - ∑ i : Fin 4, ((i.val : ℝ) - (l.val : ℝ)) * t' i =
      ((j.val : ℝ) - (l.val : ℝ)) * (t j - t' j) + ((k'.val : ℝ) - (l.val : ℝ)) * (t k' - t' k'))
    {m m' : Fin d → ℤ} (hm : progressionShiftBound m B) (hm' : progressionShiftBound m' B)
    (hβ : |r * (∑ i : Fin 4, ((i.val : ℝ) - (l.val : ℝ)) * t i + progressionShift m ξ)| ≤ ν)
    (hβ' : |r * (∑ i : Fin 4, ((i.val : ℝ) - (l.val : ℝ)) * t' i + progressionShift m' ξ)| ≤ ν)
    {z : ℤ} (hz : win ξ r (∑ i, t i) B Λ z) (hz' : win ξ r (∑ i, t' i) B Λ z) (hB : 0 ≤ B) (hQb : 288 * B ≤ Qb)
    (hSg : 6 * Λ + 2 * ν ≤ Sg)
    (hsep : t j ≠ t' j → ∀ n : Fin d → ℤ, progressionShiftBound n Qb → Sg * (1 / r) < |t j - t' j + progressionShift n (ze ξ)|) :
    t j = t' j := by
  by_contra hne
  obtain ⟨n, hn, h1⟩ := hz
  obtain ⟨n', hn', h2⟩ := hz'
  obtain ⟨x, hx⟩ : ∃ x, x = t j - t' j := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = t k' - t' k' := ⟨_, rfl⟩
  rw [← hx, ← hy] at hQ hTe
  -- the divisor
  obtain ⟨c, hc1, hc2, hc3⟩ := role_divisor k' j hjk.symm
  obtain ⟨cl, hcl⟩ : ∃ cl : ℤ, cl = (k'.val : ℤ) - (l.val : ℤ) := ⟨_, rfl⟩
  have hclR : (cl : ℝ) = (k'.val : ℝ) - (l.val : ℝ) := by
    rw [hcl]
    push_cast
    ring
  have hcl3 : |(cl : ℝ)| ≤ 3 := by
    rw [hclR]
    have a1 : (k'.val : ℝ) ≤ 3 := by
      have : k'.val ≤ 3 := Nat.lt_succ_iff.1 k'.isLt
      exact_mod_cast this
    have a2 : (l.val : ℝ) ≤ 3 := by
      have : l.val ≤ 3 := Nat.lt_succ_iff.1 l.isLt
      exact_mod_cast this
    have a3 : (0 : ℝ) ≤ k'.val := Nat.cast_nonneg _
    have a4 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hc6 : |(c : ℝ)| ≤ 6 := by exact_mod_cast hc1
  -- the combined shift
  obtain ⟨p, hp⟩ : ∃ p : Fin d → ℤ, p = cl • (n - n') - (m - m') := ⟨_, rfl⟩
  have hpb : progressionShiftBound p (8 * B) := by
    rw [hp]
    have b1 : progressionShiftBound (cl • (n - n')) (3 * (B + B)) := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
      exact mul_le_mul hcl3 (bd_sub hn hn' i) (abs_nonneg _) (by norm_num)
    intro i
    exact (bd_sub b1 (bd_sub hm hm') i).trans (by linarith)
  have hNb : progressionShiftBound ((6 * c) • p) Qb := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul, abs_mul, abs_mul]
    have b2 : |((6 : ℤ) : ℝ)| = 6 := by norm_num
    rw [b2]
    calc 6 * |(c : ℝ)| * |(p i : ℝ)| ≤ 6 * 6 * (8 * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc6 (by norm_num)) (hpb i) (abs_nonneg _) (by norm_num)
      _ = 288 * B := by ring
      _ ≤ Qb := hQb
  -- the two linear relations
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = r * (x + y + progressionShift (n - n') ξ) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = r * (((j.val : ℝ) - (l.val : ℝ)) * x + ((k'.val : ℝ) - (l.val : ℝ)) * y + progressionShift (m - m') ξ) :=
    ⟨_, rfl⟩
  have hA1 : |A₁| ≤ 2 * Λ := by
    have e : A₁ = ((z : ℝ) / 16 + r * (∑ i, t i + progressionShift n ξ)) + -((z : ℝ) / 16 + r * (∑ i, t' i + progressionShift n' ξ)) := by
      rw [hA₁, ← hQ, sh_sub]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have hA2 : |A₂| ≤ 2 * ν := by
    have e : A₂ = r * (∑ i : Fin 4, ((i.val : ℝ) - (l.val : ℝ)) * t i + progressionShift m ξ) +
        -(r * (∑ i : Fin 4, ((i.val : ℝ) - (l.val : ℝ)) * t' i + progressionShift m' ξ)) := by
      rw [hA₂, ← hTe, sh_sub]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  -- elimination of the other label
  have hel : r * (((k'.val : ℝ) - (j.val : ℝ)) * x + progressionShift p ξ) = (cl : ℝ) * A₁ - A₂ := by
    rw [hp, sh_sub, sh_smul, hA₁, hA₂, hclR]
    ring
  have hdiv : ((k'.val : ℝ) - (j.val : ℝ)) * (x + progressionShift ((6 * c) • p) (ze ξ)) =
      ((k'.val : ℝ) - (j.val : ℝ)) * x + progressionShift p ξ := by
    rw [sh_smul, ← ze_shift ξ p, Int.cast_mul]
    have b3 : ((6 : ℤ) : ℝ) = 6 := by norm_num
    rw [b3]
    linear_combination (6 * progressionShift p (ze ξ)) * hc2
  have h3 : r * |x + progressionShift ((6 * c) • p) (ze ξ)| ≤ 6 * Λ + 2 * ν := by
    calc r * |x + progressionShift ((6 * c) • p) (ze ξ)|
        ≤ r * (|(k'.val : ℝ) - (j.val : ℝ)| * |x + progressionShift ((6 * c) • p) (ze ξ)|) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hc3) hr.le
      _ = |r * (((k'.val : ℝ) - (j.val : ℝ)) * x + progressionShift p ξ)| := by
          rw [← hdiv, abs_mul, abs_mul, abs_of_pos hr]
      _ = |(cl : ℝ) * A₁ + -A₂| := by rw [hel, sub_eq_add_neg]
      _ ≤ |(cl : ℝ) * A₁| + |-A₂| := abs_add_le _ _
      _ ≤ 3 * (2 * Λ) + 2 * ν := by
          rw [abs_neg, abs_mul]
          exact add_le_add (mul_le_mul hcl3 hA1 (abs_nonneg _) (by norm_num)) hA2
      _ = 6 * Λ + 2 * ν := by ring
  have h4 := hsep hne _ hNb
  rw [← hx, mul_one_div, div_lt_iff₀ hr, mul_comm] at h4
  linarith

/-- **Parseval with disjoint windows**, averaged over the fresh offset `ω`: a set of tuples whose windows are pairwise
disjoint, each with mean mass at least `σ²`, has at most `S/σ²` elements. -/
theorem side_count {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) {Tt : Type*} (s : Finset Tt) {ξ : Fin d → ℝ}
    {r B Λ : ℝ} (Q : Tt → ℝ) (hdis : ∀ t ∈ s, ∀ t' ∈ s, t ≠ t' → ∀ z, win ξ r (Q t) B Λ z → ¬ win ξ r (Q t') B Λ z)
    {c : Ω → ℤ → ℂ} (hc : ∀ ω, Summable fun m => ‖c ω m‖ ^ 2) {σ2 Sz : ℝ} (hσ : 0 < σ2)
    (hi : ∀ t ∈ s, Integrable (fun ω => wmass ξ r (Q t) B Λ (c ω)) Pr)
    (hi' : Integrable (fun ω => ∑' m, ‖c ω m‖ ^ 2) Pr)
    (hlow : ∀ t ∈ s, σ2 ≤ ∫ ω, wmass ξ r (Q t) B Λ (c ω) ∂Pr) (hup : ∫ ω, ∑' m, ‖c ω m‖ ^ 2 ∂Pr ≤ Sz) :
    (s.card : ℝ) ≤ Sz / σ2 := by
  have h1 : ∀ ω, ∑ t ∈ s, wmass ξ r (Q t) B Λ (c ω) ≤ ∑' m, ‖c ω m‖ ^ 2 := by
    intro ω
    unfold wmass
    rw [← Summable.tsum_finsetSum fun t _ => wmass_sum (hc ω)]
    refine (summable_sum fun t _ => wmass_sum (hc ω)).tsum_le_tsum (fun m => ?_) (hc ω)
    by_cases h : ∃ t ∈ s, win ξ r (Q t) B Λ m
    · obtain ⟨t, ht, hw⟩ := h
      have h2 : ∑ t' ∈ s, (if win ξ r (Q t') B Λ m then ‖c ω m‖ ^ 2 else 0) = ‖c ω m‖ ^ 2 := by
        rw [sum_eq_single_of_mem t ht]
        · exact if_pos hw
        · intro t' ht' hne
          exact if_neg fun hw' => hdis t' ht' t ht hne m hw' hw
      exact h2.le
    · have h2 : ∑ t' ∈ s, (if win ξ r (Q t') B Λ m then ‖c ω m‖ ^ 2 else 0) = 0 :=
        sum_eq_zero fun t ht => if_neg fun hw => h ⟨t, ht, hw⟩
      exact h2.le.trans (sq_nonneg _)
  rw [le_div_iff₀ hσ]
  calc (s.card : ℝ) * σ2 = ∑ _t ∈ s, σ2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ s, ∫ ω, wmass ξ r (Q t) B Λ (c ω) ∂Pr := sum_le_sum hlow
    _ = ∫ ω, ∑ t ∈ s, wmass ξ r (Q t) B Λ (c ω) ∂Pr := (integral_finsetSum _ hi).symm
    _ ≤ ∫ ω, ∑' m, ‖c ω m‖ ^ 2 ∂Pr := integral_mono (integrable_finsetSum _ hi) hi' h1
    _ ≤ Sz := hup

/-! ### Proposition 9.2 -/

/-- The exponent `p₀`. -/
def p0 : ℝ := 1 - 1 / 4160

theorem p0_pos : 0 < p0 := by
  unfold p0
  norm_num

theorem p0_lt : p0 < 1 := by
  unfold p0
  norm_num

/-- The constant of the powered count. -/
def cP (C : ℝ) (d : ℕ) (μ ν Lc : ℝ) : ℝ :=
  (C * (1 + Real.log (2 + ((d : ℝ) + 1) ^ 2 * (4 * ν) / μ) / Real.log 2) * Lc ^ 29) /
    ((1 / 2 : ℝ) ^ (1 - (1 - 1 / 4160) : ℝ) * (1 - (1 / 2 : ℝ) ^ (1 / 2080 : ℝ) / (1 / 2 : ℝ) ^ (1 - (1 - 1 / 4160) : ℝ)))

/-- **Proposition 9.2**, equation (34).  `C` and `Cres` are absolute. -/
theorem prop_9_2 : ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ (d : ℕ) (𝒞 : Cfg d) (w : ℝ) (ξ : Fin d → ℝ)
    (μ ν B Qb Sg M Lc : ℝ) (Bn : ℕ), 𝒞.Ok w ξ μ ν B Qb Sg → 1 ≤ Bn → 4 * B ≤ Bn → 288 * B ≤ Qb → 8 * ν ≤ Sg →
    heightBudget d Bn μ (4 * ν) ≤ Lc → 1 ≤ M → (∀ i, 𝒞.sz i ≤ M) → Cres * ((d : ℝ) + 1) ^ 2 * (4 * B) ≤ Qb →
    Cres * ((d : ℝ) + 1) ^ 2 * (4 * ν) ≤ Sg →
      (∀ i j, i ≠ j → ∑ s ∈ 𝒞.scl, 𝒞.N s ≤ Lc * (𝒞.sz i * 𝒞.sz j)) ∧
        ∑ s ∈ 𝒞.scl, 𝒞.N s ^ p0 ≤ cP C d μ ν Lc * (M ^ 2) ^ p0 := by
  obtain ⟨C, Cres, hC, hres, hpow⟩ := progression_application_powered_count
  refine ⟨C, Cres, hC, hres, ?_⟩
  intro d 𝒞 w ξ μ ν B Qb Sg M Lc Bn H hBn hBB hQ hS hL hM hsz hQr hSr
  have HS := H.sparse (Cres := Cres) hBn hBB hQ hS hL hM hsz hQr hSr
  have hLc : 1 ≤ Lc := (le_max_left _ _).trans hL
  have hs1 : ∑ z ∈ (𝒞.D w ξ μ ν B Qb Sg M Lc).scales, ((𝒞.D w ξ μ ν B Qb Sg M Lc).count z : ℝ) = ∑ s ∈ 𝒞.scl, 𝒞.N s :=
    scl_sum fun x => x
  -- a core role and the side role
  have cs : ∀ i j, i ∈ 𝒞.core → j ∉ 𝒞.core → ∑ s ∈ 𝒞.scl, 𝒞.N s ≤ Lc * (𝒞.sz i * 𝒞.sz j) := by
    intro i j hi hj
    have hc : 𝒞.core.card = 3 := by
      rcases H.cores with h | ⟨l, h⟩
      · rw [h] at hj
        exact absurd (mem_univ j) hj
      · rw [h, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]
    have h1 := progression_application_core_side_mass (𝒞.D w ξ μ ν B Qb Sg M Lc) Cres HS hc i hi
    rw [hs1, scl_bud] at h1
    have e1 : 𝒞.sz i = ((𝒞.lab i).card : ℝ) := if_pos hi
    have e2 : 𝒞.sz j = ∑ s ∈ 𝒞.scl, 𝒞.bS s := if_neg hj
    rw [e1, e2]
    refine h1.trans (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg H.b0)) hLc)
  refine ⟨fun i j hij => ?_, ?_⟩
  · by_cases hi : i ∈ 𝒞.core
    · by_cases hj : j ∈ 𝒞.core
      · have h1 := core_pair_mass (𝒞.D w ξ μ ν B Qb Sg M Lc) Cres HS i j hi hj hij
        rw [hs1, mul_assoc] at h1
        have e1 : 𝒞.sz i = ((𝒞.lab i).card : ℝ) := if_pos hi
        have e2 : 𝒞.sz j = ((𝒞.lab j).card : ℝ) := if_pos hj
        rw [e1, e2]
        exact h1
      · exact cs i j hi hj
    · have hj : j ∈ 𝒞.core := by
        rcases H.cores with h | ⟨l, h⟩
        · rw [h]
          exact mem_univ j
        · rw [h] at hi ⊢
          have hil : i = l := by
            by_contra hne
            exact hi (mem_erase.2 ⟨hne, mem_univ i⟩)
          exact mem_erase.2 ⟨fun e => hij (hil.trans e.symm), mem_univ j⟩
      rw [mul_comm (𝒞.sz i)]
      exact cs j i hj hi
  · have h1 := hpow d (𝒞.D w ξ μ ν B Qb Sg M Lc) HS
    have h2 : ∑ z ∈ (𝒞.D w ξ μ ν B Qb Sg M Lc).scales, ((𝒞.D w ξ μ ν B Qb Sg M Lc).count z : ℝ) ^ (1 - 1 / 4160 : ℝ) =
        ∑ s ∈ 𝒞.scl, 𝒞.N s ^ (1 - 1 / 4160 : ℝ) := scl_sum fun x => x ^ (1 - 1 / 4160 : ℝ)
    rw [h2] at h1
    unfold p0
    refine h1.trans (le_of_eq ?_)
    rw [mul_comm]
    rfl

end

end TrilinearHilbert.Manuscript.Freq
