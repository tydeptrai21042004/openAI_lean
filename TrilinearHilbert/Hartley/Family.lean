/-
Copyright (c) 2027 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Hartley.Clarkson

/-!
# Corollary 7: the transfer theorem for families of kernels

`K i`, `i ∈ I`, are bounded measurable functions, all even or all odd, and `V` is a seminorm, possibly with the value `∞`, on the functions
`I → ℂ`, with the property of Fatou.  The operators are `T_b^V(f)(x) = ‖(∫ ∏ j, f j (x - b j t) K i t dt)_i‖_V` and, with the Hartley
translation in place of the translation, `H_a^V`.  As in the text, the functions `T_b^V(f)` are supposed to be measurable.

* **`family_parity`** — a bound for `T_b^V` on one class of parities holds for all functions, with the same constant;
* **`family_parity_iff`**, **`family_lower`**, **`family_upper`** — the transfer theorem for `H_a^V`;
* `isVNorm_sup` — the supremum norm is an example of `V`, which gives the maximal operators.
-/

noncomputable section

namespace TrilinearHilbert.Hartley

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal SchwartzMap

variable {ι : Type*} [Fintype ι] {I : Type*}

/-- A seminorm with values in `[0, ∞]` and with the property of Fatou. -/
structure IsVNorm (V : (I → ℂ) → ℝ≥0∞) : Prop where
  add_le : ∀ u v, V (u + v) ≤ V u + V v
  smul : ∀ (c : ℂ) u, V (c • u) = ‖c‖ₑ * V u
  fatou : ∀ (u : ℕ → I → ℂ) (v : I → ℂ), (∀ i, Tendsto (fun m => u m i) atTop (𝓝 (v i))) → V v ≤ liminf (fun m => V (u m)) atTop

/-- Bounded measurable kernels of one common parity `e`. -/
structure IsKernel (e : ℝ) (K : I → ℝ → ℂ) : Prop where
  sign : e = 1 ∨ e = -1
  meas : ∀ i, Measurable (K i)
  bdd : ∀ i, ∃ B : ℝ, ∀ t, ‖K i t‖ ≤ B
  parity : ∀ i t, K i (-t) = (e : ℂ) * K i t

/-- The family of integrals of the multilinear operator. -/
def famInt (b : ι → ℝ) (K : I → ℝ → ℂ) (f : ι → ℝ → ℂ) (x : ℝ) (i : I) : ℂ := ∫ t, (∏ j, f j (x - b j * t)) * K i t

/-- `T_b^V`. -/
def famOp (b : ι → ℝ) (K : I → ℝ → ℂ) (V : (I → ℂ) → ℝ≥0∞) (f : ι → ℝ → ℂ) (x : ℝ) : ℝ≥0∞ := V (famInt b K f x)

/-- `H_a^V`. -/
def famHar (a : ι → ℝ) (K : I → ℝ → ℂ) (V : (I → ℂ) → ℝ≥0∞) (f : ι → ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  V fun i => ∫ t, (∏ j, tau (f j) (a j * t) x) * K i t

/-- The `L^r` norm of a function with values in `[0, ∞]`. -/
def lpn (r : ℝ) (Φ : ℝ → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ x, Φ x ^ r) ^ (1 / r)

/-- `‖S f‖_r ≤ C ∏ ‖f j‖_(p j)` for the Schwartz functions of the class `P`. -/
def FamBoundOn (P : (ι → ℝ → ℂ) → Prop) (S : (ι → ℝ → ℂ) → ℝ → ℝ≥0∞) (p : ι → ℝ≥0∞) (r : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ f : ι → 𝓢(ℝ, ℂ), P (fun j => f j) → lpn r (S fun j => f j) ≤ C * ∏ j, eLpNorm (f j) (p j) volume

theorem IsVNorm.unit {V : (I → ℂ) → ℝ≥0∞} (hV : IsVNorm V) {c : ℂ} (hc : ‖c‖ = 1) (u : I → ℂ) : V (c • u) = V u := by
  rw [hV.smul, ← ofReal_norm, hc, ENNReal.ofReal_one, one_mul]

theorem IsVNorm.zero {V : (I → ℂ) → ℝ≥0∞} (hV : IsVNorm V) : V 0 = 0 := by
  have h := hV.smul 0 0
  rwa [zero_smul, enorm_zero, zero_mul] at h

theorem IsVNorm.sum_le {V : (I → ℂ) → ℝ≥0∞} (hV : IsVNorm V) {κ : Type*} (s : Finset κ) (u : κ → I → ℂ) :
    V (∑ i ∈ s, u i) ≤ ∑ i ∈ s, V (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, hV.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hV.add_le _ _).trans (add_le_add_right ih _)

/-- The supremum norm. -/
theorem isVNorm_sup : IsVNorm fun u : I → ℂ => ⨆ i, ‖u i‖ₑ where
  add_le u v := iSup_le fun i => (enorm_add_le _ _).trans (add_le_add (le_iSup (fun i => ‖u i‖ₑ) i) (le_iSup (fun i => ‖v i‖ₑ) i))
  smul c u := by simp only [Pi.smul_apply, enorm_smul, ENNReal.mul_iSup]
  fatou u v h := iSup_le fun i => by
    have h1 : Tendsto (fun m => ‖u m i‖ₑ) atTop (𝓝 ‖v i‖ₑ) := (continuous_enorm.tendsto _).comp (h i)
    rw [← h1.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun m => le_iSup (fun i => ‖u m i‖ₑ) i)

/-! ### Integrability and the reflection -/

theorem IsKernel.integrable {e : ℝ} {K : I → ℝ → ℂ} (hK : IsKernel e K) {L : ℝ} {F : ℝ → ℂ} (h : Nice L F) (i : I) :
    Integrable fun t => F t * K i t := by
  obtain ⟨B, hB⟩ := hK.bdd i
  have h0 : Integrable F := by
    refine (integrable_inv_one_add_sq.const_mul L).mono' h.continuous.aestronglyMeasurable ?_
    exact Eventually.of_forall h.dec
  exact h0.mul_bdd (c := B) (hK.meas i).aestronglyMeasurable (Eventually.of_forall hB)

theorem famInt_neg {e : ℝ} {K : I → ℝ → ℂ} (hK : IsKernel e K) {b : ι → ℝ} {f : ι → ℝ → ℂ} {ε : ι → ℝ}
    (hf : ∀ j x, f j (-x) = (ε j : ℂ) * f j x) (x : ℝ) :
    famInt b K f (-x) = ((e : ℂ) * ∏ j, (ε j : ℂ)) • famInt b K f x := by
  funext i
  show ∫ t, (∏ j, f j (-x - b j * t)) * K i t = ((e : ℂ) * ∏ j, (ε j : ℂ)) * ∫ t, (∏ j, f j (x - b j * t)) * K i t
  rw [← integral_neg_eq_self, ← integral_const_mul]
  congr 1
  funext t
  have e1 : ∏ j, f j (-x - b j * -t) = (∏ j, (ε j : ℂ)) * ∏ j, f j (x - b j * t) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hf]
    congr 1
    ring
  rw [e1, hK.parity]
  ring

theorem famHar_of_parity {s : Finset ι} {f : ι → ℝ → ℂ} (hf : HasParity s f) (a : ι → ℝ) (K : I → ℝ → ℂ) (V : (I → ℂ) → ℝ≥0∞) :
    famHar a K V f = famOp (fun j => sg s j * a j) K V f := by
  funext x
  unfold famHar famOp famInt
  congr 1
  funext i
  congr 1
  funext t
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [tau_of_parity (sg_cases s j) (hf j), mul_assoc]

/-! ### Fatou for `lpn` -/

theorem lpn_fatou {r : ℝ} (hr : 0 < r) {Φ : ℝ → ℝ≥0∞} {Ψ : ℕ → ℝ → ℝ≥0∞} (hm : ∀ m, AEMeasurable (Ψ m) volume)
    (h : ∀ x, Φ x ≤ liminf (fun m => Ψ m x) atTop) {D : ℝ≥0∞} (hD : ∀ m, lpn r (Ψ m) ≤ D) : lpn r Φ ≤ D := by
  have h1 : ∀ m, ∫⁻ x, Ψ m x ^ r ≤ D ^ r := fun m => by
    have h2 := ENNReal.rpow_le_rpow (hD m) hr.le
    rwa [lpn, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one] at h2
  have h3 : ∫⁻ x, Φ x ^ r ≤ D ^ r := by
    calc _ ≤ ∫⁻ x, liminf (fun m => Ψ m x ^ r) atTop := lintegral_mono fun x => by
          refine (ENNReal.rpow_le_rpow (h x) hr.le).trans (le_of_eq ?_)
          exact (ENNReal.orderIsoRpow r hr).liminf_apply
      _ ≤ liminf (fun m => ∫⁻ x, Ψ m x ^ r) atTop := lintegral_liminf_le' fun m => (hm m).pow_const r
      _ ≤ _ := (liminf_le_liminf (Eventually.of_forall h1)).trans (le_of_eq (liminf_const _))
  calc lpn r Φ ≤ (D ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow h3 (by positivity)
    _ = D := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-! ### One class of parities is enough -/

theorem family_local [Nontrivial ι] {e : ℝ} {K : I → ℝ → ℂ} (hK : IsKernel e K) {V : (I → ℂ) → ℝ≥0∞} (hV : IsVNorm V)
    {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) (hi : Function.Injective b) (hm : ∀ f : ι → 𝓢(ℝ, ℂ), AEMeasurable (famOp b K V fun j => f j) volume)
    {p : ι → ℝ≥0∞} (hp : ∀ j, p j ≠ 0) {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hpr : ∑ j, (p j)⁻¹ = (ENNReal.ofReal r)⁻¹) (s : Finset ι)
    (h : FamBoundOn (HasParity s) (famOp b K V) p r C) (g : ι → 𝓢(ℝ, ℂ)) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hg : ∀ j, Supp A (g j)) :
    lpn r ((Icc (-L) L).indicator (famOp b K V fun j => g j)) ≤ C * ∏ j, eLpNorm (g j) (p j) volume := by
  obtain ⟨N, hAN, hLN, c1, c2⟩ := exists_far hb hi hA hL
  let G : ι → 𝓢(ℝ, ℂ) := fun j => far (sg s j) N (g j)
  have hG : HasParity s fun j => G j := fun j x => far_parity (sg_cases s j) N (g j) x
  have hn := h G hG
  set w : ℝ → ℝ≥0∞ := famOp b K V fun j => G j
  have near : ∀ u, |u| ≤ L → w (N + u) = famOp b K V (fun j => g j) u := by
    intro u hu
    show V (famInt b K (fun j => G j) (N + u)) = V (famInt b K (fun j => g j) u)
    congr 1
    funext i
    unfold famInt
    congr 1
    funext t
    congr 1
    have e1 : ∀ j, G j (N + u - b j * t) = g j (u - b j * t) + (sg s j : ℂ) * g j (b j * t - u - 2 * N) := fun j => by
      show far (sg s j) N (g j) _ = _
      rw [far_apply, show N + u - b j * t - N = u - b j * t by ring, show -(N + u - b j * t) - N = b j * t - u - 2 * N by ring]
    simp only [e1]
    have q : ∀ i, (sg s i : ℂ) * g i (b i * t - u - 2 * N) ≠ 0 → |b i * t - u - 2 * N| ≤ A := fun i hq =>
      not_lt.1 fun h' => hq (by rw [hg i _ h', mul_zero])
    refine prod_cross (fun i j hq => ?_) fun i j hij hq => ?_
    · exact hg j _ (not_le.1 (c1 i j t u hu (q i hq)))
    · rw [hg j _ (not_le.1 (c2 i j t u hij hu (q i hq))), mul_zero]
  have refl_w : ∀ x, w (-x) = w x := by
    intro x
    show V (famInt b K (fun j => G j) (-x)) = V (famInt b K (fun j => G j) x)
    rw [famInt_neg hK (ε := sg s) hG, hV.unit]
    rw [norm_mul, norm_prod, Finset.prod_eq_one fun j _ => ?_, mul_one]
    · rcases hK.sign with h | h <;> rw [h] <;> simp
    · rcases sg_cases s j with h | h <;> rw [h] <;> simp
  let ψ : ℝ → ℝ≥0∞ := fun x => (Icc (-L) L).indicator (famOp b K V fun j => g j) x ^ r
  have mψ : AEMeasurable ψ volume := ((hm g).indicator measurableSet_Icc).pow_const _
  have ψ0 : ∀ x, x ∉ Icc (-L) L → ψ x = 0 := fun x hx => by
    show (Icc (-L) L).indicator _ x ^ r = 0
    rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hr]
  have ψ1 : ∀ x, x ∈ Icc (-L) L → ψ x = w (N + x) ^ r := fun x hx => by
    show (Icc (-L) L).indicator _ x ^ r = _
    rw [indicator_of_mem hx, near x (abs_le.2 hx)]
  have point : ∀ x, ψ (x - N) + ψ (-x - N) ≤ w x ^ r := by
    intro x
    by_cases h1 : x - N ∈ Icc (-L) L
    · have h2 : -x - N ∉ Icc (-L) L := fun h2 => by
        have := h1.1; have := h2.1
        linarith
      rw [ψ0 _ h2, add_zero, ψ1 _ h1, show N + (x - N) = x by ring]
    · rw [ψ0 _ h1, zero_add]
      by_cases h2 : -x - N ∈ Icc (-L) L
      · rw [ψ1 _ h2, show N + (-x - N) = -x by ring, refl_w]
      · rw [ψ0 _ h2]; exact zero_le
  have total : 2 * ∫⁻ x, ψ x ≤ ∫⁻ x, w x ^ r := by
    have h1 : ∫⁻ x, ψ (x - N) = ∫⁻ x, ψ x := lintegral_sub_right_eq_self ψ N
    have h2 : ∫⁻ x, ψ (-x - N) = ∫⁻ x, ψ (x - N) := lintegral_neg_eq_self (fun x => ψ (x - N))
    have m1 : AEMeasurable (fun x => ψ (x - N)) volume :=
      mψ.comp_quasiMeasurePreserving (measurePreserving_sub_right volume N).quasiMeasurePreserving
    calc _ = (∫⁻ x, ψ (x - N)) + ∫⁻ x, ψ (-x - N) := by rw [h2, h1, two_mul]
      _ = ∫⁻ x, (ψ (x - N) + ψ (-x - N)) := (lintegral_add_left' m1 _).symm
      _ ≤ _ := lintegral_mono point
  let c : ℝ≥0∞ := 2 ^ (1 / r)
  have c0 : c ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have ct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  have cp : ∏ j, (2 : ℝ≥0∞) ^ ((p j)⁻¹).toReal = c := by
    have h1 : ∀ t : Finset ι, ∏ j ∈ t, (2 : ℝ≥0∞) ^ ((p j)⁻¹).toReal = 2 ^ ∑ j ∈ t, ((p j)⁻¹).toReal := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    rw [h1, ← ENNReal.toReal_sum fun j _ => ENNReal.inv_ne_top.2 (hp j), hpr, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le, ← one_div]
  have left : c * lpn r ((Icc (-L) L).indicator (famOp b K V fun j => g j)) ≤ lpn r w := by
    show (2 : ℝ≥0∞) ^ (1 / r) * (∫⁻ x, ψ x) ^ (1 / r) ≤ _
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow total (by positivity)
  have right : lpn r w ≤ c * (C * ∏ j, eLpNorm (g j) (p j) volume) := by
    refine hn.trans ?_
    calc _ ≤ C * ∏ j, (2 ^ ((p j)⁻¹).toReal * eLpNorm (g j) (p j) volume) := by
          gcongr with j _
          exact eLpNorm_far (sg_cases s j) hAN (hg j) (hp j)
      _ = _ := by rw [Finset.prod_mul_distrib, cp]; ring
  exact (ENNReal.mul_le_mul_iff_right c0 ct).1 (left.trans right)

theorem famInt_cut [Nonempty ι] {e : ℝ} {K : I → ℝ → ℂ} (hK : IsKernel e K) (f : ι → 𝓢(ℝ, ℂ)) {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) (x : ℝ)
    (i : I) : Tendsto (fun m => famInt b K (fun j => cut m (f j)) x i) atTop (𝓝 (famInt b K (fun j => f j) x i)) := by
  obtain ⟨L, hL⟩ := nice_cut f x hb
  obtain ⟨B, hB⟩ := hK.bdd i
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine tendsto_integral_of_dominated_convergence (fun t => L * (1 + t ^ 2)⁻¹ * B) ?_ ?_ ?_ ?_
  · exact fun m => (hK.integrable (hL m) i).aestronglyMeasurable
  · exact (integrable_inv_one_add_sq.const_mul L).mul_const B
  · refine fun m => Eventually.of_forall fun t => ?_
    rw [norm_mul]
    exact mul_le_mul ((hL m).dec t) (hB t) (norm_nonneg _) (by have := (hL m).nonneg; positivity)
  · refine Eventually.of_forall fun t => Tendsto.mul_const _ (tendsto_finsetProd _ fun j _ => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨m, hm⟩ := exists_nat_ge |x - b j * t|
    filter_upwards [eventually_ge_atTop m] with k hk
    have h0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : |(x - b j * t) / ((k : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos h0, div_le_one h0]
      have : (m : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [cut_apply, chi_one h1, Complex.ofReal_one, one_mul]

/-- **Corollary 7, for `T_b^V`**: a bound on one class of parities holds for all functions, with the same constant. -/
theorem family_parity [Nontrivial ι] {e : ℝ} {K : I → ℝ → ℂ} (hK : IsKernel e K) {V : (I → ℂ) → ℝ≥0∞} (hV : IsVNorm V)
    {b : ι → ℝ} (hb : ∀ j, b j ≠ 0) (hi : Function.Injective b) (hm : ∀ f : ι → 𝓢(ℝ, ℂ), AEMeasurable (famOp b K V fun j => f j) volume)
    {p : ι → ℝ≥0∞} (hp : ∀ j, p j ≠ 0) {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hpr : ∑ j, (p j)⁻¹ = (ENNReal.ofReal r)⁻¹) (s : Finset ι)
    (h : FamBoundOn (HasParity s) (famOp b K V) p r C) : FamBoundOn (fun _ => True) (famOp b K V) p r C := by
  have compact : ∀ (g : ι → 𝓢(ℝ, ℂ)) {A : ℝ}, 0 ≤ A → (∀ j, Supp A (g j)) →
      lpn r (famOp b K V fun j => g j) ≤ C * ∏ j, eLpNorm (g j) (p j) volume := by
    intro g A hA hg
    refine lpn_fatou hr (Ψ := fun m : ℕ => (Icc (-(m : ℝ)) m).indicator (famOp b K V fun j => g j))
      (fun m => (hm g).indicator measurableSet_Icc) (fun x => ?_)
      fun m => family_local hK hV hb hi hm hp hr hpr s h g hA (Nat.cast_nonneg m) hg
    have h1 : Tendsto (fun m : ℕ => (Icc (-(m : ℝ)) m).indicator (famOp b K V fun j => g j) x) atTop
        (𝓝 (famOp b K V (fun j => g j) x)) := by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_ge |x|
      filter_upwards [eventually_ge_atTop m] with k hk
      have : |x| ≤ (k : ℝ) := hm.trans (by exact_mod_cast hk)
      exact (indicator_of_mem (abs_le.1 this) _).symm
    exact h1.liminf_eq.ge
  intro f _
  refine lpn_fatou hr (Ψ := fun m : ℕ => famOp b K V fun j => cut m (f j)) (fun m => hm fun j => cut m (f j))
    (fun x => hV.fatou _ _ fun i => famInt_cut hK f hb x i) fun m => ?_
  refine (compact (fun j => cut m (f j)) (A := 2 * ((m : ℝ) + 1)) (by positivity) fun j => cut_supp m (f j)).trans ?_
  gcongr with j _
  exact eLpNorm_cut m (f j) (p j)

/-- **Corollary 7, part (i)**: on one class of parities the two bounds are equivalent, with the same constant. -/
theorem family_parity_iff [Nontrivial ι] {e : ℝ} {K : I → ℝ → ℂ} (hK : IsKernel e K) {V : (I → ℂ) → ℝ≥0∞} (hV : IsVNorm V)
    {a : ι → ℝ} (ha : ∀ j, 0 < a j) (hi : Function.Injective a) (s : Finset ι)
    (hm : ∀ f : ι → 𝓢(ℝ, ℂ), AEMeasurable (famOp (fun j => sg s j * a j) K V fun j => f j) volume)
    {p : ι → ℝ≥0∞} (hp : ∀ j, p j ≠ 0) {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hpr : ∑ j, (p j)⁻¹ = (ENNReal.ofReal r)⁻¹) :
    FamBoundOn (HasParity s) (famHar a K V) p r C ↔ FamBoundOn (fun _ => True) (famOp (fun j => sg s j * a j) K V) p r C := by
  constructor
  · intro h
    refine family_parity hK hV (slopes_ne ha s) (slopes_inj ha hi s) hm hp hr hpr s fun f hf => ?_
    rw [← famHar_of_parity hf]
    exact h f hf
  · intro h f hf
    rw [famHar_of_parity hf]
    exact h f trivial

/-- **Corollary 7, part (ii), lower bound.** -/
theorem family_lower [Nontrivial ι] {e : ℝ} {K : I → ℝ → ℂ} (hK : IsKernel e K) {V : (I → ℂ) → ℝ≥0∞} (hV : IsVNorm V)
    {a : ι → ℝ} (ha : ∀ j, 0 < a j) (hi : Function.Injective a) (s : Finset ι)
    (hm : ∀ f : ι → 𝓢(ℝ, ℂ), AEMeasurable (famOp (fun j => sg s j * a j) K V fun j => f j) volume)
    {p : ι → ℝ≥0∞} (hp : ∀ j, p j ≠ 0) {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hpr : ∑ j, (p j)⁻¹ = (ENNReal.ofReal r)⁻¹)
    (h : FamBoundOn (fun _ => True) (famHar a K V) p r C) : FamBoundOn (fun _ => True) (famOp (fun j => sg s j * a j) K V) p r C :=
  (family_parity_iff hK hV ha hi s hm hp hr hpr).1 fun f _ => h f trivial

/-! ### The upper bound -/

theorem famHar_le [Nonempty ι] {e : ℝ} {K : I → ℝ → ℂ} (hK : IsKernel e K) {V : (I → ℂ) → ℝ≥0∞} (hV : IsVNorm V)
    {a : ι → ℝ} (ha : ∀ j, a j ≠ 0) (f : ι → 𝓢(ℝ, ℂ)) (x : ℝ) :
    famHar a K V (fun j => f j) x ≤ ∑ s : Finset ι, famOp (fun j => sg s j * a j) K V (fun j => par (sg s j) (f j)) x := by
  classical
  have hb : ∀ (s : Finset ι) j, sg s j * a j ≠ 0 := fun s j =>
    mul_ne_zero (by rcases sg_cases s j with h | h <;> rw [h] <;> norm_num) (ha j)
  refine le_trans (le_of_eq ?_) (hV.sum_le Finset.univ fun s => famInt (fun j => sg s j * a j) K (fun j => par (sg s j) (f j)) x)
  unfold famHar
  congr 1
  funext i
  rw [Finset.sum_apply]
  unfold famInt
  rw [← integral_finsetSum _ fun s _ => by
    obtain ⟨L, hL⟩ := nice_prod (fun j => par (sg s j) (f j)) x (hb s)
    exact hK.integrable hL i]
  congr 1
  funext t
  rw [← Finset.sum_mul]
  congr 1
  simp only [tau_eq]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_mul_prod_compl s fun j => par (sg s j) (f j) (x - sg s j * a j * t), ← Finset.compl_eq_univ_sdiff]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [show sg s j = 1 by simp [sg, hj], mul_assoc]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [show sg s j = -1 by simp [sg, Finset.mem_compl.1 hj], mul_assoc]

theorem lpn_sum_rpow_le {κ : Type*} (s : Finset κ) {Φ : κ → ℝ → ℝ≥0∞} (hΦ : ∀ i, AEMeasurable (Φ i) volume) {r : ℝ} (hr : 0 < r) :
    lpn r (fun x => ∑ i ∈ s, Φ i x) ^ min 1 r ≤ ∑ i ∈ s, lpn r (Φ i) ^ min 1 r := by
  classical
  have q0 : 0 < min 1 r := lt_min one_pos hr
  induction s using Finset.induction_on with
  | empty => simp [lpn, ENNReal.zero_rpow_of_pos hr, hr, q0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add_right ih _)
    simp only [Finset.sum_insert hi]
    have hS : AEMeasurable (fun x => ∑ i ∈ s, Φ i x) volume := Finset.aemeasurable_fun_sum _ fun i _ => hΦ i
    rcases le_total 1 r with h | h
    · rw [min_eq_left h, ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one]
      exact ENNReal.lintegral_Lp_add_le (hΦ i) hS h
    · have e : ∀ u : ℝ → ℝ≥0∞, lpn r u ^ r = ∫⁻ x, u x ^ r := fun u => by
        rw [lpn, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
      rw [min_eq_right h, e, e, e, ← lintegral_add_left' ((hΦ i).pow_const _)]
      exact lintegral_mono fun x => ENNReal.rpow_add_le_add_rpow _ _ hr.le h

/-- **Corollary 7, part (ii), upper bound**, with the constant `κ`. -/
theorem family_upper [Nonempty ι] {e : ℝ} {K : I → ℝ → ℂ} (hK : IsKernel e K) {V : (I → ℂ) → ℝ≥0∞} (hV : IsVNorm V)
    {a : ι → ℝ} (ha : ∀ j, a j ≠ 0)
    (hm : ∀ (s : Finset ι) (f : ι → 𝓢(ℝ, ℂ)), AEMeasurable (famOp (fun j => sg s j * a j) K V fun j => f j) volume)
    {p : ι → ℝ≥0∞} (hp : ∀ j, 1 ≤ p j) {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞}
    (h : ∀ s : Finset ι, FamBoundOn (fun _ => True) (famOp (fun j => sg s j * a j) K V) p r C) :
    FamBoundOn (fun _ => True) (famHar a K V) p r (kappa p (ENNReal.ofReal r) * C) := by
  intro f _
  have tr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have q0 : 0 < min 1 r := lt_min one_pos hr
  have sp := sum_parts_le (f := fun j => (f j : ℝ → ℂ)) (fun j => (f j).continuous.aestronglyMeasurable) hp
    (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
  rw [tr] at sp
  have mono : lpn r (famHar a K V fun j => f j) ≤
      lpn r fun x => ∑ s : Finset ι, famOp (fun j => sg s j * a j) K V (fun j => par (sg s j) (f j)) x :=
    ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (famHar_le hK hV ha f x) hr.le) (by positivity)
  refine mono.trans ((ENNReal.rpow_le_rpow_iff q0).1 ?_)
  refine (lpn_sum_rpow_le Finset.univ (fun s => hm s fun j => par (sg s j) (f j)) hr).trans ?_
  calc _ ≤ ∑ s : Finset ι, C ^ min 1 r * (∏ j, eLpNorm (part (sg s j) (f j)) (p j) volume) ^ min 1 r := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ q0.le]
        exact ENNReal.rpow_le_rpow (h s (fun j => par (sg s j) (f j)) trivial) q0.le
    _ ≤ C ^ min 1 r * (kappa p (ENNReal.ofReal r) * ∏ j, eLpNorm (f j) (p j) volume) ^ min 1 r := by
        rw [← Finset.mul_sum]
        gcongr
    _ = _ := by rw [← ENNReal.mul_rpow_of_nonneg _ _ q0.le]; congr 1; ring

end TrilinearHilbert.Hartley

end
