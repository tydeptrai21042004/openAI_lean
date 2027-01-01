/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section04.Lemma4_2

/-!
# Cube forms and the mesh limit

## Contents

1. Energy
2. Interval
3. Changes of variables
4. Mesh limit
5. Lemma 4.9: from continuous functions to bounded functions
6. Lemma 4.9: approximation by bounded continuous functions
-/

/-!
# Energy

Exact cube energy on any finite additive commutative group. The connection with the indexed eight-vertex
definition is explicit.

## Main declarations

* Definitions: `energyFace`.
* Results: `energy_correlation_energy`, `indexed_cube_factor`, `sum_fin_three`, `raw_cube_energy`, `raw_cube_nonnegative`, `raw_cube_real`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def energyFace (f : G → ℂ) (a b x : G) : ℂ :=
  f x * star (f (x+a)) * star (f (x+b)) * f (x+a+b)

theorem translate_sum (g : G → ℂ) (x : G) :
    (∑ h : G, g (x+h)) = ∑ h : G, g h := by
  let e : G ≃ G := {
    toFun := fun h => x+h
    invFun := fun h => h-x
    left_inv := by intro h; dsimp; abel
    right_inv := by intro h; dsimp; abel }
  exact Equiv.sum_comp e g

theorem energy_star_self (z : ℂ) : z * star z = (‖z‖^2 : ℝ) := by
  change z * (starRingEnd ℂ) z = ((‖z‖^2 : ℝ) : ℂ)
  rw [Complex.sq_norm]
  exact Complex.mul_conj z

/-- Summing the last translation produces a square of a sum. -/
theorem energy_correlation_energy (g : G → ℂ) :
    (∑ x : G, ∑ h : G, g x * star (g (x+h))) =
      ((‖∑ x : G, g x‖^2 : ℝ) : ℂ) := by
  calc
    _ = ∑ x : G, g x * (∑ h : G, star (g (x+h))) := by
      apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
    _ = ∑ x : G, g x * (∑ h : G, star (g h)) := by
      apply Finset.sum_congr rfl; intro x _
      rw [translate_sum (fun h => star (g h)) x]
    _ = (∑ x : G, g x) * (∑ h : G, star (g h)) := by rw [Finset.sum_mul]
    _ = (∑ x : G, g x) * star (∑ x : G, g x) := by
      rw [show (∑ h : G, star (g h)) = star (∑ h : G, g h) from
        (map_sum (starRingEnd ℂ) g Finset.univ).symm]
    _ = _ := energy_star_self _

theorem indexed_cube_factor (f : G → ℂ) (x : G) (h : Fin 3 → G) :
    (∏ ω : Fin 3 → Fin 2,
      let z := f (x + ∑ i : Fin 3, (ω i).val • h i)
      if (∑ i : Fin 3, (ω i).val) % 2 = 0 then z else star z) =
      energyFace f (h 0) (h 1) x * star (energyFace f (h 0) (h 1) (x+h 2)) := by
  have hu : (Finset.univ : Finset (Fin 3 → Fin 2)) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, energyFace, star_mul,
    add_assoc, add_comm, add_left_comm] <;> ring

/-- Reindex the three independent group variables, without an assumed
bijection or an enumeration of the group itself. -/
theorem sum_fin_three (F : (Fin 3 → G) → ℂ) :
    (∑ h, F h) = ∑ a : G, ∑ b : G, ∑ c : G, F ![a,b,c] := by
  classical
  let e : G × G × G ≃ (Fin 3 → G) := {
    toFun := fun p => ![p.1,p.2.1,p.2.2]
    invFun := fun h => (h 0,h 1,h 2)
    left_inv := by intro p; rcases p with ⟨a,b,c⟩; rfl
    right_inv := by intro h; funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e F]
  simp [Fintype.sum_prod_type, e]

theorem raw_cube_energy (L : ℕ) [NeZero (16*L)]
    (f : ZMod (16*L) → ℂ) :
    rawCube L f = (((∑ a : ZMod (16*L), ∑ b : ZMod (16*L),
      ‖∑ x : ZMod (16*L), energyFace f a b x‖^2) /
        ((16*L : ℕ) : ℝ)^4 : ℝ) : ℂ) := by
  classical
  unfold rawCube
  push_cast
  congr 1
  calc
    _ = ∑ x : ZMod (16*L), ∑ h : Fin 3 → ZMod (16*L),
        energyFace f (h 0) (h 1) x * star (energyFace f (h 0) (h 1) (x+h 2)) := by
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro h _
      simpa only [nsmul_eq_mul] using indexed_cube_factor f x h
    _ = ∑ x : ZMod (16*L), ∑ a : ZMod (16*L), ∑ b : ZMod (16*L),
        ∑ c : ZMod (16*L), energyFace f a b x * star (energyFace f a b (x+c)) := by
      apply Finset.sum_congr rfl; intro x _
      simpa using sum_fin_three (fun h =>
        energyFace f (h 0) (h 1) x * star (energyFace f (h 0) (h 1) (x+h 2)))
    _ = ∑ a : ZMod (16*L), ∑ b : ZMod (16*L),
        ∑ x : ZMod (16*L), ∑ c : ZMod (16*L),
          energyFace f a b x * star (energyFace f a b (x+c)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
    _ = _ := by
      push_cast
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      exact (energy_correlation_energy (energyFace f a b)).trans (Complex.ofReal_pow _ _)

theorem raw_cube_nonnegative (L : ℕ) [NeZero (16*L)] (f : ZMod (16*L) → ℂ) :
    0 ≤ (rawCube L f).re := by
  rw [raw_cube_energy, Complex.ofReal_re]
  positivity

theorem raw_cube_real (L : ℕ) [NeZero (16*L)] (f : ZMod (16*L) → ℂ) :
    (rawCube L f).im = 0 := by
  rw [raw_cube_energy, Complex.ofReal_im]

end TrilinearHilbert

/-!
# Interval

The interval indicator has strictly positive U³ raw energy for L>0.

## Main declarations

* Results: `indicator_cube_positive`, `interval_cube_nonnegative`.
-/

namespace TrilinearHilbert
open scoped BigOperators

theorem indicator_cube_positive (L : ℕ) [NeZero (16*L)] (hL : 0 < L) :
    0 < (rawCube L (intervalExtend L (fun _ => 1))).re := by
  classical
  let f := intervalExtend L (fun _ => 1)
  let w : ZMod (16*L) → ℝ := fun x => if x.val < L then 1 else 0
  have hw (x : ZMod (16*L)) : 0 ≤ w x := by
    dsimp [w]; split <;> norm_num
  have hw0 : w 0 = 1 := by simp [w, hL]
  have hs : 1 ≤ ∑ x : ZMod (16*L), w x := by
    rw [← hw0]
    exact Finset.single_le_sum (fun x _ => hw x) (Finset.mem_univ 0)
  have hface (x : ZMod (16*L)) : energyFace f 0 0 x = (w x : ℂ) := by
    by_cases hx : x.val < L <;> simp [energyFace, f, intervalExtend, w, hx]
  have hsface : 1 ≤ ‖∑ x : ZMod (16*L), energyFace f 0 0 x‖ := by
    have hcast : (∑ x : ZMod (16*L), (w x : ℂ)) = ((∑ x : ZMod (16*L), w x : ℝ) : ℂ) :=
      (map_sum Complex.ofRealHom w Finset.univ).symm
    simp only [hface]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact hs.trans (le_abs_self _)
  let E : ZMod (16*L) → ZMod (16*L) → ℝ :=
    fun a b => ‖∑ x : ZMod (16*L), energyFace f a b x‖^2
  have hE0 : 1 ≤ E 0 0 := by dsimp [E]; nlinarith [norm_nonneg (∑ x : ZMod (16*L), energyFace f 0 0 x)]
  have hE : 1 ≤ ∑ a : ZMod (16*L), ∑ b : ZMod (16*L), E a b := by
    calc
      1 ≤ E 0 0 := hE0
      _ ≤ ∑ b : ZMod (16*L), E 0 b :=
        Finset.single_le_sum (f := fun b => E 0 b) (fun b _ => by dsimp [E]; positivity)
          (Finset.mem_univ 0)
      _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b : ZMod (16*L), E a b)
        (fun a _ => Finset.sum_nonneg (fun b _ => by dsimp [E]; positivity))
        (Finset.mem_univ 0)
  change 0 < (rawCube L f).re
  rw [raw_cube_energy, Complex.ofReal_re]
  change 0 < (∑ a, ∑ b, E a b) / ((16*L : ℕ) : ℝ)^4
  have hN : 0 < (16*L : ℕ) := Nat.mul_pos (by decide) hL
  exact div_pos (lt_of_lt_of_le zero_lt_one hE) (pow_pos (by exact_mod_cast hN) 4)

theorem interval_cube_nonnegative (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f : Fin L → ℂ) : 0 ≤ intervalCubeRatio L f := by
  unfold intervalCubeRatio
  exact div_nonneg (raw_cube_nonnegative L _) (indicator_cube_positive L hL).le

end TrilinearHilbert

/-!
# Changes of variables

The two four-coordinate Haar changes of variables in Lemma 4.8
(p. 23). These explicit inverses work in every additive commutative group,
including the torus.

## Main declarations

* Definitions: `cubeLow`, `cubeLowInv`, `cubeHigh`, `cubeHighInv`, `cubeLowEquiv`, `cubeHighEquiv` and others.
* Results: `replace_outer`, `product_quadrature`, `four_quadrature`, `section_measurable`, `circle_quadrature`, `circle_limit`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

/-- The vertices 000,100,010,001 of the three-dimensional cube. -/
def cubeLow {G : Type*} [AddCommGroup G] (z : G × G × G × G) :
    G × G × G × G :=
  (z.1, z.1+z.2.1, z.1+z.2.2.1, z.1+z.2.2.2)

def cubeLowInv {G : Type*} [AddCommGroup G] (w : G × G × G × G) :
    G × G × G × G :=
  (w.1, w.2.1-w.1, w.2.2.1-w.1, w.2.2.2-w.1)

/-- The complementary vertices 111,011,101,110. -/
def cubeHigh {G : Type*} [AddCommGroup G] (z : G × G × G × G) :
    G × G × G × G :=
  (z.1+z.2.1+z.2.2.1+z.2.2.2, z.1+z.2.2.1+z.2.2.2,
    z.1+z.2.1+z.2.2.2, z.1+z.2.1+z.2.2.1)

def cubeHighInv {G : Type*} [AddCommGroup G] (w : G × G × G × G) :
    G × G × G × G :=
  (w.2.1+w.2.2.1+w.2.2.2-w.1-w.1,
    w.1-w.2.1, w.1-w.2.2.1, w.1-w.2.2.2)

theorem cube_low_left_inverse {G : Type*} [AddCommGroup G]
    (z : G × G × G × G) : cubeLowInv (cubeLow z) = z := by
  rcases z with ⟨x,a,b,c⟩
  simp only [cubeLow, cubeLowInv, Prod.mk.injEq]
  (try constructor) <;> (try constructor) <;> (try constructor) <;> abel

theorem cube_low_right_inverse {G : Type*} [AddCommGroup G]
    (w : G × G × G × G) : cubeLow (cubeLowInv w) = w := by
  rcases w with ⟨x,a,b,c⟩
  simp only [cubeLow, cubeLowInv, Prod.mk.injEq]
  (try constructor) <;> (try constructor) <;> (try constructor) <;> abel

theorem cube_high_left_inverse {G : Type*} [AddCommGroup G]
    (z : G × G × G × G) : cubeHighInv (cubeHigh z) = z := by
  rcases z with ⟨x,a,b,c⟩
  simp only [cubeHigh, cubeHighInv, Prod.mk.injEq]
  (try constructor) <;> (try constructor) <;> (try constructor) <;> abel

theorem cube_high_right_inverse {G : Type*} [AddCommGroup G]
    (w : G × G × G × G) : cubeHigh (cubeHighInv w) = w := by
  rcases w with ⟨x,a,b,c⟩
  simp only [cubeHigh, cubeHighInv, Prod.mk.injEq]
  (try constructor) <;> (try constructor) <;> (try constructor) <;> abel

end TrilinearHilbert

namespace TrilinearHilbert
open scoped BigOperators

def cubeLowEquiv {G : Type*} [AddCommGroup G] : (G × G × G × G) ≃ (G × G × G × G) where
  toFun := cubeLow
  invFun := cubeLowInv
  left_inv := cube_low_left_inverse
  right_inv := cube_low_right_inverse

def cubeHighEquiv {G : Type*} [AddCommGroup G] : (G × G × G × G) ≃ (G × G × G × G) where
  toFun := cubeHigh
  invFun := cubeHighInv
  left_inv := cube_high_left_inverse
  right_inv := cube_high_right_inverse

theorem cube_low_sum {G R : Type*} [AddCommGroup G] [Fintype G] [AddCommMonoid R]
    (f : G × G × G × G → R) : (∑ z, f (cubeLow z)) = ∑ z, f z := by
  exact Equiv.sum_comp (cubeLowEquiv (G:=G)) f

theorem cube_high_sum {G R : Type*} [AddCommGroup G] [Fintype G] [AddCommMonoid R]
    (f : G × G × G × G → R) : (∑ z, f (cubeHigh z)) = ∑ z, f z := by
  exact Equiv.sum_comp (cubeHighEquiv (G:=G)) f

/-- Quantitative telescoping for the bounded eight-vertex product
(and any finite number of vertices). -/
theorem bounded_product_diff {I : Type*} (s : Finset I) (f g : I → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i)-(∏ i ∈ s, g i)‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs : ∀ j ∈ s, ‖f j‖ ≤ 1 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hgs : ∀ j ∈ s, ‖g j‖ ≤ 1 := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hF : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hfs
    have hgi := hg i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    rw [show f i*(∏ j ∈ s, f j)-g i*(∏ j ∈ s, g j) =
      (f i-g i)*(∏ j ∈ s, f j)+g i*((∏ j ∈ s, f j)-(∏ j ∈ s, g j)) by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    have h1 := mul_le_mul_of_nonneg_left hF (norm_nonneg (f i-g i))
    have h2 := mul_le_mul hgi (ih hfs hgs) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa only [mul_one,one_mul] using add_le_add h1 h2

end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory

/-! Haar measure on the four cube coordinates. -/
section HaarCube
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
variable (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant]

noncomputable def cubeMeasure : Measure (G × G × G × G) := μ.prod (μ.prod (μ.prod μ))

instance cubeMeasure_probability {G' : Type*} [MeasurableSpace G'] (ν : Measure G')
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (cubeMeasure ν) := by
  unfold cubeMeasure
  infer_instance

/-- The low tetrahedron is a skew product of translations. -/
theorem low_measure : MeasurePreserving (cubeLow (G:=G))
    (cubeMeasure μ) (cubeMeasure μ) := by
  let g : G → (G × G × G) → (G × G × G) :=
    fun x p => (x+p.1,x+p.2.1,x+p.2.2)
  have hg : Measurable (Function.uncurry g) := by
    unfold g Function.uncurry
    fun_prop
  have hm : ∀ᵐ x ∂μ, Measure.map (g x) (μ.prod (μ.prod μ)) = μ.prod (μ.prod μ) := by
    filter_upwards [] with x
    have hx := measurePreserving_add_left μ x
    have hp := hx.prod (hx.prod hx)
    exact hp.map_eq
  exact (MeasurePreserving.id μ).skew_product hg hm

/-- Move the base to the opposite corner while retaining the increments. -/
theorem opposite_base_measure : MeasurePreserving
    (fun z : G × G × G × G => (z.1+z.2.1+z.2.2.1+z.2.2.2,z.2))
    (cubeMeasure μ) (cubeMeasure μ) := by
  let ν := μ.prod (μ.prod μ)
  let g : (G × G × G) → G → G := fun p x => (p.1+p.2.1+p.2.2)+x
  have hg : Measurable (Function.uncurry g) := by
    unfold g Function.uncurry
    fun_prop
  have hm : ∀ᵐ p ∂ν, Measure.map (g p) μ = μ := by
    filter_upwards [] with p
    exact (measurePreserving_add_left μ (p.1+p.2.1+p.2.2)).map_eq
  have h := (MeasurePreserving.id ν).skew_product hg hm
  have h₁ := h.comp (Measure.measurePreserving_swap (μ:=μ) (ν:=ν))
  have h₂ := (Measure.measurePreserving_swap (μ:=ν) (ν:=μ)).comp h₁
  change MeasurePreserving (fun z : G × G × G × G =>
    (g z.2 z.1,z.2)) (μ.prod ν) (μ.prod ν) at h₂
  have he : (fun z : G × G × G × G => (g z.2 z.1,z.2)) =
      fun z => (z.1+z.2.1+z.2.2.1+z.2.2.2,z.2) := by
    funext z
    apply Prod.ext
    · dsimp [g]; abel
    · rfl
  rw [he] at h₂
  exact h₂

variable [μ.IsNegInvariant]

/-- The high tetrahedron is obtained by reversing all three increments
at the opposite corner, then applying the low tetrahedron map. -/
theorem high_measure : MeasurePreserving (cubeHigh (G:=G))
    (cubeMeasure μ) (cubeMeasure μ) := by
  have hn := (MeasurePreserving.id μ).prod
    (μ.measurePreserving_neg.prod (μ.measurePreserving_neg.prod μ.measurePreserving_neg))
  have h := (low_measure μ).comp (hn.comp (opposite_base_measure μ))
  change MeasurePreserving (fun z : G × G × G × G =>
    cubeLow (z.1+z.2.1+z.2.2.1+z.2.2.2,-z.2.1,-z.2.2.1,-z.2.2.2))
    (cubeMeasure μ) (cubeMeasure μ) at h
  have he : (fun z : G × G × G × G =>
    cubeLow (z.1+z.2.1+z.2.2.1+z.2.2.2,-z.2.1,-z.2.2.1,-z.2.2.2)) = cubeHigh := by
    funext z
    rcases z with ⟨x,a,b,c⟩
    simp only [cubeLow,cubeHigh,Prod.mk.injEq]
    (try constructor) <;> (try constructor) <;> (try constructor) <;> abel
  rwa [he] at h

open scoped ENNReal

/-- Tensor-product integral of four nonnegative factors. -/
theorem tensor_integral (f₀ f₁ f₂ f₃ : G → ℝ≥0∞)
    (h₀ : Measurable f₀) (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    (∫⁻ z : G × G × G × G, f₀ z.1 * (f₁ z.2.1 * (f₂ z.2.2.1 * f₃ z.2.2.2)) ∂cubeMeasure μ) =
      (∫⁻ x, f₀ x ∂μ) * ((∫⁻ x, f₁ x ∂μ) * ((∫⁻ x, f₂ x ∂μ) * (∫⁻ x, f₃ x ∂μ))) := by
  unfold cubeMeasure
  rw [lintegral_prod_mul (f := f₀)
    (g := fun z : G × G × G => f₁ z.1 * (f₂ z.2.1 * f₃ z.2.2)) h₀.aemeasurable
    (((h₁.comp measurable_fst).mul (((h₂.comp (measurable_fst.comp measurable_snd))).mul
      (h₃.comp (measurable_snd.comp measurable_snd)))).aemeasurable)]
  rw [lintegral_prod_mul (f := f₁) (g := fun z : G × G => f₂ z.1 * f₃ z.2) h₁.aemeasurable
    (((h₂.comp measurable_fst).mul (h₃.comp measurable_snd)).aemeasurable),
    lintegral_prod_mul h₂.aemeasurable h₃.aemeasurable]

/-- Positive mixed cube bound (the L2 estimate in Lemma 4.8,
before taking complex signs and real-valued norms). -/
theorem positive_cube_L2 (f g : Fin 4 → G → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) :
    let A := fun z : G × G × G × G => let y := cubeLow z
      f 0 y.1 * (f 1 y.2.1 * (f 2 y.2.2.1 * f 3 y.2.2.2))
    let B := fun z : G × G × G × G => let y := cubeHigh z
      g 0 y.1 * (g 1 y.2.1 * (g 2 y.2.2.1 * g 3 y.2.2.2))
    (∫⁻ z, A z * B z ∂cubeMeasure μ) ≤
      ((∫⁻ x, (f 0 x)^2 ∂μ) * ((∫⁻ x, (f 1 x)^2 ∂μ) *
        ((∫⁻ x, (f 2 x)^2 ∂μ) * (∫⁻ x, (f 3 x)^2 ∂μ)))) ^ (1/2:ℝ) *
      ((∫⁻ x, (g 0 x)^2 ∂μ) * ((∫⁻ x, (g 1 x)^2 ∂μ) *
        ((∫⁻ x, (g 2 x)^2 ∂μ) * (∫⁻ x, (g 3 x)^2 ∂μ)))) ^ (1/2:ℝ) := by
  dsimp only
  let T (h : Fin 4 → G → ℝ≥0∞) (z : G × G × G × G) :=
    h 0 z.1 * (h 1 z.2.1 * (h 2 z.2.2.1 * h 3 z.2.2.2))
  have hT (h : Fin 4 → G → ℝ≥0∞) (hh : ∀ i, Measurable (h i)) : Measurable (T h) := by
    unfold T
    exact ((hh 0).comp measurable_fst).mul (((hh 1).comp (measurable_fst.comp measurable_snd)).mul
      (((hh 2).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul
        ((hh 3).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  let A := T f ∘ cubeLow
  let B := T g ∘ cubeHigh
  have hA : Measurable A := (hT f hf).comp (low_measure μ).measurable
  have hB : Measurable B := (hT g hg).comp (high_measure μ).measurable
  have hs (h : Fin 4 → G → ℝ≥0∞) (hh : ∀ i, Measurable (h i)) :
      (∫⁻ z, (T h z)^2 ∂cubeMeasure μ) =
      (∫⁻ x, (h 0 x)^2 ∂μ) * ((∫⁻ x, (h 1 x)^2 ∂μ) *
        ((∫⁻ x, (h 2 x)^2 ∂μ) * (∫⁻ x, (h 3 x)^2 ∂μ))) := by
    simpa [T,mul_pow] using tensor_integral μ (fun x => (h 0 x)^2)
      (fun x => (h 1 x)^2) (fun x => (h 2 x)^2) (fun x => (h 3 x)^2)
      ((hh 0).pow_const 2) ((hh 1).pow_const 2) ((hh 2).pow_const 2) ((hh 3).pow_const 2)
  have hAsq : (∫⁻ z, (A z)^2 ∂cubeMeasure μ) =
      (∫⁻ z, (T f z)^2 ∂cubeMeasure μ) :=
    (low_measure μ).lintegral_comp ((hT f hf).pow_const 2)
  have hBsq : (∫⁻ z, (B z)^2 ∂cubeMeasure μ) =
      (∫⁻ z, (T g z)^2 ∂cubeMeasure μ) :=
    (high_measure μ).lintegral_comp ((hT g hg).pow_const 2)
  have hp : Real.HolderConjugate 2 2 := by
    exact Real.HolderConjugate.two_two
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (cubeMeasure μ) hp hA.aemeasurable hB.aemeasurable
  rw [← hs f hf, ← hs g hg, ← hAsq, ← hBsq]
  simp only [ENNReal.rpow_two] at h
  exact h

end HaarCube
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

section CubePerturbation
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- Any measurable increment depending only on the last three variables
leaves the base coordinate Haar-distributed. -/
theorem vertex_measure (p : G × G × G → G) (hp : Measurable p) :
    MeasurePreserving (fun z : G × G × G × G => p z.2+z.1)
      (cubeMeasure μ) μ := by
  let ν := μ.prod (μ.prod μ)
  let g : (G × G × G) → G → G := fun a x => p a+x
  have hg : Measurable (Function.uncurry g) := (hp.comp measurable_fst).add measurable_snd
  have hm : ∀ᵐ a ∂ν, Measure.map (g a) μ = μ := by
    filter_upwards [] with a
    exact (measurePreserving_add_left μ (p a)).map_eq
  have h := (MeasurePreserving.id ν).skew_product hg hm
  have hproj : MeasurePreserving (Prod.snd : (G × G × G) × G → G) (ν.prod μ) μ := measurePreserving_snd
  exact hproj.comp (h.comp (Measure.measurePreserving_swap (μ:=μ) (ν:=ν)))

/-- The eight binary vertices in the same order as the discrete
cube definition; no Riemann-sum or sampling hypothesis. -/
def cubeVertexMap (ω : Fin 3 → Fin 2) (z : G × G × G × G) : G :=
  (if ω 0 = 0 then 0 else z.2.1) + (if ω 1 = 0 then 0 else z.2.2.1) +
    (if ω 2 = 0 then 0 else z.2.2.2) + z.1

theorem binary_vertex (ω : Fin 3 → Fin 2) :
    MeasurePreserving (cubeVertexMap (G:=G) ω) (cubeMeasure μ) μ := by
  let p : G × G × G → G := fun z =>
    (if ω 0 = 0 then 0 else z.1) + (if ω 1 = 0 then 0 else z.2.1) +
      (if ω 2 = 0 then 0 else z.2.2)
  have hp : Measurable p := by
    unfold p
    split_ifs <;> fun_prop
  exact vertex_measure μ p hp

/-- Continuous product perturbation from measure-preserving
marginals; in particular this applies to all eight cube vertices. -/
theorem product_L1 {X I : Type*} [MeasurableSpace X]
    (ν : Measure X) (s : Finset I) (v : I → X → G) (f g : I → G → ℂ)
    (hv : ∀ i ∈ s, MeasurePreserving (v i) ν μ)
    (hf : ∀ i ∈ s, Measurable (f i)) (hg : ∀ i ∈ s, Measurable (g i))
    (hf1 : ∀ i ∈ s, ∀ x, ‖f i x‖ ≤ 1) (hg1 : ∀ i ∈ s, ∀ x, ‖g i x‖ ≤ 1) :
    (∫⁻ z, ENNReal.ofReal ‖(∏ i ∈ s, f i (v i z))-(∏ i ∈ s, g i (v i z))‖ ∂ν) ≤
      ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal ‖f i x-g i x‖ ∂μ := by
  classical
  have hd (i : I) (hi : i ∈ s) : Measurable (fun x => ENNReal.ofReal ‖f i x-g i x‖) :=
    by fun_prop
  calc
    _ ≤ ∫⁻ z, ∑ i ∈ s, ENNReal.ofReal ‖f i (v i z)-g i (v i z)‖ ∂ν := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal _ ≤ ∑ i ∈ s, ENNReal.ofReal ‖f i (v i z)-g i (v i z)‖
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (bounded_product_diff s
        (fun i => f i (v i z)) (fun i => g i (v i z))
        (fun i hi => hf1 i hi _) (fun i hi => hg1 i hi _))
    _ = ∑ i ∈ s, ∫⁻ z, ENNReal.ofReal ‖f i (v i z)-g i (v i z)‖ ∂ν := by
      have hm : ∀ i ∈ s, AEMeasurable
          (fun z => ENNReal.ofReal ‖f i (v i z)-g i (v i z)‖) ν :=
        fun i hi => ((hd i hi).comp (hv i hi).measurable).aemeasurable
      rw [lintegral_finsetSum' _ hm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hv i hi).lintegral_comp (hd i hi)

/-- The mixed cube integrands are L1-continuous on bounded inputs. Conjugation of the odd vertices can be
incorporated in f and g. -/
theorem cube_L1 (f g : (Fin 3 → Fin 2) → G → ℂ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hf1 : ∀ i x, ‖f i x‖ ≤ 1) (hg1 : ∀ i x, ‖g i x‖ ≤ 1) :
    (∫⁻ z, ENNReal.ofReal ‖(∏ i, f i (cubeVertexMap i z))-(∏ i, g i (cubeVertexMap i z))‖
      ∂cubeMeasure μ) ≤ ∑ i, ∫⁻ x, ENNReal.ofReal ‖f i x-g i x‖ ∂μ := by
  exact product_L1 μ (cubeMeasure μ) Finset.univ cubeVertexMap f g
    (fun i _ => binary_vertex μ i) (fun i _ => hf i) (fun i _ => hg i)
    (fun i _ => hf1 i) (fun i _ => hg1 i)

end CubePerturbation
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators

/-- Specialize the continuous perturbation estimate to the manuscript's
conjugated U3 integrand: eight times the one-function L1 error. -/
theorem raw_cube_L1 {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (f g : G → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    let F := fun (ω : Fin 3 → Fin 2) x => if (∑ i : Fin 3, (ω i).val) % 2 = 0 then f x else star (f x)
    let G' := fun (ω : Fin 3 → Fin 2) x => if (∑ i : Fin 3, (ω i).val) % 2 = 0 then g x else star (g x)
    (∫⁻ z, ENNReal.ofReal ‖(∏ i, F i (cubeVertexMap i z))-(∏ i, G' i (cubeVertexMap i z))‖
      ∂cubeMeasure μ) ≤ 8*(∫⁻ x, ENNReal.ofReal ‖f x-g x‖ ∂μ) := by
  dsimp only
  let F := fun (ω : Fin 3 → Fin 2) x => if (∑ i : Fin 3, (ω i).val) % 2 = 0 then f x else star (f x)
  let G' := fun (ω : Fin 3 → Fin 2) x => if (∑ i : Fin 3, (ω i).val) % 2 = 0 then g x else star (g x)
  have hF : ∀ i, Measurable (F i) := by
    intro i; unfold F; split_ifs <;> fun_prop
  have hG : ∀ i, Measurable (G' i) := by
    intro i; unfold G'; split_ifs <;> fun_prop
  have hF1 : ∀ i x, ‖F i x‖ ≤ 1 := by
    intro i x; unfold F; split_ifs <;> simpa using hf1 x
  have hG1 : ∀ i x, ‖G' i x‖ ≤ 1 := by
    intro i x; unfold G'; split_ifs <;> simpa using hg1 x
  have hdiff (i : Fin 3 → Fin 2) (x : G) : ‖F i x-G' i x‖ = ‖f x-g x‖ := by
    unfold F G'
    split_ifs
    · rfl
    · rw [← star_sub, norm_star]
  have h := cube_L1 μ F G' hF hG hF1 hG1
  have hc : Fintype.card (Fin 3 → Fin 2) = 8 := by simp
  simp only [hdiff] at h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, Nat.cast_ofNat] at h
  exact h

end TrilinearHilbert

/-!
Continuous diagonal energy, a measure-theoretic Cauchy–Schwarz
step, and the finite reflection iteration.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
noncomputable section

section DiagonalEnergy
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

def cubeFace (f : G → ℂ) (a b x : G) : ℂ :=
  f x * star (f (x+a)) * star (f (x+b)) * f (x+a+b)

/-- Exact factorization of the indexed eight-vertex integrand. -/
theorem cube_face (f : G → ℂ) (x a b c : G) :
    (∏ ω : Fin 3 → Fin 2,
      let z := f (cubeVertexMap ω (x,a,b,c))
      if (∑ i : Fin 3, (ω i).val) % 2 = 0 then z else star z) =
    cubeFace f a b x * star (cubeFace f a b (x+c)) := by
  have hu : (Finset.univ : Finset (Fin 3 → Fin 2)) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, cubeVertexMap,
    cubeFace, star_mul, add_assoc, add_comm, add_left_comm] <;> ring

/-- Translation invariance followed by Fubini in iterated form. Unlike
finite sums, these are Bochner integrals with respect to Haar measure. -/
theorem correlation_energy (g : G → ℂ) :
    (∫ x, ∫ c, g x * star (g (x+c)) ∂μ ∂μ) =
      ((‖∫ x, g x ∂μ‖^2 : ℝ) : ℂ) := by
  have ht (x : G) : (∫ c, star (g (x+c)) ∂μ) = star (∫ y, g y ∂μ) := by
    calc
      _ = ∫ c, star (g c) ∂μ := by
        simpa only using (integral_add_left_eq_self (μ:=μ) (f:=fun y => star (g y)) x)
      _ = _ := by exact integral_conj
  simp_rw [integral_const_mul, ht, integral_mul_const]
  change (∫ x, g x ∂μ) * (starRingEnd ℂ) (∫ x, g x ∂μ) = _
  rw [Complex.sq_norm]
  exact Complex.mul_conj _

/-- The cube with integration order a,b,x,c. For bounded measurable
inputs Fubini identifies this with the product-Haar formulation. -/
def iteratedCube (f : G → ℂ) : ℂ :=
  ∫ a, ∫ b, ∫ x, ∫ c,
    (∏ ω : Fin 3 → Fin 2,
      let z := f (cubeVertexMap ω (x,a,b,c))
      if (∑ i : Fin 3, (ω i).val) % 2 = 0 then z else star z) ∂μ ∂μ ∂μ ∂μ

/-- Diagonal U3 energy is a nonnegative real integral of squares. -/
theorem iterated_cube_energy (f : G → ℂ) :
    iteratedCube μ f =
      ((∫ a, ∫ b, ‖∫ x, cubeFace f a b x ∂μ‖^2 ∂μ ∂μ : ℝ) : ℂ) := by
  unfold iteratedCube
  simp_rw [cube_face, correlation_energy μ, integral_complex_ofReal]

theorem iterated_cube_nonnegative (f : G → ℂ) : 0 ≤ (iteratedCube μ f).re := by
  rw [iterated_cube_energy, Complex.ofReal_re]
  exact integral_nonneg (fun a => integral_nonneg (fun b => sq_nonneg _))

theorem iterated_cube_real (f : G → ℂ) : (iteratedCube μ f).im = 0 := by
  rw [iterated_cube_energy, Complex.ofReal_im]
end DiagonalEnergy

/-- Algebraic discriminant argument, including the zero-energy case. This avoids division by zero in the
continuous Cauchy–Schwarz step. -/
theorem cube_discriminant (a b c : ℝ) (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a*t^2-2*c*t+b) : c^2 ≤ a*b := by
  by_cases hz : a = 0
  · by_cases hc : c = 0
    · simp [hz,hc]
    · have ht := h ((b+1)/(2*c))
      have he : 2*c*((b+1)/(2*c)) = b+1 := by
        field_simp [hc]
      rw [hz,zero_mul,zero_sub,he] at ht
      linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    have ht := mul_nonneg ha (h (c/a))
    have he : a*(a*(c/a)^2-2*c*(c/a)+b) = a*b-c^2 := by
      field_simp [hz] <;> ring
    rw [he] at ht
    linarith

section Reflection
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Cauchy–Schwarz for real integrals, via a nonnegative square. Only integrability of the three displayed
products is needed. -/
theorem real_integral_cs (ν : Measure X) (u v : X → ℝ)
    (hu : Integrable (fun x => u x ^ 2) ν)
    (hv : Integrable (fun x => v x ^ 2) ν)
    (huv : Integrable (fun x => u x * v x) ν) :
    (∫ x, u x*v x ∂ν)^2 ≤ (∫ x, u x^2 ∂ν)*(∫ x, v x^2 ∂ν) := by
  apply cube_discriminant _ _ _ (integral_nonneg (fun x => sq_nonneg (u x)))
  intro t
  have hi : 0 ≤ ∫ x, t^2*u x^2-(2*t)*(u x*v x)+v x^2 ∂ν :=
    integral_nonneg (fun x => by
      change 0 ≤ t^2*u x^2-(2*t)*(u x*v x)+v x^2
      nlinarith [sq_nonneg (t*u x-v x)])
  have i1 : Integrable (fun x => t^2*u x^2) ν := hu.const_mul (t^2)
  have i2 : Integrable (fun x => (2*t)*(u x*v x)) ν := huv.const_mul (2*t)
  have i3 : Integrable (fun x => t^2*u x^2-(2*t)*(u x*v x)) ν := i1.sub i2
  rw [integral_add i3 hv, integral_sub i1 i2,
      integral_const_mul, integral_const_mul] at hi
  convert hi using 1 <;> ring

/-- Complex Cauchy–Schwarz for the integral of a product of two sections. In application the sections are the two
four-factor box halves. -/
theorem complex_integral_cs (ν : Measure X) (u v : X → ℂ)
    (hu : Integrable (fun x => ‖u x‖^2) ν)
    (hv : Integrable (fun x => ‖v x‖^2) ν)
    (huv : Integrable (fun x => ‖u x‖*‖v x‖) ν) :
    ‖∫ x, u x*star (v x) ∂ν‖^2 ≤ (∫ x, ‖u x‖^2 ∂ν)*(∫ x, ‖v x‖^2 ∂ν) := by
  have h : ‖∫ x, u x*star (v x) ∂ν‖ ≤ ∫ x, ‖u x‖*‖v x‖ ∂ν := by
    simpa only [norm_mul,norm_star] using
      (norm_integral_le_integral_norm (μ:=ν) (fun x => u x*star (v x)))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (real_integral_cs ν (fun x => ‖u x‖) (fun x => ‖v x‖) hu hv huv)

/-- Fubini reflection step in iterated-integral form. The reflected box
halves on the right are integrals of squared section averages. To use this for U3, the appropriate
six-variable box coordinate
identities and integrability of the sections must also be established. -/
theorem section_reflection (ν : Measure X) (ρ : Measure Y) (F H : X → Y → ℂ)
    (hF : Integrable (fun x => ‖∫ y, F x y ∂ρ‖^2) ν)
    (hH : Integrable (fun x => ‖∫ y, H x y ∂ρ‖^2) ν)
    (hFH : Integrable (fun x => ‖∫ y, F x y ∂ρ‖*‖∫ y, H x y ∂ρ‖) ν) :
    ‖∫ x, ∫ y, ∫ z, F x y*star (H x z) ∂ρ ∂ρ ∂ν‖^2 ≤
      (∫ x, ‖∫ y, F x y ∂ρ‖^2 ∂ν)*(∫ x, ‖∫ y, H x y ∂ρ‖^2 ∂ν) := by
  have hst (x : X) : (∫ z, star (H x z) ∂ρ) = star (∫ z, H x z ∂ρ) := integral_conj
  simp_rw [integral_const_mul,hst,integral_mul_const]
  exact complex_integral_cs ν (fun x => ∫ y, F x y ∂ρ)
    (fun x => ∫ y, H x y ∂ρ) hF hH hFH
end Reflection

abbrev CubeVertex := Fin 3 → Fin 2

def cubeReflect {A : Type*} (j : Fin 3) (b : Fin 2) (F : CubeVertex → A) :
    CubeVertex → A := fun ω => F (fun i => if i=j then b else ω i)

/-- Three successive reflections freeze every coordinate. -/
theorem reflect_constant {A : Type*} (F : CubeVertex → A) (a b c : Fin 2) :
    cubeReflect 2 c (cubeReflect 1 b (cubeReflect 0 a F)) =
      fun _ => F ![a,b,c] := by
  funext ω
  unfold cubeReflect
  congr 1
  funext j
  fin_cases j <;> simp

/-- Pure three-step Cauchy–Schwarz iteration. -/
theorem reflection_iteration {A : Type*} (L : (CubeVertex → A) → ℝ)
    (hn : ∀ F, 0 ≤ L F)
    (href : ∀ F j, (L F)^2 ≤ L (cubeReflect j 0 F)*L (cubeReflect j 1 F))
    (F : CubeVertex → A) :
    (L F)^8 ≤ ∏ ω : CubeVertex, L (fun _ => F ω) := by
  have h4 (G : CubeVertex → A) : (L G)^4 ≤
      (L (cubeReflect 2 0 (cubeReflect 1 0 G))*L (cubeReflect 2 1 (cubeReflect 1 0 G)))*
      (L (cubeReflect 2 0 (cubeReflect 1 1 G))*L (cubeReflect 2 1 (cubeReflect 1 1 G))) := by
    calc
      _ = ((L G)^2)^2 := by ring
      _ ≤ (L (cubeReflect 1 0 G)*L (cubeReflect 1 1 G))^2 :=
        pow_le_pow_left₀ (sq_nonneg _) (href G 1) 2
      _ = (L (cubeReflect 1 0 G))^2*(L (cubeReflect 1 1 G))^2 := by ring
      _ ≤ _ := mul_le_mul (href _ 2) (href _ 2) (sq_nonneg _) (mul_nonneg (hn _) (hn _))
  have h8 : (L F)^8 ≤ (L (cubeReflect 0 0 F))^4*(L (cubeReflect 0 1 F))^4 := by
    calc
      _ = ((L F)^2)^4 := by ring
      _ ≤ (L (cubeReflect 0 0 F)*L (cubeReflect 0 1 F))^4 :=
        pow_le_pow_left₀ (sq_nonneg _) (href F 0) 4
      _ = _ := by ring
  refine h8.trans ?_
  have h := mul_le_mul (h4 (cubeReflect 0 0 F)) (h4 (cubeReflect 0 1 F))
    (pow_nonneg (hn _) _) (mul_nonneg (mul_nonneg (hn _) (hn _)) (mul_nonneg (hn _) (hn _)))
  simp only [reflect_constant] at h
  refine h.trans_eq ?_
  have hu : (Finset.univ : Finset CubeVertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  rw [hu]
  simp (disch := decide) [Finset.prod_insert] <;> ring

/-- Nonnegative eighth roots turn the power form of GCS into its usual
norm form, without an extra strict positivity assumption. -/
theorem gcs_root {I : Type*} [Fintype I] (x : ℝ) (u : I → ℝ)
    (hx : 0 ≤ x) (hu : ∀ i, 0 ≤ u i)
    (h : x^8 ≤ ∏ i, (u i)^8) : x ≤ ∏ i, u i := by
  rw [Finset.prod_pow] at h
  by_contra! hbad
  have hprod : 0 ≤ ∏ i, u i := Finset.prod_nonneg (fun i _ => hu i)
  have hstrict : (∏ i, u i)^8 < x^8 := by
    gcongr
  exact (not_lt_of_ge h) hstrict

/-- No wraparound at a vertex of a supported real cube on the circle
of length 16. The integer lift is forced to vanish. -/
theorem no_wrap (y : ℝ) (k : ℤ) (hy₀ : -3 ≤ y) (hy₁ : y ≤ 4)
    (hz₀ : 0 ≤ y-16*(k:ℝ)) (hz₁ : y-16*(k:ℝ) < 1) : k = 0 := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with h | h
  · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith
  · have h' : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith

/-- The lifted vertices of a supported cube lie in the window used in
the manuscript's no-wrap argument. -/
theorem vertex_window (x a b c : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (ω : CubeVertex) :
    -3 ≤ cubeVertexMap ω (x,a,b,c) ∧ cubeVertexMap ω (x,a,b,c) ≤ 4 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  unfold cubeVertexMap
  dsimp
  split_ifs <;> constructor <;> linarith

/-- Integer-grid analogue: supported representatives in [0,L) have no
wraparound within the lifted cube window of the length-16L circle. -/
theorem discrete_no_wrap (L : ℤ) (hL : 0 < L) (y k : ℤ)
    (hy₀ : -3*L ≤ y) (hy₁ : y ≤ 4*L)
    (hz₀ : 0 ≤ y-16*L*k) (hz₁ : y-16*L*k < L) : k = 0 := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with h | h
  · have h' : k ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left h' (show 0 ≤ 16*L by positivity)
    linarith
  · have h' : 1 ≤ k := by omega
    have hm := mul_le_mul_of_nonneg_left h' (show 0 ≤ 16*L by positivity)
    linarith

/-- Quantitative continuous-to-discrete approximation transfer. The two
perturbation inequalities follow from bounded cube telescoping; the
smooth approximation and grid convergence must be supplied separately. -/
theorem transfer_error (C D Ca Da : ℂ) (ε η : ℝ)
    (hc : ‖C-Ca‖ ≤ 8*ε) (hd : ‖D-Da‖ ≤ 8*ε) (ha : ‖Ca-Da‖ ≤ η) :
    ‖C-D‖ ≤ 16*ε+η := by
  have he : C-D = (C-Ca)+(Ca-Da)+(Da-D) := by ring
  rw [he]
  have ht := norm_add_le ((C-Ca)+(Ca-Da)) (Da-D)
  have hta := norm_add_le (C-Ca) (Ca-Da)
  rw [norm_sub_rev Da D] at ht
  linarith

end
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

/-- Convergence on a dense class plus uniform perturbation control implies
convergence of the original cube averages. -/
theorem transfer_limit {ι : Type*} (l : Filter ι) (D : ι → ℂ) (C : ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Ca : ℂ, ∃ Da : ι → ℂ,
      ‖C-Ca‖ ≤ 8*ε ∧ (∀ᶠ n in l, ‖D n-Da n‖ ≤ 8*ε) ∧
      Tendsto Da l (𝓝 Ca)) : Tendsto D l (𝓝 C) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨Ca,Da,hC,hD,hlim⟩ := h (δ/64) (by positivity)
  have hsmall := Metric.tendsto_nhds.mp hlim (δ/2) (by positivity)
  filter_upwards [hD,hsmall] with n hn hna
  rw [dist_eq_norm] at hna ⊢
  have ha : ‖Ca-Da n‖ ≤ δ/2 := by
    rw [norm_sub_rev]
    exact hna.le
  have hb := transfer_error C (D n) Ca (Da n) (δ/64) (δ/2) hC hn ha
  rw [norm_sub_rev] at hb
  linarith

/-- A cell average is close to a chosen sample when the oscillation is
uniformly small. A normalized cell measure is a probability measure. -/
theorem cell_average {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → ℂ) (z : ℂ) (ε : ℝ)
    (hf : Integrable f ν) (h : ∀ᵐ x ∂ν, ‖f x-z‖ ≤ ε) :
    ‖(∫ x, f x ∂ν)-z‖ ≤ ε := by
  have hi : Integrable (fun x => f x-z) ν := hf.sub (integrable_const z)
  have hc : (∫ _ : X, z ∂ν) = z := by simp
  calc
    _ = ‖∫ x, f x-z ∂ν‖ := by rw [integral_sub hf (integrable_const z),hc]
    _ ≤ ∫ x, ‖f x-z‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : X, ε ∂ν := integral_mono_ae hi.norm (integrable_const ε) h
    _ = ε := by simp

/-- Transfer through a positive denominator. Both cube limits
must already be proved; the indicator limit is required to be positive. -/
theorem normalized_limit {ι : Type*} (l : Filter ι) (N D : ι → ℝ)
    (a b : ℝ) (hN : Tendsto N l (𝓝 a)) (hD : Tendsto D l (𝓝 b))
    (hb : 0 < b) : Tendsto (fun n => N n / D n) l (𝓝 (a/b)) := by
  exact hN.div hD hb.ne'

end
end TrilinearHilbert

/-!
Work directly on the four Haar cube coordinates, rather
than requiring a six-variable box as an intermediate object. For a
reflection in the last increment, Haar translation converts (x,x+c)
to independent variables.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
noncomputable section

section MixedHaar
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- The lower-parity face at a fixed value of the last binary coordinate. -/
def cubeHalf (F : CubeVertex → G → ℂ) (j : Fin 2) (p : G × G) (x : G) : ℂ :=
  F ![0,0,j] x * star (F ![1,0,j] (x+p.1)) *
    star (F ![0,1,j] (x+p.2)) * F ![1,1,j] (x+p.1+p.2)

def cubeRaw (F : CubeVertex → G → ℂ) (z : G × G × G × G) : ℂ :=
  ∏ ω : CubeVertex,
    if (∑ i : Fin 3, (ω i).val) % 2 = 0 then F ω (cubeVertexMap ω z)
    else star (F ω (cubeVertexMap ω z))

theorem mixed_face (F : CubeVertex → G → ℂ) (x a b c : G) :
    cubeRaw F (x,a,b,c) = cubeHalf F 0 (a,b) x * star (cubeHalf F 1 (a,b) (x+c)) := by
  have hu : (Finset.univ : Finset CubeVertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  unfold cubeRaw
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, cubeVertexMap,
    cubeHalf, star_mul, add_assoc, add_comm, add_left_comm] <;> ring

/-- A single Haar translation removes the last increment, for arbitrary
mixed faces. This uses total Bochner integrals; no section identities
are assumed. -/
theorem mixed_correlation (f g : G → ℂ) :
    (∫ x, ∫ c, f x * star (g (x+c)) ∂μ ∂μ) =
      (∫ x, f x ∂μ) * star (∫ y, g y ∂μ) := by
  have ht (x : G) : (∫ c, star (g (x+c)) ∂μ) = star (∫ y, g y ∂μ) := by
    calc
      _ = ∫ c, star (g c) ∂μ := by
        simpa only using (integral_add_left_eq_self (μ:=μ) (f:=fun y => star (g y)) x)
      _ = _ := by exact integral_conj
  simp_rw [integral_const_mul, ht, integral_mul_const]

/-- Same mixed cube in the order (a,b),x,c. -/
def cubeMixed (F : CubeVertex → G → ℂ) : ℂ :=
  ∫ p : G × G, ∫ x, ∫ c, cubeRaw F (x,p.1,p.2,c) ∂μ ∂μ ∂(μ.prod μ)

def cubeAverage (F : CubeVertex → G → ℂ) (j : Fin 2) (p : G × G) : ℂ :=
  ∫ x, cubeHalf F j p x ∂μ

theorem mixed_pair (F : CubeVertex → G → ℂ) :
    cubeMixed μ F = ∫ p, cubeAverage μ F 0 p * star (cubeAverage μ F 1 p) ∂(μ.prod μ) := by
  unfold cubeMixed cubeAverage
  simp_rw [mixed_face, mixed_correlation μ]

theorem half_reflect (F : CubeVertex → G → ℂ) (j k : Fin 2) (p : G × G) (x : G) :
    cubeHalf (cubeReflect 2 j F) k p x = cubeHalf F j p x := by
  have h (a b : Fin 2) : (fun i : Fin 3 => if i=2 then j else (![a,b,k] : CubeVertex) i) = ![a,b,j] := by
    funext i
    fin_cases i <;> simp
  unfold cubeHalf cubeReflect
  simp only [h]

theorem reflected_energy (F : CubeVertex → G → ℂ) (j : Fin 2) :
    cubeMixed μ (cubeReflect 2 j F) =
      ((∫ p, ‖cubeAverage μ F j p‖^2 ∂(μ.prod μ) : ℝ) : ℂ) := by
  rw [mixed_pair]
  simp only [cubeAverage, half_reflect]
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [Complex.sq_norm]
  exact Complex.mul_conj _

theorem half_measurable (F : CubeVertex → G → ℂ) (j : Fin 2)
    (hf : ∀ i, Measurable (F i)) :
    Measurable (fun z : (G × G) × G => cubeHalf F j z.1 z.2) := by
  unfold cubeHalf
  fun_prop

theorem half_bound (F : CubeVertex → G → ℂ) (j : Fin 2)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (p : G × G) (x : G) : ‖cubeHalf F j p x‖ ≤ 1 := by
  simp only [cubeHalf, norm_mul, norm_star]
  calc
    _ ≤ (1:ℝ)*1*1*1 := by gcongr <;> exact hF _ _
    _ = 1 := by ring

theorem average_measurable (F : CubeVertex → G → ℂ) (j : Fin 2)
    (hf : ∀ i, Measurable (F i)) : Measurable (cubeAverage μ F j) := by
  exact (half_measurable F j hf).stronglyMeasurable.integral_prod_right'.measurable

theorem average_bound (F : CubeVertex → G → ℂ) (j : Fin 2)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (p : G × G) : ‖cubeAverage μ F j p‖ ≤ 1 := by
  unfold cubeAverage
  simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (Filter.Eventually.of_forall (fun x => half_bound F j hF p x)))

/-- Last-axis continuous reflection for bounded measurable inputs. The integrability of the two section energies
follows from probability
normalization and the uniform bounds, rather than being assumed. -/
theorem last_reflection (F : CubeVertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    ‖cubeMixed μ F‖^2 ≤
      ‖cubeMixed μ (cubeReflect 2 0 F)‖ * ‖cubeMixed μ (cubeReflect 2 1 F)‖ := by
  let ν := μ.prod μ
  let u := cubeAverage μ F 0
  let v := cubeAverage μ F 1
  have hu : Measurable u := average_measurable μ F 0 hf
  have hv : Measurable v := average_measurable μ F 1 hf
  have hb (j : Fin 2) (p : G × G) := average_bound μ F j hF p
  have hU : Integrable (fun p => ‖u p‖^2) ν := by
    apply Integrable.of_bound (C:=1) (by fun_prop)
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa [u] using (pow_le_pow_left₀ (norm_nonneg _) (hb 0 p) 2)
  have hV : Integrable (fun p => ‖v p‖^2) ν := by
    apply Integrable.of_bound (C:=1) (by fun_prop)
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa [v] using (pow_le_pow_left₀ (norm_nonneg _) (hb 1 p) 2)
  have hUV : Integrable (fun p => ‖u p‖ * ‖v p‖) ν := by
    apply Integrable.of_bound (C:=1) (by fun_prop)
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    simpa [u,v] using (mul_le_mul (hb 0 p) (hb 1 p) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1))
  have h := complex_integral_cs ν u v hU hV hUV
  rw [mixed_pair, reflected_energy, reflected_energy]
  simp only [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact h

theorem diagonal_energy (f : G → ℂ) :
    cubeMixed μ (fun _ => f) =
      ((∫ p, ‖cubeAverage μ (fun _ => f) 0 p‖^2 ∂(μ.prod μ) : ℝ) : ℂ) := by
  have h : cubeReflect 2 0 (fun _ : CubeVertex => f) = (fun _ => f) := rfl
  simpa only [h] using reflected_energy μ (fun _ => f) 0

theorem iterated_mixed (F : CubeVertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    cubeMixed μ F = ∫ a, ∫ b, ∫ x, ∫ c, cubeRaw F (x,a,b,c) ∂μ ∂μ ∂μ ∂μ := by
  rw [mixed_pair]
  simp_rw [mixed_face, mixed_correlation μ]
  have h0 := average_measurable μ F 0 hf
  have h1 := average_measurable μ F 1 hf
  have hm : Measurable (fun p => cubeAverage μ F 0 p * star (cubeAverage μ F 1 p)) := by
    fun_prop
  have hi : Integrable (fun p => cubeAverage μ F 0 p * star (cubeAverage μ F 1 p)) (μ.prod μ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [] with p
    rw [norm_mul,norm_star]
    simpa using mul_le_mul (average_bound μ F 0 hF p)
      (average_bound μ F 1 hF p) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  exact integral_prod _ hi

theorem diagonal_identification (f : G → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    cubeMixed μ (fun _ => f) = iteratedCube μ f := by
  rw [iterated_mixed μ _ (fun _ => hf) (fun _ => hb)]
  rfl

end MixedHaar

/-- A positive indicator cube region gives a positive denominator. This
abstract measure statement isolates the remaining concrete T16 box measure. -/
theorem positive_indicator_region {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (A : Set X) (hA : MeasurableSet A)
    (f : X → ℝ) (hf : Integrable f ν) (hn : ∀ x, 0 ≤ f x)
    (h1 : ∀ x ∈ A, 1 ≤ f x) (hpos : 0 < (ν A).toReal) :
    0 < ∫ x, f x ∂ν := by
  have hle : ∀ x, A.indicator (fun _ : X => (1:ℝ)) x ≤ f x := by
    intro x
    by_cases hx : x ∈ A
    · simpa [Set.indicator_of_mem hx] using h1 x hx
    · simpa [Set.indicator_of_notMem hx] using hn x
  have he : (∫ x in A, (1:ℝ) ∂ν) = (ν A).toReal := by simp [Measure.real]
  have hj := integral_mono ((integrable_const (1:ℝ)).indicator hA) hf hle
  rw [integral_indicator hA, he] at hj
  exact hpos.trans_le hj

/-- An explicit positive-volume box of supported real cube vertices. -/
theorem positive_box (x a b c : ℝ) (hx : 0 ≤ x ∧ x ≤ 1/4)
    (ha : 0 ≤ a ∧ a ≤ 1/8) (hb : 0 ≤ b ∧ b ≤ 1/8) (hc : 0 ≤ c ∧ c ≤ 1/8)
    (ω : CubeVertex) : 0 ≤ cubeVertexMap ω (x,a,b,c) ∧ cubeVertexMap ω (x,a,b,c) < 1 := by
  unfold cubeVertexMap
  split_ifs <;> constructor <;> linarith [hx.1,hx.2,ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

end
end TrilinearHilbert

/-!
Cyclic invariance of the common product-Haar cube, all
three reflections, and the mixed eighth-power estimate.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators
noncomputable section

section CyclicHaar
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- Bounded measurable functions on a probability space are integrable. -/
theorem bounded_integrable {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → ℂ)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) : Integrable f ν := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall hb

/-- Uniform boundedness of parameter integrals, including every section. -/
theorem section_bound {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (f : X → Y → ℂ)
    (hb : ∀ x y, ‖f x y‖ ≤ 1) (x : X) : ‖∫ y, f x y ∂ν‖ ≤ 1 := by
  exact (norm_integral_le_of_norm_le_const (μ:=ν)
    (Filter.Eventually.of_forall (hb x))).trans (by simp)

/-- Fubini for a jointly measurable bounded kernel. -/
theorem cube_fubini {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (f : X × Y → ℂ) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    (∫ z, f z ∂(ν.prod ρ)) = ∫ x, ∫ y, f (x,y) ∂ρ ∂ν := by
  exact integral_prod f (bounded_integrable (ν.prod ρ) f hf hb)

/-- Fubini swap, with integrability supplied by the boundedness hypotheses. -/
theorem cube_swap_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (f : X × Y → ℂ) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    (∫ x, ∫ y, f (x,y) ∂ρ ∂ν) = ∫ y, ∫ x, f (x,y) ∂ν ∂ρ := by
  exact integral_integral_swap (f:=fun x y => f (x,y))
    (bounded_integrable (ν.prod ρ) f hf hb)

/-- Common cube integral with the manuscript's order of coordinates. -/
def cubeProduct (F : CubeVertex → G → ℂ) : ℂ :=
  ∫ z, cubeRaw F z ∂cubeMeasure μ

theorem raw_measurable (F : CubeVertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) : Measurable (cubeRaw F) := by
  unfold cubeRaw cubeVertexMap
  fun_prop

theorem raw_bound (F : CubeVertex → G → ℂ)
    (hb : ∀ i x, ‖F i x‖ ≤ 1) (z : G × G × G × G) : ‖cubeRaw F z‖ ≤ 1 := by
  rcases z with ⟨x,a,b,c⟩
  rw [mixed_face, norm_mul, norm_star]
  simpa using mul_le_mul (half_bound F 0 hb (a,b) x)
    (half_bound F 1 hb (a,b) (x+c)) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

/-- A Fubini bridge between the common product measure and the actual
last-axis mixed functional. All kernels here are bounded and measurable. -/
theorem product_eq_mixed (F : CubeVertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    cubeProduct μ F = cubeMixed μ F := by
  let H : G × (G × G) → G → ℂ := fun p c => cubeRaw F (p.1,p.2.1,p.2.2,c)
  have hH : Measurable (Function.uncurry H) :=
    (raw_measurable F hf).comp (by fun_prop :
      Measurable (fun q : (G × (G × G)) × G => (q.1.1,q.1.2.1,q.1.2.2,q.2)))
  let K : G × (G × G) → ℂ := fun p => ∫ c, H p c ∂μ
  have hK : Measurable K := hH.stronglyMeasurable.integral_prod_right'.measurable
  have hk (p : G × (G × G)) : ‖K p‖ ≤ 1 :=
    section_bound μ H (fun p c => raw_bound F hb (p.1,p.2.1,p.2.2,c)) p
  have hx (x : G) : (∫ z : G × G × G, cubeRaw F (x,z.1,z.2.1,z.2.2)
      ∂(μ.prod (μ.prod μ))) = ∫ a, ∫ b, K (x,a,b) ∂μ ∂μ := by
    rw [cube_fubini μ (μ.prod μ) (fun z : G × G × G => cubeRaw F (x,z.1,z.2.1,z.2.2))
      ((raw_measurable F hf).comp
        (by fun_prop : Measurable (fun z : G × G × G => (x,z.1,z.2.1,z.2.2))))
      (fun z => raw_bound F hb _)]
    apply integral_congr_ae
    filter_upwards [] with a
    exact cube_fubini μ μ (fun q : G × G => cubeRaw F (x,a,q.1,q.2))
      ((raw_measurable F hf).comp
        (by fun_prop : Measurable (fun q : G × G => (x,a,q.1,q.2))))
      (fun z => raw_bound F hb _)
  unfold cubeProduct cubeMeasure
  rw [cube_fubini μ (μ.prod (μ.prod μ)) _ (raw_measurable F hf) (raw_bound F hb)]
  simp_rw [hx]
  have hp (x : G) : (∫ a, ∫ b, K (x,a,b) ∂μ ∂μ) = ∫ p, K (x,p) ∂(μ.prod μ) :=
    (cube_fubini μ μ _ (hK.comp (by fun_prop)) (fun p => hk (x,p))).symm
  simp_rw [hp]
  rw [cube_swap_integral μ (μ.prod μ) K hK hk] <;> rfl

/-- Cycle the three increments without altering the base point. -/
def cubeRotate {X : Type*} (z : X × X × X × X) : X × X × X × X :=
  (z.1,z.2.2.1,z.2.2.2,z.2.1)

def rotateFamily {A : Type*} (F : CubeVertex → A) : CubeVertex → A :=
  fun ω => F ![ω 1,ω 2,ω 0]

theorem rotation_measure : MeasurePreserving (cubeRotate (X:=G))
    (cubeMeasure μ) (cubeMeasure μ) := by
  have h := (measurePreserving_prodAssoc μ μ μ).comp
    (Measure.measurePreserving_swap (μ:=μ) (ν:=μ.prod μ))
  exact (MeasurePreserving.id μ).prod h

/-- The cyclic relabeling preserves parity and the full eight-factor product. -/
theorem raw_rotate (F : CubeVertex → G → ℂ) (z : G × G × G × G) :
    cubeRaw (rotateFamily F) z = cubeRaw F (cubeRotate z) := by
  rcases z with ⟨x,a,b,c⟩
  have hu : (Finset.univ : Finset CubeVertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  unfold cubeRaw
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, cubeVertexMap,
    rotateFamily, cubeRotate, add_assoc, add_comm, add_left_comm] <;>
      first | ring1 | (left; ring1)

theorem mixed_rotate (F : CubeVertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    cubeMixed μ (rotateFamily F) = cubeMixed μ F := by
  rw [← product_eq_mixed μ F hf hb,
    ← product_eq_mixed μ (rotateFamily F) (fun i => hf _) (fun i x => hb _ x)]
  unfold cubeProduct
  simp_rw [raw_rotate]
  have h := integral_map_of_stronglyMeasurable (μ := cubeMeasure μ)
    (rotation_measure μ).measurable
    (raw_measurable F hf).stronglyMeasurable
  rw [(rotation_measure μ).map_eq] at h
  exact h.symm

/-- Rotation transports reflections from axes 0 and 1 to 1 and 2. -/
theorem rotate_reflect0 {A : Type*} (F : CubeVertex → A) (b : Fin 2) :
    rotateFamily (cubeReflect 0 b F) = cubeReflect 1 b (rotateFamily F) := by
  funext ω
  unfold rotateFamily cubeReflect
  congr 1
  funext j
  fin_cases j <;> simp

theorem rotate_reflect1 {A : Type*} (F : CubeVertex → A) (b : Fin 2) :
    rotateFamily (cubeReflect 1 b F) = cubeReflect 2 b (rotateFamily F) := by
  funext ω
  unfold rotateFamily cubeReflect
  congr 1
  funext j
  fin_cases j <;> simp

theorem all_reflections (F : CubeVertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) (j : Fin 3) :
    ‖cubeMixed μ F‖^2 ≤
      ‖cubeMixed μ (cubeReflect j 0 F)‖ * ‖cubeMixed μ (cubeReflect j 1 F)‖ := by
  have rot (A : CubeVertex → G → ℂ) (ha : ∀ i, Measurable (A i))
      (hA : ∀ i x, ‖A i x‖ ≤ 1) := mixed_rotate μ A ha hA
  have h1 (A : CubeVertex → G → ℂ) (ha : ∀ i, Measurable (A i))
      (hA : ∀ i x, ‖A i x‖ ≤ 1) : ‖cubeMixed μ A‖^2 ≤
        ‖cubeMixed μ (cubeReflect 1 0 A)‖ * ‖cubeMixed μ (cubeReflect 1 1 A)‖ := by
    have h := last_reflection μ (rotateFamily A) (fun i => ha _) (fun i x => hA _ x)
    rw [rot A ha hA, ← rotate_reflect1, ← rotate_reflect1] at h
    rw [rot (cubeReflect 1 0 A) (fun i => ha _) (fun i x => hA _ x),
      rot (cubeReflect 1 1 A) (fun i => ha _) (fun i x => hA _ x)] at h
    exact h
  fin_cases j
  · have h := h1 (rotateFamily F) (fun i => hf _) (fun i x => hb _ x)
    rw [rot F hf hb, ← rotate_reflect0, ← rotate_reflect0] at h
    rw [rot (cubeReflect 0 0 F) (fun i => hf _) (fun i x => hb _ x),
      rot (cubeReflect 0 1 F) (fun i => hf _) (fun i x => hb _ x)] at h
    exact h
  · exact h1 F hf hb
  · exact last_reflection μ F hf hb

theorem gcs_power (F : CubeVertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    ‖cubeMixed μ F‖^8 ≤ ∏ ω : CubeVertex, ‖cubeMixed μ (fun _ => F ω)‖ := by
  let A := { f : G → ℂ // Measurable f ∧ ∀ x, ‖f x‖ ≤ 1 }
  let B : CubeVertex → A := fun i => ⟨F i,hf i,hb i⟩
  let L : (CubeVertex → A) → ℝ := fun E => ‖cubeMixed μ (fun i => (E i).val)‖
  have hr (E : CubeVertex → A) (j : Fin 3) : L E ^ 2 ≤
      L (cubeReflect j 0 E) * L (cubeReflect j 1 E) :=
    all_reflections μ (fun i => (E i).val) (fun i => (E i).property.1)
      (fun i => (E i).property.2) j
  exact reflection_iteration L (fun E => norm_nonneg _) hr B

/-- The U3 quantity on bounded measurable inputs, with a nonnegative
real eighth root. Its diagonal energy is the manuscript's raw cube. -/
def cubeUAux (f : G → ℂ) : ℝ := ‖cubeMixed μ (fun _ => f)‖ ^ (1/8 : ℝ)

theorem cube_U_nonneg (f : G → ℂ) : 0 ≤ cubeUAux μ f := by
  exact Real.rpow_nonneg (norm_nonneg _) _

theorem cube_U_power (f : G → ℂ) : cubeUAux μ f ^ 8 = ‖cubeMixed μ (fun _ => f)‖ := by
  unfold cubeUAux
  rw [← Real.rpow_mul_natCast (norm_nonneg (cubeMixed μ (fun _ => f)))]
  norm_num

theorem gcs (F : CubeVertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    ‖cubeMixed μ F‖ ≤ ∏ ω : CubeVertex, cubeUAux μ (F ω) := by
  apply gcs_root _ _ (norm_nonneg _) (fun i => cube_U_nonneg μ (F i))
  simpa only [cube_U_power] using gcs_power μ F hf hb

/-- For bounded measurable functions the eighth power equals the actual
product-Haar cube, with no absolute value or real-part ambiguity. -/
theorem cube_power (f : G → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    cubeProduct μ (fun _ => f) = (((cubeUAux μ f)^8 : ℝ) : ℂ) := by
  rw [product_eq_mixed μ _ (fun _ => hf) (fun _ => hb), cube_U_power,
    diagonal_energy μ f]
  have hn : 0 ≤ ∫ p, ‖cubeAverage μ (fun _ => f) 0 p‖^2 ∂(μ.prod μ) :=
    integral_nonneg (fun _ => sq_nonneg _)
  simp [Complex.norm_real, Real.norm_of_nonneg hn]

end CyclicHaar
end
end TrilinearHilbert

/-!
Bounded seminorm and the L2 integrand. Use the product
Haar functional so the same definition can later accept unbounded L2 inputs.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
section Seminorm
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

def cubeU (f : G → ℂ) : ℝ := ‖cubeProduct μ (fun _ => f)‖ ^ (1/8 : ℝ)

theorem U_nonneg (f : G → ℂ) : 0 ≤ cubeU μ f :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem U_power (f : G → ℂ) : cubeU μ f ^ 8 = ‖cubeProduct μ (fun _ => f)‖ := by
  unfold cubeU
  rw [← Real.rpow_mul_natCast (norm_nonneg (cubeProduct μ (fun _ => f)))]
  norm_num

theorem U_unit (f : G → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    cubeU μ f = cubeUAux μ f := by
  unfold cubeU cubeUAux
  rw [product_eq_mixed μ _ (fun _ => hf) (fun _ => hb)]

/-- Four even and four odd vertices give the same scalar multiplier for
all mixed families. This identity is pointwise, without integrability. -/
theorem raw_scale (c : ℂ) (F : CubeVertex → G → ℂ) (z : G × G × G × G) :
    cubeRaw (fun i x => c * F i x) z = (c^4 * (star c)^4) * cubeRaw F z := by
  have hu : (Finset.univ : Finset CubeVertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  unfold cubeRaw
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, star_mul] <;> ring

theorem product_scale (c : ℂ) (F : CubeVertex → G → ℂ) :
    cubeProduct μ (fun i x => c * F i x) = (c^4 * (star c)^4) * cubeProduct μ F := by
  unfold cubeProduct
  simp_rw [raw_scale]
  rw [integral_const_mul]

theorem product_scale_norm (c : ℂ) (F : CubeVertex → G → ℂ) :
    ‖cubeProduct μ (fun i x => c * F i x)‖ = ‖c‖^8 * ‖cubeProduct μ F‖ := by
  rw [product_scale μ, norm_mul, norm_mul, norm_pow, norm_pow, norm_star]
  ring

/-- Equality of nonnegative eighth powers determines the base, even at zero. -/
theorem cube_pow_injective (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^8 = b^8) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hs : a^8 < b^8 := by gcongr
    linarith
  · exact hab
  · have hs : b^8 < a^8 := by gcongr
    linarith

theorem U_scale (c : ℂ) (f : G → ℂ) :
    cubeU μ (fun x => c * f x) = ‖c‖ * cubeU μ f := by
  apply cube_pow_injective _ _ (U_nonneg μ _) (mul_nonneg (norm_nonneg _) (U_nonneg μ _))
  rw [U_power, mul_pow, U_power]
  exact product_scale_norm μ c (fun _ => f)

theorem cube_U_zero : cubeU μ (fun _ : G => 0) = 0 := by
  simpa using U_scale μ (0:ℂ) (fun _ : G => 1)

theorem gcs_bounded (F : CubeVertex → G → ℂ) (M : ℝ) (hM : 0 < M)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ M) :
    ‖cubeProduct μ F‖ ≤ ∏ i, cubeU μ (F i) := by
  let E : CubeVertex → G → ℂ := fun i x => (M:ℂ)⁻¹ * F i x
  have hMc : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hE : ∀ i, Measurable (E i) := by intro i; unfold E; fun_prop
  have hEb : ∀ i x, ‖E i x‖ ≤ 1 := by
    intro i x
    simp only [E, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    calc
      M⁻¹ * ‖F i x‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hb i x) (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hEF : F = fun i x => (M:ℂ) * E i x := by
    funext i x
    simp [E, ← mul_assoc, hMc]
  have h := gcs μ E hE hEb
  rw [← product_eq_mixed μ E hE hEb] at h
  have hU (i : CubeVertex) : cubeUAux μ (E i) = cubeU μ (E i) :=
    (U_unit μ (E i) (hE i) (hEb i)).symm
  simp_rw [hU] at h
  calc
    ‖cubeProduct μ F‖ = M^8 * ‖cubeProduct μ E‖ := by
      rw [hEF, product_scale_norm μ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    _ ≤ M^8 * ∏ i, cubeU μ (E i) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ∏ i, cubeU μ (F i) := by
      simp_rw [hEF, U_scale μ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
      rw [Finset.prod_mul_distrib]
      simp [Fintype.card_fun]

/-- Every choice picks exactly one of the two functions at each vertex. -/
def cubeChoice (f g : G → ℂ) (s : CubeVertex → Fin 2) : CubeVertex → G → ℂ :=
  fun i => if s i = 0 then f else g

theorem raw_add (f g : G → ℂ) (z : G × G × G × G) :
    cubeRaw (fun _ x => f x + g x) z = ∑ s : CubeVertex → Fin 2, cubeRaw (cubeChoice f g s) z := by
  classical
  let A (i : CubeVertex) (j : Fin 2) :=
    if (∑ k : Fin 3, (i k).val) % 2 = 0 then (if j = 0 then f else g) (cubeVertexMap i z)
    else star ((if j = 0 then f else g) (cubeVertexMap i z))
  have h (i : CubeVertex) :
      (if (∑ k : Fin 3, (i k).val) % 2 = 0 then f (cubeVertexMap i z) + g (cubeVertexMap i z)
        else star (f (cubeVertexMap i z) + g (cubeVertexMap i z))) = ∑ j : Fin 2, A i j := by
    simp [A, Fin.sum_univ_two, star_add]
  unfold cubeRaw
  simp_rw [h]
  rw [Fintype.prod_sum A]
  rfl

theorem cube_raw_integrable (F : CubeVertex → G → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ M) :
    Integrable (cubeRaw F) (cubeMeasure μ) := by
  apply Integrable.of_bound (raw_measurable F hf).aestronglyMeasurable (M^8)
  apply Filter.Eventually.of_forall
  intro z
  unfold cubeRaw
  rw [norm_prod]
  calc
    _ ≤ ∏ _i : CubeVertex, M := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i hi
      split_ifs <;> simpa using hb i (cubeVertexMap i z)
    _ = M^8 := by simp [Fintype.card_fun]

theorem cube_product_add (f g : G → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : Measurable f) (hg : Measurable g) (hfb : ∀ x, ‖f x‖ ≤ M) (hgb : ∀ x, ‖g x‖ ≤ M) :
    cubeProduct μ (fun _ x => f x + g x) =
      ∑ s : CubeVertex → Fin 2, cubeProduct μ (cubeChoice f g s) := by
  unfold cubeProduct
  simp_rw [raw_add]
  rw [integral_finsetSum _ (fun s _ => cube_raw_integrable μ _ M hM
    (by intro i; unfold cubeChoice; split_ifs <;> assumption)
    (by intro i x; unfold cubeChoice; split_ifs <;> first | exact hfb x | exact hgb x))]

/-- The 256 choices collect to the eighth power of the sum. -/
theorem choice_mass (a b : ℝ) :
    (∑ s : CubeVertex → Fin 2, ∏ i, if s i = 0 then a else b) = (a+b)^8 := by
  rw [← Fintype.prod_sum (fun (_i : CubeVertex) (j : Fin 2) => if j = 0 then a else b)]
  simp [Fin.sum_univ_two, Fintype.card_fun]

/-- Triangle inequality for arbitrary bounded measurable functions. -/
theorem U_triangle (f g : G → ℂ) (M : ℝ) (hM : 0 < M)
    (hf : Measurable f) (hg : Measurable g) (hfb : ∀ x, ‖f x‖ ≤ M) (hgb : ∀ x, ‖g x‖ ≤ M) :
    cubeU μ (fun x => f x + g x) ≤ cubeU μ f + cubeU μ g := by
  have h (s : CubeVertex → Fin 2) := gcs_bounded μ (cubeChoice f g s) M hM
    (by intro i; unfold cubeChoice; split_ifs <;> assumption)
    (by intro i x; unfold cubeChoice; split_ifs <;> first | exact hfb x | exact hgb x)
  have hpow : cubeU μ (fun x => f x + g x)^8 ≤ (cubeU μ f + cubeU μ g)^8 := by
    rw [U_power, cube_product_add μ f g M hM.le hf hg hfb hgb]
    calc
      _ ≤ ∑ s : CubeVertex → Fin 2, ‖cubeProduct μ (cubeChoice f g s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : CubeVertex → Fin 2, ∏ i, cubeU μ (cubeChoice f g s i) :=
        Finset.sum_le_sum (fun s _ => h s)
      _ = _ := by
        have he (s : CubeVertex → Fin 2) (i : CubeVertex) :
            cubeU μ (cubeChoice f g s i) =
              (if s i = 0 then cubeU μ f else cubeU μ g) := by
          unfold cubeChoice
          split_ifs <;> rfl
        simp_rw [he]
        exact choice_mass _ _
  by_contra! hbad
  have hstrict : (cubeU μ f + cubeU μ g)^8 < cubeU μ (fun x => f x + g x)^8 := by
    have hn := add_nonneg (U_nonneg μ f) (U_nonneg μ g)
    gcongr
  exact (not_lt_of_ge hpow) hstrict

end Seminorm
end
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
section CubeL2
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

def cubeLowAux : Fin 4 → CubeVertex := ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1]]
def cubeHighAux : Fin 4 → CubeVertex := ![![1,1,1], ![0,1,1], ![1,0,1], ![1,1,0]]
def cubeMass (f : G → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ^2 ∂μ

def cubeBudget (F : CubeVertex → G → ℂ) : ℝ≥0∞ :=
    (cubeMass μ (F ![0,0,0]) * (cubeMass μ (F ![1,0,0]) *
      (cubeMass μ (F ![0,1,0]) * cubeMass μ (F ![0,0,1])))) ^ (1/2:ℝ) *
    (cubeMass μ (F ![1,1,1]) * (cubeMass μ (F ![0,1,1]) *
      (cubeMass μ (F ![1,0,1]) * cubeMass μ (F ![1,1,0])))) ^ (1/2:ℝ)

/-- Norm of the conjugated integrand, regrouped into the two tetrahedra. -/
theorem raw_tetrahedra (F : CubeVertex → G → ℂ) (z : G × G × G × G) :
    ‖cubeRaw F z‖ₑ =
      (let y := cubeLow z
       ‖F ![0,0,0] y.1‖ₑ * (‖F ![1,0,0] y.2.1‖ₑ *
         (‖F ![0,1,0] y.2.2.1‖ₑ * ‖F ![0,0,1] y.2.2.2‖ₑ))) *
      (let y := cubeHigh z
       ‖F ![1,1,1] y.1‖ₑ * (‖F ![0,1,1] y.2.1‖ₑ *
         (‖F ![1,0,1] y.2.2.1‖ₑ * ‖F ![1,1,0] y.2.2.2‖ₑ))) := by
  rcases z with ⟨x,a,b,c⟩
  have hu : (Finset.univ : Finset CubeVertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  have hs (w : ℂ) : ‖star w‖ₑ = ‖w‖ₑ := by rw [← ofReal_norm, norm_star, ofReal_norm]
  have hs' (w : ℂ) : ‖(starRingEnd ℂ) w‖ₑ = ‖w‖ₑ := hs w
  unfold cubeRaw
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, cubeVertexMap,
    cubeLow, cubeHigh, enorm_mul, hs, hs',
    add_assoc, add_comm, add_left_comm]
  ring

theorem raw_L2 (F : CubeVertex → G → ℂ) (hf : ∀ i, Measurable (F i)) :
    (∫⁻ z, ‖cubeRaw F z‖ₑ ∂cubeMeasure μ) ≤ cubeBudget μ F := by
  let A : Fin 4 → G → ℝ≥0∞ := fun i x => ‖F (cubeLowAux i) x‖ₑ
  let B : Fin 4 → G → ℝ≥0∞ := fun i x => ‖F (cubeHighAux i) x‖ₑ
  have h := positive_cube_L2 μ A B (fun i => (hf _).enorm) (fun i => (hf _).enorm)
  simp [A, B, cubeLowAux, cubeHighAux] at h
  simp only [cubeBudget, cubeMass, one_div]
  simp_rw [raw_tetrahedra]
  exact h

/-- Finite square masses imply the mixed cube is Bochner integrable. -/
theorem raw_integrable (F : CubeVertex → G → ℂ) (hf : ∀ i, Measurable (F i))
    (hfin : ∀ i, cubeMass μ (F i) < ⊤) : Integrable (cubeRaw F) (cubeMeasure μ) := by
  refine ⟨(raw_measurable F hf).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  apply (raw_L2 μ F hf).trans_lt
  unfold cubeBudget
  have h0 := hfin ![0,0,0]
  have h1 := hfin ![1,0,0]
  have h2 := hfin ![0,1,0]
  have h3 := hfin ![0,0,1]
  have h4 := hfin ![1,1,1]
  have h5 := hfin ![0,1,1]
  have h6 := hfin ![1,0,1]
  have h7 := hfin ![1,1,0]
  finiteness

theorem product_L2 (F : CubeVertex → G → ℂ) (hf : ∀ i, Measurable (F i)) :
    ‖cubeProduct μ F‖ₑ ≤ cubeBudget μ F := by
  unfold cubeProduct
  exact (enorm_integral_le_lintegral_enorm (cubeRaw F)).trans (raw_L2 μ F hf)

end CubeL2
end
end TrilinearHilbert

/-!
Truncation by zero outside a norm ball. At each fixed cube
point the truncated product is either the original product or zero;
therefore the integrable untruncated product dominates it.
-/
namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
section CubeTruncation
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

def cubeTrunc (n : ℕ) (f : G → ℂ) (x : G) : ℂ := if ‖f x‖ ≤ (n:ℝ) then f x else 0

theorem cube_trunc_measurable (n : ℕ) (f : G → ℂ) (hf : Measurable f) :
    Measurable (cubeTrunc n f) := by
  unfold cubeTrunc
  exact hf.piecewise (measurableSet_le hf.norm measurable_const) measurable_const

theorem cube_trunc_bound (n : ℕ) (f : G → ℂ) (x : G) :
    ‖cubeTrunc n f x‖ ≤ (n:ℝ) := by
  unfold cubeTrunc
  split_ifs <;> simp_all

theorem raw_trunc (n : ℕ) (F : CubeVertex → G → ℂ) (z : G × G × G × G) :
    cubeRaw (fun i => cubeTrunc n (F i)) z =
      if ∀ i, ‖F i (cubeVertexMap i z)‖ ≤ (n:ℝ) then cubeRaw F z else 0 := by
  classical
  by_cases h : ∀ i, ‖F i (cubeVertexMap i z)‖ ≤ (n:ℝ)
  · rw [if_pos h]
    unfold cubeRaw
    apply Finset.prod_congr rfl
    intro i hi
    simp [cubeTrunc, h i]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    unfold cubeRaw
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [cubeTrunc, not_le.mpr hi]

theorem raw_trunc_dom (n : ℕ) (F : CubeVertex → G → ℂ) (z : G × G × G × G) :
    ‖cubeRaw (fun i => cubeTrunc n (F i)) z‖ ≤ ‖cubeRaw F z‖ := by
  rw [raw_trunc]
  split_ifs <;> simp

theorem raw_eventually (F : CubeVertex → G → ℂ) (z : G × G × G × G) :
    ∀ᶠ n : ℕ in atTop, cubeRaw (fun i => cubeTrunc n (F i)) z = cubeRaw F z := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i : CubeVertex, ‖F i (cubeVertexMap i z)‖ ≤ (n:ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨N, hN⟩ := exists_nat_gt ‖F i (cubeVertexMap i z)‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    exact hN.le.trans hc
  filter_upwards [h] with n hn
  rw [raw_trunc, if_pos hn]

/-- Convergence of the mixed cube integral for L2 representatives,
using the integrability of the untruncated product established above. -/
theorem product_limit (F : CubeVertex → G → ℂ) (hf : ∀ i, Measurable (F i))
    (hfin : ∀ i, cubeMass μ (F i) < ⊤) :
    Tendsto (fun n : ℕ => cubeProduct μ (fun i => cubeTrunc n (F i))) atTop
      (𝓝 (cubeProduct μ F)) := by
  unfold cubeProduct
  apply tendsto_integral_of_dominated_convergence (fun z => ‖cubeRaw F z‖)
  · intro n
    exact (raw_measurable _ (fun i => cube_trunc_measurable n _ (hf i))).aestronglyMeasurable
  · exact (raw_integrable μ F hf hfin).norm
  · intro n
    exact Filter.Eventually.of_forall (raw_trunc_dom n F)
  · apply Filter.Eventually.of_forall
    intro z
    exact tendsto_const_nhds.congr' ((raw_eventually F z).mono (fun n h => h.symm))

theorem U_limit (f : G → ℂ) (hf : Measurable f) (hfin : cubeMass μ f < ⊤) :
    Tendsto (fun n : ℕ => cubeU μ (cubeTrunc n f)) atTop (𝓝 (cubeU μ f)) := by
  have h := product_limit μ (fun _ => f) (fun _ => hf) (fun _ => hfin)
  have hc : Continuous (fun x : ℝ => x^(1/8:ℝ)) := Real.continuous_rpow_const (by norm_num)
  unfold cubeU
  exact hc.continuousAt.tendsto.comp (continuous_norm.continuousAt.tendsto.comp h)

/-- Mixed GCS extends to arbitrary measurable finite-square-mass inputs,
without assuming a limiting reflection identity or a bounded approximation theorem. -/
theorem gcs_L2 (F : CubeVertex → G → ℂ) (hf : ∀ i, Measurable (F i))
    (hfin : ∀ i, cubeMass μ (F i) < ⊤) :
    ‖cubeProduct μ F‖ ≤ ∏ i, cubeU μ (F i) := by
  have hl := (continuous_norm.continuousAt.tendsto.comp (product_limit μ F hf hfin))
  have hr : Tendsto (fun n : ℕ => ∏ i, cubeU μ (cubeTrunc n (F i))) atTop
      (𝓝 (∏ i, cubeU μ (F i))) := by
    exact tendsto_finsetProd _ (fun i _ => U_limit μ (F i) (hf i) (hfin i))
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [] with n
  exact gcs_bounded μ (fun i => cubeTrunc n (F i)) ((n:ℝ)+1) (by positivity)
    (fun i => cube_trunc_measurable n _ (hf i))
    (fun i x => (cube_trunc_bound n _ x).trans (by linarith))

/-- Exact addition expansion is integrable for finite-square-mass choices,
so no separate domination argument for a sum of truncated inputs is needed. -/
theorem product_add_L2 (f g : G → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hff : cubeMass μ f < ⊤) (hgg : cubeMass μ g < ⊤) :
    cubeProduct μ (fun _ x => f x + g x) =
      ∑ s : CubeVertex → Fin 2, cubeProduct μ (cubeChoice f g s) := by
  unfold cubeProduct
  simp_rw [raw_add]
  rw [integral_finsetSum _ (fun s _ => raw_integrable μ _
    (by intro i; unfold cubeChoice; split_ifs <;> assumption)
    (by intro i; unfold cubeChoice; split_ifs <;> assumption))]

/-- Triangle inequality for measurable finite-square-mass functions. -/
theorem U_triangle_L2 (f g : G → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hff : cubeMass μ f < ⊤) (hgg : cubeMass μ g < ⊤) :
    cubeU μ (fun x => f x + g x) ≤ cubeU μ f + cubeU μ g := by
  have h (s : CubeVertex → Fin 2) := gcs_L2 μ (cubeChoice f g s)
    (by intro i; unfold cubeChoice; split_ifs <;> assumption)
    (by intro i; unfold cubeChoice; split_ifs <;> assumption)
  have hp : cubeU μ (fun x => f x + g x)^8 ≤ (cubeU μ f + cubeU μ g)^8 := by
    rw [U_power, product_add_L2 μ f g hf hg hff hgg]
    calc
      _ ≤ ∑ s : CubeVertex → Fin 2, ‖cubeProduct μ (cubeChoice f g s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : CubeVertex → Fin 2, ∏ i, cubeU μ (cubeChoice f g s i) :=
        Finset.sum_le_sum (fun s _ => h s)
      _ = _ := by
        have he (s : CubeVertex → Fin 2) (i : CubeVertex) :
            cubeU μ (cubeChoice f g s i) =
              (if s i = 0 then cubeU μ f else cubeU μ g) := by
          unfold cubeChoice
          split_ifs <;> rfl
        simp_rw [he]
        exact choice_mass _ _
  by_contra! hb
  have hstrict : (cubeU μ f + cubeU μ g)^8 < cubeU μ (fun x => f x + g x)^8 := by
    have hn := add_nonneg (U_nonneg μ f) (U_nonneg μ g)
    gcongr
  exact (not_lt_of_ge hp) hstrict

/-- The diagonal raw product is a nonnegative real even without a unit bound. -/
theorem cube_power_bounded (f : G → ℂ) (M : ℝ) (hM : 0 < M)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ M) :
    cubeProduct μ (fun _ => f) = (((cubeU μ f)^8 : ℝ) : ℂ) := by
  let g : G → ℂ := fun x => (M:ℂ)⁻¹ * f x
  have hMc : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hg : Measurable g := by unfold g; fun_prop
  have hgb (x : G) : ‖g x‖ ≤ 1 := by
    simp only [g, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    calc
      M⁻¹ * ‖f x‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hb x) (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have he : f = fun x => (M:ℂ) * g x := by
    funext x
    simp [g, ← mul_assoc, hMc]
  have h := cube_power μ g hg hgb
  rw [← U_unit μ g hg hgb] at h
  calc
    cubeProduct μ (fun _ => f) = ((M:ℂ)^4 * (star (M:ℂ))^4) * cubeProduct μ (fun _ => g) := by
      rw [he, product_scale μ]
    _ = (((cubeU μ f)^8 : ℝ) : ℂ) := by
      have h2 : cubeU μ f = M * cubeU μ g := by
        have h3 := (congrArg (cubeU μ) he).trans (U_scale μ (M:ℂ) g)
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM] at h3
      have hst : star (M:ℂ) = (M:ℂ) := Complex.conj_ofReal M
      rw [h, h2, hst]
      push_cast
      ring

/-- Preserve the real nonnegative diagonal identity in the L2 limit. -/
theorem cube_power_L2 (f : G → ℂ) (hf : Measurable f) (hfin : cubeMass μ f < ⊤) :
    cubeProduct μ (fun _ => f) = (((cubeU μ f)^8 : ℝ) : ℂ) := by
  have hl := product_limit μ (fun _ => f) (fun _ => hf) (fun _ => hfin)
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((U_limit μ f hf hfin).pow 8)
  have he : (fun n : ℕ => cubeProduct μ (fun _ => cubeTrunc n f)) =
      (fun n : ℕ => (((cubeU μ (cubeTrunc n f))^8 : ℝ) : ℂ)) := by
    funext n
    exact cube_power_bounded μ _ ((n:ℝ)+1) (by positivity)
      (cube_trunc_measurable n f hf) (fun x => (cube_trunc_bound n f x).trans (by linarith))
  rw [he] at hl
  exact tendsto_nhds_unique hl hr

end CubeTruncation
end
end TrilinearHilbert

/-!
Almost-everywhere invariance and quantitative L2 continuity. The vertex marginal maps already preserve Haar
measure. No pointwise
measurability assumption is necessary in the final MemLp statements.
-/
namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
section CubeContinuity
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

theorem raw_ae (F H : CubeVertex → G → ℂ)
    (h : ∀ i, F i =ᵐ[μ] H i) :
    cubeRaw F =ᵐ[cubeMeasure μ] cubeRaw H := by
  have hv (i : CubeVertex) : (fun z => F i (cubeVertexMap i z)) =ᵐ[cubeMeasure μ]
      (fun z => H i (cubeVertexMap i z)) :=
    (binary_vertex μ i).quasiMeasurePreserving.ae_eq_comp (h i)
  have ha : ∀ᵐ z ∂cubeMeasure μ, ∀ i, F i (cubeVertexMap i z) = H i (cubeVertexMap i z) :=
    Filter.eventually_all.mpr hv
  filter_upwards [ha] with z hz
  unfold cubeRaw
  apply Finset.prod_congr rfl
  intro i _
  rw [hz i]

theorem product_ae (F H : CubeVertex → G → ℂ) (h : ∀ i, F i =ᵐ[μ] H i) :
    cubeProduct μ F = cubeProduct μ H :=
  integral_congr_ae (raw_ae μ F H h)

theorem U_ae (f g : G → ℂ) (h : f =ᵐ[μ] g) : cubeU μ f = cubeU μ g := by
  unfold cubeU
  rw [product_ae μ _ _ (fun _ => h)]

theorem mass_norm (f : G → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (cubeMass μ f) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf]
  norm_num [cubeMass, ENNReal.rpow_two]

theorem mass_finite (f : G → ℂ) (hf : MemLp f 2 μ) : cubeMass μ f < ⊤ := by
  have h := hf.eLpNorm_lt_top
  rw [mass_norm μ f hf.aestronglyMeasurable] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0:ℝ) < 1/2)).mp h

theorem budget_norm (F : CubeVertex → G → ℂ) (hf : ∀ i, AEStronglyMeasurable (F i) μ) :
    cubeBudget μ F = ∏ i, eLpNorm (F i) 2 μ := by
  have hu : (Finset.univ : Finset CubeVertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  have he (i : CubeVertex) := mass_norm μ (F i) (hf i)
  simp_rw [he]
  rw [hu]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton,
    cubeBudget, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)] <;> ac_rfl

/-- The original complex mixed cube bound with L2 norms, including
nonmeasurable representatives of a.e. strongly measurable functions. -/
theorem mixed_L2 (F : CubeVertex → G → ℂ) (hf : ∀ i, MemLp (F i) 2 μ) :
    ‖cubeProduct μ F‖ₑ ≤ ∏ i, eLpNorm (F i) 2 μ := by
  let H : CubeVertex → G → ℂ := fun i => (hf i).aestronglyMeasurable.mk (F i)
  have hm (i : CubeVertex) : Measurable (H i) :=
    (hf i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he (i : CubeVertex) : F i =ᵐ[μ] H i := (hf i).aestronglyMeasurable.ae_eq_mk
  rw [product_ae μ F H he]
  have hb := product_L2 μ H hm
  rw [budget_norm μ H (fun i => (hm i).aestronglyMeasurable)] at hb
  have hn (i : CubeVertex) : eLpNorm (F i) 2 μ = eLpNorm (H i) 2 μ := eLpNorm_congr_ae (he i)
  simpa only [← hn] using hb

def cubeL2 (f : G → ℂ) : ℝ := (eLpNorm f 2 μ).toReal

theorem real_mixed_L2 (F : CubeVertex → G → ℂ) (hf : ∀ i, MemLp (F i) 2 μ) :
    ‖cubeProduct μ F‖ ≤ ∏ i, cubeL2 μ (F i) := by
  have aux (s : Finset CubeVertex) : (∏ i ∈ s, eLpNorm (F i) 2 μ) ≠ ⊤ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi]; exact ENNReal.mul_ne_top (hf i).eLpNorm_lt_top.ne ih
  have h := ENNReal.toReal_mono (aux Finset.univ) (mixed_L2 μ F hf)
  have hr (s : Finset CubeVertex) : (∏ i ∈ s, eLpNorm (F i) 2 μ).toReal =
      ∏ i ∈ s, cubeL2 μ (F i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ENNReal.toReal_mul, ih]; rfl
  rw [toReal_enorm, hr] at h
  exact h

theorem U_triangle_memLp (f g : G → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cubeU μ (fun x => f x + g x) ≤ cubeU μ f + cubeU μ g := by
  let f' := hf.aestronglyMeasurable.mk f
  let g' := hg.aestronglyMeasurable.mk g
  have he : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have he' : g =ᵐ[μ] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hsum : (fun x => f x + g x) =ᵐ[μ] (fun x => f' x + g' x) := by
    filter_upwards [he, he'] with x hx hy
    rw [hx, hy]
  rw [U_ae μ _ _ hsum, U_ae μ f f' he, U_ae μ g g' he']
  exact U_triangle_L2 μ f' g' hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (mass_finite μ _ (hf.ae_eq he)) (mass_finite μ _ (hg.ae_eq he'))

theorem U_le_L2 (f : G → ℂ) (hf : MemLp f 2 μ) : cubeU μ f ≤ cubeL2 μ f := by
  have h := real_mixed_L2 μ (fun _ => f) (fun _ => hf)
  rw [← U_power] at h
  have hp : cubeU μ f ^ 8 ≤ cubeL2 μ f ^ 8 := by
    simpa [Finset.card_univ, Fintype.card_fun] using h
  by_contra! hh
  have hs : cubeL2 μ f ^ 8 < cubeU μ f ^ 8 := by
    have hn : 0 ≤ cubeL2 μ f := ENNReal.toReal_nonneg
    gcongr
  exact (not_lt_of_ge hp) hs

theorem U_sub_le (f g : G → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |cubeU μ f - cubeU μ g| ≤ cubeL2 μ (fun x => f x - g x) := by
  have hfg := U_triangle_memLp μ (fun x => f x - g x) g (hf.sub hg) hg
  have h1 : (fun x => (f x - g x) + g x) = f := by funext x; ring
  rw [h1] at hfg
  have h2 := U_triangle_memLp μ (fun x => g x - f x) f (hg.sub hf) hf
  have h3 : (fun x => (g x - f x) + f x) = g := by funext x; ring
  rw [h3] at h2
  have hneg : (fun x => g x - f x) = (fun x => (-1:ℂ) * (f x - g x)) := by funext x; ring
  rw [hneg, U_scale μ] at h2
  simp at h2
  have h : cubeU μ (fun x => f x - g x) ≤ cubeL2 μ (fun x => f x - g x) :=
    U_le_L2 μ _ (hf.sub hg)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Replace precisely the vertices in s. -/
def cubeHybrid (s : Finset CubeVertex) (F H : CubeVertex → G → ℂ) : CubeVertex → G → ℂ :=
  fun i => if i ∈ s then F i else H i

def cubeSlot (s : Finset CubeVertex) (j : CubeVertex) (F H : CubeVertex → G → ℂ) :
    CubeVertex → G → ℂ := fun i => if i = j then (fun x => F i x - H i x) else cubeHybrid s F H i

/-- Exact single-vertex replacement, including conjugate-linear vertices. -/
theorem raw_slot (s : Finset CubeVertex) (j : CubeVertex) (hj : j ∉ s)
    (F H : CubeVertex → G → ℂ) (z : G × G × G × G) :
    cubeRaw (cubeHybrid (insert j s) F H) z - cubeRaw (cubeHybrid s F H) z =
      cubeRaw (cubeSlot s j F H) z := by
  classical
  let E : CubeVertex → (G → ℂ) → ℂ := fun i f =>
    if (∑ k : Fin 3, (i k).val) % 2 = 0 then f (cubeVertexMap i z) else star (f (cubeVertexMap i z))
  change (∏ i, E i (cubeHybrid (insert j s) F H i)) -
    (∏ i, E i (cubeHybrid s F H i)) = ∏ i, E i (cubeSlot s j F H i)
  have h₁ : (∏ i ∈ Finset.univ.erase j, E i (cubeHybrid (insert j s) F H i)) =
      ∏ i ∈ Finset.univ.erase j, E i (cubeHybrid s F H i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hn := (Finset.mem_erase.mp hi).1
    simp [cubeHybrid, hn]
  have h₂ : (∏ i ∈ Finset.univ.erase j, E i (cubeSlot s j F H i)) =
      ∏ i ∈ Finset.univ.erase j, E i (cubeHybrid s F H i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [cubeSlot, (Finset.mem_erase.mp hi).1]
  rw [← Finset.prod_erase_mul _ (fun i => E i (cubeHybrid (insert j s) F H i)) (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ (fun i => E i (cubeHybrid s F H i)) (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ (fun i => E i (cubeSlot s j F H i)) (Finset.mem_univ j)]
  rw [h₁, h₂]
  simp only [cubeHybrid, Finset.mem_insert_self, if_true, hj, if_false, cubeSlot, if_pos rfl]
  unfold E
  split_ifs <;> simp [star_sub] <;> ring

theorem integrable_memLp (F : CubeVertex → G → ℂ) (hf : ∀ i, MemLp (F i) 2 μ) :
    Integrable (cubeRaw F) (cubeMeasure μ) := by
  let H : CubeVertex → G → ℂ := fun i => (hf i).aestronglyMeasurable.mk (F i)
  have hm (i : CubeVertex) : Measurable (H i) :=
    (hf i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he (i : CubeVertex) : F i =ᵐ[μ] H i := (hf i).aestronglyMeasurable.ae_eq_mk
  exact (raw_integrable μ H hm (fun i => mass_finite μ _ ((hf i).ae_eq (he i)))).congr
    (raw_ae μ F H he).symm

theorem product_slot (s : Finset CubeVertex) (j : CubeVertex) (hj : j ∉ s)
    (F H : CubeVertex → G → ℂ) (hf : ∀ i, MemLp (F i) 2 μ) (hh : ∀ i, MemLp (H i) 2 μ) :
    cubeProduct μ (cubeHybrid (insert j s) F H) - cubeProduct μ (cubeHybrid s F H) =
      cubeProduct μ (cubeSlot s j F H) := by
  unfold cubeProduct
  rw [← integral_sub (integrable_memLp μ _ (by intro i; unfold cubeHybrid; split_ifs <;> first | exact hf i | exact hh i))
    (integrable_memLp μ _ (by intro i; unfold cubeHybrid; split_ifs <;> first | exact hf i | exact hh i))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (raw_slot s j hj F H)

/-- Quantitative mixed continuity on every L2-bounded set, from eight
single-slot replacements, with no convergence hypothesis. -/
theorem mixed_difference (F H : CubeVertex → G → ℂ)
    (hf : ∀ i, MemLp (F i) 2 μ) (hh : ∀ i, MemLp (H i) 2 μ)
    (M ε : ℝ) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hFb : ∀ i, cubeL2 μ (F i) ≤ M) (hHb : ∀ i, cubeL2 μ (H i) ≤ M)
    (hd : ∀ i, cubeL2 μ (fun x => F i x - H i x) ≤ ε) :
    ‖cubeProduct μ F - cubeProduct μ H‖ ≤ 8 * ε * M^7 := by
  classical
  have step (s : Finset CubeVertex) (j : CubeVertex) (hj : j ∉ s) :
      ‖cubeProduct μ (cubeHybrid (insert j s) F H) - cubeProduct μ (cubeHybrid s F H)‖ ≤ ε * M^7 := by
    rw [product_slot μ s j hj F H hf hh]
    have hb := real_mixed_L2 μ (cubeSlot s j F H) (by
      intro i; unfold cubeSlot; split_ifs with hi
      · exact (hf i).sub (hh i)
      · unfold cubeHybrid; split_ifs <;> first | exact hf i | exact hh i)
    apply hb.trans
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have hjb : cubeL2 μ (cubeSlot s j F H j) ≤ ε := by simpa [cubeSlot] using hd j
    have hrest : (∏ i ∈ Finset.univ.erase j, cubeL2 μ (cubeSlot s j F H i)) ≤ M^7 := by
      calc
        _ ≤ ∏ _i ∈ Finset.univ.erase j, M := by
          apply Finset.prod_le_prod₀
          · intro i hi; exact ENNReal.toReal_nonneg
          · intro i hi
            have hn := (Finset.mem_erase.mp hi).1
            simp only [cubeSlot, hn, if_false, cubeHybrid]
            split_ifs <;> first | exact hFb i | exact hHb i
        _ = M^7 := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]; norm_num [Fintype.card_fun]
    calc
      _ ≤ M^7 * ε := mul_le_mul hrest hjb ENNReal.toReal_nonneg (pow_nonneg hM _)
      _ = ε * M^7 := mul_comm _ _
  have all (s : Finset CubeVertex) :
      ‖cubeProduct μ (cubeHybrid s F H) - cubeProduct μ H‖ ≤ (s.card:ℝ) * (ε * M^7) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : cubeHybrid ∅ F H = H := by funext i; simp [cubeHybrid]
      simp [h0]
    | @insert j s hj ih =>
      let A := cubeProduct μ (cubeHybrid (insert j s) F H)
      let B := cubeProduct μ (cubeHybrid s F H)
      let C := cubeProduct μ H
      change ‖A-C‖ ≤ _
      calc
        _ = ‖(A-B)+(B-C)‖ := by congr 1; ring
        _ ≤ ‖A-B‖+‖B-C‖ := norm_add_le _ _
        _ ≤ ε*M^7 + (s.card:ℝ)*(ε*M^7) := add_le_add (step s j hj) ih
        _ = _ := by rw [Finset.card_insert_of_notMem hj]; push_cast; ring
  have h1 : cubeHybrid Finset.univ F H = F := by funext i; simp [cubeHybrid]
  have hc : Fintype.card CubeVertex = 8 := by simp [CubeVertex]
  have h := all Finset.univ
  rw [h1, Finset.card_univ, hc] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

end CubeContinuity
end
end TrilinearHilbert

/-! The circle of length 16 with probability Haar measure. -/
namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance fact_sixteen_2 : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩
abbrev CubeCircle := AddCircle (16:ℝ)
abbrev cubeHaar : Measure CubeCircle := AddCircle.haarAddCircle

def cubeRepresentative (x : CubeCircle) : ℝ :=
  (AddCircle.measurableEquivIoc (16:ℝ) (-1:ℝ) x).val

def cubeExtend (f : ℝ → ℂ) (x : CubeCircle) : ℂ :=
  if cubeRepresentative x ∈ Set.Ico (0:ℝ) 1 then f (cubeRepresentative x) else 0

theorem cube_rep_coe (x : ℝ) (hx : x ∈ Set.Ioc (-1:ℝ) 15) :
    cubeRepresentative (x : CubeCircle) = x := by
  have hx' : x ∈ Set.Ioc (-1:ℝ) (-1+16) := ⟨hx.1, by linarith [hx.2]⟩
  change ((AddCircle.equivIoc (16:ℝ) (-1:ℝ)) (x : CubeCircle)).val = x
  rw [AddCircle.equivIoc_coe_eq hx']

theorem extend_measurable (f : ℝ → ℂ) (hf : Measurable f) : Measurable (cubeExtend f) := by
  have hr : Measurable cubeRepresentative :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16:ℝ) (-1:ℝ)).measurable
  unfold cubeExtend
  exact (hf.comp hr).piecewise (measurableSet_Ico.preimage hr) measurable_const

theorem cube_extend_coe (f : ℝ → ℂ) (x : ℝ) (hx : x ∈ Set.Ioc (-1:ℝ) 15) :
    cubeExtend f (x : CubeCircle) = if x ∈ Set.Ico (0:ℝ) 1 then f x else 0 := by
  rw [cubeExtend, cube_rep_coe x hx]

/-- The exact probability normalization of the interval extension's square mass. -/
theorem extend_mass (f : ℝ → ℂ) (hf : Measurable f) :
    cubeMass cubeHaar (cubeExtend f) =
      (1/16:ℝ≥0∞) * ∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2 := by
  have hv : (volume : Measure CubeCircle) = (16:ℝ≥0∞) • cubeHaar := by
    simpa [cubeHaar] using (AddCircle.volume_eq_smul_haarAddCircle (T:=(16:ℝ)))
  have hhaar : cubeHaar = (1/16:ℝ≥0∞) • (volume : Measure CubeCircle) := by
    rw [hv, smul_smul, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_smul]
  unfold cubeMass
  rw [hhaar, lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [← AddCircle.lintegral_preimage (16:ℝ) (-1:ℝ)]
  have he : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc (-1:ℝ) (-1+16))),
      ‖cubeExtend f (x : CubeCircle)‖ₑ^2 =
        (Set.Ico (0:ℝ) 1).indicator (fun x => ‖f x‖ₑ^2) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' : x ∈ Set.Ioc (-1:ℝ) 15 := ⟨hx.1, by linarith [hx.2]⟩
    rw [cube_extend_coe f x hx']
    by_cases h : x ∈ Set.Ico (0:ℝ) 1 <;> simp [h]
  rw [lintegral_congr_ae he, lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
  have hs : Set.Ico (0:ℝ) 1 ∩ Set.Ioc (-1:ℝ) (-1+16) = Set.Ico (0:ℝ) 1 := by
    apply Set.inter_eq_left.mpr
    intro x hx; constructor <;> linarith [hx.1,hx.2]
  rw [hs]

/-- Lemma 4.8's normalized interval L2 bound, with the circle normalization
visible before taking the square root. -/
theorem interval_U (f : ℝ → ℂ) (hf : Measurable f)
    (hfin : (∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2) < ⊤) :
    cubeU cubeHaar (cubeExtend f) ≤
      (((1/16:ℝ≥0∞) * ∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2) ^ (1/2:ℝ)).toReal := by
  have hm : AEStronglyMeasurable (cubeExtend f) cubeHaar := (extend_measurable f hf).aestronglyMeasurable
  have hnorm := mass_norm cubeHaar (cubeExtend f) hm
  have hmem : MemLp (cubeExtend f) 2 cubeHaar := by
    change eLpNorm (cubeExtend f) 2 cubeHaar < ⊤
    rw [hnorm, extend_mass f hf]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) hfin.ne)
  have h := U_le_L2 cubeHaar _ hmem
  simpa [cubeL2, hnorm, extend_mass f hf] using h

/-- The circle version of the L2 mixed cube bound. -/
theorem circle_mixed (F : CubeVertex → CubeCircle → ℂ)
    (hf : ∀ i, MemLp (F i) 2 cubeHaar) :
    ‖cubeProduct cubeHaar F‖ ≤ ∏ i, cubeL2 cubeHaar (F i) := by
  exact real_mixed_L2 cubeHaar F hf

end
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section
local instance fact_sixteen_3 : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

def cubeArc (r : ℝ) : Set CubeCircle := cubeRepresentative ⁻¹' Set.Icc 0 r

theorem arc_measurable (r : ℝ) : MeasurableSet (cubeArc r) :=
  measurableSet_Icc.preimage (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16:ℝ) (-1:ℝ)).measurable)

theorem arc_mass (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    cubeHaar (cubeArc r) = (1/16:ℝ≥0∞) * ENNReal.ofReal r := by
  have hv : (volume : Measure CubeCircle) = (16:ℝ≥0∞) • cubeHaar := by
    simpa [cubeHaar] using (AddCircle.volume_eq_smul_haarAddCircle (T:=(16:ℝ)))
  have hhaar : cubeHaar = (1/16:ℝ≥0∞) • (volume : Measure CubeCircle) := by
    rw [hv, smul_smul, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_smul]
  rw [hhaar, Measure.smul_apply, smul_eq_mul,
    AddCircle.add_projection_respects_measure (16:ℝ) (-1:ℝ) (arc_measurable r)]
  have he : (QuotientAddGroup.mk : ℝ → CubeCircle) ⁻¹' cubeArc r ∩ Set.Ioc (-1:ℝ) (-1+16) = Set.Icc 0 r := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      have hwin : x ∈ Set.Ioc (-1:ℝ) 15 := ⟨hx'.1, by linarith [hx'.2]⟩
      change cubeRepresentative (x : CubeCircle) ∈ Set.Icc 0 r at hx
      rwa [cube_rep_coe x hwin] at hx
    · intro hx
      have hwin : x ∈ Set.Ioc (-1:ℝ) 15 := by constructor <;> linarith [hx.1,hx.2]
      constructor
      · change cubeRepresentative (x : CubeCircle) ∈ Set.Icc 0 r
        rwa [cube_rep_coe x hwin]
      · exact ⟨hwin.1, by linarith [hwin.2]⟩
  rw [he, Real.volume_Icc, sub_zero]

def cubeGood : Set (CubeCircle × CubeCircle × CubeCircle × CubeCircle) :=
  {z | ∀ i : CubeVertex, cubeRepresentative (cubeVertexMap i z) ∈ Set.Ico (0:ℝ) 1}

theorem good_measurable : MeasurableSet cubeGood := by
  have hr : Measurable cubeRepresentative :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16:ℝ) (-1:ℝ)).measurable
  have he : cubeGood = ⋂ i : CubeVertex, (cubeRepresentative ∘ cubeVertexMap i) ⁻¹' Set.Ico (0:ℝ) 1 := by
    ext z; simp [cubeGood]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_Ico.preimage (hr.comp (binary_vertex cubeHaar i).measurable))

def cubeBox : Set (CubeCircle × CubeCircle × CubeCircle × CubeCircle) :=
  cubeArc (1/4) ×ˢ (cubeArc (1/8) ×ˢ (cubeArc (1/8) ×ˢ cubeArc (1/8)))

theorem box_subset : cubeBox ⊆ cubeGood := by
  rintro ⟨x,a,b,c⟩ hz i
  let X := cubeRepresentative x
  let A := cubeRepresentative a
  let B := cubeRepresentative b
  let C := cubeRepresentative c
  have hx : (X : CubeCircle) = x := AddCircle.coe_equivIoc
  have ha : (A : CubeCircle) = a := AddCircle.coe_equivIoc
  have hb : (B : CubeCircle) = b := AddCircle.coe_equivIoc
  have hc : (C : CubeCircle) = c := AddCircle.coe_equivIoc
  have hreal := positive_box X A B C hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 i
  have hwin : cubeVertexMap i (X,A,B,C) ∈ Set.Ioc (-1:ℝ) 15 := by
    constructor <;> linarith [hreal.1,hreal.2]
  have hcoe : ((cubeVertexMap i (X,A,B,C) : ℝ) : CubeCircle) = cubeVertexMap i (x,a,b,c) := by
    unfold cubeVertexMap
    split_ifs <;> simp [AddCircle.coe_add, hx, ha, hb, hc]
  rw [← hcoe, cube_rep_coe _ hwin]
  exact hreal

theorem box_mass : cubeMeasure cubeHaar cubeBox = (1/134217728:ℝ≥0∞) := by
  unfold cubeMeasure cubeBox
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    arc_mass (1/4) (by norm_num) (by norm_num), arc_mass (1/8) (by norm_num) (by norm_num)]
  have h16 : (1/16:ℝ≥0∞) = ENNReal.ofReal (1/16) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hbig : (1/134217728:ℝ≥0∞) = ENNReal.ofReal (1/134217728) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h16, hbig]
  simp (disch := norm_num) only [← ENNReal.ofReal_mul]
  congr 1
  norm_num

/-- Exact positive lower bound for the interval-indicator denominator of
Lemma 4.9, on the probability circle of length 16. -/
theorem indicator_positive :
    0 < (cubeProduct cubeHaar (fun _ => cubeExtend (fun _ => (1:ℂ)))).re := by
  have hraw : cubeRaw (fun _ => cubeExtend (fun _ => (1:ℂ))) =
      cubeGood.indicator (fun _ => (1:ℂ)) := by
    funext z
    by_cases hz : z ∈ cubeGood
    · rw [Set.indicator_of_mem hz]
      unfold cubeRaw
      have h (i : CubeVertex) : cubeExtend (fun _ => (1:ℂ)) (cubeVertexMap i z) = 1 := by
        simp [cubeExtend, hz i]
      simp [h]
    · rw [Set.indicator_of_notMem hz]
      change ¬ ∀ i, cubeRepresentative (cubeVertexMap i z) ∈ Set.Ico (0:ℝ) 1 at hz
      push_neg at hz
      obtain ⟨i,hi⟩ := hz
      unfold cubeRaw
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [cubeExtend, hi]
  unfold cubeProduct
  rw [hraw, integral_indicator good_measurable, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, Complex.real_smul, mul_one, Complex.ofReal_re]
  have hpos : (0:ℝ≥0∞) < cubeMeasure cubeHaar cubeGood := by
    have hm := measure_mono (μ:=cubeMeasure cubeHaar) box_subset
    rw [box_mass] at hm
    exact (by norm_num : (0:ℝ≥0∞) < 1/134217728).trans_le hm
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

end
end TrilinearHilbert

/-!
Concrete period-16 cyclic mesh, interval cell means, and
quadrature. comparison of the cube samples.
-/
namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance fact_sixteen_4 : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

/-- The exact cyclic homomorphism j ↦ j/L mod 16. -/
def cubeGrid (L : ℕ) (hL : 0 < L) : ZMod (16*L) →+ CubeCircle := by
  letI : NeZero (16*L) := ⟨by omega⟩
  refine ZMod.lift (16*L) ⟨AddMonoidHom.mk' (fun j : ℤ => ((j / (L:ℝ) : ℝ) : CubeCircle))
    (by intro a b; push_cast; simp [add_div]), ?_⟩
  have h : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : ((16:ℝ)*(L:ℝ))/(L:ℝ) = 16 := by field_simp
  simpa [he]

theorem grid_int (L : ℕ) (hL : 0 < L) (j : ℤ) :
    cubeGrid L hL (j : ZMod (16*L)) = ((j / (L:ℝ) : ℝ) : CubeCircle) := by
  simp [cubeGrid]

theorem grid_nat (L : ℕ) (hL : 0 < L) (j : ℕ) :
    cubeGrid L hL (j : ZMod (16*L)) = ((j / (L:ℝ) : ℝ) : CubeCircle) := by
  simpa using grid_int L hL (j:ℤ)

theorem grid_val (L : ℕ) (hL : 0 < L) (j : ZMod (16*L)) :
    cubeGrid L hL j = ((j.val / (L:ℝ) : ℝ) : CubeCircle) := by
  letI : NeZero (16*L) := ⟨by omega⟩
  rw [← grid_nat L hL, ZMod.natCast_zmod_val]

def cellMean (L : ℕ) (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  (L:ℝ) • ∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, f x

theorem cell_mean_bound (L j : ℕ) (hL : 0 < L) (f : ℝ → ℂ)
    (M : ℝ) (h : ∀ x ∈ Set.Ioc ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L), ‖f x‖ ≤ M) :
    ‖cellMean L f j‖ ≤ M := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hlen : (((j+1:ℕ):ℝ)/L) - (j:ℝ)/L = 1/(L:ℝ) := by push_cast; ring
  have hab : (j:ℝ)/L ≤ ((j+1:ℕ):ℝ)/L := by linarith [show 0 < 1/(L:ℝ) by positivity]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=f) (a:=(j:ℝ)/L) (b:=((j+1:ℕ):ℝ)/L) (C:=M) (by rw [Set.uIoc_of_le hab]; exact h)
  rw [hlen, abs_of_pos (by positivity : 0 < 1/(L:ℝ))] at hi
  rw [cellMean, norm_smul, Real.norm_eq_abs, abs_of_pos hL']
  calc
    _ ≤ (L:ℝ) * (M * (1/(L:ℝ))) := mul_le_mul_of_nonneg_left hi hL'.le
    _ = M := by field_simp

theorem cell_mean_sub (L j : ℕ) (hL : 0 < L) (f g : ℝ → ℂ)
    (hf : IntervalIntegrable f volume ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L))
    (hg : IntervalIntegrable g volume ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L)) :
    cellMean L f j - cellMean L g j = cellMean L (fun x => f x-g x) j := by
  unfold cellMean
  rw [intervalIntegral.integral_sub hf hg, smul_sub]

theorem cell_mean_const (L j : ℕ) (hL : 0 < L) (z : ℂ) :
    cellMean L (fun _ => z) j = z := by
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold cellMean
  rw [intervalIntegral.integral_const, smul_smul]
  have he : (L:ℝ) * ((((j+1:ℕ):ℝ)/L)-(j:ℝ)/L) = 1 := by push_cast; field_simp; ring
  rw [he, one_smul]

/-- Uniform local oscillation controls the cell-mean error. -/
theorem cell_sample_error (L j : ℕ) (hL : 0 < L) (f : ℝ → ℂ) (ε : ℝ)
    (hf : IntervalIntegrable f volume ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L))
    (h : ∀ x ∈ Set.Ioc ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L), ‖f x-f ((j:ℝ)/L)‖ ≤ ε) :
    ‖cellMean L f j-f ((j:ℝ)/L)‖ ≤ ε := by
  rw [← cell_mean_const L j hL (f ((j:ℝ)/L)),
    cell_mean_sub L j hL f _ hf intervalIntegrable_const]
  exact cell_mean_bound L j hL _ ε h

/-- Exact partition of the real interval integral into N mesh cells. -/
theorem integral_partition (L N : ℕ) (f : ℝ → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) :
    (∑ j ∈ Finset.range N, ∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, f x) =
      ∫ x in (0:ℝ)..(N:ℝ)/L, f x := by
  simpa using (intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun j : ℕ => (j:ℝ)/L) (n:=N) (fun k _ => hf _ _))

/-- Probability Haar integration is exactly the mean of the 16L real
cell averages of the periodic lift. This is an equality of integrals. -/
theorem haar_cell_mean (L : ℕ) (hL : 0 < L) (f : CubeCircle → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:CubeCircle)) volume a b) :
    (∫ x, f x ∂cubeHaar) =
      ((16*(L:ℝ))⁻¹) • ∑ j ∈ Finset.range (16*L),
        cellMean L (fun x : ℝ => f (x:CubeCircle)) j := by
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : (((16*L:ℕ):ℝ)/L) = 16 := by push_cast; field_simp
  have hp := integral_partition L (16*L) (fun x : ℝ => f (x:CubeCircle)) hf
  rw [he] at hp
  rw [cubeHaar, AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (16:ℝ) 0 f]
  simp only [zero_add, cellMean, ← Finset.smul_sum, smul_smul, hp]
  congr 1
  field_simp

/-- Circle grid quadrature at the mesh points, with no assumed
quadrature identity. The modulus bound is supplied on each real cell. -/
theorem haar_quadrature (L : ℕ) (hL : 0 < L) (f : CubeCircle → ℂ) (ε : ℝ)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:CubeCircle)) volume a b)
    (h : ∀ j < 16*L, ∀ x ∈ Set.Ioc ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L),
      ‖f (x:CubeCircle)-f (((j:ℝ)/L:ℝ):CubeCircle)‖ ≤ ε) :
    ‖(∫ x, f x ∂cubeHaar) - ((16*(L:ℝ))⁻¹) •
      ∑ j ∈ Finset.range (16*L), f (cubeGrid L hL (j:ZMod (16*L)))‖ ≤ ε := by
  have hp : (0:ℝ) < 16*(L:ℝ) := by positivity
  rw [haar_cell_mean L hL f hf, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), ← Finset.sum_sub_distrib]
  have hs : ‖∑ j ∈ Finset.range (16*L),
      (cellMean L (fun x : ℝ => f (x:CubeCircle)) j -
        f (cubeGrid L hL (j:ZMod (16*L))))‖ ≤ (16*(L:ℝ))*ε := by
    calc
      _ ≤ ∑ j ∈ Finset.range (16*L), ‖cellMean L (fun x : ℝ => f (x:CubeCircle)) j -
        f (cubeGrid L hL (j:ZMod (16*L)))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (16*L), ε := by
        apply Finset.sum_le_sum
        intro j hj
        rw [grid_nat]
        exact cell_sample_error L j hL _ ε (hf _ _) (h j (Finset.mem_range.mp hj))
      _ = _ := by simp [Finset.sum_const]
  calc
    _ ≤ (16*(L:ℝ))⁻¹ * ((16*(L:ℝ))*ε) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hp.le)
    _ = ε := by field_simp

/-- The grid embedding commutes with every cube vertex. -/
theorem grid_vertex (L : ℕ) (hL : 0 < L) (ω : CubeVertex)
    (z : ZMod (16*L) × ZMod (16*L) × ZMod (16*L) × ZMod (16*L)) :
    cubeGrid L hL (cubeVertexMap ω z) = cubeVertexMap ω
      (cubeGrid L hL z.1, cubeGrid L hL z.2.1,
        cubeGrid L hL z.2.2.1, cubeGrid L hL z.2.2.2) := by
  unfold cubeVertexMap
  split_ifs <;> simp

theorem grid_raw (L : ℕ) (hL : 0 < L) (F : CubeVertex → CubeCircle → ℂ)
    (z : ZMod (16*L) × ZMod (16*L) × ZMod (16*L) × ZMod (16*L)) :
    cubeRaw (fun i j => F i (cubeGrid L hL j)) z = cubeRaw F
      (cubeGrid L hL z.1, cubeGrid L hL z.2.1,
        cubeGrid L hL z.2.2.1, cubeGrid L hL z.2.2.2) := by
  unfold cubeRaw
  apply Finset.prod_congr rfl
  intro i hi
  simp only [grid_vertex]

/-- Cube sampling error, uniform in the four mesh coordinates. -/
theorem raw_sample_error {G : Type*} [AddCommGroup G]
    (F H : CubeVertex → G → ℂ) (z w : G × G × G × G) (ε : ℝ)
    (hf : ∀ i x, ‖F i x‖ ≤ 1) (hh : ∀ i x, ‖H i x‖ ≤ 1)
    (hd : ∀ i, ‖F i (cubeVertexMap i z)-H i (cubeVertexMap i w)‖ ≤ ε) :
    ‖cubeRaw F z-cubeRaw H w‖ ≤ 8*ε := by
  unfold cubeRaw
  apply (bounded_product_diff Finset.univ _ _ (by intro i hi; split_ifs <;> simpa using hf i _) (by intro i hi; split_ifs <;> simpa using hh i _)).trans
  calc
    _ ≤ ∑ _i : CubeVertex, ε := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs
      · exact hd i
      · rw [← star_sub, norm_star]
        exact hd i
    _ = 8*ε := by norm_num [Finset.sum_const, Fintype.card_fun, CubeVertex]

/-- Any four lifted sample displacements at most 1/L give a vertex
error at most 4/L; this is the geometric source of the modulus scale. -/
theorem vertex_displacement (ω : CubeVertex)
    (z w : ℝ × ℝ × ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h0 : |z.1-w.1| ≤ r) (h1 : |z.2.1-w.2.1| ≤ r)
    (h2 : |z.2.2.1-w.2.2.1| ≤ r) (h3 : |z.2.2.2-w.2.2.2| ≤ r) :
    |cubeVertexMap ω z-cubeVertexMap ω w| ≤ 4*r := by
  unfold cubeVertexMap
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

end
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section

/-- Exact finite vertex permutation: retain all increments and replace
only the base point by the selected vertex. -/
def vertexEquiv {G : Type*} [AddCommGroup G] (ω : CubeVertex) :
    (G × G × G × G) ≃ (G × G × G × G) where
  toFun z := (cubeVertexMap ω z,z.2)
  invFun z := (z.1 - cubeVertexMap ω (0,z.2),z.2)
  left_inv z := by
    rcases z with ⟨x,a,b,c⟩
    simp only [cubeVertexMap, Prod.mk.injEq]
    (try constructor) <;> first | trivial | (split_ifs <;> abel)
  right_inv z := by
    rcases z with ⟨x,a,b,c⟩
    simp only [cubeVertexMap, Prod.mk.injEq]
    (try constructor) <;> first | trivial | (split_ifs <;> abel)

theorem vertex_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (ω : CubeVertex) (p : G → ℝ) :
    (∑ z : G × G × G × G, p (cubeVertexMap ω z)) = (Fintype.card G:ℝ)^3 * ∑ x, p x := by
  have h := Equiv.sum_comp (vertexEquiv (G:=G) ω) (fun z : G × G × G × G => p z.1)
  change (∑ z : G × G × G × G, p (cubeVertexMap ω z)) = _ at h
  rw [h]
  change (∑ z : G × G × G × G, p z.1) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  push_cast
  ring

/-- The cyclic perturbation bound holds for every finite additive group. The raw cube sum is unnormalized here so
no divisions obscure the count. -/
theorem finite_cube_diff {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖(∑ z : G × G × G × G, cubeRaw (fun _ => f) z) -
      (∑ z : G × G × G × G, cubeRaw (fun _ => g) z)‖ ≤
      8*(Fintype.card G:ℝ)^3 * ∑ x, ‖f x-g x‖ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z : G × G × G × G, ‖cubeRaw (fun _ => f) z - cubeRaw (fun _ => g) z‖ := norm_sum_le _ _
    _ ≤ ∑ z : G × G × G × G, ∑ ω : CubeVertex, ‖f (cubeVertexMap ω z)-g (cubeVertexMap ω z)‖ := by
      apply Finset.sum_le_sum
      intro z hz
      unfold cubeRaw
      apply (bounded_product_diff Finset.univ _ _ (by intro i hi; split_ifs <;> simpa using hf _) (by intro i hi; split_ifs <;> simpa using hg _)).trans
      apply Finset.sum_le_sum
      intro i hi
      split_ifs
      · exact le_rfl
      · rw [← star_sub, norm_star]
    _ = _ := by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl
        (fun ω _ => vertex_sum ω (fun y => ‖f y-g y‖))).trans ?_
      norm_num [Finset.sum_const, Fintype.card_fun, CubeVertex]
      ring

/-- The L1 error of the cell averages is bounded by the real
interval L1 error. The left hand side is normalized by L. -/
theorem cell_L1_contract (L : ℕ) (hL : 0 < L) (f g : ℝ → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hd : ∀ a b : ℝ, IntervalIntegrable (fun x => ‖f x-g x‖) volume a b) :
    (∑ j ∈ Finset.range L, ‖cellMean L f j-cellMean L g j‖) / (L:ℝ) ≤
      ∫ x in (0:ℝ)..1, ‖f x-g x‖ := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  apply (div_le_iff₀ hp).mpr
  have hpart := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun j : ℕ => (j:ℝ)/L) (n:=L) (fun k _ => hd _ _)
  have he : ((L:ℝ)/L) = 1 := div_self hp.ne'
  simp only [Nat.cast_zero, zero_div, he] at hpart
  calc
    _ ≤ ∑ j ∈ Finset.range L, (L:ℝ) * ∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, ‖f x-g x‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [cell_mean_sub L j hL f g (hf _ _) (hg _ _), cellMean,
        norm_smul, Real.norm_eq_abs, abs_of_pos hp]
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply intervalIntegral.norm_integral_le_integral_norm
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hp.le
    _ = _ := by rw [← Finset.mul_sum, hpart]; ring

/-- Lower bound on the normalized discrete eighth power, eventually,
from convergence and a positive continuous cube lower bound. -/
theorem cube_ratio_eventual {ι : Type*} (l : Filter ι) (N D : ι → ℝ)
    (a b δ : ℝ) (hδ : 0 < δ) (ha : δ^8 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hN : Tendsto N l (𝓝 a)) (hD : Tendsto D l (𝓝 b)) :
    ∀ᶠ n in l, δ^8/2 ≤ N n / D n := by
  have hr := normalized_limit l N D a b hN hD hb
  have ha0 : 0 ≤ a := (pow_nonneg hδ.le _).trans ha
  have hratio : δ^8 ≤ a/b := by
    apply (le_div_iff₀ hb).mpr
    calc
      δ^8*b ≤ δ^8*1 := mul_le_mul_of_nonneg_left hb1 (pow_nonneg hδ.le _)
      _ ≤ a := by simpa using ha
  have hstrict : δ^8/2 < a/b := by nlinarith [show 0 < δ^8 by positivity]
  filter_upwards [(tendsto_order.mp hr).1 _ hstrict] with n hn
  exact hn.le

end
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

/-- Replacement of one probability measure under a uniform section error. This is the tensorization step: no
number-of-grid-points loss is incurred. -/
theorem replace_inner {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν ρ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (F : X × Y → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) (ε : ℝ)
    (h : ∀ x, ‖(∫ y, F (x,y) ∂ν) - ∫ y, F (x,y) ∂ρ‖ ≤ ε) :
    ‖(∫ z, F z ∂(μ.prod ν))-(∫ z, F z ∂(μ.prod ρ))‖ ≤ ε := by
  let U := fun x => ∫ y, F (x,y) ∂ν
  let V := fun x => ∫ y, F (x,y) ∂ρ
  have hU : Measurable U := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hV : Measurable V := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hiU : Integrable U μ := bounded_integrable μ U hU
    (section_bound ν (fun x y => F (x,y)) (fun x y => hB (x,y)))
  have hiV : Integrable V μ := bounded_integrable μ V hV
    (section_bound ρ (fun x y => F (x,y)) (fun x y => hB (x,y)))
  rw [cube_fubini μ ν F hF hB, cube_fubini μ ρ F hF hB]
  change ‖(∫ x, U x ∂μ)-(∫ x, V x ∂μ)‖ ≤ ε
  rw [← integral_sub hiU hiV]
  have h' : ∀ x, ‖U x - V x‖ ≤ ε := h
  exact (norm_integral_le_of_norm_le_const (μ:=μ)
    (Filter.Eventually.of_forall h')).trans (by simp)

/-- Four uniform coordinate replacement bounds sum without a mesh-size
factor. This statement is deliberately separated from construction of the
atomic grid measure, which is a remaining analytic integration step. -/
theorem four_replacements (a b c d e : ℂ) (ε : ℝ)
    (h1 : ‖a-b‖ ≤ ε) (h2 : ‖b-c‖ ≤ ε) (h3 : ‖c-d‖ ≤ ε) (h4 : ‖d-e‖ ≤ ε) :
    ‖a-e‖ ≤ 4*ε := by
  have ht1 := norm_add_le (a-b) (b-c)
  have ht2 := norm_add_le ((a-b)+(b-c)) (c-d)
  have ht3 := norm_add_le (((a-b)+(b-c))+(c-d)) (d-e)
  rw [show a-e = (((a-b)+(b-c))+(c-d))+(d-e) by ring]
  linarith

end
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance fact_sixteen_5 : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

/-- Uniform empirical probability on the period-16 mesh. -/
def gridMeasure (L : ℕ) (hL : 0 < L) : Measure CubeCircle :=
  ((16*(L:ℝ≥0∞))⁻¹) • ∑ j ∈ Finset.range (16*L),
    Measure.dirac (cubeGrid L hL (j:ZMod (16*L)))

theorem grid_probability (L : ℕ) (hL : 0 < L) :
    IsProbabilityMeasure (gridMeasure L hL) := by
  have h0 : (16*(L:ℝ≥0∞)) ≠ 0 := by positivity
  have ht : (16*(L:ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top L)
  constructor
  simp [gridMeasure, Measure.smul_apply, Measure.finsetSum_apply,
    Finset.sum_const, nsmul_eq_mul, ENNReal.inv_mul_cancel h0 ht]

/-- Bochner integral against the atomic mesh is exactly the finite average. -/
theorem grid_integral (L : ℕ) (hL : 0 < L) (f : CubeCircle → ℂ)
    (hf : Measurable f) :
    (∫ x, f x ∂gridMeasure L hL) = ((16*(L:ℝ))⁻¹) •
      ∑ j ∈ Finset.range (16*L), f (cubeGrid L hL (j:ZMod (16*L))) := by
  unfold gridMeasure
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_mul, ENNReal.toReal_inv]
  · intro j hj
    exact integrable_dirac' hf.stronglyMeasurable (by simp)

theorem grid_quadrature (L : ℕ) (hL : 0 < L) (f : CubeCircle → ℂ) (ε : ℝ)
    (hm : Measurable f)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:CubeCircle)) volume a b)
    (h : ∀ j < 16*L, ∀ x ∈ Set.Ioc ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L),
      ‖f (x:CubeCircle)-f (((j:ℝ)/L:ℝ):CubeCircle)‖ ≤ ε) :
    ‖(∫ x, f x ∂cubeHaar) - ∫ x, f x ∂gridMeasure L hL‖ ≤ ε := by
  rw [grid_integral L hL f hm]
  exact haar_quadrature L hL f ε hf h

/-- Replace the outer measure using Fubini, without a mesh-size loss. -/
theorem replace_outer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (F : X × Y → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) (ε : ℝ)
    (h : ∀ y, ‖(∫ x, F (x,y) ∂μ) - ∫ x, F (x,y) ∂ν‖ ≤ ε) :
    ‖(∫ z, F z ∂(μ.prod ρ))-(∫ z, F z ∂(ν.prod ρ))‖ ≤ ε := by
  let G : Y × X → ℂ := fun z => F (z.2,z.1)
  have hG : Measurable G := hF.comp (by fun_prop)
  have hGB : ∀ z, ‖G z‖ ≤ 1 := fun z => hB (z.2,z.1)
  have hh := replace_inner ρ μ ν G hG hGB ε h
  rw [cube_fubini ρ μ G hG hGB, cube_fubini ρ ν G hG hGB] at hh
  rw [cube_fubini μ ρ F hF hB, cube_fubini ν ρ F hF hB,
    cube_swap_integral μ ρ F hF hB, cube_swap_integral ν ρ F hF hB]
  exact hh

/-- Two independent coordinate errors add. Allows different bounds. -/
theorem product_quadrature {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (ρ σ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (F : X × Y → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) (a b : ℝ)
    (hx : ∀ y, ‖(∫ x, F (x,y) ∂μ) - ∫ x, F (x,y) ∂ν‖ ≤ a)
    (hy : ∀ x, ‖(∫ y, F (x,y) ∂ρ) - ∫ y, F (x,y) ∂σ‖ ≤ b) :
    ‖(∫ z, F z ∂(μ.prod ρ))-(∫ z, F z ∂(ν.prod σ))‖ ≤ a+b := by
  have h1 := replace_outer μ ν ρ F hF hB a hx
  have h2 := replace_inner ν ρ σ F hF hB b hy
  let A := ∫ z, F z ∂(μ.prod ρ)
  let B := ∫ z, F z ∂(ν.prod ρ)
  let C := ∫ z, F z ∂(ν.prod σ)
  change ‖A-C‖ ≤ a+b
  rw [show A-C = (A-B)+(B-C) by ring]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Four-dimensional quadrature follows from uniform one-dimensional
section errors; no four-dimensional approximation assumption is made. -/
theorem four_quadrature {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : X × X × X × X → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) (ε : ℝ)
    (h0 : ∀ a b c, ‖(∫ x, F (x,a,b,c) ∂μ) - ∫ x, F (x,a,b,c) ∂ν‖ ≤ ε)
    (h1 : ∀ x b c, ‖(∫ a, F (x,a,b,c) ∂μ) - ∫ a, F (x,a,b,c) ∂ν‖ ≤ ε)
    (h2 : ∀ x a c, ‖(∫ b, F (x,a,b,c) ∂μ) - ∫ b, F (x,a,b,c) ∂ν‖ ≤ ε)
    (h3 : ∀ x a b, ‖(∫ c, F (x,a,b,c) ∂μ) - ∫ c, F (x,a,b,c) ∂ν‖ ≤ ε) :
    ‖(∫ z, F z ∂(μ.prod (μ.prod (μ.prod μ)))) -
      ∫ z, F z ∂(ν.prod (ν.prod (ν.prod ν)))‖ ≤ 4*ε := by
  have htail : ∀ x a, ‖(∫ z : X × X, F (x,a,z.1,z.2) ∂(μ.prod μ)) -
      ∫ z : X × X, F (x,a,z.1,z.2) ∂(ν.prod ν)‖ ≤ ε+ε := by
    intro x a
    exact product_quadrature μ ν μ ν (fun z => F (x,a,z.1,z.2))
      (hF.comp (by fun_prop)) (fun z => hB (x,a,z.1,z.2)) ε ε (h2 x a) (h3 x a)
  have hthree : ∀ x, ‖(∫ z : X × X × X, F (x,z) ∂(μ.prod (μ.prod μ))) -
      ∫ z : X × X × X, F (x,z) ∂(ν.prod (ν.prod ν))‖ ≤ ε+(ε+ε) := by
    intro x
    exact product_quadrature μ ν (μ.prod μ) (ν.prod ν) (fun z => F (x,z))
      (hF.comp (by fun_prop)) (fun z => hB (x,z)) ε (ε+ε)
      (fun z => h1 x z.1 z.2) (htail x)
  have hh := product_quadrature μ ν (μ.prod (μ.prod μ)) (ν.prod (ν.prod ν))
    F hF hB ε (ε+(ε+ε)) (fun z => h0 z.1 z.2.1 z.2.2) hthree
  convert hh using 1 <;> ring

end
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance fact_sixteen_6 : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

/-- A section of the four-dimensional torus kernel. -/
def cubeSection (F : CubeCircle × CubeCircle × CubeCircle × CubeCircle → ℂ)
    (i : Fin 4) (z : CubeCircle × CubeCircle × CubeCircle × CubeCircle)
    (u : CubeCircle) : ℂ :=
  if i = 0 then F (u,z.2)
  else if i = 1 then F (z.1,u,z.2.2)
  else if i = 2 then F (z.1,z.2.1,u,z.2.2.2)
  else F (z.1,z.2.1,z.2.2.1,u)

theorem section_measurable
    (F : CubeCircle × CubeCircle × CubeCircle × CubeCircle → ℂ)
    (hF : Measurable F) (i : Fin 4) (z : CubeCircle × CubeCircle × CubeCircle × CubeCircle) :
    Measurable (cubeSection F i z) := by
  unfold cubeSection
  split_ifs <;> exact hF.comp (by fun_prop)

/-- Quantitative product quadrature on the circle. -/
theorem circle_quadrature (L : ℕ) (hL : 0 < L)
    (F : CubeCircle × CubeCircle × CubeCircle × CubeCircle → ℂ)
    (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) (ε : ℝ)
    (hi : ∀ i z (a b : ℝ), IntervalIntegrable
      (fun x : ℝ => cubeSection F i z (x:CubeCircle)) volume a b)
    (hm : ∀ i z j, j < 16*L → ∀ x ∈ Set.Ioc ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L),
      ‖cubeSection F i z (x:CubeCircle) -
        cubeSection F i z (((j:ℝ)/L:ℝ):CubeCircle)‖ ≤ ε) :
    ‖(∫ z, F z ∂cubeMeasure cubeHaar) -
      ∫ z, F z ∂cubeMeasure (gridMeasure L hL)‖ ≤ 4*ε := by
  letI : IsProbabilityMeasure (gridMeasure L hL) := grid_probability L hL
  have hs : ∀ i z, ‖(∫ x, cubeSection F i z x ∂cubeHaar) -
      ∫ x, cubeSection F i z x ∂gridMeasure L hL‖ ≤ ε := by
    intro i z
    exact grid_quadrature L hL _ ε (section_measurable F hF i z)
      (hi i z) (hm i z)
  unfold cubeMeasure
  apply four_quadrature cubeHaar (gridMeasure L hL) F hF hB ε
  · intro a b c
    simpa [cubeSection] using hs 0 (0,a,b,c)
  · intro x b c
    simpa [cubeSection] using hs 1 (x,0,b,c)
  · intro x a c
    simpa [cubeSection] using hs 2 (x,a,0,c)
  · intro x a b
    simpa [cubeSection] using hs 3 (x,a,b,0)

/-- A vanishing section modulus yields convergence of empirical product
integrals. -/
theorem circle_limit
    (F : CubeCircle × CubeCircle × CubeCircle × CubeCircle → ℂ)
    (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1)
    (hi : ∀ i z (a b : ℝ), IntervalIntegrable
      (fun x : ℝ => cubeSection F i z (x:CubeCircle)) volume a b)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i z j, j < 16*(n+1) →
      ∀ x ∈ Set.Ioc ((j:ℝ)/((n+1:ℕ):ℝ)) (((j+1:ℕ):ℝ)/((n+1:ℕ):ℝ)),
      ‖cubeSection F i z (x:CubeCircle) -
        cubeSection F i z (((j:ℝ)/((n+1:ℕ):ℝ):ℝ):CubeCircle)‖ ≤ ε) :
    Tendsto (fun n : ℕ => ∫ z, F z ∂cubeMeasure (gridMeasure (n+1) (by omega)))
      atTop (𝓝 (∫ z, F z ∂cubeMeasure cubeHaar)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hm (ε/8) (by positivity)] with n hn
  rw [dist_eq_norm, norm_sub_rev]
  exact (circle_quadrature (n+1) (by omega) F hF hB (ε/8) hi hn).trans_lt (by linarith)

end
end TrilinearHilbert

/-!
# Mesh limit

Connect the product-grid quadrature to the discrete
U³ definition, and derive the continuous-input modulus on a compact set.

## Main declarations

* Definitions: `MeshLimitFour`, `meshLimitIncrements`, `meshLimitCells`.
* Results: `sample_limit`, `cells_bound`, `cell_sample_eventual`, `normalized_uniform`, `continuous_cell_limit`, `full_cell_contract`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance fact_sixteen_7 : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

abbrev MeshLimitFour (X : Type*) := X × X × X × X

/-- The three increments in the paper are precisely the three tuple coordinates. -/
def meshLimitIncrements (G : Type*) : (G × G × G) ≃ (Fin 3 → G) where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun h := (h 0,h 1,h 2)
  left_inv p := by rcases p with ⟨a,b,c⟩; rfl
  right_inv h := by funext i; fin_cases i <;> rfl

theorem vertex_formula (L : ℕ) (ω : CubeVertex)
    (z : MeshLimitFour (ZMod (16*L))) :
    cubeVertexMap ω z = z.1 + ∑ i : Fin 3, ((ω i).val : ZMod (16*L)) *
      (meshLimitIncrements _ z.2) i := by
  have hb (i : Fin 3) (x : ZMod (16*L)) :
      (if ω i = 0 then 0 else x) = ((ω i).val : ZMod (16*L))*x := by
    generalize ω i = j
    fin_cases j <;> simp
  simp only [cubeVertexMap, Fin.sum_univ_three, meshLimitIncrements, hb]
  simp [add_comm, add_left_comm, add_assoc]

/-- Reindex a sum over the cyclic group by the natural representatives. -/
theorem range_sum {A : Type*} [AddCommMonoid A] (L : ℕ) [NeZero (16*L)] (f : ZMod (16*L) → A) :
    (∑ j ∈ Finset.range (16*L), f (j:ZMod (16*L))) = ∑ j, f j := by
  classical
  refine Finset.sum_bij (fun j _ => (j:ZMod (16*L))) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_univ _
  · intro j hj k hk h
    have hj' := ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
    have hk' := ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    exact hj'.symm.trans ((congrArg ZMod.val h).trans hk')
  · intro j hj
    exact ⟨j.val, Finset.mem_range.mpr (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩
  · intro j hj; rfl

/-- Four-fold tuple sum is exactly the manuscript's raw cyclic cube. -/
theorem raw_reindex (L : ℕ) [NeZero (16*L)] (f : ZMod (16*L) → ℂ) :
    rawCube L f =
      (∑ z : MeshLimitFour (ZMod (16*L)), cubeRaw (fun _ => f) z) /
        ((16*L:ℕ):ℂ)^4 := by
  classical
  unfold rawCube
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  let q : (Fin 3 → ZMod (16*L)) → ℂ := fun h =>
    ∏ ω : CubeVertex,
      let z := f (x+∑ i : Fin 3, ((ω i).val : ZMod (16*L))*h i)
      if (∑ i : Fin 3, (ω i).val)%2=0 then z else star z
  calc
    _ = ∑ p : ZMod (16*L) × ZMod (16*L) × ZMod (16*L), q (meshLimitIncrements _ p) :=
      (Equiv.sum_comp (meshLimitIncrements (ZMod (16*L))) q).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [q, cubeRaw, vertex_formula]

theorem normalized_diff (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f g : ZMod (16*L) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖rawCube L f-rawCube L g‖ ≤
      8 * ((∑ x, ‖f x-g x‖) / (16*(L:ℝ))) := by
  have hp : 0 < (16:ℝ)*(L:ℝ) := by positivity
  have hh := finite_cube_diff f g hf hg
  rw [raw_reindex, raw_reindex, ← sub_div, norm_div, norm_pow]
  rw [Complex.norm_natCast]
  rw [ZMod.card] at hh
  push_cast at hh ⊢
  apply (div_le_iff₀ (pow_pos hp 4)).mpr
  calc
    _ ≤ 8*(16*(L:ℝ))^3 * ∑ x, ‖f x-g x‖ := hh
    _ = _ := by first | (field_simp; done) | (field_simp; ring)

/-- One product-coordinate integration against the atomic grid, with its
normalization and arbitrary probability measure on the other factor. -/
theorem grid_outer {Y : Type*} [MeasurableSpace Y]
    (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (F : CubeCircle × Y → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) :
    (∫ z, F z ∂((gridMeasure L hL).prod ρ)) =
      (((16*L:ℕ):ℂ)⁻¹) * ∑ j : ZMod (16*L), ∫ y, F (cubeGrid L hL j,y) ∂ρ := by
  letI : IsProbabilityMeasure (gridMeasure L hL) := grid_probability L hL
  rw [cube_fubini _ ρ F hF hB, grid_integral L hL _
    hF.stronglyMeasurable.integral_prod_right'.measurable,
    range_sum L (fun j => ∫ y, F (cubeGrid L hL j,y) ∂ρ)]
  simp [Complex.real_smul, Nat.cast_mul]

/-- The corresponding one-coordinate atomic integral. -/
theorem grid_single (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (F : CubeCircle → ℂ) (hF : Measurable F) :
    (∫ z, F z ∂gridMeasure L hL) =
      (((16*L:ℕ):ℂ)⁻¹) * ∑ j : ZMod (16*L), F (cubeGrid L hL j) := by
  rw [grid_integral L hL F hF, range_sum L (fun j => F (cubeGrid L hL j))]
  simp [Complex.real_smul, Nat.cast_mul]

/-- Tensor integration is exactly the normalized four-fold cyclic sum. -/
theorem grid_four (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (F : MeshLimitFour CubeCircle → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) :
    (∫ z, F z ∂cubeMeasure (gridMeasure L hL)) =
      (∑ z : MeshLimitFour (ZMod (16*L)), F (cubeGrid L hL z.1,
        cubeGrid L hL z.2.1, cubeGrid L hL z.2.2.1, cubeGrid L hL z.2.2.2)) /
        ((16*L:ℕ):ℂ)^4 := by
  let ν := gridMeasure L hL
  letI : IsProbabilityMeasure ν := grid_probability L hL
  let e := cubeGrid L hL
  let k : ℂ := (((16*L:ℕ):ℂ)⁻¹)
  have h3 (a b c : CubeCircle) : (∫ d, F (a,b,c,d) ∂ν) = k * ∑ j, F (a,b,c,e j) :=
    grid_single L hL _ (hF.comp (by fun_prop))
  have h2 (a b : CubeCircle) : (∫ z : CubeCircle × CubeCircle, F (a,b,z.1,z.2) ∂(ν.prod ν)) =
      k * ∑ j, k * ∑ l, F (a,b,e j,e l) :=
    (grid_outer L hL ν (fun z : CubeCircle × CubeCircle => F (a,b,z.1,z.2))
      (hF.comp (by fun_prop : Measurable (fun z : CubeCircle × CubeCircle => (a,b,z.1,z.2))))
      (fun z => hB (a,b,z.1,z.2))).trans
      (congrArg (fun s => k * s) (Finset.sum_congr rfl (fun j _ => h3 a b (e j))))
  have h1 (a : CubeCircle) : (∫ z : CubeCircle × CubeCircle × CubeCircle, F (a,z) ∂(ν.prod (ν.prod ν))) =
      k * ∑ i, k * ∑ j, k * ∑ l, F (a,e i,e j,e l) :=
    (grid_outer L hL (ν.prod ν)
      (fun z : CubeCircle × CubeCircle × CubeCircle => F (a,z))
      (hF.comp (measurable_const.prodMk measurable_id)) (fun z => hB (a,z))).trans
      (congrArg (fun s => k * s) (Finset.sum_congr rfl (fun i _ => h2 a (e i))))
  change (∫ z, F z ∂(ν.prod (ν.prod (ν.prod ν)))) = _
  rw [grid_outer L hL (ν.prod (ν.prod ν)) F hF hB]
  simp_rw [h1, Fintype.sum_prod_type, ← Finset.mul_sum]
  simp only [k, e, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- Connect the empirical measure to the paper's `rawCube`. -/
theorem empirical_raw (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f : CubeCircle → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ z, cubeRaw (fun _ => f) z ∂cubeMeasure (gridMeasure L hL)) =
      rawCube L (fun j => f (cubeGrid L hL j)) := by
  rw [grid_four L hL _ (raw_measurable _ (fun _ => hf))
    (raw_bound _ (fun _ => hb)), raw_reindex]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  exact (grid_raw L hL (fun _ => f) z).symm

/-- Continuous cube integrand, with each of its eight factors continuous. -/
theorem raw_continuous (f : CubeCircle → ℂ) (hf : Continuous f) :
    Continuous (cubeRaw (fun _ => f)) := by
  have hv (ω : CubeVertex) : Continuous (cubeVertexMap (G:=CubeCircle) ω) := by
    unfold cubeVertexMap
    split_ifs <;> fun_prop
  have he : cubeRaw (fun _ => f) = fun z : MeshLimitFour CubeCircle =>
      cubeHalf (fun _ => f) 0 (z.2.1,z.2.2.1) z.1 *
        star (cubeHalf (fun _ => f) 1 (z.2.1,z.2.2.1) (z.1+z.2.2.2)) := by
    funext z
    rcases z with ⟨x,a,b,c⟩
    exact mixed_face (fun _ => f) x a b c
  rw [he]
  unfold cubeHalf
  fun_prop

theorem section_continuous (F : MeshLimitFour CubeCircle → ℂ)
    (hF : Continuous F) (i : Fin 4) :
    Continuous (fun p : ℝ × MeshLimitFour CubeCircle =>
      cubeSection F i p.2 (p.1:CubeCircle)) := by
  unfold cubeSection
  split_ifs <;> fun_prop

/-- Uniform modulus over every fixed choice of the other three coordinates. -/
theorem section_modulus (F : MeshLimitFour CubeCircle → ℂ)
    (hF : Continuous F) (i : Fin 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y : ℝ) (z : MeshLimitFour CubeCircle),
      x ∈ Set.Icc (0:ℝ) 16 → y ∈ Set.Icc (0:ℝ) 16 → |x-y| < δ →
      ‖cubeSection F i z (x:CubeCircle)-cubeSection F i z (y:CubeCircle)‖ < ε := by
  let K : Set (ℝ × MeshLimitFour CubeCircle) := Set.Icc 0 16 ×ˢ Set.univ
  let H := fun p : ℝ × MeshLimitFour CubeCircle => cubeSection F i p.2 (p.1:CubeCircle)
  have hc : Continuous H := section_continuous F hF i
  have hk : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hu := hk.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro x y z hx hy hxy
  have hd : dist (x,z) (y,z) < δ := by
    simp [Prod.dist_eq, Real.dist_eq, abs_nonneg, hxy]
  have hh := h (x,z) (show (x,z) ∈ K from ⟨hx,Set.mem_univ _⟩)
    (y,z) (show (y,z) ∈ K from ⟨hy,Set.mem_univ _⟩) hd
  simpa [H, dist_eq_norm] using hh

/-- Uniform mesh oscillation follows from compactness. -/
theorem eventual_mesh (F : MeshLimitFour CubeCircle → ℂ)
    (hF : Continuous F) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin 4) (z : MeshLimitFour CubeCircle) (j : ℕ),
      j < 16*(n+1) → ∀ x ∈ Set.Ioc ((j:ℝ)/((n+1:ℕ):ℝ)) (((j+1:ℕ):ℝ)/((n+1:ℕ):ℝ)),
      ‖cubeSection F i z (x:CubeCircle)-
        cubeSection F i z (((j:ℝ)/((n+1:ℕ):ℝ):ℝ):CubeCircle)‖ ≤ ε := by
  apply Filter.eventually_all.mpr
  intro i
  obtain ⟨δ,hδ,hm⟩ := section_modulus F hF i ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z j hj x hx
  have hp : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hsmall : 1/((n+1:ℕ):ℝ) < δ := by
    apply (div_lt_iff₀ hp).mpr
    have hh := (div_lt_iff₀ hδ).mp hN
    have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hh' : (N:ℝ)*δ ≤ (n:ℝ)*δ := mul_le_mul_of_nonneg_right hn' hδ.le
    push_cast
    nlinarith
  have hleft : 0 ≤ (j:ℝ)/((n+1:ℕ):ℝ) := by positivity
  have hright : ((j+1:ℕ):ℝ)/((n+1:ℕ):ℝ) ≤ 16 := by
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast (show j+1 ≤ 16*(n+1) by omega)
  have hgap : |x-(j:ℝ)/((n+1:ℕ):ℝ)| ≤ 1/((n+1:ℕ):ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
    have hh : (((j+1:ℕ):ℝ)/((n+1:ℕ):ℝ)) = (j:ℝ)/((n+1:ℕ):ℝ)+1/((n+1:ℕ):ℝ) := by
      push_cast; ring
    linarith [hx.2]
  exact (hm x _ z ⟨hleft.trans hx.1.le,hx.2.trans hright⟩
    ⟨hleft,hx.1.le.trans (hx.2.trans hright)⟩ (hgap.trans_lt hsmall)).le

/-- The continuous quadrature theorem no longer assumes a mesh modulus. -/
theorem continuous_grid_limit (F : MeshLimitFour CubeCircle → ℂ)
    (hF : Continuous F) (hB : ∀ z, ‖F z‖ ≤ 1) :
    Tendsto (fun n : ℕ => ∫ z, F z ∂cubeMeasure (gridMeasure (n+1) (by omega)))
      atTop (𝓝 (∫ z, F z ∂cubeMeasure cubeHaar)) := by
  haveI : SecondCountableTopology CubeCircle :=
    inferInstanceAs (SecondCountableTopology (ℝ ⧸ AddSubgroup.zmultiples (16:ℝ)))
  apply circle_limit F hF.measurable hB
  · intro i z a b
    have hc : Continuous (fun x : ℝ => cubeSection F i z (x:CubeCircle)) :=
      (section_continuous F hF i).comp (continuous_id.prodMk continuous_const :
        Continuous (fun x : ℝ => (x, z)))
    exact hc.intervalIntegrable a b
  · exact eventual_mesh F hF

/-- Endpoint-sampled cyclic cube converges to the Haar cube for every
continuous unit-bounded circle function. -/
theorem sample_limit (f : CubeCircle → ℂ) (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @rawCube (n+1) ⟨by omega⟩
      (fun j => f (cubeGrid (n+1) (by omega) j))) atTop
      (𝓝 (cubeProduct cubeHaar (fun _ => f))) := by
  have h := continuous_grid_limit (cubeRaw (fun _ => f))
    (raw_continuous f hf) (raw_bound _ (fun _ => hb))
  unfold cubeProduct
  convert h using 1
  funext n
  exact (empirical_raw (n+1) (by omega) f hf.measurable hb).symm

def meshLimitCells (L : ℕ) (f : CubeCircle → ℂ) (j : ZMod (16*L)) : ℂ :=
  cellMean L (fun x : ℝ => f (x:CubeCircle)) j.val

theorem cells_bound (L : ℕ) (hL : 0 < L) (f : CubeCircle → ℂ)
    (hb : ∀ x, ‖f x‖ ≤ 1) (j : ZMod (16*L)) : ‖meshLimitCells L f j‖ ≤ 1 := by
  exact cell_mean_bound L j.val hL _ 1 (fun x _ => hb _)

/-- On continuous input the cell means are uniformly close to endpoint samples. -/
theorem cell_sample_eventual (f : CubeCircle → ℂ) (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ZMod (16*(n+1)),
      ‖meshLimitCells (n+1) f j-f (cubeGrid (n+1) (by omega) j)‖ ≤ ε := by
  let F : MeshLimitFour CubeCircle → ℂ := fun z => f z.1
  have hF : Continuous F := hf.comp continuous_fst
  filter_upwards [eventual_mesh F hF ε hε] with n hn
  letI : NeZero (16*(n+1)) := ⟨by omega⟩
  intro j
  rw [meshLimitCells, grid_val]
  apply cell_sample_error (n+1) j.val (by omega)
  · have hc : Continuous (fun x : ℝ => f (x:CubeCircle)) := by fun_prop
    exact hc.intervalIntegrable _ _
  · intro x hx
    simpa [cubeSection, F] using hn 0 (0,0,0,0) j.val (ZMod.val_lt j) x hx

/-- A uniformly small pointwise difference controls the normalized sum. -/
theorem normalized_uniform (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f g : ZMod (16*L) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (ε : ℝ) (h : ∀ x, ‖f x-g x‖ ≤ ε) : ‖rawCube L f-rawCube L g‖ ≤ 8*ε := by
  have hp : 0 < (16:ℝ)*(L:ℝ) := by positivity
  apply (normalized_diff L hL f g hf hg).trans
  have hs : (∑ x : ZMod (16*L), ‖f x-g x‖) ≤ (16*(L:ℝ))*ε := by
    calc
      _ ≤ ∑ _x : ZMod (16*L), ε := Finset.sum_le_sum (fun x _ => h x)
      _ = _ := by simp [ZMod.card, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  gcongr
  exact (div_le_iff₀ hp).mpr (hs.trans_eq (mul_comm _ _))

/-- The desired Riemann-sum convergence for cell averages of continuous input. -/
theorem continuous_cell_limit (f : CubeCircle → ℂ) (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @rawCube (n+1) ⟨by omega⟩ (meshLimitCells (n+1) f)) atTop
      (𝓝 (cubeProduct cubeHaar (fun _ => f))) := by
  apply transfer_limit
  intro ε hε
  refine ⟨cubeProduct cubeHaar (fun _ => f),
    (fun n : ℕ => @rawCube (n+1) ⟨by omega⟩ (fun j => f (cubeGrid (n+1) (by omega) j))),
    ?_, ?_, sample_limit f hf hb⟩
  · rw [sub_self, norm_zero]
    positivity
  · filter_upwards [cell_sample_eventual f hf ε hε] with n hn
    letI : NeZero (16*(n+1)) := ⟨by omega⟩
    exact normalized_uniform (n+1) (by omega) _ _
      (cells_bound (n+1) (by omega) f hb) (fun j => hb _) ε hn

/-- Exact full-circle L¹ contraction, including all 16L cells. The
right-hand side has the probability-Haar normalization 1/16. -/
theorem full_cell_contract (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f g : CubeCircle → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:CubeCircle)) volume a b)
    (hg : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => g (x:CubeCircle)) volume a b)
    (hd : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => ‖f (x:CubeCircle)-g (x:CubeCircle)‖) volume a b) :
    (∑ j : ZMod (16*L), ‖meshLimitCells L f j-meshLimitCells L g j‖)/(16*(L:ℝ)) ≤
      (1/16:ℝ)*∫ x in (0:ℝ)..16, ‖f (x:CubeCircle)-g (x:CubeCircle)‖ := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  rw [← range_sum L]
  apply (div_le_iff₀ (by positivity : 0 < 16*(L:ℝ))).mpr
  have hpart := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun j : ℕ => (j:ℝ)/L) (n:=16*L) (fun k _ => hd _ _)
  have he : (((16*L:ℕ):ℝ)/L) = 16 := by push_cast; field_simp
  simp only [Nat.cast_zero, zero_div, he] at hpart
  calc
    _ ≤ ∑ j ∈ Finset.range (16*L), (L:ℝ)*∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L,
        ‖f (x:CubeCircle)-g (x:CubeCircle)‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [meshLimitCells, meshLimitCells, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj),
        cell_mean_sub L j hL _ _ (hf _ _) (hg _ _), cellMean,
        norm_smul, Real.norm_eq_abs, abs_of_pos hp]
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply intervalIntegral.norm_integral_le_integral_norm
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hp.le
    _ = _ := by rw [← Finset.mul_sum, hpart]; ring

end
end TrilinearHilbert

/-!
# Lemma 4.9: from continuous functions to bounded functions

The limit of the discrete cube averages, by density.

## Main declarations

* Definitions: `BoundedDensity`.
* Results: `cell_cube_diff`, `cell_limit_of_density`.
-/

namespace TrilinearHilbert
open MeasureTheory Filter
open scoped BigOperators Topology ENNReal
noncomputable section
local instance fact_sixteen_8 : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

/-- The discrete perturbation bound for cell averages. -/
theorem cell_cube_diff (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f g : CubeCircle → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:CubeCircle)) volume a b)
    (hg : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => g (x:CubeCircle)) volume a b)
    (hd : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => ‖f (x:CubeCircle)-g (x:CubeCircle)‖) volume a b)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ‖rawCube L (meshLimitCells L f)-rawCube L (meshLimitCells L g)‖ ≤
      8*((1/16:ℝ)*∫ x in (0:ℝ)..16, ‖f (x:CubeCircle)-g (x:CubeCircle)‖) := by
  exact (normalized_diff L hL _ _
    (cells_bound L hL f hf1) (cells_bound L hL g hg1)).trans
    (mul_le_mul_of_nonneg_left (full_cell_contract L hL f g hf hg hd) (by norm_num))

def BoundedDensity (f : CubeCircle → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : CubeCircle → ℂ,
    Continuous g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ MemLp g 2 cubeHaar ∧
    cubeL2 cubeHaar g ≤ 1 ∧
    cubeL2 cubeHaar (fun x => f x-g x) ≤ ε ∧
    (∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => ‖f (x:CubeCircle)-g (x:CubeCircle)‖) volume a b) ∧
    (1/16:ℝ)*(∫ x in (0:ℝ)..16, ‖f (x:CubeCircle)-g (x:CubeCircle)‖) ≤ ε

/-- Assemble convergence from the discrete and continuous perturbation
estimates. -/
theorem cell_limit_of_density (f : CubeCircle → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:CubeCircle)) volume a b)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (hf2 : MemLp f 2 cubeHaar)
    (hfn : cubeL2 cubeHaar f ≤ 1) (hden : BoundedDensity f) :
    Tendsto (fun n : ℕ => @rawCube (n+1) ⟨by omega⟩ (meshLimitCells (n+1) f)) atTop
      (𝓝 (cubeProduct cubeHaar (fun _ => f))) := by
  apply transfer_limit
  intro ε hε
  obtain ⟨g,hgc,hg1,hg2,hgn,hd2,hdint,hd1⟩ := hden ε hε
  refine ⟨cubeProduct cubeHaar (fun _ => g),
    (fun n : ℕ => @rawCube (n+1) ⟨by omega⟩ (meshLimitCells (n+1) g)),
    ?_, ?_, continuous_cell_limit g hgc hg1⟩
  · have h := mixed_difference cubeHaar (fun _ => f) (fun _ => g)
      (fun _ => hf2) (fun _ => hg2) 1 ε (by norm_num) hε.le
      (fun _ => hfn) (fun _ => hgn) (fun _ => hd2)
    simpa using h
  · apply Filter.Eventually.of_forall
    intro n
    letI : NeZero (16*(n+1)) := ⟨by omega⟩
    have hg : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => g (x:CubeCircle)) volume a b := by
      intro a b
      have hc : Continuous (fun x : ℝ => g (x:CubeCircle)) := by fun_prop
      exact hc.intervalIntegrable a b
    exact (cell_cube_diff (n+1) (by omega) f g hf hg hdint hf1 hg1).trans
      (mul_le_mul_of_nonneg_left hd1 (by norm_num))

end
end TrilinearHilbert

/-!
# Lemma 4.9: approximation by bounded continuous functions

Bounded functions on the interval are approximated in `L¹` by continuous functions with the same bound.

## Main declarations

* Definitions: `boundedApproximationClip`, `intervalCells`.
* Results: `extend_period`, `interval_cells`, `interval_raw_limit`, `indicator_cells`, `interval_ratio_limit`, `interval_ratio_eventual`, and auxiliary lemmas.
-/

namespace TrilinearHilbert
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators
noncomputable section
local instance fact_sixteen_9 : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

/-- Radial clipping is continuous, even at the origin and the unit circle. -/
def boundedApproximationClip (z : ℂ) : ℂ := (max (1:ℝ) ‖z‖)⁻¹ • z

theorem clip_continuous : Continuous boundedApproximationClip := by
  have h : Continuous (fun z : ℂ => max (1:ℝ) ‖z‖) := continuous_const.max continuous_norm
  exact (h.inv₀ (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).smul continuous_id

theorem clip_bound (z : ℂ) : ‖boundedApproximationClip z‖ ≤ 1 := by
  have hp : 0 < max (1:ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [boundedApproximationClip, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
  exact (div_le_iff₀ hp).mpr (by simpa using le_max_right (1:ℝ) ‖z‖)

theorem clip_error (w z : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖w-boundedApproximationClip z‖ ≤ 2*‖w-z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · simp only [boundedApproximationClip, max_eq_left hz, inv_one, one_smul]
    linarith [norm_nonneg (w-z)]
  · have hp : 0 < ‖z‖ := lt_trans zero_lt_one (lt_of_not_ge hz)
    have he : ‖z-boundedApproximationClip z‖ = ‖z‖-1 := by
      rw [boundedApproximationClip, max_eq_right (le_of_lt (lt_of_not_ge hz))]
      have heq : z - ‖z‖⁻¹ • z = (1-‖z‖⁻¹) • z := by rw [sub_smul, one_smul]
      have hi : ‖z‖⁻¹ ≤ 1 := (inv_le_one₀ hp).mpr (le_of_lt (lt_of_not_ge hz))
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi)]
      field_simp <;> ring
    have hb : ‖z‖-1 ≤ ‖w-z‖ := by
      have h := norm_sub_norm_le z w
      rw [norm_sub_rev z w] at h
      linarith
    calc
      ‖w-boundedApproximationClip z‖ = ‖(w-z)+(z-boundedApproximationClip z)‖ := by congr 1 <;> abel
      _ ≤ ‖w-z‖+‖z-boundedApproximationClip z‖ := norm_add_le _ _
      _ ≤ 2*‖w-z‖ := by rw [he]; linarith

/-- All bounded measurable real lifts are integrable on each finite interval. -/
theorem interval_of_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : ℝ → E) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  constructor <;> apply IntegrableOn.of_bound (by simp) hf.aestronglyMeasurable B <;>
    exact Eventually.of_forall hb

theorem unit_memLp (f : CubeCircle → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) : MemLp f 2 cubeHaar :=
  MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)

theorem unit_L2 (f : CubeCircle → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) : cubeL2 cubeHaar f ≤ 1 := by
  have h : eLpNorm f 2 cubeHaar ≤ 1 := by
    simpa using (eLpNorm_le_of_ae_bound (p:=2) (μ:=cubeHaar)
      hf.aestronglyMeasurable (Eventually.of_forall hb))
  unfold cubeL2
  simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ⊤) h

/-- Probability Haar L¹ is exactly the normalized real period integral. -/
theorem L1_period (f : CubeCircle → ℂ) (hf : Measurable f) :
    (eLpNorm f 1 cubeHaar).toReal =
      (1/16:ℝ) * ∫ x in (0:ℝ)..16, ‖f (x:CubeCircle)‖ := by
  rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hf.aestronglyMeasurable,
    cubeHaar, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (16:ℝ) 0 (fun x => ‖f x‖)]
  simp [one_div, smul_eq_mul]

/-- Bounded continuous density, with no assumed density premise. -/
theorem bounded_density (f : CubeCircle → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) : BoundedDensity f := by
  intro ε hε
  have hf2 := unit_memLp f hf hb
  obtain ⟨b,hbapprox,hbmem⟩ := hf2.exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (ε:=ENNReal.ofReal (ε/2)) (by positivity)
  let g : CubeCircle → ℂ := boundedApproximationClip ∘ b
  have hgc : Continuous g := clip_continuous.comp b.continuous
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := fun x => clip_bound (b x)
  have hg2 := unit_memLp g hgc.measurable hg1
  have hdm : Measurable (fun x => f x-g x) := hf.sub hgc.measurable
  have hsmall : eLpNorm (fun x => f x-g x) 2 cubeHaar ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ eLpNorm ((2:ℝ) • (f - (b : CubeCircle → ℂ))) 2 cubeHaar := by
        apply eLpNorm_mono hdm.aestronglyMeasurable
        intro x
        simpa [Pi.smul_apply, norm_smul, Real.norm_eq_abs, g, Function.comp_def] using
          clip_error (f x) (b x) (hb x)
      _ = ‖(2:ℝ)‖ₑ * eLpNorm (f - (b : CubeCircle → ℂ)) 2 cubeHaar :=
        eLpNorm_const_smul _ _ _ _
      _ ≤ ‖(2:ℝ)‖ₑ * ENNReal.ofReal (ε/2) := _root_.mul_le_mul_right hbapprox _
      _ = ENNReal.ofReal ε := by
        rw [show ‖(2:ℝ)‖ₑ = ENNReal.ofReal 2 by rw [← ofReal_norm]; norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1 <;> ring
  have hd2 : cubeL2 cubeHaar (fun x => f x-g x) ≤ ε := by
    unfold cubeL2
    simpa [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall
  refine ⟨g,hgc,hg1,hg2,unit_L2 g hgc.measurable hg1,hd2,?_,?_⟩
  · intro a b'
    apply interval_of_bound _ (hdm.norm.comp (AddCircle.continuous_mk' (16:ℝ)).measurable) 2
    intro x
    change ‖‖f (x:CubeCircle)-g (x:CubeCircle)‖‖ ≤ 2
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb (x:CubeCircle),hg1 (x:CubeCircle)])
  · rw [← L1_period (fun x => f x-g x) hdm]
    have h1 : eLpNorm (fun x => f x-g x) 1 cubeHaar ≤ ENNReal.ofReal ε :=
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans hsmall
    simpa [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h1

/-- Measurable circle cell-average convergence. -/
theorem measurable_cell_limit (f : CubeCircle → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @rawCube (n+1) ⟨by omega⟩ (meshLimitCells (n+1) f)) atTop
      (𝓝 (cubeProduct cubeHaar (fun _ => f))) := by
  apply cell_limit_of_density f _ hb (unit_memLp f hf hb)
    (unit_L2 f hf hb) (bounded_density f hf hb)
  intro a b
  exact interval_of_bound _ (hf.comp (AddCircle.continuous_mk' (16:ℝ)).measurable)
    1 (fun x => hb _) a b

/-- Periodic lift agrees with interval zero extension throughout the open
fundamental interval. The omitted endpoints have measure zero. -/
theorem extend_period (f : ℝ → ℂ) (x : ℝ) (hx : 0 < x ∧ x < 16) :
    cubeExtend f (x : CubeCircle) = if x ∈ Set.Ico (0:ℝ) 1 then f x else 0 := by
  by_cases h : x ≤ 15
  · exact cube_extend_coe f x ⟨by linarith [hx.1],h⟩
  · have he : ((x-16:ℝ):CubeCircle) = (x:CubeCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [← he, cube_extend_coe f (x-16) ⟨by linarith,by linarith [hx.2]⟩]
    have hleft : x-16 ∉ Set.Ico (0:ℝ) 1 := fun ht => by linarith [ht.1,hx.2]
    have hright : x ∉ Set.Ico (0:ℝ) 1 := fun ht => by linarith [ht.2]
    simp [hleft,hright]

def intervalCells (L : ℕ) (f : ℝ → ℂ) (j : Fin L) : ℂ :=
  cellMean L f j.val

/-- Equality of the full-circle cell averages and the cyclic zero
extension of the first L cell averages. No wraparound cell is discarded. -/
theorem interval_cells (L : ℕ) [NeZero (16*L)] (hL : 0 < L) (f : ℝ → ℂ) :
    meshLimitCells L (cubeExtend f) = intervalExtend L (intervalCells L f) := by
  funext j
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have hj : j.val < 16*L := ZMod.val_lt j
  have hab : (j.val:ℝ)/L ≤ ((j.val+1:ℕ):ℝ)/L :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.val) hp.le
  have hbounds : ∀ x ∈ Set.Ioo ((j.val:ℝ)/L) (((j.val+1:ℕ):ℝ)/L), 0 < x ∧ x < 16 := by
    intro x hx
    constructor
    · exact (div_nonneg (Nat.cast_nonneg _) hp.le).trans_lt hx.1
    · apply hx.2.trans_le
      apply (div_le_iff₀ hp).mpr
      exact_mod_cast (show j.val+1 ≤ 16*L by omega)
  by_cases h : j.val < L
  · simp only [intervalExtend, dif_pos h, meshLimitCells, intervalCells, cellMean]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro x hx
    change cubeExtend f (x:CubeCircle) = f x
    rw [extend_period f x (hbounds x hx)]
    have hu : ((j.val+1:ℕ):ℝ)/L ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using (show (j.val+1:ℝ) ≤ L by exact_mod_cast (show j.val+1 ≤ L by omega)))
    simp [show x ∈ Set.Ico (0:ℝ) 1 from ⟨(hbounds x hx).1.le,hx.2.trans_le hu⟩]
  · rw [intervalExtend, dif_neg h, meshLimitCells, cellMean]
    have hi : (∫ x in (j.val:ℝ)/L..((j.val+1:ℕ):ℝ)/L, cubeExtend f (x:CubeCircle)) = 0 := by
      calc
        _ = ∫ x in (j.val:ℝ)/L..((j.val+1:ℕ):ℝ)/L, (0:ℂ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hab
          intro x hx
          change cubeExtend f (x:CubeCircle) = 0
          rw [extend_period f x (hbounds x hx)]
          have hl : 1 ≤ (j.val:ℝ)/L := (le_div_iff₀ hp).mpr
            (by simpa using (show (L:ℝ) ≤ j.val by exact_mod_cast (Nat.le_of_not_gt h)))
          simp [show x ∉ Set.Ico (0:ℝ) 1 from fun ht => by linarith [ht.2,hx.1]]
        _ = 0 := by simp
    rw [hi,smul_zero]

/-- Interval numerator convergence, without a density premise. -/
theorem interval_raw_limit (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @rawCube (n+1) ⟨by omega⟩
      (intervalExtend (n+1) (intervalCells (n+1) f))) atTop
      (𝓝 (cubeProduct cubeHaar (fun _ => cubeExtend f))) := by
  have he : ∀ x, ‖cubeExtend f x‖ ≤ 1 := by
    intro x
    unfold cubeExtend
    split <;> simp_all
  convert measurable_cell_limit (cubeExtend f) (extend_measurable f hf) he using 1
  funext n
  letI : NeZero (16*(n+1)) := ⟨by omega⟩
  rw [interval_cells (n+1) (by omega) f]

/-- The normalizing interval indicator uses exact constant cell averages. -/
theorem indicator_cells (L : ℕ) (hL : 0 < L) :
    intervalCells L (fun _ => (1:ℂ)) = fun _ => 1 := by
  funext j
  exact cell_mean_const L j.val hL 1

/-- Convergence of the normalized discrete interval cube ratio. -/
theorem interval_ratio_limit (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @intervalCubeRatio (n+1) ⟨by omega⟩
      (intervalCells (n+1) f)) atTop
      (𝓝 ((cubeProduct cubeHaar (fun _ => cubeExtend f)).re /
        (cubeProduct cubeHaar (fun _ => cubeExtend (fun _ => (1:ℂ)))).re)) := by
  have hn := Complex.continuous_re.continuousAt.tendsto.comp (interval_raw_limit f hf hb)
  have hd := Complex.continuous_re.continuousAt.tendsto.comp
    (interval_raw_limit (fun _ => (1:ℂ)) measurable_const (by simp))
  have hr := hn.div hd indicator_positive.ne'
  convert hr using 1
  funext n
  simp [Function.comp_def, intervalCubeRatio, indicator_cells (n+1) (by omega)]

/-- The limiting interval ratio supplies an eventual quantitative lower
bound, with the exact manuscript numerator and denominator. -/
theorem interval_ratio_eventual (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hlarge : δ^8 ≤ (cubeProduct cubeHaar (fun _ => cubeExtend f)).re /
      (cubeProduct cubeHaar (fun _ => cubeExtend (fun _ => (1:ℂ)))).re) :
    ∀ᶠ n : ℕ in atTop, δ^8/2 ≤ @intervalCubeRatio (n+1) ⟨by omega⟩
      (intervalCells (n+1) f) := by
  have hr := interval_ratio_limit f hf hb
  have hs : δ^8/2 < (cubeProduct cubeHaar (fun _ => cubeExtend f)).re /
      (cubeProduct cubeHaar (fun _ => cubeExtend (fun _ => (1:ℂ)))).re := by
    nlinarith [show 0 < δ^8 by positivity]
  filter_upwards [(tendsto_order.mp hr).1 _ hs] with n hn
  exact hn.le

end
end TrilinearHilbert
