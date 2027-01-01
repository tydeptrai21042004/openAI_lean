/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Section03.Lemma3_1_and_3_3

/-!
# Lemma 7.1 and general side bounds

## Contents

1. Lemma 7.1 (pp. 52–53): the weighted mixed-norm maximal inequality
2. Rolling energy
3. Section 7: elementary bounds for pairs of sides
4. Minimum
5. Chain coloring
-/

/-!
# Lemma 7.1 (pp. 52–53): the weighted mixed-norm maximal inequality

The weighted maximal theorem and the extrapolation theorem are hypotheses in this part; they are proved in
`Classical/`.

## Main declarations

* Definitions: `lpMagnitude`, `mixedMagnitude`, `hlMaximal`, `intervalAverage`, `apCharacteristic`, `ApWeight` and others.
* Results: `strong_bounded`, `maximal_iSup`, `rpow_iSup`, `trunc_sup`, `strong_constant_finite`, `strong_maximal`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped ENNReal

def lpMagnitude {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, (f x)^p ∂μ) ^ (1/p)

theorem magnitude_power {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (f : α → ℝ≥0∞) :
    lpMagnitude μ (p/q) (fun x => (f x)^q) = (lpMagnitude μ p f)^q := by
  unfold lpMagnitude
  have h1 : q*(p/q) = p := by field_simp
  have h2 : 1/(p/q) = (1/p)*q := by field_simp
  simp_rw [← ENNReal.rpow_mul, h1, h2]

def mixedMagnitude {Y X W : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace W] (μY : Measure Y) (μX : Measure X) (μW : Measure W)
    (p b h : ℝ) (f : Y → X → W → ℝ≥0∞) : ℝ≥0∞ :=
  lpMagnitude μY p (fun y => lpMagnitude μX b (fun x => lpMagnitude μW h (f y x)))

theorem mixed_magnitude_power {Y X W : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableSpace W] (μY : Measure Y) (μX : Measure X) (μW : Measure W)
    (p b h q : ℝ) (hp : 0 < p) (hb : 0 < b) (hh : 0 < h) (hq : 0 < q)
    (f : Y → X → W → ℝ≥0∞) :
    mixedMagnitude μY μX μW (p/q) (b/q) (h/q) (fun y x w => (f y x w)^q) =
      (mixedMagnitude μY μX μW p b h f)^q := by
  unfold mixedMagnitude
  simp_rw [magnitude_power μW h q hh hq, magnitude_power μX b q hb hq,
    magnitude_power μY p q hp hq]

end TrilinearHilbert

/-!
Exact continuous objects for Lemma 7.1 (paper pp.52–53). The scalar weighted maximal theorem and Rubio de
Francia extrapolation
are proved in `Classical/MaximalTheorems.lean` and `Classical/MaximalTheorems.lean`.
-/
namespace TrilinearHilbert
open MeasureTheory Set
open scoped ENNReal

/-- Uncentered Hardy–Littlewood maximal function of a nonnegative input. -/
noncomputable def hlMaximal (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  sSup {z | ∃ a b : ℝ, a < b ∧ a ≤ y ∧ y ≤ b ∧
    z = (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ x in Icc a b, f x}

noncomputable def intervalAverage (f : ℝ → ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ x in Icc a b, f x

/-- The supremum in the paper's A_p characteristic. -/
noncomputable def apCharacteristic (p : ℝ) (v : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {z | ∃ a b : ℝ, a < b ∧
    z = intervalAverage v a b *
      (intervalAverage (fun y => (v y)^(-1/(p-1))) a b)^(p-1)}

/-- Measurable positive a.e. weights, finite a.e., with finite A_p
characteristic. Local integrability of v and its reciprocal power is
recorded explicitly to avoid degenerate extended-real expressions. -/
def ApWeight (p : ℝ) (v : ℝ → ℝ≥0∞) : Prop :=
  1 < p ∧ Measurable v ∧ (∀ᵐ y ∂(volume : Measure ℝ), 0 < v y ∧ v y < ⊤) ∧
  (∀ a b : ℝ, a < b → (∫⁻ y in Icc a b, v y) < ⊤ ∧
    (∫⁻ y in Icc a b, (v y)^(-1/(p-1))) < ⊤) ∧
  apCharacteristic p v < ⊤

noncomputable def weightedPower (p : ℝ) (v f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, (f y)^p * v y

noncomputable def weightedMixedNorm {X W : Type*}
    [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure W) (r s t : ℝ) (v : ℝ → ℝ≥0∞)
    (g : ℝ → X → W → ℝ≥0∞) : ℝ≥0∞ :=
  (weightedPower r v (fun y => lpMagnitude μ s
    (fun ξ => lpMagnitude ν t (g y ξ))))^(1/r)

noncomputable def hlMaximalY {X W : Type*}
    (g : ℝ → X → W → ℝ≥0∞) (y : ℝ) (ξ : X) (w : W) : ℝ≥0∞ :=
  hlMaximal (fun x => g x ξ w) y

/-- Continuous nonnegative formulation of Lemma 7.1. The bound is uniform
in the input and weight except for its A_r characteristic. The type and
measure parameters are universally quantified AFTER the choice of C, so
there is no dependence on the number of atoms (within the chosen universes). -/
def WeightedMixedMaximalBound (r s t : ℝ) : Prop :=
  1 < r → 1 < s → 1 < t →
  ∃ C : ℝ≥0∞ → ℝ≥0∞, (∀ k < ⊤, C k < ⊤) ∧
    ∀ (X W : Type) [MeasurableSpace X] [MeasurableSpace W]
      (μ : Measure X) (ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (v : ℝ → ℝ≥0∞) (g : ℝ → X → W → ℝ≥0∞),
      ApWeight r v → Measurable (fun z : ℝ × X × W => g z.1 z.2.1 z.2.2) →
      weightedMixedNorm μ ν r s t v (hlMaximalY g) ≤
        C (apCharacteristic r v) * weightedMixedNorm μ ν r s t v g

/-- The precise family-of-pairs premise used in the paper's two
extrapolations, in weighted power rather than norm form. -/
def WeightedFamilyBound (p : ℝ)
    (F : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop) : Prop :=
  ∃ C : ℝ≥0∞ → ℝ≥0∞, (∀ k < ⊤, C k < ⊤) ∧
    ∀ v, ApWeight p v → ∀ U V, F U V →
      weightedPower p v U ≤ C (apCharacteristic p v) * weightedPower p v V

/-- The extrapolation theorem of Rubio de Francia, proved in `Classical/MaximalTheorems.lean`. -/
def RubioDeFranciaExtrapolation : Prop :=
  ∀ (F : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop) (a₀ a : ℝ),
    1 < a₀ → 1 < a → WeightedFamilyBound a₀ F → WeightedFamilyBound a F

/-- The scalar weighted maximal theorem, proved in `Classical/MaximalTheorems.lean`. -/
def WeightedMaximalBound : Prop :=
  ∀ p : ℝ, 1 < p → WeightedFamilyBound p
    (fun U V => Measurable V ∧ U = hlMaximal V)

/-- Monotonicity of the uncentered maximal function. -/
theorem maximal_mono (f g : ℝ → ℝ≥0∞) (h : ∀ x, f x ≤ g x) (y : ℝ) :
    hlMaximal f y ≤ hlMaximal g y := by
  apply sSup_le
  intro z hz
  obtain ⟨a,b,hab,hay,hyb,rfl⟩ := hz
  calc
    _ ≤ (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ x in Icc a b, g x :=
      _root_.mul_le_mul_right (lintegral_mono h) _
    _ ≤ hlMaximal g y := by
      unfold hlMaximal
      refine le_sSup ?_
      exact ⟨a,b,hab,hay,hyb,rfl⟩

/-- An exact Tonelli step used at each of the two inner exponents. -/
theorem weighted_power_tonelli {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (a : ℝ) (ha : 0 < a)
    (v : ℝ → ℝ≥0∞) (g : ℝ → X → ℝ≥0∞)
    (hm : Measurable (fun z : ℝ × X => (g z.1 z.2)^a * v z.1))
    (hs : ∀ y, Measurable (fun ξ => (g y ξ)^a)) :
    weightedPower a v (fun y => lpMagnitude μ a (g y)) =
      ∫⁻ ξ, weightedPower a v (fun y => g y ξ) ∂μ := by
  unfold weightedPower lpMagnitude
  have hp : (1/a)*a = 1 := by field_simp
  simp_rw [← ENNReal.rpow_mul, hp, ENNReal.rpow_one]
  calc
    _ = ∫⁻ y, ∫⁻ ξ, (g y ξ)^a * v y ∂μ := by
      apply lintegral_congr
      intro y
      exact (lintegral_mul_const _ (hs y)).symm
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

/-- Integrating a uniform section bound at the matching exponent yields
the corresponding inner-norm weighted power bound. -/
theorem lift_weighted_sections {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (a : ℝ) (ha : 0 < a)
    (v : ℝ → ℝ≥0∞) (g h : ℝ → X → ℝ≥0∞) (C : ℝ≥0∞)
    (hg : Measurable (fun z : ℝ × X => (g z.1 z.2)^a * v z.1))
    (hh : Measurable (fun z : ℝ × X => (h z.1 z.2)^a * v z.1))
    (hgs : ∀ y, Measurable (fun ξ => (g y ξ)^a))
    (hhs : ∀ y, Measurable (fun ξ => (h y ξ)^a))
    (hsection : Measurable (fun ξ => weightedPower a v (fun y => h y ξ)))
    (hbound : ∀ ξ, weightedPower a v (fun y => g y ξ) ≤
      C * weightedPower a v (fun y => h y ξ)) :
    weightedPower a v (fun y => lpMagnitude μ a (g y)) ≤
      C * weightedPower a v (fun y => lpMagnitude μ a (h y)) := by
  rw [weighted_power_tonelli μ a ha v g hg hgs,
      weighted_power_tonelli μ a ha v h hh hhs]
  calc
    _ ≤ ∫⁻ ξ, C * weightedPower a v (fun y => h y ξ) ∂μ :=
      lintegral_mono hbound
    _ = _ := lintegral_const_mul _ hsection

end TrilinearHilbert

/-!
Two-stage extrapolation of the continuous mixed norm. The scalar weighted theorem and Rubio de Francia input
remain hypotheses;
section measurability is made explicit. The family ranges over every finite
measure space in Type, so the constants cannot depend on its atom count.
-/
namespace TrilinearHilbert
open MeasureTheory
open scoped ENNReal

/-- Technical measurability conditions for the Tonelli step, for every
weight at the exponent of the norm being introduced. No inequality is
included in this predicate. -/
def Lemma71LiftMeasurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a : ℝ) (g h : ℝ → X → ℝ≥0∞) : Prop :=
  (∀ y, Measurable (fun ξ => (g y ξ)^a)) ∧
  (∀ y, Measurable (fun ξ => (h y ξ)^a)) ∧
  ∀ v, ApWeight a v →
    Measurable (fun z : ℝ × X => (g z.1 z.2)^a * v z.1) ∧
    Measurable (fun z : ℝ × X => (h z.1 z.2)^a * v z.1) ∧
    Measurable (fun ξ => weightedPower a v (fun y => h y ξ))

/-- A family of inner L^a norms of pairs from F. -/
def LiftFamily (a : ℝ)
    (F : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop)
    (U V : ℝ → ℝ≥0∞) : Prop :=
  ∃ (X : Type) (mX : MeasurableSpace X) (μ : @Measure X mX)
    (_ : @IsFiniteMeasure X mX μ) (g h : ℝ → X → ℝ≥0∞),
    (∀ ξ, F (fun y => g y ξ) (fun y => h y ξ)) ∧
    @Lemma71LiftMeasurable X mX μ a g h ∧
    U = (fun y => @lpMagnitude X mX μ a (g y)) ∧
    V = (fun y => @lpMagnitude X mX μ a (h y))

/-- The family bound survives introduction of an inner norm at the same
exponent, with exactly the same characteristic-dependent function C. -/
theorem lift_family_bound (a : ℝ) (ha : 0 < a)
    (F : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop)
    (hF : WeightedFamilyBound a F) :
    WeightedFamilyBound a (LiftFamily a F) := by
  obtain ⟨C,hC,hbound⟩ := hF
  refine ⟨C,hC,?_⟩
  intro v hv U V huv
  obtain ⟨X,mX,μ,hm,g,h,hsections,hmeas,rfl,rfl⟩ := huv
  letI : MeasurableSpace X := mX
  letI : IsFiniteMeasure μ := hm
  obtain ⟨hgs,hhs,hweighted⟩ := hmeas
  obtain ⟨hg,hh,hsection⟩ := hweighted v hv
  exact lift_weighted_sections μ a ha v g h
    (C (apCharacteristic a v)) hg hh hgs hhs hsection
    (fun ξ => hbound v hv _ _ (hsections ξ))

abbrev ScalarFamily : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop :=
  fun U V => Measurable V ∧ U = hlMaximal V

/-- The two extrapolations in the paper (p.53): first t -> s after
integrating in w, then s -> r after integrating in ξ. The resulting
constant is uniform over every space admitted by the lifted families. -/
theorem two_extrapolations (r s t : ℝ) (hr : 1 < r)
    (hs : 1 < s) (ht : 1 < t)
    (hscalar : WeightedMaximalBound)
    (hextrap : RubioDeFranciaExtrapolation) :
    WeightedFamilyBound r
      (LiftFamily s (LiftFamily t ScalarFamily)) := by
  have h₁ := lift_family_bound t (by linarith) ScalarFamily (hscalar t ht)
  have h₂ := hextrap (LiftFamily t ScalarFamily) t s ht hs h₁
  have h₃ := lift_family_bound s (by linarith)
    (LiftFamily t ScalarFamily) h₂
  exact hextrap (LiftFamily s (LiftFamily t ScalarFamily)) s r hs hr h₃

/-- The three analytic measurability conditions are explicit, and
there is no assumed mixed-norm estimate. -/
theorem lemma71_mixed_pair {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s t : ℝ) (g : ℝ → X → W → ℝ≥0∞)
    (hg : ∀ ξ w, Measurable (fun y => g y ξ w))
    (hinner : ∀ ξ, Lemma71LiftMeasurable ν t
      (fun y w => hlMaximalY g y ξ w) (fun y w => g y ξ w))
    (houter : Lemma71LiftMeasurable μ s
      (fun y ξ => lpMagnitude ν t (hlMaximalY g y ξ))
      (fun y ξ => lpMagnitude ν t (g y ξ))) :
    LiftFamily s (LiftFamily t ScalarFamily)
      (fun y => lpMagnitude μ s (fun ξ => lpMagnitude ν t (hlMaximalY g y ξ)))
      (fun y => lpMagnitude μ s (fun ξ => lpMagnitude ν t (g y ξ))) := by
  refine ⟨X,inferInstance,μ,inferInstance,_,_,?_,houter,rfl,rfl⟩
  intro ξ
  refine ⟨W,inferInstance,ν,inferInstance,_,_,?_,hinner ξ,rfl,rfl⟩
  intro w
  exact ⟨hg ξ w,rfl⟩

/-- Conditional continuous Lemma 7.1, with constants independent of both
auxiliary spaces. -/
theorem mixed_maximal_of_weighted_inputs (r s t : ℝ)
    (hr : 1 < r) (hs : 1 < s) (ht : 1 < t)
    (hscalar : WeightedMaximalBound)
    (hextrap : RubioDeFranciaExtrapolation) :
    ∃ C : ℝ≥0∞ → ℝ≥0∞, (∀ k < ⊤, C k < ⊤) ∧
      ∀ (X W : Type) [MeasurableSpace X] [MeasurableSpace W]
        (μ : Measure X) (ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (v : ℝ → ℝ≥0∞) (g : ℝ → X → W → ℝ≥0∞),
        ApWeight r v → (∀ ξ w, Measurable (fun y => g y ξ w)) →
        (∀ ξ, Lemma71LiftMeasurable ν t
          (fun y w => hlMaximalY g y ξ w) (fun y w => g y ξ w)) →
        Lemma71LiftMeasurable μ s
          (fun y ξ => lpMagnitude ν t (hlMaximalY g y ξ))
          (fun y ξ => lpMagnitude ν t (g y ξ)) →
        weightedMixedNorm μ ν r s t v (hlMaximalY g) ≤
          C (apCharacteristic r v) * weightedMixedNorm μ ν r s t v g := by
  obtain ⟨C,hC,hbound⟩ := two_extrapolations r s t hr hs ht hscalar hextrap
  have hp : 0 < 1/r := by positivity
  refine ⟨fun k => (C k)^(1/r), ?_, ?_⟩
  · intro k hk
    exact (ENNReal.rpow_lt_top_iff_of_pos hp).2 (hC k hk)
  · intro X W _ _ μ ν _ _ v g hv hg hinner houter
    have hm := lemma71_mixed_pair μ ν s t g hg hinner houter
    have hb := hbound v hv _ _ hm
    unfold weightedMixedNorm
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow hb hp.le

end TrilinearHilbert

/-!
The uncentered maximal operator has a countable rational
interval representation.
-/
namespace TrilinearHilbert
open MeasureTheory Set
open scoped ENNReal
attribute [local instance] Classical.propDecidable

/-- Closed interval average of the constant one, for positive length. -/
theorem average_one (a b : ℝ) (hab : a < b) :
    intervalAverage (fun _ => 1) a b = 1 := by
  unfold intervalAverage
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, one_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    ENNReal.ofReal_ne_top

theorem one_ap (p : ℝ) (hp : 1 < p) : ApWeight p (fun _ => 1) := by
  refine ⟨hp, measurable_const, ?_, ?_, ?_⟩
  · filter_upwards [] with y
    norm_num
  · intro a b hab
    simp [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.ofReal_lt_top]
  · apply lt_of_le_of_lt _ (show (1 : ℝ≥0∞) < ⊤ by simp)
    unfold apCharacteristic
    apply sSup_le
    intro z hz
    obtain ⟨a,b,hab,rfl⟩ := hz
    simp only [ENNReal.one_rpow, average_one a b hab, mul_one]
    exact le_rfl

/-- Countably many rational intervals, using zero for an invalid interval. -/
noncomputable def ratMaximal (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ⨆ ab : ℚ × ℚ, if (ab.1 : ℝ) < (ab.2 : ℝ) ∧ y ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ)
    then intervalAverage f (ab.1 : ℝ) (ab.2 : ℝ) else 0

/-- Enlarge a closed interval by rational endpoints at an arbitrarily
small cost in its length. No integrability of f is needed. -/
theorem rational_enlargement (a b ε : ℝ) (hab : a < b) (hε : 0 < ε) :
    ∃ u v : ℚ, (u : ℝ) < a ∧ b < (v : ℝ) ∧
      (v : ℝ) - (u : ℝ) < b-a+ε := by
  obtain ⟨u,hu,hua⟩ := exists_rat_btwn (show a-ε/2 < a by linarith)
  obtain ⟨v,hbv,hv⟩ := exists_rat_btwn (show b < b+ε/2 by linarith)
  exact ⟨u,v,hua,hbv,by linarith⟩

/-- Multiply an interval-average inequality back by its finite positive
length; valid even for infinite integrals. -/
theorem average_mass_le (f : ℝ → ℝ≥0∞) (a b : ℝ) (hab : a < b)
    (S : ℝ≥0∞) (h : intervalAverage f a b ≤ S) :
    (∫⁻ x in Icc a b, f x) ≤ S * ENNReal.ofReal (b-a) := by
  have hl : ENNReal.ofReal (b-a) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have h' := _root_.mul_le_mul_left h (ENNReal.ofReal (b-a))
  unfold intervalAverage at h'
  rwa [mul_right_comm, ENNReal.inv_mul_cancel hl ENNReal.ofReal_ne_top, one_mul] at h'

/-- An elementary real limiting argument for the upper bound on an
extended-real interval mass. -/
theorem mass_limit (I S : ℝ≥0∞) (hS : S ≠ ⊤) (l : ℝ) (hl : 0 ≤ l)
    (h : ∀ ε : ℝ, 0 < ε → I ≤ S * ENNReal.ofReal (l+ε)) :
    I ≤ S * ENNReal.ofReal l := by
  have hi : I ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (h 1 one_pos)
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top)))
  have hr (ε : ℝ) (he : 0 < ε) : I.toReal ≤ S.toReal * (l+ε) := by
    have hh := (ENNReal.toReal_le_toReal hi (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top)).2 (h ε he)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ l+ε)] using hh
  have hreal : I.toReal ≤ S.toReal*l := by
    by_contra! hbad
    let δ := (I.toReal-S.toReal*l)/(S.toReal+1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hbad) (by positivity)
    have heq : δ*(S.toReal+1) = I.toReal-S.toReal*l := by
      dsimp [δ]
      field_simp
    nlinarith [hr δ hδ]
  have h' := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal hi, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hS] at h'
  exact h'

/-- Exact rational representation of the real-interval supremum. Closed
intervals can be enlarged, so even boundary points are handled. -/
theorem maximal_eq_rat (f : ℝ → ℝ≥0∞) (y : ℝ) :
    hlMaximal f y = ratMaximal f y := by
  classical
  let S := ratMaximal f y
  apply le_antisymm
  · change hlMaximal f y ≤ S
    by_cases hS : S = ⊤
    · rw [hS]; exact le_top
    unfold hlMaximal
    apply sSup_le
    intro z hz
    obtain ⟨a,b,hab,hay,hyb,rfl⟩ := hz
    have hm : (∫⁻ x in Icc a b, f x) ≤ S * ENNReal.ofReal (b-a) := by
      apply mass_limit _ S hS _ (sub_nonneg.mpr hab.le)
      intro ε hε
      obtain ⟨u,v,hu,hv,hlen⟩ := rational_enlargement a b ε hab hε
      have huv : (u : ℝ) < (v : ℝ) := hu.trans (hab.trans hv)
      have hy : y ∈ Icc (u : ℝ) (v : ℝ) := ⟨hu.le.trans hay,hyb.trans hv.le⟩
      have hsup : intervalAverage f (u : ℝ) (v : ℝ) ≤ S := by
        have hle := le_iSup (fun ab : ℚ × ℚ => if (ab.1 : ℝ) < (ab.2 : ℝ) ∧
          y ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) then
          intervalAverage f (ab.1 : ℝ) (ab.2 : ℝ) else 0) (u,v)
        simpa [S,ratMaximal,huv,hy] using hle
      calc
        _ ≤ ∫⁻ x in Icc (u : ℝ) (v : ℝ), f x := by
          have hs : Icc a b ⊆ Icc (u : ℝ) (v : ℝ) :=
            fun x hx => ⟨hu.le.trans hx.1,hx.2.trans hv.le⟩
          exact lintegral_mono_set hs
        _ ≤ S * ENNReal.ofReal ((v : ℝ)-(u : ℝ)) := average_mass_le f _ _ huv S hsup
        _ ≤ _ := _root_.mul_le_mul_right (ENNReal.ofReal_le_ofReal hlen.le) S
    calc
      _ ≤ (ENNReal.ofReal (b-a))⁻¹ * (S * ENNReal.ofReal (b-a)) := _root_.mul_le_mul_right hm _
      _ = S * ((ENNReal.ofReal (b-a))⁻¹ * ENNReal.ofReal (b-a)) := by ac_rfl
      _ = S := by rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
            ENNReal.ofReal_ne_top, mul_one]
  · unfold ratMaximal
    apply iSup_le
    intro ab
    split_ifs with h
    · unfold intervalAverage hlMaximal
      exact le_sSup ⟨_,_,h.1,h.2.1,h.2.2,rfl⟩
    · exact zero_le

/-- The maximal function is measurable, even for an arbitrary
fixed input. Only countably many fixed interval averages occur. -/
theorem maximal_measurable (f : ℝ → ℝ≥0∞) : Measurable (hlMaximal f) := by
  classical
  have he : hlMaximal f = ratMaximal f := funext (maximal_eq_rat f)
  rw [he]
  unfold ratMaximal
  apply Measurable.iSup
  intro ab
  by_cases h : (ab.1 : ℝ) < (ab.2 : ℝ)
  · simp only [h,true_and]
    exact Measurable.ite measurableSet_Icc measurable_const measurable_const
  · simp [h]

/-- Joint measurability in y and the parameter x. For fixed rational
endpoints use parameter-dependent Tonelli on the restricted measure. -/
theorem param_maximal_measurable {X : Type*} [MeasurableSpace X]
    (g : ℝ → X → ℝ≥0∞) (hg : Measurable (fun z : ℝ × X => g z.1 z.2)) :
    Measurable (fun z : ℝ × X => hlMaximal (fun y => g y z.2) z.1) := by
  classical
  simp_rw [maximal_eq_rat]
  unfold ratMaximal
  apply Measurable.iSup
  intro ab
  by_cases h : (ab.1 : ℝ) < (ab.2 : ℝ)
  · simp only [h,true_and]
    let μ : Measure ℝ := volume.restrict (Icc (ab.1 : ℝ) (ab.2 : ℝ))
    have hs : Measurable (fun z : X × ℝ => g z.2 z.1) := hg.comp measurable_swap
    have hi : Measurable (fun x : X => ∫⁻ y, g y x ∂μ) := by
      exact hs.lintegral_prod_right'
    have hav : Measurable (fun x : X => intervalAverage (fun y => g y x) (ab.1 : ℝ) (ab.2 : ℝ)) :=
      measurable_const.mul hi
    exact Measurable.ite (measurable_fst measurableSet_Icc) (hav.comp measurable_snd) measurable_const
  · simp [h]

/-- All Tonelli measurability conditions now follow from joint
measurability of the two parameterized functions. -/
theorem lift_measurable_of_joint {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (a : ℝ) (g h : ℝ → X → ℝ≥0∞)
    (hg : Measurable (fun z : ℝ × X => g z.1 z.2))
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) :
    Lemma71LiftMeasurable μ a g h := by
  refine ⟨?_,?_,?_⟩
  · intro y
    exact (hg.comp (measurable_const.prodMk measurable_id)).pow_const a
  · intro y
    exact (hh.comp (measurable_const.prodMk measurable_id)).pow_const a
  · intro v hv
    have hv' := hv.2.1
    have hgw := (hg.pow_const a).mul (hv'.comp measurable_fst)
    have hhw := (hh.pow_const a).mul (hv'.comp measurable_fst)
    refine ⟨hgw,hhw,?_⟩
    have hswap : Measurable (fun z : X × ℝ => (h z.2 z.1)^a * v z.2) := hhw.comp measurable_swap
    unfold weightedPower
    exact hswap.lintegral_prod_right'

/-- Measurability of the inner L^t norm as a function of its parameter. -/
theorem magnitude_measurable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (ν : Measure W) [IsFiniteMeasure ν] (t : ℝ) (g : X → W → ℝ≥0∞)
    (hg : Measurable (fun z : X × W => g z.1 z.2)) :
    Measurable (fun x => lpMagnitude ν t (g x)) := by
  unfold lpMagnitude
  have hi : Measurable (fun x => ∫⁻ w, (g x w)^t ∂ν) := by
    have hm := hg.pow_const t
    exact hm.lintegral_prod_right'
  exact hi.pow_const _

/-- Exact continuous target from the two standard weighted theorems. -/
theorem lemma_7_1 (r s t : ℝ)
    (hscalar : WeightedMaximalBound) (hextrap : RubioDeFranciaExtrapolation) :
    WeightedMixedMaximalBound r s t := by
  intro hr hs ht
  obtain ⟨C,hC,hbound⟩ := mixed_maximal_of_weighted_inputs r s t hr hs ht hscalar hextrap
  refine ⟨C,hC,?_⟩
  intro X W _ _ μ ν _ _ v g hv hg
  have hM : Measurable (fun z : ℝ × X × W => hlMaximalY g z.1 z.2.1 z.2.2) :=
    param_maximal_measurable (fun (y : ℝ) (z : X × W) => g y z.1 z.2) hg
  have hfix (ξ : X) : Measurable (fun z : ℝ × W => (z.1,(ξ,z.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hinner : ∀ ξ, Lemma71LiftMeasurable ν t
      (fun y w => hlMaximalY g y ξ w) (fun y w => g y ξ w) :=
    fun ξ => lift_measurable_of_joint ν t _ _ (hM.comp (hfix ξ)) (hg.comp (hfix ξ))
  have hassoc : Measurable (fun z : (ℝ × X) × W => (z.1.1,(z.1.2,z.2))) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have houter := lift_measurable_of_joint μ s
    (fun y ξ => lpMagnitude ν t (hlMaximalY g y ξ))
    (fun y ξ => lpMagnitude ν t (g y ξ))
    (magnitude_measurable ν t _ (hM.comp hassoc))
    (magnitude_measurable ν t _ (hg.comp hassoc))
  exact hbound X W μ ν v g hv (fun ξ w => hg.comp
    (measurable_id.prodMk measurable_const :
      Measurable (fun y : ℝ => (y, ((ξ, w) : X × W))))) hinner houter

end TrilinearHilbert

/-!
Unweighted Hardy--Littlewood maximal theorem for the actual
real-interval supremum.
-/
namespace TrilinearHilbert
open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- A threefold concentric dilation of a closed interval. -/
def lemma71Triple (a b : ℝ) : Set ℝ := Icc (2*a-b) (2*b-a)

theorem triple_volume (a b : ℝ) (h : a ≤ b) :
    volume (lemma71Triple a b) = 3 * ENNReal.ofReal (b-a) := by
  unfold lemma71Triple
  rw [Real.volume_Icc]
  have he : 2*b-a-(2*a-b) = 3*(b-a) := by ring
  rw [he, ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ))]
  norm_num

/-- A shorter interval meeting a longer interval lies in its triple. -/
theorem intersect_triple (a b c d : ℝ)
    (hlen : d-c ≤ b-a) (h : ¬ Disjoint (Icc a b) (Icc c d)) :
    Icc c d ⊆ lemma71Triple a b := by
  rw [Set.not_disjoint_iff] at h
  obtain ⟨z,hz,hz'⟩ := h
  intro x hx
  exact ⟨by linarith [hz.1,hz.2,hz'.1,hz'.2,hx.1,hx.2],
    by linarith [hz.1,hz.2,hz'.1,hz'.2,hx.1,hx.2]⟩

/-- Greedy longest-interval selection: disjoint selected intervals
and coverage by their triples. Cardinality induction is independent of
any ordering of the input labels. -/
theorem finite_cover {ι : Type*} [DecidableEq ι]
    (a b : ι → ℝ) (F : Finset ι) :
    ∃ G : Finset ι, G ⊆ F ∧
      (↑G : Set ι).PairwiseDisjoint (fun i => Icc (a i) (b i)) ∧
      (⋃ i ∈ F, Icc (a i) (b i)) ⊆ ⋃ j ∈ G, lemma71Triple (a j) (b j) := by
  classical
  refine Finset.strongInductionOn F ?_
  intro F ih
  by_cases he : F.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image F (fun i => b i-a i) he
    let R := (F.erase j).filter (fun i => Disjoint (Icc (a j) (b j)) (Icc (a i) (b i)))
    have hRF : R ⊆ F := fun i hi => Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).1
    have hjR : j ∉ R := by simp [R]
    have hlt : R ⊂ F := Finset.ssubset_iff_subset_ne.mpr
      ⟨hRF,fun h => hjR (h.symm ▸ hj)⟩
    obtain ⟨G,hGR,hd,hcov⟩ := ih R hlt
    refine ⟨insert j G,?_,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hj
      · exact hRF (hGR hi)
    · intro i hi k hk hik
      change i ∈ insert j G at hi
      change k ∈ insert j G at hk
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact (hik rfl).elim
        · exact (Finset.mem_filter.mp (hGR hk')).2
      · rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact (Finset.mem_filter.mp (hGR hi')).2.symm
        · exact hd hi' hk' hik
    · intro x hx
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨i,hi,hxi⟩ := hx
      by_cases hdis : Disjoint (Icc (a j) (b j)) (Icc (a i) (b i))
      · have hij : i ≠ j := by
          intro h; subst i
          exact (Set.disjoint_left.mp hdis hxi hxi)
        have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hij,hi⟩,hdis⟩
        have hxR : x ∈ ⋃ k ∈ R, Icc (a k) (b k) := by
          simp only [mem_iUnion]; exact ⟨i,hiR,hxi⟩
        have hh := hcov hxR
        simp only [mem_iUnion] at hh
        obtain ⟨k,hk,hxk⟩ := hh
        exact ⟨k,Finset.mem_insert_of_mem hk,hxk⟩
      · exact ⟨j,Finset.mem_insert_self _ _,intersect_triple _ _ _ _ (hmax i hi) hdis hxi⟩
  · have h : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    subst F
    simp

/-- Recover a lower bound on interval mass from a large average. -/
theorem large_average_mass (f : ℝ → ℝ≥0∞) (a b : ℝ) (hab : a < b)
    (lam : ℝ≥0∞) (h : lam < intervalAverage f a b) :
    lam * ENNReal.ofReal (b-a) ≤ ∫⁻ x in Icc a b, f x := by
  have hl : ENNReal.ofReal (b-a) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hm := _root_.mul_le_mul_left h.le (ENNReal.ofReal (b-a))
  unfold intervalAverage at hm
  rwa [mul_right_comm, ENNReal.inv_mul_cancel hl ENNReal.ofReal_ne_top, one_mul] at hm

/-- A finite union of high-average intervals has measure at most
3/lam times the mass on the entire line. -/
theorem finite_weak (f : ℝ → ℝ≥0∞) (lam : ℝ≥0∞)
    (hlam : lam ≠ 0) (hlamf : lam ≠ ⊤) {ι : Type*} [DecidableEq ι]
    (a b : ι → ℝ) (F : Finset ι) (hab : ∀ i ∈ F, a i < b i)
    (hhigh : ∀ i ∈ F, lam < intervalAverage f (a i) (b i)) :
    volume (⋃ i ∈ F, Icc (a i) (b i)) ≤ 3 * lam⁻¹ * ∫⁻ x, f x := by
  classical
  obtain ⟨G,hGF,hd,hcov⟩ := finite_cover a b F
  have hmass : (∑ i ∈ G, lam * ENNReal.ofReal (b i-a i)) ≤ ∫⁻ x, f x := by
    calc
      _ ≤ ∑ i ∈ G, ∫⁻ x in Icc (a i) (b i), f x :=
        Finset.sum_le_sum (fun i hi => large_average_mass f _ _ (hab i (hGF hi)) lam (hhigh i (hGF hi)))
      _ = ∫⁻ x in ⋃ i ∈ G, Icc (a i) (b i), f x :=
        (lintegral_biUnion_finset hd (fun _ _ => measurableSet_Icc) f).symm
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  rw [← Finset.mul_sum] at hmass
  have hlen := _root_.mul_le_mul_right hmass lam⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hlam hlamf, one_mul] at hlen
  calc
    _ ≤ volume (⋃ i ∈ G, lemma71Triple (a i) (b i)) := measure_mono hcov
    _ ≤ ∑ i ∈ G, volume (lemma71Triple (a i) (b i)) := by
      exact measure_biUnion_finset_le _ _
    _ = 3 * ∑ i ∈ G, ENNReal.ofReal (b i-a i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i hi => triple_volume _ _ (hab i (hGF hi)).le)
    _ ≤ _ := by rw [mul_assoc]; exact _root_.mul_le_mul_right hlen 3

def highRat (f : ℝ → ℝ≥0∞) (lam : ℝ≥0∞) :=
  {ab : ℚ × ℚ // (ab.1 : ℝ) < (ab.2 : ℝ) ∧
    lam < intervalAverage f (ab.1 : ℝ) (ab.2 : ℝ)}

theorem level_union (f : ℝ → ℝ≥0∞) (lam : ℝ≥0∞) :
    {x | lam < hlMaximal f x} =
      ⋃ i : highRat f lam, Icc (i.1.1 : ℝ) (i.1.2 : ℝ) := by
  classical
  ext x
  rw [mem_setOf_eq, maximal_eq_rat]
  unfold ratMaximal
  constructor
  · intro hx
    obtain ⟨ab,hab⟩ := lt_iSup_iff.mp hx
    split_ifs at hab with h
    · exact mem_iUnion.mpr ⟨⟨ab,h.1,hab⟩,h.2⟩
    · exact (not_lt_zero hab).elim
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply lt_of_lt_of_le i.2.2
    have h := le_iSup (fun ab : ℚ × ℚ => if (ab.1 : ℝ) < (ab.2 : ℝ) ∧
      x ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) then intervalAverage f (ab.1 : ℝ) (ab.2 : ℝ) else 0) i.1
    have hc : (i.1.1 : ℝ) < (i.1.2 : ℝ) ∧ x ∈ Icc (i.1.1 : ℝ) (i.1.2 : ℝ) := ⟨i.2.1,hi⟩
    exact (le_of_eq (if_pos hc).symm).trans h

/-- Continuity from below via the directed family of all finite
subunions. This also covers an empty high-average family. -/
theorem measure_countable_union {ι : Type*} [Countable ι]
    (S : ι → Set ℝ) (hS : ∀ i, MeasurableSet (S i)) :
    volume (⋃ i, S i) = ⨆ F : Finset ι, volume (⋃ i ∈ F, S i) := by
  classical
  let U (F : Finset ι) := ⋃ i ∈ F, S i
  have hmono : Monotone U := by
    intro F G hFG x hx
    simp only [U,mem_iUnion] at hx ⊢
    obtain ⟨i,hi,hxi⟩ := hx
    exact ⟨i,hFG hi,hxi⟩
  have he : (⋃ F : Finset ι, U F) = ⋃ i, S i := by
    ext x; simp only [U,mem_iUnion]
    constructor
    · rintro ⟨F,i,hi,hx⟩; exact ⟨i,hx⟩
    · rintro ⟨i,hx⟩; exact ⟨{i},i,by simp,hx⟩
  rw [← he]
  have hd : Directed (· ⊆ ·) U := fun F G => ⟨F ∪ G,hmono Finset.subset_union_left,hmono Finset.subset_union_right⟩
  exact hd.measure_iUnion

/-- Weak type (1,1) for the original continuous maximal operator. -/
theorem weak11 (f : ℝ → ℝ≥0∞) (lam : ℝ≥0∞) (hlam : lam ≠ 0) (hlamf : lam ≠ ⊤) :
    volume {x | lam < hlMaximal f x} ≤ 3 * lam⁻¹ * ∫⁻ x, f x := by
  classical
  haveI : Countable (highRat f lam) := by
    unfold highRat
    infer_instance
  rw [level_union, measure_countable_union _ (fun _ => measurableSet_Icc)]
  apply iSup_le
  intro F
  exact finite_weak f lam hlam hlamf (fun i : highRat f lam => (i.1.1 : ℝ))
    (fun i => (i.1.2 : ℝ)) F (fun i _ => i.2.1) (fun i _ => i.2.2)

/-- Uniform pointwise bound directly from interval averages. -/
theorem maximal_bound (f : ℝ → ℝ≥0∞) (A : ℝ≥0∞)
    (hA : ∀ x, f x ≤ A) (x : ℝ) : hlMaximal f x ≤ A := by
  unfold hlMaximal
  apply sSup_le
  rintro _ ⟨a,b,hab,ha,hb,rfl⟩
  calc
    _ ≤ (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ y in Icc a b, A :=
      _root_.mul_le_mul_right (lintegral_mono hA) _
    _ = A := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [mul_comm A _, ← mul_assoc, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top,one_mul]

/-- Subadditivity for measurable nonnegative inputs. -/
theorem maximal_add (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (x : ℝ) :
    hlMaximal (fun y => f y+g y) x ≤ hlMaximal f x+hlMaximal g x := by
  unfold hlMaximal
  apply sSup_le
  rintro _ ⟨a,b,hab,ha,hb,rfl⟩
  rw [lintegral_add_left hf, mul_add]
  exact add_le_add (le_sSup ⟨a,b,hab,ha,hb,rfl⟩) (le_sSup ⟨a,b,hab,ha,hb,rfl⟩)

/-- Splitting off the bounded part yields the refined distribution
estimate with tail integral rather than the whole L¹ mass. -/
theorem tail_weak (f : ℝ → ℝ≥0∞) (hf : Measurable f) (t : ℝ) (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < hlMaximal f x} ≤
      3 * (ENNReal.ofReal (t/2))⁻¹ * ∫⁻ x in {x | ENNReal.ofReal (t/2) < f x}, f x := by
  classical
  let lam := ENNReal.ofReal (t/2)
  let S := {x | lam < f x}
  let g := S.indicator f
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  have hg : Measurable g := hf.indicator hS
  have hlam : lam ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hlamf : lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf' (x : ℝ) : f x ≤ lam + g x := by
    by_cases hx : x ∈ S
    · simp [g,Set.indicator_of_mem hx]
    · have h : f x ≤ lam := le_of_not_gt hx
      simpa [g,Set.indicator_of_notMem hx] using h
  have hinc : {x | ENNReal.ofReal t < hlMaximal f x} ⊆ {x | lam < hlMaximal g x} := by
    intro x hx
    change ENNReal.ofReal t < hlMaximal f x at hx
    change lam < hlMaximal g x
    by_contra! hbad
    have h := (maximal_mono f (fun y => lam+g y) hf' x).trans
      (maximal_add (fun _ => lam) g measurable_const hg x)
    have hb := h.trans (add_le_add (maximal_bound (fun _ => lam) lam (fun _ => le_rfl) x) hbad)
    have he : lam+lam = ENNReal.ofReal t := by
      dsimp [lam]; rw [← ENNReal.ofReal_add (by linarith : 0 ≤ t/2) (by linarith : 0 ≤ t/2)]
      congr 1; ring
    rw [he] at hb
    exact (not_lt_of_ge hb) hx
  calc
    _ ≤ _ := measure_mono hinc
    _ ≤ 3 * lam⁻¹ * ∫⁻ x, g x := weak11 g lam hlam hlamf
    _ = _ := by rw [show g = S.indicator f from rfl,lintegral_indicator hS]

/-- Distribution integrand arithmetic at positive thresholds. -/
theorem tail_factor (p t : ℝ) (ht : 0 < t) :
    (3 : ℝ≥0∞) * (ENNReal.ofReal (t/2))⁻¹ * ENNReal.ofReal (t^(p-1)) =
      6 * ENNReal.ofReal (t^(p-2)) := by
  have hhalf : 0 < t/2 := by positivity
  have hpow : 0 ≤ t^(p-1) := Real.rpow_nonneg ht.le _
  have hreal : 3 * (t/2)⁻¹ * t^(p-1) = 6*t^(p-2) := by
    have he : t^(p-1) = t^(p-2)*t := by
      calc
        t^(p-1) = t^((p-2)+1) := by congr 1; ring
        _ = t^(p-2)*t := by rw [Real.rpow_add ht,Real.rpow_one]
    rw [he]; field_simp <;> ring
  calc
    _ = ENNReal.ofReal (3 * (t/2)⁻¹ * t^(p-1)) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3*(t/2)⁻¹),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ)), ENNReal.ofReal_inv_of_pos hhalf]
      norm_num
    _ = _ := by rw [hreal,ENNReal.ofReal_mul (by norm_num : 0 ≤ (6:ℝ))]; norm_num

/-- A finite-valued input with bounded maximal function permits the
real-valued layer-cake identity for both the original and density
measures. No weighted maximal theorem is used here. -/
theorem strong_bounded (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) (A : ℝ≥0∞) (hAf : A ≠ ⊤) (hA : ∀ x, f x ≤ A) :
    (∫⁻ x, (hlMaximal f x)^p) ≤
      (ENNReal.ofReal p * 6 * (ENNReal.ofReal (p-1))⁻¹ * (2:ℝ≥0∞)^(p-1)) * ∫⁻ x, (f x)^p := by
  let μ : Measure ℝ := volume.withDensity f
  let F : ℝ → ℝ := fun x => (hlMaximal f x).toReal
  let G : ℝ → ℝ := fun x => 2*(f x).toReal
  have hFtop (x : ℝ) : hlMaximal f x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (maximal_bound f A hA x) (lt_top_iff_ne_top.mpr hAf))
  have hftop (x : ℝ) : f x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hA x) (lt_top_iff_ne_top.mpr hAf))
  have hF : Measurable F := (maximal_measurable f).ennreal_toReal
  have hG : Measurable G := measurable_const.mul hf.ennreal_toReal
  have hFp (x : ℝ) : ENNReal.ofReal (F x^p) = (hlMaximal f x)^p := by
    change ENNReal.ofReal ((hlMaximal f x).toReal^p) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith : 0 ≤ p), ENNReal.ofReal_toReal (hFtop x)]
  have hFlevel (t : ℝ) (ht : 0 < t) : {x | t < F x} = {x | ENNReal.ofReal t < hlMaximal f x} := by
    ext x; change t < (hlMaximal f x).toReal ↔ ENNReal.ofReal t < hlMaximal f x
    calc
      _ ↔ ENNReal.ofReal t < ENNReal.ofReal ((hlMaximal f x).toReal) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).symm
      _ ↔ _ := by rw [ENNReal.ofReal_toReal (hFtop x)]
  have hGlevel (t : ℝ) (ht : 0 < t) : {x | t < G x} = {x | ENNReal.ofReal (t/2) < f x} := by
    ext x; change t < 2*(f x).toReal ↔ ENNReal.ofReal (t/2) < f x
    have h : t < 2*(f x).toReal ↔ t/2 < (f x).toReal := by constructor <;> intro hh <;> linarith
    rw [h]
    calc
      _ ↔ ENNReal.ofReal (t/2) < ENNReal.ofReal ((f x).toReal) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith : 0 ≤ t/2)).symm
      _ ↔ _ := by rw [ENNReal.ofReal_toReal (hftop x)]
  have hdist (t : ℝ) (ht : 0 < t) :
      volume {x | t < F x} * ENNReal.ofReal (t^(p-1)) ≤
        6 * (μ {x | t < G x} * ENNReal.ofReal (t^(p-2))) := by
    rw [hFlevel t ht,hGlevel t ht]
    have hs : MeasurableSet {x | ENNReal.ofReal (t/2) < f x} := measurableSet_lt measurable_const hf
    rw [show μ = volume.withDensity f from rfl,withDensity_apply _ hs]
    calc
      _ ≤ (3*(ENNReal.ofReal (t/2))⁻¹ * ∫⁻ x in {x | ENNReal.ofReal (t/2) < f x}, f x) *
          ENNReal.ofReal (t^(p-1)) := _root_.mul_le_mul_left (tail_weak f hf t ht) _
      _ = _ := by rw [mul_right_comm (3*(ENNReal.ofReal (t/2))⁻¹), ← mul_assoc,
          tail_factor p t ht]; ac_rfl
  have hGcake := lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (f := G) (Filter.Eventually.of_forall (fun x => by dsimp [G]; positivity)) hG.aemeasurable
    (sub_pos.mpr hp)
  have hFcake := lintegral_rpow_eq_lintegral_meas_lt_mul volume
    (f := F) (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) hF.aemeasurable
    (lt_trans zero_lt_one hp)
  have hGint : (∫⁻ t in Ioi (0:ℝ), μ {x | t < G x} * ENNReal.ofReal (t^(p-2))) =
      (ENNReal.ofReal (p-1))⁻¹ * ∫⁻ x, ENNReal.ofReal (G x^(p-1)) ∂μ := by
    have he : p-1-1 = p-2 := by ring
    rw [he] at hGcake
    rw [hGcake,← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)).ne' ENNReal.ofReal_ne_top,one_mul]
  have hpow (x : ℝ) : f x * ENNReal.ofReal (G x^(p-1)) = (2:ℝ≥0∞)^(p-1) * (f x)^p := by
    have he : ENNReal.ofReal (2*(f x).toReal) = 2*f x := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),ENNReal.ofReal_toReal (hftop x)]; norm_num
    change f x * ENNReal.ofReal ((2*(f x).toReal)^(p-1)) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith : 0 ≤ p-1),he,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p-1)]
    calc
      _ = (2:ℝ≥0∞)^(p-1) * ((f x)^(1:ℝ)*(f x)^(p-1)) := by simp [mul_assoc,mul_left_comm,mul_comm]
      _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0 ≤ (1:ℝ)) (by linarith : 0 ≤ p-1)]; congr 2; ring
  calc
    _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0:ℝ), volume {x | t < F x} * ENNReal.ofReal (t^(p-1)) := by
      simpa only [hFp] using hFcake
    _ ≤ ENNReal.ofReal p * (∫⁻ t in Ioi (0:ℝ), 6 * (μ {x | t < G x} * ENNReal.ofReal (t^(p-2)))) := by
      apply _root_.mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hdist t ht
    _ = ENNReal.ofReal p * (6 * ((ENNReal.ofReal (p-1))⁻¹ * ∫⁻ x, ENNReal.ofReal (G x^(p-1)) ∂μ)) := by
      rw [lintegral_const_mul' _ _ (by norm_num : (6:ℝ≥0∞) ≠ ⊤),hGint]
    _ = _ := by
      have hGm : Measurable (fun x => ENNReal.ofReal (G x^(p-1))) :=
        ENNReal.measurable_ofReal.comp (hG.pow_const _)
      rw [show μ = volume.withDensity f from rfl,
        lintegral_withDensity_eq_lintegral_mul volume hf hGm]
      simp only [Pi.mul_apply,hpow]
      rw [lintegral_const_mul _ (hf.pow_const _)]
      ac_rfl

end
end TrilinearHilbert

namespace TrilinearHilbert
open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- The maximal operator commutes with increasing measurable
nonnegative input sequences, by monotone convergence on each interval. -/
theorem maximal_iSup (g : ℕ → ℝ → ℝ≥0∞) (hg : ∀ n, Measurable (g n))
    (hm : Monotone g) (x : ℝ) :
    hlMaximal (fun y => ⨆ n, g n y) x = ⨆ n, hlMaximal (g n) x := by
  apply le_antisymm
  · unfold hlMaximal
    apply sSup_le
    rintro z ⟨a,b,hab,ha,hb,rfl⟩
    rw [lintegral_iSup hg hm, ENNReal.mul_iSup]
    apply iSup_le
    intro n
    have h : (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ y in Icc a b, g n y ≤ hlMaximal (g n) x := by
      unfold hlMaximal
      refine le_sSup ?_
      exact ⟨a,b,hab,ha,hb,rfl⟩
    exact h.trans (le_iSup (fun k => hlMaximal (g k) x) n)
  · apply iSup_le
    intro n
    exact maximal_mono _ _ (fun y => le_iSup (fun k => g k y) n) x

/-- Positive powers commute with suprema in the extended nonnegative reals. -/
theorem rpow_iSup {ι : Type*} (g : ι → ℝ≥0∞) (p : ℝ) (hp : 0 < p) :
    (⨆ i, g i)^p = ⨆ i, (g i)^p := by
  apply le_antisymm
  · let S := ⨆ i, (g i)^p
    have h : (⨆ i, g i) ≤ S^p⁻¹ := by
      apply iSup_le
      intro i
      apply (ENNReal.rpow_le_rpow_iff hp).1
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',ENNReal.rpow_one]
      exact le_iSup (fun j => (g j)^p) i
    have hh := ENNReal.rpow_le_rpow h hp.le
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',ENNReal.rpow_one] at hh
    exact hh
  · exact iSup_le (fun i => ENNReal.rpow_le_rpow (le_iSup g i) hp.le)

/-- The bounded truncations exhaust every extended nonnegative real,
including infinity. -/
theorem trunc_sup (a : ℝ≥0∞) : (⨆ n : ℕ, min a (n:ℝ≥0∞)) = a := by
  apply le_antisymm (iSup_le fun n => min_le_left _ _)
  by_contra! h
  let S := ⨆ n : ℕ, min a (n:ℝ≥0∞)
  have hS : S ≠ ⊤ := ne_of_lt (h.trans_le le_top)
  have hex : ∃ n : ℕ, S < (n:ℝ≥0∞) := by
    obtain ⟨n,hn⟩ := exists_nat_gt S.toReal
    refine ⟨n,?_⟩
    calc
      S = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal hS).symm
      _ < ENNReal.ofReal (n:ℝ) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hn
      _ = (n:ℝ≥0∞) := by simp
  obtain ⟨n,hn⟩ := hex
  exact (not_lt_of_ge (le_iSup (fun k : ℕ => min a (k:ℝ≥0∞)) n)) (lt_min h hn)

/-- Strong power constant, finite for every p>1. -/
def strongMaximalConstant (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal p * 6 * (ENNReal.ofReal (p-1))⁻¹ * (2:ℝ≥0∞)^(p-1)

theorem strong_constant_finite (p : ℝ) (hp : 1 < p) : strongMaximalConstant p < ⊤ := by
  unfold strongMaximalConstant
  apply lt_top_iff_ne_top.mpr
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)).ne'))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith : 0 ≤ p-1) (by norm_num : (2:ℝ≥0∞) ≠ ⊤))

/-- Full strong unweighted scalar power estimate, with no weak-type or
weighted maximal estimate supplied as a theorem parameter. -/
theorem strong_maximal (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, (hlMaximal f x)^p) ≤ strongMaximalConstant p * ∫⁻ x, (f x)^p := by
  let g (n : ℕ) (x : ℝ) := min (f x) (n:ℝ≥0∞)
  have hg (n : ℕ) : Measurable (g n) := hf.min measurable_const
  have hm : Monotone g := fun i j hij x => min_le_min le_rfl (by exact_mod_cast hij)
  have he : f = (fun x => ⨆ n, g n x) := funext (fun x => (trunc_sup (f x)).symm)
  have hmax (x : ℝ) : hlMaximal f x = ⨆ n, hlMaximal (g n) x := by
    conv_lhs => rw [he]
    exact maximal_iSup g hg hm x
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  calc
    _ = ∫⁻ x, ⨆ n, (hlMaximal (g n) x)^p := by
      apply lintegral_congr
      intro x
      rw [hmax x,rpow_iSup _ p hp0]
    _ = ⨆ n, ∫⁻ x, (hlMaximal (g n) x)^p := by
      apply lintegral_iSup
      · intro n; exact (maximal_measurable (g n)).pow_const _
      · intro i j hij x
        exact ENNReal.rpow_le_rpow (maximal_mono _ _ (hm hij) x) hp0.le
    _ ≤ _ := by
      apply iSup_le
      intro n
      calc
        _ ≤ strongMaximalConstant p * ∫⁻ x, (g n x)^p :=
          strong_bounded p hp (g n) (hg n) (n:ℝ≥0∞) (by simp) (fun x => min_le_right _ _)
        _ ≤ _ := _root_.mul_le_mul_right (lintegral_mono (fun x => ENNReal.rpow_le_rpow (min_le_left _ _) hp0.le)) _

end
end TrilinearHilbert

end

/-!
# Rolling energy

Sections 5.5 and 7.4: uniform rolling square budget for actual
nested orthogonal projections on an arbitrary real Hilbert space. The proof charges each elementary energy
increment at most K times,
so the constant is linear in the lag.

## Main declarations

* Results: `shifted_energy`, `lag_energy`, `rolling_projection_energy`, `selected_rolling_energy`, `complex_submodule_rolling`.
-/

namespace TrilinearHilbert
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-- Exact telescoping of shifted elementary energy increments. -/
theorem shifted_energy (E : ℕ → ℝ) (b N : ℕ) :
    (∑ s ∈ Finset.range N, (E (b+s+1)-E (b+s))) = E (b+N)-E b := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show b+(n+1)=b+n+1 by omega]
    ring

/-- Lag-K telescoping on every finite cutoff, with nonnegative bounded
energy. No depth-count loss. -/
theorem lag_energy (E : ℕ → ℝ) (B : ℝ) (h0 : ∀ n, 0 ≤ E n)
    (hB : ∀ n, E n ≤ B) (N K : ℕ) :
    (∑ s ∈ Finset.range N, (E (s+K)-E s)) ≤ (K:ℝ)*B := by
  induction K with
  | zero => simp
  | succ k ih =>
    have he : (∑ s ∈ Finset.range N, (E (s+(k+1))-E s)) =
        (∑ s ∈ Finset.range N, (E (s+k)-E s)) +
          ∑ s ∈ Finset.range N, (E (k+s+1)-E (k+s)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      rw [show s+(k+1) = k+s+1 by omega, show s+k = k+s by omega]
      ring
    rw [he, shifted_energy]
    push_cast
    linarith [hB (k+N), h0 k]

/-- Apply this to the direct-sum projections of inherited partitions. -/
theorem rolling_projection_energy {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (Q : ℕ → X →+ X)
    (hsym : ∀ n u v, ⟪Q n u,v⟫_ℝ = ⟪u,Q n v⟫_ℝ)
    (hid : ∀ n x, Q n (Q n x) = Q n x)
    (hnest : ∀ a b, a ≤ b → ∀ x, Q a (Q b x) = Q a x)
    (x : X) (N K : ℕ) :
    (∑ s ∈ Finset.range N, ‖Q (s+K) x-Q s x‖^2) ≤ (K:ℝ)*‖x‖^2 := by
  have he : ∀ s : ℕ, ‖Q (s+K) x-Q s x‖^2 = ‖Q (s+K) x‖^2-‖Q s x‖^2 :=
    fun s => real_projection_energy Q hsym hid hnest s (s+K) (by omega) x
  simp only [he]
  exact lag_energy (fun n => ‖Q n x‖^2) (‖x‖^2)
    (fun _ => sq_nonneg _) (fun n => real_projection_contract (Q n) (hsym n) (hid n) x) N K

/-- The same conclusion for any selected depths, needed after a cut. The omitted contributions are nonnegative
squared norms. -/
theorem selected_rolling_energy {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (Q : ℕ → X →+ X)
    (hsym : ∀ n u v, ⟪Q n u,v⟫_ℝ = ⟪u,Q n v⟫_ℝ)
    (hid : ∀ n x, Q n (Q n x) = Q n x)
    (hnest : ∀ a b, a ≤ b → ∀ x, Q a (Q b x) = Q a x)
    (x : X) (N K : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range N) :
    (∑ s ∈ S, ‖Q (s+K) x-Q s x‖^2) ≤ (K:ℝ)*‖x‖^2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans
    (rolling_projection_energy Q hsym hid hnest x N K)

/-- Nested complex subspaces, rather than a family of maps
supplied with self-adjointness and idempotence hypotheses. This also applies
to Bochner L² with complex Hilbert values. -/
theorem complex_submodule_rolling {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (V : ℕ → Submodule ℂ X)
    [∀ n, (V n).HasOrthogonalProjection] (hV : Monotone V)
    (x : X) (N K : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range N) :
    (∑ s ∈ S, ‖(V (s+K)).starProjection x-(V s).starProjection x‖^2) ≤ (K:ℝ)*‖x‖^2 := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  apply selected_rolling_energy (fun n => (V n).starProjection.toLinearMap.toAddMonoidHom)
  · intro n u v
    change (inner ℂ ((V n).starProjection u) v).re = (inner ℂ u ((V n).starProjection v)).re
    rw [starProjection_symmetric]
  · intro n u
    exact Submodule.starProjection_eq_self_iff.mpr ((V n).starProjection_apply_mem u)
  · intro a b hab u
    exact starProjection_nested (V a) (V b) (hV hab) u
  · exact hS

end TrilinearHilbert

/-!
# Section 7: elementary bounds for pairs of sides

## Main declarations

* Results: `rolling_stack_increment`, `side_prefix_telescoping`, `select_matched_band`, `three_side_pointwise`, `three_side_square_budget`, `three_side_scaled_budget`, and auxiliary lemmas.
-/

section

/-!
Lemma 4.11 (p.27), second assertion: integrate the product majorant in
pair coordinates. This is an iterated Lebesgue integral bound.
-/
namespace TrilinearHilbert
open MeasureTheory

/-- The two L1 inputs give a factorized bound once in the two independent
progression coordinates. All integrability conditions are explicit. -/
theorem pair_coordinate_L1 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (F : X → Y → ℂ) (a : X → ℝ) (b : Y → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (ha : Integrable a μ) (hb : Integrable b ν)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ y, 0 ≤ b y)
    (hF : ∀ x, Integrable (F x) ν)
    (houter : Integrable (fun x => ∫ y, F x y ∂ν) μ)
    (hbound : ∀ x y, ‖F x y‖ ≤ C*a x*b y) :
    ‖∫ x, (∫ y, F x y ∂ν) ∂μ‖ ≤ C*(∫ x, a x ∂μ)*(∫ y, b y ∂ν) := by
  have hinner (x : X) : ‖∫ y, F x y ∂ν‖ ≤ C*a x*(∫ y, b y ∂ν) := by
    calc
      _ ≤ ∫ y, ‖F x y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (C*a x)*b y ∂ν := integral_mono (hF x).norm
        (hb.const_mul _) (hbound x)
      _ = _ := by rw [integral_const_mul]
  have hB : Integrable (fun x => C*a x*(∫ y, b y ∂ν)) μ :=
    (ha.const_mul C).mul_const _
  calc
    _ ≤ ∫ x, ‖∫ y, F x y ∂ν‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C*a x*(∫ y, b y ∂ν) ∂μ := integral_mono houter.norm hB hinner
    _ = _ := by rw [integral_mul_const, integral_const_mul]

end TrilinearHilbert

end

section

/-!
Lemma 7.4 (pp.60–61): rolling side increment identity and exact
position/band selection by independent sign covariance.
-/
namespace TrilinearHilbert

theorem rolling_stack_increment {X : Type*} [AddCommGroup X]
    (Tr Tt : X →+ X) (Zr Zt Zb : X) :
    Tt (Zt-Zb)-Tr (Zr-Zb) =
      Tt (Zt-Zr)+(Tt (Zr-Zb)-Tr (Zr-Zb)) := by
  simp only [map_sub]
  abel

/-- A finite telescoping identity, valid for arbitrary additive groups. -/
theorem side_prefix_telescoping {X : Type*} [AddCommGroup X]
    (W : ℕ → X) (b n : ℕ) :
    W (b+n) = W b+∑ j ∈ Finset.range n, (W (b+j+1)-W (b+j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show b+(n+1) = b+n+1 from rfl, ← add_assoc (W b), ← ih]
    abel

/-- A selector for independent Rademacher position and band indices. The Kronecker covariance is the result of
sign integration; here its
finite contraction is carried out exactly, including both positions. -/
theorem select_matched_band {I J P : Type*} [Fintype I] [Fintype J] [Fintype P]
    [DecidableEq I] [DecidableEq J] [DecidableEq P]
    (a : I) (b : J) (z : I → J → P → P → ℝ) :
    (∑ i, ∑ j, ∑ p, ∑ q,
      (if i=a then 1 else 0)*(if j=b then 1 else 0)*
      (if p=q then 1 else 0)*z i j p q) = ∑ p, z a b p p := by
  simp [ite_mul, mul_ite]

end TrilinearHilbert

end

section

/-!
Section 10.2, p.91: three square budgets imply powered summability
for p >= 2/3, with no dependence on the number of terms.
-/
namespace TrilinearHilbert

/-- A normalized three-side estimate. The factor 3 in the final sum is
harmless for the paper's polynomial budget. A fourth uniformly bounded
factor may be accounted for separately. -/
theorem three_side_pointwise (a b c p : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1)
    (hp : 2/3 ≤ p) : (a*b*c)^p ≤ a^2+b^2+c^2 := by
  let m := max a (max b c)
  have ham : a ≤ m := le_max_left _ _
  have hbm : b ≤ m := (le_max_left b c).trans (le_max_right a (max b c))
  have hcm : c ≤ m := (le_max_right b c).trans (le_max_right a (max b c))
  have hm : 0 ≤ m := ha.trans ham
  have hm1 : m ≤ 1 := max_le ha1 (max_le hb1 hc1)
  have hp0 : 0 < p := by linarith
  by_cases hz : m = 0
  · have hae : a = 0 := le_antisymm (ham.trans_eq hz) ha
    rw [hae]
    simp [Real.zero_rpow (ne_of_gt hp0)] <;> positivity
  · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hz)
    have hprod : a*b*c ≤ m*m*m := by
      exact mul_le_mul (mul_le_mul ham hbm hb hm) hcm hc (mul_nonneg hm hm)
    have hpow := Real.rpow_le_rpow (mul_nonneg (mul_nonneg ha hb) hc) hprod hp0.le
    have hid : (m*m*m)^p = m^(3*p) := by
      rw [Real.mul_rpow (mul_nonneg hm hm) hm, Real.mul_rpow hm hm,
        ← Real.rpow_add hmpos, ← Real.rpow_add hmpos]
      congr 1 <;> ring
    rw [hid] at hpow
    have he : 0 ≤ 3*p-2 := by linarith
    have hsmall : m^(3*p-2) ≤ 1 := by
      simpa using Real.rpow_le_rpow hm hm1 he
    have hr : m^(3*p) ≤ m^2 := by
      calc
        _ = m^(2:ℝ)*m^(3*p-2) := by rw [← Real.rpow_add hmpos]; congr 1 <;> ring
        _ ≤ m^(2:ℝ)*1 := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hm _)
        _ = m^2 := by rw [mul_one, Real.rpow_two]
    have hs : m^2 ≤ a^2+b^2+c^2 := by
      dsimp [m]
      rcases le_total a (max b c) with h | h
      · rw [max_eq_right h]
        rcases le_total b c with hbc | hbc
        · rw [max_eq_right hbc]; nlinarith [sq_nonneg a, sq_nonneg b]
        · rw [max_eq_left hbc]; nlinarith [sq_nonneg a, sq_nonneg c]
      · rw [max_eq_left h]; nlinarith [sq_nonneg b, sq_nonneg c]
    exact (hpow.trans hr).trans hs

/-- Powered summation with finite square budgets, no bound on
the cardinality of s. Pointwise normalization follows from each budget. -/
theorem three_side_square_budget {I : Type*} (s : Finset I)
    (a b c : I → ℝ) (p : ℝ) (hp : 2/3 ≤ p)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hA : (∑ i ∈ s, (a i)^2) ≤ 1)
    (hB : (∑ i ∈ s, (b i)^2) ≤ 1)
    (hC : (∑ i ∈ s, (c i)^2) ≤ 1) :
    (∑ i ∈ s, (a i*b i*c i)^p) ≤ 3 := by
  classical
  have hnorm (f : I → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
      (hF : (∑ i ∈ s, (f i)^2) ≤ 1) : ∀ i ∈ s, f i ≤ 1 := by
    intro i hi
    have h := (Finset.single_le_sum (fun j _ => sq_nonneg (f j)) hi).trans hF
    nlinarith [hf i hi, sq_nonneg (f i-1)]
  calc
    _ ≤ ∑ i ∈ s, ((a i)^2+(b i)^2+(c i)^2) := Finset.sum_le_sum
      (fun i hi => three_side_pointwise (a i) (b i) (c i) p
        (ha i hi) (hb i hi) (hc i hi) (hnorm a ha hA i hi)
        (hnorm b hb hB i hi) (hnorm c hc hC i hi) hp)
    _ ≤ 3 := by simp only [Finset.sum_add_distrib]; linarith

/-- Rescale arbitrary positive square-size budgets to the normalized
case. The bound is 3*(A B C)^p, with A,B,C the respective L² budgets. The fourth role can be handled by a
pointwise factor before this sum. -/
theorem three_side_scaled_budget {I : Type*} (s : Finset I)
    (a b c : I → ℝ) (A B C p : ℝ) (hp : 2/3 ≤ p)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (ha2 : (∑ i ∈ s, (a i)^2) ≤ A^2)
    (hb2 : (∑ i ∈ s, (b i)^2) ≤ B^2)
    (hc2 : (∑ i ∈ s, (c i)^2) ≤ C^2) :
    (∑ i ∈ s, (a i*b i*c i)^p) ≤ 3*(A*B*C)^p := by
  classical
  have hnorm (f : I → ℝ) (F : ℝ) (hF : 0 < F)
      (hf : (∑ i ∈ s, (f i)^2) ≤ F^2) :
      (∑ i ∈ s, (f i/F)^2) ≤ 1 := by
    simp only [div_pow, ← Finset.sum_div]
    exact (div_le_iff₀ (sq_pos_of_pos hF)).mpr (by simpa using hf)
  have h := three_side_square_budget s (fun i => a i/A)
    (fun i => b i/B) (fun i => c i/C) p hp
    (fun i hi => div_nonneg (ha i hi) hA.le)
    (fun i hi => div_nonneg (hb i hi) hB.le)
    (fun i hi => div_nonneg (hc i hi) hC.le)
    (hnorm a A hA ha2) (hnorm b B hB hb2) (hnorm c C hC hc2)
  have hABC : 0 < A*B*C := mul_pos (mul_pos hA hB) hC
  calc
    _ = (A*B*C)^p * (∑ i ∈ s, ((a i/A)*(b i/B)*(c i/C))^p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hn : 0 ≤ (a i/A)*(b i/B)*(c i/C) :=
        mul_nonneg (mul_nonneg (div_nonneg (ha i hi) hA.le) (div_nonneg (hb i hi) hB.le))
          (div_nonneg (hc i hi) hC.le)
      rw [← Real.mul_rpow hABC.le hn]
      congr 1
      field_simp [hA.ne', hB.ne', hC.ne'] <;> ring
    _ ≤ (A*B*C)^p * 3 := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hABC.le _)
    _ = _ := by ring

end TrilinearHilbert

end

/-!
# Minimum

Proposition 7.5 and Section 10: the original cell minimum is taken
before estimating powered terms. Absolute errors are charged without a
power.

## Main declarations

* Results: `min_add_error`, `min_power`, `min_power_with_error`, `weighted_min_assembly`.
-/

namespace TrilinearHilbert

/-- Split an absolute error off from the minimum, without any power loss. -/
theorem min_add_error (η a b : ℝ) (hb : 0 ≤ b) :
    min η (a+b) ≤ min η a+b := by
  by_cases h : a ≤ η
  · rw [min_eq_right h]
    exact min_le_right _ _
  · rw [min_eq_left (le_of_not_ge h)]
    exact (min_le_left _ _).trans (by linarith)

/-- The exact gain used in Sections 7, 9 and 10. -/
theorem min_power (η a p : ℝ) (hη : 0 < η) (ha : 0 ≤ a)
    (hp : 0 < p) (hp1 : p ≤ 1) :
    min η a ≤ η ^ (1-p) * a ^ p := by
  by_cases h : a ≤ η
  · rw [min_eq_right h]
    by_cases h0 : a = 0
    · subst a; simp [Real.zero_rpow (ne_of_gt hp)]
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
      calc
        a = a ^ (1-p) * a ^ p := by rw [← Real.rpow_add ha']; simp
        _ ≤ η ^ (1-p) * a ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha h (by linarith)) (Real.rpow_nonneg ha _)
  · rw [min_eq_left (le_of_not_ge h)]
    calc
      η = η ^ (1-p) * η ^ p := by rw [← Real.rpow_add hη]; simp
      _ ≤ η ^ (1-p) * a ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hη.le (le_of_not_ge h) hp.le)
          (Real.rpow_nonneg hη.le _)

theorem min_power_with_error (η a b p : ℝ) (hη : 0 < η)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hp1 : p ≤ 1) :
    min η (a+b) ≤ η ^ (1-p) * a ^ p+b :=
  (min_add_error η a b hb).trans (add_le_add_left (min_power η a p hη ha hp hp1) b)

/-- Weighted cell sum, with all group and coupled-band contributions already
combined at each cell. -/
theorem weighted_min_assembly {I : Type*} (s : Finset I)
    (w a b : I → ℝ) (η p : ℝ) (hη : 0 < η) (hp : 0 < p) (hp1 : p ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, w i * min η (a i+b i)) ≤
      η ^ (1-p) * (∑ i ∈ s, w i * a i ^ p) + ∑ i ∈ s, w i * b i := by
  calc
    _ ≤ ∑ i ∈ s, w i * (η ^ (1-p) * a i ^ p+b i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (min_power_with_error η (a i) (b i) p hη (ha i hi) (hb i hi) hp hp1) (hw i hi)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro i hi; ring)

end TrilinearHilbert

/-!
# Chain coloring

Proposition 8.9: construct a rank coloring of linked events from a
bound on the length of directed chains. The graph must be the paper's
persistent PRE-link graph and the chain bound must come from Lemma 8.6.

## Main declarations

* Definitions: `chainColoringChain`, `eventRank`.
* Results: `chain_downward`, `event_rank_bounds`, `event_rank_strict`, `color_energy_sum`, `exact_subtotal_energy`, `linear_side_energy`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

/-- A directed chain of exactly n edges ending at v. -/
def chainColoringChain {E : Type*} (edge : E → E → Prop) : ℕ → E → Prop
  | 0, _ => True
  | n+1, v => ∃ u, edge u v ∧ chainColoringChain edge n u

theorem chain_shorten {E : Type*} (edge : E → E → Prop) (n : ℕ) :
    ∀ v, chainColoringChain edge (n+1) v → chainColoringChain edge n v := by
  induction n with
  | zero => intro v h; trivial
  | succ n ih =>
    intro v h
    rcases h with ⟨u, huv, hu⟩
    exact ⟨u, huv, ih u hu⟩

theorem chain_downward {E : Type*} (edge : E → E → Prop) (a b : ℕ)
    (hab : a ≤ b) (v : E) (h : chainColoringChain edge b v) : chainColoringChain edge a v := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    trivial
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; exact h
    · exact ih (by omega) (chain_shorten edge b v h)

/-- First absent chain length is a positive integer rank bounded by C. -/
noncomputable def eventRank {E : Type*} (edge : E → E → Prop) (C : ℕ)
    (hC : ∀ v, ¬ chainColoringChain edge C v) (v : E) : ℕ := by
  classical
  exact Nat.find (show ∃ n, ¬ chainColoringChain edge n v from ⟨C,hC v⟩)

theorem event_rank_bounds {E : Type*} (edge : E → E → Prop) (C : ℕ)
    (hC : ∀ v, ¬ chainColoringChain edge C v) (v : E) :
    0 < eventRank edge C hC v ∧ eventRank edge C hC v ≤ C := by
  classical
  unfold eventRank
  constructor
  · by_contra! h
    have he : Nat.find (show ∃ n, ¬ chainColoringChain edge n v from ⟨C,hC v⟩) = 0 := by omega
    have hh := Nat.find_spec (show ∃ n, ¬ chainColoringChain edge n v from ⟨C,hC v⟩)
    rw [he] at hh
    exact hh trivial
  · exact Nat.find_min' _ (hC v)

/-- Linked events have distinct ranks, in the directed order. -/
theorem event_rank_strict {E : Type*} (edge : E → E → Prop) (C : ℕ)
    (hC : ∀ v, ¬ chainColoringChain edge C v) (u v : E) (h : edge u v) :
    eventRank edge C hC u < eventRank edge C hC v := by
  classical
  let r := eventRank edge C hC u
  have hr := (event_rank_bounds edge C hC u).1
  have hu : chainColoringChain edge (r-1) u := by
    by_contra hn
    have hmin : r ≤ r-1 := by
      dsimp [r, eventRank]
      exact Nat.find_min' (show ∃ n, ¬ chainColoringChain edge n u from ⟨C,hC u⟩) hn
    omega
  have hv : chainColoringChain edge r v := by
    have he : r = (r-1)+1 := by omega
    rw [he]
    exact ⟨u,h,hu⟩
  by_contra! hle
  have hv' := chain_downward edge (eventRank edge C hC v) r hle v hv
  have hn : ¬ chainColoringChain edge (eventRank edge C hC v) v := by
    unfold eventRank
    exact Nat.find_spec (show ∃ n, ¬ chainColoringChain edge n v from ⟨C,hC v⟩)
  exact hn hv'

/-- Sum color-class energy bounds with no factor depending on the number
of events. Each event belongs to exactly one class. -/
theorem color_energy_sum {E G : Type*} [Fintype E] [Fintype G] [DecidableEq G]
    (color : E → G) (energy : E → ℝ) (B : ℝ)
    (h : ∀ g, (∑ e, if color e = g then energy e else 0) ≤ B) :
    (∑ e, energy e) ≤ (Fintype.card G : ℝ)*B := by
  classical
  calc
    (∑ e, energy e) = ∑ e, ∑ g, if color e = g then energy e else 0 := by simp
    _ = ∑ g, ∑ e, if color e = g then energy e else 0 := Finset.sum_comm
    _ ≤ ∑ _g : G, B := Finset.sum_le_sum (fun g _ => h g)
    _ = _ := by simp

/-- Pass from the event projection outputs to exact coefficient subtotals. -/
theorem exact_subtotal_energy {E X : Type*} [Fintype E]
    [NormedAddCommGroup X] (P T : E → X) (A B : ℝ)
    (hP : (∑ e, ‖P e‖^2) ≤ A)
    (hErr : (∑ e, ‖T e-P e‖^2) ≤ B) :
    (∑ e, ‖T e‖^2) ≤ 2*A+2*B := by
  have hpoint (e : E) : ‖T e‖^2 ≤ 2*‖P e‖^2+2*‖T e-P e‖^2 := by
    have ht : ‖T e‖ ≤ ‖P e‖+‖T e-P e‖ := by
      have he : T e = P e + (T e-P e) := by abel
      calc
        ‖T e‖ = ‖P e+(T e-P e)‖ := congrArg norm he
        _ ≤ _ := norm_add_le _ _
    have hsq : ‖T e‖^2 ≤ (‖P e‖+‖T e-P e‖)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht)
        (add_nonneg (norm_nonneg (T e)) (add_nonneg (norm_nonneg (P e)) (norm_nonneg (T e-P e))))]
    nlinarith [sq_nonneg (‖P e‖-‖T e-P e‖)]
  calc
    _ ≤ ∑ e, (2*‖P e‖^2+2*‖T e-P e‖^2) := Finset.sum_le_sum (fun e _ => hpoint e)
    _ = 2*(∑ e, ‖P e‖^2)+2*(∑ e, ‖T e-P e‖^2) := by simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith

/-- Final aggregation of per-cell almost orthogonality and exact subtotal
energy. The near-orthogonality factor is furnished by the graph estimates. -/
theorem linear_side_energy {J E X : Type*} [Fintype J] [Fintype E]
    [NormedAddCommGroup X] (T : J → E → X) (K A : ℝ)
    (hK : 0 ≤ K)
    (horth : ∀ j, ‖∑ e, T j e‖^2 ≤ K*(∑ e, ‖T j e‖^2))
    (hT : (∑ j, ∑ e, ‖T j e‖^2) ≤ A) :
    (∑ j, ‖∑ e, T j e‖^2) ≤ K*A := by
  calc
    _ ≤ ∑ j, K*(∑ e, ‖T j e‖^2) := Finset.sum_le_sum (fun j _ => horth j)
    _ = K*(∑ j, ∑ e, ‖T j e‖^2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hT hK

end TrilinearHilbert
