/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib

-- the norm of a three-fold curried operator needs a deeper instance search (Mathlib uses the same value)
set_option maxSynthPendingDepth 3

/-!
# The operator and the statement of Theorem 1.1

## Contents

1. §2 — definition of the four-linear local form
2. Section 2: grid cells, admissible kernels and local forms
3. Bounded trilinear extension
4. Theorem 1.1
5. Extension bridge
6. Independent local cancellation for the trilinear Hilbert transform
7. Independent quantitative cancellation at the singularity
8. Uniform control of the symmetrized kernel near t = 0
9. The O(|t|) hypothesis follows from global Lipschitz control
10. Exact Schwartz -> uniform size bridge
11. §1–2: pointwise sign convention for t ↦ -t
12. Algebraic symmetrization of the integrand
13. The sign convention of the truncated operator
14. Truncation sign
15. Schwartz principal value
16. Principal value
17. Schwartz spatial `L1`
18. Schwartz operator
19. Main goal
-/

/-!
# §2 — definition of the four-linear local form

The radius `r` is the interval length and is required to be positive in
applications. For admissible kernels, each progression marginal
must be integrable and vanish; the latter is recorded as a separate Prop.

## Main declarations

* Definitions: `progressionCoordinate`, `fourLinearLocalForm`, `HasZeroProgressionMarginals`, `HasBasicLocalKernelConditions`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory

/-- Four equally spaced progression coordinates, indexed 0,1,2,3. -/
def progressionCoordinate (x t : ℝ) (j : Fin 4) : ℝ :=
  x + (j.val : ℝ) * t

/-- The unnormalized 4-linear local form `H_I(z_0,z_1,z_2,z_3)`,
with `r=|I|` and kernel `w_I` as on page 4 of the paper. -/
def fourLinearLocalForm
    (r : ℝ) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) : ℂ :=
  (r : ℂ)⁻¹ ^ 2 *
    ∫ x : ℝ, ∫ t : ℝ,
      w x t * ∏ j : Fin 4, z j (progressionCoordinate x t j)

/-- Paper §2 admissibility condition (2): every one-point marginal
vanishes. This explicitly includes integrability to avoid vacuous use
of a totalized integral on nonintegrable functions. -/
def HasZeroProgressionMarginals (w : ℝ → ℝ → ℂ) : Prop :=
  ∀ (u : ℝ) (j : Fin 4),
    Integrable (fun t : ℝ => w (u - (j.val : ℝ) * t) t) ∧
      (∫ t : ℝ, w (u - (j.val : ℝ) * t) t) = 0

def HasBasicLocalKernelConditions (r : ℝ) (w : ℝ → ℝ → ℂ) : Prop :=
  0 < r ∧ HasZeroProgressionMarginals w

end TrilinearHilbert

end

/-!
# Section 2: grid cells, admissible kernels and local forms

The dyadic lattices with nested boundaries, the class of admissible kernels, the local norms and the constants
`C_N(q)`.

## Main declarations

* Definitions: `GridLattice`, `GridCell`, `cellLeft`, `cellInterval`, `cellNorm`, `kernelPartial` and others.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory
open scoped ENNReal BigOperators

/-- A dyadic lattice at every integral depth, with nested grid boundaries. -/
structure GridLattice where
  scale : ℤ → ℝ
  offset : ℤ → ℝ
  scale_pos : ∀ n, 0 < scale n
  half_scale : ∀ n, scale (n+1) = scale n / 2
  nested_boundary : ∀ n, ∃ k : ℤ, offset n = offset (n+1) + (k : ℝ) * scale (n+1)

abbrev GridCell := ℤ × ℤ

def cellLeft (L : GridLattice) (I : GridCell) : ℝ :=
  L.offset I.1 + (I.2 : ℝ) * L.scale I.1

def cellInterval (L : GridLattice) (I : GridCell) : Set ℝ :=
  Set.Ico (cellLeft L I) (cellLeft L I + L.scale I.1)

def cellNorm (L : GridLattice) (I : GridCell) (p : ℝ≥0∞) (f : ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm f p ((ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (cellInterval L I))

/-- Mixed partial derivative: x differentiated a times, then t b times. -/
def kernelPartial (a b : ℕ) (w : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  iteratedDeriv b (fun s => iteratedDeriv a (fun u => w u s) x) t

/-- All three admissibility conditions; smoothness is explicitly retained. -/
def AdmissibleKernel (L : GridLattice) (I : GridCell) (c0 C0 : ℝ)
    (w : ℝ → ℝ → ℂ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n (fun z : ℝ × ℝ => w z.1 z.2)) ∧
  (∀ x t, w x t ≠ 0 → ∀ j : Fin 4,
    cellLeft L I + c0 * L.scale I.1 ≤ progressionCoordinate x t j ∧
    progressionCoordinate x t j ≤ cellLeft L I + L.scale I.1 - c0 * L.scale I.1) ∧
  HasZeroProgressionMarginals w ∧
  (∀ (a b : ℕ) (x t : ℝ), ‖kernelPartial a b w x t‖ ≤
    (L.scale I.1)⁻¹ ^ (a+b) * Real.rpow (C0 * ((a : ℝ) + (b : ℝ) + 2))
      (C0 * ((a : ℝ) + (b : ℝ) + 2)))

def absoluteLocalForm (r : ℝ) (w : ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal r)⁻¹ ^ 2 * ∫⁻ z : ℝ × ℝ,
    ENNReal.ofReal (‖w z.1 z.2‖ * ∏ j : Fin 4, ‖f j (progressionCoordinate z.1 z.2 j)‖)

/-- Lemma 2.1 for scalar inputs; proved in `Section02/Lemma2_1.lean`, with the vector-valued version. -/
def Lemma2_1Scalar (c0 C0 : ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (L : GridLattice) (I : GridCell) (w : ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (p : Fin 4 → ℝ≥0∞),
    AdmissibleKernel L I c0 C0 w → (∀ j, 1 ≤ p j) → (∑ j, (p j)⁻¹) ≤ 2 →
    (∀ j, AEStronglyMeasurable (f j) volume) →
    absoluteLocalForm (L.scale I.1) w f ≤ C * ∏ j, cellNorm L I (p j) (f j)

/-- Uncentered maximal operator of the absolute q-power, followed by
its q-th root. -/
def cellMaximal (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ a b : ℝ, a < b ∧ a ≤ x ∧ x ≤ b ∧
    v = ENNReal.rpow ((ENNReal.ofReal (b-a))⁻¹ *
      ∫⁻ y in Set.Icc a b, ENNReal.ofReal (Real.rpow ‖f y‖ q)) (q⁻¹)}

def CellDepthRange (S : Finset GridCell) (N : ℕ) : Prop :=
  ∃ n : ℤ, ∀ I ∈ S, n ≤ I.1 ∧ I.1 < n + (N : ℤ)

def CompactInputs (q : ℝ) (f : Fin 4 → ℝ → ℂ) : Prop :=
  ∀ j, HasCompactSupport (f j) ∧ MemLp (f j) (ENNReal.ofReal q) volume

def localFormSum (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ) : ℝ≥0∞ :=
  ∑ I ∈ S, ENNReal.ofReal (L.scale I.1) *
    ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) f‖

def cellMaximalIntegral (q : ℝ) (f : Fin 4 → ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ∏ j : Fin 4, cellMaximal q (f j) x

/-- The constant `C_N(q)` of p. 4. Its finiteness and the least-bound property are proved in Section02. -/
def localFormConstant (c0 C0 q : ℝ) (N : ℕ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ (L : GridLattice) (S : Finset GridCell)
    (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
    CellDepthRange S N → (∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) →
    CompactInputs q f → localFormSum L S w f ≤ C * cellMaximalIntegral q f}

/-- The statement of Theorem 2.2: the bound does not depend on N. Proved in `Section10/Parameters.lean`. -/
def UniformLocalEstimate (c0 C0 : ℝ) : Prop :=
  ∃ q : ℝ, 2 < q ∧ q < 3 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ N : ℕ, localFormConstant c0 C0 q N ≤ C

/-- Root and ancestor closure on a finite dyadic subtree. -/
def GridRootedTree (L : GridLattice) (T : Finset GridCell) (R : GridCell) : Prop :=
  R ∈ T ∧ (∀ I ∈ T, cellInterval L I ⊆ cellInterval L R) ∧
  (∀ I ∈ T, ∀ J : GridCell, cellInterval L I ⊆ cellInterval L J →
    cellInterval L J ⊆ cellInterval L R → J ∈ T)

/-- The statement of Proposition 2.3, for measurable inputs with normalized local norms on the tree.
Proved in `Section10/Parameters.lean`. -/
def NormalizedAbsorption (c0 C0 : ℝ) : Prop :=
  ∃ q : ℝ, 2 < q ∧ q < 3 ∧ ∃ cmax : ℝ, 0 < cmax ∧
    ∀ c : ℝ, 0 < c → c < cmax → ∃ A : ℝ≥0∞, A < ⊤ ∧
    ∀ (N : ℕ) (L : GridLattice) (T S : Finset GridCell) (R : GridCell)
      (w : GridCell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
      GridRootedTree L T R → S ⊆ T → CellDepthRange S N →
      (∀ I ∈ S, AdmissibleKernel L I c0 C0 (w I)) →
      (∀ j, AEStronglyMeasurable (f j) volume) →
      (∀ I ∈ T, ∀ j, cellNorm L I (ENNReal.ofReal q) (f j) ≤ 1) →
      localFormSum L S w f ≤ (A + ENNReal.ofReal c * localFormConstant c0 C0 q N) *
        ENNReal.ofReal (L.scale R.1)

end TrilinearHilbert

end

/-!
# Bounded trilinear extension

Section 2, page 6: bounded extension by density. We use three successive
linear extensions, with spaces of continuous linear maps as Banach targets.

## Main declarations

* Definitions: `extendFamily`, `boundedTrilinearExtensionThird`, `boundedTrilinearExtensionSecond`, `trilinearExtension`, `BoundedTrilinearExtensionL3`, `BoundedTrilinearExtensionL1` and others.
* Results: `extension_agrees`, `extension_opNorm`, `extension_product_bound`, `bounded_trilinear_extension_extension_unique`, `schwartz_dense`, `L3_extension`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert

section DenseExtension
variable {D A X Y : Type*}
  [AddCommGroup D] [Module ℂ D] [AddCommGroup A] [Module ℂ A]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Extend a linearly parametrized family while preserving its parameter
linearity. The norm estimate is needed only for the original dense data. -/
def extendFamily (e : D →ₗ[ℂ] X) (hd : DenseRange e)
    (F : A →ₗ[ℂ] D →ₗ[ℂ] Y)
    (hb : ∀ a, ∃ C : ℝ, ∀ d, ‖F a d‖ ≤ C * ‖e d‖) :
    A →ₗ[ℂ] (X →L[ℂ] Y) where
  toFun a := (F a).extendOfNorm e
  map_add' a b := by
    obtain ⟨C, hC⟩ := hb (a+b)
    apply LinearMap.extendOfNorm_unique hd C hC
    apply LinearMap.ext
    intro d
    change ((F a).extendOfNorm e) (e d) + ((F b).extendOfNorm e) (e d) = F (a+b) d
    rw [LinearMap.extendOfNorm_eq hd (hb a), LinearMap.extendOfNorm_eq hd (hb b)]
    simp
  map_smul' c a := by
    obtain ⟨C, hC⟩ := hb (c • a)
    apply LinearMap.extendOfNorm_unique hd C hC
    apply LinearMap.ext
    intro d
    change c • (((F a).extendOfNorm e) (e d)) = F (c • a) d
    rw [LinearMap.extendOfNorm_eq hd (hb a)]
    simp

theorem extend_family_agrees (e : D →ₗ[ℂ] X) (hd : DenseRange e)
    (F : A →ₗ[ℂ] D →ₗ[ℂ] Y)
    (hb : ∀ a, ∃ C : ℝ, ∀ d, ‖F a d‖ ≤ C * ‖e d‖) (a : A) (d : D) :
    extendFamily e hd F hb a (e d) = F a d := by
  exact LinearMap.extendOfNorm_eq hd (hb a) d

theorem extend_family_norm (e : D →ₗ[ℂ] X) (hd : DenseRange e)
    (F : A →ₗ[ℂ] D →ₗ[ℂ] Y)
    (hb : ∀ a, ∃ C : ℝ, ∀ d, ‖F a d‖ ≤ C * ‖e d‖)
    (a : A) (C : ℝ) (hC : 0 ≤ C) (h : ∀ d, ‖F a d‖ ≤ C * ‖e d‖) :
    ‖extendFamily e hd F hb a‖ ≤ C := by
  exact LinearMap.opNorm_extendOfNorm_le hd hC h

/-- Continuous maps agreeing on the dense image are equal. -/
theorem dense_clm_ext (e : D →ₗ[ℂ] X) (hd : DenseRange e)
    (F G : X →L[ℂ] Y) (h : ∀ d, F (e d) = G (e d)) : F = G := by
  apply ContinuousLinearMap.ext
  intro x
  exact hd.induction_on x (isClosed_eq F.continuous G.continuous) h

/-- Extension of one linear map with values in a general Banach space. -/
def extendOne (e : D →ₗ[ℂ] X) (F : D →ₗ[ℂ] Y) : X →L[ℂ] Y := F.extendOfNorm e

theorem extendOne_agrees (e : D →ₗ[ℂ] X) (hd : DenseRange e) (F : D →ₗ[ℂ] Y)
    (hb : ∃ C : ℝ, ∀ d, ‖F d‖ ≤ C * ‖e d‖) (d : D) : extendOne e F (e d) = F d :=
  LinearMap.extendOfNorm_eq hd hb d

theorem extendOne_norm (e : D →ₗ[ℂ] X) (hd : DenseRange e) (F : D →ₗ[ℂ] Y)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ d, ‖F d‖ ≤ C * ‖e d‖) : ‖extendOne e F‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le hd hC h

end DenseExtension

section ThreeSlots
variable {D X Y : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

variable (e : D →ₗ[ℂ] X) (hd : DenseRange e)
  (T : D →ₗ[ℂ] D →ₗ[ℂ] D →ₗ[ℂ] Y) (C : ℝ)
  (hC : 0 ≤ C) (hT : ∀ a b c, ‖T a b c‖ ≤ C * ‖e a‖ * ‖e b‖ * ‖e c‖)

/-- Extend the third slot, keeping the first two algebraically linear. -/
def boundedTrilinearExtensionThird : D →ₗ[ℂ] D →ₗ[ℂ] (X →L[ℂ] Y) where
  toFun a := extendFamily e hd (T a) (fun b => ⟨C * ‖e a‖ * ‖e b‖, hT a b⟩)
  map_add' a b := by
    apply LinearMap.ext
    intro d
    apply dense_clm_ext e hd
    intro c
    change extendFamily e hd (T (a+b)) _ d (e c) =
      extendFamily e hd (T a) _ d (e c) + extendFamily e hd (T b) _ d (e c)
    simp only [extend_family_agrees, map_add, LinearMap.add_apply]
  map_smul' r a := by
    apply LinearMap.ext
    intro d
    apply dense_clm_ext e hd
    intro c
    change extendFamily e hd (T (r • a)) _ d (e c) =
      r • extendFamily e hd (T a) _ d (e c)
    simp only [extend_family_agrees, map_smul, LinearMap.smul_apply]

theorem third_agrees (a b c : D) :
    boundedTrilinearExtensionThird e hd T C hT a b (e c) = T a b c := by
  exact extend_family_agrees e hd (T a) (fun b => ⟨C * ‖e a‖ * ‖e b‖, hT a b⟩) b c

include hC in
theorem third_norm (a b : D) :
    ‖boundedTrilinearExtensionThird e hd T C hT a b‖ ≤ C * ‖e a‖ * ‖e b‖ := by
  exact extend_family_norm e hd (T a) (fun b => ⟨C * ‖e a‖ * ‖e b‖, hT a b⟩) b
    (C * ‖e a‖ * ‖e b‖) (by positivity) (hT a b)

/-- Extend the second slot into the complete space of bounded maps. -/
def boundedTrilinearExtensionSecond : D →ₗ[ℂ] (X →L[ℂ] (X →L[ℂ] Y)) :=
  extendFamily e hd (boundedTrilinearExtensionThird e hd T C hT)
    (fun a => ⟨C * ‖e a‖, third_norm e hd T C hC hT a⟩)

theorem second_agrees (a b : D) :
    boundedTrilinearExtensionSecond e hd T C hC hT a (e b) = boundedTrilinearExtensionThird e hd T C hT a b := by
  exact extend_family_agrees e hd _ _ a b

theorem second_norm (a : D) :
    ‖boundedTrilinearExtensionSecond e hd T C hC hT a‖ ≤ C * ‖e a‖ := by
  exact extend_family_norm e hd _ _ a _ (by positivity)
    (third_norm e hd T C hC hT a)

/-- The bounded extension as a curried continuous trilinear operator. -/
def trilinearExtension : X →L[ℂ] (X →L[ℂ] (X →L[ℂ] Y)) :=
  extendOne e (boundedTrilinearExtensionSecond e hd T C hC hT)

theorem extension_agrees (a b c : D) :
    trilinearExtension e hd T C hC hT (e a) (e b) (e c) = T a b c := by
  unfold trilinearExtension
  rw [extendOne_agrees e hd (boundedTrilinearExtensionSecond e hd T C hC hT)
      ⟨C, second_norm e hd T C hC hT⟩ a,
    second_agrees, third_agrees]

theorem extension_opNorm : ‖trilinearExtension e hd T C hC hT‖ ≤ C := by
  exact extendOne_norm e hd (boundedTrilinearExtensionSecond e hd T C hC hT) C hC
    (second_norm e hd T C hC hT)

theorem extension_product_bound (a b c : X) :
    ‖trilinearExtension e hd T C hC hT a b c‖ ≤ C * ‖a‖ * ‖b‖ * ‖c‖ := by
  let S := trilinearExtension e hd T C hC hT
  have h₁ : ‖S a‖ ≤ C * ‖a‖ :=
    (S.le_opNorm a).trans (mul_le_mul_of_nonneg_right (extension_opNorm e hd T C hC hT) (norm_nonneg a))
  have h₂ : ‖S a b‖ ≤ C * ‖a‖ * ‖b‖ :=
    ((S a).le_opNorm b).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg b))
  exact ((S a b).le_opNorm c).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg c))

theorem bounded_trilinear_extension_extension_unique
    (S : X →L[ℂ] (X →L[ℂ] (X →L[ℂ] Y)))
    (hS : ∀ a b c : D, S (e a) (e b) (e c) = T a b c) :
    S = trilinearExtension e hd T C hC hT := by
  apply dense_clm_ext e hd
  intro a
  apply dense_clm_ext e hd
  intro b
  apply dense_clm_ext e hd
  intro c
  exact (hS a b c).trans (extension_agrees e hd T C hC hT a b c).symm

end ThreeSlots

open MeasureTheory
instance fact_one_le_three_ennreal : Fact ((1 : ENNReal) ≤ 3) := ⟨by norm_num⟩

abbrev BoundedTrilinearExtensionL3 := Lp ℂ 3 (volume : Measure ℝ)
abbrev BoundedTrilinearExtensionL1 := Lp ℂ 1 (volume : Measure ℝ)
abbrev SchwartzInput := SchwartzMap ℝ ℂ

noncomputable def schwartzEmbedding : SchwartzInput →ₗ[ℂ] BoundedTrilinearExtensionL3 :=
  (SchwartzMap.toLpCLM ℂ ℂ 3 (volume : Measure ℝ)).toLinearMap

theorem schwartz_dense : DenseRange schwartzEmbedding := by
  exact SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 3)
    (μ := (volume : Measure ℝ)) (by norm_num)

/-- The consequence on p.6: once the Schwartz operator and its bound
are supplied, a unique bounded trilinear L3-to-L1 operator exists. -/
theorem L3_extension
    (T : SchwartzInput →ₗ[ℂ] SchwartzInput →ₗ[ℂ] SchwartzInput →ₗ[ℂ] BoundedTrilinearExtensionL1)
    (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ a b c, ‖T a b c‖ ≤ C * ‖schwartzEmbedding a‖ *
        ‖schwartzEmbedding b‖ * ‖schwartzEmbedding c‖) :
    ∃! S : BoundedTrilinearExtensionL3 →L[ℂ] (BoundedTrilinearExtensionL3 →L[ℂ] (BoundedTrilinearExtensionL3 →L[ℂ] BoundedTrilinearExtensionL1)),
      (∀ a b c, S (schwartzEmbedding a) (schwartzEmbedding b)
        (schwartzEmbedding c) = T a b c) ∧ ‖S‖ ≤ C := by
  refine ⟨trilinearExtension schwartzEmbedding schwartz_dense T C hC hT,
    ⟨extension_agrees _ _ _ _ _ _, extension_opNorm _ _ _ _ _ _⟩, ?_⟩
  intro S hS
  exact bounded_trilinear_extension_extension_unique _ _ _ _ _ _ S hS.1

end TrilinearHilbert

end

/-!
# Theorem 1.1

This is the target from the uploaded October 5, 2026 manuscript, in the
minus-shift convention.

The paper obtains a bound on Schwartz inputs and then a bounded extension
to `L³ × L³ × L³`.

## Main declarations

* Definitions: `truncHilbert`, `Theorem1_1_Goal`.
-/

noncomputable section

namespace TrilinearHilbert

open MeasureTheory Filter Topology

/-- Symmetrically truncated trilinear Hilbert transform with the fixed
slopes `1,2,3` of . -/
def truncHilbert (f : Fin 3 → ℝ → ℂ) (x ε : ℝ) : ℂ :=
  ∫ t in {t : ℝ | ε < |t|},
    (f 0 (x - t) * f 1 (x - 2*t) * f 2 (x - 3*t)) / (t : ℂ)

/-- This is exactly where an independent proof must eventually be supplied. -/
def Theorem1_1_Goal : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : Fin 3 → SchwartzMap ℝ ℂ,
      ∃ Tf : ℝ → ℂ,
        (∀ x : ℝ,
          Tendsto (fun ε : ℝ => truncHilbert (fun i => f i) x ε)
            (𝓝[>] (0 : ℝ)) (𝓝 (Tf x))) ∧
        eLpNorm Tf 1 ≤
          (ENNReal.ofReal C) * ∏ i : Fin 3, eLpNorm (f i) 3

end TrilinearHilbert

end

/-!
# Extension bridge

Combined exact main theorem and Banach-space extension interface.

## Main declarations

* Definitions: `SchwartzOperatorSpec`, `BoundedTrilinearOperator`, `PVRealization`.
* Results: `L1_ofReal_norm`, `L3_ofReal_norm`, `main_and_extension`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory Filter Topology

abbrev SchwartzOperatorSpec := SchwartzInput →ₗ[ℂ] SchwartzInput →ₗ[ℂ] SchwartzInput →ₗ[ℂ] BoundedTrilinearExtensionL1
abbrev BoundedTrilinearOperator := BoundedTrilinearExtensionL3 →L[ℂ] (BoundedTrilinearExtensionL3 →L[ℂ] (BoundedTrilinearExtensionL3 →L[ℂ] BoundedTrilinearExtensionL1))

/-- The original pointwise limits must exist at every x; their a.e. class
must coincide with the output of the algebraic Schwartz operator. -/
def PVRealization (T : SchwartzOperatorSpec) : Prop :=
  ∀ f : Fin 3 → SchwartzInput, ∃ g : ℝ → ℂ,
    (∀ x, Tendsto (fun ε : ℝ => truncHilbert (fun i => f i) x ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (g x))) ∧
    g =ᵐ[(volume : Measure ℝ)] (fun x => T (f 0) (f 1) (f 2) x)

theorem L1_ofReal_norm (g : BoundedTrilinearExtensionL1) :
    ENNReal.ofReal ‖g‖ = eLpNorm (fun x => g x) 1 := by
  rw [Lp.norm_def]
  exact ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)

theorem L3_ofReal_norm (f : SchwartzInput) :
    ENNReal.ofReal ‖schwartzEmbedding f‖ = eLpNorm (fun x => f x) 3 := by
  change ENNReal.ofReal ‖f.toLp 3 (volume : Measure ℝ)‖ = _
  rw [SchwartzMap.norm_toLp]
  exact ENNReal.ofReal_toReal (f.eLpNorm_lt_top (p := 3)).ne

/-- Recover the original statement from a pointwise PV realization and
its norm bound, while simultaneously constructing the unique extension. -/
theorem main_and_extension (T : SchwartzOperatorSpec) (C : ℝ) (hC : 0 ≤ C)
    (hPV : PVRealization T)
    (hT : ∀ a b c, ‖T a b c‖ ≤ C * ‖schwartzEmbedding a‖ *
        ‖schwartzEmbedding b‖ * ‖schwartzEmbedding c‖) :
    Theorem1_1_Goal ∧
    (∃! S : BoundedTrilinearOperator,
      (∀ a b c, S (schwartzEmbedding a) (schwartzEmbedding b)
        (schwartzEmbedding c) = T a b c) ∧ ‖S‖ ≤ C) := by
  refine ⟨?_, L3_extension T C hC hT⟩
  refine ⟨C, hC, ?_⟩
  intro f
  obtain ⟨g, hlim, hae⟩ := hPV f
  refine ⟨g, hlim, ?_⟩
  rw [eLpNorm_congr_ae hae, ← L1_ofReal_norm]
  have h := ENNReal.ofReal_le_ofReal (hT (f 0) (f 1) (f 2))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hC, L3_ofReal_norm, L3_ofReal_norm, L3_ofReal_norm] at h
  simpa [Fin.prod_univ_succ, mul_assoc] using h

end TrilinearHilbert

end

/-!
# Independent local cancellation for the trilinear Hilbert transform

The symmetrized principal value pairs `t` and `-t`. Its numerator is a
THREE-FACTOR DIFFERENCE, and the exact telescoping decomposition below
reduces its control to three first differences of Schwartz inputs.

## Main declarations

* Definitions: `symmetricTripleNumerator`.
* Results: `triple_difference_identity`, `triple_difference_norm_bound`, `symmetricTripleNumerator_at_zero`, `symmetricTripleNumerator_telescope`, `symmetricTripleNumerator_bound`.
-/

namespace TrilinearHilbert

/-- Difference of products, valid over the complex field. -/
theorem triple_difference_identity
    (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ) :
    a₀ * a₁ * a₂ - b₀ * b₁ * b₂ =
      (a₀ - b₀) * a₁ * a₂ +
      b₀ * (a₁ - b₁) * a₂ +
      b₀ * b₁ * (a₂ - b₂) := by
  ring

/-- The three-factor product difference admits a quantitative bound
in terms of the differences of individual factors. -/
theorem triple_difference_norm_bound
    (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ) :
    ‖a₀ * a₁ * a₂ - b₀ * b₁ * b₂‖ ≤
      ‖a₀ - b₀‖ * ‖a₁‖ * ‖a₂‖ +
      ‖b₀‖ * ‖a₁ - b₁‖ * ‖a₂‖ +
      ‖b₀‖ * ‖b₁‖ * ‖a₂ - b₂‖ := by
  rw [triple_difference_identity]
  calc
    ‖(a₀ - b₀) * a₁ * a₂ + b₀ * (a₁ - b₁) * a₂ +
        b₀ * b₁ * (a₂ - b₂)‖ ≤
      ‖(a₀ - b₀) * a₁ * a₂ + b₀ * (a₁ - b₁) * a₂‖ +
        ‖b₀ * b₁ * (a₂ - b₂)‖ := norm_add_le _ _
    _ ≤ (‖(a₀ - b₀) * a₁ * a₂‖ + ‖b₀ * (a₁ - b₁) * a₂‖) +
        ‖b₀ * b₁ * (a₂ - b₂)‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ = ‖a₀ - b₀‖ * ‖a₁‖ * ‖a₂‖ +
          ‖b₀‖ * ‖a₁ - b₁‖ * ‖a₂‖ +
          ‖b₀‖ * ‖b₁‖ * ‖a₂ - b₂‖ := by
      simp only [norm_mul]

/-- Numerator after pairing the two sides of a symmetric singular integral. There is no division by `t` here, so
the expression is defined at zero. -/
def symmetricTripleNumerator
    (f : Fin 3 → ℝ → ℂ) (x t : ℝ) : ℂ :=
  f 0 (x - t) * f 1 (x - 2 * t) * f 2 (x - 3 * t) -
  f 0 (x + t) * f 1 (x + 2 * t) * f 2 (x + 3 * t)

/-- Exact cancellation at the singular point, with no hypotheses on `f`. -/
theorem symmetricTripleNumerator_at_zero
    (f : Fin 3 → ℝ → ℂ) (x : ℝ) :
    symmetricTripleNumerator f x 0 = 0 := by
  simp [symmetricTripleNumerator]

/-- Splitting the symmetrized numerator into three first differences. -/
theorem symmetricTripleNumerator_telescope
    (f : Fin 3 → ℝ → ℂ) (x t : ℝ) :
    symmetricTripleNumerator f x t =
      (f 0 (x - t) - f 0 (x + t)) *
        f 1 (x - 2 * t) * f 2 (x - 3 * t) +
      f 0 (x + t) * (f 1 (x - 2 * t) - f 1 (x + 2 * t)) *
        f 2 (x - 3 * t) +
      f 0 (x + t) * f 1 (x + 2 * t) *
        (f 2 (x - 3 * t) - f 2 (x + 3 * t)) := by
  unfold symmetricTripleNumerator
  ring

/-- Quantitative numerator estimate. Applying the mean-value inequality
to the three differences gives the local `O(|t|)` cancellation needed
for principal-value convergence of Schwartz inputs. -/
theorem symmetricTripleNumerator_bound
    (f : Fin 3 → ℝ → ℂ) (x t : ℝ) :
    ‖symmetricTripleNumerator f x t‖ ≤
      ‖f 0 (x - t) - f 0 (x + t)‖ *
        ‖f 1 (x - 2 * t)‖ * ‖f 2 (x - 3 * t)‖ +
      ‖f 0 (x + t)‖ *
        ‖f 1 (x - 2 * t) - f 1 (x + 2 * t)‖ *
        ‖f 2 (x - 3 * t)‖ +
      ‖f 0 (x + t)‖ * ‖f 1 (x + 2 * t)‖ *
        ‖f 2 (x - 3 * t) - f 2 (x + 3 * t)‖ := by
  unfold symmetricTripleNumerator
  exact triple_difference_norm_bound
    (f 0 (x - t)) (f 1 (x - 2 * t)) (f 2 (x - 3 * t))
    (f 0 (x + t)) (f 1 (x + 2 * t)) (f 2 (x + 3 * t))

end TrilinearHilbert

/-!
# Independent quantitative cancellation at the singularity

This formalizes the *local estimate* behind the principal-value existence
argument in §2 of the manuscript. Given explicit local bounds on the three
factors and their first differences, the symmetric numerator is O(|t|).

## Main declarations

* Results: `triple_difference_common_majorant`, `symmetric_numerator_linear_bound`.
-/

namespace TrilinearHilbert

/-- A general three-factor difference estimate under a common size bound
and (possibly distinct) moduli for the individual differences. -/
theorem triple_difference_common_majorant
    (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ)
    (M d₀ d₁ d₂ : ℝ)
    (hM : 0 ≤ M) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (ha₁ : ‖a₁‖ ≤ M) (ha₂ : ‖a₂‖ ≤ M)
    (hb₀ : ‖b₀‖ ≤ M) (hb₁ : ‖b₁‖ ≤ M)
    (h₀ : ‖a₀ - b₀‖ ≤ d₀)
    (h₁ : ‖a₁ - b₁‖ ≤ d₁)
    (h₂ : ‖a₂ - b₂‖ ≤ d₂) :
    ‖a₀ * a₁ * a₂ - b₀ * b₁ * b₂‖ ≤ (d₀ + d₁ + d₂) * M ^ 2 := by
  calc
    ‖a₀ * a₁ * a₂ - b₀ * b₁ * b₂‖ ≤
        ‖a₀ - b₀‖ * ‖a₁‖ * ‖a₂‖ +
        ‖b₀‖ * ‖a₁ - b₁‖ * ‖a₂‖ +
        ‖b₀‖ * ‖b₁‖ * ‖a₂ - b₂‖ :=
      triple_difference_norm_bound a₀ a₁ a₂ b₀ b₁ b₂
    _ ≤ d₀ * M * M + M * d₁ * M + M * M * d₂ := by
      gcongr <;> assumption
    _ = (d₀ + d₁ + d₂) * M ^ 2 := by ring

/-- Explicit local linear cancellation for the symmetric trilinear
numerator at any `x,t`, assuming factor bounds and linear first differences. -/
theorem symmetric_numerator_linear_bound
    (f : Fin 3 → ℝ → ℂ) (x t : ℝ)
    (M L₀ L₁ L₂ : ℝ)
    (hM : 0 ≤ M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (ha₁ : ‖f 1 (x - 2 * t)‖ ≤ M)
    (ha₂ : ‖f 2 (x - 3 * t)‖ ≤ M)
    (hb₀ : ‖f 0 (x + t)‖ ≤ M)
    (hb₁ : ‖f 1 (x + 2 * t)‖ ≤ M)
    (h₀ : ‖f 0 (x - t) - f 0 (x + t)‖ ≤ L₀ * |t|)
    (h₁ : ‖f 1 (x - 2 * t) - f 1 (x + 2 * t)‖ ≤ L₁ * |t|)
    (h₂ : ‖f 2 (x - 3 * t) - f 2 (x + 3 * t)‖ ≤ L₂ * |t|) :
    ‖symmetricTripleNumerator f x t‖ ≤
      (L₀ + L₁ + L₂) * M ^ 2 * |t| := by
  unfold symmetricTripleNumerator
  have h := triple_difference_common_majorant
    (f 0 (x - t)) (f 1 (x - 2 * t)) (f 2 (x - 3 * t))
    (f 0 (x + t)) (f 1 (x + 2 * t)) (f 2 (x + 3 * t))
    M (L₀ * |t|) (L₁ * |t|) (L₂ * |t|)
    hM (mul_nonneg hL₀ (abs_nonneg t))
    (mul_nonneg hL₁ (abs_nonneg t))
    (mul_nonneg hL₂ (abs_nonneg t))
    ha₁ ha₂ hb₀ hb₁ h₀ h₁ h₂
  calc
    _ ≤ (L₀ * |t| + L₁ * |t| + L₂ * |t|) * M ^ 2 := h
    _ = (L₀ + L₁ + L₂) * M ^ 2 * |t| := by ring

end TrilinearHilbert

/-!
# Uniform control of the symmetrized kernel near t = 0

After pairing the positive and negative halves of the principal value,
its integrand is the quotient of `symmetricTripleNumerator` by `t`.

## Main declarations

* Definitions: `pairedHilbertKernel`.
* Results: `pairedHilbertKernel_zero`, `quotient_bounded_of_linear_vanishing`, `quotient_bounded_at_zero_of_linear_vanishing`, `pairedHilbertKernel_bound`.
-/

namespace TrilinearHilbert

noncomputable section

/-- The paired kernel, with the totalized convention at `t = 0`. -/
def pairedHilbertKernel (f : Fin 3 → ℝ → ℂ) (x t : ℝ) : ℂ :=
  symmetricTripleNumerator f x t / (t : ℂ)

/-- At the singular point the paired kernel is assigned the value zero. -/
theorem pairedHilbertKernel_zero (f : Fin 3 → ℝ → ℂ) (x : ℝ) :
    pairedHilbertKernel f x 0 = 0 := by
  simp [pairedHilbertKernel, symmetricTripleNumerator_at_zero]

/-- A general quotient principle: O(|t|) cancellation removes the 1/t
singularity pointwise, for every nonzero real `t`. -/
theorem quotient_bounded_of_linear_vanishing
    (g : ℝ → ℂ) (B t : ℝ) (ht : t ≠ 0)
    (hbound : ‖g t‖ ≤ B * |t|) :
    ‖g t / (t : ℂ)‖ ≤ B := by
  have habs : 0 < |t| := abs_pos.mpr ht
  have hquot : ‖g t‖ / |t| ≤ B :=
    (div_le_iff₀ habs).2 hbound
  simpa only [norm_div, Complex.norm_real, Real.norm_eq_abs] using hquot

/-- A global version, including the value at zero. -/
theorem quotient_bounded_at_zero_of_linear_vanishing
    (g : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hzero : g 0 = 0)
    (hbound : ∀ t : ℝ, ‖g t‖ ≤ B * |t|) :
    ∀ t : ℝ, ‖g t / (t : ℂ)‖ ≤ B := by
  intro t
  by_cases ht : t = 0
  · subst t
    simp [hzero, hB]
  · exact quotient_bounded_of_linear_vanishing g B t ht (hbound t)

/-- Exact application to the trilinear symmetrized kernel under the
explicit local size and difference hypotheses of the preceding module. -/
theorem pairedHilbertKernel_bound
    (f : Fin 3 → ℝ → ℂ) (x t : ℝ)
    (M L₀ L₁ L₂ : ℝ)
    (hM : 0 ≤ M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (ha₁ : ‖f 1 (x - 2 * t)‖ ≤ M)
    (ha₂ : ‖f 2 (x - 3 * t)‖ ≤ M)
    (hb₀ : ‖f 0 (x + t)‖ ≤ M)
    (hb₁ : ‖f 1 (x + 2 * t)‖ ≤ M)
    (h₀ : ‖f 0 (x - t) - f 0 (x + t)‖ ≤ L₀ * |t|)
    (h₁ : ‖f 1 (x - 2 * t) - f 1 (x + 2 * t)‖ ≤ L₁ * |t|)
    (h₂ : ‖f 2 (x - 3 * t) - f 2 (x + 3 * t)‖ ≤ L₂ * |t|) :
    ‖pairedHilbertKernel f x t‖ ≤ (L₀ + L₁ + L₂) * M ^ 2 := by
  let B : ℝ := (L₀ + L₁ + L₂) * M ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  by_cases ht : t = 0
  · subst t
    simpa only [pairedHilbertKernel_zero, norm_zero] using hB
  · have hnumerator :
        ‖symmetricTripleNumerator f x t‖ ≤ B * |t| := by
        simpa [B, mul_assoc] using
          (symmetric_numerator_linear_bound f x t M L₀ L₁ L₂
            hM hL₀ hL₁ hL₂ ha₁ ha₂ hb₀ hb₁ h₀ h₁ h₂)
    exact quotient_bounded_of_linear_vanishing
      (symmetricTripleNumerator f x) B t ht hnumerator

end
end TrilinearHilbert

/-!
# The O(|t|) hypothesis follows from global Lipschitz control

For a Schwartz input the factorwise Lipschitz and uniform-size bounds
follow from elementary differentiation and decay.

It is independent of the external trilinear-HT formalization.

## Main declarations

* Results: `paired_kernel_bound_of_global_lipschitz`.
-/

namespace TrilinearHilbert

noncomputable section

/-- The argument difference at slope 1 has absolute value `2*|t|`. -/
private theorem abs_shift_one (x t : ℝ) :
    |(x - t) - (x + t)| = 2 * |t| := by
  have h : (x - t) - (x + t) = -(2 * t) := by ring
  rw [h, abs_neg, abs_mul]
  norm_num

/-- Corresponding shift difference for slope 2. -/
private theorem abs_shift_two (x t : ℝ) :
    |(x - 2*t) - (x + 2*t)| = 4 * |t| := by
  have h : (x - 2*t) - (x + 2*t) = -(4 * t) := by ring
  rw [h, abs_neg, abs_mul]
  norm_num

/-- Corresponding shift difference for slope 3. -/
private theorem abs_shift_three (x t : ℝ) :
    |(x - 3*t) - (x + 3*t)| = 6 * |t| := by
  have h : (x - 3*t) - (x + 3*t) = -(6 * t) := by ring
  rw [h, abs_neg, abs_mul]
  norm_num

/-- A uniform estimate on the *paired* singular kernel, deduced from
bounded, globally Lipschitz factors. -/
theorem paired_kernel_bound_of_global_lipschitz
    (f : Fin 3 → ℝ → ℂ) (x t : ℝ)
    (M K₀ K₁ K₂ : ℝ)
    (hM : 0 ≤ M) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hsize : ∀ (i : Fin 3) (y : ℝ), ‖f i y‖ ≤ M)
    (hLip₀ : ∀ (y z : ℝ), ‖f 0 y - f 0 z‖ ≤ K₀ * |y - z|)
    (hLip₁ : ∀ (y z : ℝ), ‖f 1 y - f 1 z‖ ≤ K₁ * |y - z|)
    (hLip₂ : ∀ (y z : ℝ), ‖f 2 y - f 2 z‖ ≤ K₂ * |y - z|) :
    ‖pairedHilbertKernel f x t‖ ≤ (2*K₀ + 4*K₁ + 6*K₂) * M^2 := by
  have h₀ : ‖f 0 (x-t) - f 0 (x+t)‖ ≤ (2*K₀) * |t| := by
    calc
      _ ≤ K₀ * |(x-t) - (x+t)| := hLip₀ _ _
      _ = (2*K₀) * |t| := by rw [abs_shift_one]; ring
  have h₁ : ‖f 1 (x-2*t) - f 1 (x+2*t)‖ ≤ (4*K₁) * |t| := by
    calc
      _ ≤ K₁ * |(x-2*t) - (x+2*t)| := hLip₁ _ _
      _ = (4*K₁) * |t| := by rw [abs_shift_two]; ring
  have h₂ : ‖f 2 (x-3*t) - f 2 (x+3*t)‖ ≤ (6*K₂) * |t| := by
    calc
      _ ≤ K₂ * |(x-3*t) - (x+3*t)| := hLip₂ _ _
      _ = (6*K₂) * |t| := by rw [abs_shift_three]; ring
  exact pairedHilbertKernel_bound f x t M
    (2*K₀) (4*K₁) (6*K₂) hM
    (mul_nonneg (by norm_num) hK₀)
    (mul_nonneg (by norm_num) hK₁)
    (mul_nonneg (by norm_num) hK₂)
    (hsize 1 _) (hsize 2 _) (hsize 0 _) (hsize 1 _)
    h₀ h₁ h₂

end
end TrilinearHilbert

/-!
# Exact Schwartz -> uniform size bridge

Mathlib already provides seminorm bounds for Schwartz functions. This
module records the elementary three-input consequence used in the
principal-value numerator estimate.

## Main declarations

* Definitions: `tripleSchwartzSize`.
* Results: `schwartz_value_bounded_by_seminorm`, `tripleSchwartzSize_bound`, `tripleSchwartzSize_nonneg`, `schwartz_first_iterated_derivative_bound`, `paired_kernel_bound_for_schwartz_of_lipschitz`.
-/

namespace TrilinearHilbert

noncomputable section

/-- The zeroth Schwartz seminorm bounds each pointwise norm. -/
theorem schwartz_value_bounded_by_seminorm
    (g : SchwartzMap ℝ ℂ) (y : ℝ) :
    ‖g y‖ ≤ (SchwartzMap.seminorm ℝ 0 0) g := by
  exact SchwartzMap.norm_le_seminorm ℝ g y

/-- A single nonnegative size budget for three Schwartz inputs. -/
def tripleSchwartzSize (f : Fin 3 → SchwartzMap ℝ ℂ) : ℝ :=
  (SchwartzMap.seminorm ℝ 0 0) (f 0) +
  (SchwartzMap.seminorm ℝ 0 0) (f 1) +
  (SchwartzMap.seminorm ℝ 0 0) (f 2)

/-- Every factor is bounded by the same explicit three-input budget. -/
theorem tripleSchwartzSize_bound
    (f : Fin 3 → SchwartzMap ℝ ℂ) (i : Fin 3) (y : ℝ) :
    ‖f i y‖ ≤ tripleSchwartzSize f := by
  have h₀ := schwartz_value_bounded_by_seminorm (f 0) y
  have h₁ := schwartz_value_bounded_by_seminorm (f 1) y
  have h₂ := schwartz_value_bounded_by_seminorm (f 2) y
  have hn₀ : 0 ≤ (SchwartzMap.seminorm ℝ 0 0) (f 0) :=
    (norm_nonneg (f 0 y)).trans h₀
  have hn₁ : 0 ≤ (SchwartzMap.seminorm ℝ 0 0) (f 1) :=
    (norm_nonneg (f 1 y)).trans h₁
  have hn₂ : 0 ≤ (SchwartzMap.seminorm ℝ 0 0) (f 2) :=
    (norm_nonneg (f 2 y)).trans h₂
  fin_cases i <;> dsimp [tripleSchwartzSize] <;> linarith

/-- The common size budget is nonnegative. -/
theorem tripleSchwartzSize_nonneg (f : Fin 3 → SchwartzMap ℝ ℂ) :
    0 ≤ tripleSchwartzSize f := by
  have h := tripleSchwartzSize_bound f 0 0
  exact (norm_nonneg ((f 0) 0)).trans h

/-- Upper bound on all first derivatives is already available as a
Mathlib Schwartz seminorm. The mean-value/Lipschitz transfer is still
an independent lemma to be supplied. -/
theorem schwartz_first_iterated_derivative_bound
    (g : SchwartzMap ℝ ℂ) (y : ℝ) :
    ‖iteratedFDeriv ℝ 1 (g : ℝ → ℂ) y‖ ≤
      (SchwartzMap.seminorm ℝ 0 1) g := by
  exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g 1 y

/-- An exact bridge from Schwartz inputs to the bounded paired
kernel, assuming the stated global Lipschitz estimates. The remaining
Schwartz derivative -> Lipschitz implication is kept explicit rather than
claimed to have been proved here. -/
theorem paired_kernel_bound_for_schwartz_of_lipschitz
    (f : Fin 3 → SchwartzMap ℝ ℂ) (x t : ℝ)
    (K₀ K₁ K₂ : ℝ)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hLip₀ : ∀ (y z : ℝ), ‖f 0 y - f 0 z‖ ≤ K₀ * |y - z|)
    (hLip₁ : ∀ (y z : ℝ), ‖f 1 y - f 1 z‖ ≤ K₁ * |y - z|)
    (hLip₂ : ∀ (y z : ℝ), ‖f 2 y - f 2 z‖ ≤ K₂ * |y - z|) :
    ‖pairedHilbertKernel (fun i y => f i y) x t‖ ≤
       (2*K₀ + 4*K₁ + 6*K₂) * (tripleSchwartzSize f)^2 := by
  exact paired_kernel_bound_of_global_lipschitz
    (fun i y => f i y) x t (tripleSchwartzSize f)
    K₀ K₁ K₂ (tripleSchwartzSize_nonneg f) hK₀ hK₁ hK₂
    (fun i y => tripleSchwartzSize_bound f i y)
    hLip₀ hLip₁ hLip₂

end
end TrilinearHilbert

/-!
# §1–2: pointwise sign convention for t ↦ -t

The PDF defines its transform using `x-t,x-2t,x-3t`; parts of its proof
use the plus progression. The kernel changes by a global minus sign
under `t ↦ -t`. This part establishes the *pointwise algebraic identity*.

## Main declarations

* Definitions: `kernelMinus`, `kernelPlus`.
* Results: `kernel_reversal`.
-/

namespace TrilinearHilbert

noncomputable section

/-- The minus-shift kernel with a denominator `t`. -/
def kernelMinus (f : Fin 3 → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (f 0 (x-t) * f 1 (x-2*t) * f 2 (x-3*t)) / (t : ℂ)

/-- The plus-shift kernel with a denominator `t`. -/
def kernelPlus (f : Fin 3 → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (f 0 (x+t) * f 1 (x+2*t) * f 2 (x+3*t)) / (t : ℂ)

/-- Exact algebraic identity after reversing the integration parameter. At the integral level this must be
combined with measure invariance. -/
theorem kernel_reversal (f : Fin 3 → ℝ → ℂ) (x t : ℝ) :
    kernelMinus f x (-t) = -kernelPlus f x t := by
  have h0 : x - -t = x + t := by ring
  have h1 : x - 2*(-t) = x + 2*t := by ring
  have h2 : x - 3*(-t) = x + 3*t := by ring
  simp [kernelMinus, kernelPlus, h0, h1, h2, div_neg]

end
end TrilinearHilbert

/-!
# Algebraic symmetrization of the integrand

Unlike a principal-value theorem, these are identities of scalar kernels.

## Main declarations

* Results: `symmetric_kernel_pair`.
-/

namespace TrilinearHilbert

/-- Pairing `t` and `-t` removes the odd denominator and yields the
correct difference of two threefold shifted products. This is a pointwise
identity, valid even at `t=0` under Lean's total-field division. -/
theorem symmetric_kernel_pair (f : Fin 3 → ℝ → ℂ) (x t : ℝ) :
    kernelMinus f x t + kernelMinus f x (-t) =
      (f 0 (x-t) * f 1 (x-2*t) * f 2 (x-3*t) -
       f 0 (x+t) * f 1 (x+2*t) * f 2 (x+3*t)) / (t : ℂ) := by
  rw [kernel_reversal]
  simp only [kernelMinus, kernelPlus]
  ring

end TrilinearHilbert

/-!
# The sign convention of the truncated operator

The paper uses x-t, x-2t, x-3t. Changing t to -t changes the sign because 1/t is
odd. This part states the two conventions as propositions; the change of variables is
proved in `Statement/Theorem1_1.lean`.

## Main declarations

* Definitions: `plusTruncHilbert`, `TruncationSignBridge_Goal`, `PlusShiftSchwartzBound_Goal`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory Filter Topology

def plusTruncHilbert (f : Fin 3 → ℝ → ℂ) (x ε : ℝ) : ℂ :=
  ∫ t in {t : ℝ | ε < |t|},
    (∏ i : Fin 3, f i (x + ((i.val + 1 : ℕ) : ℝ) * t)) / (t : ℂ)

/-- Pending analytic change-of-variable theorem. Exact sign, common
cutoff, and Schwartz inputs are part of the statement. No Lean proof is supplied for this proposition. -/
def TruncationSignBridge_Goal : Prop :=
  ∀ (f : Fin 3 → SchwartzMap ℝ ℂ) (x ε : ℝ),
    0 < ε →
      truncHilbert (fun i => f i) x ε =
        -(plusTruncHilbert (fun i => f i) x ε)

/-- The plus-shift principal-value target, separately from the minus
shift `Theorem1_1_Goal` used by the local project. -/
def PlusShiftSchwartzBound_Goal : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : Fin 3 → SchwartzMap ℝ ℂ,
      eLpNorm
          (fun x : ℝ => limUnder (𝓝[>] (0 : ℝ))
            (plusTruncHilbert (fun i => f i) x)) 1 ≤
        (ENNReal.ofReal C) * ∏ i : Fin 3, eLpNorm (f i) 3

end TrilinearHilbert

end

/-!
# Truncation sign

The integration domain `{t | ε < |t|}` is invariant under `t ↦ -t`. We use negation-invariance of Lebesgue
measure and integration of indicators
in order to obtain a precise equality of Bochner integrals.

## Main declarations

* Results: `truncated_kernel_integral_sign`, `three_factor_prod`, `truncationSignBridge`.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory Filter Topology

private def truncationSet (ε : ℝ) : Set ℝ := {t : ℝ | ε < |t|}

private theorem truncationSet_measurable (ε : ℝ) :
    MeasurableSet (truncationSet ε) := by
  have hm : Measurable (fun t : ℝ => |t|) := measurable_id.abs
  exact measurableSet_Ioi.preimage hm

private theorem truncationSet_neg_iff (ε t : ℝ) :
    (-t ∈ truncationSet ε ↔ t ∈ truncationSet ε) := by
  simp [truncationSet]

theorem truncated_kernel_integral_sign (f : Fin 3 → ℝ → ℂ)
    (x ε : ℝ) :
    (∫ t in truncationSet ε, kernelMinus f x t) =
      -(∫ t in truncationSet ε, kernelPlus f x t) := by
  let s := truncationSet ε
  have hs : MeasurableSet s := truncationSet_measurable ε
  have hindicator (t : ℝ) :
      s.indicator (kernelMinus f x) (-t) =
        -(s.indicator (kernelPlus f x) t) := by
    by_cases ht : t ∈ s
    · have hneg : -t ∈ s := (truncationSet_neg_iff ε t).2 ht
      simp [Set.indicator_of_mem, ht, hneg, kernel_reversal]
    · have hneg : -t ∉ s := by
        intro hn
        exact ht ((truncationSet_neg_iff ε t).1 hn)
      simp [Set.indicator_of_notMem, ht, hneg]
  calc
    (∫ t in s, kernelMinus f x t) =
        ∫ t : ℝ, s.indicator (kernelMinus f x) t :=
          (integral_indicator hs).symm
    _ = ∫ t : ℝ, s.indicator (kernelMinus f x) (-t) := by
          symm
          exact integral_neg_eq_self (s.indicator (kernelMinus f x)) volume
    _ = ∫ t : ℝ, -(s.indicator (kernelPlus f x) t) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hindicator
    _ = -(∫ t : ℝ, s.indicator (kernelPlus f x) t) := integral_neg _
    _ = -(∫ t in s, kernelPlus f x t) := by rw [integral_indicator hs]

/-- The explicit three-factor product is the same as the Fin 3 product
used by the published plus-shift operator. -/
theorem three_factor_prod (g : Fin 3 → ℂ) :
    (∏ i : Fin 3, g i) = g 0 * g 1 * g 2 := by
  simp [Fin.prod_univ_succ, mul_assoc]

/-- The exact sign conversion for the two truncated operators present
in the repository. This is the first analytic bridge toward Theorem 1.1. -/
theorem truncationSignBridge (f : Fin 3 → ℝ → ℂ) (x ε : ℝ) :
    truncHilbert f x ε = -(plusTruncHilbert f x ε) := by
  have hminus : truncHilbert f x ε =
      ∫ t in truncationSet ε, kernelMinus f x t := by
    rfl
  have hplus : plusTruncHilbert f x ε =
      ∫ t in truncationSet ε, kernelPlus f x t := by
    unfold plusTruncHilbert kernelPlus
    apply setIntegral_congr_fun (truncationSet_measurable ε)
    intro t _
    simp only [three_factor_prod]
    norm_num
  rw [hminus, hplus]
  exact truncated_kernel_integral_sign f x ε

end TrilinearHilbert

end

/-!
# Schwartz principal value

Concrete paired principal-value integral for Schwartz data.

## Main declarations

* Definitions: `SchwartzFn`, `principalValue`.
* Results: `shift_integrable`, `shift_minus_integrable`, `kernel_cut_integrable`, `paired_integrable`, `cut_pair_identity`, `pv_tendsto`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory Filter Topology Set

abbrev SchwartzFn := SchwartzMap ℝ ℂ

theorem schwartz_lipschitz (f : SchwartzFn) (y z : ℝ) :
    ‖f y - f z‖ ≤ (SchwartzMap.seminorm ℝ 0 1) f * |y-z| := by
  have h (x : ℝ) : ‖deriv (f : ℝ → ℂ) x‖ ≤ (SchwartzMap.seminorm ℝ 0 1) f := by
    simpa [iteratedDeriv_one] using SchwartzMap.le_seminorm' ℝ 0 1 f x
  simpa [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (f := (f : ℝ → ℂ))
      (s := Set.univ) (fun x _ => f.differentiableAt) (fun x _ => h x)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ z) (mem_univ y))

theorem paired_uniform (f : Fin 3 → SchwartzFn) (x t : ℝ) :
    ‖pairedHilbertKernel (fun i => f i) x t‖ ≤
      (2*(SchwartzMap.seminorm ℝ 0 1) (f 0) +
       4*(SchwartzMap.seminorm ℝ 0 1) (f 1) +
       6*(SchwartzMap.seminorm ℝ 0 1) (f 2)) * (tripleSchwartzSize f)^2 := by
  apply paired_kernel_bound_for_schwartz_of_lipschitz f x t
    ((SchwartzMap.seminorm ℝ 0 1) (f 0))
    ((SchwartzMap.seminorm ℝ 0 1) (f 1))
    ((SchwartzMap.seminorm ℝ 0 1) (f 2))
  · exact (norm_nonneg _).trans (schwartz_first_iterated_derivative_bound _ 0)
  · exact (norm_nonneg _).trans (schwartz_first_iterated_derivative_bound _ 0)
  · exact (norm_nonneg _).trans (schwartz_first_iterated_derivative_bound _ 0)
  · exact schwartz_lipschitz (f 0)
  · exact schwartz_lipschitz (f 1)
  · exact schwartz_lipschitz (f 2)

theorem kernel_measurable (f : Fin 3 → SchwartzFn) (x : ℝ) :
    Measurable (kernelMinus (fun i => f i) x) := by
  unfold kernelMinus
  fun_prop

theorem paired_measurable (f : Fin 3 → SchwartzFn) (x : ℝ) :
    Measurable (pairedHilbertKernel (fun i => f i) x) := by
  unfold pairedHilbertKernel symmetricTripleNumerator
  fun_prop

theorem shift_integrable (f : SchwartzFn) (x : ℝ) :
    Integrable (fun t : ℝ => f (x+t)) := by
  exact (measurePreserving_add_left volume x).integrable_comp_of_integrable f.integrable

theorem shift_minus_integrable (f : SchwartzFn) (x : ℝ) :
    Integrable (fun t : ℝ => f (x-t)) := by
  simpa [sub_eq_add_neg, Function.comp_def] using (shift_integrable f x).comp_neg

/-- Away from zero only one integrable factor and two uniform bounds are needed. -/
theorem kernel_cut_integrable (f : Fin 3 → SchwartzFn) (x ε : ℝ) (hε : 0 < ε) :
    Integrable ({t : ℝ | ε < |t|}.indicator (kernelMinus (fun i => f i) x)) := by
  let M := tripleSchwartzSize f
  have hM : 0 ≤ M := tripleSchwartzSize_nonneg f
  have hm : MeasurableSet {t : ℝ | ε < |t|} := measurableSet_Ioi.preimage measurable_id.abs
  have hi : Integrable (fun t : ℝ => (M^2 / ε) * ‖f 0 (x-t)‖) :=
    (shift_minus_integrable (f 0) x).norm.const_mul _
  apply hi.mono' ((kernel_measurable f x).indicator hm).aestronglyMeasurable
  filter_upwards [] with t
  by_cases ht : ε < |t|
  · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | ε < |t|} from ht)]
    simp only [kernelMinus, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have htpos : 0 < |t| := hε.trans ht
    have h1 := tripleSchwartzSize_bound f 1 (x-2*t)
    have h2 := tripleSchwartzSize_bound f 2 (x-3*t)
    calc
      _ ≤ (‖f 0 (x-t)‖ * M * M) / |t| := by gcongr
      _ ≤ (‖f 0 (x-t)‖ * M * M) / ε := by gcongr
      _ = (M^2 / ε) * ‖f 0 (x-t)‖ := by ring
  · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε < |t|} from ht), norm_zero]
    positivity

/-- On the whole real line the paired kernel has a bounded local part and
an integrable tail. The choice of value at t=0 is irrelevant to integration. -/
theorem paired_integrable (f : Fin 3 → SchwartzFn) (x : ℝ) :
    Integrable (pairedHilbertKernel (fun i => f i) x) := by
  let K := kernelMinus (fun i => f i) x
  let s : Set ℝ := {t : ℝ | (1 : ℝ) < |t|}
  let Kc := s.indicator K
  have hk : Integrable Kc := kernel_cut_integrable f x 1 (by norm_num)
  have htail : Integrable (s.indicator (pairedHilbertKernel (fun i => f i) x)) := by
    have heq : s.indicator (pairedHilbertKernel (fun i => f i) x) =
        fun t => Kc t + Kc (-t) := by
      funext t
      by_cases ht : t ∈ s
      · have hn : -t ∈ s := by simpa [s] using ht
        simp only [Kc, Set.indicator_of_mem ht, Set.indicator_of_mem hn]
        exact (symmetric_kernel_pair (fun i => f i) x t).symm
      · have hn : -t ∉ s := by simpa [s] using ht
        simp [Kc, Set.indicator_of_notMem ht, Set.indicator_of_notMem hn]
    rw [heq]
    exact hk.add hk.comp_neg
  have hs : MeasurableSet s := measurableSet_Ioi.preimage measurable_id.abs
  have hsmall : IntegrableOn (pairedHilbertKernel (fun i => f i) x) sᶜ := by
    have heq : sᶜ = Icc (-1 : ℝ) 1 := by
      ext t
      simp [s, abs_le]
    rw [heq]
    apply IntegrableOn.of_bound (by simp) (paired_measurable f x).aestronglyMeasurable
    exact Filter.Eventually.of_forall (paired_uniform f x)
  have hl := hsmall.integrable_indicator hs.compl
  have heq : (fun t => s.indicator (pairedHilbertKernel (fun i => f i) x) t +
       sᶜ.indicator (pairedHilbertKernel (fun i => f i) x) t) = pairedHilbertKernel (fun i => f i) x := by
    funext t
    by_cases ht : t ∈ s <;> simp [Set.indicator, ht]
  rw [← heq]
  exact htail.add hl

/-- The integral of the paired kernel on the whole line counts both halves,
so the exact PV has the factor 1/2. -/
def principalValue (f : Fin 3 → SchwartzFn) (x : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * ∫ t : ℝ, pairedHilbertKernel (fun i => f i) x t

theorem cut_pair_identity (f : Fin 3 → SchwartzFn) (x ε : ℝ) (hε : 0 < ε) :
    truncHilbert (fun i => f i) x ε = (2 : ℂ)⁻¹ *
      ∫ t : ℝ, {t : ℝ | ε < |t|}.indicator (pairedHilbertKernel (fun i => f i) x) t := by
  let s : Set ℝ := {t : ℝ | ε < |t|}
  let K := s.indicator (kernelMinus (fun i => f i) x)
  have hi : Integrable K := kernel_cut_integrable f x ε hε
  have hs : MeasurableSet s := measurableSet_Ioi.preimage measurable_id.abs
  have heq : s.indicator (pairedHilbertKernel (fun i => f i) x) = fun t => K t + K (-t) := by
    funext t
    by_cases ht : t ∈ s
    · have hn : -t ∈ s := by simpa [s] using ht
      simp only [K, Set.indicator_of_mem ht, Set.indicator_of_mem hn]
      exact (symmetric_kernel_pair (fun i => f i) x t).symm
    · have hn : -t ∉ s := by simpa [s] using ht
      simp [K, Set.indicator_of_notMem ht, Set.indicator_of_notMem hn]
  change (∫ t in s, kernelMinus (fun i => f i) x t) = (2 : ℂ)⁻¹ *
    ∫ t, s.indicator (pairedHilbertKernel (fun i => f i) x) t
  rw [← integral_indicator hs, heq, integral_add hi hi.comp_neg, integral_neg_eq_self K volume]
  change (∫ t, K t) = _
  ring

/-- Pointwise PV existence for every x, without the main uniform estimate. -/
theorem pv_tendsto (f : Fin 3 → SchwartzFn) (x : ℝ) :
    Tendsto (fun ε : ℝ => truncHilbert (fun i => f i) x ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (principalValue f x)) := by
  let F := pairedHilbertKernel (fun i => f i) x
  have hF : Integrable F := paired_integrable f x
  have hlim : Tendsto (fun ε : ℝ => ∫ t : ℝ, {t : ℝ | ε < |t|}.indicator F t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t, F t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖F t‖)
    · exact Filter.Eventually.of_forall (fun ε => (hF.indicator
        (measurableSet_Ioi.preimage measurable_id.abs)).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall (fun ε => Filter.Eventually.of_forall (fun t => by
        by_cases ht : ε < |t| <;> simp [Set.indicator, ht]))
    · exact hF.norm
    · apply Filter.Eventually.of_forall
      intro t
      by_cases ht : t = 0
      · subst t
        simp [F, pairedHilbertKernel_zero, Set.indicator]
      · have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < |t| :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (abs_pos.mpr ht))
        apply tendsto_const_nhds.congr'
        filter_upwards [hev] with ε hε
        simp [Set.indicator, hε]
  apply ((tendsto_const_nhds (x := (2 : ℂ)⁻¹)).mul hlim).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cut_pair_identity f x ε hε).symm

end TrilinearHilbert

end

/-!
# Principal value

Concrete pointwise trilinearity and the L¹ realization bridge.

## Main declarations

* Definitions: `pvPair`, `pvT`, `pointwiseOperator`, `pvToL1`.
* Results: `pair_add_3`, `T_add_3`, `pair_smul_3`, `T_smul_3`, `L1_ae`, `main_from_concrete_bound`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory Filter Topology

def pvPair (a b c : SchwartzFn) (x t : ℝ) : ℂ :=
  pairedHilbertKernel (fun i => (![a,b,c] : Fin 3 → SchwartzFn) i) x t

def pvT (a b c : SchwartzFn) (x : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * ∫ t : ℝ, pvPair a b c x t

theorem pair_integrable (a b c : SchwartzFn) (x : ℝ) :
    Integrable (pvPair a b c x) := by
  exact paired_integrable (![a,b,c]) x

theorem T_pv (f : Fin 3 → SchwartzFn) (x : ℝ) :
    Tendsto (fun ε : ℝ => truncHilbert (fun i => f i) x ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (pvT (f 0) (f 1) (f 2) x)) := by
  have heq : (![f 0, f 1, f 2] : Fin 3 → SchwartzFn) = f := by
    funext i
    fin_cases i <;> simp
  simpa [pvT, pvPair, principalValue, heq] using pv_tendsto f x

theorem pair_add_1 (a b c d : SchwartzFn) (x t : ℝ) :
    pvPair (a+d) b c x t = pvPair a b c x t + pvPair d b c x t := by
  simp [pvPair, pairedHilbertKernel, symmetricTripleNumerator, smul_eq_mul] <;> ring

theorem T_add_1 (a b c d : SchwartzFn) (x : ℝ) :
    pvT (a+d) b c x = pvT a b c x + pvT d b c x := by
  unfold pvT
  simp_rw [pair_add_1]
  rw [integral_add (pair_integrable a b c x) (pair_integrable d b c x)]
  ring

theorem pair_smul_1 (a b c : SchwartzFn) (r : ℂ) (x t : ℝ) :
    pvPair (r • a) b c x t = r • pvPair a b c x t := by
  simp [pvPair, pairedHilbertKernel, symmetricTripleNumerator, smul_eq_mul] <;> ring

theorem T_smul_1 (a b c : SchwartzFn) (r : ℂ) (x : ℝ) :
    pvT (r • a) b c x = r • pvT a b c x := by
  unfold pvT
  simp_rw [pair_smul_1]
  rw [integral_smul]
  simp [smul_eq_mul] <;> ring

theorem pair_add_2 (a b c d : SchwartzFn) (x t : ℝ) :
    pvPair a (b+d) c x t = pvPair a b c x t + pvPair a d c x t := by
  simp [pvPair, pairedHilbertKernel, symmetricTripleNumerator, smul_eq_mul] <;> ring

theorem T_add_2 (a b c d : SchwartzFn) (x : ℝ) :
    pvT a (b+d) c x = pvT a b c x + pvT a d c x := by
  unfold pvT
  simp_rw [pair_add_2]
  rw [integral_add (pair_integrable a b c x) (pair_integrable a d c x)]
  ring

theorem pair_smul_2 (a b c : SchwartzFn) (r : ℂ) (x t : ℝ) :
    pvPair a (r • b) c x t = r • pvPair a b c x t := by
  simp [pvPair, pairedHilbertKernel, symmetricTripleNumerator, smul_eq_mul] <;> ring

theorem T_smul_2 (a b c : SchwartzFn) (r : ℂ) (x : ℝ) :
    pvT a (r • b) c x = r • pvT a b c x := by
  unfold pvT
  simp_rw [pair_smul_2]
  rw [integral_smul]
  simp [smul_eq_mul] <;> ring

theorem pair_add_3 (a b c d : SchwartzFn) (x t : ℝ) :
    pvPair a b (c+d) x t = pvPair a b c x t + pvPair a b d x t := by
  simp [pvPair, pairedHilbertKernel, symmetricTripleNumerator, smul_eq_mul] <;> ring

theorem T_add_3 (a b c d : SchwartzFn) (x : ℝ) :
    pvT a b (c+d) x = pvT a b c x + pvT a b d x := by
  unfold pvT
  simp_rw [pair_add_3]
  rw [integral_add (pair_integrable a b c x) (pair_integrable a b d x)]
  ring

theorem pair_smul_3 (a b c : SchwartzFn) (r : ℂ) (x t : ℝ) :
    pvPair a b (r • c) x t = r • pvPair a b c x t := by
  simp [pvPair, pairedHilbertKernel, symmetricTripleNumerator, smul_eq_mul] <;> ring

theorem T_smul_3 (a b c : SchwartzFn) (r : ℂ) (x : ℝ) :
    pvT a b (r • c) x = r • pvT a b c x := by
  unfold pvT
  simp_rw [pair_smul_3]
  rw [integral_smul]
  simp [smul_eq_mul] <;> ring

/-- Pointwise function-valued curried trilinear map. -/
def pointwiseOperator : SchwartzFn →ₗ[ℂ] SchwartzFn →ₗ[ℂ] SchwartzFn →ₗ[ℂ] (ℝ → ℂ) where
  toFun a := {
    toFun b := {
      toFun c := pvT a b c
      map_add' c d := by funext x; exact T_add_3 a b c d x
      map_smul' r c := by funext x; exact T_smul_3 a b c r x }
    map_add' b d := by ext c x; exact T_add_2 a b c d x
    map_smul' r b := by ext c x; exact T_smul_2 a b c r x }
  map_add' a d := by ext b c x; exact T_add_1 a b c d x
  map_smul' r a := by ext b c x; exact T_smul_1 a b c r x

/-- A concrete L¹ element, once spatial integrability of the PV is known. -/
def pvToL1 (a b c : SchwartzFn) (h : MemLp (pvT a b c) 1 volume) : BoundedTrilinearExtensionL1 :=
  h.toLp (pvT a b c)

theorem L1_ae (a b c : SchwartzFn) (h : MemLp (pvT a b c) 1 volume) :
    (fun x => pvToL1 a b c h x) =ᵐ[volume] pvT a b c := by
  exact MemLp.coeFn_toLp _

/-- The uniform analytic bound now only needs to be proved for the concrete
paired integral. -/
theorem main_from_concrete_bound (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ f : Fin 3 → SchwartzFn,
      eLpNorm (principalValue f) 1 ≤ ENNReal.ofReal C * ∏ i : Fin 3, eLpNorm (f i) 3) :
    Theorem1_1_Goal := by
  exact ⟨C, hC, fun f => ⟨principalValue f, pv_tendsto f, h f⟩⟩

end TrilinearHilbert

end

/-!
# Schwartz spatial `L1`

Ordinary Schwartz L¹ existence via a separable integrable majorant. This proof uses Schwartz seminorms of
orders 0, 1, 2, 4.

## Main declarations

* Results: `near_pair_majorant`, `far_single_majorant`, `joint_majorant`, `joint_integrable`, `pv_spatial_integrable`, `T_memLp`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory

private def W (x : ℝ) : ℝ := 1+x^2
private theorem Wpos (x : ℝ) : 0 < W x := by unfold W; positivity
private theorem Wnonneg (x : ℝ) : 0 ≤ W x := (Wpos x).le

/-- Shifted arguments on the near strip have comparable spatial weights. -/
theorem near_weight (x t d : ℝ) (ht : |t| ≤ 1) (hd : |d| ≤ 3) :
    W x * W t ≤ 40 * W (x+d) := by
  have ht2 : t^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hd2 : d^2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg d]
  have hx : x^2 ≤ 2*(x+d)^2+2*d^2 := by nlinarith [sq_nonneg (x+2*d)]
  calc
    _ ≤ W x * 2 :=
      mul_le_mul_of_nonneg_left (by unfold W; linarith) (Wnonneg x)
    _ ≤ 40 * W (x+d) := by unfold W; nlinarith [sq_nonneg (x+d)]

/-- Two distinct progression coordinates control both spatial variables. -/
theorem far_weight (x t : ℝ) :
    W x * W t ≤ 16 * W (x-t)^2 * W (x-2*t)^2 := by
  let u := x-t
  let v := x-2*t
  have hx : x = 2*u-v := by dsimp [u,v]; ring
  have ht : t = u-v := by dsimp [u,v]; ring
  have hu : 1+x^2 ≤ 8*(1+u^2)*(1+v^2) := by
    have h : x^2 ≤ 8*u^2+2*v^2 := by rw [hx]; nlinarith [sq_nonneg (2*u+v)]
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  have hv : 1+t^2 ≤ 2*(1+u^2)*(1+v^2) := by
    have h : t^2 ≤ 2*u^2+2*v^2 := by rw [ht]; nlinarith [sq_nonneg (u+v)]
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  change W x * W t ≤ 16 * W u^2 * W v^2
  calc
    _ ≤ (8*W u*W v)*(2*W u*W v) := by
      apply mul_le_mul hu hv (Wnonneg t)
      exact mul_nonneg (mul_nonneg (by norm_num) (Wnonneg u)) (Wnonneg v)
    _ = _ := by ring

/-- Common size budget for ordinary Schwartz seminorms. -/
private def schwartzSpatialL1Budget (f : Fin 3 → SchwartzFn) : ℝ :=
  ∑ i : Fin 3, ((SchwartzMap.seminorm ℝ 0 0) (f i) +
    (SchwartzMap.seminorm ℝ 0 1) (f i) +
    2*(SchwartzMap.seminorm ℝ 2 0) (f i) + (SchwartzMap.seminorm ℝ 4 0) (f i))

private theorem budget_terms (f : Fin 3 → SchwartzFn) (i : Fin 3) :
    (SchwartzMap.seminorm ℝ 0 0) (f i) + (SchwartzMap.seminorm ℝ 0 1) (f i) +
      2*(SchwartzMap.seminorm ℝ 2 0) (f i) + (SchwartzMap.seminorm ℝ 4 0) (f i)
      ≤ schwartzSpatialL1Budget f := by
  unfold schwartzSpatialL1Budget
  apply Finset.single_le_sum (f := fun i => (SchwartzMap.seminorm ℝ 0 0) (f i) +
    (SchwartzMap.seminorm ℝ 0 1) (f i) + 2*(SchwartzMap.seminorm ℝ 2 0) (f i) +
      (SchwartzMap.seminorm ℝ 4 0) (f i)) (fun j _ => ?_) (Finset.mem_univ i)
  positivity

private theorem decay4 (f : Fin 3 → SchwartzFn) (i : Fin 3) (y : ℝ) :
    W y ^ 2 * ‖f i y‖ ≤ schwartzSpatialL1Budget f := by
  have h0 := SchwartzMap.norm_le_seminorm ℝ (f i) y
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ (f i) 2 y
  have h4 := SchwartzMap.norm_pow_mul_le_seminorm ℝ (f i) 4 y
  have h1 : 0 ≤ (SchwartzMap.seminorm ℝ 0 1) (f i) := by positivity
  rw [Real.norm_eq_abs, sq_abs] at h2
  have hp4 : |y|^4 = y^4 := by
    calc
      _ = (|y|^2)^2 := by ring
      _ = _ := by rw [sq_abs] <;> ring
  rw [Real.norm_eq_abs, hp4] at h4
  unfold W
  calc
    _ = ‖f i y‖ + 2*(y^2*‖f i y‖) + y^4*‖f i y‖ := by ring
    _ ≤ _ := by linarith [budget_terms f i]

private theorem decay2 (f : Fin 3 → SchwartzFn) (i : Fin 3) (y : ℝ) :
    W y * ‖f i y‖ ≤ schwartzSpatialL1Budget f := by
  apply le_trans _ (decay4 f i y)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold W
  nlinarith [sq_nonneg y, sq_nonneg (y^2)]

private theorem schwartz_spatial_l1_size (f : Fin 3 → SchwartzFn) (i : Fin 3) (y : ℝ) :
    ‖f i y‖ ≤ schwartzSpatialL1Budget f := by
  apply le_trans _ (decay2 f i y)
  unfold W
  nlinarith [mul_nonneg (sq_nonneg y) (norm_nonneg (f i y))]

private theorem Bnonneg (f : Fin 3 → SchwartzFn) : 0 ≤ schwartzSpatialL1Budget f :=
  (norm_nonneg (f 0 0)).trans (schwartz_spatial_l1_size f 0 0)

private theorem lip_budget (f : Fin 3 → SchwartzFn) (i : Fin 3) (y z : ℝ) :
    ‖f i y-f i z‖ ≤ schwartzSpatialL1Budget f * |y-z| := by
  apply (schwartz_lipschitz (f i) y z).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h0 : 0 ≤ (SchwartzMap.seminorm ℝ 0 0) (f i) := by positivity
  have h2 : 0 ≤ (SchwartzMap.seminorm ℝ 2 0) (f i) := by positivity
  have h4 : 0 ≤ (SchwartzMap.seminorm ℝ 4 0) (f i) := by positivity
  linarith [budget_terms f i]

private theorem weighted_factor (f : Fin 3 → SchwartzFn) (i : Fin 3)
    (x t d : ℝ) (ht : |t| ≤ 1) (hd : |d| ≤ 3) :
    (W x * W t) * ‖f i (x+d)‖ ≤ 40 * schwartzSpatialL1Budget f := by
  calc
    _ ≤ (40*W (x+d))*‖f i (x+d)‖ :=
      mul_le_mul_of_nonneg_right (near_weight x t d ht hd) (norm_nonneg _)
    _ = 40*(W (x+d)*‖f i (x+d)‖) := by ring
    _ ≤ _ := by gcongr <;> exact decay2 f i (x+d)

/-- Near the singularity, place the spatial weight on a non-differenced
factor in each of the three telescoping terms. -/
theorem near_pair_majorant (f : Fin 3 → SchwartzFn) (x t : ℝ) (ht : |t| ≤ 1) :
    W x * W t * ‖pairedHilbertKernel (fun i => f i) x t‖ ≤ 480*schwartzSpatialL1Budget f^3 := by
  let M := schwartzSpatialL1Budget f
  let V := W x * W t
  have hM : 0 ≤ M := Bnonneg f
  have hV : 0 ≤ V := mul_nonneg (Wnonneg _) (Wnonneg _)
  by_cases hz : t = 0
  · simp [hz, pairedHilbertKernel_zero] <;> positivity
  have htp : 0 < |t| := abs_pos.mpr hz
  have h1 : ‖f 0 (x-t)-f 0 (x+t)‖ ≤ 2*M*|t| := by
    apply (lip_budget f 0 _ _).trans
    rw [show x-t-(x+t) = -(2*t) by ring, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    change M*(2*|t|) ≤ 2*M*|t|
    exact le_of_eq (by ring)
  have h2 : ‖f 1 (x-2*t)-f 1 (x+2*t)‖ ≤ 4*M*|t| := by
    apply (lip_budget f 1 _ _).trans
    rw [show x-2*t-(x+2*t) = -(4*t) by ring, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    change M*(4*|t|) ≤ 4*M*|t|
    exact le_of_eq (by ring)
  have h3 : ‖f 2 (x-3*t)-f 2 (x+3*t)‖ ≤ 6*M*|t| := by
    apply (lip_budget f 2 _ _).trans
    rw [show x-3*t-(x+3*t) = -(6*t) by ring, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    change M*(6*|t|) ≤ 6*M*|t|
    exact le_of_eq (by ring)
  have hw2 : V*‖f 2 (x-3*t)‖ ≤ 40*M := by
    simpa [V, sub_eq_add_neg] using weighted_factor f 2 x t (-(3*t)) ht (by rw [abs_neg, abs_mul]; norm_num <;> linarith)
  have hw0 : V*‖f 0 (x+t)‖ ≤ 40*M :=
    weighted_factor f 0 x t t ht (ht.trans (by norm_num))
  have hn := triple_difference_norm_bound
    (f 0 (x-t)) (f 1 (x-2*t)) (f 2 (x-3*t))
    (f 0 (x+t)) (f 1 (x+2*t)) (f 2 (x+3*t))
  have ha : V * ‖f 0 (x-t)-f 0 (x+t)‖ * ‖f 1 (x-2*t)‖ * ‖f 2 (x-3*t)‖ ≤ (2*M*|t|)*M*(40*M) := by
    calc
      _ = ‖f 0 (x-t)-f 0 (x+t)‖ * ‖f 1 (x-2*t)‖ * (V*‖f 2 (x-3*t)‖) := by ring
      _ ≤ _ := by gcongr <;> first | assumption | exact schwartz_spatial_l1_size f 1 _
  have hb : V * ‖f 0 (x+t)‖ * ‖f 1 (x-2*t)-f 1 (x+2*t)‖ * ‖f 2 (x-3*t)‖ ≤ (40*M)*(4*M*|t|)*M := by
    gcongr <;> first | assumption | exact schwartz_spatial_l1_size f 2 _
  have hc : V * ‖f 0 (x+t)‖ * ‖f 1 (x+2*t)‖ * ‖f 2 (x-3*t)-f 2 (x+3*t)‖ ≤ (40*M)*M*(6*M*|t|) := by
    gcongr <;> first | assumption | exact schwartz_spatial_l1_size f 1 _
  have hnum : V * ‖symmetricTripleNumerator (fun i => f i) x t‖ ≤ 480*M^3*|t| := by
    unfold symmetricTripleNumerator
    have hh := mul_le_mul_of_nonneg_left hn hV
    linarith only [hh, ha, hb, hc, show (2*M*|t|)*M*(40*M) + (40*M)*(4*M*|t|)*M + (40*M)*M*(6*M*|t|) = 480*M^3*|t| by ring]
  change V * ‖pairedHilbertKernel (fun i => f i) x t‖ ≤ 480*M^3
  rw [pairedHilbertKernel, norm_div, Complex.norm_real, Real.norm_eq_abs, ← mul_div_assoc]
  exact (div_le_iff₀ htp).2 hnum

/-- Far from t=0, two rapid-decay factors give a joint integrable weight. -/
theorem far_single_majorant (f : Fin 3 → SchwartzFn) (x t : ℝ) (ht : 1 ≤ |t|) :
    W x * W t * ‖kernelMinus (fun i => f i) x t‖ ≤ 16*schwartzSpatialL1Budget f^3 := by
  let M := schwartzSpatialL1Budget f
  have hM : 0 ≤ M := Bnonneg f
  have hpos : 0 < |t| := lt_of_lt_of_le (by norm_num) ht
  simp only [kernelMinus, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hd : (‖f 0 (x-t)‖*‖f 1 (x-2*t)‖*‖f 2 (x-3*t)‖)/|t| ≤
      ‖f 0 (x-t)‖*‖f 1 (x-2*t)‖*‖f 2 (x-3*t)‖ := by
    apply (div_le_iff₀ hpos).2
    exact le_mul_of_one_le_right (by positivity) ht
  calc
    _ ≤ W x * W t * (‖f 0 (x-t)‖*‖f 1 (x-2*t)‖*‖f 2 (x-3*t)‖) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg (Wnonneg x) (Wnonneg t))
    _ ≤ (16*W (x-t)^2*W (x-2*t)^2) * (‖f 0 (x-t)‖*‖f 1 (x-2*t)‖*‖f 2 (x-3*t)‖) :=
      mul_le_mul_of_nonneg_right (far_weight x t) (by positivity)
    _ = 16*(W (x-t)^2*‖f 0 (x-t)‖)*(W (x-2*t)^2*‖f 1 (x-2*t)‖)*‖f 2 (x-3*t)‖ := by ring
    _ ≤ 16*M*M*M := by gcongr <;> first | exact decay4 f _ _ | exact schwartz_spatial_l1_size f _ _
    _ = _ := by ring

/-- The single global majorant is independent of x and t except for the
separable integrable weights. -/
theorem joint_majorant (f : Fin 3 → SchwartzFn) (x t : ℝ) :
    ‖pairedHilbertKernel (fun i => f i) x t‖ ≤ (480*schwartzSpatialL1Budget f^3) * ((W x)⁻¹*(W t)⁻¹) := by
  have hW : 0 < W x * W t := mul_pos (Wpos x) (Wpos t)
  have hM := Bnonneg f
  have h : W x*W t*‖pairedHilbertKernel (fun i => f i) x t‖ ≤ 480*schwartzSpatialL1Budget f^3 := by
    by_cases ht : |t| ≤ 1
    · exact near_pair_majorant f x t ht
    · have ha := far_single_majorant f x t (le_of_lt (lt_of_not_ge ht))
      have hb := far_single_majorant f x (-t) (by simpa using le_of_lt (lt_of_not_ge ht))
      have hw : W (-t) = W t := by unfold W; ring
      rw [hw] at hb
      rw [show pairedHilbertKernel (fun i => f i) x t = kernelMinus (fun i => f i) x t + kernelMinus (fun i => f i) x (-t) from (symmetric_kernel_pair (fun i => f i) x t).symm]
      have hsum := mul_le_mul_of_nonneg_left (norm_add_le (kernelMinus (fun i => f i) x t) (kernelMinus (fun i => f i) x (-t))) hW.le
      have hp : 0 ≤ schwartzSpatialL1Budget f^3 := pow_nonneg hM 3
      linarith only [ha, hb, hsum, hp]
  have hh : ‖pairedHilbertKernel (fun i => f i) x t‖ ≤ (480*schwartzSpatialL1Budget f^3)/(W x*W t) := by
    apply (le_div_iff₀ hW).2
    simpa [mul_comm] using h
  simpa [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm] using hh

theorem joint_integrable (f : Fin 3 → SchwartzFn) :
    Integrable (fun z : ℝ × ℝ => pairedHilbertKernel (fun i => f i) z.1 z.2)
      ((volume : Measure ℝ).prod volume) := by
  have hw : Integrable (fun x : ℝ => (W x)⁻¹) := by
    simpa [W] using integrable_inv_one_add_sq
  have h := (hw.mul_prod hw).const_mul (480*schwartzSpatialL1Budget f^3)
  apply h.mono' _ (Filter.Eventually.of_forall (fun z => joint_majorant f z.1 z.2))
  apply Measurable.aestronglyMeasurable
  unfold pairedHilbertKernel symmetricTripleNumerator
  fun_prop

theorem pv_spatial_integrable (f : Fin 3 → SchwartzFn) : Integrable (principalValue f) := by
  unfold principalValue
  exact (joint_integrable f).integral_prod_left.const_mul _

theorem T_memLp (a b c : SchwartzFn) : MemLp (pvT a b c) 1 volume := by
  apply memLp_one_iff_integrable.mpr
  exact pv_spatial_integrable (![a,b,c])

end TrilinearHilbert

end

/-!
# Schwartz operator

Concrete L¹-valued trilinear Schwartz operator and exact extension bridge.

## Main declarations

* Definitions: `operatorL1`, `schwartzOperator`.
* Results: `L1_add_2`, `L1_smul_2`, `L1_add_3`, `L1_smul_3`, `operator_realization`, `operator_main_and_extension`, and auxiliary lemmas.
-/

noncomputable section
namespace TrilinearHilbert
open MeasureTheory Filter Topology

def operatorL1 (a b c : SchwartzFn) : BoundedTrilinearExtensionL1 :=
  pvToL1 a b c (T_memLp a b c)

theorem actual_L1_ae (a b c : SchwartzFn) :
    (fun x => operatorL1 a b c x) =ᵐ[volume] pvT a b c :=
  L1_ae a b c (T_memLp a b c)

theorem L1_add_1 (a b c d : SchwartzFn) :
    operatorL1 (a+d) b c = operatorL1 a b c + operatorL1 d b c := by
  apply Lp.ext
  filter_upwards [actual_L1_ae (a+d) b c, actual_L1_ae a b c,
    actual_L1_ae d b c, Lp.coeFn_add (operatorL1 a b c) (operatorL1 d b c)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change pvT (a+d) b c x = operatorL1 a b c x + operatorL1 d b c x
  rw [h₂,h₃]
  exact T_add_1 a b c d x

theorem L1_smul_1 (a b c : SchwartzFn) (r : ℂ) :
    operatorL1 (r • a) b c = r • operatorL1 a b c := by
  apply Lp.ext
  filter_upwards [actual_L1_ae (r • a) b c, actual_L1_ae a b c,
    Lp.coeFn_smul r (operatorL1 a b c)] with x h₁ h₂ h₃
  rw [h₁,h₃]
  change pvT (r • a) b c x = r • operatorL1 a b c x
  rw [h₂]
  exact T_smul_1 a b c r x

theorem L1_add_2 (a b c d : SchwartzFn) :
    operatorL1 a (b+d) c = operatorL1 a b c + operatorL1 a d c := by
  apply Lp.ext
  filter_upwards [actual_L1_ae a (b+d) c, actual_L1_ae a b c,
    actual_L1_ae a d c, Lp.coeFn_add (operatorL1 a b c) (operatorL1 a d c)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change pvT a (b+d) c x = operatorL1 a b c x + operatorL1 a d c x
  rw [h₂,h₃]
  exact T_add_2 a b c d x

theorem L1_smul_2 (a b c : SchwartzFn) (r : ℂ) :
    operatorL1 a (r • b) c = r • operatorL1 a b c := by
  apply Lp.ext
  filter_upwards [actual_L1_ae a (r • b) c, actual_L1_ae a b c,
    Lp.coeFn_smul r (operatorL1 a b c)] with x h₁ h₂ h₃
  rw [h₁,h₃]
  change pvT a (r • b) c x = r • operatorL1 a b c x
  rw [h₂]
  exact T_smul_2 a b c r x

theorem L1_add_3 (a b c d : SchwartzFn) :
    operatorL1 a b (c+d) = operatorL1 a b c + operatorL1 a b d := by
  apply Lp.ext
  filter_upwards [actual_L1_ae a b (c+d), actual_L1_ae a b c,
    actual_L1_ae a b d, Lp.coeFn_add (operatorL1 a b c) (operatorL1 a b d)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change pvT a b (c+d) x = operatorL1 a b c x + operatorL1 a b d x
  rw [h₂,h₃]
  exact T_add_3 a b c d x

theorem L1_smul_3 (a b c : SchwartzFn) (r : ℂ) :
    operatorL1 a b (r • c) = r • operatorL1 a b c := by
  apply Lp.ext
  filter_upwards [actual_L1_ae a b (r • c), actual_L1_ae a b c,
    Lp.coeFn_smul r (operatorL1 a b c)] with x h₁ h₂ h₃
  rw [h₁,h₃]
  change pvT a b (r • c) x = r • operatorL1 a b c x
  rw [h₂]
  exact T_smul_3 a b c r x

def schwartzOperator : SchwartzOperatorSpec where
  toFun a := {
    toFun b := {
      toFun c := operatorL1 a b c
      map_add' c d := L1_add_3 a b c d
      map_smul' r c := L1_smul_3 a b c r }
    map_add' b d := LinearMap.ext fun c => L1_add_2 a b c d
    map_smul' r b := LinearMap.ext fun c => L1_smul_2 a b c r }
  map_add' a d := LinearMap.ext fun b => LinearMap.ext fun c => L1_add_1 a b c d
  map_smul' r a := LinearMap.ext fun b => LinearMap.ext fun c => L1_smul_1 a b c r

theorem operator_realization : PVRealization schwartzOperator := by
  intro f
  refine ⟨pvT (f 0) (f 1) (f 2), T_pv f, ?_⟩
  exact (actual_L1_ae (f 0) (f 1) (f 2)).symm

/-- If the central uniform estimate is proved for this Schwartz
operator, the original main theorem and unique bounded extension follow. -/
theorem operator_main_and_extension (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ a b c, ‖schwartzOperator a b c‖ ≤ C * ‖schwartzEmbedding a‖ *
        ‖schwartzEmbedding b‖ * ‖schwartzEmbedding c‖) :
    Theorem1_1_Goal ∧ (∃! S : BoundedTrilinearOperator,
      (∀ a b c, S (schwartzEmbedding a) (schwartzEmbedding b)
        (schwartzEmbedding c) = schwartzOperator a b c) ∧ ‖S‖ ≤ C) :=
  main_and_extension schwartzOperator C hC operator_realization hT

end TrilinearHilbert

end

/-!
# Main goal

Preserve the locked pointwise target and separately require the
unique continuous trilinear extension from the Schwartz operator.

## Main declarations

* Definitions: `SchwartzEstimate`, `TrilinearHilbertBound`.
* Results: `full_main_of_schwartz_estimate`.
-/

noncomputable section
namespace TrilinearHilbert

/-- The single remaining analytic inequality at the operator interface. A proof of this proposition must be
constructed from Sections 2–10. -/
def SchwartzEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c : SchwartzInput,
    ‖schwartzOperator a b c‖ ≤ C * ‖schwartzEmbedding a‖ *
      ‖schwartzEmbedding b‖ * ‖schwartzEmbedding c‖

/-- The paper's Schwartz estimate AND a unique bounded extension. -/
def TrilinearHilbertBound : Prop :=
  Theorem1_1_Goal ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃! S : BoundedTrilinearOperator,
    (∀ a b c, S (schwartzEmbedding a) (schwartzEmbedding b)
      (schwartzEmbedding c) = schwartzOperator a b c) ∧ ‖S‖ ≤ C

theorem full_main_of_schwartz_estimate (h : SchwartzEstimate) : TrilinearHilbertBound := by
  obtain ⟨C,hC,hT⟩ := h
  obtain ⟨hm,he⟩ := operator_main_and_extension C hC hT
  exact ⟨hm,C,hC,he⟩

end TrilinearHilbert

end
