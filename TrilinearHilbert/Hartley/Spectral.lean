/-
Copyright (c) 2027 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TrilinearHilbert.Hartley.Transfer

/-!
# The Hartley transform and the Hartley translation

* **`hartley_tau`** — Lemma 2, equation (9): `𝓗(τ_y f)(λ) = cas(λ y) 𝓗 f(λ)` for every integrable `f`.
-/

noncomputable section

namespace TrilinearHilbert.Hartley

open MeasureTheory
open scoped SchwartzMap

/-- `cas u = cos u + sin u`. -/
def cas (u : ℝ) : ℝ := Real.cos u + Real.sin u

theorem cas_continuous : Continuous cas := Real.continuous_cos.add Real.continuous_sin

theorem cas_bdd (u : ℝ) : ‖(cas u : ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real, cas]
  refine (norm_add_le _ _).trans ?_
  have h1 := Real.abs_cos_le_one u
  have h2 := Real.abs_sin_le_one u
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- The product formula of `cas`. -/
theorem cas_mul (A B : ℝ) : cas A * cas B = (cas (A - B) + cas (A + B) + cas (B - A) - cas (-A - B)) / 2 := by
  have e : -A - B = -(A + B) := by ring
  have e' : B - A = -(A - B) := by ring
  rw [e, e']
  simp only [cas, Real.cos_neg, Real.sin_neg, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ring

/-- The Hartley transform. -/
def hartley (f : ℝ → ℂ) (l : ℝ) : ℂ := ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) * ∫ x, f x * (cas (l * x) : ℂ)

theorem cas_integrable {f : ℝ → ℂ} (hf : Integrable f) {φ : ℝ → ℝ} (hφ : Continuous φ) : Integrable fun x => f x * (cas (φ x) : ℂ) :=
  hf.mul_bdd (c := 2) (Complex.continuous_ofReal.comp (cas_continuous.comp hφ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => cas_bdd _)

theorem integral_four {A B C D : ℝ → ℂ} (hA : Integrable A) (hB : Integrable B) (hC : Integrable C) (hD : Integrable D) :
    ((∫ x, A x) + (∫ x, B x) + (∫ x, C x) - ∫ x, D x) / 2 = ∫ x, (A x + B x + C x - D x) / 2 := by
  have h1 : Integrable fun x => A x + B x := hA.add hB
  have h2 : Integrable fun x => A x + B x + C x := h1.add hC
  rw [integral_div, integral_sub h2 hD, integral_add h1 hC, integral_add hA hB]

/-- **Lemma 2, equation (9)**: the Hartley transform turns the Hartley translation into the multiplication by `cas (l * y)`. -/
theorem hartley_tau {f : ℝ → ℂ} (hf : Integrable f) (y l : ℝ) : hartley (tau f y) l = (cas (l * y) : ℂ) * hartley f l := by
  have c : Continuous fun x : ℝ => l * x := by fun_prop
  have i1 : Integrable fun x => f (x + y) := hf.comp_add_right y
  have i2 : Integrable fun x => f (x - y) := hf.comp_sub_right y
  have i3 : Integrable fun x => f (-x + y) := i1.comp_neg
  have i4 : Integrable fun x => f (-x - y) := i2.comp_neg
  have s1 : ∫ x, f (x + y) * (cas (l * x) : ℂ) = ∫ x, f x * (cas (l * x - l * y) : ℂ) := by
    rw [← integral_add_right_eq_self (fun x => f x * (cas (l * x - l * y) : ℂ)) y]
    congr 1; funext x; congr 3; ring
  have s2 : ∫ x, f (x - y) * (cas (l * x) : ℂ) = ∫ x, f x * (cas (l * x + l * y) : ℂ) := by
    rw [← integral_sub_right_eq_self (fun x => f x * (cas (l * x + l * y) : ℂ)) y]
    congr 1; funext x; congr 3; ring
  have s3 : ∫ x, f (-x + y) * (cas (l * x) : ℂ) = ∫ x, f x * (cas (l * y - l * x) : ℂ) := by
    rw [← integral_add_right_eq_self (fun x => f x * (cas (l * y - l * x) : ℂ)) y,
      ← integral_neg_eq_self (fun x => f (x + y) * (cas (l * y - l * (x + y)) : ℂ))]
    congr 1; funext x; congr 3; ring
  have s4 : ∫ x, f (-x - y) * (cas (l * x) : ℂ) = ∫ x, f x * (cas (-(l * x) - l * y) : ℂ) := by
    rw [← integral_sub_right_eq_self (fun x => f x * (cas (-(l * x) - l * y) : ℂ)) y,
      ← integral_neg_eq_self (fun x => f (x - y) * (cas (-(l * (x - y)) - l * y) : ℂ))]
    congr 1; funext x; congr 3; ring
  have left : ∫ x, tau f y x * (cas (l * x) : ℂ) =
      ((∫ x, f (x + y) * (cas (l * x) : ℂ)) + (∫ x, f (x - y) * (cas (l * x) : ℂ)) + (∫ x, f (-x + y) * (cas (l * x) : ℂ)) -
        ∫ x, f (-x - y) * (cas (l * x) : ℂ)) / 2 := by
    rw [integral_four (cas_integrable i1 c) (cas_integrable i2 c) (cas_integrable i3 c) (cas_integrable i4 c)]
    congr 1; funext x; simp only [tau]; ring
  have right : (cas (l * y) : ℂ) * ∫ x, f x * (cas (l * x) : ℂ) =
      ((∫ x, f x * (cas (l * x - l * y) : ℂ)) + (∫ x, f x * (cas (l * x + l * y) : ℂ)) + (∫ x, f x * (cas (l * y - l * x) : ℂ)) -
        ∫ x, f x * (cas (-(l * x) - l * y) : ℂ)) / 2 := by
    have j1 : Integrable fun x => f x * (cas (l * x - l * y) : ℂ) := cas_integrable hf (by fun_prop)
    have j2 : Integrable fun x => f x * (cas (l * x + l * y) : ℂ) := cas_integrable hf (by fun_prop)
    have j3 : Integrable fun x => f x * (cas (l * y - l * x) : ℂ) := cas_integrable hf (by fun_prop)
    have j4 : Integrable fun x => f x * (cas (-(l * x) - l * y) : ℂ) := cas_integrable hf (by fun_prop)
    rw [integral_four j1 j2 j3 j4, ← integral_const_mul]
    congr 1; funext x
    have h : (cas (l * x) : ℂ) * (cas (l * y) : ℂ) = ((cas (l * x - l * y) : ℂ) + cas (l * x + l * y) + cas (l * y - l * x) -
        cas (-(l * x) - l * y)) / 2 := by exact_mod_cast cas_mul (l * x) (l * y)
    linear_combination f x * h
  unfold hartley
  rw [left, s1, s2, s3, s4, mul_left_comm, right]

/-- Lemma 2, equation (9), for Schwartz functions. -/
theorem hartley_tau_schwartz (f : 𝓢(ℝ, ℂ)) (y l : ℝ) : hartley (tau f y) l = (cas (l * y) : ℂ) * hartley f l :=
  hartley_tau f.integrable y l

end TrilinearHilbert.Hartley

end
