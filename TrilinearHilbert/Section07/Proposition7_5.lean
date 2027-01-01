/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section07.Lemma7_2
import TrilinearHilbert.Section07.Lemma7_4
import TrilinearHilbert.Section07.SideStacks

/-!
# Proposition 7.5 (Side estimate), pp. 62–63

## Contents

1. Proposition 7.5 (p. 61): the randomization of the fixed stacks
2. Proposition 7.5 (p. 62): the sparse stopping decomposition of a hull
3. Proposition 7.5 (p. 62): one piece of the sparse decomposition
4. Proposition 7.5 (p. 62): the near-band estimate (19)
5. Section 7.6 (pp. 61–62): hulls and common cuts
6. Proposition 7.5 (pp. 59–62): the local form on scalar inputs, by role
7. Section 7.4 (p. 59): power estimates
8. Section 7.4 (pp. 59–60): frozen complements
9. Proposition 7.5 (pp. 60–62): the coupled near-band terms of one offset
10. Proposition 7.5 (pp. 62–63): absolute terms, powered terms, and the cell minimum
11. Proposition 7.5 (Side estimate), pp. 62–63
12. Proposition 7.5: the link with Lemmas 7.3 and 7.4
-/

/-!
# Proposition 7.5 (p. 61): the randomization of the fixed stacks

"For each fixed configuration choose independent Rademacher signs `(ε_i)` and `(η_j)` for the two position indices, and a
third independent family `(ζ_p)` for the paired band indices.  Randomize the banded fixed inputs by `ε_i ζ_p`, the untouched
side inputs by `η_j`, and the frozen complementary band stack by `ζ_p`. … Expectation selects exactly the two required
positions and the matched bands. … Iterated Khintchine gives every fixed pointwise moment bound required in Lemma 7.2, with
the deterministic stack norms."

* `Sg` — the finite sign space, with the discrete σ-algebra; `un` — the uniform probability; `un_real` — averages;
* `rz` — the randomized inputs by role: banded side, untouched side, frozen band stack, other frozen complement;
  `rd` — the squares of the deterministic stack norms;
* **`rz_mom`** — the fourth and the eighth moment, with the constant `4`;
* **`rz_select`** — the paired band sum at the selected positions is an average of the forms of the randomized inputs;
  `rz_le` — the resulting inequality.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open VonNeumann (Admissible)
open ShortBlock (yj yj_meas prog_integrable form_prod)
open scoped ENNReal NNReal

noncomputable section

/-! ### The uniform probability on a finite type -/

/-- The uniform probability. -/
def un (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count

section Uniform

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

theorem un_lint (f : Ω → ℝ≥0∞) : ∫⁻ σ, f σ ∂(un Ω) = (Fintype.card Ω : ℝ≥0∞)⁻¹ * ∑ σ, f σ := by
  unfold un
  rw [lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]

theorem un_prob [Nonempty Ω] : IsProbabilityMeasure (un Ω) := by
  refine ⟨?_⟩
  have h : ∫⁻ _, (1 : ℝ≥0∞) ∂(un Ω) = 1 := by
    rw [un_lint, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  rwa [lintegral_one] at h

/-- Averages of nonnegative functions. -/
theorem un_real [Nonempty Ω] {g : Ω → ℝ} (hg : ∀ σ, 0 ≤ g σ) :
    ∫⁻ σ, ENNReal.ofReal (g σ) ∂(un Ω) = ENNReal.ofReal (signAverage g) := by
  have hc : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  rw [un_lint, ← ENNReal.ofReal_sum_of_nonneg fun σ _ => hg σ]
  unfold signAverage
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]

/-- Jensen's inequality for the square. -/
theorem avg_sq (g : Ω → ℝ) : signAverage g ^ 2 ≤ signAverage fun σ => g σ ^ 2 := by
  unfold signAverage
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | h0
  · rw [h0]
    simp
  · have hc : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 h0
    have h1 : (∑ σ, g σ) ^ 2 ≤ (Fintype.card Ω : ℝ) * ∑ σ, g σ ^ 2 := by
      have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Ω)) (f := g)
      rwa [card_univ] at h2
    calc ((Fintype.card Ω : ℝ)⁻¹ * ∑ σ, g σ) ^ 2 = (Fintype.card Ω : ℝ)⁻¹ ^ 2 * (∑ σ, g σ) ^ 2 := mul_pow _ _ _
      _ ≤ (Fintype.card Ω : ℝ)⁻¹ ^ 2 * ((Fintype.card Ω : ℝ) * ∑ σ, g σ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (Fintype.card Ω : ℝ)⁻¹ * ∑ σ, g σ ^ 2 := by
          rw [sq, mul_assoc, ← mul_assoc (Fintype.card Ω : ℝ)⁻¹ (Fintype.card Ω : ℝ), inv_mul_cancel₀ hc.ne', one_mul]

/-- The norm of an average. -/
theorem avg_norm (g : Ω → ℂ) : ‖signAverage g‖ ≤ signAverage fun σ => ‖g σ‖ := by
  unfold signAverage
  rw [norm_mul, norm_inv]
  have e : ‖((Fintype.card Ω : ℕ) : ℂ)‖ = (Fintype.card Ω : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [e]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- **From the eighth moment to the hypotheses of Lemma 7.2**, with the constant `4`. -/
theorem mom_of [Nonempty Ω] {Z : Ω → ℂ} {s : ℝ} (hs : 0 ≤ s) (h : (signAverage fun σ => ‖Z σ‖ ^ 8) ≤ 11025 * s ^ 4) :
    ∫⁻ σ, ‖Z σ‖ₑ ^ 4 ∂(un Ω) ≤ (4 * ENNReal.ofReal √s) ^ 4 ∧ ∫⁻ σ, ‖Z σ‖ₑ ^ 8 ∂(un Ω) ≤ (4 * ENNReal.ofReal √s) ^ 8 := by
  have e4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have hr : (0 : ℝ) ≤ 4 * √s := mul_nonneg (by norm_num) (Real.sqrt_nonneg s)
  have hq : √s ^ 2 = s := Real.sq_sqrt hs
  have key : ∀ m : ℕ, ∫⁻ σ, ‖Z σ‖ₑ ^ m ∂(un Ω) = ENNReal.ofReal (signAverage fun σ => ‖Z σ‖ ^ m) := by
    intro m
    rw [← un_real fun σ => pow_nonneg (norm_nonneg (Z σ)) m]
    refine lintegral_congr fun σ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have k8 : (4 * √s) ^ 8 = 65536 * s ^ 4 := by
    calc (4 * √s) ^ 8 = 65536 * (√s ^ 2) ^ 4 := by ring
      _ = 65536 * s ^ 4 := by rw [hq]
  have k4 : (4 * √s) ^ 4 = 256 * s ^ 2 := by
    calc (4 * √s) ^ 4 = 256 * (√s ^ 2) ^ 2 := by ring
      _ = 256 * s ^ 2 := by rw [hq]
  have hs4 : 0 ≤ s ^ 4 := pow_nonneg hs 4
  have hs2 : 0 ≤ s ^ 2 := pow_nonneg hs 2
  constructor
  · rw [key 4, e4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow hr, k4]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := avg_sq fun σ => ‖Z σ‖ ^ 4
    have h2 : (signAverage fun σ => (‖Z σ‖ ^ 4) ^ 2) = signAverage fun σ => ‖Z σ‖ ^ 8 :=
      congrArg signAverage (funext fun σ => by ring)
    rw [h2] at h1
    have h3 : (signAverage fun σ => ‖Z σ‖ ^ 4) ^ 2 ≤ (105 * s ^ 2) ^ 2 := by
      calc _ ≤ 11025 * s ^ 4 := h1.trans h
        _ = (105 * s ^ 2) ^ 2 := by ring
    have h4 := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) hs2) h3
    linarith
  · rw [key 8, e4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow hr, k8]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith

end Uniform

/-! ### Iterated averages -/

theorem avg_prod {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] (f : X → Y → K) :
    (signAverage fun p : X × Y => f p.1 p.2) = signAverage fun x => signAverage fun y => f x y := by
  unfold signAverage
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, mul_assoc]
  congr 1
  rw [mul_sum]

theorem avg_comm {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] (f : X → Y → K) :
    (signAverage fun x => signAverage fun y => f x y) = signAverage fun y => signAverage fun x => f x y := by
  unfold signAverage
  rw [← mul_sum, ← mul_sum, sum_comm, mul_left_comm]

/-- **The sign space**: signs for the two position indices and for the band index. -/
def Sg (ι ι' κ : Type) : Type := (ι → Bool) × ((ι' → Bool) × (κ → Bool))

section Space

variable {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

/-! ### The randomized inputs -/

/-- Four objects by role. -/
def ro {α : Type*} (a b c x : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => x

theorem ro_all {α : Type*} {P : α → Prop} {a b c x : α} (ha : P a) (hb : P b) (hc : P c) (hx : P x) :
    ∀ r, P (ro a b c x r)
  | 0 => ha
  | 1 => hb
  | 2 => hc
  | 3 => hx

/-- The randomized banded side input. -/
def za (A : ι → κ → ℝ → ℂ) (e : ι → Bool) (s : κ → Bool) (y : ℝ) : ℂ :=
  ∑ i, (sideSign e i : ℝ) • ∑ p, (sideSign s p : ℝ) • A i p y

/-- An input randomized by one family of signs. -/
def zb {τ : Type} [Fintype τ] (B : τ → ℝ → ℂ) (h : τ → Bool) (y : ℝ) : ℂ := ∑ j, (sideSign h j : ℝ) • B j y

/-- **The randomized inputs**, by role. -/
def rz (A : ι → κ → ℝ → ℂ) (B : ι' → ℝ → ℂ) (C : κ → ℝ → ℂ) (D : ℝ → ℂ) (σ : Sg ι ι' κ) : Fin 4 → ℝ → ℂ :=
  ro (za A σ.1 σ.2.2) (zb B σ.2.1) (zb C σ.2.2) D

/-- The square of the norm of a double stack. -/
def na (A : ι → κ → ℝ → ℂ) (y : ℝ) : ℝ := ∑ i, ∑ p, ‖A i p y‖ ^ 2

/-- The square of the norm of a stack. -/
def nb {τ : Type} [Fintype τ] (B : τ → ℝ → ℂ) (y : ℝ) : ℝ := ∑ j, ‖B j y‖ ^ 2

/-- **The squares of the stack norms**, by role. -/
def rd (A : ι → κ → ℝ → ℂ) (B : ι' → ℝ → ℂ) (C : κ → ℝ → ℂ) (D : ℝ → ℂ) : Fin 4 → ℝ → ℝ :=
  ro (na A) (nb B) (nb C) fun y => ‖D y‖ ^ 2

variable {A : ι → κ → ℝ → ℂ} {B : ι' → ℝ → ℂ} {C : κ → ℝ → ℂ} {D : ℝ → ℂ}

theorem na_nonneg (A : ι → κ → ℝ → ℂ) (y : ℝ) : 0 ≤ na A y :=
  sum_nonneg fun i _ => sum_nonneg fun p _ => sq_nonneg ‖A i p y‖

theorem nb_nonneg {τ : Type} [Fintype τ] (B : τ → ℝ → ℂ) (y : ℝ) : 0 ≤ nb B y := sum_nonneg fun j _ => sq_nonneg ‖B j y‖

theorem rd_nonneg (r : Fin 4) (y : ℝ) : 0 ≤ rd A B C D r y :=
  ro_all (P := fun f : ℝ → ℝ => 0 ≤ f y) (na_nonneg A y) (nb_nonneg B y) (nb_nonneg C y) (sq_nonneg ‖D y‖) r

theorem smul_meas {f : ℝ → ℂ} (hf : Measurable f) (c : ℝ) : Measurable fun y => c • f y := hf.const_smul c

theorem zb_meas {τ : Type} [Fintype τ] {B : τ → ℝ → ℂ} (hB : ∀ j, Measurable (B j)) (h : τ → Bool) : Measurable (zb B h) := by
  have h1 : Measurable fun y => ∑ j, (sideSign h j : ℝ) • B j y :=
    Finset.measurable_sum _ fun j _ => smul_meas (hB j) (sideSign h j)
  exact h1

theorem za_meas (hA : ∀ i p, Measurable (A i p)) (e : ι → Bool) (s : κ → Bool) : Measurable (za A e s) := by
  have h1 : ∀ i, Measurable fun y => ∑ p, (sideSign s p : ℝ) • A i p y := fun i => zb_meas (hA i) s
  have h2 : Measurable fun y => ∑ i, (sideSign e i : ℝ) • ∑ p, (sideSign s p : ℝ) • A i p y :=
    Finset.measurable_sum _ fun i _ => smul_meas (h1 i) (sideSign e i)
  exact h2

theorem rz_meas (hA : ∀ i p, Measurable (A i p)) (hB : ∀ j, Measurable (B j)) (hC : ∀ p, Measurable (C p))
    (hD : Measurable D) (σ : Sg ι ι' κ) (r : Fin 4) : Measurable (rz A B C D σ r) :=
  ro_all (P := fun f : ℝ → ℂ => Measurable f) (za_meas hA σ.1 σ.2.2) (zb_meas hB σ.2.1) (zb_meas hC σ.2.2) hD r

theorem nb_meas {τ : Type} [Fintype τ] {B : τ → ℝ → ℂ} (hB : ∀ j, Measurable (B j)) : Measurable (nb B) := by
  have h1 : Measurable fun y => ∑ j, ‖B j y‖ ^ 2 := Finset.measurable_sum _ fun j _ => (hB j).norm.pow_const 2
  exact h1

theorem na_meas (hA : ∀ i p, Measurable (A i p)) : Measurable (na A) := by
  have h1 : Measurable fun y => ∑ i, nb (A i) y := Finset.measurable_sum _ fun i _ => nb_meas (hA i)
  exact h1

theorem rd_meas (hA : ∀ i p, Measurable (A i p)) (hB : ∀ j, Measurable (B j)) (hC : ∀ p, Measurable (C p))
    (hD : Measurable D) (r : Fin 4) : Measurable (rd A B C D r) :=
  ro_all (P := fun f : ℝ → ℝ => Measurable f) (na_meas hA) (nb_meas hB) (nb_meas hC) (hD.norm.pow_const 2) r

/-! ### The sign space -/

variable [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ]

instance : Fintype (Sg ι ι' κ) := inferInstanceAs (Fintype ((ι → Bool) × ((ι' → Bool) × (κ → Bool))))

instance : Nonempty (Sg ι ι' κ) := ⟨(fun _ => true, (fun _ => true, fun _ => true))⟩

instance : MeasurableSpace (Sg ι ι' κ) := ⊤

instance : DiscreteMeasurableSpace (Sg ι ι' κ) := ⟨fun _ => trivial⟩

theorem avg_sg {K : Type*} [Field K] (f : (ι → Bool) → (ι' → Bool) → (κ → Bool) → K) :
    (signAverage fun σ : Sg ι ι' κ => f σ.1 σ.2.1 σ.2.2) =
      signAverage fun e => signAverage fun h => signAverage fun s => f e h s := by
  have h1 : (signAverage fun σ : Sg ι ι' κ => f σ.1 σ.2.1 σ.2.2) =
      signAverage fun e => signAverage fun y : (ι' → Bool) × (κ → Bool) => f e y.1 y.2 :=
    avg_prod fun (e : ι → Bool) (y : (ι' → Bool) × (κ → Bool)) => f e y.1 y.2
  rw [h1]
  exact congrArg signAverage (funext fun e => avg_prod fun h s => f e h s)

/-! ### Moments -/

theorem up8 (x : ℝ) : 105 * x ^ 4 ≤ 11025 * x ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **The eighth moments** of the randomized inputs. -/
theorem rz_avg (y : ℝ) : ∀ r : Fin 4, (signAverage fun σ : Sg ι ι' κ => ‖rz A B C D σ r y‖ ^ 8) ≤ 11025 * rd A B C D r y ^ 4
  | 0 => by
    have h1 := avg_sg (ι' := ι') fun (e : ι → Bool) (_ : ι' → Bool) (s : κ → Bool) => ‖za A e s y‖ ^ 8
    have h2 : (signAverage fun e : ι → Bool => signAverage fun _ : ι' → Bool => signAverage fun s : κ → Bool =>
        ‖za A e s y‖ ^ 8) = signAverage fun e : ι → Bool => signAverage fun s : κ → Bool => ‖za A e s y‖ ^ 8 :=
      congrArg signAverage (funext fun e => avg_const _)
    exact (h1.trans (h2.trans (avg_comm _))).trans_le (double_eighth fun i p => A i p y)
  | 1 => by
    have h1 := avg_sg (ι := ι) (κ := κ) fun (_ : ι → Bool) (h : ι' → Bool) (_ : κ → Bool) => ‖zb B h y‖ ^ 8
    have h2 : (signAverage fun _ : ι → Bool => signAverage fun h : ι' → Bool => signAverage fun _ : κ → Bool =>
        ‖zb B h y‖ ^ 8) = signAverage fun h : ι' → Bool => ‖zb B h y‖ ^ 8 :=
      (avg_const _).trans (congrArg signAverage (funext fun h => avg_const _))
    exact (h1.trans h2).trans_le ((eighth_moment fun j => B j y).trans (up8 _))
  | 2 => by
    have h1 := avg_sg (ι := ι) (ι' := ι') fun (_ : ι → Bool) (_ : ι' → Bool) (s : κ → Bool) => ‖zb C s y‖ ^ 8
    have h2 : (signAverage fun _ : ι → Bool => signAverage fun _ : ι' → Bool => signAverage fun s : κ → Bool =>
        ‖zb C s y‖ ^ 8) = signAverage fun s : κ → Bool => ‖zb C s y‖ ^ 8 :=
      (avg_const _).trans (avg_const _)
    exact (h1.trans h2).trans_le ((eighth_moment fun p => C p y).trans (up8 _))
  | 3 => by
    have h1 : (signAverage fun _ : Sg ι ι' κ => ‖D y‖ ^ 8) = ‖D y‖ ^ 8 := avg_const _
    refine h1.trans_le ?_
    show ‖D y‖ ^ 8 ≤ 11025 * (‖D y‖ ^ 2) ^ 4
    have h2 : (‖D y‖ ^ 2) ^ 4 = ‖D y‖ ^ 8 := by ring
    rw [h2]
    linarith [pow_nonneg (norm_nonneg (D y)) 8]

/-- **The moment hypotheses of Lemma 7.2.** -/
theorem rz_mom (r : Fin 4) (y : ℝ) :
    ∫⁻ σ, ‖rz A B C D σ r y‖ₑ ^ 4 ∂(un (Sg ι ι' κ)) ≤ (4 * ENNReal.ofReal √(rd A B C D r y)) ^ 4 ∧
      ∫⁻ σ, ‖rz A B C D σ r y‖ₑ ^ 8 ∂(un (Sg ι ι' κ)) ≤ (4 * ENNReal.ofReal √(rd A B C D r y)) ^ 8 :=
  mom_of (rd_nonneg r y) (rz_avg y r)

/-! ### The selection of the positions and of the matched bands -/

/-- The expansion of a product of four randomized inputs. -/
theorem expand4 (ε : ι → ℂ) (η : ι' → ℂ) (ζ : κ → ℂ) (a : ι → κ → ℂ) (b : ι' → ℂ) (c : κ → ℂ) (x : ℂ) :
    (∑ i, ε i * ∑ p, ζ p * a i p) * (∑ j, η j * b j) * (∑ q, ζ q * c q) * x =
      ∑ i, ∑ j, ∑ p, ∑ q, ε i * η j * (ζ p * ζ q) * (a i p * b j * c q * x) := by
  obtain ⟨SC, hSC⟩ : ∃ SC, SC = ∑ q, ζ q * c q := ⟨_, rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ SB, SB = ∑ j, η j * b j := ⟨_, rfl⟩
  have h1 : ∀ i j p, ∑ q, ε i * η j * (ζ p * ζ q) * (a i p * b j * c q * x) =
      ε i * η j * b j * x * SC * (ζ p * a i p) := by
    intro i j p
    rw [hSC, mul_sum, sum_mul]
    exact sum_congr rfl fun q _ => by ring
  have h2 : ∀ i j, ∑ p, ∑ q, ε i * η j * (ζ p * ζ q) * (a i p * b j * c q * x) =
      ε i * (∑ p, ζ p * a i p) * x * SC * (η j * b j) := by
    intro i j
    rw [sum_congr rfl fun p _ => h1 i j p, ← mul_sum]
    ring
  have h3 : ∀ i, ∑ j, ∑ p, ∑ q, ε i * η j * (ζ p * ζ q) * (a i p * b j * c q * x) =
      ε i * (∑ p, ζ p * a i p) * (SB * SC * x) := by
    intro i
    rw [sum_congr rfl fun j _ => h2 i j, ← mul_sum, ← hSB]
    ring
  rw [sum_congr rfl fun i _ => h3 i, ← sum_mul, ← hSC, ← hSB]
  ring

theorem int4 {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : ι → ι' → κ → κ → X → ℂ}
    (h : ∀ i j p q, Integrable (F i j p q) μ) :
    ∫ x, ∑ i, ∑ j, ∑ p, ∑ q, F i j p q x ∂μ = ∑ i, ∑ j, ∑ p, ∑ q, ∫ x, F i j p q x ∂μ := by
  have h1 : ∀ i j p, Integrable (fun x => ∑ q, F i j p q x) μ := fun i j p => integrable_finsetSum _ fun q _ => h i j p q
  have h2 : ∀ i j, Integrable (fun x => ∑ p, ∑ q, F i j p q x) μ := fun i j => integrable_finsetSum _ fun p _ => h1 i j p
  have h3 : ∀ i, Integrable (fun x => ∑ j, ∑ p, ∑ q, F i j p q x) μ := fun i => integrable_finsetSum _ fun j _ => h2 i j
  rw [integral_finsetSum _ fun i _ => h3 i]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h2 i j]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun p _ => h1 i j p]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => h i j p q]

/-- The product over the physical slots; `e` gives the role of a slot. -/
theorem slot_prod (e : Equiv.Perm (Fin 4)) (a b c x : ℝ → ℂ) (p : ℝ × ℝ) :
    ∏ k, ro a b c x (e k) (yj k p) =
      a (yj (e.symm 0) p) * b (yj (e.symm 1) p) * c (yj (e.symm 2) p) * x (yj (e.symm 3) p) := by
  have h1 : ∏ k, ro a b c x (e k) (yj k p) = ∏ r, ro a b c x r (yj (e.symm r) p) := by
    rw [← Equiv.prod_comp e fun r => ro a b c x r (yj (e.symm r) p)]
    refine prod_congr rfl fun k _ => ?_
    rw [Equiv.symm_apply_apply]
  rw [h1, Fin.prod_univ_four]
  rfl

/-- Square integrability. -/
def Sq2 (f : ℝ → ℂ) : Prop := ∫⁻ y, ‖f y‖ₑ ^ 2 ≠ ⊤

theorem Sq2.iff_memLp {f : ℝ → ℂ} (hf : Measurable f) : Sq2 f ↔ MemLp f 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  unfold Sq2
  have e : ∫⁻ y, ‖f y‖ₑ ^ 2 = ∫⁻ y, ‖‖f y‖ ^ 2‖ₑ := by
    refine lintegral_congr fun y => ?_
    rw [enorm_pow, enorm_norm]
  rw [e]
  constructor
  · intro h
    exact ⟨(hf.norm.pow_const 2).aestronglyMeasurable, lt_top_iff_ne_top.2 h⟩
  · intro h
    exact (show ∫⁻ y, ‖‖f y‖ ^ 2‖ₑ < ⊤ from h.2).ne

theorem sq2_sum {τ : Type*} (S : Finset τ) {f : τ → ℝ → ℂ} (hf : ∀ i ∈ S, Measurable (f i)) (h : ∀ i ∈ S, Sq2 (f i))
    (c : τ → ℝ) : Sq2 fun y => ∑ i ∈ S, c i • f i y := by
  have hm : Measurable fun y => ∑ i ∈ S, c i • f i y := Finset.measurable_sum _ fun i hi => (hf i hi).const_smul (c i)
  refine (Sq2.iff_memLp hm).2 ?_
  exact memLp_finsetSum S fun i hi => ((Sq2.iff_memLp (hf i hi)).1 (h i hi)).const_smul (c i)

theorem zb_sq2 {τ : Type} [Fintype τ] {B : τ → ℝ → ℂ} (hB : ∀ j, Measurable (B j)) (sB : ∀ j, Sq2 (B j)) (h : τ → Bool) :
    Sq2 (zb B h) := sq2_sum univ (fun j _ => hB j) (fun j _ => sB j) fun j => sideSign h j

theorem za_sq2 (hA : ∀ i p, Measurable (A i p)) (sA : ∀ i p, Sq2 (A i p)) (e : ι → Bool) (s : κ → Bool) :
    Sq2 (za A e s) :=
  sq2_sum univ (f := fun i => zb (A i) s) (fun i _ => zb_meas (hA i) s) (fun i _ => zb_sq2 (hA i) (sA i) s)
    fun i => sideSign e i

theorem rz_sq2 (hA : ∀ i p, Measurable (A i p)) (hB : ∀ j, Measurable (B j)) (hC : ∀ p, Measurable (C p))
    (sA : ∀ i p, Sq2 (A i p)) (sB : ∀ j, Sq2 (B j)) (sC : ∀ p, Sq2 (C p)) (sD : Sq2 D) (σ : Sg ι ι' κ) (r : Fin 4) :
    Sq2 (rz A B C D σ r) :=
  ro_all (P := Sq2) (za_sq2 hA sA σ.1 σ.2.2) (zb_sq2 hB sB σ.2.1) (zb_sq2 hC sC σ.2.2) sD r

theorem sign_cast {τ : Type*} (s : τ → Bool) (i : τ) : ((sideSign s i : ℝ) : ℂ) = sideSign s i := by
  unfold sideSign
  by_cases h : s i
  · rw [if_pos h, if_pos h, Complex.ofReal_one]
  · rw [if_neg h, if_neg h, Complex.ofReal_neg, Complex.ofReal_one]

theorem sign_norm {τ : Type*} (s : τ → Bool) (i : τ) : ‖(sideSign s i : ℂ)‖ = 1 := by
  unfold sideSign
  by_cases h : s i
  · rw [if_pos h, norm_one]
  · rw [if_neg h, norm_neg, norm_one]

variable {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ}

/-- **The form of the randomized inputs is a sign polynomial.** -/
theorem rz_form (hw : Admissible a r D₀ W) (e : Equiv.Perm (Fin 4)) (hA : ∀ i p, Measurable (A i p))
    (hB : ∀ j, Measurable (B j)) (hC : ∀ p, Measurable (C p)) (hD : Measurable D) (sA : ∀ i p, Sq2 (A i p))
    (sB : ∀ j, Sq2 (B j)) (sC : ∀ p, Sq2 (C p)) (sD : Sq2 D) (σ : Sg ι ι' κ) :
    fourLinearLocalForm r W (fun k => rz A B C D σ (e k)) =
      ∑ i, ∑ j, ∑ p, ∑ q, (sideSign σ.1 i : ℂ) * sideSign σ.2.1 j * (sideSign σ.2.2 p * sideSign σ.2.2 q) *
        fourLinearLocalForm r W (fun k => ro (A i p) (B j) (C q) D (e k)) := by
  have hm : ∀ i j p q, ∀ k, Measurable (ro (A i p) (B j) (C q) D (e k)) := fun i j p q k =>
    ro_all (P := fun f : ℝ → ℂ => Measurable f) (hA i p) (hB j) (hC q) hD (e k)
  have hs : ∀ i j p q, ∀ k, Sq2 (ro (A i p) (B j) (C q) D (e k)) := fun i j p q k =>
    ro_all (P := Sq2) (sA i p) (sB j) (sC q) sD (e k)
  rw [form_prod hw (fun k => rz_meas hA hB hC hD σ (e k)) fun k => rz_sq2 hA hB hC sA sB sC sD σ (e k)]
  have hF : ∀ i j p q, Integrable (fun x : ℝ × ℝ => (sideSign σ.1 i : ℂ) * sideSign σ.2.1 j *
      (sideSign σ.2.2 p * sideSign σ.2.2 q) * (W x.1 x.2 * ∏ k, ro (A i p) (B j) (C q) D (e k) (yj k x))) := by
    intro i j p q
    exact ((prog_integrable (hm i j p q) (hs i j p q)).bdd_mul hw.smooth.continuous.aestronglyMeasurable
      (ae_of_all _ hw.b0)).const_mul _
  have h1 : ∀ x : ℝ × ℝ, W x.1 x.2 * ∏ k, rz A B C D σ (e k) (yj k x) =
      ∑ i, ∑ j, ∑ p, ∑ q, (sideSign σ.1 i : ℂ) * sideSign σ.2.1 j *
        (sideSign σ.2.2 p * sideSign σ.2.2 q) * (W x.1 x.2 * ∏ k, ro (A i p) (B j) (C q) D (e k) (yj k x)) := by
    intro x
    have h2 : ∏ k, rz A B C D σ (e k) (yj k x) = za A σ.1 σ.2.2 (yj (e.symm 0) x) * zb B σ.2.1 (yj (e.symm 1) x) *
        zb C σ.2.2 (yj (e.symm 2) x) * D (yj (e.symm 3) x) :=
      slot_prod e (za A σ.1 σ.2.2) (zb B σ.2.1) (zb C σ.2.2) D x
    have h3 : za A σ.1 σ.2.2 (yj (e.symm 0) x) * zb B σ.2.1 (yj (e.symm 1) x) * zb C σ.2.2 (yj (e.symm 2) x) *
        D (yj (e.symm 3) x) = (∑ i, (sideSign σ.1 i : ℂ) * ∑ p, (sideSign σ.2.2 p : ℂ) * A i p (yj (e.symm 0) x)) *
            (∑ j, (sideSign σ.2.1 j : ℂ) * B j (yj (e.symm 1) x)) *
              (∑ q, (sideSign σ.2.2 q : ℂ) * C q (yj (e.symm 2) x)) * D (yj (e.symm 3) x) := by
      simp only [za, zb, Complex.real_smul, sign_cast]
    rw [h2, h3, expand4, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [slot_prod e (A i p) (B j) (C q) D x]
    ring
  rw [integral_congr_ae (ae_of_all _ h1), int4 hF, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, form_prod hw (hm i j p q) (hs i j p q)]
  ring

/-- **Expectation selects the two positions and the matched bands.** -/
theorem rz_select (hw : Admissible a r D₀ W) (e : Equiv.Perm (Fin 4)) (hA : ∀ i p, Measurable (A i p))
    (hB : ∀ j, Measurable (B j)) (hC : ∀ p, Measurable (C p)) (hD : Measurable D) (sA : ∀ i p, Sq2 (A i p))
    (sB : ∀ j, Sq2 (B j)) (sC : ∀ p, Sq2 (C p)) (sD : Sq2 D) (i₀ : ι) (j₀ : ι') :
    (signAverage fun σ : Sg ι ι' κ => (sideSign σ.1 i₀ : ℂ) * sideSign σ.2.1 j₀ *
        fourLinearLocalForm r W fun k => rz A B C D σ (e k)) =
      ∑ p, fourLinearLocalForm r W fun k => ro (A i₀ p) (B j₀) (C p) D (e k) := by
  obtain ⟨z, hz⟩ : ∃ z : ι → ι' → κ → κ → ℂ, z = fun i j p q =>
    fourLinearLocalForm r W fun k => ro (A i p) (B j) (C q) D (e k) := ⟨_, rfl⟩
  have h1 : (signAverage fun σ : Sg ι ι' κ => (sideSign σ.1 i₀ : ℂ) * sideSign σ.2.1 j₀ *
      fourLinearLocalForm r W fun k => rz A B C D σ (e k)) =
        signAverage fun σ : Sg ι ι' κ => ∑ i, ∑ j, ∑ p, ∑ q, ((sideSign σ.1 i₀ : ℂ) * sideSign σ.1 i) *
          ((sideSign σ.2.1 j₀ : ℂ) * sideSign σ.2.1 j) * ((sideSign σ.2.2 p : ℂ) * sideSign σ.2.2 q) * z i j p q := by
    refine congrArg signAverage (funext fun σ => ?_)
    rw [rz_form hw e hA hB hC hD sA sB sC sD σ, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [hz]
    ring
  rw [h1]
  refine (avg_sg fun (e' : ι → Bool) (h' : ι' → Bool) (s' : κ → Bool) => ∑ i, ∑ j, ∑ p, ∑ q,
    ((sideSign e' i₀ : ℂ) * sideSign e' i) * ((sideSign h' j₀ : ℂ) * sideSign h' j) *
      ((sideSign s' p : ℂ) * sideSign s' q) * z i j p q).trans ?_
  exact (matched_selector i₀ j₀ z).trans (by rw [hz])

/-- **The paired band sum is at most an average of forms of randomized inputs.** -/
theorem rz_le (hw : Admissible a r D₀ W) (e : Equiv.Perm (Fin 4)) (hA : ∀ i p, Measurable (A i p))
    (hB : ∀ j, Measurable (B j)) (hC : ∀ p, Measurable (C p)) (hD : Measurable D) (sA : ∀ i p, Sq2 (A i p))
    (sB : ∀ j, Sq2 (B j)) (sC : ∀ p, Sq2 (C p)) (sD : Sq2 D) (i₀ : ι) (j₀ : ι') :
    ENNReal.ofReal ‖∑ p, fourLinearLocalForm r W fun k => ro (A i₀ p) (B j₀) (C p) D (e k)‖ ≤
      ∫⁻ σ, ENNReal.ofReal ‖fourLinearLocalForm r W fun k => rz A B C D σ (e k)‖ ∂(un (Sg ι ι' κ)) := by
  rw [un_real (g := fun σ : Sg ι ι' κ => ‖fourLinearLocalForm r W fun k => rz A B C D σ (e k)‖) fun σ => norm_nonneg _, ← rz_select hw e hA hB hC hD sA sB sC sD i₀ j₀]
  refine ENNReal.ofReal_le_ofReal ((avg_norm _).trans (le_of_eq ?_))
  refine congrArg signAverage (funext fun σ => ?_)
  rw [norm_mul, norm_mul, sign_norm, sign_norm, one_mul, one_mul]

end Space

end

end TrilinearHilbert.Manuscript.Near

/-!
# Proposition 7.5 (p. 62): the sparse stopping decomposition of a hull

"On each retained hull, make a sparse stopping decomposition for the two fixed side stacks.  From a piece root `Q`, stop at the
first descendants where either squared stack average exceeds sixteen times its average on `Q`.  Their total length is at most
`|Q|/8`. … Complete every piece by children immediately below its included cells."

* `scale_lt`, `dep_of_sub`, `eq_of_sub`, `kids_ex` — geometry of the cells;
* **`leaves_ex`** — the completion of a piece by leaves one step below its included cells;
* `av` — the average of a nonnegative function on a cell;
* `bdc`, `stp` — the stopping cells of a piece root; `stp_pack` — their total length is at most `|Q|/8`;
* `Sel` — the selected piece roots; **`sel_below`** — a selected cell strictly below a selected `Q` lies in a stopping cell of `Q`;
* `Inc` — the included cells; `sel_cover` — every hull cell is included in some piece; `inc_av` — the averages on included cells;
* `Eg`, `eg_disj`, `eg_size` — the sets `E_Q`: disjoint, with measure at least `7|Q|/8`.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open ShortBlock (Leaf cell_meas cell_vol)
open Native (cell_subset_of_overlap cell_disjoint firstBadCells first_bad_mem first_bad_disjoint first_bad_covers
  one_slot_stop_packing)
open scoped ENNReal NNReal Classical

noncomputable section

variable {L : GridLattice}

/-! ### Geometry -/

theorem left_mem (L : GridLattice) (I : GridCell) : cellLeft L I ∈ cellInterval L I :=
  ⟨le_rfl, lt_add_of_pos_right _ (L.scale_pos I.1)⟩

theorem scale_lt (L : GridLattice) {d e : ℤ} (h : d < e) : L.scale e < L.scale d := by
  have key : ∀ n : ℕ, L.scale (d + 1 + n) < L.scale d := by
    intro n
    induction n with
    | zero =>
      have h1 := L.half_scale d
      have h2 := L.scale_pos d
      have e1 : d + 1 + ((0 : ℕ) : ℤ) = d + 1 := by simp
      rw [e1, h1]
      linarith
    | succ n ih =>
      have h1 := L.half_scale (d + 1 + n)
      have h2 := L.scale_pos (d + 1 + n)
      have e1 : d + 1 + ((n + 1 : ℕ) : ℤ) = d + 1 + n + 1 := by
        push_cast
        ring
      rw [e1, h1]
      linarith
  have h3 := key (e - (d + 1)).toNat
  have e2 : d + 1 + ((e - (d + 1)).toNat : ℤ) = e := by omega
  rwa [e2] at h3

theorem dep_of_sub {I J : GridCell} (h : cellInterval L I ⊆ cellInterval L J) : J.1 ≤ I.1 := by
  by_contra hlt
  have h1 := scale_lt L (not_le.1 hlt)
  have h2 : volume (cellInterval L I) ≤ volume (cellInterval L J) := measure_mono h
  rw [cell_vol, cell_vol, ENNReal.ofReal_le_ofReal_iff (L.scale_pos J.1).le] at h2
  linarith

theorem eq_of_sub {I J : GridCell} (h : cellInterval L I ⊆ cellInterval L J) (hd : I.1 = J.1) : I = J := by
  by_contra hne
  exact Set.disjoint_left.1 (cell_disjoint L I J hd hne) (left_mem L I) (h (left_mem L I))

/-- The children of a cell. -/
theorem kids_ex (L : GridLattice) (C : GridCell) : ∃ 𝒦 : Finset GridCell,
    (∀ J ∈ 𝒦, J.1 = C.1 + 1 ∧ cellInterval L J ⊆ cellInterval L C) ∧
      ∀ y ∈ cellInterval L C, ∃ J ∈ 𝒦, y ∈ cellInterval L J := by
  obtain ⟨k, hk⟩ := L.nested_boundary C.1
  have hs := L.half_scale C.1
  have hp := L.scale_pos (C.1 + 1)
  obtain ⟨s, hs'⟩ : ∃ s, s = L.scale (C.1 + 1) := ⟨_, rfl⟩
  have hC : L.scale C.1 = 2 * s := by linarith
  rw [← hs'] at hp hk
  have l0 : cellLeft L C = L.offset (C.1 + 1) + (k : ℝ) * s + (C.2 : ℝ) * (2 * s) := by
    unfold cellLeft
    rw [hk, hC]
  have l1 : cellLeft L (C.1 + 1, k + 2 * C.2) = cellLeft L C := by
    rw [l0]
    show L.offset (C.1 + 1) + ((k + 2 * C.2 : ℤ) : ℝ) * L.scale (C.1 + 1) = _
    rw [← hs']
    push_cast
    ring
  have l2 : cellLeft L (C.1 + 1, k + 2 * C.2 + 1) = cellLeft L C + s := by
    rw [l0]
    show L.offset (C.1 + 1) + ((k + 2 * C.2 + 1 : ℤ) : ℝ) * L.scale (C.1 + 1) = _
    rw [← hs']
    push_cast
    ring
  have i0 : cellInterval L C = Set.Ico (cellLeft L C) (cellLeft L C + 2 * s) := by
    unfold cellInterval
    rw [hC]
  have i1 : cellInterval L (C.1 + 1, k + 2 * C.2) = Set.Ico (cellLeft L C) (cellLeft L C + s) := by
    unfold cellInterval
    rw [l1, hs']
  have i2 : cellInterval L (C.1 + 1, k + 2 * C.2 + 1) = Set.Ico (cellLeft L C + s) (cellLeft L C + s + s) := by
    unfold cellInterval
    rw [l2, hs']
  have m0 : ∀ y, y ∈ cellInterval L C ↔ cellLeft L C ≤ y ∧ y < cellLeft L C + 2 * s := fun y =>
    (iff_of_eq (congrArg (fun S : Set ℝ => y ∈ S) i0)).trans Set.mem_Ico
  have m1 : ∀ y, y ∈ cellInterval L (C.1 + 1, k + 2 * C.2) ↔ cellLeft L C ≤ y ∧ y < cellLeft L C + s := fun y =>
    (iff_of_eq (congrArg (fun S : Set ℝ => y ∈ S) i1)).trans Set.mem_Ico
  have m2 : ∀ y, y ∈ cellInterval L (C.1 + 1, k + 2 * C.2 + 1) ↔ cellLeft L C + s ≤ y ∧ y < cellLeft L C + s + s := fun y =>
    (iff_of_eq (congrArg (fun S : Set ℝ => y ∈ S) i2)).trans Set.mem_Ico
  refine ⟨{(C.1 + 1, k + 2 * C.2), (C.1 + 1, k + 2 * C.2 + 1)}, ?_, ?_⟩
  · intro J hJ
    rcases mem_insert.1 hJ with h | h
    · subst h
      refine ⟨rfl, fun y hy => ?_⟩
      have h1 := (m1 y).1 hy
      exact (m0 y).2 ⟨h1.1, by linarith [h1.2]⟩
    · have h' := mem_singleton.1 h
      subst h'
      refine ⟨rfl, fun y hy => ?_⟩
      have h1 := (m2 y).1 hy
      exact (m0 y).2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · intro y hy
    have h1 := (m0 y).1 hy
    rcases lt_or_ge y (cellLeft L C + s) with h | h
    · exact ⟨_, mem_insert_self _ _, (m1 y).2 ⟨h1.1, h⟩⟩
    · exact ⟨_, mem_insert_of_mem (mem_singleton_self _), (m2 y).2 ⟨h, by linarith [h1.2]⟩⟩

/-- **The completion of a piece**: `𝓘` are the included cells, closed under ancestors up to the root `Q`. -/
theorem leaves_ex {𝓘 : Finset GridCell} {Q : GridCell} {d₀ : ℤ} {K : ℕ} (hQ : Q ∈ 𝓘)
    (hsub : ∀ C ∈ 𝓘, cellInterval L C ⊆ cellInterval L Q)
    (hup : ∀ C ∈ 𝓘, ∀ J : GridCell, cellInterval L C ⊆ cellInterval L J → cellInterval L J ⊆ cellInterval L Q → J ∈ 𝓘)
    (hdep : ∀ C ∈ 𝓘, d₀ ≤ C.1 ∧ C.1 < d₀ + K) :
    ∃ 𝓛 : Finset GridCell, Leaf L 𝓛 Q d₀ K ∧
      (∀ J ∈ 𝓛, ∃ C ∈ 𝓘, J.1 = C.1 + 1 ∧ cellInterval L J ⊆ cellInterval L C) ∧
        ∀ I ∈ 𝓘, ∀ J ∈ 𝓛, ∀ y, y ∈ cellInterval L I → y ∈ cellInterval L J → I.1 < J.1 := by
  choose kd hkd1 hkd2 using kids_ex L
  obtain ⟨𝓛, h𝓛⟩ : ∃ 𝓛 : Finset GridCell, 𝓛 = (𝓘.biUnion kd) \ 𝓘 := ⟨_, rfl⟩
  have hpar : ∀ J ∈ 𝓛, ∃ C ∈ 𝓘, J.1 = C.1 + 1 ∧ cellInterval L J ⊆ cellInterval L C := by
    intro J hJ
    rw [h𝓛] at hJ
    obtain ⟨C, hC, hJC⟩ := mem_biUnion.1 (mem_sdiff.1 hJ).1
    exact ⟨C, hC, hkd1 C J hJC⟩
  have hnot : ∀ J ∈ 𝓛, J ∉ 𝓘 := by
    intro J hJ
    rw [h𝓛] at hJ
    exact (mem_sdiff.1 hJ).2
  have hlow : ∀ I ∈ 𝓘, ∀ J ∈ 𝓛, ∀ y, y ∈ cellInterval L I → y ∈ cellInterval L J → I.1 < J.1 := by
    intro I hI J hJ y hy hy'
    by_contra hle
    obtain ⟨C, hC, _, hs⟩ := hpar J hJ
    exact hnot J hJ (hup I hI J (cell_subset_of_overlap L I J (not_lt.1 hle) ⟨y, hy, hy'⟩) (hs.trans (hsub C hC)))
  refine ⟨𝓛, ⟨?_, ?_, ?_, ?_⟩, hpar, hlow⟩
  · intro J hJ
    obtain ⟨C, hC, _, hs⟩ := hpar J hJ
    exact hs.trans (hsub C hC)
  · intro y hy
    obtain ⟨C, hC, hmax⟩ := exists_max_image (𝓘.filter fun C => y ∈ cellInterval L C) (fun C => C.1)
      ⟨Q, mem_filter.2 ⟨hQ, hy⟩⟩
    obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
    obtain ⟨J, hJ, hyJ⟩ := hkd2 C y hC2
    refine ⟨J, ?_, hyJ⟩
    rw [h𝓛]
    refine mem_sdiff.2 ⟨mem_biUnion.2 ⟨C, hC1, hJ⟩, fun hJI => ?_⟩
    have h1 := hmax J (mem_filter.2 ⟨hJI, hyJ⟩)
    have h2 := (hkd1 C J hJ).1
    omega
  · intro J hJ J' hJ' hne
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    have key : ∀ A ∈ 𝓛, ∀ B ∈ 𝓛, y ∈ cellInterval L A → y ∈ cellInterval L B → ¬ A.1 < B.1 := by
      intro A hA B hB hyA hyB hlt
      obtain ⟨C, hC, h1, h2⟩ := hpar B hB
      have h3 := hlow C hC A hA y (h2 hyB) hyA
      omega
    have h1 := key J (mem_coe.1 hJ) J' (mem_coe.1 hJ') hy hy'
    have h2 := key J' (mem_coe.1 hJ') J (mem_coe.1 hJ) hy' hy
    exact Set.disjoint_left.1 (cell_disjoint L J J' (by omega) hne) hy hy'
  · intro J hJ
    obtain ⟨C, hC, h1, _⟩ := hpar J hJ
    have h2 := hdep C hC
    omega

/-! ### Averages and stopping cells -/

/-- The average of `F` on the cell `Q`. -/
def av (L : GridLattice) (F : ℝ → ℝ≥0∞) (Q : GridCell) : ℝ≥0∞ := (∫⁻ y in cellInterval L Q, F y) / ENNReal.ofReal (L.scale Q.1)

theorem sc_ne (L : GridLattice) (Q : GridCell) : ENNReal.ofReal (L.scale Q.1) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (L.scale_pos Q.1)).ne'

theorem av_mul (L : GridLattice) (F : ℝ → ℝ≥0∞) (Q : GridCell) :
    av L F Q * ENNReal.ofReal (L.scale Q.1) = ∫⁻ y in cellInterval L Q, F y :=
  ENNReal.div_mul_cancel (sc_ne L Q) ENNReal.ofReal_ne_top

theorem av_ne {F : ℝ → ℝ≥0∞} {Q : GridCell} (h : ∫⁻ y in cellInterval L Q, F y ≠ ⊤) : av L F Q ≠ ⊤ :=
  ENNReal.div_ne_top h (sc_ne L Q)

variable (L) in
/-- The descendants of `Q` in the hull with a large average. -/
def bdc (H : Finset GridCell) (F : Fin 2 → ℝ → ℝ≥0∞) (Q : GridCell) : Finset GridCell :=
  H.filter fun C => Q.1 < C.1 ∧ cellInterval L C ⊆ cellInterval L Q ∧
    ∃ i, 16 * av L (F i) Q * ENNReal.ofReal (L.scale C.1) < ∫⁻ y in cellInterval L C, F i y

variable (L) in
/-- **The stopping cells** of the piece root `Q`. -/
def stp (H : Finset GridCell) (F : Fin 2 → ℝ → ℝ≥0∞) (Q : GridCell) : Finset GridCell := firstBadCells L (bdc L H F Q)

variable {H : Finset GridCell} {F : Fin 2 → ℝ → ℝ≥0∞} {Q : GridCell}

theorem stp_spec {C : GridCell} (h : C ∈ stp L H F Q) : C ∈ H ∧ Q.1 < C.1 ∧ cellInterval L C ⊆ cellInterval L Q ∧
    ∃ i, 16 * av L (F i) Q * ENNReal.ofReal (L.scale C.1) < ∫⁻ y in cellInterval L C, F i y :=
  mem_filter.1 ((first_bad_mem L _ C).1 h).1

theorem stp_disj : (stp L H F Q : Set GridCell).PairwiseDisjoint (cellInterval L) := first_bad_disjoint L _

/-- **The stopping cells have total length at most `|Q|/8`.** -/
theorem stp_pack (hfin : ∀ i, ∫⁻ y in cellInterval L Q, F i y ≠ ⊤) :
    ∑ C ∈ stp L H F Q, ENNReal.ofReal (L.scale C.1) ≤ ENNReal.ofReal (L.scale Q.1) / 8 := by
  obtain ⟨A, hA⟩ : ∃ A : Fin 2 → Finset GridCell, ∀ i, A i = (stp L H F Q).filter fun C =>
      16 * av L (F i) Q * ENNReal.ofReal (L.scale C.1) < ∫⁻ y in cellInterval L C, F i y :=
    ⟨fun i => (stp L H F Q).filter fun C =>
      16 * av L (F i) Q * ENNReal.ofReal (L.scale C.1) < ∫⁻ y in cellInterval L C, F i y, fun _ => rfl⟩
  have h1 : ∀ i, ∑ C ∈ A i, ENNReal.ofReal (L.scale C.1) ≤ ENNReal.ofReal (L.scale Q.1) / 16 := by
    intro i
    by_cases h0 : av L (F i) Q = 0
    · have he : A i = ∅ := by
        refine eq_empty_of_forall_notMem fun C hC => ?_
        rw [hA] at hC
        obtain ⟨h2, h3⟩ := mem_filter.1 hC
        have h4 : ∫⁻ y in cellInterval L C, F i y ≤ ∫⁻ y in cellInterval L Q, F i y := lintegral_mono_set (stp_spec h2).2.2.1
        rw [← av_mul L (F i) Q, h0, zero_mul] at h4
        exact absurd (h3.trans_le h4) ENNReal.not_lt_zero
      rw [he, sum_empty]
      exact zero_le
    · refine one_slot_stop_packing L Q (A i) (F i) (fun C hC => ?_) (fun C hC C' hC' hne => ?_) (av L (F i) Q) h0
        (av_ne (hfin i)) (av_mul L (F i) Q).symm fun C hC => ?_
      · rw [hA] at hC
        exact (stp_spec (mem_filter.1 hC).1).2.2.1
      · rw [hA] at hC hC'
        exact stp_disj (mem_coe.2 (mem_filter.1 (mem_coe.1 hC)).1) (mem_coe.2 (mem_filter.1 (mem_coe.1 hC')).1) hne
      · rw [hA] at hC
        exact (mem_filter.1 hC).2.le
  have h2 : stp L H F Q ⊆ A 0 ∪ A 1 := by
    intro C hC
    obtain ⟨i, hi⟩ := (stp_spec hC).2.2.2
    have h3 : C ∈ A i := by
      rw [hA]
      exact mem_filter.2 ⟨hC, hi⟩
    have h5 : ∃ i, C ∈ A i := ⟨i, h3⟩
    rcases Fin.exists_fin_two.1 h5 with h4 | h4
    · exact mem_union_left _ h4
    · exact mem_union_right _ h4
  calc ∑ C ∈ stp L H F Q, ENNReal.ofReal (L.scale C.1) ≤ ∑ C ∈ A 0 ∪ A 1, ENNReal.ofReal (L.scale C.1) :=
        sum_le_sum_of_subset h2
    _ ≤ ∑ C ∈ A 0, ENNReal.ofReal (L.scale C.1) + ∑ C ∈ A 1, ENNReal.ofReal (L.scale C.1) := by
        rw [← sum_union_inter]
        exact le_self_add
    _ ≤ ENNReal.ofReal (L.scale Q.1) / 16 + ENNReal.ofReal (L.scale Q.1) / 16 := add_le_add (h1 0) (h1 1)
    _ = ENNReal.ofReal (L.scale Q.1) / 8 := by
        have e : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
        have e' : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := by norm_num
        rw [e, e', ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
          ← ENNReal.ofReal_add (div_nonneg (L.scale_pos _).le (by norm_num)) (div_nonneg (L.scale_pos _).le (by norm_num))]
        congr 1
        ring

/-! ### The selected piece roots -/

variable (L H F) in
/-- **The piece roots**: the maximal hull cells, and the stopping cells of piece roots. -/
inductive Sel : GridCell → Prop
  | root {C : GridCell} (h : C ∈ firstBadCells L H) : Sel C
  | stop {Q C : GridCell} (hQ : Sel Q) (h : C ∈ stp L H F Q) : Sel C

theorem Sel.mem (h : Sel L H F Q) : Q ∈ H := by
  cases h with
  | root h => exact ((first_bad_mem L H Q).1 h).1
  | stop _ h => exact (stp_spec h).1

/-- **A selected cell strictly below a selected cell `Q` lies in a stopping cell of `Q`.** -/
theorem sel_below {d₀ : ℤ} (hd : ∀ C ∈ H, d₀ ≤ C.1) : ∀ n : ℕ, ∀ Q Q' : GridCell, Sel L H F Q → Sel L H F Q' →
    cellInterval L Q' ⊆ cellInterval L Q → Q.1 < Q'.1 → (Q'.1 - d₀).toNat ≤ n →
      ∃ C ∈ stp L H F Q, cellInterval L Q' ⊆ cellInterval L C := by
  intro n
  induction n with
  | zero =>
    intro Q Q' hQ hQ' _ hlt hn
    have h1 := hd Q hQ.mem
    omega
  | succ n ih =>
    intro Q Q' hQ hQ' hs hlt hn
    have hd1 := hd Q hQ.mem
    cases hQ' with
    | root h => exact (((first_bad_mem L H Q').1 h).2 ⟨Q, hQ.mem, hlt, hs⟩).elim
    | stop hP h =>
      rename_i P
      have hsp := stp_spec h
      have hd2 := hd P hP.mem
      have hsp1 := hsp.2.1
      have hov : ∃ x, x ∈ cellInterval L Q ∧ x ∈ cellInterval L P :=
        ⟨_, hs (left_mem L Q'), hsp.2.2.1 (left_mem L Q')⟩
      rcases lt_trichotomy P.1 Q.1 with h1 | h1 | h1
      · -- `Q` is strictly below `P`: then `Q'` would lie in a stopping cell of `P` above it
        obtain ⟨C, hC, hQC⟩ := ih P Q hP hQ (cell_subset_of_overlap L Q P h1.le hov) h1 (by omega)
        have hne : Q' = C := by
          by_contra hne
          exact Set.disjoint_left.1 (stp_disj (mem_coe.2 h) (mem_coe.2 hC) hne) (left_mem L Q') (hQC (hs (left_mem L Q')))
        have h2 := dep_of_sub hQC
        rw [← hne] at h2
        omega
      · have he : P = Q := by
          obtain ⟨x, hx, hx'⟩ := hov
          exact eq_of_sub (cell_subset_of_overlap L P Q h1.ge ⟨x, hx', hx⟩) h1
        subst he
        exact ⟨Q', h, Set.Subset.rfl⟩
      · obtain ⟨x, hx, hx'⟩ := hov
        obtain ⟨C, hC, hPC⟩ := ih Q P hQ hP (cell_subset_of_overlap L P Q h1.le ⟨x, hx', hx⟩) h1 (by omega)
        exact ⟨C, hC, hsp.2.2.1.trans hPC⟩

theorem sel_under {d₀ : ℤ} (hd : ∀ C ∈ H, d₀ ≤ C.1) {Q Q' : GridCell} (hQ : Sel L H F Q) (hQ' : Sel L H F Q')
    (hs : cellInterval L Q' ⊆ cellInterval L Q) (hlt : Q.1 < Q'.1) : ∃ C ∈ stp L H F Q, cellInterval L Q' ⊆ cellInterval L C :=
  sel_below hd _ Q Q' hQ hQ' hs hlt le_rfl

/-! ### Included cells -/

variable (L H F) in
/-- **The included cells of a piece.** -/
def Inc (Q : GridCell) : Finset GridCell :=
  H.filter fun C => cellInterval L C ⊆ cellInterval L Q ∧ ¬ ∃ J ∈ stp L H F Q, cellInterval L C ⊆ cellInterval L J

/-- **Every hull cell is included in a piece.** -/
theorem sel_cover {I : GridCell} (hI : I ∈ H) : ∃ Q, Sel L H F Q ∧ I ∈ Inc L H F Q := by
  obtain ⟨J, hJ, hs⟩ := first_bad_covers L H I hI
  have hne : (H.filter fun Q => Sel L H F Q ∧ cellInterval L I ⊆ cellInterval L Q).Nonempty :=
    ⟨J, mem_filter.2 ⟨((first_bad_mem L H J).1 hJ).1, Sel.root hJ, hs⟩⟩
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image _ (fun Q : GridCell => Q.1) hne
  obtain ⟨_, h2, h3⟩ := mem_filter.1 hQ
  refine ⟨Q, h2, mem_filter.2 ⟨hI, h3, ?_⟩⟩
  rintro ⟨C, hC, hIC⟩
  have h4 := hmax C (mem_filter.2 ⟨(stp_spec hC).1, Sel.stop h2 hC, hIC⟩)
  have h5 := (stp_spec hC).2.1
  omega

theorem inc_root (hQ : Sel L H F Q) : Q ∈ Inc L H F Q := by
  refine mem_filter.2 ⟨hQ.mem, Set.Subset.rfl, ?_⟩
  rintro ⟨J, hJ, hs⟩
  have h1 := dep_of_sub hs
  have h2 := (stp_spec hJ).2.1
  omega

theorem inc_up (hc : ∀ C ∈ H, ∀ Q ∈ H, ∀ J : GridCell, cellInterval L C ⊆ cellInterval L J →
    cellInterval L J ⊆ cellInterval L Q → J ∈ H) (hQ : Sel L H F Q) :
    ∀ C ∈ Inc L H F Q, ∀ J : GridCell, cellInterval L C ⊆ cellInterval L J → cellInterval L J ⊆ cellInterval L Q →
      J ∈ Inc L H F Q := by
  intro C hC J h1 h2
  obtain ⟨h3, _, h5⟩ := mem_filter.1 hC
  refine mem_filter.2 ⟨hc C h3 Q hQ.mem J h1 h2, h2, ?_⟩
  rintro ⟨J', hJ', h6⟩
  exact h5 ⟨J', hJ', h1.trans h6⟩

/-- **The averages on the included cells.** -/
theorem inc_av {C : GridCell} (hC : C ∈ Inc L H F Q) (i : Fin 2) :
    ∫⁻ y in cellInterval L C, F i y ≤ 16 * av L (F i) Q * ENNReal.ofReal (L.scale C.1) := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hC
  rcases (dep_of_sub h2).lt_or_eq with h | h
  · by_contra hlt
    have hb : C ∈ bdc L H F Q := mem_filter.2 ⟨h1, h, h2, i, not_le.1 hlt⟩
    exact h3 (first_bad_covers L _ C hb)
  · have e := eq_of_sub h2 h.symm
    rw [e, ← av_mul L (F i) Q, mul_assoc]
    calc av L (F i) Q * ENNReal.ofReal (L.scale Q.1) = 1 * (av L (F i) Q * ENNReal.ofReal (L.scale Q.1)) := (one_mul _).symm
      _ ≤ 16 * (av L (F i) Q * ENNReal.ofReal (L.scale Q.1)) := mul_le_mul_left (by norm_num) _

/-- A child has at most twice the average of its parent. -/
theorem child_av {f : ℝ → ℝ≥0∞} {C J : GridCell} {t : ℝ≥0∞} (hd : J.1 = C.1 + 1) (hs : cellInterval L J ⊆ cellInterval L C)
    (h : ∫⁻ y in cellInterval L C, f y ≤ t * ENNReal.ofReal (L.scale C.1)) :
    ∫⁻ y in cellInterval L J, f y ≤ 2 * t * ENNReal.ofReal (L.scale J.1) := by
  have e : ENNReal.ofReal (L.scale C.1) = 2 * ENNReal.ofReal (L.scale J.1) := by
    have h1 := L.half_scale C.1
    have h2 : L.scale C.1 = 2 * L.scale J.1 := by
      rw [hd]
      linarith
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, e2, ENNReal.ofReal_mul (by norm_num)]
  calc ∫⁻ y in cellInterval L J, f y ≤ ∫⁻ y in cellInterval L C, f y := lintegral_mono_set hs
    _ ≤ t * ENNReal.ofReal (L.scale C.1) := h
    _ = 2 * t * ENNReal.ofReal (L.scale J.1) := by
        rw [e]
        ring

/-! ### The disjoint sets -/

variable (L H F) in
/-- The set `E_Q` left after removing the next piece roots. -/
def Eg (Q : GridCell) : Set ℝ := cellInterval L Q \ ⋃ C ∈ stp L H F Q, cellInterval L C

theorem eg_meas : MeasurableSet (Eg L H F Q) :=
  (cell_meas L Q).diff (Finset.measurableSet_biUnion _ fun C _ => cell_meas L C)

/-- **The sets `E_Q` are disjoint.** -/
theorem eg_disj {d₀ : ℤ} (hd : ∀ C ∈ H, d₀ ≤ C.1) {Q Q' : GridCell} (hQ : Sel L H F Q) (hQ' : Sel L H F Q') (hne : Q ≠ Q') :
    Disjoint (Eg L H F Q) (Eg L H F Q') := by
  have key : ∀ A B : GridCell, Sel L H F A → Sel L H F B → A.1 < B.1 → ∀ x, x ∈ Eg L H F A → x ∈ Eg L H F B → False := by
    intro A B hA hB hlt x hx hx'
    obtain ⟨C, hC, hs⟩ := sel_under hd hA hB (cell_subset_of_overlap L B A hlt.le ⟨x, hx'.1, hx.1⟩) hlt
    exact hx.2 (Set.mem_iUnion₂.2 ⟨C, hC, hs hx'.1⟩)
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  rcases lt_trichotomy Q.1 Q'.1 with h | h | h
  · exact key Q Q' hQ hQ' h x hx hx'
  · exact Set.disjoint_left.1 (cell_disjoint L Q Q' h hne) hx.1 hx'.1
  · exact key Q' Q hQ' hQ h x hx' hx

/-- **The sets `E_Q` have at least `7/8` of the length.** -/
theorem eg_size (hfin : ∀ i, ∫⁻ y in cellInterval L Q, F i y ≠ ⊤) :
    7 * ENNReal.ofReal (L.scale Q.1) ≤ 8 * volume (Eg L H F Q) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ENNReal.ofReal (L.scale Q.1) := ⟨_, rfl⟩
  have hrt : r ≠ ⊤ := by
    rw [hr]
    exact ENNReal.ofReal_ne_top
  have h1 : r ≤ volume (Eg L H F Q) + r / 8 := by
    calc r = volume (cellInterval L Q) := by rw [hr, cell_vol]
      _ ≤ volume (Eg L H F Q ∪ ⋃ C ∈ stp L H F Q, cellInterval L C) := measure_mono fun x hx => by
          by_cases h : x ∈ ⋃ C ∈ stp L H F Q, cellInterval L C
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩
      _ ≤ volume (Eg L H F Q) + volume (⋃ C ∈ stp L H F Q, cellInterval L C) := measure_union_le _ _
      _ ≤ volume (Eg L H F Q) + ∑ C ∈ stp L H F Q, volume (cellInterval L C) :=
          add_le_add_right (measure_biUnion_finset_le _ _) _
      _ ≤ volume (Eg L H F Q) + r / 8 := by
          refine add_le_add_right ?_ _
          rw [sum_congr rfl fun C _ => cell_vol L C, hr]
          exact stp_pack hfin
  rw [← hr]
  have h2 : 8 * r ≤ 8 * volume (Eg L H F Q) + r := by
    calc 8 * r ≤ 8 * (volume (Eg L H F Q) + r / 8) := mul_le_mul_right h1 _
      _ = 8 * volume (Eg L H F Q) + r := by
          rw [mul_add, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have e : 8 * r = 7 * r + r := by ring
  rw [e] at h2
  exact (ENNReal.add_le_add_iff_right hrt).1 h2

end

end TrilinearHilbert.Manuscript.Near

/-!
# Proposition 7.5 (p. 62): one piece of the sparse decomposition

"Both side stacks have bounded normalized sizes, relative to their root sizes, on every leaf of the piece.  The frozen
complementary stack and the other frozen complement have uniformly bounded sizes on retained hull cells, and hence on these
boundary leaves as well.  The piece uses at most `K` depths, with leaves at most one step below.  Apply Lemma 7.2 to the
randomized fixed inputs."

* `L72` — the conclusion of Lemma 7.2 with a given constant; `l72_ex` — Lemma 7.2 gives it;
* `Good` — measurable, square-integrable fixed functions; `Hull` — a convex family of cells containing the uses;
* `Fab` — the two squared stack norms; `cpl` — bounded frozen complements on the hull;
* `sz`, `sz_sq` — the sizes on the leaves; `piece_short` — the hypotheses of Lemma 7.2;
* **`piece_bound`** — the near-band sum over one piece.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open ShortBlock (Leaf Short cell_meas cell_vol lemma_7_2 half_sq)
open scoped ENNReal NNReal Classical

noncomputable section

/-! ### Lemma 7.2 -/

/-- **The conclusion of Lemma 7.2** with the constant `Cq`. -/
def L72 (q c0 C0 : ℝ) (M Cq : ℝ≥0∞) : Prop :=
  ∀ (Ω : Type) [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : GridLattice) (𝓛 S : Finset GridCell) (Rt : GridCell) (w : GridCell → ℝ → ℝ → ℂ) (d₀ : ℤ)
    (K N : ℕ) (z : Ω → Fin 4 → ℝ → ℂ) (n : Fin 4 → ℝ → ℝ≥0∞) (s : Fin 4 → ℝ≥0),
    Short P L 𝓛 S Rt w d₀ K N c0 C0 z n s M →
      ∫⁻ σ, ∑ I ∈ S, ENNReal.ofReal (L.scale I.1) * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) (z σ)‖ ∂P ≤
        (1 + localFormConstant c0 C0 q N) * Cq * ENNReal.ofReal (1 + Real.log ((K : ℝ) + 2)) *
          ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2))) * ENNReal.ofReal (L.scale Rt.1) * ∏ j, (s j : ℝ≥0∞)

theorem l72_ex (hscalar : WeightedMaximalBound) (hextrap : RubioDeFranciaExtrapolation) {q c0 C0 : ℝ} (hq : 2 < q)
    (hq3 : q < 3) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) : ∃ Cq : ℝ≥0∞, Cq ≠ ⊤ ∧ L72 q c0 C0 4 Cq :=
  lemma_7_2 hscalar hextrap hq hq3 hc0 hC0 (by norm_num)

/-! ### The data -/

section Data

variable {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

/-- Measurable square-integrable fixed functions, by role: the banded side stack, the untouched side stack, the frozen
complementary band stack and the other frozen complement. -/
structure Good (A : ι → κ → ℝ → ℂ) (B : ι' → ℝ → ℂ) (C : κ → ℝ → ℂ) (D : ℝ → ℂ) : Prop where
  mA : ∀ i p, Measurable (A i p)
  mB : ∀ j, Measurable (B j)
  mC : ∀ p, Measurable (C p)
  mD : Measurable D
  sA : ∀ i p, Sq2 (A i p)
  sB : ∀ j, Sq2 (B j)
  sC : ∀ p, Sq2 (C p)
  sD : Sq2 D

/-- Two objects by index. -/
def pr2 {α : Type*} (a b : α) : Fin 2 → α
  | 0 => a
  | 1 => b

/-- **The two squared stack norms** of the sides. -/
def Fab (A : ι → κ → ℝ → ℂ) (B : ι' → ℝ → ℂ) : Fin 2 → ℝ → ℝ≥0∞ :=
  pr2 (fun y => ENNReal.ofReal (na A y)) fun y => ENNReal.ofReal (nb B y)

theorem ofReal_nsq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]

/-- The energy of a stack is the sum of the energies. -/
theorem nb_lint {B : ι' → ℝ → ℂ} (hB : ∀ j, Measurable (B j)) (S : Set ℝ) :
    ∫⁻ y in S, ENNReal.ofReal (nb B y) = ∑ j, ∫⁻ y in S, ‖B j y‖ₑ ^ 2 := by
  have h1 : ∀ y, ENNReal.ofReal (nb B y) = ∑ j, ‖B j y‖ₑ ^ 2 := by
    intro y
    unfold nb
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
    exact sum_congr rfl fun j _ => ofReal_nsq _
  rw [lintegral_congr h1, lintegral_finsetSum _ fun j _ => (hB j).enorm.pow_const 2]

theorem na_lint {A : ι → κ → ℝ → ℂ} (hA : ∀ i p, Measurable (A i p)) (S : Set ℝ) :
    ∫⁻ y in S, ENNReal.ofReal (na A y) = ∑ i, ∑ p, ∫⁻ y in S, ‖A i p y‖ₑ ^ 2 := by
  have h1 : ∀ y, ENNReal.ofReal (na A y) = ∑ i, ENNReal.ofReal (nb (A i) y) := by
    intro y
    have h2 : na A y = ∑ i, nb (A i) y := rfl
    rw [h2, ENNReal.ofReal_sum_of_nonneg fun i _ => nb_nonneg (A i) y]
  rw [lintegral_congr h1, lintegral_finsetSum _ fun i _ => (nb_meas (hA i)).ennreal_ofReal]
  exact sum_congr rfl fun i _ => nb_lint (hA i) S

theorem sq2_set {f : ℝ → ℂ} (h : Sq2 f) (S : Set ℝ) : ∫⁻ y in S, ‖f y‖ₑ ^ 2 ≠ ⊤ :=
  ((setLIntegral_le_lintegral S _).trans_lt (lt_top_iff_ne_top.2 h)).ne

variable {A : ι → κ → ℝ → ℂ} {B : ι' → ℝ → ℂ} {C : κ → ℝ → ℂ} {D : ℝ → ℂ}

theorem Good.fin (h : Good A B C D) (S : Set ℝ) : ∀ i, ∫⁻ y in S, Fab A B i y ≠ ⊤
  | 0 => by
    show ∫⁻ y in S, ENNReal.ofReal (na A y) ≠ ⊤
    rw [na_lint h.mA]
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun p _ => sq2_set (h.sA i p) S
  | 1 => by
    show ∫⁻ y in S, ENNReal.ofReal (nb B y) ≠ ⊤
    rw [nb_lint h.mB]
    exact ENNReal.sum_ne_top.2 fun j _ => sq2_set (h.sB j) S

end Data

/-- **A hull**: a convex family of cells in the block of depths `[d₀, d₀ + K)` which contains the uses. -/
structure Hull (L : GridLattice) (H U : Finset GridCell) (d₀ : ℤ) (K : ℕ) : Prop where
  sub : U ⊆ H
  conv : ∀ C ∈ H, ∀ Q ∈ H, ∀ J : GridCell, cellInterval L C ⊆ cellInterval L J → cellInterval L J ⊆ cellInterval L Q → J ∈ H
  dep : ∀ C ∈ H, d₀ ≤ C.1 ∧ C.1 < d₀ + K

/-! ### Sizes -/

/-- The size with the square `x`. -/
def sz (x : ℝ≥0∞) : ℝ≥0 := (x ^ (1 / 2 : ℝ)).toNNReal

theorem sz_coe {x : ℝ≥0∞} (hx : x ≠ ⊤) : (sz x : ℝ≥0∞) = x ^ (1 / 2 : ℝ) :=
  ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx)

theorem sz_sq {x : ℝ≥0∞} (hx : x ≠ ⊤) : (sz x : ℝ≥0∞) ^ 2 = x := by rw [sz_coe hx, half_sq]

theorem sqrt_sq_enn {x : ℝ} (hx : 0 ≤ x) : ENNReal.ofReal √x ^ 2 = ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg x), Real.sq_sqrt hx]

/-- The product of the four sizes. -/
theorem sz_prod {x y c : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hc : c ≠ ⊤) (e : Equiv.Perm (Fin 4)) :
    ∏ k, ((ro (sz (32 * x)) (sz (32 * y)) (sz (2 * c)) (sz (2 * c)) (e k) : ℝ≥0) : ℝ≥0∞) =
      64 * c * (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) := by
  have h32 : (32 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : ∏ k, ((ro (sz (32 * x)) (sz (32 * y)) (sz (2 * c)) (sz (2 * c)) (e k) : ℝ≥0) : ℝ≥0∞) =
      (sz (32 * x) : ℝ≥0∞) * sz (32 * y) * sz (2 * c) * sz (2 * c) := by
    refine (Equiv.prod_comp e fun r =>
      ((ro (sz (32 * x)) (sz (32 * y)) (sz (2 * c)) (sz (2 * c)) r : ℝ≥0) : ℝ≥0∞)).trans ?_
    exact Fin.prod_univ_four _
  have h3 : (sz (2 * c) : ℝ≥0∞) * sz (2 * c) = 2 * c := by rw [← sq, sz_sq (ENNReal.mul_ne_top h2 hc)]
  have h4 : ((32 : ℝ≥0∞) ^ (1 / 2 : ℝ)) * (32 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 32 := by rw [← sq, half_sq]
  rw [h1, mul_assoc, h3, sz_coe (ENNReal.mul_ne_top h32 hx), sz_coe (ENNReal.mul_ne_top h32 hy),
    ENNReal.mul_rpow_of_nonneg _ _ half, ENNReal.mul_rpow_of_nonneg _ _ half]
  calc (32 : ℝ≥0∞) ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * ((32 : ℝ≥0∞) ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) * (2 * c) =
        ((32 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (32 : ℝ≥0∞) ^ (1 / 2 : ℝ)) * 2 * c * (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) := by ring
    _ = 64 * c * (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) := by
        rw [h4]
        congr 2
        norm_num

/-! ### One piece -/

section Piece

variable {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] {A : ι → κ → ℝ → ℂ} {B : ι' → ℝ → ℂ} {C : κ → ℝ → ℂ}
  {D : ℝ → ℂ} {L : GridLattice} {H U S : Finset GridCell} {d₀ : ℤ} {K N : ℕ} {q c0 C0 : ℝ} {c₁ Cq : ℝ≥0∞}
  {w : GridCell → ℝ → ℝ → ℂ} {Q : GridCell}

/-- **Bounded frozen complements** on the hull cells, with squared normalized size at most `c₁`. -/
structure Cpl (L : GridLattice) (H : Finset GridCell) (C : κ → ℝ → ℂ) (D : ℝ → ℂ) (c₁ : ℝ≥0∞) : Prop where
  bd : ∀ J ∈ H, ∫⁻ y in cellInterval L J, ENNReal.ofReal (nb C y) ≤ c₁ * ENNReal.ofReal (L.scale J.1)
  other : ∀ J ∈ H, ∫⁻ y in cellInterval L J, ENNReal.ofReal (‖D y‖ ^ 2) ≤ c₁ * ENNReal.ofReal (L.scale J.1)

/-- The hypotheses of Lemma 7.2 on one piece. -/
theorem piece_short (hG : Good A B C D) (hH : Hull L H U d₀ K) (hC : Cpl L H C D c₁) (hc₁ : c₁ ≠ ⊤)
    (hN : CellDepthRange U N) (hw : ∀ I ∈ U, AdmissibleKernel L I c0 C0 (w I)) (hQ : Sel L H (Fab A B) Q)
    (hS : ∀ I ∈ S, I ∈ U ∧ I ∈ Inc L H (Fab A B) Q) (e : Equiv.Perm (Fin 4)) :
    ∃ 𝓛 : Finset GridCell, Short (un (Sg ι ι' κ)) L 𝓛 S Q w d₀ K N c0 C0
      (fun σ k => rz A B C D σ (e k)) (fun k y => ENNReal.ofReal √(rd A B C D (e k) y))
      (fun k => ro (sz (32 * av L (Fab A B 0) Q)) (sz (32 * av L (Fab A B 1) Q)) (sz (2 * c₁)) (sz (2 * c₁)) (e k)) 4 := by
  have hInc : ∀ I ∈ Inc L H (Fab A B) Q, I ∈ H ∧ cellInterval L I ⊆ cellInterval L Q := fun I hI =>
    ⟨(mem_filter.1 hI).1, (mem_filter.1 hI).2.1⟩
  obtain ⟨𝓛, h1, h2, h3⟩ := leaves_ex (inc_root hQ) (fun I hI => (hInc I hI).2) (inc_up hH.conv hQ)
    fun I hI => hH.dep I (hInc I hI).1
  have t32 : (32 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have t2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hav : ∀ i, av L (Fab A B i) Q ≠ ⊤ := fun i => av_ne (hG.fin _ i)
  have size : ∀ J ∈ 𝓛, ∀ r : Fin 4, ∫⁻ y in cellInterval L J, ENNReal.ofReal (rd A B C D r y) ≤
      ((ro (sz (32 * av L (Fab A B 0) Q)) (sz (32 * av L (Fab A B 1) Q)) (sz (2 * c₁)) (sz (2 * c₁)) r : ℝ≥0) : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal (L.scale J.1) := by
    intro J hJ r
    obtain ⟨I, hI, hd, hs⟩ := h2 J hJ
    have side : ∀ i, ∫⁻ y in cellInterval L J, Fab A B i y ≤ 32 * av L (Fab A B i) Q * ENNReal.ofReal (L.scale J.1) := by
      intro i
      refine (child_av hd hs (inc_av hI i)).trans (le_of_eq ?_)
      rw [← mul_assoc (2 : ℝ≥0∞) 16]
      congr 2
      norm_num
    match r with
    | 0 =>
      have h4 := side 0
      show ∫⁻ y in cellInterval L J, ENNReal.ofReal (na A y) ≤ (sz (32 * av L (Fab A B 0) Q) : ℝ≥0∞) ^ 2 * _
      rw [sz_sq (ENNReal.mul_ne_top t32 (hav 0))]
      exact h4
    | 1 =>
      have h4 := side 1
      show ∫⁻ y in cellInterval L J, ENNReal.ofReal (nb B y) ≤ (sz (32 * av L (Fab A B 1) Q) : ℝ≥0∞) ^ 2 * _
      rw [sz_sq (ENNReal.mul_ne_top t32 (hav 1))]
      exact h4
    | 2 =>
      show ∫⁻ y in cellInterval L J, ENNReal.ofReal (nb C y) ≤ (sz (2 * c₁) : ℝ≥0∞) ^ 2 * _
      rw [sz_sq (ENNReal.mul_ne_top t2 hc₁)]
      exact child_av hd hs (hC.bd I (hInc I hI).1)
    | 3 =>
      show ∫⁻ y in cellInterval L J, ENNReal.ofReal (‖D y‖ ^ 2) ≤ (sz (2 * c₁) : ℝ≥0∞) ^ 2 * _
      rw [sz_sq (ENNReal.mul_ne_top t2 hc₁)]
      exact child_av hd hs (hC.other I (hInc I hI).1)
  refine ⟨𝓛, ?_⟩
  constructor
  · exact h1
  · exact fun I hI => hH.dep I (hH.sub (hS I hI).1)
  · obtain ⟨n, hn⟩ := hN
    exact ⟨n, fun I hI => hn I (hS I hI).1⟩
  · exact fun I hI => (hInc I (hS I hI).2).2
  · exact fun I hI => h3 I (hS I hI).2
  · exact fun I hI => hw I (hS I hI).1
  · exact fun σ k => rz_meas hG.mA hG.mB hG.mC hG.mD σ (e k)
  · exact fun k => (rd_meas hG.mA hG.mB hG.mC hG.mD (e k)).sqrt.ennreal_ofReal
  · intro J hJ k
    have h4 : ∀ y, ENNReal.ofReal √(rd A B C D (e k) y) ^ 2 = ENNReal.ofReal (rd A B C D (e k) y) := fun y =>
      sqrt_sq_enn (rd_nonneg (e k) y)
    have h5 := size J hJ (e k)
    rw [← lintegral_congr h4] at h5
    exact h5
  · exact fun k y => (rz_mom (e k) y).1
  · exact fun k y => (rz_mom (e k) y).2

/-- The constant of the near-band estimate. -/
def Knb (q c0 C0 : ℝ) (K N : ℕ) (Cq c₁ : ℝ≥0∞) : ℝ≥0∞ :=
  (1 + localFormConstant c0 C0 q N) * Cq * ENNReal.ofReal (1 + Real.log ((K : ℝ) + 2)) *
    ENNReal.ofReal (((K : ℝ) + 2) ^ (11 * (q - 2))) * (64 * c₁)

/-- The coupled near-band form at a use: the band sum is formed inside. -/
def nbf (L : GridLattice) (w : GridCell → ℝ → ℝ → ℂ) (e : Equiv.Perm (Fin 4)) (A : κ → ℝ → ℂ) (B : ℝ → ℂ) (C : κ → ℝ → ℂ)
    (D : ℝ → ℂ) (I : GridCell) : ℂ :=
  ∑ p, fourLinearLocalForm (L.scale I.1) (w I) fun k => ro (A p) B (C p) D (e k)

private theorem mem_filter_dec' {α : Type*} {s : Finset α} {p : α → Prop} {dp : DecidablePred p} {a : α}
    (h : a ∈ @Finset.filter α p dp s) : a ∈ s ∧ p a := Finset.mem_filter.1 h

/-- **The near-band sum over one piece**, by Lemma 7.2 for the randomized inputs. -/
theorem piece_bound (h72 : L72 q c0 C0 4 Cq) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hG : Good A B C D) (hH : Hull L H U d₀ K)
    (hC : Cpl L H C D c₁) (hc₁ : c₁ ≠ ⊤) (hN : CellDepthRange U N) (hw : ∀ I ∈ U, AdmissibleKernel L I c0 C0 (w I))
    (hQ : Sel L H (Fab A B) Q) (hS : ∀ I ∈ S, I ∈ U ∧ I ∈ Inc L H (Fab A B) Q) (e : Equiv.Perm (Fin 4))
    (pa : GridCell → ι) (pb : GridCell → ι') :
    ∑ I ∈ S, ENNReal.ofReal (L.scale I.1) *
        ENNReal.ofReal ‖nbf L w e (A (pa I)) (B (pb I)) C D I‖ ≤
      Knb q c0 C0 K N Cq c₁ * (ENNReal.ofReal (L.scale Q.1) *
        (av L (Fab A B 0) Q ^ (1 / 2 : ℝ) * av L (Fab A B 1) Q ^ (1 / 2 : ℝ))) := by
  haveI : IsProbabilityMeasure (un (Sg ι ι' κ)) := un_prob
  obtain ⟨𝓛, hSh⟩ := piece_short (w := w) hG hH hC hc₁ hN hw hQ hS e
  have h1 := h72 (Sg ι ι' κ) (un (Sg ι ι' κ)) L 𝓛 S Q w d₀ K N _ _ _ hSh
  rw [sz_prod (av_ne (hG.fin _ 0)) (av_ne (hG.fin _ 1)) hc₁ e] at h1
  have h2 : ∀ I ∈ S, ENNReal.ofReal (L.scale I.1) *
      ENNReal.ofReal ‖nbf L w e (A (pa I)) (B (pb I)) C D I‖ ≤ ∫⁻ σ, ENNReal.ofReal (L.scale I.1) *
        ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) fun k => rz A B C D σ (e k)‖ ∂(un (Sg ι ι' κ)) := by
    intro I hI
    rw [lintegral_const_mul _ Measurable.of_discrete]
    exact mul_le_mul_right (rz_le (admissible_of_gridCell hc0 hC0 (hw I (hS I hI).1)) e hG.mA hG.mB hG.mC hG.mD hG.sA hG.sB
      hG.sC hG.sD (pa I) (pb I)) _
  have h3 : ∑ I ∈ S, ∫⁻ σ, ENNReal.ofReal (L.scale I.1) *
      ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) fun k => rz A B C D σ (e k)‖ ∂(un (Sg ι ι' κ)) =
        ∫⁻ σ, ∑ I ∈ S, ENNReal.ofReal (L.scale I.1) *
          ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) fun k => rz A B C D σ (e k)‖ ∂(un (Sg ι ι' κ)) :=
    (lintegral_finsetSum _ fun I _ => Measurable.of_discrete).symm
  refine ((sum_le_sum h2).trans (le_of_eq h3)).trans (h1.trans (le_of_eq ?_))
  unfold Knb
  ring

end Piece

end

end TrilinearHilbert.Manuscript.Near

/-!
# Proposition 7.5 (p. 62): the near-band estimate (19)

"Let `a_Q, b_Q` be the two side stack sizes at the piece root.  On every `x ∈ E_Q`, including a missing or stopped branch, the
retained hull maxima satisfy `a_Q b_Q ≤ √(m_{a,ν}(x) m_{b,ν}(x))`. … Hence
`∑_{ν,Q} |Q| a_Q b_Q ≤ C ∫_R ∑_ν √(m_{a,ν} m_{b,ν}) ≤ C ∫_R (∑_ν m_{a,ν})^{1/2} (∑_ν m_{b,ν})^{1/2}`."

* `hmx` — the hull maximum of the averages of a squared stack norm; `hmx_ge`;
* `cover_sum` — a sum over covered elements; `eg_len` — `|Q| ≤ 2 |E_Q|`;
* `sels` — the piece roots; `gfn`, `gfn_le` — the pointwise comparison with the hull maxima;
* `charge` — the sum of `|Q| a_Q b_Q`;
* **`near_sum`** — the near-band sum over all indices `ν` and all uses, with the caps of the hull maxima.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open ShortBlock (cell_meas cell_vol cs_fin)
open scoped ENNReal NNReal Classical

noncomputable section

/-! ### Hull maxima -/

/-- **The hull maximum** of the averages of `f` at the point `x`. -/
def hmx (L : GridLattice) (H : Finset GridCell) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  H.sup fun C => if x ∈ cellInterval L C then av L f C else 0

theorem hmx_ge {L : GridLattice} {H : Finset GridCell} {f : ℝ → ℝ≥0∞} {x : ℝ} {Q : GridCell} (hQ : Q ∈ H)
    (hx : x ∈ cellInterval L Q) : av L f Q ≤ hmx L H f x := by
  have h1 : (if x ∈ cellInterval L Q then av L f Q else 0) ≤ hmx L H f x :=
    le_sup (f := fun C => if x ∈ cellInterval L C then av L f C else 0) hQ
  rwa [if_pos hx] at h1

/-- The hull maximum is monotone in the hull. -/
theorem hmx_mono {L : GridLattice} {H H' : Finset GridCell} (h : H ⊆ H') (f : ℝ → ℝ≥0∞) (x : ℝ) :
    hmx L H f x ≤ hmx L H' f x := sup_mono h

/-- A sum over elements each of which belongs to one of the parts. -/
theorem cover_sum {α β : Type*} {U : Finset α} {S : Finset β} (p : β → α → Prop) (X : α → ℝ≥0∞)
    (h : ∀ I ∈ U, ∃ Q ∈ S, p Q I) : ∑ I ∈ U, X I ≤ ∑ Q ∈ S, ∑ I ∈ U.filter (fun I => p Q I), X I := by
  have h1 : ∑ Q ∈ S, ∑ I ∈ U.filter (fun I => p Q I), X I = ∑ I ∈ U, ∑ Q ∈ S, if p Q I then X I else 0 := by
    exact (sum_congr rfl fun Q _ => sum_filter (fun I => p Q I) X).trans sum_comm
  rw [h1]
  refine sum_le_sum fun I hI => ?_
  obtain ⟨Q, hQ, hp⟩ := h I hI
  have h2 : (if p Q I then X I else 0) ≤ ∑ Q ∈ S, if p Q I then X I else 0 :=
    single_le_sum (f := fun Q => if p Q I then X I else 0) (fun _ _ => zero_le) hQ
  rwa [if_pos hp] at h2

section One

variable {L : GridLattice} {H : Finset GridCell} {F : Fin 2 → ℝ → ℝ≥0∞} {Q : GridCell} {d₀ : ℤ}

theorem eg_len (hfin : ∀ i, ∫⁻ y in cellInterval L Q, F i y ≠ ⊤) :
    ENNReal.ofReal (L.scale Q.1) ≤ 2 * volume (Eg L H F Q) := by
  have h1 := eg_size (H := H) hfin
  have h2 : 7 * ENNReal.ofReal (L.scale Q.1) ≤ 7 * (2 * volume (Eg L H F Q)) := by
    refine h1.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (by norm_num) _
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

variable (L H F) in
/-- The piece roots. -/
def sels : Finset GridCell := H.filter fun Q => Sel L H F Q

variable (L H F) in
/-- The product of the two root sizes on the sets `E_Q`. -/
def gfn (x : ℝ) : ℝ≥0∞ := ∑ Q ∈ sels L H F, (Eg L H F Q).indicator
  (fun _ => av L (F 0) Q ^ (1 / 2 : ℝ) * av L (F 1) Q ^ (1 / 2 : ℝ)) x

/-- **The pointwise comparison with the hull maxima.** -/
theorem gfn_le (hd : ∀ C ∈ H, d₀ ≤ C.1) (x : ℝ) :
    gfn L H F x ≤ hmx L H (F 0) x ^ (1 / 2 : ℝ) * hmx L H (F 1) x ^ (1 / 2 : ℝ) := by
  unfold gfn
  by_cases h : ∃ Q ∈ sels L H F, x ∈ Eg L H F Q
  · obtain ⟨Q, hQ, hx⟩ := h
    obtain ⟨h1, h2⟩ := mem_filter.1 hQ
    have h3 : ∀ Q' ∈ sels L H F, Q' ≠ Q → (Eg L H F Q').indicator
        (fun _ => av L (F 0) Q' ^ (1 / 2 : ℝ) * av L (F 1) Q' ^ (1 / 2 : ℝ)) x = 0 := by
      intro Q' hQ' hne
      have h4 : x ∉ Eg L H F Q' := fun hx' =>
        Set.disjoint_left.1 (eg_disj hd (mem_filter.1 hQ').2 h2 hne) hx' hx
      exact Set.indicator_of_notMem h4 _
    have h5 : ∑ Q' ∈ sels L H F, (Eg L H F Q').indicator
        (fun _ => av L (F 0) Q' ^ (1 / 2 : ℝ) * av L (F 1) Q' ^ (1 / 2 : ℝ)) x =
          av L (F 0) Q ^ (1 / 2 : ℝ) * av L (F 1) Q ^ (1 / 2 : ℝ) := by
      rw [sum_eq_single_of_mem Q hQ h3]
      exact Set.indicator_of_mem hx _
    rw [h5]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (hmx_ge h1 hx.1) (by norm_num))
      (ENNReal.rpow_le_rpow (hmx_ge h1 hx.1) (by norm_num))
  · have h1 : ∑ Q ∈ sels L H F, (Eg L H F Q).indicator
        (fun _ => av L (F 0) Q ^ (1 / 2 : ℝ) * av L (F 1) Q ^ (1 / 2 : ℝ)) x = 0 :=
      sum_eq_zero fun Q hQ => Set.indicator_of_notMem (fun hx => h ⟨Q, hQ, hx⟩) _
    rw [h1]
    exact zero_le

theorem gfn_meas : Measurable (gfn L H F) := by
  have h1 : Measurable fun x => ∑ Q ∈ sels L H F, (Eg L H F Q).indicator
      (fun _ => av L (F 0) Q ^ (1 / 2 : ℝ) * av L (F 1) Q ^ (1 / 2 : ℝ)) x :=
    Finset.measurable_sum _ fun Q _ => measurable_const.indicator eg_meas
  exact h1

/-- The sum of `|Q| a_Q b_Q` over the pieces of one hull. -/
theorem charge_one (hfin : ∀ Q, ∀ i, ∫⁻ y in cellInterval L Q, F i y ≠ ⊤) :
    ∑ Q ∈ sels L H F, ENNReal.ofReal (L.scale Q.1) * (av L (F 0) Q ^ (1 / 2 : ℝ) * av L (F 1) Q ^ (1 / 2 : ℝ)) ≤
      2 * ∫⁻ x, gfn L H F x := by
  have h1 : ∫⁻ x, gfn L H F x = ∑ Q ∈ sels L H F, (av L (F 0) Q ^ (1 / 2 : ℝ) * av L (F 1) Q ^ (1 / 2 : ℝ)) *
      volume (Eg L H F Q) := by
    have hm : ∀ Q ∈ sels L H F, Measurable ((Eg L H F Q).indicator
        fun _ => av L (F 0) Q ^ (1 / 2 : ℝ) * av L (F 1) Q ^ (1 / 2 : ℝ)) := fun Q _ => measurable_const.indicator eg_meas
    unfold gfn
    rw [lintegral_finsetSum _ hm]
    exact sum_congr rfl fun Q _ => lintegral_indicator_const eg_meas _
  rw [h1, mul_sum]
  refine sum_le_sum fun Q _ => ?_
  calc ENNReal.ofReal (L.scale Q.1) * (av L (F 0) Q ^ (1 / 2 : ℝ) * av L (F 1) Q ^ (1 / 2 : ℝ)) ≤
        2 * volume (Eg L H F Q) * (av L (F 0) Q ^ (1 / 2 : ℝ) * av L (F 1) Q ^ (1 / 2 : ℝ)) :=
        mul_le_mul_left (eg_len (hfin Q)) _
    _ = 2 * ((av L (F 0) Q ^ (1 / 2 : ℝ) * av L (F 1) Q ^ (1 / 2 : ℝ)) * volume (Eg L H F Q)) := by ring

/-- The comparison function vanishes outside the root. -/
theorem gfn_out {Rt : GridCell} (hR : ∀ C ∈ H, cellInterval L C ⊆ cellInterval L Rt) {x : ℝ} (hx : x ∉ cellInterval L Rt) :
    gfn L H F x = 0 :=
  sum_eq_zero fun Q hQ => Set.indicator_of_notMem (s := Eg L H F Q) (fun h => hx (hR Q (mem_filter.1 hQ).1 h.1)) _

end One

/-! ### All indices -/

section All

variable {𝒱 : Type*} [Fintype 𝒱] {L : GridLattice} {Rt : GridCell} {H U : 𝒱 → Finset GridCell} {d₀ : 𝒱 → ℤ} {K N : ℕ}

/-- **The sum of `|Q| a_Q b_Q`** over all indices and all pieces, when the hull maxima have joint caps. -/
theorem charge {F : 𝒱 → Fin 2 → ℝ → ℝ≥0∞} (hd : ∀ ν, ∀ C ∈ H ν, d₀ ν ≤ C.1)
    (hR : ∀ ν, ∀ C ∈ H ν, cellInterval L C ⊆ cellInterval L Rt)
    (hfin : ∀ ν Q, ∀ i, ∫⁻ y in cellInterval L Q, F ν i y ≠ ⊤) {Ea Eb : ℝ≥0∞} (ha : ∀ x, ∑ ν, hmx L (H ν) (F ν 0) x ≤ Ea)
    (hb : ∀ x, ∑ ν, hmx L (H ν) (F ν 1) x ≤ Eb) :
    ∑ ν, ∑ Q ∈ sels L (H ν) (F ν), ENNReal.ofReal (L.scale Q.1) *
        (av L (F ν 0) Q ^ (1 / 2 : ℝ) * av L (F ν 1) Q ^ (1 / 2 : ℝ)) ≤
      2 * (Ea ^ (1 / 2 : ℝ) * Eb ^ (1 / 2 : ℝ) * ENNReal.ofReal (L.scale Rt.1)) := by
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : ∀ x, ∑ ν, gfn L (H ν) (F ν) x ≤
      (cellInterval L Rt).indicator (fun _ => Ea ^ (1 / 2 : ℝ) * Eb ^ (1 / 2 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ cellInterval L Rt
    · rw [Set.indicator_of_mem hx]
      calc ∑ ν, gfn L (H ν) (F ν) x ≤
            ∑ ν, hmx L (H ν) (F ν 0) x ^ (1 / 2 : ℝ) * hmx L (H ν) (F ν 1) x ^ (1 / 2 : ℝ) :=
            sum_le_sum fun ν _ => gfn_le (hd ν) x
        _ ≤ (∑ ν, hmx L (H ν) (F ν 0) x) ^ (1 / 2 : ℝ) * (∑ ν, hmx L (H ν) (F ν 1) x) ^ (1 / 2 : ℝ) :=
            cs_fin univ (fun ν => hmx L (H ν) (F ν 0) x) fun ν => hmx L (H ν) (F ν 1) x
        _ ≤ Ea ^ (1 / 2 : ℝ) * Eb ^ (1 / 2 : ℝ) :=
            mul_le_mul' (ENNReal.rpow_le_rpow (ha x) half) (ENNReal.rpow_le_rpow (hb x) half)
    · have h2 : ∑ ν, gfn L (H ν) (F ν) x = 0 := sum_eq_zero fun ν _ => gfn_out (hR ν) hx
      rw [h2]
      exact zero_le
  calc ∑ ν, ∑ Q ∈ sels L (H ν) (F ν), ENNReal.ofReal (L.scale Q.1) *
        (av L (F ν 0) Q ^ (1 / 2 : ℝ) * av L (F ν 1) Q ^ (1 / 2 : ℝ)) ≤ ∑ ν, 2 * ∫⁻ x, gfn L (H ν) (F ν) x :=
        sum_le_sum fun ν _ => charge_one (hfin ν)
    _ = 2 * ∫⁻ x, ∑ ν, gfn L (H ν) (F ν) x := by
        have hm : ∀ ν ∈ (univ : Finset 𝒱), Measurable (gfn L (H ν) (F ν)) := fun ν _ => gfn_meas
        rw [lintegral_finsetSum _ hm, mul_sum]
    _ ≤ 2 * ∫⁻ x, (cellInterval L Rt).indicator (fun _ => Ea ^ (1 / 2 : ℝ) * Eb ^ (1 / 2 : ℝ)) x :=
        mul_le_mul_right (lintegral_mono h1) _
    _ = 2 * (Ea ^ (1 / 2 : ℝ) * Eb ^ (1 / 2 : ℝ) * ENNReal.ofReal (L.scale Rt.1)) := by
        rw [lintegral_indicator_const (cell_meas L Rt), cell_vol]

variable {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] {A : 𝒱 → ι → κ → ℝ → ℂ} {B : 𝒱 → ι' → ℝ → ℂ}
  {C : 𝒱 → κ → ℝ → ℂ} {D : 𝒱 → ℝ → ℂ} {q c0 C0 : ℝ} {c₁ Cq : ℝ≥0∞} {w : 𝒱 → GridCell → ℝ → ℝ → ℂ}

/-- **The near-band estimate.**  `ν` are the group, the block and the fixed configuration; `A ν`, `B ν` are the fixed stacks of
the two sides, of which the positions `pa ν I`, `pb ν I` are selected at the use `I`; `C ν`, `D ν` are the frozen complements,
with bounded sizes on the hull; `Ea`, `Eb` are the joint caps of the hull maxima.  The band sum is formed inside every cell
contribution, and the absolute values are taken at every cell. -/
theorem near_sum (h72 : L72 q c0 C0 4 Cq) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hG : ∀ ν, Good (A ν) (B ν) (C ν) (D ν))
    (hH : ∀ ν, Hull L (H ν) (U ν) (d₀ ν) K) (hC : ∀ ν, Cpl L (H ν) (C ν) (D ν) c₁) (hc₁ : c₁ ≠ ⊤)
    (hN : ∀ ν, CellDepthRange (U ν) N) (hw : ∀ ν, ∀ I ∈ U ν, AdmissibleKernel L I c0 C0 (w ν I))
    (hR : ∀ ν, ∀ J ∈ H ν, cellInterval L J ⊆ cellInterval L Rt) (e : Equiv.Perm (Fin 4)) (pa : 𝒱 → GridCell → ι)
    (pb : 𝒱 → GridCell → ι') {Ea Eb : ℝ≥0∞} (ha : ∀ x, ∑ ν, hmx L (H ν) (fun y => ENNReal.ofReal (na (A ν) y)) x ≤ Ea)
    (hb : ∀ x, ∑ ν, hmx L (H ν) (fun y => ENNReal.ofReal (nb (B ν) y)) x ≤ Eb) :
    ∑ ν, ∑ I ∈ U ν, ENNReal.ofReal (L.scale I.1) *
        ENNReal.ofReal ‖nbf L (w ν) e (A ν (pa ν I)) (B ν (pb ν I)) (C ν) (D ν) I‖ ≤
      Knb q c0 C0 K N Cq c₁ * (2 * (Ea ^ (1 / 2 : ℝ) * Eb ^ (1 / 2 : ℝ) * ENNReal.ofReal (L.scale Rt.1))) := by
  have h1 : ∀ ν, ∑ I ∈ U ν, ENNReal.ofReal (L.scale I.1) *
      ENNReal.ofReal ‖nbf L (w ν) e (A ν (pa ν I)) (B ν (pb ν I)) (C ν) (D ν) I‖ ≤
        Knb q c0 C0 K N Cq c₁ * ∑ Q ∈ sels L (H ν) (Fab (A ν) (B ν)), ENNReal.ofReal (L.scale Q.1) *
          (av L (Fab (A ν) (B ν) 0) Q ^ (1 / 2 : ℝ) * av L (Fab (A ν) (B ν) 1) Q ^ (1 / 2 : ℝ)) := by
    intro ν
    refine (cover_sum (S := sels L (H ν) (Fab (A ν) (B ν))) (fun Q I => I ∈ Inc L (H ν) (Fab (A ν) (B ν)) Q) _
      fun I hI => ?_).trans ?_
    · obtain ⟨Q, hQ, hI'⟩ := sel_cover (F := Fab (A ν) (B ν)) ((hH ν).sub hI)
      exact ⟨Q, mem_filter.2 ⟨hQ.mem, hQ⟩, hI'⟩
    · rw [mul_sum]
      refine sum_le_sum fun Q hQ => ?_
      exact piece_bound h72 hc0 hC0 (hG ν) (hH ν) (hC ν) hc₁ (hN ν) (hw ν) (mem_filter.1 hQ).2
        (fun I hI => ⟨(mem_filter_dec' hI).1, (mem_filter_dec' hI).2⟩) e (pa ν) (pb ν)
  refine (sum_le_sum fun ν _ => h1 ν).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_right (charge (F := fun ν => Fab (A ν) (B ν)) (d₀ := d₀) (fun ν J hJ => ((hH ν).dep J hJ).1) hR
    (fun ν Q => (hG ν).fin _) ha hb) _

end All

end

end TrilinearHilbert.Manuscript.Near

/-!
# Section 7.6 (pp. 61–62): hulls and common cuts

"All fixed stack functions are kept unchanged when uses are subsequently removed. … At depth `s` sum the suprema over the hull
ancestors of depth at most `s` and stop at the first threshold crossing.  Remove that cell and its descendants from every
original summation set. … Combine these cuts with the first-crossing cuts for the partial power-cost budgets …, by taking
their union."

A cut is a finite set `𝒟` of cells; a cell is kept if it does not lie in a cell of `𝒟`.

* `Kp`, `kp_mono` — kept cells; further cuts keep fewer cells;
* `anc`, `hul`, `mem_hul`, **`hul_hull`** — the hull of a set of uses: the cells between two uses;
* **`path_cut`** — the first-crossing cut for a square budget: a path cap on the kept cells;
* `Ucap`, **`hull_cut`** — the first-crossing cut for the hull maxima of a family of stacks: the joint cap, with the
  logarithmic loss.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open ShortBlock (cell_meas cell_vol)
open Native (cell_subset_of_overlap cell_disjoint firstBadCells first_bad_mem first_bad_disjoint first_bad_covers)
open scoped ENNReal NNReal Classical

noncomputable section

variable {L : GridLattice}

/-! ### Kept cells -/

/-- **The cell `I` is kept** by the cut `𝒟`. -/
def Kp (L : GridLattice) (𝒟 : Finset GridCell) (I : GridCell) : Prop := ¬ ∃ D ∈ 𝒟, cellInterval L I ⊆ cellInterval L D

/-- Further cuts keep fewer cells. -/
theorem kp_mono {𝒟 𝒟' : Finset GridCell} (h : 𝒟 ⊆ 𝒟') {I : GridCell} (hI : Kp L 𝒟' I) : Kp L 𝒟 I := by
  rintro ⟨D, hD, hs⟩
  exact hI ⟨D, h hD, hs⟩

/-- The ancestors of a kept cell are kept. -/
theorem kp_up {𝒟 : Finset GridCell} {I J : GridCell} (hs : cellInterval L I ⊆ cellInterval L J) (hI : Kp L 𝒟 I) : Kp L 𝒟 J := by
  rintro ⟨D, hD, h⟩
  exact hI ⟨D, hD, hs.trans h⟩

/-! ### Hulls -/

/-- The ancestor of depth `d`. -/
def anc (L : GridLattice) (I : GridCell) (d : ℤ) : GridCell :=
  if h : d ≤ I.1 then (Native.cell_ancestor_exists L I d h).choose else I

theorem anc_eq {I J : GridCell} (hs : cellInterval L I ⊆ cellInterval L J) : anc L I J.1 = J := by
  have h : J.1 ≤ I.1 := dep_of_sub hs
  have h1 := (Native.cell_ancestor_exists L I J.1 h).choose_spec
  have h2 : anc L I J.1 = (Native.cell_ancestor_exists L I J.1 h).choose := dif_pos h
  rw [h2]
  by_contra hne
  exact Set.disjoint_left.1 (cell_disjoint L _ J h1.1 hne) (h1.2 (left_mem L I)) (hs (left_mem L I))

/-- **The hull of a set of uses**: the cells between two uses. -/
def hul (L : GridLattice) (U : Finset GridCell) (d₀ : ℤ) (K : ℕ) : Finset GridCell :=
  ((U ×ˢ Finset.Ico d₀ (d₀ + K)).image fun x => anc L x.1 x.2).filter fun J =>
    ∃ I ∈ U, ∃ R ∈ U, cellInterval L I ⊆ cellInterval L J ∧ cellInterval L J ⊆ cellInterval L R

variable {U : Finset GridCell} {d₀ : ℤ} {K : ℕ}

theorem mem_hul (hU : ∀ I ∈ U, d₀ ≤ I.1 ∧ I.1 < d₀ + K) (J : GridCell) :
    J ∈ hul L U d₀ K ↔ ∃ I ∈ U, ∃ R ∈ U, cellInterval L I ⊆ cellInterval L J ∧ cellInterval L J ⊆ cellInterval L R := by
  constructor
  · exact fun h => (mem_filter.1 h).2
  · rintro ⟨I, hI, R, hR, h1, h2⟩
    have h3 := dep_of_sub h1
    have h4 := dep_of_sub h2
    have h5 := hU I hI
    have h6 := hU R hR
    refine mem_filter.2 ⟨mem_image.2 ⟨(I, J.1), mem_product.2 ⟨hI, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩, anc_eq h1⟩, ?_⟩
    exact ⟨I, hI, R, hR, h1, h2⟩

/-- **The hull is convex** and contains the uses. -/
theorem hul_hull (hU : ∀ I ∈ U, d₀ ≤ I.1 ∧ I.1 < d₀ + K) : Hull L (hul L U d₀ K) U d₀ K := by
  refine ⟨fun I hI => (mem_hul hU I).2 ⟨I, hI, I, hI, Set.Subset.rfl, Set.Subset.rfl⟩, ?_, ?_⟩
  · intro C hC Q hQ J h1 h2
    obtain ⟨I, hI, _, _, h3, _⟩ := (mem_hul hU C).1 hC
    obtain ⟨_, _, R, hR, _, h4⟩ := (mem_hul hU Q).1 hQ
    exact (mem_hul hU J).2 ⟨I, hI, R, hR, h3.trans h1, h2.trans h4⟩
  · intro C hC
    obtain ⟨I, hI, R, hR, h1, h2⟩ := (mem_hul hU C).1 hC
    have h3 := dep_of_sub h1
    have h4 := dep_of_sub h2
    have h5 := hU I hI
    have h6 := hU R hR
    omega

theorem hul_mono {U' : Finset GridCell} (hU : ∀ I ∈ U, d₀ ≤ I.1 ∧ I.1 < d₀ + K) (h : U' ⊆ U) :
    hul L U' d₀ K ⊆ hul L U d₀ K := by
  intro J hJ
  obtain ⟨I, hI, R, hR, h1, h2⟩ := (mem_hul (fun I hI => hU I (h hI)) J).1 hJ
  exact (mem_hul hU J).2 ⟨I, h hI, R, h hR, h1, h2⟩

/-- The union of the hull cells is the union of the uses. -/
theorem hul_union (hU : ∀ I ∈ U, d₀ ≤ I.1 ∧ I.1 < d₀ + K) :
    (⋃ J ∈ hul L U d₀ K, cellInterval L J) ⊆ ⋃ I ∈ U, cellInterval L I := by
  intro x hx
  obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨_, _, R, hR, _, h2⟩ := (mem_hul hU J).1 hJ
  exact Set.mem_iUnion₂.2 ⟨R, hR, h2 hxJ⟩

/-! ### Path caps for square budgets -/

/-- The sum of the weights of the cells containing a point. -/
def psum (L : GridLattice) (T : Finset GridCell) (X : GridCell → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∑ I ∈ T, (cellInterval L I).indicator (fun _ => X I) x

theorem psum_eq (T : Finset GridCell) (X : GridCell → ℝ≥0∞) (x : ℝ) :
    psum L T X x = ∑ I ∈ T.filter (fun I => x ∈ cellInterval L I), X I := by
  unfold psum
  rw [sum_filter]
  refine sum_congr rfl fun I _ => ?_
  by_cases h : x ∈ cellInterval L I
  · rw [Set.indicator_of_mem h, if_pos h]
  · rw [Set.indicator_of_notMem h, if_neg h]

theorem psum_int (T : Finset GridCell) (X : GridCell → ℝ≥0∞) :
    ∫⁻ x, psum L T X x = ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * X I := by
  have hm : ∀ I ∈ T, Measurable ((cellInterval L I).indicator fun _ => X I) := fun I _ =>
    measurable_const.indicator (cell_meas L I)
  unfold psum
  rw [lintegral_finsetSum _ hm]
  refine sum_congr rfl fun I _ => ?_
  rw [lintegral_indicator_const (cell_meas L I), cell_vol, mul_comm]

/-- **The first-crossing cut for a square budget.**  The weights `X` have the integrated budget `B ρ`.  After a cut of total
length at most `ρ / t`, the sum of the weights along every path of kept cells is at most `t B`. -/
theorem path_cut (T : Finset GridCell) (X : GridCell → ℝ≥0∞) {B ρ t : ℝ≥0∞} (hB0 : B ≠ 0) (hBt : B ≠ ⊤) (ht0 : t ≠ 0)
    (htt : t ≠ ⊤) (h : ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * X I ≤ B * ρ) :
    ∃ 𝒟 : Finset GridCell, 𝒟 ⊆ T ∧ ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ ρ / t ∧
      ∀ T' ⊆ T, (∀ I ∈ T', Kp L 𝒟 I) → ∀ x, psum L T' X x ≤ t * B := by
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset GridCell, bad = T.filter fun J =>
    t * B < ∑ I ∈ T.filter (fun I => cellInterval L J ⊆ cellInterval L I), X I := ⟨_, rfl⟩
  refine ⟨firstBadCells L bad, ?_, ?_, ?_⟩
  · intro J hJ
    have h1 := ((first_bad_mem L bad J).1 hJ).1
    rw [hbad] at h1
    exact (mem_filter.1 h1).1
  · have h1 : ∀ D ∈ firstBadCells L bad, t * B * ENNReal.ofReal (L.scale D.1) ≤ ∫⁻ x in cellInterval L D, psum L T X x := by
      intro D hD
      have h2 := ((first_bad_mem L bad D).1 hD).1
      rw [hbad] at h2
      have h3 := (mem_filter.1 h2).2.le
      have h4 : ∀ x ∈ cellInterval L D, t * B ≤ psum L T X x := by
        intro x hx
        rw [psum_eq]
        refine h3.trans (sum_le_sum_of_subset fun I hI => ?_)
        exact mem_filter.2 ⟨(mem_filter.1 hI).1, (mem_filter.1 hI).2 hx⟩
      calc t * B * ENNReal.ofReal (L.scale D.1) = ∫⁻ _ in cellInterval L D, t * B := by rw [setLIntegral_const, cell_vol]
        _ ≤ ∫⁻ x in cellInterval L D, psum L T X x := setLIntegral_mono' (cell_meas L D) h4
    have h5 : t * B * ∑ D ∈ firstBadCells L bad, ENNReal.ofReal (L.scale D.1) ≤ B * ρ := by
      calc t * B * ∑ D ∈ firstBadCells L bad, ENNReal.ofReal (L.scale D.1) =
            ∑ D ∈ firstBadCells L bad, t * B * ENNReal.ofReal (L.scale D.1) := mul_sum _ _ _
        _ ≤ ∑ D ∈ firstBadCells L bad, ∫⁻ x in cellInterval L D, psum L T X x := sum_le_sum h1
        _ = ∫⁻ x in ⋃ D ∈ firstBadCells L bad, cellInterval L D, psum L T X x :=
            (lintegral_biUnion_finset (first_bad_disjoint L bad) (fun D _ => cell_meas L D) _).symm
        _ ≤ ∫⁻ x, psum L T X x := setLIntegral_le_lintegral _ _
        _ ≤ B * ρ := (le_of_eq (psum_int T X)).trans h
    have h6 : B * ((∑ D ∈ firstBadCells L bad, ENNReal.ofReal (L.scale D.1)) * t) ≤ B * ρ := by
      refine le_trans (le_of_eq ?_) h5
      ring
    exact (ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl htt)).2 ((ENNReal.mul_le_mul_iff_right hB0 hBt).1 h6)
  · intro T' hT' hK x
    rw [psum_eq]
    rcases (T'.filter fun I => x ∈ cellInterval L I).eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty]
      exact zero_le
    · obtain ⟨I₀, hI₀, hmax⟩ := exists_max_image _ (fun I : GridCell => I.1) hne
      obtain ⟨h1, h2⟩ := mem_filter.1 hI₀
      have h3 : ¬ t * B < ∑ I ∈ T.filter (fun I => cellInterval L I₀ ⊆ cellInterval L I), X I := by
        intro hlt
        have h4 : I₀ ∈ bad := by
          rw [hbad]
          exact mem_filter.2 ⟨hT' h1, hlt⟩
        exact hK I₀ h1 (first_bad_covers L bad I₀ h4)
      refine le_trans (sum_le_sum_of_subset fun I hI => ?_) (not_lt.1 h3)
      obtain ⟨h5, h6⟩ := mem_filter.1 hI
      exact mem_filter.2 ⟨hT' h5, cell_subset_of_overlap L I₀ I (hmax I hI) ⟨x, h2, h6⟩⟩

/-! ### Joint caps for hull maxima -/

/-- The logarithm in the joint cap. -/
def lgc (t M : ℝ≥0) : ℝ≥0 := Real.toNNReal (2 + Real.log (2 + (t : ℝ) * (M : ℝ)) / Real.log 2)

/-- **The joint cap** of the hull maxima. -/
def Ucap (t M E : ℝ≥0) : ℝ≥0 := t * lgc t M * E

theorem lgc_ne (t M : ℝ≥0) : lgc t M ≠ 0 := by
  unfold lgc
  have h1 : (0 : ℝ) ≤ (t : ℝ) * (M : ℝ) := mul_nonneg t.2 M.2
  have h2 : 0 ≤ Real.log (2 + (t : ℝ) * (M : ℝ)) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  exact (Real.toNNReal_pos.2 (by linarith)).ne'

/-- **The first-crossing cut for hull maxima.**  The squared stack norms `f ν` have total energy at most `E ρ`, and the
supports of the hulls have total length at most `M ρ`.  After a cut of total length at most `2 ρ / t`, the hull maxima of the
kept cells have the joint cap `t (2 + log₂(2 + t M)) E` at every point. -/
theorem hull_cut {𝒱 : Type*} [Fintype 𝒱] (H : 𝒱 → Finset GridCell) (f : 𝒱 → ℝ → ℝ≥0∞) {base : ℤ}
    (hb : ∀ ν, ∀ J ∈ H ν, base ≤ J.1) (hfin : ∀ ν J, ∫⁻ y in cellInterval L J, f ν y ≠ ⊤) {E M t : ℝ≥0} (hE : E ≠ 0)
    (hM : 1 ≤ M) (ht : 1 ≤ t) {ρ : ℝ≥0∞} (hs : ∑ ν, volume (⋃ J ∈ H ν, cellInterval L J) ≤ (M : ℝ≥0∞) * ρ)
    (he : ∑ ν, ∫⁻ y, f ν y ≤ (E : ℝ≥0∞) * ρ) :
    ∃ 𝒟 : Finset GridCell, (∀ D ∈ 𝒟, ∃ ν, D ∈ H ν) ∧ ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ 2 * (ρ / t) ∧
      ∀ H' : 𝒱 → Finset GridCell, (∀ ν, H' ν ⊆ H ν) → (∀ ν, ∀ J ∈ H' ν, Kp L 𝒟 J) →
        ∀ x, ∑ ν, hmx L (H' ν) (f ν) x ≤ (Ucap t M E : ℝ≥0∞) := by
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
  have ht0' : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht0
  -- the finite family of cells
  obtain ⟨T, hT⟩ : ∃ T : Finset GridCell, T = univ.biUnion H := ⟨_, rfl⟩
  have hTmem : ∀ ν, ∀ J ∈ H ν, J ∈ T := by
    intro ν J hJ
    rw [hT]
    exact mem_biUnion.2 ⟨ν, mem_univ ν, hJ⟩
  have hTm : ∀ J ∈ T, ∃ ν, J ∈ H ν := by
    intro J hJ
    rw [hT] at hJ
    obtain ⟨ν, _, hν⟩ := mem_biUnion.1 hJ
    exact ⟨ν, hν⟩
  have hTb : ∀ J ∈ T, base ≤ J.1 := by
    intro J hJ
    obtain ⟨ν, hν⟩ := hTm J hJ
    exact hb ν J hν
  obtain ⟨J, hJ⟩ : ∃ J : ↥T → Set ℝ, J = fun i => cellInterval L i.1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ↥T → ℕ, d = fun i => (i.1.1 - base).toNat := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : 𝒱 → Finset ↥T, S = fun ν => univ.filter fun i : ↥T => i.1 ∈ H ν := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : 𝒱 → ↥T → ℝ≥0, a = fun ν i => (av L (f ν) i.1).toNNReal := ⟨_, rfl⟩
  have ha' : ∀ ν i, (a ν i : ℝ≥0∞) = av L (f ν) i.1 := by
    intro ν i
    rw [ha]
    exact ENNReal.coe_toNNReal (av_ne (hfin ν i.1))
  have hSm : ∀ ν (i : ↥T), i ∈ S ν ↔ i.1 ∈ H ν := by
    intro ν i
    rw [hS]
    exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ i, h⟩⟩
  have hd' : ∀ i : ↥T, (d i : ℤ) + base = i.1.1 := by
    intro i
    have h1 := hTb i.1 i.2
    rw [hd]
    show ((i.1.1 - base).toNat : ℤ) + base = i.1.1
    omega
  have hm : ∀ i, MeasurableSet (J i) := by
    intro i
    rw [hJ]
    exact cell_meas L i.1
  have hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) → (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j) := by
    intro i j hne ho
    rw [hJ] at ho ⊢
    exact dyadic_laminar L (fun i : ↥T => i.1) Subtype.val_injective d base hd' i j hne ho
  have havg : ∀ ν i, i ∈ S ν → (a ν i : ℝ≥0∞) * volume (J i) ≤ ∫⁻ x in J i, f ν x := by
    intro ν i _
    rw [ha', hJ]
    show av L (f ν) i.1 * volume (cellInterval L i.1) ≤ ∫⁻ x in cellInterval L i.1, f ν x
    rw [cell_vol, av_mul]
  have hbM : E / M * M = E := div_mul_cancel₀ E hM0
  have hb0 : E / M ≠ 0 := div_ne_zero hE hM0
  have hU0 : Ucap t M E ≠ 0 := mul_ne_zero (mul_ne_zero ht0 (lgc_ne t M)) hE
  have hsupp : ∑ ν, volume (⋃ i ∈ S ν, J i) ≤ (M : ℝ≥0∞) * ρ := by
    refine (sum_le_sum fun ν _ => measure_mono ?_).trans hs
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hx
    rw [hJ] at hxi
    exact Set.mem_iUnion₂.2 ⟨i.1, (hSm ν i).1 hi, hxi⟩
  have hen : ∑ ν, ∫⁻ x, f ν x ≤ ((E / M * M : ℝ≥0) : ℝ≥0∞) * ρ := by
    rw [hbM]
    exact he
  obtain ⟨bad, hbad⟩ : ∃ bad : ↥T → Prop, bad = HullFirstCrossingBad S J d a (t * (E / M) * M) (Ucap t M E) := ⟨_, rfl⟩
  have hloss := common_log_loss (volume : Measure ℝ) S J d a f (E / M) t M (Ucap t M E) hb0 ht hM hU0 ρ hm hlam
    havg hsupp hen
  have hcaps := retained_caps S J d a (t * (E / M) * M) (Ucap t M E) hlam
  rw [← hbad] at hloss
  refine ⟨(hullFirstCrossingCuts J d bad).image Subtype.val, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨i, _, rfl⟩ := mem_image.1 hD
    exact hTm i.1 i.2
  · rw [sum_image fun x _ y _ h => Subtype.ext h]
    have h1 : ∑ i ∈ hullFirstCrossingCuts J d bad, volume (J i) = ∑ i ∈ hullFirstCrossingCuts J d bad, ENNReal.ofReal (L.scale i.1.1) := by
      refine sum_congr rfl fun i _ => ?_
      rw [hJ]
      exact cell_vol L i.1
    rw [h1, hbM] at hloss
    refine hloss.trans ?_
    rw [two_mul]
    refine add_le_add le_rfl (ENNReal.div_le_of_le_mul ?_)
    have e1 : ENNReal.ofReal (2 + Real.log (2 + (t : ℝ) * (M : ℝ)) / Real.log 2) = (lgc t M : ℝ≥0∞) := rfl
    have e2 : ((Ucap t M E : ℝ≥0) : ℝ≥0∞) = t * lgc t M * E := by
      unfold Ucap
      rw [ENNReal.coe_mul, ENNReal.coe_mul]
    rw [e1, e2]
    refine le_of_eq ?_
    calc (lgc t M : ℝ≥0∞) * ((E : ℝ≥0∞) * ρ) = ρ * ((lgc t M : ℝ≥0∞) * E) := by ring
      _ = ρ / t * t * ((lgc t M : ℝ≥0∞) * E) := by rw [ENNReal.div_mul_cancel ht0' ENNReal.coe_ne_top]
      _ = ρ / t * (t * lgc t M * E) := by ring
  · intro H' hH' hK x
    have hret : ∀ ν (i : ↥T), i.1 ∈ H' ν → HullFirstCrossingRetained J d bad i := by
      intro ν i hi
      by_contra hn
      obtain ⟨j, hj, _, hsub⟩ := (removed_iff J d bad i).1 hn
      rw [hJ] at hsub
      exact hK ν i.1 hi ⟨j.1, mem_image.2 ⟨j, (mem_cuts J d bad j).2 hj, rfl⟩, hsub⟩
    have h1 := (hcaps x).2
    refine le_trans (sum_le_sum fun ν _ => ?_) ((le_of_eq (ENNReal.ofNNReal_finsetSum _ _).symm).trans
      (ENNReal.coe_le_coe.2 h1))
    refine Finset.sup_le fun C hC => ?_
    show (if x ∈ cellInterval L C then av L (f ν) C else 0) ≤ _
    by_cases hx : x ∈ cellInterval L C
    · rw [if_pos hx]
      obtain ⟨i, hi⟩ : ∃ i : ↥T, i.1 = C := ⟨⟨C, hTmem ν C (hH' ν hC)⟩, rfl⟩
      have h2 : i.1 ∈ H' ν := by
        rw [hi]
        exact hC
      have h3 := hret ν i h2
      rw [hbad] at h3
      have h4 : x ∈ J i := by
        rw [hJ]
        show x ∈ cellInterval L i.1
        rw [hi]
        exact hx
      rw [← hi, ← ha' ν i]
      refine ENNReal.coe_le_coe.2 ?_
      unfold hullFirstCrossingMax
      exact le_sup (f := a ν) (mem_filter.2 ⟨mem_filter.2 ⟨(hSm ν i).2 (hH' ν h2), h3⟩, h4⟩)
    · rw [if_neg hx]
      exact zero_le

end

end TrilinearHilbert.Manuscript.Near

/-!
# Proposition 7.5 (pp. 59–62): the local form on scalar inputs, by role

* `fm` — the form of a cell with the inputs given by role; `Ok2` — measurable square-integrable inputs;
* `fm_int` — the form as an integral over the plane; `fm_sum`, `fm_sub` — linearity in the first role; `fm_swap1`, `fm_swap2`,
  `fm_swap3` — the other roles by relabelling;
* `s1`, `sS` — the squared normalized `L²` sizes on a cell of an input and of a stack;
* **`fm_le`** — `|H_I(z)| ≤ C ∏ ‖z_j‖_{2,I}`; `fm_congr` — the form depends only on the inputs on the cell;
* **`nbf_le`** — the coupled band sum is bounded by the stack sizes.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open VonNeumann (Admissible)
open ShortBlock (yj yj_meas pc_eq prog_integrable form_prod replace_err enorm_prod4 cell_meas cell_vol cs_fin half_sq)
open scoped ENNReal NNReal Classical

noncomputable section

/-! ### Square-integrable inputs -/

/-- Measurable and square-integrable. -/
def Ok2 (f : ℝ → ℂ) : Prop := Measurable f ∧ Sq2 f

theorem Ok2.memLp {f : ℝ → ℂ} (h : Ok2 f) : MemLp f 2 (volume : Measure ℝ) := (Sq2.iff_memLp h.1).1 h.2

theorem ok2_of {f : ℝ → ℂ} (hm : Measurable f) (h : MemLp f 2 (volume : Measure ℝ)) : Ok2 f := ⟨hm, (Sq2.iff_memLp hm).2 h⟩

theorem ok2_sub {f g : ℝ → ℂ} (hf : Ok2 f) (hg : Ok2 g) : Ok2 fun y => f y - g y :=
  ok2_of (hf.1.sub hg.1) (hf.memLp.sub hg.memLp)

theorem ok2_mul {f : ℝ → ℂ} (hf : Ok2 f) (c : ℂ) : Ok2 fun y => c * f y :=
  ok2_of (hf.1.const_mul c) (hf.memLp.const_mul c)

theorem ok2_sum {τ : Type*} (S : Finset τ) {f : τ → ℝ → ℂ} (h : ∀ i ∈ S, Ok2 (f i)) : Ok2 fun y => ∑ i ∈ S, f i y :=
  ok2_of (Finset.measurable_sum _ fun i hi => (h i hi).1) (memLp_finsetSum S fun i hi => (h i hi).memLp)

theorem ok2_zero : Ok2 fun _ : ℝ => (0 : ℂ) := ok2_of measurable_const MemLp.zero'

/-! ### The form by role -/

/-- **The form with the inputs by role**; `e` gives the role of a physical slot. -/
def fm (r : ℝ) (W : ℝ → ℝ → ℂ) (e : Equiv.Perm (Fin 4)) (a b c x : ℝ → ℂ) : ℂ :=
  fourLinearLocalForm r W fun k => ro a b c x (e k)

section Form

variable {l r D₀ : ℝ} {W : ℝ → ℝ → ℂ} {a b c x : ℝ → ℂ}

theorem ro_ok (ha : Ok2 a) (hb : Ok2 b) (hc : Ok2 c) (hx : Ok2 x) (k : Fin 4) : Ok2 (ro a b c x k) :=
  ro_all (P := Ok2) ha hb hc hx k

/-- The integrand of the form. -/
def fi (W : ℝ → ℝ → ℂ) (e : Equiv.Perm (Fin 4)) (a b c x : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  W p.1 p.2 * (a (yj (e.symm 0) p) * b (yj (e.symm 1) p) * c (yj (e.symm 2) p) * x (yj (e.symm 3) p))

theorem fi_eq (e : Equiv.Perm (Fin 4)) (p : ℝ × ℝ) : W p.1 p.2 * ∏ k, ro a b c x (e k) (yj k p) = fi W e a b c x p := by
  rw [slot_prod e a b c x p]
  rfl

theorem fi_int (hw : Admissible l r D₀ W) (e : Equiv.Perm (Fin 4)) (ha : Ok2 a) (hb : Ok2 b) (hc : Ok2 c) (hx : Ok2 x) :
    Integrable (fi W e a b c x) := by
  have h1 : Integrable fun p : ℝ × ℝ => W p.1 p.2 * ∏ k, ro a b c x (e k) (yj k p) :=
    (prog_integrable (fun k => (ro_ok ha hb hc hx (e k)).1) fun k => (ro_ok ha hb hc hx (e k)).2).bdd_mul
      hw.smooth.continuous.aestronglyMeasurable (ae_of_all _ hw.b0)
  exact h1.congr (ae_of_all _ fun p => fi_eq e p)

theorem fm_int (hw : Admissible l r D₀ W) (e : Equiv.Perm (Fin 4)) (ha : Ok2 a) (hb : Ok2 b) (hc : Ok2 c) (hx : Ok2 x) :
    fm r W e a b c x = (r : ℂ)⁻¹ ^ 2 * ∫ p : ℝ × ℝ, fi W e a b c x p := by
  have h1 : fm r W e a b c x = (r : ℂ)⁻¹ ^ 2 * ∫ p : ℝ × ℝ, W p.1 p.2 * ∏ k, ro a b c x (e k) (yj k p) :=
    form_prod hw (fun k => (ro_ok ha hb hc hx (e k)).1) fun k => (ro_ok ha hb hc hx (e k)).2
  rw [h1]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun p => fi_eq e p)

/-- **Linearity in the first role**: finite sums. -/
theorem fm_sum (hw : Admissible l r D₀ W) (e : Equiv.Perm (Fin 4)) {τ : Type*} (S : Finset τ) (α : τ → ℂ) {f : τ → ℝ → ℂ}
    (hf : ∀ i ∈ S, Ok2 (f i)) (hb : Ok2 b) (hc : Ok2 c) (hx : Ok2 x) :
    fm r W e (fun y => ∑ i ∈ S, α i * f i y) b c x = ∑ i ∈ S, α i * fm r W e (f i) b c x := by
  have h1 : Ok2 fun y => ∑ i ∈ S, α i * f i y := ok2_sum S fun i hi => ok2_mul (hf i hi) (α i)
  have h2 : ∀ p, fi W e (fun y => ∑ i ∈ S, α i * f i y) b c x p = ∑ i ∈ S, α i * fi W e (f i) b c x p := by
    intro p
    show W p.1 p.2 * ((∑ i ∈ S, α i * f i (yj (e.symm 0) p)) * b (yj (e.symm 1) p) * c (yj (e.symm 2) p) *
      x (yj (e.symm 3) p)) = ∑ i ∈ S, α i * (W p.1 p.2 * (f i (yj (e.symm 0) p) * b (yj (e.symm 1) p) *
        c (yj (e.symm 2) p) * x (yj (e.symm 3) p)))
    rw [sum_mul, sum_mul, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h3 : ∀ i ∈ S, Integrable fun p => α i * fi W e (f i) b c x p := fun i hi =>
    (fi_int hw e (hf i hi) hb hc hx).const_mul (α i)
  have h4 : ∫ p, fi W e (fun y => ∑ i ∈ S, α i * f i y) b c x p = ∑ i ∈ S, α i * ∫ p, fi W e (f i) b c x p := by
    rw [integral_congr_ae (ae_of_all _ h2), integral_finsetSum S h3]
    exact sum_congr rfl fun i _ => integral_const_mul _ _
  rw [fm_int hw e h1 hb hc hx, h4, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [fm_int hw e (hf i hi) hb hc hx]
  ring

/-- Linearity in the first role: differences. -/
theorem fm_sub (hw : Admissible l r D₀ W) (e : Equiv.Perm (Fin 4)) {a' : ℝ → ℂ} (ha : Ok2 a) (ha' : Ok2 a') (hb : Ok2 b)
    (hc : Ok2 c) (hx : Ok2 x) :
    fm r W e (fun y => a y - a' y) b c x = fm r W e a b c x - fm r W e a' b c x := by
  have h2 : ∀ p, fi W e (fun y => a y - a' y) b c x p = fi W e a b c x p - fi W e a' b c x p := by
    intro p
    show W p.1 p.2 * ((a (yj (e.symm 0) p) - a' (yj (e.symm 0) p)) * b (yj (e.symm 1) p) * c (yj (e.symm 2) p) *
      x (yj (e.symm 3) p)) = W p.1 p.2 * (a (yj (e.symm 0) p) * b (yj (e.symm 1) p) * c (yj (e.symm 2) p) *
        x (yj (e.symm 3) p)) - W p.1 p.2 * (a' (yj (e.symm 0) p) * b (yj (e.symm 1) p) * c (yj (e.symm 2) p) *
          x (yj (e.symm 3) p))
    ring
  have h4 : ∫ p, fi W e (fun y => a y - a' y) b c x p = (∫ p, fi W e a b c x p) - ∫ p, fi W e a' b c x p := by
    rw [integral_congr_ae (ae_of_all _ h2)]
    exact integral_sub (fi_int hw e ha hb hc hx) (fi_int hw e ha' hb hc hx)
  rw [fm_int hw e (ok2_sub ha ha') hb hc hx, fm_int hw e ha hb hc hx, fm_int hw e ha' hb hc hx, h4]
  ring

end Form

/-! ### Relabelling the roles -/

section Swap

variable {r : ℝ} {W : ℝ → ℝ → ℂ} {a b c x : ℝ → ℂ}

theorem ro_swap1 {α : Type*} (a b c x : α) : ∀ k, ro a b c x k = ro b a c x (Equiv.swap (0 : Fin 4) 1 k)
  | 0 => by rw [Equiv.swap_apply_left] <;> rfl
  | 1 => by rw [Equiv.swap_apply_right] <;> rfl
  | 2 => by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] <;> rfl
  | 3 => by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] <;> rfl

theorem ro_swap2 {α : Type*} (a b c x : α) : ∀ k, ro a b c x k = ro c b a x (Equiv.swap (0 : Fin 4) 2 k)
  | 0 => by rw [Equiv.swap_apply_left] <;> rfl
  | 1 => by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] <;> rfl
  | 2 => by rw [Equiv.swap_apply_right] <;> rfl
  | 3 => by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] <;> rfl

theorem ro_swap3 {α : Type*} (a b c x : α) : ∀ k, ro a b c x k = ro x b c a (Equiv.swap (0 : Fin 4) 3 k)
  | 0 => by rw [Equiv.swap_apply_left] <;> rfl
  | 1 => by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] <;> rfl
  | 2 => by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] <;> rfl
  | 3 => by rw [Equiv.swap_apply_right] <;> rfl

theorem fm_swap1 (e : Equiv.Perm (Fin 4)) : fm r W e a b c x = fm r W (e.trans (Equiv.swap 0 1)) b a c x :=
  congrArg (fourLinearLocalForm r W) (funext fun k => ro_swap1 a b c x (e k))

theorem fm_swap2 (e : Equiv.Perm (Fin 4)) : fm r W e a b c x = fm r W (e.trans (Equiv.swap 0 2)) c b a x :=
  congrArg (fourLinearLocalForm r W) (funext fun k => ro_swap2 a b c x (e k))

theorem fm_swap3 (e : Equiv.Perm (Fin 4)) : fm r W e a b c x = fm r W (e.trans (Equiv.swap 0 3)) x b c a :=
  congrArg (fourLinearLocalForm r W) (funext fun k => ro_swap3 a b c x (e k))

variable {l D₀ : ℝ}

theorem fm_sub2 (hw : Admissible l r D₀ W) (e : Equiv.Perm (Fin 4)) {c' : ℝ → ℂ} (ha : Ok2 a) (hb : Ok2 b) (hc : Ok2 c)
    (hc' : Ok2 c') (hx : Ok2 x) : fm r W e a b (fun y => c y - c' y) x = fm r W e a b c x - fm r W e a b c' x := by
  rw [fm_swap2 e, fm_swap2 e (c := c), fm_swap2 e (c := c')]
  exact fm_sub hw _ hc hc' hb ha hx

theorem fm_sub3 (hw : Admissible l r D₀ W) (e : Equiv.Perm (Fin 4)) {x' : ℝ → ℂ} (ha : Ok2 a) (hb : Ok2 b) (hc : Ok2 c)
    (hx : Ok2 x) (hx' : Ok2 x') : fm r W e a b c (fun y => x y - x' y) = fm r W e a b c x - fm r W e a b c x' := by
  rw [fm_swap3 e, fm_swap3 e (x := x), fm_swap3 e (x := x')]
  exact fm_sub hw _ hx hx' hb hc ha

theorem fm_sub1 (hw : Admissible l r D₀ W) (e : Equiv.Perm (Fin 4)) {b' : ℝ → ℂ} (ha : Ok2 a) (hb : Ok2 b) (hb' : Ok2 b')
    (hc : Ok2 c) (hx : Ok2 x) : fm r W e a (fun y => b y - b' y) c x = fm r W e a b c x - fm r W e a b' c x := by
  rw [fm_swap1 e, fm_swap1 e (b := b), fm_swap1 e (b := b')]
  exact fm_sub hw _ hb hb' ha hc hx

theorem fm_sum1 (hw : Admissible l r D₀ W) (e : Equiv.Perm (Fin 4)) {τ : Type*} (S : Finset τ) (α : τ → ℂ) {f : τ → ℝ → ℂ}
    (ha : Ok2 a) (hf : ∀ i ∈ S, Ok2 (f i)) (hc : Ok2 c) (hx : Ok2 x) :
    fm r W e a (fun y => ∑ i ∈ S, α i * f i y) c x = ∑ i ∈ S, α i * fm r W e a (f i) c x := by
  rw [fm_swap1 e]
  refine (fm_sum hw _ S α hf ha hc hx).trans (sum_congr rfl fun i _ => ?_)
  rw [fm_swap1 e (b := f i)]

end Swap

/-! ### Sizes on a cell -/

/-- The squared normalized size of an input on the cell `I`. -/
def s1 (L : GridLattice) (f : ℝ → ℂ) (I : GridCell) : ℝ≥0∞ := av L (fun y => ENNReal.ofReal (‖f y‖ ^ 2)) I

/-- The squared normalized size of a stack on the cell `I`. -/
def sS {κ : Type} [Fintype κ] (L : GridLattice) (A : κ → ℝ → ℂ) (I : GridCell) : ℝ≥0∞ :=
  av L (fun y => ENNReal.ofReal (nb A y)) I

theorem s1_eq (L : GridLattice) (f : ℝ → ℂ) (I : GridCell) :
    s1 L f I = (∫⁻ y in cellInterval L I, ‖f y‖ₑ ^ 2) / ENNReal.ofReal (L.scale I.1) := by
  unfold s1 av
  rw [lintegral_congr fun y => ofReal_nsq (f y)]

/-- The size of a stack is the sum of the sizes. -/
theorem sS_eq {κ : Type} [Fintype κ] (L : GridLattice) {A : κ → ℝ → ℂ} (hA : ∀ p, Measurable (A p)) (I : GridCell) :
    sS L A I = ∑ p, s1 L (A p) I := by
  have h1 : ∀ p, s1 L (A p) I = (∫⁻ y in cellInterval L I, ‖A p y‖ₑ ^ 2) / ENNReal.ofReal (L.scale I.1) := fun p =>
    s1_eq L (A p) I
  unfold sS av
  rw [nb_lint hA, sum_congr rfl fun p _ => h1 p]
  simp only [div_eq_mul_inv]
  rw [sum_mul]

section Bound

variable {L : GridLattice} {I : GridCell} {D₀ : ℝ} {W : ℝ → ℝ → ℂ} {a b c x : ℝ → ℂ}

/-- The progression coordinates of the support lie in the cell. -/
theorem adm_supp (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ W) (p : ℝ × ℝ) (h : W p.1 p.2 ≠ 0) (j : Fin 4) :
    yj j p ∈ cellInterval L I := by
  have h1 := hw.supp p.1 p.2 h j
  have h2 : p.1 + ((j : ℕ) : ℝ) * p.2 = yj j p := pc_eq p.1 p.2 j
  rw [h2] at h1
  exact ⟨h1.1.le, h1.2⟩

/-- **The local form is bounded by the normalized `L²` sizes.** -/
theorem fm_le (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ W) (e : Equiv.Perm (Fin 4)) (ha : Ok2 a) (hb : Ok2 b)
    (hc : Ok2 c) (hx : Ok2 x) :
    ‖fm (L.scale I.1) W e a b c x‖ₑ ≤ ENNReal.ofReal D₀ * (s1 L a I ^ (1 / 2 : ℝ) * s1 L b I ^ (1 / 2 : ℝ) *
      (s1 L c I ^ (1 / 2 : ℝ) * s1 L x I ^ (1 / 2 : ℝ))) := by
  obtain ⟨r, hr⟩ : ∃ r, r = L.scale I.1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact L.scale_pos I.1
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ENNReal.ofReal r := ⟨_, rfl⟩
  have hρ0 : ρ ≠ 0 := by
    rw [hρ]
    exact (ENNReal.ofReal_pos.2 hr0).ne'
  have hρt : ρ ≠ ⊤ := by
    rw [hρ]
    exact ENNReal.ofReal_ne_top
  -- the mass on the cell
  have hm : ∀ f : ℝ → ℂ, (∫⁻ y in cellInterval L I, ‖f y‖ₑ ^ 2) ^ (1 / 2 : ℝ) = s1 L f I ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by
    intro f
    rw [← ENNReal.mul_rpow_of_nonneg _ _ half, s1_eq, ← hr, ← hρ, ENNReal.div_mul_cancel hρ0 hρt]
  have h1 : ∫⁻ p : ℝ × ℝ, ‖W p.1 p.2 * ∏ k, ro a b c x (e k) (yj k p)‖ₑ ≤
      ENNReal.ofReal D₀ * ∏ k, (∫⁻ y in cellInterval L I, ‖ro a b c x (e k) y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) (replace_err (v := fun p : ℝ × ℝ => ‖W p.1 p.2‖ₑ)
      (P := fun k y => ‖ro a b c x (e k) y‖ₑ) (cell_meas L I) (fun p => ?_) (fun p hp j => ?_)
        fun k => (ro_ok ha hb hc hx (e k)).1.enorm)
    · rw [enorm_mul, enorm_prod4]
    · show ‖W p.1 p.2‖ₑ ≤ ENNReal.ofReal D₀
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hw.b0 p)
    · exact adm_supp hw p (fun h => hp (by
        show ‖W p.1 p.2‖ₑ = 0
        rw [h, enorm_zero])) j
  have h2 : ∏ k, (∫⁻ y in cellInterval L I, ‖ro a b c x (e k) y‖ₑ ^ 2) ^ (1 / 2 : ℝ) =
      s1 L a I ^ (1 / 2 : ℝ) * s1 L b I ^ (1 / 2 : ℝ) * (s1 L c I ^ (1 / 2 : ℝ) * s1 L x I ^ (1 / 2 : ℝ)) * ρ ^ 2 := by
    refine (Equiv.prod_comp e fun k => (∫⁻ y in cellInterval L I, ‖ro a b c x k y‖ₑ ^ 2) ^ (1 / 2 : ℝ)).trans ?_
    refine (Fin.prod_univ_four _).trans ?_
    show (∫⁻ y in cellInterval L I, ‖a y‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ y in cellInterval L I, ‖b y‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
      (∫⁻ y in cellInterval L I, ‖c y‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ y in cellInterval L I, ‖x y‖ₑ ^ 2) ^ (1 / 2 : ℝ) = _
    rw [hm a, hm b, hm c, hm x]
    have h3 : (ρ ^ (1 / 2 : ℝ)) ^ 2 = ρ := half_sq ρ
    calc s1 L a I ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) * (s1 L b I ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) *
          (s1 L c I ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) * (s1 L x I ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) =
        s1 L a I ^ (1 / 2 : ℝ) * s1 L b I ^ (1 / 2 : ℝ) * (s1 L c I ^ (1 / 2 : ℝ) * s1 L x I ^ (1 / 2 : ℝ)) *
          ((ρ ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [h3]
  have h4 : fm (L.scale I.1) W e a b c x = (r : ℂ)⁻¹ ^ 2 * ∫ p : ℝ × ℝ, W p.1 p.2 * ∏ k, ro a b c x (e k) (yj k p) := by
    rw [hr]
    exact form_prod hw (fun k => (ro_ok ha hb hc hx (e k)).1) fun k => (ro_ok ha hb hc hx (e k)).2
  have h5 : ‖(r : ℂ)⁻¹ ^ 2‖ₑ = ρ⁻¹ ^ 2 := by
    rw [← ofReal_norm, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      ENNReal.ofReal_pow (inv_nonneg.2 hr0.le), ENNReal.ofReal_inv_of_pos hr0, hρ]
  have h6 : ρ⁻¹ ^ 2 * ρ ^ 2 = 1 := by rw [← mul_pow, ENNReal.inv_mul_cancel hρ0 hρt, one_pow]
  rw [h4, enorm_mul, h5]
  calc ρ⁻¹ ^ 2 * ‖∫ p : ℝ × ℝ, W p.1 p.2 * ∏ k, ro a b c x (e k) (yj k p)‖ₑ ≤
        ρ⁻¹ ^ 2 * (ENNReal.ofReal D₀ * (s1 L a I ^ (1 / 2 : ℝ) * s1 L b I ^ (1 / 2 : ℝ) *
          (s1 L c I ^ (1 / 2 : ℝ) * s1 L x I ^ (1 / 2 : ℝ)) * ρ ^ 2)) := by
        refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans ?_) _
        rw [← h2]
        exact h1
    _ = ρ⁻¹ ^ 2 * ρ ^ 2 * (ENNReal.ofReal D₀ * (s1 L a I ^ (1 / 2 : ℝ) * s1 L b I ^ (1 / 2 : ℝ) *
          (s1 L c I ^ (1 / 2 : ℝ) * s1 L x I ^ (1 / 2 : ℝ)))) := by ring
    _ = _ := by rw [h6, one_mul]

/-- The size vanishes for functions which agree almost everywhere on the cell. -/
theorem s1_zero {f g : ℝ → ℂ} (h : ∀ᵐ y ∂(volume.restrict (cellInterval L I)), f y = g y) :
    s1 L (fun y => f y - g y) I = 0 := by
  have h1 : ∫⁻ y in cellInterval L I, ‖f y - g y‖ₑ ^ 2 = 0 := by
    have h2 : (fun y => ‖f y - g y‖ₑ ^ 2) =ᵐ[volume.restrict (cellInterval L I)] fun _ => 0 := h.mono fun y hy => by
      show ‖f y - g y‖ₑ ^ 2 = 0
      rw [hy, sub_self, enorm_zero, zero_pow two_ne_zero]
    rw [lintegral_congr_ae h2, lintegral_zero]
  rw [s1_eq, h1, ENNReal.zero_div]

/-- **The form depends only on the first input on the cell.** -/
theorem fm_congr (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ W) (e : Equiv.Perm (Fin 4)) {a' : ℝ → ℂ} (ha : Ok2 a)
    (ha' : Ok2 a') (hb : Ok2 b) (hc : Ok2 c) (hx : Ok2 x)
    (h : ∀ᵐ y ∂(volume.restrict (cellInterval L I)), a y = a' y) :
    fm (L.scale I.1) W e a b c x = fm (L.scale I.1) W e a' b c x := by
  have h1 := fm_le hw e (ok2_sub ha ha') hb hc hx
  rw [s1_zero h, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul, zero_mul, mul_zero, fm_sub hw e ha ha' hb hc hx] at h1
  exact sub_eq_zero.1 (enorm_eq_zero.1 (nonpos_iff_eq_zero.1 h1))

theorem fm_congr1 (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ W) (e : Equiv.Perm (Fin 4)) {b' : ℝ → ℂ} (ha : Ok2 a)
    (hb : Ok2 b) (hb' : Ok2 b') (hc : Ok2 c) (hx : Ok2 x)
    (h : ∀ᵐ y ∂(volume.restrict (cellInterval L I)), b y = b' y) :
    fm (L.scale I.1) W e a b c x = fm (L.scale I.1) W e a b' c x := by
  rw [fm_swap1 e, fm_swap1 e (b := b')]
  exact fm_congr hw _ hb hb' ha hc hx h

/-- **The coupled band sum is bounded by the stack sizes.** -/
theorem nbf_le {κ : Type} [Fintype κ] {w : GridCell → ℝ → ℝ → ℂ} (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ (w I))
    (e : Equiv.Perm (Fin 4)) {A C : κ → ℝ → ℂ} {B D : ℝ → ℂ} (hA : ∀ p, Ok2 (A p)) (hB : Ok2 B) (hC : ∀ p, Ok2 (C p))
    (hD : Ok2 D) :
    ‖nbf L w e A B C D I‖ₑ ≤ ENNReal.ofReal D₀ * (sS L A I ^ (1 / 2 : ℝ) * s1 L B I ^ (1 / 2 : ℝ) *
      (sS L C I ^ (1 / 2 : ℝ) * s1 L D I ^ (1 / 2 : ℝ))) := by
  have h1 : ‖nbf L w e A B C D I‖ₑ ≤ ∑ p, ‖fm (L.scale I.1) (w I) e (A p) B (C p) D‖ₑ := enorm_sum_le _ _
  have h2 := cs_fin univ (fun p => s1 L (A p) I) fun p => s1 L (C p) I
  rw [← sS_eq L (fun p => (hA p).1) I, ← sS_eq L (fun p => (hC p).1) I] at h2
  calc ‖nbf L w e A B C D I‖ₑ ≤ ∑ p, ‖fm (L.scale I.1) (w I) e (A p) B (C p) D‖ₑ := h1
    _ ≤ ∑ p, ENNReal.ofReal D₀ * (s1 L (A p) I ^ (1 / 2 : ℝ) * s1 L B I ^ (1 / 2 : ℝ) *
          (s1 L (C p) I ^ (1 / 2 : ℝ) * s1 L D I ^ (1 / 2 : ℝ))) :=
        sum_le_sum fun p _ => fm_le hw e (hA p) hB (hC p) hD
    _ = ENNReal.ofReal D₀ * (s1 L B I ^ (1 / 2 : ℝ) * s1 L D I ^ (1 / 2 : ℝ)) *
          ∑ p, s1 L (A p) I ^ (1 / 2 : ℝ) * s1 L (C p) I ^ (1 / 2 : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ => by ring
    _ ≤ ENNReal.ofReal D₀ * (s1 L B I ^ (1 / 2 : ℝ) * s1 L D I ^ (1 / 2 : ℝ)) *
          (sS L A I ^ (1 / 2 : ℝ) * sS L C I ^ (1 / 2 : ℝ)) := mul_le_mul_right h2 _
    _ = _ := by ring

end Bound

end

end TrilinearHilbert.Manuscript.Near

/-!
# Section 7.4 (p. 59): power estimates

"Suppose that a term has three strong size factors and a fourth bounded factor. … For `2/3 < p < 1`,
`∑_s (a_s b_s c_s)^p ≤ … ≤ (∑ a_s²)^{p/2} (∑ b_s²)^{p/2} (∑ c_s²)^{p/2}`.  The path caps and integration in the path point
give a total `P^C |R|` at power `p`. … This estimate takes the power after the group sum; it does not apply the cell minimum
separately to each group."

Sizes are squared normalized `L²` sizes in `[0, ∞]`.

* `hol3` — Hölder's inequality with three exponents `3`; **`pw3`** — the path estimate at power `p`;
* `psum_le` — integration in the path point; `grp3` — Cauchy–Schwarz in the group index;
* **`three_power`** — the three-side estimate after the group sum;
* **`two_abs`** — Cauchy–Schwarz for two sizes with integrated budgets (the transferred main terms and numerical errors);
* `same_len`, `depth_len` — cells of at most `K` depths inside a cell;
* **`min_split`** — `min(η, x + y) ≤ x + η^{1-p} y^p`.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open ShortBlock (cell_meas cell_vol cs_fin half_sq)
open Native (cell_disjoint)
open scoped ENNReal NNReal Classical

noncomputable section

/-! ### Exponents -/

theorem third_cube (x : ℝ≥0∞) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]
  norm_num

/-- **Hölder's inequality** for three factors. -/
theorem hol3 {τ : Type*} (S : Finset τ) (a b c : τ → ℝ≥0∞) :
    ∑ i ∈ S, a i ^ (1 / 3 : ℝ) * (b i ^ (1 / 3 : ℝ) * c i ^ (1 / 3 : ℝ)) ≤
      (∑ i ∈ S, a i) ^ (1 / 3 : ℝ) * ((∑ i ∈ S, b i) ^ (1 / 3 : ℝ) * (∑ i ∈ S, c i) ^ (1 / 3 : ℝ)) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  have h32 : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have h23 : (0 : ℝ) ≤ 1 / (3 / 2) := by norm_num
  have h1 := ENNReal.inner_le_Lp_mul_Lq S (fun i => a i ^ (1 / 3 : ℝ)) (fun i => b i ^ (1 / 3 : ℝ) * c i ^ (1 / 3 : ℝ)) hpq
  have e1 : ∑ i ∈ S, (a i ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = ∑ i ∈ S, a i := sum_congr rfl fun i _ => third_cube (a i)
  have e2 : ∀ i, (b i ^ (1 / 3 : ℝ) * c i ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) = b i ^ (1 / 2 : ℝ) * c i ^ (1 / 2 : ℝ) := by
    intro i
    have e3 : (1 / 3 : ℝ) * (3 / 2) = 1 / 2 := by norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ h32, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e3]
  have h2 : (∑ i ∈ S, (b i ^ (1 / 3 : ℝ) * c i ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) ≤
      (∑ i ∈ S, b i) ^ (1 / 3 : ℝ) * (∑ i ∈ S, c i) ^ (1 / 3 : ℝ) := by
    rw [sum_congr rfl fun i _ => e2 i]
    refine (ENNReal.rpow_le_rpow (cs_fin S b c) h23).trans (le_of_eq ?_)
    have e3 : (1 / 2 : ℝ) * (1 / (3 / 2)) = 1 / 3 := by norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ h23, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e3]
  refine h1.trans ?_
  rw [e1]
  exact mul_le_mul_right h2 _

/-- **The path estimate at power `p`**, for squared sizes. -/
theorem pw3 {τ : Type*} (S : Finset τ) (a b c : τ → ℝ≥0∞) {p : ℝ} (hp : 2 / 3 ≤ p) :
    ∑ i ∈ S, (a i * (b i * c i)) ^ (p / 2) ≤ ((∑ i ∈ S, a i) * ((∑ i ∈ S, b i) * ∑ i ∈ S, c i)) ^ (p / 2) := by
  obtain ⟨M, hM⟩ : ∃ M, M = (∑ i ∈ S, a i) * ((∑ i ∈ S, b i) * ∑ i ∈ S, c i) := ⟨_, rfl⟩
  have h3 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h4 : 0 ≤ p / 2 - 1 / 3 := by linarith
  have e : p / 2 = 1 / 3 + (p / 2 - 1 / 3) := by ring
  have hsplit : ∀ x : ℝ≥0∞, x ^ (p / 2) = x ^ (1 / 3 : ℝ) * x ^ (p / 2 - 1 / 3) := by
    intro x
    rw [← ENNReal.rpow_add_of_nonneg _ _ h3 h4, ← e]
  have hle : ∀ i ∈ S, a i * (b i * c i) ≤ M := by
    intro i hi
    rw [hM]
    exact mul_le_mul' (single_le_sum (f := a) (fun _ _ => zero_le) hi)
      (mul_le_mul' (single_le_sum (f := b) (fun _ _ => zero_le) hi) (single_le_sum (f := c) (fun _ _ => zero_le) hi))
  rw [← hM]
  calc ∑ i ∈ S, (a i * (b i * c i)) ^ (p / 2) ≤
        ∑ i ∈ S, a i ^ (1 / 3 : ℝ) * (b i ^ (1 / 3 : ℝ) * c i ^ (1 / 3 : ℝ)) * M ^ (p / 2 - 1 / 3) := by
        refine sum_le_sum fun i hi => ?_
        rw [hsplit, ENNReal.mul_rpow_of_nonneg _ _ h3, ENNReal.mul_rpow_of_nonneg _ _ h3]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow (hle i hi) h4) _
    _ = (∑ i ∈ S, a i ^ (1 / 3 : ℝ) * (b i ^ (1 / 3 : ℝ) * c i ^ (1 / 3 : ℝ))) * M ^ (p / 2 - 1 / 3) := (sum_mul _ _ _).symm
    _ ≤ M ^ (1 / 3 : ℝ) * M ^ (p / 2 - 1 / 3) := by
        refine mul_le_mul_left ((hol3 S a b c).trans (le_of_eq ?_)) _
        rw [hM, ENNReal.mul_rpow_of_nonneg _ _ h3, ENNReal.mul_rpow_of_nonneg _ _ h3]
    _ = M ^ (p / 2) := (hsplit M).symm

/-! ### Integration in the path point -/

section Path

variable {L : GridLattice} {Rt : GridCell} {T : Finset GridCell}

/-- **Integration of a path cap.** -/
theorem psum_le (hR : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L Rt) {X : GridCell → ℝ≥0∞} {M : ℝ≥0∞}
    (h : ∀ x, psum L T X x ≤ M) : ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * X I ≤ M * ENNReal.ofReal (L.scale Rt.1) := by
  have h1 : ∀ x, psum L T X x ≤ (cellInterval L Rt).indicator (fun _ => M) x := by
    intro x
    by_cases hx : x ∈ cellInterval L Rt
    · rw [Set.indicator_of_mem hx]
      exact h x
    · rw [Set.indicator_of_notMem hx]
      exact le_of_eq (sum_eq_zero fun I hI => Set.indicator_of_notMem (fun h' => hx (hR I hI h')) _)
  rw [← psum_int T X]
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_indicator_const (cell_meas L Rt), cell_vol]

variable {𝒱 : Type*} [Fintype 𝒱]

/-- **Cauchy–Schwarz in the group index**; the third size is shared: it is a bound `c` for all groups. -/
theorem grp3 (z : 𝒱 → ℂ) (a b : 𝒱 → ℝ≥0∞) {c D : ℝ≥0∞}
    (hz : ∀ g, ‖z g‖ₑ ≤ D * (a g ^ (1 / 2 : ℝ) * b g ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ))) :
    ‖∑ g, z g‖ₑ ≤ D * ((∑ g, a g) * ((∑ g, b g) * c)) ^ (1 / 2 : ℝ) := by
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc ‖∑ g, z g‖ₑ ≤ ∑ g, ‖z g‖ₑ := enorm_sum_le _ _
    _ ≤ ∑ g, D * c ^ (1 / 2 : ℝ) * (a g ^ (1 / 2 : ℝ) * b g ^ (1 / 2 : ℝ)) := by
        refine sum_le_sum fun g _ => (hz g).trans (le_of_eq ?_)
        ring
    _ = D * c ^ (1 / 2 : ℝ) * ∑ g, a g ^ (1 / 2 : ℝ) * b g ^ (1 / 2 : ℝ) := (mul_sum _ _ _).symm
    _ ≤ D * c ^ (1 / 2 : ℝ) * ((∑ g, a g) ^ (1 / 2 : ℝ) * (∑ g, b g) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_right (cs_fin univ a b) _
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ half, ENNReal.mul_rpow_of_nonneg _ _ half]
        ring

/-- **The three-side power estimate.**  `a I g`, `b I g` are the squared sizes of two strong factors at the cell `I` in the group `g`, and `c I` is a
bound of the squared size of the third one for all groups, all with path caps; the bounded fourth factor is part of `D`.  The power is taken after the
group sum. -/
theorem three_power (hR : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L Rt) (z : GridCell → 𝒱 → ℂ) (a b : GridCell → 𝒱 → ℝ≥0∞) (c : GridCell → ℝ≥0∞)
    {D A B C : ℝ≥0∞} {p : ℝ} (hp : 2 / 3 ≤ p)
    (hz : ∀ I ∈ T, ∀ g, ‖z I g‖ₑ ≤ D * (a I g ^ (1 / 2 : ℝ) * b I g ^ (1 / 2 : ℝ) * c I ^ (1 / 2 : ℝ)))
    (ha : ∀ x, psum L T (fun I => ∑ g, a I g) x ≤ A) (hb : ∀ x, psum L T (fun I => ∑ g, b I g) x ≤ B)
    (hc : ∀ x, psum L T c x ≤ C) :
    ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * ‖∑ g, z I g‖ₑ ^ p ≤
      D ^ p * (A * (B * C)) ^ (p / 2) * ENNReal.ofReal (L.scale Rt.1) := by
  have hp0 : 0 ≤ p := by linarith
  have hp2 : 0 ≤ p / 2 := by linarith
  obtain ⟨F, hF⟩ : ∃ F : GridCell → ℝ≥0∞, F = fun I =>
    D ^ p * ((∑ g, a I g) * ((∑ g, b I g) * c I)) ^ (p / 2) := ⟨_, rfl⟩
  have h1 : ∀ I ∈ T, ‖∑ g, z I g‖ₑ ^ p ≤ F I := by
    intro I hI
    have h2 := ENNReal.rpow_le_rpow (grp3 (z I) (a I) (b I) (hz I hI)) hp0
    have e : (1 / 2 : ℝ) * p = p / 2 := by ring
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, e] at h2
    rw [hF]
    exact h2
  refine (sum_le_sum fun I hI => mul_le_mul_right (h1 I hI) _).trans (psum_le hR fun x => ?_)
  have ha' := ha x
  have hb' := hb x
  have hc' := hc x
  rw [psum_eq] at ha' hb' hc' ⊢
  rw [hF]
  calc ∑ I ∈ T.filter (fun I => x ∈ cellInterval L I), D ^ p * ((∑ g, a I g) * ((∑ g, b I g) * c I)) ^ (p / 2) =
        D ^ p * ∑ I ∈ T.filter (fun I => x ∈ cellInterval L I), ((∑ g, a I g) * ((∑ g, b I g) * c I)) ^ (p / 2) :=
        (mul_sum _ _ _).symm
    _ ≤ D ^ p * ((∑ I ∈ T.filter (fun I => x ∈ cellInterval L I), ∑ g, a I g) *
          ((∑ I ∈ T.filter (fun I => x ∈ cellInterval L I), ∑ g, b I g) *
            ∑ I ∈ T.filter (fun I => x ∈ cellInterval L I), c I)) ^ (p / 2) :=
        mul_le_mul_right (pw3 _ (fun I => ∑ g, a I g) (fun I => ∑ g, b I g) c hp) _
    _ ≤ D ^ p * (A * (B * C)) ^ (p / 2) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow (mul_le_mul' ha' (mul_le_mul' hb' hc')) hp2) _

/-- **Two sizes with integrated budgets**: the absolute estimate for the transferred main terms and the numerical errors. -/
theorem two_abs (z : GridCell → 𝒱 → ℂ) (a b : GridCell → 𝒱 → ℝ≥0∞) {D A B ρ : ℝ≥0∞}
    (hz : ∀ I ∈ T, ∀ g, ‖z I g‖ₑ ≤ D * (a I g ^ (1 / 2 : ℝ) * b I g ^ (1 / 2 : ℝ)))
    (ha : ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * ∑ g, a I g ≤ A * ρ)
    (hb : ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * ∑ g, b I g ≤ B * ρ) :
    ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * ‖∑ g, z I g‖ₑ ≤ D * ((A * B) ^ (1 / 2 : ℝ) * ρ) := by
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hs : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x => by rw [← sq, half_sq]
  have h1 : ∀ I ∈ T, ENNReal.ofReal (L.scale I.1) * ‖∑ g, z I g‖ₑ ≤
      D * ((ENNReal.ofReal (L.scale I.1) * ∑ g, a I g) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (L.scale I.1) * ∑ g, b I g) ^ (1 / 2 : ℝ)) := by
    intro I hI
    have h2 : ‖∑ g, z I g‖ₑ ≤ D * ((∑ g, a I g) ^ (1 / 2 : ℝ) * (∑ g, b I g) ^ (1 / 2 : ℝ)) :=
      calc ‖∑ g, z I g‖ₑ ≤ ∑ g, ‖z I g‖ₑ := enorm_sum_le _ _
        _ ≤ ∑ g, D * (a I g ^ (1 / 2 : ℝ) * b I g ^ (1 / 2 : ℝ)) := sum_le_sum fun g _ => hz I hI g
        _ = D * ∑ g, a I g ^ (1 / 2 : ℝ) * b I g ^ (1 / 2 : ℝ) := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_right (cs_fin univ (a I) (b I)) _
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    obtain ⟨r, hr⟩ : ∃ r, r = ENNReal.ofReal (L.scale I.1) := ⟨_, rfl⟩
    rw [ENNReal.mul_rpow_of_nonneg _ _ half, ENNReal.mul_rpow_of_nonneg _ _ half, ← hr]
    calc r * (D * ((∑ g, a I g) ^ (1 / 2 : ℝ) * (∑ g, b I g) ^ (1 / 2 : ℝ))) =
          (r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) * (D * ((∑ g, a I g) ^ (1 / 2 : ℝ) * (∑ g, b I g) ^ (1 / 2 : ℝ))) := by
          rw [hs r]
      _ = _ := by ring
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_right ((cs_fin T (fun I => ENNReal.ofReal (L.scale I.1) * ∑ g, a I g)
    fun I => ENNReal.ofReal (L.scale I.1) * ∑ g, b I g).trans ?_) _
  refine (mul_le_mul' (ENNReal.rpow_le_rpow ha half) (ENNReal.rpow_le_rpow hb half)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ half, ENNReal.mul_rpow_of_nonneg _ _ half, ENNReal.mul_rpow_of_nonneg _ _ half]
  calc A ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) * (B ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) =
        A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * (ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [hs ρ]

/-! ### Cells of a block inside a cell -/

/-- Cells of one depth inside a cell. -/
theorem same_len {J : GridCell} {s : ℤ} (hd : ∀ I ∈ T, I.1 = s) (hJ : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L J) :
    ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) ≤ ENNReal.ofReal (L.scale J.1) := by
  have hdis : (T : Set GridCell).PairwiseDisjoint (cellInterval L) := fun I hI I' hI' hne =>
    cell_disjoint L I I' ((hd I (mem_coe.1 hI)).trans (hd I' (mem_coe.1 hI')).symm) hne
  calc ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) = ∑ I ∈ T, volume (cellInterval L I) := sum_congr rfl fun I _ => (cell_vol L I).symm
    _ = volume (⋃ I ∈ T, cellInterval L I) := (measure_biUnion_finset hdis fun I _ => cell_meas L I).symm
    _ ≤ volume (cellInterval L J) := measure_mono (Set.iUnion₂_subset hJ)
    _ = ENNReal.ofReal (L.scale J.1) := cell_vol L J

/-- **Cells of at most `K` depths inside a cell.** -/
theorem depth_len {J : GridCell} {d₀ : ℤ} {K : ℕ} (hd : ∀ I ∈ T, d₀ ≤ I.1 ∧ I.1 < d₀ + K)
    (hJ : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L J) :
    ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) ≤ K * ENNReal.ofReal (L.scale J.1) := by
  have hmaps : ∀ I ∈ T, I.1 ∈ Finset.Ico d₀ (d₀ + K) := fun I hI => Finset.mem_Ico.2 (hd I hI)
  rw [← sum_fiberwise_of_maps_to hmaps fun I => ENNReal.ofReal (L.scale I.1)]
  have h1 : ∀ s ∈ Finset.Ico d₀ (d₀ + K), ∑ I ∈ T.filter (fun I => I.1 = s), ENNReal.ofReal (L.scale I.1) ≤
      ENNReal.ofReal (L.scale J.1) := fun s _ =>
    same_len (fun I hI => (mem_filter.1 hI).2) fun I hI => hJ I (mem_filter.1 hI).1
  refine (sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  have h2 : (Finset.Ico d₀ (d₀ + K)).card = K := by
    rw [Int.card_Ico]
    omega
  rw [h2, nsmul_eq_mul]

end Path

/-! ### The cell minimum -/

/-- `min(η, y) ≤ η^{1-p} y^p`. -/
theorem min_pow {η y : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : min η y ≤ η ^ (1 - p) * y ^ p := by
  have h1 : 0 ≤ 1 - p := by linarith
  have key : ∀ x : ℝ≥0∞, x = x ^ (1 - p) * x ^ p := by
    intro x
    rw [← ENNReal.rpow_add_of_nonneg _ _ h1 hp, sub_add_cancel, ENNReal.rpow_one]
  obtain ⟨m, hm⟩ : ∃ m, m = min η y := ⟨_, rfl⟩
  rw [← hm]
  calc m = m ^ (1 - p) * m ^ p := key m
    _ ≤ η ^ (1 - p) * y ^ p := by
        rw [hm]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) h1) (ENNReal.rpow_le_rpow (min_le_right _ _) hp)

/-- **The cell minimum**: absolute terms are removed by subadditivity, and the rest gains `η^{1-p}`. -/
theorem min_split {η x y : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : min η (x + y) ≤ x + η ^ (1 - p) * y ^ p := by
  have h1 : min η (x + y) ≤ x + min η y := by
    rcases le_total η y with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans le_add_self
    · rw [min_eq_right h]
      exact min_le_right _ _
  exact h1.trans (add_le_add le_rfl (min_pow hp hp1))

end

end TrilinearHilbert.Manuscript.Near

/-!
# Section 7.4 (pp. 59–60): frozen complements

"In a block, denote the outgoing complementary band stack by `(C^q_{G,s})_q` and the other complementary input by `D_{G,s}`.
Freeze both at `b`. … Expanding a freeze error gives a third strong factor. … If a current stack has size at most `C_0` and its
frozen stack has size greater than `2 C_0`, their difference has size greater than `C_0`. … Propagating such an event down its
block costs at most `K` in the integrated square budget.  Its square-root indicator is therefore a third strong factor. … On all
remaining uses, both frozen complements have bounded local `L²` norms on their entire ancestor hull inside the block."

* `s1_tri`, `sS_tri` — the triangle inequality for squared sizes;
* `structure Blk` — the blocks: uses, certified cells, current and frozen complements;
* `dl` — the squared size of the two freeze differences; `Lrg` — a large frozen complement; `lrg_dl`;
* `Flg` — the flagged uses; **`flg_sum`** — their budget; `tq`, **`tq_sum`** — the third strong factor and its budget;
* `nbf_subC`, `nbf_subD` — linearity of the coupled band sum in the complements;
* `frz`, **`freeze_err`** — the current band sum is the frozen one at the unflagged uses up to an error with the third factor;
* `unfl_cpl` — bounded frozen complements on the hull of the unflagged uses.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open VonNeumann (Admissible)
open ShortBlock (cell_meas cell_vol half_sq)
open scoped ENNReal NNReal Classical

noncomputable section

/-! ### The triangle inequality -/

theorem nsq_tri (f h : ℂ) : ‖f‖ₑ ^ 2 ≤ 2 * ‖h - f‖ₑ ^ 2 + 2 * ‖h‖ₑ ^ 2 := by
  have h1 : ‖f‖ ≤ ‖h - f‖ + ‖h‖ := by
    calc ‖f‖ = ‖h - (h - f)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖h‖ + ‖h - f‖ := norm_sub_le _ _
      _ = ‖h - f‖ + ‖h‖ := add_comm _ _
  have h2 : ‖f‖ ^ 2 ≤ 2 * ‖h - f‖ ^ 2 + 2 * ‖h‖ ^ 2 := by
    have h3 : ‖f‖ ^ 2 ≤ (‖h - f‖ + ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg f) h1 2
    nlinarith [sq_nonneg (‖h - f‖ - ‖h‖)]
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [← ofReal_nsq, ← ofReal_nsq, ← ofReal_nsq, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h2

theorem s1_tri (L : GridLattice) {f h : ℝ → ℂ} (hf : Ok2 f) (hh : Ok2 h) (I : GridCell) :
    s1 L f I ≤ 2 * s1 L (fun y => h y - f y) I + 2 * s1 L h I := by
  have m1 : Measurable fun y => 2 * ‖h y - f y‖ₑ ^ 2 := ((hh.1.sub hf.1).enorm.pow_const 2).const_mul 2
  have h1 : ∫⁻ y in cellInterval L I, ‖f y‖ₑ ^ 2 ≤
      2 * (∫⁻ y in cellInterval L I, ‖h y - f y‖ₑ ^ 2) + 2 * ∫⁻ y in cellInterval L I, ‖h y‖ₑ ^ 2 := by
    refine (lintegral_mono fun y => nsq_tri (f y) (h y)).trans (le_of_eq ?_)
    have m2 : Measurable fun y => ‖h y - f y‖ₑ ^ 2 := (hh.1.sub hf.1).enorm.pow_const 2
    have m3 : Measurable fun y => ‖h y‖ₑ ^ 2 := hh.1.enorm.pow_const 2
    rw [lintegral_add_left m1, lintegral_const_mul _ m2, lintegral_const_mul _ m3]
  rw [s1_eq, s1_eq, s1_eq]
  refine (ENNReal.div_le_div_right h1 _).trans (le_of_eq ?_)
  simp only [div_eq_mul_inv]
  ring

section Stack

variable {κ : Type} [Fintype κ]

theorem sS_tri (L : GridLattice) {f h : κ → ℝ → ℂ} (hf : ∀ p, Ok2 (f p)) (hh : ∀ p, Ok2 (h p)) (I : GridCell) :
    sS L f I ≤ 2 * sS L (fun p y => h p y - f p y) I + 2 * sS L h I := by
  rw [sS_eq L (fun p => (hf p).1), sS_eq L (fun p => (ok2_sub (hh p) (hf p)).1), sS_eq L (fun p => (hh p).1), mul_sum, mul_sum,
    ← sum_add_distrib]
  exact sum_le_sum fun p _ => s1_tri L (hf p) (hh p) I

/-! ### Blocks -/

variable {𝒱 : Type*}

/-- **The blocks of near-band terms.**  The index `g` is a group with one of its blocks, of first depth `d₀ g`.  `U g` are the
uses, `Nc g` the cells with a certificate: they contain the uses and are closed under ancestors in the block.  The current
complements `xc g s`, `xd g s` depend on the depth `s`, and have squared normalized size at most `c₀` on the certified cells;
`fc g`, `fd g` are the complements frozen at the block. -/
structure Blk (L : GridLattice) (U Nc : 𝒱 → Finset GridCell) (d₀ : 𝒱 → ℤ) (K : ℕ) (xc : 𝒱 → ℤ → κ → ℝ → ℂ)
    (xd : 𝒱 → ℤ → ℝ → ℂ) (fc : 𝒱 → κ → ℝ → ℂ) (fd : 𝒱 → ℝ → ℂ) (c₀ : ℝ≥0∞) : Prop where
  cer : ∀ g, U g ⊆ Nc g
  up : ∀ g, ∀ I ∈ Nc g, ∀ J : GridCell, cellInterval L I ⊆ cellInterval L J → d₀ g ≤ J.1 → J ∈ Nc g
  dep : ∀ g, ∀ I ∈ Nc g, d₀ g ≤ I.1 ∧ I.1 < d₀ g + K
  okc : ∀ g s p, Ok2 (xc g s p)
  okd : ∀ g s, Ok2 (xd g s)
  okfc : ∀ g p, Ok2 (fc g p)
  okfd : ∀ g, Ok2 (fd g)
  curc : ∀ g, ∀ J ∈ Nc g, sS L (xc g J.1) J ≤ c₀
  curd : ∀ g, ∀ J ∈ Nc g, s1 L (xd g J.1) J ≤ c₀
  one : 1 ≤ c₀

variable {L : GridLattice} {U Nc : 𝒱 → Finset GridCell} {d₀ : 𝒱 → ℤ} {K : ℕ} {xc : 𝒱 → ℤ → κ → ℝ → ℂ}
  {xd : 𝒱 → ℤ → ℝ → ℂ} {fc : 𝒱 → κ → ℝ → ℂ} {fd : 𝒱 → ℝ → ℂ} {c₀ : ℝ≥0∞}

/-- **The squared size of the freeze differences** at a cell. -/
def dl (L : GridLattice) (xc : 𝒱 → ℤ → κ → ℝ → ℂ) (xd : 𝒱 → ℤ → ℝ → ℂ) (fc : 𝒱 → κ → ℝ → ℂ) (fd : 𝒱 → ℝ → ℂ) (g : 𝒱)
    (J : GridCell) : ℝ≥0∞ :=
  sS L (fun p y => xc g J.1 p y - fc g p y) J + s1 L (fun y => xd g J.1 y - fd g y) J

/-- **A large frozen complement** at a cell. -/
def Lrg (L : GridLattice) (fc : 𝒱 → κ → ℝ → ℂ) (fd : 𝒱 → ℝ → ℂ) (c₀ : ℝ≥0∞) (g : 𝒱) (J : GridCell) : Prop :=
  4 * c₀ < sS L (fc g) J ∨ 4 * c₀ < s1 L (fd g) J

/-- **A flagged use**: a frozen complement is large at the use or at an ancestor in its block. -/
def Flg (L : GridLattice) (Nc : 𝒱 → Finset GridCell) (fc : 𝒱 → κ → ℝ → ℂ) (fd : 𝒱 → ℝ → ℂ) (c₀ : ℝ≥0∞) (g : 𝒱)
    (I : GridCell) : Prop :=
  ∃ J ∈ Nc g, cellInterval L I ⊆ cellInterval L J ∧ Lrg L fc fd c₀ g J

theorem big_diff {a A c : ℝ≥0∞} (h : 4 * c < a) (h1 : a ≤ 2 * A + 2 * c) : c ≤ A := by
  by_contra hlt
  have h2 : 2 * A + 2 * c ≤ 4 * c := by
    calc 2 * A + 2 * c ≤ 2 * c + 2 * c := add_le_add (mul_le_mul_right (not_le.1 hlt).le _) le_rfl
      _ = 4 * c := by ring
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

/-- **A large frozen complement is charged to the freeze difference.** -/
theorem lrg_dl (hB : Blk L U Nc d₀ K xc xd fc fd c₀) {g : 𝒱} {J : GridCell} (hJ : J ∈ Nc g) (h : Lrg L fc fd c₀ g J) :
    c₀ ≤ dl L xc xd fc fd g J := by
  rcases h with h | h
  · exact (big_diff h ((sS_tri L (hB.okfc g) (hB.okc g J.1) J).trans
      (add_le_add le_rfl (mul_le_mul_right (hB.curc g J hJ) _)))).trans le_self_add
  · exact (big_diff h ((s1_tri L (hB.okfd g) (hB.okd g J.1) J).trans
      (add_le_add le_rfl (mul_le_mul_right (hB.curd g J hJ) _)))).trans le_add_self

/-- **The budget of the flags**: the propagation down the block costs a factor `K`. -/
theorem flg_sum (hB : Blk L U Nc d₀ K xc xd fc fd c₀) (g : 𝒱) :
    c₀ * ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * (if Flg L Nc fc fd c₀ g I then 1 else 0) ≤
      K * ∑ J ∈ Nc g, ENNReal.ofReal (L.scale J.1) * dl L xc xd fc fd g J := by
  obtain ⟨V, hV⟩ : ∃ V : Finset GridCell, V = (U g).filter fun I => Flg L Nc fc fd c₀ g I := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset GridCell, S = (Nc g).filter fun J => Lrg L fc fd c₀ g J := ⟨_, rfl⟩
  have h1 : ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * (if Flg L Nc fc fd c₀ g I then 1 else 0) =
      ∑ I ∈ V, ENNReal.ofReal (L.scale I.1) := by
    rw [hV, sum_filter]
    refine sum_congr rfl fun I _ => ?_
    by_cases h : Flg L Nc fc fd c₀ g I
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero]
  have h2 : ∑ I ∈ V, ENNReal.ofReal (L.scale I.1) ≤
      ∑ J ∈ S, ∑ I ∈ V.filter (fun I => cellInterval L I ⊆ cellInterval L J), ENNReal.ofReal (L.scale I.1) := by
    refine cover_sum (fun J I => cellInterval L I ⊆ cellInterval L J) _ fun I hI => ?_
    rw [hV] at hI
    obtain ⟨J, hJ, hs, hl⟩ := (mem_filter.1 hI).2
    refine ⟨J, ?_, hs⟩
    rw [hS]
    exact mem_filter.2 ⟨hJ, hl⟩
  have h3 : ∀ J ∈ S, ∑ I ∈ V.filter (fun I => cellInterval L I ⊆ cellInterval L J), ENNReal.ofReal (L.scale I.1) ≤
      K * ENNReal.ofReal (L.scale J.1) := by
    intro J _
    refine depth_len (d₀ := d₀ g) (fun I hI => ?_) fun I hI => (mem_filter.1 hI).2
    have h4 := (mem_filter.1 hI).1
    rw [hV] at h4
    exact hB.dep g I (hB.cer g (mem_filter.1 h4).1)
  rw [h1]
  calc c₀ * ∑ I ∈ V, ENNReal.ofReal (L.scale I.1) ≤ c₀ * ∑ J ∈ S, K * ENNReal.ofReal (L.scale J.1) :=
        mul_le_mul_right (h2.trans (sum_le_sum h3)) _
    _ = ∑ J ∈ S, K * (ENNReal.ofReal (L.scale J.1) * c₀) := by
        rw [mul_sum]
        exact sum_congr rfl fun J _ => by ring
    _ ≤ ∑ J ∈ S, K * (ENNReal.ofReal (L.scale J.1) * dl L xc xd fc fd g J) := by
        refine sum_le_sum fun J hJ => mul_le_mul_right (mul_le_mul_right ?_ _) _
        rw [hS] at hJ
        exact lrg_dl hB (mem_filter.1 hJ).1 (mem_filter.1 hJ).2
    _ ≤ ∑ J ∈ Nc g, K * (ENNReal.ofReal (L.scale J.1) * dl L xc xd fc fd g J) := by
        refine sum_le_sum_of_subset ?_
        rw [hS]
        exact filter_subset _ _
    _ = K * ∑ J ∈ Nc g, ENNReal.ofReal (L.scale J.1) * dl L xc xd fc fd g J := (mul_sum _ _ _).symm

/-- **The third strong factor** of the freeze errors and of the flagged uses, squared. -/
def tq (L : GridLattice) (Nc : 𝒱 → Finset GridCell) (xc : 𝒱 → ℤ → κ → ℝ → ℂ) (xd : 𝒱 → ℤ → ℝ → ℂ) (fc : 𝒱 → κ → ℝ → ℂ)
    (fd : 𝒱 → ℝ → ℂ) (c₀ : ℝ≥0∞) (g : 𝒱) (I : GridCell) : ℝ≥0∞ :=
  dl L xc xd fc fd g I + if Flg L Nc fc fd c₀ g I then 1 else 0

/-- **The budget of the third factor.** -/
theorem tq_sum (hB : Blk L U Nc d₀ K xc xd fc fd c₀) (g : 𝒱) :
    ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * tq L Nc xc xd fc fd c₀ g I ≤
      (c₀ + K) * ∑ J ∈ Nc g, ENNReal.ofReal (L.scale J.1) * dl L xc xd fc fd g J := by
  have h1 : ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * tq L Nc xc xd fc fd c₀ g I =
      ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * dl L xc xd fc fd g I +
        ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * (if Flg L Nc fc fd c₀ g I then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun I _ => mul_add _ _ _
  have up : ∀ x : ℝ≥0∞, x ≤ c₀ * x := fun x =>
    calc x = 1 * x := (one_mul x).symm
      _ ≤ c₀ * x := mul_le_mul_left hB.one _
  rw [h1, add_mul]
  exact add_le_add ((sum_le_sum_of_subset (hB.cer g)).trans (up _)) ((up _).trans (flg_sum hB g))

/-! ### Linearity in the complements -/

section Lin

variable {I : GridCell} {D₀ : ℝ} {w : GridCell → ℝ → ℝ → ℂ} {A C C' : κ → ℝ → ℂ} {B D D' : ℝ → ℂ}

theorem nbf_subC (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ (w I)) (e : Equiv.Perm (Fin 4)) (hA : ∀ p, Ok2 (A p))
    (hB : Ok2 B) (hC : ∀ p, Ok2 (C p)) (hC' : ∀ p, Ok2 (C' p)) (hD : Ok2 D) :
    nbf L w e A B (fun p y => C p y - C' p y) D I = nbf L w e A B C D I - nbf L w e A B C' D I := by
  unfold nbf
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun p _ => fm_sub2 hw e (hA p) hB (hC p) (hC' p) hD

theorem nbf_subD (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ (w I)) (e : Equiv.Perm (Fin 4)) (hA : ∀ p, Ok2 (A p))
    (hB : Ok2 B) (hC : ∀ p, Ok2 (C p)) (hD : Ok2 D) (hD' : Ok2 D') :
    nbf L w e A B C (fun y => D y - D' y) I = nbf L w e A B C D I - nbf L w e A B C D' I := by
  unfold nbf
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun p _ => fm_sub3 hw e (hA p) hB (hC p) hD hD'

end Lin

/-! ### The freeze error -/

/-- **The frozen band sum**, dropped at the flagged uses. -/
def frz (L : GridLattice) (Nc : 𝒱 → Finset GridCell) (fc : 𝒱 → κ → ℝ → ℂ) (fd : 𝒱 → ℝ → ℂ) (c₀ : ℝ≥0∞)
    (w : GridCell → ℝ → ℝ → ℂ) (e : Equiv.Perm (Fin 4)) (A : κ → ℝ → ℂ) (B : ℝ → ℂ) (g : 𝒱) (I : GridCell) : ℂ :=
  if Flg L Nc fc fd c₀ g I then 0 else nbf L w e A B (fc g) (fd g) I

theorem sqrt_le_self {c : ℝ≥0∞} (hc : 1 ≤ c) : c ^ (1 / 2 : ℝ) ≤ c := by
  have h1 : 1 ≤ c ^ (1 / 2 : ℝ) := by
    have h2 := ENNReal.rpow_le_rpow hc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [ENNReal.one_rpow] at h2
  calc c ^ (1 / 2 : ℝ) = c ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
    _ ≤ c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) := mul_le_mul_right h1 _
    _ = c := by rw [← sq, half_sq]

/-- **The freeze error** has the third strong factor `tq`, also at the flagged uses. -/
theorem freeze_err (hB : Blk L U Nc d₀ K xc xd fc fd c₀) {g : 𝒱} {I : GridCell} (hI : I ∈ U g) {D₀ : ℝ}
    {w : GridCell → ℝ → ℝ → ℂ} (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ (w I)) (e : Equiv.Perm (Fin 4))
    {A : κ → ℝ → ℂ} {B : ℝ → ℂ} (hA : ∀ p, Ok2 (A p)) (hBb : Ok2 B) :
    ‖nbf L w e A B (xc g I.1) (xd g I.1) I - frz L Nc fc fd c₀ w e A B g I‖ₑ ≤
      ENNReal.ofReal D₀ * (4 * c₀) *
        (sS L A I ^ (1 / 2 : ℝ) * s1 L B I ^ (1 / 2 : ℝ) * tq L Nc xc xd fc fd c₀ g I ^ (1 / 2 : ℝ)) := by
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hN := hB.cer g hI
  obtain ⟨X, hX⟩ : ∃ X, X = sS L A I ^ (1 / 2 : ℝ) * s1 L B I ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = tq L Nc xc xd fc fd c₀ g I ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hc := ENNReal.rpow_le_rpow (hB.curc g I hN) half
  have hd := ENNReal.rpow_le_rpow (hB.curd g I hN) half
  have hs := sqrt_le_self hB.one
  have hcc : c₀ ^ (1 / 2 : ℝ) * c₀ ^ (1 / 2 : ℝ) = c₀ := by rw [← sq, half_sq]
  rw [← hX, ← hT]
  by_cases hF : Flg L Nc fc fd c₀ g I
  · have h1 : 1 ≤ T := by
      have h2 : 1 ≤ tq L Nc xc xd fc fd c₀ g I := by
        unfold tq
        rw [if_pos hF]
        exact le_add_self
      have h3 := ENNReal.rpow_le_rpow h2 half
      rwa [ENNReal.one_rpow, ← hT] at h3
    have h4 : frz L Nc fc fd c₀ w e A B g I = 0 := if_pos hF
    rw [h4, sub_zero]
    calc ‖nbf L w e A B (xc g I.1) (xd g I.1) I‖ₑ ≤ ENNReal.ofReal D₀ * (sS L A I ^ (1 / 2 : ℝ) * s1 L B I ^ (1 / 2 : ℝ) *
          (sS L (xc g I.1) I ^ (1 / 2 : ℝ) * s1 L (xd g I.1) I ^ (1 / 2 : ℝ))) :=
          nbf_le hw e hA hBb (hB.okc g I.1) (hB.okd g I.1)
      _ ≤ ENNReal.ofReal D₀ * (X * (c₀ ^ (1 / 2 : ℝ) * c₀ ^ (1 / 2 : ℝ))) := by
          rw [← hX]
          exact mul_le_mul_right (mul_le_mul_right (mul_le_mul' hc hd) _) _
      _ = ENNReal.ofReal D₀ * c₀ * (X * 1) := by
          rw [hcc]
          ring
      _ ≤ ENNReal.ofReal D₀ * (4 * c₀) * (X * T) := by
          refine mul_le_mul' (mul_le_mul_right ?_ _) (mul_le_mul_right h1 _)
          calc c₀ = 1 * c₀ := (one_mul _).symm
            _ ≤ 4 * c₀ := mul_le_mul_left (by norm_num) _
  · have h4 : frz L Nc fc fd c₀ w e A B g I = nbf L w e A B (fc g) (fd g) I := if_neg hF
    -- the frozen stack is not large at the use
    have h5 : sS L (fc g) I ≤ 4 * c₀ := by
      by_contra hlt
      exact hF ⟨I, hN, Set.Subset.rfl, Or.inl (not_le.1 hlt)⟩
    have h6 : sS L (fc g) I ^ (1 / 2 : ℝ) ≤ 2 * c₀ := by
      refine (ENNReal.rpow_le_rpow h5 half).trans ?_
      have e4 : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
        have e5 : (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) := by
          rw [ENNReal.rpow_two]
          norm_num
        rw [e5, ← ENNReal.rpow_mul]
        norm_num
      rw [ENNReal.mul_rpow_of_nonneg _ _ half, e4]
      exact mul_le_mul_right hs _
    have hdl : dl L xc xd fc fd g I ≤ tq L Nc xc xd fc fd c₀ g I := le_self_add
    have h7 : sS L (fun p y => xc g I.1 p y - fc g p y) I ^ (1 / 2 : ℝ) ≤ T := by
      rw [hT]
      exact ENNReal.rpow_le_rpow (le_self_add.trans hdl) half
    have h8 : s1 L (fun y => xd g I.1 y - fd g y) I ^ (1 / 2 : ℝ) ≤ T := by
      rw [hT]
      exact ENNReal.rpow_le_rpow (le_add_self.trans hdl) half
    have h9 : nbf L w e A B (xc g I.1) (xd g I.1) I - frz L Nc fc fd c₀ w e A B g I =
        nbf L w e A B (fun p y => xc g I.1 p y - fc g p y) (xd g I.1) I +
          nbf L w e A B (fc g) (fun y => xd g I.1 y - fd g y) I := by
      rw [h4, nbf_subC hw e hA hBb (hB.okc g I.1) (hB.okfc g) (hB.okd g I.1),
        nbf_subD hw e hA hBb (hB.okfc g) (hB.okd g I.1) (hB.okfd g)]
      ring
    have h10 : ‖nbf L w e A B (fun p y => xc g I.1 p y - fc g p y) (xd g I.1) I‖ₑ ≤
        ENNReal.ofReal D₀ * (X * (T * c₀)) := by
      refine (nbf_le hw e hA hBb (fun p => ok2_sub (hB.okc g I.1 p) (hB.okfc g p)) (hB.okd g I.1)).trans ?_
      rw [← hX]
      exact mul_le_mul_right (mul_le_mul_right (mul_le_mul' h7 (hd.trans hs)) _) _
    have h11 : ‖nbf L w e A B (fc g) (fun y => xd g I.1 y - fd g y) I‖ₑ ≤ ENNReal.ofReal D₀ * (X * (2 * c₀ * T)) := by
      refine (nbf_le hw e hA hBb (hB.okfc g) (ok2_sub (hB.okd g I.1) (hB.okfd g))).trans ?_
      rw [← hX]
      exact mul_le_mul_right (mul_le_mul_right (mul_le_mul' h6 h8) _) _
    rw [h9]
    calc ‖nbf L w e A B (fun p y => xc g I.1 p y - fc g p y) (xd g I.1) I +
          nbf L w e A B (fc g) (fun y => xd g I.1 y - fd g y) I‖ₑ ≤
          ENNReal.ofReal D₀ * (X * (T * c₀)) + ENNReal.ofReal D₀ * (X * (2 * c₀ * T)) :=
          (enorm_add_le _ _).trans (add_le_add h10 h11)
      _ = ENNReal.ofReal D₀ * (3 * c₀) * (X * T) := by ring
      _ ≤ ENNReal.ofReal D₀ * (4 * c₀) * (X * T) :=
          mul_le_mul_left (mul_le_mul_right (mul_le_mul_left (by norm_num) _) _) _

/-- **Bounded frozen complements on the hull of the unflagged uses.** -/
theorem unfl_cpl (hB : Blk L U Nc d₀ K xc xd fc fd c₀) {g : 𝒱} {V : Finset GridCell} (hV : V ⊆ U g)
    (hF : ∀ I ∈ V, ¬ Flg L Nc fc fd c₀ g I) : Cpl L (hul L V (d₀ g) K) (fc g) (fd g) (4 * c₀) := by
  have hVd : ∀ I ∈ V, d₀ g ≤ I.1 ∧ I.1 < d₀ g + K := fun I hI => hB.dep g I (hB.cer g (hV hI))
  have key : ∀ J ∈ hul L V (d₀ g) K, ¬ Lrg L fc fd c₀ g J := by
    intro J hJ hl
    obtain ⟨I, hI, R, hR, h1, h2⟩ := (mem_hul hVd J).1 hJ
    have h3 := dep_of_sub h2
    have h4 := (hVd R hR).1
    exact hF I hI ⟨J, hB.up g I (hB.cer g (hV hI)) J h1 (h4.trans h3), h1, hl⟩
  constructor
  · intro J hJ
    have h1 : sS L (fc g) J ≤ 4 * c₀ := by
      by_contra hlt
      exact key J hJ (Or.inl (not_le.1 hlt))
    rw [← av_mul L _ J]
    exact mul_le_mul_left h1 _
  · intro J hJ
    have h1 : s1 L (fd g) J ≤ 4 * c₀ := by
      by_contra hlt
      exact key J hJ (Or.inr (not_le.1 hlt))
    rw [← av_mul L _ J]
    exact mul_le_mul_left h1 _

end Stack

end

end TrilinearHilbert.Manuscript.Near

/-!
# Proposition 7.5 (pp. 60–62): the coupled near-band terms of one offset

"Fix one of the configurations in Lemma 7.4. … Lemma 7.4, the common maximal cuts, and the sparse comparison then give
Equation (19) for the remaining terms."

* `structure Rp` — the inputs of a side at the uses are sums over the configurations of selected fixed functions, as in the
  conclusion of Lemma 7.4;
* `nbf_exp`, `nbf_exp_le` — the expansion of the coupled band sum over the two configurations;
* `union_len` — the length of a union of cuts;
* **`near_abs`** — the near-band estimate for the frozen terms at the unflagged uses, after the common cuts for the hull
  maxima: all configurations, groups and blocks are summed, and the kept cells may be cut further.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open VonNeumann (Admissible)
open ShortBlock (cell_meas cell_vol)
open scoped ENNReal NNReal Classical

noncomputable section

/-- **Fixed stacks for the inputs of a side.**  At a use `I` of the index `g`, the input is the sum over the configurations `c` of
the fixed functions `f g c` at the positions `pos g c I`; `τ` is the band index. -/
structure Rp {𝒱 𝒞 τ ι : Type*} [Fintype 𝒞] (L : GridLattice) (U : 𝒱 → Finset GridCell) (x : 𝒱 → GridCell → τ → ℝ → ℂ)
    (f : 𝒱 → 𝒞 → ι → τ → ℝ → ℂ) (pos : 𝒱 → 𝒞 → GridCell → ι) (ε : 𝒱 → 𝒞 → GridCell → ℂ) : Prop where
  okx : ∀ g I p, Ok2 (x g I p)
  okf : ∀ g c i p, Ok2 (f g c i p)
  unit : ∀ g c I, ‖ε g c I‖ₑ ≤ 1
  rep : ∀ g, ∀ I ∈ U g, ∀ p, ∀ᵐ y ∂(volume.restrict (cellInterval L I)), x g I p y = ∑ c, ε g c I * f g c (pos g c I) p y

/-! ### The expansion over the configurations -/

section Expand

variable {κ : Type} [Fintype κ] {𝒞 𝒞' : Type*} [Fintype 𝒞] [Fintype 𝒞'] {L : GridLattice} {I : GridCell} {D₀ : ℝ}
  {w : GridCell → ℝ → ℝ → ℂ} {xa C : κ → ℝ → ℂ} {xb D : ℝ → ℂ} {a : 𝒞 → κ → ℝ → ℂ} {b : 𝒞' → ℝ → ℂ} {α : 𝒞 → ℂ} {β : 𝒞' → ℂ}

/-- **The expansion of the coupled band sum.** -/
theorem nbf_exp (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ (w I)) (e : Equiv.Perm (Fin 4)) (oa : ∀ p, Ok2 (xa p))
    (ob : Ok2 xb) (oa' : ∀ c p, Ok2 (a c p)) (ob' : ∀ c, Ok2 (b c)) (oC : ∀ p, Ok2 (C p)) (oD : Ok2 D)
    (ra : ∀ p, ∀ᵐ y ∂(volume.restrict (cellInterval L I)), xa p y = ∑ c, α c * a c p y)
    (rb : ∀ᵐ y ∂(volume.restrict (cellInterval L I)), xb y = ∑ c, β c * b c y) :
    nbf L w e xa xb C D I = ∑ c, ∑ c', α c * β c' * nbf L w e (a c) (b c') C D I := by
  have sa : ∀ p, Ok2 fun y => ∑ c, α c * a c p y := fun p => ok2_sum univ fun c _ => ok2_mul (oa' c p) (α c)
  have sb : Ok2 fun y => ∑ c, β c * b c y := ok2_sum univ fun c _ => ok2_mul (ob' c) (β c)
  have h1 : ∀ p, fm (L.scale I.1) (w I) e (xa p) xb (C p) D =
      ∑ c, ∑ c', α c * β c' * fm (L.scale I.1) (w I) e (a c p) (b c') (C p) D := by
    intro p
    rw [fm_congr hw e (oa p) (sa p) ob (oC p) oD (ra p), fm_congr1 hw e (sa p) ob sb (oC p) oD rb,
      fm_sum hw e univ α (fun c _ => oa' c p) sb (oC p) oD]
    refine sum_congr rfl fun c _ => ?_
    rw [fm_sum1 hw e univ β (oa' c p) (fun c' _ => ob' c') (oC p) oD, mul_sum]
    exact sum_congr rfl fun c' _ => (mul_assoc _ _ _).symm
  calc nbf L w e xa xb C D I = ∑ p, ∑ c, ∑ c', α c * β c' * fm (L.scale I.1) (w I) e (a c p) (b c') (C p) D :=
        sum_congr rfl fun p _ => h1 p
    _ = ∑ c, ∑ p, ∑ c', α c * β c' * fm (L.scale I.1) (w I) e (a c p) (b c') (C p) D := sum_comm
    _ = ∑ c, ∑ c', ∑ p, α c * β c' * fm (L.scale I.1) (w I) e (a c p) (b c') (C p) D :=
        sum_congr rfl fun c _ => sum_comm
    _ = ∑ c, ∑ c', α c * β c' * nbf L w e (a c) (b c') C D I :=
        sum_congr rfl fun c _ => sum_congr rfl fun c' _ => (mul_sum _ _ _).symm

theorem nbf_exp_le (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ (w I)) (e : Equiv.Perm (Fin 4)) (oa : ∀ p, Ok2 (xa p))
    (ob : Ok2 xb) (oa' : ∀ c p, Ok2 (a c p)) (ob' : ∀ c, Ok2 (b c)) (oC : ∀ p, Ok2 (C p)) (oD : Ok2 D)
    (ra : ∀ p, ∀ᵐ y ∂(volume.restrict (cellInterval L I)), xa p y = ∑ c, α c * a c p y)
    (rb : ∀ᵐ y ∂(volume.restrict (cellInterval L I)), xb y = ∑ c, β c * b c y) (ha : ∀ c, ‖α c‖ₑ ≤ 1)
    (hb : ∀ c, ‖β c‖ₑ ≤ 1) :
    ‖nbf L w e xa xb C D I‖ₑ ≤ ∑ c, ∑ c', ‖nbf L w e (a c) (b c') C D I‖ₑ := by
  rw [nbf_exp hw e oa ob oa' ob' oC oD ra rb]
  refine (enorm_sum_le _ _).trans (sum_le_sum fun c _ => (enorm_sum_le _ _).trans (sum_le_sum fun c' _ => ?_))
  rw [enorm_mul, enorm_mul]
  calc ‖α c‖ₑ * ‖β c'‖ₑ * ‖nbf L w e (a c) (b c') C D I‖ₑ ≤ 1 * 1 * ‖nbf L w e (a c) (b c') C D I‖ₑ :=
        mul_le_mul_left (mul_le_mul' (ha c) (hb c')) _
    _ = ‖nbf L w e (a c) (b c') C D I‖ₑ := by rw [one_mul, one_mul]

end Expand

/-- The length of a union of cuts. -/
theorem union_len {α : Type*} [DecidableEq α] (S T : Finset α) (X : α → ℝ≥0∞) : ∑ i ∈ S ∪ T, X i ≤ ∑ i ∈ S, X i + ∑ i ∈ T, X i := by
  rw [← sum_union_inter]
  exact le_self_add

/-! ### The near-band estimate -/

section Near

variable {𝒱 𝒞 𝒞' : Type*} [Fintype 𝒱] [Fintype 𝒞] [Fintype 𝒞'] {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {L : GridLattice} {Rt : GridCell} {U Nc : 𝒱 → Finset GridCell} {d₀ : 𝒱 → ℤ} {K N : ℕ} {xc : 𝒱 → ℤ → κ → ℝ → ℂ}
  {xd : 𝒱 → ℤ → ℝ → ℂ} {fc : 𝒱 → κ → ℝ → ℂ} {fd : 𝒱 → ℝ → ℂ} {c₀ : ℝ≥0∞} {q c0 C0 : ℝ} {Cq : ℝ≥0∞}
  {w : GridCell → ℝ → ℝ → ℂ} {xa : 𝒱 → GridCell → κ → ℝ → ℂ} {xb : 𝒱 → GridCell → Fin 1 → ℝ → ℂ}
  {fa : 𝒱 → 𝒞 → ι → κ → ℝ → ℂ} {fb : 𝒱 → 𝒞' → ι' → Fin 1 → ℝ → ℂ} {pa : 𝒱 → 𝒞 → GridCell → ι}
  {pb : 𝒱 → 𝒞' → GridCell → ι'} {ea : 𝒱 → 𝒞 → GridCell → ℂ} {eb : 𝒱 → 𝒞' → GridCell → ℂ}

/-- The fixed functions of one index and one pair of configurations. -/
theorem rp_good (hB : Blk L U Nc d₀ K xc xd fc fd c₀) (hA : Rp L U xa fa pa ea) (hBb : Rp L U xb fb pb eb) (g : 𝒱) (c : 𝒞)
    (c' : 𝒞') : Good (fa g c) (fun j => fb g c' j 0) (fc g) (fd g) where
  mA := fun i p => (hA.okf g c i p).1
  mB := fun j => (hBb.okf g c' j 0).1
  mC := fun p => (hB.okfc g p).1
  mD := (hB.okfd g).1
  sA := fun i p => (hA.okf g c i p).2
  sB := fun j => (hBb.okf g c' j 0).2
  sC := fun p => (hB.okfc g p).2
  sD := (hB.okfd g).2

theorem nb_one (f : ι' → Fin 1 → ℝ → ℂ) (y : ℝ) : nb (fun j => f j 0) y = na f y :=
  sum_congr rfl fun i _ => (Fin.sum_univ_one (fun p => ‖f i p y‖ ^ 2)).symm

/-- **The near-band estimate for the frozen terms.**  `Ea`, `Eb` are the energies of the fixed stacks, summed over the groups, the
blocks and the pairs of configurations; `M` bounds the total length of the supports.  After cuts of total length at most
`4 |R| / t`, the frozen coupled band sums at the unflagged uses have the absolute bound (19) before the coefficient `1/P`.  The
bound holds for every subfamily `T'` of kept cells. -/
theorem near_abs (h72 : L72 q c0 C0 4 Cq) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hB : Blk L U Nc d₀ K xc xd fc fd c₀)
    (hct : c₀ ≠ ⊤) (hA : Rp L U xa fa pa ea) (hBb : Rp L U xb fb pb eb) (hN : ∀ g, CellDepthRange (U g) N)
    (hw : ∀ g, ∀ I ∈ U g, AdmissibleKernel L I c0 C0 (w I)) (hR : ∀ g, ∀ I ∈ U g, cellInterval L I ⊆ cellInterval L Rt)
    (e : Equiv.Perm (Fin 4)) {Ea Eb M t : ℝ≥0} (hEa : Ea ≠ 0) (hEb : Eb ≠ 0) (hM : 1 ≤ M) (ht : 1 ≤ t)
    (ha : (Fintype.card 𝒞' : ℝ≥0∞) * ∑ g, ∑ c, ∫⁻ y, ENNReal.ofReal (na (fa g c) y) ≤ Ea * ENNReal.ofReal (L.scale Rt.1))
    (hb : (Fintype.card 𝒞 : ℝ≥0∞) * ∑ g, ∑ c, ∫⁻ y, ENNReal.ofReal (na (fb g c) y) ≤ Eb * ENNReal.ofReal (L.scale Rt.1))
    (hs : (Fintype.card 𝒞 : ℝ≥0∞) * (Fintype.card 𝒞' * ∑ g, volume (⋃ I ∈ U g, cellInterval L I)) ≤
      M * ENNReal.ofReal (L.scale Rt.1)) :
    ∃ 𝒟 : Finset GridCell, (∀ D ∈ 𝒟, cellInterval L D ⊆ cellInterval L Rt) ∧
      ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ 4 * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
        ∀ T' : Finset GridCell, (∀ I ∈ T', Kp L 𝒟 I) →
          ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) *
              ‖∑ g, if I ∈ U g then frz L Nc fc fd c₀ w e (xa g I) (xb g I 0) g I else 0‖ₑ ≤
            Knb q c0 C0 K N Cq (4 * c₀) * (2 * ((Ucap t M Ea : ℝ≥0∞) ^ (1 / 2 : ℝ) * (Ucap t M Eb : ℝ≥0∞) ^ (1 / 2 : ℝ) *
              ENNReal.ofReal (L.scale Rt.1))) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ENNReal.ofReal (L.scale Rt.1) := ⟨_, rfl⟩
  have hUd : ∀ g, ∀ I ∈ U g, d₀ g ≤ I.1 ∧ I.1 < d₀ g + K := fun g I hI => hB.dep g I (hB.cer g hI)
  -- the hulls of all uses, for all configurations
  obtain ⟨H, hH⟩ : ∃ H : 𝒱 × 𝒞 × 𝒞' → Finset GridCell, H = fun ν => hul L (U ν.1) (d₀ ν.1) K := ⟨_, rfl⟩
  have hHR : ∀ ν, ∀ J ∈ H ν, cellInterval L J ⊆ cellInterval L Rt := by
    intro ν J hJ
    rw [hH] at hJ
    obtain ⟨_, _, R, hR', _, h2⟩ := (mem_hul (hUd ν.1) J).1 hJ
    exact h2.trans (hR ν.1 R hR')
  have hbase : ∀ ν, ∀ J ∈ H ν, Rt.1 ≤ J.1 := fun ν J hJ => dep_of_sub (hHR ν J hJ)
  have hsum : ∀ X : 𝒱 → 𝒞 → 𝒞' → ℝ≥0∞, ∑ ν : 𝒱 × 𝒞 × 𝒞', X ν.1 ν.2.1 ν.2.2 = ∑ g, ∑ c, ∑ c', X g c c' := by
    intro X
    refine (Fintype.sum_prod_type fun ν : 𝒱 × 𝒞 × 𝒞' => X ν.1 ν.2.1 ν.2.2).trans (sum_congr rfl fun g _ => ?_)
    exact Fintype.sum_prod_type fun ν : 𝒞 × 𝒞' => X g ν.1 ν.2
  have hsupp : ∑ ν, volume (⋃ J ∈ H ν, cellInterval L J) ≤ (M : ℝ≥0∞) * ρ := by
    calc ∑ ν, volume (⋃ J ∈ H ν, cellInterval L J) ≤
          ∑ ν : 𝒱 × 𝒞 × 𝒞', volume (⋃ I ∈ U ν.1, cellInterval L I) := by
          refine sum_le_sum fun ν _ => measure_mono ?_
          rw [hH]
          exact hul_union (hUd ν.1)
      _ = ∑ g, ∑ _c : 𝒞, ∑ _c' : 𝒞', volume (⋃ I ∈ U g, cellInterval L I) :=
          hsum fun g _ _ => volume (⋃ I ∈ U g, cellInterval L I)
      _ = (Fintype.card 𝒞 : ℝ≥0∞) * (Fintype.card 𝒞' * ∑ g, volume (⋃ I ∈ U g, cellInterval L I)) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun g _ => ?_
          rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (M : ℝ≥0∞) * ρ := by
          rw [hρ]
          exact hs
  have hG := fun ν : 𝒱 × 𝒞 × 𝒞' => rp_good hB hA hBb ν.1 ν.2.1 ν.2.2
  have hea : ∑ ν : 𝒱 × 𝒞 × 𝒞', ∫⁻ y, ENNReal.ofReal (na (fa ν.1 ν.2.1) y) ≤ (Ea : ℝ≥0∞) * ρ := by
    refine le_trans (le_of_eq ?_) (ha.trans (le_of_eq (by rw [hρ])))
    refine (hsum fun g c _ => ∫⁻ y, ENNReal.ofReal (na (fa g c) y)).trans ?_
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have heb : ∑ ν : 𝒱 × 𝒞 × 𝒞', ∫⁻ y, ENNReal.ofReal (nb (fun j => fb ν.1 ν.2.2 j 0) y) ≤ (Eb : ℝ≥0∞) * ρ := by
    refine le_trans (le_of_eq ?_) (hb.trans (le_of_eq (by rw [hρ])))
    have h1 : ∀ g c', ∫⁻ y, ENNReal.ofReal (nb (fun j => fb g c' j 0) y) = ∫⁻ y, ENNReal.ofReal (na (fb g c') y) :=
      fun g c' => lintegral_congr fun y => by rw [nb_one (fb g c') y]
    refine (hsum fun g _ c' => ∫⁻ y, ENNReal.ofReal (nb (fun j => fb g c' j 0) y)).trans ?_
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    congr 1
    exact sum_congr rfl fun c' _ => h1 g c'
  obtain ⟨𝒟a, a1, a2, a3⟩ := hull_cut H (fun ν y => ENNReal.ofReal (na (fa ν.1 ν.2.1) y)) hbase
    (fun ν J => (hG ν).fin (cellInterval L J) 0) hEa hM ht hsupp hea
  obtain ⟨𝒟b, b1, b2, b3⟩ := hull_cut H (fun ν y => ENNReal.ofReal (nb (fun j => fb ν.1 ν.2.2 j 0) y)) hbase
    (fun ν J => (hG ν).fin (cellInterval L J) 1) hEb hM ht hsupp heb
  rw [← hρ]
  refine ⟨𝒟a ∪ 𝒟b, ?_, ?_, ?_⟩
  · intro D hD
    rcases mem_union.1 hD with h | h
    · obtain ⟨ν, hν⟩ := a1 D h
      exact hHR ν D hν
    · obtain ⟨ν, hν⟩ := b1 D h
      exact hHR ν D hν
  · refine (union_len 𝒟a 𝒟b _).trans ((add_le_add a2 b2).trans (le_of_eq ?_))
    ring
  · intro T' hT'
    -- the kept unflagged uses
    obtain ⟨V, hV⟩ : ∃ V : 𝒱 → Finset GridCell, V = fun g => T'.filter fun I => I ∈ U g ∧ ¬ Flg L Nc fc fd c₀ g I := ⟨_, rfl⟩
    have hVm : ∀ g, ∀ I ∈ V g, I ∈ T' ∧ I ∈ U g ∧ ¬ Flg L Nc fc fd c₀ g I := by
      intro g I hI
      rw [hV] at hI
      exact mem_filter.1 hI
    have hVU : ∀ g, V g ⊆ U g := fun g I hI => (hVm g I hI).2.1
    have hVd : ∀ g, ∀ I ∈ V g, d₀ g ≤ I.1 ∧ I.1 < d₀ g + K := fun g I hI => hUd g I (hVU g hI)
    obtain ⟨H', hH'⟩ : ∃ H' : 𝒱 × 𝒞 × 𝒞' → Finset GridCell, H' = fun ν => hul L (V ν.1) (d₀ ν.1) K := ⟨_, rfl⟩
    have hsub : ∀ ν, H' ν ⊆ H ν := by
      intro ν
      rw [hH, hH']
      exact hul_mono (hUd ν.1) (hVU ν.1)
    have hkeep : ∀ ν, ∀ J ∈ H' ν, Kp L (𝒟a ∪ 𝒟b) J := by
      intro ν J hJ
      rw [hH'] at hJ
      obtain ⟨I, hI, _, _, h1, _⟩ := (mem_hul (hVd ν.1) J).1 hJ
      exact kp_up h1 (hT' I (hVm ν.1 I hI).1)
    have hmain := near_sum (𝒱 := 𝒱 × 𝒞 × 𝒞') (L := L) (Rt := Rt) (H := H') (U := fun ν => V ν.1) (d₀ := fun ν => d₀ ν.1)
      (K := K) (N := N) (A := fun ν => fa ν.1 ν.2.1) (B := fun ν j => fb ν.1 ν.2.2 j 0) (C := fun ν => fc ν.1)
      (D := fun ν => fd ν.1) (c₁ := 4 * c₀) (w := fun _ => w) (Ea := Ucap t M Ea) (Eb := Ucap t M Eb) h72 hc0 hC0 hG
      (fun ν => by
        rw [hH']
        exact hul_hull (hVd ν.1))
      (fun ν => by
        rw [hH']
        exact unfl_cpl hB (hVU ν.1) fun I hI => (hVm ν.1 I hI).2.2)
      (ENNReal.mul_ne_top (by norm_num) hct)
      (fun ν => by
        obtain ⟨n, hn⟩ := hN ν.1
        exact ⟨n, fun I hI => hn I (hVU ν.1 hI)⟩)
      (fun ν I hI => hw ν.1 I (hVU ν.1 hI)) (fun ν J hJ => hHR ν J (hsub ν hJ)) e (fun ν => pa ν.1 ν.2.1)
      (fun ν => pb ν.1 ν.2.2) (a3 H' hsub fun ν J hJ => kp_mono subset_union_left (hkeep ν J hJ))
      (b3 H' hsub fun ν J hJ => kp_mono subset_union_right (hkeep ν J hJ))
    rw [← hρ] at hmain
    refine le_trans ?_ hmain
    -- one index and one cell
    have hone : ∀ g, ∀ I ∈ V g, ‖nbf L w e (xa g I) (xb g I 0) (fc g) (fd g) I‖ₑ ≤
        ∑ c, ∑ c', ‖nbf L w e (fa g c (pa g c I)) (fb g c' (pb g c' I) 0) (fc g) (fd g) I‖ₑ := by
      intro g I hI
      exact nbf_exp_le (admissible_of_gridCell hc0 hC0 (hw g I (hVU g hI))) e (hA.okx g I) (hBb.okx g I 0)
        (fun c p => hA.okf g c (pa g c I) p) (fun c' => hBb.okf g c' (pb g c' I) 0) (hB.okfc g) (hB.okfd g)
        (hA.rep g I (hVU g hI)) (hBb.rep g I (hVU g hI) 0) (fun c => hA.unit g c I) fun c' => hBb.unit g c' I
    calc ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) *
          ‖∑ g, if I ∈ U g then frz L Nc fc fd c₀ w e (xa g I) (xb g I 0) g I else 0‖ₑ ≤
          ∑ I ∈ T', ∑ g, if I ∈ U g ∧ ¬ Flg L Nc fc fd c₀ g I then
            ENNReal.ofReal (L.scale I.1) * ‖nbf L w e (xa g I) (xb g I 0) (fc g) (fd g) I‖ₑ else 0 := by
          refine sum_le_sum fun I _ => (mul_le_mul_right (enorm_sum_le _ _) _).trans (le_of_eq ?_)
          rw [mul_sum]
          refine sum_congr rfl fun g _ => ?_
          by_cases h1 : I ∈ U g
          · by_cases h2 : Flg L Nc fc fd c₀ g I
            · have h3 : ¬ (I ∈ U g ∧ ¬ Flg L Nc fc fd c₀ g I) := fun h => h.2 h2
              have h4 : frz L Nc fc fd c₀ w e (xa g I) (xb g I 0) g I = 0 := if_pos h2
              rw [if_pos h1, if_neg h3, h4, enorm_zero, mul_zero]
            · have h4 : frz L Nc fc fd c₀ w e (xa g I) (xb g I 0) g I =
                  nbf L w e (xa g I) (xb g I 0) (fc g) (fd g) I := if_neg h2
              rw [if_pos h1, if_pos ⟨h1, h2⟩, h4]
          · have h3 : ¬ (I ∈ U g ∧ ¬ Flg L Nc fc fd c₀ g I) := fun h => h1 h.1
            rw [if_neg h1, if_neg h3, enorm_zero, mul_zero]
      _ = ∑ g, ∑ I ∈ V g, ENNReal.ofReal (L.scale I.1) * ‖nbf L w e (xa g I) (xb g I 0) (fc g) (fd g) I‖ₑ := by
          rw [sum_comm, hV]
          exact sum_congr rfl fun g _ => (sum_filter _ _).symm
      _ ≤ ∑ g, ∑ I ∈ V g, ∑ c, ∑ c', ENNReal.ofReal (L.scale I.1) *
            ‖nbf L w e (fa g c (pa g c I)) (fb g c' (pb g c' I) 0) (fc g) (fd g) I‖ₑ := by
          refine sum_le_sum fun g _ => sum_le_sum fun I hI => (mul_le_mul_right (hone g I hI) _).trans (le_of_eq ?_)
          rw [mul_sum]
          exact sum_congr rfl fun c _ => mul_sum _ _ _
      _ = ∑ g, ∑ c, ∑ c', ∑ I ∈ V g, ENNReal.ofReal (L.scale I.1) *
            ‖nbf L w e (fa g c (pa g c I)) (fb g c' (pb g c' I) 0) (fc g) (fd g) I‖ₑ := by
          refine sum_congr rfl fun g _ => sum_comm.trans (sum_congr rfl fun c _ => sum_comm)
      _ = ∑ ν : 𝒱 × 𝒞 × 𝒞', ∑ I ∈ V ν.1, ENNReal.ofReal (L.scale I.1) *
            ‖nbf L w e (fa ν.1 ν.2.1 (pa ν.1 ν.2.1 I)) (fb ν.1 ν.2.2 (pb ν.1 ν.2.2 I) 0) (fc ν.1) (fd ν.1) I‖ₑ :=
          (hsum fun g c c' => ∑ I ∈ V g, ENNReal.ofReal (L.scale I.1) *
            ‖nbf L w e (fa g c (pa g c I)) (fb g c' (pb g c' I) 0) (fc g) (fd g) I‖ₑ).symm
      _ ≤ _ := by
          refine le_of_eq (sum_congr rfl fun ν _ => sum_congr rfl fun I _ => ?_)
          exact congrArg (fun x => ENNReal.ofReal (L.scale I.1) * x) (ofReal_norm _).symm

end Near

end

end TrilinearHilbert.Manuscript.Near

/-!
# Proposition 7.5 (pp. 62–63): absolute terms, powered terms, and the cell minimum

"The subadditivity of `x ↦ min(η, x)` removes absolute numerical errors and the critical unpowered terms.  For the remaining
cell sum use `min(η, x) ≤ η^{1-p} x^p`.  The group sum and the prescribed coupled bands are formed before this inequality is
used.  Thus every power cost gains `η^{1-p}`, whereas Equation (19) is used exactly as an absolute estimate."

* **`Spl`** — after the cut `𝒟`, the cell sums `Z I` split into a part with an absolute bound and a part with a bound for the
  length-weighted `p`-th power cost; this holds for every further cut, with the same functions;
* `spl_mono`, `spl_add`, `spl_smul`, `spl_sum` — the rules; **`spl_min`** — the cell minimum;
* `use_sum` — the budgets at the uses of all indices;
* `Bus`, `bus_of` — a budget shared by all indices; **`tq_bus`** — the shared budget of the third strong factor of the freeze errors;
* **`three_sides`** — terms with three side factors, the third one with a shared budget; `num_err` — terms with two side sizes and a small factor.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open VonNeumann (Admissible)
open ShortBlock (cell_meas cell_vol)
open scoped ENNReal NNReal Classical

noncomputable section

/-! ### Splittings -/

/-- `(∑ x)^p ≤ ∑ x^p` for `0 < p ≤ 1`. -/
theorem sum_rpow_le {τ : Type*} (S : Finset τ) (x : τ → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ S, x i) ^ p ≤ ∑ i ∈ S, x i ^ p := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, ENNReal.zero_rpow_of_pos hp]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add le_rfl ih)

/-- **After the cut `𝒟`, the cell sums split** into an absolute part of total size at most `Ab` and a part of length-weighted
`p`-th power cost at most `Pw`.  Further cuts `T'` of the summation set are allowed. -/
def Spl (L : GridLattice) (𝒟 T : Finset GridCell) (p : ℝ) (Z : GridCell → ℂ) (Ab Pw : ℝ≥0∞) : Prop :=
  ∀ T' ⊆ T, (∀ I ∈ T', Kp L 𝒟 I) → ∃ Zc Zp : GridCell → ℂ, (∀ I ∈ T', Z I = Zc I + Zp I) ∧
    ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * ‖Zc I‖ₑ ≤ Ab ∧ ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * ‖Zp I‖ₑ ^ p ≤ Pw

variable {L : GridLattice} {𝒟 T : Finset GridCell} {p : ℝ}

/-- Further cuts keep the splitting. -/
theorem spl_mono {𝒟' : Finset GridCell} (h : 𝒟 ⊆ 𝒟') {Z : GridCell → ℂ} {Ab Pw : ℝ≥0∞} (hZ : Spl L 𝒟 T p Z Ab Pw) :
    Spl L 𝒟' T p Z Ab Pw :=
  fun T' hT' hK => hZ T' hT' fun I hI => kp_mono h (hK I hI)

theorem spl_add (hp : 0 < p) (hp1 : p ≤ 1) {Z Z' : GridCell → ℂ} {Ab Pw Ab' Pw' : ℝ≥0∞} (h : Spl L 𝒟 T p Z Ab Pw)
    (h' : Spl L 𝒟 T p Z' Ab' Pw') : Spl L 𝒟 T p (fun I => Z I + Z' I) (Ab + Ab') (Pw + Pw') := by
  intro T' hT' hK
  obtain ⟨Zc, Zp, h1, h2, h3⟩ := h T' hT' hK
  obtain ⟨Zc', Zp', h1', h2', h3'⟩ := h' T' hT' hK
  refine ⟨fun I => Zc I + Zc' I, fun I => Zp I + Zp' I, ?_, ?_, ?_⟩
  · intro I hI
    show Z I + Z' I = Zc I + Zc' I + (Zp I + Zp' I)
    rw [h1 I hI, h1' I hI]
    ring
  · refine le_trans (sum_le_sum fun I _ => mul_le_mul_right (enorm_add_le (Zc I) (Zc' I)) _) ?_
    rw [sum_congr rfl fun I _ => mul_add (ENNReal.ofReal (L.scale I.1)) ‖Zc I‖ₑ ‖Zc' I‖ₑ, sum_add_distrib]
    exact add_le_add h2 h2'
  · have h4 : ∀ I, ‖Zp I + Zp' I‖ₑ ^ p ≤ ‖Zp I‖ₑ ^ p + ‖Zp' I‖ₑ ^ p := fun I =>
      (ENNReal.rpow_le_rpow (enorm_add_le _ _) hp.le).trans (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1)
    refine le_trans (sum_le_sum fun I _ => mul_le_mul_right (h4 I) _) ?_
    rw [sum_congr rfl fun I _ => mul_add (ENNReal.ofReal (L.scale I.1)) (‖Zp I‖ₑ ^ p) (‖Zp' I‖ₑ ^ p), sum_add_distrib]
    exact add_le_add h3 h3'

theorem spl_smul (hp : 0 < p) {Z : GridCell → ℂ} {Ab Pw : ℝ≥0∞} (h : Spl L 𝒟 T p Z Ab Pw) (c : ℂ) :
    Spl L 𝒟 T p (fun I => c * Z I) (‖c‖ₑ * Ab) (‖c‖ₑ ^ p * Pw) := by
  intro T' hT' hK
  obtain ⟨Zc, Zp, h1, h2, h3⟩ := h T' hT' hK
  refine ⟨fun I => c * Zc I, fun I => c * Zp I, ?_, ?_, ?_⟩
  · intro I hI
    show c * Z I = c * Zc I + c * Zp I
    rw [h1 I hI, mul_add]
  · refine le_trans (le_of_eq ?_) (mul_le_mul_right h2 _)
    rw [mul_sum]
    refine sum_congr rfl fun I _ => ?_
    show ENNReal.ofReal (L.scale I.1) * ‖c * Zc I‖ₑ = _
    rw [enorm_mul]
    ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_right h3 _)
    rw [mul_sum]
    refine sum_congr rfl fun I _ => ?_
    show ENNReal.ofReal (L.scale I.1) * ‖c * Zp I‖ₑ ^ p = _
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    ring

theorem spl_zero (hp : 0 < p) : Spl L 𝒟 T p (fun _ => 0) 0 0 := by
  intro T' _ _
  refine ⟨fun _ => 0, fun _ => 0, fun _ _ => (add_zero _).symm, le_of_eq (sum_eq_zero fun I _ => ?_),
    le_of_eq (sum_eq_zero fun I _ => ?_)⟩
  · show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ = 0
    rw [enorm_zero, mul_zero]
  · show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ ^ p = 0
    rw [enorm_zero, ENNReal.zero_rpow_of_pos hp, mul_zero]

theorem spl_sum (hp : 0 < p) (hp1 : p ≤ 1) {τ : Type*} (S : Finset τ) {Z : τ → GridCell → ℂ} {Ab Pw : τ → ℝ≥0∞}
    (h : ∀ j ∈ S, Spl L 𝒟 T p (Z j) (Ab j) (Pw j)) :
    Spl L 𝒟 T p (fun I => ∑ j ∈ S, Z j I) (∑ j ∈ S, Ab j) (∑ j ∈ S, Pw j) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact spl_zero hp
  | insert a S ha ih =>
    have h1 := spl_add hp hp1 (h a (mem_insert_self a S)) (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert ha]
    exact h1

/-- Equal cell sums have the same splittings. -/
theorem spl_congr {Z Z' : GridCell → ℂ} {Ab Pw : ℝ≥0∞} (e : ∀ I ∈ T, Z' I = Z I) (h : Spl L 𝒟 T p Z Ab Pw) :
    Spl L 𝒟 T p Z' Ab Pw := by
  intro T' hT' hK
  obtain ⟨Zc, Zp, h1, h2, h3⟩ := h T' hT' hK
  exact ⟨Zc, Zp, fun I hI => (e I (hT' hI)).trans (h1 I hI), h2, h3⟩

theorem spl_le {Z : GridCell → ℂ} {Ab Pw Ab' Pw' : ℝ≥0∞} (h : Spl L 𝒟 T p Z Ab Pw) (hA : Ab ≤ Ab') (hP : Pw ≤ Pw') :
    Spl L 𝒟 T p Z Ab' Pw' := by
  intro T' hT' hK
  obtain ⟨Zc, Zp, h1, h2, h3⟩ := h T' hT' hK
  exact ⟨Zc, Zp, h1, h2.trans hA, h3.trans hP⟩

/-- **The cell minimum.**  The absolute part is used as it is, and the power cost gains `η^{1-p}`. -/
theorem spl_min (hp : 0 < p) (hp1 : p ≤ 1) {Z : GridCell → ℂ} {Ab Pw : ℝ≥0∞} (h : Spl L 𝒟 T p Z Ab Pw) (η : ℝ≥0∞)
    {T' : Finset GridCell} (hT' : T' ⊆ T) (hK : ∀ I ∈ T', Kp L 𝒟 I) :
    ∑ I ∈ T', ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ Ab + η ^ (1 - p) * Pw := by
  obtain ⟨Zc, Zp, h1, h2, h3⟩ := h T' hT' hK
  have h4 : ∀ I ∈ T', ENNReal.ofReal (L.scale I.1) * min η ‖Z I‖ₑ ≤ ENNReal.ofReal (L.scale I.1) * ‖Zc I‖ₑ +
      η ^ (1 - p) * (ENNReal.ofReal (L.scale I.1) * ‖Zp I‖ₑ ^ p) := by
    intro I hI
    have h5 : min η ‖Z I‖ₑ ≤ ‖Zc I‖ₑ + η ^ (1 - p) * ‖Zp I‖ₑ ^ p := by
      rw [h1 I hI]
      exact (min_le_min le_rfl (enorm_add_le _ _)).trans (min_split hp.le hp1)
    refine (mul_le_mul_right h5 _).trans (le_of_eq ?_)
    ring
  refine (sum_le_sum h4).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add h2 (mul_le_mul_right h3 _)

/-! ### Budgets -/

section Uses

variable {𝒱 : Type*} [Fintype 𝒱] {Rt : GridCell} {U : 𝒱 → Finset GridCell}

/-- The value at a use, and zero elsewhere. -/
def atU (U : 𝒱 → Finset GridCell) (X : 𝒱 → GridCell → ℝ≥0∞) (I : GridCell) (g : 𝒱) : ℝ≥0∞ := if I ∈ U g then X g I else 0

/-- **The budgets at the uses**: summation over the cells and then over the indices. -/
theorem use_sum (T : Finset GridCell) (X : 𝒱 → GridCell → ℝ≥0∞) :
    ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * ∑ g, atU U X I g ≤ ∑ g, ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * X g I := by
  have h1 : ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * ∑ g, atU U X I g =
      ∑ g, ∑ I ∈ T, if I ∈ U g then ENNReal.ofReal (L.scale I.1) * X g I else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun I _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    unfold atU
    by_cases h : I ∈ U g
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [h1]
  refine sum_le_sum fun g _ => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset fun I hI => (mem_filter.1 hI).2

/-- The union of three cuts. -/
theorem three_cuts {𝒟₁ 𝒟₂ 𝒟₃ : Finset GridCell} {x : ℝ≥0∞} (h1 : ∑ D ∈ 𝒟₁, ENNReal.ofReal (L.scale D.1) ≤ x)
    (h2 : ∑ D ∈ 𝒟₂, ENNReal.ofReal (L.scale D.1) ≤ x) (h3 : ∑ D ∈ 𝒟₃, ENNReal.ofReal (L.scale D.1) ≤ x) :
    ∑ D ∈ 𝒟₁ ∪ 𝒟₂ ∪ 𝒟₃, ENNReal.ofReal (L.scale D.1) ≤ 3 * x := by
  refine (union_len _ _ _).trans ((add_le_add ((union_len _ _ _).trans (add_le_add h1 h2)) h3).trans (le_of_eq ?_))
  ring

/-- **A shared budget**: the squared sizes `c g I` have a common bound `c' I` for all indices `g`, and `c'` has the integrated budget `C`.  An input which is
the same for all groups is counted once. -/
def Bus (L : GridLattice) (Rt : GridCell) (U : 𝒱 → Finset GridCell) (c : 𝒱 → GridCell → ℝ≥0∞) (C : ℝ≥0∞) : Prop :=
  ∃ c' : GridCell → ℝ≥0∞, (∀ g, ∀ I ∈ U g, c g I ≤ c' I) ∧
    ∑ I ∈ univ.biUnion U, ENNReal.ofReal (L.scale I.1) * c' I ≤ C * ENNReal.ofReal (L.scale Rt.1)

/-- A budget summed over the indices is a shared budget. -/
theorem bus_of {c : 𝒱 → GridCell → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∑ g, ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * c g I ≤ C * ENNReal.ofReal (L.scale Rt.1)) : Bus L Rt U c C := by
  refine ⟨fun I => ∑ g, atU U c I g, fun g I hI => ?_, (use_sum _ c).trans h⟩
  have h1 : atU U c I g = c g I := if_pos hI
  rw [← h1]
  exact single_le_sum (f := fun g => atU U c I g) (fun _ _ => zero_le) (mem_univ g)

/-- **The shared budget of the third factor.**  The freeze differences have a common bound for all indices; then a flagged use lies below a cell of at most
`K` larger scales at which this common bound is at least `c₀`. -/
theorem tq_bus {κ : Type} [Fintype κ] {Nc : 𝒱 → Finset GridCell} {d₀ : 𝒱 → ℤ} {K : ℕ} {xc : 𝒱 → ℤ → κ → ℝ → ℂ} {xd : 𝒱 → ℤ → ℝ → ℂ}
    {fc : 𝒱 → κ → ℝ → ℂ} {fd : 𝒱 → ℝ → ℂ} {c₀ : ℝ≥0∞} (hB : Blk L U Nc d₀ K xc xd fc fd c₀) {Bd : ℝ≥0∞} (h : Bus L Rt Nc (dl L xc xd fc fd) Bd) :
    Bus L Rt U (tq L Nc xc xd fc fd c₀) ((c₀ + K) * Bd) := by
  obtain ⟨d, hd, hs⟩ := h
  obtain ⟨S, hS⟩ : ∃ S : Finset GridCell, S = (univ.biUnion Nc).filter fun J => c₀ ≤ d J := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : GridCell → GridCell → Prop, Q = fun I J => cellInterval L I ⊆ cellInterval L J ∧ J.1 ≤ I.1 ∧ I.1 < J.1 + K := ⟨_, rfl⟩
  have hsub : univ.biUnion U ⊆ univ.biUnion Nc := by
    intro I hI
    obtain ⟨g, hg, h1⟩ := mem_biUnion.1 hI
    exact mem_biUnion.2 ⟨g, hg, hB.cer g h1⟩
  refine ⟨fun I => d I + if ∃ J ∈ S, Q I J then 1 else 0, fun g I hI => ?_, ?_⟩
  · -- the pointwise bound
    show dl L xc xd fc fd g I + (if Flg L Nc fc fd c₀ g I then 1 else 0) ≤ d I + (if ∃ J ∈ S, Q I J then 1 else 0)
    refine add_le_add (hd g I (hB.cer g hI)) ?_
    by_cases hF : Flg L Nc fc fd c₀ g I
    · obtain ⟨J, hJ, h1, h2⟩ := hF
      have h3 := hB.dep g I (hB.cer g hI)
      have h4 := hB.dep g J hJ
      have h5 := dep_of_sub h1
      have h6 : ∃ J ∈ S, Q I J := by
        refine ⟨J, ?_, ?_⟩
        · rw [hS]
          exact mem_filter.2 ⟨mem_biUnion.2 ⟨g, mem_univ g, hJ⟩, (lrg_dl hB hJ h2).trans (hd g J hJ)⟩
        · rw [hQ]
          exact ⟨h1, h5, by omega⟩
      rw [if_pos h6]
      split_ifs
      · exact le_rfl
      · exact zero_le
    · rw [if_neg hF]
      exact zero_le
  · -- the budget
    have up : ∀ x : ℝ≥0∞, x ≤ c₀ * x := fun x =>
      calc x = 1 * x := (one_mul x).symm
        _ ≤ c₀ * x := mul_le_mul_left hB.one _
    have h1 : ∑ I ∈ univ.biUnion U, ENNReal.ofReal (L.scale I.1) * (d I + if ∃ J ∈ S, Q I J then 1 else 0) =
        ∑ I ∈ univ.biUnion U, ENNReal.ofReal (L.scale I.1) * d I +
          ∑ I ∈ (univ.biUnion U).filter (fun I => ∃ J ∈ S, Q I J), ENNReal.ofReal (L.scale I.1) := by
      rw [sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun I _ => ?_
      by_cases h : ∃ J ∈ S, Q I J
      · rw [if_pos h, if_pos h, mul_add, mul_one]
      · rw [if_neg h, if_neg h, mul_add, mul_zero]
    have h2 : ∑ I ∈ (univ.biUnion U).filter (fun I => ∃ J ∈ S, Q I J), ENNReal.ofReal (L.scale I.1) ≤
        ∑ J ∈ S, ∑ I ∈ ((univ.biUnion U).filter (fun I => ∃ J ∈ S, Q I J)).filter (fun I => Q I J), ENNReal.ofReal (L.scale I.1) := by
      refine cover_sum (fun J I => Q I J) _ fun I hI => ?_
      obtain ⟨J, hJ, h3⟩ := (mem_filter.1 hI).2
      exact ⟨J, hJ, h3⟩
    have h3 : ∀ J ∈ S, ∑ I ∈ ((univ.biUnion U).filter (fun I => ∃ J ∈ S, Q I J)).filter (fun I => Q I J), ENNReal.ofReal (L.scale I.1) ≤
        K * ENNReal.ofReal (L.scale J.1) := by
      intro J _
      have h4 : ∀ I ∈ ((univ.biUnion U).filter (fun I => ∃ J ∈ S, Q I J)).filter (fun I => Q I J),
          cellInterval L I ⊆ cellInterval L J ∧ J.1 ≤ I.1 ∧ I.1 < J.1 + K := fun I hI => by
        have h5 := (mem_filter.1 hI).2
        rw [hQ] at h5
        exact h5
      exact depth_len (d₀ := J.1) (fun I hI => (h4 I hI).2) fun I hI => (h4 I hI).1
    have h4 : c₀ * ∑ I ∈ (univ.biUnion U).filter (fun I => ∃ J ∈ S, Q I J), ENNReal.ofReal (L.scale I.1) ≤
        K * ∑ J ∈ univ.biUnion Nc, ENNReal.ofReal (L.scale J.1) * d J :=
      calc c₀ * ∑ I ∈ (univ.biUnion U).filter (fun I => ∃ J ∈ S, Q I J), ENNReal.ofReal (L.scale I.1) ≤
            c₀ * ∑ J ∈ S, K * ENNReal.ofReal (L.scale J.1) := mul_le_mul_right (h2.trans (sum_le_sum h3)) _
        _ = ∑ J ∈ S, K * (ENNReal.ofReal (L.scale J.1) * c₀) := by
            rw [mul_sum]
            exact sum_congr rfl fun J _ => by ring
        _ ≤ ∑ J ∈ S, K * (ENNReal.ofReal (L.scale J.1) * d J) := by
            refine sum_le_sum fun J hJ => mul_le_mul_right (mul_le_mul_right ?_ _) _
            rw [hS] at hJ
            exact (mem_filter.1 hJ).2
        _ ≤ ∑ J ∈ univ.biUnion Nc, K * (ENNReal.ofReal (L.scale J.1) * d J) := by
            refine sum_le_sum_of_subset ?_
            rw [hS]
            exact filter_subset _ _
        _ = K * ∑ J ∈ univ.biUnion Nc, ENNReal.ofReal (L.scale J.1) * d J := (mul_sum _ _ _).symm
    calc ∑ I ∈ univ.biUnion U, ENNReal.ofReal (L.scale I.1) * (d I + if ∃ J ∈ S, Q I J then 1 else 0) ≤
          c₀ * ∑ J ∈ univ.biUnion Nc, ENNReal.ofReal (L.scale J.1) * d J + K * ∑ J ∈ univ.biUnion Nc, ENNReal.ofReal (L.scale J.1) * d J := by
          rw [h1]
          exact add_le_add ((sum_le_sum_of_subset hsub).trans (up _)) ((up _).trans h4)
      _ = (c₀ + K) * ∑ J ∈ univ.biUnion Nc, ENNReal.ofReal (L.scale J.1) * d J := (add_mul _ _ _).symm
      _ ≤ (c₀ + K) * (Bd * ENNReal.ofReal (L.scale Rt.1)) := mul_le_mul_right hs _
      _ = (c₀ + K) * Bd * ENNReal.ofReal (L.scale Rt.1) := (mul_assoc _ _ _).symm

/-- **Terms with three side factors.**  `a`, `b`, `c` are the squared sizes of three side factors at the uses; the first two have integrated
square budgets, the third one has a shared budget; the fourth factor has a retained bound, which is part of `D`.  After first-crossing cuts of total length at most
`3 |R| / t`, the length-weighted `p`-th power cost of the group sums is at most `D^p (t³ A B C)^{p/2} |R|`. -/
theorem three_sides (hR : ∀ g, ∀ I ∈ U g, cellInterval L I ⊆ cellInterval L Rt) (hp : 2 / 3 ≤ p) (z : 𝒱 → GridCell → ℂ)
    (a b c : 𝒱 → GridCell → ℝ≥0∞) {D A B C t : ℝ≥0∞}
    (hz : ∀ g, ∀ I ∈ U g, ‖z g I‖ₑ ≤ D * (a g I ^ (1 / 2 : ℝ) * b g I ^ (1 / 2 : ℝ) * c g I ^ (1 / 2 : ℝ)))
    (ha : ∑ g, ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * a g I ≤ A * ENNReal.ofReal (L.scale Rt.1))
    (hb : ∑ g, ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * b g I ≤ B * ENNReal.ofReal (L.scale Rt.1))
    (hc : Bus L Rt U c C)
    (hA : A ≠ 0 ∧ A ≠ ⊤) (hB : B ≠ 0 ∧ B ≠ ⊤) (hC : C ≠ 0 ∧ C ≠ ⊤) (ht : t ≠ 0 ∧ t ≠ ⊤) :
    ∃ 𝒟 : Finset GridCell, 𝒟 ⊆ univ.biUnion U ∧
      ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ 3 * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
        Spl L 𝒟 (univ.biUnion U) p (fun I => ∑ g, if I ∈ U g then z g I else 0) 0
          (D ^ p * (t * A * (t * B * (t * C))) ^ (p / 2) * ENNReal.ofReal (L.scale Rt.1)) := by
  have hp0 : 0 < p := by linarith
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have cut : ∀ (X : 𝒱 → GridCell → ℝ≥0∞) {E : ℝ≥0∞}, E ≠ 0 ∧ E ≠ ⊤ →
      ∑ g, ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * X g I ≤ E * ENNReal.ofReal (L.scale Rt.1) →
        ∃ 𝒟 : Finset GridCell, 𝒟 ⊆ univ.biUnion U ∧
          ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ ENNReal.ofReal (L.scale Rt.1) / t ∧
            ∀ T' ⊆ univ.biUnion U, (∀ I ∈ T', Kp L 𝒟 I) → ∀ x, psum L T' (fun I => ∑ g, atU U X I g) x ≤ t * E :=
    fun X E hE h => path_cut (univ.biUnion U) (fun I => ∑ g, atU U X I g) hE.1 hE.2 ht.1 ht.2 ((use_sum _ X).trans h)
  obtain ⟨𝒟₁, u1, v1, w1⟩ := cut a hA ha
  obtain ⟨𝒟₂, u2, v2, w2⟩ := cut b hB hb
  obtain ⟨c', hc1, hc2⟩ := hc
  obtain ⟨𝒟₃, u3, v3, w3⟩ := path_cut (univ.biUnion U) c' hC.1 hC.2 ht.1 ht.2 hc2
  refine ⟨𝒟₁ ∪ 𝒟₂ ∪ 𝒟₃, union_subset (union_subset u1 u2) u3, three_cuts v1 v2 v3, ?_⟩
  intro T' hT' hK
  have k1 : ∀ I ∈ T', Kp L 𝒟₁ I := fun I hI =>
    kp_mono (subset_union_left.trans subset_union_left) (hK I hI)
  have k2 : ∀ I ∈ T', Kp L 𝒟₂ I := fun I hI =>
    kp_mono (subset_union_right.trans subset_union_left) (hK I hI)
  have k3 : ∀ I ∈ T', Kp L 𝒟₃ I := fun I hI => kp_mono subset_union_right (hK I hI)
  refine ⟨fun _ => 0, fun I => ∑ g, if I ∈ U g then z g I else 0, fun I _ => (zero_add _).symm, ?_, ?_⟩
  · refine le_of_eq (sum_eq_zero fun I _ => ?_)
    show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ = 0
    rw [enorm_zero, mul_zero]
  · refine three_power (Rt := Rt) (fun I hI => ?_) (fun I g => if I ∈ U g then z g I else 0) (atU U a) (atU U b) c' hp
      (fun I _ g => ?_) (w1 T' hT' k1) (w2 T' hT' k2) (w3 T' hT' k3)
    · obtain ⟨g, _, hg⟩ := mem_biUnion.1 (hT' hI)
      exact hR g I hg
    · show ‖if I ∈ U g then z g I else 0‖ₑ ≤ D * ((if I ∈ U g then a g I else 0) ^ (1 / 2 : ℝ) *
        (if I ∈ U g then b g I else 0) ^ (1 / 2 : ℝ) * c' I ^ (1 / 2 : ℝ))
      by_cases h : I ∈ U g
      · rw [if_pos h, if_pos h, if_pos h]
        exact (hz g I h).trans (mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow (hc1 g I h) half.le) _) _)
      · rw [if_neg h, enorm_zero]
        exact zero_le

/-- **Two side sizes with a small factor**: numerical errors, and main terms with a small pair of complements. -/
theorem num_err (hp : 0 < p) (z : 𝒱 → GridCell → ℂ) (a b : 𝒱 → GridCell → ℝ≥0∞) {D A B : ℝ≥0∞}
    (hz : ∀ g, ∀ I ∈ U g, ‖z g I‖ₑ ≤ D * (a g I ^ (1 / 2 : ℝ) * b g I ^ (1 / 2 : ℝ)))
    (ha : ∑ g, ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * a g I ≤ A * ENNReal.ofReal (L.scale Rt.1))
    (hb : ∑ g, ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * b g I ≤ B * ENNReal.ofReal (L.scale Rt.1)) :
    Spl L ∅ (univ.biUnion U) p (fun I => ∑ g, if I ∈ U g then z g I else 0)
      (D * ((A * B) ^ (1 / 2 : ℝ) * ENNReal.ofReal (L.scale Rt.1))) 0 := by
  intro T' _ _
  refine ⟨fun I => ∑ g, if I ∈ U g then z g I else 0, fun _ => 0, fun I _ => (add_zero _).symm, ?_, ?_⟩
  · refine two_abs (fun I g => if I ∈ U g then z g I else 0) (atU U a) (atU U b) (fun I _ g => ?_)
      ((use_sum T' a).trans ha) ((use_sum T' b).trans hb)
    show ‖if I ∈ U g then z g I else 0‖ₑ ≤ D * ((if I ∈ U g then a g I else 0) ^ (1 / 2 : ℝ) *
      (if I ∈ U g then b g I else 0) ^ (1 / 2 : ℝ))
    by_cases h : I ∈ U g
    · rw [if_pos h, if_pos h, if_pos h]
      exact hz g I h
    · rw [if_neg h, enorm_zero]
      exact zero_le
  · refine le_of_eq (sum_eq_zero fun I _ => ?_)
    show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ ^ p = 0
    rw [enorm_zero, ENNReal.zero_rpow_of_pos hp, mul_zero]

end Uses

end

end TrilinearHilbert.Manuscript.Near

/-!
# Proposition 7.5 (Side estimate), pp. 62–63

* `Tri`, `Duo` — terms with three side factors, respectively with two side sizes and a small factor, with their square budgets;
  `tri_form` — a form with three side inputs and a retained fourth input; `duo_form` — a form with a small pair of complements;
* **`main_term`** — a transferred main term `H_I(D_a S_a, S_b, B_c, B_d)`: restoring the full complementary pair costs terms with a
  third basic side;
* `structure NDat`, `NDat.Ok` — the near-band terms of one transfer step and one offset, with the conclusions of Lemmas 7.3
  and 7.4; **`near_band`** — their splitting: the bound (19) and a powered error;
* `gain` — the coefficient `1/P` gives `P^{-1/2}`;
* **`prop_7_5`** — Proposition 7.5: all terms together, with common first-crossing cuts of small total relative length; the
  bound for the sum of the cell minima.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open VonNeumann (Admissible)
open ShortBlock (cell_meas cell_vol half_sq)
open scoped ENNReal NNReal Classical

noncomputable section

variable {𝒱 : Type*} [Fintype 𝒱] {L : GridLattice} {Rt : GridCell} {U : 𝒱 → Finset GridCell} {p : ℝ}

/-! ### Terms with side factors -/

/-- The integrated square budget `B` of the squared sizes `a` at the uses. -/
def Bud (L : GridLattice) (Rt : GridCell) (U : 𝒱 → Finset GridCell) (a : 𝒱 → GridCell → ℝ≥0∞) (B : ℝ≥0∞) : Prop :=
  ∑ g, ∑ I ∈ U g, ENNReal.ofReal (L.scale I.1) * a g I ≤ B * ENNReal.ofReal (L.scale Rt.1)

/-- **Terms with three side factors**; the bounded fourth factor is part of `D`.  The third size may be shared by all groups: its budget is not summed over
the groups. -/
def Tri (L : GridLattice) (Rt : GridCell) (U : 𝒱 → Finset GridCell) (z : 𝒱 → GridCell → ℂ) (D A B C : ℝ≥0∞) : Prop :=
  ∃ a b c : 𝒱 → GridCell → ℝ≥0∞,
    (∀ g, ∀ I ∈ U g, ‖z g I‖ₑ ≤ D * (a g I ^ (1 / 2 : ℝ) * b g I ^ (1 / 2 : ℝ) * c g I ^ (1 / 2 : ℝ))) ∧
      Bud L Rt U a A ∧ Bud L Rt U b B ∧ Bus L Rt U c C

/-- **Terms with two side sizes and a small factor `D`.** -/
def Duo (L : GridLattice) (Rt : GridCell) (U : 𝒱 → Finset GridCell) (z : 𝒱 → GridCell → ℂ) (D A B : ℝ≥0∞) : Prop :=
  ∃ a b : 𝒱 → GridCell → ℝ≥0∞, (∀ g, ∀ I ∈ U g, ‖z g I‖ₑ ≤ D * (a g I ^ (1 / 2 : ℝ) * b g I ^ (1 / 2 : ℝ))) ∧
    Bud L Rt U a A ∧ Bud L Rt U b B

/-- The group sum at a cell. -/
def gsm (U : 𝒱 → Finset GridCell) (z : 𝒱 → GridCell → ℂ) (I : GridCell) : ℂ := ∑ g, if I ∈ U g then z g I else 0

theorem gsm_add (z z' : 𝒱 → GridCell → ℂ) (I : GridCell) :
    gsm U (fun g I => z g I + z' g I) I = gsm U z I + gsm U z' I := by
  unfold gsm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : I ∈ U g
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

theorem gsm_congr {z z' : 𝒱 → GridCell → ℂ} (h : ∀ g, ∀ I ∈ U g, z g I = z' g I) (I : GridCell) : gsm U z I = gsm U z' I := by
  unfold gsm
  refine sum_congr rfl fun g _ => ?_
  by_cases hI : I ∈ U g
  · rw [if_pos hI, if_pos hI, h g I hI]
  · rw [if_neg hI, if_neg hI]

/-- The powered cost of terms with three side factors. -/
def cost3 (p : ℝ) (t D A B C : ℝ≥0∞) : ℝ≥0∞ := D ^ p * (t * A * (t * B * (t * C))) ^ (p / 2)

theorem tri_spl (hR : ∀ g, ∀ I ∈ U g, cellInterval L I ⊆ cellInterval L Rt) (hp : 2 / 3 ≤ p) {z : 𝒱 → GridCell → ℂ}
    {D A B C t : ℝ≥0∞} (h : Tri L Rt U z D A B C) (hA : A ≠ 0 ∧ A ≠ ⊤) (hB : B ≠ 0 ∧ B ≠ ⊤) (hC : C ≠ 0 ∧ C ≠ ⊤)
    (ht : t ≠ 0 ∧ t ≠ ⊤) :
    ∃ 𝒟 : Finset GridCell, 𝒟 ⊆ univ.biUnion U ∧
      ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ 3 * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
        Spl L 𝒟 (univ.biUnion U) p (gsm U z) 0 (cost3 p t D A B C * ENNReal.ofReal (L.scale Rt.1)) := by
  obtain ⟨a, b, c, hz, ha, hb, hc⟩ := h
  exact three_sides hR hp z a b c hz ha hb hc hA hB hC ht

theorem duo_spl (hp : 0 < p) {z : 𝒱 → GridCell → ℂ} {D A B : ℝ≥0∞} (h : Duo L Rt U z D A B) :
    Spl L ∅ (univ.biUnion U) p (gsm U z) (D * ((A * B) ^ (1 / 2 : ℝ) * ENNReal.ofReal (L.scale Rt.1))) 0 := by
  obtain ⟨a, b, hz, ha, hb⟩ := h
  exact num_err hp z a b hz ha hb

variable {c0 C0 : ℝ} {w : GridCell → ℝ → ℝ → ℂ}

/-- **A form with three side inputs and a retained fourth input.** -/
theorem tri_form (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hw : ∀ g, ∀ I ∈ U g, AdmissibleKernel L I c0 C0 (w I)) (e : Equiv.Perm (Fin 4))
    {u v x y : 𝒱 → GridCell → ℝ → ℂ} (hu : ∀ g I, Ok2 (u g I)) (hv : ∀ g I, Ok2 (v g I)) (hx : ∀ g I, Ok2 (x g I))
    (hy : ∀ g I, Ok2 (y g I)) {m A B C : ℝ≥0∞} (hm : ∀ g, ∀ I ∈ U g, s1 L (y g I) I ≤ m)
    (ha : Bud L Rt U (fun g I => s1 L (u g I) I) A) (hb : Bud L Rt U (fun g I => s1 L (v g I) I) B)
    (hc : Bus L Rt U (fun g I => s1 L (x g I) I) C) :
    Tri L Rt U (fun g I => fm (L.scale I.1) (w I) e (u g I) (v g I) (x g I) (y g I))
      (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) A B C := by
  refine ⟨fun g I => s1 L (u g I) I, fun g I => s1 L (v g I) I, fun g I => s1 L (x g I) I, fun g I hI => ?_, ha, hb, hc⟩
  refine (fm_le (admissible_of_gridCell hc0 hC0 (hw g I hI)) e (hu g I) (hv g I) (hx g I) (hy g I)).trans ?_
  beta_reduce
  have h1 : s1 L (y g I) I ^ (1 / 2 : ℝ) ≤ m ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow (hm g I hI) (by norm_num)
  calc ENNReal.ofReal (kernelBound C0) * (s1 L (u g I) I ^ (1 / 2 : ℝ) * s1 L (v g I) I ^ (1 / 2 : ℝ) *
        (s1 L (x g I) I ^ (1 / 2 : ℝ) * s1 L (y g I) I ^ (1 / 2 : ℝ))) ≤
      ENNReal.ofReal (kernelBound C0) * (s1 L (u g I) I ^ (1 / 2 : ℝ) * s1 L (v g I) I ^ (1 / 2 : ℝ) *
        (s1 L (x g I) I ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ))) :=
        mul_le_mul_right (mul_le_mul_right (mul_le_mul_right h1 _) _) _
    _ = _ := by ring

/-! ### The transferred main terms -/

/-- **A transferred main term.**  `u`, `v` are the two side inputs, `Bc = Yc - Uc` and `Bd = Yd - Ud` the basic inputs, `Yc`, `Yd`
the full complements, whose pair norm is at most `η`, and `Uc`, `Ud` the basic sides.  The term is the sum of a term with the
small factor `η` and of two terms with a third side factor and a retained fourth input. -/
theorem main_term (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hw : ∀ g, ∀ I ∈ U g, AdmissibleKernel L I c0 C0 (w I)) (e : Equiv.Perm (Fin 4))
    {u v Bc Bd Yc Yd Uc Ud : 𝒱 → GridCell → ℝ → ℂ} (hu : ∀ g I, Ok2 (u g I)) (hv : ∀ g I, Ok2 (v g I))
    (hYc : ∀ g I, Ok2 (Yc g I)) (hYd : ∀ g I, Ok2 (Yd g I)) (hUc : ∀ g I, Ok2 (Uc g I)) (hUd : ∀ g I, Ok2 (Ud g I))
    (eBc : ∀ g I y, Bc g I y = Yc g I y - Uc g I y) (eBd : ∀ g I y, Bd g I y = Yd g I y - Ud g I y) {η m A B C C' : ℝ≥0∞}
    (hpair : ∀ g, ∀ I ∈ U g, ∀ f h : ℝ → ℂ, Ok2 f → Ok2 h →
      ‖fm (L.scale I.1) (w I) e f h (Yc g I) (Yd g I)‖ₑ ≤ η * (s1 L f I ^ (1 / 2 : ℝ) * s1 L h I ^ (1 / 2 : ℝ)))
    (mBc : ∀ g, ∀ I ∈ U g, s1 L (Bc g I) I ≤ m) (mYd : ∀ g, ∀ I ∈ U g, s1 L (Yd g I) I ≤ m)
    (ha : Bud L Rt U (fun g I => s1 L (u g I) I) A) (hb : Bud L Rt U (fun g I => s1 L (v g I) I) B)
    (hc : Bus L Rt U (fun g I => s1 L (Uc g I) I) C) (hd : Bus L Rt U (fun g I => s1 L (Ud g I) I) C') :
    ∃ z₀ z₁ z₂ : 𝒱 → GridCell → ℂ,
      (∀ g, ∀ I ∈ U g, fm (L.scale I.1) (w I) e (u g I) (v g I) (Bc g I) (Bd g I) = z₀ g I + (z₁ g I + z₂ g I)) ∧
        Duo L Rt U z₀ η A B ∧ Tri L Rt U z₁ (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) A B C ∧
          Tri L Rt U z₂ (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) A B C' := by
  have fBc : ∀ g I, Bc g I = fun y => Yc g I y - Uc g I y := fun g I => funext (eBc g I)
  have fBd : ∀ g I, Bd g I = fun y => Yd g I y - Ud g I y := fun g I => funext (eBd g I)
  have hBc : ∀ g I, Ok2 (Bc g I) := fun g I => by
    rw [fBc]
    exact ok2_sub (hYc g I) (hUc g I)
  have neg : ∀ {z : 𝒱 → GridCell → ℂ} {D A B C : ℝ≥0∞}, Tri L Rt U z D A B C → Tri L Rt U (fun g I => -z g I) D A B C := by
    intro z D A B C h
    obtain ⟨a, b, c, h1, h2⟩ := h
    refine ⟨a, b, c, fun g I hI => ?_, h2⟩
    show ‖-z g I‖ₑ ≤ _
    rw [enorm_neg]
    exact h1 g I hI
  refine ⟨fun g I => fm (L.scale I.1) (w I) e (u g I) (v g I) (Yc g I) (Yd g I),
    fun g I => -fm (L.scale I.1) (w I) e (u g I) (v g I) (Uc g I) (Yd g I),
    fun g I => -fm (L.scale I.1) (w I) e (u g I) (v g I) (Bc g I) (Ud g I), ?_, ?_, ?_, ?_⟩
  · intro g I hI
    have hw' := admissible_of_gridCell hc0 hC0 (hw g I hI)
    have h1 : fm (L.scale I.1) (w I) e (u g I) (v g I) (Bc g I) (Yd g I) =
        fm (L.scale I.1) (w I) e (u g I) (v g I) (Yc g I) (Yd g I) -
          fm (L.scale I.1) (w I) e (u g I) (v g I) (Uc g I) (Yd g I) := by
      rw [fBc]
      exact fm_sub2 hw' e (hu g I) (hv g I) (hYc g I) (hUc g I) (hYd g I)
    have h2 : fm (L.scale I.1) (w I) e (u g I) (v g I) (Bc g I) (Bd g I) =
        fm (L.scale I.1) (w I) e (u g I) (v g I) (Bc g I) (Yd g I) -
          fm (L.scale I.1) (w I) e (u g I) (v g I) (Bc g I) (Ud g I) := by
      rw [fBd]
      exact fm_sub3 hw' e (hu g I) (hv g I) (hBc g I) (hYd g I) (hUd g I)
    show fm (L.scale I.1) (w I) e (u g I) (v g I) (Bc g I) (Bd g I) =
      fm (L.scale I.1) (w I) e (u g I) (v g I) (Yc g I) (Yd g I) +
        (-fm (L.scale I.1) (w I) e (u g I) (v g I) (Uc g I) (Yd g I) +
          -fm (L.scale I.1) (w I) e (u g I) (v g I) (Bc g I) (Ud g I))
    rw [h2, h1]
    ring
  · exact ⟨fun g I => s1 L (u g I) I, fun g I => s1 L (v g I) I,
      fun g I hI => hpair g I hI (u g I) (v g I) (hu g I) (hv g I), ha, hb⟩
  · exact neg (tri_form hc0 hC0 hw e hu hv hUc hYd mYd ha hb hc)
  · -- here the retained input is in the third role and the side in the fourth
    refine neg ?_
    refine ⟨fun g I => s1 L (u g I) I, fun g I => s1 L (v g I) I, fun g I => s1 L (Ud g I) I, fun g I hI => ?_, ha, hb, hd⟩
    refine (fm_le (admissible_of_gridCell hc0 hC0 (hw g I hI)) e (hu g I) (hv g I) (hBc g I) (hUd g I)).trans ?_
    beta_reduce
    have h1 : s1 L (Bc g I) I ^ (1 / 2 : ℝ) ≤ m ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow (mBc g I hI) (by norm_num)
    calc ENNReal.ofReal (kernelBound C0) * (s1 L (u g I) I ^ (1 / 2 : ℝ) * s1 L (v g I) I ^ (1 / 2 : ℝ) *
          (s1 L (Bc g I) I ^ (1 / 2 : ℝ) * s1 L (Ud g I) I ^ (1 / 2 : ℝ))) ≤
        ENNReal.ofReal (kernelBound C0) * (s1 L (u g I) I ^ (1 / 2 : ℝ) * s1 L (v g I) I ^ (1 / 2 : ℝ) *
          (m ^ (1 / 2 : ℝ) * s1 L (Ud g I) I ^ (1 / 2 : ℝ))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_left h1 _) _) _
      _ = _ := by ring

/-! ### The near-band terms of one offset -/

/-- **The near-band terms of one transfer step and one offset `q - p`.**  `xa` is the banded side input `A^p_a D_a S_a`, `xb` the
untouched side input, `xc` the outgoing complementary band stack paired with `xa` at the fixed offset, `xd` the other
complementary input; `fc`, `fd` are the complements frozen at the block; `fa`, `fb` are the fixed stacks of the sides. -/
structure NDat (𝒱 𝒞 𝒞' : Type*) (ι ι' κ : Type) where
  Nc : 𝒱 → Finset GridCell
  d₀ : 𝒱 → ℤ
  xc : 𝒱 → ℤ → κ → ℝ → ℂ
  xd : 𝒱 → ℤ → ℝ → ℂ
  fc : 𝒱 → κ → ℝ → ℂ
  fd : 𝒱 → ℝ → ℂ
  xa : 𝒱 → GridCell → κ → ℝ → ℂ
  xb : 𝒱 → GridCell → Fin 1 → ℝ → ℂ
  fa : 𝒱 → 𝒞 → ι → κ → ℝ → ℂ
  fb : 𝒱 → 𝒞' → ι' → Fin 1 → ℝ → ℂ
  pa : 𝒱 → 𝒞 → GridCell → ι
  pb : 𝒱 → 𝒞' → GridCell → ι'
  ea : 𝒱 → 𝒞 → GridCell → ℂ
  eb : 𝒱 → 𝒞' → GridCell → ℂ
  e : Equiv.Perm (Fin 4)

section NearBand

variable {𝒞 𝒞' : Type*} [Fintype 𝒞] [Fintype 𝒞'] {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

/-- **The hypotheses on the near-band terms**: the blocks with the current and frozen complements, the budget of the freeze
differences (Lemma 7.3), shared by the groups, the fixed stacks with the energies `P E` and `E` (Lemma 7.4, equation (18)), and the square budgets of
the two current side inputs. -/
structure NDat.Ok (X : NDat 𝒱 𝒞 𝒞' ι ι' κ) (L : GridLattice) (Rt : GridCell) (U : 𝒱 → Finset GridCell) (K : ℕ)
    (c₀ Ba Bb Bd : ℝ≥0∞) (P E M : ℝ≥0) : Prop where
  blk : Blk L U X.Nc X.d₀ K X.xc X.xd X.fc X.fd c₀
  ra : Rp L U X.xa X.fa X.pa X.ea
  rb : Rp L U X.xb X.fb X.pb X.eb
  ena : (Fintype.card 𝒞' : ℝ≥0∞) * ∑ g, ∑ c, ∫⁻ y, ENNReal.ofReal (na (X.fa g c) y) ≤
    ((P * E : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (L.scale Rt.1)
  enb : (Fintype.card 𝒞 : ℝ≥0∞) * ∑ g, ∑ c, ∫⁻ y, ENNReal.ofReal (na (X.fb g c) y) ≤ (E : ℝ≥0∞) * ENNReal.ofReal (L.scale Rt.1)
  sup : (Fintype.card 𝒞 : ℝ≥0∞) * (Fintype.card 𝒞' * ∑ g, volume (⋃ I ∈ U g, cellInterval L I)) ≤
    M * ENNReal.ofReal (L.scale Rt.1)
  ba : Bud L Rt U (fun g I => sS L (X.xa g I) I) Ba
  bb : Bud L Rt U (fun g I => s1 L (X.xb g I 0) I) Bb
  bd : Bus L Rt X.Nc (dl L X.xc X.xd X.fc X.fd) Bd

/-- The coupled near-band term of the index `g` at the cell `I`, with the current complements. -/
def NDat.nb (X : NDat 𝒱 𝒞 𝒞' ι ι' κ) (L : GridLattice) (w : GridCell → ℝ → ℝ → ℂ) (g : 𝒱) (I : GridCell) : ℂ :=
  nbf L w X.e (X.xa g I) (X.xb g I 0) (X.xc g I.1) (X.xd g I.1) I

variable {K N : ℕ} {q : ℝ} {Cq c₀ Ba Bb Bd : ℝ≥0∞} {P E M t : ℝ≥0}

/-- The joint cap of the banded stack is `P` times the joint cap of the untouched one. -/
theorem ucap_mul (t M P E : ℝ≥0) : Ucap t M (P * E) = P * Ucap t M E := by
  unfold Ucap
  ring

/-- **The near-band terms of one offset split** into the absolute bound (19), before the coefficient `1/P`, and a powered error. -/
theorem near_band (h72 : L72 q c0 C0 4 Cq) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hp : 2 / 3 ≤ p) (hp1 : p ≤ 1)
    {X : NDat 𝒱 𝒞 𝒞' ι ι' κ} (hX : X.Ok L Rt U K c₀ Ba Bb Bd P E M) (hct : c₀ ≠ ⊤) (hN : ∀ g, CellDepthRange (U g) N)
    (hw : ∀ g, ∀ I ∈ U g, AdmissibleKernel L I c0 C0 (w I)) (hR : ∀ g, ∀ I ∈ U g, cellInterval L I ⊆ cellInterval L Rt)
    (hP : P ≠ 0) (hE : E ≠ 0) (hM : 1 ≤ M) (ht : 1 ≤ t) (hBa : Ba ≠ 0 ∧ Ba ≠ ⊤) (hBb : Bb ≠ 0 ∧ Bb ≠ ⊤)
    (hBd : Bd ≠ 0 ∧ Bd ≠ ⊤) :
    ∃ 𝒟 : Finset GridCell, (∀ D ∈ 𝒟, cellInterval L D ⊆ cellInterval L Rt) ∧
      ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ 7 * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
        Spl L 𝒟 (univ.biUnion U) p (gsm U (X.nb L w))
          (Knb q c0 C0 K N Cq (4 * c₀) * (2 * (((P * Ucap t M E : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            (Ucap t M E : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (L.scale Rt.1))))
          (cost3 p t (ENNReal.ofReal (kernelBound C0) * (4 * c₀)) Ba Bb ((c₀ + K) * Bd) *
            ENNReal.ofReal (L.scale Rt.1)) := by
  have hp0 : 0 < p := by linarith
  have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le ht).ne'
  have hc1 : c₀ ≠ 0 := (zero_lt_one.trans_le hX.blk.one).ne'
  obtain ⟨𝒟₁, a1, a2, a3⟩ := near_abs h72 hc0 hC0 hX.blk hct hX.ra hX.rb hN hw hR X.e (mul_ne_zero hP hE) hE hM ht hX.ena
    hX.enb hX.sup
  -- the freeze error
  obtain ⟨z, hz⟩ : ∃ z : 𝒱 → GridCell → ℂ, z = fun g I => X.nb L w g I -
    frz L X.Nc X.fc X.fd c₀ w X.e (X.xa g I) (X.xb g I 0) g I := ⟨_, rfl⟩
  have htri : Tri L Rt U z (ENNReal.ofReal (kernelBound C0) * (4 * c₀)) Ba Bb ((c₀ + K) * Bd) := by
    refine ⟨fun g I => sS L (X.xa g I) I, fun g I => s1 L (X.xb g I 0) I, tq L X.Nc X.xc X.xd X.fc X.fd c₀, ?_, hX.ba, hX.bb, tq_bus hX.blk hX.bd⟩
    intro g I hI
    rw [hz]
    exact freeze_err hX.blk hI (admissible_of_gridCell hc0 hC0 (hw g I hI)) X.e (hX.ra.okx g I) (hX.rb.okx g I 0)
  have hCt : (c₀ + (K : ℝ≥0∞)) * Bd ≠ 0 ∧ (c₀ + (K : ℝ≥0∞)) * Bd ≠ ⊤ := by
    refine ⟨mul_ne_zero ?_ hBd.1, ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hct, ENNReal.natCast_ne_top K⟩) hBd.2⟩
    exact fun h => hc1 (add_eq_zero.1 h).1
  obtain ⟨𝒟₂, b1, b2, b3⟩ := tri_spl hR hp htri hBa hBb hCt ⟨ht0, ENNReal.coe_ne_top⟩
  refine ⟨𝒟₁ ∪ 𝒟₂, ?_, ?_, ?_⟩
  · intro D hD
    rcases mem_union.1 hD with h | h
    · exact a1 D h
    · obtain ⟨g, _, hg⟩ := mem_biUnion.1 (b1 h)
      exact hR g D hg
  · refine (union_len _ _ _).trans ((add_le_add a2 b2).trans (le_of_eq ?_))
    ring
  · -- the frozen terms
    have h1 : Spl L (𝒟₁ ∪ 𝒟₂) (univ.biUnion U) p
        (gsm U fun g I => frz L X.Nc X.fc X.fd c₀ w X.e (X.xa g I) (X.xb g I 0) g I)
        (Knb q c0 C0 K N Cq (4 * c₀) * (2 * (((P * Ucap t M E : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          (Ucap t M E : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (L.scale Rt.1)))) 0 := by
      intro T' _ hK
      refine ⟨gsm U fun g I => frz L X.Nc X.fc X.fd c₀ w X.e (X.xa g I) (X.xb g I 0) g I, fun _ => 0,
        fun I _ => (add_zero _).symm, ?_, ?_⟩
      · rw [← ucap_mul]
        exact a3 T' fun I hI => kp_mono subset_union_left (hK I hI)
      · refine le_of_eq (sum_eq_zero fun I _ => ?_)
        show ENNReal.ofReal (L.scale I.1) * ‖(0 : ℂ)‖ₑ ^ p = 0
        rw [enorm_zero, ENNReal.zero_rpow_of_pos hp0, mul_zero]
    have h2 := spl_add hp0 hp1 h1 (spl_mono subset_union_right b3)
    rw [add_zero, zero_add] at h2
    refine spl_congr (fun I _ => ?_) h2
    show gsm U (X.nb L w) I = gsm U (fun g I => frz L X.Nc X.fc X.fd c₀ w X.e (X.xa g I) (X.xb g I 0) g I) I + gsm U z I
    rw [← gsm_add]
    refine gsm_congr (fun g I _ => ?_) I
    rw [hz]
    show X.nb L w g I = frz L X.Nc X.fc X.fd c₀ w X.e (X.xa g I) (X.xb g I 0) g I +
      (X.nb L w g I - frz L X.Nc X.fc X.fd c₀ w X.e (X.xa g I) (X.xb g I 0) g I)
    ring

/-- **The gain `P^{-1/2}`** of the coefficient `O(1/P)`. -/
theorem gain (hP : P ≠ 0) (G x : ℝ≥0∞) :
    2 / (P : ℝ≥0∞) * (x * (2 * (((P : ℝ≥0∞) * G) ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ)))) =
      4 * x * G * (P : ℝ≥0∞) ^ (-(1 / 2) : ℝ) := by
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hP0 : (P : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hP
  have hGG : G ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ) = G := by rw [← sq, half_sq]
  have hPP : (P : ℝ≥0∞)⁻¹ * (P : ℝ≥0∞) ^ (1 / 2 : ℝ) = (P : ℝ≥0∞) ^ (-(1 / 2) : ℝ) := by
    rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hP0 ENNReal.coe_ne_top]
    congr 1
    norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ half, div_eq_mul_inv, ← hPP]
  calc 2 * (P : ℝ≥0∞)⁻¹ * (x * (2 * ((P : ℝ≥0∞) ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ)))) =
        4 * x * (G ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ)) * ((P : ℝ≥0∞)⁻¹ * (P : ℝ≥0∞) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [hGG]

/-! ### Proposition 7.5 -/

/-- **The absolute bound (19)** of one offset with the coefficient `2/P`: `4 K_nb G_0 P^{-1/2} |R|`, where `K_nb` contains
`(1 + C_N(q)) C_q (1 + log(K+2)) (K+2)^{11(q-2)}` and the bound of the frozen complements, and `G_0 = t (2 + log₂(2 + tM)) E`. -/
def nb19 (q c0 C0 : ℝ) (K N : ℕ) (Cq c₀ : ℝ≥0∞) (P E M t : ℝ≥0) : ℝ≥0∞ :=
  4 * Knb q c0 C0 K N Cq (4 * c₀) * (Ucap t M E : ℝ≥0∞) * (P : ℝ≥0∞) ^ (-(1 / 2) : ℝ)

theorem biU_len {τ : Type*} [Fintype τ] (𝒟 : τ → Finset GridCell) {x : ℝ≥0∞}
    (h : ∀ j, ∑ D ∈ 𝒟 j, ENNReal.ofReal (L.scale D.1) ≤ x) :
    ∑ D ∈ univ.biUnion 𝒟, ENNReal.ofReal (L.scale D.1) ≤ Fintype.card τ * x := by
  refine (sum_biUnion_le_sum univ 𝒟 fun D => ENNReal.ofReal (L.scale D.1)).trans ?_
  refine (sum_le_card_nsmul univ _ x fun j _ => h j).trans (le_of_eq ?_)
  rw [card_univ, nsmul_eq_mul]

/-- **Proposition 7.5 (Side estimate).**  The cell sums consist of
* near-band terms, `j` being the transfer step with a near offset, with coefficients `(p-q)/P` of size at most `2/P`;
* terms `z₃` with at least three side factors, among them the restoration errors of the main terms (`main_term`);
* terms `z₂` with two side sizes and a small factor: the transferred main terms, with the factor `η`, and the numerical errors.
After common first-crossing cuts of total length at most `(7 J + 3 R) |R| / t`, where `J` and `R` are the numbers of terms, the sums
split into an absolute part, bounded by (19) and by the small factors, and a part whose length-weighted `p`-th power cost is
polynomial in the budgets.  Every further cut of the summation set is allowed, with the same fixed functions, and all bounds
are uniform in the lattice and in the root. -/
theorem prop_7_5 (h72 : L72 q c0 C0 4 Cq) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hp : 2 / 3 ≤ p) (hp1 : p ≤ 1)
    (hN : ∀ g, CellDepthRange (U g) N) (hw : ∀ g, ∀ I ∈ U g, AdmissibleKernel L I c0 C0 (w I))
    (hR : ∀ g, ∀ I ∈ U g, cellInterval L I ⊆ cellInterval L Rt) (hP : 2 ≤ P) (hE : E ≠ 0) (hM : 1 ≤ M) (ht : 1 ≤ t)
    {𝒥 ℛ 𝒮 : Type*} [Fintype 𝒥] [Fintype ℛ] [Fintype 𝒮] {𝒞₁ 𝒞₂ : 𝒥 → Type*} [∀ j, Fintype (𝒞₁ j)] [∀ j, Fintype (𝒞₂ j)]
    {ι₁ ι₂ κ₁ : 𝒥 → Type} [∀ j, Fintype (ι₁ j)] [∀ j, Fintype (ι₂ j)] [∀ j, Fintype (κ₁ j)]
    {X : ∀ j, NDat 𝒱 (𝒞₁ j) (𝒞₂ j) (ι₁ j) (ι₂ j) (κ₁ j)} (hX : ∀ j, (X j).Ok L Rt U K c₀ Ba Bb Bd P E M) (hct : c₀ ≠ ⊤) (hBa : Ba ≠ 0 ∧ Ba ≠ ⊤)
    (hBb : Bb ≠ 0 ∧ Bb ≠ ⊤) (hBd : Bd ≠ 0 ∧ Bd ≠ ⊤) {κj : 𝒥 → ℂ} (hκ : ∀ j, ‖κj j‖ₑ ≤ 2 / (P : ℝ≥0∞))
    {z₃ : ℛ → 𝒱 → GridCell → ℂ} {D₃ A₃ B₃ C₃ : ℝ≥0∞} (h₃ : ∀ r, Tri L Rt U (z₃ r) D₃ A₃ B₃ C₃) (hA₃ : A₃ ≠ 0 ∧ A₃ ≠ ⊤)
    (hB₃ : B₃ ≠ 0 ∧ B₃ ≠ ⊤) (hC₃ : C₃ ≠ 0 ∧ C₃ ≠ ⊤)
    {z₂ : 𝒮 → 𝒱 → GridCell → ℂ} {η : 𝒮 → ℝ≥0∞} {A₂ B₂ : ℝ≥0∞} (h₂ : ∀ s, Duo L Rt U (z₂ s) (η s) A₂ B₂) :
    ∃ 𝒟 : Finset GridCell, (∀ D ∈ 𝒟, cellInterval L D ⊆ cellInterval L Rt) ∧
      ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤
        (7 * Fintype.card 𝒥 + 3 * Fintype.card ℛ) * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
      Spl L 𝒟 (univ.biUnion U) p
        (fun I => ∑ j, κj j * gsm U ((X j).nb L w) I + ∑ r, gsm U (z₃ r) I + ∑ s, gsm U (z₂ s) I)
        ((Fintype.card 𝒥 * nb19 q c0 C0 K N Cq c₀ P E M t + ∑ s, η s * (A₂ * B₂) ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (L.scale Rt.1))
        ((Fintype.card 𝒥 * cost3 p t (ENNReal.ofReal (kernelBound C0) * (4 * c₀)) Ba Bb ((c₀ + K) * Bd) +
          Fintype.card ℛ * cost3 p t D₃ A₃ B₃ C₃) * ENNReal.ofReal (L.scale Rt.1)) := by
  have hp0 : 0 < p := by linarith
  have hP0 : P ≠ 0 := (zero_lt_two.trans_le hP).ne'
  have hP0' : (P : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hP0
  have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le ht).ne'
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ENNReal.ofReal (L.scale Rt.1) := ⟨_, rfl⟩
  have hκ1 : ∀ j, ‖κj j‖ₑ ≤ 1 := by
    intro j
    refine (hκ j).trans (ENNReal.div_le_of_le_mul ?_)
    rw [one_mul]
    exact_mod_cast hP
  choose 𝒟₁ a1 a2 a3 using fun j => near_band h72 hc0 hC0 hp hp1 (hX j) hct hN hw hR hP0 hE hM ht hBa hBb hBd
  choose 𝒟₂ b1 b2 b3 using fun r => tri_spl hR hp (h₃ r) hA₃ hB₃ hC₃ ⟨ht0, ENNReal.coe_ne_top⟩
  -- the near-band terms with their coefficients
  have k1 : ∀ j, Spl L (univ.biUnion 𝒟₁ ∪ univ.biUnion 𝒟₂) (univ.biUnion U) p (fun I => κj j * gsm U ((X j).nb L w) I)
      (nb19 q c0 C0 K N Cq c₀ P E M t * ρ)
      (cost3 p t (ENNReal.ofReal (kernelBound C0) * (4 * c₀)) Ba Bb ((c₀ + K) * Bd) * ρ) := by
    intro j
    have h1 : 𝒟₁ j ⊆ univ.biUnion 𝒟₁ ∪ univ.biUnion 𝒟₂ :=
      fun D hD => mem_union_left _ (mem_biUnion.2 ⟨j, mem_univ j, hD⟩)
    refine spl_le (spl_smul hp0 (spl_mono h1 (a3 j)) (κj j)) ?_ ?_
    · refine (mul_le_mul_left (hκ j) _).trans (le_of_eq ?_)
      have h2 := gain (P := P) hP0 (Ucap t M E : ℝ≥0∞) (Knb q c0 C0 K N Cq (4 * c₀))
      rw [ENNReal.coe_mul, ← hρ]
      unfold nb19
      rw [← h2]
      ring
    · have h2 : ‖κj j‖ₑ ^ p ≤ 1 := by
        have h3 := ENNReal.rpow_le_rpow (hκ1 j) hp0.le
        rwa [ENNReal.one_rpow] at h3
      refine (mul_le_mul_left h2 _).trans (le_of_eq ?_)
      rw [one_mul, hρ]
  have k2 : ∀ r, Spl L (univ.biUnion 𝒟₁ ∪ univ.biUnion 𝒟₂) (univ.biUnion U) p (gsm U (z₃ r)) 0
      (cost3 p t D₃ A₃ B₃ C₃ * ρ) := by
    intro r
    have h1 : 𝒟₂ r ⊆ univ.biUnion 𝒟₁ ∪ univ.biUnion 𝒟₂ :=
      fun D hD => mem_union_right _ (mem_biUnion.2 ⟨r, mem_univ r, hD⟩)
    rw [hρ]
    exact spl_mono h1 (b3 r)
  have k3 : ∀ s, Spl L (univ.biUnion 𝒟₁ ∪ univ.biUnion 𝒟₂) (univ.biUnion U) p (gsm U (z₂ s))
      (η s * ((A₂ * B₂) ^ (1 / 2 : ℝ) * ρ)) 0 := by
    intro s
    rw [hρ]
    exact spl_mono (empty_subset _) (duo_spl hp0 (h₂ s))
  have s1 := spl_sum hp0 hp1 univ fun j _ => k1 j
  have s2 := spl_sum hp0 hp1 univ fun r _ => k2 r
  have s3 := spl_sum hp0 hp1 univ fun s _ => k3 s
  have s4 := spl_add hp0 hp1 (spl_add hp0 hp1 s1 s2) s3
  refine ⟨univ.biUnion 𝒟₁ ∪ univ.biUnion 𝒟₂, ?_, ?_, ?_⟩
  · intro D hD
    rcases mem_union.1 hD with h | h
    · obtain ⟨j, _, hj⟩ := mem_biUnion.1 h
      exact a1 j D hj
    · obtain ⟨r, _, hr⟩ := mem_biUnion.1 h
      obtain ⟨g, _, hg⟩ := mem_biUnion.1 (b1 r hr)
      exact hR g D hg
  · refine (union_len _ _ _).trans ((add_le_add (biU_len 𝒟₁ a2) (biU_len 𝒟₂ b2)).trans (le_of_eq ?_))
    ring
  · rw [← hρ]
    refine spl_le s4 (le_of_eq ?_) (le_of_eq ?_)
    · rw [sum_const, sum_const_zero, card_univ, nsmul_eq_mul, add_zero, add_mul, sum_mul]
      congr 1
      · ring
      · exact sum_congr rfl fun s _ => by ring
    · rw [sum_const, sum_const, sum_const_zero, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul, add_zero]
      ring

/-- **The cell minimum in Proposition 7.5**: the absolute part is used as it is, and the powered part gains `η₀^{1-p}`. -/
theorem side_min (hp : 2 / 3 ≤ p) (hp1 : p ≤ 1) {𝒟 : Finset GridCell} {Z : GridCell → ℂ} {Ab Pw : ℝ≥0∞}
    (h : Spl L 𝒟 (univ.biUnion U) p Z Ab Pw) (η₀ : ℝ≥0∞) :
    ∑ I ∈ (univ.biUnion U).filter (fun I => Kp L 𝒟 I), ENNReal.ofReal (L.scale I.1) * min η₀ ‖Z I‖ₑ ≤
      Ab + η₀ ^ (1 - p) * Pw :=
  spl_min (by linarith) hp1 h η₀ (filter_subset _ _) fun _ hI => (mem_filter.1 hI).2

end NearBand

end

end TrilinearHilbert.Manuscript.Near

/-!
# Proposition 7.5: the link with Lemmas 7.3 and 7.4

Lemmas 7.3 and 7.4 are stated for vector functions on the root with the grid cells of the root; Proposition 7.5 is stated for the
physical coordinates and the cells of the lattice.

* `ph` — the physical coordinate, extended by zero; `ph_ok`, `ph_sq`, `ph_sum`, `ph_cut`;
* `grid_ex`, `cel`, **`cel_iff`** — the grid cells of the root are lattice cells;
* **`cell_bud`** — the budget of the cells of one depth is at most the squared norm of the restriction, which is the quantity of
  Lemma 7.3 and of the current square bounds;
* **`dl_one`** — the budget of the freeze differences of Proposition 7.5 is bounded by the sum of squares of Lemma 7.3;
* **`stacks_rp`** — the conclusion of Lemma 7.4 gives the fixed stacks of Proposition 7.5, with the energies.
-/

namespace TrilinearHilbert.Manuscript.Near

open Finset MeasureTheory
open MeanZero (LV Ro physL phys_ae phys_norm RR RR_ae gi gi_iff gs gs_pos gs_succ)
open Side (Cu uS uS_meas Stacks)
open ShortBlock (cell_meas cell_vol half_sq)
open Native (cell_disjoint)
open scoped ENNReal NNReal Classical

noncomputable section

/-! ### The physical coordinate -/

section Phys

variable {d : ℕ} {l w : ℝ}

/-- **The physical coordinate** of a vector function on the root, extended by zero. -/
def ph (F : LV d l w) : ℝ → ℂ := fun y => physL (I := Ro l w) measurableSet_Ico d F y

theorem ph_ok (F : LV d l w) : Ok2 (ph F) :=
  ok2_of (Lp.stronglyMeasurable (physL (I := Ro l w) measurableSet_Ico d F)).measurable
    (Lp.memLp (physL (I := Ro l w) measurableSet_Ico d F))

theorem lint_sq {f : ℝ → ℂ} (hf : Measurable f) : ∫⁻ y, ‖f y‖ₑ ^ 2 = eLpNorm f 2 (volume : Measure ℝ) ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofNat,
    half_sq]
  exact lintegral_congr fun y => (ENNReal.rpow_two _).symm

/-- The energy of the physical coordinate. -/
theorem ph_sq (F : LV d l w) : ∫⁻ y, ‖ph F y‖ₑ ^ 2 ≤ ENNReal.ofReal (‖F‖ ^ 2) := by
  obtain ⟨G, hG⟩ : ∃ G, G = physL (I := Ro l w) measurableSet_Ico d F := ⟨_, rfl⟩
  have h1 : ∫⁻ y, ‖ph F y‖ₑ ^ 2 = ENNReal.ofReal (‖G‖ ^ 2) := by
    have h2 : ENNReal.ofReal ‖G‖ = eLpNorm G 2 (volume : Measure ℝ) := by
      rw [Lp.norm_def]
      exact ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G)
    rw [lint_sq (ph_ok F).1, ENNReal.ofReal_pow (norm_nonneg G), h2, hG]
    rfl
  rw [h1]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg G) ?_ 2)
  rw [hG]
  exact phys_norm measurableSet_Ico F

/-- The physical coordinate of a linear combination. -/
theorem ph_sum {𝒞 : Type*} [Fintype 𝒞] (a : 𝒞 → ℂ) (F : 𝒞 → LV d l w) :
    ∀ᵐ y ∂(volume : Measure ℝ), ph (∑ c, a c • F c) y = ∑ c, a c * ph (F c) y := by
  have h1 : physL (I := Ro l w) measurableSet_Ico d (∑ c, a c • F c) =
      ∑ c, a c • physL (I := Ro l w) measurableSet_Ico d (F c) := by
    rw [map_sum]
    exact sum_congr rfl fun c _ => map_smul _ _ _
  have h2 := Lp.coeFn_fun_finsetSum univ fun c => a c • physL (I := Ro l w) measurableSet_Ico d (F c)
  have h3 : ∀ᵐ y ∂(volume : Measure ℝ), ∀ c, (a c • physL (I := Ro l w) measurableSet_Ico d (F c)) y =
      a c * ph (F c) y := by
    rw [ae_all_iff]
    exact fun c => Lp.coeFn_smul (a c) (physL (I := Ro l w) measurableSet_Ico d (F c))
  filter_upwards [h2, h3] with y k2 k3
  have k1 : ph (∑ c, a c • F c) y = (∑ c, a c • physL (I := Ro l w) measurableSet_Ico d (F c)) y := by
    show physL (I := Ro l w) measurableSet_Ico d (∑ c, a c • F c) y = _
    rw [h1]
  rw [k1, k2]
  exact sum_congr rfl fun c _ => k3 c

/-- The physical coordinate of a difference. -/
theorem ph_sub (F G : LV d l w) : ∀ᵐ y ∂(volume : Measure ℝ), ph (F - G) y = ph F y - ph G y := by
  have h1 : physL (I := Ro l w) measurableSet_Ico d (F - G) =
      physL (I := Ro l w) measurableSet_Ico d F - physL (I := Ro l w) measurableSet_Ico d G := map_sub _ _ _
  filter_upwards [Lp.coeFn_sub (physL (I := Ro l w) measurableSet_Ico d F) (physL (I := Ro l w) measurableSet_Ico d G)]
    with y k
  show physL (I := Ro l w) measurableSet_Ico d (F - G) y = _
  rw [h1, k]
  rfl

theorem s1_sub (L : GridLattice) (F G : LV d l w) (I : GridCell) :
    s1 L (fun y => ph F y - ph G y) I = s1 L (ph (F - G)) I := by
  rw [s1_eq, s1_eq]
  congr 1
  refine lintegral_congr_ae ((ae_restrict_of_ae (ph_sub F G)).mono fun y hy => ?_)
  show ‖ph F y - ph G y‖ₑ ^ 2 = ‖ph (F - G) y‖ₑ ^ 2
  rw [hy]

/-- A restriction to cells does not change the physical coordinate on these cells. -/
theorem ph_cut (s : ℕ) (E : Set ℤ) (F : LV d l w) :
    ∀ᵐ y ∂(volume : Measure ℝ), gi l w s y ∈ E → ph (Cu d l w s E F) y = ph F y := by
  have h1 := (ae_restrict_iff' (measurableSet_Ico : MeasurableSet (Ro l w))).1 (RR_ae (uS_meas l w s E) F)
  filter_upwards [phys_ae (measurableSet_Ico : MeasurableSet (Ro l w)) (Cu d l w s E F),
    phys_ae (measurableSet_Ico : MeasurableSet (Ro l w)) F, h1] with y k1 k2 k3 hy
  show physL (I := Ro l w) measurableSet_Ico d (Cu d l w s E F) y = physL (I := Ro l w) measurableSet_Ico d F y
  rw [k1, k2]
  by_cases hR : y ∈ Ro l w
  · rw [Set.indicator_of_mem hR, Set.indicator_of_mem hR]
    have h2 : Cu d l w s E F y = F y := by
      have h3 : y ∈ uS l w s E := hy
      exact (k3 hR).trans (Set.indicator_of_mem h3 _)
    rw [h2]
  · rw [Set.indicator_of_notMem hR, Set.indicator_of_notMem hR]

/-- Equal restrictions to a cell have equal physical coordinates there. -/
theorem ph_cell {s : ℕ} {m : ℤ} {F G : LV d l w} (h : Cu d l w s {m} F = Cu d l w s {m} G) :
    ∀ᵐ y ∂(volume : Measure ℝ), gi l w s y = m → ph F y = ph G y := by
  filter_upwards [ph_cut s {m} F, ph_cut s {m} G] with y k1 k2 hy
  have h1 : gi l w s y ∈ ({m} : Set ℤ) := hy
  rw [← k1 h1, ← k2 h1, h]

end Phys

/-! ### Grid cells and lattice cells -/

theorem grid_ex (L : GridLattice) (Rt : GridCell) : ∃ k : ℕ → ℤ, ∀ n : ℕ, L.scale (Rt.1 + n) = gs (L.scale Rt.1) n ∧
    L.offset (Rt.1 + n) = cellLeft L Rt - (k n : ℝ) * gs (L.scale Rt.1) n := by
  choose κ hκ using L.nested_boundary
  obtain ⟨k, hk0, hk1⟩ : ∃ k : ℕ → ℤ, k 0 = Rt.2 ∧ ∀ n, k (n + 1) = 2 * k n + κ (Rt.1 + n) :=
    ⟨fun n => Nat.rec (motive := fun _ => ℤ) Rt.2 (fun n k => 2 * k + κ (Rt.1 + (n : ℤ))) n, rfl, fun _ => rfl⟩
  refine ⟨k, fun n => ?_⟩
  induction n with
  | zero =>
    have e0 : Rt.1 + ((0 : ℕ) : ℤ) = Rt.1 := by simp
    have e1 : gs (L.scale Rt.1) 0 = L.scale Rt.1 := by
      unfold gs
      rw [pow_zero, div_one]
    rw [e0, e1, hk0]
    refine ⟨rfl, ?_⟩
    unfold cellLeft
    ring
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e0 : Rt.1 + ((n + 1 : ℕ) : ℤ) = Rt.1 + n + 1 := by
      push_cast
      ring
    have h3 := gs_succ (L.scale Rt.1) n
    have h4 := L.half_scale (Rt.1 + n)
    have h5 := hκ (Rt.1 + n)
    have h6 : L.scale (Rt.1 + n + 1) = gs (L.scale Rt.1) (n + 1) := by
      rw [h4, h1, h3]
      ring
    rw [e0]
    refine ⟨h6, ?_⟩
    rw [h2, h6] at h5
    rw [hk1]
    push_cast
    rw [h3] at h5
    linarith

/-- The shift of the indices at every depth. -/
def kg (L : GridLattice) (Rt : GridCell) : ℕ → ℤ := (grid_ex L Rt).choose

/-- **The lattice cell** of the grid cell with index `m` at depth `n` below the root. -/
def cel (L : GridLattice) (Rt : GridCell) (n : ℕ) (m : ℤ) : GridCell := (Rt.1 + n, m + kg L Rt n)

/-- **The grid cells of the root are lattice cells.** -/
theorem cel_iff (L : GridLattice) (Rt : GridCell) (n : ℕ) (m : ℤ) (y : ℝ) :
    y ∈ cellInterval L (cel L Rt n m) ↔ gi (cellLeft L Rt) (L.scale Rt.1) n y = m := by
  obtain ⟨h1, h2⟩ := (grid_ex L Rt).choose_spec n
  have h3 : cellLeft L (cel L Rt n m) = cellLeft L Rt + m * gs (L.scale Rt.1) n := by
    show L.offset (Rt.1 + n) + ((m + kg L Rt n : ℤ) : ℝ) * L.scale (Rt.1 + n) = _
    have h4 : L.offset (Rt.1 + n) = cellLeft L Rt - (kg L Rt n : ℝ) * gs (L.scale Rt.1) n := h2
    rw [h4, h1]
    push_cast
    ring
  have h5 : L.scale (cel L Rt n m).1 = gs (L.scale Rt.1) n := h1
  rw [gi_iff (L.scale_pos Rt.1)]
  unfold cellInterval
  rw [h3, h5]

/-- The depth of a cell below the root. -/
def dpt (Rt I : GridCell) : ℕ := (I.1 - Rt.1).toNat

theorem dpt_cel (L : GridLattice) (Rt : GridCell) (n : ℕ) (m : ℤ) : dpt Rt (cel L Rt n m) = n := by
  show (Rt.1 + (n : ℤ) - Rt.1).toNat = n
  omega

section Link

variable {d : ℕ} {L : GridLattice} {Rt : GridCell}

/-- **The budget of the cells of one depth.**  The cells of `S` are cells of depth `s` with indices in `E`. -/
theorem cell_bud (s : ℕ) (E : Set ℤ) (S : Finset GridCell) (hS : ∀ I ∈ S, ∃ m ∈ E, I = cel L Rt s m)
    (F : LV d (cellLeft L Rt) (L.scale Rt.1)) :
    ∑ I ∈ S, ENNReal.ofReal (L.scale I.1) * s1 L (ph F) I ≤
      ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) s E F‖ ^ 2) := by
  have hdis : (S : Set GridCell).PairwiseDisjoint (cellInterval L) := by
    intro I hI I' hI' hne
    obtain ⟨m, _, hm⟩ := hS I (mem_coe.1 hI)
    obtain ⟨m', _, hm'⟩ := hS I' (mem_coe.1 hI')
    refine cell_disjoint L I I' ?_ hne
    rw [hm, hm']
    rfl
  have h1 : ∀ I ∈ S, ENNReal.ofReal (L.scale I.1) * s1 L (ph F) I = ∫⁻ y in cellInterval L I, ‖ph F y‖ₑ ^ 2 := by
    intro I _
    rw [mul_comm]
    refine (av_mul L (fun y => ENNReal.ofReal (‖ph F y‖ ^ 2)) I).trans ?_
    exact lintegral_congr fun y => ofReal_nsq (ph F y)
  have hmem : ∀ y ∈ ⋃ I ∈ S, cellInterval L I, gi (cellLeft L Rt) (L.scale Rt.1) s y ∈ E := by
    intro y hy
    obtain ⟨I, hI, hyI⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨m, hmE, hm⟩ := hS I hI
    rw [hm] at hyI
    rw [(cel_iff L Rt s m y).1 hyI]
    exact hmE
  have hms : MeasurableSet (⋃ I ∈ S, cellInterval L I) := Finset.measurableSet_biUnion _ fun I _ => cell_meas L I
  calc ∑ I ∈ S, ENNReal.ofReal (L.scale I.1) * s1 L (ph F) I = ∑ I ∈ S, ∫⁻ y in cellInterval L I, ‖ph F y‖ₑ ^ 2 :=
        sum_congr rfl h1
    _ = ∫⁻ y in ⋃ I ∈ S, cellInterval L I, ‖ph F y‖ₑ ^ 2 :=
        (lintegral_biUnion_finset hdis (fun I _ => cell_meas L I) _).symm
    _ = ∫⁻ y in ⋃ I ∈ S, cellInterval L I, ‖ph (Cu d (cellLeft L Rt) (L.scale Rt.1) s E F) y‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        refine (ae_restrict_iff' hms).2 ?_
        filter_upwards [ph_cut s E F] with y hy hyS
        show ‖ph F y‖ₑ ^ 2 = ‖ph (Cu d (cellLeft L Rt) (L.scale Rt.1) s E F) y‖ₑ ^ 2
        rw [hy (hmem y hyS)]
    _ ≤ ∫⁻ y, ‖ph (Cu d (cellLeft L Rt) (L.scale Rt.1) s E F) y‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) s E F‖ ^ 2) := ph_sq _

/-- **The budget of the freeze differences in one block** is the quantity of Lemma 7.3: `Cc p s`, `Dd s` are the complementary
band stack and the other complementary input at the depth `s`, `b` is the first depth of the block, and `E s` are the indices of
the certified cells of depth `s`. -/
theorem dl_one {κ : Type} [Fintype κ] {b K : ℕ} (E : ℕ → Set ℤ) (S : Finset GridCell)
    (hS : ∀ J ∈ S, ∃ s m, b ≤ s ∧ s < b + K ∧ m ∈ E s ∧ J = cel L Rt s m)
    (Cc : κ → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)) (Dd : ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)) :
    ∑ J ∈ S, ENNReal.ofReal (L.scale J.1) * (sS L (fun p y => ph (Cc p (dpt Rt J)) y - ph (Cc p b) y) J +
        s1 L (fun y => ph (Dd (dpt Rt J)) y - ph (Dd b) y) J) ≤
      ∑ j ∈ range K, (∑ p, ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) (b + j) (E (b + j)) (Cc p (b + j) - Cc p b)‖ ^ 2) +
        ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) (b + j) (E (b + j)) (Dd (b + j) - Dd b)‖ ^ 2)) := by
  have hmaps : ∀ J ∈ S, dpt Rt J - b ∈ range K := by
    intro J hJ
    obtain ⟨s, m, h1, h2, _, h4⟩ := hS J hJ
    have h5 : dpt Rt J = s := by
      rw [h4]
      exact dpt_cel L Rt s m
    rw [h5]
    exact mem_range.2 (by omega)
  -- the cells of one depth
  have key : ∀ (j : ℕ) (T : Finset GridCell), (∀ J ∈ T, J ∈ S ∧ dpt Rt J - b = j) →
      ∑ J ∈ T, ENNReal.ofReal (L.scale J.1) * (sS L (fun p y => ph (Cc p (dpt Rt J)) y - ph (Cc p b) y) J +
        s1 L (fun y => ph (Dd (dpt Rt J)) y - ph (Dd b) y) J) ≤
      ∑ p, ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) (b + j) (E (b + j)) (Cc p (b + j) - Cc p b)‖ ^ 2) +
        ENNReal.ofReal (‖Cu d (cellLeft L Rt) (L.scale Rt.1) (b + j) (E (b + j)) (Dd (b + j) - Dd b)‖ ^ 2) := by
    intro j T hT
    have hTm : ∀ J ∈ T, dpt Rt J = b + j ∧ ∃ m ∈ E (b + j), J = cel L Rt (b + j) m := by
      intro J hJ
      obtain ⟨hJS, hj⟩ := hT J hJ
      obtain ⟨s, m, h1, _, h3, h4⟩ := hS J hJS
      have h5 : dpt Rt J = s := by
        rw [h4]
        exact dpt_cel L Rt s m
      have h6 : s = b + j := by
        rw [h5] at hj
        omega
      rw [h6] at h3 h4 h5
      exact ⟨h5, m, h3, h4⟩
    have h1 : ∀ J ∈ T, ENNReal.ofReal (L.scale J.1) * (sS L (fun p y => ph (Cc p (dpt Rt J)) y - ph (Cc p b) y) J +
        s1 L (fun y => ph (Dd (dpt Rt J)) y - ph (Dd b) y) J) =
          ∑ p, ENNReal.ofReal (L.scale J.1) * s1 L (ph (Cc p (b + j) - Cc p b)) J +
            ENNReal.ofReal (L.scale J.1) * s1 L (ph (Dd (b + j) - Dd b)) J := by
      intro J hJ
      rw [(hTm J hJ).1, sS_eq L (fun p => (ok2_sub (ph_ok (Cc p (b + j))) (ph_ok (Cc p b))).1), s1_sub,
        sum_congr rfl fun p _ => s1_sub L (Cc p (b + j)) (Cc p b) J, mul_add, mul_sum]
    rw [sum_congr rfl h1, sum_add_distrib, sum_comm]
    refine add_le_add (sum_le_sum fun p _ => ?_) ?_
    · exact cell_bud (b + j) (E (b + j)) T (fun J hJ => (hTm J hJ).2) (Cc p (b + j) - Cc p b)
    · exact cell_bud (b + j) (E (b + j)) T (fun J hJ => (hTm J hJ).2) (Dd (b + j) - Dd b)
  exact (le_of_eq (sum_fiberwise_of_maps_to hmaps _).symm).trans
    (sum_le_sum fun j _ => key j _ fun J hJ => mem_filter.1 hJ)

variable {𝒢 ℬ : Type*} [Fintype 𝒢] [Fintype ℬ] {ι : Type} [Fintype ι] {U : 𝒢 → ℕ → Set ℤ} {b : ℬ → ℕ} {K nc : ℕ}
  {W : ι → 𝒢 → ℬ → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)} {En : ℝ}

/-- **Lemma 7.4 gives the fixed stacks of Proposition 7.5.**  The index is `(G, β)`; the uses `V (G, β)` are cells of depths `s` in the
block with indices in `U G s`; the input at the use `I` is the physical coordinate of `W i G β s`. -/
theorem stacks_rp (h : Stacks U b K W nc En) (hEn : 0 ≤ En) (hK : 0 < K) {V : 𝒢 × ℬ → Finset GridCell}
    (hV : ∀ g, ∀ I ∈ V g, ∃ s m, b g.2 ≤ s ∧ s < b g.2 + K ∧ m ∈ U g.1 s ∧ I = cel L Rt s m) :
    ∃ (𝒞 : Type) (_ : Fintype 𝒞) (f : 𝒢 × ℬ → 𝒞 → Fin K → ι → ℝ → ℂ) (pos : 𝒢 × ℬ → 𝒞 → GridCell → Fin K)
      (ε : 𝒢 × ℬ → 𝒞 → GridCell → ℂ), Fintype.card 𝒞 ≤ nc ∧
        Rp L V (fun g I i => ph (W i g.1 g.2 (dpt Rt I))) f pos ε ∧
          ∑ g, ∑ c, ∫⁻ y, ENNReal.ofReal (na (f g c) y) ≤ ENNReal.ofReal (nc * En) := by
  obtain ⟨𝒞, _, pos, e, f, hcard, hpos, he, hrep, hen⟩ := h
  refine ⟨𝒞, inferInstance, fun g c j i => ph (f i g.1 g.2 c j),
    fun g c I => if h : pos c (dpt Rt I - b g.2) < K then ⟨pos c (dpt Rt I - b g.2), h⟩ else ⟨0, hK⟩,
    fun g c I => e c (dpt Rt I - b g.2), hcard, ?_, ?_⟩
  · constructor
    · exact fun g I i => ph_ok _
    · exact fun g c j i => ph_ok _
    · intro g c I
      show ‖e c (dpt Rt I - b g.2)‖ₑ ≤ 1
      rcases he c (dpt Rt I - b g.2) with h0 | h0
      · rw [h0, enorm_zero]
        exact zero_le
      · rw [h0, enorm_one]
    · intro g I hI i
      obtain ⟨s, m, hs, hs', hm, hIe⟩ := hV g I hI
      have hd : dpt Rt I = s := by
        rw [hIe]
        exact dpt_cel L Rt s m
      have h1 := ph_cell (hrep i g.1 g.2 s m hs hs' hm)
      have h2 := ph_sum (fun c => e c (s - b g.2)) fun c => f i g.1 g.2 c (pos c (s - b g.2))
      refine (ae_restrict_iff' (cell_meas L I)).2 ?_
      filter_upwards [h1, h2] with y k1 k2 hy
      rw [hIe] at hy
      show ph (W i g.1 g.2 (dpt Rt I)) y = ∑ c, e c (dpt Rt I - b g.2) * ph (f i g.1 g.2 c
        (if h : pos c (dpt Rt I - b g.2) < K then (⟨pos c (dpt Rt I - b g.2), h⟩ : Fin K) else ⟨0, hK⟩ : Fin K)) y
      rw [hd, k1 ((cel_iff L Rt s m y).1 hy), k2]
      refine sum_congr rfl fun c _ => ?_
      have h3 : pos c (s - b g.2) < K := hpos c _ (by omega)
      have h4 : ((if h : pos c (s - b g.2) < K then (⟨pos c (s - b g.2), h⟩ : Fin K) else ⟨0, hK⟩ : Fin K) : ℕ) =
          pos c (s - b g.2) := congrArg Fin.val (dif_pos h3)
      exact congrArg (fun n => e c (s - b g.2) * ph (f i g.1 g.2 c n) y) h4.symm
  · -- the energies
    have key : ∀ c, ∑ i, ∑ G, ∑ β, ∑ j : Fin K, ENNReal.ofReal (‖f i G β c j‖ ^ 2) ≤ ENNReal.ofReal En := by
      intro c
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hen c))
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sum_nonneg fun G _ => sum_nonneg fun β _ => sum_nonneg fun j _ =>
        sq_nonneg _]
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun G _ => sum_nonneg fun β _ => sum_nonneg fun j _ => sq_nonneg _]
      refine sum_congr rfl fun G _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun β _ => sum_nonneg fun j _ => sq_nonneg _]
      refine sum_congr rfl fun β _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
      exact (Finset.sum_range fun j => ENNReal.ofReal (‖f i G β c j‖ ^ 2)).symm
    have h1 : ∀ g : 𝒢 × ℬ, ∀ c, ∫⁻ y, ENNReal.ofReal (na (fun (j : Fin K) i => ph (f i g.1 g.2 c j)) y) ≤
        ∑ j : Fin K, ∑ i, ENNReal.ofReal (‖f i g.1 g.2 c j‖ ^ 2) := by
      intro g c
      have h2 := na_lint (A := fun (j : Fin K) i => ph (f i g.1 g.2 c j)) (fun j i => (ph_ok _).1) Set.univ
      simp only [Measure.restrict_univ] at h2
      rw [h2]
      exact sum_le_sum fun j _ => sum_le_sum fun i _ => ph_sq _
    calc ∑ g : 𝒢 × ℬ, ∑ c, ∫⁻ y, ENNReal.ofReal (na (fun (j : Fin K) i => ph (f i g.1 g.2 c j)) y) ≤
          ∑ g : 𝒢 × ℬ, ∑ c, ∑ j : Fin K, ∑ i, ENNReal.ofReal (‖f i g.1 g.2 c j‖ ^ 2) :=
          sum_le_sum fun g _ => sum_le_sum fun c _ => h1 g c
      _ = ∑ c, ∑ g : 𝒢 × ℬ, ∑ j : Fin K, ∑ i, ENNReal.ofReal (‖f i g.1 g.2 c j‖ ^ 2) := sum_comm
      _ = ∑ c, ∑ i, ∑ G, ∑ β, ∑ j : Fin K, ENNReal.ofReal (‖f i G β c j‖ ^ 2) := by
          refine sum_congr rfl fun c _ => ?_
          refine (Fintype.sum_prod_type fun g : 𝒢 × ℬ =>
            ∑ j : Fin K, ∑ i, ENNReal.ofReal (‖f i g.1 g.2 c j‖ ^ 2)).trans ?_
          calc ∑ G, ∑ β, ∑ j : Fin K, ∑ i, ENNReal.ofReal (‖f i G β c j‖ ^ 2) =
                ∑ G, ∑ β, ∑ i, ∑ j : Fin K, ENNReal.ofReal (‖f i G β c j‖ ^ 2) :=
                sum_congr rfl fun G _ => sum_congr rfl fun β _ => sum_comm
            _ = ∑ G, ∑ i, ∑ β, ∑ j : Fin K, ENNReal.ofReal (‖f i G β c j‖ ^ 2) := sum_congr rfl fun G _ => sum_comm
            _ = ∑ i, ∑ G, ∑ β, ∑ j : Fin K, ENNReal.ofReal (‖f i G β c j‖ ^ 2) := sum_comm
      _ ≤ ∑ _c : 𝒞, ENNReal.ofReal En := sum_le_sum fun c _ => key c
      _ = (Fintype.card 𝒞 : ℝ≥0∞) * ENNReal.ofReal En := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (nc : ℝ≥0∞) * ENNReal.ofReal En := mul_le_mul_left (Nat.cast_le.2 hcard) _
      _ = ENNReal.ofReal (nc * En) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg nc), ENNReal.ofReal_natCast]

end Link

end

end TrilinearHilbert.Manuscript.Near
