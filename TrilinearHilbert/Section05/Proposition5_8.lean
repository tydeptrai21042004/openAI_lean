/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section05.Lemma5_5
import TrilinearHilbert.Section05.Lemma5_7
import TrilinearHilbert.Section05.Proposition5_6

/-!
# Proposition 5.8 (p. 38): reduction to the active cell minimum

## Contents

1. Proposition 5.8 (p. 38): expansion into triples of scalar columns
2. Proposition 5.8 (p. 38): reduction to the active cell minimum
3. Proposition 5.8 (p. 38) on a segment, with the arguments of Proposition 5.6
4. Proposition 5.8 (p. 38) for the tuples of Proposition 5.6
5. The leading update levels, and sums over segments (pp. 37–39)
-/

/-!
# Proposition 5.8 (p. 38): expansion into triples of scalar columns

"On an inactive interval, expand three of the `B` arguments into their basic columns.  Their coefficient sums
and the local `L²` size of the remaining argument cost only a fixed power of `D_base`."

* `trn_shift` — the transposed norm does not depend on the path point;
* `FF_smul` — scalars in the four slots;
* `ncl` — the normalized `L²` norm on an interval; `opp_le`, `opp_sq` — a pair estimate against opponents of any
  size;
* `Nice` — a scalar multiple of an atom; `nz` — the atom;
* **`tri_le`** — the form with three combinations of columns is at most the sum of the transposed norms over
  the triples of columns.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset
open Chart (Atom Cx)
open MeanZero (SK gap)
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open Detect (Zs Zs_apply)
open LocalFit (FF FF_prod form_eq_FF L2 Opp cls cls_norm cls_norm_sq lam_sum lam_add)
open scoped Classical ENNReal

noncomputable section

/-! ### The path point -/

theorem Tn_shift {r : ℝ} (hr : 0 < r) (y y' : ℝ) (σ : Equiv.Perm (Fin 4)) (w : ℝ → ℝ → ℂ)
    (φ : Fin 3 → ℝ → ℂ) (h : ℝ) : Tn r y σ w φ h = Tn r y' σ w φ (h + (y - y') / r) := by
  have e : r * ((y - y') / r) = y - y' := mul_div_cancel₀ _ hr.ne'
  have e1 : ∀ γ s : ℝ, y' + r * (h + (y - y') / r + γ * s) = y + r * (h + γ * s) := by
    intro γ s
    calc y' + r * (h + (y - y') / r + γ * s) = y' + r * ((y - y') / r) + r * (h + γ * s) := by ring
      _ = _ := by rw [e]; ring
  have e2 : y' + r * (h + (y - y') / r) = y + r * h := by
    rw [mul_add, e]
    ring
  unfold Tn
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  show w (y + r * h - _) (r * s) * Ph r y σ φ h s =
    w (y' + r * (h + (y - y') / r) - _) (r * s) * Ph r y' σ φ (h + (y - y') / r) s
  unfold Ph
  rw [e2, e1, e1, e1]

/-- **The transposed norm does not depend on the path point.** -/
theorem trn_shift {r : ℝ} (hr : 0 < r) (y y' : ℝ) (σ : Equiv.Perm (Fin 4)) (w : ℝ → ℝ → ℂ)
    (φ : Fin 3 → ℝ → ℂ) : trn r y σ w φ = trn r y' σ w φ := by
  unfold trn
  congr 1
  rw [← integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun h => ‖Tn r y' σ w φ h‖ ^ 2) ((y - y') / r)]
  exact integral_congr_ae (ae_of_all _ fun h => by
    show ‖Tn r y σ w φ h‖ ^ 2 = ‖Tn r y' σ w φ (h + (y - y') / r)‖ ^ 2
    rw [Tn_shift hr y y'])

/-! ### Scalars -/

theorem FF_smul (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (P Q u v : ℝ → ℂ) (s₀ s₁ s₂ s₃ : ℂ) :
    FF r w σ (fun y => s₀ * P y) (fun y => s₁ * Q y) (fun y => s₂ * u y) (fun y => s₃ * v y) =
      s₀ * s₁ * s₂ * s₃ * FF r w σ P Q u v := by
  rw [FF_prod, FF_prod, mul_left_comm]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun x => ?_)
  show ∫ t, _ = s₀ * s₁ * s₂ * s₃ * ∫ t, _
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show w x t * (s₀ * _ * (s₁ * _) * (s₂ * _) * (s₃ * _)) = s₀ * s₁ * s₂ * s₃ * (w x t * _)
  ring

/-- The normalized `L²` norm on an interval. -/
def ncl (a r : ℝ) (u : ℝ → ℂ) : ℝ := ‖cls (nrm a r u)‖

theorem ncl_nonneg (a r : ℝ) (u : ℝ → ℂ) : 0 ≤ ncl a r u := norm_nonneg _

theorem ncl_scale {a r l : ℝ} {u : ℝ → ℂ} (hu : L2 a r u) (hl : 0 < l) (h : ncl a r u ≤ l) :
    eLpNorm (nrm a r fun y => ((l⁻¹ : ℝ) : ℂ) * u y) 2 ν0 ≤ 1 := by
  have e : (nrm a r fun y => ((l⁻¹ : ℝ) : ℂ) * u y) = ((l⁻¹ : ℝ) : ℂ) • nrm a r u := rfl
  have hl' : 0 ≤ l⁻¹ := (inv_pos.2 hl).le
  have hn : ‖((l⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal l⁻¹ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hl']
  rw [e, eLpNorm_const_smul, hn, cls_norm hu.2, ← ENNReal.ofReal_mul hl', ENNReal.ofReal_le_one]
  calc l⁻¹ * ‖cls (nrm a r u)‖ ≤ l⁻¹ * l := mul_le_mul_of_nonneg_left h hl'
    _ = 1 := inv_mul_cancel₀ hl.ne'

theorem inv_smul_self {l : ℝ} (hl : 0 < l) (u : ℝ → ℂ) :
    (fun y => (l : ℂ) * (((l⁻¹ : ℝ) : ℂ) * u y)) = u := by
  funext y
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hl.ne', Complex.ofReal_one, one_mul]

theorem one_smul_fun (u : ℝ → ℂ) : (fun y => (1 : ℂ) * u y) = u := funext fun _ => one_mul _

section Pair

variable {a r D₀ : ℝ} {w : ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {P Q u v : ℝ → ℂ} {η : ℝ}

/-- **A pair estimate against opponents of any size.** -/
theorem opp_le (hr : 0 < r) (hw : Admissible a r D₀ w)
    (hη : ∀ {u v : ℝ → ℂ}, Opp a r D₀ w u v → ‖FF r w σ P Q u v‖ ≤ η) (hu : L2 a r u) (hv : L2 a r v)
    {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (h1 : ncl a r u ≤ l) (h2 : ncl a r v ≤ l') :
    ‖FF r w σ P Q u v‖ ≤ η * (l * l') := by
  have hO : Opp a r D₀ w (fun y => ((l⁻¹ : ℝ) : ℂ) * u y) fun y => ((l'⁻¹ : ℝ) : ℂ) * v y :=
    { hr := hr
      hw := hw
      mu := measurable_const.mul hu.1
      mv := measurable_const.mul hv.1
      nu := ncl_scale hu hl h1
      nv := ncl_scale hv hl' h2 }
  have e := FF_smul r w σ P Q (fun y => ((l⁻¹ : ℝ) : ℂ) * u y) (fun y => ((l'⁻¹ : ℝ) : ℂ) * v y) 1 1 l l'
  rw [inv_smul_self hl, inv_smul_self hl', one_smul_fun P, one_smul_fun Q, one_mul, one_mul] at e
  rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg hl'.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hη hO) (mul_nonneg hl.le hl'.le)

/-- The same with the squares of the sizes. -/
theorem opp_sq (hr : 0 < r) (hw : Admissible a r D₀ w) (hη0 : 0 ≤ η)
    (hη : ∀ {u v : ℝ → ℂ}, Opp a r D₀ w u v → ‖FF r w σ P Q u v‖ ≤ η) (hu : L2 a r u) (hv : L2 a r v) :
    ‖FF r w σ P Q u v‖ ≤ η * (ncl a r u ^ 2 + ncl a r v ^ 2) := by
  have key : ∀ ε : ℝ, 0 < ε → ‖FF r w σ P Q u v‖ ≤ η * (ncl a r u ^ 2 + ncl a r v ^ 2 + ε) := by
    intro ε hε
    have hs : 0 < ncl a r u ^ 2 + ncl a r v ^ 2 + ε := by positivity
    have hl : 0 < √(ncl a r u ^ 2 + ncl a r v ^ 2 + ε) := Real.sqrt_pos.2 hs
    have h1 : ncl a r u ≤ √(ncl a r u ^ 2 + ncl a r v ^ 2 + ε) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (ncl a r v)])
    have h2 : ncl a r v ≤ √(ncl a r u ^ 2 + ncl a r v ^ 2 + ε) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (ncl a r u)])
    have h := opp_le hr hw hη hu hv hl hl h1 h2
    rwa [Real.mul_self_sqrt hs.le] at h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη1 : 0 < η + 1 := by linarith
  refine (key (ε / (η + 1)) (div_pos hε hη1)).trans ?_
  have h3 : η * (ε / (η + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hη1]
    nlinarith
  rw [mul_add]
  linarith

end Pair

/-! ### Nice columns -/

/-- The atom of a nice column. -/
def nz (g H : ℕ) (Z : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  if h : ∃ (φ : ℝ → ℂ) (s : ℂ), ‖s‖ ≤ Z ∧ φ ∈ ACol g H ∧ ψ = fun y => s * φ y then Classical.choose h
  else fun _ => 0

theorem nz_spec {g H : ℕ} {Z : ℝ} {ψ : ℝ → ℂ} (h : Nice g H Z ψ) :
    nz g H Z ψ ∈ ACol g H ∧ ∃ s : ℂ, ‖s‖ ≤ Z ∧ ψ = fun y => s * nz g H Z ψ y := by
  have h' : ∃ (φ : ℝ → ℂ) (s : ℂ), ‖s‖ ≤ Z ∧ φ ∈ ACol g H ∧ ψ = fun y => s * φ y := by
    obtain ⟨s, φ, h1⟩ := h
    exact ⟨φ, s, h1⟩
  have e : nz g H Z ψ = Classical.choose h' := dif_pos h'
  obtain ⟨s, h1, h2, h3⟩ := Classical.choose_spec h'
  rw [← e] at h2 h3
  exact ⟨h2, s, h1, h3⟩

theorem acol_l2 {g H : ℕ} {φ : ℝ → ℂ} (h : φ ∈ ACol g H) (s : ℂ) (a r : ℝ) : L2 a r fun y => s * φ y := by
  have hc := acol_cont h
  obtain ⟨ι, hι, b, hb, rfl⟩ := h
  have hm : Measurable fun y => s * b.eval y := measurable_const.mul hc.measurable
  refine ⟨hm, MemLp.of_bound (hm.comp (measurable_const.add
    (measurable_const.mul measurable_id))).aestronglyMeasurable
      (‖s‖ * ((2 * (H : ℝ) + 1) ^ Fintype.card ι * (H : ℝ) ^ g)) (ae_of_all _ fun y => ?_)⟩
  show ‖s * b.eval _‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb.eval_bound _) (norm_nonneg _)

theorem Nice.l2 {g H : ℕ} {Z : ℝ} {ψ : ℝ → ℂ} (h : Nice g H Z ψ) (a r : ℝ) : L2 a r ψ := by
  obtain ⟨s, φ, _, h2, rfl⟩ := h
  exact acol_l2 h2 s a r

/-- One term of a combination. -/
theorem term_l2 {g H : ℕ} {Z : ℝ} {l : List (ℝ → ℂ)} (hl : ∀ ψ ∈ l, Nice g H Z ψ) (c : ℕ → ℂ) (a r : ℝ)
    (j : ℕ) : L2 a r fun y => c j * (l.getD j 0) y := by
  by_cases hj : j < l.length
  · obtain ⟨s, φ, _, h2, h3⟩ := hl _ (LocalFit.getD_mem hj)
    have e : (fun y => c j * (l.getD j 0) y) = fun y => c j * s * φ y := by
      rw [h3]
      funext y
      exact (mul_assoc _ _ _).symm
    rw [e]
    exact acol_l2 h2 _ a r
  · have e : (fun y => c j * (l.getD j 0) y) = fun _ => 0 := by
      rw [List.getD_eq_default _ _ (not_lt.1 hj)]
      funext y
      exact mul_zero _
    rw [e]
    exact LocalFit.L2.zero a r

theorem phys_l2 {g H : ℕ} {Z : ℝ} {l : List (ℝ → ℂ)} (hl : ∀ ψ ∈ l, Nice g H Z ψ) (c : ℕ → ℂ) (a r : ℝ) :
    L2 a r (LocalFit.phys l c) := by
  unfold LocalFit.phys
  have h : ∀ n : ℕ, L2 a r fun y => ∑ v ∈ range n, c v * (l.getD v 0) y := by
    intro n
    induction n with
    | zero =>
      have e : (fun y : ℝ => ∑ v ∈ range 0, c v * (l.getD v 0) y) = fun _ => (0 : ℂ) :=
        funext fun y => Finset.sum_range_zero _
      rw [e]
      exact LocalFit.L2.zero a r
    | succ n ih =>
      have e : (fun y => ∑ v ∈ range (n + 1), c v * (l.getD v 0) y) =
          fun y => (∑ v ∈ range n, c v * (l.getD v 0) y) + c n * (l.getD n 0) y :=
        funext fun y => Finset.sum_range_succ _ _
      rw [e]
      exact ih.add (term_l2 hl c a r n)
  exact h l.length

/-! ### The expansion -/

section Tri

variable {a r c D D₀ : ℝ} {w : ℝ → ℝ → ℂ}

/-- One slot is expanded. -/
theorem slot_sum_le (hr : 0 < r) (hw : Admissible a r D₀ w) {z : Fin 4 → ℝ → ℂ} (hz : ∀ e, L2 a r (z e))
    (i : Fin 4) {X : ℕ → ℝ → ℂ} (hX : ∀ s, L2 a r (X s)) {n : ℕ}
    (h : z i = fun y => ∑ s ∈ range n, X s y) :
    ‖LocalForm.HI r w z‖ ≤ ∑ s ∈ range n, ‖LocalForm.HI r w (Function.update z i (X s))‖ := by
  have h1 := (lam_sum hr hw hz i hX n).2
  rw [← h, Function.update_eq_self] at h1
  rw [h1]
  exact norm_sum_le _ _

/-- The triple of atoms of three columns. -/
def tri (g H : ℕ) (Z : ℝ) (p : (ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ)) : Fin 3 → ℝ → ℂ :=
  ![nz g H Z p.1, nz g H Z p.2.1, nz g H Z p.2.2]

/-- One triple. -/
theorem triple_le (hr : 0 < r) (hc : 0 < c) (hw : SK a r c D w) (ρ : Equiv.Perm (Fin 4)) {g H : ℕ} {Z b : ℝ}
    (hZ : 0 ≤ Z) (hb : 0 < b) {G : ℝ → ℂ} (hG : L2 a r G) (hGb : ncl a r G ≤ b)
    {p : (ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ)} (h1 : Nice g H Z p.1) (h2 : Nice g H Z p.2.1) (h3 : Nice g H Z p.2.2)
    {t₁ t₂ t₃ : ℂ} (ht₁ : ‖t₁‖ ≤ 1) (ht₂ : ‖t₂‖ ≤ 1) (ht₃ : ‖t₃‖ ≤ 1) :
    ‖FF r w ρ G (fun y => t₁ * p.1 y) (fun y => t₂ * p.2.1 y) (fun y => t₃ * p.2.2 y)‖ ≤
      Z ^ 3 * b * trn r a ρ w (tri g H Z p) := by
  obtain ⟨m1, s₁, k1, e1⟩ := nz_spec h1
  obtain ⟨m2, s₂, k2, e2⟩ := nz_spec h2
  obtain ⟨m3, s₃, k3, e3⟩ := nz_spec h3
  have f1 : (fun y => t₁ * p.1 y) = fun y => t₁ * s₁ * tri g H Z p 0 y := by
    funext y
    rw [mul_assoc]
    exact congrArg (fun F : ℝ → ℂ => t₁ * F y) e1
  have f2 : (fun y => t₂ * p.2.1 y) = fun y => t₂ * s₂ * tri g H Z p 1 y := by
    funext y
    rw [mul_assoc]
    exact congrArg (fun F : ℝ → ℂ => t₂ * F y) e2
  have f3 : (fun y => t₃ * p.2.2 y) = fun y => t₃ * s₃ * tri g H Z p 2 y := by
    funext y
    rw [mul_assoc]
    exact congrArg (fun F : ℝ → ℂ => t₃ * F y) e3
  have hcont : ∀ k, Continuous (tri g H Z p k) := by
    intro k
    match k with
    | 0 => exact acol_cont m1
    | 1 => exact acol_cont m2
    | 2 => exact acol_cont m3
  have hy : a ∈ Set.Ico a (a + r) := ⟨le_rfl, by linarith⟩
  have h4 := form_le_trn (σ := ρ) (φ := tri g H Z p) hr hc hw hy hcont
    (G := fun y => ((b⁻¹ : ℝ) : ℂ) * G y) (measurable_const.mul hG.1) (ncl_scale hG hb hGb)
  have h5 := FF_smul r w ρ (fun y => ((b⁻¹ : ℝ) : ℂ) * G y) (tri g H Z p 0) (tri g H Z p 1) (tri g H Z p 2)
    b (t₁ * s₁) (t₂ * s₂) (t₃ * s₃)
  rw [inv_smul_self hb] at h5
  rw [f1, f2, f3, h5, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
  have hts : ∀ {t s : ℂ}, ‖t‖ ≤ 1 → ‖s‖ ≤ Z → ‖t * s‖ ≤ Z := fun {t s} ht hs => by
    rw [norm_mul]
    calc ‖t‖ * ‖s‖ ≤ 1 * Z := mul_le_mul ht hs (norm_nonneg _) zero_le_one
      _ = Z := one_mul Z
  have q1 := mul_le_mul_of_nonneg_left (hts ht₁ k1) hb.le
  have q2 := mul_le_mul q1 (hts ht₂ k2) (norm_nonneg _) (mul_nonneg hb.le hZ)
  have q3 := mul_le_mul q2 (hts ht₃ k3) (norm_nonneg _) (mul_nonneg (mul_nonneg hb.le hZ) hZ)
  have e : Z ^ 3 * b = b * Z * Z * Z := by ring
  rw [e]
  exact mul_le_mul q3 h4 (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hb.le hZ) hZ) hZ)

/-- The available triples. -/
def trip (l₁ l₂ l₃ : List (ℝ → ℂ)) : Finset ((ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ)) :=
  l₁.toFinset ×ˢ l₂.toFinset ×ˢ l₃.toFinset

theorem trip_card {l₁ l₂ l₃ : List (ℝ → ℂ)} {Q : ℕ} (h₁ : l₁.length ≤ Q) (h₂ : l₂.length ≤ Q)
    (h₃ : l₃.length ≤ Q) : (trip l₁ l₂ l₃).card ≤ Q ^ 3 := by
  unfold trip
  rw [Finset.card_product, Finset.card_product]
  have e : Q ^ 3 = Q * (Q * Q) := by ring
  rw [e]
  exact Nat.mul_le_mul ((List.toFinset_card_le _).trans h₁)
    (Nat.mul_le_mul ((List.toFinset_card_le _).trans h₂) ((List.toFinset_card_le _).trans h₃))

/-- **The form with three combinations of columns.** -/
theorem tri_le (hr : 0 < r) (hc : 0 < c) (hw : SK a r c D w) (hwa : Admissible a r D₀ w)
    (ρ : Equiv.Perm (Fin 4)) {g H Q : ℕ} {Z b : ℝ} (hZ : 0 ≤ Z) (hb : 0 < b) {G : ℝ → ℂ} (hG : L2 a r G)
    (hGb : ncl a r G ≤ b) {l₁ l₂ l₃ : List (ℝ → ℂ)} (h₁ : ∀ ψ ∈ l₁, Nice g H Z ψ) (h₂ : ∀ ψ ∈ l₂, Nice g H Z ψ)
    (h₃ : ∀ ψ ∈ l₃, Nice g H Z ψ) (n₁ : l₁.length ≤ Q) (n₂ : l₂.length ≤ Q) (n₃ : l₃.length ≤ Q)
    {c₁ c₂ c₃ : ℕ → ℂ} (k₁ : ∀ j, ‖c₁ j‖ ≤ 1) (k₂ : ∀ j, ‖c₂ j‖ ≤ 1) (k₃ : ∀ j, ‖c₃ j‖ ≤ 1) :
    ‖FF r w ρ G (LocalFit.phys l₁ c₁) (LocalFit.phys l₂ c₂) (LocalFit.phys l₃ c₃)‖ ≤
      (Q : ℝ) ^ 3 * (Z ^ 3 * b) * ∑ p ∈ trip l₁ l₂ l₃, trn r a ρ w (tri g H Z p) := by
  obtain ⟨S, hS⟩ : ∃ S, S = Z ^ 3 * b * ∑ p ∈ trip l₁ l₂ l₃, trn r a ρ w (tri g H Z p) := ⟨_, rfl⟩
  have hA : ∀ p, 0 ≤ trn r a ρ w (tri g H Z p) := fun p => Real.sqrt_nonneg _
  have hZb : 0 ≤ Z ^ 3 * b := mul_nonneg (pow_nonneg hZ 3) hb.le
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact mul_nonneg hZb (Finset.sum_nonneg fun p _ => hA p)
  have L₁ := phys_l2 h₁ c₁ a r
  have L₂ := phys_l2 h₂ c₂ a r
  have L₃ := phys_l2 h₃ c₃ a r
  -- one slot at a time
  have slot : ∀ {n : ℕ} {F₀ F₁ F₂ F₃ : ℝ → ℂ}, L2 a r F₀ → L2 a r F₁ → L2 a r F₂ → L2 a r F₃ →
      ∀ (i : Fin 4) {X : ℕ → ℝ → ℂ}, (∀ s, L2 a r (X s)) → Zs ρ F₀ F₁ F₂ F₃ (ρ i) = (fun y => ∑ s ∈ range n, X s y) →
      ‖FF r w ρ F₀ F₁ F₂ F₃‖ ≤
        ∑ s ∈ range n, ‖LocalForm.HI r w (Function.update (Zs ρ F₀ F₁ F₂ F₃) (ρ i) (X s))‖ := by
    intro n F₀ F₁ F₂ F₃ g0 g1 g2 g3 i X hX hi
    refine slot_sum_le hr hwa (fun e => ?_) (ρ i) hX hi
    obtain ⟨k, rfl⟩ := ρ.surjective e
    rw [Zs_apply]
    match k with
    | 0 => exact g0
    | 1 => exact g1
    | 2 => exact g2
    | 3 => exact g3
  have upd : ∀ (F₀ F₁ F₂ F₃ X : ℝ → ℂ), LocalForm.HI r w (Function.update (Zs ρ F₀ F₁ F₂ F₃) (ρ 1) X) =
        FF r w ρ F₀ X F₂ F₃ ∧ LocalForm.HI r w (Function.update (Zs ρ F₀ F₁ F₂ F₃) (ρ 2) X) = FF r w ρ F₀ F₁ X F₃ ∧
      LocalForm.HI r w (Function.update (Zs ρ F₀ F₁ F₂ F₃) (ρ 3) X) = FF r w ρ F₀ F₁ F₂ X := by
    intro F₀ F₁ F₂ F₃ X
    have ne : ∀ {i j : Fin 4}, i ≠ j → ρ i ≠ ρ j := fun h h' => h (ρ.injective h')
    refine ⟨?_, ?_, ?_⟩
    · rw [form_eq_FF r w ρ, Function.update_self, Function.update_of_ne (ne (by decide : (0 : Fin 4) ≠ 1)),
        Function.update_of_ne (ne (by decide : (2 : Fin 4) ≠ 1)),
        Function.update_of_ne (ne (by decide : (3 : Fin 4) ≠ 1)), Zs_apply, Zs_apply, Zs_apply]
      first
        | done
        | rfl
    · rw [form_eq_FF r w ρ, Function.update_self, Function.update_of_ne (ne (by decide : (0 : Fin 4) ≠ 2)),
        Function.update_of_ne (ne (by decide : (1 : Fin 4) ≠ 2)),
        Function.update_of_ne (ne (by decide : (3 : Fin 4) ≠ 2)), Zs_apply, Zs_apply, Zs_apply]
      first
        | done
        | rfl
    · rw [form_eq_FF r w ρ, Function.update_self, Function.update_of_ne (ne (by decide : (0 : Fin 4) ≠ 3)),
        Function.update_of_ne (ne (by decide : (1 : Fin 4) ≠ 3)),
        Function.update_of_ne (ne (by decide : (2 : Fin 4) ≠ 3)), Zs_apply, Zs_apply, Zs_apply]
      first
        | done
        | rfl
  have T₁ := term_l2 h₁ c₁ a r
  have T₂ := term_l2 h₂ c₂ a r
  have T₃ := term_l2 h₃ c₃ a r
  -- a triple of terms
  have hthree : ∀ j₁ ∈ range l₁.length, ∀ j₂ ∈ range l₂.length, ∀ j₃ ∈ range l₃.length,
      ‖FF r w ρ G (fun y => c₁ j₁ * (l₁.getD j₁ 0) y) (fun y => c₂ j₂ * (l₂.getD j₂ 0) y)
        fun y => c₃ j₃ * (l₃.getD j₃ 0) y‖ ≤ S := by
    intro j₁ hj₁ j₂ hj₂ j₃ hj₃
    have a1 := LocalFit.getD_mem (Finset.mem_range.1 hj₁)
    have a2 := LocalFit.getD_mem (Finset.mem_range.1 hj₂)
    have a3 := LocalFit.getD_mem (Finset.mem_range.1 hj₃)
    have hp : (l₁.getD j₁ 0, l₂.getD j₂ 0, l₃.getD j₃ 0) ∈ trip l₁ l₂ l₃ :=
      Finset.mem_product.2 ⟨List.mem_toFinset.2 a1, Finset.mem_product.2
        ⟨List.mem_toFinset.2 a2, List.mem_toFinset.2 a3⟩⟩
    refine (triple_le (p := (l₁.getD j₁ 0, l₂.getD j₂ 0, l₃.getD j₃ 0)) hr hc hw ρ hZ hb hG hGb (h₁ _ a1)
      (h₂ _ a2) (h₃ _ a3) (k₁ j₁) (k₂ j₂) (k₃ j₃)).trans ?_
    rw [hS]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun p => trn r a ρ w (tri g H Z p)) (fun p _ => hA p) hp) hZb
  -- sums of bounded terms
  have cnt : ∀ {n : ℕ} {F : ℕ → ℝ} {M : ℝ}, 0 ≤ M → n ≤ Q → (∀ j ∈ range n, F j ≤ M) →
      ∑ j ∈ range n, F j ≤ Q * M := by
    intro n F M hM hn hF
    refine (Finset.sum_le_sum hF).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hM
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have s3 : ∀ j₁ ∈ range l₁.length, ∀ j₂ ∈ range l₂.length,
      ‖FF r w ρ G (fun y => c₁ j₁ * (l₁.getD j₁ 0) y) (fun y => c₂ j₂ * (l₂.getD j₂ 0) y)
        (LocalFit.phys l₃ c₃)‖ ≤ Q * S := by
    intro j₁ hj₁ j₂ hj₂
    refine (slot (n := l₃.length) hG (T₁ j₁) (T₂ j₂) L₃ 3 T₃ ?_).trans (cnt hS0 n₃ fun j₃ hj₃ => ?_)
    · exact (Zs_apply _ _ _ _ _ _).trans rfl
    · exact (le_of_eq (congrArg norm (upd _ _ _ _ _).2.2)).trans (hthree j₁ hj₁ j₂ hj₂ j₃ hj₃)
  have s2 : ∀ j₁ ∈ range l₁.length, ‖FF r w ρ G (fun y => c₁ j₁ * (l₁.getD j₁ 0) y) (LocalFit.phys l₂ c₂)
      (LocalFit.phys l₃ c₃)‖ ≤ Q * (Q * S) := by
    intro j₁ hj₁
    refine (slot (n := l₂.length) hG (T₁ j₁) L₂ L₃ 2 T₂ ?_).trans
      (cnt (mul_nonneg hQ0 hS0) n₂ fun j₂ hj₂ => ?_)
    · exact (Zs_apply _ _ _ _ _ _).trans rfl
    · exact (le_of_eq (congrArg norm (upd _ _ _ _ _).2.1)).trans (s3 j₁ hj₁ j₂ hj₂)
  have s1 : ‖FF r w ρ G (LocalFit.phys l₁ c₁) (LocalFit.phys l₂ c₂) (LocalFit.phys l₃ c₃)‖ ≤
      Q * (Q * (Q * S)) := by
    refine (slot (n := l₁.length) hG L₁ L₂ L₃ 1 T₁ ?_).trans
      (cnt (mul_nonneg hQ0 (mul_nonneg hQ0 hS0)) n₁ fun j₁ hj₁ => ?_)
    · exact (Zs_apply _ _ _ _ _ _).trans rfl
    · exact (le_of_eq (congrArg norm (upd _ _ _ _ _).1)).trans (s2 j₁ hj₁)
  refine s1.trans (le_of_eq ?_)
  rw [hS]
  ring

end Tri

end

end TrilinearHilbert.Manuscript.Bands

/-!
# Proposition 5.8 (p. 38): reduction to the active cell minimum

The setting is one normalized segment root `[a, a + r)` and use intervals which are cells of it.  In every
position `e` the argument `B e` is a combination, with coefficients at most one, of at most `Q` columns; every
column is a multiple, by at most `Z`, of a chart atom of complexity at most `H`; the columns of a cell are
available on its descendants.  In the two high positions `σ 2, σ 3` there is the additional difference `U`.

* `suffix_of_mem`, `cell_uniq` — the cells containing a point form a chain;
* `path_trip` — the triples available along a path;
* `count_cells` — Lemma 5.7 for the use intervals containing a point;
* `minus_four` — "for nonnegative quantities, `min(η, ∑ a_j) ≤ ∑ min(η, a_j)`", with the two-`U` term outside;
* **`prop_5_8`** — the active collection has path multiplicity at most `2 Q³ K (1 + log H + log(1/δ))^K`, and
  the form is bounded by the minima (11) over the active intervals for the three patterns `BBBB`, `BBUB`,
  `BBBU`, up to the inactive error and the term with two `U` arguments.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset
open MeanZero (SK Cells InRoot gs gs_pos gi gi_iff Ro lIdx wd wd_length lIdx_wd cc_iff cc_suffix ca_idx cr_gs wd_inj)
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open Detect (Zs Zs_apply)
open LocalFit (FF form_eq_FF L2 Opp nw ca cr cr_pos CC cls_norm_sq lam_add cc_disj)
open scoped Classical ENNReal

noncomputable section

/-! ### The cells containing a point -/

section Geometry

variable {a r : ℝ}

/-- Two cells containing the same point are nested. -/
theorem suffix_of_mem (hr : 0 < r) {u w : List Bool} {x : ℝ} (hu : x ∈ CC a r u) (hw : x ∈ CC a r w)
    (h : u.length ≤ w.length) : u <:+ w := by
  obtain ⟨v, u', hvu, hl⟩ : ∃ v u' : List Bool, v ++ u' = w ∧ u'.length = u.length := by
    refine ⟨w.take (w.length - u.length), w.drop (w.length - u.length), List.take_append_drop _ _, ?_⟩
    rw [List.length_drop]
    omega
  have h1 : x ∈ CC a r u' := cc_suffix hr (by rw [← hvu]; exact List.suffix_append v u') hw
  have h2 : u' = u := cc_disj hr [] hl (by rw [List.append_nil]; exact h1) (by rw [List.append_nil]; exact hu)
  rw [← h2, ← hvu]
  exact List.suffix_append v u'

variable {κ : Type*} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ}
  {m : ℤ → κ → ℤ}

/-- A use interval is the cell of its word. -/
theorem use_cell (hC : Cells a r N J q A dp m) (hR : InRoot N J dp m) {n : ℤ} (hn : n ∈ N) {k : κ}
    (hk : k ∈ J n) : ca a r (wd (dp n) (m n k)) = A n k ∧ cr r (wd (dp n) (m n k)) = q n := by
  constructor
  · rw [ca_idx, wd_length, lIdx_wd _ (hR n hn k hk).1 (hR n hn k hk).2, hC.pos n hn k hk]
  · rw [cr_gs, wd_length, hC.size n hn]

theorem use_mem (hC : Cells a r N J q A dp m) (hR : InRoot N J dp m) {n : ℤ} (hn : n ∈ N) {k : κ}
    (hk : k ∈ J n) {x : ℝ} (hx : x ∈ Set.Ico (A n k) (A n k + q n)) : x ∈ CC a r (wd (dp n) (m n k)) := by
  obtain ⟨h1, h2⟩ := use_cell hC hR hn hk
  unfold CC
  rw [h1, h2]
  exact hx

/-- At most one use interval of each scale contains a given point. -/
theorem cell_uniq (hr : 0 < r) (hC : Cells a r N J q A dp m) (hR : InRoot N J dp m) {n : ℤ} (hn : n ∈ N)
    {k k' : κ} (hk : k ∈ J n) (hk' : k' ∈ J n) {x : ℝ} (hx : x ∈ Set.Ico (A n k) (A n k + q n))
    (hx' : x ∈ Set.Ico (A n k') (A n k' + q n)) : k = k' := by
  have h1 := (cc_iff hr _ x).1 (use_mem hC hR hn hk hx)
  have h2 := (cc_iff hr _ x).1 (use_mem hC hR hn hk' hx')
  rw [wd_length, lIdx_wd _ (hR n hn k hk).1 (hR n hn k hk).2] at h1
  rw [wd_length, lIdx_wd _ (hR n hn k' hk').1 (hR n hn k' hk').2] at h2
  refine (wd_inj hr hC hR hn hn hk hk' ?_).2
  rw [← h1, ← h2]

/-! ### The columns -/

/-- The columns of the basic arguments in the four positions. -/
structure Side (g H Q : ℕ) (Z : ℝ) (LL : Fin 4 → List Bool → List (ℝ → ℂ)) : Prop where
  sub : ∀ e b u, LL e u ⊆ LL e (b :: u)
  len : ∀ e u, (LL e u).length ≤ Q
  nice : ∀ e u, ∀ ψ ∈ LL e u, Nice g H Z ψ

theorem Side.mono {g H Q : ℕ} {Z : ℝ} {LL : Fin 4 → List Bool → List (ℝ → ℂ)} (hS : Side g H Q Z LL)
    (e : Fin 4) {u : List Bool} : ∀ {w : List Bool}, u <:+ w → LL e u ⊆ LL e w
  | [], h => by
    obtain rfl := List.suffix_nil.1 h
    exact fun _ hx => hx
  | b :: w, h => by
    rcases List.suffix_cons_iff.1 h with rfl | h1
    · exact fun _ hx => hx
    · exact fun ψ hψ => hS.sub e b w (hS.mono e h1 hψ)

/-- The triples available on a cell in the positions `ρ 1, ρ 2, ρ 3`. -/
def avt (LL : Fin 4 → List Bool → List (ℝ → ℂ)) (ρ : Equiv.Perm (Fin 4)) (u : List Bool) :
    Finset ((ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ)) := trip (LL (ρ 1) u) (LL (ρ 2) u) (LL (ρ 3) u)

theorem avt_mono {g H Q : ℕ} {Z : ℝ} {LL : Fin 4 → List Bool → List (ℝ → ℂ)} (hS : Side g H Q Z LL)
    (ρ : Equiv.Perm (Fin 4)) {u w : List Bool} (h : u <:+ w) : avt LL ρ u ⊆ avt LL ρ w := by
  intro p hp
  obtain ⟨h1, h23⟩ := Finset.mem_product.1 hp
  obtain ⟨h2, h3⟩ := Finset.mem_product.1 h23
  exact Finset.mem_product.2 ⟨List.mem_toFinset.2 (hS.mono _ h (List.mem_toFinset.1 h1)),
    Finset.mem_product.2 ⟨List.mem_toFinset.2 (hS.mono _ h (List.mem_toFinset.1 h2)),
      List.mem_toFinset.2 (hS.mono _ h (List.mem_toFinset.1 h3))⟩⟩

/-- **The triples along a path**: they are all available on the deepest cell. -/
theorem path_trip (hr : 0 < r) (hC : Cells a r N J q A dp m) (hR : InRoot N J dp m) {g H Q : ℕ} {Z : ℝ}
    {LL : Fin 4 → List Bool → List (ℝ → ℂ)} (hS : Side g H Q Z LL) (ρ : Equiv.Perm (Fin 4)) (x : ℝ) :
    ∃ P : Finset ((ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ)), (P.card : ℝ) ≤ (Q : ℝ) ^ 3 ∧
      ∀ i ∈ N.sigma fun n => J n, x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) →
        avt LL ρ (wd (dp i.1) (m i.1 i.2)) ⊆ P := by
  obtain ⟨S, hSd⟩ : ∃ S, S = (N.sigma fun n => J n).filter
    fun i => x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) := ⟨_, rfl⟩
  by_cases hne : S.Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image S (fun i => dp i.1) hne
    refine ⟨avt LL ρ (wd (dp i₀.1) (m i₀.1 i₀.2)), ?_, fun i hi hx => avt_mono hS ρ ?_⟩
    · exact_mod_cast trip_card (hS.len _ _) (hS.len _ _) (hS.len _ _)
    · have hiS : i ∈ S := by
        rw [hSd]
        exact Finset.mem_filter.2 ⟨hi, hx⟩
      rw [hSd] at hi₀
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi₀
      obtain ⟨a1, a2⟩ := Finset.mem_sigma.1 h1
      obtain ⟨b1, b2⟩ := Finset.mem_sigma.1 hi
      refine suffix_of_mem hr (use_mem hC hR b1 b2 hx) (use_mem hC hR a1 a2 h2) ?_
      rw [wd_length, wd_length]
      exact hmax i hiS
  · refine ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; positivity, fun i hi hx => absurd ⟨i, ?_⟩ hne⟩
    rw [hSd]
    exact Finset.mem_filter.2 ⟨hi, hx⟩

/-- **Lemma 5.7 for the use intervals containing a point.** -/
theorem count_cells {g : ℕ} (hg : 5 ≤ g) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) : ∃ K : ℕ,
    ∀ {κ : Type*} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ}
      {m : ℤ → κ → ℤ} {a r : ℝ} {H Q : ℕ} {Z : ℝ}, 2 ≤ H → 0 < r → Cells a r N J q A dp m → InRoot N J dp m →
      (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) → ∀ {LL : Fin 4 → List Bool → List (ℝ → ℂ)},
      Side g H Q Z LL → ∀ {kr : ℤ → κ → ℝ → ℝ → ℂ}, (∀ n k, SK (A n k) (q n) c D (kr n k)) →
      ∀ (ρ : Equiv.Perm (Fin 4)) (x : ℝ) (p : (ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ)) {y : ℝ}, 0 < y → y ≤ 1 →
        (((N.sigma fun n => J n).filter fun i => (x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧
          p ∈ avt LL ρ (wd (dp i.1) (m i.1 i.2))) ∧
            y < trn (q i.1) (A i.1 i.2) ρ (kr i.1 i.2) (tri g H Z p)).card : ℝ) ≤
          K * (1 + Real.log H + Real.log (1 / y)) ^ K := by
  obtain ⟨K, hK⟩ := lemma_5_7_count hg hc hD
  refine ⟨K, ?_⟩
  intro κ N J q A dp m a r H Q Z hH hr hC hR hq0 hq LL hS kr hkr ρ x p y hy hy1
  obtain ⟨S, hSd⟩ : ∃ S, S = (N.sigma fun n => J n).filter
    fun i => (x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧ p ∈ avt LL ρ (wd (dp i.1) (m i.1 i.2))) ∧
      y < trn (q i.1) (A i.1 i.2) ρ (kr i.1 i.2) (tri g H Z p) := ⟨_, rfl⟩
  rw [← hSd]
  have hlog : 0 ≤ Real.log (1 / y) := Real.log_nonneg ((one_le_div hy).2 hy1)
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have hmem : ∀ i ∈ S, (i.1 ∈ N ∧ i.2 ∈ J i.1) ∧ (x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧
      p ∈ avt LL ρ (wd (dp i.1) (m i.1 i.2))) ∧
        y < trn (q i.1) (A i.1 i.2) ρ (kr i.1 i.2) (tri g H Z p) := by
    intro i hi
    rw [hSd] at hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    exact ⟨Finset.mem_sigma.1 h1, h2⟩
  by_cases hne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (by linarith) K)
  obtain ⟨i₀, hi₀⟩ := hne
  -- the atoms
  have hatom : ∀ k, tri g H Z p k ∈ ACol g H := by
    obtain ⟨_, ⟨_, hp⟩, _⟩ := hmem i₀ hi₀
    obtain ⟨h1, h23⟩ := Finset.mem_product.1 hp
    obtain ⟨h2, h3⟩ := Finset.mem_product.1 h23
    intro k
    match k with
    | 0 => exact (nz_spec (hS.nice _ _ _ (List.mem_toFinset.1 h1))).1
    | 1 => exact (nz_spec (hS.nice _ _ _ (List.mem_toFinset.1 h2))).1
    | 2 => exact (nz_spec (hS.nice _ _ _ (List.mem_toFinset.1 h3))).1
  -- the interval of each scale
  obtain ⟨kk, hkk⟩ : ∃ kk : ℤ → κ, ∀ n, (∃ k ∈ J n, x ∈ Set.Ico (A n k) (A n k + q n)) →
      kk n ∈ J n ∧ x ∈ Set.Ico (A n (kk n)) (A n (kk n) + q n) := by
    have h : ∀ n, ∃ k₀ : κ, (∃ k ∈ J n, x ∈ Set.Ico (A n k) (A n k + q n)) →
        k₀ ∈ J n ∧ x ∈ Set.Ico (A n k₀) (A n k₀ + q n) := by
      intro n
      by_cases h1 : ∃ k ∈ J n, x ∈ Set.Ico (A n k) (A n k + q n)
      · obtain ⟨k, h2, h3⟩ := h1
        exact ⟨k, fun _ => ⟨h2, h3⟩⟩
      · exact ⟨i₀.2, fun h2 => absurd h2 h1⟩
    choose kk hkk using h
    exact ⟨kk, hkk⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = N.filter fun n => ∃ k ∈ J n, x ∈ Set.Ico (A n k) (A n k + q n) := ⟨_, rfl⟩
  have hN'm : ∀ n ∈ N', n ∈ N ∧ kk n ∈ J n ∧ x ∈ Set.Ico (A n (kk n)) (A n (kk n) + q n) := by
    intro n hn
    rw [hN'] at hn
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
    exact ⟨h1, hkk n h2⟩
  have hcnt := hK hH ρ hatom x hq0 hq N' (a := fun n => A n (kk n)) (w := fun n => kr n (kk n))
    (fun n hn => (hN'm n hn).2.2) (fun n _ => hkr n (kk n)) hy hy1
  have e : pb K (Real.log H + Real.log (1 / y)) = K * (1 + Real.log H + Real.log (1 / y)) ^ K := by
    unfold pb
    rw [add_assoc]
  rw [← e]
  refine le_trans (Nat.cast_le.2 ?_) hcnt
  have hkeq : ∀ i ∈ S, i.2 = kk i.1 := by
    intro i hi
    obtain ⟨⟨h1, h2⟩, ⟨h3, _⟩, _⟩ := hmem i hi
    obtain ⟨h4, h5⟩ := hkk i.1 ⟨i.2, h2, h3⟩
    exact cell_uniq hr hC hR h1 h2 h4 h3 h5
  refine Finset.card_le_card_of_injOn (fun i => i.1) (fun i hi => ?_) fun i hi i' hi' h => ?_
  · obtain ⟨⟨h1, h2⟩, ⟨h3, _⟩, h4⟩ := hmem i hi
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, ?_⟩)
    · rw [hN']
      exact Finset.mem_filter.2 ⟨h1, i.2, h2, h3⟩
    · show y < trn (q i.1) x ρ (kr i.1 (kk i.1)) (tri g H Z p)
      rw [← hkeq i hi, trn_shift (hq0 i.1) x (A i.1 i.2)]
      exact h4
  · have h1 := hkeq i hi
    have h2 := hkeq i' hi'
    have h3 : i.1 = i'.1 := h
    obtain ⟨n, k⟩ := i
    obtain ⟨n', k'⟩ := i'
    have h4 : n = n' := h3
    subst h4
    have h5 : k = k' := h1.trans h2.symm
    rw [h5]

end Geometry

/-! ### Minima -/

theorem minus_four {η y a₁ a₂ a₃ u : ℝ} (hη : 0 ≤ η) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (hu : 0 ≤ u)
    (hy : y ≤ η) (h : y ≤ a₁ + a₂ + a₃ + u) : y ≤ min η a₁ + min η a₂ + min η a₃ + u := by
  have m1 := le_min hη h1
  have m2 := le_min hη h2
  have m3 := le_min hη h3
  rcases le_total η a₁ with k1 | k1
  · rw [min_eq_left k1]
    linarith
  · rcases le_total η a₂ with k2 | k2
    · rw [min_eq_left k2]
      linarith
    · rcases le_total η a₃ with k3 | k3
      · rw [min_eq_left k3]
        linarith
      · rw [min_eq_right k1, min_eq_right k2, min_eq_right k3]
        linarith

/-- The number of elements of a filtered set does not depend on the decision procedure. -/
theorem card_inst {ι : Type*} {s : Finset ι} {p : ι → Prop} (i₁ i₂ : DecidablePred p) {B : ℝ}
    (h : ((@Finset.filter ι p i₁ s).card : ℝ) ≤ B) : ((@Finset.filter ι p i₂ s).card : ℝ) ≤ B := by
  have e : i₁ = i₂ := Subsingleton.elim _ _
  subst e
  exact h

/-! ### Permuted slots -/

/-- The order with the slot `σ 3` free. -/
def r3 : Equiv.Perm (Fin 4) := ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by intro x; fin_cases x <;> rfl,
  by intro x; fin_cases x <;> rfl⟩

/-- The order with the slot `σ 2` free. -/
def r2 : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by intro x; fin_cases x <;> rfl,
  by intro x; fin_cases x <;> rfl⟩

theorem FF_r3 (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (P Q u v : ℝ → ℂ) :
    FF r w σ P Q u v = FF r w (r3.trans σ) v P Q u := by
  have h := form_eq_FF r w (r3.trans σ) (Zs σ P Q u v)
  have e0 : Zs σ P Q u v ((r3.trans σ) 0) = v := Zs_apply σ P Q u v 3
  have e1 : Zs σ P Q u v ((r3.trans σ) 1) = P := Zs_apply σ P Q u v 0
  have e2 : Zs σ P Q u v ((r3.trans σ) 2) = Q := Zs_apply σ P Q u v 1
  have e3 : Zs σ P Q u v ((r3.trans σ) 3) = u := Zs_apply σ P Q u v 2
  rw [e0, e1, e2, e3] at h
  exact h

theorem FF_r2 (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (P Q u v : ℝ → ℂ) :
    FF r w σ P Q u v = FF r w (r2.trans σ) u P Q v := by
  have h := form_eq_FF r w (r2.trans σ) (Zs σ P Q u v)
  have e0 : Zs σ P Q u v ((r2.trans σ) 0) = u := Zs_apply σ P Q u v 2
  have e1 : Zs σ P Q u v ((r2.trans σ) 1) = P := Zs_apply σ P Q u v 0
  have e2 : Zs σ P Q u v ((r2.trans σ) 2) = Q := Zs_apply σ P Q u v 1
  have e3 : Zs σ P Q u v ((r2.trans σ) 3) = v := Zs_apply σ P Q u v 3
  rw [e0, e1, e2, e3] at h
  exact h

/-- Additivity in the last slot. -/
theorem FF_add3 {a r D₀ : ℝ} {w : ℝ → ℝ → ℂ} (hr : 0 < r) (hw : Admissible a r D₀ w)
    (σ : Equiv.Perm (Fin 4)) {P Q u v v' : ℝ → ℂ} (hP : L2 a r P) (hQ : L2 a r Q) (hu : L2 a r u)
    (hv : L2 a r v) (hv' : L2 a r v') :
    FF r w σ P Q u (fun y => v y + v' y) = FF r w σ P Q u v + FF r w σ P Q u v' := by
  rw [FF_r3 r w σ P Q u fun y => v y + v' y, FF_r3 r w σ P Q u v, FF_r3 r w σ P Q u v']
  have hz : ∀ e, L2 a r (Zs (r3.trans σ) v P Q u e) := by
    intro e
    obtain ⟨k, rfl⟩ := (r3.trans σ).surjective e
    rw [Zs_apply]
    match k with
    | 0 => exact hv
    | 1 => exact hP
    | 2 => exact hQ
    | 3 => exact hu
  have h := lam_add hr hw hz ((r3.trans σ) 0) hv hv'
  rw [LocalFit.update_eq_FF, LocalFit.update_eq_FF, LocalFit.update_eq_FF, Zs_apply, Zs_apply, Zs_apply] at h
  exact h

/-- Additivity in the third slot. -/
theorem FF_add2 {a r D₀ : ℝ} {w : ℝ → ℝ → ℂ} (hr : 0 < r) (hw : Admissible a r D₀ w)
    (σ : Equiv.Perm (Fin 4)) {P Q u u' v : ℝ → ℂ} (hP : L2 a r P) (hQ : L2 a r Q) (hu : L2 a r u)
    (hu' : L2 a r u') (hv : L2 a r v) :
    FF r w σ P Q (fun y => u y + u' y) v = FF r w σ P Q u v + FF r w σ P Q u' v := by
  rw [FF_r2 r w σ P Q (fun y => u y + u' y) v, FF_r2 r w σ P Q u v, FF_r2 r w σ P Q u' v]
  have hz : ∀ e, L2 a r (Zs (r2.trans σ) u P Q v e) := by
    intro e
    obtain ⟨k, rfl⟩ := (r2.trans σ).surjective e
    rw [Zs_apply]
    match k with
    | 0 => exact hu
    | 1 => exact hP
    | 2 => exact hQ
    | 3 => exact hv
  have h := lam_add hr hw hz ((r2.trans σ) 0) hu hu'
  rw [LocalFit.update_eq_FF, LocalFit.update_eq_FF, LocalFit.update_eq_FF, Zs_apply, Zs_apply, Zs_apply] at h
  exact h

/-! ### The proposition -/

/-- An interval is active if a triple of available columns, in the positions complementary to `σ 3` or to
`σ 2`, has transposed norm above `δ`. -/
def Act (g H : ℕ) (Z δ : ℝ) (LL : Fin 4 → List Bool → List (ℝ → ℂ)) (σ : Equiv.Perm (Fin 4)) (r a : ℝ)
    (w : ℝ → ℝ → ℂ) (u : List Bool) : Prop :=
  (∃ p ∈ avt LL (r3.trans σ) u, δ < trn r a (r3.trans σ) w (tri g H Z p)) ∨
    ∃ p ∈ avt LL (r2.trans σ) u, δ < trn r a (r2.trans σ) w (tri g H Z p)

/-- **Proposition 5.8 (Reduction to the active cell minimum).**  `δ` is the threshold `D_base^{-C'}`; `b` bounds
the normalized sizes of the arguments, `η` is the pair estimate for the two low arguments, and `E` the
rolling square estimate for the differences `U`. -/
theorem prop_5_8 {g : ℕ} (hg : 5 ≤ g) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) : ∃ (K : ℕ) (C₁ : ℝ), 0 ≤ C₁ ∧
    ∀ {κ : Type*} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ}
      {m : ℤ → κ → ℤ} {a r : ℝ} {H Q : ℕ} {Z b : ℝ}, 2 ≤ H → 0 ≤ Z → 0 < b → 0 < r → Cells a r N J q A dp m →
      InRoot N J dp m → (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      -- the basic arguments and the differences
      ∀ {LL : Fin 4 → List Bool → List (ℝ → ℂ)}, Side g H Q Z LL →
      ∀ {co : Fin 4 → List Bool → ℕ → ℂ}, (∀ e u j, ‖co e u j‖ ≤ 1) → ∀ {U₂ U₃ : List Bool → ℝ → ℂ},
      -- the kernels
      ∀ {D₀ : ℝ} {kr : ℤ → κ → ℝ → ℝ → ℂ}, (∀ n k, SK (A n k) (q n) c D (kr n k)) →
      (∀ n k, Admissible (A n k) (q n) D₀ (kr n k)) →
      ∀ (σ : Equiv.Perm (Fin 4)),
      (∀ n ∈ N, ∀ k ∈ J n, L2 (A n k) (q n) (U₂ (wd (dp n) (m n k))) ∧
        L2 (A n k) (q n) (U₃ (wd (dp n) (m n k)))) →
      (∀ n ∈ N, ∀ k ∈ J n, ∀ e, ncl (A n k) (q n)
        (LocalFit.phys (LL e (wd (dp n) (m n k))) (co e (wd (dp n) (m n k)))) ≤ b) →
      (∀ n ∈ N, ∀ k ∈ J n, ncl (A n k) (q n) (U₂ (wd (dp n) (m n k))) ≤ b ∧
        ncl (A n k) (q n) (U₃ (wd (dp n) (m n k))) ≤ b) →
      ∀ {η E : ℝ}, 0 ≤ η →
      -- the pair estimate for the two low arguments
      (∀ n ∈ N, ∀ k ∈ J n, ∀ {u v : ℝ → ℂ}, Opp (A n k) (q n) D₀ (kr n k) u v →
        ‖FF (q n) (kr n k) σ (LocalFit.phys (LL (σ 0) (wd (dp n) (m n k))) (co (σ 0) (wd (dp n) (m n k))))
          (LocalFit.phys (LL (σ 1) (wd (dp n) (m n k))) (co (σ 1) (wd (dp n) (m n k)))) u v‖ ≤ η) →
      -- the rolling square estimates
      ∑ n ∈ N, ∑ k ∈ J n, q n * ncl (A n k) (q n) (U₂ (wd (dp n) (m n k))) ^ 2 ≤ E →
      ∑ n ∈ N, ∑ k ∈ J n, q n * ncl (A n k) (q n) (U₃ (wd (dp n) (m n k))) ^ 2 ≤ E →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        -- (10)
        (∀ x ∈ Set.Ico a (a + r), (((N.sigma fun n => J n).filter fun i =>
          x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧
            Act g H Z δ LL σ (q i.1) (A i.1 i.2) (kr i.1 i.2) (wd (dp i.1) (m i.1 i.2))).card : ℝ) ≤
          2 * ((Q : ℝ) ^ 3 * (K * (1 + Real.log H + Real.log (1 / δ)) ^ K))) ∧
        -- (11)
        ∑ n ∈ N, ∑ k ∈ J n, q n * ‖FF (q n) (kr n k) σ
            (LocalFit.phys (LL (σ 0) (wd (dp n) (m n k))) (co (σ 0) (wd (dp n) (m n k))))
            (LocalFit.phys (LL (σ 1) (wd (dp n) (m n k))) (co (σ 1) (wd (dp n) (m n k))))
            (fun y => LocalFit.phys (LL (σ 2) (wd (dp n) (m n k))) (co (σ 2) (wd (dp n) (m n k))) y +
              U₂ (wd (dp n) (m n k)) y)
            (fun y => LocalFit.phys (LL (σ 3) (wd (dp n) (m n k))) (co (σ 3) (wd (dp n) (m n k))) y +
              U₃ (wd (dp n) (m n k)) y)‖ ≤
          ∑ i ∈ (N.sigma fun n => J n).filter (fun i =>
              Act g H Z δ LL σ (q i.1) (A i.1 i.2) (kr i.1 i.2) (wd (dp i.1) (m i.1 i.2))),
            q i.1 * (min (4 * b ^ 2 * η) ‖FF (q i.1) (kr i.1 i.2) σ
                (LocalFit.phys (LL (σ 0) (wd (dp i.1) (m i.1 i.2))) (co (σ 0) (wd (dp i.1) (m i.1 i.2))))
                (LocalFit.phys (LL (σ 1) (wd (dp i.1) (m i.1 i.2))) (co (σ 1) (wd (dp i.1) (m i.1 i.2))))
                (LocalFit.phys (LL (σ 2) (wd (dp i.1) (m i.1 i.2))) (co (σ 2) (wd (dp i.1) (m i.1 i.2))))
                (LocalFit.phys (LL (σ 3) (wd (dp i.1) (m i.1 i.2))) (co (σ 3) (wd (dp i.1) (m i.1 i.2))))‖ +
              min (4 * b ^ 2 * η) ‖FF (q i.1) (kr i.1 i.2) σ
                (LocalFit.phys (LL (σ 0) (wd (dp i.1) (m i.1 i.2))) (co (σ 0) (wd (dp i.1) (m i.1 i.2))))
                (LocalFit.phys (LL (σ 1) (wd (dp i.1) (m i.1 i.2))) (co (σ 1) (wd (dp i.1) (m i.1 i.2))))
                (U₂ (wd (dp i.1) (m i.1 i.2)))
                (LocalFit.phys (LL (σ 3) (wd (dp i.1) (m i.1 i.2))) (co (σ 3) (wd (dp i.1) (m i.1 i.2))))‖ +
              min (4 * b ^ 2 * η) ‖FF (q i.1) (kr i.1 i.2) σ
                (LocalFit.phys (LL (σ 0) (wd (dp i.1) (m i.1 i.2))) (co (σ 0) (wd (dp i.1) (m i.1 i.2))))
                (LocalFit.phys (LL (σ 1) (wd (dp i.1) (m i.1 i.2))) (co (σ 1) (wd (dp i.1) (m i.1 i.2))))
                (LocalFit.phys (LL (σ 2) (wd (dp i.1) (m i.1 i.2))) (co (σ 2) (wd (dp i.1) (m i.1 i.2))))
                (U₃ (wd (dp i.1) (m i.1 i.2)))‖) +
            C₁ * ((Q : ℝ) ^ 6 * (Z ^ 3 * b) * (δ * (1 + Real.log H + Real.log (1 / δ)) ^ K)) * r +
              2 * (η * E) := by
  obtain ⟨K, hK⟩ := count_cells hg hc hD
  refine ⟨K, 3 * (bandC K * K), mul_nonneg (by norm_num) (mul_nonneg (bandC_nonneg K) (Nat.cast_nonneg K)), ?_⟩
  intro κ N J q A dp m a r H Q Z b hH hZ hb hr hC hR hq0 hq LL hS co hco U₂ U₃ D₀ kr hkr hadm σ hUl hBb hUb η E
    hη hpair hE₂ hE₃ δ hδ hδ1
  obtain ⟨S, hSd⟩ : ∃ S, S = N.sigma fun n => J n := ⟨_, rfl⟩
  have hSm : ∀ i ∈ S, i.1 ∈ N ∧ i.2 ∈ J i.1 := by
    intro i hi
    rw [hSd] at hi
    exact Finset.mem_sigma.1 hi
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨u, hu⟩ : ∃ u : (Σ _ : ℤ, κ) → List Bool, u = fun i => wd (dp i.1) (m i.1 i.2) := ⟨_, rfl⟩
  -- the data for one choice of the free slot
  have hpath : ∀ ρ : Equiv.Perm (Fin 4), ∀ x ∈ Set.Ico a (a + r), ∃ P : Finset ((ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ)),
      (P.card : ℝ) ≤ (Q : ℝ) ^ 3 ∧ ∀ i ∈ S, x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) →
        avt LL ρ (u i) ⊆ P := by
    intro ρ x _
    rw [hSd, hu]
    exact path_trip hr hC hR hS ρ x
  have hcount : ∀ ρ : Equiv.Perm (Fin 4), ∀ x ∈ Set.Ico a (a + r), ∀ p, ∀ y : ℝ, 0 < y → y ≤ 1 →
      ((S.filter fun i => (x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧ p ∈ avt LL ρ (u i)) ∧
        y < trn (q i.1) (A i.1 i.2) ρ (kr i.1 i.2) (tri g H Z p)).card : ℝ) ≤
          K * (1 + Real.log H + Real.log (1 / y)) ^ K := by
    intro ρ x _ p y hy hy1
    rw [hSd, hu]
    exact hK hH hr hC hR hq0 hq hS hkr ρ x p hy hy1
  have hsub : ∀ i ∈ S, Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ⊆ Set.Ico a (a + r) := by
    intro i hi x hx
    obtain ⟨h1, h2⟩ := hSm i hi
    exact MeanZero.cc_sub_root hr _ (use_mem hC hR h1 h2 hx)
  have hr0 : ∀ i ∈ S, 0 ≤ q i.1 := fun i _ => (hq0 i.1).le
  obtain ⟨AA, hAA⟩ : ∃ AA : Equiv.Perm (Fin 4) → (Σ _ : ℤ, κ) → Prop, AA = fun ρ i =>
      Active (fun i => avt LL ρ (u i)) (fun p i => trn (q i.1) (A i.1 i.2) ρ (kr i.1 i.2) (tri g H Z p)) δ i :=
    ⟨_, rfl⟩
  have hAct : ∀ i, Act g H Z δ LL σ (q i.1) (A i.1 i.2) (kr i.1 i.2) (wd (dp i.1) (m i.1 i.2)) ↔
      AA (r3.trans σ) i ∨ AA (r2.trans σ) i := by
    intro i
    rw [hAA, hu]
    exact Iff.rfl
  constructor
  · -- the multiplicity
    intro x hx
    have h1 := fun ρ : Equiv.Perm (Fin 4) => active_mult (S := S) (a := fun i => A i.1 i.2) (r := fun i => q i.1)
      (av := fun i => avt LL ρ (u i))
      (A := fun p i => trn (q i.1) (A i.1 i.2) ρ (kr i.1 i.2) (tri g H Z p)) hδ hδ1 hK0 hlogH (hpath ρ)
      (fun x hx p y hy hy1 => card_inst _ _ (hcount ρ x hx p y hy hy1)) hx
    have h2 : (S.filter fun i => x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧
        Act g H Z δ LL σ (q i.1) (A i.1 i.2) (kr i.1 i.2) (wd (dp i.1) (m i.1 i.2))) ⊆
        (S.filter fun i => x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧ AA (r3.trans σ) i) ∪
          S.filter fun i => x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧ AA (r2.trans σ) i := by
      intro i hi
      obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.1 hi
      rcases (hAct i).1 g3 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨g1, g2, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨g1, g2, h⟩)
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    have h4 : ((S.filter fun i => x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧
        Act g H Z δ LL σ (q i.1) (A i.1 i.2) (kr i.1 i.2) (wd (dp i.1) (m i.1 i.2))).card : ℝ) ≤
        ((S.filter fun i => x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧ AA (r3.trans σ) i).card : ℝ) +
          (S.filter fun i => x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ∧ AA (r2.trans σ) i).card := by
      exact_mod_cast h3
    have h5 := h1 (r3.trans σ)
    have h6 := h1 (r2.trans σ)
    rw [hAA] at h4
    rw [← hSd]
    refine h4.trans ((add_le_add h5 h6).trans (le_of_eq ?_))
    ring
  -- the forms of the patterns
  obtain ⟨BB, hBB⟩ : ∃ BB : Fin 4 → (Σ _ : ℤ, κ) → ℝ → ℂ, BB = fun e i => LocalFit.phys (LL e (u i)) (co e (u i)) :=
    ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f : (Σ _ : ℤ, κ) → ℝ, f = fun i =>
    ‖FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (BB (σ 2) i) (BB (σ 3) i)‖ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : (Σ _ : ℤ, κ) → ℝ, f = fun i =>
    ‖FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (U₂ (u i)) (BB (σ 3) i)‖ := ⟨_, rfl⟩
  obtain ⟨f₃, hf₃⟩ : ∃ f : (Σ _ : ℤ, κ) → ℝ, f = fun i =>
    ‖FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (BB (σ 2) i) (U₃ (u i))‖ := ⟨_, rfl⟩
  obtain ⟨f₄, hf₄⟩ : ∃ f : (Σ _ : ℤ, κ) → ℝ, f = fun i =>
    ‖FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (U₂ (u i)) (U₃ (u i))‖ := ⟨_, rfl⟩
  obtain ⟨f₀, hf₀⟩ : ∃ f : (Σ _ : ℤ, κ) → ℝ, f = fun i =>
    ‖FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (fun y => BB (σ 2) i y + U₂ (u i) y)
      (fun y => BB (σ 3) i y + U₃ (u i) y)‖ := ⟨_, rfl⟩
  have p1 : ∀ i, 0 ≤ f₁ i := fun i => by rw [hf₁]; exact norm_nonneg _
  have p2 : ∀ i, 0 ≤ f₂ i := fun i => by rw [hf₂]; exact norm_nonneg _
  have p3 : ∀ i, 0 ≤ f₃ i := fun i => by rw [hf₃]; exact norm_nonneg _
  have p4 : ∀ i, 0 ≤ f₄ i := fun i => by rw [hf₄]; exact norm_nonneg _
  have lB : ∀ e i, L2 (A i.1 i.2) (q i.1) (BB e i) := fun e i => by
    rw [hBB]
    exact phys_l2 (hS.nice e (u i)) _ _ _
  have lU : ∀ i ∈ S, L2 (A i.1 i.2) (q i.1) (U₂ (u i)) ∧ L2 (A i.1 i.2) (q i.1) (U₃ (u i)) := fun i hi => by
    rw [hu]
    exact hUl i.1 (hSm i hi).1 i.2 (hSm i hi).2
  have nB : ∀ i ∈ S, ∀ e, ncl (A i.1 i.2) (q i.1) (BB e i) ≤ b := fun i hi e => by
    rw [hBB, hu]
    exact hBb i.1 (hSm i hi).1 i.2 (hSm i hi).2 e
  have nU : ∀ i ∈ S, ncl (A i.1 i.2) (q i.1) (U₂ (u i)) ≤ b ∧ ncl (A i.1 i.2) (q i.1) (U₃ (u i)) ≤ b :=
    fun i hi => by
      rw [hu]
      exact hUb i.1 (hSm i hi).1 i.2 (hSm i hi).2
  have hpr : ∀ i ∈ S, ∀ {v v' : ℝ → ℂ}, Opp (A i.1 i.2) (q i.1) D₀ (kr i.1 i.2) v v' →
      ‖FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) v v'‖ ≤ η := fun i hi {v v'} hO => by
    rw [hBB, hu]
    exact hpair i.1 (hSm i hi).1 i.2 (hSm i hi).2 hO
  -- multilinearity
  have hfour : ∀ i ∈ S, f₀ i ≤ f₁ i + f₂ i + f₃ i + f₄ i := by
    intro i hi
    obtain ⟨l2, l3⟩ := lU i hi
    have hq' := hq0 i.1
    have ha := hadm i.1 i.2
    have e : FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (fun y => BB (σ 2) i y + U₂ (u i) y)
        (fun y => BB (σ 3) i y + U₃ (u i) y) =
        FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (BB (σ 2) i) (BB (σ 3) i) +
          FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (U₂ (u i)) (BB (σ 3) i) +
          FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (BB (σ 2) i) (U₃ (u i)) +
          FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (U₂ (u i)) (U₃ (u i)) := by
      rw [FF_add3 hq' ha σ (lB (σ 0) i) (lB (σ 1) i) ((lB (σ 2) i).add l2) (lB (σ 3) i) l3,
        FF_add2 hq' ha σ (lB (σ 0) i) (lB (σ 1) i) (lB (σ 2) i) l2 (lB (σ 3) i),
        FF_add2 hq' ha σ (lB (σ 0) i) (lB (σ 1) i) (lB (σ 2) i) l2 l3]
      ring
    rw [hf₀, hf₁, hf₂, hf₃, hf₄]
    show ‖FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (fun y => BB (σ 2) i y + U₂ (u i) y)
        (fun y => BB (σ 3) i y + U₃ (u i) y)‖ ≤ _
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) _)
  -- the whole form
  have nadd : ∀ i ∈ S, ∀ {v v' : ℝ → ℂ}, L2 (A i.1 i.2) (q i.1) v → L2 (A i.1 i.2) (q i.1) v' →
      ncl (A i.1 i.2) (q i.1) v ≤ b → ncl (A i.1 i.2) (q i.1) v' ≤ b →
      ncl (A i.1 i.2) (q i.1) (fun y => v y + v' y) ≤ 2 * b := by
    intro i _ v v' h1 h2 h3 h4
    have h5 : MemLp (fun y => nrm (A i.1 i.2) (q i.1) v y + nrm (A i.1 i.2) (q i.1) v' y) 2 ν0 := h1.2.add h2.2
    have e : LocalFit.cls (nrm (A i.1 i.2) (q i.1) fun y => v y + v' y) =
        LocalFit.cls (nrm (A i.1 i.2) (q i.1) v) + LocalFit.cls (nrm (A i.1 i.2) (q i.1) v') := by
      rw [LocalFit.cls_eq h1.2, LocalFit.cls_eq h2.2]
      exact (LocalFit.cls_eq h5).trans (MemLp.toLp_add h1.2 h2.2)
    show ‖LocalFit.cls (nrm (A i.1 i.2) (q i.1) fun y => v y + v' y)‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h3' : ‖LocalFit.cls (nrm (A i.1 i.2) (q i.1) v)‖ ≤ b := h3
    have h4' : ‖LocalFit.cls (nrm (A i.1 i.2) (q i.1) v')‖ ≤ b := h4
    linarith
  have hwhole : ∀ i ∈ S, f₀ i ≤ 4 * b ^ 2 * η := by
    intro i hi
    obtain ⟨l2, l3⟩ := lU i hi
    obtain ⟨n2, n3⟩ := nU i hi
    have h2b : 0 < 2 * b := by linarith
    have h := opp_le (hq0 i.1) (hadm i.1 i.2) (hpr i hi) ((lB (σ 2) i).add l2) ((lB (σ 3) i).add l3) h2b h2b
      (nadd i hi (lB (σ 2) i) l2 (nB i hi _) n2) (nadd i hi (lB (σ 3) i) l3 (nB i hi _) n3)
    rw [hf₀]
    refine h.trans (le_of_eq ?_)
    ring
  have hη' : 0 ≤ 4 * b ^ 2 * η := by positivity
  -- the term with two `U` arguments
  have hUU : ∑ i ∈ S, q i.1 * f₄ i ≤ 2 * (η * E) := by
    have h1 : ∀ i ∈ S, q i.1 * f₄ i ≤ η * (q i.1 * ncl (A i.1 i.2) (q i.1) (U₂ (u i)) ^ 2) +
        η * (q i.1 * ncl (A i.1 i.2) (q i.1) (U₃ (u i)) ^ 2) := by
      intro i hi
      obtain ⟨l2, l3⟩ := lU i hi
      have h := mul_le_mul_of_nonneg_left (opp_sq (hq0 i.1) (hadm i.1 i.2) hη (hpr i hi) l2 l3) (hq0 i.1).le
      rw [hf₄]
      refine h.trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have e2 : ∑ i ∈ S, q i.1 * ncl (A i.1 i.2) (q i.1) (U₂ (u i)) ^ 2 ≤ E := by
      rw [hSd, hu, Finset.sum_sigma]
      exact hE₂
    have e3 : ∑ i ∈ S, q i.1 * ncl (A i.1 i.2) (q i.1) (U₃ (u i)) ^ 2 ≤ E := by
      rw [hSd, hu, Finset.sum_sigma]
      exact hE₃
    have g2 := mul_le_mul_of_nonneg_left e2 hη
    have g3 := mul_le_mul_of_nonneg_left e3 hη
    linarith
  -- the inactive intervals
  obtain ⟨W, hW⟩ : ∃ W, W = (Q : ℝ) ^ 3 * (Z ^ 3 * b) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hsk := fun i : (Σ _ : ℤ, κ) => hkr i.1 i.2
  have t1 : ∀ i ∈ S, f₁ i ≤ W * ∑ p ∈ avt LL (r3.trans σ) (u i),
      trn (q i.1) (A i.1 i.2) (r3.trans σ) (kr i.1 i.2) (tri g H Z p) := by
    intro i hi
    have hb3 := nB i hi (σ 3)
    have h := tri_le (hq0 i.1) hc (hsk i) (hadm i.1 i.2) (r3.trans σ) hZ hb (lB (σ 3) i) hb3
      (hS.nice (σ 0) (u i)) (hS.nice (σ 1) (u i)) (hS.nice (σ 2) (u i)) (hS.len _ _) (hS.len _ _) (hS.len _ _)
      (hco (σ 0) (u i)) (hco (σ 1) (u i)) (hco (σ 2) (u i))
    rw [hf₁, hW]
    show ‖FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (BB (σ 2) i) (BB (σ 3) i)‖ ≤ _
    rw [FF_r3]
    rw [hBB] at h ⊢
    exact h
  have t2 : ∀ i ∈ S, f₂ i ≤ W * ∑ p ∈ avt LL (r2.trans σ) (u i),
      trn (q i.1) (A i.1 i.2) (r2.trans σ) (kr i.1 i.2) (tri g H Z p) := by
    intro i hi
    have h := tri_le (hq0 i.1) hc (hsk i) (hadm i.1 i.2) (r2.trans σ) hZ hb (lU i hi).1 (nU i hi).1
      (hS.nice (σ 0) (u i)) (hS.nice (σ 1) (u i)) (hS.nice (σ 3) (u i)) (hS.len _ _) (hS.len _ _) (hS.len _ _)
      (hco (σ 0) (u i)) (hco (σ 1) (u i)) (hco (σ 3) (u i))
    rw [hf₂, hW]
    show ‖FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (U₂ (u i)) (BB (σ 3) i)‖ ≤ _
    rw [FF_r2, hBB]
    exact h
  have t3 : ∀ i ∈ S, f₃ i ≤ W * ∑ p ∈ avt LL (r3.trans σ) (u i),
      trn (q i.1) (A i.1 i.2) (r3.trans σ) (kr i.1 i.2) (tri g H Z p) := by
    intro i hi
    have h := tri_le (hq0 i.1) hc (hsk i) (hadm i.1 i.2) (r3.trans σ) hZ hb (lU i hi).2 (nU i hi).2
      (hS.nice (σ 0) (u i)) (hS.nice (σ 1) (u i)) (hS.nice (σ 2) (u i)) (hS.len _ _) (hS.len _ _) (hS.len _ _)
      (hco (σ 0) (u i)) (hco (σ 1) (u i)) (hco (σ 2) (u i))
    rw [hf₃, hW]
    show ‖FF (q i.1) (kr i.1 i.2) σ (BB (σ 0) i) (BB (σ 1) i) (BB (σ 2) i) (U₃ (u i))‖ ≤ _
    rw [FF_r3, hBB]
    exact h
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = W * ((Q : ℝ) ^ 3 *
      (bandC K * K * (δ * (1 + Real.log H + Real.log (1 / δ)) ^ K))) * r := ⟨_, rfl⟩
  have hin : ∀ (ρ : Equiv.Perm (Fin 4)) {f : (Σ _ : ℤ, κ) → ℝ}, (∀ i ∈ S, f i ≤ W * ∑ p ∈ avt LL ρ (u i),
      trn (q i.1) (A i.1 i.2) ρ (kr i.1 i.2) (tri g H Z p)) →
      ∑ i ∈ S.filter (fun i => ¬ AA ρ i), q i.1 * f i ≤ R₀ := by
    intro ρ f hf
    have h := inactive_sum (S := S) (a := fun i => A i.1 i.2) (r := fun i => q i.1) (av := fun i => avt LL ρ (u i))
      (A := fun p i => trn (q i.1) (A i.1 i.2) ρ (kr i.1 i.2) (tri g H Z p)) hr0 hr.le hsub hδ hδ1 hK0 hlogH
      (fun p i => Real.sqrt_nonneg _) (hpath ρ)
      (fun x hx p y hy hy1 => card_inst _ _ (hcount ρ x hx p y hy hy1)) hW0 hf
    rw [hR₀, hAA]
    exact h
  -- one interval
  obtain ⟨T, hT⟩ : ∃ T : (Σ _ : ℤ, κ) → Prop, T = fun i => AA (r3.trans σ) i ∨ AA (r2.trans σ) i := ⟨_, rfl⟩
  have hsplit : ∑ i ∈ S, q i.1 * f₀ i ≤ (∑ i ∈ S.filter T, q i.1 * (min (4 * b ^ 2 * η) (f₁ i) +
      min (4 * b ^ 2 * η) (f₂ i) + min (4 * b ^ 2 * η) (f₃ i))) +
        ∑ i ∈ S.filter (fun i => ¬ T i), q i.1 * (f₁ i + f₂ i + f₃ i) + ∑ i ∈ S, q i.1 * f₄ i := by
    rw [← Finset.sum_filter_add_sum_filter_not S T fun i => q i.1 * f₀ i,
      ← Finset.sum_filter_add_sum_filter_not S T fun i => q i.1 * f₄ i]
    have h1 : ∑ i ∈ S.filter T, q i.1 * f₀ i ≤ ∑ i ∈ S.filter T, (q i.1 * (min (4 * b ^ 2 * η) (f₁ i) +
        min (4 * b ^ 2 * η) (f₂ i) + min (4 * b ^ 2 * η) (f₃ i)) + q i.1 * f₄ i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiS := (Finset.mem_filter.1 hi).1
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (minus_four hη' (p1 i) (p2 i) (p3 i) (p4 i) (hwhole i hiS) (hfour i hiS)) (hq0 i.1).le
    have h2 : ∑ i ∈ S.filter (fun i => ¬ T i), q i.1 * f₀ i ≤
        ∑ i ∈ S.filter (fun i => ¬ T i), (q i.1 * (f₁ i + f₂ i + f₃ i) + q i.1 * f₄ i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hfour i (Finset.mem_filter.1 hi).1) (hq0 i.1).le
    rw [Finset.sum_add_distrib] at h1 h2
    linarith
  have hinact : ∑ i ∈ S.filter (fun i => ¬ T i), q i.1 * (f₁ i + f₂ i + f₃ i) ≤ 3 * R₀ := by
    have mono : ∀ (ρ : Equiv.Perm (Fin 4)), (ρ = r3.trans σ ∨ ρ = r2.trans σ) → ∀ {f : (Σ _ : ℤ, κ) → ℝ},
        (∀ i, 0 ≤ f i) → ∑ i ∈ S.filter (fun i => ¬ T i), q i.1 * f i ≤
          ∑ i ∈ S.filter (fun i => ¬ AA ρ i), q i.1 * f i := by
      intro ρ hρ f hf
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => mul_nonneg (hq0 i.1).le (hf i)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_filter.2 ⟨h1, fun h3 => h2 ?_⟩
      rw [hT]
      rcases hρ with rfl | rfl
      · exact Or.inl h3
      · exact Or.inr h3
    have g1 := (mono _ (Or.inl rfl) p1).trans (hin (r3.trans σ) t1)
    have g2 := (mono _ (Or.inr rfl) p2).trans (hin (r2.trans σ) t2)
    have g3 := (mono _ (Or.inl rfl) p3).trans (hin (r3.trans σ) t3)
    have e : ∑ i ∈ S.filter (fun i => ¬ T i), q i.1 * (f₁ i + f₂ i + f₃ i) =
        ∑ i ∈ S.filter (fun i => ¬ T i), q i.1 * f₁ i + ∑ i ∈ S.filter (fun i => ¬ T i), q i.1 * f₂ i +
          ∑ i ∈ S.filter (fun i => ¬ T i), q i.1 * f₃ i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith
  -- the conclusion
  have hfin := hsplit.trans (add_le_add (add_le_add le_rfl hinact) hUU)
  have eL : ∑ i ∈ S, q i.1 * f₀ i = ∑ n ∈ N, ∑ k ∈ J n, q n * f₀ ⟨n, k⟩ := by
    rw [hSd]
    exact Finset.sum_sigma _ _ _
  have eR : 3 * R₀ = 3 * (bandC K * K) *
      ((Q : ℝ) ^ 6 * (Z ^ 3 * b) * (δ * (1 + Real.log H + Real.log (1 / δ)) ^ K)) * r := by
    rw [hR₀, hW]
    ring
  have eT : S.filter T = S.filter fun i =>
      Act g H Z δ LL σ (q i.1) (A i.1 i.2) (kr i.1 i.2) (wd (dp i.1) (m i.1 i.2)) := by
    refine Finset.filter_congr fun i _ => ?_
    rw [hT]
    exact (hAct i).symm
  rw [eL, eR, eT, hf₀, hf₁, hf₂, hf₃, hBB, hu, hSd] at hfin
  exact hfin

end

end TrilinearHilbert.Manuscript.Bands

/-!
# Proposition 5.8 (p. 38) on a segment, with the arguments of Proposition 5.6

`prop_5_8` takes its columns, coefficients and differences as given.  Here they are the ones of the paper.

* `hco`, `Bar` — the basic argument `B`: a difference of two current projections, written on one list;
* `rol` (from `Section05/Lemma5_7.lean`) — the difference `U` of the delayed and the current projection;
* `FF_congr` — a form depends only on the arguments on the interval;
* `act_numbers` — the choice `δ = D_base^{-12}`, with `D_base = e^Λ`;
* `SegD` — the data of one segment: inherited lists of columns with bounded counts and complexities;
* **`prop_5_8_seg`** — on one segment: an active collection of path multiplicity at most `D_base^4`, and the
  form is bounded by the minima (11) for the three patterns, with error `D_base^{-1} r` and the term with two
  `U` arguments.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset
open MeanZero (SK Cells InRoot wd dlL dlL_on dlL_meas lst Lists rol rol_meas rol_mem rolling_use cf_le_one)
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open LocalFit (FF FF_prod L2 Opp nw ca cr cr_pos CC cf cls cls_norm cls_norm_sq phys phys_mem ColB syn_vec
  norm_vec_le diff_two)
open scoped Classical ENNReal

noncomputable section

/-! ### Forms see only the interval -/

theorem FF_congr {a r c D : ℝ} {w : ℝ → ℝ → ℂ} (hw : SK a r c D w) (hr : 0 < r) (hc : 0 < c)
    (σ : Equiv.Perm (Fin 4)) {P Q u v P' Q' u' v' : ℝ → ℂ} (h0 : ∀ y ∈ Set.Ico a (a + r), P y = P' y)
    (h1 : ∀ y ∈ Set.Ico a (a + r), Q y = Q' y) (h2 : ∀ y ∈ Set.Ico a (a + r), u y = u' y)
    (h3 : ∀ y ∈ Set.Ico a (a + r), v y = v' y) : FF r w σ P Q u v = FF r w σ P' Q' u' v' := by
  have hs : ∀ x t, w x t ≠ 0 → ∀ k : Fin 4, x + ((k : ℕ) : ℝ) * t ∈ Set.Ico a (a + r) := by
    intro x t h k
    have g1 := hw.supp x t h k
    have := mul_pos hc hr
    exact ⟨by linarith [g1.1], by linarith [g1.2]⟩
  rw [FF_prod r w σ P Q u v, FF_prod r w σ P' Q' u' v']
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
  show w x t * (P (x + ((σ 0 : ℕ) : ℝ) * t) * Q (x + ((σ 1 : ℕ) : ℝ) * t) * u (x + ((σ 2 : ℕ) : ℝ) * t) *
      v (x + ((σ 3 : ℕ) : ℝ) * t)) =
    w x t * (P' (x + ((σ 0 : ℕ) : ℝ) * t) * Q' (x + ((σ 1 : ℕ) : ℝ) * t) * u' (x + ((σ 2 : ℕ) : ℝ) * t) *
      v' (x + ((σ 3 : ℕ) : ℝ) * t))
  by_cases h : w x t = 0
  · rw [h, zero_mul, zero_mul]
  · rw [h0 _ (hs x t h (σ 0)), h1 _ (hs x t h (σ 1)), h2 _ (hs x t h (σ 2)), h3 _ (hs x t h (σ 3))]

/-! ### The basic arguments -/

/-- The coefficients of `P f - P' f` on the concatenated list; zero off the segment. -/
def hco (G : Set (List Bool)) (a r : ℝ) (f : ℝ → ℂ) (l l' : List (ℝ → ℂ)) (w : List Bool) (j : ℕ) : ℂ :=
  if w ∈ G then
    if j < l.length then cf a r f w l j
    else if j - l.length < l'.length then -cf a r f w l' (j - l.length) else 0
  else 0

/-- The basic argument `B` on the cell `w`: the projection on the list `M w` minus the one on `M' w`. -/
def Bar (G : Set (List Bool)) (a r : ℝ) (f : ℝ → ℂ) (M M' : List Bool → List (ℝ → ℂ)) (w : List Bool) :
    ℝ → ℂ := phys (M w ++ M' w) (hco G a r f (M w) (M' w) w)

section Basic

variable {G : Set (List Bool)} {a r : ℝ} {f : ℝ → ℂ}

theorem hco_le (h1 : ∀ w ∈ G, eLpNorm (nw a r w f) 2 ν0 ≤ 1) (l l' : List (ℝ → ℂ)) (w : List Bool) (j : ℕ) :
    ‖hco G a r f l l' w j‖ ≤ 1 := by
  unfold hco
  split_ifs with h2 h3 h4
  · exact cf_le_one (h1 w h2) _ h3
  · rw [norm_neg]
    exact cf_le_one (h1 w h2) _ h4
  · rw [norm_zero]
    exact zero_le_one
  · rw [norm_zero]
    exact zero_le_one

theorem bar_eq (M M' : List Bool → List (ℝ → ℂ)) {w : List Bool} (hw : w ∈ G) (y : ℝ) :
    Bar G a r f M M' w y = phys (M w) (cf a r f w (M w)) y - phys (M' w) (cf a r f w (M' w)) y := by
  unfold Bar LocalFit.phys
  rw [List.length_append, Finset.sum_range_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := Finset.mem_range.1 hj
    have e : hco G a r f (M w) (M' w) w j = cf a r f w (M w) j := by
      unfold hco
      rw [if_pos hw, if_pos h1]
    rw [e, List.getD_append _ _ _ _ h1]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := Finset.mem_range.1 hj
    have h2 : (M w).length + j - (M w).length = j := Nat.add_sub_cancel_left _ _
    have e : hco G a r f (M w) (M' w) w ((M w).length + j) = -cf a r f w (M' w) j := by
      unfold hco
      rw [if_pos hw, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), h2, if_pos h1]
    rw [e, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), h2, neg_mul]

/-- A fit is a contraction, for columns of any bound. -/
theorem fit_phys_col {w : List Bool} (h1 : eLpNorm (nw a r w f) 2 ν0 ≤ 1) {l : List (ℝ → ℂ)} {B : ℝ}
    (hl : ∀ φ ∈ l, φ ∈ ColB B) : eLpNorm (nw a r w (phys l (cf a r f w l))) 2 ν0 ≤ 1 := by
  rw [cls_norm (phys_mem hl _ _ _), ENNReal.ofReal_le_one, ← syn_vec hl]
  exact (Ridge.fit_syn_le (Ridge.fit_isFit _ _)).trans (norm_vec_le h1)

theorem bar_two {w : List Bool} (hw : w ∈ G) (h1 : eLpNorm (nw a r w f) 2 ν0 ≤ 1)
    {M M' : List Bool → List (ℝ → ℂ)} {B : ℝ} (hl : ∀ φ ∈ M w, φ ∈ ColB B) (hl' : ∀ φ ∈ M' w, φ ∈ ColB B) :
    eLpNorm (nw a r w (Bar G a r f M M' w)) 2 ν0 ≤ 2 := by
  have e : Bar G a r f M M' w = fun y => phys (M w) (cf a r f w (M w)) y - phys (M' w) (cf a r f w (M' w)) y :=
    funext fun y => bar_eq M M' hw y
  rw [e]
  exact diff_two (fit_phys_col h1 hl) (fit_phys_col h1 hl')

/-- The normalized size from the `L²` norm. -/
theorem ncl_le_two {u : ℝ → ℂ} (hu : L2 a r u) (h : eLpNorm (nrm a r u) 2 ν0 ≤ 2) : ncl a r u ≤ 2 := by
  rw [cls_norm hu.2] at h
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_two).1 (h.trans (le_of_eq (ENNReal.ofReal_ofNat 2).symm))

variable {L : Bool → List Bool → List (ℝ → ℂ)} {B : ℝ} {Q K : ℕ}

/-- The current projection. -/
theorem dl_zero (w : List Bool) :
    dlL a r f L 0 w = (CC a r w).indicator (phys (lst L w) (cf a r f w (lst L w))) := by
  funext y
  have h7 : TreeFit.lev 0 = {[]} := rfl
  show ∑ v ∈ TreeFit.lev 0, (CC a r (v ++ w)).indicator
    (phys (lst L (v ++ w)) (cf a r f (v ++ w) (lst L (v ++ w)))) y = _
  rw [h7, Finset.sum_singleton]
  first
    | done
    | rfl

theorem dl_zero_two (hB : 1 ≤ B) (hL : Lists L B Q) {w : List Bool} (h1 : eLpNorm (nw a r w f) 2 ν0 ≤ 1) :
    eLpNorm (nw a r w (dlL a r f L 0 w)) 2 ν0 ≤ 1 := by
  refine le_trans (eLpNorm_mono (LocalFit.nrm_meas (dlL_meas hL.meas w) _ _).aestronglyMeasurable
    fun y => ?_) (fit_phys_col h1 (hL.col hB w))
  show ‖dlL a r f L 0 w _‖ ≤ ‖phys (lst L w) (cf a r f w (lst L w)) _‖
  rw [dl_zero]
  exact norm_indicator_le_norm_self _ _

theorem rol_two (hB : 1 ≤ B) (hL : Lists L B Q) {w : List Bool} (h1 : eLpNorm (nw a r w f) 2 ν0 ≤ 1)
    (h2 : eLpNorm (nw a r w (dlL a r f L K w)) 2 ν0 ≤ 1) : eLpNorm (nw a r w (rol a r f L K w)) 2 ν0 ≤ 2 :=
  diff_two h2 (dl_zero_two hB hL h1)

/-- `Y = B + U` in a high position, on the cell. -/
theorem split_high (hr : 0 < r) {M' : List Bool → List (ℝ → ℂ)} {w : List Bool} (hw : w ∈ G) {y : ℝ}
    (hy : y ∈ CC a r w) : dlL a r f L K w y - phys (M' w) (cf a r f w (M' w)) y =
      Bar G a r f (lst L) M' w y + rol a r f L K w y := by
  have h := dlL_on (f := f) (L := L) (K := 0) hr (c := w) (v := []) (TreeFit.mem_lev.2 rfl) hy
  rw [List.nil_append] at h
  rw [bar_eq (lst L) M' hw y]
  show _ = _ + (dlL a r f L K w y - dlL a r f L 0 w y)
  rw [h]
  ring

end Basic

/-! ### The threshold -/

/-- **The choice of the threshold** `δ = e^{-12 Λ}`. -/
theorem act_numbers (K : ℕ) {C₁ : ℝ} (hC : 0 ≤ C₁) : ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ {H Q : ℕ} {Z : ℝ},
    Real.log H ≤ Λ → (Q : ℝ) ≤ Real.exp Λ → 0 ≤ Z → Z ≤ Real.exp Λ →
    2 * ((Q : ℝ) ^ 3 * (K * (1 + Real.log H + Real.log (1 / Real.exp (-(12 * Λ)))) ^ K)) ≤
        Real.exp (4 * Λ) ∧
      C₁ * ((Q : ℝ) ^ 6 * (Z ^ 3 * 2) * (Real.exp (-(12 * Λ)) *
        (1 + Real.log H + Real.log (1 / Real.exp (-(12 * Λ)))) ^ K)) ≤ Real.exp (-Λ) := by
  obtain ⟨Y, hY1, hY⟩ := MeanZero.poly_exp ((2 * K + 2 * C₁) * 14 ^ K) K (t := 1) one_pos
  refine ⟨Y, hY1, fun Λ hΛ => ?_⟩
  intro H Q Z hH hQ hZ0 hZ
  have h := hY Λ hΛ
  rw [one_mul] at h
  have hL1 : 1 ≤ Λ := hY1.trans hΛ
  have hl0 : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have e1 : Real.log (1 / Real.exp (-(12 * Λ))) = 12 * Λ := by
    rw [Real.exp_neg, one_div, inv_inv, Real.log_exp]
  rw [e1]
  obtain ⟨p, hp⟩ : ∃ p, p = (1 + Real.log H + 12 * Λ) ^ K := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact pow_nonneg (by linarith) K
  have hp1 : p ≤ 14 ^ K * Λ ^ K := by
    rw [hp, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) K
  rw [← hp]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp Λ := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    rw [hE]
    exact Real.one_le_exp (by linarith)
  have hE0 : 0 ≤ E := by linarith
  rw [← hE] at hQ hZ
  have hK2 : 0 ≤ 2 * (K : ℝ) + 2 * C₁ := by linarith
  have hEE : Real.exp (-Λ) * E = 1 := by
    rw [hE, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have key : (2 * (K : ℝ) + 2 * C₁) * p ≤ E / 2 := by
    calc (2 * (K : ℝ) + 2 * C₁) * p ≤ (2 * K + 2 * C₁) * (14 ^ K * Λ ^ K) := mul_le_mul_of_nonneg_left hp1 hK2
      _ = (2 * K + 2 * C₁) * 14 ^ K * Λ ^ K * (Real.exp (-Λ) * E) := by
          rw [hEE]
          ring
      _ = ((2 * K + 2 * C₁) * 14 ^ K * Λ ^ K * Real.exp (-Λ)) * E := by ring
      _ ≤ 1 / 2 * E := mul_le_mul_of_nonneg_right h hE0
      _ = E / 2 := by ring
  have k1 : 2 * (K : ℝ) * p ≤ E / 2 := by
    have := mul_nonneg hC hp0
    linarith
  have k2 : 2 * C₁ * p ≤ E / 2 := by
    have := mul_nonneg hK0 hp0
    linarith
  have hQ3 : (Q : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ hQ0 hQ 3
  have hQ6 : (Q : ℝ) ^ 6 ≤ E ^ 6 := pow_le_pow_left₀ hQ0 hQ 6
  have hZ3 : Z ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ hZ0 hZ 3
  have hE3 : 0 ≤ E ^ 3 := pow_nonneg hE0 3
  have hE6 : 0 ≤ E ^ 6 := pow_nonneg hE0 6
  have hE4 : Real.exp (4 * Λ) = E ^ 4 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  constructor
  · rw [hE4]
    calc 2 * ((Q : ℝ) ^ 3 * (K * p)) = (Q : ℝ) ^ 3 * (2 * K * p) := by ring
      _ ≤ E ^ 3 * (E / 2) := mul_le_mul hQ3 k1 (by positivity) hE3
      _ = E ^ 4 / 2 := by ring
      _ ≤ E ^ 4 := half_le_self (pow_nonneg hE0 4)
  · have hx : 0 ≤ Real.exp (-(12 * Λ)) := (Real.exp_pos _).le
    have e10 : E ^ 10 * Real.exp (-(12 * Λ)) = Real.exp (-(2 * Λ)) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have g1 : (Q : ℝ) ^ 6 * Z ^ 3 ≤ E ^ 6 * E ^ 3 := mul_le_mul hQ6 hZ3 (pow_nonneg hZ0 3) hE6
    have g2 : (Q : ℝ) ^ 6 * Z ^ 3 * (2 * C₁ * p) ≤ E ^ 6 * E ^ 3 * (E / 2) :=
      mul_le_mul g1 k2 (mul_nonneg (by linarith) hp0) (mul_nonneg hE6 hE3)
    calc C₁ * ((Q : ℝ) ^ 6 * (Z ^ 3 * 2) * (Real.exp (-(12 * Λ)) * p)) =
          (Q : ℝ) ^ 6 * Z ^ 3 * (2 * C₁ * p) * Real.exp (-(12 * Λ)) := by ring
      _ ≤ E ^ 6 * E ^ 3 * (E / 2) * Real.exp (-(12 * Λ)) := mul_le_mul_of_nonneg_right g2 hx
      _ = E ^ 10 * Real.exp (-(12 * Λ)) / 2 := by ring
      _ = Real.exp (-(2 * Λ)) / 2 := by rw [e10]
      _ ≤ Real.exp (-(2 * Λ)) := half_le_self (Real.exp_pos _).le
      _ ≤ Real.exp (-Λ) := Real.exp_le_exp.2 (by linarith)

/-! ### One segment -/

/-- **The data of one segment** with root interval `[a, a + r)` and cells `G`.  The roles `0, 1` are the two low
arguments and `2, 3` the two high ones; `f i` is the input in role `i`.  The basic argument is the projection on
`M i` minus the one on `M' i`.  In the high roles the new lists are `L₂`, `L₃`, with delay `K`. -/
structure SegD (g H Q Q' K : ℕ) (Z B a r : ℝ) (G : Set (List Bool)) (M M' : Fin 4 → List Bool → List (ℝ → ℂ))
    (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (f : Fin 4 → ℝ → ℂ) : Prop where
  root : [] ∈ G
  sub : ∀ i b u, M i u ⊆ M i (b :: u)
  sub' : ∀ i b u, M' i u ⊆ M' i (b :: u)
  len : ∀ i u, (M i u ++ M' i u).length ≤ Q
  nice : ∀ i u, ∀ ψ ∈ M i u, Nice g H Z ψ
  nice' : ∀ i u, ∀ ψ ∈ M' i u, Nice g H Z ψ
  bdd : ∀ i u, ∀ ψ ∈ M i u, ψ ∈ ColB B
  bdd' : ∀ i u, ∀ ψ ∈ M' i u, ψ ∈ ColB B
  meas : ∀ i, Measurable (f i)
  two : ∀ i, ∀ w ∈ G, eLpNorm (nw a r w (f i)) 2 ν0 ≤ 1
  e₂ : M 2 = lst L₂
  e₃ : M 3 = lst L₃
  h₂ : Lists L₂ B Q'
  h₃ : Lists L₃ B Q'
  inh₀ : ∀ i, i = 0 ∨ i = 1 → ∀ b u, M i u <+: M i (b :: u)
  inh' : ∀ i b u, M' i u <+: M' i (b :: u)
  d₂ : ∀ w ∈ G, eLpNorm (nw a r w (dlL a r (f 2) L₂ K w)) 2 ν0 ≤ 1
  d₃ : ∀ w ∈ G, eLpNorm (nw a r w (dlL a r (f 3) L₃ K w)) 2 ν0 ≤ 1

/-- **Proposition 5.8 on one segment.**  `e^Λ` bounds the counts, the complexities and the coefficients of the base
columns; it is `D_base`.  `X₀, X₁` are the full low arguments, `X₂, X₃` the full high ones, and `η` is the pair
estimate for `X₀, X₁`. -/
theorem prop_5_8_seg {g : ℕ} (hg : 5 ≤ g) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) : ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧
    ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ {κ : Type*} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ}
      {m : ℤ → κ → ℤ} {a r : ℝ} {H Q Q' K : ℕ} {Z B : ℝ}, 2 ≤ H → Real.log H ≤ Λ → (Q : ℝ) ≤ Real.exp Λ → 0 ≤ Z →
      Z ≤ Real.exp Λ → 1 ≤ B → 0 < r → Cells a r N J q A dp m → InRoot N J dp m → (∀ n, 0 < q n) →
      (∀ n, q (n + 1) ≤ q n / 2) → ∀ {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)}
      {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {f : Fin 4 → ℝ → ℂ},
      SegD g H Q Q' K Z B a r G M M' L₂ L₃ f → (∀ n ∈ N, ∀ k ∈ J n, wd (dp n) (m n k) ∈ G) →
      ∀ {kr : ℤ → κ → ℝ → ℝ → ℂ}, (∀ n k, SK (A n k) (q n) c D (kr n k)) →
      (∀ n k, Admissible (A n k) (q n) D (kr n k)) → ∀ (σ : Equiv.Perm (Fin 4))
      {X₀ X₁ X₂ X₃ : List Bool → ℝ → ℂ},
      (∀ w ∈ G, ∀ y ∈ CC a r w, X₀ w y = Bar G a r (f 0) (M 0) (M' 0) w y) →
      (∀ w ∈ G, ∀ y ∈ CC a r w, X₁ w y = Bar G a r (f 1) (M 1) (M' 1) w y) →
      (∀ w ∈ G, ∀ y ∈ CC a r w, X₂ w y = dlL a r (f 2) L₂ K w y - phys (M' 2 w) (cf a r (f 2) w (M' 2 w)) y) →
      (∀ w ∈ G, ∀ y ∈ CC a r w, X₃ w y = dlL a r (f 3) L₃ K w y - phys (M' 3 w) (cf a r (f 3) w (M' 3 w)) y) →
      ∀ {η : ℝ}, 0 ≤ η → (∀ w ∈ G, ∀ {ker : ℝ → ℝ → ℂ} {u v : ℝ → ℂ}, Opp (ca a r w) (cr r w) D ker u v →
        ‖FF (cr r w) ker σ (X₀ w) (X₁ w) u v‖ ≤ η) →
      ∃ Ac : Finset (Σ _ : ℤ, κ), Ac ⊆ N.sigma (fun n => J n) ∧
        (∀ x ∈ Set.Ico a (a + r),
          ((Ac.filter fun i => x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1)).card : ℝ) ≤ Real.exp (4 * Λ)) ∧
        ∑ n ∈ N, ∑ k ∈ J n, q n * ‖FF (q n) (kr n k) σ (X₀ (wd (dp n) (m n k))) (X₁ (wd (dp n) (m n k)))
            (X₂ (wd (dp n) (m n k))) (X₃ (wd (dp n) (m n k)))‖ ≤
          ∑ i ∈ Ac, q i.1 *
            (min (16 * η) ‖FF (q i.1) (kr i.1 i.2) σ (Bar G a r (f 0) (M 0) (M' 0) (wd (dp i.1) (m i.1 i.2)))
                (Bar G a r (f 1) (M 1) (M' 1) (wd (dp i.1) (m i.1 i.2)))
                (Bar G a r (f 2) (M 2) (M' 2) (wd (dp i.1) (m i.1 i.2)))
                (Bar G a r (f 3) (M 3) (M' 3) (wd (dp i.1) (m i.1 i.2)))‖ +
              min (16 * η) ‖FF (q i.1) (kr i.1 i.2) σ (Bar G a r (f 0) (M 0) (M' 0) (wd (dp i.1) (m i.1 i.2)))
                (Bar G a r (f 1) (M 1) (M' 1) (wd (dp i.1) (m i.1 i.2)))
                (rol a r (f 2) L₂ K (wd (dp i.1) (m i.1 i.2)))
                (Bar G a r (f 3) (M 3) (M' 3) (wd (dp i.1) (m i.1 i.2)))‖ +
              min (16 * η) ‖FF (q i.1) (kr i.1 i.2) σ (Bar G a r (f 0) (M 0) (M' 0) (wd (dp i.1) (m i.1 i.2)))
                (Bar G a r (f 1) (M 1) (M' 1) (wd (dp i.1) (m i.1 i.2)))
                (Bar G a r (f 2) (M 2) (M' 2) (wd (dp i.1) (m i.1 i.2)))
                (rol a r (f 3) L₃ K (wd (dp i.1) (m i.1 i.2)))‖) +
            Real.exp (-Λ) * r + 2 * (η * (K * r)) := by
  obtain ⟨K₁, C₁, hC₁, h58⟩ := prop_5_8 hg hc hD
  obtain ⟨Λ₀, hΛ₀, hnum⟩ := act_numbers K₁ hC₁
  refine ⟨Λ₀, hΛ₀, fun Λ hΛ => ?_⟩
  intro κ N J q A dp m a r H Q Q' K Z B hH hHΛ hQΛ hZ0 hZΛ hB hr hC hR hq0 hq G M M' L₂ L₃ f hS hwG kr hkr hadm σ
    X₀ X₁ X₂ X₃ hX₀ hX₁ hX₂ hX₃ η hη hpair
  obtain ⟨n1, n2⟩ := hnum Λ hΛ (H := H) (Q := Q) (Z := Z) hHΛ hQΛ hZ0 hZΛ
  -- the columns by slot
  obtain ⟨LL, hLL⟩ : ∃ LL : Fin 4 → List Bool → List (ℝ → ℂ),
      LL = fun e u => M (σ.symm e) u ++ M' (σ.symm e) u := ⟨_, rfl⟩
  obtain ⟨co, hco'⟩ : ∃ co : Fin 4 → List Bool → ℕ → ℂ,
      co = fun e u => hco G a r (f (σ.symm e)) (M (σ.symm e) u) (M' (σ.symm e) u) u := ⟨_, rfl⟩
  have hSide : Side g H Q Z LL := by
    rw [hLL]
    refine ⟨fun e b u ψ hψ => ?_, fun e u => hS.len _ u, fun e u ψ hψ => ?_⟩
    · rcases List.mem_append.1 hψ with h | h
      · exact List.mem_append_left _ (hS.sub _ b u h)
      · exact List.mem_append_right _ (hS.sub' _ b u h)
    · rcases List.mem_append.1 hψ with h | h
      · exact hS.nice _ u ψ h
      · exact hS.nice' _ u ψ h
  have hcoe : ∀ e u j, ‖co e u j‖ ≤ 1 := by
    intro e u j
    rw [hco']
    exact hco_le (hS.two _) _ _ u j
  have hBar : ∀ i w, phys (LL (σ i) w) (co (σ i) w) = Bar G a r (f i) (M i) (M' i) w := by
    intro i w
    have e := σ.symm_apply_apply i
    rw [hLL, hco']
    show phys (M (σ.symm (σ i)) w ++ M' (σ.symm (σ i)) w)
      (hco G a r (f (σ.symm (σ i))) (M (σ.symm (σ i)) w) (M' (σ.symm (σ i)) w) w) = _
    rw [e]
    first
      | done
      | rfl
  -- the use intervals are cells
  have hcell : ∀ n ∈ N, ∀ k ∈ J n, ca a r (wd (dp n) (m n k)) = A n k ∧ cr r (wd (dp n) (m n k)) = q n :=
    fun n hn k hk => use_cell hC hR hn hk
  have hin : ∀ n ∈ N, ∀ k ∈ J n, ∀ y ∈ Set.Ico (A n k) (A n k + q n), y ∈ CC a r (wd (dp n) (m n k)) :=
    fun n hn k hk y hy => use_mem hC hR hn hk hy
  -- the sizes, first on the cell of a word
  have sB : ∀ i, ∀ w ∈ G, ncl (ca a r w) (cr r w) (Bar G a r (f i) (M i) (M' i) w) ≤ 2 := by
    intro i w hw
    have hl : ∀ φ ∈ M i w ++ M' i w, φ ∈ ColB B := by
      intro φ hφ
      rcases List.mem_append.1 hφ with h | h
      · exact hS.bdd i w φ h
      · exact hS.bdd' i w φ h
    exact ncl_le_two ⟨LocalFit.phys_meas (fun φ hφ => (hl φ hφ).1) _, phys_mem hl _ _ _⟩
      (bar_two hw (hS.two i w hw) (hS.bdd i w) (hS.bdd' i w))
  have lU₂ : ∀ w, L2 (ca a r w) (cr r w) (rol a r (f 2) L₂ K w) := fun w =>
    ⟨rol_meas hS.h₂ w, rol_mem hS.h₂ hB w w⟩
  have lU₃ : ∀ w, L2 (ca a r w) (cr r w) (rol a r (f 3) L₃ K w) := fun w =>
    ⟨rol_meas hS.h₃ w, rol_mem hS.h₃ hB w w⟩
  have sU₂ : ∀ w ∈ G, ncl (ca a r w) (cr r w) (rol a r (f 2) L₂ K w) ≤ 2 := fun w hw =>
    ncl_le_two (lU₂ w) (rol_two hB hS.h₂ (hS.two 2 w hw) (hS.d₂ w hw))
  have sU₃ : ∀ w ∈ G, ncl (ca a r w) (cr r w) (rol a r (f 3) L₃ K w) ≤ 2 := fun w hw =>
    ncl_le_two (lU₃ w) (rol_two hB hS.h₃ (hS.two 3 w hw) (hS.d₃ w hw))
  -- the rolling square estimates
  have roll : ∀ (i : Fin 4) {L : Bool → List Bool → List (ℝ → ℂ)}, Lists L B Q' →
      ∑ n ∈ N, ∑ k ∈ J n, q n * ncl (A n k) (q n) (rol a r (f i) L K (wd (dp n) (m n k))) ^ 2 ≤ K * r := by
    intro i L hL
    refine le_trans (le_of_eq ?_) (rolling_use hr (hS.meas i) hB hL (hS.two i [] hS.root) hC hR K)
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨e1, e2⟩ := hcell n hn k hk
    have h : ncl (ca a r (wd (dp n) (m n k))) (cr r (wd (dp n) (m n k)))
        (rol a r (f i) L K (wd (dp n) (m n k))) ^ 2 =
        ∫ y, ‖nw a r (wd (dp n) (m n k)) (rol a r (f i) L K (wd (dp n) (m n k))) y‖ ^ 2 ∂ν0 :=
      cls_norm_sq (rol_mem hL hB _ _)
    have h' : ncl (A n k) (q n) (rol a r (f i) L K (wd (dp n) (m n k))) =
        ncl (ca a r (wd (dp n) (m n k))) (cr r (wd (dp n) (m n k)))
          (rol a r (f i) L K (wd (dp n) (m n k))) := by
      rw [e1, e2]
    rw [h', h]
  have h2 : (0 : ℝ) < 2 := two_pos
  have hδ1 : Real.exp (-(12 * Λ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨m1, m2⟩ := h58 hH hZ0 h2 hr hC hR hq0 hq hSide (co := co) hcoe (U₂ := rol a r (f 2) L₂ K)
    (U₃ := rol a r (f 3) L₃ K) hkr hadm σ
    (fun n hn k hk => by
      obtain ⟨e1, e2⟩ := hcell n hn k hk
      have k2 := lU₂ (wd (dp n) (m n k))
      have k3 := lU₃ (wd (dp n) (m n k))
      rw [e1, e2] at k2 k3
      exact ⟨k2, k3⟩)
    (fun n hn k hk e => by
      obtain ⟨i, rfl⟩ := σ.surjective e
      obtain ⟨e1, e2⟩ := hcell n hn k hk
      have k1 := sB i _ (hwG n hn k hk)
      rw [e1, e2] at k1
      rw [hBar i]
      exact k1)
    (fun n hn k hk => by
      obtain ⟨e1, e2⟩ := hcell n hn k hk
      have k2 := sU₂ _ (hwG n hn k hk)
      have k3 := sU₃ _ (hwG n hn k hk)
      rw [e1, e2] at k2 k3
      exact ⟨k2, k3⟩) (η := η) (E := K * r) hη
    (fun n hn k hk {u v} hO => by
      obtain ⟨e1, e2⟩ := hcell n hn k hk
      have k1 := @hpair _ (hwG n hn k hk) (kr n k) u v
      rw [e1, e2] at k1
      rw [hBar 0, hBar 1, ← FF_congr (hkr n k) (hq0 n) hc σ (P := X₀ (wd (dp n) (m n k)))
        (Q := X₁ (wd (dp n) (m n k))) (u := u) (v := v) (u' := u) (v' := v)
        (P' := Bar G a r (f 0) (M 0) (M' 0) (wd (dp n) (m n k)))
        (Q' := Bar G a r (f 1) (M 1) (M' 1) (wd (dp n) (m n k)))
        (fun y hy => hX₀ _ (hwG n hn k hk) y (hin n hn k hk y hy))
        (fun y hy => hX₁ _ (hwG n hn k hk) y (hin n hn k hk y hy)) (fun _ _ => rfl) (fun _ _ => rfl)]
      exact k1 hO) (roll 2 hS.h₂) (roll 3 hS.h₃) (Real.exp_pos (-(12 * Λ))) hδ1
  refine ⟨(N.sigma fun n => J n).filter fun i => Act g H Z (Real.exp (-(12 * Λ))) LL σ (q i.1) (A i.1 i.2)
    (kr i.1 i.2) (wd (dp i.1) (m i.1 i.2)), Finset.filter_subset _ _, fun x hx => ?_, ?_⟩
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)) ((m1 x hx).trans n1)
    obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hi
    obtain ⟨g3, g4⟩ := Finset.mem_filter.1 g1
    exact Finset.mem_filter.2 ⟨g3, g2, g4⟩
  · have e16 : (4 : ℝ) * 2 ^ 2 * η = 16 * η := by ring
    simp only [hBar] at m2
    rw [e16] at m2
    have eL : ∑ n ∈ N, ∑ k ∈ J n, q n * ‖FF (q n) (kr n k) σ (X₀ (wd (dp n) (m n k)))
          (X₁ (wd (dp n) (m n k))) (X₂ (wd (dp n) (m n k))) (X₃ (wd (dp n) (m n k)))‖ =
        ∑ n ∈ N, ∑ k ∈ J n, q n * ‖FF (q n) (kr n k) σ
          (Bar G a r (f 0) (M 0) (M' 0) (wd (dp n) (m n k)))
          (Bar G a r (f 1) (M 1) (M' 1) (wd (dp n) (m n k)))
          (fun y => Bar G a r (f 2) (M 2) (M' 2) (wd (dp n) (m n k)) y +
            rol a r (f 2) L₂ K (wd (dp n) (m n k)) y)
          (fun y => Bar G a r (f 3) (M 3) (M' 3) (wd (dp n) (m n k)) y +
            rol a r (f 3) L₃ K (wd (dp n) (m n k)) y)‖ := by
      refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
      have hw := hwG n hn k hk
      refine congrArg (fun z : ℂ => q n * ‖z‖) (FF_congr (hkr n k) (hq0 n) hc σ (fun y hy => ?_) (fun y hy => ?_)
        (fun y hy => ?_) fun y hy => ?_)
      · exact hX₀ _ hw y (hin n hn k hk y hy)
      · exact hX₁ _ hw y (hin n hn k hk y hy)
      · rw [hX₂ _ hw y (hin n hn k hk y hy), hS.e₂]
        exact split_high hr hw (hin n hn k hk y hy)
      · rw [hX₃ _ hw y (hin n hn k hk y hy), hS.e₃]
        exact split_high hr hw (hin n hn k hk y hy)
    rw [eL]
    have h3 := mul_le_mul_of_nonneg_right n2 hr.le
    linarith

end

end TrilinearHilbert.Manuscript.Bands

/-!
# Proposition 5.8 (p. 38) for the tuples of Proposition 5.6

The segments of Proposition 5.6 are refined once more: inside a segment `v₁` of the older families, the coarse
stopping cells of the two delayed fits are added.  On each resulting segment all lists are inherited, and
`prop_5_8_seg` applies.

* `delayed_low` — the extra columns of a delayed fit are atoms of quasi-polynomial complexity;
* `oG` — the lists of an older family on a segment; `gG` — the cells of a segment;
* `base_numbers` — `D_base = exp(K^{3 c₁ + 4})` bounds all counts and complexities;
* `ro`, `ro_spec`, `ro_pack` — the segment root of a cell, and the total length `≤ 21 r` of the roots;
* `seg_data` — the data `SegD` on a segment;
* **`prop_5_8_base`** — Proposition 5.8 from the output of Proposition 5.6;
* **`prop_5_8_tuple`** — Propositions 5.6 and 5.8 together, from `LengSahSawhney`.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset
open MeanZero (SK Cells InRoot wd dlL lst Lists rol Old LowCol trH trH_log Gs sr sr_suffix sr_mem gs_step
  gs_parent suffix_mem sr_sr rel rel_app frz frz_on frz_inh frz_prop shf_prop segL seg_lists seg_dly Pre eHt ca_app
  cr_app cc_app born_atom)
open VonNeumann (nrm Admissible T16 hm)
open Decomposition (ν0)
open LocalFit (FF L2 Opp nw ca cr cr_pos CC cf phys ColB Col colB_mono dly Delayed inc rsd tup nwa slotOf kk IsApp
  Levels)
open scoped Classical ENNReal

noncomputable section

/-! ### The extra columns -/

theorem delayed_low {g H N : ℕ} {q D₀ ε a r B : ℝ} {K P : ℕ} {T : Set (List Bool)} {f : ℝ → ℂ}
    {pre : List Bool → List (ℝ → ℂ)} (hg : 1 ≤ g) (hr : 0 < r)
    (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) (𝒢 : Delayed g H N q D₀ ε a r B K P T f pre) :
    ∀ w ∈ T, ∀ φ ∈ 𝒢.col w, φ ∈ LowCol g (trH H) := by
  have hb : ∀ {a' r' : ℝ} {φ : ℝ → ℂ}, 0 < r' → φ ∈ LocalFit.Born g H a' r' → φ ∈ LowCol g (trH H) := by
    intro a' r' φ hr' hφ
    obtain ⟨n, b, _, h2, h3⟩ := born_atom hg hr' hφ
    have h5 := h2.dim
    rw [Fintype.card_fin] at h5
    exact ⟨n, b, h5, h2, h3⟩
  intro w
  induction w with
  | nil => exact fun hw φ hφ => hb hr (𝒢.origin_top hw φ hφ)
  | cons b w ih =>
    intro hw φ hφ
    rcases 𝒢.origin hw φ hφ with ⟨_, h⟩ | h
    · exact ih (hT hw) φ h
    · exact hb (cr_pos hr _) h

/-! ### The numbers -/

/-- **`D_base = e^Λ`** with `Λ = K^{3 c₁ + 4}`. -/
theorem base_numbers {K : ℕ} (hK : 9 ≤ (K : ℝ)) (c₁ : ℕ) : (K : ℝ) ≤ (K : ℝ) ^ (3 * c₁ + 4) ∧
    4 * Real.exp ((K : ℝ) ^ (c₁ + 1)) ≤ Real.exp ((K : ℝ) ^ (3 * c₁ + 4)) ∧
    ∀ {n : ℕ}, (n : ℝ) ≤ Real.exp ((K : ℝ) ^ (c₁ + 1)) → (trH n : ℝ) ≤ Real.exp ((K : ℝ) ^ (3 * c₁ + 4)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = K := ⟨_, rfl⟩
  rw [← hk] at hK ⊢
  have hk1 : 1 ≤ k := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = k ^ (c₁ + 1) := ⟨_, rfl⟩
  rw [← hy]
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact one_le_pow₀ hk1
  have hyk : k ≤ y := by
    rw [hy]
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ (c₁ + 1) := pow_le_pow_right₀ hk1 (Nat.le_add_left 1 c₁)
  have hX : k ^ (3 * c₁ + 4) = y ^ 3 * k := by
    rw [hy, ← pow_mul, ← pow_succ]
    congr 1
    ring
  have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy1
  have hyy : y ≤ y ^ 3 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 3 := pow_le_pow_right₀ hy1 (by norm_num)
  have h9 : 9 * y ^ 3 ≤ k ^ (3 * c₁ + 4) := by
    rw [hX, mul_comm 9 (y ^ 3)]
    exact mul_le_mul_of_nonneg_left hK (by linarith)
  refine ⟨by linarith, ?_, fun {n} hn => ?_⟩
  · have h2 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    calc 4 * Real.exp y ≤ Real.exp 3 * Real.exp y := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (3 + y) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hlog : Real.log n ≤ y := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        linarith
      · have h1 := Real.log_le_log (by exact_mod_cast h) hn
        rwa [Real.log_exp] at h1
    have h1 : Real.log n * (4 + Real.log n ^ 2) ≤ y * (4 + y ^ 2) := by
      have h2 : Real.log n ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hl0 hlog 2
      exact mul_le_mul hlog (by linarith) (by positivity) (by linarith)
    have h3 : y * (4 + y ^ 2) = 4 * y + y ^ 3 := by ring
    have htr : Real.log (trH n) ≤ k ^ (3 * c₁ + 4) := by
      refine (trH_log n).trans ?_
      have h81 : 9 * y ≤ y ^ 3 := by
        have e : y ^ 3 = y * y * y := by ring
        have h4 : 9 ≤ y * y := by
          calc (9 : ℝ) ≤ y * 1 := by linarith
            _ ≤ y * y := mul_le_mul_of_nonneg_left hy1 (by linarith)
        rw [e]
        exact mul_le_mul_of_nonneg_right h4 (by linarith)
      linarith
    rcases Nat.eq_zero_or_pos (trH n) with h | h
    · rw [h, Nat.cast_zero]
      exact (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast h)).1 htr

/-! ### Segments of segments -/

/-- The cells of the segment with root `v₂` inside the segment with root `v₁`, relative to the root. -/
def gG (Rs R₂ T : Set (List Bool)) (v₁ v₂ : List Bool) : Set (List Bool) := Gs R₂ (Gs Rs T v₁) v₂

/-- The lists of an older family on such a segment, continued by inheritance. -/
def oG {g H N : ℕ} {a r : ℝ} {T : Set (List Bool)} (𝒪 : Old g H N a r T) (Rs R₂ : Set (List Bool))
    (v₁ v₂ : List Bool) : List Bool → List (ℝ → ℂ) :=
  frz (gG Rs R₂ T v₁ v₂) fun w => 𝒪.col ((w ++ v₂) ++ v₁)

section Seg

variable {g H N : ℕ} {a r : ℝ} {T Rs R₂ : Set (List Bool)} {v₁ v₂ : List Bool}

theorem oG_on (𝒪 : Old g H N a r T) {w : List Bool} (h : w ∈ gG Rs R₂ T v₁ v₂) :
    oG 𝒪 Rs R₂ v₁ v₂ w = 𝒪.col ((w ++ v₂) ++ v₁) := frz_on h

theorem gG_mem {w : List Bool} (h : w ∈ gG Rs R₂ T v₁ v₂) : (w ++ v₂) ++ v₁ ∈ T := h.2.2

theorem gG_parent (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) {b : Bool} {w : List Bool}
    (h : b :: w ∈ gG Rs R₂ T v₁ v₂) : w ∈ gG Rs R₂ T v₁ v₂ := gs_parent (gs_parent hT v₁) v₂ h

theorem oG_inh (𝒪 : Old g H N a r T) (hRs : 𝒪.Rst ⊆ Rs)
    (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) (b : Bool) (u : List Bool) :
    oG 𝒪 Rs R₂ v₁ v₂ u <+: oG 𝒪 Rs R₂ v₁ v₂ (b :: u) := by
  refine frz_inh (fun {b w} h => gG_parent hT h) (fun {b w} h => ?_) b u
  have h1 : b :: (w ++ v₂) ∈ Gs Rs T v₁ := h.2
  exact 𝒪.inherit (show b :: ((w ++ v₂) ++ v₁) ∈ T from h1.2) fun h3 => (gs_step h1).1 (hRs h3)

theorem oG_prop (𝒪 : Old g H N a r T) {p : List (ℝ → ℂ) → Prop} (h0 : [] ∈ gG Rs R₂ T v₁ v₂)
    (h : ∀ w ∈ T, p (𝒪.col w)) (u : List Bool) : p (oG 𝒪 Rs R₂ v₁ v₂ u) :=
  frz_prop (G := gG Rs R₂ T v₁ v₂) (col := fun w => 𝒪.col ((w ++ v₂) ++ v₁)) (h _ (gG_mem h0)) (fun w hw => h _ (gG_mem hw)) u

end Seg

/-- The segment root of a cell: first the segment of the older families, then the one of the delayed fits. -/
def ro (Rs : Set (List Bool)) (R₂ : List Bool → Set (List Bool)) (w : List Bool) : List Bool :=
  sr (R₂ (sr Rs w)) (rel (sr Rs w) w) ++ sr Rs w

section Roots

variable {T Rs : Set (List Bool)} {R₂ : List Bool → Set (List Bool)}

theorem rel_split (w : List Bool) : rel (sr Rs w) w ++ sr Rs w = w := by
  obtain ⟨u, hu⟩ := sr_suffix (Rs := Rs) w
  have h3 := rel_app u (sr Rs w)
  rw [hu] at h3
  rw [h3]
  exact hu

/-- The two parts of a segment root, and the cells of the segment. -/
theorem ro_spec (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) {w : List Bool} (hw : w ∈ T) :
    ro Rs R₂ w ∈ T ∧ ro Rs R₂ w <:+ w ∧ ro Rs R₂ (ro Rs R₂ w) = ro Rs R₂ w := by
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ = sr Rs w := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = rel (sr Rs w) w := ⟨_, rfl⟩
  have e : u ++ v₁ = w := by
    rw [hu, hv₁]
    exact rel_split w
  have e0 : ro Rs R₂ w = sr (R₂ v₁) u ++ v₁ := by
    unfold ro
    rw [← hv₁, hu, ← hv₁]
  obtain ⟨z, hz⟩ := sr_suffix (Rs := R₂ v₁) u
  have hsuf : ro Rs R₂ w <:+ w := ⟨z, by rw [e0, ← List.append_assoc, hz, e]⟩
  have hG : u ∈ Gs Rs T v₁ := ⟨by rw [e]; exact hv₁.symm, by rw [e]; exact hw⟩
  have hG' : sr (R₂ v₁) u ∈ Gs Rs T v₁ := suffix_mem (gs_parent hT v₁) (sr_suffix u) hG
  refine ⟨suffix_mem hT hsuf hw, hsuf, ?_⟩
  rw [e0]
  unfold ro
  rw [hG'.1, rel_app, sr_sr]

/-- The parts of a fixed root. -/
theorem ro_parts (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) {v : List Bool} (hv : v ∈ T)
    (h : ro Rs R₂ v = v) : ∃ v₁ v₂ : List Bool, v = v₂ ++ v₁ ∧ v₁ ∈ T ∧ sr Rs v₁ = v₁ ∧ sr Rs v = v₁ ∧
      v₂ ∈ Gs Rs T v₁ ∧ sr (R₂ v₁) v₂ = v₂ := by
  have e := rel_split (Rs := Rs) v
  have h1 : sr (R₂ (sr Rs v)) (rel (sr Rs v) v) ++ sr Rs v = rel (sr Rs v) v ++ sr Rs v := by
    rw [e]
    exact h
  exact ⟨sr Rs v, rel (sr Rs v) v, e.symm, suffix_mem hT (sr_suffix v) hv, sr_sr Rs v, rfl,
    ⟨by rw [e], by rw [e]; exact hv⟩, List.append_cancel_right h1⟩

/-- The cells of a segment. -/
theorem ro_cells {v₁ v₂ w : List Bool} (hv : sr Rs (v₂ ++ v₁) = v₁) (h2 : sr (R₂ v₁) v₂ = v₂)
    (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) (hw : w ++ (v₂ ++ v₁) ∈ T)
    (h : ro Rs R₂ (w ++ (v₂ ++ v₁)) = v₂ ++ v₁) : w ∈ gG Rs (R₂ v₁) T v₁ v₂ := by
  obtain ⟨W, hW⟩ : ∃ W, W = w ++ (v₂ ++ v₁) := ⟨_, rfl⟩
  rw [← hW] at hw h
  -- the first root of `W`
  have a1 : sr Rs W = v₁ := by
    have b1 : ro Rs R₂ W = sr (R₂ (sr Rs W)) (rel (sr Rs W) W) ++ sr Rs W := rfl
    have hG : rel (sr Rs W) W ∈ Gs Rs T (sr Rs W) := by
      have e := rel_split (Rs := Rs) W
      exact ⟨by rw [e], by rw [e]; exact hw⟩
    have b2 := (suffix_mem (gs_parent hT (sr Rs W)) (sr_suffix (Rs := R₂ (sr Rs W)) _) hG).1
    rw [← b1, h, hv] at b2
    exact b2.symm
  have a2 : rel (sr Rs W) W = w ++ v₂ := by
    rw [a1, hW, ← List.append_assoc]
    exact rel_app (w ++ v₂) v₁
  have a3 : sr (R₂ v₁) (w ++ v₂) = v₂ := by
    have b1 : sr (R₂ (sr Rs W)) (rel (sr Rs W) W) ++ sr Rs W = v₂ ++ v₁ := h
    rw [a2, a1] at b1
    exact List.append_cancel_right b1
  refine ⟨a3, ?_, ?_⟩
  · rw [List.append_assoc, ← hW]
    exact a1
  · rw [List.append_assoc, ← hW]
    exact hw

/-- **The total length of the segment roots.** -/
theorem ro_pack {a r : ℝ} (hr : 0 < r) (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) {C₁ C₂ : ℝ}
    (hC₂ : 0 ≤ C₂) (h1 : ∀ F : Finset (List Bool), (∀ v ∈ F, v ∈ T ∧ sr Rs v = v) → ∑ v ∈ F, cr r v ≤ C₁ * r)
    (h2 : ∀ v₁ ∈ T, sr Rs v₁ = v₁ → ∀ F : Finset (List Bool),
      (∀ u ∈ F, u ∈ Gs Rs T v₁ ∧ sr (R₂ v₁) u = u) → ∑ u ∈ F, cr (cr r v₁) u ≤ C₂ * cr r v₁)
    (F : Finset (List Bool)) (hF : ∀ v ∈ F, v ∈ T ∧ ro Rs R₂ v = v) : ∑ v ∈ F, cr r v ≤ C₂ * (C₁ * r) := by
  obtain ⟨V, hV⟩ : ∃ V, V = F.image (sr Rs) := ⟨_, rfl⟩
  have hVT : ∀ v₁ ∈ V, v₁ ∈ T ∧ sr Rs v₁ = v₁ := by
    intro v₁ hv₁
    rw [hV] at hv₁
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv₁
    exact ⟨suffix_mem hT (sr_suffix v) (hF v hv).1, sr_sr Rs v⟩
  have hmap : ∀ v ∈ F, sr Rs v ∈ V := fun v hv => by
    rw [hV]
    exact Finset.mem_image_of_mem _ hv
  rw [← Finset.sum_fiberwise_of_maps_to hmap fun v => cr r v]
  have hone : ∀ v₁ ∈ V, ∑ v ∈ F.filter (fun v => sr Rs v = v₁), cr r v ≤ C₂ * cr r v₁ := by
    intro v₁ hv₁
    obtain ⟨g1, g2⟩ := hVT v₁ hv₁
    have hE : ∀ v ∈ F.filter (fun v => sr Rs v = v₁), rel v₁ v ++ v₁ = v ∧ rel v₁ v ∈ Gs Rs T v₁ ∧
        sr (R₂ v₁) (rel v₁ v) = rel v₁ v := by
      intro v hv
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hv
      obtain ⟨k3, k4⟩ := hF v k1
      have e := rel_split (Rs := Rs) v
      rw [k2] at e
      have k5 : sr (R₂ (sr Rs v)) (rel (sr Rs v) v) ++ sr Rs v = v := k4
      rw [k2] at k5
      exact ⟨e, ⟨by rw [e]; exact k2, by rw [e]; exact k3⟩, List.append_cancel_right (k5.trans e.symm)⟩
    have hinj : ∀ v ∈ F.filter (fun v => sr Rs v = v₁), ∀ v' ∈ F.filter (fun v => sr Rs v = v₁),
        rel v₁ v = rel v₁ v' → v = v' := by
      intro v hv v' hv' h
      rw [← (hE v hv).1, ← (hE v' hv').1, h]
    have h3 := h2 v₁ g1 g2 ((F.filter fun v => sr Rs v = v₁).image (rel v₁)) (by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      exact (hE v hv).2)
    rw [Finset.sum_image hinj] at h3
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v hv => ?_)) h3
    rw [cr_app, (hE v hv).1]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h1 V hVT) hC₂

end Roots

/-! ### The data on a segment -/

/-- The extra columns, continued and delayed, have a property which all of them have. -/
theorem seg_nice {Rs T : Set (List Bool)} {pre col : List Bool → List (ℝ → ℂ)} {K : ℕ} {v : List Bool} (hv : v ∈ T)
    {p : (ℝ → ℂ) → Prop} (h1 : ∀ u, ∀ φ ∈ pre u, p φ) (h2 : ∀ w ∈ T, ∀ φ ∈ col w, p φ) (u : List Bool) :
    ∀ φ ∈ lst (segL Rs T pre col K v) u, p φ := by
  intro φ hφ
  rcases List.mem_append.1 hφ with h | h
  · exact h1 (u ++ v) φ h
  · exact shf_prop (p := fun l => ∀ φ ∈ l, p φ) (fun _ h => absurd h List.not_mem_nil)
      (frz_prop (G := Gs Rs T v) (p := fun l => ∀ φ ∈ l, p φ) (h2 v hv) fun w hw => h2 _ hw.2) u φ h

/-- **The data `SegD` on a segment.** -/
theorem seg_data {g : ℕ} (hg : 1 ≤ g) {c₁ K Pn Na Nb : ℕ} {X q₀ D₀ εa εb : ℝ} (hK : 9 ≤ (K : ℝ)) (hX : X ≤ K)
    (hPn : (Pn : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁)) (hNa : (Na : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁))
    (hNb : (Nb : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁)) {a r : ℝ} (hr : 0 < r) {T Rs : Set (List Bool)}
    (hT : ∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) {f : Fin 4 → ℝ → ℂ} (mf : ∀ i, Measurable (f i))
    (nf : ∀ i, ∀ w ∈ T, eLpNorm (nw a r w (f i)) 2 ν0 ≤ 1)
    (U U' V V' Oa Ob : Old g ⌊Real.exp X⌋₊ ⌊Real.exp X⌋₊ a r T)
    (hO : U.Rst ⊆ Rs ∧ U'.Rst ⊆ Rs ∧ V.Rst ⊆ Rs ∧ V'.Rst ⊆ Rs ∧ Oa.Rst ⊆ Rs ∧ Ob.Rst ⊆ Rs)
    {v₁ v₂ : List Bool} {pa pb : List Bool → List (ℝ → ℂ)}
    (𝒢a : Delayed g Na Na q₀ D₀ εa (ca a r v₁) (cr r v₁) (Real.exp K) K Pn (Gs Rs T v₁) (f 2) pa)
    (𝒢b : Delayed g Nb Nb q₀ D₀ εb (ca a r v₁) (cr r v₁) (Real.exp K) K Pn (Gs Rs T v₁) (f 3) pb)
    (qa : Pre g K Pn pa) (qb : Pre g K Pn pb) (hv₂ : v₂ ∈ Gs Rs T v₁)
    (hs : sr (𝒢a.Rst ∪ 𝒢b.Rst) v₂ = v₂) :
    SegD g ⌊Real.exp ((K : ℝ) ^ (3 * c₁ + 4))⌋₊ ⌊Real.exp ((K : ℝ) ^ (3 * c₁ + 4))⌋₊
      ⌊Real.exp ((K : ℝ) ^ (3 * c₁ + 4))⌋₊ K (Real.exp K) (Real.exp K) (ca (ca a r v₁) (cr r v₁) v₂)
      (cr (cr r v₁) v₂) (gG Rs (𝒢a.Rst ∪ 𝒢b.Rst) T v₁ v₂)
      ![oG U Rs (𝒢a.Rst ∪ 𝒢b.Rst) v₁ v₂, oG V Rs (𝒢a.Rst ∪ 𝒢b.Rst) v₁ v₂,
        lst (segL (𝒢a.Rst ∪ 𝒢b.Rst) (Gs Rs T v₁) pa 𝒢a.col K v₂),
        lst (segL (𝒢a.Rst ∪ 𝒢b.Rst) (Gs Rs T v₁) pb 𝒢b.col K v₂)]
      ![oG U' Rs (𝒢a.Rst ∪ 𝒢b.Rst) v₁ v₂, oG V' Rs (𝒢a.Rst ∪ 𝒢b.Rst) v₁ v₂,
        oG Oa Rs (𝒢a.Rst ∪ 𝒢b.Rst) v₁ v₂, oG Ob Rs (𝒢a.Rst ∪ 𝒢b.Rst) v₁ v₂]
      (segL (𝒢a.Rst ∪ 𝒢b.Rst) (Gs Rs T v₁) pa 𝒢a.col K v₂)
      (segL (𝒢a.Rst ∪ 𝒢b.Rst) (Gs Rs T v₁) pb 𝒢b.col K v₂) f := by
  obtain ⟨n1, n2, n3⟩ := base_numbers hK c₁
  obtain ⟨R₂, hR₂⟩ : ∃ R₂, R₂ = 𝒢a.Rst ∪ 𝒢b.Rst := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (K : ℝ) ^ (3 * c₁ + 4) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (K : ℝ) ^ (c₁ + 1) := ⟨_, rfl⟩
  rw [← hR₂] at hs
  rw [← hR₂, ← hY]
  rw [← hY] at n1 n2
  rw [← hy] at n2
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hB1 : 1 ≤ Real.exp (K : ℝ) := Real.one_le_exp (by linarith)
  have hKy : (K : ℝ) ≤ y := by
    rw [hy]
    calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hK1 (Nat.le_add_left 1 c₁)
  have hcy : (K : ℝ) ^ c₁ ≤ y := by
    rw [hy]
    exact pow_le_pow_right₀ hK1 (Nat.le_succ c₁)
  have hc' := Real.exp_le_exp.2 hcy
  have hKe := Real.exp_le_exp.2 hKy
  have hXy : Real.exp X ≤ Real.exp y := Real.exp_le_exp.2 (hX.trans hKy)
  have hpos : 0 < Real.exp y := Real.exp_pos y
  have hr₁ := cr_pos hr v₁
  have hr₂ := cr_pos hr₁ v₂
  have hT₁ : ∀ {b : Bool} {w : List Bool}, b :: w ∈ Gs Rs T v₁ → w ∈ Gs Rs T v₁ := fun {b w} h =>
    gs_parent hT v₁ h
  have h0 : [] ∈ gG Rs R₂ T v₁ v₂ := ⟨hs, hv₂⟩
  -- the bounds
  have hold : (⌊Real.exp X⌋₊ : ℝ) ≤ Real.exp y := (Nat.floor_le (Real.exp_pos _).le).trans hXy
  have H1 : ⌊Real.exp X⌋₊ ≤ ⌊Real.exp Y⌋₊ := Nat.le_floor (by linarith)
  have H2 : eHt K ≤ ⌊Real.exp Y⌋₊ := Nat.floor_le_floor (Real.exp_le_exp.2 n1)
  have Hn : ∀ {n : ℕ}, (n : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) → n ≤ ⌊Real.exp Y⌋₊ ∧ trH n ≤ ⌊Real.exp Y⌋₊ := by
    intro n hn
    refine ⟨Nat.le_floor (by linarith), Nat.le_floor ?_⟩
    rw [hY]
    refine n3 (hn.trans ?_)
    rw [← hy]
    exact hc'
  -- the older lists
  have on : ∀ O : Old g ⌊Real.exp X⌋₊ ⌊Real.exp X⌋₊ a r T, ∀ u, ∀ ψ ∈ oG O Rs R₂ v₁ v₂ u,
      Nice g ⌊Real.exp Y⌋₊ (Real.exp K) ψ := fun O u =>
    oG_prop O (p := fun l => ∀ ψ ∈ l, Nice g ⌊Real.exp Y⌋₊ (Real.exp K) ψ) h0
      (fun w hw ψ hψ => (nice_atom hB1 (acol_of_low (O.low w hw ψ hψ))).mono H1 le_rfl) u
  have ob : ∀ O : Old g ⌊Real.exp X⌋₊ ⌊Real.exp X⌋₊ a r T, ∀ u, ∀ ψ ∈ oG O Rs R₂ v₁ v₂ u,
      ψ ∈ ColB (Real.exp K) := fun O u =>
    oG_prop O (p := fun l => ∀ ψ ∈ l, ψ ∈ ColB (Real.exp K)) h0
      (fun w hw ψ hψ => colB_mono hB1 (O.bdd w hw ψ hψ)) u
  have ol : ∀ O : Old g ⌊Real.exp X⌋₊ ⌊Real.exp X⌋₊ a r T, ∀ u,
      ((oG O Rs R₂ v₁ v₂ u).length : ℝ) ≤ Real.exp y := fun O u =>
    (Nat.cast_le.2 (oG_prop O (p := fun l => l.length ≤ ⌊Real.exp X⌋₊) h0 O.count u)).trans hold
  -- the new lists
  have LA : Lists (segL R₂ (Gs Rs T v₁) pa 𝒢a.col K v₂) (Real.exp K) ⌊Real.exp Y⌋₊ :=
    seg_lists hT₁ qa.bdd qa.inh (fun u => (qa.len u).trans (Hn hPn).1)
      (fun h1 h2 => 𝒢a.inherit h1 fun h3 => h2 (by rw [hR₂]; exact Or.inl h3)) (fun w hw => 𝒢a.bdd hw)
      (fun w hw => (𝒢a.count hw).trans (Hn hNa).1) hv₂
  have LB : Lists (segL R₂ (Gs Rs T v₁) pb 𝒢b.col K v₂) (Real.exp K) ⌊Real.exp Y⌋₊ :=
    seg_lists hT₁ qb.bdd qb.inh (fun u => (qb.len u).trans (Hn hPn).1)
      (fun h1 h2 => 𝒢b.inherit h1 fun h3 => h2 (by rw [hR₂]; exact Or.inr h3)) (fun w hw => 𝒢b.bdd hw)
      (fun w hw => (𝒢b.count hw).trans (Hn hNb).1) hv₂
  have seglen : ∀ {pre col : List Bool → List (ℝ → ℂ)} {n : ℕ}, (∀ u, (pre u).length ≤ Pn) →
      (n : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) → (∀ w ∈ Gs Rs T v₁, (col w).length ≤ n) → ∀ u,
      ((lst (segL R₂ (Gs Rs T v₁) pre col K v₂) u).length : ℝ) ≤ 2 * Real.exp y := by
    intro pre col n h1 h2 h3 u
    have k1 : (pre (u ++ v₂)).length ≤ Pn := h1 _
    have k2 : (segL R₂ (Gs Rs T v₁) pre col K v₂ false u).length ≤ n :=
      shf_prop (p := fun l => l.length ≤ n) (Nat.zero_le _)
        (frz_prop (G := Gs R₂ (Gs Rs T v₁) v₂) (p := fun l => l.length ≤ n) (h3 v₂ hv₂) fun w hw => h3 _ hw.2) u
    have k3 : (lst (segL R₂ (Gs Rs T v₁) pre col K v₂) u).length ≤ Pn + n := by
      show (pre (u ++ v₂) ++ segL R₂ (Gs Rs T v₁) pre col K v₂ false u).length ≤ Pn + n
      rw [List.length_append]
      exact add_le_add k1 k2
    have k4 : ((lst (segL R₂ (Gs Rs T v₁) pre col K v₂) u).length : ℝ) ≤ Pn + n := by exact_mod_cast k3
    linarith
  have nA : ∀ u, ∀ ψ ∈ lst (segL R₂ (Gs Rs T v₁) pa 𝒢a.col K v₂) u, Nice g ⌊Real.exp Y⌋₊ (Real.exp K) ψ :=
    seg_nice hv₂ (fun u ψ hψ => (qa.nice u ψ hψ).mono H2 le_rfl) fun w hw ψ hψ =>
      (nice_atom hB1 (acol_of_low (delayed_low hg hr₁ hT₁ 𝒢a w hw ψ hψ))).mono (Hn hNa).2 le_rfl
  have nB : ∀ u, ∀ ψ ∈ lst (segL R₂ (Gs Rs T v₁) pb 𝒢b.col K v₂) u, Nice g ⌊Real.exp Y⌋₊ (Real.exp K) ψ :=
    seg_nice hv₂ (fun u ψ hψ => (qb.nice u ψ hψ).mono H2 le_rfl) fun w hw ψ hψ =>
      (nice_atom hB1 (acol_of_low (delayed_low hg hr₁ hT₁ 𝒢b w hw ψ hψ))).mono (Hn hNb).2 le_rfl
  have hsubL : ∀ {L : Bool → List Bool → List (ℝ → ℂ)}, Lists L (Real.exp K) ⌊Real.exp Y⌋₊ → ∀ b u,
      lst L u ⊆ lst L (b :: u) := by
    intro L hL b u ψ hψ
    rcases List.mem_append.1 hψ with h | h
    · exact List.mem_append_left _ ((hL.inh true b u).subset h)
    · exact List.mem_append_right _ ((hL.inh false b u).subset h)
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hO
  -- cells of the segment as cells of the tree
  have hnw : ∀ (w : List Bool) (h : ℝ → ℂ),
      nw (ca (ca a r v₁) (cr r v₁) v₂) (cr (cr r v₁) v₂) w h = nw a r ((w ++ v₂) ++ v₁) h := by
    intro w h
    show nrm (ca (ca (ca a r v₁) (cr r v₁) v₂) (cr (cr r v₁) v₂) w) (cr (cr (cr r v₁) v₂) w) h =
      nrm (ca a r ((w ++ v₂) ++ v₁)) (cr r ((w ++ v₂) ++ v₁)) h
    simp only [ca_app, cr_app, List.append_assoc]
  have hdl : ∀ {f₀ : ℝ → ℂ} {pre col : List Bool → List (ℝ → ℂ)} {w : List Bool}, w ∈ gG Rs R₂ T v₁ v₂ →
      eLpNorm (nw (ca a r v₁) (cr r v₁) (w ++ v₂)
        (dly (ca a r v₁) (cr r v₁) f₀ pre K (col (w ++ v₂)) (w ++ v₂))) 2 ν0 ≤ 1 →
      eLpNorm (nw (ca (ca a r v₁) (cr r v₁) v₂) (cr (cr r v₁) v₂) w
        (dlL (ca (ca a r v₁) (cr r v₁) v₂) (cr (cr r v₁) v₂) f₀ (segL R₂ (Gs Rs T v₁) pre col K v₂) K w)) 2 ν0 ≤
          1 := by
    intro f₀ pre col w hw h
    have e : nw (ca (ca a r v₁) (cr r v₁) v₂) (cr (cr r v₁) v₂) w
        (dlL (ca (ca a r v₁) (cr r v₁) v₂) (cr (cr r v₁) v₂) f₀ (segL R₂ (Gs Rs T v₁) pre col K v₂) K w) =
        nw (ca a r v₁) (cr r v₁) (w ++ v₂)
          (dly (ca a r v₁) (cr r v₁) f₀ pre K (col (w ++ v₂)) (w ++ v₂)) := by
      rw [seg_dly hw]
      show nrm (ca (ca (ca a r v₁) (cr r v₁) v₂) (cr (cr r v₁) v₂) w) (cr (cr (cr r v₁) v₂) w) _ =
        nrm (ca (ca a r v₁) (cr r v₁) (w ++ v₂)) (cr (cr r v₁) (w ++ v₂)) _
      simp only [ca_app, cr_app, List.append_assoc]
    rw [e]
    exact h
  have hcnt : ∀ {l l' : List (ℝ → ℂ)}, (l.length : ℝ) ≤ 2 * Real.exp y → (l'.length : ℝ) ≤ Real.exp y →
      (l ++ l').length ≤ ⌊Real.exp Y⌋₊ := by
    intro l l' h1 h2
    refine Nat.le_floor ?_
    rw [List.length_append, Nat.cast_add]
    linarith
  have hinh₀ : ∀ i : Fin 4, i = 0 ∨ i = 1 → ∀ b u,
      (![oG U Rs R₂ v₁ v₂, oG V Rs R₂ v₁ v₂, lst (segL R₂ (Gs Rs T v₁) pa 𝒢a.col K v₂), lst (segL R₂ (Gs Rs T v₁) pb 𝒢b.col K v₂)] :
        Fin 4 → List Bool → List (ℝ → ℂ)) i u <+:
      (![oG U Rs R₂ v₁ v₂, oG V Rs R₂ v₁ v₂, lst (segL R₂ (Gs Rs T v₁) pa 𝒢a.col K v₂), lst (segL R₂ (Gs Rs T v₁) pb 𝒢b.col K v₂)] :
        Fin 4 → List Bool → List (ℝ → ℂ)) i (b :: u) := by
    intro i hi b u
    rcases hi with rfl | rfl
    · exact oG_inh U o1 hT b u
    · exact oG_inh V o3 hT b u
  have hinh' : ∀ (i : Fin 4) b u,
      (![oG U' Rs R₂ v₁ v₂, oG V' Rs R₂ v₁ v₂, oG Oa Rs R₂ v₁ v₂, oG Ob Rs R₂ v₁ v₂] : Fin 4 → List Bool → List (ℝ → ℂ)) i u <+:
      (![oG U' Rs R₂ v₁ v₂, oG V' Rs R₂ v₁ v₂, oG Oa Rs R₂ v₁ v₂, oG Ob Rs R₂ v₁ v₂] : Fin 4 → List Bool → List (ℝ → ℂ)) i (b :: u) := by
    intro i b u
    match i with
    | 0 => exact oG_inh U' o2 hT b u
    | 1 => exact oG_inh V' o4 hT b u
    | 2 => exact oG_inh Oa o5 hT b u
    | 3 => exact oG_inh Ob o6 hT b u
  refine { root := h0, sub := ?_, sub' := ?_, len := ?_, nice := ?_, nice' := ?_, bdd := ?_, bdd' := ?_,
           meas := mf, two := fun i w hw => ?_, e₂ := rfl, e₃ := rfl, h₂ := LA, h₃ := LB,
           inh₀ := hinh₀, inh' := hinh',
           d₂ := fun w hw => hdl hw (𝒢a.two hw.2), d₃ := fun w hw => hdl hw (𝒢b.two hw.2) }
  · intro i b u
    match i with
    | 0 => exact (oG_inh U o1 hT b u).subset
    | 1 => exact (oG_inh V o3 hT b u).subset
    | 2 => exact hsubL LA b u
    | 3 => exact hsubL LB b u
  · intro i b u
    match i with
    | 0 => exact (oG_inh U' o2 hT b u).subset
    | 1 => exact (oG_inh V' o4 hT b u).subset
    | 2 => exact (oG_inh Oa o5 hT b u).subset
    | 3 => exact (oG_inh Ob o6 hT b u).subset
  · intro i u
    match i with
    | 0 =>
      have h1 : ((oG U Rs R₂ v₁ v₂ u).length : ℝ) ≤ 2 * Real.exp y := by linarith [ol U u]
      exact hcnt h1 (ol U' u)
    | 1 =>
      have h1 : ((oG V Rs R₂ v₁ v₂ u).length : ℝ) ≤ 2 * Real.exp y := by linarith [ol V u]
      exact hcnt h1 (ol V' u)
    | 2 => exact hcnt (seglen qa.len hNa (fun w hw => 𝒢a.count hw) u) (ol Oa u)
    | 3 => exact hcnt (seglen qb.len hNb (fun w hw => 𝒢b.count hw) u) (ol Ob u)
  · intro i u
    match i with
    | 0 => exact on U u
    | 1 => exact on V u
    | 2 => exact nA u
    | 3 => exact nB u
  · intro i u
    match i with
    | 0 => exact on U' u
    | 1 => exact on V' u
    | 2 => exact on Oa u
    | 3 => exact on Ob u
  · intro i u
    match i with
    | 0 => exact ob U u
    | 1 => exact ob V u
    | 2 => exact LA.col hB1 u
    | 3 => exact LB.col hB1 u
  · intro i u
    match i with
    | 0 => exact ob U' u
    | 1 => exact ob V' u
    | 2 => exact ob Oa u
    | 3 => exact ob Ob u
  · rw [hnw]
    exact nf i _ (gG_mem hw)

/-! ### The proposition -/

/-- A conjunction whose first part is used in the proof of the second. -/
theorem and_use {P Q : Prop} (hp : P) (hq : P → Q) : P ∧ Q := ⟨hp, hq hp⟩

/-- The conclusion of Proposition 5.8 on the segment with root `v`, for the full arguments `Y₀, …, Y₃`: there are
base data `SegD` with `D_base = e^Λ`; the full arguments are the basic ones in the low roles and the delayed ones in
the high roles; and every family of use intervals of the segment has an active collection of path multiplicity at
most `D_base^4` with (11). -/
def SegOK (κ : Type*) (g K : ℕ) (c D₀ Λ η a r : ℝ) (T : Set (List Bool)) (ρ : List Bool → List Bool)
    (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ → ℂ) (Y : Fin 4 → List Bool → ℝ → ℂ) (v : List Bool) : Prop :=
  ∃ (G : Set (List Bool)) (M M' : Fin 4 → List Bool → List (ℝ → ℂ)) (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)),
    SegD g ⌊Real.exp Λ⌋₊ ⌊Real.exp Λ⌋₊ ⌊Real.exp Λ⌋₊ K (Real.exp K) (Real.exp K) (ca a r v) (cr r v) G M M' L₂ L₃ f ∧
    ((∀ w ∈ G, w ++ v ∈ T) ∧ (∀ (b : Bool) (w : List Bool), b :: w ∈ G → w ∈ G) ∧
      ∀ w, w ++ v ∈ T → ρ (w ++ v) = v → w ∈ G) ∧
    (∀ w ∈ G, ∀ y ∈ CC (ca a r v) (cr r v) w,
      Y 0 (w ++ v) y = Bar G (ca a r v) (cr r v) (f 0) (M 0) (M' 0) w y ∧
      Y 1 (w ++ v) y = Bar G (ca a r v) (cr r v) (f 1) (M 1) (M' 1) w y ∧
      Y 2 (w ++ v) y = dlL (ca a r v) (cr r v) (f 2) L₂ K w y -
        phys (M' 2 w) (cf (ca a r v) (cr r v) (f 2) w (M' 2 w)) y ∧
      Y 3 (w ++ v) y = dlL (ca a r v) (cr r v) (f 3) L₃ K w y -
        phys (M' 3 w) (cf (ca a r v) (cr r v) (f 3) w (M' 3 w)) y) ∧
    ∀ {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ},
      Cells (ca a r v) (cr r v) N J q A dp m → InRoot N J dp m → (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      (∀ n ∈ N, ∀ k ∈ J n, wd (dp n) (m n k) ++ v ∈ T ∧ ρ (wd (dp n) (m n k) ++ v) = v) →
      ∀ {kr : ℤ → κ → ℝ → ℝ → ℂ}, (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
      (∀ n k, Admissible (A n k) (q n) D₀ (kr n k)) →
      ∃ Ac : Finset (Σ _ : ℤ, κ), Ac ⊆ N.sigma (fun n => J n) ∧
        (∀ x ∈ Set.Ico (ca a r v) (ca a r v + cr r v),
          ((Ac.filter fun i => x ∈ Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1)).card : ℝ) ≤ Real.exp (4 * Λ)) ∧
        ∑ n ∈ N, ∑ k ∈ J n, q n * ‖FF (q n) (kr n k) σ (Y 0 (wd (dp n) (m n k) ++ v))
            (Y 1 (wd (dp n) (m n k) ++ v)) (Y 2 (wd (dp n) (m n k) ++ v)) (Y 3 (wd (dp n) (m n k) ++ v))‖ ≤
          ∑ i ∈ Ac, q i.1 *
            (min (16 * η) ‖FF (q i.1) (kr i.1 i.2) σ
                (Bar G (ca a r v) (cr r v) (f 0) (M 0) (M' 0) (wd (dp i.1) (m i.1 i.2)))
                (Bar G (ca a r v) (cr r v) (f 1) (M 1) (M' 1) (wd (dp i.1) (m i.1 i.2)))
                (Bar G (ca a r v) (cr r v) (f 2) (M 2) (M' 2) (wd (dp i.1) (m i.1 i.2)))
                (Bar G (ca a r v) (cr r v) (f 3) (M 3) (M' 3) (wd (dp i.1) (m i.1 i.2)))‖ +
              min (16 * η) ‖FF (q i.1) (kr i.1 i.2) σ
                (Bar G (ca a r v) (cr r v) (f 0) (M 0) (M' 0) (wd (dp i.1) (m i.1 i.2)))
                (Bar G (ca a r v) (cr r v) (f 1) (M 1) (M' 1) (wd (dp i.1) (m i.1 i.2)))
                (rol (ca a r v) (cr r v) (f 2) L₂ K (wd (dp i.1) (m i.1 i.2)))
                (Bar G (ca a r v) (cr r v) (f 3) (M 3) (M' 3) (wd (dp i.1) (m i.1 i.2)))‖ +
              min (16 * η) ‖FF (q i.1) (kr i.1 i.2) σ
                (Bar G (ca a r v) (cr r v) (f 0) (M 0) (M' 0) (wd (dp i.1) (m i.1 i.2)))
                (Bar G (ca a r v) (cr r v) (f 1) (M 1) (M' 1) (wd (dp i.1) (m i.1 i.2)))
                (Bar G (ca a r v) (cr r v) (f 2) (M 2) (M' 2) (wd (dp i.1) (m i.1 i.2)))
                (rol (ca a r v) (cr r v) (f 3) L₃ K (wd (dp i.1) (m i.1 i.2)))‖) +
            Real.exp (-Λ) * cr r v + 2 * (η * (K * cr r v))

/-- **Proposition 5.8 from the output of Proposition 5.6.**  There is a segment root `ρ w` for every cell `w` of the
tree; the roots have total length at most `21 r`; and (10), (11) hold on every segment. -/
theorem prop_5_8_base {κ : Type*} {g : ℕ} (hg : 5 ≤ g) {c D₀ : ℝ} (hc : 0 < c) (hD₀ : 0 ≤ D₀) (c₁ : ℕ) :
    ∃ K₀ : ℝ, 9 ≤ K₀ ∧ ∀ {K Pn Na Nb : ℕ} {X q₀ εa εb : ℝ}, K₀ ≤ (K : ℝ) → X ≤ K →
      (Pn : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) → (Na : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) →
      (Nb : ℝ) ≤ Real.exp ((K : ℝ) ^ c₁) → ∀ {a r : ℝ}, 0 < r → ∀ {T Rs : Set (List Bool)},
      (∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) →
      (∀ F' : Finset (List Bool), (∀ v ∈ F', v ∈ T ∧ sr Rs v = v) → ∑ v ∈ F', cr r v ≤ 7 * r) →
      ∀ {f : Fin 4 → ℝ → ℂ}, (∀ i, Measurable (f i)) → (∀ i, ∀ w ∈ T, eLpNorm (nw a r w (f i)) 2 ν0 ≤ 1) →
      ∀ (U U' V V' Oa Ob : Old g ⌊Real.exp X⌋₊ ⌊Real.exp X⌋₊ a r T),
      (U.Rst ⊆ Rs ∧ U'.Rst ⊆ Rs ∧ V.Rst ⊆ Rs ∧ V'.Rst ⊆ Rs ∧ Oa.Rst ⊆ Rs ∧ Ob.Rst ⊆ Rs) →
      ∀ {Pa Pb : List Bool → ℝ → ℂ},
      (∀ v ∈ T, sr Rs v = v → ∃ (pa pb : List Bool → List (ℝ → ℂ))
        (𝒢a : Delayed g Na Na q₀ D₀ εa (ca a r v) (cr r v) (Real.exp K) K Pn (Gs Rs T v) (f 2) pa)
        (𝒢b : Delayed g Nb Nb q₀ D₀ εb (ca a r v) (cr r v) (Real.exp K) K Pn (Gs Rs T v) (f 3) pb),
        (Pre g K Pn pa ∧ Pre g K Pn pb) ∧ ∀ w ∈ Gs Rs T v,
          Pa (w ++ v) = dly (ca a r v) (cr r v) (f 2) pa K (𝒢a.col w) w ∧
          Pb (w ++ v) = dly (ca a r v) (cr r v) (f 3) pb K (𝒢b.col w) w) →
      ∀ {Y : Fin 4 → List Bool → ℝ → ℂ}, (∀ w ∈ T, (Y 0 w = fun y => U.val (f 0) w y - U'.val (f 0) w y) ∧
        (Y 1 w = fun y => V.val (f 1) w y - V'.val (f 1) w y) ∧ (Y 2 w = fun y => Pa w y - Oa.val (f 2) w y) ∧
        Y 3 w = fun y => Pb w y - Ob.val (f 3) w y) →
      ∀ (σ : Equiv.Perm (Fin 4)) {η : ℝ}, 0 ≤ η → (∀ w ∈ T, ∀ {ker : ℝ → ℝ → ℂ} {u v : ℝ → ℂ},
        Opp (ca a r w) (cr r w) D₀ ker u v → ‖FF (cr r w) ker σ (Y 0 w) (Y 1 w) u v‖ ≤ η) →
      ∃ ρ : List Bool → List Bool, (∀ w ∈ T, ρ w ∈ T ∧ ρ w <:+ w ∧ ρ (ρ w) = ρ w) ∧
        (∀ F' : Finset (List Bool), (∀ v ∈ F', v ∈ T ∧ ρ v = v) → ∑ v ∈ F', cr r v ≤ 21 * r) ∧
        ∀ v ∈ T, ρ v = v → SegOK κ g K c D₀ ((K : ℝ) ^ (3 * c₁ + 4)) η a r T ρ σ f Y v := by
  obtain ⟨Λ₀, hΛ₀, hseg⟩ := prop_5_8_seg hg hc hD₀
  refine ⟨9 + Λ₀, by linarith, ?_⟩
  intro K Pn Na Nb X q₀ εa εb hK hX hPn hNa hNb a r hr T Rs hT hpack f mf nf U U' V V' Oa Ob hO Pa Pb hfit Y hY σ η
    hη hpair
  have hK9 : 9 ≤ (K : ℝ) := by linarith
  have hg1 : 1 ≤ g := by omega
  obtain ⟨n1, _, _⟩ := base_numbers hK9 c₁
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = (K : ℝ) ^ (3 * c₁ + 4) := ⟨_, rfl⟩
  rw [← hΛd] at n1
  have hΛ : Λ₀ ≤ Λ := by linarith
  -- the coarse stopping cells of the delayed fits, segment by segment
  have hch : ∀ v₁ : List Bool, ∃ R₂ : Set (List Bool), v₁ ∈ T → sr Rs v₁ = v₁ →
      ∃ (pa pb : List Bool → List (ℝ → ℂ))
        (𝒢a : Delayed g Na Na q₀ D₀ εa (ca a r v₁) (cr r v₁) (Real.exp K) K Pn (Gs Rs T v₁) (f 2) pa)
        (𝒢b : Delayed g Nb Nb q₀ D₀ εb (ca a r v₁) (cr r v₁) (Real.exp K) K Pn (Gs Rs T v₁) (f 3) pb),
        R₂ = 𝒢a.Rst ∪ 𝒢b.Rst ∧ (Pre g K Pn pa ∧ Pre g K Pn pb) ∧ ∀ w ∈ Gs Rs T v₁,
          Pa (w ++ v₁) = dly (ca a r v₁) (cr r v₁) (f 2) pa K (𝒢a.col w) w ∧
          Pb (w ++ v₁) = dly (ca a r v₁) (cr r v₁) (f 3) pb K (𝒢b.col w) w := by
    intro v₁
    by_cases h : v₁ ∈ T ∧ sr Rs v₁ = v₁
    · obtain ⟨pa, pb, 𝒢a, 𝒢b, h1, h2⟩ := hfit v₁ h.1 h.2
      exact ⟨𝒢a.Rst ∪ 𝒢b.Rst, fun _ _ => ⟨pa, pb, 𝒢a, 𝒢b, rfl, h1, h2⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose R₂ hR₂ using hch
  refine ⟨ro Rs R₂, fun w hw => ro_spec hT hw, fun F' hF' => ?_, ?_⟩
  · -- the total length
    have hin : ∀ v₁ ∈ T, sr Rs v₁ = v₁ → ∀ F : Finset (List Bool),
        (∀ u ∈ F, u ∈ Gs Rs T v₁ ∧ sr (R₂ v₁) u = u) → ∑ u ∈ F, cr (cr r v₁) u ≤ 3 * cr r v₁ := by
      intro v₁ h1 h2 F hF
      obtain ⟨pa, pb, 𝒢a, 𝒢b, e, _⟩ := hR₂ v₁ h1 h2
      have hr₁ := cr_pos hr v₁
      have hn0 : ∀ u, 0 ≤ cr (cr r v₁) u := fun u => (cr_pos hr₁ u).le
      have h3 : F ⊆ {[]} ∪ (F.filter (· ∈ 𝒢a.Rst) ∪ F.filter (· ∈ 𝒢b.Rst)) := by
        intro u hu
        have k1 := sr_mem (Rs := R₂ v₁) u
        rw [(hF u hu).2, e] at k1
        rcases k1 with k1 | k1 | k1
        · exact Finset.mem_union_left _ (Finset.mem_singleton.2 k1)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, k1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, k1⟩))
      have h5 : ∀ s t : Finset (List Bool), ∑ u ∈ s ∪ t, cr (cr r v₁) u ≤
          ∑ u ∈ s, cr (cr r v₁) u + ∑ u ∈ t, cr (cr r v₁) u := by
        intro s t
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => hn0 u)
      have h6 := 𝒢a.packing (F.filter (· ∈ 𝒢a.Rst)) fun u hu =>
        ⟨(hF u (Finset.mem_filter.1 hu).1).1, (Finset.mem_filter.1 hu).2⟩
      have h7 := 𝒢b.packing (F.filter (· ∈ 𝒢b.Rst)) fun u hu =>
        ⟨(hF u (Finset.mem_filter.1 hu).1).1, (Finset.mem_filter.1 hu).2⟩
      have h8 : ∑ u ∈ ({[]} : Finset (List Bool)), cr (cr r v₁) u = cr r v₁ := by
        rw [Finset.sum_singleton]
        show cr r v₁ * (1 / 2) ^ ([] : List Bool).length = cr r v₁
        rw [List.length_nil, pow_zero, mul_one]
      have h9 := Finset.sum_le_sum_of_subset_of_nonneg h3 fun u _ _ => hn0 u
      have h10 := h5 {[]} (F.filter (· ∈ 𝒢a.Rst) ∪ F.filter (· ∈ 𝒢b.Rst))
      have h11 := h5 (F.filter (· ∈ 𝒢a.Rst)) (F.filter (· ∈ 𝒢b.Rst))
      linarith
    have h := ro_pack (a := 0) hr hT (C₁ := 7) (C₂ := 3) (by norm_num) hpack hin F' hF'
    linarith
  -- one segment
  intro v hv hvρ
  obtain ⟨v₁, v₂, hvv, hv₁, hs₁, hs, hv₂, hs₂⟩ := ro_parts hT hv hvρ
  obtain ⟨pa, pb, 𝒢a, 𝒢b, e, ⟨qa, qb⟩, hval⟩ := hR₂ v₁ hv₁ hs₁
  have e1 : ca a r v = ca (ca a r v₁) (cr r v₁) v₂ := by rw [ca_app, hvv]
  have e2 : cr r v = cr (cr r v₁) v₂ := by rw [cr_app, hvv]
  have hs₂' := hs₂
  rw [e] at hs₂'
  have hD := seg_data hg1 hK9 hX hPn hNa hNb hr hT mf nf U U' V V' Oa Ob hO 𝒢a 𝒢b qa qb hv₂ hs₂'
  rw [← hΛd, ← e1, ← e2, ← e] at hD
  have hrv := cr_pos hr v
  rw [← hΛd]
  have hW : ∀ w : List Bool, (w ++ v₂) ++ v₁ = w ++ v := fun w => by rw [hvv, List.append_assoc]
  -- coefficients on the cells
  have hcf : ∀ (f₀ : ℝ → ℂ) (w : List Bool) (l : List (ℝ → ℂ)),
      cf (ca a r v) (cr r v) f₀ w l = cf a r f₀ (w ++ v) l := by
    intro f₀ w l
    unfold LocalFit.cf
    rw [ca_app, cr_app]
  have hOv : ∀ (O : Old g ⌊Real.exp X⌋₊ ⌊Real.exp X⌋₊ a r T) (f₀ : ℝ → ℂ), ∀ w ∈ gG Rs (R₂ v₁) T v₁ v₂, ∀ y,
      phys (oG O Rs (R₂ v₁) v₁ v₂ w) (cf (ca a r v) (cr r v) f₀ w (oG O Rs (R₂ v₁) v₁ v₂ w)) y =
        O.val f₀ (w ++ v) y := by
    intro O f₀ w hw y
    rw [hcf, oG_on O hw, hW]
    first
      | done
      | rfl
  have hdl : ∀ {f₀ : ℝ → ℂ} {pre col : List Bool → List (ℝ → ℂ)} {w : List Bool}, w ∈ gG Rs (R₂ v₁) T v₁ v₂ →
      dlL (ca a r v) (cr r v) f₀ (segL (R₂ v₁) (Gs Rs T v₁) pre col K v₂) K w =
        dly (ca a r v₁) (cr r v₁) f₀ pre K (col (w ++ v₂)) (w ++ v₂) := by
    intro f₀ pre col w hw
    rw [e1, e2]
    exact seg_dly hw
  -- the cells of the segment
  have hG : ∀ w, w ++ v ∈ T → ro Rs R₂ (w ++ v) = v → w ∈ gG Rs (R₂ v₁) T v₁ v₂ := by
    intro w h1 h2
    rw [hvv] at h1 h2 hs
    exact ro_cells hs hs₂ hT h1 h2
  refine ⟨_, _, _, _, _, hD, ⟨fun w hw => ?_, fun b w h => gG_parent hT h, hG⟩, ?_⟩
  · rw [← hW]
    exact gG_mem hw
  refine and_use (fun w hw y _ => ?_) fun hX => ?_
  · have hwT' : w ++ v ∈ T := by
      rw [← hW]
      exact gG_mem hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [bar_eq _ _ hw y]
      show Y 0 (w ++ v) y = phys (oG U Rs (R₂ v₁) v₁ v₂ w) (cf (ca a r v) (cr r v) (f 0) w (oG U Rs (R₂ v₁) v₁ v₂ w)) y -
        phys (oG U' Rs (R₂ v₁) v₁ v₂ w) (cf (ca a r v) (cr r v) (f 0) w (oG U' Rs (R₂ v₁) v₁ v₂ w)) y
      rw [hOv U (f 0) w hw y, hOv U' (f 0) w hw y, (hY _ hwT').1]
    · rw [bar_eq _ _ hw y]
      show Y 1 (w ++ v) y = phys (oG V Rs (R₂ v₁) v₁ v₂ w) (cf (ca a r v) (cr r v) (f 1) w (oG V Rs (R₂ v₁) v₁ v₂ w)) y -
        phys (oG V' Rs (R₂ v₁) v₁ v₂ w) (cf (ca a r v) (cr r v) (f 1) w (oG V' Rs (R₂ v₁) v₁ v₂ w)) y
      rw [hOv V (f 1) w hw y, hOv V' (f 1) w hw y, (hY _ hwT').2.1]
    · have h2 := (hval (w ++ v₂) hw.2).1
      rw [hW] at h2
      show Y 2 (w ++ v) y = _ - phys (oG Oa Rs (R₂ v₁) v₁ v₂ w)
        (cf (ca a r v) (cr r v) (f 2) w (oG Oa Rs (R₂ v₁) v₁ v₂ w)) y
      rw [hOv Oa (f 2) w hw y, hdl hw, (hY _ hwT').2.2.1, h2]
    · have h2 := (hval (w ++ v₂) hw.2).2
      rw [hW] at h2
      show Y 3 (w ++ v) y = _ - phys (oG Ob Rs (R₂ v₁) v₁ v₂ w)
        (cf (ca a r v) (cr r v) (f 3) w (oG Ob Rs (R₂ v₁) v₁ v₂ w)) y
      rw [hOv Ob (f 3) w hw y, hdl hw, (hY _ hwT').2.2.2, h2]
  intro N J q A dp m hC hR hq0 hq hwT kr hkr hadm
  have hΛ1 : 1 ≤ Λ := hΛ₀.trans hΛ
  have hfl : ((⌊Real.exp Λ⌋₊ : ℕ) : ℝ) ≤ Real.exp Λ := Nat.floor_le (Real.exp_pos _).le
  have hH2 : 2 ≤ ⌊Real.exp Λ⌋₊ := Nat.le_floor (by
    have := Real.add_one_le_exp Λ
    push_cast
    linarith)
  have hHΛ : Real.log (⌊Real.exp Λ⌋₊ : ℕ) ≤ Λ := by
    have h4 : 0 < ⌊Real.exp Λ⌋₊ := by omega
    have h5 := Real.log_le_log (by exact_mod_cast h4) hfl
    rwa [Real.log_exp] at h5
  exact hseg Λ hΛ hH2 hHΛ hfl (Real.exp_pos _).le (Real.exp_le_exp.2 n1) (Real.one_le_exp (by linarith)) hrv hC hR hq0
    hq hD (fun n hn k hk => hG _ (hwT n hn k hk).1 (hwT n hn k hk).2) hkr hadm σ
    (X₀ := fun w => Y 0 (w ++ v)) (X₁ := fun w => Y 1 (w ++ v)) (X₂ := fun w => Y 2 (w ++ v))
    (X₃ := fun w => Y 3 (w ++ v))
    (fun w hw y hy => (hX w hw y hy).1) (fun w hw y hy => (hX w hw y hy).2.1)
    (fun w hw y hy => (hX w hw y hy).2.2.1) (fun w hw y hy => (hX w hw y hy).2.2.2) hη
    (fun w hw {ker u u'} hOpp => by
      have hwT' : w ++ v ∈ T := by
        rw [← hW]
        exact gG_mem hw
      rw [ca_app, cr_app] at hOpp
      rw [cr_app]
      exact hpair (w ++ v) hwT' hOpp)

/-! ### From Theorem 4.7 -/

section Main

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

/-- The arguments (9): the two low increments and the two new differences. -/
def Yt (G : List Bool → ℕ → ℝ → ℂ) (s₀ t sa sb : ℕ) (Pa Pb : List Bool → ℝ → ℂ) : Fin 4 → List Bool → ℝ → ℂ :=
  ![fun w => inc (G w) s₀, fun w => inc (G w) t, fun w => nwa (G w) sa (Pa w), fun w => nwa (G w) sb (Pb w)]

/-- The estimates for six pairs give those for all pairs of different arguments. -/
theorem six_all {r η : ℝ} {ker : ℝ → ℝ → ℂ} {u v : ℝ → ℂ} {Y : Fin 4 → ℝ → ℂ}
    (h : ∀ τ : Equiv.Perm (Fin 4), ‖FF r ker τ (Y 0) (Y 1) u v‖ ≤ η ∧ ‖FF r ker τ (Y 0) (Y 2) u v‖ ≤ η ∧
      ‖FF r ker τ (Y 0) (Y 3) u v‖ ≤ η ∧ ‖FF r ker τ (Y 1) (Y 2) u v‖ ≤ η ∧ ‖FF r ker τ (Y 1) (Y 3) u v‖ ≤ η ∧
        ‖FF r ker τ (Y 2) (Y 3) u v‖ ≤ η) (τ : Equiv.Perm (Fin 4)) (i j : Fin 4) (hij : i ≠ j) :
    ‖FF r ker τ (Y i) (Y j) u v‖ ≤ η := by
  have key : ∀ P Q : ℝ → ℂ, (∀ τ, ‖FF r ker τ P Q u v‖ ≤ η) → ‖FF r ker τ Q P u v‖ ≤ η := fun P Q g => by
    rw [LocalFit.FF_swap]
    exact g _
  match i, j, hij with
  | 0, 0, hij => exact absurd rfl hij
  | 0, 1, _ => exact (h τ).1
  | 0, 2, _ => exact (h τ).2.1
  | 0, 3, _ => exact (h τ).2.2.1
  | 1, 0, _ => exact key _ _ fun τ => (h τ).1
  | 1, 1, hij => exact absurd rfl hij
  | 1, 2, _ => exact (h τ).2.2.2.1
  | 1, 3, _ => exact (h τ).2.2.2.2.1
  | 2, 0, _ => exact key _ _ fun τ => (h τ).2.1
  | 2, 1, _ => exact key _ _ fun τ => (h τ).2.2.2.1
  | 2, 2, hij => exact absurd rfl hij
  | 2, 3, _ => exact (h τ).2.2.2.2.2
  | 3, 0, _ => exact key _ _ fun τ => (h τ).2.2.1
  | 3, 1, _ => exact key _ _ fun τ => (h τ).2.2.2.2.1
  | 3, 2, _ => exact key _ _ fun τ => (h τ).2.2.2.2.2
  | 3, 3, hij => exact absurd rfl hij

/-- **Propositions 5.6 and 5.8 for the tuples of Lemma 5.5**, from Theorem 4.7.  `k = k_t`; the delay `K` is
polynomial in `k`, and `D_base = exp(K^{3 c₁ + 4})`.  The original form on a use interval is replaced by the one
with the arguments (9), and on every segment the latter is reduced to the active minimum. -/
theorem prop_5_8_tuple {κ : Type*} (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) : ∃ C c₁ e : ℕ, 1 ≤ C ∧ ∀ (q₀ D₀ : ℝ), 2 < q₀ → 1 ≤ D₀ → ∃ K₀ : ℝ, 9 ≤ K₀ ∧
    ∀ Kk : ℝ, K₀ ≤ Kk → ∃ Nn : ℕ → ℕ, (∀ m, (Nn m : ℝ) ≤ Real.exp (kk Kk (C + 1) m ^ C)) ∧
      ∀ {a r : ℝ}, 0 < r → ∀ (T : Set (List Bool)), (∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) →
      ∀ {F : Fin 4 → ℝ → ℂ}, (∀ e, Measurable (F e)) →
      (∀ e, MemLp (F e) 2 ((volume : Measure ℝ).restrict (MeanZero.Ro a r))) →
      (∀ e, ∀ w ∈ T, eLpNorm (nw a r w (F e)) (ENNReal.ofReal q₀) ν0 ≤ 1) →
      ∃ 𝒜 : MeanZero.LevF g Nn q₀ D₀ Kk C a r T F,
        (∀ w ∈ T, Levels (ca a r w) (cr r w) q₀ D₀ Kk C F (MeanZero.lvv 𝒜 w)) ∧
        ∀ {s₀ t : ℕ}, 1 ≤ s₀ → s₀ < t → 12 ≤ t → slotOf s₀ ≠ slotOf t →
        ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
        ∃ (σ : Equiv.Perm (Fin 4)) (sa sb K : ℕ) (Pa Pb : List Bool → ℝ → ℂ) (ρ : List Bool → List Bool),
          σ 0 = slotOf s₀ ∧ σ 1 = slotOf t ∧ σ 2 = slotOf sa ∧ σ 3 = slotOf sb ∧
          (K : ℝ) ≤ (kk Kk (C + 1) t ^ (3 * C + 2)) ^ e ∧ kk Kk (C + 1) t ^ (3 * C + 2) ≤ K ∧
          -- the segments
          (∀ w ∈ T, ρ w ∈ T ∧ ρ w <:+ w ∧ ρ (ρ w) = ρ w) ∧
          (∀ F' : Finset (List Bool), (∀ v ∈ F', v ∈ T ∧ ρ v = v) → ∑ v ∈ F', cr r v ≤ 21 * r) ∧
          (∀ v ∈ T, ρ v = v → SegOK κ g K c D₀ ((K : ℝ) ^ (3 * c₁ + 4))
            (Real.exp (-(kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7))))) a r T ρ σ
            (fun i => F (σ i)) (Yt (MeanZero.lvv 𝒜) s₀ t sa sb Pa Pb) v) ∧
          -- the pair estimates for the arguments (9)
          (∀ w ∈ T, ∀ {ker : ℝ → ℝ → ℂ} {u v : ℝ → ℂ}, Opp (ca a r w) (cr r w) D₀ ker u v →
            ∀ (τ : Equiv.Perm (Fin 4)) (i j : Fin 4), i ≠ j →
              ‖FF (cr r w) ker τ (Yt (MeanZero.lvv 𝒜) s₀ t sa sb Pa Pb i w) (Yt (MeanZero.lvv 𝒜) s₀ t sa sb Pa Pb j w)
                u v‖ ≤ Real.exp (-(kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7))))) ∧
          -- the replacement of (8) by (9)
          ∀ {N' : Finset ℤ}, N' ⊆ N →
          ∀ {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, Cells a r N' J q A dp m →
          InRoot N' J dp m → (∀ n ∈ N', ∀ k ∈ J n, wd (dp n) (m n k) ∈ T) →
          ∀ {kr : ℤ → κ → ℝ → ℝ → ℂ}, (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
          (∀ n k, Admissible (A n k) (q n) D₀ (kr n k)) →
            ∑ n ∈ N', ∑ k ∈ J n, q n *
              ‖LocalForm.HI (q n) (kr n k) (tup F (MeanZero.lvv 𝒜 (wd (dp n) (m n k))) t s₀) -
                FF (q n) (kr n k) σ (Yt (MeanZero.lvv 𝒜) s₀ t sa sb Pa Pb 0 (wd (dp n) (m n k)))
                  (Yt (MeanZero.lvv 𝒜) s₀ t sa sb Pa Pb 1 (wd (dp n) (m n k)))
                  (Yt (MeanZero.lvv 𝒜) s₀ t sa sb Pa Pb 2 (wd (dp n) (m n k)))
                  (Yt (MeanZero.lvv 𝒜) s₀ t sa sb Pa Pb 3 (wd (dp n) (m n k)))‖ ≤
              7 * (Real.exp (-(kk Kk (C + 1) t ^ (3 * C + 2))) * r) := by
  obtain ⟨C, c₁, e, hC, h56⟩ := MeanZero.prop_5_6_tuple (κ := κ) hLSS hg hc hc2
  refine ⟨C, c₁, e, hC, fun q₀ D₀ hq₀ hD₀ => ?_⟩
  obtain ⟨K₁, hK₁, h56⟩ := h56 q₀ D₀ hq₀ hD₀
  obtain ⟨K₂, hK₂, h58⟩ := prop_5_8_base (κ := κ) hg hc (by linarith : 0 ≤ D₀) c₁
  refine ⟨K₁ + K₂, by linarith, fun Kk hKk => ?_⟩
  obtain ⟨Nn, hNn, h56⟩ := h56 Kk (by linarith)
  refine ⟨Nn, hNn, ?_⟩
  intro a r hr T hT F mF lF nF
  obtain ⟨𝒜, hLv, h56⟩ := h56 hr T hT mF lF nF
  refine ⟨𝒜, hLv, ?_⟩
  intro s₀ t hs hst ht hne N q hq0 hq
  obtain ⟨σ, sa, sb, s0, s1, s2, s3, _, _, _, _, K, Pn, Na, Nb, εb, Ma, Mb, k1, k2, _, _, k5, k6, k7, Rs, Pa, Pb, _,
    _, p3, p4, ⟨U, U', V, V', Oa, Ob, hO, hval⟩, hpair, _, hrep⟩ := h56 hs hst ht hne (N := N) hq0 hq
  have hKk1 : 1 ≤ Kk := by linarith
  have hkt : Kk ≤ kk Kk (C + 1) t := LocalFit.kk_ge hKk1 (Nat.succ_le_succ (Nat.zero_le C)) t
  have hkX : kk Kk (C + 1) t ≤ kk Kk (C + 1) t ^ (3 * C + 2) := by
    have h1 : 1 ≤ kk Kk (C + 1) t := hKk1.trans hkt
    calc kk Kk (C + 1) t = kk Kk (C + 1) t ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  have hKK : K₂ ≤ (K : ℝ) := by linarith
  -- the inputs by role
  have hsl : slotOf sa = σ 2 ∧ slotOf sb = σ 3 ∧ slotOf s₀ = σ 0 ∧ slotOf t = σ 1 :=
    ⟨s2.symm, s3.symm, s0.symm, s1.symm⟩
  rw [hsl.1, hsl.2.1] at p4
  rw [hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2] at hval
  obtain ⟨ρ, r1, r2, r3⟩ := h58 hKK k2 k5 k6 k7 hr hT p3 (f := fun i => F (σ i)) (fun i => mF (σ i))
    (fun i w hw => LocalFit.two_of_q hq₀ (nF (σ i) w hw)) U U' V V' Oa Ob hO p4
    (Y := Yt (MeanZero.lvv 𝒜) s₀ t sa sb Pa Pb) (fun w hw => hval w hw) σ
    (η := Real.exp (-(kk Kk (C + 1) t ^ (1 / (2 * ((C + 1 : ℕ) : ℝ) ^ 7))))) (Real.exp_pos _).le
    (fun w hw {ker u v} hOpp => (hpair w hw hOpp σ).1)
  exact ⟨σ, sa, sb, K, Pa, Pb, ρ, s0, s1, s2, s3, k1, k2, r1, r2, r3, fun w hw {ker u v} hOpp τ i j hij =>
    six_all (Y := fun i => Yt (MeanZero.lvv 𝒜) s₀ t sa sb Pa Pb i w) (fun τ => hpair w hw hOpp τ) τ i j hij, fun {N'} hN' {J A dp m} hCe hR hJT {kr} hkr hadm =>
    hrep hN' hCe hR hJT hkr hadm⟩

end Main

end

end TrilinearHilbert.Manuscript.Bands

/-!
# The leading update levels, and sums over segments (pp. 37–39)

"For the finitely many leading levels the same assertion holds with the factor `η` omitted."  "For each fixed leading
level, all budgets and the multiplicity in (10) are fixed constants.  Local absolute `L²` estimates and bounded
sizes thus give a bound independent of the number of depths."

* `ff_abs` — the local absolute estimate with exponents `(2,2,2,2)`;
* `last_any`, `tup_any` — the arguments (8) at every level, also for positions not yet updated;
* `Jr`, `sum_roots`, **`seg_total`** — a bound on every segment gives a bound on the root;
* `ok_bound` — on one segment the active minimum is at most a constant times the length;
* **`lead_levels`** — the bound for every tuple with `t ≤ t₀`, independent of the number of depths, from
  `LengSahSawhney`.
-/

namespace TrilinearHilbert.Manuscript.Bands

open MeasureTheory Finset
open MeanZero (SK Cells InRoot wd wd_length wd_sub cells_sub Ns Js ds ms Old lev_old trH LevF lvv hi_FF Ro Pre Gs sr
  old_numbers one_le_kk)
open VonNeumann (nrm Admissible T16 hm)
open Decomposition (ν0)
open LocalFit (FF L2 Opp nw ca cr cr_pos dly Delayed inc rsd tup nwa gz gz_zero Res res_eq res_none slotOf kk kk_ge
  kk_mono Levels last_update perm01 form_eq_FF gz_two inc_two inc_l2 two_of_q slotOf_sub)
open scoped Classical ENNReal

noncomputable section

/-! ### The absolute estimate -/

/-- **The local absolute estimate**: arguments of normalized `L²` size at most two. -/
theorem ff_abs {a r D₀ : ℝ} {w : ℝ → ℝ → ℂ} (hr : 0 < r) (hw : Admissible a r D₀ w) (hD : 0 ≤ D₀)
    (σ : Equiv.Perm (Fin 4)) {P Q u v : ℝ → ℂ} (hP : L2 a r P) (hQ : L2 a r Q) (hu : L2 a r u) (hv : L2 a r v)
    (sP : eLpNorm (nrm a r P) 2 ν0 ≤ 2) (sQ : eLpNorm (nrm a r Q) 2 ν0 ≤ 2)
    (su : eLpNorm (nrm a r u) 2 ν0 ≤ 2) (sv : eLpNorm (nrm a r v) 2 ν0 ≤ 2) : ‖FF r w σ P Q u v‖ ≤ 16 * D₀ := by
  have mP := LocalFit.nrm_meas hP.1 a r
  have mQ := LocalFit.nrm_meas hQ.1 a r
  have mu := LocalFit.nrm_meas hu.1 a r
  have mv := LocalFit.nrm_meas hv.1 a r
  rw [LocalFit.FF_eq hr hw σ hP hQ hu hv]
  have h1 := (Detect.Fm_le (σ 0) (σ 1) (σ 2) (σ 3) (Detect.nW a r w) (nrm a r P) (nrm a r Q) (nrm a r u)
    (nrm a r v)).trans (Detect.G22 (Detect.ker_of (Detect.nW_adm hr hw))
      (Detect.slots_ne σ (by decide : (0 : Fin 4) ≠ 3)) (Detect.slots_ne σ (by decide : (1 : Fin 4) ≠ 2)) mP mQ mu mv)
  rw [Detect.N2_eq mP, Detect.N2_eq mQ, Detect.N2_eq mu, Detect.N2_eq mv] at h1
  have h2 := h1.trans (mul_le_mul' (le_refl (ENNReal.ofReal D₀)) (mul_le_mul' (mul_le_mul' sP sv) (mul_le_mul' sQ su)))
  have e : ENNReal.ofReal D₀ * ((2 * 2) * (2 * 2)) = ENNReal.ofReal (16 * D₀) := by
    rw [mul_comm (16 : ℝ) D₀, ENNReal.ofReal_mul hD, ENNReal.ofReal_ofNat]
    congr 1
    norm_num
  rw [e, ← ofReal_norm] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hD)).1 h2

theorem tri_mul {q : ℝ} (hq : 0 ≤ q) (z z' : ℂ) : q * ‖z‖ ≤ q * ‖z - z'‖ + q * ‖z'‖ := by
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hq
  calc ‖z‖ = ‖(z - z') + z'‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - z'‖ + ‖z'‖ := norm_add_le _ _

/-! ### The arguments (8) at every level -/

/-- **Each position is the input minus its last update**, or the input itself. -/
theorem last_any (t : ℕ) (e : Fin 4) :
    ∃ m : ℕ, m ≤ t ∧ (1 ≤ m → slotOf m = e) ∧ ∀ (F : Fin 4 → ℝ → ℂ) (G : ℕ → ℝ → ℂ),
      Res F G t e = fun y => F e y - gz G m y := by
  by_cases h : ∃ m, m < t ∧ t ≤ m + 4 ∧ slotOf m = e
  · obtain ⟨m, h1, h2, h3⟩ := h
    refine ⟨m, h1.le, fun _ => h3, fun F G => ?_⟩
    rw [← h3, res_eq t m h1 h2]
    first
      | done
      | rfl
  · have ht : t < 4 := by
      by_contra h4
      exact h (last_update (not_lt.1 h4) e)
    refine ⟨0, Nat.zero_le t, fun h1 => absurd h1 (by norm_num), fun F G => ?_⟩
    rw [res_none t e fun m hm h1 => h ⟨m, hm, by omega, h1⟩, gz_zero]
    funext y
    exact (sub_zero _).symm

/-- **The arguments (8)** with the low positions first, at every level. -/
theorem tup_any {F : Fin 4 → ℝ → ℂ} {G : ℕ → ℝ → ℂ} {s₀ t : ℕ} {σ : Equiv.Perm (Fin 4)} {R₂ R₃ : ℝ → ℂ}
    (h0 : σ 0 = slotOf s₀) (h1 : σ 1 = slotOf t) (h2 : Res F G t (σ 2) = R₂) (h3 : Res F G t (σ 3) = R₃)
    (r₀ : ℝ) (w : ℝ → ℝ → ℂ) : LocalForm.HI r₀ w (tup F G t s₀) = FF r₀ w σ (inc G s₀) (inc G t) R₂ R₃ := by
  have e0 : tup F G t s₀ (σ 0) = inc G s₀ := by
    have hne : σ 0 ≠ slotOf t := by
      rw [← h1]
      exact Detect.slots_ne σ (by decide)
    unfold LocalFit.tup
    rw [Function.update_of_ne hne, h0, Function.update_self]
  have e1 : tup F G t s₀ (σ 1) = inc G t := by
    unfold LocalFit.tup
    rw [h1, Function.update_self]
  have ee : ∀ {k : Fin 4}, k ≠ 0 → k ≠ 1 → tup F G t s₀ (σ k) = Res F G t (σ k) := by
    intro k k0 k1
    have n0 : σ k ≠ slotOf s₀ := by
      rw [← h0]
      exact Detect.slots_ne σ k0
    have n1 : σ k ≠ slotOf t := by
      rw [← h1]
      exact Detect.slots_ne σ k1
    unfold LocalFit.tup
    rw [Function.update_of_ne n1, Function.update_of_ne n0]
  rw [form_eq_FF r₀ w σ, e0, e1, ee (by decide : (2 : Fin 4) ≠ 0) (by decide), ee (by decide : (3 : Fin 4) ≠ 0)
    (by decide), h2, h3]

/-! ### Sums over segments -/

section Total

variable {κ : Type*} {N : Finset ℤ} {J : ℤ → Finset κ} {q : ℤ → ℝ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}
  {a r : ℝ} {T : Set (List Bool)} {ρ : List Bool → List Bool}

/-- The use intervals with segment root `v`. -/
def Jr (ρ : List Bool → List Bool) (J : ℤ → Finset κ) (dp : ℤ → ℕ) (m : ℤ → κ → ℤ) (v : List Bool) (n : ℤ) :
    Finset κ := (Js J dp m v n).filter fun k => ρ (wd (dp n) (m n k)) = v

/-- **A sum over the use intervals, by segments.** -/
theorem sum_roots (hsuf : ∀ w ∈ T, ρ w <:+ w) (hwT : ∀ n ∈ N, ∀ k ∈ J n, wd (dp n) (m n k) ∈ T)
    (f : ℤ → κ → ℝ) : ∑ n ∈ N, ∑ k ∈ J n, f n k =
      ∑ v ∈ N.biUnion (fun n => (J n).image fun k => ρ (wd (dp n) (m n k))), ∑ n ∈ Ns N dp v,
        ∑ k ∈ Jr ρ J dp m v n, f n k := by
  have h1 : ∀ v, ∑ n ∈ Ns N dp v, ∑ k ∈ Jr ρ J dp m v n, f n k =
      ∑ n ∈ N, ∑ k ∈ J n, if ρ (wd (dp n) (m n k)) = v then f n k else 0 := by
    intro v
    have hs : ∀ n ∈ N, ∀ k ∈ J n, ρ (wd (dp n) (m n k)) = v → v <:+ wd (dp n) (m n k) := by
      intro n hn k hk h
      rw [← h]
      exact hsuf _ (hwT n hn k hk)
    unfold MeanZero.Ns
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases h : v.length ≤ dp n
    · rw [if_pos h, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
      constructor
      · intro hk
        obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 g1).1, g2⟩
      · intro hk
        obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨g1, hs n hn k g1 g2⟩, g2⟩
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun k hk => if_neg fun h2 => h ?_
      have h3 := (hs n hn k hk h2).length_le
      rwa [wd_length] at h3
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_ite_eq, if_pos]
  exact Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_image.2 ⟨k, hk, rfl⟩⟩

/-- A bound `β |v|` for the forms on the segment with root `v`. -/
def SegB (κ : Type*) (q : ℤ → ℝ) (c D₀ a r β : ℝ) (T : Set (List Bool)) (ρ : List Bool → List Bool)
    (σ : Equiv.Perm (Fin 4)) (Y : Fin 4 → List Bool → ℝ → ℂ) (v : List Bool) : Prop :=
  ∀ {N : Finset ℤ} {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ},
    Cells (ca a r v) (cr r v) N J q A dp m → InRoot N J dp m →
    (∀ n ∈ N, ∀ k ∈ J n, wd (dp n) (m n k) ++ v ∈ T ∧ ρ (wd (dp n) (m n k) ++ v) = v) →
    ∀ {kr : ℤ → κ → ℝ → ℝ → ℂ}, (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
    (∀ n k, Admissible (A n k) (q n) D₀ (kr n k)) →
    ∑ n ∈ N, ∑ k ∈ J n, q n * ‖FF (q n) (kr n k) σ (Y 0 (wd (dp n) (m n k) ++ v))
      (Y 1 (wd (dp n) (m n k) ++ v)) (Y 2 (wd (dp n) (m n k) ++ v)) (Y 3 (wd (dp n) (m n k) ++ v))‖ ≤ β * cr r v

/-- **From the segments to the root.** -/
theorem seg_total {c D₀ β Pk : ℝ} (hβ : 0 ≤ β) (hρ : ∀ w ∈ T, ρ w ∈ T ∧ ρ w <:+ w ∧ ρ (ρ w) = ρ w)
    (hpack : ∀ F' : Finset (List Bool), (∀ v ∈ F', v ∈ T ∧ ρ v = v) → ∑ v ∈ F', cr r v ≤ Pk * r)
    {σ : Equiv.Perm (Fin 4)} {Y : Fin 4 → List Bool → ℝ → ℂ}
    (hseg : ∀ v ∈ T, ρ v = v → SegB κ q c D₀ a r β T ρ σ Y v) (hC : Cells a r N J q A dp m) (hR : InRoot N J dp m)
    (hwT : ∀ n ∈ N, ∀ k ∈ J n, wd (dp n) (m n k) ∈ T) {kr : ℤ → κ → ℝ → ℝ → ℂ}
    (hkr : ∀ n k, SK (A n k) (q n) c D₀ (kr n k)) (hadm : ∀ n k, Admissible (A n k) (q n) D₀ (kr n k)) :
    ∑ n ∈ N, ∑ k ∈ J n, q n * ‖FF (q n) (kr n k) σ (Y 0 (wd (dp n) (m n k))) (Y 1 (wd (dp n) (m n k)))
      (Y 2 (wd (dp n) (m n k))) (Y 3 (wd (dp n) (m n k)))‖ ≤ β * (Pk * r) := by
  rw [sum_roots (dp := dp) (m := m) (fun w hw => (hρ w hw).2.1) hwT]
  obtain ⟨V, hV⟩ : ∃ V, V = N.biUnion fun n => (J n).image fun k => ρ (wd (dp n) (m n k)) := ⟨_, rfl⟩
  rw [← hV]
  have hVT : ∀ v ∈ V, v ∈ T ∧ ρ v = v := by
    intro v hv
    rw [hV] at hv
    obtain ⟨n, hn, h1⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨(hρ _ (hwT n hn k hk)).1, (hρ _ (hwT n hn k hk)).2.2⟩
  have hone : ∀ v ∈ V, ∑ n ∈ Ns N dp v, ∑ k ∈ Jr ρ J dp m v n, q n * ‖FF (q n) (kr n k) σ
      (Y 0 (wd (dp n) (m n k))) (Y 1 (wd (dp n) (m n k))) (Y 2 (wd (dp n) (m n k)))
        (Y 3 (wd (dp n) (m n k)))‖ ≤ β * cr r v := by
    intro v hv
    have hJJ : ∀ n, Jr ρ J dp m v n ⊆ Js J dp m v n := fun n => Finset.filter_subset _ _
    have hC0 := cells_sub hC v
    have hCv : Cells (ca a r v) (cr r v) (Ns N dp v) (Jr ρ J dp m v) q A (ds dp v) (ms dp m v) :=
      ⟨hC0.size, fun n hn k hk => hC0.pos n hn k (hJJ n hk), hC0.inj, hC0.disj⟩
    have hRv : InRoot (Ns N dp v) (Jr ρ J dp m v) (ds dp v) (ms dp m v) := fun n hn k hk =>
      MeanZero.root_sub hR v n hn k (hJJ n hk)
    have hword : ∀ n ∈ Ns N dp v, ∀ k ∈ Jr ρ J dp m v n,
        wd (dp n) (m n k) = wd (ds dp v n) (ms dp m v n k) ++ v := fun n hn k hk =>
      (wd_sub hR hn (hJJ n hk)).1
    have h := hseg v (hVT v hv).1 (hVT v hv).2 hCv hRv (fun n hn k hk => by
      rw [← hword n hn k hk]
      exact ⟨hwT n (Finset.mem_filter.1 hn).1 k (Finset.mem_filter.1 (hJJ n hk)).1,
        (Finset.mem_filter.1 hk).2⟩) hkr hadm
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
    rw [hword n hn k hk]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hpack V hVT) hβ

end Total

/-! ### The active minimum with constant bounds -/

/-- **On one segment** the bound of `SegOK` is at most a constant times the length. -/
theorem ok_bound {κ : Type*} {g K : ℕ} {c D₀ Λ η a r : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hΛ : 0 ≤ Λ)
    {T : Set (List Bool)} {ρ : List Bool → List Bool} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ}
    {Y : Fin 4 → List Bool → ℝ → ℂ} {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) {v : List Bool}
    (h : SegOK κ g K c D₀ Λ η a r T ρ σ f Y v) :
    SegB κ q c D₀ a r (48 * η * Real.exp (4 * Λ) + 1 + 2 * (η * K)) T ρ σ Y v := by
  intro N J A dp m hC hR hwT kr hkr hadm
  obtain ⟨G, M, M', L₂, L₃, _, _, _, h1⟩ := h
  obtain ⟨Ac, hAc, hmult, hsum⟩ := h1 hC hR hq0 hq hwT hkr hadm
  have hrv := cr_pos hr v
  refine hsum.trans ?_
  -- the active intervals
  have hsub : ∀ i ∈ Ac, Set.Ico (A i.1 i.2) (A i.1 i.2 + q i.1) ⊆ Set.Ico (ca a r v) (ca a r v + cr r v) := by
    intro i hi x hx
    obtain ⟨g1, g2⟩ := Finset.mem_sigma.1 (hAc hi)
    exact MeanZero.cc_sub_root hrv _ (use_mem hC hR g1 g2 hx)
  have hpath : ∑ i ∈ Ac, q i.1 * (48 * η) ≤ Real.exp (4 * Λ) * (48 * η) * cr r v := by
    refine path_integral (S := Ac) (a := fun i => A i.1 i.2) (r := fun i => q i.1) (b := fun _ => 48 * η)
      (fun i _ => (hq0 i.1).le) hrv.le hsub fun x hx => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hmult x hx) (by linarith)
  have hgen : ∀ x y z : (Σ _ : ℤ, κ) → ℝ, ∑ i ∈ Ac, q i.1 * (min (16 * η) (x i) + min (16 * η) (y i) +
      min (16 * η) (z i)) ≤ ∑ i ∈ Ac, q i.1 * (48 * η) := by
    intro x y z
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq0 i.1).le
    linarith [min_le_left (16 * η) (x i), min_le_left (16 * η) (y i), min_le_left (16 * η) (z i)]
  refine (add_le_add (add_le_add ((hgen _ _ _).trans hpath) le_rfl) le_rfl).trans ?_
  have h3 : Real.exp (-Λ) * cr r v ≤ 1 * cr r v :=
    mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith)) hrv.le
  have h4 : (48 * η * Real.exp (4 * Λ) + 1 + 2 * (η * K)) * cr r v =
      Real.exp (4 * Λ) * (48 * η) * cr r v + 1 * cr r v + 2 * (η * (K * cr r v)) := by ring
  rw [h4]
  linarith

/-! ### The leading levels -/

section Main

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [MeasurableConstSMul ℤ T16] [(hm : Measure T16).IsNegInvariant]

/-- **The leading levels.**  For the levels of Lemma 5.5 and every `t₀` there is a constant `Cl`, independent of the
number of depths, which bounds the normalized sum of every tuple form with `s₀ < t ≤ t₀`. -/
theorem lead_levels {κ : Type*} (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) {c : ℝ} (hc : 0 < c)
    (hc2 : c < 1 / 2) {C : ℕ} (hC : 1 ≤ C) {q₀ D₀ Kk : ℝ} (hq₀ : 2 < q₀) (hD₀ : 1 ≤ D₀) (hKk : 9 ≤ Kk)
    {Nn : ℕ → ℕ} (hNn : ∀ m, (Nn m : ℝ) ≤ Real.exp (kk Kk (C + 1) m ^ C)) (t₀ : ℕ) : ∃ Cl : ℝ, 0 ≤ Cl ∧
    ∀ {a r : ℝ}, 0 < r → ∀ (T : Set (List Bool)), (∀ {b : Bool} {w : List Bool}, b :: w ∈ T → w ∈ T) →
      ∀ {F : Fin 4 → ℝ → ℂ}, (∀ e, Measurable (F e)) →
      (∀ e, MemLp (F e) 2 ((volume : Measure ℝ).restrict (Ro a r))) →
      (∀ e, ∀ w ∈ T, eLpNorm (nw a r w (F e)) (ENNReal.ofReal q₀) ν0 ≤ 1) →
      ∀ 𝒜 : LevF g Nn q₀ D₀ Kk C a r T F, (∀ w ∈ T, Levels (ca a r w) (cr r w) q₀ D₀ Kk C F (lvv 𝒜 w)) →
      ∀ {s₀ t : ℕ}, s₀ < t → t ≤ t₀ → slotOf s₀ ≠ slotOf t →
      ∀ {N : Finset ℤ} {q : ℤ → ℝ}, (∀ n, 0 < q n) → (∀ n, q (n + 1) ≤ q n / 2) →
      ∀ {J : ℤ → Finset κ} {A : ℤ → κ → ℝ} {dp : ℤ → ℕ} {m : ℤ → κ → ℤ}, Cells a r N J q A dp m → InRoot N J dp m →
      (∀ n ∈ N, ∀ k ∈ J n, wd (dp n) (m n k) ∈ T) →
      ∀ {kr : ℤ → κ → ℝ → ℝ → ℂ}, (∀ n k, SK (A n k) (q n) c D₀ (kr n k)) →
      (∀ n k, Admissible (A n k) (q n) D₀ (kr n k)) →
        ∑ n ∈ N, ∑ k ∈ J n, q n * ‖LocalForm.HI (q n) (kr n k) (tup F (lvv 𝒜 (wd (dp n) (m n k))) t s₀)‖ ≤
          Cl * r := by
  obtain ⟨c₁, e, hold⟩ := MeanZero.prop_5_6_old (κ := κ) hLSS hg hc hc2
  obtain ⟨X₀, hX₀, hold⟩ := hold q₀ D₀ hq₀ hD₀
  have hD0 : 0 ≤ D₀ := by linarith
  obtain ⟨K₂, hK₂, h58⟩ := prop_5_8_base (κ := κ) hg hc hD0 c₁
  have hKk1 : 1 ≤ Kk := by linarith
  have hC1 : 1 ≤ C + 1 := Nat.succ_le_succ (Nat.zero_le C)
  obtain ⟨k, hkdef⟩ : ∃ k, k = kk Kk (C + 1) t₀ := ⟨_, rfl⟩
  have hk9 : 9 ≤ k := by
    rw [hkdef]
    exact hKk.trans (kk_ge hKk1 hC1 t₀)
  have hk0 : 0 ≤ k ^ (3 * C + 2) := pow_nonneg (by linarith) _
  obtain ⟨X, hXdef⟩ : ∃ X, X = k ^ (3 * C + 2) + X₀ + D₀ + K₂ := ⟨_, rfl⟩
  have hXk : k ^ (3 * C + 2) ≤ X := by linarith
  have hfloor : ⌊Real.exp (k ^ (3 * C + 2))⌋₊ ≤ ⌊Real.exp X⌋₊ := Nat.floor_le_floor (Real.exp_le_exp.2 hXk)
  have hnum : ∀ j, j ≤ t₀ → trH (Nn j) ≤ ⌊Real.exp X⌋₊ ∧ Nn j ≤ ⌊Real.exp X⌋₊ := by
    intro j hj
    have h4 : (Nn j : ℝ) ≤ Real.exp (k ^ C) := by
      refine (hNn j).trans (Real.exp_le_exp.2 ?_)
      rw [hkdef]
      exact pow_le_pow_left₀ (zero_le_one.trans (one_le_kk hKk1 C j)) (kk_mono hKk1 hC1 hj) C
    have h5 := old_numbers hk9 hC h4
    exact ⟨h5.2.1.trans hfloor, h5.1.trans hfloor⟩
  have hDX : D₀ ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have hfl : ((⌊Real.exp X⌋₊ : ℕ) : ℝ) ≤ Real.exp X := Nat.floor_le (Real.exp_pos _).le
  have hHX : Real.log (⌊Real.exp X⌋₊ : ℕ) ≤ X := by
    have h4 : 0 < ⌊Real.exp X⌋₊ := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
    have h5 := Real.log_le_log (by exact_mod_cast h4) hfl
    rwa [Real.log_exp] at h5
  obtain ⟨K, Pn, Na, Nb, εb, Ma, Mb, _, k2, _, _, _, _, _, _, k9, k10, k11, hold⟩ := hold X (by linarith)
  obtain ⟨η, hηd⟩ : ∃ η, η = 16 * D₀ := ⟨_, rfl⟩
  have hη : 0 ≤ η := by linarith
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = (K : ℝ) ^ (3 * c₁ + 4) := ⟨_, rfl⟩
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hΛ : 0 ≤ Λ := by
    rw [hΛd]
    exact pow_nonneg hK0 _
  obtain ⟨β, hβd⟩ : ∃ β, β = 48 * η * Real.exp (4 * Λ) + 1 + 2 * (η * K) := ⟨_, rfl⟩
  have hβ : 0 ≤ β := by
    rw [hβd]
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hη) (Real.exp_pos (4 * Λ)).le
    have h2 := mul_nonneg hη hK0
    linarith
  refine ⟨7 * Real.exp (-X) + β * 21, by linarith [Real.exp_pos (-X)], ?_⟩
  intro a r hr T hT F mF lF nF 𝒜 hLv s₀ t hst htt hne N q hq0 hq J A dp m hCe hR hwT kr hkr hadm
  have hg1 : 1 ≤ g := by omega
  obtain ⟨σ, h0, h1⟩ := perm01 hne
  obtain ⟨sa, a1, a2, a3⟩ := last_any t (σ 2)
  obtain ⟨sb, b1, b2, b3⟩ := last_any t (σ 3)
  -- the older families
  have old : ∀ j, j ≤ t₀ → ∀ e : Fin 4, (1 ≤ j → slotOf j = e) →
      ∃ 𝒪 : Old g ⌊Real.exp X⌋₊ ⌊Real.exp X⌋₊ a r T, ∀ w ∈ T, 𝒪.val (F e) w = gz (lvv 𝒜 w) j :=
    fun j hj e he => lev_old hg1 hr hq₀ hT nF 𝒜 (hnum j hj).1 (hnum j hj).2 he
  have prev : ∀ {j : ℕ} {e : Fin 4}, e = slotOf j → 1 ≤ j - 4 → slotOf (j - 4) = e := by
    intro j e he h
    rw [he]
    exact slotOf_sub (by omega)
  obtain ⟨U, hU⟩ := old s₀ (by omega) (σ 0) fun _ => h0.symm
  obtain ⟨U', hU'⟩ := old (s₀ - 4) (by omega) (σ 0) (prev h0)
  obtain ⟨V, hV⟩ := old t htt (σ 1) fun _ => h1.symm
  obtain ⟨V', hV'⟩ := old (t - 4) (by omega) (σ 1) (prev h1)
  obtain ⟨Oa, hOa⟩ := old sa (a1.trans htt) (σ 2) a2
  obtain ⟨Ob, hOb⟩ := old sb (b1.trans htt) (σ 3) b2
  have hab : σ 2 ≠ σ 3 := Detect.slots_ne σ (by decide)
  have n2 : ∀ e : Fin 4, ∀ w ∈ T, eLpNorm (nw a r w (F e)) 2 ν0 ≤ 1 := fun e w hw => two_of_q hq₀ (nF e w hw)
  obtain ⟨Rs, Pa, Pb, _, _, p0, p3, p4, p5⟩ := hold hHX hfl (σ 0) (σ 1) hab (N := N) hq0 hq hr T hT U U' V V' Oa Ob
    (mF (σ 2)) (mF (σ 3)) (lF (σ 2)) (lF (σ 3)) (n2 (σ 0)) (n2 (σ 1)) (nF (σ 2)) (nF (σ 3))
  -- the arguments (9)
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Yt (lvv 𝒜) s₀ t sa sb Pa Pb := ⟨_, rfl⟩
  have hY : ∀ w ∈ T, (Y 0 w = fun y => U.val (F (σ 0)) w y - U'.val (F (σ 0)) w y) ∧
      (Y 1 w = fun y => V.val (F (σ 1)) w y - V'.val (F (σ 1)) w y) ∧
      (Y 2 w = fun y => Pa w y - Oa.val (F (σ 2)) w y) ∧ Y 3 w = fun y => Pb w y - Ob.val (F (σ 3)) w y := by
    intro w hw
    rw [hYd, hU _ hw, hU' _ hw, hV _ hw, hV' _ hw, hOa _ hw, hOb _ hw]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hpair : ∀ w ∈ T, ∀ {ker : ℝ → ℝ → ℂ} {u v : ℝ → ℂ}, Opp (ca a r w) (cr r w) D₀ ker u v →
      ‖FF (cr r w) ker σ (Y 0 w) (Y 1 w) u v‖ ≤ η := by
    intro w hw ker u v hO
    have hL := hLv w hw
    rw [hYd, hηd]
    exact ff_abs hO.hr hO.hw hD0 σ (inc_l2 hL s₀) (inc_l2 hL t) hO.lu hO.lv (inc_two hL s₀) (inc_two hL t)
      (hO.nu.trans one_le_two) (hO.nv.trans one_le_two)
  obtain ⟨ρ, r1, r2, r3⟩ := h58 (by linarith) k2 k9 k10 k11 hr hT p3 (f := fun i => F (σ i)) (fun i => mF (σ i))
    (fun i w hw => n2 (σ i) w hw) U U' V V' Oa Ob p0 p4 hY σ hη hpair
  have hmain := seg_total (κ := κ) (c := c) (D₀ := D₀) hβ r1 r2 (σ := σ) (Y := Y) (fun v hv hvv => by
    rw [hβd]
    refine ok_bound hr hη hΛ hq0 hq (g := g) (f := fun i => F (σ i)) ?_
    rw [hΛd]
    exact r3 v hv hvv) hCe hR hwT hkr hadm
  have hrep := p5 (Finset.Subset.refl N) hCe hR hwT hDX hkr hadm
  -- the triangle inequality on every use interval
  have hstep : ∑ n ∈ N, ∑ k' ∈ J n,
      q n * ‖LocalForm.HI (q n) (kr n k') (tup F (lvv 𝒜 (wd (dp n) (m n k'))) t s₀)‖ ≤
      ∑ n ∈ N, ∑ k' ∈ J n, MeanZero.trm (q n) (kr n k') (σ 0) (σ 1) (σ 2) (σ 3)
          (fun y => U.val (F (σ 0)) (wd (dp n) (m n k')) y - U'.val (F (σ 0)) (wd (dp n) (m n k')) y)
          (fun y => V.val (F (σ 1)) (wd (dp n) (m n k')) y - V'.val (F (σ 1)) (wd (dp n) (m n k')) y)
          (fun y => F (σ 2) y - Oa.val (F (σ 2)) (wd (dp n) (m n k')) y)
          (fun y => F (σ 3) y - Ob.val (F (σ 3)) (wd (dp n) (m n k')) y)
          (fun y => Pa (wd (dp n) (m n k')) y - Oa.val (F (σ 2)) (wd (dp n) (m n k')) y)
          (fun y => Pb (wd (dp n) (m n k')) y - Ob.val (F (σ 3)) (wd (dp n) (m n k')) y) +
        ∑ n ∈ N, ∑ k' ∈ J n, q n * ‖FF (q n) (kr n k') σ (Y 0 (wd (dp n) (m n k')))
          (Y 1 (wd (dp n) (m n k'))) (Y 2 (wd (dp n) (m n k'))) (Y 3 (wd (dp n) (m n k')))‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k' hk' => ?_
    obtain ⟨W, hW⟩ : ∃ W, W = wd (dp n) (m n k') := ⟨_, rfl⟩
    have hWT : W ∈ T := by
      rw [hW]
      exact hwT n hn k' hk'
    rw [← hW]
    obtain ⟨y0, y1, y2, y3⟩ := hY W hWT
    have i0 : inc (lvv 𝒜 W) s₀ = fun y => U.val (F (σ 0)) W y - U'.val (F (σ 0)) W y := by
      rw [hU _ hWT, hU' _ hWT]
      rfl
    have i1 : inc (lvv 𝒜 W) t = fun y => V.val (F (σ 1)) W y - V'.val (F (σ 1)) W y := by
      rw [hV _ hWT, hV' _ hWT]
      rfl
    have j2 : Res F (lvv 𝒜 W) t (σ 2) = fun y => F (σ 2) y - Oa.val (F (σ 2)) W y := by
      rw [hOa _ hWT]
      exact a3 F (lvv 𝒜 W)
    have j3 : Res F (lvv 𝒜 W) t (σ 3) = fun y => F (σ 3) y - Ob.val (F (σ 3)) W y := by
      rw [hOb _ hWT]
      exact b3 F (lvv 𝒜 W)
    have t0 := tup_any (F := F) (G := lvv 𝒜 W) h0 h1 j2 j3 (q n) (kr n k')
    rw [i0, i1] at t0
    have t1 := hi_FF (q n) (kr n k') σ (fun y => U.val (F (σ 0)) W y - U'.val (F (σ 0)) W y)
      (fun y => V.val (F (σ 1)) W y - V'.val (F (σ 1)) W y) (fun y => F (σ 2) y - Oa.val (F (σ 2)) W y)
      (fun y => F (σ 3) y - Ob.val (F (σ 3)) W y)
    have t2 := hi_FF (q n) (kr n k') σ (fun y => U.val (F (σ 0)) W y - U'.val (F (σ 0)) W y)
      (fun y => V.val (F (σ 1)) W y - V'.val (F (σ 1)) W y) (fun y => Pa W y - Oa.val (F (σ 2)) W y)
      (fun y => Pb W y - Ob.val (F (σ 3)) W y)
    have t3 : MeanZero.trm (q n) (kr n k') (σ 0) (σ 1) (σ 2) (σ 3)
        (fun y => U.val (F (σ 0)) W y - U'.val (F (σ 0)) W y) (fun y => V.val (F (σ 1)) W y - V'.val (F (σ 1)) W y)
        (fun y => F (σ 2) y - Oa.val (F (σ 2)) W y) (fun y => F (σ 3) y - Ob.val (F (σ 3)) W y)
        (fun y => Pa W y - Oa.val (F (σ 2)) W y) (fun y => Pb W y - Ob.val (F (σ 3)) W y) =
        q n * ‖FF (q n) (kr n k') σ (fun y => U.val (F (σ 0)) W y - U'.val (F (σ 0)) W y)
            (fun y => V.val (F (σ 1)) W y - V'.val (F (σ 1)) W y) (fun y => F (σ 2) y - Oa.val (F (σ 2)) W y)
            (fun y => F (σ 3) y - Ob.val (F (σ 3)) W y) -
          FF (q n) (kr n k') σ (fun y => U.val (F (σ 0)) W y - U'.val (F (σ 0)) W y)
            (fun y => V.val (F (σ 1)) W y - V'.val (F (σ 1)) W y) (fun y => Pa W y - Oa.val (F (σ 2)) W y)
            (fun y => Pb W y - Ob.val (F (σ 3)) W y)‖ :=
      congrArg (fun z : ℂ => q n * ‖z‖) (congrArg₂ (fun p s : ℂ => p - s) t1 t2)
    rw [y0, y1, y2, y3, t0, t3]
    exact tri_mul (hq0 n).le _ _
  refine hstep.trans ((add_le_add hrep hmain).trans (le_of_eq ?_))
  ring

end Main

end

end TrilinearHilbert.Manuscript.Bands
