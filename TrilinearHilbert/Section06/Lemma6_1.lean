/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section05.Lemma5_7
import TrilinearHilbert.Section06.Lemma6_5

/-!
# Lemma 6.1 (Separation of different tags), p. 40

## Contents

1. Lemma 6.1 (p. 40), algebraic part: from bounded returns to an edge of the tag graph
2. Lemma 6.1 (p. 40), first assertion: same-slot columns of different tags
3. Lemma 6.1 (pp. 40–41): many returns against two square-integrable spectators
4. Lemma 6.1 (p. 40): the four-linear form in the coordinates of the two spectators
5. Lemma 6.1 (pp. 40–41), second assertion: columns of different tags in distinct slots
6. Lemma 6.1 (Separation of different tags), p. 40
-/

/-!
# Lemma 6.1 (p. 40), algebraic part: from bounded returns to an edge of the tag graph

* `split_mono`, `split_div` — the splitting (2) at a larger height, and after division of the curvature data by a
  rational number of absolute value at least one ("the fixed factor `c_i`");
* `split_of_weyl` — the output of Lemma 4.3 on the line is the splitting (2), with fast projection `1 - Q`;
* `isQ_slowK`, `isQ_slowS`, `isQ_effK` — the heights of `weyl_split` are quasi-polynomial for every
  quasi-polynomial return threshold `1 / N`;
* **`split_of_return`** — "the final, algebraic part of the proof of Lemma 4.3 now applies to these difference data";
* `qp_log` — composition of quasi-polynomial bounds;
* `cq`, `OfTag` — the coefficients `c = (-1, 3, -3, 1)` and pure columns with a given normalized tag in a given
  slot; `close_of_split` — the common factor `c_i` of a same-slot product.
-/

namespace TrilinearHilbert.Manuscript.Separate

open Finset Matrix TagPath Cramer Weyl Quasi Reduction
open Chart (Atom Cx)
open scoped Classical

noncomputable section

/-! ### The splitting (2) -/

section Convert

theorem bf_csmul {ι : Type*} [Fintype ι] (c : ℚ) (C : Matrix ι ι ℚ) (x y : ι → ℝ) :
    bf (c • C) x y = (c : ℝ) * bf C x y := by
  rw [bf_eq_sum, bf_eq_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have e : (c • C) a b = c * C a b := rfl
  rw [e, Rat.cast_mul]
  ring

/-- The splitting (2) at a larger height. -/
theorem split_mono {ι : Type*} [Fintype ι] {C : Matrix ι ι ℚ} {V : ι → ℝ} {L : ℝ} {H H' : ℕ} (hH : H ≤ H')
    (h : Split C V L H) : Split C V L H' := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hr : (H : ℝ) ≤ H' := by exact_mod_cast hH
  exact ⟨P, h1, h2, h3, fun i j => (h4 i j).mono hH, fun i j => (h5 i j).mono hH, fun i => (h6 i).trans hr,
    h7.trans hr⟩

/-- Dividing the curvature data by a rational number of absolute value at least one. -/
theorem split_div {ι : Type*} [Fintype ι] {C : Matrix ι ι ℚ} {V : ι → ℝ} {L : ℝ} {H : ℕ} {c : ℚ}
    (hc : 1 ≤ |(c : ℝ)|) (h : Split (c • C) V ((c : ℝ) * L) H) : Split C V L H := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hcq : c ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hc
    linarith
  refine ⟨P, h1, h2, ?_, h4, h5, h6, ?_⟩
  · have e : P * (c • C - (c • C)ᵀ) * P = c • (P * (C - Cᵀ) * P) := by
      rw [transpose_smul, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]
    rw [e] at h3
    ext i j
    have h8 : c * (P * (C - Cᵀ) * P) i j = 0 := congrFun (congrFun h3 i) j
    exact (mul_eq_zero.1 h8).resolve_left hcq
  · have e : eff ((c : ℝ) * L) (c • C) V (rm P *ᵥ V) = (c : ℝ) * eff L C V (rm P *ᵥ V) := by
      unfold eff sk
      rw [bf_csmul, bf_csmul, bf_csmul]
      ring
    rw [e, abs_mul] at h7
    exact (le_mul_of_one_le_left (abs_nonneg _) hc).trans h7

/-- A rational matrix is determined by its real bilinear form. -/
theorem rat_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℚ} (h : ∀ x y : ι → ℝ, x ⬝ᵥ (rm M *ᵥ y) = 0) :
    M = 0 := by
  ext i j
  have h1 := h (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at h1
  have h2 : ((M i j : ℚ) : ℝ) = 0 := h1
  have h3 : M i j = 0 := by exact_mod_cast h2
  exact h3

variable {ι : Type} [Fintype ι]

/-- **The output of Lemma 4.3 on the line is the splitting (2)**, with the fast projection `1 - Q`. -/
theorem split_of_weyl {C Q : Matrix ι ι ℚ} {V : ℝ →ₗ[ℝ] (ι → ℝ)} {B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ} {K H' : ℕ}
    {S T : ℝ} (hQt : Qᵀ = Q) (hQQ : Q * Q = Q) (hQH : ∀ i j, BH K (Q i j))
    (hiso : ∀ x x' : ι → ℝ, sk C (x - rm Q *ᵥ x) (x' - rm Q *ᵥ x') = 0)
    (hslow : ∀ z i, |slo Q V z i| ≤ S * ‖z‖) (heff : ∀ z e, |effB B C V Q z e| ≤ T * ‖z‖ * ‖e‖)
    (hK : 2 * K ≤ H') (hS : S ≤ H') (hT : T ≤ H') : Split C (V 1) (B 1 1) H' := by
  have hsub : ∀ x : ι → ℝ, rm (1 - Q) *ᵥ x = x - rm Q *ᵥ x := by
    intro x
    have e : rm (1 - Q) = 1 - rm Q := by
      ext i j
      show (((1 - Q) i j : ℚ) : ℝ) = (1 : Matrix ι ι ℝ) i j - ((Q i j : ℚ) : ℝ)
      have e1 : (1 - Q) i j = (1 : Matrix ι ι ℚ) i j - Q i j := rfl
      rw [e1, Rat.cast_sub]
      by_cases hij : i = j
      · rw [hij, Matrix.one_apply_eq, Matrix.one_apply_eq, Rat.cast_one]
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, Rat.cast_zero]
    rw [e, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hPt : (1 - Q)ᵀ = 1 - Q := by rw [transpose_sub, transpose_one, hQt]
  refine ⟨1 - Q, hPt, ?_, ?_, fun i j => (BH_one_sub hQH i j).mono hK, fun i j => ?_, fun i => ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQQ, sub_self Q, sub_zero]
  · refine rat_zero fun x y => ?_
    have h1 : (rm (1 - Q))ᵀ = rm (1 - Q) := by
      ext i j
      show (((1 - Q) j i : ℚ) : ℝ) = (((1 - Q) i j : ℚ) : ℝ)
      have h2 : (1 - Q) j i = (1 - Q) i j := congrFun (congrFun hPt i) j
      rw [h2]
    have h3 := hiso x y
    rw [← hsub x, ← hsub y, sk_eq] at h3
    rw [rm_mul, rm_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, h1]
    exact h3
  · have e : (1 - (1 - Q)) i j = Q i j := by rw [sub_sub_cancel]
    rw [e]
    exact (hQH i j).mono (by omega)
  · have e : V 1 - rm (1 - Q) *ᵥ V 1 = slo Q V 1 := by
      rw [hsub, sub_sub_cancel]
      rfl
    rw [e]
    have h := hslow 1 i
    rw [norm_one, mul_one] at h
    exact h.trans hS
  · have h := heff 1 1
    rw [norm_one, mul_one, mul_one] at h
    have e : eff (B 1 1) C (V 1) (rm (1 - Q) *ᵥ V 1) = effB B C V Q 1 1 := by
      rw [Bands.effB_diag, hsub]
      unfold eff
      rw [sub_sub_cancel]
      ring
    rw [e]
    exact h.trans hT

end Convert

/-! ### The heights of `weyl_split` for a general threshold -/

section Budget

theorem isQ_congr {f h : Par → ℝ} (hf : IsQ f) (e : ∀ p, h p = f p) : IsQ h := by
  have h1 : h = f := funext e
  rw [h1]
  exact hf

variable {N : Par → ℝ}

theorem isQ_slowR (hN : IsQ N) : IsQ fun p => slowR p.D p.P (1 / N p) := by
  have hd : IsQ fun p => (dC p.D : ℝ) := by
    refine IsQ.of_le (fun p => Nat.cast_nonneg _) (fun p => ?_)
      ((isQ_D.add (isQ_const zero_le_two)).pow lin_D1)
    have h : (dC p.D : ℝ) ≤ (((p.D + 2) ^ (p.D + 1) : ℕ) : ℝ) := by exact_mod_cast dC_le p.D
    refine h.trans (le_of_eq ?_)
    push_cast
    first
      | done
      | rfl
  refine isQ_congr ((hd.mul (isQ_P.mul (isQ_D.add (isQ_const zero_le_one)))).mul hN) fun p => ?_
  show (dC p.D : ℝ) * ((p.P : ℝ) * ((p.D : ℝ) + 1)) / (1 / N p) = _
  rw [div_div_eq_mul_div, div_one]

theorem isQ_slowK (hN : IsQ N) : IsQ fun p => (slowK p.D p.P (1 / N p) : ℝ) := by
  have hR := isQ_slowR hN
  have hc : IsQ fun p => ((⌈slowR p.D p.P (1 / N p)⌉₊ : ℕ) : ℝ) :=
    IsQ.of_le (fun p => Nat.cast_nonneg _)
      (fun p => (Nat.ceil_lt_add_one (hR.nonneg p)).le) (hR.add (isQ_const zero_le_one))
  have hf : IsQ fun p => ((p.D.factorial : ℕ) : ℝ) := by
    refine IsQ.of_le (fun p => Nat.cast_nonneg _) (fun p => ?_) (isQ_D.pow lin_D)
    have h : (p.D.factorial : ℝ) ≤ ((p.D ^ p.D : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow p.D
    rwa [Nat.cast_pow] at h
  have hD1 := isQ_D.add (isQ_const zero_le_one)
  have hcp := hc.pow lin_D
  refine isQ_congr ((hD1.mul (hf.mul ((hD1.mul (hcp.mul hcp)).pow lin_D))).mul hcp) fun p => ?_
  show ((projK p.D ⌈slowR p.D p.P (1 / N p)⌉₊ : ℕ) : ℝ) = _
  unfold projK
  push_cast
  first
    | done
    | rfl

theorem isQ_slowS (hN : IsQ N) : IsQ fun p => slowS p.D p.P (1 / N p) :=
  isQ_congr ((isQ_slowK hN).mul (isQ_P.mul (isQ_slowR hN))) fun _ => rfl

theorem isQ_effK (hN : IsQ N) : IsQ fun p => effK p.D p.H p.P (1 / N p) := by
  have hR := isQ_slowR hN
  have hσ := isQ_slowS hN
  have hK := isQ_slowK hN
  have h2 := isQ_const (zero_le_two : (0 : ℝ) ≤ 2)
  have h1 := isQ_const (zero_le_one : (0 : ℝ) ≤ 1)
  have hD1 := isQ_D.add h1
  have hy : IsQ fun p => 2 * (slowR p.D p.P (1 / N p) * ((p.D : ℝ) + 1)) := h2.mul (hR.mul hD1)
  have hD2 : IsQ fun p => (p.D : ℝ) ^ 2 := isQ_D.pow (lin_const 2)
  have hfirst := (((isQ_const (by norm_num : (0 : ℝ) ≤ 4)).mul hy).add h2).pow lin_D
  have hsecond := (h1.add (h2.mul (hD2.mul (hσ.mul (isQ_H.mul (h1.add (isQ_D.mul hK))))))).add
    (hD2.mul (hσ.mul (isQ_H.mul hσ)))
  refine isQ_congr ((hfirst.mul hy).mul hsecond) fun p => ?_
  have e1 : retb p.D p.P (1 / N p) = 1 / (2 * (slowR p.D p.P (1 / N p) * ((p.D : ℝ) + 1))) := rfl
  show effK p.D p.H p.P (1 / N p) =
    (4 * (2 * (slowR p.D p.P (1 / N p) * ((p.D : ℝ) + 1))) + 2) ^ p.D *
      (2 * (slowR p.D p.P (1 / N p) * ((p.D : ℝ) + 1))) *
        (1 + 2 * ((p.D : ℝ) ^ 2 * (slowS p.D p.P (1 / N p) *
          ((p.H : ℝ) * (1 + (p.D : ℝ) * (slowK p.D p.P (1 / N p) : ℝ))))) +
            (p.D : ℝ) ^ 2 * (slowS p.D p.P (1 / N p) * ((p.H : ℝ) * slowS p.D p.P (1 / N p))))
  unfold effK
  rw [e1, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one]

/-- **Bounded returns give the splitting (2) at a quasi-polynomial height.** -/
theorem split_of_return (hN : IsQ N) (hNs : ∀ p : Par, 4 * (1 + (p.D : ℝ) ^ 2 * p.H) ≤ N p) :
    ∃ K₀ : ℕ, ∀ (p : Par) {ι : Type} [Fintype ι] {B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ} {C : Matrix ι ι ℚ}
      {V : ℝ →ₗ[ℝ] (ι → ℝ)}, Fintype.card ι = p.D → (∀ x y, B x y = B y x) → (∀ i j, BH p.H (C i j)) →
      0 < p.P → (∀ i j, ∃ z : ℤ, (p.P : ℚ) * C i j = z) → ReturnBound B C V p.P (1 / N p) →
      ∀ H' : ℕ, qp K₀ p.x ≤ H' → Split C (V 1) (B 1 1) H' := by
  obtain ⟨C₁, h₁⟩ := ((isQ_const (zero_le_two : (0 : ℝ) ≤ 2)).mul (isQ_slowK hN)).bd
  obtain ⟨C₂, h₂⟩ := (isQ_slowS hN).bd
  obtain ⟨C₃, h₃⟩ := (isQ_effK hN).bd
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  intro p ι _ B C V hD hB hC hP hPC hret H' hH'
  have hNp : 4 * (1 + (Fintype.card ι : ℝ) ^ 2 * p.H) ≤ N p := by
    rw [hD]
    exact hNs p
  obtain ⟨t, ht⟩ : ∃ t, t = (Fintype.card ι : ℝ) ^ 2 * p.H := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    positivity
  rw [← ht] at hNp
  have hN0 : 0 < N p := by linarith
  have ha0 : 0 < 1 / N p := by positivity
  have hat : 1 / N p * (1 + t) ≤ 1 / 4 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hN0]
    linarith
  have hat0 : 0 ≤ 1 / N p * t := mul_nonneg ha0.le ht0
  have ha4 : 1 / N p ≤ 1 / 4 := by linarith
  have hsmall : 2 * (1 / N p) + 2 * ((Fintype.card ι : ℝ) ^ 2 * (1 / N p * (p.H * (1 / N p)))) < 1 := by
    have e : (Fintype.card ι : ℝ) ^ 2 * (1 / N p * (p.H * (1 / N p))) = 1 / N p * (1 / N p * t) := by
      rw [ht]
      ring
    rw [e]
    have h2 : 1 / N p * (1 / N p * t) ≤ 1 / 4 * (1 / N p * t) := mul_le_mul_of_nonneg_right ha4 hat0
    linarith
  obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ := weyl_split hB hC hP hPC ha0 (by linarith) hsmall hret
  rw [hD] at q3 q5 q6
  have hx0 : 0 ≤ p.x := p.x_nonneg
  have m1 : qp C₁ p.x ≤ qp (C₁ + C₂ + C₃) p.x := qp_mono (by omega) hx0
  have m2 : qp C₂ p.x ≤ qp (C₁ + C₂ + C₃) p.x := qp_mono (by omega) hx0
  have m3 : qp C₃ p.x ≤ qp (C₁ + C₂ + C₃) p.x := qp_mono (by omega) hx0
  have hK : 2 * slowK p.D p.P (1 / N p) ≤ H' := by
    have h : (2 : ℝ) * (slowK p.D p.P (1 / N p) : ℝ) ≤ H' := ((h₁ p).trans m1).trans hH'
    have h' : ((2 * slowK p.D p.P (1 / N p) : ℕ) : ℝ) ≤ H' := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact h
    exact_mod_cast h'
  exact split_of_weyl q1 q2 q3 q4 q5 q6 hK (((h₂ p).trans m2).trans hH') (((h₃ p).trans m3).trans hH')

/-- Composition: a quasi-polynomial bound in the logarithm of a quasi-polynomial complexity. -/
theorem qp_log (C K₀ : ℕ) {x t H₂ : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (htx : t ≤ x) (h1 : 1 ≤ H₂)
    (h2 : H₂ ≤ qp C x) : qp K₀ (Real.log H₂ + t) ≤ qp (K₀ * (C + 1 + 1) ^ K₀ + (C + 1) * K₀) x := by
  have h3 : Real.log H₂ ≤ C * (1 + x) ^ C := by
    have h := Real.log_le_log (by linarith) h2
    unfold qp at h
    rwa [Real.log_exp] at h
  have h4 : 0 ≤ Real.log H₂ := Real.log_nonneg h1
  refine Decomposition.qp_comp (C + 1) K₀ hx (by linarith) ?_
  have h5 : (C : ℝ) * (1 + x) ^ C ≤ C * (1 + x) ^ (C + 1) := exponent_mono le_rfl (Nat.le_succ C) hx
  have h6 : x ≤ (1 + x) ^ (C + 1) := by
    have h7 : (1 + x) ^ 1 ≤ (1 + x) ^ (C + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ (Nat.zero_le C))
    rw [pow_one] at h7
    linarith
  calc Real.log H₂ + t ≤ C * (1 + x) ^ (C + 1) + (1 + x) ^ (C + 1) := by linarith
    _ = ((C + 1 : ℕ) : ℝ) * (1 + x) ^ (C + 1) := by
        push_cast
        ring

end Budget

/-! ### Columns with a given tag -/

section Tags

/-- The coefficients `c = (-1, 3, -3, 1)`, as rational numbers. -/
def cq : Fin 4 → ℚ := ![-1, 3, -3, 1]

theorem cq_cast (i : Fin 4) : ((cq i : ℚ) : ℝ) = Identities.cc i := by
  fin_cases i
  · show ((-1 : ℚ) : ℝ) = -1
    norm_num
  · show ((3 : ℚ) : ℝ) = 3
    norm_num
  · show ((-3 : ℚ) : ℝ) = -3
    norm_num
  · show ((1 : ℚ) : ℝ) = 1
    norm_num

theorem cq_abs (i : Fin 4) : 1 ≤ |((cq i : ℚ) : ℝ)| := by
  fin_cases i
  · show 1 ≤ |((-1 : ℚ) : ℝ)|
    norm_num
  · show 1 ≤ |((3 : ℚ) : ℝ)|
    norm_num
  · show 1 ≤ |((-3 : ℚ) : ℝ)|
    norm_num
  · show 1 ≤ |((1 : ℚ) : ℝ)|
    norm_num

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **A pure column with normalized tag `v` in slot `i`**: its curvature data are `c_i` times those of the tag.  The
linear modulation, the amplitude and the constant are arbitrary. -/
structure OfTag (i : Fin 4) (v : Tag ι) (A : Atom ι) : Prop where
  θ : A.θ = v.θ
  C : A.C = cq i • v.C
  lam : A.lam = ((cq i : ℚ) : ℝ) * v.lam

/-- The splitting for the product `A conj B` of two columns in the same slot is an edge of the tag graph. -/
theorem close_of_split {i : Fin 4} {v : Tag ι} {w : Tag κ} {A : Atom ι} {B : Atom κ} (hA : OfTag i v A)
    (hB : OfTag i w B) {r : ℝ} {H : ℕ}
    (h : Split (Matrix.fromBlocks A.C 0 0 (-B.C)) (Sum.elim (r • A.θ) (r • B.θ)) (r ^ 2 * (A.lam - B.lam)) H) :
    Close r v w H := by
  have e1 : Matrix.fromBlocks A.C 0 0 (-B.C) = cq i • Matrix.fromBlocks v.C 0 0 (-w.C) := by
    rw [hA.C, hB.C]
    ext (a | a) (b | b)
    · rfl
    · show (0 : ℚ) = cq i * 0
      rw [mul_zero]
    · show (0 : ℚ) = cq i * 0
      rw [mul_zero]
    · show -(cq i * w.C a b) = cq i * -(w.C a b)
      ring
  have e2 : r ^ 2 * (A.lam - B.lam) = ((cq i : ℚ) : ℝ) * (r ^ 2 * (v.lam - w.lam)) := by
    rw [hA.lam, hB.lam]
    ring
  rw [e1, e2, hA.θ, hB.θ] at h
  exact split_div (cq_abs i) h

end Tags

end

end TrilinearHilbert.Manuscript.Separate

/-!
# Lemma 6.1 (p. 40), first assertion: same-slot columns of different tags

"Smooth the interval indicator with `L¹` error much smaller than `τ₂` and derivative bounds polynomial in `τ₂⁻¹`.
A larger inner product would therefore give a Fourier coefficient of their conjugate product above a fixed
multiple of `τ₂` after recentering and rescaling.  Lemma 4.3 gives (2) for the difference data."

* `translate_tr` — recentering an atom, with the complexity bound `trH H`;
* `int_unit`, `cut_err` — rescaling to `[0, 1)`, and the error of the smooth cutoff `etaE E`;
* `par0`, `Sb`, `Ec`, `Hc` — the parameters: supremum bound, inverse cutoff scale, total complexity;
* **`same_slot`** — if the inner product on `[a, a + r)` is at least `τ r`, the two tags are joined by an edge at
  every height above a quasi-polynomial bound in `H` and `1/τ`.
-/

namespace TrilinearHilbert.Manuscript.Separate

open MeasureTheory Finset Matrix TagPath Cramer Weyl Quasi Reduction
open Chart (Atom Cx eval_mul eval_conj etaE etaE_le etaE_support etaE_one one_sub_etaE_le etaE_gev
  ep ep_norm ep_zero)
open MeanZero (trH trH_log)
open scoped Classical ComplexConjugate

noncomputable section

/-! ### Recentering and rescaling -/

/-- **Recentering an atom.**  The curvature data do not change. -/
theorem translate_tr {ι : Type} [Fintype ι] {g H : ℕ} (hg : 1 ≤ g) {a : Atom ι} (ha : Cx g H a) (h : ℝ) :
    ∃ b : Atom ι, b.lam = a.lam ∧ b.θ = a.θ ∧ b.C = a.C ∧ (∀ y, a.eval (y + h) = b.eval y) ∧
      Cx g (trH H) b := by
  obtain ⟨b, h1, h2, h3, hb, hbx⟩ := Chart.translate_exists hg ha h
  refine ⟨b, h1, h2, h3, hb, hbx.mono ?_⟩
  have e : Fintype.card (ι × ι) =
      Fintype.card (Fin (Fintype.card ι) × Fin (Fintype.card ι)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  rw [e]
  exact Finset.le_sup (f := fun n => Chart.transH n (H ^ Fintype.card (Fin n × Fin n)) H)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ha.dim)))

/-- The substitution `y = a + r u`. -/
theorem int_unit {a r : ℝ} (hr : 0 < r) (F : ℝ → ℂ) : ∫ y in Set.Ico a (a + r), F y =
    (r : ℂ) * ∫ u, (Set.Ico (0 : ℝ) 1).indicator (fun u => F (a + r * u)) u := by
  have h1 := MeanZero.int_sub ((Set.Ico a (a + r)).indicator F) (s := r) a
  have h2 : ∀ u : ℝ, (Set.Ico a (a + r)).indicator F (a + r * u) =
      (Set.Ico (0 : ℝ) 1).indicator (fun u => F (a + r * u)) u := by
    intro u
    by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
    · have h3 : a + r * u ∈ Set.Ico a (a + r) := by
        have h4 := mul_nonneg hr.le hu.1
        have h5 := mul_lt_mul_of_pos_left hu.2 hr
        exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem h3, Set.indicator_of_mem hu]
    · have h3 : a + r * u ∉ Set.Ico a (a + r) := fun h => hu
        ⟨le_of_mul_le_mul_left (by linarith [h.1] : r * 0 ≤ r * u) hr,
          lt_of_mul_lt_mul_left (by linarith [h.2] : r * u < r * 1) hr.le⟩
      rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem hu]
  have h3 : ∫ u, (Set.Ico (0 : ℝ) 1).indicator (fun u => F (a + r * u)) u =
      r⁻¹ • ∫ y in Set.Ico a (a + r), F y := by
    rw [← integral_indicator measurableSet_Ico, ← abs_of_pos (inv_pos.2 hr), ← h1]
    exact integral_congr_ae (ae_of_all _ fun u => (h2 u).symm)
  rw [h3, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one,
    one_mul]

/-- **The error of the smooth cutoff.** -/
theorem cut_err {E : ℕ} (hE : 1 ≤ E) {Q : ℝ → ℂ} (cQ : Continuous Q) {S : ℝ} (hQ : ∀ u, ‖Q u‖ ≤ S) :
    ‖(∫ u, (Set.Ico (0 : ℝ) 1).indicator Q u) - ∫ u, etaE E u * Q u‖ ≤ 2 / E * S := by
  have hS : 0 ≤ S := (norm_nonneg _).trans (hQ 0)
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  have hE1 : 1 / (E : ℝ) ≤ 1 := by
    rw [div_le_one hE0]
    exact_mod_cast hE
  have hEp : 0 ≤ 1 / (E : ℝ) := by positivity
  have cη : Continuous (etaE E) := ((etaE_gev (g := 5) le_rfl hE).1 0).continuous
  have i1 : Integrable ((Set.Ico (0 : ℝ) 1).indicator Q) :=
    (integrable_indicator_iff measurableSet_Ico).2
      ((cQ.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self)
  have i2 : Integrable fun u => etaE E u * Q u := by
    refine (cη.mul cQ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun u hu => ?_)
    by_contra h0
    have h1 := etaE_support (left_ne_zero_of_mul h0)
    exact hu ⟨h1.1.le, h1.2.le⟩
  have j1 : ∀ s t : ℝ, Integrable ((Set.Icc s t).indicator fun _ => S) := fun s t =>
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have hpt : ∀ u, ‖(Set.Ico (0 : ℝ) 1).indicator Q u - etaE E u * Q u‖ ≤
      (Set.Icc (0 : ℝ) (1 / E)).indicator (fun _ => S) u +
        (Set.Icc (1 - 1 / (E : ℝ)) 1).indicator (fun _ => S) u := by
    intro u
    have p1 : 0 ≤ (Set.Icc (0 : ℝ) (1 / E)).indicator (fun _ => S) u :=
      Set.indicator_nonneg (fun _ _ => hS) u
    have p2 : 0 ≤ (Set.Icc (1 - 1 / (E : ℝ)) 1).indicator (fun _ => S) u :=
      Set.indicator_nonneg (fun _ _ => hS) u
    by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      have e : Q u - etaE E u * Q u = (1 - etaE E u) * Q u := by ring
      have hb : ‖(1 - etaE E u) * Q u‖ ≤ S := by
        rw [norm_mul]
        calc ‖1 - etaE E u‖ * ‖Q u‖ ≤ 1 * S :=
              mul_le_mul (one_sub_etaE_le E u) (hQ u) (norm_nonneg _) zero_le_one
          _ = S := one_mul S
      rw [e]
      by_cases h1 : u < 1 / E
      · rw [Set.indicator_of_mem (show u ∈ Set.Icc (0 : ℝ) (1 / E) from ⟨hu.1, h1.le⟩)]
        linarith
      · by_cases h2 : 1 - 1 / (E : ℝ) < u
        · rw [Set.indicator_of_mem (show u ∈ Set.Icc (1 - 1 / (E : ℝ)) 1 from ⟨h2.le, hu.2.le⟩)]
          linarith
        · rw [etaE_one hE (not_lt.1 h1) (not_lt.1 h2), sub_self, zero_mul, norm_zero]
          exact add_nonneg p1 p2
    · have h0 : etaE E u = 0 := by
        by_contra h
        have h1 := etaE_support h
        exact hu ⟨h1.1.le, h1.2⟩
      rw [Set.indicator_of_notMem hu, h0, zero_mul, sub_zero, norm_zero]
      exact add_nonneg p1 p2
  have hint : ∫ u, ((Set.Icc (0 : ℝ) (1 / E)).indicator (fun _ => S) u +
      (Set.Icc (1 - 1 / (E : ℝ)) 1).indicator (fun _ => S) u) = 2 / E * S := by
    rw [integral_add (j1 _ _) (j1 _ _), integral_indicator_const _ measurableSet_Icc,
      integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hEp,
      Real.volume_real_Icc_of_le (show 1 - 1 / (E : ℝ) ≤ 1 by linarith), smul_eq_mul, smul_eq_mul]
    ring
  rw [← integral_sub i1 i2, ← hint]
  exact norm_integral_le_of_norm_le ((j1 _ _).add (j1 _ _)) (ae_of_all _ hpt)

/-! ### The parameters -/

/-- The parameters attached to a complexity and a tolerance. -/
def par0 (H : ℕ) (τ : ℝ) (hH : 2 ≤ H) (hτ : 0 < τ) (hτ1 : τ ≤ 1) : Par where
  D := ⌊Real.log H⌋₊
  H := H
  P := 1
  δ := τ
  hH := hH
  hD := Nat.floor_le (Real.log_natCast_nonneg H)
  hP := Nat.one_le_pow _ _ (by omega)
  hδ := hτ
  hδ1 := hτ1

theorem logH_le_x (p : Par) : Real.log p.H ≤ p.x := by
  have h1 := p.logδ
  have h2 : p.x = Real.log p.H + Real.log (1 / p.δ) := rfl
  linarith

/-- The complexity of recentered atoms is quasi-polynomial. -/
theorem isQ_trH : IsQ fun p => (trH p.H : ℝ) := by
  refine ⟨fun p => Nat.cast_nonneg _, 10, fun p => ?_⟩
  have hx := p.x_nonneg
  have hL : Real.log p.H ≤ p.x := logH_le_x p
  have hL0 := p.logH
  have h5 : Real.log p.H * (4 + Real.log p.H ^ 2) ≤ p.x * (4 + p.x ^ 2) :=
    mul_le_mul hL (by linarith [pow_le_pow_left₀ hL0 hL 2]) (by positivity) hx
  have h6 : (1 + p.x) ^ 3 ≤ (1 + p.x) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h7 : 5 + p.x * (4 + p.x ^ 2) ≤ 10 * (1 + p.x) ^ 3 := by
    have e : 10 * (1 + p.x) ^ 3 - (5 + p.x * (4 + p.x ^ 2)) = 5 + 26 * p.x + 30 * p.x ^ 2 + 9 * p.x ^ 3 := by
      ring
    have p2 := pow_nonneg hx 2
    have p3 := pow_nonneg hx 3
    linarith
  have h8 : Real.log (trH p.H) ≤ ((10 : ℕ) : ℝ) * (1 + p.x) ^ 10 := by
    have h9 := trH_log p.H
    push_cast
    linarith
  rcases Nat.eq_zero_or_pos (trH p.H) with h0 | h0
  · rw [h0, Nat.cast_zero]
    exact (qp_pos 10 p.x).le
  · have h1 : (0 : ℝ) < trH p.H := by exact_mod_cast h0
    calc (trH p.H : ℝ) = Real.exp (Real.log (trH p.H)) := (Real.exp_log h1).symm
      _ ≤ qp 10 p.x := Real.exp_le_exp.2 h8

/-- The supremum bound for atoms of complexity `H`. -/
def Sb (g : ℕ) (p : Par) : ℝ := (2 * (p.H : ℝ) + 1) ^ p.D * (p.H : ℝ) ^ g

theorem isQ_Sb (g : ℕ) : IsQ (Sb g) :=
  isQ_congr ((((isQ_const (zero_le_two : (0 : ℝ) ≤ 2)).mul isQ_H).add (isQ_const zero_le_one)).pow lin_D |>.mul
    (isQ_H.pow (lin_const g))) fun _ => rfl

/-- The inverse of the cutoff scale. -/
def Ec (g : ℕ) (p : Par) : ℕ := ⌈8 * (Sb g p * Sb g p) * (1 / p.δ)⌉₊ + 1

theorem isQ_Ec (g : ℕ) : IsQ fun p => (Ec g p : ℝ) := by
  have h1 : IsQ fun p => 8 * (Sb g p * Sb g p) * (1 / p.δ) :=
    ((isQ_const (by norm_num : (0 : ℝ) ≤ 8)).mul ((isQ_Sb g).mul (isQ_Sb g))).mul isQ_δ
  refine IsQ.of_le (fun p => Nat.cast_nonneg _) (fun p => ?_) (h1.add (isQ_const zero_le_two))
  show ((⌈8 * (Sb g p * Sb g p) * (1 / p.δ)⌉₊ + 1 : ℕ) : ℝ) ≤ 8 * (Sb g p * Sb g p) * (1 / p.δ) + 2
  have h2 : (⌈8 * (Sb g p * Sb g p) * (1 / p.δ)⌉₊ : ℝ) ≤ 8 * (Sb g p * Sb g p) * (1 / p.δ) + 1 :=
    (Nat.ceil_lt_add_one (h1.nonneg p)).le
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- The complexity used in Lemma 4.3. -/
def Hc (g : ℕ) (p : Par) : ℕ :=
  4 * trH p.H * trH p.H * (4 * (3000 * Ec g p) * (3000 * Ec g p) * 2) ^ (5 * 2)

theorem isQ_Hc (g : ℕ) : IsQ fun p => (Hc g p : ℝ) := by
  have h1 := (isQ_const (by norm_num : (0 : ℝ) ≤ 3000)).mul (isQ_Ec g)
  have h4 := isQ_const (by norm_num : (0 : ℝ) ≤ 4)
  have h2 := (((h4.mul h1).mul h1).mul (isQ_const (zero_le_two : (0 : ℝ) ≤ 2))).pow (lin_const (5 * 2))
  refine isQ_congr (((h4.mul isQ_trH).mul isQ_trH).mul h2) fun p => ?_
  show ((4 * trH p.H * trH p.H * (4 * (3000 * Ec g p) * (3000 * Ec g p) * 2) ^ (5 * 2) : ℕ) : ℝ) = _
  push_cast
  first
    | done
    | rfl

/-- An atom of complexity `H` is bounded by `Sb`. -/
theorem eval_Sb {ι : Type} [Fintype ι] {g : ℕ} (p : Par) (hD : p.D = ⌊Real.log p.H⌋₊) {A : Atom ι}
    (hA : Cx g p.H A) (y : ℝ) : ‖A.eval y‖ ≤ Sb g p := by
  have h1 : (0 : ℝ) ≤ p.H := Nat.cast_nonneg _
  have h2 : (2 * (p.H : ℝ) + 1) ^ Fintype.card ι ≤ (2 * (p.H : ℝ) + 1) ^ p.D := by
    refine pow_le_pow_right₀ (by linarith) ?_
    rw [hD]
    exact Nat.le_floor hA.dim
  exact (hA.eval_bound y).trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg h1 _))

/-! ### The first assertion -/

/-- **Lemma 6.1, first assertion.**  Two columns in one slot with normalized tags `v, w`: if the inner product on
`[a, a + r)` is at least `τ r`, the difference data of the tags satisfy (2) at every height above a
quasi-polynomial bound in the complexity and `1/τ`. -/
theorem same_slot {g : ℕ} (hg : 1 ≤ g) : ∃ K : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {H : ℕ} {v : Tag ι}
    {w : Tag κ} {i : Fin 4} {A : Atom ι} {B : Atom κ} {a r τ : ℝ}, Cx g H A → Cx g H B → OfTag i v A →
    OfTag i w B → 0 < r → 0 < τ → τ ≤ 1 →
    τ * r ≤ ‖∫ y in Set.Ico a (a + r), A.eval y * conj (B.eval y)‖ →
    ∀ H' : ℕ, qp K (Real.log H + Real.log (1 / τ)) ≤ H' → Close r v w H' := by
  obtain ⟨K₀, h43⟩ := lemma_4_3 ℝ g (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨C, hC⟩ := (isQ_Hc g).bd
  refine ⟨2 + (K₀ * (C + 1 + 1) ^ K₀ + (C + 1) * K₀), ?_⟩
  intro ι κ _ _ H v w i A B a r τ hA hB tA tB hr hτ hτ1 hbig H' hH'
  obtain ⟨p, hp⟩ : ∃ p, p = par0 H τ hA.base hτ hτ1 := ⟨_, rfl⟩
  have pH : p.H = H := by subst hp; rfl
  have pδ : p.δ = τ := by subst hp; rfl
  have pD : p.D = ⌊Real.log p.H⌋₊ := by subst hp; rfl
  have px : p.x = Real.log H + Real.log (1 / τ) := by subst hp; rfl
  have hx0 := p.x_nonneg
  -- recentering
  obtain ⟨A', a1, a2, a3, hA', xA⟩ := translate_tr hg hA a
  obtain ⟨B', b1, b2, b3, hB', xB⟩ := translate_tr hg hB a
  obtain ⟨M, hMdef⟩ : ∃ M : Atom (ι ⊕ κ), M = A'.mul B'.conj := ⟨_, rfl⟩
  have xM : Cx g (4 * trH H * trH H) M := by
    rw [hMdef]
    exact xA.mul hg xB.conj
  have hE1 : 1 ≤ Ec g p := by
    unfold Ec
    omega
  have hEr : (1 : ℝ) ≤ Ec g p := by exact_mod_cast hE1
  have hX1 : 1 ≤ (4 * (3000 * Ec g p) * (3000 * Ec g p) * 2) ^ (5 * 2) := by
    refine Nat.one_le_pow _ _ ?_
    have : 0 < Ec g p := hE1
    positivity
  have xM' : Cx g (Hc g p) M := by
    refine xM.mono ?_
    unfold Hc
    rw [pH]
    exact Nat.le_mul_of_pos_right _ hX1
  have hH1 : (1 : ℝ) ≤ Hc g p := by
    have := xM'.base
    exact_mod_cast (by omega : 1 ≤ Hc g p)
  -- the product on the unit interval
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℂ, Q = fun u => M.eval (r * u) := ⟨_, rfl⟩
  have hQe : ∀ u, A.eval (a + r * u) * conj (B.eval (a + r * u)) = Q u := by
    intro u
    rw [hQ, add_comm a, hA', hB', eval_conj, eval_mul A' B'.conj xA.supp xB.conj.supp, ← hMdef]
  have cQ : Continuous Q := by
    rw [hQ]
    exact (eval_continuous M (xM.gev.1 0).continuous xM.supp).comp (continuous_const.mul continuous_id)
  have hS0 : 0 ≤ Sb g p := (isQ_Sb g).nonneg p
  have hQb : ∀ u, ‖Q u‖ ≤ Sb g p * Sb g p := by
    intro u
    have h1 : Cx g p.H A := by rw [pH]; exact hA
    have h2 : Cx g p.H B := by rw [pH]; exact hB
    rw [← hQe, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (eval_Sb p pD h1 _) (eval_Sb p pD h2 _) (norm_nonneg _) hS0
  have hI : ∫ y in Set.Ico a (a + r), A.eval y * conj (B.eval y) =
      (r : ℂ) * ∫ u, (Set.Ico (0 : ℝ) 1).indicator Q u := by
    have e : (fun u => A.eval (a + r * u) * conj (B.eval (a + r * u))) = Q := funext hQe
    have h1 := int_unit (a := a) hr fun y => A.eval y * conj (B.eval y)
    refine h1.trans (congrArg (fun z : ℂ => (r : ℂ) * z) (integral_congr_ae (ae_of_all _ fun u => ?_)))
    show (Set.Ico (0 : ℝ) 1).indicator (fun u => A.eval (a + r * u) * conj (B.eval (a + r * u))) u =
      (Set.Ico (0 : ℝ) 1).indicator Q u
    rw [e]
  have hJ : τ ≤ ‖∫ u, (Set.Ico (0 : ℝ) 1).indicator Q u‖ := by
    rw [hI, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm τ] at hbig
    exact le_of_mul_le_mul_left hbig hr
  -- the smooth cutoff
  have hcut : 2 / (Ec g p : ℝ) * (Sb g p * Sb g p) ≤ τ / 4 := by
    have h1 : 8 * (Sb g p * Sb g p) * (1 / p.δ) ≤ Ec g p := by
      have h2 := Nat.le_ceil (8 * (Sb g p * Sb g p) * (1 / p.δ))
      have h3 : (Ec g p : ℝ) = (⌈8 * (Sb g p * Sb g p) * (1 / p.δ)⌉₊ : ℝ) + 1 := by
        unfold Ec
        rw [Nat.cast_add, Nat.cast_one]
      linarith
    rw [pδ, mul_one_div, div_le_iff₀ hτ] at h1
    have hE0 : (0 : ℝ) < Ec g p := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hE0]
    linarith
  have hbig' : 3 * τ / 4 ≤ ‖∫ u, etaE (Ec g p) u * Q u‖ := by
    have h1 := cut_err hE1 cQ hQb
    have h2 := norm_sub_norm_le (∫ u, (Set.Ico (0 : ℝ) 1).indicator Q u) (∫ u, etaE (Ec g p) u * Q u)
    linarith
  -- the Fourier coefficient at frequency zero
  have hft : 3 * τ / 4 ≤ ‖ft (fun z => etaE (Ec g p) z * mchart (lineB (r ^ 2 * M.lam)) (lineb (r * M.β))
      (lineV (r • M.θ)) M.C M.χ z) (0 : ℝ)‖ := by
    refine hbig'.trans (le_of_eq ?_)
    have e : ∫ u, etaE (Ec g p) u * Q u = M.c * ft (fun z => etaE (Ec g p) z *
        mchart (lineB (r ^ 2 * M.lam)) (lineb (r * M.β)) (lineV (r • M.θ)) M.C M.χ z) (0 : ℝ) := by
      unfold ft
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show etaE (Ec g p) z * Q z = M.c * (ep (-inner ℝ z (0 : ℝ)) * (etaE (Ec g p) z * _))
      rw [inner_zero_right, neg_zero, ep_zero, one_mul, hQ]
      show etaE (Ec g p) z * M.eval (r * z) = _
      rw [eval_mchart]
      ring
    rw [e, norm_mul, xM.unit, one_mul]
  -- the data of the cutoff
  have cη : Continuous (etaE (Ec g p)) := ((etaE_gev (g := 5) le_rfl hE1).1 0).continuous
  have hηL : ∀ z z' : ℝ, ‖etaE (Ec g p) z - etaE (Ec g p) z'‖ ≤ Hc g p * ‖z - z'‖ := by
    intro z z'
    refine (gev_lipschitz (etaE_gev (g := 5) le_rfl hE1) z z').trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : (4 * (3000 * Ec g p) * (3000 * Ec g p) * 2) ^ (5 * 2) ≤ Hc g p := by
      unfold Hc
      refine Nat.le_mul_of_pos_left _ ?_
      have h2 := xM.base
      rw [pH]
      omega
    have h2 : (((4 * (3000 * Ec g p) * (3000 * Ec g p) * 2) ^ (5 * 2) : ℕ) : ℝ) ≤ Hc g p := by
      exact_mod_cast h1
    refine le_trans (le_of_eq ?_) h2
    push_cast
    first
      | done
      | rfl
  have hη0 : ∀ z : ℝ, 1 < ‖z‖ → etaE (Ec g p) z = 0 := by
    intro z hz
    by_contra h
    have h1 := etaE_support h
    rw [Real.norm_eq_abs, abs_of_pos h1.1] at hz
    linarith [h1.2]
  -- Lemma 4.3
  obtain ⟨Ps, H'', q0, q1, q2, q3, q4, q5, q6⟩ := h43 (H := Hc g p) (δ := τ) xM'.base xM'.dim xM'.height
    xM'.supp xM'.gev (fun x y => by show r ^ 2 * M.lam * (x * y) = r ^ 2 * M.lam * (y * x); ring) cη
    (fun z => (etaE_le _ z).trans hH1) hηL hη0 hτ hτ1 ⟨0, hft⟩
  obtain ⟨S, hS⟩ : ∃ S, S = qp K₀ (Real.log (Hc g p) + Real.log (1 / τ)) := ⟨_, rfl⟩
  rw [← hS] at q0 q5 q6
  have hlogτ : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ).2 hτ1)
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have hSx : S ≤ qp (K₀ * (C + 1 + 1) ^ K₀ + (C + 1) * K₀) p.x := by
    rw [hS]
    exact qp_log C K₀ hx0 hlogτ (by rw [px]; linarith) hH1 (hC p)
  have hH2 : qp (2 + (K₀ * (C + 1 + 1) ^ K₀ + (C + 1) * K₀)) p.x ≤ H' := by
    rw [px]
    exact hH'
  have hS2 : 2 * S ≤ H' := by
    refine le_trans ?_ hH2
    have h1 : (2 : ℝ) ≤ qp 2 p.x := by
      have h2 := nat_le_qp 2 hx0
      rwa [Nat.cast_ofNat] at h2
    exact mul_le_qp hx0 h1 (by rw [hS]; exact (qp_pos _ _).le) hSx
  have hSp : 0 < S := by
    rw [hS]
    exact qp_pos _ _
  have hK : 2 * H'' ≤ H' := by
    have h1 : ((2 * H'' : ℕ) : ℝ) ≤ H' := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact_mod_cast h1
  have hsplit := split_of_weyl q1 q2 q3 q4 q5 q6 hK (by linarith : S ≤ H') (by linarith : S ≤ H')
  have eC : M.C = Matrix.fromBlocks A.C 0 0 (-B.C) := by
    rw [hMdef]
    show Matrix.fromBlocks A'.C 0 0 (-B'.C) = _
    rw [a3, b3]
  have eV : lineV (r • M.θ) 1 = Sum.elim (r • A.θ) (r • B.θ) := by
    rw [hMdef]
    funext x
    rcases x with x | x
    · show (1 : ℝ) * (r * A'.θ x) = r * A.θ x
      rw [a2, one_mul]
    · show (1 : ℝ) * (r * B'.θ x) = r * B.θ x
      rw [b2, one_mul]
  have eL : lineB (r ^ 2 * M.lam) 1 1 = r ^ 2 * (A.lam - B.lam) := by
    rw [hMdef]
    show r ^ 2 * (A'.lam + -B'.lam) * (1 * 1) = _
    rw [a1, b1]
    ring
  rw [eC, eV, eL] at hsplit
  exact close_of_split tA tB hsplit

end

end TrilinearHilbert.Manuscript.Separate

/-!
# Lemma 6.1 (pp. 40–41): many returns against two square-integrable spectators

"Applying the calculation to `ℓ(h,m)`, for a sufficiently large quasi-polynomial number of integers `ℓ`, produces
correlations of size at least a fixed multiple of `τ₂` between one fixed bounded kernel and tests
`f_ℓ(z) g_ℓ(w)`. … the separated exponentials … are Bessel on the fixed box.  Cauchy–Schwarz in `z` gives …
This is a contradiction."

* `iterate_return` — a return with a linear phase increment, iterated `ℓ` times;
* `bessel_unit` — Bessel's inequality for the characters `e(ℓβw)` on `[0,1)`, with constant `1 + 1/|β|`;
* `Unit2` — square-integrable functions on `[0,1)` of norm at most one;
* **`correlate`** — if all `M` returns are accurate up to `η ≤ τ/2` and the correlation is at least `τ`, then
  `M (τ/2)² ≤ (1 + 1/|β|) S²`.

The clipping of the spectators in the paper is not needed: the translation error is small in supremum norm and
is paired with the `L¹` norms of the spectators, and Bessel's inequality uses only the supremum of the kernel and
the `L²` norm of the second spectator.
-/

namespace TrilinearHilbert.Manuscript.Separate

open MeasureTheory Finset Weyl
open Chart (ep ep_norm ep_add ep_zero ep_int ep_neg ep_hasDerivAt)
open Bands (cs_line)
open scoped Classical ComplexConjugate Real

noncomputable section

/-! ### Iterating a return -/

/-- **Iterating a return.** -/
theorem iterate_return {X : Type*} [AddCommGroup X] [Module ℝ X] {Φ : X → ℂ} {h : X} {R : X →ₗ[ℝ] ℝ} {κ : ℂ}
    (hκ : ‖κ‖ = 1) {η : ℝ} (hstep : ∀ p, ‖Φ (p + h) - κ * ep (R p) * Φ p‖ ≤ η) :
    ∀ ℓ : ℕ, ∃ κ' : ℂ, ‖κ'‖ = 1 ∧ ∀ p, ‖Φ (p + (ℓ : ℝ) • h) - κ' * ep (ℓ * R p) * Φ p‖ ≤ ℓ * η
  | 0 => ⟨1, norm_one, fun p => by
      rw [Nat.cast_zero, zero_smul, add_zero, zero_mul, ep_zero, one_mul, one_mul, sub_self, norm_zero,
        zero_mul]⟩
  | ℓ + 1 => by
      obtain ⟨κ', hκ', ih⟩ := iterate_return hκ hstep ℓ
      refine ⟨κ * κ' * ep (ℓ * R h), by rw [norm_mul, norm_mul, hκ, hκ', ep_norm, mul_one, mul_one],
        fun p => ?_⟩
      have h1 := hstep (p + (ℓ : ℝ) • h)
      have h2 := ih p
      have e1 : p + ((ℓ + 1 : ℕ) : ℝ) • h = p + (ℓ : ℝ) • h + h := by
        rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
      have e2 : R (p + (ℓ : ℝ) • h) = R p + ℓ * R h := by rw [map_add, map_smul, smul_eq_mul]
      have e4 : ((ℓ + 1 : ℕ) : ℝ) * R p = R p + ℓ * R p := by
        rw [Nat.cast_succ]
        ring
      have e3 : Φ (p + ((ℓ + 1 : ℕ) : ℝ) • h) - κ * κ' * ep (ℓ * R h) * ep (((ℓ + 1 : ℕ) : ℝ) * R p) * Φ p =
          (Φ (p + (ℓ : ℝ) • h + h) - κ * ep (R (p + (ℓ : ℝ) • h)) * Φ (p + (ℓ : ℝ) • h)) +
            κ * ep (R (p + (ℓ : ℝ) • h)) * (Φ (p + (ℓ : ℝ) • h) - κ' * ep (ℓ * R p) * Φ p) := by
        rw [e1, e2, e4, ep_add (R p) (ℓ * R p), ep_add (R p) (ℓ * R h)]
        ring
      rw [e3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (κ * _), norm_mul κ, hκ, ep_norm, one_mul, one_mul, Nat.cast_succ]
      linarith

/-! ### Bessel's inequality on the unit interval -/

/-- The characters on the line. -/
theorem ep_line (θ w : ℝ) :
    HasDerivAt (fun w : ℝ => ep (θ * w)) (((2 * π : ℝ) : ℂ) * Complex.I * θ * ep (θ * w)) w := by
  have h1 : HasDerivAt (fun w : ℝ => θ * w) (θ * 1) w := (hasDerivAt_id' w).const_mul θ
  have h2 := HasDerivAt.scomp (h := fun w : ℝ => θ * w) w (ep_hasDerivAt (θ * w)) h1
  refine h2.congr_deriv ?_
  rw [Complex.real_smul, mul_one]
  ring

theorem ep_line_cont (θ : ℝ) : Continuous fun w : ℝ => ep (θ * w) :=
  ep_continuous.comp (continuous_const.mul continuous_id)

/-- The integral of a nontrivial character over whole periods. -/
theorem int_char {θ T : ℝ} (hθ : θ ≠ 0) (hT : 0 ≤ T) {z : ℤ} (hz : θ * T = z) :
    ∫ w in Set.Icc (0 : ℝ) T, ep (θ * w) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((2 * π : ℝ) : ℂ) * Complex.I * θ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) (by exact_mod_cast hθ)
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * π).ne'
  have h1 : ∀ w ∈ Set.uIcc 0 T, HasDerivAt (fun w : ℝ => ep (θ * w)) (c * ep (θ * w)) w := fun w _ => by
    rw [hc]
    exact ep_line θ w
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((continuous_const.mul (ep_line_cont θ)).intervalIntegrable 0 T)
  have h3 : ep (θ * T) - ep (θ * 0) = 0 := by
    rw [hz, ep_int, mul_zero, ep_zero, sub_self]
  rw [h3, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc] at h2
  exact (mul_eq_zero.1 h2).resolve_left hc0

/-- Whole periods covering the unit interval. -/
theorem period_exists {β : ℝ} (hβ : β ≠ 0) :
    ∃ T : ℝ, 1 ≤ T ∧ T ≤ 1 + 1 / |β| ∧ ∃ z : ℤ, β * T = z := by
  have h0 : 0 < |β| := abs_pos.2 hβ
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈|β|⌉₊ := ⟨_, rfl⟩
  have h1 : |β| ≤ N := by
    rw [hN]
    exact Nat.le_ceil _
  have h2 : (N : ℝ) ≤ |β| + 1 := by
    rw [hN]
    exact (Nat.ceil_lt_add_one h0.le).le
  refine ⟨N / |β|, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h0, one_mul]
    exact h1
  · rw [div_le_iff₀ h0, add_mul, one_mul, one_div_mul_cancel h0.ne']
    exact h2
  · rcases abs_choice β with h | h
    · refine ⟨(N : ℤ), ?_⟩
      rw [h, mul_div_cancel₀ _ hβ, Int.cast_natCast]
    · refine ⟨-(N : ℤ), ?_⟩
      rw [h, div_neg, mul_neg, mul_div_cancel₀ _ hβ, Int.cast_neg, Int.cast_natCast]

/-- The mean square of a trigonometric sum over whole periods. -/
theorem trig_sq {β T : ℝ} (hβ : β ≠ 0) (hT : 0 ≤ T) {z : ℤ} (hz : β * T = z) (M : ℕ) (c : ℕ → ℂ) :
    ∫ w in Set.Icc (0 : ℝ) T, ‖∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w)‖ ^ 2 =
      T * ∑ ℓ ∈ range M, ‖c ℓ‖ ^ 2 := by
  have h1 : ∀ w : ℝ, ((‖∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w)‖ ^ 2 : ℝ) : ℂ) =
      ∑ ℓ ∈ range M, ∑ m ∈ range M, conj (c ℓ) * c m * ep (((ℓ : ℝ) - m) * β * w) := by
    intro w
    have h2 := Complex.mul_conj' (∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w))
    rw [map_sum, sum_mul_sum] at h2
    rw [Complex.ofReal_pow, ← h2]
    refine sum_congr rfl fun ℓ _ => sum_congr rfl fun m _ => ?_
    have e : ((ℓ : ℝ) - m) * β * w = ℓ * β * w + -(m * β * w) := by ring
    rw [e, ep_add, ← ep_neg, map_mul, Complex.conj_conj]
    ring
  have hi : ∀ ℓ m : ℕ, Integrable (fun w : ℝ => conj (c ℓ) * c m * ep (((ℓ : ℝ) - m) * β * w))
      ((volume : Measure ℝ).restrict (Set.Icc 0 T)) := fun ℓ m =>
    (continuous_const.mul (ep_line_cont (((ℓ : ℝ) - m) * β))).integrableOn_Icc
  have hone : ∀ ℓ m : ℕ, ∫ w in Set.Icc (0 : ℝ) T, conj (c ℓ) * c m * ep (((ℓ : ℝ) - m) * β * w) =
      if ℓ = m then conj (c ℓ) * c m * T else 0 := by
    intro ℓ m
    rw [integral_const_mul]
    by_cases hlm : ℓ = m
    · rw [if_pos hlm, hlm]
      have e : ∀ w : ℝ, ep (((m : ℝ) - m) * β * w) = 1 := fun w => by
        rw [sub_self, zero_mul, zero_mul, ep_zero]
      rw [integral_congr_ae (ae_of_all _ e), integral_const, measureReal_restrict_apply_univ,
        Real.volume_real_Icc_of_le hT, sub_zero, Complex.real_smul, mul_one]
    · rw [if_neg hlm]
      have hne : ((ℓ : ℝ) - m) * β ≠ 0 :=
        mul_ne_zero (sub_ne_zero.2 fun h => hlm (by exact_mod_cast h)) hβ
      have hz' : ((ℓ : ℝ) - m) * β * T = (((ℓ : ℤ) - m) * z : ℤ) := by
        rw [mul_assoc, hz, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      rw [int_char hne hT hz', mul_zero]
  have h3 : ((∫ w in Set.Icc (0 : ℝ) T, ‖∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w)‖ ^ 2 : ℝ) : ℂ) =
      ((T * ∑ ℓ ∈ range M, ‖c ℓ‖ ^ 2 : ℝ) : ℂ) := by
    calc ((∫ w in Set.Icc (0 : ℝ) T, ‖∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w)‖ ^ 2 : ℝ) : ℂ)
        = ∫ w in Set.Icc (0 : ℝ) T, ((‖∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w)‖ ^ 2 : ℝ) : ℂ) :=
          integral_complex_ofReal.symm
      _ = ∫ w in Set.Icc (0 : ℝ) T, ∑ ℓ ∈ range M, ∑ m ∈ range M,
            conj (c ℓ) * c m * ep (((ℓ : ℝ) - m) * β * w) := integral_congr_ae (ae_of_all _ h1)
      _ = ∑ ℓ ∈ range M, ∫ w in Set.Icc (0 : ℝ) T, ∑ m ∈ range M,
            conj (c ℓ) * c m * ep (((ℓ : ℝ) - m) * β * w) :=
          integral_finsetSum _ fun ℓ _ => integrable_finsetSum _ fun m _ => hi ℓ m
      _ = ∑ ℓ ∈ range M, ∑ m ∈ range M, if ℓ = m then conj (c ℓ) * c m * T else 0 :=
          sum_congr rfl fun ℓ _ => (integral_finsetSum _ fun m _ => hi ℓ m).trans
            (sum_congr rfl fun m _ => hone ℓ m)
      _ = ∑ ℓ ∈ range M, conj (c ℓ) * c ℓ * T := by
          refine sum_congr rfl fun ℓ hℓ => ?_
          rw [Finset.sum_ite_eq, if_pos hℓ]
      _ = ((T * ∑ ℓ ∈ range M, ‖c ℓ‖ ^ 2 : ℝ) : ℂ) := by
          rw [← sum_mul, Complex.ofReal_mul, Complex.ofReal_sum, mul_comm]
          congr 1
          refine sum_congr rfl fun ℓ _ => ?_
          rw [Complex.conj_mul', Complex.ofReal_pow]
  exact_mod_cast h3

/-- **Square-integrable functions on `[0,1)` of norm at most one**, extended by zero. -/
structure Unit2 (F : ℝ → ℂ) : Prop where
  meas : Measurable F
  van : ∀ z, z ∉ Set.Ico (0 : ℝ) 1 → F z = 0
  mem : MemLp F 2 (volume : Measure ℝ)
  le : ∫ z, ‖F z‖ ^ 2 ≤ 1

/-- A square-integrable function on `[0,1)` is integrable. -/
theorem int_of_two {F : ℝ → ℂ} (h0 : ∀ z, z ∉ Set.Ico (0 : ℝ) 1 → F z = 0)
    (hF : MemLp F 2 (volume : Measure ℝ)) : Integrable F := by
  have e : (Set.Ico (0 : ℝ) 1).indicator F = F := by
    funext z
    by_cases hz : z ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, h0 z hz]
  rw [← e]
  refine (integrable_indicator_iff measurableSet_Ico).2 ?_
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  exact (hF.mono_measure Measure.restrict_le_self).integrable one_le_two

theorem Unit2.int {F : ℝ → ℂ} (h : Unit2 F) : Integrable F := int_of_two h.van h.mem

theorem Unit2.sq {F : ℝ → ℂ} (h : Unit2 F) : Integrable fun z => ‖F z‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm h.meas.aestronglyMeasurable).1 h.mem

theorem Unit2.l1 {F : ℝ → ℂ} (h : Unit2 F) : ∫ z, ‖F z‖ ≤ 1 := by
  have h1 : ∀ z, ‖F z‖ ≤ 1 / 2 * ‖F z‖ ^ 2 + 1 / 2 * (Set.Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) z := by
    intro z
    by_cases hz : z ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz]
      nlinarith [sq_nonneg (‖F z‖ - 1)]
    · rw [Set.indicator_of_notMem hz, h.van z hz, norm_zero]
      norm_num
  have i1 : Integrable fun z => 1 / 2 * ‖F z‖ ^ 2 := h.sq.const_mul _
  have i2 : Integrable fun z => 1 / 2 * (Set.Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) z :=
    ((integrable_indicator_iff measurableSet_Ico).2
      (integrableOn_const (hs := measure_Ico_lt_top.ne))).const_mul _
  calc ∫ z, ‖F z‖ ≤ ∫ z, (1 / 2 * ‖F z‖ ^ 2 +
        1 / 2 * (Set.Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) z) :=
        integral_mono h.int.norm (i1.add i2) h1
    _ = 1 / 2 * (∫ z, ‖F z‖ ^ 2) + 1 / 2 * 1 := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
          integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le zero_le_one, sub_zero,
          smul_eq_mul, mul_one]
    _ ≤ 1 := by linarith [h.le]

/-- An integrable function times a bounded one. -/
theorem bd_int {f k : ℝ → ℂ} (hf : Integrable f) (mk : AEStronglyMeasurable k (volume : Measure ℝ)) {B : ℝ}
    (hk : ∀ w, ‖k w‖ ≤ B) : Integrable fun w => f w * k w :=
  (hf.norm.mul_const B).mono' (hf.1.mul mk) (ae_of_all _ fun w => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hk w) (norm_nonneg _))

theorem bd_le {f k : ℝ → ℂ} (hf : Integrable f) (h1 : ∫ w, ‖f w‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hk : ∀ w, ‖k w‖ ≤ B) : ‖∫ w, f w * k w‖ ≤ B := by
  have h2 : ‖∫ w, f w * k w‖ ≤ ∫ w, ‖f w‖ * B :=
    norm_integral_le_of_norm_le (hf.norm.mul_const B) (ae_of_all _ fun w => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hk w) (norm_nonneg _))
  rw [integral_mul_const] at h2
  calc ‖∫ w, f w * k w‖ ≤ (∫ w, ‖f w‖) * B := h2
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right h1 hB
    _ = B := one_mul B

/-- **Bessel's inequality** for the characters `e(ℓβw)`, `ℓ < M`, on the unit interval. -/
theorem bessel_unit {g : ℝ → ℂ} (h0 : ∀ w, w ∉ Set.Ico (0 : ℝ) 1 → g w = 0)
    (hg : MemLp g 2 (volume : Measure ℝ)) {β : ℝ} (hβ : β ≠ 0) (M : ℕ) :
    ∑ ℓ ∈ range M, ‖∫ w, g w * ep (ℓ * β * w)‖ ^ 2 ≤ (1 + 1 / |β|) * ∫ w, ‖g w‖ ^ 2 := by
  obtain ⟨T, hT1, hT2, z, hz⟩ := period_exists hβ
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun (ℓ : ℕ) => ∫ w, g w * ep (ℓ * β * w) := ⟨_, rfl⟩
  have hce : ∀ ℓ : ℕ, ∫ w, g w * ep (ℓ * β * w) = c ℓ := fun ℓ => by rw [hc]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ ℓ ∈ range M, ‖c ℓ‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ w, ‖g w‖ ^ 2 := ⟨_, rfl⟩
  have hsum : ∑ ℓ ∈ range M, ‖∫ w, g w * ep (ℓ * β * w)‖ ^ 2 = S := by
    rw [hS]
    exact sum_congr rfl fun ℓ _ => by rw [hce]
  rw [hsum, ← hA]
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact integral_nonneg fun _ => sq_nonneg _
  have ig := int_of_two h0 hg
  have hgi : ∀ ℓ : ℕ, Integrable fun w => g w * ep (ℓ * β * w) := fun ℓ =>
    bd_int ig (ep_line_cont (ℓ * β)).aestronglyMeasurable (B := 1) fun w => (ep_norm _).le
  -- the dual sum
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℂ, q = fun w => ∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w) := ⟨_, rfl⟩
  have hqe : ∀ w, q w = ∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w) := fun w => by rw [hq]
  have cq : Continuous q := by
    rw [hq]
    exact continuous_finsetSum _ fun ℓ _ => continuous_const.mul (ep_line_cont (ℓ * β))
  have bq : ∀ w, ‖q w‖ ≤ ∑ ℓ ∈ range M, ‖c ℓ‖ := by
    intro w
    rw [hqe]
    refine (norm_sum_le _ _).trans (sum_le_sum fun ℓ _ => ?_)
    rw [norm_mul, ep_norm, mul_one, RCLike.norm_conj]
  have hQ : MemLp ((Set.Icc (0 : ℝ) T).indicator q) 2 (volume : Measure ℝ) := by
    refine (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 ?_
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) T)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    exact MemLp.of_bound cq.aestronglyMeasurable (∑ ℓ ∈ range M, ‖c ℓ‖) (ae_of_all _ bq)
  have e1 : ∫ w, g w * (Set.Icc (0 : ℝ) T).indicator q w = ((S : ℝ) : ℂ) := by
    have p1 : ∀ w, g w * (Set.Icc (0 : ℝ) T).indicator q w =
        ∑ ℓ ∈ range M, conj (c ℓ) * (g w * ep (ℓ * β * w)) := by
      intro w
      by_cases hw : w ∈ Set.Icc (0 : ℝ) T
      · rw [Set.indicator_of_mem hw, hqe, mul_sum]
        exact sum_congr rfl fun ℓ _ => by ring
      · have h1 : g w = 0 := h0 w fun h => hw ⟨h.1, h.2.le.trans hT1⟩
        rw [h1, zero_mul]
        exact (sum_eq_zero fun ℓ _ => by rw [zero_mul, mul_zero]).symm
    calc ∫ w, g w * (Set.Icc (0 : ℝ) T).indicator q w
        = ∫ w, ∑ ℓ ∈ range M, conj (c ℓ) * (g w * ep (ℓ * β * w)) := integral_congr_ae (ae_of_all _ p1)
      _ = ∑ ℓ ∈ range M, ∫ w, conj (c ℓ) * (g w * ep (ℓ * β * w)) :=
          integral_finsetSum _ fun ℓ _ => (hgi ℓ).const_mul _
      _ = ((S : ℝ) : ℂ) := by
          rw [hS, Complex.ofReal_sum]
          refine sum_congr rfl fun ℓ _ => ?_
          rw [integral_const_mul, hce, Complex.conj_mul', Complex.ofReal_pow]
  have e2 : ∫ w, ‖(Set.Icc (0 : ℝ) T).indicator q w‖ ^ 2 = T * S := by
    have p2 : ∀ w, ‖(Set.Icc (0 : ℝ) T).indicator q w‖ ^ 2 =
        (Set.Icc (0 : ℝ) T).indicator (fun w => ‖∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w)‖ ^ 2) w := by
      intro w
      by_cases hw : w ∈ Set.Icc (0 : ℝ) T
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, hqe]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, norm_zero, zero_pow two_ne_zero]
    calc ∫ w, ‖(Set.Icc (0 : ℝ) T).indicator q w‖ ^ 2 = ∫ w, (Set.Icc (0 : ℝ) T).indicator
          (fun w => ‖∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w)‖ ^ 2) w := integral_congr_ae (ae_of_all _ p2)
      _ = ∫ w in Set.Icc (0 : ℝ) T, ‖∑ ℓ ∈ range M, conj (c ℓ) * ep (ℓ * β * w)‖ ^ 2 :=
          integral_indicator measurableSet_Icc
      _ = T * S := by
          rw [hS]
          exact trig_sq hβ hT0 hz M c
  have h3 := cs_line hg hQ
  rw [e1, e2, ← hA, Complex.norm_real, Real.norm_of_nonneg hS0] at h3
  have hTS : 0 ≤ T * S := mul_nonneg hT0 hS0
  have h4 : S ^ 2 ≤ A * (T * S) := by
    have h5 := pow_le_pow_left₀ hS0 h3 2
    rwa [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hTS] at h5
  rcases hS0.eq_or_lt with h6 | h6
  · rw [← h6]
    exact mul_nonneg (by linarith) hA0
  · have h7 : S ≤ T * A := by
      have h8 : S * S ≤ T * A * S := by
        have e : S * S = S ^ 2 := by ring
        rw [e]
        linarith
      exact le_of_mul_le_mul_right h8 h6
    exact h7.trans (mul_le_mul_of_nonneg_right hT2 hA0)

/-! ### Many returns -/

/-- **Correlation against two spectators along many returns.** -/
theorem correlate {Φ : ℝ × ℝ → ℂ} (cΦ : Continuous Φ) {S : ℝ} (hS : ∀ p, ‖Φ p‖ ≤ S)
    (h0 : ∀ z w, z ∉ Set.Icc (0 : ℝ) 1 → Φ (z, w) = 0) {F G : ℝ → ℂ} (hF : Unit2 F) (hG : Unit2 G)
    {h α β : ℝ} (hβ : β ≠ 0) {M : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hret : ∀ ℓ : ℕ, ℓ < M → ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ z w,
      ‖Φ (z + ℓ * h, w) - κ * ep (ℓ * α * z + ℓ * β * w) * Φ (z, w)‖ ≤ η)
    {τ : ℝ} (hτ : τ ≤ ‖∫ z, F z * ∫ w, G w * Φ (z, w)‖) (hητ : 2 * η ≤ τ) :
    M * (τ / 2) ^ 2 ≤ (1 + 1 / |β|) * S ^ 2 := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hb0 : 0 ≤ 1 + 1 / |β| := by positivity
  have mΦ : ∀ z, Measurable fun w => Φ (z, w) := fun z =>
    (cΦ.comp (continuous_const.prodMk continuous_id)).measurable
  have iG := hG.int
  have iF := hF.int
  -- the coefficients
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ → ℂ, c = fun (ℓ : ℕ) z => ∫ w, G w * Φ (z, w) * ep (ℓ * β * w) := ⟨_, rfl⟩
  have hce : ∀ ℓ z, c ℓ z = ∫ w, G w * Φ (z, w) * ep (ℓ * β * w) := fun ℓ z => by rw [hc]
  have hce' : ∀ ℓ z, c ℓ z = ∫ w, G w * (Φ (z, w) * ep (ℓ * β * w)) := fun ℓ z => by
    rw [hce]
    exact integral_congr_ae (ae_of_all _ fun w => mul_assoc _ _ _)
  have kb : ∀ (ℓ : ℕ) z w, ‖Φ (z, w) * ep (ℓ * β * w)‖ ≤ S := fun ℓ z w => by
    rw [norm_mul, ep_norm, mul_one]
    exact hS _
  have cb : ∀ ℓ z, ‖c ℓ z‖ ≤ S := fun ℓ z => by
    rw [hce']
    exact bd_le iG hG.l1 hS0 (kb ℓ z)
  have cv : ∀ ℓ z, z ∉ Set.Icc (0 : ℝ) 1 → c ℓ z = 0 := by
    intro ℓ z hz
    rw [hce]
    refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
    show G w * Φ (z, w) * ep (ℓ * β * w) = 0
    rw [h0 z w hz, mul_zero, zero_mul]
  have cm : ∀ ℓ, StronglyMeasurable (c ℓ) := by
    intro ℓ
    have h1 : Measurable fun p : ℝ × ℝ => G p.2 * Φ (p.1, p.2) * ep (ℓ * β * p.2) :=
      ((hG.meas.comp measurable_snd).mul cΦ.measurable).mul ((ep_line_cont (ℓ * β)).measurable.comp measurable_snd)
    have h2 : c ℓ = fun z => ∫ w, G w * Φ (z, w) * ep (ℓ * β * w) := funext (hce ℓ)
    rw [h2]
    exact h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have iI : ∀ C : ℝ, Integrable ((Set.Icc (0 : ℝ) 1).indicator fun _ => C) := fun C =>
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have csq : ∀ ℓ, Integrable fun z => ‖c ℓ z‖ ^ 2 := by
    intro ℓ
    refine (iI (S ^ 2)).mono' ((cm ℓ).norm.measurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz]
      exact pow_le_pow_left₀ (norm_nonneg _) (cb ℓ z) 2
    · rw [Set.indicator_of_notMem hz, cv ℓ z hz, norm_zero, zero_pow two_ne_zero]
  -- one return
  have hone : ∀ ℓ : ℕ, ℓ < M → (τ / 2) ^ 2 ≤ ∫ z, ‖c ℓ z‖ ^ 2 := by
    intro ℓ hℓ
    obtain ⟨κ, hκ, hr⟩ := hret ℓ hℓ
    obtain ⟨s, hs⟩ : ∃ s, s = (ℓ : ℝ) * h := ⟨_, rfl⟩
    rw [← hs] at hr
    obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℂ, J = fun z => ∫ w, G w * Φ (z, w) := ⟨_, rfl⟩
    have hJe : ∀ z, J z = ∫ w, G w * Φ (z, w) := fun z => by rw [hJ]
    have Jm : StronglyMeasurable J := by
      have h1 : Measurable fun p : ℝ × ℝ => G p.2 * Φ (p.1, p.2) :=
        (hG.meas.comp measurable_snd).mul cΦ.measurable
      rw [hJ]
      exact h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    -- the main term and the difference
    obtain ⟨m, hm⟩ : ∃ m : ℝ → ℂ, m = fun z => κ * ep (ℓ * α * z) * c ℓ z := ⟨_, rfl⟩
    have hme : ∀ z, m z = κ * ep (ℓ * α * z) * c ℓ z := fun z => by rw [hm]
    have mn : ∀ z, ‖m z‖ = ‖c ℓ z‖ := fun z => by
      rw [hme, norm_mul, norm_mul, hκ, ep_norm, one_mul, one_mul]
    have mm : StronglyMeasurable m := by
      rw [hm]
      exact ((continuous_const.mul (ep_line_cont (ℓ * α))).stronglyMeasurable).mul (cm ℓ)
    have t2 : ∀ z, ‖J (z + s) - m z‖ ≤ η := by
      intro z
      have i1 : Integrable fun w => G w * Φ (z + s, w) :=
        bd_int iG (mΦ _).aestronglyMeasurable fun w => hS _
      have i2 : Integrable fun w => G w * (Φ (z, w) * ep (ℓ * β * w)) :=
        bd_int iG ((mΦ z).mul (ep_line_cont (ℓ * β)).measurable).aestronglyMeasurable (kb ℓ z)
      have e1 : J (z + s) - m z = ∫ w, G w * (Φ (z + s, w) -
          κ * ep (ℓ * α * z + ℓ * β * w) * Φ (z, w)) := by
        rw [hJe, hme, hce', ← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        show G w * Φ (z + s, w) - κ * ep (ℓ * α * z) * (G w * (Φ (z, w) * ep (ℓ * β * w))) =
          G w * (Φ (z + s, w) - κ * ep (ℓ * α * z + ℓ * β * w) * Φ (z, w))
        rw [ep_add]
        ring
      rw [e1]
      exact bd_le iG hG.l1 hη fun w => hr z w
    -- translation in `z`
    have iFs : Integrable fun z => F (z + s) := iF.comp_add_right s
    have Fs1 : ∫ z, ‖F (z + s)‖ ≤ 1 :=
      (integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun z => ‖F z‖) s).le.trans hF.l1
    have Fs2 : ∫ z, ‖F (z + s)‖ ^ 2 ≤ 1 :=
      (integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun z => ‖F z‖ ^ 2) s).le.trans hF.le
    have hFs : MemLp (fun z => F (z + s)) 2 (volume : Measure ℝ) :=
      hF.mem.comp_measurePreserving (measurePreserving_add_right volume s)
    have hml : MemLp m 2 (volume : Measure ℝ) := by
      refine (memLp_two_iff_integrable_sq_norm mm.aestronglyMeasurable).2 ((csq ℓ).congr ?_)
      exact ae_of_all _ fun z => by
        show ‖c ℓ z‖ ^ 2 = ‖m z‖ ^ 2
        rw [mn]
    have Jsm : AEStronglyMeasurable (fun z => J (z + s) - m z) (volume : Measure ℝ) :=
      ((Jm.comp_measurable (measurable_id.add measurable_const)).sub mm).aestronglyMeasurable
    have i3 : Integrable fun z => F (z + s) * m z :=
      bd_int iFs mm.aestronglyMeasurable (B := S) fun z => by
        rw [mn]
        exact cb ℓ z
    have i4 : Integrable fun z => F (z + s) * (J (z + s) - m z) := bd_int iFs Jsm t2
    have t4 : ∫ z, F z * ∫ w, G w * Φ (z, w) =
        (∫ z, F (z + s) * m z) + ∫ z, F (z + s) * (J (z + s) - m z) := by
      have h1 : ∫ z, F z * ∫ w, G w * Φ (z, w) = ∫ z, F z * J z :=
        integral_congr_ae (ae_of_all _ fun z => by
          show F z * ∫ w, G w * Φ (z, w) = F z * J z
          rw [hJe])
      rw [h1, ← integral_add i3 i4, ← integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun z => F z * J z) s]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show F (z + s) * J (z + s) = F (z + s) * m z + F (z + s) * (J (z + s) - m z)
      ring
    have t5 : ‖∫ z, F (z + s) * m z‖ ≤ √(∫ z, ‖c ℓ z‖ ^ 2) := by
      have h1 := cs_line hFs hml
      have h2 : ∫ z, ‖m z‖ ^ 2 = ∫ z, ‖c ℓ z‖ ^ 2 := integral_congr_ae (ae_of_all _ fun z => by
        show ‖m z‖ ^ 2 = ‖c ℓ z‖ ^ 2
        rw [mn])
      rw [h2] at h1
      have h3 : √(∫ z, ‖F (z + s)‖ ^ 2) ≤ 1 := (Real.sqrt_le_sqrt Fs2).trans_eq Real.sqrt_one
      calc ‖∫ z, F (z + s) * m z‖ ≤ √(∫ z, ‖F (z + s)‖ ^ 2) * √(∫ z, ‖c ℓ z‖ ^ 2) := h1
        _ ≤ 1 * √(∫ z, ‖c ℓ z‖ ^ 2) := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
        _ = √(∫ z, ‖c ℓ z‖ ^ 2) := one_mul _
    have t6 : ‖∫ z, F (z + s) * (J (z + s) - m z)‖ ≤ η := bd_le iFs Fs1 hη t2
    have t7 : τ / 2 ≤ √(∫ z, ‖c ℓ z‖ ^ 2) := by
      rw [t4] at hτ
      have h1 := hτ.trans (norm_add_le _ _)
      linarith
    have h8 : 0 ≤ ∫ z, ‖c ℓ z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h9 := pow_le_pow_left₀ (by linarith : 0 ≤ τ / 2) t7 2
    rwa [Real.sq_sqrt h8] at h9
  -- Bessel for every `z`
  have hbes : ∀ z, ∑ ℓ ∈ range M, ‖c ℓ z‖ ^ 2 ≤
      (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 + 1 / |β|) * S ^ 2) z := by
    intro z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz]
      have gm : AEStronglyMeasurable (fun w => G w * Φ (z, w)) (volume : Measure ℝ) :=
        (hG.meas.mul (mΦ z)).aestronglyMeasurable
      have gp : ∀ w, ‖G w * Φ (z, w)‖ ^ 2 ≤ S ^ 2 * ‖G w‖ ^ 2 := fun w => by
        rw [norm_mul, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hS _) 2) (sq_nonneg _)
      have g2 : Integrable fun w => ‖G w * Φ (z, w)‖ ^ 2 :=
        (hG.sq.const_mul (S ^ 2)).mono' ((hG.meas.mul (mΦ z)).norm.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun w => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact gp w)
      have h1 := bessel_unit (g := fun w => G w * Φ (z, w)) (fun w hw => by
        show G w * Φ (z, w) = 0
        rw [hG.van w hw, zero_mul]) ((memLp_two_iff_integrable_sq_norm gm).2 g2) hβ M
      have h2 : ∫ w, ‖G w * Φ (z, w)‖ ^ 2 ≤ S ^ 2 := by
        calc ∫ w, ‖G w * Φ (z, w)‖ ^ 2 ≤ ∫ w, S ^ 2 * ‖G w‖ ^ 2 :=
              integral_mono g2 (hG.sq.const_mul _) gp
          _ = S ^ 2 * ∫ w, ‖G w‖ ^ 2 := integral_const_mul _ _
          _ ≤ S ^ 2 * 1 := mul_le_mul_of_nonneg_left hG.le (sq_nonneg _)
          _ = S ^ 2 := mul_one _
      have h3 : ∑ ℓ ∈ range M, ‖c ℓ z‖ ^ 2 =
          ∑ ℓ ∈ range M, ‖∫ w, G w * Φ (z, w) * ep (ℓ * β * w)‖ ^ 2 :=
        sum_congr rfl fun ℓ _ => by rw [hce]
      rw [h3]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hb0)
    · rw [Set.indicator_of_notMem hz]
      refine (sum_eq_zero fun ℓ _ => ?_).le
      rw [cv ℓ z hz, norm_zero, zero_pow two_ne_zero]
  calc (M : ℝ) * (τ / 2) ^ 2 = ∑ _ℓ ∈ range M, (τ / 2) ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ ℓ ∈ range M, ∫ z, ‖c ℓ z‖ ^ 2 := sum_le_sum fun ℓ hℓ => hone ℓ (mem_range.1 hℓ)
    _ = ∫ z, ∑ ℓ ∈ range M, ‖c ℓ z‖ ^ 2 := (integral_finsetSum _ fun ℓ _ => csq ℓ).symm
    _ ≤ ∫ z, (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 + 1 / |β|) * S ^ 2) z :=
        integral_mono (integrable_finsetSum _ fun ℓ _ => csq ℓ) (iI _) hbes
    _ = (1 + 1 / |β|) * S ^ 2 := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le zero_le_one, sub_zero,
          smul_eq_mul, one_mul]

end

end TrilinearHilbert.Manuscript.Separate

/-!
# Lemma 6.1 (p. 40): the four-linear form in the coordinates of the two spectators

"In centered, rescaled spectator coordinates `(z, w)`, the linear parts of the source coordinates are
`r(ξ_i z + ζ_i w)` and `r(ξ_j z + ζ_j w)`, where `ξ_l = (b-l)/(b-a)`, `ζ_l = (l-a)/(b-a)`."

* `lip_of_second`, `adm_lip` — an admissible kernel is Lipschitz (from the bounds for the second derivatives and the
  support);
* `tc`, `xc`, `slot_c`, `c_inv` — the change of variables;
* `kc`, `kc_cont`, `kc_le`, `kc_lip`, `kc_supp` — the kernel in the new coordinates, on the Euclidean plane `Sp ℝ`;
* `pair_change` — `∫∫ Ψ(x + st, x + s't) dx dt = |s' - s|⁻¹ ∫∫ Ψ`;
* **`form_coord`** — the form with two bounded sources and two spectators.
-/

namespace TrilinearHilbert.Manuscript.Separate

open MeasureTheory Weyl
open VonNeumann (Admissible dir Dxx Dtt dir_smooth deriv_x deriv_t nrm)
open Detect (sl sl_ne sl_inv yy yy_measurable Gf Fm Ker ker_of nW nW_adm Fm_congr res01 res01_of slots_ne)
open Decomposition (ν0)
open LocalFit (FF FF_eq L2 Opp nrm_meas)
open Bands (Sp pt)
open Identities (xi ze)
open scoped Classical

noncomputable section

/-! ### Kernels are Lipschitz -/

/-- A function with compact support and bounded second derivative is Lipschitz. -/
theorem lip_of_second {f f' f'' : ℝ → ℂ} {a b D : ℝ} (hab : a ≤ b) (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (hD : ∀ x, ‖f'' x‖ ≤ D) (h0 : ∀ x, x ∉ Set.Icc a b → f x = 0)
    (x y : ℝ) : ‖f y - f x‖ ≤ D * (b - a + 1) * ‖y - x‖ := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hz : ∀ x, x ∉ Set.Icc a b → f' x = 0 := by
    intro x hx
    have hop : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
    have h3 : f =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hop.mem_nhds hx] with y hy
      exact h0 y hy
    exact (h1 x).unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h3)
  have hb : ∀ x, ‖f' x‖ ≤ D * (b - a + 1) := by
    intro x
    by_cases hx : x ∈ Set.Icc a b
    · have h4 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (f' := f'') (C := D)
        (s := Set.univ) (fun z _ => (h2 z).hasDerivWithinAt) (fun z _ => hD z) convex_univ
        (Set.mem_univ (a - 1)) (Set.mem_univ x)
      rw [hz (a - 1) (fun h => by linarith [h.1]), sub_zero] at h4
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hD0)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    · rw [hz x hx, norm_zero]
      exact mul_nonneg hD0 (by linarith)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := D * (b - a + 1))
    (s := Set.univ) (fun z _ => (h1 z).hasDerivWithinAt) (fun z _ => hb z) convex_univ (Set.mem_univ x)
    (Set.mem_univ y)

/-- **A normalized admissible kernel is Lipschitz.** -/
theorem adm_lip {D : ℝ} {W : ℝ → ℝ → ℂ} (hW : Admissible 0 1 D W) (x x' t t' : ℝ) :
    ‖W x t - W x' t'‖ ≤ 2 * D * |x - x'| + 3 * D * |t - t'| := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℂ, F = fun p : ℝ × ℝ => W p.1 p.2 := ⟨_, rfl⟩
  have hFe : ∀ x t, F (x, t) = W x t := fun x t => by rw [hF]
  have hF4 : ContDiff ℝ (4 : ℕ) F := by
    rw [hF]
    exact_mod_cast hW.smooth
  have hF2 : ContDiff ℝ (2 : ℕ) F := hF4.of_le (by norm_num)
  have dF : Differentiable ℝ F := hF2.differentiable (by norm_num)
  have d1 : ∀ v, Differentiable ℝ (dir v F) := fun v =>
    (dir_smooth (k := 1) hF2 v).differentiable (by norm_num)
  have bx : ∀ p, ‖dir (1, 0) (dir (1, 0) F) p‖ ≤ D := by
    intro p
    have h := hW.bx p
    rw [one_pow, one_mul, ← hF] at h
    exact h
  have bt : ∀ p, ‖dir (0, 1) (dir (0, 1) F) p‖ ≤ D := by
    intro p
    have h := hW.bt p
    rw [one_pow, one_mul, ← hF] at h
    exact h
  have hs : ∀ x t, W x t ≠ 0 → (0 < x ∧ x < 1) ∧ 0 < x + t ∧ x + t < 1 := by
    intro x t h
    have h0 := hW.supp x t h 0
    have h1 := hW.supp x t h 1
    have a0 : x + (((0 : Fin 4) : ℕ) : ℝ) * t = x := by
      rw [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    have a1 : x + (((1 : Fin 4) : ℕ) : ℝ) * t = x + t := by
      have a2 : (((1 : Fin 4) : ℕ) : ℝ) = 1 := by
        show ((1 : ℕ) : ℝ) = 1
        exact Nat.cast_one
      rw [a2, one_mul]
    rw [a0, zero_add] at h0
    rw [a1, zero_add] at h1
    exact ⟨h0, h1⟩
  have l1 := lip_of_second (f := fun y => F (y, t)) (f' := fun y => dir (1, 0) F (y, t))
    (f'' := fun y => dir (1, 0) (dir (1, 0) F) (y, t)) (a := 0) (b := 1) (D := D) zero_le_one
    (fun y => deriv_x dF y t) (fun y => deriv_x (d1 _) y t) (fun y => bx _) (fun y hy => by
      show F (y, t) = 0
      rw [hFe]
      by_contra h
      exact hy ⟨(hs y t h).1.1.le, (hs y t h).1.2.le⟩) x' x
  have l2 := lip_of_second (f := fun y => F (x', y)) (f' := fun y => dir (0, 1) F (x', y))
    (f'' := fun y => dir (0, 1) (dir (0, 1) F) (x', y)) (a := -1) (b := 1) (D := D) (by norm_num)
    (fun y => deriv_t dF x' y) (fun y => deriv_t (d1 _) x' y) (fun y => bt _) (fun y hy => by
      show F (x', y) = 0
      rw [hFe]
      by_contra h
      have h1 := hs x' y h
      exact hy ⟨by linarith [h1.1.2, h1.2.1], by linarith [h1.1.1, h1.2.2]⟩) t' t
  have l1' : ‖W x t - W x' t‖ ≤ 2 * D * |x - x'| := by
    have h : ‖F (x, t) - F (x', t)‖ ≤ D * (1 - 0 + 1) * ‖x - x'‖ := l1
    rw [hFe, hFe, Real.norm_eq_abs] at h
    exact h.trans (le_of_eq (by ring))
  have l2' : ‖W x' t - W x' t'‖ ≤ 3 * D * |t - t'| := by
    have h : ‖F (x', t) - F (x', t')‖ ≤ D * (1 - -1 + 1) * ‖t - t'‖ := l2
    rw [hFe, hFe, Real.norm_eq_abs] at h
    exact h.trans (le_of_eq (by ring))
  calc ‖W x t - W x' t'‖ = ‖(W x t - W x' t) + (W x' t - W x' t')‖ := by
        congr 1
        ring
    _ ≤ ‖W x t - W x' t‖ + ‖W x' t - W x' t'‖ := norm_add_le _ _
    _ ≤ _ := add_le_add l1' l2'

/-! ### The change of variables -/

/-- The step and the base point, from the values `z` at slot `a` and `w` at slot `b`. -/
def tc (a b : Fin 4) (z w : ℝ) : ℝ := (w - z) / (sl b - sl a)

def xc (a b : Fin 4) (z w : ℝ) : ℝ := z - sl a * tc a b z w

theorem sl_sub {a b : Fin 4} (h : a ≠ b) : sl b - sl a ≠ 0 := sub_ne_zero.2 (sl_ne h).symm

theorem sl_le (a : Fin 4) : 0 ≤ sl a ∧ sl a ≤ 3 := by
  have h := a.isLt
  constructor
  · exact Nat.cast_nonneg _
  · have h1 : (a : ℕ) ≤ 3 := by omega
    show ((a : ℕ) : ℝ) ≤ 3
    exact_mod_cast h1

/-- **The value at slot `l`** is `ξ_l z + ζ_l w`. -/
theorem slot_c {a b : Fin 4} (h : a ≠ b) (l : Fin 4) (z w : ℝ) :
    xc a b z w + sl l * tc a b z w = xi a b l * z + ze a b l * w := by
  have h0 := sl_sub h
  unfold xc tc
  show z - sl a * ((w - z) / (sl b - sl a)) + sl l * ((w - z) / (sl b - sl a)) =
    (sl b - sl l) / (sl b - sl a) * z + (sl l - sl a) / (sl b - sl a) * w
  first
    | (field_simp; done)
    | (field_simp; ring)

theorem slot_a (a b : Fin 4) (z w : ℝ) : xc a b z w + sl a * tc a b z w = z := by
  unfold xc
  ring

theorem slot_b {a b : Fin 4} (h : a ≠ b) (z w : ℝ) : xc a b z w + sl b * tc a b z w = w := by
  have h0 := sl_sub h
  have h1 : (w - z) / (sl b - sl a) * (sl b - sl a) = w - z := div_mul_cancel₀ _ h0
  unfold xc tc
  linear_combination h1

theorem c_inv {a b : Fin 4} (h : a ≠ b) (x t : ℝ) :
    tc a b (x + sl a * t) (x + sl b * t) = t ∧ xc a b (x + sl a * t) (x + sl b * t) = x := by
  have h0 := sl_sub h
  have e1 : tc a b (x + sl a * t) (x + sl b * t) = t := by
    unfold tc
    have e : x + sl b * t - (x + sl a * t) = t * (sl b - sl a) := by ring
    rw [e, mul_div_cancel_right₀ _ h0]
  refine ⟨e1, ?_⟩
  unfold xc
  rw [e1]
  ring

/-- **The two-variable substitution**, for the Bochner integral. -/
theorem pair_change {Ψ : ℝ × ℝ → ℂ} (mΨ : Measurable Ψ)
    (iΨ : Integrable Ψ ((volume : Measure ℝ).prod volume)) {s s' : ℝ} (h : s ≠ s') :
    ∫ p : ℝ × ℝ, Ψ (p.1 + s * p.2, p.1 + s' * p.2) =
      ((|(s' - s)⁻¹| : ℝ) : ℂ) * ∫ z, ∫ w, Ψ (z, w) := by
  have hg0 : s' - s ≠ 0 := sub_ne_zero.2 h.symm
  have hKi := (integrable_prod_iff mΨ.aestronglyMeasurable).1 iΨ
  -- the integrand along `w = z + (s' - s) t`
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ × ℝ → ℂ, Θ = fun p => Ψ (p.1, p.1 + (s' - s) * p.2) := ⟨_, rfl⟩
  have m1 : Measurable Θ := by
    rw [hΘ]
    exact mΨ.comp (measurable_fst.prodMk (measurable_fst.add (measurable_const.mul measurable_snd)))
  have i1 : Integrable Θ ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff m1.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hKi.1] with y hy
      rw [hΘ]
      exact MeanZero.integrable_sub hy hg0 y
    · refine (hKi.2.const_mul |(s' - s)⁻¹|).congr (ae_of_all _ fun y => ?_)
      rw [hΘ]
      show |(s' - s)⁻¹| * ∫ y', ‖Ψ (y, y')‖ = ∫ t, ‖Ψ (y, y + (s' - s) * t)‖
      rw [MeanZero.int_sub (fun y' => ‖Ψ (y, y')‖) y, smul_eq_mul]
  -- the original integrand
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → ℂ, Φ = fun p => Θ (p.1 + s * p.2, p.2) := ⟨_, rfl⟩
  have m2 : Measurable Φ := by
    rw [hΦ]
    exact m1.comp ((measurable_fst.add (measurable_const.mul measurable_snd)).prodMk measurable_snd)
  have i1' := (integrable_prod_iff' m1.aestronglyMeasurable).1 i1
  have i2 : Integrable Φ ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff' m2.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [i1'.1] with t ht
      rw [hΦ]
      exact ht.comp_add_right (s * t)
    · refine i1'.2.congr (ae_of_all _ fun t => ?_)
      rw [hΦ]
      exact (integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun y => ‖Θ (y, t)‖) (s * t)).symm
  have hΦe : ∀ p : ℝ × ℝ, Ψ (p.1 + s * p.2, p.1 + s' * p.2) = Φ p := by
    intro p
    rw [hΦ, hΘ]
    show Ψ (p.1 + s * p.2, p.1 + s' * p.2) = Ψ (p.1 + s * p.2, p.1 + s * p.2 + (s' - s) * p.2)
    have e : p.1 + s * p.2 + (s' - s) * p.2 = p.1 + s' * p.2 := by ring
    rw [e]
  calc ∫ p : ℝ × ℝ, Ψ (p.1 + s * p.2, p.1 + s' * p.2) = ∫ p : ℝ × ℝ, Φ p :=
        integral_congr_ae (ae_of_all _ hΦe)
    _ = ∫ x, ∫ t, Φ (x, t) := integral_prod Φ i2
    _ = ∫ t, ∫ x, Φ (x, t) := integral_integral_swap (f := fun x t => Φ (x, t)) i2
    _ = ∫ t, ∫ y, Θ (y, t) := integral_congr_ae (ae_of_all _ fun t => by
        show ∫ x, Φ (x, t) = ∫ y, Θ (y, t)
        rw [hΦ]
        exact integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun y => Θ (y, t)) (s * t))
    _ = ∫ y, ∫ t, Θ (y, t) := (integral_integral_swap (f := fun y t => Θ (y, t)) i1).symm
    _ = ∫ y, ((|(s' - s)⁻¹| : ℝ) : ℂ) * ∫ y', Ψ (y, y') := integral_congr_ae (ae_of_all _ fun y => by
        show ∫ t, Θ (y, t) = ((|(s' - s)⁻¹| : ℝ) : ℂ) * ∫ y', Ψ (y, y')
        rw [hΘ]
        show ∫ t, Ψ (y, y + (s' - s) * t) = ((|(s' - s)⁻¹| : ℝ) : ℂ) * ∫ y', Ψ (y, y')
        rw [MeanZero.int_sub (fun y' => Ψ (y, y')) y, Complex.real_smul])
    _ = _ := integral_const_mul _ _

/-! ### The kernel in the new coordinates -/

/-- The kernel as a function of the values at the slots `a, b`. -/
def kc (a b : Fin 4) (W : ℝ → ℝ → ℂ) (p : Sp ℝ) : ℂ := W (xc a b p.fst p.snd) (tc a b p.fst p.snd)

section Kernel

variable {a b : Fin 4} {D : ℝ} {W : ℝ → ℝ → ℂ}

theorem fst_cont : Continuous fun p : Sp ℝ => p.fst := WithLp.continuous_fst 2 ℝ ℝ

theorem snd_cont : Continuous fun p : Sp ℝ => p.snd := WithLp.continuous_snd 2 ℝ ℝ

theorem kc_cont (hW : Admissible 0 1 D W) : Continuous (kc a b W) := by
  have h1 : Continuous fun p : ℝ × ℝ => W p.1 p.2 := hW.smooth.continuous
  have ct : Continuous fun p : Sp ℝ => tc a b p.fst p.snd := (snd_cont.sub fst_cont).div_const _
  have cx : Continuous fun p : Sp ℝ => xc a b p.fst p.snd := fst_cont.sub (continuous_const.mul ct)
  exact h1.comp (cx.prodMk ct)

theorem kc_le (hW : Admissible 0 1 D W) (p : Sp ℝ) : ‖kc a b W p‖ ≤ D :=
  hW.b0 (xc a b p.fst p.snd, tc a b p.fst p.snd)

theorem kc_supp (h : a ≠ b) (hW : Admissible 0 1 D W) {p : Sp ℝ} (h0 : kc a b W p ≠ 0) :
    (0 < p.fst ∧ p.fst < 1) ∧ 0 < p.snd ∧ p.snd < 1 := by
  have h1 : xc a b p.fst p.snd + sl a * tc a b p.fst p.snd ∈ Set.Ioo (0 : ℝ) (0 + 1) := hW.supp _ _ h0 a
  have h2 : xc a b p.fst p.snd + sl b * tc a b p.fst p.snd ∈ Set.Ioo (0 : ℝ) (0 + 1) := hW.supp _ _ h0 b
  rw [slot_a, zero_add] at h1
  rw [slot_b h, zero_add] at h2
  exact ⟨h1, h2⟩

/-- The two coordinates of a point of the plane. -/
theorem sp_coord (p : Sp ℝ) : |p.fst| ≤ ‖p‖ ∧ |p.snd| ≤ ‖p‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 p
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
  constructor
  · refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h]
    linarith [sq_nonneg p.snd]
  · refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h]
    linarith [sq_nonneg p.fst]

theorem kc_lip (h : a ≠ b) (hW : Admissible 0 1 D W) (p p' : Sp ℝ) :
    ‖kc a b W p - kc a b W p'‖ ≤ 20 * D * ‖p - p'‖ := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hW.b0 0)
  obtain ⟨n1, n2⟩ := sp_coord (p - p')
  have e1 : (p - p').fst = p.fst - p'.fst := rfl
  have e2 : (p - p').snd = p.snd - p'.snd := rfl
  rw [e1] at n1
  rw [e2] at n2
  obtain ⟨n, hn⟩ : ∃ n, n = ‖p - p'‖ := ⟨_, rfl⟩
  rw [← hn] at n1 n2 ⊢
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact norm_nonneg _
  have b1 := abs_le.1 n1
  have b2 := abs_le.1 n2
  have ht : |tc a b p.fst p.snd - tc a b p'.fst p'.snd| ≤ 2 * n := by
    have e : tc a b p.fst p.snd - tc a b p'.fst p'.snd =
        ((p.snd - p'.snd) - (p.fst - p'.fst)) * (sl b - sl a)⁻¹ := by
      unfold tc
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    have h1 : |(p.snd - p'.snd) - (p.fst - p'.fst)| ≤ 2 * n := by
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    rw [e, abs_mul]
    calc |(p.snd - p'.snd) - (p.fst - p'.fst)| * |(sl b - sl a)⁻¹| ≤ 2 * n * 1 :=
          mul_le_mul h1 (sl_inv h) (abs_nonneg _) (by linarith)
      _ = 2 * n := mul_one _
  have hx : |xc a b p.fst p.snd - xc a b p'.fst p'.snd| ≤ 7 * n := by
    have e : xc a b p.fst p.snd - xc a b p'.fst p'.snd =
        (p.fst - p'.fst) - sl a * (tc a b p.fst p.snd - tc a b p'.fst p'.snd) := by
      unfold xc
      ring
    obtain ⟨s0, s3⟩ := sl_le a
    have h1 : |sl a * (tc a b p.fst p.snd - tc a b p'.fst p'.snd)| ≤ 3 * (2 * n) := by
      rw [abs_mul, abs_of_nonneg s0]
      exact mul_le_mul s3 ht (abs_nonneg _) (by norm_num)
    have b3 := abs_le.1 h1
    rw [e, abs_le]
    constructor <;> linarith [b1.1, b1.2, b3.1, b3.2]
  refine (adm_lip hW _ _ _ _).trans ?_
  have t1 := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 2 * D)
  have t2 := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 3 * D)
  linarith

end Kernel

/-! ### The form -/

/-- A normalized spectator, restricted to the unit interval. -/
theorem unit_of_opp {a r : ℝ} {u : ℝ → ℂ} (mu : Measurable u) (nu : eLpNorm (nrm a r u) 2 ν0 ≤ 1) :
    Unit2 (res01 (nrm a r u)) where
  meas := (nrm_meas mu a r).indicator measurableSet_Ico
  van z hz := Set.indicator_of_notMem hz _
  mem := (memLp_indicator_iff_restrict measurableSet_Ico.nullMeasurableSet).2 (LocalFit.mem_of_two nu)
  le := by
    have hm : MemLp (nrm a r u) 2 ν0 := LocalFit.mem_of_two nu
    have h1 : ∀ z, ‖res01 (nrm a r u) z‖ ^ 2 =
        (Set.Ico (0 : ℝ) 1).indicator (fun z => ‖nrm a r u z‖ ^ 2) z := by
      intro z
      unfold res01
      by_cases hz : z ∈ Set.Ico (0 : ℝ) 1
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, norm_zero, zero_pow two_ne_zero]
    have h2 : ∫ z, ‖res01 (nrm a r u) z‖ ^ 2 = ∫ z, ‖nrm a r u z‖ ^ 2 ∂ν0 :=
      (integral_congr_ae (ae_of_all _ h1)).trans (integral_indicator measurableSet_Ico)
    rw [h2, ← LocalFit.cls_norm_sq hm]
    exact pow_le_one₀ (norm_nonneg _) (LocalFit.cls_norm_le hm nu)

/-- Bounded measurable inputs are in the class `L2`. -/
theorem l2_of_bdd {a r B : ℝ} {P : ℝ → ℂ} (mP : Measurable P) (hP : ∀ y, ‖P y‖ ≤ B) : L2 a r P :=
  ⟨mP, MemLp.of_bound (nrm_meas mP a r).aestronglyMeasurable B (ae_of_all _ fun y => hP (a + r * y))⟩

/-- **The four-linear form in the spectator coordinates.**  The sources `P, Q` are bounded and occupy the slots
`σ 0, σ 1`; the spectators occupy the slots `σ 2, σ 3`. -/
theorem form_coord {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ} {u u' : ℝ → ℂ} (hO : Opp a r D₀ W u u')
    (σ : Equiv.Perm (Fin 4)) {P Q : ℝ → ℂ} (mP : Measurable P) (mQ : Measurable Q) {B B' : ℝ}
    (hP : ∀ y, ‖P y‖ ≤ B) (hQ : ∀ y, ‖Q y‖ ≤ B') :
    FF r W σ P Q u u' = ((|(sl (σ 3) - sl (σ 2))⁻¹| : ℝ) : ℂ) *
      ∫ z, res01 (nrm a r u) z * ∫ w, res01 (nrm a r u') w *
        (kc (σ 2) (σ 3) (nW a r W) (pt z w) *
          (nrm a r P (xi (σ 2) (σ 3) (σ 0) * z + ze (σ 2) (σ 3) (σ 0) * w) *
            nrm a r Q (xi (σ 2) (σ 3) (σ 1) * z + ze (σ 2) (σ 3) (σ 1) * w))) := by
  have hab : σ 2 ≠ σ 3 := slots_ne σ (by decide : (2 : Fin 4) ≠ 3)
  have hWn := nW_adm hO.hr hO.hw
  have hD0 : 0 ≤ D₀ := (norm_nonneg _).trans (hWn.b0 0)
  have hF := unit_of_opp hO.mu hO.nu
  have hG := unit_of_opp hO.mv hO.nv
  obtain ⟨F, hFd⟩ : ∃ F, F = res01 (nrm a r u) := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = res01 (nrm a r u') := ⟨_, rfl⟩
  rw [← hFd] at hF ⊢
  rw [← hGd] at hG ⊢
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → ℂ, Φ = fun p => kc (σ 2) (σ 3) (nW a r W) (pt p.1 p.2) *
      (nrm a r P (xi (σ 2) (σ 3) (σ 0) * p.1 + ze (σ 2) (σ 3) (σ 0) * p.2) *
        nrm a r Q (xi (σ 2) (σ 3) (σ 1) * p.1 + ze (σ 2) (σ 3) (σ 1) * p.2)) := ⟨_, rfl⟩
  have mp : Measurable fun p : ℝ × ℝ => (pt p.1 p.2 : Sp ℝ) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable
  have ml : ∀ s s' : ℝ, Measurable fun p : ℝ × ℝ => s * p.1 + s' * p.2 := fun s s' =>
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have mΦ : Measurable Φ := by
    rw [hΦ]
    exact ((kc_cont hWn).measurable.comp mp).mul
      (((nrm_meas mP a r).comp (ml _ _)).mul ((nrm_meas mQ a r).comp (ml _ _)))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hP 0)
  have bΦ : ∀ p, ‖Φ p‖ ≤ D₀ * (B * B') := by
    intro p
    rw [hΦ]
    show ‖kc (σ 2) (σ 3) (nW a r W) (pt p.1 p.2) * (nrm a r P _ * nrm a r Q _)‖ ≤ _
    rw [norm_mul, norm_mul]
    exact mul_le_mul (kc_le hWn _) (mul_le_mul (hP _) (hQ _) (norm_nonneg _) hB)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hD0
  -- the integrand in the new coordinates
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℝ → ℂ, Ψ = fun p => F p.1 * (G p.2 * Φ p) := ⟨_, rfl⟩
  have mΨ : Measurable Ψ := by
    rw [hΨ]
    exact (hF.meas.comp measurable_fst).mul ((hG.meas.comp measurable_snd).mul mΦ)
  have iΨ : Integrable Ψ ((volume : Measure ℝ).prod volume) := by
    refine ((hF.int.norm.mul_prod hG.int.norm).mul_const (D₀ * (B * B'))).mono' mΨ.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [hΨ]
    show ‖F p.1 * (G p.2 * Φ p)‖ ≤ ‖F p.1‖ * ‖G p.2‖ * (D₀ * (B * B'))
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bΦ p) (norm_nonneg _)) (norm_nonneg _)
  have h1 := pair_change mΨ iΨ (sl_ne hab)
  have h3 : Fm (σ 0) (σ 1) (σ 2) (σ 3) (nW a r W) (nrm a r P) (nrm a r Q) (nrm a r u) (nrm a r u') =
      Fm (σ 0) (σ 1) (σ 2) (σ 3) (nW a r W) (nrm a r P) (nrm a r Q) F G :=
    Fm_congr (ker_of hWn) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun y hy => by
        rw [hFd]
        exact (res01_of _ hy).symm)
      (fun y hy => by
        rw [hGd]
        exact (res01_of _ hy).symm)
  have h2 : FF r W σ P Q u u' = ∫ p : ℝ × ℝ, Ψ (p.1 + sl (σ 2) * p.2, p.1 + sl (σ 3) * p.2) := by
    rw [FF_eq hO.hr hO.hw σ (l2_of_bdd mP hP) (l2_of_bdd mQ hQ) hO.lu hO.lv, h3]
    unfold Fm
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    obtain ⟨x, t⟩ := p
    obtain ⟨c1, c2⟩ := c_inv hab x t
    have s0 := slot_c hab (σ 0) (x + sl (σ 2) * t) (x + sl (σ 3) * t)
    have s1 := slot_c hab (σ 1) (x + sl (σ 2) * t) (x + sl (σ 3) * t)
    rw [c1, c2] at s0 s1
    rw [hΨ, hΦ]
    show nW a r W x t * (nrm a r P (x + sl (σ 0) * t) * nrm a r Q (x + sl (σ 1) * t) *
        F (x + sl (σ 2) * t) * G (x + sl (σ 3) * t)) =
      F (x + sl (σ 2) * t) * (G (x + sl (σ 3) * t) *
        (nW a r W (xc (σ 2) (σ 3) (x + sl (σ 2) * t) (x + sl (σ 3) * t))
            (tc (σ 2) (σ 3) (x + sl (σ 2) * t) (x + sl (σ 3) * t)) *
          (nrm a r P (xi (σ 2) (σ 3) (σ 0) * (x + sl (σ 2) * t) +
              ze (σ 2) (σ 3) (σ 0) * (x + sl (σ 3) * t)) *
            nrm a r Q (xi (σ 2) (σ 3) (σ 1) * (x + sl (σ 2) * t) +
              ze (σ 2) (σ 3) (σ 1) * (x + sl (σ 3) * t)))))
    rw [c1, c2, ← s0, ← s1]
    ring
  rw [h2, h1]
  refine congrArg (fun X : ℂ => ((|(sl (σ 3) - sl (σ 2))⁻¹| : ℝ) : ℂ) * X) ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hΨe : ∀ w, Ψ (z, w) = F z * (G w * Φ (z, w)) := fun w => by rw [hΨ]
  refine (integral_congr_ae (ae_of_all _ hΨe)).trans ?_
  rw [integral_const_mul, hΦ]
  first
    | done
    | rfl

end

end TrilinearHilbert.Manuscript.Separate

/-!
# Lemma 6.1 (pp. 40–41), second assertion: columns of different tags in distinct slots

"Use the return calculation from the proof of Lemma 4.3 for the displayed difference data. … translate `z` by `h`
and translate the source lift indices by `ξ_i m_v, ξ_j m_w`. … The resulting modulation in `w` is `κ Ω(h, m)`."

* `cB`, `cV`, `pair_chart` — the product of the two sources as a chart in the two spectator coordinates;
* `om`, `ret_diff`, `ret_pair` — the frequency increments: `Ω(h,m)` for the difference data, and the increment of
  the two-variable chart, whose `w`-component is `κ Ω(h, m)` by `kappa_identity`;
* `gap6`, `xi_int`, `xi_le`, `kap_ge` — the interpolation coefficients;
* `period18` — a period clearing the chart and interpolation denominators;
* `Mq`, `Nq` — the number of returns, and the inverse of the return threshold;
* **`cross_return`** — if the form is at least `δ`, then `|Ω(h, m)| ≤ 1` for every return below the threshold;
* **`cross_slot`** — the second assertion of Lemma 6.1.
-/

namespace TrilinearHilbert.Manuscript.Separate

open MeasureTheory Finset Matrix Cramer Weyl Quasi Reduction
open TagPath hiding sl
open Chart (Atom Cx ep ep_norm ep_add termU Supp Gev tsum_term term_norm box_card exists_period bh_mul bh_zero
  bh_neg qf_blocks)
open VonNeumann (Admissible nrm)
open Detect (sl sl_ne sl_inv nW nW_adm res01 slots_ne)
open LocalFit (FF Opp)
open Bands (Sp pt)
open Identities (xi ze)
open MeanZero (trH)
open scoped Classical

noncomputable section

/-! ### The product of two atoms as a chart in two variables -/

section Pair

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The quadratic form of an atom composed with a linear functional. -/
def cB (a : Atom ι) (ℓ : X →ₗ[ℝ] ℝ) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ := a.lam • (LinearMap.mul ℝ ℝ).compl₁₂ ℓ ℓ

/-- The horizontal map of the product. -/
def cV (a : Atom ι) (b : Atom κ) (ℓ ℓ' : X →ₗ[ℝ] ℝ) : X →ₗ[ℝ] (ι ⊕ κ → ℝ) where
  toFun v := Sum.elim (ℓ v • a.θ) (ℓ' v • b.θ)
  map_add' x y := by
    funext i
    rcases i with i | i
    · show ℓ (x + y) * a.θ i = ℓ x * a.θ i + ℓ y * a.θ i
      rw [map_add, add_mul]
    · show ℓ' (x + y) * b.θ i = ℓ' x * b.θ i + ℓ' y * b.θ i
      rw [map_add, add_mul]
  map_smul' s x := by
    funext i
    rcases i with i | i
    · show ℓ (s • x) * a.θ i = s * (ℓ x * a.θ i)
      rw [map_smul, smul_eq_mul, mul_assoc]
    · show ℓ' (s • x) * b.θ i = s * (ℓ' x * b.θ i)
      rw [map_smul, smul_eq_mul, mul_assoc]

/-- **The product of two atoms of linear functionals is a chart.** -/
theorem pair_chart (a : Atom ι) (b : Atom κ) {R S : ℝ} (ha : Supp a.χ R) (hb : Supp b.χ S) (ℓ ℓ' : X →ₗ[ℝ] ℝ)
    (v : X) : a.eval (ℓ v) * b.eval (ℓ' v) = (a.mul b).c *
      mchart (cB a ℓ + cB b ℓ') (a.β • ℓ + b.β • ℓ') (cV a b ℓ ℓ') (a.mul b).C (a.mul b).χ v := by
  have h1 : a.hv (ℓ v) = ℓ v • a.θ := by
    funext i
    show a.θ i * ℓ v = ℓ v * a.θ i
    ring
  have h2 : b.hv (ℓ' v) = ℓ' v • b.θ := by
    funext i
    show b.θ i * ℓ' v = ℓ' v * b.θ i
    ring
  unfold Atom.eval mchart
  rw [h1, h2]
  show a.c * ep (a.lam * ℓ v ^ 2 + a.β * ℓ v) * (∑' n, termU a.χ a.C (ℓ v • a.θ) n) *
      (b.c * ep (b.lam * ℓ' v ^ 2 + b.β * ℓ' v) * ∑' n, termU b.χ b.C (ℓ' v • b.θ) n) =
    a.c * b.c * (ep (a.lam * (ℓ v * ℓ v) + b.lam * (ℓ' v * ℓ' v) + (a.β * ℓ v + b.β * ℓ' v)) *
      ∑' n, termU (a.mul b).χ (a.mul b).C (Sum.elim (ℓ v • a.θ) (ℓ' v • b.θ)) n)
  rw [← Bands.tsum_mul a b ha hb]
  have e : a.lam * (ℓ v * ℓ v) + b.lam * (ℓ' v * ℓ' v) + (a.β * ℓ v + b.β * ℓ' v) =
      (a.lam * ℓ v ^ 2 + a.β * ℓ v) + (b.lam * ℓ' v ^ 2 + b.β * ℓ' v) := by ring
  rw [e, ep_add (a.lam * ℓ v ^ 2 + a.β * ℓ v)]
  ring

/-- The supremum of a chart. -/
theorem mchart_le (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (b : X →ₗ[ℝ] ℝ) (V : X →ₗ[ℝ] (ι → ℝ)) (C : Matrix ι ι ℚ)
    {χ : (ι → ℝ) → ℂ} {H : ℕ} (hs : Supp χ H) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ w, ‖χ w‖ ≤ A) (z : X) :
    ‖mchart B b V C χ z‖ ≤ (2 * (H : ℝ) + 1) ^ Fintype.card ι * A := by
  show ‖ep (B z z + b z) * ∑' n, termU χ C (V z) n‖ ≤ (2 * (H : ℝ) + 1) ^ Fintype.card ι * A
  rw [norm_mul, ep_norm, one_mul, tsum_term hs]
  calc ‖∑ n ∈ Chart.box (V z) H, termU χ C (V z) n‖
      ≤ ∑ _n ∈ Chart.box (V z) H, A := (norm_sum_le _ _).trans (sum_le_sum fun n _ => by
          rw [term_norm]
          exact hA _)
    _ = ((Chart.box (V z) H).card : ℝ) * A := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast box_card (V z) H) hA0

end Pair

/-! ### Frequency increments -/

section Increment

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem bf_sum (C : Matrix ι ι ℚ) (D : Matrix κ κ ℚ) (x y : ι → ℝ) (x' y' : κ → ℝ) :
    bf (Matrix.fromBlocks C 0 0 D) (Sum.elim x x') (Sum.elim y y') = bf C x y + bf D x' y' := by
  rw [← qf_eq_bf, qf_blocks, qf_eq_bf, qf_eq_bf]
  first
    | done
    | rfl

theorem sk_sum (C : Matrix ι ι ℚ) (D : Matrix κ κ ℚ) (x y : ι → ℝ) (x' y' : κ → ℝ) :
    sk (Matrix.fromBlocks C 0 0 D) (Sum.elim x x') (Sum.elim y y') = sk C x y + sk D x' y' := by
  unfold sk
  rw [bf_sum, bf_sum]
  ring

theorem sk_diff (C : Matrix ι ι ℚ) (D : Matrix κ κ ℚ) (x y : ι → ℝ) (x' y' : κ → ℝ) :
    sk (Matrix.fromBlocks C 0 0 (-D)) (Sum.elim x x') (Sum.elim y y') = sk C x y - sk D x' y' := by
  unfold sk
  rw [bf_blocks, bf_blocks]
  ring

theorem sk_csmul (c : ℚ) (C : Matrix ι ι ℚ) (x y : ι → ℝ) : sk (c • C) x y = (c : ℝ) * sk C x y := by
  unfold sk
  rw [bf_csmul, bf_csmul]
  ring

/-- The frequency increment `2Λh + Vᵀ C V h - Vᵀ(C - Cᵀ)m` of one normalized tag. -/
def om (r : ℝ) (v : Tag ι) (h : ℝ) (m : ι → ℝ) : ℝ :=
  2 * (r ^ 2 * v.lam) * h + r ^ 2 * h * bf v.C v.θ v.θ - r * sk v.C v.θ m

/-- **The increment of the difference data.** -/
theorem ret_diff (r : ℝ) (v : Tag ι) (w : Tag κ) (z h : ℝ) (m : ι → ℝ) (m' : κ → ℝ) :
    ret (lineB (r ^ 2 * (v.lam - w.lam))) (Matrix.fromBlocks v.C 0 0 (-w.C))
      (lineV (Sum.elim (r • v.θ) (r • w.θ))) z h (Sum.elim m m') = z * (om r v h m - om r w h m') := by
  have e : ∀ t : ℝ, lineV (Sum.elim (r • v.θ) (r • w.θ)) t =
      Sum.elim ((t * r) • v.θ) ((t * r) • w.θ) := by
    intro t
    funext x
    rcases x with x | x
    · show t * (r * v.θ x) = t * r * v.θ x
      ring
    · show t * (r * w.θ x) = t * r * w.θ x
      ring
  have e0 : lineB (r ^ 2 * (v.lam - w.lam)) z h = r ^ 2 * (v.lam - w.lam) * (z * h) := rfl
  unfold ret
  rw [e0, e, e, bf_blocks, sk_diff]
  simp only [bf_smul_left, bf_smul_right, sk_smul_left]
  unfold om
  ring

/-- The linear functional `ξ z + ζ w` on the plane. -/
def ln (ξ ζ : ℝ) : Sp ℝ →ₗ[ℝ] ℝ where
  toFun p := ξ * p.fst + ζ * p.snd
  map_add' p q := by
    show ξ * (p.fst + q.fst) + ζ * (p.snd + q.snd) = ξ * p.fst + ζ * p.snd + (ξ * q.fst + ζ * q.snd)
    ring
  map_smul' s p := by
    show ξ * (s * p.fst) + ζ * (s * p.snd) = s * (ξ * p.fst + ζ * p.snd)
    ring

/-- **The increment of the two-variable chart** along the translation of `z` by `h`. -/
theorem ret_pair {i j : Fin 4} {v : Tag ι} {w : Tag κ} {A : Atom ι} {B : Atom κ} (tA : OfTag i v A)
    (tB : OfTag j w B) (r ξ ζ ξ' ζ' z y h : ℝ) (m : ι → ℝ) (m' : κ → ℝ) :
    ret (cB A (r • ln ξ ζ) + cB B (r • ln ξ' ζ')) (A.mul B).C (cV A B (r • ln ξ ζ) (r • ln ξ' ζ'))
        (pt z y) (pt h 0) (Sum.elim (ξ • m) (ξ' • m')) =
      ((cq i : ℚ) : ℝ) * ξ * (ξ * z + ζ * y) * om r v h m +
        ((cq j : ℚ) : ℝ) * ξ' * (ξ' * z + ζ' * y) * om r w h m' := by
  have e1 : (cB A (r • ln ξ ζ) + cB B (r • ln ξ' ζ')) (pt z y) (pt h 0) =
      A.lam * (r * (ξ * z + ζ * y) * (r * (ξ * h + ζ * 0))) +
        B.lam * (r * (ξ' * z + ζ' * y) * (r * (ξ' * h + ζ' * 0))) := rfl
  have e2 : ∀ z y : ℝ, cV A B (r • ln ξ ζ) (r • ln ξ' ζ') (pt z y) =
      Sum.elim ((r * (ξ * z + ζ * y)) • A.θ) ((r * (ξ' * z + ζ' * y)) • B.θ) := fun _ _ => rfl
  have e3 : (A.mul B).C = Matrix.fromBlocks (cq i • v.C) 0 0 (cq j • w.C) := by
    show Matrix.fromBlocks A.C 0 0 B.C = _
    rw [tA.C, tB.C]
  unfold ret
  rw [e1, e2, e2, e3, bf_sum, sk_sum, tA.θ, tB.θ, tA.lam, tB.lam]
  simp only [bf_csmul, sk_csmul, bf_smul_left, bf_smul_right, sk_smul_left, sk_smul_right]
  unfold om
  ring

end Increment

/-! ### Points of the plane and interpolation coefficients -/

section Plane

theorem pt_add (z w z' w' : ℝ) : (pt z w : Sp ℝ) + pt z' w' = pt (z + z') (w + w') := by
  unfold pt
  rw [← WithLp.toLp_add]
  first
    | done
    | rfl

theorem pt_smul (s z w : ℝ) : s • (pt z w : Sp ℝ) = pt (s * z) (s * w) := by
  unfold pt
  rw [← WithLp.toLp_smul]
  first
    | done
    | rfl

theorem pt_small {h a : ℝ} (hh : |h| ≤ a) : ‖(pt h 0 : Sp ℝ)‖ ≤ a := by
  have h1 := Bands.pt_norm_sq h (0 : ℝ)
  rw [norm_zero, zero_pow two_ne_zero, add_zero] at h1
  have ha : 0 ≤ a := (abs_nonneg h).trans hh
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ ha)
  rw [h1, ← sq_abs h]
  exact pow_le_pow_left₀ (abs_nonneg h) hh 2

theorem gap6 {a b : Fin 4} (h : a ≠ b) : ∃ k : ℤ, (sl b - sl a) * k = 6 := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : (a : ℕ) ≠ (b : ℕ) := fun e => h (Fin.ext e)
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) := ⟨_, rfl⟩
  have h6 : q = -3 ∨ q = -2 ∨ q = -1 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  have hk : ∃ k : ℤ, q * k = 6 := by
    rcases h6 with h | h | h | h | h | h
    · exact ⟨-2, by rw [h]; norm_num⟩
    · exact ⟨-3, by rw [h]; norm_num⟩
    · exact ⟨-6, by rw [h]; norm_num⟩
    · exact ⟨6, by rw [h]; norm_num⟩
    · exact ⟨3, by rw [h]; norm_num⟩
    · exact ⟨2, by rw [h]; norm_num⟩
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, ?_⟩
  have h7 : sl b - sl a = (q : ℝ) := by
    rw [hq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rfl
  rw [h7]
  exact_mod_cast hk

/-- `18 ξ_l` is an integer. -/
theorem xi_int {a b : Fin 4} (h : a ≠ b) (l : Fin 4) : ∃ z : ℤ, 18 * xi a b l = z := by
  obtain ⟨k, hk⟩ := gap6 h
  have h0 := sl_sub h
  have h1 : xi a b l * (sl b - sl a) = sl b - sl l := div_mul_cancel₀ _ h0
  refine ⟨3 * (((b : ℕ) : ℤ) - ((l : ℕ) : ℤ)) * k, ?_⟩
  have h2 : ((3 * (((b : ℕ) : ℤ) - ((l : ℕ) : ℤ)) * k : ℤ) : ℝ) = 3 * (sl b - sl l) * k := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_ofNat]
    rfl
  rw [h2, ← h1]
  linear_combination (-3 * xi a b l) * hk

theorem gap_ge {a b : Fin 4} (h : a ≠ b) : 1 ≤ |sl b - sl a| := MeanZero.gap_abs h

theorem gap_le (a b : Fin 4) : |sl b - sl a| ≤ 3 := by
  obtain ⟨h1, h2⟩ := sl_le a
  obtain ⟨h3, h4⟩ := sl_le b
  rw [abs_le]
  constructor <;> linarith

theorem xi_le {a b : Fin 4} (h : a ≠ b) (l : Fin 4) : |xi a b l| ≤ 3 := by
  show |(sl b - sl l) / (sl b - sl a)| ≤ 3
  have h1 := gap_ge h
  have h2 : 0 < |sl b - sl a| := by linarith
  rw [abs_div, div_le_iff₀ h2]
  linarith [gap_le l b]

/-- `|κ| ≥ 1/9`. -/
theorem kap_ge {i a b : Fin 4} (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    1 / 9 ≤ |((cq i : ℚ) : ℝ) * xi a b i * ze a b i| := by
  have hg := gap_ge hab
  have hg0 : 0 < |sl b - sl a| := by linarith
  have h3 := gap_le a b
  have h1 : 1 / 3 ≤ |xi a b i| := by
    show 1 / 3 ≤ |(sl b - sl i) / (sl b - sl a)|
    rw [abs_div, le_div_iff₀ hg0]
    linarith [gap_ge hib]
  have h2 : 1 / 3 ≤ |ze a b i| := by
    show 1 / 3 ≤ |(sl i - sl a) / (sl b - sl a)|
    rw [abs_div, le_div_iff₀ hg0]
    linarith [gap_ge hia.symm]
  rw [abs_mul, abs_mul]
  calc (1 : ℝ) / 9 = 1 * (1 / 3) * (1 / 3) := by norm_num
    _ ≤ |((cq i : ℚ) : ℝ)| * |xi a b i| * |ze a b i| :=
        mul_le_mul (mul_le_mul (cq_abs i) h1 (by norm_num) (abs_nonneg _)) h2 (by norm_num)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- **A period clearing the chart and interpolation denominators.** -/
theorem period18 {I : Type} [Fintype I] {C : Matrix I I ℚ} {H : ℕ} (hH : 1 ≤ H) (hC : ∀ i j, BH H (C i j)) :
    ∃ P P₂ : ℕ, 0 < P ∧ (∀ _ : I, P = 18 * P₂) ∧ P ≤ (18 * H) ^ (Fintype.card I * Fintype.card I) ∧
      ∀ i j, ∃ z : ℤ, (P₂ : ℚ) * C i j = z := by
  obtain ⟨P₂, h0, hle, hz⟩ := exists_period hC
  rw [Fintype.card_prod] at hle
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨1, P₂, one_pos, fun i => hI.elim i, Nat.one_le_pow _ _ (by omega), hz⟩
  · haveI := hI
    refine ⟨18 * P₂, P₂, by omega, fun _ => rfl, ?_, hz⟩
    have hc : 1 ≤ Fintype.card I * Fintype.card I := Nat.mul_pos Fintype.card_pos Fintype.card_pos
    have h18 : 18 ≤ 18 ^ (Fintype.card I * Fintype.card I) := by
      calc (18 : ℕ) = 18 ^ 1 := (pow_one 18).symm
        _ ≤ 18 ^ (Fintype.card I * Fintype.card I) := Nat.pow_le_pow_right (by norm_num) hc
    calc 18 * P₂ ≤ 18 ^ (Fintype.card I * Fintype.card I) * H ^ (Fintype.card I * Fintype.card I) :=
          Nat.mul_le_mul h18 hle
      _ = (18 * H) ^ (Fintype.card I * Fintype.card I) := (mul_pow _ _ _).symm

/-- `c_i` divides `3`. -/
theorem cq_inv (i : Fin 4) : ∃ k : ℤ, |k| ≤ 3 ∧ cq i * k = 3 := by
  fin_cases i
  · refine ⟨-3, by norm_num, ?_⟩
    show (-1 : ℚ) * ((-3 : ℤ) : ℚ) = 3
    norm_num
  · refine ⟨1, by norm_num, ?_⟩
    show (3 : ℚ) * ((1 : ℤ) : ℚ) = 3
    norm_num
  · refine ⟨-1, by norm_num, ?_⟩
    show (-3 : ℚ) * ((-1 : ℤ) : ℚ) = 3
    norm_num
  · refine ⟨3, by norm_num, ?_⟩
    show (1 : ℚ) * ((3 : ℤ) : ℚ) = 3
    norm_num

/-- The height and the period of the normalized curvature, from those of the column. -/
theorem tag_height {ι : Type} [Fintype ι] {i : Fin 4} {v : Tag ι} {A : Atom ι} (tA : OfTag i v A) {H P₂ : ℕ}
    {x y : ι} (hH : BH H (A.C x y)) (hP : ∃ z : ℤ, (P₂ : ℚ) * A.C x y = z) :
    BH (3 * H) (v.C x y) ∧ ∃ z : ℤ, ((18 * P₂ : ℕ) : ℚ) * v.C x y = z := by
  obtain ⟨k, hk3, hk⟩ := cq_inv i
  obtain ⟨z, hz⟩ := hP
  have e1 : A.C x y = cq i * v.C x y := by
    rw [tA.C]
    first
      | done
      | rfl
  have e2 : v.C x y = (k : ℚ) / ((3 : ℕ) : ℚ) * A.C x y := by
    have h3 : ((3 : ℕ) : ℚ) = 3 := by norm_num
    rw [e1, h3]
    linear_combination (-(1 / 3 : ℚ) * v.C x y) * hk
  constructor
  · rw [e2]
    exact bh_mul ⟨k, 3, by norm_num, le_rfl, by exact_mod_cast hk3, rfl⟩ hH
  · refine ⟨6 * k * z, ?_⟩
    rw [Int.cast_mul, Int.cast_mul, ← hz, e2]
    push_cast
    ring

end Plane

/-! ### Budgets -/

section Budget

/-- The number of returns. -/
def Mq (g : ℕ) (p : Par) : ℕ := ⌊40 * pS g p ^ 2 * (1 / p.δ) ^ 2⌋₊ + 1

theorem isQ_Mq (g : ℕ) : IsQ fun p => (Mq g p : ℝ) := by
  have h1 : IsQ fun p => 40 * pS g p ^ 2 * (1 / p.δ) ^ 2 :=
    ((isQ_const (by norm_num : (0 : ℝ) ≤ 40)).mul ((isQ_pS g).pow (lin_const 2))).mul (isQ_δ.pow (lin_const 2))
  refine IsQ.of_le (fun p => Nat.cast_nonneg _) (fun p => ?_) (h1.add (isQ_const zero_le_one))
  show ((⌊40 * pS g p ^ 2 * (1 / p.δ) ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ 40 * pS g p ^ 2 * (1 / p.δ) ^ 2 + 1
  have h2 : (⌊40 * pS g p ^ 2 * (1 / p.δ) ^ 2⌋₊ : ℝ) ≤ 40 * pS g p ^ 2 * (1 / p.δ) ^ 2 :=
    Nat.floor_le (h1.nonneg p)
  rw [Nat.cast_add, Nat.cast_one]
  linarith

theorem Mq_gt (g : ℕ) (p : Par) : 10 * pS g p ^ 2 < Mq g p * (p.δ / 2) ^ 2 := by
  have hδ := p.hδ
  have h1 : 40 * pS g p ^ 2 * (1 / p.δ) ^ 2 < Mq g p := by
    unfold Mq
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < (p.δ / 2) ^ 2)
  have e : 40 * pS g p ^ 2 * (1 / p.δ) ^ 2 * (p.δ / 2) ^ 2 = 10 * pS g p ^ 2 := by
    have h5 : 1 / p.δ * p.δ = 1 := one_div_mul_cancel hδ.ne'
    calc 40 * pS g p ^ 2 * (1 / p.δ) ^ 2 * (p.δ / 2) ^ 2 = 10 * pS g p ^ 2 * (1 / p.δ * p.δ) ^ 2 := by ring
      _ = 10 * pS g p ^ 2 := by rw [h5, one_pow, mul_one]
  rwa [e] at h2

/-- The inverse of the return threshold. -/
def Nq (g : ℕ) (p : Par) : ℝ :=
  4 * (1 + (p.D : ℝ) ^ 2 * p.H) + 6 * ((Mq g p : ℝ) * pE g p) * (1 / p.δ)

theorem isQ_Nq (g : ℕ) : IsQ (Nq g) :=
  isQ_congr (((isQ_const (by norm_num : (0 : ℝ) ≤ 4)).mul ((isQ_const zero_le_one).add
    ((isQ_D.pow (lin_const 2)).mul isQ_H))).add (((isQ_const (by norm_num : (0 : ℝ) ≤ 6)).mul
      ((isQ_Mq g).mul (isQ_pE g))).mul isQ_δ)) fun _ => rfl

theorem Nq_ge (g : ℕ) (p : Par) : 4 * (1 + (p.D : ℝ) ^ 2 * p.H) ≤ Nq g p := by
  have h1 := (isQ_Mq g).nonneg p
  have h2 := (isQ_pE g).nonneg p
  have h3 := (isQ_δ).nonneg p
  have h4 : 0 ≤ 6 * ((Mq g p : ℝ) * pE g p) * (1 / p.δ) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) h3
  unfold Nq
  linarith

end Budget

/-! ### Every short return of the difference data has a bounded increment -/

section Main

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **The return bound** (p. 40): if the four-linear form is at least `δ`, the increments `Ω(h, m)` of all returns of
size at most `1 / Nq` are at most one. -/
theorem cross_return {g : ℕ} (p : Par) (σ : Equiv.Perm (Fin 4)) {v : Tag ι} {w : Tag κ} {A : Atom ι}
    {B : Atom κ} (tA : OfTag (σ 0) v A) (tB : OfTag (σ 1) w B) (xM : Cx g p.H (A.mul B)) {R S : ℝ}
    (sA : Supp A.χ R) (sB : Supp B.χ S) {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ} {u u' : ℝ → ℂ}
    (hO : Opp a r D₀ W u u') (hD : 20 * D₀ ≤ p.H) (hcard : Fintype.card (ι ⊕ κ) = p.D) {P₂ : ℕ}
    (hPP : ∀ _ : ι ⊕ κ, p.P = 18 * P₂) (hP₂ : ∀ i j, ∃ z : ℤ, (P₂ : ℚ) * (A.mul B).C i j = z) {P Q : ℝ → ℂ}
    (cP : Continuous P) (cQ : Continuous Q) {b b' : ℝ} (hP : ∀ y, ‖P y‖ ≤ b) (hQ : ∀ y, ‖Q y‖ ≤ b')
    (eP : ∀ y, P (a + y) = A.eval y) (eQ : ∀ y, Q (a + y) = B.eval y)
    (hbig : p.δ ≤ ‖FF r W σ P Q u u'‖) :
    ReturnBound (lineB (r ^ 2 * (v.lam - w.lam))) (Matrix.fromBlocks v.C 0 0 (-w.C))
      (lineV (Sum.elim (r • v.θ) (r • w.θ))) p.P (1 / Nq g p) := by
  have hab : σ 2 ≠ σ 3 := slots_ne σ (by decide : (2 : Fin 4) ≠ 3)
  have h02 : σ 0 ≠ σ 2 := slots_ne σ (by decide : (0 : Fin 4) ≠ 2)
  have h03 : σ 0 ≠ σ 3 := slots_ne σ (by decide : (0 : Fin 4) ≠ 3)
  have h12 : σ 1 ≠ σ 2 := slots_ne σ (by decide : (1 : Fin 4) ≠ 2)
  have h13 : σ 1 ≠ σ 3 := slots_ne σ (by decide : (1 : Fin 4) ≠ 3)
  have h01 : σ 0 ≠ σ 1 := slots_ne σ (by decide : (0 : Fin 4) ≠ 1)
  have hWn := nW_adm hO.hr hO.hw
  have hD0 : 0 ≤ D₀ := (norm_nonneg _).trans (hWn.b0 0)
  have hH0 : (0 : ℝ) ≤ p.H := Nat.cast_nonneg _
  have hform := form_coord hO σ cP.measurable cQ.measurable hP hQ
  have hF := unit_of_opp hO.mu hO.nu
  have hG := unit_of_opp hO.mv hO.nv
  have hξ3 := xi_le hab (σ 0)
  have hξ3' := xi_le hab (σ 1)
  obtain ⟨zi, hzi⟩ := xi_int hab (σ 0)
  obtain ⟨zj, hzj⟩ := xi_int hab (σ 1)
  have hkap := kap_ge h02 h03 hab
  have hid : ((cq (σ 0) : ℚ) : ℝ) * xi (σ 2) (σ 3) (σ 0) * ze (σ 2) (σ 3) (σ 0) +
      ((cq (σ 1) : ℚ) : ℝ) * xi (σ 2) (σ 3) (σ 1) * ze (σ 2) (σ 3) (σ 1) = 0 := by
    rw [cq_cast, cq_cast]
    exact Identities.kappa_identity (σ 0) (σ 1) (σ 2) (σ 3) h01 h02 h03 h12 h13 hab
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = xi (σ 2) (σ 3) (σ 0) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ze (σ 2) (σ 3) (σ 0) := ⟨_, rfl⟩
  obtain ⟨ξ', hξ'⟩ : ∃ ξ, ξ = xi (σ 2) (σ 3) (σ 1) := ⟨_, rfl⟩
  obtain ⟨ζ', hζ'⟩ : ∃ ζ, ζ = ze (σ 2) (σ 3) (σ 1) := ⟨_, rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ q0 : ℝ, q0 = ((cq (σ 0) : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q1 : ℝ, q1 = ((cq (σ 1) : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← hξ, ← hζ, ← hξ', ← hζ'] at hform
  rw [← hξ] at hξ3 hzi
  rw [← hξ'] at hξ3' hzj
  rw [← hq0, ← hξ, ← hζ] at hkap
  rw [← hq0, ← hq1, ← hξ, ← hζ, ← hξ', ← hζ'] at hid
  -- the kernel
  obtain ⟨K, hK⟩ : ∃ K : Sp ℝ → ℂ, K = kc (σ 2) (σ 3) (nW a r W) := ⟨_, rfl⟩
  rw [← hK] at hform
  have cK : Continuous K := by
    rw [hK]
    exact kc_cont hWn
  have bK : ∀ q, ‖K q‖ ≤ p.H := fun q => by
    rw [hK]
    exact (kc_le hWn q).trans (by linarith)
  have lK : ∀ q q', ‖K q - K q'‖ ≤ p.H * ‖q - q'‖ := fun q q' => by
    rw [hK]
    exact (kc_lip hab hWn q q').trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  -- the amplitude
  have hA0 : 0 ≤ pA g p := (isQ_pA g).nonneg p
  have hH1 : (1 : ℝ) ≤ p.H := by
    have := p.hH
    exact_mod_cast (by omega : 1 ≤ p.H)
  have hA : ∀ y, ‖(A.mul B).χ y‖ ≤ pA g p := by
    intro y
    refine (xM.gev.bound y).trans ?_
    show (p.H : ℝ) ^ g ≤ ((p.H : ℝ) * 2) ^ (g * 2)
    calc (p.H : ℝ) ^ g ≤ ((p.H : ℝ) * 2) ^ g := pow_le_pow_left₀ (by linarith) (by linarith) g
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hAL : ∀ y y', ‖(A.mul B).χ y - (A.mul B).χ y'‖ ≤ pA g p * ‖y - y'‖ := gev_lipschitz xM.gev
  -- the chart in the two spectator coordinates
  obtain ⟨Φ₂, hΦ₂⟩ : ∃ Φ₂ : Sp ℝ → ℂ, Φ₂ = fun q => K q * mchart (cB A (r • ln ξ ζ) + cB B (r • ln ξ' ζ'))
      (A.β • (r • ln ξ ζ) + B.β • (r • ln ξ' ζ')) (cV A B (r • ln ξ ζ) (r • ln ξ' ζ')) (A.mul B).C
        (A.mul B).χ q := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → ℂ, Φ = fun q => K (pt q.1 q.2) *
      (nrm a r P (ξ * q.1 + ζ * q.2) * nrm a r Q (ξ' * q.1 + ζ' * q.2)) := ⟨_, rfl⟩
  have hΦe : ∀ z y, Φ (z, y) = (A.mul B).c * Φ₂ (pt z y) := by
    intro z y
    have h1 := pair_chart A B sA sB (r • ln ξ ζ) (r • ln ξ' ζ') (pt z y)
    have h2 : nrm a r P (ξ * z + ζ * y) = A.eval ((r • ln ξ ζ) (pt z y)) := eP (r * (ξ * z + ζ * y))
    have h3 : nrm a r Q (ξ' * z + ζ' * y) = B.eval ((r • ln ξ' ζ') (pt z y)) := eQ (r * (ξ' * z + ζ' * y))
    rw [hΦ, hΦ₂]
    show K (pt z y) * (nrm a r P (ξ * z + ζ * y) * nrm a r Q (ξ' * z + ζ' * y)) =
      (A.mul B).c * (K (pt z y) * mchart _ _ _ _ _ (pt z y))
    rw [h2, h3, h1]
    ring
  have cΦ : Continuous Φ := by
    have c1 : Continuous fun q : ℝ × ℝ => (pt q.1 q.2 : Sp ℝ) := WithLp.prod_continuous_toLp 2 ℝ ℝ
    have c2 : ∀ s s' : ℝ, Continuous fun q : ℝ × ℝ => a + r * (s * q.1 + s' * q.2) := fun s s' =>
      continuous_const.add (continuous_const.mul ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)))
    rw [hΦ]
    exact (cK.comp c1).mul ((cP.comp (c2 ξ ζ)).mul (cQ.comp (c2 ξ' ζ')))
  have bΦ : ∀ q, ‖Φ q‖ ≤ pS g p := by
    intro q
    have h1 := hΦe q.1 q.2
    have h2 : ‖Φ₂ (pt q.1 q.2)‖ ≤ pS g p := by
      rw [hΦ₂]
      show ‖K _ * mchart _ _ _ _ _ _‖ ≤ (p.H : ℝ) * ((2 * (p.H : ℝ) + 1) ^ p.D * pA g p)
      rw [norm_mul, ← hcard]
      exact mul_le_mul (bK _) (mchart_le _ _ _ _ xM.supp hA0 hA _) (norm_nonneg _) hH0
    calc ‖Φ q‖ = ‖(A.mul B).c * Φ₂ (pt q.1 q.2)‖ := congrArg norm h1
      _ = ‖Φ₂ (pt q.1 q.2)‖ := by rw [norm_mul, xM.unit, one_mul]
      _ ≤ pS g p := h2
  have zΦ : ∀ z y, z ∉ Set.Icc (0 : ℝ) 1 → Φ (z, y) = 0 := by
    intro z y hz
    by_contra h
    rw [hΦ] at h
    have h1 : kc (σ 2) (σ 3) (nW a r W) (pt z y) ≠ 0 := by
      rw [← hK]
      exact left_ne_zero_of_mul h
    have h2 := kc_supp hab hWn h1
    exact hz ⟨h2.1.1.le, h2.1.2.le⟩
  -- the correlation
  have hlow : p.δ ≤ ‖∫ z, res01 (nrm a r u) z * ∫ y, res01 (nrm a r u') y * Φ (z, y)‖ := by
    have h1 : FF r W σ P Q u u' = ((|(sl (σ 3) - sl (σ 2))⁻¹| : ℝ) : ℂ) *
        ∫ z, res01 (nrm a r u) z * ∫ y, res01 (nrm a r u') y * Φ (z, y) := by
      rw [hform, hΦ]
      first
        | done
        | rfl
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)] at hbig
    refine hbig.trans ?_
    calc |(sl (σ 3) - sl (σ 2))⁻¹| * ‖∫ z, res01 (nrm a r u) z * ∫ y, res01 (nrm a r u') y * Φ (z, y)‖
        ≤ 1 * ‖∫ z, res01 (nrm a r u) z * ∫ y, res01 (nrm a r u') y * Φ (z, y)‖ :=
          mul_le_mul_of_nonneg_right (sl_inv hab) (norm_nonneg _)
      _ = _ := one_mul _
  -- the threshold
  have hE0 : 0 ≤ pE g p := (isQ_pE g).nonneg p
  have hM0 : (0 : ℝ) ≤ Mq g p := Nat.cast_nonneg _
  have hδ := p.hδ
  have hN := Nq_ge g p
  have hN4 : 4 ≤ Nq g p := by
    have h1 : 0 ≤ (p.D : ℝ) ^ 2 * p.H := by positivity
    linarith
  have hNp : 0 < Nq g p := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / Nq g p := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have htN : t * Nq g p = 1 := by
    rw [ht]
    exact one_div_mul_cancel hNp.ne'
  have ht3 : 3 * t ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hN4 ht0.le
    linarith
  have hη2 : 2 * ((Mq g p : ℝ) * (pE g p * (3 * t))) ≤ p.δ := by
    have h1 : 6 * ((Mq g p : ℝ) * pE g p) * (1 / p.δ) ≤ Nq g p := by
      have h2 : 0 ≤ 4 * (1 + (p.D : ℝ) ^ 2 * p.H) := by positivity
      unfold Nq
      linarith
    rw [mul_one_div, div_le_iff₀ hδ] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 ht0.le
    have e : t * (Nq g p * p.δ) = p.δ := by rw [← mul_assoc, htN, one_mul]
    rw [e] at h3
    linarith
  rw [← ht]
  -- a short return with a large increment
  intro h n d hV hh hd z₀
  obtain ⟨m, hm⟩ : ∃ m : ι → ℝ, m = fun x => (p.P : ℝ) * (n (Sum.inl x) : ℝ) := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : κ → ℝ, m' = fun x => (p.P : ℝ) * (n (Sum.inr x) : ℝ) := ⟨_, rfl⟩
  have hmm : (p.P : ℝ) • rl n = Sum.elim m m' := by
    rw [hm, hm']
    funext x
    rcases x with x | x <;> rfl
  rw [hmm, ret_diff]
  by_contra hcon
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = om r v h m - om r w h m' := ⟨_, rfl⟩
  rw [← hΩ] at hcon
  have hΩ1 : 1 < |Ω| := by
    by_contra h1
    apply hcon
    rw [abs_mul, Real.norm_eq_abs]
    calc |z₀| * |Ω| ≤ |z₀| * 1 := mul_le_mul_of_nonneg_left (not_lt.1 h1) (abs_nonneg _)
      _ = |z₀| := mul_one _
  obtain ⟨β, hβ⟩ : ∃ β, β = q0 * ξ * ζ * Ω := ⟨_, rfl⟩
  have hβ9 : 1 / 9 < |β| := by
    rw [hβ, abs_mul]
    have h1 : 0 < |q0 * ξ * ζ| := by linarith
    have h2 := mul_lt_mul_of_pos_left hΩ1 h1
    linarith
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hβ9
    linarith
  -- the corresponding return of the two-variable chart
  obtain ⟨k, hk⟩ : ∃ k : ι ⊕ κ → ℤ, k = Sum.elim (fun x => zi * n (Sum.inl x)) fun x => zj * n (Sum.inr x) :=
    ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂ : ι ⊕ κ → ℝ, d₂ = Sum.elim (fun x => ξ * d (Sum.inl x)) fun x => ξ' * d (Sum.inr x) :=
    ⟨_, rfl⟩
  have hm2 : (P₂ : ℝ) • rl k = Sum.elim (ξ • m) (ξ' • m') := by
    rw [hk, hm, hm']
    funext x
    rcases x with x | x
    · show (P₂ : ℝ) * ((zi * n (Sum.inl x) : ℤ) : ℝ) = ξ * ((p.P : ℝ) * (n (Sum.inl x) : ℝ))
      rw [hPP (Sum.inl x), Int.cast_mul, ← hzi, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · show (P₂ : ℝ) * ((zj * n (Sum.inr x) : ℤ) : ℝ) = ξ' * ((p.P : ℝ) * (n (Sum.inr x) : ℝ))
      rw [hPP (Sum.inr x), Int.cast_mul, ← hzj, Nat.cast_mul, Nat.cast_ofNat]
      ring
  have hV2 : cV A B (r • ln ξ ζ) (r • ln ξ' ζ') (pt h 0) = (P₂ : ℝ) • rl k + d₂ := by
    rw [hm2, hd₂, hm, hm']
    funext x
    rcases x with x | x
    · have h1 : h * (r * v.θ x) = (p.P : ℝ) * (n (Sum.inl x) : ℝ) + d (Sum.inl x) := congrFun hV (Sum.inl x)
      show r * (ξ * h + ζ * 0) * A.θ x = ξ * ((p.P : ℝ) * (n (Sum.inl x) : ℝ)) + ξ * d (Sum.inl x)
      rw [tA.θ]
      linear_combination ξ * h1
    · have h1 : h * (r * w.θ x) = (p.P : ℝ) * (n (Sum.inr x) : ℝ) + d (Sum.inr x) := congrFun hV (Sum.inr x)
      show r * (ξ' * h + ζ' * 0) * B.θ x = ξ' * ((p.P : ℝ) * (n (Sum.inr x) : ℝ)) + ξ' * d (Sum.inr x)
      rw [tB.θ]
      linear_combination ξ' * h1
  have hd2 : ∀ x, |d₂ x| ≤ 3 * t := by
    intro x
    rw [hd₂]
    rcases x with x | x
    · show |ξ * d (Sum.inl x)| ≤ 3 * t
      rw [abs_mul]
      exact mul_le_mul hξ3 (hd _) (abs_nonneg _) (by norm_num)
    · show |ξ' * d (Sum.inr x)| ≤ 3 * t
      rw [abs_mul]
      exact mul_le_mul hξ3' (hd _) (abs_nonneg _) (by norm_num)
  have hh2 : ‖(pt h 0 : Sp ℝ)‖ ≤ 3 * t := pt_small (by
    rw [Real.norm_eq_abs] at hh
    linarith)
  obtain ⟨κ₀, hκ₀, herr⟩ := chart_translation
    (B := cB A (r • ln ξ ζ) + cB B (r • ln ξ' ζ')) (fun x y => by
      show A.lam * ((r • ln ξ ζ) x * (r • ln ξ ζ) y) + B.lam * ((r • ln ξ' ζ') x * (r • ln ξ' ζ') y) =
        A.lam * ((r • ln ξ ζ) y * (r • ln ξ ζ) x) + B.lam * ((r • ln ξ' ζ') y * (r • ln ξ' ζ') x)
      ring)
    (A.β • (r • ln ξ ζ) + B.β • (r • ln ξ' ζ')) (cV A B (r • ln ξ ζ) (r • ln ξ' ζ')) xM.height hP₂ xM.supp hA
    hAL bK lK (by linarith : 0 ≤ 3 * t) ht3 hV2 hh2 hd2
  rw [hcard] at herr
  obtain ⟨L, hL⟩ : ∃ L : Sp ℝ →ₗ[ℝ] ℝ, L = retL (cB A (r • ln ξ ζ) + cB B (r • ln ξ' ζ')) (A.mul B).C
      (cV A B (r • ln ξ ζ) (r • ln ξ' ζ')) (pt h 0) ((P₂ : ℝ) • rl k) := ⟨_, rfl⟩
  have hstep : ∀ q, ‖Φ₂ (q + pt h 0) - κ₀ * ep (L q) * Φ₂ q‖ ≤ pE g p * (3 * t) := fun q => by
    rw [hΦ₂, hL]
    exact herr q
  -- the phase increment is linear in the two coordinates
  obtain ⟨α, hα⟩ : ∃ α, α = q0 * ξ * ξ * om r v h m + q1 * ξ' * ξ' * om r w h m' := ⟨_, rfl⟩
  have hLe : ∀ z y, L (pt z y) = α * z + β * y := by
    intro z y
    have h1 : L (pt z y) = ret (cB A (r • ln ξ ζ) + cB B (r • ln ξ' ζ')) (A.mul B).C
        (cV A B (r • ln ξ ζ) (r • ln ξ' ζ')) (pt z y) (pt h 0) ((P₂ : ℝ) • rl k) := by
      rw [hL]
      first
        | done
        | rfl
    rw [h1, hm2, ret_pair tA tB, ← hq0, ← hq1, hα, hβ, hΩ]
    linear_combination (y * om r w h m') * hid
  have hit := iterate_return hκ₀ hstep
  have hret : ∀ ℓ : ℕ, ℓ < Mq g p → ∃ κ' : ℂ, ‖κ'‖ = 1 ∧ ∀ z y,
      ‖Φ (z + ℓ * h, y) - κ' * ep (ℓ * α * z + ℓ * β * y) * Φ (z, y)‖ ≤
        (Mq g p : ℝ) * (pE g p * (3 * t)) := by
    intro ℓ hℓ
    obtain ⟨κ', h1, h2⟩ := hit ℓ
    refine ⟨κ', h1, fun z y => ?_⟩
    have h3 := h2 (pt z y)
    have e1 : (pt z y : Sp ℝ) + (ℓ : ℝ) • pt h 0 = pt (z + ℓ * h) y := by
      rw [pt_smul, pt_add, mul_zero, add_zero]
    have e2 : (ℓ : ℝ) * L (pt z y) = ℓ * α * z + ℓ * β * y := by
      rw [hLe]
      ring
    rw [e1, e2] at h3
    have e3 : Φ (z + ℓ * h, y) - κ' * ep (ℓ * α * z + ℓ * β * y) * Φ (z, y) = (A.mul B).c *
        (Φ₂ (pt (z + ℓ * h) y) - κ' * ep (ℓ * α * z + ℓ * β * y) * Φ₂ (pt z y)) := by
      rw [hΦe, hΦe]
      ring
    rw [e3, norm_mul, xM.unit, one_mul]
    have hℓ' : (ℓ : ℝ) ≤ Mq g p := by exact_mod_cast hℓ.le
    have hE3 : 0 ≤ pE g p * (3 * t) := mul_nonneg hE0 (by linarith)
    exact h3.trans (mul_le_mul_of_nonneg_right hℓ' hE3)
  have hη0 : 0 ≤ (Mq g p : ℝ) * (pE g p * (3 * t)) :=
    mul_nonneg hM0 (mul_nonneg hE0 (by linarith))
  have hcor := correlate cΦ bΦ zΦ hF hG hβ0 hη0 hret hlow hη2
  have hMq := Mq_gt g p
  have h9 : 1 / |β| ≤ 9 := by
    have h1 : 0 < |β| := by linarith
    rw [div_le_iff₀ h1]
    linarith
  have h10 : (1 + 1 / |β|) * pS g p ^ 2 ≤ 10 * pS g p ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-! ### The second assertion -/

/-- The complexity used for the two-variable chart. -/
def Hq (D₀ : ℝ) (p : Par) : ℕ := 18 * (4 * trH p.H * trH p.H) * (⌈20 * D₀⌉₊ + 1)

theorem isQ_Hq (D₀ : ℝ) : IsQ fun p => (Hq D₀ p : ℝ) := by
  have h4 := isQ_const (by norm_num : (0 : ℝ) ≤ 4)
  have h18 := isQ_const (by norm_num : (0 : ℝ) ≤ 18)
  have hL := isQ_const (by positivity : (0 : ℝ) ≤ (⌈20 * D₀⌉₊ : ℝ) + 1)
  refine isQ_congr ((h18.mul ((h4.mul isQ_trH).mul isQ_trH)).mul hL) fun p => ?_
  show ((18 * (4 * trH p.H * trH p.H) * (⌈20 * D₀⌉₊ + 1) : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_ofNat]

/-- **Lemma 6.1, second assertion.**  Two columns with normalized tags `v, w` in distinct slots `σ 0, σ 1`: if their
four-linear form against two normalized `L²` spectators is at least `τ`, the difference data of the tags satisfy (2)
at every height above a quasi-polynomial bound in the complexity and `1/τ`. -/
theorem cross_slot {g : ℕ} (hg : 1 ≤ g) (D₀ : ℝ) : ∃ K : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {H : ℕ}
    {v : Tag ι} {w : Tag κ} (σ : Equiv.Perm (Fin 4)) {A : Atom ι} {B : Atom κ} {a r τ : ℝ} {W : ℝ → ℝ → ℂ}
    {u u' : ℝ → ℂ}, Cx g H A → Cx g H B → OfTag (σ 0) v A → OfTag (σ 1) w B → Opp a r D₀ W u u' → 0 < τ →
    τ ≤ 1 → τ ≤ ‖FF r W σ A.eval B.eval u u'‖ →
    ∀ H' : ℕ, qp K (Real.log H + Real.log (1 / τ)) ≤ H' → Close r v w H' := by
  obtain ⟨K₀, hsplit⟩ := split_of_return (isQ_Nq g) (Nq_ge g)
  obtain ⟨C, hC⟩ := (isQ_Hq D₀).bd
  refine ⟨K₀ * (C + 1 + 1) ^ K₀ + (C + 1) * K₀, ?_⟩
  intro ι κ _ _ H v w σ A B a r τ W u u' hA hB tA tB hO hτ hτ1 hbig H' hH'
  obtain ⟨p₀, hp₀⟩ : ∃ p, p = par0 H τ hA.base hτ hτ1 := ⟨_, rfl⟩
  have pH : p₀.H = H := by subst hp₀; rfl
  have px : p₀.x = Real.log H + Real.log (1 / τ) := by subst hp₀; rfl
  -- recentering
  obtain ⟨A', a1, a2, a3, hA', xA⟩ := translate_tr hg hA a
  obtain ⟨B', b1, b2, b3, hB', xB⟩ := translate_tr hg hB a
  have xM : Cx g (4 * trH H * trH H) (A'.mul B') := xA.mul hg xB
  have tA' : OfTag (σ 0) v A' := ⟨a2.trans tA.θ, a3.trans tA.C, a1.trans tA.lam⟩
  have tB' : OfTag (σ 1) w B' := ⟨b2.trans tB.θ, b3.trans tB.C, b1.trans tB.lam⟩
  -- the parameters
  obtain ⟨T, hT⟩ : ∃ T, T = trH H := ⟨_, rfl⟩
  have hT2 : 2 ≤ T := by
    rw [hT]
    exact xA.base
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈20 * D₀⌉₊ + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by omega
  have hHq : Hq D₀ p₀ = 18 * (4 * T * T) * L := by
    unfold Hq
    rw [pH, hT, hL]
  have hTT : T ≤ T * T := Nat.le_mul_of_pos_left _ (by omega)
  have hle : 18 * (4 * T * T) ≤ Hq D₀ p₀ := by
    rw [hHq]
    exact Nat.le_mul_of_pos_right _ hL1
  have h4T : 4 * T * T = 4 * (T * T) := Nat.mul_assoc 4 T T
  have hMH : 4 * trH H * trH H ≤ Hq D₀ p₀ := by
    rw [← hT]
    omega
  have xM' : Cx g (Hq D₀ p₀) (A'.mul B') := xM.mono hMH
  have h3T : 3 * trH H ≤ Hq D₀ p₀ := by
    rw [← hT]
    omega
  obtain ⟨P, P₂, hP0, hPP, hPle, hP₂⟩ := period18 (H := 4 * trH H * trH H) (by
    rw [← hT]
    omega) xM.height
  have hPle' : P ≤ Hq D₀ p₀ ^ (Fintype.card (ι ⊕ κ) * Fintype.card (ι ⊕ κ)) := by
    refine hPle.trans (Nat.pow_le_pow_left ?_ _)
    rw [← hT]
    exact hle
  obtain ⟨p, hp⟩ : ∃ p : Par, p = ⟨Fintype.card (ι ⊕ κ), Hq D₀ p₀, P, τ, xM'.base, xM'.dim, hPle', hτ, hτ1⟩ :=
    ⟨_, rfl⟩
  have qH : p.H = Hq D₀ p₀ := by subst hp; rfl
  have qP : p.P = P := by subst hp; rfl
  have qδ : p.δ = τ := by subst hp; rfl
  have qD : Fintype.card (ι ⊕ κ) = p.D := by subst hp; rfl
  have qx : p.x = Real.log (Hq D₀ p₀) + Real.log (1 / τ) := by subst hp; rfl
  have hD20 : 20 * D₀ ≤ p.H := by
    have h1 : 20 * D₀ ≤ (L : ℝ) := by
      rw [hL, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil (20 * D₀)]
    have h2 : L ≤ Hq D₀ p₀ := by
      rw [hHq]
      refine Nat.le_mul_of_pos_left _ ?_
      omega
    rw [qH]
    exact h1.trans (by exact_mod_cast h2)
  -- the return bound
  have cA : Continuous A.eval := eval_continuous A (hA.gev.1 0).continuous hA.supp
  have cB : Continuous B.eval := eval_continuous B (hB.gev.1 0).continuous hB.supp
  have hret := cross_return (g := g) p σ tA' tB' (by rw [qH]; exact xM') xA.supp xB.supp hO hD20 qD
    (P₂ := P₂) (fun x => by rw [qP]; exact hPP x) hP₂ cA cB hA.eval_bound hB.eval_bound
    (fun y => by rw [add_comm]; exact hA' y) (fun y => by rw [add_comm]; exact hB' y) (by rw [qδ]; exact hbig)
  -- heights and periods of the difference data
  have hdata : ∀ x y : ι ⊕ κ, BH p.H (Matrix.fromBlocks v.C 0 0 (-w.C) x y) ∧
      ∃ z : ℤ, (p.P : ℚ) * Matrix.fromBlocks v.C 0 0 (-w.C) x y = z := by
    intro x y
    have hPx : p.P = 18 * P₂ := qP.trans (hPP x)
    rw [hPx, qH]
    have hz : BH (Hq D₀ p₀) (0 : ℚ) ∧ ∃ z : ℤ, ((18 * P₂ : ℕ) : ℚ) * 0 = z := by
      refine ⟨bh_zero ?_, 0, by rw [mul_zero, Int.cast_zero]⟩
      have := xM'.base
      omega
    rcases x with x | x <;> rcases y with y | y
    · have h1 := tag_height tA' (xA.height x y) (hP₂ (Sum.inl x) (Sum.inl y))
      exact ⟨h1.1.mono h3T, h1.2⟩
    · exact hz
    · exact hz
    · have h1 := tag_height tB' (xB.height x y) (hP₂ (Sum.inr x) (Sum.inr y))
      obtain ⟨z, h2⟩ := h1.2
      refine ⟨bh_neg (h1.1.mono h3T), -z, ?_⟩
      show ((18 * P₂ : ℕ) : ℚ) * -(w.C x y) = ((-z : ℤ) : ℚ)
      rw [mul_neg, h2, Int.cast_neg]
  have hx0 := p₀.x_nonneg
  have hlogτ : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ).2 hτ1)
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have hHq1 : (1 : ℝ) ≤ Hq D₀ p₀ := by
    have := xM'.base
    exact_mod_cast (by omega : 1 ≤ Hq D₀ p₀)
  have hq : qp K₀ p.x ≤ H' := by
    rw [qx]
    refine (qp_log C K₀ hx0 hlogτ (by rw [px]; linarith) hHq1 (hC p₀)).trans ?_
    rw [px]
    exact hH'
  have hfin := hsplit p qD (fun x y => by
      show r ^ 2 * (v.lam - w.lam) * (x * y) = r ^ 2 * (v.lam - w.lam) * (y * x)
      ring) (fun x y => (hdata x y).1) (by rw [qP]; exact hP0) (fun x y => (hdata x y).2) hret H' hq
  have eV : lineV (Sum.elim (r • v.θ) (r • w.θ)) 1 = Sum.elim (r • v.θ) (r • w.θ) := by
    funext x
    show (1 : ℝ) * Sum.elim (r • v.θ) (r • w.θ) x = _
    rw [one_mul]
  have eL : lineB (r ^ 2 * (v.lam - w.lam)) 1 1 = r ^ 2 * (v.lam - w.lam) := by
    show r ^ 2 * (v.lam - w.lam) * (1 * 1) = _
    rw [mul_one, mul_one]
  rw [eV, eL] at hfin
  exact hfin

end Main

end

end TrilinearHilbert.Manuscript.Separate

/-!
# Lemma 6.1 (Separation of different tags), p. 40

* `edge_dist` — an edge of the ambient graph gives distance at most one;
* **`lemma_6_1`** — one height `Hed`, quasi-polynomial in the complexity and in `1/τ₂`, for both assertions: if
  `d_s(v, w) > 1`, two same-slot pure columns of these tags have normalized inner product at most `τ₂` on every
  interval of depth `s`, and two columns in distinct slots have four-linear form at most `τ₂` against two arbitrary
  normalized `L²` functions in the other slots;
* `cells_separated` — the first assertion on the cells of a root, in the form used in Lemma 6.5.
-/

namespace TrilinearHilbert.Manuscript.Separate

open MeasureTheory TagPath Quasi
open Chart (Atom Cx)
open TagGraph (TagT Basic Edge dist gd Walk gd_le_of_walk gd_self)
open LocalFit (FF Opp CC ca cr)
open scoped Classical ComplexConjugate

noncomputable section

/-- An edge gives distance at most one. -/
theorem edge_dist {len : ℤ → ℝ} {dmax H K : ℕ} (hK : 1 ≤ K) {s : ℤ} {v w : TagT}
    (h : Edge (len s) dmax H v w) : dist len dmax H K s v w ≤ 1 := by
  have h1 : gd (Edge (len s) dmax H) K v w ≤ ((0 + 1 : ℕ) : ℝ) :=
    gd_le_of_walk K (by omega) (Walk.cons h (Walk.nil w))
  have h2 : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h2] at h1
  exact h1

/-- **Lemma 6.1 (Separation of different tags).** -/
theorem lemma_6_1 {g : ℕ} (hg : 1 ≤ g) (D₀ : ℝ) : ∃ K : ℕ, ∀ (H : ℕ) (τ : ℝ), 2 ≤ H → 0 < τ → τ ≤ 1 →
    ∃ Hed : ℕ, H ≤ Hed ∧ (Hed : ℝ) ≤ qp K (Real.log H + Real.log (1 / τ)) ∧
      ∀ (len : ℤ → ℝ) (dmax Kd : ℕ) (s : ℤ) (v w : TagT), 1 ≤ Kd → 0 < len s → Basic dmax Hed v →
        Basic dmax Hed w → 1 < dist len dmax Hed Kd s v w →
        (∀ (i : Fin 4) (A : Atom (Fin v.1)) (B : Atom (Fin w.1)) (a : ℝ), Cx g H A → Cx g H B →
          OfTag i v.2 A → OfTag i w.2 B →
            ‖∫ y in Set.Ico a (a + len s), A.eval y * conj (B.eval y)‖ ≤ τ * len s) ∧
        ∀ (σ : Equiv.Perm (Fin 4)) (A : Atom (Fin v.1)) (B : Atom (Fin w.1)) (a : ℝ) (W : ℝ → ℝ → ℂ)
          (u u' : ℝ → ℂ), Cx g H A → Cx g H B → OfTag (σ 0) v.2 A → OfTag (σ 1) w.2 B →
            Opp a (len s) D₀ W u u' → ‖FF (len s) W σ A.eval B.eval u u'‖ ≤ τ := by
  obtain ⟨K₁, h1⟩ := same_slot hg
  obtain ⟨K₂, h2⟩ := cross_slot hg D₀
  refine ⟨2 + (2 + (K₁ + K₂) + 1) + 1, ?_⟩
  intro H τ hH hτ hτ1
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log H + Real.log (1 / τ) := ⟨_, rfl⟩
  have hlogτ : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ).2 hτ1)
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact add_nonneg hlogH hlogτ
  have hHx : (H : ℝ) ≤ qp 1 x := by
    refine (le_qp_log (by omega)).trans (Real.exp_le_exp.2 ?_)
    rw [Nat.cast_one, one_mul, one_mul, pow_one, pow_one, hx]
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = ⌈qp (K₁ + K₂) x⌉₊ := ⟨_, rfl⟩
  have hE1 : qp (K₁ + K₂) x ≤ E := by
    rw [hE]
    exact Nat.le_ceil _
  have hE2 : (E : ℝ) ≤ qp (K₁ + K₂) x + 1 := by
    rw [hE]
    exact (Nat.ceil_lt_add_one (qp_pos _ _).le).le
  have h1q : (1 : ℝ) ≤ qp 1 x := one_le_qp 1 hx0
  have hEH : ((E + H : ℕ) : ℝ) ≤ qp (2 + (2 + (K₁ + K₂) + 1) + 1) x := by
    rw [Nat.cast_add]
    exact add_le_qp hx0 (hE2.trans (add_le_qp hx0 le_rfl h1q)) hHx
  have hb1 : qp K₁ x ≤ ((E + H : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    have h3 : qp K₁ x ≤ qp (K₁ + K₂) x := qp_mono (Nat.le_add_right _ _) hx0
    have h4 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    linarith
  have hb2 : qp K₂ x ≤ ((E + H : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    have h3 : qp K₂ x ≤ qp (K₁ + K₂) x := qp_mono (Nat.le_add_left _ _) hx0
    have h4 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    linarith
  rw [hx] at hb1 hb2
  refine ⟨E + H, Nat.le_add_left _ _, by rw [← hx]; exact hEH, ?_⟩
  intro len dmax Kd s v w hKd hr hv hw hd
  have key : ¬ Close (len s) v.2 w.2 (E + H) := fun h => by
    have h3 := edge_dist (K := Kd) hKd (⟨hv, hw, h⟩ : Edge (len s) dmax (E + H) v w)
    linarith
  constructor
  · intro i A B a hA hB tA tB
    by_contra hcon
    exact key (h1 hA hB tA tB hr hτ hτ1 (not_le.1 hcon).le (E + H) hb1)
  · intro σ A B a W u u' hA hB tA tB hO
    by_contra hcon
    exact key (h2 σ hA hB tA tB hO hτ hτ1 (not_le.1 hcon).le (E + H) hb2)

/-- **The first assertion on the cells of a root**, in the form used in Lemma 6.5.  The columns `φ_v` occupy one slot;
the tags `tg v` need not be distinct; `s₀` is the absolute depth of the root `[a, a + r)`. -/
theorem cells_separated {𝒱 : Type*} {g H Hed dmax Kd : ℕ} {τ r a : ℝ} (hr : 0 < r) {len : ℤ → ℝ} {s₀ : ℤ}
    (hlen : ∀ n : ℕ, len (s₀ + n) = r * (1 / 2) ^ n)
    (h61 : ∀ (s : ℤ) (v w : TagT), 0 < len s → Basic dmax Hed v → Basic dmax Hed w →
      1 < dist len dmax Hed Kd s v w → ∀ (i : Fin 4) (A : Atom (Fin v.1)) (B : Atom (Fin w.1)) (a : ℝ),
        Cx g H A → Cx g H B → OfTag i v.2 A → OfTag i w.2 B →
          ‖∫ y in Set.Ico a (a + len s), A.eval y * conj (B.eval y)‖ ≤ τ * len s)
    {tg : 𝒱 → TagT} (hb : ∀ v, Basic dmax Hed (tg v)) (i : Fin 4) {φ : 𝒱 → ℝ → ℂ}
    (hφ : ∀ v, ∃ A : Atom (Fin (tg v).1), Cx g H A ∧ OfTag i (tg v).2 A ∧ φ v = A.eval) :
    (∀ (s : ℕ) (v : 𝒱), ¬ 1 < dist len dmax Hed Kd (s₀ + s) (tg v) (tg v)) ∧
      ∀ (v w : 𝒱) (u : List Bool), 1 < dist len dmax Hed Kd (s₀ + u.length) (tg v) (tg w) →
        ‖∫ y in CC a r u, φ v y * conj (φ w y)‖ ≤ τ * cr r u := by
  constructor
  · intro s v h
    have h1 : dist len dmax Hed Kd (s₀ + s) (tg v) (tg v) = 0 := gd_self Kd _
    rw [h1] at h
    linarith
  · intro v w u h
    obtain ⟨A, hA, tA, eA⟩ := hφ v
    obtain ⟨B, hB, tB, eB⟩ := hφ w
    have hl : len (s₀ + u.length) = cr r u := hlen u.length
    have h1 := h61 (s₀ + u.length) (tg v) (tg w) (by
      rw [hl]
      exact LocalFit.cr_pos hr u) (hb v) (hb w) h i A B (ca a r u) hA hB tA tB
    rw [hl] at h1
    rw [eA, eB]
    exact h1

end

end TrilinearHilbert.Manuscript.Separate
