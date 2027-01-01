/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.ModeOutputs
import TrilinearHilbert.Section08.PairBlocks
import TrilinearHilbert.Section08.Sides

/-!
# Section 8: terms with two sides, all patterns

## Contents

1. The link between the localized forms and the core estimates
2. The full complements, and the third basic side
3. The words of a leaf and its transfer steps
4. The terms with exactly two sides of one leaf
5. The hypothesis `hpair` of `leaf_bound` for one pair of sides
6. The terms with exactly two sides, for an attempt
7. The hypothesis `hpair` for an attempt
8. The six patterns with exactly two sides
9. The hypothesis `hpair` of `leaf_bound` for an attempt
-/

/-!
# The link between the localized forms and the core estimates

* **`ker_of_adm`** — an admissible kernel of Section 2, normalized at any point of its cell, satisfies the kernel hypotheses of the core
  estimates, with a constant which depends only on `C₀` and on the number of derivatives; `ker_rad` — its support is bounded;
* `form_loc` — a localized form depends only on the values on the cell;
* **`core_form`**, **`one_form`** — the forms with four core parts and with one side are those of `core4_data` and `core3_data`;
* `gsm_cel`, **`cells_conv`** — the sums over the lattice cells and over the grid cells;
* **`core4_lat`**, **`core3_lat`** — equation (37) for four core parts, and for one side and three core parts, on the lattice cells.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open Mask1 Modes MeanZero Components Freq
open Near (cel cel_iff dpt dpt_cel kg gsm one4 one4_o one4_ne)
open scoped Classical ENNReal

noncomputable section

/-! ### Kernels -/

section Kernel

variable {L : GridLattice} {I : GridCell} {c0 C0 : ℝ} {w : ℝ → ℝ → ℂ}

/-- The constant of the normalized kernel for `K` derivatives. -/
def kD (C0 : ℝ) (K : ℕ) : ℝ := (C0 * ((K : ℝ) + 2)) ^ (C0 * ((K : ℝ) + 2))

theorem kD_nonneg (hC : 1 ≤ C0) (K : ℕ) : 0 ≤ kD C0 K := by
  have h0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  exact Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _

/-- The support of an admissible kernel. -/
theorem adm_mem (hc0 : 0 < c0) (h : AdmissibleKernel L I c0 C0 w) {x t : ℝ} (hx : w x t ≠ 0) (j : Fin 4) :
    x + (j.val : ℝ) * t ∈ cellInterval L I := by
  obtain ⟨h1, h2⟩ := h.2.1 x t hx j
  have h3 := mul_pos hc0 (L.scale_pos I.1)
  have h1' : cellLeft L I + c0 * L.scale I.1 ≤ x + (j.val : ℝ) * t := h1
  have h2' : x + (j.val : ℝ) * t ≤ cellLeft L I + L.scale I.1 - c0 * L.scale I.1 := h2
  exact ⟨by linarith, by linarith⟩

/-- **The normalized admissible kernels** satisfy the hypotheses of the core estimates, at every point of the cell. -/
theorem ker_of_adm (hc0 : 0 < c0) (hC : 1 ≤ C0) (h : AdmissibleKernel L I c0 C0 w) (K : ℕ) {x : ℝ} (hx : x ∈ cellInterval L I) :
    Freq.Ker K (kD C0 K) (nW x (L.scale I.1) w) ∧ Supp4 (nW x (L.scale I.1) w) := by
  refine ⟨ker_of_admissible hc0 hC h hx.1 hx.2.le K, fun j u t hu => ?_⟩
  have hr0 := L.scale_pos I.1
  by_contra h0
  obtain ⟨h1, h2⟩ := adm_mem (x := x + L.scale I.1 * (u - (j.val : ℝ) * t)) (t := L.scale I.1 * t) hc0 h h0 j
  obtain ⟨h3, h4⟩ := hx
  have e : x + L.scale I.1 * (u - (j.val : ℝ) * t) + (j.val : ℝ) * (L.scale I.1 * t) = x + L.scale I.1 * u := by ring
  rw [e] at h1 h2
  have h5 : |L.scale I.1 * u| < L.scale I.1 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hr0] at h5
  nlinarith

/-- The supports of finitely many admissible kernels are bounded. -/
theorem ker_rad {ι : Type*} (cells : Finset ι) (cl : ι → GridCell) (wt : ι → ℝ → ℝ → ℂ) (hc0 : 0 < c0)
    (h : ∀ i ∈ cells, AdmissibleKernel L (cl i) c0 C0 (wt i)) : ∃ R : ℝ, ∀ i ∈ cells, ∀ y t, wt i y t ≠ 0 → |y| ≤ R ∧ |t| ≤ R := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ι → ℝ, ρ = fun i => |cellLeft L (cl i)| + L.scale (cl i).1 := ⟨_, rfl⟩
  have hρ0 : ∀ i, 0 ≤ ρ i := fun i => by
    rw [hρ]
    exact add_nonneg (abs_nonneg _) (L.scale_pos _).le
  refine ⟨∑ i ∈ cells, ρ i, fun i hi y t hy => ?_⟩
  have h0 : ρ i ≤ ∑ i ∈ cells, ρ i := single_le_sum (f := ρ) (fun i _ => hρ0 i) hi
  have h1 := adm_mem hc0 (h i hi) hy 0
  have h2 := adm_mem hc0 (h i hi) hy 1
  have e0 : (((0 : Fin 4).val : ℕ) : ℝ) = 0 := Nat.cast_zero
  have e1 : (((1 : Fin 4).val : ℕ) : ℝ) = 1 := Nat.cast_one
  rw [e0, zero_mul, add_zero] at h1
  rw [e1, one_mul] at h2
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  have hi' : ρ i = |cellLeft L (cl i)| + L.scale (cl i).1 := by rw [hρ]
  have h3 := neg_abs_le (cellLeft L (cl i))
  have h4 := le_abs_self (cellLeft L (cl i))
  have h5 := abs_nonneg (cellLeft L (cl i))
  exact ⟨(abs_le.2 ⟨by linarith, by linarith⟩ : |y| ≤ ρ i).trans h0, (abs_le.2 ⟨by linarith, by linarith⟩ : |t| ≤ ρ i).trans h0⟩

/-- **A localized form depends only on the values of its arguments on the cell.** -/
theorem form_loc (hc0 : 0 < c0) (h : AdmissibleKernel L I c0 C0 w) (r : ℝ) {z z' : Fin 4 → ℝ → ℂ} (e : ∀ k, ∀ y ∈ cellInterval L I, z k y = z' k y) :
    fourLinearLocalForm r w z = fourLinearLocalForm r w z' := by
  have h1 : (fun x : ℝ => ∫ t : ℝ, w x t * ∏ j : Fin 4, z j (progressionCoordinate x t j)) =
      fun x : ℝ => ∫ t : ℝ, w x t * ∏ j : Fin 4, z' j (progressionCoordinate x t j) := by
    funext x
    refine congrArg (fun F : ℝ → ℂ => ∫ t, F t) (funext fun t => ?_)
    by_cases h0 : w x t = 0
    · rw [h0, zero_mul, zero_mul]
    · refine congrArg (fun q => w x t * q) (prod_congr rfl fun j _ => ?_)
      exact e j _ (adm_mem hc0 h h0 j)
  unfold fourLinearLocalForm
  rw [h1]

end Kernel

/-! ### The forms of the core parts -/

section Forms

variable {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ}
  {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S) {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ} {c0 C0 : ℝ} {w : ℝ → ℝ → ℂ} {g : 𝒢} {s : ℕ} {c : ℤ}

/-- **The form of the four core parts** on an actual cell, for four basic roles. -/
theorem core_form (hc0 : 0 < c0) (hw : AdmissibleKernel L (cel L Rt s c) c0 C0 w) (hA : 𝔦.Ac g s c) (hB : ∀ k, P k = 𝔦.sdP H (V k) k) :
    fourLinearLocalForm (L.scale (cel L Rt s c).1) w (fun k => coC L Rt (V k) (P k) g (cel L Rt s c)) =
      fourLinearLocalForm (gs (L.scale Rt.1) s) w (𝔦.A H g s (lpt (cellLeft L Rt) (L.scale Rt.1) s c)) := by
  rw [cel_scale]
  refine form_loc hc0 hw _ fun k y hy => ?_
  show coC L Rt (V k) (P k) g (cel L Rt s c) y = 𝔦.A H g s (lpt (cellLeft L Rt) (L.scale Rt.1) s c) k y
  rw [hB k]
  exact coC_cel H k hA ((cel_iff L Rt s c y).1 hy)

/-- **The form with one side and three core parts** on an actual cell; the role `o` of the side may be any role, the other ones are basic. -/
theorem one_form (hc0 : 0 < c0) (hw : AdmissibleKernel L (cel L Rt s c) c0 C0 w) (hA : 𝔦.Ac g s c) (o : Fin 4) (hB : ∀ k, k ≠ o → P k = 𝔦.sdP H (V k) k) :
    fourLinearLocalForm (L.scale (cel L Rt s c).1) w
      (one4 o (fun k => sdC L Rt (P k) g (cel L Rt s c)) fun k => coC L Rt (V k) (P k) g (cel L Rt s c)) =
      fourLinearLocalForm (gs (L.scale Rt.1) s) w
        (ins o (cut1 (cellLeft L Rt) (L.scale Rt.1) (P o) g s c) fun k => 𝔦.A H g s (lpt (cellLeft L Rt) (L.scale Rt.1) s c) (o.succAbove k)) := by
  rw [cel_scale]
  refine form_loc hc0 hw _ fun k y hy => ?_
  rcases role_cases o k with rfl | ⟨i, rfl⟩
  · rw [one4_o, ins_o, sdC_cel]
  · rw [one4_ne (Fin.succAbove_ne o i), ins_s, hB _ (Fin.succAbove_ne o i)]
    exact coC_cel H (o.succAbove i) hA ((cel_iff L Rt s c y).1 hy)

/-- **A form with a factor which vanishes on the cell** is zero. -/
theorem form_zero {I : GridCell} (hc0 : 0 < c0) (hw : AdmissibleKernel L I c0 C0 w) (r : ℝ) {z : Fin 4 → ℝ → ℂ} (k : Fin 4)
    (h : ∀ y ∈ cellInterval L I, z k y = 0) : fourLinearLocalForm r w z = 0 := by
  have h1 : (fun x : ℝ => ∫ t : ℝ, w x t * ∏ j : Fin 4, z j (progressionCoordinate x t j)) = fun _ => 0 := by
    funext x
    have h2 : (fun t : ℝ => w x t * ∏ j : Fin 4, z j (progressionCoordinate x t j)) = fun _ => 0 := by
      funext t
      by_cases h0 : w x t = 0
      · rw [h0, zero_mul]
      · rw [prod_eq_zero (mem_univ k) (h _ (adm_mem hc0 hw h0 k)), mul_zero]
    rw [h2, integral_zero]
  unfold fourLinearLocalForm
  rw [h1, integral_zero, mul_zero]

variable [Fintype 𝒢]

/-- The sum over the groups at a lattice cell. -/
theorem gsm_cel {Ac : 𝒢 → ℕ → ℤ → Prop} (z : 𝒢 → GridCell → ℂ) (hs : s ∈ S) (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) :
    gsm (useC L Rt S Ac) z (cel L Rt s c) = ∑ g ∈ univ.filter (fun g => Ac g s c), z g (cel L Rt s c) := by
  unfold Near.gsm
  rw [sum_filter]
  refine sum_congr rfl fun g _ => ?_
  have h1 : cel L Rt s c ∈ useC L Rt S Ac g ↔ Ac g s c := by
    rw [mem_useC]
    constructor
    · rintro ⟨s', _, c', _, h2, h3⟩
      obtain ⟨rfl, rfl⟩ := cel_inj h3
      exact h2
    · exact fun h2 => ⟨s, hs, c, hc, h2, rfl⟩
  by_cases h : Ac g s c
  · rw [if_pos h, if_pos (h1.2 h)]
  · rw [if_neg h, if_neg fun h2 => h (h1.1 h2)]

/-- The grid coordinates of a lattice cell. -/
def gco (L : GridLattice) (Rt I : GridCell) : ℕ × ℤ := (dpt Rt I, I.2 - kg L Rt (dpt Rt I))

omit [Fintype 𝒢] in
theorem gco_cel (s : ℕ) (c : ℤ) : gco L Rt (cel L Rt s c) = (s, c) := by
  unfold gco
  rw [dpt_cel]
  refine Prod.ext rfl ?_
  show c + kg L Rt s - kg L Rt s = c
  omega

/-- **From the grid cells of the root to the lattice cells**: an estimate of the core sums over the grid cells is an estimate over the lattice cells. -/
theorem cells_conv {Ac : 𝒢 → ℕ → ℤ → Prop} {T : Finset GridCell} (hT : T ⊆ univ.biUnion (useC L Rt S Ac)) {Z : GridCell → ℂ} {Zg : ℕ × ℤ → ℂ}
    (hZ : ∀ s ∈ S, ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), cel L Rt s c ∈ T → Z (cel L Rt s c) = Zg (s, c)) {η B : ℝ}
    (h : ∑ I ∈ T.image (gco L Rt), ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) I.1 I.2)).toReal * min η ‖Zg I‖ ≤ B)
    (hη : 0 ≤ η) : ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η) ‖Z I‖ₑ ≤ ENNReal.ofReal B := by
  have hw := L.scale_pos Rt.1
  have hform : ∀ I ∈ T, ∃ s ∈ S, ∃ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), cel L Rt s c = I := by
    intro I hI
    obtain ⟨g, _, h1⟩ := mem_biUnion.1 (hT hI)
    obtain ⟨s, hs, c, hc, _, h2⟩ := mem_useC.1 h1
    exact ⟨s, hs, c, hc, h2⟩
  have hinj : ∀ I ∈ T, ∀ J ∈ T, gco L Rt I = gco L Rt J → I = J := by
    intro I hI J hJ e
    obtain ⟨s, _, c, _, rfl⟩ := hform I hI
    obtain ⟨s', _, c', _, rfl⟩ := hform J hJ
    rw [gco_cel, gco_cel] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rfl
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [sum_image hinj, ENNReal.ofReal_sum_of_nonneg fun I _ => mul_nonneg ENNReal.toReal_nonneg (le_min hη (norm_nonneg _))]
  refine sum_congr rfl fun I hI => ?_
  obtain ⟨s, hs, c, hc, rfl⟩ := hform I hI
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hc
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have hn : n < 2 ^ s := by exact_mod_cast h2
  have h3 : ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) s (n : ℤ))).toReal = gs (L.scale Rt.1) s :=
    MSrc.cell_real hw (lpt_root hw hn) (gi_lpt hw s (n : ℤ))
  rw [gco_cel, hZ s hs _ hc hI, cel_scale]
  show ENNReal.ofReal (gs (L.scale Rt.1) s) * min (ENNReal.ofReal η) ‖Zg (s, (n : ℤ))‖ₑ =
    ENNReal.ofReal (((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) s (n : ℤ))).toReal * min η ‖Zg (s, (n : ℤ))‖)
  rw [h3, ENNReal.ofReal_mul (gs_pos hw s).le, ENNReal.ofReal_min, ofReal_norm]

end Forms

/-! ### Equation (37) on the lattice cells -/

section Lattice

variable {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢]

/-- The data of the lattice cells in grid coordinates: the depths, the retained cells and the kernels. -/
theorem lat_ker {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {T : Finset GridCell} (hT : T ⊆ univ.biUnion (useC L Rt S Ac)) {E : Set ℝ}
    (hE : ∀ I ∈ T, ¬ (cellInterval L I ⊆ E)) {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 1 ≤ C0) {wt : GridCell → ℝ → ℝ → ℂ}
    (hw : ∀ I ∈ T, AdmissibleKernel L I c0 C0 (wt I)) (K : ℕ) :
    (∀ q ∈ T.image (gco L Rt), q.1 ∈ S) ∧ (∀ q ∈ T.image (gco L Rt), ¬ (cS (cellLeft L Rt) (L.scale Rt.1) q.1 q.2 ⊆ E)) ∧
    (∀ q ∈ T.image (gco L Rt), ∀ x, gi (cellLeft L Rt) (L.scale Rt.1) q.1 x = q.2 →
      Freq.Ker K (kD C0 K) (nW x (gs (L.scale Rt.1) q.1) (wt (cel L Rt q.1 q.2))) ∧ Supp4 (nW x (gs (L.scale Rt.1) q.1) (wt (cel L Rt q.1 q.2)))) ∧
    (∀ q ∈ T.image (gco L Rt), Continuous fun z : ℝ × ℝ => wt (cel L Rt q.1 q.2) z.1 z.2) ∧
    ∃ R : ℝ, ∀ q ∈ T.image (gco L Rt), ∀ y t, wt (cel L Rt q.1 q.2) y t ≠ 0 → |y| ≤ R ∧ |t| ≤ R := by
  have hform : ∀ q ∈ T.image (gco L Rt), q.1 ∈ S ∧ cel L Rt q.1 q.2 ∈ T := by
    intro q hq
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hq
    obtain ⟨g, _, h1⟩ := mem_biUnion.1 (hT hI)
    obtain ⟨s, hs, c, _, _, rfl⟩ := mem_useC.1 h1
    rw [gco_cel]
    exact ⟨hs, hI⟩
  refine ⟨fun q hq => (hform q hq).1, fun q hq h => hE _ (hform q hq).2 fun y hy => h ((cel_iff L Rt q.1 q.2 y).1 hy), fun q hq x hx => ?_,
    fun q hq => ?_, ?_⟩
  · have h1 := ker_of_adm hc0 hC0 (hw _ (hform q hq).2) K ((cel_iff L Rt q.1 q.2 x).2 hx)
    rw [cel_scale] at h1
    exact h1
  · exact ((hw _ (hform q hq).2).1 0).continuous
  · exact ker_rad (T.image (gco L Rt)) (fun q => cel L Rt q.1 q.2) (fun q => wt (cel L Rt q.1 q.2)) hc0 fun q hq => hw _ (hform q hq).2

/-- **Equation (37) for the four core parts on the lattice cells.** -/
theorem core4_lat : ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢]
    [Nonempty (Fin d')] {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S)
    {𝔩 : Fin 4 → LiftIn d' (cellLeft L Rt) (L.scale Rt.1) 𝒢} {b : LBud} (_ : ∀ j, (𝔩 j).Ok H j b),
    Cres * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr →
    ∀ {fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)} (hfo : ∀ g, ∀ ρ : Fin 4 → Fin (𝔦.dg g) → ℝ,
      (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) → (fo g ρ).Ok { 𝔦.gau g with ρ := ρ } (p.Cf / 2 ^ p.n₀) (2 ^ p.n₀) p.Cf)
      {τ : ℝ} (hτ : 0 < τ) {E : Set ℝ} {Dd K : ℕ} {Cp θ η A₁ A₂ A : ℝ},
    (∀ j, ∀ h ∈ hup (1 / 8192) p.J, ∀ t ∈ tySet p.D, ∀ e ∈ Icc (bx τ) (bx A),
      (𝔦.gd H fo τ).Top nB (ModeIn.gd_ok H hfo hτ).bkO (dEnd p nB) E Cp b.NT j h t e) →
    1 ≤ Cp → (b.NT : ℝ) ≤ tw (2 * Dd) → 0 < θ → θ ≤ 1 / 240 → 0 < η → 1 ≤ K → 0 ≤ b.Bβ → aMx p b A₁ A₂ ≤ A →
    (∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) → ∀ j,
      ‖RR (cS_meas (cellLeft L Rt) (L.scale Rt.1) s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) ((𝔩 j).Z g ((stdS p.K).ub (stdB p.K s)))‖ ^ 2 ≤
        A₁ * gs (L.scale Rt.1) s) →
    (∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) → ∀ j, ‖cu (H.mΨ j) s (gi (cellLeft L Rt) (L.scale Rt.1) s x)
      (sdM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) x
        ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s)))
          (𝔦.β j g (stdB p.K s) (gi (cellLeft L Rt) (L.scale Rt.1) ((stdS p.K).vb (stdB p.K s)) x))‖ ^ 2 ≤ A₂ * gs (L.scale Rt.1) s) →
    ∀ {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ}, (∀ k, P k = 𝔦.sdP H (V k) k) → ∀ {T : Finset GridCell}, T ⊆ univ.biUnion (useC L Rt S 𝔦.Ac) → (∀ I ∈ T, ¬ (cellInterval L I ⊆ E)) →
    ∀ {c0 C0 : ℝ}, 0 < c0 → 1 ≤ C0 → ∀ {wt : GridCell → ℝ → ℝ → ℂ}, (∀ I ∈ T, AdmissibleKernel L I c0 C0 (wt I)) →
    ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η)
        ‖gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I) fun k => coC L Rt (V k) (P k) g I) I‖ₑ ≤
      ENNReal.ofReal (η ^ (θ * (1 - p0)) * ((hup (1 / 8192) p.J ×ˢ Fintype.piFinset fun _ : Fin 4 => tySet p.D).card *
        cQ p0 θ (128 * cK K (kD C0 K)) (cPl C p.dm p.H) Cp (bx A).toNat Dd) * ((mur (cellLeft L Rt) (L.scale Rt.1)) Set.univ).toReal +
      ∑ I ∈ T.image (gco L Rt), ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) I.1 I.2)).toReal *
        (((univ.filter fun g => 𝔦.Ac g I.1 I.2).card : ℝ) *
          Er4 K (kD C0 K) p.U p.ε (p.Cf / 2 ^ p.n₀ + p.pr / 2) p.Cf τ (aMx p b A₁ A₂) b.Bβ (hup (1 / 8192) p.J).card p.D + 0)) := by
  obtain ⟨C, Cres, hC, hCr, HP⟩ := core4_data
  refine ⟨C, Cres, hC, hCr, ?_⟩
  intro d' Prim L Rt 𝒢 _ _ 𝔦 p X nB S H 𝔩 b hL hcr fo hfo τ hτ E Dd K Cp θ η A₁ A₂ A HT hCp hNT hθ hθ1 hη hK hBβ hAA hZ hV V P hB T hT hE c0 C0 hc0
    hC0 wt hw
  obtain ⟨k1, k2, k3, k4, R, k5⟩ := lat_ker hT hE hc0 hC0 hw K
  have h1 := HP H hL hcr hfo hτ HT hCp hNT hθ hθ1 hη (kD_nonneg hC0 K) hK hBβ hAA hZ hV (T.image (gco L Rt)) (fun q => wt (cel L Rt q.1 q.2))
    k1 k2 k3 k4 k5
  refine cells_conv hT (fun s hs c hc hI => ?_) h1 hη.le
  rw [gsm_cel _ hs hc]
  exact sum_congr rfl fun g hg => core_form H hc0 (hw _ hI) (mem_filter.1 hg).2 hB

/-- **Equation (37) for one side and three core parts on the lattice cells.** -/
theorem core3_lat : ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ {d' : ℕ} {Prim : Type*} {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢]
    [Nonempty (Fin d')] {𝔦 : ModeIn d' Prim (cellLeft L Rt) (L.scale Rt.1) 𝒢} {p : Inp} {X : ℝ} {nB : ℕ} {S : Finset ℕ} (H : 𝔦.Ok p X nB S)
    {𝔩 : Fin 4 → LiftIn d' (cellLeft L Rt) (L.scale Rt.1) 𝒢} {b : LBud} (_ : ∀ j, (𝔩 j).Ok H j b),
    Cres * ((p.dm : ℝ) + 1) ^ 2 ≤ p.cr →
    ∀ {fo : ∀ g, (Fin 4 → Fin (𝔦.dg g) → ℝ) → Fou (𝔦.dg g)} (hfo : ∀ g, ∀ ρ : Fin 4 → Fin (𝔦.dg g) → ℝ,
      (∀ j q, 0 ≤ ρ j q ∧ ρ j q ≤ 1) → (fo g ρ).Ok { 𝔦.gau g with ρ := ρ } (p.Cf / 2 ^ p.n₀) (2 ^ p.n₀) p.Cf)
      {τ : ℝ} (hτ : 0 < τ) (o : Fin 4) {E : Set ℝ} {Dd A₃ : ℕ} {Cp θ η A₁ A₂ A Sb : ℝ},
    (∀ j, ∀ h ∈ hup (1 / 8192) p.J, ∀ t ∈ tySet p.D, ∀ e ∈ Icc (bx τ) (bx A),
      (𝔦.gd H fo τ).Top nB (ModeIn.gd_ok H hfo hτ).bkO (dEnd p nB) E Cp b.NT j h t e) →
    1 ≤ Cp → (b.NT : ℝ) ≤ tw (2 * Dd) → 0 < θ → θ ≤ 1 / 240 → 0 < η → 0 ≤ b.Bβ → aMx p b A₁ A₂ ≤ A → 0 ≤ Sb → Sb ≤ A →
    (∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) → ∀ j,
      ‖RR (cS_meas (cellLeft L Rt) (L.scale Rt.1) s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) ((𝔩 j).Z g ((stdS p.K).ub (stdB p.K s)))‖ ^ 2 ≤
        A₁ * gs (L.scale Rt.1) s) →
    (∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) → ∀ j, ‖cu (H.mΨ j) s (gi (cellLeft L Rt) (L.scale Rt.1) s x)
      (sdM ((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ) p.J (1 / 8192) (stdB p.K s) x
        ((((𝔦.cat j g).md H.O H.w0 (𝔦.gau g).ϑ).sy x).list (stdB p.K s)))
          (𝔦.β j g (stdB p.K s) (gi (cellLeft L Rt) (L.scale Rt.1) ((stdS p.K).vb (stdB p.K s)) x))‖ ^ 2 ≤ A₂ * gs (L.scale Rt.1) s) →
    -- the outputs, and the side of the role `o`: finite energies, the square sum along the retained paths, the size on the cells
    ∀ {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ}, (∀ k, k ≠ o → P k = 𝔦.sdP H (V k) k) → (∀ g s, Measurable (P o g s)) →
    (∀ g s, ∫⁻ y, ‖P o g s y‖ₑ ^ 2 ≠ ⊤) →
    (∀ x, ∑ g, ∑ s ∈ S, (if (𝔦.gd H fo τ).ret E x g s then
      sz3 x (gs (L.scale Rt.1) s) (cut1 (cellLeft L Rt) (L.scale Rt.1) (P o) g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) else 0) ≤ Cp) →
    (∀ g s x, 𝔦.Ac g s (gi (cellLeft L Rt) (L.scale Rt.1) s x) →
      sT0 x (gs (L.scale Rt.1) s) (cut1 (cellLeft L Rt) (L.scale Rt.1) (P o) g s (gi (cellLeft L Rt) (L.scale Rt.1) s x)) ≤ Sb) →
    ∀ {T : Finset GridCell}, T ⊆ univ.biUnion (useC L Rt S 𝔦.Ac) → (∀ I ∈ T, ¬ (cellInterval L I ⊆ E)) →
    ∀ {c0 C0 : ℝ}, 0 < c0 → 1 ≤ C0 → ∀ {wt : GridCell → ℝ → ℝ → ℂ}, (∀ I ∈ T, AdmissibleKernel L I c0 C0 (wt I)) →
    ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * min (ENNReal.ofReal η)
        ‖gsm (useC L Rt S 𝔦.Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
          (one4 o (fun k => sdC L Rt (P k) g I) fun k => coC L Rt (V k) (P k) g I)) I‖ₑ ≤
      ENNReal.ofReal (η ^ (θ * (1 - p0)) * ((hup (1 / 8192) p.J ×ˢ Fintype.piFinset fun _ : Fin 3 => tySet p.D).card *
        cQ p0 θ (256 * cE3 (A₃ + 1) A₃ (kD C0 (A₃ + 1 + (A₃ + 2)))) (cPl C p.dm p.H) Cp (bx A).toNat Dd) *
          ((mur (cellLeft L Rt) (L.scale Rt.1)) Set.univ).toReal +
      ∑ I ∈ T.image (gco L Rt), ((mur (cellLeft L Rt) (L.scale Rt.1)) (cS (cellLeft L Rt) (L.scale Rt.1) I.1 I.2)).toReal *
        (((univ.filter fun g => 𝔦.Ac g I.1 I.2).card : ℝ) *
          Er3 A₃ p.I₀ (kD C0 (A₃ + 1 + (A₃ + 2))) p.U p.ε (p.Cf / 2 ^ p.n₀ + p.pr / 2) p.Cf τ Sb (aMx p b A₁ A₂) b.Bβ
            (hup (1 / 8192) p.J).card p.D + 0)) := by
  obtain ⟨C, Cres, hC, hCr, HP⟩ := core3_data
  refine ⟨C, Cres, hC, hCr, ?_⟩
  intro d' Prim L Rt 𝒢 _ _ 𝔦 p X nB S H 𝔩 b hL hcr fo hfo τ hτ o E Dd A₃ Cp θ η A₁ A₂ A Sb HT hCp hNT hθ hθ1 hη hBβ hAA hSb0 hSA hZ hV V P hB hVm hVf
    hsd hSb T hT hE c0 C0 hc0 hC0 wt hw
  obtain ⟨k1, k2, k3, k4, R, k5⟩ := lat_ker hT hE hc0 hC0 hw (A₃ + 1 + (A₃ + 2))
  have h1 := HP H hL hcr hfo hτ o (cut1_ok H fo τ hVm hVf) HT hsd hCp hNT hθ hθ1 hη (kD_nonneg hC0 (A₃ + 1 + (A₃ + 2))) hBβ hAA hSb0 hSA hSb
    hZ hV (T.image (gco L Rt)) (fun q => wt (cel L Rt q.1 q.2)) k1 k2 k3 k4 k5
  refine cells_conv hT (fun s hs c hc hI => ?_) h1 hη.le
  rw [gsm_cel _ hs hc]
  exact sum_congr rfl fun g hg => one_form H hc0 (hw _ hI) (mem_filter.1 hg).2 o hB

end Lattice

end

end TrilinearHilbert.Manuscript.Core

/-!
# The full complements, and the third basic side

"Replacing `B_c, B_d` by the full `Y_c, Y_d` makes errors with a third basic side.  The full complementary pair then has norm at most `η`, by the base
construction."

* `ok_l2`, `mem_ico`, `ind_ok2`, `s1_nrm`, `s1_half`, `s1_ae` — normalized sizes on a cell;
* `fm_FF` — the form with the pair in the roles 2 and 3; **`pair_fm`** — a small pair of the base construction is small for all inputs of the other roles;
* `rfr` — the rolling difference of a high argument, zero in the low ones; **`full_eq`** — the full argument is the basic one plus `rfr`;
* `bF`, `uF`, `yF` — the basic argument, the third side and the full argument on a lattice cell; **`full_pair`** — the pair estimate for the full ones;
* `bF_sup`, `yF_sup` — their sizes;
* **`rfr_sum`**, `uF_bus` — the square budget of the third side is `K |Q|`; it is the same for all groups, hence a shared budget.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero (LV Ro rol rol_meas dlL dlL_meas dlL_bound Lists lst)
open VonNeumann (nrm Admissible)
open Decomposition (ν0)
open LocalFit (FF FF_prod Opp L2 cls cls_norm ca cr cr_pos CC cf phys phys_meas phys_mem ColB form_eq_FF diff_two)
open Bands (Bar ncl ncl_nonneg ncl_scale inv_smul_self bar_two split_high fit_phys_col hco)
open ShortBlock (cell_meas cell_vol half_sq)
open Side (Cu)
open Sec7 (emt glu glu_on glu_mem)
open Near (Ok2 ok2_of s1 s1_eq fm fm_le ro cel dpt cell_bud ph ph_ok)
open Sec10 (SegSet wo dw wo_length wo_app iv_wo ca_wo cr_wo DK)
open scoped Classical ENNReal

noncomputable section

/-! ### Normalized sizes on a cell -/

/-- A square integrable function is square integrable on every cell. -/
theorem ok_l2 {a : ℝ → ℂ} (ha : Ok2 a) {r : ℝ} (hr : 0 < r) (A : ℝ) : L2 A r a := by
  refine ⟨ha.1, ?_⟩
  have h1 := Sec7.nrm_mem hr.ne' A (ha.memLp.toLp a)
  have h2 : nrm A r (ha.memLp.toLp a : ℝ → ℂ) =ᵐ[ν0] nrm A r a :=
    Sec7.ae_resc hr.ne' A (p := fun x => (ha.memLp.toLp a : ℝ → ℂ) x = a x) ha.memLp.coeFn_toLp
  exact (memLp_congr_ae h2).1 h1

/-- Square integrability on an interval, from the normalized function. -/
theorem mem_ico {A s : ℝ} (hs : 0 < s) {f : ℝ → ℂ} (mf : Measurable f) (h : MemLp (nrm A s f) 2 ν0) :
    MemLp f 2 ((volume : Measure ℝ).restrict (Set.Ico A (A + s))) := by
  have h1 := memLp_iff.1 h
  rw [Sec10.nrm_local A hs mf 2] at h1
  have h3 : MemLp f 2 ((ENNReal.ofReal s)⁻¹ • (volume : Measure ℝ).restrict (Set.Ico A (A + s))) := memLp_iff.2 h1
  refine MemLp.of_measure_le_smul (c := ENNReal.ofReal s) ENNReal.ofReal_ne_top (le_of_eq ?_) h3
  rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, one_smul]

variable {L : GridLattice} {I : GridCell}

/-- A function cut to a cell. -/
theorem ind_ok2 {h : ℝ → ℂ} (mh : Measurable h) (m2 : MemLp h 2 ((volume : Measure ℝ).restrict (cellInterval L I))) :
    Ok2 ((cellInterval L I).indicator h) :=
  ok2_of (mh.indicator (cell_meas L I)) ((memLp_indicator_iff_restrict (cell_meas L I).nullMeasurableSet).2 m2)

/-- The squared normalized size on a lattice cell. -/
theorem s1_nrm {f : ℝ → ℂ} (hf : Measurable f) (I : GridCell) : eLpNorm (nrm (cellLeft L I) (L.scale I.1) f) 2 ν0 ^ 2 = s1 L f I := by
  rw [Sec10.nrm_local (cellLeft L I) (L.scale_pos I.1) hf 2,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofNat, half_sq,
    lintegral_smul_measure, smul_eq_mul, s1_eq, ENNReal.div_eq_inv_mul]
  exact congrArg (fun z : ℝ≥0∞ => (ENNReal.ofReal (L.scale I.1))⁻¹ * z) (lintegral_congr fun y => ENNReal.rpow_two _)

theorem s1_half {f : ℝ → ℂ} (hf : Ok2 f) (I : GridCell) : s1 L f I ^ (1 / 2 : ℝ) = ENNReal.ofReal (ncl (cellLeft L I) (L.scale I.1) f) := by
  have h1 : eLpNorm (nrm (cellLeft L I) (L.scale I.1) f) 2 ν0 = ENNReal.ofReal (ncl (cellLeft L I) (L.scale I.1) f) :=
    cls_norm (ok_l2 hf (L.scale_pos I.1) _).2
  rw [← s1_nrm hf.1 I, h1, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- The size on a cell depends only on the values on the cell. -/
theorem s1_ae {f h : ℝ → ℂ} (e : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ cellInterval L I → f y = h y) : s1 L f I = s1 L h I := by
  rw [s1_eq, s1_eq]
  refine congrArg (fun z : ℝ≥0∞ => z / ENNReal.ofReal (L.scale I.1)) (lintegral_congr_ae ?_)
  filter_upwards [(ae_restrict_iff' (cell_meas L I)).2 e] with y hy
  rw [hy]

/-- A size from the normalized norm. -/
theorem s1_two {f : ℝ → ℂ} (hf : Measurable f) (h : eLpNorm (nrm (cellLeft L I) (L.scale I.1) f) 2 ν0 ≤ 2) : s1 L f I ≤ 4 := by
  rw [← s1_nrm hf I]
  refine (pow_le_pow_left₀ zero_le h 2).trans (le_of_eq ?_)
  norm_num

/-! ### Small pairs -/

/-- Rescaling of the last two inputs. -/
theorem FF_scale (r : ℝ) (w : ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin 4)) (P Q u v : ℝ → ℂ) (s t : ℂ) :
    FF r w σ P Q (fun y => s * u y) (fun y => t * v y) = s * t * FF r w σ P Q u v := by
  rw [FF_prod, FF_prod, mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show w x z * (P (x + ((σ 0 : ℕ) : ℝ) * z) * Q (x + ((σ 1 : ℕ) : ℝ) * z) *
      (s * u (x + ((σ 2 : ℕ) : ℝ) * z)) * (t * v (x + ((σ 3 : ℕ) : ℝ) * z))) =
    s * t * (w x z * (P (x + ((σ 0 : ℕ) : ℝ) * z) * Q (x + ((σ 1 : ℕ) : ℝ) * z) *
      u (x + ((σ 2 : ℕ) : ℝ) * z) * v (x + ((σ 3 : ℕ) : ℝ) * z)))
  ring

/-- The exchange of the two pairs of roles. -/
def r22 : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

theorem r22_0 : r22 0 = 2 := by decide
theorem r22_1 : r22 1 = 3 := by decide
theorem r22_2 : r22 2 = 0 := by decide
theorem r22_3 : r22 3 = 1 := by decide

/-- **The form with the pair in front.** -/
theorem fm_FF (r : ℝ) (W : ℝ → ℝ → ℂ) (e : Equiv.Perm (Fin 4)) (a b c x : ℝ → ℂ) :
    fm r W e a b c x = FF r W (r22.trans e.symm) c x a b := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin 4), τ = r22.trans e.symm := ⟨_, rfl⟩
  have t : ∀ k, e (τ k) = r22 k := fun k => by
    rw [hτ]
    exact e.apply_symm_apply (r22 k)
  have h : LocalForm.HI r W (fun k => ro a b c x (e k)) =
      FF r W τ (ro a b c x (e (τ 0))) (ro a b c x (e (τ 1))) (ro a b c x (e (τ 2))) (ro a b c x (e (τ 3))) :=
    form_eq_FF r W τ fun k => ro a b c x (e k)
  rw [t, t, t, t, r22_0, r22_1, r22_2, r22_3, HI_eq_fourLinear] at h
  rw [← hτ]
  exact h

/-- **A small pair is small for all inputs in the other two roles.** -/
theorem pair_fm {D₀ : ℝ} {W : ℝ → ℝ → ℂ} (hw : Admissible (cellLeft L I) (L.scale I.1) D₀ W) (e : Equiv.Perm (Fin 4)) {a b c x : ℝ → ℂ}
    (ha : Ok2 a) (hb : Ok2 b) (hc : Ok2 c) (hx : Ok2 x) {η : ℝ} (h : ∀ g₁ g₂ : ℝ → ℂ, Opp (cellLeft L I) (L.scale I.1) D₀ W g₁ g₂ →
      ∀ τ : Equiv.Perm (Fin 4), ‖FF (L.scale I.1) W τ c x g₁ g₂‖ ≤ η) :
    ‖fm (L.scale I.1) W e a b c x‖ₑ ≤ ENNReal.ofReal η * (s1 L a I ^ (1 / 2 : ℝ) * s1 L b I ^ (1 / 2 : ℝ)) := by
  have hr := L.scale_pos I.1
  have la := ok_l2 ha hr (cellLeft L I)
  have lb := ok_l2 hb hr (cellLeft L I)
  have ea := s1_half (L := L) ha I
  have eb := s1_half (L := L) hb I
  obtain ⟨α, hα⟩ : ∃ α, α = ncl (cellLeft L I) (L.scale I.1) a := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ncl (cellLeft L I) (L.scale I.1) b := ⟨_, rfl⟩
  have α0 : 0 ≤ α := by
    rw [hα]
    exact ncl_nonneg _ _ _
  have β0 : 0 ≤ β := by
    rw [hβ]
    exact ncl_nonneg _ _ _
  rw [← hα] at ea
  rw [← hβ] at eb
  rw [ea, eb]
  have zero : α = 0 ∨ β = 0 → fm (L.scale I.1) W e a b c x = 0 := by
    intro h0
    have k := fm_le hw e ha hb hc hx
    have k2 : ENNReal.ofReal α * ENNReal.ofReal β = 0 := by
      rcases h0 with h0 | h0
      · rw [h0, ENNReal.ofReal_zero, zero_mul]
      · rw [h0, ENNReal.ofReal_zero, mul_zero]
    rw [ea, eb, k2, zero_mul, mul_zero] at k
    exact enorm_eq_zero.1 (nonpos_iff_eq_zero.1 k)
  rcases eq_or_lt_of_le α0 with h1 | h1
  · rw [zero (Or.inl h1.symm), enorm_zero]
    exact zero_le
  rcases eq_or_lt_of_le β0 with h2 | h2
  · rw [zero (Or.inr h2.symm), enorm_zero]
    exact zero_le
  have opp : Opp (cellLeft L I) (L.scale I.1) D₀ W (fun y => ((α⁻¹ : ℝ) : ℂ) * a y) (fun y => ((β⁻¹ : ℝ) : ℂ) * b y) :=
    { hr := hr
      hw := hw
      mu := measurable_const.mul ha.1
      mv := measurable_const.mul hb.1
      nu := ncl_scale la h1 (le_of_eq hα.symm)
      nv := ncl_scale lb h2 (le_of_eq hβ.symm) }
  have k := h _ _ opp (r22.trans e.symm)
  obtain ⟨F, hF⟩ : ∃ F : ℂ, F = FF (L.scale I.1) W (r22.trans e.symm) c x (fun y => ((α⁻¹ : ℝ) : ℂ) * a y) (fun y => ((β⁻¹ : ℝ) : ℂ) * b y) :=
    ⟨_, rfl⟩
  have e2 : FF (L.scale I.1) W (r22.trans e.symm) c x (fun y => (α : ℂ) * (((α⁻¹ : ℝ) : ℂ) * a y)) (fun y => (β : ℂ) * (((β⁻¹ : ℝ) : ℂ) * b y)) =
      (α : ℂ) * (β : ℂ) * F := by
    rw [hF]
    exact FF_scale (L.scale I.1) W (r22.trans e.symm) c x (fun y => ((α⁻¹ : ℝ) : ℂ) * a y) (fun y => ((β⁻¹ : ℝ) : ℂ) * b y) α β
  rw [inv_smul_self h1 a, inv_smul_self h2 b] at e2
  rw [← hF] at k
  have n1 : ‖(α : ℂ) * (β : ℂ) * F‖ = α * β * ‖F‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg α0, Real.norm_of_nonneg β0]
  have n2 : α * β * ‖F‖ ≤ η * (α * β) := by
    rw [mul_comm η]
    exact mul_le_mul_of_nonneg_left k (mul_nonneg α0 β0)
  rw [fm_FF, e2, ← ofReal_norm, n1]
  refine (ENNReal.ofReal_le_ofReal n2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul' (mul_nonneg α0 β0), ENNReal.ofReal_mul α0]

/-! ### The full arguments of a segment -/

section Segment

/-- **The rolling difference of an argument**: of the two high arguments, and zero for the low ones. -/
def rfr (a r : ℝ) (f : Fin 4 → ℝ → ℂ) (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (i : Fin 4) (v : List Bool) : ℝ → ℂ :=
  if i = 2 then rol a r (f 2) L₂ K v else if i = 3 then rol a r (f 3) L₃ K v else fun _ => 0

section Values

variable (a r : ℝ) (f : Fin 4 → ℝ → ℂ) (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (v : List Bool)

theorem rfr_2 : rfr a r f L₂ L₃ K 2 v = rol a r (f 2) L₂ K v := if_pos rfl

theorem rfr_3 : rfr a r f L₂ L₃ K 3 v = rol a r (f 3) L₃ K v := by
  unfold rfr
  rw [if_neg (by decide : ¬(3 : Fin 4) = 2), if_pos rfl]

theorem rfr_low {i : Fin 4} (h2 : i ≠ 2) (h3 : i ≠ 3) : rfr a r f L₂ L₃ K i v = fun _ => 0 := by
  unfold rfr
  rw [if_neg h2, if_neg h3]

end Values

variable {c0 C0 qe Λ η : ℝ} {g K N : ℕ} {V Q : GridCell} {S₀ : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)}
  {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)}
  {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)}

/-- **The full argument is the basic one plus the rolling difference**, on the cell. -/
theorem full_eq (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (i : Fin 4) {v : List Bool} (hv : v ∈ G) {y : ℝ}
    (hy : y ∈ CC (cellLeft L V) (L.scale V.1) v) : Y i v y = Bar G (cellLeft L V) (L.scale V.1) (f i) (M i) (M' i) v y +
      rfr (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v y := by
  obtain ⟨h0, h1, h2, h3⟩ := hs.args v hv y hy
  have hr := L.scale_pos V.1
  match i with
  | 0 =>
    rw [h0, rfr_low _ _ f L₂ L₃ K v (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3)]
    exact (add_zero _).symm
  | 1 =>
    rw [h1, rfr_low _ _ f L₂ L₃ K v (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
    exact (add_zero _).symm
  | 2 =>
    rw [h2, rfr_2, hs.data.e₂]
    exact split_high hr hv hy
  | 3 =>
    rw [h3, rfr_3, hs.data.e₃]
    exact split_high hr hv hy

/-- The rolling differences are measurable and bounded. -/
theorem rfr_bd (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (i : Fin 4) (v : List Bool) :
    Measurable (rfr (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v) ∧ ∃ C : ℝ, ∀ y, ‖rfr (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v y‖ ≤ C := by
  have hB : (1 : ℝ) ≤ Real.exp K := Real.one_le_exp (Nat.cast_nonneg K)
  have key : ∀ {h : ℝ → ℂ} {L' : Bool → List Bool → List (ℝ → ℂ)} {Q' : ℕ}, Lists L' (Real.exp K) Q' →
      Measurable (rol (cellLeft L V) (L.scale V.1) h L' K v) ∧ ∃ C : ℝ, ∀ y, ‖rol (cellLeft L V) (L.scale V.1) h L' K v y‖ ≤ C := by
    intro h L' Q' hL
    obtain ⟨C, hC⟩ := dlL_bound (a := cellLeft L V) (r := L.scale V.1) (f := h) hL hB K v
    obtain ⟨C', hC'⟩ := dlL_bound (a := cellLeft L V) (r := L.scale V.1) (f := h) hL hB 0 v
    exact ⟨rol_meas hL v, C + C', fun y => (norm_sub_le _ _).trans (add_le_add (hC y) (hC' y))⟩
  by_cases h2 : i = 2
  · rw [h2, rfr_2]
    exact key hs.data.h₂
  · by_cases h3 : i = 3
    · rw [h3, rfr_3]
      exact key hs.data.h₃
    · rw [rfr_low _ _ f L₂ L₃ K v h2 h3]
      exact ⟨measurable_const, 0, fun y => le_of_eq norm_zero⟩

/-- The columns of a basic argument. -/
theorem bar_col (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (i : Fin 4) (v : List Bool) :
    ∀ ψ ∈ M i v ++ M' i v, ψ ∈ ColB (Real.exp K) := fun ψ hψ =>
  (List.mem_append.1 hψ).elim (hs.data.bdd i v ψ) (hs.data.bdd' i v ψ)

variable (L V f G M M') in
/-- **The basic argument on a lattice cell.** -/
def bF (i : Fin 4) (I : GridCell) : ℝ → ℂ :=
  (cellInterval L I).indicator (Bar G (cellLeft L V) (L.scale V.1) (f i) (M i) (M' i) (wo L V I))

/-- **The third side on a lattice cell.** -/
def uF (L : GridLattice) (V : GridCell) (f : Fin 4 → ℝ → ℂ) (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (i : Fin 4) (I : GridCell) : ℝ → ℂ := (cellInterval L I).indicator (rfr (cellLeft L V) (L.scale V.1) f L₂ L₃ K i (wo L V I))

/-- **The full argument on a lattice cell.** -/
def yF (L : GridLattice) (V : GridCell) (f : Fin 4 → ℝ → ℂ) (G : Set (List Bool)) (M M' : Fin 4 → List Bool → List (ℝ → ℂ))
    (L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)) (K : ℕ) (i : Fin 4) (I : GridCell) : ℝ → ℂ := fun y => bF L V f G M M' i I y + uF L V f L₂ L₃ K i I y

theorem bF_ok (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (i : Fin 4) (I : GridCell) : Ok2 (bF L V f G M M' i I) := by
  have hc := bar_col hs i (wo L V I)
  have h1 : Measurable (Bar G (cellLeft L V) (L.scale V.1) (f i) (M i) (M' i) (wo L V I)) := phys_meas (fun ψ hψ => (hc ψ hψ).1) _
  exact ind_ok2 h1 (mem_ico (L.scale_pos I.1) h1 (phys_mem hc _ _ _))

theorem uF_ok (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (i : Fin 4) (I : GridCell) : Ok2 (uF L V f L₂ L₃ K i I) := by
  obtain ⟨h1, C, hC⟩ := rfr_bd hs i (wo L V I)
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (cellInterval L I)) := ⟨by
    rw [Measure.restrict_apply_univ, cell_vol]
    exact ENNReal.ofReal_lt_top⟩
  exact ind_ok2 h1 (MemLp.of_bound h1.aestronglyMeasurable C (ae_of_all _ hC))

theorem yF_ok (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (i : Fin 4) (I : GridCell) :
    Ok2 (yF L V f G M M' L₂ L₃ K i I) :=
  ok2_of ((bF_ok hs i I).1.add (uF_ok hs i I).1) ((bF_ok hs i I).memLp.add (uF_ok hs i I).memLp)

/-- The basic argument is the full one minus the third side. -/
theorem bF_eq (i : Fin 4) (I : GridCell) (y : ℝ) : bF L V f G M M' i I y = yF L V f G M M' L₂ L₃ K i I y - uF L V f L₂ L₃ K i I y :=
  (add_sub_cancel_right _ _).symm

/-- On a cell of the segment the full argument is that of the base construction. -/
theorem yF_eq (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (i : Fin 4) {I : GridCell} (hI : I ∈ S₀) {y : ℝ} (hy : y ∈ cellInterval L I) :
    yF L V f G M M' L₂ L₃ K i I y = Y i (wo L V I) y := by
  have hy' : y ∈ CC (cellLeft L V) (L.scale V.1) (wo L V I) := by
    rw [iv_wo (hs.below I hI)]
    exact hy
  rw [full_eq hs i (hs.word I hI) hy']
  show (cellInterval L I).indicator _ y + (cellInterval L I).indicator _ y = _
  rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]

/-- **The pair estimate for the full arguments**, with arbitrary inputs in the other two roles. -/
theorem full_pair (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) {I : GridCell} (hI : I ∈ S₀)
    (e : Equiv.Perm (Fin 4)) {a b : ℝ → ℂ} (ha : Ok2 a) (hb : Ok2 b) {i j : Fin 4} (hij : i ≠ j) :
    ‖fm (L.scale I.1) (w I) e a b (yF L V f G M M' L₂ L₃ K i I) (yF L V f G M M' L₂ L₃ K j I)‖ₑ ≤
      ENNReal.ofReal η * (s1 L a I ^ (1 / 2 : ℝ) * s1 L b I ^ (1 / 2 : ℝ)) := by
  refine pair_fm (Sec10.adm_cell hc0 hC0 (hs.adm I hI)) e ha hb (yF_ok hs i I) (yF_ok hs j I) fun g₁ g₂ hg τ => ?_
  have hsub := hs.below I hI
  have k := hs.pair (wo L V I) (hs.word I hI) (ker := w I) (g₁ := g₁) (g₂ := g₂) (by
    rw [ca_wo hsub, cr_wo hsub]
    exact hg) τ i j hij
  rw [cr_wo hsub] at k
  have e1 : FF (L.scale I.1) (w I) τ (yF L V f G M M' L₂ L₃ K i I) (yF L V f G M M' L₂ L₃ K j I) g₁ g₂ =
      FF (L.scale I.1) (w I) τ (Y i (wo L V I)) (Y j (wo L V I)) g₁ g₂ :=
    Bands.FF_congr (Sec10.SK_cell hC0 (hs.adm I hI)) (L.scale_pos I.1) hc0 τ (fun y hy => yF_eq hs i hI hy) (fun y hy => yF_eq hs j hI hy)
      (fun _ _ => rfl) fun _ _ => rfl
  rw [e1]
  exact k

/-- **The size of the basic argument.** -/
theorem bF_sup (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (i : Fin 4) {I : GridCell} (hI : I ∈ S₀) :
    s1 L (bF L V f G M M' i I) I ≤ 4 := by
  have hsub := hs.below I hI
  have hv := hs.word I hI
  have hc := bar_col hs i (wo L V I)
  have h1 : Measurable (Bar G (cellLeft L V) (L.scale V.1) (f i) (M i) (M' i) (wo L V I)) := phys_meas (fun ψ hψ => (hc ψ hψ).1) _
  have h2 : eLpNorm (nrm (ca (cellLeft L V) (L.scale V.1) (wo L V I)) (cr (L.scale V.1) (wo L V I))
      (Bar G (cellLeft L V) (L.scale V.1) (f i) (M i) (M' i) (wo L V I))) 2 ν0 ≤ 2 :=
    bar_two hv (hs.data.two i _ hv) (hs.data.bdd i _) (hs.data.bdd' i _)
  rw [ca_wo hsub, cr_wo hsub] at h2
  have h3 : s1 L (bF L V f G M M' i I) I = s1 L (Bar G (cellLeft L V) (L.scale V.1) (f i) (M i) (M' i) (wo L V I)) I :=
    s1_loc L fun y hy => Set.indicator_of_mem hy _
  rw [h3]
  exact s1_two h1 h2

/-- **The size of the full argument.** -/
theorem yF_sup (hs : SegSet c0 C0 qe g K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (i : Fin 4) {I : GridCell} (hI : I ∈ S₀) :
    s1 L (yF L V f G M M' L₂ L₃ K i I) I ≤ 4 := by
  have hsub := hs.below I hI
  have hv := hs.word I hI
  by_cases h23 : i ≠ 2 ∧ i ≠ 3
  · have h1 : s1 L (yF L V f G M M' L₂ L₃ K i I) I = s1 L (bF L V f G M M' i I) I := s1_loc L fun y hy => by
      show bF L V f G M M' i I y + (cellInterval L I).indicator (rfr (cellLeft L V) (L.scale V.1) f L₂ L₃ K i (wo L V I)) y = _
      rw [rfr_low _ _ f L₂ L₃ K _ h23.1 h23.2, Set.indicator_of_mem hy, add_zero]
    rw [h1]
    exact bF_sup hs i hI
  · -- the high arguments
    have key : ∀ {h : ℝ → ℂ} {L' : Bool → List Bool → List (ℝ → ℂ)} {Q' : ℕ}, Lists L' (Real.exp K) Q' →
        eLpNorm (LocalFit.nw (cellLeft L V) (L.scale V.1) (wo L V I) h) 2 ν0 ≤ 1 →
        eLpNorm (LocalFit.nw (cellLeft L V) (L.scale V.1) (wo L V I) (dlL (cellLeft L V) (L.scale V.1) h L' K (wo L V I))) 2 ν0 ≤ 1 →
        (∀ y ∈ cellInterval L I, yF L V f G M M' L₂ L₃ K i I y = dlL (cellLeft L V) (L.scale V.1) h L' K (wo L V I) y -
          phys (M' i (wo L V I)) (cf (cellLeft L V) (L.scale V.1) h (wo L V I) (M' i (wo L V I))) y) → s1 L (yF L V f G M M' L₂ L₃ K i I) I ≤ 4 := by
      intro h L' Q' hL k1 k2 k3
      rw [s1_loc L k3]
      have m1 : Measurable fun y => dlL (cellLeft L V) (L.scale V.1) h L' K (wo L V I) y -
          phys (M' i (wo L V I)) (cf (cellLeft L V) (L.scale V.1) h (wo L V I) (M' i (wo L V I))) y :=
        (dlL_meas hL.meas _).sub (phys_meas (fun ψ hψ => (hs.data.bdd' i _ ψ hψ).1) _)
      refine s1_two m1 ?_
      have k4 := diff_two (a := ca (cellLeft L V) (L.scale V.1) (wo L V I)) (r := cr (L.scale V.1) (wo L V I)) k2
        (fit_phys_col k1 (hs.data.bdd' i (wo L V I)))
      rw [ca_wo hsub, cr_wo hsub] at k4
      exact k4
    have hY : ∀ y ∈ cellInterval L I, yF L V f G M M' L₂ L₃ K i I y = Y i (wo L V I) y := fun y hy => yF_eq hs i hI hy
    have hCC : ∀ y ∈ cellInterval L I, y ∈ CC (cellLeft L V) (L.scale V.1) (wo L V I) := fun y hy => by
      rw [iv_wo hsub]
      exact hy
    by_cases h2 : i = 2
    · subst h2
      exact key hs.data.h₂ (hs.data.two 2 _ hv) (hs.data.d₂ _ hv) fun y hy => (hY y hy).trans (hs.args _ hv y (hCC y hy)).2.2.1
    · have h3 : i = 3 := by
        by_contra h3
        exact h23 ⟨h2, h3⟩
      subst h3
      exact key hs.data.h₃ (hs.data.two 3 _ hv) (hs.data.d₃ _ hv) fun y hy => (hY y hy).trans (hs.args _ hv y (hCC y hy)).2.2.2

end Segment

/-! ### The budget of the third side -/

section Budget

variable {c0 C0 qe Λ η : ℝ} {K N : ℕ} {V Q : GridCell} {S₀ : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)}
  {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)} {M M' : Fin 4 → List Bool → List (ℝ → ℂ)}
  {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)}

/-- **The rolling square estimate on lattice cells of an attempt**: "a third basic side". -/
theorem rfr_sum (hs : SegSet c0 C0 qe 5 K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (hQ : cellInterval L Q ⊆ cellInterval L V) (hG : wo L V Q ∈ G)
    (i : Fin 4) (T : Finset GridCell) (hT : ∀ I ∈ T, cellInterval L I ⊆ cellInterval L Q) :
    ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * s1 L (uF L V f L₂ L₃ K i I) I ≤ ENNReal.ofReal (K * L.scale Q.1) := by
  have hr := L.scale_pos Q.1
  -- one rolling role
  have key : ∀ p : Fin 3, Sec10.rl p i → (∀ v, rfr (cellLeft L V) (L.scale V.1) f L₂ L₃ K i v =
      Sec10.arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i v) →
      ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * s1 L (uF L V f L₂ L₃ K i I) I ≤ ENNReal.ofReal (K * L.scale Q.1) := by
    intro p hp hv
    obtain ⟨v, hvd⟩ : ∃ v : List Bool → ℝ → ℂ, v = fun u => Sec10.arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p i (u ++ wo L V Q) := ⟨_, rfl⟩
    have hvm : ∀ u, MemLp (v u) 2 ((volume : Measure ℝ).restrict (Ro (cellLeft L Q) (L.scale Q.1))) := fun u => by
      rw [hvd]
      exact Sec7.roll_mem hs hp _ _ _
    obtain ⟨F, hF⟩ : ∃ F : ℕ → LV 0 (cellLeft L Q) (L.scale Q.1), F = fun (s : ℕ) =>
      emt 0 (cellLeft L Q) (L.scale Q.1) (glu (cellLeft L Q) (L.scale Q.1) s v) := ⟨_, rfl⟩
    have h1 : ∀ I ∈ T, s1 L (uF L V f L₂ L₃ K i I) I = s1 L (ph (F (dw Q I))) I := by
      intro I hI
      refine s1_ae ?_
      filter_upwards [ph_emt (d := 0) (glu_mem hr (dw Q I) hvm)] with y hy hyI
      have hyR : y ∈ Ro (cellLeft L Q) (L.scale Q.1) := hT I hI hyI
      have hyC : y ∈ CC (cellLeft L Q) (L.scale Q.1) (wo L Q I) := by
        rw [iv_wo (hT I hI)]
        exact hyI
      have h2 := glu_on hr v hyC
      rw [wo_length] at h2
      have h3 : v (wo L Q I) y = rfr (cellLeft L V) (L.scale V.1) f L₂ L₃ K i (wo L V I) y := by
        rw [hvd, hv, wo_app hQ (hT I hI)]
      rw [hF]
      show (cellInterval L I).indicator (rfr (cellLeft L V) (L.scale V.1) f L₂ L₃ K i (wo L V I)) y =
        ph (emt 0 (cellLeft L Q) (L.scale Q.1) (glu (cellLeft L Q) (L.scale Q.1) (dw Q I) v)) y
      rw [Set.indicator_of_mem hyI, hy hyR, h2, h3]
    have h4 : ∑ s ∈ T.image (dw Q), ‖Cu 0 (cellLeft L Q) (L.scale Q.1) s Set.univ (F s)‖ ^ 2 ≤ K * L.scale Q.1 := by
      rw [hF, hvd]
      exact att_roll hs hp hQ hG (T.image (dw Q)) (fun _ => Set.univ) 0
    have hm : ∀ I ∈ T, dw Q I ∈ T.image (dw Q) := fun I hI => mem_image_of_mem _ hI
    have h8 : ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * s1 L (uF L V f L₂ L₃ K i I) I =
        ∑ I ∈ T, ENNReal.ofReal (L.scale I.1) * s1 L (ph (F (dw Q I))) I := sum_congr rfl fun I hI => by rw [h1 I hI]
    rw [h8]
    refine (le_of_eq (sum_fiberwise_of_maps_to hm fun I => ENNReal.ofReal (L.scale I.1) * s1 L (ph (F (dw Q I))) I).symm).trans ?_
    refine le_trans (sum_le_sum fun s _ => ?_) ((le_of_eq (ENNReal.ofReal_sum_of_nonneg fun s _ => sq_nonneg _).symm).trans
      (ENNReal.ofReal_le_ofReal h4))
    have h5 : ∑ I ∈ T.filter (fun I => dw Q I = s), ENNReal.ofReal (L.scale I.1) * s1 L (ph (F (dw Q I))) I =
        ∑ I ∈ T.filter (fun I => dw Q I = s), ENNReal.ofReal (L.scale I.1) * s1 L (ph (F s)) I :=
      sum_congr rfl fun I hI => by rw [(mem_filter.1 hI).2]
    rw [h5]
    refine cell_bud s Set.univ (T.filter fun I => dw Q I = s) (fun I hI => ?_) (F s)
    obtain ⟨hI1, hI2⟩ := mem_filter.1 hI
    have h6 := cel_of (L := L) (Rt := Q) I (Sec10.depth_le (hT I hI1)) (left_mem L I)
    have h7 : dpt Q I = s := hI2
    rw [h7] at h6
    exact ⟨_, Set.mem_univ _, h6⟩
  by_cases h2 : i = 2
  · have hp : Sec10.rl 1 i := Or.inl ⟨h2, rfl⟩
    refine key 1 hp fun v => ?_
    rcases arg_roll (L := L) (V := V) (f := f) (G := G) (M := M) (M' := M') (L₂ := L₂) (L₃ := L₃) (K := K) hp v with ⟨h, h3⟩ | ⟨h, _⟩
    · rw [h3, h, rfr_2]
    · rw [h2] at h
      exact absurd h (by decide)
  · by_cases h3 : i = 3
    · have hp : Sec10.rl 2 i := Or.inr ⟨h3, rfl⟩
      refine key 2 hp fun v => ?_
      rcases arg_roll (L := L) (V := V) (f := f) (G := G) (M := M) (M' := M') (L₂ := L₂) (L₃ := L₃) (K := K) hp v with ⟨h, _⟩ | ⟨h, h4⟩
      · exact absurd h h2
      · rw [h4, h, rfr_3]
    · refine le_trans (le_of_eq (sum_eq_zero fun I _ => ?_)) zero_le
      have h4 : s1 L (uF L V f L₂ L₃ K i I) I = s1 L (fun y => (0 : ℂ) - 0) I := s1_loc L fun y hy => by
        show (cellInterval L I).indicator (rfr (cellLeft L V) (L.scale V.1) f L₂ L₃ K i (wo L V I)) y = 0 - 0
        rw [rfr_low _ _ f L₂ L₃ K _ h2 h3, Set.indicator_of_mem hy, sub_zero]
      have h5 : s1 L (fun _ : ℝ => (0 : ℂ) - 0) I = 0 := Near.s1_zero (f := fun _ => 0) (g := fun _ => 0) (ae_of_all _ fun _ => rfl)
      rw [h4, h5, mul_zero]

/-- **The third side has a shared budget**: it is the same function for all groups. -/
theorem uF_bus {𝒱 : Type*} [Fintype 𝒱] (hs : SegSet c0 C0 qe 5 K N Λ η L V S₀ w σ f Y G M M' L₂ L₃) (hQ : cellInterval L Q ⊆ cellInterval L V)
    (hG : wo L V Q ∈ G) (i : Fin 4) {U : 𝒱 → Finset GridCell} (hU : ∀ p, ∀ I ∈ U p, cellInterval L I ⊆ cellInterval L Q) :
    Near.Bus L Q U (fun _ I => s1 L (uF L V f L₂ L₃ K i I) I) (ENNReal.ofReal K) := by
  refine ⟨fun I => s1 L (uF L V f L₂ L₃ K i I) I, fun _ _ _ => le_rfl, ?_⟩
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
  refine rfr_sum hs hQ hG i _ fun I hI => ?_
  obtain ⟨p, _, h⟩ := mem_biUnion.1 hI
  exact hU p I h

end Budget

end

end TrilinearHilbert.Manuscript.Core

/-!
# The words of a leaf and its transfer steps

* `list_fin`, **`sum_exp`** — the double sum over the words of the two cleared slots, with the inner sums over the steps, as a sum of main terms and a sum of
  near-band terms over finite index sets;
* `cum_sub`, `slw_of`, `stp_cum`, `stp_flt` — the words of a leaf and of its steps: a possible ball filter in front of cumulative ones;
* `lsg_mem`, **`stp_ok`** — the words of the expansion and of the steps of a leaf satisfy these conditions, with lengths at most `lnn`;
* `hv`, **`hsT_words`** — a history with the filters of a group is a coupled average of words whose letters depend on the group;
* `msk_padS`, **`flt_help`** — the filters of the helper projections;
* `hsT_cell` — the local size of a history.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Catalog (act Nest band Trf Tg Dat Lab Leaf jj)
open Side (pf pf_nest pf_loc Tw Tw_apply Cu Cu_le)
open TagGraph (TagT)
open Sec7 (hsT hsT_le hsT_cu PA pθ pks pads_eq pθ_sum zw zw_length lt_length sbt stp_mem runS lsg lnn gd hG Grow msk prM)
open scoped Classical

noncomputable section

/-! ### Finite index sets -/

theorem list_fin {α : Type*} (l : List α) (f : α → ℂ) : (l.map f).sum = ∑ i : Fin l.length, f l[i.1] := (Fin.sum_univ_fun_getElem l f).symm

/-- **The expansion of a use over finite index sets.** -/
theorem sum_exp {α β : Type*} (lc ld : List α) (c : α → ℂ) (mn : α → α → ℂ) (st : α → α → List β) (nb : β → Fin 5 → ℂ) (w : Fin 5 → ℂ) :
    (lc.map fun q => (ld.map fun q' => c q * c q' * (mn q q' + ((st q q').map fun x => ∑ o, w o * nb x o).sum)).sum).sum =
      ∑ a : Fin lc.length × Fin ld.length, c lc[a.1.1] * c ld[a.2.1] * mn lc[a.1.1] ld[a.2.1] +
        ∑ j : (a : Fin lc.length × Fin ld.length) × (Fin (st lc[a.1.1] ld[a.2.1]).length × Fin 5),
          c lc[j.1.1.1] * c ld[j.1.2.1] * w j.2.2 * nb (st lc[j.1.1.1] ld[j.1.2.1])[j.2.1.1] j.2.2 := by
  have e1 : ∀ q q', c q * c q' * (mn q q' + ((st q q').map fun x => ∑ o, w o * nb x o).sum) =
      c q * c q' * mn q q' + ∑ z : Fin (st q q').length × Fin 5, c q * c q' * w z.2 * nb (st q q')[z.1.1] z.2 := by
    intro q q'
    rw [mul_add, list_fin]
    refine congrArg₂ (fun a b : ℂ => a + b) rfl ?_
    refine Eq.trans ?_ (Fintype.sum_prod_type fun z : Fin (st q q').length × Fin 5 => c q * c q' * w z.2 * nb (st q q')[z.1.1] z.2).symm
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun o _ => ?_
    ring
  calc (lc.map fun q => (ld.map fun q' => c q * c q' * (mn q q' + ((st q q').map fun x => ∑ o, w o * nb x o).sum)).sum).sum =
        ∑ i : Fin lc.length, ∑ i' : Fin ld.length, (c lc[i.1] * c ld[i'.1] * mn lc[i.1] ld[i'.1] +
          ∑ z : Fin (st lc[i.1] ld[i'.1]).length × Fin 5, c lc[i.1] * c ld[i'.1] * w z.2 * nb (st lc[i.1] ld[i'.1])[z.1.1] z.2) := by
        rw [list_fin]
        refine sum_congr rfl fun i _ => ?_
        rw [list_fin]
        exact sum_congr rfl fun i' _ => e1 _ _
    _ = ∑ a : Fin lc.length × Fin ld.length, (c lc[a.1.1] * c ld[a.2.1] * mn lc[a.1.1] ld[a.2.1] +
          ∑ z : Fin (st lc[a.1.1] ld[a.2.1]).length × Fin 5, c lc[a.1.1] * c ld[a.2.1] * w z.2 * nb (st lc[a.1.1] ld[a.2.1])[z.1.1] z.2) :=
        (Fintype.sum_prod_type fun a : Fin lc.length × Fin ld.length => c lc[a.1.1] * c ld[a.2.1] * mn lc[a.1.1] ld[a.2.1] +
          ∑ z : Fin (st lc[a.1.1] ld[a.2.1]).length × Fin 5, c lc[a.1.1] * c ld[a.2.1] * w z.2 * nb (st lc[a.1.1] ld[a.2.1])[z.1.1] z.2).symm
    _ = ∑ a : Fin lc.length × Fin ld.length, c lc[a.1.1] * c ld[a.2.1] * mn lc[a.1.1] ld[a.2.1] +
          ∑ a : Fin lc.length × Fin ld.length, ∑ z : Fin (st lc[a.1.1] ld[a.2.1]).length × Fin 5,
            c lc[a.1.1] * c ld[a.2.1] * w z.2 * nb (st lc[a.1.1] ld[a.2.1])[z.1.1] z.2 := sum_add_distrib
    _ = _ := by
        refine congrArg₂ (fun a b : ℂ => a + b) rfl ?_
        exact (Fintype.sum_sigma fun j : (a : Fin lc.length × Fin ld.length) × (Fin (st lc[a.1.1] ld[a.2.1]).length × Fin 5) =>
          c lc[j.1.1.1] * c ld[j.1.2.1] * w j.2.2 * nb (st lc[j.1.1.1] ld[j.1.2.1])[j.2.1.1] j.2.2).symm

/-! ### The words of a leaf -/

/-- The cumulative letters of a slot. -/
theorem cum_all (ws : List (ℕ × Bool)) : ∀ t ∈ ws.map fun q => (.cum q.1 : Tg Unit), IsC t := by
  intro t ht
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 ht
  exact trivial

theorem cum_sub {u cs : List (Tg Unit)} (h : u.Sublist cs) (hc : ∀ t ∈ cs, IsC t) : ∀ t ∈ u, IsC t := fun t ht => hc t (h.subset ht)

theorem slw_of {u cs : List (Tg Unit)} {j : ℕ} (hj : j < 4) (h : u.Sublist (.ball () j :: cs)) (hc : ∀ t ∈ cs, IsC t) : SlW u := by
  cases h with
  | cons _ h1 => exact Or.inl (cum_sub h1 hc)
  | cons_cons _ h1 => exact Or.inr ⟨j, hj, _, rfl, cum_sub h1 hc⟩

theorem stp_cum {t : Tg Unit} {u cs : List (Tg Unit)} {j : ℕ} (h : (t :: u).Sublist (.ball () j :: cs)) (hc : ∀ t ∈ cs, IsC t) : ∀ t ∈ u, IsC t :=
  cum_sub (Dat.sub_tail h) hc

theorem stp_flt {t : Tg Unit} {u cs : List (Tg Unit)} {j : ℕ} (hj : j < 4) (h : (t :: u).Sublist (.ball () j :: cs)) (hc : ∀ t ∈ cs, IsC t) :
    IsC t ∨ ∃ j < 4, t = .ball () j := by
  rcases List.mem_cons.1 (h.subset List.mem_cons_self) with h1 | h1
  · exact Or.inr ⟨j, hj, h1⟩
  · exact Or.inl (hc t h1)

/-- The words of the expansion of a slot. -/
theorem lsg_mem (lf : Leaf) (i : Fin 4) : ∀ q ∈ lsg lf i, ‖q.1‖ = 1 ∧ q.2.Sublist (.ball () (jj lf i) :: (lf.wd i).map fun q => .cum q.1) := by
  intro q hq
  obtain ⟨h1, h2⟩ := Trf.sgn_mem (Dat.lw lf () i) q hq
  rw [Dat.lw_fst lf () i] at h2
  exact ⟨h1, h2⟩

/-- **The steps of a leaf.**  In every step of the pair of words `q`, `q'` the remaining word of the outgoing slot has cumulative filters only, the outgoing
filter is a cumulative one or a ball, and the other slot has a possible ball in front of cumulative filters. -/
theorem stp_ok (lf : Leaf) (sl : Bool → Fin 4) (rk : Tg Unit → ℕ) {q q' : ℂ × List (Tg Unit)} (hq : q ∈ lsg lf (sl false)) (hq' : q' ∈ lsg lf (sl true)) :
    (∀ x ∈ (runS rk (lnn lf sl) q.2 q'.2 []).2, (∀ t ∈ x.w, IsC t) ∧ (IsC x.t ∨ ∃ j < 4, x.t = .ball () j) ∧ SlW x.u ∧
      x.w.length + 1 ≤ lnn lf sl ∧ x.u.length ≤ lnn lf sl ∧ x.h.length ≤ lnn lf sl) ∧ (runS rk (lnn lf sl) q.2 q'.2 []).1.length ≤ lnn lf sl := by
  obtain ⟨_, h1⟩ := lsg_mem lf (sl false) q hq
  obtain ⟨_, h2⟩ := lsg_mem lf (sl true) q' hq'
  have hj : ∀ s, jj lf (sl s) < 4 := fun s => Nat.lt_succ_of_le (Sec7.jj_le lf (sl s))
  have hc : ∀ s, ∀ t ∈ (lf.wd (sl s)).map fun q => (.cum q.1 : Tg Unit), IsC t := fun s => cum_all (lf.wd (sl s))
  have hl : ∀ s, (Dat.lw lf () (sl s)).length = (lf.wd (sl s)).length + 1 := fun s => by
    unfold Dat.lw
    rw [List.length_cons, List.length_map]
  have hln : lnn lf sl = (lf.wd (sl false)).length + 1 + ((lf.wd (sl true)).length + 1) := by
    unfold lnn
    rw [hl, hl]
  have l1 : q.2.length ≤ (lf.wd (sl false)).length + 1 := by
    have h3 := h1.length_le
    rwa [List.length_cons, List.length_map] at h3
  have l2 : q'.2.length ≤ (lf.wd (sl true)).length + 1 := by
    have h3 := h2.length_le
    rwa [List.length_cons, List.length_map] at h3
  obtain ⟨k1, k2⟩ := stp_mem rk (a := .ball () (jj lf (sl false)) :: (lf.wd (sl false)).map fun q => .cum q.1)
    (a' := .ball () (jj lf (sl true)) :: (lf.wd (sl true)).map fun q => .cum q.1) (m := lnn lf sl) (lnn lf sl) q.2 q'.2 [] h1 h2 (by
      rw [List.length_nil, hln]
      omega)
  refine ⟨fun x hx => ?_, k2⟩
  obtain ⟨a1, a2, a3⟩ := k1 x hx
  obtain ⟨s, t, u, v, h⟩ := x
  cases s with
  | false =>
    have b1 : (t :: u).Sublist (.ball () (jj lf (sl false)) :: (lf.wd (sl false)).map fun q => .cum q.1) := a1
    have b2 : v.Sublist (.ball () (jj lf (sl true)) :: (lf.wd (sl true)).map fun q => .cum q.1) := a2
    have c1 := b1.length_le
    have c2 := b2.length_le
    rw [List.length_cons, List.length_cons, List.length_map] at c1
    rw [List.length_cons, List.length_map] at c2
    have c3 : h.length < lnn lf sl := a3
    refine ⟨stp_cum b1 (hc false), stp_flt (hj false) b1 (hc false), slw_of (hj true) b2 (hc true), ?_, ?_, c3.le⟩
    · show u.length + 1 ≤ lnn lf sl
      omega
    · show v.length ≤ lnn lf sl
      omega
  | true =>
    have b1 : (t :: u).Sublist (.ball () (jj lf (sl true)) :: (lf.wd (sl true)).map fun q => .cum q.1) := a1
    have b2 : v.Sublist (.ball () (jj lf (sl false)) :: (lf.wd (sl false)).map fun q => .cum q.1) := a2
    have c1 := b1.length_le
    have c2 := b2.length_le
    rw [List.length_cons, List.length_cons, List.length_map] at c1
    rw [List.length_cons, List.length_map] at c2
    have c3 : h.length < lnn lf sl := a3
    refine ⟨stp_cum b1 (hc true), stp_flt (hj true) b1 (hc true), slw_of (hj false) b2 (hc false), ?_, ?_, c3.le⟩
    · show u.length + 1 ≤ lnn lf sl
      omega
    · show v.length ≤ lnn lf sl
      omega

/-! ### Histories with the filters of a group -/

variable {d : ℕ} {l w : ℝ} {𝒢₀ : Type*}

/-- The word of a choice of the pads, with the filters of the group `G`. -/
def hv (R : ℕ) (u : List (Tg Unit)) (G : 𝒢₀) (a : PA R (Trf.lt u).length) : List ((Tg 𝒢₀ × ℕ) × Bool) :=
  (zw (Trf.lt u) (pks R (Trf.lt u).length a)).map fun y => ((sbt G y.1.1, y.1.2), y.2)

theorem hv_len (R : ℕ) (u : List (Tg Unit)) (G : 𝒢₀) (a : PA R (Trf.lt u).length) : (hv R u G a).length = u.length := by
  unfold hv
  rw [List.length_map, zw_length, lt_length]

/-- **A history with the filters of a group** is a coupled average with weights which do not depend on the group. -/
theorem hsT_words (R : ℕ) (Pr : ℕ → Tg 𝒢₀ × ℕ → LV d l w →L[ℂ] LV d l w) (u : List (Tg Unit)) (G : 𝒢₀) (n : ℕ) (x : LV d l w) :
    hsT R Pr (u.map (sbt G)) n x = Tw (pθ R (Trf.lt u).length) (hv R u G) Pr n x := by
  have h1 : hsT R Pr (u.map (sbt G)) n x = Catalog.smw (fun f : Tg Unit × ℕ => Pr n (sbt G f.1, f.2)) R (Trf.lt u) x := by
    rw [hsT_eq]
    exact lt_congr (P := Pr n) (P' := fun f : Tg Unit × ℕ => Pr n (sbt G f.1, f.2)) (g := sbt G) x u fun _ _ _ => rfl
  rw [h1, pads_eq R (fun f : Tg Unit × ℕ => Pr n (sbt G f.1, f.2)) (Trf.lt u) x, Tw_apply]
  refine sum_congr rfl fun a _ => congrArg (fun y => pθ R (Trf.lt u).length a • y) ?_
  exact Catalog.act_comp (Pr n) (fun f : Tg Unit × ℕ => (sbt G f.1, f.2)) x (zw (Trf.lt u) (pks R (Trf.lt u).length a))

/-- **The local size of a history.** -/
theorem hsT_cell {Pr : ℕ → Tg 𝒢₀ × ℕ → LV d l w →L[ℂ] LV d l w} (hP : Nest Pr)
    (hloc : ∀ n n', n' ≤ n → ∀ (f : Tg 𝒢₀ × ℕ) (E : Set ℤ) (x : LV d l w), Pr n f (Cu d l w n' E x) = Cu d l w n' E (Pr n f x)) (R : ℕ)
    (u : List (Tg 𝒢₀)) (s : ℕ) (E : Set ℤ) (x : LV d l w) : ‖Cu d l w s E (hsT R Pr u s x)‖ ≤ ‖Cu d l w s E x‖ := by
  rw [← hsT_cu R hP hloc u le_rfl E]
  exact hsT_le R hP _ s _

/-! ### The helper filters -/

variable {κ 𝒱 : Type*} {tg : 𝒱 → TagT} {S : Dat κ 𝒱 𝒢₀} {cat hcat : List Bool → List (Lab tg)} {B₀ : ℝ}

/-- The global masks increase with the pad, if the individual masks do. -/
theorem msk_padS (hS : ∀ u i t p p', p ≤ p' → (S.fil u i t p).mask ⊆ (S.fil u i t p').mask) (N : ℕ) (i : Fin 4) (t : Tg 𝒢₀) {p p' : ℕ} (hp : p ≤ p')
    (h : ℕ) (m : ℤ) : msk S cat N i t p h m ⊆ msk S cat N i t p' h m := by
  intro k hk
  obtain ⟨_, h3, h4⟩ := mem_filter.1 hk
  refine mem_filter.2 ⟨mem_univ k, h3, ?_⟩
  have e1 : (S.fil (Sec6.sfx (wd h m) N) i t p).slot = (S.fil (Sec6.sfx (wd h m) N) i t p').slot := by
    cases t with
    | cum m => rfl
    | ball Γ j => rfl
  have e2 : (S.fil (Sec6.sfx (wd h m) N) i t p).rank = (S.fil (Sec6.sfx (wd h m) N) i t p').rank := by
    cases t with
    | cum m => rfl
    | ball Γ j => rfl
  have e3 := hS (Sec6.sfx (wd h m) N) i t p p' hp
  rcases hg : Sec7.gn S cat N k with k' | q
  · rw [hg] at h4
    obtain ⟨a1, a2⟩ := h4
    exact ⟨a1.trans e1, e3 a2⟩
  · rw [hg] at h4
    obtain ⟨a1, a2, a3⟩ := h4
    exact ⟨a1.trans e1, a2.trans (le_of_eq e2), e3 a3⟩

variable {𝒢 : Type*}

/-- **The filters of the helper projections.** -/
theorem flt_help (H : Grow S cat B₀) (hS : ∀ u i t p p', p ≤ p' → (S.fil u i t p).mask ⊆ (S.fil u i t p').mask) (N : ℕ) (i : Fin 4) (g0 : 𝒢 → 𝒢₀)
    (t : Tg Unit) (P : ℕ) : Flt P fun (g : 𝒢) s q => prM H N i s (sbt (g0 g) t, q) where
  sym := fun g s p u v => PP_symm (hG H N) (msk S cat N i (sbt (g0 g) t) p) s u v
  idem := fun g s p x => PP_self (hG H N) (msk S cat N i (sbt (g0 g) t) p) (PP_mem (hG H N) (msk S cat N i (sbt (g0 g) t) p) s x)
  pad := fun g s a c hac _ x => Sec7.pad_nest (hG H N) (fun h m => msk_padS hS N i (sbt (g0 g) t) hac h m) s x
  cu := fun g s p E x => Side.PP_Cu (hG H N) (msk S cat N i (sbt (g0 g) t) p) H.hr le_rfl E x

end

end TrilinearHilbert.Manuscript.Core

/-!
# The terms with exactly two sides of one leaf

For one pair of side slots `ja`, `jb` with two basic cleared slots `sl false`, `sl true`, the expansion of Lemma 6.9 at every use (`use_69`), the data of the
near-band terms (`ndat_ok`) and Proposition 7.5 (`pair_spl`) are put together.

* `rt` — the data of Section 6 on a given root; `runS_len` — the number of the steps;
* `blk_dis`, `cel_left`, `cel_cr` — blocks and cells; `cpC_sc` — the constant of the variation budgets;
* `ro_cls`, **`fm_cls`** — the form depends only on the classes of its inputs on the cell;
* `errC` — the constant of the numerical error;
* **`use_expand`** — one use: the form of the two sides and of the two whole outputs is the sum of the main terms with the full complements minus the third
  sides, of the near-band terms, and of an error with the two side sizes;
* `side_bd` — the square budgets of the sides;
* **`hpair_leaf`** — the hypothesis `hpair` of `leaf_bound` for one pair of sides.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Catalog (act Nest band Trf Tg Dat Lab Leaf Vec)
open Side (pf pf_nest pf_loc Tw Cu Cu_le SideC nst jw)
open TagGraph (TagT)
open VonNeumann (nrm Admissible)
open LocalFit (ca cr cr_pos cls L2)
open Bands (ncl ncl_nonneg)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel ph ph_ok NDat fm Duo Spl L72 nb19 cost3)
open Sec7 (hsT PA pθ pθ_sum sbt srk Stp runS lsg lnn hG Grow msk prM prM_nest prM_loc hdat hdat_fil hdat_grow UGl UHl AtC nbT ofc off_coef use_69)
open scoped Classical ENNReal NNReal

noncomputable section

/-! ### Preliminaries -/

/-- **The data of Section 6 on the root** `[l, l + w)`. -/
abbrev rt {κ 𝒱 𝒢 : Type*} (S₀ : Dat κ 𝒱 𝒢) (l w : ℝ) : Dat κ 𝒱 𝒢 := { S₀ with a := l, r := w }

/-- The number of the steps is at most the number of the letters. -/
theorem runS_len {𝓛 : Type*} (rk : 𝓛 → ℕ) : ∀ (n : ℕ) (u u' h' : List 𝓛), (runS rk n u u' h').2.length ≤ n
  | 0, _, _, _ => le_rfl
  | _ + 1, [], [], _ => Nat.zero_le _
  | n + 1, t :: w, [], h' => Nat.succ_le_succ (runS_len rk n w [] (t :: h'))
  | n + 1, [], t :: w, h' => Nat.succ_le_succ (runS_len rk n [] w (t :: h'))
  | n + 1, t :: w, t' :: w', h' => by
      by_cases hc : rk t' < rk t
      · have e : runS rk (n + 1) (t :: w) (t' :: w') h' = ((runS rk n w (t' :: w') (t :: h')).1,
            ⟨false, t, w, t' :: w', h'⟩ :: (runS rk n w (t' :: w') (t :: h')).2) := if_pos hc
        rw [e]
        exact Nat.succ_le_succ (runS_len rk n w (t' :: w') (t :: h'))
      · have e : runS rk (n + 1) (t :: w) (t' :: w') h' = ((runS rk n (t :: w) w' (t' :: h')).1,
            ⟨true, t', w', t :: w, h'⟩ :: (runS rk n (t :: w) w' (t' :: h')).2) := if_neg hc
        rw [e]
        exact Nat.succ_le_succ (runS_len rk n (t :: w) w' (t' :: h'))

/-- The blocks are disjoint. -/
theorem blk_dis {nB K : ℕ} (β β' : Fin nB) (n : ℕ) (h1 : bSt K β ≤ n) (h2 : n < bSt K β + K) (h3 : bSt K β' ≤ n) (h4 : n < bSt K β' + K) : β = β' := by
  have key : ∀ γ : Fin nB, bSt K γ ≤ n → n < bSt K γ + K → n / K = γ.val + 4 := by
    intro γ g1 g2
    refine Nat.div_eq_of_lt_le g1 ?_
    have e : bSt K γ + K = (γ.val + 4 + 1) * K := (Nat.succ_mul (γ.val + 4) K).symm
    rw [← e]
    exact g2
  have e1 := key β h1 h2
  have e2 := key β' h3 h4
  exact Fin.ext (by omega)

section Cells

variable {L : GridLattice} {Rt : GridCell}

/-- The left endpoint of a grid cell. -/
theorem cel_left {s : ℕ} {c : ℤ} (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) : cellLeft L (cel L Rt s c) = ca (cellLeft L Rt) (L.scale Rt.1) (wd s c) := by
  have hw := L.scale_pos Rt.1
  have h1 : gi (cellLeft L Rt) (L.scale Rt.1) s (cellLeft L (cel L Rt s c)) = c := (cel_iff L Rt s c _).1 (left_mem L _)
  have h2 : Modes.lpt (cellLeft L Rt) (L.scale Rt.1) s c ∈ cellInterval L (cel L Rt s c) := (cel_iff L Rt s c _).2 (Modes.gi_lpt hw s c)
  have e1 : cS (cellLeft L Rt) (L.scale Rt.1) s c = Set.Ico (Modes.lpt (cellLeft L Rt) (L.scale Rt.1) s c)
      (Modes.lpt (cellLeft L Rt) (L.scale Rt.1) s c + gs (L.scale Rt.1) s) := Modes.cell_eq hw s c
  have h3 : cellLeft L (cel L Rt s c) ∈ Set.Ico (Modes.lpt (cellLeft L Rt) (L.scale Rt.1) s c)
      (Modes.lpt (cellLeft L Rt) (L.scale Rt.1) s c + gs (L.scale Rt.1) s) := by
    rw [← e1]
    exact h1
  have h5 : cellLeft L (cel L Rt s c) ≤ Modes.lpt (cellLeft L Rt) (L.scale Rt.1) s c := h2.1
  rw [← (Sec7.cell_gen hc).1]
  exact le_antisymm h5 h3.1

theorem cel_cr {s : ℕ} {c : ℤ} (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) : cr (L.scale Rt.1) (wd s c) = L.scale (cel L Rt s c).1 := by
  rw [cel_scale]
  exact (Sec7.cell_gen (a := cellLeft L Rt) hc).2.symm

end Cells

/-- The constant of the variation budgets for an input with energy at most `w`. -/
theorem cpC_sc (D : ℝ) (m K : ℕ) {F2 w : ℝ} (h : F2 ≤ w) : cpC D m K 2 F2 ≤ cpC D m K 2 1 * w := by
  have h1 : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ 2 * (K * Side.vwD D (m + 2) ^ 2)) := by positivity
  calc cpC D m K 2 F2 = 2 * ((2 : ℝ) ^ 2 * (K * Side.vwD D (m + 2) ^ 2)) * F2 := by
        unfold cpC
        ring
    _ ≤ 2 * ((2 : ℝ) ^ 2 * (K * Side.vwD D (m + 2) ^ 2)) * w := mul_le_mul_of_nonneg_left h h1
    _ = cpC D m K 2 1 * w := by
        unfold cpC
        ring

/-! ### The form and the classes on the cell -/

theorem ro_cls {a r : ℝ} {f h c x f' h' c' x' : ℝ → ℂ} (hf : cls (nrm a r f) = cls (nrm a r f')) (hh : cls (nrm a r h) = cls (nrm a r h'))
    (hc : cls (nrm a r c) = cls (nrm a r c')) (hx : cls (nrm a r x) = cls (nrm a r x')) :
    ∀ k, cls (nrm a r (Near.ro f h c x k)) = cls (nrm a r (Near.ro f' h' c' x' k))
  | 0 => hf
  | 1 => hh
  | 2 => hc
  | 3 => hx

/-- **The form depends only on the classes of its inputs on the cell.** -/
theorem fm_cls4 {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ} (hr : 0 < r) (hW : Admissible a r D₀ W) (e : Equiv.Perm (Fin 4)) {f h c x f' h' c' x' : ℝ → ℂ} (hf : Ok2 f)
    (hh : Ok2 h) (hc : Ok2 c) (hx : Ok2 x) (hf' : Ok2 f') (hh' : Ok2 h') (hc' : Ok2 c') (hx' : Ok2 x') (e1 : cls (nrm a r f) = cls (nrm a r f'))
    (e2 : cls (nrm a r h) = cls (nrm a r h')) (e3 : cls (nrm a r c) = cls (nrm a r c')) (e4 : cls (nrm a r x) = cls (nrm a r x')) :
    fm r W e f h c x = fm r W e f' h' c' x' := by
  have k1 := Sec6.fl_cls hr hW (f := fun k => Near.ro f h c x (e k)) fun k => ok_l2 (Near.ro_ok hf hh hc hx (e k)) hr a
  have k2 := Sec6.fl_cls hr hW (f := fun k => Near.ro f' h' c' x' (e k)) fun k => ok_l2 (Near.ro_ok hf' hh' hc' hx' (e k)) hr a
  rw [HI_eq_fourLinear] at k1 k2
  have k3 : (fun k => cls (nrm a r (Near.ro f h c x (e k)))) = fun k => cls (nrm a r (Near.ro f' h' c' x' (e k))) :=
    funext fun k => ro_cls e1 e2 e3 e4 (e k)
  have k4 : Catalog.fl a r W (fun k => cls (nrm a r (Near.ro f h c x (e k)))) = Catalog.fl a r W fun k => cls (nrm a r (Near.ro f' h' c' x' (e k))) :=
    congrArg (Catalog.fl a r W) k3
  exact k1.symm.trans (k4.trans k2)

theorem fm_cls {a r D₀ : ℝ} {W : ℝ → ℝ → ℂ} (hr : 0 < r) (hW : Admissible a r D₀ W) (e : Equiv.Perm (Fin 4)) {f h c x c' x' : ℝ → ℂ} (hf : Ok2 f)
    (hh : Ok2 h) (hc : Ok2 c) (hx : Ok2 x) (hc' : Ok2 c') (hx' : Ok2 x') (e1 : cls (nrm a r c) = cls (nrm a r c'))
    (e2 : cls (nrm a r x) = cls (nrm a r x')) : fm r W e f h c x = fm r W e f h c' x' :=
  fm_cls4 hr hW e hf hh hc hx hf hh hc' hx' rfl rfl e1 e2

/-! ### One use -/

/-- **The constant of the numerical error** of Lemma 6.9: `lc`, `ld` are the numbers of the letters of the two cleared slots. -/
def errC (lc ld P : ℕ) (τ τ₂ Bc Bh Yz : ℝ) : ℝ :=
  2 ^ lc * (2 ^ ld * (((lc + ld : ℕ) : ℝ) * (((P : ℝ) + 1) ^ 2 * ((8 * τ + 4 * (Bc * Bh * τ₂)) * Yz ^ 2))))

/-- The index set of the main terms. -/
abbrev TT (lf : Leaf) (sl : Bool → Fin 4) : Type := Fin (lsg lf (sl false)).length × Fin (lsg lf (sl true)).length

/-- The steps of a term. -/
def stS (Ls : ℕ) (lf : Leaf) (sl : Bool → Fin 4) (a : TT lf sl) : List (Stp (Tg Unit)) :=
  (runS (srk Ls) (lnn lf sl) (lsg lf (sl false))[a.1.1].2 (lsg lf (sl true))[a.2.1].2 []).2

/-- The final word of averages of a term. -/
def fnS (Ls : ℕ) (lf : Leaf) (sl : Bool → Fin 4) (a : TT lf sl) : List (Tg Unit) :=
  (runS (srk Ls) (lnn lf sl) (lsg lf (sl false))[a.1.1].2 (lsg lf (sl true))[a.2.1].2 []).1

/-- The index set of the near-band terms: a term, one of its steps, and an offset. -/
abbrev JJ (Ls : ℕ) (lf : Leaf) (sl : Bool → Fin 4) : Type := (a : TT lf sl) × (Fin (stS Ls lf sl a).length × Fin 5)

/-- The step of an index. -/
def stJ {Ls : ℕ} {lf : Leaf} {sl : Bool → Fin 4} (j : JJ Ls lf sl) : Stp (Tg Unit) := (stS Ls lf sl j.1)[j.2.1.1]

/-- The sign of a term. -/
def sgT (lf : Leaf) (sl : Bool → Fin 4) (a : TT lf sl) : ℂ := (lsg lf (sl false))[a.1.1].1 * (lsg lf (sl true))[a.2.1].1

theorem sgT_norm (lf : Leaf) (sl : Bool → Fin 4) (a : TT lf sl) : ‖sgT lf sl a‖ = 1 := by
  unfold sgT
  rw [norm_mul, (lsg_mem lf (sl false) _ (List.getElem_mem a.1.2)).1, (lsg_mem lf (sl true) _ (List.getElem_mem a.2.2)).1, one_mul]

/-- The words of the steps and of the final averages. -/
theorem stJ_ok {Ls : ℕ} {lf : Leaf} {sl : Bool → Fin 4} (j : JJ Ls lf sl) : (∀ t ∈ (stJ j).w, IsC t) ∧ (IsC (stJ j).t ∨ ∃ i < 4, (stJ j).t = .ball () i) ∧
    SlW (stJ j).u ∧ (stJ j).w.length + 1 ≤ lnn lf sl ∧ (stJ j).u.length ≤ lnn lf sl ∧ (stJ j).h.length ≤ lnn lf sl :=
  (stp_ok lf sl (srk Ls) (List.getElem_mem j.1.1.2) (List.getElem_mem j.1.2.2)).1 _ (List.getElem_mem j.2.1.2)

variable {κ 𝒱 𝒢₀ : Type*} {tg : 𝒱 → TagT} {S : Dat κ 𝒱 𝒢₀} {cat hcat : List Bool → List (Lab tg)} {B₀ : ℝ} {N : ℕ}
  {gg Hh M Nv n Ht mm : ℕ} {D₀ Dn n₀ Z₀ Hm τ τ₂ : ℝ} {ge : List Bool → Fin Nv → 𝒢₀} {nn nh : ℕ → ℝ} {v₀ : 𝒱} {B : Type} {slb : B → Fin 4}
  {ys : List Bool → B → Vec ((κ ⊕ ℕ) ⊕ ℕ)} {u₀ : Fin 4} {lf : Leaf} {G : 𝒢₀} {b : B} {sl : Bool → Fin 4} {sb : Fin 4} {h : ℕ} {m : ℤ}

/-- **One use over finite index sets.** -/
theorem use_expand (H : Grow S cat B₀) (hc : ∀ b u, hcat u <+: hcat (b :: u)) (hN : h ≤ N) (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h))
    (hU : S.Use tg gg Hh M Nv n Ht mm D₀ Dn n₀ Z₀ Hm τ τ₂ ge nn nh cat hcat v₀ slb ys u₀ (wd h m) lf G b sl sb) {fb : ℝ → ℂ}
    (hfb : L2 (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb) {e : Bool → Equiv.Perm (Fin 4)}
    (he : ∀ s, e s (slb b) = 0 ∧ e s sb = 1 ∧ e s (sl s) = 2 ∧ e s (sl (!s)) = 3) {Y : LV (Sec7.gd (hdat S cat) hcat N) S.a S.r}
    (hY : UHl S cat hcat H.hr N h m Y = ys (wd h m) b) {Pr : Bool → ℕ → Tg 𝒢₀ × ℕ → LV (Sec7.gd S cat N) S.a S.r →L[ℂ] LV (Sec7.gd S cat N) S.a S.r}
    (hPr : ∀ s, AtC S cat H.hr N h m (sl s) (Pr s)) {X Z : Bool → LV (Sec7.gd S cat N) S.a S.r} (hX : ∀ s, UGl S cat H.hr N h m (X s) = S.z (wd h m) (sl s))
    (hZ : ∀ s, UGl S cat H.hr N h m (Z s) = (S.loc (wd h m) (cat (wd h m))).zf lf G (sl s)) {Bc Bh Yz ya : ℝ} (hBc : √(Dn * nn (S.L + 4)) ≤ Bc)
    (hBh : √(Dn * nh 1) ≤ Bh) (hz : ∀ s, ‖S.z (wd h m) (sl s)‖ ≤ Yz) (hy : ‖ys (wd h m) b‖ ≤ ya) :
    ‖fm (cr S.r (wd h m)) (S.W (wd h m)) (e false) (ph Y) fb (ph (Z false)) (ph (Z true)) -
      (∑ a : TT lf sl, sgT lf sl a * Sec7.mnT S.P (prM (hdat_grow (hcat := hcat) H hc) N (slb b)) (cr S.r (wd h m)) (S.W (wd h m)) (e false) G
          (fnS S.L lf sl a) h Y fb (X false) (X true) +
        ∑ j : JJ S.L lf sl, sgT lf sl j.1 * ofc S.P j.2.2 * nbT S.P (prM (hdat_grow (hcat := hcat) H hc) N (slb b)) (Pr (stJ j).s) (Pr (!(stJ j).s))
          (cr S.r (wd h m)) (S.W (wd h m)) (e (stJ j).s) G (stJ j) j.2.2 h Y fb (X (stJ j).s) (X (!(stJ j).s)))‖ ≤
      errC (Dat.lw lf () (sl false)).length (Dat.lw lf () (sl true)).length S.P τ τ₂ Bc Bh Yz *
        (ya * ‖cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)‖) := by
  have k1 := use_69 H hN hm hU hfb he hY hPr hX hZ
  have k2 := sum_exp (lsg lf (sl false)) (lsg lf (sl true)) (Prod.fst : ℂ × List (Tg Unit) → ℂ)
    (fun q q' => Sec7.mnT S.P (prM (hdat_grow (hcat := hcat) H hc) N (slb b)) (cr S.r (wd h m)) (S.W (wd h m)) (e false) G
      (runS (srk S.L) (lnn lf sl) q.2 q'.2 []).1 h Y fb (X false) (X true)) (fun q q' => (runS (srk S.L) (lnn lf sl) q.2 q'.2 []).2)
    (fun x o => nbT S.P (prM (hdat_grow (hcat := hcat) H hc) N (slb b)) (Pr x.s) (Pr (!x.s)) (cr S.r (wd h m)) (S.W (wd h m)) (e x.s) G x o h
      Y fb (X x.s) (X (!x.s))) (ofc S.P)
  refine le_trans (le_of_eq (congrArg norm (congrArg₂ (fun a b : ℂ => a - b) rfl k2.symm))) (k1.trans ?_)
  -- the constant
  have t0 := hU.hτ
  have t2 := hU.hτ₂
  have f0 : 0 ≤ ‖cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)‖ := norm_nonneg _
  have b0 : 0 ≤ Bc := (Real.sqrt_nonneg _).trans hBc
  have h0 : 0 ≤ Bh := (Real.sqrt_nonneg _).trans hBh
  have z0 : 0 ≤ Yz := (norm_nonneg _).trans (hz false)
  have y0 : 0 ≤ ya := (norm_nonneg _).trans hy
  have c1 : 8 * τ + 4 * (√(Dn * nn (S.L + 4)) * √(Dn * nh 1) * τ₂) ≤ 8 * τ + 4 * (Bc * Bh * τ₂) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hBc hBh (Real.sqrt_nonneg _) b0) t2
    linarith
  have c2 : (0 : ℝ) ≤ 8 * τ + 4 * (Bc * Bh * τ₂) := by
    have h1 := mul_nonneg (mul_nonneg b0 h0) t2
    linarith
  have c3 : ‖S.z (wd h m) (sl false)‖ * ‖S.z (wd h m) (sl true)‖ ≤ Yz ^ 2 := by
    rw [sq]
    exact mul_le_mul (hz false) (hz true) (norm_nonneg _) z0
  have c4 : ‖ys (wd h m) b‖ * ‖cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)‖ ≤ ya * ‖cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)‖ :=
    mul_le_mul_of_nonneg_right hy f0
  have c5 : (8 * τ + 4 * (√(Dn * nn (S.L + 4)) * √(Dn * nh 1) * τ₂)) * (‖ys (wd h m) b‖ * ‖cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)‖ *
      (‖S.z (wd h m) (sl false)‖ * ‖S.z (wd h m) (sl true)‖)) ≤
        (8 * τ + 4 * (Bc * Bh * τ₂)) * (ya * ‖cls (nrm (ca S.a S.r (wd h m)) (cr S.r (wd h m)) fb)‖ * Yz ^ 2) :=
    mul_le_mul c1 (mul_le_mul c4 c3 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg y0 f0))
      (mul_nonneg (mul_nonneg (norm_nonneg _) f0) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) c2
  have p2 : ∀ k : ℕ, (0 : ℝ) ≤ 2 ^ k := fun k => pow_nonneg zero_le_two k
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c5 (sq_nonneg _))
    (Nat.cast_nonneg _)) (p2 _)) (p2 _)).trans (le_of_eq ?_)
  unfold errC lnn
  ring

end

end TrilinearHilbert.Manuscript.Core

/-!
# The hypothesis `hpair` of `leaf_bound` for one pair of sides

* `one_bud` — the square budget of one function per use, from the budget of the side;
* `nb_eq` — the near-band term of the data of a step is the near-band sum of Lemma 6.9;
* `epsC` — the numerical error, as a constant for `pair_spl`; `bdC` — the budget of the freeze differences;
* **`hpair_leaf`** — for two sides `Sa`, `Sb` in the slots `ja`, `jb` and two basic cleared slots, the cell sums of the form of the two sides and of the two whole
  outputs split into an absolute part and a powered part.  The hypotheses are the conditions `Dat.Use` of Lemma 6.9 at the uses, the conditions `Slot` for the two
  cleared slots, the conditions `SideC` and the square budgets for the sides, and the pair estimate, the sizes and the shared budgets for the full complements.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Catalog (act Nest band Trf Tg Dat Lab Leaf Vec)
open Side (pf pf_nest pf_loc Tw Cu Cu_le SideC nst jw)
open TagGraph (TagT)
open VonNeumann (nrm Admissible)
open LocalFit (ca cr cr_pos cls L2)
open Bands (ncl ncl_nonneg)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel ph ph_ok NDat fm Duo Spl L72 nb19 cost3)
open Sec7 (hsT PA pθ pθ_sum sbt srk Stp lnn lsg hG Grow msk prM prM_nest prM_loc hdat hdat_fil hdat_grow UGl UHl AtC nbT ofc off_coef)
open scoped Classical ENNReal NNReal

noncomputable section

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {Sd : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {K nB : ℕ}

/-- **The square budget of one function per use.** -/
theorem one_bud {d : ℕ} (hK : 1 ≤ K) (S1 : ∀ s ∈ Sd, 4 * K ≤ s) {F : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)} {B : ℝ}
    (h : UEn Rt Sd Ac K F B) (hB : 0 ≤ B) {J : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)}
    (hJ : ∀ g i s c, ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} (J g i s)‖ ≤ ‖Cu d (cellLeft L Rt) (L.scale Rt.1) s {c} (F g i s)‖) :
    Near.Bud L Rt (bU (nB := nB) L Rt Sd Ac K) (fun p I => s1 L (ph (J p.1 p.2 (dpt Rt I))) I) (ENNReal.ofReal B) := by
  have k := uen_bud (κ := Fin 1) (Θ := 1) hK S1 h hB (G := fun g i s _ => J g i s) fun g i s c => by
    rw [Fin.sum_univ_one, one_pow, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hJ g i s c) 2
  rw [one_pow, one_mul] at k
  have e1 : (fun (p : 𝒢 × Fin nB) I => Near.sS L (fun _ : Fin 1 => ph (J p.1 p.2 (dpt Rt I))) I) = fun p I => s1 L (ph (J p.1 p.2 (dpt Rt I))) I := by
    funext p I
    rw [Near.sS_eq L (fun _ => (ph_ok _).1), Fin.sum_univ_one]
  rw [e1] at k
  exact k

/-- **The near-band term of a step** is the near-band sum of Lemma 6.9. -/
theorem nb_eq {𝒢₀ : Type*} {d dm P : ℕ} (Pa : ℕ → Tg 𝒢₀ × ℕ → LV d (cellLeft L Rt) (L.scale Rt.1) →L[ℂ] LV d (cellLeft L Rt) (L.scale Rt.1))
    (Pr Pr' : 𝒢 → ℕ → Tg 𝒢₀ × ℕ → LV dm (cellLeft L Rt) (L.scale Rt.1) →L[ℂ] LV dm (cellLeft L Rt) (L.scale Rt.1)) (g0 : 𝒢 → 𝒢₀) (x : Stp (Tg Unit)) (o : Fin 5)
    (Sa Sb : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)) (Xc Xd : ℕ → LV dm (cellLeft L Rt) (L.scale Rt.1)) (e : Equiv.Perm (Fin 4))
    {𝒞 𝒞' : Type} {fa : 𝒢 × Fin nB → 𝒞 → Fin K → Fin (P + 1) → ℝ → ℂ} {fb : 𝒢 × Fin nB → 𝒞' → Fin K → Fin 1 → ℝ → ℂ}
    {pa : 𝒢 × Fin nB → 𝒞 → GridCell → Fin K} {pb : 𝒢 × Fin nB → 𝒞' → GridCell → Fin K} {ea : 𝒢 × Fin nB → 𝒞 → GridCell → ℂ}
    {eb : 𝒢 × Fin nB → 𝒞' → GridCell → ℂ} (wt : GridCell → ℝ → ℝ → ℂ) (p : 𝒢 × Fin nB) (s : ℕ) (c : ℤ) :
    (nX K Sd Ac Pa (pθ P (Trf.lt x.h).length) (fun g => hv P x.h (g0 g)) (fun g q => (sbt (g0 g) x.t, q)) Sa Sb
      (fun g i s => Sec7.shb o P (fun j => band (fun q => Pr g s (sbt (g0 g) x.t, q)) P j (hsT P (Pr g) (x.w.map (sbt (g0 g))) s (Xc s))) i)
      (fun g s => hsT P (Pr' g) (x.u.map (sbt (g0 g))) s (Xd s)) e fa fb pa pb ea eb).nb L wt p (cel L Rt s c) =
      nbT P Pa (Pr p.1) (Pr' p.1) (L.scale (cel L Rt s c).1) (wt (cel L Rt s c)) e (g0 p.1) x o s (Sa p.1 p.2 s) (ph (Sb p.1 p.2 s)) (Xc s) (Xd s) := by
  rw [nX_nb]
  unfold nbT
  refine sum_congr rfl fun i _ => ?_
  rw [hsT_words P Pa x.h (g0 p.1) s (Sa p.1 p.2 s)]

/-- The numerical error of a leaf. -/
def epsC (lf : Leaf) (sl : Bool → Fin 4) (P : ℕ) (τ τ₂ Bc Bh Yz : ℝ) : ℝ :=
  errC (Dat.lw lf () (sl false)).length (Dat.lw lf () (sl true)).length P τ τ₂ Bc Bh Yz

/-- The shared budget of the freeze differences per unit length. -/
def bdC (D : ℝ) (m K P : ℕ) : ℝ := (((P : ℝ) + 1) * 4 + 1) * cpC D (m + 1) K 2 1 + 1

theorem cpC_nonneg (D : ℝ) (m K : ℕ) : 0 ≤ cpC D m K 2 1 := by
  unfold cpC
  positivity

/-- **The terms with exactly two sides**, for one pair of side slots with two basic cleared slots. -/
theorem hpair_leaf {κ 𝒱 𝒢₀ : Type*} {tg : 𝒱 → TagT} {S₀ : Dat κ 𝒱 𝒢₀} {cat hcat : List Bool → List (Lab tg)} {B₀ : ℝ} {N : ℕ}
    {pe q c0 C0 : ℝ} {Cq : ℝ≥0∞} (h72 : L72 q c0 C0 4 Cq) (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 / 3 ≤ pe) (hq1 : pe ≤ 1)
    -- the uses
    {g0 : 𝒢 → 𝒢₀} {Use : 𝒢 → ℕ → ℤ → Prop} (hK : 1 ≤ K) (S1 : ∀ s ∈ Sd, 4 * K ≤ s) (hlt : ∀ s ∈ Sd, stdB K s < nB) (hSN : ∀ s ∈ Sd, s ≤ N)
    (hact : ∀ g s c, Ac g s c → Use g s c)
    (hcert : ∀ g r t, r ≤ t → ∀ x, Use g t (gi (cellLeft L Rt) (L.scale Rt.1) t x) → Use g r (gi (cellLeft L Rt) (L.scale Rt.1) r x))
    {N' : ℕ} (hN' : ∀ p, CellDepthRange (bU (nB := nB) L Rt Sd Ac K p) N') {wt : GridCell → ℝ → ℝ → ℂ}
    (hw : ∀ g, ∀ I ∈ useC L Rt Sd Ac g, AdmissibleKernel L I c0 C0 (wt I)) (hRt : ∀ g, ∀ I ∈ useC L Rt Sd Ac g, cellInterval L I ⊆ cellInterval L Rt)
    (hWt : ∀ g, ∀ s ∈ Sd, ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), Ac g s c → S₀.W (wd s c) = wt (cel L Rt s c))
    -- the main catalogue and the helper catalogue
    (H : Grow (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat B₀) (hc : ∀ b u, hcat u <+: hcat (b :: u))
    (hmo : ∀ u i t p p', p ≤ p' → (S₀.fil u i t p).mask ⊆ (S₀.fil u i t p').mask) (hP : 2 ≤ S₀.P)
    -- the slots and the conditions of Lemma 6.9
    {gg Hh M Nv n Ht mm : ℕ} {D₀ Dn n₀ Z₀ Hm τ τ₂ : ℝ} {ge : List Bool → Fin Nv → 𝒢₀} {nn nh : ℕ → ℝ} {v₀ : 𝒱}
    {ys : List Bool → Fin Nv × Fin 4 → Vec ((κ ⊕ ℕ) ⊕ ℕ)} {u₀ : Fin 4} {lf : Leaf} {sl : Bool → Fin 4} {ja jb : Fin 4} {e : Bool → Equiv.Perm (Fin 4)}
    (he : ∀ o, e o ja = 0 ∧ e o jb = 1 ∧ e o (sl o) = 2 ∧ e o (sl (!o)) = 3)
    (Sa Sb : 𝒢 → Fin nB → ℕ → LV (Sec7.gd (hdat (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat) hcat N) (cellLeft L Rt) (L.scale Rt.1))
    (hU : ∀ g, ∀ s ∈ Sd, ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), Ac g s c → ∀ i : Fin nB, stdB K s = i → ∃ k : Fin Nv,
      (rt S₀ (cellLeft L Rt) (L.scale Rt.1)).Use tg gg Hh M Nv n Ht mm D₀ Dn n₀ Z₀ Hm τ τ₂ ge nn nh cat hcat v₀ (fun b : Fin Nv × Fin 4 => b.2) ys u₀ (wd s c)
        lf (g0 g) (k, ja) sl jb ∧
      UHl (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat hcat H.hr N s c (Sa g i s) = ys (wd s c) (k, ja) ∧
      ‖ys (wd s c) (k, ja)‖ ≤ ncl (ca (cellLeft L Rt) (L.scale Rt.1) (wd s c)) (cr (L.scale Rt.1) (wd s c)) (ph (Sa g i s)))
    {D : ℝ} (hD : 2 ≤ D) {MG : Bool → 𝒢 → Tg 𝒢₀ × ℕ → ℕ → ℤ → Finset (Fin (Sec7.gd (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N))}
    {Mc : Bool → ℕ → ℕ → ℕ → ℤ → Finset (Fin (Sec7.gd (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N))}
    {bl : Bool → ℕ → ℕ → 𝒢 → ℕ → ℤ → Finset (Fin (Sec7.gd (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N))}
    {m0 : Bool → Bool → ℕ → ℤ → Finset (Fin (Sec7.gd (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N))}
    (hSl : ∀ o, Slot (cellLeft L Rt) (L.scale Rt.1) D (Sec7.bG (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N)
      (Sec7.fG (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N) (Sec7.wG (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N) S₀.P g0 (MG o) (Mc o) (bl o) (m0 o) Use)
    (hAt : ∀ o g, ∀ s ∈ Sd, ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), Ac g s c →
      AtC (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat H.hr N s c (sl o) (pf (hG H N) (MG o g)))
    -- the basic inputs of the cleared slots and the whole outputs
    (F : Bool → LV (Sec7.gd (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N) (cellLeft L Rt) (L.scale Rt.1)) (hFn : ∀ o, ‖F o‖ ^ 2 ≤ L.scale Rt.1)
    (hFc : ∀ o g s c, c ∈ Finset.Ico (0 : ℤ) (2 ^ s) → Use g s c → ‖Cu _ (cellLeft L Rt) (L.scale Rt.1) s {c} (F o)‖ ^ 2 ≤ gs (L.scale Rt.1) s)
    (hX : ∀ o g, ∀ s ∈ Sd, ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), Ac g s c →
      UGl (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat H.hr N s c (xsF (hG H N) (m0 o) (F o) s) = S₀.z (wd s c) (sl o))
    (V : Bool → 𝒢 → ℕ → LV (Sec7.gd (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N) (cellLeft L Rt) (L.scale Rt.1))
    (hV : ∀ o g, ∀ s ∈ Sd, ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), Ac g s c → UGl (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat H.hr N s c (V o g s) =
      ((rt S₀ (cellLeft L Rt) (L.scale Rt.1)).loc (wd s c) (cat (wd s c))).zf lf (g0 g) (sl o))
    {Bc Bh Yz : ℝ} (hBc : √(Dn * nn (S₀.L + 4)) ≤ Bc) (hBh : √(Dn * nh 1) ≤ Bh)
    (hzb : ∀ o g, ∀ s ∈ Sd, ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), Ac g s c → ‖S₀.z (wd s c) (sl o)‖ ≤ Yz)
    -- the sides
    {Ea Eb : ℝ} (hEa0 : 0 ≤ Ea) (hEb0 : 0 ≤ Eb)
    (hSa : SideC (fun g s => {c | Ac g s c}) Use (bSt (nB := nB) K) (fun i : Fin nB => (stdS K).ub i) K 5 Ea Sa)
    (hSb : SideC (fun g s => {c | Ac g s c}) Use (bSt (nB := nB) K) (fun i : Fin nB => (stdS K).ub i) K 5 Eb Sb)
    {Ba Bb : ℝ} (hBa0 : 0 < Ba) (hBb0 : 0 < Bb) (hBa : UEn Rt Sd Ac K Sa Ba) (hBb : UEn Rt Sd Ac K Sb Bb)
    -- the full complements
    {Bf Uf Yf : Bool → GridCell → ℝ → ℂ} (oY : ∀ o I, Ok2 (Yf o I)) (oU : ∀ o I, Ok2 (Uf o I)) (eB : ∀ o I y, Bf o I y = Yf o I y - Uf o I y)
    (hBf : ∀ o g, ∀ s ∈ Sd, ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), Ac g s c →
      cls (nrm (ca (cellLeft L Rt) (L.scale Rt.1) (wd s c)) (cr (L.scale Rt.1) (wd s c)) (ph (xsF (hG H N) (m0 o) (F o) s))) =
        cls (nrm (ca (cellLeft L Rt) (L.scale Rt.1) (wd s c)) (cr (L.scale Rt.1) (wd s c)) (Bf o (cel L Rt s c))))
    {η m₄ Cm : ℝ≥0∞} (hpr : ∀ p, ∀ I ∈ bU (nB := nB) L Rt Sd Ac K p, ∀ f h : ℝ → ℂ, Ok2 f → Ok2 h →
      ‖fm (L.scale I.1) (wt I) (e false) f h (Yf false I) (Yf true I)‖ₑ ≤ η * (s1 L f I ^ (1 / 2 : ℝ) * s1 L h I ^ (1 / 2 : ℝ)))
    (mB : ∀ p, ∀ I ∈ bU (nB := nB) L Rt Sd Ac K p, s1 L (Bf false I) I ≤ m₄) (mY : ∀ p, ∀ I ∈ bU (nB := nB) L Rt Sd Ac K p, s1 L (Yf true I) I ≤ m₄)
    (bC : ∀ o, Near.Bus L Rt (bU (nB := nB) L Rt Sd Ac K) (fun _ I => s1 L (Uf o I) I) Cm) (hCm : Cm ≠ 0 ∧ Cm ≠ ⊤)
    -- the constants
    {nc : ℕ} (hnc : nst (Nat.clog 2 K) (Nat.clog 2 (5 * K)) ≤ nc) {E Mn t : ℝ≥0} (hE : E ≠ 0) (hM : 1 ≤ Mn) (ht : 1 ≤ t)
    (kA : nc * (nc * nEa S₀.P K (lnn lf sl) 1 Ea) ≤ ((S₀.P : ℝ≥0) : ℝ) * E * L.scale Rt.1) (kB : nc * (nc * Eb) ≤ E * L.scale Rt.1) {Vm : ℝ}
    (hVm : ∑ p : 𝒢 × Fin nB, volume (⋃ I ∈ bU L Rt Sd Ac K p, cellInterval L I) ≤ ENNReal.ofReal (Vm * L.scale Rt.1)) (hV0 : 0 ≤ Vm)
    (kM : nc * (nc * Vm) ≤ Mn)
    -- the form
    {z : 𝒢 → GridCell → ℂ} (hz0 : ∀ g, ∀ s ∈ Sd, ∀ c ∈ Finset.Ico (0 : ℤ) (2 ^ s), Ac g s c → ∀ i : Fin nB, stdB K s = i →
      z g (cel L Rt s c) = fm (L.scale (cel L Rt s c).1) (wt (cel L Rt s c)) (e false) (ph (Sa g i s)) (ph (Sb g i s)) (ph (V false g s)) (ph (V true g s))) :
    ∃ 𝒟 : Finset GridCell, (∀ D ∈ 𝒟, cellInterval L D ⊆ cellInterval L Rt) ∧
      ∑ D ∈ 𝒟, ENNReal.ofReal (L.scale D.1) ≤ (7 * Fintype.card (JJ S₀.L lf sl) + 3 * (Fintype.card (TT lf sl) * 2)) * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
      Spl L 𝒟 (univ.biUnion (useC L Rt Sd Ac)) pe (Near.gsm (useC L Rt Sd Ac) z)
        ((Fintype.card (JJ S₀.L lf sl) * nb19 q c0 C0 K N' Cq (ENNReal.ofReal 4) (S₀.P : ℝ≥0) E Mn t +
          (ENNReal.ofReal (epsC lf sl S₀.P τ τ₂ Bc Bh Yz) + Fintype.card (TT lf sl) * η) * (ENNReal.ofReal Ba * ENNReal.ofReal Bb) ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (L.scale Rt.1))
        ((Fintype.card (JJ S₀.L lf sl) * cost3 pe t (ENNReal.ofReal (kernelBound C0) * (4 * ENNReal.ofReal 4)) (ENNReal.ofReal Ba) (ENNReal.ofReal Bb)
            ((ENNReal.ofReal 4 + K) * ENNReal.ofReal (bdC D (lnn lf sl) K S₀.P)) +
          (Fintype.card (TT lf sl) * 2) * cost3 pe t (ENNReal.ofReal (kernelBound C0) * m₄ ^ (1 / 2 : ℝ)) (ENNReal.ofReal Ba) (ENNReal.ofReal Bb) Cm) *
            ENNReal.ofReal (L.scale Rt.1)) := by
  have hwp := L.scale_pos Rt.1
  -- the helper projections
  have hHg : Grow (hdat (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat) hcat B₀ := hdat_grow H hc
  obtain ⟨Pa, hPa⟩ : ∃ Pa : ℕ → Tg 𝒢₀ × ℕ → LV (Sec7.gd (hdat (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat) hcat N) (cellLeft L Rt) (L.scale Rt.1) →L[ℂ]
      LV (Sec7.gd (hdat (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat) hcat N) (cellLeft L Rt) (L.scale Rt.1), Pa = prM hHg N ja := ⟨_, rfl⟩
  have nP : Nest Pa := by
    rw [hPa]
    exact prM_nest hHg N ja
  have lP : ∀ n n', n' ≤ n → ∀ (f : Tg 𝒢₀ × ℕ) (E : Set ℤ) (x : LV (Sec7.gd (hdat (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat) hcat N) (cellLeft L Rt) (L.scale Rt.1)),
      Pa n f (Cu _ (cellLeft L Rt) (L.scale Rt.1) n' E x) = Cu _ (cellLeft L Rt) (L.scale Rt.1) n' E (Pa n f x) := by
    rw [hPa]
    exact prM_loc hHg N ja
  have fP : ∀ t : Tg Unit, Flt S₀.P fun (g : 𝒢) s q => Pa s (sbt (g0 g) t, q) := by
    intro t
    rw [hPa]
    exact flt_help hHg (fun u i t p p' hp => by
      rw [hdat_fil, hdat_fil]
      exact hmo u i t p p' hp) N ja g0 t S₀.P
  -- the complements of a step
  obtain ⟨Cc, hCc⟩ : ∃ Cc : JJ S₀.L lf sl → 𝒢 → Fin (S₀.P + 1) → ℕ → LV (Sec7.gd (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N) (cellLeft L Rt) (L.scale Rt.1), Cc = fun j g i s =>
    stC (hG H N) S₀.P (MG (stJ j).s) g0 (m0 (stJ j).s) (F (stJ j).s) (stJ j).t (stJ j).w j.2.2 g i s := ⟨_, rfl⟩
  obtain ⟨Dd, hDd⟩ : ∃ Dd : JJ S₀.L lf sl → 𝒢 → ℕ → LV (Sec7.gd (rt S₀ (cellLeft L Rt) (L.scale Rt.1)) cat N) (cellLeft L Rt) (L.scale Rt.1), Dd = fun j g s =>
    stD (hG H N) S₀.P (MG (!(stJ j).s)) g0 (m0 (!(stJ j).s)) (F (!(stJ j).s)) (stJ j).u g s := ⟨_, rfl⟩
  have hEu : ∀ g (i : Fin nB) s, ∀ c ∈ bE L Rt Sd Ac K g i s, Use g s c := fun g i s c hc => bE_use hact hcert g i s c hc
  have hEr : ∀ g (i : Fin nB) s, ∀ c ∈ bE L Rt Sd Ac K g i s, c ∈ Finset.Ico (0 : ℤ) (2 ^ s) := by
    rintro g i s c ⟨I, hI, _, _, rfl⟩
    exact root_index hwp s (hRt g I (mem_filter.1 hI).1 (left_mem L I))
  have cc1 : ∀ j g (i : Fin nB) s, ∀ c ∈ bE L Rt Sd Ac K g i s, ∑ q, ‖Cu _ (cellLeft L Rt) (L.scale Rt.1) s {c} (Cc j g q s)‖ ^ 2 ≤ 4 * gs (L.scale Rt.1) s := by
    intro j g i s c hcE
    rw [hCc]
    exact (stC_loc (hG H N) (hSl (stJ j).s) hwp (by omega) (F (stJ j).s) (stJ j).t (stJ j).w j.2.2 g s {c}).trans
      (mul_le_mul_of_nonneg_left (hFc _ g s c (hEr g i s c hcE) (hEu g i s c hcE)) (by norm_num))
  have cd1 : ∀ j g (i : Fin nB) s, ∀ c ∈ bE L Rt Sd Ac K g i s, ‖Cu _ (cellLeft L Rt) (L.scale Rt.1) s {c} (Dd j g s)‖ ^ 2 ≤ 4 * gs (L.scale Rt.1) s := by
    intro j g i s c hcE
    rw [hDd]
    exact (stD_loc (hG H N) (hSl (!(stJ j).s)) hwp (F (!(stJ j).s)) (stJ j).u g s {c}).trans
      (mul_le_mul_of_nonneg_left (hFc _ g s c (hEr g i s c hcE) (hEu g i s c hcE)) (by norm_num))
  have cc2 : ∀ j q, VE (bE L Rt Sd Ac K) (bSt (nB := nB) K) K (fun g s => Cc j g q s) (4 * (cpC D (lnn lf sl + 1) K 2 1 * L.scale Rt.1)) := by
    intro j q
    obtain ⟨a1, a2, _, a4, _, _⟩ := stJ_ok j
    rw [hCc]
    exact ve_le (stC_ve (hG H N) (hSl (stJ j).s) hwp hD (F (stJ j).s) hK blk_dis hEu a2 a1 (a4.trans (Nat.le_succ _)) j.2.2 q)
      (mul_le_mul_of_nonneg_left (cpC_sc D (lnn lf sl + 1) K (hFn _)) (by norm_num))
  have cd2 : ∀ j, VE (bE L Rt Sd Ac K) (bSt (nB := nB) K) K (Dd j) (cpC D (lnn lf sl + 1) K 2 1 * L.scale Rt.1) := by
    intro j
    obtain ⟨_, _, a3, _, a5, _⟩ := stJ_ok j
    rw [hDd]
    exact ve_le (stD_ve (hG H N) (hSl (!(stJ j).s)) hwp hD (F (!(stJ j).s)) hK blk_dis hEu a3 (Nat.succ_le_succ a5)) (cpC_sc D (lnn lf sl + 1) K (hFn _))
  -- the near-band data
  have bd0 : 0 < bdC D (lnn lf sl) K S₀.P := by
    unfold bdC
    have h1 := cpC_nonneg D (lnn lf sl + 1) K
    have h2 : (0 : ℝ) ≤ ((S₀.P : ℝ) + 1) * 4 + 1 := by positivity
    have h3 := mul_nonneg h2 h1
    linarith
  have hdat : ∀ j : JJ S₀.L lf sl, ∃ (𝒞 𝒞' : Type) (_ : Fintype 𝒞) (_ : Fintype 𝒞') (fa : 𝒢 × Fin nB → 𝒞 → Fin K → Fin (S₀.P + 1) → ℝ → ℂ)
      (fb : 𝒢 × Fin nB → 𝒞' → Fin K → Fin 1 → ℝ → ℂ) (pa : 𝒢 × Fin nB → 𝒞 → GridCell → Fin K) (pb : 𝒢 × Fin nB → 𝒞' → GridCell → Fin K)
      (ea : 𝒢 × Fin nB → 𝒞 → GridCell → ℂ) (eb : 𝒢 × Fin nB → 𝒞' → GridCell → ℂ),
        (nX K Sd Ac Pa (pθ S₀.P (Trf.lt (stJ j).h).length) (fun g => hv S₀.P (stJ j).h (g0 g)) (fun g q => (sbt (g0 g) (stJ j).t, q)) Sa Sb (Cc j) (Dd j)
          (e (stJ j).s) fa fb pa pb ea eb).Ok L Rt (bU (nB := nB) L Rt Sd Ac K) K (ENNReal.ofReal 4) (ENNReal.ofReal Ba) (ENNReal.ofReal Bb)
            (ENNReal.ofReal (bdC D (lnn lf sl) K S₀.P)) (S₀.P : ℝ≥0) E Mn := by
    intro j
    obtain ⟨_, _, _, _, _, a6⟩ := stJ_ok j
    have k := ndat_ok (nB := nB) hK S1 hact hcert nP lP (pθ S₀.P (Trf.lt (stJ j).h).length) (fun g => hv S₀.P (stJ j).h (g0 g)) (pθ_sum S₀.P _)
      (m := lnn lf sl) (fun g a => by
        rw [hv_len]
        exact a6) (fun g q => (sbt (g0 g) (stJ j).t, q)) (by omega) (fP (stJ j).t) hEa0 hEb0 hSa hSb hBa0.le hBb0.le hBa hBb (by norm_num : (1 : ℝ) ≤ 4)
      (cc1 j) (cd1 j) (cc2 j) (cd2 j) (e (stJ j).s) hnc kA kB hVm hV0 kM bd0.le (by
        unfold bdC
        have h1 : 0 ≤ L.scale Rt.1 := hwp.le
        nlinarith)
    rw [one_pow, one_mul] at k
    exact k
  choose 𝒞₁ 𝒞₂ i₁ i₂ fa fb pa pb ea eb hOk using hdat
  -- the numerical error
  obtain ⟨Xn, hXn⟩ : ∃ Xn : ∀ j : JJ S₀.L lf sl, NDat (𝒢 × Fin nB) (𝒞₁ j) (𝒞₂ j) (Fin K) (Fin K) (Fin (S₀.P + 1)), Xn = fun j =>
    nX K Sd Ac Pa (pθ S₀.P (Trf.lt (stJ j).h).length) (fun g => hv S₀.P (stJ j).h (g0 g)) (fun g q => (sbt (g0 g) (stJ j).t, q)) Sa Sb (Cc j) (Dd j)
      (e (stJ j).s) (fa j) (fb j) (pa j) (pb j) (ea j) (eb j) := ⟨_, rfl⟩
  have hXo : ∀ j, (Xn j).Ok L Rt (bU (nB := nB) L Rt Sd Ac K) K (ENNReal.ofReal 4) (ENNReal.ofReal Ba) (ENNReal.ofReal Bb)
      (ENNReal.ofReal (bdC D (lnn lf sl) K S₀.P)) (S₀.P : ℝ≥0) E Mn := by
    rw [hXn]
    exact hOk
  obtain ⟨κj, hκj⟩ : ∃ κj : JJ S₀.L lf sl → ℂ, κj = fun j => sgT lf sl j.1 * ofc S₀.P j.2.2 := ⟨_, rfl⟩
  obtain ⟨ma, hma⟩ : ∃ ma : TT lf sl → 𝒢 × Fin nB → GridCell → ℝ → ℂ, ma = fun a p I =>
    ph (hsT S₀.P Pa ((fnS S₀.L lf sl a).map (sbt (g0 p.1))) (dpt Rt I) (Sa p.1 p.2 (dpt Rt I))) := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : 𝒢 × Fin nB → GridCell → ℝ → ℂ, sb = fun p I => ph (Sb p.1 p.2 (dpt Rt I)) := ⟨_, rfl⟩
  obtain ⟨er, her⟩ : ∃ er : 𝒢 × Fin nB → GridCell → ℂ, er = fun p I => z p.1 I - (∑ j, κj j * (Xn j).nb L wt p I +
    ∑ a, sgT lf sl a * fm (L.scale I.1) (wt I) (e false) (ma a p I) (sb p I) (Bf false I) (Bf true I)) := ⟨_, rfl⟩
  have oB : ∀ o I, Ok2 (Bf o I) := fun o I => by
    have e1 : Bf o I = fun y => Yf o I y - Uf o I y := funext (eB o I)
    rw [e1]
    exact Near.ok2_sub (oY o I) (oU o I)
  have hduo : Duo L Rt (bU (nB := nB) L Rt Sd Ac K) er (ENNReal.ofReal (epsC lf sl S₀.P τ τ₂ Bc Bh Yz)) (ENNReal.ofReal Ba) (ENNReal.ofReal Bb) := by
    refine ⟨fun p I => s1 L (ph (Sa p.1 p.2 (dpt Rt I))) I, fun p I => s1 L (ph (Sb p.1 p.2 (dpt Rt I))) I, fun p I hI => ?_,
      one_bud hK S1 hBa hBa0.le fun _ _ _ _ => le_rfl, one_bud hK S1 hBb hBb0.le fun _ _ _ _ => le_rfl⟩
    obtain ⟨s, hs, c, hA, rfl, hcI, hbl⟩ := mem_bU.1 hI
    obtain ⟨k, hUs, hYs, hYn⟩ := hU p.1 s hs c hcI hA p.2 hbl
    have hwa := hw p.1 (cel L Rt s c) (mem_filter.1 hI).1
    have hadm := Sec10.adm_cell hc0 hC0 hwa
    have hr' := L.scale_pos (cel L Rt s c).1
    have e1 := cel_left (L := L) (Rt := Rt) hcI
    have e2 := cel_cr (L := L) (Rt := Rt) hcI
    have k0 := use_expand H hc (hSN s hs) hcI hUs (fb := ph (Sb p.1 p.2 s)) (Sec7.ph_l2 (cr_pos hwp _) (Sb p.1 p.2 s)) he hYs
      (Pr := fun o => pf (hG H N) (MG o p.1)) (fun o => hAt o p.1 s hs c hcI hA) (X := fun o => xsF (hG H N) (m0 o) (F o) s) (Z := fun o => V o p.1 s)
      (fun o => hX o p.1 s hs c hcI hA) (fun o => hV o p.1 s hs c hcI hA) hBc hBh (fun o => hzb o p.1 s hs c hcI hA) hYn
    have k1 : ‖fm (cr (L.scale Rt.1) (wd s c)) (S₀.W (wd s c)) (e false) (ph (Sa p.1 p.2 s)) (ph (Sb p.1 p.2 s)) (ph (V false p.1 s)) (ph (V true p.1 s)) -
        (∑ a : TT lf sl, sgT lf sl a * Sec7.mnT S₀.P Pa (cr (L.scale Rt.1) (wd s c)) (S₀.W (wd s c)) (e false) (g0 p.1) (fnS S₀.L lf sl a) s (Sa p.1 p.2 s)
            (ph (Sb p.1 p.2 s)) (xsF (hG H N) (m0 false) (F false) s) (xsF (hG H N) (m0 true) (F true) s) +
          ∑ j : JJ S₀.L lf sl, sgT lf sl j.1 * ofc S₀.P j.2.2 * nbT S₀.P Pa (pf (hG H N) (MG (stJ j).s p.1)) (pf (hG H N) (MG (!(stJ j).s) p.1))
            (cr (L.scale Rt.1) (wd s c)) (S₀.W (wd s c)) (e (stJ j).s) (g0 p.1) (stJ j) j.2.2 s (Sa p.1 p.2 s) (ph (Sb p.1 p.2 s))
              (xsF (hG H N) (m0 (stJ j).s) (F (stJ j).s) s) (xsF (hG H N) (m0 (!(stJ j).s)) (F (!(stJ j).s)) s))‖ ≤
        epsC lf sl S₀.P τ τ₂ Bc Bh Yz * (ncl (ca (cellLeft L Rt) (L.scale Rt.1) (wd s c)) (cr (L.scale Rt.1) (wd s c)) (ph (Sa p.1 p.2 s)) *
          ncl (ca (cellLeft L Rt) (L.scale Rt.1) (wd s c)) (cr (L.scale Rt.1) (wd s c)) (ph (Sb p.1 p.2 s))) := by
      rw [hPa]
      exact k0
    rw [e2, hWt p.1 s hs c hcI hA, ← e1] at k1
    -- the terms are those of the expansion
    have t1 : ∀ j, (Xn j).nb L wt p (cel L Rt s c) = nbT S₀.P Pa (pf (hG H N) (MG (stJ j).s p.1)) (pf (hG H N) (MG (!(stJ j).s) p.1))
        (L.scale (cel L Rt s c).1) (wt (cel L Rt s c)) (e (stJ j).s) (g0 p.1) (stJ j) j.2.2 s (Sa p.1 p.2 s) (ph (Sb p.1 p.2 s))
          (xsF (hG H N) (m0 (stJ j).s) (F (stJ j).s) s) (xsF (hG H N) (m0 (!(stJ j).s)) (F (!(stJ j).s)) s) := by
      intro j
      rw [hXn, hCc, hDd]
      exact nb_eq Pa (fun g => pf (hG H N) (MG (stJ j).s g)) (fun g => pf (hG H N) (MG (!(stJ j).s) g)) g0 (stJ j) j.2.2 Sa Sb
        (fun s => xsF (hG H N) (m0 (stJ j).s) (F (stJ j).s) s) (fun s => xsF (hG H N) (m0 (!(stJ j).s)) (F (!(stJ j).s)) s) (e (stJ j).s) wt p s c
    have t2 : ∀ a, fm (L.scale (cel L Rt s c).1) (wt (cel L Rt s c)) (e false) (ma a p (cel L Rt s c)) (sb p (cel L Rt s c)) (Bf false (cel L Rt s c))
        (Bf true (cel L Rt s c)) = Sec7.mnT S₀.P Pa (L.scale (cel L Rt s c).1) (wt (cel L Rt s c)) (e false) (g0 p.1) (fnS S₀.L lf sl a) s (Sa p.1 p.2 s)
          (ph (Sb p.1 p.2 s)) (xsF (hG H N) (m0 false) (F false) s) (xsF (hG H N) (m0 true) (F true) s) := by
      intro a
      have b1 : ma a p (cel L Rt s c) = ph (hsT S₀.P Pa ((fnS S₀.L lf sl a).map (sbt (g0 p.1))) s (Sa p.1 p.2 s)) := by
        rw [hma]
        show ph (hsT S₀.P Pa ((fnS S₀.L lf sl a).map (sbt (g0 p.1))) (dpt Rt (cel L Rt s c)) (Sa p.1 p.2 (dpt Rt (cel L Rt s c)))) = _
        rw [dpt_cel]
      have b2 : sb p (cel L Rt s c) = ph (Sb p.1 p.2 s) := by
        rw [hsb]
        show ph (Sb p.1 p.2 (dpt Rt (cel L Rt s c))) = _
        rw [dpt_cel]
      have c1 := hBf false p.1 s hs c hcI hA
      have c2 := hBf true p.1 s hs c hcI hA
      rw [← e1, e2] at c1 c2
      rw [b1, b2]
      exact fm_cls hr' hadm (e false) (ph_ok _) (ph_ok _) (oB false _) (oB true _) (ph_ok _) (ph_ok _) c1.symm c2.symm
    have k2 : ‖er p (cel L Rt s c)‖ ≤ epsC lf sl S₀.P τ τ₂ Bc Bh Yz * (ncl (cellLeft L (cel L Rt s c)) (L.scale (cel L Rt s c).1) (ph (Sa p.1 p.2 s)) *
        ncl (cellLeft L (cel L Rt s c)) (L.scale (cel L Rt s c).1) (ph (Sb p.1 p.2 s))) := by
      refine le_trans (le_of_eq (congrArg norm ?_)) k1
      rw [her]
      show z p.1 (cel L Rt s c) - (∑ j, κj j * (Xn j).nb L wt p (cel L Rt s c) + ∑ a, sgT lf sl a * fm (L.scale (cel L Rt s c).1) (wt (cel L Rt s c)) (e false)
        (ma a p (cel L Rt s c)) (sb p (cel L Rt s c)) (Bf false (cel L Rt s c)) (Bf true (cel L Rt s c))) = _
      rw [hz0 p.1 s hs c hcI hA p.2 hbl, add_comm, sum_congr rfl fun a _ => congrArg (fun y => sgT lf sl a * y) (t2 a),
        sum_congr rfl fun j _ => congrArg (fun y => κj j * y) (t1 j), hκj]
    have ε0 : 0 ≤ epsC lf sl S₀.P τ τ₂ Bc Bh Yz := by
      have g1 := hUs.hτ
      have g2 := hUs.hτ₂
      have g3 : 0 ≤ Bc := (Real.sqrt_nonneg _).trans hBc
      have g4 : 0 ≤ Bh := (Real.sqrt_nonneg _).trans hBh
      unfold epsC errC
      positivity
    show ‖er p (cel L Rt s c)‖ₑ ≤ ENNReal.ofReal (epsC lf sl S₀.P τ τ₂ Bc Bh Yz) *
      (s1 L (ph (Sa p.1 p.2 (dpt Rt (cel L Rt s c)))) (cel L Rt s c) ^ (1 / 2 : ℝ) * s1 L (ph (Sb p.1 p.2 (dpt Rt (cel L Rt s c)))) (cel L Rt s c) ^ (1 / 2 : ℝ))
    rw [dpt_cel, s1_half (ph_ok _), s1_half (ph_ok _), ← ofReal_norm, ← ENNReal.ofReal_mul (ncl_nonneg _ _ _), ← ENNReal.ofReal_mul ε0]
    exact ENNReal.ofReal_le_ofReal k2
  -- Proposition 7.5
  have hP0 : (0 : ℝ) < S₀.P := Nat.cast_pos.2 (by omega)
  have hκ : ∀ j, ‖κj j‖ₑ ≤ 2 / (((S₀.P : ℝ≥0) : ℝ≥0∞)) := by
    intro j
    have h1 : ‖κj j‖ ≤ 2 / S₀.P := by
      rw [hκj]
      show ‖sgT lf sl j.1 * ofc S₀.P j.2.2‖ ≤ 2 / S₀.P
      rw [norm_mul, sgT_norm, one_mul]
      exact off_coef S₀.P j.2.2
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos hP0, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.coe_natCast]
  have bA : ∀ a, Near.Bud L Rt (bU (nB := nB) L Rt Sd Ac K) (fun p I => s1 L (ma a p I) I) (ENNReal.ofReal Ba) := by
    intro a
    rw [hma]
    exact one_bud hK S1 hBa hBa0.le (J := fun g i s => hsT S₀.P Pa ((fnS S₀.L lf sl a).map (sbt (g0 g))) s (Sa g i s)) fun g i s c =>
      hsT_cell nP lP S₀.P _ s {c} (Sa g i s)
  have bB : Near.Bud L Rt (bU (nB := nB) L Rt Sd Ac K) (fun p I => s1 L (sb p I) I) (ENNReal.ofReal Bb) := by
    rw [hsb]
    exact one_bud hK S1 hBb hBb0.le fun _ _ _ _ => le_rfl
  have ne : ∀ {x : ℝ}, 0 < x → ENNReal.ofReal x ≠ 0 ∧ ENNReal.ofReal x ≠ ⊤ := fun hx => ⟨(ENNReal.ofReal_pos.2 hx).ne', ENNReal.ofReal_ne_top⟩
  exact pair_spl h72 hc0 hC0 hq hq1 hlt hN' hw hRt (P := (S₀.P : ℝ≥0)) (by exact_mod_cast hP) hE hM ht (𝒥 := JJ S₀.L lf sl) (𝒯 := TT lf sl) (X := Xn) hXo
    ENNReal.ofReal_ne_top (ne hBa0) (ne hBb0) (ne bd0) hκ (σt := sgT lf sl) (fun a => le_of_eq (sgT_norm lf sl a)) (e false) (ma := ma) (sb := sb)
    (Bc := fun _ I => Bf false I) (Bd' := fun _ I => Bf true I) (Yc := fun _ I => Yf false I) (Yd := fun _ I => Yf true I) (Uc := fun _ I => Uf false I)
    (Ud := fun _ I => Uf true I) (fun a p I => by
      rw [hma]
      exact ph_ok _) (fun p I => by
      rw [hsb]
      exact ph_ok _) (fun _ I => oY false I) (fun _ I => oY true I) (fun _ I => oU false I) (fun _ I => oU true I) (fun _ I y => eB false I y)
    (fun _ I y => eB true I y) hpr mB mY bA bB (bC false) (bC true) (ne hBa0) (ne hBb0) hCm hduo fun p I _ => by
      rw [her]
      show z p.1 I = _ + _ + (z p.1 I - (_ + _))
      ring

end

end TrilinearHilbert.Manuscript.Core

/-!
# The terms with exactly two sides, for an attempt

* `wo_cel`, `act_cel` — the words and the cells of the uses of an attempt;
* `clr_X` — the basic argument of a cleared slot is `Slot`-shaped, and has the vector of the attempt at every use;
* **`clr_B`** — its physical part is, on the cell, the bar of the basic complement `bF`;
* `clr_V` — the whole output of a refined group at a use is the vector of (14);
* `errC_mono` — monotonicity of the error;
* `sdSt` — the physical side state of a depth.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg Budget crd sgl sgl_norm srch jj)
open Side (pf Cu SideC nst Sepd)
open TagGraph (TagT)
open VonNeumann (nrm Admissible)
open LocalFit (ca cr cr_pos cls CC L2)
open Bands (ncl Bar)
open Near (Ok2 s1 cel ph)
open Sec6 (BCol Ky Vy Vx TreeP ret dL nV)
open Sec7 (emt Abs mba rtA hG Grow lnn UGl UHl lsg Gz Gc Czg CrtZ AcZ m0B mgZ gz_slot mgZ_atC ysA ysA_at UH_ysA side_use cB lcG bG wG msk Crt)
open Sec10 (SegSet wo wT dw wo_app wo_uniq wW wW_eq ca_below rl arg attB attz attD Hs seg_prt attz_phys attz_norm)
open Quasi (qp)
open scoped Classical ENNReal NNReal

noncomputable section

/-! ### Words and cells -/

section Words

variable {L : GridLattice} {V Q : GridCell} {S : Finset GridCell}

theorem wo_cel {s : ℕ} {c : ℤ} (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) : cellInterval L (cel L Q s c) ⊆ cellInterval L Q ∧ wo L Q (cel L Q s c) = wd s c :=
  wo_uniq (cel_left hc).symm (cel_cr hc)

/-- **The cell of an active word** belongs to the set of the attempt. -/
theorem act_cel (hSQ : ∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) {𝒟 : Finset (List Bool)} {s : ℕ} {c : ℤ} (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s))
    (h : wd s c ∈ ret (wT L S Q) 𝒟) : cel L Q s c ∈ S := by
  obtain ⟨⟨I, hI, e⟩, _⟩ := h
  obtain ⟨h1, h2⟩ := wo_cel (L := L) (Q := Q) hc
  rw [← Sec10.wo_inj (hSQ I hI) h1 (e.trans h2.symm)]
  exact hI

/-- The cell of a word. -/
theorem cc_cel {s : ℕ} {c : ℤ} (hc : c ∈ Finset.Ico (0 : ℤ) (2 ^ s)) : CC (cellLeft L Q) (L.scale Q.1) (wd s c) = cellInterval L (cel L Q s c) := by
  unfold LocalFit.CC cellInterval
  rw [cel_left hc, cel_cr hc]

end Words

/-! ### Monotonicity -/

theorem errC_mono {lc ld P : ℕ} {τ τ' τ₂ Bc Bh Yz : ℝ} (h : τ ≤ τ') : errC lc ld P τ τ₂ Bc Bh Yz ≤ errC lc ld P τ' τ₂ Bc Bh Yz := by
  have p2 : ∀ k : ℕ, (0 : ℝ) ≤ 2 ^ k := fun k => pow_nonneg zero_le_two k
  have h1 : (8 * τ + 4 * (Bc * Bh * τ₂)) * Yz ^ 2 ≤ (8 * τ' + 4 * (Bc * Bh * τ₂)) * Yz ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
    (Nat.cast_nonneg _)) (p2 _)) (p2 _)

/-! ### The cleared slots -/

section Clear

variable {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell} {w : GridCell → ℝ → ℝ → ℂ}
  {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
  {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}

/-- **The data of an attempt**, with the lists of the segment. -/
abbrev atD (P Hed Kd : ℕ) (S : Finset GridCell) (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (Q : GridCell)
    (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3) (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool)) :
    Dat (Ky 5 (Hs m₀ K) (Real.exp K)) (Vy (3 * Hs m₀ K)) (ℕ × GroupData) :=
  attD m₀ K P d1 Hed Kd hd L V Q S w σ f G (seg_prt hs.data) hs.data.inh' p X₁ X₂ 𝒟

/-- The columns of an attempt. -/
abbrev atB (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (Q : GridCell) : BCol 5 (Hs m₀ K) (Real.exp K) :=
  attB 5 (Hs m₀ K) (Real.exp K) (seg_prt hs.data) hs.data.inh' σ (wo L V Q)

/-- The tree of an attempt. -/
abbrev atT (P Hed Kd : ℕ) (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (Q : GridCell) (hd : 10 ≤ dL d1 (Hs m₀ K)) : TreeP :=
  (atB hs Q).tree (L.scale Q.1) (Sec6.dM (Hs m₀ K)) Hed Kd (Sec6.pM P (dL d1 (Hs m₀ K))) (dL d1 (Hs m₀ K)) hd

variable {hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃} {hd : 10 ≤ dL d1 (Hs m₀ K)} {p : Fin 3}
  {X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ} {𝒟 : Finset (List Bool)}
  {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))}

/-- The masks of the two root projections of a cleared slot of an attempt. -/
abbrev atM (P Hed Kd : ℕ) (S : Finset GridCell) (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (Q : GridCell)
    (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3) (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    (cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))) (N : ℕ) (s : Fin 4) (o : Bool) :
    ℕ → ℤ → Finset (Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)) :=
  mba (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N (Abs s (cond o True False))

/-- **The basic argument of a cleared slot has the vector of the attempt.** -/
theorem clr_X (hQ : cellInterval L Q ⊆ cellInterval L V) (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) {N h : ℕ} (hN : h ≤ N)
    {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (hG : wd h m ++ wo L V Q ∈ G) {s : Fin 4} (hr : ¬ rl p (σ.symm s)) :
    UGl (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat Gr.hr N h m (xsF (Sec7.hG Gr N) (atM P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N s)
      (emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm s))) h) = (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).z (wd h m) s := by
  have k := Sec7.attz_glob hs hQ hd p X₁ X₂ 𝒟 Gr hN hm hG s
  have e : rtA Gr N s (rl p (σ.symm s)) (f (σ.symm s)) (fun u => arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (u ++ wo L V Q)) h =
      xsF (Sec7.hG Gr N) (atM P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N s) (emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm s))) h := if_neg hr
  rw [e] at k
  exact k

/-- **The physical part of the basic argument** is the bar of the basic complement on the cell. -/
theorem clr_B (hQ : cellInterval L Q ⊆ cellInterval L V) (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) {N h : ℕ} (hN : h ≤ N)
    {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (hG : wd h m ++ wo L V Q ∈ G) {s : Fin 4} (hr : ¬ rl p (σ.symm s)) :
    cls (nrm (ca (cellLeft L Q) (L.scale Q.1) (wd h m)) (cr (L.scale Q.1) (wd h m)) (ph (xsF (Sec7.hG Gr N) (atM P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N s)
      (emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm s))) h))) =
        cls (nrm (ca (cellLeft L Q) (L.scale Q.1) (wd h m)) (cr (L.scale Q.1) (wd h m)) (bF L V f G M M' (σ.symm s) (cel L Q h m))) := by
  have k1 := (Sec7.UG_phys Gr.hr N hm (xsF (Sec7.hG Gr N) (atM P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N s)
    (emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm s))) h)).symm.trans (congrArg (fun y => crd y none) (clr_X hQ Gr hN hm hG hr))
  have k2 := attz_phys (by norm_num : 1 ≤ 5) hs p hG s
  have k3 : arg (cellLeft L V) (L.scale V.1) f G M M' L₂ L₃ K p (σ.symm s) (wd h m ++ wo L V Q) =
      Bar G (cellLeft L V) (L.scale V.1) (f (σ.symm s)) (M (σ.symm s)) (M' (σ.symm s)) (wd h m ++ wo L V Q) := if_neg hr
  rw [k3] at k2
  refine (k1.trans k2).trans (Sec7.cls_cell (L.scale_pos Q.1) (wd h m) (Filter.Eventually.of_forall fun y hy => ?_))
  obtain ⟨g1, g2⟩ := wo_cel (L := L) (Q := Q) hm
  rw [cc_cel hm] at hy
  have e1 : wo L V (cel L Q h m) = wd h m ++ wo L V Q := by rw [wo_app hQ g1, g2]
  unfold bF
  rw [Set.indicator_of_mem hy, e1]

/-- The localized outputs of a leaf of an attempt in the slot `s`. -/
abbrev atL (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N b' c : ℕ) (lf : Leaf) (s : Fin 4) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ)
    (pk : 𝒜 → List ℕ) : LocIn (cellLeft L Q) (L.scale Q.1) (Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' c) :=
  lcG (B := atB hs Q) (T := atT P Hed Kd hs Q hd) (x := X₁) (y := X₂) (a := cellLeft L Q) (r := L.scale Q.1) (W := wW L Q S w)
    (z := attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (Act := ret (wT L S Q) 𝒟) (P := P) Gr N b' c lf s θ pk
      (emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm s)))

/-- The whole output of the refined group `Γ` in the slot `s` at the depth `h`. -/
abbrev atV (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) (N b' c : ℕ) (lf : Leaf) (s : Fin 4) {𝒜 : Type*} [Fintype 𝒜] (θ : 𝒜 → ℂ)
    (pk : 𝒜 → List ℕ) (Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' c) (h : ℕ) :
    LV (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (cellLeft L Q) (L.scale Q.1) :=
  Modes.Zfr (atL Gr N b' c lf s θ pk).hΦ (atL Gr N b' c lf s θ pk).θ (atL Gr N b' c lf s θ pk).bm (atL Gr N b' c lf s θ pk).mkf (atL Gr N b' c lf s θ pk).u
    (atL Gr N b' c lf s θ pk).F Γ h

/-- **The whole output of a refined group at a use.** -/
theorem clr_V (hQ : cellInterval L Q ⊆ cellInterval L V) (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))) {N h b' c : ℕ} (hN : h ≤ N)
    {m : ℤ} (hm : m ∈ Finset.Ico (0 : ℤ) (2 ^ h)) (hG : wd h m ++ wo L V Q ∈ G) {s : Fin 4} (hr : ¬ rl p (σ.symm s)) {lf : Leaf} {𝒜 : Type*} [Fintype 𝒜]
    {θ : 𝒜 → ℂ} {pk : 𝒜 → List ℕ} (h1 : ∀ a, (pk a).length = (lf.wd s).length + 1 ∧ ∀ q ∈ pk a, q < P)
    (h3 : ∀ (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd s).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ a • Catalog.act Pr (Sec7.zw w' (pk a)) x)
    {Γ : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' c} (hC : Czg Γ (wd h m)) :
    UGl (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat Gr.hr N h m (atV Gr N b' c lf s θ pk Γ h) =
      ((atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).loc (wd h m) (cat (wd h m))).zf lf Γ.1.1 s :=
  (Sec7.lc_out (B := atB hs Q) (T := atT P Hed Kd hs Q hd) (x := X₁) (y := X₂) (a := cellLeft L Q) (r := L.scale Q.1) (W := wW L Q S w)
    (z := attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p) (Act := ret (wT L S Q) 𝒟) (P := P) Gr hN hm lf s θ pk
      (emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm s))) hC).trans (Sec7.zf_out Gr hN hm s h1 h3 (G := Γ.1.1) (clr_X hQ Gr hN hm hG hr))

end Clear

/-! ### The side states -/

/-- The physical side state of a depth: the side of the block of this depth. -/
def sdSt {𝒢 : Type*} (K nB : ℕ) (Sd : Fin 4 → 𝒢 → Fin nB → ℕ → ℝ → ℂ) (j : Fin 4) (g : 𝒢) (s : ℕ) : ℝ → ℂ :=
  if h : stdB K s < nB then Sd j g ⟨stdB K s, h⟩ s else fun _ => 0

theorem sdSt_eq {𝒢 : Type*} {K nB : ℕ} (Sd : Fin 4 → 𝒢 → Fin nB → ℕ → ℝ → ℂ) (j : Fin 4) (g : 𝒢) {s : ℕ} {i : Fin nB} (h : stdB K s = i) :
    sdSt K nB Sd j g s = Sd j g i s := by
  have h1 : stdB K s < nB := by
    rw [h]
    exact i.2
  have h2 : (⟨stdB K s, h1⟩ : Fin nB) = i := Fin.ext h
  unfold sdSt
  rw [dif_pos h1, h2]

end

end TrilinearHilbert.Manuscript.Core

/-!
# The hypothesis `hpair` for an attempt

* `crtZ_anc` — the certificates pass to the ancestors;
* `uen_mv` — the square budget of a side does not change when its private coordinates are changed;
* **`pair_att`** — for a leaf of an attempt (`attempt_loc`) and two side slots `ja`, `jb` whose complementary slots are basic, the cell sums of the form
  of the two sides and of the two whole outputs split into an absolute part and a powered part.  The helper closure is that of `side_use`, taken for the sides of
  this leaf, and the error of Lemma 6.9 is the constant `epsC` with `τ = e^{-X}`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg Budget sgl sgl_norm srch)
open Side (pf Cu SideC nst Sepd)
open TagGraph (TagT)
open VonNeumann (nrm)
open LocalFit (ca cr cr_pos cls CC)
open Bands (ncl)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel ph ph_ok fm Spl L72 nb19 cost3)
open Sec6 (Ky Vy Vx TreeP ret dL nV)
open Sec7 (att_size emt hG Grow lnn Gz Gc Czg CrtZ AcZ mgZ gz_slot mgZ_atC ysA ysA_at UH_ysA side_use cB bG wG msk Crt hdat)
open Sec10 (SegSet wo wT wW_eq rl Hs Ys attz_norm)
open Quasi (qp)
open scoped Classical ENNReal NNReal

noncomputable section

theorem crtZ_anc {κ 𝒱 : Type*} {S : Dat κ 𝒱 (ℕ × GroupData)} {T : TreeP} {H N b' c : ℕ} {l w : ℝ} (hw : 0 < w) (G : Gz T H N b' c) (r t : ℕ)
    (h : r ≤ t) (x : ℝ) (hc : CrtZ S G t (gi l w t x)) : CrtZ S G r (gi l w r x) := by
  induction t, h using Nat.le_induction with
  | base => exact hc
  | succ n _ ih =>
    refine ih ?_
    rw [gi_half hw n x]
    exact Sec7.crtZ_up hc

/-- **The square budget of a side** after its private coordinates are changed. -/
theorem uen_mv {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {S : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {K nB d : ℕ} (d' : ℕ)
    {F : 𝒢 → Fin nB → ℕ → LV d (cellLeft L Rt) (L.scale Rt.1)} {B : ℝ} (h : UEn Rt S Ac K F B) :
    UEn Rt S Ac K (fun g i s => mvL d d' (cellLeft L Rt) (L.scale Rt.1) (F g i s)) B :=
  le_trans (sum_le_sum fun p _ => sum_le_sum fun I _ => ENNReal.ofReal_le_ofReal (mv_cut_le d' _ _ (F p.1 p.2 (dpt Rt I)))) h

set_option maxHeartbeats 2000000 in
/-- **The terms with exactly two sides of one leaf of an attempt.** -/
theorem pair_att (Dk : ℝ) (K₀ Kn : ℕ) : ∃ Kh : ℕ, ∀ {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell}
    {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
    {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
    (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))},
    cellInterval L Q ⊆ cellInterval L V → wo L V Q ∈ G → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) →
    ∀ (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))),
    -- the conditions of the attempt
    (∀ u ∈ ret (wT L S Q) 𝒟, ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u) →
    ∀ {Hm : ℝ} {Mz Nv : ℕ} {Dn n₀ Z₀ X : ℝ}, Hm ≤ (atT P Hed Kd hs Q hd).Hm → 0 < Dn →
    (∀ i : Fin 4, ¬ rl p i → (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Ok Subtype.val (σ i) 5 (3 * Hs m₀ K) Mz Nv Dk Dn n₀ Z₀ Hm) →
    Budget K₀ X ((dL d1 (Hs m₀ K)) ^ 30) P (3 * Hs m₀ K) Mz Nv Dn n₀ Z₀ → ∀ {nn : ℕ → ℝ} {τ₂ : ℝ}, 0 ≤ τ₂ → 1 ≤ nn ((dL d1 (Hs m₀ K)) ^ 30 + 4) →
    (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Mcl Subtype.val 5 (3 * Hs m₀ K) Nv Dk Dn n₀ X Kn nn cat τ₂ → Vy (3 * Hs m₀ K) →
    -- the leaf and the four slots
    ∀ {u₀ : Fin 4} {lf : Leaf}, lf ∈ srch (Nat.clog 2 ((dL d1 (Hs m₀ K)) ^ 30)) 1 ((dL d1 (Hs m₀ K)) ^ 30) u₀ none (fun _ => []) →
    ∀ {sl : Bool → Fin 4} {ja jb : Fin 4} {e : Bool → Equiv.Perm (Fin 4)}, (∀ o, e o ja = 0 ∧ e o jb = 1 ∧ e o (sl o) = 2 ∧ e o (sl (!o)) = 3) →
    (∀ o, ¬ rl p (σ.symm (sl o))) →
    -- the groups and the uses
    ∀ {N b' : ℕ} {Sd : Finset ℕ} {Ac : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℤ → Prop} {nB Kb : ℕ}, 1 ≤ K → 1 ≤ Kb → 2 ≤ P →
    (∀ s ∈ Sd, 4 * Kb ≤ s) → (∀ s ∈ Sd, stdB Kb s < nB) → (∀ s ∈ Sd, s ≤ N) → (∀ g s c, Ac g s c → AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g s c) →
    ∀ {N' : ℕ}, (∀ q, CellDepthRange (bU (nB := nB) L Q Sd Ac Kb q) N') →
    -- the catalogues
    ∀ {D : ℝ} {Qn Nc : ℕ}, 2 ≤ D → (∀ i u, ((atB hs Q).ls i u).length ≤ Qn) → (∀ u, (cat u).length ≤ Nc) → cB 5 (Hs m₀ K) + 1 ≤ D →
    ((4 * Qn + Nc : ℕ) : ℝ) ≤ D → max (Real.exp K) 1 ≤ D →
    (∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀) →
    -- the whole outputs
    ∀ {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ},
    (∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P) →
    (∀ i (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ i a • Catalog.act Pr (Sec7.zw w' (pk i a)) x) →
    -- the sides
    ∀ {da : Fin 4 → ℕ} {Ps : ∀ j, Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → Fin nB → ℕ → LV (da j) (cellLeft L Q) (L.scale Q.1)} {Ea Ba : ℝ}, 0 ≤ Ea →
    0 < Ba → (∀ j, SideC (fun g s => {c | Ac g s c}) (fun g => CrtZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g) (bSt (nB := nB) Kb)
      (fun i : Fin nB => (stdS Kb).ub i) Kb 5 Ea (Ps j)) → (∀ j, UEn Q Sd Ac Kb (Ps j) Ba) →
    -- the constants
    ∀ {pe q : ℝ} {Cq : ℝ≥0∞}, L72 q c0 C0 4 Cq → 0 < c0 → 1 ≤ C0 → 2 / 3 ≤ pe → pe ≤ 1 → ∀ {nc : ℕ}, nst (Nat.clog 2 Kb) (Nat.clog 2 (5 * Kb)) ≤ nc →
    ∀ {E Mn t : ℝ≥0}, E ≠ 0 → 1 ≤ Mn → 1 ≤ t → nc * (nc * nEa P Kb (lnn lf sl) 1 Ea) ≤ ((P : ℝ≥0) : ℝ) * E * L.scale Q.1 →
    nc * (nc * Ea) ≤ E * L.scale Q.1 → ∀ {Vm : ℝ},
    ∑ q : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col × Fin nB, volume (⋃ I ∈ bU L Q Sd Ac Kb q, cellInterval L I) ≤ ENNReal.ofReal (Vm * L.scale Q.1) →
    0 ≤ Vm → nc * (nc * Vm) ≤ Mn →
    ∃ 𝒞 : Finset GridCell, (∀ D ∈ 𝒞, cellInterval L D ⊆ cellInterval L Q) ∧
      ∑ D ∈ 𝒞, ENNReal.ofReal (L.scale D.1) ≤
        (7 * Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf sl) + 3 * (Fintype.card (TT lf sl) * 2)) * (ENNReal.ofReal (L.scale Q.1) / t) ∧
      Spl L 𝒞 (univ.biUnion (useC L Q Sd Ac)) pe (Near.gsm (useC L Q Sd Ac) fun g I => fm (L.scale I.1) (w I) (e false)
          (sdSt Kb nB (fun j g i s => ph (Ps j g i s)) ja g (dpt Q I)) (sdSt Kb nB (fun j g i s => ph (Ps j g i s)) jb g (dpt Q I))
          (ph (atV Gr N b' lf.col lf (sl false) (θ (sl false)) (pk (sl false)) g (dpt Q I)))
          (ph (atV Gr N b' lf.col lf (sl true) (θ (sl true)) (pk (sl true)) g (dpt Q I))))
        ((Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf sl) * nb19 q c0 C0 Kb N' Cq (ENNReal.ofReal 4) (P : ℝ≥0) E Mn t +
          (ENNReal.ofReal (epsC lf sl P (Real.exp (-X)) τ₂ (√(Dn * nn ((dL d1 (Hs m₀ K)) ^ 30 + 4))) (√(Dn * qp Kh X)) (Ys m₀ K)) +
            Fintype.card (TT lf sl) * ENNReal.ofReal η) * (ENNReal.ofReal Ba * ENNReal.ofReal Ba) ^ (1 / 2 : ℝ)) * ENNReal.ofReal (L.scale Q.1))
        ((Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf sl) * cost3 pe t (ENNReal.ofReal (kernelBound C0) * (4 * ENNReal.ofReal 4)) (ENNReal.ofReal Ba)
            (ENNReal.ofReal Ba) ((ENNReal.ofReal 4 + Kb) * ENNReal.ofReal (bdC D (lnn lf sl) Kb P)) +
          (Fintype.card (TT lf sl) * 2) * cost3 pe t (ENNReal.ofReal (kernelBound C0) * 4 ^ (1 / 2 : ℝ)) (ENNReal.ofReal Ba) (ENNReal.ofReal Ba)
            (ENNReal.ofReal K)) * ENNReal.ofReal (L.scale Q.1)) := by
  obtain ⟨Kh, HU⟩ := side_use Dk K₀ Kn
  refine ⟨Kh, ?_⟩
  intro c0 C0 qe η K N₁ L V Q S₀ S w σ f Y G M M' L₂ L₃ m₀ P d1 Hed Kd b hs hd p X₁ X₂ 𝒟 cat hQ hGQ hSS hSQ Gr hbad Hm Mz Nv Dn n₀ Z₀ X hHm hDn hOk
    hBud nn τ₂ hτ₂ hnn hMcl v₀ u₀ lf hlf sl ja jb e he hrl N b' Sd Ac nB Kb hK hKb hP S1 hlt hSN hAc N' hN' D Qn Nc hD hQn hNc hD1 hD2 hD3 hsep 𝒜 _ θ pk h1 h3
    da Ps Ea Ba hEa hBa hSC hUE pe q Cq h72 hc0 hC0 hq hq1 nc hnc E Mn t hE hM ht kA kB Vm hVm hV0 kM
  have hr := L.scale_pos Q.1
  -- the slots are different
  have inj : ∀ {o : Bool} {x y : Fin 4}, x = y → e o x = e o y := fun h => congrArg _ h
  have n1 : ja ≠ jb := fun h => by
    have := (he false).1.symm.trans ((inj h).trans (he false).2.1)
    exact absurd this (by decide)
  have n2 : ∀ o, sl o ≠ ja := fun o h => by
    have := (he o).2.2.1.symm.trans ((inj h).trans (he o).1)
    exact absurd this (by decide)
  have n3 : ∀ o, sl o ≠ jb := fun o h => by
    have := (he o).2.2.1.symm.trans ((inj h).trans (he o).2.1)
    exact absurd this (by decide)
  have n4 : sl false ≠ sl true := fun h => by
    have h' : e false (sl true) = 3 := (he false).2.2.2
    have := (he false).2.2.1.symm.trans ((inj h).trans h')
    exact absurd this (by decide)
  -- the uses
  have hw1 : ∀ {g s c}, Ac g s c → c ∈ Finset.Ico (0 : ℤ) (2 ^ s) ∧ wd s c ∈ ret (wT L S Q) 𝒟 ∧ g.1.1 ∈ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).gr (wd s c) ∧
      Czg g (wd s c) := fun h => hAc _ _ _ h
  have hw2 : ∀ {g s c}, Ac g s c → wd s c ++ wo L V Q ∈ G := fun h => Sec7.att_word hs hQ hSS hSQ (hw1 h).2.1
  have hw3 : ∀ {g s c}, Ac g s c → cel L Q s c ∈ S := fun h => act_cel hSQ (hw1 h).1 (hw1 h).2.1
  have hin : ∀ g, ∀ I ∈ useC L Q Sd Ac g, I ∈ S := by
    intro g I hI
    obtain ⟨s, _, c, _, hA, rfl⟩ := mem_useC.1 hI
    exact hw3 hA
  have hinB : ∀ (r : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col × Fin nB), ∀ I ∈ bU L Q Sd Ac Kb r, I ∈ S := fun r I hI => hin r.1 I (mem_filter.1 hI).1
  -- the helper closure
  obtain ⟨Sv, hSv⟩ : ∃ Sv : Fin 4 → Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℝ → ℂ, Sv = sdSt Kb nB fun j g i s => ph (Ps j g i s) := ⟨_, rfl⟩
  obtain ⟨nh, hcat, ge, Ht, τ, hc, u1, u2, u3, u4, u5⟩ := HU (B := atB hs Q) (T := atT P Hed Kd hs Q hd) (x := X₁) (y := X₂) (a := cellLeft L Q)
    (r := L.scale Q.1) (att_size hs d1) hbad hHm (hOk 0 (Sec10.rl_0 p)) hBud hτ₂ hnn hMcl v₀
    (fun G : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col => G.1.1) Ac Sv
  have huq : ∀ (G G' : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col) (h : ℕ) (m : ℤ), Ac G h m → Ac G' h m → G.1.1 = G'.1.1 → G = G' :=
    fun G G' h m a1 a2 e' => Sec7.acz_uniq G G' h m (hAc _ _ _ a1) (hAc _ _ _ a2) e'
  -- the sides without private coordinates
  obtain ⟨dh, hdh⟩ : ∃ dh, dh = Sec7.gd (hdat (rt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) (cellLeft L Q) (L.scale Q.1)) cat) hcat N := ⟨_, rfl⟩
  have clP : ∀ j g i s u, cls (nrm (ca (cellLeft L Q) (L.scale Q.1) u) (cr (L.scale Q.1) u) (ph (mvL (da j) dh (cellLeft L Q) (L.scale Q.1) (Ps j g i s)))) =
      cls (nrm (ca (cellLeft L Q) (L.scale Q.1) u) (cr (L.scale Q.1) u) (ph (Ps j g i s))) := fun j g i s u =>
    Sec7.cls_cell hr u (by
      filter_upwards [mv_ph dh (Ps j g i s)] with y hy _
      exact hy)
  have hYall : ∀ (j : Fin 4) {g s c}, Ac g s c → ∀ i : Fin nB, stdB Kb s = i → ∀ {k : Fin Nv}, ge (wd s c) k = g.1.1 →
      ysA (Ky 5 (Hs m₀ K) (Real.exp K)) (cellLeft L Q) (L.scale Q.1) ge (fun G : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col => G.1.1) Ac Sv (wd s c) (k, j) =
        sgl none (cls (nrm (ca (cellLeft L Q) (L.scale Q.1) (wd s c)) (cr (L.scale Q.1) (wd s c)) (ph (Ps j g i s)))) := by
    intro j g s c hA i hi k hk
    have k1 := ysA_at (κ := Ky 5 (Hs m₀ K) (Real.exp K)) (a := cellLeft L Q) (r := L.scale Q.1) (Sv := Sv) huq (hw1 hA).1 hA hk j
    rw [hSv, sdSt_eq _ j g hi] at k1
    rw [hSv]
    exact k1
  subst hdh
  -- the constants
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hYz : ∀ u s, ‖(atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).z u s‖ ≤ Ys m₀ K := fun u s => attz_norm hs hQ p u s
  have crtW : ∀ {g : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col} {s c}, CrtZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g s c → wd s c ++ wo L V Q ∈ G := by
    rintro g s c ⟨t, a1, a2, a3, _, _⟩
    have a4 := Sec7.att_word hs hQ hSS hSQ a1
    refine Sec7.suf_mem hs.parent ?_ a4
    obtain ⟨t', ht'⟩ := Sec6.sfx_suffix t s
    rw [a3] at ht'
    refine ⟨t', ?_⟩
    rw [← List.append_assoc]
    exact congrArg (· ++ wo L V Q) ht'
  have key := hpair_leaf (S₀ := atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) (Rt := Q) (cat := cat) (hcat := hcat) (N := N) (Sd := Sd) (Ac := Ac) (K := Kb) (nB := nB)
    h72 hc0 hC0 hq hq1 (g0 := fun G : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col => G.1.1)
    (Use := fun g => CrtZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g) hKb S1 hlt hSN (fun g s c hA => Sec7.acz_crt (hAc g s c hA))
    (fun g r t hrt x hc' => crtZ_anc hr g r t hrt x hc') hN' (wt := w) (fun g I hI => hs.adm I (hSS (hin g I hI))) (fun g I hI => hSQ I (hin g I hI))
    (fun g s _ c hcI hA => by
      obtain ⟨_, g2⟩ := wo_cel (L := L) (Q := Q) hcI
      have g3 := wW_eq (w := w) hSQ (hw3 hA)
      rw [g2] at g3
      exact g3) Gr hc (fun u i t' p' p'' hp => Sec7.fil_pad u i hp t') hP (gg := 5) (Hh := 3 * Hs m₀ K) (M := Mz) (Nv := Nv)
    (n := Nat.clog 2 ((dL d1 (Hs m₀ K)) ^ 30)) (Ht := Ht) (mm := 2 * (Nat.clog 2 ((dL d1 (Hs m₀ K)) ^ 30) + 1)) (D₀ := Dk) (Dn := Dn) (n₀ := n₀) (Z₀ := Z₀)
    (Hm := Hm) (τ := τ) (τ₂ := τ₂) (ge := ge) (nn := nn) (nh := nh) (v₀ := v₀)
    (ys := ysA (Ky 5 (Hs m₀ K) (Real.exp K)) (cellLeft L Q) (L.scale Q.1) ge (fun G : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col => G.1.1) Ac Sv)
    (u₀ := u₀) (lf := lf) he (fun g i s => mvL (da ja) _ (cellLeft L Q) (L.scale Q.1) (Ps ja g i s))
    (fun g i s => mvL (da jb) _ (cellLeft L Q) (L.scale Q.1) (Ps jb g i s))
    (fun g s hsS c hcI hA i hi => by
      obtain ⟨_, w2, w3, _⟩ := hw1 hA
      obtain ⟨k, hk⟩ := u4 _ w2 _ w3
      have y1 := hYall ja hA i hi hk
      refine ⟨k, u5 k (fun o => ?_) w2 hlf w3 n1 n2 n3 n4, ?_, ?_⟩
      · have o1 := hOk (σ.symm (sl o)) (hrl o)
        rw [Equiv.apply_symm_apply] at o1
        exact o1
      · refine UH_ysA (S := atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) (g0 := fun G : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col => G.1.1) hr N huq hcI hA hk ja
          (mv_priv _ (Ps ja g i s)) ?_
        filter_upwards [mv_ph _ (Ps ja g i s)] with y hy _
        rw [hSv, sdSt_eq _ ja g hi]
        exact hy
      · rw [y1, sgl_norm]
        exact le_of_eq (congrArg norm (clP ja g i s (wd s c)).symm)) (D := D) hD
    (MG := fun o => mgZ (T := atT P Hed Kd hs Q hd) (atB hs Q) X₁ X₂ (cellLeft L Q) (L.scale Q.1) (Sec10.wW L Q S w) (Sec10.attz 5 (Hs m₀ K) (Real.exp K) L V Q σ f G M M' L₂ L₃ K p)
      (ret (wT L S Q) 𝒟) P cat N b' lf.col (sl o)) (m0 := fun o => atM P Hed Kd S hs Q hd p X₁ X₂ 𝒟 cat N (sl o))
    (fun o => gz_slot Gr hQn hNc hD1 hD2 hD3 (sl o) (hsep (sl o))) (fun o g s hsS c hcI hA => mgZ_atC Gr (hSN s hsS) hcI (sl o) (hw1 hA).2.2.2)
    (fun o => emt _ (cellLeft L Q) (L.scale Q.1) (f (σ.symm (sl o))))
    (fun o => (Sec7.att_nF hs hQ hGQ (σ.symm (sl o)) _).trans (le_of_eq (one_mul _)))
    (fun o g s c hcI hc' => by
      obtain ⟨c₁, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Ico.1 hcI).1
      have c2 : c₁ < 2 ^ s := by exact_mod_cast (Finset.mem_Ico.1 hcI).2
      have x1 := Modes.lpt_root (l := cellLeft L Q) hr c2
      have x2 := Modes.gi_lpt (l := cellLeft L Q) hr s (c₁ : ℤ)
      have x3 := Sec7.att_cell hs hQ (σ.symm (sl o)) x1 (s := s) (by
        rw [x2]
        exact crtW hc') (le_refl s) (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
      rw [x2] at x3
      exact x3) (fun o g s hsS c hcI hA => clr_X hQ Gr (hSN s hsS) hcI (hw2 hA) (hrl o))
    (fun o g s => atV Gr N b' lf.col lf (sl o) (θ (sl o)) (pk (sl o)) g s)
    (fun o g s hsS c hcI hA => clr_V hQ Gr (hSN s hsS) hcI (hw2 hA) (hrl o) (h1 (sl o)) (h3 (sl o)) (hw1 hA).2.2.2) le_rfl
    (Bh := √(Dn * qp Kh X)) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left u1 hDn.le)) (fun o _ s _ c _ _ => hYz (wd s c) (sl o)) hEa hEa
    (sideC_mv _ (hSC ja)) (sideC_mv _ (hSC jb)) hBa hBa (uen_mv _ (hUE ja)) (uen_mv _ (hUE jb))
    (Bf := fun o I => bF L V f G M M' (σ.symm (sl o)) I) (Uf := fun o I => uF L V f L₂ L₃ K (σ.symm (sl o)) I)
    (Yf := fun o I => yF L V f G M M' L₂ L₃ K (σ.symm (sl o)) I) (fun o I => yF_ok hs _ I) (fun o I => uF_ok hs _ I) (fun o I y => bF_eq _ I y)
    (fun o g s hsS c hcI hA => clr_B hQ Gr (hSN s hsS) hcI (hw2 hA) (hrl o)) (η := ENNReal.ofReal η) (m₄ := 4) (Cm := ENNReal.ofReal K)
    (fun r I hI f' h' hf' hh' => full_pair hc0 hC0 hs (hSS (hinB r I hI)) (e false) hf' hh' fun h => n4 (σ.symm.injective h))
    (fun r I hI => bF_sup hs _ (hSS (hinB r I hI))) (fun r I hI => yF_sup hs _ (hSS (hinB r I hI)))
    (fun o => uF_bus hs hQ hGQ _ fun r I hI => hSQ I (hinB r I hI)) ⟨(ENNReal.ofReal_pos.2 hKr).ne', ENNReal.ofReal_ne_top⟩ hnc hE hM ht kA kB hVm hV0 kM
    (z := fun g I => fm (L.scale I.1) (w I) (e false) (sdSt Kb nB (fun j g i s => ph (Ps j g i s)) ja g (dpt Q I))
      (sdSt Kb nB (fun j g i s => ph (Ps j g i s)) jb g (dpt Q I))
      (ph (atV Gr N b' lf.col lf (sl false) (θ (sl false)) (pk (sl false)) g (dpt Q I)))
      (ph (atV Gr N b' lf.col lf (sl true) (θ (sl true)) (pk (sl true)) g (dpt Q I))))
    (fun g s hsS c hcI hA i hi => by
      have c1 := fun j => clP j g i s (wd s c)
      rw [cel_cr hcI, ← cel_left hcI] at c1
      have q2 := Sec10.adm_cell hc0 hC0 (hs.adm _ (hSS (hw3 hA)))
      have q3 := fm_cls4 (L.scale_pos (cel L Q s c).1) q2 (e false) (ph_ok (Ps ja g i s)) (ph_ok (Ps jb g i s))
        (ph_ok (atV Gr N b' lf.col lf (sl false) (θ (sl false)) (pk (sl false)) g s)) (ph_ok (atV Gr N b' lf.col lf (sl true) (θ (sl true)) (pk (sl true)) g s))
        (ph_ok (mvL (da ja) _ (cellLeft L Q) (L.scale Q.1) (Ps ja g i s))) (ph_ok (mvL (da jb) _ (cellLeft L Q) (L.scale Q.1) (Ps jb g i s)))
        (ph_ok (atV Gr N b' lf.col lf (sl false) (θ (sl false)) (pk (sl false)) g s)) (ph_ok (atV Gr N b' lf.col lf (sl true) (θ (sl true)) (pk (sl true)) g s))
        (c1 ja).symm (c1 jb).symm rfl rfl
      show fm (L.scale (cel L Q s c).1) (w (cel L Q s c)) (e false) (sdSt Kb nB (fun j g i s => ph (Ps j g i s)) ja g (dpt Q (cel L Q s c)))
        (sdSt Kb nB (fun j g i s => ph (Ps j g i s)) jb g (dpt Q (cel L Q s c)))
        (ph (atV Gr N b' lf.col lf (sl false) (θ (sl false)) (pk (sl false)) g (dpt Q (cel L Q s c))))
        (ph (atV Gr N b' lf.col lf (sl true) (θ (sl true)) (pk (sl true)) g (dpt Q (cel L Q s c)))) = _
      rw [dpt_cel, sdSt_eq _ ja g hi, sdSt_eq _ jb g hi]
      exact q3)
  obtain ⟨𝒞, k1, k2, k3⟩ := key
  refine ⟨𝒞, k1, k2, Near.spl_le k3 ?_ le_rfl⟩
  refine mul_le_mul_left (add_le_add le_rfl (mul_le_mul_left (add_le_add (ENNReal.ofReal_le_ofReal (errC_mono u3)) le_rfl) _)) _

end

end TrilinearHilbert.Manuscript.Core

/-!
# The six patterns with exactly two sides

* `gb` — the slots of a pattern by role: the two sides, and the two cleared slots in either order; `eb` — the permutations; `eb_ok`;
* `bx4_fm` — the form of a pattern is the form by role;
* **`pat_two`** — a pattern with two basic cleared slots, from the estimate of the form with the vector functions of the sides (`pair_att`);
* **`pat_roll`** — a pattern in which the rolling role is one of the cleared slots: there the whole output is a side, and the term has three sides;
* **`pats_all`** — the sum over the six patterns, as in the hypothesis `hpair` of `leaf_bound`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open VonNeumann (nrm Admissible)
open LocalFit (cls L2)
open Decomposition (ν0)
open Near (Ok2 s1 cel dpt dpt_cel fm ro bx4 pb tr4 gsm gsm_congr Spl spl_congr spl_sum spl_mono spl_le tri_slot tri_spl biU_len cost3)
open scoped Classical ENNReal NNReal

noncomputable section

/-! ### The slots of a pattern -/

/-- The slots of a pattern by role: the two sides, the cleared slot `o`, and the other cleared slot. -/
def gb : Fin 6 → Bool → Fin 4 → Fin 4
  | 0, false => ![0, 1, 2, 3]
  | 0, true => ![0, 1, 3, 2]
  | 1, false => ![0, 2, 1, 3]
  | 1, true => ![0, 2, 3, 1]
  | 2, false => ![0, 3, 1, 2]
  | 2, true => ![0, 3, 2, 1]
  | 3, false => ![1, 2, 0, 3]
  | 3, true => ![1, 2, 3, 0]
  | 4, false => ![1, 3, 0, 2]
  | 4, true => ![1, 3, 2, 0]
  | 5, false => ![2, 3, 0, 1]
  | 5, true => ![2, 3, 1, 0]

theorem gb_inj : ∀ (b : Fin 6) (o : Bool) (i j : Fin 4), gb b o i = gb b o j → i = j := by decide

theorem gb_pb : ∀ b : Fin 6, pb b (gb b false 0) = true ∧ pb b (gb b false 1) = true ∧ pb b (gb b false 2) = false ∧ pb b (gb b false 3) = false := by
  decide

theorem gb_flip : ∀ (b : Fin 6) (o : Bool), gb b o 0 = gb b false 0 ∧ gb b o 1 = gb b false 1 ∧ gb b (!o) 2 = gb b o 3 := by decide

/-- The role of a slot. -/
def eb (b : Fin 6) (o : Bool) : Equiv.Perm (Fin 4) :=
  (Equiv.ofBijective (gb b o) (Finite.injective_iff_bijective.1 fun i j h => gb_inj b o i j h)).symm

theorem eb_gb (b : Fin 6) (o : Bool) (i : Fin 4) : eb b o (gb b o i) = i := Equiv.ofBijective_symm_apply_apply (gb b o) _ i

/-- The cleared slots of a pattern. -/
def slb (b : Fin 6) (o : Bool) : Fin 4 := gb b o 2

theorem eb_ok (b : Fin 6) (o : Bool) : eb b o (gb b false 0) = 0 ∧ eb b o (gb b false 1) = 1 ∧ eb b o (slb b o) = 2 ∧ eb b o (slb b (!o)) = 3 := by
  obtain ⟨h1, h2, h3⟩ := gb_flip b o
  refine ⟨?_, ?_, eb_gb b o 2, ?_⟩
  · rw [← h1]
    exact eb_gb b o 0
  · rw [← h2]
    exact eb_gb b o 1
  · show eb b o (gb b (!o) 2) = 3
    rw [h3]
    exact eb_gb b o 3

theorem slb_true (b : Fin 6) : slb b true = gb b false 3 := (gb_flip b false).2.2

/-- **The form of a pattern by role.** -/
theorem bx4_fm (r : ℝ) (W : ℝ → ℝ → ℂ) (b : Fin 6) (S V : Fin 4 → ℝ → ℂ) : fourLinearLocalForm r W (bx4 (pb b) S V) =
    fm r W (eb b false) (S (gb b false 0)) (S (gb b false 1)) (V (slb b false)) (V (slb b true)) := by
  obtain ⟨p0, p1, p2, p3⟩ := gb_pb b
  have key : ∀ i : Fin 4, bx4 (pb b) S V (gb b false i) = ro (S (gb b false 0)) (S (gb b false 1)) (V (slb b false)) (V (slb b true)) i := by
    intro i
    match i with
    | 0 =>
      show cond (pb b (gb b false 0)) (S (gb b false 0)) (V (gb b false 0)) = S (gb b false 0)
      rw [p0]
      rfl
    | 1 =>
      show cond (pb b (gb b false 1)) (S (gb b false 1)) (V (gb b false 1)) = S (gb b false 1)
      rw [p1]
      rfl
    | 2 =>
      show cond (pb b (gb b false 2)) (S (gb b false 2)) (V (gb b false 2)) = V (gb b false 2)
      rw [p2]
      rfl
    | 3 =>
      show cond (pb b (gb b false 3)) (S (gb b false 3)) (V (gb b false 3)) = V (slb b true)
      rw [p3, slb_true]
      rfl
  refine congrArg (fourLinearLocalForm r W) (funext fun k => ?_)
  have h1 : gb b false (eb b false k) = k := (Equiv.ofBijective (gb b false) (Finite.injective_iff_bijective.1 fun i j h => gb_inj b false i j h)).apply_symm_apply k
  have h2 := key (eb b false k)
  rw [h1] at h2
  exact h2

/-! ### The estimates of the patterns -/

section Patterns

variable {L : GridLattice} {Rt : GridCell} {𝒢 : Type*} [Fintype 𝒢] {Sd : Finset ℕ} {Ac : 𝒢 → ℕ → ℤ → Prop} {q c0 C0 : ℝ} {wt : GridCell → ℝ → ℝ → ℂ}
  {V P : Fin 4 → 𝒢 → ℕ → ℝ → ℂ}

/-- **A pattern with two basic cleared slots.**  `A` are functions which agree with the sides almost everywhere on the cells of the uses. -/
theorem pat_two (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hw : ∀ g, ∀ I ∈ useC L Rt Sd Ac g, AdmissibleKernel L I c0 C0 (wt I)) (hV : ∀ k g s, Ok2 (V k g s))
    (hP : ∀ k, PSide Sd (P k)) (hPf : ∀ k g s, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≠ ⊤) {A : Fin 4 → 𝒢 → ℕ → ℝ → ℂ} (hA : ∀ k g s, Ok2 (A k g s)) (b : Fin 6)
    (hAP : ∀ k, pb b k = true → ∀ g, ∀ s ∈ Sd, ∀ c, Ac g s c → ∀ᵐ y ∂(volume : Measure ℝ), y ∈ cellInterval L (cel L Rt s c) → A k g s y = P k g s y)
    {𝒟 : Finset GridCell} {Ab Pw : ℝ≥0∞} (h : Spl L 𝒟 (univ.biUnion (useC L Rt Sd Ac)) q (gsm (useC L Rt Sd Ac) fun g I =>
      fm (L.scale I.1) (wt I) (eb b false) (A (gb b false 0) g (dpt Rt I)) (A (gb b false 1) g (dpt Rt I)) (V (slb b false) g (dpt Rt I))
        (V (slb b true) g (dpt Rt I))) Ab Pw) :
    Spl L 𝒟 (univ.biUnion (useC L Rt Sd Ac)) q (gsm (useC L Rt Sd Ac) fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
      (bx4 (pb b) (fun k => sdC L Rt (P k) g I) fun k => V k g (dpt Rt I))) Ab Pw := by
  refine spl_congr (fun I _ => gsm_congr (fun g I hI => ?_) I) h
  have hr := L.scale_pos I.1
  have hadm := Sec10.adm_cell hc0 hC0 (hw g I hI)
  rw [bx4_fm]
  obtain ⟨p0, p1, _, _⟩ := gb_pb b
  have hk : ∀ k, pb b k = true → cls (nrm (cellLeft L I) (L.scale I.1) (sdC L Rt (P k) g I)) = cls (nrm (cellLeft L I) (L.scale I.1) (A k g (dpt Rt I))) := by
    intro k hk
    obtain ⟨s, hs, c, _, hAc, rfl⟩ := mem_useC.1 hI
    rw [dpt_cel]
    have k1 := hAP k hk g s hs c hAc
    -- the words of length zero describe the cell itself
    have z1 : LocalFit.cr (L.scale (cel L Rt s c).1) [] = L.scale (cel L Rt s c).1 := by
      show L.scale (cel L Rt s c).1 * (1 / 2) ^ 0 = L.scale (cel L Rt s c).1
      rw [pow_zero, mul_one]
    have z2 : LocalFit.ca (cellLeft L (cel L Rt s c)) (L.scale (cel L Rt s c).1) [] = cellLeft L (cel L Rt s c) := by
      have h2 : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) (2 ^ 0) := Finset.mem_Ico.2 ⟨le_rfl, by norm_num⟩
      have h3 := (Sec7.cell_gen (a := cellLeft L (cel L Rt s c)) (r := L.scale (cel L Rt s c).1) h2).1
      have h4 : wd 0 (0 : ℤ) = [] := rfl
      rw [h4] at h3
      rw [← h3]
      show cellLeft L (cel L Rt s c) + ((0 : ℤ) : ℝ) * gs (L.scale (cel L Rt s c).1) 0 = cellLeft L (cel L Rt s c)
      rw [Int.cast_zero, zero_mul, add_zero]
    have k2 := Sec7.cls_cell (a := cellLeft L (cel L Rt s c)) hr [] (f := sdC L Rt (P k) g (cel L Rt s c)) (h := A k g s) (by
      filter_upwards [k1] with y hy hy'
      have hy2 : y ∈ cellInterval L (cel L Rt s c) := by
        unfold LocalFit.CC at hy'
        rw [z1, z2] at hy'
        exact hy'
      unfold sdC
      rw [Set.indicator_of_mem hy2, dpt_cel]
      exact (hy hy2).symm)
    rw [z1, z2] at k2
    exact k2
  exact fm_cls4 hr hadm (eb b false) (sdC_ok (hP _) (hPf _) g I) (sdC_ok (hP _) (hPf _) g I) (hV _ g _) (hV _ g _) (hA _ g _) (hA _ g _) (hV _ g _) (hV _ g _)
    (hk _ p0) (hk _ p1) rfl rfl

/-- **A pattern in which the rolling role is cleared**: it has three sides. -/
theorem pat_roll (hc0 : 0 < c0) (hC0 : 1 ≤ C0) (hq : 2 / 3 ≤ q) (hw : ∀ g, ∀ I ∈ useC L Rt Sd Ac g, AdmissibleKernel L I c0 C0 (wt I))
    (hR : ∀ g, ∀ I ∈ useC L Rt Sd Ac g, cellInterval L I ⊆ cellInterval L Rt) (hV : ∀ k g s, Ok2 (V k g s)) (hP : ∀ k, PSide Sd (P k)) {E : ℝ} (hE0 : 0 < E)
    (hE : ∀ k, ∑ g, ∑ s ∈ Sd, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (E * L.scale Rt.1)) {m t : ℝ≥0∞} (hm : ∀ k g, ∀ I ∈ useC L Rt Sd Ac g,
      s1 L (V k g (dpt Rt I)) I ≤ m) (ht : t ≠ 0 ∧ t ≠ ⊤) (b : Fin 6) {k₀ : Fin 4} (hk₀ : pb b k₀ = false)
    (hW : ∀ g s c, s ∈ Sd → Ac g s c → ∀ y, gi (cellLeft L Rt) (L.scale Rt.1) s y = c → P k₀ g s y = V k₀ g s y) :
    ∃ 𝒟 : Finset GridCell, 𝒟 ⊆ univ.biUnion (useC L Rt Sd Ac) ∧ ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ 3 * (ENNReal.ofReal (L.scale Rt.1) / t) ∧
      Spl L 𝒟 (univ.biUnion (useC L Rt Sd Ac)) q (gsm (useC L Rt Sd Ac) fun g I => fourLinearLocalForm (L.scale I.1) (wt I)
        (bx4 (pb b) (fun k => sdC L Rt (P k) g I) fun k => V k g (dpt Rt I))) 0
          (cost3 q t (ENNReal.ofReal (kernelBound C0) * m ^ (1 / 2 : ℝ)) (ENNReal.ofReal E) (ENNReal.ofReal E) (ENNReal.ofReal E) *
            ENNReal.ofReal (L.scale Rt.1)) := by
  have hPf : ∀ k g s, ∫⁻ y, ‖P k g s y‖ₑ ^ 2 ≠ ⊤ := fun k => sdP_fin (hP k) (hE k) ENNReal.ofReal_ne_top
  have hEn : ENNReal.ofReal E ≠ 0 ∧ ENNReal.ofReal E ≠ ⊤ := ⟨(ENNReal.ofReal_pos.2 hE0).ne', ENNReal.ofReal_ne_top⟩
  -- the other cleared slot
  obtain ⟨o₁, ho₁⟩ : ∃ o₁, pb b o₁ = false ∧ o₁ ≠ k₀ ∧ ∀ k, pb b k = false → k = o₁ ∨ k = k₀ :=
    (by decide : ∀ (b : Fin 6) (k₀ : Fin 4), pb b k₀ = false → ∃ o₁, pb b o₁ = false ∧ o₁ ≠ k₀ ∧ ∀ k, pb b k = false → k = o₁ ∨ k = k₀) b k₀ hk₀
  -- the whole outputs cut to the cells
  obtain ⟨V', hV'⟩ : ∃ V' : 𝒢 → GridCell → Fin 4 → ℝ → ℂ, V' = fun g I k => V k g (dpt Rt I) := ⟨_, rfl⟩
  obtain ⟨𝒟, a1, a2, a3⟩ := tri_spl hR hq (tri_slot (Rt := Rt) hc0 hC0 hw (S := fun g I k => sdC L Rt (P k) g I) (V := V')
    (fun g I k => sdC_ok (hP k) (hPf k) g I) (fun g I k => by
      rw [hV']
      exact hV k g _) (m := m) (B := ENNReal.ofReal E) (fun g I hI k => by
      rw [hV']
      exact hm k g I hI) (fun k => side_Bud hE0.le (hE k)) o₁) hEn hEn hEn ht
  refine ⟨𝒟, a1, a2, spl_congr (fun I _ => gsm_congr (fun g I hI => ?_) I) a3⟩
  -- on the cell the two forms have the same inputs
  have hadm := hw g I hI
  have h4 : ∀ k, ∀ y ∈ cellInterval L I, bx4 (pb b) (fun k => sdC L Rt (P k) g I) (fun k => V k g (dpt Rt I)) k y =
      tr4 o₁ (fun k => sdC L Rt (P k) g I) (V' g I) k y := by
    intro k y hy
    rw [hV']
    by_cases h5 : k = o₁
    · have e1 : bx4 (pb b) (fun k => sdC L Rt (P k) g I) (fun k => V k g (dpt Rt I)) k = V k g (dpt Rt I) := by
        show cond (pb b k) _ _ = _
        rw [h5, ho₁.1]
        rfl
      have e2 : tr4 o₁ (fun k => sdC L Rt (P k) g I) (fun k => V k g (dpt Rt I)) k = V k g (dpt Rt I) := if_pos h5
      rw [e1]
      exact (congrFun e2 y).symm
    · have e2 : tr4 o₁ (fun k => sdC L Rt (P k) g I) (fun k => V k g (dpt Rt I)) k = sdC L Rt (P k) g I := if_neg h5
      refine Eq.trans ?_ (congrFun e2 y).symm
      cases h6 : pb b k with
      | true =>
        have e1 : bx4 (pb b) (fun k => sdC L Rt (P k) g I) (fun k => V k g (dpt Rt I)) k = sdC L Rt (P k) g I := by
          show cond (pb b k) _ _ = _
          rw [h6]
          rfl
        rw [e1]
      | false =>
        have e1 : bx4 (pb b) (fun k => sdC L Rt (P k) g I) (fun k => V k g (dpt Rt I)) k = V k g (dpt Rt I) := by
          show cond (pb b k) _ _ = _
          rw [h6]
          rfl
        have h7 : k = k₀ := (ho₁.2.2 k h6).resolve_left h5
        obtain ⟨s, hs, c, _, hAc, rfl⟩ := mem_useC.1 hI
        rw [e1, h7]
        unfold sdC
        rw [Set.indicator_of_mem hy, dpt_cel]
        exact (hW g s c hs hAc y ((Near.cel_iff L Rt s c y).1 hy)).symm
  exact form_loc hc0 hadm _ h4

/-- **The sum over the six patterns.** -/
theorem pats_all (hq0 : 0 < q) (hq1 : q ≤ 1) {z : Fin 6 → GridCell → ℂ} {T : Finset GridCell} {ℓ Ab Pw : ℝ≥0∞}
    (h : ∀ b, ∃ 𝒟 : Finset GridCell, ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ ℓ ∧ Spl L 𝒟 T q (z b) Ab Pw) :
    ∃ 𝒟 : Finset GridCell, ∑ J ∈ 𝒟, ENNReal.ofReal (L.scale J.1) ≤ 6 * ℓ ∧ Spl L 𝒟 T q (fun I => ∑ b, z b I) (6 * Ab) (6 * Pw) := by
  choose 𝒟 h1 h2 using h
  refine ⟨univ.biUnion 𝒟, (biU_len (L := L) 𝒟 h1).trans (le_of_eq (by rw [Fintype.card_fin, Nat.cast_ofNat])), ?_⟩
  have k := spl_sum hq0 hq1 (univ : Finset (Fin 6)) (𝒟 := univ.biUnion 𝒟) (Z := z) (Ab := fun _ => Ab) (Pw := fun _ => Pw) fun b _ =>
    spl_mono (subset_biUnion_of_mem 𝒟 (mem_univ b)) (h2 b)
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at k
  exact k

end Patterns

end

end TrilinearHilbert.Manuscript.Core

/-!
# The hypothesis `hpair` of `leaf_bound` for an attempt

* **`att_hpair`** — the sum over the six patterns with exactly two sides, for one leaf of an attempt of any of the three active patterns: the patterns whose
  cleared slots are basic by `pair_att`, those in which the rolling role is cleared by `pat_roll`.  The conclusion has the form of the hypothesis `hpair` of
  `leaf_bound`.
-/

namespace TrilinearHilbert.Manuscript.Core

open Finset MeasureTheory
open MeanZero
open Mask (GroupData)
open Catalog (Vec Dat Lab Leaf Tg Budget sgl sgl_norm srch)
open Side (pf Cu SideC nst Sepd)
open TagGraph (TagT)
open VonNeumann (nrm)
open LocalFit (ca cr cr_pos cls CC)
open Bands (ncl)
open Near (Ok2 s1 cel cel_iff dpt dpt_cel ph ph_ok fm Spl L72 nb19 cost3 bx4 pb gsm gsm_congr spl_le spl_congr)
open Sec6 (Ky Vy Vx TreeP ret dL nV)
open Sec7 (att_size emt hG Grow lnn Gz Gc Czg CrtZ AcZ mgZ gz_slot mgZ_atC ysA ysA_at UH_ysA side_use cB bG wG msk Crt hdat)
open Sec10 (SegSet wo wT wW_eq rl Hs Ys attz_norm)
open Quasi (qp)
open scoped Classical ENNReal NNReal

noncomputable section

set_option maxHeartbeats 2000000 in
/-- **The terms with exactly two sides of one leaf of an attempt**, all six patterns. -/
theorem att_hpair (Dk : ℝ) (K₀ Kn : ℕ) : ∃ Kh : ℕ, ∀ {c0 C0 qe η : ℝ} {K N₁ : ℕ} {L : GridLattice} {V Q : GridCell} {S₀ S : Finset GridCell}
    {w : GridCell → ℝ → ℝ → ℂ} {σ : Equiv.Perm (Fin 4)} {f : Fin 4 → ℝ → ℂ} {Y : Fin 4 → List Bool → ℝ → ℂ} {G : Set (List Bool)}
    {M M' : Fin 4 → List Bool → List (ℝ → ℂ)} {L₂ L₃ : Bool → List Bool → List (ℝ → ℂ)} {m₀ P d1 Hed Kd b : ℕ}
    (hs : SegSet c0 C0 qe 5 K N₁ ((K : ℝ) ^ m₀) η L V S₀ w σ f Y G M M' L₂ L₃) (hd : 10 ≤ dL d1 (Hs m₀ K)) (p : Fin 3)
    (X₁ X₂ : Fin (dL d1 (Hs m₀ K)) → Vx b (nV (Hs m₀ K)) → ℕ) (𝒟 : Finset (List Bool))
    {cat : List Bool → List (Lab (Subtype.val : Vy (3 * Hs m₀ K) → TagT))},
    cellInterval L Q ⊆ cellInterval L V → wo L V Q ∈ G → S ⊆ S₀ → (∀ I ∈ S, cellInterval L I ⊆ cellInterval L Q) →
    ∀ (Gr : Grow (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat (cB 5 (Hs m₀ K))),
    -- the conditions of the attempt
    (∀ u ∈ ret (wT L S Q) 𝒟, ¬ (atT P Hed Kd hs Q hd).Bad X₁ X₂ u) →
    ∀ {Hm : ℝ} {Mz Nv : ℕ} {Dn n₀ Z₀ X : ℝ}, Hm ≤ (atT P Hed Kd hs Q hd).Hm → 0 < Dn →
    (∀ i : Fin 4, ¬ rl p i → (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Ok Subtype.val (σ i) 5 (3 * Hs m₀ K) Mz Nv Dk Dn n₀ Z₀ Hm) →
    Budget K₀ X ((dL d1 (Hs m₀ K)) ^ 30) P (3 * Hs m₀ K) Mz Nv Dn n₀ Z₀ → ∀ {nn : ℕ → ℝ} {τ₂ : ℝ}, 0 ≤ τ₂ → 1 ≤ nn ((dL d1 (Hs m₀ K)) ^ 30 + 4) →
    (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟).Mcl Subtype.val 5 (3 * Hs m₀ K) Nv Dk Dn n₀ X Kn nn cat τ₂ → Vy (3 * Hs m₀ K) →
    -- the leaf and the four slots
    ∀ {u₀ : Fin 4} {lf : Leaf}, lf ∈ srch (Nat.clog 2 ((dL d1 (Hs m₀ K)) ^ 30)) 1 ((dL d1 (Hs m₀ K)) ^ 30) u₀ none (fun _ => []) →
    -- the groups and the uses
    ∀ {N b' : ℕ} {Sd : Finset ℕ} {Ac : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℤ → Prop} {nB Kb : ℕ}, 1 ≤ K → 1 ≤ Kb → 2 ≤ P →
    (∀ s ∈ Sd, 4 * Kb ≤ s) → (∀ s ∈ Sd, stdB Kb s < nB) → (∀ s ∈ Sd, s ≤ N) → (∀ g s c, Ac g s c → AcZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g s c) →
    ∀ {N' : ℕ}, (∀ q, CellDepthRange (bU (nB := nB) L Q Sd Ac Kb q) N') →
    -- the catalogues
    ∀ {D : ℝ} {Qn Nc : ℕ}, 2 ≤ D → (∀ i u, ((atB hs Q).ls i u).length ≤ Qn) → (∀ u, (cat u).length ≤ Nc) → cB 5 (Hs m₀ K) + 1 ≤ D →
    ((4 * Qn + Nc : ℕ) : ℝ) ≤ D → max (Real.exp K) 1 ≤ D →
    (∀ i : Fin 4, ∃ (Sep : ℕ → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Fin (Sec7.gd (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) → Prop)
      (BΦ W' τ M₀ : ℝ), ∀ {j q : ℕ}, j ≤ 3 → q < P → Sepd (𝒢 := Gc b' lf.col) (cellLeft L Q) (L.scale Q.1) (bG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (Sec7.fG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N) (wG (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N)
        (fun Γ => msk (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) cat N i (.ball Γ.1 j) q) (fun Γ => Crt (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) Γ.1) Sep BΦ W' τ M₀) →
    -- the whole outputs
    ∀ {𝒜 : Fin 4 → Type} [∀ i, Fintype (𝒜 i)] {θ : ∀ i, 𝒜 i → ℂ} {pk : ∀ i, 𝒜 i → List ℕ},
    (∀ i a, (pk i a).length = (lf.wd i).length + 1 ∧ ∀ q ∈ pk i a, q < P) →
    (∀ i (Pr : Catalog.Fil (Vy (3 * Hs m₀ K)) → Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ) →L[ℂ] Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ))
      (w' : List ((ℕ → Catalog.Fil (Vy (3 * Hs m₀ K))) × Bool)), w'.length = (lf.wd i).length + 1 →
        ∀ x : Vec (Ky 5 (Hs m₀ K) (Real.exp K) ⊕ ℕ), Catalog.smw Pr P w' x = ∑ a, θ i a • Catalog.act Pr (Sec7.zw w' (pk i a)) x) →
    -- the sides
    ∀ {da : Fin 4 → ℕ} {Ps : ∀ j, Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → Fin nB → ℕ → LV (da j) (cellLeft L Q) (L.scale Q.1)} {Ea Ba : ℝ}, 0 ≤ Ea →
    0 < Ba → (∀ j, SideC (fun g s => {c | Ac g s c}) (fun g => CrtZ (atD P Hed Kd S hs Q hd p X₁ X₂ 𝒟) g) (bSt (nB := nB) Kb)
      (fun i : Fin nB => (stdS Kb).ub i) Kb 5 Ea (Ps j)) → (∀ j, UEn Q Sd Ac Kb (Ps j) Ba) →
    -- the inputs of `leaf_bound`: the whole outputs and the sides; a rolling role is a side as a whole
    ∀ {V' P' : Fin 4 → Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col → ℕ → ℝ → ℂ}, (∀ k g s, Ok2 (V' k g s)) → (∀ k, PSide Sd (P' k)) →
    (∀ k, ¬ rl p (σ.symm k) → ∀ g s, V' k g s = ph (atV Gr N b' lf.col lf k (θ k) (pk k) g s)) →
    (∀ k g, ∀ s ∈ Sd, ∀ c, Ac g s c → ∀ᵐ y ∂(volume : Measure ℝ), y ∈ cellInterval L (cel L Q s c) →
      sdSt Kb nB (fun j g i s => ph (Ps j g i s)) k g s y = P' k g s y) →
    (∀ k, rl p (σ.symm k) → ∀ g s c, s ∈ Sd → Ac g s c → ∀ y, gi (cellLeft L Q) (L.scale Q.1) s y = c → P' k g s y = V' k g s y) →
    (∀ k, ∑ g, ∑ s ∈ Sd, ∫⁻ y, ‖P' k g s y‖ₑ ^ 2 ≤ ENNReal.ofReal (Ba * L.scale Q.1)) →
    ∀ {mV : ℝ≥0∞}, (∀ k g, ∀ I ∈ useC L Q Sd Ac g, s1 L (V' k g (dpt Q I)) I ≤ mV) →
    -- the constants
    ∀ {pe q : ℝ} {Cq : ℝ≥0∞}, L72 q c0 C0 4 Cq → 0 < c0 → 1 ≤ C0 → 2 / 3 ≤ pe → pe ≤ 1 → ∀ {nc : ℕ}, nst (Nat.clog 2 Kb) (Nat.clog 2 (5 * Kb)) ≤ nc →
    ∀ {E Mn t : ℝ≥0}, E ≠ 0 → 1 ≤ Mn → 1 ≤ t → (∀ b, nc * (nc * nEa P Kb (lnn lf (slb b)) 1 Ea) ≤ ((P : ℝ≥0) : ℝ) * E * L.scale Q.1) →
    nc * (nc * Ea) ≤ E * L.scale Q.1 → ∀ {Vm : ℝ},
    ∑ q : Gz (atT P Hed Kd hs Q hd) (Hs m₀ K) N b' lf.col × Fin nB, volume (⋃ I ∈ bU L Q Sd Ac Kb q, cellInterval L I) ≤ ENNReal.ofReal (Vm * L.scale Q.1) →
    0 ≤ Vm → nc * (nc * Vm) ≤ Mn →
    ∀ {ℓ Ab Pw : ℝ≥0∞},
    (∀ b, (7 * Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb b)) + 3 * (Fintype.card (TT lf (slb b)) * 2)) * (ENNReal.ofReal (L.scale Q.1) / t) ≤ ℓ) →
    3 * (ENNReal.ofReal (L.scale Q.1) / t) ≤ ℓ →
    (∀ b, (Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb b)) * nb19 q c0 C0 Kb N' Cq (ENNReal.ofReal 4) (P : ℝ≥0) E Mn t +
      (ENNReal.ofReal (epsC lf (slb b) P (Real.exp (-X)) τ₂ (√(Dn * nn ((dL d1 (Hs m₀ K)) ^ 30 + 4))) (√(Dn * qp Kh X)) (Ys m₀ K)) +
        Fintype.card (TT lf (slb b)) * ENNReal.ofReal η) * (ENNReal.ofReal Ba * ENNReal.ofReal Ba) ^ (1 / 2 : ℝ)) * ENNReal.ofReal (L.scale Q.1) ≤ Ab) →
    (∀ b, (Fintype.card (JJ ((dL d1 (Hs m₀ K)) ^ 30) lf (slb b)) * cost3 pe t (ENNReal.ofReal (kernelBound C0) * (4 * ENNReal.ofReal 4)) (ENNReal.ofReal Ba)
        (ENNReal.ofReal Ba) ((ENNReal.ofReal 4 + Kb) * ENNReal.ofReal (bdC D (lnn lf (slb b)) Kb P)) +
      (Fintype.card (TT lf (slb b)) * 2) * cost3 pe t (ENNReal.ofReal (kernelBound C0) * 4 ^ (1 / 2 : ℝ)) (ENNReal.ofReal Ba) (ENNReal.ofReal Ba)
        (ENNReal.ofReal K)) * ENNReal.ofReal (L.scale Q.1) ≤ Pw) →
    cost3 pe t (ENNReal.ofReal (kernelBound C0) * mV ^ (1 / 2 : ℝ)) (ENNReal.ofReal Ba) (ENNReal.ofReal Ba) (ENNReal.ofReal Ba) *
      ENNReal.ofReal (L.scale Q.1) ≤ Pw →
    ∃ 𝒞 : Finset GridCell, ∑ J ∈ 𝒞, ENNReal.ofReal (L.scale J.1) ≤ 6 * ℓ ∧
      Spl L 𝒞 (univ.biUnion (useC L Q Sd Ac)) pe (fun I => ∑ b, gsm (useC L Q Sd Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (w I)
        (bx4 (pb b) (fun k => sdC L Q (P' k) g I) fun k => V' k g (dpt Q I))) I) (6 * Ab) (6 * Pw) := by
  obtain ⟨Kh, HP⟩ := pair_att Dk K₀ Kn
  refine ⟨Kh, ?_⟩
  intro c0 C0 qe η K N₁ L V Q S₀ S w σ f Y G M M' L₂ L₃ m₀ P d1 Hed Kd b hs hd p X₁ X₂ 𝒟 cat hQ hGQ hSS hSQ Gr hbad Hm Mz Nv Dn n₀ Z₀ X hHm hDn hOk
    hBud nn τ₂ hτ₂ hnn hMcl v₀ u₀ lf hlf N b' Sd Ac nB Kb hK hKb hP S1 hlt hSN hAc N' hN' D Qn Nc hD hQn hNc hD1 hD2 hD3 hsep 𝒜 _ θ pk h1 h3
    da Ps Ea Ba hEa hBa hSC hUE V' P' hV' hP' hVb hAP hW hE' mV hmV pe q Cq h72 hc0 hC0 hq hq1 nc hnc E Mn t hE hM ht kA kB Vm hVm hV0 kM
    ℓ Ab Pw b1 b2 b3 b4 b5
  have hq0 : 0 < pe := lt_of_lt_of_le (by norm_num) hq
  -- the cells of the uses
  have hin : ∀ g, ∀ I ∈ useC L Q Sd Ac g, I ∈ S := by
    intro g I hI
    obtain ⟨s, _, c, hcI, hA, rfl⟩ := mem_useC.1 hI
    exact act_cel hSQ hcI (hAc g s c hA).2.1
  have hwa : ∀ g, ∀ I ∈ useC L Q Sd Ac g, AdmissibleKernel L I c0 C0 (w I) := fun g I hI => hs.adm I (hSS (hin g I hI))
  have hPf : ∀ k g s, ∫⁻ y, ‖P' k g s y‖ₑ ^ 2 ≠ ⊤ := fun k => sdP_fin (hP' k) (hE' k) ENNReal.ofReal_ne_top
  have ht0 : (t : ℝ≥0∞) ≠ 0 ∧ (t : ℝ≥0∞) ≠ ⊤ := ⟨ENNReal.coe_ne_zero.2 (lt_of_lt_of_le zero_lt_one ht).ne', ENNReal.coe_ne_top⟩
  have hSt : ∀ k g s, Ok2 (sdSt Kb nB (fun j g i s => ph (Ps j g i s)) k g s) := by
    intro k g s
    unfold sdSt
    by_cases h : stdB Kb s < nB
    · rw [dif_pos h]
      exact ph_ok _
    · rw [dif_neg h]
      exact Near.ok2_zero
  refine pats_all hq0 hq1 (z := fun b I => gsm (useC L Q Sd Ac) (fun g I => fourLinearLocalForm (L.scale I.1) (w I)
    (bx4 (pb b) (fun k => sdC L Q (P' k) g I) fun k => V' k g (dpt Q I))) I) fun β => ?_
  by_cases hro : ∃ k₀, pb β k₀ = false ∧ rl p (σ.symm k₀)
  · -- the rolling role is cleared
    obtain ⟨k₀, r1, r2⟩ := hro
    obtain ⟨𝒞, _, a2, a3⟩ := pat_roll hc0 hC0 hq hwa (fun g I hI => hSQ I (hin g I hI)) hV' hP' hBa hE' hmV ht0 β r1 (hW k₀ r2)
    exact ⟨𝒞, a2.trans b2, spl_le a3 (bot_le) b5⟩
  · -- both cleared slots are basic
    have hb : ∀ o, ¬ rl p (σ.symm (slb β o)) := by
      intro o hr
      refine hro ⟨slb β o, ?_, hr⟩
      cases o with
      | false => exact (gb_pb β).2.2.1
      | true =>
        rw [slb_true]
        exact (gb_pb β).2.2.2
    obtain ⟨𝒞, _, a2, a3⟩ := HP hs hd p X₁ X₂ 𝒟 hQ hGQ hSS hSQ Gr hbad hHm hDn hOk hBud hτ₂ hnn hMcl v₀ hlf (sl := slb β) (ja := gb β false 0)
      (jb := gb β false 1) (e := eb β) (eb_ok β) hb hK hKb hP S1 hlt hSN hAc hN' hD hQn hNc hD1 hD2 hD3 hsep h1 h3 hEa hBa hSC hUE h72 hc0 hC0 hq hq1 hnc hE hM ht
      (kA β) kB hVm hV0 kM
    refine ⟨𝒞, a2.trans (b1 β), pat_two hc0 hC0 hwa hV' hP' hPf hSt β (fun k _ g s hs' c hA => hAP k g s hs' c hA) ?_⟩
    refine spl_le (spl_congr (fun I _ => gsm_congr (fun g I _ => ?_) I) a3) (b3 β) (b4 β)
    rw [hVb _ (hb false), hVb _ (hb true)]

end

end TrilinearHilbert.Manuscript.Core
