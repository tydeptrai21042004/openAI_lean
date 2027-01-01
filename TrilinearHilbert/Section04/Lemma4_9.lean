/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section04.CubeForms
import TrilinearHilbert.Section04.Lemma4_10
import TrilinearHilbert.Section04.Lemma4_6
import TrilinearHilbert.Section04.Lemma4_8
import TrilinearHilbert.Section04.Lemma4_9_Chart
import TrilinearHilbert.Section04.Theorem4_7

/-!
# Lemma 4.9: the continuous bounded inverse theorem

## Contents

1. Lemma 4.9 (p. 23): from the circle norm to the norm of Theorem 4.7
2. Lemma 4.9 (continuous bounded inverse theorem, pp. 23–26) from Theorem 4.7
-/

/-!
# Lemma 4.9 (p. 23): from the circle norm to the norm of Theorem 4.7

The mesh limit `ratio_eventual` is stated for `cubeU` on `T₁₆` and for
the cyclic cube average on `ℤ/16L`.  Here both are identified with the norms used in this folder:

* `U_eq`, `extend_eq` — `cubeU` of the zero extension is `‖cir g‖_U`;
* `prodT4`, `sumT4_int`, `cubeSum_eq` — the cyclic cube sum is the integer cube sum `cubeSum` of
  `Section04/Theorem4_7.lean` (there is no wraparound);
* **`mesh_input`** — if `‖g‖_U ≥ δ`, then for some `L` the cell averages of `g` have
  `U³[L]` norm at least `δ/2`.
-/

namespace TrilinearHilbert.Manuscript.Mesh

open MeasureTheory Finset Decomposition VonNeumann
open scoped ComplexConjugate

noncomputable section

/-! ### The two cube norms on the circle -/

/-- The cube integrand, with `star`. -/
def T4 {A : Type*} [AddCommGroup A] (H : A → ℂ) (x a b c : A) : ℂ :=
  H x * star (H (x + a)) * star (H (x + b)) * star (H (x + c)) *
    (H (x + a + b) * H (x + a + c) * H (x + b + c) * star (H (x + a + b + c)))

section Circle

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16]

theorem raw_T4 (H : T16 → ℂ) (x a b c : T16) :
    cubeRaw (fun _ => H) (x, a, b, c) = T4 H x a b c := by
  rw [mixed_face]
  show H x * star (H (x + a)) * star (H (x + b)) * H (x + a + b) *
    star (H (x + c) * star (H (x + c + a)) * star (H (x + c + b)) * H (x + c + a + b)) = _
  unfold T4
  rw [star_mul', star_mul', star_mul', star_star, star_star, add_right_comm x c a,
    add_right_comm x c b, add_right_comm (x + a) c b]
  ring

theorem U_eq (H : T16 → ℂ) : cubeU hm H = (Cube.unorm hm H).toReal := by
  have h : cubeProduct hm (fun _ => H) = Cube.gowers8 hm H := by
    unfold cubeProduct Cube.gowers8 Cube.cubeForm
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    obtain ⟨x, a, b, c⟩ := z
    exact raw_T4 H x a b c
  unfold cubeU Cube.unorm
  rw [h, ← ENNReal.toReal_rpow, toReal_enorm]

/-- `g` on the open unit interval, zero elsewhere. -/
def opn (g : ℝ → ℂ) : ℝ → ℂ := (Set.Ioo (0 : ℝ) 1).indicator g

theorem opn_measurable {g : ℝ → ℂ} (hg : Measurable g) : Measurable (opn g) :=
  hg.indicator measurableSet_Ioo

theorem opn_le {g : ℝ → ℂ} (hb : ∀ x, ‖g x‖ ≤ 1) (x : ℝ) : ‖opn g x‖ ≤ 1 := by
  unfold opn
  by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem h]
    exact hb x
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact zero_le_one

/-- Removing the endpoint `0` makes the two zero extensions equal everywhere. -/
theorem extend_eq (g : ℝ → ℂ) : cubeExtend (opn g) = cir (opn g) := by
  funext y
  have hy : ((rp y : ℝ) : T16) = y := (AddCircle.equivIoc (16 : ℝ) 0).left_inv y
  obtain ⟨s0, s1⟩ : rp y ∈ Set.Ioc (0 : ℝ) (0 + 16) :=
    (AddCircle.measurableEquivIoc (16 : ℝ) 0 y).2
  rw [cir_apply]
  by_cases hs : rp y ≤ 15
  · have hr : cubeRepresentative y = rp y := by
      have h := cube_rep_coe (rp y) ⟨by linarith, hs⟩
      rwa [hy] at h
    unfold cubeExtend
    rw [hr]
    by_cases h : rp y ∈ Set.Ico (0 : ℝ) 1
    · rw [if_pos h, Set.indicator_of_mem h]
    · rw [if_neg h, Set.indicator_of_notMem h]
  · have hs' := not_le.1 hs
    have hr : cubeRepresentative y = rp y - 16 := by
      have h := cube_rep_coe (rp y - 16) ⟨by linarith, by linarith⟩
      have e : ((rp y - 16 : ℝ) : T16) = y := by
        rw [AddCircle.coe_sub, hy, AddCircle.coe_period, sub_zero]
      rwa [e] at h
    have hn : rp y ∉ Set.Ico (0 : ℝ) 1 := fun h => by linarith [h.2]
    rw [Set.indicator_of_notMem hn]
    unfold cubeExtend
    rw [hr]
    split_ifs with h
    · exact Set.indicator_of_notMem (fun h2 => by linarith [h2.1]) g
    · rfl

theorem opn_ae (g : ℝ → ℂ) : opn g =ᵐ[ν0] g := by
  have h1 : ∀ᵐ x ∂ν0, x ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
  filter_upwards [ae_restrict_mem measurableSet_Ico, h1] with x hx h0
  exact Set.indicator_of_mem (s := Set.Ioo (0:ℝ) 1) ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), hx.2⟩ g

variable [MeasurableNeg T16] [MeasurableSub₂ T16] [(hm : Measure T16).IsNegInvariant]

theorem unorm_opn {g : ℝ → ℂ} (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    Cube.unorm hm (cir (opn g)) = Cube.unorm hm (cir g) := by
  have h2 : ∀ {f : ℝ → ℂ}, Measurable f → (∀ x, ‖f x‖ ≤ 1) → eLpNorm (cir f) 2 hm < ⊤ :=
    fun hf hf1 => (cir_L2_le hf).trans_lt (bounded_mem hf hf1).eLpNorm_lt_top
  exact Cube.unorm_congr_ae hm (cir_measurable (opn_measurable hg)) (cir_measurable hg)
    (h2 (opn_measurable hg) (opn_le hb)) (h2 hg hb)
    (cir_congr (opn_measurable hg) hg (opn_ae g))

end Circle

/-! ### Cyclic and integer cube sums -/

/-- Triples as a product. -/
def e3 (A : Type*) : (Fin 3 → A) ≃ A × A × A where
  toFun h := (h 0, h 1, h 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv h := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

theorem prodT4 {N : ℕ} (H : ZMod N → ℂ) (x : ZMod N) (h : Fin 3 → ZMod N) :
    (∏ ω : Fin 3 → Fin 2,
      if (∑ i : Fin 3, (ω i).val) % 2 = 0 then
        H (x + ∑ i : Fin 3, ((ω i).val : ZMod N) * h i)
      else star (H (x + ∑ i : Fin 3, ((ω i).val : ZMod N) * h i))) =
        T4 H x (h 0) (h 1) (h 2) := by
  set G : Fin 2 → Fin 2 → Fin 2 → ℂ := fun i j k =>
    if (i.val + j.val + k.val) % 2 = 0 then
      H (x + ((i.val : ZMod N) * h 0 + (j.val : ZMod N) * h 1 + (k.val : ZMod N) * h 2))
    else star (H (x + ((i.val : ZMod N) * h 0 + (j.val : ZMod N) * h 1 +
      (k.val : ZMod N) * h 2))) with hG
  have hω : ∀ ω : Fin 3 → Fin 2,
      (if (∑ i : Fin 3, (ω i).val) % 2 = 0 then
        H (x + ∑ i : Fin 3, ((ω i).val : ZMod N) * h i)
      else star (H (x + ∑ i : Fin 3, ((ω i).val : ZMod N) * h i))) =
        G (e3 (Fin 2) ω).1 (e3 (Fin 2) ω).2.1 (e3 (Fin 2) ω).2.2 := by
    intro ω
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    rfl
  rw [Fintype.prod_equiv (e3 (Fin 2)) _ (fun p : Fin 2 × Fin 2 × Fin 2 => G p.1 p.2.1 p.2.2) hω]
  have hexp : ∏ p : Fin 2 × Fin 2 × Fin 2, G p.1 p.2.1 p.2.2 =
      G 0 0 0 * G 0 0 1 * (G 0 1 0 * G 0 1 1) * (G 1 0 0 * G 1 0 1 * (G 1 1 0 * G 1 1 1)) := by
    simp only [Fintype.prod_prod_type, Fin.prod_univ_two]
  have g000 : G 0 0 0 = H x := by
    show (if (0 + 0 + 0) % 2 = 0 then H (x + (((0 : ℕ) : ZMod N) * h 0 + ((0 : ℕ) : ZMod N) * h 1 +
      ((0 : ℕ) : ZMod N) * h 2)) else star (H (x + (((0 : ℕ) : ZMod N) * h 0 +
        ((0 : ℕ) : ZMod N) * h 1 + ((0 : ℕ) : ZMod N) * h 2)))) = _
    rw [if_pos (by norm_num)]
    congr 1
    push_cast
    ring
  have g001 : G 0 0 1 = star (H (x + h 2)) := by
    show (if (0 + 0 + 1) % 2 = 0 then H (x + (((0 : ℕ) : ZMod N) * h 0 + ((0 : ℕ) : ZMod N) * h 1 +
      ((1 : ℕ) : ZMod N) * h 2)) else star (H (x + (((0 : ℕ) : ZMod N) * h 0 +
        ((0 : ℕ) : ZMod N) * h 1 + ((1 : ℕ) : ZMod N) * h 2)))) = _
    rw [if_neg (by norm_num)]
    congr 2
    push_cast
    ring
  have g010 : G 0 1 0 = star (H (x + h 1)) := by
    show (if (0 + 1 + 0) % 2 = 0 then H (x + (((0 : ℕ) : ZMod N) * h 0 + ((1 : ℕ) : ZMod N) * h 1 +
      ((0 : ℕ) : ZMod N) * h 2)) else star (H (x + (((0 : ℕ) : ZMod N) * h 0 +
        ((1 : ℕ) : ZMod N) * h 1 + ((0 : ℕ) : ZMod N) * h 2)))) = _
    rw [if_neg (by norm_num)]
    congr 2
    push_cast
    ring
  have g011 : G 0 1 1 = H (x + h 1 + h 2) := by
    show (if (0 + 1 + 1) % 2 = 0 then H (x + (((0 : ℕ) : ZMod N) * h 0 + ((1 : ℕ) : ZMod N) * h 1 +
      ((1 : ℕ) : ZMod N) * h 2)) else star (H (x + (((0 : ℕ) : ZMod N) * h 0 +
        ((1 : ℕ) : ZMod N) * h 1 + ((1 : ℕ) : ZMod N) * h 2)))) = _
    rw [if_pos (by norm_num)]
    congr 1
    push_cast
    ring
  have g100 : G 1 0 0 = star (H (x + h 0)) := by
    show (if (1 + 0 + 0) % 2 = 0 then H (x + (((1 : ℕ) : ZMod N) * h 0 + ((0 : ℕ) : ZMod N) * h 1 +
      ((0 : ℕ) : ZMod N) * h 2)) else star (H (x + (((1 : ℕ) : ZMod N) * h 0 +
        ((0 : ℕ) : ZMod N) * h 1 + ((0 : ℕ) : ZMod N) * h 2)))) = _
    rw [if_neg (by norm_num)]
    congr 2
    push_cast
    ring
  have g101 : G 1 0 1 = H (x + h 0 + h 2) := by
    show (if (1 + 0 + 1) % 2 = 0 then H (x + (((1 : ℕ) : ZMod N) * h 0 + ((0 : ℕ) : ZMod N) * h 1 +
      ((1 : ℕ) : ZMod N) * h 2)) else star (H (x + (((1 : ℕ) : ZMod N) * h 0 +
        ((0 : ℕ) : ZMod N) * h 1 + ((1 : ℕ) : ZMod N) * h 2)))) = _
    rw [if_pos (by norm_num)]
    congr 1
    push_cast
    ring
  have g110 : G 1 1 0 = H (x + h 0 + h 1) := by
    show (if (1 + 1 + 0) % 2 = 0 then H (x + (((1 : ℕ) : ZMod N) * h 0 + ((1 : ℕ) : ZMod N) * h 1 +
      ((0 : ℕ) : ZMod N) * h 2)) else star (H (x + (((1 : ℕ) : ZMod N) * h 0 +
        ((1 : ℕ) : ZMod N) * h 1 + ((0 : ℕ) : ZMod N) * h 2)))) = _
    rw [if_pos (by norm_num)]
    congr 1
    push_cast
    ring
  have g111 : G 1 1 1 = star (H (x + h 0 + h 1 + h 2)) := by
    show (if (1 + 1 + 1) % 2 = 0 then H (x + (((1 : ℕ) : ZMod N) * h 0 + ((1 : ℕ) : ZMod N) * h 1 +
      ((1 : ℕ) : ZMod N) * h 2)) else star (H (x + (((1 : ℕ) : ZMod N) * h 0 +
        ((1 : ℕ) : ZMod N) * h 1 + ((1 : ℕ) : ZMod N) * h 2)))) = _
    rw [if_neg (by norm_num)]
    congr 2
    push_cast
    ring
  rw [hexp, g000, g001, g010, g011, g100, g101, g110, g111]
  unfold T4
  ring

/-- The cyclic cube average as an iterated sum. -/
theorem raw_eq {L : ℕ} [NeZero (16 * L)] (E : ZMod (16 * L) → ℂ) :
    rawCube L E = (∑ x, ∑ a, ∑ b, ∑ c, T4 E x a b c) / ((16 * L : ℕ) : ℂ) ^ 4 := by
  have h : ∀ x : ZMod (16 * L), ∑ h : Fin 3 → ZMod (16 * L), T4 E x (h 0) (h 1) (h 2) =
      ∑ a, ∑ b, ∑ c, T4 E x a b c := by
    intro x
    rw [Fintype.sum_equiv (e3 (ZMod (16 * L)))
      (fun h : Fin 3 → ZMod (16 * L) => T4 E x (h 0) (h 1) (h 2))
      (fun p : ZMod (16 * L) × ZMod (16 * L) × ZMod (16 * L) => T4 E x p.1 p.2.1 p.2.2)
      fun h => rfl, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => Fintype.sum_prod_type _
  unfold rawCube
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← h x]
  exact sum_congr rfl fun h _ => prodT4 E x h

theorem dvd_small {N x : ℤ} (h : N ∣ x) (h1 : |x| < N) : x = 0 := by
  obtain ⟨k, rfl⟩ := h
  have hN : 0 < N := lt_of_le_of_lt (abs_nonneg _) h1
  rw [abs_mul, abs_of_pos hN] at h1
  have h2 : |k| < 1 := by
    by_contra h3
    have h4 := mul_le_mul_of_nonneg_left (not_lt.1 h3) hN.le
    linarith
  rw [Int.abs_lt_one_iff.1 h2, mul_zero]

/-- A sum over residues supported on the image of a short set of integers. -/
theorem sum_lift {N : ℕ} [NeZero N] (s : Finset ℤ) (hs : ∀ a ∈ s, ∀ b ∈ s, |b - a| < N)
    (H : ZMod N → ℂ) (h : ∀ y, H y ≠ 0 → ∃ j ∈ s, ((j : ℤ) : ZMod N) = y) :
    ∑ y, H y = ∑ j ∈ s, H ((j : ℤ) : ZMod N) := by
  have hinj : Set.InjOn (fun j : ℤ => (j : ZMod N)) (s : Set ℤ) := by
    intro a ha b hb hab
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).1 hab
    have h2 := dvd_small h1 (hs a (mem_coe.1 ha) b (mem_coe.1 hb))
    omega
  have h1 : ∑ j ∈ s, H ((j : ℤ) : ZMod N) = ∑ y ∈ s.image fun j : ℤ => (j : ZMod N), H y :=
    (sum_image (f := H) hinj).symm
  rw [h1]
  refine (sum_subset (subset_univ _) fun y _ hy => ?_).symm
  by_contra h0
  obtain ⟨j, hj, hjy⟩ := h y h0
  exact hy (mem_image.2 ⟨j, hj, hjy⟩)

/-- **No wraparound**: the cyclic cube sum of a function supported in `[0, L)`. -/
theorem sumT4_int {L : ℕ} (hL : 0 < L) [NeZero (16 * L)] {E : ZMod (16 * L) → ℂ} {e : ℤ → ℂ}
    (hS : ∀ y, E y ≠ 0 → ∃ j ∈ Ico (0 : ℤ) L, ((j : ℤ) : ZMod (16 * L)) = y)
    (hE : ∀ t : ℤ, -(4 * (L : ℤ)) ≤ t → t < 4 * L → E ((t : ℤ) : ZMod (16 * L)) = e t) :
    ∑ x, ∑ a, ∑ b, ∑ c, T4 E x a b c =
      ∑ x ∈ Ico (0 : ℤ) L, ∑ a ∈ Icc (-(L : ℤ)) L, ∑ b ∈ Icc (-(L : ℤ)) L,
        ∑ c ∈ Icc (-(L : ℤ)) L, T4 e x a b c := by
  have hN : ((16 * L : ℕ) : ℤ) = 16 * L := by push_cast; rfl
  have hs1 : ∀ a ∈ Ico (0 : ℤ) L, ∀ b ∈ Ico (0 : ℤ) L, |b - a| < ((16 * L : ℕ) : ℤ) := by
    intro a ha b hb
    obtain ⟨a1, a2⟩ := mem_Ico.1 ha
    obtain ⟨b1, b2⟩ := mem_Ico.1 hb
    rw [hN, abs_lt]
    constructor <;> omega
  have hs2 : ∀ a ∈ Icc (-(L : ℤ)) L, ∀ b ∈ Icc (-(L : ℤ)) L, |b - a| < ((16 * L : ℕ) : ℤ) := by
    intro a ha b hb
    obtain ⟨a1, a2⟩ := mem_Icc.1 ha
    obtain ⟨b1, b2⟩ := mem_Icc.1 hb
    rw [hN, abs_lt]
    constructor <;> omega
  -- a shifted factor restricts the increment
  have hinc : ∀ i ∈ Ico (0 : ℤ) L, ∀ y : ZMod (16 * L), E ((i : ZMod (16 * L)) + y) ≠ 0 →
      ∃ j ∈ Icc (-(L : ℤ)) L, ((j : ℤ) : ZMod (16 * L)) = y := by
    intro i hi y hy
    obtain ⟨j, hj, hjy⟩ := hS _ hy
    obtain ⟨i1, i2⟩ := mem_Ico.1 hi
    obtain ⟨j1, j2⟩ := mem_Ico.1 hj
    refine ⟨j - i, mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [Int.cast_sub, hjy, add_sub_cancel_left]
  have z0 : ∀ {x a b c : ZMod (16 * L)}, E x = 0 → T4 E x a b c = 0 := fun h => by
    unfold T4
    rw [h]
    ring
  have za : ∀ {x a b c : ZMod (16 * L)}, E (x + a) = 0 → T4 E x a b c = 0 := fun h => by
    unfold T4
    rw [h, star_zero]
    ring
  have zb : ∀ {x a b c : ZMod (16 * L)}, E (x + b) = 0 → T4 E x a b c = 0 := fun h => by
    unfold T4
    rw [h, star_zero]
    ring
  have zc : ∀ {x a b c : ZMod (16 * L)}, E (x + c) = 0 → T4 E x a b c = 0 := fun h => by
    unfold T4
    rw [h, star_zero]
    ring
  rw [sum_lift (Ico (0 : ℤ) L) hs1 (fun x => ∑ a, ∑ b, ∑ c, T4 E x a b c) fun x hx => by
    refine hS x fun h0 => hx ?_
    exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ => z0 h0]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_lift (Icc (-(L : ℤ)) L) hs2 (fun a => ∑ b, ∑ c, T4 E (i : ZMod (16 * L)) a b c)
    fun a ha => by
      refine hinc i hi a fun h0 => ha ?_
      exact sum_eq_zero fun b _ => sum_eq_zero fun c _ => za h0]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_lift (Icc (-(L : ℤ)) L) hs2
    (fun b => ∑ c, T4 E (i : ZMod (16 * L)) (a : ZMod (16 * L)) b c) fun b hb => by
      refine hinc i hi b fun h0 => hb ?_
      exact sum_eq_zero fun c _ => zb h0]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_lift (Icc (-(L : ℤ)) L) hs2
    (fun c => T4 E (i : ZMod (16 * L)) (a : ZMod (16 * L)) (b : ZMod (16 * L)) c) fun c hc =>
      hinc i hi c fun h0 => hc (zc h0)]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨i1, i2⟩ := mem_Ico.1 hi
  obtain ⟨a1, a2⟩ := mem_Icc.1 ha
  obtain ⟨b1, b2⟩ := mem_Icc.1 hb
  obtain ⟨c1, c2⟩ := mem_Icc.1 hc
  unfold T4
  rw [← hE i (by omega) (by omega), ← hE (i + a) (by omega) (by omega),
    ← hE (i + b) (by omega) (by omega), ← hE (i + c) (by omega) (by omega),
    ← hE (i + a + b) (by omega) (by omega), ← hE (i + a + c) (by omega) (by omega),
    ← hE (i + b + c) (by omega) (by omega), ← hE (i + a + b + c) (by omega) (by omega)]
  first
  | (push_cast; done)
  | (push_cast; rfl)

/-- The zero extension of a finite sequence to `ℤ`. -/
def eF {L : ℕ} (F : Fin L → ℂ) (t : ℤ) : ℂ :=
  if h : 0 ≤ t ∧ t < L then F ⟨t.toNat, by omega⟩ else 0

theorem extend_int {L : ℕ} (hL : 0 < L) [NeZero (16 * L)] (F : Fin L → ℂ) (t : ℤ)
    (h1 : -(4 * (L : ℤ)) ≤ t) (h2 : t < 4 * L) :
    intervalExtend L F ((t : ℤ) : ZMod (16 * L)) = eF F t := by
  have hN : ((16 * L : ℕ) : ℤ) = 16 * L := by push_cast; rfl
  have hv : (((t : ZMod (16 * L)).val : ℕ) : ℤ) = t % ((16 * L : ℕ) : ℤ) := ZMod.val_intCast t
  unfold intervalExtend eF
  by_cases h0 : 0 ≤ t
  · have hv' : (((t : ZMod (16 * L)).val : ℕ) : ℤ) = t := by
      rw [hv]
      exact Int.emod_eq_of_lt h0 (by omega)
    by_cases h3 : t < L
    · have h4 : (t : ZMod (16 * L)).val < L := by omega
      rw [dif_pos h4, dif_pos ⟨h0, h3⟩]
      exact congrArg F (Fin.ext (by show (t : ZMod (16 * L)).val = t.toNat; omega))
    · rw [dif_neg (by omega), dif_neg fun h => h3 h.2]
  · have hv' : (((t : ZMod (16 * L)).val : ℕ) : ℤ) = t + 16 * L := by
      rw [hv, ← Int.add_emod_right, hN]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [dif_neg (by omega), dif_neg fun h => h0 h.1]

/-- The cyclic cube sum is `cubeSum`. -/
theorem cubeSum_eq {L : ℕ} (hL : 0 < L) [NeZero (16 * L)] (F : Fin L → ℂ) {f : ℤ → ℂ}
    (hf : ∀ t, cutoffL L f (t + 1) = eF F t) :
    ∑ x, ∑ a, ∑ b, ∑ c, T4 (intervalExtend L F) x a b c = cubeSum L f := by
  rw [sumT4_int hL (e := eF F) (fun y hy => ?_) (extend_int hL F)]
  · have hg : ∀ t u : ℤ, u = t + 1 → cutoffL L f u = eF F t := by
      rintro t _ rfl
      exact hf t
    show _ = ∑ x ∈ Icc (1 : ℤ) L, ∑ a ∈ Icc (-(L : ℤ)) L, ∑ b ∈ Icc (-(L : ℤ)) L,
      ∑ c ∈ Icc (-(L : ℤ)) L, cutoffL L f x * star (cutoffL L f (x + a)) *
        star (cutoffL L f (x + b)) * star (cutoffL L f (x + c)) * cutoffL L f (x + a + b) *
          cutoffL L f (x + a + c) * cutoffL L f (x + b + c) * star (cutoffL L f (x + a + b + c))
    refine sum_nbij' (fun x => x + 1) (fun x => x - 1) (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => add_sub_cancel_right x 1) (fun x _ => sub_add_cancel x 1) fun x _ => ?_
    · obtain ⟨h1, h2⟩ := mem_Ico.1 hx
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := mem_Icc.1 hx
      exact mem_Ico.2 ⟨by omega, by omega⟩
    · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      show _ = cutoffL L f (x + 1) * star (cutoffL L f (x + 1 + a)) *
        star (cutoffL L f (x + 1 + b)) * star (cutoffL L f (x + 1 + c)) *
          cutoffL L f (x + 1 + a + b) * cutoffL L f (x + 1 + a + c) *
            cutoffL L f (x + 1 + b + c) * star (cutoffL L f (x + 1 + a + b + c))
      rw [hg x (x + 1) rfl, hg (x + a) (x + 1 + a) (by ring), hg (x + b) (x + 1 + b) (by ring),
        hg (x + c) (x + 1 + c) (by ring), hg (x + a + b) (x + 1 + a + b) (by ring),
        hg (x + a + c) (x + 1 + a + c) (by ring), hg (x + b + c) (x + 1 + b + c) (by ring),
        hg (x + a + b + c) (x + 1 + a + b + c) (by ring)]
      unfold T4
      ring
  · have h1 : y.val < L := by
      by_contra h
      exact hy (dif_neg h)
    refine ⟨(y.val : ℤ), mem_Ico.2 ⟨Int.natCast_nonneg _, by exact_mod_cast h1⟩, ?_⟩
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val y

/-- The cube sum of the interval is a nonnegative real number. -/
theorem cubeSum_one (L : ℕ) : ∃ k : ℝ, 0 ≤ k ∧ cubeSum L (fun _ => 1) = (k : ℂ) := by
  set u : ℤ → ℝ := fun x => if 1 ≤ x ∧ x ≤ L then 1 else 0 with hu
  have hu0 : ∀ x, 0 ≤ u x := fun x => by
    simp only [hu]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hc : ∀ x, cutoffL L (fun _ => 1) x = ((u x : ℝ) : ℂ) := fun x => by
    unfold cutoffL
    simp only [hu]
    split_ifs
    · rw [Complex.ofReal_one]
    · rw [Complex.ofReal_zero]
  refine ⟨∑ x ∈ Icc (1 : ℤ) L, ∑ a ∈ Icc (-(L : ℤ)) L, ∑ b ∈ Icc (-(L : ℤ)) L,
    ∑ c ∈ Icc (-(L : ℤ)) L, u x * u (x + a) * u (x + b) * u (x + c) * u (x + a + b) *
      u (x + a + c) * u (x + b + c) * u (x + a + b + c), ?_, ?_⟩
  · refine sum_nonneg fun x _ => sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (hu0 _) (hu0 _)) (hu0 _)) (hu0 _)) (hu0 _)) (hu0 _)) (hu0 _)) (hu0 _)
  · rw [Complex.ofReal_sum]
    show ∑ x ∈ Icc (1 : ℤ) L, ∑ a ∈ Icc (-(L : ℤ)) L, ∑ b ∈ Icc (-(L : ℤ)) L,
      ∑ c ∈ Icc (-(L : ℤ)) L, cutoffL L (fun _ => 1) x * conj (cutoffL L (fun _ => 1) (x + a)) *
        conj (cutoffL L (fun _ => 1) (x + b)) * conj (cutoffL L (fun _ => 1) (x + c)) *
          cutoffL L (fun _ => 1) (x + a + b) * cutoffL L (fun _ => 1) (x + a + c) *
            cutoffL L (fun _ => 1) (x + b + c) * conj (cutoffL L (fun _ => 1) (x + a + b + c)) = _
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hc, hc, hc, hc, hc, hc, hc, hc, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mul]

/-! ### The input of Theorem 4.7 -/

/-- The sequence `f(n) = g_L(n − 1)` on `{1, …, L}`. -/
def seqF {L : ℕ} (F : Fin L → ℂ) (n : ℤ) : ℂ := eF F (n - 1)

theorem seqF_cut {L : ℕ} (F : Fin L → ℂ) (t : ℤ) : cutoffL L (seqF F) (t + 1) = eF F t := by
  unfold cutoffL seqF
  rw [add_sub_cancel_right]
  split_ifs with h
  · rfl
  · unfold eF
    rw [dif_neg fun h' => h ⟨by omega, by omega⟩]

theorem one_cut (L : ℕ) (t : ℤ) :
    cutoffL L (fun _ => 1) (t + 1) = eF (fun _ : Fin L => (1 : ℂ)) t := by
  unfold cutoffL eF
  by_cases h : 0 ≤ t ∧ t < L
  · rw [if_pos ⟨by omega, by omega⟩, dif_pos h]
  · rw [if_neg fun h' => h ⟨by omega, by omega⟩, dif_neg h]

/-- The normalized ratio bounds `‖·‖_{U³[L]}` from below. -/
theorem gowersU3_ge {L : ℕ} (hL : 0 < L) [NeZero (16 * L)] (F : Fin L → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (h : t ^ 8 ≤ intervalCubeRatio L F) : t ≤ gowersU3 L (seqF F) := by
  set R : ℝ := ((16 * L : ℕ) : ℝ) ^ 4 with hR
  have hR0 : 0 < R := by
    have : 0 < 16 * L := by omega
    positivity
  have hRc : ((16 * L : ℕ) : ℂ) ^ 4 = ((R : ℝ) : ℂ) := by
    rw [hR, Complex.ofReal_pow, Complex.ofReal_natCast]
  obtain ⟨k, hk0, hk⟩ := cubeSum_one L
  have e1 : (rawCube L (intervalExtend L F)).re = (cubeSum L (seqF F)).re / R := by
    rw [raw_eq, cubeSum_eq hL F (seqF_cut F), hRc, Complex.div_ofReal_re]
  have e2 : (rawCube L (intervalExtend L fun _ => 1)).re = k / R := by
    rw [raw_eq, cubeSum_eq hL (fun _ => 1) (one_cut L), hRc, Complex.div_ofReal_re, hk,
      Complex.ofReal_re]
  have hpos := indicator_cube_positive L hL
  rw [e2] at hpos
  have hk1 : 0 < k := by
    rcases hk0.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, zero_div] at hpos
      exact absurd hpos (lt_irrefl _)
  have hratio : intervalCubeRatio L F = (cubeSum L (seqF F)).re / k := by
    unfold intervalCubeRatio
    rw [e1, e2, div_div_div_cancel_right₀ hR0.ne']
  have h1 : t ^ 8 ≤ ‖cubeSum L (seqF F)‖ / ‖cubeSum L fun _ => 1‖ := by
    rw [hk, Complex.norm_real, Real.norm_of_nonneg hk0]
    refine h.trans ?_
    rw [hratio]
    exact div_le_div_of_nonneg_right (Complex.re_le_norm _) hk0
  have h2 : t = (t ^ 8) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  rw [h2]
  exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [(hm : Measure T16).IsNegInvariant]

/-- **The discrete input.**  If `‖g‖_U ≥ δ`, some sequence of cell averages has
`‖·‖_{U³[L]} ≥ δ/2`. -/
theorem mesh_input {g : ℝ → ℂ} (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hU : δ ≤ (Cube.unorm hm (cir g)).toReal) :
    ∃ L : ℕ, 0 < L ∧ (∀ n, ‖seqF (intervalCells L (opn g)) n‖ ≤ 1) ∧
      δ / 2 ≤ gowersU3 L (seqF (intervalCells L (opn g))) := by
  have hm' := (opn_measurable hg).aestronglyMeasurable (μ := volume)
  have hb' : ∀ᵐ x ∂(volume : Measure ℝ), ‖opn g x‖ ≤ 1 := ae_of_all _ (opn_le hb)
  have hu : δ ≤ cubeU cubeHaar (cubeExtend (opn g)) := by
    rw [extend_eq]
    refine hU.trans (le_of_eq ?_)
    rw [← unorm_opn hg hb]
    exact (U_eq (cir (opn g))).symm
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (ratio_eventual (opn g) hm' hb' δ hδ hu)
  haveI : NeZero (16 * (n + 1)) := ⟨by omega⟩
  refine ⟨n + 1, Nat.succ_pos n, fun j => ?_, gowersU3_ge (Nat.succ_pos n) _ (by positivity) ?_⟩
  · have h1 := mesh_input_cells_bound (n + 1) (Nat.succ_pos n) (opn g) hm' hb'
    unfold seqF eF
    split_ifs
    · exact h1 _
    · rw [norm_zero]
      exact zero_le_one
  · have h1 : (δ / 2) ^ 8 = δ ^ 8 / 256 := by ring
    have h2 : 0 ≤ δ ^ 8 := by positivity
    rw [h1]
    refine le_trans ?_ (hn n le_rfl)
    linarith

end

end TrilinearHilbert.Manuscript.Mesh

/-!
# Lemma 4.9 (continuous bounded inverse theorem, pp. 23–26) from Theorem 4.7

* `Atom.reix` — an atom does not depend on the names of its horizontal coordinates;
* `one_atom` — a sequence that correlates with the nilsequence of Theorem 4.7 correlates with one
  sampled chart atom;
* `transfer` — the floor interpolation of p. 25 turns it into a correlation on `[0,1)`;
* `const_bound` — all constants are quasipolynomial;
* **`lemma_4_9`** — assuming `LengSahSawhney`: there is `C` such that for `0 < δ ≤ 1`, every
  measurable `g` with `|g| ≤ 1` and `‖g‖_{U([0,1))} > δ` satisfies `|∫ ḡ φ| ≥ κ` for some bounded
  chart atom `φ` of complexity at most `H`, where `H, κ⁻¹ ≤ exp(C(1 + log(1/δ))^C)`.
-/

namespace TrilinearHilbert.Manuscript.Chart

open Finset
open scoped Real

noncomputable section

/-! ### Renaming coordinates -/

section Reindex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The atom with coordinates renamed by `e`. -/
def Atom.reix (e : ι ≃ κ) (a : Atom ι) : Atom κ where
  lam := a.lam
  β := a.β
  θ := fun k => a.θ (e.symm k)
  C := fun k l => a.C (e.symm k) (e.symm l)
  χ := fun x => a.χ fun i => x (e i)
  c := a.c

theorem qf_reix (e : ι ≃ κ) (C : Matrix ι ι ℚ) (x y : κ → ℝ) :
    qf (fun k l => C (e.symm k) (e.symm l)) x y = qf C (fun i => x (e i)) fun i => y (e i) := by
  unfold qf
  refine Fintype.sum_equiv e.symm _ _ fun k => ?_
  refine Fintype.sum_equiv e.symm _ _ fun l => ?_
  show x k * ((C (e.symm k) (e.symm l) : ℝ) * y l) =
    x (e (e.symm k)) * ((C (e.symm k) (e.symm l) : ℝ) * y (e (e.symm l)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem eval_reix (e : ι ≃ κ) (a : Atom ι) (y : ℝ) : (a.reix e).eval y = a.eval y := by
  have hterm : ∀ n : κ → ℤ, termU (a.reix e).χ (a.reix e).C ((a.reix e).hv y) n =
      termU a.χ a.C (a.hv y) (fun i => n (e i)) := by
    intro n
    have h1 : (fun i => (a.reix e).hv y (e i)) = a.hv y := by
      funext i
      show a.θ (e.symm (e i)) * y = a.θ i * y
      rw [Equiv.symm_apply_apply]
    have h2 : (fun i => ((a.reix e).hv y - lat n) (e i)) = a.hv y - lat fun i => n (e i) := by
      rw [← h1]
      rfl
    show a.χ (fun i => ((a.reix e).hv y - lat n) (e i)) *
      ep (qf (fun k l => a.C (e.symm k) (e.symm l)) ((a.reix e).hv y) ((a.reix e).hv y - lat n)) = _
    rw [qf_reix, h1, h2]
    rfl
  have h3 := (Equiv.arrowCongr e.symm (Equiv.refl ℤ)).tsum_eq fun m : ι → ℤ =>
    termU a.χ a.C (a.hv y) m
  have h4 : ∑' n : κ → ℤ, termU (a.reix e).χ (a.reix e).C ((a.reix e).hv y) n =
      ∑' m : ι → ℤ, termU a.χ a.C (a.hv y) m := (tsum_congr hterm).trans h3
  show a.c * ep (a.lam * y ^ 2 + a.β * y) * _ = _
  rw [h4]
  rfl

theorem Cx.reix {g H : ℕ} (hg : 1 ≤ g) (e : ι ≃ κ) {a : Atom ι} (h : Cx g H a) :
    Cx g H (a.reix e) where
  base := h.base
  dim := by
    rw [← Fintype.card_congr e]
    exact h.dim
  height k l := h.height _ _
  supp x hx k := by
    have h1 := h.supp (fun i => x (e i)) hx (e.symm k)
    have h2 : x (e (e.symm k)) = x k := by rw [Equiv.apply_symm_apply]
    have h3 : |x (e (e.symm k))| ≤ H := h1
    rwa [h2] at h3
  gev := pull_gev hg (Nat.cast_nonneg H) h.gev e
  unit := h.unit

end Reindex

/-! ### From the nilsequence to one sampled atom -/

/-- Shifting the argument of a polynomial orbit by one. -/
theorem orbit_shift {p r : ℕ} (z₀ θ : Fin p → ℝ) (s₀ s₁ s₂ : Fin r → ℝ) (n : ℤ) :
    polyOrbit z₀ θ s₀ s₁ s₂ (n + 1) = polyOrbit (fun i => z₀ i + θ i) θ
      (fun k => s₀ k + s₁ k + s₂ k) (fun k => s₁ k + 2 * s₂ k) s₂ n := by
  refine Prod.ext ?_ ?_
  · funext i
    show z₀ i + ((n + 1 : ℤ) : ℝ) * θ i = z₀ i + θ i + n * θ i
    push_cast
    ring
  · funext k
    show s₀ k + ((n + 1 : ℤ) : ℝ) * s₁ k + ((n + 1 : ℤ) : ℝ) ^ 2 * s₂ k =
      s₀ k + s₁ k + s₂ k + n * (s₁ k + 2 * s₂ k) + (n : ℝ) ^ 2 * s₂ k
    push_cast
    ring

/-- A sum over `{1, …, L}` as a sum over `range L`. -/
theorem sum_labels (L : ℕ) (φ : ℤ → ℂ) :
    ∑ n ∈ Icc (1 : ℤ) L, φ n = ∑ j ∈ range L, φ ((j : ℤ) + 1) := by
  refine sum_nbij' (fun n => (n - 1).toNat) (fun j => (j : ℤ) + 1) (fun n hn => ?_)
    (fun j hj => ?_) (fun n hn => ?_) (fun j _ => ?_) fun n hn => ?_
  · obtain ⟨h1, h2⟩ := mem_Icc.1 hn
    exact mem_range.2 (by omega)
  · have h1 := mem_range.1 hj
    exact mem_Icc.2 ⟨by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := mem_Icc.1 hn
    show (((n - 1).toNat : ℕ) : ℤ) + 1 = n
    omega
  · show ((j : ℤ) + 1 - 1).toNat = j
    omega
  · obtain ⟨h1, h2⟩ := mem_Icc.1 hn
    show φ n = φ ((((n - 1).toNat : ℕ) : ℤ) + 1)
    congr 1
    omega

/-- **Pigeonhole over the atoms.**  `W n` is a bounded sequence, `F n` is within `ε/2` of a
combination of total mass less than `A`. -/
theorem one_atom {L : ℕ} (hL : 0 < L) {W Φ : ℕ → ℂ} (hW : ∀ j, ‖W j‖ ≤ 1) {ε A : ℝ} (hε : 0 < ε)
    (hc : ε ≤ ‖(∑ j ∈ range L, W j * Φ j) / (L : ℂ)‖) {J : Type} [Fintype J] {c : J → ℂ}
    {b : J → ℕ → ℂ} (hA : ∑ i, ‖c i‖ < A)
    (happ : ∀ j, ‖Φ j - ∑ i, c i * b i j‖ ≤ ε / 2) :
    ∃ i, ε / (2 * A) ≤ ‖(∑ j ∈ range L, W j * b i j) / (L : ℂ)‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hA0 : 0 < A := lt_of_le_of_lt (sum_nonneg fun i _ => norm_nonneg _) hA
  have hLn : ‖(L : ℂ)‖ = L := by rw [Complex.norm_natCast]
  by_contra hcon
  push Not at hcon
  set V : J → ℂ := fun i => (∑ j ∈ range L, W j * b i j) / (L : ℂ) with hV
  -- the main term
  have e1 : (∑ j ∈ range L, W j * ∑ i, c i * b i j) / (L : ℂ) = ∑ i, c i * V i := by
    have h1 : ∀ j ∈ range L, W j * ∑ i, c i * b i j = ∑ i, c i * (W j * b i j) := fun j _ => by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl h1, sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, mul_div_assoc]
  have h1 : ‖∑ i, c i * V i‖ < ε / 2 := by
    have hκ : 0 < ε / (2 * A) := by positivity
    calc ‖∑ i, c i * V i‖ ≤ ∑ i, ‖c i * V i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖c i‖ * (ε / (2 * A)) := sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hcon i).le (norm_nonneg _)
      _ = (∑ i, ‖c i‖) * (ε / (2 * A)) := (sum_mul _ _ _).symm
      _ < A * (ε / (2 * A)) := mul_lt_mul_of_pos_right hA hκ
      _ = ε / 2 := by
          have hne := hA0.ne'
          first
          | (field_simp; done)
          | (field_simp; ring)
  -- the error
  have h2 : ‖(∑ j ∈ range L, W j * Φ j) / (L : ℂ) -
      (∑ j ∈ range L, W j * ∑ i, c i * b i j) / (L : ℂ)‖ ≤ ε / 2 := by
    rw [← sub_div, ← sum_sub_distrib, norm_div, hLn, div_le_iff₀ hL0]
    calc ‖∑ j ∈ range L, (W j * Φ j - W j * ∑ i, c i * b i j)‖
        ≤ ∑ j ∈ range L, ‖W j * Φ j - W j * ∑ i, c i * b i j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range L, ε / 2 := sum_le_sum fun j _ => by
          rw [← mul_sub, norm_mul]
          calc ‖W j‖ * ‖Φ j - ∑ i, c i * b i j‖ ≤ 1 * (ε / 2) :=
                mul_le_mul (hW j) (happ j) (norm_nonneg _) zero_le_one
            _ = ε / 2 := one_mul _
      _ = ε / 2 * L := by
          rw [sum_const, card_range, nsmul_eq_mul]
          ring
  rw [e1] at h2
  have h3 := norm_le_norm_add_norm_sub' ((∑ j ∈ range L, W j * Φ j) / (L : ℂ)) (∑ i, c i * V i)
  linarith

/-! ### The floor interpolation on `[0,1)` -/

section Transfer

open MeasureTheory

theorem int_bdd {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : ℝ → E} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (u v : ℝ) :
    IntervalIntegrable f volume u v :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hf.aestronglyMeasurable
    (ae_of_all _ fun x => by
      show ‖f x‖ ≤ ‖(1 : ℝ)‖
      rw [norm_one]
      exact hb x)

theorem etaE_measurable {E : ℕ} (hE : 1 ≤ E) : Measurable (etaE E) :=
  ((etaE_gev (g := 5) le_rfl hE).1 0).continuous.measurable

/-- **The transfer to `[0,1)`.**  `b` is an atom bounded by one at the integers. -/
theorem transfer {p g H L E : ℕ} (hg : 5 ≤ g) (hL : 0 < L) (hE : 2 ≤ E) {b : Atom (Fin p)}
    (hb : Cx g H b) (hl : 0 ≤ b.lam ∧ b.lam ≤ 1) (hβ : 0 ≤ b.β ∧ b.β ≤ 1)
    (hθ : ∀ i, 0 ≤ b.θ i ∧ b.θ i ≤ 1) (hb1 : ∀ n : ℤ, ‖b.eval n‖ ≤ 1) {f : ℝ → ℂ}
    (hf : Measurable f) (hf1 : ∀ x, ‖f x‖ ≤ 1) {κ : ℝ} (hEκ : 1 / (E : ℝ) ≤ κ / 8)
    (hw : κ ≤ ‖(∑ j ∈ range L, cellMean L f j * b.eval (j : ℤ)) / (L : ℂ)‖) :
    ∃ φ ∈ Decomposition.atoms g (enlH p H E), 3 * κ / 4 ≤ ‖∫ x in (0 : ℝ)..1, f x * φ x‖ := by
  have hE1 : 1 ≤ E := by omega
  have hEr : (2 : ℝ) ≤ E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < E := by linarith
  set A := (enl b (etaE E)).scale L with hA
  have hcx : Cx g (enlH p H E) A := by
    have h := (enl_cx hg hb hE1 hθ hl hβ).scale (L : ℝ)
    rwa [Fintype.card_fin] at h
  -- the interpolation identity
  have hval : ∀ x : ℝ, A.eval x = etaE E (L * x - (⌊(L : ℝ) * x⌋ : ℝ)) * b.eval ⌊(L : ℝ) * x⌋ := by
    intro x
    rw [hA, eval_scale, enl_eval b (enl_supp (η := etaE E) (fun h hh => etaE_support hh)
      (Nat.cast_nonneg H) hb.supp hθ), floorAtom_eq b (fun h hh => etaE_support hh) rho0_tsum,
      ← Int.self_sub_floor]
  have hA1 : ∀ x, ‖A.eval x‖ ≤ 1 := fun x => by
    rw [hval, norm_mul]
    exact mul_le_one₀ (etaE_le _ _) (norm_nonneg _) (hb1 _)
  have hfl : Measurable fun x : ℝ => ⌊(L : ℝ) * x⌋ :=
    Int.measurable_floor.comp (measurable_const.mul measurable_id)
  have hbm : Measurable fun x : ℝ => b.eval (⌊(L : ℝ) * x⌋ : ℤ) :=
    (measurable_of_countable fun n : ℤ => b.eval (n : ℝ)).comp hfl
  have hfr : Measurable fun x : ℝ => (L : ℝ) * x - (⌊(L : ℝ) * x⌋ : ℝ) :=
    (measurable_const.mul measurable_id).sub
      ((measurable_of_countable fun n : ℤ => (n : ℝ)).comp hfl)
  have hηm := (etaE_measurable hE1).comp hfr
  have ht := transfer_correlation L hL f (fun n => b.eval (n : ℝ)) (etaE E) κ (1 / (E : ℝ))
    hf1 hb1 (by positivity) (by
      rw [div_le_div_iff₀ hE0 two_pos]
      linarith) hEκ (one_sub_etaE_le E) (fun t ht => etaE_one hE1 ht.1 ht.2)
    (int_bdd (hf.mul hbm) fun x => by
      rw [norm_mul]
      exact mul_le_one₀ (hf1 x) (norm_nonneg _) (hb1 _))
    (int_bdd (hf.mul (hηm.mul hbm)) (fun x => by
      show ‖f x * (etaE E _ * b.eval _)‖ ≤ 1
      rw [norm_mul, norm_mul]
      exact mul_le_one₀ (hf1 x) (by positivity)
        (mul_le_one₀ (etaE_le _ _) (norm_nonneg _) (hb1 _))) 0 1)
    (int_bdd ((measurable_const.sub hηm).norm) fun x => by
      show ‖‖(1 : ℂ) - etaE E _‖‖ ≤ 1
      rw [norm_norm]
      exact one_sub_etaE_le E _)
    (by
      refine hw.trans (le_of_eq ?_)
      congr 1
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul])
  refine ⟨A.eval, ⟨p + 2, A.reix (finSumFinEquiv), hcx.reix (by omega) _, fun y => ?_, ?_⟩, ?_⟩
  · rw [eval_reix]
    exact hA1 y
  · funext y
    exact (eval_reix _ A y).symm
  · refine ht.trans (le_of_eq ?_)
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    show f x * _ = f x * A.eval x
    rw [hval x]

end Transfer

/-! ### Constants -/

section Constants

open Quasi Weyl

/-- The mesh. -/
def Nn (T : ℕ) : ℕ := 4 * T ^ 2 + 5

/-- `N^r T · 2K`. -/
def Wn (g T r : ℕ) : ℝ := ((Nn T : ℕ) : ℝ) ^ r * (T * (2 * perK g (Nn T) r))

/-- The bound for the mass. -/
def An (g T p r : ℕ) : ℝ := (2 * ((Nn T : ℕ) : ℝ) + 3) ^ p * Wn g T r + 1

/-- The size required of `2^{n₀}`. -/
def Xn (g T r : ℕ) : ℝ := 1 + 4 * T * Wn g T r

/-- The complexity of the charts. -/
def Hn (T p r n₀ : ℕ) : ℕ :=
  ⌈chiA p (Nn T)⌉₊ + r * (2 ^ n₀ * T) + 2 + ⌈Real.exp p⌉₊

/-- The inverse of the cutoff scale. -/
def En (g T p r : ℕ) : ℕ := ⌈16 * T * An g T p r⌉₊ + 2

theorem Wn_nonneg (g T r : ℕ) : 0 ≤ Wn g T r := by
  have := perK_nonneg g (Nn T) r
  unfold Wn
  positivity

theorem An_pos (g T p r : ℕ) : 0 < An g T p r := by
  have := Wn_nonneg g T r
  unfold An
  positivity

variable {c : ℕ}

theorem q4_Nn : IsQ4 fun p : Par4 c => ((Nn p.T : ℕ) : ℝ) :=
  (((q4_const (by norm_num : (0 : ℝ) ≤ 4)).mul (q4_T.pow (l4_const 2))).add
    (q4_const (by norm_num : (0 : ℝ) ≤ 5))).congr fun p => by
      unfold Nn
      first
      | (push_cast; done)
      | (push_cast; ring)

theorem q4_Wn (g : ℕ) : IsQ4 fun p : Par4 c => Wn g p.T p.D :=
  (q4_Nn.pow l4_D).mul (q4_T.mul ((q4_const zero_le_two).mul
    (q4_shell g 2 (q4_cut.mul q4_Nn) l4_D)))

theorem q4_Xn (g : ℕ) : IsQ4 fun p : Par4 c => Xn g p.T p.D :=
  (q4_const zero_le_one).add (((q4_const (by norm_num : (0 : ℝ) ≤ 4)).mul q4_T).mul (q4_Wn g))

theorem q4_exp : IsQ4 fun p : Par4 c => Real.exp (p.D : ℝ) :=
  ⟨fun _ => (Real.exp_pos _).le, 1, fun p => by
    refine Real.exp_le_exp.2 ?_
    rw [Nat.cast_one, one_mul, pow_one]
    linarith [p.hD]⟩

/-- `(2N+3)^p P + 1`. -/
theorem q4_An : IsQ4 fun p : Par4 c => (2 * ((Nn p.T : ℕ) : ℝ) + 3) ^ p.D * (p.P : ℝ) + 1 :=
  (((((q4_const zero_le_two).mul q4_Nn).add (q4_const (by norm_num : (0 : ℝ) ≤ 3))).pow l4_D).mul
    q4_P).add (q4_const zero_le_one)

/-- The bound for `Hn`; `q₀` plays the role of `r` and `H` that of `Xn`. -/
theorem q4_Hn : IsQ4 fun p : Par4 c =>
    (chiA p.D (Nn p.T) + 1) + (p.q₀ : ℝ) * ((2 * (p.H : ℝ)) * p.T) + 2 + (Real.exp (p.D : ℝ) + 1) :=
  (((((((q4_const (by norm_num : (0 : ℝ) ≤ 4)).mul q4_cut).mul (q4_cut.mul q4_Nn)).add
    (q4_const zero_le_one)).add (q4_q.mul (((q4_const zero_le_two).mul q4_H).mul q4_T))).add
      (q4_const zero_le_two)).add (q4_exp.add (q4_const zero_le_one)))

theorem q4_transH : IsQ4 fun p : Par4 c => ((transH p.D 1 p.H : ℕ) : ℝ) :=
  ((((q4_const (by norm_num : (0 : ℝ) ≤ 28)).mul q4_H).mul ((q4_const zero_le_one).add
    ((q4_D.pow (l4_const 2)).mul q4_H))).add (q4_const zero_le_one)).congr fun p => by
      unfold transH
      first
      | (push_cast; done)
      | (push_cast; ring)

/-- The bound for `enlH`; `P` plays the role of `E`. -/
theorem q4_enl : IsQ4 fun p : Par4 c =>
    (enlA p.D (transH p.D 1 p.H) p.P + 1) + 9 * ((transH p.D 1 p.H : ℕ) : ℝ) := by
  have h4 := q4_const (c := c) (by norm_num : (0 : ℝ) ≤ 4)
  have hE := (q4_const (c := c) (by norm_num : (0 : ℝ) ≤ 3000)).mul q4_P
  have hb : IsQ4 fun p : Par4 c => bigQ p.D (transH p.D 1 p.H) :=
    ((q4_const zero_le_two).mul (((q4_D.pow (l4_const 2)).mul (q4_const zero_le_one)).mul
      q4_transH)).add (q4_const zero_le_one)
  have i1 := (h4.mul (q4_transH.mul (q4_const zero_le_two))).mul ((h4.mul hE).mul hE)
  have i2 := (h4.mul i1).mul (q4_const (by norm_num : (0 : ℝ) ≤ 36000000))
  have i3 := (h4.mul i2).mul ((q4_const (by norm_num : (0 : ℝ) ≤ 7)).mul (q4_const zero_le_one))
  have hA : IsQ4 fun p : Par4 c => enlA p.D (transH p.D 1 p.H) p.P :=
    (h4.mul i3).mul (q4_quad hb (q4_transH.add (q4_const zero_le_one)))
  exact (hA.add (q4_const zero_le_one)).add ((q4_const (by norm_num : (0 : ℝ) ≤ 9)).mul q4_transH)

/-- **All constants are quasipolynomial.** -/
theorem const_bound (g c : ℕ) : ∃ C : ℕ, ∀ {p r T n₀ : ℕ} {y : ℝ}, 0 ≤ y → (p : ℝ) ≤ y →
    (r : ℝ) ≤ y → (T : ℝ) ≤ qp c y → (2 : ℝ) ^ n₀ ≤ 2 * Xn g T r →
      ((enlH p (transH p 1 (Hn T p r n₀)) (En g T p r) : ℕ) : ℝ) ≤ qp C y ∧
        3 * T * An g T p r ≤ qp C y := by
  -- first stage: `Xn` and `Wn`
  obtain ⟨C₁, h₁⟩ := (q4_Xn (c := c) g).bd
  obtain ⟨C₂, h₂⟩ := (q4_Wn (c := c) g).bd
  set c₂ := c + (2 + C₁ + 1) + (2 + C₂ + 1) + 1 with hc₂
  -- second stage: `Hn`, `En` and the correlation
  obtain ⟨C₃, h₃⟩ := (q4_Hn (c := c₂)).bd
  obtain ⟨C₄, h₄⟩ := ((((q4_const (c := c₂) (by norm_num : (0 : ℝ) ≤ 16)).mul q4_T).mul
    q4_An).add (q4_const (by norm_num : (0 : ℝ) ≤ 3))).bd
  obtain ⟨C₅, h₅⟩ := (((q4_const (c := c₂) (by norm_num : (0 : ℝ) ≤ 3)).mul q4_T).mul q4_An).bd
  set c₃ := C₃ + C₄ + 1 with hc₃
  obtain ⟨C₆, h₆⟩ := (q4_enl (c := c₃)).bd
  refine ⟨C₅ + C₆, ?_⟩
  intro p r T n₀ y hy hp hr hT hn
  have o1 : ∀ k, (((1 : ℕ) : ℝ)) ≤ qp k y := fun k => by
    rw [Nat.cast_one]
    exact one_le_qp k hy
  have oε : ∀ k, 1 / (1 : ℝ) ≤ qp k y := fun k => by
    rw [div_one]
    exact one_le_qp k hy
  have hW0 := Wn_nonneg g T r
  have hX0 : 0 ≤ Xn g T r := by
    unfold Xn
    positivity
  set P₁ : Par4 c := ⟨r, 1, T, 1, 1, 1, y, hy, hr, o1 c, hT, o1 c, o1 c, one_pos, oε c⟩ with hP₁
  have a1 : Xn g T r ≤ qp C₁ y := h₁ P₁
  have a2 : Wn g T r ≤ qp C₂ y := h₂ P₁
  set X := ⌈Xn g T r⌉₊ with hX
  set W := ⌈Wn g T r⌉₊ with hW
  have b1 : (X : ℝ) ≤ qp c₂ y := ((Nat.ceil_lt_add_one hX0).le.trans
    (add_le_qp hy a1 (one_le_qp 1 hy))).trans (qp_mono (by omega) hy)
  have b2 : (W : ℝ) ≤ qp c₂ y := ((Nat.ceil_lt_add_one hW0).le.trans
    (add_le_qp hy a2 (one_le_qp 1 hy))).trans (qp_mono (by omega) hy)
  have b3 : (r : ℝ) ≤ qp c₂ y := (hr.trans self_le_qp).trans (qp_mono (by omega) hy)
  have b4 : (T : ℝ) ≤ qp c₂ y := hT.trans (qp_mono (by omega) hy)
  set P₂ : Par4 c₂ := ⟨p, X, T, r, W, 1, y, hy, hp, b1, b4, b3, b2, one_pos, oε c₂⟩ with hP₂
  have hN0 : (0 : ℝ) ≤ ((Nn T : ℕ) : ℝ) := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have d1 : An g T p r ≤ (2 * ((Nn T : ℕ) : ℝ) + 3) ^ p * (W : ℝ) + 1 := by
    unfold An
    exact add_le_add (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)) le_rfl
  have d2 : ((En g T p r : ℕ) : ℝ) ≤ qp C₄ y := by
    refine le_trans ?_ (h₄ P₂)
    show ((En g T p r : ℕ) : ℝ) ≤ 16 * (T : ℝ) * ((2 * ((Nn T : ℕ) : ℝ) + 3) ^ p * (W : ℝ) + 1) + 3
    unfold En
    have h := (Nat.ceil_lt_add_one (a := 16 * (T : ℝ) * An g T p r)
      (mul_nonneg (by positivity) (An_pos g T p r).le)).le
    have h' := mul_le_mul_of_nonneg_left d1 (by positivity : (0 : ℝ) ≤ 16 * T)
    push_cast
    linarith
  have d3 : 3 * T * An g T p r ≤ qp C₅ y :=
    (mul_le_mul_of_nonneg_left d1 (by positivity)).trans (h₅ P₂)
  have d4 : ((Hn T p r n₀ : ℕ) : ℝ) ≤ qp C₃ y := by
    refine le_trans ?_ (h₃ P₂)
    show ((Hn T p r n₀ : ℕ) : ℝ) ≤ (chiA p (Nn T) + 1) + (r : ℝ) * ((2 * (X : ℝ)) * T) + 2 +
      (Real.exp (p : ℝ) + 1)
    unfold Hn
    have k1 := (Nat.ceil_lt_add_one (chiA_nonneg p (Nn T))).le
    have k2 := (Nat.ceil_lt_add_one (Real.exp_pos (p : ℝ)).le).le
    have k3 : (2 : ℝ) ^ n₀ ≤ 2 * (X : ℝ) := hn.trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
    have k4 : (r : ℝ) * ((2 : ℝ) ^ n₀ * T) ≤ (r : ℝ) * ((2 * (X : ℝ)) * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k3 hT0) (Nat.cast_nonneg r)
    push_cast
    linarith
  have e1 : ((Hn T p r n₀ : ℕ) : ℝ) ≤ qp c₃ y := d4.trans (qp_mono (by omega) hy)
  have e2 : ((En g T p r : ℕ) : ℝ) ≤ qp c₃ y := d2.trans (qp_mono (by omega) hy)
  set P₃ : Par4 c₃ := ⟨p, Hn T p r n₀, 1, 1, En g T p r, 1, y, hy, hp, e1, o1 c₃, o1 c₃, e2,
    one_pos, oε c₃⟩ with hP₃
  refine ⟨?_, d3.trans (qp_mono (by omega) hy)⟩
  refine le_trans ?_ ((h₆ P₃).trans (qp_mono (by omega) hy))
  show ((enlH p (transH p 1 (Hn T p r n₀)) (En g T p r) : ℕ) : ℝ) ≤
    (enlA p (transH p 1 (Hn T p r n₀)) (En g T p r) + 1) +
      9 * ((transH p 1 (Hn T p r n₀) : ℕ) : ℝ)
  unfold enlH
  have h := (Nat.ceil_lt_add_one (enlA_nonneg p (transH p 1 (Hn T p r n₀)) (En g T p r))).le
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

end Constants

end

end TrilinearHilbert.Manuscript.Chart

namespace TrilinearHilbert.Manuscript.Decomposition

open MeasureTheory Finset Chart Quasi VonNeumann
open scoped ComplexConjugate Real

noncomputable section

/-- One function: the atom produced from the witness of Theorem 4.7, with explicit constants. -/
theorem inverse_one {g : ℕ} (hg : 5 ≤ g) {f : ℝ → ℂ} (hf : Measurable f) (hf1 : ∀ x, ‖f x‖ ≤ 1)
    {C L : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL : 0 < L)
    (hw : InverseWitness C L (Mesh.seqF (intervalCells L f)) δ) :
    ∃ (p r T n₀ : ℕ) (φ : ℝ → ℂ), (p : ℝ) ≤ C * (1 + Real.log (1 / δ)) ^ C ∧
      (r : ℝ) ≤ C * (1 + Real.log (1 / δ)) ^ C ∧ (T : ℝ) ≤ quasiBound C δ + 1 ∧ 1 ≤ T ∧
      (2 : ℝ) ^ n₀ ≤ 2 * Xn g T r ∧
      φ ∈ atoms g (enlH p (transH p 1 (Hn T p r n₀)) (En g T p r)) ∧
      1 / (3 * T * An g T p r) ≤ ‖∫ x in (0 : ℝ)..1, f x * φ x‖ := by
  obtain ⟨p, r, G, z₀, θ, s₀, s₁, s₂, F, M, ε, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := hw
  have hM0 : 0 < M := lt_of_lt_of_le (inv_pos.2 w7) w8
  -- an integer above the complexity
  set T : ℕ := ⌈M⌉₊ with hT
  have hMT : M ≤ T := Nat.le_ceil _
  have hT1 : 1 ≤ T := Nat.one_le_ceil_iff.2 hM0
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hT0 : (0 : ℝ) < T := by linarith
  have hTq : (T : ℝ) ≤ quasiBound C δ + 1 := by
    refine (Nat.ceil_lt_add_one hM0.le).le.trans ?_
    linarith
  have hεT : 1 / (T : ℝ) ≤ ε := by
    rw [div_le_iff₀ hT0]
    have h1 : ε⁻¹ ≤ T := w8.trans hMT
    have h2 := mul_le_mul_of_nonneg_left h1 w7.le
    rwa [mul_inv_cancel₀ w7.ne'] at h2
  have hF : NilF G F T := ⟨hTr, w4, fun a => (w5 a).trans hMT, fun a b ha hb =>
    (w6 a b ha hb).trans (mul_le_mul_of_nonneg_right hMT dist_nonneg)⟩
  have hG : ∀ k i j, |(G.coeff k i j : ℝ)| ≤ T := fun k i j => (w3 k i j).trans hMT
  -- parameters
  have hW0 := Wn_nonneg g T r
  have hX1 : 1 ≤ Xn g T r := by
    unfold Xn
    have : 0 ≤ 4 * (T : ℝ) * Wn g T r := by positivity
    linarith
  obtain ⟨n₀, hn1, hn2⟩ := exists_two_pow hX1
  set H := Hn T p r n₀ with hH
  have hH2 : 2 ≤ H := by
    rw [hH]
    unfold Hn
    omega
  have hHr : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hle : ⌈chiA p (Nn T)⌉₊ ≤ H ∧ r * (2 ^ n₀ * T) ≤ H ∧ ⌈Real.exp p⌉₊ ≤ H := by
    rw [hH]
    unfold Hn
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hd : (p : ℝ) ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le hHr]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle.2.2)
  have hc : chiA p (Nn T) ≤ H := (Nat.le_ceil _).trans (by exact_mod_cast hle.1)
  have hr2 : (r : ℝ) * (2 ^ n₀ * T) ≤ H := by exact_mod_cast hle.2.1
  -- the atoms along the shifted orbit
  obtain ⟨J, hJ, c, b, c1, c2, c3⟩ := nil_atoms hg hF hG (N := Nn T) (by unfold Nn; omega) n₀ hH2 hd
    hc hr2 (fun i => z₀ i + θ i) θ (fun k => s₀ k + s₁ k + s₂ k) (fun k => s₁ k + 2 * s₂ k) s₂
  have hA : ∑ j, ‖c j‖ < An g T p r := by
    refine lt_of_le_of_lt c1 ?_
    have e : (((2 * Nn T + 3) ^ p * Nn T ^ r : ℕ) : ℝ) * (T * (2 * perK g (Nn T) r)) =
        (2 * ((Nn T : ℕ) : ℝ) + 3) ^ p * Wn g T r := by
      unfold Wn
      push_cast
      ring
    rw [e]
    unfold An
    linarith
  -- the error is at most `ε/2`
  have herr : (T : ℝ) / ((Nn T : ℕ) : ℝ) +
      ((Nn T ^ r : ℕ) : ℝ) * (T * (2 * perK g (Nn T) r / 2 ^ n₀)) ≤ ε / 2 := by
    have h2n : (0 : ℝ) < 2 ^ n₀ := by positivity
    have hN : ((Nn T : ℕ) : ℝ) = 4 * (T : ℝ) ^ 2 + 5 := by
      unfold Nn
      first
      | (push_cast; done)
      | (push_cast; ring)
    have k1 : (T : ℝ) / ((Nn T : ℕ) : ℝ) ≤ 1 / (4 * T) := by
      rw [hN, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (T : ℝ) * (4 * T) = 4 * (T : ℝ) ^ 2 by ring]
    have k2 : ((Nn T ^ r : ℕ) : ℝ) * (T * (2 * perK g (Nn T) r / 2 ^ n₀)) ≤ 1 / (4 * T) := by
      have e : ((Nn T ^ r : ℕ) : ℝ) * (T * (2 * perK g (Nn T) r / 2 ^ n₀)) =
          Wn g T r / 2 ^ n₀ := by
        unfold Wn
        push_cast
        ring
      rw [e, div_le_div_iff₀ h2n (by positivity)]
      have h1 : 1 + 4 * (T : ℝ) * Wn g T r ≤ 2 ^ n₀ := hn1
      linarith [show Wn g T r * (4 * (T : ℝ)) = 4 * (T : ℝ) * Wn g T r by ring]
    have k3 : 1 / (4 * (T : ℝ)) + 1 / (4 * T) = 1 / T / 2 := by
      have hne := hT0.ne'
      first
      | (field_simp; done)
      | (field_simp; ring)
      | (field_simp; norm_num)
    calc _ ≤ 1 / (4 * (T : ℝ)) + 1 / (4 * T) := add_le_add k1 k2
      _ = 1 / T / 2 := k3
      _ ≤ ε / 2 := by linarith
  -- the correlation over `range L`
  have hL' : ε ≤ ‖(∑ j ∈ range L, cellMean L f j *
      F (polyOrbit z₀ θ s₀ s₁ s₂ ((j : ℤ) + 1))) / (L : ℂ)‖ := by
    refine w9.trans (le_of_eq ?_)
    rw [sum_labels L fun n => Mesh.seqF (intervalCells L f) n *
      F (polyOrbit z₀ θ s₀ s₁ s₂ n)]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    have hjL := mem_range.1 hj
    have e : Mesh.seqF (intervalCells L f) ((j : ℤ) + 1) = cellMean L f j := by
      unfold Mesh.seqF Mesh.eF
      rw [dif_pos ⟨by omega, by omega⟩]
      show cellMean L f ((j : ℤ) + 1 - 1).toNat = _
      congr 1
      omega
    rw [e]
  have hcell : ∀ j, ‖cellMean L f j‖ ≤ 1 := fun j =>
    cell_mean_bound L j hL f 1 fun x _ => hf1 x
  obtain ⟨i, hi⟩ := one_atom hL hcell w7 hL' (b := fun i j => (b i).eval ((j : ℤ) : ℝ)) hA fun j => by
    have h := (c3 j).trans herr
    rw [← orbit_shift z₀ θ s₀ s₁ s₂ (j : ℤ)] at h
    exact h
  obtain ⟨m1, m2, m3, m4, m5⟩ := c2 i
  have hA0 := An_pos g T p r
  -- the scale of the cutoff
  have hE2 : 2 ≤ En g T p r := Nat.le_add_left _ _
  set κ := ε / (2 * An g T p r) with hκ
  have hκT : 1 / (2 * T * An g T p r) ≤ κ := by
    rw [hκ]
    calc 1 / (2 * T * An g T p r) = 1 / T / (2 * An g T p r) := by
          rw [div_div]
          congr 1
          ring
      _ ≤ _ := div_le_div_of_nonneg_right hεT (by positivity)
  have hEκ : 1 / ((En g T p r : ℕ) : ℝ) ≤ κ / 8 := by
    have h1 : 16 * T * An g T p r ≤ ((En g T p r : ℕ) : ℝ) := by
      unfold En
      push_cast
      linarith [Nat.le_ceil (16 * (T : ℝ) * An g T p r)]
    have h2 : 0 < 16 * T * An g T p r := by positivity
    calc 1 / ((En g T p r : ℕ) : ℝ) ≤ 1 / (16 * T * An g T p r) :=
          one_div_le_one_div_of_le h2 h1
      _ = 1 / (2 * T * An g T p r) / 8 := by
          rw [div_div]
          congr 1
          ring
      _ ≤ κ / 8 := by linarith
  obtain ⟨φ, hφ, hφκ⟩ := transfer hg hL hE2 m1 m2 m3 m4 m5 hf hf1 hEκ hi
  refine ⟨p, r, T, n₀, φ, ?_, ?_, hTq, hT1, hn2, hφ, le_trans ?_ hφκ⟩
  · refine le_trans ?_ w1
    exact_mod_cast Nat.le_add_right p r
  · refine le_trans ?_ w1
    exact_mod_cast Nat.le_add_left r p
  · have h1 : 1 / (3 * T * An g T p r) = 2 / 3 * (1 / (2 * T * An g T p r)) := by
      have hne := hT0.ne'
      have hne' := hA0.ne'
      first
      | (field_simp; done)
      | (field_simp; ring)
      | (field_simp; norm_num)
    have h2 : 0 ≤ 1 / (2 * T * An g T p r) := by positivity
    rw [h1]
    linarith

/-- Quasipolynomial in `y ≤ C(1+x)^C` is quasipolynomial in `x`. -/
theorem qp_comp (C C' : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ C * (1 + x) ^ C) :
    qp C' y ≤ qp (C' * (C + 1) ^ C' + C * C') x := by
  have h1 : 1 / Real.exp (-y) = Real.exp y := by rw [Real.exp_neg, one_div, inv_inv]
  have h2 := quasiBound_comp C C' hx (Real.exp_pos (-y)) (Real.exp_le_one_iff.2 (by linarith)) (by
    rw [h1]
    exact Real.exp_le_exp.2 h)
  have h3 : quasiBound C' (Real.exp (-y)) = qp C' y := by
    rw [quasiBound_eq, h1, Real.log_exp]
  rwa [h3] at h2

/-- Enlarging the complexity. -/
theorem atoms_mono {g H H' : ℕ} (h : H ≤ H') : atoms g H ⊆ atoms g H' := by
  rintro φ ⟨d, a, ha, hb, rfl⟩
  exact ⟨d, a, ha.mono h, hb, rfl⟩

/-- The conjugate of a bounded atom. -/
theorem atoms_conj {g H : ℕ} {φ : ℝ → ℂ} (h : φ ∈ atoms g H) :
    (fun x => conj (φ x)) ∈ atoms g H := by
  obtain ⟨d, a, ha, hb, rfl⟩ := h
  refine ⟨d, a.conj, ha.conj, fun y => ?_, funext fun y => eval_conj a y⟩
  rw [← eval_conj, Complex.norm_conj]
  exact hb y

variable [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [(hm : Measure T16).IsNegInvariant]

/-- **Lemma 4.9 (continuous bounded inverse theorem)**, from Theorem 4.7. -/
theorem lemma_4_9 (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) :
    ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ (H : ℕ) (κ : ℝ), 2 ≤ H ∧
      (H : ℝ) ≤ quasiBound C δ ∧ 0 < κ ∧ 1 / κ ≤ quasiBound C δ ∧ Inverse49 (atoms g H) δ κ := by
  obtain ⟨C₀, _, hinv⟩ := hLSS
  obtain ⟨C₁, hC₁⟩ := const_bound g 5
  -- the constants, first in terms of `x' = log(2/δ)`
  set C₂ := C₁ * (C₀ + 1) ^ C₁ + C₀ * C₁ with hC₂
  set C₃ := C₂ + 2 with hC₃
  set C₄ := C₃ * (1 + 1) ^ C₃ + 1 * C₃ with hC₄
  refine ⟨C₄, fun δ hδ hδ1 => ?_⟩
  set x := Real.log (1 / δ) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  set x' := Real.log (1 / (δ / 2)) with hx'
  have hδ2 : 0 < δ / 2 := by linarith
  have hx'x : x' ≤ 1 + x := by
    have e : 1 / (δ / 2) = 2 * (1 / δ) := by
      rw [one_div_div, mul_one_div]
    rw [hx', e, Real.log_mul two_ne_zero (one_div_pos.2 hδ).ne']
    linarith [Real.log_two_lt_d9]
  have hx'0 : 0 ≤ x' := Real.log_nonneg ((one_le_div hδ2).2 (by linarith))
  set y : ℝ := C₀ * (1 + x') ^ C₀ with hy
  have hy0 : 0 ≤ y := by positivity
  have q1 : qp C₁ y ≤ qp C₂ x' := qp_comp C₀ C₁ hx'0 hy0 le_rfl
  -- `x' ≤ 1·(1+x)^1`
  have q2 : qp C₃ x' ≤ qp C₄ x := qp_comp 1 C₃ hx0 hx'0 (by
    rw [Nat.cast_one, one_mul, pow_one]
    exact hx'x)
  set B : ℝ := qp C₃ x' with hB
  have hB2 : 2 ≤ B := by
    have h1 : ((2 : ℕ) : ℝ) ≤ qp 2 x' := nat_le_qp 2 hx'0
    rw [Nat.cast_ofNat] at h1
    exact h1.trans (qp_mono (by omega) hx'0)
  have hB0 : 0 < B := by linarith
  have h12 : qp C₁ y ≤ B := q1.trans (qp_mono (by omega) hx'0)
  refine ⟨⌊B⌋₊, 1 / B, ?_, ?_, one_div_pos.2 hB0, ?_, ?_⟩
  · exact Nat.le_floor (by rw [Nat.cast_ofNat]; exact hB2)
  · exact (Nat.floor_le hB0.le).trans q2
  · rw [one_div_one_div]
    exact q2
  · intro u hu hu1 hU
    obtain ⟨L, hL, hs1, hs2⟩ := Mesh.mesh_input hu hu1 hδ hU.le
    have hwit := hinv L _ (δ / 2) hL hδ2 (by linarith) hs1 hs2
    have hom := Mesh.opn_measurable hu
    have ho1 := Mesh.opn_le hu1
    obtain ⟨p, r, T, n₀, φ, k1, k2, k3, k4, k5, k6, k7⟩ :=
      inverse_one hg hom ho1 hδ2 (by linarith) hL hwit
    have hT5 : (T : ℝ) ≤ qp 5 y := by
      have h1 : quasiBound C₀ (δ / 2) = Real.exp y := rfl
      rw [h1] at k3
      have h2 : Real.exp y + 1 ≤ 2 * Real.exp y := by
        linarith [Real.one_le_exp hy0]
      have h3 : (2 : ℝ) * Real.exp y ≤ Real.exp (1 + y) := by
        rw [Real.exp_add]
        have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos y).le
      have h5 : Real.exp (1 + y) = qp 1 y := by
        unfold qp
        rw [Nat.cast_one, one_mul, pow_one]
      calc (T : ℝ) ≤ Real.exp (1 + y) := (k3.trans h2).trans h3
        _ = qp 1 y := h5
        _ ≤ qp 5 y := qp_mono (by norm_num) hy0
    obtain ⟨t1, t2⟩ := hC₁ hy0 k1 k2 hT5 k5
    have hφ : φ ∈ atoms g ⌊B⌋₊ := atoms_mono (Nat.le_floor (t1.trans h12)) k6
    refine ⟨fun z => conj (φ z), atoms_conj hφ, ?_⟩
    -- the two integrals agree
    have e1 : ∫ z, u z * φ z ∂ν0 = ∫ z in (0 : ℝ)..1, Mesh.opn u z * φ z := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_Ico_eq_integral_Ioo]
      refine integral_congr_ae ((Mesh.opn_ae u).mono fun z hz => ?_)
      show u z * φ z = Mesh.opn u z * φ z
      rw [hz]
    have e2 : ∫ z, conj (u z) * conj (φ z) ∂ν0 = conj (∫ z, u z * φ z ∂ν0) := by
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show conj (u z) * conj (φ z) = conj (u z * φ z)
      rw [map_mul]
    rw [e2, Complex.norm_conj, e1]
    refine le_trans ?_ k7
    have hTA : 0 < 3 * (T : ℝ) * An g T p r := by
      have h1 : (0 : ℝ) < T := by exact_mod_cast k4
      have h2 := An_pos g T p r
      positivity
    exact one_div_le_one_div_of_le hTA (t2.trans h12)

/-- **Lemma 4.10 from Theorem 4.7**: Lemma 4.9 removes the hypothesis of `lemma_4_10_atoms`.  The
decomposition holds with `M, H ≤ exp(C(1 + log(1/σ))^C)`. -/
theorem lemma_4_10 (hLSS : LengSahSawhney) {g : ℕ} (hg : 5 ≤ g) :
    ∃ C : ℕ, ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∃ (H : ℕ) (M : ℝ), 2 ≤ H ∧ (H : ℝ) ≤ quasiBound C (σ ^ 2) ∧
      0 < M ∧ M ≤ 2 * quasiBound C (σ ^ 2) ∧ ∀ {a r : ℝ}, 0 < r → ∀ {f : ℝ → ℂ}, Measurable f →
        (∀ x ∈ Set.Ico a (a + r), ‖f x‖ ≤ 1) →
        ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (φ : ι → ℝ → ℂ) (u v : ℝ → ℂ),
          (∀ i, φ i ∈ atoms g H) ∧ ∑ i, |c i| ≤ M ∧ Measurable u ∧ Measurable v ∧
            MemLp (nrm a r u) 2 ν0 ∧ MemLp (nrm a r v) 2 ν0 ∧
              (∀ x ∈ Set.Ico a (a + r), f x = ∑ i, (c i : ℂ) * φ i ((x - a) / r) + u x + v x) ∧
                (Cube.unorm hm (cir (nrm a r u))).toReal ≤ σ ∧
                  (eLpNorm (nrm a r v) 1 ν0).toReal ≤ 2 * σ := by
  obtain ⟨C, hC⟩ := lemma_4_9 hLSS hg
  refine ⟨C, fun σ hσ hσ1 => ?_⟩
  obtain ⟨H, κ, h1, h2, h3, h4, h5⟩ := hC (σ ^ 2) (by positivity) (pow_le_one₀ hσ.le hσ1)
  have hq : 0 < quasiBound C (σ ^ 2) := Real.exp_pos _
  refine ⟨H, 2 * quasiBound C (σ ^ 2), h1, h2, by positivity, le_rfl, fun hr f hf hf1 => ?_⟩
  refine lemma_4_10_atoms g h1 hσ h3 (by positivity) ?_ h5 hr hf hf1
  calc 2 * σ / κ = 2 * σ * (1 / κ) := by rw [mul_one_div]
    _ ≤ 2 * 1 * quasiBound C (σ ^ 2) :=
        mul_le_mul (by linarith) h4 (one_div_pos.2 h3).le (by norm_num)
    _ = _ := by ring

end

end TrilinearHilbert.Manuscript.Decomposition
