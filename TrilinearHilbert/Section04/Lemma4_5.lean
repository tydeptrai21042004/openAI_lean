/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section04.Charts
import TrilinearHilbert.Section04.Lemma4_8
import TrilinearHilbert.Section04.Theorem4_7

/-!
# Lemma 4.5 (progression separation), one atom at a time (pp. 20–21)

## Contents

1. Lemma 4.5 (progression separation), one atom at a time (pp. 20–21)
2. Lemma 4.5 (progression separation) for a pair of atoms (pp. 20–21)
-/

/-!
# Lemma 4.5 (progression separation), one atom at a time (pp. 20–21)

For an atom `φ` read at `y_i = x + i t`, and two other slots `a ≠ b`, the paper writes
`φ(y_i) = ∑ c ψ_a(y_a) ψ_b(y_b) Q(t)`, absolutely convergent, with the coefficient mass of the
dyadic shell `T` at most `D T^(-q)`.

* `periodize`, `periodize_gev`: periodic extension of an amplitude supported in a small cube;
* `fourier_expansion`: its Fourier series, from `fourier_from_global_chains`,
  with the shell bounds;
* `phase_split`: the exact phase identity (the numbers `α_j` and `S = ∑ j² α_j`);
* `amp`: the coupled amplitude `ρ(d_a) ρ(d_b) ρ(d) E(…) χ(…)`, and `amp_gev`;
* `lattice_split`: inserting the partitions of unity and the equality cutoff;
* **`lemma_4_5_one`**: the expansion, its shell masses, and the three factors as atoms.

The two-atom statement is obtained in `Section04/Lemma4_5.lean`.
-/

namespace TrilinearHilbert.Manuscript.Chart

open Finset
open scoped Real BigOperators

noncomputable section

/-! ### Periodic extension -/

section Periodize

variable {J : Type*} [Fintype J]

/-- Reduce every coordinate to `[-1/2, 1/2]`. -/
def periodize (Φ : (J → ℝ) → ℂ) (x : J → ℝ) : ℂ := Φ fun j => x j - (round (x j) : ℝ)

theorem periodize_periodic (Φ : (J → ℝ) → ℂ) (x : J → ℝ) (m : J → ℤ) :
    periodize Φ (fun j => x j + (m j : ℝ)) = periodize Φ x := by
  unfold periodize
  congr 1
  funext j
  rw [round_add_intCast]
  push_cast
  ring

theorem periodize_eq (Φ : (J → ℝ) → ℂ) {x : J → ℝ} (hx : ∀ j, |x j| < 1 / 2) :
    periodize Φ x = Φ x := by
  unfold periodize
  congr 1
  funext j
  obtain ⟨h1, h2⟩ := abs_lt.1 (hx j)
  have h : round (x j) = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor
    · rw [Int.cast_zero]
      linarith
    · rw [Int.cast_zero]
      linarith
  rw [h, Int.cast_zero, sub_zero]

/-- Near every point the periodic extension is one translate of `Φ`. -/
theorem periodize_local {Φ : (J → ℝ) → ℂ} (hΦ : ∀ x, Φ x ≠ 0 → ∀ j, |x j| < 1 / 4)
    (x₀ : J → ℝ) :
    periodize Φ =ᶠ[nhds x₀] fun x => Φ (x + fun j => -(round (x₀ j) : ℝ)) := by
  filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
  have hd : ∀ j, |x j - x₀ j| < 1 / 4 := fun j => by
    have h1 : ‖(x - x₀) j‖ ≤ ‖x - x₀‖ := norm_le_pi_norm (x - x₀) j
    have h2 : ‖x - x₀‖ < 1 / 4 := by
      rw [← dist_eq_norm]
      exact hx
    exact lt_of_le_of_lt h1 h2
  by_cases hall : ∀ j, round (x j) = round (x₀ j)
  · show Φ (fun j => x j - (round (x j) : ℝ)) = _
    congr 1
    funext j
    show x j - (round (x j) : ℝ) = x j + -(round (x₀ j) : ℝ)
    rw [hall j]
    ring
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have h1 := abs_le.1 (abs_sub_round (x j))
    have h2 := abs_le.1 (abs_sub_round (x₀ j))
    have h3 := abs_lt.1 (hd j)
    have hsep : (round (x j) : ℝ) + 1 ≤ round (x₀ j) ∨ (round (x₀ j) : ℝ) + 1 ≤ round (x j) := by
      rcases lt_or_gt_of_ne hj with h | h
      · left
        exact_mod_cast h
      · right
        exact_mod_cast h
    have hL : Φ (fun j => x j - (round (x j) : ℝ)) = 0 := by
      by_contra h0
      have h4 : |x j - (round (x j) : ℝ)| < 1 / 4 := hΦ _ h0 j
      obtain ⟨h5, h6⟩ := abs_lt.1 h4
      rcases hsep with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have hR : Φ (x + fun j => -(round (x₀ j) : ℝ)) = 0 := by
      by_contra h0
      have h4 : |x j + -(round (x₀ j) : ℝ)| < 1 / 4 := hΦ _ h0 j
      obtain ⟨h5, h6⟩ := abs_lt.1 h4
      rcases hsep with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    show Φ (fun j => x j - (round (x j) : ℝ)) = _
    rw [hL, hR]

/-- **The periodic extension satisfies the same Gevrey bounds.** -/
theorem periodize_gev {g : ℕ} {A : ℝ} {Φ : (J → ℝ) → ℂ} (h : Gev g A Φ)
    (hΦ : ∀ x, Φ x ≠ 0 → ∀ j, |x j| < 1 / 4) : Gev g A (periodize Φ) := by
  constructor
  · intro n
    refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
    exact ((h.1 n).comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (periodize_local hΦ x₀)
  · intro k x₀
    have e := ((periodize_local hΦ x₀).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
    have e2 : iteratedFDeriv ℝ k (fun x => Φ (x + fun j => -(round (x₀ j) : ℝ))) x₀ =
        iteratedFDeriv ℝ k Φ (x₀ + fun j => -(round (x₀ j) : ℝ)) :=
      iteratedFDeriv_comp_add_right k _ x₀
    rw [e, e2]
    exact h.2 k _

end Periodize

/-! ### The Fourier expansion of a periodic Gevrey function -/

section Fourier

variable {J : Type*} [Fintype J]

/-- The derivative envelope of `Gev`. -/
def gB (g : ℕ) (A : ℝ) (p : ℕ) : ℝ := (A * ((p : ℝ) + 1)) ^ (g * (p + 1))

theorem gB_nonneg {g : ℕ} {A : ℝ} (hA : 0 ≤ A) (p : ℕ) : 0 ≤ gB g A p := by
  unfold gB
  positivity

/-- The mass constant of the Fourier theorem in dimension `D+1`, tail power `q`. -/
def shellK (g : ℕ) (A : ℝ) (D q : ℕ) : ℝ :=
  (5 : ℝ) ^ (D + 1) * (gB g A 0 + gB g A (D + 1 + q) * 2 ^ (D + 1 + q))

theorem ep_eq_old (t : ℝ) : quadraticChartPhase t = ep t := by
  unfold quadraticChartPhase ep
  rw [mul_comm Complex.I]

/-- Embed `J` in `Fin (|J|+1)`; the last coordinate is a dummy, so that `J` may be empty. -/
def emb (j : J) : Fin (Fintype.card J + 1) := (Fintype.equivFin J j).castSucc

theorem slice_line {D : ℕ} (j : Fin (D + 1)) (z : UnitAddTorus (Fin D)) (x : ℝ) :
    phaseSlice j z x = x • (Pi.single j 1 : Fin (D + 1) → ℝ) + phaseSlice j z 0 := by
  funext i
  show phaseSlice j z x i = x * (Pi.single j 1 : Fin (D + 1) → ℝ) i + phaseSlice j z 0 i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · rw [Pi.single_eq_same]
    simp [phaseSlice]
  · rw [Pi.single_eq_of_ne (Fin.succAbove_ne j k)]
    simp [phaseSlice]

/-- **Fourier expansion.**  A `ℤ^J`-periodic function with Gevrey bounds is the sum of its
Fourier series, and the coefficients of the dyadic shell `n` have mass at most
`shellK / 2^(nq)`, for every `q`. -/
theorem fourier_expansion {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 ≤ A) {G : (J → ℝ) → ℂ}
    (hG : Gev g A G) (hper : ∀ x (m : J → ℤ), G (fun j => x j + (m j : ℝ)) = G x) :
    ∃ c : (Fin (Fintype.card J + 1) → ℤ) → ℂ,
      (∀ q n, ∑ v : PhaseShell (Fintype.card J + 1) n, ‖c v.1‖ ≤
        shellK g A (Fintype.card J) q / ((2 : ℝ) ^ n) ^ q) ∧
      Summable (fun ν => ‖c ν‖) ∧
      ∀ x, HasSum (fun ν => c ν * ∏ j, ep ((ν (emb j) : ℝ) * x j)) (G x) := by
  classical
  set D := Fintype.card J with hD
  -- the same function on `ℝ^(D+1)`
  set G' : (Fin (D + 1) → ℝ) → ℂ := fun X => G fun j => X (emb j) with hG'
  have hGev : Gev g A G' := pull_gev hg hA hG emb
  obtain ⟨f, hf⟩ := torus_descent G' (hGev.1 0).continuous
    fun X m => hper (fun j => X (emb j)) fun j => m (emb j)
  -- the coordinate derivative chains
  set B : Fin (D + 1) → ℕ → UnitAddTorus (Fin D) → ℝ → ℂ :=
    fun j p z x => iteratedDeriv p (fun t => G' (phaseSlice j z t)) x with hB
  have hslice : ∀ (j : Fin (D + 1)) (z : UnitAddTorus (Fin D)),
      (fun t => G' (phaseSlice j z t)) =
        fun t : ℝ => G' (t • (Pi.single j 1 : Fin (D + 1) → ℝ) + phaseSlice j z 0) := by
    intro j z
    funext t
    rw [slice_line j z t]
  have hbase : ∀ j z (x : ℝ), B j 0 z x = f (j.insertNth (x : UnitAddCircle) z) := by
    intro j z x
    simp only [hB]
    rw [iteratedDeriv_zero, ← slice_lift j z x, hf]
  have hd : ∀ j p z x, HasDerivAt (B j p z) (B j (p + 1) z x) x := by
    intro j p z x
    have hs : ContDiff ℝ ((p + 1 : ℕ)) fun t => G' (phaseSlice j z t) := by
      rw [hslice]
      exact (hGev.1 (p + 1)).comp ((contDiff_id.smul contDiff_const).add contDiff_const)
    have h1 : Differentiable ℝ (iteratedDeriv p fun t => G' (phaseSlice j z t)) :=
      ContDiff.differentiable_iteratedDeriv p hs (by exact_mod_cast Nat.lt_succ_self p)
    have h2 := (h1 x).hasDerivAt
    simp only [hB]
    rw [iteratedDeriv_succ]
    exact h2
  have hsingle : ∀ j : Fin (D + 1), ‖(Pi.single j 1 : Fin (D + 1) → ℝ)‖ ≤ 1 := by
    intro j
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same, norm_one]
    · rw [Pi.single_eq_of_ne h, norm_zero]
      exact zero_le_one
  have hb : ∀ j p z x, ‖B j p z x‖ ≤ gB g A p := by
    intro j p z x
    simp only [hB]
    rw [hslice, affine_deriv G' _ _ hGev.1 p x]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h1 : ∏ _i : Fin p, ‖(Pi.single j 1 : Fin (D + 1) → ℝ)‖ ≤ 1 := by
      rw [prod_const]
      exact pow_le_one₀ (norm_nonneg _) (hsingle j)
    calc _ ≤ ‖iteratedFDeriv ℝ p G' _‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ _ := by
          rw [mul_one]
          exact hGev.2 p _
  have hfb : ∀ X, ‖f X‖ ≤ gB g A 0 := by
    intro X
    have e : X = fun i => ((realLift (X i) : ℝ) : UnitAddCircle) := by
      funext i
      exact (real_lift (X i)).symm
    rw [e, hf]
    have h := hGev.2 0 fun i => realLift (X i)
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  obtain ⟨hshell, hsum, _, _⟩ := fourier_from_global_chains D f B (gB g A)
    (gB_nonneg hA) hfb hbase hd hb
  refine ⟨fun ν => UnitAddTorus.mFourierCoeff f ν, hshell, hsum, fun x => ?_⟩
  -- evaluate at the point with dummy coordinate zero
  set X : Fin (D + 1) → ℝ :=
    Fin.snoc (α := fun _ => ℝ) (fun k : Fin D => x ((Fintype.equivFin J).symm k)) 0 with hX
  have hXe : ∀ j, X (emb j) = x j := by
    intro j
    simp only [hX, emb]
    rw [Fin.snoc_castSucc, Equiv.symm_apply_apply]
  have hXl : X (Fin.last D) = 0 := by
    simp only [hX]
    rw [Fin.snoc_last]
  have hval : f (fun i => (X i : UnitAddCircle)) = G x := by
    rw [hf]
    show G (fun j => X (emb j)) = G x
    congr 1
    funext j
    exact hXe j
  have hterm : ∀ ν : Fin (D + 1) → ℤ,
      UnitAddTorus.mFourier ν (fun i => (X i : UnitAddCircle)) =
        ∏ j, ep ((ν (emb j) : ℝ) * x j) := by
    intro ν
    rw [torus_real_lift, Fin.prod_univ_castSucc, hXl, mul_zero, ep_eq_old, ep_zero, mul_one,
      ← Equiv.prod_comp (Fintype.equivFin J)]
    refine prod_congr rfl fun j _ => ?_
    rw [ep_eq_old]
    show ep ((ν (emb j) : ℝ) * X (emb j)) = _
    rw [hXe]
  have hpt := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (Summable.of_norm_bounded hsum fun _ => le_rfl) fun i => (X i : UnitAddCircle)
  rw [hval] at hpt
  refine hpt.congr_fun ?_
  intro ν
  rw [← hterm ν]
  rfl

end Fourier

/-! ### The exact phase identity -/

section Algebra

variable {ι : Type*} [Fintype ι]

/-- `α_a`, for the slot `i` separated into slots `a, b`. -/
def alA (i a b : ℤ) : ℚ := ((i - b : ℤ) : ℚ) / ((b - a : ℤ) : ℚ)

/-- `α_b`. -/
def alB (i a b : ℤ) : ℚ := ((a - i : ℤ) : ℚ) / ((b - a : ℤ) : ℚ)

/-- `S = ∑ j² α_j = (i-a)(i-b)`. -/
def alS (i a b : ℤ) : ℚ := (((i - a) * (i - b) : ℤ) : ℚ)

/-- The two defining relations and the value of `S`. -/
theorem al_relations {i a b : ℤ} (hab : a ≠ b) :
    1 + alA i a b + alB i a b = 0 ∧ (i : ℚ) + a * alA i a b + b * alB i a b = 0 ∧
      (i : ℚ) ^ 2 + (a : ℚ) ^ 2 * alA i a b + (b : ℚ) ^ 2 * alB i a b = alS i a b := by
  have h : ((b : ℚ) - a) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  unfold alA alB alS
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> first | (field_simp; done) | (field_simp; ring)

/-- The same relations over the reals. -/
theorem al_real {i a b : ℤ} (hab : a ≠ b) :
    (1 : ℝ) + (alA i a b : ℝ) + (alB i a b : ℝ) = 0 ∧
      (i : ℝ) + a * (alA i a b : ℝ) + b * (alB i a b : ℝ) = 0 ∧
        (i : ℝ) ^ 2 + (a : ℝ) ^ 2 * (alA i a b : ℝ) + (b : ℝ) ^ 2 * (alB i a b : ℝ) =
          (alS i a b : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := al_relations (i := i) hab
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem qf_smul_mat (q : ℚ) (C : Matrix ι ι ℚ) (x y : ι → ℝ) : qf (q • C) x y = q * qf C x y := by
  unfold qf
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : (q • C) i j = q * C i j := rfl
  rw [e, Rat.cast_mul]
  ring

/-- The scalar form of the identity: `A₀, D₀, K, L` are the pairings of `θ` with
`d_a, d, k_i, k_b`. -/
theorem scalar_split {lam β x t A₀ D₀ K L i a b α₁ α₂ S : ℝ} (h1 : 1 + α₁ + α₂ = 0)
    (h2 : i + a * α₁ + b * α₂ = 0) (h3 : i ^ 2 + a ^ 2 * α₁ + b ^ 2 * α₂ = S) :
    lam * (x + i * t) ^ 2 + β * (x + i * t) + (x + i * t) * (A₀ + (i - a) * D₀ + K) =
      (-α₁ * lam * (x + a * t) ^ 2 + -α₁ * (β + K) * (x + a * t) +
          -α₁ * ((x + a * t) * A₀)) +
        (-α₂ * lam * (x + b * t) ^ 2 + (-α₂ * (β + K) + α₂ * L) * (x + b * t) +
          -α₂ * ((x + b * t) * (A₀ + (b - a) * D₀ + L))) +
        (S * lam * t ^ 2 + 0 * t + S * (t * D₀)) := by
  have e1 : α₁ = -1 - α₂ := by linarith
  have e2 : i = a + a * α₂ - b * α₂ := by
    rw [e1] at h2
    linarith
  rw [← h3, e1, e2]
  ring

/-- `q_φ(k) = θ·(C k)` for an integer vector `k`. -/
def qk (φ : Atom ι) (k : ι → ℤ) : ℝ := qf φ.C φ.θ (lat k)

/-- The smooth amplitude of the separated factors: a fixed bump times a Fourier mode. -/
def wave (p : ι → ℤ) (w : ι → ℝ) : ℂ := bump w * ep (∑ j, (p j : ℝ) * (w j / 8))

/-- The factor `ψ_a`. -/
def atomA (φ : Atom ι) (i a b : ℤ) (ki : ι → ℤ) (p : ι → ℤ) : Atom ι where
  lam := -(alA i a b : ℝ) * φ.lam
  β := -(alA i a b : ℝ) * (φ.β + qk φ ki)
  θ := φ.θ
  C := (-alA i a b) • φ.C
  χ := wave p
  c := 1

/-- The factor `ψ_b`. -/
def atomB (φ : Atom ι) (i a b : ℤ) (ki kb : ι → ℤ) (p : ι → ℤ) : Atom ι where
  lam := -(alB i a b : ℝ) * φ.lam
  β := -(alB i a b : ℝ) * (φ.β + qk φ ki) + (alB i a b : ℝ) * qk φ kb
  θ := φ.θ
  C := (-alB i a b) • φ.C
  χ := wave p
  c := 1

/-- The factor `Q(t)`. -/
def atomT (φ : Atom ι) (i a b : ℤ) (p : ι → ℤ) : Atom ι where
  lam := (alS i a b : ℝ) * φ.lam
  β := 0
  θ := φ.θ
  C := alS i a b • φ.C
  χ := wave p
  c := 1

/-- The phase of one summand of an atom, at the lift `w`. -/
def ph (ψ : Atom ι) (y : ℝ) (w : ι → ℝ) : ℝ := ψ.lam * y ^ 2 + ψ.β * y + qf ψ.C (ψ.hv y) w

/-- **The exact phase identity of p. 20**, for real lifts with `d_b = d_a + (b-a) d + k_b`. -/
theorem phase_split (φ : Atom ι) {i a b : ℤ} (hab : a ≠ b) (ki kb p p' p'' : ι → ℤ) (x t : ℝ)
    (da db d : ι → ℝ) (hdb : db = da + ((b : ℝ) - a) • d + lat kb) :
    ph φ (x + i * t) (da + ((i : ℝ) - a) • d + lat ki) =
      ph (atomA φ i a b ki p) (x + a * t) da + ph (atomB φ i a b ki kb p') (x + b * t) db +
        ph (atomT φ i a b p'') t d := by
  obtain ⟨h1, h2, h3⟩ := al_real (i := i) hab
  have hl : ∀ (y : ℝ) (w : ι → ℝ), qf φ.C (φ.hv y) w = y * qf φ.C φ.θ w :=
    fun y w => qf_smul_left φ.C y φ.θ w
  have hs : ∀ (s : ℝ) (w : ι → ℝ), qf φ.C φ.θ (s • w) = s * qf φ.C φ.θ w := by
    intro s w
    have e : s • w = fun j => w j * s := by
      funext j
      show s * w j = w j * s
      ring
    rw [e, qf_smul_right]
  have ei : ph φ (x + i * t) (da + ((i : ℝ) - a) • d + lat ki) =
      φ.lam * (x + i * t) ^ 2 + φ.β * (x + i * t) +
        (x + i * t) * (qf φ.C φ.θ da + ((i : ℝ) - a) * qf φ.C φ.θ d + qk φ ki) := by
    unfold ph qk
    rw [hl, qf_add_right, qf_add_right, hs]
  have ea : ph (atomA φ i a b ki p) (x + a * t) da =
      -(alA i a b : ℝ) * φ.lam * (x + a * t) ^ 2 +
        -(alA i a b : ℝ) * (φ.β + qk φ ki) * (x + a * t) +
          -(alA i a b : ℝ) * ((x + a * t) * qf φ.C φ.θ da) := by
    show -(alA i a b : ℝ) * φ.lam * (x + a * t) ^ 2 +
        -(alA i a b : ℝ) * (φ.β + qk φ ki) * (x + a * t) +
          qf ((-alA i a b) • φ.C) (φ.hv (x + a * t)) da = _
    rw [qf_smul_mat, hl, Rat.cast_neg]
  have eb : ph (atomB φ i a b ki kb p') (x + b * t) db =
      -(alB i a b : ℝ) * φ.lam * (x + b * t) ^ 2 +
        (-(alB i a b : ℝ) * (φ.β + qk φ ki) + (alB i a b : ℝ) * qk φ kb) * (x + b * t) +
          -(alB i a b : ℝ) * ((x + b * t) *
            (qf φ.C φ.θ da + ((b : ℝ) - a) * qf φ.C φ.θ d + qk φ kb)) := by
    show -(alB i a b : ℝ) * φ.lam * (x + b * t) ^ 2 +
        (-(alB i a b : ℝ) * (φ.β + qk φ ki) + (alB i a b : ℝ) * qk φ kb) * (x + b * t) +
          qf ((-alB i a b) • φ.C) (φ.hv (x + b * t)) db = _
    rw [qf_smul_mat, hl, Rat.cast_neg, hdb, qf_add_right, qf_add_right, hs]
    rfl
  have et : ph (atomT φ i a b p'') t d =
      (alS i a b : ℝ) * φ.lam * t ^ 2 + 0 * t + (alS i a b : ℝ) * (t * qf φ.C φ.θ d) := by
    show (alS i a b : ℝ) * φ.lam * t ^ 2 + 0 * t + qf (alS i a b • φ.C) (φ.hv t) d = _
    rw [qf_smul_mat, hl]
  rw [ei, ea, eb, et]
  exact scalar_split h1 h2 h3

/-- An atom with unit constant and support radius two, as a finite sum. -/
theorem eval_sum (ψ : Atom ι) (hc : ψ.c = 1) (hs : Supp ψ.χ 2) (y : ℝ) :
    ψ.eval y = ∑ n ∈ box (ψ.hv y) 2, ψ.χ (ψ.hv y - lat n) * ep (ph ψ y (ψ.hv y - lat n)) := by
  unfold Atom.eval
  rw [hc, one_mul, tsum_term hs, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold termU ph
  rw [ep_add (ψ.lam * y ^ 2 + ψ.β * y)]
  ring

theorem wave_supp (p : ι → ℤ) : Supp (wave p) 2 := fun _ hw j =>
  bump_support (left_ne_zero_of_mul hw) j

theorem lat_sub (n m : ι → ℤ) : lat (n - m) = lat n - lat m := by
  funext i
  show ((n i - m i : ℤ) : ℝ) = (n i : ℝ) - (m i : ℝ)
  push_cast
  rfl

theorem ep_sum {J : Type*} (s : Finset J) (f : J → ℝ) : ∏ j ∈ s, ep (f j) = ep (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, ep_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ep_add, ih]

end Algebra

/-! ### The coupled amplitude -/

section Amplitude

variable {ι : Type*} [Fintype ι]

/-- The first, second and third block of a point of `(ℝ^ι)³`. -/
abbrev T3 (ι : Type*) := ι ⊕ ι ⊕ ι

def inA (j : ι) : T3 ι := Sum.inl j
def inB (j : ι) : T3 ι := Sum.inr (Sum.inl j)
def inT (j : ι) : T3 ι := Sum.inr (Sum.inr j)

/-- The coupled amplitude in the three lifts `(d_a, d_b, d)`. -/
def amp (φ : Atom ι) (i a b : ℤ) (ki kb : ι → ℤ) (z : T3 ι → ℝ) : ℂ :=
  rho (resL inA z) * rho (resL inB z) * rho (resL inT z) *
    rho ((resL inB - resL inA - ((b : ℝ) - a) • resL inT : (T3 ι → ℝ) →L[ℝ] (ι → ℝ)) z + -lat kb) *
      φ.χ ((resL inA + ((i : ℝ) - a) • resL inT : (T3 ι → ℝ) →L[ℝ] (ι → ℝ)) z + lat ki)

theorem amp_support {φ : Atom ι} {i a b : ℤ} {ki kb : ι → ℤ} {z : T3 ι → ℝ}
    (h : amp φ i a b ki kb z ≠ 0) (j : T3 ι) : |z j| < 1 := by
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  rcases j with j | j | j
  · exact rho_support (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) j
  · exact rho_support (right_ne_zero_of_mul (left_ne_zero_of_mul h1)) j
  · exact rho_support (right_ne_zero_of_mul h1) j

/-- The Gevrey constant of the rescaled coupled amplitude. -/
def ampC (d H : ℕ) : ℝ :=
  4 * (4 * (4 * (4 * cutC d * cutC d) * cutC d) * (cutC d * 5)) * ((H : ℝ) * 4) * 8

theorem one_le_ampC (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 1 ≤ ampC d H := by
  have h1 := one_le_cutC d
  have h2 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have a1 : (1 : ℝ) ≤ 4 * cutC d * cutC d := by nlinarith
  have a2 : (1 : ℝ) ≤ 4 * (4 * cutC d * cutC d) * cutC d := by nlinarith
  have a3 : (1 : ℝ) ≤ 4 * (4 * (4 * cutC d * cutC d) * cutC d) * (cutC d * 5) := by nlinarith
  have a4 : (1 : ℝ) ≤ 4 * (4 * (4 * (4 * cutC d * cutC d) * cutC d) * (cutC d * 5)) *
      ((H : ℝ) * 4) := by nlinarith
  unfold ampC
  linarith

/-- The amplitude, with lifts measured in units of the period `8`. -/
def amp8 (φ : Atom ι) (i a b : ℤ) (ki kb : ι → ℤ) (z : T3 ι → ℝ) : ℂ :=
  amp φ i a b ki kb ((8 : ℝ) • z)

theorem amp8_support {φ : Atom ι} {i a b : ℤ} {ki kb : ι → ℤ} (z : T3 ι → ℝ)
    (h : amp8 φ i a b ki kb z ≠ 0) (j : T3 ι) : |z j| < 1 / 4 := by
  have h1 : |8 * z j| < 1 := amp_support h j
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
  linarith

theorem amp8_gev {g H : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {i a b : ℤ}
    (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) (ki kb : ι → ℤ) :
    Gev g (ampC (Fintype.card ι) H) (amp8 φ i a b ki kb) := by
  have hg1 : 1 ≤ g := by omega
  set c := cutC (Fintype.card ι) with hc
  have hc1 : 1 ≤ c := one_le_cutC _
  have hc0 : 0 ≤ c := by linarith
  have hH1 : (1 : ℝ) ≤ H := by
    have := hφ.base
    exact_mod_cast (by omega : 1 ≤ H)
  have hba' : |(b : ℝ) - a| ≤ 3 := by exact_mod_cast hba
  have hia' : |(i : ℝ) - a| ≤ 3 := by exact_mod_cast hia
  have gA : Gev g c fun z : T3 ι → ℝ => rho (resL inA z) :=
    pull_gev hg1 hc0 (rho_gev hg) (inA : ι → T3 ι)
  have gB' : Gev g c fun z : T3 ι → ℝ => rho (resL inB z) :=
    pull_gev hg1 hc0 (rho_gev hg) (inB : ι → T3 ι)
  have gT : Gev g c fun z : T3 ι → ℝ => rho (resL inT z) :=
    pull_gev hg1 hc0 (rho_gev hg) (inT : ι → T3 ι)
  have nA := resL_norm (inA : ι → T3 ι)
  have nB := resL_norm (inB : ι → T3 ι)
  have nT := resL_norm (inT : ι → T3 ι)
  have nsm : ∀ s : ℝ, |s| ≤ 3 → ‖s • resL (inT : ι → T3 ι)‖ ≤ 3 := by
    intro s hs
    rw [norm_smul, Real.norm_eq_abs]
    calc |s| * ‖resL (inT : ι → T3 ι)‖ ≤ 3 * 1 :=
          mul_le_mul hs nT (norm_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  have nE : ‖resL (inB : ι → T3 ι) - resL inA - ((b : ℝ) - a) • resL inT‖ ≤ 5 := by
    have e1 := norm_sub_le (resL (inB : ι → T3 ι) - resL inA) (((b : ℝ) - a) • resL inT)
    have e2 := norm_sub_le (resL (inB : ι → T3 ι)) (resL inA)
    have e3 := nsm _ hba'
    linarith
  have nX : ‖resL (inA : ι → T3 ι) + ((i : ℝ) - a) • resL inT‖ ≤ 4 := by
    have e1 := norm_add_le (resL (inA : ι → T3 ι)) (((i : ℝ) - a) • resL inT)
    have e3 := nsm _ hia'
    linarith
  have gE := (rho_gev (ι := ι) hg).comp_affine hg1 hc0 (by norm_num : (1 : ℝ) ≤ 5) _ nE (-lat kb)
  have gX := hφ.gev.comp_affine hg1 (by linarith) (by norm_num : (1 : ℝ) ≤ 4) _ nX (lat ki)
  have a1 : (1 : ℝ) ≤ 4 * c * c := by nlinarith
  have a2 : (1 : ℝ) ≤ 4 * (4 * c * c) * c := by nlinarith
  have a3 : (1 : ℝ) ≤ 4 * (4 * (4 * c * c) * c) * (c * 5) := by nlinarith
  have hamp : Gev g (4 * (4 * (4 * (4 * c * c) * c) * (c * 5)) * ((H : ℝ) * 4))
      (amp φ i a b ki kb) :=
    (((gA.mul hg1 hc1 hc1 gB').mul hg1 a1 hc1 gT).mul hg1 a2 (by linarith) gE).mul hg1 a3
      (by linarith) gX
  have n8 : ‖(8 : ℝ) • ContinuousLinearMap.id ℝ (T3 ι → ℝ)‖ ≤ 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    calc 8 * ‖ContinuousLinearMap.id ℝ (T3 ι → ℝ)‖ ≤ 8 * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)
      _ = 8 := by norm_num
  have a4 : 0 ≤ 4 * (4 * (4 * (4 * c * c) * c) * (c * 5)) * ((H : ℝ) * 4) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have h8 := hamp.comp_affine hg1 a4 (by norm_num : (1 : ℝ) ≤ 8) _ n8 0
  have e : (fun z : T3 ι → ℝ =>
      amp φ i a b ki kb (((8 : ℝ) • ContinuousLinearMap.id ℝ (T3 ι → ℝ)) z + 0)) =
        amp8 φ i a b ki kb := by
    funext z
    rw [add_zero]
    rfl
  rw [e] at h8
  exact h8

/-- **The separated Fourier expansion of the coupled amplitude**, valid at every point. -/
theorem amp_expansion {g H : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {i a b : ℤ}
    (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) (ki kb : ι → ℤ) :
    ∃ c : (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ,
      (∀ q n, ∑ v : PhaseShell (Fintype.card (T3 ι) + 1) n, ‖c v.1‖ ≤
        shellK g (ampC (Fintype.card ι) H) (Fintype.card (T3 ι)) q / ((2 : ℝ) ^ n) ^ q) ∧
      Summable (fun ν => ‖c ν‖) ∧
      ∀ z : T3 ι → ℝ, HasSum (fun ν => c ν *
        (wave (fun j => ν (emb (inA j))) (resL inA z) *
          (wave (fun j => ν (emb (inB j))) (resL inB z) *
            wave (fun j => ν (emb (inT j))) (resL inT z)))) (amp φ i a b ki kb z) := by
  have hH := hφ.base
  have hC : 0 ≤ ampC (Fintype.card ι) H :=
    zero_le_one.trans (one_le_ampC _ (by omega))
  obtain ⟨c, h1, h2, h3⟩ := fourier_expansion (by omega : 1 ≤ g) hC
    (periodize_gev (amp8_gev hg hφ hba hia ki kb) amp8_support)
    (periodize_periodic (amp8 φ i a b ki kb))
  refine ⟨c, h1, h2, fun z => ?_⟩
  set B : ℂ := bump (resL inA z) * (bump (resL inB z) * bump (resL inT z)) with hB
  have h4 := (h3 fun j => z j / 8).mul_right B
  have hval : periodize (amp8 φ i a b ki kb) (fun j => z j / 8) * B = amp φ i a b ki kb z := by
    have hback : amp8 φ i a b ki kb (fun j => z j / 8) = amp φ i a b ki kb z := by
      show amp φ i a b ki kb ((8 : ℝ) • fun j => z j / 8) = _
      congr 1
      funext j
      show 8 * (z j / 8) = z j
      ring
    by_cases hB0 : B = 0
    · have h0 : amp φ i a b ki kb z = 0 := by
        by_contra hne
        have hz := amp_support hne
        have b1 : bump (resL inA z) = 1 := bump_one fun j => (hz (inA j)).le
        have b2 : bump (resL inB z) = 1 := bump_one fun j => (hz (inB j)).le
        have b3 : bump (resL inT z) = 1 := bump_one fun j => (hz (inT j)).le
        rw [hB, b1, b2, b3, mul_one, mul_one] at hB0
        exact one_ne_zero hB0
      rw [hB0, mul_zero, h0]
    · have c1 := left_ne_zero_of_mul hB0
      have c2 := left_ne_zero_of_mul (right_ne_zero_of_mul hB0)
      have c3 := right_ne_zero_of_mul (right_ne_zero_of_mul hB0)
      have hz : ∀ j, |z j| ≤ 2 := by
        intro j
        rcases j with j | j | j
        · exact bump_support c1 j
        · exact bump_support c2 j
        · exact bump_support c3 j
      have hz8 : ∀ j, |z j / 8| < 1 / 2 := fun j => by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith [hz j]
      rw [periodize_eq _ hz8, hback]
      by_cases h0 : amp φ i a b ki kb z = 0
      · rw [h0, zero_mul]
      · have hz1 := amp_support h0
        have b1 : bump (resL inA z) = 1 := bump_one fun j => (hz1 (inA j)).le
        have b2 : bump (resL inB z) = 1 := bump_one fun j => (hz1 (inB j)).le
        have b3 : bump (resL inT z) = 1 := bump_one fun j => (hz1 (inT j)).le
        rw [hB, b1, b2, b3, mul_one, mul_one, mul_one]
  rw [hval] at h4
  refine h4.congr_fun fun ν => ?_
  have hp : ∏ j : T3 ι, ep ((ν (emb j) : ℝ) * (z j / 8)) =
      ep (∑ j, (ν (emb (inA j)) : ℝ) * (z (inA j) / 8)) *
        (ep (∑ j, (ν (emb (inB j)) : ℝ) * (z (inB j) / 8)) *
          ep (∑ j, (ν (emb (inT j)) : ℝ) * (z (inT j) / 8))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ep_sum, ep_sum, ep_sum]
    rfl
  show _ = c ν * (∏ j : T3 ι, ep ((ν (emb j) : ℝ) * (z j / 8))) * B
  rw [hp, hB]
  show c ν * ((bump (resL inA z) * ep (∑ j, (ν (emb (inA j)) : ℝ) * (z (inA j) / 8))) *
    ((bump (resL inB z) * ep (∑ j, (ν (emb (inB j)) : ℝ) * (z (inB j) / 8))) *
      (bump (resL inT z) * ep (∑ j, (ν (emb (inT j)) : ℝ) * (z (inT j) / 8))))) = _
  ring

end Amplitude

/-! ### Inserting the partitions of unity -/

section Lattice

variable {ι : Type*} [Fintype ι]

/-- The lifts at `(y_a, y_b, t)` for the lattice points `M = (m_a, m_b, m)`. -/
def lifts (φ : Atom ι) (a b : ℤ) (x t : ℝ) (M : (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) : T3 ι → ℝ :=
  Sum.elim (φ.hv (x + a * t) - lat M.1)
    (Sum.elim (φ.hv (x + b * t) - lat M.2.1) (φ.hv t - lat M.2.2))

/-- The active lattice points. -/
def actM (φ : Atom ι) (a b : ℤ) (x t : ℝ) : Finset ((ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :=
  box (φ.hv (x + a * t)) 2 ×ˢ (box (φ.hv (x + b * t)) 2 ×ˢ box (φ.hv t) 2)

/-- The bounded integral choices `(k_i, k_b)`. -/
def cube (ι : Type*) [Fintype ι] (H : ℕ) : Finset (ι → ℤ) :=
  letI := Classical.decEq ι
  Fintype.piFinset fun _ => Icc (-((H : ℤ) + 5)) ((H : ℤ) + 5)

theorem mem_cube {H : ℕ} {k : ι → ℤ} : k ∈ cube ι H ↔ ∀ j, |k j| ≤ (H : ℤ) + 5 := by
  classical
  unfold cube
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun j => by rw [mem_Icc, abs_le]

theorem cube_card (H : ℕ) : (cube ι H).card = (2 * H + 11) ^ Fintype.card ι := by
  classical
  unfold cube
  rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]
  congr 1
  omega

/-- The phase of the three separated factors. -/
def ph3 (φ : Atom ι) (i a b : ℤ) (k : (ι → ℤ) × (ι → ℤ)) (x t : ℝ) (w : T3 ι → ℝ) : ℂ :=
  ep (ph (atomA φ i a b k.1 0) (x + a * t) (resL inA w)) *
    (ep (ph (atomB φ i a b k.1 k.2 0) (x + b * t) (resL inB w)) *
      ep (ph (atomT φ i a b 0) t (resL inT w)))

/-- **For fixed `(m_a, m_b, m)`, the sum over `(k_i, k_b)` restores the sum over `m_i`.** -/
theorem inner_sum {H : ℕ} {φ : Atom ι} (hs : Supp φ.χ H) {i a b : ℤ} (hab : a ≠ b)
    (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) (x t : ℝ) (M : (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :
    ∑ k ∈ cube ι H ×ˢ cube ι H,
        amp φ i a b k.1 k.2 (lifts φ a b x t M) * ph3 φ i a b k x t (lifts φ a b x t M) =
      rho (φ.hv (x + a * t) - lat M.1) * rho (φ.hv (x + b * t) - lat M.2.1) *
        rho (φ.hv t - lat M.2.2) *
          (ep (φ.lam * (x + i * t) ^ 2 + φ.β * (x + i * t)) *
            ∑' n, termU φ.χ φ.C (φ.hv (x + i * t)) n) := by
  classical
  obtain ⟨ma, mb, m⟩ := M
  dsimp only
  have hba' : |(b : ℝ) - a| ≤ 3 := by exact_mod_cast hba
  have hia' : |(i : ℝ) - a| ≤ 3 := by exact_mod_cast hia
  set da := φ.hv (x + a * t) - lat ma with hda
  set db := φ.hv (x + b * t) - lat mb with hdb
  set d := φ.hv t - lat m with hd
  have hamp : ∀ k : (ι → ℤ) × (ι → ℤ), amp φ i a b k.1 k.2 (lifts φ a b x t (ma, mb, m)) =
      rho da * rho db * rho d * rho (db - da - ((b : ℝ) - a) • d + -lat k.2) *
        φ.χ (da + ((i : ℝ) - a) • d + lat k.1) := fun k => rfl
  have hph : ∀ k : (ι → ℤ) × (ι → ℤ), ph3 φ i a b k x t (lifts φ a b x t (ma, mb, m)) =
      ep (ph (atomA φ i a b k.1 0) (x + a * t) da) *
        (ep (ph (atomB φ i a b k.1 k.2 0) (x + b * t) db) *
          ep (ph (atomT φ i a b 0) t d)) := fun k => rfl
  simp only [hamp, hph]
  by_cases hr : rho da * rho db * rho d = 0
  · rw [hr, zero_mul]
    refine sum_eq_zero fun k _ => ?_
    rw [zero_mul, zero_mul, zero_mul]
  have ha1 := rho_support (left_ne_zero_of_mul (left_ne_zero_of_mul hr))
  have hb1 := rho_support (right_ne_zero_of_mul (left_ne_zero_of_mul hr))
  have ht1 := rho_support (right_ne_zero_of_mul hr)
  have hmul3 : ∀ {s : ℝ} (j : ι), |s| ≤ 3 → |s * d j| ≤ 3 := by
    intro s j hs3
    rw [abs_mul]
    calc |s| * |d j| ≤ 3 * 1 := mul_le_mul hs3 (ht1 j).le (abs_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  -- the forced value of `k_b`
  set k0 : ι → ℤ := fun j => ma j + (b - a) * m j - mb j with hk0
  have hk0lat : db - da - ((b : ℝ) - a) • d = lat k0 := by
    funext j
    show (φ.θ j * (x + b * t) - (mb j : ℝ)) - (φ.θ j * (x + a * t) - (ma j : ℝ)) -
      ((b : ℝ) - a) * (φ.θ j * t - (m j : ℝ)) = ((ma j + (b - a) * m j - mb j : ℤ) : ℝ)
    push_cast
    ring
  have hk0mem : k0 ∈ cube ι H := by
    refine mem_cube.2 fun j => ?_
    have e : (k0 j : ℝ) = db j - da j - ((b : ℝ) - a) * d j := (congrFun hk0lat j).symm
    have h1 := abs_lt.1 (ha1 j)
    have h2 := abs_lt.1 (hb1 j)
    have h3 := abs_le.1 (hmul3 j hba')
    have h4 : |(k0 j : ℝ)| ≤ (H : ℝ) + 5 := by
      rw [e]
      have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
      exact abs_le.2 ⟨by linarith [h1.2, h2.1, h3.2], by linarith [h1.1, h2.2, h3.1]⟩
    exact_mod_cast h4
  have hdb' : db = da + ((b : ℝ) - a) • d + lat k0 := by
    rw [← hk0lat]
    abel
  refine (sum_product _ _ _).trans ?_
  -- collapse the `k_b` sum
  have hcol : ∀ ki ∈ cube ι H, ∑ kb ∈ cube ι H,
      rho da * rho db * rho d * rho (db - da - ((b : ℝ) - a) • d + -lat kb) *
        φ.χ (da + ((i : ℝ) - a) • d + lat ki) *
        (ep (ph (atomA φ i a b ki 0) (x + a * t) da) *
          (ep (ph (atomB φ i a b ki kb 0) (x + b * t) db) *
            ep (ph (atomT φ i a b 0) t d))) =
      rho da * rho db * rho d * (φ.χ (da + ((i : ℝ) - a) • d + lat ki) *
        ep (ph φ (x + i * t) (da + ((i : ℝ) - a) • d + lat ki))) := by
    intro ki _
    rw [sum_eq_single k0]
    · have e1 : db - da - ((b : ℝ) - a) • d + -lat k0 = 0 := by
        rw [hk0lat]
        exact add_neg_cancel _
      rw [e1, rho_zero, phase_split φ hab ki k0 0 0 0 x t da db d hdb', ep_add, ep_add]
      ring
    · intro kb _ hne
      have e1 : db - da - ((b : ℝ) - a) • d + -lat kb = lat (k0 - kb) := by
        rw [hk0lat, lat_sub, sub_eq_add_neg]
      rw [e1, rho_lat (sub_ne_zero.2 (Ne.symm hne))]
      ring
    · intro h
      exact absurd hk0mem h
  refine (sum_congr rfl hcol).trans ?_
  rw [← mul_sum]
  congr 1
  -- reindex `m_i = m_a + (i-a) m - k_i`
  set c0 : ι → ℤ := fun j => ma j + (i - a) * m j with hc0
  have hlift : ∀ ki : ι → ℤ, φ.hv (x + i * t) - lat (c0 - ki) =
      da + ((i : ℝ) - a) • d + lat ki := by
    intro ki
    funext j
    show φ.θ j * (x + i * t) - ((ma j + (i - a) * m j - ki j : ℤ) : ℝ) =
      (φ.θ j * (x + a * t) - (ma j : ℝ)) + ((i : ℝ) - a) * (φ.θ j * t - (m j : ℝ)) + (ki j : ℝ)
    push_cast
    ring
  rw [← Equiv.tsum_eq (Equiv.subLeft c0) (termU φ.χ φ.C (φ.hv (x + i * t))),
    tsum_eq_sum (s := cube ι H), mul_sum]
  · refine sum_congr rfl fun ki _ => ?_
    show _ = ep _ * (φ.χ (φ.hv (x + i * t) - lat (c0 - ki)) *
      ep (qf φ.C (φ.hv (x + i * t)) (φ.hv (x + i * t) - lat (c0 - ki))))
    rw [hlift ki]
    unfold ph
    rw [ep_add (φ.lam * (x + i * t) ^ 2 + φ.β * (x + i * t))]
    ring
  · intro ki hki
    by_contra h
    apply hki
    have h1 : φ.χ (φ.hv (x + i * t) - lat (c0 - ki)) ≠ 0 := left_ne_zero_of_mul h
    rw [hlift ki] at h1
    refine mem_cube.2 fun j => ?_
    have h2 := abs_le.1 (hs _ h1 j)
    have e : (da + ((i : ℝ) - a) • d + lat ki) j = da j + ((i : ℝ) - a) * d j + (ki j : ℝ) := rfl
    rw [e] at h2
    have h3 := abs_lt.1 (ha1 j)
    have h4 := abs_le.1 (hmul3 j hia')
    have h5 : |(ki j : ℝ)| ≤ (H : ℝ) + 5 :=
      abs_le.2 ⟨by linarith [h2.1, h3.2, h4.2], by linarith [h2.2, h3.1, h4.1]⟩
    exact_mod_cast h5

/-- **The atom at slot `i`, after inserting the partitions of unity and the equality cutoff.** -/
theorem lattice_split {H : ℕ} {φ : Atom ι} (hs : Supp φ.χ H) {i a b : ℤ} (hab : a ≠ b)
    (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) (x t : ℝ) :
    φ.eval (x + i * t) = φ.c * ∑ k ∈ cube ι H ×ˢ cube ι H, ∑ M ∈ actM φ a b x t,
      amp φ i a b k.1 k.2 (lifts φ a b x t M) * ph3 φ i a b k x t (lifts φ a b x t M) := by
  rw [sum_comm, sum_congr rfl fun M _ => inner_sum hs hab hba hia x t M]
  set V := ep (φ.lam * (x + i * t) ^ 2 + φ.β * (x + i * t)) *
    ∑' n, termU φ.χ φ.C (φ.hv (x + i * t)) n with hV
  have h1 := rho_sum (φ.hv (x + a * t)) (by norm_num : (1 : ℝ) ≤ 2)
  have h2 := rho_sum (φ.hv (x + b * t)) (by norm_num : (1 : ℝ) ≤ 2)
  have h3 := rho_sum (φ.hv t) (by norm_num : (1 : ℝ) ≤ 2)
  have e : ∑ M ∈ actM φ a b x t, rho (φ.hv (x + a * t) - lat M.1) *
      rho (φ.hv (x + b * t) - lat M.2.1) * rho (φ.hv t - lat M.2.2) * V = V := by
    have e1 : ∀ ma ∈ box (φ.hv (x + a * t)) 2,
        ∑ M ∈ box (φ.hv (x + b * t)) 2 ×ˢ box (φ.hv t) 2,
          rho (φ.hv (x + a * t) - lat ma) * rho (φ.hv (x + b * t) - lat M.1) *
            rho (φ.hv t - lat M.2) = rho (φ.hv (x + a * t) - lat ma) := by
      intro ma _
      have e2 : ∀ mb ∈ box (φ.hv (x + b * t)) 2, ∑ m ∈ box (φ.hv t) 2,
          rho (φ.hv (x + a * t) - lat ma) * rho (φ.hv (x + b * t) - lat mb) *
            rho (φ.hv t - lat m) =
          rho (φ.hv (x + a * t) - lat ma) * rho (φ.hv (x + b * t) - lat mb) := by
        intro mb _
        rw [← mul_sum, h3, mul_one]
      refine (sum_product _ _ _).trans ((sum_congr rfl e2).trans ?_)
      rw [← mul_sum, h2, mul_one]
    have e3 : ∑ M ∈ actM φ a b x t, rho (φ.hv (x + a * t) - lat M.1) *
        rho (φ.hv (x + b * t) - lat M.2.1) * rho (φ.hv t - lat M.2.2) = 1 :=
      (sum_product _ _ _).trans ((sum_congr rfl e1).trans h1)
    rw [← sum_mul, e3, one_mul]
  rw [e]
  unfold Atom.eval
  rw [mul_assoc]

end Lattice

/-! ### Lemma 4.5 for one atom -/

section Main

variable {ι : Type*} [Fintype ι]

/-- A triple sum of products. -/
theorem triple_sum {X Y Z : Type*} (A : Finset X) (B : Finset Y) (T : Finset Z) (f : X → ℂ)
    (h : Y → ℂ) (k : Z → ℂ) (C : ℂ) :
    ∑ M ∈ A ×ˢ (B ×ˢ T), C * (f M.1 * (h M.2.1 * k M.2.2)) =
      C * ((∑ x ∈ A, f x) * ((∑ y ∈ B, h y) * ∑ z ∈ T, k z)) := by
  have e1 : ∑ N ∈ B ×ˢ T, h N.1 * k N.2 = (∑ y ∈ B, h y) * ∑ z ∈ T, k z := by
    rw [sum_mul_sum]
    exact sum_product' B T fun y z => h y * k z
  have e2 : ∑ M ∈ A ×ˢ (B ×ˢ T), f M.1 * (h M.2.1 * k M.2.2) =
      (∑ x ∈ A, f x) * ∑ N ∈ B ×ˢ T, h N.1 * k N.2 := by
    rw [sum_mul_sum]
    exact sum_product' A (B ×ˢ T) fun x N => f x * (h N.1 * k N.2)
  rw [← mul_sum, e2, e1]

/-- The product of the three separated factors for the discrete choices `k` and the Fourier
index `ν`. -/
def sepTerm (φ : Atom ι) (i a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ) (x t : ℝ) : ℂ :=
  (atomA φ i a b k.1 fun j => ν (emb (inA j))).eval (x + a * t) *
    ((atomB φ i a b k.1 k.2 fun j => ν (emb (inB j))).eval (x + b * t) *
      (atomT φ i a b fun j => ν (emb (inT j))).eval t)

/-- **Lemma 4.5 for one atom.**  The atom at slot `i` is a finite sum over the integral choices
`k ∈ cube²` of absolutely convergent series of products `ψ_a(y_a) ψ_b(y_b) Q(t)`; the coefficient
mass of the dyadic shell `n` is at most `shellK / 2^(nq)`, for every `q`. -/
theorem lemma_4_5_one {g H : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {i a b : ℤ}
    (hab : a ≠ b) (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) :
    ∃ c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ,
      (∀ k q n, ∑ v : PhaseShell (Fintype.card (T3 ι) + 1) n, ‖c k v.1‖ ≤
        shellK g (ampC (Fintype.card ι) H) (Fintype.card (T3 ι)) q / ((2 : ℝ) ^ n) ^ q) ∧
      (∀ k, Summable fun ν => ‖c k ν‖) ∧
      ∀ x t : ℝ, HasSum (fun ν => φ.c * ∑ k ∈ cube ι H ×ˢ cube ι H,
        c k ν * sepTerm φ i a b k ν x t) (φ.eval (x + i * t)) := by
  choose c h1 h2 h3 using fun k : (ι → ℤ) × (ι → ℤ) => amp_expansion hg hφ hba hia k.1 k.2
  refine ⟨c, h1, h2, fun x t => ?_⟩
  rw [lattice_split hφ.supp hab hba hia x t]
  suffices hk : ∀ k, HasSum (fun ν => c k ν * sepTerm φ i a b k ν x t)
      (∑ M ∈ actM φ a b x t, amp φ i a b k.1 k.2 (lifts φ a b x t M) *
        ph3 φ i a b k x t (lifts φ a b x t M)) from (hasSum_sum fun k _ => hk k).mul_left φ.c
  intro k
  -- for each `k`, sum the expansion over the active lattice points
  have h4 : HasSum (fun ν => ∑ M ∈ actM φ a b x t, c k ν *
      (wave (fun j => ν (emb (inA j))) (resL inA (lifts φ a b x t M)) *
        (wave (fun j => ν (emb (inB j))) (resL inB (lifts φ a b x t M)) *
          wave (fun j => ν (emb (inT j))) (resL inT (lifts φ a b x t M)))) *
        ph3 φ i a b k x t (lifts φ a b x t M))
      (∑ M ∈ actM φ a b x t,
        amp φ i a b k.1 k.2 (lifts φ a b x t M) * ph3 φ i a b k x t (lifts φ a b x t M)) :=
    hasSum_sum fun M _ => (h3 k (lifts φ a b x t M)).mul_right _
  refine h4.congr_fun fun ν => ?_
  -- the lattice sums are independent
  set pA : ι → ℤ := fun j => ν (emb (inA j)) with hpA
  set pB : ι → ℤ := fun j => ν (emb (inB j)) with hpB
  set pT : ι → ℤ := fun j => ν (emb (inT j)) with hpT
  have eA : (atomA φ i a b k.1 pA).eval (x + a * t) = ∑ n ∈ box (φ.hv (x + a * t)) 2,
      wave pA (φ.hv (x + a * t) - lat n) *
        ep (ph (atomA φ i a b k.1 0) (x + a * t) (φ.hv (x + a * t) - lat n)) :=
    eval_sum _ rfl (wave_supp pA) _
  have eB : (atomB φ i a b k.1 k.2 pB).eval (x + b * t) = ∑ n ∈ box (φ.hv (x + b * t)) 2,
      wave pB (φ.hv (x + b * t) - lat n) *
        ep (ph (atomB φ i a b k.1 k.2 0) (x + b * t) (φ.hv (x + b * t) - lat n)) :=
    eval_sum _ rfl (wave_supp pB) _
  have eT : (atomT φ i a b pT).eval t = ∑ n ∈ box (φ.hv t) 2,
      wave pT (φ.hv t - lat n) * ep (ph (atomT φ i a b 0) t (φ.hv t - lat n)) :=
    eval_sum _ rfl (wave_supp pT) _
  show c k ν * ((atomA φ i a b k.1 pA).eval (x + a * t) *
    ((atomB φ i a b k.1 k.2 pB).eval (x + b * t) * (atomT φ i a b pT).eval t)) = _
  rw [eA, eB, eT, ← triple_sum]
  refine sum_congr rfl fun M _ => ?_
  show c k ν * ((wave pA (φ.hv (x + a * t) - lat M.1) *
        ep (ph (atomA φ i a b k.1 0) (x + a * t) (φ.hv (x + a * t) - lat M.1))) *
      ((wave pB (φ.hv (x + b * t) - lat M.2.1) *
          ep (ph (atomB φ i a b k.1 k.2 0) (x + b * t) (φ.hv (x + b * t) - lat M.2.1))) *
        (wave pT (φ.hv t - lat M.2.2) * ep (ph (atomT φ i a b 0) t (φ.hv t - lat M.2.2))))) =
    c k ν * (wave pA (φ.hv (x + a * t) - lat M.1) * (wave pB (φ.hv (x + b * t) - lat M.2.1) *
        wave pT (φ.hv t - lat M.2.2))) *
      (ep (ph (atomA φ i a b k.1 0) (x + a * t) (φ.hv (x + a * t) - lat M.1)) *
        (ep (ph (atomB φ i a b k.1 k.2 0) (x + b * t) (φ.hv (x + b * t) - lat M.2.1)) *
          ep (ph (atomT φ i a b 0) t (φ.hv t - lat M.2.2))))
  ring

end Main

end

end TrilinearHilbert.Manuscript.Chart

/-!
# Lemma 4.5 (progression separation) for a pair of atoms (pp. 20–21)

* `atomA_cx`, `atomB_cx`, `atomT_cx`: the three factors are atoms, of complexity at most
  `facC d H n` when the Fourier index lies in the dyadic shell `n`;
* `eval_le_five`: each factor has supremum norm at most `5^d`;
* `Quasi.*`: closure of quasipolynomial bounds under powers with exponent `O(1 + log H)`;
* `mass_quasi`, `facC_quasi`: the constants are quasipolynomial in `H`;
* `pair_shell`: combining two shell decompositions;
* **`lemma_4_5`**: the statement of the paper for the product of two atoms in distinct slots.
-/

namespace TrilinearHilbert.Manuscript

open Finset
open scoped Real BigOperators

noncomputable section

/-! ### Quasipolynomial bookkeeping -/

namespace Quasi

theorem nat_le_qp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : (n : ℝ) ≤ qp n x := by
  have h1 : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have h2 : (1 : ℝ) ≤ (1 + x) ^ n := one_le_pow₀ (by linarith)
  calc (n : ℝ) = n * 1 := (mul_one _).symm
    _ ≤ n * (1 + x) ^ n := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

theorem self_le_qp {x : ℝ} : x ≤ qp 1 x := by
  unfold qp
  rw [Nat.cast_one, one_mul, pow_one]
  linarith [Real.add_one_le_exp (1 + x)]

theorem le_qp_log {H : ℕ} (hH : 1 ≤ H) : (H : ℝ) ≤ qp 1 (Real.log H) := by
  have h0 : (0 : ℝ) < H := by exact_mod_cast hH
  unfold qp
  rw [Nat.cast_one, one_mul, pow_one]
  calc (H : ℝ) = Real.exp (Real.log H) := (Real.exp_log h0).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem add_le_qp {a b x : ℝ} {C C' : ℕ} (hx : 0 ≤ x) (ha : a ≤ qp C x) (hb : b ≤ qp C' x) :
    a + b ≤ qp (2 + C + C') x := by
  have h1 := one_le_qp C hx
  have h2 := one_le_qp C' hx
  have h3 : a + b ≤ (2 : ℕ) * qp C x * qp C' x := by
    push_cast
    nlinarith
  exact h3.trans (mul_le_qp hx (mul_le_qp hx (nat_le_qp 2 hx) (qp_pos C x).le le_rfl)
    (qp_pos C' x).le le_rfl)

/-- **Closed under powers with exponent at most `m (1+x)`.** -/
theorem pow_le_qp {f x : ℝ} {C m n : ℕ} (hx : 0 ≤ x) (hf0 : 0 ≤ f) (hf : f ≤ qp C x)
    (hn : (n : ℝ) ≤ m * (1 + x)) : f ^ n ≤ qp (m * C + C + 1) x := by
  calc f ^ n ≤ qp C x ^ n := pow_le_pow_left₀ hf0 hf n
    _ = Real.exp (n * (C * (1 + x) ^ C)) := by
        unfold qp
        rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h1 : 0 ≤ (C : ℝ) * (1 + x) ^ C := by positivity
        calc (n : ℝ) * (C * (1 + x) ^ C) ≤ m * (1 + x) * (C * (1 + x) ^ C) :=
              mul_le_mul_of_nonneg_right hn h1
          _ = ((m * C : ℕ) : ℝ) * (1 + x) ^ (C + 1) := by
              rw [Nat.cast_mul, pow_succ]
              ring
          _ ≤ _ := exponent_mono (by omega) (by omega) hx

end Quasi

namespace Chart

open Quasi

/-! ### The factors are atoms -/

section Factors

variable {ι : Type*} [Fintype ι]

theorem bh_ratio {m n : ℤ} {K : ℕ} (hn : n ≠ 0) (hm : |m| ≤ K) (hn' : |n| ≤ K) :
    Cramer.BH K ((m : ℚ) / (n : ℚ)) := by
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨-m, n.natAbs, by omega, ?_, by rwa [abs_neg], ?_⟩
    · have := Int.natCast_natAbs n
      omega
    · have e : ((n.natAbs : ℕ) : ℚ) = -(n : ℚ) := by
        have h1 : ((n.natAbs : ℕ) : ℤ) = -n := by omega
        rw [← Int.cast_neg, ← h1, Int.cast_natCast]
      rw [e, Int.cast_neg, neg_div_neg_eq]
  · refine ⟨m, n.natAbs, by omega, ?_, hm, ?_⟩
    · have := Int.natCast_natAbs n
      omega
    · have e : ((n.natAbs : ℕ) : ℚ) = (n : ℚ) := by
        have h1 : ((n.natAbs : ℕ) : ℤ) = n := by omega
        rw [← Int.cast_natCast, h1]
      rw [e]

theorem alA_height {i a b : ℤ} (hab : a ≠ b) (hba : |b - a| ≤ 3) (hib : |i - b| ≤ 3) :
    Cramer.BH 9 (-alA i a b) :=
  bh_neg ((bh_ratio (K := 3) (m := i - b) (sub_ne_zero.2 hab.symm) (by exact_mod_cast hib)
    (by exact_mod_cast hba)).mono (by norm_num))

theorem alB_height {i a b : ℤ} (hab : a ≠ b) (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) :
    Cramer.BH 9 (-alB i a b) :=
  bh_neg ((bh_ratio (K := 3) (m := a - i) (sub_ne_zero.2 hab.symm)
    (by rw [abs_sub_comm]; exact_mod_cast hia) (by exact_mod_cast hba)).mono (by norm_num))

theorem alS_height {i a b : ℤ} (hia : |i - a| ≤ 3) (hib : |i - b| ≤ 3) :
    Cramer.BH 9 (alS i a b) := by
  refine ⟨(i - a) * (i - b), 1, one_pos, by norm_num, ?_, ?_⟩
  · rw [abs_mul]
    calc |i - a| * |i - b| ≤ 3 * 3 := mul_le_mul hia hib (abs_nonneg _) (by norm_num)
      _ = ((9 : ℕ) : ℤ) := by norm_num
  · unfold alS
    rw [Nat.cast_one, div_one]

/-- The derivative bound for a separated amplitude; `K` dominates the frequency. -/
theorem wave_gev {g : ℕ} (hg : 5 ≤ g) (p : ι → ℤ) {K : ℝ} (hK : 1 ≤ K)
    (hp : ∑ j, |(p j : ℝ)| ≤ K) :
    Gev g (4 * cutC (Fintype.card ι) * (7 * K)) (wave p) := by
  set ℓ : (ι → ℝ) →L[ℝ] ℝ := ∑ j, ((p j : ℝ) / 8) • ContinuousLinearMap.proj j with hℓ
  have hap : ∀ w : ι → ℝ, ℓ w = ∑ j, (p j : ℝ) * (w j / 8) := by
    intro w
    rw [hℓ, ContinuousLinearMap.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    show (p j : ℝ) / 8 * w j = _
    ring
  have hn : ‖ℓ‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w => ?_
    rw [hap, Real.norm_eq_abs]
    calc |∑ j, (p j : ℝ) * (w j / 8)| ≤ ∑ j, |(p j : ℝ) * (w j / 8)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(p j : ℝ)| * ‖w‖ := sum_le_sum fun j _ => by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          have h1 : |w j| ≤ ‖w‖ := norm_le_pi_norm w j
          have h2 := norm_nonneg w
          linarith
      _ = (∑ j, |(p j : ℝ)|) * ‖w‖ := (sum_mul _ _ _).symm
      _ ≤ K * ‖w‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have h := (bump_gev (ι := ι) hg).mul (by omega) (one_le_cutC _) (by linarith)
    (ep_linear (by omega) ℓ hK hn 0)
  have e : (fun w : ι → ℝ => bump w * ep (ℓ w + 0)) = wave p := by
    funext w
    rw [add_zero, hap]
    rfl
  rwa [e] at h

/-- General form: an atom with the matrix `q C`, `q` of height nine, and a separated amplitude. -/
theorem factor_cx {g H H' : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {ψ : Atom ι} {q : ℚ}
    (hq : Cramer.BH 9 q) (hC : ψ.C = q • φ.C) (p : ι → ℤ) (hχ : ψ.χ = wave p) (hc : ψ.c = 1)
    {K : ℝ} (hK : 1 ≤ K) (hp : ∑ j, |(p j : ℝ)| ≤ K) (h9 : 9 * H ≤ H')
    (hK' : 4 * cutC (Fintype.card ι) * (7 * K) ≤ H') : Cx g H' ψ := by
  have hb := hφ.base
  have hc0 := one_le_cutC (Fintype.card ι)
  have hHH' : H ≤ H' := by omega
  have h2 : (2 : ℝ) ≤ H' := by exact_mod_cast (by omega : 2 ≤ H')
  refine ⟨by omega, (hφ.mono hHH').dim, fun i j => ?_, ?_, ?_, by rw [hc, norm_one]⟩
  · rw [hC]
    exact (bh_mul hq (hφ.height i j)).mono h9
  · rw [hχ]
    exact fun w hw j => (wave_supp p w hw j).trans h2
  · rw [hχ]
    exact (wave_gev hg p hK hp).mono (by positivity) hK'

/-- The complexity of a factor in the shell `n`. -/
def facC (d H n : ℕ) : ℕ := 9 * H + 28 * 144000000 ^ d * (1 + d * 2 ^ (n + 1))

theorem cutC_eq (d : ℕ) : cutC d = ((144000000 ^ d : ℕ) : ℝ) := by
  unfold cutC
  push_cast
  norm_num

/-- Restricting a shell index to one block. -/
theorem shell_freq {D n : ℕ} (v : PhaseShell D n) (e : ι → Fin D) :
    ∑ j, |((v.1 (e j) : ℤ) : ℝ)| ≤ 1 + (Fintype.card ι : ℝ) * 2 ^ (n + 1) := by
  have h : ∀ j, |((v.1 (e j) : ℤ) : ℝ)| ≤ 2 ^ (n + 1) := by
    intro j
    have h1 := (coordinate_bound v (e j)).le
    have h2 : |((v.1 (e j) : ℤ) : ℝ)| = (((v.1 (e j)).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h2]
    exact_mod_cast h1
  calc ∑ j, |((v.1 (e j) : ℤ) : ℝ)| ≤ ∑ _j : ι, (2 : ℝ) ^ (n + 1) := sum_le_sum fun j _ => h j
    _ = (Fintype.card ι : ℝ) * 2 ^ (n + 1) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := by linarith

theorem shell_factor {g H D n : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {ψ : Atom ι} {q : ℚ}
    (hq : Cramer.BH 9 q) (hC : ψ.C = q • φ.C) (v : PhaseShell D n) (e : ι → Fin D)
    (hχ : ψ.χ = wave fun j => v.1 (e j)) (hc : ψ.c = 1) :
    Cx g (facC (Fintype.card ι) H n) ψ := by
  have h0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * 2 ^ (n + 1) := by positivity
  refine factor_cx hg hφ hq hC _ hχ hc (by linarith) (shell_freq v e) (Nat.le_add_right _ _) ?_
  rw [cutC_eq]
  unfold facC
  push_cast
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  linarith

variable {g H n : ℕ} {φ : Atom ι} {i a b : ℤ}

theorem atomA_cx (hg : 5 ≤ g) (hφ : Cx g H φ) (hab : a ≠ b) (hba : |b - a| ≤ 3)
    (hib : |i - b| ≤ 3) (ki : ι → ℤ) (v : PhaseShell (Fintype.card (T3 ι) + 1) n) :
    Cx g (facC (Fintype.card ι) H n) (atomA φ i a b ki fun j => v.1 (emb (inA j))) :=
  shell_factor hg hφ (alA_height hab hba hib) rfl v (fun j => emb (inA j)) rfl rfl

theorem atomB_cx (hg : 5 ≤ g) (hφ : Cx g H φ) (hab : a ≠ b) (hba : |b - a| ≤ 3)
    (hia : |i - a| ≤ 3) (ki kb : ι → ℤ) (v : PhaseShell (Fintype.card (T3 ι) + 1) n) :
    Cx g (facC (Fintype.card ι) H n) (atomB φ i a b ki kb fun j => v.1 (emb (inB j))) :=
  shell_factor hg hφ (alB_height hab hba hia) rfl v (fun j => emb (inB j)) rfl rfl

theorem atomT_cx (hg : 5 ≤ g) (hφ : Cx g H φ) (hia : |i - a| ≤ 3) (hib : |i - b| ≤ 3)
    (v : PhaseShell (Fintype.card (T3 ι) + 1) n) :
    Cx g (facC (Fintype.card ι) H n) (atomT φ i a b fun j => v.1 (emb (inT j))) :=
  shell_factor hg hφ (alS_height hia hib) rfl v (fun j => emb (inT j)) rfl rfl

/-! ### Supremum norms -/

theorem st_norm (x : ℝ) : ‖st x‖ ≤ 1 := by
  unfold st Native.cutoffStep
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem bump_norm (w : ι → ℝ) : ‖bump w‖ ≤ 1 := by
  unfold bump
  rw [norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  unfold bump0
  rw [norm_mul]
  exact mul_le_one₀ (st_norm _) (norm_nonneg _) (st_norm _)

theorem wave_norm (p : ι → ℤ) (w : ι → ℝ) : ‖wave p w‖ ≤ 1 := by
  unfold wave
  rw [norm_mul, ep_norm, mul_one]
  exact bump_norm w

/-- A separated factor is bounded by `5^d`. -/
theorem eval_le_five {ψ : Atom ι} {p : ι → ℤ} (hχ : ψ.χ = wave p) (hc : ψ.c = 1) (y : ℝ) :
    ‖ψ.eval y‖ ≤ 5 ^ Fintype.card ι := by
  have hs : Supp ψ.χ ((2 : ℕ) : ℝ) := by
    rw [hχ, Nat.cast_ofNat]
    exact wave_supp p
  have h := eval_bound ψ hs zero_le_one (by rw [hχ]; exact wave_norm p) y
  rw [hc, norm_one, one_mul, mul_one] at h
  refine h.trans (le_of_eq ?_)
  norm_num

theorem sepTerm_norm (φ : Atom ι) (i a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ) (x t : ℝ) :
    ‖sepTerm φ i a b k ν x t‖ ≤ 125 ^ Fintype.card ι := by
  unfold sepTerm
  rw [norm_mul, norm_mul]
  have h5 : (0 : ℝ) ≤ 5 ^ Fintype.card ι := by positivity
  calc _ ≤ (5 : ℝ) ^ Fintype.card ι * (5 ^ Fintype.card ι * 5 ^ Fintype.card ι) :=
        mul_le_mul (eval_le_five rfl rfl _)
          (mul_le_mul (eval_le_five rfl rfl _) (eval_le_five rfl rfl _) (norm_nonneg _) h5)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h5
    _ = _ := by
        rw [← mul_pow, ← mul_pow]
        norm_num

end Factors

/-! ### The constants are quasipolynomial -/

/-- The mass constant for one atom, with tail power `q`: choices of `k`, the Fourier mass, and
the normalization of the three factors. -/
def massC (g q d H : ℕ) : ℝ :=
  (((2 * H + 11) ^ d : ℕ) : ℝ) ^ 2 * shellK g (ampC d H) (3 * d) q * 125 ^ d

theorem massC_nonneg (g q d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 0 ≤ massC g q d H := by
  have h := gB_nonneg (g := g) (zero_le_one.trans (one_le_ampC d hH))
  have h1 := h 0
  have h2 := h (3 * d + 1 + q)
  unfold massC shellK
  positivity

theorem gB_quasi (g m : ℕ) : ∀ C : ℕ, ∃ C' : ℕ, ∀ {x A : ℝ} {p : ℕ}, 0 ≤ x → 0 ≤ A → A ≤ qp C x →
    (p : ℝ) + 1 ≤ m * (1 + x) → gB g A p ≤ qp C' x := by
  intro C
  refine ⟨g * m * (C + (m + 1)) + (C + (m + 1)) + 1, fun {x A p} hx hA hAC hp => ?_⟩
  have h1 : (p : ℝ) + 1 ≤ qp (m + 1) x := by
    refine hp.trans ?_
    refine mul_le_qp hx (nat_le_qp m hx) (by linarith) ?_
    unfold qp
    rw [Nat.cast_one, one_mul, pow_one]
    linarith [Real.add_one_le_exp (1 + x)]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
  have h2 : A * ((p : ℝ) + 1) ≤ qp (C + (m + 1)) x := mul_le_qp hx hAC hp0 h1
  show (A * ((p : ℝ) + 1)) ^ (g * (p + 1)) ≤ _
  refine pow_le_qp (m := g * m) hx (mul_nonneg hA hp0) h2 ?_
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)

/-- **The mass constant is quasipolynomial in `H`** (for a fixed tail power). -/
theorem mass_quasi (g q : ℕ) : ∃ C : ℕ, ∀ {d H : ℕ}, 2 ≤ H → (d : ℝ) ≤ Real.log H →
    massC g q d H ≤ qp C (Real.log H) := by
  -- the cutoffs and the amplitude
  set c₁ := 1 * 144000000 + 144000000 + 1 with hc₁
  set c₂ := 4 + (4 + (4 + (4 + c₁ + c₁) + c₁) + (c₁ + 5)) + (1 + 4) + 8 with hc₂
  obtain ⟨c₃, h₃⟩ := gB_quasi g (q + 5) c₂
  set c₄ := (q + 5) * 5 + 5 + 1 with hc₄
  set c₅ := (q + 5) * 2 + 2 + 1 with hc₅
  set c₆ := c₄ + (2 + c₃ + (c₃ + c₅)) with hc₆
  set c₇ := 1 * (2 + (2 + 1) + 11) + (2 + (2 + 1) + 11) + 1 with hc₇
  set c₈ := 1 * 125 + 125 + 1 with hc₈
  refine ⟨(c₇ + c₇) + c₆ + c₈, fun {d H} hH hd => ?_⟩
  set x := Real.log H with hx
  have hH1 : 1 ≤ H := by omega
  have hx0 : 0 ≤ x := (Nat.cast_nonneg d).trans hd
  have hd1 : (d : ℝ) ≤ ((1 : ℕ) : ℝ) * (1 + x) := by
    rw [Nat.cast_one, one_mul]
    linarith
  have hHq : (H : ℝ) ≤ qp 1 x := le_qp_log hH1
  have hcut0 : 0 ≤ cutC d := zero_le_one.trans (one_le_cutC d)
  have hcut : cutC d ≤ qp c₁ x := by
    have h := pow_le_qp (f := ((144000000 : ℕ) : ℝ)) hx0 (Nat.cast_nonneg _)
      (nat_le_qp 144000000 hx0) hd1
    rw [cutC_eq, Nat.cast_pow]
    exact h
  have n4 : (4 : ℝ) ≤ qp 4 x := by exact_mod_cast nat_le_qp 4 hx0
  have n5 : (5 : ℝ) ≤ qp 5 x := by exact_mod_cast nat_le_qp 5 hx0
  have n8 : (8 : ℝ) ≤ qp 8 x := by exact_mod_cast nat_le_qp 8 hx0
  have n2 : (2 : ℝ) ≤ qp 2 x := by exact_mod_cast nat_le_qp 2 hx0
  have n11 : (11 : ℝ) ≤ qp 11 x := by exact_mod_cast nat_le_qp 11 hx0
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have p1 : 0 ≤ 4 * cutC d * cutC d := by positivity
  have hampq : ampC d H ≤ qp c₂ x := by
    unfold ampC
    have e1 : 4 * cutC d * cutC d ≤ qp (4 + c₁ + c₁) x :=
      mul_le_qp hx0 (mul_le_qp hx0 n4 hcut0 hcut) hcut0 hcut
    have e2 : 4 * (4 * cutC d * cutC d) * cutC d ≤ qp (4 + (4 + c₁ + c₁) + c₁) x :=
      mul_le_qp hx0 (mul_le_qp hx0 n4 p1 e1) hcut0 hcut
    have e3 := mul_le_qp hx0 (mul_le_qp hx0 n4 (by positivity) e2) (by positivity)
      (mul_le_qp hx0 hcut (by norm_num) n5)
    have e4 := mul_le_qp hx0 (mul_le_qp hx0 n4 (by positivity) e3) (by positivity)
      (mul_le_qp hx0 hHq (by norm_num) n4)
    exact mul_le_qp hx0 e4 (by norm_num) n8
  have hamp0 : 0 ≤ ampC d H := zero_le_one.trans (one_le_ampC d hH1)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqx : 0 ≤ (q : ℝ) * x := mul_nonneg hq0 hx0
  -- the Fourier mass
  have hB0 : gB g (ampC d H) 0 ≤ qp c₃ x := by
    refine h₃ hx0 hamp0 hampq ?_
    push_cast
    linarith only [hqx, hx0, hq0, hd]
  have hB1 : gB g (ampC d H) (3 * d + 1 + q) ≤ qp c₃ x := by
    refine h₃ hx0 hamp0 hampq ?_
    push_cast
    linarith only [hqx, hx0, hq0, hd]
  have hexp5 : (5 : ℝ) ^ (3 * d + 1) ≤ qp c₄ x := by
    refine pow_le_qp (C := 5) (m := q + 5) hx0 (by norm_num) n5 ?_
    push_cast
    linarith only [hqx, hx0, hq0, hd]
  have hexp2 : (2 : ℝ) ^ (3 * d + 1 + q) ≤ qp c₅ x := by
    refine pow_le_qp (C := 2) (m := q + 5) hx0 (by norm_num) n2 ?_
    push_cast
    linarith only [hqx, hx0, hq0, hd]
  have hb0 := gB_nonneg (g := g) hamp0
  have b0 := hb0 0
  have b1 := hb0 (3 * d + 1 + q)
  have hshell : shellK g (ampC d H) (3 * d) q ≤ qp c₆ x := by
    unfold shellK
    exact mul_le_qp hx0 hexp5 (by positivity)
      (add_le_qp hx0 hB0 (mul_le_qp hx0 hB1 (by positivity) hexp2))
  have hshell0 : 0 ≤ shellK g (ampC d H) (3 * d) q := by
    unfold shellK
    positivity
  -- the integral choices
  have hcard : (((2 * H + 11) ^ d : ℕ) : ℝ) ≤ qp c₇ x := by
    rw [Nat.cast_pow]
    refine pow_le_qp (C := 2 + (2 + 1) + 11) (m := 1) hx0 (Nat.cast_nonneg _) ?_ hd1
    push_cast
    exact add_le_qp hx0 (mul_le_qp hx0 n2 hH0 hHq) n11
  have h125 : (125 : ℝ) ^ d ≤ qp c₈ x := by
    refine pow_le_qp (C := 125) (m := 1) hx0 (by norm_num) ?_ hd1
    exact_mod_cast nat_le_qp 125 hx0
  unfold massC
  rw [pow_two]
  exact mul_le_qp hx0 (mul_le_qp hx0 (mul_le_qp hx0 hcard (Nat.cast_nonneg _) hcard) hshell0
    hshell) (by positivity) h125

/-- **The complexity of a factor in the shell `n` is at most `D 2^n`**, `D` quasipolynomial. -/
theorem facC_quasi : ∃ C : ℕ, ∀ {d H : ℕ}, 2 ≤ H → (d : ℝ) ≤ Real.log H →
    ∀ n, (facC d H n : ℝ) ≤ qp C (Real.log H) * 2 ^ n := by
  set c₁ := 1 * 144000000 + 144000000 + 1 with hc₁
  refine ⟨2 + (9 + 1) + (28 + c₁ + (2 + 1 + (2 + 1))), fun {d H} hH hd n => ?_⟩
  set x := Real.log H with hx
  have hx0 : 0 ≤ x := (Nat.cast_nonneg d).trans hd
  have hd1 : (d : ℝ) ≤ ((1 : ℕ) : ℝ) * (1 + x) := by
    rw [Nat.cast_one, one_mul]
    linarith
  have hHq : (H : ℝ) ≤ qp 1 x := le_qp_log (by omega)
  have hcut := pow_le_qp (f := ((144000000 : ℕ) : ℝ)) hx0 (Nat.cast_nonneg _)
    (nat_le_qp 144000000 hx0) hd1
  have n9 : (9 : ℝ) ≤ qp 9 x := by exact_mod_cast nat_le_qp 9 hx0
  have n28 : (28 : ℝ) ≤ qp 28 x := by exact_mod_cast nat_le_qp 28 hx0
  have n2 : (2 : ℝ) ≤ qp 2 x := by exact_mod_cast nat_le_qp 2 hx0
  have n1 : (1 : ℝ) ≤ qp 1 x := one_le_qp 1 hx0
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdq : (d : ℝ) ≤ qp 1 x := hd.trans self_le_qp
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hbase : 9 * (H : ℝ) + 28 * ((144000000 : ℕ) : ℝ) ^ d * (1 + 2 * d) ≤
      qp (2 + (9 + 1) + (28 + c₁ + (2 + 1 + (2 + 1)))) x :=
    add_le_qp hx0 (mul_le_qp hx0 n9 hH0 hHq)
      (mul_le_qp hx0 (mul_le_qp hx0 n28 (by positivity) hcut) (by positivity)
        (add_le_qp hx0 n1 (mul_le_qp hx0 n2 hd0 hdq)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hbase (by positivity))
  have hE : (0 : ℝ) ≤ 28 * ((144000000 : ℕ) : ℝ) ^ d := by positivity
  have h3 : (1 : ℝ) + d * 2 ^ (n + 1) ≤ (1 + 2 * d) * 2 ^ n := by
    rw [pow_succ]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hE
  have h5 : 9 * (H : ℝ) ≤ 9 * H * 2 ^ n := le_mul_of_one_le_right (by positivity) h2n
  unfold facC
  push_cast at h4 ⊢
  linarith

/-! ### One atom, with normalized coefficients -/

section One

variable {ι : Type*} [Fintype ι]

theorem card_T3 : Fintype.card (T3 ι) = 3 * Fintype.card ι := by
  rw [Fintype.card_sum, Fintype.card_sum]
  ring

/-- The mass of the shell `n`, summed over the integral choices, after normalizing the factors. -/
def shellMass (H : ℕ) (c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ)
    (n : ℕ) : ℝ :=
  ∑ k ∈ cube ι H ×ˢ cube ι H, ∑ v : PhaseShell (Fintype.card (T3 ι) + 1) n,
    ‖c k v.1‖ * 125 ^ Fintype.card ι

theorem shellMass_nonneg (H : ℕ)
    (c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ) (n : ℕ) :
    0 ≤ shellMass H c n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity)

theorem shellMass_le {g H q : ℕ}
    {c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ}
    (h : ∀ k n, ∑ v : PhaseShell (Fintype.card (T3 ι) + 1) n, ‖c k v.1‖ ≤
      shellK g (ampC (Fintype.card ι) H) (Fintype.card (T3 ι)) q / ((2 : ℝ) ^ n) ^ q) (n : ℕ) :
    shellMass H c n ≤ massC g q (Fintype.card ι) H / ((2 : ℝ) ^ n) ^ q := by
  unfold shellMass
  have h1 : ∀ k ∈ cube ι H ×ˢ cube ι H, ∑ v : PhaseShell (Fintype.card (T3 ι) + 1) n,
      ‖c k v.1‖ * 125 ^ Fintype.card ι ≤
        shellK g (ampC (Fintype.card ι) H) (3 * Fintype.card ι) q / ((2 : ℝ) ^ n) ^ q *
          125 ^ Fintype.card ι := by
    intro k _
    rw [← sum_mul]
    have h2 := h k n
    have e : shellK g (ampC (Fintype.card ι) H) (Fintype.card (T3 ι)) q =
        shellK g (ampC (Fintype.card ι) H) (3 * Fintype.card ι) q := by rw [card_T3]
    rw [e] at h2
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_const, card_product, cube_card, nsmul_eq_mul, Nat.cast_mul]
  unfold massC
  ring

end One

/-! ### Two atoms -/

/-- Combining two dyadic shell decompositions: the pairs of shells with maximum `N`. -/
theorem pair_shell {S S' : ℕ → ℝ} {M M' : ℝ} {q : ℕ} (hq : 1 ≤ q) (h0 : ∀ n, 0 ≤ S n)
    (h0' : ∀ n, 0 ≤ S' n) (hM : 0 ≤ M) (hM' : 0 ≤ M') (h : ∀ n, S n ≤ M / ((2 : ℝ) ^ n) ^ q)
    (h' : ∀ n, S' n ≤ M' / ((2 : ℝ) ^ n) ^ q) (N : ℕ) :
    ∑ p ∈ (range (N + 1) ×ˢ range (N + 1)).filter (fun p => max p.1 p.2 = N),
      S p.1 * S' p.2 ≤ 4 * (M * M') / ((2 : ℝ) ^ N) ^ q := by
  classical
  have hNmem : N ∈ range (N + 1) := mem_range.2 (Nat.lt_succ_self N)
  have hgeo : ∀ {T : ℕ → ℝ} {L : ℝ}, 0 ≤ L → (∀ n, T n ≤ L / ((2 : ℝ) ^ n) ^ q) →
      ∑ n ∈ range (N + 1), T n ≤ 2 * L := by
    intro T L hL hT
    have h1 : ∀ n ∈ range (N + 1), T n ≤ L * (1 / (2 : ℝ)) ^ n := by
      intro n _
      refine (hT n).trans ?_
      have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have h3 : (2 : ℝ) ^ n ≤ (2 ^ n) ^ q := by
        calc (2 : ℝ) ^ n = (2 ^ n) ^ 1 := (pow_one _).symm
          _ ≤ (2 ^ n) ^ q := pow_le_pow_right₀ h2 hq
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hL (by positivity) h3
    calc ∑ n ∈ range (N + 1), T n ≤ ∑ n ∈ range (N + 1), L * (1 / (2 : ℝ)) ^ n := sum_le_sum h1
      _ = L * ∑ n ∈ range (N + 1), (1 / (2 : ℝ)) ^ n := (mul_sum _ _ _).symm
      _ ≤ L * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hL
      _ = 2 * L := mul_comm _ _
  have hpt : ∀ p ∈ range (N + 1) ×ˢ range (N + 1),
      (if max p.1 p.2 = N then S p.1 * S' p.2 else 0) ≤
        (if p.2 = N then S p.1 * S' p.2 else 0) + (if p.1 = N then S p.1 * S' p.2 else 0) := by
    intro p _
    have hp : 0 ≤ S p.1 * S' p.2 := mul_nonneg (h0 _) (h0' _)
    by_cases h1 : max p.1 p.2 = N
    · rw [if_pos h1]
      rcases le_total p.1 p.2 with h2 | h2
      · rw [max_eq_right h2] at h1
        rw [if_pos h1]
        split_ifs <;> linarith
      · rw [max_eq_left h2] at h1
        rw [if_pos (c := p.1 = N) h1]
        split_ifs <;> linarith
    · rw [if_neg h1]
      split_ifs <;> linarith
  have e1 : ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
      (if p.2 = N then S p.1 * S' p.2 else 0) = (∑ n ∈ range (N + 1), S n) * S' N := by
    refine (sum_product _ _ _).trans ?_
    rw [sum_mul]
    refine sum_congr rfl fun n _ => ?_
    show ∑ n' ∈ range (N + 1), (if n' = N then S n * S' n' else 0) = _
    rw [sum_ite_eq' (range (N + 1)) N fun n' => S n * S' n', if_pos hNmem]
  have e2 : ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
      (if p.1 = N then S p.1 * S' p.2 else 0) = S N * ∑ n ∈ range (N + 1), S' n := by
    refine (sum_product _ _ _).trans ?_
    show ∑ n ∈ range (N + 1), ∑ n' ∈ range (N + 1), (if n = N then S n * S' n' else 0) = _
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n' _ => ?_
    rw [sum_ite_eq' (range (N + 1)) N fun n => S n * S' n', if_pos hNmem]
  have hd : (0 : ℝ) < ((2 : ℝ) ^ N) ^ q := by positivity
  rw [sum_filter]
  calc _ ≤ ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
        ((if p.2 = N then S p.1 * S' p.2 else 0) + (if p.1 = N then S p.1 * S' p.2 else 0)) :=
        sum_le_sum hpt
    _ = (∑ n ∈ range (N + 1), S n) * S' N + S N * ∑ n ∈ range (N + 1), S' n := by
        rw [sum_add_distrib, e1, e2]
    _ ≤ (2 * M) * (M' / ((2 : ℝ) ^ N) ^ q) + (M / ((2 : ℝ) ^ N) ^ q) * (2 * M') :=
        add_le_add (mul_le_mul (hgeo hM h) (h' N) (h0' N) (by positivity))
          (mul_le_mul (h N) (hgeo hM' h') (sum_nonneg fun n _ => h0' n) (by positivity))
    _ = _ := by
        field_simp
        ring

section Pair

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The combined factors at `y_a`, `y_b`, `t`: direct sums of horizontal coordinates. -/
def pairA (φ : Atom ι) (φ' : Atom κ) (i i' a b : ℤ) (ki : ι → ℤ) (ki' : κ → ℤ)
    (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ) (ν' : Fin (Fintype.card (T3 κ) + 1) → ℤ) :
    Atom (ι ⊕ κ) :=
  (atomA φ i a b ki fun j => ν (emb (inA j))).mul (atomA φ' i' a b ki' fun j => ν' (emb (inA j)))

def pairB (φ : Atom ι) (φ' : Atom κ) (i i' a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (k' : (κ → ℤ) × (κ → ℤ)) (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ)
    (ν' : Fin (Fintype.card (T3 κ) + 1) → ℤ) : Atom (ι ⊕ κ) :=
  (atomB φ i a b k.1 k.2 fun j => ν (emb (inB j))).mul
    (atomB φ' i' a b k'.1 k'.2 fun j => ν' (emb (inB j)))

def pairT (φ : Atom ι) (φ' : Atom κ) (i i' a b : ℤ)
    (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ) (ν' : Fin (Fintype.card (T3 κ) + 1) → ℤ) :
    Atom (ι ⊕ κ) :=
  (atomT φ i a b fun j => ν (emb (inT j))).mul (atomT φ' i' a b fun j => ν' (emb (inT j)))

/-- One term `ψ_a(y_a) ψ_b(y_b) Q(t)` of the expansion (4). -/
def pairTerm (φ : Atom ι) (φ' : Atom κ) (i i' a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (k' : (κ → ℤ) × (κ → ℤ)) (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ)
    (ν' : Fin (Fintype.card (T3 κ) + 1) → ℤ) (x t : ℝ) : ℂ :=
  (pairA φ φ' i i' a b k.1 k'.1 ν ν').eval (x + a * t) *
    ((pairB φ φ' i i' a b k k' ν ν').eval (x + b * t) *
      (pairT φ φ' i i' a b ν ν').eval t)

theorem pairTerm_eq (φ : Atom ι) (φ' : Atom κ) (i i' a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (k' : (κ → ℤ) × (κ → ℤ)) (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ)
    (ν' : Fin (Fintype.card (T3 κ) + 1) → ℤ) (x t : ℝ) :
    pairTerm φ φ' i i' a b k k' ν ν' x t =
      sepTerm φ i a b k ν x t * sepTerm φ' i' a b k' ν' x t := by
  have hA := eval_mul (atomA φ i a b k.1 fun j => ν (emb (inA j)))
    (atomA φ' i' a b k'.1 fun j => ν' (emb (inA j))) (wave_supp _) (wave_supp _) (x + a * t)
  have hB := eval_mul (atomB φ i a b k.1 k.2 fun j => ν (emb (inB j)))
    (atomB φ' i' a b k'.1 k'.2 fun j => ν' (emb (inB j))) (wave_supp _) (wave_supp _) (x + b * t)
  have hT := eval_mul (atomT φ i a b fun j => ν (emb (inT j)))
    (atomT φ' i' a b fun j => ν' (emb (inT j))) (wave_supp _) (wave_supp _) t
  unfold pairTerm pairA pairB pairT sepTerm
  rw [← hA, ← hB, ← hT]
  ring

/-- The one-atom series is absolutely summable. -/
theorem one_summable {H : ℕ} {φ : Atom ι}
    {c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ}
    (hc : ∀ k, Summable fun ν => ‖c k ν‖) (i a b : ℤ) (x t : ℝ) :
    Summable fun ν => ‖φ.c * ∑ k ∈ cube ι H ×ˢ cube ι H,
      c k ν * sepTerm φ i a b k ν x t‖ := by
  have hs : Summable fun ν => ‖φ.c‖ * ∑ k ∈ cube ι H ×ˢ cube ι H,
      ‖c k ν‖ * 125 ^ Fintype.card ι :=
    (summable_sum fun k _ => (hc k).mul_right _).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_) hs
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_))
    (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (sepTerm_norm φ i a b k ν x t) (norm_nonneg _)

end Pair

set_option maxHeartbeats 2000000 in
/-- **Lemma 4.5 (Progression separation).**  Let `φ, φ'` be atoms of complexity at most `H`, read
at `y_i = x + i t` and `y_{i'} = x + i' t`, and let `a ≠ b` be two further slots.  Then
`φ(y_i) φ'(y_{i'})` is the sum of an absolutely convergent series of terms
`c · ψ_a(y_a) ψ_b(y_b) Q(t)`.  With `D = qp C (log H)`, quasipolynomial in `H`:

* the terms whose two Fourier indices lie in shells with maximum `N`, that is `T = 2^N`, have
  normalized coefficient mass at most `D T^(-100)`;
* in such a shell the three factors are atoms of complexity at most `D T²`.

The constant `C` depends only on the Gevrey order `g`. -/
theorem lemma_4_5 {g : ℕ} (hg : 5 ≤ g) : ∃ C : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {H : ℕ}
    {φ : Atom ι} {φ' : Atom κ}, Cx g H φ → Cx g H φ' → ∀ {i i' a b : ℤ}, a ≠ b → |b - a| ≤ 3 →
    |i - a| ≤ 3 → |i - b| ≤ 3 → |i' - a| ≤ 3 → |i' - b| ≤ 3 →
    ∃ (c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ)
      (c' : (κ → ℤ) × (κ → ℤ) → (Fin (Fintype.card (T3 κ) + 1) → ℤ) → ℂ),
      -- the exact expansion
      (∀ x t : ℝ, HasSum (fun p : (Fin (Fintype.card (T3 ι) + 1) → ℤ) ×
            (Fin (Fintype.card (T3 κ) + 1) → ℤ) =>
          ∑ k ∈ cube ι H ×ˢ cube ι H, ∑ k' ∈ cube κ H ×ˢ cube κ H,
            (φ.c * φ'.c * (c k p.1 * c' k' p.2)) * pairTerm φ φ' i i' a b k k' p.1 p.2 x t)
        (φ.eval (x + i * t) * φ'.eval (x + i' * t))) ∧
      -- the coefficient mass in the shell `T = 2^N`
      (∀ N : ℕ, ∑ m ∈ (range (N + 1) ×ˢ range (N + 1)).filter (fun m => max m.1 m.2 = N),
          shellMass H c m.1 * shellMass H c' m.2 ≤
            qp C (Real.log H) / ((2 : ℝ) ^ N) ^ 100) ∧
      -- the complexity of the factors in that shell
      (∀ (N n n' : ℕ), n ≤ N → n' ≤ N → ∃ H' : ℕ, (H' : ℝ) ≤ qp C (Real.log H) * (2 ^ N) ^ 2 ∧
        ∀ (v : PhaseShell (Fintype.card (T3 ι) + 1) n)
          (v' : PhaseShell (Fintype.card (T3 κ) + 1) n') (k : (ι → ℤ) × (ι → ℤ))
          (k' : (κ → ℤ) × (κ → ℤ)),
          Cx g H' (pairA φ φ' i i' a b k.1 k'.1 v.1 v'.1) ∧
            Cx g H' (pairB φ φ' i i' a b k k' v.1 v'.1) ∧
              Cx g H' (pairT φ φ' i i' a b v.1 v'.1)) := by
  obtain ⟨C₁, h₁⟩ := mass_quasi g 100
  obtain ⟨C₂, h₂⟩ := facC_quasi
  refine ⟨(4 + (C₁ + C₁)) + (4 + (C₂ + C₂)), ?_⟩
  intro ι κ _ _ H φ φ' hφ hφ' i i' a b hab hba hia hib hia' hib'
  obtain ⟨c, m1, s1, e1⟩ := lemma_4_5_one hg hφ hab hba hia
  obtain ⟨c', m2, s2, e2⟩ := lemma_4_5_one hg hφ' hab hba hia'
  have hH := hφ.base
  have hx0 : 0 ≤ Real.log H := (Nat.cast_nonneg _).trans hφ.dim
  have n4 : (4 : ℝ) ≤ qp 4 (Real.log H) := by exact_mod_cast nat_le_qp 4 hx0
  refine ⟨c, c', fun x t => ?_, fun N => ?_, fun N n n' hn hn' => ?_⟩
  · have g1 := one_summable (φ := φ) (H := H) (c := c) s1 i a b x t
    have g2 := one_summable (φ := φ') (H := H) (c := c') s2 i' a b x t
    have g3 := summable_mul_of_summable_norm g1 g2
    have hprod := (e1 x t).mul (e2 x t) g3
    refine hprod.congr_fun fun p => ?_
    show _ = (φ.c * ∑ k ∈ cube ι H ×ˢ cube ι H, c k p.1 * sepTerm φ i a b k p.1 x t) *
      (φ'.c * ∑ k' ∈ cube κ H ×ˢ cube κ H, c' k' p.2 * sepTerm φ' i' a b k' p.2 x t)
    rw [mul_mul_mul_comm, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k' _ => ?_
    rw [pairTerm_eq]
    ring
  · have b1 := massC_nonneg g 100 (Fintype.card ι) (by omega : 1 ≤ H)
    have b2 := massC_nonneg g 100 (Fintype.card κ) (by omega : 1 ≤ H)
    refine (pair_shell (by norm_num) (shellMass_nonneg H c) (shellMass_nonneg H c') b1 b2
      (shellMass_le fun k n => m1 k 100 n) (shellMass_le fun k n => m2 k 100 n) N).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_qp hx0 n4 (mul_nonneg b1 b2)
      (mul_le_qp hx0 (h₁ hH hφ.dim) b2 (h₁ hH hφ'.dim))).trans
        (qp_mono (Nat.le_add_right _ _) hx0)
  · refine ⟨4 * facC (Fintype.card ι) H n * facC (Fintype.card κ) H n', ?_, fun v v' k k' =>
      ⟨(atomA_cx hg hφ hab hba hib k.1 v).mul (by omega) (atomA_cx hg hφ' hab hba hib' k'.1 v'),
        (atomB_cx hg hφ hab hba hia k.1 k.2 v).mul (by omega)
          (atomB_cx hg hφ' hab hba hia' k'.1 k'.2 v'),
        (atomT_cx hg hφ hia hib v).mul (by omega) (atomT_cx hg hφ' hia' hib' v')⟩⟩
    set D := qp C₂ (Real.log H) with hD
    have hD0 : 0 ≤ D := (qp_pos _ _).le
    have f1 : (facC (Fintype.card ι) H n : ℝ) ≤ D * 2 ^ N :=
      (h₂ hH hφ.dim n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hn) hD0)
    have f2 : (facC (Fintype.card κ) H n' : ℝ) ≤ D * 2 ^ N :=
      (h₂ hH hφ'.dim n').trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hn') hD0)
    have f3 : (4 : ℝ) * (D * D) ≤ qp ((4 + (C₁ + C₁)) + (4 + (C₂ + C₂))) (Real.log H) :=
      (mul_le_qp hx0 n4 (mul_nonneg hD0 hD0) (qp_mul C₂ C₂ hx0)).trans
        (qp_mono (Nat.le_add_left _ _) hx0)
    calc ((4 * facC (Fintype.card ι) H n * facC (Fintype.card κ) H n' : ℕ) : ℝ)
        = 4 * ((facC (Fintype.card ι) H n : ℝ) * (facC (Fintype.card κ) H n' : ℝ)) := by
          push_cast
          ring
      _ ≤ 4 * ((D * 2 ^ N) * (D * 2 ^ N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul f1 f2 (Nat.cast_nonneg _) (by positivity))
            (by norm_num)
      _ = 4 * (D * D) * (2 ^ N) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right f3 (by positivity)

end Chart

end

end TrilinearHilbert.Manuscript
