/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert.Section08.Lemma8_3
import TrilinearHilbert.Section08.Proposition8_9
import TrilinearHilbert.Section09.Proposition9_2

/-!
# Equation (29)

## Contents

1. Equation (29) (pp. 78-79): the selected arguments have the form used in the frequency tests
2. The local forms with the arguments (29) (pp. 78-79)
-/

/-!
# Equation (29) (pp. 78-79): the selected arguments have the form used in the frequency tests

* `comp_grow`, **`comp_wit`** — a PRE path from the representative to a selected mode gives an integral vector `n` with
  `|n| ≤ N E_h` such that the instantaneous slopes differ by `n·ϑ/L_h` up to `N Ξ/r_v`;
* `structure Gau` — the common gauge of a group; `structure Fou` — the truncated Fourier series of the cutoffs and of the
  multiplier, chosen once for all selections (`fou_exists`); `structure Sel` — the selected modes of the roles;
* `Sel.pol` — the resulting data `Pol` of the frequency tests, anchored at the role `l`;
* `pol_gl`, `pol_rl`, `pol_rh`, `pol_side`, `pol_mass`, `pol_box` — its values, supremum, coefficient sums and frequencies;
* `mode_err`, **`role_approx`** — equation (29) for one role;
* `prod_diff`, **`point_approx`** — the product of the selected arguments at a point of the progression.
-/

namespace TrilinearHilbert.Manuscript.Freq

open Finset MeasureTheory
open TagPath (Tag)
open Chart Modes Components
open Weyl (ep_continuous ep_lipschitz)
open scoped Classical Real

noncomputable section

/-! ### Paths in a component -/

/-- **Growth inside a component.**  A property `W k` that passes along edges with one more step holds with at most `|M|`
steps on the whole component. -/
theorem comp_grow {V : Type*} {M : Finset V} {A : V → V → Prop} (hsym : ∀ x y, A x y → A y x) {a : V} (ha : a ∈ M)
    (W : ℕ → V → Prop) (h0 : W 0 a) (hmono : ∀ k x, W k x → W (k + 1) x)
    (hstep : ∀ k x y, x ∈ M → y ∈ M → A x y → W k x → W (k + 1) y) {y : V} (hy : Conn M A a y) : W M.card y := by
  have grow : ∀ k : ℕ, ∃ T : Finset V, T ⊆ M ∧ a ∈ T ∧ (∀ x ∈ T, W k x) ∧
      (k + 1 ≤ T.card ∨ ∀ x ∈ T, ∀ z ∈ M, A x z → z ∈ T) := by
    intro k
    induction k with
    | zero =>
      refine ⟨{a}, singleton_subset_iff.2 ha, mem_singleton_self a, fun x hx => ?_, Or.inl ?_⟩
      · rw [mem_singleton.1 hx]
        exact h0
      · exact (card_singleton a).ge
    | succ k ih =>
      obtain ⟨T, hT, haT, hW, hc⟩ := ih
      by_cases hcl : ∀ x ∈ T, ∀ z ∈ M, A x z → z ∈ T
      · exact ⟨T, hT, haT, fun x hx => hmono k x (hW x hx), Or.inr hcl⟩
      · obtain ⟨x, hx, z, hz, hxz, hzT⟩ : ∃ x ∈ T, ∃ z ∈ M, A x z ∧ z ∉ T := by
          by_contra hno
          exact hcl fun x hx z hz hxz => by_contra fun hzT => hno ⟨x, hx, z, hz, hxz, hzT⟩
        refine ⟨insert z T, insert_subset hz hT, mem_insert_of_mem haT, fun u hu => ?_, Or.inl ?_⟩
        · rcases mem_insert.1 hu with hu | hu
          · rw [hu]
            exact hstep k x z (hT hx) hz hxz (hW x hx)
          · exact hmono k u (hW u hu)
        · rw [card_insert_of_notMem hzT]
          exact Nat.succ_le_succ (hc.resolve_right hcl)
  obtain ⟨T, hT, haT, hW, hc⟩ := grow M.card
  have hcl : ∀ x ∈ T, ∀ z ∈ M, A x z → z ∈ T := hc.resolve_left fun h => by
    have h1 := card_le_card hT
    omega
  have hiff : ∀ u v, Conn M A u v → (u ∈ T ↔ v ∈ T) := by
    intro u v h
    unfold Conn at h
    induction h with
    | rel x y h => exact ⟨fun hx => hcl x hx y h.2.1 h.2.2, fun hy => hcl y hy x h.1 (hsym _ _ h.2.2)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact hW y ((hiff a y hy).1 haT)

/-- The vector `ξ = ϑ/L_h` of the shifts at height `h`. -/
def xiv {d : ℕ} (ϑ : Fin d → ℝ) (h : ℕ) : Fin d → ℝ := fun i => ϑ i / 6 ^ h

theorem shift_xiv {Mode Prim : Type*} (Φ : FreqData Mode Prim) (h : ℕ) (n : Fin Φ.dim → ℤ) :
    progressionShift n (xiv Φ.theta h) = Φ.shift h n := by
  unfold progressionShift xiv FreqData.shift
  rw [sum_div]
  exact sum_congr rfl fun k _ => by rw [mul_div_assoc]

/-- **A selected mode against the representative.** -/
theorem comp_wit {Mode Prim : Type*} (Φ : FreqData Mode Prim) {i h : ℕ} {th : ℝ} (hth : 0 ≤ th) {a m : Mode}
    (ha : a ∈ Φ.list i) (hc : Conn (Φ.list i) (Φ.Adj i h th) a m) {x : ℝ} (hx : x ∈ Φ.cell i) :
    ∃ n : Fin Φ.dim → ℤ, progressionShiftBound n ((Φ.list i).card * (Φ.A0 : ℝ) ^ (h + 1)) ∧
      |Φ.omega m x - Φ.omega a x + progressionShift n (xiv Φ.theta h)| ≤ (Φ.list i).card * th := by
  have hsh := shift_xiv Φ h
  have hE : (0 : ℝ) ≤ (Φ.A0 : ℝ) ^ (h + 1) := pow_nonneg (Nat.cast_nonneg _) _
  refine comp_grow (M := Φ.list i) (A := Φ.Adj i h th) (fun _ _ => adj_symm) ha
    (fun k y => ∃ n : Fin Φ.dim → ℤ, progressionShiftBound n (k * (Φ.A0 : ℝ) ^ (h + 1)) ∧
      |Φ.omega y x - Φ.omega a x + progressionShift n (xiv Φ.theta h)| ≤ k * th) ?_ ?_ ?_ hc
  · refine ⟨0, fun k => ?_, ?_⟩
    · rw [Pi.zero_apply, Int.cast_zero, abs_zero, Nat.cast_zero, zero_mul]
    · have e : progressionShift (0 : Fin Φ.dim → ℤ) (xiv Φ.theta h) = 0 := by
        unfold progressionShift
        exact sum_eq_zero fun i _ => by rw [Pi.zero_apply, Int.cast_zero, zero_mul]
      rw [e, sub_self, add_zero, abs_zero, Nat.cast_zero, zero_mul]
  · rintro k y ⟨n, h1, h2⟩
    exact ⟨n, fun j => (h1 j).trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hE),
      h2.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hth)⟩
  · rintro k y z hy hz ⟨n', h3, h4⟩ ⟨n, h1, h2⟩
    refine ⟨n - n', fun j => ?_, ?_⟩
    · have h5 := h3 j
      have h6 : |((n' j : ℤ) : ℝ)| ≤ (Φ.A0 : ℝ) ^ (h + 1) := by exact_mod_cast h5
      rw [Pi.sub_apply, Int.cast_sub, sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      push_cast
      linarith [h1 j]
    · have h7 := h4 x hx
      rw [← hsh] at h7
      rw [sh_sub]
      have e : Φ.omega z x - Φ.omega a x + (progressionShift n (xiv Φ.theta h) - progressionShift n' (xiv Φ.theta h)) =
          (Φ.omega y x - Φ.omega a x + progressionShift n (xiv Φ.theta h)) +
            -(Φ.omega y x - Φ.omega z x + progressionShift n' (xiv Φ.theta h)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      push_cast
      linarith

/-! ### The data -/

/-- **The common gauge of a group** and the four offsets. -/
structure Gau (d : ℕ) where
  z : Tag (Fin d)
  ϑ : Fin d → ℝ
  Q0 : ℕ
  δ : ℝ
  c : Fin 4 → ℚ
  ρ : Fin 4 → Fin d → ℝ

variable {d d' : ℕ}

/-- The cutoff of the role `j`. -/
def Gau.ζ (𝒢 : Gau d) (j : Fin 4) (y : ℝ) : ℝ := zt 𝒢.δ (𝒢.ρ j) fun i => 𝒢.z.θ i * y

/-- The branch phase of the role `j`. -/
def Gau.χ (𝒢 : Gau d) (j : Fin 4) (y : ℝ) : ℝ := (𝒢.c j : ℝ) * gaugeP 𝒢.z (𝒢.ρ j) y

/-- The conditions on the gauge, Section 8.1-8.3. -/
structure Gau.Ok (𝒢 : Gau d) (X : ℝ) : Prop where
  mom : Mom 𝒢.c
  δ0 : 0 < 𝒢.δ
  δ1 : 𝒢.δ ≤ 1
  ρ01 : ∀ j i, 0 ≤ 𝒢.ρ j i ∧ 𝒢.ρ j i ≤ 1
  hϑ : ∀ i, 𝒢.z.θ i = 𝒢.Q0 * 𝒢.ϑ i
  Q1 : 1 ≤ 𝒢.Q0
  X0 : 0 ≤ X
  C1 : ∀ j i i', |(𝒢.c j : ℝ) * (𝒢.z.C i i' : ℝ)| ≤ X
  C2 : ∀ j i i', ∃ m : ℤ, (𝒢.Q0 : ℝ) * ((𝒢.c j : ℝ) * (𝒢.z.C i i' : ℝ)) = m

/-- **The truncated Fourier series** of the four cutoffs and of the progression multiplier. -/
structure Fou (d : ℕ) where
  cS : Fin 4 → Finset (Fin d → ℤ)
  cb : Fin 4 → (Fin d → ℤ) → ℂ
  rS : Finset (Fin d ⊕ Fin d → ℤ)
  rb : (Fin d ⊕ Fin d → ℤ) → ℂ

/-- The series approximate the cutoffs and the multiplier up to `e`, with frequencies `≤ N₀` and coefficient sums `≤ Cf`. -/
structure Fou.Ok (𝒻 : Fou d) (𝒢 : Gau d) (e N₀ Cf : ℝ) : Prop where
  cf : ∀ j, ∀ ν ∈ 𝒻.cS j, ∀ i, |(ν i : ℝ)| ≤ N₀
  cm : ∀ j, ∑ ν ∈ 𝒻.cS j, ‖𝒻.cb j ν‖ ≤ Cf
  ca : ∀ j u, ‖((zt 𝒢.δ (𝒢.ρ j) u : ℝ) : ℂ) - ∑ ν ∈ 𝒻.cS j, 𝒻.cb j ν * ep (∑ i, (ν i : ℝ) * u i)‖ ≤ e
  rf : ∀ ν ∈ 𝒻.rS, ∀ i, |(ν i : ℝ)| ≤ N₀
  rm : ∑ ν ∈ 𝒻.rS, ‖𝒻.rb ν‖ ≤ Cf
  ra : ∀ x, ‖mulM 𝒢.δ 𝒢.c 𝒢.z.C 𝒢.ρ 𝒢.Q0 x - ∑ ν ∈ 𝒻.rS, 𝒻.rb ν * ep (∑ i, (ν i : ℝ) * x i)‖ ≤ e

/-- The constant of the two expansions. -/
def fouK (g : ℕ) (δ X : ℝ) (d Q0 : ℕ) : ℝ :=
  2 * shellK g ((4 * ctA δ) ^ d) d 2 + 2 * shellK g (mA δ X d Q0) (d + d) 2

/-- **The truncated Fourier series exist**, uniformly in the offsets: frequencies `≤ 2^{n₀}`, error `K / 2^{n₀}`. -/
theorem fou_exists {g : ℕ} (hg : 5 ≤ g) {𝒢 : Gau d} {X : ℝ} (H : 𝒢.Ok X) (n₀ : ℕ) :
    ∃ 𝒻 : Fou d, 𝒻.Ok 𝒢 (fouK g 𝒢.δ X d 𝒢.Q0 / 2 ^ n₀) (2 ^ n₀) (fouK g 𝒢.δ X d 𝒢.Q0) := by
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  have hcard2 : Fintype.card (Fin d ⊕ Fin d) = d + d := by rw [Fintype.card_sum, hcard]
  have hA : 0 ≤ (4 * ctA 𝒢.δ) ^ d := pow_nonneg (by linarith [one_le_ctA H.δ0 H.δ1]) d
  have hB : 0 ≤ mA 𝒢.δ X d 𝒢.Q0 := by
    have h1 := one_le_fA H.δ0 H.δ1 d H.Q1
    have hX := H.X0
    unfold mA
    exact mul_nonneg (by linarith) (by positivity)
  have k1 : 0 ≤ shellK g ((4 * ctA 𝒢.δ) ^ d) d 2 := shellK_nonneg hA _ _
  have k2 : 0 ≤ shellK g (mA 𝒢.δ X d 𝒢.Q0) (d + d) 2 := shellK_nonneg hB _ _
  have h2 : (0 : ℝ) < 2 ^ n₀ := by positivity
  have hc : ∀ j : Fin 4, ∃ (S : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ), (∀ ν ∈ S, ∀ i, |(ν i : ℝ)| ≤ 2 ^ n₀) ∧
      ∑ ν ∈ S, ‖b ν‖ ≤ 2 * shellK g ((4 * ctA 𝒢.δ) ^ d) d 2 ∧
        ∀ u, ‖((zt 𝒢.δ (𝒢.ρ j) u : ℝ) : ℂ) - ∑ ν ∈ S, b ν * ep (∑ i, (ν i : ℝ) * u i)‖ ≤
          2 * shellK g ((4 * ctA 𝒢.δ) ^ d) d 2 / 2 ^ n₀ := by
    intro j
    have h3 := zt_gev hg H.δ0 H.δ1 (𝒢.ρ j)
    rw [hcard] at h3
    have h4 := per_exp (by omega : 1 ≤ g) hA h3 (fun x m => congrArg (fun y : ℝ => (y : ℂ)) (zt_periodic (𝒢.ρ j) x m)) n₀
    rw [hcard] at h4
    exact h4
  choose S b s1 s2 s3 using hc
  have h5 := mulM_gev H.mom hg H.δ0 H.δ1 H.ρ01 H.Q1 H.X0 H.C1
  rw [hcard] at h5
  have h6 := per_exp (by omega : 1 ≤ g) hB h5 (fun x m => mulM_per H.mom H.C2 x m) n₀
  rw [hcard2] at h6
  obtain ⟨S', b', t1, t2, t3⟩ := h6
  refine ⟨⟨S, b, S', b'⟩, s1, fun j => ?_, fun j u => ?_, t1, ?_, fun x => ?_⟩
  · unfold fouK
    exact (s2 j).trans (by linarith)
  · unfold fouK
    exact (s3 j u).trans (div_le_div_of_nonneg_right (by linarith) h2.le)
  · unfold fouK
    exact t2.trans (by linarith)
  · unfold fouK
    exact (t3 x).trans (div_le_div_of_nonneg_right (by linarith) h2.le)

/-- **The selected modes of the core roles** at the point `x`, with the reference slopes `γ` and the shift vectors of the
modes at height `hh = h - Δ`. -/
structure Sel (d d' : ℕ) where
  co : Finset (Fin 4)
  M : Fin 4 → Finset (Fin d')
  β : Fin 4 → Fin d' → ℂ
  slope : Fin 4 → Fin d' → ℝ
  offset : Fin 4 → Fin d' → ℝ
  x : ℝ
  hh : ℕ
  γ : Fin 4 → ℝ
  n : Fin 4 → Fin d' → Fin d → ℤ

/-- The phase of a mode. -/
def Sel.φ (𝒮 : Sel d d') (j : Fin 4) (m : Fin d') (y : ℝ) : ℝ := 𝒮.slope j m / 2 * y ^ 2 + 𝒮.offset j m * y

/-- The selected quadratic sum of the role `j`. -/
def Sel.q (𝒮 : Sel d d') (j : Fin 4) (y : ℝ) : ℂ := ∑ m ∈ 𝒮.M j, 𝒮.β j m * ep (𝒮.φ j m y)

/-- The absolute coefficient sum of the role `j`; one in a side role. -/
def Sel.A (𝒮 : Sel d d') (j : Fin 4) : ℝ := if j ∈ 𝒮.co then ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖ else 1

theorem Sel.A_nonneg (𝒮 : Sel d d') (j : Fin 4) : 0 ≤ 𝒮.A j := by
  unfold Sel.A
  split_ifs
  · exact sum_nonneg fun _ _ => norm_nonneg _
  · exact zero_le_one

/-- **The selected modes against the references**, at distance `≤ r`: the conclusion of `comp_wit` with the pre-lag. -/
structure Sel.Ok (𝒮 : Sel d d') (𝒢 : Gau d) (r e E₀ : ℝ) : Prop where
  r0 : 0 < r
  e0 : 0 ≤ e
  wit : ∀ j ∈ 𝒮.co, ∀ m ∈ 𝒮.M j,
    2 * π * (|𝒮.slope j m * 𝒮.x + 𝒮.offset j m - 𝒮.γ j + progressionShift (𝒮.n j m) (xiv 𝒢.ϑ 𝒮.hh)| * r +
      |𝒮.slope j m| / 2 * r ^ 2) ≤ e
  bd : ∀ j ∈ 𝒮.co, ∀ m ∈ 𝒮.M j, progressionShiftBound (𝒮.n j m) E₀

/-- The index type of the terms of a role: `none` for the constant one of a side role. -/
abbrev Jx (d d' : ℕ) : Fin 4 → Type := fun _ => Option ((Fin d → ℤ) × Fin d')

/-- The coefficient of a term. -/
def Sel.cf (𝒮 : Sel d d') (𝒢 : Gau d) (𝒻 : Fou d) (j : Fin 4) : Option ((Fin d → ℤ) × Fin d') → ℂ
  | none => 1
  | some p => 𝒻.cb j p.1 * ep (∑ i, (p.1 i : ℝ) * (𝒢.z.θ i * 𝒮.x)) * (𝒮.β j p.2 * ep (𝒮.φ j p.2 𝒮.x))

/-- The frequency of a term. -/
def Sel.nf (𝒮 : Sel d d') (𝒢 : Gau d) (j : Fin 4) : Option ((Fin d → ℤ) × Fin d') → Fin d → ℤ
  | none => 0
  | some p => fun i => (𝒢.Q0 * 6 ^ 𝒮.hh : ℤ) * p.1 i - 𝒮.n j p.2 i

/-- **The trigonometric polynomials of the four roles and the truncated multiplier**, anchored at the role `l`. -/
def Sel.pol (𝒮 : Sel d d') (𝒢 : Gau d) (𝒻 : Fou d) (l : Fin 4) : Pol d (Jx d d') (Fin d ⊕ Fin d → ℤ) where
  S := fun j => if j ∈ 𝒮.co then (𝒻.cS j ×ˢ 𝒮.M j).map Function.Embedding.some
    else ({none} : Finset (Option ((Fin d → ℤ) × Fin d')))
  c := 𝒮.cf 𝒢 𝒻
  n := 𝒮.nf 𝒢
  RS := 𝒻.rS
  b := fun a => 𝒻.rb a * ep (∑ i, (a (Sum.inl i) : ℝ) * (𝒢.ϑ i * 𝒮.x))
  nr := fun a i => (6 ^ 𝒮.hh : ℤ) * a (Sum.inl i)
  mr := fun a i => (6 ^ 𝒮.hh : ℤ) * (a (Sum.inr i) - (l.val : ℤ) * a (Sum.inl i))

variable {𝒮 : Sel d d'} {𝒢 : Gau d} {𝒻 : Fou d} {l : Fin 4}

/-- Sums over the terms of a core role. -/
theorem sum_core {E : Type*} [AddCommMonoid E] {j : Fin 4} (hj : j ∈ 𝒮.co) (f : Option ((Fin d → ℤ) × Fin d') → E) :
    ∑ o ∈ (𝒮.pol 𝒢 𝒻 l).S j, f o = ∑ ν ∈ 𝒻.cS j, ∑ m ∈ 𝒮.M j, f (some (ν, m)) := by
  have e : (𝒮.pol 𝒢 𝒻 l).S j = (𝒻.cS j ×ˢ 𝒮.M j).map Function.Embedding.some := if_pos hj
  rw [e, sum_map, sum_product]
  exact sum_congr rfl fun ν _ => sum_congr rfl fun m _ => rfl

theorem sum_side {E : Type*} [AddCommMonoid E] {j : Fin 4} (hj : j ∉ 𝒮.co) (f : Option ((Fin d → ℤ) × Fin d') → E) :
    ∑ o ∈ (𝒮.pol 𝒢 𝒻 l).S j, f o = f none := by
  have e : (𝒮.pol 𝒢 𝒻 l).S j = {none} := if_neg hj
  rw [e, sum_singleton]

/-- `ϑ = L_h ξ`. -/
theorem xiv_mul (ϑ : Fin d → ℝ) (h : ℕ) (i : Fin d) : (6 : ℝ) ^ h * xiv ϑ h i = ϑ i := by
  unfold xiv
  exact mul_div_cancel₀ _ (by positivity)

/-! ### Values of the polynomials -/

/-- The frequency of a cutoff term on the line. -/
theorem nf_shift {X : ℝ} (HG : 𝒢.Ok X) (j : Fin 4) (ν : Fin d → ℤ) (m : Fin d') :
    progressionShift (𝒮.nf 𝒢 j (some (ν, m))) (xiv 𝒢.ϑ 𝒮.hh) =
      ∑ i, (ν i : ℝ) * 𝒢.z.θ i - progressionShift (𝒮.n j m) (xiv 𝒢.ϑ 𝒮.hh) := by
  unfold progressionShift
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  show (((𝒢.Q0 * 6 ^ 𝒮.hh : ℤ) * ν i - 𝒮.n j m i : ℤ) : ℝ) * xiv 𝒢.ϑ 𝒮.hh i = _
  rw [HG.hϑ i, ← xiv_mul 𝒢.ϑ 𝒮.hh i]
  push_cast
  ring

/-- The selected sum with the reference frequencies. -/
def Sel.q' (𝒮 : Sel d d') (𝒢 : Gau d) (j : Fin 4) (Y : ℝ) : ℂ :=
  ∑ m ∈ 𝒮.M j, 𝒮.β j m * ep (𝒮.φ j m 𝒮.x + -(progressionShift (𝒮.n j m) (xiv 𝒢.ϑ 𝒮.hh) * Y))

/-- **A core polynomial on the line**: the truncated cutoff times the sum with the reference frequencies. -/
theorem pol_gl {X : ℝ} (HG : 𝒢.Ok X) {j : Fin 4} (hj : j ∈ 𝒮.co) (Y : ℝ) :
    (𝒮.pol 𝒢 𝒻 l).gl (xiv 𝒢.ϑ 𝒮.hh) j Y =
      (∑ ν ∈ 𝒻.cS j, 𝒻.cb j ν * ep (∑ i, (ν i : ℝ) * (𝒢.z.θ i * (𝒮.x + Y)))) * 𝒮.q' 𝒢 j Y := by
  unfold Pol.gl Sel.q'
  rw [sum_core hj, sum_mul]
  refine sum_congr rfl fun ν _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  show 𝒻.cb j ν * ep (∑ i, (ν i : ℝ) * (𝒢.z.θ i * 𝒮.x)) * (𝒮.β j m * ep (𝒮.φ j m 𝒮.x)) *
      ep (progressionShift (𝒮.nf 𝒢 j (some (ν, m))) (xiv 𝒢.ϑ 𝒮.hh) * Y) = _
  rw [nf_shift HG]
  have e1 : ∑ i, (ν i : ℝ) * (𝒢.z.θ i * (𝒮.x + Y)) =
      ∑ i, (ν i : ℝ) * (𝒢.z.θ i * 𝒮.x) + (∑ i, (ν i : ℝ) * 𝒢.z.θ i) * Y := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : (∑ i, (ν i : ℝ) * 𝒢.z.θ i - progressionShift (𝒮.n j m) (xiv 𝒢.ϑ 𝒮.hh)) * Y =
      (∑ i, (ν i : ℝ) * 𝒢.z.θ i) * Y + -(progressionShift (𝒮.n j m) (xiv 𝒢.ϑ 𝒮.hh) * Y) := by ring
  rw [e1, e2, ep_add, ep_add, ep_add]
  ring

theorem pol_gl_side {j : Fin 4} (hj : j ∉ 𝒮.co) (ξ : Fin d → ℝ) (Y : ℝ) : (𝒮.pol 𝒢 𝒻 l).gl ξ j Y = 1 := by
  unfold Pol.gl
  rw [sum_side hj]
  show (1 : ℂ) * ep (progressionShift (0 : Fin d → ℤ) ξ * Y) = 1
  have e : progressionShift (0 : Fin d → ℤ) ξ = 0 := by
    unfold progressionShift
    exact sum_eq_zero fun i _ => by rw [Pi.zero_apply, Int.cast_zero, zero_mul]
  rw [e, zero_mul, ep_zero, one_mul]

/-- In a side role the polynomial on the torus is the constant one. -/
theorem pol_side {k : ℕ} {j : Fin 4} (hj : j ∉ 𝒮.co) (pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (u : Tor k) :
    tp ((𝒮.pol 𝒢 𝒻 l).S j) ((𝒮.pol 𝒢 𝒻 l).c j) (fun o => pr ((𝒮.pol 𝒢 𝒻 l).n j o)) u = 1 := by
  unfold tp
  rw [sum_side hj]
  show (1 : ℂ) * ch (pr (0 : Fin d → ℤ)) u = 1
  rw [map_zero, ch_zero, one_mul]

/-- The trigonometric polynomial of the multiplier. -/
def Fou.R (𝒻 : Fou d) (x : Fin d ⊕ Fin d → ℝ) : ℂ := ∑ ν ∈ 𝒻.rS, 𝒻.rb ν * ep (∑ i, (ν i : ℝ) * x i)

/-- **The truncated multiplier on the line**, in the coordinates of the anchor `l`. -/
theorem pol_rl (Y t : ℝ) : (𝒮.pol 𝒢 𝒻 l).RL (xiv 𝒢.ϑ 𝒮.hh) Y t =
    𝒻.R (Sum.elim (fun i => 𝒢.ϑ i * (𝒮.x + (Y - (l.val : ℝ) * t))) fun i => 𝒢.ϑ i * t) := by
  unfold Pol.RL Fou.R
  refine sum_congr rfl fun a _ => ?_
  show 𝒻.rb a * ep (∑ i, (a (Sum.inl i) : ℝ) * (𝒢.ϑ i * 𝒮.x)) *
      (ep (progressionShift (fun i => (6 ^ 𝒮.hh : ℤ) * a (Sum.inl i)) (xiv 𝒢.ϑ 𝒮.hh) * Y) *
        ep (progressionShift (fun i => (6 ^ 𝒮.hh : ℤ) * (a (Sum.inr i) - (l.val : ℤ) * a (Sum.inl i))) (xiv 𝒢.ϑ 𝒮.hh) * t)) = _
  rw [mul_assoc, ← ep_add, ← ep_add]
  congr 2
  rw [Fintype.sum_sum_type]
  unfold progressionShift
  rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  show (a (Sum.inl i) : ℝ) * (𝒢.ϑ i * 𝒮.x) + ((((6 ^ 𝒮.hh : ℤ) * a (Sum.inl i) : ℤ) : ℝ) * xiv 𝒢.ϑ 𝒮.hh i * Y +
      (((6 ^ 𝒮.hh : ℤ) * (a (Sum.inr i) - (l.val : ℤ) * a (Sum.inl i)) : ℤ) : ℝ) * xiv 𝒢.ϑ 𝒮.hh i * t) =
    (a (Sum.inl i) : ℝ) * (𝒢.ϑ i * (𝒮.x + (Y - (l.val : ℝ) * t))) + (a (Sum.inr i) : ℝ) * (𝒢.ϑ i * t)
  rw [← xiv_mul 𝒢.ϑ 𝒮.hh i]
  push_cast
  ring

theorem R_le {e N₀ Cf : ℝ} (HF : 𝒻.Ok 𝒢 e N₀ Cf) (x : Fin d ⊕ Fin d → ℝ) : ‖𝒻.R x‖ ≤ 1 + e := by
  have h1 := HF.ra x
  have h2 := mulM_le 𝒢.δ 𝒢.c 𝒢.z.C 𝒢.ρ 𝒢.Q0 x
  have e1 : 𝒻.R x = mulM 𝒢.δ 𝒢.c 𝒢.z.C 𝒢.ρ 𝒢.Q0 x -
      (mulM 𝒢.δ 𝒢.c 𝒢.z.C 𝒢.ρ 𝒢.Q0 x - ∑ ν ∈ 𝒻.rS, 𝒻.rb ν * ep (∑ i, (ν i : ℝ) * x i)) := (sub_sub_cancel _ _).symm
  rw [e1]
  exact (norm_sub_le _ _).trans (add_le_add h2 h1)

/-- **The supremum of the multiplier on the torus**, uniform in the offsets and in the anchor. -/
theorem pol_rh {e N₀ Cf : ℝ} (HF : 𝒻.Ok 𝒢 e N₀ Cf) {k : ℕ} (pr : (Fin d → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (p : Tor k × Tor k) :
    ‖(𝒮.pol 𝒢 𝒻 l).RH pr p‖ ≤ 1 + e := by
  obtain ⟨x₁, h₁⟩ := tor_val pr p.1
  obtain ⟨x₂, h₂⟩ := tor_val pr p.2
  have e1 : (𝒮.pol 𝒢 𝒻 l).RH pr p = 𝒻.R (Sum.elim
      (fun i => 𝒢.ϑ i * 𝒮.x + 6 ^ 𝒮.hh * (x₁ i - (l.val : ℝ) * x₂ i)) fun i => 6 ^ 𝒮.hh * x₂ i) := by
    unfold Pol.RH Fou.R
    refine sum_congr rfl fun a _ => ?_
    rw [h₁, h₂]
    show 𝒻.rb a * ep (∑ i, (a (Sum.inl i) : ℝ) * (𝒢.ϑ i * 𝒮.x)) *
        (ep (∑ i, (((6 ^ 𝒮.hh : ℤ) * a (Sum.inl i) : ℤ) : ℝ) * x₁ i) *
          ep (∑ i, (((6 ^ 𝒮.hh : ℤ) * (a (Sum.inr i) - (l.val : ℤ) * a (Sum.inl i)) : ℤ) : ℝ) * x₂ i)) = _
    rw [mul_assoc, ← ep_add, ← ep_add]
    congr 2
    rw [Fintype.sum_sum_type, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    show (a (Sum.inl i) : ℝ) * (𝒢.ϑ i * 𝒮.x) + ((((6 ^ 𝒮.hh : ℤ) * a (Sum.inl i) : ℤ) : ℝ) * x₁ i +
        (((6 ^ 𝒮.hh : ℤ) * (a (Sum.inr i) - (l.val : ℤ) * a (Sum.inl i)) : ℤ) : ℝ) * x₂ i) =
      (a (Sum.inl i) : ℝ) * (𝒢.ϑ i * 𝒮.x + 6 ^ 𝒮.hh * (x₁ i - (l.val : ℝ) * x₂ i)) + (a (Sum.inr i) : ℝ) * (6 ^ 𝒮.hh * x₂ i)
    push_cast
    ring
  rw [e1]
  exact R_le HF _

/-! ### Coefficient sums and frequencies -/

theorem cf_norm (j : Fin 4) (ν : Fin d → ℤ) (m : Fin d') : ‖𝒮.cf 𝒢 𝒻 j (some (ν, m))‖ = ‖𝒻.cb j ν‖ * ‖𝒮.β j m‖ := by
  show ‖𝒻.cb j ν * ep _ * (𝒮.β j m * ep _)‖ = _
  rw [norm_mul, norm_mul, norm_mul, ep_norm, ep_norm, mul_one, mul_one]

theorem role_mass {e N₀ Cf : ℝ} (HF : 𝒻.Ok 𝒢 e N₀ Cf) (hC : 1 ≤ Cf) (j : Fin 4) :
    ∑ o ∈ (𝒮.pol 𝒢 𝒻 l).S j, ‖(𝒮.pol 𝒢 𝒻 l).c j o‖ ≤ Cf * 𝒮.A j := by
  by_cases hj : j ∈ 𝒮.co
  · have hA : 𝒮.A j = ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖ := if_pos hj
    rw [sum_core hj, hA]
    have h1 : ∀ ν ∈ 𝒻.cS j, ∑ m ∈ 𝒮.M j, ‖(𝒮.pol 𝒢 𝒻 l).c j (some (ν, m))‖ =
        ‖𝒻.cb j ν‖ * ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖ := fun ν _ => by
      rw [mul_sum]
      exact sum_congr rfl fun m _ => cf_norm j ν m
    rw [sum_congr rfl h1, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (HF.cm j) (sum_nonneg fun _ _ => norm_nonneg _)
  · have hA : 𝒮.A j = 1 := if_neg hj
    rw [sum_side hj, hA, mul_one]
    show ‖(1 : ℂ)‖ ≤ Cf
    rw [norm_one]
    exact hC

/-- **The total absolute coefficient.** -/
theorem pol_mass {e N₀ Cf : ℝ} (HF : 𝒻.Ok 𝒢 e N₀ Cf) (hC : 1 ≤ Cf) : (𝒮.pol 𝒢 𝒻 l).mass ≤ Cf ^ 5 * ∏ j, 𝒮.A j := by
  have h0 : 0 ≤ Cf := by linarith
  unfold Pol.mass
  have h1 : ∑ a ∈ (𝒮.pol 𝒢 𝒻 l).RS, ‖(𝒮.pol 𝒢 𝒻 l).b a‖ ≤ Cf := by
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) HF.rm
    show ‖𝒻.rb a * ep _‖ = _
    rw [norm_mul, ep_norm, mul_one]
  have h2 : ∏ j, ∑ o ∈ (𝒮.pol 𝒢 𝒻 l).S j, ‖(𝒮.pol 𝒢 𝒻 l).c j o‖ ≤ ∏ j, Cf * 𝒮.A j :=
    prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => norm_nonneg _) fun j _ => role_mass HF hC j
  have h3 : ∏ j : Fin 4, Cf * 𝒮.A j = Cf ^ 4 * ∏ j, 𝒮.A j := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [h3] at h2
  calc _ ≤ Cf * (Cf ^ 4 * ∏ j, 𝒮.A j) :=
        mul_le_mul h1 h2 (prod_nonneg fun j _ => sum_nonneg fun _ _ => norm_nonneg _) h0
    _ = Cf ^ 5 * ∏ j, 𝒮.A j := by ring

/-- The size of the frequencies of a role. -/
theorem nf_bd {r e e' N₀ Cf E₀ : ℝ} (HF : 𝒻.Ok 𝒢 e N₀ Cf) (HS : 𝒮.Ok 𝒢 r e' E₀) (hN : 0 ≤ N₀) (hE : 0 ≤ E₀) {j : Fin 4}
    {o : Option ((Fin d → ℤ) × Fin d')} (ho : o ∈ (𝒮.pol 𝒢 𝒻 l).S j) (i : Fin d) :
    |((𝒮.nf 𝒢 j o i : ℤ) : ℝ)| ≤ 𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + E₀ := by
  have h0 : (0 : ℝ) ≤ 𝒢.Q0 * 6 ^ 𝒮.hh := by positivity
  by_cases hj : j ∈ 𝒮.co
  · have e1 : (𝒮.pol 𝒢 𝒻 l).S j = (𝒻.cS j ×ˢ 𝒮.M j).map Function.Embedding.some := if_pos hj
    rw [e1] at ho
    obtain ⟨p, hp, rfl⟩ := mem_map.1 ho
    obtain ⟨p1, p2⟩ := mem_product.1 hp
    show |(((𝒢.Q0 * 6 ^ 𝒮.hh : ℤ) * p.1 i - 𝒮.n j p.2 i : ℤ) : ℝ)| ≤ _
    push_cast
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg h0]
    exact add_le_add (mul_le_mul_of_nonneg_left (HF.cf j p.1 p1 i) h0) (HS.bd j hj p.2 p2 i)
  · have e1 : (𝒮.pol 𝒢 𝒻 l).S j = {none} := if_neg hj
    rw [e1] at ho
    rw [mem_singleton.1 ho]
    show |((0 : ℤ) : ℝ)| ≤ _
    rw [Int.cast_zero, abs_zero]
    exact add_nonneg (mul_nonneg h0 hN) hE

/-- **All frequencies of the product lie in the box** `B_h`. -/
theorem pol_box {r e e' N₀ Cf E₀ B X : ℝ} (HG : 𝒢.Ok X) (HF : 𝒻.Ok 𝒢 e N₀ Cf) (HS : 𝒮.Ok 𝒢 r e' E₀) (hN : 0 ≤ N₀)
    (hE : 0 ≤ E₀) (hB : 16 * (𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + E₀) ≤ B) : (𝒮.pol 𝒢 𝒻 l).Box (sl4 l) B := by
  have hQ : (1 : ℝ) ≤ 𝒢.Q0 := by exact_mod_cast HG.Q1
  have h6 : (0 : ℝ) ≤ 6 ^ 𝒮.hh := by positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 𝒢.Q0 * 6 ^ 𝒮.hh * N₀ + E₀ := ⟨_, rfl⟩
  have hL : 6 ^ 𝒮.hh * N₀ ≤ G := by
    rw [hG]
    have h1 : 1 * (6 ^ 𝒮.hh * N₀) ≤ 𝒢.Q0 * (6 ^ 𝒮.hh * N₀) := mul_le_mul_of_nonneg_right hQ (mul_nonneg h6 hN)
    linarith
  have hG0 : 0 ≤ G := (mul_nonneg h6 hN).trans hL
  rw [← hG] at hB
  have hl0 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
  have hl3 : (l.val : ℝ) ≤ 3 := by
    have : l.val ≤ 3 := Nat.lt_succ_iff.1 l.isLt
    exact_mod_cast this
  intro a ha
  obtain ⟨ha1, ha2⟩ := mem_product.1 ha
  have ha3 := Fintype.mem_piFinset.1 ha2
  have hr1 : ∀ i, |((a.1 i : ℤ) : ℝ)| ≤ N₀ := HF.rf a.1 ha1
  have hn : ∀ j i, |((𝒮.nf 𝒢 j (a.2 j) i : ℤ) : ℝ)| ≤ G := fun j i => by
    rw [hG]
    exact nf_bd HF HS hN hE (ha3 j) i
  constructor
  · intro i
    have e1 : (((𝒮.pol 𝒢 𝒻 l).NN a i : ℤ) : ℝ) =
        6 ^ 𝒮.hh * (a.1 (Sum.inl i) : ℝ) + ∑ j, ((𝒮.nf 𝒢 j (a.2 j) i : ℤ) : ℝ) := by
      unfold Pol.NN
      rw [Pi.add_apply, Finset.sum_apply, Int.cast_add, Int.cast_sum]
      have h3 : (((𝒮.pol 𝒢 𝒻 l).nr a.1 i : ℤ) : ℝ) = 6 ^ 𝒮.hh * (a.1 (Sum.inl i) : ℝ) := by
        show (((6 ^ 𝒮.hh : ℤ) * a.1 (Sum.inl i) : ℤ) : ℝ) = _
        push_cast <;> ring
      rw [h3]
      rfl
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have h1 : |6 ^ 𝒮.hh * (a.1 (Sum.inl i) : ℝ)| ≤ G := by
      rw [abs_mul, abs_of_nonneg h6]
      exact (mul_le_mul_of_nonneg_left (hr1 _) h6).trans hL
    have h2 : |∑ j, ((𝒮.nf 𝒢 j (a.2 j) i : ℤ) : ℝ)| ≤ 4 * G := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hn j i).trans (le_of_eq ?_))
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    linarith
  · intro i
    have e1 : (((𝒮.pol 𝒢 𝒻 l).MM (sl4 l) a i : ℤ) : ℝ) =
        6 ^ 𝒮.hh * ((a.1 (Sum.inr i) : ℝ) - (l.val : ℝ) * (a.1 (Sum.inl i) : ℝ)) +
          ∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * ((𝒮.nf 𝒢 j (a.2 j) i : ℤ) : ℝ) := by
      unfold Pol.MM
      rw [Pi.add_apply, Finset.sum_apply, Int.cast_add, Int.cast_sum]
      have h3 : (((𝒮.pol 𝒢 𝒻 l).mr a.1 i : ℤ) : ℝ) =
          6 ^ 𝒮.hh * ((a.1 (Sum.inr i) : ℝ) - (l.val : ℝ) * (a.1 (Sum.inl i) : ℝ)) := by
        show (((6 ^ 𝒮.hh : ℤ) * (a.1 (Sum.inr i) - (l.val : ℤ) * a.1 (Sum.inl i)) : ℤ) : ℝ) = _
        push_cast <;> ring
      have h4 : ∀ j : Fin 4, (((sl4 l j • (𝒮.pol 𝒢 𝒻 l).n j (a.2 j)) i : ℤ) : ℝ) =
          ((j.val : ℝ) - (l.val : ℝ)) * ((𝒮.nf 𝒢 j (a.2 j) i : ℤ) : ℝ) := by
        intro j
        rw [Pi.smul_apply, smul_eq_mul]
        show ((((j.val : ℤ) - (l.val : ℤ)) * 𝒮.nf 𝒢 j (a.2 j) i : ℤ) : ℝ) = _
        push_cast <;> ring
      rw [h3, sum_congr rfl fun j _ => h4 j]
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have h1 : |6 ^ 𝒮.hh * ((a.1 (Sum.inr i) : ℝ) - (l.val : ℝ) * (a.1 (Sum.inl i) : ℝ))| ≤ 4 * G := by
      rw [abs_mul, abs_of_nonneg h6]
      have h3 : |(a.1 (Sum.inr i) : ℝ) - (l.val : ℝ) * (a.1 (Sum.inl i) : ℝ)| ≤ 4 * N₀ := by
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_nonneg hl0]
        have h4 : (l.val : ℝ) * |(a.1 (Sum.inl i) : ℝ)| ≤ 3 * N₀ :=
          mul_le_mul hl3 (hr1 _) (abs_nonneg _) (by norm_num)
        linarith [hr1 (Sum.inr i)]
      calc 6 ^ 𝒮.hh * |(a.1 (Sum.inr i) : ℝ) - (l.val : ℝ) * (a.1 (Sum.inl i) : ℝ)| ≤ 6 ^ 𝒮.hh * (4 * N₀) :=
            mul_le_mul_of_nonneg_left h3 h6
        _ = 4 * (6 ^ 𝒮.hh * N₀) := by ring
        _ ≤ 4 * G := by linarith
    have h2 : |∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * ((𝒮.nf 𝒢 j (a.2 j) i : ℤ) : ℝ)| ≤ 12 * G := by
      have h3 : ∀ j ∈ (univ : Finset (Fin 4)), |((j.val : ℝ) - (l.val : ℝ)) * ((𝒮.nf 𝒢 j (a.2 j) i : ℤ) : ℝ)| ≤ 3 * G := by
        intro j _
        have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
        have hj3 : (j.val : ℝ) ≤ 3 := by
          have : j.val ≤ 3 := Nat.lt_succ_iff.1 j.isLt
          exact_mod_cast this
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (hn j i) (abs_nonneg _) (by norm_num)
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h3).trans (le_of_eq ?_))
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    linarith

/-! ### Equation (29) for one role -/

/-- **The Taylor formula of one mode** at the point `x`. -/
theorem mode_err {r e E₀ : ℝ} (HS : 𝒮.Ok 𝒢 r e E₀) {j : Fin 4} (hj : j ∈ 𝒮.co) {m : Fin d'} (hm : m ∈ 𝒮.M j) {Y : ℝ}
    (hY : |Y| ≤ r) :
    ‖ep (𝒮.φ j m (𝒮.x + Y)) - ep (𝒮.γ j * Y) *
      ep (𝒮.φ j m 𝒮.x + -(progressionShift (𝒮.n j m) (xiv 𝒢.ϑ 𝒮.hh) * Y))‖ ≤ e := by
  rw [← ep_add]
  refine (ep_lipschitz _ _).trans (le_trans ?_ (HS.wit j hj m hm))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨a, ha⟩ : ∃ a, a = 𝒮.slope j m * 𝒮.x + 𝒮.offset j m - 𝒮.γ j + progressionShift (𝒮.n j m) (xiv 𝒢.ϑ 𝒮.hh) := ⟨_, rfl⟩
  have e1 : 𝒮.φ j m (𝒮.x + Y) - (𝒮.γ j * Y + (𝒮.φ j m 𝒮.x + -(progressionShift (𝒮.n j m) (xiv 𝒢.ϑ 𝒮.hh) * Y))) =
      a * Y + 𝒮.slope j m / 2 * Y ^ 2 := by
    rw [ha]
    unfold Sel.φ
    ring
  rw [e1, ← ha]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg Y)]
  have h1 : Y ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs Y]
    exact pow_le_pow_left₀ (abs_nonneg _) hY 2
  exact add_le_add (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h1 (div_nonneg (abs_nonneg _) zero_le_two))

/-- The cut-off sum of a core role; one in a side role. -/
def Sel.u (𝒮 : Sel d d') (𝒢 : Gau d) (j : Fin 4) (y : ℝ) : ℂ :=
  if j ∈ 𝒮.co then ((𝒢.ζ j y : ℝ) : ℂ) * 𝒮.q j y else 1

theorem q_le (j : Fin 4) (y : ℝ) : ‖𝒮.q j y‖ ≤ ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖ := by
  unfold Sel.q
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun m _ => ?_))
  rw [norm_mul, ep_norm, mul_one]

theorem q'_le (j : Fin 4) (Y : ℝ) : ‖𝒮.q' 𝒢 j Y‖ ≤ ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖ := by
  unfold Sel.q'
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun m _ => ?_))
  rw [norm_mul, ep_norm, mul_one]

theorem ζ_norm (j : Fin 4) (y : ℝ) : ‖((𝒢.ζ j y : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact zt_abs _ _

theorem u_le (j : Fin 4) (y : ℝ) : ‖𝒮.u 𝒢 j y‖ ≤ 𝒮.A j := by
  unfold Sel.u Sel.A
  split_ifs with hj
  · rw [norm_mul]
    exact (mul_le_mul (ζ_norm j y) (q_le j y) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  · rw [norm_one]

/-- **Equation (29)**: the selected argument of a core role is `e(γ_j (y - x)) g_j(ξ (y - x))` up to a small multiple of its
absolute coefficient sum. -/
theorem role_approx {r e e' N₀ Cf E₀ X : ℝ} (HG : 𝒢.Ok X) (HF : 𝒻.Ok 𝒢 e N₀ Cf) (HS : 𝒮.Ok 𝒢 r e' E₀) {j : Fin 4}
    {Y : ℝ} (hY : |Y| ≤ r) (hγ : j ∉ 𝒮.co → 𝒮.γ j = 0) :
    ‖𝒮.u 𝒢 j (𝒮.x + Y) - ep (𝒮.γ j * Y) * (𝒮.pol 𝒢 𝒻 l).gl (xiv 𝒢.ϑ 𝒮.hh) j Y‖ ≤ (e + e') * 𝒮.A j := by
  have he' := HS.e0
  by_cases hj : j ∈ 𝒮.co
  · have hu : 𝒮.u 𝒢 j (𝒮.x + Y) = ((𝒢.ζ j (𝒮.x + Y) : ℝ) : ℂ) * 𝒮.q j (𝒮.x + Y) := if_pos hj
    have hA : 𝒮.A j = ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖ := if_pos hj
    have hA0 : 0 ≤ ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖ := sum_nonneg fun _ _ => norm_nonneg _
    rw [hu, hA, pol_gl HG hj]
    obtain ⟨F, hF⟩ : ∃ F, F = ∑ ν ∈ 𝒻.cS j, 𝒻.cb j ν * ep (∑ i, (ν i : ℝ) * (𝒢.z.θ i * (𝒮.x + Y))) := ⟨_, rfl⟩
    have h1 : ‖((𝒢.ζ j (𝒮.x + Y) : ℝ) : ℂ) - F‖ ≤ e := by
      rw [hF]
      exact HF.ca j fun i => 𝒢.z.θ i * (𝒮.x + Y)
    have h2 : ‖𝒮.q j (𝒮.x + Y) - ep (𝒮.γ j * Y) * 𝒮.q' 𝒢 j Y‖ ≤ e' * ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖ := by
      unfold Sel.q Sel.q'
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      have e1 : 𝒮.β j m * ep (𝒮.φ j m (𝒮.x + Y)) - ep (𝒮.γ j * Y) *
          (𝒮.β j m * ep (𝒮.φ j m 𝒮.x + -(progressionShift (𝒮.n j m) (xiv 𝒢.ϑ 𝒮.hh) * Y))) =
          (ep (𝒮.φ j m (𝒮.x + Y)) - ep (𝒮.γ j * Y) *
            ep (𝒮.φ j m 𝒮.x + -(progressionShift (𝒮.n j m) (xiv 𝒢.ϑ 𝒮.hh) * Y))) * 𝒮.β j m := by ring
      rw [e1, norm_mul]
      exact mul_le_mul_of_nonneg_right (mode_err HS hj hm hY) (norm_nonneg _)
    rw [← hF]
    have e2 : ((𝒢.ζ j (𝒮.x + Y) : ℝ) : ℂ) * 𝒮.q j (𝒮.x + Y) - ep (𝒮.γ j * Y) * (F * 𝒮.q' 𝒢 j Y) =
        ((𝒢.ζ j (𝒮.x + Y) : ℝ) : ℂ) * (𝒮.q j (𝒮.x + Y) - ep (𝒮.γ j * Y) * 𝒮.q' 𝒢 j Y) +
          (((𝒢.ζ j (𝒮.x + Y) : ℝ) : ℂ) - F) * (ep (𝒮.γ j * Y) * 𝒮.q' 𝒢 j Y) := by ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, ep_norm, one_mul]
    have h3 : ‖((𝒢.ζ j (𝒮.x + Y) : ℝ) : ℂ)‖ * ‖𝒮.q j (𝒮.x + Y) - ep (𝒮.γ j * Y) * 𝒮.q' 𝒢 j Y‖ ≤
        1 * (e' * ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖) := mul_le_mul (ζ_norm j _) h2 (norm_nonneg _) zero_le_one
    have h4 : ‖((𝒢.ζ j (𝒮.x + Y) : ℝ) : ℂ) - F‖ * ‖𝒮.q' 𝒢 j Y‖ ≤ e * ∑ m ∈ 𝒮.M j, ‖𝒮.β j m‖ :=
      mul_le_mul h1 (q'_le j Y) (norm_nonneg _) ((norm_nonneg _).trans h1)
    linarith
  · have hu : 𝒮.u 𝒢 j (𝒮.x + Y) = 1 := if_neg hj
    have hA : 𝒮.A j = 1 := if_neg hj
    have he : 0 ≤ e := (norm_nonneg _).trans (HF.ca j 0)
    rw [hu, hA, pol_gl_side hj, hγ hj, zero_mul, ep_zero, one_mul, sub_self, norm_zero, mul_one]
    linarith

/-! ### The product at a point -/

/-- The product of four approximations. -/
theorem prod_diff {u v : Fin 4 → ℂ} {A : Fin 4 → ℝ} {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hu : ∀ j, ‖u j‖ ≤ A j)
    (huv : ∀ j, ‖u j - v j‖ ≤ e * A j) :
    ‖∏ j, u j - ∏ j, v j‖ ≤ 15 * e * ∏ j, A j ∧ ‖∏ j, v j‖ ≤ 16 * ∏ j, A j := by
  have hA : ∀ j, 0 ≤ A j := fun j => (norm_nonneg _).trans (hu j)
  have hv : ∀ j, ‖v j‖ ≤ 2 * A j := by
    intro j
    have e1 : v j = u j - (u j - v j) := (sub_sub_cancel _ _).symm
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have h1 : e * A j ≤ 1 * A j := mul_le_mul_of_nonneg_right he1 (hA j)
    linarith [hu j, huv j]
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]
  have a0 := hA 0
  have a1 := hA 1
  have a2 := hA 2
  have a3 := hA 3
  constructor
  · have e1 : u 0 * u 1 * u 2 * u 3 - v 0 * v 1 * v 2 * v 3 =
        (u 0 - v 0) * u 1 * u 2 * u 3 + v 0 * (u 1 - v 1) * u 2 * u 3 + v 0 * v 1 * (u 2 - v 2) * u 3 +
          v 0 * v 1 * v 2 * (u 3 - v 3) := by ring
    have m4 : ∀ {a b c d : ℂ} {x y z w : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → ‖a‖ ≤ x → ‖b‖ ≤ y → ‖c‖ ≤ z → ‖d‖ ≤ w →
        ‖a * b * c * d‖ ≤ x * y * z * w := by
      intro a b c d x y z w hx hy hz h1 h2 h3 h4
      rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hx) h3 (norm_nonneg _) (mul_nonneg hx hy)) h4
        (norm_nonneg _) (mul_nonneg (mul_nonneg hx hy) hz)
    have b0 : 0 ≤ 2 * A 0 := by linarith
    have b1 : 0 ≤ 2 * A 1 := by linarith
    have b2 : 0 ≤ 2 * A 2 := by linarith
    have t0 := m4 (mul_nonneg he a0) a1 a2 (huv 0) (hu 1) (hu 2) (hu 3)
    have t1 := m4 b0 (mul_nonneg he a1) a2 (hv 0) (huv 1) (hu 2) (hu 3)
    have t2 := m4 b0 b1 (mul_nonneg he a2) (hv 0) (hv 1) (huv 2) (hu 3)
    have t3 := m4 b0 b1 b2 (hv 0) (hv 1) (hv 2) (huv 3)
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t0 t1)) t2)) t3).trans
      (le_of_eq ?_)
    ring
  · rw [norm_mul, norm_mul, norm_mul]
    calc ‖v 0‖ * ‖v 1‖ * ‖v 2‖ * ‖v 3‖ ≤ 2 * A 0 * (2 * A 1) * (2 * A 2) * (2 * A 3) :=
          mul_le_mul (mul_le_mul (mul_le_mul (hv 0) (hv 1) (norm_nonneg _) (by linarith)) (hv 2) (norm_nonneg _)
            (by positivity)) (hv 3) (norm_nonneg _) (by positivity)
      _ = 16 * (A 0 * A 1 * A 2 * A 3) := by ring

/-- The reference frequencies `Q` and `T_l`. -/
def Sel.Q (𝒮 : Sel d d') : ℝ := ∑ j, 𝒮.γ j

def Sel.T (𝒮 : Sel d d') (l : Fin 4) : ℝ := ∑ j : Fin 4, ((j.val : ℝ) - (l.val : ℝ)) * 𝒮.γ j

/-- **The product of the selected arguments at a point of the progression** anchored at `l`. -/
theorem point_approx {r e e' N₀ Cf E₀ X : ℝ} (HG : 𝒢.Ok X) (HF : 𝒻.Ok 𝒢 e N₀ Cf) (HS : 𝒮.Ok 𝒢 r e' E₀)
    (he1 : e + e' ≤ 1) (hγ : ∀ j, j ∉ 𝒮.co → 𝒮.γ j = 0) {Y t : ℝ}
    (hY : ∀ j : Fin 4, |Y + (sl4 l j : ℝ) * t| ≤ r) :
    ‖mulM 𝒢.δ 𝒢.c 𝒢.z.C 𝒢.ρ 𝒢.Q0 (Sum.elim (fun i => 𝒢.ϑ i * (𝒮.x + (Y - (l.val : ℝ) * t))) fun i => 𝒢.ϑ i * t) *
        ∏ j, 𝒮.u 𝒢 j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) -
      ep (𝒮.Q * Y) * ep (𝒮.T l * t) * ((𝒮.pol 𝒢 𝒻 l).RL (xiv 𝒢.ϑ 𝒮.hh) Y t *
        ∏ j, (𝒮.pol 𝒢 𝒻 l).gl (xiv 𝒢.ϑ 𝒮.hh) j (Y + (sl4 l j : ℝ) * t))‖ ≤ 31 * (e + e') * ∏ j, 𝒮.A j := by
  have he : 0 ≤ e := (norm_nonneg _).trans (HF.ca 0 0)
  have he' := HS.e0
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → ℂ, ∀ j, u j = 𝒮.u 𝒢 j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 4 → ℂ, ∀ j, v j = ep (𝒮.γ j * (Y + (sl4 l j : ℝ) * t)) *
      (𝒮.pol 𝒢 𝒻 l).gl (xiv 𝒢.ϑ 𝒮.hh) j (Y + (sl4 l j : ℝ) * t) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ j, ‖u j‖ ≤ 𝒮.A j := fun j => by
    rw [hu]
    exact u_le j _
  have h2 : ∀ j, ‖u j - v j‖ ≤ (e + e') * 𝒮.A j := fun j => by
    rw [hu, hv]
    exact role_approx HG HF HS (hY j) (hγ j)
  obtain ⟨p1, p2⟩ := prod_diff (by linarith) he1 h1 h2
  obtain ⟨mm, hmm⟩ : ∃ mm, mm = mulM 𝒢.δ 𝒢.c 𝒢.z.C 𝒢.ρ 𝒢.Q0
      (Sum.elim (fun i => 𝒢.ϑ i * (𝒮.x + (Y - (l.val : ℝ) * t))) fun i => 𝒢.ϑ i * t) := ⟨_, rfl⟩
  have h3 : ‖mm‖ ≤ 1 := by
    rw [hmm]
    exact mulM_le _ _ _ _ _ _
  have h4 : ‖mm - (𝒮.pol 𝒢 𝒻 l).RL (xiv 𝒢.ϑ 𝒮.hh) Y t‖ ≤ e := by
    rw [hmm, pol_rl]
    exact HF.ra _
  have e1 : ∏ j, 𝒮.u 𝒢 j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) = ∏ j, u j := prod_congr rfl fun j _ => (hu j).symm
  have e2 : ep (𝒮.Q * Y) * ep (𝒮.T l * t) * ((𝒮.pol 𝒢 𝒻 l).RL (xiv 𝒢.ϑ 𝒮.hh) Y t *
      ∏ j, (𝒮.pol 𝒢 𝒻 l).gl (xiv 𝒢.ϑ 𝒮.hh) j (Y + (sl4 l j : ℝ) * t)) =
      (𝒮.pol 𝒢 𝒻 l).RL (xiv 𝒢.ϑ 𝒮.hh) Y t * ∏ j, v j := by
    rw [prod_congr rfl fun j _ => hv j, prod_mul_distrib, ep_sum, ← ep_add]
    have e3 : ∑ j, 𝒮.γ j * (Y + (sl4 l j : ℝ) * t) = 𝒮.Q * Y + 𝒮.T l * t := by
      unfold Sel.Q Sel.T
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold sl4
      push_cast
      ring
    rw [e3]
    ring
  rw [← hmm, e1, e2]
  have e4 : mm * ∏ j, u j - (𝒮.pol 𝒢 𝒻 l).RL (xiv 𝒢.ϑ 𝒮.hh) Y t * ∏ j, v j =
      mm * (∏ j, u j - ∏ j, v j) + (mm - (𝒮.pol 𝒢 𝒻 l).RL (xiv 𝒢.ϑ 𝒮.hh) Y t) * ∏ j, v j := by ring
  rw [e4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hP : 0 ≤ ∏ j, 𝒮.A j := prod_nonneg fun j _ => 𝒮.A_nonneg j
  have q1 : ‖mm‖ * ‖∏ j, u j - ∏ j, v j‖ ≤ 1 * (15 * (e + e') * ∏ j, 𝒮.A j) :=
    mul_le_mul h3 p1 (norm_nonneg _) zero_le_one
  have q2 : ‖mm - (𝒮.pol 𝒢 𝒻 l).RL (xiv 𝒢.ϑ 𝒮.hh) Y t‖ * ‖∏ j, v j‖ ≤ e * (16 * ∏ j, 𝒮.A j) :=
    mul_le_mul h4 p2 (norm_nonneg _) he
  have q3 : 0 ≤ e' * ∏ j, 𝒮.A j := mul_nonneg he' hP
  calc _ ≤ 1 * (15 * (e + e') * ∏ j, 𝒮.A j) + e * (16 * ∏ j, 𝒮.A j) := add_le_add q1 q2
    _ ≤ 31 * (e + e') * ∏ j, 𝒮.A j := by linarith

end

end TrilinearHilbert.Manuscript.Freq

/-!
# The local forms with the arguments (29) (pp. 78-79)

* `cW_int` — the pairing of a normalized kernel with an integrable anchor argument and a continuous factor;
* `scale_form`, **`form_anchor`** — the local form in normalized coordinates anchored at the role `l`;
* `args_core`, `args_side` — the product of the physical arguments is the multiplier times the cut-off sums;
* **`form_gen`**, **`form_core`**, **`form_side`** — the local form with four, respectively three, selected core arguments
  is the form `frm`, respectively `frmS`, of `Sel.pol` up to a small multiple of the absolute coefficient sums;
* `ct_mean`, `zt_mean`, **`fresh_form`** — insertion of the fresh cutoff in the side role, divided by its mean.
-/

namespace TrilinearHilbert.Manuscript.Freq

open MeasureTheory Finset
open Chart Modes
open Weyl (ep_continuous)
open scoped Classical Real

noncomputable section

variable {d d' : ℕ} {L : ℕ} {D : ℝ} {W : ℝ → ℝ → ℂ}

/-! ### Integrability -/

/-- **The pairing converges absolutely.** -/
theorem cW_int (H : Ker' L D W) (hS : Supp4 W) (l : Fin 4) {η : ℝ → ℂ} (hη : Integrable η) {m : ℝ × ℝ → ℂ}
    (hm : Continuous m) : Integrable (fun p : ℝ × ℝ => W (p.2 - (l.val : ℝ) * p.1) p.1 * η p.2 * m p)
      ((volume : Measure ℝ).prod volume) := by
  have hc : Continuous fun p : ℝ × ℝ => W (p.2 - (l.val : ℝ) * p.1) p.1 * m p :=
    (H.cont.comp ((continuous_snd.sub (continuous_const.mul continuous_fst)).prodMk continuous_fst)).mul hm
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0)
    (Set.mk_mem_prod ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩))
  have hb : ∀ p : ℝ × ℝ, ‖W (p.2 - (l.val : ℝ) * p.1) p.1 * m p‖ ≤ C := by
    intro p
    by_cases h1 : 1 < |p.1|
    · rw [H.suppt _ _ h1, zero_mul, norm_zero]
      exact hC0
    · by_cases h2 : 1 < |p.2|
      · rw [hS l _ _ h2, zero_mul, norm_zero]
        exact hC0
      · exact hC p (Set.mk_mem_prod (abs_le.1 (not_lt.1 h1)) (abs_le.1 (not_lt.1 h2)))
  have hI : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun _ => (1 : ℂ)) (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have h1 := (hI.mul_prod hη).bdd_mul (c := C) hc.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
  show W (p.2 - (l.val : ℝ) * p.1) p.1 * m p * ((Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℂ)) p.1 * η p.2) =
    W (p.2 - (l.val : ℝ) * p.1) p.1 * η p.2 * m p
  by_cases h : p.1 ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem h]
    ring
  · rw [H.suppt _ _ (not_le.1 fun h' => h (abs_le.1 h')), zero_mul, zero_mul, zero_mul, zero_mul]

/-- The shear `(t, h) ↦ (t, h + l t)` preserves the measure. -/
theorem shear_pres (a : ℝ) : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + a * p.1))
    ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
  (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun t h => h + a * t)
    (measurable_snd.add (measurable_const.mul measurable_fst))
    (Filter.Eventually.of_forall fun t => (measurePreserving_add_right (volume : Measure ℝ) (a * t)).map_eq)

/-! ### Normalized coordinates -/

/-- **The local form in normalized coordinates** at a point `x`. -/
theorem scale_form {r : ℝ} (hr : 0 < r) (w : ℝ → ℝ → ℂ) (x : ℝ) (z : Fin 4 → ℝ → ℂ) :
    fourLinearLocalForm r w z = ∫ h, ∫ t, nW x r w h t * ∏ j, z j (x + r * h + (j.val : ℝ) * (r * t)) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℂ, ∀ X t, G X t = w X t * ∏ j, z j (progressionCoordinate X t j) := ⟨_, fun _ _ => rfl⟩
  have e0 : fourLinearLocalForm r w z = (r : ℂ)⁻¹ ^ 2 * ∫ X, ∫ t, G X t := by
    unfold fourLinearLocalForm
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (hG X t).symm)
  have hri : |r⁻¹| = r⁻¹ := abs_of_pos (inv_pos.2 hr)
  have h1 : ∀ X, ∫ t, G X (r * t) = ((r⁻¹ : ℝ) : ℂ) * ∫ t, G X t := by
    intro X
    rw [Measure.integral_comp_mul_left (fun t => G X t) r, hri, Complex.real_smul]
  have h2 : ∫ h, ∫ t, G (x + r * h) (r * t) = ((r⁻¹ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ∫ X, ∫ t, G X t) := by
    have e1 : ∫ h, ∫ t, G (x + r * h) (r * t) = ∫ h, ((r⁻¹ : ℝ) : ℂ) * ∫ t, G (x + r * h) t :=
      integral_congr_ae (Filter.Eventually.of_forall fun h => h1 (x + r * h))
    rw [e1, Measure.integral_comp_mul_left (fun y => ((r⁻¹ : ℝ) : ℂ) * ∫ t, G (x + y) t) r, hri, Complex.real_smul,
      integral_const_mul]
    congr 2
    exact integral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun y => ∫ t, G y t) x
  have h3 : ∫ h, ∫ t, nW x r w h t * ∏ j, z j (x + r * h + (j.val : ℝ) * (r * t)) = ∫ h, ∫ t, G (x + r * h) (r * t) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show nW x r w h t * ∏ j, z j (x + r * h + (j.val : ℝ) * (r * t)) = G (x + r * h) (r * t)
    rw [hG]
    rfl
  rw [e0, h3, h2, Complex.ofReal_inv]
  ring

/-- **The local form in coordinates anchored at the role `l`.** -/
theorem form_anchor {r : ℝ} (hr : 0 < r) {w : ℝ → ℝ → ℂ} {x : ℝ} (H : Ker' L D (nW x r w)) (hS : Supp4 (nW x r w))
    (l : Fin 4) {z : Fin 4 → ℝ → ℂ} {η : ℝ → ℂ} (hη : Integrable η) {m : ℝ × ℝ → ℂ} (hm : Continuous m)
    (hpt : ∀ t u, nW x r w (u - (l.val : ℝ) * t) t ≠ 0 →
      ∏ j, z j (x + (r * u + (sl4 l j : ℝ) * (r * t))) = η u * m (t, u)) :
    fourLinearLocalForm r w z = ∫ t, ∫ u, nW x r w (u - (l.val : ℝ) * t) t * η u * m (t, u) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ × ℝ → ℂ, ∀ p, E p = nW x r w (p.2 - (l.val : ℝ) * p.1) p.1 * η p.2 * m p := ⟨_, fun _ => rfl⟩
  have hEi : Integrable E ((volume : Measure ℝ).prod volume) :=
    (cW_int H hS l hη hm).congr (Filter.Eventually.of_forall fun p => (hE p).symm)
  -- the integrand in the original coordinates
  have hpt' : ∀ t h, nW x r w h t * ∏ j, z j (x + r * h + (j.val : ℝ) * (r * t)) = E (t, h + (l.val : ℝ) * t) := by
    intro t h
    have e1 : h + (l.val : ℝ) * t - (l.val : ℝ) * t = h := add_sub_cancel_right _ _
    rw [hE]
    show _ = nW x r w (h + (l.val : ℝ) * t - (l.val : ℝ) * t) t * η (h + (l.val : ℝ) * t) * m (t, h + (l.val : ℝ) * t)
    rw [e1]
    by_cases h0 : nW x r w h t = 0
    · rw [h0, zero_mul, zero_mul, zero_mul]
    · have h1 := hpt t (h + (l.val : ℝ) * t) (by rw [e1]; exact h0)
      rw [mul_assoc, ← h1]
      refine congrArg (fun y => nW x r w h t * y) (prod_congr rfl fun j _ => ?_)
      refine congrArg (z j) ?_
      unfold sl4
      push_cast
      ring
  have hint : Integrable (fun p : ℝ × ℝ => nW x r w p.2 p.1 * ∏ j, z j (x + r * p.2 + (j.val : ℝ) * (r * p.1)))
      ((volume : Measure ℝ).prod volume) := by
    refine ((shear_pres (l.val : ℝ)).integrable_comp_of_integrable hEi).congr (Filter.Eventually.of_forall fun p => ?_)
    exact (hpt' p.1 p.2).symm
  rw [scale_form hr w x z]
  have hsw : ∫ h, ∫ t, nW x r w h t * ∏ j, z j (x + r * h + (j.val : ℝ) * (r * t)) =
      ∫ t, ∫ h, nW x r w h t * ∏ j, z j (x + r * h + (j.val : ℝ) * (r * t)) :=
    (integral_integral_swap (f := fun t h => nW x r w h t * ∏ j, z j (x + r * h + (j.val : ℝ) * (r * t))) hint).symm
  rw [hsw]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show ∫ h, nW x r w h t * ∏ j, z j (x + r * h + (j.val : ℝ) * (r * t)) =
    ∫ u, nW x r w (u - (l.val : ℝ) * t) t * η u * m (t, u)
  have e2 : ∫ h, nW x r w h t * ∏ j, z j (x + r * h + (j.val : ℝ) * (r * t)) =
      ∫ h, E (t, h + (l.val : ℝ) * t) :=
    integral_congr_ae (Filter.Eventually.of_forall fun h => hpt' t h)
  rw [e2, integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun u => E (t, u)) ((l.val : ℝ) * t)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => hE (t, u))

/-! ### The physical arguments -/

variable {𝒮 : Sel d d'} {𝒢 : Gau d} {𝒻 : Fou d}

/-- The physical argument of a core role: the selected sum of the atoms. -/
def Sel.arg (𝒮 : Sel d d') (𝒢 : Gau d) (j : Fin 4) (y : ℝ) : ℂ :=
  ∑ m ∈ 𝒮.M j, 𝒮.β j m * atom (𝒢.ζ j) (𝒢.χ j) (𝒮.slope j m) (𝒮.offset j m) y

theorem arg_eq (j : Fin 4) (y : ℝ) : 𝒮.arg 𝒢 j y = ((𝒢.ζ j y : ℝ) : ℂ) * ep (𝒢.χ j y) * 𝒮.q j y := by
  unfold Sel.arg Sel.q
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  show 𝒮.β j m * (((𝒢.ζ j y : ℝ) : ℂ) * ep (𝒢.χ j y) * ep (𝒮.slope j m / 2 * y ^ 2 + 𝒮.offset j m * y)) =
    ((𝒢.ζ j y : ℝ) : ℂ) * ep (𝒢.χ j y) * (𝒮.β j m * ep (𝒮.slope j m / 2 * y ^ 2 + 𝒮.offset j m * y))
  ring

/-- The multiplier in the coordinates of the anchor `l`. -/
def mAt (𝒢 : Gau d) (x : ℝ) (l : Fin 4) (Y t : ℝ) : ℂ :=
  mulM 𝒢.δ 𝒢.c 𝒢.z.C 𝒢.ρ 𝒢.Q0 (Sum.elim (fun i => 𝒢.ϑ i * (x + (Y - (l.val : ℝ) * t))) fun i => 𝒢.ϑ i * t)

/-- The four branch phases on the supports of the cutoffs. -/
theorem phases {X : ℝ} (HG : 𝒢.Ok X) (l : Fin 4) (x Y t : ℝ) :
    ∏ j, ((𝒢.ζ j (x + (Y + (sl4 l j : ℝ) * t)) : ℝ) : ℂ) * ep (𝒢.χ j (x + (Y + (sl4 l j : ℝ) * t))) =
      mAt 𝒢 x l Y t * ∏ j, ((𝒢.ζ j (x + (Y + (sl4 l j : ℝ) * t)) : ℝ) : ℂ) := by
  have h1 := gauge_prod HG.mom HG.δ0 𝒢.z 𝒢.ρ HG.hϑ (x + (Y - (l.val : ℝ) * t)) t
  have e : ∀ j : Fin 4, x + (Y - (l.val : ℝ) * t) + (j.val : ℝ) * t = x + (Y + (sl4 l j : ℝ) * t) := by
    intro j
    unfold sl4
    push_cast
    ring
  have h2 : ∀ j : Fin 4, ((zt 𝒢.δ (𝒢.ρ j) (fun i => 𝒢.z.θ i * (x + (Y - (l.val : ℝ) * t) + (j.val : ℝ) * t)) : ℝ) : ℂ) *
      ep ((𝒢.c j : ℝ) * gaugeP 𝒢.z (𝒢.ρ j) (x + (Y - (l.val : ℝ) * t) + (j.val : ℝ) * t)) =
      ((𝒢.ζ j (x + (Y + (sl4 l j : ℝ) * t)) : ℝ) : ℂ) * ep (𝒢.χ j (x + (Y + (sl4 l j : ℝ) * t))) := by
    intro j
    rw [e j]
    rfl
  have h3 : ∀ j : Fin 4, ((zt 𝒢.δ (𝒢.ρ j) (fun i => 𝒢.z.θ i * (x + (Y - (l.val : ℝ) * t) + (j.val : ℝ) * t)) : ℝ) : ℂ) =
      ((𝒢.ζ j (x + (Y + (sl4 l j : ℝ) * t)) : ℝ) : ℂ) := by
    intro j
    rw [e j]
    rfl
  rw [prod_congr rfl fun j _ => h2 j, prod_congr rfl fun j _ => h3 j] at h1
  exact h1

/-- **Four core roles.** -/
theorem args_core {X : ℝ} (HG : 𝒢.Ok X) (hco : 𝒮.co = univ) (l : Fin 4) (Y t : ℝ) :
    ∏ j, 𝒮.arg 𝒢 j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) =
      mAt 𝒢 𝒮.x l Y t * ∏ j, 𝒮.u 𝒢 j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) := by
  have hu : ∀ j y, 𝒮.u 𝒢 j y = ((𝒢.ζ j y : ℝ) : ℂ) * 𝒮.q j y := fun j y =>
    if_pos (by rw [hco]; exact mem_univ j)
  have h1 : ∏ j, 𝒮.arg 𝒢 j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) =
      (∏ j, ((𝒢.ζ j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) : ℝ) : ℂ) * ep (𝒢.χ j (𝒮.x + (Y + (sl4 l j : ℝ) * t)))) *
        ∏ j, 𝒮.q j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => arg_eq j (𝒮.x + (Y + (sl4 l j : ℝ) * t))
  have h2 : ∏ j, 𝒮.u 𝒢 j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) =
      (∏ j, ((𝒢.ζ j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) : ℝ) : ℂ)) * ∏ j, 𝒮.q j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => hu j (𝒮.x + (Y + (sl4 l j : ℝ) * t))
  rw [h1, h2, phases HG, mul_assoc]

/-- The side argument with the fresh cutoff and without its branch phase, `S' = ζ^{ρ_l} e(-c_l p_{ρ_l}) S`. -/
def Gau.S' (𝒢 : Gau d) (l : Fin 4) (Sd : ℝ → ℂ) (y : ℝ) : ℂ := ((𝒢.ζ l y : ℝ) : ℂ) * ep (-𝒢.χ l y) * Sd y

/-- **Three core roles and a side role** `l`. -/
theorem args_side {X : ℝ} (HG : 𝒢.Ok X) {l : Fin 4} (hco : 𝒮.co = univ.erase l) {z : Fin 4 → ℝ → ℂ} {Sd : ℝ → ℂ}
    (hz : ∀ j, j ≠ l → ∀ y, z j y = 𝒮.arg 𝒢 j y) (hzl : ∀ y, z l y = ((𝒢.ζ l y : ℝ) : ℂ) * Sd y) (Y t : ℝ) :
    ∏ j, z j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) =
      𝒢.S' l Sd (𝒮.x + Y) * (mAt 𝒢 𝒮.x l Y t * ∏ j, 𝒮.u 𝒢 j (𝒮.x + (Y + (sl4 l j : ℝ) * t))) := by
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → ℝ, ∀ j, y j = 𝒮.x + (Y + (sl4 l j : ℝ) * t) := ⟨_, fun _ => rfl⟩
  have hyl : y l = 𝒮.x + Y := by
    rw [hy, sl4_self, Int.cast_zero, zero_mul, add_zero]
  have hph := phases HG l 𝒮.x Y t
  have a1 : ∏ j, z j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) = z l (y l) * ∏ j ∈ univ.erase l, z j (y j) := by
    rw [mul_prod_erase univ (fun j => z j (y j)) (mem_univ l)]
    exact prod_congr rfl fun j _ => by rw [hy]
  have a2 : ∏ j ∈ univ.erase l, z j (y j) =
      (∏ j ∈ univ.erase l, ((𝒢.ζ j (y j) : ℝ) : ℂ) * ep (𝒢.χ j (y j))) * ∏ j ∈ univ.erase l, 𝒮.q j (y j) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j hj => by rw [hz j (ne_of_mem_erase hj), arg_eq]
  have a3 : ∏ j, 𝒮.u 𝒢 j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) =
      (∏ j ∈ univ.erase l, ((𝒢.ζ j (y j) : ℝ) : ℂ)) * ∏ j ∈ univ.erase l, 𝒮.q j (y j) := by
    have h0 : 𝒮.u 𝒢 l (y l) = 1 := if_neg (by rw [hco]; exact notMem_erase l univ)
    have h1 : ∏ j, 𝒮.u 𝒢 j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) = 𝒮.u 𝒢 l (y l) * ∏ j ∈ univ.erase l, 𝒮.u 𝒢 j (y j) := by
      rw [mul_prod_erase univ (fun j => 𝒮.u 𝒢 j (y j)) (mem_univ l)]
      exact prod_congr rfl fun j _ => by rw [hy]
    rw [h1, h0, one_mul, ← prod_mul_distrib]
    exact prod_congr rfl fun j hj => if_pos (by rw [hco]; exact hj)
  have a4 : (((𝒢.ζ l (y l) : ℝ) : ℂ) * ep (𝒢.χ l (y l))) *
      ∏ j ∈ univ.erase l, ((𝒢.ζ j (y j) : ℝ) : ℂ) * ep (𝒢.χ j (y j)) =
      mAt 𝒢 𝒮.x l Y t * (((𝒢.ζ l (y l) : ℝ) : ℂ) * ∏ j ∈ univ.erase l, ((𝒢.ζ j (y j) : ℝ) : ℂ)) := by
    rw [mul_prod_erase univ (fun j => ((𝒢.ζ j (y j) : ℝ) : ℂ) * ep (𝒢.χ j (y j))) (mem_univ l),
      mul_prod_erase univ (fun j => ((𝒢.ζ j (y j) : ℝ) : ℂ)) (mem_univ l)]
    have b1 : ∏ j, ((𝒢.ζ j (y j) : ℝ) : ℂ) * ep (𝒢.χ j (y j)) =
        ∏ j, ((𝒢.ζ j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) : ℝ) : ℂ) * ep (𝒢.χ j (𝒮.x + (Y + (sl4 l j : ℝ) * t))) :=
      prod_congr rfl fun j _ => by rw [hy]
    have b2 : ∏ j, ((𝒢.ζ j (y j) : ℝ) : ℂ) = ∏ j, ((𝒢.ζ j (𝒮.x + (Y + (sl4 l j : ℝ) * t)) : ℝ) : ℂ) :=
      prod_congr rfl fun j _ => by rw [hy]
    rw [b1, b2]
    exact hph
  have a5 : ep (-𝒢.χ l (y l)) * ep (𝒢.χ l (y l)) = 1 := by
    rw [← ep_add, neg_add_cancel, ep_zero]
  rw [a1, a2, a3, hzl, ← hyl]
  unfold Gau.S'
  linear_combination (ep (-𝒢.χ l (y l)) * Sd (y l) * ∏ j ∈ univ.erase l, 𝒮.q j (y j)) * a4 -
    (((𝒢.ζ l (y l) : ℝ) : ℂ) * Sd (y l) * (∏ j ∈ univ.erase l, ((𝒢.ζ j (y j) : ℝ) : ℂ) * ep (𝒢.χ j (y j))) *
      ∏ j ∈ univ.erase l, 𝒮.q j (y j)) * a5

/-! ### Continuity -/

theorem mAt_cont {X : ℝ} (HG : 𝒢.Ok X) (x : ℝ) (l : Fin 4) {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => mAt 𝒢 x l (f p) (g p) := by
  have h1 : Continuous (mulM 𝒢.δ 𝒢.c 𝒢.z.C 𝒢.ρ 𝒢.Q0) :=
    ((mulM_gev HG.mom (le_refl 5) HG.δ0 HG.δ1 HG.ρ01 HG.Q1 HG.X0 HG.C1).1 0).continuous
  refine h1.comp (continuous_pi fun s => ?_)
  rcases s with i | i
  · exact continuous_const.mul (continuous_const.add (hf.sub (continuous_const.mul hg)))
  · exact continuous_const.mul hg

theorem ζ_cont {X : ℝ} (HG : 𝒢.Ok X) (j : Fin 4) : Continuous fun y => ((𝒢.ζ j y : ℝ) : ℂ) := by
  have h1 : Continuous fun u : Fin d → ℝ => ((zt 𝒢.δ (𝒢.ρ j) u : ℝ) : ℂ) :=
    ((zt_gev (le_refl 5) HG.δ0 HG.δ1 (𝒢.ρ j)).1 0).continuous
  exact h1.comp (continuous_pi fun i => continuous_const.mul continuous_id)

theorem u_cont {X : ℝ} (HG : 𝒢.Ok X) (j : Fin 4) : Continuous fun y => 𝒮.u 𝒢 j y := by
  by_cases hj : j ∈ 𝒮.co
  · have e : (fun y => 𝒮.u 𝒢 j y) = fun y => ((𝒢.ζ j y : ℝ) : ℂ) * 𝒮.q j y := funext fun y => if_pos hj
    rw [e]
    refine (ζ_cont HG j).mul ?_
    unfold Sel.q Sel.φ
    exact continuous_finsetSum _ fun m _ => continuous_const.mul
      (ep_continuous.comp ((continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul continuous_id)))
  · have e : (fun y => 𝒮.u 𝒢 j y) = fun _ => (1 : ℂ) := funext fun y => if_neg hj
    rw [e]
    exact continuous_const

theorem pol_cont {Jt : Fin 4 → Type} {K : Type} (P : Pol d Jt K) (ξ : Fin d → ℝ) (r Q T : ℝ) (l : Fin 4) :
    Continuous fun p : ℝ × ℝ => (ep (r * Q * p.2) * ep (r * T * p.1)) *
      (P.RL ξ (r * p.2) (r * p.1) * ∏ j, P.gl ξ j (r * p.2 + (sl4 l j : ℝ) * (r * p.1))) := by
  have c1 : Continuous fun p : ℝ × ℝ => r * p.1 := continuous_const.mul continuous_fst
  have c2 : Continuous fun p : ℝ × ℝ => r * p.2 := continuous_const.mul continuous_snd
  refine ((ep_continuous.comp (continuous_const.mul continuous_snd)).mul
    (ep_continuous.comp (continuous_const.mul continuous_fst))).mul (Continuous.mul ?_ ?_)
  · unfold Pol.RL
    exact continuous_finsetSum _ fun a _ => continuous_const.mul
      ((ep_continuous.comp (continuous_const.mul c2)).mul (ep_continuous.comp (continuous_const.mul c1)))
  · refine continuous_finsetProd _ fun j _ => ?_
    unfold Pol.gl
    exact continuous_finsetSum _ fun a _ => continuous_const.mul
      (ep_continuous.comp (continuous_const.mul (c2.add (continuous_const.mul c1))))

/-! ### The local forms -/

/-- **The local form against the form of the polynomials**, for a general anchor argument `η`. -/
theorem form_gen {r e e' N₀ Cf E₀ X : ℝ} (HG : 𝒢.Ok X) (HF : 𝒻.Ok 𝒢 e N₀ Cf) (HS : 𝒮.Ok 𝒢 r e' E₀) (he1 : e + e' ≤ 1)
    (hγ : ∀ j, j ∉ 𝒮.co → 𝒮.γ j = 0) {w : ℝ → ℝ → ℂ} (H : Ker' L D (nW 𝒮.x r w)) (hS : Supp4 (nW 𝒮.x r w)) (l : Fin 4)
    {z : Fin 4 → ℝ → ℂ} {η : ℝ → ℂ} (hη : Integrable η)
    (hpt : ∀ t u, nW 𝒮.x r w (u - (l.val : ℝ) * t) t ≠ 0 → ∏ j, z j (𝒮.x + (r * u + (sl4 l j : ℝ) * (r * t))) =
      η u * (mAt 𝒢 𝒮.x l (r * u) (r * t) * ∏ j, 𝒮.u 𝒢 j (𝒮.x + (r * u + (sl4 l j : ℝ) * (r * t))))) :
    ‖fourLinearLocalForm r w z - frmS (𝒮.pol 𝒢 𝒻 l) (nW 𝒮.x r w) (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T l) l η‖ ≤
      62 * D * (e + e') * (∏ j, 𝒮.A j) * ∫ u in Set.Icc (-1 : ℝ) 1, ‖η u‖ := by
  have hr := HS.r0
  have he : 0 ≤ e := (norm_nonneg _).trans (HF.ca 0 0)
  have he' := HS.e0
  have c1 : Continuous fun p : ℝ × ℝ => r * p.1 := continuous_const.mul continuous_fst
  have c2 : Continuous fun p : ℝ × ℝ => r * p.2 := continuous_const.mul continuous_snd
  obtain ⟨m, hm⟩ : ∃ m : ℝ × ℝ → ℂ, ∀ p, m p = mAt 𝒢 𝒮.x l (r * p.2) (r * p.1) *
      ∏ j, 𝒮.u 𝒢 j (𝒮.x + (r * p.2 + (sl4 l j : ℝ) * (r * p.1))) := ⟨_, fun _ => rfl⟩
  have hmc : Continuous m := by
    rw [funext hm]
    exact (mAt_cont HG 𝒮.x l c2 c1).mul (continuous_finsetProd _ fun j _ =>
      (u_cont HG j).comp (continuous_const.add (c2.add (continuous_const.mul c1))))
  obtain ⟨n, hn⟩ : ∃ n : ℝ × ℝ → ℂ, ∀ p, n p = (ep (r * 𝒮.Q * p.2) * ep (r * 𝒮.T l * p.1)) *
      ((𝒮.pol 𝒢 𝒻 l).RL (xiv 𝒢.ϑ 𝒮.hh) (r * p.2) (r * p.1) *
        ∏ j, (𝒮.pol 𝒢 𝒻 l).gl (xiv 𝒢.ϑ 𝒮.hh) j (r * p.2 + (sl4 l j : ℝ) * (r * p.1))) := ⟨_, fun _ => rfl⟩
  have hnc : Continuous n := by
    rw [funext hn]
    exact pol_cont _ _ _ _ _ l
  have e1 := form_anchor hr H hS l hη hmc fun t u h => by
    rw [hm]
    exact hpt t u h
  have e2 : frmS (𝒮.pol 𝒢 𝒻 l) (nW 𝒮.x r w) (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T l) l η =
      ∫ t, ∫ u, nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * n (t, u) := by
    unfold frmS
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show _ = nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * n (t, u)
    rw [hn]
  have i1 := cW_int H hS l hη hmc
  have i2 := cW_int H hS l hη hnc
  have e3 : ∫ t, ∫ u, (nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * m (t, u) -
      nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * n (t, u)) =
      (∫ t, ∫ u, nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * m (t, u)) -
        ∫ t, ∫ u, nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * n (t, u) := integral_integral_sub i1 i2
  rw [e1, e2, ← e3]
  -- off the support of the kernel the integrand vanishes
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ → ℂ, ∀ t u, g t u =
      if nW 𝒮.x r w (u - (l.val : ℝ) * t) t = 0 then 0 else m (t, u) - n (t, u) := ⟨_, fun _ _ => rfl⟩
  have e4 : ∫ t, ∫ u, (nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * m (t, u) -
      nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * n (t, u)) =
      ∫ t, ∫ u, nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * g t u := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * m (t, u) - nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * n (t, u) =
      nW 𝒮.x r w (u - (l.val : ℝ) * t) t * η u * g t u
    rw [hg]
    by_cases h0 : nW 𝒮.x r w (u - (l.val : ℝ) * t) t = 0
    · rw [h0]
      ring
    · rw [if_neg h0]
      ring
  have hP : 0 ≤ ∏ j, 𝒮.A j := prod_nonneg fun j _ => 𝒮.A_nonneg j
  have hB : 0 ≤ 31 * (e + e') * ∏ j, 𝒮.A j := mul_nonneg (by linarith) hP
  have hbd : ∀ t u, |t| ≤ 1 → |u| ≤ 1 → ‖g t u‖ ≤ 31 * (e + e') * ∏ j, 𝒮.A j := by
    intro t u _ _
    rw [hg]
    by_cases h0 : nW 𝒮.x r w (u - (l.val : ℝ) * t) t = 0
    · rw [if_pos h0, norm_zero]
      exact hB
    · rw [if_neg h0, hm, hn]
      have hY : ∀ j : Fin 4, |r * u + (sl4 l j : ℝ) * (r * t)| ≤ r := by
        intro j
        have h1 : |u + (sl4 l j : ℝ) * t| ≤ 1 := by
          by_contra h2
          have h3 := hS j (u + (sl4 l j : ℝ) * t) t (not_le.1 h2)
          have h4 : u + (sl4 l j : ℝ) * t - (j.val : ℝ) * t = u - (l.val : ℝ) * t := by
            unfold sl4
            push_cast
            ring
          rw [h4] at h3
          exact h0 h3
        have h5 : r * u + (sl4 l j : ℝ) * (r * t) = r * (u + (sl4 l j : ℝ) * t) := by ring
        rw [h5, abs_mul, abs_of_pos hr]
        calc r * |u + (sl4 l j : ℝ) * t| ≤ r * 1 := mul_le_mul_of_nonneg_left h1 hr.le
          _ = r := mul_one r
      have h6 := point_approx HG HF HS he1 hγ (l := l) hY
      have e5 : ep (r * 𝒮.Q * u) = ep (𝒮.Q * (r * u)) := congrArg ep (by ring)
      have e6 : ep (r * 𝒮.T l * t) = ep (𝒮.T l * (r * t)) := congrArg ep (by ring)
      show ‖mAt 𝒢 𝒮.x l (r * u) (r * t) * ∏ j, 𝒮.u 𝒢 j (𝒮.x + (r * u + (sl4 l j : ℝ) * (r * t))) -
        ep (r * 𝒮.Q * u) * ep (r * 𝒮.T l * t) * ((𝒮.pol 𝒢 𝒻 l).RL (xiv 𝒢.ϑ 𝒮.hh) (r * u) (r * t) *
          ∏ j, (𝒮.pol 𝒢 𝒻 l).gl (xiv 𝒢.ϑ 𝒮.hh) j (r * u + (sl4 l j : ℝ) * (r * t)))‖ ≤ _
      rw [e5, e6]
      exact h6
  have h7 := JJ_bd H hS l (hη.integrableOn (s := Set.Icc (-1 : ℝ) 1)) hB hbd
  refine le_trans (le_of_eq (congrArg norm e4)) (h7.trans (le_of_eq ?_))
  ring

/-- The constant anchor argument of four core roles. -/
def one01 : ℝ → ℂ := (Set.Icc (-1 : ℝ) 1).indicator fun _ => 1

theorem one01_int : Integrable one01 (volume : Measure ℝ) :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))

theorem one01_norm : ∫ u in Set.Icc (-1 : ℝ) 1, ‖one01 u‖ = 2 := by
  have h1 : ∫ u in Set.Icc (-1 : ℝ) 1, ‖one01 u‖ = ∫ _u in Set.Icc (-1 : ℝ) 1, (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    show ‖(Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℂ)) u‖ = 1
    rw [Set.indicator_of_mem hu, norm_one]
  rw [h1, setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  norm_num

/-- With the constant anchor argument `frmS` is `frm`. -/
theorem frm_eq {Jt : Fin 4 → Type} {K : Type} (P : Pol d Jt K) (H : Ker' L D W) (ξ : Fin d → ℝ) (r Q T : ℝ) :
    frmS P W ξ r Q T 0 one01 = frm P W ξ r Q T := by
  unfold frmS frm
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have e0 : (((0 : Fin 4).val : ℕ) : ℝ) = 0 := Nat.cast_zero
  have e1 : u - (((0 : Fin 4).val : ℕ) : ℝ) * t = u := by rw [e0, zero_mul, sub_zero]
  have e2 : W u t * one01 u = W u t := by
    by_cases h : u ∈ Set.Icc (-1 : ℝ) 1
    · have h1 : one01 u = 1 := Set.indicator_of_mem h _
      rw [h1, mul_one]
    · rw [H.supph u t (not_le.1 fun h' => h (abs_le.1 h')), zero_mul]
  have e3 : ∀ j : Fin 4, sl4 0 j = s0 j := fun j => by
    unfold sl4 s0
    show (j.val : ℤ) - ((0 : ℕ) : ℤ) = _
    rw [Nat.cast_zero, sub_zero]
  show W (u - (((0 : Fin 4).val : ℕ) : ℝ) * t) t * one01 u * ((ep (r * Q * u) * ep (r * T * t)) *
      (P.RL ξ (r * u) (r * t) * ∏ j, P.gl ξ j (r * u + (sl4 0 j : ℝ) * (r * t)))) =
    W u t * ((ep (r * Q * u) * ep (r * T * t)) *
      (P.RL ξ (r * u) (r * t) * ∏ j, P.gl ξ j (r * u + (s0 j : ℝ) * (r * t))))
  have e4 : ∏ j, P.gl ξ j (r * u + (sl4 0 j : ℝ) * (r * t)) = ∏ j, P.gl ξ j (r * u + (s0 j : ℝ) * (r * t)) :=
    prod_congr rfl fun j _ => by rw [e3 j]
  rw [e1, e2, e4]

/-- **Four core roles**: the local form of the selected arguments. -/
theorem form_core {r e e' N₀ Cf E₀ X : ℝ} (HG : 𝒢.Ok X) (HF : 𝒻.Ok 𝒢 e N₀ Cf) (HS : 𝒮.Ok 𝒢 r e' E₀) (he1 : e + e' ≤ 1)
    (hco : 𝒮.co = univ) {w : ℝ → ℝ → ℂ} (H : Ker' L D (nW 𝒮.x r w)) (hS : Supp4 (nW 𝒮.x r w)) :
    ‖fourLinearLocalForm r w (𝒮.arg 𝒢) - frm (𝒮.pol 𝒢 𝒻 0) (nW 𝒮.x r w) (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T 0)‖ ≤
      124 * D * (e + e') * ∏ j, 𝒮.A j := by
  have h1 := form_gen HG HF HS he1 (fun j hj => absurd (by rw [hco]; exact mem_univ j) hj) H hS 0 (z := 𝒮.arg 𝒢) one01_int
    fun t u hne => by
      have hu : u ∈ Set.Icc (-1 : ℝ) 1 := by
        by_contra h
        exact hne (hS 0 u t (not_le.1 fun h' => h (abs_le.1 h')))
      have h2 : one01 u = 1 := Set.indicator_of_mem hu _
      rw [h2, one_mul]
      exact args_core HG hco 0 (r * u) (r * t)
  rw [frm_eq _ H, one01_norm] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- The normalized side argument on the cell. -/
def Sel.sd (𝒮 : Sel d d') (𝒢 : Gau d) (r : ℝ) (l : Fin 4) (Sd : ℝ → ℂ) (u : ℝ) : ℂ := 𝒢.S' l Sd (𝒮.x + r * u)

/-- **Three core roles and a side role**: the local form of the selected arguments with the fresh cutoff. -/
theorem form_side {r e e' N₀ Cf E₀ X : ℝ} (HG : 𝒢.Ok X) (HF : 𝒻.Ok 𝒢 e N₀ Cf) (HS : 𝒮.Ok 𝒢 r e' E₀) (he1 : e + e' ≤ 1)
    {l : Fin 4} (hco : 𝒮.co = univ.erase l) (hγ : 𝒮.γ l = 0) {w : ℝ → ℝ → ℂ} (H : Ker' L D (nW 𝒮.x r w))
    (hS : Supp4 (nW 𝒮.x r w)) {z : Fin 4 → ℝ → ℂ} {Sd : ℝ → ℂ} (hz : ∀ j, j ≠ l → ∀ y, z j y = 𝒮.arg 𝒢 j y)
    (hzl : ∀ y, z l y = ((𝒢.ζ l y : ℝ) : ℂ) * Sd y) (hη : Integrable (𝒮.sd 𝒢 r l Sd)) :
    ‖fourLinearLocalForm r w z - frmS (𝒮.pol 𝒢 𝒻 l) (nW 𝒮.x r w) (xiv 𝒢.ϑ 𝒮.hh) r 𝒮.Q (𝒮.T l) l (𝒮.sd 𝒢 r l Sd)‖ ≤
      62 * D * (e + e') * (∏ j, 𝒮.A j) * ∫ u in Set.Icc (-1 : ℝ) 1, ‖𝒮.sd 𝒢 r l Sd u‖ := by
  refine form_gen HG HF HS he1 (fun j hj => ?_) H hS l hη fun t u _ => args_side HG hco hz hzl (r * u) (r * t)
  have h1 : j = l := by
    by_contra h
    exact hj (by rw [hco]; exact mem_erase.2 ⟨h, mem_univ j⟩)
  rw [h1, hγ]

/-! ### The fresh cutoff -/

/-- The mean of the one-dimensional cutoff. -/
def ctM (δ : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, ct δ s

/-- **The mean over the offset does not depend on the position.** -/
theorem ct_mean {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) : ∫ ρ in (0 : ℝ)..1, ct δ (Int.fract (u - ρ)) = ctM δ := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ s, f s = ct δ (Int.fract s) := ⟨_, fun _ => rfl⟩
  have hper : Function.Periodic f 1 := fun s => by rw [hf, hf, Int.fract_add_one]
  have e1 : ∫ ρ in (0 : ℝ)..1, ct δ (Int.fract (u - ρ)) = ∫ ρ in (0 : ℝ)..1, f (u - ρ) := by
    refine congrArg (fun F : ℝ → ℝ => ∫ ρ in (0 : ℝ)..1, F ρ) (funext fun ρ => ?_)
    rw [hf]
  have e2 : ∫ x in (u - 1)..(u - 1 + 1), f x = ∫ x in (0 : ℝ)..(0 + 1), f x := hper.intervalIntegral_add_eq (u - 1) 0
  rw [sub_add_cancel, zero_add] at e2
  rw [e1, intervalIntegral.integral_comp_sub_left f u, sub_zero, e2]
  unfold ctM
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  show f s = ct δ s
  rw [hf]
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · rw [h1, Int.fract_one, ct_left hδ hδ.le, ct_right hδ (by linarith)]
  · rw [Int.fract_eq_self.2 ⟨hs.1, h1⟩]

theorem ctM_low {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : 1 - 4 * δ ≤ ctM δ := by
  unfold ctM
  have hc : Continuous (ct δ) := ct_cont
  have hi : ∀ a b : ℝ, IntervalIntegrable (ct δ) volume a b := fun a b => hc.intervalIntegrable a b
  have h1 : ∫ s in (2 * δ)..(1 - 2 * δ), ct δ s = 1 - 4 * δ := by
    have e : ∫ s in (2 * δ)..(1 - 2 * δ), ct δ s = ∫ _s in (2 * δ)..(1 - 2 * δ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact ct_one hδ hs.1 hs.2
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h2 : 0 ≤ ∫ s in (0 : ℝ)..(2 * δ), ct δ s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => ct_nonneg s
  have h3 : 0 ≤ ∫ s in (1 - 2 * δ)..1, ct δ s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => ct_nonneg s
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * δ)) (hi (2 * δ) (1 - 2 * δ))
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - 2 * δ)) (hi (1 - 2 * δ) 1)
  linarith

/-- The uniform distribution of an offset. -/
def ofs (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩

instance (d : ℕ) : IsProbabilityMeasure (ofs d) := by
  unfold ofs
  infer_instance

/-- **The mean of the branch cutoff** is the constant `ctM^d`. -/
theorem zt_mean {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (u : Fin d → ℝ) : ∫ ρ, zt δ ρ u ∂(ofs d) = ctM δ ^ d := by
  unfold ofs zt
  rw [integral_fintype_prod_eq_prod (fun (i : Fin d) (s : ℝ) => ct δ (Int.fract (u i - s)))]
  have h1 : ∀ i ∈ (univ : Finset (Fin d)), ∫ s, ct δ (Int.fract (u i - s)) ∂((volume : Measure ℝ).restrict (Set.Ioc 0 1)) =
      ctM δ := by
    intro i _
    rw [← ct_mean hδ hδ1 (u i), intervalIntegral.integral_of_le zero_le_one]
  rw [prod_congr rfl h1, prod_const, card_univ, Fintype.card_fin]

/-- **The mean is at least one half** when the branch cuts are thin. -/
theorem ctM_half {δ : ℝ} (hδ : 0 < δ) (hd : 8 * δ * d ≤ 1) (hδ1 : δ ≤ 1 / 4) : 1 / 2 ≤ ctM δ ^ d := by
  have h1 : (1 : ℝ) + (d : ℝ) * (-(4 * δ)) ≤ (1 + -(4 * δ)) ^ d := one_add_mul_le_pow (by linarith) d
  have h2 : (1 + -(4 * δ)) ^ d ≤ ctM δ ^ d :=
    pow_le_pow_left₀ (by linarith) (by linarith [ctM_low hδ hδ1]) d
  have h3 : (1 : ℝ) + (d : ℝ) * (-(4 * δ)) = 1 - 8 * δ * d / 2 := by ring
  rw [h3] at h1
  linarith

/-- Joint measurability of the cutoff. -/
theorem zt_meas {δ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Fin d → ℝ} (hY : ∀ i, Measurable fun p => Y p i) :
    Measurable fun q : (Fin d → ℝ) × Ω => ((zt δ q.1 (Y q.2) : ℝ) : ℂ) := by
  refine Complex.measurable_ofReal.comp ?_
  unfold zt
  refine Finset.measurable_fun_prod _ fun i _ => ct_cont.measurable.comp (measurable_fract.comp ?_)
  exact ((hY i).comp measurable_snd).sub ((measurable_pi_apply i).comp measurable_fst)

/-- **Insertion of the fresh cutoff.** -/
theorem fresh_avg {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {F : Ω → ℂ} (hF : Integrable F μ) {Y : Ω → Fin d → ℝ} (hY : ∀ i, Measurable fun p => Y p i) :
    ∫ ρ, ∫ p, ((zt δ ρ (Y p) : ℝ) : ℂ) * F p ∂μ ∂(ofs d) = ((ctM δ ^ d : ℝ) : ℂ) * ∫ p, F p ∂μ := by
  have hone : Integrable (fun _ : Fin d → ℝ => (1 : ℂ)) (ofs d) := integrable_const 1
  have h1 := (hone.mul_prod hF).bdd_mul (c := 1) (zt_meas (δ := δ) hY).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by
      rw [Complex.norm_real]
      exact zt_abs _ _)
  have h2 : Integrable (fun q : (Fin d → ℝ) × Ω => ((zt δ q.1 (Y q.2) : ℝ) : ℂ) * F q.2) ((ofs d).prod μ) :=
    h1.congr (Filter.Eventually.of_forall fun q => by
      show ((zt δ q.1 (Y q.2) : ℝ) : ℂ) * (1 * F q.2) = ((zt δ q.1 (Y q.2) : ℝ) : ℂ) * F q.2
      rw [one_mul])
  rw [integral_integral_swap (f := fun ρ p => ((zt δ ρ (Y p) : ℝ) : ℂ) * F p) h2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show ∫ ρ, ((zt δ ρ (Y p) : ℝ) : ℂ) * F p ∂(ofs d) = ((ctM δ ^ d : ℝ) : ℂ) * F p
  rw [integral_mul_const, integral_complex_ofReal, zt_mean hδ hδ1]

/-- **The local form is the average of the forms with the fresh cutoff in the role `l`**, divided by the mean. -/
theorem fresh_form {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (θ : Fin d → ℝ) {r : ℝ} {w : ℝ → ℝ → ℂ} {z : Fin 4 → ℝ → ℂ}
    (l : Fin 4) (hint : Integrable (fun p : ℝ × ℝ => w p.1 p.2 * ∏ j, z j (progressionCoordinate p.1 p.2 j))
      ((volume : Measure ℝ).prod volume)) :
    ∫ ρ, fourLinearLocalForm r w (Function.update z l fun y => ((zt δ ρ (fun i => θ i * y) : ℝ) : ℂ) * z l y) ∂(ofs d) =
      ((ctM δ ^ d : ℝ) : ℂ) * fourLinearLocalForm r w z := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℂ, ∀ p, F p = w p.1 p.2 * ∏ j, z j (progressionCoordinate p.1 p.2 j) := ⟨_, fun _ => rfl⟩
  have hFi : Integrable F ((volume : Measure ℝ).prod volume) := hint.congr (Filter.Eventually.of_forall fun p => (hF p).symm)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ × ℝ → Fin d → ℝ, ∀ p i, Y p i = θ i * progressionCoordinate p.1 p.2 l := ⟨_, fun _ _ => rfl⟩
  have hYm : ∀ i, Measurable fun p => Y p i := by
    intro i
    rw [funext fun p => hY p i]
    exact measurable_const.mul (measurable_fst.add (measurable_const.mul measurable_snd))
  have hpt : ∀ (ρ : Fin d → ℝ) (p : ℝ × ℝ), w p.1 p.2 * ∏ j, (Function.update z l fun y =>
      ((zt δ ρ (fun i => θ i * y) : ℝ) : ℂ) * z l y) j (progressionCoordinate p.1 p.2 j) = ((zt δ ρ (Y p) : ℝ) : ℂ) * F p := by
    intro ρ p
    have hYp : Y p = fun i => θ i * progressionCoordinate p.1 p.2 l := funext fun i => hY p i
    rw [hF, hYp, ← mul_prod_erase univ _ (mem_univ l),
      ← mul_prod_erase univ (fun j => z j (progressionCoordinate p.1 p.2 j)) (mem_univ l), Function.update_self]
    have h1 : ∏ j ∈ univ.erase l, (Function.update z l fun y =>
        ((zt δ ρ (fun i => θ i * y) : ℝ) : ℂ) * z l y) j (progressionCoordinate p.1 p.2 j) =
        ∏ j ∈ univ.erase l, z j (progressionCoordinate p.1 p.2 j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [h1]
    ring
  have hbi : ∀ ρ : Fin d → ℝ, Integrable (fun p => ((zt δ ρ (Y p) : ℝ) : ℂ) * F p) ((volume : Measure ℝ).prod volume) := by
    intro ρ
    have hm : Measurable fun p => ((zt δ ρ (Y p) : ℝ) : ℂ) := by
      have b := (zt_meas (δ := δ) hYm).comp (measurable_const.prodMk measurable_id : Measurable fun p : ℝ × ℝ => (ρ, p))
      exact b
    exact hFi.bdd_mul (c := 1) hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [Complex.norm_real]
      exact zt_abs _ _)
  have h1 : ∀ ρ : Fin d → ℝ, fourLinearLocalForm r w (Function.update z l fun y =>
      ((zt δ ρ (fun i => θ i * y) : ℝ) : ℂ) * z l y) =
      (r : ℂ)⁻¹ ^ 2 * ∫ p, ((zt δ ρ (Y p) : ℝ) : ℂ) * F p ∂((volume : Measure ℝ).prod volume) := by
    intro ρ
    unfold fourLinearLocalForm
    rw [integral_prod _ (hbi ρ)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => hpt ρ (x, t))
  have h2 : fourLinearLocalForm r w z = (r : ℂ)⁻¹ ^ 2 * ∫ p, F p ∂((volume : Measure ℝ).prod volume) := by
    unfold fourLinearLocalForm
    rw [integral_prod _ hFi]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (hF (x, t)).symm)
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_const_mul, fresh_avg hδ hδ1 hFi hYm, h2]
  ring

end

end TrilinearHilbert.Manuscript.Freq
