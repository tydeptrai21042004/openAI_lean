/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib
import TrilinearHilbert.Compat
import TrilinearHilbert.Section03.FiniteTools
import TrilinearHilbert.Section04.Charts
import TrilinearHilbert.Section05.Lemma5_3_Telescope
import TrilinearHilbert.Section10.ParameterOrder

/-!
# Lemma 9.1: counting blocks, covers and walks

## Contents

1. Core amplitude powers
2. Sparse density power
3. Lemma 9.1: pair-incidence mass bound
4. Progression data
5. Lemma 9.1, p. 83: numerical counting-block accounting
6. Greedy blocks
7. Lemma 9.1, p. 82: proper edge-coloring and four-step paths
8. Sparse neighborhood
9. Sparse colored walks
10. Colored progressions
11. Counting blocks
12. Difference packing
13. Sparse nonfuture
14. Future covers
15. Small growth
16. Slab separation
17. Sparse exponent
18. Sparse assembly
19. Grid approximation
20. Residual data
21. Range accounting
22. Finite neighborhoods
23. Sumset covers
24. Output geometry
25. Lemma 9.1: the separation of the ranges
26. Dense cover integration
27. Occurrence integration
28. Growth integration
29. Slab integration
30. Grid transport
31. Range integration
32. Grid closure
33. Grid difference covers
34. Translator selection
35. Global occurrences
-/

/-!
# Core amplitude powers

Proposition 9.3: exact amplitude exponents and their strictly negative
partial sums, with an explicit admissible interpolation parameter.

## Main declarations

* Results: `amplitude_exponents`.
-/

namespace TrilinearHilbert

theorem card_product' {A B : Type*} (s : Finset A) (t : Finset B) : (s.product t).card = s.card * t.card :=
  Finset.card_product s t

theorem amplitude_exponents (p0 θ : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1/4) :
    let p := 1-θ+θ*p0
    let e1 := p-2*(1-θ)
    let e2 := p-2*(1-θ)
    let e3 := p
    let e4 := p-4*θ*p0
    e1+e2+e3+e4=0 ∧ e1<0 ∧ e1+e2<0 ∧ e1+e2+e3<0 ∧ 2/3<p := by
  dsimp
  have hh : θ*p0 < θ := by nlinarith [mul_pos hθ (sub_pos.mpr hp1)]
  refine ⟨by ring, by linarith, by linarith, by linarith, ?_⟩
  nlinarith [mul_pos hθ hp0]

end TrilinearHilbert

/-!
# Sparse density power

Proposition 9.2, p.88: turn the low-density mass estimate (36) into
its powered sum, with a finite dyadic partition and a constant
independent of the number of scales.

## Main declarations

* Results: `positive_dyadic_cut`, `finite_density_cut`, `dyadic_band`, `density_to_power`, `scale_density_power`.
-/

namespace TrilinearHilbert

private theorem half_pow_le_one (n : ℕ) : (1/2:ℝ)^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

private theorem half_pow_antitone {m n : ℕ} (h : m ≤ n) :
    (1/2:ℝ)^n ≤ (1/2:ℝ)^m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right (by positivity) (half_pow_le_one k)

/-- A positive real value is above some dyadic threshold. -/
theorem positive_dyadic_cut (x : ℝ) (hx : 0 < x) :
    ∃ n : ℕ, (1/2:ℝ)^n < x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/x)
  have h2 : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast level_multiplicity n
  have hgt : 1/x < (2:ℝ)^n := by linarith
  have hp : 1 < (2:ℝ)^n*x := (div_lt_iff₀ hx).mp hgt
  refine ⟨n, ?_⟩
  rw [div_pow, one_pow]
  exact (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr (by linarith)

/-- A finite set of nonnegative densities has a uniform dyadic cutoff
for its positive members; zero members never need to be put in a bin. -/
theorem finite_density_cut {I : Type*} (s : Finset I) (x : I → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∃ N : ℕ, ∀ i ∈ s, x i = 0 ∨ (1/2:ℝ)^N < x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨N, hN⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    by_cases hz : x i = 0
    · refine ⟨N, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl hz
      · exact hN j hj
    · obtain ⟨n, hn⟩ := positive_dyadic_cut (x i)
          (lt_of_le_of_ne (hx i (Finset.mem_insert_self _ _)) (Ne.symm hz))
      refine ⟨max N n, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inr ((half_pow_antitone (le_max_right N n)).trans_lt hn)
      · rcases hN j hj with h | h
        · exact Or.inl h
        · exact Or.inr ((half_pow_antitone (le_max_left N n)).trans_lt h)

/-- Every positive density above the cutoff belongs to a dyadic band
(q^(j+1), q^j], including values exactly at an upper endpoint. -/
theorem dyadic_band (x : ℝ) (hx : x ≤ 1) (N : ℕ)
    (hcut : (1/2:ℝ)^N < x) :
    ∃ j : ℕ, j < N ∧ (1/2:ℝ)^(j+1) < x ∧ x ≤ (1/2:ℝ)^j := by
  induction N with
  | zero => simp at hcut; linarith
  | succ N ih =>
    by_cases h : (1/2:ℝ)^N < x
    · obtain ⟨j, hj, hlo, hhi⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
    · exact ⟨N, Nat.lt_succ_self _, hcut, le_of_not_gt h⟩

private theorem half_rpow_nat (a : ℝ) (n : ℕ) :
    ((1/2:ℝ)^n)^a = ((1/2:ℝ)^a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Real.mul_rpow (by positivity : 0 ≤ (1/2:ℝ)^n)
      (by norm_num : (0:ℝ) ≤ 1/2), ih, pow_succ]

private theorem geom_sum_mul (r : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, r^j)*(1-r) = 1-r^N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

/-- The complete powered conversion for finite normalized densities. The dyadic low-mass estimate is the only
density hypothesis. -/
theorem density_to_power {I : Type*} (s : Finset I) (x : I → ℝ)
    (p c K : ℝ) (hp : 0 < p) (hp1 : p < 1) (hc : 1-p < c)
    (hK : 0 ≤ K) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hmass : ∀ j : ℕ,
      (∑ i ∈ s.filter (fun i => x i ≤ (1/2:ℝ)^j), x i) ≤
        K*((1/2:ℝ)^c)^j) :
    let b := (1/2:ℝ)^(1-p)
    let r := (1/2:ℝ)^c/b
    (∑ i ∈ s, (x i)^p) ≤ K/(b*(1-r)) := by
  classical
  let b := (1/2:ℝ)^(1-p)
  let a := (1/2:ℝ)^c
  let r := a/b
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    dsimp [a,b]
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2)]
    apply Real.exp_lt_exp.mpr
    have hlog : Real.log (1/2:ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    first | exact mul_lt_mul_of_neg_left hc hlog | exact mul_lt_mul_of_neg_right hc hlog
  have hr : 0 ≤ r := div_nonneg ha.le hb.le
  have hr1 : r < 1 := (div_lt_iff₀ hb).mpr (by simpa using hab)
  obtain ⟨N, hN⟩ := finite_density_cut s x (fun i hi => (hx i hi).1)
  let band := fun j : ℕ => s.filter (fun i => (1/2:ℝ)^(j+1) < x i ∧ x i ≤ (1/2:ℝ)^j)
  have hband (j : ℕ) : (∑ i ∈ band j, (x i)^p) ≤ (K/b)*r^j := by
    have hpoint (i : I) (hi : i ∈ band j) : (x i)^p ≤ x i / b^(j+1) := by
      have hh := (Finset.mem_filter.mp hi).2.1
      have hpos : 0 < x i := (by positivity : 0 < (1/2:ℝ)^(j+1)).trans hh
      have hl : b^(j+1) ≤ (x i)^(1-p) := by
        dsimp [b]
        rw [← half_rpow_nat]
        exact Real.rpow_le_rpow (by positivity) hh.le (by linarith)
      apply (le_div_iff₀ (pow_pos hb _)).mpr
      calc
        _ ≤ (x i)^p * (x i)^(1-p) := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hpos.le _)
        _ = x i := by
          rw [← Real.rpow_add hpos]
          have h : p+(1-p)=1 := by ring
          rw [h, Real.rpow_one]
    have hmass' : (∑ i ∈ band j, x i) ≤ K*a^j := by
      apply le_trans _ (hmass j)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
          (Finset.mem_filter.mp hi).2.2⟩)
        (fun i hi _ => (hx i (Finset.mem_filter.mp hi).1).1)
    calc
      _ ≤ ∑ i ∈ band j, x i/b^(j+1) := Finset.sum_le_sum hpoint
      _ = (∑ i ∈ band j, x i)/b^(j+1) := by rw [Finset.sum_div]
      _ ≤ K*a^j/b^(j+1) := div_le_div_of_nonneg_right hmass' (pow_nonneg hb.le _)
      _ = (K/b)*r^j := by dsimp [r]; rw [div_pow, pow_succ]; field_simp [hb.ne', pow_ne_zero j hb.ne'] <;> ring
  have hcover (i : I) (hi : i ∈ s) : (x i)^p ≤
      ∑ j ∈ Finset.range N, if i ∈ band j then (x i)^p else 0 := by
    rcases hN i hi with hz | hcut
    · simp [hz, Real.zero_rpow hp.ne']
    · obtain ⟨j, hj, hlo, hhi⟩ := dyadic_band (x i) (hx i hi).2 N hcut
      have hjm : i ∈ band j := Finset.mem_filter.mpr ⟨hi, hlo, hhi⟩
      have hh := Finset.single_le_sum
        (f := fun j => if i ∈ band j then (x i)^p else 0)
        (fun k _ => by
          split_ifs
          · first | exact Real.rpow_nonneg (hx i hi).1 _ | exact Real.rpow_nonneg (hx i hi).1.le _
          · exact le_rfl) (Finset.mem_range.mpr hj)
      simpa only [if_pos hjm] using hh
  have hsum : (∑ i ∈ s, (x i)^p) ≤ ∑ j ∈ Finset.range N, (K/b)*r^j := by
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ Finset.range N, if i ∈ band j then (x i)^p else 0 :=
        Finset.sum_le_sum hcover
      _ = ∑ j ∈ Finset.range N, ∑ i ∈ band j, (x i)^p := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [band]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hband j)
  have hgeom : (∑ j ∈ Finset.range N, r^j) ≤ 1/(1-r) := by
    apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
    rw [geom_sum_mul]
    linarith [pow_nonneg hr N]
  change (∑ i ∈ s, (x i)^p) ≤ K/(b*(1-r))
  calc
    _ ≤ (K/b)*(∑ j ∈ Finset.range N, r^j) := by rwa [Finset.mul_sum]
    _ ≤ (K/b)*(1/(1-r)) := mul_le_mul_of_nonneg_left hgeom (div_nonneg hK hb.le)
    _ = _ := by field_simp [hb.ne', (sub_pos.mpr hr1).ne'] <;> ring

/-- Unnormalized scale-count version of (36) -> (34). This connects the
normalized density proof to N_s and M rather than asking the
caller to supply an already normalized hypothesis. -/
theorem scale_density_power {I : Type*} (s : Finset I) (N : I → ℝ)
    (M p c K : ℝ) (hM : 0 < M) (hp : 0 < p) (hp1 : p < 1) (hc : 1-p < c)
    (hK : 0 ≤ K) (hN : ∀ i ∈ s, 0 ≤ N i ∧ N i ≤ M^2)
    (hmass : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∑ i ∈ s.filter (fun i => N i ≤ δ*M^2), N i) ≤ K*δ^c*M^2) :
    (∑ i ∈ s, (N i)^p) ≤
      (M^2)^p * (K/((1/2:ℝ)^(1-p)*(1-(1/2:ℝ)^c/(1/2:ℝ)^(1-p)))) := by
  classical
  let x := fun i => N i/M^2
  have hM2 : 0 < M^2 := sq_pos_of_pos hM
  have hx (i : I) (hi : i ∈ s) : 0 ≤ x i ∧ x i ≤ 1 := by
    constructor
    · exact div_nonneg (hN i hi).1 hM2.le
    · exact (div_le_iff₀ hM2).mpr (by simpa using (hN i hi).2)
  have hmass' (j : ℕ) :
      (∑ i ∈ s.filter (fun i => x i ≤ (1/2:ℝ)^j), x i) ≤ K*((1/2:ℝ)^c)^j := by
    let δ := (1/2:ℝ)^j
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ1 : δ ≤ 1 := half_pow_le_one j
    have heq : s.filter (fun i => x i ≤ δ) = s.filter (fun i => N i ≤ δ*M^2) := by
      ext i
      simp [x, div_le_iff₀ hM2]
    change (∑ i ∈ s.filter (fun i => x i ≤ δ), N i/M^2) ≤ _
    rw [heq, ← Finset.sum_div, ← half_rpow_nat]
    apply (div_le_iff₀ hM2).mpr
    exact hmass δ hδ hδ1
  have h := density_to_power s x p c K hp hp1 hc hK hx hmass'
  calc
    _ = (M^2)^p*(∑ i ∈ s, (x i)^p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Real.mul_rpow hM2.le (hx i hi).1]
      have he : M^2*x i = N i := by dsimp [x]; field_simp [hM.ne']
      rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hM2.le _)

end TrilinearHilbert

/-!
# Lemma 9.1: pair-incidence mass bound

Formalizes the exact global mass estimate `sum_s N_s <= L M^2` used
before the greedy blocking step of the sparse-count proof (paper p. 83). It uses the hypothesis that any
ordered pair occurs in at most `L`
scale tests, with no restriction on the number of scales.

## Main declarations

* Results: `finite_incidence_mass_bound`, `ordered_pair_occurrences_le`, `retained_pair_occurrences_le`.
-/

namespace TrilinearHilbert

/-- Finite double-counting, with an arbitrary number of scales and
arbitrary nonnegative natural-number incidence multiplicities. -/
theorem finite_incidence_mass_bound
    {σ α : Type*} [Fintype σ] [Fintype α]
    (occ : σ → α → ℕ) (L : ℕ)
    (hper : ∀ x : α, (∑ s : σ, occ s x) ≤ L) :
    (∑ s : σ, ∑ x : α, occ s x) ≤ L * Fintype.card α := by
  calc
    (∑ s : σ, ∑ x : α, occ s x) =
        ∑ x : α, ∑ s : σ, occ s x := by rw [Finset.sum_comm]
    _ ≤ ∑ _x : α, L := by
      apply Finset.sum_le_sum
      intro x _
      exact hper x
    _ = L * Fintype.card α := by simp [mul_comm]

open Classical in
/-- A pair test for `M` labels in two distinct roles occurs in at most
`L` scales: all such pair incidences together have mass at most `L*M²`. This is the counting bound used at the
start of Lemma 9.1. -/
theorem ordered_pair_occurrences_le
    (S M L : ℕ) (selected : Fin S → Fin M → Fin M → Prop)
    (hper : ∀ a b : Fin M,
       (∑ s : Fin S, if selected s a b then (1 : ℕ) else 0) ≤ L) :
    (∑ s : Fin S, ∑ a : Fin M, ∑ b : Fin M,
       if selected s a b then (1 : ℕ) else 0) ≤ L * M * M := by
  classical
  calc
    (∑ s : Fin S, ∑ a : Fin M, ∑ b : Fin M,
       if selected s a b then (1 : ℕ) else 0) =
        ∑ a : Fin M, ∑ b : Fin M, ∑ s : Fin S,
          if selected s a b then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
    _ ≤ ∑ _a : Fin M, ∑ _b : Fin M, L := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        exact hper a b
    _ = L * M * M := by
        simp [mul_assoc, mul_comm, mul_left_comm]

open Classical in
/-- After discarding any set of scales, the same pair mass budget still
holds. This is the initial reduction to `N_s ≤ δ M²` in paper p. 83. -/
theorem retained_pair_occurrences_le
    (S M L : ℕ) (retained : Finset (Fin S))
    (selected : Fin S → Fin M → Fin M → Prop)
    (hper : ∀ a b : Fin M,
       (∑ s : Fin S, if selected s a b then (1 : ℕ) else 0) ≤ L) :
    (∑ s ∈ retained, ∑ a : Fin M, ∑ b : Fin M,
       if selected s a b then (1 : ℕ) else 0) ≤ L * M * M := by
  classical
  have hfull := ordered_pair_occurrences_le S M L selected hper
  have hmono :
      (∑ s ∈ retained, ∑ a : Fin M, ∑ b : Fin M,
         if selected s a b then (1 : ℕ) else 0) ≤
      (∑ s : Fin S, ∑ a : Fin M, ∑ b : Fin M,
         if selected s a b then (1 : ℕ) else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.subset_univ retained
    · intro s _ _
      exact Nat.zero_le _
  exact hmono.trans hfull

end TrilinearHilbert

/-!
# Progression data

Real-frequency finite data for Lemma 9.1 (pp.81–82). A tuple is encoded by four real coordinates, with the
non-core coordinate
fixed to zero. This is equivalent to tuples on the designated core roles.

## Main declarations

* Definitions: `ProgressionRole`, `ProgressionTuple`, `ProgressionFamily`, `ProgressionFamily.radius`, `ProgressionFamily.count`, `progressionShift` and others.
* Results: `pair_card`, `progression_pair_subset`, `scale_count`, `progression_total_mass`, `powered_count`.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

abbrev ProgressionRole := Fin 4
abbrev ProgressionTuple := ProgressionRole → ℝ

structure ProgressionFamily (d : ℕ) where
  core : Finset ProgressionRole
  labels : ProgressionRole → Finset ℝ
  scales : Finset ℤ
  tuples : ℤ → Finset ProgressionTuple
  zeta : Fin d → ℝ
  R0 : ℝ
  M : ℝ
  L : ℝ
  B : ℝ
  μ : ℝ
  ν : ℝ
  Q : ℝ
  Sig : ℝ
  sideBudget : ℤ → ℝ

noncomputable def ProgressionFamily.radius {d : ℕ} (D : ProgressionFamily d) (s : ℤ) : ℝ :=
  D.R0 * (2:ℝ)^s

def ProgressionFamily.count {d : ℕ} (D : ProgressionFamily d) (s : ℤ) : ℕ :=
  (D.tuples s).card

noncomputable def progressionShift {d : ℕ} (n : Fin d → ℤ) (ζ : Fin d → ℝ) : ℝ :=
  ∑ i, (n i:ℝ)*ζ i

def progressionShiftBound {d : ℕ} (n : Fin d → ℤ) (Q : ℝ) : Prop :=
  ∀ i, |(n i:ℝ)| ≤ Q

noncomputable def progressionPairSet {d : ℕ} (D : ProgressionFamily d)
    (i j : ProgressionRole) (s : ℤ) : Finset (ℝ × ℝ) := by
  classical
  exact (D.tuples s).image (fun a => (a i,a j))

noncomputable def pairOccurrences {d : ℕ} (D : ProgressionFamily d)
    (i j : ProgressionRole) (a b : ℝ) : Finset ℤ := by
  classical
  exact D.scales.filter (fun s => (a,b) ∈ progressionPairSet D i j s)

noncomputable def labelIncidence {d : ℕ} (D : ProgressionFamily d)
    (i : ProgressionRole) (a : ℝ) (s : ℤ) : ℕ := by
  classical
  exact ((D.tuples s).filter (fun t => t i = a)).card

/-- The numerical assumptions and all five hypotheses of Lemma 9.1,
with the reserve constant kept explicit. No arbitrary predicate stands
in for frequency separation or for the annular progression witnesses. -/
structure SparseHypotheses {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ) (gap : ℝ := 1000) : Prop where
  core_card : D.core.card = 3 ∨ D.core.card = 4
  radius_pos : 0 < D.R0
  M_ge : 1 ≤ D.M
  L_ge : 1 ≤ D.L
  B_ge : 1 ≤ D.B
  mu_pos : 0 < D.μ
  mu_le : D.μ ≤ 1
  nu_ge : 1 ≤ D.ν
  label_bound : ∀ i ∈ D.core, ((D.labels i).card:ℝ) ≤ D.M
  tuple_labels : ∀ s ∈ D.scales, ∀ a ∈ D.tuples s,
    (∀ i ∈ D.core, a i ∈ D.labels i) ∧ (∀ i ∉ D.core, a i = 0)
  pair_unique : ∀ i ∈ D.core, ∀ j ∈ D.core, i ≠ j →
    ∀ s ∈ D.scales, ∀ t ∈ D.scales,
      ∀ a ∈ D.tuples s, ∀ b ∈ D.tuples t,
        a i = b i → a j = b j → a = b
  pair_occurs : ∀ i ∈ D.core, ∀ j ∈ D.core, i ≠ j →
    ∀ a b, ((pairOccurrences D i j a b).card:ℝ) ≤ D.L
  side_nonneg : ∀ s ∈ D.scales, 0 ≤ D.sideBudget s
  side_sum : D.core.card = 3 → (∑ s ∈ D.scales, D.sideBudget s) ≤ D.M
  side_incidence : D.core.card = 3 → ∀ s ∈ D.scales, ∀ i ∈ D.core,
    ∀ a ∈ D.labels i, (labelIncidence D i a s:ℝ) ≤ D.sideBudget s
  separated : ∀ i ∈ D.core, ∀ s ∈ D.scales, ∀ t ∈ D.scales,
    ∀ a ∈ D.tuples s, ∀ b ∈ D.tuples t, a i ≠ b i →
      ∀ n : Fin d → ℤ, progressionShiftBound n D.Q →
        D.Sig * max (D.radius s) (D.radius t) < |a i-b i+progressionShift n D.zeta|
  annular : ∀ s ∈ D.scales, ∀ a ∈ D.tuples s,
    ∀ T : Finset ProgressionRole, T ⊆ D.core → T.card = 3 → ∀ l : ProgressionRole, l ∉ T →
      ∃ n : Fin d → ℤ, progressionShiftBound n D.B ∧
        D.μ * D.radius s ≤ |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i) + 36*progressionShift n D.zeta| ∧
        |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i) + 36*progressionShift n D.zeta| ≤ D.ν * D.radius s
  pure_shift_gap : ∀ s ∈ D.scales, (D.tuples s).Nonempty →
    ∀ n : Fin d → ℤ, progressionShiftBound n D.Q →
      ¬ (D.μ * D.radius s / gap ≤ |progressionShift n D.zeta| ∧
        |progressionShift n D.zeta| ≤ gap*D.ν*D.radius s)
  shift_reserve : Cres*((d:ℝ)+1)^2*D.B ≤ D.Q
  separation_reserve : Cres*((d:ℝ)+1)^2*D.ν ≤ D.Sig

noncomputable def sparseLogFactor {d : ℕ} (D : ProgressionFamily d) : ℝ :=
  1 + Real.log (2+((d:ℝ)+1)^2*D.ν/D.μ)/Real.log 2

/-- Exact quantitative conclusion targeted by the sparse-count proof. This definition deliberately has no proof
declaration claiming it holds. -/
noncomputable def SparseMassBound : Prop := by
  classical
  exact ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ (d : ℕ) (D : ProgressionFamily d),
    SparseHypotheses D Cres 1000 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∑ s ∈ D.scales.filter (fun s => (D.count s:ℝ) ≤ δ*D.M^2), (D.count s:ℝ)) ≤
        C*sparseLogFactor D*D.L^29*δ^(1/2080:ℝ)*D.M^2

theorem pair_card {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (i j : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (s : ℤ) (hs : s ∈ D.scales) :
    (progressionPairSet D i j s).card = D.count s := by
  classical
  unfold progressionPairSet ProgressionFamily.count
  apply Finset.card_image_iff.mpr
  intro a ha b hb hab
  exact H.pair_unique i hi j hj hij s hs s hs a ha b hb
    (congrArg Prod.fst hab) (congrArg Prod.snd hab)

theorem progression_pair_subset {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (i j : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (s : ℤ) (hs : s ∈ D.scales) :
    progressionPairSet D i j s ⊆ (D.labels i).product (D.labels j) := by
  classical
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (show x ∈ (D.tuples s).image (fun a => (a i,a j)) from hx)
  exact Finset.mem_product.mpr ⟨(H.tuple_labels s hs a ha).1 i hi,
    (H.tuple_labels s hs a ha).1 j hj⟩

/-- Pair determination yields the single-scale bound N_s ≤ M². -/
theorem scale_count {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (i j : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (s : ℤ) (hs : s ∈ D.scales) : (D.count s:ℝ) ≤ D.M^2 := by
  have hc := Finset.card_le_card (progression_pair_subset D Cres H i j hi hj s hs)
  rw [pair_card D Cres H i j hi hj hij s hs, card_product'] at hc
  have hc' : (D.count s:ℝ) ≤ ((D.labels i).card:ℝ)*((D.labels j).card:ℝ) := by exact_mod_cast hc
  calc
    _ ≤ _ := hc'
    _ ≤ D.M*D.M := mul_le_mul (H.label_bound i hi) (H.label_bound j hj) (by positivity) (by linarith [H.M_ge])
    _ = _ := by ring

/-- Count all tuple occurrences via pair images. -/
theorem progression_total_mass {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (i j : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) :
    (∑ s ∈ D.scales, (D.count s:ℝ)) ≤ D.L*D.M^2 := by
  classical
  let P := (D.labels i).product (D.labels j)
  have he (s : ℤ) (hs : s ∈ D.scales) : (D.count s:ℝ) =
      ∑ x ∈ P, if x ∈ progressionPairSet D i j s then (1:ℝ) else 0 := by
    rw [← pair_card D Cres H i j hi hj hij s hs, ← Finset.sum_filter]
    have hfilter : P.filter (fun x => x ∈ progressionPairSet D i j s) = progressionPairSet D i j s := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨progression_pair_subset D Cres H i j hi hj s hs h,h⟩⟩
    rw [hfilter]
    simp
  calc
    _ = ∑ s ∈ D.scales, ∑ x ∈ P, if x ∈ progressionPairSet D i j s then (1:ℝ) else 0 :=
      Finset.sum_congr rfl he
    _ = ∑ x ∈ P, ∑ s ∈ D.scales, if x ∈ progressionPairSet D i j s then (1:ℝ) else 0 := by rw [Finset.sum_comm]
    _ ≤ ∑ _x ∈ P, D.L := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_filter]
      rcases x with ⟨a,b⟩
      simpa [pairOccurrences] using H.pair_occurs i hi j hj hij a b
    _ = ((P.card:ℝ))*D.L := by simp [nsmul_eq_mul]
    _ ≤ D.M^2*D.L := by
      apply mul_le_mul_of_nonneg_right _ (by linarith [H.L_ge])
      dsimp [P]
      rw [show (D.labels i ×ˢ D.labels j).card = _ from card_product' _ _, Nat.cast_mul]
      simpa [pow_two] using mul_le_mul (H.label_bound i hi) (H.label_bound j hj)
        (by positivity : 0 ≤ ((D.labels j).card:ℝ)) (by linarith [H.M_ge] : 0 ≤ D.M)
    _ = _ := by ring

/-- Proposition 9.2's powered-count conversion for the tuple data. The density bound is explicitly an input from
the still-open Lemma 9.1. -/
theorem powered_count {d : ℕ} (D : ProgressionFamily d)
    (Cres C p : ℝ) (H : SparseHypotheses D Cres gap)
    (hC : 0 ≤ C) (hp : 0 < p) (hp1 : p < 1) (hgap : 1-p < (1/2080:ℝ))
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (hmass : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∑ s ∈ D.scales.filter (fun s => (D.count s:ℝ) ≤ δ*D.M^2), (D.count s:ℝ)) ≤
        C*sparseLogFactor D*D.L^29*δ^(1/2080:ℝ)*D.M^2) :
    (∑ s ∈ D.scales, (D.count s:ℝ)^p) ≤
      (D.M^2)^p * ((C*sparseLogFactor D*D.L^29)/
        ((1/2:ℝ)^(1-p)*(1-(1/2:ℝ)^(1/2080:ℝ)/(1/2:ℝ)^(1-p)))) := by
  have hM : 0 < D.M := by linarith [H.M_ge]
  have hL : 0 ≤ D.L := by linarith [H.L_ge]
  have hlog : 0 ≤ sparseLogFactor D := by
    unfold sparseLogFactor
    have hnu : 0 ≤ D.ν := by linarith [H.nu_ge]
    have harg : 1 ≤ 2+((d:ℝ)+1)^2*D.ν/D.μ := by
      have hq := div_nonneg (mul_nonneg (sq_nonneg ((d:ℝ)+1)) hnu) H.mu_pos.le
      linarith
    have hl := Real.log_nonneg harg
    have h2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
    linarith [div_nonneg hl h2]
  exact scale_density_power D.scales (fun s => (D.count s:ℝ)) D.M p
    (1/2080) (C*sparseLogFactor D*D.L^29) hM hp hp1 hgap
    (mul_nonneg (mul_nonneg hC hlog) (pow_nonneg hL 29))
    (fun s hs => ⟨by positivity, scale_count D Cres H i j hi hj hij s hs⟩)
    hmass

end TrilinearHilbert

/-!
# Lemma 9.1, p. 83: numerical counting-block accounting

The paper greedily groups scales of mass at most `δ*M²` into blocks
of mass at most `α*M²`. Every nonterminal block exceeds
`(α-δ)*M²` and the total mass is bounded by `L*M²`.

This module proves the resulting **conditional** numerical bound on
block count, independent of the number of original scales.

## Main declarations

* Results: `greedy_block_count_bound`, `half_density_block_count`.
-/

namespace TrilinearHilbert

/-- From a total mass budget and a positive lower mass on all but the
last block, derive a uniform upper bound on the number of blocks. The argument is deliberately elementary; the
hard part is producing
these hypotheses from the geometric scale decomposition. -/
theorem greedy_block_count_bound
    (blocks : ℕ) (α δ L M : ℝ)
    (hαδ : 0 < α - δ) (hM : 0 < M)
    (htotal : ((blocks : ℝ) - 1) * ((α - δ) * M ^ 2) < L * M ^ 2) :
    (blocks : ℝ) < 1 + L / (α - δ) := by
  have hsquare : 0 < M ^ 2 := sq_pos_of_pos hM
  have hweighted : (((blocks : ℝ) - 1) * (α - δ)) * M ^ 2 <
      L * M ^ 2 := by simpa only [mul_assoc] using htotal
  have hstep : ((blocks : ℝ) - 1) * (α - δ) < L :=
    lt_of_mul_lt_mul_right hweighted hsquare.le
  have hquot : (blocks : ℝ) - 1 < L / (α - δ) :=
    (lt_div_iff₀ hαδ).2 hstep
  linarith

/-- If every nonlast block has mass `> (α/2)*M²` and total mass is
at most `L*M²`, the number of blocks is bounded by `1+2L/α`. This is the simple numeric consequence used when
`δ ≤ α/2`. -/
theorem half_density_block_count
    (blocks : ℕ) (α L M : ℝ)
    (hα : 0 < α) (hM : 0 < M)
    (hbudget : ((blocks : ℝ) - 1) * (α * M ^ 2 / 2) < L * M ^ 2) :
    (blocks : ℝ) < 1 + 2 * L / α := by
  have hαhalf : 0 < α / 2 := by positivity
  have hsquare : 0 < M ^ 2 := sq_pos_of_pos hM
  have hweighted : (((blocks : ℝ) - 1) * (α / 2)) * M ^ 2 <
      L * M ^ 2 := by
    convert hbudget using 1 <;> ring
  have hstep : ((blocks : ℝ) - 1) * (α / 2) < L :=
    lt_of_mul_lt_mul_right hweighted hsquare.le
  have hquot : (blocks : ℝ) - 1 < L / (α / 2) :=
    (lt_div_iff₀ hαhalf).2 hstep
  have hEq : L / (α / 2) = 2 * L / α := by
    field_simp [ne_of_gt hα]
    <;> ring
  rw [hEq] at hquot
  linarith

end TrilinearHilbert

/-!
# Greedy blocks

The recursion processes the list right-to-left; reverse the input and each
output block and reverse the block order to obtain the left-to-right rule. All blocks except the first (the
unfinished block) exceed cap - δ.

## Main declarations

* Definitions: `greedyBlocks`.
* Results: `greedy_flatten`, `greedy_mass_bounds`.
-/

namespace TrilinearHilbert

noncomputable def greedyBlocks {S : Type*} (w : S → ℝ) (cap : ℝ) :
    List S → List (List S)
  | [] => []
  | x :: xs =>
    match greedyBlocks w cap xs with
    | [] => [[x]]
    | b :: bs => if w x + (b.map w).sum ≤ cap then (x :: b) :: bs
        else [x] :: b :: bs

/-- Every occurrence survives exactly once, in its original order. -/
theorem greedy_flatten {S : Type*} (w : S → ℝ) (cap : ℝ) (xs : List S) :
    (greedyBlocks w cap xs).flatten = xs := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [greedyBlocks]
    cases h : greedyBlocks w cap xs with
    | nil =>
      try rw [h] at ih
      simpa using congrArg (List.cons x) ih
    | cons b bs =>
      try rw [h] at ih
      dsimp only
      split_ifs <;> simpa using congrArg (List.cons x) ih

/-- Every block has mass at most cap, and every completed block has mass
strictly larger than cap - δ. The only possibly unfinished block is the
first one. This proves the hypotheses of the paper's block accounting. -/
theorem greedy_mass_bounds {S : Type*} (w : S → ℝ) (cap δ : ℝ)
    (hδ : δ ≤ cap) (xs : List S) (hw : ∀ x ∈ xs, w x ≤ δ) :
    (∀ b ∈ greedyBlocks w cap xs, (b.map w).sum ≤ cap) ∧
    (∀ b ∈ (greedyBlocks w cap xs).tail, cap-δ < (b.map w).sum) := by
  classical
  induction xs with
  | nil => simp [greedyBlocks]
  | cons x xs ih =>
    have hx := hw x (by simp)
    have ht := ih (fun y hy => hw y (by simp [hy]))
    simp only [greedyBlocks]
    cases h : greedyBlocks w cap xs with
    | nil =>
      constructor
      · intro b hb
        simp at hb
        subst b
        simpa using hx.trans hδ
      · simp
    | cons b bs =>
      try rw [h] at ht
      dsimp only
      split_ifs with hfit
      · constructor
        · intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · simpa using hfit
          · exact ht.1 a (by simp [ha])
        · simpa using ht.2
      · constructor
        · intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · simpa using hx.trans hδ
          · exact ht.1 a (List.mem_cons.mpr ha)
        · intro a ha
          change a ∈ b :: bs at ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · linarith
          · exact ht.2 a (by simpa using ha)

end TrilinearHilbert

/-!
# Lemma 9.1, p. 82: proper edge-coloring and four-step paths

The sparse-count argument uses that for a proper edge coloring, a path
with fixed starting vertex is uniquely determined by its ordered colors. The following theorem implements
precisely this statement for a length-4
path in an arbitrary bipartite graph; no uniformity, finiteness, or
additive-combinatorial estimates are assumed.

## Main declarations

* Definitions: `BipartiteProperColoring`.
* Results: `four_edge_colors_determine_path`.
-/

namespace TrilinearHilbert

/-- Properness of colors for the edges incident to each vertex. -/
structure BipartiteProperColoring (U V C : Type*) where
  adjacent : U → V → Prop
  color : U → V → C
  left_unique : ∀ (u : U) (v w : V),
      adjacent u v → adjacent u w → color u v = color u w → v = w
  right_unique : ∀ (v : V) (u w : U),
      adjacent u v → adjacent w v → color u v = color w v → u = w

/-- Distinct length-four paths from one fixed start must have distinct
ordered four-color sequences. Repeated vertices are allowed. -/
theorem four_edge_colors_determine_path
    {U V C : Type*} (G : BipartiteProperColoring U V C)
    (u₀ u₂ u₄ u₂' u₄' : U) (v₁ v₃ v₁' v₃' : V)
    (h01 : G.adjacent u₀ v₁)
    (h12 : G.adjacent u₂ v₁)
    (h23 : G.adjacent u₂ v₃)
    (h34 : G.adjacent u₄ v₃)
    (h01' : G.adjacent u₀ v₁')
    (h12' : G.adjacent u₂' v₁')
    (h23' : G.adjacent u₂' v₃')
    (h34' : G.adjacent u₄' v₃')
    (hc1 : G.color u₀ v₁ = G.color u₀ v₁')
    (hc2 : G.color u₂ v₁ = G.color u₂' v₁')
    (hc3 : G.color u₂ v₃ = G.color u₂' v₃')
    (hc4 : G.color u₄ v₃ = G.color u₄' v₃') :
    v₁ = v₁' ∧ u₂ = u₂' ∧ v₃ = v₃' ∧ u₄ = u₄' := by
  have hv1 : v₁ = v₁' := G.left_unique u₀ v₁ v₁' h01 h01' hc1
  rw [← hv1] at h12' hc2
  have hu2 : u₂ = u₂' := G.right_unique v₁ u₂ u₂' h12 h12' hc2
  rw [← hu2] at h23' hc3
  have hv3 : v₃ = v₃' := G.left_unique u₂ v₃ v₃' h23 h23' hc3
  rw [← hv3] at h34' hc4
  have hu4 : u₄ = u₄' := G.right_unique v₃ u₄ u₄' h34 h34' hc4
  exact ⟨hv1, hu2, hv3, hu4⟩

end TrilinearHilbert

/-!
# Sparse neighborhood

Lemma 9.1, pp. 82–83: dependent random choice on a finite bipartite
adjacency matrix, pruning, and the four-step walk count.

## Main declarations

* Definitions: `sparseNeighborhoodDegree`, `badAt`, `badPartners`, `sparseNeighborhoodPruned`, `sparseNeighborhoodAdj`.
* Results: `neighborhood_score`, `codegree_properties`, `pruned_card`, `pruned_walks`, `sparse_neighborhood_neighborhood`, `dense_graph_walks`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

noncomputable def sparseNeighborhoodDegree {U V : Type*} [Fintype U]
    (a : U → V → ℝ) (v : V) : ℝ := ∑ u, a u v

noncomputable def badAt {U V : Type*} [Fintype U] [Fintype V]
    (a : U → V → ℝ) (t : ℝ) (v : V) : ℝ := by
  classical
  exact ∑ u : U, ∑ w : U, if finiteCodegree a u w < t then a u v * a w v else 0

/-- The sum of bad-pair incidences over right vertices is bounded by the
codegree threshold times the number of ordered left pairs. -/
theorem bad_mass {U V : Type*} [Fintype U] [Fintype V]
    (a : U → V → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ v, badAt a t v) ≤ t*(Fintype.card U : ℝ)^2 := by
  classical
  unfold badAt
  calc
    _ = ∑ u : U, ∑ w : U, ∑ v : V,
        if finiteCodegree a u w < t then a u v*a w v else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_comm]
    _ ≤ ∑ _u : U, ∑ _w : U, t := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro w _
      by_cases h : finiteCodegree a u w < t
      · simp only [if_pos h]
        change finiteCodegree a u w ≤ t
        exact h.le
      · simp [h, ht]
    _ = _ := by simp; ring

/-- A concrete neighborhood score, derived from the edge mass
and bad codegrees; no assumed existence of a good neighborhood. -/
theorem neighborhood_score {U V : Type*} [Fintype U] [Fintype V]
    (a : U → V → ℝ) (M η : ℝ) (hM : 0 < M) (hη : 0 < η)
    (ha : ∀ u v, 0 ≤ a u v)
    (hU : (Fintype.card U : ℝ) ≤ M)
    (hV : (Fintype.card V : ℝ) ≤ 2*M)
    (hedge : η*M^2 ≤ ∑ v, sparseNeighborhoodDegree a v) :
    ∃ v : V, η^2*M^2/8 ≤
      (sparseNeighborhoodDegree a v)^2 - 100*badAt a (η^2*M/1600) v := by
  classical
  let t := η^2*M/1600
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let S : ℝ := ∑ v, (sparseNeighborhoodDegree a v)^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := finite_row_cauchy_schwarz (sparseNeighborhoodDegree a) (fun _ : V => (1:ℝ))
  have hcs' : (∑ v, sparseNeighborhoodDegree a v)^2 ≤ (Fintype.card V : ℝ)*S := by
    simpa [S, mul_comm] using hcs
  have he0 : 0 ≤ η*M^2 := by positivity
  have he2 : (η*M^2)^2 ≤ (∑ v, sparseNeighborhoodDegree a v)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hedge)
      (add_nonneg he0 (he0.trans hedge))]
  have hm : (η*M^2)^2 ≤ 2*M*S :=
    he2.trans (hcs'.trans (mul_le_mul_of_nonneg_right hV hS))
  have hS' : η^2*M^3/2 ≤ S := by
    refine le_of_mul_le_mul_left ?_ hM
    nlinarith only [hm]
  have hcard2 : (Fintype.card U : ℝ)^2 ≤ M^2 := by
    have hcard0 : 0 ≤ (Fintype.card U : ℝ) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) (add_nonneg hcard0 hM.le)]
  have hb := (bad_mass a t ht).trans (mul_le_mul_of_nonneg_left hcard2 ht)
  have hscore : 7*η^2*M^3/16 ≤
      ∑ v, ((sparseNeighborhoodDegree a v)^2-100*badAt a t v) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change 7*η^2*M^3/16 ≤ S - 100*(∑ v, badAt a t v)
    dsimp [t] at hb
    nlinarith only [hb, hS']
  by_contra! hn
  have hupper : (∑ v, ((sparseNeighborhoodDegree a v)^2-100*badAt a t v)) ≤
      (Fintype.card V : ℝ)*(η^2*M^2/8) := by
    calc
      _ ≤ ∑ _v : V, η^2*M^2/8 := Finset.sum_le_sum (fun v _ => (hn v).le)
      _ = _ := by simp
  have hupper' := hupper.trans (mul_le_mul_of_nonneg_right hV
    (show 0 ≤ η^2*M^2/8 by positivity))
  have hpos : 0 < η^2*M^3 := by positivity
  nlinarith only [hscore, hupper', hpos]

/-- Exact common-neighbor mass is symmetric and nonnegative. -/
theorem codegree_properties {U V : Type*} [Fintype V]
    (a : U → V → ℝ) (ha : ∀ u v, 0 ≤ a u v) :
    (∀ u w, 0 ≤ finiteCodegree a u w) ∧
    (∀ u w, finiteCodegree a u w = finiteCodegree a w u) := by
  constructor
  · intro u w
    exact Finset.sum_nonneg (fun v _ => mul_nonneg (ha u v) (ha w v))
  · intro u w
    unfold finiteCodegree
    exact Finset.sum_congr rfl (fun v _ => mul_comm _ _)

noncomputable def badPartners {U : Type*} (Y : Finset U)
    (c : U → U → ℝ) (t : ℝ) (u : U) : ℝ := by
  classical
  exact ∑ w ∈ Y, if c u w < t then (1:ℝ) else 0

noncomputable def sparseNeighborhoodPruned {U : Type*} (Y : Finset U)
    (c : U → U → ℝ) (t : ℝ) : Finset U := by
  classical
  exact Y.filter (fun u => badPartners Y c t u ≤ (Y.card : ℝ)/4)

/-- Delete the heavy bad-partner rows. -/
theorem pruned_card {U : Type*} (Y : Finset U) (c : U → U → ℝ) (t : ℝ)
    (hY : 0 < Y.card)
    (hbad : (∑ u ∈ Y, badPartners Y c t u) ≤ (Y.card : ℝ)^2/100) :
    (24:ℝ)/25*(Y.card : ℝ) ≤ ((sparseNeighborhoodPruned Y c t).card : ℝ) := by
  classical
  let B := sparseNeighborhoodPruned Y c t
  have hBY : B ⊆ Y := Finset.filter_subset _ _
  let R := Y \ B
  have hR : R ⊆ Y := Finset.sdiff_subset
  have hnonneg (u : U) : 0 ≤ badPartners Y c t u := by
    unfold badPartners
    exact Finset.sum_nonneg (fun w _ => by split_ifs <;> norm_num)
  have hr (u : U) (hu : u ∈ R) : (Y.card : ℝ)/4 ≤ badPartners Y c t u := by
    have hmem := Finset.mem_sdiff.mp hu
    have hn : ¬ badPartners Y c t u ≤ (Y.card : ℝ)/4 := by
      intro hh
      exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hh⟩)
    exact (lt_of_not_ge hn).le
  have hmass : (R.card : ℝ)*((Y.card : ℝ)/4) ≤ (Y.card : ℝ)^2/100 := by
    calc
      _ = ∑ _u ∈ R, (Y.card : ℝ)/4 := by simp
      _ ≤ ∑ u ∈ R, badPartners Y c t u := Finset.sum_le_sum hr
      _ ≤ ∑ u ∈ Y, badPartners Y c t u :=
        Finset.sum_le_sum_of_subset_of_nonneg hR (fun u _ _ => hnonneg u)
      _ ≤ _ := hbad
  have hy0 : 0 < (Y.card : ℝ) := by exact_mod_cast hY
  have hrsmall : (R.card : ℝ) ≤ (Y.card : ℝ)/25 := by
    refine le_of_mul_le_mul_right ?_ hy0
    nlinarith only [hmass]
  have hc : R.card + B.card = Y.card := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hBY]
    have hle := Finset.card_le_card hBY
    omega
  have hc' : (R.card : ℝ) + (B.card : ℝ) = (Y.card : ℝ) := by exact_mod_cast hc
  change (24:ℝ)/25*(Y.card : ℝ) ≤ (B.card : ℝ)
  linarith only [hc', hrsmall]

/-- Any two retained endpoints have many four-edge walks through
midpoints of Y. Repeated vertices are allowed, as in the manuscript. -/
theorem pruned_walks {U : Type*} (Y : Finset U) (c : U → U → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hc : ∀ u w, 0 ≤ c u w)
    (hsym : ∀ u w, c u w = c w u) (u w : U)
    (hu : u ∈ sparseNeighborhoodPruned Y c t) (hw : w ∈ sparseNeighborhoodPruned Y c t) :
    (Y.card : ℝ)/2*t^2 ≤ ∑ z ∈ Y, c u z*c z w := by
  classical
  have hu' := (Finset.mem_filter.mp hu).2
  have hw' := (Finset.mem_filter.mp hw).2
  have hpoint (z : U) :
      t^2*(1-(if c u z < t then (1:ℝ) else 0)-
        (if c w z < t then (1:ℝ) else 0)) ≤ c u z*c z w := by
    rw [hsym z w]
    split_ifs with h1 h2 h2
    · nlinarith [sq_nonneg t, mul_nonneg (hc u z) (hc w z)]
    · norm_num <;> exact mul_nonneg (hc u z) (hc w z)
    · norm_num <;> exact mul_nonneg (hc u z) (hc w z)
    · simp only [sub_zero, mul_one]
      simpa [pow_two] using mul_le_mul (le_of_not_gt h1) (le_of_not_gt h2) ht (hc u z)
  have hsum := Finset.sum_le_sum (s := Y) (fun z _ => hpoint z)
  rw [← Finset.mul_sum] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  change t^2*((Y.card : ℝ)-badPartners Y c t u-badPartners Y c t w) ≤ _ at hsum
  have hmid : (Y.card : ℝ)/2 ≤
      (Y.card : ℝ)-badPartners Y c t u-badPartners Y c t w := by
    linarith only [hu', hw']
  calc
    _ ≤ ((Y.card : ℝ)-badPartners Y c t u-badPartners Y c t w)*t^2 :=
      mul_le_mul_of_nonneg_right hmid (sq_nonneg t)
    _ = t^2*((Y.card : ℝ)-badPartners Y c t u-badPartners Y c t w) := by ring
    _ ≤ _ := hsum

/-- Use the 0/1 adjacency matrix of a graph. -/
noncomputable def sparseNeighborhoodAdj {U V : Type*} (edge : U → V → Bool) (u : U) (v : V) : ℝ :=
  if edge u v then 1 else 0

/-- The degree and bad-pair mass of the matrix are exactly the
cardinality and bad-partner count on its true neighborhood. -/
theorem sparse_neighborhood_neighborhood {U V : Type*} [Fintype U] [Fintype V]
    (edge : U → V → Bool) (v : V) (t : ℝ) :
    let Y := Finset.univ.filter (fun u : U => edge u v = true)
    sparseNeighborhoodDegree (sparseNeighborhoodAdj edge) v = (Y.card : ℝ) ∧
    badAt (sparseNeighborhoodAdj edge) t v =
      ∑ u ∈ Y, badPartners Y (finiteCodegree (sparseNeighborhoodAdj edge)) t u := by
  classical
  dsimp only
  constructor
  · unfold sparseNeighborhoodDegree sparseNeighborhoodAdj
    calc
      _ = ∑ _u ∈ (Finset.univ.filter (fun u : U => edge u v = true)), (1:ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by simp
  · unfold badAt badPartners
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : edge u v = true
    · have hAu : sparseNeighborhoodAdj edge u v = 1 := by simp [sparseNeighborhoodAdj, hu]
      simp only [hu, if_true, hAu, one_mul]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : edge w v = true <;>
        by_cases hc : finiteCodegree (sparseNeighborhoodAdj edge) u w < t <;> simp [hu, hw, hc, sparseNeighborhoodAdj]
    · simp [hu, sparseNeighborhoodAdj]

/-- Dense finite graph lemma with explicit constants. Produces an actual
set B and lower bounds four-step walk counts for all endpoints in B. Proper coloring can subsequently encode
the walks by their colors. -/
theorem dense_graph_walks {U V : Type*} [Fintype U] [Fintype V]
    (edge : U → V → Bool) (M η : ℝ) (hM : 0 < M) (hη : 0 < η)
    (hU : (Fintype.card U : ℝ) ≤ M)
    (hV : (Fintype.card V : ℝ) ≤ 2*M)
    (hedge : η*M^2 ≤ ∑ v, sparseNeighborhoodDegree (sparseNeighborhoodAdj edge) v) :
    ∃ B : Finset U, η*M/5 ≤ (B.card : ℝ) ∧
      ∀ u ∈ B, ∀ w ∈ B,
        η^5*M^3/(8*1600^2) ≤
          ∑ z : U, finiteCodegree (sparseNeighborhoodAdj edge) u z * finiteCodegree (sparseNeighborhoodAdj edge) z w := by
  classical
  let a := sparseNeighborhoodAdj edge
  let c := finiteCodegree a
  let t := η^2*M/1600
  have ha (u : U) (v : V) : 0 ≤ a u v := by
    dsimp [a, sparseNeighborhoodAdj]; split_ifs <;> norm_num
  have ht : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨v, hv⟩ := neighborhood_score a M η hM hη ha hU hV hedge
  let Y := Finset.univ.filter (fun u : U => edge u v = true)
  obtain ⟨hd, hb⟩ := sparse_neighborhood_neighborhood edge v t
  change sparseNeighborhoodDegree a v = (Y.card : ℝ) at hd
  change badAt a t v = ∑ u ∈ Y, badPartners Y c t u at hb
  change η^2*M^2/8 ≤ (sparseNeighborhoodDegree a v)^2-100*badAt a t v at hv
  rw [hd, hb] at hv
  have hbad0 : 0 ≤ ∑ u ∈ Y, badPartners Y c t u := by
    apply Finset.sum_nonneg
    intro u _
    unfold badPartners
    exact Finset.sum_nonneg (fun w _ => by split_ifs <;> norm_num)
  have hpos : 0 < η*M := mul_pos hη hM
  have hY : η*M/4 ≤ (Y.card : ℝ) := by
    by_contra! h
    have hs := mul_pos (sub_pos.mpr h) (show 0 < η*M/4+(Y.card : ℝ) by positivity)
    nlinarith only [hv, hbad0, hs, sq_nonneg (η*M)]
  have hY0 : 0 < Y.card := by
    have : 0 < (Y.card : ℝ) := (by positivity : 0 < η*M/4).trans_le hY
    exact_mod_cast this
  have hbad : (∑ u ∈ Y, badPartners Y c t u) ≤ (Y.card : ℝ)^2/100 := by
    linarith [show 0 ≤ η^2*M^2/8 by positivity]
  let B := sparseNeighborhoodPruned Y c t
  have hB := pruned_card Y c t hY0 hbad
  refine ⟨B, ?_, ?_⟩
  · change η*M/5 ≤ ((sparseNeighborhoodPruned Y c t).card : ℝ)
    linarith [hY, hB]
  · intro u hu w hw
    obtain ⟨hn, hs⟩ := codegree_properties a ha
    have hwalk := pruned_walks Y c t ht hn hs u w hu hw
    calc
      _ = η*M/8*t^2 := by dsimp [t]; ring
      _ ≤ (Y.card : ℝ)/2*t^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
        linarith
      _ ≤ ∑ z ∈ Y, c u z*c z w := hwalk
      _ ≤ ∑ z : U, c u z*c z w := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun z _ _ => mul_nonneg (hn u z) (hn z w))

end TrilinearHilbert

/-!
# Sparse colored walks

Lemma 9.1, p.83: endpoint-constrained walk enumeration and
injective encoding of those walks by four colors. This connects the
numeric codegree-product count to the proper-coloring argument.

## Main declarations

* Definitions: `sparseColoredWalksWalks`, `walkColors`, `graphMatrix`.
* Results: `walk_color_injective`, `color_count`, `walk_count_identity`, `dense_colored_paths`.
-/

namespace TrilinearHilbert

noncomputable def sparseColoredWalksWalks {U V C : Type*} [Fintype U] [Fintype V]
    (G : BipartiteProperColoring U V C) (u w : U) : Finset (U × V × V) := by
  classical
  exact Finset.univ.filter (fun p => G.adjacent u p.2.1 ∧ G.adjacent p.1 p.2.1 ∧
    G.adjacent p.1 p.2.2 ∧ G.adjacent w p.2.2)

def walkColors {U V C : Type*} (G : BipartiteProperColoring U V C)
    (u w : U) (p : U × V × V) : C × C × C × C :=
  (G.color u p.2.1, G.color p.1 p.2.1, G.color p.1 p.2.2, G.color w p.2.2)

/-- Injectivity on valid endpoint paths, allowing repeated vertices. -/
theorem walk_color_injective {U V C : Type*} [Fintype U] [Fintype V]
    (G : BipartiteProperColoring U V C) (u w : U) :
    Set.InjOn (walkColors G u w) (↑(sparseColoredWalksWalks G u w) : Set (U × V × V)) := by
  classical
  intro a ha b hb hab
  have ha' := (Finset.mem_filter.mp (show a ∈ sparseColoredWalksWalks G u w from ha)).2
  have hb' := (Finset.mem_filter.mp (show b ∈ sparseColoredWalksWalks G u w from hb)).2
  obtain ⟨h1,h2,h3,h4⟩ := ha'
  obtain ⟨k1,k2,k3,k4⟩ := hb'
  obtain ⟨hv,hz,ht,_⟩ := four_edge_colors_determine_path G u a.1 w b.1 w
    a.2.1 a.2.2 b.2.1 b.2.2 h1 h2 h3 h4 k1 k2 k3 k4
    (congrArg Prod.fst hab) (congrArg (fun x => x.2.1) hab)
    (congrArg (fun x => x.2.2.1) hab) (congrArg (fun x => x.2.2.2) hab)
  exact Prod.ext hz (Prod.ext hv ht)

/-- The cardinal of the color image equals that of the paths. -/
theorem color_count {U V C : Type*} [Fintype U] [Fintype V] [DecidableEq C]
    (G : BipartiteProperColoring U V C) (u w : U) :
    ((sparseColoredWalksWalks G u w).image (walkColors G u w)).card = (sparseColoredWalksWalks G u w).card := by
  exact Finset.card_image_iff.mpr (walk_color_injective G u w)

/-- The adjacency matrix determined by the original graph predicate. -/
noncomputable def graphMatrix {U V C : Type*} (G : BipartiteProperColoring U V C)
    (u : U) (v : V) : ℝ := by classical exact if G.adjacent u v then 1 else 0

/-- The count of four-step walks with fixed endpoints is the
sum of products of the two codegrees. -/
theorem walk_count_identity {U V C : Type*} [Fintype U] [Fintype V]
    (G : BipartiteProperColoring U V C) (u w : U) :
    ((sparseColoredWalksWalks G u w).card : ℝ) =
      ∑ z : U, finiteCodegree (graphMatrix G) u z * finiteCodegree (graphMatrix G) z w := by
  classical
  calc
    _ = ∑ _p ∈ sparseColoredWalksWalks G u w, (1:ℝ) := by simp
    _ = ∑ p : U × V × V, if G.adjacent u p.2.1 ∧ G.adjacent p.1 p.2.1 ∧
          G.adjacent p.1 p.2.2 ∧ G.adjacent w p.2.2 then (1:ℝ) else 0 := by
          unfold sparseColoredWalksWalks
          rw [Finset.sum_filter]
    _ = ∑ z : U, ∑ v : V, ∑ t : V, (graphMatrix G u v * graphMatrix G z v) *
          (graphMatrix G z t * graphMatrix G w t) := by
          simp only [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro z _
          apply Finset.sum_congr rfl
          intro v _
          apply Finset.sum_congr rfl
          intro t _
          unfold graphMatrix
          by_cases h1 : G.adjacent u v <;> by_cases h2 : G.adjacent z v <;>
            by_cases h3 : G.adjacent z t <;> by_cases h4 : G.adjacent w t <;>
            simp [h1,h2,h3,h4]
    _ = _ := by
          apply Finset.sum_congr rfl
          intro z _
          unfold finiteCodegree
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.mul_sum]

/-- Apply the dense graph selection to a proper coloring. Returns the
image cardinality of ordered four-color sequences. -/
theorem dense_colored_paths {U V C : Type*} [Fintype U] [Fintype V] [DecidableEq C]
    (G : BipartiteProperColoring U V C) (M η : ℝ) (hM : 0 < M) (hη : 0 < η)
    (hU : (Fintype.card U : ℝ) ≤ M) (hV : (Fintype.card V : ℝ) ≤ 2*M)
    (hedge : η*M^2 ≤ ∑ v, sparseNeighborhoodDegree (graphMatrix G) v) :
    ∃ B : Finset U, η*M/5 ≤ (B.card : ℝ) ∧
      ∀ u ∈ B, ∀ w ∈ B, η^5*M^3/(8*1600^2) ≤
        (((sparseColoredWalksWalks G u w).image (walkColors G u w)).card : ℝ) := by
  classical
  let edge : U → V → Bool := fun u v => decide (G.adjacent u v)
  have hmat : sparseNeighborhoodAdj edge = graphMatrix G := by
    funext u v
    simp [edge, sparseNeighborhoodAdj, graphMatrix]
  obtain ⟨B,hB,hwalk⟩ := dense_graph_walks edge M η hM hη hU hV
    (by rwa [hmat])
  refine ⟨B,hB,?_⟩
  intro u hu w hw
  rw [color_count, walk_count_identity]
  simpa only [hmat] using hwalk u hu w hw

end TrilinearHilbert

/-!
# Colored progressions

Construct the colored graph used on pp.82–83 of Lemma 9.1
from progression tuples. Derive its properness from pair
uniqueness, then extract the four-edge annular identity.

## Main declarations

* Definitions: `blockEdge`, `edgeColor`, `blockGraph`, `coloredProgressionsBlockPairs`.
* Results: `same_color_difference`, `scale_pairs_subset`, `block_mass_le_edges`, `block_density`, `path_difference`, `role_divisor`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

/-- An edge is an occurrence in the selected counting block. -/
def blockEdge {d : ℕ} (D : ProgressionFamily d) (S : Finset ℤ)
    (i j : ProgressionRole) (u v : ℝ) : Prop :=
  ∃ s ∈ S, ∃ a ∈ D.tuples s, a i = u ∧ a j = v

/-- Choose one occurrence for an edge. Its color is the third label. -/
noncomputable def edgeColor {d : ℕ} (D : ProgressionFamily d)
    (S : Finset ℤ) (i j k : ProgressionRole) (u v : ℝ) : ℝ := by
  classical
  exact if h : blockEdge D S i j u v then
    (Classical.choose (Classical.choose_spec h).2) k else 0

/-- The chosen color and both endpoints occur in a single tuple. -/
theorem edge_color_spec {d : ℕ} (D : ProgressionFamily d)
    (S : Finset ℤ) (i j k : ProgressionRole) (u v : ℝ)
    (h : blockEdge D S i j u v) :
    ∃ s ∈ S, ∃ a ∈ D.tuples s,
      a i = u ∧ a j = v ∧ a k = edgeColor D S i j k u v := by
  classical
  have hs := Classical.choose_spec h
  have ha := Classical.choose_spec hs.2
  refine ⟨Classical.choose h, hs.1, Classical.choose hs.2, ha.1,
    ha.2.1, ha.2.2, ?_⟩
  simp [edgeColor, h]

/-- Color is independent of which scale/tuple witnessed the edge. -/
theorem edge_color_agrees {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (s : ℤ) (hs : s ∈ S) (a : ProgressionTuple) (ha : a ∈ D.tuples s) :
    edgeColor D S i j k (a i) (a j) = a k := by
  obtain ⟨t,ht,b,hb,hu,hv,hc⟩ := edge_color_spec D S i j k (a i) (a j)
    ⟨s,hs,a,ha,rfl,rfl⟩
  have hab := H.pair_unique i hi j hj hij t (hS ht) s (hS hs) b hb a ha hu hv
  rw [← hc, hab]

/-- Proper coloring on finite vertex sets of labels. No coloring
or injectivity hypothesis is supplied separately. -/
noncomputable def blockGraph {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hik : i ≠ k) (hjk : j ≠ k) :
    BipartiteProperColoring {u : ℝ // u ∈ D.labels i}
      {v : ℝ // v ∈ D.labels j} ℝ where
  adjacent u v := blockEdge D S i j u.val v.val
  color u v := edgeColor D S i j k u.val v.val
  left_unique := by
    intro u v w hv hw hc
    obtain ⟨s,hs,a,ha,hai,haj,hak⟩ := edge_color_spec D S i j k u.val v.val hv
    obtain ⟨t,ht,b,hb,hbi,hbj,hbk⟩ := edge_color_spec D S i j k u.val w.val hw
    have hab := H.pair_unique i hi k hk hik s (hS hs) t (hS ht) a ha b hb
      (hai.trans hbi.symm) (hak.trans (hc.trans hbk.symm))
    apply Subtype.ext
    exact haj.symm.trans ((congrArg (fun x : ProgressionTuple => x j) hab).trans hbj)
  right_unique := by
    intro v u w hu hw hc
    obtain ⟨s,hs,a,ha,hai,haj,hak⟩ := edge_color_spec D S i j k u.val v.val hu
    obtain ⟨t,ht,b,hb,hbi,hbj,hbk⟩ := edge_color_spec D S i j k w.val v.val hw
    have hab := H.pair_unique j hj k hk hjk s (hS hs) t (hS ht) a ha b hb
      (haj.trans hbj.symm) (hak.trans (hc.trans hbk.symm))
    apply Subtype.ext
    exact hai.symm.trans ((congrArg (fun x : ProgressionTuple => x i) hab).trans hbi)

/-- Every used edge color belongs to the third-role label set. -/
theorem edge_color_mem {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k : ProgressionRole) (hk : k ∈ D.core)
    (u v : ℝ) (h : blockEdge D S i j u v) :
    edgeColor D S i j k u v ∈ D.labels k := by
  obtain ⟨s,hs,a,ha,_,_,hc⟩ := edge_color_spec D S i j k u v h
  rw [← hc]
  exact (H.tuple_labels s (hS hs) a ha).1 k hk

/-- Extract the annular witness for an edge, using the three
chosen roles in the paper. -/
theorem edge_annular {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k l : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (u v : ℝ) (h : blockEdge D S i j u v) :
    ∃ s ∈ S, ∃ n : Fin d → ℤ, progressionShiftBound n D.B ∧
      D.μ * D.radius s ≤
        |((i.val:ℝ)-(l.val:ℝ))*u + ((j.val:ℝ)-(l.val:ℝ))*v +
        ((k.val:ℝ)-(l.val:ℝ))*edgeColor D S i j k u v + 36*progressionShift n D.zeta| ∧
      |((i.val:ℝ)-(l.val:ℝ))*u + ((j.val:ℝ)-(l.val:ℝ))*v +
        ((k.val:ℝ)-(l.val:ℝ))*edgeColor D S i j k u v + 36*progressionShift n D.zeta| ≤
        D.ν * D.radius s := by
  classical
  obtain ⟨s,hs,a,ha,hu,hv,hc⟩ := edge_color_spec D S i j k u v h
  have hsub : ({i,j,k} : Finset ProgressionRole) ⊆ D.core := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({i,j,k} : Finset ProgressionRole).card = 3 := by
    simp [hij,hik,hjk]
  have hnot : l ∉ ({i,j,k} : Finset ProgressionRole) := by simp [hli,hlj,hlk]
  obtain ⟨n,hn,hlo,hup⟩ := H.annular s (hS hs) a ha {i,j,k} hsub hcard l hnot
  have he : (∑ r ∈ ({i,j,k} : Finset ProgressionRole), ((r.val:ℝ)-(l.val:ℝ))*a r) =
      ((i.val:ℝ)-(l.val:ℝ))*u + ((j.val:ℝ)-(l.val:ℝ))*v +
        ((k.val:ℝ)-(l.val:ℝ))*edgeColor D S i j k u v := by
    simp [Finset.sum_insert, hij, hik, hjk, hu, hv, hc]
    <;> ring
  rw [he] at hlo hup
  exact ⟨s,hs,n,hn,hlo,hup⟩

/-- Alternating sum of the four annular tests cancels the two middle
vertices and the two labels in the opposite role. -/
theorem four_edge_identity (A B C u w z v t c1 c2 c3 c4
    sh1 sh2 sh3 sh4 e1 e2 e3 e4 : ℝ)
    (h1 : A*u+B*v+C*c1+36*sh1=e1)
    (h2 : A*z+B*v+C*c2+36*sh2=e2)
    (h3 : A*z+B*t+C*c3+36*sh3=e3)
    (h4 : A*w+B*t+C*c4+36*sh4=e4) :
    A*(u-w)+C*(c1-c2+c3-c4)+36*(sh1-sh2+sh3-sh4)=e1-e2+e3-e4 := by
  linear_combination h1-h2+h3-h4

/-- Four horizontal shifts combine with no dependence on their real
frequencies. -/
theorem four_shift {d : ℕ} (n1 n2 n3 n4 : Fin d → ℤ) (ζ : Fin d → ℝ) :
    progressionShift (fun i => n1 i-n2 i+n3 i-n4 i) ζ =
    progressionShift n1 ζ-progressionShift n2 ζ+progressionShift n3 ζ-progressionShift n4 ζ := by
  simp only [progressionShift, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Shift reserve used in the difference neighborhood. -/
theorem four_shift_bound {d : ℕ} (n1 n2 n3 n4 : Fin d → ℤ) (B : ℝ)
    (h1 : progressionShiftBound n1 B) (h2 : progressionShiftBound n2 B)
    (h3 : progressionShiftBound n3 B) (h4 : progressionShiftBound n4 B) :
    progressionShiftBound (fun i => n1 i-n2 i+n3 i-n4 i) (4*B) := by
  intro i
  simp only [Int.cast_sub, Int.cast_add]
  have h12 := compat_abs_sub_le (n1 i:ℝ) (n2 i:ℝ)
  have h123 := abs_add_le ((n1 i:ℝ)-(n2 i:ℝ)) (n3 i:ℝ)
  have h1234 := compat_abs_sub_le ((n1 i:ℝ)-(n2 i:ℝ)+(n3 i:ℝ)) (n4 i:ℝ)
  linarith [h1 i,h2 i,h3 i,h4 i]

/-- Two occurrences with identical ordered four colors have close
differences modulo their horizontal shift errors. This is the algebraic
basis of the packing argument, before the maximal packing is constructed. -/
theorem same_color_difference (A C q x y sx sy ex ey W : ℝ)
    (hx : A*x+C*q+36*sx=ex) (hy : A*y+C*q+36*sy=ey)
    (hex : |ex| ≤ W) (hey : |ey| ≤ W) :
    |A*(x-y)+36*(sx-sy)| ≤ 2*W := by
  rw [show A*(x-y)+36*(sx-sy)=ex-ey by linear_combination hx-hy]
  linarith [compat_abs_sub_le ex ey]

/-- The simple graph's edge set, as a finite set of pairs of actual
labels, with duplicate scale occurrences removed. -/
noncomputable def coloredProgressionsBlockPairs {d : ℕ} (D : ProgressionFamily d)
    (S : Finset ℤ) (i j : ProgressionRole) : Finset (ℝ × ℝ) := by
  classical
  exact ((D.labels i).product (D.labels j)).filter
    (fun p => blockEdge D S i j p.1 p.2)

/-- Every pair from a scale in the block belongs to the simple graph. -/
theorem scale_pairs_subset {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (s : ℤ) (hs : s ∈ S) :
    progressionPairSet D i j s ⊆ coloredProgressionsBlockPairs D S i j := by
  classical
  intro p hp
  have hl := progression_pair_subset D Cres H i j hi hj s (hS hs) hp
  apply Finset.mem_filter.mpr
  refine ⟨hl, ?_⟩
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp
    (show p ∈ (D.tuples s).image (fun a => (a i,a j)) from hp)
  exact ⟨s,hs,a,ha,congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- At most L scale occurrences per simple edge. This supplies the
edge-density input to the many-four-step-path argument on p.83. -/
theorem block_mass_le_edges {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) :
    (∑ s ∈ S, (D.count s:ℝ)) ≤ D.L*((coloredProgressionsBlockPairs D S i j).card:ℝ) := by
  classical
  let P := coloredProgressionsBlockPairs D S i j
  have he (s : ℤ) (hs : s ∈ S) : (D.count s:ℝ) =
      ∑ p ∈ P, if p ∈ progressionPairSet D i j s then (1:ℝ) else 0 := by
    rw [← pair_card D Cres H i j hi hj hij s (hS hs), ← Finset.sum_filter]
    have hf : P.filter (fun p => p ∈ progressionPairSet D i j s) = progressionPairSet D i j s := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨scale_pairs_subset D Cres H S hS i j hi hj s hs h,h⟩⟩
    rw [hf]
    simp
  have hocc (p : ℝ × ℝ) :
      (∑ s ∈ S, if p ∈ progressionPairSet D i j s then (1:ℝ) else 0) ≤ D.L := by
    calc
      _ ≤ ∑ s ∈ D.scales, if p ∈ progressionPairSet D i j s then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hS
        intro s _ _
        split_ifs <;> norm_num
      _ ≤ D.L := by
        rw [← Finset.sum_filter]
        rcases p with ⟨a,b⟩
        simpa [pairOccurrences] using H.pair_occurs i hi j hj hij a b
  calc
    _ = ∑ s ∈ S, ∑ p ∈ P, if p ∈ progressionPairSet D i j s then (1:ℝ) else 0 :=
      Finset.sum_congr rfl he
    _ = ∑ p ∈ P, ∑ s ∈ S, if p ∈ progressionPairSet D i j s then (1:ℝ) else 0 := by rw [Finset.sum_comm]
    _ ≤ ∑ _p ∈ P, D.L := Finset.sum_le_sum (fun p _ => hocc p)
    _ = _ := by simp [P,nsmul_eq_mul,mul_comm]

/-- If the block mass exceeds κ M², at least (κ/L)M² distinct edges
are present. No graph-density assumption has to be supplied. -/
theorem block_density {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) (κ : ℝ)
    (hm : κ*D.M^2 ≤ ∑ s ∈ S, (D.count s:ℝ)) :
    (κ/D.L)*D.M^2 ≤ ((coloredProgressionsBlockPairs D S i j).card:ℝ) := by
  have hL : 0 < D.L := by linarith [H.L_ge]
  have h := hm.trans (block_mass_le_edges D Cres H S hS i j hi hj hij)
  have hh : κ*D.M^2 / D.L ≤ ((coloredProgressionsBlockPairs D S i j).card:ℝ) :=
    (div_le_iff₀ hL).mpr (by simpa [mul_comm] using h)
  simpa [div_mul_eq_mul_div] using hh

/-- Four-edge path: extract the four witnesses, combine their
integer shifts, and obtain the required uniform difference error. The endpoints and both intermediate vertices
are real labels. -/
theorem path_difference {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k l : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (u z w v t R : ℝ) (hR : ∀ s ∈ S, D.radius s ≤ R)
    (h1 : blockEdge D S i j u v) (h2 : blockEdge D S i j z v)
    (h3 : blockEdge D S i j z t) (h4 : blockEdge D S i j w t) :
    ∃ n : Fin d → ℤ, progressionShiftBound n (4*D.B) ∧
      |((i.val:ℝ)-(l.val:ℝ))*(u-w) + ((k.val:ℝ)-(l.val:ℝ))*
        (edgeColor D S i j k u v-edgeColor D S i j k z v+
         edgeColor D S i j k z t-edgeColor D S i j k w t) +
        36*progressionShift n D.zeta| ≤ 4*D.ν*R := by
  obtain ⟨s1,hs1,n1,hn1,hlo1,hup1⟩ :=
    edge_annular D Cres H S hS i j k l hi hj hk hij hik hjk hli hlj hlk u v h1
  obtain ⟨s2,hs2,n2,hn2,hlo2,hup2⟩ :=
    edge_annular D Cres H S hS i j k l hi hj hk hij hik hjk hli hlj hlk z v h2
  obtain ⟨s3,hs3,n3,hn3,hlo3,hup3⟩ :=
    edge_annular D Cres H S hS i j k l hi hj hk hij hik hjk hli hlj hlk z t h3
  obtain ⟨s4,hs4,n4,hn4,hlo4,hup4⟩ :=
    edge_annular D Cres H S hS i j k l hi hj hk hij hik hjk hli hlj hlk w t h4
  have hν : 0 ≤ D.ν := by linarith [H.nu_ge]
  have hr (s : ℤ) : 0 ≤ D.μ*D.radius s := by
    unfold ProgressionFamily.radius
    have hp := H.radius_pos
    have hm := H.mu_pos
    positivity
  have hu1 := hup1.trans (mul_le_mul_of_nonneg_left (hR s1 hs1) hν)
  have hu2 := hup2.trans (mul_le_mul_of_nonneg_left (hR s2 hs2) hν)
  have hu3 := hup3.trans (mul_le_mul_of_nonneg_left (hR s3 hs3) hν)
  have hu4 := hup4.trans (mul_le_mul_of_nonneg_left (hR s4 hs4) hν)
  have hl1 := abs_le.mp hu1
  have hl2 := abs_le.mp hu2
  have hl3 := abs_le.mp hu3
  have hl4 := abs_le.mp hu4
  have hnonneg : 0 ≤ D.ν*R := (abs_nonneg _).trans hu1
  refine ⟨fun a => n1 a-n2 a+n3 a-n4 a,
    four_shift_bound n1 n2 n3 n4 D.B hn1 hn2 hn3 hn4, ?_⟩
  rw [four_shift]
  apply abs_le.mpr
  constructor <;> nlinarith only [hl1.1,hl1.2,hl2.1,hl2.2,hl3.1,hl3.2,hl4.1,hl4.2,hnonneg]

/-- Dividing the four-edge relation by the nonzero role coefficient
preserves the paper's integer shift lattice: 36/A = 6*(6/A). -/
theorem role_divisor (i l : ProgressionRole) (h : i ≠ l) :
    ∃ m : ℤ, |m| ≤ 6 ∧
      ((i.val:ℝ)-(l.val:ℝ))*(m:ℝ)=6 ∧ 1 ≤ |(i.val:ℝ)-(l.val:ℝ)| := by
  fin_cases i <;> fin_cases l <;>
    first | exact (h rfl).elim
          | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num <;> done)
          | (refine ⟨-6, ?_, ?_, ?_⟩ <;> norm_num <;> done)
          | (refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num <;> done)
          | (refine ⟨-3, ?_, ?_, ?_⟩ <;> norm_num <;> done)
          | (refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num <;> done)
          | (refine ⟨-2, ?_, ?_, ?_⟩ <;> norm_num <;> done)

end TrilinearHilbert

/-!
# Counting blocks

Instantiate greedy block construction on sparse scales.

## Main declarations

* Definitions: `sparseScales`, `countingBlocks`.
* Results: `counting_blocks_flatten`, `counting_blocks_mass`, `sparse_total_mass`.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

noncomputable def sparseScales {d : ℕ} (D : ProgressionFamily d) (δ : ℝ) : Finset ℤ := by
  classical
  exact D.scales.filter (fun s => (D.count s:ℝ) ≤ δ*D.M^2)

/-- Descending input is processed from the right. The output stays in
decreasing reciprocal-scale order, as required for future blocks. The possibly unfinished block is first. -/
noncomputable def countingBlocks {d : ℕ} (D : ProgressionFamily d) (α δ : ℝ) : List (List ℤ) :=
  greedyBlocks (fun s => (D.count s:ℝ)) (α*D.M^2)
    ((sparseScales D δ).sort (· ≥ ·))

theorem counting_blocks_flatten {d : ℕ} (D : ProgressionFamily d) (α δ : ℝ) :
    (countingBlocks D α δ).flatten = (sparseScales D δ).sort (· ≥ ·) := by
  unfold countingBlocks
  exact greedy_flatten _ _ _

/-- Exact mass bounds on the real tuple counts for the constructed blocks. -/
theorem counting_blocks_mass {d : ℕ} (D : ProgressionFamily d)
    (α δ : ℝ) (hδα : δ ≤ α) :
    (∀ b ∈ countingBlocks D α δ,
      (b.map (fun s => (D.count s:ℝ))).sum ≤ α*D.M^2) ∧
    (∀ b ∈ (countingBlocks D α δ).tail,
      (α-δ)*D.M^2 < (b.map (fun s => (D.count s:ℝ))).sum) := by
  classical
  have hcap : δ*D.M^2 ≤ α*D.M^2 := mul_le_mul_of_nonneg_right hδα (sq_nonneg _)
  have hw : ∀ s ∈ (sparseScales D δ).sort (· ≥ ·),
      (D.count s:ℝ) ≤ δ*D.M^2 := by
    intro s hs
    have hmem : s ∈ sparseScales D δ := by simpa using hs
    exact (Finset.mem_filter.mp hmem).2
  have h := greedy_mass_bounds (fun s => (D.count s:ℝ)) (α*D.M^2)
    (δ*D.M^2) hcap _ hw
  rw [show α*D.M^2-δ*D.M^2=(α-δ)*D.M^2 by ring] at h
  exact h

/-- The restricted mass bound is inherited from the tuple-count theorem. -/
theorem sparse_total_mass {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (δ : ℝ)
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) :
    (∑ s ∈ sparseScales D δ, (D.count s:ℝ)) ≤ D.L*D.M^2 := by
  classical
  calc
    _ ≤ ∑ s ∈ D.scales, (D.count s:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro s _ _
      positivity
    _ ≤ _ := progression_total_mass D Cres H i j hi hj hij

end TrilinearHilbert

/-!
# Difference packing

Finite maximal packings and the four-color difference cover. These
lemmas work over real differences and finite sets of color witnesses.

## Main declarations

* Definitions: `differencePackingNeighborhood`.
* Results: `finite_packing`, `disjoint_witness_budget`, `color_difference_cover`, `normalize_difference`, `dense_paths`, `word_residual`.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

/-- A maximal separated set with a covering property, constructed by
finite induction rather than assuming a maximal packing exists. -/
theorem finite_packing {A : Type*} (S : Finset A) (near : A → A → Prop)
    (hrefl : ∀ x, near x x) (hsym : ∀ x y, near x y → near y x) :
    ∃ P : Finset A, P ⊆ S ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ near x y) ∧
      (∀ x ∈ S, ∃ y ∈ P, near x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨P,hPS,hsep,hcover⟩ := ih
    by_cases hc : ∃ y ∈ P, near a y
    · refine ⟨P, ?_, hsep, ?_⟩
      · intro x hx
        exact Finset.mem_insert_of_mem (hPS hx)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hc
        · exact hcover x hx
    · refine ⟨insert a P, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hPS hx)
      · intro x hx y hy hxy hnear
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hxy rfl
          · exact hc ⟨y,hy,hnear⟩
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hc ⟨x,hx',hsym _ _ hnear⟩
          · exact hsep x hx' y hy hxy hnear
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨x,Finset.mem_insert_self _ _,hrefl x⟩
        · obtain ⟨y,hy,hxy⟩ := hcover x hx
          exact ⟨y,Finset.mem_insert_of_mem hy,hxy⟩

/-- A finite disjoint family of witness sets uses at most the cardinality
of its common universe. Proof by exchanging two finite indicator sums. -/
theorem disjoint_witness_budget {A C : Type*} (P : Finset A)
    (T : Finset C) (W : A → Finset C)
    (hsub : ∀ a ∈ P, W a ⊆ T)
    (hdis : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (W a) (W b)) :
    (∑ a ∈ P, ((W a).card:ℝ)) ≤ (T.card:ℝ) := by
  classical
  have he (a : A) (ha : a ∈ P) : ((W a).card:ℝ) =
      ∑ c ∈ T, if c ∈ W a then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hf : T.filter (fun c => c ∈ W a) = W a := by
      ext c
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨hsub a ha h,h⟩⟩
    rw [hf]
    simp
  have hone (c : C) : (∑ a ∈ P, if c ∈ W a then (1:ℝ) else 0) ≤ 1 := by
    rw [← Finset.sum_filter]
    let F := P.filter (fun a => c ∈ W a)
    have hcard : F.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      by_contra hn
      exact (Finset.disjoint_left.mp (hdis a ha'.1 b hb'.1 hn)) ha'.2 hb'.2
    simpa [F] using (show (F.card:ℝ) ≤ 1 by exact_mod_cast hcard)
  calc
    _ = ∑ a ∈ P, ∑ c ∈ T, if c ∈ W a then (1:ℝ) else 0 := Finset.sum_congr rfl he
    _ = ∑ c ∈ T, ∑ a ∈ P, if c ∈ W a then (1:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _c ∈ T, (1:ℝ) := Finset.sum_le_sum (fun c _ => hone c)
    _ = _ := by simp

/-- Exact difference-cover argument: two packed points cannot use one
color word when both of their residuals belong to the small neighborhood. -/
theorem color_difference_cover {C : Type*} (S : Finset ℝ)
    (T : Finset C) (W : ℝ → Finset C) (q : C → ℝ) (U : Set ℝ)
    (hzero : (0:ℝ) ∈ U) (hsym : ∀ x ∈ U, -x ∈ U)
    (hsub : ∀ x ∈ S, W x ⊆ T) (k : ℝ) (hk : 0 < k)
    (hcount : ∀ x ∈ S, k ≤ ((W x).card:ℝ))
    (hwit : ∀ x ∈ S, ∀ c ∈ W x, x-q c ∈ U) :
    ∃ P : Finset ℝ, P ⊆ S ∧ (P.card:ℝ) ≤ T.card/k ∧
      (∀ x ∈ S, ∃ y ∈ P, ∃ u ∈ U, ∃ v ∈ U, x-y=u-v) := by
  classical
  let near : ℝ → ℝ → Prop := fun x y => ∃ u ∈ U, ∃ v ∈ U, x-y=u-v
  obtain ⟨P,hPS,hsep,hcover⟩ := finite_packing S near
    (fun x => ⟨0,hzero,0,hzero,by ring⟩)
    (by
      intro x y h
      obtain ⟨u,hu,v,hv,he⟩ := h
      exact ⟨v,hv,u,hu,by linarith⟩)
  have hdis : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (W x) (W y) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro c hcx hcy
    exact hsep x hx y hy hxy ⟨x-q c,hwit x (hPS hx) c hcx,
      y-q c,hwit y (hPS hy) c hcy,by ring⟩
  have hbudget := disjoint_witness_budget P T W (fun x hx => hsub x (hPS hx)) hdis
  have hlow : (P.card:ℝ)*k ≤ ∑ x ∈ P, ((W x).card:ℝ) := by
    calc
      _ = ∑ _x ∈ P, k := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => hcount x (hPS hx))
  exact ⟨P,hPS,(le_div_iff₀ hk).mpr (hlow.trans hbudget),hcover⟩

/-- The horizontal neighborhood, before choosing a fine grid. This is a set rather than a finite cardinality
model. -/
def differencePackingNeighborhood {d : ℕ} (ζ : Fin d → ℝ) (B W : ℝ) : Set ℝ :=
  {x | ∃ n : Fin d → ℤ, progressionShiftBound n B ∧ ∃ u : ℝ, |u| ≤ W ∧ x = 6*progressionShift n ζ+u}

/-- Normalize the four-edge witness by the nonzero progression
coefficient. The shift remains integral and costs at most 24B. -/
theorem normalize_difference {d : ℕ} (i l : ProgressionRole) (hil : i ≠ l)
    (ζ : Fin d → ℝ) (B W x C q : ℝ) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (n : Fin d → ℤ) (hn : progressionShiftBound n (4*B))
    (he : |((i.val:ℝ)-(l.val:ℝ))*x+C*q+36*progressionShift n ζ| ≤ W) :
    x + C*q/((i.val:ℝ)-(l.val:ℝ)) ∈ differencePackingNeighborhood ζ (24*B) W := by
  obtain ⟨m,hm,hmA,hA⟩ := role_divisor i l hil
  let A : ℝ := (i.val:ℝ)-(l.val:ℝ)
  have ha : A ≠ 0 := by
    intro hz
    change 1 ≤ |A| at hA
    rw [hz] at hA
    norm_num at hA
  let n' : Fin d → ℤ := fun j => -m*n j
  have hn' : progressionShiftBound n' (24*B) := by
    intro j
    have hm' : |(m:ℝ)| ≤ 6 := by exact_mod_cast hm
    change |(((-m)*n j:ℤ):ℝ)| ≤ 24*B
    push_cast
    rw [abs_mul,abs_neg]
    calc
      _ ≤ 6*(4*B) := mul_le_mul hm' (hn j) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hshift : progressionShift n' ζ = -(m:ℝ)*progressionShift n ζ := by
    simp only [n',progressionShift,Int.cast_mul,Int.cast_neg,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let e := A*x+C*q+36*progressionShift n ζ
  have he' : |e| ≤ W := he
  refine ⟨n',hn',e/A,?_,?_⟩
  · rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr ha)).mpr
    exact he'.trans (by nlinarith only [hW, show 1 ≤ |A| from hA, mul_nonneg hW (sub_nonneg.mpr (show 1 ≤ |A| from hA))])
  · rw [hshift]
    change A*(m:ℝ)=6 at hmA
    change x+C*q/A=6*(-(m:ℝ)*progressionShift n ζ)+e/A
    field_simp [ha]
    dsimp [e]
    linear_combination (6*progressionShift n ζ)*hmA

/-- The graph's color words are selected by the previously
proved dense-neighborhood argument. The remaining edge-degree/cardinality
bridge is explicit, rather than hidden in a claim about the paper lemma. -/
theorem dense_paths {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hik : i ≠ k) (hjk : j ≠ k) (η : ℝ) (hη : 0 < η)
    (hedge : η*D.M^2 ≤ ∑ v, sparseNeighborhoodDegree (graphMatrix
      (blockGraph D Cres H S hS i j k hi hj hk hik hjk)) v) :
    ∃ A : Finset {u : ℝ // u ∈ D.labels i}, η*D.M/5 ≤ (A.card:ℝ) ∧
      ∀ u ∈ A, ∀ w ∈ A, η^5*D.M^3/(8*1600^2) ≤
        (((sparseColoredWalksWalks (blockGraph D Cres H S hS i j k hi hj hk hik hjk) u w).image
          (walkColors (blockGraph D Cres H S hS i j k hi hj hk hik hjk) u w)).card:ℝ) := by
  classical
  apply dense_colored_paths _ D.M η (by linarith [H.M_ge]) hη
  · simpa using H.label_bound i hi
  · have h := H.label_bound j hj
    have h' : (Fintype.card {v : ℝ // v ∈ D.labels j}:ℝ) ≤ D.M := by simpa using h
    linarith [H.M_ge]
  · exact hedge

/-- Each four-color word yields a normalized difference witness
in the real horizontal neighborhood. This links the selected paths to
the packing lemma rather than treating colors as independent labels. -/
theorem word_residual {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k l : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (u w : {a : ℝ // a ∈ D.labels i}) (R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∀ s ∈ S, D.radius s ≤ R)
    (c : ℝ × ℝ × ℝ × ℝ)
    (hc : c ∈ (sparseColoredWalksWalks (blockGraph D Cres H S hS i j k hi hj hk hik hjk) u w).image
      (walkColors (blockGraph D Cres H S hS i j k hi hj hk hik hjk) u w)) :
    u.val-w.val+((k.val:ℝ)-(l.val:ℝ))*(c.1-c.2.1+c.2.2.1-c.2.2.2)/
      ((i.val:ℝ)-(l.val:ℝ)) ∈ differencePackingNeighborhood D.zeta (24*D.B) (4*D.ν*R) := by
  classical
  let G := blockGraph D Cres H S hS i j k hi hj hk hik hjk
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
  have hw : G.adjacent u p.2.1 ∧ G.adjacent p.1 p.2.1 ∧
      G.adjacent p.1 p.2.2 ∧ G.adjacent w p.2.2 :=
    (Finset.mem_filter.mp (show p ∈ sparseColoredWalksWalks G u w from hp)).2
  obtain ⟨n,hn,he⟩ := path_difference D Cres H S hS i j k l
    hi hj hk hij hik hjk hli hlj hlk u.val p.1.val w.val p.2.1.val p.2.2.val R hR
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  exact normalize_difference i l (Ne.symm hli) D.zeta D.B (4*D.ν*R)
    (u.val-w.val) ((k.val:ℝ)-(l.val:ℝ))
    (G.color u p.2.1-G.color p.1 p.2.1+G.color p.1 p.2.2-G.color w p.2.2)
    (by linarith [H.B_ge]) (by have h := H.nu_ge; positivity) n hn he

end TrilinearHilbert

/-!
# Sparse nonfuture

For each counting block b and a fixed pair of roles, the block mass is
bounded both by alpha*M^2 and by L*m_i(b)*m_j(b). The role budgets
sum_b m_i(b) <= M and sum_b m_j(b) <= M then give

Sum_b mass(b) <= sqrt(L*alpha) * M^2.

The final six-pair factor is also derived.

## Main declarations

* Results: `nonfuture_pair_mass`, `six_nonfuture_pair_mass`.
-/

namespace TrilinearHilbert

/-- The fixed-pair nonfuture mass estimate from p.84. -/
theorem nonfuture_pair_mass
    {Block : Type*} [Fintype Block]
    (mass x y : Block → ℝ) (α L M : ℝ)
    (hα : 0 ≤ α) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hx : ∀ b, 0 ≤ x b) (hy : ∀ b, 0 ≤ y b)
    (hmass : ∀ b, 0 ≤ mass b)
    (hX : (∑ b, x b) ≤ M) (hY : (∑ b, y b) ≤ M)
    (hcap : ∀ b, mass b ≤ α*M^2)
    (hpair : ∀ b, mass b ≤ L*x b*y b) :
    (∑ b, mass b) ≤ Real.sqrt (L*α)*M^2 := by
  classical
  let C : ℝ := Real.sqrt (L*α)*M
  have hLA : 0 ≤ L*α := mul_nonneg hL hα
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (Real.sqrt_nonneg _) hM
  have hpoint (b : Block) :
      mass b ≤ C * Real.sqrt (x b) * Real.sqrt (y b) := by
    have hA : 0 ≤ α*M^2 := mul_nonneg hα (sq_nonneg M)
    have hprod : (mass b)^2 ≤ (α*M^2)*(L*x b*y b) := by
      calc
        (mass b)^2 ≤ (α*M^2)*mass b := by nlinarith [hcap b, hmass b]
        _ ≤ (α*M^2)*(L*x b*y b) :=
          mul_le_mul_of_nonneg_left (hpair b) hA
    have htarget :
        (C * Real.sqrt (x b) * Real.sqrt (y b))^2 =
          (α*M^2)*(L*x b*y b) := by
      dsimp [C]
      calc
        (Real.sqrt (L*α)*M*Real.sqrt (x b)*Real.sqrt (y b))^2 =
            (Real.sqrt (L*α))^2 * M^2 * (Real.sqrt (x b))^2 *
              (Real.sqrt (y b))^2 := by ring
        _ = (L*α)*M^2*x b*y b := by
          rw [Real.sq_sqrt hLA, Real.sq_sqrt (hx b), Real.sq_sqrt (hy b)]
        _ = (α*M^2)*(L*x b*y b) := by ring
    have hnonneg : 0 ≤ C * Real.sqrt (x b) * Real.sqrt (y b) := by
      dsimp [C]
      positivity
    nlinarith [sq_nonneg (mass b - C * Real.sqrt (x b) * Real.sqrt (y b))]
  have hsum :
      (∑ b, mass b) ≤ C * (∑ b, Real.sqrt (x b)*Real.sqrt (y b)) := by
    calc
      _ ≤ ∑ b, C * (Real.sqrt (x b)*Real.sqrt (y b)) :=
        Finset.sum_le_sum (fun b _ => by simpa [mul_assoc] using hpoint b)
      _ = _ := by rw [← Finset.mul_sum]
  let sx : ℝ := ∑ b, Real.sqrt (x b)*Real.sqrt (y b)
  have hcs := finite_row_cauchy_schwarz
    (fun b : Block => Real.sqrt (x b))
    (fun b : Block => Real.sqrt (y b))
  have hxs : (∑ b, (Real.sqrt (x b))^2) = ∑ b, x b := by
    apply Finset.sum_congr rfl
    intro b _
    exact Real.sq_sqrt (hx b)
  have hys : (∑ b, (Real.sqrt (y b))^2) = ∑ b, y b := by
    apply Finset.sum_congr rfl
    intro b _
    exact Real.sq_sqrt (hy b)
  have hcs' : sx^2 ≤ (∑ b, x b)*(∑ b, y b) := by
    dsimp [sx]
    rw [hxs, hys] at hcs
    exact hcs
  have hX0 : 0 ≤ ∑ b, x b := Finset.sum_nonneg (fun b _ => hx b)
  have hY0 : 0 ≤ ∑ b, y b := Finset.sum_nonneg (fun b _ => hy b)
  have hXY : (∑ b, x b)*(∑ b, y b) ≤ M^2 :=
    (mul_le_mul hX hY hY0 hM).trans_eq (sq M).symm
  have hsx0 : 0 ≤ sx := by
    dsimp [sx]
    exact Finset.sum_nonneg (fun b _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsxM : sx ≤ M := by nlinarith [hcs', hXY]
  calc
    _ ≤ C*sx := by simpa [sx] using hsum
    _ ≤ C*M := mul_le_mul_of_nonneg_left hsxM hC
    _ = Real.sqrt (L*α)*M^2 := by dsimp [C]; ring

/-- Sum the fixed-pair estimate over the at most six choices of role
pair appearing in the proof of Lemma 9.1. -/
theorem six_nonfuture_pair_mass
    {Pair Block : Type*} [Fintype Pair] [Fintype Block]
    (mass x y : Pair → Block → ℝ) (α L M : ℝ)
    (hcard : (Fintype.card Pair : ℝ) ≤ 6)
    (hα : 0 ≤ α) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hx : ∀ p b, 0 ≤ x p b) (hy : ∀ p b, 0 ≤ y p b)
    (hmass : ∀ p b, 0 ≤ mass p b)
    (hX : ∀ p, (∑ b, x p b) ≤ M)
    (hY : ∀ p, (∑ b, y p b) ≤ M)
    (hcap : ∀ p b, mass p b ≤ α*M^2)
    (hpair : ∀ p b, mass p b ≤ L*x p b*y p b) :
    (∑ p, ∑ b, mass p b) ≤ 6*Real.sqrt (L*α)*M^2 := by
  classical
  have hsingle (p : Pair) :
      (∑ b, mass p b) ≤ Real.sqrt (L*α)*M^2 :=
    nonfuture_pair_mass (mass p) (x p) (y p) α L M hα hL hM
      (hx p) (hy p) (hmass p) (hX p) (hY p) (hcap p) (hpair p)
  calc
    _ ≤ ∑ _p : Pair, Real.sqrt (L*α)*M^2 :=
      Finset.sum_le_sum (fun p _ => hsingle p)
    _ = (Fintype.card Pair : ℝ)*(Real.sqrt (L*α)*M^2) := by simp
    _ ≤ 6*Real.sqrt (L*α)*M^2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

end TrilinearHilbert

/-!
# Future covers

Finite residual-label iteration, and nonfuture sets.

## Main declarations

* Definitions: `futureCoversNonfuture`, `futureChoice`.
* Results: `iterative_removal`, `nonfuture_disjoint`, `nonfuture_budget`, `future_choice_spec`, `empty_tuple_mass`.
-/

namespace TrilinearHilbert

/-- Iterate removal of large good pieces until the residual is small. The cardinality budget holds for the removed
labels. -/
theorem iterative_removal {A : Type*} (S : Finset A) (small good : Finset A → Prop)
    (k : ℕ) (hk : 0 < k)
    (hstep : ∀ R ⊆ S, ¬ small R → ∃ B ⊆ R, k ≤ B.card ∧ good B) :
    ∃ (pieces : List (Finset A)) (R : Finset A), R ⊆ S ∧ small R ∧
      (∀ B ∈ pieces, B ⊆ S ∧ good B ∧ k ≤ B.card) ∧
      (∀ a ∈ S, a ∈ R ∨ ∃ B ∈ pieces, a ∈ B) ∧
      pieces.length*k + R.card ≤ S.card := by
  classical
  have aux : ∀ n : ℕ, ∀ T : Finset A, T ⊆ S → T.card = n →
    ∃ (pieces : List (Finset A)) (R : Finset A), R ⊆ T ∧ small R ∧
      (∀ B ∈ pieces, B ⊆ T ∧ good B ∧ k ≤ B.card) ∧
      (∀ a ∈ T, a ∈ R ∨ ∃ B ∈ pieces, a ∈ B) ∧
      pieces.length*k + R.card ≤ T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTS hn
      by_cases ht : small T
      · exact ⟨[],T,fun _ h => h,ht,by simp,fun a ha => Or.inl ha,by simp⟩
      · obtain ⟨B,hBT,hB,hgood⟩ := hstep T hTS ht
        let U := T \ B
        have hUT : U ⊆ T := by
          intro a ha
          exact (Finset.mem_sdiff.mp ha).1
        have hc : U.card + B.card = T.card := by
          have hu : U ∪ B = T := by
            ext a
            simp only [Finset.mem_union, U, Finset.mem_sdiff]
            constructor
            · rintro (h | h)
              · exact h.1
              · exact hBT h
            · intro ha
              by_cases hb : a ∈ B
              · exact Or.inr hb
              · exact Or.inl ⟨ha,hb⟩
          have hi : U ∩ B = ∅ := by
            ext a
            simp [U]
          have hh := Finset.card_union_add_card_inter U B
          rw [hu,hi,Finset.card_empty,add_zero] at hh
          omega
        have hlt : U.card < n := by omega
        obtain ⟨ps,R,hRU,hs,hps,hcov,hbudget⟩ := ih U.card hlt U (hUT.trans hTS) rfl
        refine ⟨B::ps,R,hRU.trans hUT,hs,?_,?_,?_⟩
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hC
          · exact ⟨hBT,hgood,hB⟩
          · obtain ⟨h1,h2,h3⟩ := hps C hC
            exact ⟨h1.trans hUT,h2,h3⟩
        · intro a ha
          by_cases hab : a ∈ B
          · exact Or.inr ⟨B,by simp,hab⟩
          · have hau : a ∈ U := Finset.mem_sdiff.mpr ⟨ha,hab⟩
            rcases hcov a hau with hr | ⟨C,hC,hac⟩
            · exact Or.inl hr
            · exact Or.inr ⟨C,by simp [hC],hac⟩
        · simp only [List.length_cons, Nat.add_mul, one_mul]
          omega
  exact aux S.card S (fun _ h => h) rfl

/-- Labels with an own-block cover and no strictly later cover. -/
noncomputable def futureCoversNonfuture {A : Type*} (J : ℕ) (cover : Fin J → Finset A)
    (b : Fin J) : Finset A := by
  classical
  exact (cover b).filter (fun a => ¬ ∃ c : Fin J, b < c ∧ a ∈ cover c)

theorem nonfuture_disjoint {A : Type*} (J : ℕ) (cover : Fin J → Finset A)
    (b c : Fin J) (hbc : b ≠ c) :
    Disjoint (futureCoversNonfuture J cover b) (futureCoversNonfuture J cover c) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a hb hc
  have hb' := Finset.mem_filter.mp hb
  have hc' := Finset.mem_filter.mp hc
  rcases lt_or_gt_of_ne hbc with h | h
  · exact hb'.2 ⟨c,h,hc'.1⟩
  · exact hc'.2 ⟨b,h,hb'.1⟩

/-- Sum of nonfuture-label cardinalities is bounded by the
ambient role-label cardinality. -/
theorem nonfuture_budget {A : Type*} (J : ℕ) (cover : Fin J → Finset A)
    (all : Finset A) (hcover : ∀ b, cover b ⊆ all) :
    (∑ b : Fin J, ((futureCoversNonfuture J cover b).card:ℝ)) ≤ all.card := by
  classical
  apply disjoint_witness_budget Finset.univ all (futureCoversNonfuture J cover)
  · intro b _ a ha
    exact hcover b (Finset.mem_filter.mp ha).1
  · intro b _ c _ hbc
    exact nonfuture_disjoint J cover b c hbc

noncomputable def futureChoice {A : Type*} {J : ℕ} (cover : Fin J → Finset A)
    (b : Fin J) (a : A) (h : a ∈ cover b) (hf : a ∉ futureCoversNonfuture J cover b) : Fin J := by
  classical
  apply Classical.choose (show ∃ c : Fin J, b < c ∧ a ∈ cover c from ?_)
  by_contra hn
  exact hf (Finset.mem_filter.mpr ⟨h,hn⟩)

theorem future_choice_spec {A : Type*} {J : ℕ} (cover : Fin J → Finset A)
    (b : Fin J) (a : A) (h : a ∈ cover b) (hf : a ∉ futureCoversNonfuture J cover b) :
    b < futureChoice cover b a h hf ∧ a ∈ cover (futureChoice cover b a h hf) := by
  classical
  unfold futureChoice
  exact @Classical.choose_spec _ (fun c : Fin J => b < c ∧ a ∈ cover c) _

/-- Sparse scales below the cap cannot carry positive mass when
the number of labels is zero. The generic iteration above also handles
an empty residual without any nonempty-set convention. -/
theorem empty_tuple_mass {d : ℕ} (D : ProgressionFamily d) (S : Finset ℤ)
    (h : ∀ s ∈ S, D.tuples s = ∅) : (∑ s ∈ S, (D.count s:ℝ)) = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  simp [ProgressionFamily.count,h s hs]

end TrilinearHilbert

/-!
# Small growth

Finite-grid sumsets, minimal-growth subset selection, and the
Petridis translate-increment argument on finite additive sets.

## Main declarations

* Definitions: `iteratedSumset`, `smallGrowthTranslate`, `iterSum`.
* Results: `sumset_assoc`, `minimal_growth`, `translate_increment`, `petridis`, `small_growth`, `growth_powers`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

noncomputable def iteratedSumset {G : Type*} [Add G] (A B : Finset G) : Finset G := by
  classical
  exact (A.product B).image (fun p => p.1+p.2)

theorem mem_sumset {G : Type*} [Add G] (A B : Finset G) (x : G) :
    x ∈ iteratedSumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, x = a+b := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp (show x ∈ (A.product B).image (fun p => p.1+p.2) from h)
    exact ⟨a,(Finset.mem_product.mp hab).1,b,(Finset.mem_product.mp hab).2,he.symm⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩

noncomputable def smallGrowthTranslate {G : Type*} [Add G] (A : Finset G) (c : G) : Finset G := by
  classical
  exact A.image (fun a => a+c)

theorem translate_card {G : Type*} [AddRightCancelSemigroup G] (A : Finset G) (c : G) :
    (smallGrowthTranslate A c).card = A.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro a _ b _ hab
  exact add_right_cancel hab

theorem sumset_insert {G : Type*} [Add G] [DecidableEq G] (A C : Finset G) (c : G) :
    iteratedSumset A (insert c C) = smallGrowthTranslate A c ∪ iteratedSumset A C := by
  classical
  ext x
  simp only [mem_sumset,Finset.mem_union,smallGrowthTranslate,Finset.mem_image,Finset.mem_insert]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    rcases hb with rfl | hb
    · exact Or.inl ⟨a,ha,rfl⟩
    · exact Or.inr ⟨a,ha,b,hb,rfl⟩
  · rintro (⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,rfl⟩)
    · exact ⟨a,ha,c,Or.inl rfl,rfl⟩
    · exact ⟨a,ha,b,Or.inr hb,rfl⟩

theorem sumset_mono {G : Type*} [Add G] {A A' B B' : Finset G}
    (ha : A ⊆ A') (hb : B ⊆ B') : iteratedSumset A B ⊆ iteratedSumset A' B' := by
  intro x hx
  obtain ⟨a,haa,b,hbb,rfl⟩ := (mem_sumset A B x).mp hx
  exact (mem_sumset A' B' (a+b)).mpr ⟨a,ha haa,b,hb hbb,rfl⟩

theorem sumset_assoc {G : Type*} [AddSemigroup G] (A B C : Finset G) :
    iteratedSumset (iteratedSumset A B) C = iteratedSumset A (iteratedSumset B C) := by
  ext x
  simp only [mem_sumset]
  constructor
  · rintro ⟨y,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
    exact ⟨a,ha,b+c,⟨b,hb,c,hc,rfl⟩,add_assoc a b c⟩
  · rintro ⟨a,ha,y,⟨b,hb,c,hc,rfl⟩,rfl⟩
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,c,hc,(add_assoc a b c).symm⟩

/-- Select a true minimum of the expansion ratio over nonempty subsets. -/
theorem minimal_growth {G : Type*} [Add G] (Z B : Finset G) (hZ : Z.Nonempty) :
    ∃ X : Finset G, X ⊆ Z ∧ X.Nonempty ∧
      ∀ Y : Finset G, Y ⊆ Z →
        ((iteratedSumset X B).card:ℝ)/(X.card:ℝ)*(Y.card:ℝ) ≤ (iteratedSumset Y B).card := by
  classical
  let F := Z.powerset.filter Finset.Nonempty
  have hf : F.Nonempty := ⟨Z,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h),hZ⟩⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image F
    (fun Y => -((iteratedSumset Y B).card:ℝ)/(Y.card:ℝ)) hf
  have hx := Finset.mem_filter.mp hX
  refine ⟨X,Finset.mem_powerset.mp hx.1,hx.2,?_⟩
  intro Y hY
  by_cases hy : Y.Nonempty
  · have hmem : Y ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY,hy⟩
    have h := hmax Y hmem
    have hp : 0 < (Y.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hy
    apply (le_div_iff₀ hp).mp
    rw [neg_div, neg_div] at h
    linarith
  · have he : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hy
    simp [he,iteratedSumset]

/-- A single translate increment: inclusion-exclusion and minimality
control the number of newly added points. -/
theorem translate_increment {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X B C : Finset G) (c : G) (r : ℝ)
    (hX : ((iteratedSumset X B).card:ℝ) = r*(X.card:ℝ))
    (hmin : ∀ Y ⊆ X, r*(Y.card:ℝ) ≤ (iteratedSumset Y B).card) :
    ((iteratedSumset (iteratedSumset X B) (insert c C)).card:ℝ) -
      ((iteratedSumset (iteratedSumset X B) C).card:ℝ) ≤
      r*(((iteratedSumset X (insert c C)).card:ℝ)-((iteratedSumset X C).card:ℝ)) := by
  classical
  let Y := X.filter (fun x => x+c ∈ iteratedSumset X C)
  have hY : Y ⊆ X := Finset.filter_subset _ _
  have hinter : smallGrowthTranslate Y c = smallGrowthTranslate X c ∩ iteratedSumset X C := by
    ext z
    simp only [smallGrowthTranslate,Finset.mem_image,Finset.mem_inter, Y, Finset.mem_filter]
    constructor
    · rintro ⟨x,⟨hx,hc⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hc⟩
    · rintro ⟨⟨x,hx,rfl⟩,hc⟩
      exact ⟨x,⟨hx,hc⟩,rfl⟩
  have hsub : smallGrowthTranslate (iteratedSumset Y B) c ⊆
      smallGrowthTranslate (iteratedSumset X B) c ∩ iteratedSumset (iteratedSumset X B) C := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ : ∃ y ∈ iteratedSumset Y B, y + c = z := by
      simpa only [smallGrowthTranslate, Finset.mem_image] using hz
    obtain ⟨x,hx,b,hb,rfl⟩ := (mem_sumset Y B y).mp hy
    have hx' := Finset.mem_filter.mp hx
    apply Finset.mem_inter.mpr
    constructor
    · simp only [smallGrowthTranslate, Finset.mem_image]
      exact ⟨x+b,(mem_sumset X B _).mpr ⟨x,hx'.1,b,hb,rfl⟩,rfl⟩
    · obtain ⟨a,ha,t,ht,he⟩ := (mem_sumset X C (x+c)).mp hx'.2
      exact (mem_sumset (iteratedSumset X B) C _).mpr
        ⟨a+b,(mem_sumset X B _).mpr ⟨a,ha,b,hb,rfl⟩,t,ht,by
          calc
            x+b+c = (x+c)+b := by ac_rfl
            _ = (a+t)+b := by rw [he]
            _ = a+b+t := by ac_rfl⟩
  have hc := Finset.card_le_card hsub
  rw [translate_card] at hc
  have hc' : ((iteratedSumset Y B).card:ℝ) ≤
      ((smallGrowthTranslate (iteratedSumset X B) c ∩ iteratedSumset (iteratedSumset X B) C).card:ℝ) := by exact_mod_cast hc
  have h1 := Finset.card_union_add_card_inter (smallGrowthTranslate X c) (iteratedSumset X C)
  rw [← sumset_insert,← hinter,translate_card,translate_card] at h1
  have h1' : ((iteratedSumset X (insert c C)).card:ℝ)+(Y.card:ℝ) =
      (X.card:ℝ)+((iteratedSumset X C).card:ℝ) := by exact_mod_cast h1
  have h2 := Finset.card_union_add_card_inter (smallGrowthTranslate (iteratedSumset X B) c) (iteratedSumset (iteratedSumset X B) C)
  rw [← sumset_insert,translate_card] at h2
  have h2' : ((iteratedSumset (iteratedSumset X B) (insert c C)).card:ℝ)+
      ((smallGrowthTranslate (iteratedSumset X B) c ∩ iteratedSumset (iteratedSumset X B) C).card:ℝ) =
      ((iteratedSumset X B).card:ℝ)+((iteratedSumset (iteratedSumset X B) C).card:ℝ) := by exact_mod_cast h2
  nlinarith only [h1', h2', hc', hX, hmin Y hY, congrArg (fun t : ℝ => r*t) h1']

/-- Iterate the increment inequality for an arbitrary finite set of
translates. This is the growth lemma used before the m-fold iteration. -/
theorem petridis {G : Type*} [AddCommGroup G] (X B C : Finset G) (r : ℝ)
    (hX : ((iteratedSumset X B).card:ℝ) = r*(X.card:ℝ))
    (hmin : ∀ Y ⊆ X, r*(Y.card:ℝ) ≤ (iteratedSumset Y B).card) :
    ((iteratedSumset (iteratedSumset X B) C).card:ℝ) ≤ r*((iteratedSumset X C).card:ℝ) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [iteratedSumset]
  | @insert c C hc ih =>
    have h := translate_increment X B C c r hX hmin
    linarith

/-- The small-growth pigeonhole argument, with an explicit finite
polynomial envelope. -/
theorem small_growth (a : ℕ → ℝ) (N : ℕ) (h0 : 0 < a 0)
    (hN : 0 < N) (hcap : a N ≤ (2:ℝ)^N*a 0) :
    ∃ j < N, a (j+1) ≤ 2*a j := by
  by_contra! h
  have hprod : ∀ n ≤ N, (2:ℝ)^n*a 0 ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [pow_succ]
      have hh := ih (by omega)
      have ht := h n (by omega)
      linarith
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have hh := hprod m (by omega)
  have ht := h m (by omega)
  rw [pow_succ] at hcap
  linarith

/-- The m-fold sumset; use B = -Bi for the paper's difference iteration. -/
noncomputable def iterSum {G : Type*} [AddCommGroup G] (B : Finset G) : ℕ → Finset G
  | 0 => {0}
  | m+1 => iteratedSumset B (iterSum B m)

theorem growth_powers {G : Type*} [AddCommGroup G] (X B : Finset G) (r : ℝ)
    (hr : 0 ≤ r) (hX : ((iteratedSumset X B).card:ℝ) = r*(X.card:ℝ))
    (hmin : ∀ Y ⊆ X, r*(Y.card:ℝ) ≤ (iteratedSumset Y B).card) (m : ℕ) :
    ((iteratedSumset X (iterSum B m)).card:ℝ) ≤ r^m*(X.card:ℝ) := by
  classical
  induction m with
  | zero =>
    have he : iteratedSumset X (iterSum B 0) = X := by
      ext z
      simp [iterSum,mem_sumset,eq_comm]
    simp [he]
  | succ m ih =>
    have h := petridis X B (iterSum B m) r hX hmin
    rw [sumset_assoc] at h
    change ((iteratedSumset X (iteratedSumset B (iterSum B m))).card:ℝ) ≤ _
    calc
      _ ≤ r*((iteratedSumset X (iterSum B m)).card:ℝ) := h
      _ ≤ r*(r^m*(X.card:ℝ)) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [pow_succ]; ring

end TrilinearHilbert

/-!
# Slab separation

The anchor multiplication and translated-output separation
arguments, with explicit finite boxes and annular error hypotheses.

## Main declarations

* Results: `anchor_packing`, `annular_difference`, `abs_annular_difference`, `gap_excludes_collision`, `box_count`, `slab_budget`.
-/

namespace TrilinearHilbert

/-- An anchor and a local point give an injective packing of their
sumset when the same-anchor and different-anchor collisions are excluded. This is the step that removes the
third factor of M in the slab count. -/
theorem anchor_packing {G : Type*} [Add G] (A P T : Finset G)
    (near : G → G → Prop) (hrefl : ∀ x, near x x)
    (hwithin : ∀ a ∈ A, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ near (a+p) (a+q))
    (hacross : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ p ∈ P, ∀ q ∈ P, ¬ near (a+p) (b+q))
    (hsub : iteratedSumset A P ⊆ T) :
    A.card * P.card ≤ T.card := by
  classical
  have hi : Set.InjOn (fun x : G × G => x.1+x.2) (↑(A.product P) : Set (G × G)) := by
    intro x hx y hy he
    have hx' := Finset.mem_product.mp (show x ∈ A.product P from hx)
    have hy' := Finset.mem_product.mp (show y ∈ A.product P from hy)
    have hnear : near (x.1+x.2) (y.1+y.2) := by rw [show x.1+x.2 = y.1+y.2 from he]; exact hrefl _
    have ha : x.1 = y.1 := by
      by_contra hn
      exact hacross _ hx'.1 _ hy'.1 hn _ hx'.2 _ hy'.2 hnear
    have hp : x.2 = y.2 := by
      by_contra hn
      apply hwithin _ hx'.1 _ hx'.2 _ hy'.2 hn
      simpa only [ha] using hnear
    exact Prod.ext ha hp
  have hc : (iteratedSumset A P).card = (A.product P).card := Finset.card_image_iff.mpr hi
  rw [card_product'] at hc
  rw [← hc]
  exact Finset.card_le_card hsub

/-- If one of two second-range scales dominates all three other
annular residuals, its translated-output residual stays in the annulus. -/
theorem annular_difference (a b c e μ ν R : ℝ)
    (hμ : 0 < μ) (hν : μ ≤ ν) (hR : 0 < R)
    (ha : μ*R ≤ a) (ha' : a ≤ ν*R)
    (hsmall : |b|+|c|+|e| ≤ μ*R/10) :
    9*μ*R/10 ≤ |a-b+c-e| ∧ |a-b+c-e| ≤ 2*ν*R := by
  have hb := abs_le.mp (show |b| ≤ μ*R/10 by linarith [abs_nonneg c,abs_nonneg e])
  have hc := abs_le.mp (show |c| ≤ μ*R/10 by linarith [abs_nonneg b,abs_nonneg e])
  have he := abs_le.mp (show |e| ≤ μ*R/10 by linarith [abs_nonneg b,abs_nonneg c])
  have herr : |(-b)+c-e| ≤ μ*R/10 := by
    calc
      _ ≤ |(-b)+c|+|e| := compat_abs_sub_le _ _
      _ ≤ |b|+|c|+|e| := by linarith [abs_add_le (-b) c, abs_neg b]
      _ ≤ _ := hsmall
  have hr := abs_le.mp herr
  have hpos : 0 ≤ a-b+c-e := by nlinarith only [ha,hr.1,mul_pos hμ hR]
  rw [abs_of_nonneg hpos]
  constructor <;> nlinarith only [ha,ha',hr.1,hr.2,mul_nonneg (sub_nonneg.mpr hν) hR.le, mul_pos hμ hR]

/-- The largest annular witness may be negative. -/
theorem abs_annular_difference (a b c e μ ν R : ℝ)
    (hμ : 0 < μ) (hν : μ ≤ ν) (hR : 0 < R)
    (ha : μ*R ≤ |a|) (ha' : |a| ≤ ν*R)
    (hsmall : |b|+|c|+|e| ≤ μ*R/10) :
    9*μ*R/10 ≤ |a-b+c-e| ∧ |a-b+c-e| ≤ 2*ν*R := by
  have herr : |(-b)+c-e| ≤ μ*R/10 := by
    calc
      _ ≤ |(-b)+c|+|e| := compat_abs_sub_le _ _
      _ ≤ |b|+|c|+|e| := by linarith [abs_add_le (-b) c,abs_neg b]
      _ ≤ _ := hsmall
  have hupper := abs_add_le a ((-b)+c-e)
  rw [show a+((-b)+c-e)=a-b+c-e by ring] at hupper
  have hlower := compat_abs_sub_le (a-b+c-e) ((-b)+c-e)
  rw [show (a-b+c-e)-((-b)+c-e)=a by ring] at hlower
  constructor <;> nlinarith only [ha,ha',herr,hupper,hlower,
    mul_nonneg (sub_nonneg.mpr hν) hR.le,mul_pos hμ hR]

/-- Use the pure-horizontal gap of Lemma 9.1 to rule out a
collision. -/
theorem gap_excludes_collision {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres) (s : ℤ) (hs : s ∈ D.scales)
    (hocc : (D.tuples s).Nonempty) (res err : ℝ) (n : Fin d → ℤ)
    (hn : progressionShiftBound n D.Q)
    (hlo : 9*D.μ*D.radius s/10 ≤ |res|) (hhi : |res| ≤ 2*D.ν*D.radius s)
    (herr : |err| ≤ D.μ*D.radius s/10)
    (he : res = progressionShift n D.zeta + err) : False := by
  have hr : 0 < D.radius s := by
    unfold ProgressionFamily.radius
    have h := H.radius_pos
    positivity
  have hμν : D.μ ≤ D.ν := H.mu_le.trans H.nu_ge
  have h1 : |res| ≤ |progressionShift n D.zeta|+|err| := by rw [he]; exact abs_add_le _ _
  have h2 : |progressionShift n D.zeta| ≤ |res|+|err| := by
    rw [show progressionShift n D.zeta = res-err by linarith]
    exact compat_abs_sub_le _ _
  apply H.pure_shift_gap s hs hocc n hn
  constructor <;> nlinarith only [hlo,hhi,herr,h1,h2,mul_pos H.mu_pos hr,
    mul_nonneg (sub_nonneg.mpr hμν) hr.le]

/-- The exact finite counting step: assign each indexed output to a
cover box containing it, and use separation to prove injectivity. The assignment is a premise; the slab cover
must be constructed. -/
theorem box_count {A B K : Type*} (T : Finset A) (F : Finset B) (Boxes : Finset K)
    (box : A × B → K) (hbox : ∀ a ∈ T, ∀ b ∈ F, box (a,b) ∈ Boxes)
    (hsep : ∀ a ∈ T, ∀ b ∈ F, ∀ c ∈ T, ∀ e ∈ F, box (a,b) = box (c,e) → a = c ∧ b = e) :
    T.card*F.card ≤ Boxes.card := by
  classical
  have hi : Set.InjOn box (↑(T.product F) : Set (A × B)) := by
    intro x hx y hy he
    have hx' := Finset.mem_product.mp (show x ∈ T.product F from hx)
    have hy' := Finset.mem_product.mp (show y ∈ T.product F from hy)
    obtain ⟨h1,h2⟩ := hsep x.1 hx'.1 x.2 hx'.2 y.1 hy'.1 y.2 hy'.2 he
    exact Prod.ext h1 h2
  have hs : (T.product F).image box ⊆ Boxes := by
    intro k hk
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hk
    exact hbox a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_iff.mpr hi,card_product'] at hc
  exact hc

/-- Combine the two global sumset cover sizes and the local third-box
bound, once the cover boxes have been counted. -/
theorem slab_budget (r L ρ M C : ℝ) (A B K : ℕ)
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hρ : 0 < ρ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hA : (A:ℝ) ≤ r^2*M) (hB : (B:ℝ) ≤ r^2*M)
    (hK : (K:ℝ) ≤ C*r^3*L/ρ) :
    (A:ℝ)*B*K ≤ C*r^7*(L/ρ)*M^2 := by
  calc
    _ ≤ (r^2*M)*(r^2*M)*(C*r^3*L/ρ) := by
      exact mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) hK (by positivity) (by positivity)
    _ = _ := by ring

end TrilinearHilbert

/-!
# Sparse exponent

Lemma 9.1 p.87: optimize the auxiliary powers in the last paragraph. This closes the numerical optimization,
including the large-density case.

## Main declarations

* Results: `sparse_auxiliary_powers`, `sparse_small_density`, `sparse_all_density`.
-/

namespace TrilinearHilbert

/-- The exact choices of auxiliary parameters and their three powers. -/
theorem sparse_auxiliary_powers (δ : ℝ) (hd : 0 < δ) :
    let α := δ^(1/1040:ℝ)
    let κ := α*α
    κ/α = δ^(1/1040:ℝ) ∧
    Real.sqrt α = δ^(1/2080:ℝ) ∧
    α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ) = δ^(1/20:ℝ) := by
  dsimp
  have ha : 0 < δ^(1/1040:ℝ) := Real.rpow_pos_of_pos hd _
  refine ⟨?_, ?_, ?_⟩
  · field_simp [ha.ne']
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd.le]
    congr 1
    norm_num
  · have hk : δ^(1/1040:ℝ)*δ^(1/1040:ℝ) = δ^(2/1040:ℝ) := by
      rw [← Real.rpow_add hd]
      congr 1
      norm_num
    rw [hk, ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le,
        ← Real.rpow_add hd, ← Real.rpow_add hd]
    congr 1
    norm_num

/-- The small-density geometric estimate from p.87 implies the desired
saving with explicit constant 3*C. No bound on the number of scales. -/
theorem sparse_small_density (δ L ell C mass : ℝ)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hL : 1 ≤ L) (hell : 1 ≤ ell) (hC : 0 ≤ C)
    (hgeom : let α := δ^(1/1040:ℝ); let κ := α*α;
      mass ≤ C*(L*κ/α + Real.sqrt (L*α) + ell*L^29*α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ))) :
    mass ≤ 3*C*ell*L^29*δ^(1/2080:ℝ) := by
  let α := δ^(1/1040:ℝ)
  let κ := α*α
  have ha : 0 < α := Real.rpow_pos_of_pos hd _
  have hLn : 0 ≤ L := by linarith
  have helln : 0 ≤ ell := by linarith
  obtain ⟨hfirst,hroot,hlast⟩ := sparse_auxiliary_powers δ hd
  change κ/α = δ^(1/1040:ℝ) at hfirst
  change Real.sqrt α = δ^(1/2080:ℝ) at hroot
  change α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ) = δ^(1/20:ℝ) at hlast
  change mass ≤ C*(L*κ/α + Real.sqrt (L*α) + ell*L^29*α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ)) at hgeom
  have hLp : L ≤ L^29 := by
    calc
      L = L*1 := by ring
      _ ≤ L*L^28 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) (by linarith)
      _ = L^29 := by ring
  have hLe : L ≤ ell*L^29 := by
    calc
      L ≤ L^29 := hLp
      _ = 1*L^29 := by ring
      _ ≤ ell*L^29 := mul_le_mul_of_nonneg_right hell (by positivity)
  have hsqrt : Real.sqrt L ≤ L := by
    have hs := Real.sq_sqrt hLn
    have hs0 := Real.sqrt_nonneg L
    have hs1 : 1 ≤ Real.sqrt L := by
      by_contra! h
      nlinarith [mul_nonneg hs0 (show 0 ≤ 1-Real.sqrt L by linarith)]
    nlinarith [mul_nonneg hs0 (show 0 ≤ Real.sqrt L-1 by linarith)]
  have hpow1 := small_base_power δ (1/2080) (1/1040) hd hd1 (by norm_num)
  have hpow2 := small_base_power δ (1/2080) (1/20) hd hd1 (by norm_num)
  have hmain1 : L*κ/α ≤ ell*L^29*δ^(1/2080:ℝ) := by
    rw [mul_div_assoc, hfirst]
    exact mul_le_mul hLe hpow1 (Real.rpow_nonneg hd.le _) (by positivity)
  have hmain2 : Real.sqrt (L*α) ≤ ell*L^29*δ^(1/2080:ℝ) := by
    rw [Real.sqrt_mul (by linarith : 0 ≤ L), hroot]
    exact mul_le_mul_of_nonneg_right (hsqrt.trans hLe) (Real.rpow_nonneg hd.le _)
  have hmain3 : ell*L^29*α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ) ≤
      ell*L^29*δ^(1/2080:ℝ) := by
    calc
      _ = (ell*L^29)*(α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ)) := by ring
      _ = ell*L^29*δ^(1/20:ℝ) := by rw [hlast]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
  calc
    _ ≤ C*(L*κ/α + Real.sqrt (L*α) + ell*L^29*α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ)) := hgeom
    _ ≤ C*(3*(ell*L^29*δ^(1/2080:ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by ring

/-- The remaining-density argument in the paper: combine the small-density
estimate with the global L bound for normalized mass. -/
theorem sparse_all_density (δ δ0 L ell C mass : ℝ)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hcut : 0 < δ0) (hcut1 : δ0 ≤ 1)
    (hL : 1 ≤ L) (hell : 1 ≤ ell) (hC : 0 ≤ C) (htotal : mass ≤ L)
    (hsmall : δ ≤ δ0 → let α := δ^(1/1040:ℝ); let κ := α*α;
      mass ≤ C*(L*κ/α + Real.sqrt (L*α) + ell*L^29*α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ))) :
    mass ≤ max (3*C) (δ0^(-1/2080:ℝ))*ell*L^29*δ^(1/2080:ℝ) := by
  have hLn : 0 ≤ L := by linarith
  have helln : 0 ≤ ell := by linarith
  by_cases h : δ ≤ δ0
  · have hs := sparse_small_density δ L ell C mass hd hd1 hL hell hC (hsmall h)
    calc
      _ ≤ 3*C*ell*L^29*δ^(1/2080:ℝ) := hs
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) helln)
          (pow_nonneg hLn _)) (Real.rpow_nonneg hd.le _)
  · have hLpos : 0 ≤ L := by linarith
    have hLp : L ≤ ell*L^29 := by
      calc
        L = L*1 := by ring
        _ ≤ L*L^28 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) hLpos
        _ = 1*L^29 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hell (by positivity)
    have hp : δ0^(1/2080:ℝ) ≤ δ^(1/2080:ℝ) :=
      Real.rpow_le_rpow hcut.le (le_of_not_ge h) (by norm_num)
    have hinv : 1 ≤ δ0^(-1/2080:ℝ)*δ^(1/2080:ℝ) := by
      calc
        1 = δ0^(-1/2080:ℝ)*δ0^(1/2080:ℝ) := by
          rw [← Real.rpow_add hcut]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hcut.le _)
    calc
      _ ≤ L := htotal
      _ ≤ ell*L^29 := hLp
      _ = (ell*L^29)*1 := by ring
      _ ≤ (ell*L^29)*(δ0^(-1/2080:ℝ)*δ^(1/2080:ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = δ0^(-1/2080:ℝ)*ell*L^29*δ^(1/2080:ℝ) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) helln)
          (pow_nonneg hLn _)) (Real.rpow_nonneg hd.le _)

end TrilinearHilbert

/-!
# Sparse assembly

Quantitative end of Lemma 9.1. The code connects that premise to sparse tuple
counts and the original positive-power exponent.

## Main declarations

* Results: `combination_tenth_power`, `sparse_log_ge_one`, `sparse_from_geometry`.
-/

namespace TrilinearHilbert

/-- The last-range and translator lower bounds and the slab upper bound
imply the paper's tenth-power estimate. All constants are explicit. -/
theorem combination_tenth_power (ρ δ ell L K M c C q F : ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hell : 0 < ell) (hL : 0 < L)
    (hK : 0 ≤ K) (hM : 0 < M) (hc : 0 < c) (hC : 0 ≤ C)
    (hq : c*ρ/(δ*ell) ≤ q) (hF : c*ρ*M^2/L ≤ F)
    (hslab : q*F ≤ C*K^7*(L/ρ)^8*M^2) :
    ρ^10 ≤ (C/c^2)*δ*ell*K^7*L^9 := by
  have hprod : (c*ρ/(δ*ell))*(c*ρ*M^2/L) ≤ q*F :=
    mul_le_mul hq hF (by positivity) (by linarith [show 0 ≤ c*ρ/(δ*ell) by positivity])
  have h := hprod.trans hslab
  have hfac : 0 < δ*ell*L*ρ^8/M^2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right h hfac.le
  have hleft : (c*ρ/(δ*ell))*(c*ρ*M^2/L)*(δ*ell*L*ρ^8/M^2) = c^2*ρ^10 := by
    field_simp
    <;> ring
  have hright : C*K^7*(L/ρ)^8*M^2*(δ*ell*L*ρ^8/M^2) = C*δ*ell*K^7*L^9 := by
    field_simp
    <;> ring
  rw [hleft,hright] at hmul
  have hh : ρ^10 ≤ C*δ*ell*K^7*L^9/c^2 := by
    apply (le_div_iff₀ (show 0 < c^2 by positivity)).mpr
    simpa [mul_comm] using hmul
  calc
    _ ≤ C*δ*ell*K^7*L^9/c^2 := hh
    _ = _ := by ring

/-- The logarithmic factor really is at least one for the data. -/
theorem sparse_log_ge_one {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres) : 1 ≤ sparseLogFactor D := by
  unfold sparseLogFactor
  have harg : 1 ≤ 2+((d:ℝ)+1)^2*D.ν/D.μ := by
    have hn : 0 ≤ ((d:ℝ)+1)^2*D.ν/D.μ := by
      have hν := H.nu_ge
      have hμ := H.mu_pos
      have hν0 : 0 ≤ D.ν := by linarith
      positivity
    linarith
  have hh := div_nonneg (Real.log_nonneg harg) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith

/-- This covers both small and large density,
provided the geometric inequality on p.87 has been proved uniformly. -/
theorem sparse_from_geometry {d : ℕ} (D : ProgressionFamily d)
    (Cres C δ0 : ℝ) (H : SparseHypotheses D Cres)
    (hC : 0 ≤ C) (hcut : 0 < δ0) (hcut1 : δ0 ≤ 1)
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hgeometry : δ ≤ δ0 → let α := δ^(1/1040:ℝ); let κ := α*α;
      (∑ s ∈ sparseScales D δ, (D.count s:ℝ))/D.M^2 ≤
        C*(D.L*κ/α + Real.sqrt (D.L*α) + sparseLogFactor D*D.L^29*
          α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ))) :
    (∑ s ∈ sparseScales D δ, (D.count s:ℝ)) ≤
      max (3*C) (δ0^(-1/2080:ℝ))*sparseLogFactor D*D.L^29*δ^(1/2080:ℝ)*D.M^2 := by
  have hM : 0 < D.M := by linarith [H.M_ge]
  have hMs : 0 < D.M^2 := by positivity
  let mass := ∑ s ∈ sparseScales D δ, (D.count s:ℝ)
  have ht : mass/D.M^2 ≤ D.L := by
    apply (div_le_iff₀ hMs).mpr
    exact sparse_total_mass D Cres H δ i j hi hj hij
  have h := sparse_all_density δ δ0 D.L (sparseLogFactor D) C (mass/D.M^2)
    hd hd1 hcut hcut1 H.L_ge (sparse_log_ge_one D Cres H) hC ht hgeometry
  exact (div_le_iff₀ hMs).mp h

end TrilinearHilbert

/-!
# Grid approximation

Common fine-grid rounding and perturbation budgets for p.82.

## Main declarations

* Definitions: `gridApproximationRound`.
* Results: `round_divisible`, `shift_error`, `grid_approximation_separation_margin`, `annular_margin`, `abs_annular_margin`, `gap_margin`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

noncomputable def gridApproximationRound (h x : ℝ) : ℝ := 6*h*(Int.floor (x/(6*h)):ℝ)

/-- The multiple of six ensures divisions by 1, 2 and 3 remain on the grid. -/
theorem round_error (h x : ℝ) (hh : 0 < h) :
    |gridApproximationRound h x-x| ≤ 6*h := by
  have hp : 0 < 6*h := by positivity
  have ha := (le_div_iff₀ hp).mp (Int.floor_le (x/(6*h)))
  have hb := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/(6*h)))
  unfold gridApproximationRound
  rw [abs_le]
  constructor <;> nlinarith only [ha,hb,hh]

theorem round_divisible (h x : ℝ) (a : ℤ) (ha : a ∣ (6:ℤ)) (ha0 : a ≠ 0) :
    ∃ z : ℤ, gridApproximationRound h x = (a:ℝ)*h*(z:ℝ) := by
  obtain ⟨k,hk⟩ := ha
  refine ⟨k*Int.floor (x/(6*h)),?_⟩
  have hk' : (6:ℝ) = (a:ℝ)*(k:ℝ) := by exact_mod_cast hk
  unfold gridApproximationRound
  push_cast
  rw [hk']
  ring

/-- Uniform perturbation for all bounded shift indices at once. -/
theorem shift_error {d : ℕ} (n : Fin d → ℤ) (ζ ζ' : Fin d → ℝ)
    (Q e : ℝ) (hQ : 0 ≤ Q) (he : 0 ≤ e) (hn : progressionShiftBound n Q)
    (hz : ∀ j, |ζ' j-ζ j| ≤ e) :
    |progressionShift n ζ'-progressionShift n ζ| ≤ (d:ℝ)*Q*e := by
  have heq : progressionShift n ζ'-progressionShift n ζ = ∑ j, (n j:ℝ)*(ζ' j-ζ j) := by
    simp only [progressionShift,mul_sub,Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ j, |(n j:ℝ)*(ζ' j-ζ j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, Q*e := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hn j) (hz j) (abs_nonneg _) hQ
    _ = _ := by simp; ring

/-- The strict separation margin survives rounding. -/
theorem grid_approximation_separation_margin (x x' s s' y y' Sig R e E : ℝ)
    (hSig : 0 < Sig) (hR : 0 < R)
    (hx : |x'-x| ≤ e) (hy : |y'-y| ≤ e) (hs : |s'-s| ≤ E)
    (hsep : Sig*R < |x-y+s|) (hbudget : 2*e+E ≤ Sig*R/2) :
    Sig/2*R < |x'-y'+s'| := by
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp hy
  have h3 := abs_le.mp hs
  have hdiff : |(x-y+s)-(x'-y'+s')| ≤ 2*e+E := by
    rw [abs_le]
    constructor <;> linarith
  have ht := abs_add_le (x'-y'+s') ((x-y+s)-(x'-y'+s'))
  rw [show x'-y'+s'+(x-y+s-(x'-y'+s'))=x-y+s by ring] at ht
  linarith

/-- Annular witnesses survive with the manuscript's relaxed constants. -/
theorem annular_margin (z z' μ ν R : ℝ)
    (hμ : 0 < μ) (hν : μ ≤ ν) (hR : 0 < R)
    (hlo : μ*R ≤ z) (hhi : z ≤ ν*R) (he : |z'-z| ≤ μ*R/2) :
    μ/2*R ≤ z' ∧ z' ≤ 2*ν*R := by
  have h := abs_le.mp he
  constructor <;> nlinarith only [h.1,h.2,hlo,hhi,mul_nonneg (sub_nonneg.mpr hν) hR.le,mul_pos hμ hR]

/-- Absolute annular margin, with either sign as required by Lemma 9.1(4). -/
theorem abs_annular_margin (z z' μ ν R : ℝ)
    (hμ : 0 < μ) (hν : μ ≤ ν) (hR : 0 < R)
    (hlo : μ*R ≤ |z|) (hhi : |z| ≤ ν*R) (he : |z'-z| ≤ μ*R/2) :
    μ/2*R ≤ |z'| ∧ |z'| ≤ 2*ν*R := by
  have ha := abs_add_le z (z'-z)
  rw [show z+(z'-z)=z' by ring] at ha
  have hb := compat_abs_sub_le z' (z'-z)
  rw [show z'-(z'-z)=z by ring] at hb
  constructor <;> nlinarith only [ha,hb,hlo,hhi,he,
    mul_nonneg (sub_nonneg.mpr hν) hR.le, mul_pos hμ hR]

/-- The original wide gap implies the narrower gap after perturbation. The margins here are [μR/100,100νR] in
original units. -/
theorem gap_margin (x x' μ ν R : ℝ)
    (hμ : 0 < μ) (hν : μ ≤ ν) (hR : 0 < R)
    (hgap : ¬ (μ*R/1000 ≤ |x| ∧ |x| ≤ 1000*ν*R))
    (he : |x'-x| ≤ μ*R/1000) :
    ¬ (μ*R/100 ≤ |x'| ∧ |x'| ≤ 100*ν*R) := by
  intro h
  apply hgap
  have ht := abs_add_le x (x'-x)
  rw [show x+(x'-x)=x' by ring] at ht
  have hu := compat_abs_sub_le x' (x'-x)
  rw [show x'-(x'-x)=x by ring] at hu
  constructor <;> nlinarith only [h.1,h.2,he,ht,hu,mul_pos hμ hR,mul_nonneg (sub_nonneg.mpr hν) hR.le]

end TrilinearHilbert

/-!
# Residual data

Tuple restrictions. Every sparse hypothesis is inherited
by deleting tuples.

## Main declarations

* Definitions: `residualDataRestrict`.
* Results: `restrict_mem`, `pair_occurs_subset`, `incidence_le`, `restrict_hypotheses`, `residual_density`, `edge_matrix_mass`.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

noncomputable def residualDataRestrict {d : ℕ} (D : ProgressionFamily d)
    (keep : ℤ → ProgressionTuple → Prop) : ProgressionFamily d := by
  classical
  exact { D with tuples := fun s => (D.tuples s).filter (keep s) }

theorem restrict_mem {d : ℕ} (D : ProgressionFamily d)
    (keep : ℤ → ProgressionTuple → Prop) (s : ℤ) (a : ProgressionTuple) :
    a ∈ (residualDataRestrict D keep).tuples s ↔ a ∈ D.tuples s ∧ keep s a := by
  classical
  simp [residualDataRestrict]

theorem pair_occurs_subset {d : ℕ} (D : ProgressionFamily d)
    (keep : ℤ → ProgressionTuple → Prop) (i j : ProgressionRole) (a b : ℝ) :
    pairOccurrences (residualDataRestrict D keep) i j a b ⊆ pairOccurrences D i j a b := by
  classical
  intro s hs
  have h := Finset.mem_filter.mp hs
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (show (a,b) ∈ progressionPairSet (residualDataRestrict D keep) i j s from h.2)
  exact Finset.mem_filter.mpr ⟨h.1,Finset.mem_image.mpr ⟨t,((restrict_mem D keep s t).mp ht).1,he⟩⟩

theorem incidence_le {d : ℕ} (D : ProgressionFamily d)
    (keep : ℤ → ProgressionTuple → Prop) (i : ProgressionRole) (a : ℝ) (s : ℤ) :
    labelIncidence (residualDataRestrict D keep) i a s ≤ labelIncidence D i a s := by
  classical
  apply Finset.card_le_card
  intro t ht
  have h := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨((restrict_mem D keep s t).mp h.1).1,h.2⟩

/-- All five assumptions survive arbitrary scale-dependent deletion. -/
theorem restrict_hypotheses {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (keep : ℤ → ProgressionTuple → Prop) :
    SparseHypotheses (residualDataRestrict D keep) Cres gap := by
  classical
  refine {
    core_card := H.core_card
    radius_pos := H.radius_pos
    M_ge := H.M_ge
    L_ge := H.L_ge
    B_ge := H.B_ge
    mu_pos := H.mu_pos
    mu_le := H.mu_le
    nu_ge := H.nu_ge
    label_bound := H.label_bound
    side_nonneg := H.side_nonneg
    side_sum := H.side_sum
    shift_reserve := H.shift_reserve
    separation_reserve := H.separation_reserve
    tuple_labels := ?_
    pair_unique := ?_
    pair_occurs := ?_
    side_incidence := ?_
    separated := ?_
    annular := ?_
    pure_shift_gap := ?_ }
  · intro s hs a ha
    exact H.tuple_labels s hs a ((restrict_mem D keep s a).mp ha).1
  · intro i hi j hj hij s hs t ht a ha b hb h1 h2
    exact H.pair_unique i hi j hj hij s hs t ht a ((restrict_mem D keep s a).mp ha).1
      b ((restrict_mem D keep t b).mp hb).1 h1 h2
  · intro i hi j hj hij a b
    have hc := Finset.card_le_card (pair_occurs_subset D keep i j a b)
    exact (show ((pairOccurrences (residualDataRestrict D keep) i j a b).card:ℝ) ≤
      (pairOccurrences D i j a b).card by exact_mod_cast hc).trans (H.pair_occurs i hi j hj hij a b)
  · intro hc s hs i hi a ha
    have hh := incidence_le D keep i a s
    exact (show (labelIncidence (residualDataRestrict D keep) i a s:ℝ) ≤
      labelIncidence D i a s by exact_mod_cast hh).trans (H.side_incidence hc s hs i hi a ha)
  · intro i hi s hs t ht a ha b hb hab n hn
    exact H.separated i hi s hs t ht a ((restrict_mem D keep s a).mp ha).1
      b ((restrict_mem D keep t b).mp hb).1 hab n hn
  · intro s hs a ha T hT hc l hl
    exact H.annular s hs a ((restrict_mem D keep s a).mp ha).1 T hT hc l hl
  · intro s hs ho n hn
    obtain ⟨a,ha⟩ := ho
    exact H.pure_shift_gap s hs ⟨a,((restrict_mem D keep s a).mp ha).1⟩ n hn

/-- The residual mass directly supplies the simple edge-count bound. -/
theorem residual_density {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (R : Finset ℝ) (κ : ℝ)
    (hm : κ*D.M^2 ≤ ∑ s ∈ S, ((residualDataRestrict D (fun _ a => a i ∈ R)).count s:ℝ)) :
    (κ/D.L)*D.M^2 ≤ ((coloredProgressionsBlockPairs (residualDataRestrict D (fun _ a => a i ∈ R)) S i j).card:ℝ) := by
  exact block_density _ Cres (restrict_hypotheses D Cres H _) S hS i j hi hj hij κ hm

/-- Bridge between the residual pair set and the adjacency
matrix mass used by dependent random choice. -/
theorem edge_matrix_mass {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i j k : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hik : i ≠ k) (hjk : j ≠ k) :
    ((coloredProgressionsBlockPairs D S i j).card:ℝ) = ∑ v, sparseNeighborhoodDegree (graphMatrix
      (blockGraph D Cres H S hS i j k hi hj hk hik hjk)) v := by
  classical
  let U := {u : ℝ // u ∈ D.labels i}
  let V := {v : ℝ // v ∈ D.labels j}
  let G := blockGraph D Cres H S hS i j k hi hj hk hik hjk
  let E := (Finset.univ : Finset (U × V)).filter (fun p => G.adjacent p.1 p.2)
  let f : U × V → ℝ × ℝ := fun p => (p.1.val,p.2.val)
  have hE : E.image f = coloredProgressionsBlockPairs D S i j := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hp
      have hq' := (Finset.mem_filter.mp hq).2
      rw [← he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.1.property,q.2.property⟩,hq'⟩
    · intro hp
      have hp' := Finset.mem_filter.mp hp
      have hm := Finset.mem_product.mp hp'.1
      refine Finset.mem_image.mpr ⟨(⟨p.1,hm.1⟩,⟨p.2,hm.2⟩),?_,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'.2⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hc : (E.image f).card = E.card := Finset.card_image_iff.mpr (fun a _ b _ he => hf he)
  rw [hE] at hc
  rw [hc]
  calc
    _ = ∑ p : U × V, if G.adjacent p.1 p.2 then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp [E]
    _ = _ := by
      simp only [Fintype.sum_prod_type, sparseNeighborhoodDegree, graphMatrix]
      rw [Finset.sum_comm]

end TrilinearHilbert

/-!
# Range accounting

Restricted pair budgets and consecutive mass ranges. The range construction takes a descending list of
distinct occupied scales. It neither splits a scale nor assumes the existence of quartile cuts.

## Main declarations

* Definitions: `rangeMass`.
* Results: `nonfuture_core_pair`, `combination_budget`, `mass_append`, `prefix_cut`, `four_ranges`, `occupied_count`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

/-- A restricted pair of label sets bounds tuple occurrences,
including the multiplicity of a pair across different scales. -/
theorem restricted_pair_mass {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) (A B : Finset ℝ) :
    (∑ s ∈ S, ((residualDataRestrict D (fun _ a => a i ∈ A ∧ a j ∈ B)).count s:ℝ)) ≤
      D.L*(A.card:ℝ)*(B.card:ℝ) := by
  classical
  let E := residualDataRestrict D (fun _ a => a i ∈ A ∧ a j ∈ B)
  have he : coloredProgressionsBlockPairs E S i j ⊆ A.product B := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨s,hs,a,ha,h1,h2⟩ := hp'
    have h := ((restrict_mem D _ s a).mp ha).2
    exact Finset.mem_product.mpr ⟨h1 ▸ h.1,h2 ▸ h.2⟩
  have hc := Finset.card_le_card he
  rw [card_product'] at hc
  have hc' : ((coloredProgressionsBlockPairs E S i j).card:ℝ) ≤ (A.card:ℝ)*(B.card:ℝ) := by exact_mod_cast hc
  calc
    _ ≤ D.L*((coloredProgressionsBlockPairs E S i j).card:ℝ) :=
      block_mass_le_edges E Cres (restrict_hypotheses D Cres H _) S hS i j hi hj hij
    _ ≤ D.L*((A.card:ℝ)*(B.card:ℝ)) := mul_le_mul_of_nonneg_left hc' (by linarith [H.L_ge])
    _ = _ := by ring

/-- The exact nonfuture core/core estimate, with disjoint
nonfuture sets on each block. -/
theorem nonfuture_core_pair {d J : ℕ} (D : ProgressionFamily d)
    (Cres α : ℝ) (H : SparseHypotheses D Cres gap) (hα : 0 ≤ α)
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (S : Fin J → Finset ℤ) (hS : ∀ b, S b ⊆ D.scales)
    (Ai Aj : Fin J → Finset ℝ)
    (hAi : ∀ b, Ai b ⊆ D.labels i) (hAj : ∀ b, Aj b ⊆ D.labels j)
    (hcap : ∀ b, (∑ s ∈ S b, (D.count s:ℝ)) ≤ α*D.M^2) :
    (∑ b : Fin J, ∑ s ∈ S b,
      ((residualDataRestrict D (fun _ a => a i ∈ futureCoversNonfuture J Ai b ∧
        a j ∈ futureCoversNonfuture J Aj b)).count s:ℝ)) ≤ Real.sqrt (D.L*α)*D.M^2 := by
  classical
  let x : Fin J → ℝ := fun b => (futureCoversNonfuture J Ai b).card
  let y : Fin J → ℝ := fun b => (futureCoversNonfuture J Aj b).card
  let m : Fin J → ℝ := fun b => ∑ s ∈ S b,
    ((residualDataRestrict D (fun _ a => a i ∈ futureCoversNonfuture J Ai b ∧
      a j ∈ futureCoversNonfuture J Aj b)).count s:ℝ)
  apply nonfuture_pair_mass m x y α D.L D.M hα (by linarith [H.L_ge])
    (by linarith [H.M_ge]) (fun _ => by dsimp [x]; positivity)
    (fun _ => by dsimp [y]; positivity) (fun _ => by dsimp [m]; positivity)
  · exact (nonfuture_budget J Ai (D.labels i) hAi).trans (H.label_bound i hi)
  · exact (nonfuture_budget J Aj (D.labels j) hAj).trans (H.label_bound j hj)
  · intro b
    apply le_trans _ (hcap b)
    apply Finset.sum_le_sum
    intro s _
    change (((residualDataRestrict D _).tuples s).card:ℝ) ≤ ((D.tuples s).card:ℝ)
    exact Nat.cast_le.mpr (Finset.card_le_card fun x hx => ((restrict_mem D _ s x).mp hx).1)
  · intro b
    exact restricted_pair_mass D Cres H (S b) (hS b) i j hi hj hij _ _

/-- The number of future assignments: one current block, one excluded
role, and one block/subset pair for each of the three core roles. -/
theorem combination_budget (J K : ℕ)
    (C : Finset (Fin J × Fin 4 × (Fin J × Fin K) × (Fin J × Fin K) × (Fin J × Fin K))) :
    C.card ≤ 4*J^4*K^3 := by
  classical
  have h := Finset.card_le_univ C
  simpa [Fintype.card_prod,pow_succ, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

noncomputable def rangeMass {A : Type*} (w : A → ℝ) (xs : List A) : ℝ := (xs.map w).sum

theorem mass_append {A : Type*} (w : A → ℝ) (xs ys : List A) :
    rangeMass w (xs++ys) = rangeMass w xs+rangeMass w ys := by simp [rangeMass]

/-- Stop before the first bin which would exceed the requested mass. The undershoot is at most one bin. No mass is
thrown away. -/
theorem prefix_cut {A : Type*} (w : A → ℝ) (xs : List A) (t δ : ℝ)
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hw : ∀ a ∈ xs, 0 ≤ w a ∧ w a ≤ δ)
    (hm : t ≤ rangeMass w xs) :
    ∃ P R : List A, xs = P++R ∧ t-δ ≤ rangeMass w P ∧ rangeMass w P ≤ t := by
  induction xs generalizing t with
  | nil =>
    have he : t = 0 := le_antisymm (by simpa [rangeMass] using hm) ht
    exact ⟨[],[],rfl,by simp [rangeMass,he,hδ],by simp [rangeMass,he]⟩
  | cons a xs ih =>
    have ha := hw a (by simp)
    by_cases h : w a ≤ t
    · have hm' : t-w a ≤ rangeMass w xs := by
        simp only [rangeMass,List.map_cons,List.sum_cons] at hm ⊢
        linarith
      obtain ⟨P,R,he,hlo,hhi⟩ := ih (t-w a) (sub_nonneg.mpr h)
        (fun b hb => hw b (by simp [hb])) hm'
      refine ⟨a::P,R,?_,?_,?_⟩
      · simp [he]
      · simp only [rangeMass,List.map_cons,List.sum_cons] at hlo ⊢
        linarith
      · simp only [rangeMass,List.map_cons,List.sum_cons] at hhi ⊢
        linarith
    · exact ⟨[],a::xs,rfl,by simp [rangeMass] <;> linarith [ha.2],by simpa [rangeMass] using ht⟩

/-- Four ordered ranges, using three prefix cuts. With δ ≤ total/8,
each of the four ranges carries at least one eighth of the total. This alternative to discarding
quartile-crossing bins retains all bins. -/
theorem four_ranges {α : Type*} (w : α → ℝ) (xs : List α) (δ : ℝ)
    (hδ : 0 ≤ δ) (hw : ∀ a ∈ xs, 0 ≤ w a ∧ w a ≤ δ)
    (hm : 8*δ ≤ rangeMass w xs) :
    ∃ A B C F : List α, xs = A++B++C++F ∧
      rangeMass w xs/8 ≤ rangeMass w A ∧ rangeMass w xs/8 ≤ rangeMass w B ∧
      rangeMass w xs/8 ≤ rangeMass w C ∧ rangeMass w xs/8 ≤ rangeMass w F := by
  let T := rangeMass w xs
  have hT : 0 ≤ T := by dsimp [T]; linarith
  obtain ⟨A,R,hAR,hA,hA'⟩ := prefix_cut w xs (T/4) δ (by positivity) hδ hw (by dsimp [T]; linarith)
  have hR : T = rangeMass w A+rangeMass w R := by dsimp [T]; rw [hAR,mass_append]
  have hwR : ∀ a ∈ R, 0 ≤ w a ∧ w a ≤ δ := by
    intro a ha
    apply hw a
    rw [hAR]
    exact List.mem_append.mpr (Or.inr ha)
  obtain ⟨B,S,hBS,hB,hB'⟩ := prefix_cut w R (T/4) δ (by positivity) hδ hwR (by linarith)
  have hS : rangeMass w R = rangeMass w B+rangeMass w S := by rw [hBS,mass_append]
  have hwS : ∀ a ∈ S, 0 ≤ w a ∧ w a ≤ δ := by
    intro a ha
    apply hwR a
    rw [hBS]
    exact List.mem_append.mpr (Or.inr ha)
  obtain ⟨C,F,hCF,hC,hC'⟩ := prefix_cut w S (T/4) δ (by positivity) hδ hwS (by linarith)
  have hF : rangeMass w S = rangeMass w C+rangeMass w F := by rw [hCF,mass_append]
  change 8*δ ≤ T at hm
  refine ⟨A,B,C,F,?_,?_,?_,?_,?_⟩
  · rw [hAR,hBS,hCF]
    simp [List.append_assoc]
  · change T/8 ≤ _; linarith
  · change T/8 ≤ _; linarith
  · change T/8 ≤ _; linarith
  · change T/8 ≤ _; linarith

/-- Mass lower bounds imply occupied-bin counts at the cap. -/
theorem occupied_count {A : Type*} (w : A → ℝ) (S : Finset A)
    (δ M ρ : ℝ) (hδ : 0 < δ) (hM : 0 < M)
    (hw : ∀ s ∈ S, w s ≤ δ*M^2) (hm : ρ*M^2/8 ≤ ∑ s ∈ S, w s) :
    ρ/(8*δ) ≤ (S.card:ℝ) := by
  have hc : (∑ s ∈ S, w s) ≤ (S.card:ℝ)*(δ*M^2) := by
    calc
      _ ≤ ∑ _s ∈ S, δ*M^2 := Finset.sum_le_sum hw
      _ = _ := by simp
  apply (div_le_iff₀ (show 0 < 8*δ by positivity)).mpr
  refine le_of_mul_le_mul_right ?_ (show 0 < M^2 by positivity)
  nlinarith only [hm,hc]

end TrilinearHilbert

/-!
# Finite neighborhoods

Finite neighborhoods on a common real grid. Overlapping lattice images are allowed.

## Main declarations

* Definitions: `neighborhoodBox`, `neighborhoodLinear`, `neighborhoodU`, `neighborhoodUAux`.
* Results: `interval_split`, `dilation_cover`, `dilation_card`, `odd_small_growth`, `numeric_cutoff`, `neighborhood_small_growth`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

noncomputable def neighborhoodBox {n : ℕ} (w : Fin n → ℤ) (t : ℤ) : Finset (Fin n → ℤ) := by
  classical
  exact Fintype.piFinset (fun j => Finset.Icc (-(t*w j)) (t*w j))

theorem neighborhood_mem_box {n : ℕ} (w : Fin n → ℤ) (t : ℤ) (x : Fin n → ℤ) :
    x ∈ neighborhoodBox w t ↔ ∀ j, |x j| ≤ t*w j := by
  classical
  unfold neighborhoodBox
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc,abs_le]

noncomputable def neighborhoodLinear {n : ℕ} (lam : Fin n → ℝ) (x : Fin n → ℤ) : ℝ :=
  ∑ j, (x j:ℝ)*lam j

noncomputable def neighborhoodU {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ) (t : ℤ) : Finset ℝ := by
  classical
  exact (neighborhoodBox w t).image (neighborhoodLinear lam)

/-- Paper neighborhood: first coordinate is the scalar grid coordinate;
all remaining coordinates have horizontal width N and weight 6ζ. -/
noncomputable def neighborhoodUAux {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ) (N K t : ℤ) : Finset ℝ :=
  neighborhoodU (Fin.cases K (fun _ : Fin d => N)) (Fin.cases h (fun j : Fin d => 6*ζ j)) t

theorem neighborhood_zero {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ) (t : ℤ)
    (ht : 0 ≤ t) (hw : ∀ j, 0 ≤ w j) : (0:ℝ) ∈ neighborhoodU w lam t := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨fun _ => 0, (neighborhood_mem_box w t _).mpr ?_, ?_⟩
  · intro j
    simpa using mul_nonneg ht (hw j)
  · simp [neighborhoodLinear]

theorem neighborhood_neg {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ) (t : ℤ)
    (a : ℝ) (ha : a ∈ neighborhoodU w lam t) : -a ∈ neighborhoodU w lam t := by
  classical
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  refine Finset.mem_image.mpr ⟨fun j => -x j,(neighborhood_mem_box w t _).mpr ?_,?_⟩
  · intro j
    simpa only [abs_neg] using (neighborhood_mem_box w t x).mp hx j
  · simp [neighborhoodLinear,Finset.sum_neg_distrib]

theorem neighborhood_add {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ) (s t : ℤ)
    (a b : ℝ) (ha : a ∈ neighborhoodU w lam s) (hb : b ∈ neighborhoodU w lam t) :
    a+b ∈ neighborhoodU w lam (s+t) := by
  classical
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  refine Finset.mem_image.mpr ⟨fun j => x j+y j,(neighborhood_mem_box w (s+t) _).mpr ?_,?_⟩
  · intro j
    have h1 := (neighborhood_mem_box w s x).mp hx j
    have h2 := (neighborhood_mem_box w t y).mp hy j
    exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add h1 h2)
  · simp only [neighborhoodLinear,Int.cast_add,add_mul,Finset.sum_add_distrib]

/-- One integer interval is covered by the translates centered at a*k
for -t ≤ k ≤ t. The zero-width case is included. -/
theorem interval_split (a t x : ℤ) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hx : |x| ≤ t*a) : ∃ k r : ℤ, |k| ≤ t ∧ |r| ≤ a ∧ x = a*k+r := by
  by_cases hz : a = 0
  · subst a
    simp at hx
    exact ⟨0,0,by simpa using ht,by simp,by simp [hx]⟩
  have ha' : 0 < (a:ℝ) := by
    have hp : 0 < a := by omega
    exact_mod_cast hp
  let k := Int.floor ((x:ℝ)/(a:ℝ))
  have hx' : |(x:ℝ)| ≤ (t:ℝ)*(a:ℝ) := by exact_mod_cast hx
  have hlow := (le_div_iff₀ ha').mp (Int.floor_le ((x:ℝ)/(a:ℝ)))
  have hhigh := (div_lt_iff₀ ha').mp (Int.lt_floor_add_one ((x:ℝ)/(a:ℝ)))
  have hk1 : -t ≤ k := by
    apply Int.le_floor.mpr
    apply (le_div_iff₀ ha').mpr
    push_cast
    linarith [(abs_le.mp hx').1]
  have hk2 : k ≤ t := by
    have hh : (k:ℝ) ≤ (t:ℝ) := by
      refine le_of_mul_le_mul_right ?_ ha'
      exact hlow.trans (abs_le.mp hx').2
    exact_mod_cast hh
  refine ⟨k,x-a*k,abs_le.mpr ⟨hk1,hk2⟩,?_,by ring⟩
  have hr : |(x:ℝ)-(a:ℝ)*(k:ℝ)| ≤ (a:ℝ) := by
    rw [abs_le]
    dsimp [k]
    constructor <;> nlinarith only [hlow,hhigh,ha']
  exact_mod_cast hr

/-- Dilation cover, with at most (2t+1)^n centers. No injectivity
of the linear image is assumed. This is the finite grid cover on p.85. -/
theorem dilation_cover {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (t : ℕ) (hw : ∀ j, 0 ≤ w j) :
    ∃ C : Finset ℝ, C.card ≤ (2*t+1)^n ∧
      neighborhoodU w lam (t:ℤ) ⊆ iteratedSumset C (neighborhoodU w lam 1) := by
  classical
  let C := neighborhoodU (fun _ : Fin n => 1) (fun j => (w j:ℝ)*lam j) (t:ℤ)
  refine ⟨C,?_,?_⟩
  · calc
      C.card ≤ (neighborhoodBox (fun _ : Fin n => 1) (t:ℤ)).card := Finset.card_image_le
      _ = (2*t+1)^n := by
        unfold neighborhoodBox
        rw [Fintype.card_piFinset]
        have he : (Finset.Icc (-(t:ℤ)) (t:ℤ)).card = 2*t+1 := by rw [Int.card_Icc]; omega
        simp [he]
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hs : ∀ j, ∃ k r : ℤ, |k| ≤ (t:ℤ) ∧ |r| ≤ w j ∧ x j = w j*k+r :=
      fun j => interval_split (w j) t (x j) (hw j) (by positivity) ((neighborhood_mem_box w _ x).mp hx j)
    choose k r hk hr he using hs
    refine (mem_sumset C (neighborhoodU w lam 1) _).mpr ⟨neighborhoodLinear (fun j => (w j:ℝ)*lam j) k,?_,neighborhoodLinear lam r,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨k,(neighborhood_mem_box _ _ k).mpr (by simpa using hk),rfl⟩
    · exact Finset.mem_image.mpr ⟨r,(neighborhood_mem_box _ _ r).mpr (by simpa using hr),rfl⟩
    · unfold neighborhoodLinear
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [he j]
      push_cast
      ring

/-- The dilation cover gives the polynomial cardinal growth bound. -/
theorem dilation_card {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (t : ℕ) (hw : ∀ j, 0 ≤ w j) :
    (neighborhoodU w lam (t:ℤ)).card ≤ (2*t+1)^n*(neighborhoodU w lam 1).card := by
  obtain ⟨C,hC,hsub⟩ := dilation_cover w lam t hw
  calc
    _ ≤ (iteratedSumset C (neighborhoodU w lam 1)).card := Finset.card_le_card hsub
    _ ≤ (C.product (neighborhoodU w lam 1)).card := Finset.card_image_le
    _ ≤ _ := by rw [card_product']; exact Nat.mul_le_mul_right _ hC

/-- Select an odd small-growth scale, once the elementary numerical
cutoff (4N+3)^n ≤ 2^N is established. This premise is explicit. -/
theorem odd_small_growth {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (N : ℕ) (hN : 0 < N) (hw : ∀ j, 0 ≤ w j)
    (hcut : (4*N+3)^n ≤ 2^N) :
    ∃ j < N, ((neighborhoodU w lam (2*(j:ℤ)+3)).card:ℝ) ≤
      2*((neighborhoodU w lam (2*(j:ℤ)+1)).card:ℝ) := by
  let a : ℕ → ℝ := fun j => (neighborhoodU w lam (2*(j:ℤ)+1)).card
  have h0 : 0 < a 0 := by
    have hz := neighborhood_zero w lam 1 (by norm_num) hw
    have hh := Finset.card_pos.mpr (show (neighborhoodU w lam 1).Nonempty from ⟨0,hz⟩)
    simpa [a] using (show 0 < ((neighborhoodU w lam 1).card:ℝ) by exact_mod_cast hh)
  have hc := dilation_card w lam (2*N+1) hw
  have hc' : (neighborhoodU w lam (2*(N:ℤ)+1)).card ≤ 2^N*(neighborhoodU w lam 1).card := by
    have hh : (2*(2*N+1)+1)^n = (4*N+3)^n := by congr 1 <;> omega
    rw [hh] at hc
    have h := hc.trans (Nat.mul_le_mul_right _ hcut)
    simpa using h
  have hcap : a N ≤ (2:ℝ)^N*a 0 := by
    dsimp [a]
    try rw [show (2*((0:ℕ):ℤ)+1) = 1 by norm_num]
    exact_mod_cast hc'
  obtain ⟨j,hj,hg⟩ := small_growth a N h0 hN hcap
  refine ⟨j,hj,?_⟩
  have he : (2*((j:ℤ)+1)+1) = 2*(j:ℤ)+3 := by ring
  simpa [a,he] using hg

/-- A quadratic search length suffices; the exponential loss is used
only to find one small-growth radius. -/
theorem numeric_cutoff (d : ℕ) :
    (4*(50*(d+1)^2)+3)^(d+1) ≤ 2^(50*(d+1)^2) := by
  have h : ∀ k : ℕ, 200*(k+1)^2+3 ≤ 2^(50*(k+1)) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      calc
        _ ≤ 4*(200*(k+1)^2+3) := by nlinarith [Nat.zero_le (k^2), Nat.zero_le k]
        _ ≤ 4*2^(50*(k+1)) := Nat.mul_le_mul_left 4 ih
        _ ≤ 2^50*2^(50*(k+1)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by rw [← pow_add]; congr 1 <;> omega
  have hh : 4*(50*(d+1)^2)+3 ≤ 2^(50*(d+1)) := by simpa [show 4*(50*(d+1)^2)+3=200*(d+1)^2+3 by ring] using h d
  calc
    _ ≤ (2^(50*(d+1)))^(d+1) := pow_le_pow_left₀ (by positivity) hh _
    _ = _ := by rw [← pow_mul]; congr 1 <;> ring

/-- The odd radius is at most 100(d+1)^2, as required by p.85. -/
theorem neighborhood_small_growth {d : ℕ} (w : Fin (d+1) → ℤ)
    (lam : Fin (d+1) → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ H : ℕ, 1 ≤ H ∧ H ≤ 100*(d+1)^2 ∧
      ((neighborhoodU w lam ((H:ℤ)+2)).card:ℝ) ≤ 2*((neighborhoodU w lam H).card:ℝ) := by
  obtain ⟨j,hj,hg⟩ := odd_small_growth w lam (50*(d+1)^2) (by positivity) hw (numeric_cutoff d)
  refine ⟨2*j+1,by omega,?_,?_⟩
  · omega
  · push_cast
    convert hg using 2 <;> ring

end TrilinearHilbert

/-!
# Sumset covers

Extract covers from finite additive growth, including the
anchor amplification that eliminates the third label-cardinality factor.

## Main declarations

* Results: `anchor_piece`, `growth_packing`, `sumset_cover`, `local_third_bound`.
-/

namespace TrilinearHilbert

/-- One anchor piece contains at least |X|/|A| points. No disjointness
of the anchor translates is needed for this pigeonhole argument. -/
theorem anchor_piece (A U X : Finset ℝ) (hX : X.Nonempty)
    (hcover : X ⊆ iteratedSumset A U) :
    ∃ a ∈ A, ∃ Y : Finset ℝ, Y ⊆ X ∧ Y ⊆ smallGrowthTranslate U a ∧
      (X.card:ℝ) ≤ (A.card:ℝ)*(Y.card:ℝ) := by
  classical
  let Y := fun a : ℝ => X.filter (fun x => x-a ∈ U)
  have hc (x : ℝ) (hx : x ∈ X) : ∃ a ∈ A, x ∈ Y a := by
    obtain ⟨a,ha,u,hu,he⟩ := (mem_sumset A U x).mp (hcover hx)
    exact ⟨a,ha,Finset.mem_filter.mpr ⟨hx,by rw [show x-a=u by linarith]; exact hu⟩⟩
  have hAn : A.Nonempty := by
    obtain ⟨x,hx⟩ := hX
    obtain ⟨a,ha,_⟩ := hc x hx
    exact ⟨a,ha⟩
  have hsum : (X.card:ℝ) ≤ ∑ a ∈ A, ((Y a).card:ℝ) := by
    calc
      _ = ∑ _x ∈ X, (1:ℝ) := by simp
      _ ≤ ∑ x ∈ X, ∑ a ∈ A, if x ∈ Y a then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨a,ha,hxa⟩ := hc x hx
        have h := Finset.single_le_sum (f := fun b => if x ∈ Y b then (1:ℝ) else 0)
          (fun b _ => by split_ifs <;> norm_num) ha
        simpa [hxa] using h
      _ = ∑ a ∈ A, ∑ x ∈ X, if x ∈ Y a then (1:ℝ) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_filter]
        have he : X.filter (fun x => x ∈ Y a) = Y a := by
          ext x
          simp [Y]
        simp [he]
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image A (fun a => ((Y a).card:ℝ)) hAn
  refine ⟨a,ha,Y a,Finset.filter_subset _ _,?_,?_⟩
  · intro x hx
    have hu := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨x-a,hu,by ring⟩
  · exact hsum.trans (by
      calc
        _ ≤ ∑ _b ∈ A, ((Y a).card:ℝ) := Finset.sum_le_sum hmax
        _ = _ := by simp)

/-- The resulting packing count is derived from finite sets. -/
theorem growth_packing (X Y B P U : Finset ℝ) (m : ℕ) (r : ℝ)
    (hY : Y ⊆ X) (hP : P ⊆ iterSum B m)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p-q ∉ U)
    (hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ U)
    (hgrowth : ((iteratedSumset X ((iterSum B m).image Neg.neg)).card:ℝ) ≤ r^m*(X.card:ℝ)) :
    (P.card:ℝ)*(Y.card:ℝ) ≤ r^m*(X.card:ℝ) := by
  classical
  let W := fun p : ℝ => smallGrowthTranslate Y (-p)
  have hsub : ∀ p ∈ P, W p ⊆ iteratedSumset X ((iterSum B m).image Neg.neg) := by
    intro p hp x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (mem_sumset _ _ _).mpr ⟨y,hY hy,-p,Finset.mem_image.mpr ⟨p,hP hp,rfl⟩,rfl⟩
  have hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (W p) (W q) := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hyY,he⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hzY,hf⟩ := Finset.mem_image.mp hy
    apply hsep p hp q hq hpq
    rw [show p-q=y-z by linarith]
    exact hYdiff y hyY z hzY
  have hh := disjoint_witness_budget P _ W hsub hd
  have hs : (∑ p ∈ P, ((W p).card:ℝ)) = (P.card:ℝ)*(Y.card:ℝ) := by
    simp [W,translate_card]
  rw [hs] at hh
  exact hh.trans hgrowth

/-- A maximal packing yields the sumset cover with the paper's
single factor M, provided the minimal-growth estimate has been supplied. Unlike an assumed cover, its centers
are constructed by finite induction. -/
theorem sumset_cover (X Y B U : Finset ℝ) (m : ℕ) (r M : ℝ)
    (hX : X.Nonempty) (hM : 0 < M) (hY : Y ⊆ X)
    (hsize : (X.card:ℝ) ≤ M*(Y.card:ℝ))
    (hzero : (0:ℝ) ∈ U) (hsym : ∀ x ∈ U, -x ∈ U)
    (hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ U)
    (hgrowth : ((iteratedSumset X ((iterSum B m).image Neg.neg)).card:ℝ) ≤ r^m*(X.card:ℝ))
    (hr : 0 ≤ r) :
    ∃ P : Finset ℝ, P ⊆ iterSum B m ∧ (P.card:ℝ) ≤ r^m*M ∧
      iterSum B m ⊆ iteratedSumset P U := by
  classical
  obtain ⟨P,hP,hsep,hcover⟩ := finite_packing (iterSum B m)
    (fun p q => p-q ∈ U) (fun p => by simpa using hzero)
    (fun p q h => by rw [show q-p= -(p-q) by ring]; exact hsym _ h)
  have hp := growth_packing X Y B P U m r hY hP hsep hYdiff hgrowth
  have hYpos : 0 < (Y.card:ℝ) := by
    have hXpos : 0 < (X.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hM.le hn
    linarith
  have hbound : (P.card:ℝ) ≤ r^m*M := by
    refine le_of_mul_le_mul_right ?_ hYpos
    calc
      _ ≤ r^m*(X.card:ℝ) := hp
      _ ≤ r^m*(M*(Y.card:ℝ)) := mul_le_mul_of_nonneg_left hsize (pow_nonneg hr _)
      _ = _ := by ring
  refine ⟨P,hP,hbound,?_⟩
  intro x hx
  obtain ⟨p,hp,hxp⟩ := hcover x hx
  exact (mem_sumset P U x).mpr ⟨p,hp,x-p,hxp,by ring⟩

/-- The local third-coordinate packing costs only r³ L/ρ rather than
r³ M. It uses the anchor product injection into a global packing. -/
theorem local_third_bound (A P G : Finset ℝ) (r L ρ M c : ℝ)
    (hc : 0 < c) (hρ : 0 < ρ) (hL : 0 < L) (hM : 0 < M) (hr : 0 ≤ r)
    (hA : c*ρ*M/L ≤ (A.card:ℝ))
    (hG : (G.card:ℝ) ≤ r^3*M) (hprod : A.card*P.card ≤ G.card) :
    (P.card:ℝ) ≤ r^3*L/(c*ρ) := by
  have hp : (A.card:ℝ)*(P.card:ℝ) ≤ (G.card:ℝ) := by exact_mod_cast hprod
  have hh := (mul_le_mul_of_nonneg_right hA (show 0 ≤ (P.card:ℝ) by positivity)).trans (hp.trans hG)
  have hfac : 0 < c*ρ*M/L := by positivity
  apply (le_div_iff₀ (show 0 < c*ρ by positivity)).mpr
  have hmul := (div_le_iff₀ hL).mp (show (c*ρ*M)*(P.card:ℝ)/L ≤ r^3*M by simpa [div_mul_eq_mul_div] using hh)
  refine le_of_mul_le_mul_right ?_ hM
  nlinarith only [hmul]

end TrilinearHilbert

/-!
# Output geometry

Progression residuals and the final geometry
interface.

## Main declarations

* Definitions: `outputGeometryForm`, `outputGeometryResidual`.
* Results: `residual_difference`, `output_annulus`, `box_linear_identity`, `no_box_collision`, `combination_from_boxes`.
-/

namespace TrilinearHilbert

noncomputable def outputGeometryForm (T : Finset ProgressionRole) (l : ProgressionRole) (a : ProgressionTuple) : ℝ :=
  ∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i

noncomputable def outputGeometryResidual {d : ℕ} (D : ProgressionFamily d) (T : Finset ProgressionRole)
    (l : ProgressionRole) (a : ProgressionTuple) (n : Fin d → ℤ) : ℝ :=
  outputGeometryForm T l a+36*progressionShift n D.zeta

/-- The residual identity on translated outputs. -/
theorem residual_difference {d : ℕ} (D : ProgressionFamily d) (T : Finset ProgressionRole)
    (l : ProgressionRole) (a b f g : ProgressionTuple) (n1 n2 n3 n4 : Fin d → ℤ) :
    outputGeometryResidual D T l (fun i => a i-b i+f i-g i) (fun j => n1 j-n2 j+n3 j-n4 j) =
      outputGeometryResidual D T l a n1-outputGeometryResidual D T l b n2+
        outputGeometryResidual D T l f n3-outputGeometryResidual D T l g n4 := by
  unfold outputGeometryResidual outputGeometryForm
  rw [four_shift]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

/-- All three smaller residuals must fit the required reserve. -/
theorem output_annulus {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres) (T : Finset ProgressionRole) (l : ProgressionRole)
    (a b f g : ProgressionTuple) (n1 n2 n3 n4 : Fin d → ℤ) (s : ℤ)
    (hlo : D.μ*D.radius s ≤ outputGeometryResidual D T l a n1)
    (hhi : outputGeometryResidual D T l a n1 ≤ D.ν*D.radius s)
    (hsmall : |outputGeometryResidual D T l b n2|+|outputGeometryResidual D T l f n3|+
      |outputGeometryResidual D T l g n4| ≤ D.μ*D.radius s/10) :
    9*D.μ*D.radius s/10 ≤ |outputGeometryResidual D T l (fun i => a i-b i+f i-g i)
      (fun j => n1 j-n2 j+n3 j-n4 j)| ∧
    |outputGeometryResidual D T l (fun i => a i-b i+f i-g i)
      (fun j => n1 j-n2 j+n3 j-n4 j)| ≤ 2*D.ν*D.radius s := by
  have hr : 0 < D.radius s := by unfold ProgressionFamily.radius; have h := H.radius_pos; positivity
  rw [residual_difference]
  exact annular_difference _ _ _ _ D.μ D.ν (D.radius s) H.mu_pos (H.mu_le.trans H.nu_ge) hr hlo hhi hsmall

/-- Same-box membership gives a pure shift plus the sum of the scalar
errors. The role coefficient is an integer, so no division of a shift
is hidden in this step. -/
theorem box_linear_identity {d : ℕ} (D : ProgressionFamily d)
    (T : Finset ProgressionRole) (l : ProgressionRole) (x : ProgressionTuple)
    (n : ProgressionRole → Fin d → ℤ) (u : ProgressionTuple) (m : Fin d → ℤ)
    (hx : ∀ i ∈ T, x i=6*progressionShift (n i) D.zeta+u i) :
    outputGeometryResidual D T l x m =
      progressionShift (fun j => 6*(∑ i ∈ T, ((i.val:ℤ)-(l.val:ℤ))*n i j)+36*m j) D.zeta+
      outputGeometryForm T l u := by
  have hform : outputGeometryForm T l x =
      6*(∑ j : Fin d, (∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ))*D.zeta j)+outputGeometryForm T l u := by
    unfold outputGeometryForm
    calc
      _ = ∑ i ∈ T, (((i.val:ℝ)-(l.val:ℝ))*(6*progressionShift (n i) D.zeta+u i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hx i hi]
      _ = 6*(∑ i ∈ T, ∑ j : Fin d, (((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ))*D.zeta j)+
        ∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*u i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold progressionShift
        have he : ((i.val:ℝ)-(l.val:ℝ))*(6*∑ j, (n i j:ℝ)*D.zeta j) =
            ∑ j, 6*(((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ))*D.zeta j := by
          rw [← mul_assoc,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [mul_add,he]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
  unfold outputGeometryResidual
  rw [hform]
  have hshift : progressionShift (fun j => 6*(∑ i ∈ T, ((i.val:ℤ)-(l.val:ℤ))*n i j)+36*m j) D.zeta =
      6*(∑ j : Fin d, (∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ))*D.zeta j)+36*progressionShift m D.zeta := by
    unfold progressionShift
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hshift]
  ring

/-- Main different-translator contradiction: combine the actual
annular identity with the same-box shift witness and the pure gap. -/
theorem no_box_collision {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres) (s : ℤ) (hs : s ∈ D.scales)
    (hocc : (D.tuples s).Nonempty) (T : Finset ProgressionRole) (l : ProgressionRole)
    (a b f g : ProgressionTuple) (n1 n2 n3 n4 : Fin d → ℤ)
    (hlo : D.μ*D.radius s ≤ outputGeometryResidual D T l a n1)
    (hhi : outputGeometryResidual D T l a n1 ≤ D.ν*D.radius s)
    (hsmall : |outputGeometryResidual D T l b n2|+|outputGeometryResidual D T l f n3|+
      |outputGeometryResidual D T l g n4| ≤ D.μ*D.radius s/10)
    (n : ProgressionRole → Fin d → ℤ) (u : ProgressionTuple)
    (hx : ∀ i ∈ T, a i-b i+f i-g i=6*progressionShift (n i) D.zeta+u i)
    (hn : progressionShiftBound (fun j => 6*(∑ i ∈ T, ((i.val:ℤ)-(l.val:ℤ))*n i j)+
        36*(n1 j-n2 j+n3 j-n4 j)) D.Q)
    (hu : |outputGeometryForm T l u| ≤ D.μ*D.radius s/10) : False := by
  obtain ⟨ha,hb⟩ := output_annulus D Cres H T l a b f g n1 n2 n3 n4 s hlo hhi hsmall
  exact gap_excludes_collision D Cres H s hs hocc _ _ _ hn ha hb hu
    (box_linear_identity D T l _ n u _ hx)

theorem combination_from_boxes {A B K : Type*} (T : Finset A) (F : Finset B)
    (Boxes : Finset K) (box : A × B → K)
    (hbox : ∀ a ∈ T, ∀ b ∈ F, box (a,b) ∈ Boxes)
    (hsep : ∀ a ∈ T, ∀ b ∈ F, ∀ c ∈ T, ∀ e ∈ F, box (a,b)=box (c,e) → a=c ∧ b=e)
    (ρ δ ell L K1 M c C : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) (hell : 0 < ell)
    (hL : 0 < L) (hK : 0 ≤ K1) (hM : 0 < M) (hc : 0 < c) (hC : 0 ≤ C)
    (hq : c*ρ/(δ*ell) ≤ (T.card:ℝ)) (hF : c*ρ*M^2/L ≤ (F.card:ℝ))
    (hslab : (Boxes.card:ℝ) ≤ C*K1^7*(L/ρ)^8*M^2) :
    ρ^10 ≤ (C/c^2)*δ*ell*K1^7*L^9 := by
  have hb := box_count T F Boxes box hbox hsep
  have hb' : (T.card:ℝ)*(F.card:ℝ) ≤ (Boxes.card:ℝ) := by exact_mod_cast hb
  exact combination_tenth_power ρ δ ell L K1 M c C T.card F.card
    hρ hδ hell hL hK hM hc hC hq hF (hb'.trans hslab)

end TrilinearHilbert

/-!
# Lemma 9.1: the separation of the ranges

## Main declarations

* Definitions: `UniformGeometryStatement`.
* Results: `geometry_accounting`, `sparse_from_uniform_geometry`, `powered_from_sparse`.
-/

namespace TrilinearHilbert

/-- Sum the combination masses and substitute the two construction
budgets. The factor L^29 is derived, rather than assumed. -/
theorem geometry_accounting {I : Type*} (S : Finset I) (ρ : I → ℝ)
    (mass L ell α κ δ J K C0 C1 C2 : ℝ)
    (hL : 1 ≤ L) (hell : 1 ≤ ell) (hα : 0 < α) (hκ : 0 < κ) (hδ : 0 < δ)
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hc0 : 0 ≤ C0) (hc1 : 0 ≤ C1) (hc2 : 0 ≤ C2)
    (hJcap : J ≤ C0*L/α) (hKcap : K ≤ C1*(L/κ)^6)
    (hcount : (S.card:ℝ) ≤ 4*J^4*K^3)
    (hρ : ∀ i ∈ S, ρ i ≤ C2*ell*K*L*δ^(1/10:ℝ))
    (hm : mass ≤ 4*J*κ+6*Real.sqrt (L*α)+∑ i ∈ S, ρ i) :
    mass ≤ 4*C0*(L*κ/α)+6*Real.sqrt (L*α)+
      (4*C2*C0^4*C1^4)*ell*L^29/(α^4*κ^24)*δ^(1/10:ℝ) := by
  have hL0 : 0 ≤ L := by linarith
  have he0 : 0 ≤ ell := by linarith
  have hδp := Real.rpow_nonneg hδ.le (1/10:ℝ)
  have hc : 0 ≤ C2*ell*K*L*δ^(1/10:ℝ) := by positivity
  have hs : (∑ i ∈ S, ρ i) ≤ 4*C2*ell*L*δ^(1/10:ℝ)*J^4*K^4 := by
    calc
      _ ≤ ∑ _i ∈ S, C2*ell*K*L*δ^(1/10:ℝ) := Finset.sum_le_sum hρ
      _ = (S.card:ℝ)*(C2*ell*K*L*δ^(1/10:ℝ)) := by simp
      _ ≤ (4*J^4*K^3)*(C2*ell*K*L*δ^(1/10:ℝ)) := mul_le_mul_of_nonneg_right hcount hc
      _ = _ := by ring
  have hpJ := pow_le_pow_left₀ hJ hJcap 4
  have hpK := pow_le_pow_left₀ hK hKcap 4
  have hs' : (∑ i ∈ S, ρ i) ≤
      (4*C2*C0^4*C1^4)*ell*L^29/(α^4*κ^24)*δ^(1/10:ℝ) := by
    calc
      _ ≤ _ := hs
      _ = (4*C2*ell*L*δ^(1/10:ℝ))*(J^4*K^4) := by ring
      _ ≤ (4*C2*ell*L*δ^(1/10:ℝ))*((C0*L/α)^4*(C1*(L/κ)^6)^4) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hpJ hpK (by positivity) (by positivity)) (by positivity)
      _ = _ := by field_simp [hα.ne',hκ.ne'] <;> ring
  have hj := mul_le_mul_of_nonneg_right hJcap (show 0 ≤ 4*κ by positivity)
  have heq : C0*L/α*(4*κ) = 4*C0*(L*κ/α) := by ring
  rw [heq] at hj
  linarith

/-- The remaining uniform statement on p.87. -/
noncomputable def UniformGeometryStatement : Prop :=
  ∃ Cres C δ0 : ℝ, 0 < Cres ∧ 0 ≤ C ∧ 0 < δ0 ∧ δ0 ≤ 1 ∧
    ∀ (d : ℕ) (D : ProgressionFamily d), SparseHypotheses D Cres 1000 →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
        let α := δ^(1/1040:ℝ)
        let κ := α*α
        (∑ s ∈ sparseScales D δ, (D.count s:ℝ))/D.M^2 ≤
          C*(D.L*κ/α + Real.sqrt (D.L*α) + sparseLogFactor D*D.L^29*
            α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ))

/-- Explicit implication of the remaining uniform geometry goal to the
original sparse-mass target. No additional per-instance assumption. -/
theorem sparse_from_uniform_geometry (h : UniformGeometryStatement) : SparseMassBound := by
  classical
  obtain ⟨Cres,C,δ0,hres,hC,hδ0,hδ01,hgeom⟩ := h
  refine ⟨max (3*C) (δ0^(-1/2080:ℝ)),Cres,?_,hres,?_⟩
  · exact lt_of_lt_of_le (Real.rpow_pos_of_pos hδ0 _) (le_max_right _ _)
  · intro d D H δ hd hd1
    have hcard : 1 < D.core.card := by rcases H.core_card with hc | hc <;> omega
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
    exact sparse_from_geometry D Cres C δ0 H hC hδ0 hδ01 i j hi hj hij δ hd hd1
      (fun hc => hgeom d D H δ hd hc)

/-- Powered counting on the tuple data at the fixed exponent
p0 = 1-1/4160. -/
theorem powered_from_sparse {d : ℕ} (D : ProgressionFamily d) (Cres C : ℝ)
    (H : SparseHypotheses D Cres) (hC : 0 ≤ C)
    (hmass : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∑ s ∈ D.scales.filter (fun s => (D.count s:ℝ) ≤ δ*D.M^2), (D.count s:ℝ)) ≤
        C*sparseLogFactor D*D.L^29*δ^(1/2080:ℝ)*D.M^2) :
    (∑ s ∈ D.scales, (D.count s:ℝ)^(1-1/4160:ℝ)) ≤
      (D.M^2)^(1-1/4160:ℝ) * ((C*sparseLogFactor D*D.L^29)/
        ((1/2:ℝ)^(1-(1-1/4160):ℝ)*(1-(1/2:ℝ)^(1/2080:ℝ)/(1/2:ℝ)^(1-(1-1/4160):ℝ)))) := by
  have hcard : 1 < D.core.card := by rcases H.core_card with hc | hc <;> omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
  exact powered_count D Cres C (1-1/4160) H hC (by norm_num) (by norm_num)
    (by norm_num) i j hi hj hij hmass

end TrilinearHilbert

/-!
# Dense cover integration

Integrate residual graph density, color words,
maximal difference packing and residual-label removal.

## Main declarations

* Definitions: `denseCoverIntegrationDiff`.
* Results: `residual_cover`.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

noncomputable def denseCoverIntegrationDiff (A : Finset ℝ) : Finset ℝ :=
  iteratedSumset A (A.image Neg.neg)

/-- Extract a large covered subset of the residual labels. -/
theorem residual_cover {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i j k l : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (R : Finset ℝ) (κ r : ℝ) (hκ : 0 < κ) (hr : 0 ≤ r)
    (hR : ∀ s ∈ S, D.radius s ≤ r)
    (hm : κ*D.M^2 ≤ ∑ s ∈ S, ((residualDataRestrict D (fun _ a => a i ∈ R)).count s:ℝ)) :
    ∃ A P : Finset ℝ, P ⊆ denseCoverIntegrationDiff A ∧ A ⊆ R ∧ (κ/D.L)*D.M/5 ≤ (A.card:ℝ) ∧
      (P.card:ℝ) ≤ D.M^4/((κ/D.L)^5*D.M^3/(8*1600^2)) ∧
      (∀ x ∈ denseCoverIntegrationDiff A, ∃ y ∈ P, ∃ u ∈ differencePackingNeighborhood D.zeta (24*D.B) (4*D.ν*r),
        ∃ v ∈ differencePackingNeighborhood D.zeta (24*D.B) (4*D.ν*r), x-y=u-v) := by
  classical
  let E := residualDataRestrict D (fun _ a => a i ∈ R)
  let HE := restrict_hypotheses D Cres H (fun _ a => a i ∈ R)
  let η := κ/D.L
  have hη : 0 < η := div_pos hκ (lt_of_lt_of_le zero_lt_one H.L_ge)
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one H.M_ge
  let G := blockGraph E Cres HE S hS i j k hi hj hk hik hjk
  have hd := residual_density D Cres H S hS i j hi hj hij R κ hm
  rw [edge_matrix_mass E Cres HE S hS i j k hi hj hk hik hjk] at hd
  obtain ⟨U,hU,hpaths⟩ := dense_paths E Cres HE S hS i j k hi hj hk hik hjk η hη hd
  let A : Finset ℝ := U.image Subtype.val
  let W₀ := fun (u w : {x : ℝ // x ∈ E.labels i}) =>
    (sparseColoredWalksWalks G u w).image (walkColors G u w)
  let c0 : ℝ := η^5*D.M^3/(8*1600^2)
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hA : A ⊆ R := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have hp : 0 < ((W₀ u u).card:ℝ) := hc0.trans_le (hpaths u hu u hu)
    have hn : (W₀ u u).Nonempty := Finset.card_pos.mp (by exact_mod_cast hp)
    obtain ⟨c,hc⟩ := hn
    obtain ⟨p,hp,_⟩ := Finset.mem_image.mp hc
    have hwalk := (Finset.mem_filter.mp (show p ∈ sparseColoredWalksWalks G u u from hp)).2
    obtain ⟨s,hs,a,ha,hei,_⟩ := hwalk.1
    rw [← hei]
    exact ((restrict_mem D _ s a).mp ha).2
  have hAc : A.card = U.card := Finset.card_image_iff.mpr (fun a _ b _ he => Subtype.ext he)
  have hends : ∀ x ∈ denseCoverIntegrationDiff A, ∃ u ∈ U, ∃ w ∈ U, x=u.val-w.val := by
    intro x hx
    obtain ⟨a,ha,b,hb,he⟩ := (mem_sumset A (A.image Neg.neg) x).mp hx
    obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz,hez⟩ := Finset.mem_image.mp hb
    obtain ⟨w,hw,hew⟩ := Finset.mem_image.mp hz
    exact ⟨u,hu,w,hw,by linarith⟩
  let T := (D.labels k).product ((D.labels k).product ((D.labels k).product (D.labels k)))
  let q : ℝ × ℝ × ℝ × ℝ → ℝ := fun c =>
    -(((k.val:ℝ)-(l.val:ℝ))*(c.1-c.2.1+c.2.2.1-c.2.2.2)/((i.val:ℝ)-(l.val:ℝ)))
  let N := differencePackingNeighborhood D.zeta (24*D.B) (4*D.ν*r)

  let W : ℝ → Finset (ℝ × ℝ × ℝ × ℝ) := fun x => T.filter (fun c => x-q c ∈ N)
  have hword (u w : {x : ℝ // x ∈ E.labels i}) (c : ℝ × ℝ × ℝ × ℝ)
      (hc : c ∈ W₀ u w) : c ∈ T := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    have hwalk := (Finset.mem_filter.mp (show p ∈ sparseColoredWalksWalks G u w from hp)).2
    exact Finset.mem_product.mpr ⟨edge_color_mem E Cres HE S hS i j k hk _ _ hwalk.1,
      Finset.mem_product.mpr ⟨edge_color_mem E Cres HE S hS i j k hk _ _ hwalk.2.1,
      Finset.mem_product.mpr ⟨edge_color_mem E Cres HE S hS i j k hk _ _ hwalk.2.2.1,
      edge_color_mem E Cres HE S hS i j k hk _ _ hwalk.2.2.2⟩⟩⟩
  have hcount : ∀ x ∈ denseCoverIntegrationDiff A, c0 ≤ ((W x).card:ℝ) := by
    intro x hx
    obtain ⟨u,hu,w,hw,he⟩ := hends x hx
    have hsub : W₀ u w ⊆ W x := by
      intro c hc
      apply Finset.mem_filter.mpr
      refine ⟨hword u w c hc,?_⟩
      have hwit := word_residual E Cres HE S hS i j k l hi hj hk hij hik hjk
        hli hlj hlk u w r hr hR c hc
      simpa [W,q,N,he,sub_neg_eq_add,E,residualDataRestrict] using hwit
    exact (hpaths u hu w hw).trans (by exact_mod_cast Finset.card_le_card hsub)
  have hz : (0:ℝ) ∈ N := by
    have hB := H.B_ge
    have hν := H.nu_ge
    refine ⟨fun _ => 0,?_,0,?_,?_⟩
    · intro a; simp; linarith
    · simp; positivity
    · simp [progressionShift]
  have hn : ∀ x ∈ N, -x ∈ N := by
    intro x hx
    obtain ⟨n,hn,u,hu,he⟩ := hx
    refine ⟨fun j => -n j,?_, -u,by simpa using hu,?_⟩
    · intro j; simpa using hn j
    · rw [he]
      simp [progressionShift,Finset.sum_neg_distrib] <;> ring
  obtain ⟨P,hPS,hp,hcover⟩ := color_difference_cover (denseCoverIntegrationDiff A) T W q N hz hn
    (fun x _ => Finset.filter_subset _ _) c0 hc0 hcount
    (fun x _ c hc => (Finset.mem_filter.mp hc).2)
  have hT : (T.card:ℝ) ≤ D.M^4 := by
    have h := H.label_bound k hk
    have hpow := pow_le_pow_left₀ (show 0 ≤ ((D.labels k).card:ℝ) by positivity) h 4
    simpa [T,card_product',pow_succ, mul_assoc] using hpow
  refine ⟨A,P,hPS,hA,?_,?_,hcover⟩
  · rw [hAc]; exact hU
  · exact hp.trans (div_le_div_of_nonneg_right hT hc0.le)

end TrilinearHilbert

/-!
# Occurrence integration

Real-valued iteration budgets, side incidence, and actual
anchor extraction. All statements concern finite sets of paper tuples.

## Main declarations

* Definitions: `occurrenceIntegrationAnchors`.
* Results: `real_removal`, `block_covers`, `incidence_partition`, `core_side_mass`, `anchor_mem`, `anchor_count`.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

/-- Iterate the integrated residual-cover theorem with a real threshold,
without imposing an artificial integer lower bound on the input mass. -/
theorem real_removal {A : Type*} (S : Finset A) (small good : Finset A → Prop)
    (k : ℝ) (hk : 0 < k)
    (hstep : ∀ R ⊆ S, ¬ small R → ∃ B ⊆ R, k ≤ (B.card:ℝ) ∧ good B) :
    ∃ (pieces : List (Finset A)) (R : Finset A), R ⊆ S ∧ small R ∧
      (∀ B ∈ pieces, B ⊆ S ∧ good B ∧ k ≤ (B.card:ℝ)) ∧
      (∀ a ∈ S, a ∈ R ∨ ∃ B ∈ pieces, a ∈ B) ∧
      (pieces.length:ℝ)*k + (R.card:ℝ) ≤ S.card := by
  classical
  have aux : ∀ n : ℕ, ∀ T : Finset A, T ⊆ S → T.card = n →
    ∃ (pieces : List (Finset A)) (R : Finset A), R ⊆ T ∧ small R ∧
      (∀ B ∈ pieces, B ⊆ T ∧ good B ∧ k ≤ (B.card:ℝ)) ∧
      (∀ a ∈ T, a ∈ R ∨ ∃ B ∈ pieces, a ∈ B) ∧
      (pieces.length:ℝ)*k+(R.card:ℝ) ≤ T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTS ht
      by_cases hs : small T
      · exact ⟨[],T,fun _ h => h,hs,by simp,fun a ha => Or.inl ha,by simp⟩
      · obtain ⟨B,hBT,hB,hgood⟩ := hstep T hTS hs
        let U := T \ B
        have hUT : U ⊆ T := fun _ h => (Finset.mem_sdiff.mp h).1
        have hc : U.card+B.card=T.card := by
          have hu : U ∪ B=T := by
            ext a
            simp only [U,Finset.mem_union,Finset.mem_sdiff]
            constructor
            · rintro (h | h)
              · exact h.1
              · exact hBT h
            · intro ha
              by_cases hb : a ∈ B
              · exact Or.inr hb
              · exact Or.inl ⟨ha,hb⟩
          have hd : U ∩ B=∅ := by ext a; simp [U]
          have h := Finset.card_union_add_card_inter U B
          rw [hu,hd,Finset.card_empty,add_zero] at h
          omega
        have hBp : 0 < B.card := by
          have hpos : 0 < (B.card:ℝ) := hk.trans_le hB
          exact_mod_cast hpos
        have hlt : U.card < n := by omega
        obtain ⟨ps,R,hRU,hsmall,hps,hcov,hbudget⟩ := ih U.card hlt U (hUT.trans hTS) rfl
        refine ⟨B::ps,R,hRU.trans hUT,hsmall,?_,?_,?_⟩
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hC
          · exact ⟨hBT,hgood,hB⟩
          · obtain ⟨h1,h2,h3⟩ := hps C hC
            exact ⟨h1.trans hUT,h2,h3⟩
        · intro a ha
          by_cases hab : a ∈ B
          · exact Or.inr ⟨B,by simp,hab⟩
          · rcases hcov a (Finset.mem_sdiff.mpr ⟨ha,hab⟩) with hr | ⟨C,hC,hac⟩
            · exact Or.inl hr
            · exact Or.inr ⟨C,by simp [hC],hac⟩
        · have hc' : (U.card:ℝ)+(B.card:ℝ)=T.card := by exact_mod_cast hc
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
          linarith
  exact aux S.card S (fun _ h => h) rfl

/-- The per-role/block iteration. -/
theorem block_covers {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i j k l : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (κ r : ℝ) (hκ : 0 < κ) (hr : 0 ≤ r) (hR : ∀ s ∈ S, D.radius s ≤ r) :
    ∃ (pieces : List (Finset ℝ)) (R : Finset ℝ), R ⊆ D.labels i ∧
      (∑ s ∈ S, ((residualDataRestrict D (fun _ a => a i ∈ R)).count s:ℝ)) ≤ κ*D.M^2 ∧
      (∀ A ∈ pieces, A ⊆ D.labels i ∧ ∃ P : Finset ℝ, P ⊆ denseCoverIntegrationDiff A ∧
        (P.card:ℝ) ≤ D.M^4/((κ/D.L)^5*D.M^3/(8*1600^2)) ∧
        (∀ x ∈ denseCoverIntegrationDiff A, ∃ y ∈ P, ∃ u ∈ differencePackingNeighborhood D.zeta (24*D.B) (4*D.ν*r),
          ∃ v ∈ differencePackingNeighborhood D.zeta (24*D.B) (4*D.ν*r), x-y=u-v)) ∧
      (∀ a ∈ D.labels i, a ∈ R ∨ ∃ A ∈ pieces, a ∈ A) ∧
      (pieces.length:ℝ)*((κ/D.L)*D.M/5) ≤ D.M := by
  classical
  let small := fun R : Finset ℝ =>
    (∑ s ∈ S, ((residualDataRestrict D (fun _ a => a i ∈ R)).count s:ℝ)) ≤ κ*D.M^2
  let good := fun A : Finset ℝ => ∃ P : Finset ℝ, P ⊆ denseCoverIntegrationDiff A ∧
    (P.card:ℝ) ≤ D.M^4/((κ/D.L)^5*D.M^3/(8*1600^2)) ∧
    (∀ x ∈ denseCoverIntegrationDiff A, ∃ y ∈ P, ∃ u ∈ differencePackingNeighborhood D.zeta (24*D.B) (4*D.ν*r),
      ∃ v ∈ differencePackingNeighborhood D.zeta (24*D.B) (4*D.ν*r), x-y=u-v)
  have hpos : 0 < (κ/D.L)*D.M/5 := by
    have hL := H.L_ge; have hM := H.M_ge; positivity
  obtain ⟨ps,R,hsub,hsmall,hps,hcov,hbudget⟩ := real_removal (D.labels i) small good _ hpos (by
    intro T hT hns
    have hm : κ*D.M^2 ≤ ∑ s ∈ S, ((residualDataRestrict D (fun _ a => a i ∈ T)).count s:ℝ) :=
      le_of_lt (lt_of_not_ge hns)
    obtain ⟨A,P,hPS,hA,hAc,hPc,hcover⟩ := residual_cover D Cres H S hS i j k l
      hi hj hk hij hik hjk hli hlj hlk T κ r hκ hr hR hm
    exact ⟨A,hA,hAc,P,hPS,hPc,hcover⟩)
  refine ⟨ps,R,hsub,hsmall,fun A ha => ⟨(hps A ha).1,(hps A ha).2.1⟩,hcov,?_⟩
  have hRc : 0 ≤ (R.card:ℝ) := by positivity
  linarith [H.label_bound i hi]

/-- Partition the restricted tuple count into the incidence of its
labels. No pair multiplicity is needed for this identity. -/
theorem incidence_partition {d : ℕ} (D : ProgressionFamily d)
    (i : ProgressionRole) (A : Finset ℝ) (s : ℤ) :
    ((residualDataRestrict D (fun _ a => a i ∈ A)).count s:ℝ) =
      ∑ x ∈ A, (labelIncidence D i x s:ℝ) := by
  classical
  calc
    _ = ∑ a ∈ D.tuples s, if a i ∈ A then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp [ProgressionFamily.count,residualDataRestrict]
    _ = ∑ a ∈ D.tuples s, ∑ x ∈ A, if a i=x then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      simp [eq_comm]
    _ = ∑ x ∈ A, ∑ a ∈ D.tuples s, if a i=x then (1:ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp [labelIncidence]

/-- Core/side occurrence mass follows from the side-incidence
hypothesis. This supplies the second pair type on p.84. -/
theorem core_side_mass {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (hc : D.core.card=3)
    (i : ProgressionRole) (hi : i ∈ D.core) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (A : Finset ℝ) (hA : A ⊆ D.labels i) :
    (∑ s ∈ S, ((residualDataRestrict D (fun _ a => a i ∈ A)).count s:ℝ)) ≤
      (A.card:ℝ)*(∑ s ∈ S, D.sideBudget s) := by
  classical
  calc
    _ = ∑ s ∈ S, ∑ x ∈ A, (labelIncidence D i x s:ℝ) :=
      Finset.sum_congr rfl (fun s _ => incidence_partition D i A s)
    _ ≤ ∑ s ∈ S, ∑ _x ∈ A, D.sideBudget s := by
      apply Finset.sum_le_sum
      intro s hs
      exact Finset.sum_le_sum (fun x hx => H.side_incidence hc s (hS hs) i hi x (hA hx))
    _ = _ := by
      rw [Finset.mul_sum]
      simp

/-- First-range anchors: use the labels occurring at some scale
in the range, rather than assuming an anchor set with the desired size. -/
noncomputable def occurrenceIntegrationAnchors {d : ℕ} (D : ProgressionFamily d) (S : Finset ℤ)
    (i : ProgressionRole) : Finset ℝ := by
  classical
  exact (S.biUnion D.tuples).image (fun a => a i)

theorem anchor_mem {d : ℕ} (D : ProgressionFamily d) (S : Finset ℤ)
    (i : ProgressionRole) (x : ℝ) : x ∈ occurrenceIntegrationAnchors D S i ↔
      ∃ s ∈ S, ∃ a ∈ D.tuples s, a i=x := by
  classical
  simp only [occurrenceIntegrationAnchors,Finset.mem_image,Finset.mem_biUnion]
  constructor
  · rintro ⟨a,⟨s,hs,ha⟩,he⟩; exact ⟨s,hs,a,ha,he⟩
  · rintro ⟨s,hs,a,ha,he⟩; exact ⟨a,⟨s,hs,ha⟩,he⟩

theorem anchor_count {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (i j : ProgressionRole) (hi : i ∈ D.core)
    (hj : j ∈ D.core) (hij : i ≠ j) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (ρ : ℝ) (hm : ρ*D.M^2/8 ≤ ∑ s ∈ S, (D.count s:ℝ)) :
    ρ*D.M/(8*D.L) ≤ ((occurrenceIntegrationAnchors D S i).card:ℝ) := by
  classical
  let A := occurrenceIntegrationAnchors D S i
  let E := residualDataRestrict D (fun _ a => a i ∈ A ∧ a j ∈ D.labels j)
  have he : ∀ s ∈ S, E.tuples s = D.tuples s := by
    intro s hs
    ext a
    rw [restrict_mem]
    exact ⟨And.left,fun ha => ⟨ha,(anchor_mem D S i (a i)).mpr ⟨s,hs,a,ha,rfl⟩,
      (H.tuple_labels s (hS hs) a ha).1 j hj⟩⟩
  have hmass := restricted_pair_mass D Cres H S hS i j hi hj hij A (D.labels j)
  change (∑ s ∈ S, (E.count s:ℝ)) ≤ _ at hmass
  have hs : (∑ s ∈ S, (E.count s:ℝ)) = ∑ s ∈ S, (D.count s:ℝ) := by
    apply Finset.sum_congr rfl
    intro s hs
    simp [ProgressionFamily.count,he s hs]
  rw [hs] at hmass
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one H.L_ge
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one H.M_ge
  have hbound := hm.trans (hmass.trans (mul_le_mul_of_nonneg_left (H.label_bound j hj) (by positivity)))
  apply (div_le_iff₀ (show 0 < 8*D.L by positivity)).mpr
  refine le_of_mul_le_mul_right ?_ hM
  nlinarith only [hbound]

end TrilinearHilbert

/-!
# Growth integration

Construct Z=A+U(H), derive its expansion from a
finite difference cover, and select the minimal-growth subset. Anchor separation and the finite
difference-cover reserve remain
inputs to this local theorem; they must come from the four ranges.

## Main declarations

* Results: `anchor_sumset_card`, `expansion_cover`, `Z_growth`, `neg_iter_sum`, `sumset_covers`.
-/

namespace TrilinearHilbert

/-- The anchor sumset has product cardinality. -/
theorem anchor_sumset_card {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (h : ℤ) (A : Finset ℝ)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a-b ∉ neighborhoodU w lam (h+h)) :
    (iteratedSumset A (neighborhoodU w lam h)).card = A.card*(neighborhoodU w lam h).card := by
  classical
  unfold iteratedSumset
  rw [Finset.card_image_iff.mpr ?_,card_product']
  intro p hp q hq he
  have hp' := Finset.mem_product.mp (show p ∈ A.product (neighborhoodU w lam h) from hp)
  have hq' := Finset.mem_product.mp (show q ∈ A.product (neighborhoodU w lam h) from hq)
  have ha : p.1=q.1 := by
    by_contra hn
    apply hsep p.1 hp'.1 q.1 hq'.1 hn
    have hu := neighborhood_add w lam h h q.2 (-p.2) hq'.2 (neighborhood_neg w lam h _ hp'.2)
    rw [show p.1-q.1=q.2+(-p.2) by linarith]
    exact hu
  exact Prod.ext ha (by linarith)

/-- The finite difference cover gives Z-B ⊆ P+U(H+2). -/
theorem expansion_cover {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (h : ℤ) (A B P : Finset ℝ) (hAB : A ⊆ B)
    (hcover : denseCoverIntegrationDiff B ⊆ iteratedSumset P (neighborhoodU w lam 2)) :
    iteratedSumset (iteratedSumset A (neighborhoodU w lam h)) (B.image Neg.neg) ⊆
      iteratedSumset P (neighborhoodU w lam (h+2)) := by
  classical
  intro x hx
  obtain ⟨z,hz,b',hb',he⟩ := (mem_sumset _ _ _).mp hx
  obtain ⟨a,ha,u,hu,hez⟩ := (mem_sumset _ _ _).mp hz
  obtain ⟨b,hb,heb⟩ := Finset.mem_image.mp hb'
  have hd : a-b ∈ denseCoverIntegrationDiff B := (mem_sumset _ _ _).mpr
    ⟨a,hAB ha,-b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,by ring⟩
  obtain ⟨p,hp,v,hv,hdp⟩ := (mem_sumset _ _ _).mp (hcover hd)
  exact (mem_sumset _ _ _).mpr ⟨p,hp,u+v,neighborhood_add w lam h 2 u v hu hv,by linarith⟩

/-- The exact small-growth ratio required for the Z set. -/
theorem Z_growth {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (h : ℤ) (A B P : Finset ℝ) (hAB : A ⊆ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a-b ∉ neighborhoodU w lam (h+h))
    (hcover : denseCoverIntegrationDiff B ⊆ iteratedSumset P (neighborhoodU w lam 2))
    (hg : ((neighborhoodU w lam (h+2)).card:ℝ) ≤ 2*(neighborhoodU w lam h).card)
    (r : ℝ) (hr : 0 ≤ r) (hP : 2*(P.card:ℝ) ≤ r*(A.card:ℝ)) :
    ((iteratedSumset (iteratedSumset A (neighborhoodU w lam h)) (B.image Neg.neg)).card:ℝ) ≤
      r*((iteratedSumset A (neighborhoodU w lam h)).card:ℝ) := by
  classical
  have hc := Finset.card_le_card (expansion_cover w lam h A B P hAB hcover)
  have hprod : (iteratedSumset P (neighborhoodU w lam (h+2))).card ≤ P.card*(neighborhoodU w lam (h+2)).card := by
    unfold iteratedSumset
    exact Finset.card_image_le.trans (by rw [card_product'])
  calc
    _ ≤ (P.card:ℝ)*(neighborhoodU w lam (h+2)).card := by exact_mod_cast hc.trans hprod
    _ ≤ (P.card:ℝ)*(2*(neighborhoodU w lam h).card) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (2*(P.card:ℝ))*(neighborhoodU w lam h).card := by ring
    _ ≤ (r*(A.card:ℝ))*(neighborhoodU w lam h).card := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by rw [anchor_sumset_card w lam h A hsep,Nat.cast_mul]; ring

/-- Negation commutes with iterated finite sumsets. -/
theorem neg_iter_sum (B : Finset ℝ) (m : ℕ) :
    iterSum (B.image Neg.neg) m = (iterSum B m).image Neg.neg := by
  classical
  induction m with
  | zero => simp [iterSum]
  | succ m ih =>
    simp only [iterSum,ih]
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,b,hb,he⟩ := (mem_sumset _ _ _).mp hx
      obtain ⟨a',ha',haa⟩ := Finset.mem_image.mp ha
      obtain ⟨b',hb',hbb⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨a'+b',(mem_sumset _ _ _).mpr ⟨a',ha',b',hb',rfl⟩,by linarith⟩
    · intro hx
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
      obtain ⟨a,ha,b,hb,hz'⟩ := (mem_sumset _ _ _).mp hz
      exact (mem_sumset _ _ _).mpr ⟨-a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,
        -b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,by linarith⟩

/-- Instantiate minimal growth on the Z=A+U(H). All m-fold
negative sumset bounds and covers follow from the same chosen X. -/
theorem sumset_covers {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (h : ℤ) (A B P : Finset ℝ) (M r : ℝ) (hM : 0 < M) (hr : 0 ≤ r)
    (hA : A.Nonempty) (hAM : (A.card:ℝ) ≤ M) (hh : 0 ≤ h) (hw : ∀ j, 0 ≤ w j)
    (hAB : A ⊆ B) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a-b ∉ neighborhoodU w lam (h+h))
    (hcover : denseCoverIntegrationDiff B ⊆ iteratedSumset P (neighborhoodU w lam 2))
    (hg : ((neighborhoodU w lam (h+2)).card:ℝ) ≤ 2*(neighborhoodU w lam h).card)
    (hP : 2*(P.card:ℝ) ≤ r*(A.card:ℝ)) :
    ∃ X Y : Finset ℝ, X.Nonempty ∧ X ⊆ iteratedSumset A (neighborhoodU w lam h) ∧ Y ⊆ X ∧
      (X.card:ℝ) ≤ M*(Y.card:ℝ) ∧
      (∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ neighborhoodU w lam (h+h)) ∧
      (∀ m : ℕ, ((iteratedSumset X ((iterSum B m).image Neg.neg)).card:ℝ) ≤ r^m*(X.card:ℝ)) ∧
      (∀ m : ℕ, ∃ C : Finset ℝ, C ⊆ iterSum B m ∧ (C.card:ℝ) ≤ r^m*M ∧
        iterSum B m ⊆ iteratedSumset C (neighborhoodU w lam (h+h))) := by
  classical
  let Z := iteratedSumset A (neighborhoodU w lam h)
  let Bn := B.image Neg.neg
  have hZ : Z.Nonempty := by
    obtain ⟨a,ha⟩ := hA
    exact ⟨a,(mem_sumset _ _ _).mpr ⟨a,ha,0,neighborhood_zero w lam h hh hw,by ring⟩⟩
  obtain ⟨X,hXZ,hX,hmin⟩ := minimal_growth Z Bn hZ
  let rX : ℝ := ((iteratedSumset X Bn).card:ℝ)/(X.card:ℝ)
  have hrX : 0 ≤ rX := by dsimp [rX]; positivity
  have hXp : 0 < (X.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  have heq : ((iteratedSumset X Bn).card:ℝ)=rX*(X.card:ℝ) := by
    dsimp [rX]; field_simp [hXp.ne']
  have hZp : 0 < (Z.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hZ
  have hrle : rX ≤ r := le_of_mul_le_mul_right ((hmin Z (fun _ h => h)).trans
    (Z_growth w lam h A B P hAB hsep hcover hg r hr hP)) hZp
  obtain ⟨a,ha,Y,hY,hYa,hsize⟩ := anchor_piece A (neighborhoodU w lam h) X hX hXZ
  have hYM : (X.card:ℝ) ≤ M*(Y.card:ℝ) := hsize.trans
    (mul_le_mul_of_nonneg_right hAM (Nat.cast_nonneg _))
  have hdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ neighborhoodU w lam (h+h) := by
    intro y hy z hz
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (hYa hy)
    obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp (hYa hz)
    rw [show y-z=u+(-v) by linarith]
    exact neighborhood_add w lam h h u (-v) hu (neighborhood_neg w lam h v hv)
  have hgrowth : ∀ m : ℕ, ((iteratedSumset X ((iterSum B m).image Neg.neg)).card:ℝ) ≤ r^m*(X.card:ℝ) := by
    intro m
    rw [← neg_iter_sum]
    exact (growth_powers X Bn rX hrX heq (fun C hC => hmin C (hC.trans hXZ)) m).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrX hrle m) (Nat.cast_nonneg _))
  refine ⟨X,Y,hX,hXZ,hY,hYM,hdiff,hgrowth,?_⟩
  intro m
  exact sumset_cover X Y B (neighborhoodU w lam (h+h)) m r M hX hM hY hYM
    (neighborhood_zero w lam _ (by omega) hw) (neighborhood_neg w lam _) hdiff (hgrowth m) hr

end TrilinearHilbert

/-!
# Slab integration

Slab fibers and dependent finite box covers.

## Main declarations

* Definitions: `SlabIntegrationTriple`, `slabIntegrationFiber`, `slabIntegrationCenters`.
* Results: `fiber_mem`, `fiber_cover`, `centers_count`, `slab_cover`, `count_from_cover`.
-/

namespace TrilinearHilbert

abbrev SlabIntegrationTriple := ℝ × ℝ × ℝ

/-- The local third-coordinate set is the projection of the actual
slab restricted to the first two coordinate boxes. -/
noncomputable def slabIntegrationFiber (S : Finset SlabIntegrationTriple) (U V : Finset ℝ)
    (a b : ℝ) : Finset ℝ := by
  classical
  exact (S.filter (fun x => x.1-a ∈ U ∧ x.2.1-b ∈ V)).image (fun x => x.2.2)

theorem fiber_mem (S : Finset SlabIntegrationTriple) (U V : Finset ℝ) (a b z : ℝ) :
    z ∈ slabIntegrationFiber S U V a b ↔ ∃ x ∈ S, x.1-a ∈ U ∧ x.2.1-b ∈ V ∧ x.2.2=z := by
  classical
  simp only [slabIntegrationFiber,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,h1,h2⟩,he⟩; exact ⟨x,hx,h1,h2,he⟩
  · rintro ⟨x,hx,h1,h2,he⟩; exact ⟨x,⟨hx,h1,h2⟩,he⟩

/-- A maximal packing of a local fiber is covered by the same
neighborhood. Amplify that packing by all anchors, then use the
already derived global packing bound on the three-fold sumset. -/
theorem fiber_cover (F A B U X Y : Finset ℝ) (r M L ρ c : ℝ)
    (hM : 0 < M) (hL : 0 < L) (hρ : 0 < ρ) (hc : 0 < c) (hr : 0 ≤ r)
    (hX : X.Nonempty) (hY : Y ⊆ X) (hYM : (X.card:ℝ) ≤ M*(Y.card:ℝ))
    (hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ U)
    (hg : ((iteratedSumset X ((iterSum B 3).image Neg.neg)).card:ℝ) ≤ r^3*(X.card:ℝ))
    (hz : (0:ℝ) ∈ U) (hn : ∀ x ∈ U, -x ∈ U)
    (hA : A ⊆ B) (hF : F ⊆ iterSum B 2)
    (ha : c*ρ*M/L ≤ (A.card:ℝ))
    (hcross : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ p ∈ F, ∀ q ∈ F, a+p-(b+q) ∉ U) :
    ∃ P : Finset ℝ, P ⊆ F ∧ (P.card:ℝ) ≤ r^3*L/(c*ρ) ∧ F ⊆ iteratedSumset P U := by
  classical
  obtain ⟨P,hP,hsep,hcov⟩ := finite_packing F (fun p q => p-q ∈ U)
    (fun p => by simpa using hz)
    (fun p q hp => by rw [show q-p= -(p-q) by ring]; exact hn _ hp)
  let G := iteratedSumset A P
  have hGsub : G ⊆ iterSum B 3 := by
    change iteratedSumset A P ⊆ iteratedSumset B (iterSum B 2)
    exact sumset_mono hA (hP.trans hF)
  have hGsep : ∀ p ∈ G, ∀ q ∈ G, p ≠ q → p-q ∉ U := by
    intro p hp q hq hpq
    obtain ⟨a,ha,u,hu,rfl⟩ := (mem_sumset A P p).mp hp
    obtain ⟨b,hb,v,hv,rfl⟩ := (mem_sumset A P q).mp hq
    by_cases hab : a=b
    · subst b
      have huv : u≠v := by intro he; exact hpq (by rw [he])
      rw [show a+u-(a+v)=u-v by ring]
      exact hsep u hu v hv huv
    · exact hcross a ha b hb hab u (hP hu) v (hP hv)
  have hprod : A.card*P.card ≤ G.card := by
    apply anchor_packing A P G (fun p q => p-q ∈ U) (fun p => by simpa using hz)
    · intro a ha p hp q hq hpq
      rw [show a+p-(a+q)=p-q by ring]
      exact hsep p hp q hq hpq
    · intro a ha b hb hab p hp q hq
      exact hcross a ha b hb hab p (hP hp) q (hP hq)
    · exact fun _ h => h
  have hgrowth := growth_packing X Y B G U 3 r hY hGsub hGsep hYdiff hg
  have hYpos : 0 < (Y.card:ℝ) := by
    have hXp : 0 < (X.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
    by_contra! he
    have hh := mul_nonpos_of_nonneg_of_nonpos hM.le he
    linarith
  have hGc : (G.card:ℝ) ≤ r^3*M := by
    refine le_of_mul_le_mul_right ?_ hYpos
    calc
      _ ≤ _ := hgrowth
      _ ≤ r^3*(M*(Y.card:ℝ)) := mul_le_mul_of_nonneg_left hYM (pow_nonneg hr _)
      _ = _ := by ring
  refine ⟨P,hP,local_third_bound A P G r L ρ M c hc hρ hL hM hr ha hGc hprod,?_⟩
  intro p hp
  obtain ⟨q,hq,hnear⟩ := hcov p hp
  exact (mem_sumset _ _ _).mpr ⟨q,hq,p-q,hnear,by ring⟩

/-- Dependent slab centers: the third cover is local to each pair of
first and second boxes. The number of boxes is a sum of fiber sizes. -/
noncomputable def slabIntegrationCenters (A B : Finset ℝ) (P : ℝ → ℝ → Finset ℝ) : Finset SlabIntegrationTriple := by
  classical
  exact (A.product B).biUnion (fun ab => (P ab.1 ab.2).image (fun z => (ab.1,ab.2,z)))

theorem centers_count (A B : Finset ℝ) (P : ℝ → ℝ → Finset ℝ) (K : ℝ)
    (hP : ∀ a ∈ A, ∀ b ∈ B, ((P a b).card:ℝ) ≤ K) :
    ((slabIntegrationCenters A B P).card:ℝ) ≤ (A.card:ℝ)*(B.card:ℝ)*K := by
  classical
  have hc : (slabIntegrationCenters A B P).card ≤ ∑ ab ∈ A.product B,
      ((P ab.1 ab.2).image (fun z => (ab.1,ab.2,z))).card := by
    unfold slabIntegrationCenters
    exact Finset.card_biUnion_le
  calc
    _ ≤ ∑ ab ∈ A.product B, (((P ab.1 ab.2).image (fun z => (ab.1,ab.2,z))).card:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _ab ∈ A.product B, K := by
      apply Finset.sum_le_sum
      intro ab hab
      exact (show (((P ab.1 ab.2).image (fun z => (ab.1,ab.2,z))).card:ℝ) ≤ (P ab.1 ab.2).card by
        exact_mod_cast Finset.card_image_le).trans (hP ab.1 (Finset.mem_product.mp hab).1 ab.2 (Finset.mem_product.mp hab).2)
    _ = _ := by simp [card_product',Nat.cast_mul]

/-- Assemble the dependent finite cover and choose its centers
only after existence of local fiber covers has been proved. -/
theorem slab_cover (A B U V W : Finset ℝ) (slab : Finset SlabIntegrationTriple)
    (K : ℝ) (h1 : ∀ x ∈ slab, x.1 ∈ iteratedSumset A U)
    (h2 : ∀ x ∈ slab, x.2.1 ∈ iteratedSumset B V)
    (hlocal : ∀ a ∈ A, ∀ b ∈ B, ∃ P : Finset ℝ, (P.card:ℝ) ≤ K ∧
      slabIntegrationFiber slab U V a b ⊆ iteratedSumset P W) :
    ∃ C : Finset SlabIntegrationTriple, (C.card:ℝ) ≤ (A.card:ℝ)*(B.card:ℝ)*K ∧
      ∀ x ∈ slab, ∃ y ∈ C, x.1-y.1 ∈ U ∧ x.2.1-y.2.1 ∈ V ∧ x.2.2-y.2.2 ∈ W := by
  classical
  let P : ℝ → ℝ → Finset ℝ := fun a b => if ha : a ∈ A then
    if hb : b ∈ B then Classical.choose (hlocal a ha b hb) else ∅ else ∅
  have hspec : ∀ a ∈ A, ∀ b ∈ B, ((P a b).card:ℝ) ≤ K ∧
      slabIntegrationFiber slab U V a b ⊆ iteratedSumset (P a b) W := by
    intro a ha b hb
    simpa [P,ha,hb] using Classical.choose_spec (hlocal a ha b hb)
  refine ⟨slabIntegrationCenters A B P,centers_count A B P K (fun a ha b hb => (hspec a ha b hb).1),?_⟩
  intro x hx
  obtain ⟨a,ha,u,hu,heu⟩ := (mem_sumset _ _ _).mp (h1 x hx)
  obtain ⟨b,hb,v,hv,hev⟩ := (mem_sumset _ _ _).mp (h2 x hx)
  have hxu : x.1-a ∈ U := by rw [show x.1-a=u by linarith]; exact hu
  have hxv : x.2.1-b ∈ V := by rw [show x.2.1-b=v by linarith]; exact hv
  have hxf : x.2.2 ∈ slabIntegrationFiber slab U V a b := (fiber_mem slab U V a b x.2.2).mpr
    ⟨x,hx,hxu,hxv,rfl⟩
  obtain ⟨p,hp,w,hw,hew⟩ := (mem_sumset _ _ _).mp ((hspec a ha b hb).2 hxf)
  refine ⟨(a,b,p),?_,hxu,hxv,?_⟩
  · unfold slabIntegrationCenters
    exact Finset.mem_biUnion.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
  · rw [show x.2.2-p=w by linarith]; exact hw

/-- A
no-two-output hypothesis is enough for counting, without assuming an
injective assignment as an extra object. -/
theorem count_from_cover {A B C X : Type*} (T : Finset A) (F : Finset B)
    (boxes : Finset C) (output : A → B → X) (fits : X → C → Prop)
    (hcover : ∀ a ∈ T, ∀ b ∈ F, ∃ c ∈ boxes, fits (output a b) c)
    (hsep : ∀ a ∈ T, ∀ b ∈ F, ∀ a' ∈ T, ∀ b' ∈ F, ∀ c ∈ boxes,
      fits (output a b) c → fits (output a' b') c → a=a' ∧ b=b') :
    T.card*F.card ≤ boxes.card := by
  classical
  let S := T.product F
  let f : {p : A × B // p ∈ S} → C := fun p =>
    Classical.choose (hcover p.val.1 (Finset.mem_product.mp p.property).1
      p.val.2 (Finset.mem_product.mp p.property).2)
  have hs (p : {p : A × B // p ∈ S}) : f p ∈ boxes ∧ fits (output p.val.1 p.val.2) (f p) :=
    Classical.choose_spec (hcover p.val.1 (Finset.mem_product.mp p.property).1
      p.val.2 (Finset.mem_product.mp p.property).2)
  have hi : Function.Injective f := by
    intro p q he
    have hp := Finset.mem_product.mp p.property
    have hq := Finset.mem_product.mp q.property
    obtain ⟨ha,hb⟩ := hsep p.val.1 hp.1 p.val.2 hp.2 q.val.1 hq.1 q.val.2 hq.2
      (f p) (hs p).1 (hs p).2 (by rw [he]; exact (hs q).2)
    exact Subtype.ext (Prod.ext ha hb)
  have hc : ((Finset.univ : Finset {p : A × B // p ∈ S}).image f).card ≤ boxes.card :=
    Finset.card_le_card (by intro c hc; obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc; exact (hs p).1)
  rw [Finset.card_image_iff.mpr (fun p _ q _ he => hi he),Finset.card_univ] at hc
  simpa [S,card_product'] using hc

end TrilinearHilbert

/-!
# Grid transport

Coordinate-wise relabeling on the common grid. Preserve the
finite occurrence and pair-determination structure exactly.

## Main declarations

* Definitions: `roundedTuple`, `roundedData`.
* Results: `round_injective`, `tuple_injective`, `count_preserved`, `pair_unique_preserved`, `sparse_mass_preserved`.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

noncomputable def roundedTuple (h : ℝ) (a : ProgressionTuple) : ProgressionTuple :=
  fun i => gridApproximationRound h (a i)

noncomputable def roundedData {d : ℕ} (D : ProgressionFamily d) (h : ℝ) :
    ProgressionFamily d := by
  classical
  exact { D with
    labels := fun i => (D.labels i).image (gridApproximationRound h)
    tuples := fun s => (D.tuples s).image (roundedTuple h)
    zeta := fun j => gridApproximationRound h (D.zeta j) }

/-- Rounding is injective on a separated label set at a sufficiently
fine step. The margin is stated for every label, including unused ones. -/
theorem round_injective (A : Finset ℝ) (h : ℝ) (hh : 0 < h)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 12*h < |a-b|) :
    Set.InjOn (gridApproximationRound h) (↑A : Set ℝ) := by
  intro a ha b hb he
  by_contra hne
  have h1 := round_error h a hh
  have h2 := round_error h b hh
  have h3 := compat_abs_sub_le (gridApproximationRound h b-b) (gridApproximationRound h a-a)
  rw [show gridApproximationRound h b-b-(gridApproximationRound h a-a)=a-b by linarith [he]] at h3
  linarith [hsep a ha b hb hne]

theorem tuple_injective {d : ℕ} (D : ProgressionFamily d) (Cres h : ℝ)
    (H : SparseHypotheses D Cres gap)
    (hinj : ∀ i ∈ D.core, Set.InjOn (gridApproximationRound h) (↑(D.labels i) : Set ℝ))
    (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (a b : ProgressionTuple) (ha : a ∈ D.tuples s) (hb : b ∈ D.tuples t)
    (he : roundedTuple h a = roundedTuple h b) : a=b := by
  funext i
  by_cases hi : i ∈ D.core
  · exact hinj i hi ((H.tuple_labels s hs a ha).1 i hi)
      ((H.tuple_labels t ht b hb).1 i hi) (congrFun he i)
  · rw [(H.tuple_labels s hs a ha).2 i hi,(H.tuple_labels t ht b hb).2 i hi]

theorem count_preserved {d : ℕ} (D : ProgressionFamily d) (Cres h : ℝ)
    (H : SparseHypotheses D Cres gap)
    (hinj : ∀ i ∈ D.core, Set.InjOn (gridApproximationRound h) (↑(D.labels i) : Set ℝ))
    (s : ℤ) (hs : s ∈ D.scales) : (roundedData D h).count s = D.count s := by
  classical
  change ((D.tuples s).image (roundedTuple h)).card=(D.tuples s).card
  exact Finset.card_image_iff.mpr (fun a ha b hb he =>
    tuple_injective D Cres h H hinj s s hs hs a b ha hb he)

theorem pair_unique_preserved {d : ℕ} (D : ProgressionFamily d) (Cres h : ℝ)
    (H : SparseHypotheses D Cres gap)
    (hinj : ∀ i ∈ D.core, Set.InjOn (gridApproximationRound h) (↑(D.labels i) : Set ℝ))
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (a b : ProgressionTuple) (ha : a ∈ (roundedData D h).tuples s)
    (hb : b ∈ (roundedData D h).tuples t) (h1 : a i=b i) (h2 : a j=b j) : a=b := by
  classical
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show a ∈ (D.tuples s).image (roundedTuple h) from ha)
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show b ∈ (D.tuples t).image (roundedTuple h) from hb)
  have hui := hinj i hi ((H.tuple_labels s hs u hu).1 i hi) ((H.tuple_labels t ht v hv).1 i hi) h1
  have huj := hinj j hj ((H.tuple_labels s hs u hu).1 j hj) ((H.tuple_labels t ht v hv).1 j hj) h2
  rw [H.pair_unique i hi j hj hij s hs t ht u hu v hv hui huj]

/-- The sparse-scale selection and total mass are unchanged by the
coordinate relabeling. -/
theorem sparse_mass_preserved {d : ℕ} (D : ProgressionFamily d) (Cres h δ : ℝ)
    (H : SparseHypotheses D Cres gap)
    (hinj : ∀ i ∈ D.core, Set.InjOn (gridApproximationRound h) (↑(D.labels i) : Set ℝ)) :
    (∑ s ∈ sparseScales (roundedData D h) δ, ((roundedData D h).count s:ℝ)) =
      ∑ s ∈ sparseScales D δ, (D.count s:ℝ) := by
  classical
  have he : sparseScales (roundedData D h) δ = sparseScales D δ := by
    ext s
    simp only [sparseScales,Finset.mem_filter]
    change (s ∈ D.scales ∧ _) ↔ (s ∈ D.scales ∧ _)
    constructor
    · rintro ⟨hs,hc⟩
      rw [count_preserved D Cres h H hinj s hs] at hc
      exact ⟨hs,hc⟩
    · rintro ⟨hs,hc⟩
      refine ⟨hs,?_⟩
      rw [count_preserved D Cres h H hinj s hs]
      exact hc
  rw [he]
  apply Finset.sum_congr rfl
  intro s hs
  rw [count_preserved D Cres h H hinj s (Finset.mem_filter.mp hs).1]

end TrilinearHilbert

/-!
# Range integration

Additional range and side accounting, and a same-translator
separation lemma.

## Main declarations

* Results: `side_block_budget`, `nonfuture_core_side`, `anchor_separated`, `distinct_tuples`, `same_translator_excluded`.
-/

namespace TrilinearHilbert

variable {gap : ℝ}

/-- The blockwise side budgets sum to at most M when the scale blocks
are disjoint. This is the analogue of the label budget. -/
theorem side_block_budget {d J : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (hc : D.core.card=3)
    (S : Fin J → Finset ℤ) (hS : ∀ b, S b ⊆ D.scales)
    (hdis : ∀ b c, b ≠ c → Disjoint (S b) (S c)) :
    (∑ b : Fin J, ∑ s ∈ S b, D.sideBudget s) ≤ D.M := by
  classical
  have he (b : Fin J) : (∑ s ∈ S b, D.sideBudget s) =
      ∑ s ∈ D.scales, if s ∈ S b then D.sideBudget s else 0 := by
    rw [← Finset.sum_filter]
    have h : D.scales.filter (fun s => s ∈ S b) = S b := by
      ext s
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hs => ⟨hS b hs,hs⟩⟩
    rw [h]
  calc
    _ = ∑ b : Fin J, ∑ s ∈ D.scales, if s ∈ S b then D.sideBudget s else 0 :=
      Finset.sum_congr rfl (fun b _ => he b)
    _ = ∑ s ∈ D.scales, ∑ b : Fin J, if s ∈ S b then D.sideBudget s else 0 := Finset.sum_comm
    _ ≤ ∑ s ∈ D.scales, D.sideBudget s := by
      apply Finset.sum_le_sum
      intro s hs
      rw [← Finset.sum_filter]
      let F := (Finset.univ : Finset (Fin J)).filter (fun b => s ∈ S b)
      have hf : F.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro b hb c hc'
        by_contra hne
        exact (Finset.disjoint_left.mp (hdis b c hne)) (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc').2
      have hf' : (F.card:ℝ) ≤ 1 := by exact_mod_cast hf
      calc
        _ = (F.card:ℝ)*D.sideBudget s := by simp [F]
        _ ≤ 1*D.sideBudget s := mul_le_mul_of_nonneg_right hf' (H.side_nonneg s hs)
        _ = _ := one_mul _
    _ ≤ _ := H.side_sum hc

/-- Full fixed core/side nonfuture estimate from the incidence
budget and disjoint scale blocks. -/
theorem nonfuture_core_side {d J : ℕ} (D : ProgressionFamily d) (Cres α : ℝ)
    (H : SparseHypotheses D Cres gap) (hc : D.core.card=3) (hα : 0 ≤ α)
    (i : ProgressionRole) (hi : i ∈ D.core) (S : Fin J → Finset ℤ)
    (hS : ∀ b, S b ⊆ D.scales) (hdis : ∀ b c, b ≠ c → Disjoint (S b) (S c))
    (A : Fin J → Finset ℝ) (hA : ∀ b, A b ⊆ D.labels i)
    (hcap : ∀ b, (∑ s ∈ S b, (D.count s:ℝ)) ≤ α*D.M^2) :
    (∑ b : Fin J, ∑ s ∈ S b,
      ((residualDataRestrict D (fun _ a => a i ∈ futureCoversNonfuture J A b)).count s:ℝ)) ≤
        Real.sqrt (D.L*α)*D.M^2 := by
  classical
  let x : Fin J → ℝ := fun b => (futureCoversNonfuture J A b).card
  let y : Fin J → ℝ := fun b => ∑ s ∈ S b, D.sideBudget s
  let m : Fin J → ℝ := fun b => ∑ s ∈ S b,
    ((residualDataRestrict D (fun _ a => a i ∈ futureCoversNonfuture J A b)).count s:ℝ)
  have hy : ∀ b, 0 ≤ y b := fun b => Finset.sum_nonneg (fun s hs => H.side_nonneg s (hS b hs))
  apply nonfuture_pair_mass m x y α D.L D.M hα (by linarith [H.L_ge])
    (by linarith [H.M_ge]) (fun _ => by dsimp [x]; positivity) hy
    (fun _ => by dsimp [m]; positivity)
  · exact (nonfuture_budget J A (D.labels i) hA).trans (H.label_bound i hi)
  · exact side_block_budget D Cres H hc S hS hdis
  · intro b
    apply le_trans _ (hcap b)
    apply Finset.sum_le_sum
    intro s _
    change (((residualDataRestrict D _).tuples s).card:ℝ) ≤ ((D.tuples s).card:ℝ)
    exact Nat.cast_le.mpr (Finset.card_le_card fun x hx => ((restrict_mem D _ s x).mp hx).1)
  · intro b
    have h := core_side_mass D Cres H hc i hi (S b) (hS b) (futureCoversNonfuture J A b)
      (fun a ha => hA b (Finset.mem_filter.mp ha).1)
    calc
      _ ≤ x b*y b := h
      _ = 1*(x b*y b) := by ring
      _ ≤ D.L*(x b*y b) := mul_le_mul_of_nonneg_right H.L_ge (mul_nonneg (by dsimp [x]; positivity) (hy b))
      _ = _ := by ring

/-- Distinct labels in the first-range anchors inherit the
reserved separation at the minimum first-range radius. -/
theorem anchor_separated {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i : ProgressionRole) (hi : i ∈ D.core) (R : ℝ) (hR : ∀ s ∈ S, R ≤ D.radius s)
    (hSig : 0 ≤ D.Sig) (a b : ℝ) (ha : a ∈ occurrenceIntegrationAnchors D S i) (hb : b ∈ occurrenceIntegrationAnchors D S i)
    (hne : a ≠ b) (n : Fin d → ℤ) (hn : progressionShiftBound n D.Q) :
    D.Sig*R < |a-b+progressionShift n D.zeta| := by
  obtain ⟨s,hs,u,hu,heu⟩ := (anchor_mem D S i a).mp ha
  obtain ⟨t,ht,v,hv,hev⟩ := (anchor_mem D S i b).mp hb
  have hne' : u i ≠ v i := by simpa [heu,hev] using hne
  have hsep := H.separated i hi s (hS hs) t (hS ht) u hu v hv hne' n hn
  rw [heu,hev] at hsep
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hR s hs).trans (le_max_left _ _)) hSig) hsep

/-- Distinct last-range tuples. Pair uniqueness implies their
number is exactly the size of the union of pair images, and every
pair occurs at most L times. -/
theorem distinct_tuples {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (ρ : ℝ) (hm : ρ*D.M^2/8 ≤ ∑ s ∈ S, (D.count s:ℝ)) :
    ρ*D.M^2/(8*D.L) ≤ ((S.biUnion D.tuples).card:ℝ) := by
  classical
  let F := S.biUnion D.tuples
  let P := coloredProgressionsBlockPairs D S i j
  have hP : P ⊆ F.image (fun a => (a i,a j)) := by
    intro p hp
    obtain ⟨s,hs,a,ha,h1,h2⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_image.mpr ⟨a,Finset.mem_biUnion.mpr ⟨s,hs,ha⟩,Prod.ext h1 h2⟩
  have hpc : P.card ≤ F.card := (Finset.card_le_card hP).trans Finset.card_image_le
  have hpc' : (P.card:ℝ) ≤ F.card := by exact_mod_cast hpc
  have h := block_mass_le_edges D Cres H S hS i j hi hj hij
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one H.L_ge
  apply (div_le_iff₀ (show 0 < 8*D.L by positivity)).mpr
  nlinarith only [hm.trans (h.trans (mul_le_mul_of_nonneg_left hpc' hL.le))]

/-- Same-translator output separation, using hereditary label
separation. -/
theorem same_translator_excluded {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres gap) (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (f g : ProgressionTuple) (hf : f ∈ D.tuples s) (hg : g ∈ D.tuples t)
    (i : ProgressionRole) (hi : i ∈ D.core) (hne : f i ≠ g i)
    (a : ℝ) (n : Fin d → ℤ) (u : ℝ) (hn : progressionShiftBound n D.Q)
    (hbox : (a+f i)-(a+g i)= -progressionShift n D.zeta+u)
    (hu : |u| ≤ D.Sig*max (D.radius s) (D.radius t)) : False := by
  have he : f i-g i+progressionShift n D.zeta=u := by linarith
  have hh := H.separated i hi s hs t ht f hf g hg hne n hn
  rw [he] at hh
  exact (not_lt_of_ge hu) hh

end TrilinearHilbert

/-!
# Grid closure

A common grid step and full relaxed hypothesis transport. The original wide-gap theorem still uses gap = 1000.
The grid theorem
uses gap = 50, with mu/2, 2*nu, Sigma/2 and Cres/4.

## Main declarations

* Definitions: `GridBudget`, `gridData`.
* Results: `grid_exists`, `annular_error`, `pair_occurrences`, `grid_closure_incidence`, `pair_labels`, `grid_hypotheses`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

/-- A finite family of strictly positive reals has a positive common lower bound. -/
theorem finite_lower {A : Type*} (S : Finset A) (f : A → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, r ≤ f x := by
  classical
  revert hf
  induction S using Finset.induction_on with
  | empty => intro hf; exact ⟨1, by norm_num, by simp⟩
  | @insert a S ha ih =>
    intro hf
    obtain ⟨r,hr,hlo⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine ⟨min r (f a), lt_min hr (hf a (Finset.mem_insert_self _ _)), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hlo x hx)

structure GridBudget {d : ℕ} (D : ProgressionFamily d) (h : ℝ) : Prop where
  positive : 0 < h
  injective_margin : ∀ i ∈ D.core, ∀ a ∈ D.labels i, ∀ b ∈ D.labels i,
    a ≠ b → 12*h < |a-b|
  separation : ∀ s ∈ D.scales, (12+6*(d:ℝ)*D.Q)*h ≤ D.Sig*D.radius s/2
  annular : ∀ s ∈ D.scales, (54+216*(d:ℝ)*D.B)*h ≤ D.μ*D.radius s/2
  gap : ∀ s ∈ D.scales, 6*(d:ℝ)*D.Q*h ≤ D.μ*D.radius s/1000

/-- Choose a single positive step after the finite data, independent of
which occurrence or shift is subsequently tested. -/
theorem grid_exists {d : ℕ} (D : ProgressionFamily d) (Cres : ℝ)
    (H : SparseHypotheses D Cres) (hc : 0 < Cres) :
    ∃ h : ℝ, GridBudget D h := by
  classical
  let A := D.core.biUnion D.labels
  let f : ℝ × ℝ → ℝ := fun p => if p.1=p.2 then 1 else |p.1-p.2|
  obtain ⟨e,he,heA⟩ := finite_lower (A.product A) f (by
    intro p hp
    dsimp [f]
    split_ifs with hh
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr hh))
  obtain ⟨r,hr,hrS⟩ := finite_lower D.scales D.radius (by
    intro s hs
    unfold ProgressionFamily.radius
    have hp := H.radius_pos
    positivity)
  have hQ : 0 ≤ D.Q := le_trans (by have hb := H.B_ge; positivity) H.shift_reserve
  have hSig : 0 < D.Sig := lt_of_lt_of_le (by have hn := H.nu_ge; positivity) H.separation_reserve
  let K : ℝ := 1+12+6*(d:ℝ)*D.Q+54+216*(d:ℝ)*D.B
  have hK : 0 < K := by dsimp [K]; have hb := H.B_ge; positivity
  let m := min (D.Sig*r/2) (D.μ*r/1000)
  have hm : 0 < m := lt_min (by positivity) (by have hp := H.mu_pos; positivity)
  let h := min (e/24) (m/K)
  have hh : 0 < h := lt_min (by positivity) (div_pos hm hK)
  have heh : h ≤ e/24 := min_le_left _ _
  have hKh : K*h ≤ m := by
    have ht : h ≤ m/K := min_le_right _ _
    have := (le_div_iff₀ hK).mp ht
    simpa [mul_comm] using this
  have hdB : 0 ≤ (d:ℝ)*D.B := mul_nonneg (by positivity) (by linarith [H.B_ge])
  have h1 : (12+6*(d:ℝ)*D.Q) ≤ K := by dsimp [K]; nlinarith only [hdB]
  have h2 : (54+216*(d:ℝ)*D.B) ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (show 0 ≤ (d:ℝ) by positivity) hQ]
  have h3 : 6*(d:ℝ)*D.Q ≤ K := by dsimp [K]; nlinarith only [hdB]
  refine ⟨h,hh,?_,?_,?_,?_⟩
  · intro i hi a ha b hb hab
    have hap : a ∈ A := Finset.mem_biUnion.mpr ⟨i,hi,ha⟩
    have hbp : b ∈ A := Finset.mem_biUnion.mpr ⟨i,hi,hb⟩
    have hbound := heA (a,b) (Finset.mem_product.mpr ⟨hap,hbp⟩)
    simp [f,hab] at hbound
    linarith
  · intro s hs
    calc
      _ ≤ K*h := mul_le_mul_of_nonneg_right h1 hh.le
      _ ≤ m := hKh
      _ ≤ D.Sig*r/2 := min_le_left _ _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hrS s hs) hSig.le]
  · intro s hs
    have hmu := H.mu_pos
    calc
      _ ≤ K*h := mul_le_mul_of_nonneg_right h2 hh.le
      _ ≤ m := hKh
      _ ≤ D.μ*r/1000 := min_le_right _ _
      _ ≤ D.μ*D.radius s/1000 := by nlinarith [mul_le_mul_of_nonneg_left (hrS s hs) hmu.le]
      _ ≤ _ := by nlinarith [mul_pos hmu (hr.trans_le (hrS s hs))]
  · intro s hs
    calc
      _ ≤ K*h := mul_le_mul_of_nonneg_right h3 hh.le
      _ ≤ m := hKh
      _ ≤ D.μ*r/1000 := min_le_right _ _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hrS s hs) H.mu_pos.le]

/-- Transport all three coefficients of an annular witness. -/
theorem annular_error {d : ℕ} (D : ProgressionFamily d) (h : ℝ) (hh : 0 < h)
    (a : ProgressionTuple) (T : Finset ProgressionRole) (hc : T.card=3) (l : ProgressionRole)
    (n : Fin d → ℤ) (hB : 0 ≤ D.B) (hn : progressionShiftBound n D.B) :
    |((∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*gridApproximationRound h (a i)) +
      36*progressionShift n (fun j => gridApproximationRound h (D.zeta j))) -
      ((∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i)+36*progressionShift n D.zeta)| ≤
      (54+216*(d:ℝ)*D.B)*h := by
  have hshift := shift_error n D.zeta (fun j => gridApproximationRound h (D.zeta j)) D.B (6*h)
    hB (by positivity) hn (fun j => round_error h (D.zeta j) hh)
  have hsum : |∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(gridApproximationRound h (a i)-a i)| ≤ 54*h := by
    calc
      _ ≤ ∑ i ∈ T, |((i.val:ℝ)-(l.val:ℝ))*(gridApproximationRound h (a i)-a i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ T, 3*(6*h) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        apply mul_le_mul _ (round_error h (a i) hh) (abs_nonneg _) (by norm_num)
        have hi3 : (i.val:ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
        have hl3 : (l.val:ℝ) ≤ 3 := by exact_mod_cast (show l.val ≤ 3 by omega)
        exact abs_le.mpr ⟨by have := Nat.cast_nonneg (α := ℝ) i.val; linarith,
          by have := Nat.cast_nonneg (α := ℝ) l.val; linarith⟩
      _ = _ := by simp [hc] <;> ring
  rw [show (∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*gridApproximationRound h (a i)) +
      36*progressionShift n (fun j => gridApproximationRound h (D.zeta j)) -
      ((∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i)+36*progressionShift n D.zeta) =
      (∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(gridApproximationRound h (a i)-a i)) +
      36*(progressionShift n (fun j => gridApproximationRound h (D.zeta j))-progressionShift n D.zeta) by
        simp only [mul_sub,Finset.sum_sub_distrib]; ring]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 54*h+36*((d:ℝ)*D.B*(6*h)) := by rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (36:ℝ))]; linarith
    _ = _ := by ring

noncomputable def gridData {d : ℕ} (D : ProgressionFamily d) (h : ℝ) : ProgressionFamily d :=
  {roundedData D h with μ := D.μ/2, ν := 2*D.ν, Sig := D.Sig/2}

/-- Every rounded pair occurrence comes from the corresponding original pair. -/
theorem pair_occurrences {d : ℕ} (D : ProgressionFamily d) (Cres h : ℝ)
    (H : SparseHypotheses D Cres) (G : GridBudget D h)
    (i j : ProgressionRole) (hi : i ∈ D.core) (hj : j ∈ D.core)
    (a b : ℝ) (ha : a ∈ D.labels i) (hb : b ∈ D.labels j) :
    pairOccurrences (gridData D h) i j (gridApproximationRound h a) (gridApproximationRound h b) ⊆
      pairOccurrences D i j a b := by
  classical
  intro s hs
  have hh := Finset.mem_filter.mp hs
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (show (gridApproximationRound h a,gridApproximationRound h b) ∈
    progressionPairSet (gridData D h) i j s from hh.2)
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show t ∈ (D.tuples s).image (roundedTuple h) from ht)
  have hlabels := (H.tuple_labels s hh.1 u hu).1
  have h1 := round_injective (D.labels i) h G.positive (G.injective_margin i hi)
    (hlabels i hi) ha (congrArg Prod.fst he)
  have h2 := round_injective (D.labels j) h G.positive (G.injective_margin j hj)
    (hlabels j hj) hb (congrArg Prod.snd he)
  exact Finset.mem_filter.mpr ⟨hh.1,Finset.mem_image.mpr ⟨u,hu,Prod.ext h1 h2⟩⟩

/-- Exact transport of incidence at a rounded label. -/
theorem grid_closure_incidence {d : ℕ} (D : ProgressionFamily d) (Cres h : ℝ)
    (H : SparseHypotheses D Cres) (G : GridBudget D h)
    (i : ProgressionRole) (hi : i ∈ D.core) (s : ℤ) (hs : s ∈ D.scales) (a : ℝ) (ha : a ∈ D.labels i) :
    labelIncidence (gridData D h) i (gridApproximationRound h a) s = labelIncidence D i a s := by
  classical
  have hinj := fun j hj => round_injective (D.labels j) h G.positive (G.injective_margin j hj)
  have he : ((gridData D h).tuples s).filter (fun t => t i=gridApproximationRound h a) =
      ((D.tuples s).filter (fun t => t i=a)).image (roundedTuple h) := by
    ext t
    constructor
    · intro ht
      obtain ⟨ht,hc⟩ := Finset.mem_filter.mp ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show t ∈ (D.tuples s).image (roundedTuple h) from ht)
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hinj i hi ((H.tuple_labels s hs u hu).1 i hi) ha hc⟩,rfl⟩
    · intro ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hu,hc⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,by simp [roundedTuple,hc]⟩
  unfold labelIncidence
  rw [he]
  exact Finset.card_image_iff.mpr (fun u hu v hv he =>
    tuple_injective D Cres h H hinj s s hs hs u v (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 he)

/-- A nonempty rounded pair-occurrence set supplies both original labels. -/
theorem pair_labels {d : ℕ} (D : ProgressionFamily d) (Cres h : ℝ)
    (H : SparseHypotheses D Cres) (i j : ProgressionRole) (hi : i ∈ D.core)
    (hj : j ∈ D.core) (a b : ℝ)
    (s : ℤ) (hs : s ∈ pairOccurrences (gridData D h) i j a b) :
    a ∈ (D.labels i).image (gridApproximationRound h) ∧ b ∈ (D.labels j).image (gridApproximationRound h) := by
  classical
  have hh := Finset.mem_filter.mp hs
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (show (a,b) ∈
    progressionPairSet (gridData D h) i j s from hh.2)
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show t ∈ (D.tuples s).image (roundedTuple h) from ht)
  have hlabels := (H.tuple_labels s hh.1 u hu).1
  exact ⟨Finset.mem_image.mpr ⟨u i,hlabels i hi,congrArg Prod.fst he⟩,
    Finset.mem_image.mpr ⟨u j,hlabels j hj,congrArg Prod.snd he⟩⟩

/-- The rounded data satisfy the complete relaxed record, with the original
occurrence budgets and shift reserve. The weaker gap is explicit in the type. -/
theorem grid_hypotheses {d : ℕ} (D : ProgressionFamily d) (Cres h : ℝ)
    (H : SparseHypotheses D Cres) (hc : 0 < Cres) (G : GridBudget D h) :
    SparseHypotheses (gridData D h) (Cres/4) 50 := by
  classical
  have hinj := fun j hj => round_injective (D.labels j) h G.positive (G.injective_margin j hj)
  have hQ : 0 ≤ D.Q := le_trans (by have hb := H.B_ge; positivity) H.shift_reserve
  have hSig : 0 < D.Sig := lt_of_lt_of_le (by have hn := H.nu_ge; positivity) H.separation_reserve
  have hB : 0 ≤ D.B := by linarith [H.B_ge]
  have hμν := H.mu_le.trans H.nu_ge
  have hr (s : ℤ) : 0 < D.radius s := by
    unfold ProgressionFamily.radius
    have hp := H.radius_pos
    positivity
  refine {
    core_card := H.core_card
    radius_pos := H.radius_pos
    M_ge := H.M_ge
    L_ge := H.L_ge
    B_ge := H.B_ge
    mu_pos := (by change 0 < D.μ/2; linarith [H.mu_pos])
    mu_le := (by change D.μ/2 ≤ 1; linarith [H.mu_le])
    nu_ge := (by change 1 ≤ 2*D.ν; linarith [H.nu_ge])
    label_bound := ?_
    tuple_labels := ?_
    pair_unique := ?_
    pair_occurs := ?_
    side_nonneg := H.side_nonneg
    side_sum := H.side_sum
    side_incidence := ?_
    separated := ?_
    annular := ?_
    pure_shift_gap := ?_
    shift_reserve := ?_
    separation_reserve := ?_ }
  · intro i hi
    change (((D.labels i).image (gridApproximationRound h)).card:ℝ) ≤ D.M
    exact (show (((D.labels i).image (gridApproximationRound h)).card:ℝ) ≤ (D.labels i).card by
      exact_mod_cast Finset.card_image_le).trans (H.label_bound i hi)
  · intro s hs t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (show t ∈ (D.tuples s).image (roundedTuple h) from ht)
    have hlabels := H.tuple_labels s hs a ha
    refine ⟨fun i hi => Finset.mem_image.mpr ⟨a i,hlabels.1 i hi,rfl⟩,?_⟩
    intro i hi
    change gridApproximationRound h (a i) = 0
    rw [hlabels.2 i hi]
    simp [gridApproximationRound]
  · intro i hi j hj hij s hs t ht a ha b hb h1 h2
    exact pair_unique_preserved D Cres h H hinj i j hi hj hij s t hs ht a b ha hb h1 h2
  · intro i hi j hj hij a b
    let S := pairOccurrences (gridData D h) i j a b
    by_cases hS : S.Nonempty
    · obtain ⟨s,hs⟩ := hS
      obtain ⟨ha,hb⟩ := pair_labels D Cres h H i j hi hj a b s hs
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      have ht := Finset.card_le_card (pair_occurrences D Cres h H G i j hi hj x y hx hy)
      exact (show ((pairOccurrences (gridData D h) i j (gridApproximationRound h x) (gridApproximationRound h y)).card:ℝ) ≤
        (pairOccurrences D i j x y).card by exact_mod_cast ht).trans (H.pair_occurs i hi j hj hij x y)
    · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      change (S.card:ℝ) ≤ D.L
      rw [he]
      simpa using (show 0 ≤ D.L by linarith [H.L_ge])
  · intro hc3 s hs i hi a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (show a ∈ (D.labels i).image (gridApproximationRound h) from ha)
    rw [grid_closure_incidence D Cres h H G i hi s hs x hx]
    exact H.side_incidence hc3 s hs i hi x hx
  · intro i hi s hs t ht a ha b hb hab n hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show a ∈ (D.tuples s).image (roundedTuple h) from ha)
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show b ∈ (D.tuples t).image (roundedTuple h) from hb)
    have hne : u i ≠ v i := by intro he; apply hab; simp [roundedTuple,he]
    have hsep := H.separated i hi s hs t ht u hu v hv hne n hn
    have hsh := shift_error n D.zeta (fun j => gridApproximationRound h (D.zeta j)) D.Q (6*h)
      hQ (by have hh := G.positive; positivity) hn (fun j => round_error h (D.zeta j) G.positive)
    have hR : 0 < max (D.radius s) (D.radius t) := (hr s).trans_le (le_max_left _ _)
    have hbud := G.separation s hs
    have hbud' : 2*(6*h)+(d:ℝ)*D.Q*(6*h) ≤ D.Sig*max (D.radius s) (D.radius t)/2 := by
      have hh := mul_le_mul_of_nonneg_left (le_max_left (D.radius s) (D.radius t)) hSig.le
      nlinarith only [hbud,hh]
    exact grid_approximation_separation_margin (u i) (gridApproximationRound h (u i)) (progressionShift n D.zeta)
      (progressionShift n (fun j => gridApproximationRound h (D.zeta j))) (v i) (gridApproximationRound h (v i)) D.Sig
      (max (D.radius s) (D.radius t)) (6*h) ((d:ℝ)*D.Q*(6*h)) hSig hR
      (round_error h (u i) G.positive) (round_error h (v i) G.positive) hsh hsep hbud'
  · intro s hs a ha T hT hcard l hl
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show a ∈ (D.tuples s).image (roundedTuple h) from ha)
    obtain ⟨n,hn,hlo,hhi⟩ := H.annular s hs u hu T hT hcard l hl
    have he := (annular_error D h G.positive u T hcard l n hB hn).trans (G.annular s hs)
    exact ⟨n,hn,abs_annular_margin _ _ D.μ D.ν (D.radius s) H.mu_pos hμν (hr s) hlo hhi he⟩
  · intro s hs hocc n hn
    obtain ⟨a,ha⟩ := hocc
    obtain ⟨u,hu,_⟩ := Finset.mem_image.mp (show a ∈ (D.tuples s).image (roundedTuple h) from ha)
    have hsh := shift_error n D.zeta (fun j => gridApproximationRound h (D.zeta j)) D.Q (6*h)
      hQ (by have hh := G.positive; positivity) hn (fun j => round_error h (D.zeta j) G.positive)
    have he : |progressionShift n (fun j => gridApproximationRound h (D.zeta j))-progressionShift n D.zeta| ≤ D.μ*D.radius s/1000 := by
      have hb := G.gap s hs
      nlinarith only [hsh,hb]
    have hh := gap_margin _ _ D.μ D.ν (D.radius s) H.mu_pos hμν (hr s)
      (H.pure_shift_gap s hs ⟨u,hu⟩ n hn) he
    change ¬ (D.μ/2*D.radius s/50 ≤ |progressionShift n (fun j => gridApproximationRound h (D.zeta j))| ∧
      |progressionShift n (fun j => gridApproximationRound h (D.zeta j))| ≤ 50*(2*D.ν)*D.radius s)
    convert hh using 2 <;> ring
  · change Cres/4*((d:ℝ)+1)^2*D.B ≤ D.Q
    have ht := H.shift_reserve
    have hn : 0 ≤ Cres*((d:ℝ)+1)^2*D.B := by positivity
    nlinarith only [ht,hn]
  · change Cres/4*((d:ℝ)+1)^2*(2*D.ν) ≤ D.Sig/2
    nlinarith only [H.separation_reserve]

end TrilinearHilbert

/-!
# Grid difference covers

Turn the already constructed real difference covers into the
finite neighborhoods used by the additive-growth theorem.

## Main declarations

* Definitions: `OnGrid`.
* Results: `grid_shift`, `diff_grid`, `paperU_intro`, `real_difference_finite`, `real_cover_finite`, `grid_block_covers`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

def OnGrid (h x : ℝ) : Prop := ∃ k : ℤ, x = h*(k:ℝ)

theorem round_on_grid (h x : ℝ) : OnGrid h (gridApproximationRound h x) := by
  refine ⟨6*Int.floor (x/(6*h)),?_⟩
  unfold gridApproximationRound
  push_cast
  ring

theorem grid_sub (h a b : ℝ) (ha : OnGrid h a) (hb : OnGrid h b) :
    OnGrid h (a-b) := by
  obtain ⟨k,rfl⟩ := ha
  obtain ⟨m,rfl⟩ := hb
  refine ⟨k-m,?_⟩
  push_cast
  ring

theorem grid_shift {d : ℕ} (h : ℝ) (ζ : Fin d → ℝ)
    (hz : ∀ j, OnGrid h (ζ j)) (n : Fin d → ℤ) : OnGrid h (6*progressionShift n ζ) := by
  classical
  choose k hk using hz
  refine ⟨6*∑ j, n j*k j,?_⟩
  push_cast
  unfold progressionShift
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hk j]
  ring

theorem diff_grid (h : ℝ) (A : Finset ℝ) (hA : ∀ a ∈ A, OnGrid h a) :
    ∀ x ∈ denseCoverIntegrationDiff A, OnGrid h x := by
  classical
  intro x hx
  obtain ⟨a,ha,b,hb,he⟩ := (mem_sumset A (A.image Neg.neg) x).mp hx
  obtain ⟨c,hc,hcb⟩ := Finset.mem_image.mp hb
  have hx' : x=a-c := by rw [he,← hcb]; ring
  rw [hx']
  exact grid_sub h a c (hA a ha) (hA c hc)

/-- An integral shift plus a grid error lies in the finite box. -/
theorem paperU_intro {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ) (N K t : ℤ)
    (n : Fin d → ℤ) (k : ℤ) (hn : ∀ j, |n j| ≤ t*N) (hk : |k| ≤ t*K) :
    6*progressionShift n ζ+h*(k:ℝ) ∈ neighborhoodUAux ζ h N K t := by
  classical
  unfold neighborhoodUAux neighborhoodU
  apply Finset.mem_image.mpr
  refine ⟨Fin.cases k n,(neighborhood_mem_box _ _ _).mpr ?_,?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hk
    · simpa using hn i
  · simp [neighborhoodLinear,Fin.sum_univ_succ,progressionShift,Finset.mul_sum] <;> ring

/-- The difference of two real-neighborhood witnesses is in the finite
U(2), provided the difference and frequencies lie on the grid. -/
theorem real_difference_finite {d : ℕ} (ζ : Fin d → ℝ) (h B W x : ℝ)
    (hh : 0 < h) (hz : ∀ j, OnGrid h (ζ j)) (hx : OnGrid h x)
    (N K : ℤ) (hN : B ≤ (N:ℝ)) (hK : W ≤ h*(K:ℝ))
    (u v : ℝ) (hu : u ∈ differencePackingNeighborhood ζ B W) (hv : v ∈ differencePackingNeighborhood ζ B W)
    (he : x=u-v) : x ∈ neighborhoodUAux ζ h N K 2 := by
  obtain ⟨n,hn,a,ha,heu⟩ := hu
  obtain ⟨m,hm,b,hb,hev⟩ := hv
  let p : Fin d → ℤ := fun j => n j-m j
  have hp : ∀ j, |p j| ≤ 2*N := by
    intro j
    have ht : |(p j:ℝ)| ≤ 2*(N:ℝ) := by
      dsimp [p]
      push_cast
      linarith [compat_abs_sub_le (n j:ℝ) (m j:ℝ),hn j,hm j]
    exact_mod_cast ht
  have hshift : progressionShift p ζ = progressionShift n ζ-progressionShift m ζ := by
    simp only [p,progressionShift,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  have hex : x-6*progressionShift p ζ=a-b := by rw [he,heu,hev,hshift]; ring
  obtain ⟨k,hk⟩ := grid_sub h x (6*progressionShift p ζ) hx (grid_shift h ζ hz p)
  have hkb : |k| ≤ 2*K := by
    have ht : h*|(k:ℝ)| ≤ h*(2*(K:ℝ)) := by
      have hh' : |h*(k:ℝ)| ≤ 2*W := by
        rw [← hk,hex]
        linarith [compat_abs_sub_le a b]
      rw [abs_mul,abs_of_pos hh] at hh'
      linarith
    have ht' := le_of_mul_le_mul_left ht hh
    exact_mod_cast ht'
  have hx' : x=6*progressionShift p ζ+h*(k:ℝ) := by linarith
  rw [hx']
  exact paperU_intro ζ h N K 2 p k hp hkb

/-- Upgrade every difference of a covered set using the existing
packing centers, without increasing their cardinality. -/
theorem real_cover_finite {d : ℕ} (ζ : Fin d → ℝ) (h B W : ℝ)
    (hh : 0 < h) (hz : ∀ j, OnGrid h (ζ j)) (A P : Finset ℝ)
    (hA : ∀ a ∈ A, OnGrid h a) (hP : P ⊆ denseCoverIntegrationDiff A)
    (N K : ℤ) (hN : B ≤ (N:ℝ)) (hK : W ≤ h*(K:ℝ))
    (hcover : ∀ x ∈ denseCoverIntegrationDiff A, ∃ y ∈ P, ∃ u ∈ differencePackingNeighborhood ζ B W,
      ∃ v ∈ differencePackingNeighborhood ζ B W, x-y=u-v) :
    denseCoverIntegrationDiff A ⊆ iteratedSumset P (neighborhoodUAux ζ h N K 2) := by
  intro x hx
  obtain ⟨y,hy,u,hu,v,hv,he⟩ := hcover x hx
  have hg := diff_grid h A hA
  have hd := grid_sub h x y (hg x hx) (hg y (hP hy))
  exact (mem_sumset _ _ _).mpr ⟨y,hy,x-y,
    real_difference_finite ζ h B W (x-y) hh hz hd N K hN hK u v hu hv he,by ring⟩

/-- Integrated per-block theorem on the rounded record. The existing
residual graph construction now yields the finite covers needed by Z_i. -/
theorem grid_block_covers {d : ℕ} (D : ProgressionFamily d) (Cres h : ℝ)
    (H : SparseHypotheses D Cres) (hc : 0 < Cres) (G : GridBudget D h)
    (S : Finset ℤ) (hS : S ⊆ D.scales) (i j k l : ProgressionRole)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (κ r : ℝ) (hκ : 0 < κ) (hr : 0 ≤ r) (hR : ∀ s ∈ S, D.radius s ≤ r)
    (N K : ℤ) (hN : 24*D.B ≤ (N:ℝ)) (hK : 8*D.ν*r ≤ h*(K:ℝ)) :
    let E := gridData D h
    ∃ (pieces : List (Finset ℝ)) (R : Finset ℝ), R ⊆ E.labels i ∧
      (∑ s ∈ S, ((residualDataRestrict E (fun _ a => a i ∈ R)).count s:ℝ)) ≤ κ*E.M^2 ∧
      (∀ A ∈ pieces, A ⊆ E.labels i ∧ ∃ P : Finset ℝ,
        (P.card:ℝ) ≤ E.M^4/((κ/E.L)^5*E.M^3/(8*1600^2)) ∧
        denseCoverIntegrationDiff A ⊆ iteratedSumset P (neighborhoodUAux E.zeta h N K 2)) ∧
      (∀ a ∈ E.labels i, a ∈ R ∨ ∃ A ∈ pieces, a ∈ A) ∧
      (pieces.length:ℝ)*((κ/E.L)*E.M/5) ≤ E.M := by
  classical
  dsimp only
  let E := gridData D h
  have HE := grid_hypotheses D Cres h H hc G
  obtain ⟨ps,R,hRsub,hm,hps,hcov,hbudget⟩ := block_covers E (Cres/4) HE S hS i j k l
    hi hj hk hij hik hjk hli hlj hlk κ r hκ hr hR
  refine ⟨ps,R,hRsub,hm,?_,hcov,hbudget⟩
  intro A hA
  obtain ⟨hsub,P,hP,hcard,hcover⟩ := hps A hA
  refine ⟨hsub,P,hcard,?_⟩
  apply real_cover_finite E.zeta h (24*E.B) (4*E.ν*r) G.positive
    (fun j => round_on_grid h (D.zeta j)) A P ?_ hP N K hN ?_ hcover
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (show a ∈ (D.labels i).image (gridApproximationRound h) from hsub ha)
    exact round_on_grid h x
  · change 4*(2*D.ν)*r ≤ h*(K:ℝ)
    nlinarith only [hK]

end TrilinearHilbert

/-!
# Translator selection

Separated integer scale selection and quantitative
annular margins for the four-range argument.

## Main declarations

* Results: `thin_scales`, `radius_gap`, `middle_gap`, `small_residuals`, `relaxed_gap_excludes`.
-/

namespace TrilinearHilbert

/-- Thin an arbitrary finite set of occupied dyadic scales. The selected
indices differ by more than k and the lost factor is at most 2k+1. -/
theorem thin_scales (S : Finset ℤ) (k : ℕ) :
    ∃ P : Finset ℤ, P ⊆ S ∧
      (∀ s ∈ P, ∀ t ∈ P, s ≠ t → (k:ℤ) < |s-t|) ∧
      S.card ≤ P.card*(2*k+1) := by
  classical
  let near : ℤ → ℤ → Prop := fun s t => |s-t| ≤ (k:ℤ)
  obtain ⟨P,hsub,hsep,hcov⟩ := finite_packing S near
    (fun x => by simp [near]) (fun x y h => by
      change |y-x| ≤ (k:ℤ)
      rw [abs_sub_comm]
      exact h)
  let I := fun t : ℤ => Finset.Icc (t-(k:ℤ)) (t+(k:ℤ))
  have hS : S ⊆ P.biUnion I := by
    intro s hs
    obtain ⟨t,ht,hst⟩ := hcov s hs
    refine Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_Icc.mpr ?_⟩
    have hh := abs_le.mp (show |s-t| ≤ (k:ℤ) from hst)
    omega
  have hI (t : ℤ) : (I t).card=2*k+1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  refine ⟨P,hsub,fun s hs t ht hne => lt_of_not_ge (hsep s hs t ht hne),?_⟩
  calc
    S.card ≤ (P.biUnion I).card := Finset.card_le_card hS
    _ ≤ ∑ t ∈ P, (I t).card := Finset.card_biUnion_le
    _ = _ := by simp [hI]

/-- Integer-scale spacing controls reciprocal scales, uniformly
in the real starting scale. -/
theorem radius_gap {d : ℕ} (D : ProgressionFamily d) (s t : ℤ) (k : ℕ)
    (h0 : 0 < D.R0) (hst : (k:ℤ) ≤ s-t) :
    (2:ℝ)^k * D.radius t ≤ D.radius s := by
  let n : ℕ := (s-t-(k:ℤ)).toNat
  have he : (n:ℤ) = s-t-(k:ℤ) := Int.toNat_of_nonneg (by omega)
  have hs : s=t+(k:ℤ)+(n:ℤ) := by omega
  have hn : 1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; linarith
  unfold ProgressionFamily.radius
  rw [hs,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast]
  have hp : 0 ≤ D.R0*(2:ℝ)^t*(2:ℝ)^k := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hn hp]

/-- The intermediate range forces a large integer index gap when all of
its distinct indices lie strictly between two chosen indices. -/
theorem middle_gap (C : Finset ℤ) (s t : ℤ)
    (hC : ∀ u ∈ C, t < u ∧ u < s) (h : t < s) :
    (C.card:ℤ)+1 ≤ s-t := by
  classical
  have hs : C ⊆ Finset.Icc (t+1) (s-1) := by
    intro u hu
    exact Finset.mem_Icc.mpr (by have hh := hC u hu; omega)
  have hc := Finset.card_le_card hs
  rw [Int.card_Icc] at hc
  omega

/-- The dominance needed for the annular difference follows directly
from the three smaller radii and a factor-Gamma margin. -/
theorem small_residuals (μ ν R r1 r2 r3 Γ a b c : ℝ)
    (hμ : 0 < μ) (hν : 0 ≤ ν) (hR : 0 < R) (hΓ : 0 < Γ)
    (hlarge : 30*ν ≤ μ*Γ)
    (hr1 : Γ*r1 ≤ R) (hr2 : Γ*r2 ≤ R) (hr3 : Γ*r3 ≤ R)
    (ha : |a| ≤ ν*r1) (hb : |b| ≤ ν*r2) (hc : |c| ≤ ν*r3) :
    |a|+|b|+|c| ≤ μ*R/10 := by
  refine le_of_mul_le_mul_right ?_ hΓ
  have h1 := mul_le_mul_of_nonneg_left hr1 hν
  have h2 := mul_le_mul_of_nonneg_left hr2 hν
  have h3 := mul_le_mul_of_nonneg_left hr3 hν
  have h4 := mul_le_mul_of_nonneg_right hlarge hR.le
  have h5 := mul_le_mul_of_nonneg_right ha hΓ.le
  have h6 := mul_le_mul_of_nonneg_right hb hΓ.le
  have h7 := mul_le_mul_of_nonneg_right hc hΓ.le
  nlinarith only [h1,h2,h3,h4,h5,h6,h7]

/-- The relaxed gap with factor 50 still excludes the collisions in the
paper. No appeal to the original factor-1000 hypothesis after rounding. -/
theorem relaxed_gap_excludes {d : ℕ} (D : ProgressionFamily d)
    (Cres : ℝ) (H : SparseHypotheses D Cres 50) (s : ℤ) (hs : s ∈ D.scales)
    (hocc : (D.tuples s).Nonempty) (n : Fin d → ℤ) (hn : progressionShiftBound n D.Q)
    (res err : ℝ) (hlo : 9*D.μ*D.radius s/10 ≤ |res|)
    (hhi : |res| ≤ 2*D.ν*D.radius s) (herr : |err| ≤ D.μ*D.radius s/10)
    (he : res=progressionShift n D.zeta+err) : False := by
  have hr : 0 < D.radius s := by unfold ProgressionFamily.radius; have h := H.radius_pos; positivity
  have h1 : |res| ≤ |progressionShift n D.zeta|+|err| := by rw [he]; exact abs_add_le _ _
  have h2 : |progressionShift n D.zeta| ≤ |res|+|err| := by
    rw [show progressionShift n D.zeta=res-err by linarith]
    exact compat_abs_sub_le _ _
  apply H.pure_shift_gap s hs hocc n hn
  constructor <;> nlinarith only [hlo,hhi,herr,h1,h2,mul_pos H.mu_pos hr,
    mul_nonneg (sub_nonneg.mpr (H.mu_le.trans H.nu_ge)) hr.le]

end TrilinearHilbert

/-!
# Global occurrences

Global occurrence classification for Lemma 9.1, p.84. The finite keys record the current block, the excluded
role, and three
future block/subset choices.

## Main declarations

* Definitions: `GlobalOccurrencesKey`, `globalOccurrencesRoles`, `globalOccurrencesOwn`, `globalOccurrencesFuture`, `globalOccurrencesFits`.
* Results: `nonfuture_core`, `global_occurrences_cover_card`, `block_classification_count`, `uncovered_count`, `missing_residual`, `global_uncovered`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

abbrev GlobalOccurrencesKey (J K : ℕ) :=
  Fin J × Fin 4 × (Fin J × Fin K) × (Fin J × Fin K) × (Fin J × Fin K)

/-- The three roles other than the excluded role, in increasing order. -/
def globalOccurrencesRoles (l : Fin 4) : Fin 3 → Fin 4 := l.succAbove

theorem roles_ne (l : Fin 4) (r : Fin 3) : globalOccurrencesRoles l r ≠ l := by
  fin_cases l <;> fin_cases r <;> decide

theorem roles_injective (l : Fin 4) : Function.Injective (globalOccurrencesRoles l) := by
  have h : ∀ l : Fin 4, ∀ i j : Fin 3, globalOccurrencesRoles l i = globalOccurrencesRoles l j → i = j := by decide
  exact h l

/-- Four roles either supply two distinct failures or all three roles
other than some excluded role succeed. This is pure finite logic. -/
theorem role_dichotomy (F : Fin 4 → Prop) :
    (∃ i j : Fin 4, i < j ∧ ¬ F i ∧ ¬ F j) ∨
      (∃ l : Fin 4, F (globalOccurrencesRoles l 0) ∧ F (globalOccurrencesRoles l 1) ∧ F (globalOccurrencesRoles l 2)) := by
  classical
  by_cases h0 : F 0 <;> by_cases h1 : F 1 <;> by_cases h2 : F 2 <;> by_cases h3 : F 3 <;>
    first
    | exact Or.inl ⟨0,1,by decide,h0,h1⟩
    | exact Or.inl ⟨0,2,by decide,h0,h2⟩
    | exact Or.inl ⟨0,3,by decide,h0,h3⟩
    | exact Or.inl ⟨1,2,by decide,h1,h2⟩
    | exact Or.inl ⟨1,3,by decide,h1,h3⟩
    | exact Or.inl ⟨2,3,by decide,h2,h3⟩
    | exact Or.inr ⟨0,by exact h1,by exact h2,by exact h3⟩
    | exact Or.inr ⟨1,by exact h0,by exact h2,by exact h3⟩
    | exact Or.inr ⟨2,by exact h0,by exact h1,by exact h3⟩
    | exact Or.inr ⟨3,by exact h0,by exact h1,by exact h2⟩

noncomputable def globalOccurrencesOwn {J K : ℕ} (C : Fin J → Fin 4 → Fin K → Finset ℝ)
    (b : Fin J) (i : Fin 4) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion (C b i)

theorem own_mem {J K : ℕ} (C : Fin J → Fin 4 → Fin K → Finset ℝ)
    (b : Fin J) (i : Fin 4) (a : ℝ) : a ∈ globalOccurrencesOwn C b i ↔ ∃ k, a ∈ C b i k := by
  classical
  simp [globalOccurrencesOwn]

/-- Future is a later cover membership, and a side is never future. -/
def globalOccurrencesFuture {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (a : ProgressionTuple) (i : Fin 4) : Prop :=
  i ∈ D.core ∧ ∃ c : Fin J, b < c ∧ ∃ k : Fin K, a i ∈ C c i k

/-- Exact predicate for a future combination. -/
def globalOccurrencesFits {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (a : ProgressionTuple)
    (key : GlobalOccurrencesKey J K) : Prop :=
  key.1 = b ∧
  let l := key.2.1
  let p := key.2.2.1
  let q := key.2.2.2.1
  let r := key.2.2.2.2
  (globalOccurrencesRoles l 0 ∈ D.core ∧ b < p.1 ∧ a (globalOccurrencesRoles l 0) ∈ C p.1 (globalOccurrencesRoles l 0) p.2) ∧
  (globalOccurrencesRoles l 1 ∈ D.core ∧ b < q.1 ∧ a (globalOccurrencesRoles l 1) ∈ C q.1 (globalOccurrencesRoles l 1) q.2) ∧
  (globalOccurrencesRoles l 2 ∈ D.core ∧ b < r.1 ∧ a (globalOccurrencesRoles l 2) ∈ C r.1 (globalOccurrencesRoles l 2) r.2)

theorem global_occurrences_classify {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (a : ProgressionTuple) :
    (∃ i j : Fin 4, i < j ∧ ¬ globalOccurrencesFuture D C b a i ∧ ¬ globalOccurrencesFuture D C b a j) ∨
      ∃ key : GlobalOccurrencesKey J K, globalOccurrencesFits D C b a key := by
  rcases role_dichotomy (globalOccurrencesFuture D C b a) with h | ⟨l,h0,h1,h2⟩
  · exact Or.inl h
  · obtain ⟨hi,c,hc,k,hk⟩ := h0
    obtain ⟨hj,e,he,m,hm⟩ := h1
    obtain ⟨ht,f,hf,n,hn⟩ := h2
    exact Or.inr ⟨(b,l,(c,k),(e,m),(f,n)),rfl,⟨hi,hc,hk⟩,⟨hj,he,hm⟩,⟨ht,hf,hn⟩⟩

theorem nonfuture_core {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (a : ProgressionTuple) (i : Fin 4)
    (hi : i ∈ D.core) (hc : a i ∈ globalOccurrencesOwn C b i) :
    ¬ globalOccurrencesFuture D C b a i ↔ a i ∈ futureCoversNonfuture J (fun e => globalOccurrencesOwn C e i) b := by
  classical
  simp only [futureCoversNonfuture,Finset.mem_filter]
  constructor
  · intro h
    refine ⟨hc,?_⟩
    rintro ⟨e,he,hm⟩
    obtain ⟨k,hk⟩ := (own_mem C e i (a i)).mp hm
    exact h ⟨hi,e,he,k,hk⟩
  · rintro ⟨_,h⟩ ⟨_,e,he,k,hk⟩
    exact h ⟨e,he,(own_mem C e i (a i)).mpr ⟨k,hk⟩⟩

/-- A finite union bound for occurrence sets. It is useful
both for missing-own-cover losses and for sums over combination keys. -/
theorem global_occurrences_cover_card {A I : Type*} (S : Finset A) (Iset : Finset I)
    (pieces : I → Finset A) (h : ∀ x ∈ S, ∃ i ∈ Iset, x ∈ pieces i) :
    S.card ≤ ∑ i ∈ Iset, (pieces i).card := by
  classical
  calc
    S.card ≤ (Iset.biUnion pieces).card := Finset.card_le_card (by
      intro x hx
      exact Finset.mem_biUnion.mpr (h x hx))
    _ ≤ _ := Finset.card_biUnion_le

open Classical in
/-- The pair family is indexed by the six ordered-increasing pairs. -/
theorem block_classification_count {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (E : Finset ProgressionTuple) :
    E.card ≤
      (∑ ij ∈ ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)),
        (E.filter (fun a => ¬ globalOccurrencesFuture D C b a ij.1 ∧ ¬ globalOccurrencesFuture D C b a ij.2)).card) +
      ∑ key : GlobalOccurrencesKey J K, (E.filter (fun a => globalOccurrencesFits D C b a key)).card := by
  classical
  let P := ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2))
  let A := fun ij : Fin 4 × Fin 4 => E.filter (fun a => ¬ globalOccurrencesFuture D C b a ij.1 ∧ ¬ globalOccurrencesFuture D C b a ij.2)
  let B := fun key : GlobalOccurrencesKey J K => E.filter (fun a => globalOccurrencesFits D C b a key)
  have h : E ⊆ P.biUnion A ∪ (Finset.univ : Finset (GlobalOccurrencesKey J K)).biUnion B := by
    intro a ha
    rcases global_occurrences_classify D C b a with ⟨i,j,hij,hi,hj⟩ | ⟨key,hkey⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
        ⟨(i,j),by simp [P,hij],Finset.mem_filter.mpr ⟨ha,hi,hj⟩⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨key,Finset.mem_univ _,Finset.mem_filter.mpr ⟨ha,hkey⟩⟩))
  calc
    E.card ≤ (P.biUnion A ∪ (Finset.univ : Finset (GlobalOccurrencesKey J K)).biUnion B).card := Finset.card_le_card h
    _ ≤ (P.biUnion A).card + ((Finset.univ : Finset (GlobalOccurrencesKey J K)).biUnion B).card := Finset.card_union_le _ _
    _ ≤ _ := add_le_add Finset.card_biUnion_le Finset.card_biUnion_le

theorem uncovered_count {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (E : Finset ProgressionTuple) :
    (E.filter (fun a => ∃ i ∈ D.core, a i ∉ globalOccurrencesOwn C b i)).card ≤
      ∑ i ∈ D.core, (E.filter (fun a => a i ∉ globalOccurrencesOwn C b i)).card := by
  classical
  apply global_occurrences_cover_card _ D.core (fun i => E.filter (fun a => a i ∉ globalOccurrencesOwn C b i))
  intro a ha
  obtain ⟨he,i,hi,hn⟩ := Finset.mem_filter.mp ha
  exact ⟨i,hi,Finset.mem_filter.mpr ⟨he,hn⟩⟩

/-- One missing-role charge is bounded by the corresponding residual
label set when the own cover and residual exhaust all ambient labels. -/
theorem missing_residual {d J K : ℕ} (D : ProgressionFamily d) (Cres gap : ℝ)
    (H : SparseHypotheses D Cres gap) (C : Fin J → Fin 4 → Fin K → Finset ℝ)
    (b : Fin J) (i : Fin 4) (hi : i ∈ D.core) (R : Finset ℝ) (s : ℤ) (hs : s ∈ D.scales)
    (hc : ∀ a ∈ D.labels i, a ∈ R ∨ a ∈ globalOccurrencesOwn C b i) :
    ((D.tuples s).filter (fun a => a i ∉ globalOccurrencesOwn C b i)).card ≤
      ((residualDataRestrict D (fun _ a => a i ∈ R)).count s) := by
  classical
  apply Finset.card_le_card
  intro a ha
  obtain ⟨he,hn⟩ := Finset.mem_filter.mp ha
  have hl := (H.tuple_labels s hs a he).1 i hi
  exact (restrict_mem D _ s a).mpr ⟨he,(hc _ hl).resolve_right hn⟩

/-- Global uncovered-mass budget on the scale occurrences. Each (block,core role) is charged once; overlaps only
help. -/
theorem global_uncovered {d J K : ℕ} (D : ProgressionFamily d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (κ : ℝ)
    (hκ : 0 ≤ κ) (hrole : ∀ b, ∀ i ∈ D.core,
      (∑ s ∈ S b, (((D.tuples s).filter (fun a => a i ∉ globalOccurrencesOwn C b i)).card:ℝ)) ≤ κ*D.M^2) :
    (∑ b : Fin J, ∑ s ∈ S b, (((D.tuples s).filter (fun a => ∃ i ∈ D.core,
      a i ∉ globalOccurrencesOwn C b i)).card:ℝ)) ≤ 4*(J:ℝ)*κ*D.M^2 := by
  classical
  have hcardN : D.core.card ≤ 4 := by simpa using Finset.card_le_univ D.core
  have hcard : (D.core.card:ℝ) ≤ 4 := by exact_mod_cast hcardN
  calc
    _ ≤ ∑ b : Fin J, ∑ s ∈ S b, ∑ i ∈ D.core,
        (((D.tuples s).filter (fun a => a i ∉ globalOccurrencesOwn C b i)).card:ℝ) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro s _
      exact_mod_cast (uncovered_count D C b (D.tuples s))
    _ = ∑ b : Fin J, ∑ i ∈ D.core, ∑ s ∈ S b,
        (((D.tuples s).filter (fun a => a i ∉ globalOccurrencesOwn C b i)).card:ℝ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ ≤ ∑ b : Fin J, ∑ i ∈ D.core, κ*D.M^2 := by
      apply Finset.sum_le_sum
      intro b _
      exact Finset.sum_le_sum (hrole b)
    _ = (J:ℝ)*(D.core.card:ℝ)*(κ*D.M^2) := by simp [mul_assoc]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hcard (show 0 ≤ (J:ℝ) by positivity)
      have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hκ (sq_nonneg D.M))
      nlinarith only [h']

end TrilinearHilbert
