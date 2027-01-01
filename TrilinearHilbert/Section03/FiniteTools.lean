/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import Mathlib

/-!
# Finite combinatorics and linear algebra for Section 3

## Contents

1. Lemma 3.4: finite row error after coefficient stopping
2. Lemma 3.4: removing the assumed finite Cauchy--Schwarz premise
3. Lemma 3.3: square variation of a single nested projection family
4. Lemma 3.3: adaptive-row Bessel assembly and a finite level bound
5. Lemma 9.1: the exact common-neighbor / second-moment step
6. Independent finite prefix combinatorics (preparation for Lemma 3.3)
7. Constructive binary-prefix decomposition (Lemma 3.3)
8. Lemma 3.3: each dyadic block length occurs at most once
9. bounded aligned block indices for binary prefixes
10. Operator-valued dyadic prefixes without commutativity
11. unconditional grouping of a dyadic prefix by common widths
12. Lemma 9.1: exact four-step walk counting and an energy lower bound
13. Arbitrarily many simultaneous stopping families
14. §3.2: elementary private-coordinate algebra
15. Lemma 3.2: pointwise private-coordinate Gram lower estimate
16. Lemma 3.2: two-sided quantitative finite private-column bounds
17. §2: scalar absorption and telescoping reductions
18. Lemma 3.4: exact finite path-label energy budget
-/

/-!
# Lemma 3.4: finite row error after coefficient stopping

On pp. 12--13, coefficient errors from moving from a cell to its
last anchor are controlled by (i) small squared coefficient energy,
(ii) Cauchy--Schwarz per row, (iii) Bessel bounds per label, and
(iv) the path-label squared-energy budget.

Here we formalize the exact **double-sum argument** after the standard
finite Cauchy--Schwarz and Bessel premises have been made explicit. It is valid for arbitrarily many rows and
labels and retains a sharp
`τ²` coefficient (no factor involving the number of labels).

## Main declarations

* Results: `compression_coefficient_error_budget`.
-/

namespace TrilinearHilbert

/-- An abstract real row model for the coefficient-error summation. The hypotheses are finite Cauchy--Schwarz in
each row and Bessel on
each fixed label. The conclusion has no row/label cardinality loss. -/
theorem compression_coefficient_error_budget
    {Row Label : Type*} [Fintype Row] [Fintype Label]
    (err signal : Row → Label → ℝ) (energy : Label → ℝ) (τ : ℝ)
    (hsmall : ∀ r : Row,
      (∑ v : Label, (err r v) ^ 2) ≤ τ ^ 2)
    (hcs : ∀ r : Row,
      (∑ v : Label, err r v * signal r v) ^ 2 ≤
      (∑ v : Label, (err r v) ^ 2) *
      (∑ v : Label, (signal r v) ^ 2))
    (hbessel : ∀ v : Label,
      (∑ r : Row, (signal r v) ^ 2) ≤ energy v) :
    (∑ r : Row, (∑ v : Label, err r v * signal r v) ^ 2) ≤
      τ ^ 2 * (∑ v : Label, energy v) := by
  classical
  have ht : 0 ≤ τ ^ 2 := sq_nonneg τ
  calc
    (∑ r : Row, (∑ v : Label, err r v * signal r v) ^ 2) ≤
        ∑ r : Row, τ ^ 2 * (∑ v : Label, (signal r v) ^ 2) := by
          apply Finset.sum_le_sum
          intro r _
          have hn : 0 ≤ ∑ v : Label, (signal r v) ^ 2 :=
            Finset.sum_nonneg (fun v _ => sq_nonneg (signal r v))
          exact (hcs r).trans
            (mul_le_mul_of_nonneg_right (hsmall r) hn)
    _ = τ ^ 2 * (∑ r : Row, ∑ v : Label, (signal r v) ^ 2) := by
          rw [Finset.mul_sum]
    _ = τ ^ 2 * (∑ v : Label, ∑ r : Row, (signal r v) ^ 2) := by
          rw [Finset.sum_comm]
    _ ≤ τ ^ 2 * (∑ v : Label, energy v) := by
          apply mul_le_mul_of_nonneg_left _ ht
          apply Finset.sum_le_sum
          intro v _
          exact hbessel v

end TrilinearHilbert

/-!
# Lemma 3.4: removing the assumed finite Cauchy--Schwarz premise

Its conclusion has no factor involving the number of rows
or labels.

## Main declarations

* Results: `finite_row_cauchy_schwarz`, `compression_row_error_from_bessel`.
-/

namespace TrilinearHilbert

private theorem finite_pair_sum_product
    {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    (∑ i : ι, f i) * (∑ j : ι, g j) =
      ∑ i : ι, ∑ j : ι, f i * g j := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- A finite real Cauchy--Schwarz inequality with an explicit elementary
proof. No Hilbert-space inequality is assumed. -/
theorem finite_row_cauchy_schwarz {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) :
    (∑ i : ι, a i * b i) ^ 2 ≤
      (∑ i : ι, (a i) ^ 2) * (∑ i : ι, (b i) ^ 2) := by
  classical
  have hpoint (i j : ι) :
      2 * (a i * b i) * (a j * b j) ≤
        (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 := by
    nlinarith [sq_nonneg (a i * b j - a j * b i)]
  have hsum :
      (∑ i : ι, ∑ j : ι, 2 * (a i * b i) * (a j * b j)) ≤
        (∑ i : ι, ∑ j : ι,
          ((a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact hpoint i j
  have hleft :
      (∑ i : ι, ∑ j : ι, 2 * (a i * b i) * (a j * b j)) =
        2 * (∑ i : ι, a i * b i) ^ 2 := by
    calc
      (∑ i : ι, ∑ j : ι, 2 * (a i * b i) * (a j * b j)) =
          2 * (∑ i : ι, ∑ j : ι, (a i * b i) * (a j * b j)) := by
            simp only [Finset.mul_sum, mul_assoc]
      _ = 2 * ((∑ i : ι, a i * b i) * (∑ j : ι, a j * b j)) := by
            rw [finite_pair_sum_product]
      _ = _ := by ring
  have hswap :
      (∑ i : ι, ∑ j : ι, (a j) ^ 2 * (b i) ^ 2) =
        (∑ i : ι, ∑ j : ι, (a i) ^ 2 * (b j) ^ 2) := by
    rw [Finset.sum_comm]
  have hright :
      (∑ i : ι, ∑ j : ι,
        ((a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2)) =
          2 * ((∑ i : ι, (a i) ^ 2) * (∑ i : ι, (b i) ^ 2)) := by
    calc
      (∑ i : ι, ∑ j : ι,
        ((a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2)) =
          (∑ i : ι, ∑ j : ι, (a i) ^ 2 * (b j) ^ 2) +
          (∑ i : ι, ∑ j : ι, (a j) ^ 2 * (b i) ^ 2) := by
            simp only [Finset.sum_add_distrib]
      _ = 2 * ((∑ i : ι, (a i) ^ 2) * (∑ i : ι, (b i) ^ 2)) := by
            rw [hswap]
            simp only [← finite_pair_sum_product]
            ring
  rw [hleft, hright] at hsum
  nlinarith

/-- The finite coefficient-error/Bessel estimate without taking
Cauchy--Schwarz as an external hypothesis. -/
theorem compression_row_error_from_bessel
    {Row Label : Type*} [Fintype Row] [Fintype Label]
    (err signal : Row → Label → ℝ) (energy : Label → ℝ) (τ : ℝ)
    (hsmall : ∀ r : Row,
      (∑ v : Label, (err r v) ^ 2) ≤ τ ^ 2)
    (hbessel : ∀ v : Label,
      (∑ r : Row, (signal r v) ^ 2) ≤ energy v) :
    (∑ r : Row, (∑ v : Label, err r v * signal r v) ^ 2) ≤
      τ ^ 2 * (∑ v : Label, energy v) := by
  classical
  apply compression_coefficient_error_budget err signal energy τ hsmall
  · intro r
    exact finite_row_cauchy_schwarz (err r) (signal r)
  · exact hbessel

end TrilinearHilbert

/-!
# Lemma 3.3: square variation of a single nested projection family

This is the **general finite-dimensional real Hilbert-space m = 1 case**
of the second conclusion of Lemma 3.3. Its constant is 1
for every number of depth generations.

## Main declarations

* Definitions: `finiteRealPair`.
* Results: `nested_projection_pair_identity`, `nested_projection_single_energy`, `nested_projection_increment_identity`, `nested_projection_square_variation_exact`, `nested_projection_square_variation_bound`.
-/

namespace TrilinearHilbert

def finiteRealPair {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

private theorem finiteRealPair_comm {n : ℕ} (u v : Fin n → ℝ) :
    finiteRealPair u v = finiteRealPair v u := by
  unfold finiteRealPair
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem finiteRealPair_self_nonneg {n : ℕ} (u : Fin n → ℝ) :
    0 ≤ finiteRealPair u u := by
  unfold finiteRealPair
  apply Finset.sum_nonneg
  intro i _
  nlinarith [sq_nonneg (u i)]

private theorem finiteRealPair_sub_self {n : ℕ} (u v : Fin n → ℝ) :
    finiteRealPair (u - v) (u - v) =
      finiteRealPair u u + finiteRealPair v v - 2 * finiteRealPair u v := by
  unfold finiteRealPair
  change (∑ i : Fin n, (u i - v i) * (u i - v i)) =
    (∑ i : Fin n, u i * u i) + (∑ i : Fin n, v i * v i) -
      2 * (∑ i : Fin n, u i * v i)
  calc
    (∑ i : Fin n, (u i - v i) * (u i - v i)) =
        ∑ i : Fin n, (u i * u i + v i * v i - 2 * (u i * v i)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum]

/-- Self-adjoint, idempotent maps retain exactly their own squared norm
when paired against the original input. -/
theorem nested_projection_pair_identity {n : ℕ}
    (P : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hsym : ∀ k u v, finiteRealPair (P k u) v = finiteRealPair u (P k v))
    (hidemp : ∀ k u, P k (P k u) = P k u)
    (k : ℕ) (x : Fin n → ℝ) :
    finiteRealPair (P k x) (P k x) = finiteRealPair x (P k x) := by
  calc
    finiteRealPair (P k x) (P k x) =
        finiteRealPair x (P k (P k x)) := hsym k x (P k x)
    _ = finiteRealPair x (P k x) := by rw [hidemp k x]

/-- One projection cannot increase the squared Euclidean norm. -/
theorem nested_projection_single_energy {n : ℕ}
    (P : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hsym : ∀ k u v, finiteRealPair (P k u) v = finiteRealPair u (P k v))
    (hidemp : ∀ k u, P k (P k u) = P k u)
    (k : ℕ) (x : Fin n → ℝ) :
    finiteRealPair (P k x) (P k x) ≤ finiteRealPair x x := by
  have hnonneg := finiteRealPair_self_nonneg (x - P k x)
  rw [finiteRealPair_sub_self] at hnonneg
  rw [← nested_projection_pair_identity P hsym hidemp k x] at hnonneg
  linarith

/-- Orthogonality of an increment to the preceding projection, expressed
as a Pythagorean identity. Only **within-family** nesting is required. -/
theorem nested_projection_increment_identity {n : ℕ}
    (P : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hsym : ∀ k u v, finiteRealPair (P k u) v = finiteRealPair u (P k v))
    (hidemp : ∀ k u, P k (P k u) = P k u)
    (hnested : ∀ k u, P k (P (k + 1) u) = P k u)
    (k : ℕ) (x : Fin n → ℝ) :
    finiteRealPair (P (k + 1) x - P k x)
        (P (k + 1) x - P k x) =
      finiteRealPair (P (k + 1) x) (P (k + 1) x) -
        finiteRealPair (P k x) (P k x) := by
  have hcross :
      finiteRealPair (P (k + 1) x) (P k x) =
        finiteRealPair (P k x) (P k x) := by
    calc
      finiteRealPair (P (k + 1) x) (P k x) =
          finiteRealPair (P k x) (P (k + 1) x) := finiteRealPair_comm _ _
      _ = finiteRealPair x (P k (P (k + 1) x)) := hsym k x (P (k + 1) x)
      _ = finiteRealPair x (P k x) := by rw [hnested k x]
      _ = finiteRealPair (P k x) (P k x) :=
          (nested_projection_pair_identity P hsym hidemp k x).symm
  rw [finiteRealPair_sub_self, hcross]
  ring

/-- Exact telescoping squared-energy identity for nested projections. This is the quantitative m=1 step for
arbitrary real orthogonal projections. -/
theorem nested_projection_square_variation_exact {n : ℕ}
    (P : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hsym : ∀ k u v, finiteRealPair (P k u) v = finiteRealPair u (P k v))
    (hidemp : ∀ k u, P k (P k u) = P k u)
    (hnested : ∀ k u, P k (P (k + 1) u) = P k u)
    (x : Fin n → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N,
        finiteRealPair (P (k + 1) x - P k x)
          (P (k + 1) x - P k x)) =
      finiteRealPair (P N x) (P N x) - finiteRealPair (P 0 x) (P 0 x) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      rw [nested_projection_increment_identity P hsym hidemp hnested N x]
      ring

/-- Uniform depth-free Bessel bound, with the sharp constant one. This proves the second estimate of the paper's
Lemma 3.3 for m=1
in a finite real Hilbert-space model. -/
theorem nested_projection_square_variation_bound {n : ℕ}
    (P : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hsym : ∀ k u v, finiteRealPair (P k u) v = finiteRealPair u (P k v))
    (hidemp : ∀ k u, P k (P k u) = P k u)
    (hnested : ∀ k u, P k (P (k + 1) u) = P k u)
    (x : Fin n → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N,
      finiteRealPair (P (k + 1) x - P k x)
        (P (k + 1) x - P k x)) ≤ finiteRealPair x x := by
  rw [nested_projection_square_variation_exact P hsym hidemp hnested x N]
  have htop := nested_projection_single_energy P hsym hidemp N x
  have hbase := finiteRealPair_self_nonneg (P 0 x)
  linarith

end TrilinearHilbert

/-!
# Lemma 3.3: adaptive-row Bessel assembly and a finite level bound

The paper's first logarithmic estimate uses dyadic blocks and a row
contraction.

No extra factors depending on the number of rows or blocks occur. To obtain Lemma 3.3 it remains to construct
orthogonal dyadic blocks
from nested projections, verify Bessel on those blocks, and identify
their prefix decomposition with the products (also for m>1).

## Main declarations

* Results: `finite_adaptive_row_bessel`, `finite_level_row_square_bound`, `finite_multilevel_adaptive_row_bessel`, `finite_prefix_row_bound_from_block_decomposition`.
-/

namespace TrilinearHilbert

/-- A row operator may choose a different block for every row. If the
rows form a Bessel family and the block inputs have a Bessel energy
budget, the adaptive row sum satisfies the same bound. Neither the
rows nor the choice function need be fixed across blocks. -/
theorem finite_adaptive_row_bessel
    {n : ℕ} {Row Block : Type*}
    [Fintype Row] [Fintype Block]
    (B : Row → (Fin n → ℝ) → ℝ)
    (signal : Block → Fin n → ℝ)
    (choice : Row → Block)
    (E : ℝ)
    (hrow : ∀ y : Fin n → ℝ,
      (∑ r : Row, (B r y) ^ 2) ≤ finiteRealPair y y)
    (hblock : (∑ b : Block, finiteRealPair (signal b) (signal b)) ≤ E) :
    (∑ r : Row, (B r (signal (choice r))) ^ 2) ≤ E := by
  classical
  have hone (r : Row) :
      (∑ b : Block,
        if b = choice r then (B r (signal b)) ^ 2 else 0) =
        (B r (signal (choice r))) ^ 2 := by simp
  calc
    (∑ r : Row, (B r (signal (choice r))) ^ 2) =
        ∑ r : Row, ∑ b : Block,
          if b = choice r then (B r (signal b)) ^ 2 else 0 := by
            apply Finset.sum_congr rfl
            intro r _
            exact (hone r).symm
    _ = ∑ b : Block, ∑ r : Row,
          if b = choice r then (B r (signal b)) ^ 2 else 0 := by
            rw [Finset.sum_comm]
    _ ≤ ∑ b : Block, ∑ r : Row, (B r (signal b)) ^ 2 := by
          apply Finset.sum_le_sum
          intro b _
          apply Finset.sum_le_sum
          intro r _
          by_cases h : b = choice r
          · simp [h]
          · simp [h, sq_nonneg]
    _ ≤ ∑ b : Block, finiteRealPair (signal b) (signal b) := by
          apply Finset.sum_le_sum
          intro b _
          exact hrow (signal b)
    _ ≤ E := hblock

/-- Adding `K` independent Bessel-controlled levels costs at most `K²`
in squared energy (equivalently, `K` in the ℓ² norm). This is the numerical part of the Rademacher--Menshov
log argument. -/
theorem finite_level_row_square_bound
    {Row Level : Type*} [Fintype Row] [Fintype Level]
    (a : Level → Row → ℝ) (E : ℝ)
    (hlevel : ∀ k : Level, (∑ r : Row, (a k r) ^ 2) ≤ E) :
    (∑ r : Row, (∑ k : Level, a k r) ^ 2) ≤
      (Fintype.card Level : ℝ) ^ 2 * E := by
  classical
  have hrow (r : Row) :
      (∑ k : Level, a k r) ^ 2 ≤
        (Fintype.card Level : ℝ) * (∑ k : Level, (a k r) ^ 2) := by
    have hcs := finite_row_cauchy_schwarz
      (fun k : Level => a k r) (fun _k : Level => (1 : ℝ))
    simpa [mul_comm] using hcs
  have hcard : 0 ≤ (Fintype.card Level : ℝ) := by positivity
  calc
    (∑ r : Row, (∑ k : Level, a k r) ^ 2) ≤
        ∑ r : Row, (Fintype.card Level : ℝ) *
          (∑ k : Level, (a k r) ^ 2) := by
            apply Finset.sum_le_sum
            intro r _
            exact hrow r
    _ = (Fintype.card Level : ℝ) *
        (∑ k : Level, ∑ r : Row, (a k r) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card Level : ℝ) * (∑ _k : Level, E) := by
          apply mul_le_mul_of_nonneg_left _ hcard
          apply Finset.sum_le_sum
          intro k _
          exact hlevel k
    _ = (Fintype.card Level : ℝ) ^ 2 * E := by
          simp
          ring

/-- The adaptive row inequality over `K` families of orthogonal blocks. -/
theorem finite_multilevel_adaptive_row_bessel
    {n : ℕ} {Row Block Level : Type*}
    [Fintype Row] [Fintype Block] [Fintype Level]
    (B : Row → (Fin n → ℝ) → ℝ)
    (signal : Level → Block → Fin n → ℝ)
    (choice : Level → Row → Block) (E : ℝ)
    (hrow : ∀ y : Fin n → ℝ,
      (∑ r : Row, (B r y) ^ 2) ≤ finiteRealPair y y)
    (hblock : ∀ k : Level,
      (∑ b : Block, finiteRealPair (signal k b) (signal k b)) ≤ E) :
    (∑ r : Row,
        (∑ k : Level, B r (signal k (choice k r))) ^ 2) ≤
      (Fintype.card Level : ℝ) ^ 2 * E := by
  apply finite_level_row_square_bound
    (fun k r => B r (signal k (choice k r))) E
  intro k
  exact finite_adaptive_row_bessel B (signal k) (choice k) E hrow (hblock k)

/-- Conditional form for the *row outputs*: it is enough to
represent each output as the sum of its chosen block contributions. -/
theorem finite_prefix_row_bound_from_block_decomposition
    {n : ℕ} {Row Block Level : Type*}
    [Fintype Row] [Fintype Block] [Fintype Level]
    (B : Row → (Fin n → ℝ) → ℝ)
    (signal : Level → Block → Fin n → ℝ)
    (choice : Level → Row → Block)
    (output : Row → ℝ) (E : ℝ)
    (hrow : ∀ y : Fin n → ℝ,
      (∑ r : Row, (B r y) ^ 2) ≤ finiteRealPair y y)
    (hblock : ∀ k : Level,
      (∑ b : Block, finiteRealPair (signal k b) (signal k b)) ≤ E)
    (hdecomp : ∀ r : Row,
      output r = ∑ k : Level, B r (signal k (choice k r))) :
    (∑ r : Row, (output r) ^ 2) ≤
      (Fintype.card Level : ℝ) ^ 2 * E := by
  calc
    (∑ r : Row, (output r) ^ 2) =
        ∑ r : Row,
          (∑ k : Level, B r (signal k (choice k r))) ^ 2 := by
            apply Finset.sum_congr rfl
            intro r _
            rw [hdecomp r]
    _ ≤ (Fintype.card Level : ℝ) ^ 2 * E :=
          finite_multilevel_adaptive_row_bessel B signal choice E hrow hblock

end TrilinearHilbert

/-!
# Lemma 9.1: the exact common-neighbor / second-moment step

For a finite bipartite graph with real edge weights `a(u,v)`, the
sum of codegrees over ordered left-vertex pairs equals the second
moment of right-vertex degrees. Cauchy--Schwarz gives the quantitative
lower bound after multiplying by the size of the right part.

For 0/1 weights this counts ordered two-edge paths, with repeated
endpoints allowed.

## Main declarations

* Results: `finite_common_neighbor_identity`, `finite_common_neighbor_second_moment`.
-/

namespace TrilinearHilbert

/-- Double counting ordered two-edge paths by their central vertex. -/
theorem finite_common_neighbor_identity
    {U V : Type*} [Fintype U] [Fintype V]
    (a : U → V → ℝ) :
    (∑ u : U, ∑ w : U, ∑ v : V, a u v * a w v) =
      ∑ v : V, (∑ u : U, a u v) ^ 2 := by
  classical
  have hcenter (v : V) :
      (∑ u : U, ∑ w : U, a u v * a w v) =
        (∑ u : U, a u v) ^ 2 := by
    calc
      (∑ u : U, ∑ w : U, a u v * a w v) =
          ∑ u : U, a u v * (∑ w : U, a w v) := by
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.mul_sum]
      _ = (∑ u : U, a u v) * (∑ w : U, a w v) := by
            rw [Finset.sum_mul]
      _ = (∑ u : U, a u v) ^ 2 := by ring
  calc
    (∑ u : U, ∑ w : U, ∑ v : V, a u v * a w v) =
        ∑ u : U, ∑ v : V, ∑ w : U, a u v * a w v := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_comm]
    _ = ∑ v : V, ∑ u : U, ∑ w : U, a u v * a w v := by
          rw [Finset.sum_comm]
    _ = ∑ v : V, (∑ u : U, a u v) ^ 2 := by
          apply Finset.sum_congr rfl
          intro v _
          exact hcenter v

/-- Quantitative second-moment inequality: the total edge weight
squared is at most the number of right vertices times the total
ordered common-neighbor mass. No graph regularity is assumed. -/
theorem finite_common_neighbor_second_moment
    {U V : Type*} [Fintype U] [Fintype V]
    (a : U → V → ℝ) :
    (∑ v : V, ∑ u : U, a u v) ^ 2 ≤
      (Fintype.card V : ℝ) *
        (∑ u : U, ∑ w : U, ∑ v : V, a u v * a w v) := by
  have hcs := finite_row_cauchy_schwarz
    (fun v : V => ∑ u : U, a u v) (fun _v : V => (1 : ℝ))
  rw [finite_common_neighbor_identity a]
  simpa [mul_comm] using hcs

end TrilinearHilbert

/-!
# Independent finite prefix combinatorics (preparation for Lemma 3.3)

An exact split of a prefix into consecutive pieces.

## Main declarations

* Results: `finite_prefix_concat`, `finite_prefix_dyadic_halves`.
-/

namespace TrilinearHilbert

/-- Prefix sums split at any interior point, preserving order. -/
theorem finite_prefix_concat (u : ℕ → ℝ) (a b : ℕ) :
    (∑ k ∈ Finset.range (a + b), u k) =
      (∑ k ∈ Finset.range a, u k) +
      (∑ k ∈ Finset.range b, u (a + k)) := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- A two-half dyadic split, at a fixed finite scale. -/
theorem finite_prefix_dyadic_halves (u : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n), u k) =
      (∑ k ∈ Finset.range n, u k) +
      (∑ k ∈ Finset.range n, u (n + k)) := by
  simpa [two_mul] using finite_prefix_concat u n n

end TrilinearHilbert

/-!
# Constructive binary-prefix decomposition (Lemma 3.3)

Every prefix of a range of length `2^k` is represented here by a list
of pairwise consecutive blocks. We prove that summing any scalar sequence over the
returned blocks gives exactly the original prefix sum.

The next
integration step is to turn every returned block into an aligned
projection increment at the appropriate length and match the paper's
index convention (including its initial `P₀` term).

## Main declarations

* Definitions: `finiteDyadicPrefixBlocks`, `finiteDyadicBlockSum`.
* Results: `finite_dyadic_prefix_sum_exact`, `finite_dyadic_prefix_length_le`.
-/

namespace TrilinearHilbert

/-- Blocks are encoded by `(start, length)`; the last endpoint is
`start + length`. The algorithm makes at most one recursive call
at each depth and needs no search or backtracking. -/
def finiteDyadicPrefixBlocks : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, start, length =>
      if length = 0 then [] else [(start, 1)]
  | k + 1, start, length =>
      if length = 2 ^ (k + 1) then
        [(start, 2 ^ (k + 1))]
      else if length ≤ 2 ^ k then
        finiteDyadicPrefixBlocks k start length
      else
        (start, 2 ^ k) ::
          finiteDyadicPrefixBlocks k (start + 2 ^ k) (length - 2 ^ k)

/-- Finite sum along the returned ordered intervals. -/
def finiteDyadicBlockSum (f : ℕ → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (start, width) :: rest =>
      (∑ j ∈ Finset.range width, f (start + j)) +
        finiteDyadicBlockSum f rest

/-- Exactly reproduces the original prefix, without periodicity,
orthogonality or any assumptions on the scalar sequence. -/
theorem finite_dyadic_prefix_sum_exact
    (f : ℕ → ℝ) (k : ℕ) :
    ∀ (start length : ℕ), length ≤ 2 ^ k →
      finiteDyadicBlockSum f (finiteDyadicPrefixBlocks k start length) =
        ∑ j ∈ Finset.range length, f (start + j) := by
  induction k with
  | zero =>
      intro start length hlength
      have hbound : length ≤ 1 := by simpa using hlength
      have hsmall : length = 0 ∨ length = 1 := by omega
      rcases hsmall with hzero | hone
      · subst length
        simp [finiteDyadicPrefixBlocks, finiteDyadicBlockSum]
      · subst length
        simp [finiteDyadicPrefixBlocks, finiteDyadicBlockSum]
  | succ k ih =>
      intro start length hlength
      by_cases hfull : length = 2 ^ (k + 1)
      · simp [finiteDyadicPrefixBlocks, hfull, finiteDyadicBlockSum]
      · by_cases hleft : length ≤ 2 ^ k
        · simpa [finiteDyadicPrefixBlocks, hfull, hleft] using
            ih start length hleft
        · have hright : length - 2 ^ k ≤ 2 ^ k := by
            have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
              simp [pow_succ, mul_two]
            omega
          have hsum : 2 ^ k + (length - 2 ^ k) = length := by
            omega
          have htail := ih (start + 2 ^ k) (length - 2 ^ k) hright
          have hsplit := finite_prefix_concat
            (fun j : ℕ => f (start + j)) (2 ^ k) (length - 2 ^ k)
          rw [hsum] at hsplit
          simp only [finiteDyadicPrefixBlocks, if_neg hfull,
            if_neg hleft, finiteDyadicBlockSum]
          rw [htail]
          rw [hsplit]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          simp only [Nat.add_assoc]

/-- Constructive logarithmic block-count bound. Under the input
`length ≤ 2^k` there are at most `k+1` output blocks. -/
theorem finite_dyadic_prefix_length_le
    (k : ℕ) : ∀ (start length : ℕ), length ≤ 2 ^ k →
      (finiteDyadicPrefixBlocks k start length).length ≤ k + 1 := by
  induction k with
  | zero =>
      intro start length _
      simp only [finiteDyadicPrefixBlocks]
      split_ifs <;> simp
  | succ k ih =>
      intro start length hlength
      by_cases hfull : length = 2 ^ (k + 1)
      · simp [finiteDyadicPrefixBlocks, hfull]
      · by_cases hleft : length ≤ 2 ^ k
        · have h := ih start length hleft
          simp only [finiteDyadicPrefixBlocks, if_neg hfull, if_pos hleft]
          omega
        · have hright : length - 2 ^ k ≤ 2 ^ k := by
            have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
              simp [pow_succ, mul_two]
            omega
          have h := ih (start + 2 ^ k) (length - 2 ^ k) hright
          simp only [finiteDyadicPrefixBlocks, if_neg hfull,
            if_neg hleft, List.length_cons]
          omega

end TrilinearHilbert

/-!
# Lemma 3.3: each dyadic block length occurs at most once

This part
proves it from the recursion, without any analytic assumptions.

## Main declarations

* Results: `finite_dyadic_width_le_length`, `finite_dyadic_width_is_power_two`, `finite_dyadic_prefix_widths_nodup`, `finite_dyadic_prefix_block_aligned`, `aligned_equal_width_intervals_separated`.
-/

namespace TrilinearHilbert

/-- Every block output by the dyadic constructor is no longer than the
prefix being decomposed, including the recursive tail of a split. -/
theorem finite_dyadic_width_le_length (k : ℕ) :
    ∀ start length : ℕ, length ≤ 2 ^ k →
      ∀ b : ℕ × ℕ, b ∈ finiteDyadicPrefixBlocks k start length →
        b.2 ≤ length := by
  induction k with
  | zero =>
      intro start length hlength b hb
      have hbound : length ≤ 1 := by simpa using hlength
      by_cases hz : length = 0
      · subst length
        simp [finiteDyadicPrefixBlocks] at hb
      · have h1 : length = 1 := by omega
        subst length
        simp [finiteDyadicPrefixBlocks] at hb
        rcases hb with rfl
        norm_num
  | succ k ih =>
      intro start length hlength b hb
      by_cases hf : length = 2 ^ (k + 1)
      · subst length
        simp [finiteDyadicPrefixBlocks] at hb
        rcases hb with rfl
        exact le_rfl
      · by_cases hl : length ≤ 2 ^ k
        · have hb' : b ∈ finiteDyadicPrefixBlocks k start length := by
            simpa [finiteDyadicPrefixBlocks, hf, hl] using hb
          exact ih start length hl b hb'
        · have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
            simp [pow_succ, mul_two]
          have hr : length - 2 ^ k ≤ 2 ^ k := by omega
          have hb' : b = (start, 2 ^ k) ∨
              b ∈ finiteDyadicPrefixBlocks k
                (start + 2 ^ k) (length - 2 ^ k) := by
            simpa [finiteDyadicPrefixBlocks, hf, hl] using hb
          rcases hb' with hhead | htail
          · subst b
            dsimp
            omega
          · have hs := ih (start + 2 ^ k) (length - 2 ^ k) hr b htail
            omega

/-- This is independent of which prefix is chosen. -/
theorem finite_dyadic_width_is_power_two (k : ℕ) :
    ∀ start length : ℕ, length ≤ 2 ^ k →
      ∀ b : ℕ × ℕ, b ∈ finiteDyadicPrefixBlocks k start length →
        ∃ j : ℕ, j ≤ k ∧ b.2 = 2 ^ j := by
  induction k with
  | zero =>
      intro start length hlength b hb
      have hbound : length ≤ 1 := by simpa using hlength
      by_cases hz : length = 0
      · subst length
        simp [finiteDyadicPrefixBlocks] at hb
      · have h1 : length = 1 := by omega
        subst length
        simp [finiteDyadicPrefixBlocks] at hb
        rcases hb with rfl
        exact ⟨0, le_rfl, by norm_num⟩
  | succ k ih =>
      intro start length hlength b hb
      by_cases hf : length = 2 ^ (k + 1)
      · subst length
        simp [finiteDyadicPrefixBlocks] at hb
        rcases hb with rfl
        exact ⟨k + 1, le_rfl, rfl⟩
      · by_cases hl : length ≤ 2 ^ k
        · have hb' : b ∈ finiteDyadicPrefixBlocks k start length := by
            simpa [finiteDyadicPrefixBlocks, hf, hl] using hb
          obtain ⟨j, hj, hpow⟩ := ih start length hl b hb'
          exact ⟨j, by omega, hpow⟩
        · have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
            simp [pow_succ, mul_two]
          have hr : length - 2 ^ k ≤ 2 ^ k := by omega
          have hb' : b = (start, 2 ^ k) ∨
              b ∈ finiteDyadicPrefixBlocks k
                (start + 2 ^ k) (length - 2 ^ k) := by
            simpa [finiteDyadicPrefixBlocks, hf, hl] using hb
          rcases hb' with hhead | htail
          · subst b
            exact ⟨k, by omega, rfl⟩
          · obtain ⟨j, hj, hpow⟩ :=
              ih (start + 2 ^ k) (length - 2 ^ k) hr b htail
            exact ⟨j, by omega, hpow⟩

/-- Exactly the combinatorial invariant used in the binary-prefix
proof of Lemma 3.3: no two selected blocks have the same width. -/
theorem finite_dyadic_prefix_widths_nodup (k : ℕ) :
    ∀ start length : ℕ, length ≤ 2 ^ k →
      ((finiteDyadicPrefixBlocks k start length).map Prod.snd).Nodup := by
  induction k with
  | zero =>
      intro start length hlength
      have hbound : length ≤ 1 := by simpa using hlength
      by_cases hz : length = 0
      · subst length
        simp [finiteDyadicPrefixBlocks]
      · have h1 : length = 1 := by omega
        subst length
        simp [finiteDyadicPrefixBlocks]
  | succ k ih =>
      intro start length hlength
      by_cases hf : length = 2 ^ (k + 1)
      · simp [finiteDyadicPrefixBlocks, hf]
      · by_cases hl : length ≤ 2 ^ k
        · simpa [finiteDyadicPrefixBlocks, hf, hl] using
            ih start length hl
        · have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
            simp [pow_succ, mul_two]
          have hr : length - 2 ^ k ≤ 2 ^ k := by omega
          have hsmall : length - 2 ^ k < 2 ^ k := by omega
          have htail := ih (start + 2 ^ k) (length - 2 ^ k) hr
          have hnot : 2 ^ k ∉
              (finiteDyadicPrefixBlocks k
                (start + 2 ^ k) (length - 2 ^ k)).map Prod.snd := by
            intro hm
            rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
            have hwidth := finite_dyadic_width_le_length k
              (start + 2 ^ k) (length - 2 ^ k) hr b hb
            omega
          have hcons :
              (2 ^ k :: (finiteDyadicPrefixBlocks k
                (start + 2 ^ k) (length - 2 ^ k)).map Prod.snd).Nodup :=
            List.nodup_cons.mpr ⟨hnot, htail⟩
          simpa [finiteDyadicPrefixBlocks, hf, hl] using hcons

/-- Starting with a dyadically aligned base, every returned block is
aligned to its *own* width. Consequently the blocks of a given width,
taken across different prefix choices, lie in one fixed dyadic grid. Combined with
`finite_dyadic_prefix_widths_nodup`, this is the
combinatorial geometry needed for the fixed-length Bessel argument. -/
theorem finite_dyadic_prefix_block_aligned (k : ℕ) :
    ∀ start length : ℕ, length ≤ 2 ^ k → 2 ^ k ∣ start →
      ∀ b : ℕ × ℕ, b ∈ finiteDyadicPrefixBlocks k start length →
        b.2 ∣ b.1 := by
  induction k with
  | zero =>
      intro start length hlength _ b hb
      have hbound : length ≤ 1 := by simpa using hlength
      by_cases hz : length = 0
      · subst length
        simp [finiteDyadicPrefixBlocks] at hb
      · have h1 : length = 1 := by omega
        subst length
        simp [finiteDyadicPrefixBlocks] at hb
        rcases hb with rfl
        exact one_dvd _
  | succ k ih =>
      intro start length hlength hstart b hb
      have hpow : 2 ^ k ∣ 2 ^ (k + 1) := by
        refine ⟨2, ?_⟩
        simp [pow_succ, mul_comm]
      have hbase : 2 ^ k ∣ start := dvd_trans hpow hstart
      by_cases hf : length = 2 ^ (k + 1)
      · subst length
        simp [finiteDyadicPrefixBlocks] at hb
        rcases hb with rfl
        exact hstart
      · by_cases hl : length ≤ 2 ^ k
        · have hb' : b ∈ finiteDyadicPrefixBlocks k start length := by
            simpa [finiteDyadicPrefixBlocks, hf, hl] using hb
          exact ih start length hl hbase b hb'
        · have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
            simp [pow_succ, mul_two]
          have hr : length - 2 ^ k ≤ 2 ^ k := by omega
          have hb' : b = (start, 2 ^ k) ∨
              b ∈ finiteDyadicPrefixBlocks k
                (start + 2 ^ k) (length - 2 ^ k) := by
            simpa [finiteDyadicPrefixBlocks, hf, hl] using hb
          rcases hb' with hhead | htail
          · subst b
            exact hbase
          · exact ih (start + 2 ^ k) (length - 2 ^ k)
              hr (dvd_add hbase (dvd_refl _)) b htail

/-- Different grid cells of the same strictly positive width never
overlap in their interiors. This is an arithmetic implication of their
common dyadic alignment, independent of the projection operators. -/
theorem aligned_equal_width_intervals_separated
    (startA startB width : ℕ)
    (hpos : 0 < width) (ha : width ∣ startA)
    (hb : width ∣ startB) (hne : startA ≠ startB) :
    startA + width ≤ startB ∨ startB + width ≤ startA := by
  obtain ⟨a, ha'⟩ := ha
  obtain ⟨b, hb'⟩ := hb
  have hab : a ≠ b := by
    intro heq
    apply hne
    simpa [ha', hb', heq]
  by_cases hlt : a < b
  · left
    have hle : a + 1 ≤ b := by omega
    have hmul := Nat.mul_le_mul_left width hle
    calc
      startA + width = width * (a + 1) := by rw [ha']; ring
      _ ≤ width * b := hmul
      _ = startB := by exact hb'.symm
  · right
    have hlt' : b < a := by omega
    have hle : b + 1 ≤ a := by omega
    have hmul := Nat.mul_le_mul_left width hle
    calc
      startB + width = width * (b + 1) := by rw [hb']; ring
      _ ≤ width * a := hmul
      _ = startA := by exact ha'.symm

end TrilinearHilbert

/-!
# bounded aligned block indices for binary prefixes

The fixed-tuple
Bessel theorem, however, uses indices of type `Fin count`.

## Main declarations

* Results: `finite_dyadic_prefix_block_inside`, `finite_dyadic_zero_base_start_lt`, `finite_dyadic_aligned_block_index_lt`.
-/

namespace TrilinearHilbert

/-- Every returned dyadic block is inside the input prefix, including
its right endpoint. -/
theorem finite_dyadic_prefix_block_inside (k : ℕ) :
    ∀ (start length : ℕ), length ≤ 2 ^ k →
      ∀ b : ℕ × ℕ, b ∈ finiteDyadicPrefixBlocks k start length →
        start ≤ b.1 ∧ b.1 + b.2 ≤ start + length := by
  induction k with
  | zero =>
      intro start length hlength b hb
      have hsmall : length = 0 ∨ length = 1 := by
        have hp : 2 ^ (0 : ℕ) = 1 := by norm_num
        omega
      rcases hsmall with hz | ho
      · subst length
        simp [finiteDyadicPrefixBlocks] at hb
      · subst length
        simp [finiteDyadicPrefixBlocks] at hb
        rcases hb with rfl
        constructor <;> simp
  | succ k ih =>
      intro start length hlength b hb
      by_cases hf : length = 2 ^ (k + 1)
      · subst length
        simp [finiteDyadicPrefixBlocks] at hb
        rcases hb with rfl
        constructor <;> simp
      · by_cases hl : length ≤ 2 ^ k
        · have hb' : b ∈ finiteDyadicPrefixBlocks k start length := by
            simpa [finiteDyadicPrefixBlocks, hf, hl] using hb
          exact ih start length hl b hb'
        · have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
            simp [pow_succ, mul_two]
          have hr : length - 2 ^ k ≤ 2 ^ k := by omega
          have hb' : b = (start, 2 ^ k) ∨
              b ∈ finiteDyadicPrefixBlocks k
                (start + 2 ^ k) (length - 2 ^ k) := by
            simpa [finiteDyadicPrefixBlocks, hf, hl] using hb
          rcases hb' with hhead | htail
          · subst b
            constructor <;> dsimp <;> omega
          · obtain ⟨hlo, hhi⟩ :=
              ih (start + 2 ^ k) (length - 2 ^ k) hr b htail
            constructor <;> omega

/-- For a nonempty dyadic block in a zero-based prefix, its starting
position is strictly below the common budget `2^k`. -/
theorem finite_dyadic_zero_base_start_lt (k length : ℕ)
    (hlen : length ≤ 2 ^ k) (b : ℕ × ℕ)
    (hb : b ∈ finiteDyadicPrefixBlocks k 0 length) :
    b.1 < 2 ^ k := by
  obtain ⟨_, hend⟩ :=
    finite_dyadic_prefix_block_inside k 0 length hlen b hb
  obtain ⟨j, _, hwidth⟩ :=
    finite_dyadic_width_is_power_two k 0 length hlen b hb
  have hpositive : 0 < b.2 := by
    rw [hwidth]
    positivity
  omega

/-- The aligned integer-grid block index is uniformly bounded by the
same power of two, independent of the row and of the block width. -/
theorem finite_dyadic_aligned_block_index_lt (k length : ℕ)
    (hlen : length ≤ 2 ^ k) (b : ℕ × ℕ)
    (hb : b ∈ finiteDyadicPrefixBlocks k 0 length)
    (index : ℕ) (hindex : b.1 = index * b.2) :
    index < 2 ^ k := by
  have hstart := finite_dyadic_zero_base_start_lt k length hlen b hb
  obtain ⟨j, _, hwidth⟩ :=
    finite_dyadic_width_is_power_two k 0 length hlen b hb
  have hone : 1 ≤ b.2 := by
    rw [hwidth]
    exact Nat.one_le_two_pow
  have hle : index ≤ index * b.2 := by
    calc
      index = index * 1 := by omega
      _ ≤ index * b.2 := Nat.mul_le_mul_left index hone
  omega

end TrilinearHilbert

/-!
# Operator-valued dyadic prefixes without commutativity

This is a linear-map version of the one-family telescoping calculation.

## Main declarations

* Definitions: `FiniteRealEnd`, `finiteLinearIncrement`, `finiteLinearBlock`, `finiteLinearBlockList`.
* Results: `finite_linear_increment_prefix`, `finite_linear_block_list_apply`, `finite_linear_operator_dyadic_prefix`.
-/

namespace TrilinearHilbert

/-- Real linear endomorphisms of a finite-dimensional Euclidean coordinate
space. Finite dimensionality is only a staging point for the full Hilbert
space estimate. -/
abbrev FiniteRealEnd (d : ℕ) :=
  (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)

/-- Increments with the essential initial `P 0` convention. -/
def finiteLinearIncrement {d : ℕ} (P : ℕ → FiniteRealEnd d) :
    ℕ → FiniteRealEnd d
  | 0 => P 0
  | n + 1 => P (n + 1) - P n

/-- Every finite telescoping prefix is exactly the final operator. -/
theorem finite_linear_increment_prefix {d : ℕ}
    (P : ℕ → FiniteRealEnd d) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteLinearIncrement P k) = P N := by
  induction N with
  | zero => simp [finiteLinearIncrement]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      change P N + (P (N + 1) - P N) = P (N + 1)
      abel

def finiteLinearBlock {d : ℕ} (P : ℕ → FiniteRealEnd d)
    (start width : ℕ) : FiniteRealEnd d :=
  ∑ j ∈ Finset.range width, finiteLinearIncrement P (start + j)

/-- Sum the intervals in the order produced by the constructive dyadic
prefix algorithm. -/
def finiteLinearBlockList {d : ℕ} (P : ℕ → FiniteRealEnd d) :
    List (ℕ × ℕ) → FiniteRealEnd d
  | [] => 0
  | (start, width) :: rest =>
      finiteLinearBlock P start width + finiteLinearBlockList P rest

/-- The operator-list sum agrees coordinatewise with the V5 scalar
block sum. -/
theorem finite_linear_block_list_apply {d : ℕ}
    (P : ℕ → FiniteRealEnd d)
    (blocks : List (ℕ × ℕ)) (x : Fin d → ℝ) (j : Fin d) :
    (finiteLinearBlockList P blocks) x j =
      finiteDyadicBlockSum
        (fun k => (finiteLinearIncrement P k) x j) blocks := by
  induction blocks with
  | nil => simp [finiteLinearBlockList, finiteDyadicBlockSum]
  | cons b rest ih =>
      obtain ⟨start, width⟩ := b
      simp only [finiteLinearBlockList, finiteDyadicBlockSum,
        LinearMap.add_apply, Pi.add_apply, finiteLinearBlock,
        LinearMap.sum_apply, Finset.sum_apply]
      rw [ih]

/-- Constructive exact operator identity for all prefixes (including
`P 0`). There are at most `k+1` blocks if `N+1 ≤ 2^k`, by the
independent theorem `finite_dyadic_prefix_length_le`. -/
theorem finite_linear_operator_dyadic_prefix {d : ℕ}
    (P : ℕ → FiniteRealEnd d) (k N : ℕ)
    (hN : N + 1 ≤ 2 ^ k) :
    finiteLinearBlockList P (finiteDyadicPrefixBlocks k 0 (N + 1)) = P N := by
  apply LinearMap.ext
  intro x
  funext j
  rw [finite_linear_block_list_apply]
  calc
    finiteDyadicBlockSum (fun i => (finiteLinearIncrement P i) x j)
        (finiteDyadicPrefixBlocks k 0 (N + 1)) =
        ∑ i ∈ Finset.range (N + 1), (finiteLinearIncrement P i) x j := by
          simpa only [zero_add] using
            (finite_dyadic_prefix_sum_exact
              (fun i => (finiteLinearIncrement P i) x j)
              k 0 (N + 1) hN)
    _ = P N x j := by
      have h := congrArg (fun A : FiniteRealEnd d => A x j)
        (finite_linear_increment_prefix P N)
      simpa [LinearMap.sum_apply, Finset.sum_apply] using h

end TrilinearHilbert

/-!
# unconditional grouping of a dyadic prefix by common widths

The row-dependent prefix partition from `finiteDyadicPrefixBlocks` is a
list. Different rows may have different list lengths and block positions. For the Hilbert-space argument in
Lemma 3.3 the level must instead be
its *width*: all rows must share the same set of width labels, while their
block positions are allowed to differ.

This part provides the algebraic change of indexing.

## Main declarations

* Definitions: `groupedLinearList`, `finiteDyadicWidthSet`, `finiteDyadicLinearPairs`, `finiteLinearWidthLevel`.
* Results: `finite_dyadic_linear_pairs_widths_nodup`, `grouped_linear_list_zero_of_absent`, `finite_dyadic_zero_base_blocks_aligned`, `grouped_linear_list_of_unique`, `finite_linear_width_level_of_member`, `finite_linear_width_level_zero_or_aligned_block`, and auxiliary lemmas.
-/

namespace TrilinearHilbert

def groupedLinearList {d : ℕ}
    (blocks : List (ℕ × FiniteRealEnd d)) (label : ℕ) : FiniteRealEnd d :=
  (blocks.map (fun p => if p.1 = label then p.2 else 0)).sum

/-- This general
statement is also useful outside the specific dyadic construction. -/
theorem grouped_linear_list_sum {d : ℕ}
    (labels : Finset ℕ) (blocks : List (ℕ × FiniteRealEnd d))
    (hsupport : ∀ p ∈ blocks, p.1 ∈ labels) :
    (∑ w ∈ labels, groupedLinearList blocks w) =
      (blocks.map Prod.snd).sum := by
  classical
  induction blocks with
  | nil => simp [groupedLinearList]
  | cons p rest ih =>
      obtain ⟨w, F⟩ := p
      have hw : w ∈ labels := hsupport (w, F) (by simp)
      have hrest : ∀ q ∈ rest, q.1 ∈ labels := by
        intro q hq
        exact hsupport q (by simp [hq])
      have ih' := ih hrest
      simp only [groupedLinearList, List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib]
      have hsingle :
          (∑ t ∈ labels, if w = t then F else (0 : FiniteRealEnd d)) = F := by
        simp [hw]
      rw [hsingle]
      exact congrArg (fun z : FiniteRealEnd d => F + z) ih'

/-- The common width set is fixed once `k` is chosen and is independent
of the row or of its prefix depth. Its cardinality is at most `k+1`. -/
def finiteDyadicWidthSet (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).image (fun j : ℕ => 2 ^ j)

theorem finite_dyadic_width_mem_set (k start length : ℕ)
    (hlen : length ≤ 2 ^ k) (b : ℕ × ℕ)
    (hb : b ∈ finiteDyadicPrefixBlocks k start length) :
    b.2 ∈ finiteDyadicWidthSet k := by
  obtain ⟨j, hj, hwidth⟩ :=
    finite_dyadic_width_is_power_two k start length hlen b hb
  exact Finset.mem_image.mpr
    ⟨j, Finset.mem_range.mpr (by omega), hwidth.symm⟩

theorem finite_dyadic_width_set_card_le (k : ℕ) :
    (finiteDyadicWidthSet k).card ≤ k + 1 := by
  unfold finiteDyadicWidthSet
  calc
    ((Finset.range (k + 1)).image (fun j : ℕ => 2 ^ j)).card ≤
        (Finset.range (k + 1)).card := Finset.card_image_le
    _ = k + 1 := Finset.card_range _

def finiteDyadicLinearPairs {d : ℕ} (P : ℕ → FiniteRealEnd d)
    (k start length : ℕ) : List (ℕ × FiniteRealEnd d) :=
  (finiteDyadicPrefixBlocks k start length).map
    (fun b => (b.2, finiteLinearBlock P b.1 b.2))

/-- A width group uses only blocks of that width; the same width set
works for every row's chosen prefix. -/
def finiteLinearWidthLevel {d : ℕ} (P : ℕ → FiniteRealEnd d)
    (k start length width : ℕ) : FiniteRealEnd d :=
  groupedLinearList (finiteDyadicLinearPairs P k start length) width

/-- Convert the original recursive block-list sum to an ordinary list
sum, independent of the order in which one later groups the terms. -/
theorem finite_linear_block_list_eq_sum {d : ℕ}
    (P : ℕ → FiniteRealEnd d) (blocks : List (ℕ × ℕ)) :
    finiteLinearBlockList P blocks =
      (blocks.map (fun b => finiteLinearBlock P b.1 b.2)).sum := by
  induction blocks with
  | nil => simp [finiteLinearBlockList]
  | cons b rest ih =>
      obtain ⟨s, w⟩ := b
      simp [finiteLinearBlockList, ih]

/-- Unconditional exact operator identity for a row-dependent prefix,
with its blocks indexed by a COMMON finite width set.

No input-vector restriction, projection assumption, row-map assumption,
or commuting relation is used. This replaces the single-family
``hlevels`` padding premise in the older V7 bridge. -/
theorem finite_linear_prefix_grouped_by_width {d : ℕ}
    (P : ℕ → FiniteRealEnd d) (k N : ℕ)
    (hN : N + 1 ≤ 2 ^ k) :
    (∑ w ∈ finiteDyadicWidthSet k,
      finiteLinearWidthLevel P k 0 (N + 1) w) = P N := by
  have hsupport :
      ∀ p ∈ finiteDyadicLinearPairs P k 0 (N + 1),
        p.1 ∈ finiteDyadicWidthSet k := by
    intro p hp
    simp only [finiteDyadicLinearPairs, List.mem_map] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    exact finite_dyadic_width_mem_set k 0 (N + 1) hN b hb
  have hgroup := grouped_linear_list_sum
    (finiteDyadicWidthSet k)
    (finiteDyadicLinearPairs P k 0 (N + 1)) hsupport
  calc
    (∑ w ∈ finiteDyadicWidthSet k,
      finiteLinearWidthLevel P k 0 (N + 1) w) =
        ((finiteDyadicPrefixBlocks k 0 (N + 1)).map
          (fun b => finiteLinearBlock P b.1 b.2)).sum := by
            simpa [finiteLinearWidthLevel, finiteDyadicLinearPairs,
              List.map_map, Function.comp_def] using hgroup
    _ = finiteLinearBlockList P
        (finiteDyadicPrefixBlocks k 0 (N + 1)) :=
          (finite_linear_block_list_eq_sum P _).symm
    _ = P N := finite_linear_operator_dyadic_prefix P k N hN

/-- The common-width grouping never hides multiple blocks of the same
width in one row. This is a constructive consequence of the prefix
algorithm, and is essential before applying fixed-width Bessel bounds. -/
theorem finite_dyadic_linear_pairs_widths_nodup {d : ℕ}
    (P : ℕ → FiniteRealEnd d) (k start length : ℕ)
    (hlen : length ≤ 2 ^ k) :
    ((finiteDyadicLinearPairs P k start length).map Prod.fst).Nodup := by
  simpa [finiteDyadicLinearPairs, List.map_map, Function.comp_def] using
    (finite_dyadic_prefix_widths_nodup k start length hlen)

theorem grouped_linear_list_zero_of_absent {d : ℕ}
    (pairs : List (ℕ × FiniteRealEnd d)) (w : ℕ)
    (habsent : w ∉ pairs.map Prod.fst) :
    groupedLinearList pairs w = 0 := by
  induction pairs with
  | nil => simp [groupedLinearList]
  | cons p rest ih =>
      obtain ⟨v, F⟩ := p
      have hv : v ≠ w := by
        intro h
        apply habsent
        simp [h]
      have htail : w ∉ rest.map Prod.fst := by
        intro h
        apply habsent
        simp [h]
      simpa [groupedLinearList, hv] using ih htail

/-- At base `0`, every block has an aligned integer-grid
position. This is the second hypothesis needed for the projection
block-energy estimate at a fixed dyadic width. -/
theorem finite_dyadic_zero_base_blocks_aligned
    (k length : ℕ) (hlen : length ≤ 2 ^ k)
    (b : ℕ × ℕ) (hb : b ∈ finiteDyadicPrefixBlocks k 0 length) :
    b.2 ∣ b.1 := by
  exact finite_dyadic_prefix_block_aligned
    k 0 length hlen (dvd_zero _) b hb

/-- If the labels occur at most once, the grouped contribution at a
present label is exactly its single associated operator. -/
theorem grouped_linear_list_of_unique {d : ℕ} :
    ∀ (pairs : List (ℕ × FiniteRealEnd d)) (w : ℕ)
      (F : FiniteRealEnd d),
      (w, F) ∈ pairs → (pairs.map Prod.fst).Nodup →
      groupedLinearList pairs w = F := by
  intro pairs
  induction pairs with
  | nil =>
      intro w F hmem _
      simp at hmem
  | cons p ps ih =>
      intro w F hmem hnodup
      have hcons : (p.1 :: ps.map Prod.fst).Nodup := by
        simpa using hnodup
      obtain ⟨habsent, htailnodup⟩ := List.nodup_cons.mp hcons
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        have hz := grouped_linear_list_zero_of_absent ps w habsent
        change (if w = w then F else 0) + groupedLinearList ps w = F
        simp [hz]
      · have hneq : p.1 ≠ w := by
          intro heq
          apply habsent
          have hw : w ∈ ps.map Prod.fst := by
            exact List.mem_map.mpr ⟨(w, F), htail, rfl⟩
          simpa [heq] using hw
        change (if p.1 = w then p.2 else 0) +
          groupedLinearList ps w = F
        simp [hneq, ih w F htail htailnodup]

/-- Selecting a known block from the prefix's width-indexed operator
sum yields exactly that block, with no sum of unrelated same-width terms. -/
theorem finite_linear_width_level_of_member {d : ℕ}
    (P : ℕ → FiniteRealEnd d) (k start length : ℕ)
    (hlen : length ≤ 2 ^ k) (b : ℕ × ℕ)
    (hb : b ∈ finiteDyadicPrefixBlocks k start length) :
    finiteLinearWidthLevel P k start length b.2 =
      finiteLinearBlock P b.1 b.2 := by
  unfold finiteLinearWidthLevel
  apply grouped_linear_list_of_unique
  · exact List.mem_map.mpr ⟨b, hb, rfl⟩
  · exact finite_dyadic_linear_pairs_widths_nodup P k start length hlen

/-- A fixed width contributes either zero or exactly ONE aligned
operator-increment block, depending on the row's selected prefix. -/
theorem finite_linear_width_level_zero_or_aligned_block {d : ℕ}
    (P : ℕ → FiniteRealEnd d) (k N width : ℕ)
    (hN : N + 1 ≤ 2 ^ k) :
    finiteLinearWidthLevel P k 0 (N + 1) width = 0 ∨
      ∃ block : ℕ,
        finiteLinearWidthLevel P k 0 (N + 1) width =
          finiteLinearBlock P (block * width) width := by
  let bs := finiteDyadicPrefixBlocks k 0 (N + 1)
  by_cases hsome : ∃ b : ℕ × ℕ, b ∈ bs ∧ b.2 = width
  · obtain ⟨b, hb, hw⟩ := hsome
    have halign : b.2 ∣ b.1 :=
      finite_dyadic_zero_base_blocks_aligned k (N + 1) hN b hb
    obtain ⟨block, hblock⟩ := halign
    right
    refine ⟨block, ?_⟩
    have heq := finite_linear_width_level_of_member
      P k 0 (N + 1) hN b hb
    simpa [hw, hblock, Nat.mul_comm] using heq
  · left
    have hnot : width ∉ (bs.map Prod.snd) := by
      intro hh
      obtain ⟨b, hb, hbwidth⟩ := List.mem_map.mp hh
      exact hsome ⟨b, hb, hbwidth⟩
    apply grouped_linear_list_zero_of_absent
    simpa [finiteDyadicLinearPairs, List.map_map, Function.comp_def]
      using hnot

end TrilinearHilbert

/-!
# Lemma 9.1: exact four-step walk counting and an energy lower bound

The paper's dense-graph subargument starts by manufacturing many
four-step alternating paths. This module records the exact finite
weighted walk identity and a twofold Cauchy--Schwarz estimate. For 0/1 adjacency these count walks including
repeated vertices.

## Main declarations

* Definitions: `finiteCodegree`.
* Results: `finite_four_step_walk_identity`, `finite_four_step_walk_second_moment`, `finite_four_step_walk_density_lower_bound`.
-/

namespace TrilinearHilbert

/-- Common-neighbor weight of an ordered pair of left vertices. -/
def finiteCodegree {U V : Type*} [Fintype V]
    (a : U → V → ℝ) (u w : U) : ℝ :=
  ∑ v : V, a u v * a w v

/-- Expanding a codegree square counts ordered four-edge walks, with
the two intermediate right vertices listed separately. -/
theorem finite_four_step_walk_identity
    {U V : Type*} [Fintype U] [Fintype V]
    (a : U → V → ℝ) :
    (∑ u : U, ∑ w : U, (finiteCodegree a u w) ^ 2) =
      ∑ u : U, ∑ w : U, ∑ v : V, ∑ t : V,
        a u v * a w v * a u t * a w t := by
  classical
  have hpair (u w : U) :
      (finiteCodegree a u w) ^ 2 =
        ∑ v : V, ∑ t : V,
          a u v * a w v * a u t * a w t := by
    unfold finiteCodegree
    calc
      (∑ v : V, a u v * a w v) ^ 2 =
          (∑ v : V, a u v * a w v) *
            (∑ t : V, a u t * a w t) := by ring
      _ = ∑ v : V, ∑ t : V,
            (a u v * a w v) * (a u t * a w t) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro v _
              rw [Finset.mul_sum]
      _ = ∑ v : V, ∑ t : V,
            a u v * a w v * a u t * a w t := by
              apply Finset.sum_congr rfl
              intro v _
              apply Finset.sum_congr rfl
              intro t _
              ring
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro w _
  exact hpair u w

/-- Two Cauchy--Schwarz applications give a dimension-uniform
four-step walk-energy bound. The constant `|U|²` is explicit. -/
theorem finite_four_step_walk_second_moment
    {U V : Type*} [Fintype U] [Fintype V]
    (a : U → V → ℝ) :
    (∑ u : U, ∑ w : U, finiteCodegree a u w) ^ 2 ≤
      (Fintype.card U : ℝ) ^ 2 *
        (∑ u : U, ∑ w : U, (finiteCodegree a u w) ^ 2) := by
  classical
  have hcard : 0 ≤ (Fintype.card U : ℝ) := by positivity
  have hinner (u : U) :
      (∑ w : U, finiteCodegree a u w) ^ 2 ≤
        (Fintype.card U : ℝ) *
          (∑ w : U, (finiteCodegree a u w) ^ 2) := by
    have hcs := finite_row_cauchy_schwarz
      (fun w : U => finiteCodegree a u w) (fun _w : U => (1 : ℝ))
    simpa [mul_comm] using hcs
  have houter :
      (∑ u : U, ∑ w : U, finiteCodegree a u w) ^ 2 ≤
        (Fintype.card U : ℝ) *
          (∑ u : U, (∑ w : U, finiteCodegree a u w) ^ 2) := by
    have hcs := finite_row_cauchy_schwarz
      (fun u : U => ∑ w : U, finiteCodegree a u w)
      (fun _u : U => (1 : ℝ))
    simpa [mul_comm] using hcs
  calc
    (∑ u : U, ∑ w : U, finiteCodegree a u w) ^ 2 ≤
        (Fintype.card U : ℝ) *
          (∑ u : U, (∑ w : U, finiteCodegree a u w) ^ 2) := houter
    _ ≤ (Fintype.card U : ℝ) *
        (∑ u : U, (Fintype.card U : ℝ) *
          (∑ w : U, (finiteCodegree a u w) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ hcard
            apply Finset.sum_le_sum
            intro u _
            exact hinner u
    _ = (Fintype.card U : ℝ) ^ 2 *
        (∑ u : U, ∑ w : U, (finiteCodegree a u w) ^ 2) := by
          rw [← Finset.mul_sum]
          ring

/-- A finite weighted `C₄` (four-edge walk) lower bound, without any
regularity, density, or distinctness assumptions. For 0/1 adjacency,
this is the elementary fourth-moment lower bound behind the dense-graph
part of Lemma 9.1. -/
theorem finite_four_step_walk_density_lower_bound
    {U V : Type*} [Fintype U] [Fintype V]
    (a : U → V → ℝ) :
    (∑ v : V, ∑ u : U, a u v) ^ 4 ≤
      (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ 2 *
        (∑ u : U, ∑ w : U, (finiteCodegree a u w) ^ 2) := by
  let edgeMass : ℝ := ∑ v : V, ∑ u : U, a u v
  let pairMass : ℝ := ∑ u : U, ∑ w : U,
    ∑ v : V, a u v * a w v
  let walkMass : ℝ := ∑ u : U, ∑ w : U, (finiteCodegree a u w) ^ 2
  have hv : 0 ≤ (Fintype.card V : ℝ) := by positivity
  have hpair : 0 ≤ pairMass := by
    dsimp [pairMass]
    rw [finite_common_neighbor_identity a]
    apply Finset.sum_nonneg
    intro v _
    exact sq_nonneg _
  have h2 : edgeMass ^ 2 ≤ (Fintype.card V : ℝ) * pairMass := by
    simpa only [edgeMass, pairMass] using finite_common_neighbor_second_moment a
  have h4 : pairMass ^ 2 ≤
      (Fintype.card U : ℝ) ^ 2 * walkMass := by
    simpa only [pairMass, walkMass, finiteCodegree] using
      finite_four_step_walk_second_moment a
  have hsquare : edgeMass ^ 4 ≤
      (Fintype.card V : ℝ) ^ 2 * pairMass ^ 2 := by
    have hdiff : 0 ≤ (Fintype.card V : ℝ) * pairMass - edgeMass ^ 2 :=
      sub_nonneg.mpr h2
    have hplus : 0 ≤ (Fintype.card V : ℝ) * pairMass + edgeMass ^ 2 :=
      add_nonneg (mul_nonneg hv hpair) (sq_nonneg edgeMass)
    nlinarith [mul_nonneg hdiff hplus]
  calc
    (∑ v : V, ∑ u : U, a u v) ^ 4 = edgeMass ^ 4 := rfl
    _ ≤ (Fintype.card V : ℝ) ^ 2 * pairMass ^ 2 := hsquare
    _ ≤ (Fintype.card V : ℝ) ^ 2 *
          ((Fintype.card U : ℝ) ^ 2 * walkMass) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ 2 *
          (∑ u : U, ∑ w : U, (finiteCodegree a u w) ^ 2) := by
            dsimp [walkMass]
            ring

end TrilinearHilbert

/-!
# Arbitrarily many simultaneous stopping families

The proof of Lemma 3.1 and the outer reduction repeatedly combine
exceptional families, then restart on maximal disjoint stopped cells.

## Main declarations

* Results: `finite_biUnion_card_le_sum`, `finite_multifamily_stopping_budget`.
-/

namespace TrilinearHilbert

/-- A finite union cannot have more elements than the sum of the
individual cardinalities; overlap is explicitly permitted. -/
theorem finite_biUnion_card_le_sum
    {Index Point : Type*} [DecidableEq Point]
    (s : Finset Index) (S : Index → Finset Point) :
    (s.biUnion S).card ≤ ∑ i ∈ s, (S i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i rest hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      calc
        (S i ∪ rest.biUnion S).card ≤ (S i).card + (rest.biUnion S).card :=
          Finset.card_union_le _ _
        _ ≤ (S i).card + ∑ j ∈ rest, (S j).card :=
          Nat.add_le_add_left ih _

/-- With `K` as the common divisor of the per-family budget, the
entire stopped union has cost bounded by the *number* of families. No fixed number of families is hardcoded in
the conclusion. -/
theorem finite_multifamily_stopping_budget
    {Index Point : Type*} [DecidableEq Point]
    (s : Finset Index) (S : Index → Finset Point)
    (root : Finset Point) (K : ℕ)
    (hper : ∀ i ∈ s, K * (S i).card ≤ root.card) :
    K * (s.biUnion S).card ≤ s.card * root.card := by
  classical
  calc
    K * (s.biUnion S).card ≤ K * (∑ i ∈ s, (S i).card) :=
      Nat.mul_le_mul_left K (finite_biUnion_card_le_sum s S)
    _ = ∑ i ∈ s, K * (S i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _i ∈ s, root.card := by
      apply Finset.sum_le_sum
      intro i hi
      exact hper i hi
    _ = s.card * root.card := by simp

end TrilinearHilbert

/-!
# §3.2: elementary private-coordinate algebra

A column has a scalar physical coordinate and a private coordinate
`ε_i*c_i` unique to label `i`. This part proves coefficient recovery in
that finite-coordinate model.

## Main declarations

* Results: `private_coordinates_recover_coefficients`, `private_coordinate_zero`, `private_square_nonnegative`, `private_energy_lower_bound`.
-/

namespace TrilinearHilbert

/-- Distinct coefficient vectors cannot have the same private coordinates
when every amplitude is nonzero. -/
theorem private_coordinates_recover_coefficients
    {n : ℕ} (ε c d : Fin n → ℝ)
    (hε : ∀ i, ε i ≠ 0)
    (h : ∀ i, ε i * c i = ε i * d i) : c = d := by
  funext i
  have hz : ε i * (c i - d i) = 0 := by
    rw [mul_sub]
    exact sub_eq_zero.mpr (h i)
  have hd : c i - d i = 0 := (mul_eq_zero.mp hz).resolve_left (hε i)
  exact sub_eq_zero.mp hd

/-- A private coordinate is zero exactly when its coefficient is zero. -/
theorem private_coordinate_zero
    (ε c : ℝ) (hε : ε ≠ 0) :
    ε * c = 0 ↔ c = 0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hε
  · intro h
    simp [h]

/-- The private-coordinate identity used in the Gram-matrix lower bound:
its squared contribution is always nonnegative. -/
theorem private_square_nonnegative (ε c : ℝ) :
    0 ≤ (ε * c) ^ 2 := sq_nonneg _

/-- If the squared private amplitudes are controlled below pointwise,
then the sum of squared private coordinates has that same lower bound. -/
theorem private_energy_lower_bound
    {n : ℕ} (ε c : Fin n → ℝ) (D : ℝ)
    (hD : 0 < D) (hε : ∀ i, 1 / D ≤ ε i) :
    (∑ i : Fin n, (c i / D) ^ 2) ≤
      (∑ i : Fin n, (ε i * c i) ^ 2) := by
  apply Finset.sum_le_sum
  intro i _
  have hsmall : 0 ≤ (1 : ℝ) / D := by positivity
  have hlarge : 0 ≤ ε i := le_trans hsmall (hε i)
  have hprod : 0 ≤ (ε i - 1 / D) * (ε i + 1 / D) :=
    mul_nonneg (sub_nonneg.mpr (hε i)) (add_nonneg hlarge hsmall)
  have hsq : (1 / D) ^ 2 ≤ (ε i) ^ 2 := by nlinarith [hprod]
  calc
    (c i / D) ^ 2 = (1 / D) ^ 2 * (c i) ^ 2 := by ring
    _ ≤ (ε i) ^ 2 * (c i) ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (ε i * c i) ^ 2 := by ring

end TrilinearHilbert

/-!
# Lemma 3.2: pointwise private-coordinate Gram lower estimate

The paper's columns are `Φ_v = (φ_v, ε_v e_v)` with mutually orthogonal
private directions. In this finite real-coordinate model the full squared
energy is the squared physical sum plus the sum of private-coordinate
squares. The estimate below is an exact finite-dimensional consequence.

## Main declarations

* Definitions: `columnSquaredEnergy`.
* Results: `private_energy_le_total`, `private_column_coercivity`, `finite_columns_linear_independent_at_point`.
-/

namespace TrilinearHilbert

/-- Pointwise squared norm of the finite column combination. -/
def columnSquaredEnergy {n : ℕ}
    (φ ε c : Fin n → ℝ) : ℝ :=
    (∑ i : Fin n, c i * φ i) ^ 2 +
      (∑ i : Fin n, (ε i * c i) ^ 2)

/-- The physical contribution cannot reduce the private-coordinate energy. -/
theorem private_energy_le_total {n : ℕ}
    (φ ε c : Fin n → ℝ) :
    (∑ i : Fin n, (ε i * c i) ^ 2) ≤
      columnSquaredEnergy φ ε c := by
  unfold columnSquaredEnergy
  nlinarith [sq_nonneg (∑ i : Fin n, c i * φ i)]

/-- Positive definiteness of the private-coordinate Gram form, with the
quantitative `D⁻¹` lower amplitude bound from Lemma 3.2. -/
theorem private_column_coercivity {n : ℕ}
    (φ ε c : Fin n → ℝ) (D : ℝ)
    (hD : 0 < D) (hε : ∀ i, 1 / D ≤ ε i) :
    (∑ i : Fin n, (c i / D) ^ 2) ≤
      columnSquaredEnergy φ ε c := by
  exact (private_energy_lower_bound ε c D hD hε).trans
    (private_energy_le_total φ ε c)

/-- A combination of finite columns with nonzero private amplitudes
vanishes only when all coefficients vanish. -/
theorem finite_columns_linear_independent_at_point {n : ℕ}
    (φ ε c : Fin n → ℝ) (hε : ∀ i, ε i ≠ 0)
    (hzero : ∀ i, ε i * c i = 0) :
    c = 0 := by
  funext i
  have hz : c i = 0 := (mul_eq_zero.mp (hzero i)).resolve_left (hε i)
  simpa using hz

end TrilinearHilbert

/-!
# Lemma 3.2: two-sided quantitative finite private-column bounds

For finitely many real columns `Φᵢ = (φᵢ, εᵢ eᵢ)`, the full squared
energy is `(∑ cᵢ φᵢ)^2 + ∑ (εᵢ cᵢ)^2`. We add an **upper**
Gram bound with the correct `D^3` factor under the manuscript's
pointwise column-size and along-path label-count budgets.

## Main declarations

* Results: `private_energy_finite_upper`, `finite_private_column_gram_upper`, `finite_private_column_upper_budget`, `finite_private_column_two_sided`.
-/

namespace TrilinearHilbert

/-- The squared private-coordinate energy is bounded by the product of
the coefficient energy and the sum of squared private amplitudes. -/
theorem private_energy_finite_upper {n : ℕ}
    (ε c : Fin n → ℝ) :
    (∑ i : Fin n, (ε i * c i) ^ 2) ≤
      (∑ i : Fin n, (c i) ^ 2) * (∑ i : Fin n, (ε i) ^ 2) := by
  classical
  have hsingle (i : Fin n) :
      (ε i) ^ 2 ≤ ∑ j : Fin n, (ε j) ^ 2 := by
    exact Finset.single_le_sum (f := fun j : Fin n => (ε j) ^ 2)
      (fun j _ => sq_nonneg (ε j)) (Finset.mem_univ i)
  calc
    (∑ i : Fin n, (ε i * c i) ^ 2) =
        ∑ i : Fin n, (c i) ^ 2 * (ε i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ ≤ ∑ i : Fin n, (c i) ^ 2 * (∑ j : Fin n, (ε j) ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hsingle i) (sq_nonneg (c i))
    _ = (∑ i : Fin n, (c i) ^ 2) * (∑ i : Fin n, (ε i) ^ 2) := by
          rw [Finset.sum_mul]

/-- An upper Gram-energy bound for arbitrary finite private columns. The private directions must be distinct but
**no** orthogonality is
assumed of the physical scalar functions. -/
theorem finite_private_column_gram_upper {n : ℕ}
    (φ ε c : Fin n → ℝ) :
    columnSquaredEnergy φ ε c ≤
      (∑ i : Fin n, (c i) ^ 2) *
        (∑ i : Fin n, ((φ i) ^ 2 + (ε i) ^ 2)) := by
  have hphysical := finite_row_cauchy_schwarz c φ
  have hprivate := private_energy_finite_upper ε c
  unfold columnSquaredEnergy
  calc
    (∑ i : Fin n, c i * φ i) ^ 2 +
        (∑ i : Fin n, (ε i * c i) ^ 2) ≤
      (∑ i : Fin n, (c i) ^ 2) * (∑ i : Fin n, (φ i) ^ 2) +
        (∑ i : Fin n, (c i) ^ 2) * (∑ i : Fin n, (ε i) ^ 2) :=
          add_le_add hphysical hprivate
    _ = (∑ i : Fin n, (c i) ^ 2) *
        (∑ i : Fin n, ((φ i) ^ 2 + (ε i) ^ 2)) := by
          rw [Finset.sum_add_distrib]
          ring

/-- When at most `D` columns are active and every column has squared
norm at most `D²`, the upper coefficient bound is exactly `D³`. -/
theorem finite_private_column_upper_budget {n : ℕ}
    (φ ε c : Fin n → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hn : (n : ℝ) ≤ D)
    (hcol : ∀ i, (φ i) ^ 2 + (ε i) ^ 2 ≤ D ^ 2) :
    columnSquaredEnergy φ ε c ≤
      D ^ 3 * (∑ i : Fin n, (c i) ^ 2) := by
  have hsize :
      (∑ i : Fin n, ((φ i) ^ 2 + (ε i) ^ 2)) ≤ D ^ 3 := by
    calc
      (∑ i : Fin n, ((φ i) ^ 2 + (ε i) ^ 2)) ≤
        ∑ _i : Fin n, D ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          exact hcol i
      _ = (n : ℝ) * D ^ 2 := by simp
      _ ≤ D ^ 3 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg D)]
  have hcoeff : 0 ≤ ∑ i : Fin n, (c i) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    exact sq_nonneg (c i)
  calc
    columnSquaredEnergy φ ε c ≤
      (∑ i : Fin n, (c i) ^ 2) *
        (∑ i : Fin n, ((φ i) ^ 2 + (ε i) ^ 2)) :=
          finite_private_column_gram_upper φ ε c
    _ ≤ (∑ i : Fin n, (c i) ^ 2) * D ^ 3 :=
          mul_le_mul_of_nonneg_left hsize hcoeff
    _ = D ^ 3 * (∑ i : Fin n, (c i) ^ 2) := by ring

/-- The exact finite real, pointwise two-sided coefficient estimate:
`D⁻²‖c‖² ≤ ‖∑ cᵢ Φᵢ‖² ≤ D³‖c‖²`. -/
theorem finite_private_column_two_sided {n : ℕ}
    (φ ε c : Fin n → ℝ) (D : ℝ)
    (hD : 0 < D) (hn : (n : ℝ) ≤ D)
    (hε : ∀ i, 1 / D ≤ ε i)
    (hcol : ∀ i, (φ i) ^ 2 + (ε i) ^ 2 ≤ D ^ 2) :
    (∑ i : Fin n, (c i / D) ^ 2) ≤ columnSquaredEnergy φ ε c ∧
      columnSquaredEnergy φ ε c ≤ D ^ 3 * (∑ i : Fin n, (c i) ^ 2) := by
  exact ⟨private_column_coercivity φ ε c D hD hε,
    finite_private_column_upper_budget φ ε c D (le_of_lt hD) hn hcol⟩

end TrilinearHilbert

/-!
# §2: scalar absorption and telescoping reductions

No analytic inequality is assumed or declared proved in this part.

## Main declarations

* Results: `absorb_estimate`, `finite_telescoping`, `decay_of_contraction`.
-/

namespace TrilinearHilbert

/-- Algebraic absorption, after the analytic estimate `C ≤ A + θ C` is known. -/
theorem absorb_estimate (A C θ : ℝ) (hθ : θ < 1)
    (h : C ≤ A + θ * C) : C ≤ A / (1 - θ) := by
  have hpos : 0 < 1 - θ := by linarith
  apply (le_div_iff₀ hpos).2
  nlinarith

/-- Finite telescoping for successive differences. -/
theorem finite_telescoping (u : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (u (n + 1) - u n)) = u N - u 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Uniform geometric decay from a scalar one-step contraction. -/
theorem decay_of_contraction (mass : ℕ → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ)
    (hstep : ∀ n, mass (n + 1) ≤ ρ * mass n) :
    ∀ n, mass n ≤ ρ ^ n * mass 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        mass (n + 1) ≤ ρ * mass n := hstep n
        _ ≤ ρ * (ρ ^ n * mass 0) := mul_le_mul_of_nonneg_left ih hρ
        _ = ρ ^ (n + 1) * mass 0 := by rw [pow_succ]; ring

end TrilinearHilbert

/-!
# Lemma 3.4: exact finite path-label energy budget

The paper needs the pointwise integral bound
  sum_v ||1_R Phi_v||² <= D³ |R|. We establish its independent pointwise finite-label inequality.

## Main declarations

* Results: `finite_path_label_energy`, `finite_path_label_error_energy`.
-/

namespace TrilinearHilbert

/-- A finite family with at most `D` active labels, each of norm at most
`D`, has total squared energy at most `D³`. -/
theorem finite_path_label_energy
    {α E : Type*} [DecidableEq α] [NormedAddCommGroup E]
    (active : Finset α) (Φ : α → E) (D : ℝ)
    (hD : 0 ≤ D)
    (hcard : (active.card : ℝ) ≤ D)
    (hbound : ∀ v ∈ active, ‖Φ v‖ ≤ D) :
    (∑ v ∈ active, ‖Φ v‖ ^ 2) ≤ D ^ 3 := by
  calc
    (∑ v ∈ active, ‖Φ v‖ ^ 2) ≤ ∑ _v ∈ active, D ^ 2 := by
      apply Finset.sum_le_sum
      intro v hv
      have hnorm : 0 ≤ ‖Φ v‖ := norm_nonneg _
      have hl := hbound v hv
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hnorm hD)]
    _ = (active.card : ℝ) * D ^ 2 := by simp
    _ ≤ D ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hcard) (sq_nonneg D)]

/-- Common squared error amplitudes factor out of the path-label budget. -/
theorem finite_path_label_error_energy
    {α E : Type*} [DecidableEq α] [NormedAddCommGroup E]
    (active : Finset α) (Φ : α → E) (D error : ℝ)
    (hD : 0 ≤ D)
    (hcard : (active.card : ℝ) ≤ D)
    (hbound : ∀ v ∈ active, ‖Φ v‖ ≤ D) :
    (∑ v ∈ active, error ^ 2 * ‖Φ v‖ ^ 2) ≤
      error ^ 2 * D ^ 3 := by
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (finite_path_label_energy active Φ D hD hcard hbound)
    (sq_nonneg error)

end TrilinearHilbert
