import MonsterGem.Poly

/-!
# The moment argument

This file contains the argument itself, for an abstract finite family of unit vectors `w a` with
two families of projections `P a`, `R a`. The facts about the Monster enter as the fields of
`AxisSystem`; `MonsterGem.Griess` derives them from the Griess algebra.
-/

open scoped InnerProductSpace
open Finset

namespace MonsterGem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- What the argument needs to know about the axes. `row` is the list of
(number of axes, `X`, `N`, `Q`) seen from the fixed axis `v`. -/
structure AxisSystem (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : Type*) [Fintype A] (T : Type*) [Fintype T] (n : ℕ) (tN tQ : ℝ) where
  w : A → V
  P : A → V →ₗ[ℝ] V
  R : A → V →ₗ[ℝ] V
  basis : OrthonormalBasis (Fin n) ℝ V
  norm_w : ∀ a, ‖w a‖ = 1
  P_inner : ∀ a x y, ⟪P a x, P a y⟫_ℝ = ⟪P a x, y⟫_ℝ
  R_inner : ∀ a x y, ⟪R a x, R a y⟫_ℝ = ⟪R a x, y⟫_ℝ
  PR : ∀ a x y, ⟪P a x, R a y⟫_ℝ = 0
  Pw : ∀ a x, ⟪P a x, w a⟫_ℝ = 0
  Rw : ∀ a x, ⟪R a x, w a⟫_ℝ = 0
  trP : ∀ a, ∑ i, ‖P a (basis i)‖ ^ 2 = tN
  trR : ∀ a, ∑ i, ‖R a (basis i)‖ ^ 2 = tQ
  /-- The invariant polynomials of each degree, and their dimensions. -/
  Inv : ℕ → Submodule ℝ (V → ℝ)
  mem_inv : ∀ (d : ℕ) (f : ℝ → ℝ → ℝ → ℝ → ℝ),
    (fun u : V => ∑ a, f (‖u‖ ^ 2) ⟪w a, u⟫_ℝ (‖P a u‖ ^ 2) (‖R a u‖ ^ 2)) ∈ homPoly V d →
    (fun u : V => ∑ a, f (‖u‖ ^ 2) ⟪w a, u⟫_ℝ (‖P a u‖ ^ 2) (‖R a u‖ ^ 2)) ∈ Inv d
  inv1 : Inv 1 = ⊥
  inv2 : Module.finrank ℝ (Inv 2) = 1
  inv3 : Module.finrank ℝ (Inv 3) = 1
  inv4 : Module.finrank ℝ (Inv 4) = 2
  inv5 : Module.finrank ℝ (Inv 5) = 2
  v : V
  norm_v : ‖v‖ = 1
  cnt : T → ℝ
  tX : T → ℝ
  tNv : T → ℝ
  tQv : T → ℝ
  table : ∀ f : ℝ → ℝ → ℝ → ℝ,
    ∑ a, f ⟪w a, v⟫_ℝ (‖P a v‖ ^ 2) (‖R a v‖ ^ 2) = ∑ t, cnt t * f (tX t) (tNv t) (tQv t)

/-- Coefficients of a polynomial of weighted degree at most five in `X` (degree 1) and
`N`, `Q` (degree 2). -/
structure Coeffs where
  (c0 cX cXX cN cQ cXXX cXN cXQ cX4 cXXN cXXQ cNN cNQ cQQ cX5 cX3N cX3Q cXNN cXNQ cXQQ : ℝ)

namespace Coeffs
variable (c : Coeffs)
def p2 (X N Q : ℝ) : ℝ := c.cXX * X ^ 2 + c.cN * N + c.cQ * Q
def p3 (X N Q : ℝ) : ℝ := c.cXXX * X ^ 3 + c.cXN * (X * N) + c.cXQ * (X * Q)
def p4 (X N Q : ℝ) : ℝ := c.cX4 * X ^ 4 + c.cXXN * (X ^ 2 * N) + c.cXXQ * (X ^ 2 * Q)
  + c.cNN * N ^ 2 + c.cNQ * (N * Q) + c.cQQ * Q ^ 2
def p5 (X N Q : ℝ) : ℝ := c.cX5 * X ^ 5 + c.cX3N * (X ^ 3 * N) + c.cX3Q * (X ^ 3 * Q)
  + c.cXNN * (X * N ^ 2) + c.cXNQ * (X * N * Q) + c.cXQQ * (X * Q ^ 2)
def eval (X N Q : ℝ) : ℝ := c.c0 + c.cX * X + c.p2 X N Q + c.p3 X N Q + c.p4 X N Q + c.p5 X N Q
/-- The Laplacian of `p4`. -/
def lp4 (tN tQ X N Q : ℝ) : ℝ := c.cX4 * (12 * X ^ 2) + c.cXXN * (2 * N + 2 * tN * X ^ 2)
  + c.cXXQ * (2 * Q + 2 * tQ * X ^ 2) + c.cNN * ((4 * tN + 8) * N)
  + c.cNQ * (2 * tN * Q + 2 * tQ * N) + c.cQQ * ((4 * tQ + 8) * Q)
/-- The Laplacian of `p5`. -/
def lp5 (tN tQ X N Q : ℝ) : ℝ := c.cX5 * (20 * X ^ 3) + c.cX3N * (6 * (X * N) + 2 * tN * X ^ 3)
  + c.cX3Q * (6 * (X * Q) + 2 * tQ * X ^ 3) + c.cXNN * ((4 * tN + 8) * (X * N))
  + c.cXNQ * (2 * tN * (X * Q) + 2 * tQ * (X * N)) + c.cXQQ * ((4 * tQ + 8) * (X * Q))
end Coeffs

namespace AxisSystem
variable {A : Type*} [Fintype A] {T : Type*} [Fintype T] {n : ℕ} {tN tQ : ℝ}
  (S : AxisSystem V A T n tN tQ)

abbrev X (a : A) (u : V) : ℝ := ⟪S.w a, u⟫_ℝ
abbrev N (a : A) (u : V) : ℝ := ‖S.P a u‖ ^ 2
abbrev Q (a : A) (u : V) : ℝ := ‖S.R a u‖ ^ 2

/-- Sum over the table. -/
def mean (f : ℝ → ℝ → ℝ → ℝ) : ℝ := ∑ t, S.cnt t * f (S.tX t) (S.tNv t) (S.tQv t)

lemma X_line (a : A) (v e : V) (s : ℝ) : S.X a (v + s • e) = S.X a v + s * S.X a e := by
  simp [X, inner_add_right, inner_smul_right]

lemma normSq_line (P : V →ₗ[ℝ] V) (hP : ∀ x y, ⟪P x, P y⟫_ℝ = ⟪P x, y⟫_ℝ) (v e : V) (s : ℝ) :
    ‖P (v + s • e)‖ ^ 2 = ‖P v‖ ^ 2 + 2 * s * ⟪P v, e⟫_ℝ + s ^ 2 * ‖P e‖ ^ 2 := by
  rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, hP, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

lemma sum_mul (x y : V) : ∑ i, ⟪x, S.basis i⟫_ℝ * ⟪y, S.basis i⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← S.basis.sum_inner_mul_inner x y]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm y]

/-- Laplacian of a degree-four combination at `v`. -/
lemma lap_p4 (c : Coeffs) (a : A) (v : V) :
    lapAt S.basis v (fun u => c.p4 (S.X a u) (S.N a u) (S.Q a u)) =
      c.lp4 tN tQ (S.X a v) (S.N a v) (S.Q a v) := by
  have hxx := S.sum_mul (S.w a) (S.w a)
  have hnn := S.sum_mul (S.P a v) (S.P a v)
  have hqq := S.sum_mul (S.R a v) (S.R a v)
  have hxn := S.sum_mul (S.P a v) (S.w a)
  have hxq := S.sum_mul (S.R a v) (S.w a)
  have hnq := S.sum_mul (S.P a v) (S.R a v)
  have hN := S.trP a
  have hQ := S.trR a
  rw [real_inner_self_eq_norm_sq] at hxx hnn hqq
  rw [S.norm_w, one_pow] at hxx
  rw [S.Pw] at hxn
  rw [S.Rw] at hxq
  rw [S.PR] at hnq
  rw [lapAt_apply]
  have key : ∀ i, (-c.p4 (S.X a (v + (2 : ℝ) • S.basis i)) (S.N a (v + (2 : ℝ) • S.basis i))
        (S.Q a (v + (2 : ℝ) • S.basis i))
      + 16 * c.p4 (S.X a (v + (1 : ℝ) • S.basis i)) (S.N a (v + (1 : ℝ) • S.basis i))
        (S.Q a (v + (1 : ℝ) • S.basis i))
      - 30 * c.p4 (S.X a (v + (0 : ℝ) • S.basis i)) (S.N a (v + (0 : ℝ) • S.basis i))
        (S.Q a (v + (0 : ℝ) • S.basis i))
      + 16 * c.p4 (S.X a (v + (-1 : ℝ) • S.basis i)) (S.N a (v + (-1 : ℝ) • S.basis i))
        (S.Q a (v + (-1 : ℝ) • S.basis i))
      - c.p4 (S.X a (v + (-2 : ℝ) • S.basis i)) (S.N a (v + (-2 : ℝ) • S.basis i))
        (S.Q a (v + (-2 : ℝ) • S.basis i))) / 12 =
      (12 * c.cX4 * S.X a v ^ 2 + 2 * c.cXXN * S.N a v + 2 * c.cXXQ * S.Q a v) *
          (⟪S.w a, S.basis i⟫_ℝ * ⟪S.w a, S.basis i⟫_ℝ)
      + (8 * c.cXXN * S.X a v) * (⟪S.P a v, S.basis i⟫_ℝ * ⟪S.w a, S.basis i⟫_ℝ)
      + (8 * c.cXXQ * S.X a v) * (⟪S.R a v, S.basis i⟫_ℝ * ⟪S.w a, S.basis i⟫_ℝ)
      + (8 * c.cNN) * (⟪S.P a v, S.basis i⟫_ℝ * ⟪S.P a v, S.basis i⟫_ℝ)
      + (8 * c.cNQ) * (⟪S.P a v, S.basis i⟫_ℝ * ⟪S.R a v, S.basis i⟫_ℝ)
      + (8 * c.cQQ) * (⟪S.R a v, S.basis i⟫_ℝ * ⟪S.R a v, S.basis i⟫_ℝ)
      + (2 * c.cXXN * S.X a v ^ 2 + 4 * c.cNN * S.N a v + 2 * c.cNQ * S.Q a v) *
          ‖S.P a (S.basis i)‖ ^ 2
      + (2 * c.cXXQ * S.X a v ^ 2 + 4 * c.cQQ * S.Q a v + 2 * c.cNQ * S.N a v) *
          ‖S.R a (S.basis i)‖ ^ 2 := by
    intro i
    simp only [X_line, N, Q, normSq_line _ (S.P_inner a), normSq_line _ (S.R_inner a), Coeffs.p4]
    ring
  rw [Finset.sum_congr rfl fun i _ => key i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hxx, hnn, hqq, hxn, hxq, hnq, hN, hQ]
  simp only [Coeffs.lp4, N, Q]
  ring

/-- Laplacian of a degree-five combination at `v`. -/
lemma lap_p5 (c : Coeffs) (a : A) (v : V) :
    lapAt S.basis v (fun u => c.p5 (S.X a u) (S.N a u) (S.Q a u)) =
      c.lp5 tN tQ (S.X a v) (S.N a v) (S.Q a v) := by
  have hxx := S.sum_mul (S.w a) (S.w a)
  have hnn := S.sum_mul (S.P a v) (S.P a v)
  have hqq := S.sum_mul (S.R a v) (S.R a v)
  have hxn := S.sum_mul (S.P a v) (S.w a)
  have hxq := S.sum_mul (S.R a v) (S.w a)
  have hnq := S.sum_mul (S.P a v) (S.R a v)
  have hN := S.trP a
  have hQ := S.trR a
  rw [real_inner_self_eq_norm_sq] at hxx hnn hqq
  rw [S.norm_w, one_pow] at hxx
  rw [S.Pw] at hxn
  rw [S.Rw] at hxq
  rw [S.PR] at hnq
  rw [lapAt_apply]
  have key : ∀ i, (-c.p5 (S.X a (v + (2 : ℝ) • S.basis i)) (S.N a (v + (2 : ℝ) • S.basis i))
        (S.Q a (v + (2 : ℝ) • S.basis i))
      + 16 * c.p5 (S.X a (v + (1 : ℝ) • S.basis i)) (S.N a (v + (1 : ℝ) • S.basis i))
        (S.Q a (v + (1 : ℝ) • S.basis i))
      - 30 * c.p5 (S.X a (v + (0 : ℝ) • S.basis i)) (S.N a (v + (0 : ℝ) • S.basis i))
        (S.Q a (v + (0 : ℝ) • S.basis i))
      + 16 * c.p5 (S.X a (v + (-1 : ℝ) • S.basis i)) (S.N a (v + (-1 : ℝ) • S.basis i))
        (S.Q a (v + (-1 : ℝ) • S.basis i))
      - c.p5 (S.X a (v + (-2 : ℝ) • S.basis i)) (S.N a (v + (-2 : ℝ) • S.basis i))
        (S.Q a (v + (-2 : ℝ) • S.basis i))) / 12 =
      (20 * c.cX5 * S.X a v ^ 3 + 6 * c.cX3N * S.X a v * S.N a v
          + 6 * c.cX3Q * S.X a v * S.Q a v) *
          (⟪S.w a, S.basis i⟫_ℝ * ⟪S.w a, S.basis i⟫_ℝ)
      + (12 * c.cX3N * S.X a v ^ 2 + 8 * c.cXNN * S.N a v + 4 * c.cXNQ * S.Q a v) *
          (⟪S.P a v, S.basis i⟫_ℝ * ⟪S.w a, S.basis i⟫_ℝ)
      + (12 * c.cX3Q * S.X a v ^ 2 + 8 * c.cXQQ * S.Q a v + 4 * c.cXNQ * S.N a v) *
          (⟪S.R a v, S.basis i⟫_ℝ * ⟪S.w a, S.basis i⟫_ℝ)
      + (8 * c.cXNN * S.X a v) * (⟪S.P a v, S.basis i⟫_ℝ * ⟪S.P a v, S.basis i⟫_ℝ)
      + (8 * c.cXNQ * S.X a v) * (⟪S.P a v, S.basis i⟫_ℝ * ⟪S.R a v, S.basis i⟫_ℝ)
      + (8 * c.cXQQ * S.X a v) * (⟪S.R a v, S.basis i⟫_ℝ * ⟪S.R a v, S.basis i⟫_ℝ)
      + (2 * c.cX3N * S.X a v ^ 3 + 4 * c.cXNN * S.X a v * S.N a v
          + 2 * c.cXNQ * S.X a v * S.Q a v) * ‖S.P a (S.basis i)‖ ^ 2
      + (2 * c.cX3Q * S.X a v ^ 3 + 4 * c.cXQQ * S.X a v * S.Q a v
          + 2 * c.cXNQ * S.X a v * S.N a v) * ‖S.R a (S.basis i)‖ ^ 2 := by
    intro i
    simp only [X_line, N, Q, normSq_line _ (S.P_inner a), normSq_line _ (S.R_inner a), Coeffs.p5]
    ring
  rw [Finset.sum_congr rfl fun i _ => key i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hxx, hnn, hqq, hxn, hxq, hnq, hN, hQ]
  simp only [Coeffs.lp5, N, Q]
  ring

end AxisSystem
end MonsterGem
