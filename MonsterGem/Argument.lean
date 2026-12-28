import MonsterGem.Core

/-!
# From a certificate to an axis

`AxisSystem.exists_axis`: if a polynomial of degree at most five that is nonnegative for
`X ≤ τ` has the right averages over the table, then every unit vector has an axis with `X > τ`.
-/

open scoped InnerProductSpace
open Finset

namespace MonsterGem
namespace AxisSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {A : Type*} [Fintype A] {T : Type*} [Fintype T] {n : ℕ} {tN tQ : ℝ}
  (S : AxisSystem V A T n tN tQ)

omit [FiniteDimensional ℝ V] in
lemma lap_R2 (v : V) : lapAt S.basis v (fun u => (‖u‖ ^ 2) ^ 2) = (4 * n + 8) * ‖v‖ ^ 2 := by
  have hvv := S.sum_mul v v
  rw [real_inner_self_eq_norm_sq] at hvv
  have line : ∀ (e : V) (s : ℝ), ‖v + s • e‖ ^ 2 = ‖v‖ ^ 2 + 2 * s * ⟪v, e⟫_ℝ + s ^ 2 * ‖e‖ ^ 2 :=
    fun e s => by simpa using normSq_line LinearMap.id (by simp) v e s
  rw [lapAt_apply]
  have key : ∀ i, (-(‖v + (2 : ℝ) • S.basis i‖ ^ 2) ^ 2 + 16 * (‖v + (1 : ℝ) • S.basis i‖ ^ 2) ^ 2
      - 30 * (‖v + (0 : ℝ) • S.basis i‖ ^ 2) ^ 2 + 16 * (‖v + (-1 : ℝ) • S.basis i‖ ^ 2) ^ 2
      - (‖v + (-2 : ℝ) • S.basis i‖ ^ 2) ^ 2) / 12 =
      8 * (⟪v, S.basis i⟫_ℝ * ⟪v, S.basis i⟫_ℝ) + 4 * ‖v‖ ^ 2 := by
    intro i
    simp only [line, S.basis.norm_eq_one]
    ring
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, ← Finset.mul_sum, hvv]
  simp
  ring

omit [FiniteDimensional ℝ V] in
lemma lap_RX3 (a : A) (v : V) : lapAt S.basis v (fun u => ‖u‖ ^ 2 * S.X a u ^ 3) =
    (2 * n + 12) * S.X a v ^ 3 + 6 * ‖v‖ ^ 2 * S.X a v := by
  have hxx := S.sum_mul (S.w a) (S.w a)
  have hvx := S.sum_mul (S.w a) v
  rw [real_inner_self_eq_norm_sq, S.norm_w, one_pow] at hxx
  have line : ∀ (e : V) (s : ℝ), ‖v + s • e‖ ^ 2 = ‖v‖ ^ 2 + 2 * s * ⟪v, e⟫_ℝ + s ^ 2 * ‖e‖ ^ 2 :=
    fun e s => by simpa using normSq_line LinearMap.id (by simp) v e s
  rw [lapAt_apply]
  have key : ∀ i, (-(‖v + (2 : ℝ) • S.basis i‖ ^ 2 * S.X a (v + (2 : ℝ) • S.basis i) ^ 3)
      + 16 * (‖v + (1 : ℝ) • S.basis i‖ ^ 2 * S.X a (v + (1 : ℝ) • S.basis i) ^ 3)
      - 30 * (‖v + (0 : ℝ) • S.basis i‖ ^ 2 * S.X a (v + (0 : ℝ) • S.basis i) ^ 3)
      + 16 * (‖v + (-1 : ℝ) • S.basis i‖ ^ 2 * S.X a (v + (-1 : ℝ) • S.basis i) ^ 3)
      - ‖v + (-2 : ℝ) • S.basis i‖ ^ 2 * S.X a (v + (-2 : ℝ) • S.basis i) ^ 3) / 12 =
      12 * S.X a v ^ 2 * (⟪S.w a, S.basis i⟫_ℝ * ⟪v, S.basis i⟫_ℝ)
      + 6 * ‖v‖ ^ 2 * S.X a v * (⟪S.w a, S.basis i⟫_ℝ * ⟪S.w a, S.basis i⟫_ℝ)
      + 2 * S.X a v ^ 3 := by
    intro i
    simp only [line, X_line, S.basis.norm_eq_one]
    ring
  rw [Finset.sum_congr rfl fun i _ => key i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hxx, hvx]
  simp
  ring

lemma X_mem (a : A) : S.X a ∈ homPoly V 1 := inner_mem_homPoly _
lemma N_mem (a : A) : S.N a ∈ homPoly V 2 := normSq_mem_homPoly _
lemma Q_mem (a : A) : S.Q a ∈ homPoly V 2 := normSq_mem_homPoly _

omit [FiniteDimensional ℝ V] in
lemma sum_mem' {d : ℕ} {f : A → V → ℝ} (h : ∀ a, f a ∈ homPoly V d) :
    (fun u => ∑ a, f a u) ∈ homPoly V d := by
  have : (fun u => ∑ a, f a u) = ∑ a, f a := by funext u; simp
  rw [this]
  exact Submodule.sum_mem _ fun a _ => h a

omit [FiniteDimensional ℝ V] in
lemma lap_sum (v : V) (f : A → V → ℝ) :
    lapAt S.basis v (fun u => ∑ a, f a u) = ∑ a, lapAt S.basis v (f a) := by
  have : (fun u => ∑ a, f a u) = ∑ a, f a := by funext u; simp
  rw [this, map_sum]

lemma R_mem : (fun u : V => ‖u‖ ^ 2) ∈ homPoly V 2 := by
  simpa using normSq_mem_homPoly (LinearMap.id : V →ₗ[ℝ] V)

lemma p2_mem (c : Coeffs) (a : A) :
    (fun u => c.p2 (S.X a u) (S.N a u) (S.Q a u)) ∈ homPoly V 2 := by
  have h : (fun u => c.p2 (S.X a u) (S.N a u) (S.Q a u)) =
      c.cXX • (S.X a * S.X a) + c.cN • S.N a + c.cQ • S.Q a := by
    funext u
    simp only [Coeffs.p2, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  rw [h]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (mul_mem_homPoly (S.X_mem a) (S.X_mem a)))
    (Submodule.smul_mem _ _ (S.N_mem a))) (Submodule.smul_mem _ _ (S.Q_mem a))

lemma X3_mem (a : A) : S.X a * S.X a * S.X a ∈ homPoly V 3 :=
  mul_mem_homPoly (mul_mem_homPoly (S.X_mem a) (S.X_mem a)) (S.X_mem a)

lemma p3_mem (c : Coeffs) (a : A) :
    (fun u => c.p3 (S.X a u) (S.N a u) (S.Q a u)) ∈ homPoly V 3 := by
  have h : (fun u => c.p3 (S.X a u) (S.N a u) (S.Q a u)) =
      c.cXXX • (S.X a * S.X a * S.X a) + c.cXN • (S.X a * S.N a) + c.cXQ • (S.X a * S.Q a) := by
    funext u
    simp only [Coeffs.p3, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  rw [h]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (S.X3_mem a))
    (Submodule.smul_mem _ _ (mul_mem_homPoly (S.X_mem a) (S.N_mem a))))
    (Submodule.smul_mem _ _ (mul_mem_homPoly (S.X_mem a) (S.Q_mem a)))

lemma p4_mem (c : Coeffs) (a : A) :
    (fun u => c.p4 (S.X a u) (S.N a u) (S.Q a u)) ∈ homPoly V 4 := by
  have h : (fun u => c.p4 (S.X a u) (S.N a u) (S.Q a u)) =
      c.cX4 • (S.X a * S.X a * S.X a * S.X a) + c.cXXN • (S.X a * S.X a * S.N a)
      + c.cXXQ • (S.X a * S.X a * S.Q a) + c.cNN • (S.N a * S.N a) + c.cNQ • (S.N a * S.Q a)
      + c.cQQ • (S.Q a * S.Q a) := by
    funext u
    simp only [Coeffs.p4, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  have hx2 := mul_mem_homPoly (S.X_mem a) (S.X_mem a)
  rw [h]
  refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_ <;>
    apply Submodule.smul_mem
  · exact mul_mem_homPoly (S.X3_mem a) (S.X_mem a)
  · exact mul_mem_homPoly hx2 (S.N_mem a)
  · exact mul_mem_homPoly hx2 (S.Q_mem a)
  · exact mul_mem_homPoly (S.N_mem a) (S.N_mem a)
  · exact mul_mem_homPoly (S.N_mem a) (S.Q_mem a)
  · exact mul_mem_homPoly (S.Q_mem a) (S.Q_mem a)

lemma p5_mem (c : Coeffs) (a : A) :
    (fun u => c.p5 (S.X a u) (S.N a u) (S.Q a u)) ∈ homPoly V 5 := by
  have h : (fun u => c.p5 (S.X a u) (S.N a u) (S.Q a u)) =
      c.cX5 • (S.X a * S.X a * S.X a * (S.X a * S.X a)) + c.cX3N • (S.X a * S.X a * S.X a * S.N a)
      + c.cX3Q • (S.X a * S.X a * S.X a * S.Q a) + c.cXNN • (S.X a * (S.N a * S.N a))
      + c.cXNQ • (S.X a * (S.N a * S.Q a)) + c.cXQQ • (S.X a * (S.Q a * S.Q a)) := by
    funext u
    simp only [Coeffs.p5, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  have hx2 := mul_mem_homPoly (S.X_mem a) (S.X_mem a)
  rw [h]
  refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_ <;>
    apply Submodule.smul_mem
  · exact mul_mem_homPoly (S.X3_mem a) hx2
  · exact mul_mem_homPoly (S.X3_mem a) (S.N_mem a)
  · exact mul_mem_homPoly (S.X3_mem a) (S.Q_mem a)
  · exact mul_mem_homPoly (S.X_mem a) (mul_mem_homPoly (S.N_mem a) (S.N_mem a))
  · exact mul_mem_homPoly (S.X_mem a) (mul_mem_homPoly (S.N_mem a) (S.Q_mem a))
  · exact mul_mem_homPoly (S.X_mem a) (mul_mem_homPoly (S.Q_mem a) (S.Q_mem a))

/-- The main step. `m` abbreviates sums over the table; `K` and `A4` are the coefficients of the
cubic invariant and of `‖u‖⁴`. -/
theorem exists_axis (c : Coeffs) (τ K A4 : ℝ)
    (hpos : ∀ X N Q : ℝ, X ≤ τ → 0 ≤ c.eval X N Q)
    (hcard : (Fintype.card A : ℝ) ≠ 0)
    (m1 : S.mean (fun X _ _ => X) = 0)
    (m3 : S.mean (fun X _ _ => X ^ 3) ≠ 0)
    (h3 : S.mean c.p3 = K * S.mean (fun X _ _ => X ^ 3))
    (h4 : S.mean c.p4 = A4)
    (h4' : S.mean (c.lp4 tN tQ) = (4 * n + 8) * A4)
    (h5 : S.mean c.p5 = -K * S.mean (fun X _ _ => X ^ 3))
    (h5' : S.mean (c.lp5 tN tQ) = -K * ((2 * n + 12) * S.mean (fun X _ _ => X ^ 3)))
    (d4 : 12 * S.mean (fun X _ _ => X ^ 2) - S.mean (fun X _ _ => X ^ 4) * (4 * n + 8) ≠ 0)
    (d5 : S.mean (fun X _ _ => X ^ 3) * (20 * S.mean (fun X _ _ => X ^ 3))
      - S.mean (fun X _ _ => X ^ 5) * ((2 * n + 12) * S.mean (fun X _ _ => X ^ 3)) ≠ 0)
    (hneg : c.c0 * Fintype.card A + S.mean c.p2 + A4 < 0)
    (u : V) (hu : ‖u‖ = 1) : ∃ a, τ < ⟪S.w a, u⟫_ℝ := by
  by_contra hcon
  push Not at hcon
  have tab : ∀ f : ℝ → ℝ → ℝ → ℝ, ∑ a, f (S.X a S.v) (S.N a S.v) (S.Q a S.v) = S.mean f :=
    fun f => S.table f
  -- the invariants
  have hR : (fun u : V => ‖u‖ ^ 2) ∈ S.Inv 2 := by
    have h := S.mem_inv 2 (fun R _ _ _ => (Fintype.card A : ℝ)⁻¹ * R)
    have e : (fun u : V => ∑ _a : A, (Fintype.card A : ℝ)⁻¹ * ‖u‖ ^ 2) = fun u => ‖u‖ ^ 2 := by
      funext u
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    simp only [e] at h
    exact h R_mem
  have hR2 : (fun u : V => (‖u‖ ^ 2) ^ 2) ∈ S.Inv 4 := by
    have h := S.mem_inv 4 (fun R _ _ _ => (Fintype.card A : ℝ)⁻¹ * R ^ 2)
    have e : (fun u : V => ∑ _a : A, (Fintype.card A : ℝ)⁻¹ * (‖u‖ ^ 2) ^ 2) =
        fun u => (‖u‖ ^ 2) ^ 2 := by
      funext u
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    simp only [e] at h
    apply h
    have h2 := mul_mem_homPoly (R_mem (V := V)) (R_mem (V := V))
    have e2 : (fun u : V => (‖u‖ ^ 2) ^ 2) = (fun u : V => ‖u‖ ^ 2) * (fun u : V => ‖u‖ ^ 2) := by
      funext u; simp only [Pi.mul_apply]; ring
    rw [e2]; exact h2
  have hM3 : (fun u : V => ∑ a, S.X a u ^ 3) ∈ S.Inv 3 := by
    refine S.mem_inv 3 (fun _ X _ _ => X ^ 3) (sum_mem' fun a => ?_)
    have e : (fun u => S.X a u ^ 3) = S.X a * S.X a * S.X a := by
      funext u; simp only [Pi.mul_apply]; ring
    rw [e]; exact S.X3_mem a
  have hM4 : (fun u : V => ∑ a, S.X a u ^ 4) ∈ S.Inv 4 := by
    refine S.mem_inv 4 (fun _ X _ _ => X ^ 4) (sum_mem' fun a => ?_)
    have e : (fun u => S.X a u ^ 4) = S.X a * S.X a * S.X a * S.X a := by
      funext u; simp only [Pi.mul_apply]; ring
    rw [e]; exact mul_mem_homPoly (S.X3_mem a) (S.X_mem a)
  have hM5 : (fun u : V => ∑ a, S.X a u ^ 5) ∈ S.Inv 5 := by
    refine S.mem_inv 5 (fun _ X _ _ => X ^ 5) (sum_mem' fun a => ?_)
    have e : (fun u => S.X a u ^ 5) = S.X a * S.X a * S.X a * (S.X a * S.X a) := by
      funext u; simp only [Pi.mul_apply]; ring
    rw [e]; exact mul_mem_homPoly (S.X3_mem a) (mul_mem_homPoly (S.X_mem a) (S.X_mem a))
  have hRM : (fun u : V => ∑ a, ‖u‖ ^ 2 * S.X a u ^ 3) ∈ S.Inv 5 := by
    refine S.mem_inv 5 (fun R X _ _ => R * X ^ 3) (sum_mem' fun a => ?_)
    have e : (fun u => ‖u‖ ^ 2 * S.X a u ^ 3) =
        (fun u : V => ‖u‖ ^ 2) * (S.X a * S.X a * S.X a) := by
      funext u; simp only [Pi.mul_apply]; ring
    rw [e]; exact mul_mem_homPoly R_mem (S.X3_mem a)
  have hF1 : (fun u : V => ∑ a, S.X a u) ∈ S.Inv 1 :=
    S.mem_inv 1 (fun _ X _ _ => X) (sum_mem' fun a => S.X_mem a)
  have hF2 : (fun u : V => ∑ a, c.p2 (S.X a u) (S.N a u) (S.Q a u)) ∈ S.Inv 2 :=
    S.mem_inv 2 (fun _ X N Q => c.p2 X N Q) (sum_mem' fun a => S.p2_mem c a)
  have hF3 : (fun u : V => ∑ a, c.p3 (S.X a u) (S.N a u) (S.Q a u)) ∈ S.Inv 3 :=
    S.mem_inv 3 (fun _ X N Q => c.p3 X N Q) (sum_mem' fun a => S.p3_mem c a)
  have hF4 : (fun u : V => ∑ a, c.p4 (S.X a u) (S.N a u) (S.Q a u)) ∈ S.Inv 4 :=
    S.mem_inv 4 (fun _ X N Q => c.p4 X N Q) (sum_mem' fun a => S.p4_mem c a)
  have hF5 : (fun u : V => ∑ a, c.p5 (S.X a u) (S.N a u) (S.Q a u)) ∈ S.Inv 5 :=
    S.mem_inv 5 (fun _ X N Q => c.p5 X N Q) (sum_mem' fun a => S.p5_mem c a)
  have hv := S.norm_v
  -- degree 1
  have E1 : ∑ a, S.X a u = 0 := by
    rw [S.inv1, Submodule.mem_bot] at hF1
    exact congrFun hF1 u
  -- degree 2
  have E2 : ∑ a, c.p2 (S.X a u) (S.N a u) (S.Q a u) = S.mean c.p2 := by
    have h := eq_zero_of_dim_one S.inv2 hR
      (sub_mem hF2 (Submodule.smul_mem _ (S.mean c.p2) hR)) (evalAt S.v)
      (by simp [hv]) (by simp [hv, tab c.p2])
    have := congrFun h u
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hu] at this
    linarith
  -- degree 3
  have E3 : ∑ a, c.p3 (S.X a u) (S.N a u) (S.Q a u) = K * ∑ a, S.X a u ^ 3 := by
    have h := eq_zero_of_dim_one S.inv3 hM3
      (sub_mem hF3 (Submodule.smul_mem _ K hM3)) (evalAt S.v)
      (by rw [evalAt_apply, tab fun X _ _ => X ^ 3]; exact m3)
      (by
        simp only [evalAt_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [tab c.p3, tab fun X _ _ => X ^ 3, h3, sub_self])
    have := congrFun h u
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
    linarith
  -- degree 4
  have L4 : lapAt S.basis S.v (fun u => ∑ a, S.X a u ^ 4) =
      12 * S.mean (fun X _ _ => X ^ 2) := by
    have := fun a => S.lap_p4 ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ a S.v
    simp only [Coeffs.p4, Coeffs.lp4, one_mul, zero_mul, add_zero] at this
    rw [S.lap_sum, Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum,
      tab fun X _ _ => X ^ 2]
  have E4 : ∑ a, c.p4 (S.X a u) (S.N a u) (S.Q a u) = A4 := by
    have h := eq_zero_of_dim_two S.inv4 hR2 hM4
      (sub_mem hF4 (Submodule.smul_mem _ A4 hR2)) (evalAt S.v) (lapAt S.basis S.v)
      (by
        rw [L4, S.lap_R2, evalAt_apply, evalAt_apply, tab fun X _ _ => X ^ 4, hv]
        simpa using d4)
      (by
        simp only [evalAt_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [tab c.p4, h4, hv]; ring)
      (by
        rw [map_sub, map_smul, S.lap_R2, S.lap_sum,
          Finset.sum_congr rfl fun a _ => S.lap_p4 c a S.v, tab (c.lp4 tN tQ), h4', hv, smul_eq_mul]
        ring)
    have := congrFun h u
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hu] at this
    linarith
  -- degree 5
  have L5 : lapAt S.basis S.v (fun u => ∑ a, S.X a u ^ 5) =
      20 * S.mean (fun X _ _ => X ^ 3) := by
    have := fun a => S.lap_p5 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩ a S.v
    simp only [Coeffs.p5, Coeffs.lp5, one_mul, zero_mul, add_zero] at this
    rw [S.lap_sum, Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum,
      tab fun X _ _ => X ^ 3]
  have LRM : lapAt S.basis S.v (fun u => ∑ a, ‖u‖ ^ 2 * S.X a u ^ 3) =
      (2 * n + 12) * S.mean (fun X _ _ => X ^ 3) := by
    rw [S.lap_sum, Finset.sum_congr rfl fun a _ => S.lap_RX3 a S.v, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, tab fun X _ _ => X ^ 3, tab fun X _ _ => X, m1]
    ring
  have VRM : evalAt S.v (fun u => ∑ a, ‖u‖ ^ 2 * S.X a u ^ 3) = S.mean (fun X _ _ => X ^ 3) := by
    rw [evalAt_apply, hv]
    simpa using tab fun X _ _ => X ^ 3
  have E5 : ∑ a, c.p5 (S.X a u) (S.N a u) (S.Q a u) = -K * ∑ a, S.X a u ^ 3 := by
    have h := eq_zero_of_dim_two S.inv5 hRM hM5
      (sub_mem hF5 (Submodule.smul_mem _ (-K) hRM)) (evalAt S.v) (lapAt S.basis S.v)
      (by
        rw [L5, LRM, VRM, evalAt_apply, tab fun X _ _ => X ^ 5]
        exact d5)
      (by
        rw [map_sub, map_smul, VRM, evalAt_apply, tab c.p5, h5, smul_eq_mul]
        ring)
      (by
        rw [map_sub, map_smul, LRM, S.lap_sum,
          Finset.sum_congr rfl fun a _ => S.lap_p5 c a S.v, tab (c.lp5 tN tQ), h5', smul_eq_mul]
        ring)
    have := congrFun h u
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hu, one_pow, one_mul]
      at this
    linarith
  -- the sum of nonnegative terms is negative
  have hsum : 0 ≤ ∑ a, c.eval (S.X a u) (S.N a u) (S.Q a u) :=
    Finset.sum_nonneg fun a _ => hpos _ _ _ (hcon a)
  simp only [Coeffs.eval, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [E1, E2, E3, E4, E5, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end AxisSystem
end MonsterGem
