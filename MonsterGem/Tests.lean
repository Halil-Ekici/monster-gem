import MonsterGem.Main

/-!
# Tests of the definitions

Nothing here is used in the main theorem. These results show that the definitions agree with the
standard notions: `homPoly` is the space of homogeneous polynomials of Mathlib, `V` has dimension
196883 and is irreducible, and the circumradius of the gem is exactly 1.
-/

open scoped InnerProductSpace
open Finset

namespace MonsterGem

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι]

/-- A polynomial in the coordinates with respect to an orthonormal basis, as a function on `V`. -/
noncomputable def toFunction (b : OrthonormalBasis ι ℝ V) : MvPolynomial ι ℝ →ₐ[ℝ] (V → ℝ) :=
  MvPolynomial.aeval fun i u => ⟪b i, u⟫_ℝ

lemma toFunction_apply (b : OrthonormalBasis ι ℝ V) (p : MvPolynomial ι ℝ) (u : V) :
    toFunction b p u = MvPolynomial.eval (fun i => ⟪b i, u⟫_ℝ) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [toFunction, Pi.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Pi.mul_apply, hp]
    simp [toFunction]

/-- `homPoly V d` consists exactly of the functions given by homogeneous polynomials of degree `d`
in the coordinates, for any orthonormal basis. -/
theorem mem_homPoly_iff (b : OrthonormalBasis ι ℝ V) (d : ℕ) (f : V → ℝ) :
    f ∈ homPoly V d ↔ ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous d ∧
      ∀ u, f u = MvPolynomial.eval (fun i => ⟪b i, u⟫_ℝ) p := by
  have h1 : linForms V =
      (MvPolynomial.homogeneousSubmodule ι ℝ 1).map (toFunction b).toLinearMap := by
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [linForms, Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      have : (fun u : V => ⟪c, u⟫_ℝ) = ∑ i, ⟪c, b i⟫_ℝ • fun u : V => ⟪b i, u⟫_ℝ := by
        funext u
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact (b.sum_inner_mul_inner c u).symm
      simp only [SetLike.mem_coe]
      rw [this]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
      simp [toFunction]
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨b i, by simp [toFunction]⟩
  rw [homPoly, h1, ← Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_pow,
    Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, fun u => toFunction_apply b p u⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, funext fun u => by rw [h u]; exact toFunction_apply b p u⟩

end

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {G : Type*} [Group G]

namespace MonsterAxes
variable {𝒢 : GriessAlgebra B G} (M : MonsterAxes 𝒢)

include M in
/-- `V` has dimension 196883. -/
theorem dim_V : Module.finrank ℝ 𝒢.V = 196883 := M.finrank_V

/-- The unit vectors `w a` add up to zero. -/
lemma sum_w_inner (u : 𝒢.V) : ∑ a, ⟪M.w a, u⟫_ℝ = 0 := by
  have b := Classical.choice M.nonempty_axes
  have h := (M.toAxisSystem b).mem_inv 1 (fun _ X _ _ => X)
    (AxisSystem.sum_mem' fun a => (M.toAxisSystem b).X_mem a)
  rw [(M.toAxisSystem b).inv1, Submodule.mem_bot] at h
  exact congrFun h u

/-- The circumradius of the gem is exactly 1. -/
theorem circumradius_gem : circumradius M.gem = 1 := by
  refine le_antisymm M.circumradius_gem_le (le_csInf ⟨1, zero_le_one, 0, ?_⟩ ?_)
  · exact convexHull_min (fun x hx => by simp [hx.1]) (convex_closedBall _ _)
  · rintro r ⟨hr, c, hc⟩
    have hex : ∃ a, ⟪M.w a, c⟫_ℝ ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have hne : (Finset.univ : Finset {a // a ∈ M.axes}).Nonempty := by
        obtain ⟨a⟩ := M.nonempty_axes
        exact ⟨a, Finset.mem_univ a⟩
      exact (Finset.sum_pos (fun a _ => hcon a) hne).ne' (M.sum_w_inner c)
    obtain ⟨a, ha⟩ := hex
    have h1 := hc (subset_convexHull ℝ _ (M.w_mem_vertices a))
    rw [mem_closedBall_iff_norm] at h1
    have h2 := norm_sub_sq_real (M.w a) c
    rw [M.norm_w a] at h2
    have h3 : (1 : ℝ) ≤ ‖M.w a - c‖ ^ 2 := by nlinarith [sq_nonneg ‖c‖]
    nlinarith [norm_nonneg (M.w a - c)]

include M in
/-- `V` is irreducible: a subspace that is mapped to itself by the group is `0` or `V`. -/
theorem irreducible (U : Submodule ℝ 𝒢.V) (hU : ∀ g, ∀ u ∈ U, 𝒢.act g u ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  -- the squared distance to `U` is an invariant quadratic form
  have hinv : ∀ g u, 𝒢.act g⁻¹ (𝒢.act g u) = u := fun g u => by
    apply Subtype.ext
    change 𝒢.rep g⁻¹ (𝒢.rep g u) = u
    have h := congrArg (fun f : B ≃ₗᵢ[ℝ] B => f u) (map_mul 𝒢.rep g⁻¹ g)
    rw [inv_mul_cancel, map_one] at h
    exact h.symm
  have hin : ∀ g x y, ⟪𝒢.act g x, 𝒢.act g y⟫_ℝ = ⟪x, y⟫_ℝ := fun g x y =>
    (𝒢.rep g).inner_map_map x y
  have hsub : ∀ g x y, 𝒢.act g (x - y) = 𝒢.act g x - 𝒢.act g y := fun g x y =>
    Subtype.ext (map_sub (𝒢.rep g) (x : B) y)
  have hproj : ∀ g u, U.starProjection (𝒢.act g u) = 𝒢.act g (U.starProjection u) := by
    intro g u
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hU g _ (Submodule.starProjection_apply_mem U u)) fun y hy => ?_
    have hy' : y = 𝒢.act g (𝒢.act g⁻¹ y) := by
      have := hinv g⁻¹ y
      rw [inv_inv] at this
      exact this.symm
    rw [← hsub, hy', hin]
    exact Submodule.starProjection_inner_eq_zero u _ (hU _ _ hy)
  have hP : (fun u : 𝒢.V => ‖U.starProjection u‖ ^ 2) ∈ 𝒢.invPoly 2 :=
    ⟨normSq_mem_homPoly (U.starProjection : 𝒢.V →ₗ[ℝ] 𝒢.V), fun g u => by
      change ‖U.starProjection (𝒢.act g u)‖ ^ 2 = ‖U.starProjection u‖ ^ 2
      rw [hproj]
      congr 1
      exact (𝒢.rep g).norm_map _⟩
  have hR : (fun u : 𝒢.V => ‖u‖ ^ 2) ∈ 𝒢.invPoly 2 :=
    ⟨by simpa using normSq_mem_homPoly (LinearMap.id : 𝒢.V →ₗ[ℝ] 𝒢.V), fun g u => by
      change ‖𝒢.act g u‖ ^ 2 = ‖u‖ ^ 2
      congr 1
      exact (𝒢.rep g).norm_map _⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hvn : ‖v‖ ^ 2 ≠ 0 := by simpa using hv0
  have h := eq_zero_of_dim_one M.inv2 hR (sub_mem hP hR) (evalAt v) hvn (by
    simp [Submodule.starProjection_eq_self_iff.2 hv])
  rw [eq_top_iff]
  intro u _
  have h1 := congrFun h u
  simp only [Pi.sub_apply, Pi.zero_apply] at h1
  have h2 := Submodule.norm_sq_eq_add_norm_sq_starProjection u U
  have h3 : ‖Uᗮ.starProjection u‖ ^ 2 = 0 := by linarith
  have h4 : Uᗮ.starProjection u = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  have h5 := Submodule.starProjection_add_starProjection_orthogonal (K := U) u
  rw [h4, add_zero] at h5
  rw [← h5]
  exact Submodule.starProjection_apply_mem U u

end MonsterAxes
end MonsterGem
