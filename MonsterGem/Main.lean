import MonsterGem.Griess
import MonsterGem.Certificate
import MonsterGem.Geometry

/-!
# The Monster gem is rounder than the cube
-/

open scoped InnerProductSpace
open Finset

namespace MonsterGem

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {G : Type*} [Group G]

namespace MonsterAxes
variable {𝒢 : GriessAlgebra B G} (M : MonsterAxes 𝒢)

lemma nonempty_axes : Nonempty {a // a ∈ M.axes} := by
  have h : 0 < Fintype.card {a // a ∈ M.axes} := by rw [M.card_A]; norm_num
  exact Fintype.card_pos_iff.1 h

lemma sum_pairType (f : PairType → ℝ) : ∑ t, f t = f .t1A + f .t2A + f .t2B + f .t3A + f .t3C
    + f .t4A + f .t4B + f .t5A + f .t6A := by
  have h : (Finset.univ : Finset PairType) = {.t1A, .t2A, .t2B, .t3A, .t3C, .t4A, .t4B, .t5A, .t6A} :=
    rfl
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- The table: number of axes, `X`, `N`, `Q`. -/
lemma mean_eq (b : {a // a ∈ M.axes}) (f : ℝ → ℝ → ℝ → ℝ) : (M.toAxisSystem b).mean f =
    1 * f 1 0 0
    + 27143910000 * f (5 / 47) 0 (21 / 47)
    + 11707448673375 * f (-(1 / 47)) 0 0
    + 2031941058560000 * f (23 / 752) (729 / 1504) (6561 / 48128)
    + 91569524834304000 * f (-(1 / 188)) (189 / 376) 0
    + 1102935324621312000 * f (1 / 94) (24 / 47) (45 / 752)
    + 1254793905192960000 * f (-(1 / 188)) (21 / 47) (21 / 3008)
    + 30434513446055706624 * f (1 / 376) (375 / 752) (375 / 12032)
    + 64353605265653760000 * f (-(1 / 752)) (729 / 1504) (849 / 48128) := by
  change ∑ t, (PairType.count t : ℝ) * f (tX t) (tN t) (tQ t) = _
  rw [sum_pairType]
  norm_num [tX, tN, tQ, PairType.ip, PairType.next, PairType.count]

/-- Every unit vector `u` has an axis with `⟪w, u⟫ > 1/443`. -/
theorem exists_axis_gt443 (u : 𝒢.V) (hu : ‖u‖ = 1) :
    ∃ a, ((1 / 443) : ℝ) < ⟪M.w a, u⟫_ℝ := by
  have b := Classical.choice M.nonempty_axes
  refine (M.toAxisSystem b).exists_axis coeffs443 (1 / 443)
    (224257172183335735880 / 1087055739)
    (5715967999936004174853206154360000 / 202859003)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u hu
  · intro X N Q hX
    rw [eval443]
    exact mul_nonneg (sub_nonneg.2 hX) (form443_nonneg _ _ _ _ _)
  · rw [M.card_A]; norm_num
  · rw [M.mean_eq]; norm_num
  · rw [M.mean_eq]; norm_num
  · rw [M.mean_eq, M.mean_eq]; norm_num [Coeffs.p3, coeffs443]
  · rw [M.mean_eq]; norm_num [Coeffs.p4, coeffs443]
  · rw [M.mean_eq]; norm_num [Coeffs.lp4, coeffs443]
  · rw [M.mean_eq, M.mean_eq]; norm_num [Coeffs.p5, coeffs443]
  · rw [M.mean_eq, M.mean_eq]; norm_num [Coeffs.lp5, coeffs443]
  · rw [M.mean_eq, M.mean_eq]; norm_num
  · rw [M.mean_eq, M.mean_eq]; norm_num
  · rw [M.mean_eq, M.card_A]; norm_num [Coeffs.p2, coeffs443]

/-- Every unit vector `u` has an axis with `⟪w, u⟫ > 1/418.27`. -/
theorem exists_axis_gt418 (u : 𝒢.V) (hu : ‖u‖ = 1) :
    ∃ a, ((100 / 41827) : ℝ) < ⟪M.w a, u⟫_ℝ := by
  have b := Classical.choice M.nonempty_axes
  refine (M.toAxisSystem b).exists_axis coeffs418 (100 / 41827)
    (166683652770505333660020 / 83237)
    (30809444810697284414286510804673480320000 / 92395843)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u hu
  · intro X N Q hX
    rw [eval418]
    exact mul_nonneg (sub_nonneg.2 hX) (form418_nonneg _ _ _ _ _)
  · rw [M.card_A]; norm_num
  · rw [M.mean_eq]; norm_num
  · rw [M.mean_eq]; norm_num
  · rw [M.mean_eq, M.mean_eq]; norm_num [Coeffs.p3, coeffs418]
  · rw [M.mean_eq]; norm_num [Coeffs.p4, coeffs418]
  · rw [M.mean_eq]; norm_num [Coeffs.lp4, coeffs418]
  · rw [M.mean_eq, M.mean_eq]; norm_num [Coeffs.p5, coeffs418]
  · rw [M.mean_eq, M.mean_eq]; norm_num [Coeffs.lp5, coeffs418]
  · rw [M.mean_eq, M.mean_eq]; norm_num
  · rw [M.mean_eq, M.mean_eq]; norm_num
  · rw [M.mean_eq, M.card_A]; norm_num [Coeffs.p2, coeffs418]

include M in
/-- `V` contains a nonzero vector. -/
lemma nontrivial_V : Nontrivial 𝒢.V :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [M.finrank_V]; norm_num)

/-! ### Checks of the statement

These rule out degenerate readings: the gem has the right number of vertices, its inradius is not
zero, and its circumradius is at most 1. -/

lemma vertices_eq : M.vertices = Set.range M.w := by
  ext x
  constructor
  · rintro ⟨hx, a, ha, c, hc, hxc⟩
    obtain ⟨hw, a', -, c', hc', hwc⟩ := M.w_mem_vertices ⟨a, ha⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    have h1 : (M.w ⟨a, ha⟩ : B) = √(48 / 47) • (𝒢.V).starProjection a := M.coe_w_eq ⟨a, ha⟩
    have h2 : (x : B) = (c / √(48 / 47)) • (M.w ⟨a, ha⟩ : B) := by
      rw [h1, smul_smul, div_mul_cancel₀ _ (by positivity), hxc]
    have h3 : ‖(x : B)‖ = c / √(48 / 47) * ‖(M.w ⟨a, ha⟩ : B)‖ := by
      rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [Submodule.norm_coe, Submodule.norm_coe, hx, hw, mul_one] at h3
    apply Subtype.ext
    rw [h2, ← h3, one_smul]
  · rintro ⟨a, rfl⟩
    exact M.w_mem_vertices a

lemma w_injective : Function.Injective M.w := by
  intro a b h
  have h1 : (M.w a : B) = M.w b := congrArg Subtype.val h
  rw [coe_w, coe_w] at h1
  have h2 := smul_right_injective B (show √(48 / 47 : ℝ) ≠ 0 by positivity) h1
  exact Subtype.ext (sub_left_injective h2)

/-- The gem has 97239461142009186000 vertices. -/
theorem ncard_vertices : M.vertices.ncard = 97239461142009186000 := by
  rw [M.vertices_eq, ← Set.image_univ, Set.ncard_image_of_injective _ M.w_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, M.card_A]

theorem circumradius_gem_le : circumradius M.gem ≤ 1 :=
  circumradius_hull_le _ fun _ hx => hx.1

theorem inradius_gem_gt : 1 / 443 < inradius M.gem := by
  have := M.nontrivial_V
  exact lt_inradius_hull M.w M.vertices M.w_mem_vertices (fun _ hx => hx.1) (by norm_num)
    M.exists_axis_gt443

/-- **Main theorem.** For the Monster gem, circumradius divided by inradius is less than 443. -/
theorem roundness_gem_lt_443 : roundness M.gem < 443 := by
  have := M.nontrivial_V
  have h := roundness_lt M.w M.vertices M.w_mem_vertices (fun _ hx => hx.1)
    (τ := 1 / 443) (by norm_num) M.exists_axis_gt443
  rwa [one_div_one_div] at h

/-- The sharper constant. -/
theorem roundness_gem_lt_418_27 : roundness M.gem < 418.27 := by
  have := M.nontrivial_V
  have h := roundness_lt M.w M.vertices M.w_mem_vertices (fun _ hx => hx.1)
    (τ := 100 / 41827) (by norm_num) M.exists_axis_gt418
  norm_num at h ⊢
  exact h

/-- **The Monster gem is rounder than the cube** of the same dimension, whose ratio is
`√196883`. -/
theorem gem_rounder_than_cube : roundness M.gem < roundness (cube 196883) := by
  rw [roundness_cube 196883 (by norm_num)]
  refine M.roundness_gem_lt_443.trans ?_
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

end MonsterAxes
end MonsterGem
