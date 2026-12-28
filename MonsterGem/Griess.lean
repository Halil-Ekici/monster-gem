import MonsterGem.Argument
import MonsterGem.Defs

/-!
# The Monster's axes form an `AxisSystem`

Here the formulas for `X`, `N`, `Q` in the table are derived from the Griess algebra.
-/

open scoped InnerProductSpace
open Finset

namespace MonsterGem

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {G : Type*} [Group G]

namespace GriessAlgebra
variable (𝒢 : GriessAlgebra B G)

omit [FiniteDimensional ℝ B] in
lemma mem_eig {a x : B} {μ : ℝ} : x ∈ 𝒢.eig a μ ↔ 𝒢.mul a x = μ • x :=
  Module.End.mem_eigenspace_iff

omit [FiniteDimensional ℝ B] in
lemma mul_symm (a x y : B) : ⟪𝒢.mul a x, y⟫_ℝ = ⟪x, 𝒢.mul a y⟫_ℝ := by
  rw [𝒢.mul_comm a x, 𝒢.inner_mul]

omit [FiniteDimensional ℝ B] in
lemma eig_orth {a x y : B} {μ ν : ℝ} (h : μ ≠ ν) (hx : x ∈ 𝒢.eig a μ) (hy : y ∈ 𝒢.eig a ν) :
    ⟪x, y⟫_ℝ = 0 := by
  have h1 := 𝒢.mul_symm a x y
  rw [𝒢.mem_eig.1 hx, 𝒢.mem_eig.1 hy, inner_smul_left, inner_smul_right] at h1
  have h2 : (μ - ν) * ⟪x, y⟫_ℝ = 0 := by
    simp only [conj_trivial] at h1
    linarith
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h)

omit [FiniteDimensional ℝ B] in
lemma eig_le_V {a : B} (ha : 𝒢.mul a a = a) {μ : ℝ} (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    𝒢.eig a μ ≤ 𝒢.V := by
  intro x hx
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h2 : ⟪a, x⟫_ℝ = 0 := 𝒢.eig_orth h1.symm (𝒢.mem_eig.2 (by rw [ha, one_smul])) hx
  have h3 := 𝒢.inner_mul 𝒢.one a x
  rw [𝒢.one_mul, h2, 𝒢.mem_eig.1 hx, inner_smul_right] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h0

/-- Orthogonal projection of `V` to a subspace of `V`, as a map `V → V`. -/
noncomputable def projV (K : Submodule ℝ B) (hK : K ≤ 𝒢.V) : 𝒢.V →ₗ[ℝ] 𝒢.V :=
  LinearMap.codRestrict 𝒢.V ((K.starProjection : B →ₗ[ℝ] B) ∘ₗ 𝒢.V.subtype)
    fun u => hK (Submodule.starProjection_apply_mem K _)

lemma coe_projV (K : Submodule ℝ B) (hK : K ≤ 𝒢.V) (u : 𝒢.V) :
    ((𝒢.projV K hK u : 𝒢.V) : B) = K.starProjection (u : B) := rfl

lemma projV_mem (K : Submodule ℝ B) (hK : K ≤ 𝒢.V) (u : 𝒢.V) :
    ((𝒢.projV K hK u : 𝒢.V) : B) ∈ K := Submodule.starProjection_apply_mem K _

lemma projV_inner (K : Submodule ℝ B) (hK : K ≤ 𝒢.V) (x y : 𝒢.V) :
    ⟪𝒢.projV K hK x, 𝒢.projV K hK y⟫_ℝ = ⟪𝒢.projV K hK x, y⟫_ℝ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_projV, coe_projV,
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem K _)]

lemma projV_trace (K : Submodule ℝ B) (hK : K ≤ 𝒢.V) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ 𝒢.V) :
    ∑ i, ‖𝒢.projV K hK (b i)‖ ^ 2 = Module.finrank ℝ K := by
  let f := stdOrthonormalBasis ℝ K
  have h1 : ∀ i, ‖𝒢.projV K hK (b i)‖ ^ 2 =
      ∑ j, ⟪b i, (⟨(f j : B), hK (f j).2⟩ : 𝒢.V)⟫_ℝ ^ 2 := by
    intro i
    have h2 : ‖𝒢.projV K hK (b i)‖ = ‖(⟨K.starProjection (b i : B),
        Submodule.starProjection_apply_mem K _⟩ : K)‖ := rfl
    rw [h2, ← f.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Submodule.coe_inner, Submodule.coe_inner]
    change ⟪(f j : B), K.starProjection (b i : B)⟫_ℝ = ⟪(b i : B), (f j : B)⟫_ℝ
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (f j).2, real_inner_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [b.sum_sq_inner_right]
  have h3 : ∀ j, ‖(⟨(f j : B), hK (f j).2⟩ : 𝒢.V)‖ = 1 := fun j => f.norm_eq_one j
  simp [h3]

omit [FiniteDimensional ℝ B] in
lemma eig_rep (g : G) (a : B) (μ : ℝ) :
    𝒢.eig (𝒢.rep g a) μ = (𝒢.eig a μ).map ((𝒢.rep g).toLinearEquiv : B →ₗ[ℝ] B) := by
  ext x
  rw [Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨(𝒢.rep g).symm x, ?_, (𝒢.rep g).apply_symm_apply x⟩
    rw [mem_eig] at hx ⊢
    apply (𝒢.rep g).injective
    rw [𝒢.rep_mul, LinearIsometryEquiv.apply_symm_apply, hx, map_smul,
      LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_eig] at hy ⊢
    change 𝒢.mul (𝒢.rep g a) (𝒢.rep g y) = μ • 𝒢.rep g y
    rw [← 𝒢.rep_mul, hy, map_smul]

lemma starProjection_rep (g : G) (a : B) (μ : ℝ) (x : B) :
    (𝒢.eig (𝒢.rep g a) μ).starProjection (𝒢.rep g x) =
      𝒢.rep g ((𝒢.eig a μ).starProjection x) := by
  have h := Submodule.starProjection_map_apply (𝒢.rep g) (𝒢.eig a μ) (𝒢.rep g x)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  rw [← h]
  congr 1
  simp only [𝒢.eig_rep g a μ]

end GriessAlgebra

namespace MonsterAxes
variable {𝒢 : GriessAlgebra B G} (M : MonsterAxes 𝒢)

include M in
lemma finrank_V : Module.finrank ℝ 𝒢.V = 196883 := by
  haveI : Fact (Module.finrank ℝ B = 196883 + 1) := ⟨M.finrank_B⟩
  refine Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 196883) (v := 𝒢.one) ?_
  intro h
  have := M.inner_one
  rw [h, inner_zero_left] at this
  norm_num at this

lemma inner_one_axis {a : B} (ha : a ∈ M.axes) : ⟪𝒢.one, a⟫_ℝ = 1 := by
  have h := 𝒢.inner_mul 𝒢.one a a
  rw [𝒢.one_mul, M.idem a ha, M.norm_axis a ha] at h
  exact h.symm

/-- The unit vector belonging to an axis. -/
noncomputable def w (a : {a // a ∈ M.axes}) : 𝒢.V :=
  √(48 / 47) • ⟨(a : B) - (1 / 48 : ℝ) • 𝒢.one, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      M.inner_one, M.inner_one_axis a.2]
    norm_num⟩

lemma coe_w (a : {a // a ∈ M.axes}) :
    (M.w a : B) = √(48 / 47) • ((a : B) - (1 / 48 : ℝ) • 𝒢.one) := rfl

lemma sqrt_sq' : √(48 / 47 : ℝ) * √(48 / 47) = 48 / 47 := Real.mul_self_sqrt (by norm_num)

lemma inner_w_w (a b : {a // a ∈ M.axes}) :
    ⟪M.w a, M.w b⟫_ℝ = (48 * ⟪(b : B), (a : B)⟫_ℝ - 1) / 47 := by
  rw [Submodule.coe_inner, coe_w, coe_w, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, M.inner_one, M.inner_one_axis b.2, real_inner_comm 𝒢.one (a : B),
    M.inner_one_axis a.2, real_inner_comm (b : B) (a : B)]
  simp only [conj_trivial]
  linear_combination (⟪(b : B), (a : B)⟫_ℝ - 1 / 48) * sqrt_sq'

lemma norm_w (a : {a // a ∈ M.axes}) : ‖M.w a‖ = 1 := by
  have h := M.inner_w_w a a
  rw [M.norm_axis a a.2, real_inner_self_eq_norm_sq] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · have := norm_nonneg (M.w a : B)
    linarith

lemma eig_le (a : {a // a ∈ M.axes}) {μ : ℝ} (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    𝒢.eig (a : B) μ ≤ 𝒢.V := 𝒢.eig_le_V (M.idem a a.2) h0 h1

/-- Projection to the `1/32`-eigenspace. -/
noncomputable def P (a : {a // a ∈ M.axes}) : 𝒢.V →ₗ[ℝ] 𝒢.V :=
  𝒢.projV (𝒢.eig (a : B) (1 / 32)) (M.eig_le a (by norm_num) (by norm_num))

/-- Projection to the `1/4`-eigenspace. -/
noncomputable def R (a : {a // a ∈ M.axes}) : 𝒢.V →ₗ[ℝ] 𝒢.V :=
  𝒢.projV (𝒢.eig (a : B) (1 / 4)) (M.eig_le a (by norm_num) (by norm_num))

lemma inner_eig_w (a : {a // a ∈ M.axes}) {μ : ℝ} (h1 : μ ≠ 1) {x : 𝒢.V}
    (hx : (x : B) ∈ 𝒢.eig (a : B) μ) : ⟪x, M.w a⟫_ℝ = 0 := by
  have h2 : ⟪(x : B), (a : B)⟫_ℝ = 0 :=
    𝒢.eig_orth h1 hx (𝒢.mem_eig.2 (by rw [M.idem a a.2, one_smul]))
  have h3 : ⟪(x : B), 𝒢.one⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left).1 x.2
  rw [Submodule.coe_inner, coe_w, inner_smul_right, inner_sub_right, inner_smul_right, h2, h3]
  simp

/-! ### The table -/

/-- The projections of an axis `b` to the eigenspaces of an axis `a`. -/
lemma axis_parts (a b : {a // a ∈ M.axes}) :
    ⟪(b : B), (a : B)⟫_ℝ = ⟪(b : B), (a : B)⟫_ℝ ^ 2
      + ‖(𝒢.eig (a : B) (1 / 4)).starProjection (b : B)‖ ^ 2 / 4
      + ‖(𝒢.eig (a : B) (1 / 32)).starProjection (b : B)‖ ^ 2 / 32 := by
  have hb : (b : B) ∈ 𝒢.eig (a : B) 1 ⊔ 𝒢.eig (a : B) 0 ⊔ 𝒢.eig (a : B) (1 / 4) ⊔
      𝒢.eig (a : B) (1 / 32) := by rw [M.spectrum a a.2]; trivial
  obtain ⟨y, hy, x32, h32, e1⟩ := Submodule.mem_sup.1 hb
  obtain ⟨z, hz, x4, h4, e2⟩ := Submodule.mem_sup.1 hy
  obtain ⟨x1, h1, x0, h0, e3⟩ := Submodule.mem_sup.1 hz
  have hbsum : (b : B) = x1 + x0 + x4 + x32 := by rw [← e1, ← e2, ← e3]
  have o10 : ⟪x1, x0⟫_ℝ = 0 := 𝒢.eig_orth (by norm_num) h1 h0
  have o14 : ⟪x1, x4⟫_ℝ = 0 := 𝒢.eig_orth (by norm_num) h1 h4
  have o132 : ⟪x1, x32⟫_ℝ = 0 := 𝒢.eig_orth (by norm_num) h1 h32
  have o04 : ⟪x0, x4⟫_ℝ = 0 := 𝒢.eig_orth (by norm_num) h0 h4
  have o032 : ⟪x0, x32⟫_ℝ = 0 := 𝒢.eig_orth (by norm_num) h0 h32
  have o432 : ⟪x4, x32⟫_ℝ = 0 := 𝒢.eig_orth (by norm_num) h4 h32
  have p4 : (𝒢.eig (a : B) (1 / 4)).starProjection (b : B) = x4 := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero h4 fun y hy => ?_
    rw [hbsum, show x1 + x0 + x4 + x32 - x4 = x1 + x0 + x32 by abel, inner_add_left,
      inner_add_left, 𝒢.eig_orth (by norm_num) h1 hy, 𝒢.eig_orth (by norm_num) h0 hy,
      𝒢.eig_orth (by norm_num) h32 hy]
    simp
  have p32 : (𝒢.eig (a : B) (1 / 32)).starProjection (b : B) = x32 := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero h32 fun y hy => ?_
    rw [hbsum, show x1 + x0 + x4 + x32 - x32 = x1 + x0 + x4 by abel, inner_add_left,
      inner_add_left, 𝒢.eig_orth (by norm_num) h1 hy, 𝒢.eig_orth (by norm_num) h0 hy,
      𝒢.eig_orth (by norm_num) h4 hy]
    simp
  have ha1 : (a : B) ∈ 𝒢.eig (a : B) 1 := 𝒢.mem_eig.2 (by rw [M.idem a a.2, one_smul])
  obtain ⟨c, hc⟩ := M.primitive a a.2 x1 (by rw [𝒢.mem_eig.1 h1, one_smul])
  have hba : ⟪(b : B), (a : B)⟫_ℝ = c := by
    rw [hbsum, inner_add_left, inner_add_left, inner_add_left,
      𝒢.eig_orth (by norm_num) h0 ha1, 𝒢.eig_orth (by norm_num) h4 ha1,
      𝒢.eig_orth (by norm_num) h32 ha1, hc, inner_smul_left, M.norm_axis a a.2]
    simp
  have hx1 : ⟪x1, x1⟫_ℝ = c ^ 2 := by
    rw [hc, inner_smul_left, inner_smul_right, M.norm_axis a a.2]
    simp only [conj_trivial]; ring
  have hmul : 𝒢.mul (a : B) (b : B) = x1 + (1 / 4 : ℝ) • x4 + (1 / 32 : ℝ) • x32 := by
    rw [hbsum, map_add, map_add, map_add, 𝒢.mem_eig.1 h1, 𝒢.mem_eig.1 h0, 𝒢.mem_eig.1 h4,
      𝒢.mem_eig.1 h32]
    simp
  have key : ⟪𝒢.mul (a : B) (b : B), (b : B)⟫_ℝ = ⟪(b : B), (a : B)⟫_ℝ := by
    rw [𝒢.inner_mul, M.idem b b.2, real_inner_comm]
  rw [hmul] at key
  rw [p4, p32, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← key]
  have key2 : ⟪x1 + (1 / 4 : ℝ) • x4 + (1 / 32 : ℝ) • x32, (b : B)⟫_ℝ =
      c ^ 2 + ⟪x4, x4⟫_ℝ / 4 + ⟪x32, x32⟫_ℝ / 32 := by
    rw [hbsum]
    simp only [inner_add_left, inner_add_right, inner_smul_left, conj_trivial, hx1, o10, o14,
      o132, o432, real_inner_comm x0 x4, real_inner_comm x1 x4, real_inner_comm x1 x32,
      real_inner_comm x0 x32, real_inner_comm x4 x32, o04, o032]
    ring
  rw [key2]
  rw [key, hba] at key2
  linear_combination (c + (c ^ 2 + ⟪x4, x4⟫_ℝ / 4 + ⟪x32, x32⟫_ℝ / 32)) * key2

lemma inner_tau (a b : {a // a ∈ M.axes}) :
    ⟪(b : B), 𝒢.tau (a : B) (b : B)⟫_ℝ =
      1 - 2 * ‖(𝒢.eig (a : B) (1 / 32)).starProjection (b : B)‖ ^ 2 := by
  have h : ⟪(b : B), (𝒢.eig (a : B) (1 / 32)).starProjection (b : B)⟫_ℝ =
      ‖(𝒢.eig (a : B) (1 / 32)).starProjection (b : B)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  rw [GriessAlgebra.tau, inner_sub_right, inner_smul_right, h, M.norm_axis b b.2]

lemma proj_w_sq (a b : {a // a ∈ M.axes}) {μ : ℝ} (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    ‖𝒢.projV (𝒢.eig (a : B) μ) (M.eig_le a h0 h1) (M.w b)‖ ^ 2 =
      48 / 47 * ‖(𝒢.eig (a : B) μ).starProjection (b : B)‖ ^ 2 := by
  have hone : (𝒢.eig (a : B) μ).starProjection 𝒢.one = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro x hx
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).1 (M.eig_le a h0 h1 hx)
  have h : ((𝒢.projV (𝒢.eig (a : B) μ) (M.eig_le a h0 h1) (M.w b) : 𝒢.V) : B) =
      √(48 / 47) • (𝒢.eig (a : B) μ).starProjection (b : B) := by
    rw [𝒢.coe_projV, coe_w, map_smul, map_sub, map_smul, hone, smul_zero, sub_zero]
  rw [← Submodule.norm_coe, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num)]

/-- The entries of the table in terms of `p = (b, a)` and `p' = (b, τ_a b)`. -/
lemma table_entry (a b : {a // a ∈ M.axes}) {p p' : ℝ} (hp : ⟪(b : B), (a : B)⟫_ℝ = p)
    (hp' : ⟪(b : B), 𝒢.tau (a : B) (b : B)⟫_ℝ = p') :
    ⟪M.w a, M.w b⟫_ℝ = (48 * p - 1) / 47 ∧ ‖M.P a (M.w b)‖ ^ 2 = 48 / 47 * ((1 - p') / 2) ∧
      ‖M.R a (M.w b)‖ ^ 2 = 48 / 47 * (4 * (p - p ^ 2 - (1 - p') / 64)) := by
  have h1 := M.axis_parts a b
  have h2 := M.inner_tau a b
  rw [hp] at h1
  rw [hp'] at h2
  refine ⟨by rw [M.inner_w_w, hp], ?_, ?_⟩
  · rw [P, M.proj_w_sq a b (by norm_num) (by norm_num)]; linear_combination (24 / 47) * h2
  · rw [R, M.proj_w_sq a b (by norm_num) (by norm_num)]; linear_combination (-192 / 47) * h1 - (3 / 47) * h2

/-! ### Counting -/

noncomputable instance : DecidableEq {a // a ∈ M.axes} := Classical.decEq _

open Classical in
/-- The axes `a` for which `(b, a)` has type `t`. -/
noncomputable def fib (b : {a // a ∈ M.axes}) (t : PairType) : Finset {a // a ∈ M.axes} :=
  Finset.univ.filter fun a => ⟪(b : B), (a : B)⟫_ℝ = (PairType.ip t : ℝ) ∧
    ⟪(b : B), 𝒢.tau (a : B) (b : B)⟫_ℝ = (PairType.ip (PairType.next t) : ℝ)

lemma mem_fib {b a : {a // a ∈ M.axes}} {t : PairType} : a ∈ M.fib b t ↔
    ⟪(b : B), (a : B)⟫_ℝ = (PairType.ip t : ℝ) ∧
    ⟪(b : B), 𝒢.tau (a : B) (b : B)⟫_ℝ = (PairType.ip (PairType.next t) : ℝ) := by
  simp [fib]

lemma card_fib (b : {a // a ∈ M.axes}) (t : PairType) : (M.fib b t).card = PairType.count t := by
  rw [← M.card_type b b.2 t, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun a => ⟨a.1.1, a.1.2, (M.mem_fib.1 a.2).1, (M.mem_fib.1 a.2).2⟩
      invFun := fun a => ⟨⟨a.1, a.2.1⟩, M.mem_fib.2 a.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma type_ext {s t : PairType} (h : PairType.ip s = PairType.ip t)
    (h' : PairType.ip s.next = PairType.ip t.next) : s = t := by
  cases s <;> cases t <;> first
    | rfl
    | (exfalso; revert h h'; norm_num [PairType.ip, PairType.next])

lemma fib_disjoint (b : {a // a ∈ M.axes}) :
    ((Finset.univ : Finset PairType) : Set PairType).PairwiseDisjoint (M.fib b) := by
  intro s _ t _ hst
  rw [Function.onFun, Finset.disjoint_left]
  intro a hs ht
  rw [mem_fib] at hs ht
  apply hst
  refine type_ext ?_ ?_
  · exact_mod_cast hs.1.symm.trans ht.1
  · exact_mod_cast hs.2.symm.trans ht.2

lemma sum_count : ∑ t, PairType.count t = 97239461142009186000 := by decide

lemma card_A : Fintype.card {a // a ∈ M.axes} = 97239461142009186000 := by
  rw [Fintype.card_coe, M.card_axes]

lemma fib_cover (b : {a // a ∈ M.axes}) :
    (Finset.univ : Finset PairType).biUnion (M.fib b) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion fun s hs t ht hst => M.fib_disjoint b hs ht hst, M.card_A,
    ← sum_count]
  exact Finset.sum_congr rfl fun t _ => M.card_fib b t

/-- `X`, `N`, `Q` for each type. -/
noncomputable def tX (t : PairType) : ℝ := (48 * PairType.ip t - 1) / 47
noncomputable def tN (t : PairType) : ℝ := 48 / 47 * ((1 - PairType.ip t.next) / 2)
noncomputable def tQ (t : PairType) : ℝ :=
  48 / 47 * (4 * (PairType.ip t - PairType.ip t ^ 2 - (1 - PairType.ip t.next) / 64))

lemma sum_table (b : {a // a ∈ M.axes}) (f : ℝ → ℝ → ℝ → ℝ) :
    ∑ a, f ⟪M.w a, M.w b⟫_ℝ (‖M.P a (M.w b)‖ ^ 2) (‖M.R a (M.w b)‖ ^ 2) =
      ∑ t, (PairType.count t : ℝ) * f (tX t) (tN t) (tQ t) := by
  rw [← M.fib_cover b, Finset.sum_biUnion (M.fib_disjoint b)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← M.card_fib b t, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨h1, h2⟩ := M.mem_fib.1 ha
  obtain ⟨e1, e2, e3⟩ := M.table_entry a b h1 h2
  rw [e1, e2, e3, tX, tN, tQ]

/-! ### Symmetry -/

/-- The permutation of the axes given by a group element. -/
noncomputable def perm (g : G) : Equiv.Perm {a // a ∈ M.axes} :=
  Equiv.ofBijective (fun a => ⟨𝒢.rep g a, M.rep_mem g a a.2⟩)
    (Finite.injective_iff_bijective.1 fun _ _ h => Subtype.ext
      ((𝒢.rep g).injective (congrArg Subtype.val h)))

lemma coe_perm (g : G) (a : {a // a ∈ M.axes}) : (M.perm g a : B) = 𝒢.rep g a := rfl

lemma w_perm (g : G) (a : {a // a ∈ M.axes}) (u : 𝒢.V) :
    ⟪M.w (M.perm g a), 𝒢.act g u⟫_ℝ = ⟪M.w a, u⟫_ℝ := by
  have h : (M.w (M.perm g a) : B) = 𝒢.rep g (M.w a) := by
    rw [coe_w, coe_w, coe_perm, map_smul, map_sub, map_smul, 𝒢.rep_one]
  rw [Submodule.coe_inner, Submodule.coe_inner, h]
  exact (𝒢.rep g).inner_map_map _ _

lemma proj_perm (g : G) (a : {a // a ∈ M.axes}) (u : 𝒢.V) {μ : ℝ} (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    ‖𝒢.projV (𝒢.eig (M.perm g a : B) μ) (M.eig_le _ h0 h1) (𝒢.act g u)‖ =
      ‖𝒢.projV (𝒢.eig (a : B) μ) (M.eig_le a h0 h1) u‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, 𝒢.coe_projV, 𝒢.coe_projV]
  change ‖(𝒢.eig (𝒢.rep g a) μ).starProjection (𝒢.rep g u)‖ = _
  rw [𝒢.starProjection_rep, LinearIsometryEquiv.norm_map]

lemma invariant_sum (f : ℝ → ℝ → ℝ → ℝ → ℝ) (g : G) (u : 𝒢.V) :
    ∑ a, f (‖𝒢.act g u‖ ^ 2) ⟪M.w a, 𝒢.act g u⟫_ℝ (‖M.P a (𝒢.act g u)‖ ^ 2)
      (‖M.R a (𝒢.act g u)‖ ^ 2) =
    ∑ a, f (‖u‖ ^ 2) ⟪M.w a, u⟫_ℝ (‖M.P a u‖ ^ 2) (‖M.R a u‖ ^ 2) := by
  rw [← Equiv.sum_comp (M.perm g)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hn : ‖𝒢.act g u‖ = ‖u‖ := (𝒢.rep g).norm_map u
  have e1 : ‖M.P (M.perm g a) (𝒢.act g u)‖ = ‖M.P a u‖ :=
    M.proj_perm g a u (by norm_num) (by norm_num)
  have e2 : ‖M.R (M.perm g a) (𝒢.act g u)‖ = ‖M.R a u‖ :=
    M.proj_perm g a u (by norm_num) (by norm_num)
  rw [M.w_perm, hn, e1, e2]

/-! ### The axis system -/

/-- An orthonormal basis of `V`. -/
noncomputable def basisV : OrthonormalBasis (Fin 196883) ℝ 𝒢.V :=
  (stdOrthonormalBasis ℝ 𝒢.V).reindex (finCongr M.finrank_V)

/-- The Monster's axes, seen from the axis `b`. -/
noncomputable def toAxisSystem (b : {a // a ∈ M.axes}) :
    AxisSystem 𝒢.V {a // a ∈ M.axes} PairType 196883 96256 4371 where
  w := M.w
  P := M.P
  R := M.R
  basis := M.basisV
  norm_w := M.norm_w
  P_inner _ x y := 𝒢.projV_inner _ _ x y
  R_inner _ x y := 𝒢.projV_inner _ _ x y
  PR a x y := 𝒢.eig_orth (a := (a : B)) (μ := 1 / 32) (ν := 1 / 4) (by norm_num)
    (𝒢.projV_mem _ (M.eig_le a (by norm_num) (by norm_num)) x)
    (𝒢.projV_mem _ (M.eig_le a (by norm_num) (by norm_num)) y)
  Pw a x := M.inner_eig_w a (μ := 1 / 32) (by norm_num)
    (𝒢.projV_mem _ (M.eig_le a (by norm_num) (by norm_num)) x)
  Rw a x := M.inner_eig_w a (μ := 1 / 4) (by norm_num)
    (𝒢.projV_mem _ (M.eig_le a (by norm_num) (by norm_num)) x)
  trP a := by
    rw [show (96256 : ℝ) = ((96256 : ℕ) : ℝ) by norm_num, ← M.finrank_thirtysecond a a.2]
    exact 𝒢.projV_trace _ _ M.basisV
  trR a := by
    rw [show (4371 : ℝ) = ((4371 : ℕ) : ℝ) by norm_num, ← M.finrank_quarter a a.2]
    exact 𝒢.projV_trace _ _ M.basisV
  Inv := 𝒢.invPoly
  mem_inv _ f h := ⟨h, fun g u => M.invariant_sum f g u⟩
  inv1 := M.inv1
  inv2 := M.inv2
  inv3 := M.inv3
  inv4 := M.inv4
  inv5 := M.inv5
  v := M.w b
  norm_v := M.norm_w b
  cnt t := PairType.count t
  tX := tX
  tNv := tN
  tQv := tQ
  table := M.sum_table b

lemma coe_w_eq (a : {a // a ∈ M.axes}) :
    (M.w a : B) = √(48 / 47) • (𝒢.V).starProjection (a : B) := by
  rw [coe_w]
  congr 1
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy => ?_
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      M.inner_one, M.inner_one_axis a.2]
    norm_num
  · rw [sub_sub_cancel, inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy]
    simp

/-- The unit vectors `w a` are vertices of the gem. -/
lemma w_mem_vertices (a : {a // a ∈ M.axes}) : M.w a ∈ M.vertices :=
  ⟨M.norm_w a, a, a.2, √(48 / 47), by positivity, M.coe_w_eq a⟩

end MonsterAxes
end MonsterGem
