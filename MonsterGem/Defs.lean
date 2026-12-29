import MonsterGem.Poly

/-!
# The statement: Griess algebra, 2A axes, the gem, and roundness

The Monster and its Griess algebra are not in Mathlib, so the facts about them that are used are
collected in the structure `MonsterAxes`. Every field is a published fact; nothing about the
roundness of the gem is assumed. The sources are listed next to the fields.
[HS] is G. Höhn, M. Seysen, *The Monster by Moments*, https://hexagonmath.org/abs/2612.04198.
There the axes are `e = 2a` with `(e, e) = 1/4`, and the form is ours divided by 16, so that
`⟪a, b⟫ = 4 (e, f)` for axes `e = 2a`, `f = 2b`.
[DMS] is F. Dalla Volta, F. Mastrogiacomo, P. Spiga, *On the strong connectivity of the 2-Engel
graphs of almost simple groups*, https://arxiv.org/abs/2304.09610, Section 5.
-/

open scoped InnerProductSpace

namespace MonsterGem

/-! ## Roundness of a set -/

section Roundness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radius of the smallest ball (with any centre) that contains `K`. -/
noncomputable def circumradius (K : Set E) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ c, K ⊆ Metric.closedBall c r}

/-- Radius of the largest ball (with any centre) contained in `K`. -/
noncomputable def inradius (K : Set E) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ c, Metric.closedBall c r ⊆ K}

/-- The number `E` of the question: circumradius divided by inradius. Smaller is rounder. -/
noncomputable def roundness (K : Set E) : ℝ := circumradius K / inradius K

/-- The cube `[-1, 1]ⁿ`. -/
def cube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, |x i| ≤ 1}

end Roundness

/-! ## The nine Norton–Sakuma types -/

/-- Types of ordered pairs of 2A axes. -/
inductive PairType
  | t1A | t2A | t2B | t3A | t3C | t4A | t4B | t5A | t6A
  deriving DecidableEq, Fintype

namespace PairType

/-- Inner product of two axes of the given type, with `(a, a) = 1`. [HS], table (18), first row
divided by 256. -/
def ip : PairType → ℚ
  | t1A => 1 | t2A => 1 / 8 | t2B => 0 | t3A => 13 / 256 | t3C => 1 / 64
  | t4A => 1 / 32 | t4B => 1 / 64 | t5A => 3 / 128 | t6A => 5 / 256

/-- Type of the pair `(b, τ_a b)` when `(a, b)` has the given type. [HS], table (18), second
row. -/
def next : PairType → PairType
  | t1A => t1A | t2A => t1A | t2B => t1A | t3A => t3A | t3C => t3C
  | t4A => t2B | t4B => t2A | t5A => t5A | t6A => t3A

/-- Number of axes that form a pair of the given type with a fixed axis: the subdegrees of the
Monster on its 2A involutions, listed in [DMS], Section 5. The number belonging to each type is
`|2.B|` divided by the order of the stabiliser of the pair: 2².²E₆(2) for 2A, 2²⁺²².Co₂ for 2B,
Fi₂₃ for 3A, Th for 3C, 2¹⁺²².McL for 4A, 2.F₄(2) for 4B, HN for 5A, 2.Fi₂₂ for 6A. -/
def count : PairType → ℕ
  | t1A => 1 | t2A => 27143910000 | t2B => 11707448673375 | t3A => 2031941058560000
  | t3C => 91569524834304000 | t4A => 1102935324621312000 | t4B => 1254793905192960000
  | t5A => 30434513446055706624 | t6A => 64353605265653760000

end PairType

/-! ## The algebra and its axes -/

/-- A real commutative (nonassociative) algebra with identity and a positive definite associating
form, with a group acting by isometric algebra automorphisms. -/
structure GriessAlgebra (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (G : Type*) [Group G] where
  /-- the product -/
  mul : B →ₗ[ℝ] B →ₗ[ℝ] B
  /-- the identity element -/
  one : B
  /-- the action of the group -/
  rep : G →* (B ≃ₗᵢ[ℝ] B)
  mul_comm : ∀ x y, mul x y = mul y x
  inner_mul : ∀ x y z, ⟪mul x y, z⟫_ℝ = ⟪x, mul y z⟫_ℝ
  one_mul : ∀ x, mul one x = x
  rep_mul : ∀ g x y, rep g (mul x y) = mul (rep g x) (rep g y)
  rep_one : ∀ g, rep g one = one

section Algebra
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] {G : Type*} [Group G]

namespace GriessAlgebra
variable (𝒢 : GriessAlgebra B G)

/-- The representation space `V`: the orthogonal complement of the identity. For the Monster it
has dimension 196883. -/
noncomputable abbrev V : Submodule ℝ B := (ℝ ∙ 𝒢.one)ᗮ

/-- The action of the group on `V`. -/
noncomputable def act (g : G) (u : 𝒢.V) : 𝒢.V :=
  ⟨𝒢.rep g u, by
    have h := u.2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h ⊢
    rw [← 𝒢.rep_one g, LinearIsometryEquiv.inner_map_map, h]⟩

/-- Homogeneous polynomial functions of degree `d` on `V` that are invariant under the group. -/
noncomputable def invPoly (d : ℕ) : Submodule ℝ (𝒢.V → ℝ) :=
  homPoly 𝒢.V d ⊓
    { carrier := {f | ∀ g u, f (𝒢.act g u) = f u}
      add_mem' := fun hf hg g u => by simp only [Pi.add_apply, hf g u, hg g u]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c f hf g u => by simp only [Pi.smul_apply, hf g u] }

/-- Eigenspace of multiplication by `a`. -/
def eig (a : B) (μ : ℝ) : Submodule ℝ B := Module.End.eigenspace (𝒢.mul a) μ

variable [FiniteDimensional ℝ B]

/-- The Miyamoto involution of `a`: `-1` on the `1/32`-eigenspace and `+1` on its orthogonal
complement. -/
noncomputable def tau (a x : B) : B := x - (2 : ℝ) • (𝒢.eig a (1 / 32)).starProjection x

end GriessAlgebra

open PairType in
/-- **The facts about the Monster that are used.** `𝒢` is the Griess algebra with the action of
the Monster `G`, scaled so that the 2A axes are idempotents of norm 1. -/
structure MonsterAxes [FiniteDimensional ℝ B] (𝒢 : GriessAlgebra B G) where
  /-- the set of 2A axes -/
  axes : Finset B
  /-- the Griess algebra has dimension 196884 -/
  finrank_B : Module.finrank ℝ B = 196884
  /-- `(1, 1) = 48` in this scaling -/
  inner_one : ⟪𝒢.one, 𝒢.one⟫_ℝ = 48
  /-- axes are idempotents -/
  idem : ∀ a ∈ axes, 𝒢.mul a a = a
  /-- axes have norm 1 -/
  norm_axis : ∀ a ∈ axes, ⟪a, a⟫_ℝ = 1
  /-- the Monster permutes the axes -/
  rep_mem : ∀ g, ∀ a ∈ axes, 𝒢.rep g a ∈ axes
  /-- [HS], Prop. 3.2: axes are primitive -/
  primitive : ∀ a ∈ axes, ∀ x, 𝒢.mul a x = x → ∃ c : ℝ, x = c • a
  /-- [HS], Prop. 3.2: the eigenvalues are `1, 0, 1/4, 1/32` -/
  spectrum : ∀ a ∈ axes, 𝒢.eig a 1 ⊔ 𝒢.eig a 0 ⊔ 𝒢.eig a (1 / 4) ⊔ 𝒢.eig a (1 / 32) = ⊤
  /-- [HS], Prop. 3.2 -/
  finrank_quarter : ∀ a ∈ axes, Module.finrank ℝ (𝒢.eig a (1 / 4)) = 4371
  /-- [HS], Prop. 3.2 -/
  finrank_thirtysecond : ∀ a ∈ axes, Module.finrank ℝ (𝒢.eig a (1 / 32)) = 96256
  /-- number of axes, `|M| / |2.B|` ([HS], (38)) -/
  card_axes : axes.card = 97239461142009186000
  /-- Norton–Sakuma: seen from a fixed axis `b`, the number of axes `a` of each type. The type is
  recognised by `(b, a)` and `(b, τ_a b)`. Types: [HS], (18). Numbers: [DMS], Section 5; see also
  [HS], (31), (35), (38). -/
  card_type : ∀ b ∈ axes, ∀ t : PairType,
    Nat.card {a : B // a ∈ axes ∧ ⟪b, a⟫_ℝ = ip t ∧ ⟪b, 𝒢.tau a b⟫_ℝ = ip (next t)} = count t
  /-- [HS], Theorem 2.1; also from the character table of the Monster -/
  inv1 : 𝒢.invPoly 1 = ⊥
  /-- [HS], Theorem 2.1; also from the character table of the Monster -/
  inv2 : Module.finrank ℝ (𝒢.invPoly 2) = 1
  /-- [HS], Theorem 2.1; also from the character table of the Monster -/
  inv3 : Module.finrank ℝ (𝒢.invPoly 3) = 1
  /-- [HS], Theorem 2.1; also from the character table of the Monster -/
  inv4 : Module.finrank ℝ (𝒢.invPoly 4) = 2
  /-- [HS], Theorem 2.1; also from the character table of the Monster -/
  inv5 : Module.finrank ℝ (𝒢.invPoly 5) = 2

variable [FiniteDimensional ℝ B] {𝒢 : GriessAlgebra B G}

/-- The unit vectors of the gem: the axes projected to `V` and scaled to length 1. -/
def MonsterAxes.vertices (M : MonsterAxes 𝒢) : Set 𝒢.V :=
  {w | ‖w‖ = 1 ∧ ∃ a ∈ M.axes, ∃ c : ℝ, 0 < c ∧ (w : B) = c • ((𝒢.V).starProjection a)}

/-- The Monster gem: the convex hull of the projected and normalised axes. -/
noncomputable def MonsterAxes.gem (M : MonsterAxes 𝒢) : Set 𝒢.V := convexHull ℝ M.vertices

end Algebra

end MonsterGem
