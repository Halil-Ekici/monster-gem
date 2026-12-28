import Mathlib

/-!
# Homogeneous polynomial functions

`linForms V` is the space of linear functionals on `V`, inside the algebra of all functions
`V → ℝ`, and `homPoly V d` is its `d`-th power, i.e. the span of all products of `d` linear
functionals. This is the usual space of homogeneous polynomial functions of degree `d`.
-/

open scoped InnerProductSpace
open Finset

namespace MonsterGem

section
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Linear functionals on `V` (all of them, if `V` is finite-dimensional), as a subspace of the
algebra of functions `V → ℝ`. -/
def linForms : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ (Set.range fun c : V => fun u : V => ⟪c, u⟫_ℝ)

/-- Homogeneous polynomial functions of degree `d` on `V`: the span of the products of `d`
linear functionals. -/
def homPoly (d : ℕ) : Submodule ℝ (V → ℝ) := linForms V ^ d

end

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma inner_mem_homPoly (c : V) : (fun u : V => ⟪c, u⟫_ℝ) ∈ homPoly V 1 := by
  rw [homPoly, pow_one]
  exact Submodule.subset_span ⟨c, rfl⟩

lemma mul_mem_homPoly {i j : ℕ} {f g : V → ℝ} (hf : f ∈ homPoly V i) (hg : g ∈ homPoly V j) :
    f * g ∈ homPoly V (i + j) := by
  rw [homPoly, pow_add]
  exact Submodule.mul_mem_mul hf hg

lemma normSq_mem_homPoly [FiniteDimensional ℝ V] (P : V →ₗ[ℝ] V) :
    (fun u : V => ‖P u‖ ^ 2) ∈ homPoly V 2 := by
  have h : (fun u : V => ‖P u‖ ^ 2) =
      ∑ i, (fun u : V => ⟪LinearMap.adjoint P (stdOrthonormalBasis ℝ V i), u⟫_ℝ) *
        (fun u : V => ⟪LinearMap.adjoint P (stdOrthonormalBasis ℝ V i), u⟫_ℝ) := by
    funext u
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply, LinearMap.adjoint_inner_left]
    rw [← (stdOrthonormalBasis ℝ V).sum_sq_inner_right (P u)]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  exact Submodule.sum_mem _ fun i _ =>
    mul_mem_homPoly (inner_mem_homPoly _) (inner_mem_homPoly _)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
/-- In a one-dimensional space of functions, a functional that is nonzero on one element
detects zero. -/
lemma eq_zero_of_dim_one {S : Submodule ℝ (V → ℝ)} (hS : Module.finrank ℝ S = 1)
    {f h : V → ℝ} (hf : f ∈ S) (hh : h ∈ S) (φ : (V → ℝ) →ₗ[ℝ] ℝ) (hφ : φ f ≠ 0)
    (h0 : φ h = 0) : h = 0 := by
  have hf0 : (⟨f, hf⟩ : S) ≠ 0 := by
    intro h; apply hφ
    have : f = 0 := congrArg Subtype.val h
    rw [this, map_zero]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hf0).1 hS ⟨h, hh⟩
  have hc' : c • f = h := congrArg Subtype.val hc
  rw [← hc', map_smul, smul_eq_mul] at h0
  have : c = 0 := by simpa [hφ] using h0
  rw [← hc', this, zero_smul]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
/-- In a two-dimensional space of functions, two functionals that are independent on a pair of
elements detect zero. -/
lemma eq_zero_of_dim_two {S : Submodule ℝ (V → ℝ)} (hS : Module.finrank ℝ S = 2)
    {f g h : V → ℝ} (hf : f ∈ S) (hg : g ∈ S) (hh : h ∈ S) (φ ψ : (V → ℝ) →ₗ[ℝ] ℝ)
    (hdet : φ f * ψ g - φ g * ψ f ≠ 0) (h0 : φ h = 0) (h1 : ψ h = 0) : h = 0 := by
  let b : Fin 2 → S := ![⟨f, hf⟩, ⟨g, hg⟩]
  have hli : LinearIndependent ℝ b := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : s • f + t • g = 0 := congrArg Subtype.val hst
    have e1 := congrArg φ hst'
    have e2 := congrArg ψ hst'
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1 e2
    constructor
    · have : s * (φ f * ψ g - φ g * ψ f) = 0 := by linear_combination ψ g * e1 - φ g * e2
      exact (mul_eq_zero.1 this).resolve_right hdet
    · have : t * (φ f * ψ g - φ g * ψ f) = 0 := by linear_combination φ f * e2 - ψ f * e1
      exact (mul_eq_zero.1 this).resolve_right hdet
  have : FiniteDimensional ℝ S := FiniteDimensional.of_finrank_pos (by omega)
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hS])
  have hmem : (⟨h, hh⟩ : S) ∈ Submodule.span ℝ (Set.range b) := by rw [hspan]; trivial
  have hr : Set.range b = {⟨f, hf⟩, ⟨g, hg⟩} := by
    simp [b, Matrix.range_cons, Set.pair_comm]
  rw [hr, Submodule.mem_span_pair] at hmem
  obtain ⟨s, t, hst⟩ := hmem
  have hst' : s • f + t • g = h := congrArg Subtype.val hst
  rw [← hst'] at h0 h1
  simp only [map_add, map_smul, smul_eq_mul] at h0 h1
  have hs : s = 0 := by
    have : s * (φ f * ψ g - φ g * ψ f) = 0 := by linear_combination ψ g * h0 - φ g * h1
    exact (mul_eq_zero.1 this).resolve_right hdet
  have ht : t = 0 := by
    have : t * (φ f * ψ g - φ g * ψ f) = 0 := by linear_combination φ f * h1 - ψ f * h0
    exact (mul_eq_zero.1 this).resolve_right hdet
  rw [← hst', hs, ht]; simp

/-- Evaluation at `v`. -/
def evalAt (v : V) : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
@[simp] lemma evalAt_apply (v : V) (f : V → ℝ) : evalAt v f = f v := rfl

/-- The Laplacian at `v`, computed with a five-point difference formula in each coordinate of an
orthonormal basis. The formula is exact for polynomials of degree at most five along lines, and it
is defined and linear on all functions, so no differentiability has to be discussed. -/
noncomputable def lapAt {ι : Type*} [Fintype ι] (e : ι → V) (v : V) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, (-f (v + (2 : ℝ) • e i) + 16 * f (v + (1 : ℝ) • e i) - 30 * f (v + (0 : ℝ) • e i)
    + 16 * f (v + (-1 : ℝ) • e i) - f (v + (-2 : ℝ) • e i)) / 12
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma lapAt_apply {ι : Type*} [Fintype ι] (e : ι → V) (v : V) (f : V → ℝ) :
    lapAt e v f = ∑ i, (-f (v + (2 : ℝ) • e i) + 16 * f (v + (1 : ℝ) • e i)
      - 30 * f (v + (0 : ℝ) • e i) + 16 * f (v + (-1 : ℝ) • e i)
      - f (v + (-2 : ℝ) • e i)) / 12 := rfl

end MonsterGem
