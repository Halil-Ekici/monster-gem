import MonsterGem.Defs

/-!
# From "every direction has an axis" to the ratio of radii, and the cube
-/

open scoped InnerProductSpace
open Metric

namespace MonsterGem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If every unit vector `u` has a `w a` with `⟪w a, u⟫ > τ`, then the convex hull contains a ball
of radius larger than `τ` around the origin. -/
lemma exists_ball_subset_hull [FiniteDimensional ℝ E] [Nontrivial E] {A : Type*} [Fintype A]
    (w : A → E) (τ : ℝ) (h : ∀ u : E, ‖u‖ = 1 → ∃ a, τ < ⟪w a, u⟫_ℝ) :
    ∃ ρ, τ < ρ ∧ closedBall (0 : E) ρ ⊆ convexHull ℝ (Set.range w) := by
  obtain ⟨u₁, hu₁⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have hA : (Finset.univ : Finset A).Nonempty := by
    obtain ⟨a, _⟩ := h u₁ hu₁
    exact ⟨a, Finset.mem_univ a⟩
  let H : E → ℝ := fun u => Finset.univ.sup' hA fun a => ⟪w a, u⟫_ℝ
  have hH : Continuous H :=
    Continuous.finset_sup'_apply hA fun a _ => continuous_const.inner continuous_id
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    ⟨u₁, by simpa using hu₁⟩ hH.continuousOn
  have hu₀' : ‖u₀‖ = 1 := by simpa using hu₀
  refine ⟨H u₀, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h u₀ hu₀'
    exact lt_of_lt_of_le ha (Finset.le_sup' (fun a => ⟪w a, u₀⟫_ℝ) (Finset.mem_univ a))
  · intro x hx
    by_contra hxK
    have hcl : IsClosed (convexHull ℝ (Set.range w)) :=
      (Set.finite_range w).isClosed_convexHull ℝ
    obtain ⟨f, s, hf, hs⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hxK
    obtain ⟨z, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    simp only [InnerProductSpace.toDual_apply_apply] at hf hs
    have hz : z ≠ 0 := by
      rintro rfl
      obtain ⟨a, _⟩ := h u₁ hu₁
      have := hf (w a) (subset_convexHull ℝ _ ⟨a, rfl⟩)
      simp only [inner_zero_left] at this hs
      linarith
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hu : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz'.ne']
    have hle : H u₀ ≤ H ((‖z‖⁻¹ : ℝ) • z) := hmin (by simpa using hu)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' hA fun a => ⟪w a, (‖z‖⁻¹ : ℝ) • z⟫_ℝ
    have ha' : H ((‖z‖⁻¹ : ℝ) • z) = ⟪w a, (‖z‖⁻¹ : ℝ) • z⟫_ℝ := ha
    have h1 := hf (w a) (subset_convexHull ℝ _ ⟨a, rfl⟩)
    have h2 : ⟪z, x⟫_ℝ ≤ ‖z‖ * H u₀ := (real_inner_le_norm z x).trans
      (mul_le_mul_of_nonneg_left (by simpa using hx) hz'.le)
    have h3 : ‖z‖ * H ((‖z‖⁻¹ : ℝ) • z) = ⟪z, w a⟫_ℝ := by
      rw [ha', inner_smul_right, real_inner_comm, ← mul_assoc, mul_inv_cancel₀ hz'.ne', one_mul]
    have h4 := mul_le_mul_of_nonneg_left hle hz'.le
    linarith

/-- A ball inside a ball of radius 1 around the origin has radius at most 1. -/
lemma radius_le_one [Nontrivial E] {c : E} {r : ℝ} (hr : 0 ≤ r)
    (h : closedBall c r ⊆ closedBall (0 : E) 1) : r ≤ 1 := by
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have h1 : c + r • e ∈ closedBall (0 : E) 1 := h (by simp [norm_smul, he, abs_of_nonneg hr])
  have h2 : c - r • e ∈ closedBall (0 : E) 1 := h (by simp [norm_smul, he, abs_of_nonneg hr])
  rw [mem_closedBall_zero_iff] at h1 h2
  have h3 : ‖(c + r • e) - (c - r • e)‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have h4 : (c + r • e) - (c - r • e) = (2 * r) • e := by module
  rw [h4, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h3
  linarith

/-- The hull of a set of unit vectors has circumradius at most 1. -/
lemma circumradius_hull_le (K : Set E) (hK : ∀ x ∈ K, ‖x‖ = 1) :
    circumradius (convexHull ℝ K) ≤ 1 :=
  csInf_le ⟨0, fun _ hr => hr.1⟩ ⟨zero_le_one, 0,
    convexHull_min (fun x hx => by simp [hK x hx]) (convex_closedBall _ _)⟩

/-- The hull of unit vectors that reach further than `τ` in every direction has inradius larger
than `τ`. -/
lemma lt_inradius_hull [FiniteDimensional ℝ E] [Nontrivial E] {A : Type*} [Fintype A]
    (w : A → E) (K : Set E) (hwK : ∀ a, w a ∈ K) (hK : ∀ x ∈ K, ‖x‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ a, τ < ⟪w a, u⟫_ℝ) : τ < inradius (convexHull ℝ K) := by
  obtain ⟨ρ, hρ, hball⟩ := exists_ball_subset_hull w τ h
  have hsub : convexHull ℝ K ⊆ closedBall (0 : E) 1 :=
    convexHull_min (fun x hx => by simp [hK x hx]) (convex_closedBall _ _)
  refine hρ.trans_le (le_csSup ⟨1, ?_⟩ ⟨(hτ.trans hρ).le, 0, hball.trans (convexHull_mono ?_)⟩)
  · rintro r ⟨hr0, c, hc⟩
    exact radius_le_one hr0 (hc.trans hsub)
  · rintro _ ⟨a, rfl⟩
    exact hwK a

/-- The ratio of radii is below `1 / τ` for the hull of unit vectors that reach further than `τ` in
every direction. -/
lemma roundness_lt [FiniteDimensional ℝ E] [Nontrivial E] {A : Type*} [Fintype A]
    (w : A → E) (K : Set E) (hwK : ∀ a, w a ∈ K) (hK : ∀ x ∈ K, ‖x‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ a, τ < ⟪w a, u⟫_ℝ) : roundness (convexHull ℝ K) < 1 / τ := by
  have hr := lt_inradius_hull w K hwK hK hτ h
  calc roundness (convexHull ℝ K) ≤ 1 / inradius (convexHull ℝ K) :=
        div_le_div_of_nonneg_right (circumradius_hull_le K hK) (hτ.trans hr).le
    _ < 1 / τ := one_div_lt_one_div_of_lt hτ hr

/-- The cube has ratio `√n`. -/
theorem roundness_cube (n : ℕ) (hn : 0 < n) : roundness (cube n) = √n := by
  have hR : circumradius (cube n) = √n := by
    apply le_antisymm
    · refine csInf_le ⟨0, fun r hr => hr.1⟩ ⟨Real.sqrt_nonneg _, 0, fun x hx => ?_⟩
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            exact pow_le_one₀ (abs_nonneg _) (hx i)
        _ = n := by simp
    · refine le_csInf ⟨√n, Real.sqrt_nonneg _, 0, fun x hx => ?_⟩ ?_
      · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
        apply Real.sqrt_le_sqrt
        calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              rw [Real.norm_eq_abs]
              exact pow_le_one₀ (abs_nonneg _) (hx i)
          _ = n := by simp
      · rintro r ⟨_, c, hc⟩
        let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => if 0 ≤ c i then -1 else 1
        have hx : x ∈ cube n := fun i => by
          change |if 0 ≤ c i then (-1 : ℝ) else 1| ≤ 1
          split_ifs <;> simp
        have h1 := hc hx
        rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq] at h1
        refine le_trans (Real.sqrt_le_sqrt ?_) h1
        calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
          _ ≤ ∑ i, ‖(x - c) i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs, sq_abs]
            change (1 : ℝ) ≤ ((if 0 ≤ c i then (-1 : ℝ) else 1) - c i) ^ 2
            split_ifs with h0
            · nlinarith
            · nlinarith [not_le.1 h0]
  have hr : inradius (cube n) = 1 := by
    have hub : ∀ r ∈ {r : ℝ | 0 ≤ r ∧ ∃ c, closedBall c r ⊆ cube n}, r ≤ 1 := by
      rintro r ⟨hr0, c, hc⟩
      let i : Fin n := ⟨0, hn⟩
      let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
      have he : ‖e‖ = 1 := by simp [e]
      have h1 := hc (show c + r • e ∈ closedBall c r by simp [norm_smul, he, abs_of_nonneg hr0]) i
      have h2 := hc (show c - r • e ∈ closedBall c r by simp [norm_smul, he, abs_of_nonneg hr0]) i
      have hei : e i = 1 := by simp [e]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hei, mul_one]
        at h1 h2
      have := (abs_le.1 h1).2
      have := (abs_le.1 h2).1
      linarith
    have hmem : (1 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ∃ c, closedBall c r ⊆ cube n} := by
      refine ⟨zero_le_one, 0, fun x hx i => ?_⟩
      rw [mem_closedBall_zero_iff] at hx
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans hx
    exact le_antisymm (csSup_le ⟨1, hmem⟩ hub) (le_csSup ⟨1, hub⟩ hmem)
  rw [roundness, hR, hr, div_one]

end MonsterGem
