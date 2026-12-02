import Grassmann.BilinearForms.Fiber.Fourier.RankMaskGeometry

/-! Finite-dimensional case geometry for the two-cell high-rank mask. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean Classical

/-- The three literal rank conditions left by a distinct-factor two-cell gauge. -/
def twoCellHigh {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2)) (z w : Fin r → F2) : Prop :=
  4 ≤ Module.finrank F2 ↥(G ⊔ Submodule.span F2 {w}) ∧
    4 ≤ Module.finrank F2 ↥(B ⊔ Submodule.span F2 {z}) ∧
      5 ≤ Module.finrank F2
        ↥((W ⊔ Submodule.span F2 {z}) ⊔ Submodule.span F2 {w})

/-- Over F2, the span of one vector consists of zero and that vector. -/
theorem mem_span_singleton_f2_iff {r : ℕ} (x y : Fin r → F2) :
    x ∈ Submodule.span F2 {y} ↔ x = 0 ∨ x = y := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl (zero_smul F2 y)
    · exact Or.inr (one_smul F2 y)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- Binary membership after adjoining one vector has two possible cosets. -/
theorem mem_sup_span_singleton_f2_iff {r : ℕ}
    (W : Submodule F2 (Fin r → F2)) (z w : Fin r → F2) :
    w ∈ W ⊔ Submodule.span F2 {z} ↔ w ∈ W ∨ w + z ∈ W := by
  constructor
  · rw [Submodule.mem_sup]
    rintro ⟨u, hu, v, hv, huv⟩
    rw [mem_span_singleton_f2_iff] at hv
    rcases hv with hv0 | hvz
    · left
      have huw : u = w := by simpa [hv0] using huv
      exact huw ▸ hu
    · right
      have hz : z + z = 0 := by
        ext i
        exact f2_add_self _
      have hwu : w + z = u := by
        calc
          w + z = (u + v) + z := by rw [huv]
          _ = (u + z) + z := by rw [hvz]
          _ = u := by rw [add_assoc, hz, add_zero]
      exact hwu ▸ hu
  · rintro (hw | hwz)
    · exact Submodule.mem_sup_left hw
    · rw [Submodule.mem_sup]
      refine ⟨w + z, hwz, z, Submodule.mem_span_singleton_self z, ?_⟩
      have hz : z + z = 0 := by
        ext i
        exact f2_add_self _
      rw [add_assoc, hz, add_zero]

/-- Adjoining one vector changes finite dimension by its membership bit. -/
theorem finrank_sup_span_singleton_eq {r : ℕ}
    (W : Submodule F2 (Fin r → F2)) (z : Fin r → F2) :
    Module.finrank F2 ↥(W ⊔ Submodule.span F2 {z}) =
      if z ∈ W then Module.finrank F2 W else Module.finrank F2 W + 1 := by
  by_cases hz : z ∈ W
  · have hsup : W ⊔ Submodule.span F2 {z} = W := by
      apply sup_eq_left.mpr
      rw [Submodule.span_singleton_le_iff_mem]
      exact hz
    rw [hsup]
    simp [hz]
  · rw [Submodule.finrank_sup_span_singleton hz]
    simp [hz]

/-- In dimension three, one adjoined vector reaches dimension four exactly
when it is outside the original subspace. -/
theorem four_le_finrank_sup_span_singleton_iff {r : ℕ}
    (W : Submodule F2 (Fin r → F2)) (hW : Module.finrank F2 W = 3)
    (z : Fin r → F2) :
    4 ≤ Module.finrank F2 ↥(W ⊔ Submodule.span F2 {z}) ↔ z ∉ W := by
  rw [finrank_sup_span_singleton_eq, hW]
  by_cases hz : z ∈ W <;> simp [hz]

/-- Two vectors raise a three-space to dimension five exactly when their
quotient classes are distinct and nonzero. -/
theorem five_le_finrank_sup_two_singletons_iff {r : ℕ}
    (W : Submodule F2 (Fin r → F2)) (hW : Module.finrank F2 W = 3)
    (z w : Fin r → F2) :
    5 ≤ Module.finrank F2
        ↥((W ⊔ Submodule.span F2 {z}) ⊔ Submodule.span F2 {w}) ↔
      z ∉ W ∧ w ∉ W ∧ z + w ∉ W := by
  by_cases hz : z ∈ W
  · have hsup : W ⊔ Submodule.span F2 {z} = W := by
      apply sup_eq_left.mpr
      rw [Submodule.span_singleton_le_iff_mem]
      exact hz
    rw [hsup, finrank_sup_span_singleton_eq, hW]
    by_cases hw : w ∈ W <;> simp [hw, hz]
  · have hWz : Module.finrank F2 ↥(W ⊔ Submodule.span F2 {z}) = 4 := by
      rw [Submodule.finrank_sup_span_singleton hz, hW]
    rw [finrank_sup_span_singleton_eq, hWz]
    have hmem := mem_sup_span_singleton_f2_iff W z w
    by_cases hw : w ∈ W <;> by_cases hzw : z + w ∈ W <;>
      simp [hmem, hw, hzw, hz, add_comm]

/-- Dimension-three two-cell masks are precisely three nonzero, pairwise
distinct quotient classes. -/
theorem twoCellHigh_iff_dim_three {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2)) (hBW : B ≤ W) (hGW : G ≤ W)
    (hB : Module.finrank F2 B = 3) (hG : Module.finrank F2 G = 3)
    (hW : Module.finrank F2 W = 3) (z w : Fin r → F2) :
    twoCellHigh B G W z w ↔ z ∉ W ∧ w ∉ W ∧ z + w ∉ W := by
  have hBeq : B = W := Submodule.eq_of_le_of_finrank_eq hBW (hB.trans hW.symm)
  have hGeq : G = W := Submodule.eq_of_le_of_finrank_eq hGW (hG.trans hW.symm)
  subst B
  subst G
  rw [twoCellHigh, four_le_finrank_sup_span_singleton_iff W hW,
    four_le_finrank_sup_span_singleton_iff W hW,
    five_le_finrank_sup_two_singletons_iff W hW]
  aesop

/-- Exact signed inclusion-exclusion for the dimension-three two-cell mask. -/
theorem twoCellHighIndicator_dim_three {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2)) (hBW : B ≤ W) (hGW : G ≤ W)
    (hB : Module.finrank F2 B = 3) (hG : Module.finrank F2 G = 3)
    (hW : Module.finrank F2 W = 3) (z w : Fin r → F2) :
    (if twoCellHigh B G W z w then (1 : ℝ) else 0) =
      1 - (if z ∈ W then 1 else 0) - (if w ∈ W then 1 else 0) -
        (if z + w ∈ W then 1 else 0) +
          2 * (if z ∈ W then 1 else 0) * (if w ∈ W then 1 else 0) := by
  have high := twoCellHigh_iff_dim_three B G W hBW hGW hB hG hW z w
  by_cases hz : z ∈ W
  · by_cases hw : w ∈ W
    · have hzw : z + w ∈ W := W.add_mem hz hw
      norm_num [high, hz, hw, hzw]
    · by_cases hzw : z + w ∈ W
      · have hzz : z + z = 0 := by
          ext i
          exact f2_add_self _
        have he : z + (z + w) = w := by rw [← add_assoc, hzz, zero_add]
        have : w ∈ W := he ▸ W.add_mem hz hzw
        exact (hw this).elim
      · norm_num [high, hz, hw, hzw]
  · by_cases hw : w ∈ W
    · by_cases hzw : z + w ∈ W
      · have hww : w + w = 0 := by
          ext i
          exact f2_add_self _
        have he : w + (z + w) = z := by
          calc
            w + (z + w) = z + (w + w) := by abel
            _ = z := by rw [hww, add_zero]
        have : z ∈ W := he ▸ W.add_mem hw hzw
        exact (hz this).elim
      · norm_num [high, hz, hw, hzw]
    · by_cases hzw : z + w ∈ W <;> norm_num [high, hz, hw, hzw]

/-- If a subspace of a four-space already has dimension at least three, then
one new vector reaches dimension four unless both the arm has dimension three
and the vector lies in it. -/
theorem four_le_finrank_arm_sup_span_iff {r : ℕ}
    (B : Submodule F2 (Fin r → F2)) (hB : 3 ≤ Module.finrank F2 B)
    (z : Fin r → F2) :
    4 ≤ Module.finrank F2 ↥(B ⊔ Submodule.span F2 {z}) ↔
      ¬(Module.finrank F2 B = 3 ∧ z ∈ B) := by
  rw [finrank_sup_span_singleton_eq]
  by_cases hz : z ∈ B <;> simp [hz] <;> omega

/-- Two vectors raise a four-space to dimension five unless both vectors
already lie in that four-space. -/
theorem five_le_finrank_four_sup_two_singletons_iff {r : ℕ}
    (W : Submodule F2 (Fin r → F2)) (hW : Module.finrank F2 W = 4)
    (z w : Fin r → F2) :
    5 ≤ Module.finrank F2
        ↥((W ⊔ Submodule.span F2 {z}) ⊔ Submodule.span F2 {w}) ↔
      ¬(z ∈ W ∧ w ∈ W) := by
  by_cases hz : z ∈ W
  · have hsup : W ⊔ Submodule.span F2 {z} = W := by
      apply sup_eq_left.mpr
      rw [Submodule.span_singleton_le_iff_mem]
      exact hz
    rw [hsup, finrank_sup_span_singleton_eq, hW]
    by_cases hw : w ∈ W <;> simp [hz, hw]
  · have hWz : Module.finrank F2 ↥(W ⊔ Submodule.span F2 {z}) = 5 := by
      rw [Submodule.finrank_sup_span_singleton hz, hW]
    rw [finrank_sup_span_singleton_eq, hWz]
    by_cases hwz : w ∈ W ⊔ Submodule.span F2 {z} <;> simp [hz, hwz]

/-- In the dimension-four case, the bad set is the union of two coordinate
tubes and the finite block `W × W`. -/
theorem twoCellHigh_iff_dim_four {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2))
    (hB : 3 ≤ Module.finrank F2 B) (hG : 3 ≤ Module.finrank F2 G)
    (hW : Module.finrank F2 W = 4) (z w : Fin r → F2) :
    twoCellHigh B G W z w ↔
      ¬(Module.finrank F2 B = 3 ∧ z ∈ B) ∧
        ¬(Module.finrank F2 G = 3 ∧ w ∈ G) ∧
          ¬(z ∈ W ∧ w ∈ W) := by
  rw [twoCellHigh,
    four_le_finrank_arm_sup_span_iff G hG,
    four_le_finrank_arm_sup_span_iff B hB,
    five_le_finrank_four_sup_two_singletons_iff W hW]
  aesop

/-- Exact signed inclusion-exclusion for the dimension-four two-cell mask.
The intersections of the two coordinate tubes lie in the block, so their
pair and triple terms cancel. -/
theorem twoCellHighIndicator_dim_four {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2)) (hBW : B ≤ W) (hGW : G ≤ W)
    (hB : 3 ≤ Module.finrank F2 B) (hG : 3 ≤ Module.finrank F2 G)
    (hW : Module.finrank F2 W = 4) (z w : Fin r → F2) :
    (if twoCellHigh B G W z w then (1 : ℝ) else 0) =
      1 - (if Module.finrank F2 B = 3 ∧ z ∈ B then 1 else 0) -
          (if Module.finrank F2 G = 3 ∧ w ∈ G then 1 else 0) -
          (if z ∈ W ∧ w ∈ W then 1 else 0) +
        (if Module.finrank F2 B = 3 ∧ z ∈ B then 1 else 0) *
          (if z ∈ W ∧ w ∈ W then 1 else 0) +
        (if Module.finrank F2 G = 3 ∧ w ∈ G then 1 else 0) *
          (if z ∈ W ∧ w ∈ W then 1 else 0) := by
  have high := twoCellHigh_iff_dim_four B G W hB hG hW z w
  by_cases hb : Module.finrank F2 B = 3 ∧ z ∈ B
  · by_cases hg : Module.finrank F2 G = 3 ∧ w ∈ G
    · have hk : z ∈ W ∧ w ∈ W := ⟨hBW hb.2, hGW hg.2⟩
      norm_num [high, hb, hg, hk]
    · by_cases hk : z ∈ W ∧ w ∈ W <;> norm_num [high, hb, hg, hk]
  · by_cases hg : Module.finrank F2 G = 3 ∧ w ∈ G
    · by_cases hk : z ∈ W ∧ w ∈ W <;> norm_num [high, hb, hg, hk]
    · by_cases hk : z ∈ W ∧ w ∈ W <;> norm_num [high, hb, hg, hk]

/-- If either off-arm has dimension at most two, adjoining one gauge vector
cannot make every flattening high. -/
theorem not_twoCellHigh_of_arm_finrank_le_two {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2)) (z w : Fin r → F2)
    (hsmall : Module.finrank F2 B ≤ 2 ∨ Module.finrank F2 G ≤ 2) :
    ¬twoCellHigh B G W z w := by
  rw [twoCellHigh]
  intro high
  rcases hsmall with hB | hG
  · have hr := finrank_sup_span_singleton_eq B z
    split at hr <;> omega
  · have hr := finrank_sup_span_singleton_eq G w
    split at hr <;> omega

/-- Once the core has dimension at least five, the core rank condition is
automatic and only the two coordinate tubes remain. -/
theorem twoCellHigh_iff_dim_at_least_five {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2))
    (hB : 3 ≤ Module.finrank F2 B) (hG : 3 ≤ Module.finrank F2 G)
    (hW : 5 ≤ Module.finrank F2 W) (z w : Fin r → F2) :
    twoCellHigh B G W z w ↔
      ¬(Module.finrank F2 B = 3 ∧ z ∈ B) ∧
        ¬(Module.finrank F2 G = 3 ∧ w ∈ G) := by
  have hcore : 5 ≤ Module.finrank F2
      ↥((W ⊔ Submodule.span F2 {z}) ⊔ Submodule.span F2 {w}) := by
    exact hW.trans (Submodule.finrank_mono (le_sup_of_le_left le_sup_left))
  rw [twoCellHigh,
    four_le_finrank_arm_sup_span_iff G hG,
    four_le_finrank_arm_sup_span_iff B hB]
  aesop

/-- Exact product expansion of the two coordinate-tube complements when the
core already has dimension at least five. -/
theorem twoCellHighIndicator_dim_at_least_five {r : ℕ}
    (B G W : Submodule F2 (Fin r → F2))
    (hB : 3 ≤ Module.finrank F2 B) (hG : 3 ≤ Module.finrank F2 G)
    (hW : 5 ≤ Module.finrank F2 W) (z w : Fin r → F2) :
    (if twoCellHigh B G W z w then (1 : ℝ) else 0) =
      (1 - (if Module.finrank F2 B = 3 ∧ z ∈ B then 1 else 0)) *
        (1 - (if Module.finrank F2 G = 3 ∧ w ∈ G then 1 else 0)) := by
  have high := twoCellHigh_iff_dim_at_least_five B G W hB hG hW z w
  by_cases hb : Module.finrank F2 B = 3 ∧ z ∈ B <;>
    by_cases hg : Module.finrank F2 G = 3 ∧ w ∈ G <;>
      norm_num [high, hb, hg]

end Grassmann.BilinearForms
