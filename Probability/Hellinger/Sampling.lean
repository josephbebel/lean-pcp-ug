import Probability.Hellinger.Pushforward

/-!
# Hellinger collision and paired sampling

Scalar inequalities relating Hellinger overlap to paired sampling: if each of `N` independent
sample pairs collides with probability `K`, at least one collides with probability
`1 - (1 - K)^N`. Since `H(μ, ν)² ≤ |C| K` for the collision mass `K` of `μ` and `ν`, an overlap
larger than `α` forces `K ≥ α² / |C|`, and so `H(μ, ν) ≤ α + (1 - (1 - K)^N)` whenever
`(1 - α² / |C|)^N ≤ α` (`hellingerOverlap_le_alpha_add_pairedHitProb_collisionMass`).
-/

open scoped BigOperators

noncomputable section

namespace Probability
namespace Hellinger

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The probability `1 - (1 - K)^N` that at least one of `N` independent sample pairs collides,
when each pair collides with probability `K`. -/
def pairedHitProb (N : ℕ) (K : ℝ) : ℝ :=
  1 - (1 - K) ^ N

omit [Fintype C] [DecidableEq C] in
/-- `0 ≤ pairedHitProb N K` for `0 ≤ K ≤ 1`. -/
theorem pairedHitProb_nonneg {N : ℕ} {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) :
    0 ≤ pairedHitProb N K := by
  unfold pairedHitProb
  have hbase0 : 0 ≤ 1 - K := by linarith
  have hbase1 : 1 - K ≤ 1 := by linarith
  have hpow : (1 - K) ^ N ≤ (1 : ℝ) ^ N :=
    pow_le_pow_left₀ hbase0 hbase1 N
  simp at hpow
  linarith

omit [Fintype C] [DecidableEq C] in
/-- `pairedHitProb N K ≤ 1` for `K ≤ 1`. -/
theorem pairedHitProb_le_one {N : ℕ} {K : ℝ} (hK1 : K ≤ 1) :
    pairedHitProb N K ≤ 1 := by
  unfold pairedHitProb
  have hbase0 : 0 ≤ 1 - K := by linarith
  have hpow0 : 0 ≤ (1 - K) ^ N := pow_nonneg hbase0 N
  linarith

omit [Fintype C] [DecidableEq C] in
/--
If `q ≤ K ≤ 1` and `(1 - q)^N ≤ α`, then `1 - α ≤ pairedHitProb N K`.
-/
theorem pairedHitProb_ge_one_sub_alpha_of_floor
    {N : ℕ} {K q α : ℝ} (hqK : q ≤ K) (hK1 : K ≤ 1)
    (hpow : (1 - q) ^ N ≤ α) :
    1 - α ≤ pairedHitProb N K := by
  unfold pairedHitProb
  have hbase0 : 0 ≤ 1 - K := by linarith
  have hbase_le : 1 - K ≤ 1 - q := by linarith
  have hmiss_le : (1 - K) ^ N ≤ (1 - q) ^ N :=
    pow_le_pow_left₀ hbase0 hbase_le N
  linarith

omit [Fintype C] [DecidableEq C] in
/--
If `H ≤ 1`, `0 ≤ K ≤ 1`, `α < H` implies `q ≤ K`, and `(1 - q)^N ≤ α`, then
`H ≤ α + pairedHitProb N K`.
-/
theorem overlap_le_alpha_add_pairedHitProb_of_collision_floor
    {N : ℕ} {H K α q : ℝ}
    (hH_le_one : H ≤ 1) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hlarge : α < H → q ≤ K) (hpow : (1 - q) ^ N ≤ α) :
    H ≤ α + pairedHitProb N K := by
  by_cases hsmall : H ≤ α
  · have hhit0 : 0 ≤ pairedHitProb N K :=
      pairedHitProb_nonneg hK0 hK1
    linarith
  · have hαH : α < H := lt_of_not_ge hsmall
    have hhit : 1 - α ≤ pairedHitProb N K :=
      pairedHitProb_ge_one_sub_alpha_of_floor (hlarge hαH) hK1 hpow
    linarith

omit [Fintype C] [DecidableEq C] in
/--
The case `q = α² / D` of `overlap_le_alpha_add_pairedHitProb_of_collision_floor`: if
`H² ≤ D K` with `D > 0`, then `α < H` forces `K ≥ α² / D`, so `(1 - α² / D)^N ≤ α` gives
`H ≤ α + pairedHitProb N K`.
-/
theorem overlap_le_alpha_add_pairedHitProb_of_sq_le_card_mul_collision
    {N : ℕ} {H K α D : ℝ} (hD_pos : 0 < D)
    (hH_le_one : H ≤ 1) (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hα0 : 0 ≤ α)
    (hHsq : H ^ 2 ≤ D * K) (hpow : (1 - α ^ 2 / D) ^ N ≤ α) :
    H ≤ α + pairedHitProb N K := by
  refine overlap_le_alpha_add_pairedHitProb_of_collision_floor
    (N := N) (H := H) (K := K) (α := α) (q := α ^ 2 / D)
    hH_le_one hK0 hK1 ?_ hpow
  intro hαH
  rw [div_le_iff₀ hD_pos]
  nlinarith

omit [DecidableEq C] in
/-- A point mass is bounded by the total mass when all masses are nonnegative. -/
theorem pointwise_le_totalMass (μ : C → ℝ) (hμ : ∀ c, 0 ≤ μ c) (c : C) :
    μ c ≤ ∑ d : C, μ d := by
  simpa using
    Finset.single_le_sum (s := (Finset.univ : Finset C))
      (f := μ) (fun d _ => hμ d) (Finset.mem_univ c)

omit [DecidableEq C] in
/-- A probability mass is pointwise at most one. -/
theorem pointwise_le_one_of_sum_eq_one
    (μ : C → ℝ) (hμ : ∀ c, 0 ≤ μ c) (hμ_sum : ∑ c : C, μ c = 1) (c : C) :
    μ c ≤ 1 := by
  have h := pointwise_le_totalMass μ hμ c
  rw [hμ_sum] at h
  exact h

omit [DecidableEq C] in
/-- The collision mass of two probability masses is at most one. -/
theorem collisionMass_le_one
    (μ ν : C → ℝ) (hμ : ∀ c, 0 ≤ μ c) (hν : ∀ c, 0 ≤ ν c)
    (hμ_sum : ∑ c : C, μ c = 1) (hν_sum : ∑ c : C, ν c = 1) :
    collisionMass μ ν ≤ 1 := by
  unfold collisionMass
  have hν_le_one : ∀ c, ν c ≤ 1 :=
    pointwise_le_one_of_sum_eq_one ν hν hν_sum
  have hterm : ∀ c : C, μ c * ν c ≤ μ c := by
    intro c
    simpa using mul_le_mul_of_nonneg_left (hν_le_one c) (hμ c)
  calc
    ∑ c : C, μ c * ν c ≤ ∑ c : C, μ c := Finset.sum_le_sum fun c _ => hterm c
    _ = 1 := hμ_sum

omit [DecidableEq C] in
/--
Paired-sampling bound for probability masses `μ`, `ν` on a nonempty finite set `C`: if
`0 ≤ α` and `(1 - α² / |C|)^N ≤ α`, then
`H(μ, ν) ≤ α + pairedHitProb N (collisionMass μ ν)`.
-/
theorem hellingerOverlap_le_alpha_add_pairedHitProb_collisionMass
    [Nonempty C] {N : ℕ} (μ ν : C → ℝ)
    (hμ : ∀ c, 0 ≤ μ c) (hν : ∀ c, 0 ≤ ν c)
    (hμ_sum : ∑ c : C, μ c = 1) (hν_sum : ∑ c : C, ν c = 1)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hpow : (1 - α ^ 2 / (Fintype.card C : ℝ)) ^ N ≤ α) :
    hellingerOverlap μ ν ≤ α + pairedHitProb N (collisionMass μ ν) := by
  have hcard_pos : 0 < (Fintype.card C : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty C›)
  have hH_le_one : hellingerOverlap μ ν ≤ 1 :=
    hellingerOverlap_le_one μ ν hμ hν (le_of_eq hμ_sum) (le_of_eq hν_sum)
  have hK0 : 0 ≤ collisionMass μ ν :=
    collisionMass_nonneg μ ν hμ hν
  have hK1 : collisionMass μ ν ≤ 1 :=
    collisionMass_le_one μ ν hμ hν hμ_sum hν_sum
  have hHsq :
      (hellingerOverlap μ ν) ^ 2 ≤
        (Fintype.card C : ℝ) * collisionMass μ ν :=
    hellingerOverlap_sq_le_card_mul_collisionMass μ ν hμ hν
  exact overlap_le_alpha_add_pairedHitProb_of_sq_le_card_mul_collision
    (N := N) (H := hellingerOverlap μ ν) (K := collisionMass μ ν)
    (α := α) (D := Fintype.card C) hcard_pos hH_le_one hK0 hK1 hα0 hHsq hpow

end Hellinger
end Probability

end
