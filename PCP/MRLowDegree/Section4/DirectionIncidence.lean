import PCP.MRLowDegree.Section4.DirectionProbability

/-!
# Direction incidence bounds for represented flats

`PCP.MRLowDegree.Section4.DirectionProbability` computes the exact probability `|K|^k / |K|^m`
that a random subfield direction lies in the large-field direction span of a represented
`k`-flat in `F^m`. This file deduces the codimension-one bound used in the large-clique
argument of Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*): if
`k + 1 ≤ m`, the span captures at most a `1 / |K|` fraction of the subfield directions.
-/

namespace PCP.MRLowDegree
section
open Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace SubfieldAffineFlat

variable {k m : ℕ} (s : SubfieldAffineFlat K F k m)

/--
Direction incidence bound for represented flats: if `k + 1 ≤ m`, a uniformly random subfield
direction `u : Fin m → K` lands in the flat's large-field direction span with probability at
most `1 / |K|`.
-/
theorem eventProb_embeddedSubfieldVector_mem_directionCarrier_le_inv_card
    [Fintype K] (hcodim : k + 1 ≤ m) :
    eventProb
        (fun u : Fin m → K =>
          embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  let q : ℝ := Fintype.card K
  have hq_pos : 0 < q := by
    change (0 : ℝ) < (Fintype.card K : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hq_one : 1 ≤ q := by
    change (1 : ℝ) ≤ (Fintype.card K : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hden_pos : 0 < q ^ m := pow_pos hq_pos m
  have hpow_le : q ^ (k + 1) ≤ q ^ m :=
    pow_le_pow_right₀ hq_one hcodim
  have hnum_le : q ^ k ≤ q ^ m / q := by
    rw [le_div_iff₀ hq_pos]
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hpow_le
  calc
    eventProb
        (fun u : Fin m → K =>
          embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier)
        = q ^ k / q ^ m := by
          simpa [q] using
            eventProb_embeddedSubfieldVector_mem_directionCarrier (K := K) (F := F) s
    _ ≤ (q ^ m / q) / q ^ m := by
          exact div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ = 1 / q := by
          field_simp [hq_pos.ne', hden_pos.ne']

end SubfieldAffineFlat

end

end
end PCP.MRLowDegree
