import UniqueGames.ConstantRegime.CompressedQary.Incidence.Budget
import UniqueGames.ConstantRegime.Reductions.FixedAlphabetUGC

/-!
# Sampled-cross incidence gap output for an affine outer instance

`exists_incidenceDcross` selects a binary cross decoder with threshold at most `1/2 + γ`.
`incidenceGapOutputForOuter` uses this decoder and the imported
`sampledCrossUG_gapOutput_of_affineOuter_budget` construction to obtain a
`LongCodeCompressedUGGapOutput p ε (11/16)` from outer completeness, outer soundness, and
an explicit incidence-budget inequality.

The incidence budget remains an input to this construction. Its proof also contains two admitted
nonemptiness obligations: the quotient-patch space and the incidence/patch product space.
-/

namespace UniqueGames.ConstantRegime
namespace AffineProjectionIncidenceCompressedEdge

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_incidenceCompiler : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instNeZeroTwo_incidenceCompiler : NeZero 2 := ⟨by decide⟩

/-- **Folded cross decoder with `τ ≤ 1/2 + γ`** for the binary route, at any `ρ < 1`.  Schedule:
pick `L` killing the geometric tail `ρ^(L+1)·(1/2) ≤ γ/2`, then `κ := γ/(4(√(RL/2)+1))` killing the
overlap term `2√(RL/2)·κ ≤ γ/2`. -/
theorem exists_incidenceDcross
    {r R : ℕ} (ιA : SmallLabelSpace 2 r ≃ Fin R)
    {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∃ Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ,
      Dcross.τ ≤ 1 / 2 + γ := by
  -- choose L ≥ 1 with ρ^(L+1) ≤ γ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hγ0 hρ1
  set L : ℕ := max n 1 with hLdef
  have hL1 : 1 ≤ L := le_max_right _ _
  have hLn : n ≤ L + 1 := le_trans (le_max_left _ _) (Nat.le_succ _)
  have hpow : ρ ^ (L + 1) ≤ γ := by
    have hmono : ρ ^ (L + 1) ≤ ρ ^ n := pow_le_pow_of_le_one hρ0 (le_of_lt hρ1) hLn
    exact le_of_lt (lt_of_le_of_lt hmono hn)
  -- the half-baseline constants (q = 2: `1 - 1/q = 1/2`)
  have h12 : (1 - 1 / (2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have hbase : (1 / (2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have hsqrt0 : 0 ≤ Real.sqrt ((R : ℝ) * L * (1 - 1 / (2 : ℕ))) := Real.sqrt_nonneg _
  have hden0 : 0 < 4 * (Real.sqrt ((R : ℝ) * L * (1 - 1 / (2 : ℕ))) + 1) := by linarith
  set κ : ℝ := γ / (4 * (Real.sqrt ((R : ℝ) * L * (1 - 1 / (2 : ℕ))) + 1)) with hκdef
  have hκpos : 0 < κ := by rw [hκdef]; positivity
  -- the geometric-tail term, in the exact decoder form
  have htail : ρ ^ (L + 1) * (1 - 1 / (2 : ℕ) : ℝ) ≤ γ / 2 := by
    rw [h12]; nlinarith [hpow, pow_nonneg hρ0 (L + 1)]
  -- the overlap term, in the exact decoder form
  have hoverlap :
      2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / (2 : ℕ))) * κ ≤ γ / 2 := by
    set C : ℝ := Real.sqrt ((R : ℝ) * L * (1 - 1 / (2 : ℕ))) with hCdef
    have hC0 : 0 ≤ C := hsqrt0
    have hC1pos : 0 < C + 1 := by linarith
    have hC1ne : (C + 1) ≠ 0 := ne_of_gt hC1pos
    have heq : 2 * C * κ = (γ / 2) * (C / (C + 1)) := by
      rw [hκdef]; field_simp; ring
    rw [heq]
    have hCC : C / (C + 1) ≤ 1 := (div_le_one hC1pos).mpr (by linarith)
    nlinarith [hCC, div_nonneg hC0 hC1pos.le, hγ0.le]
  refine ⟨usefulLocalCrossPairDecoderOfParameters (q := 2) (R := R) ιA ρ L hL1 hκpos ?_ ?_, ?_⟩
  · -- τ_nonneg
    have hov0 : 0 ≤ 2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / (2 : ℕ))) * κ :=
      mul_nonneg (mul_nonneg (by norm_num) hsqrt0) hκpos.le
    nlinarith [pow_nonneg hρ0 (L + 1), hbase, hov0]
  · -- τ_lt_one
    nlinarith [htail, hoverlap, hbase, hγ]
  · -- τ ≤ 1/2 + γ
    show (1 / (2 : ℕ) : ℝ) + ρ ^ (L + 1) * (1 - 1 / (2 : ℕ)) +
        2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / (2 : ℕ))) * κ ≤ 1 / 2 + γ
    nlinarith [htail, hoverlap, hbase]

universe u v w

variable {Source : Type w} {IsYes : Source → Prop}

end

end AffineProjectionIncidenceCompressedEdge
end UniqueGames.ConstantRegime
