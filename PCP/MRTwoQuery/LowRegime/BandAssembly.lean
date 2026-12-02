import PCP.MRTwoQuery.LowRegime.BandPFamily

/-!
# Low-error projection PCP band assembly

The polynomial-error band yields a whole-proof projection game. It combines with a supplied
middle-band family, and directly covers schedules that skip the middle band.
-/

namespace PCP.MRTwoQuery
section

open DHK

noncomputable section


/--
**Theorem 5's low-regime family, given the middle band at any polynomial floor.** Band P is
proved for every exponent `c > 0` (`theorem5lr_bandP_verifierFamily`), so this composition is
available at every `c`; the middle band it assumes shrinks as `c` shrinks, since band P is
`ε n ≤ n ^ (-c)`.
-/
theorem theorem5_main_of_bandHM {c : ℝ} (hc : 0 < c) (β : ℝ) (ε : ℕ → ℝ)
    (hε_pos : ∀ n, 0 < ε n) (hε_lt_one : ∀ n, ε n < 1)
    (FQ : Theorem5LowRegimeBandVerifierFamily ε
      (fun n => ¬ (Real.rpow (n : ℝ) c ≤ PCP.inverseErrorScale (ε n)) ∧
        ε n ≤ 1 / Real.log n ^ β)) :
    Nonempty (Theorem5LowRegimeProjectionPCPFamily β ε) := by
  obtain ⟨T7⟩ := theorem7_main ε hε_pos hε_lt_one
  obtain ⟨FP⟩ := theorem5lr_bandP_verifierFamily hc ε hε_pos hε_lt_one T7
  exact theorem5lr_projectionPCPFamily_of_bands β ε hε_pos hε_lt_one _ FP FQ


/--
**Theorem 5's low-regime family for error schedules that avoid the middle band.**

The middle band is `¬(n^c ≤ 1/ε n) ∧ ε n ≤ 1/(log n)^β`, i.e. the
input lengths at which `ε n` is below the polylog floor but above the polynomial floor. If the
schedule never lands there (at every `n` it is either above the polylog floor, where the paper's own
construction applies, or below the polynomial floor, where band P applies), the band is empty and
the family exists unconditionally.

This is Theorem 5 of [MR] restricted to the regimes where the paper establishes Theorem 10's
conclusion. See `PCP/MRTwoQuery/ERRATA.md` E216.
-/
theorem theorem5_main_offMiddleBand {c : ℝ} (hc : 0 < c) (β : ℝ) (ε : ℕ → ℝ)
    (hε_pos : ∀ n, 0 < ε n) (hε_lt_one : ∀ n, ε n < 1)
    (hOff : ∀ n : ℕ, 1 / Real.log n ^ β < ε n ∨
      Real.rpow (n : ℝ) c ≤ PCP.inverseErrorScale (ε n)) :
    Nonempty (Theorem5LowRegimeProjectionPCPFamily β ε) := by
  refine theorem5_main_of_bandHM hc β ε hε_pos hε_lt_one
    (theorem5lr_bandVerifierFamily_of_empty ε _ ?_).some
  intro n hb
  rcases hOff n with hhi | hlo
  · exact absurd hb.2 (not_le.mpr hhi)
  · exact hb.1 hlo

end

end
end PCP.MRTwoQuery
