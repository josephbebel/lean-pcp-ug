import Invariance.FKMW.Applications.KindlerSafra.Half

/-!
# Kindler–Safra, uniform in the density

The proof of Theorem 9.3 of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the
slice*, applies the Kindler–Safra theorem (Theorem 8.5) on slices of density `p = k/n`, which
varies with `n` (it only satisfies `λ ≤ k/n < 1/2`).  `kindler_safra` fixes `p` before `M, K`,
which is not enough: the paper uses without comment that the constants are uniform for `p` in a
compact subset of `(0,1)` (`ERRATA.md` E132).  `kindler_safra_uniform` is the uniform statement.
It is `kindler_safra_half_uniform`, the proof of `kindler_safra_half` with every `p`-dependent
input made uniform on `[p₀, 1/2]`: the low-degree fourth-moment bound
`FourthMoment.slice_fourth_moment_uniform` (in place of Lee–Yau hypercontractivity),
`pairwise_dichotomy_uniform`, `degree_gt_k_tail_lower_bound_uniform` and the variance bound
`bourgain_weak_uniform`, which has the shape of Bourgain's theorem.
-/

namespace Invariance.FKMW

section

namespace Applications

noncomputable section

/-- **Kindler–Safra, uniform for `p ∈ [p₀, 1/2]`.**  There is `C ≥ 1` such that for
`0 < p₀ ≤ 1/2` and `k ≥ 2` there are `M` and `K > 0` with the following property: on every slice
of density `r/n ∈ [p₀, 1/2]`, every `±1`-valued `f` is within squared distance
`K ((‖f^{>k}‖²)^{1/C} + n^{-1/C})` of a `±1`-valued `M`-junta `h` of degree `≤ k`. -/
theorem kindler_safra_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p₀ : ℝ), 0 < p₀ → p₀ ≤ 1 / 2 → ∀ k : ℕ, 2 ≤ k →
      ∃ M : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n →
        p₀ ≤ (r : ℝ) / n → (r : ℝ) / n ≤ 1 / 2 →
        ∀ f : Slice n r → ℝ, IsPlusMinusOne f →
        ∃ h : Slice n r → ℝ, IsPlusMinusOne h ∧ HasDegreeAtMost k h ∧ SliceJunta M h ∧
          sliceNormSq (fun S => f S - h S) ≤
            K * (sliceNormSq (highPart k f) ^ (1 / C) + ((n : ℝ)) ^ (-(1 / C))) := by
  exact kindler_safra_half_uniform

end

end Applications

end

end Invariance.FKMW
