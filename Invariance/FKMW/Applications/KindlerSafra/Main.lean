import Invariance.FKMW.Applications.KindlerSafra.Compl

/-!
# Kindler–Safra on the slice

Theorem 8.5 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice* (§8), for every
density `p ∈ (0,1)` (`kindler_safra`).

* `p ≤ 1/2`: `kindler_safra_half`.
* `p > 1/2`: complement symmetry `S ↦ Sᶜ` (`Invariance.FKMW.Applications.KindlerSafra.Compl`).

The paper's two analytic inputs are replaced by elementary ones: Bourgain's tail bound by a
small-ball argument (`bourgain_weak_uniform`, following Lemmas 3.3 and 3.4 of Filmus, *A simple
proof of the Kindler–Safra theorem*, whose cube version is formalized in `Boolean.KindlerSafra`;
it does not use `gaussian_bourgain`), and Lee–Yau
hypercontractivity by the low-degree fourth-moment bound
`FourthMoment.slice_fourth_moment_uniform`, which is all the dichotomy and the variance bound use.

**Deviations from the paper.** The thresholds in the dichotomy are `8ε` and `J_{p,k}` (not `ε/2`),
and `pairwiseInfluence_lowPart_le` has `4‖f^{>k}‖²` (not `2`), because of the normalization
`Inf_{ij} = ‖f - f^{(ij)}‖²` used here (`ERRATA.md` E131); the Bourgain step is applied on
restricted slices of density `p_x = p ± O(|J|/n)`, which needs constants uniform in
`p ∈ [p/2, 1-p/2]` (supplied by `bourgain_weak_uniform`; `bourgain_slice_uniform` is the uniform
form of the paper's input; `ERRATA.md` E132); the paper's estimate
`Pr[S|_J = x] ≥ (p - O(|J|/n))^{|J|}` is `measures_close_pattern` (constant `1/2`, not `1/4`;
`ERRATA.md` E126).
-/

namespace Invariance.FKMW

section

namespace Applications

open scoped BigOperators

noncomputable section

/-- **Theorem 8.5** (Kindler–Safra on the slice). There is an absolute `C ≥ 1` such that for every
`0 < p < 1` and `k ≥ 2` there are `M` and `K > 0` such that every `±1` function `f` on a slice
`Slice n r` with `r/n = p` satisfies `‖f - h‖² ≤ K (ε^{1/C} + n^{-1/C})`, `ε = ‖f^{>k}‖²`, for
some `±1` function `h` of degree at most `k` that depends on at most `M` coordinates
(`SliceJunta M h`). `M` and `K` depend only on `p` and `k`. -/
theorem kindler_safra :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℝ), 0 < p → p < 1 → ∀ k : ℕ, 2 ≤ k →
      ∃ M : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
        ∀ f : Slice n r → ℝ, IsPlusMinusOne f →
        ∃ h : Slice n r → ℝ, IsPlusMinusOne h ∧ HasDegreeAtMost k h ∧ SliceJunta M h ∧
          sliceNormSq (fun S => f S - h S) ≤
            K * (sliceNormSq (highPart k f) ^ (1 / C) + ((n : ℝ)) ^ (-(1 / C))) := by
  obtain ⟨C, hC1, H⟩ := kindler_safra_half
  refine ⟨C, hC1, ?_⟩
  intro p hp0 hp1 k hk
  by_cases hp12 : p ≤ 1 / 2
  · exact H p hp0 hp12 k hk
  · push Not at hp12
    obtain ⟨M, K, hK, H'⟩ := H (1 - p) (by linarith) (by linarith) k hk
    refine ⟨M, K, hK, ?_⟩
    intro n r hrn hn hp f hf
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hp' : (1 - p) = ((n - r : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub hrn, hp]; field_simp
    have hf' : IsPlusMinusOne (Slice.complFun (n := n) (m := r) hrn f) := fun T => hf _
    obtain ⟨h', hpm', hdeg', ⟨J, hJ, hdep'⟩, hb⟩ :=
      H' (Nat.sub_le n r) hn hp' (Slice.complFun (n := n) (m := r) hrn f) hf'
    have hΦ : Slice.complFun (n := n) (m := r) hrn (fun S => h' (Slice.compl S)) = h' := by
      funext T
      simp [Slice.complFun, Slice.compl_complInv]
    refine ⟨fun S => h' (Slice.compl S), fun S => hpm' _, ?_, ⟨J, hJ, ?_⟩, ?_⟩
    · apply hasDegreeAtMost_of_complFun hrn
      rw [hΦ]; exact hdeg'
    · intro σ hσ S
      show h' (Slice.compl (σ • S)) = h' (Slice.compl S)
      rw [sliceCompl_smul]
      exact hdep' σ hσ _
    · have e1 : sliceNormSq (fun S => f S - h' (Slice.compl S)) =
          sliceNormSq (fun T => Slice.complFun (n := n) (m := r) hrn f T - h' T) := by
        have : (fun T => Slice.complFun (n := n) (m := r) hrn f T - h' T) =
            Slice.complFun (n := n) (m := r) hrn (fun S => f S - h' (Slice.compl S)) := by
          funext T
          simp [Slice.complFun, Slice.compl_complInv]
        rw [this, sliceNormSq_complFun]
      have e2 : sliceNormSq (highPart k (Slice.complFun (n := n) (m := r) hrn f)) =
          sliceNormSq (highPart k f) := by
        rw [highPart_complFun, sliceNormSq_complFun]
      rw [e1, ← e2]
      exact hb

end

end Applications

end

end Invariance.FKMW
