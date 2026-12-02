import Probability.FDist.CorrelatedSampling.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Exact correlated sampling for finite families

Khot–Moshkovitz, *Candidate Hard Unique Game*, Section 8.4, uses a shared-randomness protocol
whose mismatch probability is at most the L1 distance `2·tv`. The protocols given by
`exists_histogram_corrProtocolApprox` have exact marginals and mismatch at most `2·tv + η` for
any `η > 0`. This file removes the additive error. Pushing each protocol's seed forward to the
table of all its outputs gives a distribution on the finite set of output tables; a limit point
of these distributions along `η = 1/(m+1)`, which exists by compactness, is a protocol with
exact marginals and mismatch at most `2·tv` for every pair in the family.
-/

open Filter

namespace Probability.FDist.CorrProtocolApprox

universe u

/-- Every finite family `Ds` of distributions on `S` has a shared-seed protocol with exact
marginals and mismatch probability at most `2·tv` for every pair, with no additive error. The
seed law may depend on the family, but each player's sample depends only on its own
distribution and the common seed. -/
theorem exists_corrProtocolExact
    (S : Type u) [Fintype S] [DecidableEq S] (Ds : Finset (FDist S)) :
    Nonempty (CorrProtocolApprox.{u, u} S Ds 0) := by
  classical
  let A := {D : FDist S // D ∈ Ds}
  let J := A → S
  let eta : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have heta (m : ℕ) : 0 < eta m := by dsimp [eta]; positivity
  let P (m : ℕ) : CorrProtocolApprox S Ds (eta m) :=
    Classical.choice (exists_histogram_corrProtocolApprox S Ds (heta m))
  let mu (m : ℕ) : FDist J :=
    (P m).ρ.map (fun r D => (P m).sample D r)
  let f (m : ℕ) : J → ℝ := fun t => ((mu m).p t : ℝ)
  have hbox (m : ℕ) : f m ∈ Set.Icc (0 : J → ℝ) 1 := by
    constructor
    · intro t
      exact NNReal.coe_nonneg _
    · intro t
      calc
        f m t ≤ ∑ j : J, f m j :=
          Finset.single_le_sum (fun j _ => NNReal.coe_nonneg _) (Finset.mem_univ t)
        _ = 1 := (mu m).sum_real_p_eq_one
  obtain ⟨g, hg, phi, hphi, hlim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : J → ℝ) 1)).tendsto_subseq hbox
  have hcoord (t : J) :
      Tendsto (fun m => f (phi m) t) atTop (nhds (g t)) :=
    tendsto_pi_nhds.mp hlim t
  have hsum : ∑ t : J, g t = 1 := by
    have h := tendsto_finsetSum Finset.univ (fun t _ => hcoord t)
    have heq : (fun m => ∑ t : J, f (phi m) t) = fun _ : ℕ => (1 : ℝ) := by
      funext m
      exact (mu (phi m)).sum_real_p_eq_one
    rw [heq] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hg0 (t : J) : 0 ≤ g t := hg.1 t
  let rho : FDist J :=
    { p := fun t => (⟨g t, hg0 t⟩ : NNReal)
      mass_one := NNReal.coe_injective ((NNReal.coe_sum _ _).trans hsum) }
  have hprob (E : J → Prop) [DecidablePred E] :
      Tendsto (fun m => (mu (phi m)).prob E) atTop (nhds (rho.prob E)) := by
    simp only [FDist.prob, FDist.probNNReal, NNReal.coe_sum]
    have h := tendsto_finsetSum Finset.univ (fun t _ =>
      show Tendsto (fun m => ((if E t then (mu (phi m)).p t else 0 : NNReal) : ℝ))
        atTop (nhds ((if E t then rho.p t else 0 : NNReal) : ℝ)) from by
          by_cases ht : E t
          · simp only [ht, ite_true]
            exact hcoord t
          · simp only [ht, ite_false]
            exact tendsto_const_nhds)
    exact h
  have hmarg (m : ℕ) (D : A) : (mu m).map (fun t => t D) = D.val := by
    dsimp [mu]
    rw [FDist.map_map]
    exact (P m).marginal D
  refine ⟨{
    Seed := J
    ρ := rho
    sample := fun D t => t D
    marginal := ?_
    mismatch := ?_ }⟩
  · intro D
    apply FDist.ext
    intro s
    rw [FDist.map_apply]
    apply NNReal.coe_injective
    change rho.prob (fun t => t D = s) = (D.val.p s : ℝ)
    have heq (m : ℕ) :
        (mu (phi m)).prob (fun t => t D = s) = (D.val.p s : ℝ) := by
      have h := congrArg (fun nu : FDist S => (nu.p s : ℝ)) (hmarg (phi m) D)
      rw [FDist.map_apply] at h
      exact h
    have h := hprob (fun t => t D = s)
    simp_rw [heq] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro D E
    have hmismatch (m : ℕ) :
        (mu (phi m)).prob (fun t => t D ≠ t E) ≤
          2 * FDist.tv D.val E.val + eta (phi m) := by
      dsimp [mu]
      rw [FDist.prob_map_preimage]
      exact (P (phi m)).mismatch D E
    have heta0 : Tendsto (fun m => eta (phi m)) atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hphi.tendsto_atTop
    exact le_of_tendsto_of_tendsto' (hprob (fun t => t D ≠ t E))
      (tendsto_const_nhds.add heta0) hmismatch

end Probability.FDist.CorrProtocolApprox
