import Boolean.Friedgut.Bound
import Boolean.Friedgut.Uniqueness
import Invariance.FKMW.Applications.Defs
import Invariance.FKMW.Applications.Intersecting.MuP

/-!
# The `μ_p` bound for `t`-intersecting families from Friedgut's theorem

`tEKR_mup_le'`: part (a) of Theorem 9.4 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on
the slice*, proved from `Boolean.Friedgut.muP_le_pow` (strict range `p < 1/(t+1)`), with the
endpoint `p = 1/(t+1)` obtained by continuity in `p`.  Unlike `tEKR_mup_le` (slice lifting) this
does not use `stability_fourier'` (Wilson's matrix). `tEKR_mup_star'` is part (b), uniqueness of
the extremal families for `p < 1/(t+1)`.
-/

open Filter Topology

namespace Invariance.FKMW

section

namespace Applications

theorem muP_eq_friedgut {J : ℕ} (p : ℝ) (F : Finset (Finset (Fin J))) :
    muP J p F = Boolean.Friedgut.muP p F := by
  simp [muP, Boolean.Friedgut.muP, Boolean.Friedgut.pointMass]

theorem isTIntersecting_iff_friedgut {J t : ℕ} (F : Finset (Finset (Fin J))) :
    IsTIntersecting t F ↔ Boolean.Friedgut.IsTIntersecting t F := Iff.rfl

/-- **Theorem 9.4 (a)**, via `Boolean.Friedgut.muP_le_pow`: `μ_p(F) ≤ p^t` for
`t`-intersecting `F`, `0 < p ≤ 1/(t+1)`. -/
theorem tEKR_mup_le' {J t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / (t + 1))
    {F : Finset (Finset (Fin J))} (hF : IsTIntersecting t F) : muP J p F ≤ p ^ t := by
  rcases hp'.lt_or_eq with hlt | heq
  · rw [muP_eq_friedgut]
    exact Boolean.Friedgut.muP_le_pow hp ht hlt hF
  · have hc : Continuous fun q : ℝ => muP J q F := by
      unfold muP; fun_prop
    have hmem : ∀ᶠ q in 𝓝[<] p, q ∈ Set.Ioo 0 p := Ioo_mem_nhdsLT hp
    have : (𝓝[<] p).NeBot := inferInstance
    refine le_of_tendsto_of_tendsto (f := fun q : ℝ => muP J q F) (g := fun q : ℝ => q ^ t) (b := 𝓝[<] p) (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((continuous_pow t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hmem] with q hq
    rw [muP_eq_friedgut]
    exact Boolean.Friedgut.muP_le_pow hq.1 ht (heq ▸ hq.2) hF

/-- **Theorem 9.4 (b)**, via `Boolean.Friedgut.isUmvirate_of_isTIntersecting_of_muP_eq`: for
`0 < p < 1/(t+1)`, a `t`-intersecting family with `μ_p(F) = p^t` is a `t`-star. -/
theorem tEKR_mup_star' {J t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p) (hp' : p < 1 / (t + 1))
    (F : Finset (Finset (Fin J))) (hF : IsTIntersecting t F) (hμ : muP J p F = p ^ t) :
    ∃ S : Finset (Fin J), S.card = t ∧ F = Finset.univ.powerset.filter fun A => S ⊆ A := by
  obtain ⟨T, hT, hFT⟩ :=
    Boolean.Friedgut.isUmvirate_of_isTIntersecting_of_muP_eq hp ht hp' hF
      (by rw [← muP_eq_friedgut]; exact hμ)
  refine ⟨T, hT, ?_⟩
  rw [Finset.powerset_univ]
  exact hFT

end Applications

end

end Invariance.FKMW
