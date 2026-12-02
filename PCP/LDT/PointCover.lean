import PCP.LDT.SubspaceListDecoding
import PCP.Composition.PaperSoundness

/-!
# Point-cover mass from subspace list-decoding coverage

This file proves a step of §6.2 of the Moshkovitz–Raz analysis of the subspace low-degree test,
for an abstract `SubspaceLDTSystem`: it converts list-decoding coverage of the subspace
consistency into a lower bound on the point-cover mass of the point oracle `a₀`, as part of the
setup of Lemma 6.3.

The argument uses the consistency `localVal ω = a₀ (pt ω)` and the subspace explanation
`subExplains Q ω` together. They are linked by the structure field `subExplains_pt`: an explaining
polynomial matches `localVal` at the sampled point, so on a sample that is consistent and
explained, the explaining candidate `Q` agrees with `a₀` at the sampled point.

The main result, `subspaceLDT_pointCover_ge`, states: from the Lemma 6.1 coverage
`1 − δ ≤ Pr[¬C ∨ S]`, the point-cover mass `Pr[∃ Q ∈ L, a₀ (pt) = eval (pt) Q]` is at least
`consistency a₀ − δ`. Passing from this point cover over subspace-point samples to the
line-sampler cover mass of §5 used by `exists_heavy_candidate_of_mr_sampler_budget` is the
content of Corollary 5.6 and is not done here.
-/

namespace PCP
open Probability

open scoped BigOperators

open MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

omit [DecidableEq F] in
/-- On a sample `ω` that is consistent (`localVal ω = a₀ (pt ω)`) and explained by some `Q ∈ L`,
the candidate `Q` agrees with `a₀` at the sampled point (by `subExplains_pt`). Hence the
consistent-and-explained mass is at most the point-cover mass. -/
theorem pointCover_ge_consistentExplained (𝒮 : SubspaceLDTSystem F m)
    (a₀ : (Fin m → F) → F) (L : Finset (MvPolynomial (Fin m) F)) :
    eventProb (fun ω : 𝒮.Ω =>
        𝒮.localVal ω = a₀ (𝒮.pt ω) ∧ ∃ Q ∈ L, 𝒮.subExplains Q ω) ≤
      eventProb (fun ω : 𝒮.Ω =>
        ∃ Q ∈ L, a₀ (𝒮.pt ω) = MvPolynomial.eval (𝒮.pt ω) Q) := by
  apply eventProb_mono
  rintro ω ⟨hC, Q, hQL, hExpl⟩
  refine ⟨Q, hQL, ?_⟩
  -- `a₀ (pt ω) = localVal ω = eval (pt ω) Q`.
  exact hC.symm.trans (𝒮.subExplains_pt Q ω hExpl).symm

/-- The transfer of §6.2 of Moshkovitz–Raz. From the Lemma 6.1 list-decoding coverage
`1 − δ ≤ Pr[¬C ∨ S]` (where `C ω := localVal ω = a₀ (pt ω)` is consistency and
`S ω := ∃ Q ∈ L, subExplains Q ω` is subspace explanation), the point-cover mass
`Pr[∃ Q ∈ L, a₀ (pt) = eval (pt) Q]` is at least `consistency a₀ − δ`. -/
theorem subspaceLDT_pointCover_ge (𝒮 : SubspaceLDTSystem F m)
    (a₀ : (Fin m → F) → F) (L : Finset (MvPolynomial (Fin m) F)) {δ : ℝ}
    (hcover : 1 - δ ≤ eventProb (fun ω : 𝒮.Ω =>
        ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω)) :
    𝒮.consistency a₀ - δ ≤
      eventProb (fun ω : 𝒮.Ω =>
        ∃ Q ∈ L, a₀ (𝒮.pt ω) = MvPolynomial.eval (𝒮.pt ω) Q) := by
  classical
  set C : 𝒮.Ω → Prop := fun ω => 𝒮.localVal ω = a₀ (𝒮.pt ω) with hCdef
  set S : 𝒮.Ω → Prop := fun ω => ∃ Q ∈ L, 𝒮.subExplains Q ω with hSdef
  -- Step 1: `¬C ∨ S = ¬ (C ∧ ¬S)`, so `Pr[C ∧ ¬S] ≤ δ`.
  have hbad : eventProb (fun ω : 𝒮.Ω => C ω ∧ ¬ S ω) ≤ δ := by
    have heq :
        eventProb (fun ω : 𝒮.Ω => ¬ C ω ∨ S ω) =
          1 - eventProb (fun ω : 𝒮.Ω => C ω ∧ ¬ S ω) := by
      rw [← eventProb_not_eq_one_sub (fun ω : 𝒮.Ω => C ω ∧ ¬ S ω)]
      congr 1
      funext ω
      apply propext
      constructor
      · rintro (hnc | hs)
        · exact fun h => hnc h.1
        · exact fun h => h.2 hs
      · intro h
        by_cases hc : C ω
        · exact Or.inr (by by_contra hns; exact h ⟨hc, hns⟩)
        · exact Or.inl hc
    rw [heq] at hcover
    linarith [hcover]
  -- Step 2: `Pr[C] ≤ Pr[C ∧ S] + Pr[C ∧ ¬S]`.
  have hsplit :
      eventProb (fun ω : 𝒮.Ω => C ω) ≤
        eventProb (fun ω : 𝒮.Ω => C ω ∧ S ω) +
          eventProb (fun ω : 𝒮.Ω => C ω ∧ ¬ S ω) := by
    have hsub :
        eventProb (fun ω : 𝒮.Ω => C ω) ≤
          eventProb (fun ω : 𝒮.Ω => (C ω ∧ S ω) ∨ (C ω ∧ ¬ S ω)) := by
      apply eventProb_mono
      intro ω hc
      by_cases hs : S ω
      · exact Or.inl ⟨hc, hs⟩
      · exact Or.inr ⟨hc, hs⟩
    have hor := eventProb_or_le (fun ω : 𝒮.Ω => C ω ∧ S ω)
      (fun ω : 𝒮.Ω => C ω ∧ ¬ S ω)
    linarith [hsub, hor]
  -- Step 3: the coupling transfer `Pr[C ∧ S] ≤ point-cover`.
  have htransfer :
      eventProb (fun ω : 𝒮.Ω => C ω ∧ S ω) ≤
        eventProb (fun ω : 𝒮.Ω =>
          ∃ Q ∈ L, a₀ (𝒮.pt ω) = MvPolynomial.eval (𝒮.pt ω) Q) :=
    pointCover_ge_consistentExplained 𝒮 a₀ L
  -- `consistency a₀ = Pr[C]`.
  have hcons : 𝒮.consistency a₀ = eventProb (fun ω : 𝒮.Ω => C ω) := rfl
  rw [hcons]
  linarith [hbad, hsplit, htransfer]

end PCP
