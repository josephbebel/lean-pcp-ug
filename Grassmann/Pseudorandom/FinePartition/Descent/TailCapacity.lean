import Grassmann.Pseudorandom.FinePartition.Matched.TailBasis

/-!
# Room for the next `Q`-tail block of Lemma A.3

In a triangular partition with empty `Δ₁` block satisfying `terminalQSemantic`, the tail and
terminal `Q`-coordinates (the matched `q`-basis vectors at `Δ_{[2:m]}`, `Ω₁` and `Ω₂`) are
independent directions of the `Q`-projection of `W`.  So an independent `Q`-family whose span is
disjoint from that projection has at most as many members as the unused block `Δ₀`
(`privateQFamily_card_le_delta0`).  This bounds the size of each new `Q`-tail block (a block
`B_k` of the family A₉ of basis (19)) in the proof of Lemma A.3 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006, Appendix A).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- Let `H` be a triangular partition of `W` with empty `Δ₁` satisfying
`terminalQSemantic`.  An independent family in `Q` whose span is disjoint from the
`Q`-projection of `W` has at most `Nat.card H.delta0` members. -/
theorem privateQFamily_card_le_delta0
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : TriangularPartition hPQ W) (hNoDeltaOne : IsEmpty H.delta1)
    (hsemantic : terminalQSemantic H)
    {privateIdx : Type x} (privateFamily : privateIdx → Q)
    (hprivate : LinearIndependent K privateFamily)
    (hdisjoint : Disjoint (Submodule.span K (Set.range privateFamily))
      (W.map (LinearMap.snd K P Q))) :
    Nat.card privateIdx ≤ Nat.card H.delta0 := by
  classical
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective
      (LinearMap.inl K P Q) LinearMap.inl_injective
  have : FiniteDimensional K Q :=
    FiniteDimensional.of_injective
      (LinearMap.inr K P Q) LinearMap.inr_injective
  have : Fintype H.deltaTail :=
    Fintype.ofInjective
      (fun j => H.partition.symm (Sum.inl (Sum.inl (Sum.inr j))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.omega1 :=
    Fintype.ofInjective
      (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have : Fintype H.omega2 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  let retainedIdx := (H.deltaTail ⊕ H.omega1) ⊕ H.omega2
  let retained : retainedIdx → Q := fun s =>
    H.qBasis (H.partition.symm (match s with
      | Sum.inl (Sum.inl j) => Sum.inl (Sum.inl (Sum.inr j))
      | Sum.inl (Sum.inr o) => Sum.inl (Sum.inr o)
      | Sum.inr o => Sum.inr o))
  have hretainedIndependent : LinearIndependent K retained := by
    apply H.qBasis.linearIndependent.comp
    intro a b hab
    have hab' := H.partition.symm.injective hab
    rcases a with (j | o) | o <;> rcases b with (j' | o') | o' <;>
      cases hab' <;> rfl
  have hretainedMem : ∀ s, retained s ∈
      W.map (LinearMap.snd K P Q) := by
    intro s
    rcases s with (j | o) | o
    · refine ⟨(H.wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W),
        (H.wBasis _).2, ?_⟩
      exact H.a9_snd j
    · exact hsemantic.1 o
    · refine ⟨(H.wBasis (Sum.inr o) : ↥W), (H.wBasis _).2, ?_⟩
      exact H.a11_snd o
  have hretainedSpan : Submodule.span K (Set.range retained) ≤
      W.map (LinearMap.snd K P Q) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact hretainedMem s
  have hretainedRank : Nat.card retainedIdx ≤
      finrank K ↥(W.map (LinearMap.snd K P Q)) := by
    have hle := Submodule.finrank_mono hretainedSpan
    rw [finrank_span_eq_card hretainedIndependent] at hle
    rw [Nat.card_eq_fintype_card]
    exact hle
  have hprivateBound := privateFamily_card_add_finrank_le
    hprivate hdisjoint
  have hpartition := H.card_partition
  have hd1 : Nat.card H.delta1 = 0 := by
    rw [Nat.card_eq_zero]
    exact Or.inl hNoDeltaOne
  have hretainedCard : Nat.card retainedIdx =
      Nat.card H.deltaTail + Nat.card H.omega1 + Nat.card H.omega2 := by
    rw [Nat.card_sum, Nat.card_sum]
  rw [hretainedCard] at hretainedRank
  omega

end FinePartition
end Grassmann.Pseudorandom
