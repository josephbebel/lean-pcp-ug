import Grassmann.Pseudorandom.Eq29.FirstRow.Coordinates

/-!
# First-row source layout

This file locates the private `Qt` batch of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), inside the index of the complete
first-row display of equation (26): its embedding `firstInputRowOfQt`, its static target
`firstInputQtCleanKStaticTarget`, and its contiguous ordering `firstInputQtEquiv`.  This ordering is
what allows the source layout `prefix ++ Qt ++ K₁` of the paper and the form-(18) targets to be used
together.

In `Term₁` of (30), which pairs `M₁` with `M₃`, a static coordinate is *private* to `M₁` when
only `M₁` reads it, so its expectation can be taken inside the `M₁` factor; `Qt` is the block of
these private batches (the `t`-block of Lemma 3.20 as instantiated in Lemma 7.2):
`r(1) \ r(3)`, `Δtail = Δ₂ ∪ … ∪ Δ_m`, `Ω₁`, `Ω₂`, `v` and `Γ̄`.
-/

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

noncomputable section

/-- The six private first-row batches making up `Qt` in Lemma 7.2:
`r(1) \ r(3), Δtail, Ω₁, Ω₂, v, Γ̄`. -/
abbrev FirstInputQtIndex
    (r13 deltaTail omega1 omega2 v gammaBar : ℕ) :=
  (((((Fin r13 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2) ⊕ Fin v) ⊕
    Fin gammaBar)

/-- The embedding of the private `Qt` batches in the index of the complete equation-(26)
first-row display.  The `r13 = n2` rows occupy the `n2` subblock of the removed-row block
`n0+n1+n2+n3`. -/
def firstInputRowOfQt
    {g n0 n1 n2 n3 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar sigma1 sigma2 phi5 phi6 : ℕ} :
    FirstInputQtIndex n2 deltaTail omega1 omega2 v gammaBar →
      FirstInputRowsIndex g (n0 + n1 + n2 + n3) v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar sigma1 sigma2 phi5 phi6
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl (Sum.inr ⟨n0 + n1 + i, by omega⟩)))))))))))))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inr i))))))))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr i)))))))
  | Sum.inl (Sum.inl (Sum.inr i)) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr i))))))
  | Sum.inl (Sum.inr i) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr i))))))))))))
  | Sum.inr i =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))

/-- The clean static coordinate occupied by one private first-row `Qt` slot: the target of the
`r13, Δtail, Ω₁, Ω₂, v, Γ̄` source batch, before the selected first-row family
is extended to a full basis. -/
def firstInputQtCleanKStaticTarget
    (g n0 n1 n2 n3 v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :
    FirstInputQtIndex n2 deltaTail omega1 omega2 v gammaBar →
      CleanKAmbientStaticIndex g (n0 + n1 + n2 + n3) v deltaTail omega1
        omega2 gamma gammaBar w psi7b
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) =>
      cleanKStaticRRowsIndex g (n0 + n1 + n2 + n3) v deltaTail omega1
        omega2 gamma gammaBar w psi7b ⟨n0 + n1 + i, by omega⟩
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =>
      cleanKStaticDeltaTailPIndex g (n0 + n1 + n2 + n3) v deltaTail omega1
        omega2 gamma gammaBar w psi7b i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
      cleanKStaticOmega1PIndex g (n0 + n1 + n2 + n3) v deltaTail omega1
        omega2 gamma gammaBar w psi7b i
  | Sum.inl (Sum.inl (Sum.inr i)) =>
      cleanKStaticOmega2PIndex g (n0 + n1 + n2 + n3) v deltaTail omega1
        omega2 gamma gammaBar w psi7b i
  | Sum.inl (Sum.inr i) =>
      cleanKStaticVIndex g (n0 + n1 + n2 + n3) v deltaTail omega1 omega2
        gamma gammaBar w psi7b i
  | Sum.inr i =>
      cleanKStaticGammaBarIndex g (n0 + n1 + n2 + n3) v deltaTail omega1
        omega2 gamma gammaBar w psi7b i

/-- The complete first-row target restricts on `Qt` to the static target
`firstInputQtCleanKStaticTarget`. -/
@[simp] theorem firstInputRowCleanKTarget_firstInputRowOfQt
    (g n0 n1 n2 n3 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ)
    (q : FirstInputQtIndex n2 deltaTail omega1 omega2 v gammaBar) :
    firstInputRowCleanKTarget g (n0 + n1 + n2 + n3) v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3
        sigma4 phi5 phi6 (firstInputRowOfQt q) =
      Sum.inl
        (firstInputQtCleanKStaticTarget g n0 n1 n2 n3 v deltaTail omega1
          omega2 gamma gammaBar w psi7b q) := by
  rcases q with ((((q | q) | q) | q) | q) | q <;> rfl

/-- Offset of a private `Qt` row inside the contiguous source batch, in paper
order `r13, Δtail, Ω₁, Ω₂, v, Γ̄`. -/
def firstInputQtOffset
    {r13 deltaTail omega1 omega2 v gammaBar : ℕ} :
    FirstInputQtIndex r13 deltaTail omega1 omega2 v gammaBar → ℕ
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) => i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) => r13 + i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => r13 + deltaTail + i
  | Sum.inl (Sum.inl (Sum.inr i)) => r13 + deltaTail + omega1 + i
  | Sum.inl (Sum.inr i) => r13 + deltaTail + omega1 + omega2 + i
  | Sum.inr i => r13 + deltaTail + omega1 + omega2 + v + i

theorem firstInputQtOffset_lt
    {r13 deltaTail omega1 omega2 v gammaBar : ℕ}
    (q : FirstInputQtIndex r13 deltaTail omega1 omega2 v gammaBar) :
    firstInputQtOffset q < r13 + deltaTail + omega1 + omega2 + v + gammaBar := by
  rcases q with ((((q | q) | q) | q) | q) | q <;>
    simp only [firstInputQtOffset] <;> omega

theorem firstInputQtOffset_injective
    {r13 deltaTail omega1 omega2 v gammaBar : ℕ} :
    Function.Injective
      (firstInputQtOffset
        (r13 := r13) (deltaTail := deltaTail) (omega1 := omega1)
        (omega2 := omega2) (v := v) (gammaBar := gammaBar)) := by
  intro a b h
  rcases a with ((((a | a) | a) | a) | a) | a <;>
    rcases b with ((((b | b) | b) | b) | b) | b <;>
      simp only [firstInputQtOffset, Sum.inl.injEq, Sum.inr.injEq] at h ⊢ <;>
        omega

/-- The private `Qt` index in its contiguous paper order `r13, Δtail, Ω₁, Ω₂, v, Γ̄`, as an
equivalence with `Fin (r13 + deltaTail + omega1 + omega2 + v + gammaBar)` given by
`firstInputQtOffset`. -/
noncomputable def firstInputQtEquiv
    {r13 deltaTail omega1 omega2 v gammaBar : ℕ} :
    FirstInputQtIndex r13 deltaTail omega1 omega2 v gammaBar ≃
      Fin (r13 + deltaTail + omega1 + omega2 + v + gammaBar) := by
  let f : FirstInputQtIndex r13 deltaTail omega1 omega2 v gammaBar →
      Fin (r13 + deltaTail + omega1 + omega2 + v + gammaBar) :=
    fun q => ⟨firstInputQtOffset q, firstInputQtOffset_lt q⟩
  refine Equiv.ofBijective f ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro a b h
    apply firstInputQtOffset_injective
    exact Fin.mk.inj h
  · simp [FirstInputQtIndex]

@[simp] theorem firstInputQtEquiv_apply
    {r13 deltaTail omega1 omega2 v gammaBar : ℕ}
    (q : FirstInputQtIndex r13 deltaTail omega1 omega2 v gammaBar) :
    (firstInputQtEquiv q : ℕ) = firstInputQtOffset q := by
  simp [firstInputQtEquiv]

/-- The first-row embedding `firstInputRowOfQt` is injective on the private `Qt` batch. -/
theorem firstInputRowOfQt_injective
    (g n0 n1 n2 n3 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar sigma1 sigma2 phi5 phi6 : ℕ) :
    Function.Injective
      (firstInputRowOfQt
        (g := g) (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) (v := v)
        (d0Left := d0Left) (d0Right := d0Right) (delta1 := delta1)
        (deltaTail := deltaTail) (omega1 := omega1) (omega2 := omega2)
        (gamma := gamma) (gammaBar := gammaBar) (sigma1 := sigma1)
        (sigma2 := sigma2) (phi5 := phi5) (phi6 := phi6)) := by
  intro a b h
  rcases a with ((((a | a) | a) | a) | a) | a <;>
    rcases b with ((((b | b) | b) | b) | b) | b <;>
      simp [firstInputRowOfQt] at h ⊢ <;>
      omega

/-- The private `Qt` rows and the seven live `K₁` rows are disjoint in the index of the
complete first-row display. -/
theorem firstInputRowOfQt_ne_firstInputRowOfK1
    {g n0 n1 n2 n3 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar sigma1 sigma2 phi5 phi6 : ℕ}
    (q : FirstInputQtIndex n2 deltaTail omega1 omega2 v gammaBar)
    (k : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 d0Left d0Right
      delta1) :
    firstInputRowOfQt (g := g) (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
        (v := v) (d0Left := d0Left) (d0Right := d0Right) (delta1 := delta1)
        (deltaTail := deltaTail) (omega1 := omega1) (omega2 := omega2)
        (gamma := gamma) (gammaBar := gammaBar) (sigma1 := sigma1)
        (sigma2 := sigma2) (phi5 := phi5) (phi6 := phi6) q ≠
      firstInputRowOfK1 (g := g) (rRows := n0 + n1 + n2 + n3) (v := v)
        (d0Left := d0Left) (d0Right := d0Right) (delta1 := delta1)
        (deltaTail := deltaTail) (omega1 := omega1) (omega2 := omega2)
        (gamma := gamma) (gammaBar := gammaBar) (sigma1 := sigma1)
        (sigma2 := sigma2) (phi5 := phi5) (phi6 := phi6) k := by
  rcases q with ((((q | q) | q) | q) | q) | q <;>
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [firstInputRowOfQt, firstInputRowOfK1]

end

end Grassmann.Pseudorandom
