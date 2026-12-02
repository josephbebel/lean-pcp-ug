import Grassmann.Pseudorandom.Basis26.FourthRow.Choice
import Grassmann.Pseudorandom.Basis26.FourthRowQt.ForwardSubstitution
import Grassmann.Pseudorandom.Basis26.FourthRow.Space

/-!
# The eq.-(26)-adapted fourth row, with its `Qt` static display

Part of the proof of Lemma 7.3 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have
near-perfect expansion" (ECCC TR18-006), which bounds `Term₂` of equation (30) (`M₄` paired with
`M₂`). Here `Qt` is the block of static coordinates private to `M₄` in `Term₂`, the `t`-block of
Lemma 3.20 as instantiated in Lemma 7.3: `r(4)\r(2)` (of size `r24`), `Δtail = Δ_{[2:m]}`,
`Ω₁`, `Ω₂`, `Γ` and `Ψ₇b`.

`Basis26.exists_fourthRowWithBasis26Law` prescribes only the eight live `K₄` rows of the fourth
matrix (the rows read by the live variables of `λ₄` in equation (29)). Lemma 7.3 also needs six
static rows of the same matrix, the `t`-window `r24, Δ_{[2:m]}, Ω₁, Ω₂, Γ, Ψ₇b`, so the two
prescriptions cannot be chosen independently.

This file chooses both together, using
`exists_fullRowRankMap_liveProjection_eq_comp_withStatic` (a full-row-rank map with prescribed
live projection and prescribed static rows), applied to the row-4 static family given by
`Basis26.RoutingData.exists_fourthQtStaticFamily_of_triangular`.

## Row layout

`termTwoFourthRowK4SourceRow` places the eight
`K₄` roles in the last `k4Total` rows of `Fin i`.  The six `Qt` roles go
immediately before them, in the window order fixed by
`FinePartition.FourthRowRank.termTwoRankBlockCount`

    (r24 + Δtail + Ω₁ + Ω₂ + Γ + Ψ₇b) + k4Total ≤ i

Note that `Γ` sits between `Ω₂` and `Ψ₇b`, whereas `Basis26.RoutingData.FourthQtStaticIndex`
carries it as the outer `Sum.inr` summand; `termTwoFourthRowQtWindowOffset`
performs that reordering.  This is the layout used by
`MainTheorem.Eq30.m4HoistedPrivateShift_exists_append`, whose `Fin.append`
target is `[zeros] ++ [Qt window] ++ [K₄ window]`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-! ### The `Qt` window layout -/

/-- Offset of a row-4 `Qt` static role inside the `t`-window, in the paper's
window order `r24, Δ_{[2:m]}, Ω₁, Ω₂, Γ, Ψ₇b`.

The `Γ` slot is the outer `Sum.inr` of `Basis26.RoutingData.FourthQtStaticIndex`
but sits fifth in the window, so this function is where the two orders are
reconciled. -/
def termTwoFourthRowQtWindowOffset
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ} :
    FourthInputQtStaticIndex r24 deltaTail omega1 omega2 psi7b ⊕ Fin gamma → ℕ
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) => j.val
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) => r24 + j.val
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) => r24 + deltaTail + j.val
  | Sum.inl (Sum.inl (Sum.inr j)) => r24 + deltaTail + omega1 + j.val
  | Sum.inl (Sum.inr j) =>
      r24 + deltaTail + omega1 + omega2 + gamma + j.val
  | Sum.inr j => r24 + deltaTail + omega1 + omega2 + j.val

/-- Every `Qt` role offset lies in the `t`-window. -/
theorem termTwoFourthRowQtWindowOffset_lt_total
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ}
    (k : FourthInputQtStaticIndex r24 deltaTail omega1 omega2 psi7b ⊕
      Fin gamma) :
    termTwoFourthRowQtWindowOffset (gamma := gamma) k <
      r24 + deltaTail + omega1 + omega2 + gamma + psi7b := by
  rcases k with ((((j | j) | j) | j) | j) | j <;>
    · have := j.isLt
      simp only [termTwoFourthRowQtWindowOffset]
      omega

/-- The `Qt` role offsets are pairwise distinct. -/
theorem termTwoFourthRowQtWindowOffset_injective
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ} :
    Function.Injective
      (termTwoFourthRowQtWindowOffset (r24 := r24) (deltaTail := deltaTail)
        (omega1 := omega1) (omega2 := omega2) (gamma := gamma)
        (psi7b := psi7b)) := by
  intro a b h
  rcases a with ((((j | j) | j) | j) | j) | j <;>
    rcases b with ((((k | k) | k) | k) | k) | k <;>
      · have hj := j.isLt
        have hk := k.isLt
        simp only [termTwoFourthRowQtWindowOffset, Sum.inl.injEq,
          Sum.inr.injEq] at h ⊢
        omega

/-- The source row occupied by a fourth-row `Qt` static role: the `t`-window
sits immediately before the eight `K₄` rows at the tail of `Fin i`. -/
def termTwoFourthRowQtSourceRow
    {i r24 deltaTail omega1 omega2 gamma psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (hfit :
      (r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
          ((sigma1 + sigma3 + phi5 + psi7a) +
            (sigma2 + sigma4 + phi6 + delta1)) ≤ i)
    (k : FourthInputQtStaticIndex r24 deltaTail omega1 omega2 psi7b ⊕
      Fin gamma) : Fin i :=
  ⟨i - ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
          ((sigma1 + sigma3 + phi5 + psi7a) +
            (sigma2 + sigma4 + phi6 + delta1))) +
      termTwoFourthRowQtWindowOffset k,
    by
      have hk := termTwoFourthRowQtWindowOffset_lt_total (gamma := gamma) k
      omega⟩

/-- The `Qt` static rows are pairwise distinct. -/
theorem termTwoFourthRowQtSourceRow_injective
    {i r24 deltaTail omega1 omega2 gamma psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (hfit :
      (r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
          ((sigma1 + sigma3 + phi5 + psi7a) +
            (sigma2 + sigma4 + phi6 + delta1)) ≤ i) :
    Function.Injective
      (termTwoFourthRowQtSourceRow (sigma1 := sigma1) (sigma2 := sigma2)
        (sigma3 := sigma3) (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
        (psi7a := psi7a) (delta1 := delta1) hfit) := by
  intro a b hab
  apply termTwoFourthRowQtWindowOffset_injective
  have hv := congrArg Fin.val hab
  dsimp only [termTwoFourthRowQtSourceRow] at hv
  omega

/-- The `Qt` window and the `K₄` window are disjoint.  The `K₄` roles
occupy the last `k4Total` rows; every `Qt` role is strictly before them. -/
theorem termTwoFourthRowQtK4SourceRow_injective
    {i r24 deltaTail omega1 omega2 gamma psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (hfit :
      (sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1) ≤ i)
    (hfitQt :
      (r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
          ((sigma1 + sigma3 + phi5 + psi7a) +
            (sigma2 + sigma4 + phi6 + delta1)) ≤ i) :
    Function.Injective
      (Sum.elim
        (termTwoFourthRowK4SourceRow (sigma1 := sigma1) (sigma2 := sigma2)
          (sigma3 := sigma3) (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
          (psi7a := psi7a) (delta1 := delta1) hfit)
        (termTwoFourthRowQtSourceRow (r24 := r24) (deltaTail := deltaTail)
          (omega1 := omega1) (omega2 := omega2) (gamma := gamma)
          (psi7b := psi7b) hfitQt)) := by
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (termTwoFourthRowK4SourceRow_injective hfit hab)
  · -- A `K₄` row is at or after `i - k4Total`; a `Qt` row is strictly before.
    exfalso
    simp only [Sum.elim_inl, Sum.elim_inr] at hab
    have hv := congrArg Fin.val hab
    simp only [termTwoFourthRowK4SourceRow,
      termTwoFourthRowQtSourceRow] at hv
    have hb := termTwoFourthRowQtWindowOffset_lt_total (gamma := gamma) b
    omega
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr] at hab
    have hv := congrArg Fin.val hab
    simp only [termTwoFourthRowK4SourceRow,
      termTwoFourthRowQtSourceRow] at hv
    have ha := termTwoFourthRowQtWindowOffset_lt_total (gamma := gamma) a
    omega
  · exact congrArg Sum.inr (termTwoFourthRowQtSourceRow_injective hfitQt hab)

/-! ### The joint choice -/

/-- The eq.-(26)-adapted fourth row, with both displays.

There is a single full-row-rank `C₄` (`C3` in the statement, at the 0-based index `3`) with the
same row space as `M₄` whose

* complete ambient live coefficient map is the paper `K₄` map read off the eight
  `K₄` source rows of `Term₂` (as in `Basis26.exists_fourthRowWithBasis26Law`), and
* complete basis-(26) static readout `data.fourthSelectedReadout` is the plain
  read-off of the six `t`-window source rows.

The two laws must be satisfied by one choice of `C₄`: they prescribe rows of the same matrix.

The construction (`exists_fullRowRankMap_liveProjection_eq_comp_withStatic`) installs the static
family as given and corrects the live rows by their own `theta` coordinates, so no row-4
analogue of row 1's `m1GammaBarInstalledRow` is needed. -/
theorem Basis26.exists_fourthRowWithBasis26LawAndQt
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (hS : S = (Basis26.source A hPairDis).sharedA2)
    (hH : H = (Basis26.source A hPairDis).finePartition)
    (hfit :
      (S.n1 + S.n3 + S.n5 + S.a7RangeRank H) +
          (S.n2 + S.n4 + S.n6 + Nat.card H.delta1) ≤ i)
    (hfitQt :
      (data.n1 + data.deltaTail + data.omega1 + data.omega2 + data.gamma +
            data.psi7b) +
          ((S.n1 + S.n3 + S.n5 + S.a7RangeRank H) +
            (S.n2 + S.n4 + S.n6 + Nat.card H.delta1)) ≤ i) :
    ∃ C3 : FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C3.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace ∧
        (Basis26.FourthRow.ambientLiveMap A hnormal hUsup S H).comp
            ((C3 : FullRowRankMap
                (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin i → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          (Basis26.FourthRow.k4Map S H).comp
            (LinearMap.funLeft F2 F2 (termTwoFourthRowK4SourceRow hfit)) ∧
        (data.fourthSelectedReadout).comp
            ((C3 : FullRowRankMap
                (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin i → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          LinearMap.funLeft F2 F2 (termTwoFourthRowQtSourceRow hfitQt) := by
  classical
  subst hS
  subst hH
  obtain ⟨Q, hQmem, hQlive, hQtheta⟩ :=
    data.exists_fourthQtStaticFamily_of_triangular
  obtain ⟨C3, hrs, hlive, htheta, -⟩ :=
    exists_fullRowRankMap_liveProjection_eq_comp_withStatic
      (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace
      (Basis26.FourthRow.ambientLiveMap A hnormal hUsup
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition)
      (Basis26.FourthRow.k4Map
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition)
      (Basis26.k4Map_injective
        (Basis26.source A hPairDis).sharedA2.n1
        (Basis26.source A hPairDis).sharedA2.n2
        (Basis26.source A hPairDis).sharedA2.n3
        (Basis26.source A hPairDis).sharedA2.n4
        (Basis26.source A hPairDis).sharedA2.n5
        (Basis26.source A hPairDis).sharedA2.n6
        ((Basis26.source A hPairDis).sharedA2.a7RangeRank
          (Basis26.source A hPairDis).finePartition)
        ((Basis26.source A hPairDis).sharedA2.a7ComplementRank
          (Basis26.source A hPairDis).finePartition)
        (Nat.card (Basis26.source A hPairDis).finePartition.delta1))
      (Basis26.FourthRow.ambientLiveMap_range A hnormal hUsup
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition)
      data.fourthSelectedReadout Q hQmem hQlive hQtheta
      (termTwoFourthRowK4SourceRow hfit)
      (termTwoFourthRowQtSourceRow hfitQt)
      (termTwoFourthRowQtK4SourceRow_injective hfit hfitQt)
      (Basis26.finrank_physicalRowSpace A 3)
  exact ⟨C3, hrs, hlive, htheta⟩

end Grassmann.Pseudorandom
