import Grassmann.Pseudorandom.NormalForm.Blocks.Count
import Grassmann.Pseudorandom.Basis26.SelectedCorrection
import Grassmann.Pseudorandom.Eq29.Carriers
import Grassmann.Pseudorandom.Eq29.FirstRow.Layout
import Grassmann.Pseudorandom.Eq29.FirstRow.BlockRouting

/-!
# Equation (26) coordinate indices

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5. It defines the
index layouts for the eq. (26) display of `M₁` used in Lemma 7.2 (the bound on `Term₁`, which
pairs `M₁` with `M₃`): the `K₁` tail offsets and source-row selector
`termOneFirstRowK1SourceRow` (`K₁` being the live variables of `M₁` in the §7 split, on which
`λ₁` is Fourier-expanded), the form-(18) source coordinates of the selected `Qt` roles (the
static coordinates of `M₁` averaged in the bound, the `t`-block of Lemma 3.20) and `K₁` roles,
and the corrected `GammaBar` row `m1GammaBarInstalledRow` (the row for the `u_{Γ̄}`
coordinates). It also
records how `dualFrequencyAction` behaves under a reindexing of the codomain.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- Reindexing the codomain of `M` along `e` commutes with `dualFrequencyAction`: the action of
`M` at `e.symm coord` is the action of the reindexed map at `coord`. -/
theorem dualFrequencyAction_reindex_codomain_apply
    {d : ℕ} {κ ι V : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommMonoid V] [Module F2 V] [Fintype ι] [DecidableEq ι]
    (e : Fin d ≃ ι) (M : (κ → F2) →ₗ[F2] (Fin d → F2)) (T : κ → V)
    (coord : ι) :
    dualFrequencyAction M T (e.symm coord) =
      dualFrequencyAction
        (((LinearEquiv.funCongrLeft F2 F2 e.symm).toLinearMap).comp M) T coord := by
  classical
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro k _
  simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-! ## Term-1 K₁ source-row layout

This section defines the K₁ tail offsets and source-row selector, the form-(18) source
coordinates of the selected roles, and the corrected `GammaBar` row of `M₁`, all expressed in
the Term-1 rank layout. -/

/-- The tail offset of each `K₁` source row within the Term-1 first-input rank tail.

For the eq. (26) display of `M₁`'s row, each of the seven `K₁` source columns of
`reprCoeffMapFun 0` reads a single ambient source row; this records where in the Term-1
rank-layout tail `((W ++ Y) ++ D) ++ (((Q₀ ++ N) ++ P) ++ T)` that row sits (its offset past the
free `s + t` prefix). The block order in the tail is `W(σ1) Y(σ2) D(d0R) Q₀(ψ7a) N(δ1) P(φ5) T(φ6)`;
the `K₁` index order is `Y1 Y2 Y5 Y6 P0 P0'' P1` with role targets `Y1↦W, Y2↦Y, Y5↦P, Y6↦T,
P0↦Q₀, P0''↦D, P1↦N`, which gives the offsets below. -/
def termOneFirstRowK1TailOffset
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → ℕ
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => i.val
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => sigma1 + i.val
  | Sum.inl (Sum.inl (Sum.inr i)) =>
      (sigma1 + sigma2 + d0Right) + psi7a + delta1 + i.val
  | Sum.inl (Sum.inr i) =>
      (sigma1 + sigma2 + d0Right) + psi7a + delta1 + phi5 + i.val
  | Sum.inr (Sum.inl (Sum.inl i)) => (sigma1 + sigma2 + d0Right) + i.val
  | Sum.inr (Sum.inl (Sum.inr i)) => (sigma1 + sigma2) + i.val
  | Sum.inr (Sum.inr i) => (sigma1 + sigma2 + d0Right) + psi7a + i.val

/-- Every `K₁` tail offset is strictly below the total first-row `K₁` count
`R = σ1+σ2+d0R+ψ7a+δ1+φ5+φ6`. -/
theorem termOneFirstRowK1TailOffset_lt_total
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (k : Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1) :
    termOneFirstRowK1TailOffset k <
      sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6 := by
  rcases k with (((j | j) | j) | j) | ((j | j) | j) <;>
    simp only [termOneFirstRowK1TailOffset] <;> omega

/-- Distinct `K₁` source slots occupy distinct Term-1 rank-tail offsets. -/
theorem termOneFirstRowK1TailOffset_injective
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Function.Injective
      (termOneFirstRowK1TailOffset
        (sigma1 := sigma1) (sigma2 := sigma2) (phi5 := phi5) (phi6 := phi6)
        (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)) := by
  intro a b h
  rcases a with (((j | j) | j) | j) | ((j | j) | j) <;>
    rcases b with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp only [termOneFirstRowK1TailOffset, Sum.inl.injEq, Sum.inr.injEq] at h ⊢ <;>
        omega

/-- The seven `K₁` source blocks are the complete final role tail of `M₁`'s first row, in the
paper's order `W,Y,D,Q,N,P,T`. -/
noncomputable def termOneFirstRowK1TailEquiv
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 ≃
      Fin (sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6) := by
  let f :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 →
        Fin (sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6) :=
    fun k => ⟨termOneFirstRowK1TailOffset k,
      termOneFirstRowK1TailOffset_lt_total k⟩
  refine Equiv.ofBijective f ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro a b h
    apply termOneFirstRowK1TailOffset_injective
    exact Fin.mk.inj h
  · simp [Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK1Index]
    omega

@[simp] theorem termOneFirstRowK1TailEquiv_apply
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (k : Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1) :
    (termOneFirstRowK1TailEquiv k : ℕ) = termOneFirstRowK1TailOffset k := by
  rfl

/-- The Term-1 rank-tail source-row selector `ρ`. Given `R ≤ i`, where
`R = σ1+σ2+d0R+ψ7a+δ1+φ5+φ6` is the total first-row `K₁` count, each `K₁` slot `k` reads the
ambient source row at position `(i − R) + termOneFirstRowK1TailOffset k : Fin i`. The bound
`< i` is `termOneFirstRowK1TailOffset_lt_total` combined with `R ≤ i`. -/
def termOneFirstRowK1SourceRow
    {i sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (hRi : sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6 ≤ i)
    (k : Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1) :
    Fin i :=
  ⟨(i - (sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6)) +
      termOneFirstRowK1TailOffset k,
    by have := termOneFirstRowK1TailOffset_lt_total k; omega⟩

/-- The `ρ`-selector's underlying natural number is exactly the Term-1 rank-tail
position `(i − R) + termOneFirstRowK1TailOffset k` (definitional). -/
theorem termOneFirstRowK1SourceRow_val
    {i sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (hRi : sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6 ≤ i)
    (k : Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1) :
    (termOneFirstRowK1SourceRow hRi k : ℕ) =
      (i - (sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6)) +
        termOneFirstRowK1TailOffset k :=
  rfl

/-- The `ρ`-selector is injective: distinct `K₁` slots read distinct source rows, since their
offsets are distinct (`termOneFirstRowK1TailOffset_injective`) and the base `i − R` is common. -/
theorem termOneFirstRowK1SourceRow_injective
    {i sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (hRi : sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6 ≤ i) :
    Function.Injective (termOneFirstRowK1SourceRow hRi) := by
  intro a b h
  apply termOneFirstRowK1TailOffset_injective
  have h2 := congrArg Fin.val h
  rw [termOneFirstRowK1SourceRow_val, termOneFirstRowK1SourceRow_val] at h2
  omega

/-- The form-(18) source coordinate assigned to a private first-row
`Qt` slot by the semantic equation-(26) ambient renaming. -/
def m1QtSourceCoord {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {g n0 n1 n2 n3 v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1
      sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (e : Eq29.AmbientSourceIndex A U ≃
      CleanKAmbientSplitIndex g (n0 + n1 + n2 + n3) v deltaTail omega1 omega2
        gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1)
    (q : FirstInputQtIndex n2 deltaTail omega1 omega2 v gammaBar) :
    Eq29.AmbientSourceIndex A U :=
  e.symm
    (firstInputRowCleanKTarget g (n0 + n1 + n2 + n3) v psi7a d0Right delta1
      deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4
      phi5 phi6
      (firstInputRowOfQt (g := g) (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
        (v := v) (d0Left := psi7a) (d0Right := d0Right) (delta1 := delta1)
        (deltaTail := deltaTail) (omega1 := omega1) (omega2 := omega2)
        (gamma := gamma) (gammaBar := gammaBar) (sigma1 := sigma1)
        (sigma2 := sigma2) (phi5 := phi5) (phi6 := phi6) q))

/-- The index type of the twelve non-`GammaBar` selected first-row role blocks in form-(18) naming:
the five private static `Qt` prefix batches and the seven cleared-`K₁` live blocks. This is the
form-(18) counterpart of `Basis26.RoutingData.NonGammaSelectedIndex`. -/
abbrev M1NonGammaSelectedIndex
    (n2 deltaTail omega1 omega2 v sigma1 sigma2 phi5 phi6 psi7a d0Right
      delta1 : ℕ) : Type :=
  ((((Fin n2 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2) ⊕ Fin v) ⊕
    Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1

/-- The form-(18) source coordinate assigned to each non-`GammaBar` selected first-row role. On
the `Qt` prefix it is `m1QtSourceCoord`; on the live `K₁` blocks it is the cleared-`K₁` target.
Under the hypothesis `form18Basis = migratedForm18Basis` these are the basis-(26) selected atoms
(`Basis26.RoutingData.genuineSelectedIndex`), which is why the `GammaBar` row is corrected
against this family. -/
def m1NonGammaSourceCoord {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {g n0 n1 n2 n3 v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1
      sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (e : Eq29.AmbientSourceIndex A U ≃
      CleanKAmbientSplitIndex g (n0 + n1 + n2 + n3) v deltaTail omega1 omega2
        gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1) :
    M1NonGammaSelectedIndex n2 deltaTail omega1 omega2 v sigma1 sigma2 phi5
        phi6 psi7a d0Right delta1 →
      Eq29.AmbientSourceIndex A U
  | Sum.inl q =>
      m1QtSourceCoord (n0 := n0) (n1 := n1) (n3 := n3) e (Sum.inl q)
  | Sum.inr k =>
      e.symm (Sum.inr (eq29ClearedK1Target (sigma3 := sigma3)
        (sigma4 := sigma4) k))

/-- The corrected `GammaBar` first row: the paper's final pure-left vector, corrected by
`selectedCorrection` against the selected atoms of the twelve non-`GammaBar` blocks of the
ambient basis `basis`.

It is a named definition, rather than `selectedCorrection basis (m1NonGammaSourceCoord e)`
written inline, so that the `Fintype` instance on the selected index type does not appear in
statements that mention it; otherwise the record field and the local display in the construction
differ by an instance argument that `simp` does not normalise. -/
noncomputable def m1GammaBarInstalledRow {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {g n0 n1 n2 n3 v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1
      sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (basis :
      Module.Basis (Eq29.AmbientSourceIndex A U) F2
        (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
    (e : Eq29.AmbientSourceIndex A U ≃
      CleanKAmbientSplitIndex g (n0 + n1 + n2 + n3) v deltaTail omega1 omega2
        gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    Fin (FullRowRankMap.fourRowSpaceDim A) → F2 :=
  selectedCorrection basis
    (m1NonGammaSourceCoord (n0 := n0) (n1 := n1) (n3 := n3) (sigma3 := sigma3)
      (sigma4 := sigma4) e) x

end

end Grassmann.Pseudorandom
