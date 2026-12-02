import Grassmann.Pseudorandom.Basis26.Genuine.SelectedAtoms
import Grassmann.Pseudorandom.Basis26.Migrated.MatchedPQ

/-!
# The `GammaBar` correction is invisible to the final pure-left readout

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5 (which use Lemmas
A.2 and A.3 of Appendix A).

`GammaBar` refers to the pure-left coordinates `u_{Γ̄}` (the `u` variables outside the pivots `Γ`
of `A₁₂`), and the *final pure-left readout* reads the `u` coordinates in the final `Γ`/`Γ̄`
basis obtained after §5.5 Step 3. The `GammaBar` first row used in the construction is not the
paper vector itself but

`m1GammaBarInstalledRow form18Basis blockSplitEquiv (physicalPureLeftVector …)`
`  = selectedCorrection form18Basis (m1NonGammaSourceCoord blockSplitEquiv) x`,

the paper's final pure-left vector corrected against the selected coordinates of the twelve
non-`GammaBar` blocks (the five `Qt` batches `r(1)∖r(3)`, `p_{Δ_[2:m]}`, `p_{Ω₁}`, `p_{Ω₂}`, `v`
and the seven live `K₁` blocks of `M₁`). The correction is needed (`GammaBar` is not a basis-(26)
atom, so the Kronecker law
of `Basis26.RoutingData.exists_physicalFirstRow_display` fails without it), but it is invisible
to the final Gamma/GammaBar readout: every subtracted term is a basis-(26) atom, and all five
families of those read zero there (`Grassmann.Pseudorandom.Basis26.Genuine.PureLeftVanishing`,
`Grassmann.Pseudorandom.Basis26.Genuine.SelectedAtoms`).

This file proves that fact at the level of `Basis26.NormalForm`
(`finalPureLeftAmbientReadout_m1GammaBarInstalledRow`); the `Basis26.RoutingData` version is
`Basis26.RoutingData.finalPureLeftAmbientReadout_genuineSelectedAtom`. The translation runs along
`Basis26.NormalForm.form18ToBasis26Index`, as in the proof in
`Grassmann.Pseudorandom.Basis26.Construction`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The `Qt` half of the family identification: the form-(18) name of a private `Qt` selected
role is sent by `form18ToBasis26Index` to the basis-(26) selected static atom. -/
theorem Basis26.NormalForm.form18ToBasis26Index_m1NonGammaSourceCoord_inl
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (q : ((((Fin data.HN.carriers.n2 ⊕ Fin data.HN.carriers.deltaTail) ⊕
        Fin data.HN.carriers.omega1) ⊕ Fin data.HN.carriers.omega2) ⊕
      Fin data.HN.carriers.v)) :
    data.form18ToBasis26Index
        (m1NonGammaSourceCoord (n0 := data.HN.carriers.n0)
          (n1 := data.HN.carriers.n1) (n3 := data.HN.carriers.n3)
          (sigma3 := data.HN.carriers.sigma3)
          (sigma4 := data.HN.carriers.sigma4) data.blockSplitEquiv
          (Sum.inl q)) =
      Sum.inl
        (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
          data.countsMatch.v_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq q) :=
  data.form18ToBasis26Index_m1QtSourceCoord q

/-- The live `K₁` half of the family identification: the form-(18) name of a cleared-`K₁`
selected role is sent by `form18ToBasis26Index` to the basis-(26) cleared-`K₁` atom. -/
theorem Basis26.NormalForm.form18ToBasis26Index_m1NonGammaSourceCoord_inr
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    data.form18ToBasis26Index
        (m1NonGammaSourceCoord (n0 := data.HN.carriers.n0)
          (n1 := data.HN.carriers.n1) (n3 := data.HN.carriers.n3)
          (sigma3 := data.HN.carriers.sigma3)
          (sigma4 := data.HN.carriers.sigma4) data.blockSplitEquiv
          (Sum.inr k)) =
      Sum.inr
        (eq29ClearedK1Target (sigma3 := data.source.sharedA2.n3)
          (sigma4 := data.source.sharedA2.n4)
          (Basis26.firstSelectedK1IndexEquiv data.countsMatch.sigma1_eq
            data.countsMatch.sigma2_eq data.countsMatch.phi5_eq
            data.countsMatch.phi6_eq data.countsMatch.psi7a_eq
            data.countsMatch.d0Right_eq data.countsMatch.delta1_eq k)) :=
  (data.form18ToBasis26Index_symm_inr
    (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
      (sigma4 := data.HN.carriers.sigma4) k)).trans
    (congrArg Sum.inr (data.liveIndexTransport_clearedK1Target k))

-- `maxRecDepth` is raised because unfolding the nested
-- `rcases`/`form18ToBasis26Index` case dispatch below exceeds the default
-- recursion depth.
set_option maxRecDepth 4000 in
/-- Every atom subtracted by the `GammaBar` correction reads zero in the final Gamma/GammaBar
basis. This is the `Basis26.NormalForm` version of
`Basis26.RoutingData.finalPureLeftAmbientReadout_genuineSelectedAtom`, along
`form18ToBasis26Index`. -/
theorem Basis26.NormalForm.finalPureLeftAmbientReadout_migratedSelectedAtom
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : M1NonGammaSelectedIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1) :
    Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
        data.source.finePartition
        (data.migratedForm18Basis
          (m1NonGammaSourceCoord (n0 := data.HN.carriers.n0)
            (n1 := data.HN.carriers.n1) (n3 := data.HN.carriers.n3)
            (sigma3 := data.HN.carriers.sigma3)
            (sigma4 := data.HN.carriers.sigma4) data.blockSplitEquiv s)) = 0 := by
  rw [Basis26.NormalForm.migratedForm18Basis_apply]
  rcases s with q | k
  · rw [data.form18ToBasis26Index_m1NonGammaSourceCoord_inl q]
    rcases q with (((q | q) | q) | q) | q
    · exact data.source.finalPureLeftAmbientReadout_firstKernelStaticBasis
        A hnormal data.hUsup _
    · exact data.source.finalPureLeftAmbientReadout_privatePStaticBasis
        A hnormal data.hUsup
        (Sum.inl (Sum.inl (Fin.cast data.countsMatch.deltaTail_eq q)))
    · exact data.source.finalPureLeftAmbientReadout_privatePStaticBasis
        A hnormal data.hUsup
        (Sum.inl (Sum.inr (Fin.cast data.countsMatch.omega1_eq q)))
    · exact data.source.finalPureLeftAmbientReadout_privatePStaticBasis
        A hnormal data.hUsup
        (Sum.inr (Fin.cast data.countsMatch.omega2_eq q))
    · exact data.source.finalPureLeftAmbientReadout_commonVStaticBasis
        A hnormal data.hUsup _
  · rw [data.form18ToBasis26Index_m1NonGammaSourceCoord_inr k]
    exact data.source.finalPureLeftAmbientReadout_k1Basis
      A hnormal data.hUsup _

/-- The `GammaBar` correction is invisible to the final pure-left readout: the readout of
`m1GammaBarInstalledRow … x` equals the readout of `x`. This is `map_selectedCorrection` applied
to the linear functional `Basis26.finalPureLeftAmbientReadout`, which vanishes on the selected
family by `finalPureLeftAmbientReadout_migratedSelectedAtom`. -/
theorem Basis26.NormalForm.finalPureLeftAmbientReadout_m1GammaBarInstalledRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
        data.source.finePartition
        (m1GammaBarInstalledRow data.migratedForm18Basis
          (n0 := data.HN.carriers.n0) (n1 := data.HN.carriers.n1)
          (n3 := data.HN.carriers.n3) (sigma3 := data.HN.carriers.sigma3)
          (sigma4 := data.HN.carriers.sigma4) data.blockSplitEquiv x) =
      Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
        data.source.finePartition x := by
  unfold m1GammaBarInstalledRow
  exact map_selectedCorrection _ _ _ _
    (fun s => data.finalPureLeftAmbientReadout_migratedSelectedAtom hnormal s)

end Grassmann.Pseudorandom
