import Grassmann.Pseudorandom.Basis26.FirstRow.Display

/-!
# The private `Qt` rows of the first row of basis (26)

This file defines the private first-row `Qt` readout `Basis26.NormalForm.m1PhysicalQtSourceMap`
of the first coefficient map `data.HN.coeffMap 0` produced by Step 3 of the Section 5.5
construction in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*. The five non-pure-left blocks are read in the form-(18) basis; the `Γ̄` block is
read through the final pure-left coordinates. The readout is a coordinate projection onto a run
of consecutive input rows (`m1FirstRowPhysicalQtSourceRow`), whose unit vectors are mapped to
the selected first-row family.
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-- The private `Qt` readout of the first coefficient map: the form-(18) coordinates of the five
non-pure-left blocks, and the `Γ̄` coordinates read through the final pure-left coordinates
(`Basis26.physicalPureLeftReadout`) rather than as form-(18) coordinates. -/
noncomputable def Basis26.NormalForm.m1PhysicalQtSourceMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2]
      (FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
        data.HN.carriers.gammaBar → F2) :=
  LinearMap.pi fun q =>
    match q with
    | Sum.inl qPrefix =>
        (Finsupp.lapply
          (m1QtSourceCoord data.blockSplitEquiv (Sum.inl qPrefix))).comp
            (data.form18Basis.repr.toLinearMap.comp (data.HN.coeffMap 0))
    | Sum.inr gammaBar =>
        (LinearMap.proj
          (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar))).comp
            ((Basis26.physicalPureLeftReadout
              (NormalForm.step1PAmbientBasis A data.hnormal data.hUsup
                data.source.finePartition)
              data.source.finePartition).comp (data.HN.coeffMap 0))

/-- There is a map `ρ` to the input rows such that the private `Qt` readout is the coordinate
projection `LinearMap.funLeft F2 F2 ρ`, the coefficient map sends the unit vector at `ρ q` to
the selected first-row vector for `q`, and `ρ q` is the offset `firstInputQtOffset q` inside a
fixed block of consecutive rows. -/
theorem Basis26.NormalForm.m1FirstRowPhysicalQtSourceRowExists
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    ∃ ρ : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
        data.HN.carriers.gammaBar → Fin i,
      data.m1PhysicalQtSourceMap = LinearMap.funLeft F2 F2 ρ ∧
      (∀ q, data.HN.coeffMap 0 (Pi.single (ρ q) 1) =
        match q with
        | Sum.inl qPrefix =>
            data.form18Basis
              (m1QtSourceCoord data.blockSplitEquiv (Sum.inl qPrefix))
        | Sum.inr gammaBar =>
            m1GammaBarInstalledRow data.form18Basis data.blockSplitEquiv
              (Basis26.physicalPureLeftVector
                (NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup)
                data.source.finePartition
                (Sum.inr
                  (Fin.cast data.countsMatch.gammaBar_eq gammaBar)))) ∧
      ∀ q, (ρ q : ℕ) =
        (i - ((data.HN.carriers.n2 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) +
          (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right + data.HN.carriers.psi7a +
            data.HN.carriers.delta1 + data.HN.carriers.phi5 +
            data.HN.carriers.phi6))) + firstInputQtOffset q := by
  obtain ⟨ρ, hread, hselected, hpos⟩ :=
    data.m1FirstRowPhysicalQtSourceRowDisplay
  refine ⟨ρ, ?_, ?_, hpos⟩
  · apply LinearMap.ext
    intro T
    funext q
    rw [LinearMap.funLeft_apply]
    rcases q with qPrefix | gammaBar
    · change data.form18Basis.repr (data.HN.coeffMap 0 T)
          (m1QtSourceCoord data.blockSplitEquiv (Sum.inl qPrefix)) =
        T (ρ (Sum.inl qPrefix))
      exact hread T (Sum.inl qPrefix)
    · change Basis26.physicalPureLeftReadout
          (NormalForm.step1PAmbientBasis A data.hnormal data.hUsup
            data.source.finePartition)
          data.source.finePartition (data.HN.coeffMap 0 T)
            (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar)) =
        T (ρ (Sum.inr gammaBar))
      exact hread T (Sum.inr gammaBar)
  · intro q
    rcases q with qPrefix | gammaBar
    · exact hselected (Sum.inl qPrefix)
    · exact hselected (Sum.inr gammaBar)

/-- The input-row selector `ρ` of `m1FirstRowPhysicalQtSourceRowExists`, for the private
equation-(26) `Qt` family. -/
noncomputable def Basis26.NormalForm.m1FirstRowPhysicalQtSourceRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar → Fin i :=
  data.m1FirstRowPhysicalQtSourceRowExists.choose

theorem Basis26.NormalForm.m1PhysicalQtSourceMap_eq_funLeft
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.m1PhysicalQtSourceMap =
      LinearMap.funLeft F2 F2 data.m1FirstRowPhysicalQtSourceRow :=
  data.m1FirstRowPhysicalQtSourceRowExists.choose_spec.1

theorem Basis26.NormalForm.coeffMap_zero_single_m1FirstRowPhysicalQtSourceRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (q : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) :
    data.HN.coeffMap 0
        (Pi.single (data.m1FirstRowPhysicalQtSourceRow q) 1) =
      match q with
      | Sum.inl qPrefix =>
          data.form18Basis
            (m1QtSourceCoord data.blockSplitEquiv (Sum.inl qPrefix))
      | Sum.inr gammaBar =>
          m1GammaBarInstalledRow data.form18Basis data.blockSplitEquiv
            (Basis26.physicalPureLeftVector
              (NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup)
              data.source.finePartition
              (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq gammaBar))) :=
  data.m1FirstRowPhysicalQtSourceRowExists.choose_spec.2.1 q

theorem Basis26.NormalForm.m1FirstRowPhysicalQtSourceRow_val
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (q : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) :
    (data.m1FirstRowPhysicalQtSourceRow q : ℕ) =
      (i - ((data.HN.carriers.n2 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) +
        (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right + data.HN.carriers.psi7a +
          data.HN.carriers.delta1 + data.HN.carriers.phi5 +
          data.HN.carriers.phi6))) + firstInputQtOffset q :=
  data.m1FirstRowPhysicalQtSourceRowExists.choose_spec.2.2 q

end

end Grassmann.Pseudorandom
