import Grassmann.Pseudorandom.Eq29.Fourier.K2TargetAssembly
import Grassmann.Pseudorandom.Theorem215.Reindexing.K3StaticPairFubiniDisintegration

/-!
# Lemma 7.3 of Khot–Minzer–Safra: the total `M₂` mass

Part of the formalization of Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), which bounds Term₂ of equation (30), the
term pairing the Fourier coefficients of `λ₄` (read through `M₄`) and `λ₂` (read through `M₂`).
The frequency blocks of equation (29) seen by `λ₂` are grouped into the shared roles
`(W,Z,P,Q)`, which `λ₄` also reads, and the residual roles `(D,S,X)`. This file defines the
`M₂` square mass at a fixed shared frequency `(W,Z,P,Q)`, summed over the whole residual tuple,
and proves that summing it over the shared frequencies gives the zoom-level square mass of row
`1` (Lean's index for the paper's `M₂`), by Parseval.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The `M₂` square mass at a fixed shared frequency `(W,Z,P,Q)`: the sum over the residual
tuple `(D,S,X)` and over the K2 coordinates outside the role blocks (`K₂` being the live input
block of `λ₂`) of the static average of the squared row-`1` (`M₂`) Fourier coefficient, with the
private-left roles set to zero. -/
noncomputable def termTwoD1M2PaperFixedStaticSharedFrequencyMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5
        data.HN.carriers.psi7a) : ℝ :=
  let zeroLeft :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6
        data.HN.carriers.delta1 :=
    { Y := 0, B := 0, T := 0, N := 0 }
  ∑ residual :
      Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
        data.HN.carriers.psi7a data.HN.carriers.delta1,
    ∑ complement :
        HVertex
          (eq29ClearedK2TargetComplement data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1) V,
      Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          (fourierCoeff B
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              termOneD1CommonAmbientSplitRowFactor data F 1 static live)
            (eq29ClearedK2TargetAssemble data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.sigma3
              data.HN.carriers.sigma4 data.HN.carriers.phi5
              data.HN.carriers.phi6 data.HN.carriers.psi7a
              data.HN.carriers.d0Right data.HN.carriers.delta1
              (Eq29.PaperFrequency.termTwoK2SourceOfRoles shared
                zeroLeft residual)
              complement)) ^ 2)

/-- Summed over the shared frequencies `(W,Z,P,Q)`, the `M₂` masses equal the average of the
squared zoom-level table, `‖f₌ᵢ‖₂²` (Parseval for row `1`, the paper's `M₂`, at fixed static
coordinates). -/
theorem sum_termTwoD1M2PaperFixedStaticSharedFrequencyMass_eq_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ shared :
        Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5
          data.HN.carriers.psi7a,
      termTwoD1M2PaperFixedStaticSharedFrequencyMass data B F shared) =
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let Live := termOneD1LiveIndex data
  let Comp :=
    eq29ClearedK2TargetComplement data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1
  let Shared :=
    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a
  let Residual :=
    Eq29.PaperFrequency.TermTwoResidual V data.HN.carriers.d0Right
      data.HN.carriers.psi7a data.HN.carriers.delta1
  let Source := Shared × Residual
  let zeroLeft :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6
        data.HN.carriers.delta1 :=
    { Y := 0, B := 0, T := 0, N := 0 }
  let weight : (Live → V) → ℝ := fun liveFreq =>
    Probability.avg
      (fun static : HVertex (termOneD1StaticIndex data) V =>
        (fourierCoeff B
          (fun live : HVertex (termOneD1LiveIndex data) V =>
            termOneD1CommonAmbientSplitRowFactor data F 1 static live)
          liveFreq) ^ 2)
  let embed : Source × (Comp → V) → (Live → V) := fun pair =>
    eq29ClearedK2TargetAssemble data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3
      data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1
      (Eq29.PaperFrequency.termTwoK2SourceOfRoles pair.1.1 zeroLeft
        pair.1.2)
      pair.2
  have hembed : Function.Injective embed := by
    intro x y hxy
    apply Prod.ext
    · apply
        Eq29.PaperFrequency.termTwoK2SourceOfRoles_injective_shared_residual
          zeroLeft
      funext k
      have hk := congrFun hxy
        (eq29ClearedK2Target
          (sigma2 := data.HN.carriers.sigma2)
          (sigma4 := data.HN.carriers.sigma4)
          (phi6 := data.HN.carriers.phi6) k)
      simpa only [embed, eq29ClearedK2TargetAssemble_apply_target]
        using hk
    · funext k
      have hk := congrFun hxy k.1
      unfold embed eq29ClearedK2TargetAssemble at hk
      simp [Equiv.sumCompl_symm_apply_of_neg k.2] at hk
      exact hk
  have hsurj : Function.Surjective embed := by
    intro liveFreq
    let selected : Eq29.ClearedK2Index data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V :=
      fun k => liveFreq
        (eq29ClearedK2Target
          (sigma2 := data.HN.carriers.sigma2)
          (sigma4 := data.HN.carriers.sigma4)
          (phi6 := data.HN.carriers.phi6) k)
    obtain ⟨source, hsource⟩ :=
      Eq29.PaperFrequency.termTwoK2SourceOfRoles_surjective zeroLeft selected
    let complement : Comp → V := fun k => liveFreq k.1
    refine ⟨(source, complement), ?_⟩
    funext live
    by_cases hlive :
        eq29ClearedK2TargetInRange data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.sigma3
          data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1 live
    · obtain ⟨k, rfl⟩ := hlive
      simp only [embed, eq29ClearedK2TargetAssemble_apply_target]
      exact congrFun hsource k
    · unfold embed eq29ClearedK2TargetAssemble
      simp [Equiv.sumCompl_symm_apply_of_neg hlive, complement]
  have hroles :
      (∑ shared : Shared,
        termTwoD1M2PaperFixedStaticSharedFrequencyMass data B F shared) =
        ∑ source : Source,
          ∑ complement : Comp → V, weight (embed (source, complement)) := by
    unfold termTwoD1M2PaperFixedStaticSharedFrequencyMass
    rw [Fintype.sum_prod_type]
  let : Fintype (Comp → V) := inferInstance
  let : Fintype (Source × (Comp → V)) := instFintypeProd _ _
  rw [hroles]
  calc
    (∑ source : Source,
        ∑ complement : Comp → V, weight (embed (source, complement))) =
        ∑ pair : Source × (Comp → V), weight (embed pair) := by
      exact (Fintype.sum_prod_type
        (fun pair : Source × (Comp → V) => weight (embed pair))).symm
    _ =
        ∑ liveFreq ∈
            (Finset.univ : Finset (Source × (Comp → V))).image embed,
          weight liveFreq := by
      rw [Finset.sum_image]
      intro x _ y _ h
      exact hembed h
    _ = ∑ liveFreq : Live → V, weight liveFreq := by
      rw [Finset.image_univ_of_surjective hsurj]
    _ = Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
      exact MainTheorem.Boundary.termOneCreprFin_fixedStaticParseval_eq_zoomAvgSq
        data B hB F 1

end Grassmann.Pseudorandom
