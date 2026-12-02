import Grassmann.Pseudorandom.Theorem215.Reindexing.StaticTailSourceSupportBound
import Grassmann.Pseudorandom.Basis26.Migrated.SecondThirdCoeff

/-!
# Common-ambient rows in static and live coordinates

From the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for Term₁ of the Cauchy–Schwarz bound (30), which pairs
`λ₁` (matrix `M₁`) with `λ₃` (`M₃`). *Static* coordinates are those held fixed in §7
(`CleanKAmbientStaticIndex`), *live* coordinates the variables of the `K_s` expansions
(`CleanKVariableIndex`). Row `s` of the common-ambient coefficient map is the coefficient map of
`M_{s+1}` (Lean indices are 0-based), so row 2 is `M₃`.

The function `termOneD1CommonAmbientSplitRowFactor` evaluates the zoom-level table at the image,
under row `s` of the common-ambient coefficient map, of a point given by its static and live
coordinates (split through `termOneReprSplit`). The file defines the M₃ fixed-static mass
`termOneD1M3FixedStaticSharedFrequencyMass` at a shared frequency `(W, Y, D)` (the Lemma 7.2
shared role block of equation (29)) and proves that its sum over shared frequencies is at most
the zoom-square mass. Here the `K₃TargetP` coordinates are the live coordinates read by the
`K₃` source of `λ₃` (`a_{Σ₁}, …, a_{Σ₄}` and the `p` copies of `(p+q)_{Δ₀'}`, `(p+q)_{Δ₀''}`,
`(p+q)_{Δ₁}`). It also gives the version of the row with the live coordinates split into the
`AYZ` block (the `a, y, z` copies of the Lemma A.2 blocks) and the `PQ` block (the `p, q`, and
`z_{Ψ₇a}` coordinates), the identification of the row with the basis (26) coefficient map
`reprCoeffMapFun s`, and the static/live split of a frequency combination.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
Row `s` of the Term₁ common ambient in static and live coordinates: the zoom-level table
`theorem213ZoomLevelTable F idx` at the image under
`commonAmbientCoeffMap (termOneCreprFin data) s` of the point with static coordinates `static`
and live coordinates `live`, assembled through `termOneReprSplit`. Its arguments are points,
not frequencies.
-/
noncomputable def termOneD1CommonAmbientSplitRowFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (termOneD1StaticIndex data) V)
    (live : HVertex (termOneD1LiveIndex data) V) : ℝ :=
  theorem213ZoomLevelTable F idx
    (tupleLinearMapAction
      (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
      (fun j => Sum.elim static live (termOneReprSplit data j)))

open Boolean
/-- The fixed-static M₃ square mass at a shared frequency `(W, Y, D)`: the sum, over the
`(Z, B)` frequency and over the live frequencies outside the `K₃TargetP` coordinates, of the
static average of the squared Fourier coefficient, in the live variables, of row 2 of
`termOneD1CommonAmbientSplitRowFactor`. The frequency on the `K₃TargetP` coordinates is the K₃
source `(W, Y, D, Z, B, S = 0, X = 0)` of the paper, `termOneK3SourceOfRoles` with zero private
left block. -/
noncomputable def termOneD1M3FixedStaticSharedFrequencyMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) : ℝ :=
  let zeroLeft :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 :=
    { Q := 0, N := 0, P := 0, T := 0 }
  ∑ freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4,
    ∑ complement :
        HVertex
          (eq29ClearedK3TargetPComplement data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1) V,
      Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          (fourierCoeff B
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              termOneD1CommonAmbientSplitRowFactor data F 2 static live)
          (eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.sigma3
              data.HN.carriers.sigma4 data.HN.carriers.phi5
              data.HN.carriers.phi6 data.HN.carriers.psi7a
              data.HN.carriers.d0Right data.HN.carriers.delta1
              (termOneK3SourceOfRoles data shared zeroLeft freq) complement)) ^ 2)

open Boolean
/-- The sum over shared frequencies of `termOneD1M3FixedStaticSharedFrequencyMass` is at most the
zoom-square mass `E_z[f(z)²]`. The frequencies it involves embed injectively into all live
frequencies, so the sum is part of the fixed-static Parseval mass of row 2, which equals the
zoom-square mass by `MainTheorem.Boundary.termOneCreprFin_fixedStaticParseval_eq_zoomAvgSq`. In
this bound the static coordinates are averaged before Parseval is applied. -/
theorem sum_termOneD1M3FixedStaticSharedFrequencyMass_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      termOneD1M3FixedStaticSharedFrequencyMass data B F shared) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let Live := termOneD1LiveIndex data
  let Comp :=
    eq29ClearedK3TargetPComplement data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1
  let weight : (Live → V) → ℝ := fun liveFreq =>
    Probability.avg
      (fun static : HVertex (termOneD1StaticIndex data) V =>
        (fourierCoeff B
          (fun live : HVertex (termOneD1LiveIndex data) V =>
            termOneD1CommonAmbientSplitRowFactor data F 2 static live)
          liveFreq) ^ 2)
  let embed :
      TermOneK3RoleSource (V := V) data × (Comp → V) → (Live → V) :=
    fun pair =>
      eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 pair.1.1 pair.2
  have hembed : Function.Injective embed := by
    intro x y hxy
    apply Prod.ext
    · apply Subtype.ext
      funext k
      have hk := congrFun hxy
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k)
      simpa only [embed,
        eq29ClearedK3TargetPAssemble_apply_target] using hk
    · funext k
      have hk := congrFun hxy k.1
      unfold embed eq29ClearedK3TargetPAssemble at hk
      simp [Equiv.sumCompl_symm_apply_of_neg k.2] at hk
      exact hk
  have hroles :
      (∑ shared :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        termOneD1M3FixedStaticSharedFrequencyMass data B F shared) =
        ∑ source : TermOneK3RoleSource (V := V) data,
          ∑ complement : Comp → V, weight (embed (source, complement)) := by
    let zeroLeft :
        Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 :=
      { Q := 0, N := 0, P := 0, T := 0 }
    unfold termOneD1M3FixedStaticSharedFrequencyMass
    exact (sum_termOneK3RoleSource_eq_sum_shared_freq data zeroLeft
      (fun source => ∑ complement : Comp → V,
        weight (embed (source, complement)))).symm
  let : Fintype (Comp → V) := inferInstance
  let : Fintype
      (TermOneK3RoleSource (V := V) data × (Comp → V)) :=
    instFintypeProd _ _
  rw [hroles]
  calc
    (∑ source : TermOneK3RoleSource (V := V) data,
        ∑ complement : Comp → V, weight (embed (source, complement))) =
        ∑ pair : TermOneK3RoleSource (V := V) data × (Comp → V),
          weight (embed pair) := by
      rw [Fintype.sum_prod_type]
    _ =
        ∑ liveFreq ∈
            (Finset.univ : Finset
              (TermOneK3RoleSource (V := V) data × (Comp → V))).image embed,
          weight liveFreq := by
      rw [Finset.sum_image]
      intro x _ y _ h
      exact hembed h
    _ ≤ ∑ liveFreq : Live → V, weight liveFreq := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ _
      · intro liveFreq _ _
        unfold weight
        exact Probability.avg_nonneg fun _ => sq_nonneg _
    _ = Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
      exact MainTheorem.Boundary.termOneCreprFin_fixedStaticParseval_eq_zoomAvgSq
        data B hB F 2

open Boolean
/--
`termOneD1CommonAmbientSplitRowFactor` with its live coordinates given by an assignment `ayz` to
the `A, Y, Z` blocks and an assignment `pq` to the `P, Q` blocks, combined through
`termOneD1LiveBlockEquiv`.
-/
noncomputable def termOneD1CommonAmbientSplitRowFactorBlocks
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (termOneD1StaticIndex data) V)
    (ayz : termOneD1AYZAssignment data V) (pq : termOneD1PQAssignment data V) : ℝ :=
  termOneD1CommonAmbientSplitRowFactor data F s static
    ((termOneD1LiveBlockEquiv data V).symm (ayz, pq))

open Boolean
/-- `termOneD1CommonAmbientSplitRowFactor data F s static live` is the zoom-level table at the
image under `reprCoeffMapFun s` of the point assembled from `static` and `live` through
`data.blockSplitEquiv`. -/
theorem termOneD1CommonAmbientSplitRowFactor_eq_repr
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (termOneD1StaticIndex data) V)
    (live : HVertex (termOneD1LiveIndex data) V) :
    termOneD1CommonAmbientSplitRowFactor data F s static live =
      theorem213ZoomLevelTable F idx
        (tupleLinearMapAction (data.reprCoeffMapFun s)
          (fun j => Sum.elim static live (data.blockSplitEquiv j))) := by
  unfold termOneD1CommonAmbientSplitRowFactor
  unfold MainTheorem.Boundary.commonAmbientCoeffMap termOneCreprFin
  let x : HVertex data.form18BasisIndex V :=
    fun j => Sum.elim static live (data.blockSplitEquiv j)
  have hx :
      (fun j => Sum.elim static live (termOneReprSplit data j)) =
        (Equiv.arrowCongr (termOneReprAmbientEquiv data) (Equiv.refl V)) x := by
    funext j
    simp [x, termOneReprSplit, termOneReprAmbientEquiv]
  rw [hx]
  rw [FullRowRankMap.tupleLinearMapAction_codomainEquivAction]
  rw [Basis26.NormalForm.coe_reprCoeffFullRowRankMap]


open Boolean
/-- For the coefficient map `reprCoeffMapFun s`, the frequency combination of a point assembled
from static and live parts is the sum of the static combination, through
`termOneD1StaticCoeffMap data s`, and the live combination, through `liveMap` (the live
coordinates of `reprCoeffMapFun s`, hypothesis `hlive`). -/
theorem frequencyCombination_reprCoeffMapFun_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A) (s : Fin 4)
    [Fintype data.form18BasisIndex]
    (liveMap : (Fin idx.1 → F2) →ₗ[F2] (termOneD1LiveIndex data → F2))
    (hlive : liveMap =
      (LinearMap.funLeft F2 F2
        (fun live => data.blockSplitEquiv.symm (Sum.inr live))).comp
        (data.reprCoeffMapFun s))
    (static : HVertex (termOneD1StaticIndex data) V)
    (live : HVertex (termOneD1LiveIndex data) V)
    (c : Fin idx.1 → F2) :
    frequencyCombination
        (fun j => Sum.elim static live (data.blockSplitEquiv j))
        (data.reprCoeffMapFun s c) =
      frequencyCombination static (termOneD1StaticCoeffMap data s c) +
        frequencyCombination live (liveMap c) := by
  let split : HVertex data.form18BasisIndex V :=
    fun j => Sum.elim static live (data.blockSplitEquiv j)
  change frequencyCombination split (data.reprCoeffMapFun s c) = _
  rw [frequencyCombination_comp_equiv data.blockSplitEquiv split]
  rw [termOneD1Coeff_split_apply data s liveMap hlive,
    frequencyCombination_sumCoordinateCombine (termOneD1StaticCoeffMap data s)
      liveMap]
  simp [split]

end Grassmann.Pseudorandom
