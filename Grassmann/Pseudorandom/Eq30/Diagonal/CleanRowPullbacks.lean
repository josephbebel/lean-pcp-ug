import Grassmann.Pseudorandom.Theorem215.TermOneD1.CommonAmbientSplitRowFactor

/-!
# The first and third row factors as functions of their `K₁`, `K₃` variables

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`; the *static*
coordinates are the others. With the form-(18) static coordinates fixed, the first and third row
factors `f_{=i}(M₁x)`, `f_{=i}(M₃x)` depend on the live coordinates only through their `K₁` and `K₃`
variables: each is the pullback of the restriction `λ₁` (resp. `λ₃`) along the cleared equation-(29)
map `eq29ClearedK1Map` (resp. its `K₃` analogue), where *cleared* means with the `σ(·)` shifts
removed.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The `K₁` variables `y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}, p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}` of the first
row, at the block counts of `data.HN.carriers` (the counts `sigma1`, `sigma2` are used for
`|Φ₁| = |Σ₁|` and `|Φ₂| = |Σ₂|`, and `psi7a` for `|Δ₀'| = |Ψ₇a|`). -/
abbrev MainTheorem.Eq30.FirstLiveSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1

/-- The restriction `λ₁` of the first row factor: the zoom-level table of `F` at the static part
`static` plus the image of the `K₁` variables `source` under `m1K1SourceMap`. -/
noncomputable def MainTheorem.Eq30.firstRestrictedFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) [Fintype data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (source : HVertex (MainTheorem.Eq30.FirstLiveSource data) V) : ℝ :=
  theorem213ZoomLevelTable F idx
    (fun k =>
      tupleLinearMapAction (termOneD1StaticCoeffMap data 0) static k +
        tupleLinearMapAction data.m1K1SourceMap source k)

/-- Under `hb : form18Basis = migratedForm18Basis`, the first form-(18) row factor at static part
`static` and live part `live` is `firstRestrictedFactor` evaluated at the `K₁` variables obtained
from `live` by the cleared equation-(29) map `eq29ClearedK1Map`. -/
theorem MainTheorem.Eq30.firstRowFactor_eq_cleanPullback
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb : data.form18Basis = data.migratedForm18Basis)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (live : HVertex (termOneD1LiveIndex data) V) :
    termOneD1CommonAmbientSplitRowFactor data F 0 static live =
      MainTheorem.Eq30.firstRestrictedFactor data F static
        (tupleLinearMapAction
          (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.phi5 data.HN.carriers.phi6
            data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1) live) := by
  rw [termOneD1CommonAmbientSplitRowFactor_eq_repr]
  unfold MainTheorem.Eq30.firstRestrictedFactor
  apply congrArg (theorem213ZoomLevelTable F idx)
  funext k
  change frequencyCombination
      (fun j => Sum.elim static live (data.blockSplitEquiv j))
        (data.reprCoeffMapFun 0 (Pi.single k 1)) = _
  rw [frequencyCombination_reprCoeffMapFun_split
    data 0 data.m1LiveCoeffMap rfl]
  rw [m1LiveCoeffMap_eq_K1Map_comp A data (Basis26.readsM1Block_of_migrated data hb)]
  rw [tupleLinearMapAction_comp]
  rfl

/-- The `K₃` variables `a_{Σ₁}, a_{Σ₂}, a_{Σ₃}, a_{Σ₄}, (p+q)_{Δ₀'}, (p+q)_{Δ₀''}, (p+q)_{Δ₁}` of
the third row, at the block counts of `data.HN.carriers`. -/
abbrev MainTheorem.Eq30.ThirdLiveSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1

/-- The restriction `λ₃` of the third row factor: the zoom-level table of `F` at the static part
plus the image of the `K₃` variables. -/
noncomputable def MainTheorem.Eq30.thirdRestrictedFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) [Fintype data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (source : HVertex (MainTheorem.Eq30.ThirdLiveSource data) V) : ℝ :=
  theorem213ZoomLevelTable F idx
    (fun k =>
      tupleLinearMapAction (termOneD1StaticCoeffMap data 2) static k +
        tupleLinearMapAction data.m3K3SourceMap source k)

/-- Under `hb : form18Basis = migratedForm18Basis`, the third form-(18) row factor at fixed static
part is `thirdRestrictedFactor` evaluated at the `K₃` variables obtained from the live part by the
cleared equation-(29) `K₃` map. -/
theorem MainTheorem.Eq30.thirdRowFactor_eq_cleanPullback
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb : data.form18Basis = data.migratedForm18Basis)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (live : HVertex (termOneD1LiveIndex data) V) :
    termOneD1CommonAmbientSplitRowFactor data F 2 static live =
      MainTheorem.Eq30.thirdRestrictedFactor data F static
        (tupleLinearMapAction
          (eq29ClearedK3Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.phi5 data.HN.carriers.phi6
            data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1) live) := by
  rw [termOneD1CommonAmbientSplitRowFactor_eq_repr]
  unfold MainTheorem.Eq30.thirdRestrictedFactor
  apply congrArg (theorem213ZoomLevelTable F idx)
  funext k
  change frequencyCombination
      (fun j => Sum.elim static live (data.blockSplitEquiv j))
        (data.reprCoeffMapFun 2 (Pi.single k 1)) = _
  rw [frequencyCombination_reprCoeffMapFun_split
    data 2 data.m3LiveCoeffMap rfl]
  rw [m3LiveCoeffMap_eq_K3Map_comp data
      (Basis26.readsM3Block_of_migrated data hb)]
  rw [tupleLinearMapAction_comp]
  rfl

end Grassmann.Pseudorandom
