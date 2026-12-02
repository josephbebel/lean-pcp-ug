import Grassmann.Pseudorandom.Eq30.FourthStep1.SemanticFrequency

/-!
# The Step-1 shear and the fourth-row static character

This file is part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006). Step 1 of §5.5
("`u`-variables can be absorbed into the pivot `p`-variables") is the ambient substitution
`p_i ↦ p_i + σ_i(u)`. On basis-(26) coefficient vectors it is
`Basis26.NormalForm.step1SemanticCoefficientEquivFun`, which is block triangular: it fixes every
live coefficient (`step1SemanticCoefficientEquivFun_live`; the live coordinates are the `K`
variables of §7) and adds to the pure-left (`u`) coordinates a correction read from the core-`p`
block (the matched `p` variables).

The main result, `MainTheorem.Eq30.hCharacter_step1FourthSemanticFrequency_split`, is the
corresponding identity for the character of the fourth-row (`M₄`) frequency:

```text
hCharacter B (step1 static frequency) a
  = hCharacter B (unsheared static frequency) (step1 static assignment reindex a)
  * hCharacter B (unsheared live   frequency) (step1 live shift a).
```

Two features of this identity matter for equation (30).

* The static factor is evaluated at `data.step1SemanticStaticAssignmentEquiv a`, not at `a`.
  Since `FinePartition.Step1.step1Value` vanishes on `Δ₀` and `Δ_{[2:m]}` and is the `A₈`/`A₁₀`
  pure-left content on `Δ₁` and `Ω₁ ⊕ Ω₂`, this reindexing translates exactly the `p_{Ω₁ ∪ Ω₂}`
  static coordinates (the `omegaP` half of the `outer` batch, which holds the static coordinates
  outside the `GammaBar`, `Psi7b` and private-`Δ` batches) by a linear functional of the
  pure-left (`u_Γ`, `u_{Γ̄}`) part of `a`; here `Γ` indexes the `A₁₂` pivots and `Γ̄` the other
  `u` variables. In unsheared coordinates this translation is why
  the final-`GammaBar` equality
  `MainTheorem.Eq30.finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq` does not apply, and it
  cannot be absorbed by reindexing the `outer` average: the `M₁` and `M₃` factors read
  `p_{Ω₁ ∪ Ω₂}` as well (equation (22) of the paper: `M₁x = g, r(1), v, p, u, y`,
  `M₃x = g, r(3), a, (p+q), u, w`), so the reindexing moves them too.
* The live factor is a translation supported on the `p_{Δ₁}` block, which is a `K4` Fourier
  coordinate of `λ₄`. Once the `K4` frequency is fixed it is a constant of modulus one; this is
  how the `Δ₁` half of the Step-1 correction is controlled by the `K4` equality hypothesis `hk4`
  of equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- `step1FourthSemanticSourceMap` is `step1SemanticCoefficientEquivFun` composed with
`fourthSemanticSourceMap`, as linear maps. -/
theorem Basis26.NormalForm.step1FourthSemanticSourceMap_eq_comp
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.step1FourthSemanticSourceMap =
      data.step1SemanticCoefficientEquivFun.toLinearMap.comp
        data.fourthSemanticSourceMap := by
  apply LinearMap.ext
  intro source
  exact data.step1FourthSemanticSourceMap_apply source

/-- `step1FourthSemanticFrequency` is the dual action of `step1SemanticCoefficientEquivFun` on
`fourthSemanticFrequency`. -/
theorem Basis26.NormalForm.step1FourthSemanticFrequency_eq_dualAction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    data.step1FourthSemanticFrequency target =
      dualFrequencyAction data.step1SemanticCoefficientEquivFun.toLinearMap
        (data.fourthSemanticFrequency target) := by
  classical
  unfold Basis26.NormalForm.step1FourthSemanticFrequency
    Basis26.NormalForm.fourthSemanticFrequency
  rw [dualFrequencyAction_comp]
  rw [data.step1FourthSemanticSourceMap_eq_comp]

/-- The character of the Step-1-sheared static fourth-row frequency at a static assignment `a` is
the character of the unsheared static frequency at `step1SemanticStaticAssignmentEquiv a`, times
the character of the unsheared live frequency at `step1SemanticLiveShift a`. -/
theorem MainTheorem.Eq30.hCharacter_step1FourthSemanticFrequency_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (a : HVertex (data.source.simultaneousStaticIndex A) V) :
    hCharacter B
        (fun static => data.step1FourthSemanticFrequency target
          (Sum.inl static)) a =
      hCharacter B
          (fun static => data.fourthSemanticFrequency target (Sum.inl static))
          (data.step1SemanticStaticAssignmentEquiv a) *
        hCharacter B
          (fun live => data.fourthSemanticFrequency target (Sum.inr live))
          (data.step1SemanticLiveShift a) := by
  classical
  have hzero :
      hCharacter B
          (fun live => data.step1FourthSemanticFrequency target (Sum.inr live))
          (0 : HVertex data.source.simultaneousLiveIndex V) = 1 :=
    hCharacter_zero_assignment B _
  have hsplit :
      hCharacter B (data.step1FourthSemanticFrequency target)
          (Sum.elim a (0 : HVertex data.source.simultaneousLiveIndex V)) =
        hCharacter B
          (fun static => data.step1FourthSemanticFrequency target
            (Sum.inl static)) a := by
    rw [hCharacter_sumElim, hzero, mul_one]
  rw [← hsplit]
  rw [data.step1FourthSemanticFrequency_eq_dualAction target]
  rw [← hCharacter_tupleLinearMapAction]
  rw [data.step1SemanticAssignmentAction_eq a 0]
  rw [add_zero]
  rw [hCharacter_sumElim]

end Grassmann.Pseudorandom
