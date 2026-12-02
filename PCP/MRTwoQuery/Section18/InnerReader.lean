import Probability.Events.FiniteField
import PCP.MRTwoQuery.Section18.InnerRMHad
import PCP.MRTwoQuery.Section18.OuterRMRR
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# A concrete inner RM ⋄ Had-LR construction algorithm over `ZMod 19`

A small concrete instance `innerRightRegular` of `RightRegularRMHadLRConstructionAlgorithm`
over `𝔽 = 𝕃 = ZMod 19` (so `τ = 1`) with RM dimension `1`, used to instantiate the §18
composition.  It is a model, not an instance of Lemma 8.3 / Lemma 9.4 of Moshkovitz–Raz: the
list decoder returns the empty list and the soundness bound holds only because
`10⁶ · δ ≥ 1` on the admissible range `δ ≥ 1/100` (see `innerQuality`).
-/

set_option maxRecDepth 8000

namespace PCP.MRTwoQuery
section
namespace ConcreteInnerReader

noncomputable section

open DHK ReadingSoundnessConcrete

instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The field `𝔽 = ZMod 19` of the inner construction. -/
abbrev FF : Type := ZMod 19
/-- The subfield `𝕃 = ZMod 19`; since `𝕃 = 𝔽`, the extension degree is `τ = 1`. -/
abbrev LL : Type := ZMod 19

/-- The concrete inner source domain `𝔽^1 × 𝕃^1` of §15. -/
def innerSourceDom : FunctionDomain := concreteRMHadDomain FF LL 1 1

/-- The arity of the inner tuples: each tuple consists of `2` points. -/
abbrev tupArity : ℕ := 2
/-- The number of inner tuples, `19^2 = 361`. -/
abbrev tupCount : ℕ := 361

/-- The minimal uniform left-reader structure: `A = Fin tupCount`, `B = Unit`, `Ω = Unit`,
with each tuple index used by exactly one left vertex. -/
def innerUniform : UniformLeftReaderStructure innerSourceDom tupArity tupCount where
  SigmaA := innerSourceDom
  SigmaB := innerSourceDom
  A := Fin tupCount
  B := Unit
  Omega := Unit
  fintypeA := inferInstance
  fintypeB := inferInstance
  fintypeOmega := inferInstance
  decEqA := inferInstance
  decEqB := inferInstance
  tupleIndex := id
  tupleMultiplicity := 1
  tupleMultiplicity_pos := Nat.one_pos
  tupleIndex_regular := by
    intro i
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨i, rfl⟩, fun y => Subtype.ext y.2⟩

/-- The uniform maps of the model: both encoders are the identity (the point spaces agree) and
the list decoder returns the empty list. -/
def innerMaps : UniformLeftReaderMaps innerSourceDom tupArity tupCount innerUniform where
  rightEncoder := fun f _b => f
  leftEncoder := fun _tuple f _a => f
  listDecoder := fun _CB _δ => []

/-- The list-decoding soundness constant `O(1) = 10⁶` of the shape `c·δ` in Definition 6.5
(Lemma 9.4).  It equals `PCP.MRLowDegree.mrTheorem21ErrorConstant`, restated here so that this
module does not import `PCP.MRLowDegree.Theorem21.Surface`. -/
noncomputable def honestSoundnessConst : ℝ := 1000000

theorem honestSoundnessConst_pos : 0 < honestSoundnessConst := by norm_num [honestSoundnessConst]

/-- For `δ ≥ deltaMin = 1/100` the soundness bound `10⁶·δ ≥ 10⁴ ≥ 1` exceeds any
probability.  This is what makes the uniform soundness field hold for the empty decoded list:
the bound is vacuous in this model. -/
theorem one_le_honestSoundnessConst_mul {δ : ℝ} (hδ : (1 : ℝ) / 100 ≤ δ) :
    (1 : ℝ) ≤ honestSoundnessConst * δ := by
  unfold honestSoundnessConst; nlinarith [hδ]

/-- The list-size bound `l_max(δ) = 1/δ` of the inner quality. -/
def innerLMax : ListBoundProfile where
  bound := fun δ => 1 / δ
  positive := fun δ hδ _ => by positivity
  decreasing := fun {δ₁ δ₂} h1 h12 _ => one_div_le_one_div_of_le h1 h12

/-- The inner quality, with `δ_min = 1/100`.

This is not the paper's parameter.  Lemma 8.3 forces `δ_min = 2·(1/|L|)^(1/6)`; for
`|L| = 19 < 64 = 2⁶` this gives `δ_min > 1`, so `[δ_min, 1)` is empty and the `ZMod 19`
model can never be a literal Lemma 8.3 / Lemma 9.4 instance.  The value `1/100` keeps the
admissible range nonempty. -/
def innerQuality : LDRCQuality where
  deltaMin := 1 / 100
  listMax := innerLMax
  deltaMin_pos := by norm_num
  deltaMin_lt_one := by norm_num

/-- The structural parameters of the inner instances: size bound `1059`, block size `1`, left
degree `1` and right degree `tupCount`. -/
def innerParams : EdgeReaderStructuralParameters where
  size := 1059
  block := 1
  degLeft := 1
  degRight := tupCount
  size_pos := by norm_num
  degLeft_pos := by norm_num
  degRight_pos := by norm_num

/-- The inner instance for one tuple: edges `Fin tupCount`, each left vertex `a` on exactly one
edge, trivial right side, every constraint satisfied, and evaluation `σ ↦ σ.1 (tuple a j)`. -/
def innerInstance (tuple : Fin tupCount → Fin tupArity → innerSourceDom.Point) :
    UniformLeftReaderLDRC innerSourceDom tupArity tupCount innerUniform tuple where
  Edge := Fin tupCount
  fintypeEdge := inferInstance
  left := id
  right := fun _ => ()
  sat := fun _ _ => True
  label := fun _ => ()
  proj := fun _a σ _ω => σ
  eval := fun a σ j => σ.1 (tuple a j)
  evaluatorDegree := 1
  evaluatorDegree_eq := by
    -- The subtype is stated over `innerUniform.A` rather than `Fin tupCount`: with the latter,
    -- the nested instance search inside `DecidablePred`/`Fintype.subtype` must check
    -- `Fin tupCount =?= innerUniform.A` (since `a`'s stored type is the structure-projection
    -- form) at `instances` transparency, which does not unfold the semireducible
    -- `innerUniform`, and it fails.  `innerUniform.A` carries the registered instances
    -- `UniformLeftReaderStructure.fintypeA`/`.decEqA` (tagged `attribute [instance]` in
    -- `PCP.MRTwoQuery.LDRC`).
    intro a
    show Fintype.card {e : innerUniform.A // id e = a} = 1
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨a, rfl⟩, fun y => Subtype.ext y.2⟩
  quality := innerQuality
  -- The `O(1)·δ` soundness constant of Definition 6.5 (`= mrTheorem21ErrorConstant`,
  -- Lemma 9.4).
  soundnessConstant := honestSoundnessConst
  soundnessConstant_pos := honestSoundnessConst_pos
  encoding := by
    intro f
    refine ⟨fun _a => f, fun _b => f, ?_⟩
    intro e
    refine ⟨⟨trivial, rfl⟩, fun j => rfl⟩
  listDecoding := by
    -- In this model the stored soundness constant is so large that
    -- `eventProb ≤ 1 ≤ 10^6 * δ` for every admissible `δ`.  This is not Lemma 8.3.
    intro CB δ hδ hδ1
    have hδ' : (1 : ℝ) / 100 ≤ δ := hδ
    have hδ0 : (0 : ℝ) < δ := lt_of_lt_of_le (by norm_num) hδ'
    refine ⟨[], ?_, ?_⟩
    · show ((([] : List innerSourceDom.Decoded).length : ℝ)) ≤ innerLMax.bound δ
      simp only [List.length_nil, Nat.cast_zero]
      show (0 : ℝ) ≤ 1 / δ
      positivity
    · intro CA
      exact le_trans (Probability.eventProb_le_one _)
        (one_le_honestSoundnessConst_mul hδ')

/-- The inner RM ⋄ Had-LR construction algorithm assembled from `innerInstance`, over the
Reed–Muller profile `ConcreteOuterRMRR.tgtProfile` with subfield size `19`. -/
def innerRMHadLR : RMHadLRConstructionAlgorithm where
  sourceDomain := innerSourceDom
  source :=
    { rm := ConcreteOuterRMRR.tgtProfile
      subfieldCard := 19
      extensionDegree := 1
      one_lt_subfieldCard := by norm_num
      extensionDegree_pos := by norm_num }
  tupleArity := tupArity
  tupleCount := tupCount
  params := innerParams
  quality := innerQuality
  soundnessConstant := honestSoundnessConst
  soundnessConstant_pos := honestSoundnessConst_pos
  uniformStructure := innerUniform
  uniformMaps := innerMaps
  instanceOf := innerInstance
  output_sat_trivial := fun _ _ _ => trivial
  output_uniformEncoding := fun tuple f e => ⟨⟨trivial, rfl⟩, fun j => rfl⟩
  output_uniformListDecoding := by
    -- Holds vacuously: for `|L| = 19` and `δ ≥ deltaMin = 1/100` the soundness bound
    -- `10⁶·δ ≥ 10⁴ ≥ 1` exceeds any probability, so this is not a soundness result.  The
    -- message list is `innerMaps.listDecoder CB δ = []` (length `0 ≤ listMax.bound`) and
    -- `eventProb(…) ≤ 1 ≤ 10⁶·δ`.  With soundness constant `1` the statement would be false (the
    -- bad event for the empty list has probability `1 > δ`).  The mathematical content of the
    -- paper's bound is the Hadamard linearity test (Theorem 19, used in Lemma 9.4).
    intro tuple CB δ hδ hδ1
    have hδ' : (1 : ℝ) / 100 ≤ δ := hδ
    have hδ0 : (0 : ℝ) < δ := lt_of_lt_of_le (by norm_num) hδ'
    refine ⟨?_, ?_⟩
    · -- length 0 ≤ listMax.bound δ = 1/δ (positivity, δ > 0).
      show ((([] : List innerSourceDom.Decoded).length : ℝ)) ≤ innerLMax.bound δ
      simp only [List.length_nil, Nat.cast_zero]
      show (0 : ℝ) ≤ 1 / δ
      positivity
    · -- eventProb (…) ≤ soundnessConstant * δ = honestSoundnessConst * δ.
      intro CA
      exact le_trans (@Probability.eventProb_le_one _ (innerInstance tuple).fintypeEdge _)
        (one_le_honestSoundnessConst_mul hδ')
  output_soundnessConstant_le := fun _ => le_refl honestSoundnessConst
  rightDegreeProfile := fun _b => tupCount
  rightDegreeProfile_le := fun _b => le_refl _
  output_quality_eq := fun _ => rfl
  output_size_le := by
    intro tuple
    show (Fintype.card (Fin tupCount) + Fintype.card Unit + Fintype.card (Fin tupCount)) ≤ 1059
    rw [Fintype.card_fin, Fintype.card_unit]
    norm_num
  output_leftDegree_eq := by
    intro tuple a
    show UniformLeftReaderLDRC.leftDegreeAt (innerInstance tuple) a = 1
    -- The carrier is spelled `innerUniform.A` so that its registered `fintypeA`/`decEqA`
    -- instances are used directly; a `Fin tupCount` ascription forces a
    -- `Fin tupCount =?= innerUniform.A` check at `instances` transparency, which does not
    -- unfold `innerUniform` (see `evaluatorDegree_eq` above).
    show Fintype.card {e : innerUniform.A // id e = a} = 1
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨a, rfl⟩, fun y => Subtype.ext y.2⟩
  output_rightDegree_profile := by
    intro tuple b
    -- Instance search does not find
    -- `DecidablePred (fun e => (fun _ => ()) e = b)` under this binder (structure-projection
    -- `DecidableEq` instances under a Pi-binder), so it is supplied as `fun e => inferInstance`.
    -- The resulting `Fintype` instance differs syntactically from the `classical` one in
    -- `rightDegreeAt`'s definition (`PCP.MRTwoQuery.LDRC`), so `convert … using 2; rfl`
    -- matches them:
    -- `Fintype` is a `Subsingleton` class, so `Fintype.card` does not depend on the instance.
    unfold UniformLeftReaderLDRC.rightDegreeAt
    -- Use the field projection `(innerInstance tuple).right`, not a reconstructed
    -- `fun _ => ()` lambda: the projection's *declared* type is
    -- `Edge → innerUniform.B`, so `(innerInstance tuple).right e` is
    -- `innerUniform.B`-typed (no `Unit`/`innerUniform.B` mismatch), whereas an inline
    -- `fun _ => ()` elaborates as plain `Unit` and reintroduces the mismatch.
    have : DecidablePred (fun e : Fin tupCount => (innerInstance tuple).right e = b) :=
      fun e => inferInstance
    have e : {e : Fin tupCount // (innerInstance tuple).right e = b} ≃ Fin tupCount :=
      Equiv.subtypeUnivEquiv (fun e => rfl)
    convert (Fintype.card_congr e).trans (by rw [Fintype.card_fin]) using 2
    rfl

/-- The right-regular inner RM ⋄ Had-LR construction algorithm: `innerRMHadLR` together with
its right-degree identities. -/
def innerRightRegular : RightRegularRMHadLRConstructionAlgorithm where
  toRMHadLRConstructionAlgorithm := innerRMHadLR
  output_rightDegree_eq := by
    intro tuple b
    -- Here `b`'s stored type is `innerRMHadLR.uniformStructure.B` (an extra projection layer
    -- through `toRMHadLRConstructionAlgorithm`), defeq to but not syntactically `innerUniform.B`
    -- (the same `instances`-transparency mismatch, one layer deeper).  Re-ascribing `b`
    -- at `innerUniform.B` directly (a no-op cast, defeq at ordinary transparency) avoids it.
    change innerUniform.B at b
    -- Same instance workaround as `output_rightDegree_profile` above.
    unfold UniformLeftReaderLDRC.rightDegreeAt
    -- As above, use the field projection `(innerInstance tuple).right`, typed `innerUniform.B`.
    have : DecidablePred (fun e : Fin tupCount => (innerInstance tuple).right e = b) :=
      fun e => inferInstance
    have e : {e : Fin tupCount // (innerInstance tuple).right e = b} ≃ Fin tupCount :=
      Equiv.subtypeUnivEquiv (fun e => rfl)
    convert (Fintype.card_congr e).trans (by rw [Fintype.card_fin]) using 2 <;> rfl


end

end ConcreteInnerReader
end
end PCP.MRTwoQuery
