import UniqueGames.ConstantRegime.ShortCodeUG.Composition.Size

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Composition.FixedParameterSize

Scalar size bounds for the outer-composed real-chain shortcode UG construction.

`LongCodeVerifierShortCodeUGOuterCompositionSize` bounds the output by the outer size and the
selected inner parameters.  This file packages those componentwise bounds into one scalar bound,
and proves the monotonicity needed to replace the selected inner parameters by fixed upper bounds.

This is intentionally a fixed-parameter size interface, not yet a polynomial-time theorem: the
current denominator-cleared shortcode bound still has the long-code expansion in the exposed
outer dimension.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- One scalar bound combining vertices, samples, alphabet size, and denominator size. -/
def longCodeRealChainUGConstantParameterOuterSizeBound (N q ρden : ℕ) : ℕ :=
  max (longCodeRealChainUGVertexOuterSizeBound N q)
    (max (longCodeRealChainUGEdgeOuterSizeBound N q)
      (max q (longCodeRealChainUGCommonDenOuterSizeBound N q ρden)))

theorem longCodeRealChainUGVertexOuterSizeBound_mono_q
    {N q qMax : ℕ} (hq : q ≤ qMax) :
    longCodeRealChainUGVertexOuterSizeBound N q
      ≤ longCodeRealChainUGVertexOuterSizeBound N qMax := by
  unfold longCodeRealChainUGVertexOuterSizeBound
  exact Nat.mul_le_mul_left N (Nat.pow_le_pow_left hq N)

theorem longCodeRealChainUGEdgeOuterSizeBound_mono_q
    {N q qMax : ℕ} (hq : q ≤ qMax) :
    longCodeRealChainUGEdgeOuterSizeBound N q
      ≤ longCodeRealChainUGEdgeOuterSizeBound N qMax := by
  unfold longCodeRealChainUGEdgeOuterSizeBound
  have hpow : q ^ (N + 1) ≤ qMax ^ (N + 1) :=
    Nat.pow_le_pow_left hq (N + 1)
  exact
    Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul le_rfl hpow)
        hpow)
      le_rfl

theorem longCodeRealChainUGCommonDenOuterSizeBound_mono_inner
    {N q qMax ρden ρdenMax : ℕ}
    (hN : 0 < N) (hqpos : 0 < q) (hρpos : 0 < ρden)
    (hq : q ≤ qMax) (hρ : ρden ≤ ρdenMax) :
    longCodeRealChainUGCommonDenOuterSizeBound N q ρden
      ≤ longCodeRealChainUGCommonDenOuterSizeBound N qMax ρdenMax := by
  have hqMax_pos : 0 < qMax := lt_of_lt_of_le hqpos hq
  have hρdenMax_pos : 0 < ρdenMax := lt_of_lt_of_le hρpos hρ
  have hcoord :
      ρden * (ρden * q) ≤ ρdenMax * (ρdenMax * qMax) :=
    Nat.mul_le_mul hρ (Nat.mul_le_mul hρ hq)
  have hcoordMax_pos : 0 < ρdenMax * (ρdenMax * qMax) :=
    Nat.mul_pos hρdenMax_pos (Nat.mul_pos hρdenMax_pos hqMax_pos)
  have hkernel :
      (ρden * (ρden * q)) ^ (N + 1)
        ≤ (ρdenMax * (ρdenMax * qMax)) ^ (N + 1) :=
    Nat.pow_le_pow_left hcoord (N + 1)
  have hqpow : q ^ (N + 1) ≤ qMax ^ (N + 1) :=
    Nat.pow_le_pow_left hq (N + 1)
  have hbase :
      (ρden * (ρden * q)) ^ (N + 1) * N * q ^ (N + 1) * N ^ 2
        ≤
      (ρdenMax * (ρdenMax * qMax)) ^ (N + 1) * N * qMax ^ (N + 1) * N ^ 2 := by
    exact
      Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul hkernel le_rfl)
          hqpow)
        le_rfl
  have hexp :
      q ^ (N + 1) * q ^ (N + 1)
        ≤ qMax ^ (N + 1) * qMax ^ (N + 1) :=
    Nat.mul_le_mul hqpow hqpow
  have hbaseMax_pos :
      0 <
        (ρdenMax * (ρdenMax * qMax)) ^ (N + 1) *
          N * qMax ^ (N + 1) * N ^ 2 := by
    have hkernelMax : 0 < (ρdenMax * (ρdenMax * qMax)) ^ (N + 1) :=
      pow_pos hcoordMax_pos (N + 1)
    have hqMaxPow : 0 < qMax ^ (N + 1) :=
      pow_pos hqMax_pos (N + 1)
    have hN2 : 0 < N ^ 2 :=
      pow_pos hN 2
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hkernelMax hN) hqMaxPow) hN2
  unfold longCodeRealChainUGCommonDenOuterSizeBound
  exact
    (Nat.pow_le_pow_left hbase
      (q ^ (N + 1) * q ^ (N + 1))).trans
      (Nat.pow_le_pow_right hbaseMax_pos hexp)

/-- Final output bounds compressed into one scalar size bound. -/
structure LongCodeRealChainUGGapOutputScalarSizeBounds
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) (B : ℕ) : Prop where
  sizeAndWeight : LongCodeRealChainUGGapOutputSizeAndWeightBounds out
  vertexCardBound :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card
        (LongCodeShortCodeVertex (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G)
      ≤ B
  edgeCardBound :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card (LongCodeVerifierSample (q := (out.q : ℕ)) out.outer.G)
      ≤ B
  labelCardBound :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card (LongCodeValue (out.q : ℕ)) ≤ B
  commonDenBound :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    letI : NeZero out.outer.D := out.outer.hD
    letI : Nonempty out.outer.G.U := out.outer.hU
    longCodeVerifierShortCodeCommonDen
        (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ
      ≤ B

theorem longCodeRealChainUGGapOutput_finalSizeBounds_toScalar
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) {N : ℕ}
    (hfinal : LongCodeRealChainUGGapOutputFinalSizeBounds out N) :
    LongCodeRealChainUGGapOutputScalarSizeBounds out
      (longCodeRealChainUGConstantParameterOuterSizeBound N (out.q : ℕ) out.ρ.den) := by
  let : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
  let : NeZero out.outer.D := out.outer.hD
  let : Nonempty out.outer.G.U := out.outer.hU
  let vertexBound := longCodeRealChainUGVertexOuterSizeBound N (out.q : ℕ)
  let edgeBound := longCodeRealChainUGEdgeOuterSizeBound N (out.q : ℕ)
  let commonBound := longCodeRealChainUGCommonDenOuterSizeBound N (out.q : ℕ) out.ρ.den
  have hvertex :
      Fintype.card
          (LongCodeShortCodeVertex (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G)
        ≤
      longCodeRealChainUGConstantParameterOuterSizeBound N (out.q : ℕ) out.ρ.den :=
    hfinal.vertexCardBound.trans (le_max_left vertexBound (max edgeBound (max (out.q : ℕ) commonBound)))
  have hedge :
      Fintype.card (LongCodeVerifierSample (q := (out.q : ℕ)) out.outer.G)
        ≤
      longCodeRealChainUGConstantParameterOuterSizeBound N (out.q : ℕ) out.ρ.den := by
    exact
      hfinal.edgeCardBound.trans
        ((le_max_left edgeBound (max (out.q : ℕ) commonBound)).trans
          (le_max_right vertexBound (max edgeBound (max (out.q : ℕ) commonBound))))
  have hlabel :
      Fintype.card (LongCodeValue (out.q : ℕ))
        ≤
      longCodeRealChainUGConstantParameterOuterSizeBound N (out.q : ℕ) out.ρ.den := by
    rw [hfinal.labelCard]
    exact
      (le_max_left (out.q : ℕ) commonBound).trans
        ((le_max_right edgeBound (max (out.q : ℕ) commonBound)).trans
          (le_max_right vertexBound (max edgeBound (max (out.q : ℕ) commonBound))))
  have hcommon :
      longCodeVerifierShortCodeCommonDen
          (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ
        ≤
      longCodeRealChainUGConstantParameterOuterSizeBound N (out.q : ℕ) out.ρ.den := by
    exact
      hfinal.commonDenBound.trans
        ((le_max_right (out.q : ℕ) commonBound).trans
          ((le_max_right edgeBound (max (out.q : ℕ) commonBound)).trans
            (le_max_right vertexBound (max edgeBound (max (out.q : ℕ) commonBound)))))
  exact
    { sizeAndWeight := hfinal.sizeAndWeight
      vertexCardBound := hvertex
      edgeCardBound := hedge
      labelCardBound := hlabel
      commonDenBound := hcommon }

theorem longCodeRealChainUGGapOutput_finalSizeBounds_toFixedParameterScalar
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) {N qMax ρdenMax : ℕ}
    (hN : 0 < N) (hq : (out.q : ℕ) ≤ qMax) (hρ : out.ρ.den ≤ ρdenMax)
    (hfinal : LongCodeRealChainUGGapOutputFinalSizeBounds out N) :
    LongCodeRealChainUGGapOutputScalarSizeBounds out
      (longCodeRealChainUGConstantParameterOuterSizeBound N qMax ρdenMax) := by
  let : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
  let : NeZero out.outer.D := out.outer.hD
  let : Nonempty out.outer.G.U := out.outer.hU
  have hqpos : 0 < (out.q : ℕ) := out.q.pos
  have hρpos : 0 < out.ρ.den := Rat.den_pos out.ρ
  let vertexBound := longCodeRealChainUGVertexOuterSizeBound N qMax
  let edgeBound := longCodeRealChainUGEdgeOuterSizeBound N qMax
  let commonBound := longCodeRealChainUGCommonDenOuterSizeBound N qMax ρdenMax
  have hvertexOuter :
      longCodeRealChainUGVertexOuterSizeBound N (out.q : ℕ)
        ≤ longCodeRealChainUGVertexOuterSizeBound N qMax :=
    longCodeRealChainUGVertexOuterSizeBound_mono_q hq
  have hedgeOuter :
      longCodeRealChainUGEdgeOuterSizeBound N (out.q : ℕ)
        ≤ longCodeRealChainUGEdgeOuterSizeBound N qMax :=
    longCodeRealChainUGEdgeOuterSizeBound_mono_q hq
  have hcommonOuter :
      longCodeRealChainUGCommonDenOuterSizeBound N (out.q : ℕ) out.ρ.den
        ≤ longCodeRealChainUGCommonDenOuterSizeBound N qMax ρdenMax :=
    longCodeRealChainUGCommonDenOuterSizeBound_mono_inner hN hqpos hρpos hq hρ
  have hvertex :
      Fintype.card
          (LongCodeShortCodeVertex (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G)
        ≤
      longCodeRealChainUGConstantParameterOuterSizeBound N qMax ρdenMax :=
    hfinal.vertexCardBound.trans
      (hvertexOuter.trans (le_max_left vertexBound (max edgeBound (max qMax commonBound))))
  have hedge :
      Fintype.card (LongCodeVerifierSample (q := (out.q : ℕ)) out.outer.G)
        ≤
      longCodeRealChainUGConstantParameterOuterSizeBound N qMax ρdenMax := by
    exact
      hfinal.edgeCardBound.trans
        (hedgeOuter.trans
          ((le_max_left edgeBound (max qMax commonBound)).trans
            (le_max_right vertexBound (max edgeBound (max qMax commonBound)))))
  have hlabel :
      Fintype.card (LongCodeValue (out.q : ℕ))
        ≤
      longCodeRealChainUGConstantParameterOuterSizeBound N qMax ρdenMax := by
    rw [hfinal.labelCard]
    exact
      hq.trans
        ((le_max_left qMax commonBound).trans
          ((le_max_right edgeBound (max qMax commonBound)).trans
            (le_max_right vertexBound (max edgeBound (max qMax commonBound)))))
  have hcommon :
      longCodeVerifierShortCodeCommonDen
          (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ
        ≤
      longCodeRealChainUGConstantParameterOuterSizeBound N qMax ρdenMax := by
    exact
      hfinal.commonDenBound.trans
        (hcommonOuter.trans
          ((le_max_right qMax commonBound).trans
            ((le_max_right edgeBound (max qMax commonBound)).trans
              (le_max_right vertexBound (max edgeBound (max qMax commonBound))))))
  exact
    { sizeAndWeight := hfinal.sizeAndWeight
      vertexCardBound := hvertex
      edgeCardBound := hedge
      labelCardBound := hlabel
      commonDenBound := hcommon }

theorem outer_hardness_composition_interface_for_realChainWolff_with_scalar_size
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (size : Source → ℕ)
    (hsize : LongCodeOuterReductionSizeAssumptions houter size)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (φ : Source) :
    Nonempty
      { out : LongCodeRealChainUGGapOutput (IsYes φ) ε δ //
        LongCodeRealChainUGGapOutputScalarSizeBounds out
          (longCodeRealChainUGConstantParameterOuterSizeBound
            (size φ) (out.q : ℕ) out.ρ.den) } := by
  rcases outer_hardness_composition_interface_for_realChainWolff_with_efficiency_and_size
      houter size hsize hε hδ φ with ⟨out, hfinal⟩
  exact ⟨⟨out, longCodeRealChainUGGapOutput_finalSizeBounds_toScalar out hfinal⟩⟩

end

end UniqueGames.ConstantRegime
