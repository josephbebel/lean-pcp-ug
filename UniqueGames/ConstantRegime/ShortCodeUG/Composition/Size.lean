import UniqueGames.ConstantRegime.ShortCodeUG.Composition.Efficiency

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Composition.Size

Outer-size assumptions and final size bounds for the real-chain shortcode UG construction.

This file is the next interface layer toward a polynomial-time reduction statement.  It does not
claim an external PCP theorem; instead it records exactly what size information an abstract outer
reduction must provide, and proves that the composed shortcode output is bounded by that outer
size data together with the chosen inner parameters.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Vertex-count bound for a shortcode output in terms of an outer size `N` and alphabet `q`. -/
def longCodeRealChainUGVertexOuterSizeBound (N q : ℕ) : ℕ :=
  N * q ^ N

/-- Edge/sample-count bound for a shortcode output in terms of an outer size `N` and alphabet `q`. -/
def longCodeRealChainUGEdgeOuterSizeBound (N q : ℕ) : ℕ :=
  N * q ^ (N + 1) * q ^ (N + 1) * N ^ 2

/-- Common-denominator bound for a shortcode output in terms of outer size and inner parameters. -/
def longCodeRealChainUGCommonDenOuterSizeBound (N q ρden : ℕ) : ℕ :=
  ((ρden * (ρden * q)) ^ (N + 1) * N * q ^ (N + 1) * N ^ 2) ^
    (q ^ (N + 1) * q ^ (N + 1))

/-- Size assumptions for an abstract outer reduction family. -/
structure LongCodeOuterReductionSizeAssumptions
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (size : Source → ℕ) : Prop where
  n_le : ∀ φ, (houter.reduce φ).n ≤ size φ
  D_le : ∀ φ, (houter.reduce φ).D ≤ size φ
  U_le : ∀ φ, Fintype.card (houter.reduce φ).G.U ≤ size φ
  V_le : ∀ φ, Fintype.card (houter.reduce φ).G.V ≤ size φ

/-- Outer-size bounds attached directly to one composed shortcode output. -/
structure LongCodeRealChainUGGapOutputOuterSizeBounds
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) (N : ℕ) : Prop where
  n_le : out.outer.n ≤ N
  D_le : out.outer.D ≤ N
  U_le : Fintype.card out.outer.G.U ≤ N
  V_le : Fintype.card out.outer.G.V ≤ N

/-- Final finite-size bounds for one real-chain shortcode output. -/
structure LongCodeRealChainUGGapOutputFinalSizeBounds
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) (N : ℕ) : Prop where
  sizeAndWeight : LongCodeRealChainUGGapOutputSizeAndWeightBounds out
  vertexCardBound :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card
        (LongCodeShortCodeVertex (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G)
      ≤
    longCodeRealChainUGVertexOuterSizeBound N (out.q : ℕ)
  edgeCardBound :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card (LongCodeVerifierSample (q := (out.q : ℕ)) out.outer.G)
      ≤
    longCodeRealChainUGEdgeOuterSizeBound N (out.q : ℕ)
  labelCard :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card (LongCodeValue (out.q : ℕ)) = (out.q : ℕ)
  commonDenBound :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    letI : NeZero out.outer.D := out.outer.hD
    letI : Nonempty out.outer.G.U := out.outer.hU
    longCodeVerifierShortCodeCommonDen
        (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ
      ≤
    longCodeRealChainUGCommonDenOuterSizeBound N (out.q : ℕ) out.ρ.den

theorem longCodeRealChainUGGapOutput_finalSizeBounds
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) {N : ℕ}
    (houterSize : LongCodeRealChainUGGapOutputOuterSizeBounds out N) :
    LongCodeRealChainUGGapOutputFinalSizeBounds out N := by
  let : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
  let : NeZero out.outer.D := out.outer.hD
  let : Nonempty out.outer.G.U := out.outer.hU
  have hqpos : 0 < (out.q : ℕ) := out.q.pos
  have hDpos : 0 < out.outer.D := NeZero.pos out.outer.D
  have hNpos : 0 < N := lt_of_lt_of_le hDpos houterSize.D_le
  have hn1 : out.outer.n + 1 ≤ N + 1 := Nat.succ_le_succ houterSize.n_le
  have hqpow_n : (out.q : ℕ) ^ out.outer.n ≤ (out.q : ℕ) ^ N :=
    Nat.pow_le_pow_right hqpos houterSize.n_le
  have hqpow_succ : (out.q : ℕ) ^ (out.outer.n + 1) ≤ (out.q : ℕ) ^ (N + 1) :=
    Nat.pow_le_pow_right hqpos hn1
  have hD2 : out.outer.D ^ 2 ≤ N ^ 2 :=
    Nat.pow_le_pow_left houterSize.D_le 2
  have hvertex :
      Fintype.card
          (LongCodeShortCodeVertex (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G)
        ≤
      longCodeRealChainUGVertexOuterSizeBound N (out.q : ℕ) := by
    rw [longCodeRealChainUGGapOutput_vertexCard out]
    unfold longCodeRealChainUGVertexOuterSizeBound
    exact Nat.mul_le_mul houterSize.V_le hqpow_n
  have hedge :
      Fintype.card (LongCodeVerifierSample (q := (out.q : ℕ)) out.outer.G)
        ≤
      longCodeRealChainUGEdgeOuterSizeBound N (out.q : ℕ) := by
    rw [longCodeRealChainUGGapOutput_edgeCard out]
    unfold longCodeRealChainUGEdgeOuterSizeBound
    exact Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul houterSize.U_le hqpow_succ)
        hqpow_succ)
      hD2
  have hcommonExact :
      longCodeVerifierShortCodeCommonDen
          (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ
        ≤
      longCodeVerifierShortCodeCommonDenExplicitBound
          (q := (out.q : ℕ)) (n := out.outer.n) (D := out.outer.D) out.outer.G out.ρ :=
    longCodeRealChainUGGapOutput_commonDen_le_explicitBound out
  have hcommonOuter :
      longCodeVerifierShortCodeCommonDenExplicitBound
          (q := (out.q : ℕ)) (n := out.outer.n) (D := out.outer.D) out.outer.G out.ρ
        ≤
      longCodeRealChainUGCommonDenOuterSizeBound N (out.q : ℕ) out.ρ.den := by
    have hρden : 0 < out.ρ.den := Rat.den_pos out.ρ
    have hcoord_pos : 0 < out.ρ.den * (out.ρ.den * (out.q : ℕ)) :=
      Nat.mul_pos hρden (Nat.mul_pos hρden hqpos)
    have hkernel :
        (out.ρ.den * (out.ρ.den * (out.q : ℕ))) ^ (out.outer.n + 1)
          ≤
        (out.ρ.den * (out.ρ.den * (out.q : ℕ))) ^ (N + 1) :=
      Nat.pow_le_pow_right hcoord_pos hn1
    have hbase :
        (out.ρ.den * (out.ρ.den * (out.q : ℕ))) ^ (out.outer.n + 1) *
              Fintype.card out.outer.G.U *
              (out.q : ℕ) ^ (out.outer.n + 1) *
              out.outer.D ^ 2
          ≤
        (out.ρ.den * (out.ρ.den * (out.q : ℕ))) ^ (N + 1) *
              N *
              (out.q : ℕ) ^ (N + 1) *
              N ^ 2 := by
      exact Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul hkernel houterSize.U_le)
          hqpow_succ)
        hD2
    have hexp :
        (out.q : ℕ) ^ (out.outer.n + 1) * (out.q : ℕ) ^ (out.outer.n + 1)
          ≤
        (out.q : ℕ) ^ (N + 1) * (out.q : ℕ) ^ (N + 1) :=
      Nat.mul_le_mul hqpow_succ hqpow_succ
    have hbaseBound_pos :
        0 <
          (out.ρ.den * (out.ρ.den * (out.q : ℕ))) ^ (N + 1) *
            N *
            (out.q : ℕ) ^ (N + 1) *
            N ^ 2 := by
      have hkernelN :
          0 < (out.ρ.den * (out.ρ.den * (out.q : ℕ))) ^ (N + 1) :=
        pow_pos hcoord_pos (N + 1)
      have hqN : 0 < (out.q : ℕ) ^ (N + 1) := pow_pos hqpos (N + 1)
      have hN2 : 0 < N ^ 2 := pow_pos hNpos 2
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hkernelN hNpos) hqN) hN2
    unfold longCodeVerifierShortCodeCommonDenExplicitBound
      longCodeVerifierTripleWeightRatDenBound
      longCodeRealChainUGCommonDenOuterSizeBound
    exact
      (Nat.pow_le_pow_left hbase
        ((out.q : ℕ) ^ (out.outer.n + 1) * (out.q : ℕ) ^ (out.outer.n + 1))).trans
        (Nat.pow_le_pow_right hbaseBound_pos hexp)
  exact
    { sizeAndWeight := longCodeRealChainUGGapOutput_sizeAndWeightBounds out
      vertexCardBound := hvertex
      edgeCardBound := hedge
      labelCard := longCodeRealChainUGGapOutput_labelCard out
      commonDenBound := hcommonExact.trans hcommonOuter }

theorem outer_hardness_composition_interface_for_realChainWolff_with_efficiency_and_size
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (size : Source → ℕ)
    (hsize : LongCodeOuterReductionSizeAssumptions houter size)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (φ : Source) :
    Nonempty
      { out : LongCodeRealChainUGGapOutput (IsYes φ) ε δ //
        LongCodeRealChainUGGapOutputFinalSizeBounds out (size φ) } := by
  classical
  let I : LongCodeOuterReductionInstance := houter.reduce φ
  by_cases hyes : IsYes φ
  · rcases houter.completeness φ hyes with ⟨labU, labV, hval⟩
    let : NeZero I.D := I.hD
    let : Nonempty I.G.U := I.hU
    let : DecidableEq I.G.U := I.hDecU
    rcases exists_shortCodeUG_gap_of_realChainWolff
        (G := I.G) hε hδ labU labV hval with
      ⟨q, ρ, ν, Lgood, hq, hρ0, hρ1, hν_pos, hcomplete, _hsound⟩
    let out : LongCodeRealChainUGGapOutput (IsYes φ) ε δ :=
      { outer := I,
        q := q,
        ρ := ρ,
        ν := ν,
        q_ge_two := hq,
        ρ_pos := hρ0,
        ρ_lt_one := hρ1,
        ν_pos := hν_pos,
        completeness := by
          intro _h
          exact ⟨Lgood, hcomplete⟩,
        soundness := by
          intro hno _ℓ
          exact False.elim (hno hyes) }
    have houterSize : LongCodeRealChainUGGapOutputOuterSizeBounds out (size φ) := by
      constructor
      · exact hsize.n_le φ
      · exact hsize.D_le φ
      · exact hsize.U_le φ
      · exact hsize.V_le φ
    exact ⟨⟨out, longCodeRealChainUGGapOutput_finalSizeBounds out houterSize⟩⟩
  · let : NeZero I.D := I.hD
    let : Nonempty I.G.U := I.hU
    let : DecidableEq I.G.U := I.hDecU
    rcases exists_shortCodeUG_soundness_of_realChainWolff
        (G := I.G) hε hδ with
      ⟨q, ρ, ν, hq, hρ0, hρ1, hν_pos, hsound⟩
    let out : LongCodeRealChainUGGapOutput (IsYes φ) ε δ :=
      { outer := I,
        q := q,
        ρ := ρ,
        ν := ν,
        q_ge_two := hq,
        ρ_pos := hρ0,
        ρ_lt_one := hρ1,
        ν_pos := hν_pos,
        completeness := by
          intro hyes'
          exact False.elim (hyes hyes'),
        soundness := by
          intro hno ℓ
          exact hsound (houter.soundness ν hν_pos φ hno) ℓ }
    have houterSize : LongCodeRealChainUGGapOutputOuterSizeBounds out (size φ) := by
      constructor
      · exact hsize.n_le φ
      · exact hsize.D_le φ
      · exact hsize.U_le φ
      · exact hsize.V_le φ
    exact ⟨⟨out, longCodeRealChainUGGapOutput_finalSizeBounds out houterSize⟩⟩

end

end UniqueGames.ConstantRegime
