import UniqueGames.ConstantRegime.ShortCodeUG.DenominatorBound

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.OutputEfficiency

Efficiency package for the finite Unique-Games output produced by the real-chain Wolff route.

Earlier files prove the size and denominator-clearing facts for a fixed shortcode verifier. This
file attaches those facts directly to `LongCodeRealChainUGGapOutput`, so downstream outer
composition statements can carry finite-size and integer-weight data without reopening the inner
verifier construction.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem longCodeRealChainUGGapOutput_rho_unitInterval
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) :
    (0 : ℚ) ≤ out.ρ ∧ out.ρ ≤ 1 := by
  constructor
  · exact_mod_cast le_of_lt out.ρ_pos
  · exact_mod_cast le_of_lt out.ρ_lt_one

theorem longCodeRealChainUGGapOutput_tot_eq_commonDen_nnreal
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    letI : NeZero out.outer.D := out.outer.hD
    letI : Nonempty out.outer.G.U := out.outer.hU
    (longCodeShortCodeUG (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ).tot =
      (longCodeVerifierShortCodeCommonDen
        (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ : NNReal) := by
  let : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
  let : NeZero out.outer.D := out.outer.hD
  let : Nonempty out.outer.G.U := out.outer.hU
  exact longCodeShortCodeUG_tot_eq_commonDen_nnreal
    (q := (out.q : ℕ)) (n := out.outer.n) (D := out.outer.D)
    out.outer.G (longCodeRealChainUGGapOutput_rho_unitInterval out)

theorem longCodeRealChainUGGapOutput_edgeWeight_le_commonDen
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    letI : NeZero out.outer.D := out.outer.hD
    letI : Nonempty out.outer.G.U := out.outer.hU
    ∀ s : LongCodeVerifierSample (q := (out.q : ℕ)) out.outer.G,
      (longCodeShortCodeUG (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ).w s ≤
        (longCodeVerifierShortCodeCommonDen
          (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ : NNReal) := by
  let : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
  let : NeZero out.outer.D := out.outer.hD
  let : Nonempty out.outer.G.U := out.outer.hU
  intro s
  exact longCodeShortCodeUG_edgeWeight_le_commonDen
    (q := (out.q : ℕ)) (n := out.outer.n) (D := out.outer.D)
    out.outer.G (longCodeRealChainUGGapOutput_rho_unitInterval out) s

theorem longCodeRealChainUGGapOutput_commonDen_le_explicitBound
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    letI : NeZero out.outer.D := out.outer.hD
    letI : Nonempty out.outer.G.U := out.outer.hU
    longCodeVerifierShortCodeCommonDen
        (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ
      ≤
    longCodeVerifierShortCodeCommonDenExplicitBound
        (q := (out.q : ℕ)) (n := out.outer.n) (D := out.outer.D) out.outer.G out.ρ := by
  let : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
  let : NeZero out.outer.D := out.outer.hD
  let : Nonempty out.outer.G.U := out.outer.hU
  exact longCodeVerifierShortCodeCommonDen_le_explicitBound
    (q := (out.q : ℕ)) (n := out.outer.n) (D := out.outer.D) out.outer.G out.ρ

/-- Collected finite-size and integer-weight bounds for a real-chain shortcode output. -/
structure LongCodeRealChainUGGapOutputSizeAndWeightBounds
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) : Prop where
  vertexCard :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card
        (LongCodeShortCodeVertex (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G)
      =
    Fintype.card out.outer.G.V * (out.q : ℕ) ^ out.outer.n
  edgeCard :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card (LongCodeVerifierSample (q := (out.q : ℕ)) out.outer.G)
      =
    Fintype.card out.outer.G.U *
      (out.q : ℕ) ^ (out.outer.n + 1) *
      (out.q : ℕ) ^ (out.outer.n + 1) *
      out.outer.D ^ 2
  labelCard :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card (LongCodeValue (out.q : ℕ)) = (out.q : ℕ)
  totalWeight :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    letI : NeZero out.outer.D := out.outer.hD
    letI : Nonempty out.outer.G.U := out.outer.hU
    (longCodeShortCodeUG (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ).tot =
      (longCodeVerifierShortCodeCommonDen
        (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ : NNReal)
  edgeWeightBound :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    letI : NeZero out.outer.D := out.outer.hD
    letI : Nonempty out.outer.G.U := out.outer.hU
    ∀ s : LongCodeVerifierSample (q := (out.q : ℕ)) out.outer.G,
      (longCodeShortCodeUG (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ).w s ≤
        (longCodeVerifierShortCodeCommonDen
          (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ : NNReal)
  commonDenBound :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    letI : NeZero out.outer.D := out.outer.hD
    letI : Nonempty out.outer.G.U := out.outer.hU
    longCodeVerifierShortCodeCommonDen
        (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G out.ρ
      ≤
    longCodeVerifierShortCodeCommonDenExplicitBound
        (q := (out.q : ℕ)) (n := out.outer.n) (D := out.outer.D) out.outer.G out.ρ

theorem longCodeRealChainUGGapOutput_sizeAndWeightBounds
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) :
    LongCodeRealChainUGGapOutputSizeAndWeightBounds out where
  vertexCard := longCodeRealChainUGGapOutput_vertexCard out
  edgeCard := longCodeRealChainUGGapOutput_edgeCard out
  labelCard := longCodeRealChainUGGapOutput_labelCard out
  totalWeight := longCodeRealChainUGGapOutput_tot_eq_commonDen_nnreal out
  edgeWeightBound := longCodeRealChainUGGapOutput_edgeWeight_le_commonDen out
  commonDenBound := longCodeRealChainUGGapOutput_commonDen_le_explicitBound out

end

end UniqueGames.ConstantRegime
