import UniqueGames.ConstantRegime.ShortCodeUG.GapRealChain

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Composition.Basic

Outer-hardness interface for the corrected real-chain shortcode Unique-Games construction.

This file does not assert a PCP/Label-Cover theorem.  Instead it isolates the exact abstract
outer input needed by the completed inner verifier: a reduction to `LongCodeOuter` instances with
perfect completeness and arbitrarily small soundness.  The theorem below composes that input with
the real-chain finite shortcode theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- A concrete `LongCodeOuter` instance together with the finite-instance typeclass data needed by
the shortcode Unique-Games packaging. -/
structure LongCodeOuterReductionInstance where
  n : ℕ
  D : ℕ
  hD : NeZero D
  G : LongCodeOuter (n + 1) D
  hU : Nonempty G.U
  hDecU : DecidableEq G.U

/-- Abstract outer gap-reduction interface.

For a source problem with YES predicate `IsYes`, `reduce φ` is the outer instance used by the
long-code composition.  YES instances have outer value exactly `1`; NO instances have value below
every positive threshold.  The latter is the amplified/perfect-soundness interface needed to avoid
threading a threshold through the already parameterized inner verifier. -/
structure LongCodeOuterGapReductionFamily
    (Source : Type*) (IsYes : Source → Prop) where
  reduce : Source → LongCodeOuterReductionInstance
  completeness :
    ∀ φ, IsYes φ →
      ∃ labU : (reduce φ).G.U → Fin ((reduce φ).n + 1),
      ∃ labV : (reduce φ).G.V → Fin ((reduce φ).n + 1),
        longCodeOuterValue (reduce φ).G labU labV = 1
  soundness :
    ∀ ν : ℝ, 0 < ν →
      ∀ φ, ¬ IsYes φ →
        ∀ labU : (reduce φ).G.U → Fin ((reduce φ).n + 1),
        ∀ labV : (reduce φ).G.V → Fin ((reduce φ).n + 1),
          longCodeOuterValue (reduce φ).G labU labV < ν

/-- The finite shortcode Unique-Games output produced by composing an outer instance with the
real-chain Wolff inner verifier. -/
structure LongCodeRealChainUGGapOutput
    (p : Prop) (ε δ : ℝ) where
  outer : LongCodeOuterReductionInstance
  q : ℕ+
  ρ : ℚ
  ν : ℝ
  q_ge_two : 2 ≤ (q : ℕ)
  ρ_pos : 0 < (ρ : ℝ)
  ρ_lt_one : (ρ : ℝ) < 1
  ν_pos : 0 < ν
  completeness :
    p →
      ∃ Lgood : LongCodeShortCodeLabelFamily (q := (q : ℕ)) (n := outer.n) outer.G,
        1 - ε <
          (longCodeShortCodeUG (q := (q : ℕ)) (n := outer.n) outer.G ρ).val
            (longCodeShortCodeVertexLabeling
              (q := (q : ℕ)) (n := outer.n) outer.G Lgood)
  soundness :
    ¬ p →
      ∀ ℓ : LongCodeShortCodeVertex (q := (q : ℕ)) (n := outer.n) outer.G →
          LongCodeValue (q : ℕ),
        (longCodeShortCodeUG (q := (q : ℕ)) (n := outer.n) outer.G ρ).val ℓ ≤ δ

/-- Compose an abstract outer gap reduction with the corrected real-chain Wolff inner verifier. -/
theorem outer_hardness_composition_interface_for_realChainWolff
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (φ : Source) :
    Nonempty (LongCodeRealChainUGGapOutput (IsYes φ) ε δ) := by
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
    exact
      ⟨{ outer := I,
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
            exact False.elim (hno hyes) }⟩
  · let : NeZero I.D := I.hD
    let : Nonempty I.G.U := I.hU
    let : DecidableEq I.G.U := I.hDecU
    rcases exists_shortCodeUG_soundness_of_realChainWolff
        (G := I.G) hε hδ with
      ⟨q, ρ, ν, hq, hρ0, hρ1, hν_pos, hsound⟩
    exact
      ⟨{ outer := I,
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
            exact hsound (houter.soundness ν hν_pos φ hno) ℓ }⟩

end

end UniqueGames.ConstantRegime
