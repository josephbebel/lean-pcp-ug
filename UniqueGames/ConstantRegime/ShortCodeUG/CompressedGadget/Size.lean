import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Frontier
import UniqueGames.MixedComposition

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Size

Cardinality model for the mixed-slice compressed gadget.

The existing mixed Unique-Games tester in `Slice.Agreement.MixedUG.Instance` has the right finite type shape for
a compressed gadget:

* vertices: `Slice.UniqueTester.QVertex n r V = V × Fin n × Slice n r`;
* labels: the outer label alphabet;
* edges: `Slice.UniqueTester.MixEdge n r E`.

The cardinality results supply the size estimates used by
`UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Frontier`.  They do not establish a gap theorem for
the mixed-slice construction.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Cardinality bound used for the mixed-slice compressed UG candidate. -/
def longCodeCompressedMixedSliceCardinalityBound
    (n r Vcard Labelcard Ecard : ℕ) : ℕ :=
  max (Vcard * n * Nat.choose n r)
    (max Labelcard (3 * Ecard * n * (Nat.choose n r) ^ 2))

@[simp]
theorem fintype_card_longCodeCompressedMixedSliceVertex
    (n r : ℕ) (V : Type) [Fintype V] :
    Fintype.card (Slice.UniqueTester.QVertex n r V) =
      Fintype.card V * n * Nat.choose n r := by
  simp [Slice.UniqueTester.QVertex, Fintype.card_prod, mul_assoc]

/-- Embed mixed-slice edge indices into an ambient product type with an elementary cardinality. -/
def longCodeCompressedMixedSliceEdgeEmbedding
    (n r : ℕ) (E : Type) [Fintype E] :
    Slice.UniqueTester.MixEdge n r E ↪ Fin 3 × E × Fin n × (Slice n r × Slice n r) where
  toFun x :=
    match x with
    | Sum.inl (Sum.inl idx) => (0, idx.1, idx.2.1, idx.2.2.1)
    | Sum.inl (Sum.inr idx) => (1, idx.1, idx.2.1, idx.2.2.1)
    | Sum.inr idx => (2, idx.1, idx.2.1, idx.2.2.1)
  inj' := by
    intro x y h
    cases x with
    | inl x =>
        cases x with
        | inl x =>
            cases x with
            | mk e xi =>
                cases xi with
                | mk i xp =>
                    cases xp with
                    | mk p hp =>
                        cases y with
                        | inl y =>
                            cases y with
                            | inl y =>
                                cases y with
                                | mk e' yi =>
                                    cases yi with
                                    | mk i' yp =>
                                        cases yp with
                                        | mk p' hp' =>
                                            simp at h
                                            rcases h with ⟨he, hi, hpairs⟩
                                            subst he
                                            subst hi
                                            subst hpairs
                                            rfl
                            | inr y =>
                                cases y with
                                | mk e' yi =>
                                    cases yi with
                                    | mk i' yp =>
                                        cases yp with
                                        | mk p' hp' =>
                                            simp at h
                        | inr y =>
                            cases y with
                            | mk e' yi =>
                                cases yi with
                                | mk i' yp =>
                                    cases yp with
                                    | mk p' hp' =>
                                        simp at h
        | inr x =>
            cases x with
            | mk e xi =>
                cases xi with
                | mk i xp =>
                    cases xp with
                    | mk p hp =>
                        cases y with
                        | inl y =>
                            cases y with
                            | inl y =>
                                cases y with
                                | mk e' yi =>
                                    cases yi with
                                    | mk i' yp =>
                                        cases yp with
                                        | mk p' hp' =>
                                            simp at h
                            | inr y =>
                                cases y with
                                | mk e' yi =>
                                    cases yi with
                                    | mk i' yp =>
                                        cases yp with
                                        | mk p' hp' =>
                                            simp at h
                                            rcases h with ⟨he, hi, hpairs⟩
                                            subst he
                                            subst hi
                                            subst hpairs
                                            rfl
                        | inr y =>
                            cases y with
                            | mk e' yi =>
                                cases yi with
                                | mk i' yp =>
                                    cases yp with
                                    | mk p' hp' =>
                                        simp at h
    | inr x =>
        cases x with
        | mk e xi =>
            cases xi with
            | mk i xp =>
                cases xp with
                | mk p hp =>
                    cases y with
                    | inl y =>
                        cases y with
                        | inl y =>
                            cases y with
                            | mk e' yi =>
                                cases yi with
                                | mk i' yp =>
                                    cases yp with
                                    | mk p' hp' =>
                                        simp at h
                        | inr y =>
                            cases y with
                            | mk e' yi =>
                                cases yi with
                                | mk i' yp =>
                                    cases yp with
                                    | mk p' hp' =>
                                        simp at h
                    | inr y =>
                        cases y with
                        | mk e' yi =>
                            cases yi with
                            | mk i' yp =>
                                cases yp with
                                | mk p' hp' =>
                                    simp at h
                                    rcases h with ⟨he, hi, hpairs⟩
                                    subst he
                                    subst hi
                                    subst hpairs
                                    rfl

theorem fintype_card_longCodeCompressedMixedSliceEdge_le
    (n r : ℕ) (E : Type) [Fintype E] :
    Fintype.card (Slice.UniqueTester.MixEdge n r E) ≤
      3 * Fintype.card E * n * (Nat.choose n r) ^ 2 := by
  have hle :=
    Fintype.card_le_of_embedding
      (longCodeCompressedMixedSliceEdgeEmbedding n r E)
  refine hle.trans_eq ?_
  simp [Fintype.card_prod, pow_two, mul_assoc, mul_left_comm, mul_comm]

/-- A mixed-slice compressed output with fixed concrete vertex/label/edge type families. -/
structure LongCodeCompressedMixedSliceGapOutput
    (p : Prop) (ε δ : ℝ) (n r : ℕ)
    (V Label E : Type) [Fintype V] [Fintype Label] [Fintype E] where
  game : Games.Unique.UG (Slice.UniqueTester.QVertex n r V) Label (Slice.UniqueTester.MixEdge n r E)
  completeness :
    p →
      ∃ ℓ : Slice.UniqueTester.QVertex n r V → Label, 1 - ε < game.val ℓ
  soundness :
    ¬ p →
      ∀ ℓ : Slice.UniqueTester.QVertex n r V → Label, game.val ℓ ≤ δ

/-- Forget the concrete mixed-slice type families into the generic compressed output interface. -/
def LongCodeCompressedMixedSliceGapOutput.toCompressedOutput
    {p : Prop} {ε δ : ℝ} {n r : ℕ}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    (out : LongCodeCompressedMixedSliceGapOutput p ε δ n r V Label E) :
    LongCodeCompressedUGGapOutput p ε δ where
  V := Slice.UniqueTester.QVertex n r V
  Label := Label
  E := Slice.UniqueTester.MixEdge n r E
  fintypeV := inferInstance
  fintypeLabel := inferInstance
  fintypeE := inferInstance
  game := out.game
  completeness := out.completeness
  soundness := out.soundness

/-- The mixed-slice concrete output satisfies the generic compressed-output cardinality interface. -/
theorem compressed_gadget_fixed_parameter_bridge_size_model
    {p : Prop} {ε δ : ℝ} {n r : ℕ}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    (out : LongCodeCompressedMixedSliceGapOutput p ε δ n r V Label E) :
    LongCodeCompressedUGGapOutputSizeBounds out.toCompressedOutput
      (longCodeCompressedMixedSliceCardinalityBound
        n r (Fintype.card V) (Fintype.card Label) (Fintype.card E)) := by
  constructor
  · dsimp [LongCodeCompressedMixedSliceGapOutput.toCompressedOutput,
      longCodeCompressedMixedSliceCardinalityBound]
    have hvertex :
        Fintype.card (Slice.UniqueTester.QVertex n r V) =
          Fintype.card V * n * Nat.choose n r :=
      fintype_card_longCodeCompressedMixedSliceVertex n r V
    exact (le_of_eq hvertex).trans (le_max_left _ _)
  · dsimp [LongCodeCompressedMixedSliceGapOutput.toCompressedOutput,
      longCodeCompressedMixedSliceCardinalityBound]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · dsimp [LongCodeCompressedMixedSliceGapOutput.toCompressedOutput,
      longCodeCompressedMixedSliceCardinalityBound]
    exact
      (fintype_card_longCodeCompressedMixedSliceEdge_le n r E).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end

end UniqueGames.ConstantRegime
