import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Gap

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Completeness

YES-side model for the mixed-slice compressed gadget.

An honest outer labeling induces a perfectly consistent oracle labeling of `Slice.UniqueTester.mixUG`.
For `0 < r ≤ n`, mixture probabilities summing to one, and positive total outer weight,
an outer labeling of value `1` gives mixed-slice value `1`, hence value greater than `1 - ε`
when `ε > 0`.  The theorem supplies the YES-side witness for
`LongCodeCompressedMixedSliceGapInstance`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Honest outer value `1` gives the YES-side witness for the actual `Slice.UniqueTester.mixUG` compressed game. -/
theorem compressed_gadget_mixed_slice_completeness_model
    {n r : ℕ} {V Label E : Type}
    [DecidableEq Label] [Fintype E]
    {ε : ℝ} (hε : 0 < ε)
    {pEdge pU pV : NNReal}
    (hr : 0 < r) (hrn : r ≤ n)
    (hpSum : pEdge + pU + pV = 1)
    (ℓ : V → Label)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ))
    (houterVal :
      (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ = 1) :
    ∃ A : Slice.UniqueTester.Oracle n r V Label,
      1 - ε <
        (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
            pEdge pU pV constr w).val
          (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A) := by
  classical
  refine ⟨Slice.UniqueTester.oracleOfLabeling (n := n) (r := r) ℓ, ?_⟩
  have hpSumReal : (pEdge : ℝ) + (pU : ℝ) + (pV : ℝ) = 1 := by
    have := congrArg (fun x : NNReal => (x : ℝ)) hpSum
    simpa using this
  have hmix :
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
          pEdge pU pV constr w).val
        (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label)
          (Slice.UniqueTester.oracleOfLabeling (n := n) (r := r) ℓ))
        =
      1 := by
    calc
      (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
          pEdge pU pV constr w).val
        (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label)
          (Slice.UniqueTester.oracleOfLabeling (n := n) (r := r) ℓ))
          =
        (pEdge : ℝ) * (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ
          + (pU : ℝ) + (pV : ℝ) := by
          exact
            UniqueGames.mixedUG_completeness (n := n) (r := r) (V := V) (Label := Label)
              (E := E) (pEdge := pEdge) (pU := pU) (pV := pV)
              hr hrn hpSum ℓ constr w hposW
      _ = (pEdge : ℝ) + (pU : ℝ) + (pV : ℝ) := by
          rw [houterVal, mul_one]
      _ = 1 := hpSumReal
  rw [hmix]
  linarith

/-- Build a mixed-slice gap instance once the NO-side soundness bound is supplied explicitly. -/
def longCodeCompressedMixedSliceGapInstance_of_outerUG_value_one
    {p : Prop} {ε δ : ℝ} {n r : ℕ}
    {V Label E : Type}
    [Fintype V] [DecidableEq V]
    [Fintype Label] [DecidableEq Label] [Nonempty Label]
    [Fintype E]
    (hε : 0 < ε)
    {pEdge pU pV : NNReal}
    (hr : 0 < r) (hrn : r ≤ n)
    (hpSum : pEdge + pU + pV = 1)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ))
    (hpToOuter :
      p →
        ∃ ℓ : V → Label,
          (Slice.UniqueTester.outerUG (constr := constr) (w := w)).val ℓ = 1)
    (hsound :
      ¬ p →
        ∀ ℓ : Slice.UniqueTester.QVertex n r V → Label,
          (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
              pEdge pU pV constr w).val ℓ ≤ δ) :
    LongCodeCompressedMixedSliceGapInstance p ε δ where
  n := n
  r := r
  V := V
  Label := Label
  E := E
  fintypeV := inferInstance
  decidableEqV := inferInstance
  fintypeLabel := inferInstance
  decidableEqLabel := inferInstance
  nonemptyLabel := inferInstance
  fintypeE := inferInstance
  edgeProb := pEdge
  leftConsistencyProb := pU
  rightConsistencyProb := pV
  constr := constr
  w := w
  completeness := by
    intro hp
    rcases hpToOuter hp with ⟨ℓ, hℓ⟩
    exact
      compressed_gadget_mixed_slice_completeness_model
        (n := n) (r := r) (V := V) (Label := Label) (E := E)
        hε hr hrn hpSum ℓ constr w hposW hℓ
  soundness := hsound

end

end UniqueGames.ConstantRegime
