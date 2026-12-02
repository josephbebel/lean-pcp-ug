import UniqueGames.ConstantRegime.ShortCodeUG.Size
import UniqueGames.ConstantRegime.ShortCodeUG.Value

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Efficiency

Basic finite-size and integer-weight bounds for the denominator-cleared shortcode UG instance.

The cardinality facts in `UniqueGames.ConstantRegime.ShortCodeUG.Size` count the vertex, edge/sample, and
alphabet types.  This file proves that the common denominator is the total integer edge weight
and bounds each individual integer edge weight by that denominator.  These identities do not
assert a polynomial bound on the common denominator.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

@[simp]
theorem fintype_card_longCodeVerifierTriplePointSample
    (q n : ℕ) [NeZero q] :
    Fintype.card (LongCodeVerifierTriplePointSample q n) =
      q ^ (n + 1) * q ^ (n + 1) := by
  simp [LongCodeVerifierTriplePointSample, LongCodePoint, ZMod.card]

theorem longCodeShortCodeUG_tot_eq_commonDen_nnreal
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (longCodeShortCodeUG (q := q) (n := n) G ρ).tot =
      (longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : NNReal) := by
  apply NNReal.coe_injective
  rw [longCodeShortCodeUG_tot_eq_commonDen (q := q) (n := n) (D := D) G hρ]
  norm_num

theorem longCodeShortCodeUG_edgeWeight_le_commonDen
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : LongCodeVerifierSample (q := q) G) :
    (longCodeShortCodeUG (q := q) (n := n) G ρ).w s ≤
      (longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : NNReal) := by
  have hle :
      (longCodeShortCodeUG (q := q) (n := n) G ρ).w s ≤
        (longCodeShortCodeUG (q := q) (n := n) G ρ).tot := by
    unfold Games.Unique.UG.tot
    exact Finset.single_le_sum (fun _ _ => bot_le) (by simp)
  exact hle.trans
    (by rw [longCodeShortCodeUG_tot_eq_commonDen_nnreal (q := q) (n := n) (D := D) G hρ])

end

end UniqueGames.ConstantRegime
