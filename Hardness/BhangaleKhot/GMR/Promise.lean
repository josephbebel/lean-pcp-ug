import Hardness.BhangaleKhot.GMR.Bridge

noncomputable section

namespace Hardness.BhangaleKhot.Poly.Apps.MAS

open UniqueGames.DKKMS BhangaleKhot.Poly BhangaleKhot.MaxAcyclic

/-- Target YES: a binary instance whose digraph has Max-Acyclic value at least `a`. -/
def MASYes (a : ℝ) (T : WeightedTupleInstance) : Prop :=
  ∃ hk : T.k = 2, a ≤ (T.toWDigraph hk).masValue

/-- Target NO: a binary instance whose digraph has Max-Acyclic value at most `b`. -/
def MASNo (b : ℝ) (T : WeightedTupleInstance) : Prop :=
  ∃ hk : T.k = 2, (T.toWDigraph hk).masValue ≤ b

variable {m : ℕ} {η : ℝ} {t : ℕ}

/-- **Completeness (Lemma 5.3) on encodings.** On a game `Q` in `MainYesK L δ`, the encoded
digraph `masMult g ε P L Q` has Max-Acyclic value at least
`s (1-2ε)(1-η) + (1-s)(½ - 1/(2m)) - 2/P` with `s = ½ - δ`. -/
theorem masMult_yes (g : GMRGadgetQ m η t) {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {P : ℕ}
    (hP : 0 < P) (hη : η ≤ 1)
    (hαβ : 1 / 2 - 1 / (2 * m) ≤ (1 - 2 * (ε : ℝ)) * (1 - η)) {L : ℕ} {δ : ℝ}
    {Q : MultWeightedGame} (hQ : MainYesK L δ Q) :
    MASYes ((1 / 2 - δ) * ((1 - 2 * (ε : ℝ)) * (1 - η))
      + (1 - (1 / 2 - δ)) * (1 / 2 - 1 / (2 * m)) - 2 / P) (masMult g ε P L Q) := by
  refine ⟨masMult_k g P ε, ?_⟩
  obtain ⟨c, hc⟩ := MainYesK.toUG hQ
  have hcomp := completeness (Q.toUG hQ.1 hQ.2.1 hQ.2.2.1) g.toReal (epsI h0 h1) hη hαβ c hc
  have hb := abs_masValue_sub_le hQ.1 hQ.2.1 hQ.2.2.1 g h0 h1 P hP (masMult_k g P ε)
  have hε : ((epsI h0 h1 : Set.Icc (0 : ℝ) 1) : ℝ) = (ε : ℝ) := rfl
  rw [hε] at hcomp
  linarith [(abs_le.1 hb).1]

/-- **Soundness on encodings.** If `masGraph G g.toReal ε` has Max-Acyclic value at most `b` for
every Unique Games instance `G` of value at most `δ`, then on a game in `MainNoK L δ` the encoded
digraph has value at most `b + 2/P`. -/
theorem masMult_no (g : GMRGadgetQ m η t) {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {P : ℕ}
    (hP : 0 < P) {b δ : ℝ}
    (hsnd : ∀ (A B Ed : Type) (L : ℕ) (G : UGInstance A B Ed L),
      (∀ c, G.val c ≤ δ) → (masGraph G g.toReal (epsI h0 h1)).masValue ≤ b)
    {L : ℕ} {Q : MultWeightedGame} (hQ : MainNoK L δ Q) :
    MASNo (b + 2 / P) (masMult g ε P L Q) := by
  refine ⟨masMult_k g P ε, ?_⟩
  have hs := hsnd _ _ _ _ (Q.toUG hQ.1 hQ.2.1 hQ.2.2.1) (MainNoK.toUG hQ)
  have hb := abs_masValue_sub_le hQ.1 hQ.2.1 hQ.2.2.1 g h0 h1 P hP (masMult_k g P ε)
  linarith [(abs_le.1 hb).2]

end Hardness.BhangaleKhot.Poly.Apps.MAS
