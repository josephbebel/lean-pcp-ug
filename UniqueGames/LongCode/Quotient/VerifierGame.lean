import UniqueGames.LongCode.Quotient.CanonicalSlice
import UniqueGames.LongCode.Verifier

/-!
# The long-code verifier as a unique-constraint system on quotient labels

The folded long-code verifier as a weighted unique-constraint system on quotient labels.

This file rewrites the verifier equality test as a literal `q`-ary unique-constraint check on the
quotient-by-constant-shifts labels attached to the right proof functions
(`longCodeVerifierAcceptance_eq_quotientGameValue`). It does not clear weights to a finite
multigraph; it describes the weighted unique-constraint system that the verifier samples.
-/

namespace UniqueGames
section

noncomputable section

/-- Quotient-level labels attached to the right proof vertices. -/
abbrev LongCodeQuotientLabelFamily
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D) :=
  G.V → LongCodeQuotientLabel q R

/-- The corresponding folded proof family obtained by restoring the base coordinate. -/
def longCodeQuotientLabelFamilyToProofFamily
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (L : LongCodeQuotientLabelFamily (q := q) G) :
    LongCodeProofFamily (q := q) G :=
  fun v => longCodeQuotientLabelToFolded (q := q) (R := R) (L v)

/-- The proof family restored from a quotient-label family is folded at every right vertex. -/
theorem longCodeQuotientLabelFamilyToProofFamily_folded
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (L : LongCodeQuotientLabelFamily (q := q) G) :
    ∀ v, LongCodeFolded (q := q) (R := R)
      (longCodeQuotientLabelFamilyToProofFamily (q := q) (R := R) G L v) := by
  intro v
  exact longCodeQuotientLabelToFolded_folded (q := q) (R := R) (L v)

/-- Quotient labels extracted from a folded proof family. -/
def longCodeFoldedProofFamilyToQuotientLabelFamily
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (q := q) (R := R) (F v)) :
    LongCodeQuotientLabelFamily (q := q) G :=
  fun v => longCodeFoldedToQuotientLabel (q := q) (R := R) (F v) (hF v)

/-- Vertex type of the quotient-level weighted unique-constraint system sampled by the verifier. -/
abbrev LongCodeQuotientVertex
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D) :=
  G.V × LongCodeShiftQuotient q R

/-- Left endpoint of the sampled quotient constraint. -/
def longCodeVerifierConstraintLhs
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (u : G.U) (x : LongCodePoint q R) (kk : Fin D × Fin D) :
    LongCodeQuotientVertex (q := q) G :=
  (G.edgeVertex u kk.1,
    Quotient.mk (longCodeConstShiftSetoid q R)
      (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x))

/-- Right endpoint of the sampled quotient constraint. -/
def longCodeVerifierConstraintRhs
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (u : G.U) (y : LongCodePoint q R) (kk : Fin D × Fin D) :
    LongCodeQuotientVertex (q := q) G :=
  (G.edgeVertex u kk.2,
    Quotient.mk (longCodeConstShiftSetoid q R)
      (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y))

/-- Offset in the sampled quotient constraint. -/
def longCodeVerifierConstraintOffset
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (u : G.U) (x y : LongCodePoint q R) (kk : Fin D × Fin D) :
    LongCodeValue q :=
  longCodeLiteralConstraintOffset (q := q)
    (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x)
    (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y)

/-- The literal unique-constraint sampled by one verifier query. -/
def longCodeVerifierConstraintAccepts
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (L : LongCodeQuotientLabelFamily (q := q) G)
    (u : G.U) (x y : LongCodePoint q R) (kk : Fin D × Fin D) : Prop :=
  L (G.edgeVertex u kk.1)
      (Quotient.mk (longCodeConstShiftSetoid q R)
        (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x))
    =
  L (G.edgeVertex u kk.2)
      (Quotient.mk (longCodeConstShiftSetoid q R)
        (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y))
    + longCodeVerifierConstraintOffset (q := q) (R := R) G u x y kk

/-- Weighted acceptance value of the verifier viewed as a quotient-level unique-constraint system.
-/
def longCodeQuotientGameValue
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (ρ : ℝ) (L : LongCodeQuotientLabelFamily (q := q) G) : ℝ :=
  by
    classical
    exact
      Probability.avg fun u : G.U =>
        Probability.avg fun x : LongCodePoint q R =>
          ∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) ρ x y *
              Probability.avg (fun kk : Fin D × Fin D =>
                if longCodeVerifierConstraintAccepts (q := q) (R := R) G L u x y kk
                then 1 else 0)

/-- Finite verifier sample space for the quotient game: a left vertex, noisy query pair, and the
sampled ordered edge pair. -/
abbrev LongCodeVerifierSample
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D) :=
  G.U × (LongCodePoint q R × (LongCodePoint q R × (Fin D × Fin D)))

/-- The left vertex of a verifier sample. -/
def longCodeVerifierSample.u
    {q R D : ℕ} [NeZero q] {G : LongCodeOuter R D}
    (s : LongCodeVerifierSample (q := q) G) : G.U :=
  s.1

/-- The first query point of a verifier sample. -/
def longCodeVerifierSample.x
    {q R D : ℕ} [NeZero q] {G : LongCodeOuter R D}
    (s : LongCodeVerifierSample (q := q) G) : LongCodePoint q R :=
  s.2.1

/-- The second (noisy) query point of a verifier sample. -/
def longCodeVerifierSample.y
    {q R D : ℕ} [NeZero q] {G : LongCodeOuter R D}
    (s : LongCodeVerifierSample (q := q) G) : LongCodePoint q R :=
  s.2.2.1

/-- The ordered pair of edge indices of a verifier sample. -/
def longCodeVerifierSample.kk
    {q R D : ℕ} [NeZero q] {G : LongCodeOuter R D}
    (s : LongCodeVerifierSample (q := q) G) : Fin D × Fin D :=
  s.2.2.2

/-- Weight of one concrete verifier sample in the quotient game. -/
def longCodeVerifierSampleWeight
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (ρ : ℝ) : LongCodeVerifierSample (q := q) G → ℝ
  | (_, (x, (y, _))) =>
      longCodeKernel (q := q) (R := R) ρ x y *
        ((Fintype.card G.U : ℝ)⁻¹) *
        ((Fintype.card (Fin D × Fin D) : ℝ)⁻¹) *
        ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹)

/-- Acceptance indicator of one concrete verifier sample in the quotient game. -/
def longCodeVerifierSampleAccepts
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (L : LongCodeQuotientLabelFamily (q := q) G) :
    LongCodeVerifierSample (q := q) G → Prop
  | (u, (x, (y, kk))) =>
      longCodeVerifierConstraintAccepts (q := q) (R := R) G L u x y kk

/-- Indicator of acceptance for one concrete verifier sample. -/
def longCodeVerifierSampleIndicator
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (L : LongCodeQuotientLabelFamily (q := q) G) :
    LongCodeVerifierSample (q := q) G → ℝ := by
  classical
  intro s
  exact if longCodeVerifierSampleAccepts (q := q) (R := R) G L s then 1 else 0

/-- Number of ordered edge pairs `(k₁,k₂)` accepted by the quotient constraint for a fixed
`(u,x,y)` verifier sample. -/
def longCodeVerifierConstraintCount
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (L : LongCodeQuotientLabelFamily (q := q) G)
    (u : G.U) (x y : LongCodePoint q R) : ℕ := by
  classical
  exact
    (Finset.univ.filter
      (fun kk : Fin D × Fin D =>
        longCodeVerifierConstraintAccepts (q := q) (R := R) G L u x y kk)).card

theorem longCodeQuotientGameValue_eq_weightedTripleSum
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ : ℝ) (L : LongCodeQuotientLabelFamily (q := q) G) :
    longCodeQuotientGameValue (q := q) (R := R) G ρ L
      =
    ∑ u : G.U,
      ∑ x : LongCodePoint q R,
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y *
            ((Fintype.card G.U : ℝ)⁻¹ *
              ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹ *
                ((Fintype.card (Fin D × Fin D) : ℝ)⁻¹ *
                  ((longCodeVerifierConstraintCount (q := q) (R := R) G L u x y : ℕ) : ℝ)))) := by
  classical
  unfold longCodeQuotientGameValue
  unfold Probability.avg
  simp [div_eq_mul_inv, longCodeVerifierConstraintCount, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

theorem sum_longCodeVerifierSampleWeight_eq_one
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ : ℝ) :
    ∑ s : LongCodeVerifierSample (q := q) G,
      longCodeVerifierSampleWeight (q := q) (R := R) G ρ s
      =
    1 := by
  classical
  calc
    ∑ s : LongCodeVerifierSample (q := q) G,
        longCodeVerifierSampleWeight (q := q) (R := R) G ρ s
      =
        Probability.avg (fun u : G.U =>
          Probability.avg (fun x : LongCodePoint q R =>
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                Probability.avg (fun _ : Fin D × Fin D => (1 : ℝ)))) := by
          unfold longCodeVerifierSampleWeight Probability.avg
          simp [div_eq_mul_inv, Fintype.sum_prod_type, Finset.mul_sum,
            mul_assoc, mul_left_comm, mul_comm]
    _ =
        Probability.avg (fun u : G.U =>
          Probability.avg (fun x : LongCodePoint q R =>
            ∑ y : LongCodePoint q R, longCodeKernel (q := q) (R := R) ρ x y)) := by
          apply avg_congr
          intro u
          apply avg_congr
          intro x
          simp [avg_const]
    _ = Probability.avg (fun _u : G.U => Probability.avg (fun _x : LongCodePoint q R => (1 : ℝ))) := by
          apply avg_congr
          intro u
          apply avg_congr
          intro x
          rw [sum_longCodeKernel_eq_one (q := q) (R := R) ρ x]
    _ = Probability.avg (fun _u : G.U => (1 : ℝ)) := by
          apply avg_congr
          intro u
          rw [avg_const]
    _ = 1 := by
          rw [avg_const]

theorem longCodeVerifierConstraintAccepts_iff
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (L : LongCodeQuotientLabelFamily (q := q) G)
    (u : G.U) (x y : LongCodePoint q R) (kk : Fin D × Fin D) :
    longCodeVerifierConstraintAccepts (q := q) (R := R) G L u x y kk
      ↔
    longCodeQuotientLabelFamilyToProofFamily (q := q) (R := R) G L
        (G.edgeVertex u kk.1)
        (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x)
      =
    longCodeQuotientLabelFamilyToProofFamily (q := q) (R := R) G L
        (G.edgeVertex u kk.2)
        (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y) := by
  simpa [longCodeVerifierConstraintAccepts, longCodeVerifierConstraintOffset,
    longCodeQuotientLabelFamilyToProofFamily] using
    (longCodeQuotientLabelToFolded_eq_iff
      (q := q) (R := R)
      (L (G.edgeVertex u kk.1))
      (L (G.edgeVertex u kk.2))
      (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x)
      (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y)).symm

/-- The verifier's acceptance probability on the folded proof family restored from quotient labels
`L` equals the weighted value of `L` in the quotient unique-constraint system. -/
theorem longCodeVerifierAcceptance_eq_quotientGameValue
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (ρ : ℝ) (L : LongCodeQuotientLabelFamily (q := q) G) :
    longCodeVerifierAcceptance (q := q) G ρ
        (longCodeQuotientLabelFamilyToProofFamily (q := q) (R := R) G L)
      =
    longCodeQuotientGameValue (q := q) (R := R) G ρ L := by
  unfold longCodeVerifierAcceptance longCodeQuotientGameValue
  refine avg_congr ?_
  intro u
  refine avg_congr ?_
  intro x
  refine Finset.sum_congr rfl ?_
  intro y hy
  congr 1
  refine avg_congr ?_
  intro kk
  by_cases h :
      longCodeVerifierConstraintAccepts (q := q) (R := R) G L u x y kk
  · have heq := (longCodeVerifierConstraintAccepts_iff (q := q) (R := R) G L u x y kk).1 h
    rw [ite_eq_left heq, ite_eq_left h]
  · have hneq :
        longCodeQuotientLabelFamilyToProofFamily (q := q) (R := R) G L
            (G.edgeVertex u kk.1)
            (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x)
          ≠
        longCodeQuotientLabelFamilyToProofFamily (q := q) (R := R) G L
            (G.edgeVertex u kk.2)
            (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y) := by
      intro heq
      exact h ((longCodeVerifierConstraintAccepts_iff (q := q) (R := R) G L u x y kk).2 heq)
    rw [ite_eq_right hneq, ite_eq_right h]

/-- For a folded proof family `F`, the verifier's acceptance probability equals the quotient-game
value of the quotient labels extracted from `F`. -/
theorem longCodeVerifierAcceptance_eq_quotientGameValue_of_folded
    {q R D : ℕ} [NeZero q] [NeZero R] (G : LongCodeOuter R D)
    (ρ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (q := q) (R := R) (F v)) :
    longCodeVerifierAcceptance (q := q) G ρ F
      =
    longCodeQuotientGameValue (q := q) (R := R) G ρ
      (longCodeFoldedProofFamilyToQuotientLabelFamily (q := q) (R := R) G F hF) := by
  calc
    longCodeVerifierAcceptance (q := q) G ρ F
        =
      longCodeVerifierAcceptance (q := q) G ρ
        (longCodeQuotientLabelFamilyToProofFamily (q := q) (R := R) G
          (longCodeFoldedProofFamilyToQuotientLabelFamily (q := q) (R := R) G F hF)) := by
            congr 1
            funext v
            symm
            exact longCodeQuotientLabel_leftInverse (q := q) (R := R) (F v) (hF v)
    _ = longCodeQuotientGameValue (q := q) (R := R) G ρ
          (longCodeFoldedProofFamilyToQuotientLabelFamily (q := q) (R := R) G F hF) := by
            exact longCodeVerifierAcceptance_eq_quotientGameValue (q := q) (R := R) G ρ _

end

end
end UniqueGames
