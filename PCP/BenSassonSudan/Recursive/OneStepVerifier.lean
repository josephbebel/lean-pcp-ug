import PCP.BenSassonSudan.Recursive.OneStepSoundness
import PCP.BenSassonSudan.Recursive.PolynomialDecomposition
import PCP.BenSassonSudan.Recursive.RandomTape

/-!
# One-step recursive RS-PCPP verifier

This file builds the one-step verifier of Definition 6.7 of Ben-Sasson–Sudan (full version) as a
`PCPPVerifier` for the Reed–Solomon code of degree `|L₀| · (|L₁| / 8)` on `L₀ ⊔ L₁`, from row and
column child verifiers with soundness curve `t ↦ t / κ`; its soundness curve is
`δ ↦ δ / (704 κ)`. Completeness uses the decomposition of a low-degree polynomial in powers of the
vanishing polynomial of `L₀`; soundness reads an arbitrary proof oracle as the three structured
proof parts and applies `structuredOneStepSoundness_linear`.

`structuredRecursivePCPPVerifier` samples a branch bit and independent row and column samples;
`structuredRecursiveBitTapePCPPVerifier` is the same verifier run on a single common binary tape,
as in the paper.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
/-- The one-step recursive verifier of Definition 6.7 on the product random space
`structuredRecursiveRandom L₁ L₀₀ Rand`: a branch bit selects a row test (a random `β ∈ L₁` and the
row child verifier on row `β`) or a column test (a random `α ∈ L₀₀` and the column child verifier
on column `α`). It is a PCPP verifier for the Reed–Solomon code of degree `|L₀| · (|L₁| / 8)` on
`L₀ ⊔ L₁` with soundness curve `δ ↦ δ / (704 κ)`, given child verifiers with curve
`t ↦ t / κ`. -/
def structuredRecursivePCPPVerifier
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00]
    [Fintype (↥(L0 ⊔ L1))]
    (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (hdiv : 8 ∣ Fintype.card L1)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand]
    (κ : ℝ) (hκ : 0 < κ)
    [∀ β : L1, Fintype (RowIndex β)]
    [∀ α : L00, Fintype (ColumnIndex α)]
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand
      (fun t : ℝ => t / κ) inferInstance inferInstance) :
    PCPPVerifier
      (Index := parentCoordinates (L0 ⊔ L1))
      (ProofIndex := structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex)
      q (structuredRecursiveRandom L1 L00 Rand)
      (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
        (Fintype.card L0 * (Fintype.card L1 / 8)))
      (fun δ : ℝ => δ / (704 * κ)) := by
  classical
  let parentQuery :
      structuredRecursiveRandom L1 L00 Rand → Fin q →
        parentCoordinates (L0 ⊔ L1) ⊕
          structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex :=
    fun r i =>
      Sum.map (parentCoordinateEquiv (L0 ⊔ L1)) (fun z => z)
        (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V r i)
  refine
    { query := parentQuery
      accept := structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex q Rand
        (fun t : ℝ => t / κ) inferInstance inferInstance V
      completeness := ?_
      soundness := ?_ }
  · intro x hx
    rcases hx with ⟨P, hP, rfl⟩
    have hquotpos : 0 < Fintype.card L1 / 8 := by
      rcases hdiv with ⟨k, hk⟩
      have hcardpos : 0 < Fintype.card L1 := Fintype.card_pos
      omega
    have hPnat : P.natDegree ≤
        Fintype.card L0 * (Fintype.card L1 / 8) - 1 :=
      degreeLessThan_natDegree_le P
        (Fintype.card L0 * (Fintype.card L1 / 8)) hP
    have hPstrict : P.natDegree <
        Fintype.card L0 * (Fintype.card L1 / 8) := by
      exact lt_of_le_of_lt hPnat
        (Nat.sub_lt (Nat.mul_pos Fintype.card_pos hquotpos) (by omega))
    have hq : (additiveVanishingPolynomial L0).Monic :=
      additiveVanishingPolynomial_monic L0
    have hqdeg : 0 < (additiveVanishingPolynomial L0).degree := by
      rw [Polynomial.degree_eq_natDegree hq.ne_zero,
        additiveVanishingPolynomial_natDegree]
      exact_mod_cast
        (Fintype.card_pos_iff.mpr (show Nonempty L0 from ⟨0⟩))
    obtain ⟨Q, hQeval, hQcoeff₀, hQbound⟩ :=
      exists_nestedPolynomialRepresentation
        (additiveVanishingPolynomial L0) P hq hqdeg
    have hQcoeff : ∀ i, (Q.coeff i).degree <
        (Fintype.card L0 : WithBot ℕ) := by
      intro i
      have hi := hQcoeff₀ i
      rw [Polynomial.degree_eq_natDegree hq.ne_zero,
        additiveVanishingPolynomial_natDegree] at hi
      exact hi
    have hQ : Q.natDegree < Fintype.card L1 / 8 := by
      calc
        Q.natDegree = P.natDegree / Fintype.card L0 := by
          simpa [additiveVanishingPolynomial_natDegree] using hQbound
        _ < Fintype.card L1 / 8 := Nat.div_lt_of_lt_mul hPstrict
    obtain ⟨π, hπ⟩ := structuredRecursiveCompleteness_honest
      L0 L1 L00 extra hL0 hdisj u v hL00 hu hv hextra P Q hQeval hQcoeff hQ
      RowIndex ColumnIndex q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V
    refine ⟨structuredProofValue L0 L1 L00 extra RowIndex ColumnIndex π, ?_⟩
    intro R
    have hanswers :
        (fun i => Sum.elim (evaluationTable (parentCoordinates (L0 ⊔ L1)) P)
          (structuredProofValue L0 L1 L00 extra RowIndex ColumnIndex π)
          (parentQuery R i)) =
        (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex
          (fun a => P.eval (a : F)) π
          (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V R i)) := by
      funext i
      cases hquery : structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex
          ColumnIndex q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V R i with
      | inl a =>
          simp [parentQuery, hquery, structuredParentOracle, evaluationTable,
            parentCoordinateEquiv_apply]
      | inr j =>
          simp [parentQuery, hquery, structuredParentOracle]
    rw [hanswers]
    exact hπ R
  · intro δ x hδ π
    let π' : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex :=
      { partialOracle := fun s => π (Sum.inl s)
        rowOracle := fun β i => π (Sum.inr (Sum.inl ⟨β, i⟩))
        columnOracle := fun α i => π (Sum.inr (Sum.inr ⟨α, i⟩)) }
    let p : (↥(L0 ⊔ L1)) → F := fun a =>
      x ((parentCoordinateEquiv (L0 ⊔ L1)) a)
    have hδ' : δ ≤ distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * (Fintype.card L1 / 8)))
        (fun z : parentCoordinates (L0 ⊔ L1) =>
          p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) := by
      simpa [p]
        using hδ
    have hstep := structuredOneStepSoundness_linear
      L0 L1 L00 extra hL0 hdisj u v hL00 hu hv hextra hdiv
      RowIndex ColumnIndex q Rand κ hκ inferInstance inferInstance V p π' δ hδ'
    have hanswers : ∀ R : structuredRecursiveRandom L1 L00 Rand,
        (fun i => Sum.elim x
          π
          (parentQuery R i)) =
        (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π'
          (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V R i)) := by
      intro R
      funext i
      cases hquery : structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex
          ColumnIndex q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V R i with
      | inl a =>
          simp [parentQuery, hquery, structuredParentOracle, π', p]
      | inr j =>
          simp [parentQuery, hquery, structuredParentOracle, structuredProofValue, π']
          cases j with
          | inl s => rfl
          | inr j =>
              cases j with
              | inl row => rfl
              | inr column => rfl
    have hevent :
        structuredRecursiveReject L0 L1 L00 extra hL0 RowIndex ColumnIndex q Rand
          (fun t : ℝ => t / κ) inferInstance inferInstance V p π' =
        (fun R => ¬ structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex
          q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V R
          (fun i => Sum.elim x
            π
            (parentQuery R i))) := by
      funext R
      apply propext
      simp only [structuredRecursiveReject]
      rw [hanswers R]
    calc
      δ / (704 * κ) ≤
          Probability.eventProb
            (structuredRecursiveReject L0 L1 L00 extra hL0 RowIndex ColumnIndex
              q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V p π') := hstep
      _ = Probability.eventProb (fun R => ¬ structuredRecursiveAccept L0 L1 L00 extra
          RowIndex ColumnIndex q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V R
          (fun i => Sum.elim x π (parentQuery R i))) := by rw [hevent]

/-- The rejection event of a verifier `W` that runs the one-step test splits by the branch bit:
on the row branch it depends only on the row sample, and on the column branch only on the column
sample (the other sample is replaced by a fixed one). This is the event identity used before
moving the test to a common bit tape. -/
theorem structuredLogicalRejectEvent_split
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00]
    [Fintype (↥(L0 ⊔ L1))]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand]
    (κ : ℝ)
    [∀ β : L1, Fintype (RowIndex β)]
    [∀ α : L00, Fintype (ColumnIndex α)]
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand
      (fun t : ℝ => t / κ) inferInstance inferInstance)
    (W : PCPPVerifier
      (Index := parentCoordinates (L0 ⊔ L1))
      (ProofIndex := structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex)
      q (structuredRecursiveRandom L1 L00 Rand)
      (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
        (Fintype.card L0 * (Fintype.card L1 / 8)))
      (fun δ : ℝ => δ / (704 * κ)))
    (r0 : Rand)
    (hWaccept : ∀ (R : structuredRecursiveRandom L1 L00 Rand)
      (answers : Fin q → F),
      W.accept R answers =
        structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex q Rand
          (fun t : ℝ => t / κ) inferInstance inferInstance V R answers)
    (hrowQuery : ∀ (β : L1) (R : Rand) (α : L00) (R' : Rand) (i : Fin q),
      W.query (true, (β, R), (α, R')) i =
        W.query (true, (β, R), (0, r0)) i)
    (hcolumnQuery : ∀ (β : L1) (R : Rand) (α : L00) (R' : Rand) (i : Fin q),
      W.query (false, (β, R), (α, R')) i =
        W.query (false, (0, r0), (α, R')) i)
    (x : Word (parentCoordinates (L0 ⊔ L1)) F)
    (π : structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex → F) :
    (fun z : structuredRecursiveRandom L1 L00 Rand =>
      ¬ W.accept z (fun i => Sum.elim x π (W.query z i))) =
      (fun z : structuredRecursiveRandom L1 L00 Rand =>
        if z.1 then
          ¬ W.accept (true, z.2.1, (0, r0))
            (fun i => Sum.elim x π (W.query (true, z.2.1, (0, r0)) i))
        else
          ¬ W.accept (false, (0, r0), z.2.2)
            (fun i => Sum.elim x π (W.query (false, (0, r0), z.2.2) i))) := by
  let Erow : L1 × Rand → Prop := fun z =>
    ¬ W.accept (true, z, (0, r0))
      (fun i => Sum.elim x π (W.query (true, z, (0, r0)) i))
  let Ecol : L00 × Rand → Prop := fun z =>
    ¬ W.accept (false, (0, r0), z)
      (fun i => Sum.elim x π (W.query (false, (0, r0), z) i))
  change (fun z : structuredRecursiveRandom L1 L00 Rand =>
      ¬ W.accept z (fun i => Sum.elim x π (W.query z i))) =
    (fun z : structuredRecursiveRandom L1 L00 Rand =>
      if z.1 then Erow z.2.1 else Ecol z.2.2)
  funext z
  rcases z with ⟨b, ⟨β, R⟩, ⟨α, R'⟩⟩
  cases b
  · simp only [Ecol]
    rw [hWaccept, hWaccept]
    simp only [structuredRecursiveAccept]
    have hfun :
        (fun i => Sum.elim x π (W.query (false, (β, R), (α, R')) i)) =
        (fun i => Sum.elim x π (W.query (false, (0, r0), (α, R')) i)) := by
      funext i
      rw [hcolumnQuery]
    rw [hfun]
    simp [Erow]
  · simp only [Erow, ↓reduceIte]
    rw [hWaccept, hWaccept]
    simp only [structuredRecursiveAccept]
    have hfun :
        (fun i => Sum.elim x π (W.query (true, (β, R), (α, R')) i)) =
        (fun i => Sum.elim x π (W.query (true, (β, R), (0, r0)) i)) := by
      funext i
      rw [hrowQuery]
    rw [hfun]
    simp

/-- On the common bit tape, the rejection event of the one-step test is, pointwise, the rejection
event of the product-space test at the decoded row or column sample, according to the branch
bit. This is the event identity used to transport rejection probabilities to the common tape. -/
theorem structuredBitTapeRejectEvent_split
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00]
    [Fintype (↥(L0 ⊔ L1))]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand]
    (κ : ℝ)
    [∀ β : L1, Fintype (RowIndex β)]
    [∀ α : L00, Fintype (ColumnIndex α)]
    (n1 n00 r m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ L1)
    (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (er : (Fin r → ZMod 2) ≃ Rand)
    (hr : n1 + r ≤ m) (hc : n00 + r ≤ m)
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand
      (fun t : ℝ => t / κ) inferInstance inferInstance)
    (W : PCPPVerifier
      (Index := parentCoordinates (L0 ⊔ L1))
      (ProofIndex := structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex)
      q (structuredRecursiveRandom L1 L00 Rand)
      (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
        (Fintype.card L0 * (Fintype.card L1 / 8)))
      (fun δ : ℝ => δ / (704 * κ)))
    (r0 : Rand)
    (hWaccept : ∀ (R : structuredRecursiveRandom L1 L00 Rand)
      (answers : Fin q → F),
      W.accept R answers =
        structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex q Rand
          (fun t : ℝ => t / κ) inferInstance inferInstance V R answers)
    (parentQuery : structuredRecursiveBitTape m → Fin q →
      parentCoordinates (L0 ⊔ L1) ⊕
        structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex)
    (decode : structuredRecursiveBitTape m →
      structuredRecursiveRandom L1 L00 Rand)
    (hdecode : ∀ t, decode t =
      structuredRecursiveRandom_of_bitTape L1 L00 n1 n00 r m e1 e00 er hr hc t)
    (hbitQuery : ∀ (t : structuredRecursiveBitTape m) (i : Fin q),
      W.query (decode t) i = parentQuery t i)
    (hr0 : r0 = Classical.choice (inferInstance : Nonempty Rand))
    (x : Word (parentCoordinates (L0 ⊔ L1)) F)
    (π : structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex → F) :
    (fun t : structuredRecursiveBitTape m =>
      ¬ structuredRecursiveAccept_from_bitTape L0 L1 L00 extra
        RowIndex ColumnIndex q n1 n00 r m Rand (fun t : ℝ => t / κ)
        inferInstance inferInstance e1 e00 er hr hc V t
        (fun i => Sum.elim x π (parentQuery t i))) =
      (fun t : structuredRecursiveBitTape m =>
        if t.1 then
          ¬ W.accept (true,
              structuredRecursiveBitPairDecode n1 r m e1 er hr t.2, (0, r0))
            (fun i => Sum.elim x π
              (W.query (true,
                structuredRecursiveBitPairDecode n1 r m e1 er hr t.2,
                (0, r0)) i))
        else
          ¬ W.accept (false, (0, r0),
              structuredRecursiveBitPairDecode n00 r m e00 er hc t.2)
            (fun i => Sum.elim x π
              (W.query (false, (0, r0),
                structuredRecursiveBitPairDecode n00 r m e00 er hc t.2) i))) := by
  let Erow : L1 × Rand → Prop := fun z =>
    ¬ W.accept (true, z, (0, r0))
      (fun i => Sum.elim x π (W.query (true, z, (0, r0)) i))
  let Ecol : L00 × Rand → Prop := fun z =>
    ¬ W.accept (false, (0, r0), z)
      (fun i => Sum.elim x π (W.query (false, (0, r0), z) i))
  change (fun t : structuredRecursiveBitTape m =>
      ¬ structuredRecursiveAccept_from_bitTape L0 L1 L00 extra
        RowIndex ColumnIndex q n1 n00 r m Rand (fun t : ℝ => t / κ)
        inferInstance inferInstance e1 e00 er hr hc V t
        (fun i => Sum.elim x π (parentQuery t i))) =
    (fun t : structuredRecursiveBitTape m =>
      if t.1 then
        Erow (structuredRecursiveBitPairDecode n1 r m e1 er hr t.2)
      else
        Ecol (structuredRecursiveBitPairDecode n00 r m e00 er hc t.2))
  funext t
  rcases t with ⟨b, bits⟩
  cases b
  · have hdecode' : decode (false, bits) = (false, (0, r0),
        structuredRecursiveBitPairDecode n00 r m e00 er hc bits) := by
      rw [hdecode]
      simp [structuredRecursiveRandom_of_bitTape, hr0]
    apply propext
    simp only [structuredRecursiveAccept_from_bitTape, Bool.false_eq_true,
      ↓reduceIte]
    rw [← hdecode (false, bits)]
    rw [hdecode']
    rw [← hWaccept]
    simp only [Ecol]
    have hfun :
        (fun i => Sum.elim x π (parentQuery (false, bits) i)) =
        (fun i => Sum.elim x π
          (W.query (false, (0, r0),
            structuredRecursiveBitPairDecode n00 r m e00 er hc bits) i)) := by
      funext i
      rw [← hbitQuery]
      simp [hdecode']
    rw [hfun]
  · have hdecode' : decode (true, bits) = (true,
        structuredRecursiveBitPairDecode n1 r m e1 er hr bits, (0, r0)) := by
      rw [hdecode]
      simp [structuredRecursiveRandom_of_bitTape, hr0]
    apply propext
    simp only [structuredRecursiveAccept_from_bitTape, ↓reduceIte]
    rw [← hdecode (true, bits)]
    rw [hdecode']
    rw [← hWaccept]
    simp only [Erow]
    have hfun :
        (fun i => Sum.elim x π (parentQuery (true, bits) i)) =
        (fun i => Sum.elim x π
          (W.query (true, structuredRecursiveBitPairDecode n1 r m e1 er hr bits,
            (0, r0)) i)) := by
      funext i
      rw [← hbitQuery]
      simp [hdecode']
    rw [hfun]

set_option maxHeartbeats 2000000 in
/-- Soundness of the one-step test on the common bit tape: rejection probability at least
`δ / (704 κ)` for every input at distance at least `δ` from the code and every proof. It combines
the soundness of the product-space verifier with the two event identities above. -/
theorem structuredRecursiveBitTape_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00]
    [Fintype (↥(L0 ⊔ L1))]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand]
    (κ : ℝ)
    [∀ β : L1, Fintype (RowIndex β)]
    [∀ α : L00, Fintype (ColumnIndex α)]
    (n1 n00 r m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ L1)
    (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (er : (Fin r → ZMod 2) ≃ Rand)
    (hr : n1 + r ≤ m) (hc : n00 + r ≤ m)
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand
      (fun t : ℝ => t / κ) inferInstance inferInstance)
    (W : PCPPVerifier
      (Index := parentCoordinates (L0 ⊔ L1))
      (ProofIndex := structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex)
      q (structuredRecursiveRandom L1 L00 Rand)
      (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
        (Fintype.card L0 * (Fintype.card L1 / 8)))
      (fun δ : ℝ => δ / (704 * κ)))
    (r0 : Rand)
    (hWaccept : ∀ (R : structuredRecursiveRandom L1 L00 Rand)
      (answers : Fin q → F),
      W.accept R answers =
        structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex q Rand
          (fun t : ℝ => t / κ) inferInstance inferInstance V R answers)
    (hrowQuery : ∀ (β : L1) (R : Rand) (α : L00) (R' : Rand) (i : Fin q),
      W.query (true, (β, R), (α, R')) i =
        W.query (true, (β, R), (0, r0)) i)
    (hcolumnQuery : ∀ (β : L1) (R : Rand) (α : L00) (R' : Rand) (i : Fin q),
      W.query (false, (β, R), (α, R')) i =
        W.query (false, (0, r0), (α, R')) i)
    (parentQuery : structuredRecursiveBitTape m → Fin q →
      parentCoordinates (L0 ⊔ L1) ⊕
        structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex)
    (decode : structuredRecursiveBitTape m →
      structuredRecursiveRandom L1 L00 Rand)
    (hdecode : ∀ t, decode t =
      structuredRecursiveRandom_of_bitTape L1 L00 n1 n00 r m e1 e00 er hr hc t)
    (hbitQuery : ∀ (t : structuredRecursiveBitTape m) (i : Fin q),
      W.query (decode t) i = parentQuery t i)
    (hr0 : r0 = Classical.choice (inferInstance : Nonempty Rand)) :
    ∀ δ x, δ ≤ distanceFromCode
      (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
        (Fintype.card L0 * (Fintype.card L1 / 8))) x →
      ∀ π, δ / (704 * κ) ≤ Probability.eventProb
        (fun t : structuredRecursiveBitTape m =>
          ¬ structuredRecursiveAccept_from_bitTape L0 L1 L00 extra
            RowIndex ColumnIndex q n1 n00 r m Rand (fun t : ℝ => t / κ)
            inferInstance inferInstance e1 e00 er hr hc V t
            (fun i => Sum.elim x π (parentQuery t i))) := by
  intro δ x hδ π
  have hW := W.soundness δ x hδ π
  let Erow : L1 × Rand → Prop := fun z =>
    ¬ W.accept (true, z, (0, r0))
      (fun i => Sum.elim x π (W.query (true, z, (0, r0)) i))
  let Ecol : L00 × Rand → Prop := fun z =>
    ¬ W.accept (false, (0, r0), z)
      (fun i => Sum.elim x π (W.query (false, (0, r0), z) i))
  have hlogicalEvent :
      (fun z : structuredRecursiveRandom L1 L00 Rand =>
        ¬ W.accept z (fun i => Sum.elim x π (W.query z i))) =
      (fun z : structuredRecursiveRandom L1 L00 Rand =>
        if z.1 then Erow z.2.1 else Ecol z.2.2) := by
    simpa [Erow, Ecol, hr0] using
      (structuredLogicalRejectEvent_split L0 L1 L00 extra RowIndex ColumnIndex
        q Rand κ V W r0 hWaccept hrowQuery hcolumnQuery x π)
  have hbitEvent :
      (fun t : structuredRecursiveBitTape m =>
        ¬ structuredRecursiveAccept_from_bitTape L0 L1 L00 extra
          RowIndex ColumnIndex q n1 n00 r m Rand (fun t : ℝ => t / κ)
          inferInstance inferInstance e1 e00 er hr hc V t
          (fun i => Sum.elim x π (parentQuery t i))) =
      (fun t : structuredRecursiveBitTape m =>
        if t.1 then
          Erow (structuredRecursiveBitPairDecode n1 r m e1 er hr t.2)
        else
          Ecol (structuredRecursiveBitPairDecode n00 r m e00 er hc t.2)) := by
    simpa [Erow, Ecol, hr0] using
      (structuredBitTapeRejectEvent_split L0 L1 L00 extra RowIndex ColumnIndex
        q Rand κ n1 n00 r m e1 e00 er hr hc V W r0 hWaccept parentQuery decode
        hdecode hbitQuery hr0 x π)
  have hprob := structuredRecursiveBitTape_eventProb_eq_logical
    L1 L00 n1 n00 r m e1 e00 er hr hc Erow Ecol
  change δ / (704 * κ) ≤ Probability.eventProb (fun t : structuredRecursiveBitTape m =>
    ¬ structuredRecursiveAccept_from_bitTape L0 L1 L00 extra
      RowIndex ColumnIndex q n1 n00 r m Rand (fun t : ℝ => t / κ)
      inferInstance inferInstance e1 e00 er hr hc V t
      (fun i => Sum.elim x π (parentQuery t i)))
  calc
    δ / (704 * κ) ≤ Probability.eventProb
        (fun z : structuredRecursiveRandom L1 L00 Rand =>
          ¬ W.accept z (fun i => Sum.elim x π (W.query z i))) := hW
    _ = Probability.eventProb (fun z : structuredRecursiveRandom L1 L00 Rand =>
        if z.1 then Erow z.2.1 else Ecol z.2.2) := by
          rw [hlogicalEvent]
    _ = Probability.eventProb (fun t : structuredRecursiveBitTape m =>
        if t.1 then
          Erow (structuredRecursiveBitPairDecode n1 r m e1 er hr t.2)
        else
          Ecol (structuredRecursiveBitPairDecode n00 r m e00 er hc t.2)) := by
          exact hprob.symm
    _ = Probability.eventProb (fun t : structuredRecursiveBitTape m =>
        ¬ structuredRecursiveAccept_from_bitTape L0 L1 L00 extra
          RowIndex ColumnIndex q n1 n00 r m Rand (fun t : ℝ => t / κ)
          inferInstance inferInstance e1 e00 er hr hc V t
          (fun i => Sum.elim x π (parentQuery t i))) := by
          rw [hbitEvent]

set_option maxHeartbeats 2000000 in
/-- The one-step recursive verifier of Definition 6.7 on a single common binary tape
`structuredRecursiveBitTape m`: one branch bit and `m` bits, whose prefixes are decoded (through
`e1`, `e00`, `er`) into the row or column sample and the child's randomness. It has the same
queries and acceptance as `structuredRecursivePCPPVerifier` after decoding, and the same
soundness curve `δ ↦ δ / (704 κ)`. -/
def structuredRecursiveBitTapePCPPVerifier
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00]
    [Fintype (↥(L0 ⊔ L1))]
    (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (hdiv : 8 ∣ Fintype.card L1)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand]
    (κ : ℝ) (hκ : 0 < κ)
    [∀ β : L1, Fintype (RowIndex β)]
    [∀ α : L00, Fintype (ColumnIndex α)]
    (n1 n00 r m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ L1)
    (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (er : (Fin r → ZMod 2) ≃ Rand)
    (hr : n1 + r ≤ m) (hc : n00 + r ≤ m)
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand
      (fun t : ℝ => t / κ) inferInstance inferInstance) :
    PCPPVerifier
      (Index := parentCoordinates (L0 ⊔ L1))
      (ProofIndex := structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex)
      q (structuredRecursiveBitTape m)
      (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
        (Fintype.card L0 * (Fintype.card L1 / 8)))
      (fun δ : ℝ => δ / (704 * κ)) := by
  classical
  let W := structuredRecursivePCPPVerifier
    L0 L1 L00 extra hL0 hdisj u v hL00 hu hv hextra hdiv
    RowIndex ColumnIndex q Rand κ hκ V
  let parentQuery :
      structuredRecursiveBitTape m → Fin q →
        parentCoordinates (L0 ⊔ L1) ⊕
          structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex :=
    fun t i =>
      Sum.map (parentCoordinateEquiv (L0 ⊔ L1)) (fun z => z)
        (structuredRecursiveQuery_from_bitTape L0 L1 L00 extra hL0 RowIndex
          ColumnIndex q n1 n00 r m Rand (fun t : ℝ => t / κ)
          inferInstance inferInstance e1 e00 er hr hc V t i)
  let r0 : Rand := Classical.choice (inferInstance : Nonempty Rand)
  let decode : structuredRecursiveBitTape m → structuredRecursiveRandom L1 L00 Rand :=
    fun t => structuredRecursiveRandom_of_bitTape L1 L00 n1 n00 r m
      e1 e00 er hr hc t
  have hWquery : ∀ (R : structuredRecursiveRandom L1 L00 Rand) (i : Fin q),
      W.query R i =
        Sum.map (parentCoordinateEquiv (L0 ⊔ L1)) (fun z => z)
          (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand (fun t : ℝ => t / κ) inferInstance inferInstance V R i) := by
    intro R i
    rfl
  have hWaccept : ∀ (R : structuredRecursiveRandom L1 L00 Rand)
      (answers : Fin q → F),
      W.accept R answers =
        structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex q Rand
          (fun t : ℝ => t / κ) inferInstance inferInstance V R answers := by
    intro R answers
    rfl
  have hbitQuery : ∀ (t : structuredRecursiveBitTape m) (i : Fin q),
      W.query (decode t) i = parentQuery t i := by
    intro t i
    dsimp [decode, parentQuery]
    rw [hWquery]
    rfl
  have hrowQuery : ∀ (β : L1) (R : Rand) (α : L00) (R' : Rand) (i : Fin q),
      W.query (true, (β, R), (α, R')) i =
        W.query (true, (β, R), (0, r0)) i := by
    intro β R α R' i
    rw [hWquery, hWquery]
    rfl
  have hcolumnQuery : ∀ (β : L1) (R : Rand) (α : L00) (R' : Rand) (i : Fin q),
      W.query (false, (β, R), (α, R')) i =
        W.query (false, (0, r0), (α, R')) i := by
    intro β R α R' i
    rw [hWquery, hWquery]
    rfl
  refine
    { query := parentQuery
      accept := structuredRecursiveAccept_from_bitTape L0 L1 L00 extra
        RowIndex ColumnIndex q n1 n00 r m Rand (fun t : ℝ => t / κ)
        inferInstance inferInstance e1 e00 er hr hc V
      completeness := ?_
      soundness := ?_ }
  · intro x hx
    rcases W.completeness x hx with ⟨π, hπ⟩
    refine ⟨π, ?_⟩
    intro t
    have hπ' := hπ (decode t)
    rw [hWaccept] at hπ'
    have hanswers :
        (fun i => Sum.elim x π (W.query (decode t) i)) =
        (fun i => Sum.elim x π (parentQuery t i)) := by
      funext i
      rw [hbitQuery]
    rw [hanswers] at hπ'
    change structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex q Rand
      (fun t : ℝ => t / κ) inferInstance inferInstance V (decode t)
      (fun i => Sum.elim x π (parentQuery t i))
    exact hπ'
  · intro δ x hδ π
    exact structuredRecursiveBitTape_soundness
      L0 L1 L00 extra RowIndex ColumnIndex q Rand κ n1 n00 r m e1 e00 er hr hc
      V W r0 hWaccept hrowQuery hcolumnQuery parentQuery decode
      (by intro t; rfl) hbitQuery (by rfl) δ x hδ π

end
end
end PCP.BenSassonSudan
