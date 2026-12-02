import PCP.BenSassonSudan.Recursive.OneStepVerifier
import PCP.BenSassonSudan.Recursive.RandomTape

/-!
# Child verifiers and coordinate sets for the recursive RS-PCPP

To apply the one-step recursive Reed–Solomon PCPP verifier of Ben-Sasson and Sudan recursively,
all child verifiers must share one random tape and one query count, and their coordinate sets must
be the coordinate sets of the subgroups the paper recurses on. This file supplies the three
adjustments: lifting a verifier to a longer random bit tape
(`structuredRecursiveBitTapeVerifierLift`), padding a verifier to more queries
(`pcppVerifier_queryPad`), and the read-all base verifier padded to `64` queries
(`rsBaseVerifier64`). It then identifies the row and column coordinate sets of a recursive step
with `parentCoordinates` of the corresponding subgroups.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Lift a PCPP verifier on the bit tape of width `m` to the bit tape of width `M ≥ m`: the lifted
verifier reads only the initial prefix of the longer tape. Completeness and soundness carry over
because the prefix of a uniform tape is uniform (`structuredRecursiveBitTape_prefix_eventProb`). -/
def structuredRecursiveBitTapeVerifierLift
    {Index ProofIndex Alphabet : Type*}
    [Fintype Index] [DecidableEq Index]
    [Fintype ProofIndex] [Fintype Alphabet] [DecidableEq Alphabet]
    {q m M : ℕ} {s : ℝ → ℝ}
    {C : Set (Word Index Alphabet)}
    (h : m ≤ M)
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q (structuredRecursiveBitTape m) C s) :
    PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q (structuredRecursiveBitTape M) C s := by
  classical
  refine
    { query := fun R i => V.query (structuredRecursiveBitTape_prefix h R) i
      accept := fun R answers => V.accept
        (structuredRecursiveBitTape_prefix h R) answers
      completeness := ?_
      soundness := ?_ }
  · intro x hx
    rcases V.completeness x hx with ⟨π, hπ⟩
    refine ⟨π, ?_⟩
    intro R
    exact hπ (structuredRecursiveBitTape_prefix h R)
  · intro δ x hδ π
    let E : structuredRecursiveBitTape m → Prop := fun R =>
      ¬ V.accept R (fun i => Sum.elim x π (V.query R i))
    have hV : s δ ≤ Probability.eventProb E := by
      exact V.soundness δ x hδ π
    have hprob := structuredRecursiveBitTape_prefix_eventProb h E
    change s δ ≤ Probability.eventProb (fun R : structuredRecursiveBitTape M =>
      ¬ V.accept (structuredRecursiveBitTape_prefix h R)
        (fun i => Sum.elim x π
          (V.query (structuredRecursiveBitTape_prefix h R) i)))
    calc
      s δ ≤ Probability.eventProb E := hV
      _ = Probability.eventProb (fun R : structuredRecursiveBitTape M =>
        ¬ V.accept (structuredRecursiveBitTape_prefix h R)
          (fun i => Sum.elim x π
            (V.query (structuredRecursiveBitTape_prefix h R) i))) := by
            exact hprob.symm

/-- The inclusion `Fin q → Fin Q` for `q ≤ Q`. -/
def pcppFinCastLE {q Q : ℕ} (h : q ≤ Q) (i : Fin q) : Fin Q :=
  ⟨i.1, lt_of_lt_of_le i.2 h⟩

/-- Pad a `q`-query PCPP verifier to `Q ≥ q` queries by repeating its first query in the unused
slots. Acceptance reads only the original `q` positions, so completeness and soundness are
unchanged. -/
def pcppVerifier_queryPad
    {Index ProofIndex Alphabet : Type*}
    [Fintype Index] [DecidableEq Index]
    [Fintype ProofIndex] [Fintype Alphabet] [DecidableEq Alphabet]
    {q Q : ℕ} {Rand : Type*} [Fintype Rand]
    {C : Set (Word Index Alphabet)} {s : ℝ → ℝ}
    (hq : 0 < q) (h : q ≤ Q)
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q Rand C s) :
    PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      Q Rand C s := by
  classical
  let default : Fin q := ⟨0, hq⟩
  refine
    { query := fun R i =>
        if hi : i.1 < q then V.query R ⟨i.1, hi⟩ else V.query R default
      accept := fun R answers => V.accept R (fun i => answers (pcppFinCastLE h i))
      completeness := ?_
      soundness := ?_ }
  · intro x hx
    rcases V.completeness x hx with ⟨π, hπ⟩
    refine ⟨π, ?_⟩
    intro R
    change V.accept R (fun i : Fin q => Sum.elim x π
      (if hi : (pcppFinCastLE h i).1 < q then
        V.query R ⟨(pcppFinCastLE h i).1, hi⟩ else V.query R default))
    have hanswers :
        (fun i : Fin q => Sum.elim x π
          (if hi : (pcppFinCastLE h i).1 < q then
            V.query R ⟨(pcppFinCastLE h i).1, hi⟩ else V.query R default)) =
        (fun i : Fin q => Sum.elim x π (V.query R i)) := by
      funext i
      simp [pcppFinCastLE]
    rw [hanswers]
    exact hπ R
  · intro δ x hδ π
    have hV := V.soundness δ x hδ π
    change s δ ≤ Probability.eventProb (fun R =>
      ¬ V.accept R (fun i =>
        Sum.elim x π
          (if hi : i.1 < q then V.query R ⟨i.1, hi⟩ else V.query R default)))
    calc
      s δ ≤ Probability.eventProb (fun R => ¬ V.accept R (fun i =>
        Sum.elim x π (V.query R i))) := hV
      _ = Probability.eventProb (fun R => ¬ V.accept R (fun i =>
        Sum.elim x π
          (if hi : i.1 < q then V.query R ⟨i.1, hi⟩ else V.query R default))) := by
          congr 1
          funext R
          apply congrArg Not
          congr 2
          funext i
          simp

/-- The answer position of `S` read by slot `i` of the padded base verifier: slot `i` itself when
`i < |S|`, and position `0` otherwise. -/
def rsBaseFin64 {F : Type*} [Field F]
    (S : Finset F) (hS : S.Nonempty) (i : Fin 64) : Fin S.card :=
  if hi : i.1 < S.card then ⟨i.1, hi⟩ else ⟨0, Finset.card_pos.mpr hS⟩

/-- The query map of the padded base verifier: slot `i` reads the input at position
`rsBaseFin64 S hS i`, so every point of `S` is read. -/
def rsBaseQuery64 {F : Type*} [Field F]
    (S : Finset F) (hS : S.Nonempty) (_r : structuredRecursiveBitTape 0)
    (i : Fin 64) : S ⊕ PEmpty :=
  Sum.inl ((finsetEquivFin S).symm (rsBaseFin64 S hS i))

/-- The acceptance predicate of the padded base verifier: the first `|S|` answers form a
Reed–Solomon codeword of degree below `d`. -/
def rsBaseAccept64 {F : Type*} [Field F]
    (S : Finset F) (d : ℕ) (hcard : S.card ≤ 64)
    (answers : Fin 64 → F) : Prop :=
  rsBaseAccept S d (fun i : Fin S.card => answers ⟨i.1, by omega⟩)

/-- The read-all base Reed–Solomon verifier of the recursion, padded to `64` queries: for
`|S| ≤ 64` it reads the whole input word on `S`, has no proof, and accepts exactly the
Reed–Solomon codewords of degree below `d`. It rejects every word at positive distance with
probability `1`. -/
def rsBaseVerifier64 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) (d : ℕ) (hS : S.Nonempty) (hcard : S.card ≤ 64) :
    PCPPVerifier (Index := S) (ProofIndex := PEmpty)
      64 (structuredRecursiveBitTape 0) (reedSolomonCode S d)
      (fun δ : ℝ => if 0 < δ then 1 else 0) := by
  classical
  refine
    { query := rsBaseQuery64 S hS
      accept := fun _ answers => rsBaseAccept64 S d hcard answers
      completeness := ?_
      soundness := ?_ }
  · intro x hx
    refine ⟨fun e => PEmpty.elim e, ?_⟩
    intro r
    change rsBaseWord S (fun i : Fin S.card =>
      (fun j : Fin 64 => Sum.elim x (fun e => PEmpty.elim e)
        (rsBaseQuery64 S hS r j)) ⟨i.1, by omega⟩) ∈
      reedSolomonCode S d
    have hword : rsBaseWord S (fun i : Fin S.card =>
        (fun j : Fin 64 => Sum.elim x (fun e => PEmpty.elim e)
          (rsBaseQuery64 S hS r j)) ⟨i.1, by omega⟩) = x := by
      funext a
      simp [rsBaseWord, rsBaseQuery64, rsBaseFin64]
    rw [hword]
    exact hx
  · intro δ x hδ π
    have hcardpos : 0 < S.card := Finset.card_pos.mpr hS
    by_cases hδ : 0 < δ
    · have hreject : ∀ r : structuredRecursiveBitTape 0,
          ¬ rsBaseAccept64 S d hcard
            (fun i : Fin 64 =>
              Sum.elim x π (rsBaseQuery64 S hS r i)) := by
        intro r hacc
        have hword : rsBaseWord S (fun i : Fin S.card =>
            (fun j : Fin 64 => Sum.elim x π (rsBaseQuery64 S hS r j))
              ⟨i.1, by omega⟩) = x := by
          funext a
          simp [rsBaseWord, rsBaseQuery64, rsBaseFin64]
        have hxmem : x ∈ reedSolomonCode S d := by
          rw [← hword]
          simpa [rsBaseAccept64, rsBaseAccept] using hacc
        have hzero : distanceFromCode (reedSolomonCode S d) x ≤ 0 := by
          simpa [relativeDistance_self] using
            (distanceFromCode_le (C := reedSolomonCode S d) (x := x)
              (c := x) hxmem)
        linarith
      have hevent : (fun r : structuredRecursiveBitTape 0 =>
          ¬ rsBaseAccept64 S d hcard
            (fun i : Fin 64 => Sum.elim x π (rsBaseQuery64 S hS r i))) =
          (fun _ => True) := by
        funext r
        apply propext
        constructor
        · intro h
          trivial
        · intro _ hacc
          exact hreject r hacc
      have heventProb : Probability.eventProb (fun r : structuredRecursiveBitTape 0 =>
          ¬ rsBaseAccept64 S d hcard
            (fun i : Fin 64 => Sum.elim x π (rsBaseQuery64 S hS r i))) = 1 := by
        rw [hevent]
        simpa [Probability.propIndicator] using
          (Probability.eventProb_const (Ω := structuredRecursiveBitTape 0) True)
      have hone : (1 : ℝ) ≤ Probability.eventProb (fun r : structuredRecursiveBitTape 0 =>
          ¬ rsBaseAccept64 S d hcard
            (fun i : Fin 64 => Sum.elim x π (rsBaseQuery64 S hS r i))) := by
        rw [heventProb]
      simpa [hδ] using hone
    · simp [hδ]
      exact Probability.eventProb_nonneg _

omit [Fintype F] [CharP F 2] in
theorem parentCoordinates_coe
    (L : AddSubgroup F) [Fintype L] :
    ((parentCoordinates L : Finset F) : Set F) = (L : Set F) := by
  classical
  ext x
  simp [parentCoordinates]

/-- The coordinate set of row `β` of a recursive step is the coordinate set of the row space
`structuredRowSpace L00 extra β`. -/
theorem structuredRowCoordinates_eq_parentCoordinates
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (β : L1) :
    structuredRowCoordinates L0 L1 L00 extra β =
      parentCoordinates (structuredRowSpace L00 extra β) := by
  classical
  apply Finset.ext
  intro x
  change x ∈ (structuredRowCoordinates L0 L1 L00 extra β : Set F) ↔
    x ∈ (parentCoordinates (structuredRowSpace L00 extra β) : Set F)
  rw [structuredRowCoordinates_coe, parentCoordinates_coe]

/-- The column coordinate set of a recursive step is the coordinate set of the image of `L1` under
the additive vanishing polynomial of `L0`. -/
theorem structuredColumnCoordinates_eq_parentCoordinates
    (L0 L1 : AddSubgroup F) [Fintype L0]
    [Fintype (additiveVanishingPolynomialImage L0 L1)] :
    structuredColumnCoordinates L0 L1 =
      parentCoordinates (additiveVanishingPolynomialImage L0 L1) := by
  classical
  apply Finset.ext
  intro x
  change x ∈ (structuredColumnCoordinates L0 L1 : Set F) ↔
    x ∈ (parentCoordinates (additiveVanishingPolynomialImage L0 L1) : Set F)
  rw [structuredColumnCoordinates_coe, parentCoordinates_coe]

end
end
end PCP.BenSassonSudan
