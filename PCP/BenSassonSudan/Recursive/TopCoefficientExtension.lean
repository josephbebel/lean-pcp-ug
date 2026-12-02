import PCP.BenSassonSudan.Parameterized.OneStepVerifier
import Mathlib.Algebra.Polynomial.EraseLead

/-!
# Raising the degree of a Reed--Solomon PCPP by one

`topCoefficientPCPPVerifier` turns a PCPP verifier for the Reed--Solomon code of degree `< d` on
`S` into one for the code of degree `< d + 1`, with the same randomness and soundness function and
one more query.  The proof carries one extra symbol `a`, the claimed coefficient of `X^d`; the new
verifier subtracts `a · z^d` from every input answer it reads and runs the base verifier on the
corrected answers.

Completeness writes a degree-`< d + 1` polynomial as `Q + a·X^d` with `Q` of degree `< d`
(`exists_degreeLessThan_decomposition`).  Soundness uses `distanceFromCode_topCoefficient_le`:
the distance of `x` from the degree-`< d + 1` code is at most the distance of the corrected word
`z ↦ x z - a·z^d` from the degree-`< d` code, for every `a`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
theorem exists_degreeLessThan_decomposition
    (d : ℕ) (P : Polynomial F)
    (hP : DegreeLessThan (d + 1) P) :
    ∃ Q a, DegreeLessThan d Q ∧
      P = Q + Polynomial.C a * Polynomial.X ^ d := by
  have hPnat : P.natDegree ≤ d := by
    have h := degreeLessThan_natDegree_le P (d + 1) hP
    omega
  by_cases htop : P.natDegree = d
  · refine ⟨P.eraseLead, P.leadingCoeff, ?_, ?_⟩
    · rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P with hlt | hzero
      · have hnat : P.eraseLead.natDegree < d := by omega
        by_cases hzero' : P.eraseLead = 0
        · simp [DegreeLessThan, hzero']
        · exact (Polynomial.natDegree_lt_iff_degree_lt hzero').mp hnat
      · simp [DegreeLessThan, hzero]
    · simpa [htop] using (Polynomial.eraseLead_add_C_mul_X_pow P).symm
  · have hlt : P.natDegree < d := by omega
    refine ⟨P, 0, ?_, ?_⟩
    · by_cases hP0 : P = 0
      · simp [DegreeLessThan, hP0]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hP0).mp hlt
    · simp

omit [Fintype F] [CharP F 2] in
theorem relativeDistance_sub_add
    (S : Finset F) (x y z : Word S F) :
    relativeDistance x (fun i => y i + z i) =
      relativeDistance (fun i => x i - z i) y := by
  change
    ((↑((Finset.univ : Finset S).filter (fun i => x i ≠ y i + z i)).card : ℝ) /
        ↑(Fintype.card S)) =
      ((↑((Finset.univ : Finset S).filter (fun i => x i - z i ≠ y i)).card : ℝ) /
        ↑(Fintype.card S))
  have hfilter :
      (Finset.univ : Finset S).filter (fun i => x i ≠ y i + z i) =
        (Finset.univ : Finset S).filter (fun i => x i - z i ≠ y i) := by
    apply Finset.filter_congr
    intro i hi
    simp [sub_eq_iff_eq_add]
  rw [hfilter]

omit [CharP F 2] in
theorem distanceFromCode_topCoefficient_le
    (S : Finset F) (d : ℕ) (a : F) (x : Word S F) :
    distanceFromCode (reedSolomonCode S (d + 1)) x ≤
      distanceFromCode (reedSolomonCode S d)
        (fun z => x z - a * (z : F) ^ d) := by
  let y : Word S F := fun z => x z - a * (z : F) ^ d
  obtain ⟨Q, hQ, hclosest⟩ :=
    exists_closest_reedSolomon_polynomial S d y
  have hCdeg : DegreeLessThan (d + 1)
      (Q + Polynomial.C a * Polynomial.X ^ d) := by
    have hQdeg : Q.degree < (d : WithBot ℕ) := hQ
    have hQdeg' : Q.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
      exact lt_trans hQdeg (by exact_mod_cast Nat.lt_succ_self d)
    have hmondeg : (Polynomial.C a * Polynomial.X ^ d).degree <
        ((d + 1 : ℕ) : WithBot ℕ) := by
      apply (Polynomial.degree_C_mul_X_pow_le d a).trans_lt
      exact_mod_cast Nat.lt_succ_self d
    exact (Polynomial.degree_add_le Q (Polynomial.C a * Polynomial.X ^ d)).trans_lt
      (max_lt hQdeg' hmondeg)
  have hCmem : evaluationTable S (Q + Polynomial.C a * Polynomial.X ^ d) ∈
      reedSolomonCode S (d + 1) := by
    exact ⟨Q + Polynomial.C a * Polynomial.X ^ d, hCdeg, rfl⟩
  have hEval :
      evaluationTable S (Q + Polynomial.C a * Polynomial.X ^ d) =
        (fun z => evaluationTable S Q z + a * (z : F) ^ d) := by
    funext z
    simp [evaluationTable, Polynomial.eval_add, Polynomial.eval_mul]
  calc
    distanceFromCode (reedSolomonCode S (d + 1)) x ≤
        relativeDistance x
          (evaluationTable S (Q + Polynomial.C a * Polynomial.X ^ d)) :=
      distanceFromCode_le hCmem
    _ = relativeDistance x
          (fun z => evaluationTable S Q z + a * (z : F) ^ d) := by rw [hEval]
    _ = relativeDistance y (evaluationTable S Q) := by
      exact relativeDistance_sub_add S x (evaluationTable S Q)
        (fun z => a * (z : F) ^ d)
    _ = distanceFromCode (reedSolomonCode S d) y := hclosest.symm

/-- The queries of `topCoefficientPCPPVerifier`: the `q` queries of `V` (proof queries go to the
old proof part), followed by one query to the extra proof symbol `a`. -/
def topCoefficientQuery
    {S : Finset F} {ProofIndex : Type*} {q d : ℕ} {Rand : Type*}
    [Fintype ProofIndex] [Fintype Rand]
    {s : ℝ → ℝ}
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex) (Alphabet := F)
      q Rand (reedSolomonCode S d) s) :
    Rand → Fin (q + 1) → S ⊕ (ProofIndex ⊕ Unit) := fun R i =>
  Fin.lastCases
    (Sum.inr (Sum.inr ()))
    (fun j => Sum.map (fun z : S => z) (fun p : ProofIndex => Sum.inl p) (V.query R j)) i

/-- The answers passed to `V`: if the `i`-th query of `V` is the input position `z`, its answer `b`
is replaced by `b - a · z^d`, where `a` is the answer to the last query; answers to proof queries
are unchanged. -/
def topCoefficientCorrectedAnswers
    {S : Finset F} {ProofIndex : Type*} {q d : ℕ} {Rand : Type*}
    [Fintype ProofIndex] [Fintype Rand]
    {s : ℝ → ℝ}
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex) (Alphabet := F)
      q Rand (reedSolomonCode S d) s)
    (R : Rand) (answers : Fin (q + 1) → F) (i : Fin q) : F :=
  match V.query R i with
  | Sum.inl z => answers i.castSucc - answers (Fin.last q) * (z : F) ^ d
  | Sum.inr _ => answers i.castSucc

omit [CharP F 2] in
theorem topCoefficientCorrectedAnswers_localView
    {S : Finset F} {ProofIndex : Type*} {q d : ℕ} {Rand : Type*}
    [Fintype ProofIndex] [Fintype Rand]
    {s : ℝ → ℝ}
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex) (Alphabet := F)
      q Rand (reedSolomonCode S d) s)
    (x : Word S F) (π : ProofIndex ⊕ Unit → F) (R : Rand) (i : Fin q) :
    topCoefficientCorrectedAnswers V R
        (fun j => Sum.elim x π (topCoefficientQuery V R j)) i =
      V.localView (fun z => x z - π (Sum.inr ()) * (z : F) ^ d)
        (fun p => π (Sum.inl p)) R i := by
  cases hq : V.query R i with
  | inl z =>
    simp [topCoefficientCorrectedAnswers, topCoefficientQuery,
      PCPPVerifier.localView, hq]
  | inr p =>
    simp [topCoefficientCorrectedAnswers, topCoefficientQuery,
      PCPPVerifier.localView, hq]

/-- The acceptance predicate of `topCoefficientPCPPVerifier`: `V` accepts the corrected answers. -/
def topCoefficientAccept
    {S : Finset F} {ProofIndex : Type*} {q d : ℕ} {Rand : Type*}
    [Fintype ProofIndex] [Fintype Rand]
    {s : ℝ → ℝ}
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex) (Alphabet := F)
      q Rand (reedSolomonCode S d) s) :
    Rand → (Fin (q + 1) → F) → Prop := fun R answers =>
  V.accept R (topCoefficientCorrectedAnswers V R answers)

/-- A PCPP verifier for the Reed–Solomon code of degree `< d + 1` on `S`, built from one for
degree `< d` with one extra proof symbol (the coefficient of `X^d`), one more query, and the same
randomness and soundness curve. -/
def topCoefficientPCPPVerifier
    {S : Finset F} {ProofIndex : Type*} {q d : ℕ} {Rand : Type*}
    [Fintype ProofIndex] [Fintype Rand]
    {s : ℝ → ℝ}
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex) (Alphabet := F)
      q Rand (reedSolomonCode S d) s) :
    PCPPVerifier (Index := S) (ProofIndex := ProofIndex ⊕ Unit) (Alphabet := F)
      (q + 1) Rand (reedSolomonCode S (d + 1)) s :=
  { query := topCoefficientQuery V
    accept := topCoefficientAccept V
    completeness := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := hx
      obtain ⟨Q, a, hQ, hdecomp⟩ := exists_degreeLessThan_decomposition d P hP
      have hQmem : evaluationTable S Q ∈ reedSolomonCode S d :=
        ⟨Q, hQ, rfl⟩
      obtain ⟨π, hπ⟩ := V.completeness _ hQmem
      refine ⟨fun z => Sum.elim π (fun _ => a) z, ?_⟩
      intro R
      have hPQeval :
          (fun z => evaluationTable S P z - a * (z : F) ^ d) =
            evaluationTable S Q := by
        funext z
        rw [hdecomp]
        simp [evaluationTable, Polynomial.eval_add, Polynomial.eval_mul]
      have hview :
          topCoefficientCorrectedAnswers V R
              (fun i =>
                Sum.elim (evaluationTable S P) (fun z => Sum.elim π (fun _ => a) z)
                  (topCoefficientQuery V R i)) =
            V.localView (evaluationTable S Q) π R := by
        funext i
        have htransport :=
          topCoefficientCorrectedAnswers_localView (V := V)
            (x := evaluationTable S P)
            (π := fun z => Sum.elim π (fun _ => a) z) R i
        simp only [Sum.elim_inl, Sum.elim_inr] at htransport
        rw [hPQeval] at htransport
        simpa using htransport
      change V.accept R
        (topCoefficientCorrectedAnswers V R
          (fun i =>
            Sum.elim (evaluationTable S P) (fun z => Sum.elim π (fun _ => a) z)
              (topCoefficientQuery V R i)))
      rw [hview]
      exact hπ R
    soundness := by
      intro δ x hδ π
      let a : F := π (Sum.inr ())
      let y : Word S F := fun z => x z - a * (z : F) ^ d
      have hδlow : δ ≤ distanceFromCode (reedSolomonCode S d) y := by
        exact le_trans hδ (distanceFromCode_topCoefficient_le S d a x)
      have hlow := V.soundness δ y hδlow (fun p => π (Sum.inl p))
      have hevent :
          (fun R =>
              ¬topCoefficientAccept V R
                (fun i => Sum.elim x π (topCoefficientQuery V R i))) =
            (fun R =>
              ¬V.accept R (V.localView y (fun p => π (Sum.inl p)) R)) := by
        funext R
        have hview :
            topCoefficientCorrectedAnswers V R
                (fun i => Sum.elim x π (topCoefficientQuery V R i)) =
              V.localView y (fun p => π (Sum.inl p)) R := by
          funext i
          simpa [y, a] using
            (topCoefficientCorrectedAnswers_localView (V := V) (x := x)
              (π := π) R i)
        simp only [topCoefficientAccept]
        rw [hview]
      rw [hevent]
      exact hlow
  }

end
end
end PCP.BenSassonSudan
