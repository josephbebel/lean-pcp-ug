import PCP.BenSassonSudan.Composition
import PCP.BenSassonSudan.Recursive.ChildCarriers

/-!
# Constant-code child verifier

This file defines a two-query PCPP verifier for the Reed–Solomon code of degree below `1` (the
constant words), for use as a child verifier of the one-step recursive verifier with explicit
column degree. The verifier compares one fixed coordinate with a uniformly sampled coordinate, so
its rejection probability is the distance to the constant word selected by the fixed coordinate.
It also shows that a verifier can be run on a product random tape, ignoring one factor
(`randomProductPCPPVerifier`, `randomProductPCPPVerifierRight`).
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
theorem polynomial_eval_eq_of_degreeLessThan_one
    (P : Polynomial F) (hP : DegreeLessThan 1 P) :
    ∀ x y : F, P.eval x = P.eval y := by
  have hP' : P.degree < (1 : ℕ) := hP
  have hcoeff : ∀ n, P.coeff n = (Polynomial.C (P.coeff 0)).coeff n := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hz := (Polynomial.degree_lt_iff_coeff_zero P 1).mp hP' n hnpos
      rw [Polynomial.coeff_C]
      simp [hn, hz]
  have hpoly : P = Polynomial.C (P.coeff 0) := Polynomial.ext hcoeff
  intro x y
  rw [hpoly]
  simp

/-- The constant word on `S` with value `c`. -/
def constantWord (S : Finset F) (c : F) : Word (↥S) F := fun _ => c

/-- A two-query PCPP verifier with no proof for the constant words on `S`: on the random point `R`
it accepts when `x s₀ = x R`. Its soundness function is the identity: a word at distance `δ` from
the constants is rejected with probability at least `δ`. -/
noncomputable def constantReedSolomonVerifier
    (S : Finset F) (s₀ : ↥S) :
    PCPPVerifier (Index := ↥S) (ProofIndex := Empty) (Alphabet := F)
      2 (↥S) (reedSolomonCode S 1) (fun δ => δ) := by
  exact
  { query := fun R i => if i = 0 then Sum.inl s₀ else Sum.inl R
    accept := fun _ answers => answers 0 = answers 1
    completeness := by
      intro x hx
      rw [mem_reedSolomonCode_iff] at hx
      obtain ⟨P, hP, rfl⟩ := hx
      refine ⟨fun e => e.elim, ?_⟩
      intro R
      have hxy := polynomial_eval_eq_of_degreeLessThan_one P hP
        (s₀ : F) (R : F)
      simpa [PCPPVerifier.localView, evaluationTable_apply] using hxy
    soundness := by
      intro δ x hx π
      have hcode : constantWord S (x s₀) ∈ reedSolomonCode S 1 := by
        rw [mem_reedSolomonCode_iff]
        refine ⟨Polynomial.C (x s₀), Polynomial.degree_C_lt, ?_⟩
        funext z
        simp [constantWord, evaluationTable_apply]
      have hδ : δ ≤ Probability.eventProb (fun R : ↥S => x R ≠ x s₀) := by
        calc
          δ ≤ distanceFromCode (reedSolomonCode S 1) x := hx
          _ ≤ relativeDistance x (constantWord S (x s₀)) :=
            distanceFromCode_le hcode
          _ = Probability.eventProb (fun R : ↥S => x R ≠ x s₀) := by
            symm
            exact eventProb_mismatch_eq_relativeDistance _ _
      simpa [PCPPVerifier.localView, constantWord, eq_comm] using hδ }

/-- The verifier `V` run on the first factor of the random tape `Rand × D`; the second factor is
ignored. Completeness and soundness are unchanged. -/
def randomProductPCPPVerifier
    {Index ProofIndex Alphabet Rand D : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype Alphabet] [DecidableEq Alphabet] [Fintype Rand]
    {q : ℕ} {C : Set (Word Index Alphabet)} {s : ℝ → ℝ}
    (V : PCPPVerifier (ProofIndex := ProofIndex) q Rand C s)
    [Fintype D] [Nonempty D] :
    PCPPVerifier (ProofIndex := ProofIndex) q (Rand × D) C s :=
  { query := fun R i => V.query R.1 i
    accept := fun R answers => V.accept R.1 answers
    completeness := by
      intro x hx
      obtain ⟨π, hπ⟩ := V.completeness x hx
      refine ⟨π, ?_⟩
      intro R
      exact hπ R.1
    soundness := by
      intro δ x hx π
      have hV := V.soundness δ x hx π
      calc
        s δ ≤ Probability.eventProb (fun R : Rand =>
          ¬V.accept R (fun i => Sum.elim x π (V.query R i))) := hV
        _ = Probability.eventProb (fun R : Rand × D =>
          ¬V.accept R.1 (fun i => Sum.elim x π (V.query R.1 i))) := by
          symm
          exact eventProb_prod_fst
            (fun R : Rand =>
              ¬V.accept R (fun i => Sum.elim x π (V.query R i))) }

/-- The verifier `V` run on the second factor of the random tape `Rand × D`; the first factor is
ignored. Completeness and soundness are unchanged. -/
def randomProductPCPPVerifierRight
    {Index ProofIndex Alphabet Rand D : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype Alphabet] [DecidableEq Alphabet] [Fintype D]
    [Fintype Rand] [Nonempty Rand]
    {q : ℕ} {C : Set (Word Index Alphabet)} {s : ℝ → ℝ}
    (V : PCPPVerifier (ProofIndex := ProofIndex) q D C s) :
    PCPPVerifier (ProofIndex := ProofIndex) q (Rand × D) C s :=
  { query := fun R i => V.query R.2 i
    accept := fun R answers => V.accept R.2 answers
    completeness := by
      intro x hx
      obtain ⟨π, hπ⟩ := V.completeness x hx
      refine ⟨π, ?_⟩
      intro R
      exact hπ R.2
    soundness := by
      intro δ x hx π
      have hV := V.soundness δ x hx π
      calc
        s δ ≤ Probability.eventProb (fun D : D =>
          ¬V.accept D (fun i => Sum.elim x π (V.query D i))) := hV
        _ = Probability.eventProb (fun R : Rand × D =>
          ¬V.accept R.2 (fun i => Sum.elim x π (V.query R.2 i))) := by
          symm
          exact eventProb_prod_snd
            (fun D : D =>
              ¬V.accept D (fun i => Sum.elim x π (V.query D i))) }

end
end
end PCP.BenSassonSudan
