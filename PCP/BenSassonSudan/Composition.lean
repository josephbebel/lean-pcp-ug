import PCP.BenSassonSudan.Basic
import PCP.Composition.Soundness
import Probability.Events.ProductConditioning

/-!
# PCPP composition for vanishing Reed--Solomon codes

This file follows the construction in the proof of Lemma 7 of Ben-Sasson--Sudan: a PCPP
verifier for the Reed--Solomon code of degree `< d - |H|` yields one for the vanishing
Reed--Solomon code of degree `< d` vanishing on `H` (`vanishingPCPPVerifier`), with two extra
queries.  The auxiliary Reed--Solomon table (the quotient by the vanishing polynomial of `H`) is
part of the proof oracle, so the proof-index type is the sum of the coordinate type and the
base verifier's proof-index type.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ProofIndex Rand : Type*} [Fintype ProofIndex] [Fintype Rand]
variable {q d' : ℕ}
variable {s : ℝ → ℝ}

theorem hammingDistance_triangle {Index Alphabet : Type*}
    [Fintype Index] [Fintype Alphabet] [DecidableEq Index] [DecidableEq Alphabet]
    (x y z : Word Index Alphabet) :
    PCP.RobustLTC.hammingDistance x z ≤
      PCP.RobustLTC.hammingDistance x y + PCP.RobustLTC.hammingDistance y z := by
  let A : Finset Index :=
    (Finset.univ : Finset Index).filter (fun i => x i ≠ z i)
  let B : Finset Index :=
    (Finset.univ : Finset Index).filter (fun i => x i ≠ y i)
  let C : Finset Index :=
    (Finset.univ : Finset Index).filter (fun i => y i ≠ z i)
  have hsub : A ⊆ B ∪ C := by
    intro i hi
    have hiz : x i ≠ z i := (Finset.mem_filter.mp hi).2
    by_cases hxy : x i ≠ y i
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
    · have hyz : y i ≠ z i := by
        intro hyz
        apply hiz
        have hxy_eq : x i = y i := not_ne_iff.mp hxy
        rw [hxy_eq, hyz]
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩)
  change A.card ≤ B.card + C.card
  calc
    A.card ≤ (B ∪ C).card := Finset.card_le_card hsub
    _ ≤ B.card + C.card := Finset.card_union_le _ _

theorem relativeDistance_triangle {Index Alphabet : Type*}
    [Fintype Index] [Fintype Alphabet] [DecidableEq Index] [DecidableEq Alphabet]
    (x y z : Word Index Alphabet) :
    relativeDistance x z ≤ relativeDistance x y + relativeDistance y z := by
  unfold relativeDistance PCP.RobustLTC.relativeDistance
  have h := hammingDistance_triangle x y z
  have hreal :
      (PCP.RobustLTC.hammingDistance x z : ℝ) ≤
        (PCP.RobustLTC.hammingDistance x y : ℝ) +
          (PCP.RobustLTC.hammingDistance y z : ℝ) := by
    exact_mod_cast h
  rw [← add_div]
  exact div_le_div_of_nonneg_right hreal (Nat.cast_nonneg _)

omit [Fintype F] in
theorem hammingDistance_mul_left_le {Index : Type*}
    [Fintype Index] [DecidableEq Index] (g x y : Word Index F) :
    PCP.RobustLTC.hammingDistance (fun i => g i * x i)
        (fun i => g i * y i) ≤ PCP.RobustLTC.hammingDistance x y := by
  let A : Finset Index :=
    (Finset.univ : Finset Index).filter
      (fun i => g i * x i ≠ g i * y i)
  let B : Finset Index :=
    (Finset.univ : Finset Index).filter (fun i => x i ≠ y i)
  have hsub : A ⊆ B := by
    intro i hi
    have hmul : g i * x i ≠ g i * y i := (Finset.mem_filter.mp hi).2
    have hxy : x i ≠ y i := by
      intro hxy
      apply hmul
      rw [hxy]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  exact Finset.card_le_card hsub

omit [Fintype F] in
theorem relativeDistance_mul_left_le {Index : Type*}
    [Fintype Index] [DecidableEq Index] (g x y : Word Index F) :
    relativeDistance (fun i => g i * x i) (fun i => g i * y i) ≤
      relativeDistance x y := by
  unfold relativeDistance PCP.RobustLTC.relativeDistance
  have h := hammingDistance_mul_left_le g x y
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem exists_codeword_lt_of_distanceFromCode_lt
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    {C : Set (Word Index Alphabet)} {x : Word Index Alphabet} {ε : ℝ}
    (hC : C.Nonempty) (hx : distanceFromCode C x < ε) :
    ∃ c : Word Index Alphabet, c ∈ C ∧ relativeDistance x c < ε := by
  classical
  let candidates :=
    (Finset.univ : Finset (Word Index Alphabet)).filter (fun c => c ∈ C)
  have hcandidates : candidates.Nonempty := by
    rcases hC with ⟨c, hc⟩
    exact ⟨c, by simp [candidates, hc]⟩
  unfold distanceFromCode at hx
  dsimp at hx
  rw [dite_eq_left hcandidates] at hx
  obtain ⟨c, hc, hcx⟩ := (Finset.inf'_lt_iff hcandidates).mp hx
  exact ⟨c, (Finset.mem_filter.mp hc).2, hcx⟩

theorem eventProb_mismatch_eq_relativeDistance {Index Alphabet : Type*}
    [Fintype Index] [Fintype Alphabet] [DecidableEq Index] [DecidableEq Alphabet]
    (x y : Word Index Alphabet) :
    Probability.eventProb (fun i : Index => x i ≠ y i) = relativeDistance x y := by
  classical
  rw [Probability.eventProb_eq_filter_card_div]
  simp [relativeDistance, PCP.RobustLTC.relativeDistance,
    PCP.RobustLTC.hammingDistance]

theorem eventProb_prod_snd {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] (E : B → Prop) :
    Probability.eventProb (fun p : A × B => E p.2) = Probability.eventProb E := by
  rw [Probability.eventProb_prod_eq_avg_right]
  change Probability.avg (fun _a : A => Probability.eventProb E) = Probability.eventProb E
  rw [Probability.avg_const]

theorem eventProb_prod_fst {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty B] (E : A → Prop) :
    Probability.eventProb (fun p : A × B => E p.1) = Probability.eventProb E := by
  classical
  calc
    Probability.eventProb (fun p : A × B => E p.1) =
        Probability.avg (fun a : A => Probability.eventProb (fun b : B => E (a, b).1)) :=
      Probability.eventProb_prod_eq_avg_right _
    _ = Probability.avg (fun a : A => Probability.propIndicator (E a)) := by
      apply Probability.avg_eq_of_const
      intro a
      simpa using (Probability.eventProb_const (Ω := B) (E a))
    _ = Probability.eventProb E := by
      simp [Probability.eventProb, Probability.propIndicator]

/-- Embed a query of the base verifier into the proof side of the composed
oracle: base input coordinates become auxiliary-table coordinates, and base
proof coordinates remain base proof coordinates. -/
def liftBaseQuery (S : Finset F) (i : S ⊕ ProofIndex) :
    S ⊕ (S ⊕ ProofIndex) :=
  Sum.elim (fun a => Sum.inr (Sum.inl a)) (fun b => Sum.inr (Sum.inr b)) i

/-- The first extra query slot of the composed verifier: the input word at the sampled
coordinate. -/
def inputCheckSlot (q : ℕ) : Fin (q + 2) :=
  Fin.natAdd q (0 : Fin 2)

/-- The second extra query slot of the composed verifier: the auxiliary table at the sampled
coordinate. -/
def quotientCheckSlot (q : ℕ) : Fin (q + 2) :=
  Fin.natAdd q (Fin.succ (0 : Fin 1))

/-- The query schedule in Lemma 7: the first `q` queries are the base verifier's
queries (redirected to the auxiliary table), followed by the input and auxiliary-table values at
the sampled coordinate. -/
def vanishingQuery (S : Finset F)
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S d') s) :
    (Rand × S) → Fin (q + 2) → S ⊕ (S ⊕ ProofIndex) :=
  fun r =>
    Fin.addCases
      (fun i => liftBaseQuery S (V.query r.1 i))
      (fun j => Fin.cases (Sum.inl r.2) (fun _ => Sum.inr (Sum.inl r.2)) j)

@[simp]
theorem vanishingQuery_base (S : Finset F)
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S d') s)
    (r : Rand × S) (i : Fin q) :
    vanishingQuery S V r (Fin.castAdd 2 i) =
      liftBaseQuery S (V.query r.1 i) := by
  simp [vanishingQuery, liftBaseQuery, Fin.addCases_left]

@[simp]
theorem vanishingQuery_input (S : Finset F)
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S d') s)
    (r : Rand × S) :
  vanishingQuery S V r (inputCheckSlot q) = Sum.inl r.2 := by
  simp [vanishingQuery, inputCheckSlot]

@[simp]
theorem vanishingQuery_quotient (S : Finset F)
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S d') s)
    (r : Rand × S) :
    vanishingQuery S V r (quotientCheckSlot q) =
      Sum.inr (Sum.inl r.2) := by
  simp only [vanishingQuery, quotientCheckSlot, Fin.addCases_right]
  change Fin.cases (Sum.inl r.2) (fun _ => Sum.inr (Sum.inl r.2))
      (Fin.succ (0 : Fin 1)) = Sum.inr (Sum.inl r.2)
  rfl

/-- The local predicate of the composed verifier: the base verifier accepts its view, and at the
sampled coordinate `x` the input value equals `g_H(x)` times the auxiliary-table value. -/
def vanishingAccept (S H : Finset F)
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S d') s)
    (r : Rand × S) (a : Fin (q + 2) → F) : Prop :=
    V.accept r.1 (fun i => a (Fin.castAdd 2 i)) ∧
    a (inputCheckSlot q) =
      (vanishingPolynomial H).eval (r.2 : F) * a (quotientCheckSlot q)

/-- Completeness of the composed verifier: a word of the vanishing Reed--Solomon code has a proof
(the quotient table and its base proof) accepted on every random string. -/
theorem vanishingCompleteness (S H : Finset F) (d : ℕ) (hHd : H.card < d)
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S (d - H.card)) s) :
    ∀ p : Word S F, p ∈ vanishingReedSolomonCode S H d →
      ∃ π : S ⊕ ProofIndex → F, ∀ r : Rand × S,
        vanishingAccept S H V r
          (fun i => Sum.elim p π (vanishingQuery S V r i)) := by
  intro p hp
  rcases (mem_vanishingReedSolomonCode_iff_factorized S H d hHd p).mp hp with
    ⟨Q, hQdeg, hpQ⟩
  have hQmem : evaluationTable S Q ∈ reedSolomonCode S (d - H.card) :=
    evaluationTable_mem_reedSolomonCode S (d - H.card) Q hQdeg
  rcases V.completeness (evaluationTable S Q) hQmem with ⟨π, hπ⟩
  refine ⟨Sum.elim (evaluationTable S Q) π, ?_⟩
  intro r
  constructor
  · change V.accept r.1 (fun i =>
      Sum.elim p (Sum.elim (evaluationTable S Q) π)
        (vanishingQuery S V r (Fin.castAdd 2 i)))
    have hviews :
        (fun i : Fin q =>
          Sum.elim p (Sum.elim (evaluationTable S Q) π)
            (vanishingQuery S V r (Fin.castAdd 2 i))) =
        (fun i : Fin q =>
          Sum.elim (evaluationTable S Q) π (V.query r.1 i)) := by
      funext i
      rw [vanishingQuery_base]
      cases hqi : V.query r.1 i <;> rfl
    rw [hviews]
    exact hπ r.1
  · change
      Sum.elim p (Sum.elim (evaluationTable S Q) π)
          (vanishingQuery S V r (inputCheckSlot q)) =
        (vanishingPolynomial H).eval (r.2 : F) *
          Sum.elim p (Sum.elim (evaluationTable S Q) π)
            (vanishingQuery S V r (quotientCheckSlot q))
    rw [vanishingQuery_input, vanishingQuery_quotient]
    have hpQ_at := congrFun hpQ r.2
    simpa [evaluationTable, Polynomial.eval_mul] using hpQ_at

/-- Soundness of the composed verifier: a word at distance at least `δ` from the vanishing
Reed--Solomon code is rejected with probability at least `min (s (δ / 2)) (δ / 2)`. -/
theorem vanishingSoundness (S H : Finset F) (d : ℕ) (hHd : H.card < d)
    (hS : S.Nonempty) [Nonempty Rand]
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S (d - H.card)) s)
    {δ : ℝ} (p : Word S F) (hfar :
      δ ≤ distanceFromCode (vanishingReedSolomonCode S H d) p)
    (π : S ⊕ ProofIndex → F) :
    min (s (δ / 2)) (δ / 2) ≤
      Probability.eventProb (fun r : Rand × S =>
        ¬ vanishingAccept S H V r
          (fun i => Sum.elim p π (vanishingQuery S V r i))) := by
  let : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  let t : Word S F := fun a => π (Sum.inl a)
  let ρ : ProofIndex → F := fun b => π (Sum.inr b)
  have hbaseView (r : Rand × S) :
      (fun i : Fin q =>
        Sum.elim p π (vanishingQuery S V r (Fin.castAdd 2 i))) =
      (fun i : Fin q => Sum.elim t ρ (V.query r.1 i)) := by
    funext i
    rw [vanishingQuery_base]
    cases hqi : V.query r.1 i <;> simp [liftBaseQuery, t, ρ]
  by_cases hfarQ : δ / 2 ≤ distanceFromCode
      (reedSolomonCode S (d - H.card)) t
  · have hbase := V.soundness (δ / 2) t hfarQ ρ
    have hmono :
        Probability.eventProb (fun r : Rand × S =>
          ¬ V.accept r.1 (fun i => Sum.elim t ρ (V.query r.1 i))) ≤
          Probability.eventProb (fun r : Rand × S =>
            ¬ vanishingAccept S H V r
              (fun i => Sum.elim p π (vanishingQuery S V r i))) := by
      apply Probability.eventProb_mono
      intro r hr hcomp
      apply hr
      have hV := hcomp.1
      rw [hbaseView r] at hV
      exact hV
    calc
      min (s (δ / 2)) (δ / 2) ≤ s (δ / 2) := min_le_left _ _
      _ ≤ Probability.eventProb (fun R : Rand =>
          ¬ V.accept R (fun i => Sum.elim t ρ (V.query R i))) := hbase
      _ = Probability.eventProb (fun r : Rand × S =>
          ¬ V.accept r.1 (fun i => Sum.elim t ρ (V.query r.1 i))) := by
        symm
        exact eventProb_prod_fst
          (A := Rand) (B := S)
          (fun R : Rand => ¬ V.accept R (fun i => Sum.elim t ρ (V.query R i)))
      _ ≤ Probability.eventProb (fun r : Rand × S =>
          ¬ vanishingAccept S H V r
            (fun i => Sum.elim p π (vanishingQuery S V r i))) := hmono
  · have hclose : distanceFromCode
        (reedSolomonCode S (d - H.card)) t < δ / 2 := lt_of_not_ge hfarQ
    have hRSnonempty : (reedSolomonCode S (d - H.card)).Nonempty := by
      exact ⟨fun _ => 0,
        zero_mem_reedSolomonCode S (d - H.card)⟩
    rcases exists_codeword_lt_of_distanceFromCode_lt hRSnonempty hclose with
      ⟨c, hc, htc⟩
    rcases (mem_reedSolomonCode_iff S (d - H.card) c).mp hc with
      ⟨Q, hQdeg, hcQ⟩
    let g : Word S F := fun a =>
      (vanishingPolynomial H).eval (a : F)
    let gt : Word S F := fun a => g a * t a
    let gQ : Word S F := fun a => g a * evaluationTable S Q a
    have htcQ : relativeDistance t (evaluationTable S Q) < δ / 2 := by
      simpa [hcQ] using htc
    have hgQmem : gQ ∈ vanishingReedSolomonCode S H d := by
      apply (mem_vanishingReedSolomonCode_iff_factorized S H d hHd gQ).mpr
      refine ⟨Q, hQdeg, ?_⟩
      funext a
      simp [gQ, g, evaluationTable, Polynomial.eval_mul]
    have hglobal : δ ≤ relativeDistance p gQ :=
      hfar.trans (distanceFromCode_le hgQmem)
    have htriangle : relativeDistance p gQ ≤
        relativeDistance p gt + relativeDistance gt gQ := by
      exact relativeDistance_triangle p gt gQ
    have hcontract : relativeDistance gt gQ ≤
        relativeDistance t (evaluationTable S Q) := by
      simpa [gt, gQ] using
        (relativeDistance_mul_left_le g t (evaluationTable S Q))
    have hhalf : δ / 2 ≤ relativeDistance p gt := by
      linarith
    have hprob :
        Probability.eventProb (fun r : Rand × S => p r.2 ≠ g r.2 * t r.2) =
          relativeDistance p gt := by
      calc
        Probability.eventProb (fun r : Rand × S => p r.2 ≠ g r.2 * t r.2) =
            Probability.eventProb (fun a : S => p a ≠ gt a) := by
              simpa [gt] using
                (eventProb_prod_snd (A := Rand) (B := S)
                  (fun a : S => p a ≠ gt a))
        _ = relativeDistance p gt := eventProb_mismatch_eq_relativeDistance p gt
    have hmono :
        Probability.eventProb (fun r : Rand × S => p r.2 ≠ g r.2 * t r.2) ≤
          Probability.eventProb (fun r : Rand × S =>
            ¬ vanishingAccept S H V r
              (fun i => Sum.elim p π (vanishingQuery S V r i))) := by
      apply Probability.eventProb_mono
      intro r hr hcomp
      apply hr
      have heq := hcomp.2
      change
        Sum.elim p π (vanishingQuery S V r (inputCheckSlot q)) =
          (vanishingPolynomial H).eval (r.2 : F) *
            Sum.elim p π (vanishingQuery S V r (quotientCheckSlot q)) at heq
      rw [vanishingQuery_input, vanishingQuery_quotient] at heq
      simpa [g, gt, t] using heq
    calc
      min (s (δ / 2)) (δ / 2) ≤ δ / 2 := min_le_right _ _
      _ ≤ Probability.eventProb (fun r : Rand × S => p r.2 ≠ g r.2 * t r.2) :=
        hhalf.trans_eq hprob.symm
      _ ≤ Probability.eventProb (fun r : Rand × S =>
          ¬ vanishingAccept S H V r
            (fun i => Sum.elim p π (vanishingQuery S V r i))) := hmono

/-- Lemma 7 of Ben-Sasson--Sudan: from a PCPP verifier for `RS(S, d - |H|)` with soundness `s`,
a `(q + 2)`-query PCPP verifier for the vanishing code with soundness
`δ ↦ min (s (δ / 2)) (δ / 2)`, using one extra random coordinate of `S`. -/
def vanishingPCPPVerifier (S H : Finset F) (d : ℕ) (hHd : H.card < d)
    (hS : S.Nonempty) [Nonempty Rand]
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S (d - H.card)) s) :
    PCPPVerifier (Index := S) (ProofIndex := S ⊕ ProofIndex)
      (q + 2) (Rand × S) (vanishingReedSolomonCode S H d)
      (fun δ => min (s (δ / 2)) (δ / 2)) := by
  letI : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  refine
    { query := vanishingQuery S V
      accept := vanishingAccept S H V
      completeness := ?_
      soundness := ?_ }
  · intro p hp
    exact vanishingCompleteness S H d hHd V p hp
  · intro δ p hp π
    exact vanishingSoundness S H d hHd hS V p hp π

omit [Field F] [Fintype F] [DecidableEq F] in
theorem vanishingProofIndex_card (S : Finset F) :
    Fintype.card (S ⊕ ProofIndex) = S.card + Fintype.card ProofIndex := by
  simp

end

end
end PCP.BenSassonSudan
