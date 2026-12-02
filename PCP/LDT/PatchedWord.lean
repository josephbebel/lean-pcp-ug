import Codes.ReedMuller.LowDegreeAgreement
import Codes.ListDecoding.Soundness
import Codes.ReedMuller.Distance

/-!
# Patched received words for low-degree list decoding

Several low-degree list-decoding arguments patch a received point word `B` on the set of points
already explained by a finite list of candidate polynomials: on that set the patched word
(`ppcptoPatchedWord`) returns the value of a fixed polynomial `Q₀`, and elsewhere it equals `B`.

If the list is the complete list of degree-`≤ d` polynomials agreeing with `B` on at least a `τ`
fraction of points, then a degree-`≤ d` polynomial `P` can agree with the patched word only where
it agrees with `B` while omitted from the list, or where it collides with `Q₀`. Hence its agreement
with the patched word is at most `τ` plus the collision probability, which is at most `D / |K|` by
Schwartz–Zippel when `P ≠ Q₀` both have degree at most `D`. The file also bounds the probability
that two distinct listed candidates match `B` at the same random point.
-/

namespace PCP
section
open Codes.ReedMuller Probability Codes Codes.ReedMuller Probability Codes

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {n d : ℕ}

/-- The point `x` is explained by the candidate list: `B x` equals the value at `x` of some
candidate polynomial. -/
def ppcptoExplainedBy
    (B : (Fin n → K) → K)
    (candidates : Finset (MvPolynomial (Fin n) K))
    (x : Fin n → K) : Prop :=
  ∃ P : MvPolynomial (Fin n) K, P ∈ candidates ∧ B x = MvPolynomial.eval x P

/--
Patch a received word to `Q₀` on the points already explained by the current
candidate list, and leave it unchanged elsewhere.
-/
def ppcptoPatchedWord
    (B : (Fin n → K) → K)
    (candidates : Finset (MvPolynomial (Fin n) K))
    (Q₀ : MvPolynomial (Fin n) K) :
    (Fin n → K) → K := by
  classical
  exact fun x =>
    if ppcptoExplainedBy (K := K) B candidates x then
      MvPolynomial.eval x Q₀
    else
      B x

omit [DecidableEq K] in
/--
Pointwise dichotomy for patched-word agreement: if a polynomial `P` agrees with the patched word
at `x`, then either `P` agrees with `B` at `x` and is not in the heavy list, or `P` and `Q₀` agree
at `x`.
-/
theorem ppcptoPatchedWord_agreement_imp_omitted_or_collision
    (B : (Fin n → K) → K) {τ : ℝ}
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (P Q₀ : MvPolynomial (Fin n) K)
    (x : Fin n → K)
    (hagree :
      ppcptoPatchedWord (K := K) B H.candidates Q₀ x =
        MvPolynomial.eval x P) :
    (B x = MvPolynomial.eval x P ∧ P ∉ H.candidates) ∨
      MvPolynomial.eval x Q₀ = MvPolynomial.eval x P := by
  classical
  unfold ppcptoPatchedWord at hagree
  by_cases hexplained : ppcptoExplainedBy (K := K) B H.candidates x
  · right
    simpa [hexplained] using hagree
  · left
    refine ⟨?_, ?_⟩
    · simpa [hexplained] using hagree
    · intro hP
      exact hexplained ⟨P, hP, by simpa [hexplained] using hagree⟩

/--
For a complete heavy list at threshold `τ ≥ 0`, a polynomial `P` of total degree at most `d`, and
`P[Q₀(x) = P(x)] ≤ ρ`, the agreement of `P` with the patched word is at most `τ + ρ`.

This is the list-counting term in the proof of Lemma 3.5 of Moshkovitz–Raz,
*Sub-Constant Error Probabilistically Checkable Proof of Almost-Linear Size*.
-/
theorem ppcptoPatchedWord_lowDegreeAgreementProb_le_threshold_add_collision
    (B : (Fin n → K) → K) {τ ρ : ℝ}
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hτ_nonneg : 0 ≤ τ)
    (P Q₀ : MvPolynomial (Fin n) K)
    (hPdeg : P.totalDegree ≤ d)
    (hcollision :
      eventProb (fun x : Fin n → K =>
        MvPolynomial.eval x Q₀ = MvPolynomial.eval x P) ≤ ρ) :
    lowDegreeAgreementProb
        (ppcptoPatchedWord (K := K) B H.candidates Q₀) P ≤
      τ + ρ := by
  classical
  let omittedAgree : (Fin n → K) → Prop :=
    fun x => B x = MvPolynomial.eval x P ∧ P ∉ H.candidates
  let collision : (Fin n → K) → Prop :=
    fun x => MvPolynomial.eval x Q₀ = MvPolynomial.eval x P
  have hsplit :
      ∀ x : Fin n → K,
        ppcptoPatchedWord (K := K) B H.candidates Q₀ x =
            MvPolynomial.eval x P →
          omittedAgree x ∨ collision x ∨ False := by
    intro x hx
    rcases ppcptoPatchedWord_agreement_imp_omitted_or_collision
        (K := K) (n := n) (d := d) B H P Q₀ x hx with homit | hcoll
    · exact Or.inl homit
    · exact Or.inr (Or.inl hcoll)
  have hbad :
      lowDegreeAgreementProb
          (ppcptoPatchedWord (K := K) B H.candidates Q₀) P ≤
        eventProb omittedAgree + eventProb collision + eventProb (fun _ : Fin n → K => False) := by
    simpa [lowDegreeAgreementProb, omittedAgree, collision] using
      eventProb_union3_le
        (Ω := Fin n → K)
        (Bad := fun x : Fin n → K =>
          ppcptoPatchedWord (K := K) B H.candidates Q₀ x =
            MvPolynomial.eval x P)
        (A := omittedAgree) (B := collision) (C := fun _ : Fin n → K => False)
        hsplit
  have homit_le : eventProb omittedAgree ≤ τ := by
    by_cases hmem : P ∈ H.candidates
    · have hnone : omittedAgree = fun _ : Fin n → K => False := by
        funext x
        apply propext
        constructor
        · intro hx
          exact hx.2 hmem
        · intro hfalse
          exact False.elim hfalse
      rw [hnone, eventProb_false]
      exact hτ_nonneg
    · have hnotheavy : ¬ τ ≤ lowDegreeAgreementProb B P := by
        intro hheavy
        exact hmem (H.complete P hPdeg hheavy)
      have hagree_le : lowDegreeAgreementProb B P ≤ τ :=
        le_of_lt (not_le.mp hnotheavy)
      have hsubset :
          ∀ x : Fin n → K, omittedAgree x →
            B x = MvPolynomial.eval x P := by
        intro x hx
        exact hx.1
      exact (eventProb_mono hsubset).trans hagree_le
  have hcoll_le : eventProb collision ≤ ρ := by
    simpa [collision] using hcollision
  rw [eventProb_false] at hbad
  linarith

/--
Schwartz–Zippel version of
`ppcptoPatchedWord_lowDegreeAgreementProb_le_threshold_add_collision`: if `Q₀ ≠ P` and both have
total degree at most `D`, the agreement of `P` with the patched word is at most `τ + D / |K|`.
-/
theorem ppcptoPatchedWord_lowDegreeAgreementProb_le_threshold_add_degree_div_card
    (B : (Fin n → K) → K) {τ : ℝ}
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hτ_nonneg : 0 ≤ τ)
    (P Q₀ : MvPolynomial (Fin n) K)
    {D : ℕ}
    (hne : Q₀ ≠ P)
    (hPdeg : P.totalDegree ≤ d)
    (hPdegD : P.totalDegree ≤ D)
    (hQ₀degD : Q₀.totalDegree ≤ D) :
    lowDegreeAgreementProb
        (ppcptoPatchedWord (K := K) B H.candidates Q₀) P ≤
      τ + (D : ℝ) / (Fintype.card K : ℝ) := by
  exact ppcptoPatchedWord_lowDegreeAgreementProb_le_threshold_add_collision
    (K := K) (n := n) (d := d) B H hτ_nonneg P Q₀ hPdeg
    (distance_eventProb_le
      (K := K) (n := n) (d := D) (P := Q₀) (Q := P)
      hne hQ₀degD hPdegD)

/--
If every candidate in `Good` has total degree at most `D`, the probability that two distinct
candidates in `Good` both match `B` at the same uniformly random point is at most
`#(ordered pairs of distinct candidates) · D / |K|`.
-/
theorem ppcpto_multipleGoodMatch_prob_le_orderedPair_mul_degree_div_card
    (Good : Finset (MvPolynomial (Fin n) K))
    (B : (Fin n → K) → K)
    {D : ℕ}
    (hdeg : ∀ P : MvPolynomial (Fin n) K, P ∈ Good → P.totalDegree ≤ D) :
    eventProb (fun x : Fin n → K =>
      ListSoundness.multipleGoodMatch Good B
        (fun P x => MvPolynomial.eval x P) x) ≤
      (Good.offDiag.card : ℝ) * ((D : ℝ) / (Fintype.card K : ℝ)) := by
  apply ListSoundness.multipleGoodMatch_prob_le_orderedPair_mul_of_candidateAgreement
  intro P Q hP hQ hne
  exact distance_eventProb_le
    (K := K) (n := n) (d := D) (P := P) (Q := Q)
    hne (hdeg P hP) (hdeg Q hQ)

end

end
end PCP
