import PCP.ABSSW.Section7.ResourceBounds

/-!
# The Section 7 PCP for graph three-colourability

Theorem 2.2 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (A simple algebraic proof of the
PCP theorem, ECCC TR26-134), for the explicit Section 7 parameters: graph three-colourability
has a binary PCP verifier with perfect completeness, constant soundness gap, 251 queries,
polynomial proof length and logarithmic randomness. The verifier is the corrected Algorithm 8,
whose low-degree tests are the barycentric test rather than the paper's root-of-unity syntactic
test, which does not characterize low-degree polynomials (see the component's `ERRATA.md`,
E139).
-/

namespace PCP.ABSSW
section

open PCP

noncomputable section

/-- The corrected Section 7 verifier gives a single soundness gap for every input size above
the explicit cutoff, with the checked 251-query, proof-length and randomness bounds. -/
theorem section7CorrectedBarycentricPCP_uniform (n : ℕ)
    (hnLarge : 2 ^ 2047 ≤ n) :
    let F := GaloisField 2 (section7FieldExponent 100000 n)
    letI : Fintype F := Fintype.ofFinite _
    letI : DecidableEq F := Classical.decEq _
    ∃ (H : Finset F)
      (basis : Module.Basis (Fin (section7FieldExponent 100000 n)) (ZMod 2) F)
      (zeta omega : F)
      (hcapacity : n ≤ H.card ^ section7Dimension n),
      H.card = section7GridCard n ∧ IsPrimitiveRoot zeta 7 ∧
        omega ^ 3 = 1 ∧ omega ≠ 1 ∧
        (letI : Fintype (Algorithm8Sample (F := F)
            (section7Dimension n)
            (section7M1 (5 * section7GridCard n * section7Dimension n))
            6 (section7FieldExponent 100000 n)) :=
              algorithm8SampleFintype _ _ _ _
          let V : QueryPCPVerifier (SimpleGraph (Fin n))
              (algorithm8CorrectedProofSize (F := F)
                (section7Dimension n)
                (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
                (section7FieldExponent 100000 n))
              1 251
              (Algorithm8Sample (F := F) (section7Dimension n)
                (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
                (section7FieldExponent 100000 n)) :=
              section7CorrectedGraphVerifier
                (m := section7Dimension n)
                (m1 := section7M1 (5 * section7GridCard n * section7Dimension n))
                (c := 6) (t := section7FieldExponent 100000 n)
                H basis zeta hcapacity
          V.CompletenessOne ∧ V.Soundness (1 - section7SoundnessGap) ∧
            algorithm8CorrectedProofSize (F := F)
              (section7Dimension n)
              (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
              (section7FieldExponent 100000 n) ≤ (2 * n) ^ 18851 ∧
            Nat.clog 2 (Nat.card (Algorithm8Sample (F := F)
              (section7Dimension n)
              (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
              (section7FieldExponent 100000 n))) ≤
              666938 * section7Height n) := by
  classical
  let F := GaloisField 2 (section7FieldExponent 100000 n)
  letI : Fintype F := Fintype.ofFinite _
  letI : DecidableEq F := Classical.decEq _
  obtain ⟨H, basis, zeta, omega, hcapacity, hH, hzeta, homega,
    homegaNe, hcomplete, hsound⟩ :=
    section7ConcreteGraphVerifier_complete_and_sound_uniform n hnLarge
  refine ⟨H, basis, zeta, omega, hcapacity, hH, hzeta, homega, homegaNe, ?_⟩
  letI : Fintype (Algorithm8Sample (F := F)
      (section7Dimension n)
      (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
      (section7FieldExponent 100000 n)) := algorithm8SampleFintype _ _ _ _
  let V : QueryPCPVerifier (SimpleGraph (Fin n))
      (algorithm8CorrectedProofSize (F := F)
        (section7Dimension n)
        (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
        (section7FieldExponent 100000 n))
      1 251
      (Algorithm8Sample (F := F) (section7Dimension n)
        (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
        (section7FieldExponent 100000 n)) :=
      section7CorrectedGraphVerifier
        (m := section7Dimension n)
        (m1 := section7M1 (5 * section7GridCard n * section7Dimension n))
        (c := 6) (t := section7FieldExponent 100000 n)
        H basis zeta hcapacity
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [V] using hcomplete
  · simpa only [V] using hsound
  · simpa only [F] using
      section7ConcreteProofSize_le_polynomial_of_inputLarge n hnLarge
  · simpa only [F] using
      section7ConcreteRandomTape_clog_le_height_of_inputLarge n hnLarge

/-- The Section 7 verifier for input sizes above the cutoff, with its positive soundness gap
stated existentially. -/
theorem exists_pos_section7CorrectedBarycentricPCP (n : ℕ)
    (hnLarge : 2 ^ 2047 ≤ n) :
    let F := GaloisField 2 (section7FieldExponent 100000 n)
    letI : Fintype F := Fintype.ofFinite _
    letI : DecidableEq F := Classical.decEq _
    ∃ (H : Finset F)
      (basis : Module.Basis (Fin (section7FieldExponent 100000 n)) (ZMod 2) F)
      (zeta omega : F) (gamma : ℝ)
      (hcapacity : n ≤ H.card ^ section7Dimension n),
      H.card = section7GridCard n ∧ IsPrimitiveRoot zeta 7 ∧
        omega ^ 3 = 1 ∧ omega ≠ 1 ∧
        (letI : Fintype (Algorithm8Sample (F := F)
            (section7Dimension n)
            (section7M1 (5 * section7GridCard n * section7Dimension n))
            6 (section7FieldExponent 100000 n)) :=
              algorithm8SampleFintype _ _ _ _
          let V : QueryPCPVerifier (SimpleGraph (Fin n))
              (algorithm8CorrectedProofSize (F := F)
                (section7Dimension n)
                (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
                (section7FieldExponent 100000 n))
              1 251
              (Algorithm8Sample (F := F) (section7Dimension n)
                (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
                (section7FieldExponent 100000 n)) :=
              section7CorrectedGraphVerifier
                (m := section7Dimension n)
                (m1 := section7M1 (5 * section7GridCard n * section7Dimension n))
                (c := 6) (t := section7FieldExponent 100000 n)
                H basis zeta hcapacity
          0 < gamma ∧ V.CompletenessOne ∧ V.Soundness (1 - gamma) ∧
            algorithm8CorrectedProofSize (F := F)
              (section7Dimension n)
              (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
              (section7FieldExponent 100000 n) ≤ (2 * n) ^ 18851 ∧
            Nat.clog 2 (Nat.card (Algorithm8Sample (F := F)
              (section7Dimension n)
              (section7M1 (5 * section7GridCard n * section7Dimension n)) 6
              (section7FieldExponent 100000 n))) ≤
              666938 * section7Height n) := by
  obtain ⟨H, basis, zeta, omega, hcapacity, hH, hzeta, homega, hone, hc, hs, hp, hr⟩ :=
    section7CorrectedBarycentricPCP_uniform n hnLarge
  exact ⟨H, basis, zeta, omega, section7SoundnessGap, hcapacity, hH, hzeta, homega, hone,
    section7SoundnessGap_pos, hc, hs, hp, hr⟩

end

end
end PCP.ABSSW
