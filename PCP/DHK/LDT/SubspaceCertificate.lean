import PCP.LDT.SubspaceListDecoding
import Codes.ReedMuller.LowDegreeAgreement
import Codes.ReedMuller.LowDegreeExtractionAt

/-!
# List-decoder certificates from subspace-LDT coverage

This file converts the coverage conclusion of Lemma 6.1 of Moshkovitz–Raz, *Sub-constant error
low degree test of almost-linear size* (list decoding from decoding for a subspace low-degree
test system, `PCP.subspaceLDT_listDecoding_of_decoding`), into a `ListDecoderCertificate` and
into the thresholded extraction property `LowDegreeExtractionAt`. These are the forms used by the
Reed–Muller and Hadamard soundness arguments of Dinur–Harsha–Kindler (DHK).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

section
open Probability Codes PCP.SubspaceLDTSystem

variable (S : PCP.SubspaceLDTSystem F m)

/--
The list-decoder certificate of a subspace-LDT coverage statement.

The coverage event is the conclusion of Moshkovitz–Raz Lemma 6.1: either the sampled local value
disagrees with the point word `B`, or some polynomial of `L` explains the sampled subspace. If it
has probability at least `1 - listError`, then accepting while every polynomial of `L` misses the
observed point value has probability at most `listError`, since outside the coverage event an
accepting sample is explained by no polynomial of `L`.
-/
def _root_.PCP.SubspaceLDTSystem.listDecoderCertificateOfCoverage
    (B : (Fin m → F) → F)
    (L : Finset (MvPolynomial (Fin m) F))
    {listError listSizeBudget : ℝ}
    (hcover :
      1 - listError ≤ eventProb (fun R : S.Ω =>
        ¬ (S.localVal R = B (S.pt R)) ∨ ∃ Q ∈ L, S.subExplains Q R))
    (hcard : (L.card : ℝ) ≤ listSizeBudget) :
    ExternalIngredients.ListDecoderCertificate
      S.Ω {Q : MvPolynomial (Fin m) F // Q ∈ L} F where
  accepts := fun R => S.localVal R = B (S.pt R)
  observed := fun R => B (S.pt R)
  candidateValue := fun Q R => MvPolynomial.eval (S.pt R) Q.1
  listError := listError
  listSizeBudget := listSizeBudget
  outsideListBound := by
    classical
    let cover : S.Ω → Prop := fun R =>
      ¬ (S.localVal R = B (S.pt R)) ∨ ∃ Q ∈ L, S.subExplains Q R
    have houtside_subset :
        ∀ R : S.Ω,
          (S.localVal R = B (S.pt R)) ∧
              ListSoundness.missesAll
                (fun R => B (S.pt R))
                (fun Q : {Q : MvPolynomial (Fin m) F // Q ∈ L} =>
                  fun R => MvPolynomial.eval (S.pt R) Q.1)
                R →
            ¬ cover R := by
      intro R hR hcov
      rcases hcov with hnot | hexpl
      · exact hnot hR.1
      · rcases hexpl with ⟨Q, hQ, hSQ⟩
        have hval : B (S.pt R) = MvPolynomial.eval (S.pt R) Q := by
          exact hR.1.symm.trans (S.subExplains_pt Q R hSQ).symm
        exact hR.2 ⟨Q, hQ⟩ hval
    have hnot_cover :
        eventProb (fun R : S.Ω => ¬ cover R) ≤ listError := by
      have hnot_eq :
          eventProb (fun R : S.Ω => ¬ cover R) = 1 - eventProb cover :=
        eventProb_not_eq_one_sub cover
      have hcover_cover : 1 - listError ≤ eventProb cover := by
        simpa [cover] using hcover
      rw [hnot_eq]
      nlinarith
    exact (eventProb_mono houtside_subset).trans hnot_cover
  card_bound := by
    classical
    simpa using hcard

/--
A subspace-LDT coverage statement gives thresholded extraction (`LowDegreeExtractionAt`) with
error `listError`, provided every polynomial of `L` has total degree at most `d` and point
agreement at least `τ`.

If accepting outside a candidate set has probability above `listError`, coverage by `L` forces
some polynomial of `L` to be missing from that set, and it is the extracted heavy polynomial.
-/
theorem _root_.PCP.SubspaceLDTSystem.lowDegreeExtractionAtOfCoverage
    (B : (Fin m → F) → F)
    (L : Finset (MvPolynomial (Fin m) F))
    {d : ℕ} {τ listError : ℝ}
    (hcover :
      1 - listError ≤ eventProb (fun R : S.Ω =>
        ¬ (S.localVal R = B (S.pt R)) ∨ ∃ Q ∈ L, S.subExplains Q R))
    (hdeg : ∀ Q ∈ L, Q.totalDegree ≤ d)
    (hheavy : ∀ Q ∈ L, τ ≤ PCP.pointAgreementOracle B Q) :
    ReedMuller.LowDegreeExtractionAt
      (K := F) (Rand := S.Ω) (n := m)
      B S.pt (fun R => S.localVal R = B (S.pt R)) d τ listError where
  extracts := by
    classical
    intro candidates hgt
    by_contra hnone
    let cover : S.Ω → Prop := fun R =>
      ¬ (S.localVal R = B (S.pt R)) ∨ ∃ Q ∈ L, S.subExplains Q R
    have hnot_cover :
        eventProb (fun R : S.Ω => ¬ cover R) ≤ listError := by
      have hnot_eq :
          eventProb (fun R : S.Ω => ¬ cover R) = 1 - eventProb cover :=
        eventProb_not_eq_one_sub cover
      have hcover_cover : 1 - listError ≤ eventProb cover := by
        simpa [cover] using hcover
      rw [hnot_eq]
      nlinarith
    have houtside_subset :
        ∀ R : S.Ω,
          (S.localVal R = B (S.pt R)) ∧
              ReedMuller.outsideLowDegreeList S.pt B candidates R →
            ¬ cover R := by
      intro R hR hcov
      rcases hcov with hnot | hexpl
      · exact hnot hR.1
      · rcases hexpl with ⟨Q, hQ, hSQ⟩
        have hQmem : Q ∈ candidates := by
          by_contra hQnot
          exact hnone ⟨Q, hdeg Q hQ, hheavy Q hQ, hQnot⟩
        have hval : B (S.pt R) = MvPolynomial.eval (S.pt R) Q := by
          exact hR.1.symm.trans (S.subExplains_pt Q R hSQ).symm
        exact hR.2 Q hQmem hval
    have hle :
        eventProb (fun R : S.Ω =>
          (S.localVal R = B (S.pt R)) ∧
            ReedMuller.outsideLowDegreeList S.pt B candidates R) ≤
          listError :=
      (eventProb_mono houtside_subset).trans hnot_cover
    exact not_lt_of_ge hle hgt

/--
Subspace-LDT list decoding (`subspaceLDT_listDecoding_of_decoding`) in certificate form: there is
a list `L` of polynomials of total degree at most `d'`, each with point agreement at least
`δ' = f (δ - √(d'/|F|)) - √(d'/|F|)`, and a `ListDecoderCertificate` with candidates the elements
of `L`, list error `δ` and list-size bound `2 / δ'`.
-/
theorem _root_.PCP.SubspaceLDTSystem.exists_listDecoderCertificate_of_decoding
    {d' : ℕ}
    (hd' : d' + 3 ≤ Fintype.card F)
    (hd1 : 1 ≤ d') (hm1 : 1 ≤ m)
    {f : ℝ → ℝ}
    (hDecode : PCP.IsSubspaceDecoder S d' f)
    (hSZ : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d' →
      eventProb (fun R : S.Ω =>
        ¬ S.subExplains Q R ∧ MvPolynomial.eval (S.pt R) Q = S.localVal R) ≤
        (d' : ℝ) / (Fintype.card F : ℝ))
    (B : (Fin m → F) → F)
    {δ : ℝ}
    (hδ_lo : Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) < δ)
    (hδ_hi : δ < 1)
    (hδ' : 2 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
      f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) :
    ∃ L : Finset (MvPolynomial (Fin m) F),
      ∃ C : ExternalIngredients.ListDecoderCertificate
          S.Ω {Q : MvPolynomial (Fin m) F // Q ∈ L} F,
        C.listError = δ ∧
        C.listSizeBudget =
          2 / (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
            Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) ∧
        (∀ Q ∈ L, Q.totalDegree ≤ d') ∧
        (∀ Q ∈ L,
          f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
              Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
            PCP.pointAgreementOracle B Q) := by
  classical
  obtain ⟨L, hLcard, hLdeg, hLheavy, hcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding (F := F) (m := m) S
      hd' hd1 hm1 hDecode hSZ B hδ_lo hδ_hi hδ' hδ'_pos
  let C :
      ExternalIngredients.ListDecoderCertificate
        S.Ω {Q : MvPolynomial (Fin m) F // Q ∈ L} F :=
    listDecoderCertificateOfCoverage S B L
      (listError := δ)
      (listSizeBudget :=
        2 / (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))))
      hcover hLcard
  exact ⟨L, C, rfl, rfl, hLdeg, hLheavy⟩

/--
Subspace-LDT list decoding in thresholded-extraction form: there is a list `L` of at most
`2 / δ'` polynomials of total degree at most `d'`, each with point agreement at least
`δ' = f (δ - √(d'/|F|)) - √(d'/|F|)`, together with `LowDegreeExtractionAt` at degree `d'`,
threshold `δ'` and error `δ`.
-/
theorem _root_.PCP.SubspaceLDTSystem.exists_lowDegreeExtractionAt_of_decoding
    {d' : ℕ}
    (hd' : d' + 3 ≤ Fintype.card F)
    (hd1 : 1 ≤ d') (hm1 : 1 ≤ m)
    {f : ℝ → ℝ}
    (hDecode : PCP.IsSubspaceDecoder S d' f)
    (hSZ : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d' →
      eventProb (fun R : S.Ω =>
        ¬ S.subExplains Q R ∧ MvPolynomial.eval (S.pt R) Q = S.localVal R) ≤
        (d' : ℝ) / (Fintype.card F : ℝ))
    (B : (Fin m → F) → F)
    {δ : ℝ}
    (hδ_lo : Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) < δ)
    (hδ_hi : δ < 1)
    (hδ' : 2 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
      f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) :
    ∃ L : Finset (MvPolynomial (Fin m) F),
      ∃ _ : ReedMuller.LowDegreeExtractionAt
          (K := F) (Rand := S.Ω) (n := m)
          B S.pt (fun R => S.localVal R = B (S.pt R)) d'
          (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
            Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) δ,
        (L.card : ℝ) ≤
          2 / (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
            Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) ∧
        (∀ Q ∈ L, Q.totalDegree ≤ d') ∧
        (∀ Q ∈ L,
          f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
              Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
            PCP.pointAgreementOracle B Q) := by
  classical
  obtain ⟨L, hLcard, hLdeg, hLheavy, hcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding (F := F) (m := m) S
      hd' hd1 hm1 hDecode hSZ B hδ_lo hδ_hi hδ' hδ'_pos
  let E :
      ReedMuller.LowDegreeExtractionAt
        (K := F) (Rand := S.Ω) (n := m)
        B S.pt (fun R => S.localVal R = B (S.pt R)) d'
        (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) δ :=
    lowDegreeExtractionAtOfCoverage S B L
      (d := d')
      (τ :=
        f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
      (listError := δ)
      hcover hLdeg hLheavy
  exact ⟨L, E, hLcard, hLdeg, hLheavy⟩

end

end

end PCP.DHK
