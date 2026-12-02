import PCP.BGHSV05.Spec.BinaryECC
import PCP.BGHSV05.FieldCSP.Assembly

/-!
# The Section 5 verifier for a univariate algebraic CSP

This file assembles the Section 5 PCPP verifier for an arbitrary univariate algebraic CSP
(`UniAlgCSP`).  The slope, slack, input-decoding and degree facts that the construction needs are
taken as hypotheses, so the construction does not depend on a particular de Bruijn coloring; for
the concrete CSPs of the paper these facts are proved elsewhere in the component.

## Main results

* `exists_uniAlgCSP_mixedPCPPVerifier`, `exists_uniAlgCSP_binaryPCPPVerifier`: the verifier on
  the product of its four random sources, over a mixed and a binary alphabet.
* `exists_uniAlgCSP_mixedPCPPVerifier_sharedRandom`: the same verifier with all four sources
  derived from one shared seed.
* `exists_uniAlgCSP_mixedPCPPVerifier_logRandom`: the verifier with randomness `f + O(log f)` and
  proof length `O(2 ^ f * (f + 1) ^ 4)`, the budget of Theorem 2.5.
* `section5Lower_lt_inputRatio_div_normalization`, `section5Lower_ge_div_normalizations`: the
  soundness gap of the construction is `Θ(η / polylog)`, never `Ω(1)`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open PCP.BenSassonSudan

/-- Every additive subgroup of a finite field of characteristic two has cardinality a power of
two.  The Section 5 random carriers are such subgroups; their exact power-of-two cardinality is
recorded rather than padding the carrier, since padding would alter the acceptance probability
when the verifier is transported to a `Fin` seed. -/
theorem exists_card_pow_two_of_addSubgroup_charTwo
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (S : AddSubgroup F) [Fintype S] :
    ∃ n : ℕ, Fintype.card S = 2 ^ n := by
  let : SMul (ZMod 2) S := ⟨fun r x => if r = 0 then 0 else x⟩
  have hchar : ∀ x : S, x + x = 0 := by
    intro x
    apply Subtype.ext
    change (x : F) + (x : F) = 0
    have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc
      (x : F) + (x : F) = (2 : F) * (x : F) := by rw [two_mul]
      _ = 0 := by rw [htwo, zero_mul]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let : Module (ZMod 2) S :=
    Module.ofMinimalAxioms
      (by
        intro r x y
        change (if r = 0 then 0 else x + y) =
          (if r = 0 then 0 else x) + (if r = 0 then 0 else y)
        by_cases hr : r = 0 <;> simp [hr])
      (by
        intro r s x
        have hr : r = 0 ∨ r = 1 :=
          PCP.BGHSV05.eq_zero_or_one_of_card_two (by simp) r
        have hs : s = 0 ∨ s = 1 :=
          PCP.BGHSV05.eq_zero_or_one_of_card_two (by simp) s
        change (if r + s = 0 then 0 else x) =
          (if r = 0 then 0 else x) + (if s = 0 then 0 else x)
        rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
          simp [hchar, h11])
      (by
        intro r s x
        change (if r * s = 0 then 0 else x) =
          (if r = 0 then 0 else if s = 0 then 0 else x)
        by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [hr, hs])
      (by
        intro x
        change (if (1 : ZMod 2) = 0 then 0 else x) = x
        simp)
  refine ⟨Module.finrank (ZMod 2) S, ?_⟩
  exact Module.card_eq_pow_finrank

/-- The Section 5 PCPP verifier for a univariate algebraic CSP `P`, over the mixed alphabet, for
the pair language of inputs `y` with `P.Accepts' K hK y`.  Its random carrier is the product of
the four random sources, of size `2 ^ randomExponent`, and its soundness error is `1 - lower` for
the four-term gap `lower` built from `η`, `δ`, the input-sampling ratio `K / |fieldCarrier|` and
the degree slack.  When `P.extract` takes both a defined and an undefined value, every local
acceptance predicate has an accepting, query-compatible view. -/
theorem exists_uniAlgCSP_mixedPCPPVerifier
    (P : UniAlgCSP t d) {K : ℕ}
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (δ η : ℝ)
    (hinput :
      ∀ (A : Polynomial P.𝔽),
        A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
          ∃ z, P.inputConsistency K hK z (fun u => Polynomial.eval u A))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hdegreeSmall :
      ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
        (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) :
    let f := Module.finrank P.𝔹 P.𝔽
    let D := P.vanishingCarrier.card + P.fieldCarrier.card / 8
    let sA : ℝ → ℝ := fun z =>
      z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3))
    let sB : ℝ → ℝ := fun z =>
      min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)
    let lower : ℝ := min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
    ∃ (proofLen : ℕ) (Rand : Type) (hRand : Fintype Rand) (randomExponent : ℕ)
      (V : @PCP.BGHSV04.MixedPCPPVerifier Unit K proofLen f
        (FieldCSP.fieldCSPQueryCount 65 66 d) Rand hRand
        (fun _ y => P.Accepts' K hK y) δ (1 - lower)),
      @Fintype.card Rand hRand = 2 ^ randomExponent ∧
      ((∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
        (∃ v : P.𝔽, P.extract v = none) →
        ∀ (x : Unit) (R : Rand),
          Set.Nonempty {w | V.toQueryVerifier.acceptLocal x R w ∧
            V.toQueryVerifier.queryCompatible x R w}) := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : Fintype (↥P.H.toAddSubgroup) := Fintype.ofFinite _
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let L : AddSubgroup P.𝔽 := ⊤
  let : Fintype L := Fintype.ofFinite L
  let f := Module.finrank P.𝔹 P.𝔽
  let H := P.vanishingCarrier
  let d₀ := H.card + Fintype.card L / 8
  have hLcard : Fintype.card L = 2 ^ f := by
    let e : L ≃ P.𝔽 :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp [L]⟩
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro x
          rfl }
    calc
      Fintype.card L = Fintype.card P.𝔽 := Fintype.card_congr e
      _ = Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 := P.card_field_eq_pow_finrank
      _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by rw [P.card_base_eq_two_of_pos ht]
  let F := PCP.BenSassonSudan.rsVerifierFamily f L hLcard
  let : Fintype F.ProofIndex := F.proofFintype
  let : DecidableEq F.ProofIndex := F.proofDecidableEq
  obtain ⟨L1, L00, u, v, extra, hsup, hinf, hcardNat, hL1card, hL00card, hdiv, hL00, hu, hv,
      hextra, hchildren⟩ := P.exists_assignment_top_verifier cBits hslack ht
  let : Fintype (↥L1) := Fintype.ofFinite _
  let : Fintype (↥L00) := Fintype.ofFinite _
  let : Fintype (↥(P.H.toAddSubgroup ⊔ L1)) := Fintype.ofFinite _
  rcases hchildren with ⟨RowIndex, rowFintype, rowDecidableEq, hchildren⟩
  let : ∀ β : L1, Fintype (RowIndex β) := rowFintype
  let : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
  let : ∀ α : L00, Fintype Empty := fun _ => inferInstance
  let : ∀ α : L00, DecidableEq Empty := fun _ => inferInstance
  rcases hchildren with ⟨hchildren, _hrowBound⟩
  rcases hchildren with ⟨VA⟩
  obtain ⟨VB0⟩ :=
    P.exists_field_vanishingVerifier_fieldCarrier cBits hcBits hslack ht
  have hfieldcard : Fintype.card P.𝔽 = P.fieldCarrier.card :=
    P.fieldCarrier_card.symm
  have hcard : Fintype.card P.𝔽 ≤ 2 ^ f := by
    rw [P.card_field_eq_pow_finrank, P.card_base_eq_two_of_pos ht]
  have hVB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier (P.fieldCarrier ⊕ F.ProofIndex) P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        66
        (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
          P.fieldCarrier)
        inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier H d₀)
        (fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)) := by
    simpa [L, f, H, d₀, F] using VB0
  have hVB' :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier (P.fieldCarrier ⊕ F.ProofIndex) P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        66
        (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
          P.fieldCarrier)
        inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
        (fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)) := by
    simpa [L, f, H, d₀, F, hfieldcard] using hVB
  let : Nonempty (PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1) := by
    have hcardD :
        (PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1).card =
          Fintype.card L1 :=
      PCP.BenSassonSudan.structuredColumnCoordinates_card_eq_card_L1 P.H.toAddSubgroup L1 hinf
    have hpos : 0 < Fintype.card L1 := Fintype.card_pos_iff.mpr ⟨0⟩
    have hDpos : 0 < (PCP.BenSassonSudan.structuredColumnCoordinates
        P.H.toAddSubgroup L1).card := by simpa [hcardD] using hpos
    rcases Finset.card_pos.mp hDpos with ⟨z, hz⟩
    exact ⟨⟨z, hz⟩⟩
  let lower : ℝ := min
      ((fun z : ℝ => z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3))) η)
      (min ((fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)) η)
        (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
          (1 - (((d + 1 : ℕ) : ℝ) * η +
            ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
              (Fintype.card P.𝔽 : ℝ)))))
  have hV := FieldCSP.mixedPCPPVerifier_of_children
    (X := Unit) (qA := 65) (qB := 66) (cBits := cBits)
    (answerBits := f) P hcBits hslack ht hK hKpos
    hcard VA hVB' δ η hinput haff hdegreeSmall
  obtain ⟨V, hVacc⟩ := hV
  let proofLen := Fintype.card (FieldCSP.fieldProofSlot P.fieldCarrier
    (PCP.BenSassonSudan.structuredProofIndex P.H.toAddSubgroup L1 L00 extra RowIndex
      (fun _ : L00 => Empty) ⊕ Unit)
    (P.fieldCarrier ⊕ F.ProofIndex))
  let Rand :=
    (PCP.BenSassonSudan.structuredRecursiveRandom L1 L00
        (PCP.BenSassonSudan.structuredRecursiveBitTape
          (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3)) ×
          PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1) ×
      (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
        P.fieldCarrier) × P.fieldCarrier × P.fieldCarrier)
  let hRand : Fintype Rand := inferInstance
  have hL1card' : Fintype.card L1 = 2 ^ (f - P.h) := by
    rw [Fintype.card_eq_nat_card]
    simpa [f] using hL1card
  have hL00card' : Fintype.card L00 = 2 ^ (P.h + 2) := by
    calc
      Fintype.card L00 = Nat.card L00 := Fintype.card_eq_nat_card
      _ = 4 * 2 ^ P.h := hL00card
      _ = 2 ^ (P.h + 2) := by
        rw [pow_add]
        norm_num
        ring
  have hfieldCard : Fintype.card P.𝔽 = 2 ^ f := by
    calc
      Fintype.card P.𝔽 = P.fieldCarrier.card := P.fieldCarrier_card.symm
      _ = 2 ^ f := by simpa [f] using P.fieldCarrier_card_eq_pow_finrank_of_pos ht
  have hcolumn :
      Fintype.card (PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1) =
        Fintype.card L1 := by
    have hcardD := PCP.BenSassonSudan.structuredColumnCoordinates_card_eq_card_L1
      P.H.toAddSubgroup L1 hinf
    simpa using hcardD
  let randomExponent :=
    1 + (f - P.h) +
      (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3) + 1 + (f - P.h)) + (P.h + 2) +
      (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3) + 1 + (f - P.h)) +
      (PCP.BenSassonSudan.rsRandomnessBitsBound f + 1 + f) + f + f
  have hRandCard : @Fintype.card Rand hRand = 2 ^ randomExponent := by
    simp only [Rand, randomExponent, PCP.BenSassonSudan.structuredRecursiveRandom,
      PCP.BenSassonSudan.structuredRecursiveBitTape, UniAlgCSP.mem_fieldCarrier, Fintype.card_prod,
      Fintype.card_bool, hL1card', Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hcolumn, hL00card', pow_succ,
      Fintype.card_subtype_true, hfieldCard, pow_add, pow_zero, one_mul]
    ring
  exact ⟨proofLen, Rand, hRand, randomExponent, V, hRandCard, hVacc⟩

/-- Binary-alphabet form of `exists_uniAlgCSP_mixedPCPPVerifier`, obtained by encoding each field
symbol with `binaryPCPPVerifier_of_mixed`. -/
theorem exists_uniAlgCSP_binaryPCPPVerifier
    (P : UniAlgCSP t d) {K : ℕ}
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (δ η : ℝ)
    (hinput :
      ∀ (A : Polynomial P.𝔽),
        A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
          ∃ z, P.inputConsistency K hK z (fun u => Polynomial.eval u A))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hdegreeSmall :
      ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
        (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) :
    let f := Module.finrank P.𝔹 P.𝔽
    let D := P.vanishingCarrier.card + P.fieldCarrier.card / 8
    let sA : ℝ → ℝ := fun z =>
      z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3))
    let sB : ℝ → ℝ := fun z =>
      min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)
    let lower : ℝ := min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
    ∃ (proofLen : ℕ) (Rand : Type) (hRand : Fintype Rand) (randomExponent : ℕ),
      @Fintype.card Rand hRand = 2 ^ randomExponent ∧
      Nonempty (@PCP.BGHSV04.PCPPVerifier Unit K
        (PCP.BGHSV04.binaryProofLength f proofLen) 1
        (PCP.BGHSV04.binaryQueryCount f (FieldCSP.fieldCSPQueryCount 65 66 d))
        Rand hRand
        (fun _ y => P.Accepts' K hK
          (fun i => PCP.BGHSV04.eccFinTwoToBool (y i))) δ (1 - lower)) := by
  obtain ⟨proofLen, Rand, hRand, randomExponent, V, hRandCard, -⟩ :=
    exists_uniAlgCSP_mixedPCPPVerifier P cBits hcBits hslack ht hK hKpos δ η
      hinput haff hdegreeSmall
  let : Fintype Rand := hRand
  have hBinary := PCP.BGHSV05.binaryPCPPVerifier_of_mixed V (Module.finrank_pos)
  let f := Module.finrank P.𝔹 P.𝔽
  refine ⟨proofLen, Rand, hRand, randomExponent, hRandCard, ?_⟩
  exact ⟨by simpa [f] using hBinary⟩

/-- For a CSP with `d = 18` and positive `δ`, there is `η > 0` for which the four-term Section 5
soundness gap `lower` is positive, so the soundness error `1 - lower` of the verifier of
`exists_uniAlgCSP_mixedPCPPVerifier` is strictly below one.  The choice of `η` depends on the
concrete CSP. -/
theorem exists_section5_positive_lower
    {t K : ℕ} (P : UniAlgCSP t 18) (cBits : ℕ)
    (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (hKpos : 0 < K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      let f := Module.finrank P.𝔹 P.𝔽
      let D := P.vanishingCarrier.card + P.fieldCarrier.card / 8
      let sA : ℝ → ℝ := fun z =>
        z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3))
      let sB : ℝ → ℝ := fun z =>
        min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)
      let lower : ℝ := min (sA η) (min (sB η)
        (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
          (1 - (((18 + 1 : ℕ) : ℝ) * η +
            (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
      0 < lower := by
  have hFcard : P.fieldCarrier.card =
      2 ^ Module.finrank P.𝔹 P.𝔽 :=
    P.fieldCarrier_card_eq_pow_finrank_of_pos ht
  have hVcard : P.vanishingCarrier.card = 2 ^ P.h :=
    P.vanishingCarrier_card_eq_pow_h_of_pos ht
  have hFintype : Fintype.card P.𝔽 =
      2 ^ Module.finrank P.𝔹 P.𝔽 := by
    rw [← P.fieldCarrier_card]
    exact hFcard
  have hCarrier : Fintype.card P.fieldCarrier =
      P.fieldCarrier.card := Fintype.card_coe P.fieldCarrier
  have hCarrierPow : Fintype.card P.fieldCarrier =
      2 ^ Module.finrank P.𝔹 P.𝔽 := by
    rw [hCarrier]
    exact hFcard
  have hcf : P.h + 1 < Module.finrank P.𝔹 P.𝔽 := by
    omega
  have hpow : 2 ^ P.h <
      2 ^ (Module.finrank P.𝔹 P.𝔽 - 1) := by
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  have hdiv : 2 ^ Module.finrank P.𝔹 P.𝔽 / 2 =
      2 ^ (Module.finrank P.𝔹 P.𝔽 - 1) := by
    rw [show Module.finrank P.𝔹 P.𝔽 =
        (Module.finrank P.𝔹 P.𝔽 - 1) + 1 by omega, pow_succ]
    simp
  have hvhalf : 2 ^ P.h <
      2 ^ Module.finrank P.𝔹 P.𝔽 / 2 := by
    rw [hdiv]
    exact hpow
  have hlehalf : 2 ^ Module.finrank P.𝔹 P.𝔽 / 8 ≤
      2 ^ Module.finrank P.𝔹 P.𝔽 / 2 := by
    exact Nat.div_le_div_left (by norm_num) (by norm_num)
  have hhalf : 2 ^ Module.finrank P.𝔹 P.𝔽 / 2 +
      2 ^ Module.finrank P.𝔹 P.𝔽 / 2 =
        2 ^ Module.finrank P.𝔹 P.𝔽 := by
    calc
      2 ^ Module.finrank P.𝔹 P.𝔽 / 2 +
          2 ^ Module.finrank P.𝔹 P.𝔽 / 2 =
          2 ^ (Module.finrank P.𝔹 P.𝔽 - 1) +
            2 ^ (Module.finrank P.𝔹 P.𝔽 - 1) := by rw [hdiv]
      _ = 2 ^ (Module.finrank P.𝔹 P.𝔽 - 1) * 2 := by omega
      _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
        rw [← pow_succ]
        congr 1
        omega
  have hsum : 2 ^ P.h +
      2 ^ Module.finrank P.𝔹 P.𝔽 / 8 <
        2 ^ Module.finrank P.𝔹 P.𝔽 := by
    omega
  have hratio :
      ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
          (Fintype.card P.𝔽 : ℝ) < 1 := by
    rw [hVcard, hFcard, hFintype]
    apply (div_lt_iff₀
      (show (0 : ℝ) < (2 ^ Module.finrank P.𝔹 P.𝔽 : ℕ) by positivity)).2
    simpa using
      (show ((2 ^ P.h + 2 ^ Module.finrank P.𝔹 P.𝔽 / 8 : ℕ) : ℝ) <
          (2 ^ Module.finrank P.𝔹 P.𝔽 : ℕ) by
        exact_mod_cast hsum)
  let E : ℝ :=
    ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
      (Fintype.card P.𝔽 : ℝ)
  let A : ℝ := (K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ
  let G : ℝ := 1 - E
  have hE : E < 1 := by
    dsimp [E]
    exact hratio
  have hCarrierPos : 0 < (Fintype.card P.fieldCarrier : ℝ) := by
    rw [hCarrierPow]
    positivity
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  have hGpos : 0 < G := by
    dsimp [G]
    linarith
  let η : ℝ := min (A / 2) (G / 38)
  have hηpos : 0 < η := by
    dsimp [η]
    exact lt_min (by positivity) (by positivity)
  refine ⟨η, hηpos, ?_⟩
  dsimp [η, A, G, E]
  have hminA :
      min
          (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ) / 2)
          ((1 -
            ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
              (Fintype.card P.𝔽 : ℝ)) / 38) ≤
        ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ) / 2 :=
    min_le_left _ _
  have hminG :
      min
          (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ) / 2)
          ((1 -
            ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
              (Fintype.card P.𝔽 : ℝ)) / 38) ≤
        (1 -
          ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
            (Fintype.card P.𝔽 : ℝ)) / 38 :=
    min_le_right _ _
  have hinput :
      0 < (K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ -
        min
          (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ) / 2)
          ((1 -
            ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
              (Fintype.card P.𝔽 : ℝ)) / 38) := by
    have hhalfA : 0 <
        ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ) / 2 := by
      positivity
    linarith
  have hdegree :
      0 < 1 - (((18 + 1 : ℕ) : ℝ) *
          min
            (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ) / 2)
            ((1 -
              ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
                (Fintype.card P.𝔽 : ℝ)) / 38) +
          ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
            (Fintype.card P.𝔽 : ℝ)) := by
    have hDnonneg : 0 ≤
        ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
          (Fintype.card P.𝔽 : ℝ) := by positivity
    have hGscaled : 0 <
        (1 -
          ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
            (Fintype.card P.𝔽 : ℝ)) / 2 := by positivity
    linarith
  have hsA : 0 <
      min
          (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ) / 2)
          ((1 -
            ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
              (Fintype.card P.𝔽 : ℝ)) / 38) /
        ((704 : ℝ) * 704 ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)) := by
    positivity
  have hηhalf : 0 <
      min
          (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ) / 2)
          ((1 -
            ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
              (Fintype.card P.𝔽 : ℝ)) / 38) / 2 := by
    have hGscaled : 0 <
        (1 -
          ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
            (Fintype.card P.𝔽 : ℝ)) / 38 := by positivity
    exact div_pos (lt_min (by positivity) hGscaled) (by norm_num)
  have hrs : 0 < PCP.BenSassonSudan.rsFamilySoundness
      (Module.finrank P.𝔹 P.𝔽)
        (min
          (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ) * δ) / 2)
          ((1 -
            ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
              (Fintype.card P.𝔽 : ℝ)) / 38) / 2) := by
    unfold PCP.BenSassonSudan.rsFamilySoundness
    split
    · rename_i h
      positivity
    · rename_i h
      exact False.elim ((not_lt_of_ge (le_of_not_gt h)) hηhalf)
  exact lt_min hsA
    (lt_min (lt_min hrs hηhalf) (lt_min hinput hdegree))

/-! ## Randomness complexity of the Section 5 verifier

`exists_uniAlgCSP_mixedPCPPVerifier` takes the *product* of the four random
sources, so its randomness exponent is their sum, roughly `7 * f`.  The
soundness aggregate never uses independence between the sources, so they may all
be derived from one shared seed; the exponent then becomes their maximum.
The declarations below carry this out and reach the paper's target `f + O(log f)`,
using shared-seed versions of the two child verifiers. -/

/-- Monotone form of `PCP.BenSassonSudan.rsRandomnessBitsBound_le_dimension_add_six_log`,
valid without a lower bound on the dimension. -/
theorem rsRandomnessBitsBound_le_add_six_log (k f : ℕ) (hkf : k ≤ f) :
    PCP.BenSassonSudan.rsRandomnessBitsBound k ≤ k + 6 * (Nat.log 2 (f + 1) + 1) := by
  by_cases hk : k ≤ 6
  · rw [PCP.BenSassonSudan.rsRandomnessBitsBound_of_le_six k hk]
    omega
  · have h := PCP.BenSassonSudan.rsRandomnessBitsBound_le_dimension_add_six_log k (by omega)
    have hlog : Nat.log 2 (k - 6) ≤ Nat.log 2 (f + 1) :=
      Nat.log_mono_right (by omega)
    omega

/-- The Section 5 verifier on the canonical seed `Fin (2 ^ r)`, with all four
random sources derived from that single seed by balanced maps.  The randomness
exponent is the maximum of the four source exponents instead of their sum. -/
theorem exists_uniAlgCSP_mixedPCPPVerifier_sharedRandom
    (P : UniAlgCSP t d) {K : ℕ}
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (δ η : ℝ)
    (hinput :
      ∀ (A : Polynomial P.𝔽),
        A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
          ∃ z, P.inputConsistency K hK z (fun u => Polynomial.eval u A))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hdegreeSmall :
      ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
        (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) :
    let f := Module.finrank P.𝔹 P.𝔽
    let D := P.vanishingCarrier.card + P.fieldCarrier.card / 8
    let sA : ℝ → ℝ := fun z =>
      z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3))
    let sB : ℝ → ℝ := fun z =>
      min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)
    let lower : ℝ := min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
    ∃ (proofLen randomExponent : ℕ)
      (V : @PCP.BGHSV04.MixedPCPPVerifier Unit K proofLen f
        (FieldCSP.fieldCSPQueryCount 65 66 d)
        (Fin (2 ^ randomExponent)) inferInstance
        (fun _ y => P.Accepts' K hK y) δ (1 - lower)),
      randomExponent ≤ 3 * f + 11 + 12 * (Nat.log 2 (f + 1) + 1) ∧
      ((∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
        (∃ v : P.𝔽, P.extract v = none) →
        ∀ (x : Unit) (R : Fin (2 ^ randomExponent)),
          Set.Nonempty {w | V.toQueryVerifier.acceptLocal x R w ∧
            V.toQueryVerifier.queryCompatible x R w}) := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : Fintype (↥P.H.toAddSubgroup) := Fintype.ofFinite _
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let L : AddSubgroup P.𝔽 := ⊤
  let : Fintype L := Fintype.ofFinite L
  let f := Module.finrank P.𝔹 P.𝔽
  let H := P.vanishingCarrier
  let d₀ := H.card + Fintype.card L / 8
  have hLcard : Fintype.card L = 2 ^ f := by
    let e : L ≃ P.𝔽 :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp [L]⟩
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro x
          rfl }
    calc
      Fintype.card L = Fintype.card P.𝔽 := Fintype.card_congr e
      _ = Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 := P.card_field_eq_pow_finrank
      _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by rw [P.card_base_eq_two_of_pos ht]
  let F := PCP.BenSassonSudan.rsVerifierFamily f L hLcard
  let : Fintype F.ProofIndex := F.proofFintype
  let : DecidableEq F.ProofIndex := F.proofDecidableEq
  obtain ⟨L1, L00, u, v, extra, hsup, hinf, hcardNat, hL1card, hL00card, hdiv, hL00, hu, hv,
      hextra, hchildren⟩ := P.exists_assignment_top_verifier cBits hslack ht
  let : Fintype (↥L1) := Fintype.ofFinite _
  let : Fintype (↥L00) := Fintype.ofFinite _
  let : Fintype (↥(P.H.toAddSubgroup ⊔ L1)) := Fintype.ofFinite _
  rcases hchildren with ⟨RowIndex, rowFintype, rowDecidableEq, hchildren⟩
  let : ∀ β : L1, Fintype (RowIndex β) := rowFintype
  let : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
  let : ∀ α : L00, Fintype Empty := fun _ => inferInstance
  let : ∀ α : L00, DecidableEq Empty := fun _ => inferInstance
  rcases hchildren with ⟨hchildren, _hrowBound⟩
  rcases hchildren with ⟨VA⟩
  obtain ⟨VB0⟩ :=
    P.exists_field_vanishingVerifier_fieldCarrier cBits hcBits hslack ht
  have hfieldcard : Fintype.card P.𝔽 = P.fieldCarrier.card :=
    P.fieldCarrier_card.symm
  have hcard : Fintype.card P.𝔽 ≤ 2 ^ f := by
    rw [P.card_field_eq_pow_finrank, P.card_base_eq_two_of_pos ht]
  have hVB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier (P.fieldCarrier ⊕ F.ProofIndex) P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        66
        (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
          P.fieldCarrier)
        inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier H d₀)
        (fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)) := by
    simpa [L, f, H, d₀, F] using VB0
  have hVB' :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier (P.fieldCarrier ⊕ F.ProofIndex) P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        66
        (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
          P.fieldCarrier)
        inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
        (fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)) := by
    simpa [L, f, H, d₀, F, hfieldcard] using hVB
  let : Nonempty (PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1) := by
    have hcardD :
        (PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1).card =
          Fintype.card L1 :=
      PCP.BenSassonSudan.structuredColumnCoordinates_card_eq_card_L1 P.H.toAddSubgroup L1 hinf
    have hpos : 0 < Fintype.card L1 := Fintype.card_pos_iff.mpr ⟨0⟩
    have hDpos : 0 < (PCP.BenSassonSudan.structuredColumnCoordinates
        P.H.toAddSubgroup L1).card := by simpa [hcardD] using hpos
    rcases Finset.card_pos.mp hDpos with ⟨z, hz⟩
    exact ⟨⟨z, hz⟩⟩
  have hL1card' : Fintype.card L1 = 2 ^ (f - P.h) := by
    rw [Fintype.card_eq_nat_card]
    simpa [f] using hL1card
  have hL00card' : Fintype.card L00 = 2 ^ (P.h + 2) := by
    calc
      Fintype.card L00 = Nat.card L00 := Fintype.card_eq_nat_card
      _ = 4 * 2 ^ P.h := hL00card
      _ = 2 ^ (P.h + 2) := by
        rw [pow_add]
        norm_num
        ring
  have hfieldCard : Fintype.card P.𝔽 = 2 ^ f := by
    calc
      Fintype.card P.𝔽 = P.fieldCarrier.card := P.fieldCarrier_card.symm
      _ = 2 ^ f := by simpa [f] using P.fieldCarrier_card_eq_pow_finrank_of_pos ht
  have hcarrierCard : Fintype.card P.fieldCarrier = 2 ^ f := by
    rw [Fintype.card_coe]
    simpa [f] using P.fieldCarrier_card_eq_pow_finrank_of_pos ht
  have hcolumn :
      Fintype.card (PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1) =
        Fintype.card L1 := by
    have hcardD := PCP.BenSassonSudan.structuredColumnCoordinates_card_eq_card_L1
      P.H.toAddSubgroup L1 hinf
    simpa using hcardD
  -- the two child seed exponents and the sampled-point exponent
  let eA : ℕ :=
    1 + (f - P.h) + (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3) + 1 + (f - P.h)) +
      (P.h + 2) + (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3) + 1 + (f - P.h))
  let eB : ℕ := PCP.BenSassonSudan.rsRandomnessBitsBound f + 1 + f
  let m : ℕ := max eA (max eB f)
  have hcardRA :
      Fintype.card (PCP.BenSassonSudan.structuredRecursiveRandom L1 L00
        (PCP.BenSassonSudan.structuredRecursiveBitTape
          (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3)) ×
          PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1)) = 2 ^ eA := by
    simp [eA, PCP.BenSassonSudan.structuredRecursiveRandom, PCP.BenSassonSudan.structuredRecursiveBitTape,
      hL1card', hL00card', hcolumn, pow_succ, pow_add]
    ring
  have hcardRB :
      Fintype.card (PCP.BenSassonSudan.structuredRecursiveBitTape
        (PCP.BenSassonSudan.rsRandomnessBitsBound f) × P.fieldCarrier) = 2 ^ eB := by
    simp [eB, PCP.BenSassonSudan.structuredRecursiveBitTape, hfieldCard, pow_succ, pow_add]
    ring
  have : Nonempty (Fin (2 ^ m)) := ⟨⟨0, Nat.two_pow_pos m⟩⟩
  obtain ⟨pA, hpA⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m) hcardRA (le_max_left _ _)
  obtain ⟨pB, hpB⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m) hcardRB
      ((le_max_left _ _).trans (le_max_right eA _))
  obtain ⟨pS, hpS⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m) hcarrierCard
      ((le_max_right _ _).trans (le_max_right eA _))
  obtain ⟨pI, hpI⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m) hcarrierCard
      ((le_max_right _ _).trans (le_max_right eA _))
  have hV := FieldCSP.mixedPCPPVerifier_of_children_sharedRandom
    (X := Unit) (qA := 65) (qB := 66) (cBits := cBits)
    (answerBits := f) (Rand := Fin (2 ^ m)) P hcBits hslack ht hK hKpos
    hcard VA hVB' pA pB pS pI hpA hpB hpS hpI δ η hinput haff hdegreeSmall
  obtain ⟨V, hVacc⟩ := hV
  let proofLen := Fintype.card (FieldCSP.fieldProofSlot P.fieldCarrier
    (PCP.BenSassonSudan.structuredProofIndex P.H.toAddSubgroup L1 L00 extra RowIndex
      (fun _ : L00 => Empty) ⊕ Unit)
    (P.fieldCarrier ⊕ F.ProofIndex))
  have hbound : m ≤ 3 * f + 11 + 12 * (Nat.log 2 (f + 1) + 1) := by
    have hhf : P.h ≤ f := by
      dsimp [f]
      omega
    have hrsh : PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3) ≤
        (P.h + 3) + 6 * (Nat.log 2 (f + 1) + 1) :=
      rsRandomnessBitsBound_le_add_six_log (P.h + 3) f (by omega)
    have hrsf : PCP.BenSassonSudan.rsRandomnessBitsBound f ≤ f + 6 * (Nat.log 2 (f + 1) + 1) :=
      rsRandomnessBitsBound_le_add_six_log f f le_rfl
    have hsub : f - P.h + P.h = f := by omega
    simp only [m, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [eA]
      omega
    · dsimp [eB]
      omega
    · omega
  exact ⟨proofLen, m, V, hbound, hVacc⟩

/-- Binary specialisation of the shared-seed Section 5 verifier. -/
theorem exists_uniAlgCSP_binaryPCPPVerifier_sharedRandom
    (P : UniAlgCSP t d) {K : ℕ}
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (δ η : ℝ)
    (hinput :
      ∀ (A : Polynomial P.𝔽),
        A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
          ∃ z, P.inputConsistency K hK z (fun u => Polynomial.eval u A))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hdegreeSmall :
      ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
        (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) :
    let f := Module.finrank P.𝔹 P.𝔽
    let D := P.vanishingCarrier.card + P.fieldCarrier.card / 8
    let sA : ℝ → ℝ := fun z =>
      z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3))
    let sB : ℝ → ℝ := fun z =>
      min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)
    let lower : ℝ := min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
    ∃ (proofLen randomExponent : ℕ),
      randomExponent ≤ 3 * f + 11 + 12 * (Nat.log 2 (f + 1) + 1) ∧
      Nonempty (@PCP.BGHSV04.PCPPVerifier Unit K
        (PCP.BGHSV04.binaryProofLength f proofLen) 1
        (PCP.BGHSV04.binaryQueryCount f (FieldCSP.fieldCSPQueryCount 65 66 d))
        (Fin (2 ^ randomExponent)) inferInstance
        (fun _ y => P.Accepts' K hK
          (fun i => PCP.BGHSV04.eccFinTwoToBool (y i))) δ (1 - lower)) := by
  obtain ⟨proofLen, randomExponent, V, hbound, -⟩ :=
    exists_uniAlgCSP_mixedPCPPVerifier_sharedRandom P cBits hcBits hslack ht hK
      hKpos δ η hinput haff hdegreeSmall
  have hBinary := PCP.BGHSV05.binaryPCPPVerifier_of_mixed V (Module.finrank_pos)
  let f := Module.finrank P.𝔹 P.𝔽
  exact ⟨proofLen, randomExponent, hbound, ⟨by simpa [f] using hBinary⟩⟩

/-! ### The proof-length budget

Theorem 2.5 of the paper bounds the proof length as well as the randomness.  The Section 5 proof
tape is the `FieldCSP.fieldProofSlot` layout over the two child proof oracles, so a proof-length
bound follows from bounds on the two children's proof indices.  Both are `2 ^ f * poly f`:

* the assignment child's structured proof index has `8 * |L0| * |L1| = 8 * 2 ^ f` partial-oracle
  coordinates, `|L1| * rsProofSizeBound (P.h + 3)` row coordinates, and no column coordinates;
* the vanishing child's proof index is `|carrier| ⊕ (rsVerifierFamily f _ _).ProofIndex`, bounded
  by `2 ^ f + rsProofSizeBound f`.

The numeric majorants below are collected first. -/

/-- Uniform form of `PCP.BenSassonSudan.rsProofSizeBound_le_two_pow_mul_poly`, valid at every
dimension: below the recursion threshold the recursive proof is empty. -/
theorem rsProofSizeBound_le_two_pow_mul_succ_pow (k : ℕ) :
    PCP.BenSassonSudan.rsProofSizeBound k ≤ 4096 * 2 ^ k * (k + 1) ^ 4 := by
  by_cases hk : 6 < k
  · refine (PCP.BenSassonSudan.rsProofSizeBound_le_two_pow_mul_poly k hk).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
  · rw [PCP.BenSassonSudan.rsProofSizeBound_of_le_six k (by omega)]
    exact Nat.zero_le _

/-- Splitting the ambient dimension across the two structured subgroups. -/
theorem two_pow_mul_two_pow_sub_eq {h f : ℕ} (hhf : h ≤ f) :
    2 ^ h * 2 ^ (f - h) = 2 ^ f := by
  rw [← pow_add]
  congr 1
  omega

/-- The row part of the assignment child's structured proof index: `|L1|` rows, each of size at
most `rsProofSizeBound (P.h + 3)`. -/
theorem rowBranch_card_le {h f : ℕ} (hhf : h + 10 ≤ f) :
    2 ^ (f - h) * PCP.BenSassonSudan.rsProofSizeBound (h + 3) ≤ 32768 * (2 ^ f * (f + 1) ^ 4) := by
  have hstep := rsProofSizeBound_le_two_pow_mul_succ_pow (h + 3)
  have hpoly : (h + 3 + 1) ^ 4 ≤ (f + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hsplit : 2 ^ h * 2 ^ (f - h) = 2 ^ f := two_pow_mul_two_pow_sub_eq (by omega)
  calc
    2 ^ (f - h) * PCP.BenSassonSudan.rsProofSizeBound (h + 3)
        ≤ 2 ^ (f - h) * (4096 * 2 ^ (h + 3) * (h + 3 + 1) ^ 4) :=
      Nat.mul_le_mul_left _ hstep
    _ ≤ 2 ^ (f - h) * (4096 * 2 ^ (h + 3) * (f + 1) ^ 4) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpoly)
    _ = 32768 * (2 ^ h * 2 ^ (f - h)) * (f + 1) ^ 4 := by
      rw [pow_add]
      ring
    _ = 32768 * (2 ^ f * (f + 1) ^ 4) := by rw [hsplit, mul_assoc]

/-- Final linear step of the assignment child's proof-length bound: `C` counts the structured
proof index, `R` its row part, `a = 2 ^ f` the field size and `A = 2 ^ f * (f+1) ^ 4` the
proof-length scale. -/
theorem assignment_proofBound_arith {C R A a : ℕ}
    (hC : C ≤ 8 * a + R) (hR : R ≤ 32768 * A) (haA : a ≤ A) (ha : 1 ≤ a) :
    C + 1 ≤ 65536 * A := by omega

/-- Final linear step of the vanishing child's proof-length bound. -/
theorem vanishing_proofBound_arith {C R A a : ℕ}
    (hC : C ≤ a + R) (hR : R ≤ 4096 * A) (haA : a ≤ A) :
    C ≤ 65536 * A := by omega

/-- Final linear step of the assembled Section 5 proof-length bound: the `fieldProofSlot` layout
holds two copies of the input slot together with the two child proof oracles. -/
theorem section5_proofBound_arith {C a X Y A : ℕ}
    (hC : C ≤ a + (X + (a + Y))) (hX : X ≤ 65536 * A) (hY : Y ≤ 65536 * A) (haA : a ≤ A) :
    C ≤ 262144 * A := by omega

/-- The proof-length scale dominates the field size. -/
theorem two_pow_le_two_pow_mul_succ_pow (f : ℕ) :
    2 ^ f ≤ 2 ^ f * (f + 1) ^ 4 :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos f))

/-- The assignment child's proof oracle has at most `65536 * 2 ^ f * (f + 1) ^ 4` coordinates.

The three summands of `PCP.BenSassonSudan.structuredProofIndex` are the partial bivariate oracle
(`8 * |L0| * |L1| = 8 * 2 ^ f` points), the `|L1| = 2 ^ (f - P.h)` recursive row proofs (each of
size at most `PCP.BenSassonSudan.rsProofSizeBound (P.h + 3)`), and the column proofs, which are
empty here.  The trailing `⊕ Unit` is the top-coefficient slot. -/
theorem structuredProofIndex_sum_unit_card_le
    (P : UniAlgCSP t d) [CharP P.𝔽 2] [Fintype (↥P.H.toAddSubgroup)]
    (L1 L00 : AddSubgroup P.𝔽) [Fintype L1] [Fintype L00]
    (extra u v : P.𝔽)
    (RowIndex : L1 → Type) [∀ β : L1, Fintype (RowIndex β)]
    (hL0 : P.H.toAddSubgroup ≤ L00)
    (hinf : P.H.toAddSubgroup ⊓ L1 = ⊥)
    (hL00 : L00 = P.H.toAddSubgroup ⊔ AddSubgroup.closure ({u} : Set P.𝔽) ⊔
      AddSubgroup.closure ({v} : Set P.𝔽))
    (hu : u ∉ P.H.toAddSubgroup)
    (hv : v ∉ P.H.toAddSubgroup ⊔ AddSubgroup.closure ({u} : Set P.𝔽))
    (hextra : extra ∉ L00)
    (hcard0 : Fintype.card P.H.toAddSubgroup = 2 ^ P.h)
    (hcard1 : Fintype.card L1 = 2 ^ (Module.finrank P.𝔹 P.𝔽 - P.h))
    (hcard00 : Fintype.card L00 = 2 ^ (P.h + 2))
    (hrow : ∀ β : L1, Fintype.card (RowIndex β) ≤ PCP.BenSassonSudan.rsProofSizeBound (P.h + 3))
    (hhf : P.h + 10 ≤ Module.finrank P.𝔹 P.𝔽) :
    Fintype.card (PCP.BenSassonSudan.structuredProofIndex P.H.toAddSubgroup L1 L00 extra RowIndex
        (fun _ : L00 => Empty) ⊕ Unit) ≤
      65536 * 2 ^ Module.finrank P.𝔹 P.𝔽 * (Module.finrank P.𝔹 P.𝔽 + 1) ^ 4 := by
  classical
  have hstruct :=
    PCP.BenSassonSudan.structuredProofIndex_card_le_eight_mul_card_L0_mul_card_L1
      P.H.toAddSubgroup L1 L00 extra RowIndex (fun _ : L00 => Empty) hL0 hinf u v hL00 hu hv
      hextra (PCP.BenSassonSudan.rsProofSizeBound (P.h + 3)) 0 hrow (fun _ => by simp)
  rw [hcard0, hcard1, hcard00, Nat.mul_assoc 8,
    two_pow_mul_two_pow_sub_eq (h := P.h) (f := Module.finrank P.𝔹 P.𝔽) (by omega),
    Nat.mul_zero, Nat.add_zero] at hstruct
  rw [Fintype.card_sum, Fintype.card_unit, Nat.mul_assoc]
  exact assignment_proofBound_arith hstruct (rowBranch_card_le (by omega))
    (two_pow_le_two_pow_mul_succ_pow _) Nat.one_le_two_pow

/-! ### The paper's `log T + O(log log T)` target

Sharing the seed replaces the *sum* of the four source exponents by their
maximum, which is `3 * f + O(log f)`; the remaining factor of three comes from
the two child verifiers themselves, not from the assembly:

* the assignment child is built by `UniAlgCSP.exists_assignment_top_verifier`
  from `PCP.BenSassonSudan.structuredRecursiveRandom L1 L00 Rand = Bool × (L1 × Rand) ×
  (L00 × Rand)`, which carries the child seed twice (once per case) and
  pads both cases to the common child carrier
  `structuredRecursiveBitTape (rsRandomnessBitsBound (P.h+3)) ×
  structuredColumnCoordinates`;
* the vanishing child is built by `PCP.BenSassonSudan.vanishingPCPPVerifier`, whose carrier
  is the product `Rand × S` of the inner Reed–Solomon seed with the sampled
  quotient-identity point.

Both soundness proofs are again four-way/two-way case splits over marginals, so the same
balanced-map argument applies one level down:
`PCP.BenSassonSudan.structuredBranchTapePCPPVerifier_at_degree_succ` gives the assignment
child a bit tape on which each case samples only its own randomness, and
`PCP.BenSassonSudan.vanishingSeedPCPPVerifier` gives the vanishing child a shared seed.  The
statements below restate those results for the Section 5 CSP, for use in
`exists_uniAlgCSP_mixedPCPPVerifier_logRandom`. -/

/-- The Section 5 assignment child on a canonical seed of `f + O(log f)` bits.

Proved by `UniAlgCSP.exists_assignment_top_verifier_sharedSeed`: the one-step
structured recursion is rebuilt on the bit tape
`PCP.BenSassonSudan.structuredRecursiveBitTape (max ((f - P.h) +
(rsRandomnessBitsBound (P.h+3) + 1)) ((P.h+2) + (f - P.h)))`, so each case of the test
samples only its own index and its own child randomness instead of padding both
cases to a common child carrier. -/
theorem exists_assignment_child_sharedRandom
    (P : UniAlgCSP t d) (cBits : ℕ)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽) (ht : 0 < t) :
    let : CharP P.𝔽 2 := P.charP_field_of_pos ht
    let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    let f := Module.finrank P.𝔹 P.𝔽
    ∃ (PA : Type) (hPA : Fintype PA) (eA : ℕ),
      eA ≤ f + 12 * (Nat.log 2 (f + 1) + 1) ∧
      Nonempty (@PCP.BenSassonSudan.PCPPVerifier P.fieldCarrier PA P.𝔽
        inferInstance inferInstance hPA inferInstance inferInstance
        65 (Fin (2 ^ eA)) inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
        (fun z : ℝ =>
          z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)))) :=
  P.exists_assignment_top_verifier_sharedSeed cBits hslack ht

/-- The Section 5 assignment child on a canonical seed of `f + O(log f)` bits, together with an
explicit bound on its number of proof coordinates.

This repeats the construction of `UniAlgCSP.exists_assignment_top_verifier_sharedSeed` and
additionally reads the proof-index cardinality off
`PCP.BenSassonSudan.structuredProofIndex_card_le_eight_mul_card_L0_mul_card_L1`: the partial
oracle occupies `8 * |L0| * |L1| = 8 * 2 ^ f` coordinates, each of the `|L1| = 2 ^ (f - P.h)` rows
occupies at most `PCP.BenSassonSudan.rsProofSizeBound (P.h + 3)` coordinates, and the column part
is empty. -/
theorem exists_assignment_child_sharedRandom_proofBound
    (P : UniAlgCSP t d) (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽) (ht : 0 < t) :
    let : CharP P.𝔽 2 := P.charP_field_of_pos ht
    let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    let f := Module.finrank P.𝔹 P.𝔽
    ∃ (PA : Type) (hPA : Fintype PA) (eA : ℕ),
      eA ≤ f + 12 * (Nat.log 2 (f + 1) + 1) ∧
      @Fintype.card PA hPA ≤ 65536 * 2 ^ f * (f + 1) ^ 4 ∧
      Nonempty (@PCP.BenSassonSudan.PCPPVerifier P.fieldCarrier PA P.𝔽
        inferInstance inferInstance hPA inferInstance inferInstance
        65 (Fin (2 ^ eA)) inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
        (fun z : ℝ =>
          z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)))) := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  dsimp only
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) P.𝔽 := ZMod.algebra (R := P.𝔽) 2
  let : Fintype (↥P.H.toAddSubgroup) := Fintype.ofFinite _
  obtain ⟨L1, L00, u, v, extra, hsup, hinf, hcardNat, hL1card, hL00card, hdiv,
      hL00, hu, hv, hextra⟩ := P.exists_assignment_fixed_geometry cBits hslack ht
  let : Fintype L1 := Fintype.ofFinite _
  let : Fintype L00 := Fintype.ofFinite _
  let : Fintype (↥(P.H.toAddSubgroup ⊔ L1)) := Fintype.ofFinite _
  have hcard0 : Fintype.card P.H.toAddSubgroup = 2 ^ P.h := by
    rw [Fintype.card_eq_nat_card]
    exact hcardNat
  have hdiv' : 8 ∣ Fintype.card L1 := by
    rw [Fintype.card_eq_nat_card]
    exact hdiv
  have hcardPos : 0 < Fintype.card L1 := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcol8 : 8 ≤ Fintype.card L1 := Nat.le_of_dvd hcardPos hdiv'
  have hcard1 : Fintype.card L1 = 2 ^ (Module.finrank P.𝔹 P.𝔽 - P.h) := by
    rw [Fintype.card_eq_nat_card]
    exact hL1card
  have hcard00 : Fintype.card L00 = 2 ^ (P.h + 2) := by
    calc
      Fintype.card L00 = Nat.card L00 := Fintype.card_eq_nat_card
      _ = 4 * 2 ^ P.h := hL00card
      _ = 2 ^ (P.h + 2) := by
        rw [pow_add]
        ring
  have hL0 : P.H.toAddSubgroup ≤ L00 := by
    rw [hL00]
    exact le_sup_left.trans le_sup_left
  have hcarrier :
      PCP.BenSassonSudan.parentCoordinates (P.H.toAddSubgroup ⊔ L1) = P.fieldCarrier :=
    P.assignment_parentCoordinates_eq_fieldCarrier L1 ht hsup
  obtain ⟨RowIndex, rowFintype, rowDecidableEq, hVtop, hrowBound⟩ :=
    P.exists_assignment_top_verifier_of_geometry_branchTape
      P.h P.H.toAddSubgroup L1 L00 extra u v hL0 hinf hL00 hu hv hextra
      hcard0 hcol8 (Module.finrank P.𝔹 P.𝔽 - P.h) (P.h + 2) hcard1 hcard00 ht
  let : ∀ β : L1, Fintype (RowIndex β) := rowFintype
  let : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
  rcases hVtop with ⟨V⟩
  rw [hcarrier] at V
  set eA : ℕ := P.assignmentSharedSeedExponent with heA
  have hcardTape :
      Fintype.card (PCP.BenSassonSudan.structuredRecursiveBitTape
        (max ((Module.finrank P.𝔹 P.𝔽 - P.h) +
            (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3) + 1))
          ((P.h + 2) + (Module.finrank P.𝔹 P.𝔽 - P.h)))) = 2 ^ eA := by
    rw [heA, UniAlgCSP.assignmentSharedSeedExponent]
    exact PCP.BenSassonSudan.structuredRecursiveBitTape_card _
  have : Nonempty (Fin (2 ^ eA)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  obtain ⟨p, hp⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := eA) hcardTape le_rfl
  refine ⟨PCP.BenSassonSudan.structuredProofIndex P.H.toAddSubgroup L1 L00 extra RowIndex
      (fun _ : L00 => Empty) ⊕ Unit, inferInstance, eA, ?_, ?_,
    ⟨PCP.BenSassonSudan.pcppVerifier_ofBalancedRandom p hp V⟩⟩
  · rw [heA]
    exact P.assignmentSharedSeedExponent_le (by omega)
  · exact structuredProofIndex_sum_unit_card_le P L1 L00 extra u v RowIndex hL0 hinf hL00
      hu hv hextra hcard0 hcard1 hcard00 hrowBound (by omega)

/-- The Section 5 vanishing child on a canonical seed of `f + O(log f)` bits.

Proved by `UniAlgCSP.exists_field_vanishingVerifier_sharedSeed`: the inner
Reed–Solomon seed and the sampled quotient-identity point are balanced images of
one canonical seed, and `PCP.BenSassonSudan.vanishingSeedSoundness` reruns the two-way case
split of `PCP.BenSassonSudan.vanishingSoundness` on that seed. -/
theorem exists_field_vanishing_child_sharedRandom
    (P : UniAlgCSP t d) (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽) (ht : 0 < t) :
    let : CharP P.𝔽 2 := P.charP_field_of_pos ht
    let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    let f := Module.finrank P.𝔹 P.𝔽
    ∃ (PB : Type) (hPB : Fintype PB) (eB : ℕ),
      eB ≤ f + 12 * (Nat.log 2 (f + 1) + 1) ∧
      Nonempty (@PCP.BenSassonSudan.PCPPVerifier P.fieldCarrier PB P.𝔽
        inferInstance inferInstance hPB inferInstance inferInstance
        66 (Fin (2 ^ eB)) inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
        (fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2))) :=
  P.exists_field_vanishingVerifier_sharedSeed cBits hcBits hslack ht

/-- The Section 5 vanishing child on a canonical seed of `f + O(log f)` bits, together with an
explicit bound on its number of proof coordinates.

This repeats the construction of `UniAlgCSP.exists_field_vanishingVerifier_sharedSeed` and
additionally reads the proof-index cardinality off the recursive Reed–Solomon family: the proof
oracle is `P.fieldCarrier ⊕ (rsVerifierFamily f _ _).ProofIndex`, whose two summands have
`2 ^ f` and at most `PCP.BenSassonSudan.rsProofSizeBound f` coordinates. -/
theorem exists_field_vanishing_child_sharedRandom_proofBound
    (P : UniAlgCSP t d) (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽) (ht : 0 < t) :
    let : CharP P.𝔽 2 := P.charP_field_of_pos ht
    let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    let f := Module.finrank P.𝔹 P.𝔽
    ∃ (PB : Type) (hPB : Fintype PB) (eB : ℕ),
      eB ≤ f + 12 * (Nat.log 2 (f + 1) + 1) ∧
      @Fintype.card PB hPB ≤ 65536 * 2 ^ f * (f + 1) ^ 4 ∧
      Nonempty (@PCP.BenSassonSudan.PCPPVerifier P.fieldCarrier PB P.𝔽
        inferInstance inferInstance hPB inferInstance inferInstance
        66 (Fin (2 ^ eB)) inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
        (fun z : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2))) := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  dsimp only
  let L : AddSubgroup P.𝔽 := ⊤
  let : Fintype L := Fintype.ofFinite L
  let f := Module.finrank P.𝔹 P.𝔽
  let H := P.vanishingCarrier
  have hLcard : Fintype.card L = Fintype.card P.𝔽 := by
    let e : L ≃ P.𝔽 :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by simp [L]⟩
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro x
          rfl }
    exact Fintype.card_congr e
  have hcard : Fintype.card L = 2 ^ f := by
    calc
      Fintype.card L = Fintype.card P.𝔽 := hLcard
      _ = Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 :=
        P.card_field_eq_pow_finrank
      _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
        rw [P.card_base_eq_two_of_pos ht]
  let d₀ := H.card + Fintype.card L / 8
  let F := PCP.BenSassonSudan.rsVerifierFamily f L hcard
  let : Fintype F.ProofIndex := F.proofFintype
  let : DecidableEq F.ProofIndex := F.proofDecidableEq
  have hS : (PCP.BenSassonSudan.parentCoordinates L).Nonempty :=
    ⟨PCP.BenSassonSudan.parentCoordinateEquiv L (0 : L),
      (PCP.BenSassonSudan.parentCoordinateEquiv L (0 : L)).property⟩
  let : Nonempty (PCP.BenSassonSudan.parentCoordinates L) :=
    ⟨PCP.BenSassonSudan.parentCoordinateEquiv L (0 : L)⟩
  have hLdiv : 0 < Fintype.card L / 8 := by
    have hend := P.fieldVerifier_degree_endpoints_of_pos cBits hcBits hslack ht
    have hfield : P.fieldCarrier.card = Fintype.card L := by
      rw [P.fieldCarrier_card]
      exact hLcard.symm
    have hbound : 2 ^ P.h + 1 ≤ Fintype.card L / 8 := by
      calc
        2 ^ P.h + 1 ≤ P.fieldCarrier.card / 8 := hend.1
        _ = Fintype.card L / 8 := by rw [hfield]
    exact lt_of_lt_of_le (by positivity) hbound
  have hHd : H.card < d₀ := by
    dsimp [d₀]
    omega
  have hV' : PCP.BenSassonSudan.PCPPVerifier (Index := PCP.BenSassonSudan.parentCoordinates L)
      (ProofIndex := F.ProofIndex) 64
      (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f))
      (PCP.BenSassonSudan.reedSolomonCode (PCP.BenSassonSudan.parentCoordinates L) (d₀ - H.card))
      (PCP.BenSassonSudan.rsFamilySoundness f) := by
    have hV : PCP.BenSassonSudan.PCPPVerifier (Index := PCP.BenSassonSudan.parentCoordinates L)
        (ProofIndex := F.ProofIndex) 64
        (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f))
        (PCP.BenSassonSudan.reedSolomonCode (PCP.BenSassonSudan.parentCoordinates L)
          (Fintype.card L / 8))
        (PCP.BenSassonSudan.rsFamilySoundness f) := F.verifier
    simpa [d₀, Nat.add_sub_cancel_left] using hV
  set eB : ℕ := P.vanishingSharedSeedExponent with heB
  have : Nonempty (Fin (2 ^ eB)) := ⟨⟨0, Nat.two_pow_pos eB⟩⟩
  have hcardTape :
      Fintype.card (PCP.BenSassonSudan.structuredRecursiveBitTape
        (PCP.BenSassonSudan.rsRandomnessBitsBound f)) =
        2 ^ (PCP.BenSassonSudan.rsRandomnessBitsBound f + 1) :=
    PCP.BenSassonSudan.structuredRecursiveBitTape_card _
  have hcardPts :
      Fintype.card (PCP.BenSassonSudan.parentCoordinates L) = 2 ^ f := by
    rw [Fintype.card_coe, PCP.BenSassonSudan.parentCoordinates_card, hcard]
  obtain ⟨pR, hpR⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := eB) hcardTape
      (by rw [heB]; exact le_max_left _ _)
  obtain ⟨pS, hpS⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := eB) hcardPts
      (by rw [heB]; exact le_max_right _ _)
  have hVseed :
      @PCP.BenSassonSudan.PCPPVerifier
        (PCP.BenSassonSudan.parentCoordinates L)
        (PCP.BenSassonSudan.parentCoordinates L ⊕ F.ProofIndex)
        P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        66 (Fin (2 ^ eB)) inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode (PCP.BenSassonSudan.parentCoordinates L) H d₀)
        (fun δ : ℝ => min (PCP.BenSassonSudan.rsFamilySoundness f (δ / 2)) (δ / 2)) :=
    PCP.BenSassonSudan.vanishingSeedPCPPVerifier (PCP.BenSassonSudan.parentCoordinates L) H d₀ hHd hS
      pR pS hpR hpS hV'
  have hcarrier : PCP.BenSassonSudan.parentCoordinates L = P.fieldCarrier := by
    apply Finset.ext
    intro z
    change z ∈ ((PCP.BenSassonSudan.parentCoordinates L : Finset P.𝔽) : Set P.𝔽) ↔
      z ∈ (P.fieldCarrier : Set P.𝔽)
    rw [PCP.BenSassonSudan.parentCoordinates_coe]
    simp [L, UniAlgCSP.fieldCarrier]
  have hd₀ : d₀ = P.vanishingCarrier.card + P.fieldCarrier.card / 8 := by
    have hfield : P.fieldCarrier.card = Fintype.card L := by
      rw [P.fieldCarrier_card]
      exact hLcard.symm
    rw [hfield]
  rw [hcarrier, hd₀] at hVseed
  have hfieldCard : P.fieldCarrier.card = 2 ^ Module.finrank P.𝔹 P.𝔽 :=
    P.fieldCarrier_card_eq_pow_finrank_of_pos ht
  have hproofCard : @Fintype.card F.ProofIndex F.proofFintype ≤
      PCP.BenSassonSudan.rsProofSizeBound (Module.finrank P.𝔹 P.𝔽) := F.proofIndexCard
  refine ⟨P.fieldCarrier ⊕ F.ProofIndex, inferInstance, eB,
    by rw [heB]; exact P.vanishingSharedSeedExponent_le, ?_, ⟨hVseed⟩⟩
  rw [Fintype.card_sum, Fintype.card_coe, hfieldCard, Nat.mul_assoc]
  refine vanishing_proofBound_arith (a := 2 ^ Module.finrank P.𝔹 P.𝔽) le_rfl ?_
    (two_pow_le_two_pow_mul_succ_pow _)
  refine hproofCard.trans ?_
  rw [← Nat.mul_assoc]
  exact rsProofSizeBound_le_two_pow_mul_succ_pow _

/-- The Section 5 verifier with the paper's randomness `f + O(log f)`, i.e.
`log₂ T + O(log log T)` once `2 ^ f` is the proof-length scale.  This is the
randomness budget of Theorem 2.5 of the paper: all four random sources are balanced images of
one canonical seed, and both child verifiers run on a seed of `f + O(log f)` bits.

The proof length is bounded too, by `262144 * 2 ^ f * (f + 1) ^ 4`: the `fieldProofSlot` layout
holds two copies of the `2 ^ f` input slot together with the two child proof oracles, each of which
has at most `65536 * 2 ^ f * (f + 1) ^ 4` coordinates
(`exists_assignment_child_sharedRandom_proofBound`,
`exists_field_vanishing_child_sharedRandom_proofBound`).  Since the randomness exponent is
`r = f + 12 * (log₂ (f+1) + 1)` we have `2 ^ r ≥ 2 ^ f * (f + 1) ^ 12`, so this is
inside the bound `proofLen ≤ 2 ^ r * q` of Theorem 2.5. -/
theorem exists_uniAlgCSP_mixedPCPPVerifier_logRandom
    (P : UniAlgCSP t d) {K : ℕ}
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (δ η : ℝ)
    (hinput :
      ∀ (A : Polynomial P.𝔽),
        A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
          ∃ z, P.inputConsistency K hK z (fun u => Polynomial.eval u A))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hdegreeSmall :
      ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
        (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) :
    let f := Module.finrank P.𝔹 P.𝔽
    let D := P.vanishingCarrier.card + P.fieldCarrier.card / 8
    let sA : ℝ → ℝ := fun z =>
      z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3))
    let sB : ℝ → ℝ := fun z =>
      min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)
    let lower : ℝ := min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
    ∃ (proofLen randomExponent : ℕ)
      (V : @PCP.BGHSV04.MixedPCPPVerifier Unit K proofLen f
        (FieldCSP.fieldCSPQueryCount 65 66 d)
        (Fin (2 ^ randomExponent)) inferInstance
        (fun _ y => P.Accepts' K hK y) δ (1 - lower)),
      randomExponent ≤ f + 12 * (Nat.log 2 (f + 1) + 1) ∧
      proofLen ≤ 262144 * 2 ^ f * (f + 1) ^ 4 ∧
      ((∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
        (∃ v : P.𝔽, P.extract v = none) →
        ∀ (x : Unit) (R : Fin (2 ^ randomExponent)),
          Set.Nonempty {w | V.toQueryVerifier.acceptLocal x R w ∧
            V.toQueryVerifier.queryCompatible x R w}) := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let f := Module.finrank P.𝔹 P.𝔽
  obtain ⟨PA, hPA, eA, hboundA, hcardA, hVA⟩ :=
    exists_assignment_child_sharedRandom_proofBound P cBits hcBits hslack ht
  obtain ⟨PB, hPB, eB, hboundB, hcardB, hVB⟩ :=
    exists_field_vanishing_child_sharedRandom_proofBound P cBits hcBits hslack ht
  let : Fintype PA := hPA
  let : Fintype PB := hPB
  rcases hVA with ⟨VA⟩
  rcases hVB with ⟨VB⟩
  have hcard : Fintype.card P.𝔽 ≤ 2 ^ f := by
    rw [P.card_field_eq_pow_finrank, P.card_base_eq_two_of_pos ht]
  have hcarrierCard : Fintype.card P.fieldCarrier = 2 ^ f := by
    rw [Fintype.card_coe]
    simpa [f] using P.fieldCarrier_card_eq_pow_finrank_of_pos ht
  let m : ℕ := max eA (max eB f)
  have : Nonempty (Fin (2 ^ m)) := ⟨⟨0, Nat.two_pow_pos m⟩⟩
  have : Nonempty (Fin (2 ^ eA)) := ⟨⟨0, Nat.two_pow_pos eA⟩⟩
  have : Nonempty (Fin (2 ^ eB)) := ⟨⟨0, Nat.two_pow_pos eB⟩⟩
  obtain ⟨pA, hpA⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m)
      (Fintype.card_fin (2 ^ eA)) (le_max_left _ _)
  obtain ⟨pB, hpB⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m)
      (Fintype.card_fin (2 ^ eB)) ((le_max_left _ _).trans (le_max_right eA _))
  obtain ⟨pS, hpS⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m) hcarrierCard
      ((le_max_right _ _).trans (le_max_right eA _))
  obtain ⟨pI, hpI⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m) hcarrierCard
      ((le_max_right _ _).trans (le_max_right eA _))
  have hV := FieldCSP.mixedPCPPVerifier_of_children_sharedRandom
    (X := Unit) (qA := 65) (qB := 66) (cBits := cBits)
    (answerBits := f) (Rand := Fin (2 ^ m)) P hcBits hslack ht hK hKpos
    hcard VA VB pA pB pS pI hpA hpB hpS hpI δ η hinput haff hdegreeSmall
  obtain ⟨V, hVacc⟩ := hV
  refine ⟨Fintype.card (FieldCSP.fieldProofSlot P.fieldCarrier PA PB), m, V,
    by simp only [m, max_le_iff]; exact ⟨hboundA, hboundB, by omega⟩, ?_, hVacc⟩
  rw [FieldCSP.fieldProofSlot_card, hcarrierCard, Nat.mul_assoc]
  rw [Nat.mul_assoc] at hcardA hcardB
  exact section5_proofBound_arith le_rfl hcardA hcardB (two_pow_le_two_pow_mul_succ_pow f)

/-- `exists_uniAlgCSP_mixedPCPPVerifier_logRandom`, with a lower bound on `randomExponent`.
The construction takes `randomExponent := max eA (max eB f)` for the two child random-string
exponents `eA, eB` and the field width `f = Module.finrank P.𝔹 P.𝔽`, so `f ≤ randomExponent`.
This lets a caller derive `2 ≤ Fintype.card Rand` from `Module.finrank_pos`, which the hypothesis
`2 ≤ N` of `PCP.DinurReingold.exists_hittingSample_deviation_eventProb_le_of_target_deg` requires,
and hence apply
`PCP.BGHSV05.hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_target_deg`, which
amplifies the robust soundness of this verifier. -/
theorem exists_uniAlgCSP_mixedPCPPVerifier_logRandom_ge
    (P : UniAlgCSP t d) {K : ℕ}
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (δ η : ℝ)
    (hinput :
      ∀ (A : Polynomial P.𝔽),
        A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
          ∃ z, P.inputConsistency K hK z (fun u => Polynomial.eval u A))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hdegreeSmall :
      ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
        (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) :
    let f := Module.finrank P.𝔹 P.𝔽
    let D := P.vanishingCarrier.card + P.fieldCarrier.card / 8
    let sA : ℝ → ℝ := fun z =>
      z / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3))
    let sB : ℝ → ℝ := fun z =>
      min (PCP.BenSassonSudan.rsFamilySoundness f (z / 2)) (z / 2)
    let lower : ℝ := min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
    ∃ (proofLen randomExponent : ℕ)
      (V : @PCP.BGHSV04.MixedPCPPVerifier Unit K proofLen f
        (FieldCSP.fieldCSPQueryCount 65 66 d)
        (Fin (2 ^ randomExponent)) inferInstance
        (fun _ y => P.Accepts' K hK y) δ (1 - lower)),
      f ≤ randomExponent ∧
      randomExponent ≤ f + 12 * (Nat.log 2 (f + 1) + 1) ∧
      proofLen ≤ 262144 * 2 ^ f * (f + 1) ^ 4 ∧
      ((∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
        (∃ v : P.𝔽, P.extract v = none) →
        ∀ (x : Unit) (R : Fin (2 ^ randomExponent)),
          Set.Nonempty {w | V.toQueryVerifier.acceptLocal x R w ∧
            V.toQueryVerifier.queryCompatible x R w}) := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let f := Module.finrank P.𝔹 P.𝔽
  obtain ⟨PA, hPA, eA, hboundA, hcardA, hVA⟩ :=
    exists_assignment_child_sharedRandom_proofBound P cBits hcBits hslack ht
  obtain ⟨PB, hPB, eB, hboundB, hcardB, hVB⟩ :=
    exists_field_vanishing_child_sharedRandom_proofBound P cBits hcBits hslack ht
  let : Fintype PA := hPA
  let : Fintype PB := hPB
  rcases hVA with ⟨VA⟩
  rcases hVB with ⟨VB⟩
  have hcard : Fintype.card P.𝔽 ≤ 2 ^ f := by
    rw [P.card_field_eq_pow_finrank, P.card_base_eq_two_of_pos ht]
  have hcarrierCard : Fintype.card P.fieldCarrier = 2 ^ f := by
    rw [Fintype.card_coe]
    simpa [f] using P.fieldCarrier_card_eq_pow_finrank_of_pos ht
  let m : ℕ := max eA (max eB f)
  have : Nonempty (Fin (2 ^ m)) := ⟨⟨0, Nat.two_pow_pos m⟩⟩
  have : Nonempty (Fin (2 ^ eA)) := ⟨⟨0, Nat.two_pow_pos eA⟩⟩
  have : Nonempty (Fin (2 ^ eB)) := ⟨⟨0, Nat.two_pow_pos eB⟩⟩
  obtain ⟨pA, hpA⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m)
      (Fintype.card_fin (2 ^ eA)) (le_max_left _ _)
  obtain ⟨pB, hpB⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m)
      (Fintype.card_fin (2 ^ eB)) ((le_max_left _ _).trans (le_max_right eA _))
  obtain ⟨pS, hpS⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m) hcarrierCard
      ((le_max_right _ _).trans (le_max_right eA _))
  obtain ⟨pI, hpI⟩ :=
    PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := m) hcarrierCard
      ((le_max_right _ _).trans (le_max_right eA _))
  have hV := FieldCSP.mixedPCPPVerifier_of_children_sharedRandom
    (X := Unit) (qA := 65) (qB := 66) (cBits := cBits)
    (answerBits := f) (Rand := Fin (2 ^ m)) P hcBits hslack ht hK hKpos
    hcard VA VB pA pB pS pI hpA hpB hpS hpI δ η hinput haff hdegreeSmall
  obtain ⟨V, hVacc⟩ := hV
  refine ⟨Fintype.card (FieldCSP.fieldProofSlot P.fieldCarrier PA PB), m, V,
    le_trans (le_max_right eB f) (le_max_right eA _),
    by simp only [m, max_le_iff]; exact ⟨hboundA, hboundB, by omega⟩, ?_, hVacc⟩
  rw [FieldCSP.fieldProofSlot_card, hcarrierCard, Nat.mul_assoc]
  rw [Nat.mul_assoc] at hcardA hcardB
  exact section5_proofBound_arith le_rfl hcardA hcardB (two_pow_le_two_pow_mul_succ_pow f)

/-! ### The soundness gap is never bounded below by an absolute constant

For this construction `lower = Ω(1)` is false, and the two bounds below prove it: the third
component of the aggregate caps `lower` by the probability that a uniformly sampled field-carrier
point is one of the `K` input locations, and the first component divides by the
Reed–Solomon recursion normalisation `704 ^ rsRecursionDepth (P.h + 3)`, which is
`poly (P.h)`. -/

/-- The Section 5 soundness gap as an explicit function of the two numerical
parameters, matching the `lower` of `exists_uniAlgCSP_mixedPCPPVerifier` and its variants above. -/
def section5Lower {t d : ℕ} (P : UniAlgCSP t d) (K : ℕ) (δ η : ℝ) : ℝ :=
  min (η / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)))
    (min (min (PCP.BenSassonSudan.rsFamilySoundness (Module.finrank P.𝔹 P.𝔽) (η / 2)) (η / 2))
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
            (Fintype.card P.𝔽 : ℝ)))))

/-- The Section 5 gap is at most its first (assignment-child) term. -/
theorem section5Lower_le_normalization {t d : ℕ} (P : UniAlgCSP t d)
    (K : ℕ) (δ η : ℝ) :
    section5Lower P K δ η ≤
      η / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)) :=
  min_le_left _ _

/-- The Section 5 gap is at most its input-sampling term `(K / |fieldCarrier|) * δ - η`. -/
theorem section5Lower_le_inputRatio {t d : ℕ} (P : UniAlgCSP t d)
    (K : ℕ) (δ η : ℝ) :
    section5Lower P K δ η ≤
      ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- Quantitative obstruction to `lower = Ω(1)`: whenever the Section 5 gap is
positive it is already below the input-sampling ratio divided by the
Reed–Solomon recursion normalisation.  Since `Fintype.card P.fieldCarrier =
2 ^ f` is the proof-length scale and `704 ^ rsRecursionDepth (P.h + 3)` is
`poly (P.h)`, this is `O(K * δ / (2 ^ f * poly f))`, never `Ω(1)`. -/
theorem section5Lower_lt_inputRatio_div_normalization
    {t d : ℕ} (P : UniAlgCSP t d) (K : ℕ) (δ η : ℝ)
    (hpos : 0 < section5Lower P K δ η) :
    section5Lower P K δ η <
      (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ) /
        (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)) := by
  have hden0 : (0 : ℝ) < 704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3) := by
    positivity
  have hηpos : 0 < η := by
    have h3 : 0 < η / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)) :=
      lt_of_lt_of_le hpos (section5Lower_le_normalization P K δ η)
    by_contra hcon
    have hle : η / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hcon) (le_of_lt hden0)
    linarith
  have h2 := section5Lower_le_inputRatio P K δ η
  have hlt : η < ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ := by
    linarith
  have hden : (0 : ℝ) < 704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3) := by
    positivity
  calc
    section5Lower P K δ η ≤
        η / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)) :=
      section5Lower_le_normalization P K δ η
    _ < (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ) /
        (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)) := by
      exact div_lt_div_of_pos_right hlt hden

/-- For positive `z`, `rsFamilySoundness k z = z / 704 ^ rsRecursionDepth k`. -/
theorem rsFamilySoundness_of_pos (k : ℕ) {z : ℝ} (hz : 0 < z) :
    PCP.BenSassonSudan.rsFamilySoundness k z = z / (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth k := by
  unfold PCP.BenSassonSudan.rsFamilySoundness
  simp only [hz, ite_true]

/-- Matching positive bound: once the two slack conditions on `η` hold, the
Section 5 gap is at least `η` divided by the product of the two Reed–Solomon
recursion normalisations.  Together with
`section5Lower_lt_inputRatio_div_normalization` this pins the gap at
`Θ(η / polylog)`; it is never `Ω(1)`, and `η` is itself capped by the
input-sampling ratio. -/
theorem section5Lower_ge_div_normalizations
    {t d : ℕ} (P : UniAlgCSP t d) (K : ℕ) (δ η : ℝ) (hη : 0 < η)
    (hinputBound : 2 * η ≤ ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ)
    (hdegreeBound : ((d + 1 : ℕ) : ℝ) * η +
        ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : ℝ) /
          (Fintype.card P.𝔽 : ℝ) ≤ 1 - η) :
    η / (1408 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3) *
        (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (Module.finrank P.𝔹 P.𝔽)) ≤
      section5Lower P K δ η := by
  set dA := PCP.BenSassonSudan.rsRecursionDepth (P.h + 3) with hdA
  set dF := PCP.BenSassonSudan.rsRecursionDepth (Module.finrank P.𝔹 P.𝔽) with hdF
  have hpowA : (1 : ℝ) ≤ (704 : ℝ) ^ dA := one_le_pow₀ (by norm_num)
  have hpowF : (1 : ℝ) ≤ (704 : ℝ) ^ dF := one_le_pow₀ (by norm_num)
  set Q : ℝ := 1408 * (704 : ℝ) ^ dA * (704 : ℝ) ^ dF with hQ
  have hQpos : 0 < Q := by
    rw [hQ]
    positivity
  have hQone : (1 : ℝ) ≤ Q := by
    rw [hQ]
    nlinarith [hpowA, hpowF]
  have hsmall : η / Q ≤ η := by
    calc
      η / Q ≤ η / 1 := by
        gcongr
      _ = η := by ring
  have hA : η / Q ≤ η / (704 * (704 : ℝ) ^ dA) := by
    have hle : 704 * (704 : ℝ) ^ dA ≤ Q := by
      rw [hQ]
      nlinarith [hpowA, hpowF]
    gcongr
  have hB : η / Q ≤ η / 2 / (704 : ℝ) ^ dF := by
    have hle : 2 * (704 : ℝ) ^ dF ≤ Q := by
      rw [hQ]
      nlinarith [hpowA, hpowF]
    have hrw : η / 2 / (704 : ℝ) ^ dF = η / (2 * (704 : ℝ) ^ dF) := by
      rw [div_div]
    rw [hrw]
    gcongr
  have hhalf : η / Q ≤ η / 2 := by
    have h2 : (2 : ℝ) ≤ Q := by
      rw [hQ]
      nlinarith [hpowA, hpowF]
    gcongr
  have hηhalf : (0 : ℝ) < η / 2 := by linarith
  unfold section5Lower
  rw [rsFamilySoundness_of_pos _ hηhalf]
  refine le_min hA (le_min (le_min hB hhalf) (le_min ?_ ?_))
  · linarith
  · linarith

end
end
end PCP.BGHSV05
