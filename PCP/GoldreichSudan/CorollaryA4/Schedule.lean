import PCP.HarshaSudan.AP.FieldSchedule
import PCP.HarshaSudan.VerifierSizes

/-!
# The field schedule for Corollary A.4

Corollary A.4 of Goldreich–Sudan applies Lemmas A.2 and A.3 (from Harsha–Sudan) over a field
whose size depends on the input length `n`. This file constructs these fields. For a fixed number
`mm` of blocks, the binary dimension `⌈log₂ (C n)⌉` is rounded up to a multiple `mm * e`; a
primitive irreducible polynomial of degree `e` over `F₂` gives the inner field `H = GF(2^e)`, and
its quadratic extension is the outer field `F = GF(2^(2e))`
(`exists_corollaryA4QuadraticFieldSchedule`).

The hypothesis `(2 · headroom)^mm ≤ C n` is the paper's premise `(b / m)^m ≥ n` up to constants:
it makes `H` large enough for the degree coefficient of Lemma A.2. The hypotheses on
`Nat.clog 2 (C n)` are the large-input conditions that give the margin for the order of the
primitive root. The fields themselves are constructed in the proof.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

/-- If `mm * e < L + mm`, then `(2^(2e))^mm ≤ 2^(2(L + mm))`. With `L = ⌈log₂ (C n)⌉` this is the
power-of-two form of the estimate `n^(2 + O(1/mm))` on the outer field size in Corollary A.4. -/
theorem quadraticRoutePowerBound {L mm e : ℕ}
    (hroute : mm * e < L + mm) :
    (2 ^ (e * 2)) ^ mm ≤ 2 ^ (2 * (L + mm)) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  calc
    (e * 2) * mm = 2 * (mm * e) := by ring
    _ ≤ 2 * (L + mm) := Nat.mul_le_mul_left 2 (Nat.le_of_lt hroute)

/-- **The field schedule of Corollary A.4.** For input length `n` and block count `mm`, under the
hypotheses on `Nat.clog 2 (C n)` and `headroom`, there are `e > 0`, a monic irreducible
polynomial `p` of degree `e` over `F₂` with `H = F₂[X]/(p)` and `F` the quadratic extension of
`H`, embeddings `H → H` and `H → F`, four distinct elements `tag` of `H` (the first two nonzero),
`mm + 4` distinct points of `F`, and a bound `b`, such that:

* `|H| = 2^e`, `|F| = 2^(2e) = |H|²`, `2 · headroom ≤ |H|` and `C n ≤ |H|^mm`;
* the root of `p` has order greater than `5 mm e`, and `mm e < ⌈log₂ (C n)⌉ + mm`;
* `b` bounds the degree, query count and circuit size of the Harsha–Sudan reduction for every
  degree or circuit size within `headroom`, and the degree stays below `|F|`;
* `|F|^mm ≤ 2^(2(⌈log₂ (C n)⌉ + mm))`, the bound on the field size used in Corollary A.4.
-/
theorem exists_corollaryA4QuadraticFieldSchedule
    (C n mm headroom : ℕ) (hC : 0 < C) (hn : 2 ≤ n) (hmm : 0 < mm)
    (hlog : 16 ≤ Nat.clog 2 (C * n))
    (hfit : 2 * (mm * Nat.clog 2 (Nat.clog 2 (C * n))) ≤
      Nat.clog 2 (C * n))
    (hheadroom : (2 * headroom) ^ mm ≤ C * n) :
    ∃ (e : ℕ) (p : Polynomial (ZMod 2)) (hpmonic : p.Monic)
        (hpirr : Irreducible p),
      letI : Fact (Irreducible p) := ⟨hpirr⟩
      let H := AdjoinRoot p
      letI : Fintype H :=
        Module.fintypeOfFintype (AdjoinRoot.powerBasis hpmonic.ne_zero).basis
      letI : CharP H 2 :=
        charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := p)) 2
      let F := FiniteField.Extension H 2 2
      ∃ (iotaRoot : H →+* H) (iota : H →+* F)
          (tag : Fin 4 → H) (fs : Fin (mm + 4) → F) (b : ℕ),
        0 < e ∧
        p.Monic ∧
        p.natDegree = e ∧
        p.natDegree = (mm * e) / mm ∧
        iotaRoot = RingHom.id H ∧
        iota = algebraMap H F ∧
        Function.Injective tag ∧
        tag 0 ≠ 0 ∧
        tag 1 ≠ 0 ∧
        Function.Injective fs ∧
        Nat.card H = 2 ^ e ∧
        Nat.card F = 2 ^ (e * 2) ∧
        Nat.card F = Nat.card H ^ 2 ∧
        Nat.card H < Nat.card F ∧
        2 * headroom ≤ Nat.card H ∧
        C * n ≤ Nat.card H ^ mm ∧
        mm ∣ mm * e ∧
        5 * (mm * e) < orderOf (AdjoinRoot.root p) ∧
        mm * e < Nat.clog 2 (C * n) + mm ∧
        mm + 4 ≤ Nat.card F ∧
        2 ≤ Nat.card F ∧
        b = max (headroom * Nat.card H + (mm + 3))
          (max (PCP.HarshaSudan.gapPCSQueryCount (mm + 2) (Nat.card H))
            ((mm + 4) * (headroom + 4 * Nat.card H + 10 * e + 16) + 5)) ∧
        (∀ psiDeg : ℕ,
          (psiDeg + 1) * (mm + 2) ≤ headroom →
            (psiDeg + 1) * (mm + 2) * Nat.card H + (mm + 3) ≤ b) ∧
        PCP.HarshaSudan.gapPCSQueryCount (mm + 2) (Nat.card H) ≤ b ∧
        (∀ spsi : ℕ, spsi ≤ headroom →
          PCP.HarshaSudan.gapPCSCircuitSizeBound (mm + 2) (Nat.card H) (Nat.card F) spsi ≤ b) ∧
        (∀ psiDeg : ℕ,
          (psiDeg + 1) * (mm + 2) ≤ headroom →
            (psiDeg + 1) * (mm + 2) * Nat.card H + (mm + 3) < Nat.card F) ∧
        Nat.card F ^ mm ≤
          2 ^ (2 * (Nat.clog 2 (C * n) + mm)) := by
  classical
  let L := Nat.clog 2 (C * n)
  obtain ⟨e, he, hLe, hcapacity, hroute⟩ :=
    PCP.HarshaSudan.exists_routeBlockExponent C n mm hC hn hmm
  have hmmL : mm ≤ L := by
    have hclogpos : 0 < Nat.clog 2 L := Nat.clog_pos (by norm_num) (by omega)
    nlinarith [Nat.mul_pos hmm hclogpos]
  have hblock : 2 * Nat.clog 2 L ≤ e := by
    apply Nat.le_of_mul_le_mul_left _ hmm
    calc
      mm * (2 * Nat.clog 2 L) = 2 * (mm * Nat.clog 2 L) := by ring
      _ ≤ L := by simpa [L] using hfit
      _ ≤ mm * e := hLe
  have hprimitive : 5 * (mm * e) < 2 ^ e - 1 :=
    PCP.HarshaSudan.primitiveMargin_of_routeBounds (by simpa [L] using hlog)
      hroute hmmL hblock
  obtain ⟨p, hpmonic, hpirr, hpdeg, hcardH, hrootOrder⟩ :=
    PCP.HarshaSudan.exists_primitiveIrreduciblePolynomial e he
  letI : Fact (Irreducible p) := ⟨hpirr⟩
  let H := AdjoinRoot p
  have hp0 : p ≠ 0 := hpmonic.ne_zero
  letI : Fintype H :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis hp0).basis
  letI : CharP H 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := p)) 2
  let F := FiniteField.Extension H 2 2
  letI : Fintype F := Fintype.ofFinite F
  have hcardHFintype : Fintype.card H = 2 ^ e := by
    rw [← Nat.card_eq_fintype_card]
    simpa [H] using hcardH
  have htagCard : 5 ≤ Fintype.card H := by
    rw [hcardHFintype]
    have hmme : 0 < mm * e := Nat.mul_pos hmm he
    omega
  obtain ⟨tag, htag, htag0, htag1⟩ :=
    PCP.HarshaSudan.exists_fourNonzeroTags H htagCard
  let iotaRoot : H →+* H := RingHom.id H
  let iota : H →+* F := algebraMap H F
  obtain ⟨fs, hfs, hcardF⟩ :=
    PCP.HarshaSudan.exists_outerEvaluationPoints_of_primitiveMargin mm e 2 hmm he p
      hpmonic hpdeg hprimitive
  have hcardH' : Nat.card H = 2 ^ e := by simpa [H] using hcardH
  have hpdegDiv : p.natDegree = (mm * e) / mm := by
    rw [hpdeg, Nat.mul_div_cancel_left e hmm]
  have hcardF' : Nat.card F = 2 ^ (e * 2) := by simpa [F, H] using hcardF
  have hcardSquare : Nat.card F = Nat.card H ^ 2 := by
    rw [hcardF', hcardH', ← pow_mul]
  have hHltF : Nat.card H < Nat.card F := by
    rw [hcardH', hcardF']
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  have hheadroomInner : 2 * headroom ≤ Nat.card H := by
    rw [hcardH']
    apply (Nat.pow_le_pow_iff_left hmm.ne').mp
    calc
      (2 * headroom) ^ mm ≤ C * n := hheadroom
      _ ≤ 2 ^ (mm * e) := hcapacity
      _ = (2 ^ e) ^ mm := by rw [← pow_mul, Nat.mul_comm]
  have hcapacityInner : C * n ≤ Nat.card H ^ mm := by
    rw [hcardH', ← pow_mul]
    simpa [Nat.mul_comm] using hcapacity
  have hwidth : mm + 4 ≤ Nat.card F := by
    simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective fs hfs
  have hFtwo : 2 ≤ Nat.card F := by
    rw [hcardF']
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ e * 2 by omega)
  let b := max (headroom * Nat.card H + (mm + 3))
    (max (PCP.HarshaSudan.gapPCSQueryCount (mm + 2) (Nat.card H))
      ((mm + 4) * (headroom + 4 * Nat.card H + 10 * e + 16) + 5))
  have hdegreeBudget : ∀ psiDeg : ℕ,
      (psiDeg + 1) * (mm + 2) ≤ headroom →
        (psiDeg + 1) * (mm + 2) * Nat.card H + (mm + 3) ≤ b := by
    intro psiDeg hpsi
    apply le_trans _ (Nat.le_max_left _ _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_right (Nat.card H) hpsi) (mm + 3)
  have hqueryBudget :
      PCP.HarshaSudan.gapPCSQueryCount (mm + 2) (Nat.card H) ≤ b := by
    exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hlogF : Nat.log 2 (Nat.card F - 1) ≤ e * 2 := by
    rw [hcardF']
    calc
      Nat.log 2 (2 ^ (e * 2) - 1) ≤ Nat.log 2 (2 ^ (e * 2)) :=
        Nat.log_mono_right (Nat.sub_le _ _)
      _ = e * 2 := Nat.log_pow (by norm_num) (e * 2)
  have hcircuitBudget : ∀ spsi : ℕ, spsi ≤ headroom →
      PCP.HarshaSudan.gapPCSCircuitSizeBound (mm + 2) (Nat.card H) (Nat.card F) spsi ≤ b := by
    intro spsi hspsi
    apply le_trans _ ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
    simp only [PCP.HarshaSudan.gapPCSCircuitSizeBound]
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    omega
  have hdegreeHeadroom : ∀ psiDeg : ℕ,
      (psiDeg + 1) * (mm + 2) ≤ headroom →
        (psiDeg + 1) * (mm + 2) * Nat.card H + (mm + 3) < Nat.card F := by
    intro psiDeg hpsi
    have hcoef : 2 * ((psiDeg + 1) * (mm + 2)) ≤ Nat.card H :=
      (Nat.mul_le_mul_left 2 hpsi).trans hheadroomInner
    have hmmGap : mm + 3 < Nat.card H := by
      rw [hcardH']
      have hmme : 0 < mm * e := Nat.mul_pos hmm he
      nlinarith
    rw [hcardSquare]
    have hcoefLt : (psiDeg + 1) * (mm + 2) < Nat.card H := by omega
    calc
      (psiDeg + 1) * (mm + 2) * Nat.card H + (mm + 3) <
          (psiDeg + 1) * (mm + 2) * Nat.card H + Nat.card H :=
        Nat.add_lt_add_left hmmGap _
      _ = ((psiDeg + 1) * (mm + 2) + 1) * Nat.card H := by ring
      _ ≤ Nat.card H * Nat.card H :=
        Nat.mul_le_mul_right (Nat.card H) (Nat.succ_le_of_lt hcoefLt)
      _ = Nat.card H ^ 2 := by ring
  have hpower : Nat.card F ^ mm ≤ 2 ^ (2 * (L + mm)) := by
    rw [hcardF']
    exact quadraticRoutePowerBound hroute
  refine ⟨e, p, hpmonic, hpirr, iotaRoot, iota, tag, fs, b, he, hpmonic, hpdeg,
    hpdegDiv, rfl, rfl,
    htag, htag0, htag1, hfs, hcardH', hcardF', hcardSquare, hHltF,
    hheadroomInner, hcapacityInner, dvd_mul_right mm e, ?_, hroute, hwidth, hFtwo,
    rfl, hdegreeBudget, hqueryBudget, hcircuitBudget, hdegreeHeadroom, ?_⟩
  · rw [hrootOrder]
    exact hprimitive
  · simpa [L] using hpower

end

end
end PCP.GoldreichSudan
