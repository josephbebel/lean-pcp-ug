import PCP.GoldreichSudan.CorollaryA4.FrontierImageCircuits
import PCP.GoldreichSudan.GapPCSFrontierCircuit

namespace PCP.GoldreichSudan

open PCP.HarshaSudan
open Cslib.Circuits Cslib.Circuits.Boolean
open scoped Classical

noncomputable section

/-- Compiles the Corollary A.4 image guards around a raw point/coefficient predicate.
The supplied raw circuit is used on prefix wires; no behavior is assumed off the image. -/
theorem exists_a4GuardedFrontierPredicateCircuit
    {F : Type*} [Field F] [Fintype F] {v d f a : ℕ}
    [NeZero f] [NeZero a] [Nonempty ↥(degreeLEPolynomialFinset F v d)]
    (hF : Fintype.card F = 2 ^ f)
    (hf : f ≤ a) (hp : (d + 1) ^ v * f ≤ a)
    (V : F → ↥(degreeLEPolynomialFinset F v d) → Prop)
    (raw : Cslib.Circuits.Circuit signature (f + (d + 1) ^ v * f) 1)
    (hraw : ∀ x : Answer f, ∀ y : Answer ((d + 1) ^ v * f),
      raw.eval interpretation (Fin.append x y) 0 =
        decide (V (algBitDecodeField F f x)
          ⟨decodeHSCoefficientBox (fun e : HSCoefficientBox v d =>
            algBitDecodeField F f ((answerFlatten ((d + 1) ^ v) f).symm y
              (hsCoefficientBoxFinEquiv v d e))),
            (mem_degreeLEPolynomialFinset _).mpr (totalDegree_decodeHSCoefficientBox_le _)⟩)) :
    ∃ c : Cslib.Circuits.Circuit signature (a + a) 1,
      (∀ bits : Answer (a + a),
        let x := algBitAnswerFinEquiv a (fun i => bits (Fin.castAdd a i))
        let y := algBitAnswerFinEquiv a (fun i => bits (Fin.natAdd a i))
        c.eval interpretation bits 0 = decide (
          x ∈ Set.range (a4FieldAnswerEmbedding hF.le hf) ∧
          y ∈ Set.range (a4PolynomialAnswerEmbedding hF.le hp) ∧
          V (decodeAlphabet (a4FieldAnswerEmbedding hF.le hf) x)
            (decodeAlphabet (a4PolynomialAnswerEmbedding hF.le hp) y))) ∧
      c.size ≤ raw.size + 4 * a + 9 := by
  let T := (d + 1) ^ v * f
  obtain ⟨cf, hef, hsf⟩ := exists_a4FieldFrontierImageCircuit hF hf
  obtain ⟨cp, hep, hsp⟩ := exists_a4PolynomialFrontierImageCircuit hF hp
  obtain ⟨cc, hec, hsc⟩ :=
    exists_a4FrontierFixedBitsCircuit (Finset.univ : Finset (Fin 3)) (fun _ => true)
  let selectRaw : Fin (f + T) → Fin (a + a) := Fin.addCases
    (fun i => Fin.castAdd a (Fin.castLE hf i))
    (fun i => Fin.natAdd a (Fin.castLE hp i))
  let sf := cf.comp (Cslib.Circuits.Circuit.wiring signature (Fin.castAdd a : Fin a → _))
  let sp := cp.comp (Cslib.Circuits.Circuit.wiring signature (Fin.natAdd a : Fin a → _))
  let sr := raw.comp (Cslib.Circuits.Circuit.wiring signature selectRaw)
  refine ⟨cc.comp ((sf.append sp).append sr), ?_, ?_⟩
  · intro bits
    let u : Answer a := fun i => bits (Fin.castAdd a i)
    let w : Answer a := fun i => bits (Fin.natAdd a i)
    let rb := raw.eval interpretation (Fin.append (answerPrefix hf u) (answerPrefix hp w))
    have hselected : (fun i => bits (selectRaw i)) =
        Fin.append (answerPrefix hf u) (answerPrefix hp w) := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro i
        simp only [selectRaw, Fin.addCases_left]
        rw [Fin.append_left]
        rfl
      · intro i
        simp only [selectRaw, Fin.addCases_right, Fin.append_right, answerPrefix, w]
    have hall :
        ∀ i : Fin 3, Fin.append (Fin.append (cf.eval interpretation u)
          (cp.eval interpretation w)) rb i = true ↔
          ![cf.eval interpretation u 0, cp.eval interpretation w 0, rb 0] i = true := by
      intro i
      fin_cases i <;> rfl
    simp only [sf, sp, sr, circuit_simps, Function.comp_def, hec, Finset.mem_univ,
      true_implies]
    rw [hselected]
    change decide (∀ i : Fin 3, Fin.append (Fin.append (cf.eval interpretation u)
      (cp.eval interpretation w)) rb i = true) = _
    refine (Bool.decide_congr (show (∀ i : Fin 3, Fin.append (Fin.append (cf.eval interpretation u)
      (cp.eval interpretation w)) rb i = true) ↔
      cf.eval interpretation u 0 = true ∧ cp.eval interpretation w 0 = true ∧ rb 0 = true by
        simp only [hall, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          Fin.forall_fin_zero, and_true])).trans ?_
    rw [hef, hep]
    simp only [decide_eq_true_eq]
    have hrb : rb 0 = decide
        (V (a4FieldAnswerDecode F hf u) (a4PolynomialAnswerDecode F hp w)) :=
      hraw _ _
    rw [hrb]
    simp only [decide_eq_true_eq]
    apply Bool.decide_congr
    by_cases hu : algBitAnswerFinEquiv a u ∈ Set.range (a4FieldAnswerEmbedding hF.le hf)
    · by_cases hw : algBitAnswerFinEquiv a w ∈
          Set.range (a4PolynomialAnswerEmbedding hF.le hp)
      · have hdu : decodeAlphabet (a4FieldAnswerEmbedding hF.le hf)
            (algBitAnswerFinEquiv a u) = a4FieldAnswerDecode F hf u := by
          have hround := (a4FieldAnswerEmbedding_mem_range_iff hF.le hf u).mp hu
          have he : a4FieldAnswerEmbedding hF.le hf (a4FieldAnswerDecode F hf u) =
              algBitAnswerFinEquiv a u := congrArg (algBitAnswerFinEquiv a) hround
          rw [← he, decodeAlphabet_of_encode]
        have hdw : decodeAlphabet (a4PolynomialAnswerEmbedding hF.le hp)
            (algBitAnswerFinEquiv a w) = a4PolynomialAnswerDecode F hp w := by
          have hround := (a4PolynomialAnswerEmbedding_mem_range_iff hF.le hp w).mp hw
          have he : a4PolynomialAnswerEmbedding hF.le hp (a4PolynomialAnswerDecode F hp w) =
              algBitAnswerFinEquiv a w := congrArg (algBitAnswerFinEquiv a) hround
          rw [← he, decodeAlphabet_of_encode]
        change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
        rw [hdu, hdw]
      · exact iff_of_false (fun h => hw h.2.1) (fun h => hw h.2.1)
    · exact iff_of_false (fun h => hu h.1) (fun h => hu h.1)
  · simp only [sf, sp, sr, circuit_simps, Nat.zero_add]
    simp only [Finset.card_univ, Fintype.card_fin] at hsc
    omega

/-- The guarded Corollary A.4 plane-value predicate has a
polynomial-size circuit on two common-width answers, including malformed encodings. -/
theorem exists_a4ComponentOneFrontierCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q f a selectorBits : ℕ} [NeZero f] [NeZero a]
    (I : RGapPCSInstance F r m b q) (ht : 0 < I.t) (hr : 1 ≤ r)
    [Nonempty ↥(degreeLEPolynomialFinset F 2 I.d)]
    (R : RGapPCSModuloRand F m selectorBits)
    (hF : Fintype.card F = 2 ^ f)
    (hf : f ≤ a) (hp : (I.d + 1) ^ 2 * f ≤ a) :
    let N := (I.d + 1) ^ 2
    ∃ c : Cslib.Circuits.Circuit signature (a + a) 1,
      (∀ bits : Answer (a + a),
        let x := algBitAnswerFinEquiv a (fun i => bits (Fin.castAdd a i))
        let y := algBitAnswerFinEquiv a (fun i => bits (Fin.natAdd a i))
        c.eval interpretation bits 0 = decide (
          x ∈ Set.range (a4FieldAnswerEmbedding hF.le hf) ∧
          y ∈ Set.range (a4PolynomialAnswerEmbedding hF.le hp) ∧
          (rGapPCSModuloVerifier I ht hr selectorBits).V₁ R
            (decodeAlphabet (a4FieldAnswerEmbedding hF.le hf) x)
            (decodeAlphabet (a4PolynomialAnswerEmbedding hF.le hp) y))) ∧
      c.size ≤ (4 * N + 1) * ((f + 4) * 2 ^ (f + f)) + 5 * 2 ^ (f + f) + 4 * a + 9 := by
  obtain ⟨raw, heval, hsize⟩ :=
    exists_rGapPCSComponentOneFrontierCircuit I ht hr R hF
  obtain ⟨c, hc, hcs⟩ := exists_a4GuardedFrontierPredicateCircuit
    hF hf hp ((rGapPCSModuloVerifier I ht hr selectorBits).V₁ R) raw (by
      intro x y
      have h := heval (Fin.append x y)
      simp only [Fin.append_left, Fin.append_right] at h
      exact h)
  refine ⟨c, hc, ?_⟩
  omega

/-- The guarded Corollary A.4 variety/constraint predicate has a
polynomial-size circuit on two common-width answers, including malformed encodings. -/
theorem exists_a4ComponentTwoFrontierCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q f a selectorBits : ℕ} [NeZero f] [NeZero a]
    (I : RGapPCSInstance F r m b q) (ht : 0 < I.t) (hr : 1 ≤ r)
    [Nonempty ↥(degreeLEPolynomialFinset F 3 (r * I.d))]
    (R : RGapPCSModuloRand F m selectorBits)
    (hF : Fintype.card F = 2 ^ f)
    (hf : f ≤ a) (hp : (r * I.d + 1) ^ 3 * f ≤ a) :
    let N := (r * I.d + 1) ^ 3
    let S := I.s * (4 * N + 1)
    ∃ c : Cslib.Circuits.Circuit signature (a + a) 1,
      (∀ bits : Answer (a + a),
        let x := algBitAnswerFinEquiv a (fun i => bits (Fin.castAdd a i))
        let y := algBitAnswerFinEquiv a (fun i => bits (Fin.natAdd a i))
        c.eval interpretation bits 0 = decide (
          x ∈ Set.range (a4FieldAnswerEmbedding hF.le hf) ∧
          y ∈ Set.range (a4PolynomialAnswerEmbedding hF.le hp) ∧
          (rGapPCSModuloVerifier I ht hr selectorBits).V₂ R
            (decodeAlphabet (a4FieldAnswerEmbedding hF.le hf) x)
            (decodeAlphabet (a4PolynomialAnswerEmbedding hF.le hp) y))) ∧
      c.size ≤ (4 * N + 1) * ((f + 4) * 2 ^ (f + f)) +
        (S * ((f + 4) * 2 ^ (f + f)) + 5 * 2 ^ f) + 5 * 2 ^ (f + f + 1) + 4 * a + 9 := by
  obtain ⟨raw, heval, hsize⟩ :=
    exists_rGapPCSComponentTwoFrontierCircuit I ht hr R hF
  obtain ⟨c, hc, hcs⟩ := exists_a4GuardedFrontierPredicateCircuit
    hF hf hp ((rGapPCSModuloVerifier I ht hr selectorBits).V₂ R) raw (by
      intro x y
      have h := heval (Fin.append x y)
      simp only [Fin.append_left, Fin.append_right] at h
      exact h)
  refine ⟨c, hc, ?_⟩
  omega

end
end PCP.GoldreichSudan
