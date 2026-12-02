import PCP.GoldreichSudan.CorollaryA4.Encoding
import CslibFrontier.Computability.Circuit.Boolean.Minterms

namespace PCP.GoldreichSudan

open PCP.HarshaSudan
open Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

noncomputable section

open scoped Classical in
theorem exists_a4FieldImageMask
    {F : Type*} [Field F] [Fintype F] {f a : ℕ} [NeZero a]
    (hF : Fintype.card F = 2 ^ f) (hfit : f ≤ a) :
    ∃ (s : Finset (Fin a)) (value : Answer a), ∀ bits : Answer a,
      algBitAnswerFinEquiv a bits ∈ Set.range (a4FieldAnswerEmbedding hF.le hfit) ↔
        ∀ j ∈ s, bits j = value j := by
  let s := Finset.univ.filter (fun i : Fin a => f ≤ i.val)
  have hinverse (chunk : Answer f) :
      algBitEncodeField hF.le (algBitDecodeField F f chunk) = chunk := by
    have hlt : (algBitAnswerFinEquiv f chunk).val < Fintype.card F := by
      rw [hF]
      exact (algBitAnswerFinEquiv f chunk).isLt
    apply (algBitAnswerFinEquiv f).injective
    simp only [algBitEncodeField, Equiv.apply_symm_apply,
      algBitDecodeField, dite_eq_left hlt]
    apply Fin.ext
    simp
  have hguard (bits : Answer a) :
      algBitAnswerFinEquiv a bits ∈ Set.range (a4FieldAnswerEmbedding hF.le hfit) ↔
        ∀ i ∈ s, bits i = false := by
    rw [a4FieldAnswerEmbedding_mem_range_iff]
    simp only [a4FieldAnswerEncode, a4FieldAnswerDecode, hinverse, funext_iff]
    constructor
    · intro h i hi
      have hnot : ¬ i.val < f := Nat.not_lt.mpr (Finset.mem_filter.mp hi).2
      have hbit := h i
      simp only [answerPad, dite_eq_right hnot] at hbit
      exact hbit.symm
    · intro h i
      by_cases hi : i.val < f
      · simp [answerPad, hi, answerPrefix]
      · have hzero := h i (by simp [s]; omega)
        simp [answerPad, hi, hzero]
  exact ⟨s, fun _ => false, hguard⟩

open scoped Classical in
theorem exists_a4PolynomialImageMask
    {F : Type*} [Field F] [Fintype F] {v d f a : ℕ} [NeZero a]
    (hF : Fintype.card F = 2 ^ f) (hfit : (d + 1) ^ v * f ≤ a) :
    ∃ (s : Finset (Fin a)) (value : Answer a), ∀ bits : Answer a,
      algBitAnswerFinEquiv a bits ∈ Set.range (a4PolynomialAnswerEmbedding hF.le hfit) ↔
        ∀ j ∈ s, bits j = value j := by
  let N := (d + 1) ^ v
  let T := N * f
  let slot := (hsCoefficientBoxFinEquiv v d).symm
  let pair (i : Fin a) (hi : i.val < T) : Fin N × Fin f :=
    finProdFinEquiv.symm ⟨i.val, hi⟩
  let keep (i : Fin a) : Prop :=
    if hi : i.val < T then (∑ k, ((slot (pair i hi).1) k : ℕ)) ≤ d else False
  let value : Answer a := fun i =>
    if hi : i.val < T then algBitEncodeField hF.le (0 : F) (pair i hi).2 else false
  let s := Finset.univ.filter (fun i => ¬ keep i)
  have hinverse (chunk : Answer f) :
      algBitEncodeField hF.le (algBitDecodeField F f chunk) = chunk := by
    have hlt : (algBitAnswerFinEquiv f chunk).val < Fintype.card F := by
      rw [hF]
      exact (algBitAnswerFinEquiv f chunk).isLt
    apply (algBitAnswerFinEquiv f).injective
    simp only [algBitEncodeField, Equiv.apply_symm_apply,
      algBitDecodeField, dite_eq_left hlt]
    apply Fin.ext
    simp
  have hround (bits : Answer a) (i : Fin a) :
      a4PolynomialAnswerEncode hF.le hfit (a4PolynomialAnswerDecode F hfit bits) i =
        if keep i then bits i else value i := by
    rw [a4PolynomialAnswerEncode_decode]
    by_cases hi : i.val < T
    · have hpair : finProdFinEquiv (pair i hi) = (⟨i.val, hi⟩ : Fin T) :=
        finProdFinEquiv.apply_symm_apply _
      simp only [answerPad]
      rw [dite_eq_left hi, ← hpair, answerFlatten_apply]
      by_cases hs : (∑ k, ((slot (pair i hi).1) k : ℕ)) ≤ d
      · have hk : keep i := by
          simp only [keep, dite_eq_left hi]
          exact hs
        rw [ite_eq_left hs, hinverse, answerFlatten_symm_apply, hpair, ite_eq_left hk]
        rfl
      · have hk : ¬ keep i := by
          simp only [keep, dite_eq_left hi]
          exact hs
        rw [ite_eq_right hs, ite_eq_right hk]
        simp only [value, dite_eq_left hi]
        rfl
    · simp only [answerPad]
      rw [dite_eq_right hi]
      simp only [keep, ite_false, value, dite_eq_right hi]
  have hguard (bits : Answer a) :
      algBitAnswerFinEquiv a bits ∈ Set.range (a4PolynomialAnswerEmbedding hF.le hfit) ↔
        ∀ i ∈ s, bits i = value i := by
    rw [a4PolynomialAnswerEmbedding_mem_range_iff, funext_iff]
    simp_rw [hround]
    constructor
    · intro h i hi
      have hk : ¬ keep i := (Finset.mem_filter.mp hi).2
      have hbit := h i
      rw [ite_eq_right hk] at hbit
      exact hbit.symm
    · intro h i
      by_cases hk : keep i
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk]
        exact (h i (by simp [s, hk])).symm
  exact ⟨s, value, hguard⟩

/-- Test the fixed answer bits with a balanced conjunction of literals. -/
theorem exists_a4FrontierFixedBitsCircuit {a : ℕ}
    (s : Finset (Fin a)) (value : Answer a) :
    ∃ c : Cslib.Circuits.Circuit signature a 1,
      (∀ bits : Answer a, c.eval interpretation bits 0 =
        decide (∀ i ∈ s, bits i = value i)) ∧
      c.size ≤ 2 * s.card + 1 := by
  classical
  let l := s.toList.map (Formula.literal value)
  refine ⟨(Formula.andList l).toCircuit, ?_, ?_⟩
  · intro bits
    apply Bool.eq_iff_iff.mpr
    simp [l, circuit_simps, List.all_eq_true]
  · simp only [circuit_simps]
    by_cases hl : l = []
    · simp [hl]
    · have hsum (is : List (Fin a)) :
          ((is.map (Formula.literal value)).map Cslib.Circuits.Formula.size).sum ≤ is.length := by
        induction is with
        | nil => simp
        | cons i is ih =>
          have hi : (Formula.literal value i).size ≤ 1 := by
            unfold Formula.literal
            split <;> simp
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      have hsum' : (l.map Cslib.Circuits.Formula.size).sum ≤ l.length := by
        simpa only [l, List.length_map] using hsum s.toList
      have hlen : l.length = s.card := by simp [l]
      have h := Formula.size_andList_add_one hl
      omega

open scoped Classical in
/-- If `|F| = 2^f` and `f ≤ a`, membership of an `a`-bit answer in the image of
`a4FieldAnswerEmbedding` is decided by a circuit of size at most `2 * a + 1`. -/
theorem exists_a4FieldFrontierImageCircuit
    {F : Type*} [Field F] [Fintype F] {f a : ℕ} [NeZero a]
    (hF : Fintype.card F = 2 ^ f) (hfit : f ≤ a) :
    ∃ c : Cslib.Circuits.Circuit signature a 1,
      (∀ bits : Answer a, c.eval interpretation bits 0 =
        decide (algBitAnswerFinEquiv a bits ∈ Set.range (a4FieldAnswerEmbedding hF.le hfit))) ∧
      c.size ≤ 2 * a + 1 := by
  obtain ⟨s, value, hguard⟩ := exists_a4FieldImageMask hF hfit
  obtain ⟨c, heval, hsize⟩ := exists_a4FrontierFixedBitsCircuit s value
  refine ⟨c, fun bits => (heval bits).trans (Bool.decide_congr (hguard bits).symm), ?_⟩
  have hs : s.card ≤ a := by simpa using Finset.card_le_univ s
  omega

open scoped Classical in
/-- If `|F| = 2^f` and `(d+1)^v f ≤ a`, membership of an `a`-bit answer in the image of
`a4PolynomialAnswerEmbedding` is decided by a circuit of size at most `2 * a + 1`, which tests the
chunks of monomials of total degree above `d` and the padding bits. -/
theorem exists_a4PolynomialFrontierImageCircuit
    {F : Type*} [Field F] [Fintype F] {v d f a : ℕ} [NeZero a]
    (hF : Fintype.card F = 2 ^ f) (hfit : (d + 1) ^ v * f ≤ a) :
    ∃ c : Cslib.Circuits.Circuit signature a 1,
      (∀ bits : Answer a, c.eval interpretation bits 0 =
        decide (algBitAnswerFinEquiv a bits ∈
          Set.range (a4PolynomialAnswerEmbedding hF.le hfit))) ∧
      c.size ≤ 2 * a + 1 := by
  obtain ⟨s, value, hguard⟩ := exists_a4PolynomialImageMask hF hfit
  obtain ⟨c, heval, hsize⟩ := exists_a4FrontierFixedBitsCircuit s value
  refine ⟨c, fun bits => (heval bits).trans (Bool.decide_congr (hguard bits).symm), ?_⟩
  have hs : s.card ≤ a := by simpa using Finset.card_le_univ s
  omega

end
end PCP.GoldreichSudan
