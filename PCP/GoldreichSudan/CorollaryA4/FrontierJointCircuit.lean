import PCP.GoldreichSudan.CorollaryA4.FrontierGuardedCircuits

namespace PCP.GoldreichSudan

open PCP.HarshaSudan
open Cslib.Circuits Cslib.Circuits.Boolean
open scoped Classical

noncomputable section

/-- The joint Stage-III circuit uses the same point answer in both guarded predicates. -/
theorem exists_a4JointFrontierCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q f a selectorBits : ℕ} [NeZero f] [NeZero a]
    (I : RGapPCSInstance F r m b q) (ht : 0 < I.t) (hr : 1 ≤ r)
    [Nonempty ↥(degreeLEPolynomialFinset F 2 I.d)]
    [Nonempty ↥(degreeLEPolynomialFinset F 3 (r * I.d))]
    (R₁ R₂ : RGapPCSModuloRand F m selectorBits)
    (hF : Fintype.card F = 2 ^ f) (hf : f ≤ a)
    (hp₁ : (I.d + 1) ^ 2 * f ≤ a)
    (hp₂ : (r * I.d + 1) ^ 3 * f ≤ a) :
    let N₁ := (I.d + 1) ^ 2
    let N₂ := (r * I.d + 1) ^ 3
    let S := I.s * (4 * N₂ + 1)
    let B₁ := (4 * N₁ + 1) * ((f + 4) * 2 ^ (f + f)) + 5 * 2 ^ (f + f)
    let B₂ := (4 * N₂ + 1) * ((f + 4) * 2 ^ (f + f)) +
      (S * ((f + 4) * 2 ^ (f + f)) + 5 * 2 ^ f) + 5 * 2 ^ (f + f + 1)
    ∃ c : Cslib.Circuits.Circuit signature (3 * a) 1,
      (∀ bits : Answer (3 * a),
        let answers := (answerFlatten 3 a).symm bits
        let x := algBitAnswerFinEquiv a (answers 0)
        let y := algBitAnswerFinEquiv a (answers 1)
        let z := algBitAnswerFinEquiv a (answers 2)
        c.eval interpretation bits 0 = decide (
          (x ∈ Set.range (a4FieldAnswerEmbedding hF.le hf) ∧
            y ∈ Set.range (a4PolynomialAnswerEmbedding hF.le hp₁) ∧
            (rGapPCSModuloVerifier I ht hr selectorBits).V₁ R₁
              (decodeAlphabet (a4FieldAnswerEmbedding hF.le hf) x)
              (decodeAlphabet (a4PolynomialAnswerEmbedding hF.le hp₁) y)) ∧
          (x ∈ Set.range (a4FieldAnswerEmbedding hF.le hf) ∧
            z ∈ Set.range (a4PolynomialAnswerEmbedding hF.le hp₂) ∧
            (rGapPCSModuloVerifier I ht hr selectorBits).V₂ R₂
              (decodeAlphabet (a4FieldAnswerEmbedding hF.le hf) x)
              (decodeAlphabet (a4PolynomialAnswerEmbedding hF.le hp₂) z)))) ∧
      c.size ≤ B₁ + B₂ + 8 * a + 38 := by
  obtain ⟨c₁, he₁, hs₁⟩ := exists_a4ComponentOneFrontierCircuit I ht hr R₁ hF hf hp₁
  obtain ⟨c₂, he₂, hs₂⟩ := exists_a4ComponentTwoFrontierCircuit I ht hr R₂ hF hf hp₂
  let verdict := frontierTableCircuit (m := 1) fun (b : Answer 2) _ => b 0 && b 1
  let selectRow (j : Fin 3) : Fin (a + a) → Fin (3 * a) := Fin.addCases
    (fun i => finProdFinEquiv ((0 : Fin 3), i))
    (fun i => finProdFinEquiv (j, i))
  let s₁ := c₁.comp (Cslib.Circuits.Circuit.wiring signature (selectRow 1))
  let s₂ := c₂.comp (Cslib.Circuits.Circuit.wiring signature (selectRow 2))
  refine ⟨verdict.comp (s₁.append s₂), ?_, ?_⟩
  · intro bits
    simp only [verdict, s₁, s₂, circuit_simps, Function.comp_def, eval_frontierTableCircuit]
    change (c₁.eval interpretation (fun i => bits (selectRow 1 i)) 0 &&
      c₂.eval interpretation (fun i => bits (selectRow 2 i)) 0) = _
    rw [he₁, he₂]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, selectRow, Fin.addCases_left,
      Fin.addCases_right]
    rfl
  · have hv : verdict.size ≤ 20 := size_frontierTableCircuit_le _
    simp only [s₁, s₂, circuit_simps, Nat.zero_add]
    omega

end
end PCP.GoldreichSudan
