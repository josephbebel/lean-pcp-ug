import PCP.GoldreichSudan.CorollaryA4.FrontierJointCircuit
import PCP.GoldreichSudan.CorollaryA4.AnalyticSchedule

namespace PCP.GoldreichSudan

open PCP.HarshaSudan
open Cslib.Circuits.Boolean
open scoped Classical

noncomputable section

/-- The Frontier joint circuit fits the uniform Corollary A.4 budget. -/
theorem a4JointFrontierCost_polynomial {r d s f a : ℕ}
    (ha : 1 ≤ a) (hf : f ≤ a) (hq : 2 ^ f ≤ a)
    (hN₁ : (d + 1) ^ 2 ≤ a) (hN₂ : (r * d + 1) ^ 3 ≤ a) (hs : s ≤ a) :
    let N₁ := (d + 1) ^ 2
    let N₂ := (r * d + 1) ^ 3
    let S := s * (4 * N₂ + 1)
    let B₁ := (4 * N₁ + 1) * ((f + 4) * 2 ^ (f + f)) + 5 * 2 ^ (f + f)
    let B₂ := (4 * N₂ + 1) * ((f + 4) * 2 ^ (f + f)) +
      (S * ((f + 4) * 2 ^ (f + f)) + 5 * 2 ^ f) + 5 * 2 ^ (f + f + 1)
    B₁ + B₂ + 8 * a + 38 ≤ 1000 * a ^ 6 := by
  let cost := (a + 4) * (a * a)
  calc
    _ ≤ (4 * a + 1) * cost + 5 * (a * a) +
      ((4 * a + 1) * cost + (a * (4 * a + 1) * cost + 5 * a) +
        5 * (a * a * 2)) + 8 * a + 38 := by
      dsimp only [cost]
      simp only [pow_add, pow_one]
      gcongr
    _ ≤ _ := by
      have h12 : a ≤ a ^ 2 := Nat.le_self_pow (by omega) a
      have h23 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right ha (by omega)
      have h34 : a ^ 3 ≤ a ^ 4 := Nat.pow_le_pow_right ha (by omega)
      have h45 : a ^ 4 ≤ a ^ 5 := Nat.pow_le_pow_right ha (by omega)
      have h56 : a ^ 5 ≤ a ^ 6 := Nat.pow_le_pow_right ha (by omega)
      dsimp only [cost]
      ring_nf
      omega

/-- Under the quadratic schedule of Corollary A.4, the joint Stage-III predicate has a decision
circuit of size at most `1000*a^6` that retains all three common-answer image guards. -/
theorem exists_a4ScheduledJointFrontierCircuit
    {H F : Type*} [Field H] [Fintype H] [CharP H 2]
    [Field F] [Fintype F] [Algebra H F] [DecidableEq F]
    {C N mm headroom A r ambient c₀ c₁ e q f selectorBits : ℕ} [NeZero f]
    {δ τ μ : ℝ} {p : Polynomial (ZMod 2)}
    (D : CorollaryA4AnalyticScheduleData C N mm headroom A r ambient c₀ c₁ e
      δ τ μ p H F)
    (I : RGapPCSInstance F r ambient D.b q) (ht : 0 < I.t) (hr : 1 ≤ r)
    [Nonempty ↥(degreeLEPolynomialFinset F 2 I.d)]
    [Nonempty ↥(degreeLEPolynomialFinset F 3 (r * I.d))]
    (R₁ R₂ : RGapPCSModuloRand F ambient selectorBits)
    (hF : Fintype.card F = 2 ^ f) :
    let a := (D.b + 2) ^ 6 * f
    let fits := rGapPCS_coefficientTapes_fit I.d_le D.repetitions_le_budget f
    ∃ c : Cslib.Circuits.Circuit signature (3 * a) 1,
      (∀ bits : Answer (3 * a),
        let answers := (answerFlatten 3 a).symm bits
        let x := algBitAnswerFinEquiv a (answers 0)
        let y := algBitAnswerFinEquiv a (answers 1)
        let z := algBitAnswerFinEquiv a (answers 2)
        c.eval interpretation bits 0 = decide (
          (x ∈ Set.range (a4FieldAnswerEmbedding hF.le fits.1) ∧
            y ∈ Set.range (a4PolynomialAnswerEmbedding hF.le fits.2.1) ∧
            (rGapPCSModuloVerifier I ht hr selectorBits).V₁ R₁
              (decodeAlphabet (a4FieldAnswerEmbedding hF.le fits.1) x)
              (decodeAlphabet (a4PolynomialAnswerEmbedding hF.le fits.2.1) y)) ∧
          (x ∈ Set.range (a4FieldAnswerEmbedding hF.le fits.1) ∧
            z ∈ Set.range (a4PolynomialAnswerEmbedding hF.le fits.2.2) ∧
            (rGapPCSModuloVerifier I ht hr selectorBits).V₂ R₂
              (decodeAlphabet (a4FieldAnswerEmbedding hF.le fits.1) x)
              (decodeAlphabet (a4PolynomialAnswerEmbedding hF.le fits.2.2) z)))) ∧
      c.size ≤ 1000 * a ^ 6 := by
  let a := (D.b + 2) ^ 6 * f
  have fits := rGapPCS_coefficientTapes_fit I.d_le D.repetitions_le_budget f
  have hfpos : 1 ≤ f := NeZero.pos f
  have hscale : (D.b + 2) ^ 6 ≤ a := by
    have h := Nat.mul_le_mul_left ((D.b + 2) ^ 6) hfpos
    simp only [Nat.mul_one] at h
    exact h
  have hb : D.b ≤ a := by
    have hpow : D.b + 2 ≤ (D.b + 2) ^ 6 := Nat.le_self_pow (by omega) _
    omega
  have hinner : Nat.card H ≤ D.b := by
    have h := D.query_budget
    simp only [gapPCSQueryCount] at h
    nlinarith
  have hfield : 2 ^ f ≤ a := by
    calc
      2 ^ f = Fintype.card F := hF.symm
      _ = Nat.card F := Nat.card_eq_fintype_card.symm
      _ = Nat.card H ^ 2 := D.card_quadratic
      _ ≤ D.b ^ 2 := Nat.pow_le_pow_left hinner 2
      _ ≤ (D.b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (D.b + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a := hscale
  have hN₁ : (I.d + 1) ^ 2 ≤ a := by nlinarith [fits.2.1]
  have hN₂ : (r * I.d + 1) ^ 3 ≤ a := by nlinarith [fits.2.2]
  obtain ⟨c, heval, hsize⟩ := exists_a4JointFrontierCircuit I ht hr R₁ R₂
    hF fits.1 fits.2.1 fits.2.2
  refine ⟨c, heval, ?_⟩
  exact hsize.trans (a4JointFrontierCost_polynomial (by omega) fits.1 hfield hN₁ hN₂
    (I.s_le.trans hb))

end
end PCP.GoldreichSudan
