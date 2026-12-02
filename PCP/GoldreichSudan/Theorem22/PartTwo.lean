import PCP.GoldreichSudan.Headline
import PCP.GoldreichSudan.Theorem22.WindowDensity

/-!
# Goldreich–Sudan Theorem 2.2(2), including density

Part 2 of Theorem 2.2 of Goldreich–Sudan (*Locally Testable Codes and PCPs of Almost-Linear
Length*) with its density remark: for every `c > 1` there are binary linear codes of message
length `K` and block length below `K^c`, with relative distance at least `1/4` and a tester of
constant query complexity, for message lengths `K ∈ (N, (log N)^(2e) N]` for every large `N`.
The code family of `theorem22_part2_fixedSlack` is combined with the density theorem
`eventually_binary_message_dimension_window_dense` over the same field degrees, and the slack is
then sent to zero along `N`.
-/

namespace PCP.GoldreichSudan
section
open scoped BigOperators Topology
noncomputable section

/-- Theorem 2.2(2) with density, at a fixed slack. For every `c > 1` there is `e > 1` with positive
rejection coefficient `β = binaryUniformCoefficient (2e) (1/4096)` such that for every
`0 < γ < 1` and every large `N` there are `h`, `m ∈ [h², 2h²]`, a field `GF(2^{k''})` and lines `R`
for which the binary message code has message length `K ∈ (N, (log N)^(2e) N]`, is linear and
injective, has relative distance at least `1/4` and block length below `K^c`, and has a tester
with `2(2e + 1) + innerQueryCount (2e) + 3` queries rejecting words at distance `ε` with
probability at least `β ε - γ`. -/
theorem theorem22_part2_dense_fixedSlack (c : ℝ) (hc : 1 < c) :
    ∃ e : ℕ, 1 < e ∧
      0 < PartTwoSampledInner.binaryUniformCoefficient (2 * e) (1 / 4096) ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 →
      ∀ᶠ N : ℕ in Filter.atTop,
        ∃ h m : ℕ, h ^ 2 ≤ m ∧ m ≤ 2 * h ^ 2 ∧
          ∃ k'' : ℕ, ∃ hk'' : k'' ≠ 0,
            letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
            letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
            8192 * (h ^ 2) ^ e ≤ Fintype.card (GaloisField 2 k'') ∧
              Fintype.card (GaloisField 2 k'') < 16384 * (h ^ 2) ^ e ∧
              100000 * (2 * e + 1) ^ 3 ≤ Fintype.card (GaloisField 2 k'') ∧
              ∃ hdegree : ((h ^ 2) ^ e - 1) + 1 = h ^ (2 * e),
                N < Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' ∧
                ((Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' : ℕ) : ℝ) ≤
                  Real.log (N : ℝ) ^ (2 * e) * (N : ℝ) ∧
                ∃ n : ℕ, 0 < n ∧ ∃ R : Fin n → Line (GaloisField 2 k'') m,
                  (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
                      (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) γ ∧
                    Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
                      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10 ∧
                    IsLinearCode (binaryMessageCode (gfBasis k'' hk'') hdegree R) ∧
                    h ≤ Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' ∧
                    (binaryMessageCode (gfBasis k'' hk'') hdegree R).codewords =
                      binaryCodewordsFin (gfBasis k'' hk'') hdegree R ∧
                    Function.Injective (binaryMessageCode (gfBasis k'' hk'') hdegree R).encode ∧
                    (∀ x y : Fin (Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'') → ZMod 2,
                      x ≠ y → (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                        ((binaryMessageCode (gfBasis k'' hk'') hdegree R).encode x)
                        ((binaryMessageCode (gfBasis k'' hk'') hdegree R).encode y)) ∧
                    (∀ x y : Fin (Fintype.card (ExpLE m ((h ^ 2) ^ e - 1))) → GaloisField 2 k'',
                      x ≠ y → (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                        (binaryEncode (gfBasis k'' hk'') hdegree R
                          (msgPoly ((h ^ 2) ^ e - 1)
                            (fun a => x (Fintype.equivFin (ExpLE m ((h ^ 2) ^ e - 1)) a))))
                        (binaryEncode (gfBasis k'' hk'') hdegree R
                          (msgPoly ((h ^ 2) ^ e - 1)
                            (fun a => y (Fintype.equivFin (ExpLE m ((h ^ 2) ^ e - 1)) a))))) ∧
                    (Fintype.card
                        ((Fin n × MlAssign (GaloisField 2 k'') h (2 * e)) ×
                          (Fin k'' → ZMod 2)) : ℝ) <
                      ((Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' : ℕ) : ℝ) ^ c ∧
                    ∃ s : Finset (GaloisField 2 k''),
                      s.card = 2 * e + 1 ∧ 0 ∉ s ∧
                      ∃ (InnerRand : Type) (_ : Fintype InnerRand),
                        Nonempty (CodewordTester (ZMod 2)
                          (binaryCodewordsFin (gfBasis k'' hk'') hdegree R)
                          (2 * s.card + innerQueryCount (2 * e) + 3)
                          (BinaryMixedRand (GaloisField 2 k'') n h (2 * e) k''
                            (2 * s.card + innerQueryCount (2 * e))
                            (PartTwoSampledInner.SampledConcatRand R h (2 * e) InnerRand))
                          (fun ε => PartTwoSampledInner.binaryUniformCoefficient
                            (2 * e) (1 / 4096) * ε - γ)) := by
  classical
  obtain ⟨e, he, hbeta, hfamily⟩ := theorem22_part2_fixedSlack c hc
  refine ⟨e, he, hbeta, ?_⟩
  intro γ hγ hγ1
  obtain ⟨H, hfamily⟩ := Filter.eventually_atTop.mp (hfamily γ hγ hγ1)
  let kseq (h : ℕ) : ℕ :=
    if hh : H ≤ h then Classical.choose (hfamily h hh) else 1
  have hkseq : ∀ᶠ h : ℕ in Filter.atTop,
      0 < kseq h ∧ 2 ^ kseq h < 16384 * (h ^ 2) ^ e := by
    filter_upwards [Filter.eventually_ge_atTop H] with h hh
    dsimp [kseq]
    rw [dite_eq_left hh]
    obtain ⟨hk0, hdata⟩ := Classical.choose_spec (hfamily h hh)
    refine ⟨Nat.pos_of_ne_zero hk0, ?_⟩
    have hq := hdata.2.1
    rw [← Nat.card_eq_fintype_card, card_galoisField_two _ hk0] at hq
    exact hq
  filter_upwards [eventually_binary_message_dimension_window_dense e he kseq hkseq H]
    with N hdense
  obtain ⟨h, m, hh, hmLower, hmUpper, hNLower, hNUpper⟩ := hdense
  have hseq : kseq h = Classical.choose (hfamily h hh) := dite_eq_left hh
  rw [hseq] at hNLower hNUpper
  let k'' := Classical.choose (hfamily h hh)
  obtain ⟨hk'', hqLower, hqUpper, hinner, hdegree, hcodes⟩ :=
    Classical.choose_spec (hfamily h hh)
  let : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
  let : DecidableEq (GaloisField 2 k'') := Classical.decEq _
  have hmessageSize : Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) =
      Nat.choose (m + ((h ^ 2) ^ e - 1)) m := by
    rw [card_expLE]
    exact Nat.choose_symm_add.symm
  rw [← hmessageSize] at hNLower hNUpper
  refine ⟨h, m, hmLower, hmUpper, k'', hk'', hqLower, hqUpper, hinner,
    hdegree, hNLower, hNUpper, ?_⟩
  exact hcodes m hmLower hmUpper

/-- **Theorem 2.2(2)**, including density. For every `c > 1` there is `e > 1`, a positive rejection
coefficient `β`, and slacks `γ N ∈ (0, 1)` with `γ N → 0`, such that every large `N` admits a
binary linear code with message length `K ∈ (N, (log N)^(2e) N]`, block length below `K^c`,
relative distance at least `1/4`, and a tester with a fixed number of queries rejecting words at
distance `ε` with probability at least `β ε - γ N`. One code witnesses all of these. -/
theorem theorem22_part2_dense (c : ℝ) (hc : 1 < c) :
    ∃ e : ℕ, 1 < e ∧
      0 < PartTwoSampledInner.binaryUniformCoefficient (2 * e) (1 / 4096) ∧
      ∃ γ : ℕ → ℝ, (∀ N, 0 < γ N ∧ γ N < 1) ∧
        Filter.Tendsto γ Filter.atTop (nhds 0) ∧
        ∀ᶠ N : ℕ in Filter.atTop,
          ∃ h m : ℕ, h ^ 2 ≤ m ∧ m ≤ 2 * h ^ 2 ∧
            ∃ k'' : ℕ, ∃ hk'' : k'' ≠ 0,
              letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
              letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
              8192 * (h ^ 2) ^ e ≤ Fintype.card (GaloisField 2 k'') ∧
                Fintype.card (GaloisField 2 k'') < 16384 * (h ^ 2) ^ e ∧
                100000 * (2 * e + 1) ^ 3 ≤ Fintype.card (GaloisField 2 k'') ∧
                ∃ hdegree : ((h ^ 2) ^ e - 1) + 1 = h ^ (2 * e),
                  N < Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' ∧
                  ((Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' : ℕ) : ℝ) ≤
                    Real.log (N : ℝ) ^ (2 * e) * (N : ℝ) ∧
                  ∃ n : ℕ, 0 < n ∧ ∃ R : Fin n → Line (GaloisField 2 k'') m,
                    (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
                        (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) (γ N) ∧
                      Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
                        if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ (γ N) / 10 ∧
                      IsLinearCode (binaryMessageCode (gfBasis k'' hk'') hdegree R) ∧
                      h ≤ Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' ∧
                      (binaryMessageCode (gfBasis k'' hk'') hdegree R).codewords =
                        binaryCodewordsFin (gfBasis k'' hk'') hdegree R ∧
                      Function.Injective (binaryMessageCode (gfBasis k'' hk'') hdegree R).encode ∧
                      (∀ x y : Fin (Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'') → ZMod 2,
                        x ≠ y → (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                          ((binaryMessageCode (gfBasis k'' hk'') hdegree R).encode x)
                          ((binaryMessageCode (gfBasis k'' hk'') hdegree R).encode y)) ∧
                      (∀ x y : Fin (Fintype.card (ExpLE m ((h ^ 2) ^ e - 1))) → GaloisField 2 k'',
                        x ≠ y → (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                          (binaryEncode (gfBasis k'' hk'') hdegree R
                            (msgPoly ((h ^ 2) ^ e - 1)
                              (fun a => x (Fintype.equivFin (ExpLE m ((h ^ 2) ^ e - 1)) a))))
                          (binaryEncode (gfBasis k'' hk'') hdegree R
                            (msgPoly ((h ^ 2) ^ e - 1)
                              (fun a => y (Fintype.equivFin (ExpLE m ((h ^ 2) ^ e - 1)) a))))) ∧
                      (Fintype.card
                          ((Fin n × MlAssign (GaloisField 2 k'') h (2 * e)) ×
                            (Fin k'' → ZMod 2)) : ℝ) <
                        ((Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' : ℕ) : ℝ) ^ c ∧
                      ∃ s : Finset (GaloisField 2 k''),
                        s.card = 2 * e + 1 ∧ 0 ∉ s ∧
                        ∃ (InnerRand : Type) (_ : Fintype InnerRand),
                          Nonempty (CodewordTester (ZMod 2)
                            (binaryCodewordsFin (gfBasis k'' hk'') hdegree R)
                            (2 * s.card + innerQueryCount (2 * e) + 3)
                            (BinaryMixedRand (GaloisField 2 k'') n h (2 * e) k''
                              (2 * s.card + innerQueryCount (2 * e))
                              (PartTwoSampledInner.SampledConcatRand R h (2 * e) InnerRand))
                            (fun ε => PartTwoSampledInner.binaryUniformCoefficient
                              (2 * e) (1 / 4096) * ε - (γ N))) := by
  obtain ⟨e, he, hbeta, hfamily⟩ := theorem22_part2_dense_fixedSlack c hc
  obtain ⟨γ, hγ, hzero, hselected⟩ := exists_vanishingSlack_of_eventually _ hfamily
  exact ⟨e, he, hbeta, γ, hγ, hzero, hselected⟩

end
end
end PCP.GoldreichSudan
