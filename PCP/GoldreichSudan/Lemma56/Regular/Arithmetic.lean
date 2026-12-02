import PCP.GoldreichSudan.Lemma56.Conditions.Seven

/-!
# Lemma 5.6: counting fresh curve parameters

Arithmetic for the proof of Lemma 5.6 of Goldreich–Sudan, *Locally Testable Codes and PCPs of
Almost-Linear Length*. The regular verifier samples its curve parameter among the field elements
that are not interpolation nodes of the batch (`AlmssFreshCurveParameter`). This file counts
these parameters and shows that, when the rejection probability and the distance to a
low-degree polynomial are small, the error terms of the soundness bound sum to less than `1/8`.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

/-- The number of fresh curve parameters is `|K|` minus the number of batch nodes: the batch
nodes are excluded, and since `scalar` is injective their images are distinct. -/
theorem almssFreshCurveParameter_card_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    Fintype.card (AlmssFreshCurveParameter scalar) =
      Fintype.card K - almssBatchNodeCount p h m := by
  classical
  rw [almssFreshCurveParameter_card_eq_forbidden_filter]
  let f : AlmssBatchNode p h m → K := fun n => scalar (.inl n)
  have hf : Function.Injective f := by
    intro a b hab
    exact Sum.inl_injective (scalar.injective hab)
  have hfilter :
      Finset.univ.filter
          (fun t : K => ∀ n : AlmssBatchNode p h m, t ≠ scalar (.inl n)) =
        Finset.univ \ Finset.univ.image f := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_image, not_exists]
    constructor
    · intro ht n
      exact (ht n).symm
    · intro ht n h
      exact ht n h.symm
  have himage :
      (Finset.univ.image f).card = Fintype.card (AlmssBatchNode p h m) :=
    Finset.card_image_of_injective Finset.univ hf
  rw [hfilter, Finset.card_sdiff]
  simp only [Finset.inter_univ, Finset.card_univ]
  rw [himage, card_almssBatchNode]

/-- If `|K| ≥ 100000 · (d + 1)³`, `m' ≤ h`, `p + 1 ≤ h`, `r ≤ 10⁻⁶` and `distance ≤ 1/50000`, then
`3r + distance + d / (|K| - 1) + ℓ'' / |fresh curve parameters| < 1/8`. The field is large enough
that the batch nodes leave most curve parameters fresh. -/
theorem almssRegularSupportedVerifierData_lowRejection_error_lt_one_eighth
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    {r distance : ℝ}
    (hrej : r ≤ 1 / 1000000)
    (hdistance : distance ≤ 1 / 50000) :
    3 * r + distance +
        (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) /
          (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) < 1 / 8 := by
  let d := dParam h m
  let w := wParam h m
  let q := Fintype.card K
  let count := almssBatchNodeCount p h m
  have hfield' : 100000 * (d + 1) ^ 3 ≤ q := by
    simpa [d, q] using hfield
  have hdpos : 0 < d := by
    simpa [d] using dParam_pos (m := m) hh
  have hcountd : count ≤ d := by
    simpa [count, d] using almssBatchNodeCount_le_dParam hm hp
  have hw_le : w ≤ 2 * d := by
    dsimp [w, d, wParam, dParam, mPrime]
    nlinarith
  have hell_le : ellPP h m ≤ 2 * d ^ 2 := by
    dsimp [ellPP]
    calc
      wParam h m * dParam h m ≤ (2 * d) * d := by
        exact Nat.mul_le_mul_right d hw_le
      _ = 2 * d ^ 2 := by simp [d, pow_two, mul_assoc]
  have hd_cube : d ≤ (d + 1) ^ 3 := by
    nlinarith [sq_nonneg (d : ℝ)]
  have hd2_cube : d ^ 2 ≤ (d + 1) ^ 3 := by
    nlinarith [sq_nonneg (d : ℝ)]
  have hcountq : count ≤ q := by omega
  have hd_den_nat : 100 * d ≤ q - 1 := by omega
  have hell_den_nat : 100 * ellPP h m ≤ q - count := by omega
  have hqpos : 0 < q := by omega
  have hqm1pos : 0 < q - 1 := by omega
  have hfreshpos : 0 < q - count := by omega
  have hd_den_real : (100 : ℝ) * d ≤ (q - 1 : ℕ) := by
    exact_mod_cast hd_den_nat
  have hell_den_real : (100 : ℝ) * ellPP h m ≤ (q - count : ℕ) := by
    exact_mod_cast hell_den_nat
  have hdterm :
      (dParam h m : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((q - 1 : ℕ) : ℝ))]
    norm_num
    dsimp [d] at hd_den_real
    nlinarith
  have hellterm :
      (ellPP h m : ℕ) / ((q - count : ℕ) : ℝ) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((q - count : ℕ) : ℝ))]
    norm_num
    nlinarith
  rw [almssFreshCurveParameter_card_eq scalar]
  change 3 * r + distance +
      (dParam h m : ℝ) / ((q - 1 : ℕ) : ℝ) +
      (ellPP h m : ℕ) / ((q - count : ℕ) : ℝ) < 1 / 8
  calc
    3 * r + distance +
        (dParam h m : ℝ) / ((q - 1 : ℕ) : ℝ) +
        (ellPP h m : ℕ) / ((q - count : ℕ) : ℝ) ≤
        3 * (1 / 1000000 : ℝ) + 1 / 50000 + 1 / 100 + 1 / 100 := by
      linarith
    _ < 1 / 8 := by norm_num

end

end
end PCP.GoldreichSudan
