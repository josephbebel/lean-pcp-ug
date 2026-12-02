import Games.FeigeKilian.McKayWormald.Truncation.NoTripleProbability
import Games.FeigeKilian.McKayWormald.Selectors.CarrierScale

/-!
# McKay--Wormald: the truncated pairings have probability tending to one

The first step of McKay--Wormald Lemma 3.2 discards only the pairings with two loops at one
vertex or with four links between two distinct vertices. This file proves the finite bound on the
probability of the complement of the truncated pairings, and deduces that the truncated pairings
have probability tending to `1` when `4 ≤ d = o(√n)`. Triple links are kept in the truncated
pairings; they are handled by the class expansion, not by this exclusion bound.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- There is at least one pairing of `Fin n × Fin d` when `n * d` is even. -/
lemma mckayWormald_pairing_card_pos_of_parity {n d : ℕ} (hparity : 2 ∣ n * d) :
    0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  let e : Fin (2 * M) ≃ Fin n × Fin d := by
    apply Fintype.equivOfCardEq
    simpa using hα.symm
  rw [finitePairingOn_card_eq_doubleFactorial M e]
  positivity

/-- A pairing that is not truncated has two loops at one vertex or four links between two
distinct vertices, so the number of such pairings is at most the sum of the sizes of these two
events. -/
theorem mckayWormald_not_truncated_card_le_event_sum (n d : ℕ) :
    Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
      ¬ mckayWormaldTruncated p} ≤
      Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
        twoLoopsInCell p} +
        Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          fourParallelLinksInDistinctCells p} := by
  let A := {p : FinitePairingOn (Fin n × Fin d) //
    ¬ mckayWormaldTruncated p}
  let U := {p : FinitePairingOn (Fin n × Fin d) //
    twoLoopsInCell p ∨ fourParallelLinksInDistinctCells p}
  have hcover : ∀ p : A, twoLoopsInCell p.1 ∨
      fourParallelLinksInDistinctCells p.1 := by
    intro p
    rcases mckayWormald_not_truncated_implies_high_multiplicity_case p.2 with hdiag | hoff
    · rcases hdiag with ⟨v, hmult⟩
      exact Or.inl (mckayWormaldDiagonalMultiplicity_implies_twoLoopsInCell hmult)
    · rcases hoff with ⟨u, v, huv, hmult⟩
      exact Or.inr
        (mckayWormaldOffDiagonalMultiplicity_implies_fourParallelLinksInDistinctCells
          huv hmult)
  let f : A → U := fun p => ⟨p.1, hcover p⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    simpa [f] using congrArg Subtype.val hxy
  have hA : Fintype.card A ≤ Fintype.card U :=
    Fintype.card_le_of_injective f hf
  have hU :
      Fintype.card U ≤
        Fintype.card {p : FinitePairingOn (Fin n × Fin d) // twoLoopsInCell p} +
          Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            fourParallelLinksInDistinctCells p} := by
    simpa [U] using
      (Fintype.card_subtype_or
        (fun p : FinitePairingOn (Fin n × Fin d) => twoLoopsInCell p)
        (fun p : FinitePairingOn (Fin n × Fin d) =>
          fourParallelLinksInDistinctCells p))
  exact hA.trans hU

/-- The finite complement estimate of Lemma 3.2: if `n * d` is even, `0 < n` and `16 ≤ n * d`,
the probability that a uniform pairing is truncated is at least
`1 - (4 d² / n + 16 d⁴ / n²)`. -/
theorem mckayWormaldTruncatedCarrier_probability_ge_regular_complement
    {n d : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) :
    1 - (4 * ((d : ℝ) ^ 2 / (n : ℝ)) +
      16 * ((d : ℝ) ^ 4 / (n : ℝ) ^ 2)) ≤
      (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  have hcard := mckayWormald_not_truncated_card_le_event_sum n d
  have hcardR :
      (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          ¬ mckayWormaldTruncated p} : ℝ) ≤
        (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            twoLoopsInCell p} : ℝ) +
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            fourParallelLinksInDistinctCells p} : ℝ) := by
    exact_mod_cast hcard
  have hden := mckayWormald_pairing_card_pos_of_parity hparity
  have hpart := Fintype.card_subtype_compl
    (mckayWormaldTruncated (n := n) (d := d))
  have hTle :
      Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
        mckayWormaldTruncated p} ≤
        Fintype.card (FinitePairingOn (Fin n × Fin d)) :=
    Fintype.card_subtype_le (mckayWormaldTruncated (n := n) (d := d))
  have hpartNat :
      Fintype.card (FinitePairingOn (Fin n × Fin d)) =
          Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            mckayWormaldTruncated p} +
          Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            ¬ mckayWormaldTruncated p} := by
    calc
      Fintype.card (FinitePairingOn (Fin n × Fin d)) =
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) -
            Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
              mckayWormaldTruncated p}) +
            Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
              mckayWormaldTruncated p} :=
        (Nat.sub_add_cancel hTle).symm
      _ =
          Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
              ¬ mckayWormaldTruncated p} +
            Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
              mckayWormaldTruncated p} := by rw [hpart]
      _ = _ := Nat.add_comm _ _
  have hpartR :
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
        (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) +
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            ¬ mckayWormaldTruncated p} : ℝ) := by
    change (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
        mckayWormaldTruncated p} : ℝ) +
      (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
        ¬ mckayWormaldTruncated p} : ℝ)
    exact_mod_cast hpartNat
  have hdenR : (0 : ℝ) <
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact_mod_cast hden
  have hratio :
      (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
          ¬ mckayWormaldTruncated p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
      doubleLoopPairingProbability n d +
        quadrupleLinkPairingProbability n d := by
    have hdiv := div_le_div_of_nonneg_right hcardR (le_of_lt hdenR)
    simpa [doubleLoopPairingProbability, quadrupleLinkPairingProbability,
      add_div] using hdiv
  have hnum :
      (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) =
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) -
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            ¬ mckayWormaldTruncated p} : ℝ) := by
    linarith [hpartR]
  have htrunc :
      (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
        1 -
          (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
            ¬ mckayWormaldTruncated p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    rw [hnum]
    field_simp [ne_of_gt hdenR]
  have hloop := doubleLoopPairingProbability_le_regular_scale hparity hn hlarge
  have hquad := quadrupleLinkPairingProbability_le_regular_scale hparity hn hlarge
  rw [htrunc]
  linarith

/-- Along `n → ∞` with `4 ≤ d n`, `n * d n` even and `d n = o(√n)`, the probability that a
uniform pairing of `Fin n × Fin (d n)` is truncated tends to `1`. -/
theorem mckayWormaldTruncatedCarrier_probability_tendsto_one
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ))
      atTop (𝓝 1) := by
  have hsq := mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hfour0 : Tendsto
      (fun n : ℕ => 16 * ((d n : ℝ) ^ 4 / (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have hsq2 : Tendsto
        (fun n : ℕ => ((d n : ℝ) ^ 2 / (n : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      simpa using hsq.pow 2
    have hmul := hsq2.const_mul 16
    have hmul0 : Tendsto
        (fun n : ℕ => 16 * ((d n : ℝ) ^ 2 / (n : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      simpa using hmul
    apply hmul0.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    field_simp [ne_of_gt hnreal]
  have herr : Tendsto
      (fun n : ℕ => 4 * ((d n : ℝ) ^ 2 / (n : ℝ)) +
        16 * ((d n : ℝ) ^ 4 / (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    simpa using (hsq.const_mul 4).add hfour0
  have hlow : ∀ᶠ n : ℕ in atTop,
      1 - (4 * ((d n : ℝ) ^ 2 / (n : ℝ)) +
        16 * ((d n : ℝ) ^ 4 / (n : ℝ) ^ 2)) ≤
        (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ) := by
    filter_upwards [hd, hN, eventually_ge_atTop (4 : ℕ)] with n hdn hNn hn
    have hlarge : 16 ≤ n * d n := by
      have hmul := Nat.mul_le_mul hn hdn
      norm_num at hmul ⊢
      exact hmul
    exact mckayWormaldTruncatedCarrier_probability_ge_regular_complement
      hNn (by omega) hlarge
  have hupp : ∀ᶠ n : ℕ in atTop,
      (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ) ≤ 1 := by
    filter_upwards [hN, eventually_ge_atTop (4 : ℕ), hd] with n hNn hn hdn
    have hden := mckayWormald_pairing_card_pos_of_parity hNn
    have hcard :
        Fintype.card (mckayWormaldTruncatedCarrier n (d n)) ≤
          Fintype.card (FinitePairingOn (Fin n × Fin (d n))) :=
      Fintype.card_subtype_le (mckayWormaldTruncated (n := n) (d := d n))
    have hcardR :
        (Fintype.card (mckayWormaldTruncatedCarrier n (d n)) : ℝ) ≤
          (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ) := by
      exact_mod_cast hcard
    apply (div_le_iff₀ (by exact_mod_cast hden)).2
    simpa using hcardR
  have hlowT : Tendsto
      (fun n : ℕ => 1 -
        (4 * ((d n : ℝ) ^ 2 / (n : ℝ)) +
          16 * ((d n : ℝ) ^ 4 / (n : ℝ) ^ 2)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub herr)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlowT (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    hlow hupp

end
end
end Games.FeigeKilian
