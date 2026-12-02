import PCP.HarshaSudan.Theorem2
import PCP.MRTwoQuery.Theorem67Prerequisites
import PCP.MRTwoQuery.Theorem5.ManifoldReader

/-!
# Theorem 5: the polynomial-size source PCP and the target-error construction

The source PCP for the polynomial-size form of Theorem 5 of Moshkovitz–Raz (MR), *Two Query PCP
with Sub-Constant Error*, and its composition with the binary manifold reader.

* `theorem5Polynomial_smallSeed`: Theorem 2 of Harsha–Sudan, *Small PCPs with low query
  complexity*, in the form proved in `PCP.HarshaSudan.theorem2` (randomness `(6+ε) log n`, here
  `7 log n`; see E163 in the Harsha–Sudan errata), gives a 16-query verifier for 3SAT with perfect
  completeness and soundness `3/4`. Its proof table is compacted and padded to exactly
  `2^(r(n)+16)` bits; a valid proof is one accepted on every random tape.
* `theorem5Polynomial_source`: Goldreich's expander-walk repetition, with a walk length depending
  on the density, lowers the soundness error to any `η > 0` with `16·t` queries,
  `t = O(log(1/η))`, and `log₂` of the sample-space size at most `r(n) + randomC · t`.
* `theorem5Polynomial_targetError`: composing this source with the binary manifold reader by the
  formula-filtered reduction of Theorem 15 (`theorem5Polynomial_filteredInstance`) gives
  projection label-cover instances with
  error parameter `ε / 2` and explicit graph and alphabet bounds.

The uniform polynomial bounds in the middle error band are in `PCP.MRTwoQuery.Theorem5.Resources`
and the fair-bit sampling in `PCP.MRTwoQuery.Theorem5.Sampling`. The construction has polynomial
size; near-linear size is not claimed.
-/

namespace PCP.MRTwoQuery
section

/-- A 16-query verifier for sized 3SAT with randomness `r n ≤ 7 · log n` (for `n ≥ n0`), proof
length exactly `2^(r n + 16)` one-bit symbols, perfect completeness and soundness `3/4`, obtained
from `PCP.HarshaSudan.theorem2`; a valid proof is one accepted on every random tape. -/
theorem theorem5Polynomial_smallSeed :
    ∃ (r : ℕ → ℕ) (n0 : ℕ),
      (∀ n ≥ n0, (r n : ℝ) ≤ 7 * PCP.logInputSize n) ∧
      ∀ n : ℕ,
        ∃ V : PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
            (2 ^ (r n + 16)) 1 16 (PCP.HarshaSudan.RandTape (r n)),
          (∀ φ, V.HasValidProof φ ↔ PCP.sizedThreeSATSatisfiable φ) ∧
          V.CompletenessOne ∧ V.Soundness (3 / 4) := by
  classical
  obtain ⟨r, n0, hr, ⟨M⟩⟩ :=
    PCP.HarshaSudan.theorem2 1 (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨M, hsize⟩ := PCP.HarshaSudan.exists_pcpMembership_proofSize_le M
  refine ⟨r, n0, ?_, ?_⟩
  · intro n hn
    have h := hr n hn
    norm_num at h
    exact h
  intro n
  let raw : PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
      (M.proofSize n) 1 16 (PCP.HarshaSudan.RandTape (r n)) := {
    query := (M.verifier n).query
    acceptLocal := (M.verifier n).acceptLocal
    validProof := fun φ π => ∀ R, (M.verifier n).accepts φ π R }
  have hvalid : ∀ φ, raw.HasValidProof φ ↔ PCP.sizedThreeSATSatisfiable φ := by
    intro φ
    constructor
    · rintro ⟨π, hπ⟩
      by_contra hno
      have hbad := M.soundness n φ hno π
      have hone : 1 ≤ (M.verifier n).acceptanceProb φ π :=
        PCP.HarshaSudan.one_le_eventProb_of_forall hπ
      norm_num at hbad
      linarith
    · intro hsat
      obtain ⟨π, hπ⟩ := M.completeness n φ hsat
      refine ⟨π, ?_⟩
      apply PCP.HarshaSudan.AroraSudan.forall_of_eventProb_eq_one
      exact le_antisymm (Probability.eventProb_le_one _) hπ
  have hcomp : raw.CompletenessOne := by
    intro φ hφ
    exact hφ
  have hsound : raw.Soundness (3 / 4) := by
    intro φ hφ π
    have hno : ¬ PCP.sizedThreeSATSatisfiable φ :=
      fun h => hφ ((hvalid φ).mpr h)
    have hbad := M.soundness n φ hno π
    norm_num at hbad
    exact hbad.le
  let V := raw.padProofSize (hsize n)
  refine ⟨V, ?_, raw.padProofSize_completenessOne (hsize n) hcomp,
    raw.padProofSize_soundness (hsize n) hsound⟩
  intro φ
  exact (raw.padProofSize_hasValidProof_iff (hsize n) φ).trans (hvalid φ)

/-- The low-error source verifier: for every `0 < η ≤ 1` there is a walk length
`t ≤ walkC · log(1/η) + walkC`, chosen before `n`, such that every `n` has a verifier for sized
3SAT with proof length `2^(r n + 16)`, `16·t` queries, a sample space of `log₂`-size at most
`r n + randomC · t`, perfect completeness and soundness `η`. The constants `randomC` and `walkC`
are chosen before `η` and `n`. -/
theorem theorem5Polynomial_source :
    ∃ (r : ℕ → ℕ) (n0 : ℕ) (randomC walkC : ℝ),
      0 < randomC ∧ 0 < walkC ∧
      (∀ n ≥ n0, (r n : ℝ) ≤ 7 * PCP.logInputSize n) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        ∃ t : ℕ, 0 < t ∧
          (t : ℝ) ≤ walkC * Real.log (1 / η) + walkC ∧
          ∀ n : ℕ,
            ∃ (Sample : Type) (sampleFintype : Fintype Sample),
              let : Fintype Sample := sampleFintype
              ∃ V : PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
                  (2 ^ (r n + 16)) 1 (t * 16) Sample,
                0 < Fintype.card Sample ∧
                Real.log (Fintype.card Sample : ℝ) / Real.log 2 ≤
                  (r n : ℝ) + randomC * t ∧
                (∀ φ, V.HasValidProof φ ↔ PCP.sizedThreeSATSatisfiable φ) ∧
                V.CompletenessOne ∧ V.Soundness η := by
  classical
  obtain ⟨r, n0, hr, hseed⟩ := theorem5Polynomial_smallSeed
  obtain ⟨randomC, hrandomC, hsampler⟩ :=
    PCP.goldreich_expanderWalk_hitter_density_uniformRandomBits
      (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨walkC, hwalkC, hwalk⟩ :=
    PCP.exists_geometric_walkLength_uniform
      (theta := (7 / 8 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨r, n0, randomC, walkC, hrandomC, hwalkC, hr, ?_⟩
  intro η hη hη1
  obtain ⟨t, ht, hdecay, htbound⟩ := hwalk η hη hη1
  refine ⟨t, ht, htbound, ?_⟩
  intro n
  obtain ⟨base, hvalid, hcomp, hsound⟩ := hseed n
  obtain ⟨Sample, sampleFintype, hSample, H, hbits⟩ :=
    hsampler η t ht (by
      norm_num
      exact hdecay) (PCP.HarshaSudan.RandTape (r n))
  let : Fintype Sample := sampleFintype
  let V := queryCountRepeat base H
  have hbaseBits :
      Real.log (Fintype.card (PCP.HarshaSudan.RandTape (r n)) : ℝ) / Real.log 2 = r n := by
    rw [PCP.HarshaSudan.card_randTape, Nat.cast_pow, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp [hlog2]
  refine ⟨Sample, sampleFintype, V, hSample, ?_, ?_,
    queryCountRepeat_completenessOne base H hcomp,
    queryCountRepeat_soundness base H hsound⟩
  · rw [hbaseBits] at hbits
    exact hbits
  · intro φ
    exact hvalid φ

/-- The target-error projection construction: for every `0 < ε ≤ 1` there are a walk length
`t` and, for every `n`, a grid scale `b ≤ r n + 16t + 4C/ε + 23` and a sample-space size `S` such
that every formula `φ` of size `n` has a projection label-cover instance with error parameter
`ε / 2`, at most `4·S·b^2432·(2^(r n + 16))^384` vertices and edges, left alphabet at most
`2^(64·b^513)` and right alphabet at most `b^128`. The other half of the error is left for the
fair-bit sampling of `PCP.MRTwoQuery.Theorem5.Sampling`; the uniform bounds on these resources
are in `PCP.MRTwoQuery.Theorem5.Resources`. -/
theorem theorem5Polynomial_targetError :
    ∃ (r : ℕ → ℕ) (n0 : ℕ) (randomC walkC C : ℝ),
      0 < randomC ∧ 0 < walkC ∧ 1 ≤ C ∧ section10ExactSoundnessConstant ≤ C ∧
      (∀ n ≥ n0, (r n : ℝ) ≤ 7 * PCP.logInputSize n) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ t : ℕ, 0 < t ∧
          (t : ℝ) ≤ walkC * Real.log (32 * C / ε ^ 2) + walkC ∧
          ∀ n : ℕ, ∃ b S : ℕ,
            b = max 5 (max (r n + 16) (max (t * 16 + 1) ⌈4 * C / ε⌉₊)) ∧
            (b : ℝ) ≤ (r n : ℝ) + 16 * t + 4 * C / ε + 23 ∧
            0 < S ∧ Real.log (S : ℝ) / Real.log 2 ≤ (r n : ℝ) + randomC * t ∧
            ∀ φ : PCP.SizedThreeSAT n,
              ∃ I : Theorem10LabelCoverInstanceData.{0} φ (ε / 2),
                @Fintype.card I.A I.fintypeA + @Fintype.card I.B I.fintypeB +
                    @Fintype.card I.Edge I.fintypeEdge ≤
                  4 * S * b ^ 2432 * (2 ^ (r n + 16)) ^ 384 ∧
                @Fintype.card I.SigmaA I.fintypeSigmaA ≤ 2 ^ (64 * b ^ 513) ∧
                @Fintype.card I.SigmaB I.fintypeSigmaB ≤ b ^ 128 := by
  classical
  obtain ⟨r, n0, randomC, walkC, hrandomC, hwalkC, hr, hsource⟩ :=
    theorem5Polynomial_source
  let C : ℝ := max 1 section10ExactSoundnessConstant
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : section10ExactSoundnessConstant ≤ C := le_max_right _ _
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨r, n0, randomC, walkC, C, hrandomC, hwalkC, hC1, hC0, hr, ?_⟩
  intro ε hε hε1
  let δ := ε / (4 * C)
  let η := ε ^ 2 / (32 * C)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδlt : δ < 1 := by
    apply (div_lt_one (by positivity : 0 < 4 * C)).mpr
    linarith
  have hηpos : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 32 * C)).mpr
    nlinarith
  have hinv : 1 / η = 32 * C / ε ^ 2 := by
    dsimp [η]
    field_simp
  have herror : section10ExactSoundnessConstant * δ + (2 / δ) * η ≤ ε / 2 := by
    calc
      section10ExactSoundnessConstant * δ + (2 / δ) * η ≤
          C * δ + (2 / δ) * η := by gcongr
      _ = ε / 2 := by
        dsimp [δ, η]
        field_simp
        ring
  obtain ⟨t, ht, htbound, hsource⟩ := hsource η hηpos hη1
  rw [hinv] at htbound
  refine ⟨t, ht, htbound, ?_⟩
  intro n
  obtain ⟨Sample, sampleFintype, V, hSample, hbits, hvalid, hcomp, hsound⟩ := hsource n
  let : Fintype Sample := sampleFintype
  let : DecidableEq Sample := Classical.decEq _
  let b := max 5 (max (r n + 16) (max (t * 16 + 1) ⌈4 * C / ε⌉₊))
  have hb : 5 ≤ b := le_max_left _ _
  have hbr : r n + 16 ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hbt : t * 16 + 1 ≤ b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hbceil : ⌈4 * C / ε⌉₊ ≤ b :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hceilR : 4 * C / ε ≤ (b : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hbceil)
  have hmin : 1 / (b : ℝ) ≤ δ := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < b) (by positivity : 0 < 4 * C)).mpr
    have h := (div_le_iff₀ hε).mp hceilR
    nlinarith
  have hbsize : (b : ℝ) ≤ (r n : ℝ) + 16 * t + 4 * C / ε + 23 := by
    have hsum : b ≤ 5 + (r n + 16) + (t * 16 + 1) + ⌈4 * C / ε⌉₊ := by
      dsimp [b]
      omega
    have hsumR : (b : ℝ) ≤ 5 + ((r n : ℝ) + 16) + ((t : ℝ) * 16 + 1) +
        (⌈4 * C / ε⌉₊ : ℝ) := by exact_mod_cast hsum
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * C / ε)
    linarith
  refine ⟨b, Fintype.card Sample, rfl, hbsize, hSample, hbits, ?_⟩
  intro φ
  obtain ⟨I, hsize, hleft, hright⟩ :=
    theorem5Polynomial_filteredInstance V hvalid hcomp hηpos.le hsound
      b hb (by rw [Nat.mul_one]; exact Nat.one_le_pow (r n + 16) 2 (by omega)) (by
        rw [Nat.mul_one, Nat.clog_pow 2 (r n + 16) (by omega)]
        exact hbr) (by rw [Nat.mul_one]; exact hbt) hSample hmin hδlt φ
  let : Fintype I.Edge := I.fintypeEdge
  let : DecidableEq I.SigmaB := I.decEqSigmaB
  let I' : Theorem10LabelCoverInstanceData.{0} φ (ε / 2) :=
    { I with soundness := fun hno => valueAtMost_mono (I.soundness hno) herror }
  refine ⟨I', ?_, hleft, hright⟩
  simp only [Nat.mul_one] at hsize
  exact hsize

end
end PCP.MRTwoQuery
