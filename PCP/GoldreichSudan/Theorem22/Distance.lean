import PCP.GoldreichSudan.Codes.BinaryCode
import PCP.GoldreichSudan.Codes.RegularizedTruncatedFS

/-!
# Goldreich–Sudan Sections 3.3–3.4: distance of the concatenated binary encoders

Distance bounds for the binary codes of Goldreich–Sudan (*Locally Testable Codes and PCPs of
Almost-Linear Length*), Sections 3.3–3.4. The multilinear inner code has relative distance at
least `1 - d'/|F|`, and the Hadamard layer has relative distance exactly `1/2` between distinct
symbols. Composing these with the distance of the outer truncated code (sampled lines with
regular incidence) gives relative distance at least `1/4` for the binary message encoder
(`binaryMessage_relativeDistance_ge_of_exceptionalIncidence`).
-/

namespace PCP.GoldreichSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Encodings of distinct multilinear messages have relative distance at least `1 - d'/|F|`
(the Reed–Muller distance, by Schwartz–Zippel). -/
theorem mlEncode_relativeDistance_ge {h d' : ℕ}
    (v w : MlIndex h d' → F) (hvw : v ≠ w) :
    1 - (d' : ℝ) / Fintype.card F ≤
      PCP.RobustLTC.relativeDistance (mlEncode v) (mlEncode w) := by
  have hpoly : mlPoly v ≠ mlPoly w := by
    intro heq
    apply hvw
    funext i
    have hcoeff := congrArg (fun p => (p).coeff ((blockExponent i))) heq
    simp [mlPoly_coeff, blockExponent_injective.eq_iff] at hcoeff
    exact hcoeff
  have hagree := lowDeg_agreement_eventProb_le F h d' (mlPoly v) (mlPoly w)
    hpoly (mlPoly_totalDegree_le v) (mlPoly_totalDegree_le w)
  simp only [mlPoly_eval] at hagree
  have htotal := eventProb_add_not (fun a => mlEncode v a = mlEncode w a)
  rw [lemma32_eventProb_disagree_eq_relativeDistance] at htotal
  linarith

/-- The first concatenation multiplies the outer distance by the inner distance `1 - d'/|F|`. -/
theorem concatEncode_relativeDistance_ge {h d' d m n : ℕ}
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (p q : MvPolynomial (Fin m) F) :
    (1 - (d' : ℝ) / Fintype.card F) *
        PCP.RobustLTC.relativeDistance (truncEncode d R p) (truncEncode d R q) ≤
      PCP.RobustLTC.relativeDistance (concatEncode hd R p) (concatEncode hd R q) := by
  classical
  rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
  rw [← lemma32_eventProb_disagree_eq_relativeDistance (truncEncode d R p) (truncEncode d R q)]
  let f : Fin n → ℝ := fun j =>
    @ite ℝ (truncEncode d R p j ≠ truncEncode d R q j) (Classical.propDecidable _) 1 0
  have hscale :
      (1 - (d' : ℝ) / Fintype.card F) *
          Probability.eventProb (fun j => truncEncode d R p j ≠ truncEncode d R q j) =
        Probability.avg (fun j => (1 - (d' : ℝ) / Fintype.card F) * f j) := by
    unfold Probability.eventProb Probability.avg f
    rw [← mul_div_assoc, Finset.mul_sum]
  rw [hscale]
  apply Probability.avg_le_avg
  intro j
  dsimp only [concatEncode, f]
  by_cases hj : truncEncode d R p j = truncEncode d R q j
  · simp [hj, PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance]
  · rw [ite_eq_left hj, mul_one]
    apply mlEncode_relativeDistance_ge
    intro heq
    apply hj
    funext i
    have h := congrFun heq ((digitEquiv' hd).symm i)
    simp [symToMl] at h
    exact h

/-- Distinct field symbols have exactly one-half Hadamard distance. -/
theorem hadEncode_relativeDistance [Algebra (ZMod 2) F] {k'' : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F) (x y : F) :
    PCP.RobustLTC.relativeDistance (hadEncode b x) (hadEncode b y) =
      if x = y then 0 else 1 / 2 := by
  classical
  by_cases hxy : x = y
  · simp [hxy, PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance]
  · have hpair := eventProb_bitPairing_ne_zero b (sub_ne_zero.mpr hxy)
    have hsub (r : F) : bitPairing b r (x - y) =
        bitPairing b r x - bitPairing b r y := (bitPairingₗ b r).map_sub x y
    simp only [hsub, sub_ne_zero] at hpair
    have heq :
        Probability.eventProb (fun r : F => bitPairing b r x ≠ bitPairing b r y) =
          Probability.eventProb (fun u : Fin k'' → ZMod 2 => hadEncode b x u ≠ hadEncode b y u) := by
      apply Probability.eventProb_equiv b.equivFun.toEquiv
      intro r
      rfl
    rw [← lemma32_eventProb_disagree_eq_relativeDistance, ite_eq_right hxy, ← heq]
    exact hpair

/-- The Hadamard layer divides the distance between two field words by exactly two. -/
theorem binaryEncode_relativeDistance_eq_half [Algebra (ZMod 2) F]
    {k'' h d' d m n : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (p q : MvPolynomial (Fin m) F) :
    PCP.RobustLTC.relativeDistance (binaryEncode b hd R p) (binaryEncode b hd R q) =
      PCP.RobustLTC.relativeDistance (concatEncode hd R p) (concatEncode hd R q) / 2 := by
  classical
  rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
  rw [← lemma32_eventProb_disagree_eq_relativeDistance (concatEncode hd R p) (concatEncode hd R q)]
  let f : Fin n × MlAssign F h d' → ℝ := fun z =>
    @ite ℝ (concatEncode hd R p z ≠ concatEncode hd R q z) (Classical.propDecidable _) 1 0
  have hpoint (z : Fin n × MlAssign F h d') :
      PCP.RobustLTC.relativeDistance
          (fun u => binaryEncode b hd R p (z, u))
          (fun u => binaryEncode b hd R q (z, u)) = (1 / 2 : ℝ) * f z := by
    change PCP.RobustLTC.relativeDistance
      (hadEncode b (concatEncode hd R p z)) (hadEncode b (concatEncode hd R q z)) = _
    rw [hadEncode_relativeDistance]
    by_cases hz : concatEncode hd R p z = concatEncode hd R q z <;> simp [f, hz]
  calc
    Probability.avg (fun z => PCP.RobustLTC.relativeDistance
        (fun u => binaryEncode b hd R p (z, u))
        (fun u => binaryEncode b hd R q (z, u))) =
        Probability.avg (fun z => (1 / 2 : ℝ) * f z) := congrArg Probability.avg (funext hpoint)
    _ = Probability.eventProb (fun z => concatEncode hd R p z ≠ concatEncode hd R q z) / 2 := by
      unfold Probability.eventProb Probability.avg f
      rw [← Finset.mul_sum]
      ring

/-- The two concatenations retain the product of the outer, multilinear and Hadamard distances. -/
theorem binaryEncode_relativeDistance_ge [Algebra (ZMod 2) F]
    {k'' h d' d m n : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (p q : MvPolynomial (Fin m) F) :
    ((1 - (d' : ℝ) / Fintype.card F) / 2) *
        PCP.RobustLTC.relativeDistance (truncEncode d R p) (truncEncode d R q) ≤
      PCP.RobustLTC.relativeDistance (binaryEncode b hd R p) (binaryEncode b hd R q) := by
  rw [binaryEncode_relativeDistance_eq_half]
  have hdist := div_le_div_of_nonneg_right
    (concatEncode_relativeDistance_ge hd R p q) (by norm_num : (0 : ℝ) ≤ 2)
  calc
    ((1 - (d' : ℝ) / Fintype.card F) / 2) *
        PCP.RobustLTC.relativeDistance (truncEncode d R p) (truncEncode d R q) =
        ((1 - (d' : ℝ) / Fintype.card F) *
          PCP.RobustLTC.relativeDistance (truncEncode d R p) (truncEncode d R q)) / 2 := by ring
    _ ≤ _ := hdist

/-- Constant distance of the binary message encoder. Suppose the sampled lines `R` have regular
incidence: points whose normalized incidence lies outside `[1/2, 3/2]` times the mean contribute
at most `rho ≤ 1/10` of the mean. If moreover `8192 * d ≤ |F|` and `4 * d' ≤ |F|`, then the binary
encodings of distinct messages have relative distance at least `1/4`. -/
theorem binaryMessage_relativeDistance_ge_of_exceptionalIncidence
    [Algebra (ZMod 2) F] {k'' h d' d m n : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (rho : ℝ) (hrho : rho ≤ 1 / 10) (hn : 0 < n)
    (hfield : (8192 : ℝ) * d ≤ Fintype.card F)
    (hinner : 4 * d' ≤ Fintype.card F)
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let z := ((markedAt R r).card : ℝ) / Fintype.card F
        if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
          then z else 0) ≤
        rho * ((n : ℝ) / (Fintype.card F : ℝ) ^ m))
    (x y : Fin (Fintype.card (ExpLE m d)) → F) (hxy : x ≠ y) :
    (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
      (binaryEncode b hd R (msgPoly d (fun e => x (Fintype.equivFin (ExpLE m d) e))))
      (binaryEncode b hd R (msgPoly d (fun e => y (Fintype.equivFin (ExpLE m d) e)))) := by
  let px := msgPoly d (fun e => x (Fintype.equivFin (ExpLE m d) e))
  let py := msgPoly d (fun e => y (Fintype.equivFin (ExpLE m d) e))
  have houter := truncBlockCode_relativeDistance_ge_of_exceptionalIncidence
    rho hn hexceptional hxy
  change 1 - ((3 / 2 : ℝ) * ((d : ℝ) / Fintype.card F) + rho) ≤
    PCP.RobustLTC.relativeDistance (truncEncode d R px) (truncEncode d R py) at houter
  have hqpos : (0 : ℝ) < Fintype.card F := by positivity
  have hdratio : (d : ℝ) / Fintype.card F ≤ (1 / 8192 : ℝ) := by
    apply (div_le_iff₀ hqpos).2
    nlinarith only [hfield]
  have hdiratio : (d' : ℝ) / Fintype.card F ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ hqpos).2
    have hinnerR : (4 : ℝ) * d' ≤ Fintype.card F := by exact_mod_cast hinner
    nlinarith only [hinnerR]
  have houterLower : (3 / 4 : ℝ) ≤
      PCP.RobustLTC.relativeDistance (truncEncode d R px) (truncEncode d R py) := by
    linarith only [houter, hdratio, hrho]
  have hfactor : (3 / 8 : ℝ) ≤ (1 - (d' : ℝ) / Fintype.card F) / 2 := by
    linarith only [hdiratio]
  have hfactorNonneg : 0 ≤ (1 - (d' : ℝ) / Fintype.card F) / 2 :=
    (by norm_num : (0 : ℝ) ≤ 3 / 8).trans hfactor
  calc
    (1 / 4 : ℝ) ≤ (3 / 8 : ℝ) * (3 / 4) := by norm_num
    _ ≤ ((1 - (d' : ℝ) / Fintype.card F) / 2) *
        PCP.RobustLTC.relativeDistance (truncEncode d R px) (truncEncode d R py) :=
      mul_le_mul hfactor houterLower (by norm_num) hfactorNonneg
    _ ≤ _ := binaryEncode_relativeDistance_ge b hd R px py

end
end
end PCP.GoldreichSudan

