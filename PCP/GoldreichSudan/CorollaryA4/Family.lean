import PCP.GoldreichSudan.CorollaryA4.Resources
import PCP.GoldreichSudan.CorollaryA4.Encoding
import PCP.GoldreichSudan.CorollaryA4.FrontierJointSize
import CslibFrontier.Computability.Circuit.Complexity

/-!
# Corollary A.4: the three-prover verifier family for SAT

Corollary A.4 of Goldreich–Sudan, *Locally testable codes and PCPs of almost-linear length*:
the explicit Lemma A.2 reduction combined with the corrected Lemma A.3 analysis gives a family of
three-prover verifiers for SAT whose question families depend only on the input size.
`exists_corollaryA4ErrorSchedule` fixes the allocation of the error parameter, and
`corollary_A4` is the corollary in its corrected resource form (`ERRATA.md` E47).
-/

namespace PCP.GoldreichSudan
section

noncomputable section

open scoped Classical

/-- The fixed error allocation used by the Corollary A.4 family. -/
theorem exists_corollaryA4ErrorSchedule (ε : ℝ) (hε : 0 < ε) :
    ∃ δ τ μ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < τ ∧ 0 < μ ∧
      δ ≤ μ / 5 ∧ τ ≤ δ * μ / 20 ∧ δ < ε / 2 ∧ μ < ε / 2 := by
  let μ : ℝ := min (ε / 4) 1
  let δ : ℝ := μ / 5
  let τ : ℝ := δ * μ / 40
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμone : μ ≤ 1 := min_le_right _ _
  have hμε : μ ≤ ε / 4 := min_le_left _ _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδone : δ ≤ 1 := by dsimp [δ]; linarith
  have hτ : 0 < τ := by dsimp [τ]; positivity
  refine ⟨δ, τ, μ, hδ, hδone, hτ, hμ, le_rfl, ?_, ?_, ?_⟩
  · dsimp [τ]
    nlinarith [mul_pos hδ hμ]
  · dsimp [δ]
    linarith
  · linarith

/-- **Corollary A.4**: the specialized three-prover verifier family for SAT
obtained by combining the explicit Lemma A.2 reduction with the corrected Lemma A.3
analysis and a finite parameter schedule.

The question families are shared by all formulas of a fixed input size, as required by the
sampling argument of §4.2. The original verifier uses `baseRand n` random bits and all three
answer alphabets are padded to `Fin (2 ^ ans n)`. The final three conjuncts use the corrected
resource shape forced by the explicit A.2 field tower (`ERRATA.md` E47). If `h = |H|`,
`q = |F| = h^k`, and `C*n ≤ h^mm`, properness forces `2 ≤ k`; hence the point carrier
`q^(mm+3)` is already at least quadratic in `n`. Its normalized upper bound is therefore
`poly(m)^m * n^(2 + O(1/m))`, not the paper's linear-in-`n` claim. The answer-length exponent
remains at most `1 / (8 * m(n))`. These bounds do not assume any Stage-III sample size or encoded
tuple-length conclusion.

The `AbstractedVerifier.Properties` conclusion does not follow from corrected `lemma_A3` alone:
decomposition, exact uniform marginals, and the split estimate are the additional specialized
analysis stated in GS §4.2.1. They are proved here for the constructed family, so the
per-instance statement of `lemma_A3` stays as in the paper.

As in `lemma_A2` and `lemma_A3`, polynomial-time uniformity is not represented in this
formalization. This theorem states their combination; the parameter calculation in
`PCP.GoldreichSudan.GapPCS` is also available separately as
`corollaryA4_parameterArithmetic`. -/
theorem corollary_A4 (ε : ℝ) (hε : 0 < ε)
    (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ m n) :
    ∃ (Q Q₁ Q₂ : ℕ → Type) (ans baseRand : ℕ → ℕ)
      (_ : ∀ n, Fintype (Q n)) (_ : ∀ n, Fintype (Q₁ n))
      (_ : ∀ n, Fintype (Q₂ n))
      (V : ∀ n, PCP.SizedThreeSAT n →
        AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
          (Fin (2 ^ ans n)) (Fin (2 ^ baseRand n))),
      (∀ n (φ : PCP.SizedThreeSAT n), PCP.sizedThreeSATSatisfiable φ →
        ∃ (P : Q n → Fin (2 ^ ans n)) (P₁ : Q₁ n → Fin (2 ^ ans n))
          (P₂ : Q₂ n → Fin (2 ^ ans n)),
          ∀ r : Fin (2 ^ baseRand n),
            (V n φ).V₁ r (P ((V n φ).q r)) (P₁ ((V n φ).q₁ r)) ∧
              (V n φ).V₂ r (P ((V n φ).q r)) (P₂ ((V n φ).q₂ r))) ∧
      (∀ n (φ : PCP.SizedThreeSAT n), ¬ PCP.sizedThreeSATSatisfiable φ →
        (V n φ).Properties ε) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        (Fintype.card (Q n) : ℝ) ≤
          C * ((m n : ℝ) + 2) ^ (C * (m n : ℝ))
            * (n : ℝ) ^ (2 + C / (m n : ℝ))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (baseRand n : ℝ) ≤
        C * (PCP.logInputSize n + (m n : ℝ) * Real.log ((m n : ℝ) + 2))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (ans n : ℝ) ≤
        ((m n : ℝ) + 2) ^ C * (n : ℝ) ^ (1 / (8 * (m n : ℝ)))) ∧
      (∃ hansPos : ∀ n, 0 < ans n,
        ∀ n (φ : PCP.SizedThreeSAT n) (r₁ r₂ : Fin (2 ^ baseRand n)),
          Cslib.Circuits.ecomplexity Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.single fun bits =>
              let u := fun i => PCP.HarshaSudan.algBitAnswerFinEquiv (ans n)
                ((PCP.HarshaSudan.answerFlatten 3 (ans n)).symm bits i)
              decide ((V n φ).V₁ r₁ (u 0) (u 1) ∧ (V n φ).V₂ r₂ (u 0) (u 2))) ≤
            (1000 * (ans n) ^ 6 : ℕ)) := by
  classical
  obtain ⟨Pcolor, C₂, cpsi, hC₂, hA2⟩ := lemma_A2
  obtain ⟨c₀, c₁, hc₀, hc₁, hT11⟩ :=
    PCP.HarshaSudan.exists_planePointLowDegreeTest.{0}
  obtain ⟨δ, τ, μ, hδ, hδone, hτ, hμ, hδμ, hτμ, hδε, hμε⟩ :=
    exists_corollaryA4ErrorSchedule ε hε
  let cpsi' := max cpsi (Fintype.card Pcolor.C₁ + Fintype.card Pcolor.C₂)
  obtain ⟨Croute, hCroute, hall⟩ :=
    exists_global_corollaryA4InputScheduleBelowCap cpsi' c₀ c₁ δ τ μ
      hδ hδone hτ hμ hδμ hτμ
  let cap (n : ℕ) := Classical.choose (hall (C₂ * max 2 n))
  have hcapPos (n : ℕ) : 0 < cap n :=
    (Classical.choose_spec (hall (C₂ * max 2 n))).1
  have hcapDef (n : ℕ) : cap n =
      Nat.clog 2 (Croute * max 2 (C₂ * max 2 n)) /
        (corollaryA4RouteScale c₁ *
          Nat.clog 2 (Nat.clog 2 (Croute * max 2 (C₂ * max 2 n)))) :=
    (Classical.choose_spec (hall (C₂ * max 2 n))).2.1
  have hcapScale (n : ℕ) :
      corollaryA4RouteScale c₁ *
          Nat.clog 2 (Nat.clog 2 (Croute * max 2 (C₂ * max 2 n))) ≤ cap n :=
    (Classical.choose_spec (hall (C₂ * max 2 n))).2.2.1
  let k (n : ℕ) := min (256 * m n) (cap n)
  have hkPos (n : ℕ) : 0 < k n := by
    dsimp [k]
    have hm' := hm n
    have hcap' := hcapPos n
    omega
  have hkCap (n : ℕ) : k n ≤ cap n := by
    dsimp [k]
    exact min_le_right _ _
  have hschedule (n : ℕ) :
      ∃ schedule : CorollaryA4InputSchedule Croute (C₂ * max 2 n)
          cpsi' c₀ c₁ δ τ μ, schedule.mm = k n :=
    (Classical.choose_spec (hall (C₂ * max 2 n))).2.2.2 (k n) (hkPos n) (hkCap n)
  let S : ∀ n, CorollaryA4InputSchedule Croute (C₂ * max 2 n)
      cpsi' c₀ c₁ δ τ μ := fun n => Classical.choose (hschedule n)
  have hSmm (n : ℕ) : (S n).mm = k n := Classical.choose_spec (hschedule n)
  have hScap (n : ℕ) : (S n).cap = cap n := by
    exact (S n).route_dimension.trans (hcapDef n).symm
  letI fact (n : ℕ) : Fact (Irreducible (S n).p) := ⟨(S n).irreducible⟩
  let H (n : ℕ) := AdjoinRoot (S n).p
  letI fintypeH (n : ℕ) : Fintype (H n) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis (S n).monic.ne_zero).basis
  letI decH (n : ℕ) : DecidableEq (H n) := Classical.decEq (H n)
  letI charH (n : ℕ) : CharP (H n) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := (S n).p)) 2
  let F (n : ℕ) := FiniteField.Extension (H n) 2 2
  letI fintypeF (n : ℕ) : Fintype (F n) := Fintype.ofFinite (F n)
  letI decF (n : ℕ) : DecidableEq (F n) := Classical.decEq (F n)
  let data (n : ℕ) := (S n).data
  let Q (n : ℕ) := Fin ((S n).mm + 3) → F n
  let Q₁ (n : ℕ) := PCP.HarshaSudan.HSPlane (F n) ((S n).mm + 3)
  let Q₂ (n : ℕ) := Fin (data n).t × Q n
  let ans (n : ℕ) := ((data n).b + 2) ^ 6 * Nat.clog 2 (Fintype.card (F n))
  let baseRand (n : ℕ) :=
    (S n).e * 2 * (3 * ((S n).mm + 3) + 5) + (data n).selectorBits
  have hraw : ∀ n (φ : PCP.SizedThreeSAT n),
      ∃ J : RGapPCSInstance (F n) ((S n).mm + 9) ((S n).mm + 3)
          (data n).b (Fintype.card (F n)),
        0 < J.d ∧ J.t = (data n).t ∧
          (PCP.sizedThreeSATSatisfiable φ → J.IsYes) ∧
          (¬ PCP.sizedThreeSATSatisfiable φ → J.IsNo τ) := by
    intro n φ
    have hn : 2 ≤ n := sizedThreeSAT_size_two_le φ
    have hroute : C₂ * n ≤ Nat.card (H n) ^ (S n).mm := by
      calc
        C₂ * n ≤ C₂ * max 2 n := Nat.mul_le_mul_left C₂ (Nat.le_max_right _ _)
        _ ≤ max 2 (C₂ * max 2 n) := Nat.le_max_right _ _
        _ ≤ Croute * max 2 (C₂ * max 2 n) := by
          simpa using Nat.mul_le_mul_right
            (max 2 (C₂ * max 2 n)) hCroute
        _ ≤ Nat.card (H n) ^ (S n).mm := (data n).route_capacity
    have hcapacity : C₂ * n ≤ 2 ^ ((S n).mm * (S n).e) := by
      calc
        C₂ * n ≤ Nat.card (H n) ^ (S n).mm := hroute
        _ = (2 ^ (S n).e) ^ (S n).mm := by rw [(data n).card_inner]
        _ = 2 ^ ((S n).mm * (S n).e) := by rw [← pow_mul]; congr 1; ring
    letI neN : NeZero ((S n).mm * (S n).e) :=
      ⟨Nat.ne_of_gt (Nat.mul_pos (S n).mm_pos (data n).positiveExponent)⟩
    letI neM : NeZero (S n).mm := ⟨Nat.ne_of_gt (S n).mm_pos⟩
    have hcolor : Fintype.card Pcolor.C₁ + Fintype.card Pcolor.C₂ ≤
        Fintype.card (H n) := by
      have hcolorC : Fintype.card Pcolor.C₁ + Fintype.card Pcolor.C₂ ≤ cpsi' :=
        Nat.le_max_right _ _
      have hcHead : cpsi' ≤ corollaryA4Headroom (S n).mm cpsi' := by
        calc
          cpsi' ≤ (cpsi' + 1) * ((S n).mm + 2) := by nlinarith [(S n).mm_pos]
          _ ≤ corollaryA4Headroom (S n).mm cpsi' := Nat.le_max_left _ _
      have hheadH : corollaryA4Headroom (S n).mm cpsi' ≤ Nat.card (H n) := by
        have hinner : 2 * corollaryA4Headroom (S n).mm cpsi' ≤ Nat.card (H n) := by
          simpa [H] using (data n).headroom_le
        omega
      simpa only [Nat.card_eq_fintype_card] using hcolorC.trans (hcHead.trans hheadH)
    obtain ⟨CA, hCA, TH, hsat, hfield⟩ :=
      hA2 n hn φ ((S n).mm * (S n).e) neN hcapacity
        (S n).mm neM (data n).degree_dvd (S n).p (S n).monic
        (S n).irreducible (data n).routedDegree (data n).root_order
        (H n) (data n).iotaRoot hcolor (data n).tag (data n).tag_injective
    let I := PCP.HarshaSudan.colorAPPrimeInstance TH (data n).tag CA
      ((data n).iotaRoot (AdjoinRoot.root (S n).p))
      (5 * ((S n).mm * (S n).e))
    have hpsi : I.psiDeg ≤ cpsi' := by
      dsimp [I, PCP.HarshaSudan.colorAPPrimeInstance]
      exact hCA.trans (Nat.le_max_left _ _)
    have hdegreeHead : (I.psiDeg + 1) * ((S n).mm + 2) ≤
        corollaryA4Headroom (S n).mm cpsi' := by
      calc
        (I.psiDeg + 1) * ((S n).mm + 2) ≤
            (cpsi' + 1) * ((S n).mm + 2) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ corollaryA4Headroom (S n).mm cpsi' := Nat.le_max_left _ _
    have hfieldGap : (CA.deg + 5) * ((S n).mm + 2) * Fintype.card (H n) <
        Fintype.card (F n) := by
      have hfull := (data n).degree_headroom I.psiDeg hdegreeHead
      have hbase : (CA.deg + 5) * ((S n).mm + 2) * Fintype.card (H n) ≤
          (I.psiDeg + 1) * ((S n).mm + 2) * Nat.card (H n) + ((S n).mm + 3) := by
        simp [I, PCP.HarshaSudan.colorAPPrimeInstance, Nat.card_eq_fintype_card]
      exact hbase.trans_lt (by simpa [H, F] using hfull)
    have hbundle : PCP.HarshaSudan.apPrimeBundleDegree I ≤ (data n).b := by
      simpa [I, PCP.HarshaSudan.apPrimeBundleDegree, PCP.HarshaSudan.colorAPPrimeInstance,
        Nat.card_eq_fintype_card, Nat.add_assoc] using
          (data n).degree_budget I.psiDeg hdegreeHead
    have hquery : PCP.HarshaSudan.gapPCSQueryCount ((S n).mm + 2)
        (Fintype.card (H n)) ≤ (data n).b := by
      simpa [Nat.card_eq_fintype_card] using (data n).query_budget
    let supportSize := (PCP.HarshaSudan.apPrimePsiHat (data n).iota I).support.card *
      (7 * (2 * I.psiDeg + 2) + 4) + 1
    have hsupport : supportSize ≤ corollaryA4Headroom (S n).mm cpsi' := by
      exact apPrimeCircuitSupport_le_corollaryA4Headroom (data n).iota I hpsi
    have hcircuit : PCP.HarshaSudan.apPrimeGapPCSSize (data n).iota I ≤ (data n).b := by
      simpa [PCP.HarshaSudan.apPrimeGapPCSSize, supportSize, PCP.HarshaSudan.card_gridOf,
        Nat.card_eq_fintype_card] using (data n).circuit_budget supportSize hsupport
    have huniform :
        ((PCP.HarshaSudan.apPrimeUniformThreshold I
          (PCP.HarshaSudan.apPrimeBundleDegree I) : ℕ) : ℝ) /
            (Fintype.card (F n) : ℝ) ≤ τ := by
      simpa [PCP.HarshaSudan.apPrimeUniformThreshold, Nat.card_eq_fintype_card] using
        (data n).uniform_threshold I.psiDeg (PCP.HarshaSudan.apPrimeBundleDegree I)
          (hpsi.trans (by
            calc
              cpsi' ≤ (cpsi' + 1) * ((S n).mm + 2) := by nlinarith [(S n).mm_pos]
              _ ≤ corollaryA4Headroom (S n).mm cpsi' := Nat.le_max_left _ _))
          hbundle
    obtain ⟨J, hJd, hJt, hyes, hno⟩ :=
      hfield (F n) (data n).iota (data n).fs (data n).fs_injective
        (data n).b τ ((S n).mm + 9) hfieldGap hbundle hquery hcircuit huniform le_rfl
    refine ⟨J, hJd, ?_, hyes, hno⟩
    calc
      J.t = Fintype.card (F n) ^ ((S n).mm + 2) := hJt
      _ = Nat.card (F n) ^ ((S n).mm + 2) := by rw [Nat.card_eq_fintype_card]
      _ = (data n).t := (data n).query_count.symm
  choose J hJd hJt hJyes hJno using hraw
  have hrawProperties : ∀ n (φ : PCP.SizedThreeSAT n),
      ¬ PCP.sizedThreeSATSatisfiable φ →
        (rGapPCSModuloVerifier (J n φ) (by
          rw [hJt n φ]
          exact (data n).query_count_pos) (by omega)
          (data n).selectorBits).Properties ε := by
    intro n φ hnoφ
    have ht : 0 < (J n φ).t := by
      rw [hJt n φ]
      exact (data n).query_count_pos
    have hr : 1 ≤ (S n).mm + 9 := by omega
    have hq : 2 ≤ Fintype.card (F n) := by
      simpa only [Nat.card_eq_fintype_card] using (data n).outer_nontrivial
    have ha := (data n).analytic (J n φ).d (hJd n φ) (J n φ).d_le
    have hT11' : ∀
        (f : (Fin ((S n).mm + 3) → F n) → F n)
        (fp : PCP.HarshaSudan.HSPlane (F n) ((S n).mm + 3) →
          ↥(PCP.HarshaSudan.degreeLEPolynomialFinset (F n) 2 (J n φ).d))
        (L : Finset (MvPolynomial (Fin ((S n).mm + 3)) (F n))),
        PCP.HarshaSudan.IsHeavyList f (J n φ).d (δ / 2) L →
          Probability.eventProb
            (PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L) ≤ δ := by
      intro f fp L hL
      exact hT11 (F n) ((S n).mm + 3) (J n φ).d δ hδ hδone
        (hJd n φ) ha.fieldSize ha.meanDistance ha.polynomialCarrier
        f (rGapPCSPlaneOracle fp) L (rGapPCSPlaneOracle_degreeLE fp) hL
    have hdiv : (J n φ).t ∣ 2 ^ (data n).selectorBits := by
      rw [hJt n φ]
      exact (data n).query_count_dvd_selector
    have hselector :
        ((J n φ).t : ℝ) / (2 ^ (data n).selectorBits : ℕ) =
          1 / (Fintype.card (F n) : ℝ) := by
      calc
        ((J n φ).t : ℝ) / (2 ^ (data n).selectorBits : ℕ) =
            ((data n).t : ℝ) / (2 ^ (data n).selectorBits : ℕ) := by
              rw [hJt n φ]
        _ = 1 / (Nat.card (F n) : ℝ) := (data n).selector_ratio
        _ = 1 / (Fintype.card (F n) : ℝ) := by rw [Nat.card_eq_fintype_card]
    have hsecond :
        (4 * τ / δ + ((J n φ).t : ℝ) / (2 ^ (data n).selectorBits : ℕ)) +
          (4 * ((((S n).mm + 9) * (J n φ).d : ℕ) : ℝ) /
              (δ * ((Fintype.card (F n) : ℝ) - 1)) +
            1 / (Fintype.card (F n) : ℝ)) < ε / 2 := by
      rw [hselector]
      linarith [ha.claim12]
    exact rGapPCSModuloVerifier_properties_of_T11 (J n φ) ht hr hq hδ hτ.le
      (hJno n φ hnoφ) hdiv hT11' ha.johnson hδε hsecond
  let rawV (n : ℕ) (φ : PCP.SizedThreeSAT n) :=
    rGapPCSModuloVerifier (J n φ) (by
      rw [hJt n φ]
      exact (data n).query_count_pos) (by omega) (data n).selectorBits
  let eΩ (n : ℕ) :
      RGapPCSModuloRand (F n) ((S n).mm + 3) (data n).selectorBits ≃
        Fin (2 ^ baseRand n) := by
    apply rGapPCSModuloRand_finEquiv
    simpa only [Nat.card_eq_fintype_card] using (data n).card_outer
  let eQ₂ (n : ℕ) (φ : PCP.SizedThreeSAT n) :
      RGapPCSVarietyQuestion (F n) ((S n).mm + 3) (J n φ).t ≃ Q₂ n := by
    exact rGapPCS_q₂_finEquiv (hJt n φ)
  have hcards (n : ℕ) (φ : PCP.SizedThreeSAT n) :
      Fintype.card (F n) ≤ 2 ^ ans n ∧
        Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset (F n) 2 (J n φ).d) ≤
          2 ^ ans n ∧
        Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset (F n) 3
          (((S n).mm + 9) * (J n φ).d)) ≤ 2 ^ ans n := by
    have hq : 2 ≤ Fintype.card (F n) := by
      simpa only [Nat.card_eq_fintype_card] using (data n).outer_nontrivial
    simpa [ans] using rGapPCS_answerCards_le_commonAlphabet hq (J n φ).card_eq
      (J n φ).d_le (data n).repetitions_le_budget
  have hfieldBits (n : ℕ) : Fintype.card (F n) ≤
      2 ^ Nat.clog 2 (Fintype.card (F n)) := Nat.le_pow_clog (by norm_num) _
  have hfits (n : ℕ) (φ : PCP.SizedThreeSAT n) :
      Nat.clog 2 (Fintype.card (F n)) ≤ ans n ∧
        ((J n φ).d + 1) ^ 2 * Nat.clog 2 (Fintype.card (F n)) ≤ ans n ∧
        (((S n).mm + 9) * (J n φ).d + 1) ^ 3 *
          Nat.clog 2 (Fintype.card (F n)) ≤ ans n :=
    rGapPCS_coefficientTapes_fit (J n φ).d_le (data n).repetitions_le_budget _
  let ea (n : ℕ) (φ : PCP.SizedThreeSAT n) : F n ↪ Fin (2 ^ ans n) :=
    a4FieldAnswerEmbedding (hfieldBits n) (hfits n φ).1
  let ea₁ (n : ℕ) (φ : PCP.SizedThreeSAT n) :
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset (F n) 2 (J n φ).d) ↪ Fin (2 ^ ans n) :=
    a4PolynomialAnswerEmbedding (hfieldBits n) (hfits n φ).2.1
  let ea₂ (n : ℕ) (φ : PCP.SizedThreeSAT n) :
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset (F n) 3
        (((S n).mm + 9) * (J n φ).d)) ↪ Fin (2 ^ ans n) :=
    a4PolynomialAnswerEmbedding (hfieldBits n) (hfits n φ).2.2
  letI planeAnswerNonempty (n : ℕ) (φ : PCP.SizedThreeSAT n) :
      Nonempty ↥(PCP.HarshaSudan.degreeLEPolynomialFinset (F n) 2 (J n φ).d) :=
    ⟨⟨0, (PCP.HarshaSudan.mem_degreeLEPolynomialFinset _).mpr (by simp)⟩⟩
  letI varietyAnswerNonempty (n : ℕ) (φ : PCP.SizedThreeSAT n) :
      Nonempty ↥(PCP.HarshaSudan.degreeLEPolynomialFinset (F n) 3
        (((S n).mm + 9) * (J n φ).d)) :=
    ⟨⟨0, (PCP.HarshaSudan.mem_degreeLEPolynomialFinset _).mpr (by simp)⟩⟩
  let V : ∀ n, PCP.SizedThreeSAT n →
      AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
        (Fin (2 ^ ans n)) (Fin (2 ^ baseRand n)) := fun n φ =>
    transportAbstractedVerifier (rawV n φ) (eΩ n) (Equiv.refl _) (Equiv.refl _)
      (eQ₂ n φ) (ea n φ) (ea₁ n φ) (ea₂ n φ)
  have htransportProperties : ∀ n (φ : PCP.SizedThreeSAT n),
      ¬ PCP.sizedThreeSATSatisfiable φ → (V n φ).Properties ε := by
    intro n φ hnoφ
    exact transportAbstractedVerifier_properties (rawV n φ) (eΩ n)
      (Equiv.refl _) (Equiv.refl _) (eQ₂ n φ) (ea n φ) (ea₁ n φ) (ea₂ n φ)
      (hrawProperties n φ hnoφ)
  have htransportCompleteness : ∀ n (φ : PCP.SizedThreeSAT n),
      PCP.sizedThreeSATSatisfiable φ →
        ∃ (P : Q n → Fin (2 ^ ans n)) (P₁ : Q₁ n → Fin (2 ^ ans n))
          (P₂ : Q₂ n → Fin (2 ^ ans n)),
          ∀ r : Fin (2 ^ baseRand n),
            (V n φ).V₁ r (P ((V n φ).q r)) (P₁ ((V n φ).q₁ r)) ∧
              (V n φ).V₂ r (P ((V n φ).q r)) (P₂ ((V n φ).q₂ r)) := by
    intro n φ hsatφ
    have ht : 0 < (J n φ).t := by
      rw [hJt n φ]
      exact (data n).query_count_pos
    have hr : 1 ≤ (S n).mm + 9 := by omega
    obtain ⟨Praw, P₁raw, P₂raw, hrawAccept⟩ :=
      rGapPCSModuloVerifier_completeness (J n φ) ht hr (hJyes n φ hsatφ)
    let P : Q n → Fin (2 ^ ans n) := fun q => ea n φ (Praw q)
    let P₁ : Q₁ n → Fin (2 ^ ans n) := fun q => ea₁ n φ (P₁raw q)
    let P₂ : Q₂ n → Fin (2 ^ ans n) := fun q => ea₂ n φ (P₂raw ((eQ₂ n φ).symm q))
    refine ⟨P, P₁, P₂, ?_⟩
    intro r
    have hacc := hrawAccept ((eΩ n).symm r)
    change _ ∧ _ at hacc
    simpa [V, rawV, P, P₁, P₂, transportAbstractedVerifier,
      rGapPCSModuloVerifier,
      decodeAlphabet_of_encode] using hacc
  let instQ : ∀ n, Fintype (Q n) := fun _ => inferInstance
  let instQ₁ : ∀ n, Fintype (Q₁ n) := fun _ => inferInstance
  let instQ₂ : ∀ n, Fintype (Q₂ n) := fun _ => inferInstance
  have hQcard : ∀ n,
      Fintype.card (Q n) = 2 ^ ((S n).e * 2 * ((S n).mm + 3)) := by
    intro n
    exact (data n).pointQuestion_card
  have hbaseExact : ∀ n,
      baseRand n = (S n).e * 2 * (4 * (S n).mm + 17) := by
    intro n
    exact (data n).baseRandomness_eq
  have hansExact : ∀ n,
      ans n = ((data n).b + 2) ^ 6 * ((S n).e * 2) := by
    intro n
    simp only [ans]
    rw [(data n).outer_clog_eq]
  have hansPos : ∀ n, 0 < ans n := by
    intro n
    rw [hansExact n]
    exact Nat.mul_pos (by positivity) (Nat.mul_pos (data n).positiveExponent (by decide))
  have hCircuit :
      ∀ n (φ : PCP.SizedThreeSAT n) (r₁ r₂ : Fin (2 ^ baseRand n)),
        Cslib.Circuits.ecomplexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single fun bits =>
            let u := fun i => PCP.HarshaSudan.algBitAnswerFinEquiv (ans n)
              ((PCP.HarshaSudan.answerFlatten 3 (ans n)).symm bits i)
            decide ((V n φ).V₁ r₁ (u 0) (u 1) ∧ (V n φ).V₂ r₂ (u 0) (u 2))) ≤
          (1000 * (ans n) ^ 6 : ℕ) := by
    intro n φ r₁ r₂
    let f := Nat.clog 2 (Fintype.card (F n))
    have hf : 0 < f := by
      dsimp only [f]
      rw [(data n).outer_clog_eq]
      exact Nat.mul_pos (data n).positiveExponent (by decide)
    let : NeZero f := ⟨Nat.ne_of_gt hf⟩
    have hF : Fintype.card (F n) = 2 ^ f := by
      dsimp only [f]
      rw [(data n).outer_clog_eq]
      rw [← Nat.card_eq_fintype_card]
      exact (data n).card_outer
    have ht : 0 < (J n φ).t := by
      rw [hJt n φ]
      exact (data n).query_count_pos
    obtain ⟨c, heval, hsize⟩ := exists_a4ScheduledJointFrontierCircuit
      (data n) (J n φ) ht (by omega) ((eΩ n).symm r₁) ((eΩ n).symm r₂) hF
    apply le_trans (Cslib.Circuits.ecomplexity_le_of_computes c
      (Cslib.Circuits.Circuit.computes_single_iff.mpr ?_))
    · exact WithTop.coe_le_coe.mpr hsize
    · intro bits
      rw [heval]
      exact decide_eq_decide.mpr Iff.rfl
  have hbudget : ∀ n, (data n).b ≤
      (cpsi' + 1 + corollaryA4SupportHeadroom cpsi' + 35) *
        ((S n).mm + 4) ^ 2 * 2 ^ (S n).e := by
    intro n
    exact corollaryA4Budget_le_routePolynomial cpsi' (data n)
  let K := Croute * C₂
  have hK : 0 < K := Nat.mul_pos hCroute hC₂
  have hinput (n : ℕ) (hn : 2 ≤ n) :
      Croute * max 2 (C₂ * max 2 n) = K * n := by
    have hscaled : 2 ≤ C₂ * n := by nlinarith
    dsimp [K]
    rw [Nat.max_eq_right hn, Nat.max_eq_right hscaled]
    ring
  have hselected (n : ℕ) :
      (S n).mm = min (256 * m n) (S n).cap := by
    rw [hSmm n]
    dsimp [k]
    rw [hScap n]
  obtain ⟨CQ, hCQ, hquestion⟩ :=
    exists_selectedRoute_questionPower_bound K (corollaryA4RouteScale c₁) hK
  obtain ⟨CR, hCR, hrandom⟩ :=
    exists_corollaryA4BaseRandomness_bound hC₂ m hm S
  let B := cpsi' + 1 + corollaryA4SupportHeadroom cpsi' + 35
  obtain ⟨CA, hCA, hanswer⟩ :=
    exists_selectedRoute_answerPower_bound K (corollaryA4RouteScale c₁) B hK
  refine ⟨Q, Q₁, Q₂, ans, baseRand, instQ, instQ₁, instQ₂, V,
    htransportCompleteness, htransportProperties, ?_, ?_, ?_, hansPos, hCircuit⟩
  · refine ⟨CQ, hCQ, ?_⟩
    intro n hn
    have hcapRoute : (S n).cap =
        Nat.clog 2 (K * n) /
          (corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (K * n))) := by
      rw [(S n).route_dimension, hinput n hn]
    have hscaleRoute :
        corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (K * n)) ≤
          (S n).cap := by
      rw [← hinput n hn]
      exact (S n).route_scale_le_dimension
    have hpadding : (S n).mm * (S n).e <
        Nat.clog 2 (K * n) + (S n).mm := by
      rw [← hinput n hn]
      exact (data n).route_padding
    have hbound := hquestion n (m n) (Nat.clog 2 (K * n)) (S n).cap
      (S n).mm (S n).e hn (hm n) rfl (hselected n) (S n).cap_pos
      hcapRoute hscaleRoute hpadding
    rw [hQcard n]
    simpa only [← pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hbound
  · refine ⟨CR, hCR, ?_⟩
    intro n hn
    simp only [baseRand]
    push_cast
    exact hrandom n hn
  · refine ⟨CA, hCA, ?_⟩
    intro n hn
    have hcapRoute : (S n).cap =
        Nat.clog 2 (K * n) /
          (corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (K * n))) := by
      rw [(S n).route_dimension, hinput n hn]
    have hscaleRoute :
        corollaryA4RouteScale c₁ * Nat.clog 2 (Nat.clog 2 (K * n)) ≤
          (S n).cap := by
      rw [← hinput n hn]
      exact (S n).route_scale_le_dimension
    have hpadding : (S n).mm * (S n).e <
        Nat.clog 2 (K * n) + (S n).mm := by
      rw [← hinput n hn]
      exact (data n).route_padding
    have hbound := hanswer n (m n) (Nat.clog 2 (K * n)) (S n).cap
      (S n).mm (S n).e (data n).b hn (hm n) rfl (hselected n) (S n).cap_pos
      hcapRoute hscaleRoute hpadding (by simpa [B] using hbudget n)
    rw [hansExact n]
    have hclog : Nat.clog 2 (2 ^ (2 * (S n).e)) = (S n).e * 2 := by
      rw [Nat.clog_pow 2 (2 * (S n).e) (by norm_num)]
      ring
    rw [← hclog]
    exact hbound

end

end
end PCP.GoldreichSudan
