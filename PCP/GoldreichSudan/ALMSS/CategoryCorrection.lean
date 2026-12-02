import PCP.ABSSW.LDT.Weighted
import PCP.ALMSS.Defs
import PCP.ALMSS.Lemma66
import Probability.Average.Basic
import Probability.Average.Lemmas
import Probability.Events.Basic
import Probability.Events.Card
import Probability.Events.ProductConditioning
import PCP.GoldreichSudan.Lemma56.Construction

namespace PCP.GoldreichSudan

theorem test_avg_comp_eq_of_eventProb_eq
    {Omega A : Type*} [Fintype Omega] [Fintype A] [Nonempty Omega] [Nonempty A]
    [DecidableEq A] (q : Omega → A)
    (hprob : ∀ a : A,
      Probability.eventProb (fun omega : Omega => q omega = a) =
        Probability.eventProb (fun b : A => b = a))
    (f : A → ℝ) :
    Probability.avg (fun omega : Omega => f (q omega)) = Probability.avg f := by
  classical
  have hfiber : ∀ a : A,
      ((Finset.univ.filter (fun omega : Omega => q omega = a)).card : ℝ) /
          (Fintype.card Omega : ℝ) =
        1 / (Fintype.card A : ℝ) := by
    intro a
    calc
      ((Finset.univ.filter (fun omega : Omega => q omega = a)).card : ℝ) /
          (Fintype.card Omega : ℝ) =
          Probability.eventProb (fun omega : Omega => q omega = a) := by
        rw [Probability.eventProb_eq_filter_card_div]
        exact congrArg
          (fun s : Finset Omega => (s.card : ℝ) / (Fintype.card Omega : ℝ))
          (Finset.filter_congr_decidable Finset.univ
            (fun omega : Omega => q omega = a) (Classical.decPred _)).symm
      _ = Probability.eventProb (fun b : A => b = a) := hprob a
      _ = 1 / (Fintype.card A : ℝ) :=
        Probability.eventProb_singleton_eq_inv_card a
  unfold Probability.avg
  have hsum :
      (∑ omega : Omega, f (q omega)) =
        ∑ a : A, ∑ omega ∈ (Finset.univ.filter (fun omega : Omega => q omega = a)), f a := by
    calc
      (∑ omega : Omega, f (q omega)) =
          ∑ a : A, ∑ omega ∈ (Finset.univ.filter (fun omega : Omega => q omega = a)),
            f (q omega) := by
        symm
        exact Finset.sum_fiberwise (Finset.univ : Finset Omega) q (fun omega => f (q omega))
      _ = ∑ a : A, ∑ omega ∈ (Finset.univ.filter (fun omega : Omega => q omega = a)),
          f a := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro omega homega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at homega
        rw [homega]
  rw [hsum]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ((Finset.univ.filter (fun omega : Omega => q omega = a)).card : ℝ) *
        (f a / (Fintype.card Omega : ℝ)) =
      f a * (((Finset.univ.filter (fun omega : Omega => q omega = a)).card : ℝ) /
        (Fintype.card Omega : ℝ)) := by ring
    _ = f a * (1 / (Fintype.card A : ℝ)) := by rw [hfiber a]
    _ = f a / (Fintype.card A : ℝ) := by ring

theorem test_regular_nonempty
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K) :
    Nonempty (AlmssRegularVerifierRandomness K p h m scalar) := by
  obtain ⟨batch⟩ := almssGenuineBatchRandomness_nonempty nodesFirst hnodesFirst
  obtain ⟨curveParameter⟩ := almssFreshCurveParameter_nonempty scalar hfield
  exact ⟨
    { batch := batch
      anchorPoint := 0
      curveParameter := curveParameter
      lineParameter := 1
      lineDirection := 0 }⟩

theorem test_inputPrefix_avg_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (f : (Fin m → K) → ℝ) :
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (almssBatchPrefix (K := K) (m := m) (n := m) R.batch.1 (by
          simp only [mPrime]
          omega))) =
      Probability.avg f := by
  letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) :=
    test_regular_nonempty nodesFirst hnodesFirst scalar hfield
  apply test_avg_comp_eq_of_eventProb_eq
  intro a
  exact almssRegularVerifier_inputPrefix_eventProb_eq nodesFirst hnodesFirst scalar hfield
    (fun x => x = a)

theorem test_point_avg_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (f : (Fin (mPrime m + 1) → K) → ℝ) :
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (fun j =>
          curveEval
              (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
                scalar R) R.curveParameter j +
            (R.lineParameter : K) * R.lineDirection j)) =
      Probability.avg f := by
  letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) :=
    test_regular_nonempty nodesFirst hnodesFirst scalar hfield
  apply test_avg_comp_eq_of_eventProb_eq
  intro a
  exact almssRegularVerifier_point_eventProb_eq levelTag blockTag enum nodesTwo nodesFirst
    hnodesFirst nodesRestrict scalar hcard hfield (fun x => x = a)

theorem test_line_avg_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (f : AlmssLine K m → ℝ) :
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (almssLineThrough
          (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar R) R.curveParameter R.lineDirection)) =
      Probability.avg f := by
  letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) :=
    test_regular_nonempty nodesFirst hnodesFirst scalar hfield
  apply test_avg_comp_eq_of_eventProb_eq
  intro line
  exact almssRegularVerifier_line_eventProb_eq levelTag blockTag enum nodesTwo nodesFirst
    hnodesFirst nodesRestrict scalar hcard hfield (fun x => x = line)

noncomputable def test_genuineCurveAddress
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar :=
  ⟨almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R,
    ⟨(R.batch, R.anchorPoint), rfl⟩⟩

noncomputable def test_supportedCurveAddress
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar :=
  Set.equivOfEq
    (almssGenuineCurveSupport_eq_verifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar)
    (test_genuineCurveAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R)

theorem test_genuineCurve_avg_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (f : AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar → ℝ) :
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (test_genuineCurveAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar R)) =
      Probability.avg f := by
  obtain ⟨R₀⟩ := test_regular_nonempty nodesFirst hnodesFirst scalar hfield
  letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) := ⟨R₀⟩
  letI : Nonempty
      (AlmssGenuineCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar) :=
    ⟨test_genuineCurveAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R₀⟩
  apply test_avg_comp_eq_of_eventProb_eq
  intro C
  simpa [test_genuineCurveAddress, Subtype.ext_iff] using
    (almssRegularVerifierCurve_eventProb_eq levelTag blockTag enum nodesTwo hnodesTwo nodesFirst
      nodesRestrict scalar hcard hfield (fun curve => curve = C.1))

theorem test_supportedCurve_avg_eq
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (f : AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar → ℝ) :
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (test_supportedCurveAddress levelTag blockTag enum nodesTwo nodesFirst hnodesFirst
          nodesRestrict scalar R)) =
      Probability.avg f := by
  let e := Set.equivOfEq
    (almssGenuineCurveSupport_eq_verifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar)
  calc
    Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        f (test_supportedCurveAddress levelTag blockTag enum nodesTwo nodesFirst hnodesFirst
          nodesRestrict scalar R)) =
        Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          (fun C => f (e C))
            (test_genuineCurveAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar R)) := by rfl
    _ = Probability.avg (fun C => f (e C)) :=
      test_genuineCurve_avg_eq levelTag blockTag enum nodesTwo hnodesTwo nodesFirst hnodesFirst
        nodesRestrict scalar hcard hfield (fun C => f (e C))
    _ = Probability.avg f := Probability.avg_equiv e f

noncomputable def test_regularSupportedQueryAddresses
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    AlmssSupportedQueryAddresses levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar := by
  let curve := almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar R
  let line := almssLineThrough curve R.curveParameter R.lineDirection
  let A := almssBatchQueryAddresses (p := p) R.batch.1 curve line R.curveParameter R.lineParameter
  exact (A.1, (A.2.1, (A.2.2.1,
    almssRegularVerifierSupportedCurveAddress levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar R)))

noncomputable def test_regularSupportedVerifierData
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K) :
    LinearInnerVerifierData (ZMod 2) p ell (p + 3) (ellPP h m * k) := by
  letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) :=
    almssRegularVerifierRandomness_nonempty nodesFirst hnodesFirst scalar hfield
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  exact
    { n := Fintype.card (Fin m → K)
      N := Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)
      Rand := AlmssRegularVerifierRandomness K p h m scalar
      E := almssInputEncoding H Eorig b
      P := fun L x =>
        almssSupportedProofTable scalar b hh
          (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L
            (flatten x) (almssWidthThreeAuxPositive L (flatten x)) levelTag)
      query := fun _ R s =>
        almssSupportedFiniteQuery levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
          (test_regularSupportedQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
            hnodesFirst nodesRestrict scalar R) s
      cond := fun L R =>
        LinearConditions.mk (almssBinaryConditionMatrix
          (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch.1
            (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
            R.curveParameter R.lineParameter
            (fun i => almssForcedScalar scalar (almssInputBatchNode i)))) }

theorem test_categorywise_avg_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (d : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → ℝ)
    (e : AlmssRegularVerifierRandomness K p h m scalar → ℝ)
    (hquery : ∀ R s,
      d (almssSupportedFiniteQuery levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
        (almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          hnodesFirst nodesRestrict scalar R) s) ≤ e R) :
    (∀ i : Fin p,
      Probability.avg (fun a : Fin m → K =>
        d (Sum.inl (i, almssInputAddressEquiv (K := K) m a))) ≤ Probability.avg e) ∧
    Probability.avg (fun point : Fin (mPrime m + 1) → K =>
      d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar (Sum.inl point)))) ≤ Probability.avg e ∧
    Probability.avg (fun line : AlmssLine K m =>
      d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar (Sum.inr (Sum.inl line))))) ≤ Probability.avg e ∧
    Probability.avg (fun curve :
      AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar =>
      d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar (Sum.inr (Sum.inr curve))))) ≤ Probability.avg e := by
  constructor
  · intro i
    rw [← almssRegularVerifier_inputPrefix_avg_eq nodesFirst hnodesFirst scalar hfield]
    apply Probability.avg_le_avg
    intro R
    simpa [almssSupportedFiniteQuery, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses] using hquery R (finSumFinEquiv (Sum.inl i))
  constructor
  · rw [← almssRegularVerifier_point_avg_eq levelTag blockTag enum nodesTwo nodesFirst hnodesFirst
      nodesRestrict scalar hcard hfield]
    apply Probability.avg_le_avg
    intro R
    simpa [almssSupportedFiniteQuery, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses, almssSupportedThreeProofQueries, almssLineThrough] using
      hquery R (finSumFinEquiv (Sum.inr (0 : Fin 3)))
  constructor
  · rw [← almssRegularVerifier_line_avg_eq levelTag blockTag enum nodesTwo nodesFirst hnodesFirst
      nodesRestrict scalar hcard hfield]
    apply Probability.avg_le_avg
    intro R
    simpa [almssSupportedFiniteQuery, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses, almssSupportedThreeProofQueries, almssLineThrough] using
      hquery R (finSumFinEquiv (Sum.inr (1 : Fin 3)))
  · calc
      Probability.avg (fun curve :
          AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar =>
          d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
            nodesRestrict scalar (Sum.inr (Sum.inr curve))))) =
          Probability.avg (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
            d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
              nodesRestrict scalar (Sum.inr (Sum.inr
                (almssRegularVerifierSupportedCurveAddress levelTag blockTag enum nodesTwo
                  nodesFirst hnodesFirst nodesRestrict scalar R)))))) :=
        (almssRegularVerifier_supportedCurve_avg_eq levelTag blockTag enum nodesTwo hnodesTwo
          nodesFirst hnodesFirst nodesRestrict scalar hcard hfield
          (fun curve =>
            d (Sum.inr (almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
              nodesRestrict scalar (Sum.inr (Sum.inr curve)))))).symm
      _ ≤ Probability.avg e := by
        apply Probability.avg_le_avg
        intro R
        simpa [almssSupportedFiniteQuery, almssRegularSupportedVerifierQueryAddresses,
          almssBatchQueryAddresses, almssSupportedThreeProofQueries] using
          hquery R (finSumFinEquiv (Sum.inr (2 : Fin 3)))

theorem test_regularQueryAddresses_eq
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        hnodesFirst nodesRestrict scalar R =
      almssSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict scalar (almssVerifierRandomnessOfRegular R) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    rfl

theorem test_regularCompleteness
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin p → Sym (ZMod 2) ell) (hsat : L.Sat (flatten x))
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts L R
      ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).canonical
        L x) := by
  let Vreg := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
    hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Vold := almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
  let Rold := almssVerifierRandomnessOfRegular R
  have hold := almssSupportedVerifierData_completeness enum levelTag blockTag Eorig Eaux hzero
    hone hq b hh nodesTwo hnodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
    hcard L x hsat Rold
  have hquery := almssRegularSupportedVerifierQueryAddresses_eq levelTag blockTag enum nodesTwo
    nodesFirst hnodesFirst nodesRestrict scalar R
  have hquery' :
      almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          hnodesFirst nodesRestrict scalar R =
        almssSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict scalar Rold := by
    simpa [Rold] using hquery
  have hcond : Vreg.cond L R = Vold.cond L Rold := by
    rfl
  have hview : Vreg.view L (Vreg.canonical L x) R =
      Vold.view L (Vold.canonical L x) Rold := by
    funext z
    unfold LinearInnerVerifierData.view LinearInnerVerifierData.canonical
    dsimp [Vreg, Vold, almssRegularSupportedVerifierData, almssSupportedVerifierData]
    rw [hquery']
    rfl
  unfold LinearInnerVerifierData.accepts at hold ⊢
  rw [hcond, hview]
  exact hold

theorem test_regularPointLine_rejection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let value := almssResponseDecode b (V.view L X R)
      value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
        ∑ j : Fin (dParam h m),
          value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
            (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ)) ≤
      V.rejProb L X := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  change Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let value := almssResponseDecode b (V.view L X R)
      value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
        ∑ j : Fin (dParam h m),
          value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
            (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ)) ≤
    Probability.eventProb (fun R => ¬ V.accepts L R X)
  apply Probability.eventProb_mono
  intro R hbad
  dsimp at hbad
  intro haccept
  let w := V.view L X R
  let value := almssResponseDecode b w
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  have hbits : almssResponseBits b (almssResponseDecode b w) = w :=
    almssResponseBits_decode b w
  have hmatrix :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch.1
          (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
          R.curveParameter R.lineParameter
          (fun i => almssForcedScalar scalar (almssInputBatchNode i))))).Sat w := by
    simpa [V, w, LinearInnerVerifierData.accepts, almssRegularSupportedVerifierData] using
      haccept
  have hpad := almssCombined_sat_padding enum blockTag Eorig Eaux hzero hone hq L b hh
    R.batch.1 (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
    R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
    (almssResponseDecode b w) (by simpa [hbits] using hmatrix)
  have hpoint := almssCombined_sat_pointLine enum blockTag Eorig Eaux hzero hone hq L b hh
    R.batch.1 (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
    R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
    (almssResponseDecode b w) (by simpa [hbits] using hmatrix)
  have hpoint' :
      ∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssPointLineProofRow (R.lineParameter : K)) a s * value a s = 0 := by
    simpa [value] using hpoint
  have hfield := almssPointLineRow_decode_eq hh (R.lineParameter : K) value hpoint'
    hpad.2.1 hpad.2.2
  exact hbad (by simpa [value] using hfield)

theorem test_regularLineCurve_rejection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let value := almssResponseDecode b (V.view L X R)
      value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            (R.curveParameter : K) ^ (r : ℕ)) ≤ V.rejProb L X := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  change Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let value := almssResponseDecode b (V.view L X R)
      value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
        ∑ r : Fin (ellPP h m),
          value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
            (R.curveParameter : K) ^ (r : ℕ)) ≤
    Probability.eventProb (fun R => ¬ V.accepts L R X)
  apply Probability.eventProb_mono
  intro R hbad
  dsimp at hbad
  intro haccept
  let w := V.view L X R
  let value := almssResponseDecode b w
  have hcard' : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m + 1 := by omega
  have hbits : almssResponseBits b (almssResponseDecode b w) = w :=
    almssResponseBits_decode b w
  have hmatrix :
      (LinearConditions.mk (almssBinaryConditionMatrix
        (almssCombinedRho blockTag enum Eorig Eaux hzero hone hq L b hh R.batch.1
          (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
          R.curveParameter R.lineParameter
          (fun i => almssForcedScalar scalar (almssInputBatchNode i))))).Sat w := by
    simpa [V, w, LinearInnerVerifierData.accepts, almssRegularSupportedVerifierData] using
      haccept
  have hpad := almssCombined_sat_padding enum blockTag Eorig Eaux hzero hone hq L b hh
    R.batch.1 (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict hnodesRestrict hcard'
    R.curveParameter R.lineParameter (fun i => almssForcedScalar scalar (almssInputBatchNode i))
    (almssResponseDecode b w) (by simpa [hbits] using hmatrix)
  have hlineCurve := almssCombined_sat_lineCurveAtZero enum blockTag Eorig Eaux hzero hone hq L b
    hh R.batch.1 (almssForcedScalar scalar) nodesFirst hnodesFirst nodesRestrict
    hnodesRestrict hcard' R.curveParameter R.lineParameter
    (fun i => almssForcedScalar scalar (almssInputBatchNode i)) (almssResponseDecode b w)
    (by simpa [hbits] using hmatrix)
  have hlineCurve' :
      ∑ a : Fin (p + 3), ∑ s : Fin (ellPP h m),
        almssProofRow (almssLineCurveAtZeroProofRow (R.curveParameter : K)) a s * value a s =
          0 := by
    simpa [value] using hlineCurve
  have hfield := almssLineCurveAtZeroRow_decode_eq hh (R.curveParameter : K) value hlineCurve'
    hpad.2.1
  exact hbad (by simpa [value] using hfield)

theorem test_regularView_lift
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (R : AlmssRegularVerifierRandomness K p h m scalar)
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    (almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L
      (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X)
      (almssVerifierRandomnessOfRegular R) =
    (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).view L X R := by
  let Rold := almssVerifierRandomnessOfRegular R
  calc
    _ = (almssSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard).view L X Rold :=
      almssSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard L Rold X
    _ = _ := by
      funext z
      unfold LinearInnerVerifierData.view
      dsimp [almssSupportedVerifierData, almssRegularSupportedVerifierData]
      rw [almssRegularSupportedVerifierQueryAddresses_eq levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R]

theorem test_regularDecodedLine_rejection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval (R.lineParameter : K) ≠
        almssDecodedPointOracle hh b Xold A.2.1) ≤ V.rejProb L X := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  change Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval (R.lineParameter : K) ≠
        almssDecodedPointOracle hh b Xold A.2.1) ≤ V.rejProb L X
  calc
    _ = Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        let value := almssResponseDecode b (V.view L X R)
        value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
          ∑ j : Fin (dParam h m),
            value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
              (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ)) := by
      apply congrArg Probability.eventProb
      funext R
      dsimp
      let Rold := almssVerifierRandomnessOfRegular R
      let Aold := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict Rold scalar
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
      let valueOld := almssResponseDecode b (Vold.view L Xold Rold)
      let value := almssResponseDecode b (V.view L X R)
      have hAq := almssRegularSupportedVerifierQueryAddresses_eq levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      have hAraw := congrArg almssSupportedRawQuery hAq
      change almssSupportedRawQuery A = Aold at hAraw
      have hApoint : A.2.1 = Aold.2.1 := congrArg (fun q => q.2.1) hAraw
      have hAline : A.2.2.1 = Aold.2.2.1 := congrArg (fun q => q.2.2.1) hAraw
      have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard hfresh L R X
      have hvalue : valueOld = value := congrArg (almssResponseDecode b) hview
      have h0 := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard L Rold Xold (⟨0, by omega⟩ : Fin 3) ⟨0, ellPP_pos hh⟩
      have h0' : value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ =
          almssDecodedPointOracle hh b Xold A.2.1 := by
        rw [hApoint]
        rw [← hvalue]
        simpa [valueOld, Vold, Aold, Rold, almssDecodedPointOracle,
          almssThreeProofQueries] using h0
      have hline := almssDecodedLineOracle_eval (hh := hh) b Xold Aold.2.2.1
        (R.lineParameter : K)
      have hline' :
          (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval (R.lineParameter : K) =
            ∑ j : Fin (dParam h m),
              value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
                (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ) := by
        rw [hAline]
        rw [hline]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
          hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
          hcard L Rold Xold (⟨1, by omega⟩ : Fin 3) (Fin.castLE (dParam_le_ellPP hh) j)
        rw [← hvalue]
        simpa [valueOld, Vold, Aold, Rold, almssThreeProofQueries] using hj'.symm
      change
        ((almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval (R.lineParameter : K) ≠
          almssDecodedPointOracle hh b Xold A.2.1) =
          (value (finSumFinEquiv (Sum.inr (0 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
            ∑ j : Fin (dParam h m),
              value (finSumFinEquiv (Sum.inr (1 : Fin 3)))
                (Fin.castLE (dParam_le_ellPP hh) j) * (R.lineParameter : K) ^ (j : ℕ))
      rw [hline', ← h0']
      simp [eq_comm]
    _ ≤ V.rejProb L X := by
      simpa [V] using almssRegularSupportedVerifierData_pointLine_rejection_le enum levelTag
        blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
        hnodesRestrict scalar hcard hfresh L X

theorem test_regularLineFailRate_le_rejProb_add
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    let f := almssDecodedPointOracle hh b Xold
    let B := almssDecodedLineOracle (hh := hh) b Xold
    PCP.ALMSS.lineFailRate f B ≤ V.rejProb L X + 1 / (Fintype.card K : ℝ) := by
  dsimp
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let f := almssDecodedPointOracle hh b Xold
  let B := almssDecodedLineOracle (hh := hh) b Xold
  let Point := Fin (mPrime m + 1) → K
  let Inner := Point × Kˣ
  let Estandard : ((Point × Point) × Kˣ) → Prop := fun sample =>
    (B sample.1).eval (sample.2 : K) ≠
      f (PCP.ALMSS.lineMap sample.1.1 sample.1.2 (sample.2 : K))
  let Eproduct : Point × Inner → Prop := fun sample =>
    (B (sample.1, sample.2.1)).eval (sample.2.2 : K) ≠
      f (PCP.ALMSS.lineMap sample.1 sample.2.1 (sample.2.2 : K))
  have hline := almssLineFailRate_le_units (m := mPrime m + 1) f B
  have hassoc : Probability.eventProb Estandard = Probability.eventProb Eproduct := by
    apply Probability.eventProb_equiv (Equiv.prodAssoc Point Point Kˣ)
    intro sample
    rfl
  have hline' :
      PCP.ALMSS.lineFailRate f B ≤ Probability.eventProb Eproduct + 1 / (Fintype.card K : ℝ) := by
    rw [← hassoc]
    simpa [Estandard, Point] using hline
  have hsample := almssRegularVerifier_pointLineSample_eventProb_eq levelTag blockTag enum
    nodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh Eproduct
  have hevent :
      Probability.eventProb Eproduct =
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
            nodesFirst hnodesFirst nodesRestrict scalar R
          (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) := by
    rw [← hsample]
    apply congrArg Probability.eventProb
    funext R
    simp [Eproduct, Point, Inner, almssRegularSupportedVerifierQueryAddresses,
      almssBatchQueryAddresses, almssLineThrough]
    have hpoint :
        PCP.ALMSS.lineMap
            (curveEval
              (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
                nodesRestrict scalar R)
              (R.curveParameter : K))
            R.lineDirection (R.lineParameter : K) =
          fun j =>
            curveEval
                (almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst
                  nodesRestrict scalar R)
                (R.curveParameter : K) j +
              (R.lineParameter : K) * R.lineDirection j := by
      funext j
      rfl
    rw [hpoint]
  have hrejection := almssRegularSupportedVerifierData_decodedLine_rejection_le enum levelTag
    blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
    hnodesRestrict scalar hcard hfresh L X
  have hrejection' :
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
            nodesFirst hnodesFirst nodesRestrict scalar R
          (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) ≤ V.rejProb L X := by
    simpa [B, f, V, Xold] using hrejection
  calc
    PCP.ALMSS.lineFailRate f B ≤
        Probability.eventProb Eproduct + 1 / (Fintype.card K : ℝ) := hline'
    _ = Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
            nodesFirst hnodesFirst nodesRestrict scalar R
          (B A.2.2.1).eval (R.lineParameter : K) ≠ f A.2.1) +
        1 / (Fintype.card K : ℝ) := by rw [hevent]
    _ ≤ V.rejProb L X + 1 / (Fintype.card K : ℝ) := by gcongr

theorem test_regularDecodedCurve_rejection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k)) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval 0 ≠
        (almssDecodedCurveOracle b Xold A.2.2.2).eval (R.curveParameter : K)) ≤
      V.rejProb L X := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  change Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval 0 ≠
        (almssDecodedCurveOracle b Xold A.2.2.2).eval (R.curveParameter : K)) ≤
    V.rejProb L X
  calc
    _ = Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        let value := almssResponseDecode b (V.view L X R)
        value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
          ∑ r : Fin (ellPP h m),
            value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
              (R.curveParameter : K) ^ (r : ℕ)) := by
      apply congrArg Probability.eventProb
      funext R
      dsimp
      let Rold := almssVerifierRandomnessOfRegular R
      let Aold := almssVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
        nodesRestrict Rold scalar
      let A := almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      let Vold := almssVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
      let valueOld := almssResponseDecode b (Vold.view L Xold Rold)
      let value := almssResponseDecode b (V.view L X R)
      have hAq := almssRegularSupportedVerifierQueryAddresses_eq levelTag blockTag enum nodesTwo
        nodesFirst hnodesFirst nodesRestrict scalar R
      have hAraw := congrArg almssSupportedRawQuery hAq
      change almssSupportedRawQuery A = Aold at hAraw
      have hAline : A.2.2.1 = Aold.2.2.1 := congrArg (fun q => q.2.2.1) hAraw
      have hAcurve : (A.2.2.2 : AlmssCurve K h m) = Aold.2.2.2 :=
        congrArg (fun q => q.2.2.2) hAraw
      have hview := almssRegularSupportedVerifierData_view_lift enum levelTag blockTag Eorig Eaux
        hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard hfresh L R X
      have hvalue : valueOld = value := congrArg (almssResponseDecode b) hview
      have hlinezero :
          (almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval 0 =
            value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ := by
        rw [hAline]
        have hline := almssDecodedLineOracle_eval (hh := hh) b Xold Aold.2.2.1 0
        rw [hline]
        let jzero : Fin (dParam h m) := ⟨0, dParam_pos hh⟩
        rw [Finset.sum_eq_single jzero]
        · have h0 := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
            hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
            hcard L Rold Xold (⟨1, by decide⟩ : Fin 3)
            (Fin.castLE (dParam_le_ellPP hh) jzero)
          rw [← hvalue]
          simpa [valueOld, Vold, Aold, Rold, almssThreeProofQueries, jzero] using h0.symm
        · intro j hj hne
          have hjne : (j : ℕ) ≠ 0 := by
            intro hj0
            apply hne
            apply Fin.ext
            exact hj0
          have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hjne
          simp [zero_pow (Nat.ne_of_gt hjpos)]
        · simp
      have hcurve :
          (almssDecodedCurveOracle b Xold A.2.2.2).eval (R.curveParameter : K) =
            ∑ r : Fin (ellPP h m),
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                (R.curveParameter : K) ^ (r : ℕ) := by
        rw [hAcurve]
        have hcurve' := almssDecodedCurveOracle_eval b Xold Aold.2.2.2
          (R.curveParameter : K)
        rw [hcurve']
        apply Finset.sum_congr rfl
        intro r hr
        have hr' := almssVerifierData_view_proof_coord enum levelTag blockTag Eorig Eaux
          hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
          hcard L Rold Xold (⟨2, by decide⟩ : Fin 3) r
        have hcoef :
            almssAnswerDecode b
                (Xold (Sum.inr (almssProofAddressEquiv (K := K) h m
                  (Sum.inr (Sum.inr Aold.2.2.2))))) r =
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r := by
          rw [← hvalue]
          simpa [valueOld, Vold, Aold, Rold, almssThreeProofQueries] using hr'.symm
        rw [hcoef]
      change
        ((almssDecodedLineOracle (hh := hh) b Xold A.2.2.1).eval 0 ≠
          (almssDecodedCurveOracle b Xold A.2.2.2).eval (R.curveParameter : K)) =
          (value (finSumFinEquiv (Sum.inr (1 : Fin 3))) ⟨0, ellPP_pos hh⟩ ≠
            ∑ r : Fin (ellPP h m),
              value (finSumFinEquiv (Sum.inr (2 : Fin 3))) r *
                (R.curveParameter : K) ^ (r : ℕ))
      rw [hlinezero, hcurve]
    _ ≤ V.rejProb L X := by
      simpa [V] using almssRegularSupportedVerifierData_lineCurve_rejection_le enum levelTag
        blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
        hnodesRestrict scalar hcard hfresh L X

set_option maxHeartbeats 800000 in
theorem test_regularConditionTwo_violation_eventProb_ge
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m d : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hPtotal : P.totalDegree ≤ d)
    (hdegree : mPrime m + 1 < P.degreeOf 0)
    (hfield : d < Fintype.card K) :
    (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
          ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ)) ≤
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        PCP.ABSSW.weightedUnivariateTestValue
          (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst)
          (fun x => MvPolynomial.eval (Fin.cons x R.batch.1.common) P) ≠ 0) := by
  classical
  let Tail := Fin (mPrime m) → K
  let Pair := K × Kˣ
  let Alpha := Fin (mPrime m + 3) ↪ K
  let base : Tail → Alpha → Prop := fun tail alpha =>
    PCP.ABSSW.weightedUnivariateTestValue alpha
      (fun x => MvPolynomial.eval (Fin.cons x tail) P) ≠ 0
  let affine : Pair → Alpha ≃ Alpha := fun pair =>
    Equiv.embeddingCongr (Equiv.refl (Fin (mPrime m + 3)))
      ((Equiv.mulLeft₀ (pair.2 : K) (Units.ne_zero pair.2)).trans
        (Equiv.addLeft pair.1))
  let lifted : Tail × (Pair × Alpha) → Prop := fun q =>
    base q.1 (affine q.2.1 q.2.2)
  let unsheared : Tail × (Pair × Alpha) → Prop := fun q => base q.1 q.2.2
  let shear : Tail × (Pair × Alpha) ≃ Tail × (Pair × Alpha) :=
    { toFun := fun q => (q.1, (q.2.1, affine q.2.1 q.2.2))
      invFun := fun q => (q.1, (q.2.1, (affine q.2.1).symm q.2.2))
      left_inv := by
        intro q
        rcases q with ⟨tail, pair, alpha⟩
        simp
      right_inv := by
        intro q
        rcases q with ⟨tail, pair, alpha⟩
        simp }
  let reorder : Tail × (Pair × Alpha) ≃ (Tail × Alpha) × Pair :=
    ((Equiv.refl Tail).prodCongr (Equiv.prodComm Pair Alpha)).trans
      (Equiv.prodAssoc Tail Alpha Pair).symm
  let genuine : AlmssGenuineBatchRandomness (K := K) m → Prop := fun r =>
    PCP.ABSSW.weightedUnivariateTestValue
      (almssConditionTwoAffineEmbedding r.1 nodesFirst hnodesFirst)
      (fun x => MvPolynomial.eval (Fin.cons x r.1.common) P) ≠ 0
  have hbatch :
      Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) =
        Probability.eventProb genuine := by
    calc
      Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) =
          Probability.eventProb (fun q : (Tail × Alpha) × Pair => base q.1.1 q.1.2) := by
        symm
        exact PCP.ALMSS.eventProb_prod_fst (fun q : Tail × Alpha => base q.1 q.2)
      _ = Probability.eventProb unsheared := by
        apply Probability.eventProb_equiv reorder.symm
        intro q
        rfl
      _ = Probability.eventProb lifted := by
        apply Probability.eventProb_equiv shear.symm
        intro q
        change base q.1 q.2.2 ↔
          base q.1 (affine q.2.1 ((affine q.2.1).symm q.2.2))
        simp
      _ = Probability.eventProb genuine := by
        apply Probability.eventProb_equiv almssGenuineBatchRandomnessEquiv.symm
        intro q
        rcases q with ⟨tail, pair, alpha⟩
        change lifted (tail, pair, alpha) ↔
          genuine (almssGenuineBatchRandomnessEquiv.symm (tail, pair, alpha))
        rfl
  let Extra :=
    (((Fin (mPrime m + 1) → K) ×
      ((Fin (mPrime m + 1) → K) × Kˣ)) × AlmssFreshCurveParameter scalar)
  letI : Nonempty (AlmssFreshCurveParameter scalar) :=
    almssFreshCurveParameter_nonempty scalar hfresh
  letI : Nonempty Extra := inferInstance
  have hregular :
      Probability.eventProb genuine =
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          genuine R.batch) := by
    symm
    calc
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          genuine R.batch) =
          Probability.eventProb (fun q : AlmssGenuineBatchRandomness (K := K) m × Extra =>
            genuine q.1) := by
        apply Probability.eventProb_equiv (almssRegularVerifierRandomnessEquiv scalar)
        intro R
        rfl
      _ = Probability.eventProb genuine :=
        PCP.ALMSS.eventProb_prod_fst genuine
  have hcore := almssConditionTwo_randomInjection_eventProb_ge P hPtotal hdegree hfield
  calc
    (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
          (((Fintype.card K - P.degreeOf 0 : ℕ) : ℝ) /
            ((Fintype.card K - (mPrime m + 2) : ℕ) : ℝ)) ≤
        Probability.eventProb (fun q : Tail × Alpha => base q.1 q.2) := by
      simpa [Tail, Alpha, base, Nat.add_assoc] using hcore
    _ = Probability.eventProb genuine := hbatch
    _ = Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        PCP.ABSSW.weightedUnivariateTestValue
          (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst)
          (fun x => MvPolynomial.eval (Fin.cons x R.batch.1.common) P) ≠ 0) := by
      simpa [genuine] using hregular

end PCP.GoldreichSudan
