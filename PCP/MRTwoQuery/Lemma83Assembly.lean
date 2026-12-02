import PCP.MRTwoQuery.HadLRConstruction

/-!
# Lemma 8.3: the Section 11 Had-LR construction algorithm

This file assembles the per-tuple `section11UniformLeftReader`
(`PCP.MRTwoQuery.HadLRConstruction`) into a single `HadLRConstructionAlgorithm`
(Lemma 8.3 of Moshkovitz–Raz), and proves the displayed size / block / degree
bounds promised by `Lemma83HadLRConstructionOutput`.

The list-decoding soundness is `section11_eventProb_noMessageBadEvent_le_ten_delta`
(Proposition 11.0.3's randomized-oracle coupling), the encoding is
`section11_uniformEncoding_edge`, and the list-size bound is
`section11_uniformListDecoder_length_le_twoOverDeltaCubed`; no further hypotheses enter.  The
structural parameters are the graph cardinalities.
-/

namespace PCP.MRTwoQuery
section

open DHK DHK.HadLintest

noncomputable section

open scoped BigOperators

variable {F Dir : Type} {m k N : ℕ} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Dir] [DecidableEq Dir]
  [Nonempty (Fin N)]
  [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)]
  [Fintype Fˣ]

/-- A canonical tuple collection used to read off the tuple-independent right
degree profile. -/
def section11ZeroTuple (F : Type) [Zero F] (m k N : ℕ) :
    Fin N → Fin k → HadAmbient F m :=
  fun _ _ => 0

/-- The Lemma 8.3 structural parameters of the Section 11 Had-LR reader: the
graph cardinalities.  `degRight` is the (crude) total edge
count, an upper bound on every right degree. -/
def section11HadLRParams (F Dir : Type) [Field F] [Fintype F] [DecidableEq F]
    [Fintype Dir] (m k N : ℕ) [Nonempty (Fin N)] [Nonempty (HadAmbient F m)] :
    EdgeReaderStructuralParameters where
  size :=
    Fintype.card (Section11HadLRLeft F m N) + Fintype.card (Section11HadLRRight Dir) +
      Fintype.card (Section11HadLREdge F m k N)
  block := k + 1
  degLeft := Fintype.card (HadLREdgeParam F k)
  degRight := Fintype.card (Section11HadLREdge F m k N)
  size_pos := by
    have : 0 < Fintype.card (Section11HadLRRight Dir) := Fintype.card_pos
    omega
  degLeft_pos := by
    have : Nonempty {α : F // α ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    exact Fintype.card_pos
  degRight_pos := by
    have : Nonempty {α : F // α ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    exact Fintype.card_pos

/--
**Lemma 8.3 construction algorithm** (§11): the Section 11
uniform Had-LR reader, viewed as a single `HadLRConstructionAlgorithm`.

All structural, encoding, and list-decoding fields are discharged from the
Section 11 facts; the soundness constant is the uniform `10` from
Proposition 11.0.3.
-/
def section11HadLRAlgorithm
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard)
    (hm : 0 < m)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) * Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hdeltaMin_lt_one : hadLRDeltaMin source < 1) :
    HadLRConstructionAlgorithm where
  sourceDomain := hadamardFunctionDomain F m
  source := source
  tupleArity := k
  tupleCount := N
  params := section11HadLRParams F Dir m k N
  quality := section11HadLRQuality source hdeltaMin_lt_one
  soundnessConstant := 10
  soundnessConstant_pos := by norm_num
  uniformStructure := section11UniformStructure F Dir m k N
  uniformMaps := section11UniformMaps S
  instanceOf := fun tuple =>
    section11UniformLeftReader S source hcard hm hDir hdeltaMin_lt_one tuple
  output_sat_trivial := fun _ _ _ => trivial
  output_uniformEncoding := fun tuple f e =>
    section11_uniformEncoding_edge S tuple f e
  output_uniformListDecoding := by
    intro tuple CB δ hδ_min hδ_lt
    refine ⟨?_, ?_⟩
    · simpa [section11HadLRQuality, section11TwoOverDeltaCubedListBoundProfile] using
        section11_uniformListDecoder_length_le_twoOverDeltaCubed S CB source hcard hδ_min
    · intro CA
      exact section11_eventProb_noMessageBadEvent_le_ten_delta
        S tuple CB CA source hcard hm hDir hδ_min hδ_lt
  output_soundnessConstant_le := fun _ => le_refl _
  rightDegreeProfile := fun (b : Section11HadLRRight Dir) =>
    Fintype.card {e : Section11HadLREdge F m k N //
      section11EdgeRight S (section11ZeroTuple F m k N) e = b}
  rightDegreeProfile_le := by
    intro (b : Section11HadLRRight Dir)
    simpa [section11HadLRParams] using
      (Fintype.card_subtype_le
        (fun e : Section11HadLREdge F m k N =>
          section11EdgeRight S (section11ZeroTuple F m k N) e = b))
  output_quality_eq := fun _ => rfl
  output_size_le := fun _ => le_refl _
  output_leftDegree_eq := fun _ a => section11_leftDegree_card a
  output_rightDegree_profile := by
    intro tuple b
    unfold UniformLeftReaderLDRC.rightDegreeAt
    exact section11_rightDegree_tupleIndependent S tuple (section11ZeroTuple F m k N) b

/-! ## Section 11 output structural bounds (`Lemma83HadLRConstructionOutput`) -/

variable (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
  (source : HadamardDomainProfile) (hcard : Fintype.card F = source.fieldCard)
  (hm : 0 < m)
  (hDir :
    (m : ℝ) * (Fintype.card F : ℝ) * Real.log (Fintype.card F : ℝ) ≤
      (Fintype.card (CoordinateDirection F m) : ℝ))
  (hdeltaMin_lt_one : hadLRDeltaMin source < 1)

/-- The Lemma 8.3 block bound: `block = k+1 ≤ C·(k+1)·log|F|`. -/
theorem section11HadLRAlgorithm_block_bound :
    ∃ C : ℝ, 0 < C ∧
      (((section11HadLRAlgorithm (k := k) (N := N)
          S source hcard hm hDir hdeltaMin_lt_one).params.block : ℕ) : ℝ) ≤
        C * ((k + 1 : ℕ) : ℝ) * PCP.logNatSize source.fieldCard := by
  have hpos : 0 < PCP.logNatSize source.fieldCard := logNatSize_pos _
  refine ⟨1 / PCP.logNatSize source.fieldCard, by positivity, ?_⟩
  have hblock : ((section11HadLRAlgorithm (k := k) (N := N)
      S source hcard hm hDir hdeltaMin_lt_one).params.block : ℕ) = k + 1 := rfl
  rw [hblock]
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, mul_div_assoc,
    div_self (ne_of_gt hpos), mul_one]

/-- The Lemma 8.3 left-degree bound: `degLeft = |HadLREdgeParam| ≤ |F|^2·|F|^k`. -/
theorem section11HadLRAlgorithm_degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      (((section11HadLRAlgorithm (k := k) (N := N)
          S source hcard hm hDir hdeltaMin_lt_one).params.degLeft : ℕ) : ℝ) ≤
        C * Real.rpow (source.fieldCard : ℝ) (c * (k : ℝ)) := by
  have hcardpos : 0 < Fintype.card F := Fintype.card_pos
  refine ⟨(Fintype.card F : ℝ) ^ 2, 1, by positivity, by norm_num, ?_⟩
  have hdeg : ((section11HadLRAlgorithm (k := k) (N := N)
      S source hcard hm hDir hdeltaMin_lt_one).params.degLeft : ℕ)
      = Fintype.card (HadLREdgeParam F k) := rfl
  rw [hdeg]
  have hle : Fintype.card (HadLREdgeParam F k) ≤ Fintype.card F ^ (k + 2) := by
    rw [section11_edgeParam_card_formula]
    calc
      Fintype.card F ^ k * (Fintype.card F - 1) * Fintype.card F
          ≤ Fintype.card F ^ k * Fintype.card F * Fintype.card F := by
            gcongr; omega
      _ = Fintype.card F ^ (k + 2) := by ring
  have hbase : (source.fieldCard : ℝ) = (Fintype.card F : ℝ) := by rw [hcard]
  have hrpow : ((Fintype.card F : ℝ)).rpow ((k : ℝ)) = (Fintype.card F : ℝ) ^ k :=
    Real.rpow_natCast _ k
  rw [hbase, one_mul, hrpow]
  calc
    ((Fintype.card (HadLREdgeParam F k) : ℕ) : ℝ)
        ≤ ((Fintype.card F ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast hle
    _ = (Fintype.card F : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ k := by
          push_cast; ring

/-- Exact Lemma 8.3 left-degree count: `degLeft = |HadLREdgeParam| ≤ |F|^(k+2)`. -/
theorem section11HadLRAlgorithm_degLeft_le_field_pow_add_two :
    (((section11HadLRAlgorithm (k := k) (N := N)
        S source hcard hm hDir hdeltaMin_lt_one).params.degLeft : ℕ) : ℝ) ≤
      Real.rpow (source.fieldCard : ℝ) ((k : ℝ) + 2) := by
  have hdeg : ((section11HadLRAlgorithm (k := k) (N := N)
      S source hcard hm hDir hdeltaMin_lt_one).params.degLeft : ℕ)
      = Fintype.card (HadLREdgeParam F k) := rfl
  rw [hdeg]
  have hle : Fintype.card (HadLREdgeParam F k) ≤ Fintype.card F ^ (k + 2) := by
    rw [section11_edgeParam_card_formula]
    calc
      Fintype.card F ^ k * (Fintype.card F - 1) * Fintype.card F
          ≤ Fintype.card F ^ k * Fintype.card F * Fintype.card F := by
            gcongr
            omega
      _ = Fintype.card F ^ (k + 2) := by ring
  have hbase : (source.fieldCard : ℝ) = (Fintype.card F : ℝ) := by rw [hcard]
  calc
    ((Fintype.card (HadLREdgeParam F k) : ℕ) : ℝ)
        ≤ ((Fintype.card F ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast hle
    _ = (Fintype.card F : ℝ) ^ (k + 2) := by
          norm_num [Nat.cast_pow]
    _ = Real.rpow (source.fieldCard : ℝ) ((k : ℝ) + 2) := by
          rw [hbase]
          rw [show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by norm_num]
          exact (Real.rpow_natCast (Fintype.card F : ℝ) (k + 2)).symm

omit [Nonempty (Fin N)] [Nonempty (HadAmbient F m)] [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)] [Fintype Fˣ] in
/-- The total edge count is at most `N·|F|^{2m}·|F|^{k+2}` (bounding `|F|-1 ≤ |F|`). -/
theorem section11_edge_card_le :
    Fintype.card (Section11HadLREdge F m k N) ≤
      N * Fintype.card F ^ (2 * m) * Fintype.card F ^ (k + 2) := by
  rw [section11_edge_card_formula]
  have h1 :
      Fintype.card F ^ k * (Fintype.card F - 1) * Fintype.card F ≤ Fintype.card F ^ (k + 2) := by
    calc
      Fintype.card F ^ k * (Fintype.card F - 1) * Fintype.card F
          ≤ Fintype.card F ^ k * Fintype.card F * Fintype.card F := by gcongr; omega
      _ = Fintype.card F ^ (k + 2) := by ring
  calc
    N * (Fintype.card F ^ m * Fintype.card F ^ m) *
          (Fintype.card F ^ k * (Fintype.card F - 1) * Fintype.card F)
        ≤ N * (Fintype.card F ^ m * Fintype.card F ^ m) * Fintype.card F ^ (k + 2) := by gcongr
    _ = N * Fintype.card F ^ (2 * m) * Fintype.card F ^ (k + 2) := by
          rw [two_mul, pow_add]; ring

/-- The Lemma 8.3 right-degree bound: `degRight = |Edge| ≤ |F|^{k+2}·N·|F|^{2m}`. -/
theorem section11HadLRAlgorithm_degRight_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      (((section11HadLRAlgorithm (k := k) (N := N)
          S source hcard hm hDir hdeltaMin_lt_one).params.degRight : ℕ) : ℝ) ≤
        C * (N : ℝ) * Real.rpow (source.fieldCard : ℝ) (c * (m : ℝ)) := by
  have hcardpos : 0 < Fintype.card F := Fintype.card_pos
  refine ⟨(Fintype.card F : ℝ) ^ (k + 2), 2, by positivity, by norm_num, ?_⟩
  have hdeg : ((section11HadLRAlgorithm (k := k) (N := N)
      S source hcard hm hDir hdeltaMin_lt_one).params.degRight : ℕ)
      = Fintype.card (Section11HadLREdge F m k N) := rfl
  have hbase : (source.fieldCard : ℝ) = (Fintype.card F : ℝ) := by rw [hcard]
  have hrpow : ((Fintype.card F : ℝ)).rpow (2 * (m : ℝ)) = (Fintype.card F : ℝ) ^ (2 * m) := by
    rw [show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ (2 * m)
  rw [hdeg, hbase, hrpow]
  calc
    ((Fintype.card (Section11HadLREdge F m k N) : ℕ) : ℝ)
        ≤ ((N * Fintype.card F ^ (2 * m) * Fintype.card F ^ (k + 2) : ℕ) : ℝ) := by
          exact_mod_cast section11_edge_card_le (F := F) (m := m) (k := k) (N := N)
    _ = (Fintype.card F : ℝ) ^ (k + 2) * (N : ℝ) * (Fintype.card F : ℝ) ^ (2 * m) := by
          push_cast; ring

/-- The Lemma 8.3 size bound: `size ≤ (3+|F|^{k+2})·N·|F|^{2m}` (given `|Dir| ≤ |F|^m`). -/
theorem section11HadLRAlgorithm_size_bound
    (hDirCard : Fintype.card Dir ≤ Fintype.card F ^ m) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      (((section11HadLRAlgorithm (k := k) (N := N)
          S source hcard hm hDir hdeltaMin_lt_one).params.size : ℕ) : ℝ) ≤
        C * (N : ℝ) * Real.rpow (source.fieldCard : ℝ) (c * (m : ℝ)) := by
  have hcardpos : 0 < Fintype.card F := Fintype.card_pos
  have hN : 0 < N := by
    have h := Fintype.card_pos (α := Fin N)
    rwa [Fintype.card_fin] at h
  refine ⟨3 + (Fintype.card F : ℝ) ^ (k + 2), 2, by positivity, by norm_num, ?_⟩
  have hsize : ((section11HadLRAlgorithm (k := k) (N := N)
      S source hcard hm hDir hdeltaMin_lt_one).params.size : ℕ)
      = Fintype.card (Section11HadLRLeft F m N) + Fintype.card (Section11HadLRRight Dir) +
          Fintype.card (Section11HadLREdge F m k N) := rfl
  have hbase : (source.fieldCard : ℝ) = (Fintype.card F : ℝ) := by rw [hcard]
  have hrpow : ((Fintype.card F : ℝ)).rpow (2 * (m : ℝ)) = (Fintype.card F : ℝ) ^ (2 * m) := by
    rw [show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ (2 * m)
  -- A clean nat upper bound on `size`.
  have hright : Fintype.card (Section11HadLRRight Dir) ≤ Fintype.card F ^ m + 1 := by
    have : Fintype.card (Section11HadLRRight Dir) = Fintype.card Dir + 1 := by
      simp [Section11HadLRRight]
    omega
  have hleft : Fintype.card (Section11HadLRLeft F m N) = N * Fintype.card F ^ (2 * m) := by
    rw [section11_left_card_formula, two_mul, pow_add]
  have hmono : Fintype.card F ^ m ≤ Fintype.card F ^ (2 * m) := by
    apply Nat.pow_le_pow_right hcardpos; omega
  have hone : 1 ≤ Fintype.card F ^ (2 * m) := Nat.one_le_pow _ _ hcardpos
  have hnatbound :
      ((section11HadLRAlgorithm (k := k) (N := N)
          S source hcard hm hDir hdeltaMin_lt_one).params.size : ℕ) ≤
        N * Fintype.card F ^ (2 * m) * (3 + Fintype.card F ^ (k + 2)) := by
    rw [hsize]
    have hedge := section11_edge_card_le (F := F) (m := m) (k := k) (N := N)
    calc
      Fintype.card (Section11HadLRLeft F m N) + Fintype.card (Section11HadLRRight Dir) +
            Fintype.card (Section11HadLREdge F m k N)
          ≤ N * Fintype.card F ^ (2 * m) + (Fintype.card F ^ m + 1) +
              N * Fintype.card F ^ (2 * m) * Fintype.card F ^ (k + 2) := by
            rw [hleft]; gcongr
      _ ≤ N * Fintype.card F ^ (2 * m) * (3 + Fintype.card F ^ (k + 2)) := by nlinarith [hN, hmono, hone]
  rw [hbase, hrpow]
  calc
    (((section11HadLRAlgorithm (k := k) (N := N)
          S source hcard hm hDir hdeltaMin_lt_one).params.size : ℕ) : ℝ)
        ≤ ((N * Fintype.card F ^ (2 * m) * (3 + Fintype.card F ^ (k + 2)) : ℕ) : ℝ) := by
          exact_mod_cast hnatbound
    _ = (3 + (Fintype.card F : ℝ) ^ (k + 2)) * (N : ℝ) * (Fintype.card F : ℝ) ^ (2 * m) := by
          push_cast; ring

/-- **§8.3 Hadamard size bound with the exponent cap `c ≤ 2`.**  The Section-11 Had-LR reader's
size is `≤ (3+|F|^{k+2})·N·|F|^{2m}`, i.e. the per-`m` field exponent is exactly `2`
(`section11HadLRAlgorithm_size_bound` already chooses `c = 2`).  Stating the cap `c ≤ 2`
here lets the §9.4 inner construction carry `cInner ≤ 2` to the `b5` budget of the Theorem 14
size bound, instead of re-quantifying the exponent and losing the bound. -/
theorem section11HadLRAlgorithm_size_bound_capped
    (hDirCard : Fintype.card Dir ≤ Fintype.card F ^ m) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 2 ∧
      C ≤ 4 * (source.fieldCard : ℝ) ^ (k + 2) ∧
      (((section11HadLRAlgorithm (k := k) (N := N)
          S source hcard hm hDir hdeltaMin_lt_one).params.size : ℕ) : ℝ) ≤
        C * (N : ℝ) * Real.rpow (source.fieldCard : ℝ) (c * (m : ℝ)) := by
  obtain ⟨C, c, hC, hc, hbd⟩ :=
    section11HadLRAlgorithm_size_bound (k := k) (N := N) S source hcard hm hDir
      hdeltaMin_lt_one hDirCard
  -- `section11HadLRAlgorithm_size_bound` chooses `c = 2` literally, but this lemma depends only
  -- on the cap, so we reconstruct the witness directly with `c = 2`.
  -- The field-absorbed constant bound `C = 3+|F|^{k+2} ≤ 4·|F|^{k+2}` exposes the `|F|`-power
  -- factor for the §9.4 inner construction to fold into a field exponent.
  have hCbound :
      3 + (Fintype.card F : ℝ) ^ (k + 2) ≤ 4 * (source.fieldCard : ℝ) ^ (k + 2) := by
    have hbasec : (source.fieldCard : ℝ) = (Fintype.card F : ℝ) := by rw [hcard]
    rw [hbasec]
    have hge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (k + 2) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
      calc (1 : ℝ) = (1 : ℝ) ^ (k + 2) := (one_pow _).symm
        _ ≤ (Fintype.card F : ℝ) ^ (k + 2) := by gcongr
    nlinarith [hge1]
  refine ⟨3 + (Fintype.card F : ℝ) ^ (k + 2), 2, by positivity, by norm_num, le_rfl, hCbound, ?_⟩
  have hcardpos : 0 < Fintype.card F := Fintype.card_pos
  have hN : 0 < N := by
    have h := Fintype.card_pos (α := Fin N)
    rwa [Fintype.card_fin] at h
  have hsize : ((section11HadLRAlgorithm (k := k) (N := N)
      S source hcard hm hDir hdeltaMin_lt_one).params.size : ℕ)
      = Fintype.card (Section11HadLRLeft F m N) + Fintype.card (Section11HadLRRight Dir) +
          Fintype.card (Section11HadLREdge F m k N) := rfl
  have hbase : (source.fieldCard : ℝ) = (Fintype.card F : ℝ) := by rw [hcard]
  have hrpow : ((Fintype.card F : ℝ)).rpow (2 * (m : ℝ)) = (Fintype.card F : ℝ) ^ (2 * m) := by
    rw [show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ (2 * m)
  have hright : Fintype.card (Section11HadLRRight Dir) ≤ Fintype.card F ^ m + 1 := by
    have : Fintype.card (Section11HadLRRight Dir) = Fintype.card Dir + 1 := by
      simp [Section11HadLRRight]
    omega
  have hleft : Fintype.card (Section11HadLRLeft F m N) = N * Fintype.card F ^ (2 * m) := by
    rw [section11_left_card_formula, two_mul, pow_add]
  have hmono : Fintype.card F ^ m ≤ Fintype.card F ^ (2 * m) := by
    apply Nat.pow_le_pow_right hcardpos; omega
  have hone : 1 ≤ Fintype.card F ^ (2 * m) := Nat.one_le_pow _ _ hcardpos
  have hnatbound :
      ((section11HadLRAlgorithm (k := k) (N := N)
          S source hcard hm hDir hdeltaMin_lt_one).params.size : ℕ) ≤
        N * Fintype.card F ^ (2 * m) * (3 + Fintype.card F ^ (k + 2)) := by
    rw [hsize]
    have hedge := section11_edge_card_le (F := F) (m := m) (k := k) (N := N)
    calc
      Fintype.card (Section11HadLRLeft F m N) + Fintype.card (Section11HadLRRight Dir) +
            Fintype.card (Section11HadLREdge F m k N)
          ≤ N * Fintype.card F ^ (2 * m) + (Fintype.card F ^ m + 1) +
              N * Fintype.card F ^ (2 * m) * Fintype.card F ^ (k + 2) := by
            rw [hleft]; gcongr
      _ ≤ N * Fintype.card F ^ (2 * m) * (3 + Fintype.card F ^ (k + 2)) := by
            nlinarith [hN, hmono, hone]
  rw [hbase, hrpow]
  calc
    (((section11HadLRAlgorithm (k := k) (N := N)
          S source hcard hm hDir hdeltaMin_lt_one).params.size : ℕ) : ℝ)
        ≤ ((N * Fintype.card F ^ (2 * m) * (3 + Fintype.card F ^ (k + 2)) : ℕ) : ℝ) := by
          exact_mod_cast hnatbound
    _ = (3 + (Fintype.card F : ℝ) ^ (k + 2)) * (N : ℝ) * (Fintype.card F : ℝ) ^ (2 * m) := by
          push_cast; ring

end

end
end PCP.MRTwoQuery
