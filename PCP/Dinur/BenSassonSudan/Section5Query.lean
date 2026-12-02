import PCP.Dinur.BenSassonSudan.FixedRateSection5
import PCP.Dinur.BenSassonSudan.VanishingCircuit
import PCP.RobustLTC.Proximity
import PCP.Dinur.BenSassonSudan.FixedPointCircuit

/-!
# The query test of Ben-Sasson–Sudan Section 5

The Section 5 verifier of Ben-Sasson–Sudan (*Simple PCPs with poly-log rate and query
complexity*) for a univariate algebraic CSP runs three tests on one random string: a
Reed–Solomon proximity test for the assignment table `A`, a proximity test for the constraint
table `B` (degree `|H| + |F|/8`, vanishing on `H`), and a consistency check that reads `B` at a
point `x` and `A` at the ten affine images of `x`. This file defines the joined query and
acceptance predicate (`section5JoinedQuery`, `section5JoinedAccept`), shows that on any joined
proof table they are the three tests of the paper (`section5Joined_localView`), and proves:

* `deBruijnColoringCSP_section5Joined_correct`: completeness and soundness `1/2`, given any two
  PCPP verifiers for the two codes with soundness `1/2` at distance `1/100` and a balanced
  point sampler;
* `exists_section5JoinedAcceptCircuit`: acceptance circuits for the joined test from circuits
  for the two PCPP verifiers;
* `exists_deBruijnColoringCSP_section5Joined`: the query test built from the amplified
  recursive RS verifiers, with bounds on the query count, proof length, randomness and circuit
  size.

The conversion to a Boolean CSP and encoded construction time are not treated here.
-/

namespace PCP.Dinur
section
open PCP.BenSassonSudan
noncomputable section
attribute [instance] UnivariateAlgebraicCSP.fieldF
  UnivariateAlgebraicCSP.fintypeF UnivariateAlgebraicCSP.decidableEqF

/-- The queries of the joined Section 5 test at random string `r`: the `qa` queries of the first
PCPP verifier (into the table of `A` and its proof), the `qb` queries of the second (into the
table of `B` and its proof), then `B` at `point r` and `A` at the ten points
`(P.affine i).eval (point r)`. -/
def _root_.PCP.BenSassonSudan.section5JoinedQuery (P : UnivariateAlgebraicCSP 10)
    {PA PB Rand : Type*} {qa qb : ℕ}
    (queryA : Rand → Fin qa → (Finset.univ : Finset P.F) ⊕ PA)
    (queryB : Rand → Fin qb → (Finset.univ : Finset P.F) ⊕ PB)
    (point : Rand → P.F) (r : Rand) :
    Fin (qa + (qb + 11)) →
      ((Finset.univ : Finset P.F) ⊕ PA) ⊕ ((Finset.univ : Finset P.F) ⊕ PB) :=
  Fin.addCases (fun i => Sum.inl (queryA r i))
    (Fin.addCases (fun i => Sum.inr (queryB r i))
      (Fin.cons (Sum.inr (Sum.inl ⟨point r, Finset.mem_univ _⟩))
        (fun i => Sum.inl (Sum.inl ⟨(P.affine i).eval (point r), Finset.mem_univ _⟩))))

/-- The acceptance predicate of the joined Section 5 test: both PCPP verifiers accept their
blocks of answers, and the answer for `B(x)` equals `C(x, A(α₁ x), …, A(α₁₀ x))` at
`x = point r`. -/
def _root_.PCP.BenSassonSudan.section5JoinedAccept (P : UnivariateAlgebraicCSP 10)
    {Rand : Type*} {qa qb : ℕ}
    (acceptA : Rand → (Fin qa → P.F) → Prop)
    (acceptB : Rand → (Fin qb → P.F) → Prop)
    (point : Rand → P.F) (r : Rand) (a : Fin (qa + (qb + 11)) → P.F) : Prop :=
  acceptA r (fun i => a (Fin.castAdd (qb + 11) i)) ∧
  acceptB r (fun i => a (Fin.natAdd qa (Fin.castAdd 11 i))) ∧
  a (Fin.natAdd qa (Fin.natAdd qb 0)) =
    MvPolynomial.eval (Fin.cons (point r)
      (fun i : Fin 10 => a (Fin.natAdd qa (Fin.natAdd qb i.succ)))) P.C

/-- On every joined proof table `π`, the joined test at `r` accepts iff the first verifier
accepts, the second verifier accepts, and the Section 5 consistency check
`section5Consistency` holds at `point r` for the tables of `A` and `B` read from `π`. -/
theorem _root_.PCP.BenSassonSudan.section5Joined_localView (P : UnivariateAlgebraicCSP 10)
    {PA PB Rand : Type*} {qa qb : ℕ}
    (queryA : Rand → Fin qa → (Finset.univ : Finset P.F) ⊕ PA)
    (queryB : Rand → Fin qb → (Finset.univ : Finset P.F) ⊕ PB)
    (acceptA : Rand → (Fin qa → P.F) → Prop)
    (acceptB : Rand → (Fin qb → P.F) → Prop) (point : Rand → P.F)
    (π : ((Finset.univ : Finset P.F) ⊕ PA) ⊕
      ((Finset.univ : Finset P.F) ⊕ PB) → P.F) (r : Rand) :
    section5JoinedAccept P acceptA acceptB point r
      (fun i => π (section5JoinedQuery P queryA queryB point r i)) ↔
    acceptA r (fun i => π (Sum.inl (queryA r i))) ∧
    acceptB r (fun i => π (Sum.inr (queryB r i))) ∧
    P.section5Consistency
      (fun x => π (Sum.inl (Sum.inl ⟨x, Finset.mem_univ _⟩)))
      (fun x => π (Sum.inr (Sum.inl ⟨x, Finset.mem_univ _⟩))) (point r) := by
  simp [section5JoinedAccept, section5JoinedQuery,
    UnivariateAlgebraicCSP.section5Consistency,
    UnivariateAlgebraicCSP.constraintOracleValue]

/-- **Section 5 completeness and soundness.** Let `VA` and `VB` be PCPP verifiers for the
Reed–Solomon code of degree `|F|/8` and the vanishing code of degree `|H| + |F|/8`, each with
soundness `1/2` at distance `1/100`, let `point` be balanced, the affine maps have nonzero
slope, `|F| ≥ 8` and `100 |H| ≤ |F|`. If the CSP accepts, some joined proof passes every
random string; if it does not, every joined proof is rejected with probability at least `1/2`. -/
theorem _root_.PCP.BenSassonSudan.deBruijnColoringCSP_section5Joined_correct
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    [NeZero k] [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
    [Fintype (AdjoinRoot q)]
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + k + 1 < q.natDegree)
    (allowed : DeBruijnColoringVertex s k → (Fin 3 → AdjoinRoot q) → Prop) :
    let P := deBruijnColoringCSP (s := s) (k := k) S q allowed
    ∀ {PA PB Rand : Type*} [Fintype PA] [Fintype PB] [Fintype Rand] [Nonempty Rand]
      {qa qb : ℕ}
      (VA : PCPPVerifier (Index := (Finset.univ : Finset P.F)) (ProofIndex := PA)
        qa Rand (reedSolomonCode Finset.univ (Fintype.card P.F / 8))
        (fun δ => if δ = 1 / 100 then (1 / 2 : ℝ) else 0))
      (VB : PCPPVerifier (Index := (Finset.univ : Finset P.F)) (ProofIndex := PB)
        qb Rand (vanishingReedSolomonCode Finset.univ P.H (P.H.card + Fintype.card P.F / 8))
        (fun δ => if δ = 1 / 100 then (1 / 2 : ℝ) else 0))
      (point : Rand → P.F),
      PCP.BGHSV05.IsBalanced point →
      (∀ i, (P.affine i).slope ≠ 0) →
      8 ≤ Fintype.card P.F → 100 * P.H.card ≤ Fintype.card P.F →
      (P.Accepts → ∃ π : ((Finset.univ : Finset P.F) ⊕ PA) ⊕
          ((Finset.univ : Finset P.F) ⊕ PB) → P.F, ∀ r, section5JoinedAccept P VA.accept VB.accept point r
        (fun i => π (section5JoinedQuery P VA.query VB.query point r i))) ∧
      (¬ P.Accepts → ∀ π : ((Finset.univ : Finset P.F) ⊕ PA) ⊕
          ((Finset.univ : Finset P.F) ⊕ PB) → P.F, (1 : ℝ) / 2 ≤ Probability.eventProb (fun r =>
        ¬ section5JoinedAccept P VA.accept VB.accept point r
          (fun i => π (section5JoinedQuery P VA.query VB.query point r i)))) := by
  intro P PA PB Rand _ _ _ _ qa qb VA VB point hpoint haff hM hH
  classical
  let U := (Finset.univ : Finset P.F)
  let equivU : U ≃ P.F :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hdist (p : P.F → P.F) (A : Polynomial P.F) :
      relativeDistance (fun x : U => p x) (evaluationTable U A) =
        relativeDistance p (fun x => A.eval x) :=
    PCP.RobustLTC.Proximity.relativeDistance_comp_equiv equivU p (fun x => A.eval x)
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨hAc, hBc⟩ := P.satisfies_fixedRate_codewords A hA hM hH
    obtain ⟨πA, hπA⟩ := VA.completeness _ hAc
    obtain ⟨πB, hπB⟩ := VB.completeness _ hBc
    let π := Sum.elim (Sum.elim (evaluationTable Finset.univ A) πA)
      (Sum.elim (evaluationTable Finset.univ (P.constraintPolynomial A)) πB)
    refine ⟨π, ?_⟩
    intro r
    rw [section5Joined_localView]
    refine ⟨hπA r, hπB r, ?_⟩
    exact P.section5Consistency_of_satisfies A (point r)
  · intro hunsat π
    let pA : P.F → P.F := fun x => π (Sum.inl (Sum.inl ⟨x, Finset.mem_univ _⟩))
    let pB : P.F → P.F := fun x => π (Sum.inr (Sum.inl ⟨x, Finset.mem_univ _⟩))
    let πA : PA → P.F := fun x => π (Sum.inl (Sum.inr x))
    let πB : PB → P.F := fun x => π (Sum.inr (Sum.inr x))
    let testA r := VA.accept r (VA.localView (fun x => pA x) πA r)
    let testB r := VB.accept r (VB.localView (fun x => pB x) πB r)
    have hview r : section5JoinedAccept P VA.accept VB.accept point r
        (fun i => π (section5JoinedQuery P VA.query VB.query point r i)) ↔
        testA r ∧ testB r ∧ P.section5Consistency pA pB (point r) := by
      rw [section5Joined_localView]
      have hleft : (fun x => π (Sum.inl x)) = Sum.elim (fun x : U => pA x) πA := by
        funext x; cases x <;> rfl
      have hright : (fun x => π (Sum.inr x)) = Sum.elim (fun x : U => pB x) πB := by
        funext x; cases x <;> rfl
      have hla : (fun i => π (Sum.inl (VA.query r i))) =
          VA.localView (fun x => pA x) πA r := by
        funext i
        exact congrFun hleft (VA.query r i)
      have hlb : (fun i => π (Sum.inr (VB.query r i))) =
          VB.localView (fun x => pB x) πB r := by
        funext i
        exact congrFun hright (VB.query r i)
      rw [hla, hlb]
    simp_rw [hview]
    apply deBruijnColoringCSP_half_le_reject_fixedRate hprimitive hs hq hqdeg allowed
      pA pB testA testB point haff
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card P.F)).2
      have h : (100 : ℝ) * P.H.card ≤ Fintype.card P.F := by exact_mod_cast hH
      linarith
    · intro E
      exact (PCP.BGHSV05.eventProb_comp_of_isBalanced hpoint E).le
    · exact hunsat
    · intro hfar
      have hdistance : 1 / 100 ≤ distanceFromCode
          (reedSolomonCode U (Fintype.card P.F / 8)) (fun x => pA x) := by
        by_contra h
        obtain ⟨w, ⟨A, hdeg, hw⟩, hclose⟩ :=
          exists_codeword_lt_of_distanceFromCode_lt
            ⟨_, zero_mem_reedSolomonCode U _⟩ (lt_of_not_ge h)
        subst w
        apply hfar
        refine ⟨A, Polynomial.natDegree_le_of_degree_le hdeg.le, ?_⟩
        exact (hdist pA A ▸ hclose).le
      have h := VA.soundness (1 / 100) (fun x => pA x) hdistance πA
      norm_num at h
      exact h
    · intro hfar
      have hnonempty : (vanishingReedSolomonCode U P.H
          (P.H.card + Fintype.card P.F / 8)).Nonempty := by
        refine ⟨evaluationTable U 0, 0, ?_, ?_, rfl⟩
        · simp [DegreeLessThan]
        · simp
      have hdistance : 1 / 100 ≤ distanceFromCode
          (vanishingReedSolomonCode U P.H (P.H.card + Fintype.card P.F / 8))
          (fun x => pB x) := by
        by_contra h
        obtain ⟨w, ⟨B, hdeg, hvanish, hw⟩, hclose⟩ :=
          exists_codeword_lt_of_distanceFromCode_lt hnonempty (lt_of_not_ge h)
        subst w
        apply hfar
        refine ⟨B, Polynomial.natDegree_le_of_degree_le hdeg.le, hvanish, ?_⟩
        exact (hdist pB B ▸ hclose).le
      have h := VB.soundness (1 / 100) (fun x => pB x) hdistance πB
      norm_num at h
      exact h

open PCP.BGHSV05 Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

/-- If the acceptance predicates of the two PCPP verifiers have circuits of size at most `BA` and
`BB` on bit-encoded answers, then each joined Section 5 acceptance predicate has a circuit of
size at most `BA + BB + (4f + 4¹⁰ · fieldPolynomialTermCostBound f 3 + 1) + 2`. -/
theorem _root_.PCP.BenSassonSudan.exists_section5JoinedAcceptCircuit
    (P : UnivariateAlgebraicCSP.{0} 10) [Algebra (ZMod 2) P.F]
    {f qa qb BA BB : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) P.F)
    {Rand : Type*}
    (acceptA : Rand → (Fin qa → P.F) → Prop)
    (acceptB : Rand → (Fin qb → P.F) → Prop) (point : Rand → P.F)
    (hA : ∀ r, ∃ C : SharedBinaryEncoderCircuit (qa * f) 1,
      (∀ a, C.evalOutputs (fun p => fieldBasisBitsEquiv basis
        (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
        acceptA r a) ∧ C.size ≤ BA)
    (hB : ∀ r, ∃ C : SharedBinaryEncoderCircuit (qb * f) 1,
      (∀ a, C.evalOutputs (fun p => fieldBasisBitsEquiv basis
        (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
        acceptB r a) ∧ C.size ≤ BB) :
    ∀ r, ∃ C : SharedBinaryEncoderCircuit ((qa + (qb + 11)) * f) 1,
      (∀ a, C.evalOutputs (fun p => fieldBasisBitsEquiv basis
        (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
        section5JoinedAccept P acceptA acceptB point r a) ∧
      C.size ≤ BA + BB + (4 * f + 4 ^ 10 * fieldPolynomialTermCostBound f 3 + 1) + 2 := by
  intro r
  obtain ⟨CA, hCA, hsizeA⟩ := hA r
  obtain ⟨CB, hCB, hsizeB⟩ := hB r
  obtain ⟨CC, hCC, hsizeC⟩ := P.exists_fixedPointConstraintCircuit basis (point r)
  let embed {q : ℕ} (idx : Fin q → Fin (qa + (qb + 11)))
      (C : SharedBinaryEncoderCircuit (q * f) 1) :=
    compose (wireCircuit (fun p : Fin (q * f) => finProdFinEquiv
      (idx (finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2))) C
  have heval {q : ℕ} (idx : Fin q → Fin (qa + (qb + 11)))
      (C : SharedBinaryEncoderCircuit (q * f) 1) (a : Fin (qa + (qb + 11)) → P.F) :
      (embed idx C).evalOutputs (fun p => fieldBasisBitsEquiv basis
        (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) =
      C.evalOutputs (fun p => fieldBasisBitsEquiv basis
        (a (idx (finProdFinEquiv.symm p).1)) (finProdFinEquiv.symm p).2) := by
    simp only [embed, compose_evalOutputs, wireCircuit_evalOutputs, Equiv.symm_apply_apply]
  let A := embed (Fin.castAdd (qb + 11)) CA
  let B := embed (fun i => Fin.natAdd qa (Fin.castAdd 11 i)) CB
  let T := embed (fun i => Fin.natAdd qa (Fin.natAdd qb i)) CC
  let BT := compose (parallel B T) andGateSharedCircuit
  refine ⟨compose (parallel A BT) andGateSharedCircuit, ?_, ?_⟩
  · intro a
    have h0 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
    have h1 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
    simp only [BT, compose_evalOutputs, andGateSharedCircuit_eval, parallel_evalOutputs,
      h0, h1, Fin.append_left, Fin.append_right, Bool.and_eq_true]
    rw [heval (Fin.castAdd (qb + 11)) CA a,
      heval (fun i => Fin.natAdd qa (Fin.castAdd 11 i)) CB a,
      heval (fun i => Fin.natAdd qa (Fin.natAdd qb i)) CC a,
      hCA (fun i => a (Fin.castAdd (qb + 11) i)),
      hCB (fun i => a (Fin.natAdd qa (Fin.castAdd 11 i))),
      hCC (fun i => a (Fin.natAdd qa (Fin.natAdd qb i)))]
    rfl
  · simp only [compose_size, parallel_size, andGateSharedCircuit_size,
      A, B, T, BT, embed, wireCircuit_size, zero_add]
    omega

/-- **The Section 5 query test for the de Bruijn coloring CSP.** For a field of size `2^f`
(`f ≥ 3`) with `100 |H| ≤ |F|` and nonzero slopes, there is a query test on `2^e` random strings
(`e ≤ f + 6 (log₂(f+1) + 1) + 1`) with `Q` queries into a proof of length at most
`3 |F| + 2 · rsProofSizeBound f`, with completeness and soundness `1/2`, whose acceptance
predicates have circuits of size at most
`Q (4162 f² + 130 f + 6) + 4f + 4¹⁰ · fieldPolynomialTermCostBound f 3 + 5`.  The two PCPP
verifiers are the amplified recursive RS verifiers. -/
theorem _root_.PCP.BenSassonSudan.exists_deBruijnColoringCSP_section5Joined
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    [NeZero k] [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
    [Fintype (AdjoinRoot q)]
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + k + 1 < q.natDegree)
    (allowed : DeBruijnColoringVertex s k → (Fin 3 → AdjoinRoot q) → Prop)
    {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) (AdjoinRoot q)) :
    let P := deBruijnColoringCSP (s := s) (k := k) S q allowed
    3 ≤ f → Fintype.card P.F = 2 ^ f →
    (∀ i, (P.affine i).slope ≠ 0) →
    100 * P.H.card ≤ Fintype.card P.F →
    let e := max (rsRandomnessBitsBound f + 1) f
    ∃ (Q : ℕ) (I : Type) (hI : Fintype I)
      (query : Fin (2 ^ e) → Fin Q → I)
      (accept : Fin (2 ^ e) → (Fin Q → P.F) → Prop),
      0 < Q ∧
      (Q : ℝ) ≤ 130 * ((PCP.DinurReingold.hitterDegBase : ℝ) *
        (1 + 281600 * ((f : ℝ) + 1) ^ 10) ^ PCP.DinurReingold.hitterDegExp) + 11 ∧
      @Fintype.card I hI ≤ 3 * Fintype.card P.F + 2 * rsProofSizeBound f ∧
      e ≤ f + 6 * (Nat.log 2 (f + 1) + 1) + 1 ∧
      ((P.Accepts → ∃ π : I → P.F, ∀ r, accept r (fun i => π (query r i))) ∧
      (¬ P.Accepts → ∀ π : I → P.F, (1 : ℝ) / 2 ≤
        Probability.eventProb (fun r => ¬ accept r (fun i => π (query r i))))) ∧
      ∀ r, ∃ C : SharedBinaryEncoderCircuit (Q * f) 1,
        (∀ a : Fin Q → P.F, C.evalOutputs (fun p => fieldBasisBitsEquiv basis
          (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
          accept r a) ∧
        C.size ≤ Q * (4162 * f ^ 2 + 130 * f + 6) + 4 * f +
          4 ^ 10 * fieldPolynomialTermCostBound f 3 + 5 := by
  dsimp only
  intro hf hcardF haff hH
  classical
  let P := deBruijnColoringCSP (s := s) (k := k) S q allowed
  let : CharP (AdjoinRoot q) 2 := charP_of_injective_algebraMap
    (RingHom.injective (algebraMap (ZMod 2) (AdjoinRoot q))) 2
  let : CharP P.F 2 := by
    change CharP (AdjoinRoot q) 2
    infer_instance
  let : Algebra (ZMod 2) P.F := by
    change Algebra (ZMod 2) (AdjoinRoot q)
    infer_instance
  let basisP : Module.Basis (Fin f) (ZMod 2) P.F := basis
  let L : AddSubgroup P.F := ⊤
  let : Fintype L := Fintype.ofFinite L
  have hLcard : Fintype.card L = Fintype.card P.F := by
    let e : L ≃ P.F :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, by simp [L]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  have hcard : Fintype.card L = 2 ^ f := hLcard.trans hcardF
  have hcarrier : parentCoordinates L = (Finset.univ : Finset P.F) := by
    apply Finset.ext
    intro x
    change x ∈ ((parentCoordinates L : Finset P.F) : Set P.F) ↔ _
    rw [parentCoordinates_coe]
    simp [L]
  let family := rsVerifierFamily f L hcard
  let := family.proofFintype
  let e := max (rsRandomnessBitsBound f + 1) f
  obtain ⟨ka, _, hkbound, sampler, hAcircuits⟩ :=
    exists_amplifiedRSAssignment_polynomialCircuit (F := P.F) basisP f L hcard
  let VA0 := amplifiedPCPPAt (1 / 100) family.verifier sampler
  obtain ⟨he, kb, _, hkbBound, VB0, hBcircuits⟩ :=
    exists_amplifiedVanishingRS_polynomialCircuit (F := P.F) basisP f hf L hcard P.H
  obtain ⟨pR, hpR⟩ := PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := e)
    (structuredRecursiveBitTape_card (rsRandomnessBitsBound f)) (le_max_left _ _)
  obtain ⟨point, hpoint⟩ := PCP.BGHSV05.exists_isBalanced_of_card_pow_two (m := e)
    hcardF (le_max_right _ _)
  let VA1 := pcppVerifier_ofBalancedRandom pR hpR VA0
  let VA : PCPPVerifier (Index := (Finset.univ : Finset P.F))
      (ProofIndex := family.ProofIndex) (ka * 64) (Fin (2 ^ e))
      (reedSolomonCode Finset.univ (Fintype.card P.F / 8))
      (fun δ => if δ = 1 / 100 then (1 / 2 : ℝ) else 0) := by
    exact Eq.mp (by rw [hcarrier, hLcard]) VA1
  let VB : PCPPVerifier (Index := (Finset.univ : Finset P.F))
      (ProofIndex := parentCoordinates L ⊕ family.ProofIndex) (kb * 66) (Fin (2 ^ e))
      (vanishingReedSolomonCode Finset.univ P.H (P.H.card + Fintype.card P.F / 8))
      (fun δ => if δ = 1 / 100 then (1 / 2 : ℝ) else 0) := by
    exact Eq.mp (by rw [hcarrier, hLcard]) VB0
  let I := ((Finset.univ : Finset P.F) ⊕ family.ProofIndex) ⊕
    ((Finset.univ : Finset P.F) ⊕ (parentCoordinates L ⊕ family.ProofIndex))
  let query := section5JoinedQuery P VA.query VB.query point
  let accept := section5JoinedAccept P VA.accept VB.accept point
  refine ⟨ka * 64 + (kb * 66 + 11), I, inferInstance, query, accept,
    by omega, ?_, ?_, he, ?_, ?_⟩
  · have hbound : (ka : ℝ) ≤ (PCP.DinurReingold.hitterDegBase : ℝ) *
        (1 + 281600 * ((f : ℝ) + 1) ^ 10) ^ PCP.DinurReingold.hitterDegExp := by
      apply hkbound.trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply pow_le_pow_left₀ (by positivity)
      have hpos : (0 : ℝ) ≤ ((f : ℝ) + 1) ^ 10 := by positivity
      nlinarith only [hpos]
    push_cast
    nlinarith only [hbound, hkbBound]
  · have hproof := family.proofIndexCard
    dsimp [I]
    simp only [Fintype.card_sum, Fintype.card_coe, Finset.card_univ,
      parentCoordinates_card, hLcard]
    omega
  · have hM : 8 ≤ Fintype.card P.F := by
      rw [hcardF]
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hf
    exact deBruijnColoringCSP_section5Joined_correct hprimitive hs hq hqdeg allowed
      VA VB point hpoint haff hM hH
  · let circuitBound {n : ℕ} {R : Type} (b : ℕ)
        (accept : R → (Fin n → P.F) → Prop) : Prop :=
      ∀ r, ∃ C : SharedBinaryEncoderCircuit (n * f) 1,
        (∀ a, C.evalOutputs (fun p => fieldBasisBitsEquiv basisP
          (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
          accept r a) ∧ C.size ≤ b
    have hA : circuitBound (ka * (4096 * f ^ 2 + 128 * f + 4) + 1) VA.accept := by
      apply (bssVerifierParameter_cast_iff
        (A := fun z : Finset P.F × ℕ => PCPPVerifier (Index := z.1)
          (ProofIndex := family.ProofIndex) (ka * 64) (Fin (2 ^ e))
          (reedSolomonCode z.1 z.2)
          (fun δ => if δ = 1 / 100 then (1 / 2 : ℝ) else 0))
        (fun _ V => circuitBound (ka * (4096 * f ^ 2 + 128 * f + 4) + 1) V.accept)
        (show (parentCoordinates L, Fintype.card L / 8) =
          (Finset.univ, Fintype.card P.F / 8) by rw [hcarrier, hLcard])
        _ VA1).mpr
      intro r
      obtain ⟨C, hC, hsize⟩ := hAcircuits (pR r)
      refine ⟨C, hC, ?_⟩
      omega
    have hB : circuitBound (kb * (4162 * f ^ 2 + 130 * f + 6) + 1) VB.accept := by
      apply (bssVerifierParameter_cast_iff
        (A := fun z : Finset P.F × ℕ => PCPPVerifier (Index := z.1)
          (ProofIndex := parentCoordinates L ⊕ family.ProofIndex) (kb * 66) (Fin (2 ^ e))
          (vanishingReedSolomonCode z.1 P.H (P.H.card + z.2))
          (fun δ => if δ = 1 / 100 then (1 / 2 : ℝ) else 0))
        (fun _ V => circuitBound (kb * (4162 * f ^ 2 + 130 * f + 6) + 1) V.accept)
        (show (parentCoordinates L, Fintype.card L / 8) =
          (Finset.univ, Fintype.card P.F / 8) by rw [hcarrier, hLcard])
        _ VB0).mpr
      exact hBcircuits
    intro r
    obtain ⟨C, hC, hsize⟩ := exists_section5JoinedAcceptCircuit
      P basisP VA.accept VB.accept point hA hB r
    refine ⟨C, hC, ?_⟩
    have hAcoef : 4096 * f ^ 2 + 128 * f + 4 ≤ 4162 * f ^ 2 + 130 * f + 6 := by
      omega
    have hAprod := Nat.mul_le_mul_left ka hAcoef
    have hQ : ka + kb ≤ ka * 64 + (kb * 66 + 11) := by omega
    have htotal := Nat.mul_le_mul_right (4162 * f ^ 2 + 130 * f + 6) hQ
    nlinarith


end
end
end PCP.Dinur
