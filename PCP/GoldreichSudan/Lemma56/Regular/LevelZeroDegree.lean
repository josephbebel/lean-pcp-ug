import PCP.GoldreichSudan.Lemma56.Regular.FinalZero

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Lemma 5.6, condition (5): the level-zero slice is constant in the padded coordinates

For the regular verifier of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier), this file proves condition (5): the polynomial
decoded from a low-rejection proof, restricted to the level-zero slice, has degree zero in every
coordinate after the first `m + 1`. The verifier compares the slice at two points that differ in
one coordinate, at the affine images of two fixed nodes. These images are uniform over ordered
pairs of distinct field elements (`almssAffinePairEquivFinTwoEmbedding`), so a positive degree in
that coordinate is detected with probability at least `1/4`
(`finAxis_two_difference_eventProb_ge`, `two_node_degree_detection_one_quarter_le`).
-/

/-- For distinct nodes `nodesTwo 0 ≠ nodesTwo 1`, the bijection
`(a, s) ↦ (i ↦ a + s · nodesTwo i)` from `K × Kˣ` onto the injections `Fin 2 ↪ K`. -/
noncomputable def almssAffinePairEquivFinTwoEmbedding
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo) :
    K × Kˣ ≃ (Fin 2 ↪ K) := by
  let f : K × Kˣ → (Fin 2 ↪ K) := fun pair =>
    ⟨fun q => pair.1 + (pair.2 : K) * nodesTwo q, by
      intro q₁ q₂ hq
      apply hnodesTwo
      apply mul_left_cancel₀ (Units.ne_zero pair.2)
      exact add_left_cancel hq⟩
  apply Equiv.ofBijective f
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro r s hrs
    have hcoord (q : Fin 2) :
        r.1 + (r.2 : K) * nodesTwo q =
          s.1 + (s.2 : K) * nodesTwo q :=
      DFunLike.congr_fun hrs q
    have h₀ := hcoord 0
    have h₁ := hcoord 1
    have hnodes : nodesTwo 1 - nodesTwo 0 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      exact h10 (hnodesTwo h)
    have hscaleVal : (r.2 : K) = (s.2 : K) := by
      have hmul : ((r.2 : K) - (s.2 : K)) * (nodesTwo 1 - nodesTwo 0) = 0 := by
        linear_combination h₁ - h₀
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hnodes)
    have hscale : r.2 = s.2 := Units.ext hscaleVal
    have hoffset : r.1 = s.1 := by
      simpa [hscaleVal] using h₀
    exact Prod.ext hoffset hscale
  · rw [Fintype.card_prod, Fintype.card_units, Fintype.card_embedding_eq]
    simp [Nat.descFactorial, Nat.mul_comm]

set_option linter.style.haveILetI false in
/-- On the batch randomness `AlmssGenuineBatchRandomness`, the common point and the affine images
of two fixed distinct nodes are jointly uniform on `K^{m'} × (Fin 2 ↪ K)`. -/
theorem almssGenuineBatchRandomness_common_affineTwo_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ}
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (E : (Fin (mPrime m) → K) → (Fin 2 ↪ K) → Prop) :
    Probability.eventProb (fun r : AlmssGenuineBatchRandomness (K := K) m =>
        E r.1.common
          ⟨almssAffineScalar r.1 nodesTwo,
            almssAffineScalar_injective r.1 nodesTwo hnodesTwo⟩) =
      Probability.eventProb (fun q : (Fin (mPrime m) → K) × (Fin 2 ↪ K) => E q.1 q.2) := by
  classical
  let Tail := Fin (mPrime m) → K
  let Pair := K × Kˣ
  let Alpha := Fin (mPrime m + 3) ↪ K
  let affineEquiv := almssAffinePairEquivFinTwoEmbedding nodesTwo hnodesTwo
  letI : Nonempty Alpha := ⟨⟨nodesFirst, hnodesFirst⟩⟩
  calc
    Probability.eventProb (fun r : AlmssGenuineBatchRandomness (K := K) m =>
        E r.1.common
          ⟨almssAffineScalar r.1 nodesTwo,
            almssAffineScalar_injective r.1 nodesTwo hnodesTwo⟩) =
      Probability.eventProb (fun q : Tail × (Pair × Alpha) =>
        E q.1 (affineEquiv q.2.1)) := by
          apply Probability.eventProb_equiv almssGenuineBatchRandomnessEquiv
          intro r
          rfl
    _ = Probability.eventProb (fun q : (Tail × Pair) × Alpha =>
        E q.1.1 (affineEquiv q.1.2)) := by
          apply Probability.eventProb_equiv (Equiv.prodAssoc Tail Pair Alpha).symm
          intro r
          rfl
    _ = Probability.eventProb (fun q : Tail × Pair => E q.1 (affineEquiv q.2)) := by
          exact PCP.ALMSS.eventProb_prod_fst
            (A := Tail × Pair) (B := Alpha) (fun q => E q.1 (affineEquiv q.2))
    _ = Probability.eventProb (fun q : Tail × (Fin 2 ↪ K) => E q.1 q.2) := by
          apply Probability.eventProb_equiv ((Equiv.refl Tail).prodCongr affineEquiv)
          intro r
          rfl

set_option linter.style.haveILetI false in
/-- The batch component `R.batch` of the regular ALMSS randomness is uniformly distributed on
`AlmssGenuineBatchRandomness`. -/
theorem almssRegularVerifierRandomness_batch_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (_hnodesFirst : Function.Injective nodesFirst)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (E : AlmssGenuineBatchRandomness (K := K) m → Prop) :
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      E R.batch) = Probability.eventProb E := by
  classical
  let Extra :=
    (((Fin (mPrime m + 1) → K) ×
      ((Fin (mPrime m + 1) → K) × Kˣ)) × AlmssFreshCurveParameter scalar)
  letI : Nonempty (Fin (mPrime m + 3) ↪ K) := ⟨⟨nodesFirst, _hnodesFirst⟩⟩
  letI : Nonempty (AlmssFreshCurveParameter scalar) :=
    almssFreshCurveParameter_nonempty scalar hfresh
  letI : Nonempty Extra := inferInstance
  calc
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar => E R.batch) =
      Probability.eventProb (fun q : AlmssGenuineBatchRandomness (K := K) m × Extra => E q.1) := by
        apply Probability.eventProb_equiv (almssRegularVerifierRandomnessEquiv scalar)
        intro R
        rfl
    _ = Probability.eventProb E := PCP.ALMSS.eventProb_prod_fst E

/-- With two nodes, the weighted univariate test value of `f` is zero exactly when `f` takes the
same value at both nodes. -/
lemma weightedUnivariateTestValue_finTwo_eq_zero_iff
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (alpha : Fin 2 ↪ K) (f : K → K) :
    PCP.ABSSW.weightedUnivariateTestValue alpha f = 0 ↔
      f (alpha 0) - f (alpha 1) = 0 := by
  rw [PCP.ABSSW.weightedUnivariateTestValue_eq_zero_iff_prefix_agrees_last]
  simp [PCP.ABSSW.weightedPrefixInterpolation, PCP.ABSSW.weightedPrefixNodes,
    Lagrange.interpolate]
  exact ⟨fun h => sub_eq_zero.mpr h.symm, fun h => (sub_eq_zero.mp h).symm⟩

set_option maxHeartbeats 800000 in
/-- If `P` has total degree at most `d < |K|` and positive degree `D` in coordinate `c`, then for
a uniform point `x` and a uniform pair of distinct field elements `(a₀, a₁)`, the values of `P` at
`x` with coordinate `c` replaced by `a₀` and by `a₁` differ with probability at least
`(1 - (d - D)/|K|) · (|K| - D)/(|K| - 1)`. The first factor bounds the probability that the
coefficient of the top power of that coordinate survives, the second the probability that a
nonconstant univariate polynomial of degree `D` separates the two points. -/
theorem finAxis_two_difference_eventProb_ge
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {N d : ℕ} (hNpos : 0 < N) (P : MvPolynomial (Fin N) K)
    (hPtotal : P.totalDegree ≤ d) (c : Fin N)
    (hdegree : 0 < P.degreeOf c) (hfield : d < Fintype.card K) :
    (1 - ((d - P.degreeOf c : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (((Fintype.card K - P.degreeOf c : ℕ) : ℝ) /
          ((Fintype.card K - 1 : ℕ) : ℝ)) ≤
      Probability.eventProb (fun q : (Fin N → K) × (Fin 2 ↪ K) =>
        MvPolynomial.eval (Function.update q.1 c (q.2 0)) P -
          MvPolynomial.eval (Function.update q.1 c (q.2 1)) P ≠ 0) := by
  classical
  let n := N - 1
  have hN : N = n + 1 := by omega
  let zeroN : Fin N := ⟨0, hNpos⟩
  let cast : Fin N ≃ Fin (n + 1) := finCongr hN
  let e : Fin N ≃ Fin (n + 1) := (Equiv.swap zeroN c).trans cast
  have hec : e c = 0 := by
    apply Fin.ext
    simp [e, cast, zeroN, Equiv.trans_apply]
  let P' : MvPolynomial (Fin (n + 1)) K := MvPolynomial.rename e P
  let split : (Fin N → K) ≃ K × (Fin n → K) :=
    (Equiv.arrowCongr e (Equiv.refl K)).trans
      (Fin.consEquiv (fun _ : Fin (n + 1) => K)).symm
  let Base : (Fin n → K) × (Fin 2 ↪ K) → Prop := fun q =>
    MvPolynomial.eval (Fin.cons (q.2 0) q.1) P' -
      MvPolynomial.eval (Fin.cons (q.2 1) q.1) P' ≠ 0
  let Actual : (Fin N → K) × (Fin 2 ↪ K) → Prop := fun q =>
    MvPolynomial.eval (Function.update q.1 c (q.2 0)) P -
      MvPolynomial.eval (Function.update q.1 c (q.2 1)) P ≠ 0
  have hP'total : P'.totalDegree ≤ d :=
    (MvPolynomial.totalDegree_rename_le e P).trans hPtotal
  have hdegreeEq : P'.degreeOf 0 = P.degreeOf c := by
    have h := MvPolynomial.degreeOf_rename_of_injective (p := P) e.injective c
    rw [hec] at h
    simpa [P'] using h
  have hdegree' : 0 < P'.degreeOf 0 := by
    rw [hdegreeEq]
    exact hdegree
  have heventBase :
      (fun r : (Fin n → K) × (Fin 2 ↪ K) =>
        PCP.ABSSW.weightedUnivariateTestValue r.2
          (fun x => MvPolynomial.eval (Fin.cons x r.1) P') ≠ 0) = Base := by
    funext q
    apply propext
    exact not_congr
      (weightedUnivariateTestValue_finTwo_eq_zero_iff q.2
        (fun x => MvPolynomial.eval (Fin.cons x q.1) P'))
  have hlow :
      (1 - ((d - P'.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
          (((Fintype.card K - P'.degreeOf 0 : ℕ) : ℝ) /
            ((Fintype.card K - 1 : ℕ) : ℝ)) ≤ Probability.eventProb Base := by
    rw [← heventBase]
    exact almssConditionTwo_randomInjection_eventProb_ge
      (n := n) (c := 0) P' hP'total hdegree' hfield
  have hpoint (x : Fin N → K) (alpha : Fin 2 ↪ K) :
      Base ((split x).2, alpha) = Actual (x, alpha) := by
    apply propext
    dsimp [Base, Actual]
    let y := (Equiv.arrowCongr e (Equiv.refl K)) x
    have hcons (a : K) :
        Fin.cons a (Fin.tail y) = Function.update y 0 a := by
      funext j
      refine Fin.cases ?_ (fun _ => ?_) j
      · simp
      · rfl
    have hupdate (a : K) :
        (Function.update y 0 a) ∘ e = Function.update x c a := by
      funext j
      by_cases hj : j = c
      · subst j
        simp [hec]
      · have hej : e j ≠ 0 := by
          intro hzero
          apply hj
          apply e.injective
          rw [hzero, hec]
        change Function.update y 0 a (e j) = Function.update x c a j
        rw [Function.update_of_ne hej, Function.update_of_ne hj]
        simp [y, Equiv.arrowCongr_apply]
    change
      MvPolynomial.eval (Fin.cons (alpha 0) (Fin.tail y)) P' -
          MvPolynomial.eval (Fin.cons (alpha 1) (Fin.tail y)) P' ≠ 0 ↔ _
    rw [show P' = MvPolynomial.rename e P by rfl]
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    rw [hcons, hcons, hupdate, hupdate]
  have hevent : Probability.eventProb Actual = Probability.eventProb Base := by
    calc
      Probability.eventProb Actual =
          Probability.eventProb (fun q : (K × (Fin n → K)) × (Fin 2 ↪ K) =>
            Base (q.1.2, q.2)) := by
              apply Probability.eventProb_equiv
                (split.prodCongr (Equiv.refl (Fin 2 ↪ K)))
              intro q
              exact Iff.of_eq (hpoint q.1 q.2).symm
      _ = Probability.eventProb (fun q : K × ((Fin n → K) × (Fin 2 ↪ K)) =>
            Base q.2) := by
              apply Probability.eventProb_equiv
                (Equiv.prodAssoc K (Fin n → K) (Fin 2 ↪ K))
              intro q
              rfl
      _ = Probability.eventProb (fun q : ((Fin n → K) × (Fin 2 ↪ K)) × K =>
            Base q.1) := by
              apply Probability.eventProb_equiv
                (Equiv.prodComm K ((Fin n → K) × (Fin 2 ↪ K)))
              intro q
              rfl
      _ = Probability.eventProb Base := PCP.ALMSS.eventProb_prod_fst Base
  rw [← hevent] at hlow
  simpa [Actual, hdegreeEq] using hlow

/-- If `0 < D ≤ d` and `q ≥ 10⁵ (d + 1)³`, then `(1 - (d - D)/q) · (q - D)/(q - 1) ≥ 1/4`. -/
theorem two_node_degree_detection_one_quarter_le
    {d D q : ℕ} (hDpos : 0 < D) (hD : D ≤ d)
    (hfield : 100000 * (d + 1) ^ 3 ≤ q) :
    (1 / 4 : ℝ) ≤
      (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
        (((q - D : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
  have hdPow : d ≤ (d + 1) ^ 3 := by
    calc
      d ≤ d + 1 := by omega
      _ ≤ (d + 1) ^ 3 := Nat.le_pow (by norm_num)
  have h2powq : 2 * (d + 1) ^ 3 ≤ q := by
    have hmul := Nat.mul_le_mul_right ((d + 1) ^ 3)
      (by norm_num : 2 ≤ 100000)
    exact hmul.trans hfield
  have h2d : 2 * d ≤ q :=
    (Nat.mul_le_mul_left 2 hdPow).trans h2powq
  have hdq : d < q := by omega
  have hqposNat : 0 < q := lt_of_le_of_lt (Nat.zero_le d) hdq
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast hqposNat
  have hDq : D ≤ q := hD.trans (Nat.le_of_lt hdq)
  have h1q : 1 ≤ q := by omega
  have h2diff : 2 * (d - D) ≤ q :=
    (Nat.mul_le_mul_left 2 (Nat.sub_le d D)).trans h2d
  have h2diffReal : (2 : ℝ) * ((d - D : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast h2diff
  have hsurvival :
      (1 / 2 : ℝ) ≤ 1 - ((d - D : ℕ) : ℝ) / (q : ℝ) := by
    have hratio :
        ((d - D : ℕ) : ℝ) / (q : ℝ) ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hqpos).2
      nlinarith
    linarith
  have h2D : 2 * D ≤ q :=
    (Nat.mul_le_mul_left 2 hD).trans h2d
  have h2DReal : (2 : ℝ) * (D : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast h2D
  have hden : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (by omega : 1 < q)
  have hdisagreement :
      (1 / 2 : ℝ) ≤
        ((q - D : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ) := by
    apply (le_div_iff₀ hden).2
    rw [Nat.cast_sub hDq, Nat.cast_sub h1q]
    nlinarith
  have hsurvival_nonneg :
      (0 : ℝ) ≤ 1 - ((d - D : ℕ) : ℝ) / (q : ℝ) :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hsurvival
  calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
    _ ≤ (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) * (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hsurvival (by norm_num)
    _ ≤ (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
        (((q - D : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hdisagreement hsurvival_nonneg

set_option maxHeartbeats 1600000 in
/-- Condition (5) of Lemma 5.6: if the regular ALMSS verifier rejects `X` with probability at most
`10⁻⁶` and `P` has total degree at most `d` and is within relative distance `1/50000` of the
decoded point oracle (with `m' ≤ h`, `p + 1 ≤ h`, `|K| ≥ 10⁵ (d + 1)³`), then the level-zero slice
`u ↦ P(levelTag 0, u)` is computed by a polynomial of total degree at most `d` and degree zero in
every coordinate `j ≥ m + 1`. -/
theorem almssRegularSupportedVerifierData_levelZeroDegree_of_lowRejection
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdistance :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000) :
    IsPolyWithBounds
      (fun u : Fin (mPrime m) → K =>
        MvPolynomial.eval (Fin.cons (levelTag 0) u) P)
      (dParam h m)
      (fun j => if (j : ℕ) < m + 1 then dParam h m else 0) := by
  classical
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let φ : Fin (mPrime m + 1) → MvPolynomial (Fin (mPrime m)) K :=
    Fin.cases (MvPolynomial.C (levelTag 0)) (fun j => MvPolynomial.X j)
  let Pzero : MvPolynomial (Fin (mPrime m)) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C φ P
  have hPzeroEval : ∀ u : Fin (mPrime m) → K,
      MvPolynomial.eval u Pzero =
        MvPolynomial.eval (Fin.cons (levelTag 0) u) P := by
    intro u
    change MvPolynomial.eval u (MvPolynomial.eval₂Hom MvPolynomial.C φ P) =
      MvPolynomial.eval (Fin.cons (levelTag 0) u) P
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂]
    have hcomp : (MvPolynomial.eval u).comp MvPolynomial.C = RingHom.id K := by
      ext a
      simp
    have hφ : (fun s => MvPolynomial.eval u (φ s)) = Fin.cons (levelTag 0) u := by
      funext s
      refine Fin.cases ?_ (fun j => ?_) s
      · simp [φ]
      · simp [φ]
    rw [hcomp, hφ, MvPolynomial.eval₂_id]
  have hcoord : ∀ i : Fin (mPrime m + 1), (φ i).totalDegree ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [φ]
    · simp [φ]
  have hPzeroTotal : Pzero.totalDegree ≤ dParam h m := by
    have hsub := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      φ hcoord P
    have hmul : P.totalDegree * 1 ≤ dParam h m := by simpa using hP
    have heq : Pzero = MvPolynomial.aeval φ P := by
      rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.algebraMap_eq]
    rw [heq]
    exact hsub.trans hmul
  refine ⟨Pzero, hPzeroTotal, ?_, hPzeroEval⟩
  intro j
  by_cases hj : (j : ℕ) < m + 1
  · simpa [hj] using (MvPolynomial.degreeOf_le_totalDegree Pzero j).trans hPzeroTotal
  · simp only [hj, ↓reduceIte]
    by_contra hnot
    have hdegree : 0 < Pzero.degreeOf j := by omega
    have hcBound : (j : ℕ) - (m + 1) < 3 * m + 7 := by
      have hjlt := j.isLt
      simp only [mPrime] at hjlt
      omega
    let c : Fin (3 * m + 7) := ⟨(j : ℕ) - (m + 1), hcBound⟩
    have hc : almssBatchTailCoord c = j := by
      apply Fin.ext
      simp only [almssBatchTailCoord, c]
      omega
    have hfieldSmall : dParam h m < Fintype.card K := by
      have hdPow : dParam h m ≤ (dParam h m + 1) ^ 3 := by
        calc
          dParam h m ≤ dParam h m + 1 := by omega
          _ ≤ (dParam h m + 1) ^ 3 := Nat.le_pow (by norm_num)
      omega
    have haxis :=
      finAxis_two_difference_eventProb_ge
        (K := K) (N := mPrime m) (d := dParam h m)
        (by simp [mPrime]) Pzero hPzeroTotal j hdegree hfieldSmall
    let PairEvent : (Fin (mPrime m) → K) → (Fin 2 ↪ K) → Prop := fun common alpha =>
      MvPolynomial.eval (Function.update common j (alpha 0)) Pzero -
        MvPolynomial.eval (Function.update common j (alpha 1)) Pzero ≠ 0
    let BatchEvent : AlmssGenuineBatchRandomness (K := K) m → Prop := fun r =>
      MvPolynomial.eval
          (Function.update r.1.common j (almssAffineScalar r.1 nodesTwo 0)) Pzero -
        MvPolynomial.eval
          (Function.update r.1.common j (almssAffineScalar r.1 nodesTwo 1)) Pzero ≠ 0
    have haffine :
        Probability.eventProb BatchEvent =
          Probability.eventProb (fun q : (Fin (mPrime m) → K) × (Fin 2 ↪ K) =>
            PairEvent q.1 q.2) := by
      simpa [BatchEvent, PairEvent] using
        (almssGenuineBatchRandomness_common_affineTwo_eventProb_eq
          nodesTwo hnodesTwo nodesFirst hnodesFirst PairEvent)
    have haxisBatch :
        (1 - (((dParam h m) - Pzero.degreeOf j : ℕ) : ℝ) /
            (Fintype.card K : ℝ)) *
            (((Fintype.card K - Pzero.degreeOf j : ℕ) : ℝ) /
              ((Fintype.card K - 1 : ℕ) : ℝ)) ≤
          Probability.eventProb BatchEvent := by
      rw [haffine]
      simpa [PairEvent] using haxis
    have hmarg :
        Probability.eventProb
            (fun R : AlmssRegularVerifierRandomness K p h m scalar => BatchEvent R.batch) =
          Probability.eventProb BatchEvent :=
      almssRegularVerifierRandomness_batch_eventProb_eq
        nodesFirst hnodesFirst scalar hfresh BatchEvent
    have haxisRegular :
        (1 - (((dParam h m) - Pzero.degreeOf j : ℕ) : ℝ) /
            (Fintype.card K : ℝ)) *
            (((Fintype.card K - Pzero.degreeOf j : ℕ) : ℝ) /
              ((Fintype.card K - 1 : ℕ) : ℝ)) ≤
          Probability.eventProb
            (fun R : AlmssRegularVerifierRandomness K p h m scalar => BatchEvent R.batch) := by
      rw [hmarg]
      exact haxisBatch
    have hevent :
        (fun R : AlmssRegularVerifierRandomness K p h m scalar => BatchEvent R.batch) =
          (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
            (∑ q : Fin 2, (if q = 0 then 1 else -1) *
              MvPolynomial.eval
                (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                  (fun i => (blockTag i : K)) (fun i => (enum i : K))
                  nodesTwo nodesFirst nodesRestrict R.batch.1
                    (almssConditionFiveBatchNode c q : AlmssBatchNode.{u} p h m)) P) ≠ 0) := by
      funext R
      apply propext
      have hpoint (q : Fin 2) :
          MvPolynomial.eval
              (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                (fun i => (blockTag i : K)) (fun i => (enum i : K))
                nodesTwo nodesFirst nodesRestrict R.batch.1
                  (almssConditionFiveBatchNode c q : AlmssBatchNode.{u} p h m)) P =
            MvPolynomial.eval
              (Function.update R.batch.1.common j
                (almssAffineScalar R.batch.1 nodesTwo q)) Pzero := by
        rw [hPzeroEval]
        change MvPolynomial.eval
            (almssConditionFiveBatchPoint levelTag nodesTwo R.batch.1 (c, q)) P =
          MvPolynomial.eval
            (Fin.cons (levelTag 0)
              (Function.update R.batch.1.common j
                (almssAffineScalar R.batch.1 nodesTwo q))) P
        unfold almssConditionFiveBatchPoint
        rw [show levelTag (almssLevelIndex 0 (by omega)) = levelTag 0 by congr 1]
        rw [hc]
      rw [Fin.sum_univ_two, hpoint 0, hpoint 1]
      simp [BatchEvent]
      ring_nf
    rw [hevent] at haxisRegular
    have hupper :=
      almssRegularSupportedVerifierData_conditionFive_eventProb_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
        hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L X c P hP
    have hsmall :
        3 * V.rejProb L X +
            PCP.ALMSS.dist (almssDecodedPointOracle hh b
              (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
                scalar X))
              (fun x => MvPolynomial.eval x P) +
            (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) /
              (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) < 1 / 8 := by
      exact almssRegularSupportedVerifierData_lowRejection_error_lt_one_eighth
        scalar hh hm hp hfield (by simpa [V] using hrej) hdistance
    have hquarter :
        (1 / 4 : ℝ) ≤
          (1 - (((dParam h m) - Pzero.degreeOf j : ℕ) : ℝ) /
              (Fintype.card K : ℝ)) *
            (((Fintype.card K - Pzero.degreeOf j : ℕ) : ℝ) /
              ((Fintype.card K - 1 : ℕ) : ℝ)) :=
      two_node_degree_detection_one_quarter_le hdegree
        ((MvPolynomial.degreeOf_le_totalDegree Pzero j).trans hPzeroTotal) hfield
    have hmajor :
        Probability.eventProb
            (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
              (∑ q : Fin 2, (if q = 0 then 1 else -1) *
                MvPolynomial.eval
                  (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                    (fun i => (blockTag i : K)) (fun i => (enum i : K))
                    nodesTwo nodesFirst nodesRestrict R.batch.1
                      (almssConditionFiveBatchNode c q : AlmssBatchNode.{u} p h m)) P) ≠ 0) ≤
          3 * V.rejProb L X +
            PCP.ALMSS.dist (almssDecodedPointOracle hh b
              (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
                scalar X))
              (fun x => MvPolynomial.eval x P) +
            (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) /
              (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
      simpa [V] using hupper
    linarith

end

end
end PCP.GoldreichSudan
