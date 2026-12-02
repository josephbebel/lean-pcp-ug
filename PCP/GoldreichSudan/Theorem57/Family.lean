import PCP.GoldreichSudan.Theorem57.Rate

/-!
# Goldreich--Sudan Theorem 5.7: one compatible finite family

This file chooses the final witnesses in the proof of Theorem 5.7 (GS §5.4) and states the
theorem: for every `c > 1/2` there are binary linear codes with 25-query testers of block length
`M ≤ exp((log k)^c) · k` for infinitely many message lengths `k`.

## Proof outline

The input is the single tuple `m, kPP, n, R, ell₁, V` selected by
`eventually_parameter_one_binary_balanced_prop53`. In particular, `V` comes with the six
Stage-2 inequalities at `p = 2`, the completeness and soundness statements of the balanced
Proposition 5.3, and the additive rejection slack

```text
(3*c*gamma/(1/4096))*o.
```

The result keeps that same tuple and adds

```text
V.n <= ell^A,  V.N <= ell^A,  card V.Rand <= ell^A
```

and the final bound on the block length of the balanced composed code

```text
M <= exp((log (choose(m+m^m,m)*kPP))^cRate)
       * (choose(m+m^m,m)*kPP).
```

The steps are: read off the Stage-2 constants fixed by the finite selection; apply
`stageTwo_explicit_bounds_eventually_polynomial` to its `ell₁` and the three resource
majorants; transfer those bounds to the same `V`; apply the block-length inequality for the
balanced code; and apply `balanced_theorem57_rate`. The same `m, kPP, n, R, ell₁, V` are used
throughout; in particular, the separate existential theorem
`stageTwo_eventually_polynomial_resources` is not used, since it would select a second verifier.
-/

namespace PCP.GoldreichSudan
section

open Filter

noncomputable section

/-- **Theorem 5.7, compatible family selection (GS §5.4).**

For every requested exponent `cRate > 1/2`, the same Stage-2 verifier used by the balanced finite
construction has polynomial encoding length, proof length, and randomness. The balanced tester
keeps the paper's additive `o(1)` rejection slack, and the block length of the balanced composed
code satisfies the final almost-linear rate bound. -/
theorem theorem57_binary_family (cRate : ℝ) (hcRate : 1 / 2 < cRate) :
    ∃ δ γ : ℝ, ∃ A : ℕ, 0 < δ ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ o : ℝ, 0 < o → o < 3 / 4 → ∀ᶠ m : ℕ in atTop,
        ∃ kPP : ℕ, ∃ hkPP : kPP ≠ 0,
          letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
          letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
          ∃ n : ℕ, ∃ _hn : 0 < n,
            ∃ R : Fin n → Line (GaloisField 2 kPP) m,
              ∃ ell₁ : ℕ,
                ∃ V : LinearInnerVerifier
                    (ZMod 2) 2 ((m ^ m + 1) * kPP) 25 1 δ γ,
                  8192 * m ^ m ≤ Fintype.card (GaloisField 2 kPP) ∧
                  Fintype.card (GaloisField 2 kPP) < 16384 * m ^ m ∧
                  (Fintype.card (GaloisField 2 kPP) : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
                  truncLength (320 / o) (Fintype.card (GaloisField 2 kPP)) m ≤ (n : ℝ) ∧
                  (n : ℝ) ≤
                    truncLength (320 / o) (Fintype.card (GaloisField 2 kPP)) m + 1 ∧
                  2 ≤ ell₁ ∧
                  V.n ≤ ((m ^ m + 1) * kPP) ^ A ∧
                  V.N ≤ ((m ^ m + 1) * kPP) ^ A ∧
                  Fintype.card V.Rand ≤ ((m ^ m + 1) * kPP) ^ A ∧
                  let b := gfBasis kPP hkPP
                  let C₀ := truncBlockCode (m ^ m) R
                  let C := binaryBlockCode b C₀
                  let T := binaryLinearCodewordTester b
                    (paperRegularizedTruncTester (m ^ m) R)
                  let replicas := Prop53.balanceReplicas (n * V.n)
                    (Fintype.card (PaperRegularizedTruncRand
                      (GaloisField 2 kPP) n m) * V.N)
                  let C' := Prop53.balancedComposedBlockCode C T V replicas
                  let t₁ : Fin 25 := ⟨0, by omega⟩
                  let t₂ : Fin 25 := ⟨1, by omega⟩
                  let B : ℝ := 4 * γ + 8 + 16 / δ + 48 / ((1 / 4096) * δ)
                  let soundnessConstant : ℝ := 1 / B
                  0 < soundnessConstant ∧ BlockCode.IsBlockLinearCode C' ∧
                    (Prop53.balancedTester T V replicas t₁ t₂).PerfectCompleteness
                      C'.codewords ∧
                    (Prop53.balancedTester T V replicas t₁ t₂).RejectsFar C'.codewords
                      (soundnessConstant * γ)
                      ((3 * soundnessConstant * γ / (1 / 4096)) * o) ∧
                    (∀ x y : Fin (Fintype.card (ExpLE m (m ^ m)) * kPP) → ZMod 2,
                      x ≠ y → (9 / 10 : ℝ) * δ / 2 ≤
                        PCP.RobustLTC.relativeDistance (C'.encode x) (C'.encode y)) ∧
                    let dataLength := n * V.n
                    let proofLength := Fintype.card (PaperRegularizedTruncRand
                      (GaloisField 2 kPP) n m) * V.N
                    (Prop53.balanceReplicas dataLength proofLength * dataLength +
                        proofLength : ℝ) ≤
                      Real.exp ((Real.log (Nat.choose (m + m ^ m) m * kPP)) ^ cRate) *
                        (Nat.choose (m + m ^ m) m * kPP : ℕ) := by
  obtain ⟨δ, γ, hδ, hγ, hγone, c₁, c₂, c₃, c₁', c₂', c₃', hfinite⟩ :=
    eventually_parameter_one_binary_balanced_prop53
  let A : ℕ := 2 * c₂ + 10 * c₂' + 4 * c₃ + 15 * c₃' + 32
  have hpoly := stageTwo_explicit_bounds_eventually_polynomial c₁ c₂ c₃ c₁' c₂' c₃'
  dsimp only at hpoly
  obtain ⟨ell₀, hpolyTail⟩ := Filter.eventually_atTop.mp hpoly
  have hpolyAlong :
      ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, k ≠ 0 → ∀ ell₁ : ℕ, 2 ≤ ell₁ →
        ell₁ ≤ polylog c₁ (2 * ((m ^ m + 1) * k)) →
        (2 * ((m ^ m + 1) * k)) ^ c₂ *
            ((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) ≤
              ((m ^ m + 1) * k) ^ A ∧
        (2 * ((m ^ m + 1) * k)) ^ c₂ *
              ((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
            2 ^ (2 * c₃ * (Nat.log 2 ((m ^ m + 1) * k) + 1)) *
              (((5 * ell₁) ^ c₂' * 2 ^ polylog c₁' (5 * ell₁)) +
                2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
                  2 ^ (8 * polylog c₁' (5 * ell₁))) ≤
              ((m ^ m + 1) * k) ^ A ∧
        2 ^ (2 * c₃ * (Nat.log 2 ((m ^ m + 1) * k) + 1)) *
            (2 ^ (5 * c₃' * (Nat.log 2 ell₁ + 1)) *
              2 ^ (16 * polylog c₁' (5 * ell₁))) ≤
            ((m ^ m + 1) * k) ^ A := by
    filter_upwards [eventually_ge_atTop (max 2 ell₀)] with m hm
    intro k hk ell₁ hell₁ hbound
    have hmne : m ≠ 0 := by omega
    have hmk : m ≤ (m ^ m + 1) * k := by
      have hkone : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      calc
        m ≤ m ^ m := Nat.le_self_pow hmne m
        _ ≤ m ^ m + 1 := Nat.le_succ _
        _ = (m ^ m + 1) * 1 := by simp
        _ ≤ (m ^ m + 1) * k := Nat.mul_le_mul_left _ hkone
    exact hpolyTail _ ((le_max_right 2 ell₀).trans (hm.trans hmk)) ell₁ hell₁ hbound
  refine ⟨δ, γ, A, hδ, hγ, hγone, ?_⟩
  intro o ho ho34
  have hC : 0 < (320 / o : ℝ) := div_pos (by norm_num) ho
  have hrate := balanced_theorem57_rate A (320 / o) cRate hC hcRate
  filter_upwards [hfinite o ho ho34, hpolyAlong, hrate, eventually_ge_atTop 2] with
      m hfiniteM hpolyM hrateM hm
  obtain ⟨kPP, hkPP, hrest⟩ := hfiniteM
  letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
  obtain ⟨n, hn, R, ell₁, V, hfieldLower, hfieldUpper, hfieldSize,
    hnLower, hnUpper, hell₁two, hell₁, hnVExact, hNVExact, hRandVExact,
    hfiniteFields⟩ := hrest
  obtain ⟨hnPolyExpr, hNPolyExpr, hRandPolyExpr⟩ :=
    hpolyM kPP hkPP ell₁ hell₁two hell₁
  have hnV : V.n ≤ ((m ^ m + 1) * kPP) ^ A := hnVExact.trans (by
    simpa only [Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      using hnPolyExpr)
  have hNV : V.N ≤ ((m ^ m + 1) * kPP) ^ A := hNVExact.trans (by
    simpa only [Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      using hNPolyExpr)
  have hRandExponent :
      2 * ((2 + 3 + 3) * polylog c₁' ((2 + 3) * ell₁)) =
        16 * polylog c₁' (5 * ell₁) := by
    ring
  rw [hRandExponent] at hRandVExact
  have hRandV : Fintype.card V.Rand ≤ ((m ^ m + 1) * kPP) ^ A :=
    hRandVExact.trans (by
      simpa only [Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        using hRandPolyExpr)
  have hcard : Fintype.card (GaloisField 2 kPP) = 2 ^ kPP := by
    rw [Fintype.card_eq_nat_card, card_galoisField_two kPP hkPP]
  have hcarrier := balanced_theorem57_length_le_symbolWidthPolynomial
    (F := GaloisField 2 kPP) (n := n) (m := m) (k := kPP)
    (ell := (m ^ m + 1) * kPP) (A := A) (δ := δ) (γ := γ)
    (320 / o) hC hn (by omega) hkPP rfl hfieldUpper hnUpper V hnV hNV
  have hrateBound := hrateM kPP n hkPP
    (by simpa [hcard] using hfieldLower)
    (by simpa [hcard] using hfieldUpper) (by simpa [hcard] using hnUpper)
  refine ⟨kPP, hkPP, n, hn, R, ell₁, V,
    hfieldLower, hfieldUpper, hfieldSize, hnLower, hnUpper, hell₁two,
    hnV, hNV, hRandV, ?_⟩
  dsimp only
  refine ⟨hfiniteFields.1, hfiniteFields.2.1, hfiniteFields.2.2.1,
    hfiniteFields.2.2.2.1, hfiniteFields.2.2.2.2, ?_⟩
  exact hcarrier.trans hrateBound

/-- **Theorem 5.7 for a binary `Code`, with additive slack.**

The output is a binary `Code`, not a singleton-block code. Its 25-query tester has the paper's
rejection function `kappa*epsilon-Lambda*o`, where all three constants are positive and uniform in
the family. The encoder is injective and the tester has a nonempty randomness space. The
vanishing-slack family is selected in `PCP.GoldreichSudan.Theorem21`. -/
theorem theorem57_additive_plain_family (cRate : ℝ) (hcRate : 1 / 2 < cRate) :
    ∃ kappa rho Lambda : ℝ,
      0 < kappa ∧ 0 < rho ∧ 0 < Lambda ∧
      ∀ kZero : ℕ, ∀ o : ℝ, 0 < o → o < 3 / 4 →
        ∃ k M : ℕ, kZero ≤ k ∧ k ≤ M ∧
          ∃ C : Code (ZMod 2) k M,
            IsLinearCode C ∧ Function.Injective C.encode ∧ rho ≤ C.minDistance ∧
              ∃ (Rand : Type) (_ : Fintype Rand), Nonempty Rand ∧
                Nonempty (CodewordTester (ZMod 2) C.codewords 25 Rand
                  (fun epsilon => kappa * epsilon - Lambda * o)) ∧
                (M : ℝ) ≤ Real.exp ((Real.log k) ^ cRate) * (k : ℝ) := by
  obtain ⟨delta, gamma, A, hdelta, hgamma, hgammaOne, hfamily⟩ :=
    theorem57_binary_family cRate hcRate
  let B : ℝ := 4 * gamma + 8 + 16 / delta + 48 / ((1 / 4096) * delta)
  let soundnessConstant : ℝ := 1 / B
  let kappa : ℝ := soundnessConstant * gamma
  let rho : ℝ := (9 / 10 : ℝ) * delta / 2
  let Lambda : ℝ := 3 * soundnessConstant * gamma / (1 / 4096)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hsoundness : 0 < soundnessConstant := by
    dsimp [soundnessConstant]
    positivity
  have hkappa : 0 < kappa := by
    dsimp [kappa]
    positivity
  have hrho : 0 < rho := by
    dsimp [rho]
    positivity
  have hLambda : 0 < Lambda := by
    dsimp [Lambda]
    positivity
  refine ⟨kappa, rho, Lambda, hkappa, hrho, hLambda, ?_⟩
  intro kZero o ho hoUpper
  have hmessage := theorem22_part1_logK_tendsto.eventually_ge_atTop
    (Real.log (max kZero 1 : ℕ))
  obtain ⟨m, hselected, hmessage, hm⟩ :=
    ((hfamily o ho hoUpper).and (hmessage.and (eventually_ge_atTop 2))).exists
  obtain ⟨kPP, hkPP, hrest⟩ := hselected
  letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
  obtain ⟨n, hn, R, ell₁, V, hfieldLower, hfieldUpper, hfieldSize,
    hnLower, hnUpper, hell₁, hnV, hNV, hRandV, hproperties⟩ := hrest
  dsimp only at hproperties
  obtain ⟨hsoundness', hlinear, hcomplete, hfar, hpair, hrate⟩ := hproperties
  let b := gfBasis kPP hkPP
  let C₀ := truncBlockCode (m ^ m) R
  let Cblock := binaryBlockCode b C₀
  let Touter := binaryLinearCodewordTester b
    (paperRegularizedTruncTester (m ^ m) R)
  let dataLength := n * V.n
  let proofLength := Fintype.card (PaperRegularizedTruncRand
    (GaloisField 2 kPP) n m) * V.N
  let replicas := Prop53.balanceReplicas dataLength proofLength
  let C' := Prop53.balancedComposedBlockCode Cblock Touter V replicas
  let t₁ : Fin 25 := ⟨0, by omega⟩
  let t₂ : Fin 25 := ⟨1, by omega⟩
  let T' := Prop53.balancedTester Touter V replicas t₁ t₂
  let k : ℕ := Fintype.card (ExpLE m (m ^ m)) * kPP
  let M : ℕ := replicas * dataLength + proofLength
  let Cplain : Code (ZMod 2) k M := oneBitCodeOfBlockCode C'
  have hcardExp :
      Fintype.card (ExpLE m (m ^ m)) = Nat.choose (m + m ^ m) m := by
    rw [card_expLE]
    simpa using (Nat.choose_symm (n := m + m ^ m) (k := m) (by omega))
  have hellOne : 1 ≤ (m ^ m + 1) * kPP := by
    have hkPPOne : 1 ≤ kPP := Nat.one_le_iff_ne_zero.mpr hkPP
    have hmPow : 1 ≤ m ^ m := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hmessagePos : 0 < messageLength m (m ^ m) := messageLength_pos _ _
  have hmessageLower : (kZero : ℝ) ≤ messageLength m (m ^ m) := by
    have hmaxPos : (0 : ℝ) < (max kZero 1 : ℕ) := by positivity
    have hExp := Real.exp_le_exp.mpr hmessage
    rw [Real.exp_log hmaxPos, Real.exp_log hmessagePos] at hExp
    have hkMax : (kZero : ℝ) ≤ (max kZero 1 : ℕ) := by
      exact_mod_cast (le_max_left kZero 1)
    exact hkMax.trans hExp
  have hkReal : (k : ℝ) =
      messageLength m (m ^ m) * (((m ^ m + 1) * kPP : ℕ) : ℝ) := by
    dsimp [k]
    rw [hcardExp]
    unfold messageLength
    push_cast
    have hden : ((m : ℝ) ^ m + 1) ≠ 0 := by positivity
    field_simp
  have hkZero : kZero ≤ k := by
    have hreal : (kZero : ℝ) ≤ (k : ℝ) := by
      rw [hkReal]
      exact hmessageLower.trans
        (le_mul_of_one_le_right hmessagePos.le (by exact_mod_cast hellOne))
    exact_mod_cast hreal
  have hkPos : 0 < k := by
    dsimp [k]
    rw [hcardExp]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pos_of_ne_zero hkPP)
  have hdistinct : ∃ x y : Fin k → ZMod 2, x ≠ y := by
    let i : Fin k := ⟨0, hkPos⟩
    let x : Fin k → ZMod 2 := fun _ => 0
    let y : Fin k → ZMod 2 := fun j => if j = i then 1 else 0
    refine ⟨x, y, ?_⟩
    intro hxy
    have hi := congrFun hxy i
    simp [x, y] at hi
  have hlinear' : BlockCode.IsBlockLinearCode C' := by
    simpa [C', Cblock, Touter, replicas, dataLength, proofLength, b, C₀, t₁, t₂,
      B, soundnessConstant] using hlinear
  have hcomplete' : T'.PerfectCompleteness C'.codewords := by
    simpa [T', C', Cblock, Touter, replicas, dataLength, proofLength, b, C₀, t₁, t₂,
      B, soundnessConstant] using hcomplete
  have hfar' : T'.RejectsFar C'.codewords kappa (Lambda * o) := by
    simpa [T', C', Cblock, Touter, replicas, dataLength, proofLength, b, C₀, t₁, t₂,
      B, soundnessConstant, kappa, Lambda] using hfar
  have hpair' : ∀ x y : Fin k → ZMod 2, x ≠ y →
      rho ≤ PCP.RobustLTC.relativeDistance (C'.encode x) (C'.encode y) := by
    simpa [C', Cblock, Touter, replicas, dataLength, proofLength, b, C₀, k, rho]
      using hpair
  have hminDistance : rho ≤ Cplain.minDistance := by
    exact oneBitCodeOfBlockCode_minDistance_ge C' rho hdistinct hpair'
  have hencodeInjective : Function.Injective Cplain.encode := by
    intro x y hencode
    by_contra hxy
    have hdist := hpair' x y hxy
    have hblockEncode : C'.encode x = C'.encode y := by
      funext i
      apply symOne_eval_injective
      change Cplain.encode x i = Cplain.encode y i
      exact congrFun hencode i
    rw [hblockEncode] at hdist
    simp [PCP.RobustLTC.relativeDistance] at hdist
    linarith
  have hkM : k ≤ M := by
    have hcard := Fintype.card_le_of_injective Cplain.encode hencodeInjective
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
    norm_num [ZMod.card] at hcard
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hcard
  have hrate' :
      (M : ℝ) ≤ Real.exp ((Real.log k) ^ cRate) * (k : ℝ) := by
    dsimp [M, replicas, dataLength, proofLength]
    simpa [k, hcardExp] using hrate
  have htester : Nonempty (CodewordTester (ZMod 2) Cplain.codewords 25
      (Prop53.BalancedRand V replicas n
        (PaperRegularizedTruncRand (GaloisField 2 kPP) n m))
      (fun epsilon => kappa * epsilon - Lambda * o)) := by
    exact ⟨oneBitCodewordTesterOfLinear C' T' kappa (Lambda * o)
      hkappa.le hcomplete' hfar'⟩
  have hRandNonempty : Nonempty (Prop53.BalancedRand V replicas n
      (PaperRegularizedTruncRand (GaloisField 2 kPP) n m)) := by
    let j : Fin replicas := ⟨0, Prop53.balanceReplicas_pos _ _⟩
    let z : Fin n × Fin V.n := (⟨0, hn⟩, ⟨0, V.n_pos⟩)
    let omega : PaperRegularizedTruncRand (GaloisField 2 kPP) n m :=
      ((⟨0, hn⟩, 0), ⟨0, regularizedPaddingWidth_pos hn⟩)
    obtain ⟨r⟩ := (inferInstance : Nonempty V.Rand)
    exact ⟨(false, (z, j, j), (j, omega, r))⟩
  refine ⟨k, M, hkZero, hkM, Cplain,
    oneBitCodeOfBlockCode_isLinear C' hlinear', hencodeInjective, hminDistance,
    Prop53.BalancedRand V replicas n
      (PaperRegularizedTruncRand (GaloisField 2 kPP) n m), inferInstance,
    hRandNonempty, htester, hrate'⟩

/-- **Theorem 5.7** (GS §5.4), with the paper's form of the tester guarantee.

The constants in `Omega(epsilon) - o(1)` are uniform over the family: for every fixed positive
slack parameter `o`, arbitrarily large message dimensions `k` admit a binary linear code of block
length `M ≤ exp((log k)^c) · k` with a 25-query tester of rejection at least
`kappa * epsilon - Lambda * o`. The universally quantified lower bound `kZero` on `k` expresses the
paper's "infinitely many message lengths" conclusion. -/
theorem theorem57 (c : ℝ) (hc : 1 / 2 < c) :
    ∃ kappa rho Lambda : ℝ,
      0 < kappa ∧ 0 < rho ∧ 0 < Lambda ∧
      ∀ kZero : ℕ, ∀ o : ℝ, 0 < o → o < 3 / 4 →
        ∃ k M : ℕ, kZero ≤ k ∧ k ≤ M ∧
          ∃ C : Code (ZMod 2) k M,
            IsLinearCode C ∧ Function.Injective C.encode ∧ rho ≤ C.minDistance ∧
              ∃ (Rand : Type) (_ : Fintype Rand), Nonempty Rand ∧
                Nonempty (CodewordTester (ZMod 2) C.codewords 25 Rand
                  (fun epsilon => kappa * epsilon - Lambda * o)) ∧
                (M : ℝ) ≤ Real.exp ((Real.log k) ^ c) * (k : ℝ) :=
  theorem57_additive_plain_family c hc

end

end
end PCP.GoldreichSudan
