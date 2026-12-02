import PCP.GoldreichSudan.InnerVerifier.QuantitativeProp53

/-!
# Footnote-13 balancing for Proposition 5.3

Goldreich--Sudan footnote 13 applies the replication operation of Proposition 5.2 to the two
physical codeword parts of Proposition 5.3: the data part `E` and the proof part `P`.  This file
replicates the complete `E`-part `floor(|P|/|E|) + 1` times (`balanceReplicas`) so that its
length dominates that of the shared `P`-part, adds the paper's replication test, and proves linearity, completeness, distance and
quantitative additive soundness of the balanced tester
(`balanced_quantitative_soundness_of_uniform_queries`).
-/

namespace PCP.GoldreichSudan
section

noncomputable section

open scoped BigOperators

namespace Prop53

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {K Nout q b p a : ℕ} {δ γ : ℝ}
variable {RandOut : Type} [Fintype RandOut]

/-- The paper's number of data replicas: `floor(P/E) + 1`. -/
def balanceReplicas (dataLength proofLength : ℕ) : ℕ :=
  proofLength / dataLength + 1

theorem balanceReplicas_pos (dataLength proofLength : ℕ) :
    0 < balanceReplicas dataLength proofLength := by
  simp [balanceReplicas]

theorem proofLength_le_balanceReplicas_mul (hdata : 0 < dataLength) (proofLength : ℕ) :
    proofLength ≤ balanceReplicas dataLength proofLength * dataLength := by
  have hlt : proofLength < (proofLength / dataLength + 1) * dataLength := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ proofLength hdata
  simpa [balanceReplicas] using hlt.le

theorem balanceReplicas_mul_le_add (dataLength proofLength : ℕ) :
    balanceReplicas dataLength proofLength * dataLength ≤ proofLength + dataLength := by
  unfold balanceReplicas
  calc
    (proofLength / dataLength + 1) * dataLength =
        proofLength / dataLength * dataLength + dataLength := by
      rw [Nat.add_mul, one_mul]
    _ ≤ proofLength + dataLength := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

/-- Footnote 13 increases the unbalanced physical length by at most one further complete proof
carrier.  This is the exact `O(E + P)` estimate used in Theorem 5.7's final rate calculation. -/
theorem balancedLength_le_data_add_two_mul_proof (dataLength proofLength : ℕ) :
    balanceReplicas dataLength proofLength * dataLength + proofLength ≤
      dataLength + 2 * proofLength := by
  have h := balanceReplicas_mul_le_add dataLength proofLength
  omega

/-- The balanced physical carrier: replicated complete `E`-parts and one shared `P`-part. -/
abbrev BalancedComposedIdx (k Nout n : ℕ) (RandOut : Type) (N : ℕ) :=
  (Fin k × (Fin Nout × Fin n)) ⊕ (RandOut × Fin N)

/-- Reindex the balanced physical carrier as the paper's flat codeword. -/
def balancedComposedIdxEquiv (k Nout n : ℕ) (RandOut : Type) [Fintype RandOut] (N : ℕ) :
    BalancedComposedIdx k Nout n RandOut N ≃
      Fin (k * (Nout * n) + Fintype.card RandOut * N) :=
  (Equiv.sumCongr
      (((Equiv.refl (Fin k)).prodCongr finProdFinEquiv).trans finProdFinEquiv)
      (((Fintype.equivFin RandOut).prodCongr (Equiv.refl (Fin N))).trans
        finProdFinEquiv)).trans
    finSumFinEquiv

/-- Proposition 5.3's raw word with its complete data part replicated `k` times. -/
def balancedRaw (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (x : Fin K → F) :
    BalancedComposedIdx k Nout V.n RandOut V.N → Sym F a :=
  Sum.elim (fun z => raw C T V x (Sum.inl z.2)) (fun z => raw C T V x (Sum.inr z))

/-- The balanced Proposition-5.3 encoding. -/
def balancedEncode (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (x : Fin K → F) :
    Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a :=
  fun i => balancedRaw C T V k x
    ((balancedComposedIdxEquiv k Nout V.n RandOut V.N).symm i)

/-- The balanced encoding as a heterogeneous block code. -/
def balancedComposedBlockCode (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) :
    BlockCode F a K (k * (Nout * V.n) + Fintype.card RandOut * V.N) where
  encode := balancedEncode C T V k

@[simp]
theorem balancedEncode_apply_equiv (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (x : Fin K → F)
    (z : BalancedComposedIdx k Nout V.n RandOut V.N) :
    balancedEncode C T V k x (balancedComposedIdxEquiv k Nout V.n RandOut V.N z) =
      balancedRaw C T V k x z := by
  simp [balancedEncode]

/-- A flat balanced received word on the complete physical carrier. -/
def balancedRawWord (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a) :
    BalancedComposedIdx k Nout V.n RandOut V.N → Sym F a :=
  fun z => w (balancedComposedIdxEquiv k Nout V.n RandOut V.N z)

/-- Read one replica together with the shared proof part as an unbalanced Proposition-5.3 word. -/
def selectedReplicaWord (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a)
    (js : Fin k) :
    Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a :=
  fun i => match (composedIdxEquiv Nout V.n RandOut V.N).symm i with
    | Sum.inl z => balancedRawWord V k w (Sum.inl (js, z))
    | Sum.inr z => balancedRawWord V k w (Sum.inr z)

/-- The complete data block of one replica. -/
def balancedReplicaBlock (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a)
    (js : Fin k) : Fin Nout × Fin V.n → Sym F a :=
  fun z => balancedRawWord V k w (Sum.inl (js, z))

/-- Balanced-test randomness: a branch bit, a complete data coordinate and replica pair, and a
selected replica together with Proposition-5.3 coins. -/
abbrev BalancedRand (V : LinearInnerVerifier F q b p a δ γ) (k Nout : ℕ)
    (RandOut : Type) :=
  Bool × ((Fin Nout × Fin V.n) × Fin k × Fin k) × (Fin k × (RandOut × V.Rand))

/-- Embed one unbalanced composed query into the selected balanced replica. -/
def balanceRemap (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (js : Fin k) :
    ComposedIdx Nout V.n RandOut V.N → BalancedComposedIdx k Nout V.n RandOut V.N :=
  Sum.elim (fun z => Sum.inl (js, z)) Sum.inr

@[simp]
theorem balancedRaw_balanceRemap
    (C : BlockCode F b K Nout) (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (x : Fin K → F)
    (js : Fin k) (z : ComposedIdx Nout V.n RandOut V.N) :
    balancedRaw C T V k x (balanceRemap V k js z) = raw C T V x z := by
  cases z <;> rfl

/-- The paper's balanced query map.  The replication branch uses slots `t₁,t₂`; the inner-test
branch runs the complete Proposition-5.3 query on one uniformly selected replica. -/
def balancedQuery (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (t₁ _t₂ : Fin p) :
    BalancedRand V k Nout RandOut → Fin p →
      Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) :=
  fun R t => balancedComposedIdxEquiv k Nout V.n RandOut V.N
    (if R.1 then
      Sum.inl ((if t = t₁ then R.2.1.2.1 else R.2.1.2.2), R.2.1.1)
    else
      balanceRemap V k R.2.2.1
        (remap T V R.2.2.2.1 (V.query (T.cond R.2.2.2.1) R.2.2.2.2 t)))

/-- The replication condition or the Proposition-5.3 condition, according to the branch bit. -/
def balancedCond (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (t₁ t₂ : Fin p) :
    BalancedRand V k Nout RandOut → LinearConditions F (p * a) :=
  fun R => if R.1 then blockEqConditions F p a t₁ t₂
    else V.cond (T.cond R.2.2.2.1) R.2.2.2.2

/-- Footnote 13's balanced codeword tester. -/
def balancedTester (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (t₁ t₂ : Fin p) :
    LinearCodewordTester F
      (k * (Nout * V.n) + Fintype.card RandOut * V.N) a p
      (BalancedRand V k Nout RandOut) where
  query := balancedQuery T V k t₁ t₂
  cond := balancedCond T V k t₁ t₂

/-- Footnote-13 balancing preserves linearity of the Proposition-5.3 code. -/
theorem balancedComposedBlockCode_isBlockLinearCode
    (C : BlockCode F b K Nout) (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (hC : BlockCode.IsBlockLinearCode C)
    (hT : T.PerfectCompleteness C.codewords) :
    BlockCode.IsBlockLinearCode (balancedComposedBlockCode C T V k) := by
  have hbase := composedBlockCode_isBlockLinearCode C T V hC hT
  intro c d x y
  funext i
  let z := (balancedComposedIdxEquiv k Nout V.n RandOut V.N).symm i
  change balancedRaw C T V k (c • x + d • y) z =
    c • balancedRaw C T V k x z + d • balancedRaw C T V k y z
  have hraw (u : ComposedIdx Nout V.n RandOut V.N) :
      raw C T V (c • x + d • y) u =
        c • raw C T V x u + d • raw C T V y u := by
    have hu := congrFun (hbase c d x y) (composedIdxEquiv Nout V.n RandOut V.N u)
    simpa [balancedComposedBlockCode, composedBlockCode, encode_apply_equiv] using hu
  cases z with
  | inl z => exact hraw (Sum.inl z.2)
  | inr z => exact hraw (Sum.inr z)

/-- Perfect completeness of the balanced tester: inner tests see the canonical Prop. 5.3
word, while every data replica is identical in the replication branch. -/
theorem balancedTester_completeness
    (C : BlockCode F b K Nout) (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (t₁ t₂ : Fin p) (x : Fin K → F)
    (hT : ∀ omega, T.accepts (C.encode x) omega)
    (R : BalancedRand V k Nout RandOut) :
    (balancedTester T V k t₁ t₂).accepts (balancedEncode C T V k x) R := by
  obtain ⟨sel, ⟨z, j₁, j₂⟩, ⟨js, omega, R₂⟩⟩ := R
  cases sel
  · have hbase := tester_completeness C T V x hT (omega, R₂)
    unfold LinearCodewordTester.accepts at hbase ⊢
    have hview : (balancedTester T V k t₁ t₂).view (balancedEncode C T V k x)
        (false, (z, j₁, j₂), (js, omega, R₂)) =
        (tester T V).view (encode C T V x) (omega, R₂) := by
      funext s
      simp only [LinearCodewordTester.view, balancedTester, balancedQuery, Bool.false_eq_true,
        ↓reduceIte, balancedEncode_apply_equiv, tester, encode_apply_equiv,
        balancedRaw_balanceRemap]
    rw [hview]
    exact hbase
  · unfold LinearCodewordTester.accepts
    change (blockEqConditions F p a t₁ t₂).Sat _
    rw [blockEqConditions_sat_iff]
    intro s
    simp [LinearCodewordTester.view, balancedTester, balancedQuery, balancedRaw]

/-- The complete data carrier inherits the product of outer-code distance and inner encoding
distance. -/
theorem composedData_relativeDistance_ge
    (C : BlockCode F b K Nout) (V : LinearInnerVerifier F q b p a δ γ)
    {rho : ℝ} {x y : Fin K → F}
    (houter : rho ≤ PCP.RobustLTC.relativeDistance (C.encode x) (C.encode y)) :
    rho * δ ≤ PCP.RobustLTC.relativeDistance
      (fun z : Fin Nout × Fin V.n => V.E (C.encode x z.1) z.2)
      (fun z : Fin Nout × Fin V.n => V.E (C.encode y z.1) z.2) := by
  rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
  have hpoint (i : Fin Nout) :
      δ * (if C.encode x i = C.encode y i then (0 : ℝ) else 1) ≤
        PCP.RobustLTC.relativeDistance (V.E (C.encode x i)) (V.E (C.encode y i)) := by
    by_cases hi : C.encode x i = C.encode y i
    · simp [hi, PCP.RobustLTC.relativeDistance]
    · simpa [hi] using V.relativeDistance_E_ge hi
  calc
    rho * δ ≤ δ * PCP.RobustLTC.relativeDistance (C.encode x) (C.encode y) := by
      nlinarith [V.δ_pos]
    _ = Probability.avg (fun i : Fin Nout =>
        δ * (if C.encode x i = C.encode y i then (0 : ℝ) else 1)) := by
      rw [Probability.avg_mul_left, IVComp.avg_ite_eq_relativeDistance]
    _ ≤ Probability.avg (fun i : Fin Nout =>
        PCP.RobustLTC.relativeDistance (V.E (C.encode x i)) (V.E (C.encode y i))) :=
      Probability.avg_le_avg hpoint

/-- The balanced code has relative distance at least half the product of the outer and inner
distances.  This is footnote 13's denominator argument. -/
theorem balancedEncode_relativeDistance_ge
    (C : BlockCode F b K Nout) (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (hk : 0 < k) (hNout : 0 < Nout)
    (hbalance : Fintype.card RandOut * V.N ≤ k * (Nout * V.n))
    {rho : ℝ} {x y : Fin K → F}
    (hrho : 0 ≤ rho)
    (houter : rho ≤ PCP.RobustLTC.relativeDistance (C.encode x) (C.encode y)) :
    rho * δ / 2 ≤ PCP.RobustLTC.relativeDistance
      (balancedEncode C T V k x) (balancedEncode C T V k y) := by
  classical
  let e := balancedComposedIdxEquiv k Nout V.n RandOut V.N
  have hreindex : PCP.RobustLTC.hammingDistance
      (balancedEncode C T V k x) (balancedEncode C T V k y) =
      PCP.RobustLTC.hammingDistance
        (balancedRaw C T V k x) (balancedRaw C T V k y) :=
    hammingDistance_congr_equiv e.symm _ _
  have hsplit := hammingDistance_sum_eq_add
    (balancedRaw C T V k x) (balancedRaw C T V k y)
  have hprod : PCP.RobustLTC.hammingDistance
      (fun z : Fin k × (Fin Nout × Fin V.n) => balancedRaw C T V k x (Sum.inl z))
      (fun z : Fin k × (Fin Nout × Fin V.n) => balancedRaw C T V k y (Sum.inl z)) =
      k * PCP.RobustLTC.hammingDistance
        (fun z : Fin Nout × Fin V.n => V.E (C.encode x z.1) z.2)
        (fun z : Fin Nout × Fin V.n => V.E (C.encode y z.1) z.2) := by
    rw [hammingDistance_prod_eq_sum]
    simp [balancedRaw, raw, Finset.sum_const]
  have hdata := composedData_relativeDistance_ge C V houter
  have hdataCount :
      rho * δ * (Nout * V.n : ℕ) ≤
        (PCP.RobustLTC.hammingDistance
          (fun z : Fin Nout × Fin V.n => V.E (C.encode x z.1) z.2)
          (fun z : Fin Nout × Fin V.n => V.E (C.encode y z.1) z.2) : ℝ) := by
    unfold PCP.RobustLTC.relativeDistance at hdata
    simp only [Fintype.card_prod, Fintype.card_fin] at hdata
    have hdataPos : (0 : ℝ) < (Nout * V.n : ℕ) := by
      exact_mod_cast Nat.mul_pos hNout V.n_pos
    rw [le_div_iff₀ hdataPos] at hdata
    simpa using hdata
  have hraw :
      (k : ℝ) * (rho * δ * (Nout * V.n : ℕ)) ≤
        (PCP.RobustLTC.hammingDistance
          (balancedRaw C T V k x) (balancedRaw C T V k y) : ℝ) := by
    have hleft : k * PCP.RobustLTC.hammingDistance
        (fun z : Fin Nout × Fin V.n => V.E (C.encode x z.1) z.2)
        (fun z : Fin Nout × Fin V.n => V.E (C.encode y z.1) z.2) ≤
        PCP.RobustLTC.hammingDistance
          (balancedRaw C T V k x) (balancedRaw C T V k y) := by
      rw [hsplit, hprod]
      omega
    calc
      (k : ℝ) * (rho * δ * (Nout * V.n : ℕ)) ≤
          (k : ℝ) * (PCP.RobustLTC.hammingDistance
            (fun z : Fin Nout × Fin V.n => V.E (C.encode x z.1) z.2)
            (fun z : Fin Nout × Fin V.n => V.E (C.encode y z.1) z.2) : ℝ) :=
        mul_le_mul_of_nonneg_left hdataCount (Nat.cast_nonneg k)
      _ = (k * PCP.RobustLTC.hammingDistance
          (fun z : Fin Nout × Fin V.n => V.E (C.encode x z.1) z.2)
          (fun z : Fin Nout × Fin V.n => V.E (C.encode y z.1) z.2) : ℕ) := by
        norm_num
      _ ≤ (PCP.RobustLTC.hammingDistance
          (balancedRaw C T V k x) (balancedRaw C T V k y) : ℝ) := by
        exact_mod_cast hleft
  have htotalPos : 0 < k * (Nout * V.n) + Fintype.card RandOut * V.N := by
    have : 0 < k * (Nout * V.n) := Nat.mul_pos hk (Nat.mul_pos hNout V.n_pos)
    omega
  have htotal :
      ((k * (Nout * V.n) + Fintype.card RandOut * V.N : ℕ) : ℝ) ≤
        2 * ((k : ℝ) * (Nout * V.n : ℕ)) := by
    exact_mod_cast (show k * (Nout * V.n) + Fintype.card RandOut * V.N ≤
      2 * (k * (Nout * V.n)) by omega)
  unfold PCP.RobustLTC.relativeDistance
  rw [hreindex, Fintype.card_fin, le_div_iff₀ (by exact_mod_cast htotalPos :
    (0 : ℝ) < (k * (Nout * V.n) + Fintype.card RandOut * V.N : ℕ))]
  calc
    rho * δ / 2 * (k * (Nout * V.n) + Fintype.card RandOut * V.N : ℕ) ≤
        rho * δ / 2 * (2 * ((k : ℝ) * (Nout * V.n : ℕ))) := by
      have hcoef : 0 ≤ rho * δ / 2 :=
        div_nonneg (mul_nonneg hrho V.δ_pos.le) (by norm_num)
      exact mul_le_mul_of_nonneg_left htotal hcoef
    _ = (k : ℝ) * (rho * δ * (Nout * V.n : ℕ)) := by ring
    _ ≤ _ := hraw

/-! ## Additive soundness of the balanced test -/

/-- Pairwise disagreement of complete data replicas. -/
def balancedReplicationError (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a) : ℝ :=
  Probability.avg (fun z : (Fin Nout × Fin V.n) × Fin k × Fin k =>
    if balancedRawWord V k w (Sum.inl (z.2.1, z.1)) =
        balancedRawWord V k w (Sum.inl (z.2.2, z.1)) then 0 else 1)

/-- Average Proposition-5.3 rejection over the selected data replica. -/
def balancedInnerError (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a) : ℝ :=
  Probability.avg (fun js : Fin k => (tester T V).rejProb (selectedReplicaWord V k w js))

/-- Reading a selected balanced replica is exactly reading the corresponding unbalanced raw
word. -/
theorem rawWord_selectedReplicaWord
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a)
    (js : Fin k) (z : ComposedIdx Nout V.n RandOut V.N) :
    rawWord V (selectedReplicaWord V k w js) z =
      balancedRawWord V k w (balanceRemap V k js z) := by
  cases z <;> simp [rawWord, selectedReplicaWord, balanceRemap]

/-- The replication branch accepts exactly when the two selected data symbols agree. -/
theorem balancedTester_accepts_true_iff
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (t₁ t₂ : Fin p) (ht : t₁ ≠ t₂)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a)
    (z : Fin Nout × Fin V.n) (j₁ j₂ js : Fin k) (omega : RandOut) (R₂ : V.Rand) :
    (balancedTester T V k t₁ t₂).accepts w
        (true, (z, j₁, j₂), (js, omega, R₂)) ↔
      balancedRawWord V k w (Sum.inl (j₁, z)) =
        balancedRawWord V k w (Sum.inl (j₂, z)) := by
  unfold LinearCodewordTester.accepts
  change (blockEqConditions F p a t₁ t₂).Sat _ ↔ _
  rw [blockEqConditions_sat_iff]
  have ht' : t₂ ≠ t₁ := Ne.symm ht
  constructor
  · intro h
    funext s
    have hs := h s
    change w (balancedComposedIdxEquiv k Nout V.n RandOut V.N (Sum.inl (j₁, z))) s =
      w (balancedComposedIdxEquiv k Nout V.n RandOut V.N (Sum.inl (j₂, z))) s
    simpa [LinearCodewordTester.view, balancedTester, balancedQuery, ht, ht'] using hs
  · intro h s
    have hs := congrFun h s
    change w (balancedComposedIdxEquiv k Nout V.n RandOut V.N (Sum.inl (j₁, z))) s =
      w (balancedComposedIdxEquiv k Nout V.n RandOut V.N (Sum.inl (j₂, z))) s at hs
    simpa [LinearCodewordTester.view, balancedTester, balancedQuery, ht, ht'] using hs

@[simp]
theorem selectedReplicaWord_apply_equiv
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a)
    (js : Fin k) (z : ComposedIdx Nout V.n RandOut V.N) :
    selectedReplicaWord V k w js (composedIdxEquiv Nout V.n RandOut V.N z) =
      balancedRawWord V k w (balanceRemap V k js z) := by
  cases z <;> simp [selectedReplicaWord, balancedRawWord, balanceRemap]

/-- The inner-test branch is exactly the original Proposition-5.3 test on one selected replica. -/
theorem balancedTester_accepts_false_iff
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ)
    (t₁ t₂ : Fin p)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a)
    (z : Fin Nout × Fin V.n) (j₁ j₂ js : Fin k) (omega : RandOut) (R₂ : V.Rand) :
    (balancedTester T V k t₁ t₂).accepts w
        (false, (z, j₁, j₂), (js, omega, R₂)) ↔
      (tester T V).accepts (selectedReplicaWord V k w js) (omega, R₂) := by
  unfold LinearCodewordTester.accepts
  have hview : (balancedTester T V k t₁ t₂).view w
      (false, (z, j₁, j₂), (js, omega, R₂)) =
      (tester T V).view (selectedReplicaWord V k w js) (omega, R₂) := by
    funext s
    simp only [LinearCodewordTester.view, balancedTester, balancedQuery, Bool.false_eq_true,
      ↓reduceIte, tester, selectedReplicaWord_apply_equiv, balancedRawWord]
  rw [hview]
  simp [balancedTester, balancedCond, tester]

/-- Split the balanced rejection probability at its uniform branch bit. -/
theorem balancedTester_rejProb_selector_split
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (t₁ t₂ : Fin p)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a) :
    (balancedTester T V k t₁ t₂).rejProb w =
      (1 / 2 : ℝ) * Probability.eventProb (fun z :
          (((Fin Nout × Fin V.n) × Fin k × Fin k) ×
            (Fin k × (RandOut × V.Rand))) =>
        ¬(balancedTester T V k t₁ t₂).accepts w (true, z.1, z.2)) +
      (1 / 2 : ℝ) * Probability.eventProb (fun z :
          (((Fin Nout × Fin V.n) × Fin k × Fin k) ×
            (Fin k × (RandOut × V.Rand))) =>
        ¬(balancedTester T V k t₁ t₂).accepts w (false, z.1, z.2)) := by
  unfold LinearCodewordTester.rejProb
  rw [Probability.eventProb_prod_eq_avg_right]
  unfold Probability.avg
  rw [Fintype.sum_bool]
  norm_num [Fintype.card_bool]
  ring

/-- The replication branch is the complete pairwise replica-disagreement average. -/
theorem balancedReplication_branch_eq
    [Nonempty RandOut]
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (hk : 0 < k)
    (t₁ t₂ : Fin p) (ht : t₁ ≠ t₂)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a) :
    Probability.eventProb (fun z :
        (((Fin Nout × Fin V.n) × Fin k × Fin k) ×
          (Fin k × (RandOut × V.Rand))) =>
      ¬(balancedTester T V k t₁ t₂).accepts w (true, z.1, z.2)) =
      balancedReplicationError V k w := by
  classical
  letI : Nonempty (Fin k × (RandOut × V.Rand)) :=
    ⟨⟨⟨0, hk⟩, Classical.choice inferInstance, Classical.choice inferInstance⟩⟩
  rw [Probability.eventProb_prod_eq_avg_right]
  apply congrArg Probability.avg
  funext z
  change Probability.eventProb (fun r : Fin k × (RandOut × V.Rand) =>
      ¬(balancedTester T V k t₁ t₂).accepts w (true, z, r)) = _
  have hconst (r : Fin k × (RandOut × V.Rand)) :
      (¬(balancedTester T V k t₁ t₂).accepts w (true, z, r)) ↔
        ¬(balancedRawWord V k w (Sum.inl (z.2.1, z.1)) =
          balancedRawWord V k w (Sum.inl (z.2.2, z.1))) :=
    not_congr (balancedTester_accepts_true_iff T V k t₁ t₂ ht w
      z.1 z.2.1 z.2.2 r.1 r.2.1 r.2.2)
  simp_rw [hconst]
  rw [Probability.eventProb_const]
  unfold Probability.propIndicator
  by_cases h : balancedRawWord V k w (Sum.inl (z.2.1, z.1)) =
      balancedRawWord V k w (Sum.inl (z.2.2, z.1)) <;> simp [h]

/-- The inner-test branch is the average unbalanced Proposition-5.3 rejection. -/
theorem balancedInner_branch_eq
    [Nonempty RandOut]
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (hk : 0 < k)
    (hNout : 0 < Nout) (t₁ t₂ : Fin p)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a) :
    Probability.eventProb (fun z :
        (((Fin Nout × Fin V.n) × Fin k × Fin k) ×
          (Fin k × (RandOut × V.Rand))) =>
      ¬(balancedTester T V k t₁ t₂).accepts w (false, z.1, z.2)) =
      balancedInnerError T V k w := by
  classical
  letI : Nonempty (Fin k × (RandOut × V.Rand)) :=
    ⟨⟨⟨0, hk⟩, Classical.choice inferInstance, Classical.choice inferInstance⟩⟩
  letI : Nonempty ((Fin Nout × Fin V.n) × Fin k × Fin k) :=
    ⟨⟨⟨⟨0, hNout⟩, ⟨0, V.n_pos⟩⟩, ⟨0, hk⟩, ⟨0, hk⟩⟩⟩
  rw [Probability.eventProb_prod_eq_avg_right]
  change Probability.avg (fun z : (Fin Nout × Fin V.n) × Fin k × Fin k =>
      Probability.eventProb (fun r : Fin k × (RandOut × V.Rand) =>
        ¬(balancedTester T V k t₁ t₂).accepts w (false, z, r))) = _
  let G : ℝ := Probability.avg (fun js : Fin k =>
    (tester T V).rejProb (selectedReplicaWord V k w js))
  have hconst (z : (Fin Nout × Fin V.n) × Fin k × Fin k) :
      Probability.eventProb (fun r : Fin k × (RandOut × V.Rand) =>
        ¬(balancedTester T V k t₁ t₂).accepts w (false, z, r)) = G := by
    rw [Probability.eventProb_prod_eq_avg_right]
    apply congrArg Probability.avg
    funext js
    change Probability.eventProb (fun r : RandOut × V.Rand =>
      ¬(balancedTester T V k t₁ t₂).accepts w (false, z, (js, r))) = _
    apply congrArg Probability.eventProb
    funext r
    apply propext
    exact not_congr (balancedTester_accepts_false_iff T V k t₁ t₂ w
      z.1 z.2.1 z.2.2 js r.1 r.2)
  calc
    _ = Probability.avg (fun _z : (Fin Nout × Fin V.n) × Fin k × Fin k => G) := by
      apply congrArg Probability.avg
      funext z
      exact hconst z
    _ = G := Probability.avg_const G
    _ = balancedInnerError T V k w := rfl

/-- The balanced rejection probability is the half-sum of replication and inner-test errors. -/
theorem balancedTester_rejProb_eq_half_add
    [Nonempty RandOut]
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (hk : 0 < k)
    (hNout : 0 < Nout) (t₁ t₂ : Fin p) (ht : t₁ ≠ t₂)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a) :
    (balancedTester T V k t₁ t₂).rejProb w =
      (1 / 2 : ℝ) * balancedReplicationError V k w +
        (1 / 2 : ℝ) * balancedInnerError T V k w := by
  rw [balancedTester_rejProb_selector_split T V k t₁ t₂ w,
    balancedReplication_branch_eq T V k hk t₁ t₂ ht w,
    balancedInner_branch_eq T V k hk hNout t₁ t₂ w]

/-- Replication error is the complete average of pairwise replica distances. -/
theorem balancedReplicationError_eq_avg_pairwise
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (hk : 0 < k)
    (hNout : 0 < Nout)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a) :
    balancedReplicationError V k w =
      Probability.avg (fun z : Fin k × Fin k =>
        PCP.RobustLTC.relativeDistance
          (balancedReplicaBlock V k w z.1) (balancedReplicaBlock V k w z.2)) := by
  classical
  letI : Nonempty (Fin Nout × Fin V.n) :=
    ⟨⟨⟨0, hNout⟩, ⟨0, V.n_pos⟩⟩⟩
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let f : (Fin Nout × Fin V.n) → (Fin k × Fin k) → ℝ := fun z js =>
    if balancedRawWord V k w (Sum.inl (js.1, z)) =
        balancedRawWord V k w (Sum.inl (js.2, z)) then 0 else 1
  change Probability.avg (fun z : (Fin Nout × Fin V.n) × (Fin k × Fin k) => f z.1 z.2) = _
  rw [Probability.avg_prod_eq_avg_avg, Probability.avg_avg_comm]
  apply congrArg Probability.avg
  funext js
  rw [Prop52.relativeDistance_eq_avg_disagreement]
  rfl

/-- Select one replica whose inner-test rejection plus mean distance to all replicas is controlled
by the complete joint average. -/
theorem exists_balancedReplica_cost_le
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (hk : 0 < k)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a) :
    ∃ js : Fin k,
      (tester T V).rejProb (selectedReplicaWord V k w js) +
          Probability.avg (fun j : Fin k => PCP.RobustLTC.relativeDistance
            (balancedReplicaBlock V k w js) (balancedReplicaBlock V k w j)) ≤
        balancedInnerError T V k w +
          Probability.avg (fun z : Fin k × Fin k => PCP.RobustLTC.relativeDistance
            (balancedReplicaBlock V k w z.1) (balancedReplicaBlock V k w z.2)) := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let cost (js : Fin k) : ℝ :=
    (tester T V).rejProb (selectedReplicaWord V k w js) +
      Probability.avg (fun j : Fin k => PCP.RobustLTC.relativeDistance
        (balancedReplicaBlock V k w js) (balancedReplicaBlock V k w j))
  obtain ⟨js, hjs⟩ := Prop52.exists_le_avg cost
  refine ⟨js, hjs.trans_eq ?_⟩
  calc
    Probability.avg cost = Probability.avg (fun js : Fin k =>
        (tester T V).rejProb (selectedReplicaWord V k w js)) +
      Probability.avg (fun js : Fin k =>
        Probability.avg (fun j : Fin k => PCP.RobustLTC.relativeDistance
          (balancedReplicaBlock V k w js) (balancedReplicaBlock V k w j))) := by
      dsimp [cost]
      rw [Probability.avg_add]
    _ = balancedInnerError T V k w +
        Probability.avg (fun z : Fin k × Fin k => PCP.RobustLTC.relativeDistance
          (balancedReplicaBlock V k w z.1) (balancedReplicaBlock V k w z.2)) := by
      rw [← Probability.avg_prod_eq_avg_avg]
      rfl

/-- One selected replica has joint inner-test and pairwise-replica cost at most four times the
balanced rejection probability. -/
theorem exists_balancedReplica_cost_le_rej
    [Nonempty RandOut]
    (T : LinearCodewordTester F Nout b q RandOut)
    (V : LinearInnerVerifier F q b p a δ γ) (k : ℕ) (hk : 0 < k)
    (hNout : 0 < Nout) (t₁ t₂ : Fin p) (ht : t₁ ≠ t₂)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a) :
    ∃ js : Fin k,
      (tester T V).rejProb (selectedReplicaWord V k w js) +
          Probability.avg (fun j : Fin k => PCP.RobustLTC.relativeDistance
            (balancedReplicaBlock V k w js) (balancedReplicaBlock V k w j)) ≤
        4 * (balancedTester T V k t₁ t₂).rejProb w := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty ((Fin Nout × Fin V.n) × Fin k × Fin k) :=
    ⟨⟨⟨⟨0, hNout⟩, ⟨0, V.n_pos⟩⟩, ⟨0, hk⟩, ⟨0, hk⟩⟩⟩
  obtain ⟨js, hjs⟩ := exists_balancedReplica_cost_le T V k hk w
  refine ⟨js, hjs.trans ?_⟩
  have hhalf := balancedTester_rejProb_eq_half_add T V k hk hNout t₁ t₂ ht w
  have hpair := balancedReplicationError_eq_avg_pairwise V k hk hNout w
  have hinner0 : 0 ≤ balancedInnerError T V k w := by
    unfold balancedInnerError
    apply Probability.avg_nonneg
    intro j
    exact Probability.eventProb_nonneg _
  have hrep0 : 0 ≤ balancedReplicationError V k w := by
    unfold balancedReplicationError
    apply Probability.avg_nonneg
    intro z
    split <;> norm_num
  rw [← hpair]
  nlinarith

/-- Apply quantitative Proposition 5.3 to one selected replica, retaining separate data
and proof distances to one outer codeword.  These are the two physical estimates used in the
footnote-13 soundness proof. -/
theorem selectedReplica_exists_categorywise_close
    [Nonempty RandOut]
    (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b 2 RandOut)
    (V : LinearInnerVerifier F 2 b p a δ γ)
    (cOut oOut : ℝ) (hcOut : 0 < cOut)
    (hOut : T.RejectsFar (Set.range C.encode) cOut oOut)
    (hMarginal : ∀ (t : Fin 2) (f : Fin Nout → ℝ),
      Probability.avg (fun omega : RandOut => f (T.query omega t)) = Probability.avg f)
    (w : Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a) :
    ∃ (z : Fin K → F) (y : Fin Nout → Sym F b),
      let r := (tester T V).rejProb w
      let Dout := PCP.RobustLTC.distanceToCode (Set.range C.encode)
        y
      Dout ≤ oOut / cOut + 4 * r / (cOut * γ * δ) ∧
        PCP.RobustLTC.relativeDistance
          (fun u : Fin Nout × Fin V.n => rawWord V w (Sum.inl u))
          (fun u : Fin Nout × Fin V.n => V.E (C.encode z u.1) u.2) ≤
            r / γ + r / (γ * (δ / 2)) + Dout ∧
        PCP.RobustLTC.relativeDistance
          (fun u : RandOut × Fin V.N => rawWord V w (Sum.inr u))
          (fun u : RandOut × Fin V.N =>
            V.P (T.cond u.1) (fun t => C.encode z (T.query u.1 t)) u.2) ≤
            r / γ + r / (γ * (δ / 2)) + 2 * Dout := by
  classical
  let r := (tester T V).rejProb w
  obtain ⟨y, hyRej, hE, hP⟩ := exists_categorywise_correction T V hMarginal w
  obtain ⟨_cw, ⟨z, rfl⟩, hz⟩ :=
    Aux.exists_relativeDistance_eq_distanceToCode y
      (show (Set.range C.encode).Nonempty from ⟨C.encode 0, ⟨0, rfl⟩⟩)
  let Dout := PCP.RobustLTC.distanceToCode (Set.range C.encode) y
  have hDout : Dout ≤ oOut / cOut + 4 * r / (cOut * γ * δ) := by
    have hout := hOut y
    have hrej : T.rejProb y ≤ 4 * r / (γ * δ) := by
      calc
        T.rejProb y ≤ 2 * (r / (γ * (δ / 2))) := by simpa [r] using hyRej
        _ = 4 * r / (γ * δ) := by
          field_simp [V.γ_pos.ne', V.δ_pos.ne'] <;> ring
    have hscaled : cOut * Dout ≤ oOut + 4 * r / (γ * δ) := by
      dsimp [Dout]
      linarith
    have htargetScaled :
        cOut * (oOut / cOut + 4 * r / (cOut * γ * δ)) =
          oOut + 4 * r / (γ * δ) := by
      field_simp [hcOut.ne', V.γ_pos.ne', V.δ_pos.ne']
    nlinarith
  have hEfinal :
      Probability.avg (fun i : Fin Nout =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.n => rawWord V w (Sum.inl (i, j)))
          (V.E (C.encode z i))) ≤
        r / γ + r / (γ * (δ / 2)) + Dout := by
    have hpoint (i : Fin Nout) :
        PCP.RobustLTC.relativeDistance
            (fun j : Fin V.n => rawWord V w (Sum.inl (i, j)))
            (V.E (C.encode z i)) ≤
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            (if y i = C.encode z i then (0 : ℝ) else 1) := by
      calc
        _ ≤ PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            PCP.RobustLTC.relativeDistance (V.E (y i)) (V.E (C.encode z i)) :=
          PCP.RobustLTC.relativeDistance_triangle _ _ _
        _ ≤ PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            (if y i = C.encode z i then (0 : ℝ) else 1) := by
          have hcode : PCP.RobustLTC.relativeDistance (V.E (y i)) (V.E (C.encode z i)) ≤
              (if y i = C.encode z i then (0 : ℝ) else 1) := by
            by_cases heq : y i = C.encode z i
            · simp [heq, PCP.RobustLTC.relativeDistance]
            · simpa [heq] using IVComp.relativeDistance_le_one
                (V.E (y i)) (V.E (C.encode z i))
          linarith
    calc
      _ ≤ Probability.avg (fun i : Fin Nout =>
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            (if y i = C.encode z i then (0 : ℝ) else 1)) := Probability.avg_le_avg hpoint
      _ = Probability.avg (fun i : Fin Nout =>
          PCP.RobustLTC.relativeDistance
            (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i))) +
          PCP.RobustLTC.relativeDistance y (C.encode z) := by
        rw [Probability.avg_add, IVComp.avg_ite_eq_relativeDistance]
      _ ≤ (r / γ + r / (γ * (δ / 2))) + Dout := by
        dsimp [r]
        dsimp [Dout]
        rw [← hz]
        linarith
  have hslot (t : Fin 2) :
      Probability.eventProb (fun omega : RandOut =>
        y (T.query omega t) ≠ C.encode z (T.query omega t)) =
        PCP.RobustLTC.relativeDistance y (C.encode z) := by
    calc
      _ = Probability.avg (fun omega : RandOut =>
          if y (T.query omega t) = C.encode z (T.query omega t) then (0 : ℝ) else 1) := by
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext omega
        by_cases heq : y (T.query omega t) = C.encode z (T.query omega t) <;> simp [heq]
      _ = Probability.avg (fun i : Fin Nout =>
          if y i = C.encode z i then (0 : ℝ) else 1) :=
        hMarginal t (fun i => if y i = C.encode z i then (0 : ℝ) else 1)
      _ = _ := IVComp.avg_ite_eq_relativeDistance y (C.encode z)
  have hPshift :
      Probability.avg (fun omega : RandOut =>
        PCP.RobustLTC.relativeDistance
          (V.P (T.cond omega) (fun t => y (T.query omega t)))
          (V.P (T.cond omega) (fun t => C.encode z (T.query omega t)))) ≤
        2 * Dout := by
    have hpoint (omega : RandOut) :
        PCP.RobustLTC.relativeDistance
            (V.P (T.cond omega) (fun t => y (T.query omega t)))
            (V.P (T.cond omega) (fun t => C.encode z (T.query omega t))) ≤
          if y (T.query omega 0) ≠ C.encode z (T.query omega 0) ∨
              y (T.query omega 1) ≠ C.encode z (T.query omega 1) then (1 : ℝ) else 0 := by
      by_cases hbad : y (T.query omega 0) ≠ C.encode z (T.query omega 0) ∨
          y (T.query omega 1) ≠ C.encode z (T.query omega 1)
      · rw [ite_eq_left hbad]
        exact IVComp.relativeDistance_le_one _ _
      · rw [ite_eq_right hbad]
        push Not at hbad
        have htuple : (fun t => y (T.query omega t)) =
            fun t => C.encode z (T.query omega t) := by
          funext t
          fin_cases t
          · exact hbad.1
          · exact hbad.2
        simp [htuple, PCP.RobustLTC.relativeDistance]
    calc
      _ ≤ Probability.avg (fun omega : RandOut =>
          if y (T.query omega 0) ≠ C.encode z (T.query omega 0) ∨
              y (T.query omega 1) ≠ C.encode z (T.query omega 1) then (1 : ℝ) else 0) :=
        Probability.avg_le_avg hpoint
      _ = Probability.eventProb (fun omega : RandOut =>
          y (T.query omega 0) ≠ C.encode z (T.query omega 0) ∨
            y (T.query omega 1) ≠ C.encode z (T.query omega 1)) := by
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext omega
        by_cases hbad : y (T.query omega 0) ≠ C.encode z (T.query omega 0) ∨
            y (T.query omega 1) ≠ C.encode z (T.query omega 1) <;> simp [hbad]
      _ ≤ Probability.eventProb (fun omega : RandOut =>
          y (T.query omega 0) ≠ C.encode z (T.query omega 0)) +
          Probability.eventProb (fun omega : RandOut =>
            y (T.query omega 1) ≠ C.encode z (T.query omega 1)) := Probability.eventProb_or_le _ _
      _ = 2 * Dout := by
        rw [hslot 0, hslot 1, hz]
        dsimp [Dout]
        ring
  have hPfinal :
      Probability.avg (fun omega : RandOut =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
          (V.P (T.cond omega) (fun t => C.encode z (T.query omega t)))) ≤
        r / γ + r / (γ * (δ / 2)) + 2 * Dout := by
    calc
      _ ≤ Probability.avg (fun omega : RandOut =>
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
              (V.P (T.cond omega) (fun t => y (T.query omega t))) +
            PCP.RobustLTC.relativeDistance
              (V.P (T.cond omega) (fun t => y (T.query omega t)))
              (V.P (T.cond omega) (fun t => C.encode z (T.query omega t)))) := by
        apply Probability.avg_le_avg
        intro omega
        exact PCP.RobustLTC.relativeDistance_triangle _ _ _
      _ = Probability.avg (fun omega : RandOut =>
          PCP.RobustLTC.relativeDistance
            (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
            (V.P (T.cond omega) (fun t => y (T.query omega t)))) +
          Probability.avg (fun omega : RandOut =>
            PCP.RobustLTC.relativeDistance
              (V.P (T.cond omega) (fun t => y (T.query omega t)))
              (V.P (T.cond omega) (fun t => C.encode z (T.query omega t)))) := by
        rw [Probability.avg_add]
      _ ≤ (r / γ + r / (γ * (δ / 2))) + 2 * Dout := by
        exact add_le_add hP hPshift
  refine ⟨z, y, ?_, ?_, ?_⟩
  · simpa [r, Dout] using hDout
  · rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
    simpa [r, Dout] using hEfinal
  · rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
    simpa [r, Dout] using hPfinal

/-- Footnote 13's category recombination.  If one selected data replica is close to the
canonical data word, all replicas are close to it on average, and the shared proof carrier is
close to its canonical word, then the complete balanced word is close to the balanced encoding.
-/
theorem balanced_relativeDistance_le_selectedReplica
    (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b 2 RandOut)
    (V : LinearInnerVerifier F 2 b p a δ γ)
    (k : ℕ) (hk : 0 < k) (hNout : 0 < Nout)
    (w : Fin (k * (Nout * V.n) + Fintype.card RandOut * V.N) → Sym F a)
    (js : Fin k) (z : Fin K → F) (pair data proof : ℝ)
    (hpair : Probability.avg (fun j : Fin k => PCP.RobustLTC.relativeDistance
      (balancedReplicaBlock V k w js) (balancedReplicaBlock V k w j)) ≤ pair)
    (hdata : PCP.RobustLTC.relativeDistance
      (balancedReplicaBlock V k w js)
      (fun u : Fin Nout × Fin V.n => V.E (C.encode z u.1) u.2) ≤ data)
    (hproof : PCP.RobustLTC.relativeDistance
      (fun u : RandOut × Fin V.N => balancedRawWord V k w (Sum.inr u))
      (fun u : RandOut × Fin V.N =>
        V.P (T.cond u.1) (fun t => C.encode z (T.query u.1 t)) u.2) ≤ proof) :
    PCP.RobustLTC.relativeDistance w (balancedEncode C T V k z) ≤
      pair + data + proof := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let dataCode : Fin Nout × Fin V.n → Sym F a :=
    fun u => V.E (C.encode z u.1) u.2
  have hreplica (j : Fin k) :
      PCP.RobustLTC.relativeDistance (balancedReplicaBlock V k w j) dataCode ≤
        PCP.RobustLTC.relativeDistance
          (balancedReplicaBlock V k w js) (balancedReplicaBlock V k w j) + data := by
    calc
      PCP.RobustLTC.relativeDistance (balancedReplicaBlock V k w j) dataCode ≤
          PCP.RobustLTC.relativeDistance
              (balancedReplicaBlock V k w j) (balancedReplicaBlock V k w js) +
            PCP.RobustLTC.relativeDistance (balancedReplicaBlock V k w js) dataCode :=
        PCP.RobustLTC.relativeDistance_triangle _ _ _
      _ = PCP.RobustLTC.relativeDistance
              (balancedReplicaBlock V k w js) (balancedReplicaBlock V k w j) +
            PCP.RobustLTC.relativeDistance (balancedReplicaBlock V k w js) dataCode := by
        rw [PCP.RobustLTC.relativeDistance_comm]
      _ ≤ _ := by
        change PCP.RobustLTC.relativeDistance
          (balancedReplicaBlock V k w js) dataCode ≤ data at hdata
        linarith
  have hleft :
      PCP.RobustLTC.relativeDistance
          (fun u : Fin k × (Fin Nout × Fin V.n) => balancedRawWord V k w (Sum.inl u))
          (fun u : Fin k × (Fin Nout × Fin V.n) => balancedRaw C T V k z (Sum.inl u)) ≤
        pair + data := by
    rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
    change Probability.avg (fun j : Fin k =>
      PCP.RobustLTC.relativeDistance (balancedReplicaBlock V k w j) dataCode) ≤ _
    calc
      _ ≤ Probability.avg (fun j : Fin k =>
          PCP.RobustLTC.relativeDistance
            (balancedReplicaBlock V k w js) (balancedReplicaBlock V k w j) + data) :=
        Probability.avg_le_avg hreplica
      _ = Probability.avg (fun j : Fin k => PCP.RobustLTC.relativeDistance
            (balancedReplicaBlock V k w js) (balancedReplicaBlock V k w j)) + data := by
        rw [Probability.avg_add, Probability.avg_const]
      _ ≤ pair + data := by linarith
  have hreindex :
      PCP.RobustLTC.relativeDistance w (balancedEncode C T V k z) =
        PCP.RobustLTC.relativeDistance (balancedRawWord V k w) (balancedRaw C T V k z) := by
    have h := IVComp.relativeDistance_congr_equiv
      (balancedComposedIdxEquiv k Nout V.n RandOut V.N) w (balancedEncode C T V k z)
    have hw : (fun i => w (balancedComposedIdxEquiv k Nout V.n RandOut V.N i)) =
        balancedRawWord V k w := rfl
    have henc : (fun i => balancedEncode C T V k z
        (balancedComposedIdxEquiv k Nout V.n RandOut V.N i)) = balancedRaw C T V k z := by
      funext i
      exact balancedEncode_apply_equiv C T V k z i
    rw [hw, henc] at h
    exact h.symm
  have htotalCard : 0 < Fintype.card
      ((Fin k × (Fin Nout × Fin V.n)) ⊕ (RandOut × Fin V.N)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : 0 < k * (Nout * V.n) := Nat.mul_pos hk (Nat.mul_pos hNout V.n_pos)
    omega
  let cE : ℝ := (Fintype.card (Fin k × (Fin Nout × Fin V.n)) : ℝ) /
    (Fintype.card ((Fin k × (Fin Nout × Fin V.n)) ⊕ (RandOut × Fin V.N)) : ℝ)
  let cP : ℝ := (Fintype.card (RandOut × Fin V.N) : ℝ) /
    (Fintype.card ((Fin k × (Fin Nout × Fin V.n)) ⊕ (RandOut × Fin V.N)) : ℝ)
  have hden : 0 < (Fintype.card
      ((Fin k × (Fin Nout × Fin V.n)) ⊕ (RandOut × Fin V.N)) : ℝ) := by
    exact_mod_cast htotalCard
  have hcE1 : cE ≤ 1 := by
    rw [div_le_one hden]
    simp only [Fintype.card_sum]
    exact_mod_cast Nat.le_add_right (Fintype.card (Fin k × (Fin Nout × Fin V.n)))
      (Fintype.card (RandOut × Fin V.N))
  have hcP1 : cP ≤ 1 := by
    rw [div_le_one hden]
    simp only [Fintype.card_sum]
    exact_mod_cast Nat.le_add_left (Fintype.card (RandOut × Fin V.N))
      (Fintype.card (Fin k × (Fin Nout × Fin V.n)))
  rw [hreindex, IVComp.relativeDistance_sum_eq_weighted]
  change cE * _ + cP * _ ≤ _
  have hleft0 := PCP.RobustLTC.relativeDistance_nonneg
    (fun u : Fin k × (Fin Nout × Fin V.n) => balancedRawWord V k w (Sum.inl u))
    (fun u : Fin k × (Fin Nout × Fin V.n) => balancedRaw C T V k z (Sum.inl u))
  have hproof0 := PCP.RobustLTC.relativeDistance_nonneg
    (fun u : RandOut × Fin V.N => balancedRawWord V k w (Sum.inr u))
    (fun u : RandOut × Fin V.N => balancedRaw C T V k z (Sum.inr u))
  have hcE := mul_le_of_le_one_left hleft0 hcE1
  have hcP := mul_le_of_le_one_left hproof0 hcP1
  have hright : PCP.RobustLTC.relativeDistance
      (fun u : RandOut × Fin V.N => balancedRawWord V k w (Sum.inr u))
      (fun u : RandOut × Fin V.N => balancedRaw C T V k z (Sum.inr u)) ≤ proof := by
    simpa [balancedRaw, raw] using hproof
  linarith

set_option maxHeartbeats 1000000 in
/-- Quantitative additive soundness of footnote 13's balanced Proposition-5.3 tester.  The
replication branch selects a data replica at joint cost at most four times the balanced rejection;
the inner-test branch supplies the categorywise correction, and
`balanced_relativeDistance_le_selectedReplica` recombines the intact physical carriers. -/
theorem balanced_quantitative_soundness_of_uniform_queries
    [Nonempty RandOut]
    (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b 2 RandOut)
    (V : LinearInnerVerifier F 2 b p a δ γ)
    (k : ℕ) (hk : 0 < k) (hNout : 0 < Nout)
    (t₁ t₂ : Fin p) (ht : t₁ ≠ t₂)
    (cOut oOut : ℝ) (hcOut : 0 < cOut)
    (hOut : T.RejectsFar (Set.range C.encode) cOut oOut)
    (hMarginal : ∀ (t : Fin 2) (f : Fin Nout → ℝ),
      Probability.avg (fun omega : RandOut => f (T.query omega t)) = Probability.avg f) :
    let B : ℝ := 4 * γ + 8 + 16 / δ + 48 / (cOut * δ)
    let c : ℝ := 1 / B
    (balancedTester T V k t₁ t₂).RejectsFar
      (Set.range (balancedEncode C T V k))
      (c * γ) ((3 * c * γ / cOut) * oOut) := by
  classical
  dsimp only
  intro w
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let B : ℝ := 4 * γ + 8 + 16 / δ + 48 / (cOut * δ)
  let c : ℝ := 1 / B
  let r := (balancedTester T V k t₁ t₂).rejProb w
  obtain ⟨js, hcost⟩ := exists_balancedReplica_cost_le_rej
    T V k hk hNout t₁ t₂ ht w
  let r₀ := (tester T V).rejProb (selectedReplicaWord V k w js)
  let pair := Probability.avg (fun j : Fin k => PCP.RobustLTC.relativeDistance
    (balancedReplicaBlock V k w js) (balancedReplicaBlock V k w j))
  have hcost' : r₀ + pair ≤ 4 * r := by
    simpa [r₀, pair, r] using hcost
  have hr₀_nonneg : 0 ≤ r₀ := Probability.eventProb_nonneg _
  have hpair_nonneg : 0 ≤ pair := by
    dsimp [pair]
    apply Probability.avg_nonneg
    intro j
    exact PCP.RobustLTC.relativeDistance_nonneg _ _
  have hr₀_le : r₀ ≤ 4 * r := by linarith
  have hpair_le : pair ≤ 4 * r := by linarith
  obtain ⟨z, y, hDout, hdata₀, hproof₀⟩ :=
    selectedReplica_exists_categorywise_close C T V cOut oOut hcOut hOut hMarginal
      (selectedReplicaWord V k w js)
  let Dout := PCP.RobustLTC.distanceToCode (Set.range C.encode) y
  have hdata : PCP.RobustLTC.relativeDistance
      (balancedReplicaBlock V k w js)
      (fun u : Fin Nout × Fin V.n => V.E (C.encode z u.1) u.2) ≤
        r₀ / γ + r₀ / (γ * (δ / 2)) + Dout := by
    change PCP.RobustLTC.relativeDistance
      (fun u : Fin Nout × Fin V.n => balancedRawWord V k w (Sum.inl (js, u)))
      (fun u : Fin Nout × Fin V.n => V.E (C.encode z u.1) u.2) ≤ _
    simpa [r₀, Dout, rawWord_selectedReplicaWord, balanceRemap] using hdata₀
  have hproof : PCP.RobustLTC.relativeDistance
      (fun u : RandOut × Fin V.N => balancedRawWord V k w (Sum.inr u))
      (fun u : RandOut × Fin V.N =>
        V.P (T.cond u.1) (fun t => C.encode z (T.query u.1 t)) u.2) ≤
        r₀ / γ + r₀ / (γ * (δ / 2)) + 2 * Dout := by
    simpa [r₀, Dout, rawWord_selectedReplicaWord, balanceRemap] using hproof₀
  have hglobal : PCP.RobustLTC.relativeDistance w (balancedEncode C T V k z) ≤
      pair + (r₀ / γ + r₀ / (γ * (δ / 2)) + Dout) +
        (r₀ / γ + r₀ / (γ * (δ / 2)) + 2 * Dout) := by
    exact balanced_relativeDistance_le_selectedReplica C T V k hk hNout w js z
      pair (r₀ / γ + r₀ / (γ * (δ / 2)) + Dout)
      (r₀ / γ + r₀ / (γ * (δ / 2)) + 2 * Dout) le_rfl hdata hproof
  have hdistance : PCP.RobustLTC.distanceToCode
      (Set.range (balancedEncode C T V k)) w ≤
      pair + (r₀ / γ + r₀ / (γ * (δ / 2)) + Dout) +
        (r₀ / γ + r₀ / (γ * (δ / 2)) + 2 * Dout) := by
    exact (PCP.RobustLTC.distanceToCode_le
      (C := Set.range (balancedEncode C T V k))
      (r := w) (c := balancedEncode C T V k z) ⟨z, rfl⟩).trans hglobal
  have hr_nonneg : 0 ≤ r := Probability.eventProb_nonneg _
  have hr₀_gamma : r₀ / γ ≤ 4 * r / γ := by
    exact (div_le_div_iff_of_pos_right V.γ_pos).2 hr₀_le
  have hr₀_half : r₀ / (γ * (δ / 2)) ≤ 8 * r / (γ * δ) := by
    have hden : 0 < γ * (δ / 2) := mul_pos V.γ_pos (div_pos V.δ_pos (by norm_num))
    have h := (div_le_div_iff_of_pos_right hden).2 hr₀_le
    calc
      r₀ / (γ * (δ / 2)) ≤ 4 * r / (γ * (δ / 2)) := h
      _ = 8 * r / (γ * δ) := by
        field_simp [V.γ_pos.ne', V.δ_pos.ne']
        ring
  have hDout' : Dout ≤ oOut / cOut + 16 * r / (cOut * γ * δ) := by
    have hden : 0 < cOut * γ * δ := mul_pos (mul_pos hcOut V.γ_pos) V.δ_pos
    have hfrac : 4 * r₀ / (cOut * γ * δ) ≤ 16 * r / (cOut * γ * δ) := by
      exact (div_le_div_iff_of_pos_right hden).2 (by nlinarith [hr₀_le])
    dsimp [Dout] at hDout ⊢
    linarith
  have hBterm : B * r / γ =
      4 * r + 8 * r / γ + 16 * r / (γ * δ) +
        48 * r / (cOut * γ * δ) := by
    dsimp [B]
    field_simp [hcOut.ne', V.γ_pos.ne', V.δ_pos.ne']
  have hcoarse : PCP.RobustLTC.distanceToCode
      (Set.range (balancedEncode C T V k)) w ≤
        B * r / γ + 3 * oOut / cOut := by
    calc
      _ ≤ pair + (r₀ / γ + r₀ / (γ * (δ / 2)) + Dout) +
          (r₀ / γ + r₀ / (γ * (δ / 2)) + 2 * Dout) := hdistance
      _ ≤ 4 * r +
          (4 * r / γ + 8 * r / (γ * δ) +
            (oOut / cOut + 16 * r / (cOut * γ * δ))) +
          (4 * r / γ + 8 * r / (γ * δ) +
            2 * (oOut / cOut + 16 * r / (cOut * γ * δ))) := by
        gcongr
      _ = 4 * r + 8 * r / γ + 16 * r / (γ * δ) +
          48 * r / (cOut * γ * δ) + 3 * oOut / cOut := by ring
      _ = B * r / γ + 3 * oOut / cOut := by rw [hBterm]
  have hB_pos : 0 < B := by
    have h16 : 0 < (16 : ℝ) / δ := div_pos (by norm_num) V.δ_pos
    have h48 : 0 < (48 : ℝ) / (cOut * δ) :=
      div_pos (by norm_num) (mul_pos hcOut V.δ_pos)
    dsimp [B]
    nlinarith [V.γ_pos]
  have hc_pos : 0 < c := by
    dsimp [c]
    exact one_div_pos.mpr hB_pos
  have hmul := mul_le_mul_of_nonneg_left hcoarse (mul_nonneg hc_pos.le V.γ_pos.le)
  have hcB : c * γ * (B * r / γ + 3 * oOut / cOut) =
      r + (3 * c * γ / cOut) * oOut := by
    dsimp [c]
    field_simp [hB_pos.ne', hcOut.ne', V.γ_pos.ne']
  change c * γ * PCP.RobustLTC.distanceToCode
      (Set.range (balancedEncode C T V k)) w - (3 * c * γ / cOut) * oOut ≤ r
  rw [hcB] at hmul
  linarith

end Prop53

end

end
end PCP.GoldreichSudan
