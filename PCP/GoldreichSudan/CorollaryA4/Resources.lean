import PCP.GoldreichSudan.CorollaryA4.AnalyticSchedule
import PCP.GoldreichSudan.StageThree.Resources

/-!
# Scalar resources for Corollary A.4

The exact finite-cardinality identities and inequalities behind the question, randomness and
answer bounds of Corollary A.4, kept separate from the verifier construction.  Their inputs are
the fields of `CorollaryA4AnalyticScheduleData`.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

variable {C N mm headroom A r ambient c₀ c₁ e : ℕ} {δ τ μ : ℝ}
  {p : Polynomial (ZMod 2)}
  {H F : Type*} [Field H] [Fintype H] [CharP H 2]
  [Field F] [Fintype F] [Algebra H F]

/-- The selector occupies exactly one outer-field element beyond its `q^(mm+2)` query index. -/
theorem CorollaryA4AnalyticScheduleData.selector_bits_eq_routeExponent
    (D : CorollaryA4AnalyticScheduleData C N mm headroom A r ambient c₀ c₁ e
      δ τ μ p H F) :
    D.selectorBits = e * 2 * (mm + 3) := by
  rw [D.selector_bits, D.query_count, D.card_outer, ← pow_succ, ← pow_mul,
    Nat.clog_pow 2 (e * 2 * (mm + 3)) (by norm_num)]

/-- The exact random-bit expression after folding the selector into the geometric tape. -/
theorem CorollaryA4AnalyticScheduleData.baseRandomness_eq
    (D : CorollaryA4AnalyticScheduleData C N mm headroom A r ambient c₀ c₁ e
      δ τ μ p H F) :
    e * 2 * (3 * (mm + 3) + 5) + D.selectorBits = e * 2 * (4 * mm + 17) := by
  rw [D.selector_bits_eq_routeExponent]
  ring

/-- The point-question family has the exact binary cardinality dictated by the quadratic field. -/
theorem CorollaryA4AnalyticScheduleData.pointQuestion_card
    (D : CorollaryA4AnalyticScheduleData C N mm headroom A r ambient c₀ c₁ e
      δ τ μ p H F) :
    Fintype.card (Fin (mm + 3) → F) = 2 ^ (e * 2 * (mm + 3)) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card.symm, D.card_outer,
    ← pow_mul]

/-- The quadratic outer-field answer symbol uses exactly `2e` binary digits. -/
theorem CorollaryA4AnalyticScheduleData.outer_clog_eq
    (D : CorollaryA4AnalyticScheduleData C N mm headroom A r ambient c₀ c₁ e
      δ τ μ p H F) :
    Nat.clog 2 (Fintype.card F) = e * 2 := by
  rw [Nat.card_eq_fintype_card.symm, D.card_outer,
    Nat.clog_pow 2 (e * 2) (by norm_num)]

/-- The concrete A.2 budget is at most a polynomial in the block dimension `mm` times the
inner-field cardinality `2^e`.  This is the budget estimate used by the answer-length bound. -/
theorem corollaryA4Budget_le_routePolynomial
    (cpsi : ℕ)
    (D : CorollaryA4AnalyticScheduleData C N mm
      (corollaryA4Headroom mm cpsi)
      (corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi))
      r ambient c₀ c₁ e δ τ μ p H F) :
    D.b ≤
      (cpsi + 1 + corollaryA4SupportHeadroom cpsi + 35) *
        (mm + 4) ^ 2 * 2 ^ e := by
  let g := cpsi + 1 + corollaryA4SupportHeadroom cpsi
  let B := g + 35
  have hheadroom : corollaryA4Headroom mm cpsi ≤ g * (mm + 2) := by
    rw [corollaryA4Headroom, max_le_iff]
    constructor
    · apply Nat.mul_le_mul_right
      dsimp [g]
      omega
    · calc
        corollaryA4SupportHeadroom cpsi ≤
            corollaryA4SupportHeadroom cpsi * (mm + 2) := by
          simpa only [mul_one] using Nat.mul_le_mul_left
            (corollaryA4SupportHeadroom cpsi) (show 1 ≤ mm + 2 by omega)
        _ ≤ g * (mm + 2) := by
          apply Nat.mul_le_mul_right
          dsimp [g]
          omega
  have hA : corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) ≤
      B * (mm + 4) ^ 2 := by
    dsimp [corollaryA4BudgetCoefficient]
    calc
      (mm + 4) * (corollaryA4Headroom mm cpsi + 30) + 5 ≤
          (mm + 4) * ((g + 30) * (mm + 4)) + 5 * (mm + 4) ^ 2 := by
        apply Nat.add_le_add
        · apply Nat.mul_le_mul_left
          calc
            corollaryA4Headroom mm cpsi + 30 ≤ g * (mm + 2) + 30 :=
              Nat.add_le_add_right hheadroom 30
            _ ≤ (g + 30) * (mm + 4) := by
              nlinarith
        · nlinarith
      _ = B * (mm + 4) ^ 2 := by
        dsimp [B]
        ring
  calc
    D.b ≤ corollaryA4BudgetCoefficient mm (corollaryA4Headroom mm cpsi) *
        Nat.card H := D.budget_linear
    _ ≤ (B * (mm + 4) ^ 2) * Nat.card H := Nat.mul_le_mul_right _ hA
    _ = B * (mm + 4) ^ 2 * 2 ^ e := by rw [D.card_inner]
    _ = (cpsi + 1 + corollaryA4SupportHeadroom cpsi + 35) *
        (mm + 4) ^ 2 * 2 ^ e := rfl

/-- The complete random tape is at most `84 * clog₂(C*N)`. -/
theorem CorollaryA4AnalyticScheduleData.baseRandomness_le_routeClog
    (D : CorollaryA4AnalyticScheduleData C N mm headroom A r ambient c₀ c₁ e
      δ τ μ p H F)
    (hmm : 0 < mm) (hmmL : mm ≤ Nat.clog 2 (C * N)) :
    e * 2 * (3 * (mm + 3) + 5) + D.selectorBits ≤
      84 * Nat.clog 2 (C * N) := by
  rw [D.baseRandomness_eq]
  have he : e ≤ mm * e := by
    calc
      e = 1 * e := by simp
      _ ≤ mm * e := Nat.mul_le_mul_right e hmm
  calc
    e * 2 * (4 * mm + 17) = 8 * (mm * e) + 34 * e := by ring
    _ ≤ 8 * (mm * e) + 34 * (mm * e) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 34 he) _
    _ = 42 * (mm * e) := by ring
    _ ≤ 42 * (Nat.clog 2 (C * N) + mm) :=
      Nat.mul_le_mul_left 42 D.route_padding.le
    _ ≤ 84 * Nat.clog 2 (C * N) := by omega

/-- For a fixed input rescaling `k`, `84 * clog₂(k*n)` is at most a constant depending on `k`
times the paper's randomness resource `log n + u*log(u+2)`. -/
theorem routeClog_le_randomnessResource
    {k n u : ℕ} (hn : 2 ≤ n) (hu : 1 ≤ u) :
    (84 * Nat.clog 2 (k * n) : ℕ) ≤
      (84 : ℝ) * (1 + ((Nat.clog 2 k : ℝ) + 1) / Real.log 3) *
        (PCP.logInputSize n + (u : ℝ) * Real.log ((u : ℝ) + 2)) := by
  have hclogMul : Nat.clog 2 (k * n) ≤ Nat.clog 2 k + Nat.clog 2 n :=
    clog_two_mul_le k n
  have hclogN :
      (Nat.clog 2 n : ℝ) ≤ PCP.logInputSize n + 1 := by
    have h := cast_clog_two_le_logb_add_one n (by omega)
    simpa [Real.logb, PCP.logInputSize, Nat.max_eq_left hn] using h
  let B : ℝ := (Nat.clog 2 k : ℝ) + 1
  let y : ℝ := (u : ℝ) * Real.log ((u : ℝ) + 2)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogMono : Real.log 3 ≤ Real.log ((u : ℝ) + 2) := by
    apply Real.strictMonoOn_log.monotoneOn
    · norm_num
    · change 0 < (u : ℝ) + 2
      positivity
    · exact_mod_cast (show 3 ≤ u + 2 by omega)
  have hlogU : 0 ≤ Real.log ((u : ℝ) + 2) :=
    hlog3.le.trans hlogMono
  have hy : Real.log 3 ≤ y := by
    calc
      Real.log 3 ≤ 1 * Real.log ((u : ℝ) + 2) := by simpa using hlogMono
      _ ≤ (u : ℝ) * Real.log ((u : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hlogU
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq : 0 ≤ B / Real.log 3 := div_nonneg hB hlog3.le
  have hBabsorb : B ≤ (B / Real.log 3) * y := by
    calc
      B = (B / Real.log 3) * Real.log 3 := by field_simp
      _ ≤ (B / Real.log 3) * y := mul_le_mul_of_nonneg_left hy hq
  have hlogInput : 0 ≤ PCP.logInputSize n := by
    have hlogn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    simpa [PCP.logInputSize, Nat.max_eq_left hn] using div_nonneg hlogn hlog2
  have hscale :
      PCP.logInputSize n + B ≤
        (1 + B / Real.log 3) * (PCP.logInputSize n + y) := by
    nlinarith [mul_nonneg hq (add_nonneg hlogInput (hlog3.le.trans hy))]
  have hadd :
      (Nat.clog 2 k : ℝ) + (Nat.clog 2 n : ℝ) ≤
        PCP.logInputSize n + B := by
    dsimp [B]
    linarith
  calc
    ((84 * Nat.clog 2 (k * n) : ℕ) : ℝ) =
        84 * (Nat.clog 2 (k * n) : ℝ) := by norm_num
    _ ≤ 84 * ((Nat.clog 2 k : ℝ) + (Nat.clog 2 n : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hclogMul) (by norm_num)
    _ ≤ 84 * (PCP.logInputSize n + B) :=
      mul_le_mul_of_nonneg_left hadd (by norm_num)
    _ ≤ 84 * ((1 + B / Real.log 3) *
        (PCP.logInputSize n + y)) :=
      mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ = (84 : ℝ) * (1 + ((Nat.clog 2 k : ℝ) + 1) / Real.log 3) *
        (PCP.logInputSize n + (u : ℝ) * Real.log ((u : ℝ) + 2)) := by
      simp only [B, y]
      ring

set_option linter.style.haveILetI false in
/-- The exact formula-independent Corollary A.4 tape satisfies the required randomness bound. -/
theorem exists_corollaryA4BaseRandomness_bound
    {Croute C₂ cpsi c₀ c₁ : ℕ} {δ τ μ : ℝ}
    (hC₂ : 0 < C₂) (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ m n)
    (S : ∀ n, CorollaryA4InputSchedule Croute (C₂ * max 2 n)
      cpsi c₀ c₁ δ τ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      let Sn := S n
      letI : Fact (Irreducible Sn.p) := ⟨Sn.irreducible⟩
      let H := AdjoinRoot Sn.p
      letI : Fintype H :=
        Module.fintypeOfFintype (AdjoinRoot.powerBasis Sn.monic.ne_zero).basis
      letI : CharP H 2 :=
        charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := Sn.p)) 2
      let F := FiniteField.Extension H 2 2
      letI : Fintype F := Fintype.ofFinite F
      (Sn.e * 2 * (3 * (Sn.mm + 3) + 5) + Sn.data.selectorBits : ℝ) ≤
        C * (PCP.logInputSize n +
          (m n : ℝ) * Real.log ((m n : ℝ) + 2)) := by
  let k := Croute * C₂
  let C : ℝ := 84 * (1 + ((Nat.clog 2 k : ℝ) + 1) / Real.log 3)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hC : 0 < C := by
    dsimp [C]
    have : 0 ≤ ((Nat.clog 2 k : ℝ) + 1) / Real.log 3 := by positivity
    positivity
  refine ⟨C, hC, ?_⟩
  intro n hn
  let Sn := S n
  letI fact : Fact (Irreducible Sn.p) := ⟨Sn.irreducible⟩
  let H := AdjoinRoot Sn.p
  letI fintypeH : Fintype H :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis Sn.monic.ne_zero).basis
  letI charH : CharP H 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := Sn.p)) 2
  let F := FiniteField.Extension H 2 2
  letI fintypeF : Fintype F := Fintype.ofFinite F
  dsimp only
  have hmaxN : max 2 n = n := Nat.max_eq_right hn
  have hscaled : 2 ≤ C₂ * n := by nlinarith
  have hmaxScaled : max 2 (C₂ * max 2 n) = C₂ * n := by
    rw [hmaxN, Nat.max_eq_right hscaled]
  have hcapL : Sn.cap ≤ Nat.clog 2 (Croute * max 2 (C₂ * max 2 n)) := by
    rw [Sn.route_dimension]
    exact Nat.div_le_self _ _
  have hmmL : Sn.mm ≤ Nat.clog 2 (Croute * max 2 (C₂ * max 2 n)) :=
    Sn.mm_le_cap.trans hcapL
  have hbase :
      Sn.e * 2 * (3 * (Sn.mm + 3) + 5) + Sn.data.selectorBits ≤
        84 * Nat.clog 2 (k * n) := by
    have hraw := Sn.data.baseRandomness_le_routeClog Sn.mm_pos hmmL
    simpa only [hmaxScaled, k, Nat.mul_assoc] using hraw
  calc
    (Sn.e * 2 * (3 * (Sn.mm + 3) + 5) + Sn.data.selectorBits : ℝ) ≤
        (84 * Nat.clog 2 (k * n) : ℕ) := by exact_mod_cast hbase
    _ ≤ C * (PCP.logInputSize n +
        (m n : ℝ) * Real.log ((m n : ℝ) + 2)) := by
      simpa only [C] using routeClog_le_randomnessResource hn (hm n)

/-- If `mm = L / (s * clog₂ L)` is the capped dimension, `s * clog₂ L ≤ mm` and
`mm * e < L + mm`, then the field
exponent `e` is at most `2*s*clog₂(mm+1)+1`.  This is the scalar step that lets the fixed
verifier satisfy the resource bounds for external parameters `u` larger than its capped
dimension. -/
theorem cappedRoute_exponent_le_clogDimension
    (s L mm e : ℕ) (hmm : 0 < mm)
    (hmmDef : mm = L / (s * Nat.clog 2 L))
    (hscale : s * Nat.clog 2 L ≤ mm)
    (hpad : mm * e < L + mm) :
    e ≤ 2 * s * Nat.clog 2 (mm + 1) + 1 := by
  let t := Nat.clog 2 L
  let a := s * t
  have ha : 0 < a := by
    by_contra h
    have ha0 : a = 0 := Nat.eq_zero_of_not_pos h
    have hmm0 : mm = 0 := by simpa [a, t, ha0] using hmmDef
    omega
  have hmmDef' : mm = L / a := by simpa [a, t] using hmmDef
  have hdiv : a * mm + L % a = L := by
    rw [hmmDef']
    exact Nat.div_add_mod L a
  have hrem : L % a < a := Nat.mod_lt L ha
  have hLlt : L < (mm + 1) * a := by nlinarith
  have haMm : a ≤ mm := by simpa [a, t] using hscale
  have hLsq : L ≤ (mm + 1) ^ 2 := by
    apply Nat.le_of_lt
    calc
      L < (mm + 1) * a := hLlt
      _ ≤ (mm + 1) * mm := Nat.mul_le_mul_left (mm + 1) haMm
      _ < (mm + 1) ^ 2 := by nlinarith
  have hclogSquare : Nat.clog 2 ((mm + 1) ^ 2) ≤
      2 * Nat.clog 2 (mm + 1) := by
    apply Nat.clog_le_of_le_pow
    calc
      (mm + 1) ^ 2 ≤ (2 ^ Nat.clog 2 (mm + 1)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) (mm + 1)) 2
      _ = 2 ^ (2 * Nat.clog 2 (mm + 1)) := by
        rw [← pow_mul]
        congr 1
        omega
  have ht : t ≤ 2 * Nat.clog 2 (mm + 1) := by
    dsimp [t]
    exact (Nat.clog_mono_right 2 hLsq).trans hclogSquare
  have hLroute : L < mm * a + mm := by
    calc
      L < (mm + 1) * a := hLlt
      _ ≤ mm * a + mm := by nlinarith
  have hroute : mm * e < mm * (a + 2) := by
    calc
      mm * e < L + mm := hpad
      _ < (mm * a + mm) + mm := Nat.add_lt_add_right hLroute mm
      _ = mm * (a + 2) := by ring
  have he : e ≤ a + 1 := by
    have helt : e < a + 2 := Nat.lt_of_mul_lt_mul_left hroute
    omega
  calc
    e ≤ a + 1 := he
    _ ≤ s * (2 * Nat.clog 2 (mm + 1)) + 1 := by
      dsimp [a, t]
      gcongr
    _ = 2 * s * Nat.clog 2 (mm + 1) + 1 := by ring

/-- For `k=min(256*u,cap)`, the question exponent splits into its quadratic input term,
linear padding, and a residual `L/(32u)` term. -/
theorem selectedRoute_questionExponent_bound
    {L s cap k e u : ℕ} (hu : 1 ≤ u)
    (hk : k = min (256 * u) cap)
    (hcap : 0 < cap)
    (hcapDef : cap = L / (s * Nat.clog 2 L))
    (hscale : s * Nat.clog 2 L ≤ cap)
    (hroute : k * e < L + k) :
    (2 * e * (k + 3) : ℝ) ≤
      2 * (L : ℝ) + (4000 * (s + 1) : ℕ) * (u : ℝ) +
        (L : ℝ) / (32 * (u : ℝ)) := by
  by_cases hsmall : 256 * u ≤ cap
  · rw [hk, Nat.min_eq_left hsmall] at hroute ⊢
    have hden : (0 : ℝ) < 256 * (u : ℝ) := by positivity
    have hrouteR : (256 * (u : ℝ)) * (e : ℝ) < (L : ℝ) + 256 * u := by
      exact_mod_cast hroute
    have heR : (e : ℝ) < (L : ℝ) / (256 * (u : ℝ)) + 1 := by
      calc
        (e : ℝ) < ((L : ℝ) + 256 * u) / (256 * u) := by
          apply (lt_div_iff₀ hden).2
          nlinarith
        _ = (L : ℝ) / (256 * u) + 1 := by field_simp
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
    push_cast
    calc
      2 * (e : ℝ) * (256 * (u : ℝ) + 3) =
          2 * ((256 * (u : ℝ)) * e) + 6 * e := by ring
      _ ≤ 2 * ((L : ℝ) + 256 * u) + 6 * e := by
        gcongr
      _ ≤ 2 * (L : ℝ) + 4000 * (s + 1) * u +
          (L : ℝ) / (32 * u) := by
        have hLu : 0 ≤ (L : ℝ) / (u : ℝ) := by positivity
        have hfrac : (L : ℝ) / (256 * u) = ((L : ℝ) / u) / 256 := by
          field_simp
        have he6 : 6 * (e : ℝ) ≤ (L : ℝ) / (32 * u) + 6 := by
          rw [hfrac] at heR
          field_simp [show (u : ℝ) ≠ 0 by positivity] at ⊢
          nlinarith
        have hsu : 0 ≤ (s : ℝ) * u := mul_nonneg hs0 (by positivity)
        nlinarith
  · have hcapSmall : cap < 256 * u := Nat.lt_of_not_ge hsmall
    rw [hk, Nat.min_eq_right hcapSmall.le] at hroute ⊢
    have he := cappedRoute_exponent_le_clogDimension s L cap e hcap hcapDef hscale hroute
    have hclog : Nat.clog 2 (cap + 1) ≤ cap + 1 := by
      apply Nat.clog_le_of_le_pow
      exact exponent_le_two_pow (cap + 1)
    have hcapU : cap + 1 ≤ 256 * u := by omega
    have heU : e ≤ 512 * s * u + 1 := by
      calc
        e ≤ 2 * s * Nat.clog 2 (cap + 1) + 1 := he
        _ ≤ 2 * s * (cap + 1) + 1 := by gcongr
        _ ≤ 2 * s * (256 * u) + 1 := by gcongr
        _ = 512 * s * u + 1 := by ring
    have hraw :
        2 * e * (cap + 3) ≤ 2 * L + 4000 * (s + 1) * u := by
      calc
        2 * e * (cap + 3) = 2 * (cap * e) + 6 * e := by ring
        _ ≤ 2 * (L + cap) + 6 * e := by
          gcongr
        _ ≤ 2 * L + 4000 * (s + 1) * u := by nlinarith
    have hdiv : 0 ≤ (L : ℝ) / (32 * (u : ℝ)) := by positivity
    have hrawR : (2 * e * (cap + 3) : ℝ) ≤
        2 * (L : ℝ) + (4000 * (s + 1) : ℕ) * (u : ℝ) := by
      exact_mod_cast hraw
    exact hrawR.trans (le_add_of_nonneg_right hdiv)

/-- The binary ceiling is at most twice its argument. -/
theorem two_pow_clog_two_le_twice {x : ℕ} (hx : 2 ≤ x) :
    2 ^ Nat.clog 2 x ≤ 2 * x := by
  have hclog : 0 < Nat.clog 2 x := Nat.clog_pos (by norm_num) (by omega)
  have hpred : 2 ^ (Nat.clog 2 x - 1) < x :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  calc
    2 ^ Nat.clog 2 x = 2 ^ ((Nat.clog 2 x - 1) + 1) := by congr 1 <;> omega
    _ = 2 ^ (Nat.clog 2 x - 1) * 2 := by rw [pow_succ]
    _ ≤ 2 * x := by nlinarith

/-- The point-question carrier at the selected dimension `k = min (256*u) cap` satisfies the
corrected question bound of Corollary A.4 (`ERRATA.md` E47). -/
theorem exists_selectedRoute_questionPower_bound (K s : ℕ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n u L cap k e : ℕ, 2 ≤ n → 1 ≤ u →
      L = Nat.clog 2 (K * n) →
      k = min (256 * u) cap →
      0 < cap →
      cap = L / (s * Nat.clog 2 L) →
      s * Nat.clog 2 L ≤ cap →
      k * e < L + k →
      (((2 ^ (2 * e)) ^ (k + 3) : ℕ) : ℝ) ≤
        C * ((u : ℝ) + 2) ^ (C * (u : ℝ)) *
          (n : ℝ) ^ (2 + C / (u : ℝ)) := by
  let D : ℝ := 4000 * ((s : ℝ) + 1)
  let P : ℝ := 2 * K
  let C : ℝ := max (P ^ 3) (D + 1)
  have hP : 2 ≤ P := by
    dsimp [P]
    exact_mod_cast (show 2 ≤ 2 * K by omega)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by
    exact lt_of_lt_of_le (by positivity : 0 < D + 1) (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro n u L cap k e hn hu hL hk hcap hcapDef hscale hroute
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hDleC : D ≤ C := by
    exact le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_right _ _)
  have hPcube : P ^ 3 ≤ C := le_max_left _ _
  have hExp : (2 * e * (k + 3) : ℝ) ≤
      2 * (L : ℝ) + D * (u : ℝ) + (L : ℝ) / (32 * (u : ℝ)) := by
    simpa only [D, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
      selectedRoute_questionExponent_bound hu hk hcap hcapDef hscale hroute
  have hKn : 2 ≤ K * n := by nlinarith
  have hceilNat : 2 ^ L ≤ 2 * (K * n) := by
    rw [hL]
    exact two_pow_clog_two_le_twice hKn
  have hceil : (2 : ℝ) ^ (L : ℝ) ≤ P * (n : ℝ) := by
    have hcast : ((2 ^ L : ℕ) : ℝ) ≤ (2 * (K * n) : ℕ) := by
      exact_mod_cast hceilNat
    simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul,
      P, mul_assoc] using hcast
  have hTwoL : (2 : ℝ) ^ (2 * (L : ℝ)) ≤ P ^ 2 * (n : ℝ) ^ 2 := by
    calc
      (2 : ℝ) ^ (2 * (L : ℝ)) = 2 ^ ((L : ℝ) + L) := by congr 1 <;> ring
      _ = 2 ^ (L : ℝ) * 2 ^ (L : ℝ) := Real.rpow_add (by norm_num) _ _
      _ ≤ (P * (n : ℝ)) * (P * n) := by gcongr
      _ = P ^ 2 * (n : ℝ) ^ 2 := by ring
  have hDu : (2 : ℝ) ^ (D * (u : ℝ)) ≤
      ((u : ℝ) + 2) ^ (C * (u : ℝ)) := by
    calc
      (2 : ℝ) ^ (D * (u : ℝ)) ≤ (u + 2) ^ (D * u) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (mul_nonneg hD (by positivity))
      _ ≤ (u + 2) ^ (C * u) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        exact mul_le_mul_of_nonneg_right hDleC (by positivity)
  let z : ℝ := 1 / (32 * (u : ℝ))
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzle : z ≤ 1 := by
    dsimp [z]
    apply (div_le_one₀ (by positivity)).2
    nlinarith
  have hCle : z ≤ C / (u : ℝ) := by
    dsimp [z]
    have hCone : 1 ≤ C := by
      exact le_trans (by linarith [hD]) (le_max_right _ _)
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < u)).2
    have hcancel : (1 : ℝ) / (32 * u) * u = 1 / 32 := by
      field_simp
    rw [hcancel]
    nlinarith
  have hFrac : (2 : ℝ) ^ ((L : ℝ) / (32 * (u : ℝ))) ≤
      P * (n : ℝ) ^ (C / (u : ℝ)) := by
    have hrewrite : (L : ℝ) / (32 * (u : ℝ)) = (L : ℝ) * z := by
      dsimp [z]
      ring
    rw [hrewrite, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      ((2 : ℝ) ^ (L : ℝ)) ^ z ≤ (P * (n : ℝ)) ^ z :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hz
      _ = P ^ z * (n : ℝ) ^ z := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ P * (n : ℝ) ^ (C / (u : ℝ)) := by
        apply mul_le_mul
        · exact Real.rpow_le_self_of_one_le (by linarith [hP]) hzle
        · exact Real.rpow_le_rpow_of_exponent_le (by linarith) hCle
        · exact Real.rpow_nonneg (by positivity) _
        · positivity
  have hmono : (2 : ℝ) ^ (2 * e * (k + 3) : ℝ) ≤
      2 ^ (2 * (L : ℝ) + D * (u : ℝ) + (L : ℝ) / (32 * (u : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
  calc
    (((2 ^ (2 * e)) ^ (k + 3) : ℕ) : ℝ) =
        (2 : ℝ) ^ (2 * e * (k + 3) : ℕ) := by
      rw [← pow_mul]
      norm_cast
    _ = (2 : ℝ) ^ ((2 * e * (k + 3) : ℕ) : ℝ) :=
      (Real.rpow_natCast 2 (2 * e * (k + 3))).symm
    _ = (2 : ℝ) ^ (2 * e * (k + 3) : ℝ) := by
      congr 1
      norm_cast
    _ ≤ 2 ^ (2 * (L : ℝ) + D * (u : ℝ) +
        (L : ℝ) / (32 * (u : ℝ))) := hmono
    _ = 2 ^ (2 * (L : ℝ)) * 2 ^ (D * (u : ℝ)) *
        2 ^ ((L : ℝ) / (32 * (u : ℝ))) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    _ ≤ (P ^ 2 * (n : ℝ) ^ 2) *
        ((u : ℝ) + 2) ^ (C * (u : ℝ)) *
          (P * (n : ℝ) ^ (C / (u : ℝ))) := by gcongr
    _ = P ^ 3 * ((u : ℝ) + 2) ^ (C * (u : ℝ)) *
        ((n : ℝ) ^ 2 * (n : ℝ) ^ (C / (u : ℝ))) := by ring
    _ ≤ C * ((u : ℝ) + 2) ^ (C * (u : ℝ)) *
        ((n : ℝ) ^ 2 * (n : ℝ) ^ (C / (u : ℝ))) := by gcongr
    _ = C * ((u : ℝ) + 2) ^ (C * (u : ℝ)) *
        (n : ℝ) ^ (2 + C / (u : ℝ)) := by
      rw [Real.rpow_add (by linarith)]
      norm_num [Real.rpow_natCast]

/-! ## Exact finite answer envelope -/

/-- A linear field-size bound on the A.2 budget gives an answer-resource estimate.  The
factor `2^(7e+1)` is intentionally explicit: six copies come from `(b+2)^6`, and one further
copy absorbs the logarithmic factor `clog₂ q = 2e`. -/
theorem cappedRoute_answer_power_bound
    {A b e : ℕ} (hb : b ≤ A * 2 ^ e) :
    (b + 2) ^ 6 * Nat.clog 2 (2 ^ (2 * e)) ≤
      (A + 2) ^ 6 * 2 ^ (7 * e + 1) := by
  rw [Nat.clog_pow 2 (2 * e) (by norm_num)]
  have htwo : 2 ≤ 2 * 2 ^ e := by
    have hpow : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    exact Nat.mul_le_mul_left 2 hpow
  have hbase : b + 2 ≤ (A + 2) * 2 ^ e := by
    calc
      b + 2 ≤ A * 2 ^ e + 2 := Nat.add_le_add_right hb 2
      _ ≤ A * 2 ^ e + 2 * 2 ^ e := by
        exact Nat.add_le_add_left htwo _
      _ = (A + 2) * 2 ^ e := by ring
  have hpowBase : (b + 2) ^ 6 ≤ ((A + 2) * 2 ^ e) ^ 6 :=
    Nat.pow_le_pow_left hbase 6
  have he : e ≤ 2 ^ e := exponent_le_two_pow e
  have hclog : 2 * e ≤ 2 ^ (e + 1) := by
    rw [pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 he
  calc
    (b + 2) ^ 6 * (2 * e) ≤ ((A + 2) * 2 ^ e) ^ 6 * (2 ^ (e + 1)) :=
      Nat.mul_le_mul hpowBase hclog
    _ = (A + 2) ^ 6 * (2 ^ (e * 6) * 2 ^ (e + 1)) := by
      rw [mul_pow, ← pow_mul]
      ring
    _ = (A + 2) ^ 6 * 2 ^ (7 * e + 1) := by
      rw [← pow_add]
      congr 2
      ring


set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
/-- The answer budget at the selected dimension `k = min (256*u) cap` satisfies the paper's
`n^(1/(8u))` answer-length bound, up to a factor `(u+2)^C`. -/
theorem exists_selectedRoute_answerPower_bound (K s B : ℕ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n u L cap k e b : ℕ, 2 ≤ n → 1 ≤ u →
      L = Nat.clog 2 (K * n) →
      k = min (256 * u) cap →
      0 < cap →
      cap = L / (s * Nat.clog 2 L) →
      s * Nat.clog 2 L ≤ cap →
      k * e < L + k →
      b ≤ B * (k + 4) ^ 2 * 2 ^ e →
      (((b + 2) ^ 6 * Nat.clog 2 (2 ^ (2 * e)) : ℕ) : ℝ) ≤
        ((u : ℝ) + 2) ^ C * (n : ℝ) ^ (1 / (8 * (u : ℝ))) := by
  let G : ℕ := (B + 2) * 260 ^ 2
  let Rsmall : ℕ := G ^ 6 * 2 ^ 8 * (2 * K)
  let Rcap : ℕ := G ^ 6 * 2 ^ 8 * 512 ^ (14 * s)
  let C : ℝ := Rsmall + Rcap + 12 + 14 * s
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n u L cap k e b hn hu hL hk hcap hcapDef hscale hroute hb
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkU : k ≤ 256 * u := by rw [hk]; exact min_le_left _ _
  have hkFour : k + 4 ≤ 260 * (u + 2) := by omega
  let A : ℕ := B * (k + 4) ^ 2
  have hA : A + 2 ≤ G * (u + 2) ^ 2 := by
    dsimp [A, G]
    calc
      B * (k + 4) ^ 2 + 2 ≤ B * (260 * (u + 2)) ^ 2 +
          2 * (260 * (u + 2)) ^ 2 := by
        apply Nat.add_le_add
        · gcongr
        · have hpos : 0 < (260 * (u + 2)) ^ 2 := by positivity
          omega
      _ = (B + 2) * 260 ^ 2 * (u + 2) ^ 2 := by ring
  have hAnswer := cappedRoute_answer_power_bound (A := A) (b := b) (e := e) (by simpa [A] using hb)
  have hpolyNat : (A + 2) ^ 6 ≤ G ^ 6 * (u + 2) ^ 12 := by
    calc
      (A + 2) ^ 6 ≤ (G * (u + 2) ^ 2) ^ 6 := Nat.pow_le_pow_left hA 6
      _ = G ^ 6 * (u + 2) ^ 12 := by rw [mul_pow, ← pow_mul]
  have hKn : 2 ≤ K * n := by nlinarith
  have hceilNat : 2 ^ L ≤ 2 * (K * n) := by
    rw [hL]
    exact two_pow_clog_two_le_twice hKn
  let P : ℝ := 2 * K
  have hceil : (2 : ℝ) ^ (L : ℝ) ≤ P * (n : ℝ) := by
    have hcast : ((2 ^ L : ℕ) : ℝ) ≤ (2 * (K * n) : ℕ) := by
      exact_mod_cast hceilNat
    simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul,
      P, mul_assoc] using hcast
  let z : ℝ := 1 / (32 * (u : ℝ))
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hFrac : (2 : ℝ) ^ ((L : ℝ) / (32 * (u : ℝ))) ≤
      P * (n : ℝ) ^ z := by
    have hrewrite : (L : ℝ) / (32 * (u : ℝ)) = (L : ℝ) * z := by
      dsimp [z]
      ring
    rw [hrewrite, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      ((2 : ℝ) ^ (L : ℝ)) ^ z ≤ (P * (n : ℝ)) ^ z :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hz
      _ = P ^ z * (n : ℝ) ^ z := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ P * (n : ℝ) ^ z := by
        gcongr
        apply Real.rpow_le_self_of_one_le
        · dsimp [P]
          exact_mod_cast (show 1 ≤ 2 * K by omega)
        · dsimp [z]
          apply (div_le_one₀ (by positivity)).2
          exact_mod_cast (show 1 ≤ 32 * u by omega)
  have hzTarget : z ≤ 1 / (8 * (u : ℝ)) := by
    dsimp [z]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 32 * u)
      (by positivity : (0 : ℝ) < 8 * u)).2
    nlinarith
  have hnPower : (n : ℝ) ^ z ≤ (n : ℝ) ^ (1 / (8 * (u : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hzTarget
  by_cases hsmall : 256 * u ≤ cap
  · rw [hk, Nat.min_eq_left hsmall] at hroute
    have hden : (0 : ℝ) < 256 * (u : ℝ) := by positivity
    have hrouteR : (256 * (u : ℝ)) * (e : ℝ) < (L : ℝ) + 256 * u := by
      exact_mod_cast hroute
    have heR : (e : ℝ) < (L : ℝ) / (256 * (u : ℝ)) + 1 := by
      calc
        (e : ℝ) < ((L : ℝ) + 256 * u) / (256 * u) := by
          apply (lt_div_iff₀ hden).2
          nlinarith
        _ = (L : ℝ) / (256 * u) + 1 := by field_simp
    have hfieldExp : (7 * e + 1 : ℝ) ≤ (L : ℝ) / (32 * u) + 8 := by
      have hfrac : (L : ℝ) / (256 * u) = ((L : ℝ) / u) / 256 := by
        field_simp
      rw [hfrac] at heR
      field_simp [show (u : ℝ) ≠ 0 by positivity] at ⊢
      nlinarith
    have hfield : ((2 ^ (7 * e + 1) : ℕ) : ℝ) ≤
        2 ^ 8 * P * (n : ℝ) ^ z := by
      calc
        ((2 ^ (7 * e + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (7 * e + 1 : ℕ) := by
          norm_cast
        _ = (2 : ℝ) ^ ((7 * e + 1 : ℕ) : ℝ) :=
          (Real.rpow_natCast 2 (7 * e + 1)).symm
        _ = (2 : ℝ) ^ (7 * e + 1 : ℝ) := by congr 1 <;> norm_cast
        _ ≤ (2 : ℝ) ^ ((L : ℝ) / (32 * u) + 8) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfieldExp
        _ = 2 ^ 8 * (2 : ℝ) ^ ((L : ℝ) / (32 * u)) := by
          rw [Real.rpow_add (by norm_num)]
          norm_num [Real.rpow_natCast]
          ring
        _ ≤ 2 ^ 8 * (P * (n : ℝ) ^ z) := by gcongr
        _ = 2 ^ 8 * P * (n : ℝ) ^ z := by ring
    have hfield' : (2 : ℝ) ^ (7 * e + 1 : ℕ) ≤
        2 ^ 8 * P * (n : ℝ) ^ z := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hfield
    have hR : (Rsmall : ℝ) ≤ ((u : ℝ) + 2) ^ (Rsmall : ℝ) := by
      have hbase : 2 ≤ u + 2 := by omega
      have hnat : Rsmall ≤ (u + 2) ^ Rsmall := by
        exact (exponent_le_two_pow Rsmall).trans
          (Nat.pow_le_pow_left hbase Rsmall)
      have hcast : (Rsmall : ℝ) ≤ (((u + 2) ^ Rsmall : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hcast
    have hCR : (Rsmall : ℝ) + 12 ≤ C := by
      dsimp [C]
      have : 0 ≤ (Rcap : ℝ) + 14 * (s : ℝ) := by positivity
      linarith
    have hpowTwelve : ((u : ℝ) + 2) ^ (12 : ℝ) =
        ((u : ℝ) + 2) ^ (12 : ℕ) := by
      simpa using Real.rpow_natCast ((u : ℝ) + 2) 12
    calc
      (((b + 2) ^ 6 * Nat.clog 2 (2 ^ (2 * e)) : ℕ) : ℝ) ≤
          ((A + 2) ^ 6 * 2 ^ (7 * e + 1) : ℕ) := by exact_mod_cast hAnswer
      _ ≤ (G ^ 6 * (u + 2) ^ 12 : ℕ) * (2 ^ (7 * e + 1) : ℕ) := by
        exact_mod_cast Nat.mul_le_mul hpolyNat le_rfl
      _ ≤ (Rsmall : ℝ) * ((u : ℝ) + 2) ^ (12 : ℝ) * (n : ℝ) ^ z := by
        push_cast
        calc
          (G : ℝ) ^ 6 * (u + 2) ^ 12 * (2 : ℝ) ^ (7 * e + 1) ≤
              (G : ℝ) ^ 6 * (u + 2) ^ 12 *
                (2 ^ 8 * P * (n : ℝ) ^ z) :=
            mul_le_mul_of_nonneg_left hfield' (by positivity)
          _ = (Rsmall : ℝ) * ((u : ℝ) + 2) ^ (12 : ℝ) * (n : ℝ) ^ z := by
            rw [hpowTwelve]
            simp only [Rsmall, P, Nat.cast_pow, Nat.cast_mul,
              Nat.cast_ofNat]
            ring
      _ ≤ ((u : ℝ) + 2) ^ ((Rsmall : ℝ) + 12) * (n : ℝ) ^ z := by
        rw [Real.rpow_add (by positivity)]
        gcongr
      _ ≤ ((u : ℝ) + 2) ^ C * (n : ℝ) ^ (1 / (8 * (u : ℝ))) := by
        exact mul_le_mul
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hCR) hnPower
          (Real.rpow_nonneg (by positivity) _) (by positivity)
  · have hcapSmall : cap < 256 * u := Nat.lt_of_not_ge hsmall
    rw [hk, Nat.min_eq_right hcapSmall.le] at hroute
    have he := cappedRoute_exponent_le_clogDimension s L cap e hcap hcapDef hscale hroute
    have hfieldExp : 7 * e + 1 ≤ 14 * s * Nat.clog 2 (cap + 1) + 8 := by nlinarith
    have hceilCap : 2 ^ Nat.clog 2 (cap + 1) ≤ 2 * (cap + 1) :=
      two_pow_clog_two_le_twice (by omega)
    have hcapU : 2 * (cap + 1) ≤ 512 * (u + 2) := by omega
    have hfieldNat : 2 ^ (7 * e + 1) ≤
        2 ^ 8 * 512 ^ (14 * s) * (u + 2) ^ (14 * s) := by
      calc
        2 ^ (7 * e + 1) ≤ 2 ^ (14 * s * Nat.clog 2 (cap + 1) + 8) :=
          Nat.pow_le_pow_right (by norm_num) hfieldExp
        _ = 2 ^ 8 * (2 ^ Nat.clog 2 (cap + 1)) ^ (14 * s) := by
          rw [pow_add, ← pow_mul]
          ring
        _ ≤ 2 ^ 8 * (512 * (u + 2)) ^ (14 * s) := by
          gcongr
          exact hceilCap.trans hcapU
        _ = 2 ^ 8 * 512 ^ (14 * s) * (u + 2) ^ (14 * s) := by
          rw [mul_pow]
          ring
    have hR : (Rcap : ℝ) ≤ ((u : ℝ) + 2) ^ (Rcap : ℝ) := by
      have hbase : 2 ≤ u + 2 := by omega
      have hnat : Rcap ≤ (u + 2) ^ Rcap := by
        exact (exponent_le_two_pow Rcap).trans (Nat.pow_le_pow_left hbase Rcap)
      have hcast : (Rcap : ℝ) ≤ (((u + 2) ^ Rcap : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hcast
    have hCR : (Rcap : ℝ) + 12 + 14 * s ≤ C := by
      dsimp [C]
      have : 0 ≤ (Rsmall : ℝ) := by positivity
      linarith
    have hnOne : 1 ≤ (n : ℝ) ^ (1 / (8 * (u : ℝ))) :=
      Real.one_le_rpow (by linarith) (by positivity)
    calc
      (((b + 2) ^ 6 * Nat.clog 2 (2 ^ (2 * e)) : ℕ) : ℝ) ≤
          ((A + 2) ^ 6 * 2 ^ (7 * e + 1) : ℕ) := by exact_mod_cast hAnswer
      _ ≤ (G ^ 6 * (u + 2) ^ 12 : ℕ) *
          (2 ^ 8 * 512 ^ (14 * s) * (u + 2) ^ (14 * s) : ℕ) := by
        exact_mod_cast Nat.mul_le_mul hpolyNat hfieldNat
      _ = (Rcap : ℝ) * ((u : ℝ) + 2) ^ (12 + 14 * s : ℕ) := by
        push_cast
        simp only [Rcap, G, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
        ring
      _ ≤ ((u : ℝ) + 2) ^ ((Rcap : ℝ) + 12 + 14 * s) := by
        calc
          (Rcap : ℝ) * ((u : ℝ) + 2) ^ (12 + 14 * s : ℕ) ≤
              ((u : ℝ) + 2) ^ (Rcap : ℝ) *
                ((u : ℝ) + 2) ^ (12 + 14 * s : ℕ) := by
            gcongr
          _ = ((u : ℝ) + 2) ^ ((Rcap : ℝ) + 12 + 14 * s) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
            congr 1
            push_cast
            ring
      _ ≤ ((u : ℝ) + 2) ^ C :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hCR
      _ ≤ ((u : ℝ) + 2) ^ C * (n : ℝ) ^ (1 / (8 * (u : ℝ))) :=
        le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _) hnOne

end

end
end PCP.GoldreichSudan
