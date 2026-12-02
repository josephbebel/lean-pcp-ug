import UniqueGames.KMS.Soundness.FixedQuestion

/-!
# KMS: soundness parameter arithmetic

This file collects the numerical inequalities of the soundness analysis of the Khot–Minzer–Safra
(KMS) reduction, with every asymptotic choice made explicit as a threshold. It specializes the
numerical regime `exists_goodEvent_numeric_regime` of `UniqueGames.DKKMS.Soundness.LemS` to the
quantities in the KMS lower bound, and records the order in which the paper chooses its
parameters: `q`, `C`, `α` first, then `ell`, then the covering scale and `k`
(`exists_kms_soundness_parameter_regime`).
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Grassmann.Pseudorandom

universe u v

variable {ι : Type u} [DecidableEq ι] [Fintype ι]
variable {E : Type v} [DecidableEq E] [Fintype E]
variable [Fintype (Space ι)]

/-- The lower bound on the advice probability of the intersection of the lucky, smooth and
transverse events, for lucky-event probability `a` and tuple size `r`. It has the union-bound
form `P₁ + P₂ + P₃ - 2` with `P₁ = a - 2^{r+q} / 2^{3k}`, `P₂ = 1 - √β · k^{1/4}` and
`P₃ = 1 - 2^{r+q} / 2^{3k}`, each further reduced by `2 β √k 2^{q+4} + 2^q / 2^k`. -/
def kmsAdviceEventFormula
    (a β : ℝ) (q k r : ℕ) : ℝ :=
  ((a - (2 : ℝ) ^ (r + q) / 2 ^ (3 * k) -
        2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k) +
      ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
        2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k) - 1) +
    (((1 - (2 : ℝ) ^ (r + q) / 2 ^ (3 * k)) -
        2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k) - 1)

open Grassmann Boolean
open Classical in
/-- The probability of the intersected advice event on good tuples is at least `a / 2`, given
the lucky-event lower bound `hwindow` for advice dimension `q ≥ 1` and the numerical condition
`a / 2 ≤ kmsAdviceEventFormula a β q k k`. Good tuples have exactly `k` equations, so the tuple
size in the formula is `k`. -/
theorem adviceEventExp_ge_of_uniformLucky_numeric
    {inst : ThreeLin ι E} {β : ℝ} {ell q k : ℕ}
    {C a : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (Good : Finset (Finset E))
    (hGood : ∀ U ∈ Good, U ∈ legitTuples inst k)
    (hq1 : 1 ≤ q) (hqell : q ≤ ell - 1) (hell1 : 1 ≤ ell)
    (hellk : ell ≤ k) (hβell : (2 : ℝ) ^ ell * β ≤ 1 / 8)
    (hwindow : ∀ U ∈ Good,
      a - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
        Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
          (inst.varSpace U))
          (fun Q => @ite ℝ (blockLucky U
            (blockSupportFilter (S U) (F U)) C Q)
            (Classical.propDecidable _) (1 : ℝ) 0))
    (hformula : a / 2 ≤ kmsAdviceEventFormula a β q k k) :
    ∀ U ∈ Good, a / 2 ≤
      adviceEventExp inst β q U
        (fun Q =>
          (blockLucky U (blockSupportFilter (S U) (F U)) C Q ∧
            Smooth inst β ell k U Q) ∧
            (Q : Submodule F2 (Space ι)) ⊓
              (inst.sideCondition U).H = ⊥) := by
  classical
  intro U hU
  have hEvent := adviceLuckySmoothEventExp_ge
    hβ0 (hGood U hU) hq1 hqell hell1 hellk hβell
    (fun Q => blockLucky U (blockSupportFilter (S U) (F U)) C Q)
    (a := a - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k))
    (hwindow U hU)
  have hqk : q ≤ k := by omega
  have hqell' : q ≤ ell := by omega
  have hpow : (2 : ℝ) ^ q ≤ 2 ^ ell := by
    exact pow_le_pow_right₀ (by norm_num) hqell'
  have hβq : (2 : ℝ) ^ q * β ≤ 1 / 8 := by
    exact (mul_le_mul_of_nonneg_right hpow hβ0).trans hβell
  have hTrans := adviceEventExp_intersection_transverse_ge
    (inst := inst) (β := β) (ell := ell) (q := q) (k := k) (U := U)
    hβ0 hβ1 (hGood U hU) hq1 hqk hβq
    (fun Q => blockLucky U (blockSupportFilter (S U) (F U)) C Q)
    hEvent
  have hcard : U.card = k := card_of_mem_legitTuples (hGood U hU)
  have hformulaU : a / 2 ≤ kmsAdviceEventFormula a β q k k := hformula
  rw [hcard] at hTrans
  dsimp [kmsAdviceEventFormula] at hformulaU
  linarith [hTrans, hformulaU]

open Grassmann Boolean
open Classical in
/-- The case `q = 0` of `adviceEventExp_ge_of_uniformLucky_numeric`. It is separate because the
paper allows `q = 0`, while the comparison between covering and advice used for `q ≥ 1` needs
positive dimension. For `q = 0` the only question is `⊥`, and the advice average reduces to a
single value (`adviceEventExp_zero`). -/
theorem adviceEventExp_ge_of_uniformLucky_numeric_zero
    {inst : ThreeLin ι E} {β : ℝ} {ell k : ℕ}
    {C a : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (S : BlockSupport (inst := inst) ell k)
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (Good : Finset (Finset E))
    (hGood : ∀ U ∈ Good, U ∈ legitTuples inst k)
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hell1 : 1 ≤ ell) (hellk : ell ≤ k)
    (hβell : (2 : ℝ) ^ ell * β ≤ 1 / 8)
    (hscale : Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2)
    (hsmall : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ a / 24)
    (hwindow : ∀ U ∈ Good,
      a - (2 : ℝ) ^ (U.card + 0) / 2 ^ (3 * k) ≤
        Probability.avgOn (zoom 0 (⊥ : Submodule F2 (Space ι))
          (inst.varSpace U))
          (fun Q => @ite ℝ
            (blockLucky U (blockSupportFilter (S U) (F U)) C Q)
            (Classical.propDecidable _) (1 : ℝ) 0)) :
    ∀ U ∈ Good, a / 2 ≤
      adviceEventExp inst β 0 U
        (fun Q =>
          (blockLucky U (blockSupportFilter (S U) (F U)) C Q ∧
            Smooth inst β ell k U Q) ∧
            (Q : Submodule F2 (Space ι)) ⊓
              (inst.sideCondition U).H = ⊥) := by
  classical
  intro U hU
  let Q0 : GrVertex 0 (Space ι) := ⟨⊥, by simp⟩
  let Qs := zoom 0 (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)
  have hQeq : ∀ Q : GrVertex 0 (Space ι), Q = Q0 := by
    intro Q
    apply Subtype.ext
    exact (Submodule.finrank_eq_zero.mp Q.2).trans
      (Submodule.finrank_eq_zero.mp Q0.2).symm
  have hcard : U.card = k :=
    card_of_mem_legitTuples (hGood U hU)
  have hQsne : Qs.Nonempty := by
    dsimp [Qs]
    exact zoom_nonempty bot_le (by simp) (by omega)
  have hQscard : (0 : ℝ) < (Qs.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hQsne
  have hwindowU := hwindow U hU
  rw [hcard] at hwindowU
  simp only [Nat.add_zero] at hwindowU
  have havgQ0 :
      Probability.avgOn Qs (fun Q => @ite ℝ
          (blockLucky U (blockSupportFilter (S U) (F U)) C Q)
          (Classical.propDecidable _) (1 : ℝ) 0) =
        if blockLucky U (blockSupportFilter (S U) (F U)) C Q0
        then (1 : ℝ) else 0 := by
    calc
      _ = Probability.avgOn Qs (fun _Q => @ite ℝ
          (blockLucky U (blockSupportFilter (S U) (F U)) C Q0)
          (Classical.propDecidable _) (1 : ℝ) 0) := by
        apply DKKMS.avgOn_congr
        intro Q hQ
        rw [hQeq Q]
      _ = _ := DKKMS.avgOn_const hQsne _
  have hlower : 0 < a - (2 : ℝ) ^ k / 2 ^ (3 * k) := by
    linarith
  have hLucky :
      blockLucky U (blockSupportFilter (S U) (F U)) C Q0 := by
    by_contra hnot
    rw [havgQ0, ite_eq_right hnot] at hwindowU
    linarith
  have hSmoothMass := card_smooth_ge (inst := inst) (ell := ell)
    (q := 0) hβ0 (hGood U hU) (by omega) hell1 hellk hβell
  have hSmoothLeft : 0 <
      (1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) * (Qs.card : ℝ) := by
    nlinarith [hscale, hQscard]
  have hSmoothCard : 0 <
      ((Qs.filter (Smooth inst β ell k U)).card : ℝ) := by
    have hcardle := hSmoothMass
    exact lt_of_lt_of_le hSmoothLeft hcardle
  have hSmoothNonempty :
      (Qs.filter (Smooth inst β ell k U)).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast hSmoothCard
  obtain ⟨Q, hQ⟩ := hSmoothNonempty
  have hSmooth0 : Smooth inst β ell k U Q0 := by
    have hQsmooth := (Finset.mem_filter.1 hQ).2
    simpa [hQeq Q] using hQsmooth
  have hTrans0 :
      (Q0 : Submodule F2 (Space ι)) ⊓ (inst.sideCondition U).H = ⊥ := by
    simp [Q0]
  have hEvent :
      ((blockLucky U (blockSupportFilter (S U) (F U)) C Q0 ∧
          Smooth inst β ell k U Q0) ∧
        (Q0 : Submodule F2 (Space ι)) ⊓
          (inst.sideCondition U).H = ⊥) :=
    ⟨⟨hLucky, hSmooth0⟩, hTrans0⟩
  rw [adviceEventExp_zero (inst := inst) hβ0 hβ1]
  by_cases hP :
      ((blockLucky U (blockSupportFilter (S U) (F U)) C
          (⟨⊥, by simp⟩ : GrVertex 0 (Space ι)) ∧
          Smooth inst β ell k U (⟨⊥, by simp⟩ : GrVertex 0 (Space ι))) ∧
        ((⟨⊥, by simp⟩ : GrVertex 0 (Space ι)) : Submodule F2 (Space ι)) ⊓
          (inst.sideCondition U).H = ⊥)
  · simp [hP]
    linarith
  · exfalso
    apply hP
    have hQ0' : (⟨⊥, by simp⟩ : GrVertex 0 (Space ι)) = Q0 := by
      apply Subtype.ext
      rfl
    simpa [hQ0'] using hEvent.1

/-- For `α > 0` and `0 < C < 1` there are `θ > 0` and `k₀` such that for every `k ≥ k₀` and
`β ∈ [0, 1]` with `√β · k^{1/4} ≤ θ`: `2^ell β ≤ 1/8`, the covering error is at most `C / 2`, and
`kmsAdviceEventFormula α β q k k` (written out) is at least `α / 2`. -/

theorem exists_kms_soundness_numeric_regime
    {α C : ℝ} (hα : 0 < α) (hC0 : 0 < C) (hC1 : C < 1)
    (q ell : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ β : ℝ,
      0 ≤ β → β ≤ 1 →
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
      (2 : ℝ) ^ ell * β ≤ 1 / 8 ∧
      (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) +
          2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
        C / 2 ∧
        α / 2 ≤
        (((α - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
              2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
              (2 : ℝ) ^ q / 2 ^ k) +
            ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
              2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
              (2 : ℝ) ^ q / 2 ^ k) - 1) +
          (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
              2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
              (2 : ℝ) ^ q / 2 ^ k) - 1)) := by
  obtain ⟨θ, hθ, k₀, hnum⟩ :=
    exists_goodEvent_numeric_regime (α := α / 2) (τmin := C)
      (by positivity) hC0 q 0 ell
  obtain ⟨k₁, hk₁⟩ :=
    exists_pow_div_le q (ε := α / 24) (by positivity)
  refine ⟨θ, hθ, max k₀ (max 1 k₁), ?_⟩
  intro k hk β hβ0 hβ1 hscale
  have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hinner : max 1 k₁ ≤ k :=
    le_trans (le_max_right k₀ (max 1 k₁)) hk
  have hk1 : 1 ≤ k := le_trans (le_max_left 1 k₁) hinner
  have hk₁' : k₁ ≤ k := le_trans (le_max_right 1 k₁) hinner
  obtain ⟨houter, _, hfirst, hsecond, _⟩ :=
    hnum k hk₀ β hβ0 hβ1 hscale
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkrpow : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := by
    exact Real.one_le_rpow hkR (by norm_num)
  have hsqrt0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hsqrt1 : Real.sqrt β ≤ 1 := by
    nlinarith [Real.sq_sqrt hβ0]
  have hβsqrt : β ≤ Real.sqrt β := by
    nlinarith [Real.sq_sqrt hβ0]
  have hβθ : β ≤ θ := by
    calc
      β ≤ Real.sqrt β := hβsqrt
      _ ≤ Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) :=
        le_mul_of_one_le_right (Real.sqrt_nonneg β) hkrpow
      _ ≤ θ := hscale
  have hfirst' :
      2 * (θ * 2 ^ (ell + 5)) ≤ ((19 : ℝ) / 100 * C) / 3 := by
    simpa using hfirst
  have hsecond' :
      (2 : ℝ) ^ (ell + 1) / 2 ^ k ≤ ((19 : ℝ) / 100 * C) / 3 := by
    simpa using hsecond
  have hθell : θ * (2 : ℝ) ^ ell ≤ 1 / 8 := by
    have hpow : (2 : ℝ) ^ (ell + 5) = (2 : ℝ) ^ ell * 32 := by
      rw [pow_add]
      norm_num
    rw [hpow] at hfirst'
    nlinarith [hC1]
  have hβell : (2 : ℝ) ^ ell * β ≤ 1 / 8 := by
    have hmul : (2 : ℝ) ^ ell * β ≤ (2 : ℝ) ^ ell * θ :=
      mul_le_mul_of_nonneg_left hβθ (by positivity)
    exact hmul.trans (by simpa [mul_comm] using hθell)
  have hfirstError :
      (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) ≤
        (2 : ℝ) ^ (ell + 1) / 2 ^ k := by
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hrew :
        (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) =
          (2 : ℝ) ^ (ell + 1) / 2 ^ (2 * k) := by
      rw [show k + ell + 1 = (ell + 1) + k by omega,
        show 3 * k = 2 * k + k by omega, pow_add, pow_add]
      field_simp
      rw [← pow_add]
      congr 1
      omega
    rw [hrew]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have herror :
      (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) +
        2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
        C / 2 := by
    have hscaleTerm :
        2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤
          2 * (θ * 2 ^ (ell + 5)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hscale (by positivity)) (by norm_num)
    linarith [hfirstError, hsecond', hfirst', hscaleTerm]
  have hpowd : (2 : ℝ) ^ q / 2 ^ k ≤ α / 24 := by
    exact hk₁ k hk₁'
  have houter' :
      α / 8 ≤
        α / 2 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) -
          2 * ((2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
          6 * (β * Real.sqrt k * 2 ^ (q + 4)) := by
    have hpow : (2 : ℝ) ^ (k + q + 1) =
        2 * (2 : ℝ) ^ (k + q) := by
      rw [pow_succ]
      ring
    rw [hpow] at houter
    convert houter using 1
    all_goals ring
  have hformulaEq :
      (((α - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
            2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
            (2 : ℝ) ^ q / 2 ^ k) +
          ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
            2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
            (2 : ℝ) ^ q / 2 ^ k) - 1) +
        (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
            2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
            (2 : ℝ) ^ q / 2 ^ k) - 1)) =
        (α - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) -
          2 * ((2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
          6 * (β * Real.sqrt k * 2 ^ (q + 4))) -
          3 * ((2 : ℝ) ^ q / 2 ^ k) := by
    ring
  have hformula :
      α / 2 ≤
        (((α - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
              2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
              (2 : ℝ) ^ q / 2 ^ k) +
            ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
              2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
              (2 : ℝ) ^ q / 2 ^ k) - 1) +
          (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
              2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
              (2 : ℝ) ^ q / 2 ^ k) - 1)) := by
    rw [hformulaEq]
    have hd : 3 * ((2 : ℝ) ^ q / 2 ^ k) ≤ α / 8 := by
      nlinarith [hpowd]
    linarith [houter']
  exact ⟨hβell, herror, hformula⟩

/-- The list-decoding dimension: for `C > 0` there is `ell₀` such that every `ell ≥ ell₀`
satisfies `1 ≤ ell`, `q < ell` and `j / 2^(ell - q) ≤ C² / 32`. The paper chooses `ell` after `q`
and `C`. -/

theorem exists_kms_list_decoding_regime
    {C : ℝ} (hC0 : 0 < C) (j q : ℕ) :
    ∃ ell₀ : ℕ, ∀ ell ≥ ell₀,
      1 ≤ ell ∧ q < ell ∧
        (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32 := by
  have hpowj : ∀ n : ℕ, n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          n + 1 ≤ 2 ^ n + 1 := Nat.add_le_add_right ih 1
          _ ≤ 2 ^ n + 2 ^ n := by
            have hpowpos : 0 < (2 : ℕ) ^ n := pow_pos (by omega) _
            omega
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  obtain ⟨m₀, hm₀⟩ :=
    exists_pow_div_le j (ε := C ^ 2 / 32) (by positivity)
  refine ⟨q + max 1 m₀, ?_⟩
  intro ell hell
  have hell1 : 1 ≤ ell := by omega
  have hqell : q < ell := by omega
  have hsub : m₀ ≤ ell - q := by omega
  have hpowj' : (j : ℝ) ≤ (2 : ℝ) ^ j := by
    exact_mod_cast hpowj j
  have hpow : (2 : ℝ) ^ j / 2 ^ (ell - q) ≤ C ^ 2 / 32 :=
    hm₀ (ell - q) hsub
  have hden : (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32 := by
    have hmul :=
      mul_le_mul_of_nonneg_right hpowj' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (ell - q))
    calc
      (j : ℝ) * (1 / 2 ^ (ell - q)) ≤
          (2 : ℝ) ^ j * (1 / 2 ^ (ell - q)) := hmul
      _ = (2 : ℝ) ^ j / 2 ^ (ell - q) := by simp [div_eq_mul_inv]
      _ ≤ C ^ 2 / 32 := hpow
  exact ⟨hell1, hqell, hden⟩

/-- The soundness parameters in the paper's order, once `q`, `C` and `α` are fixed: there is
`ell₀` such that for every `ell ≥ ell₀` the list-decoding conditions of
`exists_kms_list_decoding_regime` hold, and there are a covering scale `θ > 0` and a threshold
`k₀` for which the conditions of `exists_kms_soundness_numeric_regime` hold. -/

theorem exists_kms_soundness_parameter_regime
    {α C : ℝ} (hα : 0 < α) (hC0 : 0 < C) (hC1 : C < 1)
    (j q : ℕ) :
    ∃ ell₀ : ℕ, ∀ ell ≥ ell₀,
      ∃ θ : ℝ, 0 < θ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ β : ℝ,
        0 ≤ β → β ≤ 1 →
        Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
        (1 ≤ ell ∧ q < ell ∧
          (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) ∧
        ((2 : ℝ) ^ ell * β ≤ 1 / 8 ∧
          (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) +
              2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
                2 ^ (ell + 5)) ≤ C / 2 ∧
          α / 2 ≤
            (((α - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) +
                ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1) +
              (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1))) := by
  obtain ⟨ell₀, hell₀⟩ := exists_kms_list_decoding_regime hC0 j q
  refine ⟨ell₀, ?_⟩
  intro ell hell
  obtain ⟨hell1, hqell, hden⟩ := hell₀ ell hell
  obtain ⟨θ, hθ, k₀, hnum⟩ :=
    exists_kms_soundness_numeric_regime hα hC0 hC1 q ell
  refine ⟨θ, hθ, k₀, ?_⟩
  intro k hk β hβ0 hβ1 hscale
  obtain ⟨hβell, herror, hformula⟩ := hnum k hk β hβ0 hβ1 hscale
  exact ⟨⟨hell1, hqell, hden⟩, ⟨hβell, herror, hformula⟩⟩

end OuterPoints
end UniqueGames.KMS
