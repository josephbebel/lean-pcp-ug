import PCP.HarshaSudan.PCPClass
import Probability.Events.Product
import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Complexity.Classes.PCP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Length-only coin budgets and padding for Frontier verifiers. -/

namespace PCP.HarshaSudan

/-- `clog₂ (C·n)` is eventually within a `(1 + γ)` factor of `log₂ n`: the ceiling logarithm
overshoots `log₂ (C·n)` by less than one bit, and both the constant `log₂ C` and that bit are
eventually swallowed by `γ · log₂ n`. -/
theorem exists_eventual_clogInputBound (C : ℕ) (hC : 0 < C) (γ : ℝ) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.clog 2 (C * n) : ℝ) ≤ (1 + γ) * PCP.logInputSize n := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set B : ℝ := Real.log C / Real.log 2 + 1 with hB
  -- eventually `B ≤ γ * log₂ n`
  have htend : Filter.Tendsto (fun n : ℕ => PCP.logInputSize n) Filter.atTop Filter.atTop := by
    apply Filter.Tendsto.atTop_div_const hlog2
    apply Filter.Tendsto.comp Real.tendsto_log_atTop
    apply Filter.tendsto_atTop_mono (fun n : ℕ => (by exact_mod_cast Nat.le_max_left n 2 :
      ((n : ℝ)) ≤ ((Nat.max n 2 : ℕ) : ℝ)))
    exact tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (B / γ))
  refine ⟨max 2 N₁, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hlogInput : PCP.logInputSize n = Real.log n / Real.log 2 := by
    unfold PCP.logInputSize
    congr 2
    exact_mod_cast Nat.max_eq_left hn2
  have hlogpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- `clog₂ (C n) ≤ log₂ (C n) + 1 = log₂ n + B`
  have hkey : (Nat.clog 2 (C * n) : ℝ) ≤ Real.log n / Real.log 2 + B := by
    set M : ℕ := Nat.clog 2 (C * n) with hM
    have hCn : 1 < C * n := by nlinarith
    have hlt : 2 ^ (M - 1) < C * n :=
      Nat.pow_pred_clog_lt_self 2 (x := C * n) hCn
    have hltR : (2 : ℝ) ^ (M - 1) < ((C : ℝ) * (n : ℝ)) := by exact_mod_cast hlt
    have hle : Real.log ((2 : ℝ) ^ (M - 1)) ≤ Real.log ((C : ℝ) * (n : ℝ)) :=
      Real.log_le_log (by positivity) hltR.le
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hle
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · rw [hM0]
      have : 0 ≤ Real.log (C : ℝ) / Real.log 2 + 1 := by
        have := Real.log_natCast_nonneg C
        positivity
      push_cast
      simp only [hB]
      positivity
    · have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ M)]
        ring
      rw [hcast] at hle
      have hCdiv : Real.log (C : ℝ) / Real.log 2 * Real.log 2 = Real.log (C : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hlog2)
      rw [hB, div_add' _ _ _ (ne_of_gt hlog2), le_div_iff₀ hlog2]
      nlinarith
  have hBγ : B ≤ γ * PCP.logInputSize n := by
    have hb := hN₁ n hnN₁
    rw [div_le_iff₀ hγ] at hb
    linarith
  rw [hlogInput] at hBγ ⊢
  linarith

end PCP.HarshaSudan

namespace PCP.HarshaSudan.BinaryPolynomial

/-- An event that depends only on the first `r` bits of a tape of length `R ≥ r` has the same
probability under tapes of length `R` as under tapes of length `r`. -/
theorem sourceCoinEvent_take {r R : ℕ} (hle : r≤R) (E : List Bool → Prop) :
    Probability.eventProb (fun tape : RandTape R => E ((List.ofFn tape).take r)) =
      Probability.eventProb (fun tape : RandTape r => E (List.ofFn tape)) := by
  classical
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  let split : RandTape (r+d) ≃ RandTape r × RandTape d :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow (Fin r) (Fin d) Bool)
  have htake (tape : RandTape (r+d)) :
      (List.ofFn tape).take r = List.ofFn (split tape).1 := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_ofFn]
      omega
    · intro i hi hj
      simp only [List.getElem_take,List.getElem_ofFn]
      rfl
  calc
    _ = Probability.eventProb (fun tapes : RandTape r × RandTape d => E (List.ofFn tapes.1)) :=
      Probability.eventProb_equiv split _ _ (fun tape => by rw [htake])
    _ = _ := by
      rw [Probability.eventProb_prod_eq_avg_left]
      dsimp only
      exact Probability.avg_const _
/-- The randomness budget `6 L + ⌈L / k⌉`, with `L = ⌈log₂ (max n 2)⌉`, as a function of the input
length `n`. -/
def sourceLengthCoinBudget (k n : ℕ) : ℕ :=
  let L := Nat.clog 2 (max n 2)
  6*L+(L+k-1)/k

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceLengthCoinBudget_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (sourceLengthCoinBudget k) encUnary encUnary := by
  have hn := ComputableInPolyTime.id' (encIn := Turing.MultiTapeTM.encUnary)
  have hL := binary_clog_two.comp (unary_to_binary.comp (unary_max' hn (const 2)))
  have hextra := (unary_div_const k).comp (unary_sub' (unary_add' hL (const k)) (const 1))
  exact unary_add' (unary_mul' (const 6) hL) hextra

theorem sourceLengthCoinBudget_dominates (k n : ℕ) (hk : 0<k) :
    (6+(1:ℝ)/k)*PCP.logInputSize n ≤ (sourceLengthCoinBudget k n : ℝ) := by
  let L := Nat.clog 2 (max n 2)
  have hceil : L ≤ ((L+k-1)/k)*k := by
    have hd := Nat.div_add_mod (L+k-1) k
    have hr := Nat.mod_lt (L+k-1) hk
    nlinarith only [hd,hr,Nat.sub_add_cancel (by omega : 1≤L+k)]
  have hlog : PCP.logInputSize n ≤ (L : ℝ) := by
    change Real.logb 2 (max n 2 : ℕ) ≤ (Nat.clog 2 (max n 2) : ℝ)
    rw [← Real.natCeil_logb_natCast]
    exact Nat.le_ceil _
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hceilR : (L:ℝ)/(k:ℝ) ≤ ((L+k-1)/k:ℕ) := by
    apply (div_le_iff₀ hkR).mpr
    exact_mod_cast hceil
  dsimp only [sourceLengthCoinBudget]
  push_cast
  change _≤6*(L:ℝ)+((L+k-1)/k:ℕ)
  calc
    (6+(1:ℝ)/k)*PCP.logInputSize n ≤ (6+(1:ℝ)/k)*(L:ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 6*(L:ℝ)+(L:ℝ)/k := by ring
    _ ≤ 6*(L:ℝ)+((L+k-1)/k:ℕ) := add_le_add (le_refl _) hceilR

/-- For every `ε > 0` there is `k > 0` such that `sourceLengthCoinBudget k n ≤ (6 + ε) log n` for
all large `n`. -/
theorem exists_sourceLengthCoinBudget (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (sourceLengthCoinBudget k n : ℝ) ≤ (6+ε)*PCP.logInputSize n := by
  let δ := min ε 1
  have hδ : 0<δ := lt_min hε (by norm_num)
  have hδ1 : δ≤1 := min_le_right _ _
  have hδε : δ≤ε := min_le_left _ _
  let k := ⌈100/δ⌉₊
  have hklarge : 100/δ ≤ (k:ℝ) := Nat.le_ceil _
  have hkR : (0:ℝ)<k := lt_of_lt_of_le (by positivity) hklarge
  have hk : 0<k := by exact_mod_cast hkR
  have hkratio : (1:ℝ)/k ≤ δ/100 := by
    apply (div_le_iff₀ hkR).mpr
    have hh := (div_le_iff₀ hδ).mp hklarge
    nlinarith only [hh]
  let r := sourceLengthCoinBudget k
  refine ⟨k,hk,?_⟩
  obtain ⟨Nclog,hclog⟩ := exists_eventual_clogInputBound 1 (by norm_num) (δ/100) (by positivity)
  refine ⟨max 2 (max (2^k) Nclog),?_⟩
  intro n hn
  let L := Nat.clog 2 (max n 2)
  have hn2 : 2≤n := (le_max_left _ _).trans hn
  have hnPow : 2^k≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnClog : Nclog≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hkL : k≤L := by
    calc
      k = Nat.clog 2 (2^k) := (Nat.clog_pow 2 k (by norm_num)).symm
      _ ≤ L := Nat.clog_mono_right 2 (hnPow.trans (le_max_left n 2))
  have hL : (L:ℝ) ≤ (1+δ/100)*PCP.logInputSize n := by
    simpa only [L,max_eq_left hn2,one_mul] using hclog n hnClog
  have hqNat : ((L+k-1)/k)*k ≤ L+k :=
    (Nat.div_mul_le_self (L+k-1) k).trans (Nat.sub_le _ _)
  have hqReal : (((L+k-1)/k:ℕ):ℝ)*(k:ℝ) ≤ (L:ℝ)+k := by exact_mod_cast hqNat
  have hkLReal : (k:ℝ)≤L := by exact_mod_cast hkL
  have hq : (((L+k-1)/k:ℕ):ℝ) ≤ 2*(L:ℝ)/k :=
    (le_div_iff₀ hkR).mpr (by linarith only [hqReal,hkLReal])
  have hlog : 0≤PCP.logInputSize n := by
    apply div_nonneg
    · exact Real.log_natCast_nonneg _
    · exact (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have hcoef : (6+δ/50)*(1+δ/100)≤6+ε := by
    nlinarith only [hδ.le,hδ1,hδε]
  calc
    (r n:ℝ) = 6*(L:ℝ)+(((L+k-1)/k:ℕ):ℝ) := by
      simp only [r,sourceLengthCoinBudget,L,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    _ ≤ 6*(L:ℝ)+2*(L:ℝ)/k := add_le_add (le_refl _) hq
    _ = (6+2*(1:ℝ)/k)*(L:ℝ) := by ring
    _ ≤ (6+δ/50)*(L:ℝ) :=
      mul_le_mul_of_nonneg_right (by
        calc
          6+2*(1:ℝ)/k = 6+2*((1:ℝ)/k) := by ring
          _ ≤ 6+δ/50 := by linarith only [hkratio]) (by positivity)
    _ ≤ (6+δ/50)*((1+δ/100)*PCP.logInputSize n) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    _ = ((6+δ/50)*(1+δ/100))*PCP.logInputSize n := by ring
    _ ≤ (6+ε)*PCP.logInputSize n := mul_le_mul_of_nonneg_right hcoef hlog

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Pad the verifier's random tape to a polynomial-time budget. -/
theorem frontierPCPVerifier_padCoins
    (V : Cslib.Complexity.PCPVerifier (List Bool)) (r : ℕ → ℕ)
    (hV : V.PolyTime encBits) (hr : ComputableInPolyTime r encUnary encUnary) :
    ∃ W : Cslib.Complexity.PCPVerifier (List Bool),
      W.PolyTime encBits ∧ W.coins = (fun source => r source.length) ∧
      W.queries = (fun p => V.queries (p.1, p.2.take (V.coins p.1))) ∧
      ∀ source proof tape, W.accepts source proof tape =
        V.accepts source proof (tape.take (V.coins source)) := by
  let truncateTape := fun p : List Bool × List Bool => (p.1, p.2.take (V.coins p.1))
  let W : Cslib.Complexity.PCPVerifier (List Bool) :=
    ⟨fun source => r source.length, V.queries ∘ truncateTape, fun p => V.verdict (truncateTape p.1, p.2)⟩
  have hwidth := (length_bits.comp (snd encBits encBits)).binary_min_unary'
    (hV.coins.comp (fst encBits encBits))
  have hprefix : ComputableInPolyTime truncateTape (encPair encBits encBits) (encPair encBits encBits) := by
    have htake := bitsTakeWithInput (snd encBits encBits) hwidth
    apply ((fst encBits encBits).prod htake).of_enc_eq
    intro p
    simp only [Function.comp_def, truncateTape]
    rcases le_total p.2.length (V.coins p.1) with h | h
    · rw [Nat.min_eq_left h, List.take_length, List.take_of_length_le h]
    · rw [Nat.min_eq_right h]
  refine ⟨W, ⟨unary_to_binary.comp (hr.comp length_bits), hV.queries.comp hprefix, ?_⟩,
    rfl,rfl,fun _ _ _ => rfl⟩
  exact hV.verdict.comp ((hprefix.comp (fst (encPair encBits encBits) encBits)).prod
    (snd (encPair encBits encBits) encBits))

end PCP.HarshaSudan.BinaryPolynomial
