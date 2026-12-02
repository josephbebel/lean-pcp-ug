import Hardness.FourToOne.AppendixA.ColoringPromise
import Hardness.FourToOne.AppendixA.HypergraphEncoder

namespace Hardness.FourToOne

open scoped BigOperators
noncomputable section

namespace AppendixA
open Games TheoremA2Slice Probability RepeatBundledBridge Layered

open Cslib.Complexity UniqueGames.DKKMS Turing.MultiTapeTM in
theorem shapedGameGap_reduces_hypergraphColoring (c u : ℕ) (hc : 2 ≤ c) (hu : 0 < u)
    {ε : ℝ} (hε0 : 0 < ε) (hε : StepSixEpsilonBound c u (2 * c ^ 2) ε)
    {δ : ℝ} (hδ1 : δ < 1) (hδ : δ < ((2 : ℝ) ^ (20 * c) * (u : ℝ))⁻¹) :
    PromiseProblem.PolyTimeReducible bundledGameEncoding.embedding encBits
      (shapedGameGap (fun G => IsTheoremA2Instance G u) δ hδ1)
      (hypergraphColoringGap c hc ε hε0) := by
  refine ⟨HypergraphEncoder.encode c u ∘ BundledGame.encode,
    (HypergraphEncoder.encode_computableInPolyTime c u).comp ?_, ?_, ?_⟩
  · exact (ComputableInPolyTime.id' (encIn := bundledGameEncoding.embedding)).of_enc_eq fun _ => rfl
  · rintro G ⟨hA, hYes⟩
    exact ⟨reducedHypergraph c u G, isTwoColorable_reducedHypergraph c u hA hYes,
      (HypergraphEncoder.encode_eq c u G hA).symm⟩
  · rintro G ⟨hA, hNo⟩
    exact ⟨reducedHypergraph c u G, noCase_reducedHypergraph c u (by omega) hu ε hε hA hNo hδ,
      (HypergraphEncoder.encode_eq c u G hA).symm⟩

/-! ### The parameters `u` and `ε` of Theorem 3.1

Two numeric facts close Theorem 3.1.

* **`u`.**  Theorem A.2's No case gives `val(Ψ) ≤ 2^{-γu}`, while Steps 4-8 need
  `val(Ψ) < (2^{20c}·u)⁻¹`, so `u` must satisfy `2^{20c}·u < 2^{γu}`.

  The paper's `u = ⌈40γ⁻²c⌉` satisfies this; `uOf p c` is used here only because it makes the
  inequality a pure power-of-two count (`two_pow_mul_mul_lt`), which is far cheaper in Lean than
  reasoning about `⌈·⌉` and real logarithms.  It is a convenience, not a correction: with the
  paper's choice `γu = 40c/γ` diverges as `γ → 0` while `log₂ u = log₂(40c/γ²)` grows only
  logarithmically, and in the tightest case `γ → 1` the requirement `20c + log₂(40c) < 40c` holds
  for every `c ≥ 1`.
* **`ε`.**  `ε = exp(-exp(Ac³))` has to satisfy `StepSixEpsilonBound c u (2c²)`, which after the
  erratum recorded at `StepSixEpsilonBound` reads `ε · 5^{u(ℓ-1)} 8^{7^{u(ℓ-1)}} ℓ² ≤ 1/(4c²)`.
  With `u ≤ Kc` and `ℓ = 2c²` the exponent `m = u(ℓ-1)` is at most `2Kc³`, and `A = 6K + 4`
  works; the only transcendental input is `2 ≤ exp 1`. -/

/-- `2^a · p · w < 2^w` at `w = 4a + 4p + 2`.  This is the elementary count behind `uOf`. -/
theorem two_pow_mul_mul_lt (a p : ℕ) :
    2 ^ a * p * (4 * a + 4 * p + 2) < 2 ^ (4 * a + 4 * p + 2) := by
  have hp : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
  have h1 : 2 ^ a * p ≤ 2 ^ (a + p) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ hp
  have h3 : 3 * a + 3 * p < 2 ^ (3 * a + 3 * p) := Nat.lt_two_pow_self
  have hsplit : 2 ^ (3 * a + 3 * p + 2) = 4 * 2 ^ (3 * a + 3 * p) := by
    rw [pow_add]; ring
  have h2 : 4 * a + 4 * p + 2 < 2 ^ (3 * a + 3 * p + 2) := by omega
  have hXpos : 0 < 2 ^ (a + p) := Nat.two_pow_pos _
  calc 2 ^ a * p * (4 * a + 4 * p + 2)
      ≤ 2 ^ (a + p) * (4 * a + 4 * p + 2) := Nat.mul_le_mul_right _ h1
    _ < 2 ^ (a + p) * 2 ^ (3 * a + 3 * p + 2) := Nat.mul_lt_mul_of_pos_left h2 hXpos
    _ = 2 ^ (4 * a + 4 * p + 2) := by rw [← pow_add]; ring_nf

/-- The repetition parameter of Theorem A.2 that Theorem 3.1 uses at `c` colours, where `p` is
any positive integer with `1 ≤ γ·p`. -/
def uOf (p c : ℕ) : ℕ := p * (4 * (20 * c) + 4 * p + 2)

theorem uOf_pos {p : ℕ} (hp : 0 < p) (c : ℕ) : 0 < uOf p c :=
  Nat.mul_pos hp (by omega)

theorem uOf_le (p : ℕ) {c : ℕ} (hc : 0 < c) : uOf p c ≤ p * (4 * p + 82) * c := by
  have h1 : 4 * p ≤ 4 * p * c := Nat.le_mul_of_pos_right _ hc
  have h : 4 * (20 * c) + 4 * p + 2 ≤ (4 * p + 82) * c := by
    have hexp : (4 * p + 82) * c = 4 * p * c + 82 * c := by ring
    omega
  calc uOf p c ≤ p * ((4 * p + 82) * c) := Nat.mul_le_mul_left _ h
    _ = p * (4 * p + 82) * c := by ring

/-- **The Theorem A.2 soundness threshold is below the Steps 4-8 threshold at `u = uOf p c`.**
`2^{-γu} < (2^{20c}·u)⁻¹` whenever `1 ≤ γ·p`. -/
theorem two_rpow_neg_lt_inv {γ : ℝ} {p : ℕ} (hp : 0 < p) (hpγ : 1 ≤ γ * p) (c : ℕ) :
    (2 : ℝ) ^ (-(γ * (uOf p c : ℝ))) < ((2 : ℝ) ^ (20 * c) * (uOf p c : ℝ))⁻¹ := by
  have hupos : 0 < uOf p c := uOf_pos hp c
  have hlhs : (0 : ℝ) < (2 : ℝ) ^ (20 * c) * (uOf p c : ℝ) := by
    have : (0 : ℝ) < (uOf p c : ℝ) := by exact_mod_cast hupos
    positivity
  have hnat : 2 ^ (20 * c) * uOf p c < 2 ^ (4 * (20 * c) + 4 * p + 2) := by
    unfold uOf
    rw [← mul_assoc]
    exact two_pow_mul_mul_lt (20 * c) p
  have hcast : (2 : ℝ) ^ (20 * c) * (uOf p c : ℝ)
      < (2 : ℝ) ^ ((4 * (20 * c) + 4 * p + 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  have hexp : (2 : ℝ) ^ ((4 * (20 * c) + 4 * p + 2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (γ * (uOf p c : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hu : (uOf p c : ℝ) = (p : ℝ) * ((4 * (20 * c) + 4 * p + 2 : ℕ) : ℝ) := by
      unfold uOf; push_cast; ring
    rw [hu, ← mul_assoc]
    have hw : (0 : ℝ) ≤ ((4 * (20 * c) + 4 * p + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact inv_strictAnti₀ hlhs (lt_of_lt_of_le hcast hexp)

/-- The exponent inequality used in `stepSix_nat_bound`. -/
theorem stepSix_exponent_le (c m N : ℕ) (h1 : c ≤ m) (h2 : m ≤ N) :
    10 * c + 3 * m + 3 * N ≤ 16 * N := by omega

/-- `8^k = 2^{3k}`. -/
theorem eight_pow_eq (k : ℕ) : (8 : ℕ) ^ k = 2 ^ (3 * k) := by
  rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul]

/-- `16 · 7^m ≤ 2^{3m+4}`. -/
theorem sixteen_mul_pow_seven_le (m : ℕ) : 16 * 7 ^ m ≤ 2 ^ (3 * m + 4) := by
  have h : (7 : ℕ) ^ m ≤ 8 ^ m := Nat.pow_le_pow_left (by norm_num) m
  calc 16 * 7 ^ m ≤ 16 * 8 ^ m := Nat.mul_le_mul_left _ h
    _ = 2 ^ (3 * m + 4) := by
        rw [eight_pow_eq, pow_add]; ring

/-- **The Step 6 product, bounded by a power of two.**  `16c⁶ · 5^m · 8^{7^m} ≤ 2^{16·7^m}` for
`m = u(2c²-1)`, which is what turns `ε = exp(-exp(Ac³))` into `StepSixEpsilonBound`. -/
theorem stepSix_nat_bound (c u : ℕ) (hc : 0 < c) (hu : 0 < u) :
    16 * c ^ 6 * 5 ^ (u * (2 * c ^ 2 - 1)) * 8 ^ (7 ^ (u * (2 * c ^ 2 - 1)))
      ≤ 2 ^ (16 * 7 ^ (u * (2 * c ^ 2 - 1))) := by
  have hcm : c ≤ u * (2 * c ^ 2 - 1) := by
    have hcc : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
    calc c ≤ 2 * c ^ 2 - 1 := by omega
      _ = 1 * (2 * c ^ 2 - 1) := (one_mul _).symm
      _ ≤ u * (2 * c ^ 2 - 1) := Nat.mul_le_mul_right _ hu
  have hm7 : u * (2 * c ^ 2 - 1) ≤ 7 ^ (u * (2 * c ^ 2 - 1)) :=
    Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
  have h16 : 16 * c ^ 6 ≤ 2 ^ (10 * c) := by
    refine le_trans ?_ (ninetysix_mul_pow_seven_le c)
    have h67 : c ^ 6 ≤ c ^ 7 := Nat.pow_le_pow_right hc (by norm_num)
    calc 16 * c ^ 6 ≤ 96 * c ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 96 * c ^ 7 := Nat.mul_le_mul_left _ h67
  have h5 : (5 : ℕ) ^ (u * (2 * c ^ 2 - 1)) ≤ 2 ^ (3 * (u * (2 * c ^ 2 - 1))) := by
    calc (5 : ℕ) ^ (u * (2 * c ^ 2 - 1)) ≤ 8 ^ (u * (2 * c ^ 2 - 1)) :=
          Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (3 * (u * (2 * c ^ 2 - 1))) := eight_pow_eq _
  have h8 : (8 : ℕ) ^ (7 ^ (u * (2 * c ^ 2 - 1))) = 2 ^ (3 * 7 ^ (u * (2 * c ^ 2 - 1))) :=
    eight_pow_eq _
  calc 16 * c ^ 6 * 5 ^ (u * (2 * c ^ 2 - 1)) * 8 ^ (7 ^ (u * (2 * c ^ 2 - 1)))
      ≤ 2 ^ (10 * c) * 2 ^ (3 * (u * (2 * c ^ 2 - 1)))
          * 2 ^ (3 * 7 ^ (u * (2 * c ^ 2 - 1))) := by
        rw [h8]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h16 h5)
    _ = 2 ^ (10 * c + 3 * (u * (2 * c ^ 2 - 1)) + 3 * 7 ^ (u * (2 * c ^ 2 - 1))) := by
        rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (16 * 7 ^ (u * (2 * c ^ 2 - 1))) :=
        Nat.pow_le_pow_right (by norm_num) (stepSix_exponent_le _ _ _ hcm hm7)

/-- **`ε = exp(-exp(Ac³))` satisfies the Step 6 bound** at `A = 6K + 4`, for any `K` with
`u ≤ K·c`.  This is the choice of `ε` in Theorem 3.1. -/
theorem stepSixEpsilonBound_exp (K c u : ℕ) (hc : 0 < c) (hu : 0 < u) (hK : u ≤ K * c) :
    StepSixEpsilonBound c u (2 * c ^ 2)
      (Real.exp (-Real.exp (((6 * K + 4 : ℕ) : ℝ) * (c : ℝ) ^ 3))) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hpos4 : (0 : ℝ) < 4 * (c : ℝ) ^ 2 := by
    have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    positivity
  -- (i) the exponent bound `3m + 4 ≤ (6K+4)c³`
  have hmK : 3 * (u * (2 * c ^ 2 - 1)) + 4 ≤ (6 * K + 4) * c ^ 3 := by
    have h1 : u * (2 * c ^ 2 - 1) ≤ 2 * K * c ^ 3 := by
      calc u * (2 * c ^ 2 - 1) ≤ u * (2 * c ^ 2) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (K * c) * (2 * c ^ 2) := Nat.mul_le_mul_right _ hK
        _ = 2 * K * c ^ 3 := by ring
    have h2 : 1 ≤ c ^ 3 := Nat.one_le_pow _ _ hc
    nlinarith
  -- (ii) `16 · 7^m ≤ exp((6K+4)c³)`
  have hNexp : ((16 * 7 ^ (u * (2 * c ^ 2 - 1)) : ℕ) : ℝ)
      ≤ Real.exp (((6 * K + 4 : ℕ) : ℝ) * (c : ℝ) ^ 3) := by
    have h1 : ((16 * 7 ^ (u * (2 * c ^ 2 - 1)) : ℕ) : ℝ)
        ≤ ((2 ^ (3 * (u * (2 * c ^ 2 - 1)) + 4) : ℕ) : ℝ) := by
      exact_mod_cast sixteen_mul_pow_seven_le (u * (2 * c ^ 2 - 1))
    have h2 : ((2 ^ (3 * (u * (2 * c ^ 2 - 1)) + 4) : ℕ) : ℝ)
        ≤ Real.exp ((3 * (u * (2 * c ^ 2 - 1)) + 4 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) h2e _
    have h3 : Real.exp ((3 * (u * (2 * c ^ 2 - 1)) + 4 : ℕ) : ℝ)
        ≤ Real.exp (((6 * K + 4 : ℕ) : ℝ) * (c : ℝ) ^ 3) := by
      refine Real.exp_le_exp.2 ?_
      have := hmK
      push_cast
      exact_mod_cast this
    linarith
  -- (iii) the product bound, in the reals
  have hprod : (16 : ℝ) * (c : ℝ) ^ 6 * 5 ^ (u * (2 * c ^ 2 - 1))
        * 8 ^ (7 ^ (u * (2 * c ^ 2 - 1)))
      ≤ Real.exp (Real.exp (((6 * K + 4 : ℕ) : ℝ) * (c : ℝ) ^ 3)) := by
    have h1 : (16 : ℝ) * (c : ℝ) ^ 6 * 5 ^ (u * (2 * c ^ 2 - 1))
          * 8 ^ (7 ^ (u * (2 * c ^ 2 - 1)))
        ≤ (2 : ℝ) ^ (16 * 7 ^ (u * (2 * c ^ 2 - 1))) := by
      have hnat := stepSix_nat_bound c u hc hu
      have hc' : ((16 * c ^ 6 * 5 ^ (u * (2 * c ^ 2 - 1))
          * 8 ^ (7 ^ (u * (2 * c ^ 2 - 1))) : ℕ) : ℝ)
          ≤ ((2 ^ (16 * 7 ^ (u * (2 * c ^ 2 - 1))) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hc'
      exact hc'
    have h2 : (2 : ℝ) ^ (16 * 7 ^ (u * (2 * c ^ 2 - 1)))
        ≤ Real.exp ((16 * 7 ^ (u * (2 * c ^ 2 - 1)) : ℕ) : ℝ) := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) h2e _
    exact le_trans h1 (le_trans h2 (Real.exp_le_exp.2 hNexp))
  -- (iv) rearrange into the shape of `StepSixEpsilonBound`
  unfold StepSixEpsilonBound
  rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) hpos4, one_mul]
  refine le_trans (le_of_eq ?_) hprod
  push_cast
  ring

end AppendixA

open AppendixA Cslib.Complexity Cslib.PCP.Encoded Turing.MultiTapeTM in
/-- The Appendix A reduction from an encoded bounded-degree constraint-graph gap through
Theorem A.2 to the hypergraph-colouring promise. -/
theorem boundedGraphGap_reduces_hypergraphColoring {A C : Type}
    [Fintype A] [Nonempty A] [Finite C] {N : ℕ} (hN : 2 ≤ N)
    (label : A ≃ (Fin N → Bool)) (eval : C → A → A → Bool)
    (encC : C ↪ List Bool) (D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : ℕ) (hc : 2 ≤ c),
      ∃ (ε : ℝ) (hε : 0 < ε), ε < 1 ∧ Real.exp (-Real.exp (K * (c : ℝ) ^ 3)) ≤ ε ∧
        PromiseProblem.PolyTimeReducible (Graph.encoding encC) encBits
          (Hardness.Feige.DinurCNF.boundedGraphGap eval D δ hδ)
          (hypergraphColoringGap c hc ε hε) := by
  obtain ⟨γ, hγ, -, hrepeat⟩ := boundedGraphGap_reduces_theoremA2 hN label eval encC D hδ
  let p : ℕ := ⌈γ⁻¹⌉₊
  have hp : 0 < p := Nat.ceil_pos.2 (by positivity)
  have hpγ : 1 ≤ γ * (p : ℝ) := calc
    1 = γ * γ⁻¹ := (mul_inv_cancel₀ hγ.ne').symm
    _ ≤ γ * (p : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hγ.le
  let M := p * (4 * p + 82)
  refine ⟨((6 * M + 4 : ℕ) : ℝ), by positivity, fun c hc => ?_⟩
  have hc0 : 0 < c := by omega
  let u := uOf p c
  have hu : 0 < u := uOf_pos hp c
  refine ⟨_, Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)),
    le_rfl, (hrepeat u hu).trans ?_⟩
  exact shapedGameGap_reduces_hypergraphColoring c u hc hu (Real.exp_pos _)
    (stepSixEpsilonBound_exp M c u hc0 hu (uOf_le p hc0))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (neg_neg_of_pos (mul_pos hγ (by exact_mod_cast hu))))
    (two_rpow_neg_lt_inv hp hpγ c)

end

end Hardness.FourToOne
