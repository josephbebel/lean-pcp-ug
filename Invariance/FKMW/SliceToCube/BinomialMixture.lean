import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Slice.Influence.Coordinate
import Slice.Harmonic.CharacterNorm.PLike
import Boolean.Cube.Influence
import Boolean.Cube.Completeness
import Invariance.FKMW.L2Invariance.Diagonalization
import Invariance.FKMW.SimilarSlices.StepC
import Slice.Harmonic.NormComparison
import Invariance.FKMW.L2Invariance.PLike
import Slice.Harmonic.Derivative
import ForMathlib.Algebra.Order.AbsSubConvexComb
import Invariance.FKMW.SimilarSlices.DerivativeBound
open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Probability Slice Boolean

open BigOperators Real Slice.Fourier

variable {n : ℕ}

/-! # Binomial mixtures of slices

The `p`-biased cube is a mixture of slices: `E_{μ_p}[g] = ∑_k Pr[Bin(n,p) = k] · E_{ν_k}[g]`
(`cubeMeanP_eq_sum_binomWeight_sliceAvg`). This file defines the binomial weights `binomWeight`,
the slice average `sliceAvgBool` of a function on the Boolean cube, the embedding `sliceToBool`
of a slice into the cube and the Hamming weight `hammingWeight`, and proves the binomial
identities used in the slice-to-cube comparison: the mean `np`, the falling moment
`E[k(k-1)] = n(n-1)p²`, the variance `np(1-p)`, and the bound `E|k - np| ≤ √(np(1-p))`.
-/

/-! ### Binomial weights, slices and the Boolean cube -/

/-- Binomial probability mass function: Pr[Binomial(n,p) = k] = C(n,k) · p^k · (1-p)^{n-k}. -/
noncomputable def binomWeight (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  Nat.choose n k * p^k * (1 - p)^(n - k)

/-- Binomial weights are nonnegative. -/
lemma binomWeight_nonneg (n : ℕ) (p : ℝ) (hp_pos : 0 ≤ p) (hp_lt_one : p ≤ 1) (k : ℕ) :
    0 ≤ binomWeight n p k := by
  unfold binomWeight
  apply mul_nonneg
  apply mul_nonneg
  · exact Nat.cast_nonneg _
  · exact pow_nonneg hp_pos k
  · exact pow_nonneg (by linarith) (n - k)

/-- Binomial weights sum to 1 (the binomial theorem). -/
lemma binomWeight_sum_eq_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binomWeight n p k = 1 := by
  unfold binomWeight
  -- Binomial theorem: `∑_k C(n,k) p^k (1-p)^(n-k) = (p + (1-p))^n = 1`.
  have h := add_pow p (1 - p) n
  simp only [add_sub_cancel] at h
  rw [one_pow] at h
  calc ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
      = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ) := by
          apply Finset.sum_congr rfl; intro k _; ring
    _ = 1 := h.symm

/-- `binomWeight n p k = 0` for `k > n`, because `C(n,k) = 0`. -/
lemma binomWeight_eq_zero_of_gt (n : ℕ) (p : ℝ) (k : ℕ) (hk : n < k) :
    binomWeight n p k = 0 := by
  unfold binomWeight
  rw [Nat.choose_eq_zero_of_lt hk]
  simp

/-- The average of `g` over the Boolean vectors of Hamming weight `k`, i.e. over the `k`-slice;
it is `0` if `k > n`. -/
noncomputable def sliceAvgBool (n k : ℕ) (g : (Fin n → Bool) → ℝ) : ℝ :=
  if _hk : k ≤ n then
    if _hne : Fintype.card (Slice n k) = 0 then 0
    else avg (fun S : Slice n k => g (fun i => i ∈ S.1))
  else 0

/-- The Boolean vector `x` with `xᵢ = true` iff `i ∈ S`. -/
def sliceToBool {n k : ℕ} (S : Slice n k) : Fin n → Bool :=
  fun i => decide (i ∈ S.1)

/-- `sliceToBool` is injective. -/
lemma sliceToBool_injective (n k : ℕ) :
    Function.Injective (fun S : Slice n k => sliceToBool S) := by
  intro S₁ S₂ h
  ext1
  ext i
  have hi := congr_fun h i
  simp only [sliceToBool] at hi
  exact decide_eq_decide.mp hi

/-- Hamming weight: number of true coordinates in a Bool vector. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i)).card

/-- The set of coordinates where `x` is `true`. -/
def boolSupport {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i)

/-- `sliceToBool S` has Hamming weight `k` for `S` in the `k`-slice. -/
lemma hammingWeight_sliceToBool {n k : ℕ} (S : Slice n k) :
    hammingWeight (sliceToBool S) = k := by
  unfold hammingWeight sliceToBool
  have h : Finset.univ.filter (fun i : Fin n => decide (i ∈ S.1) = true) = S.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  rw [h, S.2]

/-- The number of Boolean vectors of Hamming weight `k` is the size of the `k`-slice. -/
lemma boolVectors_weight_k_eq_slices (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k)).card =
      Fintype.card (Slice n k) := by
  rw [card_slice n k]
  -- The vectors of weight `k` are the images of the `k`-slice under `sliceToBool`.
  have hbij : (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k)) =
      (Finset.univ : Finset (Slice n k)).image sliceToBool := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      let S : Finset (Fin n) := Finset.univ.filter (fun i => x i)
      have hS : S.card = k := by
        unfold hammingWeight at hx
        convert hx
      use ⟨S, hS⟩
      ext i
      simp only [sliceToBool, Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_coe, S]
    · intro ⟨S, hS⟩
      rw [← hS, hammingWeight_sliceToBool]
  rw [hbij, Finset.card_image_of_injective _ (sliceToBool_injective n k)]
  rw [Finset.card_univ, card_slice n k]

/-- The biased cube average is a binomial mixture of slice averages:
`cubeMeanP n p g = ∑_{k ≤ n} binomWeight n p k · sliceAvgBool n k g`. -/
lemma cubeMeanP_eq_sum_binomWeight_sliceAvg (n : ℕ) (p : ℝ)
    (hp_pos : 0 < p) (g : (Fin n → Bool) → ℝ) :
    cubeMeanP n p g = ∑ k ∈ Finset.range (n + 1),
      binomWeight n p k * sliceAvgBool n k g := by
  classical
  unfold cubeMeanP binomWeight sliceAvgBool
  -- Partition the sum by Hamming weight.
  have hpart : ∑ x : Fin n → Bool, g x * ∏ i : Fin n, (if x i then p else (1 - p)) =
      ∑ k ∈ Finset.range (n + 1), ∑ x ∈ Finset.univ.filter (fun x => hammingWeight x = k),
        g x * ∏ i : Fin n, (if x i then p else (1 - p)) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
                 true_and]
      constructor
      · intro _
        use hammingWeight x
        constructor
        · unfold hammingWeight
          have h := Finset.card_filter_le Finset.univ (fun i : Fin n => x i)
          simp only [Finset.card_univ, Fintype.card_fin] at h
          omega
        · rfl
      · intro ⟨_, _, _⟩; trivial
    · intro i _ j _ hij
      simp only [Finset.disjoint_filter]
      intro x _ hxi hxj
      omega
  rw [hpart]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  -- For `|x| = k ≤ n`, the weight is `p^k (1-p)^(n-k)`.
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp hk
  have hweight : ∀ x : Fin n → Bool, hammingWeight x = k →
      ∏ i : Fin n, (if x i then p else (1 - p)) = p ^ k * (1 - p) ^ (n - k) := by
    intro x hx
    unfold hammingWeight at hx
    let S := Finset.univ.filter (fun i : Fin n => x i)
    have hS : S.card = k := hx
    calc ∏ i : Fin n, (if x i then p else (1 - p))
        = (∏ i ∈ S, (if x i then p else (1 - p))) *
          (∏ i ∈ Sᶜ, (if x i then p else (1 - p))) := by
            rw [← Finset.prod_union disjoint_compl_right]
            congr 1
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                       Finset.mem_compl, S]
            tauto
      _ = (∏ _ ∈ S, p) * (∏ _ ∈ Sᶜ, (1 - p)) := by
            congr 1
            · apply Finset.prod_congr rfl
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
              simp only [hi, ↓reduceIte]
            · apply Finset.prod_congr rfl
              intro i hi
              simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
              simp only [hi, Bool.false_eq_true, ↓reduceIte]
      _ = p ^ S.card * (1 - p) ^ Sᶜ.card := by
            simp only [Finset.prod_const, Finset.card_compl]
      _ = p ^ k * (1 - p) ^ (n - k) := by
            rw [hS]
            congr 1
            simp only [Finset.card_compl, Fintype.card_fin, S, hS]
  have hfactor : ∑ x ∈ Finset.univ.filter (fun x => hammingWeight x = k),
      g x * ∏ i : Fin n, (if x i then p else (1 - p)) =
      p ^ k * (1 - p) ^ (n - k) * ∑ x ∈ Finset.univ.filter (fun x => hammingWeight x = k), g x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hweight x hx]
    ring
  rw [hfactor]
  -- Relate the sum over Boolean vectors to the average over the slice.
  by_cases hcard : Fintype.card (Slice n k) = 0
  · simp only [hcard, mul_zero, hk_le, ↓reduceDIte]
    -- If there are no slice elements, there are no Boolean vectors of weight `k` either.
    have hempty : Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k) = ∅ := by
      have h := boolVectors_weight_k_eq_slices n k
      rw [hcard] at h
      rw [Finset.card_eq_zero] at h
      exact h
    simp [hempty]
  · simp only [hk_le, ↓reduceDIte, hcard]
    have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x => hammingWeight x = k), g x =
        ∑ S : Slice n k, g (sliceToBool S) := by
      have himage : (Finset.univ : Finset (Slice n k)).image sliceToBool =
          Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · intro ⟨S, hS⟩
          rw [← hS, hammingWeight_sliceToBool]
        · intro hx
          let S : Finset (Fin n) := Finset.univ.filter (fun i => x i)
          have hS : S.card = k := hx
          use ⟨S, hS⟩
          funext i
          simp only [sliceToBool, Finset.mem_filter, Finset.mem_univ, true_and,
                     Bool.decide_coe, S]
      rw [← himage, Finset.sum_image]
      intro S₁ _ S₂ _ heq
      exact sliceToBool_injective n k heq
    rw [hsum_eq]
    unfold avg
    have hcard_eq : (Fintype.card (Slice n k) : ℝ) = (Nat.choose n k : ℝ) := by
      rw [card_slice n k]
    rw [hcard_eq]
    have hne : (Nat.choose n k : ℝ) ≠ 0 := by
      rw [← hcard_eq]
      exact Nat.cast_ne_zero.mpr hcard
    field_simp
    rfl

/-- The harmonic extension of `f` agrees with `f` at slice indicators. -/
lemma harmonicExtension_sliceIndicator_eq {n r : ℕ} (f : Slice n r → ℝ) (S : Slice n r) :
    harmonicExtension f (sliceIndicator S) = f S :=
  (harmonicExtension_spec f).agree_on_slice S

/-- `harmonicExtensionBool f (sliceToBool S) = f S` for `S` in the `r`-slice. -/
lemma harmonicExtensionBool_sliceToBool_eq {n r : ℕ} (f : Slice n r → ℝ) (S : Slice n r) :
    harmonicExtensionBool f (sliceToBool S) = f S := by
  unfold harmonicExtensionBool boolToReal sliceToBool
  have h : (fun i : Fin n => if decide (i ∈ S.1) = true then (1 : ℝ) else 0) = sliceIndicator S := by
    ext i
    simp only [sliceIndicator, decide_eq_true_eq]
  conv_lhs => rw [h]
  exact harmonicExtension_sliceIndicator_eq f S

/-- For `S` in a `k`-slice (`k` arbitrary), `harmonicExtensionBool f (sliceToBool S)` is the
harmonic extension of `f` at the indicator vector of `S`. -/
lemma harmonicExtensionBool_at_different_slice {n r k : ℕ} (f : Slice n r → ℝ)
    (S : Slice n k) :
    harmonicExtensionBool f (sliceToBool S) =
      harmonicExtension f (fun i => if i ∈ S.1 then 1 else 0) := by
  unfold harmonicExtensionBool boolToReal sliceToBool
  congr 1
  ext i
  simp only [decide_eq_true_eq]

/-- `k · C(n, k) = n · C(n-1, k-1)` for `1 ≤ k ≤ n`. -/
lemma mul_choose_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
  -- From `Nat.add_one_mul_choose_eq` at `n-1`, `k-1`.
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_of_lt (Nat.lt_of_lt_of_le hk hkn))
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  have h := Nat.add_one_mul_choose_eq n' k'
  rw [Nat.add_comm 1 k', Nat.add_comm 1 n']
  linarith [h]

/-- Binomial mean: `∑_{k ≤ n} C(n,k) p^k (1-p)^(n-k) · k = n p`. -/
lemma binomial_mean (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binomWeight n p k * k = n * p := by
  -- Use `k · C(n,k) = n · C(n-1, k-1)`, drop the `k = 0` term and reindex `j = k - 1`.
  unfold binomWeight
  cases n with
  | zero => simp
  | succ m =>
    -- The remaining sum is `(m+1) p · ∑_j C(m,j) p^j (1-p)^(m-j) = (m+1) p`.
    have h := add_pow p (1 - p) m
    simp only [add_sub_cancel] at h
    rw [one_pow] at h
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, pow_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (↑(Nat.choose (m + 1) (k + 1)) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1))) * ↑(k + 1) =
        ↑(m + 1) * p * (↑(Nat.choose m k) * p ^ k * (1 - p) ^ (m - k)) := by
      intro k hk
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hid := mul_choose_eq (m + 1) (k + 1) (Nat.le_add_left 1 k) (Nat.succ_le_succ hk_le)
      simp only [Nat.add_sub_cancel] at hid
      have hpow : p ^ (k + 1) = p * p ^ k := pow_succ' p k
      have hpow2 : (m + 1 : ℕ) - (k + 1) = m - k := by omega
      calc (↑(Nat.choose (m + 1) (k + 1)) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1))) * ↑(k + 1)
          = (↑(Nat.choose (m + 1) (k + 1)) * (↑(k + 1) : ℝ)) * (p * p ^ k) * (1 - p) ^ (m - k) := by
              rw [hpow, hpow2]; ring
        _ = ↑((k + 1) * Nat.choose (m + 1) (k + 1)) * p * p ^ k * (1 - p) ^ (m - k) := by
              rw [Nat.cast_mul]; ring
        _ = ↑((m + 1) * Nat.choose m k) * p * p ^ k * (1 - p) ^ (m - k) := by
              rw [hid]
        _ = ↑(m + 1) * p * (↑(Nat.choose m k) * p ^ k * (1 - p) ^ (m - k)) := by
              rw [Nat.cast_mul]; ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.mul_sum]
    have h' : ∑ k ∈ Finset.range (m + 1), ↑(Nat.choose m k) * p ^ k * (1 - p) ^ (m - k) = 1 := by
      have heq : ∀ k ∈ Finset.range (m + 1),
          ↑(Nat.choose m k) * p ^ k * (1 - p) ^ (m - k) =
          p ^ k * (1 - p) ^ (m - k) * ↑(Nat.choose m k) := by
        intro k _; ring
      rw [Finset.sum_congr rfl heq, ← h]
    rw [h', mul_one]
    ring

/-- `k(k-1) · C(n, k) = n(n-1) · C(n-2, k-2)` for `2 ≤ k ≤ n`, by applying `mul_choose_eq` twice. -/
lemma mul_mul_choose_eq (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    k * (k - 1) * Nat.choose n k = n * (n - 1) * Nat.choose (n - 2) (k - 2) := by
  have h1 : 1 ≤ k := Nat.one_le_of_lt hk
  have h2 : 1 ≤ k - 1 := by omega
  have hkn1 : k - 1 ≤ n - 1 := Nat.sub_le_sub_right hkn 1
  have hid1 := mul_choose_eq n k h1 hkn
  have hid2 := mul_choose_eq (n - 1) (k - 1) h2 hkn1
  calc k * (k - 1) * Nat.choose n k
      = (k - 1) * (k * Nat.choose n k) := by ring
    _ = (k - 1) * (n * Nat.choose (n - 1) (k - 1)) := by rw [hid1]
    _ = n * ((k - 1) * Nat.choose (n - 1) (k - 1)) := by ring
    _ = n * ((n - 1) * Nat.choose (n - 1 - 1) (k - 1 - 1)) := by rw [hid2]
    _ = n * (n - 1) * Nat.choose (n - 2) (k - 2) := by
        have hn : n - 1 - 1 = n - 2 := Nat.sub_sub n 1 1
        have hk' : k - 1 - 1 = k - 2 := Nat.sub_sub k 1 1
        rw [hn, hk']; ring

/-- Binomial falling-factorial moment: `E[k(k-1)] = n(n-1)p²` for `k ~ Bin(n,p)`. -/
lemma binomial_falling_moment (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binomWeight n p k * (k * (k - 1)) = n * (n - 1) * p^2 := by
  -- The `k = 0, 1` terms vanish; use `k(k-1) C(n,k) = n(n-1) C(n-2, k-2)` and reindex.
  unfold binomWeight
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      -- `n = 1`: both terms vanish.
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      ring
    | succ m' =>
      have h := add_pow p (1 - p) m'
      simp only [add_sub_cancel] at h
      rw [one_pow] at h
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, pow_zero,
                 Nat.cast_one, sub_self, zero_add, add_zero]
      have hterm : ∀ k ∈ Finset.range (m' + 1),
          (↑(Nat.choose (m' + 2) (k + 2)) * p ^ (k + 2) * (1 - p) ^ (m' + 2 - (k + 2))) *
            (↑(k + 2) * (↑(k + 2) - 1)) =
          ↑(m' + 2) * (↑(m' + 2) - 1) * p^2 *
            (↑(Nat.choose m' k) * p ^ k * (1 - p) ^ (m' - k)) := by
        intro k hk
        have hk_le : k ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h2_le : 2 ≤ k + 2 := Nat.le_add_left 2 k
        have hkn : k + 2 ≤ m' + 2 := Nat.add_le_add_right hk_le 2
        have hid := mul_mul_choose_eq (m' + 2) (k + 2) h2_le hkn
        simp only [Nat.add_sub_cancel] at hid
        have hpow : p ^ (k + 2) = p^2 * p ^ k := by ring
        have hpow2 : (m' + 2 : ℕ) - (k + 2) = m' - k := by omega
        have hk2sub1 : (k + 2 : ℕ) - 1 = k + 1 := by omega
        have hm2sub1 : (m' + 2 : ℕ) - 1 = m' + 1 := by omega
        have hid' : (↑((k + 2) * (k + 1) * Nat.choose (m' + 2) (k + 2)) : ℝ) =
            ↑((m' + 2) * (m' + 1) * Nat.choose m' k) := by
          have heq : (k + 2) * (k + 1) * Nat.choose (m' + 2) (k + 2) =
              (m' + 2) * (m' + 1) * Nat.choose m' k := by
            simp only [← hk2sub1, ← hm2sub1, hid]
          exact congrArg Nat.cast heq
        have hk_cast : (↑(k + 2) : ℝ) - 1 = ↑(k + 1) := by
          simp only [Nat.cast_add, Nat.cast_one]; ring
        have hm_cast : (↑(m' + 2) : ℝ) - 1 = ↑(m' + 1) := by
          simp only [Nat.cast_add, Nat.cast_one]; ring
        calc (↑(Nat.choose (m' + 2) (k + 2)) * p ^ (k + 2) * (1 - p) ^ (m' + 2 - (k + 2))) *
              (↑(k + 2) * (↑(k + 2) - 1))
            = ↑(Nat.choose (m' + 2) (k + 2)) * (↑(k + 2) * (↑(k + 1) : ℝ)) *
              (p^2 * p ^ k) * (1 - p) ^ (m' - k) := by rw [hpow, hpow2, hk_cast]; ring
          _ = ↑((k + 2) * (k + 1) * Nat.choose (m' + 2) (k + 2)) *
              p^2 * p ^ k * (1 - p) ^ (m' - k) := by
              simp only [Nat.cast_mul]; ring
          _ = ↑((m' + 2) * (m' + 1) * Nat.choose m' k) *
              p^2 * p ^ k * (1 - p) ^ (m' - k) := by rw [hid']
          _ = ↑(m' + 2) * (↑(m' + 2) - 1) * p^2 *
              (↑(Nat.choose m' k) * p ^ k * (1 - p) ^ (m' - k)) := by
              simp only [Nat.cast_mul, hm_cast]; ring
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.mul_sum]
      have h' : ∑ k ∈ Finset.range (m' + 1), ↑(Nat.choose m' k) * p ^ k * (1 - p) ^ (m' - k) = 1 := by
        have heq : ∀ k ∈ Finset.range (m' + 1),
            ↑(Nat.choose m' k) * p ^ k * (1 - p) ^ (m' - k) =
            p ^ k * (1 - p) ^ (m' - k) * ↑(Nat.choose m' k) := by
          intro k _; ring
        rw [Finset.sum_congr rfl heq, ← h]
      rw [h', mul_one]

/-- Binomial variance: `∑_{k ≤ n} C(n,k) p^k (1-p)^(n-k) · (k - np)² = n p (1-p)`. -/
lemma binomial_variance (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binomWeight n p k * ((k : ℝ) - n * p)^2 =
      n * p * (1 - p) := by
  -- `E[(k - np)²] = E[k²] - n²p²` and `E[k²] = E[k(k-1)] + E[k] = n(n-1)p² + np`,
  -- so `E[(k - np)²] = np - np² = np(1-p)`.
  have hmean := binomial_mean n p
  have hfall := binomial_falling_moment n p
  have hsum := binomWeight_sum_eq_one n p
  have hk_sq : ∑ k ∈ Finset.range (n + 1), binomWeight n p k * (k : ℝ)^2 =
      n * (n - 1) * p^2 + n * p := by
    have heq : ∀ k : ℕ, (k : ℝ)^2 = k * (k - 1) + k := by intro k; ring
    calc ∑ k ∈ Finset.range (n + 1), binomWeight n p k * (k : ℝ)^2
        = ∑ k ∈ Finset.range (n + 1), binomWeight n p k * (k * (k - 1) + k) := by
            apply Finset.sum_congr rfl; intro k _; rw [heq]
      _ = ∑ k ∈ Finset.range (n + 1), (binomWeight n p k * (k * (k - 1)) + binomWeight n p k * k) := by
            apply Finset.sum_congr rfl; intro k _; ring
      _ = (∑ k ∈ Finset.range (n + 1), binomWeight n p k * (k * (k - 1))) +
          (∑ k ∈ Finset.range (n + 1), binomWeight n p k * k) := Finset.sum_add_distrib
      _ = n * (n - 1) * p^2 + n * p := by rw [hfall, hmean]
  calc ∑ k ∈ Finset.range (n + 1), binomWeight n p k * ((k : ℝ) - n * p)^2
      = ∑ k ∈ Finset.range (n + 1), binomWeight n p k * (k^2 - 2*k*(n*p) + (n*p)^2) := by
          apply Finset.sum_congr rfl; intro k _; ring_nf
    _ = ∑ k ∈ Finset.range (n + 1), (binomWeight n p k * k^2 - binomWeight n p k * 2*k*(n*p)
          + binomWeight n p k * (n*p)^2) := by
          apply Finset.sum_congr rfl; intro k _; ring
    _ = (∑ k ∈ Finset.range (n + 1), binomWeight n p k * k^2)
        - 2*(n*p) * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * k)
        + (n*p)^2 * (∑ k ∈ Finset.range (n + 1), binomWeight n p k) := by
          have h1 : ∀ k, binomWeight n p k * k^2 - binomWeight n p k * 2*k*(n*p)
              + binomWeight n p k * (n*p)^2 =
              binomWeight n p k * k^2 - 2*(n*p) * (binomWeight n p k * k)
              + (n*p)^2 * binomWeight n p k := by intro k; ring
          rw [Finset.sum_congr rfl (fun k _ => h1 k)]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (n * (n - 1) * p^2 + n * p) - 2*(n*p) * (n * p) + (n*p)^2 * 1 := by
          rw [hk_sq, hmean, hsum]
    _ = n * p * (1 - p) := by ring

/-- `E|k - np| ≤ √(np(1-p))` for `k ~ Bin(n,p)` and `0 < p < 1`, by Cauchy–Schwarz and the
variance `binomial_variance`. -/
lemma binomial_expected_abs_deviation (n : ℕ) (p : ℝ)
    (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(k : ℝ) - n * p| ≤
      Real.sqrt (n * p * (1 - p)) := by
  -- Cauchy–Schwarz: `(∑ w_k |a_k|)² ≤ (∑ w_k) (∑ w_k a_k²)`, with `∑ w_k = 1` and
  -- `∑ w_k a_k² = np(1-p)`.
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hnpq_nonneg : 0 ≤ n * p * (1 - p) := by positivity
  have hvar : ∑ k ∈ Finset.range (n + 1), binomWeight n p k * ((k : ℝ) - n * p)^2 =
      n * p * (1 - p) := binomial_variance n p
  have hsum_one := binomWeight_sum_eq_one n p
  have hCS : (∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(k : ℝ) - n * p|)^2 ≤
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k) *
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * ((k : ℝ) - n * p)^2) := by
    -- `sum_mul_sq_le_sq_mul_sq` with `f_k = √w_k` and `g_k = √w_k |a_k|`.
    have hw_nonneg : ∀ k, 0 ≤ binomWeight n p k :=
      binomWeight_nonneg n p (le_of_lt hp_pos) (le_of_lt hp_lt_one)
    have hlhs : ∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(k : ℝ) - n * p| =
        ∑ k ∈ Finset.range (n + 1), Real.sqrt (binomWeight n p k) *
          (Real.sqrt (binomWeight n p k) * |(k : ℝ) - n * p|) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_assoc]
      congr 1
      exact (Real.mul_self_sqrt (hw_nonneg k)).symm
    rw [hlhs]
    have hrhs1 : ∑ k ∈ Finset.range (n + 1), binomWeight n p k =
        ∑ k ∈ Finset.range (n + 1), (Real.sqrt (binomWeight n p k))^2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Real.sq_sqrt (hw_nonneg k)]
    have hrhs2 : ∑ k ∈ Finset.range (n + 1), binomWeight n p k * ((k : ℝ) - n * p)^2 =
        ∑ k ∈ Finset.range (n + 1), (Real.sqrt (binomWeight n p k) * |(k : ℝ) - n * p|)^2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow, Real.sq_sqrt (hw_nonneg k), sq_abs]
    rw [hrhs1, hrhs2]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hsum_one, one_mul, hvar] at hCS
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), binomWeight n p k * |(k : ℝ) - n * p| := by
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg (binomWeight_nonneg n p (le_of_lt hp_pos) (le_of_lt hp_lt_one) k)
    exact abs_nonneg _
  exact Real.le_sqrt hnonneg hnpq_nonneg |>.mpr hCS


end Invariance.FKMW
