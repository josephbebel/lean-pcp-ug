import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Slice.BlockBump.AvgMinTail
open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real

/-!
# Cutoff mixture over slices

An algebraic step of the proof of the invariance theorem on the slice of Filmus, Kindler, Mossel
and Wimmer: the cutoff cube expectation `E_{μ_p}[g(X) * φ(S(X))]` is compared with
`E_{ν_r}[g] * E_{μ_p}[φ(S(X))]`, where `S(X)` depends only on the Hamming weight. Both are
binomial mixtures of slice averages.

The analytic input, a bound on `|E_{ν_k}[g] - E_{ν_r}[g]|`, is taken as a hypothesis `hstep`.
-/

namespace SliceCutoffMixture
open Slice Probability Boolean

variable {n r : ℕ}

lemma sqrt_pos_of_hp {p : ℝ} (hn_pos : 0 < n) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 < Real.sqrt (p * (1 - p) * (n : ℝ)) := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hn_posR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have : 0 < p * (1 - p) * (n : ℝ) := mul_pos (mul_pos hp_pos hp1_pos) hn_posR
  simpa using (Real.sqrt_pos.2 this)

lemma sliceAvgBool_mul_weightFn (n k : ℕ) (g : (Fin n → Bool) → ℝ) (a : ℕ → ℝ) :
    sliceAvgBool n k (fun x => g x * a (hammingWeight x)) = a k * sliceAvgBool n k g := by
  classical
  by_cases hk : k ≤ n
  · have hcard_pos : 0 < Fintype.card (Slice n k) := card_slice_pos hk
    have : Nonempty (Slice n k) := Fintype.card_pos_iff.1 hcard_pos
    have hchoose_ne : Nat.choose n k ≠ 0 := (Nat.choose_pos hk).ne'
    unfold sliceAvgBool
    simp [hk, hchoose_ne]
    -- Pointwise, `hammingWeight` is constant (= k) on the membership Bool vector.
    have hconst :
        (fun S : Slice n k =>
            g (fun i : Fin n => decide (i ∈ S.1)) *
              a (hammingWeight (fun i : Fin n => decide (i ∈ S.1)))) =
          fun S : Slice n k => g (fun i : Fin n => decide (i ∈ S.1)) * a k := by
      funext S
      have : hammingWeight (fun i : Fin n => decide (i ∈ S.1)) = k := by
        exact hammingWeight_sliceToBool (S := S)
      simp [this]
    -- Pull out the constant factor `a k` from the average, using `avg_mul_const` in the direction
    -- `avg (f * c) = avg f * c`.
    have havg_rewrite :
        avg (fun S : Slice n k =>
            g (fun i : Fin n => decide (i ∈ S.1)) *
              a (hammingWeight (fun i : Fin n => decide (i ∈ S.1))))
          =
        avg (fun S : Slice n k =>
            g (fun i : Fin n => decide (i ∈ S.1)) * a k) := by
      simpa using congrArg (fun t => avg t) hconst
    calc
      avg (fun S : Slice n k =>
          g (fun i : Fin n => decide (i ∈ S.1)) *
            a (hammingWeight (fun i : Fin n => decide (i ∈ S.1))))
          =
        avg (fun S : Slice n k =>
            g (fun i : Fin n => decide (i ∈ S.1)) * a k) := havg_rewrite
      _ = avg (fun S : Slice n k => g (fun i : Fin n => decide (i ∈ S.1))) * a k := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (Probability.avg_mul_const (f := fun S : Slice n k =>
                g (fun i : Fin n => decide (i ∈ S.1))) (c := a k)).symm
      _ = a k * avg (fun S : Slice n k => g (fun i : Fin n => decide (i ∈ S.1))) := by
            ring
  · simp [sliceAvgBool, hk]

lemma cubeMeanP_mul_weightFn_eq_sum (n : ℕ) (p : ℝ) (hp_pos : 0 < p)
    (g : (Fin n → Bool) → ℝ) (a : ℕ → ℝ) :
    cubeMeanP n p (fun x => g x * a (hammingWeight x)) =
      ∑ k ∈ Finset.range (n + 1), binomWeight n p k * (a k * sliceAvgBool n k g) := by
  classical
  -- Start from the standard binomial mixture, applied to the function `x ↦ g x * a(|x|)`.
  have hmix :=
    cubeMeanP_eq_sum_binomWeight_sliceAvg (n := n) (p := p) hp_pos
      (g := fun x => g x * a (hammingWeight x))
  -- Rewrite each slice-average term using constancy of `a (hammingWeight x)` on weight-k slices.
  -- (This is true even when the slice is empty, since `sliceAvgBool` returns 0.)
  refine hmix.trans ?_
  refine Finset.sum_congr rfl ?_
  intro k hk
  simp [sliceAvgBool_mul_weightFn]

lemma sliceAvgBool_const (n k : ℕ) (c : ℝ) (hk : k ≤ n) :
    sliceAvgBool n k (fun _ : (Fin n → Bool) => c) = c := by
  classical
  have hcard_pos : 0 < Fintype.card (Slice n k) := card_slice_pos hk
  have hchoose_ne : Nat.choose n k ≠ 0 := (Nat.choose_pos hk).ne'
  have hcard_neR : (Fintype.card (Slice n k) : ℝ) ≠ 0 := by
    simpa [Slice.card] using hchoose_ne
  unfold sliceAvgBool
  -- sliceAvgBool reduces to `avg` on nonempty slices, and `avg` of a constant is the constant.
  simp [hk, hchoose_ne, Probability.avg, Finset.sum_const]

lemma cubeMeanP_weightFn_eq_sum (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (a : ℕ → ℝ) :
    cubeMeanP n p (fun x => a (hammingWeight x)) =
      ∑ k ∈ Finset.range (n + 1), binomWeight n p k * a k := by
  classical
  have h :=
    cubeMeanP_mul_weightFn_eq_sum (n := n) (p := p) (hp_pos := hp_pos)
      (g := fun _ : (Fin n → Bool) => (1 : ℝ)) (a := a)
  -- Rewrite the RHS termwise using `sliceAvgBool ... (fun _ => 1) = 1` for k ≤ n.
  have hs :
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * (a k * sliceAvgBool n k (fun _ => (1 : ℝ))))
        =
      ∑ k ∈ Finset.range (n + 1), binomWeight n p k * a k := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [sliceAvgBool_const (n := n) (k := k) (c := (1 : ℝ)) hk']
  simpa [one_mul, hs] using h

/-- The cutoff-mixture inequality: if `φ ≥ 0` vanishes outside `[-σ, σ]` and
`|E_{ν_r}[g] - E_{ν_k}[g]| ≤ |r - k| · stepConst` for every `k ≤ n`, then
`|E_p[g · φ(S)] - E_{ν_r}[g] · E_p[φ(S)]| ≤ σ · s · stepConst · E_p[φ(S)]`, with
`s = √(p(1-p)n)` and `S = (|x| - r)/s`. -/
theorem abs_cutoff_mixture_sub_le
    (hn_pos : 0 < n) {p : ℝ} (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : (Fin n → Bool) → ℝ)
    (φ : ℝ → ℝ) (σ : ℝ)
    (hφ_nonneg : ∀ t, 0 ≤ φ t)
    (hφ_zero_of_abs_gt : ∀ t, σ < |t| → φ t = 0)
    (stepConst : ℝ) (hstepConst_nonneg : 0 ≤ stepConst)
    (hstep : ∀ k : ℕ, k ≤ n →
      |sliceAvgBool n r g - sliceAvgBool n k g| ≤ |(r : ℝ) - (k : ℝ)| * stepConst) :
    let s : ℝ := Real.sqrt (p * (1 - p) * (n : ℝ))
    let cutoff : ℕ → ℝ := fun k => φ (((k : ℝ) - r) / s)
    |cubeMeanP n p (fun x => g x * cutoff (hammingWeight x)) -
        (sliceAvgBool n r g) * cubeMeanP n p (fun x => cutoff (hammingWeight x))|
      ≤ (σ * s * stepConst) * cubeMeanP n p (fun x => cutoff (hammingWeight x)) := by
  intro s cutoff
  classical
  have _hp : p = (r : ℝ) / n := hp
  have hs_pos : 0 < s := sqrt_pos_of_hp (n := n) (p := p) hn_pos hp_pos hp_lt_one

  -- Expand both cube expectations as binomial mixtures over Hamming weights.
  have hmix_g :
      cubeMeanP n p (fun x => g x * cutoff (hammingWeight x)) =
        ∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g) := by
    simpa [cubeMeanP_mul_weightFn_eq_sum, mul_assoc, mul_left_comm, mul_comm]
      using
        (cubeMeanP_mul_weightFn_eq_sum (n := n) (p := p) (hp_pos := hp_pos) (g := g) (a := cutoff))

  have hmix_cutoff :
      cubeMeanP n p (fun x => cutoff (hammingWeight x)) =
        ∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k := by
    simpa using (cubeMeanP_weightFn_eq_sum (n := n) (p := p) (hp_pos := hp_pos) (a := cutoff))

  -- Nonnegativity of mixture weights and of the cutoff.
  have hw_nonneg : ∀ k : ℕ, 0 ≤ binomWeight n p k :=
    fun k => binomWeight_nonneg n p (le_of_lt hp_pos) (le_of_lt hp_lt_one) k
  have hcut_nonneg : ∀ k : ℕ, 0 ≤ cutoff k := by
    intro k
    simpa [cutoff] using hφ_nonneg (((k : ℝ) - r) / s)

  -- Rewrite the difference as a single binomial mixture.
  set c : ℝ := sliceAvgBool n r g
  have hdiff :
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g))
        - c * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k)
        =
        ∑ k ∈ Finset.range (n + 1),
          (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c) := by
    calc
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g))
          - c * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k)
          =
          (∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g))
            - (∑ k ∈ Finset.range (n + 1), c * (binomWeight n p k * cutoff k)) := by
            simp [Finset.mul_sum]
      _ =
          ∑ k ∈ Finset.range (n + 1),
            (binomWeight n p k * (cutoff k * sliceAvgBool n k g) - c * (binomWeight n p k * cutoff k)) := by
              simp
      _ =
          ∑ k ∈ Finset.range (n + 1),
            (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              ring

  -- Pointwise bound: for each k in the mixture, `cutoff k * |k-r| ≤ cutoff k * (σ*s)`.
  have hcut_mul_abs_sub_le : ∀ k : ℕ, k ∈ Finset.range (n + 1) →
      cutoff k * |(k : ℝ) - r| ≤ cutoff k * (σ * s) := by
    intro k hk
    by_cases hck : cutoff k = 0
    · simp [hck]
    · have habs_le : |((k : ℝ) - r) / s| ≤ σ := by
        -- `cutoff k ≠ 0` forces `|((k-r)/s)| ≤ σ` by the support assumption.
        have : ¬ σ < |((k : ℝ) - r) / s| := by
          intro hlt
          have hzero := hφ_zero_of_abs_gt (((k : ℝ) - r) / s) hlt
          exact hck (by simpa [cutoff] using hzero)
        exact le_of_not_gt this
      have hs_pos' : 0 < s := hs_pos
      have hdist_le : |(k : ℝ) - r| ≤ σ * s := by
        have h' : |(k : ℝ) - r| / s ≤ σ := by
          simpa [abs_div, abs_of_pos hs_pos'] using habs_le
        have hs_ne : s ≠ 0 := hs_pos'.ne'
        have hmul := mul_le_mul_of_nonneg_right h' (le_of_lt hs_pos')
        simpa [div_eq_mul_inv, hs_ne, mul_assoc, mul_left_comm, mul_comm] using hmul
      have hck_nonneg : 0 ≤ cutoff k := hcut_nonneg k
      exact mul_le_mul_of_nonneg_left hdist_le hck_nonneg

  -- Main inequality by expanding into a sum and using triangle inequality termwise.
  have hsum :
      |∑ k ∈ Finset.range (n + 1), (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)|
        ≤
        (σ * s * stepConst) * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k) := by
    have :
        |∑ k ∈ Finset.range (n + 1), (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)|
          ≤
          ∑ k ∈ Finset.range (n + 1), |(binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)| := by
      simpa using
        (Finset.abs_sum_le_sum_abs (s := Finset.range (n + 1))
          (f := fun k => (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)))
    refine le_trans this ?_
    have hterm :
        ∀ k : ℕ, k ∈ Finset.range (n + 1) →
          |(binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)|
            ≤ (σ * s * stepConst) * (binomWeight n p k * cutoff k) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hwk_nonneg : 0 ≤ binomWeight n p k := hw_nonneg k
      have hck_nonneg : 0 ≤ cutoff k := hcut_nonneg k
      have hstep' :
          |sliceAvgBool n k g - c| ≤ |(k : ℝ) - r| * stepConst := by
        have := hstep k hk'
        dsimp [c] at *
        have : |sliceAvgBool n k g - sliceAvgBool n r g|
            ≤ |(r : ℝ) - (k : ℝ)| * stepConst := by
          simpa [abs_sub_comm] using this
        simpa [abs_sub_comm] using this
      have hdist :
          cutoff k * |(k : ℝ) - r| ≤ cutoff k * (σ * s) :=
        hcut_mul_abs_sub_le k hk
      calc
        |(binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)|
            = (binomWeight n p k * cutoff k) * |sliceAvgBool n k g - c| := by
                have hwc_nonneg : 0 ≤ binomWeight n p k * cutoff k := mul_nonneg hwk_nonneg hck_nonneg
                calc
                  |(binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)|
                      = |binomWeight n p k * cutoff k| * |sliceAvgBool n k g - c| := by
                          simp [abs_mul]
                  _ = (binomWeight n p k * cutoff k) * |sliceAvgBool n k g - c| := by
                          simp [abs_of_nonneg hwc_nonneg]
        _ ≤ (binomWeight n p k * cutoff k) * (|(k : ℝ) - r| * stepConst) := by
              gcongr
        _ = (binomWeight n p k) * (cutoff k * |(k : ℝ) - r|) * stepConst := by ring
        _ ≤ (binomWeight n p k) * (cutoff k * (σ * s)) * stepConst := by
              gcongr
        _ = (σ * s * stepConst) * (binomWeight n p k * cutoff k) := by ring
    have :=
      Finset.sum_le_sum (fun k hk => hterm k hk)
    simpa [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using this

  -- Rewrite the original expression using the mixture identities.
  rw [hmix_g, hmix_cutoff]
  dsimp [c] at hdiff
  have :
      |(∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g)) -
            sliceAvgBool n r g * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k)|
        =
        |∑ k ∈ Finset.range (n + 1), (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - sliceAvgBool n r g)| := by
    simp [hdiff]
  calc
    |(∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g)) -
        sliceAvgBool n r g * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k)|
        = |∑ k ∈ Finset.range (n + 1), (binomWeight n p k * cutoff k) *
            (sliceAvgBool n k g - sliceAvgBool n r g)| := this
    _ ≤ (σ * s * stepConst) * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k) := by
          simpa [c] using hsum

/-- The cutoff-mixture inequality of `abs_cutoff_mixture_sub_le`, with the step bound required
only for the slice sizes `k` where the cutoff `φ((k - r)/s)` is nonzero. This matches the paper's
proof: the cutoff vanishes near the endpoints `k = 0, n`, and a step bound for all `k ≤ n` would
force a very large `stepConst`. -/
theorem abs_cutoff_mixture_sub_le_of_hstep_on_support
    (hn_pos : 0 < n) {p : ℝ} (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : (Fin n → Bool) → ℝ)
    (φ : ℝ → ℝ) (σ : ℝ)
    (hφ_nonneg : ∀ t, 0 ≤ φ t)
    (hφ_zero_of_abs_gt : ∀ t, σ < |t| → φ t = 0)
    (stepConst : ℝ) (hstepConst_nonneg : 0 ≤ stepConst) :
    let s : ℝ := Real.sqrt (p * (1 - p) * (n : ℝ))
    let cutoff : ℕ → ℝ := fun k => φ (((k : ℝ) - r) / s)
    (∀ k : ℕ, k ≤ n → cutoff k ≠ 0 →
      |sliceAvgBool n r g - sliceAvgBool n k g| ≤ |(r : ℝ) - (k : ℝ)| * stepConst) →
    |cubeMeanP n p (fun x => g x * cutoff (hammingWeight x)) -
        (sliceAvgBool n r g) * cubeMeanP n p (fun x => cutoff (hammingWeight x))|
      ≤ (σ * s * stepConst) * cubeMeanP n p (fun x => cutoff (hammingWeight x)) := by
  intro s cutoff hstep_support
  classical
  have _hp : p = (r : ℝ) / n := hp
  have hs_pos : 0 < s := sqrt_pos_of_hp (n := n) (p := p) hn_pos hp_pos hp_lt_one

  -- Expand both cube expectations as binomial mixtures over Hamming weights.
  have hmix_g :
      cubeMeanP n p (fun x => g x * cutoff (hammingWeight x)) =
        ∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g) := by
    simpa [cubeMeanP_mul_weightFn_eq_sum, mul_assoc, mul_left_comm, mul_comm]
      using
        (cubeMeanP_mul_weightFn_eq_sum (n := n) (p := p) (hp_pos := hp_pos) (g := g) (a := cutoff))

  have hmix_cutoff :
      cubeMeanP n p (fun x => cutoff (hammingWeight x)) =
        ∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k := by
    simpa using (cubeMeanP_weightFn_eq_sum (n := n) (p := p) (hp_pos := hp_pos) (a := cutoff))

  -- Nonnegativity of mixture weights and of the cutoff.
  have hw_nonneg : ∀ k : ℕ, 0 ≤ binomWeight n p k :=
    fun k => binomWeight_nonneg n p (le_of_lt hp_pos) (le_of_lt hp_lt_one) k
  have hcut_nonneg : ∀ k : ℕ, 0 ≤ cutoff k := by
    intro k
    simpa [cutoff] using hφ_nonneg (((k : ℝ) - r) / s)

  -- Rewrite the difference as a single binomial mixture.
  set c : ℝ := sliceAvgBool n r g
  have hdiff :
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g))
        - c * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k)
        =
        ∑ k ∈ Finset.range (n + 1),
          (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c) := by
    calc
      (∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g))
          - c * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k)
          =
          (∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g))
            - (∑ k ∈ Finset.range (n + 1), c * (binomWeight n p k * cutoff k)) := by
            simp [Finset.mul_sum]
      _ =
          ∑ k ∈ Finset.range (n + 1),
            (binomWeight n p k * (cutoff k * sliceAvgBool n k g) - c * (binomWeight n p k * cutoff k)) := by
              simp
      _ =
          ∑ k ∈ Finset.range (n + 1),
            (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              ring

  -- Pointwise bound: for each k in the mixture, `cutoff k * |k-r| ≤ cutoff k * (σ*s)`.
  have hcut_mul_abs_sub_le : ∀ k : ℕ, k ∈ Finset.range (n + 1) →
      cutoff k * |(k : ℝ) - r| ≤ cutoff k * (σ * s) := by
    intro k hk
    by_cases hck : cutoff k = 0
    · simp [hck]
    · have habs_le : |((k : ℝ) - r) / s| ≤ σ := by
        have : ¬ σ < |((k : ℝ) - r) / s| := by
          intro hlt
          have hzero := hφ_zero_of_abs_gt (((k : ℝ) - r) / s) hlt
          exact hck (by simpa [cutoff] using hzero)
        exact le_of_not_gt this
      have hs_pos' : 0 < s := hs_pos
      have hdist_le : |(k : ℝ) - r| ≤ σ * s := by
        have h' : |(k : ℝ) - r| / s ≤ σ := by
          simpa [abs_div, abs_of_pos hs_pos'] using habs_le
        have hs_ne : s ≠ 0 := hs_pos'.ne'
        have hmul := mul_le_mul_of_nonneg_right h' (le_of_lt hs_pos')
        simpa [div_eq_mul_inv, hs_ne, mul_assoc, mul_left_comm, mul_comm] using hmul
      have hck_nonneg : 0 ≤ cutoff k := hcut_nonneg k
      exact mul_le_mul_of_nonneg_left hdist_le hck_nonneg

  -- Main inequality by expanding into a sum and using triangle inequality termwise.
  have hsum :
      |∑ k ∈ Finset.range (n + 1), (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)|
        ≤
        (σ * s * stepConst) * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k) := by
    have :
        |∑ k ∈ Finset.range (n + 1), (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)|
          ≤
          ∑ k ∈ Finset.range (n + 1), |(binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)| := by
      simpa using
        (Finset.abs_sum_le_sum_abs (s := Finset.range (n + 1))
          (f := fun k => (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)))
    refine le_trans this ?_
    have hterm :
        ∀ k : ℕ, k ∈ Finset.range (n + 1) →
          |(binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)|
            ≤ (σ * s * stepConst) * (binomWeight n p k * cutoff k) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hwk_nonneg : 0 ≤ binomWeight n p k := hw_nonneg k
      have hck_nonneg : 0 ≤ cutoff k := hcut_nonneg k
      by_cases hck0 : cutoff k = 0
      · simp [hck0]
      · have hstep' :
            |sliceAvgBool n k g - c| ≤ |(k : ℝ) - r| * stepConst := by
          have := hstep_support k hk' hck0
          dsimp [c] at *
          have : |sliceAvgBool n k g - sliceAvgBool n r g|
              ≤ |(r : ℝ) - (k : ℝ)| * stepConst := by
            simpa [abs_sub_comm] using this
          simpa [abs_sub_comm] using this
        have hdist :
            cutoff k * |(k : ℝ) - r| ≤ cutoff k * (σ * s) :=
          hcut_mul_abs_sub_le k hk
        calc
          |(binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)|
              = (binomWeight n p k * cutoff k) * |sliceAvgBool n k g - c| := by
                  have hwc_nonneg : 0 ≤ binomWeight n p k * cutoff k :=
                    mul_nonneg hwk_nonneg hck_nonneg
                  calc
                    |(binomWeight n p k * cutoff k) * (sliceAvgBool n k g - c)|
                        = |binomWeight n p k * cutoff k| * |sliceAvgBool n k g - c| := by
                            simp [abs_mul]
                    _ = (binomWeight n p k * cutoff k) * |sliceAvgBool n k g - c| := by
                            simp [abs_of_nonneg hwc_nonneg]
          _ ≤ (binomWeight n p k * cutoff k) * (|(k : ℝ) - r| * stepConst) := by
                gcongr
          _ = (binomWeight n p k) * (cutoff k * |(k : ℝ) - r|) * stepConst := by ring
          _ ≤ (binomWeight n p k) * (cutoff k * (σ * s)) * stepConst := by
                gcongr
          _ = (σ * s * stepConst) * (binomWeight n p k * cutoff k) := by ring
    have := Finset.sum_le_sum (fun k hk => hterm k hk)
    simpa [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using this

  -- Rewrite the original expression using the mixture identities.
  rw [hmix_g, hmix_cutoff]
  dsimp [c] at hdiff
  have :
      |(∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g)) -
            sliceAvgBool n r g * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k)|
        =
        |∑ k ∈ Finset.range (n + 1), (binomWeight n p k * cutoff k) * (sliceAvgBool n k g - sliceAvgBool n r g)| := by
    simp [hdiff]
  calc
    |(∑ k ∈ Finset.range (n + 1), binomWeight n p k * (cutoff k * sliceAvgBool n k g)) -
        sliceAvgBool n r g * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k)|
        = |∑ k ∈ Finset.range (n + 1), (binomWeight n p k * cutoff k) *
            (sliceAvgBool n k g - sliceAvgBool n r g)| := this
    _ ≤ (σ * s * stepConst) * (∑ k ∈ Finset.range (n + 1), binomWeight n p k * cutoff k) := by
          simpa [c] using hsum

/-- If `|a - c*b| ≤ B*b` and `b > 0`, then `|a/b - c| ≤ B`.

This is the division step of the cutoff argument, applied once `E[cutoff] > 0` is known. -/
lemma abs_sub_div_le_of_abs_sub_mul_le {a c b B : ℝ} (hb : 0 < b)
    (h : |a - c * b| ≤ B * b) :
    |a / b - c| ≤ B := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  calc
    |a / b - c|
        = |(a - c * b) / b| := by
            -- `a/b - c = (a - c*b)/b`
            field_simp [hb0]
    _ = |a - c * b| / b := by
            simp [abs_div, abs_of_pos hb]
    _ ≤ (B * b) / b := by
            gcongr
    _ = B := by
            field_simp [hb0]

end SliceCutoffMixture
end Invariance.FKMW
