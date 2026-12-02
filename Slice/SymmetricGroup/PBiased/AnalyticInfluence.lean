import Slice.SymmetricGroup.PBiased.KLLMHybridInduction

/-!
# Exact de-noising and the analytic influence on the symmetric group

Two ingredients of the §6 "direct approach" of Filmus–Kindler–Lifshitz–Minzer,
*Hypercontractivity on the symmetric group*, both affected by entries of
`Slice/SymmetricGroup/ERRATA.md`.

## 1. Exact de-noising (erratum E227)

Theorem 6.9 as printed in the paper is false; the correct `p`-biased fourth-moment bound carries
the noise operator `T_ρ`.  This costs nothing here, because the lift
`symmetricGroupPBiasedLift p a` is exactly homogeneous of degree `k`: every support
`orderedTuplePairSupport S T` has cardinality exactly `k`
(`orderedTuplePairSupport_card`), so every `p`-biased Fourier coefficient supported off
cardinality `k` vanishes (`cubeFourierCoeff_symmetricGroupPBiasedLift_eq_zero_of_card_ne`).

Consequently `T_ρ g = ρ ^ k • g` identically (an equality, not an estimate), and the fourth
moment de-noises exactly:
`‖g‖₄⁴ = (ρ⁻¹) ^ (4 * k) * ‖T_ρ g‖₄⁴`.
At `ρ = ρ₀` an absolute constant this costs `ρ₀ ^ (-4k) = 2 ^ O(k)`, absorbed by the `2 ^ (40 d²)`
of `hypercontractivity_symmetricGroup`.

The noise operator used here is `Boolean.FriedgutApproximation.biasedNoiseOperator`, the same one
as in the one-coordinate replacement step of Keevash–Lifshitz–Long–Minzer (KLLM, arXiv:1906.05568),
formalized in `Slice.SymmetricGroup.PBiased.KLLMEndpoint`.

## 2. The analytic influence, with the corrected normalization (erratum E225)

Definition 6.5 (§6.3) prints

`I_{S,T}[f] = ∑_{r ≥ 0} ∑_{I,J} (r+s)!² · n^{-(r+s)} · a_{S∘I, T∘J}²`

but this normalization makes Theorem 6.8 and Corollary 6.12 false by a factor `n^{|S|}`.  The
intended definition, checked in `Slice/SymmetricGroup/ERRATA.md` against the degree-one dictator,
uses `n^{-r}`:

`I^A_{S,T}[f] = ∑_{r ≥ 0} ∑_{I ∈ ([n]∖S)_r, J ∈ ([n]∖T)_r} (r+s)!² · n^{-r} · a_{S∘I, T∘J}²`,

and that is what `permAnalyticInfluenceLayer` / `permAnalyticInfluence` below encode.  The
lemma `cubeGeneralizedInfluence_symmetricGroupPBiasedLift_gen_inf_upper` is in the *`B`*
normalization `n^{-(r+s)}`; the exact conversion `I^A = n^{|S|} · I^B` is
`n_pow_mul_cubeGeneralizedInfluence_symmetricGroupPBiasedLift_le_permAnalyticInfluenceLayer`.

## 3. The noised fourth-moment bound

The file ends with KLLM Theorem 3.4 in its noised form (`kllm_pBiased_fourth_moment_endpoint`)
and its de-noised consequence for homogeneous functions and for the lift
(`cubeMeanP_pow_four_symmetricGroupPBiasedLift_le`).
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators
open Gaussian
open Slice.MultilinearPoly
open Boolean.FriedgutApproximation Boolean.MultilinearPoly Boolean

noncomputable section

/-! ## Exact homogeneity of the `p`-biased lift -/

/-- A cube function whose `p`-biased Fourier support is concentrated on sets of cardinality `k`.

This is exactly the condition under which `T_ρ` acts as the scalar `ρ ^ k`. -/
def IsCubeHomogeneous {m : ℕ} (p : ℝ) (k : ℕ) (g : (Fin m → Bool) → ℝ) : Prop :=
  ∀ Q : Finset (Fin m), cubeFourierCoeff m p g Q ≠ 0 → Q.card = k

/-- The `p`-biased lift of a degree-`k` coefficient array is exactly
homogeneous of degree `k`: no Fourier coefficient off cardinality `k` is nonzero.

This is the contrapositive of `cubeFourierCoeff_symmetricGroupPBiasedLift_eq_zero_of_card_ne`,
which in turn rests on `orderedTuplePairSupport_card`: the `I_ℓ` are distinct and the `J_ℓ` are
distinct, so `|S(I,J)| = k` on the nose. -/
theorem isCubeHomogeneous_symmetricGroupPBiasedLift {k n : ℕ} (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    IsCubeHomogeneous p k (symmetricGroupPBiasedLift p a) := by
  intro Q hQ
  by_contra hcard
  exact hQ
    (cubeFourierCoeff_symmetricGroupPBiasedLift_eq_zero_of_card_ne p hp0 hp1 a Q hcard)

/-- A homogeneous function of degree `k` has no generalized influence above level `k`:
`m_Q(g) = ∑_{U ⊇ Q} ĝ(U)² = 0` as soon as `|Q| > k`.

This is what makes the sum `∑_Q (3 λ_p ρ⁴)^{|Q|} m_Q(g)²` of the noised fourth-moment bound
finite in the degree, giving the sum `∑_{t ≤ d} (C₀/n)^t` of `Slice/SymmetricGroup/ERRATA.md`. -/
theorem cubeGeneralizedInfluence_eq_zero_of_isCubeHomogeneous
    {m k : ℕ} {p : ℝ} {g : (Fin m → Bool) → ℝ} (hg : IsCubeHomogeneous p k g)
    {Q : Finset (Fin m)} (hQ : k < Q.card) :
    cubeGeneralizedInfluence p g Q = 0 := by
  classical
  unfold cubeGeneralizedInfluence
  refine Finset.sum_eq_zero ?_
  intro U _
  by_cases hsub : Q ⊆ U
  · have hcoeff : cubeFourierCoeff m p g U = 0 := by
      by_contra hne
      have hcard : U.card = k := hg U hne
      have : Q.card ≤ U.card := Finset.card_le_card hsub
      omega
    simp [hsub, hcoeff]
  · simp [hsub]

/-! ## The noise operator acts as an exact scalar on a homogeneous function -/

/-- `T_ρ g = ρ ^ k • g`, an equality, for any `g` whose `p`-biased Fourier support sits on
cardinality `k`.

The noise operator is `Boolean.FriedgutApproximation.biasedNoiseOperator`, as in
`Slice.SymmetricGroup.PBiased.KLLMEndpoint`. -/
theorem biasedNoiseOperator_eq_pow_mul_of_isCubeHomogeneous
    {m k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    {g : (Fin m → Bool) → ℝ} (hg : IsCubeHomogeneous p k g) (x : Fin m → Bool) :
    biasedNoiseOperator m p ρ g x = ρ ^ k * g x := by
  classical
  have hinv := cubeFourierInversion m p hp0 hp1 g x
  simp only [biasedNoiseOperator]
  rw [hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro Q _
  by_cases hQ : cubeFourierCoeff m p g Q = 0
  · simp [hQ]
  · rw [hg Q hQ]
    ring

/-- Function form of `biasedNoiseOperator_eq_pow_mul_of_isCubeHomogeneous`:
`T_ρ g = ρ ^ k • g` as functions. -/
theorem biasedNoiseOperator_eq_smul_of_isCubeHomogeneous
    {m k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    {g : (Fin m → Bool) → ℝ} (hg : IsCubeHomogeneous p k g) :
    biasedNoiseOperator m p ρ g = ρ ^ k • g := by
  funext x
  simpa [Pi.smul_apply, smul_eq_mul] using
    biasedNoiseOperator_eq_pow_mul_of_isCubeHomogeneous hp0 hp1 ρ hg x

/-- The `p`-biased cube mean is homogeneous in the integrand. -/
theorem cubeMeanP_const_mul {m : ℕ} (p c : ℝ) (g : (Fin m → Bool) → ℝ) :
    cubeMeanP m p (fun x => c * g x) = c * cubeMeanP m p g := by
  unfold cubeMeanP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  ring

/-! ## The fourth-moment consequence -/

/-- The fourth moment of `T_ρ g` for a homogeneous `g`: an exact scaling by `ρ ^ (4 * k)`. -/
theorem cubeMeanP_pow_four_biasedNoiseOperator_of_isCubeHomogeneous
    {m k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    {g : (Fin m → Bool) → ℝ} (hg : IsCubeHomogeneous p k g) :
    cubeMeanP m p (fun x => biasedNoiseOperator m p ρ g x ^ (4 : ℕ)) =
      ρ ^ (4 * k) * cubeMeanP m p (fun x => g x ^ (4 : ℕ)) := by
  have hpoint : ∀ x : Fin m → Bool,
      biasedNoiseOperator m p ρ g x ^ (4 : ℕ) = ρ ^ (4 * k) * g x ^ (4 : ℕ) := by
    intro x
    rw [biasedNoiseOperator_eq_pow_mul_of_isCubeHomogeneous hp0 hp1 ρ hg x, mul_pow,
      ← pow_mul, mul_comm k 4]
  calc
    cubeMeanP m p (fun x => biasedNoiseOperator m p ρ g x ^ (4 : ℕ)) =
        cubeMeanP m p (fun x => ρ ^ (4 * k) * g x ^ (4 : ℕ)) := by
      exact congrArg (cubeMeanP m p) (funext hpoint)
    _ = ρ ^ (4 * k) * cubeMeanP m p (fun x => g x ^ (4 : ℕ)) :=
      cubeMeanP_const_mul p (ρ ^ (4 * k)) (fun x => g x ^ (4 : ℕ))

/-- The exact de-noising identity `‖g‖₄⁴ = ρ⁻¹ ^ (4 k) · ‖T_ρ g‖₄⁴`
for a `p`-biased-homogeneous `g` of degree `k` and `ρ ≠ 0`.

This is the correction of erratum E227: the noised fourth-moment bound may be used with no loss
beyond the constant `ρ⁻¹ ^ (4 k) = 2 ^ O(k)`. -/
theorem cubeMeanP_pow_four_eq_inv_pow_mul_biasedNoiseOperator_of_isCubeHomogeneous
    {m k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ρ : ℝ} (hρ : ρ ≠ 0)
    {g : (Fin m → Bool) → ℝ} (hg : IsCubeHomogeneous p k g) :
    cubeMeanP m p (fun x => g x ^ (4 : ℕ)) =
      ρ⁻¹ ^ (4 * k) *
        cubeMeanP m p (fun x => biasedNoiseOperator m p ρ g x ^ (4 : ℕ)) := by
  rw [cubeMeanP_pow_four_biasedNoiseOperator_of_isCubeHomogeneous hp0 hp1 ρ hg]
  have hpow : ρ⁻¹ ^ (4 * k) * ρ ^ (4 * k) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hρ, one_pow]
  calc
    cubeMeanP m p (fun x => g x ^ (4 : ℕ)) =
        (ρ⁻¹ ^ (4 * k) * ρ ^ (4 * k)) * cubeMeanP m p (fun x => g x ^ (4 : ℕ)) := by
      rw [hpow, one_mul]
    _ = ρ⁻¹ ^ (4 * k) * (ρ ^ (4 * k) * cubeMeanP m p (fun x => g x ^ (4 : ℕ))) := by
      ring

/-! ### The de-noising identity, specialized to the lift -/

/-- `T_ρ` acts on the `p`-biased lift as the exact scalar `ρ ^ k`. -/
theorem biasedNoiseOperator_symmetricGroupPBiasedLift
    {k n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) (x : Fin (n * n) → Bool) :
    biasedNoiseOperator (n * n) p ρ (symmetricGroupPBiasedLift p a) x =
      ρ ^ k * symmetricGroupPBiasedLift p a x :=
  biasedNoiseOperator_eq_pow_mul_of_isCubeHomogeneous hp0 hp1 ρ
    (isCubeHomogeneous_symmetricGroupPBiasedLift p hp0 hp1 a) x

/-- The exact de-noising of the fourth moment of the `p`-biased lift. -/
theorem cubeMeanP_pow_four_symmetricGroupPBiasedLift_eq_inv_pow_mul
    {k n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ρ : ℝ} (hρ : ρ ≠ 0)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    cubeMeanP (n * n) p (fun x => symmetricGroupPBiasedLift p a x ^ (4 : ℕ)) =
      ρ⁻¹ ^ (4 * k) *
        cubeMeanP (n * n) p
          (fun x =>
            biasedNoiseOperator (n * n) p ρ (symmetricGroupPBiasedLift p a) x ^ (4 : ℕ)) :=
  cubeMeanP_pow_four_eq_inv_pow_mul_biasedNoiseOperator_of_isCubeHomogeneous hp0 hp1 hρ
    (isCubeHomogeneous_symmetricGroupPBiasedLift p hp0 hp1 a)

/-! ## The analytic influence `I^A_{S,T}` -/

/-- One homogeneous layer of the analytic influence `I^A_{S,T}[f]`, in the corrected
`n^{-r}` normalization of `Slice/SymmetricGroup/ERRATA.md` E225.

With `s = |S| = |T|` and `r = k - s`, this is

`(r+s)!² · n^{-r} · ∑_{I ∈ ([n]∖S)_r, J ∈ ([n]∖T)_r} a_{S∘I, T∘J}²`,

the degree-`k` contribution to `I^A_{S,T}[f]`.  Here `orderedTuplePairRemainder R V` is exactly
the paper's index set `{(I,J) : I ∈ ([n]∖S)_r, J ∈ ([n]∖T)_r}` and
`orderedTuplePairRemainderAppend` is `(I,J) ↦ (S∘I, T∘J)`.

The paper prints `n^{-(r+s)}`; that normalization is off by `n^{|S|}` and makes
Theorem 6.8 and Corollary 6.12 false. -/
def permAnalyticInfluenceLayer {s k n : ℕ} (hsk : s ≤ k)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) (R V : OrderedTuple s n) : ℝ :=
  (Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ (k - s) *
    ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
      (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
          (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2

/-- The analytic influence `I^A_{S,T}[f]` of a graded coefficient family, summed over the
homogeneous layers `k ≤ d`.

Layers of degree `k < s` contribute nothing (there is no way to append an `(k-s)`-tail to an
`s`-prefix), matching the paper's `r ≥ 0`.  Layers of degree `k > n` contribute nothing
either, since `OrderedTuple k n` is empty, which is why truncating the paper's `∑_{r ≥ 0}`
at the degree bound `d` loses nothing for `f ∈ permDegreeLE n d`. -/
def permAnalyticInfluence {s n : ℕ} (d : ℕ)
    (a : ∀ k, OrderedTuple k n → OrderedTuple k n → ℝ) (R V : OrderedTuple s n) : ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    if h : s ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0

/-- `ε`-analytic-globalness (Definition 6.6), in the corrected `n^{-r}` normalization: the
analytic influence `permAnalyticInfluence d a R V` is at most `ε` for every prefix pair `(R, V)` of
every length. -/
def IsAnalyticallyGlobal {n : ℕ} (d : ℕ) (ε : ℝ)
    (a : ∀ k, OrderedTuple k n → OrderedTuple k n → ℝ) : Prop :=
  ∀ s : ℕ, ∀ R V : OrderedTuple s n, permAnalyticInfluence d a R V ≤ ε

theorem permAnalyticInfluenceLayer_nonneg {s k n : ℕ} (hsk : s ≤ k)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) (R V : OrderedTuple s n) :
    0 ≤ permAnalyticInfluenceLayer hsk a R V := by
  unfold permAnalyticInfluenceLayer
  have hsum :
      0 ≤ ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
        (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
            (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 :=
    Finset.sum_nonneg fun IJ _ => sq_nonneg _
  have hcoeff : 0 ≤ (Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ (k - s) := by positivity
  exact mul_nonneg hcoeff hsum

theorem permAnalyticInfluence_nonneg {s n : ℕ} (d : ℕ)
    (a : ∀ k, OrderedTuple k n → OrderedTuple k n → ℝ) (R V : OrderedTuple s n) :
    0 ≤ permAnalyticInfluence d a R V := by
  unfold permAnalyticInfluence
  refine Finset.sum_nonneg ?_
  intro k _
  by_cases h : s ≤ k
  · rw [dite_eq_left h]
    exact permAnalyticInfluenceLayer_nonneg h (a k) R V
  · rw [dite_eq_right h]

/-- **Layer monotonicity: `I_{S,T}[f_k] ≤ I_{S,T}[f]`.**

`permAnalyticInfluenceLayer h (a k) R V` is the analytic influence of the homogeneous degree-`k`
layer `f_k` of `f` (the layer's graded family is `a` at degree `k` and zero elsewhere, so its
analytic influence is this single summand).  Since every layer contributes a nonnegative amount,
the layer's analytic influence is at most that of `f`.  Corollary 6.12 uses this to pass from
globalness of `f` to globalness of each of its homogeneous layers. -/
theorem permAnalyticInfluenceLayer_le_permAnalyticInfluence {s k n : ℕ} (d : ℕ)
    (hsk : s ≤ k) (hkd : k ≤ d)
    (a : ∀ j, OrderedTuple j n → OrderedTuple j n → ℝ) (R V : OrderedTuple s n) :
    permAnalyticInfluenceLayer hsk (a k) R V ≤ permAnalyticInfluence d a R V := by
  classical
  unfold permAnalyticInfluence
  have hmem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)
  have hnonneg : ∀ j ∈ Finset.range (d + 1),
      0 ≤ if h : s ≤ j then permAnalyticInfluenceLayer h (a j) R V else 0 := by
    intro j _
    by_cases h : s ≤ j
    · rw [dite_eq_left h]
      exact permAnalyticInfluenceLayer_nonneg h (a j) R V
    · rw [dite_eq_right h]
  have hsingle := Finset.single_le_sum (f := fun j =>
    if h : s ≤ j then permAnalyticInfluenceLayer h (a j) R V else 0) hnonneg hmem
  simpa [dite_eq_left hsk] using hsingle

/-- Analytic globalness bounds every homogeneous layer. -/
theorem permAnalyticInfluenceLayer_le_of_isAnalyticallyGlobal {s k n : ℕ} {d : ℕ} {ε : ℝ}
    {a : ∀ j, OrderedTuple j n → OrderedTuple j n → ℝ}
    (hglobal : IsAnalyticallyGlobal d ε a) (hsk : s ≤ k) (hkd : k ≤ d)
    (R V : OrderedTuple s n) :
    permAnalyticInfluenceLayer hsk (a k) R V ≤ ε :=
  le_trans (permAnalyticInfluenceLayer_le_permAnalyticInfluence d hsk hkd a R V)
    (hglobal s R V)

/-! ### `I^A = n^{|S|} · I^B`: converting `gen_inf_upper`

`cubeGeneralizedInfluence_symmetricGroupPBiasedLift_gen_inf_upper` is stated in the paper's
printed `B` normalization `n^{-(r+s)}`; `Slice/SymmetricGroup/ERRATA.md` E225 records that the
intended `A` normalization satisfies `I^A = n^{|S|} · I^B`.  This section applies that
conversion to the estimate as stated. -/
theorem n_pow_mul_cubeGeneralizedInfluence_symmetricGroupPBiasedLift_le_permAnalyticInfluenceLayer
    {s k n : ℕ} (hsk : s ≤ k) (hn : 2 ≤ n)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    (n : ℝ) ^ s *
        cubeGeneralizedInfluence (1 / (n : ℝ))
          (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
          (orderedTuplePairSupport R V) ≤
      permAnalyticInfluenceLayer hsk a R V := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by decide) hn
    exact_mod_cast this
  have hbound :=
    cubeGeneralizedInfluence_symmetricGroupPBiasedLift_gen_inf_upper hsk hn a ha R V
  set tail : ℝ :=
    ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
      (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
          (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 with htail
  have hsplit : (n : ℝ) ^ (k - s) * (n : ℝ) ^ s = (n : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hsk]
  have hnpow : (0 : ℝ) < (n : ℝ) ^ (k - s) := pow_pos hnpos _
  have hnpows : (0 : ℝ) < (n : ℝ) ^ s := pow_pos hnpos _
  have hrewrite :
      (n : ℝ) ^ s * ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k * tail) =
        (Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ (k - s) * tail := by
    rw [← hsplit]
    field_simp
  calc
    (n : ℝ) ^ s *
        cubeGeneralizedInfluence (1 / (n : ℝ))
          (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
          (orderedTuplePairSupport R V) ≤
        (n : ℝ) ^ s * ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k * tail) := by
      exact mul_le_mul_of_nonneg_left hbound (le_of_lt hnpows)
    _ = (Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ (k - s) * tail := hrewrite
    _ = permAnalyticInfluenceLayer hsk a R V := rfl

/-! ## KLLM Theorem 3.4: the noised fourth-moment bound

KLLM Theorem 3.4, the `p`-biased fourth-moment bound, follows from the hybrid induction
over the coordinates (KLLM Lemma 3.2), formalized as `kllm_hybrid_induction` in
`Slice.SymmetricGroup.PBiased.KLLMHybridInduction`. That induction is built on the
one-coordinate replacement step `kllm_conditioned_scalar_replacement_moment_bound` (KLLM
Lemma 3.1) of `Slice.SymmetricGroup.PBiased.KLLMEndpoint` and the uniform Bonami inequality
`Boolean.Cube.bonami_tensor_q4`. The statement below is the case `t = 0` of the induction,
`kllm_pBiased_fourth_moment_bound`. -/

/-- **KLLM Theorem 3.4**, in the corrected noised form of `Slice/SymmetricGroup/ERRATA.md` E227:

`‖T_ρ g‖₄⁴ ≤ ∑_S (3 λ_p ρ⁴)^{|S|} · m_S(g)²`,

where `m_S(g) = cubeGeneralizedInfluence p g S` and `λ_p = kllmLambda p`.  The hypothesis
`3 * (2 * ρ) ^ 2 ≤ 1` is the form used here of KLLM's smallness condition on `ρ`. -/
theorem kllm_pBiased_fourth_moment_endpoint {m : ℕ} {p ρ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ : 3 * (2 * ρ) ^ 2 ≤ 1)
    (g : (Fin m → Bool) → ℝ) :
    cubeMeanP m p (fun x => biasedNoiseOperator m p ρ g x ^ (4 : ℕ)) ≤
      ∑ Q : Finset (Fin m),
        (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ Q.card *
          cubeGeneralizedInfluence p g Q ^ 2 :=
  kllm_pBiased_fourth_moment_bound hp0 hp1 hρ g

/-- **The de-noised fourth-moment bound (correction of `Slice/SymmetricGroup/ERRATA.md` E227).**
For `0 < ρ` with `3 (2ρ)² ≤ 1` and `g` homogeneous of degree `k`,
`‖g‖₄⁴ ≤ ρ⁻¹ ^ (4 k) · ∑_Q (3 λ_p ρ⁴)^{|Q|} m_Q(g)²`: the noised bound applies to `g` itself at
the cost of the constant `ρ⁻¹ ^ (4 k)`.

This is the form the §6 argument uses: the paper's un-noised Theorem 6.9 is false at
`p = 1/n`, but the noised bound plus the exact homogeneity of the lift gives the same
conclusion up to `2 ^ O(k)`, which `2 ^ (40 d²)` absorbs. -/
theorem cubeMeanP_pow_four_le_of_isCubeHomogeneous {m k : ℕ} {p ρ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ) (hρ : 3 * (2 * ρ) ^ 2 ≤ 1)
    {g : (Fin m → Bool) → ℝ} (hg : IsCubeHomogeneous p k g) :
    cubeMeanP m p (fun x => g x ^ (4 : ℕ)) ≤
      ρ⁻¹ ^ (4 * k) *
        ∑ Q : Finset (Fin m),
          (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ Q.card *
            cubeGeneralizedInfluence p g Q ^ 2 := by
  have hdenoise :=
    cubeMeanP_pow_four_eq_inv_pow_mul_biasedNoiseOperator_of_isCubeHomogeneous
      hp0 hp1 (ne_of_gt hρ0) hg
  have hendpoint := kllm_pBiased_fourth_moment_endpoint hp0 hp1 hρ g
  have hscale : (0 : ℝ) ≤ ρ⁻¹ ^ (4 * k) := by positivity
  rw [hdenoise]
  exact mul_le_mul_of_nonneg_left hendpoint hscale

/-- `cubeMeanP_pow_four_le_of_isCubeHomogeneous` for the `p`-biased lift
`symmetricGroupPBiasedLift p a` of a degree-`k` coefficient array, which is homogeneous of
degree `k`. -/
theorem cubeMeanP_pow_four_symmetricGroupPBiasedLift_le
    {k n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ)
    (hρ : 3 * (2 * ρ) ^ 2 ≤ 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    cubeMeanP (n * n) p (fun x => symmetricGroupPBiasedLift p a x ^ (4 : ℕ)) ≤
      ρ⁻¹ ^ (4 * k) *
        ∑ Q : Finset (Fin (n * n)),
          (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ Q.card *
            cubeGeneralizedInfluence p (symmetricGroupPBiasedLift p a) Q ^ 2 :=
  cubeMeanP_pow_four_le_of_isCubeHomogeneous hp0 hp1 hρ0 hρ
    (isCubeHomogeneous_symmetricGroupPBiasedLift p hp0 hp1 a)

end
end Slice.SymmetricGroup
