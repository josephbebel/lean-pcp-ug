import Slice.SymmetricGroup.PBiased.KLLMEndpoint

/-!
# KLLM Lemma 3.2: the hybrid induction over the coordinates

Keevash–Lifshitz–Long–Minzer (KLLM, arXiv:1906.05568), §3, prove the `p`-biased fourth-moment
bound (Theorem 3.4) by a replacement argument: the measure on coordinate `t` is switched
from `μ_p` to `μ_{1/2}` one coordinate at a time, the noise parameter `ρ` being replaced by `2ρ`
on the coordinates already switched.

This file formalizes the hybrid family and the induction (Lemma 3.2, `kllm_hybrid_induction`)
built from the one-coordinate replacement step `kllm_head_switch_moment_bound` (KLLM Lemma 3.1)
of `Slice.SymmetricGroup.PBiased.KLLMEndpoint`, and closes it with the uniform Bonami
inequality `Boolean.Cube.bonami_tensor_q4`, giving Theorem 3.4 (`kllm_pBiased_fourth_moment_bound`).

## The hybrid family

At stage `t` the measure `kllmHybridMass p _ _ t n` is uniform on the coordinates
`i < t` and `p`-biased on the coordinates `i ≥ t`, and

`kllmHybridFun p ρ t c = ∑_S (∏_{i ∈ S} (if i < t then 2ρ else ρ)) · c S · χ^t_S`

is the paper's `T^t_{2ρ,ρ} f_t` written directly in terms of the Fourier coefficient family `c`,
which does not depend on `t`.  Thus `t = 0` is `T_ρ f` on `μ_p` and `t = n` is `T_{2ρ} f` on
`μ_{1/2}`, the two ends the paper interpolates between.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators


open Boolean.PBiasedHypercontractivity
open Boolean.PBiasedCubeTensorization
open Boolean.FriedgutApproximation
open Invariance.MOO
open Invariance.MOO
open Gaussian
open Probability Boolean Boolean.MultilinearPoly

noncomputable section

/-! ### Product masses on the Boolean cube -/

/-- The product mass on `Fin n → Bool` with independent coordinate marginals `ν i`. -/
def kllmProductMass {n : ℕ} (ν : Fin n → FiniteProbabilityMass Bool) :
    FiniteProbabilityMass (Fin n → Bool) where
  weight x := ∏ i : Fin n, (ν i).weight (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (ν i).nonneg (x i)
  total := by
    classical
    calc (∑ x : Fin n → Bool, ∏ i : Fin n, (ν i).weight (x i))
        = ∏ i : Fin n, ∑ b : Bool, (ν i).weight b := (Fintype.prod_sum _).symm
      _ = 1 := Finset.prod_eq_one fun i _ => (ν i).total

@[simp] lemma kllmProductMass_weight {n : ℕ} (ν : Fin n → FiniteProbabilityMass Bool)
    (x : Fin n → Bool) :
    (kllmProductMass ν).weight x = ∏ i : Fin n, (ν i).weight (x i) := rfl

/-- The coordinate factorization of a product weight at a distinguished coordinate. -/
lemma kllmProductMass_weight_erase {n : ℕ} (ν : Fin n → FiniteProbabilityMass Bool)
    (i : Fin n) (x : Fin n → Bool) :
    (kllmProductMass ν).weight x =
      (ν i).weight (x i) * ∏ j ∈ Finset.univ.erase i, (ν j).weight (x j) := by
  classical
  rw [kllmProductMass_weight]
  exact (Finset.mul_prod_erase Finset.univ (fun j => (ν j).weight (x j))
    (Finset.mem_univ i)).symm

/-- Swapping the value of a distinguished coordinate with an external bit is an involution. -/
def kllmCoordSwap {n : ℕ} (i : Fin n) :
    Bool × (Fin n → Bool) ≃ Bool × (Fin n → Bool) where
  toFun bz := (bz.2 i, Function.update bz.2 i bz.1)
  invFun bz := (bz.2 i, Function.update bz.2 i bz.1)
  left_inv := by
    rintro ⟨b, z⟩
    simp [Function.update_idem]
  right_inv := by
    rintro ⟨b, z⟩
    simp [Function.update_idem]

/-- **Re-randomizing one coordinate.**  If two product masses agree off the coordinate `i`, then
the `ν`-average of `f` is the `ν'`-average of the function obtained by averaging the `i`-th
coordinate of `f` against the `i`-th marginal of `ν`.

This is the Fubini step behind the paper's "conditioning on all coordinates other than `x_t`". -/
lemma kllmProductMass_resample {n : ℕ} (ν ν' : Fin n → FiniteProbabilityMass Bool)
    (i : Fin n) (hagree : ∀ j : Fin n, j ≠ i → (ν j).weight = (ν' j).weight)
    (f : (Fin n → Bool) → ℝ) :
    (kllmProductMass ν).avg f =
      (kllmProductMass ν').avg
        (fun z => (ν i).avg (fun b => f (Function.update z i b))) := by
  classical
  set wOff : (Fin n → Bool) → ℝ :=
    fun z => ∏ j ∈ Finset.univ.erase i, (ν j).weight (z j) with hwOff
  have hoff' : ∀ z : Fin n → Bool,
      (∏ j ∈ Finset.univ.erase i, (ν' j).weight (z j)) = wOff z := by
    intro z
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [hagree j (Finset.ne_of_mem_erase hj)]
  have hupd : ∀ (z : Fin n → Bool) (b : Bool),
      wOff (Function.update z i b) = wOff z := by
    intro z b
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hswap :
      (∑ bz : Bool × (Fin n → Bool),
          (ν i).weight bz.1 * ((ν' i).weight (bz.2 i) * wOff bz.2) *
            f (Function.update bz.2 i bz.1)) =
        ∑ bz : Bool × (Fin n → Bool),
          (ν i).weight (bz.2 i) * ((ν' i).weight bz.1 * wOff bz.2) * f bz.2 := by
    refine Fintype.sum_equiv (kllmCoordSwap i) _ _ ?_
    rintro ⟨b, z⟩
    show (ν i).weight b * ((ν' i).weight (z i) * wOff z) * f (Function.update z i b) =
      (ν i).weight ((Function.update z i b) i) *
        ((ν' i).weight (z i) * wOff (Function.update z i b)) * f (Function.update z i b)
    rw [Function.update_self, hupd]
  have hright :
      (kllmProductMass ν').avg
          (fun z => (ν i).avg (fun b => f (Function.update z i b))) =
        ∑ bz : Bool × (Fin n → Bool),
          (ν i).weight bz.1 * ((ν' i).weight (bz.2 i) * wOff bz.2) *
            f (Function.update bz.2 i bz.1) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    unfold FiniteProbabilityMass.avg
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [kllmProductMass_weight_erase ν' i z, hoff', Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b _
    ring
  have hleft :
      (∑ bz : Bool × (Fin n → Bool),
          (ν i).weight (bz.2 i) * ((ν' i).weight bz.1 * wOff bz.2) * f bz.2) =
        (kllmProductMass ν).avg f := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ b : Bool,
        (∑ z : Fin n → Bool,
            (ν i).weight (z i) * ((ν' i).weight b * wOff z) * f z) =
          (ν' i).weight b * (kllmProductMass ν).avg f := by
      intro b
      unfold FiniteProbabilityMass.avg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro z _
      rw [kllmProductMass_weight_erase ν i z]
      ring
    calc (∑ b : Bool, ∑ z : Fin n → Bool,
            (ν i).weight (z i) * ((ν' i).weight b * wOff z) * f z)
        = ∑ b : Bool, (ν' i).weight b * (kllmProductMass ν).avg f :=
          Finset.sum_congr rfl fun b _ => hinner b
      _ = (∑ b : Bool, (ν' i).weight b) * (kllmProductMass ν).avg f := by
          rw [Finset.sum_mul]
      _ = (kllmProductMass ν).avg f := by rw [(ν' i).total, one_mul]
  rw [hright, hswap, hleft]

/-! ### The hybrid mass, characters and noise weights -/

/-- The marginal of the stage-`t` hybrid mass at coordinate `i`: uniform once the coordinate has
been switched, `p`-biased before that. -/
def kllmHybridCoordMass (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) {n : ℕ}
    (i : Fin n) : FiniteProbabilityMass Bool :=
  if (i : ℕ) < t then uniformBoolMass else pBiasedBoolMass p hp0 hp1

/-- The stage-`t` hybrid product mass: `μ_{1/2}` on `[t]` and `μ_p` off `[t]`. -/
def kllmHybridMass (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t n : ℕ) :
    FiniteProbabilityMass (Fin n → Bool) :=
  kllmProductMass (fun i : Fin n => kllmHybridCoordMass p hp0 hp1 t i)

/-- The stage-`t` one-coordinate character: the Rademacher sign once the coordinate has been
switched, the normalized centered `p`-biased coordinate before that. -/
def kllmHybridCoordChar (p : ℝ) (t : ℕ) {n : ℕ} (i : Fin n) (b : Bool) : ℝ :=
  if (i : ℕ) < t then Cube.sgn b else pBiasedNormalizedCenteredBool p b

/-- The paper's mixed character `χ^t_S`. -/
def kllmHybridChar (p : ℝ) (t : ℕ) {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, kllmHybridCoordChar p t i (x i)

/-- The multiplier of `T^t_{2ρ,ρ}` on the frequency `S`. -/
def kllmHybridNoiseWeight (ρ : ℝ) (t : ℕ) {n : ℕ} (S : Finset (Fin n)) : ℝ :=
  ∏ i ∈ S, (if (i : ℕ) < t then 2 * ρ else ρ)

/-- The paper's `T^t_{2ρ,ρ} f_t`, as a function of the stage-independent coefficient family. -/
def kllmHybridFun (p ρ : ℝ) (t : ℕ) {n : ℕ} (c : Finset (Fin n) → ℝ) :
    (Fin n → Bool) → ℝ :=
  fun x => ∑ S : Finset (Fin n),
    kllmHybridNoiseWeight ρ t S * c S * kllmHybridChar p t S x

/-- The coefficient family of the Fourier derivative `D_S f`, indexed by the tail `T \ S`. -/
def kllmCoeffDerivative {n : ℕ} (S : Finset (Fin n)) (c : Finset (Fin n) → ℝ) :
    Finset (Fin n) → ℝ :=
  fun U => if Disjoint S U then c (S ∪ U) else 0

/-- The part of the hybrid expansion that does not involve the coordinate `i`. -/
def kllmHybridFunOff (p ρ : ℝ) (t : ℕ) {n : ℕ} (i : Fin n) (c : Finset (Fin n) → ℝ) :
    (Fin n → Bool) → ℝ :=
  fun x => ∑ S ∈ (Finset.univ.erase i).powerset,
    kllmHybridNoiseWeight ρ t S * c S * kllmHybridChar p t S x

/-! ### Elementary splitting lemmas -/

lemma kllm_notMem_of_mem_powerset_erase {n : ℕ} {i : Fin n} {S : Finset (Fin n)}
    (hS : S ∈ (Finset.univ.erase i).powerset) : i ∉ S := by
  intro h
  have hmem := Finset.mem_powerset.mp hS h
  simp at hmem

/-- Splitting a sum over all frequency sets according to membership of a fixed coordinate. -/
lemma kllm_sum_erase_split {n : ℕ} (i : Fin n) (F : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n), F S =
      (∑ S ∈ (Finset.univ.erase i).powerset, F S) +
        ∑ S ∈ (Finset.univ.erase i).powerset, F (insert i S) := by
  classical
  have huniv : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  have hi : i ∉ Finset.univ.erase i := by simp
  calc ∑ S : Finset (Fin n), F S
      = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, F S := by
        rw [Finset.powerset_univ]
    _ = ∑ S ∈ (insert i (Finset.univ.erase i)).powerset, F S := by rw [← huniv]
    _ = (∑ S ∈ (Finset.univ.erase i).powerset, F S) +
          ∑ S ∈ (Finset.univ.erase i).powerset, F (insert i S) :=
        Finset.sum_powerset_insert hi F

lemma kllmHybridChar_insert {p : ℝ} {t n : ℕ} {i : Fin n} {S : Finset (Fin n)}
    (hS : i ∉ S) (x : Fin n → Bool) :
    kllmHybridChar p t (insert i S) x =
      kllmHybridCoordChar p t i (x i) * kllmHybridChar p t S x := by
  unfold kllmHybridChar
  rw [Finset.prod_insert hS]

lemma kllmHybridNoiseWeight_insert {ρ : ℝ} {t n : ℕ} {i : Fin n} {S : Finset (Fin n)}
    (hS : i ∉ S) :
    kllmHybridNoiseWeight ρ t (insert i S) =
      (if (i : ℕ) < t then 2 * ρ else ρ) * kllmHybridNoiseWeight ρ t S := by
  unfold kllmHybridNoiseWeight
  rw [Finset.prod_insert hS]

/-- The hybrid expansion splits at the coordinate `i` into an `i`-free part and the `i`-part. -/
lemma kllmHybridFun_split {p ρ : ℝ} {t n : ℕ} (i : Fin n) (c : Finset (Fin n) → ℝ)
    (x : Fin n → Bool) :
    kllmHybridFun p ρ t c x =
      kllmHybridFunOff p ρ t i c x +
        (if (i : ℕ) < t then 2 * ρ else ρ) * kllmHybridCoordChar p t i (x i) *
          kllmHybridFunOff p ρ t i (fun S => c (insert i S)) x := by
  classical
  unfold kllmHybridFun
  rw [kllm_sum_erase_split i]
  congr 1
  unfold kllmHybridFunOff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hiS : i ∉ S := kllm_notMem_of_mem_powerset_erase hS
  rw [kllmHybridNoiseWeight_insert hiS, kllmHybridChar_insert hiS]
  ring

/-- The singleton derivative is exactly the `i`-part of the expansion. -/
lemma kllmHybridFun_singleton_derivative {p ρ : ℝ} {t n : ℕ} (i : Fin n)
    (c : Finset (Fin n) → ℝ) :
    kllmHybridFun p ρ t (kllmCoeffDerivative {i} c) =
      kllmHybridFunOff p ρ t i (fun S => c (insert i S)) := by
  classical
  funext x
  unfold kllmHybridFun
  rw [kllm_sum_erase_split i]
  have hsecond : ∀ S ∈ (Finset.univ.erase i).powerset,
      kllmHybridNoiseWeight ρ t (insert i S) *
          kllmCoeffDerivative {i} c (insert i S) *
          kllmHybridChar p t (insert i S) x = 0 := by
    intro S _
    simp [kllmCoeffDerivative]
  rw [Finset.sum_eq_zero hsecond, add_zero]
  unfold kllmHybridFunOff
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hiS : i ∉ S := kllm_notMem_of_mem_powerset_erase hS
  have hval : kllmCoeffDerivative {i} c S = c (insert i S) := by
    simp [kllmCoeffDerivative, Finset.disjoint_singleton_left, hiS]
  rw [hval]

/-- The `i`-free part does not see the coordinate `i`. -/
lemma kllmHybridFunOff_update {p ρ : ℝ} {t n : ℕ} (i : Fin n) (c : Finset (Fin n) → ℝ)
    (x : Fin n → Bool) (b : Bool) :
    kllmHybridFunOff p ρ t i c (Function.update x i b) =
      kllmHybridFunOff p ρ t i c x := by
  classical
  unfold kllmHybridFunOff
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hiS : i ∉ S := kllm_notMem_of_mem_powerset_erase hS
  have hchar : kllmHybridChar p t S (Function.update x i b) = kllmHybridChar p t S x := by
    unfold kllmHybridChar
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hji : j ≠ i := fun h => hiS (h ▸ hj)
    rw [Function.update_of_ne hji]
  rw [hchar]

/-- Off the switched coordinate, stages `t` and `t + 1` agree. -/
lemma kllmHybridFunOff_stage_succ {p ρ : ℝ} {t n : ℕ} {i : Fin n} (hi : (i : ℕ) = t)
    (c : Finset (Fin n) → ℝ) :
    kllmHybridFunOff p ρ (t + 1) i c = kllmHybridFunOff p ρ t i c := by
  classical
  funext x
  unfold kllmHybridFunOff
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hiS : i ∉ S := kllm_notMem_of_mem_powerset_erase hS
  have hne : ∀ j ∈ S, (j : ℕ) ≠ t := by
    intro j hj hval
    exact hiS ((Fin.ext (hval.trans hi.symm) : j = i) ▸ hj)
  have hweight : kllmHybridNoiseWeight ρ (t + 1) S = kllmHybridNoiseWeight ρ t S := by
    unfold kllmHybridNoiseWeight
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hjt := hne j hj
    by_cases hlt : (j : ℕ) < t
    · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
    · have hlt' : ¬ (j : ℕ) < t + 1 := by omega
      rw [ite_eq_right hlt', ite_eq_right hlt]
  have hchar : kllmHybridChar p (t + 1) S x = kllmHybridChar p t S x := by
    unfold kllmHybridChar kllmHybridCoordChar
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hjt := hne j hj
    by_cases hlt : (j : ℕ) < t
    · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
    · have hlt' : ¬ (j : ℕ) < t + 1 := by omega
      rw [ite_eq_right hlt', ite_eq_right hlt]
  rw [hweight, hchar]

/-! ### The one-coordinate moments feeding KLLM Lemma 3.1 -/

lemma kllm_avg_const_mul {Ω : Type*} [Fintype Ω] (mass : FiniteProbabilityMass Ω) (a : ℝ)
    (f : Ω → ℝ) : mass.avg (fun ω => a * f ω) = a * mass.avg f := by
  unfold FiniteProbabilityMass.avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ω _
  ring

/-- The fourth moment of the normalized centered `p`-biased coordinate is `λ_p`. -/
lemma kllm_pBiasedNormalizedCenteredBool_fourthMoment {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (pBiasedBoolMass p hp0.le hp1.le).avg
        (fun b => pBiasedNormalizedCenteredBool p b ^ (4 : ℕ)) = kllmLambda p := by
  rw [pBiasedBoolMass_avg]
  simp [pBiasedNormalizedCenteredBool, pBiasedCenteredBool]
  unfold kllmLambda
  have hprod : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hsqrt : Real.sqrt (p * (1 - p)) ≠ 0 := Real.sqrt_ne_zero'.mpr hprod
  have hsq : Real.sqrt (p * (1 - p)) ^ (2 : ℕ) = p * (1 - p) := Real.sq_sqrt hprod.le
  have hfour : Real.sqrt (p * (1 - p)) ^ (4 : ℕ) = (p * (1 - p)) ^ (2 : ℕ) := by
    rw [show Real.sqrt (p * (1 - p)) ^ (4 : ℕ) =
      (Real.sqrt (p * (1 - p)) ^ (2 : ℕ)) ^ (2 : ℕ) by ring, hsq]
  field_simp [hsqrt, ne_of_gt hp0, ne_of_gt (sub_pos.mpr hp1)]
  rw [hfour]
  ring

lemma kllm_uniform_sgn_mean : uniformBoolMass.avg Cube.sgn = 0 := by
  rw [uniformBoolMass_avg]
  norm_num

lemma kllm_uniform_sgn_secondMoment : uniformBoolMass.secondMoment Cube.sgn = 1 := by
  unfold FiniteProbabilityMass.secondMoment
  rw [uniformBoolMass_avg]
  norm_num

lemma kllm_uniform_sgn_thirdMoment :
    uniformBoolMass.avg (fun b => Cube.sgn b ^ (3 : ℕ)) = 0 := by
  rw [uniformBoolMass_avg]
  norm_num

lemma kllm_uniform_sgn_fourthMoment :
    uniformBoolMass.avg (fun b => Cube.sgn b ^ (4 : ℕ)) = 1 := by
  rw [uniformBoolMass_avg]
  norm_num

/-! ### Identifying the hybrid marginals -/

lemma kllmHybridCoordMass_succ_of_ne {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t n : ℕ}
    {i j : Fin n} (hi : (i : ℕ) = t) (hj : j ≠ i) :
    kllmHybridCoordMass p hp0 hp1 t j = kllmHybridCoordMass p hp0 hp1 (t + 1) j := by
  have hne : (j : ℕ) ≠ t := by
    intro h
    exact hj (Fin.ext (h.trans hi.symm))
  unfold kllmHybridCoordMass
  by_cases hlt : (j : ℕ) < t
  · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
  · have hlt' : ¬ (j : ℕ) < t + 1 := by omega
    rw [ite_eq_right hlt, ite_eq_right hlt']

lemma kllmHybridCoordMass_eq_pBiased {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t n : ℕ}
    {i : Fin n} (hi : (i : ℕ) = t) :
    kllmHybridCoordMass p hp0 hp1 t i = pBiasedBoolMass p hp0 hp1 := by
  unfold kllmHybridCoordMass
  rw [ite_eq_right (by omega : ¬ (i : ℕ) < t)]

lemma kllmHybridCoordMass_eq_uniform {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t n : ℕ}
    {i : Fin n} (hi : (i : ℕ) = t) :
    kllmHybridCoordMass p hp0 hp1 (t + 1) i = uniformBoolMass := by
  unfold kllmHybridCoordMass
  rw [ite_eq_left (by omega : (i : ℕ) < t + 1)]

/-- Re-randomizing the coordinate about to be switched: the stage-`t` average is the stage-`(t+1)`
average of the `p`-biased conditional average. -/
lemma kllmHybridMass_resample {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℕ} {i : Fin n}
    (hi : (i : ℕ) = t) (f : (Fin n → Bool) → ℝ) :
    (kllmHybridMass p hp0 hp1 t n).avg f =
      (kllmHybridMass p hp0 hp1 (t + 1) n).avg
        (fun z => (pBiasedBoolMass p hp0 hp1).avg (fun b => f (Function.update z i b))) := by
  have hagree : ∀ j : Fin n, j ≠ i →
      (kllmHybridCoordMass p hp0 hp1 t j).weight =
        (kllmHybridCoordMass p hp0 hp1 (t + 1) j).weight := by
    intro j hj
    rw [kllmHybridCoordMass_succ_of_ne hp0 hp1 hi hj]
  have h := kllmProductMass_resample (fun j : Fin n => kllmHybridCoordMass p hp0 hp1 t j)
    (fun j : Fin n => kllmHybridCoordMass p hp0 hp1 (t + 1) j) i hagree f
  rw [kllmHybridCoordMass_eq_pBiased hp0 hp1 hi] at h
  exact h

/-- Re-randomizing an already-switched coordinate against its own uniform marginal. -/
lemma kllmHybridMass_resample_uniform {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℕ}
    {i : Fin n} (hi : (i : ℕ) = t) (f : (Fin n → Bool) → ℝ) :
    (kllmHybridMass p hp0 hp1 (t + 1) n).avg f =
      (kllmHybridMass p hp0 hp1 (t + 1) n).avg
        (fun z => uniformBoolMass.avg (fun b => f (Function.update z i b))) := by
  have h := kllmProductMass_resample
    (fun j : Fin n => kllmHybridCoordMass p hp0 hp1 (t + 1) j)
    (fun j : Fin n => kllmHybridCoordMass p hp0 hp1 (t + 1) j) i (fun _ _ => rfl) f
  rw [kllmHybridCoordMass_eq_uniform hp0 hp1 hi] at h
  exact h

/-! ### The hybrid form of KLLM Lemma 3.1 -/

lemma kllmHybridCoordChar_of_not_lt {p : ℝ} {t n : ℕ} {i : Fin n} (h : ¬ (i : ℕ) < t)
    (b : Bool) : kllmHybridCoordChar p t i b = pBiasedNormalizedCenteredBool p b := by
  unfold kllmHybridCoordChar
  rw [ite_eq_right h]

lemma kllmHybridCoordChar_of_lt {p : ℝ} {t n : ℕ} {i : Fin n} (h : (i : ℕ) < t) (b : Bool) :
    kllmHybridCoordChar p t i b = Cube.sgn b := by
  unfold kllmHybridCoordChar
  rw [ite_eq_left h]

/-- The stage-`t` hybrid function, with the coordinate `t` resampled: the paper's
`T^{t-1}_{2ρ,ρ} f_{t-1} = ρ χ^p_t d + e`. -/
lemma kllmHybridFun_update_p {p ρ : ℝ} {t n : ℕ} {i : Fin n} (hi : (i : ℕ) = t)
    (c : Finset (Fin n) → ℝ) (z : Fin n → Bool) (b : Bool) :
    kllmHybridFun p ρ t c (Function.update z i b) =
      ρ * kllmHybridFunOff p ρ (t + 1) i (fun S => c (insert i S)) z *
          pBiasedNormalizedCenteredBool p b +
        kllmHybridFunOff p ρ (t + 1) i c z := by
  have h1 : ¬ ((i : ℕ) < t) := by omega
  rw [kllmHybridFun_split i c, ite_eq_right h1, Function.update_self,
    kllmHybridCoordChar_of_not_lt h1, kllmHybridFunOff_update, kllmHybridFunOff_update,
    ← kllmHybridFunOff_stage_succ hi c,
    ← kllmHybridFunOff_stage_succ hi (fun S => c (insert i S))]
  ring

/-- The stage-`(t+1)` hybrid function, with the coordinate `t` resampled: the paper's
`T^t_{2ρ,ρ} f_t = 2ρ χ^{1/2}_t d + e`, with the *same* `d` and `e`. -/
lemma kllmHybridFun_update_u {p ρ : ℝ} {t n : ℕ} {i : Fin n} (hi : (i : ℕ) = t)
    (c : Finset (Fin n) → ℝ) (z : Fin n → Bool) (b : Bool) :
    kllmHybridFun p ρ (t + 1) c (Function.update z i b) =
      2 * ρ * kllmHybridFunOff p ρ (t + 1) i (fun S => c (insert i S)) z * Cube.sgn b +
        kllmHybridFunOff p ρ (t + 1) i c z := by
  have h1 : (i : ℕ) < t + 1 := by omega
  rw [kllmHybridFun_split i c, ite_eq_left h1, Function.update_self,
    kllmHybridCoordChar_of_lt h1, kllmHybridFunOff_update, kllmHybridFunOff_update]
  ring

/-- **KLLM Lemma 3.1 in hybrid form.**  Switching the coordinate `t` from `μ_p` to `μ_{1/2}`
costs at most `3 λ_p ρ⁴` times the fourth moment of the corresponding derivative. -/
theorem kllm_hybrid_step {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} {i : Fin n}
    (hi : (i : ℕ) = t) (c : Finset (Fin n) → ℝ) :
    (kllmHybridMass p hp0.le hp1.le t n).avg
        (fun x => kllmHybridFun p ρ t c x ^ (4 : ℕ)) ≤
      (kllmHybridMass p hp0.le hp1.le (t + 1) n).avg
          (fun x => kllmHybridFun p ρ (t + 1) c x ^ (4 : ℕ)) +
        3 * kllmLambda p * ρ ^ (4 : ℕ) *
          (kllmHybridMass p hp0.le hp1.le (t + 1) n).avg
            (fun x => kllmHybridFun p ρ (t + 1) (kllmCoeffDerivative {i} c) x ^ (4 : ℕ)) := by
  classical
  have hderiv : kllmHybridFun p ρ (t + 1) (kllmCoeffDerivative {i} c) =
      kllmHybridFunOff p ρ (t + 1) i (fun S => c (insert i S)) :=
    kllmHybridFun_singleton_derivative i c
  rw [kllmHybridMass_resample hp0.le hp1.le hi (fun x => kllmHybridFun p ρ t c x ^ (4 : ℕ))]
  simp only [kllmHybridFun_update_p hi]
  refine le_trans (kllm_conditioned_scalar_replacement_moment_bound
      (massR := kllmHybridMass p hp0.le hp1.le (t + 1) n)
      (massP := pBiasedBoolMass p hp0.le hp1.le)
      (massQ := uniformBoolMass)
      (χp := pBiasedNormalizedCenteredBool p) (χu := Cube.sgn)
      (lam := kllmLambda p) (ρ := ρ)
      (pBiasedNormalizedCenteredBool_mean p hp0 hp1)
      (pBiasedNormalizedCenteredBool_secondMoment p hp0 hp1)
      (kllm_pBiasedNormalizedCenteredBool_fourthMoment hp0 hp1)
      kllm_uniform_sgn_mean kllm_uniform_sgn_secondMoment
      kllm_uniform_sgn_thirdMoment kllm_uniform_sgn_fourthMoment
      (kllmHybridFunOff p ρ (t + 1) i (fun S => c (insert i S)))
      (kllmHybridFunOff p ρ (t + 1) i c)) ?_
  rw [FiniteProbabilityMass.avg_add]
  have h1 :
      (kllmHybridMass p hp0.le hp1.le (t + 1) n).avg
          (fun x => kllmHybridFun p ρ (t + 1) c x ^ (4 : ℕ)) =
        (kllmHybridMass p hp0.le hp1.le (t + 1) n).avg (fun z =>
          uniformBoolMass.avg (fun b =>
            (2 * ρ * kllmHybridFunOff p ρ (t + 1) i (fun S => c (insert i S)) z * Cube.sgn b +
              kllmHybridFunOff p ρ (t + 1) i c z) ^ (4 : ℕ))) := by
    rw [kllmHybridMass_resample_uniform hp0.le hp1.le hi]
    simp only [kllmHybridFun_update_u hi]
  have h2 :
      3 * kllmLambda p * ρ ^ (4 : ℕ) *
          (kllmHybridMass p hp0.le hp1.le (t + 1) n).avg
            (fun x => kllmHybridFun p ρ (t + 1) (kllmCoeffDerivative {i} c) x ^ (4 : ℕ)) =
        (kllmHybridMass p hp0.le hp1.le (t + 1) n).avg (fun z =>
          3 * kllmLambda p *
            (ρ * kllmHybridFunOff p ρ (t + 1) i (fun S => c (insert i S)) z) ^ (4 : ℕ)) := by
    rw [hderiv, ← kllm_avg_const_mul]
    refine congrArg _ (funext fun z => ?_)
    ring
  rw [h1, h2]

/-! ### Index sets for the induction -/

/-- The paper's index set `[n] \ [t]` of coordinates not yet switched. -/
def kllmTailSet (t n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => t ≤ (j : ℕ))

lemma kllmTailSet_zero (n : ℕ) : kllmTailSet 0 n = Finset.univ := by
  unfold kllmTailSet
  simp

lemma kllmTailSet_eq_empty {t n : ℕ} (ht : n ≤ t) : kllmTailSet t n = ∅ := by
  unfold kllmTailSet
  refine Finset.filter_eq_empty_iff.mpr ?_
  intro j _
  have := j.isLt
  omega

lemma kllmTailSet_notMem_succ {t n : ℕ} {i : Fin n} (hi : (i : ℕ) = t) :
    i ∉ kllmTailSet (t + 1) n := by
  unfold kllmTailSet
  simp [hi]

lemma kllmTailSet_insert {t n : ℕ} {i : Fin n} (hi : (i : ℕ) = t) :
    insert i (kllmTailSet (t + 1) n) = kllmTailSet t n := by
  ext j
  simp only [kllmTailSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | h)
    · omega
    · omega
  · intro h
    by_cases hj : (j : ℕ) = t
    · exact Or.inl (Fin.ext (hj.trans hi.symm))
    · exact Or.inr (by omega)

/-- Splitting a weighted powerset sum over `R ∪ {i}` (with `i ∉ R`) according to whether `i`
belongs to the set, as when the next coordinate is switched. -/
lemma kllm_weighted_powerset_insert_base {n : ℕ} {i : Fin n} {R : Finset (Fin n)}
    (hiR : i ∉ R) (a : ℝ) (A : Finset (Fin n) → ℝ) :
    (∑ S ∈ R.powerset, a ^ S.card * A S) +
        a * (∑ S ∈ R.powerset, a ^ S.card * A (insert i S)) =
      ∑ S ∈ (insert i R).powerset, a ^ S.card * A S := by
  classical
  rw [Finset.sum_powerset_insert hiR]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hiS : i ∉ S := fun h => hiR (Finset.mem_powerset.mp hS h)
  rw [Finset.card_insert_of_notMem hiS, pow_succ]
  ring

lemma kllmCoeffDerivative_empty {n : ℕ} (c : Finset (Fin n) → ℝ) :
    kllmCoeffDerivative ∅ c = c := by
  funext U
  simp [kllmCoeffDerivative]

/-- `D_S (D_i f) = D_{S ∪ {i}} f`. -/
lemma kllmCoeffDerivative_insert {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (hiS : i ∉ S)
    (c : Finset (Fin n) → ℝ) :
    kllmCoeffDerivative S (kllmCoeffDerivative {i} c) = kllmCoeffDerivative (insert i S) c := by
  classical
  funext U
  simp only [kllmCoeffDerivative]
  by_cases h1 : Disjoint S U
  · by_cases h2 : i ∈ U
    · have hL : ¬ Disjoint ({i} : Finset (Fin n)) (S ∪ U) := by
        rw [Finset.disjoint_singleton_left]
        simp [h2]
      have hR : ¬ Disjoint (insert i S) U := by
        rw [Finset.disjoint_insert_left]
        simp [h2]
      rw [ite_eq_left h1, ite_eq_right hL, ite_eq_right hR]
    · have hL : Disjoint ({i} : Finset (Fin n)) (S ∪ U) := by
        rw [Finset.disjoint_singleton_left]
        simp [hiS, h2]
      have hR : Disjoint (insert i S) U := by
        rw [Finset.disjoint_insert_left]
        exact ⟨h2, h1⟩
      have hset : ({i} : Finset (Fin n)) ∪ (S ∪ U) = insert i S ∪ U := by
        rw [← Finset.union_assoc, Finset.singleton_union]
      rw [ite_eq_left h1, ite_eq_left hL, ite_eq_left hR, hset]
  · have hR : ¬ Disjoint (insert i S) U := fun h =>
      h1 (Finset.disjoint_of_subset_left (Finset.subset_insert i S) h)
    rw [ite_eq_right h1, ite_eq_right hR]

/-! ### The degenerate stages -/

lemma kllmHybridCoordMass_stage_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t n : ℕ} (ht : n ≤ t)
    (i : Fin n) : kllmHybridCoordMass p hp0 hp1 t i = kllmHybridCoordMass p hp0 hp1 n i := by
  unfold kllmHybridCoordMass
  rw [ite_eq_left (lt_of_lt_of_le i.isLt ht), ite_eq_left i.isLt]

lemma kllmHybridMass_stage_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t n : ℕ} (ht : n ≤ t) :
    kllmHybridMass p hp0 hp1 t n = kllmHybridMass p hp0 hp1 n n := by
  unfold kllmHybridMass
  exact congrArg kllmProductMass
    (funext fun i => kllmHybridCoordMass_stage_ge hp0 hp1 ht i)

lemma kllmHybridFun_stage_ge {p ρ : ℝ} {t n : ℕ} (ht : n ≤ t) (c : Finset (Fin n) → ℝ) :
    kllmHybridFun p ρ t c = kllmHybridFun p ρ n c := by
  funext x
  unfold kllmHybridFun
  refine Finset.sum_congr rfl ?_
  intro S _
  have hw : kllmHybridNoiseWeight ρ t S = kllmHybridNoiseWeight ρ n S := by
    unfold kllmHybridNoiseWeight
    refine Finset.prod_congr rfl ?_
    intro j _
    rw [ite_eq_left (lt_of_lt_of_le j.isLt ht), ite_eq_left j.isLt]
  have hc : kllmHybridChar p t S x = kllmHybridChar p n S x := by
    unfold kllmHybridChar kllmHybridCoordChar
    refine Finset.prod_congr rfl ?_
    intro j _
    rw [ite_eq_left (lt_of_lt_of_le j.isLt ht), ite_eq_left j.isLt]
  rw [hw, hc]

/-- Past the last coordinate the hybrid claim degenerates to an identity. -/
lemma kllm_hybrid_stage_ge {n : ℕ} {p ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℕ} (ht : n ≤ t)
    (c : Finset (Fin n) → ℝ) :
    (kllmHybridMass p hp0 hp1 t n).avg (fun x => kllmHybridFun p ρ t c x ^ (4 : ℕ)) =
      ∑ S ∈ (kllmTailSet t n).powerset,
        (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ S.card *
          (kllmHybridMass p hp0 hp1 n n).avg
            (fun x => kllmHybridFun p ρ n (kllmCoeffDerivative S c) x ^ (4 : ℕ)) := by
  rw [kllmTailSet_eq_empty ht, Finset.powerset_empty, Finset.sum_singleton,
    Finset.card_empty, pow_zero, one_mul, kllmCoeffDerivative_empty,
    kllmHybridMass_stage_ge hp0 hp1 ht, kllmHybridFun_stage_ge ht]

/-! ### KLLM Lemma 3.2 -/

lemma kllmLambda_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ kllmLambda p := by
  unfold kllmLambda
  have h1p : (0 : ℝ) ≤ 1 - p := by linarith
  exact div_nonneg (by positivity) (mul_nonneg hp0.le h1p)

/-- **KLLM Lemma 3.2**, proved by induction on `n - t` simultaneously for all coefficient
families; see `kllm_hybrid_induction` for the statement. -/
theorem kllm_hybrid_induction_aux {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    ∀ (t : ℕ), n ≤ t + k → ∀ c : Finset (Fin n) → ℝ,
      (kllmHybridMass p hp0.le hp1.le t n).avg
          (fun x => kllmHybridFun p ρ t c x ^ (4 : ℕ)) ≤
        ∑ S ∈ (kllmTailSet t n).powerset,
          (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ S.card *
            (kllmHybridMass p hp0.le hp1.le n n).avg
              (fun x => kllmHybridFun p ρ n (kllmCoeffDerivative S c) x ^ (4 : ℕ)) := by
  classical
  induction k with
  | zero =>
      intro t ht c
      exact le_of_eq (kllm_hybrid_stage_ge hp0.le hp1.le (by omega) c)
  | succ k ih =>
      intro t ht c
      by_cases hnt : n ≤ t
      · exact le_of_eq (kllm_hybrid_stage_ge hp0.le hp1.le hnt c)
      · push Not at hnt
        have hw : (0 : ℝ) ≤ 3 * kllmLambda p * ρ ^ (4 : ℕ) := by
          have := kllmLambda_nonneg hp0 hp1
          positivity
        let i : Fin n := ⟨t, hnt⟩
        have hi : (i : ℕ) = t := rfl
        have hiR : i ∉ kllmTailSet (t + 1) n := kllmTailSet_notMem_succ hi
        have hstep := kllm_hybrid_step (ρ := ρ) hp0 hp1 hi c
        have hIH1 := ih (t + 1) (by omega) c
        have hIH2 := ih (t + 1) (by omega) (kllmCoeffDerivative {i} c)
        have hIH2' :
            (kllmHybridMass p hp0.le hp1.le (t + 1) n).avg
                (fun x =>
                  kllmHybridFun p ρ (t + 1) (kllmCoeffDerivative {i} c) x ^ (4 : ℕ)) ≤
              ∑ S ∈ (kllmTailSet (t + 1) n).powerset,
                (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ S.card *
                  (kllmHybridMass p hp0.le hp1.le n n).avg
                    (fun x =>
                      kllmHybridFun p ρ n (kllmCoeffDerivative (insert i S) c) x ^ (4 : ℕ)) := by
          refine le_trans hIH2 (le_of_eq ?_)
          refine Finset.sum_congr rfl ?_
          intro S hS
          have hiS : i ∉ S := fun h => hiR (Finset.mem_powerset.mp hS h)
          rw [kllmCoeffDerivative_insert hiS]
        calc
          (kllmHybridMass p hp0.le hp1.le t n).avg
              (fun x => kllmHybridFun p ρ t c x ^ (4 : ℕ)) ≤
              (kllmHybridMass p hp0.le hp1.le (t + 1) n).avg
                  (fun x => kllmHybridFun p ρ (t + 1) c x ^ (4 : ℕ)) +
                3 * kllmLambda p * ρ ^ (4 : ℕ) *
                  (kllmHybridMass p hp0.le hp1.le (t + 1) n).avg
                    (fun x =>
                      kllmHybridFun p ρ (t + 1) (kllmCoeffDerivative {i} c) x ^ (4 : ℕ)) :=
            hstep
          _ ≤ (∑ S ∈ (kllmTailSet (t + 1) n).powerset,
                  (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ S.card *
                    (kllmHybridMass p hp0.le hp1.le n n).avg
                      (fun x =>
                        kllmHybridFun p ρ n (kllmCoeffDerivative S c) x ^ (4 : ℕ))) +
                3 * kllmLambda p * ρ ^ (4 : ℕ) *
                  ∑ S ∈ (kllmTailSet (t + 1) n).powerset,
                    (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ S.card *
                      (kllmHybridMass p hp0.le hp1.le n n).avg
                        (fun x =>
                          kllmHybridFun p ρ n
                            (kllmCoeffDerivative (insert i S) c) x ^ (4 : ℕ)) :=
            add_le_add hIH1 (mul_le_mul_of_nonneg_left hIH2' hw)
          _ = ∑ S ∈ (insert i (kllmTailSet (t + 1) n)).powerset,
                  (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ S.card *
                    (kllmHybridMass p hp0.le hp1.le n n).avg
                      (fun x =>
                        kllmHybridFun p ρ n (kllmCoeffDerivative S c) x ^ (4 : ℕ)) :=
            kllm_weighted_powerset_insert_base hiR _ _
          _ = ∑ S ∈ (kllmTailSet t n).powerset,
                  (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ S.card *
                    (kllmHybridMass p hp0.le hp1.le n n).avg
                      (fun x =>
                        kllmHybridFun p ρ n (kllmCoeffDerivative S c) x ^ (4 : ℕ)) := by
            rw [kllmTailSet_insert hi]

/-- **KLLM Lemma 3.2.** The fourth moment of the hybrid function at stage `t` is at most the sum
over `S ⊆ [n] \ [t]` of `(3 λ_p ρ⁴)^{|S|}` times the fourth moment, under the uniform measure, of
the stage-`n` hybrid function of the derivative coefficients `D_S c`. -/
theorem kllm_hybrid_induction {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ)
    (c : Finset (Fin n) → ℝ) :
    (kllmHybridMass p hp0.le hp1.le t n).avg
        (fun x => kllmHybridFun p ρ t c x ^ (4 : ℕ)) ≤
      ∑ S ∈ (kllmTailSet t n).powerset,
        (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ S.card *
          (kllmHybridMass p hp0.le hp1.le n n).avg
            (fun x => kllmHybridFun p ρ n (kllmCoeffDerivative S c) x ^ (4 : ℕ)) :=
  kllm_hybrid_induction_aux hp0 hp1 n t (by omega) c

/-! ### The `p`-biased end (`t = 0`) -/

lemma kllmHybridCoordMass_of_not_lt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t n : ℕ} {i : Fin n}
    (h : ¬ (i : ℕ) < t) : kllmHybridCoordMass p hp0 hp1 t i = pBiasedBoolMass p hp0 hp1 := by
  unfold kllmHybridCoordMass
  rw [ite_eq_right h]

lemma kllmHybridCoordMass_of_lt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t n : ℕ} {i : Fin n}
    (h : (i : ℕ) < t) : kllmHybridCoordMass p hp0 hp1 t i = uniformBoolMass := by
  unfold kllmHybridCoordMass
  rw [ite_eq_left h]

lemma kllmHybridMass_weight {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ)
    (x : Fin n → Bool) :
    (kllmHybridMass p hp0 hp1 t n).weight x =
      ∏ i : Fin n, (kllmHybridCoordMass p hp0 hp1 t i).weight (x i) := rfl

lemma kllmHybridMass_zero_avg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → ℝ) :
    (kllmHybridMass p hp0 hp1 0 n).avg f = cubeMeanP n p f := by
  unfold FiniteProbabilityMass.avg cubeMeanP
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [kllmHybridMass_weight]
  have hprod : (∏ i : Fin n, (kllmHybridCoordMass p hp0 hp1 0 i).weight (x i)) =
      ∏ i : Fin n, if x i then p else 1 - p := by
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [kllmHybridCoordMass_of_not_lt hp0 hp1 (Nat.not_lt_zero _)]
    rfl
  rw [hprod]
  ring

lemma kllmHybridNoiseWeight_zero {ρ : ℝ} {n : ℕ} (S : Finset (Fin n)) :
    kllmHybridNoiseWeight ρ 0 S = ρ ^ S.card := by
  unfold kllmHybridNoiseWeight
  have h : ∀ i ∈ S, (if (i : ℕ) < 0 then 2 * ρ else ρ) = ρ := by
    intro i _
    rw [ite_eq_right (Nat.not_lt_zero _)]
  rw [Finset.prod_congr rfl h, Finset.prod_const]

lemma kllmHybridChar_zero {p : ℝ} {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    kllmHybridChar p 0 S x = cubeCharacter n p S x := by
  unfold kllmHybridChar cubeCharacter
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [kllmHybridCoordChar_of_not_lt (Nat.not_lt_zero _)]
  unfold pBiasedNormalizedCenteredBool pBiasedCenteredBool
  cases hx : x i <;> simp

lemma kllmHybridFun_zero_eq_biasedNoiseOperator {n : ℕ} (p ρ : ℝ) (g : (Fin n → Bool) → ℝ) :
    kllmHybridFun p ρ 0 (cubeFourierCoeff n p g) = biasedNoiseOperator n p ρ g := by
  funext x
  unfold kllmHybridFun biasedNoiseOperator
  refine Finset.sum_congr rfl ?_
  intro S _
  rw [kllmHybridNoiseWeight_zero, kllmHybridChar_zero]

/-! ### The uniform end (`t = n`) -/

lemma kllmHybridMass_top_avg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → ℝ) :
    (kllmHybridMass p hp0 hp1 n n).avg f = Cube.avg f := by
  unfold FiniteProbabilityMass.avg Cube.avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [kllmHybridMass_weight]
  have hprod : (∏ i : Fin n, (kllmHybridCoordMass p hp0 hp1 n i).weight (x i)) =
      ((1 : ℝ) / 2) ^ n := by
    have hstep : ∀ i : Fin n, (kllmHybridCoordMass p hp0 hp1 n i).weight (x i) =
        (1 : ℝ) / 2 := by
      intro i
      rw [kllmHybridCoordMass_of_lt hp0 hp1 i.isLt]
      rfl
    rw [Finset.prod_congr rfl (fun i _ => hstep i), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
    simp
  rw [hcard, div_pow, one_pow]

lemma kllmHybridNoiseWeight_top {ρ : ℝ} {n : ℕ} (S : Finset (Fin n)) :
    kllmHybridNoiseWeight ρ n S = (2 * ρ) ^ S.card := by
  unfold kllmHybridNoiseWeight
  have h : ∀ i ∈ S, (if (i : ℕ) < n then 2 * ρ else ρ) = 2 * ρ := by
    intro i _
    rw [ite_eq_left i.isLt]
  rw [Finset.prod_congr rfl h, Finset.prod_const]

lemma kllmHybridChar_top {p : ℝ} {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    kllmHybridChar p n S x = Cube.χ S x := by
  unfold kllmHybridChar Cube.χ
  refine Finset.prod_congr rfl ?_
  intro i _
  exact kllmHybridCoordChar_of_lt i.isLt (x i)

/-- **The uniform end.**  If `3 (2ρ)² ≤ 1`, the fourth moment of the stage-`n` hybrid function is at
most `(∑_S c_S²)²`: it is the uniform fourth moment of a `T_{2ρ}`-noised Walsh expansion, to which
the Bonami inequality `Cube.bonami_tensor_q4` applies. -/
theorem kllm_hybrid_top_fourth_moment_le {n : ℕ} {p ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hρ : 3 * (2 * ρ) ^ 2 ≤ 1) (c : Finset (Fin n) → ℝ) :
    (kllmHybridMass p hp0 hp1 n n).avg (fun x => kllmHybridFun p ρ n c x ^ (4 : ℕ)) ≤
      (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2 := by
  rw [kllmHybridMass_top_avg]
  have hfun : (fun x : Fin n → Bool => kllmHybridFun p ρ n c x ^ (4 : ℕ)) =
      fun x : Fin n → Bool =>
        (∑ S : Finset (Fin n), (2 * ρ) ^ S.card * c S * Cube.χ S x) ^ 4 := by
    funext x
    congr 1
    unfold kllmHybridFun
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [kllmHybridNoiseWeight_top, kllmHybridChar_top]
  rw [hfun]
  exact Cube.bonami_tensor_q4 (ι := Fin n) (2 * ρ) hρ c

/-! ### KLLM Theorem 3.4 -/

lemma kllmCoeffDerivative_sq_sum_eq_generalizedInfluence {m : ℕ} {p : ℝ}
    (g : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) :
    (∑ U : Finset (Fin m), (kllmCoeffDerivative S (cubeFourierCoeff m p g) U) ^ 2) =
      cubeGeneralizedInfluence p g S := by
  classical
  have h1 : (∑ U : Finset (Fin m), (kllmCoeffDerivative S (cubeFourierCoeff m p g) U) ^ 2) =
      ∑ U : Finset (Fin m),
        (if Disjoint S U then cubeFourierCoeff m p g (S ∪ U) else 0) ^ 2 := rfl
  rw [h1, kllmFourierDerivative_disjoint_tail_mass_eq_superset_mass g p S]
  unfold cubeGeneralizedInfluence
  refine Finset.sum_congr rfl ?_
  intro T _
  by_cases h : S ⊆ T <;> simp [h]

/-- **KLLM Theorem 3.4**, in the corrected noised form: if `3 (2ρ)² ≤ 1`, then
`E_p[(T_ρ g)⁴] ≤ ∑_Q (3 λ_p ρ⁴)^{|Q|} m_Q(g)²`, where `m_Q(g) = cubeGeneralizedInfluence p g Q`. -/
theorem kllm_pBiased_fourth_moment_bound {m : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : 3 * (2 * ρ) ^ 2 ≤ 1) (g : (Fin m → Bool) → ℝ) :
    cubeMeanP m p (fun x => biasedNoiseOperator m p ρ g x ^ (4 : ℕ)) ≤
      ∑ Q : Finset (Fin m),
        (3 * kllmLambda p * ρ ^ (4 : ℕ)) ^ Q.card *
          cubeGeneralizedInfluence p g Q ^ 2 := by
  classical
  have hw : (0 : ℝ) ≤ 3 * kllmLambda p * ρ ^ (4 : ℕ) := by
    have := kllmLambda_nonneg hp0 hp1
    positivity
  have hstart : cubeMeanP m p (fun x => biasedNoiseOperator m p ρ g x ^ (4 : ℕ)) =
      (kllmHybridMass p hp0.le hp1.le 0 m).avg
        (fun x => kllmHybridFun p ρ 0 (cubeFourierCoeff m p g) x ^ (4 : ℕ)) := by
    rw [kllmHybridMass_zero_avg, kllmHybridFun_zero_eq_biasedNoiseOperator]
  rw [hstart]
  refine le_trans (kllm_hybrid_induction hp0 hp1 0 (cubeFourierCoeff m p g)) ?_
  rw [kllmTailSet_zero, Finset.powerset_univ]
  refine Finset.sum_le_sum ?_
  intro S _
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw _)
  calc
    (kllmHybridMass p hp0.le hp1.le m m).avg
        (fun x =>
          kllmHybridFun p ρ m (kllmCoeffDerivative S (cubeFourierCoeff m p g)) x ^ (4 : ℕ)) ≤
        (∑ U : Finset (Fin m), (kllmCoeffDerivative S (cubeFourierCoeff m p g) U) ^ 2) ^ 2 :=
      kllm_hybrid_top_fourth_moment_le hp0.le hp1.le hρ _
    _ = cubeGeneralizedInfluence p g S ^ 2 := by
      rw [kllmCoeffDerivative_sq_sum_eq_generalizedInfluence]

end

end Slice.SymmetricGroup
