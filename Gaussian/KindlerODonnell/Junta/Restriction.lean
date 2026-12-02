import Gaussian.KindlerODonnell.Cube.RandomRestriction

/-!
# Kindler–O'Donnell §3.7 (repair of Theorem 3.20): two-rate random restrictions

This file develops two-rate random restrictions, used in the repaired proof of Theorem 3.20 of
Kindler–O'Donnell, *Gaussian noise sensitivity and Fourier tails*
(`Gaussian.KindlerODonnell.Junta.Basic`).

The paper's sketch of Theorem 3.20 applies the Theorem 3.19 argument to `g = f - Avg_{J̄} f` with
uniform random restrictions; that does not work (see the module docstring of
`Gaussian.KindlerODonnell.Junta.Basic` and the component's `ERRATA.md`). The repair uses
*two-rate* random restrictions: each coordinate `i` is left free independently with probability
`p i` (`p = θ` on `J`, `p = γ ≥ θ` on `J̄`), and the remaining coordinates are fixed uniformly.

This file provides:

* product weights `pw p R = ∏_i (p_i if i ∈ R else 1 - p_i)` and the expansion identity
  `sum_pw_mul_prod` (`𝔼_R ∏_i c_i(i ∈ R) = ∏_i (p_i c_i(1) + (1-p_i) c_i(0))`);
* the coordinate-splitting identity `sum_pw_split` and stochastic dominance `sum_pw_antitone`
  (raising the rates lowers the expectation of a function antitone under inclusion);
* the spectral identities `pwExpect_spectral`, `twoRate_expect_noise`, `twoRate_expect_W1`, built
  on the second moment of restricted Fourier coefficients `avg_fhat_restr_sq`
  (`𝔼_z \hat{f_{R|z}}(T)² = ∑_{S ∩ R = T} f̂(S)²`);
* "freeing more coordinates averages": `avg_fhat_restr_pow_four_antitone`;
* the reduction of fourth moments under two-rate restrictions to the single rate `θ`,
  `pwExpect_fhat_pow_four_le_restrExpect`; combined with Corollary 3.15
  (`restrExpect_fhat_pow_four_le`) it gives
  `𝔼[\hat{f_{R|z}}(i)⁴] ≤ p_i · Inf_i^{(√(1-θ))}[f]^{1+θ/4}` when all rates are `≥ θ`.
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}

/-! ### Product weights -/

/-- Probability that a random subset, containing each `i` independently with probability `p i`,
equals `R`. -/
def pw (p : Fin n → ℝ) (R : Finset (Fin n)) : ℝ :=
  ∏ i, if i ∈ R then p i else 1 - p i

/-- Expectation over a random subset with independent inclusion probabilities `p`. -/
def pwExpect (p : Fin n → ℝ) (F : Finset (Fin n) → ℝ) : ℝ :=
  ∑ R : Finset (Fin n), pw p R * F R

lemma pw_nonneg (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (R : Finset (Fin n)) :
    0 ≤ pw p R := by
  unfold pw
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

/-- `𝔼_R ∏_i c_i(i ∈ R) = ∏_i (p_i a_i + (1 - p_i) b_i)`. -/
theorem sum_pw_mul_prod (p a b : Fin n → ℝ) :
    ∑ R : Finset (Fin n), pw p R * ∏ i, (if i ∈ R then a i else b i) =
      ∏ i, (p i * a i + (1 - p i) * b i) := by
  classical
  rw [Finset.prod_add, ← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun R _ => ?_
  unfold pw
  rw [← Finset.prod_mul_distrib]
  have h1 : ∀ i, (if i ∈ R then p i else 1 - p i) * (if i ∈ R then a i else b i) =
      if i ∈ R then p i * a i else (1 - p i) * b i := by
    intro i; split_ifs <;> rfl
  simp_rw [h1]
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

lemma sum_pw (p : Fin n → ℝ) : ∑ R : Finset (Fin n), pw p R = 1 := by
  have := sum_pw_mul_prod p (fun _ => 1) (fun _ => 1)
  simpa using this

lemma pw_const (δ : ℝ) (R : Finset (Fin n)) : pw (fun _ => δ) R = subsetWeight δ R := by
  classical
  unfold pw subsetWeight
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  · congr 1; ext i; simp
  · have : (Finset.univ.filter (fun i : Fin n => i ∉ R)) = Finset.univ \ R := by ext i; simp
    rw [this, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
    simp

/-- Splitting the expectation at the coordinate `i`. -/
theorem sum_pw_split (p : Fin n → ℝ) (i : Fin n) (Φ : Finset (Fin n) → ℝ) :
    ∑ R : Finset (Fin n), pw p R * Φ R =
      ∑ R ∈ (univ.erase i).powerset, (∏ k ∈ univ.erase i, if k ∈ R then p k else 1 - p k) *
        ((1 - p i) * Φ R + p i * Φ (insert i R)) := by
  classical
  have hi : i ∉ univ.erase i := Finset.notMem_erase i univ
  have hu : (univ : Finset (Fin n)) = insert i (univ.erase i) := (Finset.insert_erase (mem_univ i)).symm
  conv_lhs => rw [← Finset.powerset_univ, hu]
  rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hRi : i ∉ R := fun h => hi (Finset.mem_powerset.mp hR h)
  have e1 : pw p R = (1 - p i) * ∏ k ∈ univ.erase i, (if k ∈ R then p k else 1 - p k) := by
    unfold pw
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), ite_eq_right hRi]
  have e2 : pw p (insert i R) = p i * ∏ k ∈ univ.erase i, (if k ∈ R then p k else 1 - p k) := by
    unfold pw
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), ite_eq_left (Finset.mem_insert_self i R)]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    simp [Finset.mem_insert, hki]
  rw [e1, e2]
  ring

/-- If `Φ` vanishes on sets missing `i`, then `𝔼_p Φ = p_i 𝔼_p[Φ(R ∪ {i})]`. -/
theorem sum_pw_of_vanish (p : Fin n → ℝ) (i : Fin n) (Φ : Finset (Fin n) → ℝ)
    (hΦ : ∀ R, i ∉ R → Φ R = 0) :
    ∑ R : Finset (Fin n), pw p R * Φ R =
      p i * ∑ R : Finset (Fin n), pw p R * Φ (insert i R) := by
  rw [sum_pw_split p i Φ, sum_pw_split p i (fun R => Φ (insert i R)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hRi : i ∉ R := fun h => Finset.notMem_erase i univ (Finset.mem_powerset.mp hR h)
  rw [hΦ R hRi, Finset.insert_idem]
  ring

/-- Raising the inclusion probability of one coordinate lowers the expectation of a function
that decreases when that coordinate is added. -/
theorem sum_pw_update_le (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n)
    {q q' : ℝ} (hqq : q ≤ q') (Φ : Finset (Fin n) → ℝ)
    (hΦ : ∀ R, i ∉ R → Φ (insert i R) ≤ Φ R) :
    ∑ R : Finset (Fin n), pw (Function.update p i q') R * Φ R ≤
      ∑ R : Finset (Fin n), pw (Function.update p i q) R * Φ R := by
  classical
  rw [sum_pw_split _ i, sum_pw_split _ i]
  refine Finset.sum_le_sum fun R hR => ?_
  have hRi : i ∉ R := fun h => Finset.notMem_erase i univ (Finset.mem_powerset.mp hR h)
  have hprod : ∀ r : ℝ, (∏ k ∈ univ.erase i,
      if k ∈ R then Function.update p i r k else 1 - Function.update p i r k) =
      ∏ k ∈ univ.erase i, if k ∈ R then p k else 1 - p k := by
    intro r
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hprod, hprod]
  simp only [Function.update_self]
  have hP : 0 ≤ ∏ k ∈ univ.erase i, (if k ∈ R then p k else 1 - p k) := by
    refine Finset.prod_nonneg fun k _ => ?_
    split_ifs
    · exact (hp k).1
    · linarith [(hp k).2]
  refine mul_le_mul_of_nonneg_left ?_ hP
  nlinarith [hΦ R hRi]

/-- **Stochastic dominance.**  If `p ≤ p'` coordinatewise and `Φ` decreases when a coordinate is
added, then `𝔼_{p'} Φ ≤ 𝔼_p Φ`. -/
theorem sum_pw_antitone (p p' : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hp' : ∀ i, p' i ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ i, p i ≤ p' i) (Φ : Finset (Fin n) → ℝ)
    (hΦ : ∀ R i, i ∉ R → Φ (insert i R) ≤ Φ R) :
    ∑ R : Finset (Fin n), pw p' R * Φ R ≤ ∑ R : Finset (Fin n), pw p R * Φ R := by
  classical
  let q : Finset (Fin n) → Fin n → ℝ := fun s k => if k ∈ s then p' k else p k
  have hq : ∀ s k, q s k ∈ Set.Icc (0 : ℝ) 1 := by
    intro s k; simp only [q]; split_ifs
    · exact hp' k
    · exact hp k
  have key : ∀ s : Finset (Fin n),
      ∑ R : Finset (Fin n), pw (q s) R * Φ R ≤ ∑ R : Finset (Fin n), pw p R * Φ R := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [q]
    | insert a s ha ih =>
      have e1 : q (insert a s) = Function.update (q s) a (p' a) := by
        funext k
        by_cases hk : k = a
        · subst hk; simp [q]
        · simp [q, hk]
      have e2 : q s = Function.update (q s) a (p a) := by
        funext k
        by_cases hk : k = a
        · subst hk; simp [q, ha]
        · simp [Function.update_of_ne hk]
      calc ∑ R : Finset (Fin n), pw (q (insert a s)) R * Φ R
          = ∑ R : Finset (Fin n), pw (Function.update (q s) a (p' a)) R * Φ R := by rw [e1]
        _ ≤ ∑ R : Finset (Fin n), pw (Function.update (q s) a (p a)) R * Φ R :=
            sum_pw_update_le (q s) (hq s) a (hle a) Φ (fun R hR => hΦ R a hR)
        _ = ∑ R : Finset (Fin n), pw (q s) R * Φ R := by rw [← e2]
        _ ≤ _ := ih
  have hfin : q univ = p' := by funext k; simp [q]
  simpa [hfin] using key univ

/-! ### Restrictions -/

/-- Freeing more coordinates averages the restricted Fourier coefficient:
`\hat{f_{R'|z}}(T) = 𝔼_y \hat{f_{R|(y on R', z off R')}}(T)` for `T ⊆ R ⊆ R'`. -/
theorem fhat_restr_eq_avg (f : PM n → ℝ) {T R R' : Finset (Fin n)} (hTR : T ⊆ R) (hRR : R ⊆ R')
    (z : PM n) :
    Boolean.Cube.fhat (restr R' z f) T =
      Boolean.Cube.avg (fun y => Boolean.Cube.fhat (restr R (Boolean.Cube.mix R' y z) f) T) := by
  classical
  set G : PM n → ℝ := fun u => restr R' z f u * Boolean.Cube.χ T u
  have hmix : ∀ x y : PM n, Boolean.Cube.mix R x (Boolean.Cube.mix R' y z) = Boolean.Cube.mix R' (Boolean.Cube.mix R x y) z := by
    intro x y; funext i
    by_cases h1 : i ∈ R
    · simp [Boolean.Cube.mix, h1, hRR h1]
    · by_cases h2 : i ∈ R' <;> simp [Boolean.Cube.mix, h1, h2]
  have hchi : ∀ x y : PM n, Boolean.Cube.χ T x = Boolean.Cube.χ T (Boolean.Cube.mix R x y) := by
    intro x y
    rw [Boolean.Cube.chi_mix, Finset.inter_eq_left.mpr hTR, Finset.sdiff_eq_empty_iff_subset.mpr hTR]
    simp [Boolean.Cube.χ]
  have e : ∀ y, Boolean.Cube.fhat (restr R (Boolean.Cube.mix R' y z) f) T =
      Boolean.Cube.avg (fun x => G (Boolean.Cube.mix R x y)) := by
    intro y
    unfold Boolean.Cube.fhat Boolean.Cube.ip
    congr 1; funext x
    simp only [G, restr]
    rw [hmix, ← hchi]
  simp_rw [e]
  have hswap : Boolean.Cube.avg (fun y : PM n => Boolean.Cube.avg (fun x => G (Boolean.Cube.mix R x y))) =
      Boolean.Cube.avg (fun x : PM n => Boolean.Cube.avg (fun y => G (Boolean.Cube.mix R x y))) := by
    unfold Boolean.Cube.avg
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap, Boolean.Cube.avg_avg_mix]
  rfl

/-- `(𝔼 X)² ≤ 𝔼 X²`. -/
lemma avg_sq_le (X : PM n → ℝ) : Boolean.Cube.avg X ^ 2 ≤ Boolean.Cube.avg (fun y => X y ^ 2) := by
  have h := Boolean.Cube.var_fourier X
  have h0 : 0 ≤ Boolean.Cube.var X := by
    rw [h]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold Boolean.Cube.var Boolean.Cube.ip at h0
  have : (fun x => X x * X x) = fun y => X y ^ 2 := by funext y; ring
  rw [this] at h0
  linarith

/-- `(𝔼 X)⁴ ≤ 𝔼 X⁴`. -/
lemma avg_pow_four_le (X : PM n → ℝ) : Boolean.Cube.avg X ^ 4 ≤ Boolean.Cube.avg (fun y => X y ^ 4) := by
  have h1 := avg_sq_le X
  have h2 := avg_sq_le (fun y => X y ^ 2)
  have h3 : Boolean.Cube.avg X ^ 4 = (Boolean.Cube.avg X ^ 2) ^ 2 := by ring
  have h4 : (fun y => (X y ^ 2) ^ 2) = fun y => X y ^ 4 := by funext y; ring
  rw [h4] at h2
  rw [h3]
  calc (Boolean.Cube.avg X ^ 2) ^ 2 ≤ Boolean.Cube.avg (fun y => X y ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ _ := h2

/-- Freeing more coordinates lowers the fourth moment of a restricted Fourier coefficient. -/
theorem avg_fhat_restr_pow_four_antitone (f : PM n → ℝ) {T R R' : Finset (Fin n)} (hTR : T ⊆ R)
    (hRR : R ⊆ R') :
    Boolean.Cube.avg (fun z => Boolean.Cube.fhat (restr R' z f) T ^ 4) ≤
      Boolean.Cube.avg (fun z => Boolean.Cube.fhat (restr R z f) T ^ 4) := by
  set H : PM n → ℝ := fun w => Boolean.Cube.fhat (restr R w f) T ^ 4
  calc Boolean.Cube.avg (fun z => Boolean.Cube.fhat (restr R' z f) T ^ 4)
      ≤ Boolean.Cube.avg (fun z => Boolean.Cube.avg (fun y => H (Boolean.Cube.mix R' y z))) := by
        refine Boolean.Cube.avg_le_avg fun z => ?_
        rw [fhat_restr_eq_avg f hTR hRR z]
        exact avg_pow_four_le _
    _ = Boolean.Cube.avg (fun y => Boolean.Cube.avg (fun z => H (Boolean.Cube.mix R' y z))) := by
        unfold Boolean.Cube.avg
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = Boolean.Cube.avg H := Boolean.Cube.avg_avg_mix R' H

/-! ### Two-rate moments -/

lemma pw_eq_prod (p : Fin n → ℝ) (R : Finset (Fin n)) :
    pw p R = (∏ i ∈ R, p i) * ∏ i ∈ univ \ R, (1 - p i) := by
  classical
  unfold pw
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

lemma sum_pw_mul_prod' (p a b : Fin n → ℝ) :
    ∑ R : Finset (Fin n), pw p R * ((∏ i ∈ R, a i) * ∏ i ∈ univ \ R, b i) =
      ∏ i, (p i * a i + (1 - p i) * b i) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun R _ => ?_
  rw [pw_eq_prod, prod_mul_distrib, prod_mul_distrib]
  ring

/-- `𝔼_R[x^{|(S ∩ R) \ J|}] = ∏_{i ∈ S \ J} (1 - p_i + p_i x)`. -/
lemma sum_pw_pow_inter_sdiff (p : Fin n → ℝ) (x : ℝ) (S J : Finset (Fin n)) :
    ∑ R : Finset (Fin n), pw p R * x ^ ((S ∩ R) \ J).card =
      ∏ i ∈ S \ J, (1 - p i + p i * x) := by
  classical
  have h := sum_pw_mul_prod' p (fun i => if i ∈ S \ J then x else 1) (fun _ => 1)
  have e1 : ∀ R : Finset (Fin n),
      (∏ i ∈ R, (if i ∈ S \ J then x else 1)) * ∏ _i ∈ univ \ R, (1 : ℝ) =
        x ^ ((S ∩ R) \ J).card := by
    intro R
    rw [prod_const_one, mul_one, prod_ite_mem, prod_const]
    congr 2
    ext i; simp only [mem_inter, mem_sdiff]; tauto
  have e2 : ∏ i, (p i * (if i ∈ S \ J then x else 1) + (1 - p i) * 1) =
      ∏ i ∈ S \ J, (1 - p i + p i * x) := by
    have : ∀ i, p i * (if i ∈ S \ J then x else 1) + (1 - p i) * 1 =
        if i ∈ S \ J then 1 - p i + p i * x else 1 := by
      intro i; split_ifs <;> ring
    simp_rw [this]
    rw [prod_ite_mem, univ_inter]
  simp_rw [e1] at h
  rw [h, e2]

/-- `Pr_R[S ∩ R = {i}] = p_i ∏_{j ∈ S, j ≠ i} (1 - p_j)` for `i ∈ S`. -/
lemma sum_pw_inter_eq_singleton (p : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    ∑ R : Finset (Fin n), pw p R * (if S ∩ R = {i} then 1 else 0) =
      p i * ∏ j ∈ S.erase i, (1 - p j) := by
  classical
  have h := sum_pw_mul_prod' p (fun j => if j ∉ S.erase i then 1 else 0)
    (fun j => if j ≠ i then 1 else 0)
  have e1 : ∀ R : Finset (Fin n),
      (∏ j ∈ R, (if j ∉ S.erase i then (1 : ℝ) else 0)) * ∏ j ∈ univ \ R, (if j ≠ i then 1 else 0)
        = if S ∩ R = {i} then 1 else 0 := by
    intro R
    rw [prod_ite_zero, prod_ite_zero, prod_const_one, prod_const_one, ite_zero_mul_ite_zero,
      mul_one]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      ext j
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hjS, hjR⟩
        by_contra hne
        exact h1 j hjR (mem_erase.mpr ⟨hne, hjS⟩)
      · rintro rfl
        refine ⟨hi, ?_⟩
        by_contra hR
        exact h2 j (mem_sdiff.mpr ⟨mem_univ _, hR⟩) rfl
    · intro hSR
      refine ⟨fun j hjR hj => ?_, fun j hj hji => ?_⟩
      · have : j ∈ S ∩ R := mem_inter.mpr ⟨mem_of_mem_erase hj, hjR⟩
        rw [hSR, mem_singleton] at this
        exact ne_of_mem_erase hj this
      · subst hji
        have : j ∈ S ∩ R := by rw [hSR]; exact mem_singleton_self _
        exact (mem_sdiff.mp hj).2 (mem_inter.mp this).2
  have e2 : ∏ j, (p j * (if j ∉ S.erase i then (1 : ℝ) else 0) + (1 - p j) * (if j ≠ i then 1 else 0))
      = p i * ∏ j ∈ S.erase i, (1 - p j) := by
    rw [← mul_prod_erase univ _ (mem_univ i)]
    have hii : i ∉ S.erase i := notMem_erase i S
    simp only [hii, not_false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, mul_one, mul_zero,
      add_zero]
    congr 1
    have : ∀ j ∈ univ.erase i, p j * (if j ∉ S.erase i then (1 : ℝ) else 0) +
        (1 - p j) * (if ¬j = i then 1 else 0) = if j ∈ S.erase i then 1 - p j else 1 := by
      intro j hj
      have hji : j ≠ i := ne_of_mem_erase hj
      by_cases hjS : j ∈ S.erase i
      · simp [hjS, hji]
      · simp [hjS, hji]
    rw [prod_congr rfl this, prod_ite_mem]
    congr 1
    ext j; simp only [mem_inter, mem_erase, mem_univ]; tauto
  simp_rw [e1] at h
  rw [h, e2]

/-- Spectral two-rate restriction expectations:
`𝔼_{(R,z)}[∑_T g(T) f̂_{R|z}(T)²] = ∑_S (𝔼_R g(S ∩ R)) f̂(S)²`. -/
lemma pwExpect_spectral (p : Fin n → ℝ) (f : PM n → ℝ) (g : Finset (Fin n) → ℝ) :
    ∑ R : Finset (Fin n), pw p R *
        Boolean.Cube.avg (fun z => ∑ T : Finset (Fin n), g T * Boolean.Cube.fhat (restr R z f) T ^ 2) =
      ∑ S : Finset (Fin n),
        (∑ R : Finset (Fin n), pw p R * g (S ∩ R)) * Boolean.Cube.fhat f S ^ 2 := by
  simp_rw [avg_sum_fhat_restr_sq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun R _ => ?_
  ring

/-- The two-rate inclusion probabilities: `θ` on `J`, `γ` off `J`. -/
def twoRate (J : Finset (Fin n)) (θ γ : ℝ) : Fin n → ℝ := fun i => if i ∈ J then θ else γ

/-- `𝔼_R[x^{|(S ∩ R) \ J|}] = (1 - γ + γ x)^{|S \ J|}` for two-rate `R`. -/
lemma sum_twoRate_pow (J : Finset (Fin n)) (θ γ x : ℝ) (S : Finset (Fin n)) :
    ∑ R : Finset (Fin n), pw (twoRate J θ γ) R * x ^ ((S ∩ R) \ J).card =
      (1 - γ + γ * x) ^ (S \ J).card := by
  rw [sum_pw_pow_inter_sdiff, ← prod_const]
  refine prod_congr rfl fun i hi => ?_
  simp [twoRate, (mem_sdiff.mp hi).2]

/-- `Pr_R[S ∩ R = {i}] = γ (1-γ)^{|S \ J| - 1} (1-θ)^{|S ∩ J|}` for `i ∈ S \ J`. -/
lemma sum_twoRate_inter_eq_singleton (J : Finset (Fin n)) (θ γ : ℝ) (S : Finset (Fin n))
    (i : Fin n) (hi : i ∈ S \ J) :
    ∑ R : Finset (Fin n), pw (twoRate J θ γ) R * (if S ∩ R = {i} then 1 else 0) =
      γ * ((1 - γ) ^ ((S \ J).card - 1) * (1 - θ) ^ (S ∩ J).card) := by
  classical
  rw [sum_pw_inter_eq_singleton _ S i (mem_sdiff.mp hi).1]
  have hiJ : i ∉ J := (mem_sdiff.mp hi).2
  simp only [twoRate, hiJ, ite_false]
  congr 1
  have e : ∀ j, (1 - if j ∈ J then θ else γ) = if j ∈ J then 1 - θ else 1 - γ := by
    intro j; split_ifs <;> rfl
  simp_rw [e]
  rw [prod_ite, prod_const, prod_const, mul_comm]
  congr 2
  · rw [← card_erase_of_mem hi]
    congr 1; ext j; simp only [mem_filter, mem_erase, mem_sdiff]; tauto
  · congr 1; ext j; simp only [mem_filter, mem_erase, mem_inter]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨fun e => hiJ (e ▸ h'), h⟩, h'⟩

/-- Averaged `J̄`-noise sensitivity of two-rate restrictions:
`𝔼_{(R,z)} ∑_T (1 - (1-δ)^{|T \ J|}) \hat{f_{R|z}}(T)² = ∑_S (1 - (1-γδ)^{|S \ J|}) f̂(S)²`. -/
theorem twoRate_expect_noise (J : Finset (Fin n)) (θ γ δ : ℝ) (f : PM n → ℝ) :
    ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
        Boolean.Cube.avg (fun z => ∑ T : Finset (Fin n),
          (1 - (1 - δ) ^ (T \ J).card) * Boolean.Cube.fhat (restr R z f) T ^ 2) =
      ∑ S : Finset (Fin n), (1 - (1 - γ * δ) ^ (S \ J).card) * Boolean.Cube.fhat f S ^ 2 := by
  rw [pwExpect_spectral]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  simp_rw [mul_sub, mul_one, sum_sub_distrib, sum_pw, sum_twoRate_pow]
  congr 2
  ring

/-- Averaged level-1 mass off `J` of two-rate restrictions:
`𝔼_{(R,z)} ∑_{j ∉ J} \hat{f_{R|z}}(j)² = ∑_S |S \ J| γ (1-γ)^{|S \ J|-1} (1-θ)^{|S ∩ J|} f̂(S)²`. -/
theorem twoRate_expect_W1 (J : Finset (Fin n)) (θ γ : ℝ) (f : PM n → ℝ) :
    ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
        Boolean.Cube.avg (fun z => ∑ j ∈ univ \ J, Boolean.Cube.fhat (restr R z f) {j} ^ 2) =
      ∑ S : Finset (Fin n), ((S \ J).card * (γ * ((1 - γ) ^ ((S \ J).card - 1) *
        (1 - θ) ^ (S ∩ J).card))) * Boolean.Cube.fhat f S ^ 2 := by
  classical
  set g : Finset (Fin n) → ℝ := fun T => ∑ j ∈ univ \ J, if T = {j} then 1 else 0
  have hg : ∀ (R : Finset (Fin n)) z, ∑ j ∈ univ \ J, Boolean.Cube.fhat (restr R z f) {j} ^ 2 =
      ∑ T : Finset (Fin n), g T * Boolean.Cube.fhat (restr R z f) T ^ 2 := by
    intro R z
    simp only [g, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_eq']; simp
  simp_rw [hg]
  rw [pwExpect_spectral]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  simp only [g, mul_sum]
  rw [sum_comm]
  have h1 : ∀ j ∈ univ \ J, ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
      (if S ∩ R = {j} then (1 : ℝ) else 0) =
      if j ∈ S then γ * ((1 - γ) ^ ((S \ J).card - 1) * (1 - θ) ^ (S ∩ J).card) else 0 := by
    intro j hj
    split_ifs with hjS
    · exact sum_twoRate_inter_eq_singleton J θ γ S j
        (mem_sdiff.mpr ⟨hjS, (mem_sdiff.mp hj).2⟩)
    · refine sum_eq_zero fun R _ => ?_
      have : S ∩ R ≠ {j} := by
        intro h
        have : j ∈ S ∩ R := by rw [h]; exact mem_singleton_self _
        exact hjS (mem_inter.mp this).1
      simp [this]
  rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul]
  congr 3
  ext j; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; tauto

/-- **Fourth moments under two-rate restrictions, reduced to one rate.**  If every coordinate is
free with probability `p i ≥ θ > 0`, then
`𝔼_p[\hat{f_{R|z}}(j)⁴] ≤ p_j · 𝔼_{R ~ θ}[\hat{f_{R|z}}(j)⁴] / θ` (stochastic dominance and
"freeing averages"; with Corollary 3.15 at rate `θ` this gives `≤ p_j Inf_j^{(√(1-θ))}[f]^{1+θ/4}`). -/
theorem pwExpect_fhat_pow_four_le_restrExpect (f : PM n → ℝ) (p : Fin n → ℝ)
    (θ : ℝ) (hθ : 0 < θ) (hp : ∀ i, θ ≤ p i ∧ p i ≤ 1) (j : Fin n) :
    θ * ∑ R : Finset (Fin n), pw p R * Boolean.Cube.avg (fun z => Boolean.Cube.fhat (restr R z f) {j} ^ 4) ≤
      p j * restrExpect θ (fun R z => Boolean.Cube.fhat (restr R z f) {j} ^ 4) := by
  classical
  have hθ1 : θ ≤ 1 := le_trans (hp j).1 (hp j).2
  set Φ : Finset (Fin n) → ℝ := fun R => Boolean.Cube.avg (fun z => Boolean.Cube.fhat (restr R z f) {j} ^ 4)
  have hvan : ∀ R, j ∉ R → Φ R = 0 := by
    intro R hR
    simp only [Φ]
    have : ∀ z, Boolean.Cube.fhat (restr R z f) {j} = 0 := by
      intro z
      rw [fhat_restr, ite_eq_right (by simpa using hR)]
    simp [this, Boolean.Cube.avg]
  set Ψ : Finset (Fin n) → ℝ := fun R => Φ (insert j R)
  have hΨ : ∀ R i, i ∉ R → Ψ (insert i R) ≤ Ψ R := by
    intro R i _
    simp only [Ψ, Φ]
    refine avg_fhat_restr_pow_four_antitone f ?_ ?_
    · simp
    · intro k hk
      rcases Finset.mem_insert.mp hk with h | h
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hpI : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨hθ.le.trans (hp i).1, (hp i).2⟩
  have hθI : ∀ _i : Fin n, θ ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨hθ.le, hθ1⟩
  have hdom := sum_pw_antitone (fun _ => θ) p hθI hpI (fun i => (hp i).1) Ψ hΨ
  have hθexp : restrExpect θ (fun R z => Boolean.Cube.fhat (restr R z f) {j} ^ 4) =
      θ * ∑ R : Finset (Fin n), pw (fun _ => θ) R * Ψ R := by
    unfold restrExpect
    simp_rw [← pw_const]
    exact sum_pw_of_vanish (fun _ => θ) j Φ hvan
  rw [sum_pw_of_vanish p j Φ hvan, hθexp]
  have := mul_le_mul_of_nonneg_left hdom (mul_nonneg hθ.le (hpI j).1)
  calc θ * (p j * ∑ R : Finset (Fin n), pw p R * Φ (insert j R))
      = θ * p j * ∑ R : Finset (Fin n), pw p R * Ψ R := by ring
    _ ≤ θ * p j * ∑ R : Finset (Fin n), pw (fun _ => θ) R * Ψ R := this
    _ = _ := by ring

end Cube
end Gaussian.KindlerODonnell
