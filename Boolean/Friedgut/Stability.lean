import Boolean.Friedgut.Uniqueness
import Boolean.KindlerSafra.Main
import Mathlib

/-!
# Friedgut, Theorem 1.6 (item 3): stability

For `t ≥ 1` and `0 < p < 1/(t+1)` there is `c = c(p,t) > 0` such that every `t`-intersecting
`F ⊆ {0,1}ⁿ` (`n ≥ t`) with `μ_p(F) ≥ p^t - ε` is within `μ_p`-distance `c ε` of a `t`-umvirate
(`stability`).

## Proof (Section 2.4: Lemma 2.7 + Lemma 2.8.2), and repairs to the paper

1. Replace `F` by its up-set closure `F↑` (`upsetOf`); `μ(F △ B) ≤ μ(F↑ △ B) + ε`.
2. Lemma 2.7 (`familyTailWeight_le_of_le`): tail weight of `F↑` is `≤ C ε`.
3. Kindler–Safra (`kindler_safra_cube`, the pointwise case of `kindler_safra_cube_uniform`,
   proved in `Boolean.KindlerSafra.Main`) gives a Boolean `K`-junta `g` with
   `‖1_{F↑} - g‖² ≤ c C ε`.
4. **`γ` repaired.** The paper takes `γ = min_{g ∈ J_K^+} ‖g^{>t}‖²` over juntas on `{0,1}ⁿ`, a
   set depending on `n`. We prove the explicit `n`-free bound `‖g^{>t}‖² ≥ (p(1-p))^K` for every
   Boolean `K`-junta with nonzero tail (`tailWeight_ge_of_dependsOn`): at a maximal-size
   `S` with `ĝ(S) ≠ 0`, `|S| > t`, the Möbius coefficient of `g` is `ĝ(S) κ^{|S|}` with
   `κ² = 1/(p(1-p))`, it is a nonzero integer, and `S ⊆ J`.
5. **Monotonicity repaired.** The paper's `δ = min_{J_K^*} (E[g] - p^t) > 0` is justified by
   Lemma 2.8.1, which needs `g` monotone; the junta `g` is not monotone a priori. We show
   (`muP_symmDiff_ge_of_not_upset`) that a non-monotone junta on `J` is at distance
   `≥ p^{2K}(1-p)^K` from every up-set, so for small `ε` the junta is an up-set.
6. **`δ` made explicit:** a nonempty low-degree up-set that is not a `t`-umvirate has measure
   `≥ p^t + p^t(1-p)` (`muP_ge_of_not_isUmvirate`), so `δ = p^t(1-p)`, independent of `n`, `K`.
7. For `ε` above the resulting threshold, any umvirate works since `μ(F △ B) ≤ 1`.

The paper's `‖g^{>t}‖ ≥ √γ - √ε` estimate is replaced by `‖g^{>t}‖² ≤ 2‖f^{>t}‖² + 2‖f-g‖²`.
## References

* Ehud Friedgut, *On the measure of intersecting families, uniqueness and stability*,
  Combinatorica 28 (2008).
-/


open Finset

namespace Boolean.Friedgut
open Boolean.KindlerSafra

noncomputable section

variable {n : ℕ} {p : ℝ}

/-! ## Measure identities -/

theorem muP_union_le (hp0 : 0 < p) (hp1 : p < 1) (X Y : Finset (Finset (Fin n))) :
    muP p (X ∪ Y) ≤ muP p X + muP p Y := by
  unfold muP
  rw [← sum_union_inter]
  have : 0 ≤ ∑ x ∈ X ∩ Y, pointMass p x :=
    sum_nonneg fun x _ => (pointMass_pos hp0 hp1 x).le
  linarith

theorem muP_le_one (hp0 : 0 < p) (hp1 : p < 1) (X : Finset (Finset (Fin n))) : muP p X ≤ 1 := by
  have := muP_mono hp0 hp1 (subset_univ X)
  unfold muP at this ⊢
  rwa [sum_pointMass] at this

/-- `‖1_F - 1_G‖² = μ_p(F △ G)`. -/
theorem expect_sq_sub_indicator (F G : Finset (Finset (Fin n))) :
    expect p (fun x => (indicator' F x - indicator' G x) ^ 2) = muP p (symmDiff F G) := by
  rw [← expect_indicator]
  unfold expect
  refine sum_congr rfl fun x _ => ?_
  congr 1
  unfold indicator'
  by_cases hF : x ∈ F <;> by_cases hG : x ∈ G <;> simp [hF, hG, mem_symmDiff]

theorem muP_le_add_symmDiff (hp0 : 0 < p) (hp1 : p < 1) (F G : Finset (Finset (Fin n))) :
    muP p G ≤ muP p F + muP p (symmDiff F G) := by
  refine (muP_mono hp0 hp1 (fun x hx => ?_)).trans (muP_union_le hp0 hp1 F (symmDiff F G))
  by_cases hF : x ∈ F
  · exact mem_union_left _ hF
  · exact mem_union_right _ (mem_symmDiff.mpr (Or.inr ⟨hx, hF⟩))

/-- Passing from `F` to a superset `F'`: `μ(F △ B) ≤ μ(F' △ B) + μ(F' \ F)`. -/
theorem muP_symmDiff_le_of_subset (hp0 : 0 < p) (hp1 : p < 1) {F F' : Finset (Finset (Fin n))}
    (h : F ⊆ F') (B : Finset (Finset (Fin n))) :
    muP p (symmDiff F B) ≤ muP p (symmDiff F' B) + muP p (F' \ F) := by
  refine (muP_mono hp0 hp1 (fun x hx => ?_)).trans (muP_union_le hp0 hp1 _ _)
  rcases mem_symmDiff.mp hx with ⟨hxF, hxB⟩ | ⟨hxB, hxF⟩
  · exact mem_union_left _ (mem_symmDiff.mpr (Or.inl ⟨h hxF, hxB⟩))
  · by_cases hx' : x ∈ F'
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx', hxF⟩)
    · exact mem_union_left _ (mem_symmDiff.mpr (Or.inr ⟨hxB, hx'⟩))

/-! ## Fourier identities -/

theorem fhat_sub (f g : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fhat p (fun x => f x - g x) S = fhat p f S - fhat p g S := by
  simp only [fhat_def, sub_mul, mul_sub, sum_sub_distrib]

theorem tailWeight_le_expect_sq (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) (f : Finset (Fin n) → ℝ) :
    tailWeight p t f ≤ expect p (fun x => f x ^ 2) := by
  rw [parseval hp0 hp1]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

/-- `‖g^{>t}‖² ≤ 2 ‖f^{>t}‖² + 2 ‖f - g‖²`. -/
theorem tailWeight_le_of_close (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ)
    (f g : Finset (Fin n) → ℝ) :
    tailWeight p t g ≤ 2 * tailWeight p t f + 2 * expect p (fun x => (f x - g x) ^ 2) := by
  have h1 := tailWeight_le_expect_sq hp0 hp1 t (fun x => f x - g x)
  have h2 : tailWeight p t g ≤ 2 * tailWeight p t f + 2 * tailWeight p t (fun x => f x - g x) := by
    unfold tailWeight
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    rw [fhat_sub]
    nlinarith [sq_nonneg (fhat p f S + (fhat p f S - fhat p g S))]
  linarith

/-! ## A uniform lower bound for nonzero Fourier tails of juntas

This replaces the paper's `γ = min_{g ∈ J_K^+} ‖g^{>t}‖²`. The paper's minimum is over the
`K`-juntas *on `{0,1}ⁿ`*, a set that depends on `n`; independence of `n` needs an argument the
paper leaves implicit. We give an explicit bound: `‖g^{>t}‖² ≥ (p(1-p))^{|J|}` for a Boolean `g`
depending on `J` with nonzero tail, via the Möbius coefficient at an inclusion-maximal
(here: maximal-cardinality) high-level Fourier set. -/

theorem mobius_eq_sum_fhat (hp0 : 0 < p) (hp1 : p < 1) (f : Finset (Fin n) → ℝ)
    (A : Finset (Fin n)) : mobius f A = ∑ S, fhat p f S * mobius (chi p S) A := by
  have hx : ∀ B, f B = ∑ S, fhat p f S * chi p S B := fun B => expansion hp0 hp1 f B
  unfold mobius
  rw [sum_congr rfl fun B _ => by rw [hx B]]
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => sum_congr rfl fun B _ => by ring

/-- The leading Möbius coefficient of `χ_A`. -/
theorem mobius_chi_self (A : Finset (Fin n)) :
    mobius (chi p A) A =
      (-Real.sqrt ((1 - p) / p) - Real.sqrt (p / (1 - p))) ^ A.card := by
  set a := -Real.sqrt ((1 - p) / p)
  set b := Real.sqrt (p / (1 - p))
  have h := prod_add (fun _ : Fin n => a) (fun _ => -b) A
  simp only [prod_const] at h
  rw [show a - b = a + -b by ring, h]
  unfold mobius chi
  refine sum_congr rfl fun B hB => ?_
  have hBA := mem_powerset.mp hB
  rw [prod_ite]
  have e1 : A.filter (fun i => i ∈ B) = B := by
    ext i; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hBA h, h⟩⟩
  have e2 : A.filter (fun i => i ∉ B) = A \ B := by ext i; simp
  rw [e1, e2, prod_const, prod_const, neg_pow]
  ring

theorem sq_mobius_chi_self (hp0 : 0 < p) (hp1 : p < 1) :
    (-Real.sqrt ((1 - p) / p) - Real.sqrt (p / (1 - p))) ^ 2 = 1 / (p * (1 - p)) := by
  obtain ⟨h1, h2, h3⟩ := sqrt_aux hp0 hp1
  have hq : 0 < 1 - p := by linarith
  have e : (-Real.sqrt ((1 - p) / p) - Real.sqrt (p / (1 - p))) ^ 2 =
      Real.sqrt ((1 - p) / p) * Real.sqrt ((1 - p) / p) +
        2 * (Real.sqrt (p / (1 - p)) * Real.sqrt ((1 - p) / p)) +
        Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p)) := by ring
  rw [e, h1, h2, h3]
  field_simp
  ring

/-- Möbius coefficients of a Boolean function are integers. -/
theorem mobius_isInt {g : Finset (Fin n) → ℝ} (hg : IsBoolean g) (A : Finset (Fin n)) :
    ∃ z : ℤ, mobius g A = z := by
  refine ⟨∑ B ∈ A.powerset, (-1 : ℤ) ^ (A \ B).card * (if g B = 1 then 1 else 0), ?_⟩
  unfold mobius
  push_cast
  refine sum_congr rfl fun B _ => ?_
  rcases hg B with h | h <;> simp [h]

/-- **Junta tail gap.** A Boolean `g` depending on `J` with some nonzero Fourier coefficient
above level `t` has tail weight at least `(p(1-p))^{|J|}`. -/
theorem tailWeight_ge_of_dependsOn (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ}
    {g : Finset (Fin n) → ℝ} (hg : IsBoolean g) {J : Finset (Fin n)} (hJ : DependsOn J g)
    (hne : ∃ S : Finset (Fin n), t < S.card ∧ fhat p g S ≠ 0) :
    (p * (1 - p)) ^ J.card ≤ tailWeight p t g := by
  classical
  have hq : 0 < 1 - p := by linarith
  set 𝒮 := univ.filter (fun S : Finset (Fin n) => t < S.card ∧ fhat p g S ≠ 0)
  have h𝒮 : 𝒮.Nonempty := by
    obtain ⟨S, hS⟩ := hne
    exact ⟨S, by simp [𝒮, hS]⟩
  obtain ⟨A, hA, hAmax⟩ := exists_max_image 𝒮 card h𝒮
  simp only [𝒮, mem_filter, mem_univ, true_and] at hA hAmax
  set κ := -Real.sqrt ((1 - p) / p) - Real.sqrt (p / (1 - p))
  -- the Möbius coefficient at `A` is `ĝ(A) κ^{|A|}`
  have hmob : mobius g A = fhat p g A * κ ^ A.card := by
    rw [mobius_eq_sum_fhat hp0 hp1, sum_eq_single A]
    · rw [mobius_chi_self]
    · intro S _ hSA
      by_cases hAS : A ⊆ S
      · have hss : A ⊂ S := ssubset_of_subset_of_ne hAS (Ne.symm hSA)
        have hcard : A.card < S.card := card_lt_card hss
        have : fhat p g S = 0 := by
          by_contra h0
          have := hAmax S ⟨lt_trans hA.1 hcard, h0⟩
          omega
        rw [this, zero_mul]
      · rw [mobius_chi_eq_zero hAS, mul_zero]
    · intro h; exact absurd (mem_univ A) h
  have hmob0 : mobius g A ≠ 0 := by
    rw [hmob]
    refine mul_ne_zero hA.2 (pow_ne_zero _ ?_)
    intro h0
    have := sq_mobius_chi_self hp0 hp1
    rw [show -Real.sqrt ((1 - p) / p) - Real.sqrt (p / (1 - p)) = κ from rfl, h0,
      zero_pow two_ne_zero] at this
    have : (0 : ℝ) < 1 / (p * (1 - p)) := by positivity
    linarith
  -- `A ⊆ J`
  have hAJ : A ⊆ J := by
    intro i hiA
    by_contra hiJ
    refine hmob0 (mobius_eq_zero_of_insert_invariant hiA fun B => hJ _ _ fun j hj => ?_)
    have : j ≠ i := fun h => hiJ (h ▸ hj)
    simp [this]
  -- integrality
  obtain ⟨z, hz⟩ := mobius_isInt hg A
  have hz0 : z ≠ 0 := by rintro rfl; exact hmob0 (by simp [hz])
  have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ z ^ 2 := by nlinarith [Int.one_le_abs hz0, sq_abs z]
    exact_mod_cast this
  have hkey : 1 ≤ fhat p g A ^ 2 * (1 / (p * (1 - p))) ^ A.card := by
    rw [← sq_mobius_chi_self hp0 hp1, ← pow_mul, mul_comm 2, pow_mul, ← mul_pow, ← hmob, hz]
    exact hz1
  have hpq : 0 < p * (1 - p) := by positivity
  have hpq1 : p * (1 - p) ≤ 1 := by nlinarith
  have hA2 : (p * (1 - p)) ^ A.card ≤ fhat p g A ^ 2 := by
    rw [one_div, inv_pow] at hkey
    have hpos : 0 < (p * (1 - p)) ^ A.card := pow_pos hpq _
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at hkey
    exact hkey
  have hJA : (p * (1 - p)) ^ J.card ≤ (p * (1 - p)) ^ A.card :=
    pow_le_pow_of_le_one hpq.le hpq1 (card_le_card hAJ)
  refine hJA.trans (hA2.trans ?_)
  unfold tailWeight
  exact single_le_sum (f := fun S => fhat p g S ^ 2) (fun _ _ => sq_nonneg _)
    (by simp [hA.1])

/-! ## Monotonicity of a junta close to an up-set

The paper's `δ = min_{g ∈ J_K^*} (E[g] - p^t) > 0` is justified by Lemma 2.8.1, which needs `g`
*monotone*; the Kindler–Safra junta `g` is not monotone a priori, and the paper's "assume WLOG"
does not cover it. We close the gap: a junta (on `J`) that is not an up-set is at distance
`≥ p^{2|J|} (1-p)^{|J|}` from every up-set (`muP_symmDiff_ge_of_not_upset`), a bound independent
of `n`. So for small `ε` the junta is an up-set and Lemma 2.8.1's mechanism applies. -/

/-- Mass of a cylinder: `μ_p{z : z ∩ J = a} = p^{|a|} (1-p)^{|J \ a|}` for `a ⊆ J`. -/
theorem sum_pointMass_slice {J a : Finset (Fin n)} (ha : a ⊆ J) :
    ∑ z ∈ univ.filter (fun z : Finset (Fin n) => z ∩ J = a), pointMass p z =
      p ^ a.card * (1 - p) ^ (J \ a).card := by
  rw [sum_filter]
  have hx : ∀ z : Finset (Fin n), (if z ∩ J = a then pointMass p z else 0) =
      ∏ i, (if i ∈ z then (if i ∈ J \ a then 0 else p) else (if i ∈ a then 0 else 1 - p)) := by
    intro z
    rw [pointMass_eq_prod]
    split_ifs with h
    · refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ z
      · have : i ∉ J \ a := by
          intro h'
          rw [mem_sdiff] at h'
          exact h'.2 (h ▸ mem_inter.mpr ⟨hi, h'.1⟩)
        simp [hi, this]
      · have : i ∉ a := by
          intro h'
          rw [← h] at h'
          exact hi (mem_inter.mp h').1
        simp [hi, this]
    · symm
      by_cases hs : z ∩ J ⊆ a
      · have : ¬ a ⊆ z ∩ J := fun h' => h (Subset.antisymm hs h')
        obtain ⟨i, hia, hiz⟩ := not_subset.mp this
        have hiz' : i ∉ z := fun h' => hiz (mem_inter.mpr ⟨h', ha hia⟩)
        exact prod_eq_zero (mem_univ i) (by simp [hiz', hia])
      · obtain ⟨i, hiz, hia⟩ := not_subset.mp hs
        have hiz' := mem_inter.mp hiz
        exact prod_eq_zero (mem_univ i) (by simp [hiz'.1, hiz'.2, hia])
  simp_rw [hx]
  rw [sum_cube_prod (fun i => if i ∈ a then 0 else 1 - p) (fun i => if i ∈ J \ a then 0 else p)]
  have e : ∀ i, ((if i ∈ a then (0 : ℝ) else 1 - p) + (if i ∈ J \ a then 0 else p)) =
      (if i ∈ a then p else 1) * (if i ∈ J \ a then 1 - p else 1) := by
    intro i
    by_cases h1 : i ∈ a
    · have : i ∉ J \ a := by simp [h1]
      simp [h1, this]
    · by_cases h2 : i ∈ J \ a <;> simp [h1, h2]
  simp_rw [e]
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, prod_const, prod_const]

theorem pointMass_union_ge (hp0 : 0 < p) (hp1 : p < 1) {z D : Finset (Fin n)}
    (h : Disjoint z D) : p ^ D.card * pointMass p z ≤ pointMass p (z ∪ D) := by
  unfold pointMass
  rw [card_union_of_disjoint h, pow_add]
  have hq : 0 ≤ 1 - p := by linarith
  have hzn : z.card + D.card ≤ n := by
    rw [← card_union_of_disjoint h]
    simpa using card_le_univ (z ∪ D)
  have : (1 - p) ^ (n - z.card) ≤ (1 - p) ^ (n - (z.card + D.card)) :=
    pow_le_pow_of_le_one hq (by linarith) (by omega)
  have hp : 0 ≤ p ^ z.card * p ^ D.card := by positivity
  calc p ^ D.card * (p ^ z.card * (1 - p) ^ (n - z.card))
      = (p ^ z.card * p ^ D.card) * (1 - p) ^ (n - z.card) := by ring
    _ ≤ (p ^ z.card * p ^ D.card) * (1 - p) ^ (n - (z.card + D.card)) :=
      mul_le_mul_of_nonneg_left this hp

/-- **Slice argument.** If `G` depends only on the coordinates in `J` and is not monotone
(`x ∈ G`, `x ⊆ y`, `y ∉ G`), then every up-set `F` has
`μ_p(F △ G) ≥ p^{|J|} p^{|J|} (1-p)^{|J|}`. -/
theorem muP_symmDiff_ge_of_not_upset (hp0 : 0 < p) (hp1 : p < 1)
    {F G : Finset (Finset (Fin n))} (hF : IsUpset F) {J : Finset (Fin n)}
    (hG : ∀ x y : Finset (Fin n), (∀ i ∈ J, i ∈ x ↔ i ∈ y) → (x ∈ G ↔ y ∈ G))
    {x y : Finset (Fin n)} (hx : x ∈ G) (hxy : x ⊆ y) (hy : y ∉ G) :
    p ^ J.card * (p ^ J.card * (1 - p) ^ J.card) ≤ muP p (symmDiff F G) := by
  classical
  have hq : 0 < 1 - p := by linarith
  set D := (y \ x) ∩ J with hD
  set a := x ∩ J with ha
  set C := univ.filter (fun z : Finset (Fin n) => z ∩ J = a) with hC
  have hzi : ∀ z ∈ C, ∀ i ∈ J, (i ∈ z ↔ i ∈ x) := by
    intro z hz i hi
    have h := congrArg (i ∈ ·) (mem_filter.mp hz).2
    simpa [ha, hi] using h
  have hCG : ∀ z ∈ C, z ∈ G := fun z hz => (hG z x (hzi z hz)).mpr hx
  have hCD : ∀ z ∈ C, z ∪ D ∉ G := by
    intro z hz hmem
    refine hy ((hG _ _ fun i hi => ?_).mp hmem)
    have h1 := hzi z hz i hi
    have h2 := @hxy i
    simp only [hD, mem_union, mem_inter, mem_sdiff, hi, and_true, h1]
    tauto
  have hdisj : ∀ z ∈ C, Disjoint z D := by
    intro z hz
    rw [disjoint_left]
    intro i hiz hiD
    simp only [hD, mem_inter, mem_sdiff] at hiD
    exact hiD.1.2 ((hzi z hz i hiD.2).mp hiz)
  set C1 := C.filter (fun z => z ∉ F)
  set C2 := C.filter (fun z => z ∪ D ∈ F)
  set P2 := C2.image (· ∪ D)
  have hinj : Set.InjOn (· ∪ D) (C2 : Set (Finset (Fin n))) := by
    intro z1 hz1 z2 hz2 h
    have h1 := hdisj z1 (mem_filter.mp hz1).1
    have h2 := hdisj z2 (mem_filter.mp hz2).1
    simp only at h
    rw [← union_sdiff_cancel_right h1, ← union_sdiff_cancel_right h2, h]
  have hsub : C1 ∪ P2 ⊆ symmDiff F G := by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · have hw' := mem_filter.mp hw
      exact mem_symmDiff.mpr (Or.inr ⟨hCG w hw'.1, hw'.2⟩)
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
      have hz' := mem_filter.mp hz
      exact mem_symmDiff.mpr (Or.inl ⟨hz'.2, hCD z hz'.1⟩)
  have hdisj12 : Disjoint C1 P2 := by
    rw [disjoint_left]
    intro w hw1 hw2
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw2
    exact hCD z (mem_filter.mp hz).1 (hCG _ (mem_filter.mp hw1).1)
  have hmu : ∑ w ∈ C1, pointMass p w + ∑ z ∈ C2, pointMass p (z ∪ D) ≤
      muP p (symmDiff F G) := by
    rw [← sum_image hinj, ← sum_union hdisj12]
    exact muP_mono hp0 hp1 hsub
  have hpD : p ^ D.card ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have hpD0 : 0 ≤ p ^ D.card := by positivity
  have hC1 : p ^ D.card * ∑ w ∈ C1, pointMass p w ≤ ∑ w ∈ C1, pointMass p w := by
    have : 0 ≤ ∑ w ∈ C1, pointMass p w := sum_nonneg fun w _ => (pointMass_pos hp0 hp1 w).le
    nlinarith
  have hC2 : p ^ D.card * ∑ z ∈ C2, pointMass p z ≤ ∑ z ∈ C2, pointMass p (z ∪ D) := by
    rw [mul_sum]
    exact sum_le_sum fun z hz => pointMass_union_ge hp0 hp1 (hdisj z (mem_filter.mp hz).1)
  have hCsplit : ∑ z ∈ C, pointMass p z ≤ ∑ w ∈ C1, pointMass p w + ∑ z ∈ C2, pointMass p z := by
    rw [← sum_filter_not_add_sum_filter C (fun z => z ∈ F)]
    have : C.filter (fun z => z ∈ F) ⊆ C2 := by
      intro z hz
      have hz' := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz'.1, hF z hz'.2 _ subset_union_left⟩
    have := sum_le_sum_of_subset_of_nonneg this
      (fun z _ _ => (pointMass_pos hp0 hp1 z).le)
    linarith
  have hslice := sum_pointMass_slice (p := p) (inter_subset_right : a ⊆ J)
  have hmain : p ^ D.card * (p ^ a.card * (1 - p) ^ (J \ a).card) ≤ muP p (symmDiff F G) := by
    rw [← hslice]
    nlinarith
  have e1 : p ^ J.card ≤ p ^ D.card :=
    pow_le_pow_of_le_one hp0.le hp1.le (card_le_card inter_subset_right)
  have e2 : p ^ J.card ≤ p ^ a.card :=
    pow_le_pow_of_le_one hp0.le hp1.le (card_le_card inter_subset_right)
  have e3 : (1 - p) ^ J.card ≤ (1 - p) ^ (J \ a).card :=
    pow_le_pow_of_le_one hq.le (by linarith) (card_le_card sdiff_subset)
  refine le_trans ?_ hmain
  have h0 : 0 ≤ p ^ J.card := by positivity
  have h0' : 0 ≤ (1 - p) ^ J.card := by positivity
  gcongr

/-! ## The gap for non-umvirate low-degree up-sets -/

/-- A nonempty up-set of Fourier degree `≤ t` which is not a `t`-umvirate has measure at least
`p^t + p^t (1-p)`. This is the paper's `δ > 0`, made explicit and independent of `n` and `K`. -/
theorem muP_ge_of_not_isUmvirate (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ}
    {G : Finset (Finset (Fin n))} (hG : IsUpset G)
    (hdeg : ∀ S : Finset (Fin n), t < S.card → fhat p (indicator' G) S = 0)
    (hne : G.Nonempty) (hnot : ¬ IsUmvirate t G) : p ^ t + p ^ t * (1 - p) ≤ muP p G := by
  obtain ⟨A, hA, hAmin⟩ := exists_min_image G card hne
  obtain ⟨B, hB, -, hBt⟩ := exists_subset_mem_card_le hp0 hp1 hdeg hA
  have hAt : A.card ≤ t := (hAmin B hB).trans hBt
  have hupA : (univ.filter fun x => A ⊆ x) ⊆ G := fun x hx => hG A hA x (mem_filter.mp hx).2
  have hmuA : p ^ A.card ≤ muP p G := muP_up (p := p) A ▸ muP_mono hp0 hp1 hupA
  rcases hAt.lt_or_eq with hlt | heq
  · have h1 : p ^ t ≤ p ^ A.card * p := by
      rw [← pow_succ]; exact pow_le_pow_of_le_one hp0.le hp1.le (by omega)
    have h2 : p * (2 - p) ≤ 1 := by nlinarith [sq_nonneg (1 - p)]
    have h3 := pow_pos hp0 A.card
    nlinarith
  · have hne' : G ≠ univ.filter fun x => A ⊆ x := fun h => hnot ⟨A, heq, h⟩
    obtain ⟨x, hxG, hxA⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hupA (Ne.symm hne'))
    have hxA' : ¬ A ⊆ x := by simpa using hxA
    obtain ⟨A', hA', hA'x, hA't⟩ := exists_subset_mem_card_le hp0 hp1 hdeg hxG
    have hA'card : A'.card = t := le_antisymm hA't (heq ▸ hAmin A' hA')
    have hAA' : t + 1 ≤ (A ∪ A').card := by
      by_contra hc
      have h1 : A' = A ∪ A' :=
        eq_of_subset_of_card_le subset_union_right (by omega)
      exact hxA' ((h1 ▸ subset_union_left : A ⊆ A').trans hA'x)
    have hupA' : (univ.filter fun x => A' ⊆ x) ⊆ G :=
      fun x hx => hG A' hA' x (mem_filter.mp hx).2
    have hinter : (univ.filter fun x => A ⊆ x) ∩ (univ.filter fun x => A' ⊆ x) =
        univ.filter fun x => A ∪ A' ⊆ x := by
      ext x; simp [union_subset_iff]
    have hie : muP p ((univ.filter fun x => A ⊆ x) ∪ (univ.filter fun x => A' ⊆ x)) +
        muP p ((univ.filter fun x => A ⊆ x) ∩ (univ.filter fun x => A' ⊆ x)) =
        muP p (univ.filter fun x => A ⊆ x) + muP p (univ.filter fun x => A' ⊆ x) :=
      sum_union_inter
    rw [hinter, muP_up, muP_up, muP_up, heq, hA'card] at hie
    have hU := muP_mono hp0 hp1 (union_subset hupA hupA')
    have h4 : p ^ (A ∪ A').card ≤ p ^ t * p := by
      rw [← pow_succ]; exact pow_le_pow_of_le_one hp0.le hp1.le hAA'
    nlinarith

/-! ## Theorem 1.6, item 3 -/

theorem indicator_filter_eq {g : Finset (Fin n) → ℝ} (hg : IsBoolean g) :
    g = indicator' (univ.filter fun x => g x = 1) := by
  funext x
  rcases hg x with h | h <;> simp [indicator', h]

/-- **Theorem 1.6 (item 3), stability** (Friedgut 2008). For `t ≥ 1` and `0 < p < 1/(t+1)` there
is a constant `c > 0`, depending only on `p` and `t`, such that for every `n ≥ t`, every
`t`-intersecting `F ⊆ {0,1}ⁿ` and every `ε` with `μ_p(F) ≥ p^t - ε`, some `t`-umvirate `B` has
`μ_p(F △ B) ≤ c ε`.

* The paper writes `μ_p(F △ B) = c ε`; the content is `≤` (and `ε ≥ 0` is automatic, from
  item 1).
* `t ≤ n` is necessary: for `n < t` there is no `t`-umvirate at all, while `F = ∅`, `ε = p^t`
  satisfies the hypotheses.
* The proof follows Lemmas 2.7 and 2.8.2 through the Kindler–Safra theorem
  (`kindler_safra_cube`, the pointwise case of `kindler_safra_cube_uniform`), with two repairs
  of the paper's Lemma 2.8.2:
  the constant `γ` is made independent of `n` by `tailWeight_ge_of_dependsOn`, and the junta
  `g`, which the paper silently treats as monotone, is shown to be an up-set for small `ε` by
  `muP_symmDiff_ge_of_not_upset` before the umvirate gap `muP_ge_of_not_isUmvirate` is used. -/
theorem stability (hp0 : 0 < p) {t : ℕ} (ht : 1 ≤ t) (hp : p < 1 / (t + 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), t ≤ n → ∀ F : Finset (Finset (Fin n)), IsTIntersecting t F →
      ∀ ε : ℝ, p ^ t - ε ≤ muP p F →
        ∃ B : Finset (Finset (Fin n)), IsUmvirate t B ∧ muP p (symmDiff F B) ≤ c * ε := by
  have hp1 := lt_one_of_lt_inv_succ hp
  have hq : 0 < 1 - p := by linarith
  obtain ⟨C, hC, hCtail⟩ := familyTailWeight_le_of_le hp0 ht hp
  obtain ⟨ε₀, hε₀, c, hc, K, hKS⟩ := kindler_safra_cube p hp0 hp1 t ht
  set γ := (p * (1 - p)) ^ K with hγ
  set η := p ^ K * (p ^ K * (1 - p) ^ K) with hη
  set δ := p ^ t * (1 - p) with hδ
  set m := min (min ε₀ γ) (min η δ) with hm
  set L := 2 * (c + 1) * (C + 1) with hL
  have hγ0 : 0 < γ := by positivity
  have hη0 : 0 < η := by positivity
  have hδ0 : 0 < δ := by positivity
  have hm0 : 0 < m := lt_min (lt_min hε₀ hγ0) (lt_min hη0 hδ0)
  have hL0 : 0 < L := by positivity
  have hmε₀ : m ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hmγ : m ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  have hmη : m ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hmδ : m ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hδpt : δ ≤ p ^ t := by
    have := pow_pos hp0 t
    rw [hδ]; nlinarith
  refine ⟨c * C + 1 + L / m, by positivity, fun n htn F hF ε hε => ?_⟩
  have hFle := muP_le_pow hp0 ht hp hF
  have hε0 : 0 ≤ ε := by linarith
  have hcf : L / m * ε ≤ (c * C + 1 + L / m) * ε := by
    have : 0 ≤ (c * C + 1) * ε := by positivity
    nlinarith
  by_cases hsmall : L * ε < m
  swap
  · -- large `ε`: any umvirate will do
    obtain ⟨B, hB, -, -⟩ := exists_extremal (p := p) htn
    refine ⟨B, hB, (muP_le_one hp0 hp1 _).trans (le_trans ?_ hcf)⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    linarith
  -- small `ε`
  have hCε : C * ε < ε₀ := by
    have : C * ε ≤ L * ε := by
      apply mul_le_mul_of_nonneg_right _ hε0
      rw [hL]; nlinarith
    linarith
  have h2 : 2 * C * ε + 2 * (c * (C * ε)) ≤ L * ε := by
    have : 2 * C + 2 * (c * C) ≤ L := by rw [hL]; nlinarith
    nlinarith
  have hcCε : c * (C * ε) + ε ≤ L * ε := by
    have : c * C + 1 ≤ L := by rw [hL]; nlinarith
    nlinarith
  -- (i) pass to the up-set closure
  set Fu := upsetOf F with hFu
  have hFuI := isTIntersecting_upsetOf hF
  have hFuU := isUpset_upsetOf F
  have hFFu := muP_mono hp0 hp1 (subset_upsetOf F) (p := p)
  have hFule := muP_le_pow hp0 ht hp hFuI
  -- (ii) Lemma 2.7
  have htail : familyTailWeight p t Fu ≤ C * ε := hCtail n Fu hFuI ε (by linarith)
  -- (iii) Kindler–Safra
  have hfB : IsBoolean (indicator' Fu) := fun x => by
    unfold indicator'; split_ifs <;> simp
  obtain ⟨g, hgB, ⟨J, hJK, hJ⟩, hdist⟩ := hKS n (indicator' Fu) hfB (C * ε) htail hCε
  set G := univ.filter fun x => g x = 1 with hG
  have hgG := indicator_filter_eq hgB
  rw [← hG] at hgG
  have hdistG : muP p (symmDiff Fu G) ≤ c * (C * ε) := by
    rw [← expect_sq_sub_indicator, ← hgG]; exact hdist
  -- (iv) `g` has no Fourier weight above `t`
  have hdeg : ∀ S : Finset (Fin n), t < S.card → fhat p (indicator' G) S = 0 := by
    intro S hS
    by_contra h0
    rw [← hgG] at h0
    have hge := tailWeight_ge_of_dependsOn hp0 hp1 hgB hJ ⟨S, hS, h0⟩
    have hle := tailWeight_le_of_close hp0 hp1 t (indicator' Fu) g
    have hKJ : (p * (1 - p)) ^ K ≤ (p * (1 - p)) ^ J.card :=
      pow_le_pow_of_le_one (by positivity) (by nlinarith) hJK
    have : tailWeight p t (indicator' Fu) = familyTailWeight p t Fu := rfl
    linarith
  -- (v) `G` is an up-set
  have hGU : IsUpset G := by
    intro x hx y hxy
    by_contra hy
    have hGJ : ∀ x y : Finset (Fin n), (∀ i ∈ J, i ∈ x ↔ i ∈ y) → (x ∈ G ↔ y ∈ G) := by
      intro x y h
      simp [hG, hJ x y h]
    have hge := muP_symmDiff_ge_of_not_upset hp0 hp1 hFuU hGJ hx hxy hy
    have hKJ : η ≤ p ^ J.card * (p ^ J.card * (1 - p) ^ J.card) := by
      rw [hη]
      have e1 : p ^ K ≤ p ^ J.card := pow_le_pow_of_le_one hp0.le hp1.le hJK
      have e3 : (1 - p) ^ K ≤ (1 - p) ^ J.card :=
        pow_le_pow_of_le_one hq.le (by linarith) hJK
      gcongr
    linarith
  -- `G` is nonempty
  have hGne : G.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hG0
    have := muP_le_add_symmDiff hp0 hp1 G Fu
    rw [hG0, symmDiff_comm] at this
    have h0 : muP p (∅ : Finset (Finset (Fin n))) = 0 := by simp [muP]
    rw [hG0] at hdistG
    linarith
  -- `G` is a `t`-umvirate
  have hGum : IsUmvirate t G := by
    by_contra hnot
    have hgap := muP_ge_of_not_isUmvirate hp0 hp1 hGU hdeg hGne hnot
    have := muP_le_add_symmDiff hp0 hp1 Fu G
    linarith
  -- (vi) conclude
  refine ⟨G, hGum, ?_⟩
  have h1 := muP_symmDiff_le_of_subset hp0 hp1 (subset_upsetOf F) G (p := p)
  have h2 := muP_upsetOf_sub (p := p) F
  rw [← hFu] at h1 h2
  have h3 : 0 ≤ L / m * ε := by positivity
  nlinarith

end

end Boolean.Friedgut
