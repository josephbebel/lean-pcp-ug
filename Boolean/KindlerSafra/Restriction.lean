import Boolean.Friedgut.Basics
import Boolean.Friedgut.KindlerSafraCube
import Boolean.KindlerSafra.Derivative

/-!
# Kindler–Safra on the p-biased cube: restrictions

`restrictTo J z f x = f ((x \ J) ∪ z)` freezes the coordinates in `J` to the assignment `z ⊆ J`
(coordinates in `z` are `1`), keeping the ambient cube `Finset (Fin n)`.

The file proves (a) `E f = ∑_{z ⊆ J} wt(z) E f_z` (`expect_restrict`), (b) the conditional bound
`wt(z) E (g²)_z ≤ E g²` and its consequence `E (g²)_z ≤ (min p (1-p))^{-|J|} E g²`, the Fourier
coefficients of a restriction (`fhat_restrict`), and (c) the tail bound
`tail_d(f_z) ≤ (min p (1-p))^{-|J|} tail_d(f)` (`tailWeight_restrict_le`).
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-- `f` with the coordinates in `J` frozen to `z ⊆ J`. -/
def restrictTo (J z : Finset (Fin n)) (f : Finset (Fin n) → ℝ) (x : Finset (Fin n)) : ℝ :=
  f ((x \ J) ∪ z)

/-- The `μ_p`-mass of the assignment `z` on the coordinates `J`. -/
def wt (p : ℝ) (J z : Finset (Fin n)) : ℝ := ∏ i ∈ J, if i ∈ z then p else 1 - p

/-- The `μ_p`-mass of `y` on the coordinates outside `J`. -/
def wtc (p : ℝ) (J y : Finset (Fin n)) : ℝ := ∏ i ∈ Jᶜ, if i ∈ y then p else 1 - p

theorem sum_split (J : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ x, F x = ∑ z ∈ J.powerset, ∑ y ∈ Jᶜ.powerset, F (y ∪ z) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (x ∩ J, x \ J)) (fun zy => zy.2 ∪ zy.1) ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp only [mem_product, mem_powerset]
    refine ⟨inter_subset_right, fun a ha => ?_⟩
    simp only [mem_sdiff] at ha
    simp [ha.2]
  · intro zy _; simp
  · intro x _
    simp [Finset.sdiff_union_inter]
  · intro zy hzy
    simp only [mem_product, mem_powerset] at hzy
    obtain ⟨hz, hy⟩ := hzy
    have hz' : ∀ a ∈ zy.1, a ∈ J := fun a ha => hz ha
    have hy' : ∀ a ∈ zy.2, a ∉ J := fun a ha => by simpa using hy ha
    refine Prod.ext ?_ ?_
    · ext a
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hJ⟩
        · exact absurd hJ (hy' a h)
        · exact h
      · intro h; exact ⟨Or.inr h, hz' a h⟩
    · ext a
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hJ⟩
        · exact h
        · exact absurd (hz' a h) hJ
      · intro h; exact ⟨Or.inl h, hy' a h⟩
  · intro x _
    simp [Finset.sdiff_union_inter]

theorem pointMass_split {z y J : Finset (Fin n)} (hz : z ⊆ J) (hy : y ⊆ Jᶜ) :
    pointMass p (y ∪ z) = wt p J z * wtc p J y := by
  rw [pointMass_eq_prod, ← Finset.prod_mul_prod_compl J]
  unfold wt wtc
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have : i ∈ y ∪ z ↔ i ∈ z := by
      simp only [mem_union]
      constructor
      · rintro (h | h)
        · exact absurd hi (by simpa using hy h)
        · exact h
      · exact Or.inr
    simp only [this]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have : i ∈ y ∪ z ↔ i ∈ y := by
      simp only [mem_union]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd (hz h) (by simpa using hi)
      · exact Or.inl
    simp only [this]

theorem wt_eq {z J : Finset (Fin n)} (hz : z ⊆ J) :
    wt p J z = p ^ z.card * (1 - p) ^ (J.card - z.card) := by
  unfold wt
  rw [Finset.prod_ite]
  have e1 : J.filter (fun i => i ∈ z) = z := by ext; simp; intro h; exact hz h
  have e2 : J.filter (fun i => ¬ i ∈ z) = J \ z := by ext; simp
  rw [e1, e2, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hz]

theorem sum_wt (J : Finset (Fin n)) : ∑ z ∈ J.powerset, wt p J z = 1 := by
  have h := Finset.prod_add (fun _ : Fin n => p) (fun _ : Fin n => 1 - p) J
  have h1 : ∏ _i ∈ J, (p + (1 - p)) = 1 := by simp
  have : ∑ z ∈ J.powerset, wt p J z =
      ∑ t ∈ J.powerset, (∏ _i ∈ t, p) * ∏ _i ∈ J \ t, (1 - p) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [wt_eq (mem_powerset.mp hz), Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (mem_powerset.mp hz)]
  rw [this, ← h]
  simp

theorem restrictTo_split_eq {z' y J : Finset (Fin n)} (hz : z' ⊆ J) (hy : y ⊆ Jᶜ)
    (z : Finset (Fin n)) : ((y ∪ z') \ J) ∪ z = y ∪ z := by
  have : (y ∪ z') \ J = y := by
    ext a
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, hJ⟩
      · exact h
      · exact absurd (hz h) hJ
    · intro h; exact ⟨Or.inl h, by simpa using hy h⟩
  rw [this]

theorem wtc_nonneg (hp0 : 0 < p) (hp1 : p < 1) (J y : Finset (Fin n)) : 0 ≤ wtc p J y := by
  have : 0 < 1 - p := by linarith
  unfold wtc
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

theorem wt_nonneg (hp0 : 0 < p) (hp1 : p < 1) (J z : Finset (Fin n)) : 0 ≤ wt p J z := by
  have : 0 < 1 - p := by linarith
  unfold wt
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

theorem expect_eq_split (J : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p f = ∑ z ∈ J.powerset, ∑ y ∈ Jᶜ.powerset, wt p J z * (wtc p J y * f (y ∪ z)) := by
  unfold Boolean.Friedgut.expect
  rw [sum_split J]
  refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun y hy => ?_
  rw [pointMass_split (mem_powerset.mp hz) (mem_powerset.mp hy)]
  ring

theorem expect_restrict_eq (J z : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (restrictTo J z f) = ∑ y ∈ Jᶜ.powerset, wtc p J y * f (y ∪ z) := by
  rw [expect_eq_split J]
  have : ∀ z' ∈ J.powerset, ∑ y ∈ Jᶜ.powerset, wt p J z' * (wtc p J y * restrictTo J z f (y ∪ z')) =
      wt p J z' * ∑ y ∈ Jᶜ.powerset, wtc p J y * f (y ∪ z) := by
    intro z' hz'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    unfold restrictTo
    rw [restrictTo_split_eq (mem_powerset.mp hz') (mem_powerset.mp hy)]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sum_wt, one_mul]

/-- **(a)** Conditioning on the assignment of `J`: `E f = ∑_{z ⊆ J} wt(z) E f_z`. -/
theorem expect_restrict (J : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p f = ∑ z ∈ J.powerset, wt p J z * Boolean.Friedgut.expect p (restrictTo J z f) := by
  rw [expect_eq_split J]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [expect_restrict_eq, Finset.mul_sum]

theorem expect_restrict_nonneg (hp0 : 0 < p) (hp1 : p < 1) (J z : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ Boolean.Friedgut.expect p (restrictTo J z f) := by
  rw [expect_restrict_eq]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (wtc_nonneg hp0 hp1 J y) (hf _)

/-- **(b)** The conditional bound: `wt(z) E (g²)_z ≤ E g²` for `z ⊆ J`. -/
theorem wt_mul_expect_sq_le (hp0 : 0 < p) (hp1 : p < 1) {J z : Finset (Fin n)} (hz : z ⊆ J)
    (g : Finset (Fin n) → ℝ) :
    wt p J z * Boolean.Friedgut.expect p (restrictTo J z (fun x => g x ^ 2)) ≤ Boolean.Friedgut.expect p (fun x => g x ^ 2) := by
  rw [expect_restrict J (fun x => g x ^ 2)]
  refine Finset.single_le_sum (f := fun z => wt p J z * Boolean.Friedgut.expect p (restrictTo J z (fun x => g x ^ 2)))
    (fun z' _ => mul_nonneg (wt_nonneg hp0 hp1 J z')
      (expect_restrict_nonneg hp0 hp1 J z' _ fun x => sq_nonneg _)) (mem_powerset.mpr hz)

theorem min_pow_le_wt (hp0 : 0 < p) (hp1 : p < 1) (J z : Finset (Fin n)) :
    (min p (1 - p)) ^ J.card ≤ wt p J z := by
  have hq : 0 < 1 - p := by linarith
  have hm : 0 < min p (1 - p) := lt_min hp0 hq
  unfold wt
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => hm.le) fun i _ => ?_
  split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem expect_restrict_sq_le (hp0 : 0 < p) (hp1 : p < 1) {J z : Finset (Fin n)} (hz : z ⊆ J)
    (g : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (restrictTo J z (fun x => g x ^ 2)) ≤
      ((min p (1 - p)) ^ J.card)⁻¹ * Boolean.Friedgut.expect p (fun x => g x ^ 2) := by
  have hq : 0 < 1 - p := by linarith
  have hm : 0 < min p (1 - p) := lt_min hp0 hq
  rw [le_inv_mul_iff₀ (pow_pos hm _)]
  calc (min p (1 - p)) ^ J.card * Boolean.Friedgut.expect p (restrictTo J z (fun x => g x ^ 2))
      ≤ wt p J z * Boolean.Friedgut.expect p (restrictTo J z (fun x => g x ^ 2)) :=
        mul_le_mul_of_nonneg_right (min_pow_le_wt hp0 hp1 J z)
          (expect_restrict_nonneg hp0 hp1 J z _ fun x => sq_nonneg _)
    _ ≤ _ := wt_mul_expect_sq_le hp0 hp1 hz g

/-! ### Fourier coefficients of a restriction -/

theorem chi_split (J S x z : Finset (Fin n)) (hz : z ⊆ J) :
    chi p S ((x \ J) ∪ z) = chi p (S \ J) x * chi p (S ∩ J) z := by
  have h0 : ∀ y, chi p S y = chi p (S \ J) y * chi p (S ∩ J) y := by
    intro y
    unfold chi
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S J), Finset.sdiff_union_inter]
  rw [h0]
  congr 1
  · refine chi_congr fun j hj => ?_
    have hjJ : j ∉ J := (mem_sdiff.mp hj).2
    have : j ∉ z := fun h => hjJ (hz h)
    simp [hjJ, this]
  · refine chi_congr fun j hj => ?_
    have hjJ : j ∈ J := (mem_inter.mp hj).2
    simp [hjJ]

theorem fhat_restrict (hp0 : 0 < p) (hp1 : p < 1) {J z : Finset (Fin n)} (hz : z ⊆ J)
    (f : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    fhat p (restrictTo J z f) T =
      ∑ S, if S \ J = T then fhat p f S * chi p (S ∩ J) z else 0 := by
  rw [fhat_def]
  have h1 : ∀ x, pointMass p x * (restrictTo J z f x * chi p T x) =
      ∑ S, fhat p f S * chi p (S ∩ J) z *
        (pointMass p x * (chi p (S \ J) x * chi p T x)) := by
    intro x
    unfold restrictTo
    rw [expansion hp0 hp1 f ((x \ J) ∪ z), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [chi_split J S x z hz]
    ring
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum]
  have := chi_orthonormal (n := n) hp0 hp1 (S \ J) T
  unfold inner' Boolean.Friedgut.expect at this
  rw [this]
  split_ifs <;> simp

/-! ### The tail bound -/

theorem sum_chi_sq (J z : Finset (Fin n)) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ R ∈ J.powerset, chi p R z ^ 2 ≤ ((min p (1 - p)) ^ J.card)⁻¹ := by
  have hq : 0 < 1 - p := by linarith
  have hm : 0 < min p (1 - p) := lt_min hp0 hq
  set u : Fin n → ℝ := fun i => (if i ∈ z then -Real.sqrt ((1 - p) / p)
    else Real.sqrt (p / (1 - p))) ^ 2 with hu
  have h := Finset.prod_add u (fun _ : Fin n => (1 : ℝ)) J
  have h1 : ∑ R ∈ J.powerset, chi p R z ^ 2 = ∏ i ∈ J, (u i + 1) := by
    rw [h]
    refine Finset.sum_congr rfl fun R _ => ?_
    simp only [Finset.prod_const_one, mul_one]
    unfold chi
    rw [← Finset.prod_pow]
  rw [h1]
  have h2 : ∀ i ∈ J, u i + 1 ≤ (min p (1 - p))⁻¹ := by
    intro i _
    simp only [hu]
    by_cases hi : i ∈ z
    · simp only [hi, ite_true, neg_sq]
      rw [Real.sq_sqrt (by positivity)]
      have : (1 - p) / p + 1 = 1 / p := by field_simp; ring
      rw [this, one_div]
      exact inv_anti₀ hm (min_le_left _ _)
    · simp only [hi, ite_false]
      rw [Real.sq_sqrt (by positivity)]
      have : p / (1 - p) + 1 = 1 / (1 - p) := by field_simp; ring
      rw [this, one_div]
      exact inv_anti₀ hm (min_le_right _ _)
  calc ∏ i ∈ J, (u i + 1) ≤ ∏ _i ∈ J, (min p (1 - p))⁻¹ := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) h2
        have : 0 ≤ u i := by simp only [hu]; positivity
        linarith
    _ = ((min p (1 - p)) ^ J.card)⁻¹ := by rw [Finset.prod_const, inv_pow]

/-- **(c)** the tail of a restriction is at most `(min p q)^{-|J|}` times the tail. -/
theorem tailWeight_restrict_le (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {J z : Finset (Fin n)}
    (hz : z ⊆ J) (f : Finset (Fin n) → ℝ) :
    tailWeight p d (restrictTo J z f) ≤ ((min p (1 - p)) ^ J.card)⁻¹ * tailWeight p d f := by
  set A : Finset (Finset (Fin n)) := univ.filter (fun T => d < T.card) with hA
  set fib : Finset (Fin n) → Finset (Finset (Fin n)) := fun T => univ.filter (fun S => S \ J = T)
    with hfib
  set C : ℝ := ((min p (1 - p)) ^ J.card)⁻¹ with hC
  have hC0 : 0 ≤ C := by
    have hq : 0 < 1 - p := by linarith
    have hm : 0 < min p (1 - p) := lt_min hp0 hq
    positivity
  -- fibre bound
  have hfibc : ∀ T, ∑ S ∈ fib T, chi p (S ∩ J) z ^ 2 ≤ C := by
    intro T
    refine le_trans ?_ (sum_chi_sq J z hp0 hp1)
    have hinj : Set.InjOn (fun S : Finset (Fin n) => S ∩ J) (fib T : Set (Finset (Fin n))) := by
      intro S hS S' hS' h
      simp only [hfib, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS hS'
      have e1 : S = (S \ J) ∪ (S ∩ J) := (Finset.sdiff_union_inter S J).symm
      have e2 : S' = (S' \ J) ∪ (S' ∩ J) := (Finset.sdiff_union_inter S' J).symm
      rw [e1, e2, hS, hS']
      simp only at h
      rw [h]
    rw [← Finset.sum_image (f := fun R => chi p R z ^ 2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro R hR
    simp only [mem_image] at hR
    obtain ⟨S, _, rfl⟩ := hR
    exact mem_powerset.mpr inter_subset_right
  have hT : ∀ T, fhat p (restrictTo J z f) T ^ 2 ≤ C * ∑ S ∈ fib T, fhat p f S ^ 2 := by
    intro T
    have hform : fhat p (restrictTo J z f) T = ∑ S ∈ fib T, fhat p f S * chi p (S ∩ J) z := by
      rw [fhat_restrict hp0 hp1 hz, hfib, Finset.sum_filter]
    rw [hform]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (fib T) _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hfibc T) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold tailWeight
  rw [← hA]
  calc ∑ T ∈ A, fhat p (restrictTo J z f) T ^ 2
      ≤ ∑ T ∈ A, C * ∑ S ∈ fib T, fhat p f S ^ 2 := Finset.sum_le_sum fun T _ => hT T
    _ = C * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S \ J ∈ A), fhat p f S ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun S : Finset (Fin n) => S \ J ∈ A))
          (t := A) (g := fun S => S \ J) (f := fun S => fhat p f S ^ 2)
          (fun S hS => by simpa using hS)]
        refine Finset.sum_congr rfl fun T hT' => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S
        simp only [hfib, mem_filter, mem_univ, true_and]
        constructor
        · intro h; exact ⟨h ▸ hT', h⟩
        · intro h; exact h.2
    _ ≤ C * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => d < S.card), fhat p f S ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro S hS
        simp only [hA, mem_filter, mem_univ, true_and] at hS ⊢
        exact lt_of_lt_of_le hS (Finset.card_le_card Finset.sdiff_subset)

end

end
end Boolean.KindlerSafra
