import Mathlib

/-!
# Gauss-sum bound for additive character sums over multiplicative cosets

Let `F` be a finite field with `q = #F` elements, let `K ∣ q - 1` with `K > 0`, and put
`d := (q-1)/K`. Since `Fˣ` is cyclic of order `q-1`, it has a unique subgroup `H` of order
`d`, namely `H = {u : Fˣ | u ^ d = 1}`, and `H` has index `K`.

For a coset `a • H` and a nontrivial additive character `ψ : AddChar F ℂ` put
`η(aH, ψ) := ∑_{h ∈ aH} ψ h`. The main result of this file is the spectral estimate

    ‖η(aH, ψ)‖ ≤ (1 + (K-1) * √q) / K.

The proof is the classical one: pick a multiplicative character `χ` of exact order `K`
(its kernel on units is exactly `H`), expand the indicator of the coset by orthogonality
of the characters of the cyclic quotient `Fˣ/H`,

    1_{aH}(x) = (1/K) * ∑_{j < K} (χ^j)(a⁻¹ x),

and recognise the resulting inner sums as Gauss sums:

    K * η(aH, ψ) = ∑_{j < K} (χ^j)(a⁻¹) * gaussSum (χ^j) ψ.

The `j = 0` term is `gaussSum 1 ψ = -1` and each of the remaining `K-1` terms has norm
`√q` because `‖gaussSum ρ ψ‖ = √q` for nontrivial `ρ` and nontrivial `ψ`.

## Mathlib infrastructure reused

* `gaussSum`, `gaussSum_one_left`, `gaussSum_mul_gaussSum_eq_card`, `star_gaussSum_eq`
  (`Mathlib.NumberTheory.GaussSum`);
* `AddChar.IsPrimitive.of_ne_one`: over a *field*, every nontrivial additive character is
  primitive (`Mathlib.NumberTheory.LegendreSymbol.AddCharacter`);
* `MulChar.exists_mulChar_orderOf` together with `Complex.isPrimitiveRoot_exp`: existence of
  a multiplicative character of any order dividing `q - 1` (`Mathlib.NumberTheory.MulChar.Lemmas`);
* `MulChar.apply_mem_rootsOfUnity` / `norm_eq_one_of_mem_rootsOfUnity`: character values at
  units are roots of unity, hence of norm `1`.

## Main statements

* `PCP.DinurReingold.norm_gaussSum_eq_sqrt_card`: `‖gaussSum χ ψ‖ = √q` for `χ ≠ 1`, `ψ ≠ 1`.
* `PCP.DinurReingold.norm_cosetSum_le`: the bound, for the coset described as a fiber of `χ`.
* `PCP.DinurReingold.norm_sum_unitsCoset_le`: the same bound, for the coset `unitsCoset d a` of the
  subgroup `{u : Fˣ | u ^ d = 1}`, with no reference to characters; this is the form used by the
  fiber-power construction in `PCP.DinurReingold.Codes.Assembly`.
* `PCP.DinurReingold.card_unitsCoset`: each such coset has exactly `d = (q-1)/K` elements (the
  common block size of the coset system used by the fiber-separated power).
* `PCP.DinurReingold.mulChar_apply_eq_one_iff_pow_eq_one`: the kernel of a character of order `K`
  on `Fˣ` is exactly the group of `d`-th roots of unity.
* `PCP.DinurReingold.sum_unitsCoset_eq_sum_shift`: reindexing a coset sum as `∑_{h ∈ H} ψ (a·h)`.
-/

namespace PCP.DinurReingold
section

open Finset

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ### Norms of character values and of Gauss sums -/

/-- Values of a multiplicative character at nonzero elements of a finite field are roots of
unity, hence have norm `1`. -/
lemma norm_mulChar_apply_eq_one (χ : MulChar F ℂ) {x : F} (hx : x ≠ 0) : ‖χ x‖ = 1 := by
  classical
  have hu : IsUnit x := isUnit_iff_ne_zero.mpr hx
  have hx' : ((hu.unit : Fˣ) : F) = x := hu.unit_spec
  have : NeZero (Fintype.card Fˣ) := ⟨Fintype.card_ne_zero⟩
  have := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity hu.unit)
  rwa [MulChar.coe_equivToUnitHom, hx'] at this

/-- **Gauss sum norm.** For a nontrivial multiplicative character `χ` and a nontrivial
additive character `ψ` of a finite field `F`, `‖gaussSum χ ψ‖ = √(#F)`. -/
theorem norm_gaussSum_eq_sqrt_card {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) : ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card F) := by
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have h : gaussSum χ ψ * star (gaussSum χ ψ) = (Fintype.card F : ℂ) := by
    rw [star_gaussSum_eq]
    exact gaussSum_mul_gaussSum_eq_card hχ hprim
  have h2 : ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card F : ℝ) := by
    have := congrArg norm h
    rwa [norm_mul, norm_star, ← sq, Complex.norm_natCast] at this
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

/-! ### The coset as a fiber of a multiplicative character -/

open scoped Classical in
/-- The coset `a · ker χ`, described inside `F` as the fiber `{x | χ (a⁻¹ x) = 1}`.
Note that `0` is never a member, since `χ 0 = 0`. -/
def cosetOf (χ : MulChar F ℂ) (a : Fˣ) : Finset F :=
  Finset.univ.filter (fun x : F => χ ((a : F)⁻¹ * x) = 1)

open scoped Classical in
lemma mem_cosetOf {χ : MulChar F ℂ} {a : Fˣ} {x : F} :
    x ∈ cosetOf χ a ↔ χ ((a : F)⁻¹ * x) = 1 := by
  simp [cosetOf]

lemma ne_zero_of_mem_cosetOf {χ : MulChar F ℂ} {a : Fˣ} {x : F} (hx : x ∈ cosetOf χ a) :
    x ≠ 0 := by
  rintro rfl
  rw [mem_cosetOf, mul_zero, MulChar.map_zero] at hx
  exact zero_ne_one hx

omit [Fintype F] in
/-- Orthogonality of the characters of the cyclic group `Fˣ / ker χ`: the sum of `(χ^j) x`
over `j < orderOf χ` is `orderOf χ` on the fiber `χ x = 1` and `0` elsewhere. -/
lemma sum_pow_apply_eq_ite (χ : MulChar F ℂ) (x : F) :
    ∑ j ∈ range (orderOf χ), (χ ^ j) x = if χ x = 1 then (orderOf χ : ℂ) else 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : χ (0 : F) = 0 := MulChar.map_zero χ
    have : ∀ j ∈ range (orderOf χ), (χ ^ j) (0 : F) = 0 := fun j _ => MulChar.map_zero _
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero, ite_eq_right]
    rw [h0]
    exact zero_ne_one
  · have hu : IsUnit x := isUnit_iff_ne_zero.mpr hx
    have hx' : ((hu.unit : Fˣ) : F) = x := hu.unit_spec
    have hpow : ∀ j : ℕ, (χ ^ j) x = (χ x) ^ j := by
      intro j
      rw [← hx', MulChar.pow_apply_coe]
    have hKpow : (χ x) ^ orderOf χ = 1 := by
      rw [← hpow, pow_orderOf_eq_one, ← hx', MulChar.one_apply_coe]
    simp only [hpow]
    by_cases h : χ x = 1
    · simp [h]
    · rw [ite_eq_right h, geom_sum_eq h, hKpow, sub_self, zero_div]

/-! ### The key identity: `K · η = ∑_j χ^j(a⁻¹) · gaussSum (χ^j) ψ` -/

/-- Expanding the coset indicator by orthogonality turns `K · η(aH, ψ)` into a sum of
Gauss sums. -/
lemma card_mul_cosetSum (χ : MulChar F ℂ) (a : Fˣ) (ψ : AddChar F ℂ) :
    (orderOf χ : ℂ) * ∑ x ∈ cosetOf χ a, ψ x
      = ∑ j ∈ range (orderOf χ), (χ ^ j) ((a : F)⁻¹) * gaussSum (χ ^ j) ψ := by
  classical
  have step1 : (orderOf χ : ℂ) * ∑ x ∈ cosetOf χ a, ψ x
      = ∑ x : F, (∑ j ∈ range (orderOf χ), (χ ^ j) ((a : F)⁻¹ * x)) * ψ x := by
    rw [Finset.mul_sum]
    rw [show cosetOf χ a = Finset.univ.filter (fun x : F => χ ((a : F)⁻¹ * x) = 1) from rfl]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_pow_apply_eq_ite]
    by_cases h : χ ((a : F)⁻¹ * x) = 1 <;> simp [h]
  rw [step1]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, mul_assoc]

/-! ### Bounding the individual terms -/

/-- For `0 < j < orderOf χ` the character `χ ^ j` is nontrivial, so its Gauss sum against a
nontrivial additive character has norm `√(#F)`. -/
lemma norm_gaussSum_pow_eq_sqrt_card (χ : MulChar F ℂ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {j : ℕ}
    (hj0 : j ≠ 0) (hj : j < orderOf χ) :
    ‖gaussSum (χ ^ j) ψ‖ = Real.sqrt (Fintype.card F) :=
  norm_gaussSum_eq_sqrt_card (pow_ne_one_of_lt_orderOf hj0 hj) hψ

/-- The `j = 0` term of the expansion: `gaussSum 1 ψ = -1`. -/
lemma norm_gaussSum_pow_zero (χ : MulChar F ℂ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖gaussSum (χ ^ 0) ψ‖ = 1 := by
  rw [pow_zero, gaussSum_one_left hψ, norm_neg, norm_one]

/-- The sum of the norms of the terms in `card_mul_cosetSum` is `1 + (K-1)·√q`. -/
lemma sum_norm_terms (χ : MulChar F ℂ) (a : Fˣ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ j ∈ range (orderOf χ), ‖(χ ^ j) ((a : F)⁻¹) * gaussSum (χ ^ j) ψ‖
      = 1 + ((orderOf χ : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  have ha : ((a : F))⁻¹ ≠ 0 := inv_ne_zero (Units.ne_zero a)
  have hterm : ∀ j : ℕ, ‖(χ ^ j) ((a : F)⁻¹) * gaussSum (χ ^ j) ψ‖ = ‖gaussSum (χ ^ j) ψ‖ := by
    intro j
    rw [norm_mul, norm_mulChar_apply_eq_one _ ha, one_mul]
  simp only [hterm]
  obtain ⟨m, hm⟩ : ∃ m, orderOf χ = m + 1 := ⟨orderOf χ - 1, by have := χ.orderOf_pos; omega⟩
  rw [hm, Finset.sum_range_succ']
  have h1 : ∀ i ∈ range m, ‖gaussSum (χ ^ (i + 1)) ψ‖ = Real.sqrt (Fintype.card F) := by
    intro i hi
    exact norm_gaussSum_pow_eq_sqrt_card χ hψ (Nat.succ_ne_zero i)
      (by rw [hm]; exact Nat.succ_lt_succ (Finset.mem_range.mp hi))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    norm_gaussSum_pow_zero χ hψ]
  push_cast
  ring

/-! ### The main bound -/

/-- **Coset character-sum estimate.** For a multiplicative character `χ` of a finite field `F` of
order `K = orderOf χ`, a coset `a · ker χ` (described as the fiber `cosetOf χ a`) and a
nontrivial additive character `ψ`,
`‖∑_{h ∈ aH} ψ h‖ ≤ (1 + (K-1)·√(#F)) / K`. -/
theorem norm_cosetSum_le (χ : MulChar F ℂ) (a : Fˣ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖∑ x ∈ cosetOf χ a, ψ x‖
      ≤ (1 + ((orderOf χ : ℝ) - 1) * Real.sqrt (Fintype.card F)) / (orderOf χ : ℝ) := by
  have hK : (0 : ℝ) < (orderOf χ : ℝ) := by exact_mod_cast χ.orderOf_pos
  rw [le_div_iff₀ hK, mul_comm]
  calc (orderOf χ : ℝ) * ‖∑ x ∈ cosetOf χ a, ψ x‖
      = ‖(orderOf χ : ℂ) * ∑ x ∈ cosetOf χ a, ψ x‖ := by
        rw [norm_mul, Complex.norm_natCast]
    _ = ‖∑ j ∈ range (orderOf χ), (χ ^ j) ((a : F)⁻¹) * gaussSum (χ ^ j) ψ‖ := by
        rw [card_mul_cosetSum]
    _ ≤ ∑ j ∈ range (orderOf χ), ‖(χ ^ j) ((a : F)⁻¹) * gaussSum (χ ^ j) ψ‖ :=
        norm_sum_le _ _
    _ = 1 + ((orderOf χ : ℝ) - 1) * Real.sqrt (Fintype.card F) := sum_norm_terms χ a hψ

/-! ### Identifying the fiber of `χ` with the subgroup of `d`-th roots of unity

`Fˣ` is cyclic of order `q - 1`. If `χ` has order `K` then the kernel of `χ` on units is the
unique subgroup of order `d = (q-1)/K`, namely `{u : Fˣ | u ^ d = 1}`. -/

omit [Fintype F] in
/-- The order of `χ` equals the order of its value at a generator of `Fˣ`. -/
lemma orderOf_mulChar_apply_generator (χ : MulChar F ℂ) {g : Fˣ}
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) : orderOf (χ (g : F)) = orderOf χ := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (orderOf_dvd_of_pow_eq_one ?_)
  · rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  · rw [MulChar.eq_iff hg, MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]

/-- **The kernel of `χ` is the group of `d`-th roots of unity.** If `χ` has order `K` and
`d = (#F - 1)/K`, then for a unit `u` we have `χ u = 1` if and only if `u ^ d = 1`. -/
lemma mulChar_apply_eq_one_iff_pow_eq_one (χ : MulChar F ℂ) {K : ℕ} (hK : orderOf χ = K)
    (u : Fˣ) : χ (u : F) = 1 ↔ u ^ ((Fintype.card F - 1) / K) = 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hn : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hKn : K ∣ Fintype.card F - 1 := hK ▸ MulChar.orderOf_dvd_card_sub_one F χ
  have hKpos : 0 < K := hK ▸ χ.orderOf_pos
  set d : ℕ := (Fintype.card F - 1) / K with hd
  have hKd : K * d = Fintype.card F - 1 := Nat.mul_div_cancel' hKn
  have hdpos : 0 < d := by
    have h1 : 0 < Fintype.card F - 1 := by
      have := Fintype.one_lt_card (α := F)
      omega
    exact Nat.div_pos (Nat.le_of_dvd h1 hKn) hKpos
  -- write `u` as a power of the generator `g`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = u := mem_powers_iff_mem_zpowers.mpr (hg u)
  have hχg : orderOf (χ (g : F)) = K := hK ▸ orderOf_mulChar_apply_generator χ hg
  have hleft : χ (u : F) = 1 ↔ K ∣ m := by
    rw [← hχg, orderOf_dvd_iff_pow_eq_one, ← hm, Units.val_pow_eq_pow_val, map_pow]
  have hright : u ^ d = 1 ↔ K ∣ m := by
    rw [← hm, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hn, ← hKd]
    exact Nat.mul_dvd_mul_iff_right hdpos
  rw [hleft, hright]

/-! ### The character-free form of the bound -/

open scoped Classical in
/-- The coset `a · H` of the subgroup `H = {u : Fˣ | u ^ d = 1}` of `d`-th roots of unity
inside `Fˣ` (for `d ∣ #F - 1` this is the unique subgroup of `Fˣ` of order `d`). -/
def unitsCoset (d : ℕ) (a : Fˣ) : Finset Fˣ :=
  Finset.univ.filter (fun u : Fˣ => (a⁻¹ * u) ^ d = 1)

open scoped Classical in
lemma mem_unitsCoset {d : ℕ} {a u : Fˣ} : u ∈ unitsCoset d a ↔ (a⁻¹ * u) ^ d = 1 := by
  simp [unitsCoset]

@[simp]
lemma mem_unitsCoset_one {d : ℕ} {u : Fˣ} : u ∈ unitsCoset d (1 : Fˣ) ↔ u ^ d = 1 := by
  rw [mem_unitsCoset]; simp

/-- Reindexing a coset sum as a sum over the subgroup `H = unitsCoset d 1` itself. -/
lemma sum_unitsCoset_eq_sum_shift (d : ℕ) (a : Fˣ) (ψ : AddChar F ℂ) :
    ∑ u ∈ unitsCoset d a, ψ (u : F) = ∑ h ∈ unitsCoset d (1 : Fˣ), ψ ((a * h : Fˣ) : F) := by
  refine (Finset.sum_equiv (Equiv.mulLeft a) (fun h => ?_) (fun h _ => rfl)).symm
  simp [mem_unitsCoset]

/-- Membership in `unitsCoset d a` is membership in the coset of the subgroup
`rootsOfUnity d F` of `Fˣ`. -/
lemma mem_unitsCoset_iff_mem_rootsOfUnity {d : ℕ} {a u : Fˣ} :
    u ∈ unitsCoset d a ↔ a⁻¹ * u ∈ rootsOfUnity d F := by
  rw [mem_unitsCoset, mem_rootsOfUnity]

open scoped Classical in
/-- The fiber description of the coset agrees with the subgroup description. -/
lemma cosetOf_eq_image (χ : MulChar F ℂ) {K : ℕ} (hK : orderOf χ = K) (a : Fˣ) :
    cosetOf χ a = (unitsCoset ((Fintype.card F - 1) / K) a).image (fun u : Fˣ => (u : F)) := by
  classical
  have hcoe : ∀ u : Fˣ, ((a⁻¹ * u : Fˣ) : F) = (a : F)⁻¹ * (u : F) := by
    intro u; simp
  ext x
  constructor
  · intro hx
    have hu : IsUnit x := isUnit_iff_ne_zero.mpr (ne_zero_of_mem_cosetOf hx)
    refine Finset.mem_image.mpr ⟨hu.unit, ?_, hu.unit_spec⟩
    rw [mem_unitsCoset, ← mulChar_apply_eq_one_iff_pow_eq_one χ hK, hcoe, hu.unit_spec]
    exact mem_cosetOf.mp hx
  · intro hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_cosetOf, ← hcoe, mulChar_apply_eq_one_iff_pow_eq_one χ hK]
    exact mem_unitsCoset.mp hu

/-- **Main theorem (character-free form).** Let `F` be a finite field with `q = #F` elements,
let `K ∣ q - 1` with `0 < K`, and let `H = {u : Fˣ | u ^ ((q-1)/K) = 1}` be the subgroup of
index `K` in `Fˣ`. Then for every coset `a·H` and every nontrivial additive character `ψ`,
`‖∑_{h ∈ a·H} ψ h‖ ≤ (1 + (K-1)·√q) / K`. -/
theorem norm_sum_unitsCoset_le {K : ℕ} (hK : 0 < K) (hKdvd : K ∣ Fintype.card F - 1) (a : Fˣ)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖∑ u ∈ unitsCoset ((Fintype.card F - 1) / K) a, ψ (u : F)‖
      ≤ (1 + ((K : ℝ) - 1) * Real.sqrt (Fintype.card F)) / (K : ℝ) := by
  classical
  obtain ⟨χ, hχ⟩ :=
    MulChar.exists_mulChar_orderOf F hKdvd (Complex.isPrimitiveRoot_exp K hK.ne')
  have h := norm_cosetSum_le χ a hψ
  rw [cosetOf_eq_image χ hχ a,
    Finset.sum_image (fun x _ y _ hxy => Units.ext hxy), hχ] at h
  exact h

/-! ### The size of a coset

Specialising the expansion `card_mul_cosetSum` to the *trivial* additive character `ψ = 1`
computes the size of the coset: all Gauss sums `gaussSum (χ^j) 1` with `j ≠ 0` vanish, and the
`j = 0` term is `#Fˣ = q - 1`. -/

/-- Each coset of `ker χ` has `(q-1)/K` elements, where `K = orderOf χ`:
`#(cosetOf χ a) * K = q - 1`. -/
lemma card_cosetOf_mul_orderOf (χ : MulChar F ℂ) (a : Fˣ) :
    (cosetOf χ a).card * orderOf χ = Fintype.card F - 1 := by
  classical
  have hainv : ((a⁻¹ : Fˣ) : F) = (a : F)⁻¹ := by simp
  have h := card_mul_cosetSum χ a 1
  have hleft : ∑ x ∈ cosetOf χ a, (1 : AddChar F ℂ) x = ((cosetOf χ a).card : ℂ) := by
    simp
  have hright : ∑ j ∈ range (orderOf χ),
      (χ ^ j) ((a : F)⁻¹) * gaussSum (χ ^ j) (1 : AddChar F ℂ)
      = ((Fintype.card F - 1 : ℕ) : ℂ) := by
    obtain ⟨m, hm⟩ : ∃ m, orderOf χ = m + 1 := ⟨orderOf χ - 1, by have := χ.orderOf_pos; omega⟩
    have h1 : ∀ i ∈ range m,
        (χ ^ (i + 1)) ((a : F)⁻¹) * gaussSum (χ ^ (i + 1)) (1 : AddChar F ℂ) = 0 := by
      intro i hi
      have hne : χ ^ (i + 1) ≠ 1 :=
        pow_ne_one_of_lt_orderOf (Nat.succ_ne_zero i)
          (by rw [hm]; exact Nat.succ_lt_succ (Finset.mem_range.mp hi))
      rw [gaussSum_one_right hne, mul_zero]
    rw [hm, Finset.sum_range_succ', Finset.sum_congr rfl h1, Finset.sum_const_zero, zero_add,
      pow_zero, gaussSum_one_one, ← hainv, MulChar.one_apply_coe, one_mul,
      Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hleft, hright] at h
  have : (((cosetOf χ a).card * orderOf χ : ℕ) : ℂ) = ((Fintype.card F - 1 : ℕ) : ℂ) := by
    push_cast
    rw [mul_comm]
    exact h
  exact_mod_cast this

/-- **The coset has `d = (q-1)/K` elements**, i.e. the subgroup `H = {u | u^d = 1}` has
order `d` and index `K`. This is the common block size of the coset system used by the
fiber-separated power. -/
theorem card_unitsCoset {K : ℕ} (hK : 0 < K) (hKdvd : K ∣ Fintype.card F - 1) (a : Fˣ) :
    (unitsCoset ((Fintype.card F - 1) / K) a).card = (Fintype.card F - 1) / K := by
  classical
  obtain ⟨χ, hχ⟩ :=
    MulChar.exists_mulChar_orderOf F hKdvd (Complex.isPrimitiveRoot_exp K hK.ne')
  have himg := cosetOf_eq_image χ hχ a
  have hcard : (cosetOf χ a).card = (unitsCoset ((Fintype.card F - 1) / K) a).card := by
    rw [himg, Finset.card_image_of_injective _ Units.val_injective]
  have hmul := card_cosetOf_mul_orderOf χ a
  rw [hχ, hcard] at hmul
  exact (Nat.div_eq_of_eq_mul_left hK hmul.symm).symm

end

end
end PCP.DinurReingold
