import Boolean.Cube.Basic

/-!
# The Walsh basis of the uniform cube

Orthonormality of the Walsh characters `χ S` on `Ω ι`, the Dirichlet-kernel identity
`∑_S χ_S(x) χ_S(y) = 2^|ι| [x = y]`, Parseval–Plancherel, and the Fourier coefficient `fhat`.
-/

namespace Boolean.Cube
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign function squares to 1: `sgn(b)² = 1` for all `b : Bool`. -/
@[simp] lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

omit [DecidableEq ι] [Fintype ι]  in
/-- Walsh characters square to 1: `χ_S(x)² = 1` for all `S` and `x`. -/
lemma chi_self_prod (S : Finset ι) (x : Ω ι) : χ S x * χ S x = 1 := by
  simp only [χ]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  exact sgn_sq (x i)

/-- The average of `sgn` over both Boolean values is zero. -/
lemma sgn_avg_zero : (sgn true + sgn false) / 2 = 0 := by
  norm_num [sgn]

/-- The sum of `sgn` over both Boolean values is zero: `sgn(true) + sgn(false) = 0`. -/
lemma sgn_sum_zero : sgn true + sgn false = 0 := by
  norm_num [sgn]

omit [Fintype ι] in
/-- Product factorization: inserting an element into a finset factors the product. -/
lemma prod_insert_chi (S : Finset ι) (i : ι) (hi : i ∉ S) (x : Ω ι) :
  ∏ j ∈ insert i S, sgn (x j) = sgn (x i) * ∏ j ∈ S, sgn (x j) := by
  rw [Finset.prod_insert hi]

omit [Fintype ι] in
/-- Updating a coordinate outside `S` does not change `χ_S`. -/
lemma chi_update_nmem (S : Finset ι) (x : Ω ι) (i : ι) (b : Bool) (hi : i ∉ S) :
  χ S (Function.update x i b) = χ S x := by
  simp only [χ]
  apply Finset.prod_congr rfl
  intro j hj
  have : j ≠ i := ne_of_mem_of_not_mem hj hi
  simp [this]

omit [Fintype ι] in
/-- Summing `χ_S(x) · χ_T(x)` over both values of a coordinate `i` yields zero
when `i ∈ S` and `i ∉ T`. This is the cancellation behind orthogonality. -/
lemma sum_bool_coord_orthog (S T : Finset ι) (i : ι) (x : Ω ι)
    (hi_S : i ∈ S) (hi_T : i ∉ T) :
    (χ S (Function.update x i true) * χ T (Function.update x i true)) +
    (χ S (Function.update x i false) * χ T (Function.update x i false)) = 0 := by
  have hS : χ S (Function.update x i true) = sgn true * χ (S.erase i) x := by
    simp only [χ]
    have : S = insert i (S.erase i) := (Finset.insert_erase hi_S).symm
    conv_lhs => rw [this]
    rw [Finset.prod_insert (Finset.notMem_erase i S)]
    congr 1
    · simp only [Function.update_apply]; norm_num
    · apply Finset.prod_congr rfl
      intro j hj
      have : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [Function.update_apply, ite_eq_right this]
  have hS' : χ S (Function.update x i false) = sgn false * χ (S.erase i) x := by
    simp only [χ]
    have : S = insert i (S.erase i) := (Finset.insert_erase hi_S).symm
    conv_lhs => rw [this]
    rw [Finset.prod_insert (Finset.notMem_erase i S)]
    congr 1
    · simp only [Function.update_apply]; norm_num
    · apply Finset.prod_congr rfl
      intro j hj
      have : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [Function.update_apply, ite_eq_right this]
  have hT : χ T (Function.update x i true) = χ T x := chi_update_nmem T x i true hi_T
  have hT' : χ T (Function.update x i false) = χ T x := chi_update_nmem T x i false hi_T
  rw [hS, hS', hT, hT']
  have : sgn true * χ (S.erase i) x * χ T x + sgn false * χ (S.erase i) x * χ T x
       = (sgn true + sgn false) * (χ (S.erase i) x * χ T x) := by ring
  rw [this, sgn_sum_zero, zero_mul]

noncomputable section
open Classical

/-- The coordinate flip equivalence: toggles the `i`-th Boolean coordinate.
This is an involution on `Ω ι`. -/
def flip (i : ι) : (Ω ι) ≃ (Ω ι) where
  toFun   x := Function.update x i (!(x i))
  invFun  x := Function.update x i (!(x i))
  left_inv x := by
    funext j
    simp only [Function.update_apply]
    split_ifs with hj
    · rw [hj]
      cases x i <;> simp
    · rfl
  right_inv x := by
    funext j
    simp only [Function.update_apply]
    split_ifs with hj
    · rw [hj]
      cases x i <;> simp
    · rfl

/-- Reindexing a sum by the `flip i` involution preserves the sum. -/
lemma sum_reindex_flip (i : ι) (F : (Ω ι) → ℝ) :
  ∑ x : Ω ι, F (flip i x) = ∑ x : Ω ι, F x := by
  have : (flip i).symm = flip i := by
    ext x j
    simp only [flip]
    rfl
  rw [← this, Fintype.sum_equiv (flip i)]
  intro x
  rw [this]

/-- When `i ∈ S` and `i ∉ T`, the sum `∑_x χ_S(x) · χ_T(x)` vanishes.
The proof pairs each `x` with its flip at coordinate `i`. -/
lemma sum_pair_cancel
    (S T : Finset ι) (i : ι) (hiS : i ∈ S) (hiT : i ∉ T) :
    ∑ x : Ω ι, (χ S x * χ T x) = 0 := by
  classical
  have pair_zero :
      ∀ x : Ω ι, (χ S x * χ T x) + (χ S (flip i x) * χ T (flip i x)) = 0 := by
    intro x
    cases hxi : x i
    · -- x i = false ⇒ flip sets it to true
      have hx : x = Function.update x i false := by
        funext j
        simp only [Function.update_apply]
        split_ifs with h
        · rw [h, hxi]
        · rfl
      have hflip : flip i x = Function.update x i true := by
        simp only [flip]
        simp [hxi]
      have := sum_bool_coord_orthog S T i x hiS hiT
      conv_lhs => arg 1; rw [hx]
      rw [hflip, add_comm]
      exact this
    · -- x i = true ⇒ flip sets it to false
      have hx : x = Function.update x i true := by
        funext j
        simp only [Function.update_apply]
        split_ifs with h
        · rw [h, hxi]
        · rfl
      have hflip : flip i x = Function.update x i false := by
        simp only [flip]
        simp [hxi]
      have := sum_bool_coord_orthog S T i x hiS hiT
      conv_lhs => arg 1; rw [hx]
      rw [hflip]
      exact this
  -- sum over all x and use reindexing by `flip i`
  have hsum : ∑ x : Ω ι, ((χ S x * χ T x) + (χ S (flip i x) * χ T (flip i x))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x _
    exact pair_zero x
  -- Replace the second sum via reindexing; then 2 * (∑ F) = 0 ⇒ sum = 0
  have hreindex : ∑ x : Ω ι, χ S (flip i x) * χ T (flip i x)
                    = ∑ x : Ω ι, χ S x * χ T x :=
    sum_reindex_flip i (fun x => χ S x * χ T x)
  have two_mul_sum :
      (∑ x : Ω ι, χ S x * χ T x) + (∑ x : Ω ι, χ S (flip i x) * χ T (flip i x))
        = (2 : ℝ) * ∑ x : Ω ι, χ S x * χ T x := by
    simp [two_mul, hreindex]
  have : (2 : ℝ) * ∑ x : Ω ι, χ S x * χ T x = 0 := by
    rw [← two_mul_sum]
    convert hsum using 1
    exact Finset.sum_add_distrib.symm
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  calc ∑ x : Ω ι, χ S x * χ T x
      = (2 : ℝ)⁻¹ * (2 * ∑ x : Ω ι, χ S x * χ T x) := by field_simp
    _ = (2 : ℝ)⁻¹ * 0 := by rw [this]
    _ = 0 := by simp

end

/-- **Orthonormality of Walsh characters**: `⟪χ_S, χ_T⟫ = 1` if `S = T`, else `0`.
This is the foundation for Fourier analysis on the Boolean cube. -/
theorem chi_orthonormal
  (S T : Finset ι) :
  ip (χ S) (χ T) = if S = T then 1 else 0 := by
  classical
  by_cases h : S = T
  · subst h
    simp only [ip, avg, ite_true]
    have : ∀ x : Ω ι, χ S x * χ S x = 1 := chi_self_prod S
    simp only [this, Finset.sum_const, Finset.card_univ]
    rw [nsmul_eq_mul, mul_one, one_div]
    have hcard : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Ω ι) ≠ 0)
    field_simp [hcard]
  · -- Off-diagonal case: pick a distinguishing coordinate and apply pair cancellation
    simp only [h, ite_false, ip, avg]
    have : ∑ x : Ω ι, χ S x * χ T x = 0 := by
      -- find `i` in S \ T or T \ S
      have : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
        by_contra h_contra
        push Not at h_contra
        apply h
        ext i
        specialize h_contra i
        exact by
          by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> tauto
      rcases this with ⟨i, (hiS | hiT)⟩
      · exact sum_pair_cancel S T i hiS.left hiS.right
      · -- swap roles (symmetry)
        have := sum_pair_cancel T S i hiT.right hiT.left
        simpa [mul_comm] using this
    simp [this]


/-- The family of all Walsh characters, indexed by subsets of `ι`.
Together with `chi_orthonormal`, this forms an orthonormal basis of `Ω ι → ℝ`. -/
def χFamily : Finset ι → (Ω ι → ℝ) := fun S => χ S

omit [Fintype ι] in
/-- Combinatorial identity: `∑_{S ⊆ I} ∏_{i ∈ S} a_i = ∏_{i ∈ I} (1 + a_i)`.
This is the expansion of a product of binomials. -/
lemma sum_powerset_prod (I : Finset ι) (a : ι → ℝ) :
  ∑ S ∈ I.powerset, ∏ i ∈ S, a i = ∏ i ∈ I, (1 + a i) := by
  classical
  refine Finset.induction_on I ?h0 ?hstep
  · simp
  · intro i I hi ih
    have hi' : i ∉ I := hi
    -- split the powerset of `insert i I`
    have hdisj :
        Disjoint (I.powerset) ((I.powerset).image fun S => insert i S) := by
      -- one side never contains `i`, the other always contains `i`
      refine Finset.disjoint_left.2 ?_
      intro S hS hS'
      rcases Finset.mem_image.mp hS' with ⟨T, hT, rfl⟩
      -- `insert i T ⊆ I` would give `i ∈ I`, contradicting `hi'`.
      have : insert i T ⊆ I := by simpa [Finset.mem_powerset] using hS
      exact hi' (this (Finset.mem_insert_self i T))
    -- rewrite sum over union coming from `powerset_insert`
    have hsplit :
        ∑ S ∈ (insert i I).powerset, ∏ j ∈ S, a j
        =
        (∑ S ∈ I.powerset, ∏ j ∈ S, a j) +
        (∑ S ∈ (I.powerset).image (fun S => insert i S), ∏ j ∈ S, a j) := by
      rw [Finset.powerset_insert]
      simp [Finset.sum_union, hdisj]
    -- the `insert` map is injective on `I.powerset`
    have hinj : Set.InjOn (fun S : Finset ι => insert i S) I.powerset := by
      intro A hA B hB hEq
      -- since A,B ⊆ I and i ∉ I, we have i ∉ A,B
      have hAi : i ∉ A := by
        have hA' : A ⊆ I := by simpa [Finset.mem_powerset] using hA
        exact fun hiA => hi' (hA' hiA)
      have hBi : i ∉ B := by
        have hB' : B ⊆ I := by simpa [Finset.mem_powerset] using hB
        exact fun hiB => hi' (hB' hiB)
      -- erase is a left inverse of insert when the element is fresh
      have : (insert i A).erase i = (insert i B).erase i := by simp [hEq]
      simpa [Finset.erase_insert, hAi, hBi] using this
    -- turn the `image`-sum into a sum over `I.powerset`
    have himage :
        ∑ S ∈ (I.powerset).image (fun S => insert i S), ∏ j ∈ S, a j
        = ∑ S ∈ I.powerset, ∏ j ∈ insert i S, a j := by
      rw [Finset.sum_image hinj]
    -- multiply out the `i`-factor
    have hi_not_mem : ∀ {S}, S ∈ I.powerset → i ∉ S := by
      intro S hS
      have hSS : S ⊆ I := by simpa [Finset.mem_powerset] using hS
      exact fun hiS => hi' (hSS hiS)
    have hsecond :
        ∑ S ∈ I.powerset, ∏ j ∈ insert i S, a j
        = (a i) * ∑ S ∈ I.powerset, ∏ j ∈ S, a j := by
      trans (∑ S ∈ I.powerset, a i * ∏ j ∈ S, a j)
      · refine Finset.sum_congr rfl ?_
        intro S hS
        rw [Finset.prod_insert (hi_not_mem hS)]
      · rw [← Finset.mul_sum]
    simp [hsplit, himage, hsecond, ih, Finset.prod_insert, hi', add_comm,
           add_mul]

/-- The factor `1 + sgn(b) · sgn(c)` equals `2` when `b = c` and `0` otherwise.
This is the kernel of the Dirichlet identity on the cube. -/
lemma one_add_sgn_mul (b c : Bool) :
  1 + sgn b * sgn c = (if b = c then (2 : ℝ) else 0) := by
  cases b <;> cases c <;> simp [sgn]
  all_goals norm_num

/-- **Dirichlet kernel on the Boolean cube**: `∑_S χ_S(x) · χ_S(y) = 2^|ι|` if `x = y`, else `0`.
This identity is the Fourier-analytic expression of the delta function on the cube. -/
lemma dirichlet_kernel (x y : Ω ι) :
  ∑ S : Finset ι, χ S x * χ S y
    = if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have univ_powerset :
      ((Finset.univ : Finset ι).powerset : Finset (Finset ι))
        = (Finset.univ : Finset (Finset ι)) := by
    ext S; simp
  -- factorization: sum over subsets equals product over coordinates
  have fact :
      ∑ S ∈ (Finset.univ : Finset ι).powerset, χ S x * χ S y
        = ∏ i : ι, (1 + sgn (x i) * sgn (y i)) := by
    -- expand `χ_S(x)χ_S(y)` and apply `sum_powerset_prod`
    have hS : ∀ S : Finset ι, χ S x * χ S y = ∏ j ∈ S, (sgn (x j) * sgn (y j)) := by
      intro S
      simp only [χ]
      rw [← Finset.prod_mul_distrib]
    conv_lhs => arg 2; ext S; rw [hS S]
    exact sum_powerset_prod (Finset.univ : Finset ι) (fun i => sgn (x i) * sgn (y i))
  -- evaluate the coordinate-wise product using `one_add_sgn_mul`
  have prod_eval :
      ∏ i : ι, (1 + sgn (x i) * sgn (y i))
        = if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
    classical
    -- rewrite each factor, then analyze the product
    have heq : (fun i : ι => 1 + sgn (x i) * sgn (y i))
            = (fun i : ι => if x i = y i then (2 : ℝ) else 0) := by
      funext i; exact one_add_sgn_mul (x i) (y i)
    -- if equal, every factor is 2; else some factor is 0
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      trans (∏ i : ι, (if x i = x i then (2 : ℝ) else 0))
      · refine Finset.prod_congr rfl ?_
        intro i _
        exact congrFun heq i
      · simp only [ite_true]
        rw [Finset.prod_const, Finset.card_univ]
    · have hex : ∃ i : ι, x i ≠ y i := by
        -- if no coordinate differs, functions are equal
        by_contra h
        push Not at h
        exact hxy (funext h)
      rcases hex with ⟨i0, hi0⟩
      simp only [hxy, ite_false]
      -- one factor is 0 ⇒ the product is 0
      trans (∏ i : ι, (if x i = y i then (2 : ℝ) else 0))
      · refine Finset.prod_congr rfl ?_
        intro i _
        exact congrFun heq i
      · refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        simp [hi0]
  calc ∑ S : Finset ι, χ S x * χ S y
      = ∑ S ∈ (Finset.univ : Finset (Finset ι)), χ S x * χ S y := by simp
    _ = ∑ S ∈ (Finset.univ : Finset ι).powerset, χ S x * χ S y := by rw [← univ_powerset]
    _ = ∏ i : ι, (1 + sgn (x i) * sgn (y i)) := fact
    _ = if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := prod_eval

/-- The cardinality of the Boolean cube: `|Ω ι| = 2^|ι|`. -/
lemma card_Omega_real :
  (Fintype.card (Ω ι) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
  classical
  have hnat :
      Fintype.card (Ω ι) = (Fintype.card Bool) ^ Fintype.card ι := by
    simp [Ω]
  simp [Fintype.card_bool]

/-- **Parseval-Plancherel identity** on the Boolean cube:
`∑_S ⟪f, χ_S⟫² = ⟪f, f⟫ = 𝔼[f²]`.
The sum of squared Fourier coefficients equals the L² norm squared. -/
theorem parseval (f : Ω ι → ℝ) :
  (∑ S : Finset ι, (ip f (χ S))^2) = ip f f := by
  classical
  unfold ip avg
  have hN0 : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Ω ι) ≠ 0)
  have step :
      ∑ S : Finset ι,
        ((1 : ℝ) / Fintype.card (Ω ι) * ∑ x : Ω ι, f x * χ S x) *
        ((1 : ℝ) / Fintype.card (Ω ι) * ∑ y : Ω ι, f y * χ S y)
      =
      ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
        ∑ x : Ω ι, ∑ y : Ω ι,
          f x * f y * (∑ S : Finset ι, χ S x * χ S y) := by
    -- expand square of a sum into a double sum and reorder finite sums
    have hxy :
        ∀ S, (∑ x, f x * χ S x) * (∑ y, f y * χ S y)
             = ∑ x, ∑ y, (f x * χ S x) * (f y * χ S y) := by
      intro S; simp [Finset.mul_sum, mul_left_comm, mul_comm]
    -- pull out the scalar factor ((1/N)^2)
    have hconst :
        ∑ S : Finset ι,
          ((1 : ℝ) / Fintype.card (Ω ι)) *
          (∑ x, f x * χ S x) *
          (((1 : ℝ) / Fintype.card (Ω ι)) *
           (∑ y, f y * χ S y))
        =
        ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
        ∑ S : Finset ι, (∑ x, f x * χ S x) * (∑ y, f y * χ S y) := by
      trans (∑ S : Finset ι,
               ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 * ((∑ x, f x * χ S x) * (∑ y, f y * χ S y)))
      · refine Finset.sum_congr rfl ?_
        intro S _
        ring
      · rw [← Finset.mul_sum]
    -- commute the three finite sums (over S, x, y)
    have hreorder :
        ∑ S : Finset ι, ∑ x : Ω ι, ∑ y : Ω ι,
            (f x * χ S x) * (f y * χ S y)
        =
        ∑ x : Ω ι, ∑ y : Ω ι, ∑ S : Finset ι,
            (f x * χ S x) * (f y * χ S y) := by
      trans (∑ x : Ω ι, ∑ S : Finset ι, ∑ y : Ω ι, (f x * χ S x) * (f y * χ S y))
      · exact Finset.sum_comm
      refine Finset.sum_congr rfl ?_
      intro x _
      exact Finset.sum_comm
    calc
      _ = ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
            ∑ S : Finset ι, (∑ x, f x * χ S x) * (∑ y, f y * χ S y) := hconst
      _ = ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
            ∑ S : Finset ι, ∑ x, ∑ y, (f x * χ S x) * (f y * χ S y) := by
              simp [hxy]
      _ = ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
            ∑ x, ∑ y, ∑ S, (f x * χ S x) * (f y * χ S y) := by
              simp [hreorder]
      _ = ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
            ∑ x, ∑ y, f x * f y * (∑ S, χ S x * χ S y) := by
              simp [Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc]
  -- collapse the `S`-sum using the kernel identity
  have collapse :
      ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
        ∑ x : Ω ι, ∑ y : Ω ι, f x * f y * (∑ S : Finset ι, χ S x * χ S y)
      =
      ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
        ∑ x : Ω ι, ∑ y : Ω ι, f x * f y *
          (if x = y then (2 : ℝ) ^ Fintype.card ι else 0) := by
    refine congrArg (fun t => ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 * t) ?_
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro y _
    congr 1
    exact dirichlet_kernel x y
  -- sum over `y` leaves only the diagonal `y=x`
  have diag :
      ∑ x : Ω ι, ∑ y : Ω ι,
          f x * f y * (if x = y then (2 : ℝ) ^ Fintype.card ι else 0)
      =
      (2 : ℝ) ^ Fintype.card ι * ∑ x : Ω ι, f x * f x := by
    classical
    -- compute the inner sum for each fixed `x`
    have row :
        ∀ x : Ω ι,
          ∑ y : Ω ι, f x * f y * (if x = y then (2 : ℝ) ^ Fintype.card ι else 0)
          = (2 : ℝ) ^ Fintype.card ι * (f x * f x) := by
      intro x
      -- only `y = x` contributes
      trans (∑ y ∈ (Finset.univ : Finset (Ω ι)), if y = x then f x * f x * (2 : ℝ) ^ Fintype.card ι else 0)
      · refine Finset.sum_congr rfl ?_
        intro y _
        by_cases h : x = y
        · subst h; simp [mul_assoc]
        · simp [h, Ne.symm h]
      · trans (if x ∈ (Finset.univ : Finset (Ω ι)) then f x * f x * (2 : ℝ) ^ Fintype.card ι else 0)
        · rw [Finset.sum_ite_eq']
        · simp [Finset.mem_univ]
          ring
    simp [Finset.mul_sum, mul_comm, mul_assoc]
  -- identify `2^{|ι|}` with `|Ω ι|`
  have card_eq_two_pow :
      (Fintype.card (Ω ι) : ℝ) = (2 : ℝ) ^ Fintype.card ι := card_Omega_real
  -- final algebra: ((1/N)^2) * (2^{|ι|}) = (1/N)
  have scale :
      ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 * (2 : ℝ) ^ Fintype.card ι
      = (1 : ℝ) / Fintype.card (Ω ι) := by
    rw [← card_eq_two_pow]
    field_simp [hN0]
  calc
    ∑ S : Finset ι, ((1 : ℝ) / Fintype.card (Ω ι) * ∑ x, (fun x => f x * χ S x) x) ^ 2
        = ∑ S : Finset ι, ((1 : ℝ) / Fintype.card (Ω ι) * ∑ x, f x * χ S x) *
                          ((1 : ℝ) / Fintype.card (Ω ι) * ∑ y, f y * χ S y) := by
          refine Finset.sum_congr rfl ?_
          intro S _
          rw [sq]
    _ = ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
            ∑ x, ∑ y, f x * f y * (∑ S, χ S x * χ S y) := step
    _ = ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
            ∑ x, ∑ y, f x * f y *
              (if x = y then (2 : ℝ) ^ Fintype.card ι else 0) := collapse
    _ = ((1 : ℝ) / Fintype.card (Ω ι)) ^ 2 *
            ((2 : ℝ) ^ Fintype.card ι * ∑ x, f x * f x) := by
              rw [diag]
    _ = (1 : ℝ) / Fintype.card (Ω ι) * ∑ x, f x * f x := by
              rw [← mul_assoc, scale]
    _ = ip f f := by rfl


/-- The Fourier coefficient `f̂(S) = ⟪f, χ_S⟫` of `f` at frequency `S`. -/
noncomputable def fhat (f : Ω ι → ℝ) (S : Finset ι) : ℝ := ip f (χ S)

@[simp] lemma parseval_coeffs (f : Ω ι → ℝ) :
  (∑ S : Finset ι, (fhat f S)^2) = ip f f := by
  simpa [fhat] using parseval f

end Boolean.Cube
