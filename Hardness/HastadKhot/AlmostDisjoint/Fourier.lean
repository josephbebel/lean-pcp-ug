import Hardness.HastadKhot.Basic.Fourier

/-!
# The fixed-edge Fourier chain of Håstad–Khot §3.2.1

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.1, displays `(ad term)`–`(eq abc2 f')` and the two
Cauchy–Schwarz steps.

The module `Hardness.HastadKhot.Basic.Fourier` runs the analogous chain for the basic test, where
the left table is the long code `A` itself and the two right-hand query functions `g, g'` enter
separately.  In the iterated test one term of the expansion `(mod 2 expansion)` is, after fixing
all but one of each kind of query function, a sum of four terms of the shape

`B(h) · A'(f) · A''(f') · C(g, g')`      (display `(ad term)`)

with `A'`, `A''` derived (real, `±1`-valued) functions on the *left* cube and `C` a derived function
of the pair `(g, g')`.  `C` depends on both `U` and `W`, so the chain has to be redone over the
two-variable cube `BoolCube R × BoolCube R` on which `C` lives.

What is proved here, for an arbitrary projection `π : R → L`, an arbitrary right table `B`, an
arbitrary real-valued `A'`, and `A''`, `C` bounded in absolute value by `1`:

* `fhat2`, the two-variable Fourier coefficient `Ĉ_{γ,γ'}`, its expansion `fourier_expand2` and its
  Parseval identity `sum_sq_fhat2`, obtained by applying the one-variable results twice;
* `derived_inner_expansion`, displays `(eq abc1)`/`(eq abc2)`: averaging over `f`, `g` and `g'`
  collapses the four Fourier sums onto `α = π₂(β)`, `γ = β`, `γ' = β ∩ π⁻¹(f'⁻¹(−1))`, leaving
  `A''(f') ∑_β B̂_β Â'_{π₂β} Ĉ_{β,β'}`;
* `abs_derived_bias_le`, display `(eq abc2 f')` and the two Cauchy–Schwarz steps: the whole
  four-variable average is at most `(∑_β B̂_β² Â'²_{π₂β} 2^{−|π(β)|})^{1/2}` in absolute value;
* `abs_avg4_testProduct_mul_le` and `sq_avg4_testProduct_mul_le`, the resulting bound
  `2 M^{1/2}`, with `M = derivedEdgeSum` the sum above, on the four terms of `(ad term)`
  together.

The `A''` factor is never expanded: it is only used through `|A''| ≤ 1`, as in the paper
("Expanding all factors except `A''(f')` by the Fourier transform").
-/

namespace Hardness.HastadKhot

open PCP
open scoped BigOperators

noncomputable section

/-! ## Fourier analysis of a function of two cube points -/

section TwoVar

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The `γ'`-th Fourier coefficient of `C(g, ·)`, as a function of `g`. -/
def innerCoeff (C : BoolCube R → BoolCube R → ℝ) (γ' : Finset R) : BoolCube R → ℝ :=
  fun g => Boolean.Cube.fhat (C g) γ'

/-- **The two-variable Fourier coefficient** `Ĉ_{γ,γ'} = E_{g,g'}[C(g,g') χ_γ(g) χ_{γ'}(g')]`,
obtained by taking the one-variable coefficient in `g'` and then in `g`. -/
def fhat2 (C : BoolCube R → BoolCube R → ℝ) (γ γ' : Finset R) : ℝ :=
  Boolean.Cube.fhat (innerCoeff C γ') γ

theorem innerCoeff_expand (C : BoolCube R → BoolCube R → ℝ) (γ' : Finset R) (g : BoolCube R) :
    innerCoeff C γ' g = ∑ γ : Finset R, fhat2 C γ γ' * Boolean.Cube.χ γ g :=
  congrFun (Boolean.Cube.fourier_expand (innerCoeff C γ')) g

/-- **The two-variable Fourier expansion**, arranged as a one-variable expansion in `g` whose
coefficients are functions of `g'`.  This is the form the collapse over `g` uses. -/
theorem fourier_expand2 (C : BoolCube R → BoolCube R → ℝ) (g g' : BoolCube R) :
    C g g'
      = ∑ γ : Finset R, (∑ γ' : Finset R, fhat2 C γ γ' * Boolean.Cube.χ γ' g') * Boolean.Cube.χ γ g := by
  classical
  have h1 : C g g' = ∑ γ' : Finset R, innerCoeff C γ' g * Boolean.Cube.χ γ' g' :=
    congrFun (Boolean.Cube.fourier_expand (C g)) g'
  rw [h1]
  have h2 : ∀ γ' : Finset R, innerCoeff C γ' g * Boolean.Cube.χ γ' g'
      = ∑ γ : Finset R, fhat2 C γ γ' * Boolean.Cube.χ γ' g' * Boolean.Cube.χ γ g := by
    intro γ'
    rw [innerCoeff_expand, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ => by ring
  rw [Finset.sum_congr rfl fun γ' _ => h2 γ', Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ => by rw [Finset.sum_mul]

/-- **Parseval for a two-variable function**: `∑_{γ,γ'} Ĉ²_{γ,γ'} = E_{g,g'}[C(g,g')²]`. -/
theorem sum_sq_fhat2 (C : BoolCube R → BoolCube R → ℝ) :
    (∑ γ' : Finset R, ∑ γ : Finset R, fhat2 C γ γ' ^ 2)
      = Boolean.Cube.avg (ι := R) (fun g : BoolCube R =>
          Boolean.Cube.avg (ι := R) (fun g' : BoolCube R => C g g' * C g g')) := by
  classical
  have h1 : ∀ γ' : Finset R, (∑ γ : Finset R, fhat2 C γ γ' ^ 2)
      = Boolean.Cube.avg (ι := R) (fun g : BoolCube R => innerCoeff C γ' g * innerCoeff C γ' g) :=
    fun γ' => Boolean.Cube.parseval_coeffs (innerCoeff C γ')
  rw [Finset.sum_congr rfl fun γ' _ => h1 γ', ← PCP.Hastad.Fourier.cube_avg_sum]
  refine congrArg (Boolean.Cube.avg (ι := R)) (funext fun g => ?_)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Boolean.Cube.parseval_coeffs (C g))
  exact (sq (Boolean.Cube.fhat (C g) i)).symm

/-- Parseval, in the form the chain uses: the total two-variable Fourier mass of a function bounded
by `1` is at most `1`. -/
theorem sum_sq_fhat2_le_one (C : BoolCube R → BoolCube R → ℝ)
    (hC : ∀ g g' : BoolCube R, |C g g'| ≤ 1) :
    (∑ γ' : Finset R, ∑ γ : Finset R, fhat2 C γ γ' ^ 2) ≤ 1 := by
  classical
  rw [sum_sq_fhat2]
  have hpt : ∀ g : BoolCube R,
      Boolean.Cube.avg (ι := R) (fun g' : BoolCube R => C g g' * C g g') ≤ 1 := by
    intro g
    refine le_trans (Boolean.Cube.avg_le_avg (f := fun g' : BoolCube R => C g g' * C g g')
      (g := fun _ : BoolCube R => (1 : ℝ)) ?_) (le_of_eq (PCP.Hastad.Fourier.cube_avg_const 1))
    intro g'
    have h := hC g g'
    nlinarith [abs_nonneg (C g g'), sq_abs (C g g'), sq_nonneg (C g g')]
  exact le_trans (Boolean.Cube.avg_le_avg hpt) (le_of_eq (PCP.Hastad.Fourier.cube_avg_const 1))

/-- `E_x[χ_S(x) · ∑_T d_T χ_T(x)] = d_S` — the one-character case of the orthogonality collapse
`avg_sum_chi_mul_sum_chi`. -/
theorem avg_chi_mul_sum_chi (S : Finset R) (d : Finset R → ℝ) :
    Boolean.Cube.avg (ι := R) (fun x : BoolCube R =>
        Boolean.Cube.χ S x * ∑ T : Finset R, d T * Boolean.Cube.χ T x) = d S := by
  classical
  have h := avg_sum_chi_mul_sum_chi (ι := R) (κ := Unit) (fun _ => (1 : ℝ)) (fun _ => S) d
  simpa using h

end TwoVar

/-! ## The chain at a fixed question pair -/

section Chain

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The uniform average over the four query functions `(f, f', g, g')` of the basic test, at a fixed
question pair.  (`Boolean.Cube.avg` handles one cube at a time; the four cubes here are two copies of
`BoolCube L` and two of `BoolCube R`.) -/
def avg4 (F : BoolCube L → BoolCube L → BoolCube R → BoolCube R → ℝ) : ℝ :=
  Boolean.Cube.avg (ι := L) (fun f' : BoolCube L =>
    Boolean.Cube.avg (ι := L) (fun f : BoolCube L =>
      Boolean.Cube.avg (ι := R) (fun g' : BoolCube R =>
        Boolean.Cube.avg (ι := R) (fun g : BoolCube R => F f f' g g'))))

theorem avg4_congr {F G : BoolCube L → BoolCube L → BoolCube R → BoolCube R → ℝ}
    (h : ∀ f f' g g', F f f' g g' = G f f' g g') : avg4 F = avg4 G := by
  unfold avg4; simp_rw [h]

theorem avg4_add (F G : BoolCube L → BoolCube L → BoolCube R → BoolCube R → ℝ) :
    avg4 (fun f f' g g' => F f f' g g' + G f f' g g') = avg4 F + avg4 G := by
  unfold avg4; simp_rw [cube_avg_add]

theorem avg4_const_mul (c : ℝ) (F : BoolCube L → BoolCube L → BoolCube R → BoolCube R → ℝ) :
    avg4 (fun f f' g g' => c * F f f' g g') = c * avg4 F := by
  unfold avg4; simp_rw [PCP.Hastad.Fourier.cube_avg_const_mul]

/-- **Håstad–Khot, displays `(eq abc1)` and `(eq abc2)`.**

For a fixed `f'`, averaging the term `(ad term)` over `f`, `g` and `g'` collapses the four Fourier
sums: the `f`-average forces `α = π₂(β)`, the `g`-average forces `γ = β`, and the `g'`-average
forces `γ' = β ∩ π⁻¹(f'⁻¹(−1))` — the paper's `β' = restrictSet π f' β`.  What survives is

`A''(f') ∑_β B̂_β Â'_{π₂(β)} Ĉ_{β, β'}`.

Only `B` has to be a table (its sign values are what `thirdQuery` feeds); `A'`, `A''` and `C` are
arbitrary real functions, since the derived tables of §3.2.1 are products of several sign values
and it is convenient not to have to name the corresponding `Bool`-valued table. -/
theorem derived_inner_expansion (π : R → L)
    (A' A'' : BoolCube L → ℝ) (B : BoolCube R → Bool)
    (C : BoolCube R → BoolCube R → ℝ) (f' : BoolCube L) :
    Boolean.Cube.avg (ι := L) (fun f : BoolCube L =>
        Boolean.Cube.avg (ι := R) (fun g' : BoolCube R =>
          Boolean.Cube.avg (ι := R) (fun g : BoolCube R =>
            BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A'' f' * C g g')))
      = A'' f' * ∑ β : Finset R,
          Boolean.Cube.fhat (BoolCube.signEval B) β
            * Boolean.Cube.fhat A' (PCP.Fourier.parityImage π β)
            * fhat2 C β (restrictSet π f' β) := by
  classical
  set b : Finset R → ℝ := Boolean.Cube.fhat (BoolCube.signEval B) with hb
  have hBexp : ∀ x : BoolCube R,
      BoolCube.signEval B x = ∑ T : Finset R, b T * Boolean.Cube.χ T x :=
    fun x => congrFun (Boolean.Cube.fourier_expand (BoolCube.signEval B)) x
  -- The average over `g`.
  have hg : ∀ (f : BoolCube L) (g' : BoolCube R),
      Boolean.Cube.avg (ι := R) (fun g : BoolCube R =>
          BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A'' f' * C g g')
        = ∑ β : Finset R,
            (b β * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f
                * Boolean.Cube.χ (restrictSet π f' β) g' * (A' f * A'' f'))
              * (∑ γ' : Finset R, fhat2 C β γ' * Boolean.Cube.χ γ' g') := by
    intro f g'
    have hstep : ∀ g : BoolCube R,
        BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A'' f' * C g g'
          = (∑ β : Finset R,
              (b β * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f
                  * Boolean.Cube.χ (restrictSet π f' β) g' * (A' f * A'' f'))
                * Boolean.Cube.χ β g)
            * ∑ T : Finset R,
                (∑ γ' : Finset R, fhat2 C T γ' * Boolean.Cube.χ γ' g') * Boolean.Cube.χ T g := by
      intro g
      rw [fourier_expand2 C g g']
      congr 1
      rw [hBexp (thirdQuery π f f' g g'), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [chi_thirdQuery, chi_andCube_pullback]
      ring
    simp_rw [hstep]
    exact avg_sum_chi_mul_sum_chi_id _ _
  simp_rw [hg]
  -- The average over `g'`.
  have hg' : ∀ f : BoolCube L,
      Boolean.Cube.avg (ι := R) (fun g' : BoolCube R =>
          ∑ β : Finset R,
            (b β * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f
                * Boolean.Cube.χ (restrictSet π f' β) g' * (A' f * A'' f'))
              * (∑ γ' : Finset R, fhat2 C β γ' * Boolean.Cube.χ γ' g'))
        = ∑ β : Finset R,
            (b β * fhat2 C β (restrictSet π f' β) * A'' f')
              * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f * A' f := by
    intro f
    rw [PCP.Hastad.Fourier.cube_avg_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hrw : ∀ g' : BoolCube R,
        (b β * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f
              * Boolean.Cube.χ (restrictSet π f' β) g' * (A' f * A'' f'))
            * (∑ γ' : Finset R, fhat2 C β γ' * Boolean.Cube.χ γ' g')
          = (b β * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f * (A' f * A'' f'))
              * (Boolean.Cube.χ (restrictSet π f' β) g'
                  * ∑ γ' : Finset R, fhat2 C β γ' * Boolean.Cube.χ γ' g') := by
      intro g'; ring
    simp_rw [hrw]
    rw [PCP.Hastad.Fourier.cube_avg_const_mul, avg_chi_mul_sum_chi]
    ring
  simp_rw [hg']
  -- The average over `f`.
  have hAexp : ∀ f : BoolCube L, A' f = ∑ T : Finset L, Boolean.Cube.fhat A' T * Boolean.Cube.χ T f :=
    fun f => congrFun (Boolean.Cube.fourier_expand A') f
  have hf : ∀ f : BoolCube L,
      (∑ β : Finset R, b β * fhat2 C β (restrictSet π f' β) * A'' f'
          * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f * A' f)
        = (∑ β : Finset R, (b β * fhat2 C β (restrictSet π f' β) * A'' f')
              * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f)
          * ∑ T : Finset L, Boolean.Cube.fhat A' T * Boolean.Cube.χ T f := by
    intro f
    rw [← hAexp f, Finset.sum_mul]
  simp_rw [hf]
  rw [avg_sum_chi_mul_sum_chi (ι := L)
    (fun β : Finset R => b β * fhat2 C β (restrictSet π f' β) * A'' f')
    (fun β : Finset R => PCP.Fourier.parityImage π β) (Boolean.Cube.fhat A')]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

/-! ### The `f'` average: `(eq abc2 f')` and the two Cauchy–Schwarz steps -/

omit [Fintype R] [DecidableEq R] in
/-- **The distribution of `β' = β ∩ π⁻¹(f'⁻¹(−1))`.**  For *any* function `F` of a subset of `R`,
the `f'`-average of `|F(β')|` is the flat average of `|F|` over the `2^{|π(β)|}` sets
`β ∩ π⁻¹(α')`, `α' ⊆ π(β)`.

This is the first half of the paper's `(eq cs standard)` computation, isolated from the Fourier
coefficient it is applied to: `β'` depends on `f'` only through `α' = {x ∈ π(β) : f'(x) = −1}`
(`restrictSet_eq_selSet`), and `α'` is uniform on the subsets of `π(β)` (`avg_indicator_agree`). -/
theorem avg_abs_comp_restrictSet (π : R → L) (β : Finset R) (F : Finset R → ℝ) :
    Boolean.Cube.avg (ι := L) (fun f' : BoolCube L => |F (restrictSet π f' β)|)
      = (1 / 2 : ℝ) ^ (projImage π β).card
        * ∑ α ∈ (projImage π β).powerset, |F (selSet π β α)| := by
  classical
  set T : Finset L := projImage π β with hT
  have hpt : ∀ f' : BoolCube L,
      |F (restrictSet π f' β)|
        = ∑ α ∈ T.powerset,
            |F (selSet π β α)|
              * (if ∀ x ∈ T, f' x = decide (x ∈ α) then (1 : ℝ) else 0) := by
    intro f'
    have hmem : T.filter (fun x => f' x = true) ∈ T.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single (T.filter fun x => f' x = true)]
    · have hcond : ∀ x ∈ T, f' x = decide (x ∈ T.filter fun x => f' x = true) := by
        intro x hx
        cases hfx : f' x <;> simp [Finset.mem_filter, hx, hfx]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), mul_one, restrictSet_eq_selSet]
    · intro α hα hne
      have hfalse : ¬ ∀ x ∈ T, f' x = decide (x ∈ α) := by
        intro hcond
        apply hne
        have hsub : α ⊆ T := Finset.mem_powerset.mp hα
        ext x
        constructor
        · intro hx
          have hxT : x ∈ T := hsub hx
          rw [Finset.mem_filter]
          refine ⟨hxT, ?_⟩
          rw [hcond x hxT]
          simp [hx]
        · intro hx
          rw [Finset.mem_filter] at hx
          have := hcond x hx.1
          rw [hx.2] at this
          simpa using this.symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse), mul_zero]
    · intro hnot
      exact absurd hmem hnot
  simp_rw [hpt]
  rw [cube_avg_finset_sum]
  have hterm : ∀ α ∈ T.powerset,
      Boolean.Cube.avg (ι := L) (fun f' : BoolCube L =>
          |F (selSet π β α)| * (if ∀ x ∈ T, f' x = decide (x ∈ α) then (1 : ℝ) else 0))
        = (1 / 2 : ℝ) ^ T.card * |F (selSet π β α)| := by
    intro α _
    rw [PCP.Hastad.Fourier.cube_avg_const_mul]
    rw [avg_indicator_agree T (fun x => decide (x ∈ α))]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- Cauchy–Schwarz in the `√·` form used twice by the chain. -/
theorem sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, u i * v i) ≤ Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s u v
  have hnn : 0 ≤ ∑ i ∈ s, u i * v i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hu i hi) (hv i hi)
  have hu2 : (0 : ℝ) ≤ ∑ i ∈ s, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hv2 : (0 : ℝ) ≤ ∑ i ∈ s, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq hnn, Real.sqrt_mul hu2] at h

/-- **Håstad–Khot, `(eq cs standard)` for the coupled table `C`.**  The `f'`-average of
`|Ĉ_{β, β'}|` is at most `2^{−|π(β)|/2}` times the `ℓ²` mass of `Ĉ` on the sets `β ∩ π⁻¹(α')`.

Unlike `avg_abs_fhat_restrictSet_le`, the inner sum is not bounded by `1` here: the second
Cauchy–Schwarz step (over `β`) uses Parseval for the total of these sums over `β`
(`sum_selSet_fhat2_sq_le_one`). -/
theorem avg_abs_fhat2_restrictSet_le (π : R → L) (C : BoolCube R → BoolCube R → ℝ)
    (β : Finset R) :
    Boolean.Cube.avg (ι := L) (fun f' : BoolCube L => |fhat2 C β (restrictSet π f' β)|)
      ≤ Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card)
        * Real.sqrt (∑ α ∈ (projImage π β).powerset, fhat2 C β (selSet π β α) ^ 2) := by
  classical
  set T : Finset L := projImage π β with hT
  set Q : ℝ := ∑ α ∈ T.powerset, fhat2 C β (selSet π β α) ^ 2 with hQ
  have hQ0 : (0 : ℝ) ≤ Q := Finset.sum_nonneg fun α _ => sq_nonneg _
  have hcs : (∑ α ∈ T.powerset, |fhat2 C β (selSet π β α)|)
      ≤ Real.sqrt ((2 : ℝ) ^ T.card) * Real.sqrt Q := by
    have h := sum_mul_le_sqrt_mul_sqrt T.powerset (fun _ => (1 : ℝ))
      (fun α => |fhat2 C β (selSet π β α)|) (fun _ _ => zero_le_one)
      (fun α _ => abs_nonneg _)
    have hone : (∑ _α ∈ T.powerset, (1 : ℝ) ^ 2) = (2 : ℝ) ^ T.card := by
      rw [Finset.sum_congr rfl fun α _ => one_pow 2, Finset.sum_const, Finset.card_powerset,
        nsmul_eq_mul, mul_one]
      norm_num
    have habs : ∀ α : Finset L, |fhat2 C β (selSet π β α)| ^ 2
        = fhat2 C β (selSet π β α) ^ 2 := fun α => sq_abs _
    rw [Finset.sum_congr rfl fun α _ => one_mul (|fhat2 C β (selSet π β α)|), hone,
      Finset.sum_congr rfl fun α _ => habs α] at h
    exact h
  rw [avg_abs_comp_restrictSet]
  calc (1 / 2 : ℝ) ^ T.card * ∑ α ∈ T.powerset, |fhat2 C β (selSet π β α)|
      ≤ (1 / 2 : ℝ) ^ T.card * (Real.sqrt ((2 : ℝ) ^ T.card) * Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((1 / 2 : ℝ) ^ T.card * Real.sqrt ((2 : ℝ) ^ T.card)) * Real.sqrt Q := by ring
    _ = Real.sqrt ((1 / 2 : ℝ) ^ T.card) * Real.sqrt Q := by
        rw [half_pow_mul_sqrt_two_pow]

omit [Fintype L] in
/-- **Parseval for the coupled table, aggregated over `β`.**  For each `β` the sets
`β ∩ π⁻¹(α')`, `α' ⊆ π(β)`, are pairwise distinct (`selSet_injOn`), so the doubly indexed sum is
part of the full two-variable Fourier mass of `C`, which is at most `1`. -/
theorem sum_selSet_fhat2_sq_le_one (π : R → L) (C : BoolCube R → BoolCube R → ℝ)
    (hC : ∀ g g' : BoolCube R, |C g g'| ≤ 1) :
    (∑ β : Finset R, ∑ α ∈ (projImage π β).powerset, fhat2 C β (selSet π β α) ^ 2) ≤ 1 := by
  classical
  have hβ : ∀ β : Finset R,
      (∑ α ∈ (projImage π β).powerset, fhat2 C β (selSet π β α) ^ 2)
        ≤ ∑ γ' : Finset R, fhat2 C β γ' ^ 2 := by
    intro β
    have himg : (∑ α ∈ (projImage π β).powerset, fhat2 C β (selSet π β α) ^ 2)
        = ∑ S ∈ (projImage π β).powerset.image (selSet π β), fhat2 C β S ^ 2 := by
      rw [Finset.sum_image]
      intro α₁ h₁ α₂ h₂ heq
      exact selSet_injOn π β (by simpa using h₁) (by simpa using h₂) heq
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun S _ _ => sq_nonneg _)
  refine le_trans (Finset.sum_le_sum fun β _ => hβ β) ?_
  rw [Finset.sum_comm]
  exact sum_sq_fhat2_le_one C hC

/-- The right-hand side of the §3.2.1 chain at a fixed question pair:
`M = ∑_β B̂_β² Â'²_{π₂(β)} 2^{−|π(β)|}`. -/
def derivedEdgeSum (π : R → L) (A' : BoolCube L → ℝ) (B : BoolCube R → Bool) : ℝ :=
  ∑ β : Finset R,
    Boolean.Cube.fhat (BoolCube.signEval B) β ^ 2
      * Boolean.Cube.fhat A' (PCP.Fourier.parityImage π β) ^ 2
      * (1 / 2 : ℝ) ^ (projImage π β).card

theorem derivedEdgeSum_nonneg (π : R → L) (A' : BoolCube L → ℝ) (B : BoolCube R → Bool) :
    0 ≤ derivedEdgeSum π A' B :=
  Finset.sum_nonneg fun β _ => by positivity

/-- **The Fourier chain of Håstad–Khot §3.2.1, at a fixed question pair.**

For arbitrary real functions `A'`, `A''` on the left cube and `C` on the pair of right cubes, all
bounded by `1` (`A''` and `C` are `±1`-valued in the application), the four-variable average of one
term `(ad term)` obeys

`|E_{f,f',g,g'}[B(h) A'(f) A''(f') C(g,g')]| ≤ (∑_β B̂_β² Â'²_{π₂(β)} 2^{−|π(β)|})^{1/2}`.

This is the paper's chain `(eq abc1) → (eq abc2) → (eq abc2 f')` followed by the two Cauchy–Schwarz
steps: the first, over `f'`, is `avg_abs_fhat2_restrictSet_le`; the second, over `β`, pairs
`|B̂_β Â'_{π₂β}| 2^{−|π(β)|/2}` against the `ℓ²` mass of `Ĉ`, whose total is at most `1` by
Parseval (`sum_selSet_fhat2_sq_le_one`).  Note `A'` is *not* assumed bounded — only `A''` and `C`
are — since `Â'` appears squared in the conclusion. -/
theorem abs_derived_bias_le (π : R → L)
    (A' A'' : BoolCube L → ℝ) (B : BoolCube R → Bool) (C : BoolCube R → BoolCube R → ℝ)
    (hA'' : ∀ f' : BoolCube L, |A'' f'| ≤ 1) (hC : ∀ g g' : BoolCube R, |C g g'| ≤ 1) :
    |avg4 (fun f f' g g' =>
        BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A'' f' * C g g')|
      ≤ Real.sqrt (derivedEdgeSum π A' B) := by
  classical
  unfold avg4
  set b : Finset R → ℝ := Boolean.Cube.fhat (BoolCube.signEval B) with hb
  set a : Finset L → ℝ := Boolean.Cube.fhat A' with ha
  set Q : Finset R → ℝ :=
    fun β => ∑ α ∈ (projImage π β).powerset, fhat2 C β (selSet π β α) ^ 2 with hQdef
  have hQ0 : ∀ β : Finset R, 0 ≤ Q β := fun β => Finset.sum_nonneg fun α _ => sq_nonneg _
  have hrw : Boolean.Cube.avg (ι := L) (fun f' : BoolCube L =>
        Boolean.Cube.avg (ι := L) (fun f : BoolCube L =>
          Boolean.Cube.avg (ι := R) (fun g' : BoolCube R =>
            Boolean.Cube.avg (ι := R) (fun g : BoolCube R =>
              BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A'' f' * C g g'))))
      = Boolean.Cube.avg (ι := L) (fun f' : BoolCube L =>
          A'' f' * ∑ β : Finset R,
            b β * a (PCP.Fourier.parityImage π β) * fhat2 C β (restrictSet π f' β)) :=
    congrArg (Boolean.Cube.avg (ι := L)) (funext fun f' => derived_inner_expansion π A' A'' B C f')
  rw [hrw]
  -- Bound the `f'`-average termwise.
  have hpt : ∀ f' : BoolCube L,
      |A'' f' * ∑ β : Finset R,
          b β * a (PCP.Fourier.parityImage π β) * fhat2 C β (restrictSet π f' β)|
        ≤ ∑ β : Finset R,
            |b β * a (PCP.Fourier.parityImage π β)| * |fhat2 C β (restrictSet π f' β)| := by
    intro f'
    rw [abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (hA'' f')) ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun β _ => le_of_eq (abs_mul _ _)
  refine le_trans (abs_cube_avg_le _) ?_
  refine le_trans (Boolean.Cube.avg_le_avg hpt) ?_
  rw [PCP.Hastad.Fourier.cube_avg_sum]
  have hterm : ∀ β : Finset R,
      Boolean.Cube.avg (ι := L) (fun f' : BoolCube L =>
          |b β * a (PCP.Fourier.parityImage π β)| * |fhat2 C β (restrictSet π f' β)|)
        ≤ (|b β * a (PCP.Fourier.parityImage π β)|
              * Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card)) * Real.sqrt (Q β) := by
    intro β
    rw [PCP.Hastad.Fourier.cube_avg_const_mul]
    have h := avg_abs_fhat2_restrictSet_le π C β
    calc |b β * a (PCP.Fourier.parityImage π β)|
          * Boolean.Cube.avg (ι := L) (fun f' : BoolCube L => |fhat2 C β (restrictSet π f' β)|)
        ≤ |b β * a (PCP.Fourier.parityImage π β)|
            * (Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card) * Real.sqrt (Q β)) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  refine le_trans (Finset.sum_le_sum fun β _ => hterm β) ?_
  -- Cauchy–Schwarz over `β`.
  have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Finset R))
    (fun β => |b β * a (PCP.Fourier.parityImage π β)|
      * Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card))
    (fun β => Real.sqrt (Q β))
    (fun β _ => by positivity) (fun β _ => Real.sqrt_nonneg _)
  refine le_trans hcs ?_
  have hsq1 : (∑ β : Finset R, (|b β * a (PCP.Fourier.parityImage π β)|
        * Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card)) ^ 2) = derivedEdgeSum π A' B := by
    unfold derivedEdgeSum
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), mul_pow]
  have hsq2 : (∑ β : Finset R, Real.sqrt (Q β) ^ 2) ≤ 1 := by
    have hpt2 : ∀ β : Finset R, Real.sqrt (Q β) ^ 2 = Q β :=
      fun β => Real.sq_sqrt (hQ0 β)
    rw [Finset.sum_congr rfl fun β _ => hpt2 β]
    exact sum_selSet_fhat2_sq_le_one π C hC
  rw [hsq1]
  have hM0 : (0 : ℝ) ≤ derivedEdgeSum π A' B := derivedEdgeSum_nonneg π A' B
  have hs2 : Real.sqrt (∑ β : Finset R, Real.sqrt (Q β) ^ 2) ≤ 1 := by
    have := Real.sqrt_le_sqrt hsq2
    rwa [Real.sqrt_one] at this
  calc Real.sqrt (derivedEdgeSum π A' B) * Real.sqrt (∑ β : Finset R, Real.sqrt (Q β) ^ 2)
      ≤ Real.sqrt (derivedEdgeSum π A' B) * 1 :=
        mul_le_mul_of_nonneg_left hs2 (Real.sqrt_nonneg _)
    _ = Real.sqrt (derivedEdgeSum π A' B) := mul_one _

/-! ### Display `(ad term)`: the four terms of the `∧`-expansion

`Π_S`, once all but one of each kind of query function has been fixed, is
`Acc(k,k,k) · A⁽¹⁾(f) · A⁽²⁾(f') · B⁽¹⁾(g,g')`, and expanding the `∧` inside `Acc(k,k,k)` by
`x ∧ y = (1 + x + y − xy)/2` turns this into four terms of the shape `(ad term)`, each with
coefficient `±1/2` and **all with the same** `A' = A · A⁽¹⁾`; only `A''` and `C` differ.  So the
chain bounds the whole thing by `4 · (1/2) · M^{1/2} = 2 M^{1/2}`. -/

/-- **The `(ad term)` estimate.**  `|E[Acc · A⁽¹⁾(f) A⁽²⁾(f') B⁽¹⁾(g,g')]| ≤ 2 M^{1/2}`, with
`M = ∑_β B̂_β² Â'²_{π₂β} 2^{−|π(β)|}` for the derived left table `A'(f) = A(f) A⁽¹⁾(f)`.

The factor `2` is the four terms times their coefficient `1/2`; it is what makes the bound
`T_S² ≤ 4 E[M]` rather than the paper's stated `T_S² ≤ E[M]` (see `Hardness/HastadKhot/ERRATA.md` E18). -/
theorem abs_avg4_testProduct_mul_le (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (A1 A2 : BoolCube L → ℝ) (B1 : BoolCube R → BoolCube R → ℝ)
    (hA2 : ∀ f' : BoolCube L, |A2 f'| ≤ 1) (hB1 : ∀ g g' : BoolCube R, |B1 g g'| ≤ 1) :
    |avg4 (fun f f' g g' =>
        testProduct π A B f f' g g' * A1 f * A2 f' * B1 g g')|
      ≤ 2 * Real.sqrt (derivedEdgeSum π (fun f => BoolCube.signEval A f * A1 f) B) := by
  classical
  set A' : BoolCube L → ℝ := fun f => BoolCube.signEval A f * A1 f with hA'
  set A3 : BoolCube L → ℝ := fun f' => BoolCube.signEval A f' * A2 f' with hA3
  set C1 : BoolCube R → BoolCube R → ℝ :=
    fun g g' => BoolCube.signEval B g * B1 g g' with hC1
  set C2 : BoolCube R → BoolCube R → ℝ :=
    fun g g' => BoolCube.signEval B g * BoolCube.signEval B g' * B1 g g' with hC2
  set M : ℝ := derivedEdgeSum π A' B with hM
  have hA3b : ∀ f' : BoolCube L, |A3 f'| ≤ 1 := by
    intro f'
    rw [hA3, abs_mul, abs_signEval, one_mul]
    exact hA2 f'
  have hC1b : ∀ g g' : BoolCube R, |C1 g g'| ≤ 1 := by
    intro g g'
    rw [hC1, abs_mul, abs_signEval, one_mul]
    exact hB1 g g'
  have hC2b : ∀ g g' : BoolCube R, |C2 g g'| ≤ 1 := by
    intro g g'
    rw [hC2, abs_mul, abs_mul, abs_signEval, abs_signEval, one_mul, one_mul]
    exact hB1 g g'
  -- The pointwise four-term identity.
  have hpt : ∀ (f f' : BoolCube L) (g g' : BoolCube R),
      testProduct π A B f f' g g' * A1 f * A2 f' * B1 g g'
        = ((2⁻¹ : ℝ) * (BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A2 f' * C1 g g')
            + (2⁻¹ : ℝ)
              * (BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A2 f' * C2 g g'))
          + ((2⁻¹ : ℝ)
                * (BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A3 f' * C1 g g')
              + (-(2⁻¹ : ℝ))
                * (BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A3 f' * C2 g g')) := by
    intro f f' g g'
    unfold testProduct
    rw [sgn_and]
    simp only [hA', hA3, hC1, hC2, BoolCube.signEval]
    ring
  rw [avg4_congr hpt, avg4_add, avg4_add, avg4_add, avg4_const_mul, avg4_const_mul,
    avg4_const_mul, avg4_const_mul]
  have h1 := abs_derived_bias_le π A' A2 B C1 hA2 hC1b
  have h2 := abs_derived_bias_le π A' A2 B C2 hA2 hC2b
  have h3 := abs_derived_bias_le π A' A3 B C1 hA3b hC1b
  have h4 := abs_derived_bias_le π A' A3 B C2 hA3b hC2b
  set T1 := avg4 (fun (f f' : BoolCube L) (g g' : BoolCube R) =>
    BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A2 f' * C1 g g') with hT1
  set T2 := avg4 (fun (f f' : BoolCube L) (g g' : BoolCube R) =>
    BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A2 f' * C2 g g') with hT2
  set T3 := avg4 (fun (f f' : BoolCube L) (g g' : BoolCube R) =>
    BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A3 f' * C1 g g') with hT3
  set T4 := avg4 (fun (f f' : BoolCube L) (g g' : BoolCube R) =>
    BoolCube.signEval B (thirdQuery π f f' g g') * A' f * A3 f' * C2 g g') with hT4
  have b1 := abs_le.mp h1
  have b2 := abs_le.mp h2
  have b3 := abs_le.mp h3
  have b4 := abs_le.mp h4
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- **The `(ad term)` estimate, squared** — the form §3.2.1 uses:
`(E[Π_S ∣ U,W])² ≤ 4 · ∑_β B̂_β² Â'²_{π₂β} 2^{−|π(β)|}`. -/
theorem sq_avg4_testProduct_mul_le (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (A1 A2 : BoolCube L → ℝ) (B1 : BoolCube R → BoolCube R → ℝ)
    (hA2 : ∀ f' : BoolCube L, |A2 f'| ≤ 1) (hB1 : ∀ g g' : BoolCube R, |B1 g g'| ≤ 1) :
    (avg4 (fun f f' g g' => testProduct π A B f f' g g' * A1 f * A2 f' * B1 g g')) ^ 2
      ≤ 4 * derivedEdgeSum π (fun f => BoolCube.signEval A f * A1 f) B := by
  set M : ℝ := derivedEdgeSum π (fun f => BoolCube.signEval A f * A1 f) B with hM
  have hM0 : 0 ≤ M := derivedEdgeSum_nonneg _ _ _
  have h := abs_avg4_testProduct_mul_le π A B A1 A2 B1 hA2 hB1
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0
  set D := avg4 (fun (f f' : BoolCube L) (g g' : BoolCube R) =>
    testProduct π A B f f' g g' * A1 f * A2 f' * B1 g g') with hD
  have habs : |D| ≤ 2 * Real.sqrt M := h
  have h0 : (0 : ℝ) ≤ |D| := abs_nonneg _
  have : D ^ 2 = |D| ^ 2 := (sq_abs D).symm
  rw [this]
  nlinarith [Real.sqrt_nonneg M]

end Chain

end

end Hardness.HastadKhot
