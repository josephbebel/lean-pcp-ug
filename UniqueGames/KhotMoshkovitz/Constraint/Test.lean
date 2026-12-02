import UniqueGames.KhotMoshkovitz.Constraint.GeneralBoundary

/-!
# The constraint test (§5) and the small-beta proof of Lemma 5.1

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §5.

This file defines the constraint test and proves Lemma 5.1 by a truncation estimate, under the
extra restriction `β√k ≤ 1` (`lemma_5_1_smallBeta`).  The version for all `0 < β ≤ 2`,
`lemma_5_1`, is in `UniqueGames.KhotMoshkovitz.Constraint.Completion`, using the joint law of the
query pair computed in `UniqueGames.KhotMoshkovitz.Constraint.JointLaw`.

> Suppose that there is a constraint `C ⊆ [n]` of the `kLin(ℝ)` instance of the form
> `∑_{j=1}^k ε_j · b_C[j] · y_{C[j]} = 0`.  For any such constraint `C`, let `v_C` denote the unit
> vector in `ℝⁿ` that has `ε_j·b_C[j]/√k` in the position `C[j]` and zero elsewhere.
>
> **The Constraint Test for a Given Constraint `C` and Parameter `β`**
> * Pick `x, y ∈ ℝⁿ` such that both `x, y` are distributed as `𝒩ⁿ` and `y = x + βℓ v_C`,
>   `ℓ ∼ 𝒩`.  Specifically, `x, y` are picked by first selecting their common component
>   orthogonal to `v_C` and then selecting their components along `v_C` in a `(1 − β²/2)`-correlated
>   manner.
> * Reject if and only if `f(x) ≠ f(y)`.
>
> **Lemma 5.1.**  Suppose an assignment `σ : [n] → {−1,1}` is sampled from the local distribution
> on set `S` as given by the Lasserre SDP solution. … Then the average rejection probability of the
> Constraint Test (w.r.t. constraint `C`) over the choice of `σ` is at most `O(β/√k)`.

## What is formalized

`constraintPerturb` implements the *precise* (footnoted) sampling: the component of `y` along
`v_C` is a `(1 − β²/2)`-correlated partner of the component of `x` along `v_C`, and the orthogonal
components agree.  Concretely, with `P = ⟨v,x⟩` and `V = ⟨v,w⟩` for a second independent standard
Gaussian `w` (so `V ∼ N(0,1)` when `v` is a unit vector),

`y = x + (−(β²/2)·P + √(1 − (1−β²/2)²)·V) · v`,

whose `v`-component is `(1−β²/2)P + √(1−(1−β²/2)²)V` (`inner_constraintPerturb`) and whose
orthogonal part is that of `x`; `y − x` is supported on the coordinates of `C`
(`constraintPerturb_dir_eq`), as the paper requires.  The estimate below does not use that the
second query is again distributed as `𝒩ⁿ`, and this file does not prove it.

The core estimate is `constraintRejectProb_realCode_le`:

`reject ≤ 15 · β · |⟨σ, v_C⟩|`,

which is the paper's `⟨σ, y−x⟩ ∼ ⟨σ,v_C⟩·β·𝒩` computation.  Lemma 5.1 then averages it over the
local distribution using the paper's equation (10).

## The parameter restriction `β ≤ |⟨σ, v_C⟩|`

The drift term `−(β²/2)·P` is second order in `β` but couples `⟨σ,x⟩` to `⟨v,x⟩`, and the two are
*not* independent, so it is handled by truncating `|⟨σ,v⟩·P| ≤ R` and paying Chebyshev's
`⟨σ,v⟩²/R²`; optimising at `R = |⟨σ,v⟩|/β` leaves a `β²` term, which is absorbed into
`β·|⟨σ,v_C⟩|` exactly when `β ≤ |⟨σ,v_C⟩|`.  In Lemma 5.1 this becomes the hypothesis
`β√k ≤ 1`, i.e. `β ≤ 1/√k`, which the paper's regime (`β` infinitesimally small, `k` fixed)
satisfies, but which makes `lemma_5_1_smallBeta` formally weaker than the source.  Removing it
requires keeping the joint Gaussian law rather than separating drift and noise:
`UniqueGames.KhotMoshkovitz.Constraint.JointLaw` computes the law of the query pair, and
`UniqueGames.KhotMoshkovitz.Constraint.Completion` uses it to prove `lemma_5_1` for every
`0 < β ≤ 2`.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz

noncomputable section

variable {n : ℕ}

/-! ## A Chebyshev form of the truncation estimate

The Markov bound `ν{R ≤ |s|} ≤ √v/R` of `gaussianReal_abs_ge_measure_le` is too lossy for the
constraint test; the second-moment bound `v/R²` is what makes the drift term second order. -/

/-- Chebyshev's inequality for `N(0,v)`. -/
theorem gaussianReal_abs_ge_measure_le_sq (v : NNReal) {R : ℝ} (hR : 0 < R) :
    (gaussianReal 0 v).real {s : ℝ | R ≤ |s|} ≤ (v : ℝ) / R ^ 2 := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := gaussianReal 0 v) (f := fun s : ℝ => s ^ 2)
    (Filter.Eventually.of_forall (fun s => sq_nonneg s)) (integrable_sq_gaussianReal v) (R ^ 2)
  have hset : {s : ℝ | R ^ 2 ≤ s ^ 2} = {s : ℝ | R ≤ |s|} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      nlinarith [abs_nonneg s, sq_abs s, hR.le]
    · intro h
      nlinarith [abs_nonneg s, sq_abs s, hR.le]
  rw [hset] at hmarkov
  have h2 : R ^ 2 * (gaussianReal 0 v).real {s : ℝ | R ≤ |s|} ≤ (v : ℝ) :=
    le_trans hmarkov (le_of_eq (integral_sq_gaussianReal v))
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h2

/-- The truncation integral, Chebyshev form. -/
theorem integral_indicatorFst_le_sq (b : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ xw, (if R ≤ |∑ i, b i * xw.1 i| then (1 : ℝ) else 0)
        ∂((stdGaussianPi n).prod (stdGaussianPi n))
      ≤ ((linearFormVar b : NNReal) : ℝ) / R ^ 2 := by
  have hmass := integral_indicatorFst_eq_measure b R
  exact hmass.le.trans (gaussianReal_abs_ge_measure_le_sq (linearFormVar b) hR)

/-- The abstract two-factor estimate, Chebyshev form. -/
theorem integral_prodDisagree_le_sq (a b d : Fin n → ℝ) {α c R : ℝ}
    (hva : 1 ≤ ((linearFormVar a : NNReal) : ℝ)) (hα : 0 ≤ α) (hc : 0 ≤ c) (hR : 0 < R) :
    ∫ xw, prodDisagree a b d α c xw ∂((stdGaussianPi n).prod (stdGaussianPi n))
      ≤ ((linearFormVar b : NNReal) : ℝ) / R ^ 2 + 9 * (α * R)
        + 9 * c * Real.sqrt (linearFormVar d) := by
  have hind1 : Integrable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      if R ≤ |∑ i, b i * xw.1 i| then (1 : ℝ) else 0)
      ((stdGaussianPi n).prod (stdGaussianPi n)) :=
    integrable_of_measurable_bounded (measurable_indicatorFst b R) (fun z => abs_ite_one_le _)
  have hind2 : Integrable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      if distInt (∑ i, a i * xw.1 i) ≤ α * R + c * |∑ i, d i * xw.2 i| then (1 : ℝ) else 0)
      ((stdGaussianPi n).prod (stdGaussianPi n)) :=
    integrable_of_measurable_bounded (measurable_indicatorSnd a d α c R) (fun z => abs_ite_one_le _)
  have hmono : ∫ xw, prodDisagree a b d α c xw ∂((stdGaussianPi n).prod (stdGaussianPi n))
      ≤ ∫ xw, ((if R ≤ |∑ i, b i * xw.1 i| then (1 : ℝ) else 0)
          + (if distInt (∑ i, a i * xw.1 i) ≤ α * R + c * |∑ i, d i * xw.2 i| then (1 : ℝ) else 0))
        ∂((stdGaussianPi n).prod (stdGaussianPi n)) := by
    refine integral_mono (integrable_prodDisagree a b d α c) (hind1.add hind2) (fun xw => ?_)
    exact disagree_le_indicators_gen hα hc
  refine hmono.trans ?_
  rw [integral_add hind1 hind2]
  have h1 := integral_indicatorFst_le_sq b hR
  have h2 := integral_indicatorSnd_le a d hva hα hc hR.le
  linarith

/-! ## The `kLin(ℝ)` constraint layer -/

/-- A `kLin(ℝ)` constraint on `n` variables: the `k` (distinct) variables `C[j]` it involves,
together with the signs `ε_j` and polarities `b_C[j]` of the equation

`∑_{j=1}^k ε_j · b_C[j] · y_{C[j]} = 0`. -/
structure Constraint (n k : ℕ) where
  /-- The tuple `C[1], …, C[k]` of variables appearing in the constraint. -/
  idx : Fin k → Fin n
  /-- The variables of a constraint are distinct. -/
  idx_inj : Function.Injective idx
  /-- The signs `ε_j ∈ {−1, 1}`. -/
  eps : Fin k → ℝ
  eps_pm : ∀ j, eps j = 1 ∨ eps j = -1
  /-- The polarities `b_C[j] ∈ {−1, 1}`. -/
  pol : Fin k → ℝ
  pol_pm : ∀ j, pol j = 1 ∨ pol j = -1

namespace Constraint

variable {n k : ℕ}

/-- The coefficient `ε_j · b_C[j]` of the equation at position `j`. -/
def coeff (C : Constraint n k) (j : Fin k) : ℝ := C.eps j * C.pol j

theorem coeff_sq (C : Constraint n k) (j : Fin k) : (C.coeff j) ^ 2 = 1 := by
  unfold coeff
  rcases C.eps_pm j with h1 | h1 <;> rcases C.pol_pm j with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- The unnormalised direction: `ε_j·b_C[j]` in position `C[j]`, zero elsewhere. -/
def dirNum (C : Constraint n k) (i : Fin n) : ℝ :=
  ∑ j, if C.idx j = i then C.coeff j else 0

/-- The unit vector `v_C` of §5: `ε_j·b_C[j]/√k` in position `C[j]`,
zero elsewhere. -/
def dir (C : Constraint n k) (i : Fin n) : ℝ := C.dirNum i / Real.sqrt k

/-- The left-hand side `∑_j ε_j · b_C[j] · σ(C[j])` of the constraint, evaluated at `σ`. -/
def value (C : Constraint n k) (σ : Fin n → ℝ) : ℝ := ∑ j, C.coeff j * σ (C.idx j)

theorem dirNum_idx (C : Constraint n k) (j₀ : Fin k) : C.dirNum (C.idx j₀) = C.coeff j₀ := by
  unfold dirNum
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    have : C.idx j ≠ C.idx j₀ := fun h => hj (C.idx_inj h)
    simp [this]
  · simp

theorem dirNum_eq_zero (C : Constraint n k) {i : Fin n}
    (hi : i ∉ Finset.image C.idx Finset.univ) : C.dirNum i = 0 := by
  unfold dirNum
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have : C.idx j ≠ i := by
    intro h
    exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
  simp [this]

/-- Sums against `dirNum` collapse to sums over the `k` positions of the constraint. -/
theorem sum_dirNum_mul (C : Constraint n k) (g : Fin n → ℝ) :
    ∑ i, C.dirNum i * g i = ∑ j, C.coeff j * g (C.idx j) := by
  have hsub : ∑ i ∈ Finset.image C.idx Finset.univ, C.dirNum i * g i
      = ∑ i, C.dirNum i * g i := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    rw [C.dirNum_eq_zero hi, zero_mul]
  rw [← hsub, Finset.sum_image (fun a _ b _ h => C.idx_inj h)]
  exact Finset.sum_congr rfl (fun j _ => by rw [C.dirNum_idx j])

theorem sum_dirNum_sq (C : Constraint n k) : ∑ i, (C.dirNum i) ^ 2 = (k : ℝ) := by
  have hsub : ∑ i ∈ Finset.image C.idx Finset.univ, (C.dirNum i) ^ 2
      = ∑ i, (C.dirNum i) ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    rw [C.dirNum_eq_zero hi]
    norm_num
  rw [← hsub, Finset.sum_image (fun a _ b _ h => C.idx_inj h)]
  rw [Finset.sum_congr rfl (fun j _ => by rw [C.dirNum_idx j, C.coeff_sq j] :
    ∀ j ∈ Finset.univ, (C.dirNum (C.idx j)) ^ 2 = (1 : ℝ))]
  simp

/-- `v_C` is a unit vector. -/
theorem linearFormVar_dir (C : Constraint n k) (hk : 1 ≤ k) :
    ((linearFormVar C.dir : NNReal) : ℝ) = 1 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  show (∑ i, (C.dir i) ^ 2) = 1
  have hpt : ∀ i : Fin n, (C.dir i) ^ 2 = (C.dirNum i) ^ 2 / (k : ℝ) := by
    intro i
    unfold dir
    rw [div_pow, Real.sq_sqrt hk0.le]
  rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.sum_div, C.sum_dirNum_sq]
  field_simp

/-- `⟨σ, v_C⟩ = (∑_j ε_j b_C[j] σ(C[j]))/√k`. -/
theorem inner_dir (C : Constraint n k) (σ : Fin n → ℝ) :
    ∑ i, σ i * C.dir i = C.value σ / Real.sqrt k := by
  have hpt : ∀ i : Fin n, σ i * C.dir i = (C.dirNum i * σ i) / Real.sqrt k := by
    intro i
    unfold dir
    ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.sum_div, C.sum_dirNum_mul σ]
  rfl

end Constraint

/-! ## The constraint test -/

/-- The perturbation of the constraint test along the unit vector `v`: the `v`-component of `x` is
replaced by a `(1 − β²/2)`-correlated partner, built from a second independent standard Gaussian
`w`; every component orthogonal to `v` is untouched. -/
def constraintPerturb (v : Fin n → ℝ) (β : ℝ) (x w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i + (-(β ^ 2 / 2) * (∑ j, v j * x j)
    + noiseCoeff (β ^ 2 / 2) * (∑ j, v j * w j)) * v i

/-- The constraint test with parameter `β` along the direction `v` (§5). -/
def constraintRejectProb (n : ℕ) (v : Fin n → ℝ) (β : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  (1 - ∫ xw : (Fin n → ℝ) × (Fin n → ℝ), f xw.1 * f (constraintPerturb v β xw.1 xw.2)
        ∂((stdGaussianPi n).prod (stdGaussianPi n))) / 2

/-- The `v`-component of `y` is the `(1−β²/2)`-correlated partner of the `v`-component of `x`:
`⟨v, y⟩ = (1−β²/2)⟨v,x⟩ + √(1−(1−β²/2)²)⟨v,w⟩` for a unit vector `v`, as in the paper's test. -/
theorem inner_constraintPerturb (v : Fin n → ℝ) (β : ℝ) (x w : Fin n → ℝ)
    (hv : ∑ i, (v i) ^ 2 = 1) :
    (∑ i, v i * constraintPerturb v β x w i)
      = (1 - β ^ 2 / 2) * (∑ i, v i * x i)
        + noiseCoeff (β ^ 2 / 2) * (∑ i, v i * w i) := by
  set t := -(β ^ 2 / 2) * (∑ j, v j * x j) + noiseCoeff (β ^ 2 / 2) * (∑ j, v j * w j) with ht
  have hpt : ∀ i : Fin n, v i * constraintPerturb v β x w i = v i * x i + t * (v i) ^ 2 := by
    intro i
    unfold constraintPerturb
    rw [← ht]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, ← Finset.mul_sum, hv, ht]
  ring

/-- Off the direction `v` nothing moves: `y i = x i` whenever `v i = 0`. -/
theorem constraintPerturb_of_zero (v : Fin n → ℝ) (β : ℝ) (x w : Fin n → ℝ) {i : Fin n}
    (hi : v i = 0) : constraintPerturb v β x w i = x i := by
  unfold constraintPerturb
  rw [hi]
  ring

/-- The constraint test moves only the coordinates of `C`, as the paper notes
("`x, y` differ only on coordinates in `C`"). -/
theorem constraintPerturb_dir_eq {k : ℕ} (C : Constraint n k) (β : ℝ) (x w : Fin n → ℝ)
    {i : Fin n} (hi : i ∉ Finset.image C.idx Finset.univ) :
    constraintPerturb C.dir β x w i = x i := by
  refine constraintPerturb_of_zero _ _ _ _ ?_
  show C.dirNum i / Real.sqrt k = 0
  rw [C.dirNum_eq_zero hi, zero_div]

/-- The perturbed linear form, in the `prodDisagree` shape with drift and noise vectors
`m • v`, `m = ⟨σ, v⟩`. -/
theorem linearForm_constraintPerturb (v σ x w : Fin n → ℝ) (β : ℝ) :
    (∑ i, σ i * constraintPerturb v β x w i)
      = (∑ i, σ i * x i)
        - (β ^ 2 / 2) * (∑ i, ((∑ l, σ l * v l) * v i) * x i)
        + noiseCoeff (β ^ 2 / 2) * (∑ i, ((∑ l, σ l * v l) * v i) * w i) := by
  set m := ∑ l, σ l * v l with hm
  set t := -(β ^ 2 / 2) * (∑ j, v j * x j) + noiseCoeff (β ^ 2 / 2) * (∑ j, v j * w j) with ht
  have h1 : ∑ i, σ i * constraintPerturb v β x w i = (∑ i, σ i * x i) + t * m := by
    have hpt : ∀ i : Fin n, σ i * constraintPerturb v β x w i = σ i * x i + t * (σ i * v i) := by
      intro i
      unfold constraintPerturb
      rw [← ht]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, ← Finset.mul_sum, hm]
  have h2 : ∑ i, (m * v i) * x i = m * (∑ j, v j * x j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h3 : ∑ i, (m * v i) * w i = m * (∑ j, v j * w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, h2, h3, ht]
  ring

/-- Scaling a coefficient vector scales the variance of its linear form. -/
theorem linearFormVar_smul (m : ℝ) (v : Fin n → ℝ) :
    ((linearFormVar (fun i => m * v i) : NNReal) : ℝ)
      = m ^ 2 * ((linearFormVar v : NNReal) : ℝ) := by
  show (∑ i, (m * v i) ^ 2) = m ^ 2 * ∑ i, (v i) ^ 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- `(1 − ∫ f f)/2 = ∫ (1 − f f)/2` for the interval function in the `prodDisagree` shape. -/
theorem reject_eq_integral_prodDisagree (a b d : Fin n → ℝ) (α c : ℝ) :
    (1 - ∫ xw : (Fin n → ℝ) × (Fin n → ℝ), interval (∑ i, a i * xw.1 i) *
          interval ((∑ i, a i * xw.1 i) - α * (∑ i, b i * xw.1 i)
            + c * (∑ i, d i * xw.2 i))
        ∂((stdGaussianPi n).prod (stdGaussianPi n))) / 2
      = ∫ xw, prodDisagree a b d α c xw ∂((stdGaussianPi n).prod (stdGaussianPi n)) := by
  have hmeas : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      interval (∑ i, a i * xw.1 i) *
        interval ((∑ i, a i * xw.1 i) - α * (∑ i, b i * xw.1 i)
          + c * (∑ i, d i * xw.2 i))) :=
    (measurable_interval.comp (measurable_fstLinear a)).mul
      (measurable_interval.comp
        (((measurable_fstLinear a).sub ((measurable_fstLinear b).const_mul α)).add
          ((measurable_sndLinear d).const_mul c)))
  have hInt : Integrable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      interval (∑ i, a i * xw.1 i) *
        interval ((∑ i, a i * xw.1 i) - α * (∑ i, b i * xw.1 i)
          + c * (∑ i, d i * xw.2 i))) ((stdGaussianPi n).prod (stdGaussianPi n)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun xw => ?_))
    rw [Real.norm_eq_abs]
    exact abs_interval_mul_interval_le_one _ _
  unfold prodDisagree
  rw [integral_div, integral_sub (integrable_const (1 : ℝ)) hInt]
  simp

/-- The constraint test on the real code, in the `prodDisagree` normal form. -/
theorem constraintRejectProb_realCode (n : ℕ) (v σ : Fin n → ℝ) (β : ℝ) :
    constraintRejectProb n v β (realCode σ)
      = ∫ xw, prodDisagree σ (fun i => (∑ l, σ l * v l) * v i)
          (fun i => (∑ l, σ l * v l) * v i) (β ^ 2 / 2) (noiseCoeff (β ^ 2 / 2)) xw
          ∂((stdGaussianPi n).prod (stdGaussianPi n)) := by
  unfold constraintRejectProb
  rw [← reject_eq_integral_prodDisagree]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall (fun xw => ?_))
  show realCode σ xw.1 * realCode σ (constraintPerturb v β xw.1 xw.2) = _
  unfold realCode
  rw [linearForm_constraintPerturb v σ xw.1 xw.2 β]

/-! ### The core estimate -/

/-- If `σ` is orthogonal to the tested direction the constraint test never rejects. -/
theorem constraintRejectProb_realCode_of_inner_eq_zero (n : ℕ) (v σ : Fin n → ℝ) (β : ℝ)
    (hm : (∑ l, σ l * v l) = 0) : constraintRejectProb n v β (realCode σ) = 0 := by
  rw [constraintRejectProb_realCode n v σ β]
  have hzero : ∀ xw : (Fin n → ℝ) × (Fin n → ℝ),
      prodDisagree σ (fun i => (∑ l, σ l * v l) * v i) (fun i => (∑ l, σ l * v l) * v i)
        (β ^ 2 / 2) (noiseCoeff (β ^ 2 / 2)) xw = 0 := by
    intro xw
    unfold prodDisagree
    rw [hm]
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
    rw [interval_sq]
    norm_num
  simp [hzero]

theorem noiseCoeff_sq_half_le {β : ℝ} (hβ : 0 ≤ β) : noiseCoeff (β ^ 2 / 2) ≤ β := by
  unfold noiseCoeff
  have h1 : 1 - (1 - β ^ 2 / 2) ^ 2 ≤ β ^ 2 := by nlinarith [sq_nonneg (β ^ 2)]
  calc Real.sqrt (1 - (1 - β ^ 2 / 2) ^ 2) ≤ Real.sqrt (β ^ 2) := Real.sqrt_le_sqrt h1
    _ = β := Real.sqrt_sq hβ

/-- The arithmetic step of the constraint-test estimate at the truncation level `R = mm/β`. -/
theorem constraint_numeric {β mm c : ℝ} (hβ0 : 0 < β) (hβm : β ≤ mm) (hc : c ≤ β) :
    mm ^ 2 / (mm / β) ^ 2 + 9 * ((β ^ 2 / 2) * (mm / β)) + 9 * c * mm ≤ 15 * β * mm := by
  have hmm : 0 < mm := lt_of_lt_of_le hβ0 hβm
  have h1 : mm ^ 2 / (mm / β) ^ 2 = β ^ 2 := by
    field_simp
  have h2 : (β ^ 2 / 2) * (mm / β) = β * mm / 2 := by
    field_simp
  rw [h1, h2]
  nlinarith [hc, hβm, hmm, hβ0]

/-- The core estimate for the constraint test.  A real-code encoding of a `±1`
assignment fails the constraint test along a unit direction `v` with probability at most
`15 β |⟨σ, v⟩|`, in the parameter range `β ≤ |⟨σ, v⟩|`.

This is the paper's `⟨σ, y − x⟩ ∼ ⟨σ, v_C⟩ · β · 𝒩` computation: the two sums `⟨σ,x⟩`, `⟨σ,y⟩`
are spread over a band of width `Θ(√n)` and differ by `O(β|⟨σ,v⟩|)`. -/
theorem constraintRejectProb_realCode_le (n : ℕ) (v σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hv : ((linearFormVar v : NNReal) : ℝ) = 1)
    {β : ℝ} (hβ0 : 0 < β) (hβm : β ≤ |∑ l, σ l * v l|) :
    constraintRejectProb n v β (realCode σ) ≤ 15 * β * |∑ l, σ l * v l| := by
  set m := ∑ l, σ l * v l with hmdef
  have hmpos : 0 < |m| := lt_of_lt_of_le hβ0 hβm
  -- `v` is a unit vector, so `n ≥ 1`
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      subst h
      rw [show ((linearFormVar v : NNReal) : ℝ) = ∑ i, (v i) ^ 2 from rfl] at hv
      simp at hv
    · exact h
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hva : 1 ≤ ((linearFormVar σ : NNReal) : ℝ) := by
    rw [linearFormVar_of_pm σ hσ]
    simpa using hnR
  set R := |m| / β with hR
  have hRpos : 0 < R := div_pos hmpos hβ0
  have hvb : ((linearFormVar (fun i => m * v i) : NNReal) : ℝ) = m ^ 2 := by
    rw [linearFormVar_smul m v, hv, mul_one]
  rw [constraintRejectProb_realCode n v σ β]
  refine le_trans (integral_prodDisagree_le_sq σ (fun i => m * v i) (fun i => m * v i)
    hva (by positivity) (noiseCoeff_nonneg _) hRpos) ?_
  rw [hvb, Real.sqrt_sq_eq_abs, hR]
  have habs : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
  rw [habs]
  exact constraint_numeric hβ0 hβm (noiseCoeff_sq_half_le hβ0.le)

/-! ## Lemma 5.1 -/

/-- The averaged form of the core estimate: if the constraint value has magnitude at least `1`
pointwise and average magnitude at most `2` — which is what the paper's equation (10) provides —
then the average rejection probability of the constraint test is `O(β/√k)`. -/
theorem constraint_average_le {ι : Type*} [Fintype ι] {n k : ℕ} (C : Constraint n k) (hk : 1 ≤ k)
    {β : ℝ} (hβ0 : 0 < β) (hβk : β * Real.sqrt k ≤ 1)
    (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) (σ : ι → Fin n → ℝ)
    (hσ : ∀ a i, σ a i = 1 ∨ σ a i = -1)
    (hval1 : ∀ a, 1 ≤ |C.value (σ a)|)
    (hval2 : ∑ a, p a * |C.value (σ a)| ≤ 2) :
    ∑ a, p a * constraintRejectProb n C.dir β (realCode (σ a)) ≤ 30 * β / Real.sqrt k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hterm : ∀ a : ι, p a * constraintRejectProb n C.dir β (realCode (σ a))
      ≤ p a * (15 * β * (|C.value (σ a)| / Real.sqrt k)) := by
    intro a
    refine mul_le_mul_of_nonneg_left ?_ (hp a)
    have hinner : (∑ l, σ a l * C.dir l) = C.value (σ a) / Real.sqrt k := C.inner_dir (σ a)
    have habs : |∑ l, σ a l * C.dir l| = |C.value (σ a)| / Real.sqrt k := by
      rw [hinner, abs_div, abs_of_pos hsk]
    have hβm : β ≤ |∑ l, σ a l * C.dir l| := by
      rw [habs]
      rw [le_div_iff₀ hsk]
      calc β * Real.sqrt k ≤ 1 := hβk
        _ ≤ |C.value (σ a)| := hval1 a
    have := constraintRejectProb_realCode_le n C.dir (σ a) (hσ a) (C.linearFormVar_dir hk) hβ0 hβm
    rw [habs] at this
    exact this
  refine le_trans (Finset.sum_le_sum (fun a _ => hterm a)) ?_
  have hrw : ∀ a : ι, p a * (15 * β * (|C.value (σ a)| / Real.sqrt k))
      = (15 * β / Real.sqrt k) * (p a * |C.value (σ a)|) := by
    intro a
    field_simp
  rw [Finset.sum_congr rfl (fun a _ => hrw a), ← Finset.mul_sum]
  have hcoef : 0 ≤ 15 * β / Real.sqrt k := by positivity
  calc (15 * β / Real.sqrt k) * (∑ a, p a * |C.value (σ a)|)
      ≤ (15 * β / Real.sqrt k) * 2 := by
        exact mul_le_mul_of_nonneg_left hval2 hcoef
    _ = 30 * β / Real.sqrt k := by ring

/-- Lemma 5.1 of Khot–Moshkovitz, under the restriction `β√k ≤ 1`.

`σ` is drawn from the local distribution on the block `S` given by the Lasserre SDP solution; the
only property of that distribution used is the paper's equation (10) — the restriction of `σ` to
the constraint `C` is uniform over the satisfying assignments, hence

`∑_j ε_j·b_C[j]·σ(C[j]) = −1` with probability `k/(k+1)`,  ` = k` with probability `1/(k+1)`.

The Lasserre solution itself is not constructed here, so these properties are hypotheses on the
given distribution `p` (`hsupport` and `hrare` in the proof).

The version without the restriction on `β` is `lemma_5_1` in
`UniqueGames.KhotMoshkovitz.Constraint.Completion`. -/
theorem lemma_5_1_smallBeta :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n k : ℕ) (C : Constraint n k), 1 ≤ k →
        ∀ β : ℝ, 0 < β → β * Real.sqrt k ≤ 1 →
          ∀ (ι : Type) [Fintype ι] (p : ι → ℝ) (σ : ι → Fin n → ℝ),
            (∀ a, 0 ≤ p a) → (∑ a, p a = 1) →
            (∀ a i, σ a i = 1 ∨ σ a i = -1) →
            -- equation (10): the constraint value is `−1` or `k` …
            (∀ a, C.value (σ a) = -1 ∨ C.value (σ a) = (k : ℝ)) →
            -- … and the value `k` has probability at most `1/(k+1)`
            (∑ a, p a * (if C.value (σ a) = (k : ℝ) then (1 : ℝ) else 0) ≤ 1 / (k + 1)) →
              ∑ a, p a * constraintRejectProb n C.dir β (realCode (σ a))
                ≤ C₀ * β / Real.sqrt k := by
  refine ⟨30, by norm_num, ?_⟩
  intro n k C hk β hβ0 hβk ι _inst p σ hp hp1 hσ hsupport hrare
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- `|value| = 1 + (k−1)·1[value = k]`
  have hpt : ∀ a : ι, |C.value (σ a)|
      = 1 + ((k : ℝ) - 1) * (if C.value (σ a) = (k : ℝ) then (1 : ℝ) else 0) := by
    intro a
    rcases hsupport a with h | h
    · have hne : ¬ ((-1 : ℝ) = (k : ℝ)) := by
        intro hc
        rw [← hc] at hk1
        linarith
      rw [h, ite_eq_right hne]
      norm_num
    · rw [h, ite_eq_left rfl, abs_of_pos hk0]
      ring
  have hval1 : ∀ a, 1 ≤ |C.value (σ a)| := by
    intro a
    rw [hpt a]
    have hind : (0 : ℝ) ≤ if C.value (σ a) = (k : ℝ) then (1 : ℝ) else 0 := by
      by_cases h : C.value (σ a) = (k : ℝ) <;> simp [h]
    nlinarith [hk1, hind]
  have hval2 : ∑ a, p a * |C.value (σ a)| ≤ 2 := by
    have hrw : ∀ a : ι, p a * |C.value (σ a)|
        = p a + ((k : ℝ) - 1) * (p a * (if C.value (σ a) = (k : ℝ) then (1 : ℝ) else 0)) := by
      intro a
      rw [hpt a]
      ring
    rw [Finset.sum_congr rfl (fun a _ => hrw a), Finset.sum_add_distrib, ← Finset.mul_sum, hp1]
    have hk1' : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hmul : ((k : ℝ) - 1) * (∑ a, p a * (if C.value (σ a) = (k : ℝ) then (1 : ℝ) else 0))
        ≤ ((k : ℝ) - 1) * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hrare hk1'
    have hfrac : ((k : ℝ) - 1) * (1 / ((k : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    linarith
  exact constraint_average_le C hk hβ0 hβk p hp σ hσ hval1 hval2

end

end UniqueGames.KhotMoshkovitz
