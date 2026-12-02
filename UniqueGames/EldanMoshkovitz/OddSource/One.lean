import UniqueGames.EldanMoshkovitz.FixedDegree.Five
import UniqueGames.EldanMoshkovitz.HermiteTensor.DiagonalTrace

/-!
# Odd source degree `2t + 3`, target level one

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), §6.
Restricting the degree-`k` Hermite level `f^{= k}` of `f` to a hyperplane `V = θ^⊥` produces
components at lower Hermite levels of `V` (see `UniqueGames.EldanMoshkovitz.LevelDecomposition`).
This file bounds the level-one component for every odd source degree `k = 2t + 3`, averaged over
a uniformly random hyperplane frame `A` (a matrix with orthonormal rows spanning a uniformly
random hyperplane, `IsUniformFrameLaw`):

`E_A ‖((f^{= 2t+3})|_V)^{= 1}‖² ≤ oddOneLowerConst t / (n (n+2)) · ‖f‖²`

for `0`-homogeneous `f ∈ L²(γⁿ)` (`lintegral_levelProjL2_one_odd_frame_le`).  The case `t = 1`
is the degree-five bound `lintegral_levelProjL2_one_five_frame_le` of
`UniqueGames.EldanMoshkovitz.LowerLeakage.FiveOne`, and the proof follows the same steps with
the arity symbolic:

* `barycenter_insertNth_eq_cons`: inserting an index at an arbitrary slot of a barycenter is the
  same as consing it at the front (the barycenter is a symmetric tensor), giving the closed form
  `oddOneCoeff_barycenter`, `∑_p b(p.insertNth i R) = (K+1)·b(i ∷ R)`;
* the even-degree normal Hermite integral `integral_hermiteTensorEntry_even_of_normal` inside a
  one-coordinate Gaussian integration by parts, giving
  `integral_hermiteTensorEntry_odd_mul_coord_eq_normal`;
* the change of variables from the frame `A` to the unit normal `θ` on the sphere,
  `lintegral_comp_transpose_mul_self`, giving `lintegral_levelProjL2_one_odd_frame_eq_sphere`;
* on the sphere, Cauchy–Schwarz reducing the degree-`2t+2` form to a family of quadratic forms
  indexed by the trailing `2t` slots, the fourth-moment identity
  `integral_sq_quadraticForm_sphereLaw`, and the diagonal trace identity
  `sum_barycenter_cons_diag_eq_neg_mul` of
  `UniqueGames.EldanMoshkovitz.HermiteTensor.DiagonalTrace`, giving `integral_oddOne_vector_sq_le`.

At `t = 1` (source degree five) the constants are those of the degree-five file: the Frobenius
coefficient is `(2t+3)² = 25`, the trace coefficient is `(2t+3)² (2t+1)² = 225`, and the final
aggregate is `25 · (2·5! + 3²·3!) = 7350`.

## Main results

* `lintegral_levelProjL2_one_odd_frame_eq_sphere`: the frame average equals a sphere average;
* `integral_oddOne_vector_sq_le`: the sphere estimate;
* `lintegral_levelProjL2_one_odd_frame_le`: the bound above.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## Slot transport: inserting at slot `p` is consing at the front, up to a permutation -/

/-- The permutation of `Fin (K+1)` carrying slot `p` to slot `0` and `p.succAbove j` to
`j.succ`. -/
def frontTransportSlot {K : ℕ} (p : Fin (K + 1)) : Fin (K + 1) → Fin (K + 1) :=
  p.insertNth 0 (fun j : Fin K => j.succ)

lemma frontTransportSlot_same {K : ℕ} (p : Fin (K + 1)) :
    frontTransportSlot p p = 0 := by
  simp [frontTransportSlot]

lemma frontTransportSlot_succAbove {K : ℕ} (p : Fin (K + 1)) (j : Fin K) :
    frontTransportSlot p (p.succAbove j) = j.succ := by
  simp [frontTransportSlot]

/-- The inverse of `frontTransportSlot`. -/
def frontTransportSlotInv {K : ℕ} (p : Fin (K + 1)) : Fin (K + 1) → Fin (K + 1) :=
  Fin.cases p (fun j : Fin K => p.succAbove j)

lemma frontTransportSlot_leftInverse {K : ℕ} (p : Fin (K + 1)) :
    Function.LeftInverse (frontTransportSlotInv p) (frontTransportSlot p) := by
  intro x
  refine Fin.succAboveCases (α := fun x : Fin (K + 1) =>
    frontTransportSlotInv p (frontTransportSlot p x) = x) p ?_ ?_ x
  · rw [frontTransportSlot_same]
    simp [frontTransportSlotInv]
  · intro j
    rw [frontTransportSlot_succAbove]
    simp [frontTransportSlotInv]

lemma frontTransportSlot_injective {K : ℕ} (p : Fin (K + 1)) :
    Function.Injective (frontTransportSlot p) :=
  (frontTransportSlot_leftInverse p).injective

/-- The slot transport as a permutation. -/
def frontTransportSlotEquiv {K : ℕ} (p : Fin (K + 1)) : Equiv.Perm (Fin (K + 1)) :=
  Equiv.ofBijective (frontTransportSlot p)
    (Finite.injective_iff_bijective.1 (frontTransportSlot_injective p))

lemma insertNth_eq_cons_comp_frontTransportSlot {n K : ℕ}
    (p : Fin (K + 1)) (i : Fin n) (R : Fin K → Fin n) :
    p.insertNth i R = Fin.cons i R ∘ frontTransportSlot p := by
  apply (Fin.insertNth_eq_iff).2
  constructor
  · rw [Function.comp_apply, frontTransportSlot_same]
    simp
  · funext j
    change R j = (Fin.cons i R ∘ frontTransportSlot p) (p.succAbove j)
    rw [Function.comp_apply, frontTransportSlot_succAbove]
    simp

/-- **Symmetry of the barycenter in the insertion slot.**  Inserting `i` at an arbitrary slot `p`
gives the same barycenter entry as consing `i` at the front. -/
lemma barycenter_insertNth_eq_cons {n K : ℕ} (f : (Fin n → ℝ) → ℝ)
    (p : Fin (K + 1)) (i : Fin n) (R : Fin K → Fin n) :
    barycenter (K + 1) f (p.insertNth i R) = barycenter (K + 1) f (Fin.cons i R) := by
  rw [insertNth_eq_cons_comp_frontTransportSlot p i R]
  simpa [frontTransportSlotEquiv] using
    barycenter_comp_perm (frontTransportSlotEquiv p) f (Fin.cons i R)

/-! ## The target-level-one coefficient vector, at arbitrary source degree -/

/-- The source coefficient after one target-coordinate contraction: the sum over the slot the
target coordinate came from. -/
def oddOneCoeff {n K : ℕ} (b : (Fin (K + 1) → Fin n) → ℝ) (i : Fin n)
    (R : Fin K → Fin n) : ℝ :=
  ∑ p : Fin (K + 1), b (p.insertNth i R)

/-- For a barycenter the slot sum collapses: all `K + 1` insertions agree. -/
lemma oddOneCoeff_barycenter {n K : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n)
    (R : Fin K → Fin n) :
    oddOneCoeff (barycenter (K + 1) f) i R =
      ((K : ℝ) + 1) * barycenter (K + 1) f (Fin.cons i R) := by
  unfold oddOneCoeff
  rw [Finset.sum_congr rfl (fun p _ => barycenter_insertNth_eq_cons f p i R),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The residual polynomial in the normal direction, at target coordinate `i`. -/
def oddOneLowerVector {n K : ℕ} (b : (Fin (K + 1) → Fin n) → ℝ) (θ : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ R : Fin K → Fin n, oddOneCoeff b i R * ∏ j : Fin K, θ (R j)

/-- Reindexing a single frame row of the contracted source sum through the coefficient vector. -/
lemma oddOneLowerRow_reindex {m n K : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (K + 1) → Fin n) → ℝ) (θ : Fin n → ℝ) (a : Fin m) :
    ∑ I : Fin (K + 1) → Fin n, b I *
        (∑ p : Fin (K + 1), A a (I p) *
          ∏ j : Fin K, θ ((Fin.removeNth p I) j)) =
      ∑ i : Fin n, A a i * oddOneLowerVector b θ i := by
  classical
  unfold oddOneLowerVector oddOneCoeff
  calc
    ∑ I : Fin (K + 1) → Fin n, b I *
          (∑ p : Fin (K + 1), A a (I p) *
            ∏ j : Fin K, θ ((Fin.removeNth p I) j)) =
        ∑ I : Fin (K + 1) → Fin n, ∑ p : Fin (K + 1),
          b I * (A a (I p) *
            ∏ j : Fin K, θ ((Fin.removeNth p I) j)) := by
              simp_rw [Finset.mul_sum]
    _ = ∑ p : Fin (K + 1), ∑ I : Fin (K + 1) → Fin n,
          b I * (A a (I p) *
            ∏ j : Fin K, θ ((Fin.removeNth p I) j)) := by
              rw [Finset.sum_comm]
    _ = ∑ p : Fin (K + 1), ∑ i : Fin n, ∑ R : Fin K → Fin n,
          b (p.insertNth i R) * (A a i * ∏ j : Fin K, θ (R j)) := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [sum_insertNth_index p]
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro R hR
              simp only [Fin.insertNth_apply_same]
              rw [Fin.removeNth_insertNth]
    _ = ∑ i : Fin n, ∑ R : Fin K → Fin n, ∑ p : Fin (K + 1),
          A a i * (b (p.insertNth i R) * ∏ j : Fin K, θ (R j)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro R hR
              apply Finset.sum_congr rfl
              intro p hp
              ring
    _ = ∑ i : Fin n, ∑ R : Fin K → Fin n,
          A a i * ((∑ p : Fin (K + 1), b (p.insertNth i R)) *
            ∏ j : Fin K, θ (R j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro R hR
              calc
                ∑ p : Fin (K + 1), A a i *
                    (b (p.insertNth i R) * ∏ j : Fin K, θ (R j)) =
                    A a i * (∑ p : Fin (K + 1),
                      b (p.insertNth i R) * ∏ j : Fin K, θ (R j)) := by
                        rw [Finset.mul_sum]
                _ = A a i * ((∑ p : Fin (K + 1), b (p.insertNth i R)) *
                    ∏ j : Fin K, θ (R j)) := by
                        rw [Finset.sum_mul]
    _ = ∑ i : Fin n, A a i *
          (∑ R : Fin K → Fin n,
            (∑ p : Fin (K + 1), b (p.insertNth i R)) *
              ∏ j : Fin K, θ (R j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mul_sum]

/-- The frame square of the contracted source sum is the hyperplane quadratic form of the
coefficient vector. -/
lemma oddOneLowerRow_square_projection {m n K : ℕ}
    (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (b : (Fin (K + 1) → Fin n) → ℝ) :
    ∑ a : Fin m,
      (∑ I : Fin (K + 1) → Fin n, b I *
        (∑ p : Fin (K + 1), A a (I p) *
          ∏ j : Fin K, θ ((Fin.removeNth p I) j))) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        oddOneLowerVector b θ i * oddOneLowerVector b θ j *
          projPerpMatrix θ i j := by
  have hrow (a : Fin m) :
      ∑ I : Fin (K + 1) → Fin n, b I *
          (∑ p : Fin (K + 1), A a (I p) *
            ∏ j : Fin K, θ ((Fin.removeNth p I) j)) =
        ∑ i : Fin n, A a i * oddOneLowerVector b θ i :=
    oddOneLowerRow_reindex A b θ a
  simp_rw [hrow]
  rw [sum_rows_sq_eq_projection]
  rw [transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ]

/-! ## The arbitrary odd source degree coefficient in a normal hyperplane -/

set_option maxHeartbeats 2000000 in
/-- The Gaussian integral of an odd-degree (`2s + 1`) restricted Hermite tensor entry against a
target coordinate `y_a`, for a hyperplane frame `A` with unit normal `θ`:
`E_y[H^{(2s+1)}_I(Aᵀ y) y_a] = c_s ∑_p A_{a, I_p} ∏_j θ_{(I without slot p)_j}`, with
`c_s = normalEvenHermiteCoeff s`.  This is the arbitrary-degree form of
`integral_hermiteTensorEntry_five_mul_coord_eq_normal`. -/
lemma integral_hermiteTensorEntry_odd_mul_coord_eq_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (s : ℕ) (I : Fin (2 * s + 1) → Fin n) (a : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I * y a
          ∂(_root_.gaussianPi m) =
      normalEvenHermiteCoeff s *
        ∑ p : Fin (2 * s + 1), A a (I p) *
          ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j) := by
  classical
  have hpoly_mem : ∀ {t : ℕ} (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun : (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
        mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hentry_int : ∀ {t : ℕ} (J : Fin t → Fin n),
      Integrable (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J)
        (_root_.gaussianPi m) := by
    intro t J
    exact (hpoly_mem J).integrable (by norm_num)
  rw [integral_hermiteTensorEntry_restrict_mul_coord_gaussianIBP]
  have hpoint (y : Fin m → ℝ) :
      gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a =
        ∑ p : Fin (2 * s + 1), A a (I p) *
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) :=
    gradient_hermiteTensorEntry_restrict A I a y
  rw [show (fun y : Fin m → ℝ =>
      gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a) =
        (fun y : Fin m → ℝ =>
          ∑ p : Fin (2 * s + 1), A a (I p) *
            hermiteTensorEntry (embed A y) (Fin.removeNth p I)) by
      funext y
      exact hpoint y]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [integral_const_mul,
      integral_hermiteTensorEntry_even_of_normal hmn A hA hθ hAθ s]
    ring
  · intro p hp
    exact (hentry_int (Fin.removeNth p I)).const_mul _

set_option maxHeartbeats 2000000 in
/-- The level-one Hermite coefficient, at target coordinate `a`, of the restricted source level
`(f^{= 2s+1})|_V` for a hyperplane frame `A` with unit normal `θ`: it is
`(1/(2s+1)!) ∑_I b(f)_I · c_s ∑_p A_{a, I_p} ∏_j θ_{(I without slot p)_j}`. -/
lemma hermiteCoeff_one_restrictPoly_levelTruncMv_odd_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (s : ℕ) (f : (Fin n → ℝ) → ℝ) (a : Fin m) :
    hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) (2 * s + 1) f)))
        (unitMultiIndex (n := m) a) =
      (Nat.factorial (2 * s + 1) : ℝ)⁻¹ *
        ∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
          (normalEvenHermiteCoeff s *
            ∑ p : Fin (2 * s + 1), A a (I p) *
              ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j)) := by
  classical
  have hpoly_mem : ∀ {t : ℕ} (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun : (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
        mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hcoeff :
      hermiteCoeff (n := m)
          (mvEval (restrictPoly A (levelTruncMv (n := n) (2 * s + 1) f)))
          (unitMultiIndex (n := m) a) =
        ∫ y : Fin m → ℝ,
          mvEval (restrictPoly A (levelTruncMv (n := n) (2 * s + 1) f)) y * y a
            ∂(_root_.gaussianPi m) := by
    unfold hermiteCoeff
    have hden :
        (∏ j : Fin m,
          Real.sqrt (((unitMultiIndex (n := m) a j).factorial : ℕ) : ℝ)) = 1 := by
      have hsqrt : ∀ j : Fin m,
          Real.sqrt (((unitMultiIndex (n := m) a j).factorial : ℕ) : ℝ) = 1 := by
        intro j
        by_cases haj : a = j
        · subst haj
          simp [unitMultiIndex]
        · simp [unitMultiIndex, haj]
      simp [hsqrt]
    simp [hermiteMulti_unitMultiIndex (n := m) a, hden, mul_comm]
  rw [hcoeff, ← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
  change (∫ y : Fin m → ℝ,
      mvEval (tensorPolyOfBarycenter (barycenter (2 * s + 1) f)) (embed A y) * y a
        ∂(_root_.gaussianPi m)) = _
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (tensorPolyOfBarycenter (barycenter (2 * s + 1) f)) (embed A y) * y a) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial (2 * s + 1) : ℝ)⁻¹ *
          ∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
            (hermiteTensorEntry (embed A y) I * y a)) := by
    funext y
    rw [mvEval_tensorPolyOfBarycenter]
    calc
      ((Nat.factorial (2 * s + 1) : ℝ)⁻¹ *
          ∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
            hermiteTensorEntry (embed A y) I) * y a =
          (Nat.factorial (2 * s + 1) : ℝ)⁻¹ *
            ((∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
              hermiteTensorEntry (embed A y) I) * y a) := by ring
      _ = (Nat.factorial (2 * s + 1) : ℝ)⁻¹ *
          ∑ I : Fin (2 * s + 1) → Fin n,
            (barycenter (2 * s + 1) f I * hermiteTensorEntry (embed A y) I) * y a := by
              rw [Finset.sum_mul]
      _ = (Nat.factorial (2 * s + 1) : ℝ)⁻¹ * ∑ I : Fin (2 * s + 1) → Fin n,
          barycenter (2 * s + 1) f I *
            (hermiteTensorEntry (embed A y) I * y a) := by
            congr 1
            apply Finset.sum_congr rfl
            intro I hI
            ring
  rw [hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp_rw [integral_hermiteTensorEntry_odd_mul_coord_eq_normal
      hmn A hA hθ hAθ s]
  · intro I hI
    have hcoord : MemLp (fun y : Fin m → ℝ => y a) 2 (_root_.gaussianPi m) := by
      let c : Fin m → ℝ := fun r => if r = a then 1 else 0
      have hmem : MemLp (fun y : Fin m → ℝ => Gaussian.linearFunctional c y) 2
          (_root_.gaussianPi m) :=
        (memLp_two_iff_integrable_sq
          (Gaussian.linearFunctional_measurable c).aestronglyMeasurable).2
          (Gaussian.integrable_sq_linearFunctional c)
      have hfun : (fun y : Fin m → ℝ => Gaussian.linearFunctional c y) =
          (fun y : Fin m → ℝ => y a) := by
        funext y
        simp [c, Gaussian.linearFunctional]
      rw [← hfun]
      exact hmem
    exact (hpoly_mem I).integrable_mul hcoord |>.const_mul _

set_option maxHeartbeats 1000000 in
/-- The squared norm of the level-one component of the restricted source level
`(f^{= 2s+1})|_V`, for a fixed hyperplane frame `A`, is the sum over target coordinates `a` of
the squares of the coefficients of `hermiteCoeff_one_restrictPoly_levelTruncMv_odd_of_normal`. -/
lemma norm_sq_levelProjL2_one_restrictPoly_levelTruncMv_odd_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (s : ℕ) (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 1) f)))‖ ^ 2 =
      ∑ a : Fin m,
        ((Nat.factorial (2 * s + 1) : ℝ)⁻¹ *
          ∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
            (normalEvenHermiteCoeff s *
              ∑ p : Fin (2 * s + 1), A a (I p) *
                ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j))) ^ 2 := by
  rw [norm_sq_levelProjL2_one_mvL2_eq_sum_unit_coeff]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hermiteCoeff_one_restrictPoly_levelTruncMv_odd_of_normal
    hmn A hA hθ hAθ s f a]

/-! ## The sign-free projection form of `Aᵀ A` -/

/-- The coefficient vector `∑_R oddOneCoeff b i R · ∏_q (δ − pm)_{R_q R_{s+q}}`, written through a
matrix `pm` in place of the normal `θ`; at `pm = 1 − θθᵀ` it is `oddOneLowerVector b θ i`
(`oddOneProjectionVector_projPerp`). -/
def oddOneProjectionVector {n s : ℕ}
    (b : (Fin (2 * s + 1) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ R : Fin (2 * s) → Fin n,
    oddOneCoeff b i R * evenPairProductOfProjTwo (s := s) pm R

/-- The same vector viewed as a degree-one tensor. -/
def oddOneProjectionTensor {n s : ℕ}
    (b : (Fin (2 * s + 1) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 1 → Fin n) : ℝ :=
  oddOneProjectionVector b pm (K 0)

/-- The target-level-one projected square as a function of `pm = Aᵀ A` alone. -/
def oddOneProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 1) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((Nat.factorial (2 * s + 1) : ℝ)⁻¹ * normalEvenHermiteCoeff s) ^ 2 *
    ∑ K : Fin 1 → Fin n,
      (applyTensor pm (oddOneProjectionTensor b pm) K) ^ 2

lemma oddOneProjectionVector_projPerp {n s : ℕ}
    (b : (Fin (2 * s + 1) → Fin n) → ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    oddOneProjectionVector b (projPerpMatrix θ) i =
      oddOneLowerVector b θ i := by
  unfold oddOneProjectionVector oddOneLowerVector
  apply Finset.sum_congr rfl
  intro R hR
  rw [← prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := s) θ R]

lemma oddOneProjectionForm_projPerp {n s : ℕ}
    (b : (Fin (2 * s + 1) → Fin n) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) :
    oddOneProjectionForm b (projPerpMatrix θ) =
      ((Nat.factorial (2 * s + 1) : ℝ)⁻¹ * normalEvenHermiteCoeff s) ^ 2 *
        ∑ i : Fin n, ∑ j : Fin n,
          oddOneLowerVector b θ i * oddOneLowerVector b θ j *
            projPerpMatrix θ i j := by
  classical
  unfold oddOneProjectionForm
  have htensor :
      oddOneProjectionTensor b (projPerpMatrix θ) =
        (fun K : Fin 1 → Fin n => oddOneLowerVector b θ (K 0)) := by
    funext K
    exact oddOneProjectionVector_projPerp b θ (K 0)
  rw [htensor]
  have happly := norm_sq_applyTensor_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ) (projPerpMatrix_mul_self hθ)
    (fun K : Fin 1 → Fin n => oddOneLowerVector b θ (K 0))
  rw [happly]
  simp only [Fin.prod_univ_one]
  have hinner (i : Fin n) :
      (∑ I' : Fin 1 → Fin n,
        oddOneLowerVector b θ (I' 0) * projPerpMatrix θ i (I' 0)) =
      ∑ j : Fin n, oddOneLowerVector b θ j * projPerpMatrix θ i j := by
    have h := Fintype.sum_bijective (@oneIndex n) oneIndex_bijective
      (fun j : Fin n => oddOneLowerVector b θ j * projPerpMatrix θ i j)
      (fun I' : Fin 1 → Fin n => oddOneLowerVector b θ (I' 0) *
        projPerpMatrix θ i (I' 0))
      (fun j => by simp [oneIndex])
    exact h.symm
  have houter :
      (∑ I : Fin 1 → Fin n, ∑ I' : Fin 1 → Fin n,
        oddOneLowerVector b θ (I 0) * oddOneLowerVector b θ (I' 0) *
          projPerpMatrix θ (I 0) (I' 0)) =
      ∑ i : Fin n, ∑ j : Fin n,
        oddOneLowerVector b θ i * oddOneLowerVector b θ j *
          projPerpMatrix θ i j := by
    have h := Fintype.sum_bijective (@oneIndex n) oneIndex_bijective
      (fun i : Fin n => ∑ j : Fin n,
        oddOneLowerVector b θ i * oddOneLowerVector b θ j *
          projPerpMatrix θ i j)
      (fun I : Fin 1 → Fin n => ∑ I' : Fin 1 → Fin n,
        oddOneLowerVector b θ (I 0) * oddOneLowerVector b θ (I' 0) *
          projPerpMatrix θ (I 0) (I' 0))
      (fun i => by
        simp only [oneIndex]
        have hmul := congrArg
          (fun z : ℝ => oddOneLowerVector b θ i * z) (hinner i).symm
        simpa [← Finset.mul_sum, mul_assoc] using hmul)
    exact h.symm
  rw [houter]

lemma measurable_oddOneProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 1) → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      oddOneProjectionForm b pm) := by
  classical
  have heven (R : Fin (2 * s) → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenPairProductOfProjTwo (s := s) pm R) := by
    unfold evenPairProductOfProjTwo evenPairProductOfProj
    apply Finset.measurable_prod
    intro q hq
    exact measurable_const.sub (measurable_matrix_entry _ _)
  have hvec (i : Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        oddOneProjectionVector b pm i) := by
    unfold oddOneProjectionVector
    apply Finset.measurable_sum
    intro R hR
    exact measurable_const.mul (heven R)
  have happly (K : Fin 1 → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        applyTensor pm (oddOneProjectionTensor b pm) K) := by
    unfold applyTensor
    apply Finset.measurable_sum
    intro I hI
    have hprod : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        ∏ j : Fin 1, pm (I j) (K j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact measurable_matrix_entry _ _
    exact (hvec (I 0)).mul hprod
  unfold oddOneProjectionForm
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro K hK
  exact (happly K).pow_const 2

lemma oddOneProjectionForm_projPerp_le {n s : ℕ}
    (b : (Fin (2 * s + 1) → Fin n) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) :
    oddOneProjectionForm b (projPerpMatrix θ) ≤
      ((Nat.factorial (2 * s + 1) : ℝ)⁻¹ * normalEvenHermiteCoeff s) ^ 2 *
        ∑ i : Fin n, (oddOneLowerVector b θ i) ^ 2 := by
  classical
  unfold oddOneProjectionForm
  have htensor :
      oddOneProjectionTensor b (projPerpMatrix θ) =
        (fun K : Fin 1 → Fin n => oddOneLowerVector b θ (K 0)) := by
    funext K
    exact oddOneProjectionVector_projPerp b θ (K 0)
  rw [htensor]
  have happly := sum_sq_applyTensor_le_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)
    (fun K : Fin 1 → Fin n => oddOneLowerVector b θ (K 0))
  have hsum :
      (∑ K : Fin 1 → Fin n, (oddOneLowerVector b θ (K 0)) ^ 2) =
      ∑ i : Fin n, (oddOneLowerVector b θ i) ^ 2 := by
    have h := Fintype.sum_bijective (@oneIndex n) oneIndex_bijective
      (fun i : Fin n => (oddOneLowerVector b θ i) ^ 2)
      (fun K : Fin 1 → Fin n => (oddOneLowerVector b θ (K 0)) ^ 2)
      (fun i => by simp [oneIndex])
    exact h.symm
  calc
    ((Nat.factorial (2 * s + 1) : ℝ)⁻¹ * normalEvenHermiteCoeff s) ^ 2 *
        ∑ K : Fin 1 → Fin n,
          (applyTensor (projPerpMatrix θ)
            (fun K : Fin 1 → Fin n => oddOneLowerVector b θ (K 0)) K) ^ 2 ≤
      ((Nat.factorial (2 * s + 1) : ℝ)⁻¹ * normalEvenHermiteCoeff s) ^ 2 *
        ∑ K : Fin 1 → Fin n, (oddOneLowerVector b θ (K 0)) ^ 2 :=
      mul_le_mul_of_nonneg_left happly (sq_nonneg _)
    _ = ((Nat.factorial (2 * s + 1) : ℝ)⁻¹ * normalEvenHermiteCoeff s) ^ 2 *
        ∑ i : Fin n, (oddOneLowerVector b θ i) ^ 2 := by rw [hsum]

set_option maxHeartbeats 1000000 in
/-- The arbitrary odd source-degree, target-level-one projected square is the projection form
of `Aᵀ A`.  This is the arbitrary-degree form of `norm_sq_fiveOne_eq_projectionForm`. -/
lemma norm_sq_oddOne_eq_projectionForm
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (s : ℕ) (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 1) f)))‖ ^ 2 =
      oddOneProjectionForm (barycenter (2 * s + 1) f) (A.transpose * A) := by
  classical
  have hfixed := norm_sq_levelProjL2_one_restrictPoly_levelTruncMv_odd_of_normal
    hmn A hA hθ hAθ s f
  have hrow_sq :
      ∑ a : Fin m,
        (∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
          (∑ p : Fin (2 * s + 1), A a (I p) *
            ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j))) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        oddOneLowerVector (barycenter (2 * s + 1) f) θ i *
          oddOneLowerVector (barycenter (2 * s + 1) f) θ j *
            projPerpMatrix θ i j :=
    oddOneLowerRow_square_projection hmn A hA hθ hAθ (barycenter (2 * s + 1) f)
  have hinner (a : Fin m) :
      ∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
          (normalEvenHermiteCoeff s *
            ∑ p : Fin (2 * s + 1), A a (I p) *
              ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j)) =
        normalEvenHermiteCoeff s *
          (∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
            (∑ p : Fin (2 * s + 1), A a (I p) *
              ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j))) := by
    calc
      _ = ∑ I : Fin (2 * s + 1) → Fin n,
          normalEvenHermiteCoeff s *
            (barycenter (2 * s + 1) f I *
              (∑ p : Fin (2 * s + 1), A a (I p) *
                ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j))) := by
            apply Finset.sum_congr rfl
            intro I hI
            ring
      _ = _ := by rw [Finset.mul_sum]
  let c : ℝ := (Nat.factorial (2 * s + 1) : ℝ)⁻¹ * normalEvenHermiteCoeff s
  have hscale :
      ∑ a : Fin m,
        ((Nat.factorial (2 * s + 1) : ℝ)⁻¹ *
          ∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
            (normalEvenHermiteCoeff s *
              ∑ p : Fin (2 * s + 1), A a (I p) *
                ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j))) ^ 2 =
        c ^ 2 * ∑ a : Fin m,
          (∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
            (∑ p : Fin (2 * s + 1), A a (I p) *
              ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j))) ^ 2 := by
    calc
      _ = ∑ a : Fin m, (c *
          (∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
            (∑ p : Fin (2 * s + 1), A a (I p) *
              ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j)))) ^ 2 := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [hinner a]
            dsimp [c]
            ring
      _ = c ^ 2 * ∑ a : Fin m,
          (∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
            (∑ p : Fin (2 * s + 1), A a (I p) *
              ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j))) ^ 2 := by
            simp only [mul_pow]
            rw [← Finset.mul_sum]
  calc
    ‖levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 1) f)))‖ ^ 2 =
      ∑ a : Fin m,
        ((Nat.factorial (2 * s + 1) : ℝ)⁻¹ *
          ∑ I : Fin (2 * s + 1) → Fin n, barycenter (2 * s + 1) f I *
            (normalEvenHermiteCoeff s *
              ∑ p : Fin (2 * s + 1), A a (I p) *
                ∏ j : Fin (2 * s), θ ((Fin.removeNth p I) j))) ^ 2 := hfixed
    _ = c ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        oddOneLowerVector (barycenter (2 * s + 1) f) θ i *
          oddOneLowerVector (barycenter (2 * s + 1) f) θ j *
            projPerpMatrix θ i j := by
          rw [hscale, hrow_sq]
    _ = oddOneProjectionForm (barycenter (2 * s + 1) f) (projPerpMatrix θ) := by
          rw [oddOneProjectionForm_projPerp (barycenter (2 * s + 1) f) θ hθ]
    _ = oddOneProjectionForm (barycenter (2 * s + 1) f) (A.transpose * A) := by
          rw [transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ]

/-- **Frame → sphere, arbitrary odd source degree, target level one.**  The frame average of the
projected square is the sphere average of the projection form. -/
theorem lintegral_levelProjL2_one_odd_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (s : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 1) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (oddOneProjectionForm (barycenter (2 * s + 1) f) (projPerpMatrix θ))
        ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (oddOneProjectionForm (barycenter (2 * s + 1) f) Pm)) :=
    (measurable_oddOneProjectionForm (barycenter (2 * s + 1) f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 1
            (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 1) f)))‖ ^ 2) =
        ENNReal.ofReal
          (oddOneProjectionForm (barycenter (2 * s + 1) f) (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [norm_sq_oddOne_eq_projectionForm hmn A hA hθ hAθ s f]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 1) f)))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (oddOneProjectionForm (barycenter (2 * s + 1) f)
          (A.transpose * A)) ∂ν := lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (oddOneProjectionForm (barycenter (2 * s + 1) f) (projPerpMatrix θ))
        ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

/-! ## Reindexing lemmas for the sphere estimate -/

/-- Splitting the sum over index tuples `Fin (K+1) → Fin n` at the last slot. -/
lemma sum_snoc_index {M : Type*} [AddCommMonoid M] {n K : ℕ}
    (F : (Fin (K + 1) → Fin n) → M) :
    ∑ I : Fin (K + 1) → Fin n, F I
      = ∑ i : Fin n, ∑ U : Fin K → Fin n, F (Fin.snoc U i) := by
  have h := sum_insertNth_index (Fin.last K) F
  simpa [Fin.insertNth_last'] using h

/-- Moving the front index of a barycenter to the back. -/
lemma barycenter_cons_eq_snoc {n K : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n)
    (R : Fin K → Fin n) :
    barycenter (K + 1) f (Fin.cons i R) = barycenter (K + 1) f (Fin.snoc R i) := by
  rw [← barycenter_insertNth_eq_cons f (Fin.last K) i R]
  congr 1
  exact Fin.insertNth_last' i R

/-- Two front slots commute past a trailing `snoc`. -/
lemma snoc_cons_cons_eq {n p : ℕ} (i k l : Fin n) (U : Fin p → Fin n) :
    (Fin.snoc (Fin.cons k (Fin.cons l U)) i : Fin (p + 3) → Fin n) =
      Fin.cons k (Fin.cons l (Fin.snoc U i)) := by
  rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]

/-- Reordering a three-fold sum, moving the last index to the front. -/
lemma sum_comm₃ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (G : α → β → γ → ℝ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, G a b c =
      ∑ c : γ, ∑ a : α, ∑ b : β, G a b c := by
  calc
    ∑ a : α, ∑ b : β, ∑ c : γ, G a b c
        = ∑ a : α, ∑ c : γ, ∑ b : β, G a b c := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, G a b c := Finset.sum_comm

/-- Reordering a four-fold sum, moving the last two indices to the front. -/
lemma sum_comm₄ {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (G : α → β → γ → δ → ℝ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, G a b c d =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, G a b c d := by
  calc
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, G a b c d
        = ∑ a : α, ∑ c : γ, ∑ b : β, ∑ d : δ, G a b c d := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ a : α, ∑ c : γ, ∑ d : δ, ∑ b : β, G a b c d := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ c : γ, ∑ a : α, ∑ d : δ, ∑ b : β, G a b c d := by
          rw [Finset.sum_comm]
    _ = ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, G a b c d := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]

/-- The total weight of the residual monomials on the unit sphere is one. -/
lemma sum_prod_sq_theta {n : ℕ} (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ = 1) (p : ℕ) :
    ∑ U : Fin p → Fin n, (∏ j : Fin p, θ (U j)) ^ 2 = 1 := by
  have hnorm : ∑ a : Fin n, θ a ^ 2 = 1 := by
    simpa [dotProduct, pow_two] using hθ
  have hgen : ∀ q : ℕ, ∑ U : Fin q → Fin n, (∏ j : Fin q, θ (U j)) ^ 2
      = (∑ a : Fin n, θ a ^ 2) ^ q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        have hsplit : (∑ U : Fin (q + 1) → Fin n, (∏ j : Fin (q + 1), θ (U j)) ^ 2)
            = ∑ a : Fin n, ∑ V : Fin q → Fin n,
                (∏ j : Fin (q + 1), θ ((Fin.cons a V : Fin (q + 1) → Fin n) j)) ^ 2 :=
          sum_cons_index _
        rw [hsplit]
        have hterm : ∀ (a : Fin n) (V : Fin q → Fin n),
            (∏ j : Fin (q + 1), θ ((Fin.cons a V : Fin (q + 1) → Fin n) j)) ^ 2
              = θ a ^ 2 * (∏ j : Fin q, θ (V j)) ^ 2 := by
          intro a V
          rw [Fin.prod_univ_succ]
          simp [mul_pow]
        simp_rw [hterm]
        calc
          ∑ a : Fin n, ∑ V : Fin q → Fin n,
              θ a ^ 2 * (∏ j : Fin q, θ (V j)) ^ 2
              = ∑ a : Fin n, θ a ^ 2 *
                  ∑ V : Fin q → Fin n, (∏ j : Fin q, θ (V j)) ^ 2 := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
          _ = (∑ a : Fin n, θ a ^ 2) *
                ∑ V : Fin q → Fin n, (∏ j : Fin q, θ (V j)) ^ 2 := by
                rw [← Finset.sum_mul]
          _ = (∑ a : Fin n, θ a ^ 2) * (∑ a : Fin n, θ a ^ 2) ^ q := by rw [ih]
          _ = (∑ a : Fin n, θ a ^ 2) ^ (q + 1) := by ring
  rw [hgen p, hnorm, one_pow]

/-- Symmetrizing a quadratic form does not change it. -/
lemma sum_quadratic_sym {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    (∑ k : Fin n, ∑ l : Fin n, S k l * θ k * θ l) =
      ∑ k : Fin n, ∑ l : Fin n, ((S k l + S l k) / 2) * θ k * θ l := by
  classical
  have hswap :
      (∑ k : Fin n, ∑ l : Fin n, S l k * θ k * θ l) =
        ∑ k : Fin n, ∑ l : Fin n, S k l * θ k * θ l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  calc
    (∑ k : Fin n, ∑ l : Fin n, S k l * θ k * θ l) =
        ((∑ k : Fin n, ∑ l : Fin n, S k l * θ k * θ l) +
          (∑ k : Fin n, ∑ l : Fin n, S l k * θ k * θ l)) / 2 := by
          rw [hswap]; ring
    _ = ∑ k : Fin n, ∑ l : Fin n, ((S k l + S l k) / 2) * θ k * θ l := by
          simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          ring_nf

/-! ## The two-slot slice matrices at arbitrary odd source degree -/

/-- The two-slot slice of the source barycenter, at target coordinate `i` and weight tuple
`U`.  The two contracted slots are the *front* two, which is exactly the shape the arbitrary
degree diagonal trace `sum_barycenter_cons_diag_eq_neg_mul` uses. -/
def oddOneSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n)
    (U : Fin (2 * t) → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => barycenter (2 * t + 3) f (Fin.cons k (Fin.cons l (Fin.snoc U i)))

/-- Its symmetrization. -/
def oddOneSymSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n)
    (U : Fin (2 * t) → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => (oddOneSliceMatrix f i U k l + oddOneSliceMatrix f i U l k) / 2

lemma oddOneSymSliceMatrix_isSymm {n t : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n)
    (U : Fin (2 * t) → Fin n) :
    (oddOneSymSliceMatrix f i U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro k l
  dsimp [oddOneSymSliceMatrix]
  ring

set_option maxHeartbeats 1000000 in
/-- The coefficient vector as a weighted family of quadratic forms: `oddOneLowerVector` at `i` is
`(2t+3) ∑_U (∏_j θ_{U_j}) ∑_{k,l} S^{i,U}_{kl} θ_k θ_l` with `S^{i,U} = oddOneSliceMatrix f i U`. -/
lemma oddOneLowerVector_eq_weighted_quadratic {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    oddOneLowerVector (barycenter (2 * t + 3) f) θ i =
      (2 * (t : ℝ) + 3) *
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ k : Fin n, ∑ l : Fin n,
            oddOneSliceMatrix f i U k l * θ k * θ l) := by
  classical
  have hcoeff : ∀ R : Fin (2 * t + 2) → Fin n,
      oddOneCoeff (barycenter (2 * t + 3) f) i R =
        (2 * (t : ℝ) + 3) * barycenter (2 * t + 3) f (Fin.snoc R i) := by
    intro R
    have h1 : oddOneCoeff (barycenter (2 * t + 3) f) i R =
        (((2 * t + 2 : ℕ) : ℝ) + 1) *
          barycenter (2 * t + 3) f (Fin.cons i R) :=
      oddOneCoeff_barycenter (K := 2 * t + 2) f i R
    have h2 : barycenter (2 * t + 3) f (Fin.cons i R) =
        barycenter (2 * t + 3) f (Fin.snoc R i) :=
      barycenter_cons_eq_snoc (K := 2 * t + 2) f i R
    rw [h1, h2]
    push_cast
    ring
  have hstep1 :
      oddOneLowerVector (barycenter (2 * t + 3) f) θ i =
        (2 * (t : ℝ) + 3) *
          ∑ R : Fin (2 * t + 2) → Fin n,
            barycenter (2 * t + 3) f (Fin.snoc R i) *
              ∏ j : Fin (2 * t + 2), θ (R j) := by
    unfold oddOneLowerVector
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [hcoeff R]
    ring
  rw [hstep1]
  congr 1
  have hs1 :
      (∑ R : Fin (2 * t + 2) → Fin n,
        barycenter (2 * t + 3) f (Fin.snoc R i) *
          ∏ j : Fin (2 * t + 2), θ (R j)) =
      ∑ k : Fin n, ∑ R' : Fin (2 * t + 1) → Fin n,
        barycenter (2 * t + 3) f (Fin.snoc (Fin.cons k R') i) *
          ∏ j : Fin (2 * t + 2), θ ((Fin.cons k R' : Fin (2 * t + 2) → Fin n) j) :=
    sum_cons_index _
  have hs2 : ∀ k : Fin n,
      (∑ R' : Fin (2 * t + 1) → Fin n,
        barycenter (2 * t + 3) f (Fin.snoc (Fin.cons k R') i) *
          ∏ j : Fin (2 * t + 2), θ ((Fin.cons k R' : Fin (2 * t + 2) → Fin n) j)) =
      ∑ l : Fin n, ∑ U : Fin (2 * t) → Fin n,
        barycenter (2 * t + 3) f (Fin.snoc (Fin.cons k (Fin.cons l U)) i) *
          ∏ j : Fin (2 * t + 2),
            θ ((Fin.cons k (Fin.cons l U) : Fin (2 * t + 2) → Fin n) j) :=
    fun k => sum_cons_index _
  have hterm : ∀ (k l : Fin n) (U : Fin (2 * t) → Fin n),
      barycenter (2 * t + 3) f (Fin.snoc (Fin.cons k (Fin.cons l U)) i) *
          ∏ j : Fin (2 * t + 2),
            θ ((Fin.cons k (Fin.cons l U) : Fin (2 * t + 2) → Fin n) j) =
        (∏ j : Fin (2 * t), θ (U j)) *
          (oddOneSliceMatrix f i U k l * θ k * θ l) := by
    intro k l U
    have hidx : (Fin.snoc (Fin.cons k (Fin.cons l U)) i :
        Fin (2 * t + 3) → Fin n) =
        Fin.cons k (Fin.cons l (Fin.snoc U i)) :=
      snoc_cons_cons_eq (p := 2 * t) i k l U
    rw [hidx]
    have hprod : (∏ j : Fin (2 * t + 2),
        θ ((Fin.cons k (Fin.cons l U) : Fin (2 * t + 2) → Fin n) j)) =
        θ k * (θ l * ∏ j : Fin (2 * t), θ (U j)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp
    rw [hprod]
    dsimp [oddOneSliceMatrix]
    ring
  rw [hs1]
  simp_rw [hs2, hterm]
  calc
    ∑ k : Fin n, ∑ l : Fin n, ∑ U : Fin (2 * t) → Fin n,
        (∏ j : Fin (2 * t), θ (U j)) *
          (oddOneSliceMatrix f i U k l * θ k * θ l)
        = ∑ U : Fin (2 * t) → Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (∏ j : Fin (2 * t), θ (U j)) *
              (oddOneSliceMatrix f i U k l * θ k * θ l) :=
          sum_comm₃ (fun k l U => (∏ j : Fin (2 * t), θ (U j)) *
            (oddOneSliceMatrix f i U k l * θ k * θ l))
    _ = ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ k : Fin n, ∑ l : Fin n,
            oddOneSliceMatrix f i U k l * θ k * θ l) := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]

lemma oddOneLowerVector_eq_weighted_sym_quadratic {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    oddOneLowerVector (barycenter (2 * t + 3) f) θ i =
      (2 * (t : ℝ) + 3) *
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ k : Fin n, ∑ l : Fin n,
            oddOneSymSliceMatrix f i U k l * θ k * θ l) := by
  rw [oddOneLowerVector_eq_weighted_quadratic]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  congr 1
  exact sum_quadratic_sym (oddOneSliceMatrix f i U) θ

/-- Cauchy–Schwarz against the residual monomial weights, whose squares sum to one. -/
lemma oddOneVector_sq_le {n t : ℕ} (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (i : Fin n) :
    (oddOneLowerVector (barycenter (2 * t + 3) f) θ i) ^ 2 ≤
      (2 * (t : ℝ) + 3) ^ 2 *
        ∑ U : Fin (2 * t) → Fin n,
          (∑ k : Fin n, ∑ l : Fin n,
            oddOneSymSliceMatrix f i U k l * θ k * θ l) ^ 2 := by
  classical
  rw [oddOneLowerVector_eq_weighted_sym_quadratic, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (2 * t) → Fin n))
    (fun U : Fin (2 * t) → Fin n => ∏ j : Fin (2 * t), θ (U j))
    (fun U : Fin (2 * t) → Fin n =>
      ∑ k : Fin n, ∑ l : Fin n, oddOneSymSliceMatrix f i U k l * θ k * θ l)
  rw [sum_prod_sq_theta θ hθ (2 * t), one_mul] at hcs
  exact hcs

/-! ## The Frobenius and trace masses -/

lemma sum_sq_oddOneSlice_eq {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (oddOneSliceMatrix f i U k l) ^ 2 =
      hsNormSqBarycenter (2 * t + 3) f := by
  classical
  have h1 : hsNormSqBarycenter (2 * t + 3) f =
      ∑ k : Fin n, ∑ I' : Fin (2 * t + 2) → Fin n,
        (barycenter (2 * t + 3) f (Fin.cons k I')) ^ 2 := by
    unfold hsNormSqBarycenter
    exact sum_cons_index _
  have h2 : ∀ k : Fin n,
      (∑ I' : Fin (2 * t + 2) → Fin n,
        (barycenter (2 * t + 3) f (Fin.cons k I')) ^ 2) =
      ∑ l : Fin n, ∑ J : Fin (2 * t + 1) → Fin n,
        (barycenter (2 * t + 3) f (Fin.cons k (Fin.cons l J))) ^ 2 :=
    fun k => sum_cons_index _
  have h3 : ∀ k l : Fin n,
      (∑ J : Fin (2 * t + 1) → Fin n,
        (barycenter (2 * t + 3) f (Fin.cons k (Fin.cons l J))) ^ 2) =
      ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n,
        (barycenter (2 * t + 3) f
          (Fin.cons k (Fin.cons l (Fin.snoc U i)))) ^ 2 :=
    fun k l => sum_snoc_index _
  rw [h1]
  simp_rw [h2, h3]
  have hswap := sum_comm₄ (α := Fin n) (β := Fin (2 * t) → Fin n)
    (γ := Fin n) (δ := Fin n)
    (fun i U k l => (barycenter (2 * t + 3) f
      (Fin.cons k (Fin.cons l (Fin.snoc U i)))) ^ 2)
  dsimp [oddOneSliceMatrix]
  exact hswap

lemma sum_sq_oddOneSym_le {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (oddOneSymSliceMatrix f i U k l) ^ 2 ≤
      hsNormSqBarycenter (2 * t + 3) f := by
  classical
  rw [← sum_sq_oddOneSlice_eq (t := t) f]
  have hpoint : ∀ (i : Fin n) (U : Fin (2 * t) → Fin n) (k l : Fin n),
      (oddOneSymSliceMatrix f i U k l) ^ 2 ≤
        ((oddOneSliceMatrix f i U k l) ^ 2 +
          (oddOneSliceMatrix f i U l k) ^ 2) / 2 := by
    intro i U k l
    dsimp [oddOneSymSliceMatrix]
    nlinarith [sq_nonneg (oddOneSliceMatrix f i U k l -
      oddOneSliceMatrix f i U l k)]
  have hhalf : ∀ (i : Fin n) (U : Fin (2 * t) → Fin n),
      (∑ k : Fin n, ∑ l : Fin n,
        ((oddOneSliceMatrix f i U k l) ^ 2 +
          (oddOneSliceMatrix f i U l k) ^ 2) / 2) =
      ∑ k : Fin n, ∑ l : Fin n, (oddOneSliceMatrix f i U k l) ^ 2 := by
    intro i U
    have hsw : (∑ k : Fin n, ∑ l : Fin n, (oddOneSliceMatrix f i U l k) ^ 2) =
        ∑ k : Fin n, ∑ l : Fin n, (oddOneSliceMatrix f i U k l) ^ 2 := by
      rw [Finset.sum_comm]
    calc
      (∑ k : Fin n, ∑ l : Fin n,
          ((oddOneSliceMatrix f i U k l) ^ 2 +
            (oddOneSliceMatrix f i U l k) ^ 2) / 2) =
          ((∑ k : Fin n, ∑ l : Fin n, (oddOneSliceMatrix f i U k l) ^ 2) +
            (∑ k : Fin n, ∑ l : Fin n,
              (oddOneSliceMatrix f i U l k) ^ 2)) / 2 := by
            simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
              Finset.sum_mul]
      _ = ∑ k : Fin n, ∑ l : Fin n, (oddOneSliceMatrix f i U k l) ^ 2 := by
            rw [hsw]; ring
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun U _ => ?_
  calc
    (∑ k : Fin n, ∑ l : Fin n, (oddOneSymSliceMatrix f i U k l) ^ 2) ≤
        ∑ k : Fin n, ∑ l : Fin n,
          ((oddOneSliceMatrix f i U k l) ^ 2 +
            (oddOneSliceMatrix f i U l k) ^ 2) / 2 := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          exact hpoint i U k l
    _ = ∑ k : Fin n, ∑ l : Fin n, (oddOneSliceMatrix f i U k l) ^ 2 :=
          hhalf i U

/-- **The arbitrary-degree diagonal trace, in slice form.**  This is where
`sum_barycenter_cons_diag_eq_neg_mul` enters. -/
lemma oddOneSlice_trace_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (i : Fin n) (U : Fin (2 * t) → Fin n) :
    ∑ k : Fin n, oddOneSymSliceMatrix f i U k k =
      -(2 * (t : ℝ) + 1) * barycenter (2 * t + 1) f (Fin.snoc U i) := by
  have hdiag : ∀ k : Fin n,
      oddOneSymSliceMatrix f i U k k =
        barycenter (2 * t + 3) f (Fin.cons k (Fin.cons k (Fin.snoc U i))) := by
    intro k
    dsimp [oddOneSymSliceMatrix, oddOneSliceMatrix]
    ring
  have h : ∑ k : Fin n,
      barycenter (2 * t + 3) f (Fin.cons k (Fin.cons k (Fin.snoc U i))) =
      -(((2 * t + 1 : ℕ) : ℝ)) * barycenter (2 * t + 1) f (Fin.snoc U i) :=
    sum_barycenter_cons_diag_eq_neg_mul (k := 2 * t + 1) hn hf hhom (Fin.snoc U i)
  simp_rw [hdiag]
  rw [h]
  push_cast
  ring

lemma sum_sq_oddOneTrace_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n,
        (∑ k : Fin n, oddOneSymSliceMatrix f i U k k) ^ 2 =
      (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f := by
  classical
  have hmass : hsNormSqBarycenter (2 * t + 1) f =
      ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n,
        (barycenter (2 * t + 1) f (Fin.snoc U i)) ^ 2 := by
    unfold hsNormSqBarycenter
    exact sum_snoc_index _
  rw [hmass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [oddOneSlice_trace_eq hn f hf hhom i U]
  ring

/-! ## The sphere integral -/

lemma sum_const_mul₂ {n : ℕ} {β : Type*} [Fintype β] (c : ℝ) (H : Fin n → β → ℝ) :
    (∑ i : Fin n, ∑ U : β, c * H i U) = c * ∑ i : Fin n, ∑ U : β, H i U := by
  calc
    (∑ i : Fin n, ∑ U : β, c * H i U) = ∑ i : Fin n, c * ∑ U : β, H i U := by
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = c * ∑ i : Fin n, ∑ U : β, H i U := (Finset.mul_sum _ _ _).symm

lemma sum_two_add₂ {n : ℕ} {β : Type*} [Fintype β] (A B : Fin n → β → ℝ) :
    (∑ i : Fin n, ∑ U : β, (2 * A i U + B i U)) =
      2 * (∑ i : Fin n, ∑ U : β, A i U) + ∑ i : Fin n, ∑ U : β, B i U := by
  calc
    (∑ i : Fin n, ∑ U : β, (2 * A i U + B i U))
        = ∑ i : Fin n, ((2 * ∑ U : β, A i U) + ∑ U : β, B i U) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ i : Fin n, 2 * ∑ U : β, A i U) + ∑ i : Fin n, ∑ U : β, B i U := by
          rw [Finset.sum_add_distrib]
    _ = 2 * (∑ i : Fin n, ∑ U : β, A i U) + ∑ i : Fin n, ∑ U : β, B i U := by
          rw [← Finset.mul_sum]

lemma integrable_oddOne_quadratic {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (i : Fin n) (U : Fin (2 * t) → Fin n) :
    Integrable (fun θ : Fin n → ℝ =>
      (∑ k : Fin n, ∑ l : Fin n,
        oddOneSymSliceMatrix f i U k l * θ k * θ l) ^ 2) (sphereLaw n) :=
  integrable_sq_matrix_quadratic_general hn (oddOneSymSliceMatrix f i U)

lemma integrable_oddOne_quadratic_sum {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (i : Fin n) :
    Integrable (fun θ : Fin n → ℝ =>
      ∑ U : Fin (2 * t) → Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
          oddOneSymSliceMatrix f i U k l * θ k * θ l) ^ 2) (sphereLaw n) := by
  apply integrable_finsetSum Finset.univ
  intro U _
  exact integrable_oddOne_quadratic hn f i U

lemma integrable_oddOne_vector_sq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (i : Fin n) :
    Integrable (fun θ : Fin n → ℝ =>
      (oddOneLowerVector (barycenter (2 * t + 3) f) θ i) ^ 2) (sphereLaw n) := by
  have hq := (integrable_oddOne_quadratic_sum (t := t) hn f i).const_mul
    ((2 * (t : ℝ) + 3) ^ 2)
  have hmeas : AEStronglyMeasurable
      (fun θ : Fin n → ℝ =>
        (oddOneLowerVector (barycenter (2 * t + 3) f) θ i) ^ 2) (sphereLaw n) := by
    have hmeas' : Measurable
        (fun θ : Fin n → ℝ =>
          (oddOneLowerVector (barycenter (2 * t + 3) f) θ i) ^ 2) := by
      dsimp [oddOneLowerVector, oddOneCoeff]
      fun_prop
    exact hmeas'.aestronglyMeasurable
  apply hq.mono' hmeas
  filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact oddOneVector_sq_le f θ hθ i

set_option maxHeartbeats 4000000 in
/-- **Sphere estimate, odd source degree `2t + 3`, target level one.**  For `0`-homogeneous
`f ∈ L²(γⁿ)` and any coordinate `r`,
`E_θ ∑_i (oddOneLowerVector (b_{2t+3} f) θ i)² ≤ (E_θ θ_r⁴ / 3) · (2t+3)² (2 ‖b_{2t+3}‖² +
(2t+1)² ‖b_{2t+1}‖²)`.
The proof combines the Cauchy–Schwarz reduction `oddOneVector_sq_le`, the fourth-moment
identity, the Frobenius mass and the diagonal trace identity.  At `t = 1` the two coefficients
are `2 · 25 = 50` and `25 · 9 = 225`, the degree-five constants. -/
lemma integral_oddOne_vector_sq_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ, ∑ i : Fin n,
        (oddOneLowerVector (barycenter (2 * t + 3) f) θ i) ^ 2
        ∂(sphereLaw n) ≤
      (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        ((2 * (t : ℝ) + 3) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 3) f +
            (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f)) := by
  classical
  let c : ℝ := (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    (2 * (t : ℝ) + 3) ^ 2 *
      ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
          oddOneSymSliceMatrix f i U k l * θ k * θ l) ^ 2
  have hleft : Integrable (fun θ : Fin n → ℝ =>
      ∑ i : Fin n, (oddOneLowerVector (barycenter (2 * t + 3) f) θ i) ^ 2)
      (sphereLaw n) := by
    apply integrable_finsetSum Finset.univ
    intro i _
    exact integrable_oddOne_vector_sq hn f i
  have hgsum : Integrable (fun θ : Fin n → ℝ =>
      ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
          oddOneSymSliceMatrix f i U k l * θ k * θ l) ^ 2) (sphereLaw n) := by
    apply integrable_finsetSum Finset.univ
    intro i _
    exact integrable_oddOne_quadratic_sum hn f i
  have hg : Integrable g (sphereLaw n) := hgsum.const_mul _
  have hpoint : (fun θ : Fin n → ℝ =>
      ∑ i : Fin n, (oddOneLowerVector (barycenter (2 * t + 3) f) θ i) ^ 2) ≤ᵐ[
        sphereLaw n] g := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => oddOneVector_sq_le f θ hθ i)
  have hquad : ∀ (i : Fin n) (U : Fin (2 * t) → Fin n),
      ∫ θ : Fin n → ℝ,
          (∑ k : Fin n, ∑ l : Fin n,
            oddOneSymSliceMatrix f i U k l * θ k * θ l) ^ 2 ∂(sphereLaw n) =
        c * (2 * (∑ k : Fin n, ∑ l : Fin n,
            (oddOneSymSliceMatrix f i U k l) ^ 2) +
          (∑ k : Fin n, oddOneSymSliceMatrix f i U k k) ^ 2) := fun i U =>
    integral_sq_quadraticForm_sphereLaw hn (oddOneSymSliceMatrix f i U)
      (oddOneSymSliceMatrix_isSymm f i U) r
  have hmass :
      (∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ k : Fin n, ∑ l : Fin n,
            (oddOneSymSliceMatrix f i U k l) ^ 2) +
          (∑ k : Fin n, oddOneSymSliceMatrix f i U k k) ^ 2)) ≤
      2 * hsNormSqBarycenter (2 * t + 3) f +
        (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f := by
    rw [sum_two_add₂
      (fun i U => ∑ k : Fin n, ∑ l : Fin n,
        (oddOneSymSliceMatrix f i U k l) ^ 2)
      (fun i U => (∑ k : Fin n, oddOneSymSliceMatrix f i U k k) ^ 2)]
    rw [sum_sq_oddOneTrace_eq hn f hf hhom]
    have hF := sum_sq_oddOneSym_le (t := t) f
    linarith
  have hswapint :
      ∫ θ : Fin n → ℝ,
          ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ k : Fin n, ∑ l : Fin n,
              oddOneSymSliceMatrix f i U k l * θ k * θ l) ^ 2
          ∂(sphereLaw n) =
        ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n,
          c * (2 * (∑ k : Fin n, ∑ l : Fin n,
              (oddOneSymSliceMatrix f i U k l) ^ 2) +
            (∑ k : Fin n, oddOneSymSliceMatrix f i U k k) ^ 2) := by
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun i _ => integrable_oddOne_quadratic_sum hn f i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun U _ => integrable_oddOne_quadratic hn f i U)]
    refine Finset.sum_congr rfl fun U _ => hquad i U
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    ∫ θ : Fin n → ℝ, ∑ i : Fin n,
        (oddOneLowerVector (barycenter (2 * t + 3) f) θ i) ^ 2 ∂(sphereLaw n) ≤
      ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) := integral_mono_ae hleft hg hpoint
    _ = (2 * (t : ℝ) + 3) ^ 2 *
        ∫ θ : Fin n → ℝ,
          ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ k : Fin n, ∑ l : Fin n,
              oddOneSymSliceMatrix f i U k l * θ k * θ l) ^ 2
          ∂(sphereLaw n) := by
      dsimp [g]
      rw [MeasureTheory.integral_const_mul]
    _ = (2 * (t : ℝ) + 3) ^ 2 *
        (c * ∑ i : Fin n, ∑ U : Fin (2 * t) → Fin n,
          (2 * (∑ k : Fin n, ∑ l : Fin n,
              (oddOneSymSliceMatrix f i U k l) ^ 2) +
            (∑ k : Fin n, oddOneSymSliceMatrix f i U k k) ^ 2)) := by
      rw [hswapint, sum_const_mul₂]
    _ ≤ (2 * (t : ℝ) + 3) ^ 2 *
        (c * (2 * hsNormSqBarycenter (2 * t + 3) f +
          (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hmass hc0
    _ = c * ((2 * (t : ℝ) + 3) ^ 2 *
        (2 * hsNormSqBarycenter (2 * t + 3) f +
          (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f)) := by ring

set_option maxHeartbeats 3000000 in
/-- The sphere average of the projection form at source degree `2t + 3` is at most
`((2t+3)!⁻¹ c_{t+1})² · (E_θ θ_r⁴ / 3) · (2t+3)² (2 ‖b_{2t+3}‖² + (2t+1)² ‖b_{2t+1}‖²)`. -/
theorem lintegral_oddOneProjectionForm_sphere_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (oddOneProjectionForm (s := t + 1) (barycenter (2 * t + 3) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        (((Nat.factorial (2 * t + 3) : ℝ)⁻¹ * normalEvenHermiteCoeff (t + 1)) ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((2 * (t : ℝ) + 3) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 3) f +
                (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f)))) := by
  classical
  let c : ℝ := (Nat.factorial (2 * t + 3) : ℝ)⁻¹ * normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ i : Fin n, (oddOneLowerVector (barycenter (2 * t + 3) f) θ i) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    apply integrable_finsetSum Finset.univ
    intro i _
    exact integrable_oddOne_vector_sq hn f i
  have hcg : Integrable (fun θ => c ^ 2 * g θ) (sphereLaw n) := hg.const_mul (c ^ 2)
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c ^ 2 * g θ := by
    filter_upwards [] with θ
    dsimp [g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ => ENNReal.ofReal
        (oddOneProjectionForm (s := t + 1) (barycenter (2 * t + 3) f)
          (projPerpMatrix θ))) ≤ᵐ[sphereLaw n]
      (fun θ => ENNReal.ofReal (c ^ 2 * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    have hle : oddOneProjectionForm (s := t + 1) (barycenter (2 * t + 3) f)
          (projPerpMatrix θ) ≤
        ((Nat.factorial (2 * t + 3) : ℝ)⁻¹ * normalEvenHermiteCoeff (t + 1)) ^ 2 *
          ∑ i : Fin n, (oddOneLowerVector (barycenter (2 * t + 3) f) θ i) ^ 2 :=
      oddOneProjectionForm_projPerp_le (s := t + 1) (barycenter (2 * t + 3) f) θ hθ
    exact hle
  calc
    ∫⁻ θ, ENNReal.ofReal
        (oddOneProjectionForm (s := t + 1) (barycenter (2 * t + 3) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c ^ 2 * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c ^ 2 * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c ^ 2 * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c ^ 2 * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          ((2 * (t : ℝ) + 3) ^ 2 *
            (2 * hsNormSqBarycenter (2 * t + 3) f +
              (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f)))) := by
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
      simpa [g] using (integral_oddOne_vector_sq_le (t := t) hn f hf hhom r)
    _ = ENNReal.ofReal
        (((Nat.factorial (2 * t + 3) : ℝ)⁻¹ * normalEvenHermiteCoeff (t + 1)) ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((2 * (t : ℝ) + 3) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 3) f +
                (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f)))) := rfl

/-! ## The frame-average bound -/

/-- The constant `((2t+3)!⁻¹ c_{t+1})² (2t+3)² (2·(2t+3)! + (2t+1)² (2t+1)!)` of the bound
`lintegral_levelProjL2_one_odd_frame_le`, where `c_s = normalEvenHermiteCoeff s`.  At `t = 1` it
evaluates to `7350 / 1600 = 147 / 32`, the degree-five constant. -/
def oddOneLowerConst (t : ℕ) : ℝ :=
  ((Nat.factorial (2 * t + 3) : ℝ)⁻¹ * normalEvenHermiteCoeff (t + 1)) ^ 2 *
    ((2 * (t : ℝ) + 3) ^ 2 *
      (2 * (Nat.factorial (2 * t + 3) : ℝ) +
        (2 * (t : ℝ) + 1) ^ 2 * (Nat.factorial (2 * t + 1) : ℝ)))

lemma hsNormSqBarycenter_le_factorial {n k : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi n)) :
    hsNormSqBarycenter k f ≤ (Nat.factorial k : ℝ) * ‖hf.toLp f‖ ^ 2 := by
  rw [hsNormSqBarycenter_eq_factorial_mul_levelProj k f hf]
  exact mul_le_mul_of_nonneg_left
    (norm_sq_levelProjL2_le_norm_sq (n := n) (k := k) (hf.toLp f))
    (by positivity)

set_option maxHeartbeats 1000000 in
/-- **ECCC TR20-093 §6, odd source degree `2t + 3`, target level one.**  For a uniformly random
hyperplane frame `A` (`m + 1 = n`) and `0`-homogeneous `f ∈ L²(γⁿ)`,
`E_A ‖((f^{= 2t+3})|_V)^{= 1}‖² ≤ oddOneLowerConst t / (n (n+2)) · ‖f‖²`.

The case `t = 1` is `lintegral_levelProjL2_one_five_frame_le`.  The Cauchy–Schwarz weight tuple
has length `2t`, and the trace step is the diagonal contraction
`sum_barycenter_cons_diag_eq_neg_mul`. -/
theorem lintegral_levelProjL2_one_odd_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (t : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * t + 3) f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (oddOneLowerConst t / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have heq : ∫⁻ A, ENNReal.ofReal
      (‖levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * t + 3) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (oddOneProjectionForm (s := t + 1) (barycenter (2 * t + 3) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) :=
    lintegral_levelProjL2_one_odd_frame_eq_sphere hmn ν hν f (t + 1)
  rw [heq]
  refine (lintegral_oddOneProjectionForm_sphere_le (t := t) hn f hf hhom
    ⟨0, hn⟩).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [integral_pow_four_sphereLaw hn ⟨0, hn⟩]
  set N : ℝ := ‖hf.toLp f‖ ^ 2 with hN
  set D : ℝ := (n : ℝ) * ((n : ℝ) + 2) with hD
  have hDpos : 0 < D := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hD]; positivity
  have hA := hsNormSqBarycenter_le_factorial (k := 2 * t + 3) f hf
  have hB := hsNormSqBarycenter_le_factorial (k := 2 * t + 1) f hf
  have hstep :
      2 * hsNormSqBarycenter (2 * t + 3) f +
          (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f ≤
        (2 * (Nat.factorial (2 * t + 3) : ℝ) +
          (2 * (t : ℝ) + 1) ^ 2 * (Nat.factorial (2 * t + 1) : ℝ)) * N := by
    have hq : (0 : ℝ) ≤ (2 * (t : ℝ) + 1) ^ 2 := sq_nonneg _
    calc
      2 * hsNormSqBarycenter (2 * t + 3) f +
          (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f ≤
          2 * ((Nat.factorial (2 * t + 3) : ℝ) * N) +
            (2 * (t : ℝ) + 1) ^ 2 * ((Nat.factorial (2 * t + 1) : ℝ) * N) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left hB hq)
      _ = (2 * (Nat.factorial (2 * t + 3) : ℝ) +
          (2 * (t : ℝ) + 1) ^ 2 * (Nat.factorial (2 * t + 1) : ℝ)) * N := by ring
  set c2 : ℝ :=
    ((Nat.factorial (2 * t + 3) : ℝ)⁻¹ * normalEvenHermiteCoeff (t + 1)) ^ 2 with hc2
  have hc2pos : 0 ≤ c2 := by rw [hc2]; positivity
  have hK : (0 : ℝ) ≤ (2 * (t : ℝ) + 3) ^ 2 := sq_nonneg _
  have hthree : (3 / D) / 3 = D⁻¹ := by
    field_simp
  rw [hthree]
  have hfinal :
      c2 * (D⁻¹ * ((2 * (t : ℝ) + 3) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 3) f +
            (2 * (t : ℝ) + 1) ^ 2 * hsNormSqBarycenter (2 * t + 1) f))) ≤
        c2 * (D⁻¹ * ((2 * (t : ℝ) + 3) ^ 2 *
          ((2 * (Nat.factorial (2 * t + 3) : ℝ) +
            (2 * (t : ℝ) + 1) ^ 2 * (Nat.factorial (2 * t + 1) : ℝ)) * N))) := by
    have hDinv : (0 : ℝ) ≤ D⁻¹ := le_of_lt (inv_pos.2 hDpos)
    refine mul_le_mul_of_nonneg_left ?_ hc2pos
    refine mul_le_mul_of_nonneg_left ?_ hDinv
    exact mul_le_mul_of_nonneg_left hstep hK
  refine hfinal.trans (le_of_eq ?_)
  rw [oddOneLowerConst, hc2]
  field_simp

/-! ## The cases `t = 0` and `t = 1` -/

/-- `oddOneLowerConst 0 = 117 / 36`, the constant of the degree-three bound
`lintegral_lower_level_three_frame_le`, whose only surviving lower target level is `r = 1`.  This
checks the general coefficients at `t = 0`. -/
lemma oddOneLowerConst_zero : oddOneLowerConst 0 = (117 : ℝ) / 36 := by
  unfold oddOneLowerConst
  norm_num [Nat.factorial, normalEvenHermiteCoeff]

/-- `oddOneLowerConst 1 = 7350 / 1600 = 147 / 32`, the constant of the degree-five,
target-level-one bound `lintegral_levelProjL2_one_five_frame_le`. -/
lemma oddOneLowerConst_one : oddOneLowerConst 1 = (147 : ℝ) / 32 := by
  unfold oddOneLowerConst
  norm_num [Nat.factorial, normalEvenHermiteCoeff]

/-- The degree-five, target-level-one bound with constant `147/32`, obtained as the case `t = 1`
of `lintegral_levelProjL2_one_odd_frame_le`. -/
theorem lintegral_levelProjL2_one_five_frame_le_of_odd {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (((147 : ℝ) / 32) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have h := lintegral_levelProjL2_one_odd_frame_le hmn ν hν f hf hhom 1
  rw [oddOneLowerConst_one] at h
  have h5 : (2 * 1 + 3 : ℕ) = 5 := by norm_num
  rw [h5] at h
  exact h

end
end UniqueGames.EldanMoshkovitz
