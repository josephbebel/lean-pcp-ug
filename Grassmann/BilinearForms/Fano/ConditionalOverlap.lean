import Grassmann.BilinearForms.Fano.OverlapAgreement
import Grassmann.BilinearForms.ConditionalRulingIdentification

/-!
# Conditional overlap profiles on the Fano plane

Let `approx : NonzeroVector 3 → MatrixSpace 3 q → Sign` assign a sign function to each of the seven
planes of `F₂³`. For a point `x` and a plane `n` through `x`, the conditional overlap profile is the
average of `approx n` over the fibre `xᵀ T = z`, as a function of `z`. Conditional expectation is an
`L²` contraction, so the profiles of the three planes through `x` are close to each other whenever
the functions `approx n` are close to one sign function `g`.

At each point a reference plane is chosen whose disagreement with the other profiles is at most
average, and its profile is the decoded profile. The main theorem,
`fanoConditionalPlanePointDecodingError_le_sixteen_mul_commonAmbient`, bounds the average over
plane-point incidences of the squared distance to the decoded profile by `16` times the average
Hamming distance from the `approx n` to `g`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Normalized squared `L²` distance between two real functions on a finite
uniform probability space. -/
def realL2DistanceSq {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  Probability.avg (fun x ↦ (f x - g x) ^ 2)

/-- Squared real `L²` distance is symmetric. -/
theorem realL2DistanceSq_comm {α : Type*} [Fintype α] (f g : α → ℝ) :
    realL2DistanceSq f g = realL2DistanceSq g f := by
  unfold realL2DistanceSq
  apply Probability.avg_eq_of_const
  intro x
  ring

/-- The squared triangle inequality with the standard factor two. -/
theorem realL2DistanceSq_le_two_add_two {α : Type*} [Fintype α]
    (f g h : α → ℝ) :
    realL2DistanceSq f h ≤
      2 * realL2DistanceSq f g + 2 * realL2DistanceSq g h := by
  unfold realL2DistanceSq
  calc
    Probability.avg (fun x ↦ (f x - h x) ^ 2) ≤
        Probability.avg (fun x ↦
          2 * (f x - g x) ^ 2 + 2 * (g x - h x) ^ 2) := by
      apply Probability.avg_le_avg
      intro x
      nlinarith [sq_nonneg ((f x - g x) - (g x - h x))]
    _ = 2 * Probability.avg (fun x ↦ (f x - g x) ^ 2) +
        2 * Probability.avg (fun x ↦ (g x - h x) ^ 2) := by
      rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]

/-- The conditional overlap profile of a plane `n` through `x`: the function
`z ↦ E[approx n T | xᵀ T = z]`. -/
def fanoConditionalOverlapProfile {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) :
    (Fin q → F2) → ℝ :=
  conditionalRowAverage x.1 (fun T ↦ ((approx n.1 T : Sign) : ℝ))

/-- For a plane `n` through `x`, the average over the planes `m` through `x` of the squared `L²`
distance between the conditional profiles of `n` and `m`. -/
def fanoConditionalOverlapDisagreementRow {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) : ℝ :=
  Probability.avg (fun m : FanoPlanesThroughPoint x ↦
    realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
      (fanoConditionalOverlapProfile approx x m))

/-- The average squared `L²` distance between the conditional profiles of two independent uniformly
chosen planes through `x`. -/
def fanoPointConditionalOverlapDisagreement {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) : ℝ :=
  Probability.avg (fanoConditionalOverlapDisagreementRow approx x)

/-- A plane through `x` whose average squared distance to the profiles of the planes through `x`
(`fanoConditionalOverlapDisagreementRow`) is at most the average of these values. -/
def fanoConditionalOverlapReferencePlane {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) : FanoPlanesThroughPoint x :=
  Classical.choose
    (exists_le_avg (fanoConditionalOverlapDisagreementRow approx x))

/-- The decoded profile at `x`: the conditional profile of the reference plane
`fanoConditionalOverlapReferencePlane approx x`. -/
def fanoDecodedConditionalOverlapProfile {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) : (Fin q → F2) → ℝ :=
  fanoConditionalOverlapProfile approx x
    (fanoConditionalOverlapReferencePlane approx x)

/-- At each point, the average squared distance from the profiles of the incident planes to the
decoded profile is at most the pairwise disagreement `fanoPointConditionalOverlapDisagreement`. -/
theorem fanoPoint_conditionalDecodingError_le_pairwise {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) :
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
        (fanoDecodedConditionalOverlapProfile approx x)) ≤
      fanoPointConditionalOverlapDisagreement approx x := by
  have href := Classical.choose_spec
    (exists_le_avg (fanoConditionalOverlapDisagreementRow approx x))
  rw [fanoDecodedConditionalOverlapProfile]
  rw [show (fun n : FanoPlanesThroughPoint x ↦
      realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
        (fanoConditionalOverlapProfile approx x
          (fanoConditionalOverlapReferencePlane approx x))) =
      (fun n : FanoPlanesThroughPoint x ↦
        realL2DistanceSq
          (fanoConditionalOverlapProfile approx x
            (fanoConditionalOverlapReferencePlane approx x))
          (fanoConditionalOverlapProfile approx x n)) by
    funext n
    exact realL2DistanceSq_comm _ _]
  exact href

/-- Pairwise conditional-profile inconsistency is at most four times the
average squared distance to any common profile. -/
theorem fanoPoint_conditionalPairwise_le_four_mul_common {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) (common : (Fin q → F2) → ℝ) :
    fanoPointConditionalOverlapDisagreement approx x ≤
      4 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        realL2DistanceSq (fanoConditionalOverlapProfile approx x n) common) := by
  unfold fanoPointConditionalOverlapDisagreement
    fanoConditionalOverlapDisagreementRow
  calc
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
            (fanoConditionalOverlapProfile approx x m))) ≤
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            2 * realL2DistanceSq
                (fanoConditionalOverlapProfile approx x n) common +
              2 * realL2DistanceSq common
                (fanoConditionalOverlapProfile approx x m))) := by
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro m
      exact realL2DistanceSq_le_two_add_two _ common _
    _ = 4 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        realL2DistanceSq (fanoConditionalOverlapProfile approx x n) common) := by
      simp_rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
      rw [show Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          realL2DistanceSq common (fanoConditionalOverlapProfile approx x m)) =
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            realL2DistanceSq (fanoConditionalOverlapProfile approx x m) common) by
        apply Probability.avg_eq_of_const
        intro m
        exact realL2DistanceSq_comm _ _]
      ring

/-- The squared `L²` distance between the conditional profile of `approx n` at `x` and the
conditional profile of `g` at `x` is at most `4` times the Hamming distance from `approx n` to `g`:
conditioning contracts squared distance, and for sign functions squared distance is four times
Hamming distance. -/
theorem fanoConditionalOverlap_to_common_le_four_hamming {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (g : MatrixSpace 3 q → Sign) (x : NonzeroVector 3)
    (n : FanoPlanesThroughPoint x) :
    realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
        (conditionalRowAverage x.1 (fun T ↦ ((g T : Sign) : ℝ))) ≤
      4 * hammingDistance (approx n.1) g := by
  unfold realL2DistanceSq fanoConditionalOverlapProfile
  apply le_trans (avg_sq_sub_conditionalRowAverage_le x
    (fun T ↦ ((approx n.1 T : Sign) : ℝ))
    (fun T ↦ ((g T : Sign) : ℝ)))
  exact le_of_eq (avg_sq_sub_sign_eq_four_mul_hammingDistance (approx n.1) g)

/-- At a point `x`, the pairwise disagreement `fanoPointConditionalOverlapDisagreement` of the
conditional profiles is at most `16` times the average over the planes `n` through `x` of the
Hamming distance from `approx n` to `g`. -/
theorem fanoPoint_conditionalPairwise_le_sixteen_mul_commonAmbient {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (g : MatrixSpace 3 q → Sign) (x : NonzeroVector 3) :
    fanoPointConditionalOverlapDisagreement approx x ≤
      16 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        hammingDistance (approx n.1) g) := by
  apply le_trans (fanoPoint_conditionalPairwise_le_four_mul_common approx x
    (conditionalRowAverage x.1 (fun T ↦ ((g T : Sign) : ℝ))))
  calc
    4 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
          (conditionalRowAverage x.1 (fun T ↦ ((g T : Sign) : ℝ)))) ≤
        4 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          4 * hammingDistance (approx n.1) g) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Probability.avg_le_avg
      intro n
      exact fanoConditionalOverlap_to_common_le_four_hamming approx g x n
    _ = 16 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        hammingDistance (approx n.1) g) := by
      rw [Probability.avg_mul_left]
      ring

/-- The average over planes `n` and points `x ∈ n` of the squared distance from the conditional
profile of `n` at `x` to the decoded profile at `x`. -/
def fanoConditionalPlanePointDecodingError {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      realL2DistanceSq
        (fanoConditionalOverlapProfile approx x.1 ⟨n, x.2⟩)
        (fanoDecodedConditionalOverlapProfile approx x.1)))

/-- The average over the seven points of the pairwise profile disagreement
`fanoPointConditionalOverlapDisagreement`. -/
def fanoAverageConditionalOverlapDisagreement {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign) : ℝ :=
  Probability.avg (fanoPointConditionalOverlapDisagreement approx)

/-- The plane-point decoding error is at most the average pairwise profile disagreement. The proof
exchanges the plane and point averages over the incidences (`avg_avg_fanoIncidence_comm`) and
applies the pointwise bound. -/
theorem fanoConditionalPlanePointDecodingError_le_pairwise {q : ℕ}
    (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign) :
    fanoConditionalPlanePointDecodingError approx ≤
      fanoAverageConditionalOverlapDisagreement approx := by
  unfold fanoConditionalPlanePointDecodingError
    fanoAverageConditionalOverlapDisagreement
  rw [avg_avg_fanoIncidence_comm]
  apply Probability.avg_le_avg
  intro x
  exact fanoPoint_conditionalDecodingError_le_pairwise approx x

/-- The plane-point decoding error of the conditional overlap profiles is at most `16` times the
average Hamming distance from the seven functions `approx n` to `g`. -/
theorem fanoConditionalPlanePointDecodingError_le_sixteen_mul_commonAmbient
    {q : ℕ} (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (g : MatrixSpace 3 q → Sign) :
    fanoConditionalPlanePointDecodingError approx ≤
      16 * Probability.avg (fun n : NonzeroVector 3 ↦ hammingDistance (approx n) g) := by
  apply le_trans (fanoConditionalPlanePointDecodingError_le_pairwise approx)
  unfold fanoAverageConditionalOverlapDisagreement
  apply le_trans (Probability.avg_le_avg (fun x ↦
    fanoPoint_conditionalPairwise_le_sixteen_mul_commonAmbient approx g x))
  rw [Probability.avg_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← avg_avg_fanoIncidence_comm
    (weight := fun n (_ : FanoPlanePoint n) ↦ hammingDistance (approx n) g)]
  apply le_of_eq
  apply Probability.avg_eq_of_const
  intro n
  rw [Probability.avg_const]

end
end Grassmann.BilinearForms
