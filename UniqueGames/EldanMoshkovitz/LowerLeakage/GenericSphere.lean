import UniqueGames.EldanMoshkovitz.OddSource.One
import UniqueGames.EldanMoshkovitz.HermiteTensor.DiagonalTrace
import UniqueGames.EldanMoshkovitz.Sphere.Moments

/-!
# The generic same-parity sphere estimate

Sphere fourth-moment estimate for the lower-leakage calculation of Eldan–Moshkovitz, for a
source level `q + 2 * t + 2` and a target level `q`.

A source index tuple of length `q + 2 * t + 2` is written as two sphere slots `i, j` followed by
a target tuple `K` of length `q` and a residual tuple `U` of length `2 * t`
(`genericTargetSpherePath`). For fixed `K, U` the source barycenter gives an `n × n` slice
matrix; its symmetrization is the quadratic form integrated over the sphere. The diagonal trace
of the slice is computed exactly (it is `-(q + 2 * t)` times a barycenter of level `q + 2 * t`)
before any mass is bounded, so the factor `(q + 2 * t)²` appears in the final bound
`genericTargetSphere_integral_quadratic_le`. The estimate is used in
`UniqueGames.EldanMoshkovitz.LowerLeakage.GenericContraction`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The source tuple `(i, j, K, U)` of length `q + 2 * t + 2`: the two sphere slots `i, j`,
then the target tuple `K`, then the residual tuple `U`. -/
def genericTargetSpherePath {n q t : ℕ}
    (K : Fin q → Fin n) (i j : Fin n) (U : Fin (2 * t) → Fin n) :
    Fin (q + 2 * t + 2) → Fin n :=
  Fin.cons i (Fin.cons j (Fin.append K U))

/-- For fixed `K, U`, the `n × n` matrix `(i, j) ↦ b_{q+2t+2}(f)` at the source tuple
`(i, j, K, U)`. -/
def genericTargetSphereSliceMatrix {n q t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin q → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i j U)

/-- The symmetrization `(S + Sᵀ) / 2` of `genericTargetSphereSliceMatrix`. -/
def genericTargetSphereSymSliceMatrix {n q t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin q → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (genericTargetSphereSliceMatrix f K U i j +
      genericTargetSphereSliceMatrix f K U j i) / 2

lemma genericTargetSphereSymSliceMatrix_isSymm {n q t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin q → Fin n) (U : Fin (2 * t) → Fin n) :
    (genericTargetSphereSymSliceMatrix f K U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  dsimp [genericTargetSphereSymSliceMatrix]
  ring

/-- Summing over `K`, `U` and the two sphere slots `i, j` enumerates every source tuple of
length `q + 2 * t + 2` exactly once. -/

lemma genericTargetSphere_path_mass {n q t : ℕ}
    (F : (Fin (q + 2 * t + 2) → Fin n) → ℝ) :
    (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n, F (genericTargetSpherePath K i j U)) =
      ∑ I : Fin (q + 2 * t + 2) → Fin n, F I := by
  have happ {i j : Fin n} :
      (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
        F (genericTargetSpherePath K i j U)) =
        ∑ V : Fin (q + 2 * t) → Fin n,
          F (Fin.cons i (Fin.cons j V)) := by
    calc
      (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
          F (genericTargetSpherePath K i j U)) =
          ∑ x : (Fin q → Fin n) × (Fin (2 * t) → Fin n),
            F (Fin.cons i (Fin.cons j (Fin.append x.1 x.2))) := by
        simpa [genericTargetSpherePath] using
          (Fintype.sum_prod_type
            (fun x : (Fin q → Fin n) × (Fin (2 * t) → Fin n) =>
              F (Fin.cons i (Fin.cons j (Fin.append x.1 x.2))))).symm
      _ = ∑ V : Fin (q + 2 * t) → Fin n,
            F (Fin.cons i (Fin.cons j V)) := by
        exact Fintype.sum_equiv (Fin.appendEquiv q (2 * t))
          (fun x : (Fin q → Fin n) × (Fin (2 * t) → Fin n) =>
            F (Fin.cons i (Fin.cons j (Fin.append x.1 x.2))))
          (fun V : Fin (q + 2 * t) → Fin n =>
            F (Fin.cons i (Fin.cons j V)))
          (fun x => by rfl)
  calc
    (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
        ∑ i : Fin n, ∑ j : Fin n, F (genericTargetSpherePath K i j U)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ K : Fin q → Fin n,
          ∑ U : Fin (2 * t) → Fin n, F (genericTargetSpherePath K i j U) := by
      exact sum_comm₄ (fun K U i j => F (genericTargetSpherePath K i j U))
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ V : Fin (q + 2 * t) → Fin n,
          F (Fin.cons i (Fin.cons j V)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      exact happ
    _ = ∑ I : Fin (q + 2 * t + 2) → Fin n, F I := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ V : Fin (q + 2 * t) → Fin n,
            F (Fin.cons i (Fin.cons j V))) =
            ∑ i : Fin n, ∑ J : Fin (q + 2 * t + 1) → Fin n,
              F (Fin.cons i J) := by
          apply Finset.sum_congr rfl
          intro i hi
          simpa using
            (sum_cons_index (k := q + 2 * t) (n := n)
              (fun J : Fin (q + 2 * t + 1) → Fin n => F (Fin.cons i J))).symm
        _ = ∑ I : Fin (q + 2 * t + 2) → Fin n, F I := by
          simpa using
            (sum_cons_index (k := q + 2 * t + 1) (n := n) F).symm

lemma genericTargetSphereSym_mass_le {n q t : ℕ}
    (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (genericTargetSphereSymSliceMatrix f K U i j) ^ 2 ≤
      hsNormSqBarycenter (q + 2 * t + 2) f := by
  have hmass :
      hsNormSqBarycenter (q + 2 * t + 2) f =
        ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
          ∑ i : Fin n, ∑ j : Fin n,
            (genericTargetSphereSliceMatrix f K U i j) ^ 2 := by
    unfold hsNormSqBarycenter
    simpa [genericTargetSphereSliceMatrix] using
      (genericTargetSphere_path_mass
        (F := fun I => (barycenter (q + 2 * t + 2) f I) ^ 2)).symm
  rw [hmass]
  refine Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun U _ => ?_
  have hinner (K : Fin q → Fin n) (U : Fin (2 * t) → Fin n) :
      (∑ i : Fin n, ∑ j : Fin n,
        (genericTargetSphereSymSliceMatrix f K U i j) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        (genericTargetSphereSliceMatrix f K U i j) ^ 2 := by
    have hpoint (i j : Fin n) :
        (genericTargetSphereSymSliceMatrix f K U i j) ^ 2 ≤
        ((genericTargetSphereSliceMatrix f K U i j) ^ 2 +
          (genericTargetSphereSliceMatrix f K U j i) ^ 2) / 2 := by
      dsimp [genericTargetSphereSymSliceMatrix]
      nlinarith [sq_nonneg (genericTargetSphereSliceMatrix f K U i j -
        genericTargetSphereSliceMatrix f K U j i)]
    have hhalf :
        (∑ i : Fin n, ∑ j : Fin n,
          ((genericTargetSphereSliceMatrix f K U i j) ^ 2 +
            (genericTargetSphereSliceMatrix f K U j i) ^ 2) / 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (genericTargetSphereSliceMatrix f K U i j) ^ 2 := by
      have hswap :
          (∑ i : Fin n, ∑ j : Fin n,
            (genericTargetSphereSliceMatrix f K U j i) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n,
            (genericTargetSphereSliceMatrix f K U i j) ^ 2 := by
        rw [Finset.sum_comm]
      calc
        (∑ i : Fin n, ∑ j : Fin n,
            ((genericTargetSphereSliceMatrix f K U i j) ^ 2 +
              (genericTargetSphereSliceMatrix f K U j i) ^ 2) / 2) =
            ((∑ i : Fin n, ∑ j : Fin n,
                (genericTargetSphereSliceMatrix f K U i j) ^ 2) +
              (∑ i : Fin n, ∑ j : Fin n,
                (genericTargetSphereSliceMatrix f K U j i) ^ 2)) / 2 := by
          simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
            Finset.sum_mul]
        _ = ∑ i : Fin n, ∑ j : Fin n,
            (genericTargetSphereSliceMatrix f K U i j) ^ 2 := by
          rw [hswap]
          ring
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          (genericTargetSphereSymSliceMatrix f K U i j) ^ 2) ≤
          ∑ i : Fin n, ∑ j : Fin n,
            ((genericTargetSphereSliceMatrix f K U i j) ^ 2 +
              (genericTargetSphereSliceMatrix f K U j i) ^ 2) / 2 := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          hpoint i j
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (genericTargetSphereSliceMatrix f K U i j) ^ 2 := hhalf
  exact hinner _ _

/-- The trace of the symmetrized slice matrix is `-(q + 2 * t)` times the level-`(q + 2 * t)`
barycenter at `Fin.append K U`, for a zero-homogeneous `L²` function `f`. -/

lemma genericTargetSphereSlice_trace_eq {n q t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (K : Fin q → Fin n) (U : Fin (2 * t) → Fin n) :
    ∑ i : Fin n, genericTargetSphereSymSliceMatrix f K U i i =
      -((q + 2 * t : ℕ) : ℝ) *
        barycenter (q + 2 * t) f (Fin.append K U) := by
  have hdiag : ∀ i : Fin n,
      genericTargetSphereSymSliceMatrix f K U i i =
        barycenter (q + 2 * t + 2) f (genericTargetSpherePath K i i U) := by
    intro i
    dsimp [genericTargetSphereSymSliceMatrix, genericTargetSphereSliceMatrix]
    ring_nf
  have htrace :
      ∑ i : Fin n, barycenter (q + 2 * t + 2) f
          (genericTargetSpherePath K i i U) =
        -((q + 2 * t : ℕ) : ℝ) *
          barycenter (q + 2 * t) f (Fin.append K U) := by
    have h :=
      sum_barycenter_cons_diag_eq_neg_mul (k := q + 2 * t) hn hf hhom
        (Fin.append K U)
    simpa [genericTargetSpherePath] using h
  simp_rw [hdiag]
  exact htrace

lemma genericTargetSphere_append_mass {n q t : ℕ}
    (f : (Fin n → ℝ) → ℝ) :
    (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (barycenter (q + 2 * t) f (Fin.append K U)) ^ 2) =
      hsNormSqBarycenter (q + 2 * t) f := by
  unfold hsNormSqBarycenter
  calc
    (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (barycenter (q + 2 * t) f (Fin.append K U)) ^ 2) =
        ∑ x : (Fin q → Fin n) × (Fin (2 * t) → Fin n),
          (barycenter (q + 2 * t) f (Fin.append x.1 x.2)) ^ 2 := by
      simpa using
        (Fintype.sum_prod_type
          (fun x : (Fin q → Fin n) × (Fin (2 * t) → Fin n) =>
            (barycenter (q + 2 * t) f (Fin.append x.1 x.2)) ^ 2)).symm
    _ = ∑ V : Fin (q + 2 * t) → Fin n,
          (barycenter (q + 2 * t) f V) ^ 2 := by
      exact Fintype.sum_equiv (Fin.appendEquiv q (2 * t))
        (fun x : (Fin q → Fin n) × (Fin (2 * t) → Fin n) =>
          (barycenter (q + 2 * t) f (Fin.append x.1 x.2)) ^ 2)
        (fun V : Fin (q + 2 * t) → Fin n =>
          (barycenter (q + 2 * t) f V) ^ 2)
        (fun x => by rfl)

lemma genericTargetSphereTrace_mass_eq {n q t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, genericTargetSphereSymSliceMatrix f K U i i) ^ 2 =
      ((q + 2 * t : ℕ) : ℝ) ^ 2 * hsNormSqBarycenter (q + 2 * t) f := by
  simp_rw [genericTargetSphereSlice_trace_eq hn f hf hhom]
  simp only [neg_mul, neg_sq, mul_pow]
  let c : ℝ := (q + 2 * t : ℕ)
  let B : (Fin q → Fin n) → (Fin (2 * t) → Fin n) → ℝ := fun K U =>
    (barycenter (q + 2 * t) f (Fin.append K U)) ^ 2
  have hfactor :
      (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n, c ^ 2 * B K U) =
        c ^ 2 * ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n, B K U := by
    calc
      (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n, c ^ 2 * B K U) =
          ∑ K : Fin q → Fin n, c ^ 2 * ∑ U : Fin (2 * t) → Fin n, B K U := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.mul_sum]
      _ = c ^ 2 * ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n, B K U := by
        rw [Finset.mul_sum]
  calc
    (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
        ((q + 2 * t : ℕ) : ℝ) ^ 2 *
          (barycenter (q + 2 * t) f (Fin.append K U)) ^ 2) =
        c ^ 2 * ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n, B K U := by
      simpa [c, B] using hfactor
    _ = c ^ 2 * hsNormSqBarycenter (q + 2 * t) f := by
      rw [genericTargetSphere_append_mass f]
    _ = ((q + 2 * t : ℕ) : ℝ) ^ 2 * hsNormSqBarycenter (q + 2 * t) f := by
      dsimp [c]

/-- Integral over the uniform sphere of the summed squared slice quadratic forms, in terms of the
fourth moment of one coordinate: `E θ_r⁴ / 3` times `2 ‖S‖²_HS + (tr S)²`, summed over `K, U`. -/

lemma genericTargetSphere_integral_quadratic_eq {n q t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (r : Fin n) :
    ∫ θ : Fin n → ℝ,
        ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) =
      (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (genericTargetSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, genericTargetSphereSymSliceMatrix f K U i i) ^ 2) := by
  have hquad (K : Fin q → Fin n) (U : Fin (2 * t) → Fin n) :
      ∫ θ : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n,
            genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) =
        (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (genericTargetSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, genericTargetSphereSymSliceMatrix f K U i i) ^ 2) := by
    exact integral_sq_quadraticForm_sphereLaw hn
      (genericTargetSphereSymSliceMatrix f K U)
      (genericTargetSphereSymSliceMatrix_isSymm f K U) r
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
    (hf := fun K _ => by
      apply integrable_finsetSum Finset.univ
      intro U hU
      exact integrable_sq_matrix_quadratic_general hn
        (genericTargetSphereSymSliceMatrix f K U))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
    (hf := fun U _ => integrable_sq_matrix_quadratic_general hn
      (genericTargetSphereSymSliceMatrix f K U))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  exact hquad K U

/-- Sphere fourth-moment bound: the integral of the summed squared slice quadratic forms is at
most `E θ_r⁴ / 3 · (2 ‖b_{q+2t+2}(f)‖²_HS + (q + 2t)² ‖b_{q+2t}(f)‖²_HS)`, for a
zero-homogeneous `L²` function `f`. -/
lemma genericTargetSphere_integral_quadratic_le {n q t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ,
        ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            genericTargetSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) ≤
      (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * hsNormSqBarycenter (q + 2 * t + 2) f +
          ((q + 2 * t : ℕ) : ℝ) ^ 2 * hsNormSqBarycenter (q + 2 * t) f) := by
  have hF :
      ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
        ∑ i : Fin n, ∑ j : Fin n,
          (genericTargetSphereSymSliceMatrix f K U i j) ^ 2 ≤
        hsNormSqBarycenter (q + 2 * t + 2) f :=
    genericTargetSphereSym_mass_le f
  have hT :
      ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (∑ i : Fin n, genericTargetSphereSymSliceMatrix f K U i i) ^ 2 =
        ((q + 2 * t : ℕ) : ℝ) ^ 2 * hsNormSqBarycenter (q + 2 * t) f :=
    genericTargetSphereTrace_mass_eq hn f hf hhom
  have hfactor :
      (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (genericTargetSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, genericTargetSphereSymSliceMatrix f K U i i) ^ 2)) =
      2 * (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
        ∑ i : Fin n, ∑ j : Fin n,
          (genericTargetSphereSymSliceMatrix f K U i j) ^ 2) +
        ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, genericTargetSphereSymSliceMatrix f K U i i) ^ 2 := by
    calc
      (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (genericTargetSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, genericTargetSphereSymSliceMatrix f K U i i) ^ 2)) =
          ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (2 * (∑ i : Fin n, ∑ j : Fin n,
                (genericTargetSphereSymSliceMatrix f K U i j) ^ 2)) +
              ∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
                (∑ i : Fin n, genericTargetSphereSymSliceMatrix f K U i i) ^ 2 := by
        simp only [Finset.sum_add_distrib]
      _ = _ := by
        have hmul :
            (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
              2 * (∑ i : Fin n, ∑ j : Fin n,
                (genericTargetSphereSymSliceMatrix f K U i j) ^ 2)) =
            2 * (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
              ∑ i : Fin n, ∑ j : Fin n,
                (genericTargetSphereSymSliceMatrix f K U i j) ^ 2) := by
          calc
            (∑ K : Fin q → Fin n, ∑ U : Fin (2 * t) → Fin n,
                2 * (∑ i : Fin n, ∑ j : Fin n,
                  (genericTargetSphereSymSliceMatrix f K U i j) ^ 2)) =
                ∑ K : Fin q → Fin n, 2 * ∑ U : Fin (2 * t) → Fin n,
                  ∑ i : Fin n, ∑ j : Fin n,
                    (genericTargetSphereSymSliceMatrix f K U i j) ^ 2 := by
              apply Finset.sum_congr rfl
              intro K hK
              rw [Finset.mul_sum]
            _ = _ := by rw [Finset.mul_sum]
        rw [hmul]
  rw [genericTargetSphere_integral_quadratic_eq hn f r, hfactor, hT]
  apply mul_le_mul_of_nonneg_left
  · linarith
  · positivity

end
end UniqueGames.EldanMoshkovitz
