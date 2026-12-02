import UniqueGames.EldanMoshkovitz.OddSource.Five
import UniqueGames.EldanMoshkovitz.EvenSource.FourSphere
import UniqueGames.EldanMoshkovitz.HermiteTensor.DiagonalTrace
import UniqueGames.EldanMoshkovitz.Sphere.Moments

/-!
# Odd source level, target level five: the sphere estimate

Part of §6 of Eldan–Moshkovitz (ECCC TR20-093). For source level `2*t+7`, this file transports
the target-level-five square of `UniqueGames.EldanMoshkovitz.OddSource.Five` from the uniform
frame law to the sphere (`lintegral_levelProjL2_five_odd_frame_eq_sphere`) and bounds it there by
the sphere fourth moment and the diagonal trace. The result,
`lintegral_levelProjL2_five_odd_frame_le`, bounds the frame average of
`‖(f^{=2t+7}|_V)^{=5}‖²` by `oddFiveLowerConst t / (n (n+2)) · ‖f‖₂²`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz
noncomputable section

/-- The source tuple `(K 0, …, K 4, i, j, U)` of length `2 * t + 7`: the target tuple, the two
sphere slots `i, j`, then the residual tuple `U`. -/
def oddFiveSpherePath {n t : ℕ} (K : Fin 5 → Fin n) (i j : Fin n)
    (U : Fin (2 * t) → Fin n) : Fin (2 * t + 7) → Fin n :=
  Fin.cons (K 0) (Fin.cons (K 1) (Fin.cons (K 2) (Fin.cons (K 3)
    (Fin.cons (K 4) (Fin.cons i (Fin.cons j U))))))

/-- For fixed `K, U`, the `n × n` matrix `(i, j) ↦ b_{2t+7}(f)` at the source tuple
`oddFiveSpherePath K i j U`. -/
def oddFiveSphereSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 5 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => barycenter (2 * t + 7) f (oddFiveSpherePath K i j U)

/-- The symmetrization `(S + Sᵀ) / 2` of `oddFiveSphereSliceMatrix`. -/
def oddFiveSphereSymSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 5 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (oddFiveSphereSliceMatrix f K U i j +
      oddFiveSphereSliceMatrix f K U j i) / 2

lemma oddFiveSphereSymSliceMatrix_isSymm {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin 5 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    (oddFiveSphereSymSliceMatrix f K U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  dsimp [oddFiveSphereSymSliceMatrix]
  ring

lemma oddFiveSpherePath_eq_canonical {n t : ℕ} (K : Fin 5 → Fin n)
    (i j : Fin n) (U : Fin (2 * t) → Fin n) :
    oddFiveCanonicalPath K (Fin.cons i (Fin.cons j U)) =
      oddFiveSpherePath K i j U := by
  simp [oddFiveCanonicalPath, oddFiveSpherePath, Fin.insertNth_zero']

lemma oddFiveSphereAggregate_weighted {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) (K : Fin 5 → Fin n) :
    oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
        (projPerpMatrix θ) K =
      ((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
          (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1) *
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            oddFiveSphereSliceMatrix f K U i j * θ i * θ j) := by
  have hcollapse := oddFivePathAggregate_barycenter_eq_canonical
    (s := t) f (projPerpMatrix θ) K
  rw [hcollapse]
  let G : (Fin (2 * t + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * t + 7) f (oddFiveCanonicalPath K R) *
      (normalEvenHermiteCoeff (t + 1) *
        evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ) R)
  change ((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
      (2 * t + 3) : ℝ) * ∑ R, G R = _
  have hsplit1 :
      (∑ R : Fin (2 * t + 2) → Fin n, G R) =
        ∑ i : Fin n, ∑ R : Fin (2 * t + 1) → Fin n, G (Fin.cons i R) := by
    simpa using (sum_cons_index (k := 2 * t + 1) (n := n) G)
  have hsplit2 (i : Fin n) :
      (∑ R : Fin (2 * t + 1) → Fin n, G (Fin.cons i R)) =
        ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U)) := by
    simpa using (sum_cons_index (k := 2 * t) (n := n)
      (fun R : Fin (2 * t + 1) → Fin n => G (Fin.cons i R)))
  rw [hsplit1]
  simp_rw [hsplit2]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
        G (Fin.cons i (Fin.cons j U))) =
      normalEvenHermiteCoeff (t + 1) *
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            oddFiveSphereSliceMatrix f K U i j * θ i * θ j) := by
    let c : ℝ := normalEvenHermiteCoeff (t + 1)
    let w : (Fin (2 * t) → Fin n) → ℝ := fun U =>
      ∏ j : Fin (2 * t), θ (U j)
    let H : (Fin (2 * t) → Fin n) → Fin n → Fin n → ℝ := fun U i j =>
      oddFiveSphereSliceMatrix f K U i j * θ i * θ j
    have hfactor :
        (∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (c * w U) * H U i j) =
          c * ∑ U : Fin (2 * t) → Fin n, w U *
            (∑ i : Fin n, ∑ j : Fin n, H U i j) := by
      calc
        (∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (c * w U) * H U i j) =
            ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n,
              (c * w U) * ∑ j : Fin n, H U i j := by
          apply Finset.sum_congr rfl
          intro U hU
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
        _ = ∑ U : Fin (2 * t) → Fin n, c *
              (w U * ∑ i : Fin n, ∑ j : Fin n, H U i j) := by
          apply Finset.sum_congr rfl
          intro U hU
          calc
            (∑ i : Fin n, (c * w U) * ∑ j : Fin n, H U i j) =
                ∑ i : Fin n, c * (w U * ∑ j : Fin n, H U i j) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = c * ∑ i : Fin n, w U * ∑ j : Fin n, H U i j := by
              rw [Finset.mul_sum]
            _ = c * (w U * ∑ i : Fin n, ∑ j : Fin n, H U i j) := by
              congr 1
              rw [← Finset.mul_sum]
        _ = c * ∑ U : Fin (2 * t) → Fin n, w U *
              (∑ i : Fin n, ∑ j : Fin n, H U i j) := by
          rw [Finset.mul_sum]
    have hterm (U : Fin (2 * t) → Fin n) (i j : Fin n) :
        G (Fin.cons i (Fin.cons j U)) = (c * w U) * H U i j := by
      dsimp [G, c, w, H]
      rw [oddFiveSpherePath_eq_canonical]
      have hprod :
          evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ)
              (Fin.cons i (Fin.cons j U) : Fin (2 * (t + 1)) → Fin n) =
            θ i * θ j * ∏ q : Fin (2 * t), θ (U q) := by
        rw [← prod_eq_evenPairProductOfProjTwo_projPerpMatrix θ
          (s := t + 1)
          (Fin.cons i (Fin.cons j U) : Fin (2 * (t + 1)) → Fin n)]
        simp only [Nat.mul_succ]
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp
        ring
      rw [hprod]
      simp [oddFiveSphereSliceMatrix]
      ring
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U))) =
        ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          G (Fin.cons i (Fin.cons j U)) := by
        exact evenFourSphere_sum_comm₃
          (fun i j U => G (Fin.cons i (Fin.cons j U)))
      _ = ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (c * w U) * H U i j := by
        apply Finset.sum_congr rfl
        intro U hU
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm U i j
      _ = c * ∑ U : Fin (2 * t) → Fin n, w U *
            (∑ i : Fin n, ∑ j : Fin n, H U i j) := hfactor
      _ = _ := by rfl
  calc
    ((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
        (2 * t + 3) : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U)) =
      ((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
        (2 * t + 3) : ℝ) *
        (normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              oddFiveSphereSliceMatrix f K U i j * θ i * θ j)) := by
      rw [hsum]
    _ = _ := by ring

lemma oddFiveSphereAggregate_sq_le {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (K : Fin 5 → Fin n) :
    (oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
        (projPerpMatrix θ) K) ^ 2 ≤
      (((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
          (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)) ^ 2 *
        ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            oddFiveSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
  classical
  rw [oddFiveSphereAggregate_weighted f θ K]
  have hsym :
      (∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            oddFiveSphereSliceMatrix f K U i j * θ i * θ j)) =
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            oddFiveSphereSymSliceMatrix f K U i j * θ i * θ j) := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [evenFourSphere_sum_quadratic_sym]
    simp [oddFiveSphereSymSliceMatrix]
  rw [hsym, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (2 * t) → Fin n))
    (fun U : Fin (2 * t) → Fin n => ∏ j : Fin (2 * t), θ (U j))
    (fun U : Fin (2 * t) → Fin n =>
      ∑ i : Fin n, ∑ j : Fin n,
        oddFiveSphereSymSliceMatrix f K U i j * θ i * θ j)
  rw [evenFourSphere_sum_prod_sq_theta θ hθ (2 * t), one_mul] at hcs
  exact hcs

lemma oddFiveSphereSlice_trace_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (K : Fin 5 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    ∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i =
      -(2 * (t : ℝ) + 5) *
        barycenter (2 * t + 5) f
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U (K 0))
            (K 1)) (K 2)) (K 3)) (K 4)) := by
  have hdiag : ∀ i : Fin n,
      oddFiveSphereSymSliceMatrix f K U i i =
        barycenter (2 * t + 7) f (oddFiveSpherePath K i i U) := by
    intro i
    dsimp [oddFiveSphereSymSliceMatrix, oddFiveSphereSliceMatrix]
    ring
  have hmove (a : Fin n) (R : Fin (2 * t + 6) → Fin n) :
      barycenter (2 * t + 7) f (Fin.cons a R) =
        barycenter (2 * t + 7) f (Fin.snoc R a) := by
    simpa [Nat.add_assoc] using
      (barycenter_cons_eq_snoc (K := 2 * t + 6) f a R)
  have hrot (i : Fin n) :
      barycenter (2 * t + 7) f (oddFiveSpherePath K i i U) =
        barycenter (2 * t + 7) f
          (Fin.cons i (Fin.cons i
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U (K 0))
              (K 1)) (K 2)) (K 3)) (K 4)))) := by
    dsimp [oddFiveSpherePath]
    rw [hmove (K 0)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 1)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 2)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 3)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 4)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
  simp_rw [hdiag, hrot]
  have htrace :=
    sum_barycenter_cons_diag_eq_neg_mul (k := 2 * t + 5) hn hf hhom
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U (K 0))
        (K 1)) (K 2)) (K 3)) (K 4))
  rw [htrace]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma oddFiveSphereSlice_mass_eq {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (oddFiveSphereSliceMatrix f K U i j) ^ 2 =
      hsNormSqBarycenter (2 * t + 7) f := by
  classical
  let F : (Fin 5 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (oddFiveSphereSliceMatrix f K U i j) ^ 2
  have hK1 :
      (∑ K : Fin 5 → Fin n, F K) =
        ∑ k0 : Fin n, ∑ K4 : Fin 4 → Fin n, F (Fin.cons k0 K4) := by
    simpa using (sum_cons_index (k := 4) (n := n) F)
  have hK2 (k0 : Fin n) :
      (∑ K4 : Fin 4 → Fin n, F (Fin.cons k0 K4)) =
        ∑ k1 : Fin n, ∑ K3 : Fin 3 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 K3)) := by
    simpa using (sum_cons_index (k := 3) (n := n)
      (fun K4 : Fin 4 → Fin n => F (Fin.cons k0 K4)))
  have hK3 (k0 k1 : Fin n) :
      (∑ K3 : Fin 3 → Fin n,
        F (Fin.cons k0 (Fin.cons k1 K3))) =
        ∑ k2 : Fin n, ∑ K2 : Fin 2 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K2))) := by
    simpa using (sum_cons_index (k := 2) (n := n)
      (fun K3 : Fin 3 → Fin n =>
        F (Fin.cons k0 (Fin.cons k1 K3))))
  have hK4 (k0 k1 k2 : Fin n) :
      (∑ K2 : Fin 2 → Fin n,
        F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K2)))) =
        ∑ k3 : Fin n, ∑ K1 : Fin 1 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K1)))) := by
    simpa using (sum_cons_index (k := 1) (n := n)
      (fun K2 : Fin 2 → Fin n =>
        F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K2)))))
  have hK5 (k0 k1 k2 k3 : Fin n) :
      (∑ K1 : Fin 1 → Fin n,
        F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K1))))) =
        ∑ k4 : Fin n, ∑ K0 : Fin 0 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
            (Fin.cons k3 (Fin.cons k4 K0))))) := by
    simpa using (sum_cons_index (k := 0) (n := n)
      (fun K1 : Fin 1 → Fin n =>
        F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K1))))))
  have hnormal :
      hsNormSqBarycenter (2 * t + 7) f =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ k4 : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              (barycenter (2 * t + 7) f
                (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
                  (Fin.cons k4 (Fin.cons i (Fin.cons j U)))))))) ^ 2 := by
    let B : (Fin (2 * t + 7) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 7) f I) ^ 2
    have h1 :
        (∑ I : Fin (2 * t + 7) → Fin n, B I) =
          ∑ k0 : Fin n, ∑ I6 : Fin (2 * t + 6) → Fin n,
            B (Fin.cons k0 I6) := by
      simpa using (sum_cons_index (k := 2 * t + 6) (n := n) B)
    have h2 (k0 : Fin n) :
        (∑ I6 : Fin (2 * t + 6) → Fin n, B (Fin.cons k0 I6)) =
          ∑ k1 : Fin n, ∑ I5 : Fin (2 * t + 5) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 I5)) := by
      simpa using (sum_cons_index (k := 2 * t + 5) (n := n)
        (fun I6 : Fin (2 * t + 6) → Fin n => B (Fin.cons k0 I6)))
    have h3 (k0 k1 : Fin n) :
        (∑ I5 : Fin (2 * t + 5) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 I5))) =
          ∑ k2 : Fin n, ∑ I4 : Fin (2 * t + 4) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I4))) := by
      simpa using (sum_cons_index (k := 2 * t + 4) (n := n)
        (fun I5 : Fin (2 * t + 5) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 I5))))
    have h4 (k0 k1 k2 : Fin n) :
        (∑ I4 : Fin (2 * t + 4) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I4)))) =
          ∑ k3 : Fin n, ∑ I3 : Fin (2 * t + 3) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 I3)))) := by
      simpa using (sum_cons_index (k := 2 * t + 3) (n := n)
        (fun I4 : Fin (2 * t + 4) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I4)))))
    have h5 (k0 k1 k2 k3 : Fin n) :
        (∑ I3 : Fin (2 * t + 3) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 I3))))) =
          ∑ k4 : Fin n, ∑ I2 : Fin (2 * t + 2) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
              (Fin.cons k3 (Fin.cons k4 I2))))) := by
      simpa using (sum_cons_index (k := 2 * t + 2) (n := n)
        (fun I3 : Fin (2 * t + 3) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 I3))))))
    have h6 (k0 k1 k2 k3 k4 : Fin n) :
        (∑ I2 : Fin (2 * t + 2) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
            (Fin.cons k3 (Fin.cons k4 I2)))))) =
          ∑ i : Fin n, ∑ I1 : Fin (2 * t + 1) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
              (Fin.cons k3 (Fin.cons k4 (Fin.cons i I1)))))) := by
      simpa using (sum_cons_index (k := 2 * t + 1) (n := n)
        (fun I2 : Fin (2 * t + 2) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
            (Fin.cons k3 (Fin.cons k4 I2)))))))
    have h7 (k0 k1 k2 k3 k4 i : Fin n) :
        (∑ I1 : Fin (2 * t + 1) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
            (Fin.cons k3 (Fin.cons k4 (Fin.cons i I1))))))) =
          ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
              (Fin.cons k3 (Fin.cons k4 (Fin.cons i (Fin.cons j U))))))) := by
      simpa using (sum_cons_index (k := 2 * t) (n := n)
        (fun I1 : Fin (2 * t + 1) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
            (Fin.cons k3 (Fin.cons k4 (Fin.cons i I1))))))))
    unfold hsNormSqBarycenter
    rw [h1]
    simp_rw [h2, h3, h4, h5, h6, h7]
    rfl
  change (∑ K : Fin 5 → Fin n, F K) = _
  rw [hK1]
  simp_rw [hK2, hK3, hK4, hK5]
  simp only [F]
  simp
  have horder :
      (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
        ∑ k4 : Fin n, ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (oddFiveSphereSliceMatrix f
            (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
              (Fin.cons k4 (default : Fin 0 → Fin n)))))) U i j) ^ 2) =
      ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
        ∑ k4 : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          (oddFiveSphereSliceMatrix f
            (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
              (Fin.cons k4 (default : Fin 0 → Fin n)))))) U i j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k0 hk0
    apply Finset.sum_congr rfl
    intro k1 hk1
    apply Finset.sum_congr rfl
    intro k2 hk2
    apply Finset.sum_congr rfl
    intro k3 hk3
    apply Finset.sum_congr rfl
    intro k4 hk4
    exact (evenFourSphere_sum_comm₃
      (fun i j U =>
        (oddFiveSphereSliceMatrix f
          (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3
            (Fin.cons k4 (default : Fin 0 → Fin n)))))) U i j) ^ 2)).symm
  simp only [oddFiveSphereSliceMatrix, oddFiveSpherePath]
  exact horder.trans hnormal.symm

lemma oddFiveSphereSym_mass_le {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (oddFiveSphereSymSliceMatrix f K U i j) ^ 2 ≤
      hsNormSqBarycenter (2 * t + 7) f := by
  classical
  rw [← oddFiveSphereSlice_mass_eq f]
  have hpoint : ∀ (K : Fin 5 → Fin n) (U : Fin (2 * t) → Fin n)
      (i j : Fin n),
      (oddFiveSphereSymSliceMatrix f K U i j) ^ 2 ≤
        ((oddFiveSphereSliceMatrix f K U i j) ^ 2 +
          (oddFiveSphereSliceMatrix f K U j i) ^ 2) / 2 := by
    intro K U i j
    dsimp [oddFiveSphereSymSliceMatrix]
    nlinarith [sq_nonneg (oddFiveSphereSliceMatrix f K U i j -
      oddFiveSphereSliceMatrix f K U j i)]
  have hhalf : ∀ (K : Fin 5 → Fin n) (U : Fin (2 * t) → Fin n),
      (∑ i : Fin n, ∑ j : Fin n,
        ((oddFiveSphereSliceMatrix f K U i j) ^ 2 +
          (oddFiveSphereSliceMatrix f K U j i) ^ 2) / 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (oddFiveSphereSliceMatrix f K U i j) ^ 2 := by
    intro K U
    have hsw :
        (∑ i : Fin n, ∑ j : Fin n,
          (oddFiveSphereSliceMatrix f K U j i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (oddFiveSphereSliceMatrix f K U i j) ^ 2 := by
      rw [Finset.sum_comm]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          ((oddFiveSphereSliceMatrix f K U i j) ^ 2 +
            (oddFiveSphereSliceMatrix f K U j i) ^ 2) / 2) =
          ((∑ i : Fin n, ∑ j : Fin n,
              (oddFiveSphereSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n,
              (oddFiveSphereSliceMatrix f K U j i) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (oddFiveSphereSliceMatrix f K U i j) ^ 2 := by
        rw [hsw]
        ring
  refine Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun U _ => ?_
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        (oddFiveSphereSymSliceMatrix f K U i j) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((oddFiveSphereSliceMatrix f K U i j) ^ 2 +
            (oddFiveSphereSliceMatrix f K U j i) ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact hpoint K U i j
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (oddFiveSphereSliceMatrix f K U i j) ^ 2 := hhalf K U

set_option maxHeartbeats 4000000 in
lemma oddFiveSphereTrace_mass_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2 =
      (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f := by
  classical
  have hmass :
      hsNormSqBarycenter (2 * t + 5) f =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ k4 : Fin n, ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 5) f
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1)
                k2) k3) k4)) ^ 2 := by
    let B : (Fin (2 * t + 5) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 5) f I) ^ 2
    have h1 :
        (∑ I : Fin (2 * t + 5) → Fin n, B I) =
          ∑ k4 : Fin n, ∑ I4 : Fin (2 * t + 4) → Fin n,
            B (Fin.snoc I4 k4) := by
      simpa using (sum_snoc_index (K := 2 * t + 4) (n := n) B)
    have h2 (k4 : Fin n) :
        (∑ I4 : Fin (2 * t + 4) → Fin n, B (Fin.snoc I4 k4)) =
          ∑ k3 : Fin n, ∑ I3 : Fin (2 * t + 3) → Fin n,
            B (Fin.snoc (Fin.snoc I3 k3) k4) := by
      simpa using (sum_snoc_index (K := 2 * t + 3) (n := n)
        (fun I4 : Fin (2 * t + 4) → Fin n => B (Fin.snoc I4 k4)))
    have h3 (k4 k3 : Fin n) :
        (∑ I3 : Fin (2 * t + 3) → Fin n,
          B (Fin.snoc (Fin.snoc I3 k3) k4)) =
          ∑ k2 : Fin n, ∑ I2 : Fin (2 * t + 2) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc I2 k2) k3) k4) := by
      simpa using (sum_snoc_index (K := 2 * t + 2) (n := n)
        (fun I3 : Fin (2 * t + 3) → Fin n =>
          B (Fin.snoc (Fin.snoc I3 k3) k4)))
    have h4 (k4 k3 k2 : Fin n) :
        (∑ I2 : Fin (2 * t + 2) → Fin n,
          B (Fin.snoc (Fin.snoc (Fin.snoc I2 k2) k3) k4)) =
          ∑ k1 : Fin n, ∑ I1 : Fin (2 * t + 1) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc I1 k1) k2) k3) k4) := by
      simpa using (sum_snoc_index (K := 2 * t + 1) (n := n)
        (fun I2 : Fin (2 * t + 2) → Fin n =>
          B (Fin.snoc (Fin.snoc (Fin.snoc I2 k2) k3) k4)))
    have h5 (k4 k3 k2 k1 : Fin n) :
        (∑ I1 : Fin (2 * t + 1) → Fin n,
          B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc I1 k1) k2) k3) k4)) =
          ∑ k0 : Fin n, ∑ U : Fin (2 * t) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1)
              k2) k3) k4) := by
      simpa using (sum_snoc_index (K := 2 * t) (n := n)
        (fun I1 : Fin (2 * t + 1) → Fin n =>
          B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc I1 k1) k2) k3) k4)))
    let C : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ := fun k0 k1 k2 k3 k4 =>
      ∑ U : Fin (2 * t) → Fin n,
        B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1)
          k2) k3) k4)
    have horder :
        (∑ k4 : Fin n, ∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n,
          ∑ k0 : Fin n, C k0 k1 k2 k3 k4) =
          ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
            ∑ k4 : Fin n, C k0 k1 k2 k3 k4 := by
      calc
        (∑ k4 : Fin n, ∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n,
            ∑ k0 : Fin n, C k0 k1 k2 k3 k4) =
            ∑ k4 : Fin n, ∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k0 : Fin n,
              ∑ k1 : Fin n, C k0 k1 k2 k3 k4 := by
          apply Finset.sum_congr rfl
          intro k4 hk4
          apply Finset.sum_congr rfl
          intro k3 hk3
          apply Finset.sum_congr rfl
          intro k2 hk2
          rw [Finset.sum_comm]
        _ = ∑ k4 : Fin n, ∑ k3 : Fin n, ∑ k0 : Fin n, ∑ k2 : Fin n,
              ∑ k1 : Fin n, C k0 k1 k2 k3 k4 := by
          apply Finset.sum_congr rfl
          intro k4 hk4
          apply Finset.sum_congr rfl
          intro k3 hk3
          rw [Finset.sum_comm]
        _ = ∑ k4 : Fin n, ∑ k0 : Fin n, ∑ k3 : Fin n, ∑ k2 : Fin n,
              ∑ k1 : Fin n, C k0 k1 k2 k3 k4 := by
          apply Finset.sum_congr rfl
          intro k4 hk4
          rw [Finset.sum_comm]
        _ = ∑ k4 : Fin n, ∑ k0 : Fin n, ∑ k3 : Fin n, ∑ k1 : Fin n,
              ∑ k2 : Fin n, C k0 k1 k2 k3 k4 := by
          apply Finset.sum_congr rfl
          intro k4 hk4
          apply Finset.sum_congr rfl
          intro k0 hk0
          apply Finset.sum_congr rfl
          intro k3 hk3
          rw [Finset.sum_comm]
        _ = ∑ k4 : Fin n, ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k3 : Fin n,
              ∑ k2 : Fin n, C k0 k1 k2 k3 k4 := by
          apply Finset.sum_congr rfl
          intro k4 hk4
          apply Finset.sum_congr rfl
          intro k0 hk0
          rw [Finset.sum_comm]
        _ = ∑ k0 : Fin n, ∑ k4 : Fin n, ∑ k1 : Fin n, ∑ k3 : Fin n,
              ∑ k2 : Fin n, C k0 k1 k2 k3 k4 := by
          rw [Finset.sum_comm]
        _ = ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k4 : Fin n, ∑ k3 : Fin n,
              ∑ k2 : Fin n, C k0 k1 k2 k3 k4 := by
          apply Finset.sum_congr rfl
          intro k0 hk0
          rw [Finset.sum_comm]
        _ = ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k4 : Fin n, ∑ k2 : Fin n,
              ∑ k3 : Fin n, C k0 k1 k2 k3 k4 := by
          apply Finset.sum_congr rfl
          intro k0 hk0
          apply Finset.sum_congr rfl
          intro k1 hk1
          apply Finset.sum_congr rfl
          intro k4 hk4
          rw [Finset.sum_comm]
        _ = ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k4 : Fin n,
              ∑ k3 : Fin n, C k0 k1 k2 k3 k4 := by
          apply Finset.sum_congr rfl
          intro k0 hk0
          apply Finset.sum_congr rfl
          intro k1 hk1
          rw [Finset.sum_comm]
        _ = ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
              ∑ k4 : Fin n, C k0 k1 k2 k3 k4 := by
          apply Finset.sum_congr rfl
          intro k0 hk0
          apply Finset.sum_congr rfl
          intro k1 hk1
          apply Finset.sum_congr rfl
          intro k2 hk2
          rw [Finset.sum_comm]
    unfold hsNormSqBarycenter
    rw [h1]
    simp_rw [h2, h3, h4, h5]
    simpa [C] using horder
  simp_rw [oddFiveSphereSlice_trace_eq hn f hf hhom]
  simp only [neg_mul, neg_sq]
  let c : ℝ := 2 * (t : ℝ) + 5
  let G : (Fin 5 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n,
      (c * barycenter (2 * t + 5) f
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1))
          (K 2)) (K 3)) (K 4))) ^ 2
  have hK1 :
      (∑ K : Fin 5 → Fin n, G K) =
        ∑ k0 : Fin n, ∑ K4 : Fin 4 → Fin n, G (Fin.cons k0 K4) := by
    simpa using (sum_cons_index (k := 4) (n := n) G)
  have hK2 (k0 : Fin n) :
      (∑ K4 : Fin 4 → Fin n, G (Fin.cons k0 K4)) =
        ∑ k1 : Fin n, ∑ K3 : Fin 3 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 K3)) := by
    simpa using (sum_cons_index (k := 3) (n := n)
      (fun K4 : Fin 4 → Fin n => G (Fin.cons k0 K4)))
  have hK3 (k0 k1 : Fin n) :
      (∑ K3 : Fin 3 → Fin n,
        G (Fin.cons k0 (Fin.cons k1 K3))) =
        ∑ k2 : Fin n, ∑ K2 : Fin 2 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K2))) := by
    simpa using (sum_cons_index (k := 2) (n := n)
      (fun K3 : Fin 3 → Fin n =>
        G (Fin.cons k0 (Fin.cons k1 K3))))
  have hK4 (k0 k1 k2 : Fin n) :
      (∑ K2 : Fin 2 → Fin n,
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K2)))) =
        ∑ k3 : Fin n, ∑ K1 : Fin 1 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K1)))) := by
    simpa using (sum_cons_index (k := 1) (n := n)
      (fun K2 : Fin 2 → Fin n =>
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K2)))))
  have hK5 (k0 k1 k2 k3 : Fin n) :
      (∑ K1 : Fin 1 → Fin n,
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K1))))) =
        ∑ k4 : Fin n, ∑ K0 : Fin 0 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
            (Fin.cons k3 (Fin.cons k4 K0))))) := by
    simpa using (sum_cons_index (k := 0) (n := n)
      (fun K1 : Fin 1 → Fin n =>
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K1))))))
  have hcoord0 (x0 x1 x2 x3 x4 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 K0)))) : Fin 5 → Fin n) 0 = x0 := by rfl
  have hcoord1 (x0 x1 x2 x3 x4 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 K0)))) : Fin 5 → Fin n) 1 = x1 := by rfl
  have hcoord2 (x0 x1 x2 x3 x4 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 K0)))) : Fin 5 → Fin n) 2 = x2 := by rfl
  have hcoord3 (x0 x1 x2 x3 x4 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 K0)))) : Fin 5 → Fin n) 3 = x3 := by rfl
  have hcoord4 (x0 x1 x2 x3 x4 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3
        (Fin.cons x4 K0)))) : Fin 5 → Fin n) 4 = x4 := by rfl
  change (∑ K : Fin 5 → Fin n, G K) =
    (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f
  rw [hK1]
  simp_rw [hK2, hK3, hK4, hK5]
  simp only [G]
  simp only [hcoord0, hcoord1, hcoord2, hcoord3, hcoord4]
  simp
  rw [hmass]
  simp only [c, mul_pow]
  simp [Finset.mul_sum]

set_option maxHeartbeats 4000000 in
lemma oddFiveSphere_integral_aggregate_sq_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ, ∑ K : Fin 5 → Fin n,
        (oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
            (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 7) f +
            (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f)) := by
  classical
  let c : ℝ := (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3
  let a : ℝ := ((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
      (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        oddFiveSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 5 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          oddFiveSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (oddFiveSphereSymSliceMatrix f K U)
  have hgsum : Integrable g (sphereLaw n) := by
    dsimp [g]
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro K hK
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro U hU
    exact hquad K U
  have hscaled : Integrable (fun θ : Fin n → ℝ => a ^ 2 * g θ)
      (sphereLaw n) := hgsum.const_mul (a ^ 2)
  have hpoint :
      (fun θ : Fin n → ℝ => ∑ K : Fin 5 → Fin n,
        (oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (oddFiveSphereAggregate_sq_le f θ hθ K))
  have hleft : Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 5 → Fin n,
        (oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
    have hmeas : Measurable (fun θ : Fin n → ℝ =>
        ∑ K : Fin 5 → Fin n,
          (oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
            (projPerpMatrix θ) K) ^ 2) := by
      have heven (I : Fin (2 * t + 2) → Fin n) :
          Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
            evenPairProductOfProjTwo (s := t + 1) pm I) := by
        unfold evenPairProductOfProjTwo evenPairProductOfProj
        apply Finset.measurable_prod
        intro q hq
        exact measurable_const.sub (measurable_matrix_entry _ _)
      have hagg (K : Fin 5 → Fin n) :
          Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
            oddFivePathAggregate (s := t)
              (barycenter (2 * t + 7) f) pm K) := by
        unfold oddFivePathAggregate
        apply Finset.measurable_sum
        intro I hI
        apply Finset.measurable_sum
        intro p hp
        apply Finset.measurable_sum
        intro q hq
        apply Finset.measurable_sum
        intro r0 hr0
        apply Finset.measurable_sum
        intro t0 ht0
        apply Finset.measurable_sum
        intro u hu
        have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
            if oddFivePathIndex I p q r0 t0 u = K then (1 : ℝ) else 0) :=
          measurable_const
        exact ((measurable_const.mul measurable_const).mul
          (heven (oddFiveResidualIndex I p q r0 t0 u))).mul hind
      apply Finset.measurable_sum
      intro K hK
      exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
    apply hscaled.mono' hmeas.aestronglyMeasurable
    filter_upwards [hpoint] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hθ
  have hquad_eq (K : Fin 5 → Fin n) (U : Fin (2 * t) → Fin n) :
      ∫ θ : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n,
            oddFiveSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) =
        c * (2 * (∑ i : Fin n, ∑ j : Fin n,
            (oddFiveSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2) := by
    dsimp [c]
    exact integral_sq_quadraticForm_sphereLaw hn
      (oddFiveSphereSymSliceMatrix f K U)
      (oddFiveSphereSymSliceMatrix_isSymm f K U) r
  have hswapint :
      ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) =
        ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          c * (2 * (∑ i : Fin n, ∑ j : Fin n,
              (oddFiveSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2) := by
    dsimp [g]
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun K _ => by
        apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
        intro U hU
        exact hquad K U)]
    apply Finset.sum_congr rfl
    intro K hK
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun U _ => hquad K U)]
    apply Finset.sum_congr rfl
    intro U hU
    exact hquad_eq K U
  have hfactor (H : (Fin 5 → Fin n) → (Fin (2 * t) → Fin n) → ℝ) :
      (∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
        c * ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
    calc
      (∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
          ∑ K : Fin 5 → Fin n, c * ∑ U : Fin (2 * t) → Fin n, H K U := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.mul_sum]
      _ = c * ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
        rw [Finset.mul_sum]
  have hfactor2 :
      (∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (oddFiveSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2)) =
        2 * ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (oddFiveSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2 := by
    calc
      (∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (oddFiveSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2)) =
          ∑ K : Fin 5 → Fin n,
            (2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (oddFiveSphereSymSliceMatrix f K U i j) ^ 2 +
              ∑ U : Fin (2 * t) → Fin n,
                (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ K : Fin 5 → Fin n,
            2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (oddFiveSphereSymSliceMatrix f K U i j) ^ 2) +
          ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = 2 * ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (oddFiveSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [← Finset.mul_sum]
  have hmass :
      (∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (oddFiveSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2)) ≤
        2 * hsNormSqBarycenter (2 * t + 7) f +
          (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f := by
    rw [hfactor2, oddFiveSphereTrace_mass_eq hn f hf hhom]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (oddFiveSphereSym_mass_le f) (by norm_num))
      (le_refl _)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    ∫ θ : Fin n → ℝ, ∑ K : Fin 5 → Fin n,
        (oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ∫ θ : Fin n → ℝ, a ^ 2 * g θ ∂(sphereLaw n) :=
        integral_mono_ae hleft hscaled hpoint
    _ = a ^ 2 * ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_const_mul]
    _ = a ^ 2 * (c *
          ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (2 * (∑ i : Fin n, ∑ j : Fin n,
                (oddFiveSphereSymSliceMatrix f K U i j) ^ 2) +
              (∑ i : Fin n, oddFiveSphereSymSliceMatrix f K U i i) ^ 2)) := by
      rw [hswapint, hfactor]
    _ ≤ a ^ 2 * (c *
          (2 * hsNormSqBarycenter (2 * t + 7) f +
            (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
      exact mul_le_mul_of_nonneg_left hmass hc0
    _ = ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
            (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 7) f +
            (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f)) := by
      dsimp [a, c]
      ring

set_option maxHeartbeats 7000000 in
lemma oddFivePathAggregate_applyRectTensor
    {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (2 * s + 7) → Fin n) → ℝ)
    (J : Fin 5 → Fin m) :
    ∑ I : Fin (2 * s + 7) → Fin n, b I *
        (∑ p : Fin (2 * s + 7), A (J 0) (I p) *
          (∑ q : Fin (2 * s + 6), A (J 1) ((Fin.removeNth p I) q) *
            (∑ r : Fin (2 * s + 5), A (J 2)
              ((Fin.removeNth q (Fin.removeNth p I)) r) *
              (∑ t : Fin (2 * s + 4), A (J 3)
                ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
                (∑ u : Fin (2 * s + 3), A (J 4)
                  ((Fin.removeNth t
                    (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u) *
                  (normalEvenHermiteCoeff (s + 1) *
                    evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
                      (oddFiveResidualIndex I p q r t u))))))) =
      applyRectTensor A (oddFivePathAggregate b (A.transpose * A)) J := by
  classical
  unfold applyRectTensor oddFivePathAggregate
  simp only [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let G : (Fin 5 → Fin n) → (Fin (2 * s + 7) → Fin n) →
      Fin (2 * s + 7) → Fin (2 * s + 6) → Fin (2 * s + 5) →
        Fin (2 * s + 4) → Fin (2 * s + 3) → ℝ :=
    fun K I p q r t u =>
      (b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
            (oddFiveResidualIndex I p q r t u) *
        (if oddFivePathIndex I p q r t u = K then 1 else 0)) *
        ∏ j : Fin 5, A (J j) (K j)
  change _ = ∑ K : Fin 5 → Fin n, ∑ I, ∑ p, ∑ q, ∑ r, ∑ t, ∑ u,
    G K I p q r t u
  have hswap :
      (∑ K : Fin 5 → Fin n, ∑ I : Fin (2 * s + 7) → Fin n,
        ∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
          ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
            ∑ u : Fin (2 * s + 3), G K I p q r t u) =
        ∑ I : Fin (2 * s + 7) → Fin n, ∑ p : Fin (2 * s + 7),
          ∑ q : Fin (2 * s + 6), ∑ r : Fin (2 * s + 5),
            ∑ t : Fin (2 * s + 4), ∑ u : Fin (2 * s + 3),
              ∑ K : Fin 5 → Fin n, G K I p q r t u := by
    calc
      _ = ∑ I : Fin (2 * s + 7) → Fin n, ∑ K : Fin 5 → Fin n,
          ∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
            ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
              ∑ u : Fin (2 * s + 3), G K I p q r t u := by
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 7) → Fin n, ∑ p : Fin (2 * s + 7),
          ∑ K : Fin 5 → Fin n, ∑ q : Fin (2 * s + 6),
            ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
              ∑ u : Fin (2 * s + 3), G K I p q r t u := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 7) → Fin n, ∑ p : Fin (2 * s + 7),
          ∑ q : Fin (2 * s + 6), ∑ K : Fin 5 → Fin n,
            ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
              ∑ u : Fin (2 * s + 3), G K I p q r t u := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 7) → Fin n, ∑ p : Fin (2 * s + 7),
          ∑ q : Fin (2 * s + 6), ∑ r : Fin (2 * s + 5),
            ∑ K : Fin 5 → Fin n, ∑ t : Fin (2 * s + 4),
              ∑ u : Fin (2 * s + 3), G K I p q r t u := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 7) → Fin n, ∑ p : Fin (2 * s + 7),
          ∑ q : Fin (2 * s + 6), ∑ r : Fin (2 * s + 5),
            ∑ t : Fin (2 * s + 4), ∑ K : Fin 5 → Fin n,
              ∑ u : Fin (2 * s + 3), G K I p q r t u := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 7) → Fin n, ∑ p : Fin (2 * s + 7),
          ∑ q : Fin (2 * s + 6), ∑ r : Fin (2 * s + 5),
            ∑ t : Fin (2 * s + 4), ∑ u : Fin (2 * s + 3),
              ∑ K : Fin 5 → Fin n, G K I p q r t u := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro u hu
  have hpath :
      ∑ K : Fin 5 → Fin n, G K I p q r t u =
        (b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
            (oddFiveResidualIndex I p q r t u)) *
          ∏ j : Fin 5, A (J j) (oddFivePathIndex I p q r t u j) := by
    dsimp [G]
    calc
      _ = ∑ K : Fin 5 → Fin n,
          ((b I * normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
                (oddFiveResidualIndex I p q r t u)) *
            (if oddFivePathIndex I p q r t u = K then 1 else 0)) *
              ∏ j : Fin 5, A (J j) (K j) := by rfl
      _ = _ := by
        rw [Finset.sum_eq_single (oddFivePathIndex I p q r t u)]
        · simp
        · intro K hK hne
          have hne' : oddFivePathIndex I p q r t u ≠ K := by
            intro h
            exact hne h.symm
          simp [hne']
        · simp
  rw [hpath]
  have hpath0 : oddFivePathIndex I p q r t u 0 = I p := by
    simp [oddFivePathIndex]
  have hpath1 : oddFivePathIndex I p q r t u 1 =
      (Fin.removeNth p I) q := by
    simp only [oddFivePathIndex]
    rw [show (1 : Fin 5) = Fin.succ (0 : Fin 4) by rfl, Fin.cases_succ]
    rfl
  have hpath2 : oddFivePathIndex I p q r t u 2 =
      (Fin.removeNth q (Fin.removeNth p I)) r := by
    simp only [oddFivePathIndex]
    rw [show (2 : Fin 5) = Fin.succ (1 : Fin 4) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) by rfl, Fin.cases_succ]
    rfl
  have hpath3 : oddFivePathIndex I p q r t u 3 =
      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
    simp only [oddFivePathIndex]
    rw [show (3 : Fin 5) = Fin.succ (2 : Fin 4) by rfl, Fin.cases_succ]
    rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by rfl, Fin.cases_succ]
    rfl
  have hpath4 : oddFivePathIndex I p q r t u 4 =
      (Fin.removeNth t
        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u := by
    simp only [oddFivePathIndex]
    rw [show (4 : Fin 5) = Fin.succ (3 : Fin 4) by rfl, Fin.cases_succ]
    rw [show (3 : Fin 4) = Fin.succ (2 : Fin 3) by rfl, Fin.cases_succ]
    rw [show (2 : Fin 3) = Fin.succ (1 : Fin 2) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl, Fin.cases_succ]
  simp only [Fin.prod_univ_succ]
  rw [hpath0]
  have hpath1' : oddFivePathIndex I p q r t u (Fin.succ (0 : Fin 4)) =
      (Fin.removeNth p I) q := by
    change oddFivePathIndex I p q r t u (1 : Fin 5) = _
    exact hpath1
  rw [hpath1']
  have hpath2' :
      oddFivePathIndex I p q r t u
          (Fin.succ (Fin.succ (0 : Fin 3))) =
        (Fin.removeNth q (Fin.removeNth p I)) r := by
    change oddFivePathIndex I p q r t u (2 : Fin 5) = _
    exact hpath2
  rw [hpath2']
  have hpath3' :
      oddFivePathIndex I p q r t u
          (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) =
        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
    change oddFivePathIndex I p q r t u (3 : Fin 5) = _
    exact hpath3
  rw [hpath3']
  have hpath4' :
      oddFivePathIndex I p q r t u
          (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) =
        (Fin.removeNth t
          (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u := by
    change oddFivePathIndex I p q r t u (4 : Fin 5) = _
    exact hpath4
  rw [hpath4']
  simp only [Fin.prod_univ_zero]
  have hJ1 : J (Fin.succ (0 : Fin 4)) = J (1 : Fin 5) := by rfl
  have hJ2 :
      J (Fin.succ (Fin.succ (0 : Fin 3))) = J (2 : Fin 5) := by rfl
  have hJ3 :
      J (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) = J (3 : Fin 5) := by rfl
  have hJ4 :
      J (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) =
        J (4 : Fin 5) := by rfl
  rw [hJ1, hJ2, hJ3, hJ4]
  ring

/-- The finite form `(1 / 5!) ∑_K ((2s+7)!⁻¹ · (pm-projected five-slot aggregate)_K)²`; at
`pm = Aᵀ A` it is the squared level-5 norm of the restricted source level
(`norm_sq_levelProjL2_five_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm`). -/
def oddFiveProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 7) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Nat.factorial 5 : ℝ)⁻¹ *
    ∑ K : Fin 5 → Fin n,
      ((Nat.factorial (2 * s + 7) : ℝ)⁻¹ *
        applyTensor pm (oddFivePathAggregate (s := s) b pm) K) ^ 2

lemma oddFiveProjectionForm_projPerp_le_aggregate
    {n s : ℕ} (b : (Fin (2 * s + 7) → Fin n) → ℝ)
    (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ = 1) :
    oddFiveProjectionForm b (projPerpMatrix θ) ≤
      (Nat.factorial 5 : ℝ)⁻¹ * (Nat.factorial (2 * s + 7) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 5 → Fin n,
          (oddFivePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
  classical
  have happly := sum_sq_applyTensor_le_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)
    (oddFivePathAggregate (s := s) b (projPerpMatrix θ))
  let c : ℝ := (Nat.factorial (2 * s + 7) : ℝ)⁻¹
  have hscaled :
      ∑ K : Fin 5 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (oddFivePathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
        ∑ K : Fin 5 → Fin n,
          (c * oddFivePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
    calc
      ∑ K : Fin 5 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (oddFivePathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 =
          c ^ 2 * ∑ K : Fin 5 → Fin n,
            (applyTensor (projPerpMatrix θ)
              (oddFivePathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        simp only [mul_pow]
        rw [← Finset.mul_sum]
      _ ≤ c ^ 2 * ∑ K : Fin 5 → Fin n,
          (oddFivePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left happly (sq_nonneg c)
      _ = ∑ K : Fin 5 → Fin n,
          (c * oddFivePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        simp only [mul_pow]
        rw [Finset.mul_sum]
  unfold oddFiveProjectionForm
  calc
    (Nat.factorial 5 : ℝ)⁻¹ *
        ∑ K : Fin 5 → Fin n,
          ((Nat.factorial (2 * s + 7) : ℝ)⁻¹ *
            applyTensor (projPerpMatrix θ)
              (oddFivePathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
      (Nat.factorial 5 : ℝ)⁻¹ *
        ∑ K : Fin 5 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (oddFivePathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        rfl
    _ ≤ (Nat.factorial 5 : ℝ)⁻¹ *
        ∑ K : Fin 5 → Fin n,
          (c * oddFivePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (Nat.factorial 5 : ℝ)⁻¹ * (Nat.factorial (2 * s + 7) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 5 → Fin n,
          (oddFivePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
      calc
        _ = (Nat.factorial 5 : ℝ)⁻¹ * (c ^ 2 *
            ∑ K : Fin 5 → Fin n,
              (oddFivePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2) := by
              simp [mul_pow, Finset.mul_sum]
        _ = _ := by
          dsimp [c]
          ring

set_option maxHeartbeats 7000000 in
lemma norm_sq_levelProjL2_five_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 5
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 7) f)))‖ ^ 2 =
      oddFiveProjectionForm (barycenter (2 * s + 7) f)
        (A.transpose * A) := by
  have hgeneric :=
    norm_sq_levelProjL2_five_restrictPoly_levelTruncMv_even_of_normal
      (s := s) hmn A hA hθ hAθ f
  have hpm : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hprod (I : Fin (2 * s + 7) → Fin n)
      (p : Fin (2 * s + 7)) (q : Fin (2 * s + 6))
      (r : Fin (2 * s + 5)) (t : Fin (2 * s + 4))
      (u : Fin (2 * s + 3)) :
      ∏ j : Fin (2 * s + 2), θ
          ((Fin.removeNth u
            (Fin.removeNth t
              (Fin.removeNth r
                (Fin.removeNth q (Fin.removeNth p I))))) j) =
        evenPairProductOfProjTwo (s := s + 1) (projPerpMatrix θ)
          (oddFiveResidualIndex I p q r t u) := by
    exact prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := s + 1) θ
      (Fin.removeNth u
        (Fin.removeNth t
          (Fin.removeNth r
            (Fin.removeNth q (Fin.removeNth p I)))))
  simp_rw [hprod, ← hpm] at hgeneric
  have hcontract (a b c d e : Fin m) :
      ∑ I : Fin (2 * s + 7) → Fin n, barycenter (2 * s + 7) f I *
          (∑ p : Fin (2 * s + 7), A a (I p) *
            (∑ q : Fin (2 * s + 6),
              A b ((Fin.removeNth p I) q) *
                (∑ r : Fin (2 * s + 5),
                  A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                    (∑ t : Fin (2 * s + 4),
                      A d ((Fin.removeNth r
                        (Fin.removeNth q (Fin.removeNth p I))) t) *
                        (∑ u : Fin (2 * s + 3),
                          A e ((Fin.removeNth t
                            (Fin.removeNth r
                              (Fin.removeNth q (Fin.removeNth p I)))) u) *
                            (normalEvenHermiteCoeff (s + 1) *
                              evenPairProductOfProjTwo (s := s + 1)
                                (A.transpose * A)
                                (oddFiveResidualIndex I p q r t u))))))) =
        applyRectTensor A
          (oddFivePathAggregate (s := s)
            (barycenter (2 * s + 7) f) (A.transpose * A))
          (targetFiveIndex a b c d e) := by
    have h0 : targetFiveIndex a b c d e 0 = a := by rfl
    have h1 : targetFiveIndex a b c d e 1 = b := by rfl
    have h2 : targetFiveIndex a b c d e 2 = c := by rfl
    have h3 : targetFiveIndex a b c d e 3 = d := by rfl
    have h4 : targetFiveIndex a b c d e 4 = e := by rfl
    simpa only [h0, h1, h2, h3, h4] using
      (oddFivePathAggregate_applyRectTensor (s := s) A
        (barycenter (2 * s + 7) f) (targetFiveIndex a b c d e))
  simp_rw [hcontract] at hgeneric
  have hJidx (J : Fin 5 → Fin m) :
      targetFiveIndex (J 0) (J 1) (J 2) (J 3) (J 4) = J := by
    funext j
    fin_cases j <;> rfl
  simp_rw [hJidx] at hgeneric
  unfold oddFiveProjectionForm
  rw [hgeneric]
  simp only [mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA]

lemma measurable_oddFiveProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 7) → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      oddFiveProjectionForm b pm) := by
  classical
  have heven (I : Fin (2 * s + 2) → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenPairProductOfProjTwo (s := s + 1) pm I) := by
    unfold evenPairProductOfProjTwo evenPairProductOfProj
    apply Finset.measurable_prod
    intro q hq
    exact measurable_const.sub (measurable_matrix_entry _ _)
  have hagg (K : Fin 5 → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        oddFivePathAggregate (s := s) b pm K) := by
    unfold oddFivePathAggregate
    apply Finset.measurable_sum
    intro I hI
    apply Finset.measurable_sum
    intro p hp
    apply Finset.measurable_sum
    intro q hq
    apply Finset.measurable_sum
    intro r hr
    apply Finset.measurable_sum
    intro t ht
    apply Finset.measurable_sum
    intro u hu
    have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
        if oddFivePathIndex I p q r t u = K then (1 : ℝ) else 0) :=
      measurable_const
    exact ((measurable_const.mul measurable_const).mul
      (heven (oddFiveResidualIndex I p q r t u))).mul hind
  unfold oddFiveProjectionForm
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro K hK
  have happly : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      applyTensor pm (oddFivePathAggregate (s := s) b pm) K) := by
    unfold applyTensor
    apply Finset.measurable_sum
    intro I hI
    have hprod : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        ∏ j : Fin 5, pm (I j) (K j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact measurable_matrix_entry _ _
    exact (hagg I).mul hprod
  exact (measurable_const.mul happly).pow_const 2

/-- The frame average of the squared level-5 norm of the restricted level-`(2 * s + 7)` part of
`f` equals the sphere average of `oddFiveProjectionForm` at `I - θ θᵀ`. -/
theorem lintegral_levelProjL2_five_odd_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (s : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 5
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 7) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (oddFiveProjectionForm (barycenter (2 * s + 7) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (oddFiveProjectionForm (barycenter (2 * s + 7) f) Pm)) :=
    (measurable_oddFiveProjectionForm (barycenter (2 * s + 7) f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 5
            (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 7) f)))‖ ^ 2) =
        ENNReal.ofReal (oddFiveProjectionForm (barycenter (2 * s + 7) f)
          (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [norm_sq_levelProjL2_five_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
      (s := s) hmn A hA hθ hAθ f]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 5
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 7) f)))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (oddFiveProjectionForm (barycenter (2 * s + 7) f)
          (A.transpose * A)) ∂ν := lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (oddFiveProjectionForm (barycenter (2 * s + 7) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

lemma oddFiveSphere_integrable_aggregate_sum {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 5 → Fin n,
        (oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
  classical
  let a : ℝ := ((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
    (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 5 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        oddFiveSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 5 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          oddFiveSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (oddFiveSphereSymSliceMatrix f K U)
  have hgsum : Integrable g (sphereLaw n) := by
    dsimp [g]
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro K hK
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro U hU
    exact hquad K U
  have hscaled : Integrable (fun θ : Fin n → ℝ => a ^ 2 * g θ)
      (sphereLaw n) := hgsum.const_mul (a ^ 2)
  have hpoint :
      (fun θ : Fin n → ℝ => ∑ K : Fin 5 → Fin n,
        (oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (oddFiveSphereAggregate_sq_le f θ hθ K))
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 5 → Fin n,
        (oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
          (projPerpMatrix θ) K) ^ 2) := by
    have heven (I : Fin (2 * t + 2) → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenPairProductOfProjTwo (s := t + 1) pm I) := by
      unfold evenPairProductOfProjTwo evenPairProductOfProj
      apply Finset.measurable_prod
      intro q hq
      exact measurable_const.sub (measurable_matrix_entry _ _)
    have hagg (K : Fin 5 → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          oddFivePathAggregate (s := t)
            (barycenter (2 * t + 7) f) pm K) := by
      unfold oddFivePathAggregate
      apply Finset.measurable_sum
      intro I hI
      apply Finset.measurable_sum
      intro p hp
      apply Finset.measurable_sum
      intro q hq
      apply Finset.measurable_sum
      intro r0 hr0
      apply Finset.measurable_sum
      intro t0 ht0
      apply Finset.measurable_sum
      intro u hu
      have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          if oddFivePathIndex I p q r0 t0 u = K then (1 : ℝ) else 0) :=
        measurable_const
      exact ((measurable_const.mul measurable_const).mul
        (heven (oddFiveResidualIndex I p q r0 t0 u))).mul hind
    apply Finset.measurable_sum
    intro K hK
    exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
  apply hscaled.mono' hmeas.aestronglyMeasurable
  filter_upwards [hpoint] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hθ

set_option maxHeartbeats 3000000 in
lemma lintegral_oddFiveProjectionForm_sphere_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (oddFiveProjectionForm (barycenter (2 * t + 7) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((Nat.factorial 5 : ℝ)⁻¹ * (Nat.factorial (2 * t + 7) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
                (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 7) f +
                (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f)))) := by
  classical
  let c : ℝ := (Nat.factorial 5 : ℝ)⁻¹ *
    (Nat.factorial (2 * t + 7) : ℝ)⁻¹ ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 5 → Fin n,
      (oddFivePathAggregate (s := t) (barycenter (2 * t + 7) f)
        (projPerpMatrix θ) K) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    exact oddFiveSphere_integrable_aggregate_sum hn f
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ => ENNReal.ofReal
        (oddFiveProjectionForm (barycenter (2 * t + 7) f)
          (projPerpMatrix θ))) ≤ᵐ[sphereLaw n]
      (fun θ => ENNReal.ofReal (c * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    exact oddFiveProjectionForm_projPerp_le_aggregate
      (s := t) (barycenter (2 * t + 7) f) θ hθ
  calc
    ∫⁻ θ, ENNReal.ofReal
        (oddFiveProjectionForm (barycenter (2 * t + 7) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          ((((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
              (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)) ^ 2 *
            (2 * hsNormSqBarycenter (2 * t + 7) f +
              (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f)))) := by
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [c]; positivity)
      exact oddFiveSphere_integral_aggregate_sq_le hn f hf hhom r
    _ = ENNReal.ofReal
        ((Nat.factorial 5 : ℝ)⁻¹ * (Nat.factorial (2 * t + 7) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
                (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 7) f +
                (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f)))) := rfl

/-- The constant in `lintegral_levelProjL2_five_odd_frame_le`. -/
def oddFiveLowerConst (t : ℕ) : ℝ :=
  (Nat.factorial 5 : ℝ)⁻¹ * (Nat.factorial (2 * t + 7) : ℝ)⁻¹ ^ 2 *
    (((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
        (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)) ^ 2 *
      (2 * (Nat.factorial (2 * t + 7) : ℝ) +
        (2 * (t : ℝ) + 5) ^ 2 * (Nat.factorial (2 * t + 5) : ℝ))

set_option maxHeartbeats 1000000 in
/-- Averaged over a uniform codimension-one frame law, the squared level-5 norm of the
restriction of the level-`(2 * t + 7)` Hermite part of a zero-homogeneous `L²` function `f` is at
most `oddFiveLowerConst t / (n (n + 2)) · ‖f‖²`. -/
theorem lintegral_levelProjL2_five_odd_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (t : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 5
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * t + 7) f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (oddFiveLowerConst t /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have heq := lintegral_levelProjL2_five_odd_frame_eq_sphere hmn ν hν f t
  rw [heq]
  refine (lintegral_oddFiveProjectionForm_sphere_le hn f hf hhom
    ⟨0, hn⟩).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [integral_pow_four_sphereLaw hn ⟨0, hn⟩]
  set N : ℝ := ‖hf.toLp f‖ ^ 2 with hN
  set D : ℝ := (n : ℝ) * ((n : ℝ) + 2) with hD
  have hDpos : 0 < D := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hD]
    exact mul_pos hnpos (by linarith)
  have hA := hsNormSqBarycenter_le_factorial (k := 2 * t + 7) f hf
  have hB := hsNormSqBarycenter_le_factorial (k := 2 * t + 5) f hf
  have hstep :
      2 * hsNormSqBarycenter (2 * t + 7) f +
          (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f ≤
        (2 * (Nat.factorial (2 * t + 7) : ℝ) +
          (2 * (t : ℝ) + 5) ^ 2 *
            (Nat.factorial (2 * t + 5) : ℝ)) * N := by
    have hq : (0 : ℝ) ≤ (2 * (t : ℝ) + 5) ^ 2 := sq_nonneg _
    calc
      2 * hsNormSqBarycenter (2 * t + 7) f +
          (2 * (t : ℝ) + 5) ^ 2 * hsNormSqBarycenter (2 * t + 5) f ≤
          2 * ((Nat.factorial (2 * t + 7) : ℝ) * N) +
            (2 * (t : ℝ) + 5) ^ 2 *
              ((Nat.factorial (2 * t + 5) : ℝ) * N) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left hB hq)
      _ = (2 * (Nat.factorial (2 * t + 7) : ℝ) +
          (2 * (t : ℝ) + 5) ^ 2 *
            (Nat.factorial (2 * t + 5) : ℝ)) * N := by
        ring
  set c2 : ℝ :=
    (((2 * t + 7) * (2 * t + 6) * (2 * t + 5) * (2 * t + 4) *
      (2 * t + 3) : ℝ) * normalEvenHermiteCoeff (t + 1)) ^ 2 with hc2
  have hc2pos : 0 ≤ c2 := by rw [hc2]; positivity
  have hcpos : (0 : ℝ) ≤
      (Nat.factorial 5 : ℝ)⁻¹ * (Nat.factorial (2 * t + 7) : ℝ)⁻¹ ^ 2 := by
    positivity
  have hthree : (3 / D) / 3 = D⁻¹ := by
    field_simp
  rw [hthree]
  have hfinal :
      ((Nat.factorial 5 : ℝ)⁻¹ * (Nat.factorial (2 * t + 7) : ℝ)⁻¹ ^ 2) *
          (D⁻¹ * (c2 *
            (2 * hsNormSqBarycenter (2 * t + 7) f +
              (2 * (t : ℝ) + 5) ^ 2 *
                hsNormSqBarycenter (2 * t + 5) f))) ≤
        ((Nat.factorial 5 : ℝ)⁻¹ * (Nat.factorial (2 * t + 7) : ℝ)⁻¹ ^ 2) *
          (D⁻¹ * (c2 *
            ((2 * (Nat.factorial (2 * t + 7) : ℝ) +
              (2 * (t : ℝ) + 5) ^ 2 *
                (Nat.factorial (2 * t + 5) : ℝ)) * N))) := by
    have hDinv : (0 : ℝ) ≤ D⁻¹ := le_of_lt (inv_pos.2 hDpos)
    refine mul_le_mul_of_nonneg_left ?_ hcpos
    refine mul_le_mul_of_nonneg_left ?_ hDinv
    exact mul_le_mul_of_nonneg_left hstep hc2pos
  refine hfinal.trans (le_of_eq ?_)
  rw [oddFiveLowerConst, hc2]
  field_simp [hDpos.ne']

end
end UniqueGames.EldanMoshkovitz
