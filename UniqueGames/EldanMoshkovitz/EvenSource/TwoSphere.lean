import UniqueGames.EldanMoshkovitz.EvenSource.Two
import UniqueGames.EldanMoshkovitz.OddSource.One
import UniqueGames.EldanMoshkovitz.HermiteTensor.DiagonalTrace
import UniqueGames.EldanMoshkovitz.Sphere.Moments

/-!
# Even source degree, target level two: the sphere estimate

Part of §6 of Eldan–Moshkovitz (ECCC TR20-093).  For source degree `2*t+4`, this file transports
the target-level-two square of `UniqueGames.EldanMoshkovitz.EvenSource.Two` from the uniform
frame law to the sphere (`lintegral_levelProjL2_two_even_frame_eq_sphere`) and bounds the sphere
integral by Cauchy–Schwarz on the residual sum, the sphere fourth moment and the diagonal trace.
The result, `lintegral_levelProjL2_two_even_frame_le`, bounds the frame average of
`‖(f^{=2t+4}|_V)^{=2}‖²` by `evenTwoLowerConst t / (n (n+2)) · ‖f‖₂²` for a `0`-homogeneous
`f ∈ L²(γⁿ)`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite


namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The source tuple `(K 0, K 1, i, j, U)`: the two target indices, the free pair `(i, j)` of the
residual quadratic form, and the remaining residual tuple `U`. -/
def evenTwoSpherePath {n t : ℕ} (K : Fin 2 → Fin n) (i j : Fin n)
    (U : Fin (2 * t) → Fin n) : Fin (2 * t + 4) → Fin n :=
  Fin.cons (K 0) (Fin.cons (K 1) (Fin.cons i (Fin.cons j U)))

/-- The `(i, j)` slice of the barycenter `b_{2t+4}(f)` at target path `K` and residual tuple `U`. -/
def evenTwoSphereSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 2 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => barycenter (2 * t + 4) f (evenTwoSpherePath K i j U)

/-- The symmetrization `(S + Sᵀ)/2` of `evenTwoSphereSliceMatrix`. -/
def evenTwoSphereSymSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 2 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (evenTwoSphereSliceMatrix f K U i j +
      evenTwoSphereSliceMatrix f K U j i) / 2

lemma evenTwoSphereSymSliceMatrix_isSymm {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin 2 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    (evenTwoSphereSymSliceMatrix f K U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  dsimp [evenTwoSphereSymSliceMatrix]
  ring

lemma evenTwoSpherePath_eq_canonical {n t : ℕ} (K : Fin 2 → Fin n)
    (i j : Fin n) (U : Fin (2 * t) → Fin n) :
    evenTwoCanonicalPath K (Fin.cons i (Fin.cons j U)) =
      evenTwoSpherePath K i j U := by
  simp [evenTwoCanonicalPath, evenTwoSpherePath, Fin.insertNth_zero']

lemma evenTwoSphere_sum_comm₃ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (G : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, G a b c) =
      ∑ c : γ, ∑ a : α, ∑ b : β, G a b c := by
  calc
    (∑ a : α, ∑ b : β, ∑ c : γ, G a b c) =
        ∑ a : α, ∑ c : γ, ∑ b : β, G a b c := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, G a b c := by
      rw [Finset.sum_comm]

lemma evenTwoSphereAggregate_weighted {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ)
    (K : Fin 2 → Fin n) :
    evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
        (projPerpMatrix θ) K =
      ((2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              evenTwoSphereSliceMatrix f K U i j * θ i * θ j) := by
  have hcollapse := evenTwoPathAggregate_barycenter_eq_canonical
    (s := t) f (projPerpMatrix θ) K
  have hcollapse' :
      evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
          (projPerpMatrix θ) K =
        ((2 * t + 4) * (2 * t + 3) : ℝ) *
          ∑ R : Fin (2 * t + 2) → Fin n,
            barycenter (2 * t + 4) f (evenTwoCanonicalPath K R) *
              (normalEvenHermiteCoeff (t + 1) *
                evenPairProductOfProjTwo (s := t + 1)
                  (projPerpMatrix θ) R) := by
    exact hcollapse
  rw [hcollapse']
  let G : (Fin (2 * t + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * t + 4) f (evenTwoCanonicalPath K R) *
      (normalEvenHermiteCoeff (t + 1) *
        evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ) R)
  change ((2 * t + 4) * (2 * t + 3) : ℝ) * ∑ R, G R = _
  have hsplit1 :
      (∑ R : Fin (2 * t + 2) → Fin n, G R) =
        ∑ i : Fin n, ∑ R : Fin (2 * t + 1) → Fin n, G (Fin.cons i R) := by
    simpa using (sum_cons_index (k := 2 * t + 1) (n := n) G)
  have hsplit2 : ∀ i : Fin n,
      (∑ R : Fin (2 * t + 1) → Fin n, G (Fin.cons i R)) =
        ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U)) := by
    intro i
    simpa using
      (sum_cons_index (k := 2 * t) (n := n)
        (fun R : Fin (2 * t + 1) → Fin n => G (Fin.cons i R)))
  rw [hsplit1]
  simp_rw [hsplit2]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
        G (Fin.cons i (Fin.cons j U))) =
      normalEvenHermiteCoeff (t + 1) *
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            evenTwoSphereSliceMatrix f K U i j * θ i * θ j) := by
    let c : ℝ := normalEvenHermiteCoeff (t + 1)
    let w : (Fin (2 * t) → Fin n) → ℝ := fun U =>
      ∏ j : Fin (2 * t), θ (U j)
    let H : (Fin (2 * t) → Fin n) → Fin n → Fin n → ℝ := fun U i j =>
      evenTwoSphereSliceMatrix f K U i j * θ i * θ j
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
      rw [evenTwoSpherePath_eq_canonical]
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
      simp [evenTwoSphereSliceMatrix]
      ring
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U))) =
        ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          G (Fin.cons i (Fin.cons j U)) := by
        exact evenTwoSphere_sum_comm₃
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
    ((2 * t + 4) * (2 * t + 3) : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U)) =
      ((2 * t + 4) * (2 * t + 3) : ℝ) *
        (normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              evenTwoSphereSliceMatrix f K U i j * θ i * θ j)) := by
      rw [hsum]
    _ = ((2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              evenTwoSphereSliceMatrix f K U i j * θ i * θ j) := by
      ring

lemma evenTwoSphere_sum_prod_sq_theta {n : ℕ} (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (p : ℕ) :
    ∑ U : Fin p → Fin n, (∏ j : Fin p, θ (U j)) ^ 2 = 1 := by
  have hnorm : ∑ a : Fin n, θ a ^ 2 = 1 := by
    simpa [dotProduct, pow_two] using hθ
  have hgen : ∀ q : ℕ, ∑ U : Fin q → Fin n,
      (∏ j : Fin q, θ (U j)) ^ 2 = (∑ a : Fin n, θ a ^ 2) ^ q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        have hsplit :
            (∑ U : Fin (q + 1) → Fin n,
              (∏ j : Fin (q + 1), θ (U j)) ^ 2) =
              ∑ a : Fin n, ∑ V : Fin q → Fin n,
                (∏ j : Fin (q + 1),
                  θ ((Fin.cons a V : Fin (q + 1) → Fin n) j)) ^ 2 :=
          sum_cons_index _
        rw [hsplit]
        have hterm (a : Fin n) (V : Fin q → Fin n) :
            (∏ j : Fin (q + 1),
              θ ((Fin.cons a V : Fin (q + 1) → Fin n) j)) ^ 2 =
              θ a ^ 2 * (∏ j : Fin q, θ (V j)) ^ 2 := by
          rw [Fin.prod_univ_succ]
          simp [mul_pow]
        simp_rw [hterm]
        calc
          ∑ a : Fin n, ∑ V : Fin q → Fin n,
              θ a ^ 2 * (∏ j : Fin q, θ (V j)) ^ 2 =
            ∑ a : Fin n, θ a ^ 2 *
              ∑ V : Fin q → Fin n, (∏ j : Fin q, θ (V j)) ^ 2 := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
          _ = (∑ a : Fin n, θ a ^ 2) *
                ∑ V : Fin q → Fin n, (∏ j : Fin q, θ (V j)) ^ 2 := by
                rw [← Finset.sum_mul]
          _ = (∑ a : Fin n, θ a ^ 2) *
                (∑ a : Fin n, θ a ^ 2) ^ q := by rw [ih]
          _ = (∑ a : Fin n, θ a ^ 2) ^ (q + 1) := by ring
  rw [hgen p, hnorm, one_pow]

lemma evenTwoSphere_sum_quadratic_sym {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j) =
      ∑ i : Fin n, ∑ j : Fin n, ((S i j + S j i) / 2) * θ i * θ j := by
  classical
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, S j i * θ i * θ j) =
        ∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc
    (∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j) =
        ((∑ i : Fin n, ∑ j : Fin n, S i j * θ i * θ j) +
          (∑ i : Fin n, ∑ j : Fin n, S j i * θ i * θ j)) / 2 := by
      rw [hswap]
      ring
    _ = ∑ i : Fin n, ∑ j : Fin n, ((S i j + S j i) / 2) * θ i * θ j := by
      simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      ring_nf

lemma evenTwoSphereAggregate_sq_le {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (K : Fin 2 → Fin n) :
    (evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
        (projPerpMatrix θ) K) ^ 2 ≤
      (((2 * t + 4) * (2 * t + 3) : ℝ) *
          normalEvenHermiteCoeff (t + 1)) ^ 2 *
        ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            evenTwoSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
  classical
  rw [evenTwoSphereAggregate_weighted f θ K]
  have hsym :
      (∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            evenTwoSphereSliceMatrix f K U i j * θ i * θ j)) =
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            evenTwoSphereSymSliceMatrix f K U i j * θ i * θ j) := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [evenTwoSphere_sum_quadratic_sym]
    simp [evenTwoSphereSymSliceMatrix]
  rw [hsym, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (2 * t) → Fin n))
    (fun U : Fin (2 * t) → Fin n => ∏ j : Fin (2 * t), θ (U j))
    (fun U : Fin (2 * t) → Fin n =>
      ∑ i : Fin n, ∑ j : Fin n,
        evenTwoSphereSymSliceMatrix f K U i j * θ i * θ j)
  rw [evenTwoSphere_sum_prod_sq_theta θ hθ (2 * t), one_mul] at hcs
  exact hcs

lemma evenTwoSphereSlice_mass_eq {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (evenTwoSphereSliceMatrix f K U i j) ^ 2 =
      hsNormSqBarycenter (2 * t + 4) f := by
  classical
  let F : (Fin 2 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (evenTwoSphereSliceMatrix f K U i j) ^ 2
  have hK1 :
      (∑ K : Fin 2 → Fin n, F K) =
        ∑ k0 : Fin n, ∑ K1 : Fin 1 → Fin n, F (Fin.cons k0 K1) := by
    simpa using (sum_cons_index (k := 1) (n := n) F)
  have hK2 (k0 : Fin n) :
      (∑ K1 : Fin 1 → Fin n, F (Fin.cons k0 K1)) =
        ∑ k1 : Fin n, ∑ K0 : Fin 0 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 K0)) := by
    simpa using (sum_cons_index (k := 0) (n := n)
      (fun K1 : Fin 1 → Fin n => F (Fin.cons k0 K1)))
  have hnormal :
      hsNormSqBarycenter (2 * t + 4) f =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 4) f
              (Fin.cons k0 (Fin.cons k1 (Fin.cons i (Fin.cons j U))))) ^ 2 := by
    let B : (Fin (2 * t + 4) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 4) f I) ^ 2
    have h1 :
        (∑ I : Fin (2 * t + 4) → Fin n, B I) =
          ∑ k0 : Fin n, ∑ I3 : Fin (2 * t + 3) → Fin n,
            B (Fin.cons k0 I3) := by
      simpa using (sum_cons_index (k := 2 * t + 3) (n := n) B)
    have h2 (k0 : Fin n) :
        (∑ I3 : Fin (2 * t + 3) → Fin n, B (Fin.cons k0 I3)) =
          ∑ k1 : Fin n, ∑ I2 : Fin (2 * t + 2) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 I2)) := by
      simpa using (sum_cons_index (k := 2 * t + 2) (n := n)
        (fun I3 : Fin (2 * t + 3) → Fin n => B (Fin.cons k0 I3)))
    have h3 (k0 k1 : Fin n) :
        (∑ I2 : Fin (2 * t + 2) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 I2))) =
          ∑ i : Fin n, ∑ I1 : Fin (2 * t + 1) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons i I1))) := by
      simpa using (sum_cons_index (k := 2 * t + 1) (n := n)
        (fun I2 : Fin (2 * t + 2) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 I2))))
    have h4 (k0 k1 i : Fin n) :
        (∑ I1 : Fin (2 * t + 1) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons i I1)))) =
          ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons i (Fin.cons j U)))) := by
      simpa using (sum_cons_index (k := 2 * t) (n := n)
        (fun I1 : Fin (2 * t + 1) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons i I1)))))
    unfold hsNormSqBarycenter
    rw [h1]
    simp_rw [h2, h3, h4]
    rfl
  change (∑ K : Fin 2 → Fin n, F K) = _
  rw [hK1]
  simp_rw [hK2]
  simp only [F]
  simp
  change
    (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (evenTwoSphereSliceMatrix f
          (Fin.cons k0 (Fin.cons k1 (default : Fin 0 → Fin n))) U i j) ^ 2) = _
  have horder :
      (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        ∑ U : Fin (2 * t) → Fin n,
          (barycenter (2 * t + 4) f
            (Fin.cons k0 (Fin.cons k1 (Fin.cons i (Fin.cons j U))))) ^ 2) =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ U : Fin (2 * t) → Fin n,
          ∑ i : Fin n, ∑ j : Fin n,
            (barycenter (2 * t + 4) f
              (Fin.cons k0 (Fin.cons k1 (Fin.cons i (Fin.cons j U))))) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k0 hk0
    apply Finset.sum_congr rfl
    intro k1 hk1
    exact evenTwoSphere_sum_comm₃
      (fun i j U =>
        (barycenter (2 * t + 4) f
          (Fin.cons k0 (Fin.cons k1 (Fin.cons i (Fin.cons j U))))) ^ 2)
  simp only [evenTwoSphereSliceMatrix, evenTwoSpherePath]
  exact horder.symm.trans hnormal.symm

lemma evenTwoSphereSym_mass_le {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (evenTwoSphereSymSliceMatrix f K U i j) ^ 2 ≤
      hsNormSqBarycenter (2 * t + 4) f := by
  classical
  rw [← evenTwoSphereSlice_mass_eq f]
  have hpoint : ∀ (K : Fin 2 → Fin n) (U : Fin (2 * t) → Fin n)
      (i j : Fin n),
      (evenTwoSphereSymSliceMatrix f K U i j) ^ 2 ≤
        ((evenTwoSphereSliceMatrix f K U i j) ^ 2 +
          (evenTwoSphereSliceMatrix f K U j i) ^ 2) / 2 := by
    intro K U i j
    dsimp [evenTwoSphereSymSliceMatrix]
    nlinarith [sq_nonneg (evenTwoSphereSliceMatrix f K U i j -
      evenTwoSphereSliceMatrix f K U j i)]
  have hhalf : ∀ (K : Fin 2 → Fin n) (U : Fin (2 * t) → Fin n),
      (∑ i : Fin n, ∑ j : Fin n,
        ((evenTwoSphereSliceMatrix f K U i j) ^ 2 +
          (evenTwoSphereSliceMatrix f K U j i) ^ 2) / 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (evenTwoSphereSliceMatrix f K U i j) ^ 2 := by
    intro K U
    have hsw :
        (∑ i : Fin n, ∑ j : Fin n,
          (evenTwoSphereSliceMatrix f K U j i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (evenTwoSphereSliceMatrix f K U i j) ^ 2 := by
      rw [Finset.sum_comm]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          ((evenTwoSphereSliceMatrix f K U i j) ^ 2 +
            (evenTwoSphereSliceMatrix f K U j i) ^ 2) / 2) =
          ((∑ i : Fin n, ∑ j : Fin n,
              (evenTwoSphereSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n,
              (evenTwoSphereSliceMatrix f K U j i) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (evenTwoSphereSliceMatrix f K U i j) ^ 2 := by
        rw [hsw]
        ring
  refine Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun U _ => ?_
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        (evenTwoSphereSymSliceMatrix f K U i j) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((evenTwoSphereSliceMatrix f K U i j) ^ 2 +
            (evenTwoSphereSliceMatrix f K U j i) ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact hpoint K U i j
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (evenTwoSphereSliceMatrix f K U i j) ^ 2 := hhalf K U

lemma evenTwoSphereSlice_trace_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (K : Fin 2 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    ∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i =
      -(2 * (t : ℝ) + 2) *
        barycenter (2 * t + 2) f (Fin.snoc (Fin.snoc U (K 0)) (K 1)) := by
  have hdiag : ∀ i : Fin n,
      evenTwoSphereSymSliceMatrix f K U i i =
        barycenter (2 * t + 4) f (evenTwoSpherePath K i i U) := by
    intro i
    dsimp [evenTwoSphereSymSliceMatrix, evenTwoSphereSliceMatrix]
    ring
  have hmove (a : Fin n) (R : Fin (2 * t + 3) → Fin n) :
      barycenter (2 * t + 4) f (Fin.cons a R) =
        barycenter (2 * t + 4) f (Fin.snoc R a) := by
    simpa [Nat.add_assoc] using
      (barycenter_cons_eq_snoc (K := 2 * t + 3) f a R)
  have hrot (i : Fin n) :
      barycenter (2 * t + 4) f (evenTwoSpherePath K i i U) =
        barycenter (2 * t + 4) f
          (Fin.cons i (Fin.cons i
            (Fin.snoc (Fin.snoc U (K 0)) (K 1)))) := by
    dsimp [evenTwoSpherePath]
    rw [hmove (K 0)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 1)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]
  have htrace :=
    sum_barycenter_cons_diag_eq_neg_mul (k := 2 * t + 2) hn hf hhom
      (Fin.snoc (Fin.snoc U (K 0)) (K 1))
  simp_rw [hdiag, hrot]
  rw [htrace]
  push_cast
  ring

lemma evenTwoSphereTrace_mass_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2 =
      (2 * (t : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * t + 2) f := by
  classical
  have hmass :
      hsNormSqBarycenter (2 * t + 2) f =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ U : Fin (2 * t) → Fin n,
          (barycenter (2 * t + 2) f
            (Fin.snoc (Fin.snoc U k0) k1)) ^ 2 := by
    let B : (Fin (2 * t + 2) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 2) f I) ^ 2
    have h1 :
        (∑ I : Fin (2 * t + 2) → Fin n, B I) =
          ∑ k1 : Fin n, ∑ I1 : Fin (2 * t + 1) → Fin n,
            B (Fin.snoc I1 k1) := by
      simpa using (sum_snoc_index (K := 2 * t + 1) (n := n) B)
    have h2 (k1 : Fin n) :
        (∑ I1 : Fin (2 * t + 1) → Fin n, B (Fin.snoc I1 k1)) =
          ∑ k0 : Fin n, ∑ U : Fin (2 * t) → Fin n,
            B (Fin.snoc (Fin.snoc U k0) k1) := by
      simpa using (sum_snoc_index (K := 2 * t) (n := n)
        (fun I1 : Fin (2 * t + 1) → Fin n => B (Fin.snoc I1 k1)))
    unfold hsNormSqBarycenter
    rw [h1]
    simp_rw [h2]
    rw [Finset.sum_comm]
  simp_rw [evenTwoSphereSlice_trace_eq hn f hf hhom]
  let c : ℝ := 2 * (t : ℝ) + 2
  have hK1 :
      (∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (c * barycenter (2 * t + 2) f
          (Fin.snoc (Fin.snoc U (K 0)) (K 1))) ^ 2) =
        ∑ k0 : Fin n, ∑ K1 : Fin 1 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (c * barycenter (2 * t + 2) f
            (Fin.snoc (Fin.snoc U ((Fin.cons k0 K1 : Fin 2 → Fin n) 0))
              ((Fin.cons k0 K1 : Fin 2 → Fin n) 1))) ^ 2 := by
    simpa using (sum_cons_index (k := 1) (n := n)
      (fun K : Fin 2 → Fin n =>
        ∑ U : Fin (2 * t) → Fin n,
          (c * barycenter (2 * t + 2) f
            (Fin.snoc (Fin.snoc U (K 0)) (K 1))) ^ 2))
  have hK2 (k0 : Fin n) :
      (∑ K1 : Fin 1 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (c * barycenter (2 * t + 2) f
          (Fin.snoc (Fin.snoc U ((Fin.cons k0 K1 : Fin 2 → Fin n) 0))
            ((Fin.cons k0 K1 : Fin 2 → Fin n) 1))) ^ 2) =
        ∑ k1 : Fin n, ∑ K0 : Fin 0 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (c * barycenter (2 * t + 2) f
            (Fin.snoc (Fin.snoc U
              ((Fin.cons k0 (Fin.cons k1 K0) : Fin 2 → Fin n) 0))
              ((Fin.cons k0 (Fin.cons k1 K0) : Fin 2 → Fin n) 1))) ^ 2 := by
    simpa using (sum_cons_index (k := 0) (n := n)
      (fun K1 : Fin 1 → Fin n =>
        ∑ U : Fin (2 * t) → Fin n,
          (c * barycenter (2 * t + 2) f
            (Fin.snoc (Fin.snoc U ((Fin.cons k0 K1 : Fin 2 → Fin n) 0))
              ((Fin.cons k0 K1 : Fin 2 → Fin n) 1))) ^ 2))
  simp only [neg_mul, neg_sq]
  rw [hK1]
  simp_rw [hK2]
  simp
  rw [hmass]
  simp only [c, mul_pow]
  simp [Finset.mul_sum]

set_option maxHeartbeats 4000000 in
lemma evenTwoSphere_integral_aggregate_sq_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ, ∑ K : Fin 2 → Fin n,
        (evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 4) f +
            (2 * (t : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * t + 2) f)) := by
  classical
  let c : ℝ := (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3
  let a : ℝ := ((2 * t + 4) * (2 * t + 3) : ℝ) *
    normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        evenTwoSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 2 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          evenTwoSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (evenTwoSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 2 → Fin n,
        (evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (evenTwoSphereAggregate_sq_le f θ hθ K))
  have hleft : Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 2 → Fin n,
        (evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
    have hmeas : Measurable (fun θ : Fin n → ℝ =>
        ∑ K : Fin 2 → Fin n,
          (evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
            (projPerpMatrix θ) K) ^ 2) := by
      have heven (I : Fin (2 * t + 2) → Fin n) :
          Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
            evenPairProductOfProjTwo (s := t + 1) pm I) := by
        unfold evenPairProductOfProjTwo evenPairProductOfProj
        apply Finset.measurable_prod
        intro q hq
        exact measurable_const.sub (measurable_matrix_entry _ _)
      have hagg (K : Fin 2 → Fin n) :
          Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
            evenTwoPathAggregate (s := t)
              (barycenter (2 * t + 4) f) pm K) := by
        unfold evenTwoPathAggregate
        apply Finset.measurable_sum
        intro I hI
        apply Finset.measurable_sum
        intro p hp
        apply Finset.measurable_sum
        intro q hq
        have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
            if evenTwoPathIndex I p q = K then (1 : ℝ) else 0) := measurable_const
        exact (((measurable_const.mul measurable_const).mul
          (heven (evenTwoResidualIndex I p q))).mul hind)
      apply Finset.measurable_sum
      intro K hK
      exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
    apply hscaled.mono' hmeas.aestronglyMeasurable
    filter_upwards [hpoint] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hθ
  have hquad_eq (K : Fin 2 → Fin n) (U : Fin (2 * t) → Fin n) :
      ∫ θ : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n,
            evenTwoSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) =
        c * (2 * (∑ i : Fin n, ∑ j : Fin n,
            (evenTwoSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2) := by
    dsimp [c]
    exact integral_sq_quadraticForm_sphereLaw hn
      (evenTwoSphereSymSliceMatrix f K U)
      (evenTwoSphereSymSliceMatrix_isSymm f K U) r
  have hswapint :
      ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) =
        ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          c * (2 * (∑ i : Fin n, ∑ j : Fin n,
              (evenTwoSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2) := by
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
  have hfactor (H : (Fin 2 → Fin n) → (Fin (2 * t) → Fin n) → ℝ) :
      (∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
        c * ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
    calc
      (∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
          ∑ K : Fin 2 → Fin n, c * ∑ U : Fin (2 * t) → Fin n, H K U := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.mul_sum]
      _ = c * ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
        rw [Finset.mul_sum]
  have hfactor2 :
      (∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (evenTwoSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2)) =
        2 * ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (evenTwoSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2 := by
    calc
      (∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (evenTwoSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2)) =
          ∑ K : Fin 2 → Fin n,
            (2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (evenTwoSphereSymSliceMatrix f K U i j) ^ 2 +
              ∑ U : Fin (2 * t) → Fin n,
                (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ K : Fin 2 → Fin n,
            2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (evenTwoSphereSymSliceMatrix f K U i j) ^ 2) +
          ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = 2 * ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (evenTwoSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [← Finset.mul_sum]
  have hmass :
      (∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (evenTwoSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2)) ≤
        2 * hsNormSqBarycenter (2 * t + 4) f +
          (2 * (t : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * t + 2) f := by
    rw [hfactor2, evenTwoSphereTrace_mass_eq hn f hf hhom]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (evenTwoSphereSym_mass_le f) (by norm_num))
      (le_refl _)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    ∫ θ : Fin n → ℝ, ∑ K : Fin 2 → Fin n,
        (evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ∫ θ : Fin n → ℝ, a ^ 2 * g θ ∂(sphereLaw n) :=
        integral_mono_ae hleft hscaled hpoint
    _ = a ^ 2 * ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_const_mul]
    _ = a ^ 2 * (c *
          ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (2 * (∑ i : Fin n, ∑ j : Fin n,
                (evenTwoSphereSymSliceMatrix f K U i j) ^ 2) +
              (∑ i : Fin n, evenTwoSphereSymSliceMatrix f K U i i) ^ 2)) := by
      rw [hswapint, hfactor]
    _ ≤ a ^ 2 * (c *
          (2 * hsNormSqBarycenter (2 * t + 4) f +
            (2 * (t : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * t + 2) f)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
      exact mul_le_mul_of_nonneg_left hmass hc0
    _ = ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 4) f +
            (2 * (t : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * t + 2) f)) := by
      dsimp [a, c]
      ring

/-- The target-level-two projected square as a function of the projection matrix `pm` alone:
`(1/2) ∑_K ((2s+4)!⁻¹ · (pm ⊗ pm)(evenTwoPathAggregate b pm)(K))²`.  At `pm = Aᵀ A` it equals the
square `‖((f^{=2s+4})|_V)^{=2}‖²`, which makes the frame average a sphere average. -/
def evenTwoProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 4) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (2 : ℝ)⁻¹ *
    ∑ K : Fin 2 → Fin n,
      ((Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
        applyTensor pm (evenTwoPathAggregate (s := s) b pm) K) ^ 2

lemma evenTwoProjectionForm_projPerp_le_aggregate
    {n s : ℕ} (b : (Fin (2 * s + 4) → Fin n) → ℝ)
    (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ = 1) :
    evenTwoProjectionForm b (projPerpMatrix θ) ≤
      (2 : ℝ)⁻¹ * (Nat.factorial (2 * s + 4) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 2 → Fin n,
          (evenTwoPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
  classical
  have happly := sum_sq_applyTensor_le_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)
    (evenTwoPathAggregate (s := s) b (projPerpMatrix θ))
  let c : ℝ := (Nat.factorial (2 * s + 4) : ℝ)⁻¹
  have hscaled :
      ∑ K : Fin 2 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (evenTwoPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
        ∑ K : Fin 2 → Fin n,
          (c * evenTwoPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
    calc
      ∑ K : Fin 2 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (evenTwoPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 =
          c ^ 2 * ∑ K : Fin 2 → Fin n,
            (applyTensor (projPerpMatrix θ)
              (evenTwoPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        simp only [mul_pow]
        rw [← Finset.mul_sum]
      _ ≤ c ^ 2 * ∑ K : Fin 2 → Fin n,
          (evenTwoPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left happly (sq_nonneg c)
      _ = ∑ K : Fin 2 → Fin n,
          (c * evenTwoPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        simp only [mul_pow]
        rw [Finset.mul_sum]
  unfold evenTwoProjectionForm
  calc
    (2 : ℝ)⁻¹ *
        ∑ K : Fin 2 → Fin n,
          ((Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
            applyTensor (projPerpMatrix θ)
              (evenTwoPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
      (2 : ℝ)⁻¹ *
        ∑ K : Fin 2 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (evenTwoPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        rfl
    _ ≤ (2 : ℝ)⁻¹ *
        ∑ K : Fin 2 → Fin n,
          (c * evenTwoPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (2 : ℝ)⁻¹ * (Nat.factorial (2 * s + 4) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 2 → Fin n,
          (evenTwoPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
      calc
        _ = (2 : ℝ)⁻¹ * (c ^ 2 *
            ∑ K : Fin 2 → Fin n,
              (evenTwoPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2) := by
              simp [mul_pow, Finset.mul_sum]
        _ = _ := by
          dsimp [c]
          ring

set_option maxHeartbeats 3000000 in
lemma norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 2
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 4) f)))‖ ^ 2 =
      evenTwoProjectionForm (barycenter (2 * s + 4) f)
        (A.transpose * A) := by
  have hgeneric :=
    norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_even_of_normal
      (s := s) hmn A hA hθ hAθ f
  have hpm : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hprod (I : Fin (2 * s + 4) → Fin n)
      (p : Fin (2 * s + 4)) (q : Fin (2 * s + 3)) :
      ∏ j : Fin (2 * s + 2), θ
          ((Fin.removeNth q (Fin.removeNth p I)) j) =
        evenPairProductOfProjTwo (s := s + 1) (projPerpMatrix θ)
          (evenTwoResidualIndex I p q) := by
    exact prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := s + 1) θ
      (Fin.removeNth q (Fin.removeNth p I))
  simp_rw [hprod, ← hpm] at hgeneric
  have hcontract (a b : Fin m) :
      ∑ I : Fin (2 * s + 4) → Fin n, barycenter (2 * s + 4) f I *
          (∑ p : Fin (2 * s + 4), A b (I p) *
            (∑ q : Fin (2 * s + 3),
              A a ((Fin.removeNth p I) q) *
                (normalEvenHermiteCoeff (s + 1) *
                  evenPairProductOfProjTwo (s := s + 1)
                    (A.transpose * A) (evenTwoResidualIndex I p q)))) =
        applyRectTensor A
          (evenTwoPathAggregate (s := s)
            (barycenter (2 * s + 4) f) (A.transpose * A))
          (pairIndexTwo b a) := by
    simpa only [pairIndexTwo_apply_zero, pairIndexTwo_apply_one] using
      (evenTwoPathAggregate_applyRectTensor (s := s) A
        (barycenter (2 * s + 4) f) (pairIndexTwo b a))
  simp_rw [hcontract] at hgeneric
  have hsum (F : (Fin 2 → Fin m) → ℝ) :
      (∑ a : Fin m, ∑ b : Fin m, F (pairIndexTwo b a)) =
        ∑ J : Fin 2 → Fin m, F J := by
    have h := Fintype.sum_bijective
      (fun p : Fin m × Fin m => pairIndexTwo p.1 p.2)
      (pairIndexTwo_bijective (n := m))
      (fun p : Fin m × Fin m => F (pairIndexTwo p.1 p.2))
      (fun J : Fin 2 → Fin m => F J)
      (fun p => rfl)
    rw [Fintype.sum_prod_type] at h
    rw [Finset.sum_comm] at h
    exact h
  have hsum' := hsum (fun J : Fin 2 → Fin m =>
    ((Nat.factorial (2 * s + 4) : ℝ)⁻¹ *
      applyRectTensor A
        (evenTwoPathAggregate (s := s)
          (barycenter (2 * s + 4) f) (A.transpose * A)) J) ^ 2)
  rw [hsum'] at hgeneric
  unfold evenTwoProjectionForm
  rw [hgeneric]
  simp only [mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA]

lemma measurable_evenTwoProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 4) → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      evenTwoProjectionForm b pm) := by
  classical
  have heven (I : Fin (2 * s + 2) → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenPairProductOfProjTwo (s := s + 1) pm I) := by
    unfold evenPairProductOfProjTwo evenPairProductOfProj
    apply Finset.measurable_prod
    intro q hq
    exact measurable_const.sub (measurable_matrix_entry _ _)
  have hagg (K : Fin 2 → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenTwoPathAggregate (s := s) b pm K) := by
    unfold evenTwoPathAggregate
    apply Finset.measurable_sum
    intro I hI
    apply Finset.measurable_sum
    intro p hp
    apply Finset.measurable_sum
    intro q hq
    have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
        if evenTwoPathIndex I p q = K then (1 : ℝ) else 0) := measurable_const
    exact ((measurable_const.mul measurable_const).mul
      (heven (evenTwoResidualIndex I p q))).mul hind
  unfold evenTwoProjectionForm
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro K hK
  have happly : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      applyTensor pm (evenTwoPathAggregate (s := s) b pm) K) := by
    unfold applyTensor
    apply Finset.measurable_sum
    intro I hI
    have hprod : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        ∏ j : Fin 2, pm (I j) (K j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact measurable_matrix_entry _ _
    exact (hagg I).mul hprod
  exact (measurable_const.mul happly).pow_const 2

/-- Frame to sphere, even source degree, target level two: the frame average of
`‖((f^{=2s+4})|_V)^{=2}‖²` equals the sphere average of `evenTwoProjectionForm` at
`projPerpMatrix θ`. -/
theorem lintegral_levelProjL2_two_even_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (s : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 2
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 4) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (evenTwoProjectionForm (barycenter (2 * s + 4) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (evenTwoProjectionForm (barycenter (2 * s + 4) f) Pm)) :=
    (measurable_evenTwoProjectionForm (barycenter (2 * s + 4) f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 2
            (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 4) f)))‖ ^ 2) =
        ENNReal.ofReal (evenTwoProjectionForm (barycenter (2 * s + 4) f)
          (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
      (s := s) hmn A hA hθ hAθ f]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 2
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 4) f)))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (evenTwoProjectionForm (barycenter (2 * s + 4) f)
          (A.transpose * A)) ∂ν := lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (evenTwoProjectionForm (barycenter (2 * s + 4) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

lemma evenTwoSphere_integrable_aggregate_sum {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 2 → Fin n,
        (evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
  classical
  let a : ℝ := ((2 * t + 4) * (2 * t + 3) : ℝ) *
    normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 2 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        evenTwoSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 2 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          evenTwoSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (evenTwoSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 2 → Fin n,
        (evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (evenTwoSphereAggregate_sq_le f θ hθ K))
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 2 → Fin n,
        (evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
          (projPerpMatrix θ) K) ^ 2) := by
    have heven (I : Fin (2 * t + 2) → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenPairProductOfProjTwo (s := t + 1) pm I) := by
      unfold evenPairProductOfProjTwo evenPairProductOfProj
      apply Finset.measurable_prod
      intro q hq
      exact measurable_const.sub (measurable_matrix_entry _ _)
    have hagg (K : Fin 2 → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenTwoPathAggregate (s := t)
            (barycenter (2 * t + 4) f) pm K) := by
      unfold evenTwoPathAggregate
      apply Finset.measurable_sum
      intro I hI
      apply Finset.measurable_sum
      intro p hp
      apply Finset.measurable_sum
      intro q hq
      have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          if evenTwoPathIndex I p q = K then (1 : ℝ) else 0) := measurable_const
      exact ((measurable_const.mul measurable_const).mul
        (heven (evenTwoResidualIndex I p q))).mul hind
    apply Finset.measurable_sum
    intro K hK
    exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
  apply hscaled.mono' hmeas.aestronglyMeasurable
  filter_upwards [hpoint] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hθ

set_option maxHeartbeats 3000000 in
/-- The sphere bound for `evenTwoProjectionForm`, in terms of the fourth sphere moment of one
coordinate and the Hilbert–Schmidt masses of the barycenters `b_{2t+4}(f)` and `b_{2t+2}(f)`. -/
lemma lintegral_evenTwoProjectionForm_sphere_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (evenTwoProjectionForm (barycenter (2 * t + 4) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((2 : ℝ)⁻¹ * (Nat.factorial (2 * t + 4) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 4) f +
                (2 * (t : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * t + 2) f)))) := by
  classical
  let c : ℝ := (2 : ℝ)⁻¹ *
    (Nat.factorial (2 * t + 4) : ℝ)⁻¹ ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 2 → Fin n,
      (evenTwoPathAggregate (s := t) (barycenter (2 * t + 4) f)
        (projPerpMatrix θ) K) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    exact evenTwoSphere_integrable_aggregate_sum hn f
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ => ENNReal.ofReal
        (evenTwoProjectionForm (barycenter (2 * t + 4) f)
          (projPerpMatrix θ))) ≤ᵐ[sphereLaw n]
      (fun θ => ENNReal.ofReal (c * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    exact evenTwoProjectionForm_projPerp_le_aggregate
      (s := t) (barycenter (2 * t + 4) f) θ hθ
  calc
    ∫⁻ θ, ENNReal.ofReal
        (evenTwoProjectionForm (barycenter (2 * t + 4) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          ((((2 * t + 4) * (2 * t + 3) : ℝ) *
              normalEvenHermiteCoeff (t + 1)) ^ 2 *
            (2 * hsNormSqBarycenter (2 * t + 4) f +
              (2 * (t : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * t + 2) f)))) := by
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [c]; positivity)
      exact evenTwoSphere_integral_aggregate_sq_le hn f hf hhom r
    _ = ENNReal.ofReal
        ((2 : ℝ)⁻¹ * (Nat.factorial (2 * t + 4) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 4) f +
                (2 * (t : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * t + 2) f)))) := rfl

/-- The constant in the target-level-two bound at even source degree `2*t+4`:
`(1/2) ((2t+4)!)⁻² ((2t+4)(2t+3) c_{t+1})² (2 (2t+4)! + (2t+2)² (2t+2)!)`, where
`c_{t+1} = normalEvenHermiteCoeff (t+1)`. -/
def evenTwoLowerConst (t : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ * (Nat.factorial (2 * t + 4) : ℝ)⁻¹ ^ 2 *
    (((2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1)) ^ 2 *
      (2 * (Nat.factorial (2 * t + 4) : ℝ) +
        (2 * (t : ℝ) + 2) ^ 2 * (Nat.factorial (2 * t + 2) : ℝ))

set_option maxHeartbeats 1000000 in
/-- Target level two at even source degree `2*t+4`: for a uniform frame law and a
`0`-homogeneous `f ∈ L²(γⁿ)`, the frame average of `‖((f^{=2t+4})|_V)^{=2}‖²` is at most
`evenTwoLowerConst t / (n (n+2)) · ‖f‖₂²`. -/
theorem lintegral_levelProjL2_two_even_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (t : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 2
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * t + 4) f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (evenTwoLowerConst t /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have heq := lintegral_levelProjL2_two_even_frame_eq_sphere hmn ν hν f t
  rw [heq]
  refine (lintegral_evenTwoProjectionForm_sphere_le hn f hf hhom ⟨0, hn⟩).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [integral_pow_four_sphereLaw hn ⟨0, hn⟩]
  set N : ℝ := ‖hf.toLp f‖ ^ 2 with hN
  set D : ℝ := (n : ℝ) * ((n : ℝ) + 2) with hD
  have hDpos : 0 < D := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hD]
    positivity
  have hA := hsNormSqBarycenter_le_factorial (k := 2 * t + 4) f hf
  have hB := hsNormSqBarycenter_le_factorial (k := 2 * t + 2) f hf
  have hstep :
      2 * hsNormSqBarycenter (2 * t + 4) f +
          (2 * (t : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * t + 2) f ≤
        (2 * (Nat.factorial (2 * t + 4) : ℝ) +
          (2 * (t : ℝ) + 2) ^ 2 *
            (Nat.factorial (2 * t + 2) : ℝ)) * N := by
    have hq : (0 : ℝ) ≤ (2 * (t : ℝ) + 2) ^ 2 := sq_nonneg _
    calc
      2 * hsNormSqBarycenter (2 * t + 4) f +
          (2 * (t : ℝ) + 2) ^ 2 * hsNormSqBarycenter (2 * t + 2) f ≤
          2 * ((Nat.factorial (2 * t + 4) : ℝ) * N) +
            (2 * (t : ℝ) + 2) ^ 2 *
              ((Nat.factorial (2 * t + 2) : ℝ) * N) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left hB hq)
      _ = (2 * (Nat.factorial (2 * t + 4) : ℝ) +
          (2 * (t : ℝ) + 2) ^ 2 *
            (Nat.factorial (2 * t + 2) : ℝ)) * N := by
        ring
  set c2 : ℝ :=
    (((2 * t + 4) * (2 * t + 3) : ℝ) *
      normalEvenHermiteCoeff (t + 1)) ^ 2 with hc2
  have hc2pos : 0 ≤ c2 := by rw [hc2]; positivity
  have hcpos : (0 : ℝ) ≤
      (2 : ℝ)⁻¹ * (Nat.factorial (2 * t + 4) : ℝ)⁻¹ ^ 2 := by
    positivity
  have hthree : (3 / D) / 3 = D⁻¹ := by
    field_simp
  rw [hthree]
  have hfinal :
      ((2 : ℝ)⁻¹ * (Nat.factorial (2 * t + 4) : ℝ)⁻¹ ^ 2) *
          (D⁻¹ * (c2 *
            (2 * hsNormSqBarycenter (2 * t + 4) f +
              (2 * (t : ℝ) + 2) ^ 2 *
                hsNormSqBarycenter (2 * t + 2) f))) ≤
        ((2 : ℝ)⁻¹ * (Nat.factorial (2 * t + 4) : ℝ)⁻¹ ^ 2) *
          (D⁻¹ * (c2 *
            ((2 * (Nat.factorial (2 * t + 4) : ℝ) +
              (2 * (t : ℝ) + 2) ^ 2 *
                (Nat.factorial (2 * t + 2) : ℝ)) * N))) := by
    have hDinv : (0 : ℝ) ≤ D⁻¹ := le_of_lt (inv_pos.2 hDpos)
    refine mul_le_mul_of_nonneg_left ?_ hcpos
    refine mul_le_mul_of_nonneg_left ?_ hDinv
    exact mul_le_mul_of_nonneg_left hstep hc2pos
  refine hfinal.trans (le_of_eq ?_)
  rw [evenTwoLowerConst, hc2]
  field_simp [hDpos.ne']

end
end UniqueGames.EldanMoshkovitz
