import UniqueGames.EldanMoshkovitz.EvenSource.Four
import UniqueGames.EldanMoshkovitz.OddSource.One
import UniqueGames.EldanMoshkovitz.HermiteTensor.DiagonalTrace
import UniqueGames.EldanMoshkovitz.Sphere.Moments

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite


namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-!
# Even source degree, target level four: the sphere estimate

Part of §6 of Eldan–Moshkovitz (ECCC TR20-093).  The frame average of the target-level-four
square at source degree `2*s+6` is first written as a sphere average
(`lintegral_levelProjL2_four_even_frame_eq_sphere`) of

```text
(4!)⁻¹ ∑ K ((2s+6)!⁻¹ · applyTensor (projPerp θ)
    (evenFourPathAggregate (barycenter (2s+6) f) (projPerp θ)) K)²
```

(`evenFourProjectionForm`).  After the canonical-path reindex of
`UniqueGames.EldanMoshkovitz.EvenSource.Four`, the sphere integral is bounded by these steps:
(1) keep the residual tuple `U` summed and apply Cauchy--Schwarz to its monomial weight;
(2) symmetrize the `(i,j)` quadratic form; (3) apply the sphere fourth-moment identity; (4) fold
the Frobenius mass at source degree `2*s+6` and the repeated-pair diagonal trace at source degree
`2*s+4`; (5) apply the two factorial Hilbert-space bounds.  The result,
`lintegral_levelProjL2_four_even_frame_le`, is the bound
`evenFourLowerConst t / (n (n+2)) · ‖f‖₂²` with

```text
evenFourLowerConst t = (4!)⁻¹ ((2t+6)!)⁻² ((2t+6)(2t+5)(2t+4)(2t+3) c_{t+1})²
    · (2 (2t+6)! + (2t+4)² (2t+4)!),
```

`c_{t+1} = normalEvenHermiteCoeff (t+1)`.
-/


/-- The source tuple `(K 0, …, K 3, i, j, U)`: the four target indices, the free pair `(i, j)` of
the residual quadratic form, and the remaining residual tuple `U`. -/
def evenFourSpherePath {n t : ℕ} (K : Fin 4 → Fin n) (i j : Fin n)
    (U : Fin (2 * t) → Fin n) : Fin (2 * t + 6) → Fin n :=
  Fin.cons (K 0) (Fin.cons (K 1) (Fin.cons (K 2) (Fin.cons (K 3)
    (Fin.cons i (Fin.cons j U)))))

/-- The `(i, j)` slice of the barycenter `b_{2t+6}(f)` at target path `K` and residual tuple `U`. -/
def evenFourSphereSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 4 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => barycenter (2 * t + 6) f (evenFourSpherePath K i j U)

/-- The symmetrization `(S + Sᵀ)/2` of `evenFourSphereSliceMatrix`. -/
def evenFourSphereSymSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 4 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (evenFourSphereSliceMatrix f K U i j +
      evenFourSphereSliceMatrix f K U j i) / 2

lemma evenFourSphereSymSliceMatrix_isSymm {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin 4 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    (evenFourSphereSymSliceMatrix f K U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  dsimp [evenFourSphereSymSliceMatrix]
  ring

lemma evenFourSpherePath_eq_canonical {n t : ℕ} (K : Fin 4 → Fin n)
    (i j : Fin n) (U : Fin (2 * t) → Fin n) :
    evenFourCanonicalPath K (Fin.cons i (Fin.cons j U)) =
      evenFourSpherePath K i j U := by
  simp [evenFourCanonicalPath, evenFourSpherePath, Fin.insertNth_zero']

lemma evenFourSphere_sum_comm₃ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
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

lemma evenFourSphereAggregate_weighted {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) (K : Fin 4 → Fin n) :
    evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
        (projPerpMatrix θ) K =
      ((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              evenFourSphereSliceMatrix f K U i j * θ i * θ j) := by
  have hcollapse := evenFourPathAggregate_barycenter_eq_canonical
    (s := t) f (projPerpMatrix θ) K
  have hcollapse' :
      evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
          (projPerpMatrix θ) K =
        ((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
          ∑ R : Fin (2 * t + 2) → Fin n,
            barycenter (2 * t + 6) f (evenFourCanonicalPath K R) *
              (normalEvenHermiteCoeff (t + 1) *
                evenPairProductOfProjTwo (s := t + 1)
                  (projPerpMatrix θ) R) := by
    exact hcollapse
  rw [hcollapse']
  let G : (Fin (2 * t + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * t + 6) f (evenFourCanonicalPath K R) *
      (normalEvenHermiteCoeff (t + 1) *
        evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ) R)
  change ((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) * ∑ R, G R = _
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
            evenFourSphereSliceMatrix f K U i j * θ i * θ j) := by
    let c : ℝ := normalEvenHermiteCoeff (t + 1)
    let w : (Fin (2 * t) → Fin n) → ℝ := fun U =>
      ∏ j : Fin (2 * t), θ (U j)
    let H : (Fin (2 * t) → Fin n) → Fin n → Fin n → ℝ := fun U i j =>
      evenFourSphereSliceMatrix f K U i j * θ i * θ j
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
      rw [evenFourSpherePath_eq_canonical]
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
      simp [evenFourSphereSliceMatrix]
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
    ((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U)) =
      ((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        (normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              evenFourSphereSliceMatrix f K U i j * θ i * θ j)) := by
      rw [hsum]
    _ = ((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              evenFourSphereSliceMatrix f K U i j * θ i * θ j) := by
      ring

lemma evenFourSphere_sum_prod_sq_theta {n : ℕ} (θ : Fin n → ℝ)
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

lemma evenFourSphere_sum_quadratic_sym {n : ℕ}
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

lemma evenFourSphereAggregate_sq_le {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (K : Fin 4 → Fin n) :
    (evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
        (projPerpMatrix θ) K) ^ 2 ≤
      (((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
          normalEvenHermiteCoeff (t + 1)) ^ 2 *
        ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            evenFourSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
  classical
  rw [evenFourSphereAggregate_weighted f θ K]
  have hsym :
      (∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            evenFourSphereSliceMatrix f K U i j * θ i * θ j)) =
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            evenFourSphereSymSliceMatrix f K U i j * θ i * θ j) := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [evenFourSphere_sum_quadratic_sym]
    simp [evenFourSphereSymSliceMatrix]
  rw [hsym, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (2 * t) → Fin n))
    (fun U : Fin (2 * t) → Fin n => ∏ j : Fin (2 * t), θ (U j))
    (fun U : Fin (2 * t) → Fin n =>
      ∑ i : Fin n, ∑ j : Fin n,
        evenFourSphereSymSliceMatrix f K U i j * θ i * θ j)
  rw [evenFourSphere_sum_prod_sq_theta θ hθ (2 * t), one_mul] at hcs
  exact hcs

lemma evenFourSphereSlice_mass_eq {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (evenFourSphereSliceMatrix f K U i j) ^ 2 =
      hsNormSqBarycenter (2 * t + 6) f := by
  classical
  let F : (Fin 4 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (evenFourSphereSliceMatrix f K U i j) ^ 2
  have hK1 :
      (∑ K : Fin 4 → Fin n, F K) =
        ∑ k0 : Fin n, ∑ K3 : Fin 3 → Fin n, F (Fin.cons k0 K3) := by
    simpa using (sum_cons_index (k := 3) (n := n) F)
  have hK2 (k0 : Fin n) :
      (∑ K3 : Fin 3 → Fin n, F (Fin.cons k0 K3)) =
        ∑ k1 : Fin n, ∑ K2 : Fin 2 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 K2)) := by
    simpa using (sum_cons_index (k := 2) (n := n)
      (fun K3 : Fin 3 → Fin n => F (Fin.cons k0 K3)))
  have hK3 (k0 k1 : Fin n) :
      (∑ K2 : Fin 2 → Fin n,
        F (Fin.cons k0 (Fin.cons k1 K2))) =
        ∑ k2 : Fin n, ∑ K1 : Fin 1 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K1))) := by
    simpa using (sum_cons_index (k := 1) (n := n)
      (fun K2 : Fin 2 → Fin n =>
        F (Fin.cons k0 (Fin.cons k1 K2))))
  have hK4 (k0 k1 k2 : Fin n) :
      (∑ K1 : Fin 1 → Fin n,
        F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K1)))) =
        ∑ k3 : Fin n, ∑ K0 : Fin 0 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K0)))) := by
    simpa using (sum_cons_index (k := 0) (n := n)
      (fun K1 : Fin 1 → Fin n =>
        F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K1)))))
  have hnormal :
      hsNormSqBarycenter (2 * t + 6) f =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 6) f
              (Fin.cons k0 (Fin.cons k1
                (Fin.cons k2 (Fin.cons k3
                  (Fin.cons i (Fin.cons j U))))))) ^ 2 := by
    let B : (Fin (2 * t + 6) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 6) f I) ^ 2
    have h1 :
        (∑ I : Fin (2 * t + 6) → Fin n, B I) =
          ∑ k0 : Fin n, ∑ I5 : Fin (2 * t + 5) → Fin n,
            B (Fin.cons k0 I5) := by
      simpa using (sum_cons_index (k := 2 * t + 5) (n := n) B)
    have h2 (k0 : Fin n) :
        (∑ I5 : Fin (2 * t + 5) → Fin n, B (Fin.cons k0 I5)) =
          ∑ k1 : Fin n, ∑ I4 : Fin (2 * t + 4) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 I4)) := by
      simpa using (sum_cons_index (k := 2 * t + 4) (n := n)
        (fun I5 : Fin (2 * t + 5) → Fin n => B (Fin.cons k0 I5)))
    have h3 (k0 k1 : Fin n) :
        (∑ I4 : Fin (2 * t + 4) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 I4))) =
          ∑ k2 : Fin n, ∑ I3 : Fin (2 * t + 3) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I3))) := by
      simpa using (sum_cons_index (k := 2 * t + 3) (n := n)
        (fun I4 : Fin (2 * t + 4) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 I4))))
    have h4 (k0 k1 k2 : Fin n) :
        (∑ I3 : Fin (2 * t + 3) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I3)))) =
          ∑ k3 : Fin n, ∑ I2 : Fin (2 * t + 2) → Fin n,
            B (Fin.cons k0 (Fin.cons k1
              (Fin.cons k2 (Fin.cons k3 I2)))) := by
      simpa using (sum_cons_index (k := 2 * t + 2) (n := n)
        (fun I3 : Fin (2 * t + 3) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I3)))))
    have h5 (k0 k1 k2 k3 : Fin n) :
        (∑ I2 : Fin (2 * t + 2) → Fin n,
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3 I2))))) =
          ∑ i : Fin n, ∑ I1 : Fin (2 * t + 1) → Fin n,
            B (Fin.cons k0 (Fin.cons k1
              (Fin.cons k2 (Fin.cons k3 (Fin.cons i I1))))) := by
      simpa using (sum_cons_index (k := 2 * t + 1) (n := n)
        (fun I2 : Fin (2 * t + 2) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3 I2))))))
    have h6 (k0 k1 k2 k3 i : Fin n) :
        (∑ I1 : Fin (2 * t + 1) → Fin n,
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3 (Fin.cons i I1)))))) =
          ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            B (Fin.cons k0 (Fin.cons k1
              (Fin.cons k2 (Fin.cons k3
                (Fin.cons i (Fin.cons j U)))))) := by
      simpa using (sum_cons_index (k := 2 * t) (n := n)
        (fun I1 : Fin (2 * t + 1) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3 (Fin.cons i I1)))))))
    unfold hsNormSqBarycenter
    rw [h1]
    simp_rw [h2, h3, h4, h5, h6]
    rfl
  change (∑ K : Fin 4 → Fin n, F K) = _
  rw [hK1]
  simp_rw [hK2, hK3, hK4]
  simp only [F]
  simp
  change
    (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
      ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (evenFourSphereSliceMatrix f
          (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3 (default : Fin 0 → Fin n))))) U i j) ^ 2) = _
  have horder :
      (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
        ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          (barycenter (2 * t + 6) f
            (Fin.cons k0 (Fin.cons k1
              (Fin.cons k2 (Fin.cons k3
                (Fin.cons i (Fin.cons j U))))))) ^ 2) =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (barycenter (2 * t + 6) f
              (Fin.cons k0 (Fin.cons k1
                (Fin.cons k2 (Fin.cons k3
                  (Fin.cons i (Fin.cons j U))))))) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k0 hk0
    apply Finset.sum_congr rfl
    intro k1 hk1
    apply Finset.sum_congr rfl
    intro k2 hk2
    apply Finset.sum_congr rfl
    intro k3 hk3
    exact evenFourSphere_sum_comm₃
      (fun i j U =>
        (barycenter (2 * t + 6) f
          (Fin.cons k0 (Fin.cons k1
            (Fin.cons k2 (Fin.cons k3
              (Fin.cons i (Fin.cons j U))))))) ^ 2)
  simp only [evenFourSphereSliceMatrix, evenFourSpherePath]
  exact horder.symm.trans hnormal.symm

lemma evenFourSphereSym_mass_le {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (evenFourSphereSymSliceMatrix f K U i j) ^ 2 ≤
      hsNormSqBarycenter (2 * t + 6) f := by
  classical
  rw [← evenFourSphereSlice_mass_eq f]
  have hpoint : ∀ (K : Fin 4 → Fin n) (U : Fin (2 * t) → Fin n)
      (i j : Fin n),
      (evenFourSphereSymSliceMatrix f K U i j) ^ 2 ≤
        ((evenFourSphereSliceMatrix f K U i j) ^ 2 +
          (evenFourSphereSliceMatrix f K U j i) ^ 2) / 2 := by
    intro K U i j
    dsimp [evenFourSphereSymSliceMatrix]
    nlinarith [sq_nonneg (evenFourSphereSliceMatrix f K U i j -
      evenFourSphereSliceMatrix f K U j i)]
  have hhalf : ∀ (K : Fin 4 → Fin n) (U : Fin (2 * t) → Fin n),
      (∑ i : Fin n, ∑ j : Fin n,
        ((evenFourSphereSliceMatrix f K U i j) ^ 2 +
          (evenFourSphereSliceMatrix f K U j i) ^ 2) / 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (evenFourSphereSliceMatrix f K U i j) ^ 2 := by
    intro K U
    have hsw :
        (∑ i : Fin n, ∑ j : Fin n,
          (evenFourSphereSliceMatrix f K U j i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (evenFourSphereSliceMatrix f K U i j) ^ 2 := by
      rw [Finset.sum_comm]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          ((evenFourSphereSliceMatrix f K U i j) ^ 2 +
            (evenFourSphereSliceMatrix f K U j i) ^ 2) / 2) =
          ((∑ i : Fin n, ∑ j : Fin n,
              (evenFourSphereSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n,
              (evenFourSphereSliceMatrix f K U j i) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (evenFourSphereSliceMatrix f K U i j) ^ 2 := by
        rw [hsw]
        ring
  refine Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun U _ => ?_
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        (evenFourSphereSymSliceMatrix f K U i j) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((evenFourSphereSliceMatrix f K U i j) ^ 2 +
            (evenFourSphereSliceMatrix f K U j i) ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact hpoint K U i j
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (evenFourSphereSliceMatrix f K U i j) ^ 2 := hhalf K U

lemma evenFourSphereSlice_trace_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (K : Fin 4 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    ∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i =
      -(2 * (t : ℝ) + 4) *
        barycenter (2 * t + 4) f
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)) := by
  have hdiag : ∀ i : Fin n,
      evenFourSphereSymSliceMatrix f K U i i =
        barycenter (2 * t + 6) f (evenFourSpherePath K i i U) := by
    intro i
    dsimp [evenFourSphereSymSliceMatrix, evenFourSphereSliceMatrix]
    ring
  have hmove (a : Fin n) (R : Fin (2 * t + 5) → Fin n) :
      barycenter (2 * t + 6) f (Fin.cons a R) =
        barycenter (2 * t + 6) f (Fin.snoc R a) := by
    simpa [Nat.add_assoc] using
      (barycenter_cons_eq_snoc (K := 2 * t + 5) f a R)
  have hrot (i : Fin n) :
      barycenter (2 * t + 6) f (evenFourSpherePath K i i U) =
        barycenter (2 * t + 6) f
          (Fin.cons i (Fin.cons i
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3)))) := by
    dsimp [evenFourSpherePath]
    rw [hmove (K 0)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 1)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 2)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 3)]
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons]
    rw [← Fin.cons_snoc_eq_snoc_cons]
  have htrace :=
    sum_barycenter_cons_diag_eq_neg_mul (k := 2 * t + 4) hn hf hhom
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3))
  simp_rw [hdiag, hrot]
  rw [htrace]
  push_cast
  ring

lemma evenFourSphereTrace_mass_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2 =
      (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f := by
  classical
  have hmass :
      hsNormSqBarycenter (2 * t + 4) f =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
          ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 4) f
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) k3)) ^ 2 := by
    let B : (Fin (2 * t + 4) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 4) f I) ^ 2
    have h1 :
        (∑ I : Fin (2 * t + 4) → Fin n, B I) =
          ∑ k3 : Fin n, ∑ I3 : Fin (2 * t + 3) → Fin n,
            B (Fin.snoc I3 k3) := by
      simpa using (sum_snoc_index (K := 2 * t + 3) (n := n) B)
    have h2 (k3 : Fin n) :
        (∑ I3 : Fin (2 * t + 3) → Fin n, B (Fin.snoc I3 k3)) =
          ∑ k2 : Fin n, ∑ I2 : Fin (2 * t + 2) → Fin n,
            B (Fin.snoc (Fin.snoc I2 k2) k3) := by
      simpa using (sum_snoc_index (K := 2 * t + 2) (n := n)
        (fun I3 : Fin (2 * t + 3) → Fin n => B (Fin.snoc I3 k3)))
    have h3 (k3 k2 : Fin n) :
        (∑ I2 : Fin (2 * t + 2) → Fin n,
          B (Fin.snoc (Fin.snoc I2 k2) k3)) =
          ∑ k1 : Fin n, ∑ I1 : Fin (2 * t + 1) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc I1 k1) k2) k3) := by
      simpa using (sum_snoc_index (K := 2 * t + 1) (n := n)
        (fun I2 : Fin (2 * t + 2) → Fin n =>
          B (Fin.snoc (Fin.snoc I2 k2) k3)))
    have h4 (k3 k2 k1 : Fin n) :
        (∑ I1 : Fin (2 * t + 1) → Fin n,
          B (Fin.snoc (Fin.snoc (Fin.snoc I1 k1) k2) k3)) =
          ∑ k0 : Fin n, ∑ U : Fin (2 * t) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) k3) := by
      simpa using (sum_snoc_index (K := 2 * t) (n := n)
        (fun I1 : Fin (2 * t + 1) → Fin n =>
          B (Fin.snoc (Fin.snoc (Fin.snoc I1 k1) k2) k3)))
    unfold hsNormSqBarycenter
    rw [h1]
    simp_rw [h2, h3, h4]
    calc
      (∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
          ∑ U : Fin (2 * t) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) k3)) =
          ∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k0 : Fin n, ∑ k1 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) k3) := by
        apply Finset.sum_congr rfl
        intro k3 hk3
        apply Finset.sum_congr rfl
        intro k2 hk2
        rw [Finset.sum_comm]
      _ = ∑ k3 : Fin n, ∑ k0 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) k3) := by
        apply Finset.sum_congr rfl
        intro k3 hk3
        rw [Finset.sum_comm]
      _ = ∑ k0 : Fin n, ∑ k3 : Fin n, ∑ k2 : Fin n, ∑ k1 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) k3) := by
        rw [Finset.sum_comm]
      _ = ∑ k0 : Fin n, ∑ k3 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) k3) := by
        apply Finset.sum_congr rfl
        intro k0 hk0
        apply Finset.sum_congr rfl
        intro k3 hk3
        rw [Finset.sum_comm]
      _ = ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k3 : Fin n, ∑ k2 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) k3) := by
        apply Finset.sum_congr rfl
        intro k0 hk0
        rw [Finset.sum_comm]
      _ = ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k3 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) k3) := by
        apply Finset.sum_congr rfl
        intro k0 hk0
        apply Finset.sum_congr rfl
        intro k1 hk1
        rw [Finset.sum_comm]
  simp_rw [evenFourSphereSlice_trace_eq hn f hf hhom]
  simp only [neg_mul, neg_sq]
  let c : ℝ := 2 * (t : ℝ) + 4
  let G : (Fin 4 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n,
      (c * barycenter (2 * t + 4) f
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2)) (K 3))) ^ 2
  have hK1 :
      (∑ K : Fin 4 → Fin n, G K) =
        ∑ k0 : Fin n, ∑ K3 : Fin 3 → Fin n, G (Fin.cons k0 K3) := by
    simpa using (sum_cons_index (k := 3) (n := n) G)
  have hK2 (k0 : Fin n) :
      (∑ K3 : Fin 3 → Fin n, G (Fin.cons k0 K3)) =
        ∑ k1 : Fin n, ∑ K2 : Fin 2 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 K2)) := by
    simpa using (sum_cons_index (k := 2) (n := n)
      (fun K3 : Fin 3 → Fin n => G (Fin.cons k0 K3)))
  have hK3 (k0 k1 : Fin n) :
      (∑ K2 : Fin 2 → Fin n, G (Fin.cons k0 (Fin.cons k1 K2))) =
        ∑ k2 : Fin n, ∑ K1 : Fin 1 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K1))) := by
    simpa using (sum_cons_index (k := 1) (n := n)
      (fun K2 : Fin 2 → Fin n => G (Fin.cons k0 (Fin.cons k1 K2))))
  have hK4 (k0 k1 k2 : Fin n) :
      (∑ K1 : Fin 1 → Fin n,
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K1)))) =
        ∑ k3 : Fin n, ∑ K0 : Fin 0 → Fin n,
          G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons k3 K0)))) := by
    simpa using (sum_cons_index (k := 0) (n := n)
      (fun K1 : Fin 1 → Fin n =>
        G (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K1)))))
  have hcoord0 (x0 x1 x2 x3 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3 K0))) :
        Fin 4 → Fin n) 0 = x0 := by rfl
  have hcoord1 (x0 x1 x2 x3 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3 K0))) :
        Fin 4 → Fin n) 1 = x1 := by rfl
  have hcoord2 (x0 x1 x2 x3 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3 K0))) :
        Fin 4 → Fin n) 2 = x2 := by rfl
  have hcoord3 (x0 x1 x2 x3 : Fin n) (K0 : Fin 0 → Fin n) :
      (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3 K0))) :
        Fin 4 → Fin n) 3 = x3 := by rfl
  change (∑ K : Fin 4 → Fin n, G K) =
    (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f
  rw [hK1]
  simp_rw [hK2, hK3, hK4]
  simp only [G]
  simp only [hcoord0, hcoord1, hcoord2, hcoord3]
  simp
  rw [hmass]
  simp only [c, mul_pow]
  simp [Finset.mul_sum]

set_option maxHeartbeats 4000000 in
lemma evenFourSphere_integral_aggregate_sq_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ, ∑ K : Fin 4 → Fin n,
        (evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 6) f +
            (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f)) := by
  classical
  let c : ℝ := (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3
  let a : ℝ := ((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
    normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        evenFourSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 4 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          evenFourSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (evenFourSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 4 → Fin n,
        (evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (evenFourSphereAggregate_sq_le f θ hθ K))
  have hleft : Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 4 → Fin n,
        (evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
    have hmeas : Measurable (fun θ : Fin n → ℝ =>
        ∑ K : Fin 4 → Fin n,
          (evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
            (projPerpMatrix θ) K) ^ 2) := by
      have heven (I : Fin (2 * t + 2) → Fin n) :
          Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
            evenPairProductOfProjTwo (s := t + 1) pm I) := by
        unfold evenPairProductOfProjTwo evenPairProductOfProj
        apply Finset.measurable_prod
        intro q hq
        exact measurable_const.sub (measurable_matrix_entry _ _)
      have hagg (K : Fin 4 → Fin n) :
          Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
            evenFourPathAggregate (s := t)
              (barycenter (2 * t + 6) f) pm K) := by
        unfold evenFourPathAggregate
        apply Finset.measurable_sum
        intro I hI
        apply Finset.measurable_sum
        intro p hp
        apply Finset.measurable_sum
        intro q hq
        apply Finset.measurable_sum
        intro r hr
        apply Finset.measurable_sum
        intro t0 ht
        have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
            if evenFourPathIndex I p q r t0 = K then (1 : ℝ) else 0) := measurable_const
        exact (((measurable_const.mul measurable_const).mul
          (heven (evenFourResidualIndex I p q r t0))).mul hind)
      apply Finset.measurable_sum
      intro K hK
      exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
    apply hscaled.mono' hmeas.aestronglyMeasurable
    filter_upwards [hpoint] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hθ
  have hquad_eq (K : Fin 4 → Fin n) (U : Fin (2 * t) → Fin n) :
      ∫ θ : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n,
            evenFourSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) =
        c * (2 * (∑ i : Fin n, ∑ j : Fin n,
            (evenFourSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2) := by
    dsimp [c]
    exact integral_sq_quadraticForm_sphereLaw hn
      (evenFourSphereSymSliceMatrix f K U)
      (evenFourSphereSymSliceMatrix_isSymm f K U) r
  have hswapint :
      ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) =
        ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          c * (2 * (∑ i : Fin n, ∑ j : Fin n,
              (evenFourSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2) := by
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
  have hfactor (H : (Fin 4 → Fin n) → (Fin (2 * t) → Fin n) → ℝ) :
      (∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
        c * ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
    calc
      (∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
          ∑ K : Fin 4 → Fin n, c * ∑ U : Fin (2 * t) → Fin n, H K U := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.mul_sum]
      _ = c * ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
        rw [Finset.mul_sum]
  have hfactor2 :
      (∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (evenFourSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2)) =
        2 * ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (evenFourSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2 := by
    calc
      (∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (evenFourSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2)) =
          ∑ K : Fin 4 → Fin n,
            (2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (evenFourSphereSymSliceMatrix f K U i j) ^ 2 +
              ∑ U : Fin (2 * t) → Fin n,
                (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ K : Fin 4 → Fin n,
            2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (evenFourSphereSymSliceMatrix f K U i j) ^ 2) +
          ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = 2 * ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (evenFourSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [← Finset.mul_sum]
  have hmass :
      (∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (evenFourSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2)) ≤
        2 * hsNormSqBarycenter (2 * t + 6) f +
          (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f := by
    rw [hfactor2, evenFourSphereTrace_mass_eq hn f hf hhom]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (evenFourSphereSym_mass_le f) (by norm_num))
      (le_refl _)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    ∫ θ : Fin n → ℝ, ∑ K : Fin 4 → Fin n,
        (evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ∫ θ : Fin n → ℝ, a ^ 2 * g θ ∂(sphereLaw n) :=
        integral_mono_ae hleft hscaled hpoint
    _ = a ^ 2 * ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_const_mul]
    _ = a ^ 2 * (c *
          ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (2 * (∑ i : Fin n, ∑ j : Fin n,
                (evenFourSphereSymSliceMatrix f K U i j) ^ 2) +
              (∑ i : Fin n, evenFourSphereSymSliceMatrix f K U i i) ^ 2)) := by
      rw [hswapint, hfactor]
    _ ≤ a ^ 2 * (c *
          (2 * hsNormSqBarycenter (2 * t + 6) f +
            (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
      exact mul_le_mul_of_nonneg_left hmass hc0
    _ = ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 6) f +
            (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f)) := by
      dsimp [a, c]
      ring

/-- The target-level-four projected square as a function of the projection matrix `pm` alone:
`(4!)⁻¹ ∑_K ((2s+6)!⁻¹ · (pm^{⊗4})(evenFourPathAggregate b pm)(K))²`.  At `pm = Aᵀ A` it equals
`‖((f^{=2s+6})|_V)^{=4}‖²`. -/
def evenFourProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 6) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Nat.factorial 4 : ℝ)⁻¹ *
    ∑ K : Fin 4 → Fin n,
      ((Nat.factorial (2 * s + 6) : ℝ)⁻¹ *
        applyTensor pm (evenFourPathAggregate (s := s) b pm) K) ^ 2

lemma evenFourProjectionForm_projPerp_le_aggregate
    {n s : ℕ} (b : (Fin (2 * s + 6) → Fin n) → ℝ)
    (θ : Fin n → ℝ) (hθ : θ ⬝ᵥ θ = 1) :
    evenFourProjectionForm b (projPerpMatrix θ) ≤
      (Nat.factorial 4 : ℝ)⁻¹ * (Nat.factorial (2 * s + 6) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 4 → Fin n,
          (evenFourPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
  classical
  have happly := sum_sq_applyTensor_le_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)
    (evenFourPathAggregate (s := s) b (projPerpMatrix θ))
  let c : ℝ := (Nat.factorial (2 * s + 6) : ℝ)⁻¹
  have hscaled :
      ∑ K : Fin 4 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (evenFourPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
        ∑ K : Fin 4 → Fin n,
          (c * evenFourPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
    calc
      ∑ K : Fin 4 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (evenFourPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 =
          c ^ 2 * ∑ K : Fin 4 → Fin n,
            (applyTensor (projPerpMatrix θ)
              (evenFourPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        simp only [mul_pow]
        rw [← Finset.mul_sum]
      _ ≤ c ^ 2 * ∑ K : Fin 4 → Fin n,
          (evenFourPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left happly (sq_nonneg c)
      _ = ∑ K : Fin 4 → Fin n,
          (c * evenFourPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        simp only [mul_pow]
        rw [Finset.mul_sum]
  unfold evenFourProjectionForm
  calc
    (Nat.factorial 4 : ℝ)⁻¹ *
        ∑ K : Fin 4 → Fin n,
          ((Nat.factorial (2 * s + 6) : ℝ)⁻¹ *
            applyTensor (projPerpMatrix θ)
              (evenFourPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
      (Nat.factorial 4 : ℝ)⁻¹ *
        ∑ K : Fin 4 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (evenFourPathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        rfl
    _ ≤ (Nat.factorial 4 : ℝ)⁻¹ *
        ∑ K : Fin 4 → Fin n,
          (c * evenFourPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (Nat.factorial 4 : ℝ)⁻¹ * (Nat.factorial (2 * s + 6) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 4 → Fin n,
          (evenFourPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
      calc
        _ = (Nat.factorial 4 : ℝ)⁻¹ * (c ^ 2 *
            ∑ K : Fin 4 → Fin n,
              (evenFourPathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2) := by
              simp [mul_pow, Finset.mul_sum]
        _ = _ := by
          dsimp [c]
          ring

set_option maxHeartbeats 3000000 in
lemma norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 4
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 6) f)))‖ ^ 2 =
      evenFourProjectionForm (barycenter (2 * s + 6) f)
        (A.transpose * A) := by
  have hgeneric :=
    norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_even_of_normal
      (s := s) hmn A hA hθ hAθ f
  have hpm : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hprod (I : Fin (2 * s + 6) → Fin n)
      (p : Fin (2 * s + 6)) (q : Fin (2 * s + 5))
      (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3)) :
      ∏ j : Fin (2 * s + 2), θ
          ((Fin.removeNth t
            (Fin.removeNth r
              (Fin.removeNth q (Fin.removeNth p I)))) j) =
        evenPairProductOfProjTwo (s := s + 1) (projPerpMatrix θ)
          (evenFourResidualIndex I p q r t) := by
    exact prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := s + 1) θ
      (Fin.removeNth t
        (Fin.removeNth r
          (Fin.removeNth q (Fin.removeNth p I))))
  simp_rw [hprod, ← hpm] at hgeneric
  have hcontract (a b c d : Fin m) :
      ∑ I : Fin (2 * s + 6) → Fin n, barycenter (2 * s + 6) f I *
          (∑ p : Fin (2 * s + 6), A a (I p) *
            (∑ q : Fin (2 * s + 5),
              A b ((Fin.removeNth p I) q) *
                (∑ r : Fin (2 * s + 4),
                  A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                    (∑ t : Fin (2 * s + 3),
                      A d
                          ((Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I))) t) *
                        (normalEvenHermiteCoeff (s + 1) *
                          evenPairProductOfProjTwo (s := s + 1)
                            (A.transpose * A)
                            (evenFourResidualIndex I p q r t)))))) =
        applyRectTensor A
          (evenFourPathAggregate (s := s)
            (barycenter (2 * s + 6) f) (A.transpose * A))
          (targetFourIndex a b c d) := by
    have h0 : targetFourIndex a b c d 0 = a := by rfl
    have h1 : targetFourIndex a b c d 1 = b := by rfl
    have h2 : targetFourIndex a b c d 2 = c := by rfl
    have h3 : targetFourIndex a b c d 3 = d := by rfl
    simpa only [h0, h1, h2, h3] using
      (evenFourPathAggregate_applyRectTensor (s := s) A
        (barycenter (2 * s + 6) f) (targetFourIndex a b c d))
  simp_rw [hcontract] at hgeneric
  have hJidx (J : Fin 4 → Fin m) :
      targetFourIndex (J 0) (J 1) (J 2) (J 3) = J := by
    funext j
    fin_cases j <;> rfl
  simp_rw [hJidx] at hgeneric
  unfold evenFourProjectionForm
  rw [hgeneric]
  simp only [mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA]

lemma measurable_evenFourProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 6) → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      evenFourProjectionForm b pm) := by
  classical
  have heven (I : Fin (2 * s + 2) → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenPairProductOfProjTwo (s := s + 1) pm I) := by
    unfold evenPairProductOfProjTwo evenPairProductOfProj
    apply Finset.measurable_prod
    intro q hq
    exact measurable_const.sub (measurable_matrix_entry _ _)
  have hagg (K : Fin 4 → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenFourPathAggregate (s := s) b pm K) := by
    unfold evenFourPathAggregate
    apply Finset.measurable_sum
    intro I hI
    apply Finset.measurable_sum
    intro p hp
    apply Finset.measurable_sum
    intro q hq
    apply Finset.measurable_sum
    intro r hr
    apply Finset.measurable_sum
    intro t0 ht
    have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
        if evenFourPathIndex I p q r t0 = K then (1 : ℝ) else 0) := measurable_const
    exact ((measurable_const.mul measurable_const).mul
      (heven (evenFourResidualIndex I p q r t0))).mul hind
  unfold evenFourProjectionForm
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro K hK
  have happly : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      applyTensor pm (evenFourPathAggregate (s := s) b pm) K) := by
    unfold applyTensor
    apply Finset.measurable_sum
    intro I hI
    have hprod : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        ∏ j : Fin 4, pm (I j) (K j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact measurable_matrix_entry _ _
    exact (hagg I).mul hprod
  exact (measurable_const.mul happly).pow_const 2

/-- Frame to sphere, even source degree, target level four: the frame average of
`‖((f^{=2s+6})|_V)^{=4}‖²` equals the sphere average of `evenFourProjectionForm` at
`projPerpMatrix θ`. -/
theorem lintegral_levelProjL2_four_even_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (s : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 4
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 6) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (evenFourProjectionForm (barycenter (2 * s + 6) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (evenFourProjectionForm (barycenter (2 * s + 6) f) Pm)) :=
    (measurable_evenFourProjectionForm (barycenter (2 * s + 6) f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 4
            (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 6) f)))‖ ^ 2) =
        ENNReal.ofReal (evenFourProjectionForm (barycenter (2 * s + 6) f)
          (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
      (s := s) hmn A hA hθ hAθ f]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 4
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 6) f)))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (evenFourProjectionForm (barycenter (2 * s + 6) f)
          (A.transpose * A)) ∂ν := lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (evenFourProjectionForm (barycenter (2 * s + 6) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

lemma evenFourSphere_integrable_aggregate_sum {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 4 → Fin n,
        (evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
  classical
  let a : ℝ := ((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
    normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 4 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        evenFourSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 4 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          evenFourSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact integrable_sq_matrix_quadratic_general hn
      (evenFourSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 4 → Fin n,
        (evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (evenFourSphereAggregate_sq_le f θ hθ K))
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 4 → Fin n,
        (evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
          (projPerpMatrix θ) K) ^ 2) := by
    have heven (I : Fin (2 * t + 2) → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenPairProductOfProjTwo (s := t + 1) pm I) := by
      unfold evenPairProductOfProjTwo evenPairProductOfProj
      apply Finset.measurable_prod
      intro q hq
      exact measurable_const.sub (measurable_matrix_entry _ _)
    have hagg (K : Fin 4 → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenFourPathAggregate (s := t)
            (barycenter (2 * t + 6) f) pm K) := by
      unfold evenFourPathAggregate
      apply Finset.measurable_sum
      intro I hI
      apply Finset.measurable_sum
      intro p hp
      apply Finset.measurable_sum
      intro q hq
      apply Finset.measurable_sum
      intro r hr
      apply Finset.measurable_sum
      intro t0 ht
      have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          if evenFourPathIndex I p q r t0 = K then (1 : ℝ) else 0) := measurable_const
      exact ((measurable_const.mul measurable_const).mul
        (heven (evenFourResidualIndex I p q r t0))).mul hind
    apply Finset.measurable_sum
    intro K hK
    exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
  apply hscaled.mono' hmeas.aestronglyMeasurable
  filter_upwards [hpoint] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hθ

set_option maxHeartbeats 3000000 in
/-- The sphere bound for `evenFourProjectionForm`, in terms of the fourth sphere moment of one
coordinate and the Hilbert–Schmidt masses of the barycenters `b_{2t+6}(f)` and `b_{2t+4}(f)`. -/
lemma lintegral_evenFourProjectionForm_sphere_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (evenFourProjectionForm (barycenter (2 * t + 6) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((Nat.factorial 4 : ℝ)⁻¹ * (Nat.factorial (2 * t + 6) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 6) f +
                (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f)))) := by
  classical
  let c : ℝ := (Nat.factorial 4 : ℝ)⁻¹ *
    (Nat.factorial (2 * t + 6) : ℝ)⁻¹ ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 4 → Fin n,
      (evenFourPathAggregate (s := t) (barycenter (2 * t + 6) f)
        (projPerpMatrix θ) K) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    exact evenFourSphere_integrable_aggregate_sum hn f
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ => ENNReal.ofReal
        (evenFourProjectionForm (barycenter (2 * t + 6) f)
          (projPerpMatrix θ))) ≤ᵐ[sphereLaw n]
      (fun θ => ENNReal.ofReal (c * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    exact evenFourProjectionForm_projPerp_le_aggregate
      (s := t) (barycenter (2 * t + 6) f) θ hθ
  calc
    ∫⁻ θ, ENNReal.ofReal
        (evenFourProjectionForm (barycenter (2 * t + 6) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          ((((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
              normalEvenHermiteCoeff (t + 1)) ^ 2 *
            (2 * hsNormSqBarycenter (2 * t + 6) f +
              (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f)))) := by
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [c]; positivity)
      exact evenFourSphere_integral_aggregate_sq_le hn f hf hhom r
    _ = ENNReal.ofReal
        ((Nat.factorial 4 : ℝ)⁻¹ * (Nat.factorial (2 * t + 6) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 6) f +
                (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f)))) := rfl

/-- The constant in the target-level-four bound at even source degree `2*t+6` (see the module
docstring). -/
def evenFourLowerConst (t : ℕ) : ℝ :=
  (Nat.factorial 4 : ℝ)⁻¹ * (Nat.factorial (2 * t + 6) : ℝ)⁻¹ ^ 2 *
    (((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1)) ^ 2 *
      (2 * (Nat.factorial (2 * t + 6) : ℝ) +
        (2 * (t : ℝ) + 4) ^ 2 * (Nat.factorial (2 * t + 4) : ℝ))

set_option maxHeartbeats 1000000 in
/-- Target level four at even source degree `2*t+6`: for a uniform frame law and a
`0`-homogeneous `f ∈ L²(γⁿ)`, the frame average of `‖((f^{=2t+6})|_V)^{=4}‖²` is at most
`evenFourLowerConst t / (n (n+2)) · ‖f‖₂²`. -/
theorem lintegral_levelProjL2_four_even_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (t : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 4
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * t + 6) f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (evenFourLowerConst t /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have heq := lintegral_levelProjL2_four_even_frame_eq_sphere hmn ν hν f t
  rw [heq]
  refine (lintegral_evenFourProjectionForm_sphere_le hn f hf hhom ⟨0, hn⟩).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [integral_pow_four_sphereLaw hn ⟨0, hn⟩]
  set N : ℝ := ‖hf.toLp f‖ ^ 2 with hN
  set D : ℝ := (n : ℝ) * ((n : ℝ) + 2) with hD
  have hDpos : 0 < D := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hD]
    exact mul_pos hnpos (by linarith)
  have hA := hsNormSqBarycenter_le_factorial (k := 2 * t + 6) f hf
  have hB := hsNormSqBarycenter_le_factorial (k := 2 * t + 4) f hf
  have hstep :
      2 * hsNormSqBarycenter (2 * t + 6) f +
          (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f ≤
        (2 * (Nat.factorial (2 * t + 6) : ℝ) +
          (2 * (t : ℝ) + 4) ^ 2 *
            (Nat.factorial (2 * t + 4) : ℝ)) * N := by
    have hq : (0 : ℝ) ≤ (2 * (t : ℝ) + 4) ^ 2 := sq_nonneg _
    calc
      2 * hsNormSqBarycenter (2 * t + 6) f +
          (2 * (t : ℝ) + 4) ^ 2 * hsNormSqBarycenter (2 * t + 4) f ≤
          2 * ((Nat.factorial (2 * t + 6) : ℝ) * N) +
            (2 * (t : ℝ) + 4) ^ 2 *
              ((Nat.factorial (2 * t + 4) : ℝ) * N) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left hB hq)
      _ = (2 * (Nat.factorial (2 * t + 6) : ℝ) +
          (2 * (t : ℝ) + 4) ^ 2 *
            (Nat.factorial (2 * t + 4) : ℝ)) * N := by
        ring
  set c2 : ℝ :=
    (((2 * t + 6) * (2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
      normalEvenHermiteCoeff (t + 1)) ^ 2 with hc2
  have hc2pos : 0 ≤ c2 := by rw [hc2]; positivity
  have hcpos : (0 : ℝ) ≤
      (Nat.factorial 4 : ℝ)⁻¹ * (Nat.factorial (2 * t + 6) : ℝ)⁻¹ ^ 2 := by
    positivity
  have hthree : (3 / D) / 3 = D⁻¹ := by
    field_simp
  rw [hthree]
  have hfinal :
      ((Nat.factorial 4 : ℝ)⁻¹ * (Nat.factorial (2 * t + 6) : ℝ)⁻¹ ^ 2) *
          (D⁻¹ * (c2 *
            (2 * hsNormSqBarycenter (2 * t + 6) f +
              (2 * (t : ℝ) + 4) ^ 2 *
                hsNormSqBarycenter (2 * t + 4) f))) ≤
        ((Nat.factorial 4 : ℝ)⁻¹ * (Nat.factorial (2 * t + 6) : ℝ)⁻¹ ^ 2) *
          (D⁻¹ * (c2 *
            ((2 * (Nat.factorial (2 * t + 6) : ℝ) +
              (2 * (t : ℝ) + 4) ^ 2 *
                (Nat.factorial (2 * t + 4) : ℝ)) * N))) := by
    have hDinv : (0 : ℝ) ≤ D⁻¹ := le_of_lt (inv_pos.2 hDpos)
    refine mul_le_mul_of_nonneg_left ?_ hcpos
    refine mul_le_mul_of_nonneg_left ?_ hDinv
    exact mul_le_mul_of_nonneg_left hstep hc2pos
  refine hfinal.trans (le_of_eq ?_)
  rw [evenFourLowerConst, hc2]
  field_simp [hDpos.ne']
