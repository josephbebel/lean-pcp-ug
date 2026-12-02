import UniqueGames.EldanMoshkovitz.LowerLeakage.General
import UniqueGames.EldanMoshkovitz.HermiteTensor.DiagonalTrace
import UniqueGames.EldanMoshkovitz.Sphere.Moments

/-!
# Arbitrary odd source degree, target level three

Part of the lower-leakage estimate in the proof of Theorem 6.1 of Eldan–Moshkovitz (ECCC
TR20-093, §6).  For source degree `2t + 5`, the frame average of the level-three squared norm of
the restriction `(f^{=2t+5})|_V` is transported from the uniform frame law to the sphere
(`lintegral_levelProjL2_three_odd_frame_eq_sphere`) and bounded there by the fourth moments of
the sphere law and the trace of the barycenter slices.  The result,
`lintegral_levelProjL2_three_odd_frame_le_general`, bounds the frame average of
`‖((f^{=2t+5})|_V)^{=3}‖²` by `oddThreeLowerConst t / (n (n+2)) · ‖f‖₂²` for `0`-homogeneous
`f`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The index `(K 0, K 1, K 2, i, j, U) : Fin (2t + 5) → Fin n`. -/
def oddThreeSpherePath {n t : ℕ} (K : Fin 3 → Fin n) (i j : Fin n)
    (U : Fin (2 * t) → Fin n) : Fin (2 * t + 5) → Fin n :=
  Fin.cons (K 0) (Fin.cons (K 1) (Fin.cons (K 2)
    (Fin.cons i (Fin.cons j U))))

/-- For fixed `K` and `U`, the matrix `(i, j) ↦ b_{2t+5}(f)(K, i, j, U)` of barycenter
entries. -/
def oddThreeSphereSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 3 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => barycenter (2 * t + 5) f (oddThreeSpherePath K i j U)

/-- The symmetric part of `oddThreeSphereSliceMatrix f K U`. -/
def oddThreeSphereSymSliceMatrix {n t : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 3 → Fin n) (U : Fin (2 * t) → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (oddThreeSphereSliceMatrix f K U i j +
      oddThreeSphereSliceMatrix f K U j i) / 2

lemma oddThreeSphereSymSliceMatrix_isSymm {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (K : Fin 3 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    (oddThreeSphereSymSliceMatrix f K U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  dsimp [oddThreeSphereSymSliceMatrix]
  ring

lemma oddThreeSphere_sum_comm₃ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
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

lemma oddThreeSpherePath_eq_canonical {n t : ℕ} (K : Fin 3 → Fin n)
    (i j : Fin n) (U : Fin (2 * t) → Fin n) :
    oddThreeCanonicalPath (s := t + 1) K (Fin.cons i (Fin.cons j U)) =
      oddThreeSpherePath K i j U := by
  simp [oddThreeCanonicalPath, oddThreeSpherePath, Fin.insertNth_zero',
    Nat.mul_succ]

lemma oddThreeSphereAggregate_weighted {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) (K : Fin 3 → Fin n) :
    oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
        (projPerpMatrix θ) K =
      ((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              oddThreeSphereSliceMatrix (t := t) f K U i j * θ i * θ j) := by
  have hcollapse := oddThreePathAggregate_barycenter_eq_canonical (s := t + 1) f
    (projPerpMatrix θ) K
  have hcollapse' :
      oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ) K =
        ((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
          ∑ R : Fin (2 * t + 2) → Fin n,
            barycenter (2 * t + 5) f
                (oddThreeCanonicalPath (s := t + 1) K R) *
              (normalEvenHermiteCoeff (t + 1) *
                evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ) R) := by
    have hcollapse0 := hcollapse
    simp only [Nat.mul_succ] at hcollapse0
    convert hcollapse0 using 1
    push_cast
    ring
  rw [hcollapse']
  let G : (Fin (2 * t + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * t + 5) f (oddThreeCanonicalPath (s := t + 1) K R) *
      (normalEvenHermiteCoeff (t + 1) *
        evenPairProductOfProjTwo (s := t + 1) (projPerpMatrix θ) R)
  change ((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) * ∑ R, G R = _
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
            oddThreeSphereSliceMatrix (t := t) f K U i j * θ i * θ j) := by
    let c : ℝ := normalEvenHermiteCoeff (t + 1)
    let w : (Fin (2 * t) → Fin n) → ℝ := fun U =>
      ∏ j : Fin (2 * t), θ (U j)
    let H : (Fin (2 * t) → Fin n) → Fin n → Fin n → ℝ := fun U i j =>
      oddThreeSphereSliceMatrix (t := t) f K U i j * θ i * θ j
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
        _ = ∑ U : Fin (2 * t) → Fin n,
              c * (w U * ∑ i : Fin n, ∑ j : Fin n, H U i j) := by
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
        G (Fin.cons i (Fin.cons j U)) =
          (c * w U) * H U i j := by
      dsimp [G, c, w, H]
      rw [oddThreeSpherePath_eq_canonical]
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
      simp [oddThreeSphereSliceMatrix]
      ring
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U))) =
        ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          G (Fin.cons i (Fin.cons j U)) := by
        exact oddThreeSphere_sum_comm₃ (fun i j U => G (Fin.cons i (Fin.cons j U)))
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
    ((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
          G (Fin.cons i (Fin.cons j U)) =
      ((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        (normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              oddThreeSphereSliceMatrix (t := t) f K U i j * θ i * θ j)) := by
      rw [hsum]
    _ = ((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1) *
          ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
            (∑ i : Fin n, ∑ j : Fin n,
              oddThreeSphereSliceMatrix (t := t) f K U i j * θ i * θ j) := by
      ring

lemma oddThreeSphere_sum_prod_sq_theta {n : ℕ} (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (p : ℕ) :
    ∑ U : Fin p → Fin n, (∏ j : Fin p, θ (U j)) ^ 2 = 1 := by
  have hnorm : ∑ a : Fin n, θ a ^ 2 = 1 := by
    simpa [dotProduct, pow_two] using hθ
  have hgen : ∀ q : ℕ, ∑ U : Fin q → Fin n, (∏ j : Fin q, θ (U j)) ^ 2
      = (∑ a : Fin n, θ a ^ 2) ^ q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        have hsplit :
            (∑ U : Fin (q + 1) → Fin n, (∏ j : Fin (q + 1), θ (U j)) ^ 2) =
              ∑ a : Fin n, ∑ V : Fin q → Fin n,
                (∏ j : Fin (q + 1), θ ((Fin.cons a V : Fin (q + 1) → Fin n) j)) ^ 2 :=
          sum_cons_index _
        rw [hsplit]
        have hterm : ∀ (a : Fin n) (V : Fin q → Fin n),
            (∏ j : Fin (q + 1), θ ((Fin.cons a V : Fin (q + 1) → Fin n) j)) ^ 2 =
              θ a ^ 2 * (∏ j : Fin q, θ (V j)) ^ 2 := by
          intro a V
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
          _ = (∑ a : Fin n, θ a ^ 2) * (∑ a : Fin n, θ a ^ 2) ^ q := by
            rw [ih]
          _ = (∑ a : Fin n, θ a ^ 2) ^ (q + 1) := by ring
  rw [hgen p, hnorm, one_pow]

lemma oddThreeSphere_sum_quadratic_sym {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) :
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

lemma oddThreeSphereAggregate_sq_le {n t : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (K : Fin 3 → Fin n) :
    (oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
        (projPerpMatrix θ) K) ^ 2 ≤
      (((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
          normalEvenHermiteCoeff (t + 1)) ^ 2 *
        ∑ U : Fin (2 * t) → Fin n,
          (∑ i : Fin n, ∑ j : Fin n,
            oddThreeSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2 := by
  classical
  rw [oddThreeSphereAggregate_weighted f θ K]
  have hsym :
      (∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            oddThreeSphereSliceMatrix f K U i j * θ i * θ j)) =
        ∑ U : Fin (2 * t) → Fin n, (∏ j : Fin (2 * t), θ (U j)) *
          (∑ i : Fin n, ∑ j : Fin n,
            oddThreeSphereSymSliceMatrix f K U i j * θ i * θ j) := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [oddThreeSphere_sum_quadratic_sym]
    simp [oddThreeSphereSymSliceMatrix]
  rw [hsym, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (2 * t) → Fin n))
    (fun U : Fin (2 * t) → Fin n => ∏ j : Fin (2 * t), θ (U j))
    (fun U : Fin (2 * t) → Fin n =>
      ∑ i : Fin n, ∑ j : Fin n,
        oddThreeSphereSymSliceMatrix f K U i j * θ i * θ j)
  rw [oddThreeSphere_sum_prod_sq_theta θ hθ (2 * t), one_mul] at hcs
  exact hcs

lemma oddThreeSphereSlice_mass_eq {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (oddThreeSphereSliceMatrix f K U i j) ^ 2 =
      hsNormSqBarycenter (2 * t + 5) f := by
  classical
  let F : (Fin 3 → Fin n) → ℝ := fun K =>
    ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (oddThreeSphereSliceMatrix f K U i j) ^ 2
  have hK1 :
      (∑ K : Fin 3 → Fin n, F K) =
        ∑ k0 : Fin n, ∑ K2 : Fin 2 → Fin n, F (Fin.cons k0 K2) := by
    simpa using (sum_cons_index (k := 2) (n := n) F)
  have hK2 (k0 : Fin n) :
      (∑ K2 : Fin 2 → Fin n, F (Fin.cons k0 K2)) =
        ∑ k1 : Fin n, ∑ K1 : Fin 1 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 K1)) := by
    simpa using (sum_cons_index (k := 1) (n := n)
      (fun K2 : Fin 2 → Fin n => F (Fin.cons k0 K2)))
  have hK3 (k0 k1 : Fin n) :
      (∑ K1 : Fin 1 → Fin n, F (Fin.cons k0 (Fin.cons k1 K1))) =
        ∑ k2 : Fin n, ∑ K0 : Fin 0 → Fin n,
          F (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K0))) := by
    simpa using (sum_cons_index (k := 0) (n := n)
      (fun K1 : Fin 1 → Fin n => F (Fin.cons k0 (Fin.cons k1 K1))))
  have hnormal :
      hsNormSqBarycenter (2 * t + 5) f =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
          ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 5) f
              (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
                (Fin.cons i (Fin.cons j U)))))) ^ 2 := by
    let B : (Fin (2 * t + 5) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 5) f I) ^ 2
    have h1 :
        (∑ I : Fin (2 * t + 5) → Fin n, B I) =
          ∑ k0 : Fin n, ∑ I4 : Fin (2 * t + 4) → Fin n,
            B (Fin.cons k0 I4) := by
      simpa using (sum_cons_index (k := 2 * t + 4) (n := n) B)
    have h2 (k0 : Fin n) :
        (∑ I4 : Fin (2 * t + 4) → Fin n, B (Fin.cons k0 I4)) =
          ∑ k1 : Fin n, ∑ I3 : Fin (2 * t + 3) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 I3)) := by
      simpa using (sum_cons_index (k := 2 * t + 3) (n := n)
        (fun I4 : Fin (2 * t + 4) → Fin n => B (Fin.cons k0 I4)))
    have h3 (k0 k1 : Fin n) :
        (∑ I3 : Fin (2 * t + 3) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 I3))) =
          ∑ k2 : Fin n, ∑ I2 : Fin (2 * t + 2) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I2))) := by
      simpa using (sum_cons_index (k := 2 * t + 2) (n := n)
        (fun I3 : Fin (2 * t + 3) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 I3))))
    have h4 (k0 k1 k2 : Fin n) :
        (∑ I2 : Fin (2 * t + 2) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I2)))) =
          ∑ i : Fin n, ∑ I1 : Fin (2 * t + 1) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons i I1)))) := by
      simpa using (sum_cons_index (k := 2 * t + 1) (n := n)
        (fun I2 : Fin (2 * t + 2) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 I2)))))
    have h5 (k0 k1 k2 i : Fin n) :
        (∑ I1 : Fin (2 * t + 1) → Fin n,
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons i I1))))) =
          ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2
              (Fin.cons i (Fin.cons j U))))) := by
      simpa using (sum_cons_index (k := 2 * t) (n := n)
        (fun I1 : Fin (2 * t + 1) → Fin n =>
          B (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons i I1))))))
    unfold hsNormSqBarycenter
    rw [h1]
    simp_rw [h2, h3, h4, h5]
    rfl
  change (∑ K : Fin 3 → Fin n, F K) = _
  rw [hK1]
  simp_rw [hK2, hK3]
  simp only [F]
  simp
  have horder :
      (∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
        ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (oddThreeSphereSliceMatrix
            f (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (default : Fin 0 → Fin n)))) U i j) ^ 2) =
        ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
          ∑ i : Fin n, ∑ j : Fin n, ∑ U : Fin (2 * t) → Fin n,
            (oddThreeSphereSliceMatrix
              f (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (default : Fin 0 → Fin n)))) U i j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k0 hk0
    apply Finset.sum_congr rfl
    intro k1 hk1
    apply Finset.sum_congr rfl
    intro k2 hk2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  rw [horder]
  have hpath (k0 k1 k2 i j : Fin n) (U : Fin (2 * t) → Fin n) :
        oddThreeSpherePath
          (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (default : Fin 0 → Fin n)))) i j U =
        Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (Fin.cons i (Fin.cons j U)))) := by
    have hK2 :
        (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (default : Fin 0 → Fin n))) :
          Fin 3 → Fin n) 2 = k2 := by
      have hidx : (2 : Fin 3) = Fin.succ (Fin.succ (0 : Fin 1)) := by
        apply Fin.ext
        rfl
      rw [hidx]
      rfl
    simp [oddThreeSpherePath, hK2]
  simp only [oddThreeSphereSliceMatrix]
  simp_rw [hpath]
  exact hnormal.symm

lemma oddThreeSphereSym_mass_le {n t : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        (oddThreeSphereSymSliceMatrix f K U i j) ^ 2 ≤
      hsNormSqBarycenter (2 * t + 5) f := by
  classical
  rw [← oddThreeSphereSlice_mass_eq f]
  have hpoint : ∀ (K : Fin 3 → Fin n) (U : Fin (2 * t) → Fin n)
      (i j : Fin n),
      (oddThreeSphereSymSliceMatrix f K U i j) ^ 2 ≤
        ((oddThreeSphereSliceMatrix f K U i j) ^ 2 +
          (oddThreeSphereSliceMatrix f K U j i) ^ 2) / 2 := by
    intro K U i j
    dsimp [oddThreeSphereSymSliceMatrix]
    nlinarith [sq_nonneg (oddThreeSphereSliceMatrix f K U i j -
      oddThreeSphereSliceMatrix f K U j i)]
  have hhalf : ∀ (K : Fin 3 → Fin n) (U : Fin (2 * t) → Fin n),
      (∑ i : Fin n, ∑ j : Fin n,
        ((oddThreeSphereSliceMatrix f K U i j) ^ 2 +
          (oddThreeSphereSliceMatrix f K U j i) ^ 2) / 2) =
      ∑ i : Fin n, ∑ j : Fin n, (oddThreeSphereSliceMatrix f K U i j) ^ 2 := by
    intro K U
    have hsw :
        (∑ i : Fin n, ∑ j : Fin n,
          (oddThreeSphereSliceMatrix f K U j i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (oddThreeSphereSliceMatrix f K U i j) ^ 2 := by
      rw [Finset.sum_comm]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          ((oddThreeSphereSliceMatrix f K U i j) ^ 2 +
            (oddThreeSphereSliceMatrix f K U j i) ^ 2) / 2) =
          ((∑ i : Fin n, ∑ j : Fin n,
              (oddThreeSphereSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n,
              (oddThreeSphereSliceMatrix f K U j i) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (oddThreeSphereSliceMatrix f K U i j) ^ 2 := by
        rw [hsw]
        ring
  refine Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun U _ => ?_
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        (oddThreeSphereSymSliceMatrix f K U i j) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((oddThreeSphereSliceMatrix f K U i j) ^ 2 +
            (oddThreeSphereSliceMatrix f K U j i) ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact hpoint K U i j
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (oddThreeSphereSliceMatrix f K U i j) ^ 2 := hhalf K U

/-- The slot map sending slot `p` to `0` and the other slots to `1, …, K` in order. -/
def oddThreeSphereFrontTransportSlot {K : ℕ} (p : Fin (K + 1)) : Fin (K + 1) → Fin (K + 1) :=
  p.insertNth 0 (fun j : Fin K => j.succ)

lemma oddThreeSphereFrontTransportSlot_same {K : ℕ} (p : Fin (K + 1)) :
    oddThreeSphereFrontTransportSlot p p = 0 := by
  simp [oddThreeSphereFrontTransportSlot]

lemma oddThreeSphereFrontTransportSlot_succAbove {K : ℕ} (p : Fin (K + 1)) (j : Fin K) :
    oddThreeSphereFrontTransportSlot p (p.succAbove j) = j.succ := by
  simp [oddThreeSphereFrontTransportSlot]

/-- The inverse of `oddThreeSphereFrontTransportSlot p`: `0 ↦ p`, `j + 1 ↦ p.succAbove j`. -/
def oddThreeSphereFrontTransportSlotInv {K : ℕ} (p : Fin (K + 1)) :
    Fin (K + 1) → Fin (K + 1) :=
  Fin.cases p (fun j : Fin K => p.succAbove j)

lemma oddThreeSphereFrontTransportSlot_leftInverse {K : ℕ} (p : Fin (K + 1)) :
    Function.LeftInverse (oddThreeSphereFrontTransportSlotInv p)
      (oddThreeSphereFrontTransportSlot p) := by
  intro x
  refine Fin.succAboveCases (α := fun x : Fin (K + 1) =>
    oddThreeSphereFrontTransportSlotInv p (oddThreeSphereFrontTransportSlot p x) = x) p ?_ ?_ x
  · rw [oddThreeSphereFrontTransportSlot_same]
    simp [oddThreeSphereFrontTransportSlotInv]
  · intro j
    rw [oddThreeSphereFrontTransportSlot_succAbove]
    simp [oddThreeSphereFrontTransportSlotInv]

lemma oddThreeSphereFrontTransportSlot_injective {K : ℕ} (p : Fin (K + 1)) :
    Function.Injective (oddThreeSphereFrontTransportSlot p) :=
  (oddThreeSphereFrontTransportSlot_leftInverse p).injective

/-- `oddThreeSphereFrontTransportSlot p` as a permutation of `Fin (K + 1)`. -/
def oddThreeSphereFrontTransportSlotEquiv {K : ℕ} (p : Fin (K + 1)) :
    Equiv.Perm (Fin (K + 1)) :=
  Equiv.ofBijective (oddThreeSphereFrontTransportSlot p)
    (Finite.injective_iff_bijective.1 (oddThreeSphereFrontTransportSlot_injective p))

lemma oddThreeSphereInsertNth_eq_cons_comp_frontTransportSlot {n K : ℕ}
    (p : Fin (K + 1)) (i : Fin n) (R : Fin K → Fin n) :
    p.insertNth i R = Fin.cons i R ∘ oddThreeSphereFrontTransportSlot p := by
  apply (Fin.insertNth_eq_iff).2
  constructor
  · rw [Function.comp_apply, oddThreeSphereFrontTransportSlot_same]
    simp
  · funext j
    change R j = (Fin.cons i R ∘ oddThreeSphereFrontTransportSlot p) (p.succAbove j)
    rw [Function.comp_apply, oddThreeSphereFrontTransportSlot_succAbove]
    simp

lemma oddThreeSphereBarycenter_insertNth_eq_cons {n K : ℕ} (f : (Fin n → ℝ) → ℝ)
    (p : Fin (K + 1)) (i : Fin n) (R : Fin K → Fin n) :
    barycenter (K + 1) f (p.insertNth i R) =
      barycenter (K + 1) f (Fin.cons i R) := by
  rw [oddThreeSphereInsertNth_eq_cons_comp_frontTransportSlot p i R]
  simpa [oddThreeSphereFrontTransportSlotEquiv] using
    barycenter_comp_perm (oddThreeSphereFrontTransportSlotEquiv p) f (Fin.cons i R)

lemma oddThreeSphereBarycenter_cons_eq_snoc {n K : ℕ} (f : (Fin n → ℝ) → ℝ)
    (i : Fin n) (R : Fin K → Fin n) :
    barycenter (K + 1) f (Fin.cons i R) =
      barycenter (K + 1) f (Fin.snoc R i) := by
  rw [← oddThreeSphereBarycenter_insertNth_eq_cons f (Fin.last K) i R]
  congr 1
  exact Fin.insertNth_last' i R

lemma oddThreeSphere_sum_snoc_index {M : Type*} [AddCommMonoid M] {n K : ℕ}
    (F : (Fin (K + 1) → Fin n) → M) :
    ∑ I : Fin (K + 1) → Fin n, F I =
      ∑ i : Fin n, ∑ U : Fin K → Fin n, F (Fin.snoc U i) := by
  have h := sum_insertNth_index (Fin.last K) F
  simpa [Fin.insertNth_last'] using h

lemma oddThreeSphereSlice_trace_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (K : Fin 3 → Fin n)
    (U : Fin (2 * t) → Fin n) :
    ∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i =
      -(2 * (t : ℝ) + 3) *
        barycenter (2 * t + 3) f
          (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2)) := by
  have hdiag : ∀ i : Fin n,
      oddThreeSphereSymSliceMatrix f K U i i =
        barycenter (2 * t + 5) f (oddThreeSpherePath K i i U) := by
    intro i
    dsimp [oddThreeSphereSymSliceMatrix, oddThreeSphereSliceMatrix]
    ring
  have hrot (i : Fin n) :
      barycenter (2 * t + 5) f (oddThreeSpherePath K i i U) =
        barycenter (2 * t + 5) f
          (Fin.cons i (Fin.cons i
            (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2)))) := by
    have hmove (a : Fin n) (R : Fin (2 * t + 4) → Fin n) :
        barycenter (2 * t + 5) f (Fin.cons a R) =
          barycenter (2 * t + 5) f (Fin.snoc R a) := by
      simpa [Nat.add_assoc] using
        (oddThreeSphereBarycenter_cons_eq_snoc (K := 2 * t + 4) f a R)
    dsimp [oddThreeSpherePath]
    rw [hmove (K 0)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 1)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rw [hmove (K 2)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    congr 1
    rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons,
      ← Fin.cons_snoc_eq_snoc_cons]
  simp_rw [hdiag, hrot]
  have htrace :=
    sum_barycenter_cons_diag_eq_neg_mul (k := 2 * t + 3) hn hf hhom
      (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2))
  rw [htrace]
  push_cast
  ring

lemma oddThreeSphereTrace_mass_eq {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2 =
      (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f := by
  have htailmass :
      (∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (barycenter (2 * t + 3) f
          (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2))) ^ 2) =
        hsNormSqBarycenter (2 * t + 3) f := by
    let B : (Fin (2 * t + 3) → Fin n) → ℝ := fun I =>
      (barycenter (2 * t + 3) f I) ^ 2
    have h1 :
        (∑ I : Fin (2 * t + 3) → Fin n, B I) =
          ∑ k2 : Fin n, ∑ I2 : Fin (2 * t + 2) → Fin n,
            B (Fin.snoc I2 k2) := by
      simpa using (oddThreeSphere_sum_snoc_index (K := 2 * t + 2) (n := n) B)
    have h2 (k2 : Fin n) :
        (∑ I2 : Fin (2 * t + 2) → Fin n, B (Fin.snoc I2 k2)) =
          ∑ k1 : Fin n, ∑ I1 : Fin (2 * t + 1) → Fin n,
            B (Fin.snoc (Fin.snoc I1 k1) k2) := by
      simpa using (oddThreeSphere_sum_snoc_index (K := 2 * t + 1) (n := n)
        (fun I2 : Fin (2 * t + 2) → Fin n => B (Fin.snoc I2 k2)))
    have h3 (k2 k1 : Fin n) :
        (∑ I1 : Fin (2 * t + 1) → Fin n,
          B (Fin.snoc (Fin.snoc I1 k1) k2)) =
          ∑ k0 : Fin n, ∑ U : Fin (2 * t) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) := by
      simpa using (oddThreeSphere_sum_snoc_index (K := 2 * t) (n := n)
        (fun I1 : Fin (2 * t + 1) → Fin n =>
          B (Fin.snoc (Fin.snoc I1 k1) k2)))
    let T : (Fin 3 → Fin n) → ℝ := fun K =>
      ∑ U : Fin (2 * t) → Fin n,
        B (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2))
    have hK1 :
        (∑ K : Fin 3 → Fin n, T K) =
          ∑ k0 : Fin n, ∑ K2 : Fin 2 → Fin n, T (Fin.cons k0 K2) := by
      simpa using (sum_cons_index (k := 2) (n := n) T)
    have hK2 (k0 : Fin n) :
        (∑ K2 : Fin 2 → Fin n, T (Fin.cons k0 K2)) =
          ∑ k1 : Fin n, ∑ K1 : Fin 1 → Fin n,
            T (Fin.cons k0 (Fin.cons k1 K1)) := by
      simpa using (sum_cons_index (k := 1) (n := n)
        (fun K2 : Fin 2 → Fin n => T (Fin.cons k0 K2)))
    have hK3 (k0 k1 : Fin n) :
        (∑ K1 : Fin 1 → Fin n, T (Fin.cons k0 (Fin.cons k1 K1))) =
          ∑ k2 : Fin n, ∑ K0 : Fin 0 → Fin n,
            T (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 K0))) := by
      simpa using (sum_cons_index (k := 0) (n := n)
        (fun K1 : Fin 1 → Fin n => T (Fin.cons k0 (Fin.cons k1 K1))))
    have hKpath (k0 k1 k2 : Fin n) (U : Fin (2 * t) → Fin n) :
        let K' : Fin 3 → Fin n :=
          Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (default : Fin 0 → Fin n)))
        let V1 : Fin (2 * t + 1) → Fin n := Fin.snoc U (K' 0)
        let V2 : Fin (2 * t + 2) → Fin n := Fin.snoc V1 (K' 1)
        let V3 : Fin (2 * t + 3) → Fin n := Fin.snoc V2 (K' 2)
        V3 =
          Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2 := by
      dsimp
      have hK2 :
          (Fin.cons k0 (Fin.cons k1 (Fin.cons k2 (default : Fin 0 → Fin n))) :
            Fin 3 → Fin n) 2 = k2 := by
        have hidx : (2 : Fin 3) = Fin.succ (Fin.succ (0 : Fin 1)) := by
          apply Fin.ext
          rfl
        rw [hidx]
        rfl
      simp [hK2]
    have hKtail :
        (∑ K : Fin 3 → Fin n, T K) =
          ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) := by
      rw [hK1]
      simp_rw [hK2, hK3]
      simp
      apply Finset.sum_congr rfl
      intro k0 hk0
      apply Finset.sum_congr rfl
      intro k1 hk1
      apply Finset.sum_congr rfl
      intro k2 hk2
      apply Finset.sum_congr rfl
      intro U hU
      rw [hKpath]
    have horder :
        (∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
          ∑ U : Fin (2 * t) → Fin n,
            B (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2)) =
          ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) := by
      calc
        (∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2)) =
            ∑ k1 : Fin n, ∑ k2 : Fin n, ∑ k0 : Fin n,
              ∑ U : Fin (2 * t) → Fin n,
                B (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) := by
          rw [Finset.sum_comm]
        _ = ∑ k1 : Fin n, ∑ k0 : Fin n, ∑ k2 : Fin n,
              ∑ U : Fin (2 * t) → Fin n,
                B (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) := by
          apply Finset.sum_congr rfl
          intro k1 hk1
          rw [Finset.sum_comm]
        _ = ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
              ∑ U : Fin (2 * t) → Fin n,
                B (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) := by
          rw [Finset.sum_comm]
    calc
      (∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          B (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2))) =
          ∑ k0 : Fin n, ∑ k1 : Fin n, ∑ k2 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) := by
        exact hKtail
      _ = ∑ k2 : Fin n, ∑ k1 : Fin n, ∑ k0 : Fin n,
            ∑ U : Fin (2 * t) → Fin n,
              B (Fin.snoc (Fin.snoc (Fin.snoc U k0) k1) k2) := horder.symm
      _ = hsNormSqBarycenter (2 * t + 3) f := by
        unfold hsNormSqBarycenter
        rw [h1]
        simp_rw [h2, h3]
  calc
    (∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2) =
        ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (-(2 * (t : ℝ) + 3) *
            barycenter (2 * t + 3) f
              (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2))) ^ 2 := by
      apply Finset.sum_congr rfl
      intro K hK
      apply Finset.sum_congr rfl
      intro U hU
      rw [oddThreeSphereSlice_trace_eq hn f hf hhom K U]
    _ = (2 * (t : ℝ) + 3) ^ 2 *
          ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (barycenter (2 * t + 3) f
              (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2))) ^ 2 := by
      simp only [mul_pow, neg_sq]
      calc
        (∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (2 * (t : ℝ) + 3) ^ 2 *
              (barycenter (2 * t + 3) f
                (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2))) ^ 2) =
            ∑ K : Fin 3 → Fin n, (2 * (t : ℝ) + 3) ^ 2 *
              ∑ U : Fin (2 * t) → Fin n,
                (barycenter (2 * t + 3) f
                  (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2))) ^ 2 := by
          apply Finset.sum_congr rfl
          intro K hK
          rw [Finset.mul_sum]
        _ = (2 * (t : ℝ) + 3) ^ 2 *
              ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
                (barycenter (2 * t + 3) f
                  (Fin.snoc (Fin.snoc (Fin.snoc U (K 0)) (K 1)) (K 2))) ^ 2 := by
          rw [Finset.mul_sum]
    _ = (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f := by
      rw [htailmass]

lemma oddThreeSphere_integrable_sq_matrix_quadratic_general {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      (∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2) (sphereLaw n) := by
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      (∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2) := by
    fun_prop
  refine integrable_of_ae_bound
    (C := (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) ^ 2) hmeas ?_
  filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
  have hterm (i j : Fin n) : ‖M i j * θ i * θ j‖ ≤ ‖M i j‖ := by
    rw [norm_mul, norm_mul]
    calc
      ‖M i j‖ * ‖θ i‖ * ‖θ j‖ ≤ ‖M i j‖ * 1 * ‖θ j‖ := by
        gcongr
        simpa [Real.norm_eq_abs] using hθ i
      _ ≤ ‖M i j‖ * 1 * 1 := by
        gcongr
        simpa [Real.norm_eq_abs] using hθ j
      _ = ‖M i j‖ := by ring
  have hnorm :
      ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ≤
        ∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖ := by
    calc
      ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ≤
          ∑ i : Fin n, ‖∑ j : Fin n, M i j * θ i * θ j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖ := by
        gcongr with i hi
        exact norm_sum_le _ _
  calc
    ‖(∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2‖ =
        ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ^ 2 := by
      rw [norm_pow]
    _ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖) ^ 2 := by
      gcongr
    _ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) ^ 2 := by
      gcongr with i hi j hj
      exact hterm i j

set_option maxHeartbeats 4000000 in
lemma oddThreeSphere_integral_oddThreeAggregate_sq_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ, ∑ K : Fin 3 → Fin n,
        (oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 5) f +
            (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f)) := by
  classical
  let c : ℝ := (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3
  let a : ℝ := ((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
    normalEvenHermiteCoeff (t + 1)
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        oddThreeSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 3 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          oddThreeSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact oddThreeSphere_integrable_sq_matrix_quadratic_general hn
      (oddThreeSphereSymSliceMatrix f K U)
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
      (fun θ : Fin n → ℝ => ∑ K : Fin 3 → Fin n,
        (oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (oddThreeSphereAggregate_sq_le f θ hθ K))
  have hleft : Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 3 → Fin n,
        (oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
    have hmeas : Measurable (fun θ : Fin n → ℝ =>
        ∑ K : Fin 3 → Fin n,
          (oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
            (projPerpMatrix θ) K) ^ 2) := by
      have heven (I : Fin (2 * (t + 1)) → Fin n) :
          Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
            evenPairProductOfProjTwo pm I) := by
        unfold evenPairProductOfProjTwo evenPairProductOfProj
        apply Finset.measurable_prod
        intro q hq
        exact measurable_const.sub (measurable_matrix_entry _ _)
      have hagg (K : Fin 3 → Fin n) :
          Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
            oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f) pm K) := by
        unfold oddThreePathAggregate
        apply Finset.measurable_sum
        intro I hI
        apply Finset.measurable_sum
        intro p hp
        apply Finset.measurable_sum
        intro q hq
        apply Finset.measurable_sum
        intro r hr
        have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
            if oddThreePathIndex I p q r = K then (1 : ℝ) else 0) := measurable_const
        exact ((measurable_const.mul measurable_const).mul
          (heven (oddThreeResidualIndex I p q r))).mul hind
      apply Finset.measurable_sum
      intro K hK
      exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
    apply hscaled.mono' hmeas.aestronglyMeasurable
    filter_upwards [hpoint] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hθ
  have hquad_eq (K : Fin 3 → Fin n) (U : Fin (2 * t) → Fin n) :
      ∫ θ : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n,
            oddThreeSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
          ∂(sphereLaw n) =
        c * (2 * (∑ i : Fin n, ∑ j : Fin n,
            (oddThreeSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2) := by
    dsimp [c]
    exact integral_sq_quadraticForm_sphereLaw hn
      (oddThreeSphereSymSliceMatrix f K U)
      (oddThreeSphereSymSliceMatrix_isSymm f K U) r
  have hswapint :
      ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) =
        ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          c * (2 * (∑ i : Fin n, ∑ j : Fin n,
              (oddThreeSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2) := by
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
  have hfactor (H : (Fin 3 → Fin n) → (Fin (2 * t) → Fin n) → ℝ) :
      (∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
        c * ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
    calc
      (∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n, c * H K U) =
          ∑ K : Fin 3 → Fin n, c * ∑ U : Fin (2 * t) → Fin n, H K U := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.mul_sum]
      _ = c * ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n, H K U := by
        rw [Finset.mul_sum]
  have hfactor2 :
      (∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (oddThreeSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2)) =
        2 * ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (oddThreeSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2 := by
    calc
      (∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
          (2 * (∑ i : Fin n, ∑ j : Fin n,
              (oddThreeSphereSymSliceMatrix f K U i j) ^ 2) +
            (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2)) =
          ∑ K : Fin 3 → Fin n,
            (2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (oddThreeSphereSymSliceMatrix f K U i j) ^ 2 +
              ∑ U : Fin (2 * t) → Fin n,
                (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ K : Fin 3 → Fin n,
            2 * ∑ U : Fin (2 * t) → Fin n, ∑ i : Fin n, ∑ j : Fin n,
                (oddThreeSphereSymSliceMatrix f K U i j) ^ 2) +
          ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = 2 * ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              (oddThreeSphereSymSliceMatrix f K U i j) ^ 2 +
          ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2 := by
        rw [← Finset.mul_sum]
  have hmass :
      (∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
        (2 * (∑ i : Fin n, ∑ j : Fin n,
            (oddThreeSphereSymSliceMatrix f K U i j) ^ 2) +
          (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2)) ≤
        2 * hsNormSqBarycenter (2 * t + 5) f +
          (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f := by
    rw [hfactor2, oddThreeSphereTrace_mass_eq hn f hf hhom]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (oddThreeSphereSym_mass_le f) (by norm_num))
      (le_refl _)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    ∫ θ : Fin n → ℝ, ∑ K : Fin 3 → Fin n,
        (oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ) K) ^ 2 ∂(sphereLaw n) ≤
      ∫ θ : Fin n → ℝ, a ^ 2 * g θ ∂(sphereLaw n) :=
        integral_mono_ae hleft hscaled hpoint
    _ = a ^ 2 * ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_const_mul]
    _ = a ^ 2 * (c *
          ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
            (2 * (∑ i : Fin n, ∑ j : Fin n,
                (oddThreeSphereSymSliceMatrix f K U i j) ^ 2) +
              (∑ i : Fin n, oddThreeSphereSymSliceMatrix f K U i i) ^ 2)) := by
      rw [hswapint, hfactor]
    _ ≤ a ^ 2 * (c *
          (2 * hsNormSqBarycenter (2 * t + 5) f +
            (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
      exact mul_le_mul_of_nonneg_left hmass hc0
    _ = ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) *
        ((((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
            normalEvenHermiteCoeff (t + 1)) ^ 2 *
          (2 * hsNormSqBarycenter (2 * t + 5) f +
            (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f)) := by
      dsimp [a, c]
      ring

lemma oddThreeSphere_integrable_aggregate_sum {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 3 → Fin n,
        (oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ) K) ^ 2) (sphereLaw n) := by
  classical
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 3 → Fin n, ∑ U : Fin (2 * t) → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        oddThreeSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2
  have hquad (K : Fin 3 → Fin n) (U : Fin (2 * t) → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          oddThreeSphereSymSliceMatrix f K U i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    exact oddThreeSphere_integrable_sq_matrix_quadratic_general hn
      (oddThreeSphereSymSliceMatrix f K U)
  have hgsum : Integrable g (sphereLaw n) := by
    dsimp [g]
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro K hK
    apply MeasureTheory.integrable_finsetSum (s := Finset.univ)
    intro U hU
    exact hquad K U
  let a : ℝ := ((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
    normalEvenHermiteCoeff (t + 1)
  have hscaled : Integrable (fun θ : Fin n → ℝ => a ^ 2 * g θ)
      (sphereLaw n) := hgsum.const_mul (a ^ 2)
  have hpoint :
      (fun θ : Fin n → ℝ => ∑ K : Fin 3 → Fin n,
        (oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ) K) ^ 2) ≤ᵐ[sphereLaw n]
      (fun θ => a ^ 2 * g θ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun K _ => by
      simpa [a] using
        (oddThreeSphereAggregate_sq_le f θ hθ K))
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      ∑ K : Fin 3 → Fin n,
        (oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ) K) ^ 2) := by
    have heven (I : Fin (2 * (t + 1)) → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          evenPairProductOfProjTwo pm I) := by
      unfold evenPairProductOfProjTwo evenPairProductOfProj
      apply Finset.measurable_prod
      intro q hq
      exact measurable_const.sub (measurable_matrix_entry _ _)
    have hagg (K : Fin 3 → Fin n) :
        Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
          oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f) pm K) := by
      unfold oddThreePathAggregate
      apply Finset.measurable_sum
      intro I hI
      apply Finset.measurable_sum
      intro p hp
      apply Finset.measurable_sum
      intro q hq
      apply Finset.measurable_sum
      intro r hr
      have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          if oddThreePathIndex I p q r = K then (1 : ℝ) else 0) := measurable_const
      exact ((measurable_const.mul measurable_const).mul
        (heven (oddThreeResidualIndex I p q r))).mul hind
    apply Finset.measurable_sum
    intro K hK
    exact ((hagg K).comp measurable_projPerpMatrix).pow_const 2
  apply hscaled.mono' hmeas.aestronglyMeasurable
  filter_upwards [hpoint] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hθ

set_option maxHeartbeats 3000000 in
/-- For `0`-homogeneous `f`, the sphere integral of the level-three projection form for source
degree `2t + 5` is at most an explicit multiple of the fourth sphere moment `𝔼[θ_r⁴]` times
`2 ‖b_{2t+5}(f)‖²_HS + (2t + 3)² ‖b_{2t+3}(f)‖²_HS`. -/
lemma lintegral_oddThreeProjectionForm_general_sphere_le {n t : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (oddThreeProjectionForm (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial (2 * t + 5) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 5) f +
                (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f)))) := by
  classical
  let c : ℝ := (Nat.factorial 3 : ℝ)⁻¹ *
    (Nat.factorial (2 * t + 5) : ℝ)⁻¹ ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 3 → Fin n,
      (oddThreePathAggregate (s := t + 1) (barycenter (2 * t + 5) f)
        (projPerpMatrix θ) K) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    exact oddThreeSphere_integrable_aggregate_sum hn f
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ => ENNReal.ofReal
        (oddThreeProjectionForm (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ))) ≤ᵐ[sphereLaw n]
      (fun θ => ENNReal.ofReal (c * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    exact oddThreeProjectionForm_projPerp_le_aggregate (s := t + 1)
      (barycenter (2 * t + 5) f) θ hθ
  calc
    ∫⁻ θ, ENNReal.ofReal
        (oddThreeProjectionForm (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          ((((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
              normalEvenHermiteCoeff (t + 1)) ^ 2 *
            (2 * hsNormSqBarycenter (2 * t + 5) f +
              (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f)))) := by
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [c]; positivity)
      exact oddThreeSphere_integral_oddThreeAggregate_sq_le hn f hf hhom r
    _ = ENNReal.ofReal
        ((Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial (2 * t + 5) : ℝ)⁻¹ ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            ((((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
                normalEvenHermiteCoeff (t + 1)) ^ 2 *
              (2 * hsNormSqBarycenter (2 * t + 5) f +
                (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f)))) := rfl

/-- The constant of the level-three bound for source degree `2t + 5`:
`(1/3!) (1/(2t+5)!)² ((2t+5)(2t+4)(2t+3) c_{t+1})² (2 (2t+5)! + (2t+3)² (2t+3)!)`, with
`c_{t+1} = normalEvenHermiteCoeff (t + 1)`. -/
def oddThreeLowerConst (t : ℕ) : ℝ :=
  (Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial (2 * t + 5) : ℝ)⁻¹ ^ 2 *
    ((((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
        normalEvenHermiteCoeff (t + 1)) ^ 2 *
      (2 * (Nat.factorial (2 * t + 5) : ℝ) +
        (2 * (t : ℝ) + 3) ^ 2 * (Nat.factorial (2 * t + 3) : ℝ)))

lemma oddThreeSphere_hsNormSqBarycenter_le_factorial {n k : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n)) :
    hsNormSqBarycenter k f ≤ (Nat.factorial k : ℝ) * ‖hf.toLp f‖ ^ 2 := by
  rw [hsNormSqBarycenter_eq_factorial_mul_levelProj k f hf]
  exact mul_le_mul_of_nonneg_left
    (norm_sq_levelProjL2_le_norm_sq (n := n) (k := k) (hf.toLp f))
    (by positivity)

set_option maxHeartbeats 1000000 in
/-- TR20-093 §6, source degree `2t + 5`, target level three: under a uniform hyperplane frame
law and for `0`-homogeneous `f ∈ L²(γ_n)`, the expected value of `‖((f^{=2t+5})|_V)^{=3}‖²` is
at most `oddThreeLowerConst t / (n (n + 2)) · ‖f‖²`. -/
theorem lintegral_levelProjL2_three_odd_frame_le_general {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (t : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 3
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * t + 5) f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (oddThreeLowerConst t /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have heq : ∫⁻ A, ENNReal.ofReal
      (‖levelProjL2 (n := m) 3
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * t + 5) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (oddThreeProjectionForm (s := t + 1) (barycenter (2 * t + 5) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
    have hdegree : 2 * t + 5 = 2 * (t + 1) + 3 := by omega
    cases hdegree
    exact lintegral_levelProjL2_three_odd_frame_eq_sphere hmn ν hν f (t + 1)
  rw [heq]
  refine (lintegral_oddThreeProjectionForm_general_sphere_le hn f hf hhom
    ⟨0, hn⟩).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [integral_pow_four_sphereLaw hn ⟨0, hn⟩]
  set N : ℝ := ‖hf.toLp f‖ ^ 2 with hN
  set D : ℝ := (n : ℝ) * ((n : ℝ) + 2) with hD
  have hDpos : 0 < D := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hD]
    positivity
  have hA := oddThreeSphere_hsNormSqBarycenter_le_factorial
    (k := 2 * t + 5) f hf
  have hB := oddThreeSphere_hsNormSqBarycenter_le_factorial
    (k := 2 * t + 3) f hf
  have hstep :
      2 * hsNormSqBarycenter (2 * t + 5) f +
          (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f ≤
        (2 * (Nat.factorial (2 * t + 5) : ℝ) +
          (2 * (t : ℝ) + 3) ^ 2 * (Nat.factorial (2 * t + 3) : ℝ)) * N := by
    have hq : (0 : ℝ) ≤ (2 * (t : ℝ) + 3) ^ 2 := sq_nonneg _
    calc
      2 * hsNormSqBarycenter (2 * t + 5) f +
          (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f ≤
          2 * ((Nat.factorial (2 * t + 5) : ℝ) * N) +
            (2 * (t : ℝ) + 3) ^ 2 * ((Nat.factorial (2 * t + 3) : ℝ) * N) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left hB hq)
      _ = (2 * (Nat.factorial (2 * t + 5) : ℝ) +
          (2 * (t : ℝ) + 3) ^ 2 * (Nat.factorial (2 * t + 3) : ℝ)) * N := by
        ring
  set c2 : ℝ :=
    (((2 * t + 5) * (2 * t + 4) * (2 * t + 3) : ℝ) *
      normalEvenHermiteCoeff (t + 1)) ^ 2 with hc2
  have hc2pos : 0 ≤ c2 := by rw [hc2]; positivity
  have hcpos : (0 : ℝ) ≤
      (Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial (2 * t + 5) : ℝ)⁻¹ ^ 2 := by
    positivity
  have hK : (0 : ℝ) ≤ (2 * (t : ℝ) + 3) ^ 2 := sq_nonneg _
  have hthree : (3 / D) / 3 = D⁻¹ := by
    field_simp
  rw [hthree]
  have hfinal :
      ((Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial (2 * t + 5) : ℝ)⁻¹ ^ 2) *
          (D⁻¹ * (c2 *
            (2 * hsNormSqBarycenter (2 * t + 5) f +
              (2 * (t : ℝ) + 3) ^ 2 * hsNormSqBarycenter (2 * t + 3) f))) ≤
        ((Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial (2 * t + 5) : ℝ)⁻¹ ^ 2) *
          (D⁻¹ * (c2 *
            ((2 * (Nat.factorial (2 * t + 5) : ℝ) +
              (2 * (t : ℝ) + 3) ^ 2 * (Nat.factorial (2 * t + 3) : ℝ)) * N))) := by
    have hDinv : (0 : ℝ) ≤ D⁻¹ := le_of_lt (inv_pos.2 hDpos)
    refine mul_le_mul_of_nonneg_left ?_ hcpos
    refine mul_le_mul_of_nonneg_left ?_ hDinv
    exact mul_le_mul_of_nonneg_left hstep hc2pos
  refine hfinal.trans (le_of_eq ?_)
  rw [oddThreeLowerConst, hc2]
  field_simp [hDpos.ne']



end
end UniqueGames.EldanMoshkovitz
