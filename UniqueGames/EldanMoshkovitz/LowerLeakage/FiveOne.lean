import UniqueGames.EldanMoshkovitz.LowerLeakage.General
import UniqueGames.EldanMoshkovitz.Sphere.Moments

/-!
# Source degree five, target level one

Part of the lower-leakage estimate in the proof of Theorem 6.1 of Eldan–Moshkovitz (ECCC
TR20-093, §6).  For source degree five, this file computes the level-one coefficients of the
restriction `(f^{=5})|_V` to a hyperplane `V = θ^⊥`, transports their squared norm from the
uniform frame law to the sphere (`lintegral_levelProjL2_one_five_frame_eq_sphere`), and bounds
the sphere integral with fourth moments.  The result, `lintegral_levelProjL2_one_five_frame_le`,
bounds the frame average of `‖((f^{=5})|_V)^{=1}‖²` by `7350 ‖f‖₂² / (1600 n (n+2))` for
`0`-homogeneous `f`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The degree-five coefficient tensor with the index `i` inserted into each of the five slots in
turn and summed, `∑_p b (p.insertNth i R)`.  This is the contraction that appears in the
level-one coefficients of `(f^{=5})|_V`. -/

def fiveOneCoeff {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (i : Fin n) (R : Fin 4 → Fin n) : ℝ :=
  ∑ p : Fin 5, b (p.insertNth i R)

/-- The vector `i ↦ ∑_R fiveOneCoeff b i R · ∏_j θ_{R_j}`, a quartic form in `θ` for each
`i`. -/
def fiveOneLowerVector {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ R : Fin 4 → Fin n,
    fiveOneCoeff b i R * ∏ j : Fin 4, θ (R j)

/-- The index `(i, j, k, l) : Fin 4 → Fin n`. -/
def fiveOneFourIndex {n : ℕ} (i j k l : Fin n) : Fin 4 → Fin n :=
  fun r => if r = 0 then i else if r = 1 then j else if r = 2 then k else l

/-- The bijection `Fin n × Fin n × Fin n × Fin n → (Fin 4 → Fin n)` given by
`fiveOneFourIndex`. -/
def fiveOneFourToIndex {n : ℕ} :
    (Fin n × Fin n × Fin n × Fin n) → (Fin 4 → Fin n) :=
  fun t => fiveOneFourIndex t.1 t.2.1 t.2.2.1 t.2.2.2

lemma fiveOneFourToIndex_bijective {n : ℕ} :
    Function.Bijective (@fiveOneFourToIndex n) := by
  constructor
  · rintro ⟨i, j, k, l⟩ ⟨i', j', k', l'⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [fiveOneFourToIndex, fiveOneFourIndex] at h0 h1 h2 h3
    simp [h0, h1, h2, h3]
  · intro I
    refine ⟨(I 0, I 1, I 2, I 3), ?_⟩
    funext r
    fin_cases r <;> simp [fiveOneFourToIndex, fiveOneFourIndex]

/-- For fixed `i, u, v`, the matrix `(k, l) ↦ fiveOneCoeff b i (u, v, k, l)`; the quartic form
`fiveOneLowerVector b θ i` is `∑_{u,v} θ_u θ_v · θᵀ M_{iuv} θ`. -/
def fiveOneSliceMatrix {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (i u v : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => fiveOneCoeff b i (fiveOneFourIndex u v k l)

lemma fiveOneVector_eq_quartic {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    fiveOneLowerVector b θ i =
      ∑ u : Fin n, ∑ v : Fin n, θ u * θ v *
        (∑ k : Fin n, ∑ l : Fin n,
          fiveOneSliceMatrix b i u v k l * θ k * θ l) := by
  classical
  unfold fiveOneLowerVector fiveOneSliceMatrix
  have h := Fintype.sum_bijective (@fiveOneFourToIndex n)
    fiveOneFourToIndex_bijective
    (fun t : Fin n × Fin n × Fin n × Fin n =>
      fiveOneCoeff b i (fiveOneFourToIndex t) *
        (θ ((fiveOneFourToIndex t) 0) * θ ((fiveOneFourToIndex t) 1) *
          θ ((fiveOneFourToIndex t) 2) * θ ((fiveOneFourToIndex t) 3)))
    (fun R : Fin 4 → Fin n =>
      fiveOneCoeff b i R * ∏ j : Fin 4, θ (R j))
    (fun t => by
      congr 1
      rw [Fin.prod_univ_four])
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type] at h
  simpa [fiveOneFourToIndex, fiveOneFourIndex, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm] using h.symm

/-- The symmetric part of `fiveOneSliceMatrix b i u v`. -/
def fiveOneSymSliceMatrix {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (i u v : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l =>
    (fiveOneSliceMatrix b i u v k l + fiveOneSliceMatrix b i u v l k) / 2

lemma fiveOneSymSliceMatrix_isSymm {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (i u v : Fin n) :
    (fiveOneSymSliceMatrix b i u v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro k l
  dsimp [fiveOneSymSliceMatrix]
  ring

lemma fiveOne_quadratic_sym {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (θ : Fin n → ℝ) (i u v : Fin n) :
    (∑ k : Fin n, ∑ l : Fin n,
      fiveOneSliceMatrix b i u v k l * θ k * θ l) =
      ∑ k : Fin n, ∑ l : Fin n,
        fiveOneSymSliceMatrix b i u v k l * θ k * θ l := by
  classical
  let S : Matrix (Fin n) (Fin n) ℝ := fiveOneSliceMatrix b i u v
  have hswap :
      (∑ k : Fin n, ∑ l : Fin n, S l k * θ k * θ l) =
        ∑ k : Fin n, ∑ l : Fin n, S k l * θ l * θ k := by
    rw [Finset.sum_comm]
  have hcomm :
      (∑ k : Fin n, ∑ l : Fin n, S k l * θ l * θ k) =
        ∑ k : Fin n, ∑ l : Fin n, S k l * θ k * θ l := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have hswap' :
      (∑ k : Fin n, ∑ l : Fin n, S l k * θ k * θ l) =
        ∑ k : Fin n, ∑ l : Fin n, S k l * θ k * θ l :=
    hswap.trans hcomm
  unfold fiveOneSymSliceMatrix
  calc
    (∑ k : Fin n, ∑ l : Fin n,
        fiveOneSliceMatrix b i u v k l * θ k * θ l) =
        ((∑ k : Fin n, ∑ l : Fin n,
          S k l * θ k * θ l) +
          (∑ k : Fin n, ∑ l : Fin n,
            S l k * θ k * θ l)) / 2 := by
              rw [hswap']
              ring
    _ = ∑ k : Fin n, ∑ l : Fin n,
          ((fiveOneSliceMatrix b i u v k l +
            fiveOneSliceMatrix b i u v l k) / 2) * θ k * θ l := by
              dsimp [S]
              simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
                Finset.sum_mul]
              ring_nf

lemma fiveOneVector_eq_sym_quartic {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    fiveOneLowerVector b θ i =
      ∑ u : Fin n, ∑ v : Fin n, θ u * θ v *
        (∑ k : Fin n, ∑ l : Fin n,
          fiveOneSymSliceMatrix b i u v k l * θ k * θ l) := by
  rw [fiveOneVector_eq_quartic]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [fiveOne_quadratic_sym]

lemma fiveOneVector_sq_le {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) (i : Fin n) :
    (fiveOneLowerVector b θ i) ^ 2 ≤
      ∑ u : Fin n, ∑ v : Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
          fiveOneSymSliceMatrix b i u v k l * θ k * θ l) ^ 2 := by
  classical
  rw [fiveOneVector_eq_sym_quartic]
  let Q : Fin n → Fin n → ℝ := fun u v =>
    ∑ k : Fin n, ∑ l : Fin n,
      fiveOneSymSliceMatrix b i u v k l * θ k * θ l
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n × Fin n))
    (fun p : Fin n × Fin n => θ p.1 * θ p.2)
    (fun p : Fin n × Fin n => Q p.1 p.2)
  rw [Fintype.sum_prod_type] at hcs
  simp only [Fintype.sum_prod_type] at hcs
  have hweight :
      (∑ u : Fin n, ∑ v : Fin n, (θ u * θ v) ^ 2) = 1 := by
    calc
      (∑ u : Fin n, ∑ v : Fin n, (θ u * θ v) ^ 2) =
          (∑ u : Fin n, θ u ^ 2) * (∑ v : Fin n, θ v ^ 2) := by
            rw [Finset.sum_mul_sum]
            simp_rw [mul_pow]
      _ = 1 := by
        have hnorm : ∑ u : Fin n, θ u ^ 2 = 1 := by
          simpa [dotProduct, pow_two] using hθ
        rw [hnorm]
        norm_num
  rw [hweight] at hcs
  simpa [Q, mul_assoc] using hcs

lemma integrable_sq_matrix_quadratic_general {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun θ : Fin n → ℝ =>
      (∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2)
      (sphereLaw n) := by
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      (∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2) := by
    fun_prop
  refine integrable_of_ae_bound
    (C := (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) ^ 2) hmeas ?_
  filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
  have hterm (i j : Fin n) :
      ‖M i j * θ i * θ j‖ ≤ ‖M i j‖ := by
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

lemma integral_fiveOne_quadratic {n : ℕ} (hn : 0 < n)
    (b : (Fin 5 → Fin n) → ℝ) (i u v r : Fin n) :
    ∫ θ : Fin n → ℝ,
        (∑ k : Fin n, ∑ l : Fin n,
          fiveOneSymSliceMatrix b i u v k l * θ k * θ l) ^ 2
        ∂(sphereLaw n) =
      (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * (∑ k : Fin n, ∑ l : Fin n,
          (fiveOneSymSliceMatrix b i u v k l) ^ 2) +
          (∑ k : Fin n,
            fiveOneSymSliceMatrix b i u v k k) ^ 2) := by
  let M : Matrix (Fin n) (Fin n) ℝ := fiveOneSymSliceMatrix b i u v
  have hM : M.IsSymm := by
    exact fiveOneSymSliceMatrix_isSymm b i u v
  have hform :
      (fun θ : Fin n → ℝ =>
        (∑ k : Fin n, ∑ l : Fin n,
          fiveOneSymSliceMatrix b i u v k l * θ k * θ l) ^ 2) =
      (fun θ : Fin n → ℝ =>
        (∑ k : Fin n, ∑ l : Fin n, M k l * θ k * θ l) ^ 2) := by
    funext θ
    rfl
  rw [hform, integral_sq_quadraticForm_sphereLaw hn M hM r]

lemma sum_fiveOne_four_sq_insert {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (p : Fin 5) (i : Fin n) :
    ∑ u : Fin n, ∑ v : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2 =
      ∑ R : Fin 4 → Fin n, (b (p.insertNth i R)) ^ 2 := by
  have h := Fintype.sum_bijective (@fiveOneFourToIndex n)
    fiveOneFourToIndex_bijective
    (fun t : Fin n × Fin n × Fin n × Fin n =>
      (b (p.insertNth i (fiveOneFourToIndex t))) ^ 2)
    (fun R : Fin 4 → Fin n => (b (p.insertNth i R)) ^ 2)
    (fun t => rfl)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type] at h
  simpa [fiveOneFourToIndex, fiveOneFourIndex] using h

lemma sum_fiveOne_insert_sq {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (p : Fin 5) :
    ∑ i : Fin n, ∑ R : Fin 4 → Fin n,
        (b (p.insertNth i R)) ^ 2 =
      ∑ I : Fin 5 → Fin n, (b I) ^ 2 := by
  exact (sum_insertNth_index p (fun I : Fin 5 → Fin n => (b I) ^ 2)).symm

lemma fiveOneSlice_frobenius_le {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) :
    ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
      ∑ k : Fin n, ∑ l : Fin n,
        (fiveOneSymSliceMatrix b i u v k l) ^ 2 ≤
      25 * ∑ I : Fin 5 → Fin n, (b I) ^ 2 := by
  have hpoint (i : Fin n) (R : Fin 4 → Fin n) :
      (fiveOneCoeff b i R) ^ 2 ≤
        5 * ∑ p : Fin 5, (b (p.insertNth i R)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin 5))
      (fun _ : Fin 5 => (1 : ℝ))
      (fun p : Fin 5 => b (p.insertNth i R))
    simpa [fiveOneCoeff] using hcs
  have hsum_raw :
      ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        ∑ k : Fin n, ∑ l : Fin n,
          (fiveOneSliceMatrix b i u v k l) ^ 2 ≤
        25 * ∑ I : Fin 5 → Fin n, (b I) ^ 2 := by
    have hraw_le0 :
        ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ k : Fin n, ∑ l : Fin n,
            (fiveOneSliceMatrix b i u v k l) ^ 2 ≤
          ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
            ∑ k : Fin n, ∑ l : Fin n,
              5 * ∑ p : Fin 5,
                (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro l hl
      simpa [fiveOneSliceMatrix] using
        hpoint i (fiveOneFourIndex u v k l)
    have hraw_le :
        ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ k : Fin n, ∑ l : Fin n,
            (fiveOneSliceMatrix b i u v k l) ^ 2 ≤
          5 * (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
            ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin 5,
              (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2) := by
      simpa [Finset.mul_sum] using hraw_le0
    have horder :
        (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin 5,
            (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2) =
        ∑ p : Fin 5, ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ k : Fin n, ∑ l : Fin n,
            (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2 := by
      calc
        (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
            ∑ k : Fin n, ∑ l : Fin n, ∑ p : Fin 5,
              (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2) =
            ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
              ∑ k : Fin n, ∑ p : Fin 5, ∑ l : Fin n,
                (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2 := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  apply Finset.sum_congr rfl
                  intro u hu
                  apply Finset.sum_congr rfl
                  intro v hv
                  apply Finset.sum_congr rfl
                  intro k hk
                  rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
              ∑ p : Fin 5, ∑ k : Fin n, ∑ l : Fin n,
                (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2 := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  apply Finset.sum_congr rfl
                  intro u hu
                  apply Finset.sum_congr rfl
                  intro v hv
                  rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ u : Fin n, ∑ p : Fin 5, ∑ v : Fin n,
              ∑ k : Fin n, ∑ l : Fin n,
                (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2 := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  apply Finset.sum_congr rfl
                  intro u hu
                  rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ p : Fin 5, ∑ u : Fin n, ∑ v : Fin n,
              ∑ k : Fin n, ∑ l : Fin n,
                (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2 := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [Finset.sum_comm]
        _ = ∑ p : Fin 5, ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
              ∑ k : Fin n, ∑ l : Fin n,
                (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2 := by
                  rw [Finset.sum_comm]
    calc
      _ ≤ 5 * (∑ p : Fin 5, ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ k : Fin n, ∑ l : Fin n,
            (b (p.insertNth i (fiveOneFourIndex u v k l))) ^ 2) := by
              simpa [horder] using hraw_le
      _ = 5 * (∑ p : Fin 5, ∑ i : Fin n, ∑ R : Fin 4 → Fin n,
          (b (p.insertNth i R)) ^ 2) := by
              apply congrArg (fun z : ℝ => 5 * z)
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro i hi
              exact sum_fiveOne_four_sq_insert b p i
      _ = 5 * (∑ p : Fin 5, ∑ I : Fin 5 → Fin n, (b I) ^ 2) := by
              apply congrArg (fun z : ℝ => 5 * z)
              apply Finset.sum_congr rfl
              intro p hp
              rw [sum_fiveOne_insert_sq b p]
      _ = 25 * ∑ I : Fin 5 → Fin n, (b I) ^ 2 := by
              have hcard :
                  (∑ p : Fin 5, ∑ I : Fin 5 → Fin n, (b I) ^ 2) =
                    5 * ∑ I : Fin 5 → Fin n, (b I) ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]
              rw [hcard]
              ring
  have hpoint_sym (i u v k l : Fin n) :
      (fiveOneSymSliceMatrix b i u v k l) ^ 2 ≤
        ((fiveOneSliceMatrix b i u v k l) ^ 2 +
          (fiveOneSliceMatrix b i u v l k) ^ 2) / 2 := by
    dsimp [fiveOneSymSliceMatrix]
    nlinarith [sq_nonneg
      (fiveOneSliceMatrix b i u v k l -
        fiveOneSliceMatrix b i u v l k)]
  have hone (i u v : Fin n) :
      ∑ k : Fin n, ∑ l : Fin n,
        ((fiveOneSliceMatrix b i u v k l) ^ 2 +
          (fiveOneSliceMatrix b i u v l k) ^ 2) / 2 =
        ∑ k : Fin n, ∑ l : Fin n,
          (fiveOneSliceMatrix b i u v k l) ^ 2 := by
    calc
      (∑ k : Fin n, ∑ l : Fin n,
          ((fiveOneSliceMatrix b i u v k l) ^ 2 +
            (fiveOneSliceMatrix b i u v l k) ^ 2) / 2) =
          ((∑ k : Fin n, ∑ l : Fin n,
              (fiveOneSliceMatrix b i u v k l) ^ 2) +
              (∑ k : Fin n, ∑ l : Fin n,
                (fiveOneSliceMatrix b i u v l k) ^ 2)) / 2 := by
                simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib,
                  Finset.sum_mul]
      _ = ∑ k : Fin n, ∑ l : Fin n,
          (fiveOneSliceMatrix b i u v k l) ^ 2 := by
            have hswap :
                (∑ k : Fin n, ∑ l : Fin n,
                  (fiveOneSliceMatrix b i u v l k) ^ 2) =
                ∑ k : Fin n, ∑ l : Fin n,
                  (fiveOneSliceMatrix b i u v k l) ^ 2 := by
              rw [Finset.sum_comm]
            rw [hswap]
            ring
  have hsym_le :
      ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        ∑ k : Fin n, ∑ l : Fin n,
          (fiveOneSymSliceMatrix b i u v k l) ^ 2 ≤
        ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ k : Fin n, ∑ l : Fin n,
            (fiveOneSliceMatrix b i u v k l) ^ 2 := by
    calc
      _ ≤ ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ k : Fin n, ∑ l : Fin n,
            ((fiveOneSliceMatrix b i u v k l) ^ 2 +
              (fiveOneSliceMatrix b i u v l k) ^ 2) / 2 := by
            apply Finset.sum_le_sum
            intro i hi
            apply Finset.sum_le_sum
            intro u hu
            apply Finset.sum_le_sum
            intro v hv
            apply Finset.sum_le_sum
            intro k hk
            apply Finset.sum_le_sum
            intro l hl
            exact hpoint_sym i u v k l
      _ = ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ k : Fin n, ∑ l : Fin n,
            (fiveOneSliceMatrix b i u v k l) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro u hu
            apply Finset.sum_congr rfl
            intro v hv
            exact hone i u v
  exact hsym_le.trans hsum_raw

/-- The slot map `Fin 5 → Fin 5` sending slot `p` to `0` and the other four slots to
`1, …, 4` in order; it relates `p.insertNth i R` to the standard source index. -/
def fiveOneTransportSlot (p : Fin 5) : Fin 5 → Fin 5 :=
  p.insertNth 0 (fun j : Fin 4 => Fin.succ j)

lemma fiveOneTransportSlot_injective (p : Fin 5) :
    Function.Injective (fiveOneTransportSlot p) := by
  fin_cases p <;> decide

/-- `fiveOneTransportSlot p` as a permutation of `Fin 5`. -/
noncomputable def fiveOneTransportSlotEquiv
    (p : Fin 5) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (fiveOneTransportSlot p)
    (Finite.injective_iff_bijective.1 (fiveOneTransportSlot_injective p))

lemma fiveOneInserted_diag_eq_source {n : ℕ}
    (p : Fin 5) (i u v k : Fin n) :
    p.insertNth i (fiveOneFourIndex u v k k) =
      sourceFiveIndex i u v k k ∘ fiveOneTransportSlot p := by
  apply (Fin.insertNth_eq_iff).2
  constructor
  · simp [fiveOneTransportSlot, sourceFiveIndex, Function.comp_apply]
  · funext j
    change fiveOneFourIndex u v k k j =
      sourceFiveIndex i u v k k
        (fiveOneTransportSlot p (p.succAbove j))
    rw [show fiveOneTransportSlot p (p.succAbove j) = Fin.succ j by
      simp [fiveOneTransportSlot]]
    fin_cases j <;> simp [fiveOneFourIndex, sourceFiveIndex]

lemma fiveOneCoeff_diag_sum {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (i u v : Fin n) :
    ∑ k : Fin n,
        fiveOneCoeff (barycenter 5 f) i (fiveOneFourIndex u v k k) =
      -15 * barycenter 3 f (sourceTripleIndex i u v) := by
  classical
  unfold fiveOneCoeff
  calc
    ∑ k : Fin n, ∑ p : Fin 5,
        barycenter 5 f (p.insertNth i (fiveOneFourIndex u v k k)) =
      ∑ p : Fin 5, ∑ k : Fin n,
        barycenter 5 f (p.insertNth i (fiveOneFourIndex u v k k)) := by
          rw [Finset.sum_comm]
    _ = ∑ p : Fin 5, ∑ k : Fin n,
        barycenter 5 f (sourceFiveIndex i u v k k) := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro k hk
          rw [fiveOneInserted_diag_eq_source]
          simpa [fiveOneTransportSlotEquiv] using
            (barycenter_comp_perm (fiveOneTransportSlotEquiv p) f
              (sourceFiveIndex i u v k k))
    _ = ∑ p : Fin 5, -3 * barycenter 3 f (sourceTripleIndex i u v) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact sum_barycenter_five_diag_source hn f hf hhom i u v
    _ = -15 * barycenter 3 f (sourceTripleIndex i u v) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

lemma fiveOneLowerRow_reindex {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin 5 → Fin n) → ℝ) (θ : Fin n → ℝ) (a : Fin m) :
    ∑ I : Fin 5 → Fin n, b I *
        (∑ p : Fin 5, A a (I p) *
          ∏ j : Fin 4, θ ((Fin.removeNth p I) j)) =
      ∑ i : Fin n, A a i * fiveOneLowerVector b θ i := by
  classical
  unfold fiveOneLowerVector fiveOneCoeff
  calc
    ∑ I : Fin 5 → Fin n, b I *
          (∑ p : Fin 5, A a (I p) *
            ∏ j : Fin 4, θ ((Fin.removeNth p I) j)) =
        ∑ I : Fin 5 → Fin n, ∑ p : Fin 5,
          b I * (A a (I p) *
            ∏ j : Fin 4, θ ((Fin.removeNth p I) j)) := by
              simp_rw [Finset.mul_sum]
    _ = ∑ p : Fin 5, ∑ I : Fin 5 → Fin n,
          b I * (A a (I p) *
            ∏ j : Fin 4, θ ((Fin.removeNth p I) j)) := by
              rw [Finset.sum_comm]
    _ = ∑ p : Fin 5, ∑ i : Fin n, ∑ R : Fin 4 → Fin n,
          b (p.insertNth i R) * (A a i * ∏ j : Fin 4, θ (R j)) := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [sum_insertNth_index p]
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro R hR
              simp only [Fin.insertNth_apply_same]
              rw [Fin.removeNth_insertNth]
    _ = ∑ i : Fin n, ∑ R : Fin 4 → Fin n, ∑ p : Fin 5,
          A a i * (b (p.insertNth i R) * ∏ j : Fin 4, θ (R j)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro R hR
              apply Finset.sum_congr rfl
              intro p hp
              ring
    _ = ∑ i : Fin n, ∑ R : Fin 4 → Fin n,
          A a i * ((∑ p : Fin 5, b (p.insertNth i R)) *
            ∏ j : Fin 4, θ (R j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro R hR
              calc
                ∑ p : Fin 5, A a i *
                    (b (p.insertNth i R) * ∏ j : Fin 4, θ (R j)) =
                    A a i * (∑ p : Fin 5,
                      b (p.insertNth i R) * ∏ j : Fin 4, θ (R j)) := by
                        rw [Finset.mul_sum]
                _ = A a i * ((∑ p : Fin 5, b (p.insertNth i R)) *
                    ∏ j : Fin 4, θ (R j)) := by
                        rw [Finset.sum_mul]
    _ = ∑ i : Fin n, A a i *
          (∑ R : Fin 4 → Fin n,
            (∑ p : Fin 5, b (p.insertNth i R)) *
              ∏ j : Fin 4, θ (R j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mul_sum]

lemma fiveOneLowerRow_square_projection {m n : ℕ}
    (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (b : (Fin 5 → Fin n) → ℝ) :
    ∑ a : Fin m,
      (∑ I : Fin 5 → Fin n, b I *
        (∑ p : Fin 5, A a (I p) *
          ∏ j : Fin 4, θ ((Fin.removeNth p I) j))) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        fiveOneLowerVector b θ i * fiveOneLowerVector b θ j *
          projPerpMatrix θ i j := by
  have hrow (a : Fin m) :
      ∑ I : Fin 5 → Fin n, b I *
          (∑ p : Fin 5, A a (I p) *
            ∏ j : Fin 4, θ ((Fin.removeNth p I) j)) =
        ∑ i : Fin n, A a i * fiveOneLowerVector b θ i :=
    fiveOneLowerRow_reindex A b θ a
  simp_rw [hrow]
  rw [sum_rows_sq_eq_projection]
  rw [transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ]

lemma fiveOneTrace_sq_eq {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        (∑ k : Fin n,
          fiveOneSymSliceMatrix (barycenter 5 f) i u v k k) ^ 2 =
      225 * hsNormSqBarycenter 3 f := by
  have hdiag (i u v : Fin n) :
      ∑ k : Fin n,
          fiveOneSymSliceMatrix (barycenter 5 f) i u v k k =
        -15 * barycenter 3 f (sourceTripleIndex i u v) := by
    calc
      ∑ k : Fin n,
          fiveOneSymSliceMatrix (barycenter 5 f) i u v k k =
          ∑ k : Fin n,
            fiveOneCoeff (barycenter 5 f) i
              (fiveOneFourIndex u v k k) := by
                apply Finset.sum_congr rfl
                intro k hk
                dsimp [fiveOneSymSliceMatrix, fiveOneSliceMatrix]
                ring
      _ = -15 * barycenter 3 f (sourceTripleIndex i u v) :=
        fiveOneCoeff_diag_sum hn f hf hhom i u v
  calc
    (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        (∑ k : Fin n,
          fiveOneSymSliceMatrix (barycenter 5 f) i u v k k) ^ 2) =
        ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          (-15 * barycenter 3 f (sourceTripleIndex i u v)) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro u hu
            apply Finset.sum_congr rfl
            intro v hv
            rw [hdiag]
    _ = 225 * (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        (barycenter 3 f (sourceTripleIndex i u v)) ^ 2) := by
          simp only [mul_pow]
          norm_num [Finset.mul_sum]
    _ = 225 * hsNormSqBarycenter 3 f := by
          have hsource :
              (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
                (barycenter 3 f (sourceTripleIndex i u v)) ^ 2) =
              ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
                (barycenter 3 f (sliceIndex i u v)) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro u hu
            apply Finset.sum_congr rfl
            intro v hv
            congr 2
          rw [hsource]
          simpa [hsNormSqBarycenter] using
            congrArg (fun z : ℝ => 225 * z)
              (sum_sq_barycenter_sliceIndex f)

set_option maxHeartbeats 3000000 in
lemma integral_fiveOne_vector_sq_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ : Fin n → ℝ, ∑ i : Fin n,
        (fiveOneLowerVector (barycenter 5 f) θ i) ^ 2
        ∂(sphereLaw n) ≤
      (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f) := by
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
      (∑ k : Fin n, ∑ l : Fin n,
        fiveOneSymSliceMatrix (barycenter 5 f) i u v k l *
          θ k * θ l) ^ 2
  have hsq (i u v : Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ k : Fin n, ∑ l : Fin n,
          fiveOneSymSliceMatrix (barycenter 5 f) i u v k l *
            θ k * θ l) ^ 2) (sphereLaw n) := by
    let M : Matrix (Fin n) (Fin n) ℝ :=
      fiveOneSymSliceMatrix (barycenter 5 f) i u v
    have hform :
        (fun θ : Fin n → ℝ =>
          (∑ k : Fin n, ∑ l : Fin n,
            fiveOneSymSliceMatrix (barycenter 5 f) i u v k l *
              θ k * θ l) ^ 2) =
        (fun θ : Fin n → ℝ =>
          (∑ k : Fin n, ∑ l : Fin n, M k l * θ k * θ l) ^ 2) := by
      funext θ
      rfl
    rw [hform]
    exact integrable_sq_matrix_quadratic_general hn M
  have hq (i : Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        ∑ u : Fin n, ∑ v : Fin n,
          (∑ k : Fin n, ∑ l : Fin n,
            fiveOneSymSliceMatrix (barycenter 5 f) i u v k l *
              θ k * θ l) ^ 2) (sphereLaw n) := by
    apply integrable_finsetSum Finset.univ
    intro u hu
    apply integrable_finsetSum Finset.univ
    intro v hv
    exact hsq i u v
  have hvi (i : Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (fiveOneLowerVector (barycenter 5 f) θ i) ^ 2)
        (sphereLaw n) := by
    have hmeas : AEStronglyMeasurable
        (fun θ : Fin n → ℝ =>
          (fiveOneLowerVector (barycenter 5 f) θ i) ^ 2)
        (sphereLaw n) := by
      have hmeas' : Measurable (fun θ : Fin n → ℝ =>
          (fiveOneLowerVector (barycenter 5 f) θ i) ^ 2) := by
        dsimp [fiveOneLowerVector, fiveOneCoeff]
        fun_prop
      exact hmeas'.aestronglyMeasurable
    apply (hq i).mono' hmeas
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact fiveOneVector_sq_le (barycenter 5 f) θ hθ i
    · positivity
  have hleft : Integrable (fun θ : Fin n → ℝ =>
      ∑ i : Fin n, (fiveOneLowerVector (barycenter 5 f) θ i) ^ 2)
      (sphereLaw n) := by
    apply integrable_finsetSum Finset.univ
    intro i hi
    exact hvi i
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    apply integrable_finsetSum Finset.univ
    intro i hi
    exact hq i
  have hpoint :
      (fun θ : Fin n → ℝ =>
        ∑ i : Fin n, (fiveOneLowerVector (barycenter 5 f) θ i) ^ 2) ≤ᵐ[
          sphereLaw n] g := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    dsimp [g]
    apply Finset.sum_le_sum
    intro i hi
    exact fiveOneVector_sq_le (barycenter 5 f) θ hθ i
  have hfactor (c : ℝ) (H : Fin n → Fin n → Fin n → ℝ) :
      (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n, c * H i u v) =
        c * (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n, H i u v) := by
    calc
      (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n, c * H i u v) =
          ∑ i : Fin n, ∑ u : Fin n, c * (∑ v : Fin n, H i u v) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro u hu
            exact (Finset.mul_sum Finset.univ (fun v : Fin n => H i u v) c).symm
      _ = ∑ i : Fin n, c * (∑ u : Fin n, ∑ v : Fin n, H i u v) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (Finset.mul_sum Finset.univ
              (fun u : Fin n => ∑ v : Fin n, H i u v) c).symm
      _ = c * (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n, H i u v) := by
            exact (Finset.mul_sum Finset.univ
              (fun i : Fin n => ∑ u : Fin n, ∑ v : Fin n, H i u v) c).symm
  have hmass :
      ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        (2 * (∑ k : Fin n, ∑ l : Fin n,
          (fiveOneSymSliceMatrix (barycenter 5 f) i u v k l) ^ 2) +
          (∑ k : Fin n,
            fiveOneSymSliceMatrix (barycenter 5 f) i u v k k) ^ 2) ≤
      50 * ∑ I : Fin 5 → Fin n, (barycenter 5 f I) ^ 2 +
        225 * hsNormSqBarycenter 3 f := by
    have hF := fiveOneSlice_frobenius_le (barycenter 5 f)
    have hT := fiveOneTrace_sq_eq hn f hf hhom
    calc
      _ = 2 * (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ k : Fin n, ∑ l : Fin n,
            (fiveOneSymSliceMatrix (barycenter 5 f) i u v k l) ^ 2) +
          ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n,
            (∑ k : Fin n,
              fiveOneSymSliceMatrix (barycenter 5 f) i u v k k) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        rw [hfactor 2 (fun i u v => ∑ k : Fin n, ∑ l : Fin n,
          (fiveOneSymSliceMatrix (barycenter 5 f) i u v k l) ^ 2)]
      _ ≤ 2 * (25 * ∑ I : Fin 5 → Fin n, (barycenter 5 f I) ^ 2) +
          225 * hsNormSqBarycenter 3 f := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hF (by norm_num))
          (le_of_eq hT)
      _ = 50 * ∑ I : Fin 5 → Fin n, (barycenter 5 f I) ^ 2 +
          225 * hsNormSqBarycenter 3 f := by ring
      _ = 50 * hsNormSqBarycenter 5 f +
          225 * hsNormSqBarycenter 3 f := by
        simp [hsNormSqBarycenter]
  let c : ℝ := (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3
  let H : Fin n → Fin n → Fin n → ℝ := fun i u v =>
    2 * (∑ k : Fin n, ∑ l : Fin n,
      (fiveOneSymSliceMatrix (barycenter 5 f) i u v k l) ^ 2) +
      (∑ k : Fin n,
        fiveOneSymSliceMatrix (barycenter 5 f) i u v k k) ^ 2
  calc
    ∫ θ : Fin n → ℝ, ∑ i : Fin n,
        (fiveOneLowerVector (barycenter 5 f) θ i) ^ 2
        ∂(sphereLaw n) ≤ ∫ θ : Fin n → ℝ, g θ ∂(sphereLaw n) :=
      integral_mono_ae hleft hg hpoint
    _ = ∑ i : Fin n, ∫ θ : Fin n → ℝ,
        ∑ u : Fin n, ∑ v : Fin n,
          (∑ k : Fin n, ∑ l : Fin n,
            fiveOneSymSliceMatrix (barycenter 5 f) i u v k l *
              θ k * θ l) ^ 2 ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
        (hf := fun i hi => hq i)]
    _ = ∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n, c * H i u v := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
        (hf := fun u hu => by
          apply integrable_finsetSum Finset.univ
          intro v hv
          exact hsq i u v)]
      apply Finset.sum_congr rfl
      intro u hu
      rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
        (hf := fun v hv => hsq i u v)]
      apply Finset.sum_congr rfl
      intro v hv
      rw [integral_fiveOne_quadratic hn (barycenter 5 f) i u v r]
    _ = c * (∑ i : Fin n, ∑ u : Fin n, ∑ v : Fin n, H i u v) :=
      hfactor c H
    _ ≤ c * (50 * hsNormSqBarycenter 5 f +
        225 * hsNormSqBarycenter 3 f) := by
      have hc : 0 ≤ c := by
        dsimp [c]
        positivity
      exact mul_le_mul_of_nonneg_left hmass hc
    _ = (∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f) := by
      rfl

/-- `fiveOneLowerVector` with the products `∏_j θ_{R_j}` written through the matrix `pm`
(`evenPairProductOfProjTwo`); at `pm = projPerpMatrix θ` it is `fiveOneLowerVector b θ`. -/
def fiveOneProjectionVector {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ R : Fin 4 → Fin n,
    fiveOneCoeff b i R * evenPairProductOfProjTwo (s := 2) pm R

/-- `fiveOneProjectionVector` as a one-index tensor. -/
def fiveOneProjectionTensor {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 1 → Fin n) : ℝ :=
  fiveOneProjectionVector b pm (K 0)

/-- The squared norm of the level-one restricted coefficients for source degree five, as a
function of `pm = Aᵀ A`: `(c₂ / 5!)² ∑_K ((pm · v)_K)²` with `v = fiveOneProjectionTensor b pm`
and `c₂ = normalEvenHermiteCoeff 2`. -/
def fiveOneProjectionForm {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2) ^ 2 *
    ∑ K : Fin 1 → Fin n,
      (applyTensor pm (fiveOneProjectionTensor b pm) K) ^ 2

lemma fiveOneProjectionVector_projPerp {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    fiveOneProjectionVector b (projPerpMatrix θ) i =
      fiveOneLowerVector b θ i := by
  unfold fiveOneProjectionVector fiveOneLowerVector
  apply Finset.sum_congr rfl
  intro R hR
  rw [← prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := 2) θ R]

lemma fiveOneProjectionForm_projPerp {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) :
    fiveOneProjectionForm b (projPerpMatrix θ) =
      ((Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2) ^ 2 *
        ∑ i : Fin n, ∑ j : Fin n,
          fiveOneLowerVector b θ i * fiveOneLowerVector b θ j *
            projPerpMatrix θ i j := by
  classical
  unfold fiveOneProjectionForm
  have htensor :
      fiveOneProjectionTensor b (projPerpMatrix θ) =
        (fun K : Fin 1 → Fin n => fiveOneLowerVector b θ (K 0)) := by
    funext K
    exact fiveOneProjectionVector_projPerp b θ (K 0)
  rw [htensor]
  have hsym := transpose_projPerpMatrix θ
  have hpid := projPerpMatrix_mul_self hθ
  have happly := norm_sq_applyTensor_of_symmetric_idempotent
    (projPerpMatrix θ) hsym hpid
    (fun K : Fin 1 → Fin n => fiveOneLowerVector b θ (K 0))
  rw [happly]
  simp only [Fin.prod_univ_one]
  have hinner (i : Fin n) :
      (∑ I' : Fin 1 → Fin n,
        fiveOneLowerVector b θ (I' 0) *
          projPerpMatrix θ i (I' 0)) =
      ∑ j : Fin n, fiveOneLowerVector b θ j *
        projPerpMatrix θ i j := by
    have h := Fintype.sum_bijective (@oneIndex n) oneIndex_bijective
      (fun j : Fin n => fiveOneLowerVector b θ j *
        projPerpMatrix θ i j)
      (fun I' : Fin 1 → Fin n => fiveOneLowerVector b θ (I' 0) *
        projPerpMatrix θ i (I' 0))
      (fun j => by simp [oneIndex])
    exact h.symm
  have houter :
      (∑ I : Fin 1 → Fin n, ∑ I' : Fin 1 → Fin n,
        fiveOneLowerVector b θ (I 0) *
          fiveOneLowerVector b θ (I' 0) *
            projPerpMatrix θ (I 0) (I' 0)) =
      ∑ i : Fin n, ∑ j : Fin n,
        fiveOneLowerVector b θ i *
          fiveOneLowerVector b θ j * projPerpMatrix θ i j := by
    have h := Fintype.sum_bijective (@oneIndex n) oneIndex_bijective
      (fun i : Fin n => ∑ j : Fin n,
        fiveOneLowerVector b θ i *
          fiveOneLowerVector b θ j * projPerpMatrix θ i j)
      (fun I : Fin 1 → Fin n => ∑ I' : Fin 1 → Fin n,
        fiveOneLowerVector b θ (I 0) *
          fiveOneLowerVector b θ (I' 0) *
            projPerpMatrix θ (I 0) (I' 0))
      (fun i => by
        simp only [oneIndex]
        have hmul := congrArg
          (fun z : ℝ => fiveOneLowerVector b θ i * z)
          (hinner i).symm
        simpa [← Finset.mul_sum, mul_assoc] using hmul)
    exact h.symm
  rw [houter]

lemma measurable_fiveOneProjectionForm {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      fiveOneProjectionForm b pm) := by
  classical
  have heven (R : Fin 4 → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenPairProductOfProjTwo (s := 2) pm R) := by
    unfold evenPairProductOfProjTwo evenPairProductOfProj
    apply Finset.measurable_prod
    intro q hq
    exact measurable_const.sub (measurable_matrix_entry _ _)
  have hvec (i : Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        fiveOneProjectionVector b pm i) := by
    unfold fiveOneProjectionVector
    apply Finset.measurable_sum
    intro R hR
    exact measurable_const.mul (heven R)
  have happly (K : Fin 1 → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        applyTensor pm (fiveOneProjectionTensor b pm) K) := by
    unfold applyTensor
    apply Finset.measurable_sum
    intro I hI
    have hprod : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        ∏ j : Fin 1, pm (I j) (K j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact measurable_matrix_entry _ _
    exact (hvec (I 0)).mul hprod
  unfold fiveOneProjectionForm
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro K hK
  exact (happly K).pow_const 2

lemma fiveOneProjectionForm_projPerp_le {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) :
    fiveOneProjectionForm b (projPerpMatrix θ) ≤
      ((Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2) ^ 2 *
        ∑ i : Fin n, (fiveOneLowerVector b θ i) ^ 2 := by
  classical
  unfold fiveOneProjectionForm
  have htensor :
      fiveOneProjectionTensor b (projPerpMatrix θ) =
        (fun K : Fin 1 → Fin n => fiveOneLowerVector b θ (K 0)) := by
    funext K
    exact fiveOneProjectionVector_projPerp b θ (K 0)
  rw [htensor]
  have happly := sum_sq_applyTensor_le_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)
    (fun K : Fin 1 → Fin n => fiveOneLowerVector b θ (K 0))
  have hsum :
      (∑ K : Fin 1 → Fin n,
        (fiveOneLowerVector b θ (K 0)) ^ 2) =
      ∑ i : Fin n, (fiveOneLowerVector b θ i) ^ 2 := by
    have h := Fintype.sum_bijective (@oneIndex n) oneIndex_bijective
      (fun i : Fin n => (fiveOneLowerVector b θ i) ^ 2)
      (fun K : Fin 1 → Fin n =>
        (fiveOneLowerVector b θ (K 0)) ^ 2)
      (fun i => by simp [oneIndex])
    exact h.symm
  calc
    ((Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2) ^ 2 *
        ∑ K : Fin 1 → Fin n,
          (applyTensor (projPerpMatrix θ)
            (fun K : Fin 1 → Fin n =>
              fiveOneLowerVector b θ (K 0)) K) ^ 2 ≤
      ((Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2) ^ 2 *
        ∑ K : Fin 1 → Fin n,
          (fiveOneLowerVector b θ (K 0)) ^ 2 := by
            exact mul_le_mul_of_nonneg_left happly (sq_nonneg _)
    _ = ((Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2) ^ 2 *
        ∑ i : Fin n, (fiveOneLowerVector b θ i) ^ 2 := by
          rw [hsum]

lemma norm_sq_fiveOne_eq_projectionForm
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2 =
      fiveOneProjectionForm (barycenter 5 f) (A.transpose * A) := by
  classical
  have hfixed := norm_sq_levelProjL2_one_restrictPoly_levelTruncMv_five_of_normal
    hmn A hA hθ hAθ f
  have hrow (a : Fin m) :
      ∑ I : Fin 5 → Fin n, barycenter 5 f I *
          (∑ p : Fin 5, A a (I p) *
            ∏ j : Fin 4, θ ((Fin.removeNth p I) j)) =
        ∑ i : Fin n, A a i * fiveOneLowerVector (barycenter 5 f) θ i :=
    fiveOneLowerRow_reindex A (barycenter 5 f) θ a
  have hrow_sq :
      ∑ a : Fin m,
        (∑ I : Fin 5 → Fin n, barycenter 5 f I *
          (∑ p : Fin 5, A a (I p) *
            ∏ j : Fin 4, θ ((Fin.removeNth p I) j))) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        fiveOneLowerVector (barycenter 5 f) θ i *
          fiveOneLowerVector (barycenter 5 f) θ j * projPerpMatrix θ i j :=
    fiveOneLowerRow_square_projection hmn A hA hθ hAθ
      (barycenter 5 f)
  have hinner (a : Fin m) :
      ∑ I : Fin 5 → Fin n, barycenter 5 f I *
          (normalEvenHermiteCoeff 2 *
            ∑ p : Fin 5, A a (I p) *
              ∏ j : Fin 4, θ ((Fin.removeNth p I) j)) =
        normalEvenHermiteCoeff 2 *
          (∑ I : Fin 5 → Fin n, barycenter 5 f I *
            (∑ p : Fin 5, A a (I p) *
              ∏ j : Fin 4, θ ((Fin.removeNth p I) j))) := by
    calc
      _ = ∑ I : Fin 5 → Fin n,
          normalEvenHermiteCoeff 2 *
            (barycenter 5 f I *
              (∑ p : Fin 5, A a (I p) *
                ∏ j : Fin 4, θ ((Fin.removeNth p I) j))) := by
            apply Finset.sum_congr rfl
            intro I hI
            ring
      _ = _ := by rw [Finset.mul_sum]
  let c : ℝ := (Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2
  have hscale :
      ∑ a : Fin m,
        ((Nat.factorial 5 : ℝ)⁻¹ *
          ∑ I : Fin 5 → Fin n, barycenter 5 f I *
            (normalEvenHermiteCoeff 2 *
              ∑ p : Fin 5, A a (I p) *
                ∏ j : Fin 4, θ ((Fin.removeNth p I) j))) ^ 2 =
        c ^ 2 * ∑ a : Fin m,
          (∑ I : Fin 5 → Fin n, barycenter 5 f I *
            (∑ p : Fin 5, A a (I p) *
              ∏ j : Fin 4, θ ((Fin.removeNth p I) j))) ^ 2 := by
    calc
      _ = ∑ a : Fin m, (c *
          (∑ I : Fin 5 → Fin n, barycenter 5 f I *
            (∑ p : Fin 5, A a (I p) *
              ∏ j : Fin 4, θ ((Fin.removeNth p I) j)))) ^ 2 := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [hinner a]
            dsimp [c]
            ring
      _ = c ^ 2 * ∑ a : Fin m,
          (∑ I : Fin 5 → Fin n, barycenter 5 f I *
            (∑ p : Fin 5, A a (I p) *
              ∏ j : Fin 4, θ ((Fin.removeNth p I) j))) ^ 2 := by
            simp only [mul_pow]
            rw [← Finset.mul_sum]
  calc
    ‖levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2 =
      ∑ a : Fin m,
        ((Nat.factorial 5 : ℝ)⁻¹ *
          ∑ I : Fin 5 → Fin n, barycenter 5 f I *
            (normalEvenHermiteCoeff 2 *
              ∑ p : Fin 5, A a (I p) *
                ∏ j : Fin 4, θ ((Fin.removeNth p I) j))) ^ 2 := hfixed
    _ = c ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        fiveOneLowerVector (barycenter 5 f) θ i *
          fiveOneLowerVector (barycenter 5 f) θ j * projPerpMatrix θ i j := by
          rw [hscale, hrow_sq]
    _ = fiveOneProjectionForm (barycenter 5 f) (projPerpMatrix θ) := by
          rw [fiveOneProjectionForm_projPerp (barycenter 5 f) θ hθ]
    _ = fiveOneProjectionForm (barycenter 5 f) (A.transpose * A) := by
          rw [transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ]

/-- The expected value of `‖((f^{=5})|_V)^{=1}‖²` under a uniform hyperplane frame law equals
the sphere integral of `fiveOneProjectionForm (barycenter 5 f) (projPerpMatrix θ)`. -/
theorem lintegral_levelProjL2_one_five_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (fiveOneProjectionForm (barycenter 5 f) (projPerpMatrix θ))
        ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (fiveOneProjectionForm (barycenter 5 f) Pm)) :=
    (measurable_fiveOneProjectionForm (barycenter 5 f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 1
            (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2) =
        ENNReal.ofReal
          (fiveOneProjectionForm (barycenter 5 f) (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [norm_sq_fiveOne_eq_projectionForm hmn A hA hθ hAθ f]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (fiveOneProjectionForm (barycenter 5 f) (A.transpose * A)) ∂ν :=
      lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (fiveOneProjectionForm (barycenter 5 f) (projPerpMatrix θ))
        ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

lemma integrable_fiveOne_vector_sq {n : ℕ} (hn : 0 < n)
    (b : (Fin 5 → Fin n) → ℝ) (i : Fin n) :
    Integrable (fun θ : Fin n → ℝ =>
      (fiveOneLowerVector b θ i) ^ 2) (sphereLaw n) := by
  have hsq (u v : Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ k : Fin n, ∑ l : Fin n,
          fiveOneSymSliceMatrix b i u v k l * θ k * θ l) ^ 2)
        (sphereLaw n) := by
    let M : Matrix (Fin n) (Fin n) ℝ := fiveOneSymSliceMatrix b i u v
    have hform :
        (fun θ : Fin n → ℝ =>
          (∑ k : Fin n, ∑ l : Fin n,
            fiveOneSymSliceMatrix b i u v k l * θ k * θ l) ^ 2) =
        (fun θ : Fin n → ℝ =>
          (∑ k : Fin n, ∑ l : Fin n, M k l * θ k * θ l) ^ 2) := by
      funext θ
      rfl
    rw [hform]
    exact integrable_sq_matrix_quadratic_general hn M
  have hq : Integrable (fun θ : Fin n → ℝ =>
      ∑ u : Fin n, ∑ v : Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
          fiveOneSymSliceMatrix b i u v k l * θ k * θ l) ^ 2)
      (sphereLaw n) := by
    apply integrable_finsetSum Finset.univ
    intro u hu
    apply integrable_finsetSum Finset.univ
    intro v hv
    exact hsq u v
  have hmeas : AEStronglyMeasurable
      (fun θ : Fin n → ℝ => (fiveOneLowerVector b θ i) ^ 2)
      (sphereLaw n) := by
    have hmeas' : Measurable
        (fun θ : Fin n → ℝ => (fiveOneLowerVector b θ i) ^ 2) := by
      dsimp [fiveOneLowerVector, fiveOneCoeff]
      fun_prop
    exact hmeas'.aestronglyMeasurable
  apply hq.mono' hmeas
  filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact fiveOneVector_sq_le b θ hθ i
  · positivity

set_option maxHeartbeats 3000000 in
/-- For `0`-homogeneous `f`, the sphere integral of the degree-five, level-one projection form is
at most `(c₂ / 5!)² · (𝔼[θ_r⁴] / 3) · (50 ‖b₅(f)‖²_HS + 225 ‖b₃(f)‖²_HS)`. -/
theorem lintegral_fiveOneProjectionForm_sphere_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (fiveOneProjectionForm (barycenter 5 f) (projPerpMatrix θ))
      ∂(sphereLaw n) ≤
      ENNReal.ofReal
        (((Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2) ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            (50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f))) := by
  classical
  let c : ℝ := (Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ i : Fin n, (fiveOneLowerVector (barycenter 5 f) θ i) ^ 2
  have hgi (i : Fin n) : Integrable (fun θ : Fin n → ℝ =>
      (fiveOneLowerVector (barycenter 5 f) θ i) ^ 2)
      (sphereLaw n) :=
    integrable_fiveOne_vector_sq hn (barycenter 5 f) i
  have hg : Integrable g (sphereLaw n) := by
    dsimp [g]
    apply integrable_finsetSum Finset.univ
    intro i hi
    exact hgi i
  have hcg : Integrable (fun θ => c ^ 2 * g θ) (sphereLaw n) :=
    hg.const_mul (c ^ 2)
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c ^ 2 * g θ := by
    filter_upwards [] with θ
    dsimp [g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ => ENNReal.ofReal
        (fiveOneProjectionForm (barycenter 5 f) (projPerpMatrix θ))) ≤ᵐ[
          sphereLaw n]
      (fun θ => ENNReal.ofReal (c ^ 2 * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    exact fiveOneProjectionForm_projPerp_le (barycenter 5 f) θ hθ
  calc
    ∫⁻ θ, ENNReal.ofReal
        (fiveOneProjectionForm (barycenter 5 f) (projPerpMatrix θ))
        ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c ^ 2 * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c ^ 2 * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c ^ 2 * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c ^ 2 * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          (50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f))) := by
      apply ENNReal.ofReal_le_ofReal
      have hc : 0 ≤ c ^ 2 := sq_nonneg c
      exact mul_le_mul_of_nonneg_left
        (by simpa [g] using
          (integral_fiveOne_vector_sq_le hn f hf hhom r)) hc
    _ = ENNReal.ofReal
        (((Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2) ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            (50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f))) := by
      rfl

/-- `lintegral_fiveOneProjectionForm_sphere_le` with the constants evaluated: the bound is
`(50 ‖b₅(f)‖²_HS + 225 ‖b₃(f)‖²_HS) / (1600 n (n + 2))`. -/
theorem lintegral_fiveOneProjectionForm_sphere_le_numeric
    {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (fiveOneProjectionForm (barycenter 5 f) (projPerpMatrix θ))
      ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((1600 * (n : ℝ) * ((n : ℝ) + 2))⁻¹ *
          (50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f)) := by
  have h := lintegral_fiveOneProjectionForm_sphere_le hn f hf hhom r
  rw [integral_pow_four_sphereLaw hn r] at h
  have hnum :
      ((Nat.factorial 5 : ℝ)⁻¹ * normalEvenHermiteCoeff 2) ^ 2 *
          ((3 / ((n : ℝ) * ((n : ℝ) + 2))) / 3 *
            (50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f)) =
        (1600 * (n : ℝ) * ((n : ℝ) + 2))⁻¹ *
          (50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f) := by
    have hne : (1600 * (n : ℝ) * ((n : ℝ) + 2)) ≠ 0 := by
      positivity
    norm_num [normalEvenHermiteCoeff]
    field_simp
  rw [hnum] at h
  exact h
/-- TR20-093 §6, source degree five, target level one: under a uniform hyperplane frame law
and for `0`-homogeneous `f ∈ L²(γ_n)`, the expected value of `‖((f^{=5})|_V)^{=1}‖²` is at most
`7350 ‖f‖₂² / (1600 n (n + 2))`.

The proof combines `lintegral_levelProjL2_one_five_frame_eq_sphere` with
`lintegral_fiveOneProjectionForm_sphere_le_numeric`, and then bounds
`50 · ‖b₅(f)‖²_HS + 225 · ‖b₃(f)‖²_HS` by `7350 · ‖f‖₂²` by Parseval
(`hsNormSqBarycenter_eq_factorial_mul_levelProj` at `k = 5, 3`). -/
theorem lintegral_levelProjL2_one_five_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        ((1600 * (n : ℝ) * ((n : ℝ) + 2))⁻¹ *
          (7350 * ‖hf.toLp f‖ ^ 2)) := by
  have hn : 0 < n := by omega
  rw [lintegral_levelProjL2_one_five_frame_eq_sphere hmn ν hν f]
  have hs := lintegral_fiveOneProjectionForm_sphere_le_numeric
    hn f hf hhom ⟨0, hn⟩
  have h5 : hsNormSqBarycenter 5 f ≤ 120 * ‖hf.toLp f‖ ^ 2 := by
    rw [hsNormSqBarycenter_eq_factorial_mul_levelProj 5 f hf]
    have hproj := norm_sq_levelProjL2_le_norm_sq (n := n) (k := 5) (hf.toLp f)
    calc
      (Nat.factorial 5 : ℝ) *
          ‖levelProjL2 (n := n) 5 (hf.toLp f)‖ ^ 2 =
          120 * ‖levelProjL2 (n := n) 5 (hf.toLp f)‖ ^ 2 := by norm_num
      _ ≤ 120 * ‖hf.toLp f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hproj (by norm_num)
  have h3 : hsNormSqBarycenter 3 f ≤ 6 * ‖hf.toLp f‖ ^ 2 := by
    rw [hsNormSqBarycenter_eq_factorial_mul_levelProj 3 f hf]
    have hproj := norm_sq_levelProjL2_le_norm_sq (n := n) (k := 3) (hf.toLp f)
    calc
      (Nat.factorial 3 : ℝ) *
          ‖levelProjL2 (n := n) 3 (hf.toLp f)‖ ^ 2 =
          6 * ‖levelProjL2 (n := n) 3 (hf.toLp f)‖ ^ 2 := by norm_num
      _ ≤ 6 * ‖hf.toLp f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hproj (by norm_num)
  have hmass :
      50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f ≤
        7350 * ‖hf.toLp f‖ ^ 2 := by
    calc
      50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f ≤
          50 * (120 * ‖hf.toLp f‖ ^ 2) +
            225 * (6 * ‖hf.toLp f‖ ^ 2) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left h5 (by norm_num))
          (mul_le_mul_of_nonneg_left h3 (by norm_num))
      _ = 7350 * ‖hf.toLp f‖ ^ 2 := by ring_nf
  have hscaled :
      (1600 * (n : ℝ) * ((n : ℝ) + 2))⁻¹ *
          (50 * hsNormSqBarycenter 5 f + 225 * hsNormSqBarycenter 3 f) ≤
        (1600 * (n : ℝ) * ((n : ℝ) + 2))⁻¹ *
          (7350 * ‖hf.toLp f‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hmass (by positivity)
  exact hs.trans (ENNReal.ofReal_le_ofReal hscaled)


end
end UniqueGames.EldanMoshkovitz
