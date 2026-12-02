import UniqueGames.EldanMoshkovitz.OddSource.Seven

/-!
# Target level eight: the coefficient as a contraction

Eldan–Moshkovitz (ECCC TR20-093), §6, target level eight. Gaussian integration by parts with the
three-term Hermite recurrence removes one target slot at a time, so the Gaussian coefficient
`∫ H_I(A y) H_J(y)` of a restricted degree-`(k+8)` Hermite entry against a level-eight target entry
becomes an ordered contraction of the source index `I` with eight rows of `A`, followed by the
residual source integral (`targetEightContraction`). For a co-isometric frame with unit normal
`θ` and source degree `2s + 10`, the residual integral is evaluated on the normal
(`targetEightNormalContraction`). The last two lemmas express the squared level-eight projection
of the restricted truncation through these contractions.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The eight-slot target index `(a, b, c, d, e, g, h, i) : Fin 8 → Fin m`. -/
def targetEightIndex {m : ℕ} (a b c d e g h i : Fin m) : Fin 8 → Fin m :=
  Fin.cases a (fun j : Fin 7 => targetSevenIndex b c d e g h i j)

/-- The residual tuple of length `k` left after removing positions `p, q, …, x` successively from
`I : Fin (k + 8) → Fin n`. -/
def targetEightResidualIndex {n k : ℕ}
    (I : Fin (k + 8) → Fin n)
    (p : Fin (k + 8)) (q : Fin (k + 7)) (r : Fin (k + 6))
    (t : Fin (k + 5)) (u : Fin (k + 4)) (v : Fin (k + 3))
    (w : Fin (k + 2)) (x : Fin (k + 1)) : Fin k → Fin n :=
  Fin.removeNth x
    (Fin.removeNth w
      (Fin.removeNth v
        (Fin.removeNth u
          (Fin.removeNth t
            (Fin.removeNth r
              (Fin.removeNth q
                (Fin.removeNth p I)))))))

/-- The ordered source contraction at target `(a, b0, c, d, e, g, h, i)`: the sum over `I` of `b I`
times the successive contractions of eight entries of `I` with the rows `a, b0, …, i` of `A`, times
the Gaussian integral of the restricted Hermite entry at the residual tuple. -/
def targetEightContraction {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (k + 8) → Fin n) → ℝ)
    (a b0 c d e g h i : Fin m) : ℝ :=
  ∑ I : Fin (k + 8) → Fin n, b I *
    (∑ p : Fin (k + 8), A a (I p) *
      (∑ q : Fin (k + 7), A b0 ((Fin.removeNth p I) q) *
        (∑ r : Fin (k + 6), A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
          (∑ t : Fin (k + 5), A d
            ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
            (∑ u : Fin (k + 4), A e
              ((Fin.removeNth t
                (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u) *
              (∑ v : Fin (k + 3), A g
                ((Fin.removeNth u
                  (Fin.removeNth t
                    (Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))))) v) *
                (∑ w : Fin (k + 2), A h
                  ((Fin.removeNth v
                    (Fin.removeNth u
                      (Fin.removeNth t
                        (Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I)))))) w) *
                  (∑ x : Fin (k + 1), A i
                    ((Fin.removeNth w
                      (Fin.removeNth v
                        (Fin.removeNth u
                          (Fin.removeNth t
                            (Fin.removeNth r
                              (Fin.removeNth q
                                (Fin.removeNth p I))))))) x) *
                    (∫ y : Fin m → ℝ,
                      hermiteTensorEntry (embed A y)
                        (targetEightResidualIndex I p q r t u v w x)
                        ∂(_root_.gaussianPi m))))))))))

/-- `targetEightContraction` at source degree `2s + 10` with the residual Gaussian integral replaced
by its value for a frame with unit normal `θ`: `normalEvenHermiteCoeff (s + 1)` times the product
of `θ` over the residual tuple. -/
def targetEightNormalContraction {m n s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (2 * s + 10) → Fin n) → ℝ)
    (θ : Fin n → ℝ)
    (a b0 c d e g h i : Fin m) : ℝ :=
  ∑ I : Fin (2 * s + 10) → Fin n, b I *
    (∑ p : Fin (2 * s + 10), A a (I p) *
      (∑ q : Fin (2 * s + 9), A b0 ((Fin.removeNth p I) q) *
        (∑ r : Fin (2 * s + 8), A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
          (∑ t : Fin (2 * s + 7), A d
            ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
            (∑ u : Fin (2 * s + 6), A e
              ((Fin.removeNth t
                (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u) *
              (∑ v : Fin (2 * s + 5), A g
                ((Fin.removeNth u
                  (Fin.removeNth t
                    (Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))))) v) *
                (∑ w : Fin (2 * s + 4), A h
                  ((Fin.removeNth v
                    (Fin.removeNth u
                      (Fin.removeNth t
                        (Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I)))))) w) *
                  (∑ x : Fin (2 * s + 3), A i
                    ((Fin.removeNth w
                      (Fin.removeNth v
                        (Fin.removeNth u
                          (Fin.removeNth t
                            (Fin.removeNth r
                              (Fin.removeNth q
                                (Fin.removeNth p I))))))) x) *
                    (normalEvenHermiteCoeff (s + 1) *
                      ∏ j : Fin (2 * s + 2), θ
                        (targetEightResidualIndex I p q r t u v w x j))))))))))

set_option maxHeartbeats 4000000 in
/-- The three-term Hermite recurrence for a tensor entry, with the first target slot separated. -/
lemma hermiteTensorEntry_cons_rec
    {m k : ℕ} (y : Fin m → ℝ) (a : Fin m) (J : Fin (k + 1) → Fin m) :
    hermiteTensorEntry y (Fin.cons a J) =
      y a * hermiteTensorEntry y J -
        ∑ j : Fin (k + 1),
          (if a = J j then 1 else 0) *
            hermiteTensorEntry y (Fin.removeNth j J) := by
  let C : Fin (k + 2) → Fin m := Fin.cons a J
  let z : Fin (k + 2) → Fin m → ℝ :=
    fun j x => if x = C j then 1 else 0
  have hz : hermiteTensorForm y z = hermiteTensorEntry y C := by
    exact hermiteTensorForm_basis y C
  have hrec := hermiteTensorForm_succ_succ (k := k) y z
  have hC : C = Fin.cons a J := by rfl
  rw [hC] at hz
  calc
    hermiteTensorEntry y (Fin.cons a J) = hermiteTensorForm y z := hz.symm
    _ = (y ⬝ᵥ z 0) * hermiteTensorForm y (Fin.tail z) -
        ∑ j : Fin (k + 1), (z 0 ⬝ᵥ z j.succ) *
          hermiteTensorForm y (Fin.removeNth j (Fin.tail z)) := hrec
    _ = _ := by
      have htail : Fin.tail z =
          (fun j : Fin (k + 1) => fun x : Fin m =>
            if x = J j then 1 else 0) := by
        funext j x
        rfl
      have hremove (j : Fin (k + 1)) :
          Fin.removeNth j (Fin.tail z) =
            (fun q : Fin k => fun x : Fin m =>
              if x = (Fin.removeNth j J) q then 1 else 0) := by
        funext q x
        rfl
      have htailEntry :
          hermiteTensorForm y (Fin.tail z) = hermiteTensorEntry y J := by
        rw [htail, hermiteTensorForm_basis]
      have hremoveEntry (j : Fin (k + 1)) :
          hermiteTensorForm y (Fin.removeNth j (Fin.tail z)) =
            hermiteTensorEntry y (Fin.removeNth j J) := by
        rw [hremove j, hermiteTensorForm_basis]
      rw [htailEntry]
      simp_rw [hremoveEntry]
      simp [z, C, dotProduct, Fin.cons, eq_comm]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : a = J x <;> simp [h]

/-- The coordinate derivative of a Hermite tensor entry. -/
lemma gradient_hermiteTensorEntry
    {m k : ℕ} (J : Fin (k + 1) → Fin m) (a : Fin m) (y : Fin m → ℝ) :
    gradient' (fun z : Fin m → ℝ => hermiteTensorEntry z J) y a =
      ∑ p : Fin (k + 1), (if a = J p then 1 else 0) *
        hermiteTensorEntry y (Fin.removeNth p J) := by
  have hgrad := gradient_hermiteTensorEntry_restrict
    (A := (1 : Matrix (Fin m) (Fin m) ℝ)) (I := J) a y
  have hIdfun : (fun z : Fin m → ℝ =>
      embed (1 : Matrix (Fin m) (Fin m) ℝ) z) = (fun z => z) := by
    funext z
    funext j
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.one_apply]
  have hId : embed (1 : Matrix (Fin m) (Fin m) ℝ) y = y := congrFun hIdfun y
  have hfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z) J) =
      (fun z => hermiteTensorEntry z J) := by
    funext z
    exact congrArg (fun v => hermiteTensorEntry v J) (congrFun hIdfun z)
  rw [hfun, hId] at hgrad
  simpa [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.one_apply] using hgrad

set_option maxHeartbeats 16000000 in
/-- Gaussian integration by parts removes one Hermite target slot. -/
lemma integral_hermiteTensorEntry_restrict_mul_cons_gaussianIBP
    {m n l k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (l + 1) → Fin n) (J : Fin (k + 1) → Fin m) (a : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (Fin.cons a J)
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y a *
            hermiteTensorEntry y J
          ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry (embed A z) I
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z J
  let H : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (Fin.cons a J)
  let correction : Fin (k + 1) → (Fin m → ℝ) → ℝ :=
    fun j z =>
      (if a = J j then 1 else 0) *
        hermiteTensorEntry z (Fin.removeNth j J)
  have hrec (z : Fin m → ℝ) :
      H z = z a * G z - ∑ j : Fin (k + 1), correction j z := by
    simpa [H, G, correction] using hermiteTensorEntry_cons_rec z a J
  have hgradG_sum (z : Fin m → ℝ) :
      gradient' G z a = ∑ j : Fin (k + 1), correction j z := by
    simpa [G, correction] using gradient_hermiteTensorEntry J a z
  have hpoly_mem : ∀ (t : ℕ) (L : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) L) 2
        (_root_.gaussianPi m) := by
    intro t L
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx L)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) L) =
          mvEval (restrictPoly A (hermiteMv (multIdx L))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx L)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hF_mem : MemLp F 2 (_root_.gaussianPi m) := by
    simpa [F] using hpoly_mem (l + 1) I
  have hG_mem : MemLp G 2 (_root_.gaussianPi m) := by
    change MemLp (fun y : Fin m → ℝ => hermiteMulti (multIdx J) y) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi (n := m) (multIdx J)
  have hH_mem : MemLp H 2 (_root_.gaussianPi m) := by
    change MemLp
      (fun y : Fin m → ℝ => hermiteMulti (multIdx (Fin.cons a J)) y) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (Fin.cons a J))
  have hcorrection_int (j : Fin (k + 1)) :
      Integrable (fun z : Fin m → ℝ => F z * correction j z)
        (_root_.gaussianPi m) := by
    have hremove_mem :
        MemLp (fun z : Fin m → ℝ =>
          hermiteTensorEntry z (Fin.removeNth j J)) 2
          (_root_.gaussianPi m) := by
      change MemLp
        (fun z : Fin m → ℝ =>
          hermiteMulti (multIdx (Fin.removeNth j J)) z) 2
          (_root_.gaussianPi m)
      exact hermiteMulti_memLp_two_gaussianPi
        (n := m) (multIdx (Fin.removeNth j J))
    have hprod : Integrable
        (fun z : Fin m → ℝ =>
          F z * hermiteTensorEntry z (Fin.removeNth j J))
        (_root_.gaussianPi m) :=
      hF_mem.integrable_mul hremove_mem
    simpa [correction, mul_assoc, mul_left_comm, mul_comm] using
      hprod.const_mul (if a = J j then 1 else 0)
  have hcorrection_sum_int :
      Integrable (fun z : Fin m → ℝ =>
        ∑ j : Fin (k + 1), F z * correction j z)
        (_root_.gaussianPi m) :=
    integrable_finsetSum _ (fun j _ => hcorrection_int j)
  have hFH_int : Integrable (fun z : Fin m → ℝ => F z * H z)
      (_root_.gaussianPi m) :=
    hF_mem.integrable_mul hH_mem
  have hmain_int : Integrable (fun z : Fin m → ℝ =>
      F z * (z a * G z)) (_root_.gaussianPi m) := by
    apply (hFH_int.add hcorrection_sum_int).congr
    filter_upwards [] with z
    change F z * H z + ∑ j : Fin (k + 1), F z * correction j z =
      F z * (z a * G z)
    rw [hrec z, mul_sub, Finset.mul_sum]
    ring
  have hrec_integral :
      (∫ z : Fin m → ℝ, F z * H z ∂(_root_.gaussianPi m)) =
        (∫ z : Fin m → ℝ, F z * (z a * G z)
            ∂(_root_.gaussianPi m)) -
          ∑ j : Fin (k + 1), ∫ z : Fin m → ℝ, F z * correction j z
            ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ,
          (F z * (z a * G z) - ∑ j : Fin (k + 1), F z * correction j z)
            ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [hrec z, mul_sub, Finset.mul_sum]
      _ = (∫ z : Fin m → ℝ, F z * (z a * G z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, ∑ j : Fin (k + 1), F z * correction j z
            ∂(_root_.gaussianPi m) :=
        integral_sub hmain_int hcorrection_sum_int
      _ = _ := by
        congr 1
        rw [integral_finsetSum]
        intro j hj
        exact hcorrection_int j
  have hgrad_integral :
      (∫ z : Fin m → ℝ, F z * gradient' G z a
          ∂(_root_.gaussianPi m)) =
        ∑ j : Fin (k + 1), ∫ z : Fin m → ℝ, F z * correction j z
          ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ,
          ∑ j : Fin (k + 1), F z * correction j z
            ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [hgradG_sum z, Finset.mul_sum]
      _ = _ := by
        rw [integral_finsetSum]
        intro j hj
        exact hcorrection_int j
  have hF_cont : ContDiff ℝ 2 F := by
    simpa [F] using contDiff_hermiteTensorEntry_restrict A I
  obtain ⟨CF, pF, hCF, hFbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth A I
  obtain ⟨CFd, pFd, hCFd, hFderivbound⟩ :=
    hermiteTensorEntry_restrict_fderiv_polynomial_growth A I
  have hF_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖F z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    refine ⟨CF, (pF : ℝ), hCF, by positivity, ?_⟩
    intro z
    simpa [F, Real.rpow_natCast] using hFbound z
  have hF_deriv_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖fderiv ℝ F z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    refine ⟨CFd, (pFd : ℝ), hCFd, by positivity, ?_⟩
    intro z
    simpa [F, Real.rpow_natCast] using hFderivbound z
  have hIdfun : (fun z : Fin m → ℝ =>
      embed (1 : Matrix (Fin m) (Fin m) ℝ) z) = (fun z => z) := by
    funext z
    funext j
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.one_apply]
  have hGfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z) J) = G := by
    funext z
    exact congrArg (fun v => hermiteTensorEntry v J)
      (congrFun hIdfun z)
  have hG_cont : ContDiff ℝ 2 G := by
    have h := contDiff_hermiteTensorEntry_restrict
      (A := (1 : Matrix (Fin m) (Fin m) ℝ)) (I := J)
    rw [hGfun] at h
    exact h
  obtain ⟨CG, pG, hCG, hGbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth
      (A := (1 : Matrix (Fin m) (Fin m) ℝ)) (I := J)
  obtain ⟨CGd, pGd, hCGd, hGderivbound⟩ :=
    hermiteTensorEntry_restrict_fderiv_polynomial_growth
      (A := (1 : Matrix (Fin m) (Fin m) ℝ)) (I := J)
  have hGderivbound' := hGderivbound
  rw [hGfun] at hGderivbound'
  have hG_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖G z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    refine ⟨CG, (pG : ℝ), hCG, by positivity, ?_⟩
    intro z
    have h := hGbound z
    have hpoint := congrFun hGfun z
    rw [hpoint] at h
    simpa [G, Real.rpow_natCast] using h
  have hG_deriv_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖fderiv ℝ G z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    refine ⟨CGd, (pGd : ℝ), hCGd, by positivity, ?_⟩
    intro z
    have h := hGderivbound' z
    simpa [G, Real.rpow_natCast] using h
  have hmain_eq := integral_mul_coord_mul_gaussianIBP (F := F) (G := G) a
    hF_cont hG_cont hF_growth hG_growth hF_deriv_growth hG_deriv_growth
  change (∫ z : Fin m → ℝ, F z * H z ∂(_root_.gaussianPi m)) =
    ∫ z : Fin m → ℝ, gradient' F z a * G z ∂(_root_.gaussianPi m)
  calc
    _ = (∫ z : Fin m → ℝ, F z * (z a * G z)
          ∂(_root_.gaussianPi m)) -
        ∑ j : Fin (k + 1), ∫ z : Fin m → ℝ, F z * correction j z
          ∂(_root_.gaussianPi m) := hrec_integral
    _ = (∫ z : Fin m → ℝ, gradient' F z a * G z
          ∂(_root_.gaussianPi m)) +
        ∫ z : Fin m → ℝ, F z * gradient' G z a
          ∂(_root_.gaussianPi m) -
        ∑ j : Fin (k + 1), ∫ z : Fin m → ℝ, F z * correction j z
          ∂(_root_.gaussianPi m) := by rw [hmain_eq]
    _ = _ := by rw [← hgrad_integral]; ring

set_option maxHeartbeats 16000000 in
/-- The Gaussian coefficient of a restricted degree-`(k+8)` Hermite entry against a level-eight
target entry equals the ordered contraction with the residual source integral. -/
lemma integral_hermiteTensorEntry_restrict_mul_eight_pair_eq_integral_eighth_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 8) → Fin n) (a b c d e g h i : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetEightIndex a b c d e g h i)
          ∂(_root_.gaussianPi m) =
      ∑ p : Fin (k + 8), A a (I p) *
        (∑ q : Fin (k + 7), A b ((Fin.removeNth p I) q) *
          (∑ r : Fin (k + 6), A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
            (∑ t : Fin (k + 5), A d
              ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
              (∑ u : Fin (k + 4), A e
                ((Fin.removeNth t
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u) *
                (∑ v : Fin (k + 3), A g
                  ((Fin.removeNth u
                    (Fin.removeNth t
                      (Fin.removeNth r
                        (Fin.removeNth q (Fin.removeNth p I))))) v) *
                  (∑ w : Fin (k + 2), A h
                    ((Fin.removeNth v
                      (Fin.removeNth u
                        (Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I)))))) w) *
                    (∑ x : Fin (k + 1), A i
                      ((Fin.removeNth w
                        (Fin.removeNth v
                          (Fin.removeNth u
                            (Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q
                                  (Fin.removeNth p I))))))) x) *
                      (∫ y : Fin m → ℝ,
                        hermiteTensorEntry (embed A y)
                          (targetEightResidualIndex I p q r t u v w x)
                          ∂(_root_.gaussianPi m))))))))) := by
  classical
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetSevenIndex b c d e g h i)
  have htarget_mem : MemLp G 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetSevenIndex b c d e g h i)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetSevenIndex b c d e g h i))
  have hpoly_mem : ∀ (t : ℕ) (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hpoint :
      (fun y : Fin m → ℝ =>
        gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y a * G y) =
      (fun y : Fin m → ℝ =>
        ∑ p : Fin (k + 8), A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)) := by
    funext y
    rw [gradient_hermiteTensorEntry_restrict]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hinner_int (p : Fin (k + 8)) :
      Integrable
        (fun y : Fin m → ℝ =>
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
        (_root_.gaussianPi m) :=
    (hpoly_mem (k + 7) (Fin.removeNth p I)).integrable_mul htarget_mem
  have houter_int (p : Fin (k + 8)) :
      Integrable
        (fun y : Fin m → ℝ => A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y))
        (_root_.gaussianPi m) :=
    (hinner_int p).const_mul _
  have hcons :=
    integral_hermiteTensorEntry_restrict_mul_cons_gaussianIBP
      (A := A) (I := I) (J := targetSevenIndex b c d e g h i) (a := a)
  have hidx : targetEightIndex a b c d e g h i =
      Fin.cons a (targetSevenIndex b c d e g h i) := by
    rfl
  calc
    _ = ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y a * G y
        ∂(_root_.gaussianPi m) := by
      rw [hidx]
      exact hcons
    _ = ∫ y : Fin m → ℝ,
        ∑ p : Fin (k + 8), A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
          ∂(_root_.gaussianPi m) := by
      rw [hpoint]
    _ = ∑ p : Fin (k + 8),
        ∫ y : Fin m → ℝ, A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
          ∂(_root_.gaussianPi m) := by
      rw [integral_finsetSum]
      intro p hp
      exact houter_int p
    _ = ∑ p : Fin (k + 8), A a (I p) *
        (∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y
          ∂(_root_.gaussianPi m)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [integral_const_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      apply congrArg (fun z : ℝ => A a (I p) * z)
      change (∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) *
            hermiteTensorEntry y (targetSevenIndex b c d e g h i)
            ∂(_root_.gaussianPi m)) = _
      exact integral_hermiteTensorEntry_restrict_mul_seven_pair_eq_integral_seventh_contraction
        (A := A) (I := Fin.removeNth p I) (k := k)
        (a := b) (b := c) (c := d) (d := e) (e := g) (g := h) (h := i)

set_option maxHeartbeats 16000000 in
/-- The level-eight coefficient identity after forming the source barycenter. -/
lemma barycenter_eight_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (a b c d e g h i : Fin m) :
    barycenter 8
        (mvEval (restrictPoly A (levelTruncMv (n := n) (k + 8) f)))
        (targetEightIndex a b c d e g h i) =
      (Nat.factorial (k + 8) : ℝ)⁻¹ *
        targetEightContraction A (barycenter (k + 8) f) a b c d e g h i := by
  classical
  have hpoly_mem : ∀ (t : ℕ) (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  let J : Fin 8 → Fin m := targetEightIndex a b c d e g h i
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (restrictPoly A (levelTruncMv (n := n) (k + 8) f)) y *
          hermiteTensorEntry y J) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial (k + 8) : ℝ)⁻¹ *
          ∑ I : Fin (k + 8) → Fin n, barycenter (k + 8) f I *
            (hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y J)) := by
    funext y
    rw [← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
    change mvEval (tensorPolyOfBarycenter (barycenter (k + 8) f))
        (embed A y) * hermiteTensorEntry y J = _
    rw [mvEval_tensorPolyOfBarycenter, mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial (k + 8) : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    ring
  have hprod_int (I : Fin (k + 8) → Fin n) :
      Integrable
        (fun y : Fin m → ℝ =>
          hermiteTensorEntry (embed A y) I *
            hermiteTensorEntry y J) (_root_.gaussianPi m) := by
    have hprod0 :=
      (hpoly_mem (k + 8) I).integrable_mul
        (hermiteMulti_memLp_two_gaussianPi (n := m) (multIdx J))
    apply hprod0.congr
    filter_upwards [] with y
    simp [J, Pi.mul_apply, hermiteTensorEntry]
  rw [barycenter, hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial (k + 8) : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    apply congrArg (fun z : ℝ => barycenter (k + 8) f I * z)
    exact integral_hermiteTensorEntry_restrict_mul_eight_pair_eq_integral_eighth_contraction
      (A := A) (I := I) (k := k)
        (a := a) (b := b) (c := c) (d := d) (e := e) (g := g) (h := h) (i := i)
  · intro I hI
    simpa [J, mul_comm, mul_left_comm, mul_assoc] using
      (hprod_int I).const_mul (barycenter (k + 8) f I)

set_option maxHeartbeats 7000000 in
/-- The barycenter coefficient identity for a co-isometric frame with unit normal `θ`, where the
residual source integral is evaluated on the normal. -/
lemma barycenter_eight_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (a b c d e g h i : Fin m) :
    barycenter 8
        (mvEval (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 10) f)))
        (targetEightIndex a b c d e g h i) =
      (Nat.factorial (2 * s + 10) : ℝ)⁻¹ *
        targetEightNormalContraction A (barycenter (2 * s + 10) f) θ
          a b c d e g h i := by
  have hnormal (J : Fin (2 * s + 2) → Fin n) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) J
          ∂(_root_.gaussianPi m) =
        normalEvenHermiteCoeff (s + 1) * ∏ j : Fin (2 * s + 2), θ (J j) := by
    simpa only [Nat.mul_succ] using
      (integral_hermiteTensorEntry_even_of_normal
        hmn A hA hθ hAθ (s + 1) J)
  have h := barycenter_eight_restrictPoly_levelTruncMv_of_contraction
    (A := A) (f := f) (k := 2 * s + 2)
    (a := a) (b := b) (c := c) (d := d) (e := e) (g := g) (h := h) (i := i)
  simp_rw [targetEightContraction, hnormal] at h
  simpa [targetEightNormalContraction] using h

set_option maxHeartbeats 7000000 in
/-- The squared level-eight projection of the restricted degree-`(k+8)` truncation, written as
`(8!)⁻¹ ∑_J ((k+8)!⁻¹ · targetEightContraction)²` (Parseval). -/
lemma norm_sq_levelProjL2_eight_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 8
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (k + 8) f)))‖ ^ 2 =
      (Nat.factorial 8 : ℝ)⁻¹ *
        ∑ J : Fin 8 → Fin m,
          ((Nat.factorial (k + 8) : ℝ)⁻¹ *
            targetEightContraction A (barycenter (k + 8) f)
              (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) (J 6) (J 7)) ^ 2 := by
  classical
  let p : MvPolynomial (Fin m) ℝ :=
    restrictPoly A (levelTruncMv (n := n) (k + 8) f)
  have hparse := hsNormSqBarycenter_eq_factorial_mul_levelProj
    (n := m) 8 (mvEval p) (memLp_mvEval p)
  change ‖levelProjL2 (n := m) 8
      ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 = _
  calc
    ‖levelProjL2 (n := m) 8
        ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 =
        (Nat.factorial 8 : ℝ)⁻¹ * hsNormSqBarycenter 8 (mvEval p) := by
      rw [hparse]
      field_simp
    _ = (Nat.factorial 8 : ℝ)⁻¹ *
        ∑ J : Fin 8 → Fin m, (barycenter 8 (mvEval p) J) ^ 2 := by
      rfl
    _ = _ := by
      apply congrArg (fun z : ℝ => (Nat.factorial 8 : ℝ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro J hJ
      have hJidx :
          targetEightIndex (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) (J 6) (J 7) = J := by
        funext j
        fin_cases j <;> rfl
      have hcoeff := barycenter_eight_restrictPoly_levelTruncMv_of_contraction
        (A := A) (f := f) (k := k)
        (a := J 0) (b := J 1) (c := J 2) (d := J 3)
        (e := J 4) (g := J 5) (h := J 6) (i := J 7)
      have hcoeff_sq := congrArg (fun z : ℝ => z ^ 2) hcoeff
      simpa [p, hJidx] using hcoeff_sq

set_option maxHeartbeats 7000000 in
/-- The squared level-eight projection for source degree `2s + 10` and a co-isometric frame with
unit normal `θ`, written through `targetEightNormalContraction`. -/
lemma norm_sq_levelProjL2_eight_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 8
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 10) f)))‖ ^ 2 =
      (Nat.factorial 8 : ℝ)⁻¹ *
        ∑ J : Fin 8 → Fin m,
          ((Nat.factorial (2 * s + 10) : ℝ)⁻¹ *
            targetEightNormalContraction A (barycenter (2 * s + 10) f) θ
              (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) (J 6) (J 7)) ^ 2 := by
  have hnormal (J : Fin (2 * s + 2) → Fin n) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) J
          ∂(_root_.gaussianPi m) =
        normalEvenHermiteCoeff (s + 1) * ∏ j : Fin (2 * s + 2), θ (J j) := by
    simpa only [Nat.mul_succ] using
      (integral_hermiteTensorEntry_even_of_normal
        hmn A hA hθ hAθ (s + 1) J)
  have h := norm_sq_levelProjL2_eight_restrictPoly_levelTruncMv_of_contraction
    (A := A) (f := f) (k := 2 * s + 2)
  simp_rw [targetEightContraction, hnormal] at h
  simpa [targetEightNormalContraction] using h

end
end UniqueGames.EldanMoshkovitz
