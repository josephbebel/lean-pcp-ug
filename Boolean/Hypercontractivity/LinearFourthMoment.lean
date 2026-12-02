import Boolean.Cube.Basic

namespace Boolean.Cube

noncomputable section

open BigOperators

/-! # Exact moments of linear Rademacher polynomials

For a linear form `L(x) = ∑ᵢ aᵢ xᵢ` in uniform random signs, this file proves
`E[L²] = ∑ aᵢ²` (`avg_linearRademacher_sq`) and `E[L⁴] = 3 (∑ aᵢ²)² - 2 ∑ aᵢ⁴`
(`avg_linearRademacher_fourth`), hence `E[L⁴] ≤ 3 (E[L²])²`. These are used in the
fourth-moment bound for degree-two Rademacher polynomials
(`Boolean.Hypercontractivity.QuadraticFourthMoment`). The proofs split off the last Boolean
coordinate and average over its two signs.
-/

/-- Splitting off the last coordinate identifies an `(n+1)`-cube with the
product of an `n`-cube and one Boolean sign. -/
def finSuccEquiv (n : ℕ) : Ω (Fin (n + 1)) ≃ Ω (Fin n) × Bool where
  toFun x := (fun i => x i.castSucc, x (Fin.last n))
  invFun p := Fin.lastCases p.2 p.1
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    rcases p with ⟨x, b⟩
    simp

/-- Finite Fubini for the uniform Boolean cube, splitting off its last
coordinate. -/
lemma avg_fin_succ {n : ℕ} (f : Ω (Fin (n + 1)) → ℝ) :
    avg f =
      avg (fun x : Ω (Fin n) =>
        (f (Fin.lastCases false x) + f (Fin.lastCases true x)) / 2) := by
  let e := finSuccEquiv n
  have hcard : Fintype.card (Ω (Fin (n + 1))) =
      2 * Fintype.card (Ω (Fin n)) := by
    calc
      Fintype.card (Ω (Fin (n + 1))) =
          Fintype.card (Ω (Fin n) × Bool) := Fintype.card_congr e
      _ = 2 * Fintype.card (Ω (Fin n)) := by
        simp [mul_comm]
  have hsum :
      ∑ y : Ω (Fin (n + 1)), f y =
        ∑ p : Ω (Fin n) × Bool, f (e.symm p) := by
    exact (Equiv.sum_comp e.symm f).symm
  unfold avg
  rw [hcard, hsum, Fintype.sum_prod_type]
  simp only [e, finSuccEquiv, Equiv.coe_fn_symm_mk]
  simp
  have hs (x : Ω (Fin n)) :
      f (Fin.lastCases true x) + f (Fin.lastCases false x) =
        f (Fin.lastCases false x) + f (Fin.lastCases true x) := by
    ring
  simp_rw [hs]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

/-- The linear Rademacher polynomial `x ↦ ∑ᵢ aᵢ sgn(xᵢ)` with coefficient vector `a` and no
constant term. -/
def linearRademacher {I : Type*} [Fintype I] (a : I → ℝ) (x : Ω I) : ℝ :=
  ∑ i, a i * sgn (x i)

lemma linearRademacher_last_false {n : ℕ} (a : Fin (n + 1) → ℝ)
    (x : Ω (Fin n)) :
    linearRademacher a (Fin.lastCases false x) =
      linearRademacher (fun i => a i.castSucc) x + a (Fin.last n) := by
  simp [linearRademacher, Fin.sum_univ_castSucc]

lemma linearRademacher_last_true {n : ℕ} (a : Fin (n + 1) → ℝ)
    (x : Ω (Fin n)) :
    linearRademacher a (Fin.lastCases true x) =
      linearRademacher (fun i => a i.castSucc) x - a (Fin.last n) := by
  simp [linearRademacher, Fin.sum_univ_castSucc]
  ring

/-- Exact second moment of a zero-constant linear Rademacher polynomial. -/
theorem avg_linearRademacher_sq {n : ℕ} (a : Fin n → ℝ) :
    avg (fun x => linearRademacher a x ^ 2) = ∑ i, a i ^ 2 := by
  induction n with
  | zero =>
      simp [avg, linearRademacher]
  | succ n ih =>
      rw [avg_fin_succ]
      simp_rw [linearRademacher_last_false, linearRademacher_last_true]
      have hpoly (u c : ℝ) :
          ((u + c) ^ 2 + (u - c) ^ 2) / 2 = u ^ 2 + c ^ 2 := by
        ring
      simp_rw [hpoly]
      calc
        avg (fun x : Ω (Fin n) =>
            linearRademacher (fun i => a i.castSucc) x ^ 2 + a (Fin.last n) ^ 2) =
            avg (fun x : Ω (Fin n) =>
              linearRademacher (fun i => a i.castSucc) x ^ 2) +
              avg (fun _ : Ω (Fin n) => a (Fin.last n) ^ 2) := by
                have h := avg_linear (ι := Fin n) 1
                  (fun x : Ω (Fin n) =>
                    linearRademacher (fun i => a i.castSucc) x ^ 2)
                  (fun _ : Ω (Fin n) => a (Fin.last n) ^ 2)
                simp at h
                exact h
        _ = (∑ i : Fin n, a i.castSucc ^ 2) + a (Fin.last n) ^ 2 := by
          rw [ih]
          simp [avg]
        _ = ∑ i : Fin (n + 1), a i ^ 2 := by
          rw [Fin.sum_univ_castSucc]

/-- Exact fourth moment of a zero-constant linear Rademacher polynomial:
`E[L⁴] = 3 (∑ aᵢ²)² - 2 ∑ aᵢ⁴`. -/
theorem avg_linearRademacher_fourth {n : ℕ} (a : Fin n → ℝ) :
    avg (fun x => linearRademacher a x ^ 4) =
      3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  induction n with
  | zero =>
      simp [avg, linearRademacher]
  | succ n ih =>
      rw [avg_fin_succ]
      simp_rw [linearRademacher_last_false, linearRademacher_last_true]
      have hpoly (u c : ℝ) :
          ((u + c) ^ 4 + (u - c) ^ 4) / 2 =
            u ^ 4 + 6 * c ^ 2 * u ^ 2 + c ^ 4 := by
        ring
      simp_rw [hpoly]
      have havg :
          avg (fun x : Ω (Fin n) =>
            linearRademacher (fun i => a i.castSucc) x ^ 4 +
              6 * a (Fin.last n) ^ 2 *
                linearRademacher (fun i => a i.castSucc) x ^ 2 +
              a (Fin.last n) ^ 4) =
            avg (fun x : Ω (Fin n) =>
              linearRademacher (fun i => a i.castSucc) x ^ 4) +
              6 * a (Fin.last n) ^ 2 *
                avg (fun x : Ω (Fin n) =>
                  linearRademacher (fun i => a i.castSucc) x ^ 2) +
              a (Fin.last n) ^ 4 := by
        calc
          _ = avg (fun x : Ω (Fin n) =>
                linearRademacher (fun i => a i.castSucc) x ^ 4 +
                  (6 * a (Fin.last n) ^ 2 *
                    linearRademacher (fun i => a i.castSucc) x ^ 2 +
                    a (Fin.last n) ^ 4)) := by
                      congr 1
                      funext x
                      ring
          _ = avg (fun x : Ω (Fin n) =>
                linearRademacher (fun i => a i.castSucc) x ^ 4) +
              avg (fun x : Ω (Fin n) =>
                6 * a (Fin.last n) ^ 2 *
                  linearRademacher (fun i => a i.castSucc) x ^ 2 +
                a (Fin.last n) ^ 4) := by
                  have h := avg_linear (ι := Fin n) 1
                    (fun x : Ω (Fin n) =>
                      linearRademacher (fun i => a i.castSucc) x ^ 4)
                    (fun x : Ω (Fin n) =>
                      6 * a (Fin.last n) ^ 2 *
                        linearRademacher (fun i => a i.castSucc) x ^ 2 +
                      a (Fin.last n) ^ 4)
                  simp at h
                  exact h
          _ = avg (fun x : Ω (Fin n) =>
                linearRademacher (fun i => a i.castSucc) x ^ 4) +
              (6 * a (Fin.last n) ^ 2 *
                avg (fun x : Ω (Fin n) =>
                  linearRademacher (fun i => a i.castSucc) x ^ 2) +
                avg (fun _ : Ω (Fin n) => a (Fin.last n) ^ 4)) := by
                  rw [avg_linear]
          _ = _ := by
            simp [avg]
            ring
      rw [havg, ih, avg_linearRademacher_sq]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      ring

/-- The sharp linear fourth-moment bound `E[L⁴] ≤ 3 (∑ aᵢ²)²`, from the exact identity by
dropping the term `-2 ∑ aᵢ⁴`. -/
theorem avg_linearRademacher_fourth_le {n : ℕ} (a : Fin n → ℝ) :
    avg (fun x => linearRademacher a x ^ 4) ≤
      3 * (∑ i, a i ^ 2) ^ 2 := by
  rw [avg_linearRademacher_fourth]
  have hnonneg : 0 ≤ ∑ i, a i ^ 4 := by
    exact Finset.sum_nonneg (fun i _ => by positivity)
  linarith

end

end Boolean.Cube
