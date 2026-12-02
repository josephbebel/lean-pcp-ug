import Boolean.Hypercontractivity.QuadraticFourthMoment
import Mathlib.Analysis.SpecificLimits.Basic

namespace Boolean.Cube

noncomputable section

open BigOperators Filter Topology

/-! # Sharpness of the degree-two Rademacher fourth-moment constant

This file formalizes the complete-graph quadratic chaos. Its
fourth-to-second moment ratio tends to `15`, so the constant in the sharp
degree-at-most-two inequality cannot be decreased.
-/

/-- The symmetric sum of `n` independent Rademacher signs. -/
def symmetricRademacherSum (n : ℕ) (x : Ω (Fin n)) : ℝ :=
  linearRademacher (fun _ => 1) x

/-- Exact second moment of the symmetric Rademacher sum. -/
lemma avg_symmetricRademacherSum_sq (n : ℕ) :
    avg (fun x => symmetricRademacherSum n x ^ 2) = n := by
  unfold symmetricRademacherSum
  rw [avg_linearRademacher_sq]
  simp

/-- Exact fourth moment of the symmetric Rademacher sum. -/
lemma avg_symmetricRademacherSum_fourth (n : ℕ) :
    avg (fun x => symmetricRademacherSum n x ^ 4) = 3 * n ^ 2 - 2 * n := by
  unfold symmetricRademacherSum
  rw [avg_linearRademacher_fourth]
  simp

/-- Exact sixth moment of the symmetric Rademacher sum. -/
lemma avg_symmetricRademacherSum_sixth (n : ℕ) :
    avg (fun x => symmetricRademacherSum n x ^ 6) =
      15 * n ^ 3 - 30 * n ^ 2 + 16 * n := by
  induction n with
  | zero =>
      simp [avg, symmetricRademacherSum, linearRademacher]
  | succ n ih =>
      rw [avg_fin_succ]
      simp_rw [symmetricRademacherSum, linearRademacher_last_false,
        linearRademacher_last_true]
      have hpoly (u : ℝ) :
          ((u + 1) ^ 6 + (u - 1) ^ 6) / 2 =
            u ^ 6 + 15 * u ^ 4 + 15 * u ^ 2 + 1 := by
        ring
      simp_rw [hpoly]
      have hsplit :
          avg (fun x : Ω (Fin n) =>
            symmetricRademacherSum n x ^ 6 +
              15 * symmetricRademacherSum n x ^ 4 +
              15 * symmetricRademacherSum n x ^ 2 + 1) =
            avg (fun x => symmetricRademacherSum n x ^ 6) +
              15 * avg (fun x => symmetricRademacherSum n x ^ 4) +
              15 * avg (fun x => symmetricRademacherSum n x ^ 2) + 1 := by
        unfold avg
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
        have hnorm : ((2 : ℝ) ^ n)⁻¹ * 2 ^ n = 1 := by
          rw [inv_mul_cancel₀]
          positivity
        nlinarith
      change avg (fun x : Ω (Fin n) =>
        symmetricRademacherSum n x ^ 6 +
          15 * symmetricRademacherSum n x ^ 4 +
          15 * symmetricRademacherSum n x ^ 2 + 1) = _
      rw [hsplit, ih, avg_symmetricRademacherSum_fourth,
        avg_symmetricRademacherSum_sq]
      push_cast
      ring

/-- Exact eighth moment of the symmetric Rademacher sum. -/
lemma avg_symmetricRademacherSum_eighth (n : ℕ) :
    avg (fun x => symmetricRademacherSum n x ^ 8) =
      105 * n ^ 4 - 420 * n ^ 3 + 588 * n ^ 2 - 272 * n := by
  induction n with
  | zero =>
      simp [avg, symmetricRademacherSum, linearRademacher]
  | succ n ih =>
      rw [avg_fin_succ]
      simp_rw [symmetricRademacherSum, linearRademacher_last_false,
        linearRademacher_last_true]
      have hpoly (u : ℝ) :
          ((u + 1) ^ 8 + (u - 1) ^ 8) / 2 =
            u ^ 8 + 28 * u ^ 6 + 70 * u ^ 4 + 28 * u ^ 2 + 1 := by
        ring
      simp_rw [hpoly]
      have hsplit :
          avg (fun x : Ω (Fin n) =>
            symmetricRademacherSum n x ^ 8 +
              28 * symmetricRademacherSum n x ^ 6 +
              70 * symmetricRademacherSum n x ^ 4 +
              28 * symmetricRademacherSum n x ^ 2 + 1) =
            avg (fun x => symmetricRademacherSum n x ^ 8) +
              28 * avg (fun x => symmetricRademacherSum n x ^ 6) +
              70 * avg (fun x => symmetricRademacherSum n x ^ 4) +
              28 * avg (fun x => symmetricRademacherSum n x ^ 2) + 1 := by
        unfold avg
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
        have hnorm : ((2 : ℝ) ^ n)⁻¹ * 2 ^ n = 1 := by
          rw [inv_mul_cancel₀]
          positivity
        nlinarith
      change avg (fun x : Ω (Fin n) =>
        symmetricRademacherSum n x ^ 8 +
          28 * symmetricRademacherSum n x ^ 6 +
          70 * symmetricRademacherSum n x ^ 4 +
          28 * symmetricRademacherSum n x ^ 2 + 1) = _
      rw [hsplit, ih, avg_symmetricRademacherSum_sixth,
        avg_symmetricRademacherSum_fourth, avg_symmetricRademacherSum_sq]
      push_cast
      ring

/-- The uniform average of a constant function on a finite Boolean cube. -/
lemma avg_const_cube {I : Type*} [Fintype I] [DecidableEq I] (c : ℝ) :
    avg (fun _ : Ω I => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Ω I) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Second-moment expansion for a centered square on a finite Boolean cube. -/
lemma avg_centeredSquare_sq {n : ℕ} (f : Ω (Fin n) → ℝ) (c : ℝ) :
    avg (fun x => ((f x ^ 2 - c) / 2) ^ 2) =
      (avg (fun x => f x ^ 4) - 2 * c * avg (fun x => f x ^ 2) + c ^ 2) / 4 := by
  calc
    avg (fun x => ((f x ^ 2 - c) / 2) ^ 2) =
        avg (fun x =>
          (1 / 4 : ℝ) * f x ^ 4 + ((-c / 2) * f x ^ 2 + c ^ 2 / 4)) := by
      congr 1
      funext x
      ring
    _ = (1 / 4 : ℝ) * avg (fun x => f x ^ 4) +
        avg (fun x => (-c / 2) * f x ^ 2 + c ^ 2 / 4) := by
      rw [avg_linear]
    _ = (1 / 4 : ℝ) * avg (fun x => f x ^ 4) +
        ((-c / 2) * avg (fun x => f x ^ 2) + avg (fun _ => c ^ 2 / 4)) := by
      rw [avg_linear]
    _ = _ := by
      rw [avg_const_cube]
      ring

/-- Fourth-moment expansion for a centered square on a finite Boolean cube. -/
lemma avg_centeredSquare_fourth {n : ℕ} (f : Ω (Fin n) → ℝ) (c : ℝ) :
    avg (fun x => ((f x ^ 2 - c) / 2) ^ 4) =
      (avg (fun x => f x ^ 8) - 4 * c * avg (fun x => f x ^ 6) +
        6 * c ^ 2 * avg (fun x => f x ^ 4) -
        4 * c ^ 3 * avg (fun x => f x ^ 2) + c ^ 4) / 16 := by
  calc
    avg (fun x => ((f x ^ 2 - c) / 2) ^ 4) =
        avg (fun x =>
          (1 / 16 : ℝ) * f x ^ 8 +
            ((-c / 4) * f x ^ 6 +
              ((3 * c ^ 2 / 8) * f x ^ 4 +
                ((-c ^ 3 / 4) * f x ^ 2 + c ^ 4 / 16)))) := by
      congr 1
      funext x
      ring
    _ = (1 / 16 : ℝ) * avg (fun x => f x ^ 8) +
        avg (fun x =>
          (-c / 4) * f x ^ 6 +
            ((3 * c ^ 2 / 8) * f x ^ 4 +
              ((-c ^ 3 / 4) * f x ^ 2 + c ^ 4 / 16))) := by
      rw [avg_linear]
    _ = (1 / 16 : ℝ) * avg (fun x => f x ^ 8) +
        ((-c / 4) * avg (fun x => f x ^ 6) +
          avg (fun x =>
            (3 * c ^ 2 / 8) * f x ^ 4 +
              ((-c ^ 3 / 4) * f x ^ 2 + c ^ 4 / 16))) := by
      rw [avg_linear]
    _ = (1 / 16 : ℝ) * avg (fun x => f x ^ 8) +
        ((-c / 4) * avg (fun x => f x ^ 6) +
          ((3 * c ^ 2 / 8) * avg (fun x => f x ^ 4) +
            avg (fun x => (-c ^ 3 / 4) * f x ^ 2 + c ^ 4 / 16))) := by
      rw [avg_linear]
    _ = (1 / 16 : ℝ) * avg (fun x => f x ^ 8) +
        ((-c / 4) * avg (fun x => f x ^ 6) +
          ((3 * c ^ 2 / 8) * avg (fun x => f x ^ 4) +
            ((-c ^ 3 / 4) * avg (fun x => f x ^ 2) +
              avg (fun _ => c ^ 4 / 16)))) := by
      rw [avg_linear]
    _ = _ := by
      rw [avg_const_cube]
      ring

/-- Exact two-to-one normalization for the sum of all entries of a quadratic
coefficient matrix. -/
theorem sum_quadraticCoeffMatrix_eq_two_mul_edgeSum
    {I : Type*} [Fintype I] [DecidableEq I] (a : Finset I → ℝ) :
    (∑ i, ∑ j, quadraticCoeffMatrix a i j) =
      2 * ∑ e, quadraticEdgeCoeff a e := by
  have hpairSum :
      (∑ p : I × I, quadraticEdgeCoeff a (orderedPairEdge p)) =
        ∑ e ∈ quadraticEdges,
          ∑ p ∈ orderedPairEdgeFiber e,
            quadraticEdgeCoeff a (orderedPairEdge p) := by
    unfold orderedPairEdgeFiber
    rw [Finset.sum_fiberwise_eq_sum_filter]
    symm
    apply Finset.sum_subset
    · intro p hp
      simp only [Finset.mem_univ, Finset.mem_filter, quadraticEdges] at hp ⊢
    · intro p _ hnot
      have hcard : (orderedPairEdge p).card ≠ 2 := by
        intro hcard
        apply hnot
        simp [quadraticEdges, hcard]
      simp [quadraticEdgeCoeff, hcard]
  have hedgeFiber (e : Finset I) (he : e ∈ quadraticEdges) :
      (∑ p ∈ orderedPairEdgeFiber e,
          quadraticEdgeCoeff a (orderedPairEdge p)) =
        2 * quadraticEdgeCoeff a e := by
    have hcard : e.card = 2 := by
      simpa [quadraticEdges] using he
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [orderedPairEdgeFiber_eq_pair hxy]
    simp [orderedPairEdge, Finset.pair_comm, hxy]
    ring
  have hedgeSum :
      (∑ e ∈ quadraticEdges, quadraticEdgeCoeff a e) =
        ∑ e, quadraticEdgeCoeff a e := by
    apply Finset.sum_subset
    · intro e he
      simp [quadraticEdges] at he ⊢
    · intro e _ hnot
      have hcard : e.card ≠ 2 := by
        intro hcard
        apply hnot
        simp [quadraticEdges, hcard]
      simp [quadraticEdgeCoeff, hcard]
  calc
    (∑ i, ∑ j, quadraticCoeffMatrix a i j) =
        ∑ p : I × I, quadraticEdgeCoeff a (orderedPairEdge p) := by
      unfold quadraticCoeffMatrix
      have hprod := Finset.sum_product (Finset.univ : Finset I)
        (Finset.univ : Finset I)
        (fun p : I × I => quadraticEdgeCoeff a (orderedPairEdge p))
      rw [Finset.univ_product_univ] at hprod
      convert hprod.symm using 1
    _ = ∑ e ∈ quadraticEdges,
          ∑ p ∈ orderedPairEdgeFiber e,
            quadraticEdgeCoeff a (orderedPairEdge p) := hpairSum
    _ = ∑ e ∈ quadraticEdges, 2 * quadraticEdgeCoeff a e := by
      apply Finset.sum_congr rfl
      intro e he
      exact hedgeFiber e he
    _ = 2 * ∑ e ∈ quadraticEdges, quadraticEdgeCoeff a e := by
      rw [Finset.mul_sum]
    _ = 2 * ∑ e, quadraticEdgeCoeff a e := by
      rw [hedgeSum]

/-- The complete-graph quadratic Rademacher chaos, written as a centered
square of the symmetric linear sum. -/
def completeGraphQuadratic (n : ℕ) (x : Ω (Fin n)) : ℝ :=
  (symmetricRademacherSum n x ^ 2 - n) / 2

/-- The centered-square chaos is exactly the homogeneous quadratic polynomial
with coefficient `1` on every two-element edge. -/
theorem completeGraphQuadratic_eq_quadraticRademacher
    (n : ℕ) (x : Ω (Fin n)) :
    completeGraphQuadratic n x = quadraticRademacher (fun _ => 1) x := by
  have hentry (i j : Fin n) :
      sgn (x i) * sgn (x j) =
        (if i = j then 1 else 0) +
          quadraticCoeffMatrix (fun e => χ e x) i j := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, quadraticCoeffMatrix_diag, add_zero]
      exact sgn_sq (x i)
    · have hcard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
      simp [hij, quadraticCoeffMatrix, quadraticEdgeCoeff, hcard, χ]
  have hsquare : symmetricRademacherSum n x ^ 2 =
      n + 2 * ∑ e, quadraticEdgeCoeff (fun e => χ e x) e := by
    calc
      symmetricRademacherSum n x ^ 2 =
          ∑ i, ∑ j, sgn (x i) * sgn (x j) := by
        unfold symmetricRademacherSum linearRademacher
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i, ∑ j,
          ((if i = j then 1 else 0) +
            quadraticCoeffMatrix (fun e => χ e x) i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hentry]
      _ = n + ∑ i, ∑ j, quadraticCoeffMatrix (fun e => χ e x) i j := by
        simp_rw [Finset.sum_add_distrib]
        simp
      _ = n + 2 * ∑ e, quadraticEdgeCoeff (fun e => χ e x) e := by
        rw [sum_quadraticCoeffMatrix_eq_two_mul_edgeSum]
  unfold completeGraphQuadratic quadraticRademacher
  rw [hsquare]
  ring_nf
  apply Finset.sum_congr rfl
  intro e _
  by_cases hcard : e.card = 2 <;> simp [quadraticEdgeCoeff, hcard]

/-- The complete-graph chaos is represented by the paper-facing
zero-constant degree-two polynomial API. -/
theorem completeGraphQuadratic_eq_degreeTwoRademacher
    (n : ℕ) (x : Ω (Fin n)) :
    completeGraphQuadratic n x =
      degreeTwoRademacher (fun _ => 0) (fun _ => 1) x := by
  rw [completeGraphQuadratic_eq_quadraticRademacher]
  simp [degreeTwoRademacher, linearRademacher]

/-- Exact second moment of the complete-graph quadratic chaos. -/
theorem avg_completeGraphQuadratic_sq (n : ℕ) :
    avg (fun x => completeGraphQuadratic n x ^ 2) = n * (n - 1) / 2 := by
  unfold completeGraphQuadratic
  rw [avg_centeredSquare_sq, avg_symmetricRademacherSum_fourth,
    avg_symmetricRademacherSum_sq]
  ring

/-- Exact fourth moment of the complete-graph quadratic chaos. -/
theorem avg_completeGraphQuadratic_fourth (n : ℕ) :
    avg (fun x => completeGraphQuadratic n x ^ 4) =
      n * (n - 1) * (15 * n ^ 2 - 63 * n + 68) / 4 := by
  unfold completeGraphQuadratic
  rw [avg_centeredSquare_fourth, avg_symmetricRademacherSum_eighth,
    avg_symmetricRademacherSum_sixth, avg_symmetricRademacherSum_fourth,
    avg_symmetricRademacherSum_sq]
  ring

/-- Fourth-to-second moment ratio of the complete-graph quadratic chaos. -/
def completeGraphQuadraticKurtosis (n : ℕ) : ℝ :=
  avg (fun x => completeGraphQuadratic n x ^ 4) /
    avg (fun x => completeGraphQuadratic n x ^ 2) ^ 2

/-- Partial-fraction form of the exact kurtosis, indexed from two variables
so that the second moment is nonzero. -/
theorem completeGraphQuadraticKurtosis_add_two_eq (m : ℕ) :
    completeGraphQuadraticKurtosis (m + 2) =
      15 + 20 / ((m : ℝ) + 1) - 68 / ((m : ℝ) + 2) := by
  unfold completeGraphQuadraticKurtosis
  rw [avg_completeGraphQuadratic_fourth, avg_completeGraphQuadratic_sq]
  push_cast
  rw [show (m : ℝ) + 2 - 1 = m + 1 by ring]
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hm2 : (0 : ℝ) < m + 2 := by positivity
  have hm1'' : ((m : ℝ) + 1) ≠ 0 := ne_of_gt hm1
  have hm2' : ((m : ℝ) + 2) ≠ 0 := ne_of_gt hm2
  let A : ℝ := ((m : ℝ) + 2) * ((m : ℝ) + 1)
  let P : ℝ := 15 * ((m : ℝ) + 2) ^ 2 - 63 * ((m : ℝ) + 2) + 68
  have hA : A ≠ 0 := by
    dsimp [A]
    exact mul_ne_zero hm2' hm1''
  have hratio (U V : ℝ) (hU : U ≠ 0) :
      (U * V / 4) / (U / 2) ^ 2 = V / U := by
    field_simp [hU]
    ring
  change (A * P / 4) / (A / 2) ^ 2 = _
  rw [hratio A P hA]
  dsimp [A, P]
  field_simp [hm1'', hm2']
  ring

/-- The complete-graph degree-two Rademacher chaoses have
fourth-to-second moment ratio tending to `15`. -/
theorem tendsto_completeGraphQuadraticKurtosis_add_two :
    Tendsto (fun m => completeGraphQuadraticKurtosis (m + 2)) atTop (𝓝 15) := by
  have h1 :
      Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 :
      Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    have hshift :
        Tendsto (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (Filter.tendsto_add_atTop_iff_nat
        (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) (l := 𝓝 0) 1).2 h1
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hshift
  have hcorrection :
      Tendsto (fun m : ℕ =>
        20 * ((1 : ℝ) / ((m : ℝ) + 1)) -
          68 * ((1 : ℝ) / ((m : ℝ) + 2))) atTop (𝓝 0) := by
    convert (Tendsto.const_mul 20 h1).sub (Tendsto.const_mul 68 h2) using 1
    all_goals ring
  have hlimit :
      Tendsto (fun m : ℕ =>
        15 + (20 * ((1 : ℝ) / ((m : ℝ) + 1)) -
          68 * ((1 : ℝ) / ((m : ℝ) + 2)))) atTop (𝓝 15) := by
    convert tendsto_const_nhds.add hcorrection using 1
    all_goals ring
  convert hlimit using 1
  funext m
  rw [completeGraphQuadraticKurtosis_add_two_eq]
  ring

end

end Boolean.Cube
