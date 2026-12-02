import ForMathlib.Algebra.BigOperators.FiberSquares
import ForMathlib.LinearAlgebra.Matrix.RankFactorization
import Grassmann.BilinearForms.RankOne.MatrixSpace

/-! The six-decomposition bound of `next_proofs.md`, Lemma 2.2. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms
open scoped BigOperators

theorem factors_ne_of_rank_outerProduct_add_ge_two {p q : ℕ}
    (a c : NonzeroVector p) (b d : NonzeroVector q)
    (h : 2 ≤ (outerProduct a.1 b.1 + outerProduct c.1 d.1).rank) :
    a ≠ c ∧ b ≠ d := by
  constructor
  · intro heq
    subst c
    have heq : outerProduct a.1 b.1 + outerProduct a.1 d.1 =
        outerProduct a.1 (b.1 + d.1) := by
      ext i j
      simp [outerProduct, mul_add]
    rw [heq] at h
    have := rank_outerProduct_le_one a.1 (b.1 + d.1)
    omega
  · intro heq
    subst d
    have heq : outerProduct a.1 b.1 + outerProduct c.1 b.1 =
        outerProduct (a.1 + c.1) b.1 := by
      ext i j
      simp [outerProduct, add_mul]
    rw [heq] at h
    have := rank_outerProduct_le_one (a.1 + c.1) b.1
    omega

/-- Each left factor lies in the three nonzero vectors of the common
two-dimensional column space, expressed using one existing decomposition. -/
theorem leftFactor_mem_three_of_outerProduct_add_eq {p q : ℕ}
    (a c u x : NonzeroVector p) (b d v y : NonzeroVector q)
    (hvy : v ≠ y)
    (h : outerProduct u.1 v.1 + outerProduct x.1 y.1 =
      outerProduct a.1 b.1 + outerProduct c.1 d.1) :
    u.1 ∈ ({a.1, c.1, a.1 + c.1} : Finset (Fin p → F2)) := by
  classical
  obtain ⟨r, _, hvr, hyr, _, _⟩ :=
    exists_dualVectors_of_ne v.2 y.2 (fun heq => hvy (Subtype.ext heq))
  have hcol := congrArg (fun A : MatrixSpace p q => columnReadout A r) h
  rw [columnReadout_add, columnReadout_add, columnReadout_outerProduct,
    columnReadout_outerProduct, columnReadout_outerProduct,
    columnReadout_outerProduct] at hcol
  have hu : u.1 = fun i => dotProduct b.1 r * a.1 i + dotProduct d.1 r * c.1 i := by
    funext i
    have hi := congrFun hcol i
    simp [hvr, hyr] at hi
    exact hi
  rcases f2_eq_zero_or_one (dotProduct b.1 r) with hb | hb <;>
    rcases f2_eq_zero_or_one (dotProduct d.1 r) with hd | hd
  · have hz : u.1 = 0 := by
      rw [hu]
      funext i
      simp [hb, hd]
    exact False.elim (u.2 hz)
  · have heq : u.1 = c.1 := by rw [hu]; simp [hb, hd]
    simp [heq]
  · have heq : u.1 = a.1 := by rw [hu]; simp [hb, hd]
    simp [heq]
  · have heq : u.1 = a.1 + c.1 := by
      rw [hu]
      funext i
      simp [hb, hd]
    simp [heq]

/-- Distinct fixed left factors determine both right factors uniquely. -/
theorem rightFactors_eq_of_outerProduct_add_eq {p q : ℕ}
    (u x : NonzeroVector p) (v y v' y' : NonzeroVector q) (hux : u ≠ x)
    (h : outerProduct u.1 v.1 + outerProduct x.1 y.1 =
      outerProduct u.1 v'.1 + outerProduct x.1 y'.1) :
    v = v' ∧ y = y' := by
  obtain ⟨r, s, hur, hxr, hus, hxs⟩ :=
    exists_dualVectors_of_ne u.2 x.2 (fun heq => hux (Subtype.ext heq))
  constructor
  · apply Subtype.ext
    have heq := congrArg (rowReadout r) h
    rw [rowReadout_add, rowReadout_add, rowReadout_outerProduct,
      rowReadout_outerProduct, rowReadout_outerProduct, rowReadout_outerProduct] at heq
    funext j
    have hj := congrFun heq j
    simp [dotProduct_comm r u.1, dotProduct_comm r x.1, hur, hxr] at hj
    exact hj
  · apply Subtype.ext
    have heq := congrArg (rowReadout s) h
    rw [rowReadout_add, rowReadout_add, rowReadout_outerProduct,
      rowReadout_outerProduct, rowReadout_outerProduct, rowReadout_outerProduct] at heq
    funext j
    have hj := congrFun heq j
    simp [dotProduct_comm s u.1, dotProduct_comm s x.1, hus, hxs] at hj
    exact hj

/-- There are exactly six ordered pairs of nonzero vector factors whose
two outer products sum to a rank-two matrix over the binary field. -/
theorem card_rankOne_pair_sum_rank_two {p q : ℕ} (X : MatrixSpace p q) (hX : X.rank = 2) :
    Fintype.card {z : (NonzeroVector p × NonzeroVector q) ×
        (NonzeroVector p × NonzeroVector q) //
      outerProduct z.1.1.1 z.1.2.1 + outerProduct z.2.1.1 z.2.2.1 = X} = 6 := by
  classical
  let e := finTwoArrowEquiv (NonzeroVector p × NonzeroVector q)
  have h := Matrix.natCard_rankOneVectorFactorizations X 2 hX
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (e.subtypeEquiv
    (p := fun z => ∑ i, Matrix.vecMulVec (z i).1.val (z i).2.val = X) (fun z => by
      rw [Fin.sum_univ_two]
      rfl))]
  rw [h, Fin.prod_univ_two]
  norm_num [F2, Boolean.F2, ZMod.card]

/-- Above rank two the fiber is empty. The same upper bound therefore
applies to all frequencies of rank at least two. -/
theorem card_rankOne_pair_sum_rank_two_le_six {p q : ℕ}
    (X : MatrixSpace p q) (hX : 2 ≤ X.rank) :
    Fintype.card {z : (NonzeroVector p × NonzeroVector q) ×
        (NonzeroVector p × NonzeroVector q) //
      outerProduct z.1.1.1 z.1.2.1 + outerProduct z.2.1.1 z.2.2.1 = X} ≤ 6 := by
  classical
  by_cases h : X.rank = 2
  · exact (card_rankOne_pair_sum_rank_two X h).le
  · have hempty : IsEmpty {z : (NonzeroVector p × NonzeroVector q) ×
          (NonzeroVector p × NonzeroVector q) //
        outerProduct z.1.1.1 z.1.2.1 + outerProduct z.2.1.1 z.2.2.1 = X} := by
      refine ⟨fun z => h (le_antisymm ?_ hX)⟩
      have hle := Matrix.rank_sum_vecMulVec_le
        (![z.val.1.1.val, z.val.2.1.val] : Fin 2 → Fin p → F2)
        (![z.val.1.2.val, z.val.2.2.val] : Fin 2 → Fin q → F2)
      rw [Fin.sum_univ_two] at hle
      change (outerProduct z.val.1.1.val z.val.1.2.val +
        outerProduct z.val.2.1.val z.val.2.2.val).rank ≤ 2 at hle
      rwa [z.property] at hle
    simp

/-- The rank-two sector of the signed convolution has total squared mass at
most six times the square of the full rank-one Fourier energy, equation (3.6). -/
theorem sum_rankTwo_convolution_sq_le_six_energy_sq {p q : ℕ}
    (c : NonzeroVector p → NonzeroVector q → ℝ) :
    (∑ X : MatrixSpace p q, if 2 ≤ X.rank then
      (∑ u : NonzeroVector p, ∑ v : NonzeroVector q,
        ∑ x : NonzeroVector p, ∑ y : NonzeroVector q,
          if outerProduct u.1 v.1 + outerProduct x.1 y.1 = X
          then c u v * c x y else 0) ^ 2 else 0) ≤
      6 * (∑ u : NonzeroVector p, ∑ v : NonzeroVector q, c u v ^ 2) ^ 2 := by
  classical
  let I := (NonzeroVector p × NonzeroVector q) × (NonzeroVector p × NonzeroVector q)
  let output (z : I) := outerProduct z.1.1.1 z.1.2.1 + outerProduct z.2.1.1 z.2.2.1
  let w (z : I) := c z.1.1 z.1.2 * c z.2.1 z.2.2
  let s := Finset.univ.filter (fun X : MatrixSpace p q => 2 ≤ X.rank)
  have hsector := ForMathlib.sum_norm_fiber_sum_sq_le_of_card_le output w s 6
    (fun X hX => card_rankOne_pair_sum_rank_two_le_six X (Finset.mem_filter.mp hX).2)
  simp only [s, Finset.sum_filter, Real.norm_eq_abs, sq_abs] at hsector
  have henergy : (∑ z : I, w z ^ 2) =
      (∑ u : NonzeroVector p, ∑ v : NonzeroVector q, c u v ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [w, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [pow_two, Fintype.sum_prod_type]
  rw [henergy] at hsector
  simp only [I, output, w, Fintype.sum_prod_type] at hsector
  exact hsector

/-- The zero-frequency convolution coefficient is exactly the total rank-one
energy, equation (3.4). Binary cancellation retains every coefficient sign. -/
theorem rankZero_convolution_eq_energy {p q : ℕ}
    (c : NonzeroVector p → NonzeroVector q → ℝ) :
    (∑ u : NonzeroVector p, ∑ v : NonzeroVector q,
      ∑ x : NonzeroVector p, ∑ y : NonzeroVector q,
        if outerProduct u.1 v.1 + outerProduct x.1 y.1 = 0
        then c u v * c x y else 0) =
      ∑ u : NonzeroVector p, ∑ v : NonzeroVector q, c u v ^ 2 := by
  classical
  have hdiag (u x : NonzeroVector p) (v y : NonzeroVector q) :
      outerProduct u.1 v.1 + outerProduct x.1 y.1 = 0 ↔ u = x ∧ v = y := by
    constructor
    · intro h
      have heq : outerProduct u.1 v.1 = outerProduct x.1 y.1 := by
        ext i j
        exact (f2_add_eq_zero_iff_eq _ _).mp (congrFun (congrFun h i) j)
      obtain ⟨hu, hv⟩ := (outerProduct_eq_outerProduct_iff u.2 x.2 v.2 y.2).mp heq
      exact ⟨Subtype.ext hu, Subtype.ext hv⟩
    · rintro ⟨rfl, rfl⟩
      ext i j
      exact f2_add_self _
  simp_rw [hdiag, ite_and]
  simp [Finset.sum_ite_irrel, pow_two]

end Grassmann.BilinearForms
