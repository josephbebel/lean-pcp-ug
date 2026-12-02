import Slice.Harmonic.Polynomial.PureDegree
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Surjectivity of the harmonic operator on pure degrees

The harmonic operator `harmonicOp` on multilinear polynomials lowers degree by one and maps
pure degree `d` to pure degree `d - 1`; `upOp` is its adjoint for the coefficient dot product
`dotPure` (`dotPure_upOp_harmonicOp`). Using this adjointness and the commutation relation between
the two operators, the file proves that `harmonicOp` maps pure degree `d + 1` onto pure degree `d`
when `2 (d + 1) ≤ n` (`harmonicOp_restrict_pureDegree_surjective`,
`harmonicOp_surjective_pureDegree`, `harmonicOp_image_spans_pureDegree`), and that harmonic
polynomials of pure degree `0` form a one-dimensional space (`finrank_harmonic_pureDegree_zero`).
These are the inputs to the dimension formulas in `Slice.Harmonic.Polynomial.Dimension`.
-/

open Slice.MultilinearPoly
open Finset

noncomputable section

namespace Slice

open scoped BigOperators

namespace MultilinearPoly
open Boolean

open scoped BigOperators

/-- `harmonicOp` decreases degree: if p has degree ≤ d, then harmonicOp p has degree ≤ d-1. -/
lemma harmonicOp_hasDegreeAtMost {n d : ℕ} (p : MultilinearPoly n)
    (hp : p.hasDegreeAtMost d) : (harmonicOp p).hasDegreeAtMost (d - 1) := by
  intro T hT
  -- Every summand of the coefficient formula vanishes by the degree bound.
  classical
  simp [harmonicOp_coeff]
  refine Finset.sum_eq_zero ?_
  intro i _
  by_cases hiT : i ∈ T
  · simp [hiT]
  · -- i ∉ T, so `insert i T` has card `T.card + 1 > d`.
    have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hiT
    have hbig : d < (insert i T).card := by omega
    simp [hiT, hp (insert i T) hbig]

/-- `harmonicOp` maps pure degree d to pure degree d-1 (for d > 0). -/
lemma harmonicOp_hasPureDegree {n d : ℕ} (hd : 0 < d) (p : MultilinearPoly n)
    (hp : hasPureDegree p d) : hasPureDegree (harmonicOp p) (d - 1) := by
  intro T hT
  classical
  rw [harmonicOp_coeff]
  refine Finset.sum_eq_zero ?_
  intro i _
  by_cases hiT : i ∈ T
  · simp [hiT]
  · have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hiT
    have hne : (insert i T).card ≠ d := by
      intro hEq
      have : T.card = d - 1 := by omega
      exact hT this
    simp [hiT, hp (insert i T) hne]

/-- `harmonicOp` on a basis element: for every `S`, `harmonicOp (basisPoly S)` is the sum of
`basisPoly (S.erase j)` over `j ∈ S`. -/
lemma harmonicOp_basisPoly {n : ℕ} (S : Finset (Fin n)) :
    harmonicOp (basisPoly S) =
      ∑ j ∈ S, basisPoly (S.erase j) := by
  classical
  ext T
  -- Coefficientwise: both sides are 1 if `T = S.erase j` for some `j ∈ S`, and 0 otherwise.
  by_cases h : ∃ j ∈ S, T = S.erase j
  · rcases h with ⟨j, hjS, hT⟩
    subst hT
    have hjT : j ∉ S.erase j := by
      simp
    have hL :
        (∑ i : Fin n,
            if i ∈ S.erase j then 0 else (basisPoly S).coeff (insert i (S.erase j))) = 1 := by
      have hj_univ : j ∈ (Finset.univ : Finset (Fin n)) := by simp
      rw [Finset.sum_eq_single j]
      · have hinsert : insert j (S.erase j) = S := Finset.insert_erase hjS
        simp [hjT, hinsert, basisPoly]
      · intro i hi hij
        by_cases hiT : i ∈ S.erase j
        · simp [hiT]
        · have hne : insert i (S.erase j) ≠ S := by
            intro hEq
            have : j ∈ insert i (S.erase j) := by simpa [hEq] using hjS
            have hji : j = i := by
              simpa [Finset.mem_insert, hjT] using this
            exact hij (by simpa using hji.symm)
          simp [hiT, basisPoly, hne]
      · intro hj_not
        exact (hj_not hj_univ).elim
    have hR : ((∑ j' ∈ S, basisPoly (S.erase j')).coeff (S.erase j)) = 1 := by
      have hcoeff :
          (S.sum (fun j' => basisPoly (S.erase j'))).coeff (S.erase j) =
            S.sum (fun j' => (basisPoly (S.erase j')).coeff (S.erase j)) := by
        simp
      -- Now only the term `j` contributes (others have different erased sets).
      rw [hcoeff]
      rw [Finset.sum_eq_single j]
      · simp [basisPoly]
      · intro j' hj' hij'
        have hne : S.erase j' ≠ S.erase j := by
          intro hEq
          have : j ∈ S.erase j' := by
            exact (Finset.mem_erase.2 ⟨hij'.symm, hjS⟩)
          have : j ∈ S.erase j := by simp [hEq] at this
          exact (Finset.notMem_erase (a := j) (s := S)) this
        have hne' : S.erase j ≠ S.erase j' := by
          simpa [eq_comm] using hne
        simp [hne', basisPoly]
      · intro hj_not
        exact (hj_not hjS).elim
    have hLcoeff : (harmonicOp (n := n) (basisPoly S)).coeff (S.erase j) = 1 := by
      simpa [harmonicOp_coeff] using hL
    simp [hLcoeff, hR]
  · have hL :
        (∑ i : Fin n, if i ∈ T then 0 else (basisPoly S).coeff (insert i T)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      by_cases hiT : i ∈ T
      · simp [hiT]
      · have hne : insert i T ≠ S := by
          intro hEq
          have hiS : i ∈ S := by simpa [hEq] using (Finset.mem_insert_self i T)
          have hT' : T = S.erase i := by
            have := congrArg (fun U => U.erase i) hEq
            simpa [Finset.erase_insert hiT] using this
          exact h ⟨i, hiS, hT'⟩
        simp [hiT, basisPoly, hne]
    have hR : ((∑ j ∈ S, basisPoly (S.erase j)).coeff T) = 0 := by
      have hcoeff :
          (S.sum (fun j' => basisPoly (S.erase j'))).coeff T =
            S.sum (fun j' => (basisPoly (S.erase j')).coeff T) := by
        simp
      rw [hcoeff]
      refine Finset.sum_eq_zero ?_
      intro j hjS
      have hne : T ≠ S.erase j := by
        intro hEq
        exact h ⟨j, hjS, hEq⟩
      simp [hne, basisPoly]
    have hLcoeff : (harmonicOp (n := n) (basisPoly S)).coeff T = 0 := by
      simpa [harmonicOp_coeff] using hL
    simp [hLcoeff, hR]

/-- `upOp` on a basis element: `upOp (basisPoly T)` is the sum of `basisPoly (insert i T)` over
`i ∉ T`. -/
lemma upOp_basisPoly {n : ℕ} (T : Finset (Fin n)) :
    upOp (n := n) (basisPoly T) =
      ∑ i ∈ (Finset.univ.filter fun i : Fin n => i ∉ T), basisPoly (insert i T) := by
  classical
  ext S
  by_cases h : ∃ i : Fin n, i ∉ T ∧ S = insert i T
  · rcases h with ⟨i, hiT, rfl⟩
    -- LHS coefficient: only the summand `i` contributes.
    have hL :
        (upOp (n := n) (basisPoly T)).coeff (insert i T) = 1 := by
      rw [upOp_coeff]
      have hi_mem : i ∈ insert i T := by simp
      rw [Finset.sum_eq_single i]
      · simp [basisPoly, hiT]
      · intro j hj hij
        have hjT : j ∈ T := by
          have : j ∈ insert i T := hj
          simpa [Finset.mem_insert, hij] using this
        have hij' : i ≠ j := by
          intro hij'
          exact hiT (hij'.symm ▸ hjT)
        have hne : insert i (T.erase j) ≠ T := by
          intro hEq
          have : i ∈ T := by
            have : i ∈ insert i (T.erase j) := by simp
            simpa [hEq] using this
          exact hiT this
        simp [basisPoly, Finset.erase_insert_of_ne hij', hne]
      · intro hi_not
        exfalso
        exact hi_not hi_mem
    -- RHS coefficient: only the term `i` contributes.
    have hR :
        (∑ j ∈ (Finset.univ.filter fun j : Fin n => j ∉ T), basisPoly (insert j T)).coeff (insert i T) = 1 := by
      have hcoeff :
          ((Finset.univ.filter fun j : Fin n => j ∉ T).sum fun j => basisPoly (insert j T)).coeff (insert i T) =
            (Finset.univ.filter fun j : Fin n => j ∉ T).sum fun j =>
              (basisPoly (insert j T)).coeff (insert i T) := by
        simp
      rw [hcoeff]
      have hi_mem' : i ∈ (Finset.univ.filter fun j : Fin n => j ∉ T) := by simp [hiT]
      rw [Finset.sum_eq_single i]
      · simp [basisPoly]
      · intro j hj hij
        have hji : insert j T ≠ insert i T := by
          intro hEq
          have : j ∈ insert i T := by simpa [hEq] using (Finset.mem_insert_self j T)
          have : j = i := by
            have hjT : j ∉ T := (Finset.mem_filter.1 hj).2
            simpa [Finset.mem_insert, hjT] using this
          exact hij this
        have hji' : insert i T ≠ insert j T := by
          intro hEq
          exact hji hEq.symm
        simp [basisPoly, hji']
      · intro hi_not
        exfalso
        exact hi_not hi_mem'
    simp [hL, hR]
  · -- Otherwise all coefficients vanish.
    have hL : (upOp (n := n) (basisPoly T)).coeff S = 0 := by
      rw [upOp_coeff]
      refine Finset.sum_eq_zero ?_
      intro i hi
      have : S.erase i ≠ T := by
        intro hEq
        have hiT : i ∉ T := by
          simpa [hEq] using (Finset.notMem_erase (a := i) (s := S))
        have : ∃ i : Fin n, i ∉ T ∧ S = insert i T := by
          refine ⟨i, hiT, ?_⟩
          have : insert i (S.erase i) = S := Finset.insert_erase hi
          have hrec : S = insert i (S.erase i) := by simpa using this.symm
          simpa [hEq] using hrec
        exact h this
      simp [basisPoly, this]
    have hR :
        (∑ j ∈ (Finset.univ.filter fun j : Fin n => j ∉ T), basisPoly (insert j T)).coeff S = 0 := by
      have hne : ∀ j : Fin n, j ∉ T → S ≠ insert j T := by
        intro j hjT hEq
        exact h ⟨j, hjT, hEq⟩
      have hcoeff :
          ((Finset.univ.filter fun j : Fin n => j ∉ T).sum fun j => basisPoly (insert j T)).coeff S =
            (Finset.univ.filter fun j : Fin n => j ∉ T).sum fun j =>
              (basisPoly (insert j T)).coeff S := by
        simp
      rw [hcoeff]
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hjT : j ∉ T := (Finset.mem_filter.1 hj).2
      have : S ≠ insert j T := hne j hjT
      simp only [basisPoly, this, ↓reduceIte]
    simp only [hL, hR]

/-! ### Surjectivity of harmonicOp and dimension formula -/

/-- `harmonicOp` maps pure degree `d + 1` into pure degree `d`. -/
lemma harmonicOp_image_pureDegree {n d : ℕ} :
    ∀ p ∈ pureDegreeSubmodule n (d + 1),
      harmonicOp p ∈ pureDegreeSubmodule n d := by
  intro p hp
  exact harmonicOp_hasPureDegree (Nat.zero_lt_succ d) p hp

/-- `harmonicOp` restricted to a linear map from pure degree `d + 1` to pure degree `d`. -/
noncomputable def harmonicOp_restrict_pureDegree (n d : ℕ) :
    pureDegreeSubmodule n (d + 1) →ₗ[ℝ] pureDegreeSubmodule n d :=
  (harmonicOp (n := n)).restrict (p := pureDegreeSubmodule n (d + 1))
    (q := pureDegreeSubmodule n d) harmonicOp_image_pureDegree

@[simp] lemma harmonicOp_restrict_pureDegree_val (n d : ℕ) (p : pureDegreeSubmodule n (d + 1)) :
    (harmonicOp_restrict_pureDegree n d p).1 = harmonicOp (n := n) p.1 := by
  rfl

@[simp] lemma harmonicOp_restrict_pureDegree_coe (n d : ℕ) (p : pureDegreeSubmodule n (d + 1)) :
    (harmonicOp_restrict_pureDegree n d p : MultilinearPoly n) = harmonicOp (n := n) p.1 := by
  rfl

lemma upOp_image_pureDegree {n d : ℕ} :
    ∀ p ∈ pureDegreeSubmodule n d, upOp (n := n) p ∈ pureDegreeSubmodule n (d + 1) := by
  classical
  intro p hp S hS
  -- If `S.card ≠ d+1`, then every `S.erase i` has card `≠ d`, so all summands vanish.
  have : ∀ i ∈ S, (S.erase i).card ≠ d := by
    intro i hi
    have hcard : (S.erase i).card = S.card - 1 := by
      simpa [Nat.succ_eq_add_one] using (Finset.card_erase_of_mem hi)
    have : S.card - 1 ≠ d := by
      intro h'
      have hpos : 1 ≤ S.card := by
        exact Nat.succ_le_iff.mp (Finset.card_pos.2 ⟨i, hi⟩)
      have : S.card = d + 1 := by
        simpa [Nat.add_comm] using (Nat.sub_eq_iff_eq_add hpos).1 h'
      exact hS this
    simpa [hcard] using this
  rw [upOp_coeff]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hpi : p.coeff (S.erase i) = 0 := hp (S.erase i) (this i hi)
  simp only [hpi]

/-- `upOp` restricted to a linear map from pure degree `d` to pure degree `d + 1`. -/
noncomputable def upOp_restrict_pureDegree (n d : ℕ) :
    pureDegreeSubmodule n d →ₗ[ℝ] pureDegreeSubmodule n (d + 1) :=
  (upOp (n := n)).restrict (p := pureDegreeSubmodule n d)
    (q := pureDegreeSubmodule n (d + 1)) upOp_image_pureDegree

@[simp] lemma upOp_restrict_pureDegree_val (n d : ℕ) (p : pureDegreeSubmodule n d) :
    (upOp_restrict_pureDegree n d p).1 = upOp (n := n) p.1 := by
  rfl

@[simp] lemma upOp_restrict_pureDegree_coe (n d : ℕ) (p : pureDegreeSubmodule n d) :
    (upOp_restrict_pureDegree n d p : MultilinearPoly n) = upOp (n := n) p.1 := by
  rfl

/-- The coefficient dot product `∑_{|S| = d} p_S q_S` on the pure degree `d` submodule. -/
noncomputable def dotPure (n d : ℕ) (p q : pureDegreeSubmodule n d) : ℝ :=
  ∑ S : {S : Finset (Fin n) // S.card = d}, (p.1.coeff S.1) * (q.1.coeff S.1)

lemma dotPure_comm {n d : ℕ} (p q : pureDegreeSubmodule n d) :
    dotPure n d p q = dotPure n d q p := by
  classical
  simp only [dotPure, mul_comm]

lemma dotPure_add_right {n d : ℕ} (p q r : pureDegreeSubmodule n d) :
    dotPure n d p (q + r) = dotPure n d p q + dotPure n d p r := by
  classical
  unfold dotPure
  simp only [Submodule.coe_add, coeff_add, mul_add, Finset.sum_add_distrib]

lemma dotPure_smul_right {n d : ℕ} (a : ℝ) (p q : pureDegreeSubmodule n d) :
    dotPure n d p (a • q) = a * dotPure n d p q := by
  classical
  unfold dotPure
  simp only [SetLike.val_smul, coeff_smul, mul_left_comm, Finset.mul_sum]

lemma dotPure_add_left {n d : ℕ} (p q r : pureDegreeSubmodule n d) :
    dotPure n d (p + q) r = dotPure n d p r + dotPure n d q r := by
  classical
  unfold dotPure
  simp only [Submodule.coe_add, coeff_add, add_mul, Finset.sum_add_distrib]

lemma dotPure_smul_left {n d : ℕ} (a : ℝ) (p q : pureDegreeSubmodule n d) :
    dotPure n d (a • p) q = a * dotPure n d p q := by
  classical
  unfold dotPure
  simp only [SetLike.val_smul, coeff_smul, mul_assoc, Finset.mul_sum]

/-- The linear map from pure degree `d` to its dual sending `p` to `q ↦ dotPure p q`. -/
noncomputable def toDualPure (n d : ℕ) :
    pureDegreeSubmodule n d →ₗ[ℝ] Module.Dual ℝ (pureDegreeSubmodule n d) where
  toFun p :=
    { toFun := fun q => dotPure n d q p
      map_add' := by
        intro q r
        simp only [dotPure_add_left]
      map_smul' := by
        intro a q
        simp only [dotPure_smul_left, RingHom.id_apply, smul_eq_mul] }
  map_add' p q := by
    ext r
    -- dotPure is linear in the second slot.
    simp only [dotPure_add_right, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
  map_smul' a p := by
    ext r
    simp only [dotPure_smul_right, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.smul_apply, smul_eq_mul]

lemma dotPure_self_nonneg {n d : ℕ} (p : pureDegreeSubmodule n d) :
    0 ≤ dotPure n d p p := by
  classical
  -- dotPure p p = ∑ S, (p.coeff S) * (p.coeff S) ≥ 0 termwise.
  unfold dotPure
  refine Finset.sum_nonneg ?_
  intro S _
  exact mul_self_nonneg _

lemma dotPure_eq_zero_of_self_eq_zero {n d : ℕ} (p : pureDegreeSubmodule n d)
    (h : dotPure n d p p = 0) : p = 0 := by
  classical
  -- From ∑ (coeff S)^2 = 0, deduce each coeff is 0.
  have hcoeff0 :
      ∀ S : {S : Finset (Fin n) // S.card = d}, p.1.coeff S.1 = 0 := by
    have hnonneg :
        ∀ S ∈ (Finset.univ : Finset {S : Finset (Fin n) // S.card = d}),
          0 ≤ (p.1.coeff S.1) ^ 2 := by
      intro S _; exact sq_nonneg _
    have hsum0 : (∑ S : {S : Finset (Fin n) // S.card = d}, (p.1.coeff S.1) ^ 2) = 0 := by
      simpa only [pow_two, dotPure] using h
    have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum0
    intro S
    have : (p.1.coeff S.1) ^ 2 = 0 := this S (by simp)
    have : p.1.coeff S.1 * p.1.coeff S.1 = 0 := by
      simpa only [mul_eq_zero, or_self, pow_two] using this
    exact mul_self_eq_zero.mp this
  -- Conclude p = 0 by ext on coefficients.
  apply Subtype.ext
  ext T
  by_cases hT : T.card = d
  · have : p.1.coeff T = 0 := by
      have hmem : (⟨T, hT⟩ : {S : Finset (Fin n) // S.card = d}) ∈ (Finset.univ : Finset {S : Finset (Fin n) // S.card = d}) := by
        simp only [Finset.mem_univ]
      simpa only using hcoeff0 ⟨T, hT⟩
    simp [this]
  · -- Off-degree coefficients are already 0 since p ∈ pureDegreeSubmodule.
    exact p.2 T hT

lemma toDualPure_injective (n d : ℕ) : Function.Injective (toDualPure n d) := by
  classical
  intro p q h
  have h0 : toDualPure n d (p - q) = 0 := by
    calc
      toDualPure n d (p - q) = toDualPure n d p - toDualPure n d q := by
        simpa only using (toDualPure n d).map_sub p q
      _ = 0 := by
        simp only [h, sub_self]
  have hdot : dotPure n d (p - q) (p - q) = 0 := by
    have := congrArg (fun φ => φ (p - q)) h0
    simpa only [toDualPure, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] using this
  have : p - q = 0 := dotPure_eq_zero_of_self_eq_zero (p := p - q) hdot
  exact sub_eq_zero.mp this

set_option maxHeartbeats 1000 in
lemma toDualPure_surjective_of_finiteDimensional {n d : ℕ} :
    Function.Surjective (toDualPure n d) := by
  classical
  -- The algebraic structure on the carrier is given explicitly: typeclass search does not reliably
  -- find it through the unfolding of `pureDegreeSubmodule`.
  let instAdd : AddCommGroup ↥(pureDegreeSubmodule n d) := (pureDegreeSubmodule n d).addCommGroup
  let instMod : Module ℝ ↥(pureDegreeSubmodule n d) := (pureDegreeSubmodule n d).module
  let : AddCommGroup ↥(pureDegreeSubmodule n d) := instAdd
  let : Module ℝ ↥(pureDegreeSubmodule n d) := instMod
  let instDiv : DivisionRing ℝ := inferInstance
  let instAddW : AddCommGroup (MultilinearPoly n) := inferInstance
  let instModW : Module ℝ (MultilinearPoly n) := inferInstance
  let instFDW : FiniteDimensional ℝ (MultilinearPoly n) := inferInstance
  -- Finite-dimensionality comes from the injective inclusion into `MultilinearPoly n`.
  have fdV : @FiniteDimensional ℝ ↥(pureDegreeSubmodule n d) instDiv instAdd instMod :=
    @FiniteDimensional.of_injective ℝ ↥(pureDegreeSubmodule n d) instDiv instAdd instMod
      (MultilinearPoly n) instAddW instModW (pureDegreeSubmodule n d).subtype
      (Submodule.subtype_injective (pureDegreeSubmodule n d)) instFDW
  let instAddDual : AddCommGroup (Module.Dual ℝ ↥(pureDegreeSubmodule n d)) := inferInstance
  let instModDual : Module ℝ (Module.Dual ℝ ↥(pureDegreeSubmodule n d)) := inferInstance
  let instField : Field ℝ := inferInstance
  let fdDual : FiniteDimensional ℝ (Module.Dual ℝ ↥(pureDegreeSubmodule n d)) :=
    @Subspace.instModuleDualFiniteDimensional ℝ ↥(pureDegreeSubmodule n d) instField instAdd instMod fdV
  have hdim :
      Module.finrank ℝ ↥(pureDegreeSubmodule n d) =
        Module.finrank ℝ (Module.Dual ℝ ↥(pureDegreeSubmodule n d)) := by
    exact
      (@Subspace.dual_finrank_eq ℝ ↥(pureDegreeSubmodule n d) instField instAdd instMod).symm
  exact
    (@LinearMap.injective_iff_surjective_of_finrank_eq_finrank ℝ
          ↥(pureDegreeSubmodule n d) instDiv instAdd instMod
          (Module.Dual ℝ ↥(pureDegreeSubmodule n d)) instAddDual instModDual
          fdV fdDual hdim (f := toDualPure n d)).1 (toDualPure_injective n d)

lemma dotPure_upOp_harmonicOp {n d : ℕ} (p : pureDegreeSubmodule n d)
    (q : pureDegreeSubmodule n (d + 1)) :
    dotPure n (d + 1) (upOp_restrict_pureDegree n d p) q =
      dotPure n d p (harmonicOp_restrict_pureDegree n d q) := by
  classical
  -- Expand both sides into double sums and reindex pairs `(S,i)` with `i ∈ S` to `(T,i)` with
  -- `T = S.erase i` (so `i ∉ T` and `S = insert i T`).
  unfold dotPure
  simp [upOp_restrict_pureDegree, harmonicOp_restrict_pureDegree, upOp_coeff, harmonicOp_coeff,
    Finset.sum_mul, Finset.mul_sum]
  -- As sigma-sums, the LHS runs over `(S,i)` with `S.card = d+1` and `i ∈ S`, the RHS over `(T,i)`
  -- with `T.card = d` and `i ∉ T`.
  let A : Finset (Sigma fun S : {S : Finset (Fin n) // S.card = d + 1} => Fin n) :=
    (Finset.univ : Finset {S : Finset (Fin n) // S.card = d + 1}).sigma fun S => S.1
  let B : Finset (Sigma fun T : {T : Finset (Fin n) // T.card = d} => Fin n) :=
    (Finset.univ : Finset {T : Finset (Fin n) // T.card = d}).sigma fun T =>
      (Finset.univ.filter fun i : Fin n => i ∉ T.1)
  have hA :
      (∑ S : {S : Finset (Fin n) // S.card = d + 1},
            ∑ i ∈ S.1, p.1.coeff (S.1.erase i) * q.1.coeff S.1) =
        ∑ x ∈ A, p.1.coeff (x.1.1.erase x.2) * q.1.coeff x.1.1 := by
    classical
    simp only [Finset.sum_sigma', A]
  have hB :
      (∑ T : {T : Finset (Fin n) // T.card = d},
            ∑ i : Fin n, if i ∈ T.1 then 0 else p.1.coeff T.1 * q.1.coeff (insert i T.1)) =
        ∑ y ∈ B, p.1.coeff y.1.1 * q.1.coeff (insert y.2 y.1.1) := by
    classical
    have inner :
        ∀ T : {T : Finset (Fin n) // T.card = d},
          (∑ i : Fin n, if i ∈ T.1 then 0 else p.1.coeff T.1 * q.1.coeff (insert i T.1)) =
            (Finset.univ.filter fun i : Fin n => i ∉ T.1).sum
              (fun i => p.1.coeff T.1 * q.1.coeff (insert i T.1)) := by
      intro T
      have hfilter :
          (Finset.univ.filter fun i : Fin n => i ∉ T.1).sum
              (fun i => p.1.coeff T.1 * q.1.coeff (insert i T.1)) =
            Finset.univ.sum fun i : Fin n =>
              if i ∉ T.1 then p.1.coeff T.1 * q.1.coeff (insert i T.1) else 0 := by
        simp only [Finset.sum_filter, ite_not]
      rw [hfilter]
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : i ∈ T.1 <;> simp only [hi, ↓reduceIte, not_true_eq_false, not_false_eq_true]
    have hRHS :
        (∑ y ∈ B, p.1.coeff y.1.1 * q.1.coeff (insert y.2 y.1.1)) =
          Finset.univ.sum (fun T : {T : Finset (Fin n) // T.card = d} =>
            (Finset.univ.filter fun i : Fin n => i ∉ T.1).sum
              (fun i => p.1.coeff T.1 * q.1.coeff (insert i T.1))) := by
      simp only [Finset.sum_sigma', B]
    rw [hRHS]
    change
        Finset.univ.sum (fun T : {T : Finset (Fin n) // T.card = d} =>
            ∑ i : Fin n, if i ∈ T.1 then 0 else p.1.coeff T.1 * q.1.coeff (insert i T.1)) =
          Finset.univ.sum (fun T : {T : Finset (Fin n) // T.card = d} =>
            (Finset.univ.filter fun i : Fin n => i ∉ T.1).sum
              (fun i => p.1.coeff T.1 * q.1.coeff (insert i T.1)))
    refine Finset.sum_congr rfl ?_
    intro T _
    simpa using inner T

  rw [hA, hB]
  classical
  -- The bijection `(S, i) ↦ (S.erase i, i)` between the index sets.
  refine Finset.sum_bij
    (fun x hxA =>
      (⟨⟨x.1.1.erase x.2, by
          have hxmem : x.2 ∈ x.1.1 := (Finset.mem_sigma.1 hxA).2
          simpa [x.1.2] using (Finset.card_erase_of_mem hxmem)⟩, x.2⟩ :
        Sigma fun T : {T : Finset (Fin n) // T.card = d} => Fin n))
    ?_ ?_ ?_ ?_
  · intro x hxA
    -- Image lies in `B`.
    have hxmem : x.2 ∈ x.1.1 := (Finset.mem_sigma.1 hxA).2
    refine Finset.mem_sigma.2 ?_
    refine ⟨by simp only [Finset.mem_univ], ?_⟩
    have : x.2 ∉ x.1.1.erase x.2 := by simp
    simp only [Finset.mem_erase, ne_eq, not_and, Finset.mem_filter, Finset.mem_univ,
      not_true_eq_false, IsEmpty.forall_iff, and_self]
  · intro x₁ hx₁ x₂ hx₂ hEq
    -- Injectivity.
    rcases x₁ with ⟨S₁, i₁⟩
    rcases x₂ with ⟨S₂, i₂⟩
    have hi₁ : i₁ ∈ S₁.1 := (Finset.mem_sigma.1 hx₁).2
    have hi₂ : i₂ ∈ S₂.1 := (Finset.mem_sigma.1 hx₂).2
    -- Compare second components.
    have hi : i₁ = i₂ := by
      simpa only using congrArg Sigma.snd hEq
    subst hi
    -- Compare erased sets.
    have hT : S₁.1.erase i₁ = S₂.1.erase i₁ := by
      simpa only using congrArg (fun z => z.1.1) hEq
    -- Reinsert.
    have hrec₁ : insert i₁ (S₁.1.erase i₁) = S₁.1 := Finset.insert_erase hi₁
    have hrec₂ : insert i₁ (S₂.1.erase i₁) = S₂.1 := Finset.insert_erase hi₂
    apply Sigma.ext
    · apply Subtype.ext
      simpa only [hrec₁, hrec₂] using congrArg (insert i₁) hT
    · rfl
  · intro y hyB
    -- Surjectivity: given `(T,i)` with `i ∉ T`, take `S = insert i T`.
    rcases Finset.mem_sigma.1 hyB with ⟨hT_univ, hiFilt⟩
    have hiNot : y.2 ∉ y.1.1 := by
      simpa only [B, Finset.mem_filter] using (Finset.mem_filter.1 hiFilt).2
    let S : {S : Finset (Fin n) // S.card = d + 1} :=
      ⟨insert y.2 y.1.1, by
        simpa only [y.1.2] using (Finset.card_insert_of_notMem hiNot)⟩
    refine ⟨⟨S, y.2⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.2 ?_
      refine ⟨by simp only [Finset.mem_univ], ?_⟩
      simp only [Finset.mem_insert, true_or, S]
    · have herase : (insert y.2 y.1.1).erase y.2 = y.1.1 := Finset.erase_insert hiNot
      apply Sigma.ext
      · apply Subtype.ext
        simp [S, herase]
      · rfl
  · intro x hxA
    -- Summand preservation.
    have hxmem : x.2 ∈ x.1.1 := (Finset.mem_sigma.1 hxA).2
    have hrec : insert x.2 (x.1.1.erase x.2) = x.1.1 := Finset.insert_erase hxmem
    simp only [hrec]

lemma dualMap_toDualPure_harmonicOp {n d : ℕ} (p : pureDegreeSubmodule n d) :
    (harmonicOp_restrict_pureDegree n d).dualMap (toDualPure n d p) =
      toDualPure n (d + 1) (upOp_restrict_pureDegree n d p) := by
  classical
  ext q
  -- LHS = dotPure_d (harmonicOp q) p; RHS = dotPure_{d+1} q (upOp p).
  change
      dotPure n d ((harmonicOp_restrict_pureDegree n d) q) p =
        dotPure n (d + 1) q ((upOp_restrict_pureDegree n d) p)
  have h := dotPure_upOp_harmonicOp (n := n) (d := d) p q
  calc
    dotPure n d ((harmonicOp_restrict_pureDegree n d) q) p
        = dotPure n d p ((harmonicOp_restrict_pureDegree n d) q) := by
            simp only [dotPure_comm]
    _ = dotPure n (d + 1) ((upOp_restrict_pureDegree n d) p) q := by
            simpa only using h.symm
    _ = dotPure n (d + 1) q ((upOp_restrict_pureDegree n d) p) := by
            simp only [dotPure_comm]

lemma card_univ_filter_not_mem {n : ℕ} (T : Finset (Fin n)) :
    (Finset.univ.filter fun i : Fin n => i ∉ T).card = n - T.card := by
  classical
  have hEq : (Finset.univ.filter fun i : Fin n => i ∈ T) = T := by
    ext i
    simp only [Finset.filter_univ_mem]
  have hadd :
      (Finset.univ.filter fun i : Fin n => i ∈ T).card +
          (Finset.univ.filter fun i : Fin n => i ∉ T).card =
        (Finset.univ : Finset (Fin n)).card := by
    simpa using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => i ∈ T))
  have huniv : (Finset.univ : Finset (Fin n)).card = n := by
    simp
  have : T.card + (Finset.univ.filter fun i : Fin n => i ∉ T).card = n := by
    simpa [hEq, huniv] using hadd
  exact Nat.eq_sub_of_add_eq (by simpa [Nat.add_comm] using this)

/-- For `2(d+1) ≤ n`, `harmonicOp` maps pure degree `d + 1` onto pure degree `d`.

The case `d = 0` has an explicit preimage. For `d = m ≥ 1`, write `D` for `harmonicOp` and `U`
for `upOp` between consecutive pure degrees. On pure degree `m`,
`D ∘ U = U ∘ D + (n - 2m) · id`; pairing with `dotPure` and using adjointness,
`⟨r, DU r⟩ = |D r|² + (n - 2m) |r|²`, so `D ∘ U` is injective, hence surjective, and therefore `D`
is surjective. -/
lemma harmonicOp_restrict_pureDegree_surjective {n d : ℕ} (hdn : 2 * (d + 1) ≤ n) :
    Function.Surjective (harmonicOp_restrict_pureDegree n d) := by
  classical
  -- We show `range (D ∘ U) = ⊤`, hence `range D = ⊤`, where
  -- `U : V_d → V_{d+1}` is `upOp_restrict_pureDegree` and
  -- `D : V_{d+1} → V_d` is `harmonicOp_restrict_pureDegree`.
  cases d with
  | zero =>
      intro q
      have hn : 0 < n := by omega
      let i0 : Fin n := ⟨0, hn⟩
      let a : ℝ := q.1.coeff (∅ : Finset (Fin n))
      -- Degree 0 elements are scalar multiples of `basisPoly ∅`.
      have hqrepr : q.1 = a • basisPoly (∅ : Finset (Fin n)) := by
        ext T
        by_cases hT : T = (∅ : Finset (Fin n))
        · subst hT
          simp only [basisPoly, coeff_smul, ↓reduceIte, mul_one, a]
        · have hcard : T.card ≠ 0 := by
            intro h0
            exact hT (Finset.card_eq_zero.mp h0)
          have hq0 : q.1.coeff T = 0 := q.2 T hcard
          simp only [hq0, basisPoly, coeff_smul, hT, ↓reduceIte, mul_zero, a]
      refine ⟨⟨a • basisPoly ({i0} : Finset (Fin n)), ?_⟩, ?_⟩
      · -- The chosen preimage is pure degree 1.
        have hb : hasPureDegree (basisPoly ({i0} : Finset (Fin n))) 1 := by
          simpa using (basisPoly_hasPureDegree (n := n) ({i0} : Finset (Fin n)))
        intro S hS
        simp only [hasPureDegree, ne_eq] at hb
        simp only [coeff_smul, hb S hS, mul_zero]
      · -- Compute `harmonicOp (basisPoly {i0}) = basisPoly ∅`, and scale by `a`.
        apply Subtype.ext
        -- Unfold the restriction and use the explicit formula on a singleton.
        change harmonicOp (a • basisPoly ({i0} : Finset (Fin n))) = q.1
        calc
          harmonicOp (a • basisPoly ({i0} : Finset (Fin n))) =
              a • harmonicOp (basisPoly ({i0} : Finset (Fin n))) := by
                simp
          _ = a • basisPoly (∅ : Finset (Fin n)) := by
                -- `harmonicOp (basisPoly {i0}) = basisPoly ({i0}.erase i0) = basisPoly ∅`.
                rw [harmonicOp_basisPoly]
                simp
          _ = q.1 := by
                simp [hqrepr]
  | succ d =>
      -- Positive degree: the commutator identity makes `D ∘ U` injective, hence surjective.
      let m : ℕ := d.succ
      have h2m : 2 * m ≤ n := by omega
      let U : pureDegreeSubmodule n m →ₗ[ℝ] pureDegreeSubmodule n (m + 1) :=
        upOp_restrict_pureDegree n m
      let D : pureDegreeSubmodule n (m + 1) →ₗ[ℝ] pureDegreeSubmodule n m :=
        harmonicOp_restrict_pureDegree n m
      let Dprev : pureDegreeSubmodule n m →ₗ[ℝ] pureDegreeSubmodule n d :=
        harmonicOp_restrict_pureDegree n d
      let Uprev : pureDegreeSubmodule n d →ₗ[ℝ] pureDegreeSubmodule n m :=
        upOp_restrict_pureDegree n d
      let DU : pureDegreeSubmodule n m →ₗ[ℝ] pureDegreeSubmodule n m := D.comp U
      let UD : pureDegreeSubmodule n m →ₗ[ℝ] pureDegreeSubmodule n m := Uprev.comp Dprev
      let c : ℝ := (n - 2 * m : ℕ)
      have hcpos : 0 < c := by
        -- From `2*(m+1) ≤ n`, we get `2*m+2 ≤ n`, hence `2 ≤ n - 2*m`.
        have : 2 ≤ n - 2 * m := by omega
        exact (Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) this))
      -- Commutator on pure degree `m`: `D ∘ U = Uprev ∘ Dprev + c·id`.
      have hcomm : DU = UD + c • LinearMap.id := by
        ext p T
        by_cases hT : T.card = m
        · -- On degree `m` coefficients we can compute `DU` and `UD` explicitly and compare.
          let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i ∉ T
          have hDU :
              (DU p).1.coeff T =
                (I.card : ℝ) * p.1.coeff T +
                  ∑ i ∈ I, ∑ j ∈ T, p.1.coeff (insert i (T.erase j)) := by
            -- Expand `harmonicOp (upOp p)` coefficientwise.
            let expr : Fin n → ℝ :=
              fun i => ∑ j ∈ (insert i T), p.1.coeff ((insert i T).erase j)
            have h0 :
                (DU p).1.coeff T = ∑ i : Fin n, if i ∈ T then 0 else expr i := by
              simp [DU, D, U, expr, harmonicOp_restrict_pureDegree, upOp_restrict_pureDegree, harmonicOp_coeff,
                upOp_coeff]
            -- Restrict the outer sum to `i ∉ T`.
            have h1 :
                (∑ i : Fin n, if i ∈ T then 0 else expr i) = ∑ i ∈ I, expr i := by
              classical
              have :
                  (Finset.univ.sum fun i : Fin n => if i ∈ T then 0 else expr i) =
                    Finset.univ.sum fun i : Fin n => if i ∉ T then expr i else 0 := by
                refine Finset.sum_congr rfl ?_
                intro i _
                by_cases hi : i ∈ T <;> simp [hi]
              simpa [I] using
                this.trans
                  (by
                    simp [Finset.sum_filter])
            -- Split the inner sum over `insert i T`.
            have h2 :
                (∑ i ∈ I, expr i) =
                  ∑ i ∈ I, (p.1.coeff T + ∑ j ∈ T, p.1.coeff (insert i (T.erase j))) := by
              classical
              refine Finset.sum_congr rfl ?_
              intro i hiI
              have hiI' : i ∈ (Finset.univ.filter fun i : Fin n => i ∉ T) := by
                simpa only [Finset.mem_filter, Finset.mem_univ, true_and, I] using hiI
              have hiT : i ∉ T := (Finset.mem_filter.1 hiI').2
              -- Compute the sum over `insert i T` by splitting off the `i` term.
              have hsum :
                  expr i =
                    p.1.coeff T + ∑ j ∈ T, p.1.coeff (insert i (T.erase j)) := by
                have hrewrite :
                    ∑ j ∈ T, p.1.coeff ((insert i T).erase j) =
                      ∑ j ∈ T, p.1.coeff (insert i (T.erase j)) := by
                  refine Finset.sum_congr rfl ?_
                  intro j hjT
                  have hij : i ≠ j := by
                    exact (ne_of_mem_of_not_mem hjT hiT).symm
                  simp only [Finset.erase_insert_of_ne hij]
                simp only [hiT, not_false_eq_true, Finset.sum_insert, Finset.erase_insert hiT, hrewrite, expr]
              simp only [hsum]
            -- Distribute the outer sum.
            calc
              (DU p).1.coeff T
                  = ∑ i ∈ I, (p.1.coeff T + ∑ j ∈ T, p.1.coeff (insert i (T.erase j))) := by
                      simp only [h0, h1, h2]
              _ =
                  (I.card : ℝ) * p.1.coeff T +
                    ∑ i ∈ I, ∑ j ∈ T, p.1.coeff (insert i (T.erase j)) := by
                      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hUD :
              (UD p).1.coeff T =
                (T.card : ℝ) * p.1.coeff T +
                  ∑ i ∈ I, ∑ j ∈ T, p.1.coeff (insert i (T.erase j)) := by
            -- Expand `upOp (harmonicOp p)` coefficientwise.
            have h0 :
                (UD p).1.coeff T =
                  ∑ j ∈ T, ∑ i : Fin n, if (¬ i = j ∧ i ∈ T) then 0 else p.1.coeff (insert i (T.erase j)) := by
              have hUDval : (UD p).1 = upOp (n := n) (harmonicOp (n := n) p.1) := by
                simp only [Nat.succ_eq_add_one, LinearMap.comp_apply, upOp_restrict_pureDegree_val,
                  harmonicOp_restrict_pureDegree_val, UD, Uprev, Dprev, m]
              simp only [hUDval, upOp_coeff, harmonicOp_coeff, Finset.mem_erase, ne_eq]
            -- For each `j ∈ T`, split the inner sum into the `i = j` contribution and the
            -- `i ∉ T` contributions.
            have h1 :
                (∑ j ∈ T, ∑ i : Fin n, if (¬ i = j ∧ i ∈ T) then 0 else p.1.coeff (insert i (T.erase j))) =
                  ∑ j ∈ T, (p.1.coeff T + ∑ i ∈ I, p.1.coeff (insert i (T.erase j))) := by
              classical
              refine Finset.sum_congr rfl ?_
              intro j hjT
              have hjI : j ∉ I := by
                simp [I, hjT]
              have hfilterEq :
                  (Finset.univ.filter fun i : Fin n => ¬ (¬ i = j ∧ i ∈ T)) = insert j I := by
                classical
                ext i
                by_cases hij : i = j
                · subst hij
                  simp [I, hjT]
                · -- If `i ≠ j`, then `i ∉ T.erase j` iff `i ∉ T`.
                  have : ¬ (¬ i = j ∧ i ∈ T) ↔ i ∉ T := by
                    by_cases hiT : i ∈ T <;> simp [hij, hiT]
                  simp [I, hij]
              have hsum :
                  (∑ i : Fin n, if (¬ i = j ∧ i ∈ T) then 0 else p.1.coeff (insert i (T.erase j))) =
                    p.1.coeff T + ∑ i ∈ I, p.1.coeff (insert i (T.erase j)) := by
                have :
                    (∑ i : Fin n, if (¬ i = j ∧ i ∈ T) then 0 else p.1.coeff (insert i (T.erase j))) =
                      (Finset.univ.filter fun i : Fin n => ¬ (¬ i = j ∧ i ∈ T)).sum
                        (fun i : Fin n => p.1.coeff (insert i (T.erase j))) := by
                  classical
                  have :
                      (Finset.univ.sum fun i : Fin n =>
                          if (¬ i = j ∧ i ∈ T) then 0 else p.1.coeff (insert i (T.erase j))) =
                        Finset.univ.sum fun i : Fin n =>
                          if ¬ (¬ i = j ∧ i ∈ T) then p.1.coeff (insert i (T.erase j)) else 0 := by
                    refine Finset.sum_congr rfl ?_
                    intro i _
                    by_cases hi : (¬ i = j ∧ i ∈ T) <;> simp [hi]
                  simpa [Finset.sum_filter] using this.trans
                    (by
                      simp)
                rw [this, hfilterEq]
                simp only [hjI, not_false_eq_true, Finset.sum_insert, Finset.insert_erase hjT]
              simp only [hsum]
            -- Distribute the `T`-sum and swap the double sum.
            have hswap :
                (∑ j ∈ T, ∑ i ∈ I, p.1.coeff (insert i (T.erase j))) =
                  ∑ i ∈ I, ∑ j ∈ T, p.1.coeff (insert i (T.erase j)) := by
              simpa using
                (Finset.sum_comm (s := T) (t := I)
                  (f := fun j i => p.1.coeff (insert i (T.erase j))))
            calc
              (UD p).1.coeff T
                  = ∑ j ∈ T, (p.1.coeff T + ∑ i ∈ I, p.1.coeff (insert i (T.erase j))) := by
                      simp [h0, h1]
              _ =
                  (T.card : ℝ) * p.1.coeff T +
                    ∑ j ∈ T, ∑ i ∈ I, p.1.coeff (insert i (T.erase j)) := by
                      simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              _ =
                  (T.card : ℝ) * p.1.coeff T +
                    ∑ i ∈ I, ∑ j ∈ T, p.1.coeff (insert i (T.erase j)) := by
                      simp [hswap]
          have hcardI : (I.card : ℝ) = (n - m : ℝ) := by
            have hNat : I.card = n - T.card := by
              simpa [I] using card_univ_filter_not_mem (n := n) T
            have hNat' : I.card = n - m := by
              simpa [hT] using hNat
            have hmle : m ≤ n := by omega
            have hcast : (I.card : ℝ) = ((n - m : ℕ) : ℝ) :=
              congrArg (fun k : ℕ => (k : ℝ)) hNat'
            simpa [Nat.cast_sub hmle] using hcast
          have hNm : (n - m : ℝ) = (m : ℝ) + c := by
            have hc :
                c = (n : ℝ) - ((2 * m : ℕ) : ℝ) := by
              have : ((n - 2 * m : ℕ) : ℝ) = (n : ℝ) - ((2 * m : ℕ) : ℝ) :=
                Nat.cast_sub h2m
              simpa [c] using this
            -- `n - m = m + (n - 2m)`
            simp only [hc, Nat.cast_mul, Nat.cast_ofNat]
            ring
          have : (DU p).1.coeff T = (UD p).1.coeff T + c * p.1.coeff T := by
            -- Cancel the common double sum term and compare the scalar coefficients.
            rw [hDU, hUD, hT, hcardI, hNm]
            ring
          simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
            LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_add, SetLike.val_smul,
            coeff_add, coeff_smul] using this
        · -- Off-degree coefficients are 0 on both sides since everything stays in pure degree `m`.
          have hcard : T.card ≠ m := by
            exact hT
          have hp0 : p.1.coeff T = 0 := p.2 T (by simpa [m] using hcard)
          have hDU0 : (DU p).1.coeff T = 0 := (DU p).2 T (by simpa [m] using hcard)
          have hUD0 : (UD p).1.coeff T = 0 := (UD p).2 T (by simpa [m] using hcard)
          simp only [hDU0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
            Submodule.coe_add, SetLike.val_smul, coeff_add, hUD0, coeff_smul, hp0, mul_zero,
            add_zero]
      -- If `DU r = 0`, then `0 = ⟨r, DU r⟩ = |D r|² + c |r|²` forces `r = 0`.
      have hDU_inj : Function.Injective DU := by
        intro p q hpq
        have h0 : DU (p - q) = 0 := by
          calc
            DU (p - q) = DU p - DU q := by
              simp
            _ = 0 := by
              calc
                DU p - DU q = DU q - DU q := by simp only [hpq]
                _ = 0 := by exact sub_self (DU q)
        set r : pureDegreeSubmodule n m := p - q
        have hr0 : DU r = 0 := by simpa [r] using h0
        have hdot0 : dotPure n m r (DU r) = 0 := by
          simp [hr0, dotPure]
        have hdot :
            dotPure n m r (DU r) =
              dotPure n m r (UD r) + c * dotPure n m r r := by
          have : DU r = UD r + c • r := by
            simpa [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] using
              congrArg (fun f => f r) hcomm
          rw [this, dotPure_add_right, dotPure_smul_right]
        have hUDdot :
            dotPure n m r (UD r) = dotPure n d (Dprev r) (Dprev r) := by
          have := dotPure_upOp_harmonicOp (n := n) (d := d) (p := Dprev r) (q := r)
          have h1 :
              dotPure n m (Uprev (Dprev r)) r = dotPure n d (Dprev r) (Dprev r) := by
            simpa [Uprev, Dprev, m, Nat.succ_eq_add_one] using this
          simpa [UD, dotPure_comm] using h1
        have hsum :
            dotPure n d (Dprev r) (Dprev r) + c * dotPure n m r r = 0 := by
          have hdot0' : dotPure n m r (UD r) + c * dotPure n m r r = 0 := by
            calc
              dotPure n m r (UD r) + c * dotPure n m r r = dotPure n m r (DU r) := (Eq.symm hdot)
              _ = 0 := hdot0
          simpa [hUDdot] using hdot0'
        have hnonneg1 : 0 ≤ dotPure n d (Dprev r) (Dprev r) :=
          dotPure_self_nonneg (n := n) (d := d) (Dprev r)
        have hnonneg2 : 0 ≤ c * dotPure n m r r := by
          have : 0 ≤ dotPure n m r r := dotPure_self_nonneg (n := n) (d := m) r
          exact mul_nonneg (le_of_lt hcpos) this
        have hparts := (add_eq_zero_iff_of_nonneg hnonneg1 hnonneg2).1 hsum
        have hrself0 : dotPure n m r r = 0 := by
          have hc0 : c ≠ 0 := ne_of_gt hcpos
          exact (mul_eq_zero.mp hparts.2).resolve_left hc0
        have hr0' : r = 0 := dotPure_eq_zero_of_self_eq_zero (n := n) (d := m) r hrself0
        have : p - q = 0 := by simpa [r] using hr0'
        exact sub_eq_zero.mp this
      have hDU_surj : Function.Surjective DU := by
        -- `DU` is an endomorphism; in finite dimensions, injective iff surjective.
        let V : Type := ↥(pureDegreeSubmodule n m)
        let instDiv : DivisionRing ℝ := inferInstance
        let instAddV : AddCommGroup V := (pureDegreeSubmodule n m).addCommGroup
        let instModV : Module ℝ V := (pureDegreeSubmodule n m).module
        let instAddW : AddCommGroup (MultilinearPoly n) := inferInstance
        let instModW : Module ℝ (MultilinearPoly n) := inferInstance
        let instFDW : FiniteDimensional ℝ (MultilinearPoly n) := inferInstance
        have fdV : @FiniteDimensional ℝ V instDiv instAddV instModV :=
          @FiniteDimensional.of_injective ℝ V instDiv instAddV instModV (MultilinearPoly n) instAddW
            instModW (pureDegreeSubmodule n m).subtype
            (Submodule.subtype_injective (pureDegreeSubmodule n m)) instFDW
        exact (@LinearMap.injective_iff_surjective ℝ V instDiv instAddV instModV fdV (f := DU)).1 hDU_inj
      have hrangeDU : LinearMap.range DU = ⊤ := LinearMap.range_eq_top.2 hDU_surj
      have hrangeD : LinearMap.range D = ⊤ := by
        apply top_le_iff.mp
        intro y _
        have hy : y ∈ LinearMap.range DU := by simp [hrangeDU]
        exact (LinearMap.range_comp_le_range U D) hy
      exact LinearMap.range_eq_top.1 hrangeD

/-- For `2(d+1) ≤ n`, the images under `harmonicOp` of the basis polynomials of pure degree
`d + 1` span the pure degree `d` submodule. This follows from
`harmonicOp_restrict_pureDegree_surjective`. -/
lemma harmonicOp_image_spans_pureDegree {n d : ℕ} (hdn : 2 * (d + 1) ≤ n) :
    Submodule.span ℝ (Set.range (fun S : {S : Finset (Fin n) // S.card = d + 1} =>
      harmonicOp (basisPoly S.1))) = pureDegreeSubmodule n d := by
  classical
  have hsurj : Function.Surjective (harmonicOp_restrict_pureDegree n d) :=
    harmonicOp_restrict_pureDegree_surjective (n := n) (d := d) hdn
  have hrange : LinearMap.range (harmonicOp_restrict_pureDegree n d) = ⊤ :=
    LinearMap.range_eq_top.2 hsurj
  apply le_antisymm
  · -- LHS ≤ pureDegreeSubmodule n d: each generator is pure degree d.
    refine Submodule.span_le.2 ?_
    rintro _ ⟨S, rfl⟩
    have hb : hasPureDegree (basisPoly S.1) (d + 1) := by
      simpa [S.2] using (basisPoly_hasPureDegree (n := n) S.1)
    exact harmonicOp_hasPureDegree (n := n) (d := d + 1) (by omega) _ hb
  · -- pureDegreeSubmodule n d ≤ span: use surjectivity and expand a preimage in the basis.
    intro q hq
    obtain ⟨p, hp⟩ := hsurj ⟨q, hq⟩
    have hval : harmonicOp p.1 = q := by
      simpa using congrArg Subtype.val hp
    -- Expand `p` in the `basisPoly` basis and apply `harmonicOp`.
    have hrepr := pureDegree_repr_basisPoly n (d + 1) p.1 p.2
    -- `q = harmonicOp p` is a linear combination of the generators.
    have : q ∈ Submodule.span ℝ (Set.range (fun S : {S : Finset (Fin n) // S.card = d + 1} =>
        harmonicOp (basisPoly S.1))) := by
      have : harmonicOp p.1 =
          Finset.univ.sum (fun S : {S : Finset (Fin n) // S.card = d + 1} =>
            (p.1.coeff S.1) • harmonicOp (basisPoly S.1)) := by
        calc
          harmonicOp p.1 =
              harmonicOp
                (Finset.univ.sum fun S : {S : Finset (Fin n) // S.card = d + 1} =>
                  (p.1.coeff S.1) • basisPoly S.1) := by
                    simpa only [map_sum, map_smul] using
                      congrArg (fun r => harmonicOp (n := n) r) hrepr
          _ =
              Finset.univ.sum fun S : {S : Finset (Fin n) // S.card = d + 1} =>
                harmonicOp ((p.1.coeff S.1) • basisPoly S.1) := by
                    simp only [map_sum, map_smul]
          _ =
              Finset.univ.sum fun S : {S : Finset (Fin n) // S.card = d + 1} =>
                (p.1.coeff S.1) • harmonicOp (basisPoly S.1) := by
                    simp only [map_smul]
      rw [← hval, this]
      refine Submodule.sum_mem (Submodule.span ℝ (Set.range (fun S : {S : Finset (Fin n) // S.card = d + 1} =>
        harmonicOp (basisPoly S.1)))) ?_
      intro S _
      exact
        Submodule.smul_mem
          (Submodule.span ℝ (Set.range (fun S : {S : Finset (Fin n) // S.card = d + 1} =>
            harmonicOp (basisPoly S.1))))
          (p.1.coeff S.1) (Submodule.subset_span ⟨S, rfl⟩)
    exact this

/-- For `2(d+1) ≤ n`, every `q` of pure degree `d` is `harmonicOp p` for some `p` of pure degree
`d + 1`. -/
lemma harmonicOp_surjective_pureDegree {n d : ℕ} (hdn : 2 * (d + 1) ≤ n) :
    ∀ q ∈ pureDegreeSubmodule n d,
      ∃ p ∈ pureDegreeSubmodule n (d + 1), harmonicOp p = q := by
  classical
  intro q hq
  have hsurj : Function.Surjective (harmonicOp_restrict_pureDegree n d) :=
    harmonicOp_restrict_pureDegree_surjective (n := n) (d := d) hdn
  obtain ⟨p, hp⟩ := hsurj ⟨q, hq⟩
  refine ⟨p.1, p.2, ?_⟩
  simpa using congrArg Subtype.val hp

/-- The constant polynomial 1 is harmonic (harmonicOp maps it to 0). -/
lemma one_mem_harmonicSubmodule (n : ℕ) :
    basisPoly (∅ : Finset (Fin n)) ∈ harmonicSubmodule n := by
  simp only [harmonicSubmodule, LinearMap.mem_ker]
  ext T
  simp only [harmonicOp, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hiT
  · rfl
  · -- insert i T ≠ ∅ since it contains i
    have hne : insert i T ≠ ∅ := by simp
    simp only [basisPoly, hne, ↓reduceIte]

/-- Every polynomial of pure degree 0 is constant, hence harmonic: harmonic ∩ pure degree 0 equals
pure degree 0. -/
lemma harmonic_pureDegree_zero (n : ℕ) :
    harmonicSubmodule n ⊓ pureDegreeSubmodule n 0 = pureDegreeSubmodule n 0 := by
  apply le_antisymm
  · exact inf_le_right
  · intro p hp
    refine ⟨?_, hp⟩
    -- p is pure degree 0, so every nonempty coefficient is 0; hence harmonicOp p = 0.
    simp only [harmonicSubmodule]
    ext T
    rw [harmonicOp_coeff]
    refine Finset.sum_eq_zero ?_
    intro i _
    by_cases hiT : i ∈ T
    · simp only [hiT, ↓reduceIte]
    · have hne : insert i T ≠ ∅ := by simp
      have hcard : (insert i T).card ≠ 0 := by
        intro h0
        exact hne (Finset.card_eq_zero.mp h0)
      have hp0 : p.coeff (insert i T) = 0 := hp (insert i T) hcard
      simp only [hiT, ↓reduceIte, hp0]

/-- Dimension of harmonic ∩ pure degree 0 is 1. -/
lemma finrank_harmonic_pureDegree_zero (n : ℕ) :
    Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n 0) = 1 := by
  rw [harmonic_pureDegree_zero]
  -- pureDegreeSubmodule n 0 has dimension C(n,0) = 1
  have h := finrank_pureDegreeSubmodule n 0
  simp only [Nat.choose_zero_right] at h
  exact h

end MultilinearPoly
end Slice
