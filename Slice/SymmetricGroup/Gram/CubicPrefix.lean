import Slice.SymmetricGroup.Gram.CubicAvoidance

/-!
# Restricting a cubic to a prefix matching

For a coefficient array `a` of degree 3 on `S_n` and a prefix matching `π(R) = V` of `s` pairs,
`cubic_prefix_restriction_eq` writes the restriction `π ↦ f(prefixExtendPermutation R V π)` of
`f = coefficientRepresentation a` as a sum of four parts on `S_{n-s}`, sorted by how many of the
three coordinates of a monomial lie in the prefix:

* none: the avoiding part `coefficientAvoidance a R V`;
* one: the quadratic `cubicContainingQuadratic a R V`;
* two: the linear statistic `π ↦ ∑_x cubicContainingLinearMatrix a R V x (π x)`;
* three: the constant `cubicFixedPart a R V`.

The file then bounds the degree-2 part of the containing quadratic by `8s` times the singleton
analytic influences of `a` (`exists_cubic_containing_quadratic_top_le`), bounds the degree-3 layer
of the avoiding part (`cubic_avoidance_top_layer_le`), and combines these with
`exists_cubic_avoidance_quadratic_layer_le` into a decomposition of the restriction as a
controlled part plus a function of degree `≤ 1` (`exists_cubic_restriction_high_part_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- `coefficientRepresentation a π = ∑_S rawCoefficient a S (π ∘ S)`, the sum over all maps
`S : Fin d → Fin n`, with `rawCoefficient` vanishing on non-injective maps. -/
theorem coefficientRepresentation_raw_source_sum {d n : ℕ} (a : CoefficientArray d n)
    (π : Equiv.Perm (Fin n)) :
    coefficientRepresentation a π =
      ∑ S : Fin d → Fin n, rawCoefficient a S (fun q => π (S q)) := by
  classical
  have ht (S : OrderedTuple d n) :
      (∑ T : OrderedTuple d n, a S T*permMonomial S T π) =
        rawCoefficient a S.val (fun q => π (S.val q)) := by
    let Q : OrderedTuple d n := ⟨fun q => π (S.val q),π.injective.comp S.property⟩
    have heq (T : OrderedTuple d n) : (∀ q, π (S.val q)=T.val q) ↔ T=Q := by
      constructor
      · intro h
        exact Subtype.ext (funext (fun q => (h q).symm))
      · rintro rfl q
        rfl
    simp only [permMonomial,heq,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    have hQ : Function.Injective (fun q => π (S.val q)) := π.injective.comp S.property
    rw [rawCoefficient,dite_eq_left S.property,dite_eq_left hQ]
    rfl
  unfold coefficientRepresentation
  simp_rw [ht]
  change (∑ S : {S : Fin d → Fin n // Function.Injective S},
    rawCoefficient a S.val (fun q => π (S.val q))) = _
  rw [← sum_subtype (s := (univ : Finset (Fin d → Fin n)).filter Function.Injective)
    (by simp) (fun S => rawCoefficient a S (fun q => π (S q))),sum_filter]
  apply sum_congr rfl
  intro S hS
  by_cases h : Function.Injective S <;> simp [rawCoefficient,h]

/-- The case `d = 3` of `coefficientRepresentation_raw_source_sum`, written as a triple sum. -/
theorem cubic_representation_raw_sum {n : ℕ} (a : CoefficientArray 3 n)
    (π : Equiv.Perm (Fin n)) :
    coefficientRepresentation a π =
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, rawCoefficient a ![x,y,z] ![π x,π y,π z] := by
  classical
  have hexpand (f : (Fin 3 → Fin n) → ℝ) :
      (∑ S : Fin 3 → Fin n, f S) = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, f ![x,y,z] := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 3 => Fin n))]
    simp only [Fintype.sum_prod_type,Fin.consEquiv,Equiv.coe_fn_mk]
    apply sum_congr rfl
    intro x hx
    rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin n)).symm]
    simp only [Fintype.sum_prod_type]
    rfl
  rw [coefficientRepresentation_raw_source_sum,hexpand]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro z hz
  congr 1
  funext q
  fin_cases q <;> rfl

/-- The degree-2 array on `S_{n-s}` collecting the monomials of `a` with exactly one coordinate in
the prefix: `3 ∑_i a((R i, U S), (V i, U' T))`, where `U`, `U'` embed the complements of `R`, `V`.
The factor `3` counts the three positions of the prefix coordinate, which agree for coordinate
symmetric `a`. -/
def cubicContainingQuadratic {s n : ℕ} (a : CoefficientArray 3 n) (R V : OrderedTuple s n) :
    CoefficientArray 2 (n-s) := fun S T =>
  3*∑ i : Fin s, rawCoefficient a
    (Fin.cons (R.val i) (fun q => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S.val q)))
    (Fin.cons (V.val i) (fun q => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T.val q)))

/-- The defining formula of `cubicContainingQuadratic` extends to `rawCoefficient` on all pairs of
maps `Fin 2 → Fin (n-s)`. -/
theorem rawCoefficient_cubicContainingQuadratic {s n : ℕ} (a : CoefficientArray 3 n)
    (R V : OrderedTuple s n) (S T : Fin 2 → Fin (n-s)) :
    rawCoefficient (cubicContainingQuadratic a R V) S T =
      3*∑ i : Fin s, rawCoefficient a
        (Fin.cons (R.val i) (fun q => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S q)))
        (Fin.cons (V.val i) (fun q => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T q))) := by
  classical
  have hbad (A : OrderedTuple s n) (P : Fin 2 → Fin (n-s)) (hP : ¬Function.Injective P) (i : Fin s) :
      ¬Function.Injective (Fin.cons (A.val i)
        (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (P q)) : Fin 3 → Fin n) := by
    intro h
    apply hP
    intro x y hxy
    have ht := (Fin.cons_injective_iff.mp h).2
    exact ht (congrArg (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩) hxy)
  by_cases hS : Function.Injective S <;> by_cases hT : Function.Injective T
  · rw [rawCoefficient,dite_eq_left hS,dite_eq_left hT]
    rfl
  · rw [rawCoefficient,dite_eq_left hS,dite_eq_right hT]
    symm
    suffices (∑ i : Fin s, rawCoefficient a
      (Fin.cons (R.val i) (fun q => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S q)))
      (Fin.cons (V.val i) (fun q => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T q))))=0 by rw [this,mul_zero]
    apply sum_eq_zero
    intro i hi
    by_cases hR : Function.Injective (Fin.cons (R.val i)
      (fun q => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S q)) : Fin 3 → Fin n) <;>
      simp only [rawCoefficient,hR,hbad V T hT i,dite_true,dite_false]
  · rw [rawCoefficient,dite_eq_right hS]
    simp only [rawCoefficient,dite_eq_right (hbad R S hS _),sum_const_zero,mul_zero]
  · rw [rawCoefficient,dite_eq_right hS]
    simp only [rawCoefficient,dite_eq_right (hbad R S hS _),sum_const_zero,mul_zero]

/-- For `f` invariant under cyclic shifts of its arguments, the triple sum over `Fin n` splits by
how many arguments lie in `R`: none, one (with factor `3`), two (with factor `3`) or three. -/
theorem cubic_prefix_partition {s n : ℕ} (R : OrderedTuple s n)
    (f : Fin n → Fin n → Fin n → ℝ) (hcycle : ∀ x y z, f x y z=f y z x) :
    let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, f x y z) =
      (∑ x : Fin (n-s), ∑ y : Fin (n-s), ∑ z : Fin (n-s), f (U x) (U y) (U z))+
        3*(∑ i : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), f (R.val i) (U x) (U y))+
        (3*(∑ i : Fin s, ∑ j : Fin s, ∑ x : Fin (n-s), f (R.val i) (R.val j) (U x))+
          (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, f (R.val i) (R.val j) (R.val k))) := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  change (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, f x y z) =
    (∑ x : Fin (n-s), ∑ y : Fin (n-s), ∑ z : Fin (n-s), f (U x) (U y) (U z))+
      3*(∑ i : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), f (R.val i) (U x) (U y))+
      (3*(∑ i : Fin s, ∑ j : Fin s, ∑ x : Fin (n-s), f (R.val i) (R.val j) (U x))+
        (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, f (R.val i) (R.val j) (R.val k)))
  have hsplit (g : Fin n → ℝ) : (∑ x : Fin n, g x)=
      (∑ i : Fin s, g (R.val i))+(∑ x : Fin (n-s), g (U x)) := by
    have h := Equiv.sum_comp (orderedTupleSumEquiv R) g
    simpa only [Fintype.sum_sum_type,orderedTupleSumEquiv_inl,orderedTupleSumEquiv_inr,U] using h.symm
  have hQ1 : (∑ x : Fin (n-s), ∑ i : Fin s, ∑ y : Fin (n-s), f (U x) (R.val i) (U y)) =
      ∑ i : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), f (R.val i) (U x) (U y) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    exact sum_congr rfl (fun y hy => sum_congr rfl (fun x hx => hcycle _ _ _))
  have hQ2 : (∑ x : Fin (n-s), ∑ y : Fin (n-s), ∑ i : Fin s, f (U x) (U y) (R.val i)) =
      ∑ i : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), f (R.val i) (U x) (U y) := by
    conv_lhs => enter [2,x]; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro x hx
    exact sum_congr rfl (fun y hy => (hcycle _ _ _).trans (hcycle _ _ _))
  have hL1 : (∑ i : Fin s, ∑ x : Fin (n-s), ∑ j : Fin s, f (R.val i) (U x) (R.val j)) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ x : Fin (n-s), f (R.val i) (R.val j) (U x) := by
    conv_lhs => enter [2,i]; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    exact sum_congr rfl (fun x hx => (hcycle _ _ _).trans (hcycle _ _ _))
  have hL2 : (∑ x : Fin (n-s), ∑ i : Fin s, ∑ j : Fin s, f (U x) (R.val i) (R.val j)) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ x : Fin (n-s), f (R.val i) (R.val j) (U x) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    exact sum_congr rfl (fun j hj => sum_congr rfl (fun x hx => hcycle _ _ _))
  rw [hsplit]
  simp_rw [hsplit]
  simp only [sum_add_distrib]
  rw [hQ1,hQ2,hL1,hL2]
  ring

/-- The matrix of the linear statistic collecting the monomials of `a` with exactly two coordinates
in the prefix: `3 ∑_{i,j} a((R i, R j, U x), (V i, V j, U' y))`. -/
def cubicContainingLinearMatrix {s n : ℕ} (a : CoefficientArray 3 n) (R V : OrderedTuple s n) :
    Fin (n-s) → Fin (n-s) → ℝ := fun x y =>
  3*∑ i : Fin s, ∑ j : Fin s, rawCoefficient a
    ![R.val i,R.val j,orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ x]
    ![V.val i,V.val j,orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ y]

/-- The constant collecting the monomials of `a` with all three coordinates in the prefix:
`∑_{i,j,k} a((R i, R j, R k), (V i, V j, V k))`. -/
def cubicFixedPart {s n : ℕ} (a : CoefficientArray 3 n) (R V : OrderedTuple s n) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
    rawCoefficient a ![R.val i,R.val j,R.val k] ![V.val i,V.val j,V.val k]

/-- For coordinate symmetric `a` of degree 3, the restriction of `coefficientRepresentation a` to
`π(R) = V` is the avoiding part plus the containing quadratic plus the linear statistic of
`cubicContainingLinearMatrix` plus `cubicFixedPart`. -/
theorem cubic_prefix_restriction_eq {s n : ℕ}
    (a : CoefficientArray 3 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n)
    (π : Equiv.Perm (Fin (n-s))) :
    coefficientRepresentation a (prefixExtendPermutation R V π) =
      coefficientRepresentation (coefficientAvoidance a R V) π+
        coefficientRepresentation (cubicContainingQuadratic a R V) π+
          ((∑ x : Fin (n-s), cubicContainingLinearMatrix a R V x (π x))+cubicFixedPart a R V) := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  let B : Fin (n-s) → Fin (n-s) → ℝ := fun x y =>
    3*∑ i : Fin s, ∑ j : Fin s, rawCoefficient a ![R.val i,R.val j,U x] ![V.val i,V.val j,W y]
  let c : ℝ := ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
    rawCoefficient a ![R.val i,R.val j,R.val k] ![V.val i,V.val j,V.val k]
  let ρ := prefixExtendPermutation R V π
  let f (x y z : Fin n) : ℝ := rawCoefficient a ![x,y,z] ![ρ x,ρ y,ρ z]
  have hcycle (x y z : Fin n) : f x y z=f y z x := by
    let σ := Equiv.swap (0 : Fin 3) 1*Equiv.swap 1 2
    have hS : (fun q => (![x,y,z] : Fin 3 → Fin n) (σ q))=![y,z,x] := by
      funext q
      fin_cases q <;> norm_num [σ,Equiv.swap_apply_def]
    have hT : (fun q => (![ρ x,ρ y,ρ z] : Fin 3 → Fin n) (σ q))=![ρ y,ρ z,ρ x] := by
      funext q
      fin_cases q <;> norm_num [σ,Equiv.swap_apply_def]
    have h := rawCoefficient_reindex a ha σ ![x,y,z] ![ρ x,ρ y,ρ z]
    rw [hS,hT] at h
    exact h.symm
  have hR (i : Fin s) : ρ (R.val i)=V.val i := prefixExtendPermutation_prefix R V π i
  have hU (x : Fin (n-s)) : ρ (U x)=W (π x) := prefixExtendPermutation_complement R V π x
  have havoid : coefficientRepresentation (coefficientAvoidance a R V) π =
      ∑ x : Fin (n-s), ∑ y : Fin (n-s), ∑ z : Fin (n-s), f (U x) (U y) (U z) := by
    rw [cubic_representation_raw_sum]
    simp_rw [rawCoefficient_coefficientAvoidance]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    apply sum_congr rfl
    intro z hz
    dsimp only [f]
    rw [hU,hU,hU]
    congr 1 <;> funext q <;> fin_cases q <;> rfl
  have hquadratic : coefficientRepresentation (cubicContainingQuadratic a R V) π =
      3*∑ i : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), f (R.val i) (U x) (U y) := by
    rw [DegreeTwo.degreeTwo_representation_raw_sum]
    simp_rw [rawCoefficient_cubicContainingQuadratic]
    simp only [← mul_sum]
    congr 1
    conv_lhs => enter [2,x]; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    dsimp only [f]
    rw [hR,hU,hU]
    congr 1 <;> funext q <;> fin_cases q <;> rfl
  have hlinear : (∑ x : Fin (n-s), B x (π x)) =
      3*∑ i : Fin s, ∑ j : Fin s, ∑ x : Fin (n-s), f (R.val i) (R.val j) (U x) := by
    dsimp only [B]
    simp only [← mul_sum]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro x hx
    dsimp only [f]
    rw [hR,hR,hU]
  have hconstant : c = ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, f (R.val i) (R.val j) (R.val k) := by
    dsimp only [c,f]
    simp_rw [hR]
  rw [havoid,hquadratic]
  change coefficientRepresentation a ρ = _+_+((∑ x : Fin (n-s), B x (π x))+c)
  rw [hlinear,hconstant,cubic_representation_raw_sum]
  change (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, f x y z)=_
  exact cubic_prefix_partition R f hcycle

/-- The restriction of `coefficientRepresentation a` to `π(R) = V` is the avoiding part plus the
containing quadratic plus some function of degree `≤ 1` on `S_{n-s}`. -/
theorem exists_cubic_restriction_linear_remainder {s n : ℕ}
    (a : CoefficientArray 3 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    ∃ G : Equiv.Perm (Fin (n-s)) → ℝ, G ∈ permDegreeLE (n-s) 1 ∧
      ∀ π, coefficientRepresentation a (prefixExtendPermutation R V π) =
        coefficientRepresentation (coefficientAvoidance a R V) π+
          coefficientRepresentation (cubicContainingQuadratic a R V) π+G π := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  let B : Fin (n-s) → Fin (n-s) → ℝ := fun x y =>
    3*∑ i : Fin s, ∑ j : Fin s, rawCoefficient a ![R.val i,R.val j,U x] ![V.val i,V.val j,W y]
  let c : ℝ := ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
    rawCoefficient a ![R.val i,R.val j,R.val k] ![V.val i,V.val j,V.val k]
  let G : Equiv.Perm (Fin (n-s)) → ℝ := fun π => (∑ x, B x (π x))+c
  have hG : G ∈ permDegreeLE (n-s) 1 := by
    let b : CoefficientArray 1 (n-s) := fun S T => B (S.val 0) (T.val 0)
    have hlinear : (fun π : Equiv.Perm (Fin (n-s)) => ∑ x, B x (π x)) = coefficientRepresentation b := by
      funext π
      exact (coefficientRepresentation_degreeOne (n-s) b π).symm
    let E : OrderedTuple 0 (n-s) := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
    have hconstant : (fun _ : Equiv.Perm (Fin (n-s)) => c) ∈ permDegreeLE (n-s) 1 := by
      have h := (permDegreeLE (n-s) 1).smul_mem c (Submodule.subset_span ⟨0,by decide,E,E,rfl⟩)
      change (fun π => c*permMonomial E E π) ∈ permDegreeLE (n-s) 1 at h
      simpa [permMonomial] using h
    exact (permDegreeLE (n-s) 1).add_mem (hlinear ▸ coefficientRepresentation_mem_permDegreeLE b) hconstant
  refine ⟨G,hG,?_⟩
  exact fun π => cubic_prefix_restriction_eq a ha R V π

/-- The squared entries of the containing quadratic sum to at most `s n² / 4` times the singleton
analytic influences `∑_i I_{R i, V i}` of `a`, where `I_{R i, V i}` is
`permAnalyticInfluenceLayer` of the degree-3 array `a` at the one-pair prefix `(R i, V i)`. -/
theorem cubic_containing_quadratic_mass_le {s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 3 n) (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s), cubicContainingQuadratic a R V S T^2) ≤
      ((s : ℝ)*(n : ℝ)^2/4)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  classical
  have hinj (A : OrderedTuple s n) (i : Fin s) (S : OrderedTuple 2 (n-s)) :
      Function.Injective (Fin.cons (A.val i)
        (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (S.val q)) : Fin 3 → Fin n) := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨q,hq⟩
      exact orderedTupleEmbeddingComplement_mem ⟨A.val,A.property⟩ (S.val q)
        (mem_image.mpr ⟨i,mem_univ _,hq.symm⟩)
    · exact (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩).injective.comp S.property
  let tuple (A : OrderedTuple s n) (i : Fin s) (S : OrderedTuple 2 (n-s)) : OrderedTuple 3 n :=
    ⟨Fin.cons (A.val i) (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (S.val q)),hinj A i S⟩
  let H (i : Fin s) (S T : OrderedTuple 2 (n-s)) := a (tuple R i S) (tuple V i T)
  have htuple (A : OrderedTuple s n) (i : Fin s) : Function.Injective (tuple A i) := by
    intro S T h
    apply Subtype.ext
    funext q
    exact (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩).injective
      (congrArg (fun P : OrderedTuple 3 n => P.val q.succ) h)
  have hguard (A : OrderedTuple s n) (i : Fin s) (S : OrderedTuple 2 (n-s)) :
      orderedTuplePrefixPart (by decide : 1 ≤ 3) (tuple A i S)=orderedTupleSingleton (A.val i) := by
    apply Subtype.ext
    funext q
    fin_cases q
    rfl
  have hraw (i : Fin s) (S T : OrderedTuple 2 (n-s)) :
      rawCoefficient a (tuple R i S).val (tuple V i T).val=H i S T := by
    rw [rawCoefficient,dite_eq_left (tuple R i S).property,dite_eq_left (tuple V i T).property]
  have hselect (i : Fin s) :
      36*(∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s), H i S T^2) ≤
        (n : ℝ)^2*permAnalyticInfluenceLayer (by decide : 1 ≤ 3) a
          (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
    let X := OrderedTuple 2 (n-s) × OrderedTuple 2 (n-s)
    let Y := OrderedTuple 3 n × OrderedTuple 3 n
    let f : X → Y := fun ST => (tuple R i ST.1,tuple V i ST.2)
    let G : Y → ℝ := fun ST =>
      if orderedTuplePrefixPart (by decide : 1 ≤ 3) ST.1=orderedTupleSingleton (R.val i) ∧
          orderedTuplePrefixPart (by decide : 1 ≤ 3) ST.2=orderedTupleSingleton (V.val i)
      then a ST.1 ST.2^2 else 0
    have hf : Function.Injective f := by
      intro x y h
      exact Prod.ext (htuple R i (congrArg Prod.fst h)) (htuple V i (congrArg Prod.snd h))
    have hmass : (∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s), H i S T^2) ≤ ∑ ST : Y, G ST := by
      have h := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
        (f := fun ST => H i ST.1 ST.2^2) (g := G) f
        (fun x hx y hy hxy => hf hxy) (subset_univ _)
        (by intro ST hST; simp only [G,f,hguard,eq_self,true_and,ite_true,H]; exact le_rfl)
        (by intro ST hST hnot; dsimp only [G]; split_ifs <;> positivity)
      simpa only [X,Fintype.sum_prod_type] using h
    have hI := influence_eq_prefix_sum (by decide : 1 ≤ 3) a
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hI' : (n : ℝ)^2*permAnalyticInfluenceLayer (by decide : 1 ≤ 3) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) = 36*∑ ST : Y, G ST := by
      rw [hI]
      simp only [Y,G,Fintype.sum_prod_type]
      norm_num
      field_simp
    rw [hI']
    exact mul_le_mul_of_nonneg_left hmass (by norm_num)
  have hpoint (S T : OrderedTuple 2 (n-s)) : cubicContainingQuadratic a R V S T^2 ≤
      9*(s : ℝ)*∑ i : Fin s, H i S T^2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin s)) (fun i => H i S T) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    have hC : cubicContainingQuadratic a R V S T=3*∑ i : Fin s, H i S T := by
      unfold cubicContainingQuadratic
      exact congrArg (fun x : ℝ => 3*x) (sum_congr rfl (fun i hi => hraw i S T))
    rw [hC]
    nlinarith only [h]
  have hsum : (∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s), cubicContainingQuadratic a R V S T^2) ≤
      9*(s : ℝ)*∑ i : Fin s, ∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s), H i S T^2 := by
    calc
      _ ≤ ∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s), 9*(s : ℝ)*∑ i : Fin s, H i S T^2 :=
        sum_le_sum (fun S hS => sum_le_sum (fun T hT => hpoint S T))
      _ = _ := by
        simp only [mul_sum]
        conv_lhs => enter [2,S]; rw [sum_comm]
        rw [sum_comm]
  have hselected := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin s))) => hselect i)
  simp only [← mul_sum] at hselected
  have hscaled := mul_le_mul_of_nonneg_left hselected (by positivity : (0 : ℝ) ≤ (s : ℝ)/4)
  exact hsum.trans (by convert hscaled using 1 <;> ring)

/-- The containing quadratic of a coordinate symmetric array is coordinate symmetric. -/
theorem isCoordinateSymmetric_cubicContainingQuadratic {s n : ℕ}
    (a : CoefficientArray 3 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    IsCoordinateSymmetric (cubicContainingQuadratic a R V) := by
  intro σ S T
  let τ : Equiv.Perm (Fin 3) :=
    (finSuccEquiv 2).trans ((Equiv.optionCongr σ).trans (finSuccEquiv 2).symm)
  have htuple (A : OrderedTuple s n) (i : Fin s) (P : OrderedTuple 2 (n-s)) :
      (fun q => (Fin.cons (A.val i)
        (fun r => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (P.val r)) : Fin 3 → Fin n) (τ q)) =
      Fin.cons (A.val i) (fun r => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ ((orderedTupleReindex σ P).val r)) := by
    funext q
    refine Fin.cases ?_ (fun r => ?_) q
    · simp [τ]
    · simp [τ,orderedTupleReindex]
  unfold cubicContainingQuadratic
  apply congrArg (fun x : ℝ => 3*x)
  apply sum_congr rfl
  intro i hi
  have h := rawCoefficient_reindex a ha τ
    (Fin.cons (R.val i) (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S.val r)))
    (Fin.cons (V.val i) (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T.val r)))
  rw [htuple,htuple] at h
  exact h

/-- For `8 ≤ n - s` and `n ≤ 2(n-s)`, the containing quadratic is `coefficientRepresentation b + G`
with `b` normalized of degree 2, `G` of degree `≤ 1`, and
`E[(coefficientRepresentation b)²] ≤ 8s ∑_i I_{R i, V i}`, the singleton analytic influences
of `a`. -/
theorem exists_cubic_containing_quadratic_top_le {s n : ℕ}
    (hn : 8 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 3 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    ∃ (b : CoefficientArray 2 (n-s)) (G : Equiv.Perm (Fin (n-s)) → ℝ),
      IsNormalizedArray 2 b ∧ G∈permDegreeLE (n-s) 1 ∧
        coefficientRepresentation (cubicContainingQuadratic a R V)=coefficientRepresentation b+G ∧
        (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation b π^2) /
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
            8*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) a
              (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let I : ℝ := ∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) a
    (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))
  let M : ℝ := ∑ S : OrderedTuple 2 m, ∑ T : OrderedTuple 2 m, cubicContainingQuadratic a R V S T^2
  have hI : 0 ≤ I := by
    apply sum_nonneg
    intro i hi
    unfold permAnalyticInfluenceLayer
    positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hm1 : (0 : ℝ) < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
  have hn2 : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hbalance
  have hratio : (m : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by dsimp [m]; omega)
  have hmass : M ≤ 2*(s : ℝ)*(m : ℝ)*((m-1 : ℕ) : ℝ)*I := by
    have h := cubic_containing_quadratic_mass_le (by omega : 0 < n) a R V
    change M ≤ ((s : ℝ)*(n : ℝ)^2/4)*I at h
    calc
      _ ≤ ((s : ℝ)*(n : ℝ)^2/4)*I := h
      _ ≤ ((s : ℝ)*(2*(m : ℝ))^2/4)*I := by gcongr
      _ = (s : ℝ)*(m : ℝ)*(m : ℝ)*I := by ring
      _ ≤ (s : ℝ)*(m : ℝ)*(2*((m-1 : ℕ) : ℝ))*I := by gcongr
      _ = _ := by ring
  obtain ⟨b,G,hb,hG,hrep,hS⟩ := exists_normalized_top_component_le hn
    (cubicContainingQuadratic a R V) (isCoordinateSymmetric_cubicContainingQuadratic a ha R V)
  refine ⟨b,G,hb,hG,hrep,?_⟩
  have hfact : N = (m : ℝ)*((m-1 : ℕ) : ℝ)*(Nat.factorial (m-2) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := 2) (by dsimp [m]; omega)
    dsimp only [N]
    simp only [Fintype.card_perm,Fintype.card_fin]
    exact_mod_cast (by simpa [Nat.descFactorial_succ,mul_comm,mul_left_comm,mul_assoc] using h.symm)
  have hbound : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation b π^2) ≤ N*(8*(s : ℝ)*I) := by
    calc
      _ ≤ 4*(Nat.factorial (m-2) : ℝ)*M := by norm_num at hS; exact hS
      _ ≤ 4*(Nat.factorial (m-2) : ℝ)*(2*(s : ℝ)*(m : ℝ)*((m-1 : ℕ) : ℝ)*I) := by gcongr
      _ = _ := by rw [hfact]; ring
  exact (div_le_iff₀ hN).mpr (by linarith only [hbound])

/-- For `12 ≤ n - s` and `n ≤ 2(n-s)`, in any layered normalized representation `b` of the avoiding
part of a normalized cubic, the degree-3 layer satisfies
`E[(b 3)²] ≤ 384 · E[(coefficientRepresentation a)²]`. -/
theorem cubic_avoidance_top_layer_le {s n : ℕ}
    (hn : 12 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n)
    (b : ∀ k, CoefficientArray k (n-s))
    (hrep : IsLayeredNormalizedRepresentation 3 (coefficientRepresentation (coefficientAvoidance a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 3) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        384*((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let M : ℝ := ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2
  let A := coefficientAvoidance a R V
  let B : ℝ := ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 3) π^2
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM : M ≤ (n : ℝ)^3*E := by
    have hc := coefficient_energy_le_factorial_mean (by omega : 3 ≤ n) a ha
    have h : (36*M)/(n : ℝ)^3 ≤ 6*E := by
      norm_num at hc
      convert hc using 1
      dsimp only [M,E]
      ring
    have hh := (div_le_iff₀ (pow_pos hn0 3)).mp h
    nlinarith only [hh,mul_nonneg (pow_nonneg hn0.le 3) hE]
  have hM' : M ≤ 32*D*E := by
    have hn2 : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hbalance
    have hm1 : (m : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by dsimp [m]; omega)
    have hm2 : (m : ℝ) ≤ 2*((m-2 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-2) by dsimp [m]; omega)
    calc
      _ ≤ (n : ℝ)^3*E := hM
      _ ≤ (2*(m : ℝ))^3*E := by gcongr
      _ = 8*(m : ℝ)*(m : ℝ)*(m : ℝ)*E := by ring
      _ ≤ 8*(m : ℝ)*(2*((m-1 : ℕ) : ℝ))*(2*((m-2 : ℕ) : ℝ))*E := by gcongr
      _ = _ := by dsimp only [D]; ring
  have hrepF (π : Equiv.Perm (Fin m)) : coefficientRepresentation A π =
      coefficientRepresentation (b 0) π+coefficientRepresentation (b 1) π+
        coefficientRepresentation (b 2) π+coefficientRepresentation (b 3) π := by
    have h := congrFun hrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  have h03 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<3) (b 0) (b 3) (hrep.1 3)
  have h13 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<3) (b 1) (b 3) (hrep.1 3)
  have h23 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 2<3) (b 2) (b 3) (hrep.1 3)
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation (b 3) π)=B := by
    simp_rw [hrepF,add_mul]
    simp only [sum_add_distrib,← pow_two]
    rw [h03,h13,h23,zero_add,zero_add,zero_add]
  have hpair := normalized_bilinear_moment_sq_le hn A (b 3)
    (isCoordinateSymmetric_coefficientAvoidance a ha.coordinateSymmetric R V) (hrep.1 3)
  rw [hdual] at hpair
  have hS : B ≤ 12*(Nat.factorial (m-3) : ℝ)*M := by
    have hA := coefficientAvoidance_mass_le a R V
    change (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T^2) ≤ M at hA
    have hu : B^2 ≤ (12*(Nat.factorial (m-3) : ℝ)*M)*B := by
      norm_num at hpair
      exact hpair.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by positivity)) hB)
    by_cases hz : B=0
    · rw [hz]; positivity
    · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hB (Ne.symm hz))).mp
      convert hu using 1 <;> ring
  have hfact : N = D*(Nat.factorial (m-3) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := 3) (by dsimp [m]; omega)
    dsimp only [N,D]
    simp only [Fintype.card_perm,Fintype.card_fin]
    exact_mod_cast (by simpa [Nat.descFactorial_succ,mul_comm,mul_left_comm,mul_assoc] using h.symm)
  have hbound : B ≤ N*(384*E) := by
    calc
      _ ≤ 12*(Nat.factorial (m-3) : ℝ)*M := hS
      _ ≤ 12*(Nat.factorial (m-3) : ℝ)*(32*D*E) := by gcongr
      _ = _ := by rw [hfact]; ring
  exact (div_le_iff₀ hN).mpr (by linarith only [hbound])

/-- For `12 ≤ n - s` and `s ≤ n - s`, the restriction of a normalized cubic to `π(R) = V` is
`U + G` with `G` of degree `≤ 1` and
`E[U²] ≤ 3((2²² s²/(n-s) + 384) E[(coefficientRepresentation a)²] + 8s ∑_i I_{R i, V i})`. Here `U`
is the sum of the degree-2 and degree-3 layers of the avoiding part and the degree-2 part of the
containing quadratic. -/
theorem exists_cubic_restriction_high_part_le {s n : ℕ}
    (hn : 12 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n) :
    ∃ U G : Equiv.Perm (Fin (n-s)) → ℝ,
      G∈permDegreeLE (n-s) 1 ∧
        (∀ π, coefficientRepresentation a (prefixExtendPermutation R V π)=U π+G π) ∧
        (∑ π : Equiv.Perm (Fin (n-s)), U π^2) /
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
            3*((4194304*(s : ℝ)^2/((n-s : ℕ) : ℝ)+384)*
              ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
                (Fintype.card (Equiv.Perm (Fin n)) : ℝ))+
              8*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) a
                (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  have hN : 0 < N := by dsimp [N]; positivity
  have hbalance : n ≤ 2*(n-s) := by omega
  obtain ⟨b,hrep,hb2⟩ := exists_cubic_avoidance_quadratic_layer_le (by omega : 8 ≤ n-s) hs a ha R V
  have hb3 := cubic_avoidance_top_layer_le hn hbalance a ha R V b hrep
  obtain ⟨c,Gc,hc,hGc,hC,hc2⟩ := exists_cubic_containing_quadratic_top_le (by omega : 8 ≤ n-s)
    hbalance a ha.coordinateSymmetric R V
  obtain ⟨G0,hG0,hpoint⟩ := exists_cubic_restriction_linear_remainder a ha.coordinateSymmetric R V
  let U : Equiv.Perm (Fin m) → ℝ := fun π =>
    coefficientRepresentation (b 2) π+coefficientRepresentation (b 3) π+coefficientRepresentation c π
  let G : Equiv.Perm (Fin m) → ℝ :=
    coefficientRepresentation (b 0)+coefficientRepresentation (b 1)+Gc+G0
  have hmono : permDegreeLE m 0 ≤ permDegreeLE m 1 := by
    apply Submodule.span_mono
    rintro H ⟨j,hj,P,Q,rfl⟩
    exact ⟨j,by omega,P,Q,rfl⟩
  have hG : G∈permDegreeLE m 1 :=
    (permDegreeLE m 1).add_mem
      ((permDegreeLE m 1).add_mem
        ((permDegreeLE m 1).add_mem (hmono (coefficientRepresentation_mem_permDegreeLE (b 0)))
          (coefficientRepresentation_mem_permDegreeLE (b 1))) hGc) hG0
  refine ⟨U,G,hG,?_,?_⟩
  · intro π
    rw [hpoint]
    have hav := congrFun hrep.2 π
    simp only [sum_range_succ,sum_range_zero,Finset.sum_apply,zero_add] at hav
    have hcpoint := congrFun hC π
    simp only [Pi.add_apply] at hcpoint
    rw [hav,hcpoint]
    dsimp only [U,G,Pi.add_apply]
    ring
  · have hsq (π : Equiv.Perm (Fin m)) : U π^2 ≤
        3*coefficientRepresentation (b 2) π^2+3*coefficientRepresentation (b 3) π^2+
          3*coefficientRepresentation c π^2 := by
      dsimp only [U]
      nlinarith [sq_nonneg (coefficientRepresentation (b 2) π-coefficientRepresentation (b 3) π),
        sq_nonneg (coefficientRepresentation (b 2) π-coefficientRepresentation c π),
        sq_nonneg (coefficientRepresentation (b 3) π-coefficientRepresentation c π)]
    have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin m)))) => hsq π)
    simp only [sum_add_distrib,← mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hN.le
    simp only [add_div,mul_div_assoc] at hdiv
    change _/N ≤ _ at hb2 hb3 hc2 ⊢
    nlinarith only [hdiv,hb2,hb3,hc2]

end
end Slice.SymmetricGroup
