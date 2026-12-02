import Slice.Harmonic.Polynomial.Operator

/-!
# Pure-degree multilinear polynomials

The submodule `pureDegreeSubmodule n d` of multilinear polynomials whose monomials all have
exactly `d` variables, its spanning family `basisPoly`, and its dimension `C(n, d)`
(`finrank_pureDegreeSubmodule`).
-/

open Slice.MultilinearPoly
open Finset

noncomputable section

namespace Slice

open scoped BigOperators

namespace MultilinearPoly
open Boolean

open scoped BigOperators

/-! ### Pure degree submodule and dimension lemmas -/

/-- `p` has pure degree `d`: every coefficient on a set of size other than `d` vanishes. -/
def hasPureDegree {n : ℕ} (p : MultilinearPoly n) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≠ d → p.coeff S = 0

/-- Submodule of multilinear polynomials of pure degree `d`. -/
@[reducible] noncomputable def pureDegreeSubmodule (n d : ℕ) : Submodule ℝ (MultilinearPoly n) where
  carrier := {p | hasPureDegree p d}
  zero_mem' := by
    intro S _
    simp
  add_mem' hp hq := by
    intro S hS
    simp [hasPureDegree] at hp hq
    simp [hp S hS, hq S hS]
  smul_mem' a p hp := by
    intro S hS
    simp [hasPureDegree] at hp
    simp [hp S hS]

-- The module structure on the carrier of `pureDegreeSubmodule` is definitional; registering it
-- explicitly makes typeclass search find it reliably in later lemmas.
instance (n d : ℕ) : AddCommGroup ↥(pureDegreeSubmodule n d) :=
  (pureDegreeSubmodule n d).addCommGroup

instance (n d : ℕ) : Module ℝ ↥(pureDegreeSubmodule n d) :=
  (pureDegreeSubmodule n d).module

/-- The monomial `∏_{i ∈ S} x_i`: the polynomial with coefficient 1 on `S` and 0 elsewhere. -/
noncomputable def basisPoly {n : ℕ} (S : Finset (Fin n)) : MultilinearPoly n :=
  ⟨fun T => if T = S then (1 : ℝ) else 0⟩

@[simp] lemma basisPoly_coeff_self {n : ℕ} (S : Finset (Fin n)) :
    (basisPoly S).coeff S = 1 := by simp [basisPoly]

@[simp] lemma basisPoly_coeff_ne {n : ℕ} (S T : Finset (Fin n)) (h : T ≠ S) :
    (basisPoly S).coeff T = 0 := by simp [basisPoly, h]

@[simp] lemma coeff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MultilinearPoly n)
    (T : Finset (Fin n)) :
    (s.sum (fun i => f i)).coeff T = s.sum (fun i => (f i).coeff T) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    simp [ha, ih]

lemma basisPoly_hasPureDegree {n : ℕ} (S : Finset (Fin n)) :
    hasPureDegree (basisPoly S) S.card := by
  intro T hT
  by_cases h : T = S
  · subst h; exact (hT rfl).elim
  · exact basisPoly_coeff_ne S T h

/-- Expansion of a pure-degree polynomial in the `basisPoly` basis. -/
lemma pureDegree_repr_basisPoly (n d : ℕ) (p : MultilinearPoly n) (hp : p ∈ pureDegreeSubmodule n d) :
    p =
      (Finset.univ.sum fun S : {S : Finset (Fin n) // S.card = d} =>
        (p.coeff S.1) • basisPoly S.1) := by
  classical
  -- Coefficientwise: at `T` with `T.card = d` a unique summand survives; otherwise both sides
  -- are 0.
  ext T
  by_cases hT : T.card = d
  · -- Only the term `S = ⟨T,hT⟩` contributes.
    let Td : {S : Finset (Fin n) // S.card = d} := ⟨T, hT⟩
    have hTdmem : Td ∈ (Finset.univ : Finset {S : Finset (Fin n) // S.card = d}) := by
      simp
    have :
        (Finset.univ.sum fun S : {S : Finset (Fin n) // S.card = d} =>
            ((p.coeff S.1) • basisPoly S.1).coeff T) = p.coeff T := by
      rw [Finset.sum_eq_single Td]
      · simp [Td, basisPoly]
      · intro S _ hne
        have hTS : T ≠ S.1 := by
          intro hEq
          apply hne
          apply Subtype.ext
          simpa [Td] using hEq.symm
        simp [basisPoly, hTS]
      · intro hnot
        exfalso
        exact hnot hTdmem
    simpa [coeff_sum] using this.symm
  · -- Off-degree: `p.coeff T = 0` and all basis terms vanish at `T`.
    have hpT : p.coeff T = 0 := hp T hT
    have hsum0 :
        (Finset.univ.sum fun S : {S : Finset (Fin n) // S.card = d} =>
            ((p.coeff S.1) • basisPoly S.1).coeff T) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro S _
      have hne : T ≠ S.1 := by
        intro hEq
        have : T.card = d := by simp [hEq]
        exact hT this
      simp [basisPoly, hne]
    simpa [coeff_sum, hpT] using hsum0.symm

/-- The pure degree submodule is spanned by the `basisPoly` vectors of that degree. -/
lemma pureDegreeSubmodule_eq_span_basisPoly (n d : ℕ) :
    pureDegreeSubmodule n d =
      Submodule.span ℝ
        (Set.range (fun S : {S : Finset (Fin n) // S.card = d} => basisPoly S.1)) := by
  classical
  apply le_antisymm
  · -- Every element of the pure degree submodule is a linear combination of basis coefficients.
    intro p hp
    -- Express `p` as a finite sum over all `d`-subsets.
    have hrepr :
        p =
          (Finset.univ.sum fun S : {S : Finset (Fin n) // S.card = d} =>
              (p.coeff S.1) • basisPoly S.1) := by
      ext T
      by_cases hT : T.card = d
      · -- The coefficient at `T` is picked out by the unique summand `S = ⟨T,hT⟩`.
        let Td : {S : Finset (Fin n) // S.card = d} := ⟨T, hT⟩
        have hTdmem :
            Td ∈ (Finset.univ : Finset {S : Finset (Fin n) // S.card = d}) := by
          simp
        -- Compute the coefficient of the sum and isolate the `Td` term.
        have hcoeff :
            (Finset.univ.sum fun S : {S : Finset (Fin n) // S.card = d} =>
                  ((p.coeff S.1) • basisPoly S.1).coeff T) = p.coeff T := by
          -- Only the term with `S.1 = T` is nonzero.
          classical
          -- A manual rewrite avoids `simp` having to handle `⟨T, hT⟩`.
          have :
              (Finset.univ.sum fun S : {S : Finset (Fin n) // S.card = d} =>
                    p.coeff S.1 * (if T = S.1 then (1 : ℝ) else 0)) = p.coeff T := by
            classical
            rw [Finset.sum_eq_single Td]
            · simp [Td]
            · intro S _ hne
              have hTS : T ≠ S.1 := by
                intro hEq
                apply hne
                apply Subtype.ext
                simpa [Td] using hEq.symm
              simp [hTS]
            · intro hnot
              exfalso
              exact hnot hTdmem
          simpa [coeff_sum, basisPoly] using this
        simpa [coeff_sum] using hcoeff.symm
      · -- Off-degree coefficients are zero by pure-degree hypothesis.
        have hpT : p.coeff T = 0 := hp T hT
        have hsum0 :
            (Finset.univ.sum fun S : {S : Finset (Fin n) // S.card = d} =>
                ((p.coeff S.1) • basisPoly S.1).coeff T) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro S _
          have hne : T ≠ S.1 := by
            intro hEq
            have : T.card = d := by simp [hEq]
            exact hT this
          simp [basisPoly, hne]
        simpa [coeff_sum, hpT] using hsum0.symm
    -- Conclude membership in the span using the explicit sum representation.
    rw [hrepr]
    refine Submodule.sum_mem (Submodule.span ℝ
        (Set.range (fun S : {S : Finset (Fin n) // S.card = d} => basisPoly S.1))) ?_
    intro S _
    exact
      Submodule.smul_mem (Submodule.span ℝ
          (Set.range (fun S : {S : Finset (Fin n) // S.card = d} => basisPoly S.1)))
        (p.coeff S.1) (Submodule.subset_span ⟨S, rfl⟩)
  · -- The generators are pure degree by `basisPoly_hasPureDegree`.
    refine Submodule.span_le.2 ?_
    rintro _ ⟨S, rfl⟩
    -- `S.2 : S.1.card = d` lets us rewrite the degree in `basisPoly_hasPureDegree`.
    change hasPureDegree (basisPoly S.1) d
    simpa [S.2] using (basisPoly_hasPureDegree (n := n) S.1)

lemma card_finsetSubtype_card_eq_choose (n d : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = d} = Nat.choose n d := by
  classical
  -- Use the finset `Finset.univ.powersetCard d`, whose elements are exactly the d-subsets.
  let s : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard d
  have hs : s.card = Nat.choose n d := by
    simp [s, Finset.card_univ, Fintype.card_fin]
  -- Identify `{S // S.card = d}` with the subtype `↥s`.
  have e : {S : Finset (Fin n) // S.card = d} ≃ (↥s) :=
    { toFun := fun S =>
        ⟨S.1, by
          -- membership in powersetCard
          have : S.1 ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
          exact (Finset.mem_powersetCard.2 ⟨this, S.2⟩)⟩
      invFun := fun S =>
        ⟨S.1, (Finset.mem_powersetCard.1 S.2).2⟩
      left_inv := by intro S; rfl
      right_inv := by
        intro S
        apply Subtype.ext
        rfl }
  calc
    Fintype.card {S : Finset (Fin n) // S.card = d}
        = Fintype.card (↥s) := Fintype.card_congr e
    _ = s.card := by simp
    _ = Nat.choose n d := hs

/-- The pure degree d submodule has dimension C(n, d). -/
lemma finrank_pureDegreeSubmodule (n d : ℕ) :
    Module.finrank ℝ (pureDegreeSubmodule n d) = Nat.choose n d := by
  classical
  -- Identify `pureDegreeSubmodule n d` with the coordinate space on d-subsets via coefficients.
  let ι := {S : Finset (Fin n) // S.card = d}
  let toCoord : pureDegreeSubmodule n d →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun p S => p.1.coeff S.1
      map_add' := by intro p q; rfl
      map_smul' := by intro a p; rfl }
  have hbij : Function.Bijective toCoord := by
    constructor
    · -- injective
      intro p q hpq
      apply Subtype.ext
      ext T
      by_cases hT : T.card = d
      · have := congrArg (fun f => f ⟨T, hT⟩) hpq
        simpa [toCoord] using this
      · -- Off-degree coefficients are 0 in both p and q.
        have hp0 : p.1.coeff T = 0 := p.2 T hT
        have hq0 : q.1.coeff T = 0 := q.2 T hT
        simp [hp0, hq0]
    · -- surjective
      intro f
      refine ⟨⟨⟨fun T => if hT : T.card = d then f ⟨T, hT⟩ else 0⟩, ?_⟩, ?_⟩
      · -- hasPureDegree
        intro T hT
        simp [hT]
      · -- toCoord maps this polynomial to f
        funext S
        simp [toCoord]
  have e : pureDegreeSubmodule n d ≃ₗ[ℝ] (ι → ℝ) :=
    LinearEquiv.ofBijective toCoord hbij
  have hfin : Module.finrank ℝ (pureDegreeSubmodule n d) = Module.finrank ℝ (ι → ℝ) :=
    LinearEquiv.finrank_eq e
  rw [hfin, Module.finrank_fintype_fun_eq_card, card_finsetSubtype_card_eq_choose (n := n) (d := d)]


end MultilinearPoly
end Slice
