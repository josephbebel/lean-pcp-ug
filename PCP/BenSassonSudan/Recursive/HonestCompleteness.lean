import PCP.BenSassonSudan.Bivariate.Evaluation
import PCP.BenSassonSudan.Recursive.LinearizedImage
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Honest row and column codewords

The algebraic part of Proposition 6.10 of Ben-Sasson–Sudan (full version). For a nested
polynomial `Q` (a polynomial in `y` whose coefficients are polynomials in `x`), fixing one variable
gives the row word `x ↦ Q.eval (C y)` and the column word `y ↦ Q.map (evalRingHom x)`; this file
shows these are Reed–Solomon codewords (in the sense of `reedSolomonCode`) of the degrees
Proposition 6.10 needs. It also defines the extended domain `S ∪ T` and the honest proof oracle on
it, and computes the sizes of the row coordinate sets (`|Lβ| = 8|L₀|`) and of the column
coordinate set (`|Z_{L0}(L₁)| = |L₁|`), which turn these degrees into the paper's `/8`
parameters.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- Fixing the outer variable preserves the inner degree bound of a nested
polynomial when every inner coefficient is below `d`. -/
theorem degree_eval_C_lt_of_coeff_degree_lt
    {F : Type*} [Field F] (Q : Polynomial (Polynomial F)) (d : ℕ)
    (hQcoeff : ∀ i, (Q.coeff i).degree < (d : WithBot ℕ)) (y : F) :
    (Q.eval (Polynomial.C y)).degree < (d : WithBot ℕ) := by
  rw [Polynomial.eval_eq_sum_range]
  apply (Polynomial.degree_sum_le _ _).trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2
  intro i hi
  have hpow : ((Polynomial.C y : Polynomial F) ^ i).degree ≤
      (0 : WithBot ℕ) := by
    exact Polynomial.degree_pow_le_of_le i Polynomial.degree_C_le
  have hterm :
      (Q.coeff i * (Polynomial.C y : Polynomial F) ^ i).degree ≤
        (Q.coeff i).degree + ((Polynomial.C y : Polynomial F) ^ i).degree :=
    Polynomial.degree_mul_le _ _
  have hadd : (Q.coeff i).degree + 0 < (d : WithBot ℕ) := by
    rw [add_zero]
    exact hQcoeff i
  exact hterm.trans_lt
    ((add_le_add_right hpow (Q.coeff i).degree).trans_lt hadd)

/-- Coefficient-wise evaluation of the inner variable cannot increase the
outer degree of a nested polynomial. -/
theorem degree_map_lt_of_natDegree_lt
    {F : Type*} [Field F] (Q : Polynomial (Polynomial F)) (d : ℕ)
    (hQ : Q.natDegree < d) (x : F) :
    (Q.map (Polynomial.evalRingHom x)).degree < (d : WithBot ℕ) := by
  exact Polynomial.degree_map_le.trans_lt <|
    (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hQ))

/-- The honest fixed-`y` row is the evaluation table of the inner polynomial
obtained by fixing the outer variable. -/
theorem nestedPolynomialEval_row_eq_evaluationTable
    {F : Type*} [Field F] (Q : Polynomial (Polynomial F))
    (S : Finset F) (y : F) :
    (fun s : S => nestedPolynomialEval Q (s : F) y) =
      evaluationTable S (Q.eval (Polynomial.C y)) := by
  funext s
  change (Q.map (Polynomial.evalRingHom (s : F))).eval y =
    (Q.eval (Polynomial.C y)).eval (s : F)
  rw [Polynomial.map_evalRingHom_eval]

/-- If every coefficient of `Q` has degree `< d`, the row word `x ↦ Q(x, y)` on a finite set `S`
is a Reed–Solomon codeword of degree `< d`. -/
theorem nestedPolynomialEval_row_mem_reedSolomonCode
    {F : Type*} [Field F] (Q : Polynomial (Polynomial F))
    (S : Finset F) (d : ℕ) (y : F)
    (hQcoeff : ∀ i, (Q.coeff i).degree < (d : WithBot ℕ)) :
    (fun s : S => nestedPolynomialEval Q (s : F) y) ∈
      reedSolomonCode S d := by
  rw [nestedPolynomialEval_row_eq_evaluationTable]
  exact evaluationTable_mem_reedSolomonCode S d
    (Q.eval (Polynomial.C y))
    (degree_eval_C_lt_of_coeff_degree_lt Q d hQcoeff y)

/-- The honest fixed-`x` column is the evaluation table of the outer
polynomial obtained by evaluating every inner coefficient at `x`. -/
theorem nestedPolynomialEval_column_eq_evaluationTable
    {F : Type*} [Field F] (Q : Polynomial (Polynomial F))
    (S : Finset F) (x : F) :
    (fun s : S => nestedPolynomialEval Q x (s : F)) =
      evaluationTable S (Q.map (Polynomial.evalRingHom x)) := by
  funext s
  rfl

/-- If `Q` has degree `< d` in its outer variable, the column word `y ↦ Q(x, y)` on a finite set
`S` is a Reed–Solomon codeword of degree `< d`. -/
theorem nestedPolynomialEval_column_mem_reedSolomonCode
    {F : Type*} [Field F] (Q : Polynomial (Polynomial F))
    (S : Finset F) (d : ℕ) (x : F) (hQ : Q.natDegree < d) :
    (fun s : S => nestedPolynomialEval Q x (s : F)) ∈
      reedSolomonCode S d := by
  rw [nestedPolynomialEval_column_eq_evaluationTable]
  exact evaluationTable_mem_reedSolomonCode S d
    (Q.map (Polynomial.evalRingHom x))
    (degree_map_lt_of_natDegree_lt Q d hQ x)

/-- The full honest domain `S ∪ T` on which the recursive proof oracle is
defined. -/
def structuredExtendedDomain {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] : Set (F × F) :=
  structuredPartialDomain L0 L1 L00 extra ∪
    structuredTransversalDomain L0 L1

/-- The honest extension used in Proposition 6.10: use `Q` on the partial
domain and the original polynomial `P` on the transversal. -/
def honestStructuredFunction {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (P : Polynomial F) (Q : Polynomial (Polynomial F)) :
    structuredExtendedDomain L0 L1 L00 extra → F := by
  classical
  intro p
  exact if p.1 ∈ structuredPartialDomain L0 L1 L00 extra then
    nestedPolynomialEval Q p.1.1 p.1.2 else P.eval p.1.1

theorem structuredExtendedDomain_eq_rowUnion
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) :
    structuredExtendedDomain L0 L1 L00 extra =
      structuredRowUnion L0 L1 L00 extra := by
  exact structuredPartialDomain_union_transversal_eq_rowUnion
    L0 L1 L00 extra hL0

/-- If `Q(Z_{L0}) = P`, the honest extension agrees with the nested evaluation `Q(x, y)` on the
whole extended domain: on the transversal, `P(x) = Q(x, Z_{L0}(x))`. Hence a single `Q` witnesses
every row and column test. -/
theorem honestStructuredFunction_eq_nestedPolynomialEval
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (P : Polynomial F) (Q : Polynomial (Polynomial F))
    (hQeval : Polynomial.eval (additiveVanishingPolynomial L0) Q = P)
    (p : structuredExtendedDomain L0 L1 L00 extra) :
    honestStructuredFunction L0 L1 L00 extra P Q p =
      nestedPolynomialEval Q p.1.1 p.1.2 := by
  rcases p.property with hp | hp
  · simp [honestStructuredFunction, hp]
  · have hnot : p.1 ∉ structuredPartialDomain L0 L1 L00 extra := by
      intro hmem
      exact hmem.2 hp
    simp [honestStructuredFunction, hnot]
    exact (nestedPolynomialEval_on_structuredTransversal
      L0 L1 P Q hQeval p.1 hp).symm

/-- A finite coordinate set for one of the structured rows. -/
def structuredRowCoordinates {F : Type*} [Field F] [Fintype F]
    [CharP F 2] (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] (β : L1) : Finset F := by
  let : Fintype (structuredRowSpace L00 extra β) := Fintype.ofFinite _
  exact (structuredRowSpace L00 extra β : Set F).toFinset

/-- A finite coordinate set for the image `q(L₁)` used by every structured
column. -/
def structuredColumnCoordinates {F : Type*} [Field F] [Fintype F]
    [CharP F 2] (L0 L1 : AddSubgroup F) [Fintype L0] : Finset F := by
  let : Fintype (additiveVanishingPolynomialImage L0 L1) := Fintype.ofFinite _
  exact (additiveVanishingPolynomialImage L0 L1 : Set F).toFinset

theorem structuredRowCoordinates_coe
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] (β : L1) :
    ((structuredRowCoordinates L0 L1 L00 extra β : Finset F) : Set F) =
      (structuredRowSpace L00 extra β : Set F) := by
  classical
  let : Fintype (structuredRowSpace L00 extra β) := Fintype.ofFinite _
  exact Set.coe_toFinset _

theorem structuredColumnCoordinates_coe
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0] :
    ((structuredColumnCoordinates L0 L1 : Finset F) : Set F) =
      (additiveVanishingPolynomialImage L0 L1 : Set F) := by
  classical
  let : Fintype (additiveVanishingPolynomialImage L0 L1) := Fintype.ofFinite _
  exact Set.coe_toFinset _

/-- The column coordinate set `Z_{L0}(L₁)` has `|L₁|` elements when `L0 ⊓ L1 = ⊥`: the
`|q(L₁)| = |L₁|` part of Proposition 6.10, obtained from injectivity of `Z_{L0}` on `L₁`. -/
theorem structuredColumnCoordinates_card_eq_card_L1
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0] [Fintype L1]
    (hdisj : L0 ⊓ L1 = ⊥) :
    (structuredColumnCoordinates L0 L1).card = Fintype.card L1 := by
  classical
  let : Fintype (additiveVanishingPolynomialImage L0 L1) := Fintype.ofFinite _
  let e : (structuredColumnCoordinates L0 L1 : Set F) ≃
      (additiveVanishingPolynomialImage L0 L1 : Set F) :=
    Set.equivOfEq (structuredColumnCoordinates_coe L0 L1)
  calc
    (structuredColumnCoordinates L0 L1).card =
        Fintype.card (structuredColumnCoordinates L0 L1 : Set F) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (additiveVanishingPolynomialImage L0 L1 : Set F) :=
      Fintype.card_congr e
    _ = Nat.card (additiveVanishingPolynomialImage L0 L1) := by
      rw [← Nat.card_eq_fintype_card]
      rw [SetLike.coe_sort_coe]
    _ = Fintype.card L1 := additiveVanishingPolynomialImage_card L0 L1 hdisj

/-- In characteristic two, the additive subgroup generated by one element has
exactly the two possible coefficients `0` and `v`. -/
theorem additiveClosure_singleton_eq_zero_or
    {F : Type*} [Field F] [CharP F 2] (v : F) :
    (AddSubgroup.closure ({v} : Set F) : Set F) = ({0, v} : Set F) := by
  let K : AddSubgroup F :=
    { carrier := ({0, v} : Set F)
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
        all_goals subst_vars
        all_goals simp [CharTwo.add_self_eq_zero]
      neg_mem' := by
        intro a ha
        rcases ha with (rfl | rfl)
        · simp
        · simp [CharTwo.neg_eq] }
  apply le_antisymm
  · apply (AddSubgroup.closure_le K).2
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    simp [K, hx]
  · intro x hx
    change x = 0 ∨ x = v at hx
    rcases hx with rfl | rfl
    · exact (AddSubgroup.closure ({v} : Set F)).zero_mem
    · exact AddSubgroup.subset_closure (by simp)

/-- Adjoining one element outside a finite characteristic-two subgroup doubles
its cardinality.  This is the exact subgroup-counting step used for the
enlarged row spaces in Proposition 6.10. -/
theorem additiveSupClosure_singleton_card_eq_two_mul
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L : AddSubgroup F) [Fintype L] (v : F) (hv : v ∉ L) :
    Nat.card ↥(L ⊔ AddSubgroup.closure ({v} : Set F)) =
      2 * Fintype.card L := by
  let H : AddSubgroup F := L ⊔ AddSubgroup.closure ({v} : Set F)
  have hclosure :
      (AddSubgroup.closure ({v} : Set F) : Set F) = ({0, v} : Set F) :=
    additiveClosure_singleton_eq_zero_or v
  let c : Bool → F := fun b => if b then v else 0
  let f : L × Bool → H := fun x =>
    ⟨(x.1 : F) + c x.2,
      H.add_mem (AddSubgroup.mem_sup_left x.1.property) (by
        change c x.2 ∈ L ⊔ AddSubgroup.closure ({v} : Set F)
        cases x.2 with
        | false =>
          simp [c]
        | true =>
          simpa [c] using
            (AddSubgroup.mem_sup_right
              (AddSubgroup.subset_closure (by simp)) :
                v ∈ L ⊔ AddSubgroup.closure ({v} : Set F)))⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hval : (x.1 : F) + c x.2 = (y.1 : F) + c y.2 := by
        exact congrArg (fun z : H => (z : F)) hxy
      cases hx : x.2 <;> cases hy : y.2
      · have hxy' : (x.1 : F) = (y.1 : F) := by
          simpa [c, hx, hy] using hval
        apply Prod.ext
        · exact Subtype.ext hxy'
        · simp [hx, hy]
      · exfalso
        have hvL : v ∈ L := by
          have hadd : (x.1 : F) + (y.1 : F) = v := by
            have hxy' : (x.1 : F) = (y.1 : F) + v := by
              simpa [c, hx, hy] using hval
            rw [hxy']
            calc
              (y.1 : F) + v + (y.1 : F) =
                  ((y.1 : F) + (y.1 : F)) + v := by ac_rfl
              _ = v := by rw [CharTwo.add_self_eq_zero, zero_add]
          rw [← hadd]
          exact L.add_mem x.1.property y.1.property
        exact hv hvL
      · exfalso
        have hvL : v ∈ L := by
          have hadd : (x.1 : F) + (y.1 : F) = v := by
            have hxy' : (x.1 : F) + v = (y.1 : F) := by
              simpa [c, hx, hy] using hval
            rw [← hxy']
            calc
              (x.1 : F) + ((x.1 : F) + v) =
                  ((x.1 : F) + (x.1 : F)) + v := by ac_rfl
              _ = v := by rw [CharTwo.add_self_eq_zero, zero_add]
          rw [← hadd]
          exact L.add_mem x.1.property y.1.property
        exact hv hvL
      · have hxy' : (x.1 : F) = (y.1 : F) := by
          simpa [c, hx, hy] using hval
        apply Prod.ext
        · exact Subtype.ext hxy'
        · simp [hx, hy]
    · intro z
      rcases AddSubgroup.mem_sup.mp z.property with ⟨a, ha, b, hb, hab⟩
      have hb' : b = 0 ∨ b = v := by
        have hb'' : b ∈ ({0, v} : Set F) := by
          rw [← hclosure]
          exact hb
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hb''
      rcases hb' with rfl | rfl
      · refine ⟨(⟨a, ha⟩, false), ?_⟩
        apply Subtype.ext
        simpa [f, c, H] using hab
      · refine ⟨(⟨a, ha⟩, true), ?_⟩
        apply Subtype.ext
        simpa [f, c, H] using hab
  let e : L × Bool ≃ H := Equiv.ofBijective f hf
  calc
    Nat.card H = Nat.card (L × Bool) := (Nat.card_congr e).symm
    _ = Nat.card L * Nat.card Bool := Nat.card_prod _ _
    _ = 2 * Fintype.card L := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Two successive independent characteristic-two directions multiply a
subgroup cardinality by four. -/
theorem additiveSupTwoClosure_card_eq_four_mul
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L : AddSubgroup F) [Fintype L] (u v : F)
    (hu : u ∉ L)
    (hv : v ∉ L ⊔ AddSubgroup.closure ({u} : Set F)) :
    Nat.card ↥(L ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F)) = 4 * Fintype.card L := by
  let H : AddSubgroup F := L ⊔ AddSubgroup.closure ({u} : Set F)
  let : Fintype H := Fintype.ofFinite _
  have hfirst : Nat.card H = 2 * Fintype.card L := by
    simpa [H] using additiveSupClosure_singleton_card_eq_two_mul L u hu
  have hsecond : Nat.card ↥(H ⊔ AddSubgroup.closure ({v} : Set F)) =
      2 * Fintype.card H :=
    additiveSupClosure_singleton_card_eq_two_mul H v hv
  have hcardH : Fintype.card H = 2 * Fintype.card L := by
    rw [Fintype.card_eq_nat_card]
    exact hfirst
  calc
    Nat.card ↥(L ⊔ AddSubgroup.closure ({u} : Set F) ⊔
        AddSubgroup.closure ({v} : Set F)) =
        Nat.card ↥(H ⊔ AddSubgroup.closure ({v} : Set F)) := by
      rfl
    _ = 2 * Fintype.card H := hsecond
    _ = 4 * Fintype.card L := by rw [hcardH]; ring

/-- The row space `structuredRowSpace L00 extra β` (`L₀''` enlarged by `β`, or by `extra` when
`β ∈ L₀''`) has twice as many elements as `L₀''`, provided `extra ∉ L₀''`. -/
theorem structuredRowSpace_card_eq_two_mul_card
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (β : L1) (hextra : extra ∉ L00) :
    Nat.card (structuredRowSpace L00 extra β) = 2 * Fintype.card L00 := by
  classical
  let v : F := if (β : F) ∈ L00 then extra else (β : F)
  have hv : v ∉ L00 := by
    by_cases hβ : (β : F) ∈ L00
    · simpa [v, hβ] using hextra
    · simp [v, hβ]
  simpa [structuredRowSpace] using
    (additiveSupClosure_singleton_card_eq_two_mul L00 v hv)

/-- The row coordinate set has `2 |L₀''|` elements when `extra ∉ L₀''`. -/
theorem structuredRowCoordinates_card_eq_two_mul_card
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (β : L1) (hextra : extra ∉ L00) :
    (structuredRowCoordinates L0 L1 L00 extra β).card = 2 * Fintype.card L00 := by
  classical
  let : Fintype (structuredRowSpace L00 extra β) := Fintype.ofFinite _
  let e : (structuredRowCoordinates L0 L1 L00 extra β : Set F) ≃
      (structuredRowSpace L00 extra β : Set F) :=
    Set.equivOfEq (structuredRowCoordinates_coe L0 L1 L00 extra β)
  calc
    (structuredRowCoordinates L0 L1 L00 extra β).card =
        Fintype.card (structuredRowCoordinates L0 L1 L00 extra β : Set F) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (structuredRowSpace L00 extra β : Set F) :=
      Fintype.card_congr e
    _ = Nat.card (structuredRowSpace L00 extra β) := by
      rw [← Nat.card_eq_fintype_card]
      rw [SetLike.coe_sort_coe]
    _ = 2 * Fintype.card L00 :=
      structuredRowSpace_card_eq_two_mul_card L0 L1 L00 extra β hextra

/-- The row coordinate set has `|Lβ| = 8 |L₀|` elements when `L₀'' = L0 + ⟨u⟩ + ⟨v⟩` with
`u ∉ L0`, `v ∉ L0 + ⟨u⟩`, and `extra ∉ L₀''`. -/
theorem structuredRowCoordinates_card_eq_eight_mul_card_L0
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (β : L1) (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00) :
    (structuredRowCoordinates L0 L1 L00 extra β).card =
      8 * Fintype.card L0 := by
  have hcardL00 : Fintype.card L00 = 4 * Fintype.card L0 := by
    rw [Fintype.card_eq_nat_card, hL00]
    exact additiveSupTwoClosure_card_eq_four_mul L0 u v hu hv
  calc
    (structuredRowCoordinates L0 L1 L00 extra β).card =
        2 * Fintype.card L00 :=
      structuredRowCoordinates_card_eq_two_mul_card L0 L1 L00 extra β hextra
    _ = 8 * Fintype.card L0 := by rw [hcardL00]; ring

/-- Part of Proposition 6.10: if every coefficient of `Q` has degree `< d`, the honest row word
`x ↦ Q(x, Z_{L0}(β))` is a Reed–Solomon codeword of degree `< d` on the row coordinates. -/
theorem honestStructuredRow_mem_reedSolomonCode
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (β : L1) (Q : Polynomial (Polynomial F)) (d : ℕ)
    (hQcoeff : ∀ i, (Q.coeff i).degree < (d : WithBot ℕ)) :
    (fun s : structuredRowCoordinates L0 L1 L00 extra β =>
      nestedPolynomialEval Q (s : F)
        ((additiveVanishingPolynomial L0).eval (β : F))) ∈
      reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β) d := by
  exact nestedPolynomialEval_row_mem_reedSolomonCode Q
    (structuredRowCoordinates L0 L1 L00 extra β) d
    ((additiveVanishingPolynomial L0).eval (β : F)) hQcoeff

/-- Part of Proposition 6.10: if `Q` has degree `< d`, the honest column word `y ↦ Q(α, y)` is a
Reed–Solomon codeword of degree `< d` on the column coordinates `Z_{L0}(L₁)`. -/
theorem honestStructuredColumn_mem_reedSolomonCode
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) [Fintype L0]
    (α : L00) (Q : Polynomial (Polynomial F)) (d : ℕ)
    (hQ : Q.natDegree < d) :
    (fun s : structuredColumnCoordinates L0 L1 =>
      nestedPolynomialEval Q (α : F) (s : F)) ∈
      reedSolomonCode (structuredColumnCoordinates L0 L1) d := by
  exact nestedPolynomialEval_column_mem_reedSolomonCode Q
    (structuredColumnCoordinates L0 L1) d (α : F) hQ

/-- Proposition 6.10's row codeword at the paper's degree: if every coefficient of `Q` has degree
`< |L₀|`, the honest row word at `β` is a Reed–Solomon codeword of degree `< |Lβ| / 8`, using
`|Lβ| = 8 |L₀|`. -/
theorem honestStructuredRow_mem_reedSolomonCode_at_paper_degree
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (β : L1) (Q : Polynomial (Polynomial F)) (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (hQcoeff : ∀ i, (Q.coeff i).degree < (Fintype.card L0 : WithBot ℕ)) :
    (fun s : structuredRowCoordinates L0 L1 L00 extra β =>
      nestedPolynomialEval Q (s : F)
        ((additiveVanishingPolynomial L0).eval (β : F))) ∈
      reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
        ((structuredRowCoordinates L0 L1 L00 extra β).card / 8) := by
  have hcard := structuredRowCoordinates_card_eq_eight_mul_card_L0
    L0 L1 L00 extra β u v hL00 hu hv hextra
  simpa [hcard] using
    (honestStructuredRow_mem_reedSolomonCode L0 L1 L00 extra β Q
      (Fintype.card L0) hQcoeff)

/-- Proposition 6.10's column codeword at the paper's degree: if `L0 ⊓ L1 = ⊥` and `Q` has degree
`< |L₁| / 8`, the honest column word at `α` is a Reed–Solomon codeword of degree
`< |Z_{L0}(L₁)| / 8`, using `|Z_{L0}(L₁)| = |L₁|`. -/
theorem honestStructuredColumn_mem_reedSolomonCode_at_paper_degree
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) [Fintype L0] [Fintype L1]
    (α : L00) (Q : Polynomial (Polynomial F))
    (hdisj : L0 ⊓ L1 = ⊥)
    (hQ : Q.natDegree < Fintype.card L1 / 8) :
    (fun s : structuredColumnCoordinates L0 L1 =>
      nestedPolynomialEval Q (α : F) (s : F)) ∈
      reedSolomonCode (structuredColumnCoordinates L0 L1)
        ((structuredColumnCoordinates L0 L1).card / 8) := by
  have hcard := structuredColumnCoordinates_card_eq_card_L1 L0 L1 hdisj
  simpa [hcard] using
    (honestStructuredColumn_mem_reedSolomonCode L0 L1 L00 α Q
      (Fintype.card L1 / 8) hQ)

end

end
end PCP.BenSassonSudan
