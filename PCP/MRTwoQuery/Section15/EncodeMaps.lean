import PCP.MRTwoQuery.Section15.Encoder
import PCP.MRTwoQuery.Section18.RMHadDomain
import PCP.MRTwoQuery.HadLRBridge
import PCP.MRTwoQuery.Section18.SatReconstruction
import PCP.MRTwoQuery.Section18.ProjCoreReduction
import PCP.MRTwoQuery.TreePath
import PCP.LinearAlgebra.DualCounting
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.Finsupp.Weight

/-!
# The §15 RM ◇ Had encode maps

A model of the §15 encode maps of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant
Error", for the concatenation `RM ◇ Had` of a Reed-Muller (RM) outer code with a Hadamard (Had)
inner code, and of the codeword readouts they give in the soundness analysis.

The first part (namespace `RMHadTransportAlgebra`) is the linear algebra of the RM ◇ Had
transport: after fixing an `𝕃`-basis of `𝔽`, the `𝕃`-Hadamard encoding of the coefficient
vector of a polynomial `P`, queried at the point determined by `(x, y)`, returns the RM ◇ Had
symbol of `P` at `(x, y)`.  This is proved for the support of `P` and for the fixed index of all
monomials of degree `≤ d` (`boundedMonomialIndex`, of size `binom(w + d, w)`), together with the
inverse direction: every Hadamard linear functional is the coefficient functional of a
degree-`≤ d` polynomial (used for the transport of candidate lists in Lemma 8.7).

The second part (namespace `EncodeMapsM2`) gives the encode maps themselves:

* `innerMsgToOuterTargetConcrete Q := rmEncode Q`, sending the RM part of the inner message to
  its Reed-Muller codeword;
* the message transport, the concatenation of `rmEncode P` with the `𝕃`-Hadamard encoding,
  is `ReadingSoundnessConcrete.messageTransport`;
* the path node assignment `naOf Q pointOf node := eval (pointOf node) Q`, the RM codeword
  sampled along the path (`σ(h) = f_ξ(p)`, the §17 Lagrange interpolation).

## Main results

* `m2R1_valueBridge_of_reads`: when the inner and outer reads see the same value at a shared
  slot, the inner Hadamard symbol at the read point equals the message transport there.
* `m2R3_readout_concrete`, `m2R3_leaf_value_of_split`: the node value at a leaf is the
  `innerMsgToOuterTarget` codeword sampled at the leaf's point.
* `m2R3_pathConsistent_readout`: the same readout for a path-consistent node assignment of a
  `TreePathGame`, via `TreePathGame.pathConsistent_value`.
-/

namespace PCP.MRTwoQuery
section

/-! ## §15 RM-Had transport algebra over an `𝕃`-basis of `𝔽` -/

namespace RMHadTransportAlgebra

noncomputable section

open DHK DHK.Hadamard RMHadEncoder ReadingSoundnessConcrete
open scoped BigOperators

variable {F L : Type} [Field L] [Field F] [Algebra L F]
variable {τ : ℕ}

/-- The `𝕃^τ` coordinate vector of a field element, using an explicit `𝕃`-basis of `𝔽`.
It realizes the paper's identification `𝔽 ≃ 𝕃^τ` (via `basis.equivFun`). -/
def basisVec (basis : Module.Basis (Fin τ) L F) (z : F) : Fin τ → L :=
  basis.equivFun z

/-- Basis coordinates are injective, so this is a valid `vecOf : 𝔽 ↪ 𝕃^τ` for the RM-Had
distance and transport facts. -/
theorem basisVec_injective (basis : Module.Basis (Fin τ) L F) :
    Function.Injective (basisVec basis) :=
  basis.equivFun.injective

/-- The Hadamard query `y` as an `𝕃`-linear functional on `𝔽`, after basis coordinates. -/
def basisHadFunctional (basis : Module.Basis (Fin τ) L F) (y : Fin τ → L) : F →ₗ[L] L :=
  (PCP.FiniteLinearAlgebra.piDualEquiv (Fin τ) L y).comp basis.equivFun.toLinearMap

/-- Evaluating the coordinate Hadamard symbol is the same as applying the associated
`𝕃`-linear functional on `𝔽`. -/
theorem basisHadFunctional_apply (basis : Module.Basis (Fin τ) L F) (y : Fin τ → L) (z : F) :
    basisHadFunctional basis y z = hadEncode (basisVec basis z) y := by
  simp [basisHadFunctional, basisVec, hadEncode, Codes.Hadamard.hadamard,
    PCP.FiniteLinearAlgebra.piDualEquiv_apply_apply, mul_comm]

/-- The local Hadamard query that represents "multiply by `a` in `𝔽`, then apply query `y`". -/
def localQuery (basis : Module.Basis (Fin τ) L F) (a : F) (y : Fin τ → L) : Fin τ → L :=
  fun r => basisHadFunctional basis y (a * basis r)

/-- Single-block §15 transport algebra: the `𝕃`-Hadamard query `localQuery a y` against the
coordinate vector of `c` evaluates the transported field value `a * c`. -/
theorem hadEncode_basisVec_localQuery (basis : Module.Basis (Fin τ) L F)
    (a c : F) (y : Fin τ → L) :
    hadEncode (basisVec basis c) (localQuery basis a y)
      = basisHadFunctional basis y (a * c) := by
  let lin : F →ₗ[L] L := (basisHadFunctional basis y).comp (LinearMap.mulLeft L a)
  have hlin : lin c = ∑ r : Fin τ, basis.equivFun c r • lin (basis r) := by
    calc
      lin c = lin (∑ r : Fin τ, basis.equivFun c r • basis r) := by
        rw [basis.sum_equivFun]
      _ = ∑ r : Fin τ, lin (basis.equivFun c r • basis r) := by
        rw [map_sum]
      _ = ∑ r : Fin τ, basis.equivFun c r • lin (basis r) := by
        simp
  calc
    hadEncode (basisVec basis c) (localQuery basis a y)
        = ∑ r : Fin τ, lin (basis r) * basis.equivFun c r := by
          simp [hadEncode, Codes.Hadamard.hadamard, basisVec, localQuery, lin]
    _ = ∑ r : Fin τ, basis.equivFun c r • lin (basis r) := by
      simp [smul_eq_mul, mul_comm]
    _ = lin c := hlin.symm
    _ = basisHadFunctional basis y (a * c) := rfl

/-- Coefficients of a finite family of `𝔽`-values, flattened as a single `𝕃`-Hadamard
message.  This is the packet of coefficient blocks used in the §15 transport calculation. -/
def coefficientVector {ι : Type*} (basis : Module.Basis (Fin τ) L F) (coeff : ι → F) :
    ι × Fin τ → L :=
  fun ir => basisVec basis (coeff ir.1) ir.2

/-- The matching flattened Hadamard query: each coefficient block receives the local query
for its evaluation multiplier. -/
def coefficientQuery {ι : Type*} (basis : Module.Basis (Fin τ) L F)
    (evalAt : ι → F) (y : Fin τ → L) : ι × Fin τ → L :=
  fun ir => localQuery basis (evalAt ir.1) y ir.2

/-- Finite-family §15 transport algebra.  Hadamard evaluation of all coefficient blocks with
their local queries equals the Hadamard functional of the resulting `𝔽`-linear combination. -/
theorem hadEncode_coefficientVector_query {ι : Type*} [Fintype ι]
    (basis : Module.Basis (Fin τ) L F) (coeff evalAt : ι → F) (y : Fin τ → L) :
    hadEncode (coefficientVector basis coeff) (coefficientQuery basis evalAt y)
      = basisHadFunctional basis y (∑ i : ι, evalAt i * coeff i) := by
  calc
    hadEncode (coefficientVector basis coeff) (coefficientQuery basis evalAt y)
        = ∑ i : ι, hadEncode (basisVec basis (coeff i)) (localQuery basis (evalAt i) y) := by
          unfold hadEncode Codes.Hadamard.hadamard coefficientVector coefficientQuery
          rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = ∑ i : ι, basisHadFunctional basis y (evalAt i * coeff i) := by
      simp [hadEncode_basisVec_localQuery]
    _ = basisHadFunctional basis y (∑ i : ι, evalAt i * coeff i) := by
      rw [map_sum]

/-- The Hadamard-domain linear functional represented by a flattened coefficient packet,
after choosing coordinates between the Hadamard ambient space and `ι × Fin τ`. -/
def coefficientHadamardFunctional {ι : Type*} [Fintype ι] {m : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin m → L) ≃ₗ[L] (ι × Fin τ → L)) (coeff : ι → F) :
    (Fin m → L) →ₗ[L] L :=
  (PCP.FiniteLinearAlgebra.piDualEquiv (ι × Fin τ) L
    (coefficientVector basis coeff)).comp coord.toLinearMap

/-- Applying the coefficient functional is exactly Hadamard evaluation of the flattened
coefficient vector. -/
theorem coefficientHadamardFunctional_apply {ι : Type*} [Fintype ι] {m : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin m → L) ≃ₗ[L] (ι × Fin τ → L)) (coeff : ι → F) (z : Fin m → L) :
    coefficientHadamardFunctional basis coord coeff z =
      hadEncode (coefficientVector basis coeff) (coord z) := by
  simp [coefficientHadamardFunctional, hadEncode, Codes.Hadamard.hadamard,
    PCP.FiniteLinearAlgebra.piDualEquiv_apply_apply]

/-- §15 coefficient-vector evaluation law: querying the associated Hadamard functional at the
transported local query gives the `𝔽`-linear combination, interpreted through the
basis-Hadamard functional. -/
theorem coefficientHadamardFunctional_query {ι : Type*} [Fintype ι] {m : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin m → L) ≃ₗ[L] (ι × Fin τ → L))
    (coeff evalAt : ι → F) (y : Fin τ → L) :
    coefficientHadamardFunctional basis coord coeff
        (coord.symm (coefficientQuery basis evalAt y))
      = basisHadFunctional basis y (∑ i : ι, evalAt i * coeff i) := by
  rw [coefficientHadamardFunctional_apply]
  rw [LinearEquiv.apply_symm_apply]
  exact hadEncode_coefficientVector_query basis coeff evalAt y

variable {w : ℕ}

/-! ### Fixed degree-`≤ d` coefficient packets

The first §15 algebra above is support-indexed: its coefficient packet has one block for each
monomial actually appearing in a particular polynomial `P`.  Lemma 8.7 needs the paper's fixed
Hadamard coefficient domain instead: one block for every monomial of total degree `≤ d`, where
`d` is the RM encoding degree.  The next declarations build that fixed packet and prove the same
evaluation law over it. -/

/-- The index set of monomials of total degree at most `d` in `w` variables: the paper's fixed
Hadamard coefficient domain. -/
def boundedMonomialIndex (w d : ℕ) : Type :=
  {m : Fin w →₀ ℕ // Finsupp.degree m ≤ d}

noncomputable instance boundedMonomialIndex.fintype (w d : ℕ) :
    Fintype (boundedMonomialIndex w d) :=
  Set.Finite.fintype (Finsupp.finite_of_degree_le (σ := Fin w) d)

/-- `Finsupp.degree` of a `Fin w →₀ ℕ` is the full sum over `Fin w` (terms outside the
support vanish). -/
theorem boundedMonomialIndex_degree_eq_sum (w : ℕ) (m : Fin w →₀ ℕ) :
    Finsupp.degree m = ∑ i, m i := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ m.support)]
  intro i _ hi
  exact Finsupp.notMem_support_iff.mp hi

/-- The slack-coordinate bijection: a `Fin w → ℕ` of sum `≤ d` extends uniquely to a
`Fin (w+1) → ℕ` of sum exactly `d` by recording the slack `d - ∑ f` in the last coordinate.
This is the stars-and-bars core. -/
noncomputable def boundedMonomialSlackEquiv (w d : ℕ) :
    {f : Fin w → ℕ // ∑ i, f i ≤ d} ≃ {g : Fin (w + 1) → ℕ // ∑ i, g i = d} where
  toFun f := ⟨Fin.snoc f.1 (d - ∑ i, f.1 i), by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega⟩
  invFun g := ⟨fun i => g.1 (Fin.castSucc i), by
    have h := g.2; rw [Fin.sum_univ_castSucc] at h
    have : (∑ i, g.1 (Fin.castSucc i)) ≤ d := by omega
    exact this⟩
  left_inv f := by apply Subtype.ext; funext i; simp [Fin.snoc_castSucc]
  right_inv g := by
    apply Subtype.ext; funext i; simp only []
    refine Fin.lastCases ?_ ?_ i
    · have h := g.2; rw [Fin.sum_univ_castSucc] at h; simp only [Fin.snoc_last]; omega
    · intro j; simp [Fin.snoc_castSucc]

/-- The bounded-monomial index is in bijection with `Fin w → ℕ` functions of sum `≤ d`
(`Finsupp` to plain function, degree to sum). -/
noncomputable def boundedMonomialIndexFunEquiv (w d : ℕ) :
    boundedMonomialIndex w d ≃ {f : Fin w → ℕ // ∑ i, f i ≤ d} :=
  Finsupp.equivFunOnFinite.subtypeEquiv (fun m => by
    rw [boundedMonomialIndex_degree_eq_sum]; rfl)

/-- A `Fin (w+1) → ℕ` of sum exactly `d` is in bijection with a `Fin (w+1) →₀ ℕ` whose
`sum (fun _ => id)` (= degree) is `d`. -/
noncomputable def boundedMonomialSumFinsuppEquiv (w d : ℕ) :
    {g : Fin (w + 1) → ℕ // ∑ i, g i = d} ≃
      {P : Fin (w + 1) →₀ ℕ // (P.sum fun _ => id) = d} :=
  Finsupp.equivFunOnFinite.symm.subtypeEquiv (fun g => by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl)

/-- **The number of degree-`≤ d` monomials in `w` variables is `binom(w + d, w)`.**  Proved by
the stars-and-bars bijection `boundedMonomialIndex w d ≃ Sym (Fin (w+1)) d` and
`Sym.card_sym_fin_eq_multichoose`. -/
theorem boundedMonomialIndex_card (w d : ℕ) :
    Fintype.card (boundedMonomialIndex w d) = Nat.choose (w + d) w := by
  have e : boundedMonomialIndex w d ≃ Sym (Fin (w + 1)) d :=
    (boundedMonomialIndexFunEquiv w d).trans
      ((boundedMonomialSlackEquiv w d).trans
        ((boundedMonomialSumFinsuppEquiv w d).trans
          (Sym.equivNatSum (Fin (w + 1)) d).symm))
  rw [Fintype.card_congr e, Sym.card_sym_fin_eq_multichoose, Nat.multichoose_eq]
  rw [show w + 1 + d - 1 = w + d by omega]
  rw [← Nat.choose_symm (by omega : d ≤ w + d)]
  congr 1
  omega

/-- The coefficient of a polynomial on the fixed degree-`≤ d` monomial index. -/
def fixedDegreeCoeff (d : ℕ) (P : MvPolynomial (Fin w) F) :
    boundedMonomialIndex w d → F :=
  fun m => P.coeff m.1

/-- The monomial-evaluation multiplier at `x`, on the fixed degree-`≤ d` monomial index. -/
def fixedDegreeEval (d : ℕ) (x : Fin w → F) : boundedMonomialIndex w d → F :=
  fun m => ∏ i : Fin w, x i ^ m.1 i

/-- A polynomial's support is contained in the fixed monomial index whenever
`P.totalDegree ≤ d`. -/
theorem support_subset_boundedMonomialIndex (d : ℕ) (P : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ d) :
    ∀ m ∈ P.support, Finsupp.degree m ≤ d := by
  intro m hm
  rw [Finsupp.degree_apply]
  exact (MvPolynomial.le_totalDegree hm).trans hPdeg

/-- Summing the fixed degree-`≤ d` coefficient packet against monomial evaluations recovers
ordinary polynomial evaluation.  Terms not in the support vanish by their coefficient. -/
theorem fixedDegree_sum_eq_eval (d : ℕ) (P : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ d) (x : Fin w → F) :
    (∑ m : boundedMonomialIndex w d, fixedDegreeEval d x m * fixedDegreeCoeff d P m) =
      MvPolynomial.eval x P := by
  classical
  let emb : P.support ↪ boundedMonomialIndex w d :=
    { toFun := fun m => ⟨m.1, support_subset_boundedMonomialIndex d P hPdeg m.1 m.2⟩
      inj' := by
        intro a b h
        apply Subtype.ext
        exact congrArg (fun m : boundedMonomialIndex w d => m.1) h }
  let active : Finset (boundedMonomialIndex w d) :=
    Finset.univ.filter fun m => m.1 ∈ P.support
  have hactive :
      active = P.support.attach.map emb := by
    ext m
    constructor
    · intro hm
      have hm_support : m.1 ∈ P.support := by
        simpa [active] using hm
      refine Finset.mem_map.mpr ?_
      refine ⟨⟨m.1, hm_support⟩, by simp, ?_⟩
      apply Subtype.ext
      rfl
    · intro hm
      rcases Finset.mem_map.mp hm with ⟨mSupport, _hmSupport, hm_eq⟩
      have hsupport : m.1 ∈ P.support := by
        rw [← hm_eq]
        exact mSupport.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hsupport⟩
  calc
    (∑ m : boundedMonomialIndex w d, fixedDegreeEval d x m * fixedDegreeCoeff d P m)
        = ∑ m ∈ active, fixedDegreeEval d x m * fixedDegreeCoeff d P m := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro m _ hm_not_active
          have hm_not_support : m.1 ∉ P.support := by
            intro hm_support
            have hm_active : m ∈ active := by
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_support⟩
            exact hm_not_active hm_active
          have hcoeff : P.coeff m.1 = 0 := MvPolynomial.notMem_support_iff.mp hm_not_support
          simp [fixedDegreeCoeff, hcoeff]
    _ = ∑ m : P.support, (∏ i : Fin w, x i ^ m.1 i) * P.coeff m.1 := by
          rw [hactive, Finset.sum_map]
          simp [emb, fixedDegreeEval, fixedDegreeCoeff]
          rfl
    _ = MvPolynomial.eval x P := by
          rw [MvPolynomial.eval_eq']
          rw [← P.support.sum_attach]
          simp [mul_comm]

/-- The fixed degree-`≤ d` coefficient packet, flattened into `𝕃`-coordinates. -/
def fixedDegreeCoefficientVector (basis : Module.Basis (Fin τ) L F) (d : ℕ)
    (P : MvPolynomial (Fin w) F) : boundedMonomialIndex w d × Fin τ → L :=
  coefficientVector basis (fixedDegreeCoeff d P)

/-- The fixed degree-`≤ d` local Hadamard query attached to an RM-Had point `(x,y)`. -/
def fixedDegreeCoefficientQuery (basis : Module.Basis (Fin τ) L F) (d : ℕ)
    (x : Fin w → F) (y : Fin τ → L) : boundedMonomialIndex w d × Fin τ → L :=
  coefficientQuery basis (fixedDegreeEval d x) y

/-- Fixed-domain §15 transport algebra: Hadamard evaluation of the full degree-`≤ d`
coefficient packet at the query determined by `(x,y)` is the RM-Had value of `P` at `(x,y)`. -/
theorem hadEncode_fixedDegreeCoefficientQuery
    [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L]
    (basis : Module.Basis (Fin τ) L F) (d : ℕ) (P : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ d) (x : Fin w → F) (y : Fin τ → L) :
    hadEncode (fixedDegreeCoefficientVector basis d P)
        (fixedDegreeCoefficientQuery basis d x y)
      = ReadingSoundnessConcrete.messageTransport (basisVec basis) P (x, y) := by
  rw [fixedDegreeCoefficientVector, fixedDegreeCoefficientQuery,
    hadEncode_coefficientVector_query, fixedDegree_sum_eq_eval d P hPdeg,
    basisHadFunctional_apply, ReadingSoundnessConcrete.messageTransport_eq]

/-- The associated Hadamard point in a `Fin M → L` coordinate system, obtained from
the fixed degree-`≤ d` coefficient query for an RM-Had point `(x,y)`. -/
def fixedDegreeAssociatedQuery {M : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ (boundedMonomialIndex w d × Fin τ → L))
    (x : Fin w → F) (y : Fin τ → L) : Fin M → L :=
  coord.symm (fixedDegreeCoefficientQuery basis d x y)

/-- Linear-coordinate form of `fixedDegreeAssociatedQuery`, used when the Hadamard ambient
space is identified with the fixed coefficient packet by a linear equivalence. -/
def fixedDegreeAssociatedLinearQuery {M : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (x : Fin w → F) (y : Fin τ → L) : Fin M → L :=
  coord.symm (fixedDegreeCoefficientQuery basis d x y)

/-- Fixed-domain §15 Lemma 8.7 evaluation law in an associated-Hadamard coordinate system.
This is the point-transform identity that turns an RM-Had point `(x,y)` into a query of the
Hadamard left reader (Had-LR) on the coefficient domain. -/
theorem coefficientHadamardFunctional_fixedDegree_query
    [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] {M : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ d)
    (x : Fin w → F) (y : Fin τ → L) :
    coefficientHadamardFunctional basis coord (fixedDegreeCoeff d P)
        (fixedDegreeAssociatedLinearQuery basis coord x y)
      = ReadingSoundnessConcrete.messageTransport (basisVec basis) P (x, y) := by
  rw [fixedDegreeAssociatedLinearQuery, coefficientHadamardFunctional_apply,
    LinearEquiv.apply_symm_apply, fixedDegreeCoefficientQuery,
    hadEncode_coefficientVector_query, fixedDegree_sum_eq_eval d P hPdeg,
    basisHadFunctional_apply, ReadingSoundnessConcrete.messageTransport_eq]

section AssociatedHadamardDomain

variable [Fintype L] [DecidableEq L]

/-- The associated Hadamard decoded message on the fixed coefficient domain.  It is the
`L`-linear functional represented by the flattened degree-`≤ d` coefficient packet of `P`. -/
def fixedDegreeAssociatedHadamardDecoded {M : ℕ}
    (d : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (P : MvPolynomial (Fin w) F) :
    (hadamardFunctionDomain L M).Decoded :=
  hadamardDecodedEval (F := L) (m := M)
    (coefficientHadamardFunctional basis coord (fixedDegreeCoeff d P))

/-- Evaluation of the associated fixed-degree Hadamard decoded message is the coefficient
functional applied to the ambient Hadamard point. -/
theorem fixedDegreeAssociatedHadamardDecoded_apply {M : ℕ}
    (d : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (P : MvPolynomial (Fin w) F)
    (z : (hadamardFunctionDomain L M).Point) :
    (fixedDegreeAssociatedHadamardDecoded d basis coord P).1 z =
      coefficientHadamardFunctional basis coord (fixedDegreeCoeff d P) z := by
  rfl

/-- The associated Hadamard encoded message on the fixed coefficient domain.  The
Hadamard domain `hadamardFunctionDomain L M` uses the same linear maps for encoded and decoded messages. -/
def fixedDegreeAssociatedHadamardEncoded {M : ℕ}
    (d : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (P : MvPolynomial (Fin w) F) :
    (hadamardFunctionDomain L M).Encoded :=
  ⟨fun z : (hadamardFunctionDomain L M).Point =>
      coefficientHadamardFunctional basis coord (fixedDegreeCoeff d P) z,
    ⟨coefficientHadamardFunctional basis coord (fixedDegreeCoeff d P), rfl⟩⟩

/-- Encoding and then decoding the associated fixed-degree Hadamard message gives the decoded
message with the same coefficient functional. -/
theorem fixedDegreeAssociatedHadamardEncoded_toDecoded {M : ℕ}
    (d : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (P : MvPolynomial (Fin w) F) :
    FunctionDomain.encodedToDecoded (hadamardFunctionDomain L M)
        (fixedDegreeAssociatedHadamardEncoded d basis coord P) =
      fixedDegreeAssociatedHadamardDecoded d basis coord P := by
  rfl

/-- §15 fixed-degree source-message transport law in `FunctionDomain` form: querying the
associated Hadamard decoded message at the point determined by `(x,y)` gives the RM-Hadamard
symbol of `P` at `(x,y)`. -/
theorem fixedDegreeAssociatedHadamardDecoded_query
    [Fintype F] [DecidableEq F] {M : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ d)
    (x : Fin w → F) (y : Fin τ → L) :
    (fixedDegreeAssociatedHadamardDecoded d basis coord P).1
        (fixedDegreeAssociatedLinearQuery basis coord x y) =
      ReadingSoundnessConcrete.messageTransport (basisVec basis) P (x, y) :=
  coefficientHadamardFunctional_fixedDegree_query basis coord P hPdeg x y

/-- Encoded-message version of the same §15 query law, the form used by the Had-LR uniform
encoding before the message is coerced to a decoded message. -/
theorem fixedDegreeAssociatedHadamardEncoded_query
    [Fintype F] [DecidableEq F] {M : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ d)
    (x : Fin w → F) (y : Fin τ → L) :
    (FunctionDomain.encodedToDecoded (hadamardFunctionDomain L M)
        (fixedDegreeAssociatedHadamardEncoded d basis coord P)).1
        (fixedDegreeAssociatedLinearQuery basis coord x y) =
      ReadingSoundnessConcrete.messageTransport (basisVec basis) P (x, y) := by
  rw [fixedDegreeAssociatedHadamardEncoded_toDecoded d]
  exact fixedDegreeAssociatedHadamardDecoded_query basis coord P hPdeg x y

/-- Rebuild a degree-`≤ d` polynomial from an arbitrary coefficient function on the fixed
bounded-monomial index.  This is the algebraic inverse direction needed by Lemma 8.7's
candidate-list transport: each Hadamard linear functional supplies one coefficient block for
each bounded monomial. -/
def fixedDegreePolynomialOfCoefficients (d : ℕ)
    (coeff : boundedMonomialIndex w d → F) : MvPolynomial (Fin w) F :=
  ∑ m : boundedMonomialIndex w d, MvPolynomial.monomial m.1 (coeff m)

/-- The coefficient of the rebuilt fixed-degree polynomial at one of its indexed monomials is
the supplied coefficient. -/
theorem fixedDegreePolynomialOfCoefficients_coeff (d : ℕ)
    (coeff : boundedMonomialIndex w d → F) (m : boundedMonomialIndex w d) :
    (fixedDegreePolynomialOfCoefficients (F := F) (w := w) d coeff).coeff m.1 =
      coeff m := by
  classical
  unfold fixedDegreePolynomialOfCoefficients
  rw [MvPolynomial.coeff_sum]
  change
    (∑ m' : boundedMonomialIndex w d,
      (MvPolynomial.monomial m'.1 (coeff m')).coeff m.1) = coeff m
  calc
    (∑ m' : boundedMonomialIndex w d,
        (MvPolynomial.monomial m'.1 (coeff m')).coeff m.1)
        = (MvPolynomial.monomial m.1 (coeff m)).coeff m.1 := by
          refine Finset.sum_eq_single m ?_ ?_
          · intro m' _hm' hm_ne
            rw [MvPolynomial.coeff_monomial]
            exact ite_eq_right (fun hmono => hm_ne (Subtype.ext hmono).symm)
          · intro hm_not_mem
            exact (hm_not_mem (Finset.mem_univ m)).elim
    _ = coeff m := by
          rw [MvPolynomial.coeff_monomial]
          exact ite_eq_left rfl

/-- The rebuilt fixed-degree polynomial has total degree at most `d`, because every monomial
appearing in the sum is indexed by `boundedMonomialIndex w d`. -/
theorem fixedDegreePolynomialOfCoefficients_totalDegree_le (d : ℕ)
    (coeff : boundedMonomialIndex w d → F) :
    (fixedDegreePolynomialOfCoefficients (F := F) (w := w) d coeff).totalDegree ≤ d := by
  classical
  unfold fixedDegreePolynomialOfCoefficients
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro m _hm
  exact (MvPolynomial.totalDegree_monomial_le m.1 (coeff m)).trans m.2

/-- The coefficient block of a Hadamard linear functional after moving it to the fixed
monomial-coordinate space.  This uses the dual of the coordinate equivalence, not the raw
forward map, so it is correct for an arbitrary linear coordinate identification. -/
def fixedDegreeBlockCoefficientsOfFunctional {M : ℕ}
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (Λ : (Fin M → L) →ₗ[L] L) :
    boundedMonomialIndex w d × Fin τ → L :=
  (PCP.FiniteLinearAlgebra.piDualEquiv (boundedMonomialIndex w d × Fin τ) L).symm
    (Λ.comp coord.symm.toLinearMap)

/-- Group the `τ` coordinates of each bounded-monomial block back into an `F` coefficient
using the chosen `L`-basis of `F`. -/
def fixedDegreeCoeffOfHadamardFunctional {M : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (Λ : (Fin M → L) →ₗ[L] L) :
    boundedMonomialIndex w d → F :=
  fun m =>
    basis.equivFun.symm
      (fun r => fixedDegreeBlockCoefficientsOfFunctional (d := d) (w := w) coord Λ (m, r))

omit [Fintype L] [DecidableEq L] in
/-- Applying `basisVec` to the reconstructed `F` coefficient recovers exactly the Hadamard
coefficient block of the original linear functional. -/
theorem basisVec_fixedDegreeCoeffOfHadamardFunctional {M : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (Λ : (Fin M → L) →ₗ[L] L) (m : boundedMonomialIndex w d) :
    basisVec basis (fixedDegreeCoeffOfHadamardFunctional (d := d) (w := w) basis coord Λ m) =
      fun r => fixedDegreeBlockCoefficientsOfFunctional (d := d) (w := w) coord Λ (m, r) := by
  unfold basisVec fixedDegreeCoeffOfHadamardFunctional
  exact LinearEquiv.apply_symm_apply basis.equivFun _

/-- The degree-`≤ d` polynomial represented by an arbitrary Hadamard linear functional on the
associated coefficient domain. -/
def fixedDegreePolynomialOfHadamardFunctional {M : ℕ}
    (d : ℕ) (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (Λ : (Fin M → L) →ₗ[L] L) : MvPolynomial (Fin w) F :=
  fixedDegreePolynomialOfCoefficients d
    (fixedDegreeCoeffOfHadamardFunctional (d := d) (w := w) basis coord Λ)

omit [Fintype L] [DecidableEq L] in
/-- The polynomial recovered from a Hadamard functional satisfies the fixed degree bound. -/
theorem fixedDegreePolynomialOfHadamardFunctional_totalDegree_le {M : ℕ}
    (d : ℕ) (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (Λ : (Fin M → L) →ₗ[L] L) :
    (fixedDegreePolynomialOfHadamardFunctional (F := F) (L := L) (τ := τ) (w := w)
        d basis coord Λ).totalDegree ≤ d :=
  fixedDegreePolynomialOfCoefficients_totalDegree_le d _

omit [Fintype L] [DecidableEq L] in
/-- The fixed-degree coefficient packet of the recovered polynomial is the coefficient packet
decoded from the Hadamard functional. -/
theorem fixedDegreeCoeff_fixedDegreePolynomialOfHadamardFunctional {M : ℕ}
    (d : ℕ) (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (Λ : (Fin M → L) →ₗ[L] L) :
    fixedDegreeCoeff d
        (fixedDegreePolynomialOfHadamardFunctional (F := F) (L := L) (τ := τ) (w := w)
          d basis coord Λ) =
      fixedDegreeCoeffOfHadamardFunctional (d := d) (w := w) basis coord Λ := by
  funext m
  exact fixedDegreePolynomialOfCoefficients_coeff d
    (fixedDegreeCoeffOfHadamardFunctional (d := d) (w := w) basis coord Λ) m

omit [Fintype L] [DecidableEq L] in
/-- The coefficient vector of the recovered polynomial is exactly the block coefficient vector
dual to the original Hadamard functional. -/
theorem fixedDegreeCoefficientVector_fixedDegreePolynomialOfHadamardFunctional {M : ℕ}
    (d : ℕ) (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (Λ : (Fin M → L) →ₗ[L] L) :
    fixedDegreeCoefficientVector basis d
        (fixedDegreePolynomialOfHadamardFunctional (F := F) (L := L) (τ := τ) (w := w)
          d basis coord Λ) =
      fixedDegreeBlockCoefficientsOfFunctional (d := d) (w := w) coord Λ := by
  funext mr
  cases mr with
  | mk m r =>
      unfold fixedDegreeCoefficientVector coefficientVector
      rw [fixedDegreeCoeff_fixedDegreePolynomialOfHadamardFunctional]
      exact congrFun (basisVec_fixedDegreeCoeffOfHadamardFunctional
        (d := d) (w := w) basis coord Λ m) r

omit [Fintype L] [DecidableEq L] in
/-- Reconstructing a polynomial from a Hadamard functional and then taking its associated
coefficient-domain functional gives back the original functional. -/
theorem coefficientHadamardFunctional_fixedDegreePolynomialOfHadamardFunctional {M : ℕ}
    (d : ℕ) (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (Λ : (Fin M → L) →ₗ[L] L) :
    coefficientHadamardFunctional basis coord
        (fixedDegreeCoeff d
          (fixedDegreePolynomialOfHadamardFunctional (F := F) (L := L) (τ := τ) (w := w)
            d basis coord Λ)) =
      Λ := by
  apply LinearMap.ext
  intro z
  let blockCoeff :
      boundedMonomialIndex w d × Fin τ → L :=
    fixedDegreeBlockCoefficientsOfFunctional (d := d) (w := w) coord Λ
  have hcoeff :
      coefficientVector basis
          (fixedDegreeCoeff d
            (fixedDegreePolynomialOfHadamardFunctional (F := F) (L := L) (τ := τ) (w := w)
              d basis coord Λ)) =
        blockCoeff := by
    funext mr
    cases mr with
    | mk m r =>
        change
          basisVec basis
              (fixedDegreeCoeff d
                (fixedDegreePolynomialOfHadamardFunctional (F := F) (L := L) (τ := τ) (w := w)
                  d basis coord Λ) m) r =
            blockCoeff (m, r)
        rw [fixedDegreeCoeff_fixedDegreePolynomialOfHadamardFunctional]
        exact congrFun (basisVec_fixedDegreeCoeffOfHadamardFunctional
          (d := d) (w := w) basis coord Λ m) r
  have hdual :
      PCP.FiniteLinearAlgebra.piDualEquiv (boundedMonomialIndex w d × Fin τ) L blockCoeff =
        Λ.comp coord.symm.toLinearMap := by
    unfold blockCoeff fixedDegreeBlockCoefficientsOfFunctional
    exact LinearEquiv.apply_symm_apply
      (PCP.FiniteLinearAlgebra.piDualEquiv (boundedMonomialIndex w d × Fin τ) L)
      (Λ.comp coord.symm.toLinearMap)
  calc
    coefficientHadamardFunctional basis coord
        (fixedDegreeCoeff d
          (fixedDegreePolynomialOfHadamardFunctional (F := F) (L := L) (τ := τ) (w := w)
            d basis coord Λ)) z
        = PCP.FiniteLinearAlgebra.piDualEquiv (boundedMonomialIndex w d × Fin τ) L
            blockCoeff (coord z) := by
          simp [coefficientHadamardFunctional, hcoeff, blockCoeff]
    _ = (Λ.comp coord.symm.toLinearMap) (coord z) := by
          rw [hdual]
    _ = Λ z := by
          simp

/-- Inverse §15 evaluation law: pulling an arbitrary Hadamard decoded linear functional back
to its degree-`≤ d` RM polynomial makes the RM-Hadamard query at `(x,y)` equal the original
Hadamard query at the associated coefficient-domain point. -/
theorem fixedDegreePolynomialOfHadamardFunctional_query
    [Fintype F] [DecidableEq F] {M : ℕ}
    (d : ℕ) (basis : Module.Basis (Fin τ) L F)
    (coord : (Fin M → L) ≃ₗ[L] (boundedMonomialIndex w d × Fin τ → L))
    (Λ : (Fin M → L) →ₗ[L] L) (x : Fin w → F) (y : Fin τ → L) :
    ReadingSoundnessConcrete.messageTransport (basisVec basis)
        (fixedDegreePolynomialOfHadamardFunctional (F := F) (L := L) (τ := τ) (w := w)
          d basis coord Λ) (x, y) =
      Λ (fixedDegreeAssociatedLinearQuery basis coord x y) := by
  have hquery :=
    coefficientHadamardFunctional_fixedDegree_query
      (d := d) basis coord
      (fixedDegreePolynomialOfHadamardFunctional (F := F) (L := L) (τ := τ) (w := w)
        d basis coord Λ)
      (fixedDegreePolynomialOfHadamardFunctional_totalDegree_le
        (F := F) (L := L) (τ := τ) (w := w) d basis coord Λ)
      x y
  rw [coefficientHadamardFunctional_fixedDegreePolynomialOfHadamardFunctional] at hquery
  exact hquery.symm

end AssociatedHadamardDomain

/-- The coefficient indexed by a monomial in the support of a Reed-Muller polynomial. -/
def polynomialSupportCoeff (P : MvPolynomial (Fin w) F) : P.support → F :=
  fun m => P.coeff m.1

/-- The monomial-evaluation multiplier at a point `x`, indexed by the polynomial support. -/
def polynomialSupportEval (P : MvPolynomial (Fin w) F) (x : Fin w → F) :
    P.support → F :=
  fun m => ∏ i : Fin w, x i ^ m.1 i

/-- Expanding a multivariate polynomial over its finite support gives its usual evaluation. -/
theorem polynomialSupport_sum_eq_eval (P : MvPolynomial (Fin w) F) (x : Fin w → F) :
    (∑ m : P.support, polynomialSupportEval P x m * polynomialSupportCoeff P m)
      = MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq']
  rw [← P.support.sum_attach]
  simp [polynomialSupportEval, polynomialSupportCoeff, mul_comm]

/-- Polynomial-support specialization of the §15 RM-Had transport algebra: a Hadamard query
against the flattened coefficient blocks returns the RM-Had transport value at `(x,y)`. -/
theorem hadEncode_polynomialSupport_transport
    [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L]
    (basis : Module.Basis (Fin τ) L F) (P : MvPolynomial (Fin w) F)
    (x : Fin w → F) (y : Fin τ → L) :
    hadEncode
        (coefficientVector basis (polynomialSupportCoeff P))
        (coefficientQuery basis (polynomialSupportEval P x) y)
      = ReadingSoundnessConcrete.messageTransport (basisVec basis) P (x, y) := by
  rw [hadEncode_coefficientVector_query, polynomialSupport_sum_eq_eval]
  rw [basisHadFunctional_apply, ReadingSoundnessConcrete.messageTransport_eq]

/-- Polynomial-support form of §15 Lemma 8.7: after choosing coordinates between the Hadamard
ambient space and the coefficient blocks of `P`, Hadamard evaluation agrees with the RM-Had
transport value at `(x,y)`. -/
theorem coefficientHadamardFunctional_polynomialSupport_transport
    [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] {m : ℕ}
    (basis : Module.Basis (Fin τ) L F)
    (P : MvPolynomial (Fin w) F)
    (coord : (Fin m → L) ≃ₗ[L] (P.support × Fin τ → L))
    (x : Fin w → F) (y : Fin τ → L) :
    coefficientHadamardFunctional basis coord (polynomialSupportCoeff P)
        (coord.symm (coefficientQuery basis (polynomialSupportEval P x) y))
      = ReadingSoundnessConcrete.messageTransport (basisVec basis) P (x, y) := by
  rw [coefficientHadamardFunctional_query, polynomialSupport_sum_eq_eval]
  rw [basisHadFunctional_apply, ReadingSoundnessConcrete.messageTransport_eq]

end

end RMHadTransportAlgebra

namespace EncodeMapsM2

noncomputable section

open DHK DHK.Hadamard RMHadEncoder ReadingSoundnessConcrete TreePathGame

variable {F L : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L]
variable {τ w : ℕ}

/-! ## The two §15 encode maps -/

/-- The §15 map `innerMsgToOuterTarget` for Reed-Muller messages: every vertex `b_out` is sent
to the Reed-Muller codeword associated with `f_{b_out,i}`.  The map takes only the RM part
`Q : 𝔽[X₁…X_w]` of the inner message and returns its evaluation table
`rmEncode Q = fun x => eval x Q`, matching the field `Section18Geometry.innerMsgToOuterTarget`. -/
def innerMsgToOuterTargetConcrete (Q : MvPolynomial (Fin w) F) : (Fin w → F) → F :=
  rmEncode Q

omit [Fintype F] [DecidableEq F] in
/-- `innerMsgToOuterTargetConcrete Q` is the RM evaluation table `x ↦ eval x Q`. -/
theorem innerMsgToOuterTargetConcrete_apply (Q : MvPolynomial (Fin w) F) (x : Fin w → F) :
    innerMsgToOuterTargetConcrete Q x = MvPolynomial.eval x Q := rfl

/-- The path node assignment (`σ(h) = f_ξ(p)`: the RM codeword `f_ξ` sampled at each node's
point `p = P_{a_out,ξ_out}(h)`, as in the §17 Lagrange interpolation).  Given the per-node point
map `pointOf` and the RM part `Q`, the node value is `Q` evaluated at the node's point. -/
def naOf {Node : Type*} (Q : MvPolynomial (Fin w) F) (pointOf : Node → (Fin w → F))
    (node : Node) : F :=
  MvPolynomial.eval (pointOf node) Q

omit [Fintype F] [DecidableEq F] in
/-- `naOf` is the RM codeword sampled at the node's point. -/
theorem naOf_apply {Node : Type*} (Q : MvPolynomial (Fin w) F)
    (pointOf : Node → (Fin w → F)) (node : Node) :
    naOf Q pointOf node = MvPolynomial.eval (pointOf node) Q := rfl

/-! ## The value identity from the two reads

The inner read value `innerValue Q (p,y) = φ(eval p Q)(y)` equals the transport
`messageTransport P (p,y) = φ(eval p P)(y)` whenever the inner read and the outer read at a
shared slot see the same value.  The two reads give `hRM : eval p Q = eval p P` by
`reads_force_agreement`, and `readingSoundness_concrete` applies `φ` to both sides. -/

omit [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] in
/-- **The value identity from two reads.**  `rmInner` and `rmOuter` are the RM base-layer
evaluations of the inner and outer decoded messages at the slot points `innerSlotPt` and
`outerSlotPt`; `hInner` and `hOuter` are the read relations (`rmInner j = eval (innerSlotPt j)
Q`, and likewise for the outer read), and `hSamePt`, `hSameEval` say the two reads share the
slot `j0`.  Then the inner `𝕃`-Hadamard value at the read point equals the outer message
transport there.

Proof: `reads_force_agreement` on the RM layer (`fin := eval · Q`, `fout := eval · P`) gives
`eval (outerSlotPt j0) Q = eval (outerSlotPt j0) P`, and `readingSoundness_concrete` applies the
symbol map `φ` to both sides. -/
theorem m2R1_valueBridge_of_reads {Slot : Type*}
    (P Q : MvPolynomial (Fin w) F) (vecOf : F → (Fin τ → L))
    (rmInner rmOuter : Slot → F)
    (innerSlotPt outerSlotPt : Slot → (Fin w → F))
    (j0 : Slot) (y : Fin τ → L)
    (hInner : ∀ j, rmInner j = MvPolynomial.eval (innerSlotPt j) Q)
    (hOuter : ∀ j, rmOuter j = MvPolynomial.eval (outerSlotPt j) P)
    (hSamePt : innerSlotPt j0 = outerSlotPt j0)
    (hSameEval : rmInner j0 = rmOuter j0) :
    innerValue vecOf Q (outerSlotPt j0, y)
      = messageTransport vecOf P (outerSlotPt j0, y) := by
  -- Read-forcing on the RM base layer: the two reads at the shared slot force the RM-parts
  -- to agree at the read point.
  have hRM : MvPolynomial.eval (outerSlotPt j0) Q = MvPolynomial.eval (outerSlotPt j0) P :=
    reads_force_agreement rmInner rmOuter innerSlotPt outerSlotPt
      (fun x => MvPolynomial.eval x Q) (fun x => MvPolynomial.eval x P)
      j0 hInner hOuter hSamePt hSameEval
  -- Apply the symbol map `φ`.
  exact readingSoundness_concrete vecOf P Q (outerSlotPt j0) y hRM

/-! ## The codeword readout at a leaf -/

omit [Fintype F] [DecidableEq F] in
/-- The path node value at the leaf equals the `innerMsgToOuterTarget` codeword sampled at the
leaf's point.  Both sides unfold to `MvPolynomial.eval (pointOf leafNode) Q`. -/
theorem m2R3_readout_concrete {Node : Type*} (Q : MvPolynomial (Fin w) F)
    (pointOf : Node → (Fin w → F)) (leafNode : Node) :
    naOf Q pointOf leafNode
      = innerMsgToOuterTargetConcrete Q (pointOf leafNode) := rfl

omit [Fintype F] [DecidableEq F] in
/-- The §17 reconstructed leaf value equals the `innerMsgToOuterTarget` codeword, through
`reconstruct_leaf_eq_of_split`: the path step is the hypothesis
`leafEvalRecon leafNode = naOf Q pointOf leafNode`, and the codeword step is
`m2R3_readout_concrete`. -/
theorem m2R3_leaf_value_of_split {Node : Type*} (Q : MvPolynomial (Fin w) F)
    (pointOf : Node → (Fin w → F)) (leafNode : Node)
    (leafEvalRecon : Node → F)
    (hRecon : leafEvalRecon leafNode = naOf Q pointOf leafNode) :
    leafEvalRecon leafNode
      = innerMsgToOuterTargetConcrete Q (pointOf leafNode) :=
  reconstruct_leaf_eq_of_split leafEvalRecon (naOf Q pointOf)
    (innerMsgToOuterTargetConcrete Q (pointOf leafNode)) leafNode
    hRecon (m2R3_readout_concrete Q pointOf leafNode)

/-! ## The codeword readout for a path-consistent assignment

Here the readout is connected to `TreePathGame.pathConsistent_value`
(`na (nodeAt leaf h) = P leaf h`).  When the path strategy's answer `P leaf h` at depth `h` is
the RM codeword sampled at the path point `pointSpec leaf h` (`σ(h) = f_ξ(p)`), the node
assignment value `na (nodeAt leaf h)` is the `innerMsgToOuterTarget` codeword there.

`hRange : G.Range = F` identifies the game's `Range` type with the field `F`, and `hRange ▸ …`
transports values across it. -/

omit [Fintype F] [DecidableEq F] in
/-- **The codeword readout on a tree-path game.**  On a `TreePathGame` `G` whose `Range` is `F`
(`hRange`), a path-consistent node assignment `na` (`hpc : G.pathConsistent P leaf na`) reads,
at every depth `h`, the `innerMsgToOuterTarget` codeword of `Q` sampled at the path point
`pointSpec leaf h`.

Proof: `pathConsistent_value hpc h` gives `na (nodeAt leaf h) = P leaf h`; `hPspec` rewrites
`P leaf h` to `eval (pointSpec leaf h) Q`; the rest is `innerMsgToOuterTargetConcrete_apply`,
transported across `hRange`. -/
theorem m2R3_pathConsistent_readout
    (G : TreePathGame) (hRange : G.Range = F)
    (P : PathStrategy G) (leaf : G.Leaf) (na : NodeAssignment G)
    (Q : MvPolynomial (Fin w) F)
    (pointSpec : G.Leaf → Fin (G.depth + 1) → (Fin w → F))
    (hPspec : ∀ h, P leaf h = hRange ▸ MvPolynomial.eval (pointSpec leaf h) Q)
    (hpc : G.pathConsistent P leaf na)
    (h : Fin (G.depth + 1)) :
    na (G.nodeAt leaf h)
      = hRange ▸ innerMsgToOuterTargetConcrete Q (pointSpec leaf h) := by
  -- The §17 path-consistency step.
  have hval : na (G.nodeAt leaf h) = P leaf h := pathConsistent_value hpc h
  rw [hval, hPspec h]
  -- `innerMsgToOuterTargetConcrete Q p = eval p Q`, transported across `hRange`.
  rfl

end

end EncodeMapsM2

end
end PCP.MRTwoQuery
