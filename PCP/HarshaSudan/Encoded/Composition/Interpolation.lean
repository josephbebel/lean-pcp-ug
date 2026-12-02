import PCP.HarshaSudan.Encoded.Composition.Geometry
import PCP.HarshaSudan.Encoded.Composition.FrontierInterpolation
import PCP.HarshaSudan.AroraSudan.Lemma5

/-!
# Lagrange interpolation for the composed curve

Polynomial-time computation of the coefficients of the composed verifier's curve over `ZMod q`.
`primeBasisCoeffValue` computes the coefficients of a Lagrange basis polynomial by multiplying in
one linear factor at a time, `primeInterpolationCoeffValue` the coefficients of the interpolating
polynomial, and `primeCurveInterpolationProgram` writes all `n` coefficients for one coordinate.
The number `n` of nodes is a fixed parameter of each program. `primeCurveNodeProgram` writes the
nodes `1, …, k, t` of the curve (`curveCoord`). Output lengths are exact on all inputs, including
malformed words, and `primeCurveInterpolationProgram_composed` identifies the output with
`curveCoeffs` of `composedCurve`.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS
open scoped BigOperators


theorem primeBasisDivisor_coeff {F : Type*} [Field F]
    (P : Polynomial F) (x y : F) (e : ℕ) :
    (P*Lagrange.basisDivisor x y).coeff e =
      (x-y)⁻¹*((if e=0 then 0 else P.coeff (e-1))-y*P.coeff e) := by
  rw [Lagrange.basisDivisor]
  have hmul : P*(Polynomial.C (x-y)⁻¹*(Polynomial.X-Polynomial.C y)) =
      Polynomial.C (x-y)⁻¹*(P*(Polynomial.X-Polynomial.C y)) := by ring
  rw [hmul,Polynomial.coeff_C_mul]
  congr 1
  cases e with
  | zero => simp [mul_sub,mul_comm]
  | succ e => simp [Polynomial.coeff_mul_X_sub_C,mul_comm]

theorem primeBasisCoeffValue_zmod {q : ℕ} [Fact q.Prime]
    (node : ℕ → ZMod q) (a r e : ℕ) :
    primeBasisCoeffValue q (fun i => (node i).val) a r e =
      ((∏ i ∈ Finset.range r,
        if i=a then 1 else Lagrange.basisDivisor (node a) (node i)).coeff e).val := by
  induction r generalizing e with
  | zero =>
    by_cases he : e=0
    · simp [primeBasisCoeffValue,he,ZMod.val_one]
    · simp [primeBasisCoeffValue,he,Polynomial.coeff_one]
  | succ r ih =>
    rw [primeBasisCoeffValue,Finset.prod_range_succ]
    by_cases h : r=a
    · simp only [ite_eq_left h,mul_one]
      exact ih e
    · simp only [h,↓reduceIte]
      rw [primeRingValue_zmod .sub,primeInverseValue_zmod]
      rw [ih e,primeRingValue_zmod .mul]
      have hlower :
          (if e=0 then 0 else primeBasisCoeffValue q (fun i => (node i).val) a r (e-1)) =
          (if e=0 then (0 : ZMod q) else
            (∏ i ∈ Finset.range r, if i=a then 1 else
              Lagrange.basisDivisor (node a) (node i)).coeff (e-1)).val := by
        split_ifs with he
        · simp only [ZMod.val_zero]
        · exact ih (e-1)
      rw [hlower,primeRingValue_zmod .sub,primeRingValue_zmod .mul,primeBasisDivisor_coeff]
      rfl


theorem primeInterpolationCoeffValue_zmod {q : ℕ} [Fact q.Prime]
    (n : ℕ) (node point : ℕ → ZMod q) (e : ℕ) :
    primeInterpolationCoeffValue q n (fun i => (node i).val) (fun i => (point i).val) e =
      ((Lagrange.interpolate (Finset.range n) node point).coeff e).val := by
  have hbasis (a : ℕ) (ha : a ∈ Finset.range n) :
      (∏ i ∈ Finset.range n, if i=a then 1 else Lagrange.basisDivisor (node a) (node i)) =
        Lagrange.basis (Finset.range n) node a := by
    rw [← Finset.prod_erase_mul _ _ ha]
    simp only [ite_true,mul_one,Lagrange.basis]
    apply Finset.prod_congr rfl
    intro i hi
    rw [ite_eq_right (Finset.mem_erase.mp hi).1]
  have hc :
      ((∑ a ∈ Finset.range n, primeRingValue .mul q (point a).val
          (primeBasisCoeffValue q (fun i => (node i).val) a n e) : ℕ) : ZMod q) =
        (Lagrange.interpolate (Finset.range n) node point).coeff e := by
    rw [Nat.cast_sum,Lagrange.interpolate_apply,Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro a ha
    rw [primeBasisCoeffValue_zmod,hbasis a ha,primeRingValue_zmod .mul,ZMod.natCast_zmod_val,
      Polynomial.coeff_C_mul]
    rfl
  have hv := congrArg ZMod.val hc
  simpa only [primeInterpolationCoeffValue,max_eq_right (Fact.out : q.Prime).two_le,
    ZMod.val_natCast] using hv

theorem primeInterpolationCoeffValue_fin {q n : ℕ} [Fact q.Prime]
    (node point : Fin n → ZMod q) (e : ℕ) :
    primeInterpolationCoeffValue q n (primeCoordinateValue q (primeVectorBits node))
      (primeCoordinateValue q (primeVectorBits point)) e =
        ((Lagrange.interpolate Finset.univ node point).coeff e).val := by
  let ν : ℕ → ZMod q := fun i => (primeCoordinateValue q (primeVectorBits node) i : ZMod q)
  have hν (i : Fin n) : ν i.val = node i := by
    dsimp only [ν]
    rw [primeCoordinateValue_encode,ZMod.natCast_zmod_val]
  have hνval (i : ℕ) : (ν i).val = primeCoordinateValue q (primeVectorBits node) i := by
    dsimp only [ν]
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
    exact (primeDecodeValue_lt q _).trans_le (by rw [max_eq_right (Fact.out : q.Prime).two_le])
  have hbasis (a : Fin n) :
      primeBasisCoeffValue q (primeCoordinateValue q (primeVectorBits node)) a.val n e =
        ((Lagrange.basis Finset.univ node a).coeff e).val := by
    have hB := primeBasisCoeffValue_zmod ν a.val n e
    simp only [hνval] at hB
    rw [hB]
    apply congrArg (fun P : Polynomial (ZMod q) => (P.coeff e).val)
    rw [← Fin.prod_univ_eq_prod_range]
    simp only [hν]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
    simp only [ite_true,mul_one,Lagrange.basis]
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i.val ≠ a.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    rw [ite_eq_right hne]
  have hc :
      ((∑ a ∈ Finset.range n, primeRingValue .mul q
          (primeCoordinateValue q (primeVectorBits point) a)
          (primeBasisCoeffValue q (primeCoordinateValue q (primeVectorBits node)) a n e) : ℕ) : ZMod q) =
        (Lagrange.interpolate Finset.univ node point).coeff e := by
    rw [Nat.cast_sum,← Fin.sum_univ_eq_sum_range,Lagrange.interpolate_apply,Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro a _
    rw [primeCoordinateValue_encode,hbasis,primeRingValue_zmod .mul,ZMod.natCast_zmod_val,
      Polynomial.coeff_C_mul]
    rfl
  have hv := congrArg ZMod.val hc
  simpa only [primeInterpolationCoeffValue,max_eq_right (Fact.out : q.Prime).two_le,
    ZMod.val_natCast] using hv

/-- On `wirePair qword (wirePair nodes values)`, the codes of the `n` coefficients of the polynomial
interpolating `values` at `nodes` over `ZMod q`, `q` the length of `qword`
(`primeCurveInterpolationProgram_eq`). -/
def primeCurveInterpolationProgram (n : ℕ) (bits : List Bool) : List Bool :=
  let q := (wirePairPrefix bits).length
  let node := wirePairPrefix (wirePairSuffix bits)
  let point := wirePairSuffix (wirePairSuffix bits)
  ((List.range n).map fun e => primeEncodeValue q
    (primeInterpolationCoeffValue q n (primeCoordinateValue q node)
      (primeCoordinateValue q point) e)).flatten

theorem frontierCurveInterpolation_eq_program (n : ℕ) (q node point : List Bool) :
    frontierCurveInterpolation n q node point = primeCurveInterpolationProgram n (wirePair q (wirePair node point)) := by
  have hcoord (bits : List Bool) :
      frontierPrimeCoordinateValue q.length bits = primeCoordinateValue q.length bits :=
    funext (frontierPrimeCoordinateValue_eq q.length bits)
  simp only [frontierCurveInterpolation, primeCurveInterpolationProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hcoord, frontierPrimeEncodeValue_eq]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeCurveInterpolationProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (n : ℕ) {q node point : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits)
    (hn : ComputableInPolyTime node enc encBits)
    (hp : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun x => primeCurveInterpolationProgram n
      (wirePair (q x) (wirePair (node x) (point x)))) enc encBits :=
  (frontierCurveInterpolation_computableInPolyTime n hq hn hp).of_enc_eq fun x =>
    congrArg encBits (frontierCurveInterpolation_eq_program n (q x) (node x) (point x)).symm

theorem primeCurveInterpolationProgram_eq {q n : ℕ} [Fact q.Prime]
    (qword : List Bool) (hq : qword.length=q) (node point : Fin n → ZMod q) :
    primeCurveInterpolationProgram n (wirePair qword (wirePair (primeVectorBits node) (primeVectorBits point))) =
      primeVectorBits (fun e : Fin n => (Lagrange.interpolate Finset.univ node point).coeff e.val) := by
  have hrows : (List.range n).map (fun e => primeEncodeValue q
      (primeInterpolationCoeffValue q n (primeCoordinateValue q (primeVectorBits node))
        (primeCoordinateValue q (primeVectorBits point)) e)) =
      List.ofFn (fun e : Fin n => primeEncodeValue q
        ((Lagrange.interpolate Finset.univ node point).coeff e.val).val) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_ofFn]
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rw [primeInterpolationCoeffValue_fin]
  simp only [primeCurveInterpolationProgram,wirePairPrefix_wirePair,wirePairSuffix_wirePair,hq,primeVectorBits]
  exact congrArg List.flatten hrows

theorem primeCurveInterpolationProgram_length (n : ℕ) (bits : List Bool) :
    (primeCurveInterpolationProgram n bits).length =
      n*Nat.clog 2 (max 2 (wirePairPrefix bits).length) := by
  simp only [primeCurveInterpolationProgram,List.length_flatten,List.map_map,Function.comp_def,
    primeEncodeValue_length,List.sum_replicate,List.map_const',List.length_range]
  simp

theorem primeToMvPolynomial_coeff {F : Type*} [CommSemiring F]
    (P : Polynomial F) (e : ℕ) :
    (P.toMvPolynomial (0 : Fin 1)).coeff (Finsupp.single 0 e) = P.coeff e := by
  have h : Polynomial.toMvPolynomial (R := F) (0 : Fin 1) =
      (MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm.toAlgHom := by
    ext
    simp
  rw [h]
  simpa only [AlgEquiv.coe_toAlgHom,show (default : Fin 1)=0 from rfl,Finsupp.single_eq_same] using
    MvPolynomial.coeff_uniqueAlgEquiv_symm F P (Finsupp.single (0 : Fin 1) e)

open AroraSudan AroraSafra

/-- On `wirePair qword tcode`, the code of the node vector `curveCoord k t = (1, …, k, t)`, where `t` is
the field element coded by `tcode` (`primeCurveNodeProgram_eq`). -/
def primeCurveNodeProgram (k : ℕ) (bits : List Bool) : List Bool :=
  let q := (wirePairPrefix bits).length
  let t := primeDecodeValue q (wirePairSuffix bits)
  ((List.range (k+1)).map fun i => primeEncodeValue q (if i<k then i+1 else t)).flatten

theorem frontierCurveNodes_eq_program (k : ℕ) (q tcode : List Bool) :
    frontierCurveNodes k q tcode = primeCurveNodeProgram k (wirePair q tcode) := by
  simp only [frontierCurveNodes, primeCurveNodeProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierPrimeEncodeValue_eq, frontierPrimeDecodeValue, primeDecodeValue, Cslib.BitString.lsbValue_eq_foldr_bit]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeCurveNodeProgram_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool => primeCurveNodeProgram k (wirePair x.1 x.2))
      (Turing.MultiTapeTM.encPair encBits encBits) encBits :=
  (frontierCurveNodes_computableInPolyTime k).of_enc_eq fun x =>
    congrArg encBits (frontierCurveNodes_eq_program k x.1 x.2).symm

theorem primeCurveNodeProgram_eq {q : ℕ} [Fact q.Prime]
    (k : ℕ) (qword : List Bool) (hq : qword.length=q) (t : ZMod q) :
    primeCurveNodeProgram k (wirePair qword (primeEncodeValue q t.val)) = primeVectorBits (curveCoord k t) := by
  have hentry (i : Fin (k+1)) :
      primeEncodeValue q (if i.val<k then i.val+1 else t.val) =
        primeEncodeValue q (curveCoord k t i).val := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last,lt_self_iff_false,↓reduceIte,curveCoord_last]
    · simp only [Fin.val_castSucc,j.isLt,↓reduceIte,curveCoord_castSucc,forcedCoord,ZMod.val_natCast]
      simp only [primeEncodeValue,max_eq_right (Fact.out : q.Prime).two_le,Nat.mod_mod]
  have hrows : (List.range (k+1)).map (fun i => primeEncodeValue q (if i<k then i+1 else t.val)) =
      List.ofFn (fun i : Fin (k+1) => primeEncodeValue q (curveCoord k t i).val) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_ofFn]
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      exact hentry ⟨i,by simpa only [List.length_ofFn] using hi'⟩
  simp only [primeCurveNodeProgram,wirePairPrefix_wirePair,wirePairSuffix_wirePair,hq,primeDecodeValue_encode,primeVectorBits]
  exact congrArg List.flatten hrows

theorem primeCurveNodeProgram_length (k : ℕ) (bits : List Bool) :
    (primeCurveNodeProgram k bits).length =
      (k+1)*Nat.clog 2 (max 2 (wirePairPrefix bits).length) := by
  simp only [primeCurveNodeProgram,List.length_flatten,List.map_map,Function.comp_def,
    primeEncodeValue_length,List.sum_replicate,List.map_const',List.length_range]
  simp

theorem primeCurveInterpolationProgram_composed
    {q m p r r₂ : ℕ} [Fact q.Prime] {Stmt : Type*}
    (V : CircuitVerifier (ZMod q) Stmt m 5 r₂) (rho : BlockProjection (ZMod q) m p)
    (circuit : RandTape r → Stmt) (s : ComposedSample (ZMod q) m r r₂ p 5)
    (qword : List Bool) (hq : qword.length=q) (j : Fin m) :
    primeCurveInterpolationProgram (5+p+1) (wirePair qword
      (wirePair (primeVectorBits (curveCoord (5+p) s.t₁))
        (primeVectorBits (fun i => composedCurvePoints V rho circuit s i j)))) =
      primeVectorBits (curveCoeffs (5+p) (composedCurve V rho circuit s) j) := by
  rw [primeCurveInterpolationProgram_eq qword hq]
  apply congrArg primeVectorBits
  funext e
  exact (primeToMvPolynomial_coeff _ e.val).symm

end PCP.HarshaSudan
