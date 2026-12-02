import PCP.HarshaSudan.CoefficientBox
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Frontier evaluation of fixed-width coefficient boxes. -/

namespace PCP.HarshaSudan

open BinaryPolynomial
open scoped BigOperators

/-- Compute the exponent of one coordinate in a coefficient-box slot. -/
def frontierHSExponent (degree cursor i : ℕ) : ℕ :=
  cursor / (degree + 1) ^ i % (degree + 1)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSExponent_computableInPolyTime (i : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => frontierHSExponent p.1 p.2 i)
      (Turing.MultiTapeTM.encPair encUnary encUnary) encUnary := by
  have hb := unary_add' (fst encUnary encUnary) (const 1)
  have hp := (unary_pow i).comp hb
  have hq := unary_div.comp ((snd encUnary encUnary).prod hp)
  exact unary_mod.comp (hq.prod hb)

/-- Evaluate one coefficient-box monomial in the outer quotient. -/
def frontierHSMonomial : ℕ → List Bool → ℕ → List Bool → ℕ → List Bool
  | 0, _, _, _, _ => [true]
  | r + 1, lower, degree, point, cursor =>
    let base := frontierFieldSlot lower.length point r
    let power := (frontierGraphModularMul lower base)^[frontierHSExponent degree cursor r] [true]
    frontierGraphModularMul lower (frontierHSMonomial r lower degree point cursor) power

open Turing.MultiTapeTM in
abbrev frontierHSMonomialInput :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encUnary encUnary)

attribute [local irreducible] frontierGraphModularMul frontierFieldSlot

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSMonomial_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ × ℕ =>
      frontierHSMonomial r p.1.1 p.2.1 p.1.2 p.2.2) frontierHSMonomialInput encBits := by
  have hp := id' (encIn := frontierHSMonomialInput)
  have hl := hp.fst'.fst'
  have hw := length_bits.comp hl
  induction r with
  | zero => exact const [true]
  | succ r ih =>
    have hb := frontierFieldSlot_computableInPolyTime.comp
      (hw.prod (hp.fst'.snd'.prod (const r)))
    have he := (frontierHSExponent_computableInPolyTime r).comp hp.snd'
    have hv := frontierLagrangePower_computableInPolyTime.comp ((hl.prod hb).prod he)
    exact frontierGraphModularMul_computableInPolyTime.comp (hl.prod (ih.prod hv))

open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierHSMonomial_reflect (r : ℕ) (lower point : List Bool) (degree cursor : ℕ) :
    AdjoinRoot.mk (modulus lower) (decode (frontierHSMonomial r lower degree point cursor)) =
      ∏ i : Fin r,
        (AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length point i.val))) ^
          (cursor / (degree + 1) ^ i.val % (degree + 1)) := by
  let φ := fun w => AdjoinRoot.mk (modulus lower) (decode w)
  have hm (a b : List Bool) : φ (frontierGraphModularMul lower a b) = φ a * φ b := by
    unfold φ frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]
  have hp (a : List Bool) (n : ℕ) :
      φ ((frontierGraphModularMul lower a)^[n] [true]) = φ a ^ n := by
    induction n with
    | zero => simp [φ, decode, bit]
    | succ n ih => rw [Function.iterate_succ_apply', hm, ih, pow_succ']
  change φ (frontierHSMonomial r lower degree point cursor) = ∏ i : Fin r, φ _ ^ _
  induction r with
  | zero => simp [frontierHSMonomial, φ, decode, bit]
  | succ r ih =>
    simp only [frontierHSMonomial, hm, ih, hp, frontierHSExponent,
      Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSExponentSum_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => ∑ i : Fin r, frontierHSExponent p.1 p.2 i.val)
      (Turing.MultiTapeTM.encPair encUnary encUnary) encUnary := by
  induction r with
  | zero =>
    simpa only [Fin.sum_univ_zero] using
      (const (encIn := Turing.MultiTapeTM.encPair encUnary encUnary) (encOut := encUnary) 0)
  | succ r ih =>
    simpa only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] using
      unary_add' ih (frontierHSExponent_computableInPolyTime r)

/-- One coefficient term, with coefficients above the total-degree bound discarded. -/
def frontierHSBoxTerm (r : ℕ) (lower point coefficients : List Bool) (degree cursor : ℕ) : List Bool :=
  if (∑ i : Fin r, frontierHSExponent degree cursor i.val) ≤ degree then
    frontierGraphModularMul lower (frontierFieldSlot lower.length coefficients cursor)
      (frontierHSMonomial r lower degree point cursor)
  else []

open Turing.MultiTapeTM in
abbrev frontierHSBoxInput :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encBits encUnary)

attribute [local irreducible] frontierHSMonomial

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSBoxTerm_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : ((List Bool × List Bool) × List Bool × ℕ) × ℕ =>
      frontierHSBoxTerm r p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (Turing.MultiTapeTM.encPair frontierHSBoxInput encUnary) encBits := by
  have hp := fst frontierHSBoxInput encUnary
  have hi := snd frontierHSBoxInput encUnary
  have hl := hp.fst'.fst'
  have hd := hp.snd'.snd'
  have hpowers := hd.prod hi
  have hg := unary_le' ((frontierHSExponentSum_computableInPolyTime r).comp hpowers) hd
  have hm := (frontierHSMonomial_computableInPolyTime r).comp (hp.fst'.prod hpowers)
  have hw := frontierFieldSlot_computableInPolyTime.comp
    ((length_bits.comp hl).prod (hp.snd'.fst'.prod hi))
  unfold frontierHSBoxTerm
  simpa only [decide_eq_true_eq, Function.comp_def] using
    ComputableInPolyTime.ite hg
      (frontierGraphModularMul_computableInPolyTime.comp (hl.prod (hw.prod hm))) (const [])

open Cslib.AffineDisperser.Li in
/-- Evaluate the coefficient box in base-`degree + 1` slot order. -/
def frontierHSCoeffBoxEval (r : ℕ) (lower point coefficients : List Bool) (degree : ℕ) : List Bool :=
  (List.range ((degree + 1) ^ r)).foldl
    (fun acc i => polyAdd acc (frontierHSBoxTerm r lower point coefficients degree i)) []

attribute [local irreducible] frontierHSBoxTerm

open Cslib.AffineDisperser.Li Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSCoeffBoxEval_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool × ℕ =>
      frontierHSCoeffBoxEval r p.1.1 p.1.2 p.2.1 p.2.2) frontierHSBoxInput encBits := by
  let state := Turing.MultiTapeTM.encPair frontierHSBoxInput encBits
  have hp := id' (encIn := frontierHSBoxInput)
  have hstep := fst state encUnary
  have ht := (frontierHSBoxTerm_computableInPolyTime r).comp (hstep.fst'.prod (snd state encUnary))
  have ha := frontierPolyAdd_computableInPolyTime.comp (hstep.snd'.prod ht)
  have hr := range.comp ((unary_pow r).comp (unary_add' hp.snd'.snd' (const 1)))
  have hw := length_bits.comp hp.fst'.fst'
  unfold frontierHSCoeffBoxEval
  refine foldlWith_of_bounded_growth hp hr (const (encOut := encBits) []) ha hw.polyBounded_length ?_
  intro p acc i _
  simp only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply]
  refine (length_polyAdd_le _ _).trans (max_le (Nat.le_add_right _ _) ?_)
  have htlen : (frontierHSBoxTerm r p.1.1 p.1.2 p.2.1 p.2.2 i).length ≤ p.1.1.length := by
    unfold frontierHSBoxTerm
    split
    · unfold frontierGraphModularMul
      exact frontierRemainder_length_le _ _
    · simp
  exact htlen.trans (Nat.le_add_left _ _)

open Cslib.AffineDisperser.Li in
theorem frontierHSCoeffBoxEval_length_le (r : ℕ) (lower point coeffs : List Bool) (degree : ℕ) :
    (frontierHSCoeffBoxEval r lower point coeffs degree).length ≤ lower.length := by
  have ht (i : ℕ) : (frontierHSBoxTerm r lower point coeffs degree i).length ≤ lower.length := by
    unfold frontierHSBoxTerm
    split
    · unfold frontierGraphModularMul
      exact frontierRemainder_length_le _ _
    · simp
  have h (indices : List ℕ) (acc : List Bool) (ha : acc.length ≤ lower.length) :
      (indices.foldl (fun a i => polyAdd a (frontierHSBoxTerm r lower point coeffs degree i)) acc).length ≤
        lower.length := by
    induction indices generalizing acc with
    | nil => exact ha
    | cons i is ih =>
      exact ih _ ((length_polyAdd_le _ _).trans (max_le ha (ht i)))
  exact h _ [] (Nat.zero_le _)

open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierHSCoeffBoxEval_value (r degree : ℕ) (lower points payload : List Bool) :
    AdjoinRoot.mk (modulus lower) (decode (frontierHSCoeffBoxEval r lower points payload degree)) =
      MvPolynomial.eval (fun i : Fin r => AdjoinRoot.mk (modulus lower)
        (decode (frontierFieldSlot lower.length points i.val)))
        (decodeHSCoefficientBox (fun a : HSCoefficientBox r degree =>
          AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length payload
            (hsCoefficientBoxFinEquiv r degree a).val)))) := by
  let φ := fun w => AdjoinRoot.mk (modulus lower) (decode w)
  let term := frontierHSBoxTerm r lower points payload degree
  have hadd (a b : List Bool) : φ (polyAdd a b) = φ a + φ b := by
    unfold φ
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
      frontierPolyOfBits_eq_decode, map_add]
  have hsum (n : ℕ) :
      φ ((List.range n).foldl (fun acc i => polyAdd acc (term i)) []) =
        ∑ i ∈ Finset.range n, φ (term i) := by
    induction n with
    | zero => simp [φ, decode]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        hadd, ih, Finset.sum_range_succ]
  change φ ((List.range ((degree+1)^r)).foldl (fun acc i => polyAdd acc (term i)) []) = _
  rw [hsum, ← Fin.sum_univ_eq_sum_range (fun i => φ (term i)),
    ← hsCoefficientBox_eval_rankSum r degree]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.apply_symm_apply]
  change φ (frontierHSBoxTerm r lower points payload degree i.val) = _
  unfold frontierHSBoxTerm
  by_cases h : (∑ j : Fin r, frontierHSExponent degree i.val j.val) ≤ degree
  · rw [ite_eq_left h, ite_eq_left (show (∑ j, ((hsCoefficientBoxFinEquiv r degree).symm i j).val) ≤ degree from h)]
    unfold φ frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul,
      frontierHSMonomial_reflect]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ (∑ j, ((hsCoefficientBoxFinEquiv r degree).symm i j).val) ≤ degree from h)]
    simp [φ, decode]

end PCP.HarshaSudan
