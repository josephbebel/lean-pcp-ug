import PCP.HarshaSudan.Encoded.PrimeField.FrontierInterpolation

namespace PCP.HarshaSudan

open scoped BigOperators

/-- The coefficient of `X^e` in `∏_{i < r, i ≠ a} (X - node i) / (node a - node i)` over `ZMod q`,
by recursion on `r` (`primeBasisCoeffValue_zmod`). For `r = n` this is the Lagrange basis
polynomial of node `a`. -/
def primeBasisCoeffValue (q : ℕ) (node : ℕ → ℕ) (a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => if e = 0 then 1 else 0
  | r+1, e =>
    if r = a then primeBasisCoeffValue q node a r e else
      primeRingValue .mul q
        (primeInverseValue q (primeRingValue .sub q (node a) (node r)))
        (primeRingValue .sub q
          (if e = 0 then 0 else primeBasisCoeffValue q node a r (e-1))
          (primeRingValue .mul q (node r) (primeBasisCoeffValue q node a r e)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeBasisCoeffValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (r : ℕ) {q a e : α → ℕ} {node : α → ℕ → ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc Turing.MultiTapeTM.encUnary)
    (he : ComputableInPolyTime e enc encNat)
    (hn : ∀ i, ComputableInPolyTime (fun x => node x i) enc encNat)
    (hna : ComputableInPolyTime (fun x => node x (a x)) enc encNat) :
    ComputableInPolyTime (fun x => primeBasisCoeffValue (q x) (node x) (a x) r (e x))
      enc encNat := by
  induction r generalizing e with
  | zero =>
    simpa only [primeBasisCoeffValue, decide_eq_true_eq] using
      ComputableInPolyTime.ite' (decide_eq' he (const 0)) (const (encOut := encNat) 1) (const 0)
  | succ r ih =>
    have hcur := ih he
    have hprev := ComputableInPolyTime.ite' (decide_eq' he (const 0)) (const 0)
      (ih (binary_sub' he (const 1)))
    have hden := primeInverseValue_computableInPolyTime hq
      (primeRingValue_computableInPolyTime .sub hq hna (hn r))
    have hscaled := primeRingValue_computableInPolyTime .mul hq (hn r) hcur
    have hnext := primeRingValue_computableInPolyTime .mul hq hden
      (primeRingValue_computableInPolyTime .sub hq hprev hscaled)
    simpa only [primeBasisCoeffValue, decide_eq_true_eq] using
      ComputableInPolyTime.ite' (decide_eq' (const r) ha) hcur hnext

/-- The coefficient of `X^e` in the Lagrange interpolant over `ZMod q` of the values `point a` at
the nodes `node a`, `a < n` (`primeInterpolationCoeffValue_zmod`). -/
def primeInterpolationCoeffValue (q n : ℕ) (node point : ℕ → ℕ) (e : ℕ) : ℕ :=
  (∑ a ∈ Finset.range n,
    primeRingValue .mul q (point a) (primeBasisCoeffValue q node a n e))%(max 2 q)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeInterpolationCoeffValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (n : ℕ) {q e : α → ℕ} {node point : α → ℕ → ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (he : ComputableInPolyTime e enc encNat)
    (hn : ∀ i, ComputableInPolyTime (fun x => node x i) enc encNat)
    (hp : ∀ i, ComputableInPolyTime (fun x => point x i) enc encNat) :
    ComputableInPolyTime (fun x => primeInterpolationCoeffValue (q x) n (node x) (point x) (e x))
      enc encNat := by
  have hsum (count : ℕ) : ComputableInPolyTime (fun x => ∑ i ∈ Finset.range count,
      primeRingValue .mul (q x) (point x i) (primeBasisCoeffValue (q x) (node x) i n (e x)))
      enc encNat := by
    induction count with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using
        (const (encIn := enc) (encOut := encNat) 0)
    | succ count ih =>
      have hb := primeBasisCoeffValue_computableInPolyTime n hq (const count) he hn (hn count)
      simpa only [Finset.sum_range_succ] using binary_add' ih
        (primeRingValue_computableInPolyTime .mul hq (hp count) hb)
  exact binary_mod' (hsum n) (binary_max' (const 2) hq)

/-- Encode the polynomial interpolating the supplied values at the nodes. -/
def frontierCurveInterpolation (n : ℕ) (qword node point : List Bool) : List Bool :=
  let q := qword.length
  ((List.range n).map fun e => frontierPrimeEncodeValue q
    (primeInterpolationCoeffValue q n (frontierPrimeCoordinateValue q node)
      (frontierPrimeCoordinateValue q point) e)).flatten

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCurveInterpolation_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (n : ℕ) {q node point : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits)
    (hn : ComputableInPolyTime node enc encBits)
    (hp : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun x => frontierCurveInterpolation n
      (q x) (node x) (point x)) enc encBits := by
  have hQ := length_bits.comp hq
  have hcoeff (e : ℕ) := primeInterpolationCoeffValue_computableInPolyTime n
    (unary_to_binary.comp hQ) (const e)
    (fun i => frontierPrimeCoordinateValue_computableInPolyTime hQ (const i) hn)
    (fun i => frontierPrimeCoordinateValue_computableInPolyTime hQ (const i) hp)
  have h := bitsFlatten (mapConst (List.range n) (fun e _ =>
    frontierPrimeEncodeValue_computableInPolyTime hQ (hcoeff e)))
  simpa only [frontierCurveInterpolation, Function.comp_def] using h

/-- Encode the fixed curve nodes followed by the sampled node. -/
def frontierCurveNodes (k : ℕ) (qword tcode : List Bool) : List Bool :=
  let q := qword.length
  let t := frontierPrimeDecodeValue q tcode
  ((List.range (k + 1)).map fun i => frontierPrimeEncodeValue q (if i < k then i + 1 else t)).flatten

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCurveNodes_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool => frontierCurveNodes k x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  let input := Turing.MultiTapeTM.encPair encBits encBits
  have hq := length_bits.comp (fst encBits encBits)
  have ht := frontierPrimeDecodeValue_computableInPolyTime hq (snd encBits encBits)
  have hnode (i : ℕ) : ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierPrimeEncodeValue x.1.length (if i < k then i + 1 else frontierPrimeDecodeValue x.1.length x.2))
      input encBits := by
    by_cases hi : i < k
    · simpa only [ite_eq_left hi, Function.comp_def] using
        frontierPrimeEncodeValue_computableInPolyTime hq (const (i + 1))
    · simpa only [ite_eq_right hi, Function.comp_def] using
        frontierPrimeEncodeValue_computableInPolyTime hq ht
  simpa only [frontierCurveNodes] using
    bitsFlatten (mapConst (List.range (k + 1)) (fun i _ => hnode i))

/-- Read one coordinate column of the interpolation table. -/
def frontierCurveColumn (n : ℕ) (q m : List Bool) (j : ℕ) (table : List Bool) : List Bool :=
  let width := m.length * Nat.clog 2 (max 2 q.length)
  (List.range n).flatMap fun slot => frontierPrimeEncodeValue q.length
    (frontierPrimeCoordinateValue q.length ((table.drop (slot * width)).take width) j)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCurveColumn_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (n : ℕ) {q m table : α → List Bool} {j : α → ℕ}
    (hq : ComputableInPolyTime q enc encBits) (hm : ComputableInPolyTime m enc encBits)
    (hj : ComputableInPolyTime j enc Turing.MultiTapeTM.encUnary)
    (ht : ComputableInPolyTime table enc encBits) :
    ComputableInPolyTime (fun x => frontierCurveColumn n
      (q x) (m x) (j x) (table x)) enc encBits := by
  have hQ := length_bits.comp hq
  have hw := unary_mul' (length_bits.comp hm)
    (binary_clog_two.comp (unary_to_binary.comp (unary_max' (const 2) hQ)))
  have hrow (slot : ℕ) := frontierPrimeEncodeValue_computableInPolyTime hQ
    (frontierPrimeCoordinateValue_computableInPolyTime hQ hj
      (bitsTakeWithInput (bitsDropWithInput ht (unary_mul' (const slot) hw)) hw))
  have h := bitsFlatten (mapConst (List.range n) (fun slot _ => hrow slot))
  simpa only [frontierCurveColumn,
    Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using h

/-- Interpolate each coordinate column and concatenate the resulting coefficient words. -/
def frontierCurveCoefficients (n : ℕ) (q m nodes table : List Bool) : List Bool :=
  (List.range m.length).flatMap fun j =>
    frontierCurveInterpolation n q nodes (frontierCurveColumn n q m j table)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCurveCoefficients_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (n : ℕ) {q m nodes table : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits) (hm : ComputableInPolyTime m enc encBits)
    (hn : ComputableInPolyTime nodes enc encBits) (ht : ComputableInPolyTime table enc encBits) :
    ComputableInPolyTime (fun x => frontierCurveCoefficients n
      (q x) (m x) (nodes x) (table x)) enc encBits := by
  have hx := fst enc Turing.MultiTapeTM.encUnary
  have hj := snd enc Turing.MultiTapeTM.encUnary
  have hcolumn := frontierCurveColumn_computableInPolyTime n
    (hq.comp hx) (hm.comp hx) hj (ht.comp hx)
  have hrow := frontierCurveInterpolation_computableInPolyTime n (hq.comp hx) (hn.comp hx) hcolumn
  have h := flatMapToBitsWithInput (f := fun x j =>
    frontierCurveInterpolation n (q x) (nodes x) (frontierCurveColumn n (q x) (m x) j (table x)))
    (unary_range' (length_bits.comp hm)) hrow
  exact h.of_enc_eq fun _ => by simp only [frontierCurveCoefficients, Function.comp_def]

end PCP.HarshaSudan
