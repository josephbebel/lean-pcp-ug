import PCP.HarshaSudan.Encoded.PrimeField.FrontierLagrange
import PCP.HarshaSudan.Encoded.PrimeField.FrontierPolynomial

namespace PCP.HarshaSudan

open scoped BigOperators

/-- `rank / k^i`, computed by `i` repeated divisions by `k` (`primeQuotientValue_eq`), so that
`k^i` is never written in unary. `primeQuotientValue k rank i % k` is the `i`-th base-`k` digit
of `rank`. -/
def primeQuotientValue (k rank i : ℕ) : ℕ :=
  ((fun r => r/k)^[i]) rank

theorem primeQuotientValue_eq (k rank i : ℕ) :
    primeQuotientValue k rank i = rank/k^i := by
  induction i with
  | zero => simp [primeQuotientValue]
  | succ i ih =>
    rw [primeQuotientValue, Function.iterate_succ_apply']
    change primeQuotientValue k rank i / k = _
    rw [ih, Nat.div_div_eq_div_mul, pow_succ]

/-- The Lagrange indicator of the grid node whose base-`k` digits are those of `rank`, evaluated
at the encoded point `point`: the product over `i < m` of the univariate Lagrange values
`primeLagrangeValue` at coordinate `i`, reduced modulo `max 2 q`. -/
def frontierPrimeRankIndicatorValue (q k m rank : ℕ) (point : List Bool) : ℕ :=
  (∏ i ∈ Finset.range m, primeLagrangeValue q k
    (primeQuotientValue k rank i % k) (frontierPrimeCoordinateValue q point i))%(max 2 q)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimeRankIndicatorValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q k m rank : α → ℕ} {point : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hk : ComputableInPolyTime k enc Turing.MultiTapeTM.encUnary)
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hr : ComputableInPolyTime rank enc encNat)
    (hp : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun a => frontierPrimeRankIndicatorValue (q a) (k a) (m a) (rank a) (point a))
      enc encNat := by
  have ha := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hk' := hk.comp ha
  have hbase := unary_to_binary.comp hk'
  have hq' := hq.comp ha
  have hdigit := binary_mod' (binary_div' (hr.comp ha) (binary_pow' hbase hi)) hbase
  have hpoint := frontierPrimeCoordinateValue_computableInPolyTime hq' hi (hp.comp ha)
  have hfactor : ComputableInPolyTime (fun p : α × ℕ => primeLagrangeValue (q p.1) (k p.1)
      (primeQuotientValue (k p.1) (rank p.1) p.2 % k p.1)
      (frontierPrimeCoordinateValue (q p.1) (point p.1) p.2))
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encNat := by
    simpa only [primeQuotientValue_eq, Function.comp_def] using
      primeLagrangeValue_computableInPolyTime (unary_to_binary.comp hq') hk' hdigit hpoint
  exact primeProduct_computableInPolyTime (unary_to_binary.comp hq) hm hfactor

/-- The weighted grid sum `∑_{r < min (k^m) cap} value r · indicator_r(point)` modulo `max 2 q`,
where `indicator_r` is `frontierPrimeRankIndicatorValue`. The cap bounds the number of terms, so the sum
is polynomial-time computable on every input; when `k^m ≤ cap` it has no effect
(`frontierPrimeGridSumValue_zmod`). -/
def frontierPrimeGridSumValue (q k m cap : ℕ) (point : List Bool) (value : ℕ → ℕ) : ℕ :=
  (∑ r ∈ Finset.range (min (k^m) cap),
    primeRingValue .mul q (value r) (frontierPrimeRankIndicatorValue q k m r point))%(max 2 q)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimeGridSumValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q k m cap : α → ℕ} {point : α → List Bool} {value : α → ℕ → ℕ}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hk : ComputableInPolyTime k enc Turing.MultiTapeTM.encUnary)
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hc : ComputableInPolyTime cap enc Turing.MultiTapeTM.encUnary)
    (hp : ComputableInPolyTime point enc encBits)
    (hv : ComputableInPolyTime (fun p : α × ℕ => value p.1 p.2)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encNat) :
    ComputableInPolyTime (fun a => frontierPrimeGridSumValue (q a) (k a) (m a) (cap a) (point a) (value a))
      enc encNat := by
  have ha := fst enc Turing.MultiTapeTM.encUnary
  have hr := unary_to_binary.comp (snd enc Turing.MultiTapeTM.encUnary)
  have hn := binary_min_unary' hc (binary_pow' (unary_to_binary.comp hk) hm)
  have hi := frontierPrimeRankIndicatorValue_computableInPolyTime
    (hq.comp ha) (hk.comp ha) (hm.comp ha) hr (hp.comp ha)
  have ht := primeRingValue_computableInPolyTime .mul (unary_to_binary.comp (hq.comp ha)) hv hi
  have h := primeSum_computableInPolyTime (unary_to_binary.comp hq) hn
    (term := fun a r => primeRingValue .mul (q a) (value a r)
      (frontierPrimeRankIndicatorValue (q a) (k a) (m a) r (point a))) (by
        simpa only [Function.comp_def] using ht)
  simpa only [frontierPrimeGridSumValue, Function.comp_def, min_comm] using h

end PCP.HarshaSudan
