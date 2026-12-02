import PCP.HarshaSudan.Encoded.PrimeField.Indicator
import PCP.HarshaSudan.Encoded.Cube.PrimeGrid
import PCP.HarshaSudan.Encoded.PrimeField.FrontierInterpolation
import PCP.HarshaSudan.Encoded.Cube.Schedule
import PCP.HarshaSudan.Encoded.PrimeField.Polynomial

/-!
# Weighted grid interpolation over a prime field

Polynomial-time evaluation of the interpolant `gridInterpolation` on the grid
`{0, …, k-1}^m ⊆ (ZMod q)^m`, with the grid nodes enumerated by their base-`k` rank `r < k^m`.
`primeRankIndicatorValue` evaluates the Lagrange indicator of the node of rank `r`, and
`primeGridSumValue` the weighted sum `∑_r value r · indicator_r(x)` over the first
`min (k^m) cap` ranks. The cap makes the program polynomial-time on every input, including
malformed ones; `primeGridSumValue_zmod` shows that for `k^m ≤ cap` the sum is the field
evaluation of the interpolant.

`compressionGrid_card_le_polynomial` bounds the size of the grid of dimension `4(d+1)` used by the
cube arithmetization by a fixed polynomial in the answer width `a`, and
`compressionGridCapProgram` writes that bound in unary, so it can serve as the cap.
-/

namespace PCP.HarshaSudan
open AroraSafra
open PCP.DHK.ReedMuller.LDE
open scoped BigOperators


/-- The Lagrange indicator of the grid node whose base-`k` digits are those of `rank`, evaluated
at the encoded point `point`: the product over `i < m` of the univariate Lagrange values
`primeLagrangeValue` at coordinate `i`, reduced modulo `max 2 q`. -/
def primeRankIndicatorValue (q k m rank : ℕ) (point : List Bool) : ℕ :=
  (∏ i ∈ Finset.range m, primeLagrangeValue q k
    (primeQuotientValue k rank i % k) (primeCoordinateValue q point i))%(max 2 q)

theorem frontierPrimeRankIndicatorValue_eq (q k m rank : ℕ) (point : List Bool) :
    frontierPrimeRankIndicatorValue q k m rank point = primeRankIndicatorValue q k m rank point := by
  simp only [frontierPrimeRankIndicatorValue, primeRankIndicatorValue, frontierPrimeCoordinateValue_eq]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeRankIndicatorValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q k m rank : α → ℕ} {point : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hk : ComputableInPolyTime k enc Turing.MultiTapeTM.encUnary)
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hr : ComputableInPolyTime rank enc encNat)
    (hp : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun a => primeRankIndicatorValue (q a) (k a) (m a) (rank a) (point a))
      enc encNat :=
  (frontierPrimeRankIndicatorValue_computableInPolyTime hq hk hm hr hp).of_enc_eq fun a =>
    congrArg encNat (frontierPrimeRankIndicatorValue_eq (q a) (k a) (m a) (rank a) (point a)).symm

theorem primeRankIndicatorValue_zmod {q k m : ℕ} [Fact q.Prime] (hcap : k ≤ q)
    (r : Fin (k^m)) (x : Fin m → ZMod q) :
    primeRankIndicatorValue q k m r.val (primeVectorBits x) =
      (MvPolynomial.eval x (gridPointIndicator (primeCubeGrid q k hcap)
        ((cubeRankEquiv (primeCubeGridEquiv q k hcap) m).symm r))).val := by
  rw [← primeGridIndicatorValue_zmod hcap]
  unfold primeRankIndicatorValue primeGridIndicatorValue
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  let fi : Fin m := ⟨i,Finset.mem_range.mp hi⟩
  rw [show i = fi.val from rfl, primeCoordinateValue_encode]
  congr 1
  rw [primeQuotientValue_eq]
  rw [primeCoordinateValue_encode]
  change _ = ((primeCubeGridEquiv q k hcap (finFunctionFinEquiv.symm r fi)).val).val
  rw [primeCubeGridEquiv_value]
  rfl

/-- The weighted grid sum `∑_{r < min (k^m) cap} value r · indicator_r(point)` modulo `max 2 q`,
where `indicator_r` is `primeRankIndicatorValue`. The cap bounds the number of terms, so the sum
is polynomial-time computable on every input; when `k^m ≤ cap` it has no effect
(`primeGridSumValue_zmod`). -/
def primeGridSumValue (q k m cap : ℕ) (point : List Bool) (value : ℕ → ℕ) : ℕ :=
  (∑ r ∈ Finset.range (min (k^m) cap),
    primeRingValue .mul q (value r) (primeRankIndicatorValue q k m r point))%(max 2 q)

theorem frontierPrimeGridSumValue_eq (q k m cap : ℕ) (point : List Bool) (value : ℕ → ℕ) :
    frontierPrimeGridSumValue q k m cap point value = primeGridSumValue q k m cap point value := by
  simp only [frontierPrimeGridSumValue, primeGridSumValue, frontierPrimeRankIndicatorValue_eq]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeGridSumValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q k m cap : α → ℕ} {point : α → List Bool} {value : α → ℕ → ℕ}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hk : ComputableInPolyTime k enc Turing.MultiTapeTM.encUnary)
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hc : ComputableInPolyTime cap enc Turing.MultiTapeTM.encUnary)
    (hp : ComputableInPolyTime point enc encBits)
    (hv : ComputableInPolyTime (fun p : α × ℕ => value p.1 p.2)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encNat) :
    ComputableInPolyTime (fun a => primeGridSumValue (q a) (k a) (m a) (cap a) (point a) (value a))
      enc encNat :=
  (frontierPrimeGridSumValue_computableInPolyTime hq hk hm hc hp hv).of_enc_eq fun a =>
    congrArg encNat (frontierPrimeGridSumValue_eq (q a) (k a) (m a) (cap a) (point a) (value a)).symm

/-- For prime `q`, `k ≤ q` and `k^m ≤ cap`, `primeGridSumValue` at an encoded point `x` is the
value at `x` of the grid interpolant `gridInterpolation` that takes the value `value r` at the
node of base-`k` rank `r`. -/
theorem primeGridSumValue_zmod {q k m cap : ℕ} [Fact q.Prime] (hcap : k ≤ q)
    (hsize : k^m ≤ cap) (value : ℕ → ℕ) (x : Fin m → ZMod q) :
    primeGridSumValue q k m cap (primeVectorBits x) value =
      (MvPolynomial.eval x (gridInterpolation (primeCubeGrid q k hcap)
        (fun node => (value (cubeRankEquiv (primeCubeGridEquiv q k hcap) m node).val : ZMod q)))).val := by
  let e := cubeRankEquiv (primeCubeGridEquiv q k hcap) m
  have hc :
      (((∑ r ∈ Finset.range (k^m), primeRingValue .mul q (value r)
        (primeRankIndicatorValue q k m r (primeVectorBits x))) : ℕ) : ZMod q) =
      MvPolynomial.eval x (gridInterpolation (primeCubeGrid q k hcap)
        (fun node => (value (e node).val : ZMod q))) := by
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    rw [gridInterpolation, map_sum, ← e.symm.sum_comp]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Equiv.apply_symm_apply, map_mul, MvPolynomial.eval_C]
    rw [primeRingValue, max_eq_right (Fact.out : q.Prime).two_le,
      ZMod.natCast_mod, Nat.cast_mul, primeRankIndicatorValue_zmod hcap,
      ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hc
  simpa only [primeGridSumValue, min_eq_left hsize,
    max_eq_right (Fact.out : q.Prime).two_le, ZMod.val_natCast] using hv

/-- With `M = max floor ⌈log₂ (a+2)⌉`, `c = ⌈log₂ M⌉` and `u = (z+6)·⌊M/c⌋`, the grid of side
`2^(c+1)` and dimension `4(u+1)` has at most `(a+2)^(16(z+7)(floor+1))` points, for
`floor ≥ 4`. For fixed `z` and `floor` this is a polynomial in the answer width `a`. -/
theorem compressionGrid_card_le_polynomial (z floor a : ℕ) (hfloor : 4 ≤ floor) :
    let M := max floor (Nat.clog 2 (a+2))
    let c := Nat.clog 2 M
    let u := (z+6)*(M/c)
    (2^(c+1))^(4*(u+1)) ≤ (a+2)^(16*(z+7)*(floor+1)) := by
  dsimp only
  let L := Nat.clog 2 (a+2)
  let M := max floor L
  let c := Nat.clog 2 M
  have hM : 4 ≤ M := hfloor.trans (le_max_left _ _)
  have hc : 0 < c := Nat.clog_pos (by decide) (by omega)
  have hcM : c ≤ M := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hdiv : M/c*c ≤ M := Nat.div_mul_le_self _ _
  have hstep : (c+1)*(4*((z+6)*(M/c)+1)) ≤ 8*(z+7)*M := by
    have hc1 : c+1 ≤ 2*c := by omega
    have hmul := Nat.mul_le_mul_right (4*((z+6)*(M/c)+1)) hc1
    have hscaled := Nat.mul_le_mul_left (8*(z+6)) hdiv
    nlinarith
  have hL : 0 < L := Nat.clog_pos (by decide) (by omega)
  have hMupper : M ≤ (floor+1)*L := by
    have hmax : M ≤ floor+L := by dsimp only [M]; omega
    nlinarith
  have hpow : 2^L ≤ (a+2)^2 := by
    have hh := AroraSudan.two_pow_clog_le (a+2) (by omega)
    dsimp only [L]
    nlinarith
  calc
    (2^(c+1))^(4*((z+6)*(M/c)+1)) = 2^((c+1)*(4*((z+6)*(M/c)+1))) := by rw [← pow_mul]
    _ ≤ 2^(8*(z+7)*M) := Nat.pow_le_pow_right (by decide) hstep
    _ ≤ 2^(8*(z+7)*((floor+1)*L)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hMupper)
    _ = (2^L)^(8*(z+7)*(floor+1)) := by
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ ((a+2)^2)^(8*(z+7)*(floor+1)) := Nat.pow_le_pow_left hpow _
    _ = (a+2)^(16*(z+7)*(floor+1)) := by
      rw [← pow_mul]
      congr 1
      ring


end PCP.HarshaSudan
