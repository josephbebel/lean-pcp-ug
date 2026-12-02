import PCP.HarshaSudan.AroraSudan.Sampling
import PCP.HarshaSudan.Encoded.Composition.FrontierSampler
import PCP.HarshaSudan.Encoded.PrimeField.Indicator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import UniqueGames.DKKMS.WirePair

/-!
# Encoding and decoding the composed sample

`primeComposedSampleBits` writes a sample of the composed verifier (`ComposedSample`: the outer and
inner random strings, the `p` anchor points, the plane, the in-plane coordinates and the curve
parameter `t₁`) as a word. `frontierComposedDecode` computes that word from the sample's
mixed-radix rank. Truncating each power at a unary cap gives the Frontier polynomial-time bound
(`frontierComposedDecode_computableInPolyTime`). When the cap is at least the number of samples
`primeComposedSampleCount`, it agrees with `primeComposedSampleBits` through the rank equivalence
(`primeComposedDecodeValue_eq`).
-/

namespace PCP.HarshaSudan
open AroraSudan
open UniqueGames.DKKMS (wirePair)



theorem frontierPrimeRankVectorBits_zmod {q m : ℕ} [Fact q.Prime] (rank : Fin (q^m)) :
    frontierPrimeRankVectorBits q m rank.val = primeVectorBits ((primePointRankEquiv q m).symm rank) := by
  have hrows : (List.range m).map (fun i =>
      primeEncodeValue q (primeQuotientValue (max 2 q) rank.val i % max 2 q)) =
      List.ofFn (fun i : Fin m => primeEncodeValue q ((primePointRankEquiv q m).symm rank i).val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [primeQuotientValue_eq, max_eq_right (Fact.out : q.Prime).two_le]
      congr 1
      exact (primePointRankEquiv_symm_val q m rank ⟨i,by simpa using hi'⟩).symm
  simp only [frontierPrimeRankVectorBits, frontierPrimeEncodeValue_eq, primeVectorBits, List.flatMap_def]
  exact congrArg List.flatten hrows

theorem frontierPrimeRankVectorBits_length (q m rank : ℕ) :
    (frontierPrimeRankVectorBits q m rank).length = m*Nat.clog 2 (max 2 q) := by
  simp [frontierPrimeRankVectorBits, frontierPrimeEncodeValue_eq, List.length_flatMap,
    primeEncodeValue_length]

theorem primeComposedPower_le_count (q m r r₂ p a₂ : ℕ) [Fact q.Prime]
    (hk : a₂+p < q) :
    max (max (2^r) (2^r₂)) (q^m) ≤ primeComposedSampleCount q m r r₂ p a₂ := by
  have hq : 0 < q := NeZero.pos q
  have hnf : 0 < q-(a₂+p) := Nat.sub_pos_of_lt hk
  have hr : 0 < 2^r := by positivity
  have hr₂ : 0 < 2^r₂ := by positivity
  have hfield : 0 < q^(m*(p+3)+2) := by positivity
  have hpair : 2^r*2^r₂ ≤ primeComposedSampleCount q m r r₂ p a₂ := by
    exact (Nat.le_mul_of_pos_right _ hfield).trans (Nat.le_mul_of_pos_right _ hnf)
  have hfield' : q^(m*(p+3)+2) ≤ primeComposedSampleCount q m r r₂ p a₂ := by
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hr₂)).trans
      (Nat.le_mul_of_pos_right _ hnf)
  apply max_le
  · exact max_le ((Nat.le_mul_of_pos_right _ hr₂).trans hpair)
      ((Nat.le_mul_of_pos_left _ hr).trans hpair)
  · exact (Nat.pow_le_pow_right (by omega : 1 ≤ q) (by nlinarith : m ≤ m*(p+3)+2)).trans hfield'




theorem primeComposedCountValue_eq {q m r r₂ p a₂ cap : ℕ} [Fact q.Prime]
    (hk : a₂+p < q) (hc : primeComposedSampleCount q m r r₂ p a₂ ≤ cap) :
    primeComposedCountValue p a₂ q m r r₂ cap = primeComposedSampleCount q m r r₂ p a₂ := by
  have hb := (primeComposedPower_le_count q m r r₂ p a₂ hk).trans hc
  have hr : 2^r ≤ cap := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hr₂ : 2^r₂ ≤ cap := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hqm : q^m ≤ cap := (le_max_right _ _).trans hb
  have hnf : 1 ≤ q-(a₂+p) := Nat.sub_pos_of_lt hk
  have hpos : 1 ≤ primeComposedSampleCount q m r r₂ p a₂ := by
    have := Nat.two_pow_pos r
    exact this.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans
      (primeComposedPower_le_count q m r r₂ p a₂ hk)))
  have hid : 2^r * 2^r₂ * (q^m)^(p+3) * q^2 * (q-(a₂+p)) =
      primeComposedSampleCount q m r r₂ p a₂ := by
    simp only [primeComposedSampleCount, pow_add, pow_mul]
    ring
  simp only [primeComposedCountValue, max_eq_right (Fact.out : q.Prime).two_le,
    min_eq_left hr, min_eq_left hr₂, min_eq_left hqm, max_eq_right hnf,
    hid, min_eq_left hc, max_eq_right hpos]

/-- The code of a composed sample: the outer and inner random strings, the `p` anchor points, the
three vectors of the plane, the in-plane coordinates and the curve parameter `t₁`, nested with
`wirePair` in this order. -/
def primeComposedSampleBits {q m r r₂ p a₂ : ℕ} [Fact q.Prime]
    (s : ComposedSample (ZMod q) m r r₂ p a₂) : List Bool :=
  wirePair (List.ofFn s.outer) (wirePair (List.ofFn s.inner)
    (wirePair ((List.ofFn fun j => primeVectorBits (s.anchors j)).flatten)
      (wirePair (wirePair (primeVectorBits s.plane.1)
          (wirePair (primeVectorBits s.plane.2.1) (primeVectorBits s.plane.2.2)))
        (wirePair (primeVectorBits s.coords) (primeEncodeValue q s.t₁.val)))))

/-- Legacy consumers read the same sample word with the V1 pairing projections. -/
theorem primeComposedSampleBits_eq_wirePair {q m r r₂ p a₂ : ℕ} [Fact q.Prime]
    (s : ComposedSample (ZMod q) m r r₂ p a₂) :
    primeComposedSampleBits s =
      UniqueGames.DKKMS.wirePair (List.ofFn s.outer) (UniqueGames.DKKMS.wirePair (List.ofFn s.inner)
        (UniqueGames.DKKMS.wirePair ((List.ofFn fun j => primeVectorBits (s.anchors j)).flatten)
          (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair (primeVectorBits s.plane.1)
              (UniqueGames.DKKMS.wirePair (primeVectorBits s.plane.2.1) (primeVectorBits s.plane.2.2)))
            (UniqueGames.DKKMS.wirePair (primeVectorBits s.coords) (primeEncodeValue q s.t₁.val))))) := rfl



theorem primeTapeRankEquiv_symm_bits (r : ℕ) (rank : Fin (2^r)) :
    List.ofFn ((primeTapeRankEquiv r).symm rank) = Cslib.BitString.lowBits r rank.val := by
  have hvalue : Cslib.BitString.lsbValue (List.ofFn ((primeTapeRankEquiv r).symm rank)) =
      rank.val := by
    rw [Cslib.BitString.lsbValue_eq_foldr_bit, ← primeTapeRankEquiv_val]
    exact congrArg Fin.val ((primeTapeRankEquiv r).apply_symm_apply rank)
  simpa only [List.length_ofFn, hvalue] using
    (Cslib.BitString.lowBits_lsbValue (List.ofFn ((primeTapeRankEquiv r).symm rank))).symm

theorem primeNonForcedRankEquiv_symm_val {q k : ℕ} [Fact q.Prime] (hk : k < q)
    (rank : Fin (q-k)) :
    ((primeNonForcedRankEquiv q k hk).symm rank).1.val =
      if rank.val = 0 then 0 else rank.val+k := by
  change ((if rank.val = 0 then 0 else rank.val+k : ℕ) : ZMod q).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hs := rank.isLt
  split_ifs <;> omega

/-- When `cap` is at least the number of samples, decoding a rank gives the code of the sample with
that rank under `primeComposedSampleRankEquiv`. -/
theorem primeComposedDecodeValue_eq {q m r r₂ p a₂ cap : ℕ} [Fact q.Prime]
    (hk : a₂+p < q) (hc : primeComposedSampleCount q m r r₂ p a₂ ≤ cap)
    (rank : Fin (primeComposedSampleCount q m r r₂ p a₂)) :
    frontierComposedDecode p a₂ q m r r₂ cap rank.val =
      primeComposedSampleBits ((primeComposedSampleRankEquiv q m r r₂ p a₂ hk).symm rank) := by
  have hb := (primeComposedPower_le_count q m r r₂ p a₂ hk).trans hc
  have hr₂ : 2^r₂ ≤ cap := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hqm : q^m ≤ cap := (le_max_right _ _).trans hb
  have hnf : 1 ≤ q-(a₂+p) := Nat.sub_pos_of_lt hk
  let whole : Fin (2^r*(2^r₂*((q^m)^p*(q^m*(q^m*q^m)*(q^2*(q-(a₂+p))))))) :=
    ⟨rank.val, by
      convert rank.isLt using 1
      simp only [primeComposedSampleCount, Nat.mul_add, pow_add, pow_mul]
      ring⟩
  let body := whole.modNat.modNat
  let plane := body.modNat.divNat
  let tail := body.modNat.modNat
  let nf := (primeNonForcedRankEquiv q (a₂+p) hk).symm tail.modNat
  let s : ComposedSample (ZMod q) m r r₂ p a₂ :=
    { outer := (primeTapeRankEquiv r).symm whole.divNat
      inner := (primeTapeRankEquiv r₂).symm whole.modNat.divNat
      anchors := fun j => (primePointRankEquiv q m).symm (finFunctionFinEquiv.symm body.divNat j)
      plane := ((primePointRankEquiv q m).symm plane.divNat,
        (primePointRankEquiv q m).symm plane.modNat.divNat,
        (primePointRankEquiv q m).symm plane.modNat.modNat)
      coords := (primePointRankEquiv q 2).symm tail.divNat
      t₁ := nf.1
      t₁_nonForced := nf.2 }
  have hsample : (primeComposedSampleRankEquiv q m r r₂ p a₂ hk).symm rank = s := rfl
  rw [hsample]
  simp only [primeComposedSampleBits, s, primeTapeRankEquiv_symm_bits,
    ← frontierPrimeRankVectorBits_zmod, nf, primeNonForcedRankEquiv_symm_val]
  simp only [frontierComposedDecode, frontierPrimeEncodeValue_eq,
    max_eq_right (Fact.out : q.Prime).two_le,
    min_eq_left hr₂, min_eq_left hqm, max_eq_right hnf]
  have hrows : (List.range p).map (fun j => frontierPrimeRankVectorBits q m
        (primeQuotientValue (q^m) body.divNat.val j%q^m)) =
      List.ofFn (fun j : Fin p => frontierPrimeRankVectorBits q m
        (finFunctionFinEquiv.symm body.divNat j).val) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        primeQuotientValue_eq]
      rfl
  simp only [List.flatMap_def, ← hrows]
  rfl

theorem primeComposedDecodeValue_length (p a₂ q m r r₂ cap rank : ℕ) :
    (frontierComposedDecode p a₂ q m r r₂ cap rank).length =
      2*r+2*r₂+(2*p+10)*m*Nat.clog 2 (max 2 q)+5*Nat.clog 2 (max 2 q)+18 := by
  simp [frontierComposedDecode, frontierPrimeEncodeValue_eq, frontierPrimeRankVectorBits_length,
    List.length_flatMap, primeEncodeValue_length]
  ring

end PCP.HarshaSudan
