import PCP.BGHSV05.EccStar.Program.Rank.Signed
import PCP.BGHSV05.EccStar.Program.Rank.Slice

/-! Frontier compilation of interval intersections with fixed slopes. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev SignedBounds := SignedNat × SignedNat
abbrev signedBoundsEncoding := encPair signedNatEncoding signedNatEncoding

def signedBoundsValue (p : SignedBounds) : ℤ × ℤ :=
  (signedNatValue p.1, signedNatValue p.2)

def signedSliceUpdate (b : ℤ) (p : SignedBounds × SignedNat) : SignedBounds :=
  if 0 < b then
    (p.1.1, signedNatMin (p.1.2, signedNatDiv b.toNat p.2))
  else if b < 0 then
    (signedNatMax (p.1.1, signedNatSub ((0, 0), signedNatDiv (-b).toNat p.2)), p.1.2)
  else if signedNatLt (p.2, (0, 0)) then ((1, 0), (0, 0)) else p.1

theorem signedSliceUpdate_eq (b : ℤ) (p : SignedBounds × SignedNat) :
    signedBoundsValue (signedSliceUpdate b p) =
      restrictAffineSlice 0 (signedBoundsValue p.1) (0, b, signedNatValue p.2) := by
  unfold signedSliceUpdate restrictAffineSlice
  by_cases hp : 0 < b
  · simp only [hp, ↓reduceIte, zero_mul, sub_zero]
    unfold signedBoundsValue
    rw [signedNatValue_min, signedNatValue_div (by omega), Int.toNat_of_nonneg hp.le]
  · by_cases hn : b < 0
    · simp only [hp, hn, ↓reduceIte, zero_mul, sub_zero]
      unfold signedBoundsValue
      rw [signedNatValue_max, signedNatValue_sub, signedNatValue_div (by omega),
        Int.toNat_of_nonneg (by omega : 0 ≤ -b)]
      simp [signedNatValue]
    · simp only [hp, hn, ↓reduceIte, zero_mul, sub_zero]
      by_cases h : signedNatLt (p.2, (0, 0)) = true
      · have hneg := (signedNatLt_eq_true _).mp h
        have hz : signedNatValue (0, 0) = 0 := rfl
        rw [hz] at hneg
        change signedNatValue p.2 < 0 at hneg
        simp only [h, not_le_of_gt hneg, ↓reduceIte]
        rfl
      · have hnneg := not_lt.mp (fun hh => h ((signedNatLt_eq_true _).mpr hh))
        have hz : signedNatValue (0, 0) = 0 := rfl
        rw [hz] at hnneg
        simp [h, hnneg]

theorem computableInPolyTime_signedSliceUpdate (b : ℤ) :
    ComputableInPolyTime (signedSliceUpdate b)
      (encPair signedBoundsEncoding signedNatEncoding) signedBoundsEncoding := by
  let E := encPair signedBoundsEncoding signedNatEncoding
  open ComputableInPolyTime in
  have hbounds := fst signedBoundsEncoding signedNatEncoding
  open ComputableInPolyTime in
  have hrhs := snd signedBoundsEncoding signedNatEncoding
  by_cases hp : 0 < b
  · have hdiv := (computableInPolyTime_signedNatDiv b.toNat).comp hrhs
    have h := hbounds.fst'.prod (computableInPolyTime_signedNatMin.comp (hbounds.snd'.prod hdiv))
    exact h.of_enc_eq (g := signedSliceUpdate b) fun p => by simp [signedSliceUpdate, hp]
  · by_cases hn : b < 0
    · have hdiv := (computableInPolyTime_signedNatDiv (-b).toNat).comp hrhs
      have hneg := computableInPolyTime_signedNatSub.comp ((ComputableInPolyTime.const (0, 0)).prod hdiv)
      have h := (computableInPolyTime_signedNatMax.comp (hbounds.fst'.prod hneg)).prod hbounds.snd'
      exact h.of_enc_eq (g := signedSliceUpdate b) fun p => by simp [signedSliceUpdate, hp, hn]
    · have hneg := computableInPolyTime_signedNatLt.comp (hrhs.prod (ComputableInPolyTime.const (0, 0)))
      have hempty : ComputableInPolyTime (fun _ : SignedBounds × SignedNat => (((1, 0), (0, 0)) : SignedBounds))
          E signedBoundsEncoding := ComputableInPolyTime.const _
      exact (hneg.ite hempty hbounds).of_enc_eq (g := signedSliceUpdate b)
        fun p => by simp [signedSliceUpdate, hp, hn, Function.comp_apply]

def signedAffineSlice {σ : Type} (rows : List (ℤ × (σ → SignedNat)))
    (bounds : σ → SignedBounds) (p : σ) : SignedBounds :=
  rows.foldl (fun b r => signedSliceUpdate r.1 (b, r.2 p)) (bounds p)

theorem signedAffineSlice_eq {σ : Type} (rows : List (ℤ × (σ → SignedNat)))
    (bounds : σ → SignedBounds) (p : σ) :
    signedBoundsValue (signedAffineSlice rows bounds p) =
      affineSlice (rows.map fun r => (0, r.1, signedNatValue (r.2 p))) 0
        (signedBoundsValue (bounds p)) := by
  induction rows generalizing bounds with
  | nil => rfl
  | cons r rows ih =>
    change signedBoundsValue (signedAffineSlice rows
      (fun q => signedSliceUpdate r.1 (bounds q, r.2 q)) p) =
      affineSlice (rows.map fun r => (0, r.1, signedNatValue (r.2 p))) 0
        (restrictAffineSlice 0 (signedBoundsValue (bounds p)) (0, r.1, signedNatValue (r.2 p)))
    rw [ih, signedSliceUpdate_eq]

theorem computableInPolyTime_signedAffineSlice {σ : Type} {e : σ ↪ List Bool}
    (rows : List (ℤ × (σ → SignedNat))) {bounds : σ → SignedBounds}
    (hb : ComputableInPolyTime bounds e signedBoundsEncoding)
    (hr : ∀ r ∈ rows, ComputableInPolyTime r.2 e signedNatEncoding) :
    ComputableInPolyTime (signedAffineSlice rows bounds) e signedBoundsEncoding := by
  induction rows generalizing bounds with
  | nil => exact hb
  | cons r rows ih =>
    exact ih ((computableInPolyTime_signedSliceUpdate r.1).comp
      (hb.prod (hr r (List.mem_cons_self ..))))
      (fun row hm => hr row (List.mem_cons_of_mem _ hm))

/-- Evaluate the compact doubled arithmetic progression of one selected affine pair. -/
def signedAffinePairCount (slope : SignedNat) (p : SignedBounds × SignedNat) : SignedNat :=
  let lo := p.1.1
  let hi := p.1.2
  let n := signedNatToNat (signedNatSub (signedNatAdd (hi, (1, 0)), lo))
  let val := signedNatAdd
    (signedNatMul (slope, signedNatAdd (lo, hi)), signedNatAdd (p.2, p.2))
  signedNatMul ((n, 0), val)

theorem signedAffinePairCount_eq (slope : SignedNat) (p : SignedBounds × SignedNat) :
    let lo := signedNatValue p.1.1
    let hi := signedNatValue p.1.2
    signedNatValue (signedAffinePairCount slope p) =
      ((hi + 1 - lo).toNat : ℤ) *
        (signedNatValue slope * (lo + hi) + 2 * signedNatValue p.2) := by
  dsimp only
  unfold signedAffinePairCount
  simp only [signedNatValue_mul, signedNatValue_add, signedNatToNat_eq, signedNatValue_sub]
  rw [show signedNatValue (1, 0) = 1 by rfl, two_mul]
  simp [signedNatValue]

theorem computableInPolyTime_signedAffinePairCount (slope : SignedNat) :
    ComputableInPolyTime (signedAffinePairCount slope)
      (encPair signedBoundsEncoding signedNatEncoding) signedNatEncoding := by
  open ComputableInPolyTime in
  have hlo := (fst signedBoundsEncoding signedNatEncoding).fst'
  open ComputableInPolyTime in
  have hhi := (fst signedBoundsEncoding signedNatEncoding).snd'
  open ComputableInPolyTime in
  have hc := snd signedBoundsEncoding signedNatEncoding
  have hn := computableInPolyTime_signedNatToNat.comp (computableInPolyTime_signedNatSub.comp
    ((computableInPolyTime_signedNatAdd.comp
      (hhi.prod (ComputableInPolyTime.const (1, 0)))).prod hlo))
  have hsum := computableInPolyTime_signedNatAdd.comp (hlo.prod hhi)
  have ham := computableInPolyTime_signedNatMul.comp ((ComputableInPolyTime.const slope).prod hsum)
  have hc₂ := computableInPolyTime_signedNatAdd.comp (hc.prod hc)
  exact computableInPolyTime_signedNatMul.comp
    ((hn.prod (ComputableInPolyTime.const 0)).prod
      (computableInPolyTime_signedNatAdd.comp (ham.prod hc₂)))

end PCP.BGHSV05
