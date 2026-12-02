import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! Signed arithmetic on binary natural pairs for the finite affine rank count. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev SignedNat := ℕ × ℕ
abbrev signedNatEncoding := encPair encNat encNat

def signedNatValue (p : SignedNat) : ℤ := (p.1 : ℤ) - p.2

def signedNatAdd (p : SignedNat × SignedNat) : SignedNat :=
  (p.1.1 + p.2.1, p.1.2 + p.2.2)

def signedNatSub (p : SignedNat × SignedNat) : SignedNat :=
  (p.1.1 + p.2.2, p.1.2 + p.2.1)

def signedNatMul (p : SignedNat × SignedNat) : SignedNat :=
  (p.1.1 * p.2.1 + p.1.2 * p.2.2, p.1.1 * p.2.2 + p.1.2 * p.2.1)

def signedNatDiv (d : ℕ) (p : SignedNat) : SignedNat :=
  ((p.1 + (d - p.2 % d)) / d, p.2 / d + 1)

def signedNatToNat (p : SignedNat) : ℕ := p.1 - p.2

def signedNatLt (p : SignedNat × SignedNat) : Bool :=
  decide (p.1.1 + p.2.2 < p.2.1 + p.1.2)

theorem signedNatLt_eq_true (p : SignedNat × SignedNat) :
    signedNatLt p = true ↔ signedNatValue p.1 < signedNatValue p.2 := by
  unfold signedNatLt signedNatValue
  rw [decide_eq_true_eq]
  omega

theorem signedNatValue_add (p : SignedNat × SignedNat) :
    signedNatValue (signedNatAdd p) = signedNatValue p.1 + signedNatValue p.2 := by
  simp only [signedNatValue, signedNatAdd, Nat.cast_add]
  ring

theorem signedNatValue_sub (p : SignedNat × SignedNat) :
    signedNatValue (signedNatSub p) = signedNatValue p.1 - signedNatValue p.2 := by
  simp only [signedNatValue, signedNatSub, Nat.cast_add]
  ring

theorem signedNatValue_mul (p : SignedNat × SignedNat) :
    signedNatValue (signedNatMul p) = signedNatValue p.1 * signedNatValue p.2 := by
  simp only [signedNatValue, signedNatMul, Nat.cast_add, Nat.cast_mul]
  ring

theorem signedNatValue_div {d : ℕ} (hd : 0 < d) (p : SignedNat) :
    signedNatValue (signedNatDiv d p) = signedNatValue p / (d : ℤ) := by
  have hpos : (0 : ℤ) < d := by exact_mod_cast hd
  simp only [signedNatValue, signedNatDiv, Int.natCast_ediv, Nat.cast_add, Nat.cast_one,
    Int.ofNat_sub (Nat.mod_lt _ hd).le, Int.natCast_mod]
  have h : (p.1 : ℤ) + ((d : ℤ) - (p.2 : ℤ) % d) =
      (p.1 : ℤ) - p.2 + ((p.2 : ℤ) / d + 1) * d := by
    rw [add_mul, one_mul]
    linarith [Int.ediv_mul_add_emod (p.2 : ℤ) (d : ℤ)]
  rw [h, Int.add_mul_ediv_right _ _ hpos.ne']
  omega

theorem signedNatToNat_eq (p : SignedNat) : signedNatToNat p = (signedNatValue p).toNat := by
  unfold signedNatToNat signedNatValue
  omega

theorem computableInPolyTime_signedNatAdd :
    ComputableInPolyTime signedNatAdd (encPair signedNatEncoding signedNatEncoding)
      signedNatEncoding := by
  open ComputableInPolyTime in
  have hl := fst signedNatEncoding signedNatEncoding
  have hr := snd signedNatEncoding signedNatEncoding
  open ComputableInPolyTime in
  exact (binary_add' hl.fst' hr.fst').prod (binary_add' hl.snd' hr.snd')

theorem computableInPolyTime_signedNatSub :
    ComputableInPolyTime signedNatSub (encPair signedNatEncoding signedNatEncoding)
      signedNatEncoding := by
  open ComputableInPolyTime in
  have hl := fst signedNatEncoding signedNatEncoding
  have hr := snd signedNatEncoding signedNatEncoding
  open ComputableInPolyTime in
  exact (binary_add' hl.fst' hr.snd').prod (binary_add' hl.snd' hr.fst')

theorem computableInPolyTime_signedNatMul :
    ComputableInPolyTime signedNatMul (encPair signedNatEncoding signedNatEncoding)
      signedNatEncoding := by
  open ComputableInPolyTime in
  have hl := fst signedNatEncoding signedNatEncoding
  have hr := snd signedNatEncoding signedNatEncoding
  open ComputableInPolyTime in
  exact (binary_add' (binary_mul.comp (hl.fst'.prod hr.fst'))
      (binary_mul.comp (hl.snd'.prod hr.snd'))).prod
    (binary_add' (binary_mul.comp (hl.fst'.prod hr.snd'))
      (binary_mul.comp (hl.snd'.prod hr.fst')))

theorem computableInPolyTime_signedNatDiv (d : ℕ) :
    ComputableInPolyTime (signedNatDiv d) signedNatEncoding signedNatEncoding := by
  open ComputableInPolyTime in
  have hp := fst encNat encNat
  have hn := snd encNat encNat
  open ComputableInPolyTime in
  have hd := const (encIn := signedNatEncoding) (encOut := encNat) d
  open ComputableInPolyTime in
  exact (binary_div' (binary_add' hp (binary_sub' hd (binary_mod' hn hd))) hd).prod
    (binary_add' (binary_div' hn hd) (const 1))

theorem computableInPolyTime_signedNatToNat :
    ComputableInPolyTime signedNatToNat signedNatEncoding encNat :=
  ComputableInPolyTime.binary_sub' (ComputableInPolyTime.fst encNat encNat)
    (ComputableInPolyTime.snd encNat encNat)

theorem computableInPolyTime_signedNatLt :
    ComputableInPolyTime signedNatLt (encPair signedNatEncoding signedNatEncoding) encBool := by
  open ComputableInPolyTime in
  have hl := fst signedNatEncoding signedNatEncoding
  have hr := snd signedNatEncoding signedNatEncoding
  open ComputableInPolyTime in
  exact binary_lt' (binary_add' hl.fst' hr.snd') (binary_add' hr.fst' hl.snd')

def signedNatMin (p : SignedNat × SignedNat) : SignedNat :=
  if signedNatLt p then p.1 else p.2

def signedNatMax (p : SignedNat × SignedNat) : SignedNat :=
  if signedNatLt p then p.2 else p.1

theorem signedNatValue_min (p : SignedNat × SignedNat) :
    signedNatValue (signedNatMin p) = min (signedNatValue p.1) (signedNatValue p.2) := by
  unfold signedNatMin
  split_ifs with hp
  · rw [min_eq_left ((signedNatLt_eq_true p).mp hp).le]
  · rw [min_eq_right (not_lt.mp (hp ∘ (signedNatLt_eq_true p).mpr))]

theorem signedNatValue_max (p : SignedNat × SignedNat) :
    signedNatValue (signedNatMax p) = max (signedNatValue p.1) (signedNatValue p.2) := by
  unfold signedNatMax
  split_ifs with hp
  · rw [max_eq_right ((signedNatLt_eq_true p).mp hp).le]
  · rw [max_eq_left (not_lt.mp (hp ∘ (signedNatLt_eq_true p).mpr))]

theorem computableInPolyTime_signedNatMin :
    ComputableInPolyTime signedNatMin (encPair signedNatEncoding signedNatEncoding)
      signedNatEncoding :=
  computableInPolyTime_signedNatLt.ite (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _)

theorem computableInPolyTime_signedNatMax :
    ComputableInPolyTime signedNatMax (encPair signedNatEncoding signedNatEncoding)
      signedNatEncoding :=
  computableInPolyTime_signedNatLt.ite (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.fst _ _)

end PCP.BGHSV05
