import Codes.Spielman.StrongRank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! Binary evaluation of the fixed modular affine rows in a Tanner endpoint. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman

abbrev StrongAffineInput := ℕ × ℕ × ℕ
abbrev strongAffineInputEncoding := encPair encNat (encPair encNat encNat)

def strongAffineNaturalRow (a b c : ℕ) (p : StrongAffineInput) : ℕ :=
  a * p.2.1 + b * p.2.2 + c

def strongAffineResidue (a b c : ℤ) (p : StrongAffineInput) : ℕ :=
  (strongAffineNaturalRow a.toNat b.toNat c.toNat p +
    (p.1 - strongAffineNaturalRow (-a).toNat (-b).toNat (-c).toNat p % p.1)) % p.1

theorem computableInPolyTime_strongAffineNaturalRow (a b c : ℕ) :
    ComputableInPolyTime (strongAffineNaturalRow a b c) strongAffineInputEncoding encNat := by
  open ComputableInPolyTime in
  have hi := snd encNat (encPair encNat encNat)
  open ComputableInPolyTime in
  exact binary_add' (binary_add'
    (binary_mul.comp ((const a).prod hi.fst'))
    (binary_mul.comp ((const b).prod hi.snd'))) (const c)

theorem computableInPolyTime_strongAffineResidue (a b c : ℤ) :
    ComputableInPolyTime (strongAffineResidue a b c) strongAffineInputEncoding encNat := by
  open ComputableInPolyTime in
  have hm := fst encNat (encPair encNat encNat)
  open ComputableInPolyTime in
  have hneg := binary_mod'
    (computableInPolyTime_strongAffineNaturalRow (-a).toNat (-b).toNat (-c).toNat) hm
  open ComputableInPolyTime in
  exact binary_mod' (binary_add' (computableInPolyTime_strongAffineNaturalRow
    a.toNat b.toNat c.toNat) (binary_sub' hm hneg)) hm

theorem natCast_toNat_sub_neg_toNat (a : ℤ) : (a.toNat : ℤ) - (-a).toNat = a := by
  cases a with
  | ofNat n => simp
  | negSucc n =>
    change 0 - ((n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ)
    exact zero_sub _

theorem strongAffineResidue_eq (a b c : ℤ) (p : StrongAffineInput) (hm : 0 < p.1) :
    (strongAffineResidue a b c p : ℤ) = (a * p.2.1 + b * p.2.2 + c) % p.1 := by
  let P := strongAffineNaturalRow a.toNat b.toNat c.toNat p
  let N := strongAffineNaturalRow (-a).toNat (-b).toNat (-c).toNat p
  have hPN : (P : ℤ) - N = a * p.2.1 + b * p.2.2 + c := by
    simp only [P, N, strongAffineNaturalRow, Nat.cast_add, Nat.cast_mul]
    have ha := congrArg (fun t : ℤ => t * (p.2.1 : ℤ)) (natCast_toNat_sub_neg_toNat a)
    have hb := congrArg (fun t : ℤ => t * (p.2.2 : ℤ)) (natCast_toNat_sub_neg_toNat b)
    simp only [sub_mul] at ha hb
    linarith [natCast_toNat_sub_neg_toNat c]
  change (↑((P + (p.1 - N % p.1)) % p.1) : ℤ) = _
  rw [Int.natCast_mod, Nat.cast_add, Int.ofNat_sub (Nat.mod_lt N hm).le, Int.natCast_mod, ← hPN]
  have h : (P : ℤ) + ((p.1 : ℤ) - (N : ℤ) % p.1) =
      (P : ℤ) - N + ((N : ℤ) / p.1 + 1) * p.1 := by
    rw [add_mul, one_mul]
    linarith [Int.ediv_mul_add_emod (N : ℤ) (p.1 : ℤ)]
  rw [h]
  exact Int.add_mul_emod_self_right _ _ _

theorem strongAffineResidue_val {m : ℕ} [NeZero m] (a b c : ℤ) (x y : ZMod m) :
    strongAffineResidue a b c (m, x.val, y.val) =
      (a * x + b * y + c : ZMod m).val := by
  exact Int.ofNat.inj ((strongAffineResidue_eq a b c (m, x.val, y.val) (NeZero.pos m)).trans
    (strongAffineRow_val a b c x y).symm)

/-- Compile one fixed increment, source fiber and third coordinate to a binary endpoint key.
The source's two modular coordinates and modulus are the only runtime inputs. -/
noncomputable def strongAffineEndpointKey (a b : ℤ × ℤ × ℤ) (z f : ℕ)
    (p : StrongAffineInput) : ℕ :=
  f + strongFiberQ * (z + 5 * strongAffineResidue b.1 b.2.1 b.2.2 p +
    5 * p.1 * strongAffineResidue a.1 a.2.1 a.2.2 p)

theorem computableInPolyTime_strongAffineEndpointKey (a b : ℤ × ℤ × ℤ) (z f : ℕ) :
    ComputableInPolyTime (strongAffineEndpointKey a b z f) strongAffineInputEncoding encNat := by
  open ComputableInPolyTime in
  have hm := fst encNat (encPair encNat encNat)
  have hx := computableInPolyTime_strongAffineResidue a.1 a.2.1 a.2.2
  have hy := computableInPolyTime_strongAffineResidue b.1 b.2.1 b.2.2
  open ComputableInPolyTime in
  have hmx := binary_mul.comp ((binary_mul.comp ((const 5).prod hm)).prod hx)
  open ComputableInPolyTime in
  have hl := binary_add' (binary_add' (const z) (binary_mul.comp ((const 5).prod hy))) hmx
  open ComputableInPolyTime in
  exact binary_add' (const f) (binary_mul.comp ((const strongFiberQ).prod hl))

theorem exists_computableInPolyTime_strongIncrementEndpointKey
    (h : {h : StrongFiber // h ≠ 0}) (f : StrongFiber) (z : ZMod 5) :
    ∃ lookup : StrongAffineInput → ℕ,
      ComputableInPolyTime lookup strongAffineInputEncoding encNat ∧
      ∀ (m : ℕ) [NeZero m] (x y : ZMod m),
        lookup (m, x.val, y.val) =
          strongVertexKey m (strongIncrementEndpoint m ((x, y, z), f) h) := by
  obtain ⟨a, b, shift, ha⟩ := exists_strongAffineAction_increment h
  refine ⟨strongAffineEndpointKey a b (z + shift).val (strongFiberKey (f + h.val)),
    computableInPolyTime_strongAffineEndpointKey .., ?_⟩
  intro m _ x y
  rw [ha, strongVertexKey_eq, lvtxKey, lvtxEnum_apply_val]
  simp only [strongAffineEndpointKey, strongAffineAction, strongAffineResidue_val]

end PCP.BGHSV05
