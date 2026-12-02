import PCP.GoldreichSudan.Codes.BinaryBlockTransport
import PCP.GoldreichSudan.Theorem22.Distance
/-!
# The binary code of Goldreich–Sudan Theorem 2.2(2) as a code on bits

The binary code of Goldreich–Sudan §3.4 encodes a polynomial of total degree at most `d` by the
truncated FS code, then the multilinear inner code, then the Hadamard code. This file defines it
as a `Code` whose message is the vector of all coefficient bits (`binaryMessageCode`): the bits
are decoded to field coefficients in a fixed `F₂`-basis of `F` before encoding. It proves that
this code is `F₂`-linear and that its codewords are `binaryCodewordsFin`.
-/

namespace PCP.GoldreichSudan
section
noncomputable section
open scoped BigOperators
variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F]
variable {m d n h d' k : ℕ}
/-- The binary code of GS §3.4 with the coefficient bits as message: decode the
`|ExpLE m d| · k` bits to the coefficients of a polynomial of total degree at most `d` in the
basis `b`, then apply `binaryEncode`. -/
def binaryMessageCode (b : Module.Basis (Fin k) (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m) :
    Code (ZMod 2) (Fintype.card (ExpLE m d) * k)
      (Fintype.card ((Fin n × MlAssign F h d') × (Fin k → ZMod 2))) where
  encode x i := binaryEncode b hd R
    (msgPoly d fun e => basisDecodeVector b x (Fintype.equivFin (ExpLE m d) e))
    ((binaryIndexEquiv F n h d' k).symm i)

/-- `binaryMessageCode` is `F₂`-linear. -/
theorem binaryMessageCode_isLinearCode (b : Module.Basis (Fin k) (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m) :
    IsLinearCode (binaryMessageCode b hd R) := by
  intro a c x y
  have hdecode :
      (fun e => basisDecodeVector b (a • x + c • y) (Fintype.equivFin (ExpLE m d) e)) =
        (algebraMap (ZMod 2) F a) •
          (fun e => basisDecodeVector b x (Fintype.equivFin (ExpLE m d) e)) +
        (algebraMap (ZMod 2) F c) •
          (fun e => basisDecodeVector b y (Fintype.equivFin (ExpLE m d) e)) := by
    rw [basisDecodeVector_add, basisDecodeVector_smul, basisDecodeVector_smul]
    funext e
    simp [Algebra.smul_def]
  funext i
  dsimp only [binaryMessageCode, binaryEncode]
  rw [hdecode, msgPoly_linear, concatEncode_linear]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp [hadEncode_apply, bits, ← Algebra.smul_def, Finset.sum_add_distrib,
    Finset.mul_sum, mul_add, mul_left_comm]

/-- The codewords of `binaryMessageCode` are exactly `binaryCodewordsFin`, the codeword set of
the binary tester. -/
theorem binaryMessageCode_codewords_eq (b : Module.Basis (Fin k) (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m) :
    (binaryMessageCode b hd R).codewords = binaryCodewordsFin b hd R := by
  classical
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    let p := msgPoly d fun e =>
      basisDecodeVector b x (Fintype.equivFin (ExpLE m d) e)
    change PCP.RobustLTC.MProduct.reindexWord (binaryIndexEquiv F n h d' k).symm
      ((binaryMessageCode b hd R).encode x) ∈ binaryCodewords b hd R
    refine ⟨⟨concatEncode hd R p, ?_⟩, ?_⟩
    · exact ⟨⟨truncEncode d R p, ⟨p, msgPoly_totalDegree_le _, rfl⟩⟩, rfl⟩
    · funext z
      simp [PCP.RobustLTC.MProduct.reindexWord, binaryMessageCode, binaryEncode, p]
  · intro hw
    change PCP.RobustLTC.MProduct.reindexWord (binaryIndexEquiv F n h d' k).symm w ∈
      binaryCodewords b hd R at hw
    rcases hw with ⟨⟨v, hv⟩, hvw⟩
    rcases hv with ⟨⟨t, ht⟩, htv⟩
    rcases ht with ⟨p, hp, htp⟩
    let c₀ : ExpLE m d → F :=
      polySpaceCoeffEquiv (F := F) (m := m) (d := d)
        ⟨p, mem_polySpace.mpr hp⟩
    let c : Fin (Fintype.card (ExpLE m d)) → F :=
      fun i => c₀ ((Fintype.equivFin (ExpLE m d)).symm i)
    have hc : (fun e => c (Fintype.equivFin (ExpLE m d) e)) = c₀ := by
      funext e
      simp [c]
    have hp' : msgPoly d c₀ = p := congrArg Subtype.val
      ((polySpaceCoeffEquiv (F := F) (m := m) (d := d)).left_inv
        ⟨p, mem_polySpace.mpr hp⟩)
    have hv : v = concatEncode hd R p := by
      change (fun z => mlEncode (symToMl hd (t z.1)) z.2) = v at htv
      rw [← htv, htp]
      rfl
    refine ⟨basisEncodeVector b c, ?_⟩
    funext i
    have hi := congrFun hvw ((binaryIndexEquiv F n h d' k).symm i)
    dsimp only [binaryMessageCode]
    rw [basisDecodeVector_encode, hc, hp']
    simpa [PCP.RobustLTC.MProduct.reindexWord, hv, binaryEncode] using hi

end
end
end PCP.GoldreichSudan
