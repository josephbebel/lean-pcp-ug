import PCP.HarshaSudan.Encoded.BinaryField.QuotientCoeffEquiv
import PCP.HarshaSudan.MIPVerifier
import PCP.HarshaSudan.AnswerEncoding

/-!
# The random tape of the MIP verifier as field coordinates

The randomness `FullMIPRand 𝔽 m r` of the MIP verifier of Harsha–Sudan, *Small PCPs with low query
complexity* (§3.4) consists of the three vectors `a, b, c ∈ 𝔽^m` of a parametrized plane, plane
coordinates `t ∈ 𝔽²` (the tested point is the plane's point at `t`), and a point `z ∈ 𝔽^r`. For
`𝔽 = GF(2)[X]/(p)` with `deg p = f`, `fullMIPCoeffTapeEquiv` identifies a Boolean tape of
`f (3m + 2 + r)` bits with this randomness: the tape is cut into `3m + 2 + r` consecutive `f`-bit
coefficient words (`mipTapeSlots`), read in the order `a, b, c, t, z` (`fullMIPCoordinateEquiv`).
-/

namespace PCP.HarshaSudan
section

open BinaryPolynomial

/-- The bijection `𝔽^(a+b) ≃ 𝔽^a × 𝔽^b` splitting a vector after its first `a` coordinates. -/
def splitFieldCoordinates (a b : ℕ) (F : Type*) :
    (Fin (a + b) → F) ≃ (Fin a → F) × (Fin b → F) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl F)).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) F)

/-- The bijection `𝔽^(3m+2+r) ≃ FullMIPRand 𝔽 m r` reading the coordinates in order as the three
plane vectors `a, b, c ∈ 𝔽^m`, the plane coordinates `t ∈ 𝔽²` and the point `z ∈ 𝔽^r`. -/
def fullMIPCoordinateEquiv (F : Type*) [Field F] (m r : ℕ) :
    (Fin (3 * m + 2 + r) → F) ≃ FullMIPRand F m r := by
  let A := Fin m → F
  let T := Fin 2 → F
  let Z := Fin r → F
  let e0 : (Fin (3 * m + 2 + r) → F) ≃
      (Fin (m + (m + (m + (2 + r)))) → F) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl F)
  let e1 : (Fin (m + (m + (m + (2 + r)))) → F) ≃ A × (A × (A × (T × Z))) :=
    (splitFieldCoordinates m (m + (m + (2 + r))) F).trans
      (Equiv.prodCongr (Equiv.refl A)
        ((splitFieldCoordinates m (m + (2 + r)) F).trans
          (Equiv.prodCongr (Equiv.refl A)
            ((splitFieldCoordinates m (2 + r) F).trans
              (Equiv.prodCongr (Equiv.refl A) (splitFieldCoordinates 2 r F))))))
  let e2 : A × (A × (A × (T × Z))) ≃ ((A × (A × A)) × T) × Z :=
    { toFun := fun x => (((x.1, (x.2.1, x.2.2.1)), x.2.2.2.1), x.2.2.2.2)
      invFun := fun y => (y.1.1.1, (y.1.1.2.1, (y.1.1.2.2, (y.1.2, y.2))))
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl }
  exact e0.trans (e1.trans e2)

theorem fullMIPCoordinateEquiv_a (F : Type*) [Field F] (m r : ℕ)
    (v : Fin (3 * m + 2 + r) → F) (i : Fin m) :
    (fullMIPCoordinateEquiv F m r v).1.1.1 i = v ⟨i.val, by omega⟩ := by
  simp [fullMIPCoordinateEquiv, splitFieldCoordinates, finCongr]
  congr 1

theorem fullMIPCoordinateEquiv_b (F : Type*) [Field F] (m r : ℕ)
    (v : Fin (3 * m + 2 + r) → F) (i : Fin m) :
    (fullMIPCoordinateEquiv F m r v).1.1.2.1 i = v ⟨m + i.val, by omega⟩ := by
  simp [fullMIPCoordinateEquiv, splitFieldCoordinates, finCongr]
  congr 1

theorem fullMIPCoordinateEquiv_c (F : Type*) [Field F] (m r : ℕ)
    (v : Fin (3 * m + 2 + r) → F) (i : Fin m) :
    (fullMIPCoordinateEquiv F m r v).1.1.2.2 i = v ⟨2 * m + i.val, by omega⟩ := by
  simp [fullMIPCoordinateEquiv, splitFieldCoordinates, finCongr]
  congr 1
  apply Fin.ext
  simp
  omega

theorem fullMIPCoordinateEquiv_t (F : Type*) [Field F] (m r : ℕ)
    (v : Fin (3 * m + 2 + r) → F) (i : Fin 2) :
    (fullMIPCoordinateEquiv F m r v).1.2 i = v ⟨3 * m + i.val, by omega⟩ := by
  simp [fullMIPCoordinateEquiv, splitFieldCoordinates, finCongr]
  congr 1
  apply Fin.ext
  simp
  omega

theorem fullMIPCoordinateEquiv_z (F : Type*) [Field F] (m r : ℕ)
    (v : Fin (3 * m + 2 + r) → F) (i : Fin r) :
    (fullMIPCoordinateEquiv F m r v).2 i = v ⟨3 * m + 2 + i.val, by omega⟩ := by
  simp [fullMIPCoordinateEquiv, splitFieldCoordinates, finCongr]
  congr 1
  apply Fin.ext
  simp
  omega

/-- The bijection cutting a tape of `f q` bits into `q` consecutive `f`-bit words: bit `i` of word
`j` is tape bit `j f + i` (`mipTapeSlots_apply`). -/
def mipTapeSlots (f q : ℕ) : RandTape (f * q) ≃ (Fin q → RandTape f) :=
  (Equiv.arrowCongr (finCongr (Nat.mul_comm f q)) (Equiv.refl Bool)).trans
    (answerFlatten q f).symm

theorem mipTapeSlots_apply (f q : ℕ) (R : RandTape (f * q))
    (j : Fin q) (i : Fin f) :
    mipTapeSlots f q R j i = R ⟨j.val * f + i.val, by
      have hj := j.isLt
      have hi := i.isLt
      nlinarith⟩ := by
  simp [mipTapeSlots, finCongr]
  congr 1
  apply Fin.ext
  simp
  ring

/-- The bijection between Boolean tapes of `f (3m + 2 + r)` bits and the MIP randomness over
`GF(2)[X]/(p)`, `deg p = f`: each `f`-bit word is the coefficient word of a field element
(`quotientCoeffEquiv`), and the field elements are read by `fullMIPCoordinateEquiv`. -/
noncomputable def fullMIPCoeffTapeEquiv (p : Polynomial (ZMod 2)) (f m r : ℕ)
    [Fact (Irreducible p)] (hp : p.Monic) (hdegree : p.natDegree = f) :
    RandTape (f * (3 * m + 2 + r)) ≃ FullMIPRand (AdjoinRoot p) m r :=
  (mipTapeSlots f (3 * m + 2 + r)).trans
    ((Equiv.arrowCongr (Equiv.refl (Fin (3 * m + 2 + r)))
      (quotientCoeffEquiv p f hp hdegree)).trans
      (fullMIPCoordinateEquiv (AdjoinRoot p) m r))

end
end PCP.HarshaSudan
