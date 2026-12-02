import ForMathlib.LinearAlgebra.BinaryRetraction
import UniqueGames.AffinePatch.Basic

/-!
# Scalar extension of binary affine maps to a characteristic-two field (note Part III)

A binary affine map `A₂ : F₂^a → F₂^b` (the existing `AffineMapData 2 a b`) scalar-extends to
`A_F : F^a → F^b` by embedding its `F₂` coefficients into a characteristic-two field `F` via
`algebraMap (ZMod 2) F`.  This file proves the two commuting laws underlying soundness and
completeness transfer:

* **III.1** the binary retraction `τ` (Part II) commutes with the scalar-extended map:
  `retract (A_F x) = A₂ (retract x)`  (`retractVec_evalField_scalarExtend`);
* **III.2** the embedding `ι` commutes with the scalar-extended map:
  `A_F (embed x) = embed (A₂ x)`  (`evalField_scalarExtend_embedVec`).

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace ScalarExtension
open ForMathlib.ScalarExtension

noncomputable section

local instance instFactNatPrimeTwo_affineScalarExtension : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_affineScalarExtension : NeZero 2 :=
  ⟨by decide⟩

variable {F : Type*} [Field F] [CharP F 2]

local instance instAlgebraZModTwo_affine : Algebra (ZMod 2) F := ZMod.algebra F 2

/-- `F`-valued affine map data: the scalar type is a field `F`, not `ZMod q`. -/
structure AffineMapDataField (F : Type*) (m r : ℕ) where
  lin : Fin r → Fin m → F
  shift : Fin r → F

/-- Evaluate an `F`-valued affine map. -/
def AffineMapDataField.eval {F : Type*} [NonAssocSemiring F] {m r : ℕ}
    (A : AffineMapDataField F m r) (x : Fin m → F) : Fin r → F :=
  fun j => (∑ i : Fin m, A.lin j i * x i) + A.shift j

/-- Scalar extension of a binary affine map `AffineMapData 2 m r` to the field `F`. -/
def scalarExtend {m r : ℕ} (A : AffineMapData 2 m r) : AffineMapDataField F m r where
  lin j i := algebraMap (ZMod 2) F (A.lin j i)
  shift j := algebraMap (ZMod 2) F (A.shift j)

/-- Coordinatewise binary retraction of an `F`-vector. -/
def retractVec (τ : F →ₗ[ZMod 2] ZMod 2) {m : ℕ} (x : Fin m → F) : Fin m → ZMod 2 :=
  fun i => τ (x i)

/-- Coordinatewise embedding of an `F₂`-vector into `F`. -/
def embedVec {m : ℕ} (x : Fin m → ZMod 2) : Fin m → F :=
  fun i => algebraMap (ZMod 2) F (x i)

/-- The retraction recovers an embedded binary scalar: `τ(ι b) = b`. -/
theorem retract_algebraMap (τ : F →ₗ[ZMod 2] ZMod 2) (hτ : τ (1 : F) = 1) (b : ZMod 2) :
    τ (algebraMap (ZMod 2) F b) = b := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hτ, smul_eq_mul, mul_one]

/-- The retraction pulls an embedded binary scalar out of a product: `τ(ι c · v) = c · τ v`. -/
theorem retract_algebraMap_mul (τ : F →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (v : F) :
    τ (algebraMap (ZMod 2) F c * v) = c * τ v := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Coordinatewise retraction is a left inverse of coordinatewise embedding (Corollary II.2). -/
theorem retractVec_embedVec {m : ℕ} (τ : F →ₗ[ZMod 2] ZMod 2) (hτ : τ (1 : F) = 1)
    (x : Fin m → ZMod 2) :
    retractVec τ (embedVec (F := F) x) = x := by
  funext i
  exact retract_algebraMap τ hτ (x i)

/-- Coordinatewise embedding into a characteristic-two field is injective. -/
theorem embedVec_injective {m : ℕ} : Function.Injective (embedVec (F := F) (m := m)) := by
  obtain ⟨τ, hτ⟩ := exists_binary_retraction F
  exact Function.LeftInverse.injective (g := retractVec τ) (retractVec_embedVec τ hτ)

/--
**Theorem III.1 — retraction commutes with scalar-extended affine maps.**
`retract (A_F x) = A₂ (retract x)`. -/
theorem retractVec_evalField_scalarExtend
    {m r : ℕ} (τ : F →ₗ[ZMod 2] ZMod 2) (hτ : τ (1 : F) = 1)
    (A : AffineMapData 2 m r) (x : Fin m → F) :
    retractVec τ ((scalarExtend A).eval x) = A.eval (retractVec τ x) := by
  funext j
  show τ ((scalarExtend A).eval x j) = A.eval (retractVec τ x) j
  simp only [AffineMapDataField.eval, scalarExtend, AffineMapData.eval, retractVec]
  rw [map_add, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact retract_algebraMap_mul τ (A.lin j i) (x i)
  · exact retract_algebraMap τ hτ (A.shift j)

/--
**Theorem III.2 — embedding commutes with scalar-extended affine maps.**
`A_F (embed x) = embed (A₂ x)`. -/
theorem evalField_scalarExtend_embedVec
    {m r : ℕ} (A : AffineMapData 2 m r) (x : Fin m → ZMod 2) :
    (scalarExtend (F := F) A).eval (embedVec x) = embedVec (A.eval x) := by
  funext j
  show (scalarExtend (F := F) A).eval (embedVec x) j = embedVec (A.eval x) j
  simp only [AffineMapDataField.eval, scalarExtend, embedVec, AffineMapData.eval]
  rw [map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]

/-- The binary linear part `L₂ x j = ∑ i A.lin j i * x i`. -/
def binLinear {m r : ℕ} (A : AffineMapData 2 m r) (x : Fin m → ZMod 2) : Fin r → ZMod 2 :=
  fun j => ∑ i : Fin m, A.lin j i * x i

/-- If the affine map `A` is surjective, its linear part is surjective (characteristic two:
the shift is cancellable). -/
theorem binLinear_surjective {m r : ℕ} (A : AffineMapData 2 m r)
    (hsurj : Function.Surjective A.eval) :
    Function.Surjective (binLinear A) := by
  intro w
  obtain ⟨x, hx⟩ := hsurj (fun j => w j + A.shift j)
  refine ⟨x, ?_⟩
  funext j
  have hxj := congrFun hx j
  simp only [AffineMapData.eval] at hxj
  -- hxj : (∑ i, A.lin j i * x i) + A.shift j = w j + A.shift j
  exact add_right_cancel hxj

/--
**Theorem III.3 — scalar extension preserves surjectivity.**  If a binary affine map is surjective,
its scalar extension to the characteristic-two field `F` is surjective. -/
theorem evalField_scalarExtend_surjective {m r : ℕ}
    (A : AffineMapData 2 m r) (hsurj : Function.Surjective A.eval) :
    Function.Surjective ((scalarExtend (F := F) A).eval) := by
  classical
  have hLsurj := binLinear_surjective A hsurj
  obtain ⟨vs, hvs⟩ := hLsurj A.shift
  choose vb hvb using (fun j : Fin r => hLsurj (Pi.single j 1))
  intro Y
  refine ⟨embedVec vs + ∑ j : Fin r, Y j • embedVec (vb j), ?_⟩
  funext k
  show (scalarExtend (F := F) A).eval (embedVec vs + ∑ j : Fin r, Y j • embedVec (vb j)) k = Y k
  simp only [AffineMapDataField.eval, scalarExtend, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, embedVec, smul_eq_mul]
  set ι := algebraMap (ZMod 2) F with hιdef
  -- expand the inner product over `i` and the basis sum over `j`
  have hmain :
      (∑ i : Fin m, ι (A.lin k i) * (ι (vs i) + ∑ j : Fin r, Y j * ι (vb j i)))
        = ι (A.shift k) + Y k := by
    -- distribute over the inner sum
    have e1 :
        (∑ i : Fin m, ι (A.lin k i) * (ι (vs i) + ∑ j : Fin r, Y j * ι (vb j i)))
          = (∑ i : Fin m, ι (A.lin k i) * ι (vs i))
            + ∑ i : Fin m, ∑ j : Fin r, ι (A.lin k i) * (Y j * ι (vb j i)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_add, Finset.mul_sum]
    -- first term recovers `ι (shift k)` via the linear-part identity for `vs`
    have e2 : (∑ i : Fin m, ι (A.lin k i) * ι (vs i)) = ι (A.shift k) := by
      have h := congrFun hvs k
      simp only [binLinear] at h
      rw [← h, map_sum]
      apply Finset.sum_congr rfl; intro i _; rw [map_mul]
    -- the double sum collapses to `Y k` via the standard-basis preimages `vb`
    have e3 :
        (∑ i : Fin m, ∑ j : Fin r, ι (A.lin k i) * (Y j * ι (vb j i))) = Y k := by
      rw [Finset.sum_comm]
      have e3a : ∀ j : Fin r,
          (∑ i : Fin m, ι (A.lin k i) * (Y j * ι (vb j i)))
            = Y j * ι ((Pi.single j (1 : ZMod 2) : Fin r → ZMod 2) k) := by
        intro j
        have hj := congrFun (hvb j) k
        simp only [binLinear] at hj
        have hfactor :
            (∑ i : Fin m, ι (A.lin k i) * (Y j * ι (vb j i)))
              = Y j * ∑ i : Fin m, ι (A.lin k i) * ι (vb j i) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        rw [hfactor]
        congr 1
        rw [← hj, map_sum]
        apply Finset.sum_congr rfl; intro i _; rw [map_mul]
      rw [Finset.sum_congr rfl (fun j _ => e3a j)]
      rw [Finset.sum_eq_single k]
      · rw [Pi.single_eq_same, map_one, mul_one]
      · intro j _ hjk
        rw [Pi.single_eq_of_ne hjk.symm, map_zero, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [e1, e2, e3]
  rw [hmain]
  -- char two: ι(shift k) + Y k + ι(shift k) = Y k
  have hchar : ∀ z w : F, z + w + z = w := by
    intro z w
    have hzz : z + z = 0 := by
      have h2 : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
      have hzw : z + z = ((2 : ℕ) : F) * z := by push_cast; ring
      rw [hzw, h2, zero_mul]
    rw [add_right_comm, hzz, zero_add]
  exact hchar _ _

end

end ScalarExtension
end UniqueGames.ConstantRegime
