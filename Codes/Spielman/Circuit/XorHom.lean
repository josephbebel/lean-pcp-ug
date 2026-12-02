import Codes.Spielman.SharedLocalCircuit
import ForMathlib.LinearAlgebra.BinaryBasis

/-!
# Compiling XOR homomorphisms

An XOR homomorphism on Boolean words is determined by its values on coordinate units.
Evaluating each output as a binary linear form gives a circuit with at most
`outputs * inputs` XOR gates.
-/

namespace Codes.Spielman

open ForMathlib (coordinateUnit)

/-- A Boolean XOR-homomorphism is the linear form given by its values on coordinate units. -/
theorem xorLinearValue_eq_of_xorHom
    {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hzero : f (fun _ => false) = false)
    (hxor : ∀ x y, f (fun i => x i ^^ y i) = (f x ^^ f y))
    (x : Fin n → Bool) :
    xorLinearValue (fun i => f (coordinateUnit i)) x = f x := by
  induction n with
  | zero =>
      have hx : x = fun _ => false := by
        funext i
        exact Fin.elim0 i
      rw [hx, hzero]
      rfl
  | succ n ih =>
      let head : Fin (n + 1) → Bool :=
        fun j => if x 0 then coordinateUnit (0 : Fin (n + 1)) j else false
      let tail : Fin (n + 1) → Bool :=
        Fin.cases false (fun i => x i.succ)
      have hx : (fun j => head j ^^ tail j) = x := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [head, tail, coordinateUnit]
        · simp [head, tail, coordinateUnit]
      let fTail : (Fin n → Bool) → Bool :=
        fun y => f (Fin.cases false y)
      have hzeroTail : fTail (fun _ => false) = false := by
        change f (Fin.cases false (fun _ => false)) = false
        convert hzero using 2
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp
      have hxorTail :
          ∀ y z, fTail (fun i => y i ^^ z i) = (fTail y ^^ fTail z) := by
        intro y z
        change f (Fin.cases false (fun i => y i ^^ z i)) =
          (f (Fin.cases false y) ^^ f (Fin.cases false z))
        rw [← hxor]
        congr 1
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp
      have htailBasis :
          ∀ i : Fin n, fTail (coordinateUnit i) = f (coordinateUnit i.succ) := by
        intro i
        change f (Fin.cases false (coordinateUnit i)) = f (coordinateUnit i.succ)
        congr 1
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cases_zero, coordinateUnit]
          symm
          simp only [decide_eq_false_iff_not]
          intro h
          have hval := congrArg Fin.val h
          simp at hval
        · simp [coordinateUnit]
      have htail := ih fTail hzeroTail hxorTail (fun i => x i.succ)
      rw [xorLinearValue]
      simp only [htailBasis] at htail
      rw [htail]
      have hdecomp := hxor head tail
      rw [hx] at hdecomp
      rw [hdecomp]
      have hhead :
          f head =
            (if x 0 then f (coordinateUnit (0 : Fin (n + 1))) else false) := by
        cases hx0 : x 0 <;> simp [head, hx0, hzero]
      have htailEq : f tail = fTail (fun i => x i.succ) := by
        rfl
      rw [hhead, htailEq]
      cases hx0 : x 0 <;>
        cases hb : f (coordinateUnit (0 : Fin (n + 1))) <;>
        simp

/-- The multi-output XOR circuit computing, at each output `j`, the `𝔽₂`-linear form with
coefficients `f (coordinateUnit i) j`. It computes `f` whenever `f` is an XOR-homomorphism. -/
def xorHomSharedCircuit {inputs outputs : ℕ}
    (f : (Fin inputs → Bool) → Fin outputs → Bool) :
    SharedBinaryEncoderCircuit inputs outputs :=
  parallelXorLinearSharedCircuit fun j i => f (coordinateUnit i) j

theorem xorHomSharedCircuit_eval
    {inputs outputs : ℕ} (f : (Fin inputs → Bool) → Fin outputs → Bool)
    (hzero : f (fun _ => false) = fun _ => false)
    (hxor : ∀ x y, f (fun i => x i ^^ y i) = fun j => f x j ^^ f y j)
    (x : Fin inputs → Bool) :
    (xorHomSharedCircuit f).evalOutputs x = f x := by
  rw [xorHomSharedCircuit, parallelXorLinearSharedCircuit_eval]
  funext j
  exact xorLinearValue_eq_of_xorHom (fun y => f y j)
    (congrFun hzero j) (fun y z => congrFun (hxor y z) j) x

theorem xorHomSharedCircuit_size_le
    {inputs outputs : ℕ} (f : (Fin inputs → Bool) → Fin outputs → Bool) :
    (xorHomSharedCircuit f).size ≤ outputs * inputs := by
  exact parallelXorLinearSharedCircuit_size_le _

end Codes.Spielman
