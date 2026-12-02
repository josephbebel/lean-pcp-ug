import UniqueGames.ConstantRegime.Triangle.LocalCodebook
import UniqueGames.ConstantRegime.Triangle.BasisTail
import Mathlib.Data.Finset.Card

/-!
# UniqueGames.ConstantRegime.Triangle.Codebook

Concrete triangle-codebook wrappers built from `Core` and `Core2`.

This file packages the first fully formalized concrete `d = 4` local codebook:

* three separated head vectors `a`, `b`, `a + b`;
* three distinct basis tails;
* the resulting local slice-kernel intersection is a line for every nondegenerate prefix;
* each generator frequency has raw pure eigenvalue `3 / 4`.

The more ambitious filtered-operator route was superseded by this concrete package and the later
pinning modules.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

section TriangleBasisCodebook

variable {n2 n3 n4 : ℕ}

/-- The concrete basis-tail family used for the triangle codebook. -/
def triangleBasisTail
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4) :
    Fin 3 → Tensor [n3, n4] :=
  codeTail u v

/-- The concrete triangle generators with basis tails. -/
def triangleBasisGenerator
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4) :
    Fin 3 → Tensor [n2, n3, n4] :=
  codeGenerator (triangleHead a b) u v

/-- The concrete triangle span with basis tails. -/
def triangleBasisSpan
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4) :
    Submodule F2 (Tensor [n2, n3, n4]) :=
  triangleSpan a b (triangleBasisTail u v)

theorem triangleBasisTail_linearIndependent
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i)) :
    LinearIndependent F2 (triangleBasisTail u v) := by
  change LinearIndependent F2 (codeTail u v)
  exact linearIndependent_codeTail (m := 3) (u := u) (v := v) hcoord

theorem triangleBasisGenerator_eq_separatedGenerator
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4) :
    triangleBasisGenerator a b u v
      =
    separatedGenerator (triangleHead a b) (triangleBasisTail u v) := by
  funext i
  rfl

theorem triangleHead_injective
    (a b : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Function.Injective (triangleHead a b) := by
  have hzero_two : triangleHead a b 0 ≠ triangleHead a b 2 := by
    intro h
    apply hb
    have h' := congrArg (fun x : Tensor [n2] => x + a) h
    simpa [triangleHead, add_assoc, add_left_comm, add_comm] using h'
  have hone_two : triangleHead a b 1 ≠ triangleHead a b 2 := by
    intro h
    apply ha
    have h' := congrArg (fun x : Tensor [n2] => x + b) h
    simpa [triangleHead, add_assoc, add_left_comm, add_comm] using h'
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hab hij).elim
  · exact (hzero_two hij).elim
  · exact (hab hij.symm).elim
  · rfl
  · exact (hone_two hij).elim
  · exact (hzero_two hij.symm).elim
  · exact (hone_two hij.symm).elim
  · rfl

theorem rawPureEigenvalue_triangleBasisGenerator_eq_threeQuarters
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i))
    {i : Fin 3}
    (hhead : triangleHead a b i ≠ 0) :
    rawPureEigenvalue
      (n2 := n2) (n3 := n3) (n4 := n4)
      (triangleBasisGenerator a b u v i)
      =
    (3 : ℝ) / 4 := by
  simpa [triangleBasisGenerator] using
    rawPureEigenvalue_generator_eq_threeQuarters
      (m := 3) (q := triangleHead a b) (u := u) (v := v) hcoord hhead

theorem rawPureEigenvalue_triangleBasisSelected_eq_threeQuarters_of_card_eq_one
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (S : Finset (Fin 3))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i))
    (hS : S.card = 1) :
    rawPureEigenvalue
      (n2 := n2) (n3 := n3) (n4 := n4)
      (selectedCodeword (triangleHead a b) u v S)
      =
    (3 : ℝ) / 4 := by
  rcases Finset.card_eq_one.mp hS with ⟨i, rfl⟩
  have hhead : triangleHead a b i ≠ 0 :=
    triangleHead_ne_zero (a := a) (b := b) ha hb hab i
  rw [selectedCodeword_singleton]
  exact rawPureEigenvalue_triangleBasisGenerator_eq_threeQuarters
    (a := a) (b := b) (u := u) (v := v) hcoord (i := i) hhead

theorem rawPureEigenvalue_triangleBasisSelected_le_nineSixteenths_of_one_lt_card
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (S : Finset (Fin 3))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hS : 1 < S.card) :
    rawPureEigenvalue
      (n2 := n2) (n3 := n3) (n4 := n4)
      (selectedCodeword (triangleHead a b) u v S)
      ≤
    (9 : ℝ) / 16 := by
  rcases Finset.one_lt_card_iff.mp hS with ⟨i, j, hi, hj, hij⟩
  have hheadi : triangleHead a b i ≠ 0 :=
    triangleHead_ne_zero (a := a) (b := b) ha hb hab i
  have hheadj : triangleHead a b j ≠ 0 :=
    triangleHead_ne_zero (a := a) (b := b) ha hb hab j
  have hheadij : triangleHead a b i ≠ triangleHead a b j := by
    exact fun h => hij ((triangleHead_injective (a := a) (b := b) ha hb hab) h)
  have hcoord : Function.Injective fun k : Fin 3 => (u k, v k) := by
    intro x y hxy
    exact hu (by simpa using congrArg Prod.fst hxy)
  simpa using
    rawPureEigenvalue_selectedCodeword_le_nineSixteenths_of_two_active
      (m := 3) (q := triangleHead a b) (u := u) (v := v) (S := S)
      hu hv hi hj hij hheadi hheadj hheadij

theorem rawPureEigenvalue_triangleBasisSelected_dichotomy_of_nonempty
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (S : Finset (Fin 3))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hS : S.Nonempty) :
    (S.card = 1
      ∧ rawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          (selectedCodeword (triangleHead a b) u v S)
          =
        (3 : ℝ) / 4)
    ∨
    (1 < S.card
      ∧ rawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          (selectedCodeword (triangleHead a b) u v S)
          ≤
        (9 : ℝ) / 16) := by
  have hcoord : Function.Injective fun i : Fin 3 => (u i, v i) := by
    intro x y hxy
    exact hu (by simpa using congrArg Prod.fst hxy)
  have hcardpos : 0 < S.card := Finset.card_pos.mpr hS
  have hcardge : 1 ≤ S.card := Nat.succ_le_of_lt hcardpos
  rcases Nat.eq_or_lt_of_le hcardge with hone | hmany
  · left
    exact ⟨hone.symm,
      rawPureEigenvalue_triangleBasisSelected_eq_threeQuarters_of_card_eq_one
        (a := a) (b := b) (u := u) (v := v) (S := S)
        ha hb hab hcoord hone.symm⟩
  · right
    exact ⟨hmany,
      rawPureEigenvalue_triangleBasisSelected_le_nineSixteenths_of_one_lt_card
        (a := a) (b := b) (u := u) (v := v) (S := S)
        ha hb hab hu hv hmany⟩

theorem inter_sliceKer_eq_triangleBasisLine_of_not_both_zero
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2])
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i))
    (hgood :
      ¬ (tensorPairingDims [n2] a p = 0 ∧ tensorPairingDims [n2] b p = 0)) :
    triangleBasisSpan a b u v ⊓ coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p =
      Submodule.span F2
        ({triangleBasisGenerator a b u v (triangleKilledIndex a b p)} :
          Set (Tensor [n2, n3, n4])) := by
  rw [triangleBasisGenerator_eq_separatedGenerator]
  simpa [triangleBasisSpan, triangleBasisTail, triangleBasisGenerator] using
    inter_sliceKer_eq_triangleLine_of_not_both_zero
      (a := a) (b := b) (t := triangleBasisTail u v) (p := p)
      (triangleBasisTail_linearIndependent (u := u) (v := v) hcoord) hgood

theorem finrank_inter_sliceKer_triangleBasis_eq_one_of_not_both_zero
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i))
    (hgood :
      ¬ (tensorPairingDims [n2] a p = 0 ∧ tensorPairingDims [n2] b p = 0)) :
    Module.finrank F2
      ↥(triangleBasisSpan a b u v ⊓
        coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) = 1 := by
  change Module.finrank F2 ↥(triangleSpan a b (triangleBasisTail u v) ⊓
    coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) = 1
  exact finrank_inter_sliceKer_triangle_eq_one_of_not_both_zero
    (a := a) (b := b) (t := triangleBasisTail u v) (p := p)
    ha hb hab
    (triangleBasisTail_linearIndependent (u := u) (v := v) hcoord)
    hgood

end TriangleBasisCodebook

end

end UniqueGames.ConstantRegime
