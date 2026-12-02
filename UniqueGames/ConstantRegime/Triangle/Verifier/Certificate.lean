import UniqueGames.ConstantRegime.Triangle.Spectral
import Mathlib.Data.Fintype.Card

/-!
# UniqueGames.ConstantRegime.Triangle.Verifier.Certificate

Concrete inner-verifier package for the explicit triangle codebook.

This file defines and constructs:

* a concrete good-prefix predicate for the triangle head family;
* an explicit local certificate consisting of
  - a singled-out label,
  - the exact line cut out by the slice kernel,
  - the `finrank = 1` and cardinality `= 2` consequences,
  - the raw pure eigenvalue `= 3 / 4`,
  - and a singleton-support selected-codeword witness.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

section TriangleInnerVerifier

variable {n2 n3 n4 : ℕ}

/-- The concrete good-prefix predicate for the triangle codebook: the prefix does not annihilate
both head vectors `a` and `b`. -/
def triangleGoodPrefix (a b : Tensor [n2]) : Set (Tensor [n2]) :=
  {p | ¬ (tensorPairingDims [n2] a p = 0 ∧ tensorPairingDims [n2] b p = 0)}

/-- Concrete local inner-verifier data for one good prefix of the triangle codebook. -/
structure TriangleInnerVerifierCertificate
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2]) where
  idx : Fin 3
  line_eq :
    triangleBasisSpan a b u v ⊓
        coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
      =
    Submodule.span F2 ({triangleBasisGenerator a b u v idx} :
      Set (Tensor [n2, n3, n4]))
  generator_ne_zero :
    triangleBasisGenerator a b u v idx ≠ 0
  finrank_eq_one :
    Module.finrank F2
      ↥(triangleBasisSpan a b u v ⊓
        coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) = 1
  card_eq_two :
    Nat.card
      ↥(triangleBasisSpan a b u v ⊓
        coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) = 2
  rawPure_eq_threeQuarters :
    rawPureEigenvalue
        (n2 := n2) (n3 := n3) (n4 := n4)
        (triangleBasisGenerator a b u v idx)
      =
    (3 : ℝ) / 4
  singletonSupport :
    ∃ S : Finset (Fin 3),
      S.card = 1 ∧
      triangleBasisSpan a b u v ⊓
          coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
        =
      Submodule.span F2
        ((S.image (triangleBasisGenerator a b u v) :
          Finset (Tensor [n2, n3, n4])) : Set (Tensor [n2, n3, n4]))
      ∧
      rawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          (selectedCodeword (triangleHead a b) u v S)
        =
      (3 : ℝ) / 4

theorem triangleKilledIndex_line_eq_of_goodPrefix
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2])
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i))
    (hgood : p ∈ triangleGoodPrefix a b) :
    triangleBasisSpan a b u v ⊓
        coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
      =
    Submodule.span F2
      ({triangleBasisGenerator a b u v (triangleKilledIndex a b p)} :
        Set (Tensor [n2, n3, n4])) := by
  simpa [triangleGoodPrefix] using
    inter_sliceKer_eq_triangleBasisLine_of_not_both_zero
      (a := a) (b := b) (u := u) (v := v) (p := p) hcoord hgood

theorem triangleKilledIndex_rawPure_eq_threeQuarters_of_goodPrefix
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i)) :
    rawPureEigenvalue
        (n2 := n2) (n3 := n3) (n4 := n4)
        (triangleBasisGenerator a b u v (triangleKilledIndex a b p))
      =
    (3 : ℝ) / 4 := by
  let i : Fin 3 := triangleKilledIndex a b p
  have hhead : triangleHead a b i ≠ 0 :=
    triangleHead_ne_zero (a := a) (b := b) ha hb hab i
  simpa [i] using
    rawPureEigenvalue_triangleBasisGenerator_eq_threeQuarters
      (a := a) (b := b) (u := u) (v := v) hcoord (i := i) hhead

theorem triangleKilledIndex_ne_zero_of_goodPrefix
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    triangleBasisGenerator a b u v (triangleKilledIndex a b p) ≠ 0 := by
  let i : Fin 3 := triangleKilledIndex a b p
  have hhead : triangleHead a b i ≠ 0 :=
    triangleHead_ne_zero (a := a) (b := b) ha hb hab i
  simpa [triangleBasisGenerator, i] using
    codeGenerator_ne_zero (q := triangleHead a b) (u := u) (v := v) hhead

def triangleInnerVerifierCertificate_of_goodPrefix
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i))
    (hgood : p ∈ triangleGoodPrefix a b) :
    TriangleInnerVerifierCertificate a b u v p := by
  refine
    { idx := triangleKilledIndex a b p
      line_eq := ?_
      generator_ne_zero := ?_
      finrank_eq_one := ?_
      card_eq_two := ?_
      rawPure_eq_threeQuarters := ?_
      singletonSupport := ?_ }
  · exact triangleKilledIndex_line_eq_of_goodPrefix
      (a := a) (b := b) (u := u) (v := v) (p := p) hcoord hgood
  · exact triangleKilledIndex_ne_zero_of_goodPrefix
      (a := a) (b := b) (u := u) (v := v) (p := p) ha hb hab
  · simpa [triangleGoodPrefix] using
      finrank_inter_sliceKer_triangleBasis_eq_one_of_not_both_zero
        (a := a) (b := b) (u := u) (v := v) (p := p)
        ha hb hab hcoord hgood
  · simpa [triangleGoodPrefix] using
      card_inter_sliceKer_triangleBasis_eq_two_of_goodPrefix
        (a := a) (b := b) (u := u) (v := v) (p := p)
        ha hb hab hcoord hgood
  · exact triangleKilledIndex_rawPure_eq_threeQuarters_of_goodPrefix
      (a := a) (b := b) (u := u) (v := v) (p := p)
      ha hb hab hcoord
  · simpa [triangleGoodPrefix] using
      exists_triangleBasisSingletonSupport_of_goodPrefix
        (a := a) (b := b) (u := u) (v := v) (p := p)
        ha hb hab hcoord hgood

end TriangleInnerVerifier

end

end UniqueGames.ConstantRegime
