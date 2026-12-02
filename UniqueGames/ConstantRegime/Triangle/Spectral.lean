import UniqueGames.ConstantRegime.Triangle.Codebook
import Mathlib.Data.Fintype.Card

/-!
# UniqueGames.ConstantRegime.Triangle.Spectral

Concrete triangle-codebook spectral package.

For the explicit triangle codebook, with distinct nonzero head vectors and injective coordinate
pairs, this file proves:

* every nondegenerate prefix cuts the local codebook span down to a single generator line;
* the corresponding generator frequency has raw pure eigenvalue exactly `3 / 4`;
* therefore the local intersection has finrank `1`.

These results concern the triangle codebook and do not assert the full filtered-operator theorem.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

section TriangleSpectralPackage

variable {n2 n3 n4 : ℕ}

theorem exists_triangleBasisLine_with_rawEigenvalue_threeQuarters_of_goodPrefix
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i))
    (hgood :
      ¬ (tensorPairingDims [n2] a p = 0 ∧ tensorPairingDims [n2] b p = 0)) :
    ∃ i : Fin 3,
      triangleBasisSpan a b u v ⊓
          coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
        =
      Submodule.span F2 ({triangleBasisGenerator a b u v i} :
        Set (Tensor [n2, n3, n4]))
      ∧
      rawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          (triangleBasisGenerator a b u v i)
        =
      (3 : ℝ) / 4 := by
  let i : Fin 3 := triangleKilledIndex a b p
  refine ⟨i, ?_, ?_⟩
  · simpa [i] using
      inter_sliceKer_eq_triangleBasisLine_of_not_both_zero
        (a := a) (b := b) (u := u) (v := v) (p := p) hcoord hgood
  · have hhead :
        triangleHead a b i ≠ 0 := by
      exact triangleHead_ne_zero (a := a) (b := b) ha hb hab i
    simpa [i] using
      rawPureEigenvalue_triangleBasisGenerator_eq_threeQuarters
        (a := a) (b := b) (u := u) (v := v) hcoord (i := i) hhead

theorem triangleBasis_local_spectral_package_of_goodPrefix
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i))
    (hgood :
      ¬ (tensorPairingDims [n2] a p = 0 ∧ tensorPairingDims [n2] b p = 0)) :
    ∃ i : Fin 3,
      triangleBasisSpan a b u v ⊓
          coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
        =
      Submodule.span F2 ({triangleBasisGenerator a b u v i} :
        Set (Tensor [n2, n3, n4]))
      ∧
      Module.finrank F2
          ↥(triangleBasisSpan a b u v ⊓
            coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) = 1
      ∧
      rawPureEigenvalue
          (n2 := n2) (n3 := n3) (n4 := n4)
          (triangleBasisGenerator a b u v i)
        =
      (3 : ℝ) / 4 := by
  rcases exists_triangleBasisLine_with_rawEigenvalue_threeQuarters_of_goodPrefix
      (a := a) (b := b) (u := u) (v := v) (p := p)
      ha hb hab hcoord hgood with ⟨i, hline, hraw⟩
  refine ⟨i, hline, ?_, hraw⟩
  simpa using
    finrank_inter_sliceKer_triangleBasis_eq_one_of_not_both_zero
      (a := a) (b := b) (u := u) (v := v) (p := p)
      ha hb hab hcoord hgood

theorem card_inter_sliceKer_triangleBasis_eq_two_of_goodPrefix
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i))
    (hgood :
      ¬ (tensorPairingDims [n2] a p = 0 ∧ tensorPairingDims [n2] b p = 0)) :
    Nat.card
      ↥(triangleBasisSpan a b u v ⊓
        coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) = 2 := by
  let U : Submodule F2 (Tensor [n2, n3, n4]) :=
    triangleBasisSpan a b u v ⊓
      coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
  have hfin :
      Module.finrank F2 ↥U = 1 := by
    exact
      finrank_inter_sliceKer_triangleBasis_eq_one_of_not_both_zero
        (a := a) (b := b) (u := u) (v := v) (p := p)
        ha hb hab hcoord hgood
  let : AddCommGroup ↥U := Submodule.addCommGroup U
  let : Module F2 ↥U := SubmoduleClass.module U
  let : Finite ↥U := by infer_instance
  let : Fintype ↥U := Fintype.ofFinite ↥U
  calc
    Nat.card
        ↥(triangleBasisSpan a b u v ⊓
          coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      = Nat.card ↥U := rfl
    _ = Nat.card F2 ^ Module.finrank F2 ↥U := by
      have hcard :
          Fintype.card ↥U = Fintype.card F2 ^ Module.finrank F2 ↥U := by
        exact
          @Module.card_eq_pow_finrank
            F2
            ↥U
            inferInstance
            (Submodule.addCommGroup U)
            (SubmoduleClass.module U)
            inferInstance
            inferInstance
      simpa [Nat.card_eq_fintype_card] using hcard
    _ = 2 := by simp [hfin, F2]

theorem exists_triangleBasisSingletonSupport_of_goodPrefix
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (p : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcoord : Function.Injective fun i : Fin 3 => (u i, v i))
    (hgood :
      ¬ (tensorPairingDims [n2] a p = 0 ∧ tensorPairingDims [n2] b p = 0)) :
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
      (3 : ℝ) / 4 := by
  rcases exists_triangleBasisLine_with_rawEigenvalue_threeQuarters_of_goodPrefix
      (a := a) (b := b) (u := u) (v := v) (p := p)
      ha hb hab hcoord hgood with ⟨i, hline, hraw⟩
  refine ⟨{i}, by simp, ?_, ?_⟩
  · simp at hline ⊢
    exact hline
  · simp [selectedCodeword_singleton, triangleBasisGenerator] at hraw ⊢
    exact hraw

end TriangleSpectralPackage

end

end UniqueGames.ConstantRegime
