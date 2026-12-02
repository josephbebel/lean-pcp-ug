import Grassmann.HGraph.TupleAction
import Grassmann.Pseudorandom.Fourier.Support
import Grassmann.Pseudorandom.ThreeWise.MeanZero
import Grassmann.Pseudorandom.Zoom.Lemma314

/-!
# Fresh-row vanishing after an independent row change

Lemmas 4.5 and 5.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), use the same step after choosing a basis adapted to the rowspaces:
some factors depend only on base variables, while one factor has zero conditional average over a
fresh independent block. This file lifts the finite mean-zero lemmas through a linearly
independent family of ambient rows, for three-fold and four-fold correlations, and specializes
them to zoom levels via Lemma 3.14.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

/-- The equivalence between tuples indexed by `Base ⊕ Fresh` and pairs of tuples indexed by
`Base` and by `Fresh`. -/
def hVertexSumEquiv {Base : Type u} {Fresh : Type v} {V : Type w} :
    HVertex (Base ⊕ Fresh) V ≃ HVertex Base V × HVertex Fresh V where
  toFun x := (fun b => x (Sum.inl b), fun f => x (Sum.inr f))
  invFun p := Sum.elim p.1 p.2
  left_inv x := by
    funext s
    cases s <;> rfl
  right_inv p := by
    ext x <;> rfl

/--
Uniform averages over sum-indexed tuples are the corresponding nested averages
over the two coordinate blocks.
-/
theorem avg_sumIndex_eq_avg_avg {Base : Type u} {Fresh : Type v} {V : Type w}
    [Fintype Base] [DecidableEq Base] [Fintype Fresh] [DecidableEq Fresh] [Fintype V]
    [Zero V]
    (F : HVertex Base V → HVertex Fresh V → ℝ) :
    Probability.avg (fun x : HVertex (Base ⊕ Fresh) V =>
        F (fun b => x (Sum.inl b)) (fun f => x (Sum.inr f))) =
      Probability.avg (fun b : HVertex Base V =>
        Probability.avg (fun f : HVertex Fresh V => F b f)) := by
  classical
  have : Nonempty (HVertex Base V) := ⟨fun _ => 0⟩
  have : Nonempty (HVertex Fresh V) := ⟨fun _ => 0⟩
  calc
    Probability.avg (fun x : HVertex (Base ⊕ Fresh) V =>
        F (fun b => x (Sum.inl b)) (fun f => x (Sum.inr f)))
        = Probability.avg (fun p : HVertex Base V × HVertex Fresh V => F p.1 p.2) := by
          exact avg_comp_equiv hVertexSumEquiv (fun p => F p.1 p.2)
    _ = Probability.avg (fun b : HVertex Base V =>
        Probability.avg (fun f : HVertex Fresh V => F b f)) :=
          Probability.avg_prod_eq_avg_avg F

/--
The probability step of Lemma 4.5 after the adapted row-basis change: if the rows `T` are
linearly independent and `h w b` has zero average over the fresh block `w` for every `b`, then
the ambient average of `f₁ b · f₂ b · h w b` is zero.
-/
theorem triple_correlation_linearIndependent_rows_eq_zero
    {Base : Type u} {Fresh : Type v} {ι : Type w} {V : Type*}
    [Fintype Base] [DecidableEq Base] [Fintype Fresh] [DecidableEq Fresh]
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (T : Base ⊕ Fresh → ι → F2) (hT : LinearIndependent F2 T)
    (f₁ f₂ : HVertex Base V → ℝ) (h : HVertex Fresh V → HVertex Base V → ℝ)
    (hzero : ∀ b, Probability.avg (fun w : HVertex Fresh V => h w b) = 0) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex Fresh V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b * h w b) =
      0 := by
  let F : HVertex (Base ⊕ Fresh) V → ℝ := fun y =>
    let b : HVertex Base V := fun i => y (Sum.inl i)
    let w : HVertex Fresh V := fun j => y (Sum.inr j)
    f₁ b * f₂ b * h w b
  calc
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex Fresh V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b * h w b)
        = Probability.avg F := by
          exact FullRowRankMap.avg_linearIndependent_linearForms T hT F
    _ = Probability.avg (fun b : HVertex Base V =>
        Probability.avg (fun w : HVertex Fresh V => f₁ b * f₂ b * h w b)) := by
          exact avg_sumIndex_eq_avg_avg
            (fun b : HVertex Base V => fun w : HVertex Fresh V => f₁ b * f₂ b * h w b)
    _ = 0 := triple_correlation_eq_zero_of_fresh_conditional_avg_zero hzero

/--
TR18-006 Lemma 4.5 after the adapted row-basis change, in zoom-level form.

The first two factors depend only on the base rows, while the third factor is a
positive zoom level with a fresh block.  Lemma 3.14 supplies the conditional
zero average over the fresh block.
-/
theorem triple_correlation_linearIndependent_rows_zoomLevel_eq_zero
    {s t n : ℕ} {ι : Type w} {V : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Fin s ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin ((s + t) + n)) V → ℝ} (hF : BasisInvariant F)
    (f₁ f₂ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b * zoomLevel (s + t) n F (Fin.append b w)) =
      0 := by
  exact triple_correlation_linearIndependent_rows_eq_zero
    (Base := Fin s) (Fresh := Fin t) (T := T) hT f₁ f₂
    (fun w b => zoomLevel (s + t) n F (Fin.append b w))
    (fun b => avg_zoomLevel_append_eq_zero_of_pos hF b ht)

/--
The probability step of Lemma 5.1 after the adapted row-basis change: if the rows `T` are
linearly independent and `h w b` has zero average over the fresh block `w` for every `b`, then
the ambient average of `f₁ b · f₂ b · f₃ b · h w b` is zero.
-/
theorem four_correlation_linearIndependent_rows_eq_zero
    {Base : Type u} {Fresh : Type v} {ι : Type w} {V : Type*}
    [Fintype Base] [DecidableEq Base] [Fintype Fresh] [DecidableEq Fresh]
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (T : Base ⊕ Fresh → ι → F2) (hT : LinearIndependent F2 T)
    (f₁ f₂ f₃ : HVertex Base V → ℝ) (h : HVertex Fresh V → HVertex Base V → ℝ)
    (hzero : ∀ b, Probability.avg (fun w : HVertex Fresh V => h w b) = 0) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex Fresh V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b * f₃ b * h w b) =
      0 := by
  let F : HVertex (Base ⊕ Fresh) V → ℝ := fun y =>
    let b : HVertex Base V := fun i => y (Sum.inl i)
    let w : HVertex Fresh V := fun j => y (Sum.inr j)
    f₁ b * f₂ b * f₃ b * h w b
  calc
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex Base V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex Fresh V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b * f₃ b * h w b)
        = Probability.avg F := by
          exact FullRowRankMap.avg_linearIndependent_linearForms T hT F
    _ = Probability.avg (fun b : HVertex Base V =>
        Probability.avg (fun w : HVertex Fresh V => f₁ b * f₂ b * f₃ b * h w b)) := by
          exact avg_sumIndex_eq_avg_avg
            (fun b : HVertex Base V => fun w : HVertex Fresh V =>
              f₁ b * f₂ b * f₃ b * h w b)
    _ = 0 := four_correlation_eq_zero_of_fresh_conditional_avg_zero hzero

/--
TR18-006 Lemma 5.1 after the adapted row-basis change, in zoom-level form.

The first three factors depend only on the base rows, while the fourth factor
is a positive zoom level with a fresh block.  Lemma 3.14 supplies the
conditional zero average over the fresh block.
-/
theorem four_correlation_linearIndependent_rows_zoomLevel_eq_zero
    {s t n : ℕ} {ι : Type w} {V : Type*}
    [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t)
    (T : Fin s ⊕ Fin t → ι → F2) (hT : LinearIndependent F2 T)
    {F : HVertex (Fin ((s + t) + n)) V → ℝ} (hF : BasisInvariant F)
    (f₁ f₂ f₃ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        let b : HVertex (Fin s) V := fun i => frequencyCombination x (T (Sum.inl i))
        let w : HVertex (Fin t) V := fun j => frequencyCombination x (T (Sum.inr j))
        f₁ b * f₂ b * f₃ b * zoomLevel (s + t) n F (Fin.append b w)) =
      0 := by
  exact four_correlation_linearIndependent_rows_eq_zero
    (Base := Fin s) (Fresh := Fin t) (T := T) hT f₁ f₂ f₃
    (fun w b => zoomLevel (s + t) n F (Fin.append b w))
    (fun b => avg_zoomLevel_append_eq_zero_of_pos hF b ht)

end Grassmann.Pseudorandom
