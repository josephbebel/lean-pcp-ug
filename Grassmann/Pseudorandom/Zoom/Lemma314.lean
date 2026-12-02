import Grassmann.Pseudorandom.Zoom.LevelMeanZero

/-!
# Lemma 3.14: zoom levels have mean zero over every free tail

Lemma 3.14 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006): for a basis-invariant `F`, fixing any prefix of the coordinates of the
zoom level `zoomLevel (s + t) n F` and averaging over the remaining `t > 0` coordinates gives `0`
(`avg_zoomLevel_append_eq_zero_of_pos`).

The zero-prefix case is the global mean-zero theorem `avg_zoomLevel_eq_zero_of_pos` of
`Zoom.Levels`. The general case is an induction on the number of fixed prefix coordinates. Its
step uses Lemma 3.8 (`Zoom.LevelMeanZero`), which writes the zoom level in terms of full-row-rank
maps whose row space contains or avoids the first basis vector; the avoiding maps are put in a
semi-diagonal normal form, after which their contribution vanishes by translating the tail.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/-- Recasting the rank coordinate of a `zoomLevel` along a length equality. -/
theorem zoomLevel_rankCast {r₁ r₂ n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (hr : r₁ = r₂) (F : HVertex (Fin (r₁ + n)) V → ℝ) (x : HVertex (Fin r₁) V) :
    zoomLevel r₂ n (recastTupleFunction (by rw [hr]) F) (finTupleCast hr x) =
      zoomLevel r₁ n F x := by
  cases hr
  rfl

/--
Casting an appended tuple with successor prefix length gives the native
`Fin.cons` view used by Lemma 3.8.
-/
theorem finTupleCast_append_succ_eq_cons_append {s t : ℕ} {V : Type u}
    (a : HVertex (Fin (s + 1)) V) (y : HVertex (Fin t) V) :
    finTupleCast (by omega : (s + 1) + t = (s + t) + 1) (Fin.append a y) =
      Fin.cons (a 0) (Fin.append (fun i : Fin s => a i.succ) y) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · change Fin.append a y (Fin.castAdd t (0 : Fin (s + 1))) = a 0
    simp
  · intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · have hidx :
        (Fin.cast (by omega : (s + t) + 1 = (s + 1) + t)
          (Fin.castAdd t i).succ : Fin ((s + 1) + t)) =
            Fin.castAdd t i.succ := by
          ext
          simp
      simp [finTupleCast, hidx]
    · have hidx :
        (Fin.cast (by omega : (s + t) + 1 = (s + 1) + t)
          (Fin.natAdd s j).succ : Fin ((s + 1) + t)) =
            Fin.natAdd (s + 1) j := by
          ext
          simp [Fin.natAdd]
          omega
      simp [finTupleCast, hidx]

/--
Tail-coordinate translations do not change a uniform tail average once the
prefix is fixed.  This is the averaging move used after the semi-diagonal
normal form in Lemma 3.14.
-/
theorem avg_append_tail_add_left {s t : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V]
    (a : HVertex (Fin s) V) (shift : HVertex (Fin t) V)
    (G : HVertex (Fin (s + t)) V → ℝ) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      G (Fin.append a (fun j => shift j + y j))) =
      Probability.avg (fun y : HVertex (Fin t) V => G (Fin.append a y)) := by
  exact avg_tuple_add_left shift (fun y : HVertex (Fin t) V => G (Fin.append a y))

/-- Finite-set sums commute with a finite uniform average. -/
theorem avg_finset_sum_comm {α β : Type*} [Fintype α]
    (s : Finset β) (f : α → β → ℝ) :
    Probability.avg (fun a : α => s.sum (fun b => f a b)) =
      s.sum (fun b => Probability.avg (fun a : α => f a b)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [Probability.avg]
  | insert b s hb ih =>
      calc
        Probability.avg (fun a : α => (insert b s).sum (fun c => f a c))
            = Probability.avg (fun a : α => f a b + s.sum (fun c => f a c)) := by
              apply Probability.avg_eq_of_const
              intro a
              rw [Finset.sum_insert hb]
        _ = Probability.avg (fun a : α => f a b) +
            Probability.avg (fun a : α => s.sum (fun c => f a c)) := by
              rw [Probability.avg_add]
        _ = Probability.avg (fun a : α => f a b) +
            s.sum (fun c => Probability.avg (fun a : α => f a c)) := by
              rw [ih]
        _ = (insert b s).sum (fun c => Probability.avg (fun a : α => f a c)) := by
              rw [Finset.sum_insert hb]

/--
Semi-diagonal avoid-first actions preserve the shape of a partially fixed
prefix average: the original fixed prefix is translated by the first coordinate,
and the random tail is translated coordinatewise.
-/
theorem avg_tupleLinearMapAction_semiDiagonalFullRowRankMap_cons_append
    {s t : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (D : Submodule F2 (Fin ((s + t) + 1) → F2))
    (hdim : Module.finrank F2 D = s + t) (hnot : firstBasisVector (s + t) ∉ D)
    (a0 : V) (a : HVertex (Fin s) V) (G : HVertex (Fin (s + t)) V → ℝ) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      G (tupleLinearMapAction
        ((semiDiagonalFullRowRankMap D hdim hnot) :
          (Fin (s + t) → F2) →ₗ[F2] (Fin ((s + t) + 1) → F2))
        (Fin.cons a0 (Fin.append a y)))) =
      Probability.avg (fun y : HVertex (Fin t) V =>
        G (Fin.append
          (fun i : Fin s =>
            (semiDiagonalRow D hdim hnot (Fin.castAdd t i) 0) • a0 + a i)
          y)) := by
  let fixedPrefix : HVertex (Fin s) V := fun i =>
    (semiDiagonalRow D hdim hnot (Fin.castAdd t i) 0) • a0 + a i
  let tailShift : HVertex (Fin t) V := fun j =>
    (semiDiagonalRow D hdim hnot (Fin.natAdd s j) 0) • a0
  have hpoint : ∀ y : HVertex (Fin t) V,
      tupleLinearMapAction
          ((semiDiagonalFullRowRankMap D hdim hnot) :
            (Fin (s + t) → F2) →ₗ[F2] (Fin ((s + t) + 1) → F2))
          (Fin.cons a0 (Fin.append a y)) =
        Fin.append fixedPrefix (fun j : Fin t => tailShift j + y j) := by
    intro y
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [tupleLinearMapAction_semiDiagonalFullRowRankMap_cons]
      simp [fixedPrefix]
    · rw [tupleLinearMapAction_semiDiagonalFullRowRankMap_cons]
      simp [tailShift]
  calc
    Probability.avg (fun y : HVertex (Fin t) V =>
      G (tupleLinearMapAction
        ((semiDiagonalFullRowRankMap D hdim hnot) :
          (Fin (s + t) → F2) →ₗ[F2] (Fin ((s + t) + 1) → F2))
        (Fin.cons a0 (Fin.append a y))))
        = Probability.avg (fun y : HVertex (Fin t) V =>
            G (Fin.append fixedPrefix (fun j : Fin t => tailShift j + y j))) := by
          apply Probability.avg_eq_of_const
          intro y
          rw [hpoint y]
    _ = Probability.avg (fun y : HVertex (Fin t) V => G (Fin.append fixedPrefix y)) := by
          exact avg_append_tail_add_left fixedPrefix tailShift G

/--
Avoid-first row spaces give zero contribution to the partially fixed prefix
average, assuming the Lemma 3.14 induction hypothesis for one fewer fixed
coordinate.
-/
theorem avg_zoomLevel_tupleLinearMapAction_cons_append_of_firstBasis_notMem
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((s + t) + n)) V → ℝ} (hF : BasisInvariant F)
    (A : FullRowRankMap (Fin (s + t)) (Fin ((s + t) + 1)))
    (hA : firstBasisVector (s + t) ∉ A.rowSpace)
    (a0 : V) (a : HVertex (Fin s) V)
    (hIH : ∀ a' : HVertex (Fin s) V,
      Probability.avg (fun y : HVertex (Fin t) V =>
        zoomLevel (s + t) n F (Fin.append a' y)) = 0) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      zoomLevel (s + t) n F
        (tupleLinearMapAction
          (A : (Fin (s + t) → F2) →ₗ[F2] (Fin ((s + t) + 1) → F2))
          (Fin.cons a0 (Fin.append a y)))) = 0 := by
  let G : HVertex (Fin (s + t)) V → ℝ := zoomLevel (s + t) n F
  have hG : BasisInvariant G := zoomLevel_basisInvariant hF
  let S : FullRowRankMap (Fin (s + t)) (Fin ((s + t) + 1)) :=
    semiDiagonalFullRowRankMap A.rowSpace
      (by simpa using FullRowRankMap.finrank_rowSpace A) hA
  have hreplace :
      Probability.avg (fun y : HVertex (Fin t) V =>
        G (tupleLinearMapAction
          (A : (Fin (s + t) → F2) →ₗ[F2] (Fin ((s + t) + 1) → F2))
          (Fin.cons a0 (Fin.append a y)))) =
        Probability.avg (fun y : HVertex (Fin t) V =>
          G (tupleLinearMapAction
            (S : (Fin (s + t) → F2) →ₗ[F2] (Fin ((s + t) + 1) → F2))
            (Fin.cons a0 (Fin.append a y)))) := by
    apply Probability.avg_eq_of_const
    intro y
    exact basisInvariant_tupleLinearMapAction_semiDiagonalReplacement hG A hA
      (Fin.cons a0 (Fin.append a y))
  rw [hreplace]
  have hsemi :=
    avg_tupleLinearMapAction_semiDiagonalFullRowRankMap_cons_append
      A.rowSpace (by simpa using FullRowRankMap.finrank_rowSpace A) hA a0 a G
  change
    Probability.avg (fun y : HVertex (Fin t) V =>
      G (tupleLinearMapAction
        ((semiDiagonalFullRowRankMap A.rowSpace
          (by simpa using FullRowRankMap.finrank_rowSpace A) hA) :
          (Fin (s + t) → F2) →ₗ[F2] (Fin ((s + t) + 1) → F2))
        (Fin.cons a0 (Fin.append a y)))) = 0
  rw [hsemi]
  exact hIH (fun i : Fin s =>
    (semiDiagonalRow A.rowSpace (by simpa using FullRowRankMap.finrank_rowSpace A) hA
      (Fin.castAdd t i) 0) • a0 + a i)

/--
Summed avoid-first form of the partially fixed prefix induction step.  Every
matrix in the avoiding family has zero average contribution.
-/
theorem avg_sum_zoomLevel_tupleLinearMapAction_cons_append_avoidingFirstBasis_eq_zero
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((s + t) + n)) V → ℝ} (hF : BasisInvariant F)
    (a0 : V) (a : HVertex (Fin s) V)
    (hIH : ∀ a' : HVertex (Fin s) V,
      Probability.avg (fun y : HVertex (Fin t) V =>
        zoomLevel (s + t) n F (Fin.append a' y)) = 0) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      (fullRowRankMapsAvoidingFirstBasisVector (s + t) (s + t)).sum fun A =>
        zoomLevel (s + t) n F
          (tupleLinearMapAction
            (A : (Fin (s + t) → F2) →ₗ[F2] (Fin ((s + t) + 1) → F2))
            (Fin.cons a0 (Fin.append a y)))) = 0 := by
  classical
  rw [avg_finset_sum_comm]
  apply Finset.sum_eq_zero
  intro A hA
  exact avg_zoomLevel_tupleLinearMapAction_cons_append_of_firstBasis_notMem
    hF A (mem_fullRowRankMapsAvoidingFirstBasisVector.mp hA) a0 a hIH

/-- Tail parameter in the final avoid-first lower raw summand from Lemma 3.8. -/
def finalAvoidingTail (r n : ℕ) : ℕ :=
  ((r + 1) + n) - (Fin.last r : ℕ)

/-- Recast of the ambient function in the final avoid-first lower raw summand. -/
def finalAvoidingRecastFunction {r n : ℕ} {V : Type u}
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) :
    HVertex (Fin (r + finalAvoidingTail r n)) V → ℝ :=
  recastTupleFunction (by
    unfold finalAvoidingTail
    simp [Fin.val_last]
    omega) F

/--
The final avoid-first lower raw summand has zero partially fixed prefix average,
assuming the previous-prefix induction hypothesis for its recast lower function.
-/
theorem avg_zoomLevelLowerRawAvoidingFirstBasis_last_cons_append_eq_zero
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (((s + t) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (a0 : V) (a : HVertex (Fin s) V)
    (hIH : ∀ a' : HVertex (Fin s) V,
      Probability.avg (fun y : HVertex (Fin t) V =>
        zoomLevel (s + t) (finalAvoidingTail (s + t) n)
          (finalAvoidingRecastFunction F) (Fin.append a' y)) = 0) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      zoomLevelLowerRawAvoidingFirstBasis F (Fin.last (s + t))
        (Fin.cons a0 (Fin.append a y))) = 0 := by
  let F' : HVertex (Fin ((s + t) + finalAvoidingTail (s + t) n)) V → ℝ :=
    finalAvoidingRecastFunction F
  have hF' : BasisInvariant F' := by
    unfold F' finalAvoidingRecastFunction
    exact recastTupleFunction_basisInvariant _ hF
  change Probability.avg (fun y : HVertex (Fin t) V =>
      (fullRowRankMapsAvoidingFirstBasisVector (s + t) (s + t)).sum fun A =>
        zoomLevel (s + t) (finalAvoidingTail (s + t) n) F'
          (tupleLinearMapAction
            (A : (Fin (s + t) → F2) →ₗ[F2] (Fin ((s + t) + 1) → F2))
            (Fin.cons a0 (Fin.append a y)))) = 0
  exact avg_sum_zoomLevel_tupleLinearMapAction_cons_append_avoidingFirstBasis_eq_zero
    hF' a0 a hIH

/--
Lemma 3.14 induction step in native `Fin.cons` form.  If the prefix-`s`
statement is available for all tails and ambient functions, then fixing one
more first coordinate also has zero tail average.
-/
theorem avg_zoomLevel_cons_append_eq_zero_of_prefixIH
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (((s + t) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (a0 : V) (a : HVertex (Fin s) V)
    (hIH : ∀ {m : ℕ} {G : HVertex (Fin ((s + t) + m)) V → ℝ},
      BasisInvariant G →
      ∀ a' : HVertex (Fin s) V,
        Probability.avg (fun y : HVertex (Fin t) V =>
          zoomLevel (s + t) m G (Fin.append a' y)) = 0) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      zoomLevel ((s + t) + 1) n F (Fin.cons a0 (Fin.append a y))) = 0 := by
  let c : ℝ := (beta (Fin.last (s + t)) (Fin.last (s + t)) : ℝ)⁻¹
  have hdecomp : ∀ y : HVertex (Fin t) V,
      zoomLevel ((s + t) + 1) n F (Fin.cons a0 (Fin.append a y)) =
        zoomLevel (s + t) n (consZoomRestriction F a0) (Fin.append a y) -
          c * zoomLevelLowerRawAvoidingFirstBasis F (Fin.last (s + t))
            (Fin.cons a0 (Fin.append a y)) := by
    intro y
    exact zoomLevel_succ_cons_eq_zoomLevel_consZoomRestriction_sub_finalAvoiding hF a0
      (Fin.append a y)
  calc
    Probability.avg (fun y : HVertex (Fin t) V =>
        zoomLevel ((s + t) + 1) n F (Fin.cons a0 (Fin.append a y)))
        = Probability.avg (fun y : HVertex (Fin t) V =>
            zoomLevel (s + t) n (consZoomRestriction F a0) (Fin.append a y) -
              c * zoomLevelLowerRawAvoidingFirstBasis F (Fin.last (s + t))
                (Fin.cons a0 (Fin.append a y))) := by
          apply Probability.avg_eq_of_const
          intro y
          rw [hdecomp y]
    _ = Probability.avg (fun y : HVertex (Fin t) V =>
          zoomLevel (s + t) n (consZoomRestriction F a0) (Fin.append a y)) -
        Probability.avg (fun y : HVertex (Fin t) V =>
          c * zoomLevelLowerRawAvoidingFirstBasis F (Fin.last (s + t))
            (Fin.cons a0 (Fin.append a y))) := by
          rw [Probability.avg_sub]
    _ = 0 := by
          rw [hIH (consZoomRestriction_basisInvariant hF a0) a]
          rw [Probability.avg_mul_left]
          rw [avg_zoomLevelLowerRawAvoidingFirstBasis_last_cons_append_eq_zero hF a0 a
            (fun a' => hIH (recastTupleFunction_basisInvariant _ hF) a')]
          ring

/-- Lemma 3.14 in the zero-prefix case is the global positive-level mean-zero theorem. -/
theorem avg_zoomLevel_append_zeroPrefix_eq_zero_of_pos {t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin ((0 + t) + n)) V → ℝ) (a : HVertex (Fin 0) V) (ht : 0 < t) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      zoomLevel (0 + t) n F (Fin.append a y)) = 0 := by
  have ht' : 0 < 0 + t := by
    simpa using ht
  let e : HVertex (Fin t) V ≃ HVertex (Fin (0 + t)) V :=
    finTupleCastEquiv (by omega : t = 0 + t)
  have he : ∀ y : HVertex (Fin t) V, e y = Fin.append a y := by
    intro y
    ext i
    refine Fin.addCases (fun i0 => Fin.elim0 i0) (fun j => ?_) i
    change finTupleCast (by omega : t = 0 + t) y (Fin.natAdd 0 j) =
      Fin.append a y (Fin.natAdd 0 j)
    rw [Fin.append_right]
    simp [finTupleCast]
  calc
    Probability.avg (fun y : HVertex (Fin t) V =>
        zoomLevel (0 + t) n F (Fin.append a y))
        = Probability.avg (fun y : HVertex (Fin t) V => zoomLevel (0 + t) n F (e y)) := by
          apply Probability.avg_eq_of_const
          intro y
          rw [he y]
    _ = Probability.avg (fun x : HVertex (Fin (0 + t)) V => zoomLevel (0 + t) n F x) := by
          exact avg_comp_equiv e (fun x : HVertex (Fin (0 + t)) V => zoomLevel (0 + t) n F x)
    _ = 0 := by
          exact avg_zoomLevel_eq_zero_of_pos F ht'

/--
TR18-006 Lemma 3.14, full prefix form.

For a basis-invariant `F`, a fixed prefix `a` of length `s` and a free tail of length `t > 0`,
the average over `y` of `zoomLevel (s + t) n F (Fin.append a y)` is `0`.

The proof is the paper's induction on the fixed-prefix length `s`; the induction step is
`avg_zoomLevel_cons_append_eq_zero_of_prefixIH`.
-/
theorem avg_zoomLevel_append_eq_zero_of_pos {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((s + t) + n)) V → ℝ} (hF : BasisInvariant F)
    (a : HVertex (Fin s) V) (ht : 0 < t) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      zoomLevel (s + t) n F (Fin.append a y)) = 0 := by
  revert t n F hF a
  induction s with
  | zero =>
      intro t n F hF a ht
      exact avg_zoomLevel_append_zeroPrefix_eq_zero_of_pos F a ht
  | succ s ih =>
      intro t n F hF a ht
      let aTail : HVertex (Fin s) V := fun i => a i.succ
      let hlevel : (s + 1) + t = (s + t) + 1 := by omega
      let F' : HVertex (Fin (((s + t) + 1) + n)) V → ℝ :=
        recastTupleFunction (by rw [hlevel]) F
      have hF' : BasisInvariant F' := by
        dsimp [F']
        exact recastTupleFunction_basisInvariant _ hF
      have hpoint : ∀ y : HVertex (Fin t) V,
          zoomLevel ((s + 1) + t) n F (Fin.append a y) =
            zoomLevel ((s + t) + 1) n F' (Fin.cons (a 0) (Fin.append aTail y)) := by
        intro y
        have hcast := zoomLevel_rankCast hlevel F (Fin.append a y)
        rw [finTupleCast_append_succ_eq_cons_append a y] at hcast
        exact hcast.symm
      calc
        Probability.avg (fun y : HVertex (Fin t) V =>
            zoomLevel ((s + 1) + t) n F (Fin.append a y))
            = Probability.avg (fun y : HVertex (Fin t) V =>
                zoomLevel ((s + t) + 1) n F' (Fin.cons (a 0) (Fin.append aTail y))) := by
              apply Probability.avg_eq_of_const
              intro y
              rw [hpoint y]
        _ = 0 := by
              exact avg_zoomLevel_cons_append_eq_zero_of_prefixIH hF' (a 0) aTail
                (fun {m} {G} hG a' => ih hG a' ht)

end Grassmann.Pseudorandom
