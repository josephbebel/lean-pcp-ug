import UniqueGames.ConstantRegime.FilteredDiagonal.General.Codebook
import UniqueGames.LongCode.Fourier
import Boolean.FiniteGroup.ZModPiOrthogonality
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.Characters

Character identities for the general filtered-diagonal verifier.

This file formalizes the character-theoretic part of Section 4 of
the filtered-diagonal route:

* the query-space character indexed by an answer frequency `α` and a tail frequency `y`;
* its transformation under the folding shift `a ⊗ u_0`;
* the diagonal sum `⟨y, u_0⟩`, which for codebook frequencies is exactly the coefficient sum.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

local instance instDecidableFilteredDiagIsDiagTupleCharacters
    {m r : ℕ} (z : FilteredDiagTuple m r) : Decidable (filteredDiagIsDiagTuple z) := by
  classical
  infer_instance

/-- Diagonal sum `⟨y, u_0⟩` in codebook coordinates. -/
def filteredDiagDiagSum
    {q m r : ℕ} [NeZero q] (y : FilteredDiagAmbient q m r) : ZMod q :=
  ∑ i : Fin m, y (filteredDiagDiagTuple (r := r) i)

/-- Flatten a query-space point into a function on `(tuple, answer-coordinate)`. -/
def filteredDiagFlattenQuery
    {q m r ℓ : ℕ} [NeZero q]
    (X : FilteredDiagQuerySpace q m r ℓ) :
    (FilteredDiagTuple m r × Fin ℓ) → ZMod q :=
  fun p => X p.1 p.2

/-- Coefficient function for the query-space character indexed by answer frequency `α` and tail
frequency `y`. -/
def filteredDiagQueryCharCoeff
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ) (y : FilteredDiagAmbient q m r) :
    (FilteredDiagTuple m r × Fin ℓ) → ZMod q :=
  fun p => y p.1 * α p.2

/-- The scalar-valued additive character on query space indexed by `(α, y)`. -/
def filteredDiagQueryChar
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ) (y : FilteredDiagAmbient q m r) :
    FilteredDiagQuerySpace q m r ℓ → ℂ :=
  fun X =>
    stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r × Fin ℓ)
      (filteredDiagQueryCharCoeff α y) (filteredDiagFlattenQuery X)

/-- The standard `ZMod q` additive character maps finite sums to finite products. -/
theorem zmodStdAddChar_sum_eq_prod
    {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (f : ι → ZMod q) :
    ZMod.stdAddChar (N := q) (∑ i, f i)
      =
    ∏ i, ZMod.stdAddChar (N := q) (f i) := by
  classical
  refine Finset.induction_on (s := (Finset.univ : Finset ι)) ?_ ?_
  · simp
  · intro i s hi hs
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, hs]

theorem filteredDiagDiagSum_codebookFreq
    {q m r : ℕ} [NeZero q]
    (c : Fin m → ZMod q) :
    filteredDiagDiagSum (q := q) (m := m) (r := r)
      (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
      =
    ∑ i : Fin m, c i := by
  unfold filteredDiagDiagSum
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp [filteredDiagCodebookFreq, filteredDiagIsDiagTuple_diagTuple, filteredDiagDiagTuple]

theorem filteredDiagQueryChar_shift
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ) (y : FilteredDiagAmbient q m r)
    (X : FilteredDiagQuerySpace q m r ℓ) (a : FilteredDiagAnswer q ℓ) :
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y
        (X + filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a)
      =
    stdLinearAddCharPi (q := q) (ι := Fin ℓ) (fun j => filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j) a
      *
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X := by
  classical
  unfold filteredDiagQueryChar filteredDiagFlattenQuery filteredDiagQueryCharCoeff
  rw [show
      (fun p : FilteredDiagTuple m r × Fin ℓ =>
        (X + filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a) p.1 p.2)
      =
      (fun p : FilteredDiagTuple m r × Fin ℓ => X p.1 p.2)
        + (fun p : FilteredDiagTuple m r × Fin ℓ =>
            filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a p.1 p.2) by
        funext p
        simp]
  rw [AddChar.map_add_eq_mul]
  nth_rewrite 1 [mul_comm]
  congr 1
  unfold stdLinearAddCharPi
  calc
    (∏ p : FilteredDiagTuple m r × Fin ℓ,
        ZMod.stdAddChar (N := q)
          ((y p.1 * α p.2) * filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a p.1 p.2))
        =
    ∏ z : FilteredDiagTuple m r,
      ∏ j : Fin ℓ,
        ZMod.stdAddChar (N := q)
          ((y z * α j) * filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a z j) := by
        simp [Fintype.prod_prod_type]
    _ =
    ∏ z : FilteredDiagTuple m r,
      ∏ j : Fin ℓ,
        ZMod.stdAddChar (N := q)
          ((if filteredDiagIsDiagTuple z then y z else 0) * (α j * a j)) := by
        refine Finset.prod_congr rfl ?_
        intro z hz
        refine Finset.prod_congr rfl ?_
        intro j hj
        by_cases hdiag : filteredDiagIsDiagTuple z
        · simp [filteredDiagShift, hdiag, mul_left_comm, mul_comm]
        · simp [filteredDiagShift, hdiag]
    _ =
    ∏ i : Fin m,
      ∏ j : Fin ℓ,
        ZMod.stdAddChar (N := q) ((y (filteredDiagDiagTuple (r := r) i) * α j) * a j) := by
        classical
        let f : FilteredDiagTuple m r → ℂ := fun z =>
          ∏ j : Fin ℓ,
            ZMod.stdAddChar (N := q)
              ((if filteredDiagIsDiagTuple z then y z else 0) * (α j * a j))
        have hdiag :
            ∀ z : FilteredDiagTuple m r,
              f z =
              if filteredDiagIsDiagTuple z then
                ∏ j : Fin ℓ,
                  ZMod.stdAddChar (N := q) ((y z * α j) * a j)
              else 1 := by
          intro z
          by_cases hz : filteredDiagIsDiagTuple z
          · simp [f, hz, mul_assoc]
          · simp [f, hz]
        have hprod :
            (∏ z : FilteredDiagTuple m r, f z)
              =
            ∏ i : Fin m, f (filteredDiagDiagTuple (r := r) i) := by
          have hoff :
              ∀ z : FilteredDiagTuple m r, ¬ filteredDiagIsDiagTuple z → f z = 1 := by
            intro z hz
            simp [hdiag z, hz]
          classical
          -- Split the full product into diagonal tuples and off-diagonal tuples.
          let S : Finset (FilteredDiagTuple m r) :=
            Finset.univ.image (filteredDiagDiagTuple (r := r))
          have hS :
              S = Finset.univ.filter filteredDiagIsDiagTuple := by
            ext z
            constructor
            · intro hz
              rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩
              simp [filteredDiagIsDiagTuple_diagTuple]
            · intro hz
              have hdiagz : filteredDiagIsDiagTuple z := by simpa using (Finset.mem_filter.mp hz).2
              refine Finset.mem_image.mpr ?_
              exact ⟨z 0, by simp, filteredDiagDiagTuple_eq_of_isDiag (r := r) hdiagz⟩
          have hnot :
              (∏ z ∈ Finset.univ with ¬ filteredDiagIsDiagTuple z, f z) = 1 := by
            refine Finset.prod_eq_one ?_
            intro z hz
            exact hoff z ((Finset.mem_filter.mp hz).2)
          have hinj : Function.Injective (filteredDiagDiagTuple (r := r) : Fin m → FilteredDiagTuple m r) := by
            intro i j hij
            exact congrArg (fun z => z 0) hij
          have hdiagProd :
              (∏ z ∈ Finset.univ with filteredDiagIsDiagTuple z, f z)
                =
              ∏ i : Fin m, f (filteredDiagDiagTuple (r := r) i) := by
            rw [← hS]
            rw [Finset.prod_image]
            intro i _ j _ hij
            exact hinj hij
          calc
            ∏ z : FilteredDiagTuple m r, f z
                =
              (∏ z ∈ Finset.univ with filteredDiagIsDiagTuple z, f z) *
                (∏ z ∈ Finset.univ with ¬ filteredDiagIsDiagTuple z, f z) := by
                  rw [(Finset.prod_filter_mul_prod_filter_not
                    (s := Finset.univ) (p := filteredDiagIsDiagTuple) (f := f)).symm]
            _ = ∏ i : Fin m, f (filteredDiagDiagTuple (r := r) i) := by
                  rw [hnot, mul_one, hdiagProd]
        rw [hprod]
        refine Finset.prod_congr rfl ?_
        intro i hi
        simp [hdiag, filteredDiagIsDiagTuple_diagTuple]
    _ =
    ∏ j : Fin ℓ,
      ZMod.stdAddChar (N := q) ((filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j) * a j) := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl ?_
        intro j hj
        rw [← zmodStdAddChar_sum_eq_prod
          (q := q) (f := fun i : Fin m =>
            y (filteredDiagDiagTuple (r := r) i) * α j * a j)]
        congr 1
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        simp [filteredDiagDiagSum]
    _ =
    stdLinearAddCharPi (q := q) (ι := Fin ℓ) (fun j => filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j) a := by
        simp [stdLinearAddCharPi]

theorem filteredDiagQueryChar_shift_of_diagSum_eq_one
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ) (y : FilteredDiagAmbient q m r)
    (hy : filteredDiagDiagSum (q := q) (m := m) (r := r) y = 1)
    (X : FilteredDiagQuerySpace q m r ℓ) (a : FilteredDiagAnswer q ℓ) :
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y
        (X + filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a)
      =
    stdLinearAddCharPi (q := q) (ι := Fin ℓ) α a
      *
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X := by
  rw [filteredDiagQueryChar_shift]
  congr 1
  simp [hy]

theorem filteredDiagCodebookFreq_diagSum_eq_coeffSum
    {q m r : ℕ} [NeZero q]
    (c : Fin m → ZMod q) :
    filteredDiagDiagSum (q := q) (m := m) (r := r)
      (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
      =
    ∑ i : Fin m, c i :=
  filteredDiagDiagSum_codebookFreq (q := q) (m := m) (r := r) c

end

end UniqueGames.ConstantRegime
