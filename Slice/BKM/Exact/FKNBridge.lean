import Slice.BKM.Exact.Basic
import Slice.FKN.MainTheorems
import Probability.Average.Fubini

/-!
# The BKM multislice as an FKN multislice

The BKM (Braverman–Khot–Minzer) balanced multislice `multislice n` uses colours in `ZMod 3`,
while the multislice `Slice.FKN.Multislice` of the FKN (Friedgut–Kalai–Naor) development uses
`Fin 3`. This file gives the equivalence `bkmVertexToFkn` between the two vertex sets, induced by
`ZMod.finEquiv 3`, and the resulting identity of uniform averages
(`avgOn_multislice_eq_avg_fkn`).
-/

namespace Slice.BKM.Exact

open UniqueGames UniqueGames.RichGames UniqueGames
open scoped BigOperators Classical

noncomputable section

/-- The balanced BKM vertex set is the three-colour FKN multislice with each colour used `2n`
times, after changing the colour alphabet along `ZMod.finEquiv 3`. -/
def bkmVertexToFkn (n : ℕ) :
    {x : LongCodePoint 3 (wordLen n) // x ∈ multislice n} ≃
      Slice.FKN.Multislice (wordLen n) 3 (fun _ : Fin 3 => 2 * n) :=
  { toFun := fun x => ⟨fun i => (ZMod.finEquiv 3).symm (x.1 i), by
      intro a
      have hx := (mem_multislice.mp x.2) ((ZMod.finEquiv 3) a)
      have hfilters :
          (Finset.univ.filter (fun j : Fin (wordLen n) =>
            (ZMod.finEquiv 3).symm (x.1 j) = a)) =
          (Finset.univ.filter (fun j : Fin (wordLen n) =>
            x.1 j = (ZMod.finEquiv 3) a)) := by
        apply Finset.filter_congr
        intro j hj
        constructor
        · intro h
          rw [← h]
          exact (ZMod.finEquiv 3).apply_symm_apply (x.1 j)
        · intro h
          rw [h]
          exact (ZMod.finEquiv 3).symm_apply_apply a
      rw [hfilters]
      exact hx⟩
    invFun := fun u => ⟨fun i => (ZMod.finEquiv 3) (u.1 i), by
      rw [mem_multislice]
      intro s
      have hu := u.2 ((ZMod.finEquiv 3).symm s)
      have hfilters :
          (Finset.univ.filter (fun j : Fin (wordLen n) =>
            (ZMod.finEquiv 3) (u.1 j) = s)) =
          (Finset.univ.filter (fun j : Fin (wordLen n) =>
            u.1 j = (ZMod.finEquiv 3).symm s)) := by
        apply Finset.filter_congr
        intro j hj
        constructor
        · intro h
          rw [← h]
          exact (ZMod.finEquiv 3).symm_apply_apply (u.1 j)
        · intro h
          rw [h]
          exact (ZMod.finEquiv 3).apply_symm_apply s
      change (Finset.univ.filter (fun j : Fin (wordLen n) =>
        (ZMod.finEquiv 3) (u.1 j) = s)).card = 2 * n
      rw [hfilters]
      simpa using hu⟩
    left_inv := by
      intro x
      rfl
    right_inv := by
      intro u
      rfl }

/-- The average of a function over the finite set `multislice n` equals the average of its
restriction over the subtype of `multislice n`. -/
lemma avgOn_multislice_eq_avg_vertex (n : ℕ)
    (f : LongCodePoint 3 (wordLen n) → ℝ) :
    Probability.avgOn (multislice n) f =
      Probability.avg (fun x : {x : LongCodePoint 3 (wordLen n) // x ∈ multislice n} => f x.1) := by
  have hcard :
      Fintype.card {x : LongCodePoint 3 (wordLen n) // x ∈ multislice n} =
        (multislice n).card := Fintype.card_coe _
  have hsum : (∑ x ∈ multislice n, f x) =
      ∑ x : {x : LongCodePoint 3 (wordLen n) // x ∈ multislice n}, f x.1 := by
    apply Finset.sum_subtype
    intro x
    rfl
  unfold Probability.avgOn Probability.avg
  rw [hcard, hsum]
  by_cases h : (multislice n).card = 0
  · simp [h]
  · simp [h]

/-- The average over `multislice n` equals the average over the FKN multislice, transported along
`bkmVertexToFkn`. -/
lemma avgOn_multislice_eq_avg_fkn (n : ℕ)
    (f : LongCodePoint 3 (wordLen n) → ℝ) :
    Probability.avgOn (multislice n) f =
      Probability.avg (fun u : Slice.FKN.Multislice (wordLen n) 3
          (fun _ : Fin 3 => 2 * n) => f ((bkmVertexToFkn n).symm u).1) := by
  rw [avgOn_multislice_eq_avg_vertex]
  have h := Probability.avg_equiv (bkmVertexToFkn n)
      (fun u : Slice.FKN.Multislice (wordLen n) 3
        (fun _ : Fin 3 => 2 * n) => f ((bkmVertexToFkn n).symm u).1)
  simpa using h

end
end Slice.BKM.Exact
