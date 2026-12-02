import Invariance.FKMW.Influence.Coeff.Basic
import Slice.Harmonic.Dunkl.LastTwoCoeff

/-!
# Degree of the coefficient-difference polynomials

If `p` has pure degree `d + 1`, then `bcLastTwo m p` and `bcTwo p i j` have pure degree `d`.
-/

open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Boolean Slice

open BigOperators

section PureDegree

variable {m d : ℕ} [DecidableEq (Fin (m + 2))]

lemma hasPureDegree_bcLastTwo
    (p : MultilinearPoly (m + 2))
    (hp : MultilinearPoly.hasPureDegree p (d + 1)) :
    MultilinearPoly.hasPureDegree (bcLastTwo m p) d := by
  classical
  intro S hS
  have hcard_last :
      (insert (last m) (castSucc2Finset m S)).card = S.card + 1 := by
    simpa [card_castSucc2Finset] using
      (Finset.card_insert_of_notMem (last_not_mem_castSucc2Finset (n := m) (S := S)))
  have hcard_second :
      (insert (secondLast m) (castSucc2Finset m S)).card = S.card + 1 := by
    simpa [card_castSucc2Finset] using
      (Finset.card_insert_of_notMem (secondLast_not_mem_castSucc2Finset (n := m) (S := S)))
  have hne_succ : S.card + 1 ≠ d + 1 := by
    intro h
    have : S.card = d := Nat.add_right_cancel h
    exact hS this
  have hzero_last :
      p.coeff (insert (last m) (castSucc2Finset m S)) = 0 := by
    refine hp _ ?_
    intro h
    apply hne_succ
    simpa [hcard_last, Nat.succ_eq_add_one] using h
  have hzero_second :
      p.coeff (insert (secondLast m) (castSucc2Finset m S)) = 0 := by
    refine hp _ ?_
    intro h
    apply hne_succ
    simpa [hcard_second, Nat.succ_eq_add_one] using h
  simp [bcLastTwo_coeff, hzero_last, hzero_second]

lemma hasPureDegree_bcTwo
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2))
    (hp : MultilinearPoly.hasPureDegree p (d + 1)) :
    MultilinearPoly.hasPureDegree (bcTwo (p := p) i j) d := by
  classical
  have hp' :
      MultilinearPoly.hasPureDegree
        (MultilinearPoly.permute (permToLastTwo (m := m) i j) p) (d + 1) := by
    simpa using
      (MultilinearPoly.hasPureDegree_permute (n := m + 2) (d := d + 1)
        (σ := permToLastTwo (m := m) i j) (p := p) hp)
  simpa [bcTwo] using (hasPureDegree_bcLastTwo (m := m) (d := d)
    (p := MultilinearPoly.permute (permToLastTwo (m := m) i j) p) hp')

end PureDegree

end Invariance.FKMW
