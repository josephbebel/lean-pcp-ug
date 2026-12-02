import Invariance.FKMW.Influence.Coeff.Basic

/-!
# Swap coefficient differences for the last two coordinates

The sum of squared coefficient differences `(p_S - p_{S - {secondLast} + {last}})²` over the sets
`S` containing `secondLast m` but not `last m` equals the sum of squared coefficients of
`bcLastTwo m p` (`sum_coeff_diff_last_two_eq_sum_bcLastTwo_coeff_sq`).
-/

open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Boolean

open BigOperators

section CoeffDiffLastTwo

variable {m : ℕ} [DecidableEq (Fin (m + 2))]

/-- The sets `S ⊆ Fin (m + 2)` containing `secondLast m` but not `last m`. -/
private def coeffDiffLastTwoPred (m : ℕ) (S : Finset (Fin (m + 2))) : Prop :=
  secondLast m ∈ S ∧ last m ∉ S

private noncomputable instance coeffDiffLastTwoPredDecidablePred (m : ℕ) :
    DecidablePred (coeffDiffLastTwoPred m) := by
  intro S
  classical
  dsimp [coeffDiffLastTwoPred]
  infer_instance

private lemma sum_coeffDiffLastTwo_eq_filter
    (p : MultilinearPoly (m + 2)) :
    (∑ S : Finset (Fin (m + 2)),
        if coeffDiffLastTwoPred m S then
          (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2
        else 0) =
      Finset.sum (Finset.univ.filter (coeffDiffLastTwoPred m))
        (fun S =>
          (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2) := by
  simpa using
    (Finset.sum_filter
      (s := (Finset.univ : Finset (Finset (Fin (m + 2)))))
      (p := coeffDiffLastTwoPred m)
      (f := fun S =>
        (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2)).symm

private lemma sum_coeffDiffLastTwo_nested_if_eq_filter
    (p : MultilinearPoly (m + 2)) :
    (∑ S : Finset (Fin (m + 2)),
        if _h : secondLast m ∈ S then
          if last m ∉ S then
            (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2
            else 0
        else 0) =
      Finset.sum (Finset.univ.filter (coeffDiffLastTwoPred m))
        (fun S =>
          (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2) := by
  classical
  calc
      (∑ S : Finset (Fin (m + 2)),
        if h : secondLast m ∈ S then
          if last m ∉ S then
            (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2
          else 0
        else 0) =
      ∑ S : Finset (Fin (m + 2)),
        if coeffDiffLastTwoPred m S then
          (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2
        else 0 := by
          refine Finset.sum_congr rfl ?_
          intro S _
          by_cases h1 : secondLast m ∈ S
          · by_cases h2 : last m ∉ S
            · simp [coeffDiffLastTwoPred, h1, h2]
            · simp [coeffDiffLastTwoPred, h1, h2]
          · simp [coeffDiffLastTwoPred, h1]
    _ = Finset.sum (Finset.univ.filter (coeffDiffLastTwoPred m))
          (fun S =>
            (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2) :=
      sum_coeffDiffLastTwo_eq_filter (p := p)

private lemma sum_bcLastTwo_coeff_sq_eq_filter
    (p : MultilinearPoly (m + 2)) :
    (∑ T : Finset (Fin m), (bcLastTwo m p).coeff T ^ 2) =
      Finset.sum (Finset.univ.filter (coeffDiffLastTwoPred m))
        (fun S =>
          (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2) := by
  classical
  refine (Finset.sum_bij
    (s := (Finset.univ : Finset (Finset (Fin m))))
    (t := (Finset.univ.filter (coeffDiffLastTwoPred m)))
    (i := fun T _ => insert (secondLast m) (castSucc2Finset m T))
    (f := fun T => (bcLastTwo m p).coeff T ^ 2)
    (g := fun S =>
      (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2)) ?_ ?_ ?_ ?_
  · intro T _
    have hsecond : secondLast m ∈ insert (secondLast m) (castSucc2Finset m T) := by
      simp
    have hne : last m ≠ secondLast m := by
      simpa [eq_comm] using (secondLast_ne_last m)
    have hlast : last m ∉ insert (secondLast m) (castSucc2Finset m T) := by
      simp [last_not_mem_castSucc2Finset, hne]
    simp [coeffDiffLastTwoPred, hsecond, hlast]
  · intro T₁ _ T₂ _ hEq
    have hEq' :
        castSucc2Finset m T₁ = castSucc2Finset m T₂ := by
      have h := congrArg (fun S => S.erase (secondLast m)) hEq
      simpa [Finset.erase_insert, secondLast_not_mem_castSucc2Finset] using h
    ext i
    have hmem :
        castSucc2Emb m i ∈ castSucc2Finset m T₁ ↔
          castSucc2Emb m i ∈ castSucc2Finset m T₂ := by
      simp [hEq']
    exact
      (castSucc2Emb_mem_castSucc2Finset_iff m T₁ i).symm.trans
        (hmem.trans (castSucc2Emb_mem_castSucc2Finset_iff m T₂ i))
  · intro S hS
    have hpred : coeffDiffLastTwoPred m S := (Finset.mem_filter.mp hS).2
    let base : Finset (Fin (m + 2)) := S.erase (secondLast m)
    have hbase_sub : base ⊆ castSucc2Finset m (Finset.univ : Finset (Fin m)) := by
      intro x hx
      have hx_ne_second : x ≠ secondLast m := (Finset.mem_erase.mp hx).1
      have hx_mem : x ∈ S := (Finset.mem_erase.mp hx).2
      have hx_ne_last : x ≠ last m := by
        intro h
        subst h
        exact hpred.2 hx_mem
      exact (mem_castSucc2Finset_univ_iff (n := m) (x := x)).2 ⟨hx_ne_second, hx_ne_last⟩
    let T : Finset (Fin m) := dropCastSucc2 m base
    have hbase_eq : castSucc2Finset m T = base :=
      castSucc2Finset_dropCastSucc2_eq_of_subset (n := m)
        (T := (Finset.univ : Finset (Fin m))) (U := base) hbase_sub
    refine ⟨T, by simp, ?_⟩
    apply Finset.ext
    intro x
    have hsecond : secondLast m ∈ S := hpred.1
    calc
      x ∈ insert (secondLast m) (castSucc2Finset m T)
          ↔ x ∈ insert (secondLast m) base := by simp [hbase_eq]
      _ ↔ x ∈ S := by
            by_cases hx : x = secondLast m
            · subst hx
              simp [hsecond]
            · simp [base, Finset.mem_insert, hx]
  · intro T _
    have herase :
        (insert (secondLast m) (castSucc2Finset m T)).erase (secondLast m) =
          castSucc2Finset m T := by
      simp [secondLast_not_mem_castSucc2Finset]
    have hsq :
        (p.coeff (insert (secondLast m) (castSucc2Finset m T)) -
            p.coeff (insert (last m) (castSucc2Finset m T))) ^ 2 =
          (p.coeff (insert (last m) (castSucc2Finset m T)) -
            p.coeff (insert (secondLast m) (castSucc2Finset m T))) ^ 2 := by
      ring
    change
      (bcLastTwo m p).coeff T ^ 2 =
        (p.coeff (insert (secondLast m) (castSucc2Finset m T)) -
            p.coeff (insert (last m)
              ((insert (secondLast m) (castSucc2Finset m T)).erase (secondLast m)))) ^ 2
    rw [herase, hsq]
    simp [bcLastTwo_coeff]

/-- For a multilinear polynomial `p` in `m + 2` variables, the sum over sets `S` with
`secondLast m ∈ S` and `last m ∉ S` of `(p_S - p_{S - {secondLast m} + {last m}})²` equals
`∑_T (bcLastTwo m p).coeff T ^ 2`. -/
lemma sum_coeff_diff_last_two_eq_sum_bcLastTwo_coeff_sq
    (p : MultilinearPoly (m + 2)) :
    (∑ S : Finset (Fin (m + 2)),
        if _h : secondLast m ∈ S then
          if last m ∉ S then
            (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2
          else 0
        else 0) =
      ∑ T : Finset (Fin m), (bcLastTwo m p).coeff T ^ 2 := by
  calc
    (∑ S : Finset (Fin (m + 2)),
        if _h : secondLast m ∈ S then
          if last m ∉ S then
            (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2
          else 0
        else 0) =
      Finset.sum (Finset.univ.filter (coeffDiffLastTwoPred m))
        (fun S =>
          (p.coeff S - p.coeff (insert (last m) (S.erase (secondLast m)))) ^ 2) :=
      sum_coeffDiffLastTwo_nested_if_eq_filter (m := m) (p := p)
  _ = ∑ T : Finset (Fin m), (bcLastTwo m p).coeff T ^ 2 := by
      symm
      exact sum_bcLastTwo_coeff_sq_eq_filter (m := m) (p := p)

end CoeffDiffLastTwo

end Invariance.FKMW
