import Mathlib.Algebra.BigOperators.Fin
import Probability.FDist.Prod

/-!
# Iid distribution lemmas

The iid distribution `FDist.iid μ n` is defined recursively by appending one fresh coordinate.
This file expresses that recursion as pushforward identities for the last coordinate, for the
inherited coordinates and for the split into initial segment and last coordinate, and derives
that every coordinate has law `μ` (`iid_map_coord`) and the product formula
`(iid μ n).p xs = ∏ i, μ.p (xs i)` (`iid_apply_pointwise`).
-/

namespace Probability

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α]

theorem iid_succ_map_last (μ : FDist α) (n : ℕ) :
    (iid μ (n + 1)).map (fun xs => xs ⟨n, Nat.lt_succ_self n⟩) = μ := by
  classical
  change
    (((iid μ n).prod μ).map (fun z => finSnoc z.1 z.2)).map
        (fun xs => xs ⟨n, Nat.lt_succ_self n⟩) = μ
  rw [map_map]
  have hfun :
      (fun z : (Fin n → α) × α => finSnoc z.1 z.2 ⟨n, Nat.lt_succ_self n⟩) =
        Prod.snd := by
    funext z
    simp
  rw [hfun, prod_map_snd]

theorem iid_succ_map_castSucc (μ : FDist α) (n : ℕ) (i : Fin n) :
    (iid μ (n + 1)).map (fun xs => xs i.castSucc) =
      (iid μ n).map fun xs => xs i := by
  classical
  change
    (((iid μ n).prod μ).map (fun z => finSnoc z.1 z.2)).map
        (fun xs => xs i.castSucc) =
      (iid μ n).map fun xs => xs i
  rw [map_map]
  have hfun :
      (fun z : (Fin n → α) × α => finSnoc z.1 z.2 i.castSucc) =
        fun z => z.1 i := by
    funext z
    simp
  rw [hfun]
  have hcomp :
      (((iid μ n).prod μ).map Prod.fst).map (fun xs => xs i) =
        ((iid μ n).prod μ).map (fun z => z.1 i) :=
    map_map ((iid μ n).prod μ) Prod.fst (fun xs => xs i)
  rw [← hcomp]
  simp

theorem iid_succ_map_init_last (μ : FDist α) (n : ℕ) :
    (iid μ (n + 1)).map
        (fun xs : Fin (n + 1) → α =>
          (fun i : Fin n => xs i.castSucc, xs ⟨n, Nat.lt_succ_self n⟩)) =
      (iid μ n).prod μ := by
  classical
  change
    (((iid μ n).prod μ).map (fun z => finSnoc z.1 z.2)).map
        (fun xs : Fin (n + 1) → α =>
          (fun i : Fin n => xs i.castSucc, xs ⟨n, Nat.lt_succ_self n⟩)) =
      (iid μ n).prod μ
  rw [map_map]
  have hfun :
      (fun z : (Fin n → α) × α =>
        (fun i : Fin n => finSnoc z.1 z.2 i.castSucc,
          finSnoc z.1 z.2 ⟨n, Nat.lt_succ_self n⟩)) = id := by
    funext z
    ext i
    · simp
    · simp
  rw [hfun]
  simp

theorem iid_map_coord (μ : FDist α) : {n : ℕ} → (i : Fin n) →
    (iid μ n).map (fun xs => xs i) = μ
  | 0, i => Fin.elim0 i
  | n + 1, i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact iid_succ_map_last μ n
      · calc
          (iid μ (n + 1)).map (fun xs => xs i.castSucc)
              = (iid μ n).map (fun xs => xs i) := iid_succ_map_castSucc μ n i
          _ = μ := iid_map_coord μ i

/-- Pointwise mass formula for the iid product distribution. -/
theorem iid_apply_pointwise (μ : FDist α) :
    ∀ {n : ℕ} (xs : Fin n → α), (iid μ n).p xs = ∏ i, μ.p (xs i)
  | 0, xs => by
      classical
      have hxs : xs = fun i => Fin.elim0 i := by
        funext i
        exact Fin.elim0 i
      subst hxs
      simp [iid]
  | n + 1, xs => by
      classical
      have hsplit := iid_succ_map_init_last μ n
      have hpoint := congrArg
        (fun ν : FDist ((Fin n → α) × α) =>
          ν.p ((fun i : Fin n => xs i.castSucc), xs (Fin.last n))) hsplit
      change
        ((iid μ (n + 1)).map
            (fun xs : Fin (n + 1) → α =>
              (fun i : Fin n => xs i.castSucc, xs ⟨n, Nat.lt_succ_self n⟩))).p
            ((fun i : Fin n => xs i.castSucc), xs (Fin.last n)) =
          ((iid μ n).prod μ).p ((fun i : Fin n => xs i.castSucc), xs (Fin.last n)) at hpoint
      rw [FDist.map_apply, FDist.prod_apply] at hpoint
      unfold FDist.probNNReal at hpoint
      have hfiber :
          (∑ a : Fin (n + 1) → α,
              (if ((fun i : Fin n => a i.castSucc), a ⟨n, Nat.lt_succ_self n⟩) =
                    ((fun i : Fin n => xs i.castSucc), xs (Fin.last n)) then
                  (iid μ (n + 1)).p a else 0)) = (iid μ (n + 1)).p xs := by
        rw [Finset.sum_eq_single xs]
        · simp [Fin.last]
        · intro ys _ hys
          have hneq :
              ((fun i : Fin n => ys i.castSucc), ys ⟨n, Nat.lt_succ_self n⟩) ≠
                ((fun i : Fin n => xs i.castSucc), xs (Fin.last n)) := by
            intro hp
            apply hys
            funext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simpa [Fin.last] using (Prod.ext_iff.mp hp).2
            · exact congrFun (Prod.ext_iff.mp hp).1 j
          simp [hneq]
        · intro hmem
          simp at hmem
      rw [hfiber] at hpoint
      rw [hpoint]
      rw [iid_apply_pointwise μ (fun i : Fin n => xs i.castSucc)]
      rw [Fin.prod_univ_castSucc]

end FDist

end

end Probability
