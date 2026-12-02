import Probability.FDist.Iid
import Games.Projection.Basic

/-!
# Repeated-question coordinate marginals

The repeated game samples question pairs i.i.d. and then separates the two provers' question
tuples.  This file shows that each coordinate pair of the repeated question distribution, and
each prover's question in each coordinate, has the corresponding base distribution, and relates
the coordinates of `G^(n+1)` to those of `G^n`.
-/

namespace Games

noncomputable section

namespace ProjectionGame
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Every coordinate pair of the repeated question distribution has the base question-pair
distribution. -/
theorem parallelRepeat_q_map_pair
    (G : ProjectionGame X Y A B) {n : ℕ} (i : Fin n) :
    ((G.parallelRepeat n).q.map (fun qs => (qs.1 i, qs.2 i))) = G.q := by
  classical
  unfold parallelRepeat
  rw [FDist.map_map]
  have hfun :
      (fun q : Fin n → X × Y => ((qx q, qy q).1 i, (qx q, qy q).2 i)) =
        fun q => q i := by
    funext q
    rfl
  rw [hfun]
  exact FDist.iid_map_coord G.q i

/-- Alice's question in every coordinate has the base Alice marginal. -/
theorem parallelRepeat_q_map_alice
    (G : ProjectionGame X Y A B) {n : ℕ} (i : Fin n) :
    ((G.parallelRepeat n).q.map (fun qs => qs.1 i)) = G.q.map Prod.fst := by
  classical
  have hcomp :=
    FDist.map_map (G.parallelRepeat n).q (fun qs => (qs.1 i, qs.2 i)) Prod.fst
  rw [G.parallelRepeat_q_map_pair i] at hcomp
  simpa using hcomp.symm

/-- Bob's question in every coordinate has the base Bob marginal. -/
theorem parallelRepeat_q_map_bob
    (G : ProjectionGame X Y A B) {n : ℕ} (i : Fin n) :
    ((G.parallelRepeat n).q.map (fun qs => qs.2 i)) = G.q.map Prod.snd := by
  classical
  have hcomp :=
    FDist.map_map (G.parallelRepeat n).q (fun qs => (qs.1 i, qs.2 i)) Prod.snd
  rw [G.parallelRepeat_q_map_pair i] at hcomp
  simpa using hcomp.symm

/-- The final coordinate pair of `G^(n+1)` has the base question-pair distribution. -/
theorem parallelRepeat_q_map_last_pair
    (G : ProjectionGame X Y A B) (n : ℕ) :
    ((G.parallelRepeat (n + 1)).q.map
        (fun qs =>
          (qs.1 ⟨n, Nat.lt_succ_self n⟩, qs.2 ⟨n, Nat.lt_succ_self n⟩))) =
      G.q := by
  classical
  unfold parallelRepeat
  rw [FDist.map_map]
  have hfun :
      (fun q : Fin (n + 1) → X × Y =>
          ((qx q, qy q).1 ⟨n, Nat.lt_succ_self n⟩,
            (qx q, qy q).2 ⟨n, Nat.lt_succ_self n⟩)) =
        fun q => q ⟨n, Nat.lt_succ_self n⟩ := by
    funext q
    rfl
  rw [hfun]
  exact FDist.iid_succ_map_last G.q n

/-- Inherited coordinate pairs of `G^(n+1)` match the corresponding coordinate pairs of `G^n`. -/
theorem parallelRepeat_q_map_castSucc_pair
    (G : ProjectionGame X Y A B) (n : ℕ) (i : Fin n) :
    ((G.parallelRepeat (n + 1)).q.map
        (fun qs => (qs.1 i.castSucc, qs.2 i.castSucc))) =
      ((G.parallelRepeat n).q.map fun qs => (qs.1 i, qs.2 i)) := by
  classical
  unfold parallelRepeat
  rw [FDist.map_map, FDist.map_map]
  have hsucc :
      (fun q : Fin (n + 1) → X × Y => ((qx q, qy q).1 i.castSucc, (qx q, qy q).2 i.castSucc)) =
        fun q => q i.castSucc := by
    funext q
    rfl
  have hbase :
      (fun q : Fin n → X × Y => ((qx q, qy q).1 i, (qx q, qy q).2 i)) =
        fun q => q i := by
    funext q
    rfl
  rw [hsucc, hbase]
  exact FDist.iid_succ_map_castSucc G.q n i

end ProjectionGame

end

end Games
