import Probability.FDist.Information.PiRelativeEntropy

/-!
# Coordinate increments for the subset-conditioning argument

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, Lemma 8.5.

The increase in relative entropy (KL divergence) from revealing one more coordinate can only
decrease when the previously revealed coordinates are replaced by a function of them, provided
the reference law makes the new coordinate independent of the old ones. This is the information
inequality used in the induction over subsets that replaces the partition argument in the proof
of Lemma 8.5.
-/

open Probability

namespace UniqueGames.KhotMoshkovitz

/-- Data processing for KL increments. Let the reference law be the product `μ × κ`. Replacing the
first coordinate by `f` of it does not increase the increment
`D(ν ‖ μ × κ) - D(ν₁ ‖ μ)` obtained by revealing the second coordinate. -/
theorem relEnt_coarse_increment_le
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ν : FDist (A × B)) (μ : FDist A) (κ : FDist B) (f : A → C)
    (hac : ∀ z, ν.p z ≠ 0 → (μ.prod κ).p z ≠ 0) :
    FDist.relEnt (ν.map (fun z => (f z.1, z.2))) ((μ.map f).prod κ) -
        FDist.relEnt (ν.map (fun z => f z.1)) (μ.map f) ≤
      FDist.relEnt ν (μ.prod κ) - FDist.relEnt (ν.map Prod.fst) μ := by
  classical
  let g : A × B → C × B := fun z => (f z.1, z.2)
  have hbase : (μ.prod κ).map g = (μ.map f).prod κ := by
    have h := FDist.prod_map_pair μ κ f id
    simp only [FDist.map_id] at h
    exact h
  have hac' := FDist.map_ac ν (μ.prod κ) hac g
  rw [hbase] at hac'
  have hfull := FDist.relEnt_prod_chain_rule ν μ κ hac
  have hcoarse := FDist.relEnt_prod_chain_rule (ν.map g) (μ.map f) κ hac'
  have hmi := FDist.relEnt_map_le ν
    ((ν.map Prod.fst).prod (ν.map Prod.snd)) (FDist.prod_marginals_ac ν) g
  have hmarg :
      ((ν.map Prod.fst).prod (ν.map Prod.snd)).map g =
        ((ν.map g).map Prod.fst).prod ((ν.map g).map Prod.snd) := by
    have h := FDist.prod_map_pair (ν.map Prod.fst) (ν.map Prod.snd) f id
    simp only [FDist.map_map] at h ⊢
    exact h
  rw [hmarg] at hmi
  have hfst : (ν.map g).map Prod.fst = ν.map (fun z => f z.1) := by
    rw [FDist.map_map]
  have hsnd : (ν.map g).map Prod.snd = ν.map Prod.snd := by
    rw [FDist.map_map]
  rw [hfst, hsnd] at hcoarse hmi
  dsimp [g] at hmi hcoarse
  linarith

/-- For a product reference law `∏ κ i` on `Fin (n + 1) → α`, revealing the last coordinate after
the prefix has been replaced by `f` of it costs no more relative entropy than revealing it after
the full prefix. -/
theorem relEnt_last_increment_le
    {α C : Type*} [Fintype α] [DecidableEq α] [Fintype C] {n : ℕ}
    (κ : Fin (n + 1) → FDist α) (ν : FDist (Fin (n + 1) → α))
    (f : (Fin n → α) → C)
    (hac : ∀ x, ν.p x ≠ 0 → (FDist.pi κ).p x ≠ 0) :
    FDist.relEnt
        (ν.map (fun x => (f (fun i => x i.castSucc), x (Fin.last n))))
        (((FDist.pi (fun i : Fin n => κ i.castSucc)).map f).prod (κ (Fin.last n))) -
      FDist.relEnt (ν.map (fun x => f (fun i => x i.castSucc)))
        ((FDist.pi (fun i : Fin n => κ i.castSucc)).map f) ≤
      FDist.relEnt ν (FDist.pi κ) -
        FDist.relEnt (ν.map (fun x => fun i : Fin n => x i.castSucc))
          (FDist.pi (fun i : Fin n => κ i.castSucc)) := by
  classical
  let split : (Fin (n + 1) → α) → (Fin n → α) × α :=
    fun x => (fun i => x i.castSucc, x (Fin.last n))
  let join : (Fin n → α) × α → (Fin (n + 1) → α) :=
    fun z => FDist.finSnoc z.1 z.2
  have hinv (x : Fin (n + 1) → α) : join (split x) = x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [join, split, FDist.finSnoc]
    · simp [join, split]
  have hback (ρ : FDist (Fin (n + 1) → α)) : (ρ.map split).map join = ρ := by
    rw [FDist.map_map]
    have heq : (fun x => join (split x)) = id := funext hinv
    rw [heq, FDist.map_id]
  have hbase :
      (FDist.pi κ).map split =
        (FDist.pi (fun i : Fin n => κ i.castSucc)).prod (κ (Fin.last n)) :=
    FDist.piFin_succ_map_init_last κ
  have hforward := FDist.relEnt_map_le ν (FDist.pi κ) hac split
  have hac' := FDist.map_ac ν (FDist.pi κ) hac split
  have hreverse := FDist.relEnt_map_le (ν.map split) ((FDist.pi κ).map split) hac' join
  rw [hback, hback] at hreverse
  have hKL : FDist.relEnt (ν.map split) ((FDist.pi κ).map split) =
      FDist.relEnt ν (FDist.pi κ) := le_antisymm hforward hreverse
  rw [hbase] at hKL hac'
  have hstep := relEnt_coarse_increment_le (ν.map split)
    (FDist.pi (fun i : Fin n => κ i.castSucc)) (κ (Fin.last n)) f hac'
  rw [← hKL]
  simp only [FDist.map_map] at hstep
  exact hstep

end UniqueGames.KhotMoshkovitz
