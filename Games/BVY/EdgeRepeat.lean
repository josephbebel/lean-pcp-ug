import Games.BVY.PR2
import Games.Fortification.ParallelRepeatBridge
import Probability.FDist.Equiv

/-!
# The `Fin m`-indexed repetition of a hidden-edge game

`Games.BVY.value_tensorPowE_le` proves Theorem 3.4 of Bavarian–Vidick–Yuen, *Parallel repetition
via fortification: analytic view and the quantum case* (arXiv:1603.05349), for `tensorPowE`, the
`m`-fold product built by iterating `EGame.tensor` over the left-associated
`Games.Fortification.PowType`.  The natural statement of a repetition theorem indexes the `m`
rounds by `Fin m`.  This file identifies the two, as `Games.Fortification.parallelRepeat_eq` does
for `Game`, and restates the bound for the `Fin`-indexed repetition (`value_parallelRepeatE_le`).

`EIso` relates hidden-edge games by bijections of all five type parameters, including the question
and answer types, as is needed to compare `PowType Ω m` with `Fin m → Ω`; `Games.BVY.ESim`
relabels only the hidden edge.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

universe u

/-! ## Isomorphism of hidden-edge games -/

section EIso

variable {Ω₁ Ω₂ W₁ W₂ Z₁ Z₂ A₁ A₂ B₁ B₂ : Type*}
variable [Fintype Ω₁] [Fintype Ω₂] [Fintype W₁] [Fintype W₂] [Fintype Z₁] [Fintype Z₂]
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]

/-- **An isomorphism of hidden-edge games**: bijections of all five type parameters matching the
verifier's law, the two views and the constraint. -/
structure EIso (E₁ : EGame Ω₁ W₁ Z₁ A₁ B₁) (E₂ : EGame Ω₂ W₂ Z₂ A₂ B₂) where
  /-- The bijection of hidden edges. -/
  eΩ : Ω₁ ≃ Ω₂
  /-- The bijection of Alice's questions. -/
  eW : W₁ ≃ W₂
  /-- The bijection of Bob's questions. -/
  eZ : Z₁ ≃ Z₂
  /-- The bijection of Alice's answers. -/
  eA : A₁ ≃ A₂
  /-- The bijection of Bob's answers. -/
  eB : B₁ ≃ B₂
  /-- It preserves the verifier's law. -/
  hq : ∀ ω, ((E₂.q.p (eΩ ω) : NNReal) : ℝ) = ((E₁.q.p ω : NNReal) : ℝ)
  /-- It preserves Alice's view. -/
  hl : ∀ ω, E₂.left (eΩ ω) = eW (E₁.left ω)
  /-- It preserves Bob's view. -/
  hr : ∀ ω, E₂.right (eΩ ω) = eZ (E₁.right ω)
  /-- It preserves the constraint. -/
  hacc : ∀ ω a b, E₂.accept (eΩ ω) (eA a) (eB b) ↔ E₁.accept ω a b

namespace EIso

variable {E₁ : EGame Ω₁ W₁ Z₁ A₁ B₁} {E₂ : EGame Ω₂ W₂ Z₂ A₂ B₂}

/-- Transport a strategy of the second game back to the first. -/
def pull (s : EIso E₁ E₂) (σ : Strategy W₂ Z₂ A₂ B₂) : Strategy W₁ Z₁ A₁ B₁ :=
  (fun w => s.eA.symm (σ.1 (s.eW w)), fun z => s.eB.symm (σ.2 (s.eZ z)))

/-- Transport a strategy of the first game forward to the second. -/
def push (s : EIso E₁ E₂) (σ : Strategy W₁ Z₁ A₁ B₁) : Strategy W₂ Z₂ A₂ B₂ :=
  (fun w => s.eA (σ.1 (s.eW.symm w)), fun z => s.eB (σ.2 (s.eZ.symm z)))

theorem pull_push (s : EIso E₁ E₂) (σ : Strategy W₁ Z₁ A₁ B₁) : s.pull (s.push σ) = σ := by
  refine Prod.ext ?_ ?_ <;> funext x <;>
    simp [pull, push, Equiv.symm_apply_apply]

/-- Win probabilities match under the transport. -/
theorem winProb_pull (s : EIso E₁ E₂) (σ : Strategy W₂ Z₂ A₂ B₂) :
    E₁.winProb (s.pull σ) = E₂.winProb σ := by
  classical
  unfold EGame.winProb
  rw [FDist.prob_eq_sum, FDist.prob_eq_sum]
  refine Fintype.sum_equiv s.eΩ _ _ ?_
  intro ω
  have hiff : E₂.accept (s.eΩ ω) (σ.1 (E₂.left (s.eΩ ω))) (σ.2 (E₂.right (s.eΩ ω))) ↔
      E₁.accept ω ((s.pull σ).1 (E₁.left ω)) ((s.pull σ).2 (E₁.right ω)) := by
    have hA : s.eA ((s.pull σ).1 (E₁.left ω)) = σ.1 (E₂.left (s.eΩ ω)) := by
      rw [s.hl ω]
      simp [pull, Equiv.apply_symm_apply]
    have hB : s.eB ((s.pull σ).2 (E₁.right ω)) = σ.2 (E₂.right (s.eΩ ω)) := by
      rw [s.hr ω]
      simp [pull, Equiv.apply_symm_apply]
    rw [← hA, ← hB]
    exact s.hacc ω _ _
  by_cases h : E₁.accept ω ((s.pull σ).1 (E₁.left ω)) ((s.pull σ).2 (E₁.right ω))
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    exact (s.hq ω).symm
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mp hc))]

theorem winProb_push (s : EIso E₁ E₂) (σ : Strategy W₁ Z₁ A₁ B₁) :
    E₁.winProb σ = E₂.winProb (s.push σ) := by
  have h := s.winProb_pull (s.push σ)
  rwa [s.pull_push σ] at h

/-- **Values are invariant under isomorphism.** -/
theorem value_eq (s : EIso E₁ E₂) [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂] :
    E₁.value = E₂.value := by
  classical
  refine le_antisymm ?_ ?_
  · refine EGame.value_le_of_forall_strategy _ fun σ => ?_
    rw [s.winProb_push σ]
    exact EGame.strategyValue_le_value _ _
  · refine EGame.value_le_of_forall_strategy _ fun σ => ?_
    rw [← s.winProb_pull σ]
    exact EGame.strategyValue_le_value _ _

end EIso

end EIso

/-! ## The `Fin m`-indexed repetition -/

section Repeat

variable {Ω W Z A B : Type u}
variable [Fintype Ω] [Fintype W] [Fintype Z] [Fintype A] [Fintype B]

/-- **The `m`-fold repetition of a hidden-edge game, indexed by `Fin m`.**  Independent hidden
edges in every round; every round's constraint must hold. -/
def parallelRepeatE (E : EGame Ω W Z A B) (m : ℕ) :
    EGame (Fin m → Ω) (Fin m → W) (Fin m → Z) (Fin m → A) (Fin m → B) where
  q := FDist.iid E.q m
  left := fun ωs i => E.left (ωs i)
  right := fun ωs i => E.right (ωs i)
  accept := fun ωs as bs => ∀ i, E.accept (ωs i) (as i) (bs i)

/-- **The hidden-edge law of `tensorPowE` is the pushforward of the repeated law.** -/
theorem tensorPowE_q (E : EGame Ω W Z A B) :
    ∀ m : ℕ, (tensorPowE E m).q = (FDist.iid E.q m).map (powEquiv Ω m)
  | 0 => FDist.eq_of_subsingleton _ _
  | k + 1 => by
      classical
      have hiid : FDist.iid E.q (k + 1) =
          ((FDist.iid E.q k).prod E.q).map (fun z => FDist.finSnoc z.1 z.2) := rfl
      have hprod : ((FDist.iid E.q k).map (powEquiv Ω k)).prod E.q =
          ((FDist.iid E.q k).prod E.q).map (fun z => (powEquiv Ω k z.1, z.2)) := by
        have h := FDist.prod_map_pair (FDist.iid E.q k) E.q (powEquiv Ω k) (id : Ω → Ω)
        rw [FDist.map_id] at h
        exact h.symm
      show ((tensorPowE E k).q.prod E.q) = _
      rw [tensorPowE_q E k, hprod, hiid, FDist.map_map]
      congr 1
      funext z
      rw [powEquiv_succ_apply]
      have h1 : (fun i => FDist.finSnoc z.1 z.2 i.castSucc) = z.1 := by
        funext i
        rw [FDist.finSnoc_castSucc]
      have h2 : FDist.finSnoc z.1 z.2 (Fin.last k) = z.2 := FDist.finSnoc_last z.1 z.2
      rw [h1, h2]

theorem tensorPowE_left (E : EGame Ω W Z A B) :
    ∀ (m : ℕ) (ωs : Fin m → Ω),
      (tensorPowE E m).left (powEquiv Ω m ωs) = powEquiv W m (fun i => E.left (ωs i))
  | 0, _ => Subsingleton.elim _ _
  | k + 1, ωs => by
      show ((tensorPowE E k).left (powEquiv Ω k (fun i => ωs i.castSucc)),
        E.left (ωs (Fin.last k))) = _
      rw [tensorPowE_left E k (fun i => ωs i.castSucc), powEquiv_succ_apply]

theorem tensorPowE_right (E : EGame Ω W Z A B) :
    ∀ (m : ℕ) (ωs : Fin m → Ω),
      (tensorPowE E m).right (powEquiv Ω m ωs) = powEquiv Z m (fun i => E.right (ωs i))
  | 0, _ => Subsingleton.elim _ _
  | k + 1, ωs => by
      show ((tensorPowE E k).right (powEquiv Ω k (fun i => ωs i.castSucc)),
        E.right (ωs (Fin.last k))) = _
      rw [tensorPowE_right E k (fun i => ωs i.castSucc), powEquiv_succ_apply]

theorem tensorPowE_accept (E : EGame Ω W Z A B) :
    ∀ (m : ℕ) (ωs : Fin m → Ω) (as : Fin m → A) (bs : Fin m → B),
      (tensorPowE E m).accept (powEquiv Ω m ωs) (powEquiv A m as) (powEquiv B m bs) ↔
        ∀ i, E.accept (ωs i) (as i) (bs i)
  | 0, _, _, _ => by
      constructor
      · intro _ i
        exact i.elim0
      · intro _
        trivial
  | k + 1, ωs, as, bs => by
      show ((tensorPowE E k).accept _ _ _ ∧ E.accept _ _ _) ↔ _
      rw [Fin.forall_fin_succ' (P := fun i => E.accept (ωs i) (as i) (bs i))]
      exact and_congr
        (tensorPowE_accept E k (fun i => ωs i.castSucc) (fun i => as i.castSucc)
          (fun i => bs i.castSucc)) Iff.rfl

/-- **`E^m` is `tensorPowE E m` relabelled.** -/
def eisoParallelRepeat (E : EGame Ω W Z A B) (m : ℕ) :
    EIso (parallelRepeatE E m) (tensorPowE E m) where
  eΩ := powEquiv Ω m
  eW := powEquiv W m
  eZ := powEquiv Z m
  eA := powEquiv A m
  eB := powEquiv B m
  hq := by
    classical
    intro ωs
    rw [tensorPowE_q E m, FDist.map_equiv_apply, Equiv.symm_apply_apply]
    rfl
  hl := tensorPowE_left E m
  hr := tensorPowE_right E m
  hacc := fun ωs as bs => tensorPowE_accept E m ωs as bs

variable [Nonempty A] [Nonempty B]

/-- **The two repetitions have the same value.** -/
theorem value_parallelRepeatE (E : EGame Ω W Z A B) (m : ℕ) :
    (parallelRepeatE E m).value = (tensorPowE E m).value :=
  (eisoParallelRepeat E m).value_eq

end Repeat

/-! ## Theorem 3.4, `Fin`-indexed -/

section PR2Fin

variable {X Y A B S T W Z C D : Type u}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype S] [Fintype T] [Fintype W] [Fintype Z] [Fintype C] [Fintype D]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
variable [DecidableEq W] [DecidableEq Z] [DecidableEq C] [DecidableEq D]
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

/-- **Theorem 3.4 of [BVY], on the `Fin (m+1)`-indexed repetition.**

If `c.game G` is weakly `(ε, δ)`-fortified relative to `val(G)` and
`δ · m · (|A| · |B|)^m ≤ η`, then the `(m + 1)`-fold repetition of `c.game G` has value at most
`(val(G) + ε)^(m+1) + η`.  This is `Games.BVY.value_tensorPowE_le` with the rounds indexed by
`Fin (m + 1)` rather than left-associated; `value_parallelRepeatE` identifies the two. -/
theorem value_parallelRepeatE_le (c : ConcatData X Y A B S T W Z C D) (G : Game X Y A B)
    {ε δ η : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hfort : IsWeaklyFortifiedE (c.game G) G.value ε δ) (m : ℕ)
    (hη : δ * (m : ℝ) * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ^ m) ≤ η) :
    (parallelRepeatE (c.game G) (m + 1)).value ≤ (G.value + ε) ^ (m + 1) + η := by
  rw [value_parallelRepeatE (c.game G) (m + 1)]
  exact value_tensorPowE_le c G hδ hε hfort m hη

end PR2Fin

end

end Games.BVY
