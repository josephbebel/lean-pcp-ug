import Games.BVY.MultiRound
import Games.BVY.Fortified
import Games.BVY.Expander

/-!
# Basic parallel repetition at the substrategy level (BVY Theorem 3.3)

Reference: Bavarian, Vidick, Yuen (BVY), *Parallel repetition via fortification: analytic view and
the quantum case*, arXiv:1603.05349, Theorem 3.3 (basic parallel repetition) and the remark after
Proposition 4.1:

> Theorem 3.3 immediately follows from Proposition 4.1 by taking `t = 2` and considering the
> trivial concatenation `G'₁ = G₁`, `G'₂ = G₂`.

That is how it is derived here.  `idConcat` is the trivial concatenation: the index is drawn from
an arbitrary law and then ignored, the outer question is the inner question, and the outer answer
is the inner answer.  Its collapse map is the identity, so Proposition 4.1
(`Games.BVY.value_tensor_le`) specializes to

`val(G₁ ⊗ G₂) ≤ (v + ε)·val(G₁) + δ·|A₁|·|B₁|`

for a `(v, ε, δ)`-weakly-fortified `G₂`.

The combinatorial proof of repetition (via Claim 3.2 and rectangle control) is in
`Games.BVY.Repetition`; this file gives the direct analytic statement, with no case split on
rectangles.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

/-! ## Two small extensionality/marginal facts -/

/-- A substrategy is determined by its weights. -/
theorem substrategy_ext {X A : Type*} [Fintype X] [Fintype A] {f g : Substrategy X A}
    (h : f.w = g.w) : f = g := by
  cases f with
  | mk w hn hm =>
    cases g with
    | mk w' hn' hm' =>
      subst h
      rfl

/-- The probability of an event of the first coordinate under a product law. -/
theorem probNNReal_prod_fst {α β : Type*} [Fintype α] [Fintype β] (μ : FDist α) (ν : FDist β)
    (E : α → Prop) [DecidablePred E] :
    (μ.prod ν).probNNReal (fun z => E z.1) = μ.probNNReal E := by
  classical
  unfold FDist.probNNReal
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E a
  · rw [show (∑ b : β, if E (a, b).1 then (μ.prod ν).p (a, b) else 0) =
        ∑ b : β, μ.p a * ν.p b from
      Finset.sum_congr rfl fun b _ => by
        rw [ite_eq_left hE, FDist.prod_apply]]
    rw [← Finset.mul_sum, ν.mass_one, mul_one, ite_eq_left hE]
  · rw [show (∑ b : β, if E (a, b).1 then (μ.prod ν).p (a, b) else 0) = ∑ _b : β, (0 : NNReal) from
      Finset.sum_congr rfl fun b _ => by rw [ite_eq_right hE]]
    rw [Finset.sum_const, smul_zero, ite_eq_right hE]

/-! ## The trivial concatenation -/

section Trivial

variable {X Y A B R₁ R₂ : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R₁] [Fintype R₂]
variable [DecidableEq A] [DecidableEq B]

/-- **The trivial concatenation** `G' = G`: an index is drawn and then ignored, the outer question
is the inner question, and the outer answer is read out as itself. -/
def idConcat (r₁ : FDist R₁) (r₂ : FDist R₂) : ConcatData X Y A B R₁ R₂ X Y A B where
  ρ₁ := r₁
  ρ₂ := r₂
  leftQ := fun x _ => x
  rightQ := fun y _ => y
  readA := fun _ _ a => a
  readB := fun _ _ b => b

variable (r₁ : FDist R₁) (r₂ : FDist R₂)

omit [DecidableEq B] in
/-- The collapse map of the trivial concatenation is the identity. -/
theorem collapseW_idConcat (Φ : X → A → ℝ) :
    (idConcat (X := X) (Y := Y) (B := B) r₁ r₂).collapseW Φ = Φ := by
  funext x a
  unfold ConcatData.collapseW idConcat
  have hin : ∀ s : R₁, (∑ a' : A, if a' = a then Φ x a' else 0) = Φ x a := fun _ => by
    rw [Finset.sum_ite_eq' (Finset.univ : Finset A) a fun a' => Φ x a']
    simp
  rw [Finset.sum_congr rfl fun s _ => by rw [hin s]]
  rw [← Finset.sum_mul, sum_coe_p, one_mul]

omit [DecidableEq A] in
/-- The collapse map of the trivial concatenation is the identity, on Bob's side. -/
theorem collapseZ_idConcat (Ψ : Y → B → ℝ) :
    (idConcat (X := X) (Y := Y) (A := A) r₁ r₂).collapseZ Ψ = Ψ := by
  funext y b
  unfold ConcatData.collapseZ idConcat
  have hin : ∀ t : R₂, (∑ b' : B, if b' = b then Ψ y b' else 0) = Ψ y b := fun _ => by
    rw [Finset.sum_ite_eq' (Finset.univ : Finset B) b fun b' => Ψ y b']
    simp
  rw [Finset.sum_congr rfl fun t _ => by rw [hin t]]
  rw [← Finset.sum_mul, sum_coe_p, one_mul]

omit [DecidableEq B] in
theorem collapseSub_idConcat (f : Substrategy X A) :
    (idConcat (X := X) (Y := Y) (B := B) r₁ r₂).collapseSub f = f :=
  substrategy_ext (by
    rw [ConcatData.collapseSub_w, collapseW_idConcat])

omit [DecidableEq A] in
theorem collapseSub'_idConcat (g : Substrategy Y B) :
    (idConcat (X := X) (Y := Y) (A := A) r₁ r₂).collapseSub' g = g :=
  substrategy_ext (by
    rw [ConcatData.collapseSub'_w, collapseZ_idConcat])

/-- A substrategy pair scores in the trivially concatenated game what it scores in the game. -/
theorem valSubE_idConcat (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B) :
    valSubE ((idConcat r₁ r₂).game G) f g = valSub G f g := by
  rw [ConcatData.valSubE_game, collapseSub_idConcat, collapseSub'_idConcat]

theorem massSubE_idConcat (G : Game X Y A B) (f : Substrategy X A) (g : Substrategy Y B) :
    massSubE ((idConcat r₁ r₂).game G) f g = massSub G f g := by
  rw [ConcatData.massSubE_game, collapseSub_idConcat, collapseSub'_idConcat]

/-- **Fortification transfers to the trivial concatenation** — the two notions are the same
statement about the same object. -/
theorem isWeaklyFortifiedE_idConcat {G : Game X Y A B} {v ε δ : ℝ}
    (h : IsWeaklyFortified G v ε δ) :
    IsWeaklyFortifiedE ((idConcat r₁ r₂).game G) v ε δ := by
  intro f g
  rw [valSubE_idConcat, massSubE_idConcat]
  exact h f g

omit [DecidableEq A] [DecidableEq B] in
/-- The trivially concatenated game has the same win probabilities as the game. -/
theorem winProb_idConcat_game (G : Game X Y A B) (σ : Strategy X Y A B) :
    ((idConcat r₁ r₂).game G).winProb σ = G.winProb σ := by
  classical
  unfold EGame.winProb Game.winProb FDist.prob
  congr 1
  exact probNNReal_prod_fst G.q (r₁.prod r₂)
    (fun z => G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2))

omit [DecidableEq A] [DecidableEq B] in
/-- …hence the same value. -/
theorem value_idConcat_game [Nonempty A] [Nonempty B] (G : Game X Y A B) :
    ((idConcat r₁ r₂).game G).value = G.value := by
  refine le_antisymm ?_ ?_
  · refine EGame.value_le_of_forall_strategy _ fun σ => ?_
    rw [winProb_idConcat_game]
    exact Game.strategyValue_le_value G σ
  · refine Game.value_le_of_forall_strategy _ fun σ => ?_
    rw [← winProb_idConcat_game r₁ r₂ G σ]
    exact EGame.strategyValue_le_value _ σ

end Trivial

/-! ## Theorem 3.3 -/

section PR1

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]
variable [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq X₂] [DecidableEq Y₂]
variable [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]

omit [DecidableEq X₁] [DecidableEq Y₁] [DecidableEq X₂] [DecidableEq Y₂] [DecidableEq A₁]
  [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂] in
/-- The tensor of two trivial concatenations is the trivial concatenation of the tensor. -/
theorem idConcat_tensor (r₁ : FDist Unit) (r₂ : FDist Unit) :
    (idConcat (X := X₁) (Y := Y₁) (A := A₁) (B := B₁) r₁ r₂).tensor
        (idConcat (X := X₂) (Y := Y₂) (A := A₂) (B := B₂) r₁ r₂) =
      idConcat (X := X₁ × X₂) (Y := Y₁ × Y₂) (A := A₁ × A₂) (B := B₁ × B₂)
        (r₁.prod r₁) (r₂.prod r₂) := rfl

/-- **BVY Theorem 3.3 (basic parallel repetition).**

If `G₂` is `(v, ε, δ)`-weakly fortified against classical substrategies, with `0 ≤ δ` and
`0 ≤ v + ε`, then for *any* game `G₁`

`val(G₁ ⊗ G₂) ≤ (v + ε)·val(G₁) + δ·|A₁|·|B₁|`,

where `|A₁|·|B₁| = |Σ_{G₁}|` is `G₁`'s total answer alphabet.  This is Proposition 4.1 at the
trivial concatenation, as the paper's remark says; unlike the proof in `Games.BVY.Repetition` it
needs no case split on rectangles.

The factor `|Σ_{G₁}|` is why Theorem 3.3 is not directly useful: when `G₁` is itself a fortified
(concatenated) game its alphabet is exponentially large.  Theorem 3.4 removes this by paying only
the alphabet of the *inner* game. -/
theorem value_tensor_le_of_weaklyFortified
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {G₁ : Game X₁ Y₁ A₁ B₁} {G₂ : Game X₂ Y₂ A₂ B₂} {v ε δ : ℝ}
    (hδ : 0 ≤ δ) (hv : 0 ≤ v + ε) (hfort : IsWeaklyFortified G₂ v ε δ) :
    (G₁.tensor G₂).value ≤
      (v + ε) * G₁.value + δ * ((Fintype.card A₁ : ℝ) * (Fintype.card B₁ : ℝ)) := by
  classical
  set r : FDist Unit := FDist.pure () with hr
  have hkey := value_tensor_le (c₁ := idConcat (X := X₁) (Y := Y₁) (A := A₁) (B := B₁) r r)
    (c₂ := idConcat (X := X₂) (Y := Y₂) (A := A₂) (B := B₂) r r)
    (K := G₁) (G := G₂) hδ hv (isWeaklyFortifiedE_idConcat r r hfort)
  rw [idConcat_tensor, value_idConcat_game, value_idConcat_game] at hkey
  exact hkey

/-- **BVY Theorem 3.3 as the paper states it**: for an `(ε, δ)`-fortified `G₂` (that is, weakly
fortified at `v = val(G₂)`, which for classical substrategies is the same notion), with
`0 ≤ δ` and `0 ≤ ε`,

`val(G₁ ⊗ G₂) ≤ (val(G₂) + ε)·val(G₁) + δ·|Σ_{G₁}|`. -/
theorem value_tensor_le_of_stronglyFortified
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {G₁ : Game X₁ Y₁ A₁ B₁} {G₂ : Game X₂ Y₂ A₂ B₂} {ε δ : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hfort : IsStronglyFortified G₂ ε δ) :
    (G₁.tensor G₂).value ≤
      (G₂.value + ε) * G₁.value + δ * ((Fintype.card A₁ : ℝ) * (Fintype.card B₁ : ℝ)) :=
  value_tensor_le_of_weaklyFortified hδ
    (by have := Game.value_nonneg G₂; linarith) hfort

end PR1

end

end Games.BVY
