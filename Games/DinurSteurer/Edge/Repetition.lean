import Games.DinurSteurer.Edge.CorrelatedSampling
import Games.DinurSteurer.Repetition
import Probability.FDist.Iid

/-!
# Dinur–Steurer parallel repetition for hidden-edge games

This file proves the collision-value decay of Dinur–Steurer, *Analytical approach to parallel
repetition* (arXiv:1305.1979), for the `k`-fold parallel repetition of a hidden-edge game
(`EdgeGame`) with the projection property: `‖G^{⊗k}‖² ≤ φ(‖G‖²)^k`
(`iidRepeat_collisionValueSq_le_phi_pow`).  The repetition `iidRepeat` draws `k` independent
hidden edges, so parallel edges and rejection stay inside the conditional collision mass; the
proof identifies `iidRepeat G (n + 1)` with a tensor product and applies the tensor bound
`collisionValueSq_tensor_le_phi`.
-/

namespace Games.DinurSteurer

open scoped BigOperators

noncomputable section

namespace Edge
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The `k`-fold parallel repetition of a hidden-edge game: `k` independent edges from `G.q`,
questions and answers coordinatewise, accepted when every coordinate is accepted.  The edge law
need not be uniform. -/
def iidRepeat (G : EdgeGame X Y A B E) (k : ℕ) :
    EdgeGame (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) (Fin k → E) where
  q := FDist.iid G.q k
  left := fun r i => G.left (r i)
  right := fun r i => G.right (r i)
  accept := fun r as bs => ∀ i : Fin k, G.accept (r i) (as i) (bs i)

@[simp]
theorem iidRepeat_left_apply (G : EdgeGame X Y A B E) (k : ℕ)
    (r : Fin k → E) :
    (iidRepeat G k).left r = fun i => G.left (r i) :=
  rfl

@[simp]
theorem iidRepeat_right_apply (G : EdgeGame X Y A B E) (k : ℕ)
    (r : Fin k → E) :
    (iidRepeat G k).right r = fun i => G.right (r i) :=
  rfl

@[simp]
theorem iidRepeat_accept_iff (G : EdgeGame X Y A B E) (k : ℕ)
    (r : Fin k → E) (as : Fin k → A) (bs : Fin k → B) :
    (iidRepeat G k).accept r as bs ↔
      ∀ i : Fin k, G.accept (r i) (as i) (bs i) :=
  Iff.rfl

theorem iidRepeat_succ_q_eq_tensor_left
    [Nonempty E]
    (G : EdgeGame X Y A B E) (n : ℕ) :
    (iidRepeat G (n + 1)).q =
      ((G.tensor (iidRepeat G n)).q).map (dinurSteurer_finConsEquiv n E) := by
  let e := dinurSteurer_finConsEquiv n E
  change FDist.iid G.q (n + 1) =
    (G.q.prod (FDist.iid G.q n)).map e
  calc
    FDist.iid G.q (n + 1) =
        ((FDist.iid G.q (n + 1)).map e.symm).map e := by
          rw [FDist.map_map]
          have hid : (fun a => e (e.symm a)) = id := by
            funext a
            simp
          rw [hid, FDist.map_id]
    _ = (G.q.prod (FDist.iid G.q n)).map e := by
          rw [dinurSteurer_iid_succ_map_finCons]

theorem leftMarginal_equiv
    {X' Y' A' B' E' X Y A B E : Type*}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    (G' : EdgeGame X' Y' A' B' E')
    (G : EdgeGame X Y A B E)
    (eX : X' ≃ X) (eE : E' ≃ E)
    (hq : G'.q = G.q.map eE.symm)
    (hleft : ∀ e', G'.left e' = eX.symm (G.left (eE e'))) :
    G'.q.map G'.left = (G.q.map G.left).map eX.symm := by
  calc
    G'.q.map G'.left = (G.q.map eE.symm).map G'.left := by rw [hq]
    _ = G.q.map (fun e => G'.left (eE.symm e)) := by rw [FDist.map_map]
    _ = G.q.map (fun e => eX.symm (G.left e)) := by
      congr 1
      funext e
      rw [hleft]
      simp
    _ = (G.q.map G.left).map eX.symm := by
      rw [FDist.map_map]

/-- The weighted collision mass is invariant under an equivalence of hidden-edge games
(compatible equivalences of questions, answers and edges). -/

theorem collisionMass_equiv_weighted
    {X' Y' A' B' E' X Y A B E : Type*}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E'] [Nonempty E]
    (G' : EdgeGame X' Y' A' B' E')
    (G : EdgeGame X Y A B E)
    (eX : X' ≃ X) (eY : Y' ≃ Y) (eA : A' ≃ A) (eB : B' ≃ B) (eE : E' ≃ E)
    (hq : G'.q = G.q.map eE.symm)
    (hleft : ∀ e', G'.left e' = eX.symm (G.left (eE e')))
    (hright : ∀ e', G'.right e' = eY.symm (G.right (eE e')))
    (haccept : ∀ e' a' b',
      G'.accept e' a' b' ↔ G.accept (eE e') (eA a') (eB b')) :
    ∀ (x' : X') (a' : A') (b' : Y' → B'),
      ((G'.q.map G'.left).p x' : ℝ) * collisionMass G' b' x' a' =
        ((G.q.map G.left).p (eX x') : ℝ) *
          collisionMass G (fun y => eB (b' (eY.symm y))) (eX x') (eA a') := by
  classical
  let eXE : (X' × E') ≃ (X × E) := Equiv.prodCongr eX eE
  let μ' : FDist (X' × E') := G'.q.map (fun e' => (G'.left e', e'))
  let μ : FDist (X × E) := G.q.map (fun e => (G.left e, e))
  have hμ : μ' = μ.map eXE.symm := by
    calc
      μ' = (G.q.map eE.symm).map (fun e' => (G'.left e', e')) := by
        dsimp [μ']
        rw [hq]
      _ = G.q.map (fun e => (G'.left (eE.symm e), eE.symm e)) := by
        rw [FDist.map_map]
      _ = G.q.map (fun e => eXE.symm (G.left e, e)) := by
        congr 1
        funext e
        simp [eXE, hleft]
      _ = μ.map eXE.symm := by
        rw [FDist.map_map]
  have hμ'fst : μ'.map Prod.fst = G'.q.map G'.left := by
    dsimp [μ']
    rw [FDist.map_map]
  have hμfst : μ.map Prod.fst = G.q.map G.left := by
    dsimp [μ]
    rw [FDist.map_map]
  have hMargDist : G'.q.map G'.left = (G.q.map G.left).map eX.symm := by
    calc
      G'.q.map G'.left = μ'.map Prod.fst := hμ'fst.symm
      _ = (μ.map eXE.symm).map Prod.fst := by rw [hμ]
      _ = μ.map (fun z => (eXE.symm z).1) := by rw [FDist.map_map]
      _ = (G.q.map G.left).map eX.symm := by
        change
          (G.q.map (fun e => (G.left e, e))).map
              (fun z => (eXE.symm z).1) =
            (G.q.map G.left).map eX.symm
        rw [FDist.map_map]
        have hfun :
            (fun e : E => (eXE.symm (G.left e, e)).1) =
              (fun e : E => eX.symm (G.left e)) := by
          funext e
          rfl
        rw [hfun]
        exact (FDist.map_map G.q G.left eX.symm).symm
  have hweighted' (x' : X') (e' : E') :
      ((G'.q.map G'.left).p x' : ℝ) * ((μ'.condFst x').p e' : ℝ) =
        (μ'.p (x', e') : ℝ) := by
    rw [← hμ'fst]
    exact Games.DinurSteurer.Tensor.condFst_weighted_apply μ' x' e'
  have hweighted (x : X) (e : E) :
      ((G.q.map G.left).p x : ℝ) * ((μ.condFst x).p e : ℝ) =
        (μ.p (x, e) : ℝ) := by
    rw [← hμfst]
    exact Games.DinurSteurer.Tensor.condFst_weighted_apply μ x e
  have hpoint (x' : X') (e' : E') :
      μ'.p (x', e') = μ.p (eX x', eE e') := by
    rw [hμ, FDist.map_equiv_apply]
    rfl
  intro x' a' b'
  change
    ((G'.q.map G'.left).p x' : ℝ) *
        (μ'.condFst x').prob
          (fun e' => G'.accept e' a' (b' (G'.right e'))) =
      ((G.q.map G.left).p (eX x') : ℝ) *
        (μ.condFst (eX x')).prob
          (fun e => G.accept e (eA a')
            (eB (b' (eY.symm (G.right e)))))
  unfold FDist.prob FDist.probNNReal
  rw [NNReal.coe_sum, NNReal.coe_sum]
  let K : E → ℝ := fun e =>
    (μ.p (eX x', e) : ℝ) *
      (if G.accept e (eA a') (eB (b' (eY.symm (G.right e)))) then 1 else 0)
  calc
    ((G'.q.map G'.left).p x' : ℝ) *
        ∑ e', ↑(if G'.accept e' a' (b' (G'.right e')) then
          (μ'.condFst x').p e' else 0) =
      ∑ e',
        (((G'.q.map G'.left).p x' : ℝ) *
          ((μ'.condFst x').p e' : ℝ)) *
          (if G'.accept e' a' (b' (G'.right e')) then 1 else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e' _he'
            by_cases h : G'.accept e' a' (b' (G'.right e')) <;> simp [h]
    _ = ∑ e', (μ'.p (x', e') : ℝ) *
          (if G'.accept e' a' (b' (G'.right e')) then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro e' _he'
            rw [hweighted' x' e']
    _ = ∑ e : E, K e := by
            calc
              ∑ e' : E', (μ'.p (x', e') : ℝ) *
                    (if G'.accept e' a' (b' (G'.right e')) then 1 else 0) =
                  ∑ e' : E', K (eE e') := by
                    apply Finset.sum_congr rfl
                    intro e' _he'
                    simp [K, hpoint, hright, haccept]
              _ = ∑ e : E, K e := by
                    exact Equiv.sum_comp eE K
    _ = ∑ e : E, (μ.p (eX x', e) : ℝ) *
          (if G.accept e (eA a')
              (eB (b' (eY.symm (G.right e)))) then 1 else 0) := by
            rfl
    _ = ((G.q.map G.left).p (eX x') : ℝ) *
          ∑ e : E, ((μ.condFst (eX x')).p e : ℝ) *
            (if G.accept e (eA a')
                (eB (b' (eY.symm (G.right e)))) then 1 else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _he
            rw [← hweighted (eX x') e]
            ring
    _ = ((G.q.map G.left).p (eX x') : ℝ) *
          ∑ e, ↑(if G.accept e (eA a')
              (eB (b' (eY.symm (G.right e)))) then
            (μ.condFst (eX x')).p e else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _he
            by_cases h : G.accept e (eA a')
                (eB (b' (eY.symm (G.right e)))) <;> simp [h]

theorem collisionSquareFor_equiv
    {X' Y' A' B' E' X Y A B E : Type*}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E'] [Nonempty E]
    (G' : EdgeGame X' Y' A' B' E')
    (G : EdgeGame X Y A B E)
    (eX : X' ≃ X) (eY : Y' ≃ Y) (eA : A' ≃ A) (eB : B' ≃ B) (eE : E' ≃ E)
    (hq : G'.q = G.q.map eE.symm)
    (hleft : ∀ e', G'.left e' = eX.symm (G.left (eE e')))
    (hright : ∀ e', G'.right e' = eY.symm (G.right (eE e')))
    (haccept : ∀ e' a' b',
      G'.accept e' a' b' ↔ G.accept (eE e') (eA a') (eB b')) :
    ∀ b' : Y' → B',
      collisionSquareFor G' b' =
        collisionSquareFor G (fun y => eB (b' (eY.symm y))) := by
  classical
  have hMarg := leftMarginal_equiv G' G eX eE hq hleft
  have hMargPoint (x' : X') :
      (G'.q.map G'.left).p x' = (G.q.map G.left).p (eX x') := by
    have h := congrArg (fun ν : FDist X' => ν.p x') hMarg
    rw [FDist.map_equiv_apply] at h
    exact h
  have hsquare (x' : X') (a' : A') (b' : Y' → B') :
      ((G'.q.map G'.left).p x' : ℝ) * (collisionMass G' b' x' a') ^ 2 =
        ((G.q.map G.left).p (eX x') : ℝ) *
          (collisionMass G (fun y => eB (b' (eY.symm y)))
            (eX x') (eA a')) ^ 2 := by
    have hmass := collisionMass_equiv_weighted G' G eX eY eA eB eE
      hq hleft hright haccept x' a' b'
    by_cases hzero : (G'.q.map G'.left).p x' = 0
    · have hzeroR : ((G'.q.map G'.left).p x' : ℝ) = 0 := by
        exact_mod_cast hzero
      have hzeroR' : ((G.q.map G.left).p (eX x') : ℝ) = 0 := by
        rw [← hMargPoint x', hzeroR]
      rw [hzeroR, hzeroR']
      simp
    · have hzeroR : ((G'.q.map G'.left).p x' : ℝ) ≠ 0 := by
        exact_mod_cast hzero
      have hzeroR' : ((G.q.map G.left).p (eX x') : ℝ) ≠ 0 := by
        rw [← hMargPoint x']
        exact hzeroR
      have hmass' := hmass
      rw [← hMargPoint x'] at hmass'
      have hcmass : collisionMass G' b' x' a' =
          collisionMass G (fun y => eB (b' (eY.symm y)))
            (eX x') (eA a') := by
        apply mul_left_cancel₀ hzeroR
        exact hmass'
      rw [hcmass, hMargPoint]
  intro b'
  let oldb : Y → B := fun y => eB (b' (eY.symm y))
  let C : X → A → ℝ := fun x a => collisionMass G oldb x a
  have hinner (x' : X') :
      ((G'.q.map G'.left).p x' : ℝ) *
          ∑ a', (collisionMass G' b' x' a') ^ 2 =
        ((G.q.map G.left).p (eX x') : ℝ) *
          ∑ a, (C (eX x') a) ^ 2 := by
    calc
      ((G'.q.map G'.left).p x' : ℝ) *
          ∑ a', (collisionMass G' b' x' a') ^ 2 =
        ∑ a', ((G'.q.map G'.left).p x' : ℝ) *
          (collisionMass G' b' x' a') ^ 2 := by
            rw [Finset.mul_sum]
      _ = ∑ a', ((G.q.map G.left).p (eX x') : ℝ) *
          (C (eX x') (eA a')) ^ 2 := by
            apply Finset.sum_congr rfl
            intro a' _ha'
            simpa [C, oldb] using hsquare x' a' b'
      _ = ∑ a : A, ((G.q.map G.left).p (eX x') : ℝ) *
          (C (eX x') a) ^ 2 := by
            let f : A → ℝ := fun a =>
              ((G.q.map G.left).p (eX x') : ℝ) * (C (eX x') a) ^ 2
            simpa [f] using (Equiv.sum_comp eA f)
      _ = ((G.q.map G.left).p (eX x') : ℝ) *
          ∑ a, (C (eX x') a) ^ 2 := by
            rw [Finset.mul_sum]
  unfold collisionSquareFor
  calc
    ∑ x', ((G'.q.map G'.left).p x' : ℝ) *
        ∑ a', (collisionMass G' b' x' a') ^ 2 =
      ∑ x', ((G.q.map G.left).p (eX x') : ℝ) *
        ∑ a, (C (eX x') a) ^ 2 := by
          apply Finset.sum_congr rfl
          intro x' _hx'
          exact hinner x'
    _ = ∑ x : X, ((G.q.map G.left).p x : ℝ) *
        ∑ a, (C x a) ^ 2 := by
          let f : X → ℝ := fun x =>
            ((G.q.map G.left).p x : ℝ) * ∑ a, (C x a) ^ 2
          simpa [f] using (Equiv.sum_comp eX f)
    _ = collisionSquareFor G oldb := by
          rfl

/-- The projection property (for each edge and right answer, at most one accepted left answer)
is preserved by parallel repetition. -/

theorem iidRepeat_accept_unique
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    (G : EdgeGame X Y A B E) (k : ℕ)
    (hproj : ∀ (e : E) (b : B) (a a' : A),
      G.accept e a b → G.accept e a' b → a = a') :
    ∀ (r : Fin k → E) (as as' : Fin k → A) (bs : Fin k → B),
      (iidRepeat G k).accept r as bs →
        (iidRepeat G k).accept r as' bs → as = as' := by
  intro r as as' bs h h'
  change (∀ i : Fin k, G.accept (r i) (as i) (bs i)) at h
  change (∀ i : Fin k, G.accept (r i) (as' i) (bs i)) at h'
  funext i
  exact hproj (r i) (bs i) (as i) (as' i) (h i) (h' i)

/-- The squared collision value does not increase along an equivalence of hidden-edge games. -/

theorem collisionValueSq_le_of_equiv
    {X' Y' A' B' E' X Y A B E : Type*}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty X'] [Nonempty Y'] [Nonempty A'] [Nonempty B']
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [Nonempty E'] [Nonempty E]
    (G' : EdgeGame X' Y' A' B' E')
    (G : EdgeGame X Y A B E)
    (eX : X' ≃ X) (eY : Y' ≃ Y) (eA : A' ≃ A) (eB : B' ≃ B) (eE : E' ≃ E)
    (hq : G'.q = G.q.map eE.symm)
    (hleft : ∀ e', G'.left e' = eX.symm (G.left (eE e')))
    (hright : ∀ e', G'.right e' = eY.symm (G.right (eE e')))
    (haccept : ∀ e' a' b',
      G'.accept e' a' b' ↔ G.accept (eE e') (eA a') (eB b')) :
    collisionValueSq G' ≤ collisionValueSq G := by
  classical
  unfold collisionValueSq
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨b', _hb', rfl⟩
  rw [collisionSquareFor_equiv G' G eX eY eA eB eE
    hq hleft hright haccept b']
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨
    (fun y => eB (b' (eY.symm y))), Finset.mem_univ _, rfl⟩)

/-- One step of the repetition bound: `‖G^{⊗(n+1)}‖² ≤ φ(‖G‖²) · ‖G^{⊗n}‖²`, by splitting off
one coordinate and applying the tensor bound. -/

theorem iidRepeat_collisionValueSq_succ_le_phi
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [Nonempty E]
    [DecidableEq Y] [DecidableEq B]
    (G : EdgeGame X Y A B E)
    (hproj : ∀ (e : E) (b : B) (a a' : A),
      G.accept e a b → G.accept e a' b → a = a')
    (n : ℕ) :
    collisionValueSq (iidRepeat G (n + 1)) ≤
      dinurSteurer_phi (collisionValueSq G) *
        collisionValueSq (iidRepeat G n) := by
  let eX : (Fin (n + 1) → X) ≃ (X × (Fin n → X)) :=
    (dinurSteurer_finConsEquiv n X).symm
  let eY : (Fin (n + 1) → Y) ≃ (Y × (Fin n → Y)) :=
    (dinurSteurer_finConsEquiv n Y).symm
  let eA : (Fin (n + 1) → A) ≃ (A × (Fin n → A)) :=
    (dinurSteurer_finConsEquiv n A).symm
  let eB : (Fin (n + 1) → B) ≃ (B × (Fin n → B)) :=
    (dinurSteurer_finConsEquiv n B).symm
  let eE : (Fin (n + 1) → E) ≃ (E × (Fin n → E)) :=
    (dinurSteurer_finConsEquiv n E).symm
  have hq : (iidRepeat G (n + 1)).q =
      (G.tensor (iidRepeat G n)).q.map eE.symm := by
    simpa [eE] using iidRepeat_succ_q_eq_tensor_left G n
  have hleft : ∀ r, (iidRepeat G (n + 1)).left r =
      eX.symm ((G.tensor (iidRepeat G n)).left (eE r)) := by
    intro r
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [iidRepeat, EdgeGame.tensor, eX, eE,
        dinurSteurer_finConsEquiv]
  have hright : ∀ r, (iidRepeat G (n + 1)).right r =
      eY.symm ((G.tensor (iidRepeat G n)).right (eE r)) := by
    intro r
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [iidRepeat, EdgeGame.tensor, eY, eE,
        dinurSteurer_finConsEquiv]
  have haccept : ∀ r as bs,
      (iidRepeat G (n + 1)).accept r as bs ↔
        (G.tensor (iidRepeat G n)).accept (eE r) (eA as) (eB bs) := by
    intro r as bs
    change (∀ i : Fin (n + 1), G.accept (r i) (as i) (bs i)) ↔ _
    constructor
    · intro h
      constructor
      · exact h 0
      · intro j
        exact h j.succ
    · rintro ⟨h0, htail⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h0
      · exact htail j
  have hprojRepeat : ∀ (r : Fin n → E) (b : Fin n → B)
      (a a' : Fin n → A),
      (iidRepeat G n).accept r a b →
        (iidRepeat G n).accept r a' b → a = a' := by
    intro r b a a' ha ha'
    exact iidRepeat_accept_unique G n hproj r a a' b ha ha'
  calc
    collisionValueSq (iidRepeat G (n + 1)) ≤
        collisionValueSq (G.tensor (iidRepeat G n)) := by
      exact collisionValueSq_le_of_equiv
        (iidRepeat G (n + 1)) (G.tensor (iidRepeat G n))
        eX eY eA eB eE hq hleft hright haccept
    _ ≤ dinurSteurer_phi (collisionValueSq G) *
        collisionValueSq (iidRepeat G n) := by
      exact collisionValueSq_tensor_le_phi G (iidRepeat G n)
        hproj hprojRepeat

/-- **Collision-value decay under parallel repetition (Theorem 1.8 iterated), for hidden-edge
games.** If `G` has the projection property, then `‖G^{⊗k}‖² ≤ φ(‖G‖²)^k`. -/

theorem iidRepeat_collisionValueSq_le_phi_pow
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [Nonempty E]
    [DecidableEq Y] [DecidableEq B]
    (G : EdgeGame X Y A B E)
    (hproj : ∀ (e : E) (b : B) (a a' : A),
      G.accept e a b → G.accept e a' b → a = a')
    (k : ℕ) :
    collisionValueSq (iidRepeat G k) ≤
      dinurSteurer_phi (collisionValueSq G) ^ k := by
  have hδ0 : 0 ≤ collisionValueSq G := by
    exact le_trans (sq_nonneg G.value)
      (value_collision_comparison G hproj).1
  have hφ0 : 0 ≤ dinurSteurer_phi (collisionValueSq G) := by
    unfold dinurSteurer_phi
    positivity
  have hproj0 : ∀ (e : Fin 0 → E) (b : Fin 0 → B) (a a' : Fin 0 → A),
      (iidRepeat G 0).accept e a b →
        (iidRepeat G 0).accept e a' b → a = a' := by
    intro e b a a' ha ha'
    exact iidRepeat_accept_unique G 0 hproj e a a' b ha ha'
  induction k with
  | zero =>
      have hbase : collisionValueSq (iidRepeat G 0) ≤ 1 := by
        exact le_trans
          (value_collision_comparison (iidRepeat G 0) hproj0).2
          (EdgeGame.value_le_one (iidRepeat G 0))
      simpa using hbase
  | succ k ih =>
      calc
        collisionValueSq (iidRepeat G (k + 1)) ≤
            dinurSteurer_phi (collisionValueSq G) *
              collisionValueSq (iidRepeat G k) :=
          iidRepeat_collisionValueSq_succ_le_phi G hproj k
        _ ≤ dinurSteurer_phi (collisionValueSq G) *
              dinurSteurer_phi (collisionValueSq G) ^ k :=
          mul_le_mul_of_nonneg_left ih hφ0
        _ = dinurSteurer_phi (collisionValueSq G) ^ (k + 1) := by
          rw [pow_succ]
          ring

end Edge

end

end Games.DinurSteurer
