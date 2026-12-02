import Games.DinurSteurer.CorrelatedSampling
import Probability.FDist.Equiv
import Probability.FDist.Iid

/-!
# Dinur–Steurer: decay of the collision value under parallel repetition

The tensor bound `Relaxation.dinurSteurer_collisionValueSq_tensor_le_phi` of Dinur–Steurer,
*Analytical approach to parallel repetition* (arXiv:1305.1979), is stated for a product game
`ProjectionGame.tensor G₁ G₂`. This file identifies `G.parallelRepeat (n + 1)` with
`G ⊗ G.parallelRepeat n` up to a relabelling of coordinates (the first round becomes the left
tensor factor), shows that the squared collision value cannot increase under such relabellings,
and iterates the resulting recurrence to obtain
`collisionValueSq (G.parallelRepeat k) ≤ φ(collisionValueSq G)^k` with `φ(δ) = 2√δ / (1 + δ)`.
-/

namespace Games.DinurSteurer
open Probability

open scoped BigOperators

noncomputable section

open DinurSteurer

/-- Disintegration of a joint distribution `μ` on `U × V` at `u`: a `μ`-weighted sum over `v`
equals the first marginal at `u` times the `condFst`-weighted sum. -/
theorem dinurSteurer_weighted_condFst_sum
    {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    (μ : FDist (U × V)) (u : U) (K : V → ℝ) :
    ∑ v, (μ.p (u, v) : ℝ) * K v =
      ((μ.map Prod.fst).p u : ℝ) *
        ∑ v, ((μ.condFst u).p v : ℝ) * K v := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _hv
  calc
    (μ.p (u, v) : ℝ) * K v =
        (((μ.map Prod.fst).p u : ℝ) * (μ.condFst u).p v) * K v := by
          rw [Games.DinurSteurer.Tensor.condFst_weighted_apply]
    _ = ((μ.map Prod.fst).p u : ℝ) *
        ((μ.condFst u).p v : ℝ) * K v := by ring
    _ = ((μ.map Prod.fst).p u : ℝ) *
        (((μ.condFst u).p v : ℝ) * K v) := by
          exact mul_assoc _ _ _

/-- Collision masses are invariant under relabelling questions, answers and labels by
equivalences `eX`, `eY`, `eA`, `eB` compatible with the question distributions and projections:
the weighted collision mass of `G'` under `b'` equals that of `G` under the transported
assignment. -/
theorem dinurSteurer_collisionMass_equiv_weighted
    {X' Y' A' B' X Y A B : Type*}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X'] [Nonempty Y'] [Nonempty A'] [Nonempty B']
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq Y'] [DecidableEq Y]
    (G' : ProjectionGame X' Y' A' B')
    (G : ProjectionGame X Y A B)
    (eX : X' ≃ X) (eY : Y' ≃ Y) (eA : A' ≃ A) (eB : B' ≃ B)
    (hq : G'.q = G.q.map (Equiv.prodCongr eX eY).symm)
    (hproj : ∀ (x' : X') (y' : Y') (b' : B'),
      G'.proj x' y' b' =
        eA.symm (G.proj (eX x') (eY y') (eB b'))) :
    ∀ (x' : X') (a' : A') (b' : Y' → B'),
      ((G'.q.map Prod.fst).p x' : ℝ) *
          collisionMass G' b' x' a' =
        ((G.q.map Prod.fst).p (eX x') : ℝ) *
          collisionMass G (fun y => eB (b' (eY.symm y))) (eX x') (eA a') := by
  classical
  let eXY : (X' × Y') ≃ (X × Y) := Equiv.prodCongr eX eY
  have hq' : G'.q = G.q.map eXY.symm := by
    simpa [eXY] using hq
  have hMargDist :
      G'.q.map Prod.fst = (G.q.map Prod.fst).map eX.symm := by
    calc
      G'.q.map Prod.fst = (G.q.map eXY.symm).map Prod.fst := by
        rw [hq']
      _ = G.q.map (fun z => (eXY.symm z).1) := by
        rw [FDist.map_map]
      _ = (G.q.map Prod.fst).map eX.symm := by
        rw [FDist.map_map]
        congr 1
  have hMarg (x' : X') :
      (G'.q.map Prod.fst).p x' = (G.q.map Prod.fst).p (eX x') := by
    rw [hMargDist]
    simpa using (FDist.map_equiv_apply (G.q.map Prod.fst) eX.symm x')
  have hJoint (x' : X') (y' : Y') :
      G'.q.p (x', y') = G.q.p (eX x', eY y') := by
    rw [hq', FDist.map_equiv_apply]
    rfl
  intro x' a' b'
  unfold collisionMass
  calc
    ((G'.q.map Prod.fst).p x' : ℝ) *
        ∑ y', ((G'.q.condFst x').p y' : ℝ) *
          (if G'.proj x' y' (b' y') = a' then 1 else 0) =
      ∑ y', (((G'.q.map Prod.fst).p x' : ℝ) *
          (G'.q.condFst x').p y') *
          (if G'.proj x' y' (b' y') = a' then 1 else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y' _hy'
            ring
    _ = ∑ y', (G'.q.p (x', y') : ℝ) *
          (if G'.proj x' y' (b' y') = a' then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro y' _hy'
            rw [Games.DinurSteurer.Tensor.condFst_weighted_apply]
    _ = ∑ y', (G.q.p (eX x', eY y') : ℝ) *
          (if G'.proj x' y' (b' y') = a' then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro y' _hy'
            rw [hJoint]
    _ = ∑ y : Y, (G.q.p (eX x', y) : ℝ) *
          (if G.proj (eX x') y (eB (b' (eY.symm y))) = eA a'
            then 1 else 0) := by
            let K : Y → ℝ := fun y =>
              (G.q.p (eX x', y) : ℝ) *
                (if G.proj (eX x') y (eB (b' (eY.symm y))) = eA a'
                  then 1 else 0)
            calc
              (∑ y' : Y', (G.q.p (eX x', eY y') : ℝ) *
                  (if G'.proj x' y' (b' y') = a' then 1 else 0)) =
                  ∑ y' : Y', K (eY y') := by
                    apply Finset.sum_congr rfl
                    intro y' _hy'
                    dsimp [K]
                    rw [hproj]
                    simp [Equiv.symm_apply_eq]
              _ = ∑ y : Y, K y := by
                    exact Equiv.sum_comp eY K
              _ = ∑ y : Y, (G.q.p (eX x', y) : ℝ) *
                  (if G.proj (eX x') y
                    (eB (b' (eY.symm y))) = eA a' then 1 else 0) := by
                    rfl
    _ = ((G.q.map Prod.fst).p (eX x') : ℝ) *
        ∑ y, ((G.q.condFst (eX x')).p y : ℝ) *
          (if G.proj (eX x') y (eB (b' (eY.symm y))) = eA a'
            then 1 else 0) := by
            exact dinurSteurer_weighted_condFst_sum G.q (eX x')
              (fun y : Y => if G.proj (eX x') y
                  (eB (b' (eY.symm y))) = eA a' then (1 : ℝ) else 0)

/-- If `G'` is obtained from `G` by relabelling questions, answers and labels along equivalences
compatible with the question distributions and projections, then
`collisionValueSq G' ≤ collisionValueSq G`. -/
theorem dinurSteurer_collisionValueSq_le_of_equiv
    {X' Y' A' B' X Y A B : Type*}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X'] [Nonempty Y'] [Nonempty A'] [Nonempty B']
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq Y'] [DecidableEq Y]
    (G' : ProjectionGame X' Y' A' B')
    (G : ProjectionGame X Y A B)
    (eX : X' ≃ X) (eY : Y' ≃ Y) (eA : A' ≃ A) (eB : B' ≃ B)
    (hq : G'.q = G.q.map (Equiv.prodCongr eX eY).symm)
    (hproj : ∀ (x' : X') (y' : Y') (b' : B'),
      G'.proj x' y' b' =
        eA.symm (G.proj (eX x') (eY y') (eB b'))) :
    DinurSteurer.collisionValueSq G' ≤ DinurSteurer.collisionValueSq G := by
  classical
  let eXY : (X' × Y') ≃ (X × Y) := Equiv.prodCongr eX eY
  have hq' : G'.q = G.q.map eXY.symm := by
    simpa [eXY] using hq
  have hMarg (x' : X') :
      (G'.q.map Prod.fst).p x' = (G.q.map Prod.fst).p (eX x') := by
    have hMargDist :
        G'.q.map Prod.fst = (G.q.map Prod.fst).map eX.symm := by
      calc
        G'.q.map Prod.fst = (G.q.map eXY.symm).map Prod.fst := by
          rw [hq']
        _ = G.q.map (fun z => (eXY.symm z).1) := by
          rw [FDist.map_map]
        _ = (G.q.map Prod.fst).map eX.symm := by
          rw [FDist.map_map]
          congr 1
    rw [hMargDist]
    simpa using (FDist.map_equiv_apply (G.q.map Prod.fst) eX.symm x')
  have hsquare (x' : X') (a' : A') (b' : Y' → B') :
      ((G'.q.map Prod.fst).p x' : ℝ) *
          (collisionMass G' b' x' a') ^ 2 =
        ((G.q.map Prod.fst).p (eX x') : ℝ) *
          (collisionMass G (fun y => eB (b' (eY.symm y)))
            (eX x') (eA a')) ^ 2 := by
    have hmass :=
      dinurSteurer_collisionMass_equiv_weighted G' G eX eY eA eB hq hproj
        x' a' b'
    by_cases hzero : (G'.q.map Prod.fst).p x' = 0
    · have hzeroR : ((G'.q.map Prod.fst).p x' : ℝ) = 0 := by
        exact_mod_cast hzero
      have hzeroR' : ((G.q.map Prod.fst).p (eX x') : ℝ) = 0 := by
        rw [← hMarg x', hzeroR]
      rw [hzeroR, hzeroR']
      simp
    · have hzeroR : ((G'.q.map Prod.fst).p x' : ℝ) ≠ 0 := by
        exact_mod_cast hzero
      have hmass' := hmass
      rw [← hMarg x'] at hmass'
      have hcmass :
          collisionMass G' b' x' a' =
            collisionMass G (fun y => eB (b' (eY.symm y)))
              (eX x') (eA a') := by
        apply mul_left_cancel₀ hzeroR
        exact hmass'
      rw [hcmass]
      rw [← hMarg x']
  have hcs (b' : Y' → B') :
      collisionSquareFor G' b' =
        collisionSquareFor G (fun y => eB (b' (eY.symm y))) := by
    let oldb : Y → B := fun y => eB (b' (eY.symm y))
    let C : X → A → ℝ := fun x a => collisionMass G oldb x a
    have hinner (x' : X') :
        ((G'.q.map Prod.fst).p x' : ℝ) *
            ∑ a', (collisionMass G' b' x' a') ^ 2 =
          ((G.q.map Prod.fst).p (eX x') : ℝ) *
            ∑ a, (C (eX x') a) ^ 2 := by
      calc
        ((G'.q.map Prod.fst).p x' : ℝ) *
            ∑ a', (collisionMass G' b' x' a') ^ 2 =
          ∑ a', ((G'.q.map Prod.fst).p x' : ℝ) *
            (collisionMass G' b' x' a') ^ 2 := by
              rw [Finset.mul_sum]
        _ = ∑ a', ((G.q.map Prod.fst).p (eX x') : ℝ) *
            (C (eX x') (eA a')) ^ 2 := by
              apply Finset.sum_congr rfl
              intro a' _ha'
              simpa [C, oldb] using hsquare x' a' b'
        _ = ∑ a : A, ((G.q.map Prod.fst).p (eX x') : ℝ) *
            (C (eX x') a) ^ 2 := by
              let f : A → ℝ := fun a =>
                ((G.q.map Prod.fst).p (eX x') : ℝ) * (C (eX x') a) ^ 2
              simpa [f] using (Equiv.sum_comp eA f)
        _ = ((G.q.map Prod.fst).p (eX x') : ℝ) *
            ∑ a : A, (C (eX x') a) ^ 2 := by
              rw [Finset.mul_sum]
    unfold collisionSquareFor
    calc
      ∑ x', ((G'.q.map Prod.fst).p x' : ℝ) *
          ∑ a', (collisionMass G' b' x' a') ^ 2 =
        ∑ x', ((G.q.map Prod.fst).p (eX x') : ℝ) *
          ∑ a, (C (eX x') a) ^ 2 := by
            apply Finset.sum_congr rfl
            intro x' _hx'
            exact hinner x'
      _ = ∑ x : X, ((G.q.map Prod.fst).p x : ℝ) *
          ∑ a, (C x a) ^ 2 := by
            let f : X → ℝ := fun x =>
              ((G.q.map Prod.fst).p x : ℝ) * ∑ a, (C x a) ^ 2
            simpa [f] using (Equiv.sum_comp eX f)
      _ = collisionSquareFor G oldb := by
            rfl
  unfold collisionValueSq
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨b', _hb', rfl⟩
  calc
    collisionSquareFor G' b' =
        collisionSquareFor G (fun y => eB (b' (eY.symm y))) := hcs b'
    _ ≤ collisionValueSq G :=
      collisionSquareFor_le_collisionValueSq G
        (fun y => eB (b' (eY.symm y)))

/-- The equivalence `α × (Fin n → α) ≃ (Fin (n + 1) → α)` putting the first component in
coordinate `0` (`Fin.cons`). It splits off the first round of a repeated game. -/
def dinurSteurer_finConsEquiv (n : ℕ) (α : Type*) :
    (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where
  toFun z := Fin.cons z.1 z.2
  invFun xs := (xs 0, fun i => xs i.succ)
  left_inv := by
    rintro ⟨a, xs⟩
    ext <;> simp
  right_inv := by
    intro xs
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

theorem dinurSteurer_iid_succ_map_finCons
    {α : Type*} [Fintype α] [Nonempty α]
    (μ : FDist α) (n : ℕ) :
    (FDist.iid μ (n + 1)).map (dinurSteurer_finConsEquiv n α).symm =
      μ.prod (FDist.iid μ n) := by
  classical
  apply FDist.ext
  intro z
  rw [FDist.map_equiv_apply]
  rw [FDist.iid_apply_pointwise]
  rw [FDist.prod_apply]
  rw [FDist.iid_apply_pointwise]
  rw [Fin.prod_univ_succ]
  simp [dinurSteurer_finConsEquiv]

/-- Split a tuple of question pairs into the tuple of Alice questions and the tuple of Bob
questions. -/
def dinurSteurer_viewToPairs {X Y : Type*} (n : ℕ) :
    (Fin n → X × Y) → ((Fin n → X) × (Fin n → Y)) :=
  fun q => (fun i => (q i).1, fun i => (q i).2)

theorem dinurSteurer_parallelRepeat_succ_q_eq_tensor_left
    {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y]
    (G : ProjectionGame X Y A B) (n : ℕ) :
    (G.parallelRepeat (n + 1)).q =
      ((G.tensor (G.parallelRepeat n)).q).map
        (Equiv.prodCongr (dinurSteurer_finConsEquiv n X)
          (dinurSteurer_finConsEquiv n Y)) := by
  classical
  let view : (Fin n → X × Y) → ((Fin n → X) × (Fin n → Y)) :=
    dinurSteurer_viewToPairs n
  let consQ : ((X × Y) × (Fin n → X × Y)) ≃ (Fin (n + 1) → X × Y) :=
    dinurSteurer_finConsEquiv n (X × Y)
  let viewBig : (Fin (n + 1) → X × Y) →
      ((Fin (n + 1) → X) × (Fin (n + 1) → Y)) :=
    dinurSteurer_viewToPairs (n + 1)
  have hview :
      (fun q => (ProjectionGame.qx q, ProjectionGame.qy q)) = view := by
    funext q
    apply Prod.ext <;> funext i <;> rfl
  have hviewBig :
      (fun q => (ProjectionGame.qx q, ProjectionGame.qy q)) = viewBig := by
    funext q
    apply Prod.ext <;> funext i <;> rfl
  have hprod :
      FDist.map (fun z => (z.1, view z.2))
          (G.q.prod (FDist.iid G.q n)) =
        G.q.prod ((FDist.iid G.q n).map view) := by
    simpa [view] using
      (FDist.prod_map_pair G.q (FDist.iid G.q n) id view)
  have hsplit :
      FDist.map consQ.symm (FDist.iid G.q (n + 1)) =
        G.q.prod (FDist.iid G.q n) := by
    simpa [consQ] using
      dinurSteurer_iid_succ_map_finCons G.q n
  dsimp [ProjectionGame.parallelRepeat, ProjectionGame.tensor]
  have hleft :
      FDist.map (fun q => (ProjectionGame.qx q, ProjectionGame.qy q))
          (FDist.iid G.q (n + 1)) =
        FDist.map (fun z => viewBig (consQ z))
          (G.q.prod (FDist.iid G.q n)) := by
    calc
      FDist.map (fun q => (ProjectionGame.qx q, ProjectionGame.qy q))
          (FDist.iid G.q (n + 1)) =
          FDist.map (fun q => viewBig (consQ (consQ.symm q)))
            (FDist.iid G.q (n + 1)) := by
              rw [hviewBig]
              apply congrArg (fun f => FDist.map f (FDist.iid G.q (n + 1)))
              funext q
              simp [consQ]
      _ = FDist.map (fun z => viewBig (consQ z))
            (FDist.map consQ.symm (FDist.iid G.q (n + 1))) := by
              rw [FDist.map_map]
      _ = FDist.map (fun z => viewBig (consQ z))
            (G.q.prod (FDist.iid G.q n)) := by
              rw [hsplit]
  have hright :
      FDist.map
          (Equiv.prodCongr (dinurSteurer_finConsEquiv n X)
            (dinurSteurer_finConsEquiv n Y))
          (FDist.map Game.tensorShuffle
            (G.q.prod ((FDist.iid G.q n).map
              (fun q => (ProjectionGame.qx q, ProjectionGame.qy q))))) =
        FDist.map (fun z => viewBig (consQ z))
          (G.q.prod (FDist.iid G.q n)) := by
    rw [hview]
    rw [← hprod]
    rw [FDist.map_map, FDist.map_map]
    apply congrArg (fun f => FDist.map f (G.q.prod (FDist.iid G.q n)))
    funext z
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [view, viewBig, dinurSteurer_viewToPairs, consQ,
          dinurSteurer_finConsEquiv, Game.tensorShuffle]
      · simp [view, viewBig, dinurSteurer_viewToPairs, consQ,
          dinurSteurer_finConsEquiv, Game.tensorShuffle]
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [view, viewBig, dinurSteurer_viewToPairs, consQ,
          dinurSteurer_finConsEquiv, Game.tensorShuffle]
      · simp [view, viewBig, dinurSteurer_viewToPairs, consQ,
          dinurSteurer_finConsEquiv, Game.tensorShuffle]
  exact hleft.trans hright.symm

theorem dinurSteurer_parallelRepeat_succ_proj_eq_tensor_left
    {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : ProjectionGame X Y A B) (n : ℕ)
    (xs : Fin (n + 1) → X) (ys : Fin (n + 1) → Y)
    (bs : Fin (n + 1) → B) :
    (G.parallelRepeat (n + 1)).proj xs ys bs =
      (dinurSteurer_finConsEquiv n A)
        ((G.tensor (G.parallelRepeat n)).proj
          ((dinurSteurer_finConsEquiv n X).symm xs)
          ((dinurSteurer_finConsEquiv n Y).symm ys)
          ((dinurSteurer_finConsEquiv n B).symm bs)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ProjectionGame.parallelRepeat_proj_apply, ProjectionGame.tensor_proj,
      dinurSteurer_finConsEquiv]
  · simp [ProjectionGame.parallelRepeat_proj_apply, ProjectionGame.tensor_proj,
      dinurSteurer_finConsEquiv]

/-- `collisionValueSq (G.parallelRepeat (n + 1)) ≤ collisionValueSq (G ⊗ G.parallelRepeat n)`:
the `(n + 1)`-fold repetition is the tensor product of one round with the `n`-fold repetition,
up to the relabelling `dinurSteurer_finConsEquiv`. -/
theorem dinurSteurer_collisionValueSq_parallelRepeat_succ_le
    {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq Y]
    (G : ProjectionGame X Y A B) (n : ℕ) :
    DinurSteurer.collisionValueSq (G.parallelRepeat (n + 1)) ≤
      DinurSteurer.collisionValueSq (G.tensor (G.parallelRepeat n)) := by
  classical
  apply dinurSteurer_collisionValueSq_le_of_equiv
    (G' := G.parallelRepeat (n + 1))
    (G := G.tensor (G.parallelRepeat n))
    (eX := (dinurSteurer_finConsEquiv n X).symm)
    (eY := (dinurSteurer_finConsEquiv n Y).symm)
    (eA := (dinurSteurer_finConsEquiv n A).symm)
    (eB := (dinurSteurer_finConsEquiv n B).symm)
  · simpa using dinurSteurer_parallelRepeat_succ_q_eq_tensor_left G n
  · intro xs ys bs
    simpa using dinurSteurer_parallelRepeat_succ_proj_eq_tensor_left G n xs ys bs

/-- The function `φ(δ) = 2√δ / (1 + δ)` governing the decay of the squared collision value in
Dinur–Steurer's parallel repetition bound. -/
def dinurSteurer_phi (δ : ℝ) : ℝ :=
  2 * Real.sqrt δ / (1 + δ)

/-- One step of the recurrence: `collisionValueSq (G.parallelRepeat (n + 1))` is at most
`φ(collisionValueSq G) · collisionValueSq (G.parallelRepeat n)`, by the tensor bound
`Relaxation.dinurSteurer_collisionValueSq_tensor_le_phi` (Theorem 1.8 of Dinur–Steurer) with the
first round as the left factor. -/
theorem dinurSteurer_collisionValueSq_parallelRepeat_succ_le_phi
    {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq Y]
    (G : ProjectionGame X Y A B) (n : ℕ) :
    DinurSteurer.collisionValueSq (G.parallelRepeat (n + 1)) ≤
      dinurSteurer_phi (DinurSteurer.collisionValueSq G) *
        DinurSteurer.collisionValueSq (G.parallelRepeat n) := by
  calc
    DinurSteurer.collisionValueSq (G.parallelRepeat (n + 1)) ≤
        DinurSteurer.collisionValueSq (G.tensor (G.parallelRepeat n)) :=
      dinurSteurer_collisionValueSq_parallelRepeat_succ_le G n
    _ ≤ dinurSteurer_phi (DinurSteurer.collisionValueSq G) *
        DinurSteurer.collisionValueSq (G.parallelRepeat n) := by
      exact Games.DinurSteurer.Relaxation.dinurSteurer_collisionValueSq_tensor_le_phi
        G (G.parallelRepeat n)

/-- Collision-value decay under parallel repetition, obtained by iterating Theorem 1.8 of
Dinur–Steurer: `collisionValueSq (G.parallelRepeat k) ≤ φ(collisionValueSq G)^k` with
`φ(δ) = 2√δ / (1 + δ)`. -/
theorem dinurSteurer_collisionValueSq_parallelRepeat_le_phi_pow
    {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq Y]
    (G : ProjectionGame X Y A B) (k : ℕ) :
    DinurSteurer.collisionValueSq (G.parallelRepeat k) ≤
      dinurSteurer_phi (DinurSteurer.collisionValueSq G) ^ k := by
  have hδ0 : 0 ≤ DinurSteurer.collisionValueSq G := by
    exact le_trans (sq_nonneg G.value)
      (DinurSteurer.value_sq_le_collisionValueSq G)
  have hφ0 : 0 ≤ dinurSteurer_phi (DinurSteurer.collisionValueSq G) := by
    unfold dinurSteurer_phi
    positivity
  induction k with
  | zero =>
      have hbase :
          DinurSteurer.collisionValueSq (G.parallelRepeat 0) ≤ 1 := by
        exact le_trans
          (DinurSteurer.collisionValueSq_le_value (G.parallelRepeat 0))
          (ProjectionGame.value_le_one (G.parallelRepeat 0))
      simpa using hbase
  | succ k ih =>
      calc
        DinurSteurer.collisionValueSq (G.parallelRepeat (k + 1)) ≤
            dinurSteurer_phi (DinurSteurer.collisionValueSq G) *
              DinurSteurer.collisionValueSq (G.parallelRepeat k) :=
          dinurSteurer_collisionValueSq_parallelRepeat_succ_le_phi G k
        _ ≤ dinurSteurer_phi (DinurSteurer.collisionValueSq G) *
              dinurSteurer_phi (DinurSteurer.collisionValueSq G) ^ k :=
          mul_le_mul_of_nonneg_left ih hφ0
        _ = dinurSteurer_phi (DinurSteurer.collisionValueSq G) ^ (k + 1) := by
          rw [pow_succ]
          ring

end

end Games.DinurSteurer
