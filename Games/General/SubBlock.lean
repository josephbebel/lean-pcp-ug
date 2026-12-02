import Probability.FDist.Pi.Coordinatewise
import Probability.FDist.IidBlock
import Games.General.Basic
import Games.General.BlockRepetition
import Games.Projection.ToGeneral
import Games.General.Relabel
import Games.General.Monotonicity
import Probability.FDist.Pi.Update
import Probability.FDist.Disintegration

/-!
# Sub-block monotonicity for repeated games

Structural facts about `Game.parallelRepeat` used to view a `k`-fold repeated game as a
repetition of *blocks* of a given size.

* `Game.value_parallelRepeat_add_le`: dropping coordinates cannot make a repeated game harder,
  `val(G^(m+l)) ≤ val(G^m)`.  The proof is the finite shared-randomness argument: sample the
  last `l` question pairs publicly and read the `(m+l)`-fold strategy as a randomized `m`-fold
  strategy.
* `Game.value_parallelRepeat_relabel`: relabelling questions and answers by bijections does not
  change the value of a repeated game.
* `Game.parallelRepeat_mul_value_le`: `val(G^(r·n)) ≤ val((G^n)^r)`.  Here the two games are the
  same game up to flattening the two finite indices, and the inequality is the un-flattening of a
  strategy (`Game.unflattenRepeatedStrategy`, the inverse of
  `Game.flattenRepeatedStrategy`).
* `Game.coordinateWinProb_pi_le_value`: under a product of (not necessarily identical) question
  laws, a repeated strategy wins a fixed coordinate with probability at most the value of the base
  game with that coordinate's law.

`ProjectionGame.toGame_parallelRepeat` records that the passage from a projection game to the
general model commutes with repetition, so that a bound proved in one model transfers.
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace Game
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Two games with the same question distribution and the same acceptance predicate are equal. -/
theorem ext_fields {G₁ G₂ : Game X Y A B} (hq : G₁.q = G₂.q)
    (ha : G₁.accept = G₂.accept) : G₁ = G₂ := by
  cases G₁
  cases G₂
  cases hq
  cases ha
  rfl

/-! ## Dropping coordinates -/

section AddLe

variable {m l : ℕ}

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
/-- The first coordinates of a question vector assembled from two blocks. -/
theorem qx_sumElim (u : Fin m → X × Y) (v : Fin l → X × Y) :
    qx (fun j : Fin (m + l) => Sum.elim u v (finSumFinEquiv.symm j))
      = fun j => Sum.elim (qx u) (qx v) (finSumFinEquiv.symm j) := by
  funext j
  cases h : (finSumFinEquiv.symm j : Fin m ⊕ Fin l) with
  | inl i => simp [qx, h]
  | inr i => simp [qx, h]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem qy_sumElim (u : Fin m → X × Y) (v : Fin l → X × Y) :
    qy (fun j : Fin (m + l) => Sum.elim u v (finSumFinEquiv.symm j))
      = fun j => Sum.elim (qy u) (qy v) (finSumFinEquiv.symm j) := by
  funext j
  cases h : (finSumFinEquiv.symm j : Fin m ⊕ Fin l) with
  | inl i => simp [qy, h]
  | inr i => simp [qy, h]

/-- **Dropping coordinates cannot make a repeated game harder:**
`val(G^(m+l)) ≤ val(G^m)`. -/
theorem value_parallelRepeat_add_le (G : Game X Y A B) [Nonempty A] [Nonempty B] (m l : ℕ) :
    (G.parallelRepeat (m + l)).value ≤ (G.parallelRepeat m).value := by
  classical
  refine (G.parallelRepeat (m + l)).value_le_of_forall_strategy (fun σ => ?_)
  set e : Fin m ⊕ Fin l ≃ Fin (m + l) := finSumFinEquiv with he
  -- the `m`-fold strategies obtained by fixing the last `l` question pairs
  set sa : (Fin l → X × Y) → (Fin m → X) → (Fin m → A) := fun v xs i =>
    σ.1 (fun j => Sum.elim xs (qx v) (e.symm j)) (e (Sum.inl i)) with hsa
  set sb : (Fin l → X × Y) → (Fin m → Y) → (Fin m → B) := fun v ys i =>
    σ.2 (fun j => Sum.elim ys (qy v) (e.symm j)) (e (Sum.inl i)) with hsb
  have hstep : ∀ v : Fin l → X × Y, ∀ u : Fin m → X × Y,
      (∀ i : Fin m, G.rawCoordinateWins (m + l) σ
          (fun j => Sum.elim u v (e.symm j)) (e (Sum.inl i)))
        ↔ G.rawRepeatWins m (sa v, sb v) u := by
    intro v u
    rw [G.rawRepeatWins_iff]
    constructor
    · intro h i
      have hi := h i
      unfold rawCoordinateWins at hi
      unfold rawCoordinateWins
      rw [qx_sumElim u v, qy_sumElim u v] at hi
      simpa [hsa, hsb, he] using hi
    · intro h i
      have hi := h i
      unfold rawCoordinateWins at hi
      unfold rawCoordinateWins
      rw [qx_sumElim u v, qy_sumElim u v]
      simpa [hsa, hsb, he] using hi
  calc (G.parallelRepeat (m + l)).winProb σ
      = (FDist.iid G.q (m + l)).prob (fun q => G.rawRepeatWins (m + l) σ q) := by
        rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb]; rfl
    _ = ((FDist.iid G.q m).prod (FDist.iid G.q l)).prob
          (fun z => G.rawRepeatWins (m + l) σ (fun j => Sum.elim z.1 z.2 (e.symm j))) := by
        rw [FDist.iid_add G.q m l, FDist.prob_map_preimage]
    _ ≤ ((FDist.iid G.q m).prod (FDist.iid G.q l)).prob
          (fun z => ∀ i : Fin m, G.rawCoordinateWins (m + l) σ
            (fun j => Sum.elim z.1 z.2 (e.symm j)) (e (Sum.inl i))) := by
        refine FDist.prob_mono _ (fun z hz => ?_)
        intro i
        exact (G.rawRepeatWins_iff (m + l) σ _).mp hz (e (Sum.inl i))
    _ = ∑ v : Fin l → X × Y, ((FDist.iid G.q l).p v : ℝ) *
          (G.parallelRepeat m).winProb (sa v, sb v) := by
        rw [FDist.prob_prod_snd_decomp]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        congr 1
        rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb]
        exact FDist.prob_congr _ (fun u => hstep v u)
    _ ≤ (G.parallelRepeat m).value :=
        (G.parallelRepeat m).randomized_strategies_do_not_help (FDist.iid G.q l) sa sb

end AddLe

/-! ## Repetition commutes with relabelling -/

/-- Parallel repetition commutes with relabelling: repeating a relabelled game is the
coordinatewise relabelling of the repeated game. -/
theorem parallelRepeat_relabel {X' Y' A' B' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']
    (G : Game X Y A B) (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A ≃ A') (eb : B ≃ B') (n : ℕ) :
    (G.relabel ex ey ea eb).parallelRepeat n
      = (G.parallelRepeat n).relabel (Equiv.piCongrRight fun _ : Fin n => ex)
          (Equiv.piCongrRight fun _ : Fin n => ey) (Equiv.piCongrRight fun _ : Fin n => ea)
          (Equiv.piCongrRight fun _ : Fin n => eb) := by
  classical
  refine Game.ext_fields ?_ rfl
  show (FDist.iid ((G.relabel ex ey ea eb).q) n).map (fun q => (qx q, qy q))
      = ((FDist.iid G.q n).map (fun q => (qx q, qy q))).map
          (fun z => ((Equiv.piCongrRight fun _ : Fin n => ex).symm z.1,
            (Equiv.piCongrRight fun _ : Fin n => ey).symm z.2))
  rw [relabel_q, FDist.iid_map, FDist.map_map, FDist.map_map]
  rfl

/-- Relabelling does not change the value of a repeated game. -/
theorem value_parallelRepeat_relabel {X' Y' A' B' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']
    (G : Game X Y A B) [Nonempty A] [Nonempty B] [Nonempty A'] [Nonempty B']
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A ≃ A') (eb : B ≃ B') (n : ℕ) :
    ((G.relabel ex ey ea eb).parallelRepeat n).value = (G.parallelRepeat n).value := by
  classical
  rw [parallelRepeat_relabel, Game.value_relabel]

/-! ## Regrouping repetitions into blocks -/

/-- Read a `G^(r·n)` strategy as a `(G^n)^r` strategy.  This is the inverse of
`Game.flattenRepeatedStrategy`. -/
def unflattenRepeatedStrategy
    (r n : ℕ)
    (σ : Strategy (Fin (r * n) → X) (Fin (r * n) → Y)
      (Fin (r * n) → A) (Fin (r * n) → B)) :
    Strategy (Fin r → Fin n → X) (Fin r → Fin n → Y)
      (Fin r → Fin n → A) (Fin r → Fin n → B) :=
  (fun xss i j => σ.1 (finBlockEquiv r n X xss) (finProdFinEquiv (i, j)),
    fun yss i j => σ.2 (finBlockEquiv r n Y yss) (finProdFinEquiv (i, j)))

theorem rawRepeatWins_unflattenRepeatedStrategy_iff
    (G : Game X Y A B) (r n : ℕ)
    (σ : Strategy (Fin (r * n) → X) (Fin (r * n) → Y)
      (Fin (r * n) → A) (Fin (r * n) → B))
    (qss : Fin r → Fin n → X × Y) :
    G.rawRepeatWins (r * n) σ (finBlockEquiv r n (X × Y) qss) ↔
      (G.parallelRepeat n).rawRepeatWins r (unflattenRepeatedStrategy r n σ)
        (fun i => (qx (qss i), qy (qss i))) := by
  classical
  have hx : finBlockEquiv r n X (qx (fun i => (qx (qss i), qy (qss i))))
      = qx (finBlockEquiv r n (X × Y) qss) := by
    funext k
    simp [qx]
  have hy : finBlockEquiv r n Y (qy (fun i => (qx (qss i), qy (qss i))))
      = qy (finBlockEquiv r n (X × Y) qss) := by
    funext k
    simp [qy]
  rw [G.rawRepeatWins_iff, (G.parallelRepeat n).rawRepeatWins_iff]
  constructor
  · intro h i
    unfold rawCoordinateWins
    show ∀ j : Fin n, G.accept _ _ _ _
    intro j
    have hk := h (finProdFinEquiv (i, j))
    unfold rawCoordinateWins wins at hk
    simpa [unflattenRepeatedStrategy, qx, qy, hx, hy] using hk
  · intro h k
    have hi := h k.divNat
    unfold rawCoordinateWins wins parallelRepeat at hi
    have hj := hi k.modNat
    unfold rawCoordinateWins wins
    have hk : finProdFinEquiv (k.divNat, k.modNat) = k := finProdFinEquiv.apply_symm_apply k
    simpa [unflattenRepeatedStrategy, qx, qy, hx, hy, hk] using hj

theorem parallelRepeat_winProb_unflattenRepeatedStrategy
    (G : Game X Y A B) (r n : ℕ)
    (σ : Strategy (Fin (r * n) → X) (Fin (r * n) → Y)
      (Fin (r * n) → A) (Fin (r * n) → B)) :
    ((G.parallelRepeat n).parallelRepeat r).winProb (unflattenRepeatedStrategy r n σ) =
      (G.parallelRepeat (r * n)).winProb σ := by
  classical
  have hq : FDist.iid (G.parallelRepeat n).q r
      = (FDist.iid (FDist.iid G.q n) r).map
        (fun qss i => (qx (qss i), qy (qss i))) := by
    rw [FDist.iid_eq_pi, FDist.iid_eq_pi]
    rw [FDist.pi_map_pi (fun _ : Fin r => FDist.iid G.q n) (fun _ q => (qx q, qy q))]
    rfl
  calc ((G.parallelRepeat n).parallelRepeat r).winProb (unflattenRepeatedStrategy r n σ)
      = (FDist.iid (G.parallelRepeat n).q r).prob
          (fun Q => (G.parallelRepeat n).rawRepeatWins r
            (unflattenRepeatedStrategy r n σ) Q) := by
        rw [(G.parallelRepeat n).parallelRepeat_winProb_eq_rawRepeatWinProb]; rfl
    _ = (FDist.iid (FDist.iid G.q n) r).prob
          (fun qss => (G.parallelRepeat n).rawRepeatWins r
            (unflattenRepeatedStrategy r n σ) (fun i => (qx (qss i), qy (qss i)))) := by
        rw [hq, FDist.prob_map_preimage]
    _ = (FDist.iid (FDist.iid G.q n) r).prob
          (fun qss => G.rawRepeatWins (r * n) σ (finBlockEquiv r n (X × Y) qss)) := by
        exact FDist.prob_congr _ (fun qss =>
          (G.rawRepeatWins_unflattenRepeatedStrategy_iff r n σ qss).symm)
    _ = ((FDist.iid (FDist.iid G.q n) r).map (finBlockEquiv r n (X × Y))).prob
          (fun q => G.rawRepeatWins (r * n) σ q) := by
        rw [FDist.prob_map_preimage]
    _ = (FDist.iid G.q (r * n)).prob (fun q => G.rawRepeatWins (r * n) σ q) := by
        rw [FDist.iid_iid_flatten]
    _ = (G.parallelRepeat (r * n)).winProb σ := by
        rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb]; rfl

/-- **Regrouping repetitions into blocks does not decrease the value:**
`val(G^(r·n)) ≤ val((G^n)^r)`. -/
theorem parallelRepeat_mul_value_le
    (G : Game X Y A B) [Nonempty A] [Nonempty B] (r n : ℕ) :
    (G.parallelRepeat (r * n)).value ≤ ((G.parallelRepeat n).parallelRepeat r).value := by
  classical
  refine (G.parallelRepeat (r * n)).value_le_of_forall_strategy (fun σ => ?_)
  rw [← G.parallelRepeat_winProb_unflattenRepeatedStrategy r n σ]
  exact ((G.parallelRepeat n).parallelRepeat r).strategyValue_le_value _

/-! ## One coordinate of a non-identical product -/

open scoped Classical in
/-- **The single-coordinate bound for a product question law.**  For a repeated strategy played
against a product of (not necessarily identical) question laws, the probability of winning a fixed
coordinate is at most the value of the base game carrying that coordinate's law.

This is the non-i.i.d. generalization of
`Game.conditionedCoordinateWinProb_empty_le_value`, and it is what a "conditioned on the pattern of
critical coordinates" argument needs: conditioning a product on a coordinatewise event leaves a
product, but no longer an i.i.d. one. -/
theorem coordinateWinProb_pi_le_value {n : ℕ}
    (acc : X → Y → A → B → Prop) [Nonempty A] [Nonempty B]
    (κ : Fin n → FDist (X × Y))
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) (j : Fin n) :
    (FDist.pi κ).prob (fun q => acc (q j).1 (q j).2 (σ.1 (qx q) j) (σ.2 (qy q) j))
      ≤ (Game.mk (κ j) acc).value := by
  classical
  set G : Game X Y A B := Game.mk (κ j) acc with hG
  set xy0 : X × Y := Classical.choice (FDist.nonempty_of_fdist (κ j)) with hxy0
  set erased : FDist (Fin n → X × Y) :=
    (FDist.pi κ).map (fun q => Function.update q j xy0) with herased
  set sa : (Fin n → X × Y) → X → A := fun q x => σ.1 (Function.update (qx q) j x) j with hsa
  set sb : (Fin n → X × Y) → Y → B := fun q y => σ.2 (Function.update (qy q) j y) j with hsb
  set restore : ((Fin n → X × Y) × (X × Y)) → (Fin n → X × Y) :=
    fun z => Function.update z.1 j z.2 with hrestore
  have hsplit : (FDist.pi κ).map (fun q => (Function.update q j xy0, q j))
      = erased.prod (κ j) := FDist.pi_map_update_prod κ j xy0
  have key : (FDist.pi κ).prob
        (fun q => acc (q j).1 (q j).2 (σ.1 (qx q) j) (σ.2 (qy q) j))
      = ∑ q, (erased.p q : ℝ) * G.winProb (sa q, sb q) := by
    calc (FDist.pi κ).prob (fun q => acc (q j).1 (q j).2 (σ.1 (qx q) j) (σ.2 (qy q) j))
        = ((FDist.pi κ).map (fun q => (Function.update q j xy0, q j))).prob
            (fun z => acc (restore z j).1 (restore z j).2
              (σ.1 (qx (restore z)) j) (σ.2 (qy (restore z)) j)) := by
          rw [FDist.prob_map_preimage]
          refine FDist.prob_congr _ (fun q => ?_)
          rw [show restore (Function.update q j xy0, q j) = q by
            simp [hrestore]]
      _ = (erased.prod (κ j)).prob
            (fun z => acc (restore z j).1 (restore z j).2
              (σ.1 (qx (restore z)) j) (σ.2 (qy (restore z)) j)) := by rw [hsplit]
      _ = ∑ q, (erased.p q : ℝ) * G.winProb (sa q, sb q) := by
          unfold FDist.prod
          rw [FDist.prob_bind]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          congr 1
          rw [FDist.prob_map_preimage]
          unfold Game.winProb
          refine (κ j).prob_congr (fun xy => ?_)
          simp [hrestore, hsa, hsb, hG, Game.wins, qx_update, qy_update]
  rw [key]
  exact G.randomized_strategies_do_not_help erased sa sb

end Game

namespace ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Passing from a projection game to the general model commutes with parallel repetition. -/
theorem toGame_parallelRepeat (G : ProjectionGame X Y A B) (n : ℕ) :
    (G.parallelRepeat n).toGame = G.toGame.parallelRepeat n := by
  classical
  refine Game.ext_fields rfl ?_
  funext xs ys as bs
  exact propext ⟨fun h i => congrFun h i, fun h => funext h⟩

end ProjectionGame

end

end Games
