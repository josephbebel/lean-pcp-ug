import Games.Fortification.TensorPower
import Games.General.Relabel

/-!
# The repetition bound on `Game.parallelRepeat`

`Games.Fortification.value_tensorPow_le` proves the repetition bound for robust bi-regular games
(Lemma 1.9 of Bhangale–Saptharishi–Varma–Venkat (BSVV), *On fortification of projection games*,
after Moshkovitz, *Parallel Repetition from Fortification*) for `tensorPow`, the `k`-fold
repetition built by iterating `Game.tensor` over the left-associated `PowType X k`.
The library's standard repetition, the one Rao's theorem is stated for, is
`Games.Game.parallelRepeat`, indexed by `Fin k → X`.

This file identifies the two, so the bound transfers (`value_parallelRepeat_le`).  The
identification is `parallelRepeat_eq`: `G^k` is `tensorPow G k` relabelled along
`(Fin k → X) ≃ PowType X k`, and `Game.value_relabel` says relabelling preserves the value.
-/

namespace Games.Fortification

open Games
open scoped BigOperators
open Probability

noncomputable section

universe u

/-! ## Two small pieces of API -/

/-- Two games with the same question law and the same acceptance relation are equal. -/
theorem Game.ext' {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G H : Game X Y A B} (hq : G.q = H.q)
    (hacc : ∀ x y a b, G.accept x y a b ↔ H.accept x y a b) : G = H := by
  cases G with
  | mk q accept =>
    cases H with
    | mk q' accept' =>
      simp only [Game.mk.injEq]
      refine ⟨hq, ?_⟩
      funext x y a b
      exact propext (hacc x y a b)

/-- On a one-point type there is only one distribution. -/
theorem FDist.eq_of_subsingleton {α : Type*} [Fintype α] [Subsingleton α] [Nonempty α]
    (μ ν : FDist α) : μ = ν := by
  classical
  refine FDist.ext ?_
  intro a
  have huniv : (Finset.univ : Finset α) = {a} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ a, fun b _ => Subsingleton.elim b a⟩
  have hμ := μ.mass_one
  have hν := ν.mass_one
  rw [huniv, Finset.sum_singleton] at hμ hν
  rw [hμ, hν]

/-! ## `(Fin k → X) ≃ PowType X k` -/

/-- The `k`-fold tuple type and the left-associated `k`-fold product are equivalent, by peeling
off the last coordinate. -/
def powEquiv (X : Type u) : (k : ℕ) → ((Fin k → X) ≃ PowType X k)
  | 0 =>
    { toFun := fun _ => PUnit.unit
      invFun := fun _ i => i.elim0
      left_inv := by
        intro xs
        funext i
        exact i.elim0
      right_inv := by
        intro p
        exact @Subsingleton.elim PUnit _ _ p }
  | k + 1 =>
    { toFun := fun xs => (powEquiv X k (fun i => xs i.castSucc), xs (Fin.last k))
      invFun := fun p => FDist.finSnoc ((powEquiv X k).symm p.1) p.2
      left_inv := by
        intro xs
        simp only [Equiv.symm_apply_apply]
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [FDist.finSnoc]
        · intro j
          simp
      right_inv := by
        intro p
        have h1 : (fun i : Fin k =>
            FDist.finSnoc ((powEquiv X k).symm p.1) p.2 i.castSucc) =
              (powEquiv X k).symm p.1 := by
          funext i
          simp
        have h2 : FDist.finSnoc ((powEquiv X k).symm p.1) p.2 (Fin.last k) = p.2 := by
          simp [FDist.finSnoc]
        show (powEquiv X k (fun i : Fin k =>
            FDist.finSnoc ((powEquiv X k).symm p.1) p.2 i.castSucc),
          FDist.finSnoc ((powEquiv X k).symm p.1) p.2 (Fin.last k)) = p
        rw [h1, h2, Equiv.apply_symm_apply]
        rfl }


@[simp]
theorem powEquiv_succ_apply {X : Type u} (k : ℕ) (xs : Fin (k + 1) → X) :
    powEquiv X (k + 1) xs = (powEquiv X k (fun i => xs i.castSucc), xs (Fin.last k)) := rfl

variable {X Y A B : Type u}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-! ## The question law -/

/-- **The question law of `tensorPow` is the pushforward of the repeated question law.** -/
theorem tensorPow_q (G : Game X Y A B) :
    ∀ k : ℕ, (tensorPow G k).q =
      (FDist.iid G.q k).map
        (fun q => (powEquiv X k (Game.qx q), powEquiv Y k (Game.qy q)))
  | 0 => FDist.eq_of_subsingleton _ _
  | k + 1 => by
      classical
      have hiid : FDist.iid G.q (k + 1) =
          ((FDist.iid G.q k).prod G.q).map (fun z => FDist.finSnoc z.1 z.2) := rfl
      -- Move the `map` on the left factor out of the product.
      have hprod :
          ((FDist.iid G.q k).map
              (fun q => (powEquiv X k (Game.qx q), powEquiv Y k (Game.qy q)))).prod G.q =
            ((FDist.iid G.q k).prod G.q).map
              (fun z => ((powEquiv X k (Game.qx z.1), powEquiv Y k (Game.qy z.1)), z.2)) := by
        have h := FDist.prod_map_pair (FDist.iid G.q k) G.q
          (fun q => (powEquiv X k (Game.qx q), powEquiv Y k (Game.qy q)))
          (id : X × Y → X × Y)
        rw [FDist.map_id] at h
        exact h.symm
      rw [tensorPow_succ, Game.tensor_q, tensorPow_q G k, hprod, FDist.map_map, hiid,
        FDist.map_map]
      -- The two composites agree pointwise.
      have hfun :
          (fun z : (Fin k → X × Y) × (X × Y) =>
              Game.tensorShuffle
                ((powEquiv X k (Game.qx z.1), powEquiv Y k (Game.qy z.1)), z.2)) =
            fun z : (Fin k → X × Y) × (X × Y) =>
              (powEquiv X (k + 1) (Game.qx (FDist.finSnoc z.1 z.2)),
                powEquiv Y (k + 1) (Game.qy (FDist.finSnoc z.1 z.2))) := by
        funext z
        have hlast : FDist.finSnoc z.1 z.2 (Fin.last k) = z.2 := by
          simp [FDist.finSnoc]
        show ((powEquiv X k (Game.qx z.1), z.2.1), (powEquiv Y k (Game.qy z.1), z.2.2)) = _
        rw [powEquiv_succ_apply, powEquiv_succ_apply]
        unfold Game.qx Game.qy
        simp only [FDist.finSnoc_castSucc, hlast]
        rfl
      rw [hfun]
      rfl

/-! ## The acceptance predicate -/

/-- **The acceptance predicate of `tensorPow` is the repeated one.** -/
theorem tensorPow_accept (G : Game X Y A B) :
    ∀ (k : ℕ) (xs : Fin k → X) (ys : Fin k → Y) (as : Fin k → A) (bs : Fin k → B),
      (tensorPow G k).accept (powEquiv X k xs) (powEquiv Y k ys)
          (powEquiv A k as) (powEquiv B k bs) ↔
        ∀ i, G.accept (xs i) (ys i) (as i) (bs i)
  | 0, _, _, _, _ => by
      constructor
      · intro _ i
        exact i.elim0
      · intro _
        trivial
  | k + 1, xs, ys, as, bs => by
      show ((tensorPow G k).accept _ _ _ _ ∧ G.accept _ _ _ _) ↔ _
      rw [Fin.forall_fin_succ' (P := fun i => G.accept (xs i) (ys i) (as i) (bs i))]
      exact and_congr
        (tensorPow_accept G k (fun i => xs i.castSucc) (fun i => ys i.castSucc)
          (fun i => as i.castSucc) (fun i => bs i.castSucc)) Iff.rfl

/-! ## The identification -/

/-- **`G^k` is `tensorPow G k` relabelled.** -/
theorem parallelRepeat_eq (G : Game X Y A B) (k : ℕ) :
    G.parallelRepeat k =
      (tensorPow G k).relabel (powEquiv X k) (powEquiv Y k)
        (powEquiv A k).symm (powEquiv B k).symm := by
  classical
  refine Game.ext' ?_ ?_
  · rw [Game.relabel_q, tensorPow_q G k, FDist.map_map]
    show (FDist.iid G.q k).map (fun q => (Game.qx q, Game.qy q)) = _
    have hfun :
        (fun q : Fin k → X × Y => (Game.qx q, Game.qy q)) =
          fun q : Fin k → X × Y =>
            ((powEquiv X k).symm (powEquiv X k (Game.qx q)),
              (powEquiv Y k).symm (powEquiv Y k (Game.qy q))) := by
      funext q
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hfun]
  · intro xs ys as bs
    show _ ↔ (tensorPow G k).accept (powEquiv X k xs) (powEquiv Y k ys)
      (powEquiv A k as) (powEquiv B k bs)
    exact (tensorPow_accept G k xs ys as bs).symm

/-- **Relabelling preserves the value, so the two repetitions have the same value.** -/
theorem value_parallelRepeat_eq (G : Game X Y A B) [Nonempty A] [Nonempty B] (k : ℕ) :
    (G.parallelRepeat k).value = (tensorPow G k).value := by
  rw [parallelRepeat_eq G k, Game.value_relabel]

/-- **The repetition bound for robust bi-regular games, for `Game.parallelRepeat`** (BSVV
Lemma 1.9, after Moshkovitz).

If `G` is bi-regular and `(δ, ε)`-robust, with `0 ≤ δ, ε, d` and
`δ · |A|^j · |B|^j ≤ d` for every `j`, then `val(G^k) ≤ (val(G) + ε)^k + k · d`.  The paper's
form has `k · ε`, under the hypothesis `2δ|A × B|^(k-1) ≤ ε`. -/
theorem value_parallelRepeat_le (G : Game X Y A B)
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {δ ε d : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (hbi : G.IsBiregular) (hrob : G.IsRobust δ ε)
    (hstep : ∀ j : ℕ, δ * (((Fintype.card A : ℝ)) ^ j * ((Fintype.card B : ℝ)) ^ j) ≤ d)
    (k : ℕ) :
    (G.parallelRepeat k).value ≤ (G.value + ε) ^ k + k * d := by
  rw [value_parallelRepeat_eq G k]
  exact value_tensorPow_le G hδ hε hd hbi hrob hstep k

end

end Games.Fortification
