import Games.FeigeKilian.McKayWormald.FixedD.Fiber

/-!
# McKay–Wormald: the fixed-`D` residual profile

After conditioning on the double-link graph `D(P)`, the remaining single-link graph `S` ranges
over the simple graphs disjoint from `D` with `deg_S(v) + 2 deg_D(v) = d` at every cell; these
are the objects counted in Lemmas 3.3–3.5 of McKay–Wormald. This file proves that, for a class
with no loops, no triple links and `|E(D)|` double links, the fixed-`D` fiber satisfies
`|fiber| · 2^|E(D)| = #{such S} · (d!)^n`. The ratio between neighbouring fibers needed for the
asymptotic lemma is not assumed here.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The residual graphs compatible with a fixed double-link graph `D`: simple graphs `S`
disjoint from `D` with `deg_S(v) + 2 deg_D(v) = d` at every cell. -/
def mckayWormaldCleanResidualGraph {n d : ℕ} (D : SimpleGraph (Fin n)) :=
  {S : SimpleGraph (Fin n) //
    Disjoint D S ∧ ∀ v : Fin n, S.degree v + 2 * D.degree v = d}

noncomputable instance mckayWormaldCleanResidualGraphFintype
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    Fintype (mckayWormaldCleanResidualGraph (d := d) D) := by
  classical
  unfold mckayWormaldCleanResidualGraph
  infer_instance

/-- For a class with no loops and no triple links, the coloured fixed-`D` fiber split by all
simple graphs `S` is equivalent to the one split by compatible residual graphs only. -/
noncomputable def mckayWormaldDSColoredFiberResidualEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (Σ S : SimpleGraph (Fin n), mckayWormaldDSColoredFiber i D S) ≃
      (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSColoredFiber i D S.1) := by
  let toFun :
      (Σ S : SimpleGraph (Fin n), mckayWormaldDSColoredFiber i D S) →
        (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSColoredFiber i D S.1) :=
    fun z =>
      ⟨⟨z.1,
          mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D z.1 z.2.1,
          fun v =>
            mckayWormaldDoubleLinkSingleLinkFiber_degree_profile
              i D z.1 hiell hit z.2.1 v⟩,
        z.2⟩
  let invFun :
      (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSColoredFiber i D S.1) →
        (Σ S : SimpleGraph (Fin n), mckayWormaldDSColoredFiber i D S) :=
    fun z => ⟨z.1.1, z.2⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    cases z
    rfl
  · intro z
    cases z
    rfl

set_option maxHeartbeats 1000000 in
/-- For a class with no loops, no triple links and `|E(D)|` double links,
`|fiber(i, D)| · 2^|E(D)|` equals the number of compatible residual graphs times `(d!)^n`. -/
theorem mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    Fintype.card (mckayWormaldDoubleLinkFiber i D) * 2 ^ D.edgeFinset.card =
      Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
        (Nat.factorial d)^n := by
  let Eall :=
    Σ S : SimpleGraph (Fin n), mckayWormaldDSColoredFiber i D S
  let Eres :=
    Σ S : mckayWormaldCleanResidualGraph (d := d) D,
      mckayWormaldDSColoredFiber i D S.1
  calc
    Fintype.card (mckayWormaldDoubleLinkFiber i D) * 2 ^ D.edgeFinset.card =
        (∑ S : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S)) *
          2 ^ D.edgeFinset.card := by
      rw [mckayWormaldDoubleLinkFiber_card_eq_sum_singleLinkFibers]
    _ = ∑ S : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) *
            2 ^ D.edgeFinset.card := by
      rw [Finset.sum_mul]
    _ = ∑ S : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDSColoredFiber i D S) := by
      apply Finset.sum_congr rfl
      intro S hS
      exact (mckayWormaldDSColoredFiber_card_eq i D S).symm
    _ = Fintype.card Eall := by
      unfold Eall
      rw [Fintype.card_sigma]
    _ = Fintype.card Eres := by
      exact Fintype.card_congr
        (mckayWormaldDSColoredFiberResidualEquiv i D hiell hit)
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          Fintype.card (mckayWormaldDSColoredFiber i D S.1) := by
      unfold Eres
      rw [Fintype.card_sigma]
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (Nat.factorial d)^n := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSColoredFiber_card_eq_factorial_pow
        i D S.1 hiell hidouble hit S.2.1 S.2.2
    _ = Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
          (Nat.factorial d)^n := by
      simp

/-- A compatible residual graph has `2 |E(S)| + 4 |E(D)| = n d`. This fixes the parameter `M`
of the McKay–Wormald neighbouring-profile estimate. -/
theorem mckayWormaldCleanResidualGraph_total_edges
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (S : mckayWormaldCleanResidualGraph (d := d) D) :
    2 * S.1.edgeFinset.card + 4 * D.edgeFinset.card = n * d := by
  have hprofile :
      (∑ v : Fin n, S.1.degree v) + 2 * (∑ v : Fin n, D.degree v) =
        n * d := by
    calc
      (∑ v : Fin n, S.1.degree v) + 2 * (∑ v : Fin n, D.degree v) =
          ∑ v : Fin n, (S.1.degree v + 2 * D.degree v) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ _v : Fin n, d := by
        apply Finset.sum_congr rfl
        intro v hv
        exact S.2.2 v
      _ = n * d := by simp
  have hS := S.1.sum_degrees_eq_twice_card_edges
  have hD := D.sum_degrees_eq_twice_card_edges
  omega

end
end
end Games.FeigeKilian
