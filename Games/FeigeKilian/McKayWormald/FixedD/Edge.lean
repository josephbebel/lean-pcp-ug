import Games.FeigeKilian.McKayWormald.FixedD.Residual

/-!
# McKay--Wormald: a prescribed residual edge

Fix a simple graph `D` on `Fin n` (the double links). A clean residual graph is a simple graph `S`
disjoint from `D` with `deg_S v + 2 deg_D v = d` at every vertex
(`mckayWormaldCleanResidualGraph`). This file splits the clean residual graphs according to
whether they contain a prescribed edge `xx'`, and counts ordered edge incidences: summed over
ordered pairs `(x, x')`, the number of clean residual graphs containing `xx'` is the total number
times `n d - 4 |E(D)|`. This is used when comparing neighbouring residual profiles in Lemma 3.5 of
McKay and Wormald.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The clean residual graphs for `D` that contain the edge `xx'`. -/
def mckayWormaldCleanResidualGraphWithEdge {n d : ℕ}
    (D : SimpleGraph (Fin n)) (x x' : Fin n) :=
  {S : mckayWormaldCleanResidualGraph (d := d) D // S.1.Adj x x'}

/-- The clean residual graphs for `D` that do not contain the edge `xx'`. -/
def mckayWormaldCleanResidualGraphWithoutEdge {n d : ℕ}
    (D : SimpleGraph (Fin n)) (x x' : Fin n) :=
  {S : mckayWormaldCleanResidualGraph (d := d) D // ¬ S.1.Adj x x'}

noncomputable instance mckayWormaldCleanResidualGraphWithEdgeFintype
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n) :
    Fintype (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') := by
  classical
  unfold mckayWormaldCleanResidualGraphWithEdge
  infer_instance

noncomputable instance mckayWormaldCleanResidualGraphWithoutEdgeFintype
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n) :
    Fintype (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') := by
  classical
  unfold mckayWormaldCleanResidualGraphWithoutEdge
  infer_instance

/-- The clean residual graphs for `D` split into those containing the edge `xx'` and those
not containing it. -/
noncomputable def mckayWormaldCleanResidualGraph_edgePartitionEquiv
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n) :
    mckayWormaldCleanResidualGraph (d := d) D ≃
      mckayWormaldCleanResidualGraphWithEdge (d := d) D x x' ⊕
        mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x' := by
  let toFun :
      mckayWormaldCleanResidualGraph (d := d) D →
        mckayWormaldCleanResidualGraphWithEdge (d := d) D x x' ⊕
          mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x' :=
    fun S => if h : S.1.Adj x x' then Sum.inl ⟨S, h⟩ else Sum.inr ⟨S, h⟩
  let invFun :
      mckayWormaldCleanResidualGraphWithEdge (d := d) D x x' ⊕
        mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x' →
          mckayWormaldCleanResidualGraph (d := d) D :=
    Sum.elim (fun S => S.1) (fun S => S.1)
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := ?_
      right_inv := ?_ }
  · intro S
    by_cases h : S.1.Adj x x'
    · dsimp [toFun, invFun]
      rw [dite_eq_left h]
      change S = S
      rfl
    · dsimp [toFun, invFun]
      rw [dite_eq_right h]
      change S = S
      rfl
  · intro z
    cases z with
    | inl z =>
        dsimp [toFun, invFun]
        rw [dite_eq_left z.2]
        apply congrArg Sum.inl
        apply Subtype.ext
        rfl
    | inr z =>
        dsimp [toFun, invFun]
        rw [dite_eq_right z.2]
        apply congrArg Sum.inr
        apply Subtype.ext
        rfl

theorem mckayWormaldCleanResidualGraph_card_eq_withEdge_add_withoutEdge
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n) :
    Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) =
      Fintype.card (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') +
        Fintype.card (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') := by
  rw [Fintype.card_congr (mckayWormaldCleanResidualGraph_edgePartitionEquiv D x x')]
  simp

/-- Ordered edge incidences of the clean residual graphs for `D`: the sum over ordered pairs
`(x, x')` of the number of clean residual graphs containing `xx'` equals their total number times
`n d - 4 |E(D)|`, the number of ordered edges of each one. This normalizes the average over
prescribed edges taken before the McKay--Wormald estimate for neighbouring profiles is applied. -/
theorem mckayWormaldCleanResidualGraph_orderedEdge_incidence
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    ∑ e : Fin n × Fin n,
        Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2) =
      Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
        (n * d - 4 * D.edgeFinset.card) := by
  let A :=
    Σ e : Fin n × Fin n,
      mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2
  let B :=
    Σ S : mckayWormaldCleanResidualGraph (d := d) D,
      {e : Fin n × Fin n // S.1.Adj e.1 e.2}
  let e : A ≃ B :=
    { toFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      invFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      left_inv := by
        rintro ⟨e, S⟩
        rfl
      right_inv := by
        rintro ⟨S, e⟩
        rfl }
  have hcardA :
      Fintype.card A =
        ∑ e : Fin n × Fin n,
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2) := by
    rw [Fintype.card_sigma]
  have hcardB :
      Fintype.card B =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          Fintype.card {e : Fin n × Fin n // S.1.Adj e.1 e.2} := by
    rw [Fintype.card_sigma]
  have horderedAdjacency (G : SimpleGraph (Fin n)) :
      Fintype.card {e : Fin n × Fin n // G.Adj e.1 e.2} =
        2 * G.edgeFinset.card := by
    rw [Fintype.card_subtype]
    rw [← G.two_mul_card_edgeFinset]
  have hedge (S : mckayWormaldCleanResidualGraph (d := d) D) :
      2 * S.1.edgeFinset.card = n * d - 4 * D.edgeFinset.card := by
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
  calc
    ∑ e : Fin n × Fin n,
        Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2) =
        Fintype.card A := hcardA.symm
    _ = Fintype.card B := Fintype.card_congr e
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          Fintype.card {e : Fin n × Fin n // S.1.Adj e.1 e.2} := hcardB
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (n * d - 4 * D.edgeFinset.card) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [horderedAdjacency, hedge S]
    _ = Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
          (n * d - 4 * D.edgeFinset.card) := by
      simp

end
end
end Games.FeigeKilian
