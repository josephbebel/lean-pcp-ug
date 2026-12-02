import Codes.Spielman.StrongRank

/-! Lexicographic digit tests for the strong-expander edge count. -/

namespace Codes.Spielman

open PCP.DinurReingold
open PCP.DinurReingold.CodeAssembly PCP.DinurReingold.FiberSeparatedPower

theorem mul_add_lt_iff_digits {r a b x y : ℕ} (hx : x < r) (hy : y < r) :
    r * a + x < r * b + y ↔ a < b ∨ a = b ∧ x < y := by
  have step {a b x y : ℕ} (h : a < b) (hx : x < r) : r * a + x < r * b + y := by
    have hmul := Nat.mul_le_mul_left r (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
    omega
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [hab, step hab hx]
  · simp
  · have hn : ¬ r * a + x < r * b + y := not_lt_of_gt (step hba hy)
    simp [hn, hba.not_gt, hba.ne']

theorem lvtxKey_lt_iff_digits {m : ℕ} [NeZero m] (a b : MGGLift.LVtx m) :
    lvtxKey m a < lvtxKey m b ↔
      a.1.val < b.1.val ∨ a.1.val = b.1.val ∧
        (a.2.1.val < b.2.1.val ∨ a.2.1.val = b.2.1.val ∧ a.2.2.val < b.2.2.val) := by
  have ha := ZMod.val_lt a.2.2
  have hb := ZMod.val_lt b.2.2
  rw [lvtxKey, lvtxKey, lvtxEnum_apply_val, lvtxEnum_apply_val]
  have hp (v : MGGLift.LVtx m) :
      v.2.2.val + 5 * v.2.1.val + 5 * m * v.1.val =
        5 * (m * v.1.val + v.2.1.val) + v.2.2.val := by ring
  rw [hp, hp, mul_add_lt_iff_digits ha hb,
    mul_add_lt_iff_digits (ZMod.val_lt a.2.1) (ZMod.val_lt b.2.1)]
  have heq : m * a.1.val + a.2.1.val = m * b.1.val + b.2.1.val ↔
      a.1.val = b.1.val ∧ a.2.1.val = b.2.1.val :=
    ⟨digits_eq_of_mul_add_eq (ZMod.val_lt a.2.1) (ZMod.val_lt b.2.1), by
      rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]⟩
  rw [heq]
  tauto

theorem strongVertexKey_lt_iff_digits {m : ℕ} [NeZero m]
    (a b : MGGLift.LVtx m × StrongFiber) :
    strongVertexKey m a < strongVertexKey m b ↔
      a.1.1.val < b.1.1.val ∨ a.1.1.val = b.1.1.val ∧
        (a.1.2.1.val < b.1.2.1.val ∨ a.1.2.1.val = b.1.2.1.val ∧
          (a.1.2.2.val < b.1.2.2.val ∨ a.1.2.2.val = b.1.2.2.val ∧
            strongFiberKey a.2 < strongFiberKey b.2)) := by
  rw [strongVertexKey_eq, strongVertexKey_eq, Nat.add_comm (strongFiberKey a.2),
    Nat.add_comm (strongFiberKey b.2),
    mul_add_lt_iff_digits (strongFiberKey_lt a.2) (strongFiberKey_lt b.2), lvtxKey_lt_iff_digits]
  have heq : lvtxKey m a.1 = lvtxKey m b.1 ↔ a.1.1.val = b.1.1.val ∧
      a.1.2.1.val = b.1.2.1.val ∧ a.1.2.2.val = b.1.2.2.val := by
    constructor
    · intro h
      rw [lvtxKey_injective m h]
      simp
    · rintro ⟨h₁, h₂, h₃⟩
      unfold lvtxKey
      simp only [lvtxEnum_apply_val, h₁, h₂, h₃]
  rw [heq]
  tauto

theorem strongPackedEdgeKey_lt_iff_digits {m : ℕ} [NeZero m]
    (a b : MGGLift.LVtx m × StrongFiber) (limit : ℕ) :
    strongEdgeKeyRadix m * strongVertexKey m a + strongVertexKey m b < limit ↔
      strongVertexKey m a < limit / strongEdgeKeyRadix m ∨
        strongVertexKey m a = limit / strongEdgeKeyRadix m ∧
          strongVertexKey m b < limit % strongEdgeKeyRadix m := by
  have hr : 0 < strongEdgeKeyRadix m := (Nat.zero_le _).trans_lt (strongVertexKey_lt_edgeRadix m b)
  conv_lhs => rhs; rw [← Nat.div_add_mod limit (strongEdgeKeyRadix m)]
  exact mul_add_lt_iff_digits (strongVertexKey_lt_edgeRadix m b) (Nat.mod_lt _ hr)

noncomputable section

open scoped Classical

local instance (m : ℕ) : DecidableRel (fiberGraph (strongFiberLabel m)).Adj :=
  Classical.decRel _

theorem strongIncrementEndpoint_adj (m : ℕ) (x : MGGLift.LVtx m × StrongFiber)
    (h : {h : StrongFiber // h ≠ 0}) :
    (fiberGraph (strongFiberLabel m)).Adj x (strongIncrementEndpoint m x h) :=
  (strongFiberGraph_adj_iff_fixedIncrement m _ _).mpr ⟨h, rfl⟩

noncomputable def strongIncrementIncident (m : ℕ) (hm : 2 ≤ m) [NeZero m]
    (x : (strongExpanderGraphAtMul m hm).V) :
    {h : StrongFiber // h ≠ 0} ≃ incidentEdges (strongExpanderGraphAtMul m hm) x := by
  let e : {h : StrongFiber // h ≠ 0} ≃ {y // (fiberGraph (strongFiberLabel m)).Adj x y} :=
    Equiv.ofBijective (fun h => ⟨strongIncrementEndpoint m x h, strongIncrementEndpoint_adj m x h⟩)
      ⟨fun _ _ h => strongIncrementEndpoint_injective m x (congrArg Subtype.val h), by
        rintro ⟨y, hy⟩
        obtain ⟨h, rfl⟩ := (strongFiberGraph_adj_iff_fixedIncrement m _ _).mp hy
        exact ⟨h, rfl⟩⟩
  exact e.trans (incidenceEquiv (fiberGraph (strongFiberLabel m)) x)

theorem strongIncrementIncident_val (m : ℕ) (hm : 2 ≤ m) [NeZero m]
    (x : (strongExpanderGraphAtMul m hm).V) (h : {h : StrongFiber // h ≠ 0}) :
    (strongIncrementIncident m hm x h).val =
      orient (fiberGraph (strongFiberLabel m)) (strongIncrementEndpoint_adj m x h) := rfl

noncomputable def strongIncrementIncidentKey (m : ℕ) [NeZero m]
    (x : MGGLift.LVtx m × StrongFiber) (h : {h : StrongFiber // h ≠ 0}) : ℕ :=
  let a := strongVertexKey m x
  let b := strongVertexKey m (strongIncrementEndpoint m x h)
  strongEdgeKeyRadix m * min a b + max a b

theorem strongIncrementIncidentKey_eq (m : ℕ) (hm : 2 ≤ m) [NeZero m]
    (x : (strongExpanderGraphAtMul m hm).V) (h : {h : StrongFiber // h ≠ 0}) :
    (strongKeyEnumerationMul m hm).edgeKey (strongIncrementIncident m hm x h).val =
      strongIncrementIncidentKey m x h := by
  rw [strongIncrementIncident_val]
  change orientedEdgeKey (fiberGraph (strongFiberLabel m)) (strongVertexKey m)
      (strongEdgeKeyRadix m) (orient _ (strongIncrementEndpoint_adj m x h)) = _
  unfold orientedEdgeKey strongIncrementIncidentKey orient
  split_ifs <;> simp [min_comm, max_comm]

theorem strongTannerNeighborhood_eq_prefix (m : ℕ) (hm : 2 ≤ m) [NeZero m] {M : ℕ}
    (hE : Fintype.card (strongExpanderGraphAtMul m hm).E = M)
    (v : Fin (5 * strongFiberQ * m ^ 2)) (i : Fin strongFiberDegree)
    (h : {h : StrongFiber // h ≠ 0})
    (hi : natRank (strongIncrementIncidentKey m ((strongKeyEnumerationMul m hm).vertexOfFin v))
      h = i.val) :
    (((strongKeyEnumerationMul m hm).orderedTannerGraph hE).neighborhood v i).val =
      strongIncrementEdgePrefix m
        (strongIncrementIncidentKey m ((strongKeyEnumerationMul m hm).vertexOfFin v) h) := by
  let K := strongKeyEnumerationMul m hm
  let x := K.vertexOfFin v
  let E := strongIncrementIncident m hm x
  have hkeys (a : {h : StrongFiber // h ≠ 0}) :
      K.edgeKey (E a).val = strongIncrementIncidentKey m x a :=
    strongIncrementIncidentKey_eq m hm x a
  have hlocal : K.keyIncident x i = E h := by
    apply (K.keyIncident_eq_iff x i _).2
    rw [← hi]
    unfold natRank
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (E.symm.subtypeEquiv fun e => by
      rw [← hkeys (E.symm e), E.apply_symm_apply, ← hkeys h])
  rw [K.orderedTannerGraph_neighborhood, K.edgeToFin_val, hlocal]
  rw [← hkeys h]
  exact natRank_strongOrientedEdgeKey_eq_incrementPrefix m (E h).val

end

end Codes.Spielman
