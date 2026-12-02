import Codes.Spielman.ExplicitEnumeration
import Codes.Spielman.FixedStrongLabel

/-! Count globally ranked strong-expander edges using a source vertex and a fixed increment. -/

namespace Codes.Spielman

open PCP.DinurReingold PCP.DinurReingold.CodeAssembly
open PCP.DinurReingold.FiberSeparatedPower
open scoped Classical

noncomputable section

local instance (m : ℕ) : DecidableRel (fiberGraph (strongFiberLabel m)).Adj :=
  Classical.decRel _

noncomputable def strongIncrementEndpoint (m : ℕ) (x : MGGLift.LVtx m × StrongFiber)
    (h : {h : StrongFiber // h ≠ 0}) : MGGLift.LVtx m × StrongFiber :=
  (wordPerm (mggPP m) (fixedStrongIncrementWord h) x.1, x.2 + h.val)

theorem strongIncrementEndpoint_injective (m : ℕ) (x : MGGLift.LVtx m × StrongFiber) :
    Function.Injective (strongIncrementEndpoint m x) := by
  intro a b h
  apply Subtype.ext
  exact add_left_cancel (congrArg Prod.snd h)

/-- For one edge key threshold, count exactly the increments that produce strictly increasing
endpoint keys below it. Every edge contributes once. -/
noncomputable def strongIncrementEdgePrefix (m : ℕ) [NeZero m] (limit : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : (MGGLift.LVtx m × StrongFiber) × {h : StrongFiber // h ≠ 0} =>
    let a := strongVertexKey m p.1
    let b := strongVertexKey m (strongIncrementEndpoint m p.1 p.2)
    a < b ∧ strongEdgeKeyRadix m * a + b < limit).card

theorem strongIncrementEdgePrefix_eq (m : ℕ) [NeZero m] (limit : ℕ) :
    strongIncrementEdgePrefix m limit =
      (Finset.univ.filter fun p : (MGGLift.LVtx m × StrongFiber) × (MGGLift.LVtx m × StrongFiber) =>
        (fiberGraph (strongFiberLabel m)).Adj p.1 p.2 ∧
        strongVertexKey m p.1 < strongVertexKey m p.2 ∧
        strongEdgeKeyRadix m * strongVertexKey m p.1 + strongVertexKey m p.2 < limit).card := by
  classical
  unfold strongIncrementEdgePrefix
  apply Finset.card_bij (fun p _ => (p.1, strongIncrementEndpoint m p.1 p.2))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨(strongFiberGraph_adj_iff_fixedIncrement m _ _).mpr ⟨p.2, rfl⟩, hp⟩
  · rintro ⟨x, a⟩ _ ⟨y, b⟩ _ h
    cases (congrArg Prod.fst h)
    exact Prod.ext rfl (strongIncrementEndpoint_injective m x (congrArg Prod.snd h))
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨h, rfl⟩ := (strongFiberGraph_adj_iff_fixedIncrement m x y).mp hp.1
    exact ⟨(x, h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩

theorem natRank_strongOrientedEdgeKey_eq_incrementPrefix (m : ℕ) [NeZero m]
    (e : OrientedEdges (fiberGraph (strongFiberLabel m))) :
    natRank (orientedEdgeKey (fiberGraph (strongFiberLabel m)) (strongVertexKey m)
      (strongEdgeKeyRadix m)) e =
      strongIncrementEdgePrefix m
        (orientedEdgeKey (fiberGraph (strongFiberLabel m)) (strongVertexKey m)
          (strongEdgeKeyRadix m) e) := by
  classical
  rw [natRank_orientedEdgeKey _ (strongVertexKey_injective m) (strongVertexKey_lt_edgeRadix m),
    strongIncrementEdgePrefix_eq]

/-- The affine rows act on the two modular coordinates; the remaining coordinate shifts by
a fixed element of `ZMod 5`. -/
def strongAffineAction (a b : ℤ × ℤ × ℤ) (z : ZMod 5) {m : ℕ}
    (v : MGGLift.LVtx m) : MGGLift.LVtx m :=
  (a.1 * v.1 + a.2.1 * v.2.1 + a.2.2,
    b.1 * v.1 + b.2.1 * v.2.1 + b.2.2, v.2.2 + z)

theorem exists_strongAffineAction_list (letters : List (Fin 8)) :
    ∃ (a b : ℤ × ℤ × ℤ) (z : ZMod 5), ∀ (m : ℕ) (v : MGGLift.LVtx m),
      ((letters.map fun i => (mggPP m).U i).prod) v = strongAffineAction a b z v := by
  induction letters with
  | nil =>
    exact ⟨(1, 0, 0), (0, 1, 0), 0, fun _ _ => by simp [strongAffineAction]⟩
  | cons i letters ih =>
    obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, z, h⟩ := ih
    have step (m : ℕ) (v : MGGLift.LVtx m) :
        (((i :: letters).map fun j => (mggPP m).U j).prod) v =
          MGGLift.nbr i (strongAffineAction (a, b, c) (d, e, f) z v) := by
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, h]
      rfl
    fin_cases i
    · refine ⟨(a+2*d, b+2*e, c+2*f), (d,e,f), z+1, fun m v => ?_⟩
      rw [step]
      simp [MGGLift.nbr, strongAffineAction, Prod.ext_iff]
      constructor <;> ring
    · refine ⟨(a+2*d, b+2*e, c+2*f+1), (d,e,f), z+1, fun m v => ?_⟩
      rw [step]
      simp [MGGLift.nbr, strongAffineAction, Prod.ext_iff]
      constructor <;> ring
    · refine ⟨(a-2*d, b-2*e, c-2*f), (d,e,f), z-1, fun m v => ?_⟩
      rw [step]; simp [MGGLift.nbr, strongAffineAction, Prod.ext_iff]; constructor <;> ring
    · refine ⟨(a-2*d, b-2*e, c-2*f-1), (d,e,f), z-1, fun m v => ?_⟩
      rw [step]; simp [MGGLift.nbr, strongAffineAction, Prod.ext_iff]; constructor <;> ring
    · refine ⟨(a,b,c), (d+2*a, e+2*b, f+2*c), z+2, fun m v => ?_⟩
      rw [step]
      simp [MGGLift.nbr, strongAffineAction, Prod.ext_iff]
      constructor <;> ring
    · refine ⟨(a,b,c), (d+2*a, e+2*b, f+2*c+1), z+2, fun m v => ?_⟩
      rw [step]
      simp [MGGLift.nbr, strongAffineAction, Prod.ext_iff]
      constructor <;> ring
    · refine ⟨(a,b,c), (d-2*a, e-2*b, f-2*c), z-2, fun m v => ?_⟩
      rw [step]; simp [MGGLift.nbr, strongAffineAction, Prod.ext_iff]; constructor <;> ring
    · refine ⟨(a,b,c), (d-2*a, e-2*b, f-2*c-1), z-2, fun m v => ?_⟩
      rw [step]; simp [MGGLift.nbr, strongAffineAction, Prod.ext_iff]; constructor <;> ring

theorem exists_strongAffineAction_increment (h : {h : StrongFiber // h ≠ 0}) :
    ∃ (a b : ℤ × ℤ × ℤ) (z : ZMod 5),
      ∀ (m : ℕ) (x : MGGLift.LVtx m × StrongFiber),
        strongIncrementEndpoint m x h = (strongAffineAction a b z x.1, x.2 + h.val) := by
  obtain ⟨a, b, z, hword⟩ := exists_strongAffineAction_list (List.ofFn (fixedStrongIncrementWord h))
  refine ⟨a, b, z, fun m x => ?_⟩
  have hp : wordPerm (mggPP m) (fixedStrongIncrementWord h) =
      ((List.ofFn (fixedStrongIncrementWord h)).map fun i => (mggPP m).U i).prod := by
    rw [List.map_ofFn]
    rfl
  rw [strongIncrementEndpoint, hp, hword]

theorem strongAffineRow_val {m : ℕ} [NeZero m] (a b c : ℤ) (x y : ZMod m) :
    ((a * x + b * y + c : ZMod m).val : ℤ) =
      (a * x.val + b * y.val + c) % m := by
  have h : ((a * x.val + b * y.val + c : ℤ) : ZMod m) = a * x + b * y + c := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← h, ZMod.val_intCast]

/-- A modular affine row with fixed coefficients has only a constant number of quotient cases
over the whole square. Each case replaces the modular coordinate by an affine integer row. -/
theorem strongAffineRow_quotient (a b c x y m : ℤ)
    (hm : 0 < m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) :
    ∃! q : ℤ, -(|a| + |b| + |c|) ≤ q ∧ q ≤ |a| + |b| + |c| ∧
      0 ≤ a * x + b * y + c - q * m ∧ a * x + b * y + c - q * m < m := by
  let s := a * x + b * y + c
  let B := |a| + |b| + |c|
  have hax : |a * x| ≤ |a| * m := by
    rw [abs_mul, abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg a)
  have hby : |b * y| ≤ |b| * m := by
    rw [abs_mul, abs_of_nonneg hy.1]
    exact mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg b)
  have hc : |c| ≤ |c| * m := by
    simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ m by omega) (abs_nonneg c)
  have h₁ : |s| ≤ |a * x + b * y| + |c| := abs_add_le (a * x + b * y) c
  have h₂ : |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le (a * x) (b * y)
  have hdist : |a| * m + |b| * m + |c| * m = B * m := by unfold B; ring
  have htop : |s| ≤ B * m := by omega
  change ∃! q : ℤ, -B ≤ q ∧ q ≤ B ∧ 0 ≤ s - q * m ∧ s - q * m < m
  have hrem : s - s / m * m = s % m := by linarith [Int.ediv_mul_add_emod s m]
  refine ⟨s / m, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply (Int.le_ediv_iff_mul_le hm).mpr
    simpa only [neg_mul] using (abs_le.mp htop).1
  · have h := (abs_le.mp htop).2
    have hstep := (Int.ediv_lt_iff_lt_mul hm).mpr (show s < (B + 1) * m by
      rw [add_mul, one_mul]; omega)
    omega
  · rw [hrem]
    exact Int.emod_nonneg s hm.ne'
  · rw [hrem]
    exact Int.emod_lt_of_pos s hm
  · intro q hq
    have h₁ : q ≤ s / m := (Int.le_ediv_iff_mul_le hm).mpr (by
      have := hq.2.2.1
      omega)
    have h₂ : s / m < q + 1 := (Int.ediv_lt_iff_lt_mul hm).mpr (by
      rw [add_mul, one_mul]
      have := hq.2.2.2
      omega)
    omega

end

end Codes.Spielman
