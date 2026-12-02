import UniqueGames.DKKMS.Reduction.ThreeLin
import UniqueGames.KMS.Encoding.CopySource

/-!
# UniqueGames.KMS: coordinate-swapped explicit source copy

The streaming source-copy phase emits each row in variable-major order: a source variable `i` is
followed by all copy-block coordinates `q`.  The original executable table used the opposite
flattening on its variable coordinate.  This leaf gives the paper-faithful coordinate interface
for the stream, with variables `Fin (n * r)` decoded as `(i,q)` and equations `Fin (r * m)`
decoded as `(q,e)`.  It proves the raw 3-variable, thinness, and degree promises by transporting
the semantic disjoint copy through the explicit coordinate map.  The old row-major table remains
available; no byte equality between the two encodings is asserted here.
-/

namespace UniqueGames.KMS
namespace ExecutableSourceEncoding
namespace Raw

open Classical
open UniqueGames.DKKMS
open UniqueGames.DKKMS.ThreeLin
open SourceBlowup
open scoped BigOperators

noncomputable section

/-- The source table whose variable wire uses `(i,q)` (variable-major) coordinates. -/
def disjointCopySourceTableVariableMajor (r : ℕ) (I : BundledThreeLin) :
    SourceTable (I.n * r) (r * I.m) :=
  { vars := fun e i =>
      let pe := (finProdFinEquiv (m := r) (n := I.m)).symm e
      let pi := (finProdFinEquiv (m := I.n) (n := r)).symm i
      decide (pe.1 = pi.2 ∧ pi.1 ∈ I.inst.vars pe.2)
    rhs := fun e =>
      boolF2Equiv.symm (I.inst.rhs
        ((finProdFinEquiv (m := r) (n := I.m)).symm e).2) }

/-- One row's variable finset is the semantic copied row under `(q,i) ↦ (i,q)`. -/
theorem disjointCopySourceTableVariableMajor_varsFinset (r : ℕ) (I : BundledThreeLin)
    (e : Fin (r * I.m)) :
    sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e =
      ((disjointCopy r I.inst).vars
          ((finProdFinEquiv (m := r) (n := I.m)).symm e)).image
        (fun z => finProdFinEquiv (m := I.n) (n := r) (z.2, z.1)) := by
  ext i
  let pe : Fin r × Fin I.m := (finProdFinEquiv (m := r) (n := I.m)).symm e
  let pi : Fin I.n × Fin r := (finProdFinEquiv (m := I.n) (n := r)).symm i
  constructor
  · intro hi
    have hi' : decide (pe.1 = pi.2 ∧ pi.1 ∈ I.inst.vars pe.2) = true := by
      simpa [sourceTableVarsFinset, disjointCopySourceTableVariableMajor, pe, pi] using hi
    have hcond := of_decide_eq_true hi'
    refine Finset.mem_image.mpr ⟨(pe.1, pi.1), ?_, ?_⟩
    · exact mem_disjointCopy_vars_iff.mpr ⟨rfl, hcond.2⟩
    · have hp : (pi.1, pe.1) = pi := Prod.ext rfl hcond.1
      exact congrArg (finProdFinEquiv (m := I.n) (n := r)) hp |>.trans
        (Equiv.apply_symm_apply _ _)
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨a, ha, hia⟩
    have ha' := mem_disjointCopy_vars_iff.mp ha
    have hpair : pi = (a.2, a.1) := by
      apply (finProdFinEquiv (m := I.n) (n := r)).injective
      exact (Equiv.apply_symm_apply _ _).trans hia.symm
    have hcond : pe.1 = pi.2 ∧ pi.1 ∈ I.inst.vars pe.2 := by
      rw [hpair]
      simpa [pe] using ⟨ha'.1, ha'.2⟩
    have hi_repr : i = finProdFinEquiv pi :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hi_repr]
    have hdec : decide (pe.1 = pi.2 ∧ pi.1 ∈ I.inst.vars pe.2) = true := by
      simp [hcond]
    simpa [sourceTableVarsFinset, disjointCopySourceTableVariableMajor, pe, pi] using hdec

theorem disjointCopySourceTableVariableMajor_rhs (r : ℕ) (I : BundledThreeLin)
    (e : Fin (r * I.m)) :
    boolF2Equiv ((disjointCopySourceTableVariableMajor r I).rhs e) =
      (disjointCopy r I.inst).rhs
        ((finProdFinEquiv (m := r) (n := I.m)).symm e) := by
  simp [disjointCopySourceTableVariableMajor, SourceBlowup.disjointCopy]

theorem disjointCopySourceTableVariableMajor_card_vars (r : ℕ) (I : BundledThreeLin)
    (e : Fin (r * I.m)) :
    (sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e).card = 3 := by
  rw [disjointCopySourceTableVariableMajor_varsFinset]
  rw [Finset.card_image_of_injective _
    (fun a b h => by
      have hp : (a.2, a.1) = (b.2, b.1) :=
        (finProdFinEquiv (m := I.n) (n := r)).injective h
      exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))]
  rw [SourceBlowup.disjointCopy_vars]
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
  exact I.inst.card_vars ((finProdFinEquiv (m := r) (n := I.m)).symm e).2

theorem disjointCopySourceTableVariableMajor_thin (r : ℕ) (I : BundledThreeLin)
    (e e' : Fin (r * I.m)) (hne : e ≠ e') :
    (sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e ∩
      sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e').card ≤ 1 := by
  rw [disjointCopySourceTableVariableMajor_varsFinset,
    disjointCopySourceTableVariableMajor_varsFinset,
    show
      (Finset.image (fun z => finProdFinEquiv (m := I.n) (n := r) (z.2, z.1))
          ((disjointCopy r I.inst).vars
            ((finProdFinEquiv (m := r) (n := I.m)).symm e)) ∩
        Finset.image (fun z => finProdFinEquiv (m := I.n) (n := r) (z.2, z.1))
          ((disjointCopy r I.inst).vars
            ((finProdFinEquiv (m := r) (n := I.m)).symm e'))) =
        Finset.image (fun z => finProdFinEquiv (m := I.n) (n := r) (z.2, z.1))
          ((disjointCopy r I.inst).vars
            ((finProdFinEquiv (m := r) (n := I.m)).symm e) ∩
            (disjointCopy r I.inst).vars
              ((finProdFinEquiv (m := r) (n := I.m)).symm e')) by
      exact (Finset.image_inter _ _
        (fun a b h => by
          have hp : (a.2, a.1) = (b.2, b.1) :=
            (finProdFinEquiv (m := I.n) (n := r)).injective h
          exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))).symm,
    Finset.card_image_of_injective _ (fun a b h => by
      have hp : (a.2, a.1) = (b.2, b.1) :=
        (finProdFinEquiv (m := I.n) (n := r)).injective h
      exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))]
  apply disjointCopy_pairwiseThin I.regular.thin
  intro heq
  apply hne
  simpa only [Equiv.apply_symm_apply] using
    congrArg (finProdFinEquiv (m := r) (n := I.m)) heq

theorem disjointCopySourceTableVariableMajor_degree (r : ℕ) (I : BundledThreeLin)
    (i : Fin (I.n * r)) :
    (Finset.univ.filter (fun e : Fin (r * I.m) =>
      i ∈ sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e)).card = 5 := by
  let pi : Fin I.n × Fin r := (finProdFinEquiv (m := I.n) (n := r)).symm i
  have hfilter :
      (Finset.univ.filter (fun e : Fin (r * I.m) =>
        i ∈ sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e)) =
        ((Finset.univ.filter (fun e : Fin I.m =>
          pi.1 ∈ I.inst.vars e)).image
          (fun e => finProdFinEquiv (pi.2, e))) := by
    ext e
    let pe : Fin r × Fin I.m :=
      (finProdFinEquiv (m := r) (n := I.m)).symm e
    constructor
    · intro he
      have hem := (Finset.mem_filter.mp he).2
      have hcond : pe.1 = pi.2 ∧ pi.1 ∈ I.inst.vars pe.2 := by
        simpa [sourceTableVarsFinset, disjointCopySourceTableVariableMajor, pe, pi] using hem
      refine Finset.mem_image.mpr ⟨pe.2, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2⟩
      · have hp : (pi.2, pe.2) = pe := Prod.ext hcond.1.symm rfl
        exact congrArg (finProdFinEquiv (m := r) (n := I.m)) hp |>.trans
          (Equiv.apply_symm_apply _ _)
    · intro he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, heq⟩
      have hpe : pe = (pi.2, e₀) := by
        apply (finProdFinEquiv (m := r) (n := I.m)).injective
        exact (Equiv.apply_symm_apply _ _).trans heq.symm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← heq]
      simpa [sourceTableVarsFinset, disjointCopySourceTableVariableMajor, pi] using
        (Finset.mem_filter.mp he₀).2
  rw [hfilter, Finset.card_image_of_injective _ (fun e e' heq =>
    congrArg Prod.snd ((finProdFinEquiv (m := r) (n := I.m)).injective heq))]
  exact I.regular.degree pi.1

theorem disjointCopySourceTableVariableMajor_promises (r : ℕ) (I : BundledThreeLin) :
    (∀ e : Fin (r * I.m),
      (sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e).card = 3) ∧
    (∀ e e' : Fin (r * I.m), e ≠ e' →
      (sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e ∩
        sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e').card ≤ 1) ∧
    (∀ i : Fin (I.n * r),
      (Finset.univ.filter (fun e : Fin (r * I.m) =>
        i ∈ sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e)).card = 5) := by
  exact ⟨fun e => disjointCopySourceTableVariableMajor_card_vars r I e,
    fun e e' hne => disjointCopySourceTableVariableMajor_thin r I e e' hne,
    fun i => disjointCopySourceTableVariableMajor_degree r I i⟩

theorem disjointCopySourceTableVariableMajor_satisfies_iff
    (r : ℕ) (I : BundledThreeLin)
    (hcard : ∀ e : Fin (r * I.m),
      (sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e).card = 3)
    (y : Space (Fin (I.n * r))) (e : Fin (r * I.m)) :
    (sourceTableToThreeLin (disjointCopySourceTableVariableMajor r I) hcard).Satisfies y e ↔
      (disjointCopy r I.inst).Satisfies
        (fun p => y (finProdFinEquiv (m := I.n) (n := r) (p.2, p.1)))
        ((finProdFinEquiv (m := r) (n := I.m)).symm e) := by
  rw [satisfies_iff, satisfies_iff]
  change
    (∑ i ∈ sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e, y i) =
        boolF2Equiv ((disjointCopySourceTableVariableMajor r I).rhs e) ↔
      (∑ i ∈ (disjointCopy r I.inst).vars
          ((finProdFinEquiv (m := r) (n := I.m)).symm e),
        y (finProdFinEquiv (m := I.n) (n := r) (i.2, i.1))) =
        (disjointCopy r I.inst).rhs
          ((finProdFinEquiv (m := r) (n := I.m)).symm e)
  rw [disjointCopySourceTableVariableMajor_varsFinset,
    disjointCopySourceTableVariableMajor_rhs]
  rw [Finset.sum_image]
  intro a ha b hb hab
  have hp : (a.2, a.1) = (b.2, b.1) :=
    (finProdFinEquiv (m := I.n) (n := r)).injective hab
  exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)

/-! ## Bundled semantic handoff -/

/-- The coordinate-swapped copied source with its executable regularity witnesses. -/
def disjointCopySourceBundledVariableMajor (r : ℕ) (I : BundledThreeLin) : BundledThreeLin :=
  let h := disjointCopySourceTableVariableMajor_promises r I
  sourceTableToBundled (disjointCopySourceTableVariableMajor r I) h.1 h.2.1 h.2.2

@[simp] theorem disjointCopySourceBundledVariableMajor_n (r : ℕ) (I : BundledThreeLin) :
    (disjointCopySourceBundledVariableMajor r I).n = I.n * r := by
  rfl

@[simp] theorem disjointCopySourceBundledVariableMajor_m (r : ℕ) (I : BundledThreeLin) :
    (disjointCopySourceBundledVariableMajor r I).m = r * I.m := by
  rfl

theorem disjointCopySourceBundledVariableMajor_satFrac_eq
    (r : ℕ) (I : BundledThreeLin)
    (y : Space (Fin (I.n * r))) :
    (disjointCopySourceBundledVariableMajor r I).inst.satFrac y =
      (disjointCopy r I.inst).satFrac
        (fun p => y (finProdFinEquiv (m := I.n) (n := r) (p.2, p.1))) := by
  let h := disjointCopySourceTableVariableMajor_promises r I
  have hfilter :
      (Finset.univ.filter (fun e : Fin (r * I.m) =>
        (sourceTableToThreeLin (disjointCopySourceTableVariableMajor r I) h.1).Satisfies y e)).card =
        (Finset.univ.filter (fun p : Fin r × Fin I.m =>
          (disjointCopy r I.inst).Satisfies
            (fun q => y (finProdFinEquiv (m := I.n) (n := r) (q.2, q.1))) p)).card := by
    apply Finset.card_bij
      (fun e _ => (finProdFinEquiv (m := r) (n := I.m)).symm e)
    · intro e he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (disjointCopySourceTableVariableMajor_satisfies_iff r I h.1 y e).mp
        (Finset.mem_filter.mp he).2
    · intro e he e' he' heq
      simpa only [Equiv.apply_symm_apply] using
        congrArg (finProdFinEquiv (m := r) (n := I.m)) heq
    · intro p hp
      refine ⟨finProdFinEquiv (m := r) (n := I.m) p, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        apply (disjointCopySourceTableVariableMajor_satisfies_iff r I h.1 y
          (finProdFinEquiv (m := r) (n := I.m) p)).mpr
        simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mp hp).2
      · exact Equiv.symm_apply_apply _ _
  change (sourceTableToThreeLin (disjointCopySourceTableVariableMajor r I) h.1).satFrac y = _
  rw [ThreeLin.satFrac, ThreeLin.satFrac, hfilter]
  simp [Fintype.card_prod, Fintype.card_fin]

/-! ## Legitimate carriers in variable-major coordinates -/

/-- The variable-major copied source has a legitimate `k`-equation carrier whenever the semantic
copied source does.  The equation coordinates are unchanged; only the variable coordinate is
swapped from `(q,i)` to `(i,q)`. -/
theorem disjointCopySourceBundledVariableMajor_legitTuples_nonempty
    (r k : ℕ) (I : BundledThreeLin) (hm : 0 < I.m) (hrk : k ≤ r) :
    (legitTuples (disjointCopySourceBundledVariableMajor r I).inst k).Nonempty := by
  let _ : Nonempty (Fin I.m) := ⟨⟨0, hm⟩⟩
  obtain ⟨U, hU⟩ :=
    disjointCopy_legitTuples_nonempty (inst := I.inst) (k := k) (r := r)
      (hE := (inferInstance : Nonempty (Fin I.m))) hrk
  let eEq : (Fin r × Fin I.m) ≃ Fin (r * I.m) := finProdFinEquiv
  let vEq : (Fin I.n × Fin r) ≃ Fin (I.n * r) := finProdFinEquiv
  let vInv : Fin (I.n * r) → Fin r × Fin I.n := fun x =>
    let p := vEq.symm x
    (p.2, p.1)
  let U' : Finset (Fin (r * I.m)) := U.map eEq.toEmbedding
  have hUcard : U'.card = k := by
    simp [U', card_of_mem_legitTuples hU]
  have hlegit : (disjointCopySourceBundledVariableMajor r I).inst.Legit U' := by
    intro e he e' he' hne
    rcases Finset.mem_map.mp he with ⟨a, ha, hae⟩
    rcases Finset.mem_map.mp he' with ⟨b, hb, hbe⟩
    have hab : a ≠ b := by
      intro hab
      apply hne
      exact hae.symm.trans ((congrArg eEq hab).trans hbe)
    have hdis := (legit_of_mem_legitTuples hU) a ha b hb hab
    change Fin (r * I.m) at e e'
    change Disjoint
      (sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e)
      (sourceTableVarsFinset (disjointCopySourceTableVariableMajor r I) e')
    rw [disjointCopySourceTableVariableMajor_varsFinset,
      disjointCopySourceTableVariableMajor_varsFinset]
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, hxeq⟩
    rcases Finset.mem_image.mp hx' with ⟨x₁, hx₁, hxeq'⟩
    have hae' : (finProdFinEquiv (m := r) (n := I.m)).symm e = a := by
      rw [← hae]
      exact (finProdFinEquiv (m := r) (n := I.m)).symm_apply_apply a
    have hbe' : (finProdFinEquiv (m := r) (n := I.m)).symm e' = b := by
      rw [← hbe]
      exact (finProdFinEquiv (m := r) (n := I.m)).symm_apply_apply b
    have hx₀' : x₀ ∈ (disjointCopy r I.inst).vars a := by
      simpa [hae'] using hx₀
    have hx₁' : x₁ ∈ (disjointCopy r I.inst).vars b := by
      simpa [hbe'] using hx₁
    have hxx : x₀ = x₁ := by
      apply Prod.ext
      · exact congrArg Prod.snd
          (vEq.injective (hxeq.trans hxeq'.symm))
      · exact congrArg Prod.fst
          (vEq.injective (hxeq.trans hxeq'.symm))
    exact (Finset.disjoint_left.mp hdis hx₀') (hxx ▸ hx₁')
  have hlegitB : (disjointCopySourceBundledVariableMajor r I).inst.LegitB U' := by
    intro e he e' he' hne x hx y hy f hxf hyf
    change Fin (r * I.m) at e e' f
    change Fin (I.n * r) at x y
    rcases Finset.mem_map.mp he with ⟨a, ha, hae⟩
    rcases Finset.mem_map.mp he' with ⟨b, hb, hbe⟩
    have hab : a ≠ b := by
      intro hab
      apply hne
      exact hae.symm.trans ((congrArg eEq hab).trans hbe)
    have hae' : (finProdFinEquiv (m := r) (n := I.m)).symm e = a := by
      rw [← hae]
      exact (finProdFinEquiv (m := r) (n := I.m)).symm_apply_apply a
    have hbe' : (finProdFinEquiv (m := r) (n := I.m)).symm e' = b := by
      rw [← hbe]
      exact (finProdFinEquiv (m := r) (n := I.m)).symm_apply_apply b
    have hx0 : vInv x ∈ (disjointCopy r I.inst).vars a := by
      change x ∈ sourceTableVarsFinset
        (disjointCopySourceTableVariableMajor r I) e at hx
      rw [disjointCopySourceTableVariableMajor_varsFinset] at hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, hzx⟩
      have hp : (z.2, z.1) = vEq.symm x := by
        have := congrArg vEq.symm hzx
        simpa [vEq] using this
      have hzx' : z = vInv x := by
        dsimp [vInv]
        exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)
      simpa [hae', hzx'] using hz
    have hy0 : vInv y ∈ (disjointCopy r I.inst).vars b := by
      change y ∈ sourceTableVarsFinset
        (disjointCopySourceTableVariableMajor r I) e' at hy
      rw [disjointCopySourceTableVariableMajor_varsFinset] at hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, hzy⟩
      have hp : (z.2, z.1) = vEq.symm y := by
        have := congrArg vEq.symm hzy
        simpa [vEq] using this
      have hzy' : z = vInv y := by
        dsimp [vInv]
        exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)
      simpa [hbe', hzy'] using hz
    have hxf0 : vInv x ∈
        (disjointCopy r I.inst).vars
          ((finProdFinEquiv (m := r) (n := I.m)).symm f) := by
      change x ∈ sourceTableVarsFinset
        (disjointCopySourceTableVariableMajor r I) f at hxf
      rw [disjointCopySourceTableVariableMajor_varsFinset] at hxf
      rcases Finset.mem_image.mp hxf with ⟨z, hz, hzx⟩
      have hp : (z.2, z.1) = vEq.symm x := by
        have := congrArg vEq.symm hzx
        simpa [vEq] using this
      have hzx' : z = vInv x := by
        dsimp [vInv]
        exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)
      simpa [hzx'] using hz
    have hyf0 : vInv y ∈
        (disjointCopy r I.inst).vars
          ((finProdFinEquiv (m := r) (n := I.m)).symm f) := by
      change y ∈ sourceTableVarsFinset
        (disjointCopySourceTableVariableMajor r I) f at hyf
      rw [disjointCopySourceTableVariableMajor_varsFinset] at hyf
      rcases Finset.mem_image.mp hyf with ⟨z, hz, hzy⟩
      have hp : (z.2, z.1) = vEq.symm y := by
        have := congrArg vEq.symm hzy
        simpa [vEq] using this
      have hzy' : z = vInv y := by
        dsimp [vInv]
        exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)
      simpa [hzy'] using hz
    exact (legitB_of_mem_legitTuples hU) a ha b hb hab
      (vInv x) hx0 (vInv y) hy0
      ((finProdFinEquiv (m := r) (n := I.m)).symm f) hxf0 hyf0
  exact ⟨U', mem_legitTuples.mpr ⟨hUcard, hlegit, hlegitB⟩⟩

end
end Raw
end ExecutableSourceEncoding
end UniqueGames.KMS
