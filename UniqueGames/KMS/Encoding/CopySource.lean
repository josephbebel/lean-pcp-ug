import UniqueGames.KMS.Encoding.Source
import UniqueGames.KMS.SourceBlowup

/-!
# Row-major coordinates for `r` disjoint copies of a 3-Lin source

The reduction of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann
Graphs*, first replaces the source 3-Lin instance by `r` disjoint copies
(`SourceBlowup.disjointCopy`), with variables `Fin r × Fin n` and equations `Fin r × Fin m`.
This file reindexes the copy through `finProdFinEquiv` to the row-major coordinates
`Fin (r * n)` and `Fin (r * m)`, giving an explicit `SourceTable` (`disjointCopySourceTable`)
and the corresponding `BundledThreeLin` (`disjointCopySourceBundled`).

The results identify the table with the copy: equation supports and right-hand sides
correspond, the regularity conditions (three variables per equation, two equations sharing at
most one variable, every variable in five equations) hold, satisfied fractions agree under the
reindexing, and legitimate `k`-tuples of equations exist when the source has an equation and
`k ≤ r`.
-/

namespace UniqueGames.KMS
namespace ExecutableSourceEncoding
namespace Raw

open Classical
open DKKMS
open DKKMS.ThreeLin
open SourceBlowup
open scoped BigOperators

noncomputable section

/-- The `SourceTable` of `r` disjoint copies of `I` in row-major coordinates: equation
`e ↔ (c, e₀)` contains variable `i ↔ (c', i₀)` iff `c = c'` and `i₀` is a variable of `e₀`, and
its right-hand side is that of `e₀`. -/
def disjointCopySourceTable (r : ℕ) (I : BundledThreeLin) :
    SourceTable (r * I.n) (r * I.m) :=
  { vars := fun e i =>
      let pe := finProdFinEquiv.symm e
      let pi := finProdFinEquiv.symm i
      decide (pe.1 = pi.1 ∧ pi.2 ∈ I.inst.vars pe.2)
    rhs := fun e =>
      boolF2Equiv.symm (I.inst.rhs (finProdFinEquiv.symm e).2) }

theorem disjointCopySourceTable_varsFinset (r : ℕ) (I : BundledThreeLin)
    (e : Fin (r * I.m)) :
    sourceTableVarsFinset (disjointCopySourceTable r I) e =
      ((disjointCopy r I.inst).vars (finProdFinEquiv.symm e)).image
        (fun z => finProdFinEquiv (m := r) (n := I.n) z) := by
  ext i
  let pe : Fin r × Fin I.m := (finProdFinEquiv (m := r) (n := I.m)).symm e
  let pi : Fin r × Fin I.n := (finProdFinEquiv (m := r) (n := I.n)).symm i
  constructor
  · intro hi
    have hi' : decide (pe.1 = pi.1 ∧ pi.2 ∈ I.inst.vars pe.2) = true := by
      simpa [sourceTableVarsFinset, disjointCopySourceTable, pe, pi] using hi
    have hcond := of_decide_eq_true hi'
    refine Finset.mem_image.mpr ⟨
      (pe.1, pi.2), ?_, ?_⟩
    · exact mem_disjointCopy_vars_iff.mpr ⟨rfl, hcond.2⟩
    · have hp : (pe.1, pi.2) = pi := Prod.ext hcond.1 rfl
      exact congrArg (finProdFinEquiv (m := r) (n := I.n)) hp |>.trans
        (Equiv.apply_symm_apply _ _)
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨a, ha, hia⟩
    have ha' := mem_disjointCopy_vars_iff.mp ha
    have hpair : pi = a := by
      apply (finProdFinEquiv (m := r) (n := I.n)).injective
      exact (Equiv.apply_symm_apply _ _).trans hia.symm
    have hcond : pe.1 = pi.1 ∧ pi.2 ∈ I.inst.vars pe.2 := by
      rw [hpair]
      exact ⟨ha'.1, ha'.2⟩
    have hi_repr : i = finProdFinEquiv pi :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hi_repr]
    have hdec : decide (pe.1 = pi.1 ∧ pi.2 ∈ I.inst.vars pe.2) = true := by
      simp [hcond]
    simpa [sourceTableVarsFinset, disjointCopySourceTable, pe, pi] using
      hdec

theorem disjointCopySourceTable_rhs (r : ℕ) (I : BundledThreeLin)
    (e : Fin (r * I.m)) :
    boolF2Equiv ((disjointCopySourceTable r I).rhs e) =
      (disjointCopy r I.inst).rhs (finProdFinEquiv.symm e) := by
  simp [disjointCopySourceTable, SourceBlowup.disjointCopy]

theorem disjointCopySourceTable_card_vars (r : ℕ) (I : BundledThreeLin)
    (e : Fin (r * I.m)) :
    (sourceTableVarsFinset (disjointCopySourceTable r I) e).card = 3 := by
  rw [disjointCopySourceTable_varsFinset]
  rw [Finset.card_image_of_injective _
    (finProdFinEquiv (m := r) (n := I.n)).injective]
  rw [SourceBlowup.disjointCopy_vars]
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
  exact I.inst.card_vars ((finProdFinEquiv (m := r) (n := I.m)).symm e).2

theorem disjointCopySourceTable_thin (r : ℕ) (I : BundledThreeLin)
    (e e' : Fin (r * I.m)) (hne : e ≠ e') :
    (sourceTableVarsFinset (disjointCopySourceTable r I) e ∩
      sourceTableVarsFinset (disjointCopySourceTable r I) e').card ≤ 1 := by
  rw [disjointCopySourceTable_varsFinset, disjointCopySourceTable_varsFinset,
    show
      (Finset.image (fun z => finProdFinEquiv (m := r) (n := I.n) z)
          ((disjointCopy r I.inst).vars (finProdFinEquiv.symm e)) ∩
        Finset.image (fun z => finProdFinEquiv (m := r) (n := I.n) z)
          ((disjointCopy r I.inst).vars (finProdFinEquiv.symm e'))) =
        Finset.image (fun z => finProdFinEquiv (m := r) (n := I.n) z)
          ((disjointCopy r I.inst).vars (finProdFinEquiv.symm e) ∩
            (disjointCopy r I.inst).vars (finProdFinEquiv.symm e')) by
      exact (Finset.image_inter _ _
        (finProdFinEquiv (m := r) (n := I.n)).injective).symm,
    Finset.card_image_of_injective _
      (finProdFinEquiv (m := r) (n := I.n)).injective]
  apply disjointCopy_pairwiseThin I.regular.thin
  intro heq
  apply hne
  simpa only [Equiv.apply_symm_apply] using
    congrArg (finProdFinEquiv (m := r) (n := I.m)) heq

theorem disjointCopySourceTable_degree (r : ℕ) (I : BundledThreeLin)
    (i : Fin (r * I.n)) :
    (Finset.univ.filter (fun e : Fin (r * I.m) =>
      i ∈ sourceTableVarsFinset (disjointCopySourceTable r I) e)).card = 5 := by
  let pi : Fin r × Fin I.n := (finProdFinEquiv (m := r) (n := I.n)).symm i
  have hfilter :
      (Finset.univ.filter (fun e : Fin (r * I.m) =>
        i ∈ sourceTableVarsFinset (disjointCopySourceTable r I) e)) =
        ((Finset.univ.filter (fun e : Fin I.m =>
          pi.2 ∈ I.inst.vars e)).image
          (fun e => finProdFinEquiv (pi.1, e))) := by
    ext e
    let pe : Fin r × Fin I.m :=
      (finProdFinEquiv (m := r) (n := I.m)).symm e
    constructor
    · intro he
      have hem := (Finset.mem_filter.mp he).2
      have hcond : pe.1 = pi.1 ∧ pi.2 ∈ I.inst.vars pe.2 := by
        simpa [sourceTableVarsFinset, disjointCopySourceTable, pe, pi] using hem
      refine Finset.mem_image.mpr ⟨pe.2, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          exact hcond.2⟩
      · have hp : (pi.1, pe.2) = pe := Prod.ext hcond.1.symm rfl
        exact congrArg (finProdFinEquiv (m := r) (n := I.m)) hp |>.trans
          (Equiv.apply_symm_apply _ _)
    · intro he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, heq⟩
      have hpe : pe = (pi.1, e₀) := by
        apply (finProdFinEquiv (m := r) (n := I.m)).injective
        exact (Equiv.apply_symm_apply _ _).trans heq.symm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← heq]
      simpa [sourceTableVarsFinset, disjointCopySourceTable, pi] using
        (Finset.mem_filter.mp he₀).2
  rw [hfilter, Finset.card_image_of_injective _ (fun e e' heq => by
    exact congrArg Prod.snd
      ((finProdFinEquiv (m := r) (n := I.m)).injective heq))]
  exact I.regular.degree pi.2

/-- The table `disjointCopySourceTable r I` satisfies the three regularity conditions: three
variables per equation, at most one variable shared by two distinct equations, and every
variable in exactly five equations. -/
theorem disjointCopySourceTable_promises (r : ℕ) (I : BundledThreeLin) :
    (∀ e : Fin (r * I.m),
      (sourceTableVarsFinset (disjointCopySourceTable r I) e).card = 3) ∧
    (∀ e e' : Fin (r * I.m), e ≠ e' →
      (sourceTableVarsFinset (disjointCopySourceTable r I) e ∩
        sourceTableVarsFinset (disjointCopySourceTable r I) e').card ≤ 1) ∧
    (∀ i : Fin (r * I.n),
      (Finset.univ.filter (fun e : Fin (r * I.m) =>
        i ∈ sourceTableVarsFinset (disjointCopySourceTable r I) e)).card = 5) := by
  refine ⟨fun e => disjointCopySourceTable_card_vars r I e,
    fun e e' hne => disjointCopySourceTable_thin r I e e' hne,
    fun i => disjointCopySourceTable_degree r I i⟩

theorem disjointCopySourceTable_satisfies_iff
    (r : ℕ) (I : BundledThreeLin)
    (hcard : ∀ e : Fin (r * I.m),
      (sourceTableVarsFinset (disjointCopySourceTable r I) e).card = 3)
    (y : Space (Fin (r * I.n))) (e : Fin (r * I.m)) :
    (sourceTableToThreeLin (disjointCopySourceTable r I) hcard).Satisfies y e ↔
      (disjointCopy r I.inst).Satisfies
        (fun p => y (finProdFinEquiv (m := r) (n := I.n) p))
        ((finProdFinEquiv (m := r) (n := I.m)).symm e) := by
  rw [satisfies_iff, satisfies_iff]
  change
    (∑ i ∈ sourceTableVarsFinset (disjointCopySourceTable r I) e, y i) =
        boolF2Equiv ((disjointCopySourceTable r I).rhs e) ↔
      (∑ i ∈ (disjointCopy r I.inst).vars
          ((finProdFinEquiv (m := r) (n := I.m)).symm e),
        y (finProdFinEquiv (m := r) (n := I.n) i)) =
        (disjointCopy r I.inst).rhs
          ((finProdFinEquiv (m := r) (n := I.m)).symm e)
  rw [disjointCopySourceTable_varsFinset, disjointCopySourceTable_rhs]
  rw [Finset.sum_image]
  intro a ha b hb hab
  exact (finProdFinEquiv (m := r) (n := I.n)).injective hab

/-- Under the row-major reindexing of assignments, the satisfied fraction of the table instance
equals that of `disjointCopy r I.inst`. -/
theorem disjointCopySourceTable_satFrac_eq
    (r : ℕ) (I : BundledThreeLin)
    (hcard : ∀ e : Fin (r * I.m),
      (sourceTableVarsFinset (disjointCopySourceTable r I) e).card = 3)
    (y : Space (Fin (r * I.n))) :
    (sourceTableToThreeLin (disjointCopySourceTable r I) hcard).satFrac y =
      (disjointCopy r I.inst).satFrac
        (fun p => y (finProdFinEquiv (m := r) (n := I.n) p)) := by
  have hfilter :
      (Finset.univ.filter (fun e : Fin (r * I.m) =>
        (sourceTableToThreeLin (disjointCopySourceTable r I) hcard).Satisfies y e)).card =
        (Finset.univ.filter (fun p : Fin r × Fin I.m =>
          (disjointCopy r I.inst).Satisfies
            (fun q => y (finProdFinEquiv (m := r) (n := I.n) q)) p)).card := by
    apply Finset.card_bij
      (fun e _ => (finProdFinEquiv (m := r) (n := I.m)).symm e)
    · intro e he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (disjointCopySourceTable_satisfies_iff r I hcard y e).mp
        (Finset.mem_filter.mp he).2
    · intro e he e' he' heq
      simpa only [Equiv.apply_symm_apply] using
        congrArg (finProdFinEquiv (m := r) (n := I.m)) heq
    · intro p hp
      refine ⟨finProdFinEquiv (m := r) (n := I.m) p, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcopy := (Finset.mem_filter.mp hp).2
        apply (disjointCopySourceTable_satisfies_iff r I hcard y
          (finProdFinEquiv (m := r) (n := I.m) p)).mpr
        simpa only [Equiv.symm_apply_apply] using hcopy
      · exact (Equiv.symm_apply_apply _ _)
  rw [ThreeLin.satFrac, ThreeLin.satFrac, hfilter]
  simp [Fintype.card_prod, Fintype.card_fin]

/-! ## The copied source as a `BundledThreeLin` -/

/-- `r` disjoint copies of `I` as a `BundledThreeLin` on the row-major coordinates
`Fin (r * I.n)` and `Fin (r * I.m)`, built from `disjointCopySourceTable` and the regularity
proofs `disjointCopySourceTable_promises`. The instance is computed from the table, without
`Classical.choice`. -/
def disjointCopySourceBundled (r : ℕ) (I : BundledThreeLin) : BundledThreeLin :=
  let h := disjointCopySourceTable_promises r I
  sourceTableToBundled (disjointCopySourceTable r I) h.1 h.2.1 h.2.2

@[simp] theorem disjointCopySourceBundled_n (r : ℕ) (I : BundledThreeLin) :
    (disjointCopySourceBundled r I).n = r * I.n := by
  rfl

@[simp] theorem disjointCopySourceBundled_m (r : ℕ) (I : BundledThreeLin) :
    (disjointCopySourceBundled r I).m = r * I.m := by
  rfl

theorem disjointCopySourceBundled_satFrac_eq
    (r : ℕ) (I : BundledThreeLin)
    (y : Space (Fin (r * I.n))) :
    (disjointCopySourceBundled r I).inst.satFrac y =
      (disjointCopy r I.inst).satFrac
        (fun p => y (finProdFinEquiv (m := r) (n := I.n) p)) := by
  let h := disjointCopySourceTable_promises r I
  exact disjointCopySourceTable_satFrac_eq r I h.1 y

/-! ## Legitimate tuples in row-major coordinates -/

/-- If `I` has at least one equation and `k ≤ r`, the row-major copied source has a legitimate
`k`-tuple of equations (an element of `legitTuples`). The tuple is the image under
`finProdFinEquiv` of one given by `disjointCopy_legitTuples_nonempty`. -/
theorem disjointCopySourceBundled_legitTuples_nonempty
    (r k : ℕ) (I : BundledThreeLin) (hm : 0 < I.m) (hrk : k ≤ r) :
    (legitTuples (disjointCopySourceBundled r I).inst k).Nonempty := by
  let _ : Nonempty (Fin I.m) := ⟨⟨0, hm⟩⟩
  obtain ⟨U, hU⟩ :=
    disjointCopy_legitTuples_nonempty (inst := I.inst) (k := k) (r := r)
      (hE := (inferInstance : Nonempty (Fin I.m))) hrk
  let eEq : (Fin r × Fin I.m) ≃ Fin (r * I.m) := finProdFinEquiv
  let vEq : (Fin r × Fin I.n) ≃ Fin (r * I.n) := finProdFinEquiv
  let U' : Finset (Fin (r * I.m)) := U.map eEq.toEmbedding
  have hUcard : U'.card = k := by
    simp [U', card_of_mem_legitTuples hU]
  have hlegit : (disjointCopySourceBundled r I).inst.Legit U' := by
    intro e he e' he' hne
    rcases Finset.mem_map.mp he with ⟨a, ha, hae⟩
    rcases Finset.mem_map.mp he' with ⟨b, hb, hbe⟩
    have hab : a ≠ b := by
      intro hab
      apply hne
      exact hae.symm.trans ((congrArg eEq hab).trans hbe)
    have hdis := (legit_of_mem_legitTuples hU) a ha b hb hab
    change Fin (r * I.m) at e e'
    change Disjoint (sourceTableVarsFinset (disjointCopySourceTable r I) e)
      (sourceTableVarsFinset (disjointCopySourceTable r I) e')
    rw [disjointCopySourceTable_varsFinset, disjointCopySourceTable_varsFinset]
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
    have hxx : x₀ = x₁ := (vEq.injective (hxeq.trans hxeq'.symm))
    exact (Finset.disjoint_left.mp hdis hx₀') (hxx ▸ hx₁')
  have hlegitB : (disjointCopySourceBundled r I).inst.LegitB U' := by
    intro e he e' he' hne x hx y hy f hxf hyf
    change Fin (r * I.m) at e e' f
    change Fin (r * I.n) at x y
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
    have hx0 : vEq.symm x ∈ (disjointCopy r I.inst).vars a := by
      change x ∈ sourceTableVarsFinset (disjointCopySourceTable r I) e at hx
      rw [disjointCopySourceTable_varsFinset] at hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, hzx⟩
      have hzx' : z = vEq.symm x :=
        vEq.injective (hzx.trans (vEq.apply_symm_apply x).symm)
      simpa [hae', hzx'] using hz
    have hy0 : vEq.symm y ∈ (disjointCopy r I.inst).vars b := by
      change y ∈ sourceTableVarsFinset (disjointCopySourceTable r I) e' at hy
      rw [disjointCopySourceTable_varsFinset] at hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, hzy⟩
      have hzy' : z = vEq.symm y :=
        vEq.injective (hzy.trans (vEq.apply_symm_apply y).symm)
      simpa [hbe', hzy'] using hz
    have hxf0 : vEq.symm x ∈
        (disjointCopy r I.inst).vars
          ((finProdFinEquiv (m := r) (n := I.m)).symm f) := by
      change x ∈ sourceTableVarsFinset (disjointCopySourceTable r I) f at hxf
      rw [disjointCopySourceTable_varsFinset] at hxf
      rcases Finset.mem_image.mp hxf with ⟨z, hz, hzx⟩
      have hzx' : z = vEq.symm x :=
        vEq.injective (hzx.trans (vEq.apply_symm_apply x).symm)
      simpa [hzx'] using hz
    have hyf0 : vEq.symm y ∈
        (disjointCopy r I.inst).vars
          ((finProdFinEquiv (m := r) (n := I.m)).symm f) := by
      change y ∈ sourceTableVarsFinset (disjointCopySourceTable r I) f at hyf
      rw [disjointCopySourceTable_varsFinset] at hyf
      rcases Finset.mem_image.mp hyf with ⟨z, hz, hzy⟩
      have hzy' : z = vEq.symm y :=
        vEq.injective (hzy.trans (vEq.apply_symm_apply y).symm)
      simpa [hzy'] using hz
    exact (legitB_of_mem_legitTuples hU) a ha b hb hab
      (vEq.symm x) hx0 (vEq.symm y) hy0
      ((finProdFinEquiv (m := r) (n := I.m)).symm f) hxf0 hyf0
  exact ⟨U', mem_legitTuples.mpr ⟨hUcard, hlegit, hlegitB⟩⟩

end
end Raw
end ExecutableSourceEncoding
end UniqueGames.KMS
