import UniqueGames.KMS.Block.Completeness
import UniqueGames.KMS.Block.GameRealization
import UniqueGames.KMS.BiasedLongCode.GlobalColoring

/-!
# Block-color lists as colorings of the global block game

The block vertices of the Khot–Minzer–Safra construction carry dependent color types
`BlockColor inst ell k U v`. This file moves list assignments from these dependent types to the
common alphabet `Fin (2 ^ ell)` of the transitive game `globalBlockGame`, via
`globalBlockFixedList`, and shows that a global block list assignment
(`IsGlobalBlockListAssignment`) becomes a `(j, δ)`-coloring of that game
(`jDeltaColoring_of_globalBlockListAssignment`). The argument uses the clauses of the global
assignment directly, with no maximality or realization hypotheses. As a consequence, an
assignment satisfying a `δ` fraction of the legitimate tuples of the 3Lin instance gives a
`(1, δ)`-coloring (`jDeltaColoring_of_satisfyingGlobalAssignment`), the completeness statement
for the fixed alphabet.
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace OuterPoints

open GlobalColoring
open TransitiveGame
open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Boolean

noncomputable section

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
variable {k : ℕ}

/-- The color lists of a family of dependent block-color lists `F`, transported to the common
alphabet `Fin (2 ^ ell)` by `globalBlockColorEquivFin`. -/
noncomputable def globalBlockFixedList
    {inst : ThreeLin ι E} {ell k : ℕ}
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) :
    GlobalBlockVertex inst ell k → Finset (Fin (2 ^ ell)) := by
  classical
  exact fun x => (F x.1.1 x.2).image (globalBlockColorEquivFin x)

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem globalBlockFixedList_mem_iff
    {inst : ThreeLin ι E} {ell k : ℕ}
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    {x : GlobalBlockVertex inst ell k} {a : Fin (2 ^ ell)} :
    a ∈ globalBlockFixedList F x ↔
      (globalBlockColorEquivFin x).symm a ∈ F x.1.1 x.2 := by
  classical
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨f, hf, hfa⟩
    have hfeq : f = (globalBlockColorEquivFin x).symm a := by
      apply (globalBlockColorEquivFin x).injective
      calc
        globalBlockColorEquivFin x f = a := hfa
        _ = globalBlockColorEquivFin x ((globalBlockColorEquivFin x).symm a) :=
          (globalBlockColorEquivFin x).apply_symm_apply a |>.symm
    simpa [hfeq] using hf
  · intro ha
    exact Finset.mem_image.mpr ⟨(globalBlockColorEquivFin x).symm a, ha,
      (globalBlockColorEquivFin x).apply_symm_apply a⟩

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem globalBlockFixedList_card
    {inst : ThreeLin ι E} {ell k : ℕ}
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (x : GlobalBlockVertex inst ell k) :
    (globalBlockFixedList F x).card = (F x.1.1 x.2).card := by
  classical
  unfold globalBlockFixedList
  exact Finset.card_image_of_injective _
    (globalBlockColorEquivFin x).injective

omit [Fintype ι] [Module.Finite F2 (Space ι)] in
theorem globalBlockWitness_mem_globalBlockFiber
    {inst : ThreeLin ι E} {ell k : ℕ}
    {Assigned : Finset (GlobalBlockVertex inst ell k)}
    {x : GlobalBlockVertex inst ell k} (hx : x ∈ Assigned) :
    aVertexBlockVertex (globalBlockWitness x) ∈
      globalBlockFiber Assigned (globalBlockWitness x).U := by
  classical
  let a := globalBlockWitness x
  have ha := globalBlockWitness_spec x
  have hU : a.U ∈ legitTuples inst k := by
    rw [ha.1]
    exact x.1.2
  let v : BlockVertex inst ell k a.U :=
    cast (congrArg (fun U : Finset E => BlockVertex inst ell k U) ha.1.symm) x.2
  have hv : v = aVertexBlockVertex a := by
    apply Subtype.ext
    have hv_heq : HEq v x.2 := cast_heq
      (congrArg (fun U : Finset E => BlockVertex inst ell k U) ha.1.symm) x.2
    have hpred : ∀ Y : Submodule F2 (Space ι),
        (∃ a' : AVertex inst k ell, a'.U = a.U ∧ a'.span = Y) ↔
          (∃ a' : AVertex inst k ell, a'.U = x.1.1 ∧ a'.span = Y) := by
      intro Y
      constructor
      · rintro ⟨a', hU', hspan'⟩
        exact ⟨a', hU'.trans ha.1, hspan'⟩
      · rintro ⟨a', hU', hspan'⟩
        exact ⟨a', hU'.trans ha.1.symm, hspan'⟩
    have hvval : (v : Submodule F2 (Space ι)) = x.2.1 :=
      (Subtype.heq_iff_coe_eq hpred).1 hv_heq
    exact hvval.trans ha.2.symm
  have hxa :
      (⟨⟨a.U, hU⟩, v⟩ : GlobalBlockVertex inst ell k) = x := by
    apply Sigma.ext
    · apply Subtype.ext
      exact ha.1
    · change HEq v x.2
      exact cast_heq
        (congrArg (fun U : Finset E => BlockVertex inst ell k U) ha.1.symm) x.2
  have hxv : v ∈ globalBlockFiber Assigned a.U := by
    apply (mem_globalBlockFiber_iff hU).2
    rw [hxa]
    exact hx
  simpa [a, hv] using hxv

omit [Fintype (Space ι)] in
theorem globalBlockOneToOneColorEquivCanonical_apply_witness
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (hOne : blockOneToOne x.2 y.2) (f : GlobalBlockColor x) :
    globalBlockOneToOneColorEquivCanonical hthin hOne f =
      (globalBlockWitnessColorEquiv y).symm
        (aVertex_blockColorEquiv hthin (globalBlockWitness x)
          (globalBlockWitness y) (globalBlockWitness_foldRel hOne)
          (globalBlockWitnessColorEquiv x f)) := by
  rw [globalBlockOneToOneColorEquivCanonical_eq_blockOneToOneColorEquiv
    hthin hOne]
  unfold blockOneToOneColorEquiv
  rfl

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem globalBlockWitness_mem_list_iff
    {inst : ThreeLin ι E} {ell k : ℕ}
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    {x : GlobalBlockVertex inst ell k} (f : GlobalBlockColor x) :
    f ∈ F x.1.1 x.2 ↔
      globalBlockWitnessColorEquiv x f ∈
        F (globalBlockWitness x).U
          (aVertexBlockVertex (globalBlockWitness x)) := by
  let a := globalBlockWitness x
  have ha := globalBlockWitness_spec x
  let hxa := blockColor_type_eq_of_witness x.2 a ha.1 ha.2
  change f ∈ F x.1.1 x.2 ↔
    (Equiv.cast hxa f) ∈ F a.U (aVertexBlockVertex a)
  let xBlock : Sigma (fun U : Finset E => BlockVertex inst ell k U) :=
    ⟨x.1.1, x.2⟩
  let aBlock : Sigma (fun U : Finset E => BlockVertex inst ell k U) :=
    ⟨a.U, aVertexBlockVertex a⟩
  have hpred : ∀ Y : Submodule F2 (Space ι),
      (∃ a' : AVertex inst k ell, a'.U = x.1.1 ∧ a'.span = Y) ↔
        (∃ a' : AVertex inst k ell, a'.U = a.U ∧ a'.span = Y) := by
    intro Y
    constructor
    · rintro ⟨a', hU', hspan'⟩
      exact ⟨a', hU'.trans ha.1.symm, hspan'⟩
    · rintro ⟨a', hU', hspan'⟩
      exact ⟨a', hU'.trans ha.1, hspan'⟩
  have hindex : xBlock = aBlock := by
    apply Sigma.ext
    · exact ha.1.symm
    · change HEq x.2 (aVertexBlockVertex a)
      apply (Subtype.heq_iff_coe_eq hpred).2
      simpa [aVertexBlockVertex] using ha.2.symm
  change f ∈ F xBlock.1 xBlock.2 ↔
    (Equiv.cast hxa f) ∈ F aBlock.1 aBlock.2
  have hcast_mem : ∀ (p q : Sigma (fun U : Finset E => BlockVertex inst ell k U))
      (h : p = q) (g : BlockColor inst ell k p.1 p.2),
      g ∈ F p.1 p.2 ↔
        cast (congrArg
          (fun r : Sigma (fun U : Finset E => BlockVertex inst ell k U) =>
            BlockColor inst ell k r.1 r.2) h) g ∈ F q.1 q.2 := by
    intro p q h g
    cases h
    rfl
  have hmem := hcast_mem xBlock aBlock hindex f
  have hpath :
      congrArg
          (fun p : Sigma (fun U : Finset E => BlockVertex inst ell k U) =>
            BlockColor inst ell k p.1 p.2) hindex = hxa :=
    Subsingleton.elim _ _
  rw [hpath] at hmem
  exact hmem

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem globalBlockTwoToTwoAgrees_of_globalWitness
    {inst : ThreeLin ι E} {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (f : BlockColor inst ell k (globalBlockWitness x).U
      (aVertexBlockVertex (globalBlockWitness x)))
    (g : BlockColor inst ell k (globalBlockWitness y).U
      (aVertexBlockVertex (globalBlockWitness y))) :
    blockTwoToTwoAgrees
        ((globalBlockWitnessColorEquiv x).symm f)
        ((globalBlockWitnessColorEquiv y).symm g) ↔
      blockTwoToTwoAgrees f g := by
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  let xBlock : Sigma (fun U : Finset E => BlockVertex inst ell k U) :=
    ⟨x.1.1, x.2⟩
  let yBlock : Sigma (fun U : Finset E => BlockVertex inst ell k U) :=
    ⟨y.1.1, y.2⟩
  let aBlock : Sigma (fun U : Finset E => BlockVertex inst ell k U) :=
    ⟨a.U, aVertexBlockVertex a⟩
  let bBlock : Sigma (fun U : Finset E => BlockVertex inst ell k U) :=
    ⟨b.U, aVertexBlockVertex b⟩
  have hpredA : ∀ Y : Submodule F2 (Space ι),
      (∃ a' : AVertex inst k ell, a'.U = x.1.1 ∧ a'.span = Y) ↔
        (∃ a' : AVertex inst k ell, a'.U = a.U ∧ a'.span = Y) := by
    intro Y
    constructor
    · rintro ⟨a', hU', hspan'⟩
      exact ⟨a', hU'.trans ha.1.symm, hspan'⟩
    · rintro ⟨a', hU', hspan'⟩
      exact ⟨a', hU'.trans ha.1, hspan'⟩
  have hpredB : ∀ Y : Submodule F2 (Space ι),
      (∃ a' : AVertex inst k ell, a'.U = y.1.1 ∧ a'.span = Y) ↔
        (∃ a' : AVertex inst k ell, a'.U = b.U ∧ a'.span = Y) := by
    intro Y
    constructor
    · rintro ⟨a', hU', hspan'⟩
      exact ⟨a', hU'.trans hb.1.symm, hspan'⟩
    · rintro ⟨a', hU', hspan'⟩
      exact ⟨a', hU'.trans hb.1, hspan'⟩
  have hxa : xBlock = aBlock := by
    apply Sigma.ext
    · exact ha.1.symm
    · change HEq x.2 (aVertexBlockVertex a)
      apply (Subtype.heq_iff_coe_eq hpredA).2
      simpa [aVertexBlockVertex] using ha.2.symm
  have hyb : yBlock = bBlock := by
    apply Sigma.ext
    · exact hb.1.symm
    · change HEq y.2 (aVertexBlockVertex b)
      apply (Subtype.heq_iff_coe_eq hpredB).2
      simpa [aVertexBlockVertex] using hb.2.symm
  let hColorA := congrArg
    (fun p : Sigma (fun U : Finset E => BlockVertex inst ell k U) =>
      BlockColor inst ell k p.1 p.2) hxa
  let hColorB := congrArg
    (fun p : Sigma (fun U : Finset E => BlockVertex inst ell k U) =>
      BlockColor inst ell k p.1 p.2) hyb
  have hEquivA : globalBlockWitnessColorEquiv x = Equiv.cast hColorA := by
    unfold globalBlockWitnessColorEquiv
    apply Equiv.ext
    intro z
    rfl
  have hEquivB : globalBlockWitnessColorEquiv y = Equiv.cast hColorB := by
    unfold globalBlockWitnessColorEquiv
    apply Equiv.ext
    intro z
    rfl
  have hcastA :
      (globalBlockWitnessColorEquiv x).symm f = cast hColorA.symm f := by
    rw [hEquivA]
    rfl
  have hcastB :
      (globalBlockWitnessColorEquiv y).symm g = cast hColorB.symm g := by
    rw [hEquivB]
    rfl
  have htransport := blockTwoToTwoAgrees_iff_of_sigma_eq
    hxa hyb ((globalBlockWitnessColorEquiv x).symm f)
      ((globalBlockWitnessColorEquiv y).symm g)
  have hcastA' :
      cast hColorA ((globalBlockWitnessColorEquiv x).symm f) = f := by
    rw [hcastA]
    simp
  have hcastB' :
      cast hColorB ((globalBlockWitnessColorEquiv y).symm g) = g := by
    rw [hcastB]
    simp
  simpa [hcastA', hcastB'] using htransport

/-- A global block list assignment, transported to `Fin (2 ^ ell)`, is an at-most-`j` coloring
(`AtMostJDeltaColoring`) of `globalBlockGame` on the assigned vertices. -/
theorem atMostJDeltaColoring_of_globalBlockListAssignment
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hAssignment :
      IsGlobalBlockListAssignment (inst := inst) (j := j)
        hthin δ Assigned F) :
    AtMostJDeltaColoring
      (globalBlockGame hthin hell) Assigned
      (globalBlockFixedList F) j δ := by
  classical
  rcases hAssignment with ⟨hden, _, hcard, _, hone, htwo⟩
  refine ⟨hden, ?_, ?_, ?_⟩
  · intro x hx
    rw [globalBlockFixedList_card]
    exact hcard x.1.1 x.2
  · intro u hu v hv π₁ π₂ hedge
    change globalBlockGameConstraint hthin hell u v =
      some (Constraint.twoToTwo π₁ π₂) at hedge
    have huv : u ≠ v := by
      intro huv
      subst v
      rw [globalBlockGameConstraint_diagonal hthin hell u] at hedge
      cases hedge
    have hraw : globalBlockEdgeConstraint hthin hell u v =
        some (Constraint.twoToTwo π₁ π₂) := by
      rw [← globalBlockGameConstraint_of_ne hthin hell huv]
      exact hedge
    rcases globalBlockEdgeConstraint_cases hthin hell hraw with
      ⟨hOne, hEq⟩ | ⟨hTwo, hEq⟩
    · cases hEq
    · obtain ⟨f, hf, g, hg, hfg⟩ :=
        htwo (a := globalBlockWitness u) (b := globalBlockWitness v)
          (globalBlockWitness_mem_globalBlockFiber hu)
          (globalBlockWitness_mem_globalBlockFiber hv)
          (globalBlockWitness_twoToTwo hTwo)
      let f' : GlobalBlockColor u :=
        (globalBlockWitnessColorEquiv u).symm f
      let g' : GlobalBlockColor v :=
        (globalBlockWitnessColorEquiv v).symm g
      let a : Fin (2 ^ ell) := globalBlockColorEquivFin u f'
      let b : Fin (2 ^ ell) := globalBlockColorEquivFin v g'
      have hfg' : blockTwoToTwoAgrees f' g' := by
        exact (globalBlockTwoToTwoAgrees_of_globalWitness f g).2 hfg
      have hab : accepts
          (Constraint.twoToTwo π₁ π₂) a b := by
        rw [hEq]
        exact (accepts_globalBlockTwoToTwoConstraint_iff
          hthin hell hTwo a b).2 (by
            simpa [a, b] using hfg')
      have hf' : f' ∈ F u.1.1 u.2 := by
        apply (globalBlockWitness_mem_list_iff F f').2
        have hf_eq : globalBlockWitnessColorEquiv u f' = f :=
          (globalBlockWitnessColorEquiv u).apply_symm_apply f
        rw [hf_eq]
        exact hf
      have hg' : g' ∈ F v.1.1 v.2 := by
        apply (globalBlockWitness_mem_list_iff F g').2
        have hg_eq : globalBlockWitnessColorEquiv v g' = g :=
          (globalBlockWitnessColorEquiv v).apply_symm_apply g
        rw [hg_eq]
        exact hg
      refine ⟨a, ?_, b, ?_, ?_⟩
      · change globalBlockColorEquivFin u f' ∈
          (F u.1.1 u.2).image (globalBlockColorEquivFin u)
        exact Finset.mem_image.mpr ⟨f', hf', rfl⟩
      · change globalBlockColorEquivFin v g' ∈
          (F v.1.1 v.2).image (globalBlockColorEquivFin v)
        exact Finset.mem_image.mpr ⟨g', hg', rfl⟩
      · simpa [accepts] using hab
  · intro u hu v hv σ hedge a
    change globalBlockGameConstraint hthin hell u v =
      some (Constraint.oneToOne σ) at hedge
    by_cases hdiag : u = v
    · subst v
      have hσ : σ = 1 := by
        have hσ' :
            Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1 =
              Constraint.oneToOne σ := by
          exact Option.some.inj
            ((globalBlockGameConstraint_diagonal hthin hell u).symm.trans hedge)
        cases hσ'
        rfl
      subst σ
      simp
    · have huv := hdiag
      have hraw : globalBlockEdgeConstraint hthin hell u v =
          some (Constraint.oneToOne σ) := by
        rw [← globalBlockGameConstraint_of_ne hthin hell huv]
        exact hedge
      rcases globalBlockEdgeConstraint_cases hthin hell hraw with
        ⟨hOne, hEq⟩ | ⟨hTwo, hEq⟩
      · have hσ : σ = globalBlockOneToOnePermCanonical hthin hOne := by
          simpa [globalBlockOneToOneConstraint] using hEq
        rw [globalBlockFixedList_mem_iff, globalBlockFixedList_mem_iff]
        rw [globalBlockWitness_mem_list_iff F,
          globalBlockWitness_mem_list_iff F]
        let f : GlobalBlockColor u :=
          (globalBlockColorEquivFin u).symm a
        let g : GlobalBlockColor v :=
          (globalBlockColorEquivFin v).symm (σ a)
        let hrel := globalBlockWitness_foldRel hOne
        have hfixed :
            globalBlockOneToOneColorEquivCanonical hthin hOne f = g := by
          apply (globalBlockColorEquivFin v).injective
          simp only [g, Equiv.apply_symm_apply]
          rw [hσ]
          simp [f, globalBlockOneToOnePermCanonical]
        have hmap :=
          globalBlockOneToOneColorEquivCanonical_apply_witness
            hthin hOne f
        have hcolor :
            globalBlockWitnessColorEquiv v g =
              aVertex_blockColorEquiv hthin (globalBlockWitness u)
                (globalBlockWitness v) hrel
                (globalBlockWitnessColorEquiv u f) := by
          rw [← hfixed]
          rw [hmap]
          exact (globalBlockWitnessColorEquiv v).apply_symm_apply _
        have hresult := hone hrel
          (globalBlockWitness_mem_globalBlockFiber hu)
          (globalBlockWitness_mem_globalBlockFiber hv)
          (globalBlockWitnessColorEquiv u f)
        rw [← hcolor] at hresult
        change globalBlockWitnessColorEquiv u f ∈
            F (globalBlockWitness u).U
              (aVertexBlockVertex (globalBlockWitness u)) ↔
          globalBlockWitnessColorEquiv v g ∈
            F (globalBlockWitness v).U
              (aVertexBlockVertex (globalBlockWitness v))
        exact hresult
      · cases hEq

/-- The one-to-one clause of a `(j, δ)`-coloring, pulled back to the dependent block colors: for
two assigned A-vertices `a, b` with the same subspace `L`, a color `f` lies in the list of `a`
exactly when its image under `blockOneToOneColorEquiv` lies in the list of `b`. -/
theorem blockOneToOneColorCovariance_of_jDeltaColoring
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hColor :
      JDeltaColoring
        (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ)
    {a b : AVertex inst k ell} (hL : a.L = b.L)
    (ha : aVertexBlockVertex a ∈ globalBlockFiber Assigned a.U)
    (hb : aVertexBlockVertex b ∈ globalBlockFiber Assigned b.U)
    (f : BlockColor inst ell k a.U (aVertexBlockVertex a)) :
    f ∈ F a.U (aVertexBlockVertex a) ↔
      blockOneToOneColorEquiv hthin (blockOneToOne_of_common_L hL) f ∈
        F b.U (aVertexBlockVertex b) := by
  classical
  have hUa : a.U ∈ legitTuples inst k := by
    by_contra hUa
    simp [globalBlockFiber, hUa] at ha
  have hUb : b.U ∈ legitTuples inst k := by
    by_contra hUb
    simp [globalBlockFiber, hUb] at hb
  let x : GlobalBlockVertex inst ell k :=
    ⟨⟨a.U, hUa⟩, aVertexBlockVertex a⟩
  let y : GlobalBlockVertex inst ell k :=
    ⟨⟨b.U, hUb⟩, aVertexBlockVertex b⟩
  have hx : x ∈ Assigned := by
    apply (mem_globalBlockFiber_iff hUa).1
    simpa [x] using ha
  have hy : y ∈ Assigned := by
    apply (mem_globalBlockFiber_iff hUb).1
    simpa [y] using hb
  let hOne : blockOneToOne x.2 y.2 := blockOneToOne_of_common_L hL
  by_cases hxy : x = y
  · have hUeq : a.U = b.U := by
      have hxy' := congrArg
        (fun z : GlobalBlockVertex inst ell k => z.1.1) hxy
      simpa [x, y] using hxy'
    have hab : a = b := by
      cases a
      cases b
      cases hUeq
      cases hL
      rfl
    subst b
    have hself : blockOneToOneColorEquiv hthin hOne f = f := by
      exact blockOneToOneColorEquiv_self hthin hOne f
    rw [hself]
  · have hedge :
        (globalBlockGame hthin hell).edge x y =
          some (.oneToOne
            (globalBlockOneToOnePermCanonical hthin hOne)) := by
      change globalBlockGameConstraint hthin hell x y = _
      rw [globalBlockGameConstraint_of_ne hthin hell hxy]
      simpa [globalBlockOneToOneConstraint] using
        (globalBlockEdgeConstraint_of_oneToOne hthin hell hxy hOne)
    have hlabel := hColor.2.2.2 x hx y hy
      (globalBlockOneToOnePermCanonical hthin hOne) hedge
      (globalBlockColorEquivFin x f)
    have hsource :
        globalBlockColorEquivFin x f ∈ globalBlockFixedList F x ↔
          f ∈ F a.U (aVertexBlockVertex a) := by
      rw [globalBlockFixedList_mem_iff]
      simp [x]
    have htarget (g : BlockColor inst ell k b.U (aVertexBlockVertex b)) :
        globalBlockColorEquivFin y g ∈ globalBlockFixedList F y ↔
          g ∈ F b.U (aVertexBlockVertex b) := by
      rw [globalBlockFixedList_mem_iff]
      simp [y]
    have hperm :
        (globalBlockOneToOnePermCanonical hthin hOne)
            (globalBlockColorEquivFin x f) =
          globalBlockColorEquivFin y
            (blockOneToOneColorEquiv hthin hOne f) := by
      unfold globalBlockOneToOnePermCanonical
      rw [globalBlockOneToOneColorEquivCanonical_eq_blockOneToOneColorEquiv
        hthin hOne]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    calc
      f ∈ F a.U (aVertexBlockVertex a) ↔
          globalBlockColorEquivFin x f ∈ globalBlockFixedList F x :=
        hsource.symm
      _ ↔ (globalBlockOneToOnePermCanonical hthin hOne)
            (globalBlockColorEquivFin x f) ∈
          globalBlockFixedList F y := hlabel
      _ ↔ globalBlockColorEquivFin y
          (blockOneToOneColorEquiv hthin hOne f) ∈
            globalBlockFixedList F y := by
        rw [hperm]
      _ ↔ blockOneToOneColorEquiv hthin hOne f ∈
          F b.U (aVertexBlockVertex b) := htarget _

/-- A global block list assignment, transported to `Fin (2 ^ ell)`, is a `(j, δ)`-coloring of
`globalBlockGame` on the assigned vertices. -/
theorem jDeltaColoring_of_globalBlockListAssignment
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hAssignment :
      IsGlobalBlockListAssignment (inst := inst) (j := j)
        hthin δ Assigned F) :
    JDeltaColoring
      (globalBlockGame hthin hell) Assigned
      (globalBlockFixedList F) j δ := by
  have hAtMost := atMostJDeltaColoring_of_globalBlockListAssignment
    hthin hell Assigned F hAssignment
  refine ⟨hAtMost.1, ?_, hAtMost.2.2.1, hAtMost.2.2.2⟩
  intro x hx
  rw [globalBlockFixedList_card]
  exact hAssignment.2.1 x.1 x.2 hx

/-- Completeness for the fixed alphabet: if `x` satisfies at least a `δ` fraction of the
legitimate tuples, the singleton colors induced by `x` on the satisfying support form a
`(1, δ)`-coloring of `globalBlockGame`. -/

theorem jDeltaColoring_of_satisfyingGlobalAssignment
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (x : Space ι) {δ : ℝ}
    (hδ : δ * ((legitTuples inst k).card : ℝ) ≤
      (satTuples inst x k).card) :
    JDeltaColoring
      (globalBlockGame hthin hell)
      (satisfyingGlobalBlockSupport ell k x)
      (globalBlockFixedList (satisfyingBlockColors (ell := ell) (k := k) x))
      1 δ := by
  apply jDeltaColoring_of_globalBlockListAssignment hthin hell
  exact satisfyingGlobalBlockListAssignment hthin x hδ

end
end OuterPoints
end UniqueGames.KMS
