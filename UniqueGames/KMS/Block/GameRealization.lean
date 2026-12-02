import UniqueGames.KMS.Block.Constraint
import UniqueGames.KMS.Block.Game

/-!
# The global block game of Khot–Minzer–Safra

The dependent block colors are identified with the common alphabet `Fin (2 ^ ell)` edge by edge
(`UniqueGames.KMS.Block.Constraint`). This file turns the paper's case distinction on edges
(an edge is 1-to-1 or 2-to-2 according to the rank condition) into an
`Option (Constraint ...)` map, proves that it is valid, carries the identity constraint on the
diagonal, and is symmetric and transitive in the sense of `TransitiveGame.Game`, and assembles
the game `globalBlockGame`. The transitivity proof uses the color-level form of the paper's
constraint-composition lemma (`blockOneToOneColorEquiv_trans_twoToTwoAgrees`). The quotient
alphabet `Fin (2 ^ (ell - 1))` of a 2-to-2 edge is enumerated separately for each edge.
-/

namespace UniqueGames.KMS
namespace OuterPoints

noncomputable section

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Grassmann.Pseudorandom
open UniqueGames.KMS.TransitiveGame Boolean Grassmann

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-- The fixed-alphabet constraint attached to a distinct global block edge. -/
noncomputable def globalBlockEdgeConstraint
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (x y : GlobalBlockVertex inst ell k) :
    Option (Constraint (2 ^ ell) (2 ^ (ell - 1))) :=
  by
    classical
    exact if h : globalBlockEdge x y then
      if hOne : blockOneToOne x.2 y.2 then
        some (globalBlockOneToOneConstraint hthin hOne)
      else if hTwo : blockTwoToTwo x.2 y.2 then
        some (globalBlockTwoToTwoConstraint hthin hell hTwo)
      else none
    else none

omit [Fintype (Space ι)] in
theorem globalBlockEdgeConstraint_eq_none_iff
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (x y : GlobalBlockVertex inst ell k) :
    globalBlockEdgeConstraint hthin hell x y = none ↔
      ¬ globalBlockEdge x y := by
  classical
  constructor
  · intro hNone hEdge
    rw [globalBlockEdgeConstraint, dite_eq_left hEdge] at hNone
    by_cases hOne : blockOneToOne x.2 y.2
    · simp [hOne] at hNone
    · by_cases hTwo : blockTwoToTwo x.2 y.2
      · simp [hOne, hTwo] at hNone
      · rcases hEdge.2 with hOne' | hTwo'
        · exact (hOne hOne').elim
        · exact (hTwo hTwo').elim
  · intro hNoEdge
    rw [globalBlockEdgeConstraint, dite_eq_right hNoEdge]

omit [Fintype (Space ι)] in
theorem globalBlockEdgeConstraint_of_oneToOne
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    {x y : GlobalBlockVertex inst ell k}
    (hne : x ≠ y) (hOne : blockOneToOne x.2 y.2) :
    globalBlockEdgeConstraint hthin hell x y =
      some (globalBlockOneToOneConstraint hthin hOne) := by
  classical
  have hEdge : globalBlockEdge x y := ⟨hne, Or.inl hOne⟩
  simp [globalBlockEdgeConstraint, hEdge, hOne]

omit [Fintype (Space ι)] in
theorem globalBlockEdgeConstraint_of_twoToTwo
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    {x y : GlobalBlockVertex inst ell k}
    (hne : x ≠ y) (hTwo : blockTwoToTwo x.2 y.2) :
    globalBlockEdgeConstraint hthin hell x y =
      some (globalBlockTwoToTwoConstraint hthin hell hTwo) := by
  classical
  have hNotOne : ¬ blockOneToOne x.2 y.2 := by
    intro hOne
    exact blockOneToOne_not_blockTwoToTwo hOne hTwo
  have hEdge : globalBlockEdge x y := ⟨hne, Or.inr hTwo⟩
  simp [globalBlockEdgeConstraint, hEdge, hNotOne, hTwo]

omit [Fintype (Space ι)] in
theorem globalBlockEdgeConstraint_cases
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    {x y : GlobalBlockVertex inst ell k}
    {c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (h : globalBlockEdgeConstraint hthin hell x y = some c) :
    (∃ hOne : blockOneToOne x.2 y.2,
      c = globalBlockOneToOneConstraint hthin hOne) ∨
    (∃ hTwo : blockTwoToTwo x.2 y.2,
      c = globalBlockTwoToTwoConstraint hthin hell hTwo) := by
  classical
  by_cases hEdge : globalBlockEdge x y
  · by_cases hOne : blockOneToOne x.2 y.2
    · left
      refine ⟨hOne, ?_⟩
      have hEq : globalBlockOneToOneConstraint hthin hOne = c := by
        simpa [globalBlockEdgeConstraint, hEdge, hOne] using h
      exact hEq.symm
    · by_cases hTwo : blockTwoToTwo x.2 y.2
      · right
        refine ⟨hTwo, ?_⟩
        have hEq : globalBlockTwoToTwoConstraint hthin hell hTwo = c := by
          simpa [globalBlockEdgeConstraint, hEdge, hOne, hTwo] using h
        exact hEq.symm
      · simp [globalBlockEdgeConstraint, hEdge, hOne, hTwo] at h
  · simp [globalBlockEdgeConstraint, hEdge] at h

theorem globalBlockEdgeConstraint_valid
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    {x y : GlobalBlockVertex inst ell k}
    {c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (h : globalBlockEdgeConstraint hthin hell x y = some c) :
    validConstraint c := by
  rcases globalBlockEdgeConstraint_cases hthin hell h with ⟨hOne, rfl⟩ | ⟨hTwo, rfl⟩
  · exact globalBlockOneToOneConstraint_valid hthin hOne
  · exact globalBlockTwoToTwoConstraint_valid hthin hell hTwo

omit [Fintype (Space ι)] in
theorem globalBlockEdgeConstraint_symmetric
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    {x y : GlobalBlockVertex inst ell k}
    {c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (h : globalBlockEdgeConstraint hthin hell x y = some c) :
    ∃ c', globalBlockEdgeConstraint hthin hell y x = some c' ∧
      sameKind c c' ∧
        ∀ {i j}, accepts c i j ↔ accepts c' j i := by
  have hEdge : globalBlockEdge x y := by
    by_contra hNoEdge
    have hNone := (globalBlockEdgeConstraint_eq_none_iff hthin hell x y).2 hNoEdge
    rw [hNone] at h
    cases h
  rcases globalBlockEdgeConstraint_cases hthin hell h with ⟨hOne, rfl⟩ | ⟨hTwo, rfl⟩
  · let hOne' : blockOneToOne y.2 x.2 := blockOneToOne_symm hOne
    refine ⟨globalBlockOneToOneConstraint hthin hOne',
      globalBlockEdgeConstraint_of_oneToOne hthin hell (Ne.symm hEdge.1) hOne',
      ?_, ?_⟩
    · simp [sameKind, globalBlockOneToOneConstraint]
    · intro i j
      rw [accepts_globalBlockOneToOneConstraint_iff hthin hOne,
        accepts_globalBlockOneToOneConstraint_iff hthin hOne']
      rw [globalBlockOneToOneColorEquivCanonical_symm
        (hthin := hthin) (hOne := hOne)]
      constructor
      · intro hij
        rw [← hij]
        simp
      · intro hji
        simpa using
          (congrArg (globalBlockOneToOneColorEquivCanonical hthin hOne) hji).symm
  · let hTwo' : blockTwoToTwo y.2 x.2 := blockTwoToTwo_symm hTwo
    refine ⟨globalBlockTwoToTwoConstraint hthin hell hTwo',
      globalBlockEdgeConstraint_of_twoToTwo hthin hell (Ne.symm hEdge.1) hTwo',
      ?_, ?_⟩
    · simp [sameKind, globalBlockTwoToTwoConstraint]
    · intro i j
      rw [accepts_globalBlockTwoToTwoConstraint_iff hthin hell hTwo,
        accepts_globalBlockTwoToTwoConstraint_iff hthin hell hTwo']
      constructor
      · intro hAgree
        exact blockTwoToTwoAgrees_symm hAgree
      · intro hAgree
        exact blockTwoToTwoAgrees_symm hAgree

omit [Fintype (Space ι)] in
theorem globalBlockEdgeConstraint_irreflexive
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (x : GlobalBlockVertex inst ell k) :
    globalBlockEdgeConstraint hthin hell x x = none :=
  (globalBlockEdgeConstraint_eq_none_iff hthin hell x x).2
    (not_globalBlockEdge_self x)

omit [Fintype (Space ι)] in
theorem globalBlockEdgeConstraint_trans_oneToOne
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin)
    {ell k : ℕ} (hell : 1 ≤ ell)
    {x y z : GlobalBlockVertex inst ell k}
    (hxz : x ≠ z) {σ τ : Equiv.Perm (Fin (2 ^ ell))}
    (hxy : globalBlockEdgeConstraint hthin hell x y =
      some (.oneToOne σ))
    (hyz : globalBlockEdgeConstraint hthin hell y z =
      some (.oneToOne τ)) :
    ∃ ρ : Equiv.Perm (Fin (2 ^ ell)),
      globalBlockEdgeConstraint hthin hell x z = some (.oneToOne ρ) ∧
      ρ = σ.trans τ := by
  rcases globalBlockEdgeConstraint_cases hthin hell hxy with
    ⟨hxyOne, hσ⟩ | ⟨hxyTwo, hσ⟩
  · rcases globalBlockEdgeConstraint_cases hthin hell hyz with
      ⟨hyzOne, hτ⟩ | ⟨hyzTwo, hτ⟩
    · have hXZ := blockOneToOne_trans_oneToOne hthin hxyOne hyzOne
      let ρ := globalBlockOneToOnePermCanonical hthin hXZ
      have hEdge := globalBlockEdgeConstraint_of_oneToOne hthin hell hxz hXZ
      have hσ' : σ = globalBlockOneToOnePermCanonical hthin hxyOne := by
        simpa [globalBlockOneToOneConstraint] using hσ
      have hτ' : τ = globalBlockOneToOnePermCanonical hthin hyzOne := by
        simpa [globalBlockOneToOneConstraint] using hτ
      refine ⟨ρ, hEdge, ?_⟩
      dsimp [ρ]
      calc
        globalBlockOneToOnePermCanonical hthin hXZ =
            (globalBlockOneToOnePermCanonical hthin hxyOne).trans
              (globalBlockOneToOnePermCanonical hthin hyzOne) :=
          (globalBlockOneToOnePermCanonical_comp hthin hxyOne hyzOne hXZ).symm
        _ = σ.trans τ := by rw [← hσ', ← hτ']
    · cases hτ
  · cases hσ

omit [Fintype ι] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- An equation-space intersection with two endpoint variable spaces is
generated only by the middle equations that occur at an endpoint.  This is
the coefficient-level form of the private-variable cancellation needed to
extend the paper's `β` across the first side condition. -/
theorem eqSpace_inf_varSpace_sup_le_eqSpace_inter_union
    {inst : ThreeLin ι E} {U₁ U₂ U₃ : Finset E}
    (hthin : inst.PairwiseThin) (hU₁ : inst.Legit U₁)
    (hUB₂ : inst.LegitB U₂) (hUB₃ : inst.LegitB U₃)
    {x : Space ι} (hxEq : x ∈ inst.eqSpace U₁)
    (hxVar : x ∈ inst.varSpace U₂ ⊔ inst.varSpace U₃) :
    x ∈ inst.eqSpace (U₁ ∩ (U₂ ∪ U₃)) := by
  classical
  have hprivate : ∀ {e : E}, e ∈ U₁ → e ∉ U₂ ∪ U₃ →
      ∃ i ∈ inst.vars e, ∀ f ∈ U₁ ∪ U₂ ∪ U₃, f ≠ e →
        i ∉ inst.vars f := by
    intro e he heout
    have hsub : blocked inst (U₁ ∪ U₂ ∪ U₃) e ⊆
        blocked inst (U₁ ∪ U₂) e ∪ blocked inst (U₁ ∪ U₃) e := by
      intro i hi
      rcases mem_blocked.1 hi with ⟨hie, f, hf, hfe, hif⟩
      rcases Finset.mem_union.1 hf with hf₁₂ | hf₃
      · rcases Finset.mem_union.1 hf₁₂ with hf₁ | hf₂
        · exfalso
          exact (Finset.disjoint_left.1 (hU₁ e he f hf₁ (Ne.symm hfe))) hie hif
        · exact Finset.mem_union_left _
            (mem_blocked.2 ⟨hie, f, Finset.mem_union_right _ hf₂, hfe, hif⟩)
      · exact Finset.mem_union_right _
          (mem_blocked.2 ⟨hie, f, Finset.mem_union_right _ hf₃, hfe, hif⟩)
    have hcard₂ := card_blocked_le_one (inst := inst)
      (U := U₁) (U' := U₂) (e := e) hthin hU₁ hUB₂ he
    have hcard₃ := card_blocked_le_one (inst := inst)
      (U := U₁) (U' := U₃) (e := e) hthin hU₁ hUB₃ he
    have hcard : (blocked inst (U₁ ∪ U₂ ∪ U₃) e).card ≤ 2 := by
      calc
        (blocked inst (U₁ ∪ U₂ ∪ U₃) e).card ≤
            (blocked inst (U₁ ∪ U₂) e ∪ blocked inst (U₁ ∪ U₃) e).card :=
          Finset.card_le_card hsub
        _ ≤ (blocked inst (U₁ ∪ U₂) e).card +
            (blocked inst (U₁ ∪ U₃) e).card :=
          Finset.card_union_le _ _
        _ ≤ 2 := by omega
    apply exists_private_of_card_blocked_lt
    rw [inst.card_vars e]
    omega
  obtain ⟨c, hc⟩ := mem_eqSpace_iff.1 hxEq
  have hzero : ∀ e ∈ U₁, e ∉ U₂ ∪ U₃ → c e = 0 := by
    intro e he heout
    obtain ⟨i, hi, hpriv⟩ := hprivate he heout
    obtain ⟨x₂, hx₂, x₃, hx₃, hxsum⟩ := Submodule.mem_sup.1 hxVar
    have hi₂ : i ∉ U₂.biUnion inst.vars := by
      intro hiU₂
      obtain ⟨f, hf, hif⟩ := Finset.mem_biUnion.1 hiU₂
      have hfe : f ≠ e := by
        intro hfe
        exact heout (Finset.mem_union_left _ (hfe ▸ hf))
      exact hpriv f (Finset.mem_union_left _ (Finset.mem_union_right _ hf)) hfe hif
    have hi₃ : i ∉ U₃.biUnion inst.vars := by
      intro hiU₃
      obtain ⟨f, hf, hif⟩ := Finset.mem_biUnion.1 hiU₃
      have hfe : f ≠ e := by
        intro hfe
        exact heout (Finset.mem_union_right _ (hfe ▸ hf))
      exact hpriv f (Finset.mem_union_right _ hf) hfe hif
    have hxi : x i = 0 := by
      rw [← hxsum]
      simp [inst.mem_varSpace.1 hx₂ i hi₂, inst.mem_varSpace.1 hx₃ i hi₃]
    have hcoeff : x i = c e := by
      rw [hc, ← Finset.sum_coe_sort U₁
        (fun f => c f • inst.eqVec f)]
      exact sum_eqVec_apply hU₁ (fun f : U₁ => c f)
        (e := ⟨e, he⟩) hi
    rw [← hcoeff]
    exact hxi
  have hsplit :
      (∑ e ∈ U₁, c e • inst.eqVec e) =
        ∑ e ∈ U₁.filter (fun e => e ∈ U₂ ∪ U₃), c e • inst.eqVec e := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro e he hefilter
    have heout : e ∉ U₂ ∪ U₃ := by
      intro heUnion
      exact hefilter (Finset.mem_filter.2 ⟨he, heUnion⟩)
    rw [hzero e he heout, zero_smul]
  rw [hc, hsplit]
  exact Submodule.sum_mem _ fun e he => by
    rcases Finset.mem_filter.1 he with ⟨he₁, heUnion⟩
    exact Submodule.smul_mem _ _
      (inst.eqVec_mem_eqSpace (Finset.mem_inter.2 ⟨he₁, heUnion⟩))

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- A global functional satisfying the equations in `V` agrees with the
`U` side condition on the equation-space intersection generated by common
equations. -/
theorem eqFun_restrict_eq_globalRes_of_generator_values
    {inst : ThreeLin ι E} {U V : Finset E}
    (hU : inst.Legit U) (z : Space ι)
    (hz : ∀ e ∈ U ∩ V,
      dotFun z (inst.eqVec e) = inst.rhs e) :
    resLE (show inst.eqSpace (U ∩ V) ≤ inst.eqSpace U from by
      rw [eqSpace, eqSpace]
      apply Submodule.span_mono
      exact Set.image_mono (fun e he => (Finset.mem_inter.1 he).1))
      (inst.eqFun U) =
        globalRes (dotFun z) (inst.eqSpace (U ∩ V)) := by
  ext x
  have hAgree :
      dotFun (inst.rhsWitness U) (x : Space ι) = dotFun z (x : Space ι) := by
    exact inst.eqOn_eqSpace_of_agrees (U := U ∩ V) (fun e he => by
      rw [inst.dotFun_rhsWitness_eqVec hU (Finset.mem_inter.1 he).1]
      exact (hz e he).symm) (x : Space ι) x.property
  rw [eqFun, resLE_globalRes, globalRes_apply]
  exact hAgree

omit [Fintype E] [Fintype (Space ι)] in
/-- Accepted colors compose through a 1-to-1 edge followed by a 2-to-2 edge. This is the
color-level content of the paper's constraint-composition lemma: if `(f, g)` satisfies the
1-to-1 edge and `(g, h)` the 2-to-2 edge, then `(f, h)` satisfies the composed edge. The rank
hypothesis for the composed edge is handled by the geometric edge theorem; this implication only
needs the accepted pairs. -/
theorem blockOneToOneColorEquiv_trans_twoToTwoAgrees
    {inst : ThreeLin ι E} {ell : ℕ}
    {U U' U'' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    {z : BlockVertex inst ell k U''}
    (hthin : inst.PairwiseThin)
    (hOne : blockOneToOne v w)
    {f : BlockColor inst ell k U v}
    {g : BlockColor inst ell k U' w}
    {h : BlockColor inst ell k U'' z}
    (hfg : blockOneToOneColorEquiv hthin hOne f = g)
    (hgh : blockTwoToTwoAgrees g h) :
    blockTwoToTwoAgrees f h := by
  have hU : inst.Legit U := by
    rcases v.property with ⟨a, hUa, hVa⟩
    rw [← hUa]
    exact a.legit
  have hU' : inst.Legit U' := by
    rcases w.property with ⟨a, hUa, hVa⟩
    rw [← hUa]
    exact a.legit
  have hU'' : inst.Legit U'' := by
    rcases z.property with ⟨a, hUa, hVa⟩
    rw [← hUa]
    exact a.legit
  have hUB' : inst.LegitB U' := by
    rcases w.property with ⟨a, hUa, hVa⟩
    rw [← hUa]
    exact a.legitB
  have hUB'' : inst.LegitB U'' := by
    rcases z.property with ⟨a, hUa, hVa⟩
    rw [← hUa]
    exact a.legitB
  rcases hgh with ⟨φ, hφside, hφres, ψ, hψside, hψres, hcommon⟩
  obtain ⟨β, hβleftRaw, hβrightRaw⟩ :=
    exists_glue φ ψ hcommon
  let W : Submodule F2 (Space ι) :=
    (w.1 ⊔ inst.eqSpace U'') ⊔ (z.1 ⊔ inst.eqSpace U')
  have hβleft :
      resLE (le_sup_left :
        w.1 ⊔ inst.eqSpace U'' ≤ W) β = φ := by
    simpa [W] using hβleftRaw
  have hβright :
      resLE (le_sup_right :
        z.1 ⊔ inst.eqSpace U' ≤ W) β = ψ := by
    simpa [W] using hβrightRaw
  have hH'W : inst.eqSpace U' ≤ W := by
    exact (le_sup_right : inst.eqSpace U' ≤ z.1 ⊔ inst.eqSpace U').trans
      le_sup_right
  have hH''W : inst.eqSpace U'' ≤ W := by
    exact (le_sup_right : inst.eqSpace U'' ≤ w.1 ⊔ inst.eqSpace U'').trans
      le_sup_left
  have hβU' : resLE hH'W β = inst.eqFun U' := by
    calc
      resLE hH'W β =
          resLE (le_sup_right : inst.eqSpace U' ≤
            z.1 ⊔ inst.eqSpace U')
            (resLE (le_sup_right : z.1 ⊔ inst.eqSpace U' ≤ W) β) := by
        rw [resLE_trans]
      _ = resLE (le_sup_right : inst.eqSpace U' ≤
          z.1 ⊔ inst.eqSpace U') ψ := by rw [hβright]
      _ = inst.eqFun U' := hψside
  have hβU'' : resLE hH''W β = inst.eqFun U'' := by
    calc
      resLE hH''W β =
          resLE (le_sup_right : inst.eqSpace U'' ≤
            w.1 ⊔ inst.eqSpace U'')
            (resLE (le_sup_left : w.1 ⊔ inst.eqSpace U'' ≤ W) β) := by
        rw [resLE_trans]
      _ = resLE (le_sup_right : inst.eqSpace U'' ≤
          w.1 ⊔ inst.eqSpace U'') φ := by rw [hβleft]
      _ = inst.eqFun U'' := hφside
  have hsep : inst.Separated (U' ∪ U'') :=
    separated_union hthin hU' hU'' hUB' hUB''
  obtain ⟨y, hy⟩ := exists_witness_of_separated inst hsep
  let β₀ : LocalFun (inst.eqSpace U' ⊔ inst.eqSpace U'') :=
    globalRes (dotFun y) (inst.eqSpace U' ⊔ inst.eqSpace U'')
  have hyU' : ∀ e ∈ U',
      dotFun y (inst.eqVec e) = inst.rhs e := by
    intro e he
    exact hy e (Finset.mem_union_left _ he)
  have hyU'' : ∀ e ∈ U'',
      dotFun y (inst.eqVec e) = inst.rhs e := by
    intro e he
    exact hy e (Finset.mem_union_right _ he)
  have hβ₀U' :
      resLE (le_sup_left : inst.eqSpace U' ≤
        inst.eqSpace U' ⊔ inst.eqSpace U'') β₀ = inst.eqFun U' := by
    dsimp [β₀]
    rw [resLE_globalRes]
    exact globalRes_eq_eqFun inst hU' (fun e he => hyU' e he)
  have hβ₀U'' :
      resLE (le_sup_right : inst.eqSpace U'' ≤
        inst.eqSpace U' ⊔ inst.eqSpace U'') β₀ = inst.eqFun U'' := by
    dsimp [β₀]
    rw [resLE_globalRes]
    exact globalRes_eq_eqFun inst hU'' (fun e he => hyU'' e he)
  have hH'U''W :
      inst.eqSpace U' ⊔ inst.eqSpace U'' ≤ W := by
    exact sup_le hH'W hH''W
  have hβ₀_eq : resLE hH'U''W β = β₀ := by
    apply eq_of_resLE_eq_of_sup_le le_sup_left le_sup_right le_rfl
    · calc
        resLE (le_sup_left : inst.eqSpace U' ≤
            inst.eqSpace U' ⊔ inst.eqSpace U'')
            (resLE hH'U''W β) = resLE hH'W β := by
          rw [resLE_trans]
        _ = inst.eqFun U' := hβU'
        _ = resLE (le_sup_left : inst.eqSpace U' ≤
            inst.eqSpace U' ⊔ inst.eqSpace U'') β₀ := hβ₀U'.symm
    · calc
        resLE (le_sup_right : inst.eqSpace U'' ≤
            inst.eqSpace U' ⊔ inst.eqSpace U'')
            (resLE hH'U''W β) = resLE hH''W β := by
          rw [resLE_trans]
        _ = inst.eqFun U'' := hβU''
        _ = resLE (le_sup_right : inst.eqSpace U'' ≤
            inst.eqSpace U' ⊔ inst.eqSpace U'') β₀ := hβ₀U''.symm
  have hWvar : W ≤ inst.varSpace U' ⊔ inst.varSpace U'' := by
    dsimp [W]
    apply sup_le
    · exact sup_le
        ((blockVertex_le_varSpace w).trans le_sup_left)
        ((inst.eqSpace_le_varSpace U'').trans le_sup_right)
    · exact sup_le
        ((blockVertex_le_varSpace z).trans le_sup_right)
        ((inst.eqSpace_le_varSpace U').trans le_sup_left)
  have hIleCommon :
      W ⊓ inst.eqSpace U ≤
        inst.eqSpace (U ∩ (U' ∪ U'')) := by
    intro x hx
    exact eqSpace_inf_varSpace_sup_le_eqSpace_inter_union
      hthin hU hUB' hUB'' hx.2 (hWvar hx.1)
  have hCommonleH' :
      inst.eqSpace (U ∩ (U' ∪ U'')) ≤ inst.eqSpace U' ⊔ inst.eqSpace U'' := by
    rw [eqSpace]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨e, he, rfl⟩
    rcases Finset.mem_inter.1 he with ⟨heU, heUnion⟩
    rcases Finset.mem_union.1 heUnion with he' | he''
    · exact (le_sup_left : inst.eqSpace U' ≤
        inst.eqSpace U' ⊔ inst.eqSpace U'')
        (inst.eqVec_mem_eqSpace he')
    · exact (le_sup_right : inst.eqSpace U'' ≤
        inst.eqSpace U' ⊔ inst.eqSpace U'')
        (inst.eqVec_mem_eqSpace he'')
  have hCommonleH :
      inst.eqSpace (U ∩ (U' ∪ U'')) ≤ inst.eqSpace U := by
    rw [eqSpace]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨e, he, rfl⟩
    exact (le_rfl : inst.eqSpace U ≤ inst.eqSpace U)
      (inst.eqVec_mem_eqSpace (Finset.mem_inter.1 he).1)
  have hβ₀Common :
      resLE hCommonleH' β₀ =
        globalRes (dotFun y) (inst.eqSpace (U ∩ (U' ∪ U''))) := by
    dsimp [β₀]
    rw [resLE_globalRes]
  have hsideCommon :
      resLE hCommonleH (inst.eqFun U) =
        globalRes (dotFun y) (inst.eqSpace (U ∩ (U' ∪ U''))) :=
    eqFun_restrict_eq_globalRes_of_generator_values hU y
      (fun e he => hy e (Finset.mem_inter.1 he).2)
  have hGlueAgree :
      resLE (inf_le_left : W ⊓ inst.eqSpace U ≤ W) β =
        resLE (inf_le_right : W ⊓ inst.eqSpace U ≤ inst.eqSpace U)
          (inst.eqFun U) := by
    calc
      resLE (inf_le_left : W ⊓ inst.eqSpace U ≤ W) β =
          resLE hIleCommon
            (resLE hCommonleH'
              (resLE hH'U''W β)) := by
        rw [resLE_trans, resLE_trans]
      _ = resLE hIleCommon (resLE hCommonleH' β₀) := by
        rw [hβ₀_eq]
      _ = resLE hIleCommon
          (globalRes (dotFun y) (inst.eqSpace (U ∩ (U' ∪ U'')))) := by
        rw [hβ₀Common]
      _ = resLE hIleCommon (resLE hCommonleH (inst.eqFun U)) := by
        rw [hsideCommon]
      _ = resLE (inf_le_right : W ⊓ inst.eqSpace U ≤ inst.eqSpace U)
          (inst.eqFun U) := by
        rw [resLE_trans]
  obtain ⟨γ, hγW, hγU⟩ := exists_glue β (inst.eqFun U) hGlueAgree
  have hγU' :
      resLE (hH'W.trans (le_sup_left : W ≤ W ⊔ inst.eqSpace U)) γ =
        inst.eqFun U' := by
    calc
      resLE (hH'W.trans (le_sup_left : W ≤ W ⊔ inst.eqSpace U)) γ =
          resLE hH'W
            (resLE (le_sup_left : W ≤ W ⊔ inst.eqSpace U) γ) := by
        rw [resLE_trans]
      _ = resLE hH'W β := by rw [hγW]
      _ = inst.eqFun U' := hβU'
  have hγU'' :
      resLE (hH''W.trans (le_sup_left : W ≤ W ⊔ inst.eqSpace U)) γ =
        inst.eqFun U'' := by
    calc
      resLE (hH''W.trans (le_sup_left : W ≤ W ⊔ inst.eqSpace U)) γ =
          resLE hH''W
            (resLE (le_sup_left : W ≤ W ⊔ inst.eqSpace U) γ) := by
        rw [resLE_trans]
      _ = resLE hH''W β := by rw [hγW]
      _ = inst.eqFun U'' := hβU''
  obtain ⟨G, hG⟩ := γ.exists_extend
  obtain ⟨a, ha⟩ := exists_blockAnswer_vector G
  have haγ : globalRes (dotFun a) (W ⊔ inst.eqSpace U) = γ := by
    rw [globalRes, ha]
    exact hG
  have hGlobalRespects_of_restriction :
      ∀ {T : Finset E} (hHT : inst.eqSpace T ≤ W ⊔ inst.eqSpace U)
        (hγT : resLE hHT γ = inst.eqFun T),
        blockGlobalRespects (inst := inst) T (dotFun a) := by
    intro T hHT hγT
    unfold blockGlobalRespects
    calc
      resLE (le_top : inst.eqSpace T ≤ (⊤ : Submodule F2 (Space ι)))
          (globalRes (dotFun a) (⊤ : Submodule F2 (Space ι))) =
          resLE hHT
            (resLE (le_top : W ⊔ inst.eqSpace U ≤ (⊤ : Submodule F2 (Space ι)))
              (globalRes (dotFun a) (⊤ : Submodule F2 (Space ι)))) := by
        rw [resLE_trans]
      _ = resLE hHT (globalRes (dotFun a) (W ⊔ inst.eqSpace U)) := by
        rw [resLE_globalRes]
      _ = resLE hHT γ := by rw [haγ]
      _ = inst.eqFun T := hγT
  have hGU : blockGlobalRespects (inst := inst) U (dotFun a) :=
    hGlobalRespects_of_restriction
      (le_sup_right : inst.eqSpace U ≤ W ⊔ inst.eqSpace U) hγU
  have hGU' : blockGlobalRespects (inst := inst) U' (dotFun a) :=
    hGlobalRespects_of_restriction
      (hH'W.trans (le_sup_left : W ≤ W ⊔ inst.eqSpace U)) hγU'
  have hGU'' : blockGlobalRespects (inst := inst) U'' (dotFun a) :=
    hGlobalRespects_of_restriction
      (hH''W.trans (le_sup_left : W ≤ W ⊔ inst.eqSpace U)) hγU''
  have hGlobalW :
      globalRes (dotFun a) W = β := by
    calc
      globalRes (dotFun a) W =
          resLE (le_sup_left : W ≤ W ⊔ inst.eqSpace U)
            (globalRes (dotFun a) (W ⊔ inst.eqSpace U)) := by
        rw [resLE_globalRes]
      _ = resLE (le_sup_left : W ≤ W ⊔ inst.eqSpace U) γ := by rw [haγ]
      _ = β := hγW
  have hWleft : w.1 ≤ W :=
    (le_sup_left : w.1 ≤ w.1 ⊔ inst.eqSpace U'').trans
      (le_sup_left : w.1 ⊔ inst.eqSpace U'' ≤ W)
  have hWright : z.1 ≤ W :=
    (le_sup_left : z.1 ≤ z.1 ⊔ inst.eqSpace U').trans
      (le_sup_right : z.1 ⊔ inst.eqSpace U' ≤ W)
  have hGlobalWleft :
      resLE hWleft
        (globalRes (dotFun a) W) = g.1 := by
    calc
      resLE hWleft
          (globalRes (dotFun a) W) =
          resLE (le_sup_left : w.1 ≤ w.1 ⊔ inst.eqSpace U'')
            (resLE (le_sup_left : w.1 ⊔ inst.eqSpace U'' ≤ W)
              (globalRes (dotFun a) W)) := by
        rw [resLE_trans]
      _ = resLE (le_sup_left : w.1 ≤ w.1 ⊔ inst.eqSpace U'') φ := by
        rw [hGlobalW, hβleft]
      _ = g.1 := hφres
  have hGlobalWright :
      resLE hWright
        (globalRes (dotFun a) W) = h.1 := by
    calc
      resLE hWright
          (globalRes (dotFun a) W) =
          resLE (le_sup_left : z.1 ≤ z.1 ⊔ inst.eqSpace U')
            (resLE (le_sup_right : z.1 ⊔ inst.eqSpace U' ≤ W)
              (globalRes (dotFun a) W)) := by
        rw [resLE_trans]
      _ = resLE (le_sup_left : z.1 ≤ z.1 ⊔ inst.eqSpace U') ψ := by
        rw [hGlobalW, hβright]
      _ = h.1 := hψres
  have hsideV :
      (inst.sideCondition U).Respects (blockVertex_side_le v)
        (globalRes (dotFun a) v.1) := by
    change resLE (blockVertex_side_le v)
        (globalRes (dotFun a) v.1) = inst.eqFun U
    rw [resLE_globalRes]
    exact globalRes_eq_eqFun inst hU (fun e he =>
      satisfies_of_blockGlobalRespects hU hGU e he)
  have hsideW :
      (inst.sideCondition U').Respects (blockVertex_side_le w)
        (globalRes (dotFun a) w.1) := by
    change resLE (blockVertex_side_le w)
        (globalRes (dotFun a) w.1) = inst.eqFun U'
    rw [resLE_globalRes]
    exact globalRes_eq_eqFun inst hU' (fun e he =>
      satisfies_of_blockGlobalRespects hU' hGU' e he)
  let f₀ : BlockColor inst ell k U v :=
    ⟨globalRes (dotFun a) v.1, hsideV⟩
  let g₀ : BlockColor inst ell k U' w :=
    ⟨globalRes (dotFun a) w.1, hsideW⟩
  have hmap₀ : blockOneToOneColorEquiv hthin hOne f₀ = g₀ :=
    blockOneToOneColorEquiv_globalRes hthin hOne a hGU hGU'
      (f := f₀) (g := g₀) rfl rfl
  have hg₀ : g₀ = g := by
    apply Subtype.ext
    exact hGlobalWleft
  have hf₀ : f₀ = f := by
    apply (blockOneToOneColorEquiv hthin hOne).injective
    calc
      blockOneToOneColorEquiv hthin hOne f₀ = g₀ := hmap₀
      _ = g := hg₀
      _ = blockOneToOneColorEquiv hthin hOne f := hfg.symm
  have hfGlobal : f.1 = globalRes (dotFun a) v.1 := by
    simpa [f₀] using congrArg Subtype.val hf₀.symm
  have hhGlobal : h.1 = globalRes (dotFun a) z.1 := by
    exact hGlobalWright.symm
  exact blockTwoToTwoAgrees_of_globalRes
    (dotFun a) hGU hGU'' hfGlobal hhGlobal

omit [Fintype (Space ι)] in
/-- The accepted relation of `globalBlockEdgeConstraint` composes along a 1-to-1 edge `x y`
with `x ≠ z`: the edge `x z` exists, has the same kind as the edge `y z`, and accepts every pair
obtained by composing accepted pairs. Only this implication is proved: the 2-to-2 quotient
enumeration chosen for the edge `x z` is not identified with the composed one. -/
theorem globalBlockEdgeConstraint_trans_composeOne
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin)
    {ell k : ℕ} (hell : 1 ≤ ell)
    {x y z : GlobalBlockVertex inst ell k}
    (hxz : x ≠ z) {σ : Equiv.Perm (Fin (2 ^ ell))}
    {c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (hxy : globalBlockEdgeConstraint hthin hell x y =
      some (.oneToOne σ))
    (hyz : globalBlockEdgeConstraint hthin hell y z = some c) :
    ∃ c', globalBlockEdgeConstraint hthin hell x z = some c' ∧
      sameKind c c' ∧
        ∀ {a b d},
          accepts (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ) a b →
          accepts c b d → accepts c' a d := by
  rcases globalBlockEdgeConstraint_cases hthin hell hxy with
    ⟨hxyOne, hσ⟩ | ⟨hxyTwo, hσ⟩
  · have hσ' : σ = globalBlockOneToOnePermCanonical hthin hxyOne := by
      simpa [globalBlockOneToOneConstraint] using hσ
    rcases globalBlockEdgeConstraint_cases hthin hell hyz with
      ⟨hyzOne, hτ⟩ | ⟨hyzTwo, hτ⟩
    · obtain ⟨ρ, hEdge, hρ⟩ :=
        globalBlockEdgeConstraint_trans_oneToOne hthin hell hxz hxy (by
          simpa [hτ, globalBlockOneToOneConstraint] using hyz)
      refine ⟨Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) ρ,
        hEdge, ?_, ?_⟩
      · simpa [hτ] using (show sameKind
          (globalBlockOneToOneConstraint hthin hyzOne)
          (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) ρ) by
            simp [sameKind, globalBlockOneToOneConstraint])
      · intro a b d hab hbd
        have hτ' :
            c = globalBlockOneToOneConstraint hthin hyzOne := hτ
        have hbd' :
            accepts (globalBlockOneToOneConstraint hthin hyzOne) b d := by
          rw [← hτ']
          exact hbd
        have hτb :
            globalBlockOneToOnePermCanonical hthin hyzOne b = d := by
          simpa [globalBlockOneToOneConstraint, accepts] using hbd'
        have hσa : σ a = b := by
          simpa [accepts] using hab
        have hρa : ρ a = d := by
          calc
            ρ a = (σ.trans
                (globalBlockOneToOnePermCanonical hthin hyzOne)) a := by
              rw [hρ, hσ']
            _ = globalBlockOneToOnePermCanonical hthin hyzOne (σ a) := rfl
            _ = globalBlockOneToOnePermCanonical hthin hyzOne b := by
              rw [hσa]
            _ = d := hτb
        simpa [accepts] using hρa
    · have hXZ := blockOneToOne_trans_twoToTwo hthin hxyOne hyzTwo
      have hEdge := globalBlockEdgeConstraint_of_twoToTwo
        hthin hell hxz hXZ
      refine ⟨globalBlockTwoToTwoConstraint hthin hell hXZ, hEdge, ?_, ?_⟩
      · simpa [hτ] using (show sameKind
          (globalBlockTwoToTwoConstraint hthin hell hyzTwo)
          (globalBlockTwoToTwoConstraint hthin hell hXZ) by
            simp [sameKind, globalBlockTwoToTwoConstraint])
      · intro a b d hab hbd
        have hfirst :
            accepts (globalBlockOneToOneConstraint hthin hxyOne) a b := by
          rw [globalBlockOneToOneConstraint, ← hσ']
          exact hab
        have hsecond :
            accepts (globalBlockTwoToTwoConstraint hthin hell hyzTwo) b d := by
          rw [← hτ]
          exact hbd
        have hfg :
            globalBlockOneToOneColorEquivCanonical hthin hxyOne
                ((globalBlockColorEquivFin x).symm a) =
              (globalBlockColorEquivFin y).symm b :=
          (accepts_globalBlockOneToOneConstraint_iff hthin hxyOne a b).1 hfirst
        have hgh :
            blockTwoToTwoAgrees
              ((globalBlockColorEquivFin y).symm b)
              ((globalBlockColorEquivFin z).symm d) :=
          (accepts_globalBlockTwoToTwoConstraint_iff
            hthin hell hyzTwo b d).1 hsecond
        have hfg' :
            blockOneToOneColorEquiv hthin hxyOne
                ((globalBlockColorEquivFin x).symm a) =
              (globalBlockColorEquivFin y).symm b := by
          rw [← globalBlockOneToOneColorEquivCanonical_eq_blockOneToOneColorEquiv
            hthin hxyOne]
          exact hfg
        exact (accepts_globalBlockTwoToTwoConstraint_iff
          hthin hell hXZ a d).2
          (blockOneToOneColorEquiv_trans_twoToTwoAgrees
            hthin hxyOne hfg' hgh)
  · cases hσ

/-- The edge map of the global block game: the identity 1-to-1 constraint on the diagonal and
`globalBlockEdgeConstraint` off it. -/
noncomputable def globalBlockGameConstraint
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (x y : GlobalBlockVertex inst ell k) :
    Option (Constraint (2 ^ ell) (2 ^ (ell - 1))) := by
  classical
  exact if h : x = y then
      some (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1)
    else globalBlockEdgeConstraint hthin hell x y

omit [Fintype (Space ι)] in
theorem globalBlockGameConstraint_diagonal
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    (x : GlobalBlockVertex inst ell k) :
    globalBlockGameConstraint hthin hell x x =
      some (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1) := by
  simp [globalBlockGameConstraint]

omit [Fintype (Space ι)] in
theorem globalBlockGameConstraint_of_ne
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    {x y : GlobalBlockVertex inst ell k} (hne : x ≠ y) :
    globalBlockGameConstraint hthin hell x y =
      globalBlockEdgeConstraint hthin hell x y := by
  simp [globalBlockGameConstraint, hne]

omit [Fintype (Space ι)] in
theorem globalBlockGameConstraint_valid
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    {x y : GlobalBlockVertex inst ell k}
    {c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (h : globalBlockGameConstraint hthin hell x y = some c) :
    validConstraint c := by
  by_cases hxy : x = y
  · subst y
    have hc : c = Constraint.oneToOne
        (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1 := by
      exact Option.some.inj
        (h.symm.trans (globalBlockGameConstraint_diagonal hthin hell x))
    subst c
    trivial
  · rw [globalBlockGameConstraint_of_ne hthin hell hxy] at h
    exact globalBlockEdgeConstraint_valid hthin hell h

omit [Fintype (Space ι)] in
theorem globalBlockGameConstraint_symmetric
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell)
    {x y : GlobalBlockVertex inst ell k}
    {c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (h : globalBlockGameConstraint hthin hell x y = some c) :
    ∃ c', globalBlockGameConstraint hthin hell y x = some c' ∧
      sameKind c c' ∧
        ∀ {a b}, accepts c a b ↔ accepts c' b a := by
  by_cases hxy : x = y
  · subst y
    have hc : c = Constraint.oneToOne
        (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1 := by
      exact Option.some.inj
        (h.symm.trans (globalBlockGameConstraint_diagonal hthin hell x))
    subst c
    refine ⟨Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1,
      globalBlockGameConstraint_diagonal hthin hell x, ?_, ?_⟩
    · simp [sameKind]
    · intro a b
      simp [accepts, eq_comm]
  · have hraw : globalBlockEdgeConstraint hthin hell x y = some c := by
      simpa [globalBlockGameConstraint, hxy] using h
    obtain ⟨c', hraw', hkind, hiff⟩ :=
      globalBlockEdgeConstraint_symmetric hthin hell hraw
    refine ⟨c', ?_, hkind, hiff⟩
    simpa [globalBlockGameConstraint, hxy, Ne.symm hxy] using hraw'

omit [Fintype (Space ι)] in
theorem globalBlockGameConstraint_transitive
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin)
    {ell k : ℕ} (hell : 1 ≤ ell)
    {x y z : GlobalBlockVertex inst ell k}
    {σ : Equiv.Perm (Fin (2 ^ ell))}
    {c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (hxy : globalBlockGameConstraint hthin hell x y =
      some (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ))
    (hyz : globalBlockGameConstraint hthin hell y z = some c) :
    ∃ c', globalBlockGameConstraint hthin hell x z = some c' ∧
      sameKind c c' ∧
        ∀ {a b d},
          accepts (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ) a b →
          accepts c b d → accepts c' a d := by
  by_cases hxyEq : x = y
  · subst y
    have hσ : σ = 1 := by
      have hσ0 :
          Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1 =
            Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ :=
        Option.some.inj
          ((globalBlockGameConstraint_diagonal hthin hell x).symm.trans hxy)
      cases hσ0
      rfl
    subst σ
    refine ⟨c, hyz, ?_, ?_⟩
    · cases c <;> simp [sameKind]
    · intro a b d hab hbd
      have hab' : a = b := by simpa [accepts] using hab
      simpa [hab'] using hbd
  · by_cases hyzEq : y = z
    · subst z
      have hc : c = Constraint.oneToOne
          (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1 := by
        exact Option.some.inj
          (hyz.symm.trans (globalBlockGameConstraint_diagonal hthin hell y))
      subst c
      refine ⟨Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ,
        hxy, ?_, ?_⟩
      · simp [sameKind]
      · intro a b d hab hbd
        have hbd' : b = d := by simpa [accepts] using hbd
        simpa [hbd'] using hab
    · by_cases hxzEq : x = z
      · subst z
        obtain ⟨c', hrev, hkind, hiff⟩ :=
          globalBlockGameConstraint_symmetric hthin hell hxy
        have hc' : c' = c := Option.some.inj (hrev.symm.trans hyz)
        subst c'
        cases c with
        | oneToOne τ =>
            refine ⟨Constraint.oneToOne
              (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1,
              globalBlockGameConstraint_diagonal hthin hell x, ?_, ?_⟩
            · simp [sameKind]
            · intro a b d hab hbd
              have hfirst_db :
                  accepts
                    (Constraint.oneToOne
                      (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ) d b :=
                (hiff (a := d) (b := b)).2 hbd
              have hσa : σ a = b := by simpa [accepts] using hab
              have hσd : σ d = b := by simpa [accepts] using hfirst_db
              have had : a = d := σ.injective (hσa.trans hσd.symm)
              simp [accepts, had]
        | twoToTwo π₁ π₂ =>
            simp [sameKind] at hkind
      · have hxyRaw :
            globalBlockEdgeConstraint hthin hell x y =
              some (Constraint.oneToOne
                (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ) := by
          simpa [globalBlockGameConstraint, hxyEq] using hxy
        have hyzRaw : globalBlockEdgeConstraint hthin hell y z = some c := by
          simpa [globalBlockGameConstraint, hyzEq] using hyz
        obtain ⟨c', hraw, hkind, himp⟩ :=
          globalBlockEdgeConstraint_trans_composeOne hthin hell hxzEq
            hxyRaw hyzRaw
        refine ⟨c', ?_, hkind, himp⟩
        simpa [globalBlockGameConstraint, hxzEq] using hraw

/-- The global block game of the Khot–Minzer–Safra construction: vertices are the global block
vertices, labels lie in `Fin (2 ^ ell)`, and the edges carry the fixed-alphabet 1-to-1 and 2-to-2
constraints; it satisfies the validity, diagonal, symmetry and transitivity axioms of
`TransitiveGame.Game`. -/
noncomputable def globalBlockGame
    {inst : ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell) :
    Game (GlobalBlockVertex inst ell k) (2 ^ ell) (2 ^ (ell - 1)) where
  edge := globalBlockGameConstraint hthin hell
  valid_edge := globalBlockGameConstraint_valid hthin hell
  diagonal := globalBlockGameConstraint_diagonal hthin hell
  symmetric := globalBlockGameConstraint_symmetric hthin hell
  transitive := globalBlockGameConstraint_transitive hthin hell

end
end OuterPoints
end UniqueGames.KMS
