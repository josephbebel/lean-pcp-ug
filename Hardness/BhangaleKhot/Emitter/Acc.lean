import Hardness.BhangaleKhot.Emitter.Weight
import Hardness.BhangaleKhot.Emitter.Unfold

/-!
# The emitted constraint is the folded constraint

Fix a valid edge slot `q` with A-anchor `a* = ancA q` and B-anchor `b* = ancB q`.  Number the
labels of the class `C = [aV a*]` by their values on the anchor's basis `basA a*`, and the labels of
the B-vertex by their values on `basB b*`.  Then the emitted affine map computes the folded
projection in these coordinates (`accFn_eq`):

`accFn q (coords τ) s = (unfold τ at q) (basB b* s)`.

The proof pulls the global decomposition `Y_s = ya + za + zq` (`ya ∈ L_{a*}`, `za ∈ H_{a*}`,
`zq ∈ H_q`) back to the joint local pattern, where `accW` found one, pushes the chosen local
decomposition forward again (`pull` is injective on the embedded vectors), and evaluates with
`unfold_apply_of_split`.  The same identity shows that the raw linear part is onto
(`accMraw_surjective`), so the emitter never falls back to its default constraint on a valid slot.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

open scoped BigOperators
open Boolean Grassmann

variable {Pa : Params} {I : BundledThreeLin} (hk : 0 < Pa.k)

/-! ## Bases of the slot subspaces -/

theorem bvecs_eq {d d' : ℕ} {W : Submodule F2 (Fin d → F2)} (hW : Module.finrank F2 W = d')
    (i : Fin d') : bvecs W d' i = (Module.finBasisOfFinrankEq F2 W hW i : Fin d → F2) := by
  unfold bvecs
  rw [dif_pos hW]

/-- The basis of the embedded subspace `emb μ_t (W)` obtained by pushing the fixed basis
`Module.finBasisOfFinrankEq` of `W` (of dimension `d'`) through `emb μ_t`. -/
def embBasis {t : ℕ} (ht : validT I Pa.k t = true) {W : Submodule F2 (Fin (3 * Pa.k) → F2)}
    {d' : ℕ} (hW : Module.finrank F2 W = d') :
    Module.Basis (Fin d') F2 (W.map (emb (μ hk ht))) :=
  (Module.finBasisOfFinrankEq F2 W hW).map
    (Submodule.equivMapOfInjective _ (emb_injective (μ_injective hk ht)) W)

theorem embBasis_apply {t : ℕ} (ht : validT I Pa.k t = true)
    {W : Submodule F2 (Fin (3 * Pa.k) → F2)} {d' : ℕ} (hW : Module.finrank F2 W = d') (i : Fin d') :
    ((embBasis hk ht hW i : W.map (emb (μ hk ht))) : Space (Fin I.n))
      = emb (μ hk ht) (bvecs W d' i) := by
  rw [bvecs_eq hW]
  rfl

/-- The basis of an A-slot's subspace. -/
def basA {a : ℕ} (ha : validA Pa I a = true) : Module.Basis (Fin (Pa.e + 1)) F2 (aV hk ha).L :=
  embBasis hk (validA_spec ha).1 (finrank_grOf (validA_spec ha).2.1)

/-- The basis of a B-slot's subspace. -/
def basB {b : ℕ} (hb : validB Pa I b = true) : Module.Basis (Fin Pa.e) F2 (bV hk hb).L :=
  embBasis hk (validB_spec hb).1 (finrank_grOf (validB_spec hb).2.1)

theorem basA_apply {a : ℕ} (ha : validA Pa I a = true) (i : Fin (Pa.e + 1)) :
    ((basA hk ha i : (aV hk ha).L) : Space (Fin I.n))
      = emb (μ hk (validA_spec ha).1) (bvecs (grOf (3 * Pa.k) (Pa.e + 1) (aC Pa a)) (Pa.e + 1) i) :=
  embBasis_apply hk _ _ i

theorem basB_apply {b : ℕ} (hb : validB Pa I b = true) (s : Fin Pa.e) :
    ((basB hk hb s : (bV hk hb).L) : Space (Fin I.n))
      = emb (μ hk (validB_spec hb).1) (bvecs (grOf (3 * Pa.k) Pa.e (bC Pa b)) Pa.e s) :=
  embBasis_apply hk _ _ s

/-! ## The anchors -/

include hk

theorem validA_ancA {q : ℕ} (h : validE Pa I q = true) : validA Pa I (ancA Pa I q) = true :=
  (grep_spec (keyA_rel hk I.regular.thin) (fun _ ha => validA_lt ha) (validA_qA h)).2.1

theorem mk_aV_ancA {q : ℕ} (h : validE Pa I q = true) :
    (FoldedVertex.mk (aV hk (validA_ancA hk h)) : FoldedVertex I.regular.thin Pa.k (Pa.e + 1))
      = FoldedVertex.mk (aV hk (validA_qA h)) := by
  have := (grep_spec (keyA_rel hk I.regular.thin) (fun _ ha => validA_lt ha) (validA_qA h)).2.2
  unfold keyA at this
  split_ifs at this <;> first
    | exact Option.some_inj.1 this
    | exact absurd (validA_qA h) ‹_›
    | exact absurd (validA_ancA hk h) ‹_›
    | cases this

theorem validB_ancB {q : ℕ} (h : validE Pa I q = true) : validB Pa I (ancB Pa I q) = true :=
  (grep_spec (keyB_rel (I := I) hk) (fun _ hb => validB_lt hb) (validE_spec h).1).2.1

theorem bV_ancB {q : ℕ} (h : validE Pa I q = true) :
    bV hk (validB_ancB hk h) = bV hk (validE_spec h).1 := by
  have := (grep_spec (keyB_rel (I := I) hk) (fun _ hb => validB_lt hb) (validE_spec h).1).2.2
  unfold keyB at this
  split_ifs at this <;> first
    | exact Option.some_inj.1 this
    | exact absurd (validE_spec h).1 ‹_›
    | exact absurd (validB_ancB hk h) ‹_›
    | cases this

/-- The edge's B-subspace sits in its A-subspace. -/
theorem bL_le_aL {q : ℕ} (h : validE Pa I q = true) :
    (bV hk (validE_spec h).1).L ≤ (aV hk (validA_qA h)).L := by
  obtain ⟨hb, hc, hE⟩ := validE_spec h
  show (grOf (3 * Pa.k) Pa.e (bC Pa (qB Pa q))).map (emb (μ hk (validB_spec hb).1))
    ≤ (grOf (3 * Pa.k) (Pa.e + 1) (aC Pa (qA Pa q))).map (emb (μ hk (validA_spec (validA_qA h)).1))
  have e : (grOf (3 * Pa.k) (Pa.e + 1) (aC Pa (qA Pa q))).map
        (emb (μ hk (validA_spec (validA_qA h)).1))
      = (grOf (3 * Pa.k) (Pa.e + 1) (qC Pa q)).map (emb (μ hk (validB_spec hb).1)) := by
    rw [μ_congr hk (qA_aT hc.1) (validA_spec (validA_qA h)).1 (validB_spec hb).1, qA_aC hc.1]
  rw [e]
  exact Submodule.map_mono hE

theorem basB_mem {q : ℕ} (h : validE Pa I q = true) (s : Fin Pa.e) :
    ((basB hk (validB_ancB hk h) s : (bV hk (validB_ancB hk h)).L) : Space (Fin I.n))
      ∈ (aV hk (validA_qA h)).L := by
  exact bL_le_aL hk h ((le_of_eq (congrArg BVertex.L (bV_ancB hk h)))
    (basB hk (validB_ancB hk h) s).2)

/-! ## The joint pattern of an edge -/

theorem allValid_acc {q : ℕ} (h : validE Pa I q = true) :
    AllValid I Pa.k [aT Pa (ancA Pa I q), bT Pa (qB Pa q), bT Pa (ancB Pa I q)] 3 :=
  allValid_three (validA_spec (validA_ancA hk h)).1
    (validB_spec (validE_spec h).1).1 (validB_spec (validB_ancB hk h)).1

/-! ## The local decomposition is the global one -/

omit hk in
theorem rhsV_eqF {t : ℕ} (hm : 0 < I.m) (j : ℕ) :
    rhsV I (eqOf I t j) = I.inst.rhs (eqF hm t j) := by
  unfold rhsV
  rw [dif_pos (eqOf_lt hm j)]
  rfl

omit hk in
theorem pull_lin_comb {N n₁ n₂ : ℕ} (ν : Fin N → Fin I.n) (x : Space (Fin I.n))
    (a : Fin n₁ → Space (Fin I.n)) (b c : Fin n₂ → Space (Fin I.n)) (wa : Fin n₁ → F2)
    (wb wc : Fin n₂ → F2) :
    (pull ν x = ∑ i, wa i • pull ν (a i) + ∑ j, wb j • pull ν (b j) + ∑ j, wc j • pull ν (c j))
      ↔ pull ν x = pull ν (∑ i, wa i • a i + ∑ j, wb j • b j + ∑ j, wc j • c j) := by
  simp only [map_add, map_sum, map_smul]

/-- A coefficient triple `w` solves the local decomposition problem `AccDecomp` of an edge slot
exactly when the corresponding global identity holds: the `s`-th basis vector of the B-anchor's
subspace equals `∑ᵢ w₁ᵢ (A-anchor basis)ᵢ + ∑ⱼ w₂ⱼ (A-anchor equation vector)ⱼ
+ ∑ⱼ w₃ⱼ (edge-tuple equation vector)ⱼ`. -/
theorem accDecomp_iff {q : ℕ} (h : validE Pa I q = true) (s : Fin Pa.e)
    (w : (Fin (Pa.e + 1) → F2) × (Fin Pa.k → F2) × (Fin Pa.k → F2)) :
    AccDecomp Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q)) s w ↔
      emb (μ hk (validB_spec (validB_ancB hk h)).1)
          (bvecs (grOf (3 * Pa.k) Pa.e (bC Pa (ancB Pa I q))) Pa.e s)
        = ∑ i, w.1 i • emb (μ hk (validA_spec (validA_ancA hk h)).1)
            (bvecs (grOf (3 * Pa.k) (Pa.e + 1) (aC Pa (ancA Pa I q))) (Pa.e + 1) i)
          + ∑ j, w.2.1 j • emb (μ hk (validA_spec (validA_ancA hk h)).1) (blkVec Pa.k j)
          + ∑ j, w.2.2 j • emb (μ hk (validB_spec (validE_spec h).1).1) (blkVec Pa.k j) := by
  have hv := allValid_acc hk h
  unfold AccDecomp accPat
  simp only [blkMap_apply hk hv]
  rw [pull_lin_comb]
  constructor
  · intro heq
    refine pull_injOn (emb_mem_suppSub' hk hv (by norm_num : 2 < 3) _) ?_ heq
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (emb_mem_suppSub' hk hv (by norm_num : 0 < 3) _)
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (emb_mem_suppSub' hk hv (by norm_num : 0 < 3) _)
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (emb_mem_suppSub' hk hv (by norm_num : 1 < 3) _)
  · intro heq
    exact congrArg (pull (νJ hk hv)) heq

/-- The equation space `H` of the edge's own A-slot, as the embedded local equation space of the
B-slot's tuple. -/
theorem aV_qA_H {q : ℕ} (h : validE Pa I q = true) :
    (aV hk (validA_qA h)).H = (Hloc Pa.k).map (emb (μ hk (validB_spec (validE_spec h).1).1)) := by
  rw [map_emb_Hloc]
  show I.inst.eqSpace (Uof hk (validA_spec (validA_qA h)).1) = _
  rw [Uof_congr hk (qA_aT (validE_spec h).2.1.1) _ (validB_spec (validE_spec h).1).1]

theorem exists_emb_sum_blkVec {t : ℕ} (ht : validT I Pa.k t = true) {z : Space (Fin I.n)}
    (hz : z ∈ (Hloc Pa.k).map (emb (μ hk ht))) :
    ∃ c : Fin Pa.k → F2, ∑ j, c j • emb (μ hk ht) (blkVec Pa.k j) = z := by
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hz'
  refine ⟨c, ?_⟩
  rw [← hc, map_sum]
  simp only [map_smul]

/-- **The global decomposition exists.**  For each `s`, some `w` solves `AccDecomp` at the edge
slot `q`: the `s`-th B-anchor basis vector is `ya + za + zq` with `ya ∈ L_{a*}`, `za ∈ H_{a*}`
and `zq ∈ H_q`. -/
theorem exists_accDecomp {q : ℕ} (h : validE Pa I q = true) (s : Fin Pa.e) :
    ∃ w, AccDecomp Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q)) s w := by
  set haA := validA_ancA hk h
  set hA := validA_qA h
  have hC := mk_aV_ancA hk h
  have hY := basB_mem hk h s
  -- through the representative
  obtain ⟨r, hr, zq, hzq, hsum⟩ := Submodule.mem_sup.1 (FoldedVertex.le_sup_repSpace hC.symm hY)
  have hrA : r ∈ (aV hk haA).L ⊔ (aV hk haA).H := by
    rw [FoldedVertex.sup_eq_of_mk_eq (rfl : (FoldedVertex.mk (aV hk haA) :
      FoldedVertex I.regular.thin Pa.k (Pa.e + 1)) = FoldedVertex.mk (aV hk haA))]
    exact Submodule.mem_sup_left hr
  obtain ⟨ya, hya, za, hza, hsum'⟩ := Submodule.mem_sup.1 hrA
  -- coefficients
  set lc := (basA hk haA).repr ⟨ya, hya⟩
  have hlc : ∑ i, lc i • ((basA hk haA i : (aV hk haA).L) : Space (Fin I.n)) = ya := by
    have := (basA hk haA).sum_repr ⟨ya, hya⟩
    have := congrArg Subtype.val this
    rw [Submodule.coe_sum] at this
    simpa using this
  rw [aV_H] at hza
  obtain ⟨μa, hμa⟩ := exists_emb_sum_blkVec hk _ hza
  rw [aV_qA_H hk h] at hzq
  obtain ⟨μq, hμq⟩ := exists_emb_sum_blkVec hk _ hzq
  refine ⟨(lc, μa, μq), (accDecomp_iff hk h s _).2 ?_⟩
  simp only
  rw [hμa, hμq]
  simp only [basA_apply] at hlc
  rw [hlc, hsum', hsum, ← basB_apply]

/-- **The chosen local decomposition is a global one**: the coefficients `accW` picks satisfy
`AccDecomp`. -/
theorem accW_global {q : ℕ} (h : validE Pa I q = true) (s : Fin Pa.e) :
    AccDecomp Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q)) s
      (accW Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q)) s) := by
  have hex := exists_accDecomp hk h s
  unfold accW
  rw [dif_pos hex]
  exact hex.choose_spec

/-! ## The folded projection in anchor coordinates -/

/-- The coordinates of a class label: its unfolding at the A-anchor, on the anchor's basis. -/
def coordsA {a : ℕ} (ha : validA Pa I a = true)
    (τ : LocalFun (FoldedVertex.mk (aV hk ha) : FoldedVertex I.regular.thin Pa.k (Pa.e + 1)).repSpace) :
    Fin (Pa.e + 1) → F2 :=
  fun i => FoldedVertex.unfold τ rfl (basA hk ha i)

omit hk in
theorem eqFun_apply' (U : Finset (Fin I.m)) (z : I.inst.eqSpace U) :
    I.inst.eqFun U z = dotFun (I.inst.rhsWitness U) z := rfl

/-- **The unfolded label at the edge, on the B-anchor's basis, is the raw local affine map.** -/
theorem unfold_basB_eq {q : ℕ} (h : validE Pa I q = true)
    (τ : LocalFun (FoldedVertex.mk (aV hk (validA_ancA hk h)) :
      FoldedVertex I.regular.thin Pa.k (Pa.e + 1)).repSpace) (s : Fin Pa.e) :
    FoldedVertex.unfold τ (mk_aV_ancA hk h).symm ⟨_, basB_mem hk h s⟩
      = accMraw Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q))
          (coordsA hk (validA_ancA hk h) τ) s
        + accρraw Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q))
          (rhsVec I Pa.k (aT Pa (ancA Pa I q))) (rhsVec I Pa.k (bT Pa (qB Pa q))) s := by
  set w := accW Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q)) s with hwdef
  have hG := (accDecomp_iff hk h s w).1 (accW_global hk h s)
  have htA := (validA_spec (validA_ancA hk h)).1
  have htQ := (validB_spec (validE_spec h).1).1
  have hm := m_pos_of_validT hk htA
  have hmQ := m_pos_of_validT hk htQ
  -- the three parts, as members of the right subspaces
  set ya : (aV hk (validA_ancA hk h)).L := ∑ i, w.1 i • basA hk (validA_ancA hk h) i
  have hza : ∑ j, w.2.1 j • emb (μ hk htA) (blkVec Pa.k j) ∈ (aV hk (validA_ancA hk h)).H := by
    rw [aV_H]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  have hzb : ∑ j, w.2.2 j • emb (μ hk htQ) (blkVec Pa.k j) ∈ (aV hk (validA_qA h)).H := by
    rw [aV_qA_H hk h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  have hx : ((⟨_, basB_mem hk h s⟩ : (aV hk (validA_qA h)).L) : Space (Fin I.n))
      = (ya : Space (Fin I.n)) + (⟨_, hza⟩ : (aV hk (validA_ancA hk h)).H) + (⟨_, hzb⟩ : (aV hk (validA_qA h)).H) := by
    simp only [ya, Submodule.coe_sum, Submodule.coe_smul, basA_apply]
    rw [basB_apply]
    exact hG
  rw [unfold_apply_of_split (rfl : (FoldedVertex.mk (aV hk (validA_ancA hk h)) :
    FoldedVertex I.regular.thin Pa.k (Pa.e + 1)) = _) (mk_aV_ancA hk h).symm τ _ ya _ _ hx]
  -- evaluate the three parts
  have e1 : FoldedVertex.unfold τ rfl ya
      = ∑ i, w.1 i * coordsA hk (validA_ancA hk h) τ i := by
    simp only [ya, map_sum, map_smul, smul_eq_mul, coordsA]
  have e2 : I.inst.eqFun (aV hk (validA_ancA hk h)).U ⟨_, hza⟩
      = ∑ j, w.2.1 j * rhsVec I Pa.k (aT Pa (ancA Pa I q)) j := by
    rw [eqFun_apply']
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [emb_blkVec hk htA j.2, dotFun_rhsWitness_eqVec _ (aV hk (validA_ancA hk h)).legit
      ((mem_Uof hk htA).2 ⟨j, j.2, rfl⟩)]
    unfold rhsVec
    rw [rhsV_eqF hm]
  have e3 : I.inst.eqFun (aV hk (validA_qA h)).U ⟨_, hzb⟩
      = ∑ j, w.2.2 j * rhsVec I Pa.k (bT Pa (qB Pa q)) j := by
    rw [eqFun_apply']
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hU : (aV hk (validA_qA h)).U = Uof hk htQ :=
      Uof_congr hk (qA_aT (validE_spec h).2.1.1) (validA_spec (validA_qA h)).1 htQ
    rw [emb_blkVec hk htQ j.2, hU, dotFun_rhsWitness_eqVec _ (legit_Uof hk htQ)
      ((mem_Uof hk htQ).2 ⟨j, j.2, rfl⟩)]
    unfold rhsVec
    rw [rhsV_eqF hmQ]
  rw [e1, e2, e3]
  unfold accMraw accρraw
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hwdef]
  ring

/-- The edge's B-anchor basis vectors, inside the edge's A-subspace. -/
def Yq {q : ℕ} (h : validE Pa I q = true) (s : Fin Pa.e) : (aV hk (validA_qA h)).L :=
  ⟨_, basB_mem hk h s⟩

theorem Yq_linearIndependent {q : ℕ} (h : validE Pa I q = true) :
    LinearIndependent F2 (Yq hk h) := by
  have hle : (bV hk (validB_ancB hk h)).L ≤ (aV hk (validA_qA h)).L :=
    (le_of_eq (congrArg BVertex.L (bV_ancB hk h))).trans (bL_le_aL hk h)
  have := (basB hk (validB_ancB hk h)).linearIndependent.map'
    (Submodule.inclusion hle) (Submodule.ker_inclusion _ _ hle)
  exact this

/-- **Every value pattern on the B-anchor basis is reached by some class label.** -/
theorem exists_label_of_values {q : ℕ} (h : validE Pa I q = true) (u : Fin Pa.e → F2) :
    ∃ τ : LocalFun (FoldedVertex.mk (aV hk (validA_ancA hk h)) :
        FoldedVertex I.regular.thin Pa.k (Pa.e + 1)).repSpace,
      ∀ s, FoldedVertex.unfold τ (mk_aV_ancA hk h).symm (Yq hk h s) = u s := by
  classical
  set bp := Module.Basis.span (Yq_linearIndependent hk h)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (bp.constr F2 u)
  obtain ⟨τ, hτ⟩ := (FoldedEdge.unfold_bijective (mk_aV_ancA hk h).symm).2 g
  refine ⟨τ, fun s => ?_⟩
  have hτ' : FoldedVertex.unfold τ (mk_aV_ancA hk h).symm = g := hτ
  rw [hτ']
  have := congrArg (fun f => f (bp s)) hg
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
    Module.Basis.constr_basis] at this
  rw [← this, Module.Basis.span_apply]

/-- **The raw linear part is onto** on a valid edge slot. -/
theorem accMraw_surjective {q : ℕ} (h : validE Pa I q = true) :
    Function.Surjective (accMraw Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q))) := by
  intro u
  set ρ := accρraw Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q))
    (rhsVec I Pa.k (aT Pa (ancA Pa I q))) (rhsVec I Pa.k (bT Pa (qB Pa q)))
  obtain ⟨τ, hτ⟩ := exists_label_of_values hk h (u + ρ)
  refine ⟨coordsA hk (validA_ancA hk h) τ, funext fun s => ?_⟩
  have h1 := unfold_basB_eq hk h τ s
  have h2 := hτ s
  unfold Yq at h2
  rw [h2] at h1
  have : u s + ρ s = _ + ρ s := h1
  exact (add_right_cancel this).symm

/-- **The emitted constraint, in anchor coordinates, is the folded projection.** -/
theorem accFn_eq {q : ℕ} (h : validE Pa I q = true)
    (τ : LocalFun (FoldedVertex.mk (aV hk (validA_ancA hk h)) :
      FoldedVertex I.regular.thin Pa.k (Pa.e + 1)).repSpace) (s : Fin Pa.e) :
    accFn Pa I q (coordsA hk (validA_ancA hk h) τ) s
      = FoldedVertex.unfold τ (mk_aV_ancA hk h).symm (Yq hk h s) := by
  unfold accFn accM accρ
  rw [if_pos (accMraw_surjective hk h), if_pos (accMraw_surjective hk h)]
  exact (unfold_basB_eq hk h τ s).symm

end Hardness.BhangaleKhot.Poly.FE
