import Hardness.BhangaleKhot.Emitter.Acc

/-!
# Per-edge acceptance: the emitted table is the folded constraint

Labels of a class `C` are numbered by their unfolded values on the basis of any first member
(`coordA'`), labels of a B-vertex `v` by their values on the basis of any B-slot naming it
(`coordB'`); both are bijections.  At a valid edge slot `q`, the folded game accepts a pair of
labels exactly when the emitted affine map sends the A-coordinates to the B-coordinates
(`accepts_gOf_iff`).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

open scoped BigOperators
open Grassmann Boolean

variable {Pa : Params} {I : BundledThreeLin} (hk : 0 < Pa.k)

/-! ## Coordinates of class labels -/

/-- The coordinates of a label of a class `C` against a member A-slot's basis. -/
def coordA' {a : ℕ} (ha : validA Pa I a = true) {C : FoldedVertex I.regular.thin Pa.k (Pa.e + 1)}
    (e : FoldedVertex.mk (aV hk ha) = C) (τ : LocalFun C.repSpace) : Fin (Pa.e + 1) → F2 :=
  fun i => FoldedVertex.unfold τ e (basA hk ha i)

theorem coordA'_bijective {a : ℕ} (ha : validA Pa I a = true)
    {C : FoldedVertex I.regular.thin Pa.k (Pa.e + 1)} (e : FoldedVertex.mk (aV hk ha) = C) :
    Function.Bijective (coordA' hk ha e) := by
  have hu := FoldedEdge.unfold_bijective e
  constructor
  · intro τ τ' hττ
    apply hu.1
    exact (basA hk ha).ext fun i => congrFun hττ i
  · intro v
    obtain ⟨τ, hτ⟩ := hu.2 ((basA hk ha).constr F2 v)
    refine ⟨τ, funext fun i => ?_⟩
    show FoldedVertex.unfold τ e (basA hk ha i) = v i
    have hτ' : FoldedVertex.unfold τ e = (basA hk ha).constr F2 v := hτ
    rw [hτ', Module.Basis.constr_basis]

/-- The coordinate numbering of a class's labels, as an equivalence. -/
def coordEquivA {a : ℕ} (ha : validA Pa I a = true)
    {C : FoldedVertex I.regular.thin Pa.k (Pa.e + 1)} (e : FoldedVertex.mk (aV hk ha) = C) :
    LocalFun C.repSpace ≃ (Fin (Pa.e + 1) → F2) :=
  Equiv.ofBijective _ (coordA'_bijective hk ha e)

theorem coordA'_congr {a a' : ℕ} (haa : a = a') (ha : validA Pa I a = true)
    (ha' : validA Pa I a' = true) {C : FoldedVertex I.regular.thin Pa.k (Pa.e + 1)}
    (e : FoldedVertex.mk (aV hk ha) = C) (e' : FoldedVertex.mk (aV hk ha') = C)
    (τ : LocalFun C.repSpace) : coordA' hk ha e τ = coordA' hk ha' e' τ := by
  subst haa
  rfl

theorem basB_mem_of {b : ℕ} (hb : validB Pa I b = true) {v : BVertex (Fin I.n) (Pa.e + 1)}
    (e : bV hk hb = v) (s : Fin Pa.e) : ((basB hk hb s : (bV hk hb).L) : Space (Fin I.n)) ∈ v.L :=
  (le_of_eq (congrArg BVertex.L e)) (basB hk hb s).2

/-- The coordinates of a label of a B-vertex `v` against a B-slot's basis. -/
def coordB' {b : ℕ} (hb : validB Pa I b = true) {v : BVertex (Fin I.n) (Pa.e + 1)}
    (e : bV hk hb = v) (f : LocalFun v.L) : Fin Pa.e → F2 :=
  fun s => f ⟨_, basB_mem_of hk hb e s⟩

/-- The B-slot's basis, as a basis of `v`. -/
def basBv {b : ℕ} (hb : validB Pa I b = true) {v : BVertex (Fin I.n) (Pa.e + 1)}
    (e : bV hk hb = v) : Module.Basis (Fin Pa.e) F2 v.L :=
  (basB hk hb).map (LinearEquiv.ofEq _ _ (congrArg BVertex.L e))

theorem basBv_apply {b : ℕ} (hb : validB Pa I b = true) {v : BVertex (Fin I.n) (Pa.e + 1)}
    (e : bV hk hb = v) (s : Fin Pa.e) : basBv hk hb e s = ⟨_, basB_mem_of hk hb e s⟩ := rfl

theorem coordB'_bijective {b : ℕ} (hb : validB Pa I b = true) {v : BVertex (Fin I.n) (Pa.e + 1)}
    (e : bV hk hb = v) : Function.Bijective (coordB' hk hb e) := by
  constructor
  · intro f f' hff
    exact (basBv hk hb e).ext fun s => congrFun hff s
  · intro u
    refine ⟨(basBv hk hb e).constr F2 u, funext fun s => ?_⟩
    show (basBv hk hb e).constr F2 u ⟨_, basB_mem_of hk hb e s⟩ = u s
    rw [← basBv_apply hk hb e s, Module.Basis.constr_basis]

/-- The coordinate numbering of a B-vertex's labels, as an equivalence. -/
def coordEquivB {b : ℕ} (hb : validB Pa I b = true) {v : BVertex (Fin I.n) (Pa.e + 1)}
    (e : bV hk hb = v) : LocalFun v.L ≃ (Fin Pa.e → F2) :=
  Equiv.ofBijective _ (coordB'_bijective hk hb e)

theorem coordB'_congr {b b' : ℕ} (hbb : b = b') (hb : validB Pa I b = true)
    (hb' : validB Pa I b' = true) {v : BVertex (Fin I.n) (Pa.e + 1)}
    (e : bV hk hb = v) (e' : bV hk hb' = v) (f : LocalFun v.L) :
    coordB' hk hb e f = coordB' hk hb' e' f := by
  subst hbb
  rfl

/-! ## The emitted constraint at an arbitrary name of the class -/

theorem accFn_eq' {q : ℕ} (h : validE Pa I q = true) {C : FoldedVertex I.regular.thin Pa.k (Pa.e + 1)}
    (e1 : FoldedVertex.mk (aV hk (validA_ancA hk h)) = C)
    (e2 : FoldedVertex.mk (aV hk (validA_qA h)) = C) (τ : LocalFun C.repSpace) (s : Fin Pa.e) :
    accFn Pa I q (coordA' hk (validA_ancA hk h) e1 τ) s = FoldedVertex.unfold τ e2 (Yq hk h s) := by
  subst e1
  exact accFn_eq hk h τ s

/-- Unfolding does not see which (equal) member is named. -/
theorem unfold_vertex_congr {C : FoldedVertex I.regular.thin Pa.k (Pa.e + 1)}
    {a a' : AVertex I.inst Pa.k (Pa.e + 1)} (haa : a = a') (e : FoldedVertex.mk a = C)
    (e' : FoldedVertex.mk a' = C) (τ : LocalFun C.repSpace) {x : Space (Fin I.n)} (hx : x ∈ a.L)
    (hx' : x ∈ a'.L) : FoldedVertex.unfold τ e ⟨x, hx⟩ = FoldedVertex.unfold τ e' ⟨x, hx'⟩ := by
  subst haa
  rfl

/-! ## Acceptance at an edge slot -/

variable (hP : Good Pa) (hne : (legitTuples I.inst Pa.k).Nonempty)

theorem left_gOf {q : ℕ} (h : validE Pa I q = true) :
    FoldedVertex.mk (aV hP.k_pos (validA_qA h)) = (G Pa hP I hne).left (gOf hP.k_pos h) :=
  (congrArg FoldedVertex.mk (aVertexOf_xOf hP.k_pos h)).symm

theorem left_gOf' {q : ℕ} (h : validE Pa I q = true) :
    FoldedVertex.mk (aV hP.k_pos (validA_ancA hP.k_pos h)) = (G Pa hP I hne).left (gOf hP.k_pos h) :=
  (mk_aV_ancA hP.k_pos h).trans (left_gOf hP hne h)

theorem right_gOf {q : ℕ} (h : validE Pa I q = true) :
    bV hP.k_pos (validB_ancB hP.k_pos h) = (G Pa hP I hne).right (gOf hP.k_pos h) :=
  (bV_ancB hP.k_pos h).trans (bVertexOf_xOf hP.k_pos h).symm

/-- **Per-edge acceptance.**  At a valid edge slot `q`, the folded game accepts the labels `σ`, `σ'`
of the edge `gOf q` exactly when the emitted map `accFn q` sends the A-anchor coordinates of `σ`
to the B-anchor coordinates of `σ'`. -/
theorem accepts_gOf_iff {q : ℕ} (h : validE Pa I q = true)
    (σ : LocalFun ((G Pa hP I hne).left (gOf hP.k_pos h)).repSpace)
    (σ' : LocalFun ((G Pa hP I hne).right (gOf hP.k_pos h)).L) :
    (G Pa hP I hne).accepts (gOf hP.k_pos h) σ σ' ↔
      accFn Pa I q (coordA' hP.k_pos (validA_ancA hP.k_pos h) (left_gOf' hP hne h) σ)
        = coordB' hP.k_pos (validB_ancB hP.k_pos h) (right_gOf hP hne h) σ' := by
  have hk := hP.k_pos
  refine (FoldedEdge.accepts_iff (foldedEdgeOf I.regular.thin (gOf hk h).2) σ σ').trans ?_
  set bb := basBv hk (validB_ancB hk h) (right_gOf hP hne h)
  constructor
  · intro heq
    funext s
    have h1 := DFunLike.congr_fun heq (bb s)
    rw [accFn_eq' hk h (left_gOf' hP hne h) (left_gOf hP hne h)]
    exact (unfold_vertex_congr (aVertexOf_xOf hk h) rfl (left_gOf hP hne h) σ _
      (basB_mem hk h s)).symm.trans h1
  · intro heq
    refine bb.ext fun s => ?_
    have h1 := congrFun heq s
    rw [accFn_eq' hk h (left_gOf' hP hne h) (left_gOf hP hne h)] at h1
    exact (unfold_vertex_congr (aVertexOf_xOf hk h) rfl (left_gOf hP hne h) σ _
      (basB_mem hk h s)).trans h1

end Hardness.BhangaleKhot.Poly.FE
