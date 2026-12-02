import UniqueGames.KMS.Block.Completeness
import UniqueGames.KMS.Transitive.Game

/-!
# Fixed-alphabet realization of block colors

Khot–Minzer–Safra use one color alphabet of size `2 ^ ell` at every block vertex, while the
side-respecting color types here depend on the vertex. This file enumerates each dependent color
type by `Fin (2 ^ ell)` (`globalBlockColorEquivFin`, `aVertexSideColorEquivFin`), and on a 2-to-2
edge defines the common restriction type of the two endpoints, of size `2 ^ (ell - 1)`, and the
two projections onto it. The main results are that 2-to-2 agreement is equality of the
projections (`aVertexTwoToTwoAgrees_iff_projection_eq`) and that both projections are exactly
two-to-one (`aVertexTwoToTwoProjectionLeft_isTwoToOne`,
`aVertexTwoToTwoProjectionRight_isTwoToOne`).
-/

namespace UniqueGames.KMS
namespace OuterPoints

noncomputable section

open scoped BigOperators

open DKKMS
open DKKMS.ThreeLin

open UniqueGames.KMS.TransitiveGame Boolean Grassmann

universe u v

-- An additive group structure on `Space` whose underlying additive monoid is the one used by
-- the pointwise `F2` module structure, so that the two agree definitionally.
local instance instSpaceAddCommGroup {ι : Type u} : AddCommGroup (Space ι) :=
  { (inferInstance : AddCommGroup (Space ι)) with
    toAddCommMonoid := (inferInstance : AddCommMonoid (Space ι)) }

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
variable {k : ℕ}

/-- The dependent color type carried by a global block vertex. -/
abbrev GlobalBlockColor
    {inst : ThreeLin ι E} {ell k : ℕ}
    (x : GlobalBlockVertex inst ell k) : Type _ :=
  BlockColor inst ell k x.1.1 x.2

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Every global block vertex has exactly the paper's `2^ell` colors. -/
theorem globalBlockColor_card
    {inst : ThreeLin ι E} {ell k : ℕ}
    (x : GlobalBlockVertex inst ell k) :
    Nat.card (GlobalBlockColor x) = 2 ^ ell := by
  exact blockColor_card x.2

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- A vertex-specific dependent color type, identified with the common paper
alphabet `Fin (2^ell)`. -/
noncomputable def globalBlockColorEquivFin
    {inst : ThreeLin ι E} {ell k : ℕ}
    (x : GlobalBlockVertex inst ell k) :
    GlobalBlockColor x ≃ Fin (2 ^ ell) :=
  Finite.equivFinOfCardEq (globalBlockColor_card x)

/-- The common side-respecting restriction type on a 2-to-2 edge.  Its
elements are the restrictions of the two joint extensions to their common
joint space, with both equation-side conditions retained. -/
def aVertexCommonSideColor
    {inst : ThreeLin ι E} {ell : ℕ}
    (a b : AVertex inst k ell) : Type _ :=
  {u : LocalFun
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) //
    (inst.sideCondition a.U).Respects
        (le_inf
          (le_trans le_sup_left le_sup_right)
          (le_trans le_sup_right le_sup_right) :
          inst.eqSpace a.U ≤
            (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
              Submodule F2 (Space ι))) u ∧
    (inst.sideCondition b.U).Respects
        (le_inf
          (le_trans le_sup_right le_sup_right)
          (le_trans le_sup_left le_sup_right) :
          inst.eqSpace b.U ≤
            (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
              Submodule F2 (Space ι))) u}

/-- Restrict a joint color on the second endpoint to the common side-color
type. -/
def aVertexCommonSideColor_of_joint
    {inst : ThreeLin ι E} {ell : ℕ}
    (a b : AVertex inst k ell)
    (φ : aVertexJointSideColor b a.U) :
    aVertexCommonSideColor a b := by
  refine ⟨resLE (inf_le_right :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) φ.1, ?_⟩
  constructor
  · change resLE _ (resLE (inf_le_right :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) φ.1) =
      inst.eqFun a.U
    rw [resLE_trans]
    exact φ.2.1
  · change resLE _ (resLE (inf_le_right :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) φ.1) =
      inst.eqFun b.U
    rw [resLE_trans]
    exact φ.2.2

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The common restriction type has the expected `2^(ell-1)` elements on a
2-to-2 edge. -/
theorem aVertexCommonSideColor_card
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell) (hell : 1 ≤ ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b)) :
    Nat.card (aVertexCommonSideColor a b) = 2 ^ (ell - 1) := by
  classical
  let : Finite (aVertexJointSideColor b a.U) :=
    Finite.of_injective (fun φ => φ.1) (by
      intro φ ψ h
      exact Subtype.ext h)
  let : Finite (aVertexCommonSideColor a b) :=
    Finite.of_injective (fun u => u.1) (by
      intro u v h
      exact Subtype.ext h)
  let : Fintype (aVertexCommonSideColor a b) := Fintype.ofFinite _
  let I : Submodule F2 (Space ι) :=
    aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U
  let hAI : inst.eqSpace a.U ≤ I :=
    le_inf (le_trans le_sup_left le_sup_right)
      (le_trans le_sup_right le_sup_right)
  let hBI : inst.eqSpace b.U ≤ I :=
    le_inf (le_trans le_sup_right le_sup_right)
      (le_trans le_sup_left le_sup_right)
  let f : aVertexJointSideColor b a.U → aVertexCommonSideColor a b :=
    aVertexCommonSideColor_of_joint a b
  have hdim : Module.finrank F2 (aVertexJointSpace b a.U) =
      Module.finrank F2 I + 1 := by
    have hdim' := (aVertex_twoToTwo_inter_finrank a b hTwo).symm
    change Module.finrank F2 (aVertexJointSpace b a.U) =
      Module.finrank F2
          (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
            Submodule F2 (Space ι)) + 1
    rw [aVertexJointSpace_eq_span_sup, aVertexJointSpace_eq_span_sup]
    exact hdim'
  have hfiber : ∀ u : aVertexCommonSideColor a b,
      Nat.card {φ : aVertexJointSideColor b a.U // f φ = u} = 2 := by
    intro u
    let eFiber :
        {φ : aVertexJointSideColor b a.U // f φ = u} ≃
          {φ : aVertexJointSideColor b a.U //
            resLE (inf_le_right :
              (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
                Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) φ.1 =
              u.1} := by
      exact
        { toFun := fun φ => ⟨φ.1, congrArg Subtype.val φ.2⟩
          invFun := fun φ => ⟨φ.1, by
            apply Subtype.ext
            exact φ.2⟩
          left_inv := by intro φ; rfl
          right_inv := by intro φ; rfl }
    have hsideA : (inst.sideCondition a.U).Respects hAI u.1 := u.2.1
    have hsideB : (inst.sideCondition b.U).Respects hBI u.1 := u.2.2
    have hjoint := aVertex_jointSideColor_fiberEquiv
      (a := a) (b := b) hAI hBI hsideA hsideB
    have hlocal : Nat.card {φ : LocalFun (aVertexJointSpace b a.U) //
        resLE (inf_le_right :
          (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
            Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) φ = u.1} = 2 := by
      apply card_fiber_resLE
      simpa [I] using hdim
    calc
      Nat.card {φ : aVertexJointSideColor b a.U // f φ = u} =
          Nat.card {φ : aVertexJointSideColor b a.U //
            resLE (inf_le_right :
              (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
                Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) φ.1 =
              u.1} := Nat.card_congr eFiber
      _ = Nat.card {φ : LocalFun (aVertexJointSpace b a.U) //
          resLE (inf_le_right :
            (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
              Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) φ = u.1} :=
        Nat.card_congr hjoint
      _ = 2 := hlocal
  have hcardJoint : Nat.card (aVertexJointSideColor b a.U) = 2 ^ ell := by
    calc
      Nat.card (aVertexJointSideColor b a.U) =
          Nat.card (aVertexSideColor b) :=
        Nat.card_congr
          (aVertex_jointSideColorEquiv hthin b a.legit a.legitB).symm
      _ = 2 ^ ell := by
        simpa [aVertexSideColor] using aVertex_sideFun_card b
  have hcardSigma :
      Nat.card (Σ u : aVertexCommonSideColor a b,
        {φ : aVertexJointSideColor b a.U // f φ = u}) =
        Nat.card (aVertexJointSideColor b a.U) := by
    exact Nat.card_congr (Equiv.sigmaFiberEquiv f)
  have hcardMul :
      Nat.card (aVertexJointSideColor b a.U) =
        Nat.card (aVertexCommonSideColor a b) * 2 := by
    rw [← hcardSigma, Nat.card_sigma]
    simp_rw [hfiber]
    simp
  have hpow : 2 ^ ell = 2 ^ (ell - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hell]
  have hEq : 2 ^ ell = Nat.card (aVertexCommonSideColor a b) * 2 := by
    rw [← hcardJoint]
    exact hcardMul
  omega

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The common restriction type has the fixed quotient alphabet used by a
2-to-2 constraint. -/
noncomputable def aVertexCommonSideColorEquivFin
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell) (hell : 1 ≤ ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b)) :
    aVertexCommonSideColor a b ≃ Fin (2 ^ (ell - 1)) :=
  by
    letI : Finite (aVertexCommonSideColor a b) :=
      Finite.of_injective (fun u => u.1) (by
        intro u v h
        exact Subtype.ext h)
    exact Finite.equivFinOfCardEq
      (aVertexCommonSideColor_card hthin a b hell hTwo)

/-- Restrict a joint color on the first endpoint to the common side-color
type. -/
def aVertexCommonSideColor_of_joint_left
    {inst : ThreeLin ι E} {ell : ℕ}
    (a b : AVertex inst k ell)
    (φ : aVertexJointSideColor a b.U) :
    aVertexCommonSideColor a b := by
  refine ⟨resLE (inf_le_left :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U) φ.1, ?_⟩
  constructor
  · change resLE _ (resLE (inf_le_left :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U) φ.1) =
      inst.eqFun a.U
    rw [resLE_trans]
    exact φ.2.2
  · change resLE _ (resLE (inf_le_left :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U) φ.1) =
      inst.eqFun b.U
    rw [resLE_trans]
    exact φ.2.1

/-- The projection of a side color of the first endpoint `a` to the common restriction type. -/
noncomputable def aVertexCommonSideColor_left
    {inst : ThreeLin ι E} {ell : ℕ}
    (hthin : inst.PairwiseThin) (a b : AVertex inst k ell)
    (f : aVertexSideColor a) : aVertexCommonSideColor a b :=
  aVertexCommonSideColor_of_joint_left a b
    (aVertex_jointSideColorEquiv hthin a b.legit b.legitB f)

/-- The projection of a side color of the second endpoint `b` to the common restriction type. -/
noncomputable def aVertexCommonSideColor_right
    {inst : ThreeLin ι E} {ell : ℕ}
    (hthin : inst.PairwiseThin) (a b : AVertex inst k ell)
    (g : aVertexSideColor b) : aVertexCommonSideColor a b :=
  aVertexCommonSideColor_of_joint a b
    (aVertex_jointSideColorEquiv hthin b a.legit a.legitB g)

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The paper's 2-to-2 agreement is exactly equality of the two common
restrictions. -/
theorem aVertexTwoToTwoAgrees_iff_common_eq
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell)
    (f : aVertexSideColor a) (g : aVertexSideColor b) :
    aVertexTwoToTwoAgrees hthin a b f g ↔
      aVertexCommonSideColor_left hthin a b f =
        aVertexCommonSideColor_right hthin a b g := by
  change
    resLE (inf_le_left :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U)
        ((aVertex_jointSideColorEquiv hthin a b.legit b.legitB f).1) =
      resLE (inf_le_right :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U)
        ((aVertex_jointSideColorEquiv hthin b a.legit a.legitB g).1) ↔ _
  constructor
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg Subtype.val h

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The explicit side-color alphabet is also identified with `Fin (2^ell)`. -/
noncomputable def aVertexSideColorEquivFin
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell) :
    aVertexSideColor a ≃ Fin (2 ^ ell) := by
  letI : Finite (aVertexSideColor a) :=
    Finite.of_injective (fun f => f.1) (by
      intro f g h
      exact Subtype.ext h)
  apply Finite.equivFinOfCardEq
  simpa [aVertexSideColor] using aVertex_sideFun_card a

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The left 2-to-2 projection `Fin (2 ^ ell) → Fin (2 ^ (ell - 1))`: the projection of side
colors of `a` to the common restriction type, read through the fixed enumerations. -/
noncomputable def aVertexTwoToTwoProjectionLeft
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell) (hell : 1 ≤ ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b)) :
    Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
  fun i =>
    aVertexCommonSideColorEquivFin hthin a b hell hTwo
      (aVertexCommonSideColor_left hthin a b
        ((aVertexSideColorEquivFin a).symm i))

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The right 2-to-2 projection `Fin (2 ^ ell) → Fin (2 ^ (ell - 1))`: the projection of side
colors of `b` to the common restriction type, read through the fixed enumerations. -/
noncomputable def aVertexTwoToTwoProjectionRight
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell) (hell : 1 ≤ ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b)) :
    Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
  fun j =>
    aVertexCommonSideColorEquivFin hthin a b hell hTwo
      (aVertexCommonSideColor_right hthin a b
        ((aVertexSideColorEquivFin b).symm j))

omit [Fintype E] [Fintype (Space ι)] in
/-- The fixed-alphabet projections encode exactly the paper's accepted
2-to-2 pairs. -/
theorem aVertexTwoToTwoAgrees_iff_projection_eq
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell) (hell : 1 ≤ ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b))
    (i j : Fin (2 ^ ell)) :
    aVertexTwoToTwoAgrees hthin a b
        ((aVertexSideColorEquivFin a).symm i)
        ((aVertexSideColorEquivFin b).symm j) ↔
      aVertexTwoToTwoProjectionLeft hthin a b hell hTwo i =
        aVertexTwoToTwoProjectionRight hthin a b hell hTwo j := by
  rw [aVertexTwoToTwoAgrees_iff_common_eq]
  constructor
  · intro h
    exact congrArg (aVertexCommonSideColorEquivFin hthin a b hell hTwo) h
  · intro h
    exact (aVertexCommonSideColorEquivFin hthin a b hell hTwo).injective h

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Every common side color extends to a side color on the first endpoint. -/
theorem aVertexCommonSideColor_left_surjective
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell) :
    Function.Surjective (aVertexCommonSideColor_left hthin a b) := by
  intro u
  obtain ⟨φ, hφ⟩ := DKKMS.resMap_surjective
    (inf_le_left :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U) u.1
  have hφres : resLE (inf_le_left :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U) φ = u.1 := by
    simpa only [DKKMS.resMap_apply] using hφ
  let hJoint : aVertexJointSideColor a b.U := by
    refine ⟨φ, ?_⟩
    constructor
    · change resLE _ φ = inst.eqFun b.U
      calc
        resLE _ φ = resLE (le_inf
            (le_trans le_sup_right le_sup_right)
            (le_trans le_sup_left le_sup_right))
            (resLE (inf_le_left :
              (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
                Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U) φ) := by
          rw [resLE_trans]
        _ = resLE (le_inf
            (le_trans le_sup_right le_sup_right)
            (le_trans le_sup_left le_sup_right)) u.1 := by rw [hφres]
        _ = inst.eqFun b.U := u.2.2
    · change resLE _ φ = inst.eqFun a.U
      calc
        resLE _ φ = resLE (le_inf
            (le_trans le_sup_left le_sup_right)
            (le_trans le_sup_right le_sup_right))
            (resLE (inf_le_left :
              (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
                Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U) φ) := by
          rw [resLE_trans]
        _ = resLE (le_inf
            (le_trans le_sup_left le_sup_right)
            (le_trans le_sup_right le_sup_right)) u.1 := by rw [hφres]
        _ = inst.eqFun a.U := u.2.1
  let f : aVertexSideColor a :=
    (aVertex_jointSideColorEquiv hthin a b.legit b.legitB).symm hJoint
  refine ⟨f, ?_⟩
  apply Subtype.ext
  change resLE (inf_le_left :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U)
      ((aVertex_jointSideColorEquiv hthin a b.legit b.legitB f).1) = u.1
  dsimp [f]
  rw [(aVertex_jointSideColorEquiv hthin a b.legit b.legitB).apply_symm_apply]
  exact hφres

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Every common side color extends to a side color on the second endpoint. -/
theorem aVertexCommonSideColor_right_surjective
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell) :
    Function.Surjective (aVertexCommonSideColor_right hthin a b) := by
  intro u
  obtain ⟨ψ, hψ⟩ := DKKMS.resMap_surjective
    (inf_le_right :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) u.1
  have hψres : resLE (inf_le_right :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ = u.1 := by
    simpa only [DKKMS.resMap_apply] using hψ
  let hJoint : aVertexJointSideColor b a.U := by
    refine ⟨ψ, ?_⟩
    constructor
    · change resLE _ ψ = inst.eqFun a.U
      calc
        resLE _ ψ = resLE (le_inf
            (le_trans le_sup_left le_sup_right)
            (le_trans le_sup_right le_sup_right))
            (resLE (inf_le_right :
              (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
                Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ) := by
          rw [resLE_trans]
        _ = resLE (le_inf
            (le_trans le_sup_left le_sup_right)
            (le_trans le_sup_right le_sup_right)) u.1 := by rw [hψres]
        _ = inst.eqFun a.U := u.2.1
    · change resLE _ ψ = inst.eqFun b.U
      calc
        resLE _ ψ = resLE (le_inf
            (le_trans le_sup_right le_sup_right)
            (le_trans le_sup_left le_sup_right))
            (resLE (inf_le_right :
              (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
                Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ) := by
          rw [resLE_trans]
        _ = resLE (le_inf
            (le_trans le_sup_right le_sup_right)
            (le_trans le_sup_left le_sup_right)) u.1 := by rw [hψres]
        _ = inst.eqFun b.U := u.2.2
  let g : aVertexSideColor b :=
    (aVertex_jointSideColorEquiv hthin b a.legit a.legitB).symm hJoint
  refine ⟨g, ?_⟩
  apply Subtype.ext
  change resLE (inf_le_right :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U)
      ((aVertex_jointSideColorEquiv hthin b a.legit a.legitB g).1) = u.1
  dsimp [g]
  rw [(aVertex_jointSideColorEquiv hthin b a.legit a.legitB).apply_symm_apply]
  exact hψres

omit [Fintype E] [Fintype (Space ι)] in
/-- The first endpoint has two side colors over each common restriction. -/
theorem aVertexCommonSideColor_left_fiber_card
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b))
    (u : aVertexCommonSideColor a b) :
    Nat.card {f : aVertexSideColor a //
      aVertexCommonSideColor_left hthin a b f = u} = 2 := by
  classical
  let I : Submodule F2 (Space ι) :=
    aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U
  let hAI : inst.eqSpace a.U ≤ I :=
    le_inf
      (le_trans le_sup_left le_sup_right)
      (le_trans le_sup_right le_sup_right)
  let hBI : inst.eqSpace b.U ≤ I :=
    le_inf
      (le_trans le_sup_right le_sup_right)
      (le_trans le_sup_left le_sup_right)
  have hdim : Module.finrank F2 (aVertexJointSpace a b.U) =
      Module.finrank F2
          (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
            Submodule F2 (Space ι)) + 1 := by
    have hdimB : Module.finrank F2 (aVertexJointSpace b a.U) =
        Module.finrank F2
            (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
              Submodule F2 (Space ι)) + 1 := by
      rw [aVertexJointSpace_eq_span_sup, aVertexJointSpace_eq_span_sup]
      exact (aVertex_twoToTwo_inter_finrank a b hTwo).symm
    have hAB : Module.finrank F2 (aVertexJointSpace a b.U) =
        Module.finrank F2 (aVertexJointSpace b a.U) := by
      rw [aVertexJointSpace_eq_span_sup, aVertexJointSpace_eq_span_sup]
      exact hTwo.1
    exact hAB.trans hdimB
  have huA : (inst.sideCondition a.U).Respects hAI u.1 := u.2.1
  have huB : (inst.sideCondition b.U).Respects hBI u.1 := u.2.2
  have hB_A : inst.eqSpace b.U ≤ aVertexJointSpace a b.U := by
    change inst.eqSpace b.U ≤ a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace b.U)
    exact le_trans le_sup_right le_sup_right
  have hA_A : inst.eqSpace a.U ≤ aVertexJointSpace a b.U := by
    change inst.eqSpace a.U ≤ a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace b.U)
    exact le_trans le_sup_left le_sup_right
  have hB_respects : ∀ ψ : {φ : LocalFun (aVertexJointSpace a b.U) //
      resLE (inf_le_left : I ≤ aVertexJointSpace a b.U) φ = u.1},
      (inst.sideCondition b.U).Respects hB_A ψ.1 := by
    intro ψ
    change resLE hB_A ψ.1 = inst.eqFun b.U
    calc
      resLE hB_A ψ.1 = resLE hBI
          (resLE (inf_le_left : I ≤ aVertexJointSpace a b.U) ψ.1) := by
        rw [resLE_trans]
      _ = resLE hBI u.1 := by rw [ψ.2]
      _ = inst.eqFun b.U := huB
  have hA_respects : ∀ ψ : {φ : LocalFun (aVertexJointSpace a b.U) //
      resLE (inf_le_left : I ≤ aVertexJointSpace a b.U) φ = u.1},
      (inst.sideCondition a.U).Respects hA_A ψ.1 := by
    intro ψ
    change resLE hA_A ψ.1 = inst.eqFun a.U
    calc
      resLE hA_A ψ.1 = resLE hAI
          (resLE (inf_le_left : I ≤ aVertexJointSpace a b.U) ψ.1) := by
        rw [resLE_trans]
      _ = resLE hAI u.1 := by rw [ψ.2]
      _ = inst.eqFun a.U := huA
  let eJoint :
      {φ : aVertexJointSideColor a b.U //
          resLE (inf_le_left : I ≤ aVertexJointSpace a b.U) φ.1 = u.1} ≃
        {φ : LocalFun (aVertexJointSpace a b.U) //
          resLE (inf_le_left : I ≤ aVertexJointSpace a b.U) φ = u.1} :=
    { toFun := fun ψ => ⟨ψ.1.1, ψ.2⟩
      invFun := fun ψ =>
        ⟨⟨ψ.1, hB_respects ψ, hA_respects ψ⟩, ψ.2⟩
      left_inv := by intro ψ; rfl
      right_inv := by intro ψ; rfl }
  let eColor :
      {f : aVertexSideColor a //
          aVertexCommonSideColor_left hthin a b f = u} ≃
        {φ : aVertexJointSideColor a b.U //
          resLE (inf_le_left : I ≤ aVertexJointSpace a b.U) φ.1 = u.1} := by
    apply (aVertex_jointSideColorEquiv hthin a b.legit b.legitB).subtypeEquiv
    intro f
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      apply Subtype.ext
      exact h
  have hlocal : Nat.card {φ : LocalFun (aVertexJointSpace a b.U) //
      resLE (inf_le_left : I ≤ aVertexJointSpace a b.U) φ = u.1} = 2 := by
    apply card_fiber_resLE
    exact hdim
  calc
    Nat.card {f : aVertexSideColor a //
        aVertexCommonSideColor_left hthin a b f = u} =
        Nat.card {φ : aVertexJointSideColor a b.U //
          resLE (inf_le_left : I ≤ aVertexJointSpace a b.U) φ.1 = u.1} :=
      Nat.card_congr eColor
    _ = Nat.card {φ : LocalFun (aVertexJointSpace a b.U) //
          resLE (inf_le_left : I ≤ aVertexJointSpace a b.U) φ = u.1} :=
      Nat.card_congr eJoint
    _ = 2 := hlocal

omit [Fintype E] in
/-- The right fixed-alphabet projection has the paper's exact two-to-one
fiber size. -/
theorem aVertexTwoToTwoProjectionRight_isTwoToOne
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell) (hell : 1 ≤ ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b)) :
    isTwoToOne (aVertexTwoToTwoProjectionRight hthin a b hell hTwo) := by
  classical
  let eA : aVertexSideColor a ≃ Fin (2 ^ ell) :=
    aVertexSideColorEquivFin a
  let eB : aVertexSideColor b ≃ Fin (2 ^ ell) :=
    aVertexSideColorEquivFin b
  let eI : aVertexCommonSideColor a b ≃ Fin (2 ^ (ell - 1)) :=
    aVertexCommonSideColorEquivFin hthin a b hell hTwo
  intro r
  let u : aVertexCommonSideColor a b := eI.symm r
  obtain ⟨f, hf⟩ := aVertexCommonSideColor_left_surjective hthin a b u
  have hleft :
      aVertexTwoToTwoProjectionLeft hthin a b hell hTwo (eA f) = r := by
    dsimp [aVertexTwoToTwoProjectionLeft]
    change eI (aVertexCommonSideColor_left hthin a b
      ((aVertexSideColorEquivFin a).symm (eA f))) = r
    rw [show (aVertexSideColorEquivFin a).symm (eA f) = f by
      simp [eA]]
    rw [hf]
    exact eI.apply_symm_apply r
  let eFiber :
      {g : aVertexSideColor b //
          aVertexTwoToTwoAgrees hthin a b f g} ≃
        {j : Fin (2 ^ ell) //
          aVertexTwoToTwoProjectionRight hthin a b hell hTwo j = r} := by
    apply eB.subtypeEquiv
    intro g
    have hEq :
        aVertexTwoToTwoAgrees hthin a b f g ↔
          aVertexTwoToTwoProjectionLeft hthin a b hell hTwo (eA f) =
            aVertexTwoToTwoProjectionRight hthin a b hell hTwo (eB g) := by
      simpa [eA, eB] using
        (aVertexTwoToTwoAgrees_iff_projection_eq hthin a b hell hTwo
          (eA f) (eB g))
    rw [hEq, hleft]
    exact eq_comm
  calc
    (Finset.univ.filter
        (fun j => aVertexTwoToTwoProjectionRight hthin a b hell hTwo j = r)).card =
        Nat.card {j : Fin (2 ^ ell) //
          aVertexTwoToTwoProjectionRight hthin a b hell hTwo j = r} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = Nat.card {g : aVertexSideColor b //
          aVertexTwoToTwoAgrees hthin a b f g} :=
      Nat.card_congr eFiber.symm
    _ = 2 := aVertex_twoToTwoColorFiber_card hthin a b hTwo f

omit [Fintype E] [Fintype (Space ι)] in
/-- The left fixed-alphabet projection has the paper's exact two-to-one
fiber size. -/
theorem aVertexTwoToTwoProjectionLeft_isTwoToOne
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell) (hell : 1 ≤ ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b)) :
    isTwoToOne (aVertexTwoToTwoProjectionLeft hthin a b hell hTwo) := by
  classical
  let eA : aVertexSideColor a ≃ Fin (2 ^ ell) :=
    aVertexSideColorEquivFin a
  let eI : aVertexCommonSideColor a b ≃ Fin (2 ^ (ell - 1)) :=
    aVertexCommonSideColorEquivFin hthin a b hell hTwo
  intro r
  let u : aVertexCommonSideColor a b := eI.symm r
  let eFiber :
      {f : aVertexSideColor a //
          aVertexCommonSideColor_left hthin a b f = u} ≃
        {i : Fin (2 ^ ell) //
          aVertexTwoToTwoProjectionLeft hthin a b hell hTwo i = r} := by
    apply eA.subtypeEquiv
    intro f
    dsimp [aVertexTwoToTwoProjectionLeft]
    change aVertexCommonSideColor_left hthin a b f = u ↔
      eI (aVertexCommonSideColor_left hthin a b
        ((aVertexSideColorEquivFin a).symm (eA f))) = r
    rw [show (aVertexSideColorEquivFin a).symm (eA f) = f by
      simp [eA]]
    constructor
    · intro h
      rw [h]
      exact eI.apply_symm_apply r
    · intro h
      apply eI.injective
      simpa [u] using h
  calc
    (Finset.univ.filter
        (fun i => aVertexTwoToTwoProjectionLeft hthin a b hell hTwo i = r)).card =
        Nat.card {i : Fin (2 ^ ell) //
          aVertexTwoToTwoProjectionLeft hthin a b hell hTwo i = r} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = Nat.card {f : aVertexSideColor a //
          aVertexCommonSideColor_left hthin a b f = u} :=
      Nat.card_congr eFiber.symm
    _ = 2 := aVertexCommonSideColor_left_fiber_card hthin a b hTwo u

end
end OuterPoints
end UniqueGames.KMS
