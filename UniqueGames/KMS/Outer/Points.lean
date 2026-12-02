import UniqueGames.DKKMS.Completeness.GlobalStrategy
import UniqueGames.DKKMS.Reduction.Covering
import UniqueGames.DKKMS.Reduction.EqSpaceDim
import UniqueGames.DKKMS.TestSide.Modularity
import UniqueGames.DKKMS.Reduction.Normalization
import UniqueGames.DKKMS.AgreementTest.WindowGrassmann
import Grassmann.Counting.GrCard
import UniqueGames.DKKMS.TestSide.TrivialMeet
import UniqueGames.KMS.Grassmann.Auxiliary
import UniqueGames.KMS.Grassmann.ListDecoding
import UniqueGames.KMS.Grassmann.TransverseFibers
import Mathlib.Tactic
import Probability.Average.Lemmas

/-!
# The points-model outer PCP of Khot–Minzer–Safra

The outer game of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann
Graphs*, Section 3.3 ("smooth equation vs variable game with advice"), samples a legitimate tuple
`U` of equations and a restriction of it, and then `q` independent uniform points of the
coordinate space of the retained variables. Both provers receive the points: the equation prover
sees them as ambient vectors, and the variable prover sees the same vectors, which are supported
on its variable set. This file defines the game (`pointsExp`, `pointsAccepts`, `pointsValue`) and
the objects of the soundness analysis:

* the side-conditioned Grassmann blocks `BlockVertex`, with their color alphabets `BlockColor`,
  and the identification with an ordinary Grassmann graph on a fixed complement of the equation
  space, as in the KMS appendix proof that the Grassmann hypothesis implies its side-conditioned
  form;
* the Grassmann hypothesis of KMS, `GrassmannMain2`, which is not proved here and is taken as an
  assumption;
* the lucky event `blockLucky` and the advice-event estimates that lead to the provers'
  strategies.

The game is separate from `UniqueGames.DKKMS.ThreeLin.outerExp`, which samples a uniform advice
subspace: here the points themselves are sampled, and their span is used only in the soundness
argument. Linearly dependent and all-zero point lists remain in the game distribution.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open scoped BigOperators


open DKKMS
open DKKMS.ThreeLin
open Boolean Grassmann

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
variable {k : ℕ}

/-! ## Grassmann blocks -/

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The span of a legitimate block has dimension
`dim (L ⊕ H_U) = ell + dim H_U = ell + |U|`. -/
theorem aVertex_span_finrank
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell) :
    Module.finrank F2 a.span = ell + a.U.card := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq a.L a.H
  rw [a.finrank_L, a.L_inf, finrank_bot, finrank_eqSpace a.legit] at h
  omega

omit [DecidableEq E] [Fintype E] in
/-- Side-respecting functions on a legitimate block are exactly extensions of
functions on its `ell`-dimensional complement. -/
def aVertex_sideFunEquiv
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell) :
    LocalFun a.L ≃
      {g : LocalFun a.span //
        (inst.sideCondition a.U).Respects
          (le_sup_right : (inst.sideCondition a.U).H ≤ a.span) g} :=
  { toFun := fun f =>
      ⟨extend a.L_inf f (inst.eqFun a.U), extend_respects (inst.sideCondition a.U)
        a.L_inf f⟩
    invFun := fun g => resLE (le_sup_left : a.L ≤ a.span) g.1
    left_inv := by
      intro f
      exact extend_restrict_left a.L_inf f (inst.eqFun a.U)
    right_inv := by
      intro g
      apply Subtype.ext
      exact (eq_extend a.L_inf
        (resLE (le_sup_left : a.L ≤ a.span) g.1)
        (inst.eqFun a.U) g.1
        rfl g.2).symm }

omit [Fintype (Space ι)] [DecidableEq E] [Fintype E]
  [Module.Finite F2 (Space ι)] in
/-- The side-conditioned linear-function alphabet on a block has `2^ell`
elements. -/
theorem aVertex_sideFun_card
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell) :
    Nat.card {g : LocalFun a.span //
      (inst.sideCondition a.U).Respects
        (le_sup_right : (inst.sideCondition a.U).H ≤ a.span) g} = 2 ^ ell := by
  classical
  calc
    Nat.card {g : LocalFun a.span //
        (inst.sideCondition a.U).Respects
          (le_sup_right : (inst.sideCondition a.U).H ≤ a.span) g} =
        Nat.card (LocalFun a.L) :=
      Nat.card_congr (aVertex_sideFunEquiv a).symm
    _ = 2 ^ Module.finrank F2 a.L := card_localFun a.L
    _ = 2 ^ ell := by rw [a.finrank_L]

/-! ## Side-conditioned block span vertices -/

/-- A block vertex for the tuple `U`: a subspace of the form `L ⊔ H_U` for some `AVertex` with
tuple `U`. Only the span is recorded, not the complementary witness `L`. -/
abbrev BlockVertex (inst : ThreeLin ι E) (ell k : ℕ) (U : Finset E) : Type _ :=
  {Y : Submodule F2 (Space ι) //
    ∃ a : AVertex inst k ell, a.U = U ∧ a.span = Y}

noncomputable instance blockVertexFintype
    (inst : ThreeLin ι E) (ell : ℕ) (U : Finset E) :
    Fintype (BlockVertex inst ell k U) := by
  classical
  infer_instance

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The equation space is contained in every block span. -/
theorem blockVertex_side_le
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (v : BlockVertex inst ell k U) :
    (inst.sideCondition U).H ≤ v.1 := by
  rcases v.property with ⟨a, hU, hY⟩
  calc
    (inst.sideCondition U).H = a.H := by
      change inst.eqSpace U = inst.eqSpace a.U
      rw [hU]
    _ ≤ a.span := le_sup_right
    _ = v.1 := hY

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Every block span is contained in the variable space of `U`. -/
theorem blockVertex_le_varSpace
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (v : BlockVertex inst ell k U) :
    v.1 ≤ inst.varSpace U := by
  rcases v.property with ⟨a, hU, hY⟩
  calc
    v.1 = a.span := hY.symm
    _ ≤ inst.varSpace a.U := sup_le a.L_le (inst.eqSpace_le_varSpace a.U)
    _ = inst.varSpace U := by rw [hU]

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- Every block span has dimension `ell + |U|`. -/
theorem blockVertex_finrank
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (v : BlockVertex inst ell k U) :
    Module.finrank F2 v.1 = ell + U.card := by
  rcases v.property with ⟨a, hU, hY⟩
  calc
    Module.finrank F2 v.1 = Module.finrank F2 a.span := by rw [hY]
    _ = ell + a.U.card := aVertex_span_finrank a
    _ = ell + U.card := by rw [hU]

/-! ## Appendix complement-trace reduction -/

omit [Fintype ι] [DecidableEq E] [Fintype E]
  [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- A subspace has a complement inside any subspace containing it.

This gives the fixed complement used in the KMS appendix to reduce the side-conditioned
Grassmann statement to the ordinary one. -/
theorem exists_submodule_complement_of_le
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {H A : Submodule F2 V} (hHA : H ≤ A) :
    ∃ W : Submodule F2 V, W ≤ A ∧ W ⊔ H = A ∧ W ⊓ H = ⊥ := by
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (Submodule.comap A.subtype H)
  have hmap : (Submodule.comap A.subtype H).map A.subtype = H := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 hHA
  refine ⟨D.map A.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · have h := congrArg (fun S => Submodule.map A.subtype S) hD.sup_eq_top
    simp only [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype] at h
    rw [hmap] at h
    simpa [sup_comm] using h
  · rw [Submodule.eq_bot_iff]
    rintro x ⟨hxW, hxH⟩
    obtain ⟨d, hd, hdx⟩ := Submodule.mem_map.1 hxW
    have hd' : d ∈ Submodule.comap A.subtype H := by
      change A.subtype d ∈ H
      rw [hdx]
      exact hxH
    have hmem : d ∈ Submodule.comap A.subtype H ⊓ D := ⟨hd', hd⟩
    rw [hD.inf_eq_bot] at hmem
    have hd0 : d = 0 := (Submodule.mem_bot F2).1 hmem
    have hx0 : x = 0 := by
      rw [← hdx, hd0]
      rfl
    exact hx0

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- A fixed complement `W` of the equation space `H_U` inside the variable space of `U`. -/
theorem exists_block_complement
    {inst : ThreeLin ι E} (U : Finset E) :
    ∃ W : Submodule F2 (Space ι),
      W ≤ inst.varSpace U ∧
        W ⊔ (inst.sideCondition U).H = inst.varSpace U ∧
          W ⊓ (inst.sideCondition U).H = ⊥ := by
  obtain ⟨W, hW, hWH, hWbot⟩ :=
    exists_submodule_complement_of_le (inst.eqSpace_le_varSpace U)
  exact ⟨W, hW, by simpa [ThreeLin.sideCondition] using hWH,
    by simpa [ThreeLin.sideCondition] using hWbot⟩

/-- The trace `v ⊓ W` of a block span in a fixed complement `W`, as a subspace of `W`. -/
def blockTrace
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (W : Submodule F2 (Space ι)) (v : BlockVertex inst ell k U) :
    Submodule F2 W :=
  Submodule.comap W.subtype (v.1 ⊓ W)

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The trace of a block span in the fixed complement has dimension `ell`. -/
theorem blockTrace_finrank
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (v : BlockVertex inst ell k U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥) :
    Module.finrank F2 (blockTrace W v) = ell := by
  have hYWH : v.1 ≤ W ⊔ (inst.sideCondition U).H := by
    calc
      v.1 ≤ inst.varSpace U := blockVertex_le_varSpace v
      _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  have hclass := DKKMS.finrank_class
    (H := (inst.sideCondition U).H) (W := W) (Y := v.1)
    (blockVertex_side_le v) hYWH
  have hU : inst.Legit U := by
    rcases v.property with ⟨a, hUa, -⟩
    rw [← hUa]
    exact a.legit
  have hHrank : Module.finrank F2 (inst.sideCondition U).H = U.card := by
    change Module.finrank F2 (inst.eqSpace U) = U.card
    exact finrank_eqSpace hU
  rw [hWbot, finrank_bot, blockVertex_finrank v, hHrank] at hclass
  have htrace : Module.finrank F2 (v.1 ⊓ W : Submodule F2 (Space ι)) = ell := by
    have hclass' : ell + U.card =
        Module.finrank F2 (v.1 ⊓ W : Submodule F2 (Space ι)) + U.card := by
      simpa using hclass
    omega
  calc
    Module.finrank F2 (blockTrace W v) =
        Module.finrank F2 (v.1 ⊓ W : Submodule F2 (Space ι)) := by
      exact (Submodule.comapSubtypeEquivOfLe
        (inf_le_right : v.1 ⊓ W ≤ W)).finrank_eq
    _ = ell := htrace

/-- The block span `K ⊔ H_U` of an `ell`-space `K` in the complement `W`. -/
def blockLift
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (W : Submodule F2 (Space ι)) (K : GrVertex ell W) :
    Submodule F2 (Space ι) :=
  (K : Submodule F2 W).map W.subtype ⊔ (inst.sideCondition U).H

/-- Every `ell`-space in the complement gives a block vertex. -/
def blockLiftVertex
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWle : W ≤ inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (K : GrVertex ell W) : BlockVertex inst ell k U := by
  let L : Submodule F2 (Space ι) := (K : Submodule F2 W).map W.subtype
  have hLleW : L ≤ W := by
    exact Submodule.map_subtype_le _ _
  have hLinf : L ⊓ (inst.sideCondition U).H = ⊥ := by
    refine le_antisymm ?_ bot_le
    exact le_trans
      (le_inf (le_trans inf_le_left hLleW) inf_le_right)
      (le_of_eq hWbot)
  let a : AVertex inst k ell :=
    { U := U
      card_U := hUcard
      legit := hU
      legitB := hUB
      L := L
      finrank_L := by
        rw [Submodule.finrank_map_subtype_eq]
        exact K.2
      L_le := le_trans hLleW hWle
      L_inf := hLinf }
  refine ⟨blockLift (inst := inst) (U := U) W K, ?_⟩
  exact ⟨a, rfl, rfl⟩

/-- The trace of a block vertex as a vertex of the ordinary Grassmann graph on `W`. -/
def blockTraceVertex
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (v : BlockVertex inst ell k U) : GrVertex ell W :=
  ⟨blockTrace W v, blockTrace_finrank v hWH hWbot⟩

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The trace of a lifted complement vertex is the original vertex. -/
theorem blockTrace_blockLiftVertex
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWle : W ≤ inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (K : GrVertex ell W) :
    blockTrace W (blockLiftVertex hUcard hU hUB hWle hWbot K) =
      (K : Submodule F2 W) := by
  let L : Submodule F2 (Space ι) := (K : Submodule F2 W).map W.subtype
  have hLleW : L ≤ W := by
    exact Submodule.map_subtype_le _ _
  have htrace : (L ⊔ (inst.sideCondition U).H) ⊓ W = L := by
    exact DKKMS.inf_sup_eq_self (H := (inst.sideCondition U).H) (W := W)
      (Y := L) (by rw [hWbot]; exact bot_le) hLleW
  change Submodule.comap W.subtype ((L ⊔ (inst.sideCondition U).H) ⊓ W) = K
  rw [htrace]
  exact Submodule.comap_map_eq_of_injective W.injective_subtype _

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The lifted trace of a block vertex recovers its original span. -/
theorem blockLift_blockTraceVertex
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (v : BlockVertex inst ell k U) :
    blockLift (inst := inst) (U := U) W (blockTraceVertex hWH hWbot v) = v.1 := by
  have hYWH : v.1 ≤ W ⊔ (inst.sideCondition U).H := by
    calc
      v.1 ≤ inst.varSpace U := blockVertex_le_varSpace v
      _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  have hsup := DKKMS.sup_inf_eq_self
    (H := (inst.sideCondition U).H) (W := W) (Y := v.1)
    (blockVertex_side_le v) hYWH
  unfold blockLift blockTraceVertex blockTrace
  have hmap : (Submodule.comap W.subtype (v.1 ⊓ W)).map W.subtype = v.1 ⊓ W := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 inf_le_right
  rw [hmap]
  exact hsup

/-- Block vertices for `U` correspond bijectively to `ell`-spaces in the fixed complement `W`. -/
def blockVertexEquiv
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥) :
    BlockVertex inst ell k U ≃ GrVertex ell W := by
  let hWle : W ≤ inst.varSpace U :=
    le_trans (le_sup_left : W ≤ W ⊔ (inst.sideCondition U).H) hWH.le
  exact
    { toFun := blockTraceVertex hWH hWbot
      invFun := blockLiftVertex hUcard hU hUB hWle hWbot
      left_inv := by
        intro v
        apply Subtype.ext
        exact blockLift_blockTraceVertex hWH hWbot v
      right_inv := by
        intro K
        apply GrVertex.ext
        exact blockTrace_blockLiftVertex hUcard hU hUB hWle hWbot K }

/-- The linear identification of a block trace, a subspace of `W`, with the ambient intersection
`v ⊓ W`. -/
def blockTraceToInf
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (W : Submodule F2 (Space ι)) (v : BlockVertex inst ell k U) :
    ↥(blockTrace W v) ≃ₗ[F2] ↥(v.1 ⊓ W : Submodule F2 (Space ι)) :=
  Submodule.comapSubtypeEquivOfLe (inf_le_right : v.1 ⊓ W ≤ W)

/-! ## Side-conditioned block assignments -/

/-- The alphabet at a block vertex: the linear functions on its span that respect the side
condition of the equations in `U`. -/
abbrev BlockColor
    (inst : ThreeLin ι E) (ell k : ℕ) (U : Finset E)
    (v : BlockVertex inst ell k U) : Type _ :=
  {g : LocalFun v.1 //
    (inst.sideCondition U).Respects (blockVertex_side_le v) g}

/-- The restriction of a side-respecting color to the trace in the fixed complement. -/
def blockColorTrace
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)} (v : BlockVertex inst ell k U)
    (f : BlockColor inst ell k U v) : LocalFun (blockTrace W v) :=
  (resLE (inf_le_left : v.1 ⊓ W ≤ v.1) f.1).comp (blockTraceToInf W v).toLinearMap

/-- The side-respecting color obtained by extending a color on the trace across the equation
space `H_U`, with the values prescribed by the side condition. -/
def blockColorLift
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (v : BlockVertex inst ell k U) (g : LocalFun (blockTrace W v)) :
    BlockColor inst ell k U v := by
  have hYWH : v.1 ≤ W ⊔ (inst.sideCondition U).H := by
    calc
      v.1 ≤ inst.varSpace U := blockVertex_le_varSpace v
      _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  have hsplit :
      (v.1 ⊓ W) ⊔ (inst.sideCondition U).H = v.1 :=
    DKKMS.sup_inf_eq_self (blockVertex_side_le v) hYWH
  have hdisj : (v.1 ⊓ W) ⊓ (inst.sideCondition U).H = ⊥ := by
    refine le_antisymm ?_ bot_le
    exact le_trans
      (le_inf (le_trans inf_le_left inf_le_right) inf_le_right)
      (le_of_eq hWbot)
  let gInf : LocalFun (v.1 ⊓ W) :=
    g.comp (blockTraceToInf W v).symm.toLinearMap
  let e : LocalFun ((v.1 ⊓ W) ⊔ (inst.sideCondition U).H) :=
    extend hdisj gInf (inst.sideCondition U).h
  let f : LocalFun v.1 := resLE (le_of_eq hsplit.symm) e
  refine ⟨f, ?_⟩
  have hside : (inst.sideCondition U).H ≤ v.1 := blockVertex_side_le v
  have h₂ : v.1 ≤ (v.1 ⊓ W) ⊔ (inst.sideCondition U).H :=
    le_of_eq hsplit.symm
  change resLE hside (resLE h₂ e) = (inst.sideCondition U).h
  calc
    resLE hside (resLE h₂ e) = resLE (hside.trans h₂) e := resLE_trans hside h₂ e
    _ = (inst.sideCondition U).h := extend_respects (inst.sideCondition U) hdisj gInf

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Tracing a lifted complement color returns the original complement color. -/
theorem blockColorTrace_blockColorLift
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (v : BlockVertex inst ell k U) (g : LocalFun (blockTrace W v)) :
    blockColorTrace (W := W) v (blockColorLift hWH hWbot v g) = g := by
  let hYWH : v.1 ≤ W ⊔ (inst.sideCondition U).H := by
    calc
      v.1 ≤ inst.varSpace U := blockVertex_le_varSpace v
      _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  let hsplit : (v.1 ⊓ W) ⊔ (inst.sideCondition U).H = v.1 :=
    DKKMS.sup_inf_eq_self (blockVertex_side_le v) hYWH
  let hdisj : (v.1 ⊓ W) ⊓ (inst.sideCondition U).H = ⊥ := by
    refine le_antisymm ?_ bot_le
    exact le_trans
      (le_inf (le_trans inf_le_left inf_le_right) inf_le_right)
      (le_of_eq hWbot)
  let gInf : LocalFun (v.1 ⊓ W) :=
    g.comp (blockTraceToInf W v).symm.toLinearMap
  let e : LocalFun ((v.1 ⊓ W) ⊔ (inst.sideCondition U).H) :=
    extend hdisj gInf (inst.sideCondition U).h
  have hleft : resLE (le_sup_left : v.1 ⊓ W ≤
      (v.1 ⊓ W) ⊔ (inst.sideCondition U).H) e = gInf :=
    extend_restrict_left hdisj gInf (inst.sideCondition U).h
  change ((resLE (inf_le_left : v.1 ⊓ W ≤ v.1)
      (resLE (le_of_eq hsplit.symm) e)).comp (blockTraceToInf W v).toLinearMap) = g
  ext x
  rw [resLE_trans]
  have hx := congrArg (fun k : LocalFun (v.1 ⊓ W) => k (blockTraceToInf W v x)) hleft
  simpa [gInf] using hx

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Lifting the trace of a side-respecting color returns the original color. -/
theorem blockColorLift_blockColorTrace
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (v : BlockVertex inst ell k U) (f : BlockColor inst ell k U v) :
    blockColorLift hWH hWbot v (blockColorTrace (W := W) v f) = f := by
  let hYWH : v.1 ≤ W ⊔ (inst.sideCondition U).H := by
    calc
      v.1 ≤ inst.varSpace U := blockVertex_le_varSpace v
      _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  let hsplit : (v.1 ⊓ W) ⊔ (inst.sideCondition U).H = v.1 :=
    DKKMS.sup_inf_eq_self (blockVertex_side_le v) hYWH
  let hdisj : (v.1 ⊓ W) ⊓ (inst.sideCondition U).H = ⊥ := by
    refine le_antisymm ?_ bot_le
    exact le_trans
      (le_inf (le_trans inf_le_left inf_le_right) inf_le_right)
      (le_of_eq hWbot)
  let hSleV : (v.1 ⊓ W) ⊔ (inst.sideCondition U).H ≤ v.1 := le_of_eq hsplit
  let hVleS : v.1 ≤ (v.1 ⊓ W) ⊔ (inst.sideCondition U).H :=
    le_of_eq hsplit.symm
  let gInf : LocalFun (v.1 ⊓ W) :=
    (blockColorTrace (W := W) v f).comp (blockTraceToInf W v).symm.toLinearMap
  let fSum : LocalFun ((v.1 ⊓ W) ⊔ (inst.sideCondition U).H) :=
    resLE hSleV f.1
  have hInf : resLE (le_sup_left : v.1 ⊓ W ≤
      (v.1 ⊓ W) ⊔ (inst.sideCondition U).H) fSum = gInf := by
    calc
      resLE (le_sup_left : v.1 ⊓ W ≤
          (v.1 ⊓ W) ⊔ (inst.sideCondition U).H) fSum =
          resLE (inf_le_left : v.1 ⊓ W ≤ v.1) f.1 := by
        dsimp [fSum]
        ext x
        rfl
      _ = gInf := by
        ext x
        simp [gInf, blockColorTrace, resLE_apply]
  have hSide : resLE (le_sup_right : (inst.sideCondition U).H ≤
      (v.1 ⊓ W) ⊔ (inst.sideCondition U).H) fSum =
      (inst.sideCondition U).h := by
    rw [resLE_trans]
    have hf := f.2
    exact hf
  have hExtend : fSum = extend hdisj gInf (inst.sideCondition U).h := by
    exact eq_extend hdisj gInf (inst.sideCondition U).h fSum hInf hSide
  apply Subtype.ext
  change resLE hVleS (extend hdisj gInf (inst.sideCondition U).h) = f.1
  rw [← hExtend]
  rw [resLE_trans]
  simp

/-- At a fixed block vertex, side-respecting colors correspond bijectively to linear functions on
the trace in the fixed complement. -/
def blockColorEquiv
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (v : BlockVertex inst ell k U) :
    BlockColor inst ell k U v ≃ LocalFun (blockTrace W v) :=
  { toFun := blockColorTrace (W := W) v
    invFun := blockColorLift hWH hWbot v
    left_inv := blockColorLift_blockColorTrace hWH hWbot v
    right_inv := blockColorTrace_blockColorLift hWH hWbot v }

/-- The list assignment on the ordinary Grassmann graph on `W` obtained by tracing every block
list into the fixed complement. -/
noncomputable def blockTraceAssignment
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : Finset (BlockVertex inst ell k U))
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v)) :
    ListAssignment ell W := by
  classical
  let hWle : W ≤ inst.varSpace U :=
    le_trans (le_sup_left : W ≤ W ⊔ (inst.sideCondition U).H) hWH.le
  exact fun K =>
    let v := blockLiftVertex hUcard hU hUB hWle hWbot K
    let htrace : blockTrace W v = (K : Submodule F2 W) :=
      blockTrace_blockLiftVertex hUcard hU hUB hWle hWbot K
    if v ∈ S then
      (F v).image (fun f => htrace ▸ (blockColorEquiv hWH hWbot v f))
    else ∅

/-- The total list map representing a partial block assignment with support `S`: vertices
outside `S` carry the empty list. -/
def blockSupportFilter
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (S : Finset (BlockVertex inst ell k U))
    (F : ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) :
    ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v) :=
  fun v => if v ∈ S then F v else ∅

omit [DecidableEq E] [Fintype E]
  [Module.Finite F2 (Space ι)] in
/-- Support filtering commutes with complement tracing. -/
theorem blockTraceAssignment_eq_univ_supportFilter
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : Finset (BlockVertex inst ell k U))
    (F : ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) :
    blockTraceAssignment hUcard hU hUB hWH hWbot S F =
      blockTraceAssignment hUcard hU hUB hWH hWbot Finset.univ
        (blockSupportFilter S F) := by
  classical
  funext K
  by_cases h :
      blockLiftVertex hUcard hU hUB
          (le_trans (le_sup_left : W ≤ W ⊔ (inst.sideCondition U).H) hWH.le)
          hWbot K ∈ S
  · simp [blockTraceAssignment, blockSupportFilter, h]
  · simp [blockTraceAssignment, blockSupportFilter, h]

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Tracing preserves the cardinality of each local list. -/
theorem blockTraceAssignment_card
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : Finset (BlockVertex inst ell k U))
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v))
    (K : GrVertex ell W)
    (hS : blockLiftVertex hUcard hU hUB
      (le_trans (le_sup_left : W ≤ W ⊔ (inst.sideCondition U).H) hWH.le)
      hWbot K ∈ S) :
    (blockTraceAssignment hUcard hU hUB hWH hWbot S F K).card =
      (F (blockLiftVertex hUcard hU hUB
        (le_trans (le_sup_left : W ≤ W ⊔ (inst.sideCondition U).H) hWH.le)
        hWbot K)).card := by
  classical
  let hWle : W ≤ inst.varSpace U :=
    le_trans (le_sup_left : W ≤ W ⊔ (inst.sideCondition U).H) hWH.le
  let v := blockLiftVertex hUcard hU hUB hWle hWbot K
  let htrace : blockTrace W v = (K : Submodule F2 W) :=
    blockTrace_blockLiftVertex hUcard hU hUB hWle hWbot K
  have hvS : v ∈ S := by
    simpa [v, hWle] using hS
  change (if v ∈ S then
      (F v).image (fun f => htrace ▸ (blockColorEquiv hWH hWbot v f))
    else ∅).card = (F v).card
  rw [ite_eq_left hvS]
  exact Finset.card_image_of_injective _ (fun f₁ f₂ h =>
    (blockColorEquiv hWH hWbot v).injective (by
      have h' := congrArg (fun z : LocalFun (K : Submodule F2 W) => htrace.symm ▸ z) h
      simpa using h'))

/-- The support `S` transported to the ordinary Grassmann graph on the fixed complement. -/
noncomputable def blockTraceSupport
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : Finset (BlockVertex inst ell k U)) : Finset (GrVertex ell W) := by
  classical
  exact S.image (blockVertexEquiv hUcard hU hUB hWH hWbot)

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The trace bijection preserves the cardinality of the support. -/
theorem blockTraceSupport_card
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : Finset (BlockVertex inst ell k U)) :
    (blockTraceSupport hUcard hU hUB hWH hWbot S).card = S.card := by
  classical
  unfold blockTraceSupport
  exact Finset.card_image_of_injective _
    (blockVertexEquiv hUcard hU hUB hWH hWbot).injective

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Replacing a block span by any `AVertex` witness does not change its
side-conditioned color type. -/
theorem blockColor_type_eq_of_witness
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (v : BlockVertex inst ell k U) (a : AVertex inst k ell)
    (hU : a.U = U) (hY : a.span = v.1) :
    BlockColor inst ell k U v =
      {g : LocalFun a.span //
        (inst.sideCondition a.U).Respects
          (le_sup_right : (inst.sideCondition a.U).H ≤ a.span) g} := by
  rcases v with ⟨Y, h⟩
  cases hY
  cases hU
  rfl

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The side-conditioned color alphabet at every block vertex has `2^ell` elements. -/
theorem blockColor_card
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (v : BlockVertex inst ell k U) :
    Nat.card (BlockColor inst ell k U v) = 2 ^ ell := by
  rcases v.property with ⟨a, hU, hY⟩
  rw [blockColor_type_eq_of_witness v a hU hY]
  exact aVertex_sideFun_card a

/-! ## Cross-question one-to-one geometry -/

/-- The block vertex `a.span` of an `AVertex` `a`. -/
def aVertexBlockVertex
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell) :
    BlockVertex inst ell k a.U :=
  ⟨a.span, ⟨a, rfl, rfl⟩⟩

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- An ambient `ell`-space transverse to the equation space is the complement `L` of an
`AVertex` for `U`.

This realizes the block `L ⊕ H_U` when the second question is contained in `X_U`: the ambient
space supplies the complement `L`, and transversality gives the field `L_inf`. -/
theorem exists_aVertex_of_transverse_span
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (L : GrVertex ell (Space ι))
    (hLle : (L : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hLinf : (L : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥) :
    ∃ a : AVertex inst k ell,
      a.U = U ∧ a.L = (L : Submodule F2 (Space ι)) ∧
        a.span = (L : Submodule F2 (Space ι)) ⊔
          (inst.sideCondition U).H := by
  let a : AVertex inst k ell :=
    { U := U
      card_U := hUcard
      legit := hU
      legitB := hUB
      L := (L : Submodule F2 (Space ι))
      finrank_L := L.2
      L_le := hLle
      L_inf := hLinf }
  refine ⟨a, rfl, rfl, ?_⟩
  rfl

/-- The KMS geometric condition for a 1-to-1 edge between two block spans.

The three dimensions are written with the span representatives stored by `BlockVertex`:
`v.1 ⊔ H_{U'}`, `w.1 ⊔ H_U`, and `v.1 ⊔ w.1`. -/
def blockOneToOne
    {inst : ThreeLin ι E} {ell : ℕ} {U U' : Finset E}
    (v : BlockVertex inst ell k U) (w : BlockVertex inst ell k U') : Prop :=
  Module.finrank F2 (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) =
      Module.finrank F2 (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) ∧
    Module.finrank F2 (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) =
      Module.finrank F2 (v.1 ⊔ w.1 : Submodule F2 (Space ι))

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- On a 1-to-1 edge, the three spans `v.1 ⊔ H_{U'}`, `w.1 ⊔ H_U` and `v.1 ⊔ w.1` are equal. -/
theorem blockOneToOne_spans_eq
    {inst : ThreeLin ι E} {ell : ℕ} {U U' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    (h : blockOneToOne v w) :
    (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) = v.1 ⊔ w.1 ∧
      (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) = v.1 ⊔ w.1 := by
  rcases h with ⟨hAA', hAZ⟩
  have hA_le : (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) ≤ v.1 ⊔ w.1 := by
    exact sup_le_sup le_rfl (blockVertex_side_le w)
  have hA_eq : (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) = v.1 ⊔ w.1 :=
    Submodule.eq_of_le_of_finrank_eq hA_le hAZ
  have hA'_le : (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) ≤ v.1 ⊔ w.1 := by
    exact sup_le le_sup_right ((blockVertex_side_le v).trans le_sup_left)
  have hA'Z : Module.finrank F2 (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) =
      Module.finrank F2 (v.1 ⊔ w.1 : Submodule F2 (Space ι)) := hAA'.symm.trans hAZ
  refine ⟨hA_eq, ?_⟩
  exact Submodule.eq_of_le_of_finrank_eq hA'_le hA'Z

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Two block vertices built from the same complement `L` satisfy the 1-to-1 dimension
condition. -/
theorem blockOneToOne_of_common_L
    {inst : ThreeLin ι E} {ell k : ℕ}
    {a b : AVertex inst k ell} (hL : a.L = b.L) :
    blockOneToOne (aVertexBlockVertex a) (aVertexBlockVertex b) := by
  constructor
  · apply congrArg (fun S : Submodule F2 (Space ι) => Module.finrank F2 S)
    change (a.L ⊔ a.H) ⊔ b.H = (b.L ⊔ b.H) ⊔ a.H
    rw [hL]
    ac_rfl
  · apply congrArg (fun S : Submodule F2 (Space ι) => Module.finrank F2 S)
    change (a.L ⊔ a.H) ⊔ b.H = (a.L ⊔ a.H) ⊔ (b.L ⊔ b.H)
    rw [hL]
    ac_rfl

/-! The next two declarations use `a`'s own reduced representative `R_a = (reducedVertex a).L`
rather than the representative of the folded *class* of `a`.  The two spaces play the same role
(`sup_eq_of_foldRel`), but `R_a` is available for vertices whose tuples have different sizes,
while the quotient `FoldedVertex hthin k ell` is taken at a single `k`. -/

/-- The KMS 1-to-1 color correspondence between the side-respecting colors of two `AVertex`
witnesses related by `FoldRel`. -/
noncomputable def aVertex_sideColorEquiv
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (a b : AVertex inst k ell) (hrel : FoldRel a b) :
    {g : LocalFun a.span //
        @SideCondition.Respects (Space ι) _ _ (inst.sideCondition a.U) a.span
          (le_sup_right : (inst.sideCondition a.U).H ≤ a.span) g} ≃
      {g : LocalFun b.span //
        @SideCondition.Respects (Space ι) _ _ (inst.sideCondition b.U) b.span
          (le_sup_right : (inst.sideCondition b.U).H ≤ b.span) g} := by
  let c : FoldedVertex (inst := inst) hthin k ell := FoldedVertex.mk (inst := inst) a
  have hbc : (FoldedVertex.mk (inst := inst) b : FoldedVertex (inst := inst) hthin k ell) = c :=
    FoldedVertex.mk_eq_mk_iff.2 (FoldRel.symm hrel)
  let ea : LocalFun c.repSpace ≃ LocalFun a.L :=
    Equiv.ofBijective
      (fun σ => FoldedVertex.unfold σ (a := a) (by rfl))
      (FoldedEdge.unfold_bijective (h := (by rfl)))
  let eb : LocalFun c.repSpace ≃ LocalFun b.L :=
    Equiv.ofBijective
      (fun σ => FoldedVertex.unfold σ (a := b) hbc)
      (FoldedEdge.unfold_bijective hbc)
  exact (aVertex_sideFunEquiv a).symm.trans
    (ea.symm.trans (eb.trans (aVertex_sideFunEquiv b)))

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The folded color correspondence preserves restrictions to a common
subspace of the two complementary `L`-spaces. -/
theorem aVertex_sideColorEquiv_resLE_eq
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (a b : AVertex inst k ell) (hrel : FoldRel a b)
    {D : Submodule F2 (Space ι)} (hDa : D ≤ a.L) (hDb : D ≤ b.L)
    (f : {g : LocalFun a.span //
        @SideCondition.Respects (Space ι) _ _ (inst.sideCondition a.U) a.span
          (le_sup_right : (inst.sideCondition a.U).H ≤ a.span) g}) :
    resLE (hDa.trans (le_sup_left : a.L ≤ a.span)) f.1 =
      resLE (hDb.trans (le_sup_left : b.L ≤ b.span))
        ((aVertex_sideColorEquiv hthin a b hrel f).1) := by
  let c : FoldedVertex (inst := inst) hthin k ell := FoldedVertex.mk (inst := inst) a
  have hbc : (FoldedVertex.mk (inst := inst) b :
      FoldedVertex (inst := inst) hthin k ell) = c :=
    FoldedVertex.mk_eq_mk_iff.2 (FoldRel.symm hrel)
  let ea : LocalFun c.repSpace ≃ LocalFun a.L :=
    Equiv.ofBijective
      (fun σ => FoldedVertex.unfold σ (a := a) (by rfl))
      (FoldedEdge.unfold_bijective (h := (by rfl)))
  let eb : LocalFun c.repSpace ≃ LocalFun b.L :=
    Equiv.ofBijective
      (fun σ => FoldedVertex.unfold σ (a := b) hbc)
      (FoldedEdge.unfold_bijective hbc)
  let fA : LocalFun a.L := (aVertex_sideFunEquiv a).symm f
  let σ : LocalFun c.repSpace := ea.symm fA
  let fB : LocalFun b.L := eb σ
  have hfold : resLE hDa (FoldedVertex.unfold σ (a := a) (by rfl)) =
      resLE hDb (FoldedVertex.unfold σ (a := b) hbc) :=
    FoldedVertex.unfold_agree σ (by rfl) hbc
      (generalPosition c a b (by rfl) hbc) hDa hDb
  have hfold' : resLE hDa fA = resLE hDb fB := by
    rw [show FoldedVertex.unfold σ (a := a) (by rfl) = fA by
      change ea σ = fA
      exact ea.apply_symm_apply fA] at hfold
    change resLE hDa fA = resLE hDb (eb σ) at hfold
    exact hfold
  have hsource :
      resLE (hDa.trans (le_sup_left : a.L ≤ a.span)) f.1 = resLE hDa fA := by
    have hf : aVertex_sideFunEquiv a fA = f :=
      (aVertex_sideFunEquiv a).apply_symm_apply f
    rw [← hf]
    change resLE (hDa.trans (le_sup_left : a.L ≤ a.span))
        (extend a.L_inf fA (inst.eqFun a.U)) = resLE hDa fA
    calc
      _ = resLE hDa
          (resLE (le_sup_left : a.L ≤ a.span)
            (extend a.L_inf fA (inst.eqFun a.U))) :=
        (resLE_trans hDa (le_sup_left : a.L ≤ a.span) _).symm
      _ = resLE hDa fA := by rw [extend_restrict_left]
  have htarget :
      resLE (hDb.trans (le_sup_left : b.L ≤ b.span))
          ((aVertex_sideFunEquiv b fB).1) = resLE hDb fB := by
    change resLE (hDb.trans (le_sup_left : b.L ≤ b.span))
        (extend b.L_inf fB (inst.eqFun b.U)) = resLE hDb fB
    calc
      _ = resLE hDb
          (resLE (le_sup_left : b.L ≤ b.span)
            (extend b.L_inf fB (inst.eqFun b.U))) :=
        (resLE_trans hDb (le_sup_left : b.L ≤ b.span) _).symm
      _ = resLE hDb fB := by rw [extend_restrict_left]
  have hmap : aVertex_sideColorEquiv hthin a b hrel f =
      aVertex_sideFunEquiv b fB := by
    apply Subtype.ext
    change (aVertex_sideFunEquiv b)
        (eb (ea.symm ((aVertex_sideFunEquiv a).symm f))) =
      (aVertex_sideFunEquiv b fB).1
    change (aVertex_sideFunEquiv b fB).1 =
      (aVertex_sideFunEquiv b fB).1
    rfl
  rw [hmap, hsource, htarget]
  exact hfold'

/-- The 1-to-1 color correspondence of `aVertex_sideColorEquiv`, as a bijection between the
`BlockColor` types of the two block vertices. -/
noncomputable def aVertex_blockColorEquiv
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    (a b : AVertex inst k ell) (hrel : FoldRel a b) :
    BlockColor inst ell k a.U (aVertexBlockVertex a) ≃
      BlockColor inst ell k b.U (aVertexBlockVertex b) := by
  let eA := blockColor_type_eq_of_witness (aVertexBlockVertex a) a rfl rfl
  let eB := blockColor_type_eq_of_witness (aVertexBlockVertex b) b rfl rfl
  exact (Equiv.cast eA).trans
    ((aVertex_sideColorEquiv hthin a b hrel).trans (Equiv.cast eB.symm))

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The color correspondence `aVertex_blockColorEquiv` preserves restrictions to a common subspace
of the two complements, the restriction seen by the second prover. -/
theorem aVertex_blockColorEquiv_resLE_eq
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    {a b : AVertex inst k ell} (hrel : FoldRel a b)
    {D : Submodule F2 (Space ι)} (hDa : D ≤ a.L) (hDb : D ≤ b.L)
    (f : BlockColor inst ell k a.U (aVertexBlockVertex a)) :
    resLE (hDa.trans
      (le_sup_left : a.L ≤ (aVertexBlockVertex a).1)) f.1 =
      resLE (hDb.trans
        (le_sup_left : b.L ≤ (aVertexBlockVertex b).1))
        ((aVertex_blockColorEquiv hthin a b hrel f).1) := by
  let eA := blockColor_type_eq_of_witness (aVertexBlockVertex a) a rfl rfl
  let eB := blockColor_type_eq_of_witness (aVertexBlockVertex b) b rfl rfl
  have hcastA : (Equiv.cast eA f).1 = f.1 := by
    exact congrArg Subtype.val (cast_eq eA f)
  have hside := aVertex_sideColorEquiv_resLE_eq hthin a b hrel
    (D := D) hDa hDb (Equiv.cast eA f)
  have hcastB :
      (Equiv.cast eB.symm
        (aVertex_sideColorEquiv hthin a b hrel (Equiv.cast eA f))).1 =
        (aVertex_sideColorEquiv hthin a b hrel (Equiv.cast eA f)).1 := by
    exact congrArg Subtype.val (cast_eq eB.symm _)
  have hmap : aVertex_blockColorEquiv hthin a b hrel f =
      Equiv.cast eB.symm
        (aVertex_sideColorEquiv hthin a b hrel (Equiv.cast eA f)) := by
    rfl
  rw [hmap, hcastB]
  rw [hcastA] at hside
  exact hside

/-- The list of restrictions of the colors in a block list to a subspace `D` of the complement
`L`. -/
noncomputable def aVertex_restrictedList
    {inst : ThreeLin ι E} {ell : ℕ}
    {D : Submodule F2 (Space ι)} (a : AVertex inst k ell)
    (hDa : D ≤ a.L)
    (F : Finset (BlockColor inst ell k a.U (aVertexBlockVertex a))) :
    Finset (LocalFun D) := by
  classical
  exact F.image (fun f =>
    resLE (hDa.trans
      (le_sup_left : a.L ≤ (aVertexBlockVertex a).1)) f.1)

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The restricted list `F_V[L]` of the paper is the same for two 1-to-1-related `AVertex`
witnesses, given that the global assignment matches their lists. -/
theorem aVertex_restrictedList_eq_of_oneToOne
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    {a b : AVertex inst k ell} (hrel : FoldRel a b)
    {D : Submodule F2 (Space ι)} (hDa : D ≤ a.L) (hDb : D ≤ b.L)
    (F_a : Finset (BlockColor inst ell k a.U (aVertexBlockVertex a)))
    (F_b : Finset (BlockColor inst ell k b.U (aVertexBlockVertex b)))
    (hF : ∀ f, f ∈ F_a ↔
      aVertex_blockColorEquiv hthin a b hrel f ∈ F_b) :
    aVertex_restrictedList a hDa F_a =
      aVertex_restrictedList b hDb F_b := by
  classical
  let e := aVertex_blockColorEquiv hthin a b hrel
  have hF' : ∀ f, f ∈ F_a ↔ e f ∈ F_b := by
    simpa [e] using hF
  unfold aVertex_restrictedList
  ext g
  constructor
  · intro hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, hfg⟩
    refine Finset.mem_image.mpr ⟨e f, (hF' f).1 hf, ?_⟩
    calc
      resLE (hDb.trans
          (le_sup_left : b.L ≤ (aVertexBlockVertex b).1)) (e f).1 =
          resLE (hDa.trans
            (le_sup_left : a.L ≤ (aVertexBlockVertex a).1)) f.1 :=
        (aVertex_blockColorEquiv_resLE_eq hthin hrel hDa hDb f).symm
      _ = g := hfg
  · intro hg
    rcases Finset.mem_image.mp hg with ⟨g', hg', hgg'⟩
    obtain ⟨f, hfe⟩ := e.surjective g'
    have hf : f ∈ F_a := (hF' f).2 (by rw [hfe]; exact hg')
    refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
    calc
      resLE (hDa.trans
          (le_sup_left : a.L ≤ (aVertexBlockVertex a).1)) f.1 =
          resLE (hDb.trans
            (le_sup_left : b.L ≤ (aVertexBlockVertex b).1)) (e f).1 :=
        aVertex_blockColorEquiv_resLE_eq hthin hrel hDa hDb f
      _ = resLE (hDb.trans
          (le_sup_left : b.L ≤ (aVertexBlockVertex b).1)) g'.1 := by
        rw [hfe]
      _ = g := hgg'

/-- A 1-to-1 block edge carries a bijection between the two side-conditioned color alphabets. -/
noncomputable def blockOneToOneColorEquiv
    {inst : ThreeLin ι E} {ell : ℕ} {U U' : Finset E}
    (hthin : inst.PairwiseThin)
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    (h : blockOneToOne v w) :
    BlockColor inst ell k U v ≃ BlockColor inst ell k U' w := by
  classical
  let a : AVertex inst k ell := Classical.choose v.property
  let b : AVertex inst k ell := Classical.choose w.property
  have ha : a.U = U ∧ a.span = v.1 := Classical.choose_spec v.property
  have hb : b.U = U' ∧ b.span = w.1 := Classical.choose_spec w.property
  have hUa : a.U = U := ha.1
  have hYa : a.span = v.1 := ha.2
  have hUb : b.U = U' := hb.1
  have hYb : b.span = w.1 := hb.2
  have hAB :
      (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) = w.1 ⊔ inst.eqSpace U :=
    (blockOneToOne_spans_eq h).1.trans (blockOneToOne_spans_eq h).2.symm
  have hrel : FoldRel a b := by
    unfold FoldRel
    have hright : b.L ⊔ a.H ⊔ b.H = b.span ⊔ a.H := by
      change b.L ⊔ a.H ⊔ b.H = (b.L ⊔ b.H) ⊔ a.H
      ac_rfl
    rw [hright]
    change a.span ⊔ b.H = b.span ⊔ a.H
    rw [hYa, hYb]
    change v.1 ⊔ inst.eqSpace b.U = w.1 ⊔ inst.eqSpace a.U
    rw [hUb, hUa]
    exact hAB
  let eA := blockColor_type_eq_of_witness v a hUa hYa
  let eB := blockColor_type_eq_of_witness w b hUb hYb
  exact (Equiv.cast eA).trans
    ((aVertex_sideColorEquiv hthin a b hrel).trans (Equiv.cast eB.symm))

/-- Adjacency of block spans: `v` and `w` meet in dimension `ell + |U| - 1`, that is, they are
adjacent in the Grassmann graph of `(ell + |U|)`-spaces containing the equation space. -/
def blockAdjacent
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (v w : BlockVertex inst ell k U) : Prop := by
  let Y : Submodule F2 (Space ι) := v.1
  let Z : Submodule F2 (Space ι) := w.1
  exact Module.finrank F2 (Y ⊓ Z : Submodule F2 (Space ι)) + 1 = ell + U.card

/-- Two colors agree on the intersection of their adjacent block spans. -/
def blockAgrees
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {v w : BlockVertex inst ell k U}
    (f : BlockColor inst ell k U v) (g : BlockColor inst ell k U w) : Prop := by
  let Y : Submodule F2 (Space ι) := v.1
  let Z : Submodule F2 (Space ι) := w.1
  have hY : (Y ⊓ Z : Submodule F2 (Space ι)) ≤ Y := inf_le_left
  have hZ : (Y ⊓ Z : Submodule F2 (Space ι)) ≤ Z := inf_le_right
  exact resLE hY f.1 = resLE hZ g.1

/-- Two linear functions on `K` and on `L` agree on `K ⊓ L`. -/
def agreesOnInf
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K L : Submodule F2 V} (f : LocalFun K) (g : LocalFun L) : Prop :=
  ∀ x : ↥(K ⊓ L),
    f ⟨x.1, x.2.1⟩ = g ⟨x.1, x.2.2⟩

/-- Agreement of two colors on traces in the fixed complement, on the intersection of the
traces. -/
def blockTraceAgrees
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    {v w : BlockVertex inst ell k U}
    (f : LocalFun (blockTrace W v)) (g : LocalFun (blockTrace W w)) : Prop :=
  agreesOnInf f g

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The trace-agreement relation is the ambient agreement relation on the common
intersection with the fixed complement. -/
theorem blockTraceAgrees_iff_ambient
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    {v w : BlockVertex inst ell k U}
    (f : BlockColor inst ell k U v) (g : BlockColor inst ell k U w) :
    blockTraceAgrees (W := W) (v := v) (w := w)
        (blockColorTrace (W := W) v f) (blockColorTrace (W := W) w g) ↔
      resLE (le_trans inf_le_left inf_le_left : (v.1 ⊓ w.1) ⊓ W ≤ v.1) f.1 =
        resLE (le_trans inf_le_left inf_le_right : (v.1 ⊓ w.1) ⊓ W ≤ w.1) g.1 := by
  unfold blockTraceAgrees agreesOnInf
  have htrace_v (z : blockTrace W v) :
      blockColorTrace (W := W) v f z =
        f.1 ⟨(z : Space ι),
          (inf_le_left : v.1 ⊓ W ≤ v.1) z.2⟩ := by
    simp [blockColorTrace, blockTraceToInf, resLE_apply]
    congr 1
  have htrace_w (z : blockTrace W w) :
      blockColorTrace (W := W) w g z =
        g.1 ⟨(z : Space ι),
          (inf_le_left : w.1 ⊓ W ≤ w.1) z.2⟩ := by
    simp [blockColorTrace, blockTraceToInf, resLE_apply]
    congr 1
  constructor
  · intro h
    ext x
    have hMK : (v.1 ⊓ w.1) ⊓ W ≤ v.1 ⊓ W :=
      le_inf (le_trans inf_le_left inf_le_left) inf_le_right
    have hML : (v.1 ⊓ w.1) ⊓ W ≤ w.1 ⊓ W :=
      le_inf (le_trans inf_le_left inf_le_right) inf_le_right
    let xKL : ↥(blockTrace W v ⊓ blockTrace W w) :=
        ⟨⟨(x : Space ι), (inf_le_right : (v.1 ⊓ w.1) ⊓ W ≤ W) x.2⟩,
        ⟨hMK x.2, hML x.2⟩⟩
    have hx := h xKL
    rw [htrace_v, htrace_w] at hx
    simpa [xKL] using hx
  · intro h x
    have hxK := x.2.1
    have hxL := x.2.2
    change (x : Space ι) ∈ v.1 ⊓ W at hxK
    change (x : Space ι) ∈ w.1 ⊓ W at hxL
    let xM : ↥((v.1 ⊓ w.1) ⊓ W) :=
      ⟨(x : Space ι), ⟨⟨hxK.1, hxL.1⟩, x.1.2⟩⟩
    have hx := congrArg (fun k : LocalFun ((v.1 ⊓ w.1) ⊓ W) => k xM) h
    rw [htrace_v, htrace_w]
    simpa [xM] using hx

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Side-respecting colors agree on a block intersection exactly when their
traces agree on the corresponding ordinary Grassmann intersection. -/
theorem blockAgrees_iff_blockTraceAgrees
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    {v w : BlockVertex inst ell k U}
    (f : BlockColor inst ell k U v) (g : BlockColor inst ell k U w) :
    blockAgrees f g ↔
    blockTraceAgrees (W := W) (v := v) (w := w)
        (blockColorTrace (W := W) v f) (blockColorTrace (W := W) w g) := by
  rw [blockTraceAgrees_iff_ambient (W := W) f g]
  change
    (resLE (inf_le_left : v.1 ⊓ w.1 ≤ v.1) f.1 =
      resLE (inf_le_right : v.1 ⊓ w.1 ≤ w.1) g.1) ↔
      resLE (le_trans inf_le_left inf_le_left : (v.1 ⊓ w.1) ⊓ W ≤ v.1) f.1 =
        resLE (le_trans inf_le_left inf_le_right : (v.1 ⊓ w.1) ⊓ W ≤ w.1) g.1
  have hY : v.1 ≤ W ⊔ (inst.sideCondition U).H := by
    calc
      v.1 ≤ inst.varSpace U := blockVertex_le_varSpace v
      _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  have hZ : w.1 ≤ W ⊔ (inst.sideCondition U).H := by
    calc
      w.1 ≤ inst.varSpace U := blockVertex_le_varSpace w
      _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  have hH : (inst.sideCondition U).H ≤ v.1 ⊓ w.1 :=
    le_inf (blockVertex_side_le v) (blockVertex_side_le w)
  have hH' : inst.eqSpace U ≤ v.1 ⊓ w.1 := by
    change (inst.sideCondition U).H ≤ v.1 ⊓ w.1
    exact hH
  have hIupper : v.1 ⊓ w.1 ≤ W ⊔ (inst.sideCondition U).H :=
    le_trans inf_le_left hY
  have hsplit :
      ((v.1 ⊓ w.1) ⊓ W) ⊔ (inst.sideCondition U).H = v.1 ⊓ w.1 :=
    DKKMS.sup_inf_eq_self hH hIupper
  have hdisj :
      ((v.1 ⊓ w.1) ⊓ W) ⊓ (inst.sideCondition U).H = ⊥ := by
    refine le_antisymm ?_ bot_le
    exact le_trans
      (le_inf (le_trans inf_le_left inf_le_right) inf_le_right)
      (le_of_eq hWbot)
  have hsplit' :
      ((v.1 ⊓ w.1) ⊓ W) ⊔ inst.eqSpace U = v.1 ⊓ w.1 := by
    change ((v.1 ⊓ w.1) ⊓ W) ⊔ (inst.sideCondition U).H = v.1 ⊓ w.1
    exact hsplit
  have hdisj' :
      ((v.1 ⊓ w.1) ⊓ W) ⊓ inst.eqSpace U = ⊥ := by
    change ((v.1 ⊓ w.1) ⊓ W) ⊓ (inst.sideCondition U).H = ⊥
    exact hdisj
  constructor
  · intro h
    calc
      resLE (le_trans inf_le_left inf_le_left : (v.1 ⊓ w.1) ⊓ W ≤ v.1) f.1 =
          resLE (inf_le_left : (v.1 ⊓ w.1) ⊓ W ≤ v.1 ⊓ w.1)
            (resLE (inf_le_left : v.1 ⊓ w.1 ≤ v.1) f.1) := by
        rw [resLE_trans]
      _ = resLE (inf_le_left : (v.1 ⊓ w.1) ⊓ W ≤ v.1 ⊓ w.1)
            (resLE (inf_le_right : v.1 ⊓ w.1 ≤ w.1) g.1) := by rw [h]
      _ = resLE (le_trans inf_le_left inf_le_right : (v.1 ⊓ w.1) ⊓ W ≤ w.1) g.1 := by
        rw [resLE_trans]
  · intro h
    let hSleI :
        ((v.1 ⊓ w.1) ⊓ W) ⊔ inst.eqSpace U ≤ v.1 ⊓ w.1 :=
      le_of_eq hsplit'
    let hIleS : v.1 ⊓ w.1 ≤
        ((v.1 ⊓ w.1) ⊓ W) ⊔ inst.eqSpace U :=
      le_of_eq hsplit'.symm
    let hHleS : inst.eqSpace U ≤
        ((v.1 ⊓ w.1) ⊓ W) ⊔ inst.eqSpace U :=
      le_sup_right
    let fI : LocalFun (v.1 ⊓ w.1) :=
      resLE (inf_le_left : v.1 ⊓ w.1 ≤ v.1) f.1
    let gI : LocalFun (v.1 ⊓ w.1) :=
      resLE (inf_le_right : v.1 ⊓ w.1 ≤ w.1) g.1
    have hM :
        resLE (inf_le_left : (v.1 ⊓ w.1) ⊓ W ≤ v.1 ⊓ w.1) fI =
          resLE (inf_le_left : (v.1 ⊓ w.1) ⊓ W ≤ v.1 ⊓ w.1) gI := by
      simpa [fI, gI, resLE_trans] using h
    have hfside :
        resLE (blockVertex_side_le v) f.1 = (inst.sideCondition U).h := by
      exact f.2
    have hgside :
        resLE (blockVertex_side_le w) g.1 = (inst.sideCondition U).h := by
      exact g.2
    have hHf :
        resLE hHleS
          (resLE hSleI fI) = (inst.sideCondition U).h := by
      rw [resLE_trans]
      have hfI :
          resLE hH' fI = (inst.sideCondition U).h := by
        dsimp [fI]
        rw [resLE_trans]
        exact hfside
      simpa using hfI
    have hHg :
        resLE hHleS
          (resLE hSleI gI) = (inst.sideCondition U).h := by
      rw [resLE_trans]
      have hgI :
          resLE hH' gI = (inst.sideCondition U).h := by
        dsimp [gI]
        rw [resLE_trans]
        exact hgside
      simpa using hgI
    have hM' :
        resLE (le_sup_left : (v.1 ⊓ w.1) ⊓ W ≤
          ((v.1 ⊓ w.1) ⊓ W) ⊔ inst.eqSpace U)
          (resLE hSleI fI) =
        resLE (le_sup_left : (v.1 ⊓ w.1) ⊓ W ≤
          ((v.1 ⊓ w.1) ⊓ W) ⊔ inst.eqSpace U)
          (resLE hSleI gI) := by
      rw [resLE_trans, resLE_trans]
      exact hM
    have hsum :
        resLE hSleI fI = resLE hSleI gI := by
      apply Grassmann.eq_of_restrict_eq hdisj'
      · exact hM'
      · rw [hHf, hHg]
    have hI : fI = gI := by
      ext x
      have hx := congrArg
        (fun k : LocalFun (((v.1 ⊓ w.1) ⊓ W) ⊔ inst.eqSpace U) =>
          k ⟨(x : Space ι), hIleS x.2⟩) hsum
      simp only [resLE_apply] at hx
      simpa using hx
    simpa [fI, gI] using hI

/-- Adjacency in the Grassmann graph `G(V, ell)`: two `ell`-spaces meeting in dimension
`ell - 1`. -/
def traceAdjacent
    {V : Type*} [AddCommGroup V] [Module F2 V] {ell : ℕ}
    (K L : GrVertex ell V) : Prop :=
  Module.finrank F2
      (((K : Submodule F2 V) ⊓ (L : Submodule F2 V)) : Submodule F2 V) + 1 = ell

/-- A `(j, δ)`-assignment to the Grassmann graph `G(V, ell)` in the sense of KMS: a support `S` of
density at least `δ`, lists of exactly `j` linear functions on `S`, and, for every edge inside
`S`, some pair of list entries agreeing on the intersection. Lists outside `S` are
unconstrained. -/
def IsGrassmannListAssignment
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (ell : ℕ) [Fintype (GrVertex ell V)] (j : ℕ) (δ : ℝ)
    (S : Finset (GrVertex ell V)) (F : ListAssignment ell V) : Prop :=
  δ * (Fintype.card (GrVertex ell V) : ℝ) ≤ (S.card : ℝ) ∧
    (∀ K ∈ S, (F K).card = j) ∧
    (∀ K ∈ S, ∀ L ∈ S, traceAdjacent K L →
      ∃ f ∈ F K, ∃ g ∈ F L, agreesOnInf f g)

/-- The Grassmann hypothesis of KMS (the first hypothesis of Section 2.3, "Our hypotheses"): for
every `j ≥ 1` and `δ > 0` there are `q`, `C ∈ (0, 1)` and `α : ℕ → (0, 1]` such that for all large
`ell` and all large `n`, every `(j, δ)`-assignment `F` to `G(V, ell)` with `dim V = n` admits, for
at least an `α ell` fraction of the `q`-spaces `Q`, a linear function `g` on `V` with
`Pr[g|_L ∈ F[L] | Q ⊆ L] ≥ C`.

KMS state this as a hypothesis and do not prove it; it is not proved in this library either,
and theorems that need it take it as an assumption. The list map is total
only as the Lean representation of the paper's partial list assignment. -/
def GrassmannMain2 : Prop := by
  classical
  exact ∀ j : ℕ, 1 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ q : ℕ, ∃ C : ℝ, 0 < C ∧ C < 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell ≤ 1) ∧
      ∃ ell₀ : ℕ, ∀ ell ≥ ell₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Finite V]
          [Fintype V] [Module.Finite F2 V],
          Module.finrank F2 V = n →
          ∀ (S : Finset (GrVertex ell V)) (F : ListAssignment ell V),
            IsGrassmannListAssignment ell j δ S F →
            α ell ≤ Probability.avg (fun Q : GrVertex q V =>
              if ∃ g : V →ₗ[F2] F2,
                C ≤ conditionalListAgreement F Q g then (1 : ℝ) else 0)

/-- Push a Grassmann vertex in the complement subtype into the ambient space. -/
def blockAmbientVertex
    {W : Submodule F2 (Space ι)} {q : ℕ}
    (K : GrVertex q W) : GrVertex q (Space ι) :=
  ⟨(K : Submodule F2 W).map W.subtype, by
    rw [Submodule.finrank_map_subtype_eq]
    exact K.2⟩

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
  [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The trace in the fixed complement of a `q`-space transverse to the equation space, as a
`q`-space of `W`. -/
def blockComplementVertex
    {inst : ThreeLin ι E} {q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (Q : GrVertex q (Space ι))
    (hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓ (inst.sideCondition U).H = ⊥) :
    GrVertex q W := by
  let Y : Submodule F2 (Space ι) :=
    ((Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H) ⊓ W
  let K : Submodule F2 W := Submodule.comap W.subtype Y
  have hYleW : Y ≤ W := by
    dsimp [Y]
    exact inf_le_right
  have hQHleVar :
      (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H ≤
        inst.varSpace U := by
    exact sup_le hQvar (inst.eqSpace_le_varSpace U)
  have hYsup : Y ⊔ (inst.sideCondition U).H =
      (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H := by
    dsimp [Y]
    apply DKKMS.sup_inf_eq_self
    · exact le_sup_right
    · calc
        (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H ≤
            inst.varSpace U := hQHleVar
        _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  have hYHbot : Y ⊓ (inst.sideCondition U).H = ⊥ := by
    apply le_antisymm
    · calc
        Y ⊓ (inst.sideCondition U).H ≤
            W ⊓ (inst.sideCondition U).H :=
          inf_le_inf hYleW le_rfl
        _ = ⊥ := hWbot
    · exact bot_le
  have hQHrank := Submodule.finrank_sup_add_finrank_inf_eq
    (Q : Submodule F2 (Space ι)) (inst.sideCondition U).H
  rw [hQH, finrank_bot, Q.2] at hQHrank
  have hYrankEq := Submodule.finrank_sup_add_finrank_inf_eq
    Y (inst.sideCondition U).H
  rw [hYsup, hYHbot, finrank_bot] at hYrankEq
  have hYrank : Module.finrank F2 Y = q := by
    omega
  refine ⟨K, ?_⟩
  dsimp [K]
  calc
    Module.finrank F2 (Submodule.comap W.subtype Y) =
        Module.finrank F2 Y := by
      exact (Submodule.comapSubtypeEquivOfLe hYleW).finrank_eq
    _ = q := hYrank

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- A fixed complement of the equation space remains a complement after passing
to the variable-space subtype. -/
theorem block_complement_comap_isCompl
    {inst : ThreeLin ι E} {U : Finset E} {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥) :
    IsCompl
      (Submodule.comap (inst.varSpace U).subtype W)
      (Submodule.comap (inst.varSpace U).subtype ((inst.sideCondition U).H)) := by
  let S : Submodule F2 (Space ι) := inst.varSpace U
  let H : Submodule F2 (Space ι) := (inst.sideCondition U).H
  let W' : Submodule F2 S := Submodule.comap S.subtype W
  let H' : Submodule F2 S := Submodule.comap S.subtype H
  have hWH' : W ⊔ H = S := hWH
  have hWbot' : W ⊓ H = ⊥ := hWbot
  have hWle : W ≤ S := by
    calc
      W ≤ W ⊔ H := le_sup_left
      _ = S := hWH'
  have hHle : H ≤ S := by
    change inst.eqSpace U ≤ inst.varSpace U
    exact inst.eqSpace_le_varSpace U
  have hWmap : W'.map S.subtype = W := by
    dsimp [W']
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 hWle
  have hHmap : H'.map S.subtype = H := by
    dsimp [H']
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 hHle
  have hsup' : W' ⊔ H' = ⊤ := by
    let p : Submodule F2 S := W' ⊔ H'
    have hpmap : p.map S.subtype = S := by
      dsimp [p]
      rw [Submodule.map_sup, hWmap, hHmap, hWH']
    change p = ⊤
    rw [show p = Submodule.comap S.subtype (p.map S.subtype) by
      exact (Submodule.comap_map_eq_of_injective S.injective_subtype p).symm]
    rw [hpmap]
    ext x
    simp
  have hbot' : W' ⊓ H' = ⊥ := by
    let p : Submodule F2 S := W' ⊓ H'
    have hpmap : p.map S.subtype = (⊥ : Submodule F2 (Space ι)) := by
      dsimp [p]
      rw [Submodule.map_inf S.subtype S.injective_subtype, hWmap, hHmap, hWbot']
    change p = ⊥
    rw [show p = Submodule.comap S.subtype (p.map S.subtype) by
      exact (Submodule.comap_map_eq_of_injective S.injective_subtype p).symm]
    rw [hpmap]
    ext x
    simp
  change IsCompl W' H'
  exact ⟨disjoint_iff.2 hbot', codisjoint_iff.2 hsup'⟩

/-- The map from a transverse `q`-space of the subtype `varSpace U` to the fixed complement,
later identified with `blockComplementVertex`. -/
noncomputable def blockComplementTraceVertex
    {inst : ThreeLin ι E} {q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (Q : GrVertex q (inst.varSpace U))
    (hQH : (Q : Submodule F2 (inst.varSpace U)) ⊓
      Submodule.comap (inst.varSpace U).subtype ((inst.sideCondition U).H) = ⊥) :
    GrVertex q W := by
  let S : Submodule F2 (Space ι) := inst.varSpace U
  let H : Submodule F2 (Space ι) := (inst.sideCondition U).H
  let W' : Submodule F2 S := Submodule.comap S.subtype W
  let H' : Submodule F2 S := Submodule.comap S.subtype H
  have hWle : W ≤ S := by
    calc
      W ≤ W ⊔ H := le_sup_left
      _ = S := hWH
  let eW : (W' : Type _) ≃ₗ[F2] (W : Type _) :=
    Submodule.comapSubtypeEquivOfLe hWle
  let hcompl : IsCompl W' H' := block_complement_comap_isCompl hWH hWbot
  exact Grassmann.grVertexCongr eW q
    (TransverseFibers.traceVertex W' H' hcompl ⟨Q, hQH⟩)

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The subtype trace `blockComplementTraceVertex`, pushed back to the ambient space, is
`blockComplementVertex`. -/
theorem blockComplementTraceVertex_eq_blockComplementVertex
    {inst : ThreeLin ι E} {q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (Q : GrVertex q (inst.varSpace U))
    (hQH : (Q : Submodule F2 (inst.varSpace U)) ⊓
      Submodule.comap (inst.varSpace U).subtype ((inst.sideCondition U).H) = ⊥)
    (hQvar : ((DKKMS.windowPush (inst.varSpace U) Q).1 :
      Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQHambient : ((DKKMS.windowPush (inst.varSpace U) Q).1 :
      Submodule F2 (Space ι)) ⊓ (inst.sideCondition U).H = ⊥) :
    blockComplementTraceVertex hWH hWbot Q hQH =
      blockComplementVertex hWH hWbot (DKKMS.windowPush (inst.varSpace U) Q).1
        hQvar hQHambient := by
  let S : Submodule F2 (Space ι) := inst.varSpace U
  let H : Submodule F2 (Space ι) := (inst.sideCondition U).H
  let W' : Submodule F2 S := Submodule.comap S.subtype W
  let H' : Submodule F2 S := Submodule.comap S.subtype H
  have hWH' : W ⊔ H = S := hWH
  have hWbot' : W ⊓ H = ⊥ := hWbot
  have hWle : W ≤ S := by
    calc
      W ≤ W ⊔ H := le_sup_left
      _ = S := hWH'
  have hHle : H ≤ S := by
    change inst.eqSpace U ≤ inst.varSpace U
    exact inst.eqSpace_le_varSpace U
  have hWmap : W'.map S.subtype = W := by
    dsimp [W']
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 hWle
  have hHmap : H'.map S.subtype = H := by
    dsimp [H']
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 hHle
  let eW : (W' : Type _) ≃ₗ[F2] (W : Type _) :=
    Submodule.comapSubtypeEquivOfLe hWle
  let hcompl : IsCompl W' H' := block_complement_comap_isCompl hWH hWbot
  let T : GrVertex q W' :=
    TransverseFibers.traceVertex W' H' hcompl ⟨Q, hQH⟩
  let K : GrVertex q W := Grassmann.grVertexCongr eW q T
  let Qamb : GrVertex q (Space ι) := (DKKMS.windowPush S Q).1
  have hQmap :
      (Q : Submodule F2 S).map S.subtype = (Qamb : Submodule F2 (Space ι)) := by
    rfl
  have htrace :
      (TransverseFibers.trace W' H' hcompl ⟨Q, hQH⟩).map W'.subtype =
        ((Q : Submodule F2 S) ⊔ H') ⊓ W' :=
    TransverseFibers.trace_map_eq_sup_inf W' H' hcompl ⟨Q, hQH⟩
  have htraceAmbient :
      Submodule.map S.subtype
          ((TransverseFibers.trace W' H' hcompl ⟨Q, hQH⟩).map W'.subtype) =
        ((Qamb : Submodule F2 (Space ι)) ⊔ H) ⊓ W := by
    rw [htrace]
    rw [Submodule.map_inf S.subtype S.injective_subtype,
      Submodule.map_sup, hQmap, hHmap, hWmap]
  have hmap_comp :
      (Submodule.map W.subtype
          (Submodule.map eW.toLinearMap (T : Submodule F2 W'))) =
        (Submodule.map S.subtype
          (Submodule.map W'.subtype (T : Submodule F2 W'))) := by
    ext x
    constructor
    · intro hx
      rcases (Submodule.mem_map).1 hx with ⟨y, hy, hxy⟩
      rcases (Submodule.mem_map).1 hy with ⟨z, hz, hyz⟩
      apply (Submodule.mem_map).2
      refine ⟨z, (Submodule.mem_map).2 ⟨z, hz, rfl⟩, ?_⟩
      rw [← hxy, ← hyz]
      rfl
    · intro hx
      rcases (Submodule.mem_map).1 hx with ⟨z, hz, hzx⟩
      rcases (Submodule.mem_map).1 hz with ⟨y, hy, hzy⟩
      apply (Submodule.mem_map).2
      refine ⟨eW y, (Submodule.mem_map).2 ⟨y, hy, rfl⟩, ?_⟩
      rw [← hzx, ← hzy]
      rfl
  have hKmap :
      (K : Submodule F2 W).map W.subtype =
        ((Qamb : Submodule F2 (Space ι)) ⊔ H) ⊓ W := by
    change Submodule.map W.subtype
      (Submodule.map eW.toLinearMap (T : Submodule F2 W')) = _
    rw [hmap_comp]
    dsimp [T]
    exact htraceAmbient
  have hKsub :
      (K : Submodule F2 W) =
        Submodule.comap W.subtype
          (((Qamb : Submodule F2 (Space ι)) ⊔ H) ⊓ W) := by
    calc
      (K : Submodule F2 W) =
          Submodule.comap W.subtype ((K : Submodule F2 W).map W.subtype) :=
        (Submodule.comap_map_eq_of_injective W.injective_subtype _).symm
      _ = Submodule.comap W.subtype
          (((Qamb : Submodule F2 (Space ι)) ⊔ H) ⊓ W) := by rw [hKmap]
  apply Grassmann.GrVertex.ext
  change (K : Submodule F2 W) =
    Submodule.comap W.subtype
      (((Qamb : Submodule F2 (Space ι)) ⊔ H) ⊓ W)
  exact hKsub

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- Averaging over transverse `q`-spaces of `varSpace U` and taking the complement trace gives the
uniform average over `q`-spaces of the fixed complement. -/
theorem avg_blockComplementTraceVertex_eq_avg
    {inst : ThreeLin ι E} {q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (hK : Nonempty (GrVertex q W))
    (φ : GrVertex q W → ℝ) :
    Probability.avg (fun Q : TransverseFibers.transverseSpace q
        (Submodule.comap (inst.varSpace U).subtype ((inst.sideCondition U).H)) =>
      φ (blockComplementTraceVertex hWH hWbot Q.1 Q.2)) =
      Probability.avg φ := by
  let S : Submodule F2 (Space ι) := inst.varSpace U
  let H : Submodule F2 (Space ι) := (inst.sideCondition U).H
  let W' : Submodule F2 S := Submodule.comap S.subtype W
  let H' : Submodule F2 S := Submodule.comap S.subtype H
  have hWle : W ≤ S := by
    calc
      W ≤ W ⊔ H := le_sup_left
      _ = S := hWH
  let eW : (W' : Type _) ≃ₗ[F2] (W : Type _) :=
    Submodule.comapSubtypeEquivOfLe hWle
  let eVertex : GrVertex q W' ≃ GrVertex q W :=
    Grassmann.grVertexCongr eW q
  let hcompl : IsCompl W' H' := block_complement_comap_isCompl hWH hWbot
  have hK' : Nonempty (GrVertex q W') := by
    rcases hK with ⟨K⟩
    exact ⟨eVertex.symm K⟩
  change Probability.avg (fun Q : TransverseFibers.transverseSpace q H' =>
      φ (eVertex (TransverseFibers.traceVertex W' H' hcompl Q))) =
    Probability.avg φ
  calc
    Probability.avg (fun Q : TransverseFibers.transverseSpace q H' =>
        φ (eVertex (TransverseFibers.traceVertex W' H' hcompl Q))) =
        Probability.avg (fun K' : GrVertex q W' => φ (eVertex K')) := by
      exact TransverseFibers.avg_trace_eq_avg W' H' hcompl hK'
        (fun K' => φ (eVertex K'))
    _ = Probability.avg φ := Grassmann.avg_comp_equiv eVertex φ

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Transversality to the equation space in the subtype `varSpace U` is preserved by the push to
the ambient space. -/
theorem windowPush_transverse_inf_side_eq_bot
    {inst : ThreeLin ι E} {q : ℕ} {U : Finset E}
    (Q : TransverseFibers.transverseSpace q
      (Submodule.comap (inst.varSpace U).subtype ((inst.sideCondition U).H))) :
    ((DKKMS.windowPush (inst.varSpace U) Q.1).1 :
      Submodule F2 (Space ι)) ⊓ (inst.sideCondition U).H = ⊥ := by
  let S : Submodule F2 (Space ι) := inst.varSpace U
  let H : Submodule F2 (Space ι) := (inst.sideCondition U).H
  let H' : Submodule F2 S := Submodule.comap S.subtype H
  have hHle : H ≤ S := by
    change inst.eqSpace U ≤ inst.varSpace U
    exact inst.eqSpace_le_varSpace U
  have hHmap : H'.map S.subtype = H := by
    dsimp [H']
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 hHle
  have hQmap :
      (Q.1 : Submodule F2 S).map S.subtype =
        ((DKKMS.windowPush S Q.1).1 : Submodule F2 (Space ι)) := by
    rfl
  have hmap :
      Submodule.map S.subtype
          ((Q.1 : Submodule F2 S) ⊓ H') =
        ((DKKMS.windowPush S Q.1).1 : Submodule F2 (Space ι)) ⊓ H := by
    rw [Submodule.map_inf S.subtype S.injective_subtype, hQmap, hHmap]
  rw [← hmap, Q.2, Submodule.map_bot]

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The complement-trace map is uniform on the ambient `q`-spaces of `varSpace U` that are
transverse to the equation space; nontransverse spaces are not covered. -/
theorem avg_blockComplementVertex_of_transverse_eq_avg
    {inst : ThreeLin ι E} {q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (hK : Nonempty (GrVertex q W))
    (φ : GrVertex q W → ℝ) :
    Probability.avg (fun Q : TransverseFibers.transverseSpace q
        (Submodule.comap (inst.varSpace U).subtype ((inst.sideCondition U).H)) =>
      φ (blockComplementVertex hWH hWbot
        (DKKMS.windowPush (inst.varSpace U) Q.1).1
        (DKKMS.windowPush (inst.varSpace U) Q.1).2.2
        (windowPush_transverse_inf_side_eq_bot Q))) =
      Probability.avg φ := by
  calc
    Probability.avg (fun Q : TransverseFibers.transverseSpace q
        (Submodule.comap (inst.varSpace U).subtype ((inst.sideCondition U).H)) =>
      φ (blockComplementVertex hWH hWbot
        (DKKMS.windowPush (inst.varSpace U) Q.1).1
        (DKKMS.windowPush (inst.varSpace U) Q.1).2.2
        (windowPush_transverse_inf_side_eq_bot Q))) =
        Probability.avg (fun Q : TransverseFibers.transverseSpace q
          (Submodule.comap (inst.varSpace U).subtype ((inst.sideCondition U).H)) =>
        φ (blockComplementTraceVertex hWH hWbot Q.1 Q.2)) := by
      apply congrArg Probability.avg
      funext Q
      have hvertex := blockComplementTraceVertex_eq_blockComplementVertex
        hWH hWbot Q.1 Q.2 (DKKMS.windowPush (inst.varSpace U) Q.1).2.2
        (windowPush_transverse_inf_side_eq_bot Q)
      rw [hvertex]
    _ = Probability.avg φ :=
      avg_blockComplementTraceVertex_eq_avg hWH hWbot hK φ

open Grassmann Boolean
omit [DecidableEq E] in
open Classical in
/-- The KMS exceptional-mass estimate for `q`-spaces: among the `q`-spaces of the variable space of
a legitimate `k`-tuple `U` (with `q ≤ k`), those that meet the equation space nontrivially have
mass at most `2^(|U|+q)/2^(3k)`. -/
theorem blockNontransverseMass_le
    {inst : ThreeLin ι E} {U : Finset E} {k q : ℕ}
    (hU : U ∈ legitTuples inst k) (hq : q ≤ k) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
      (fun Q => if (Q : Submodule F2 (Space ι)) ⊓
        (inst.sideCondition U).H ≠ ⊥ then (1 : ℝ) else 0)
      ≤ (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) := by
  classical
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hdim :
      Module.finrank F2 ↥((inst.sideCondition U).H ⊓ inst.varSpace U) = U.card := by
    rw [inst.sideCondition_H]
    rw [inf_eq_left.2 (inst.eqSpace_le_varSpace U)]
    exact finrank_eqSpace hlegit
  have hWrank : Module.finrank F2 (inst.varSpace U) = 3 * k := by
    rw [finrank_varSpace hlegit, hcard]
  have hbound := density_meetsWithin_le_exact
    (V := Space ι) (ell := q) (h := U.card) (W := inst.varSpace U)
    (H := (inst.sideCondition U).H) hdim (by
      rw [hWrank]
      omega)
  rw [avgOn_indicator]
  simpa [meetsWithin, hWrank] using hbound

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
/-- The fixed-`Q` nontransverse mass inside the conditional `ell`-window. -/
theorem blockNontransverseConditionalMass_le
    {inst : ThreeLin ι E} {U : Finset E} {k ell q : ℕ}
    (hU : U ∈ legitTuples inst k)
    (Q : GrVertex q (Space ι))
    (hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥)
    (hqell : q < ell) (hellk : ell ≤ k) :
    Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
        (inst.varSpace U))
      (fun L => if (L : Submodule F2 (Space ι)) ⊓
        (inst.sideCondition U).H ≠ ⊥ then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) := by
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hdim' :
      Module.finrank F2
          (inst.eqSpace U ⊓ inst.varSpace U : Submodule F2 (Space ι)) = U.card := by
    rw [inf_eq_left.2 (inst.eqSpace_le_varSpace U)]
    exact finrank_eqSpace hlegit
  have hWrank : Module.finrank F2 (inst.varSpace U) = 3 * k := by
    rw [finrank_varSpace hlegit, hcard]
  have hellW : ell ≤ Module.finrank F2 (inst.varSpace U) := by
    rw [hWrank]
    omega
  have hSnonempty :
      (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)).Nonempty :=
    zoom_nonempty hQvar (by rw [Q.2]; omega) hellW
  have hSpos : (0 : ℝ) <
      (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)).card := by
    exact_mod_cast Finset.card_pos.2 hSnonempty
  let bad : Finset (GrVertex ell (Space ι)) :=
    (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)).filter
      (fun L => (L : Submodule F2 (Space ι)) ⊓
        inst.eqSpace U ≠ ⊥)
  have hbadNat := card_zoom_bad_mul_pow_inf_le
    (V := Space ι) (ell := ell) (q := q)
    (Q := (Q : Submodule F2 (Space ι)))
    (W := inst.varSpace U) (H := (inst.sideCondition U).H)
    hQH hQvar Q.2 hqell hellW
  have hbadNat' :
      bad.card * 2 ^ (3 * k) ≤
        2 ^ (U.card + ell + 1) *
          (zoom ell (Q : Submodule F2 (Space ι))
            (inst.varSpace U)).card := by
    rw [inst.sideCondition_H, hWrank, hdim'] at hbadNat
    simpa [bad] using hbadNat
  have hbadReal :
      (bad.card : ℝ) * (2 : ℝ) ^ (3 * k) ≤
        (2 : ℝ) ^ (U.card + ell + 1) *
          ((zoom ell (Q : Submodule F2 (Space ι))
            (inst.varSpace U)).card : ℝ) := by
    exact_mod_cast hbadNat'
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (3 * k) := by
    positivity
  have hratio :
      (bad.card : ℝ) /
          (zoom ell (Q : Submodule F2 (Space ι))
            (inst.varSpace U)).card ≤
        (2 : ℝ) ^ (U.card + ell + 1) / 2 ^ (3 * k) := by
    apply (div_le_iff₀ hSpos).2
    have hdiv := div_le_div_of_nonneg_right hbadReal hpowpos.le
    calc
      (bad.card : ℝ) =
          (bad.card : ℝ) * (2 : ℝ) ^ (3 * k) /
            (2 : ℝ) ^ (3 * k) := by
        field_simp
      _ ≤ ((2 : ℝ) ^ (U.card + ell + 1) *
          (zoom ell (Q : Submodule F2 (Space ι))
            (inst.varSpace U)).card) /
            (2 : ℝ) ^ (3 * k) := hdiv
      _ = (2 : ℝ) ^ (U.card + ell + 1) /
            2 ^ (3 * k) *
          (zoom ell (Q : Submodule F2 (Space ι))
            (inst.varSpace U)).card := by ring
  rw [avgOn_indicator]
  rw [inst.sideCondition_H]
  change (bad.card : ℝ) /
      (zoom ell (Q : Submodule F2 (Space ι))
        (inst.varSpace U)).card ≤ _
  exact hratio


omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] [DecidableEq E]
  [Fintype E] in
/-- Containment of a pushed-up trace vertex is exactly containment of its
trace in the block span. -/
theorem blockAmbientVertex_le_iff_trace_le
    {inst : ThreeLin ι E} {ell q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)} (K : GrVertex q W)
    (v : BlockVertex inst ell k U) :
      (blockAmbientVertex K : Submodule F2 (Space ι)) ≤ v.1 ↔
      (K : Submodule F2 W) ≤ blockTrace W v := by
  change (K : Submodule F2 W).map W.subtype ≤ v.1 ↔ _
  rw [Submodule.map_le_iff_le_comap]
  simp only [blockTrace, Submodule.comap_inf]
  simp

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The intersection of two traces has the finrank of the ambient common
intersection with the fixed complement. -/
theorem blockTrace_inter_finrank
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    {v w : BlockVertex inst ell k U} :
    Module.finrank F2 (blockTrace W v ⊓ blockTrace W w : Submodule F2 W) =
      Module.finrank F2 ((v.1 ⊓ w.1) ⊓ W : Submodule F2 (Space ι)) := by
  have htrace : blockTrace W v ⊓ blockTrace W w =
      Submodule.comap W.subtype ((v.1 ⊓ w.1) ⊓ W) := by
    unfold blockTrace
    rw [← Submodule.comap_inf]
    congr 1
    simp [inf_left_comm, inf_comm]
  rw [htrace]
  exact (Submodule.comapSubtypeEquivOfLe
    (inf_le_right : (v.1 ⊓ w.1) ⊓ W ≤ W)).finrank_eq

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- Block adjacency is ordinary Grassmann adjacency of the traces in the fixed complement. -/
theorem blockAdjacent_iff_traceAdjacent
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hU : inst.Legit U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    {v w : BlockVertex inst ell k U} :
    blockAdjacent v w ↔
      traceAdjacent (blockTraceVertex hWH hWbot v)
        (blockTraceVertex hWH hWbot w) := by
  have hH : inst.eqSpace U ≤ v.1 ⊓ w.1 := by
    change (inst.sideCondition U).H ≤ v.1 ⊓ w.1
    exact le_inf (blockVertex_side_le v) (blockVertex_side_le w)
  have hY : v.1 ≤ W ⊔ inst.eqSpace U := by
    change v.1 ≤ W ⊔ (inst.sideCondition U).H
    calc
      v.1 ≤ inst.varSpace U := blockVertex_le_varSpace v
      _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  have hIupper : v.1 ⊓ w.1 ≤ W ⊔ inst.eqSpace U :=
    le_trans inf_le_left hY
  have hWbot' : W ⊓ inst.eqSpace U = ⊥ := by
    change W ⊓ (inst.sideCondition U).H = ⊥
    exact hWbot
  have hHrank : Module.finrank F2 (inst.eqSpace U) = U.card :=
    finrank_eqSpace hU
  have hclass := DKKMS.finrank_class
    (H := inst.eqSpace U) (W := W) (Y := v.1 ⊓ w.1) hH hIupper
  rw [hWbot', finrank_bot, hHrank] at hclass
  have hdim :
      Module.finrank F2 (v.1 ⊓ w.1 : Submodule F2 (Space ι)) =
        Module.finrank F2 ((v.1 ⊓ w.1) ⊓ W : Submodule F2 (Space ι)) + U.card := by
    omega
  change
    (Module.finrank F2 (v.1 ⊓ w.1 : Submodule F2 (Space ι)) + 1 = ell + U.card) ↔
      (Module.finrank F2 (blockTrace W v ⊓ blockTrace W w : Submodule F2 W) + 1 = ell)
  have htrace := blockTrace_inter_finrank (W := W) (v := v) (w := w)
  constructor
  · intro h
    rw [htrace]
    rw [hdim] at h
    omega
  · intro h
    rw [htrace] at h
    rw [hdim]
    omega

/-- A side-conditioned `(j, δ)`-assignment on the blocks of one tuple `U`. The list map is total,
but the exact-size and edge-consistency clauses are required only on the support `S`. -/
def IsSideBlockListAssignment
    {inst : ThreeLin ι E} {ell : ℕ} (U : Finset E) (j : ℕ) (δ : ℝ)
    (S : Finset (BlockVertex inst ell k U))
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v)) : Prop :=
  δ * (Fintype.card (BlockVertex inst ell k U) : ℝ) ≤ (S.card : ℝ) ∧
    (∀ v ∈ S, (F v).card = j) ∧
    (∀ v ∈ S, ∀ w ∈ S, blockAdjacent v w →
      ∃ f ∈ F v, ∃ g ∈ F w, blockAgrees f g)

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Dependent colors preserve block agreement across equal block vertices. -/
theorem blockAgrees_cast_iff
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {v v' w w' : BlockVertex inst ell k U}
    (hv : v' = v) (hw : w' = w)
    (f : BlockColor inst ell k U v) (g : BlockColor inst ell k U w) :
    blockAgrees (hv.symm ▸ f) (hw.symm ▸ g) ↔ blockAgrees f g := by
  cases hv
  cases hw
  rfl

/-- Ordinary intersection agreement is invariant under equality transport of
the two ambient submodules. -/
theorem agreesOnInf_cast_iff
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {K K' L L' : Submodule F2 V}
    (hK : K' = K) (hL : L' = L)
    (f : LocalFun K') (g : LocalFun L') :
    agreesOnInf (hK ▸ f) (hL ▸ g) ↔ agreesOnInf f g := by
  cases hK
  cases hL
  rfl

omit [DecidableEq E] [Fintype E] in
/-- The complement trace preserves the density bound of the support. -/
theorem blockTraceSupport_density
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    {j : ℕ} {δ : ℝ}
    {S : Finset (BlockVertex inst ell k U)}
    {F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v)}
    (hAssign : IsSideBlockListAssignment U j δ S F) :
    δ * (Fintype.card (GrVertex ell W) : ℝ) ≤
      (blockTraceSupport hUcard hU hUB hWH hWbot S).card := by
  have hcard : Fintype.card (BlockVertex inst ell k U) =
      Fintype.card (GrVertex ell W) :=
    Fintype.card_congr (blockVertexEquiv hUcard hU hUB hWH hWbot)
  have hsupport := blockTraceSupport_card hUcard hU hUB hWH hWbot S
  calc
    δ * (Fintype.card (GrVertex ell W) : ℝ) =
        δ * (Fintype.card (BlockVertex inst ell k U) : ℝ) := by rw [hcard]
    _ ≤ (S.card : ℝ) := hAssign.1
    _ = (blockTraceSupport hUcard hU hUB hWH hWbot S).card := by
      rw [hsupport]

omit [DecidableEq E] [Fintype E] in
/-- A traced vertex in the transported support keeps the prescribed list size. -/
theorem blockTraceAssignment_card_eq_of_mem_support
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    {j : ℕ} {δ : ℝ}
    {S : Finset (BlockVertex inst ell k U)}
    {F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v)}
    (hAssign : IsSideBlockListAssignment U j δ S F)
    {K : GrVertex ell W}
    (hK : K ∈ blockTraceSupport hUcard hU hUB hWH hWbot S) :
    (blockTraceAssignment hUcard hU hUB hWH hWbot S F K).card = j := by
  classical
  rcases Finset.mem_image.1 hK with ⟨v, hv, hK⟩
  rw [← hK]
  let hWle : W ≤ inst.varSpace U :=
    le_trans (le_sup_left : W ≤ W ⊔ (inst.sideCondition U).H) hWH.le
  have hleft :
      blockLiftVertex hUcard hU hUB hWle hWbot
          ((blockVertexEquiv hUcard hU hUB hWH hWbot) v) = v := by
    apply Subtype.ext
    exact congrArg Subtype.val
      ((blockVertexEquiv hUcard hU hUB hWH hWbot).left_inv v)
  have hvS : blockLiftVertex hUcard hU hUB hWle hWbot
      ((blockVertexEquiv hUcard hU hUB hWH hWbot) v) ∈ S := by
    rw [hleft]
    exact hv
  rw [blockTraceAssignment_card hUcard hU hUB hWH hWbot S F _ hvS]
  change (F (blockLiftVertex hUcard hU hUB hWle hWbot
    ((blockVertexEquiv hUcard hU hUB hWH hWbot) v))).card = j
  rw [hleft]
  exact hAssign.2.1 v hv

omit [DecidableEq E] [Fintype E] in
/-- The complement trace turns a side-conditioned `(j, δ)`-assignment into a `(j, δ)`-assignment on
the ordinary Grassmann graph of the fixed complement. -/
theorem blockTraceAssignment_isGrassmannListAssignment
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    {j : ℕ} {δ : ℝ}
    {S : Finset (BlockVertex inst ell k U)}
    {F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v)}
    (hAssign : IsSideBlockListAssignment U j δ S F) :
    IsGrassmannListAssignment ell j δ
      (blockTraceSupport hUcard hU hUB hWH hWbot S)
      (blockTraceAssignment hUcard hU hUB hWH hWbot S F) := by
  classical
  refine ⟨blockTraceSupport_density hUcard hU hUB hWH hWbot hAssign, ?_, ?_⟩
  · intro K hK
    exact blockTraceAssignment_card_eq_of_mem_support
      hUcard hU hUB hWH hWbot hAssign hK
  · intro K hK L hL hKL
    rcases Finset.mem_image.1 hK with ⟨v, hv, hKv⟩
    rcases Finset.mem_image.1 hL with ⟨w, hw, hLw⟩
    have htraceAdj :
        traceAdjacent (blockVertexEquiv hUcard hU hUB hWH hWbot v)
          (blockVertexEquiv hUcard hU hUB hWH hWbot w) := by
      simpa [hKv, hLw] using hKL
    have hblockAdj : blockAdjacent v w := by
      apply (blockAdjacent_iff_traceAdjacent hU hWH hWbot).2
      exact htraceAdj
    rcases hAssign.2.2 v hv w hw hblockAdj with ⟨f, hf, g, hg, hfg⟩
    let hWle : W ≤ inst.varSpace U :=
      le_trans (le_sup_left : W ≤ W ⊔ (inst.sideCondition U).H) hWH.le
    let v' : BlockVertex inst ell k U :=
      blockLiftVertex hUcard hU hUB hWle hWbot K
    let w' : BlockVertex inst ell k U :=
      blockLiftVertex hUcard hU hUB hWle hWbot L
    have hleft : v' = v := by
      apply (blockVertexEquiv hUcard hU hUB hWH hWbot).injective
      calc
        (blockVertexEquiv hUcard hU hUB hWH hWbot) v' = K := by
          dsimp [v']
          exact (blockVertexEquiv hUcard hU hUB hWH hWbot).right_inv K
        _ = (blockVertexEquiv hUcard hU hUB hWH hWbot) v := hKv.symm
    have hright : w' = w := by
      apply (blockVertexEquiv hUcard hU hUB hWH hWbot).injective
      calc
        (blockVertexEquiv hUcard hU hUB hWH hWbot) w' = L := by
          dsimp [w']
          exact (blockVertexEquiv hUcard hU hUB hWH hWbot).right_inv L
        _ = (blockVertexEquiv hUcard hU hUB hWH hWbot) w := hLw.symm
    let f' : BlockColor inst ell k U v' := hleft.symm ▸ f
    let g' : BlockColor inst ell k U w' := hright.symm ▸ g
    have hfg' : blockAgrees f' g' := by
      change blockAgrees (hleft.symm ▸ f) (hright.symm ▸ g)
      exact (blockAgrees_cast_iff hleft hright f g).2 hfg
    have htraceV : blockTrace W v' =
        (K : Submodule F2 W) := by
      dsimp [v']
      exact blockTrace_blockLiftVertex hUcard hU hUB hWle hWbot _
    have htraceW : blockTrace W w' =
        (L : Submodule F2 W) := by
      dsimp [w']
      exact blockTrace_blockLiftVertex hUcard hU hUB hWle hWbot _
    have hv' : v' ∈ S := by
      rw [hleft]
      exact hv
    have hw' : w' ∈ S := by
      rw [hright]
      exact hw
    have hf' : f' ∈ F v' := by
      subst v
      exact hf
    have hg' : g' ∈ F w' := by
      subst w
      exact hg
    refine ⟨htraceV ▸ (blockColorEquiv hWH hWbot v' f'), ?_, ?_⟩
    · unfold blockTraceAssignment
      dsimp [v', htraceV]
      rw [ite_eq_left (by simpa [v'] using hv')]
      exact Finset.mem_image.2 ⟨f', hf', rfl⟩
    refine ⟨htraceW ▸ (blockColorEquiv hWH hWbot w' g'), ?_, ?_⟩
    · unfold blockTraceAssignment
      dsimp [w', htraceW]
      rw [ite_eq_left (by simpa [w'] using hw')]
      exact Finset.mem_image.2 ⟨g', hg', rfl⟩
    have htracefg :
        blockTraceAgrees (W := W) (v := v') (w := w')
          (blockColorTrace (W := W) v' f')
          (blockColorTrace (W := W) w' g') :=
      (blockAgrees_iff_blockTraceAgrees hWH hWbot f' g').1 hfg'
    have htracefg' :
        agreesOnInf
          (htraceV ▸ (blockColorEquiv hWH hWbot v' f'))
          (htraceW ▸ (blockColorEquiv hWH hWbot w' g')) := by
      apply (agreesOnInf_cast_iff htraceV htraceW
        (blockColorEquiv hWH hWbot v' f')
        (blockColorEquiv hWH hWbot w' g')).2
      simpa [blockTraceAgrees, blockColorEquiv] using htracefg
    exact htracefg'

/-- The block vertices whose span contains the advice span `Q`. -/
def blockZoom
    {inst : ThreeLin ι E} {ell q : ℕ} (U : Finset E)
    (Q : GrVertex q (Space ι)) : Finset (BlockVertex inst ell k U) := by
  classical
  exact Finset.univ.filter fun v => (Q : Submodule F2 (Space ι)) ≤ v.1

omit [Module.Finite F2 (Space ι)] [DecidableEq E]
  [Fintype E] in
/-- The block zoom of a `q`-space `Q` depends only on `Q ⊔ H_U`. -/
theorem blockZoom_eq_of_sup_side
    {inst : ThreeLin ι E} {ell q : ℕ} {U : Finset E}
    {Q Q' : GrVertex q (Space ι)}
    (hQQ' : (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H =
      (Q' : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H) :
    blockZoom (inst := inst) (ell := ell) (k := k) U Q =
      blockZoom (inst := inst) (ell := ell) (k := k) U Q' := by
  classical
  ext v
  simp only [blockZoom, Finset.mem_filter, Finset.mem_univ, true_and]
  have hH : (inst.sideCondition U).H ≤ v.1 := blockVertex_side_le v
  constructor
  · intro hQ
    apply le_trans le_sup_left
    rw [← hQQ']
    exact sup_le hQ hH
  · intro hQ'
    apply le_trans le_sup_left
    rw [hQQ']
    exact sup_le hQ' hH

omit [DecidableEq E] [Fintype E] in
/-- The block zoom of a transverse `q`-space is the image of the ordinary zoom of its trace under
the complement-trace bijection. -/
theorem blockZoom_eq_image_traceZoom
    {inst : ThreeLin ι E} {ell q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (K : GrVertex q W) :
    blockZoom (k := k) U (blockAmbientVertex K) =
      (Grassmann.zoom ell (K : Submodule F2 W) (⊤ : Submodule F2 W)).image
        (blockVertexEquiv hUcard hU hUB hWH hWbot).symm := by
  classical
  let e : BlockVertex inst ell k U ≃ GrVertex ell W :=
    blockVertexEquiv hUcard hU hUB hWH hWbot
  ext v
  constructor
  · intro hv
    have hcontain :
        (blockAmbientVertex K : Submodule F2 (Space ι)) ≤ v.1 := by
      exact (Finset.mem_filter.1 hv).2
    have htrace : (K : Submodule F2 W) ≤ blockTrace W v :=
      (blockAmbientVertex_le_iff_trace_le K v).1 hcontain
    have hev : e v ∈ Grassmann.zoom ell (K : Submodule F2 W) (⊤ : Submodule F2 W) := by
      rw [Grassmann.mem_zoom_top]
      exact htrace
    exact Finset.mem_image.2 ⟨e v, hev, e.left_inv v⟩
  · intro hv
    rcases Finset.mem_image.1 hv with ⟨K', hK', hvK'⟩
    have hKle : (K : Submodule F2 W) ≤ (K' : Submodule F2 W) :=
      (Grassmann.mem_zoom_top.1 hK')
    let v' : BlockVertex inst ell k U := e.symm K'
    have htrace : blockTrace W v' = (K' : Submodule F2 W) := by
      exact congrArg Subtype.val (e.right_inv K')
    have hcontain :
        (blockAmbientVertex K : Submodule F2 (Space ι)) ≤ v'.1 := by
      apply (blockAmbientVertex_le_iff_trace_le K v').2
      rw [htrace]
      exact hKle
    have hv' : v' = v := by
      exact hvK'
    rw [← hv']
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hcontain⟩

/-- The conditional agreement of a global linear function `g` with a block list assignment `F` at
the `q`-space `Q`: the fraction of blocks containing `Q` whose list contains a color agreeing with
`g`. The existential form names the list entry and does not require a proof that `g` respects
the side condition. -/
def blockConditionalAgreement
    {inst : ThreeLin ι E} {ell q : ℕ} (U : Finset E)
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v))
    (Q : GrVertex q (Space ι)) (g : Space ι →ₗ[F2] F2) : ℝ := by
  classical
  exact Probability.avgOn (blockZoom U Q) (fun v =>
    if ∃ f ∈ F v, f.1 = globalRes g v.1 then (1 : ℝ) else 0)

omit [DecidableEq E] [Fintype E]
  [Module.Finite F2 (Space ι)] in
/-- Adding entries to a block list can only increase its conditional agreement. -/
theorem blockConditionalAgreement_mono
    {inst : ThreeLin ι E} {ell q : ℕ} {U : Finset E}
    (F F' : ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hF : ∀ v, F v ⊆ F' v)
    (Q : GrVertex q (Space ι)) (G : Space ι →ₗ[F2] F2) :
    blockConditionalAgreement U F Q G ≤
      blockConditionalAgreement U F' Q G := by
  unfold blockConditionalAgreement
  apply KMS.avgOn_le_avgOn _
  intro v hv
  by_cases h : ∃ f ∈ F v, f.1 = globalRes G v.1
  · have h' : ∃ f ∈ F' v, f.1 = globalRes G v.1 := by
      rcases h with ⟨f, hf, hfg⟩
      exact ⟨f, hF v hf, hfg⟩
    simp [h, h']
  · simp [h]
    split <;> norm_num

/-! ## Lucky global answers -/

/-- A global linear function respects the side condition of the equations in `U`. -/
def blockGlobalRespects
    {inst : ThreeLin ι E} (U : Finset E)
    (g : Space ι →ₗ[F2] F2) : Prop :=
  (inst.sideCondition U).Respects
    (le_top : (inst.sideCondition U).H ≤ (⊤ : Submodule F2 (Space ι)))
    (globalRes g (⊤ : Submodule F2 (Space ι)))

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- A linear function on the fixed complement extends to a global linear function that respects
the side condition of `U`. -/
theorem exists_blockGlobalExtension
    {inst : ThreeLin ι E} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (g : LocalFun W) :
    ∃ G : Space ι →ₗ[F2] F2,
      blockGlobalRespects (inst := inst) U G ∧ globalRes G W = g := by
  let sc := inst.sideCondition U
  let fWH : LocalFun (W ⊔ sc.H) := extend hWbot g sc.h
  let eWH := LinearEquiv.ofEq (inst.varSpace U) (W ⊔ sc.H) hWH.symm
  let fVar : LocalFun (inst.varSpace U) := fWH.comp eWH.toLinearMap
  obtain ⟨G, hG⟩ := fVar.exists_extend
  have hHleVar : sc.H ≤ inst.varSpace U := by
    change inst.eqSpace U ≤ inst.varSpace U
    exact inst.eqSpace_le_varSpace U
  have hWleVar : W ≤ inst.varSpace U :=
    le_trans (le_sup_left : W ≤ W ⊔ sc.H) hWH.le
  have hGVar : globalRes G (inst.varSpace U) = fVar := by
    simpa [globalRes] using hG
  have hVarH : resLE hHleVar fVar = sc.h := by
    ext x
    change fWH (eWH ⟨(x : Space ι), hHleVar x.2⟩) = sc.h x
    have hx :
        eWH ⟨(x : Space ι), hHleVar x.2⟩ =
          (⟨(x : Space ι), (le_sup_right : sc.H ≤ W ⊔ sc.H) x.2⟩ :
            ↥(W ⊔ sc.H)) := by
      apply Subtype.ext
      exact LinearEquiv.coe_ofEq_apply hWH.symm _
    rw [hx]
    exact congrArg (fun h => h x) (extend_restrict_right hWbot g sc.h)
  have hres : blockGlobalRespects (inst := inst) U G := by
    unfold blockGlobalRespects
    calc
      resLE (le_top : sc.H ≤ (⊤ : Submodule F2 (Space ι)))
          (globalRes G (⊤ : Submodule F2 (Space ι))) =
          resLE hHleVar
            (resLE (le_top : inst.varSpace U ≤ (⊤ : Submodule F2 (Space ι)))
              (globalRes G (⊤ : Submodule F2 (Space ι)))) := by
        rw [resLE_trans]
      _ = resLE hHleVar (globalRes G (inst.varSpace U)) := by
        rw [resLE_globalRes]
      _ = resLE hHleVar fVar := by rw [hGVar]
      _ = sc.h := hVarH
  have hWres : globalRes G W = g := by
    calc
      globalRes G W = resLE hWleVar (globalRes G (inst.varSpace U)) := by
        rw [resLE_globalRes]
      _ = resLE hWleVar fVar := by rw [hGVar]
      _ = resLE (le_sup_left : W ≤ W ⊔ sc.H) fWH := by
        ext x
        change fWH (eWH ⟨(x : Space ι), hWleVar x.2⟩) =
          fWH ⟨(x : Space ι), (le_sup_left : W ≤ W ⊔ sc.H) x.2⟩
        have hx :
            eWH ⟨(x : Space ι), hWleVar x.2⟩ =
              (⟨(x : Space ι), (le_sup_left : W ≤ W ⊔ sc.H) x.2⟩ :
                ↥(W ⊔ sc.H)) := by
          apply Subtype.ext
          exact LinearEquiv.coe_ofEq_apply hWH.symm _
        rw [hx]
      _ = g := extend_restrict_left hWbot g sc.h
  exact ⟨G, hres, hWres⟩

omit [DecidableEq E] [Fintype E] [Module.Finite F2 (Space ι)] in
/-- Block conditional agreement equals ordinary conditional list agreement after tracing the list
assignment to the fixed complement. -/
theorem blockConditionalAgreement_eq_conditionalListAgreement
    {inst : ThreeLin ι E} {ell q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v))
    (K : GrVertex q W) (G : Space ι →ₗ[F2] F2) (gW : LocalFun W)
    (hGside : blockGlobalRespects (inst := inst) U G)
    (hG : globalRes G W = gW) :
    blockConditionalAgreement U F (blockAmbientVertex K) G =
      conditionalListAgreement
        (blockTraceAssignment hUcard hU hUB hWH hWbot Finset.univ F) K gW := by
  classical
  let e : BlockVertex inst ell k U ≃ GrVertex ell W :=
    blockVertexEquiv hUcard hU hUB hWH hWbot
  have hmem (v : BlockVertex inst ell k U) :
      v ∈ blockZoom U (blockAmbientVertex K) ↔
        e v ∈ Grassmann.zoom ell (K : Submodule F2 W) (⊤ : Submodule F2 W) := by
    rw [blockZoom_eq_image_traceZoom hUcard hU hUB hWH hWbot K]
    constructor
    · intro hv
      rcases Finset.mem_image.1 hv with ⟨L, hL, hLv⟩
      have hLv' : e v = L := by
        rw [← hLv]
        exact e.apply_symm_apply L
      simpa [hLv'] using hL
    · intro hv
      exact Finset.mem_image.2 ⟨e v, hv, e.left_inv v⟩
  let eZoom :
      {v // v ∈ blockZoom U (blockAmbientVertex K)} ≃
        {L // L ∈ Grassmann.zoom ell (K : Submodule F2 W) (⊤ : Submodule F2 W)} :=
    { toFun := fun v => ⟨e v, (hmem v).1 v.2⟩
      invFun := fun L =>
        ⟨e.symm L, (hmem (e.symm L)).2 (by simpa using L.2)⟩
      left_inv := by
        intro v
        apply Subtype.ext
        exact e.left_inv v
      right_inv := by
        intro L
        apply Subtype.ext
        exact e.right_inv L }
  unfold blockConditionalAgreement conditionalListAgreement
  apply DKKMS.avgOn_eq_avgOn_of_equiv eZoom
  intro v
  change (if ∃ f ∈ F v.1, f.1 = globalRes G v.1 then (1 : ℝ) else 0) =
    (if globalRes gW (e v.1 : Submodule F2 W) ∈
        blockTraceAssignment hUcard hU hUB hWH hWbot Finset.univ F (e v.1) then (1 : ℝ) else 0)
  let hWle : W ≤ inst.varSpace U :=
    le_trans (le_sup_left : W ≤ W ⊔ (inst.sideCondition U).H) hWH.le
  let v' : BlockVertex inst ell k U := blockLiftVertex hUcard hU hUB hWle hWbot (e v.1)
  let htrace' : blockTrace W v' = (e v.1 : Submodule F2 W) :=
    blockTrace_blockLiftVertex hUcard hU hUB hWle hWbot (e v.1)
  have htraceSub : Submodule.comap W.subtype (v'.1 ⊓ W) =
      (e v.1 : Submodule F2 W) := htrace'
  have hv' : v' = v.1 := by
    exact e.left_inv v.1
  have hassignment :
      blockTraceAssignment hUcard hU hUB hWH hWbot Finset.univ F (e v.1) =
        (F v').image (fun f => htrace' ▸ (blockColorEquiv hWH hWbot v' f)) := by
    simp [blockTraceAssignment, v']
  rw [hassignment]
  have hGside_v' :
      (inst.sideCondition U).Respects (blockVertex_side_le v')
        (globalRes G v'.1) := by
    change resLE (blockVertex_side_le v') (globalRes G v'.1) =
      (inst.sideCondition U).h
    calc
      resLE (blockVertex_side_le v') (globalRes G v'.1) =
          globalRes G (inst.sideCondition U).H := by
        rw [resLE_globalRes]
      _ = resLE (le_top : (inst.sideCondition U).H ≤
          (⊤ : Submodule F2 (Space ι)))
          (globalRes G (⊤ : Submodule F2 (Space ι))) := by
        rw [resLE_globalRes]
      _ = (inst.sideCondition U).h := by
        change resLE (le_top : (inst.sideCondition U).H ≤
          (⊤ : Submodule F2 (Space ι)))
          (globalRes G (⊤ : Submodule F2 (Space ι))) =
          (inst.sideCondition U).h at hGside
        exact hGside
  let gBlock' : BlockColor inst ell k U v' :=
    ⟨globalRes G v'.1, hGside_v'⟩
  have htraceGlobal :
      htrace' ▸ blockColorTrace (W := W) v' gBlock' =
        globalRes gW (e v.1) := by
    ext x
    have hcast_apply {A B : Submodule F2 W} (h : A = B)
        (f : LocalFun A) (y : B) :
        (h ▸ f) y = f (h.symm ▸ y) := by
      cases h
      rfl
    have hxcast :
        (htrace' ▸ blockColorTrace (W := W) v' gBlock') x =
          blockColorTrace (W := W) v' gBlock' (htrace'.symm ▸ x) :=
      hcast_apply htrace' (blockColorTrace (W := W) v' gBlock') x
    rw [hxcast]
    simp [blockColorTrace, gBlock', resLE, globalRes]
    rw [← hG]
    simp [blockTraceToInf]
    change G (↑(blockTraceToInf W v' (htrace'.symm ▸ x))) = G (x : Space ι)
    have hcoe_apply {A B : Submodule F2 W} (h : A = B) (y : B) :
        ((h.symm ▸ y : A) : W) = (y : W) := by
      cases h
      rfl
    have hx :
        (blockTraceToInf W v' (htrace'.symm ▸ x) : Space ι) = (x : Space ι) := by
      change
        ((Submodule.comapSubtypeEquivOfLe
          (inf_le_right : v'.1 ⊓ W ≤ W) (htraceSub.symm ▸ x) :
            ↥(v'.1 ⊓ W)) : Space ι) = (x : Space ι)
      rw [Submodule.comapSubtypeEquivOfLe_apply_coe]
      exact congrArg (fun y : W => (y : Space ι)) (hcoe_apply htrace' x)
    rw [hx]
  have hcast_inj {A B : Submodule F2 W} (h : A = B) :
      Function.Injective (fun f : LocalFun A => h ▸ f) := by
    intro f₁ f₂ hf
    cases h
    exact hf
  have hphi_inj :
      Function.Injective
        (fun f : BlockColor inst ell k U v' =>
          htrace' ▸ (blockColorEquiv hWH hWbot v' f)) := by
    intro f₁ f₂ hf
    apply (blockColorEquiv hWH hWbot v').injective
    exact hcast_inj htrace' hf
  have himage :
      globalRes gW (e v.1) ∈
          (F v').image (fun f : BlockColor inst ell k U v' =>
            htrace' ▸ (blockColorEquiv hWH hWbot v' f)) ↔
        gBlock' ∈ F v' := by
    constructor
    · intro h
      rcases Finset.mem_image.1 h with ⟨f', hf', hvalue⟩
      have hfeq : f' = gBlock' :=
        hphi_inj (hvalue.trans htraceGlobal.symm)
      simpa [hfeq] using hf'
    · intro hg
      exact Finset.mem_image.2 ⟨gBlock', hg, htraceGlobal⟩
  have mem_color_cast_iff
      {a b : BlockVertex inst ell k U} (h : a = b)
      (f : BlockColor inst ell k U a) :
      (h ▸ f) ∈ F b ↔ f ∈ F a := by
    cases h
    rfl
  have color_cast_global
      {a b : BlockVertex inst ell k U} (h : a = b)
      (f : BlockColor inst ell k U a)
      (hf : f.1 = globalRes G a) :
      (h ▸ f).1 = globalRes G b := by
    cases h
    exact hf
  have hsource :
      (∃ f ∈ F v.1, f.1 = globalRes G v.1) ↔
        gBlock' ∈ F v' := by
    constructor
    · rintro ⟨f, hf, hfg⟩
      let f' : BlockColor inst ell k U v' := hv'.symm ▸ f
      have hf' : f' ∈ F v' := by
        change (hv'.symm ▸ f) ∈ F v'
        exact (mem_color_cast_iff hv'.symm f).2 hf
      have hfeq : f' = gBlock' := by
        apply Subtype.ext
        change (hv'.symm ▸ f).1 = globalRes G v'.1
        exact color_cast_global hv'.symm f hfg
      simpa [hfeq] using hf'
    · intro hg
      let f : BlockColor inst ell k U v.1 := hv' ▸ gBlock'
      refine ⟨f, ?_, ?_⟩
      · change (hv' ▸ gBlock') ∈ F v.1
        exact (mem_color_cast_iff hv' gBlock').2 hg
      · change (hv' ▸ gBlock').1 = globalRes G v.1
        apply color_cast_global hv' gBlock'
        rfl
  have hevent :
      (∃ f ∈ F v.1, f.1 = globalRes G v.1) ↔
        globalRes gW (e v.1) ∈
          (F v').image (fun f : BlockColor inst ell k U v' =>
            htrace' ▸ (blockColorEquiv hWH hWbot v' f)) :=
    hsource.trans himage.symm
  by_cases hs : ∃ f ∈ F v.1, f.1 = globalRes G v.1
  · have ht := hevent.1 hs
    simp [hs, ht]
  · have ht : ¬ globalRes gW (e v.1) ∈
        (F v').image (fun f : BlockColor inst ell k U v' =>
          htrace' ▸ (blockColorEquiv hWH hWbot v' f)) := by
      intro ht
      exact hs (hevent.2 ht)
    simp [hs, ht]

omit [DecidableEq E] [Fintype E]
  [Module.Finite F2 (Space ι)] in
/-- The complement-trace identity specialized to a partial block assignment. -/
theorem blockConditionalAgreement_eq_conditionalListAgreement_of_support
    {inst : ThreeLin ι E} {ell q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : Finset (BlockVertex inst ell k U))
    (F : ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (K : GrVertex q W) (G : Space ι →ₗ[F2] F2) (gW : LocalFun W)
    (hGside : blockGlobalRespects (inst := inst) U G)
    (hG : globalRes G W = gW) :
    blockConditionalAgreement U (blockSupportFilter S F)
        (blockAmbientVertex K) G =
      conditionalListAgreement
        (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW := by
  rw [blockTraceAssignment_eq_univ_supportFilter hUcard hU hUB hWH hWbot S F]
  exact blockConditionalAgreement_eq_conditionalListAgreement
    hUcard hU hUB hWH hWbot (blockSupportFilter S F) K G gW hGside hG

/-- The lucky event of KMS for a `q`-space `Q`: some global linear function respecting the side
condition has conditional list agreement at least `C` with `F` at `Q`. -/
def blockLucky
    {inst : ThreeLin ι E} {ell q : ℕ} (U : Finset E)
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι)) : Prop :=
  ∃ g : Space ι →ₗ[F2] F2,
    blockGlobalRespects (inst := inst) U g ∧ C ≤ blockConditionalAgreement U F Q g

omit [Module.Finite F2 (Space ι)] [DecidableEq E]
  [Fintype E] in
/-- The lucky event depends on the question `Q` only through `Q ⊔ H_U`. -/
theorem blockLucky_iff_of_sup_side
    {inst : ThreeLin ι E} {ell q : ℕ} {U : Finset E}
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v))
    (C : ℝ) {Q Q' : GrVertex q (Space ι)}
    (hQQ' : (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H =
      (Q' : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H) :
    blockLucky U F C Q ↔ blockLucky U F C Q' := by
  unfold blockLucky
  rw [show blockConditionalAgreement U F Q =
      blockConditionalAgreement U F Q' by
        unfold blockConditionalAgreement
        rw [blockZoom_eq_of_sup_side (k := k) hQQ']]

omit [DecidableEq E] [Fintype E] in
/-- The lucky event is unchanged when a transverse ambient question is
replaced by its trace in the fixed complement. -/
theorem blockLucky_iff_of_blockComplementVertex
    {inst : ThreeLin ι E} {ell q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι))
    (hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓ (inst.sideCondition U).H = ⊥) :
    blockLucky U F C Q ↔
      blockLucky U F C
        (blockAmbientVertex
          (blockComplementVertex hWH hWbot Q hQvar hQH)) := by
  let K : GrVertex q W := blockComplementVertex hWH hWbot Q hQvar hQH
  have hQHleVar :
      (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H ≤
        inst.varSpace U := by
    exact sup_le hQvar (inst.eqSpace_le_varSpace U)
  have hmap :
      (blockAmbientVertex K : Submodule F2 (Space ι)) =
        ((Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H) ⊓ W := by
    change
      (Submodule.comap W.subtype
        (((Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H) ⊓ W)).map
          W.subtype = _
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 inf_le_right
  have hsup :
      (((Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H) ⊓ W) ⊔
          (inst.sideCondition U).H =
        (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H := by
    apply DKKMS.sup_inf_eq_self
    · exact le_sup_right
    · calc
        (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H ≤
            inst.varSpace U := hQHleVar
        _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  apply blockLucky_iff_of_sup_side F C
  rw [hmap]
  exact hsup.symm

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- The complement trace preserves the sum of the question with the equation space.

This is the equality that transports the same global functional through the fixed-complement
reindexing; the equivalence of the lucky events alone could produce a different witness. -/
theorem blockComplementVertex_sup_side_eq
    {inst : ThreeLin ι E} {q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (Q : GrVertex q (Space ι))
    (hQvar : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓
      (inst.sideCondition U).H = ⊥) :
    (blockAmbientVertex
      (blockComplementVertex hWH hWbot Q hQvar hQH) :
        Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H =
      (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H := by
  let K : GrVertex q W := blockComplementVertex hWH hWbot Q hQvar hQH
  have hQHleVar :
      (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H ≤
        inst.varSpace U := by
    exact sup_le hQvar (inst.eqSpace_le_varSpace U)
  have hmap :
      (blockAmbientVertex K : Submodule F2 (Space ι)) =
        ((Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H) ⊓ W := by
    change
      (Submodule.comap W.subtype
        (((Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H) ⊓ W)).map
          W.subtype = _
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 inf_le_right
  have hsup :
      (((Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H) ⊓ W) ⊔
          (inst.sideCondition U).H =
        (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H := by
    apply DKKMS.sup_inf_eq_self
    · exact le_sup_right
    · calc
        (Q : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H ≤
            inst.varSpace U := hQHleVar
        _ = W ⊔ (inst.sideCondition U).H := hWH.symm
  rw [hmap]
  exact hsup

open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
/-- The lucky-event average over all `q`-spaces of the variable space is at least the average over
the fixed complement minus the nontransverse mass. -/
theorem blockLucky_avgOn_fullWindow_ge
    {inst : ThreeLin ι E} {U : Finset E} {ell k q : ℕ}
    (hU : U ∈ legitTuples inst k) (hq : q ≤ k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (hK : Nonempty (GrVertex q W))
    (F : ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v)) (C : ℝ) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
        (fun Q => if blockLucky U F C Q then (1 : ℝ) else 0) ≥
      Probability.avg (fun K : GrVertex q W =>
        if blockLucky U F C (blockAmbientVertex K) then (1 : ℝ) else 0) -
        (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) := by
  classical
  let S : Submodule F2 (Space ι) := inst.varSpace U
  let H : Submodule F2 (Space ι) := (inst.sideCondition U).H
  let W' : Submodule F2 S := Submodule.comap S.subtype W
  let H' : Submodule F2 S := Submodule.comap S.subtype H
  let p : GrVertex q S → Prop := fun K =>
    (K : Submodule F2 S) ⊓ H' = ⊥
  have hWle : W ≤ S := by
    calc
      W ≤ W ⊔ H := le_sup_left
      _ = S := hWH
  let eW : (W' : Type _) ≃ₗ[F2] (W : Type _) :=
    Submodule.comapSubtypeEquivOfLe hWle
  let eVertex : GrVertex q W' ≃ GrVertex q W :=
    Grassmann.grVertexCongr eW q
  let hcompl : IsCompl W' H' :=
    block_complement_comap_isCompl hWH hWbot
  have htransNonempty : Nonempty {K : GrVertex q S // p K} := by
    rcases hK with ⟨K⟩
    let K' : GrVertex q W' := eVertex.symm K
    let Q0 : GrVertex q S :=
      TransverseFibers.graphVertex W' H' hcompl K' 0
    have hQ0 : (Q0 : Submodule F2 S) ⊓ H' = ⊥ := by
      change LinearMap.range
        (TransverseFibers.graphLift W' H' hcompl
          (K' : Submodule F2 W') 0) ⊓ H' = ⊥
      exact TransverseFibers.graphLift_transverse W' H' hcompl
        (K' : Submodule F2 W') 0
    exact ⟨⟨Q0, hQ0⟩⟩
  have hHle : H ≤ S := by
    change inst.eqSpace U ≤ inst.varSpace U
    exact inst.eqSpace_le_varSpace U
  have hHmap : H'.map S.subtype = H := by
    dsimp [H']
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 hHle
  have htransiff (K : GrVertex q S) :
      p K ↔ ((windowGrEquivZoom (ell := q) S K).1 :
        Submodule F2 (Space ι)) ⊓ H = ⊥ := by
    constructor
    · intro hK'
      change ((windowPush S K).1 : Submodule F2 (Space ι)) ⊓ H = ⊥
      exact windowPush_transverse_inf_side_eq_bot ⟨K, hK'⟩
    · intro hQ
      have hQ' :
          ((windowPush S K).1 : Submodule F2 (Space ι)) ⊓ H = ⊥ := by
        change ((windowGrEquivZoom (ell := q) S K).1 :
          Submodule F2 (Space ι)) ⊓ H = ⊥
        exact hQ
      have hmap :
          Submodule.map S.subtype ((K : Submodule F2 S) ⊓ H') =
            ((windowPush S K).1 : Submodule F2 (Space ι)) ⊓ H := by
        rw [Submodule.map_inf S.subtype S.injective_subtype, hHmap]
        rfl
      have hmapbot :
          Submodule.map S.subtype ((K : Submodule F2 S) ⊓ H') = ⊥ := by
        rw [hmap, hQ']
      calc
        (K : Submodule F2 S) ⊓ H' =
            Submodule.comap S.subtype
              (Submodule.map S.subtype ((K : Submodule F2 S) ⊓ H')) :=
          (Submodule.comap_map_eq_of_injective S.injective_subtype _).symm
        _ = Submodule.comap S.subtype ⊥ := by rw [hmapbot]
        _ = ⊥ := by ext x; simp
  let : Nonempty (GrVertex q S) := by
    rcases htransNonempty with ⟨K⟩
    exact ⟨K.1⟩
  let f : GrVertex q S → ℝ := fun K =>
    if blockLucky U F C (windowPush S K).1 then (1 : ℝ) else 0
  let φ : GrVertex q W → ℝ := fun K =>
    if blockLucky U F C (blockAmbientVertex K) then (1 : ℝ) else 0
  have htransEq :
      Probability.avg (fun Q : TransverseFibers.transverseSpace q H' => f Q.1) =
        Probability.avg φ := by
    calc
      Probability.avg (fun Q : TransverseFibers.transverseSpace q H' => f Q.1) =
          Probability.avg (fun Q : TransverseFibers.transverseSpace q H' =>
            φ (blockComplementVertex hWH hWbot
              (windowPush S Q.1).1
              (windowPush S Q.1).2.2
              (windowPush_transverse_inf_side_eq_bot Q))) := by
        apply congrArg Probability.avg
        funext Q
        have hQvar :
            ((windowPush S Q.1).1 : Submodule F2 (Space ι)) ≤
              inst.varSpace U := by
          change ((windowPush S Q.1).1 : Submodule F2 (Space ι)) ≤ S
          exact (windowPush S Q.1).2.2
        have hQH := windowPush_transverse_inf_side_eq_bot Q
        have hevent := blockLucky_iff_of_blockComplementVertex
          (hWH := hWH) (hWbot := hWbot) F C
          (windowPush S Q.1).1 hQvar hQH
        dsimp [f, φ]
        rw [hevent]
      _ = Probability.avg φ :=
        avg_blockComplementVertex_of_transverse_eq_avg hWH hWbot hK φ
  have hfullEq :
      Probability.avg (fun K : GrVertex q S => f K) =
        Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) S)
          (fun Q : GrVertex q (Space ι) =>
            if blockLucky U F C Q then (1 : ℝ) else 0) := by
    dsimp [f]
    exact avg_eq_avgOn_of_equiv (windowGrEquivZoom (ell := q) S)
      (fun Q : GrVertex q (Space ι) =>
        if blockLucky U F C Q then (1 : ℝ) else 0)
  have hbadIndicators :
      (fun K : GrVertex q S => if ¬ p K then (1 : ℝ) else 0) =
        (fun K : GrVertex q S =>
          if ((windowGrEquivZoom (ell := q) S K).1 :
              Submodule F2 (Space ι)) ⊓ H ≠ ⊥ then (1 : ℝ) else 0) := by
    funext K
    by_cases hK' : p K
    · have hQ :
          ((windowGrEquivZoom (ell := q) S K).1 :
              Submodule F2 (Space ι)) ⊓ H = ⊥ :=
        (htransiff K).mp hK'
      rw [ite_eq_right (fun hn => hn hK'), ite_eq_right (fun hn => hn hQ)]
    · have hQ :
          ((windowGrEquivZoom (ell := q) S K).1 :
              Submodule F2 (Space ι)) ⊓ H ≠ ⊥ := by
        intro hQ
        exact hK' ((htransiff K).mpr hQ)
      rw [ite_eq_left hK', ite_eq_left hQ]
  have hcardRatioEq :
      (Fintype.card {K : GrVertex q S // ¬ p K} : ℝ) /
          Fintype.card (GrVertex q S) =
        Probability.avg (fun K : GrVertex q S => if ¬ p K then (1 : ℝ) else 0) := by
    rw [Probability.avg_dite_indicator]
    simp [Fintype.card_subtype]
  have hbadAvgEq :
      (Fintype.card {K : GrVertex q S // ¬ p K} : ℝ) /
          Fintype.card (GrVertex q S) =
        Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) S)
          (fun Q : GrVertex q (Space ι) =>
            if (Q : Submodule F2 (Space ι)) ⊓ H ≠ ⊥ then (1 : ℝ) else 0) := by
    calc
      (Fintype.card {K : GrVertex q S // ¬ p K} : ℝ) /
          Fintype.card (GrVertex q S) =
          Probability.avg (fun K : GrVertex q S => if ¬ p K then (1 : ℝ) else 0) :=
        hcardRatioEq
      _ = Probability.avg (fun K : GrVertex q S =>
          if ((windowGrEquivZoom (ell := q) S K).1 :
              Submodule F2 (Space ι)) ⊓ H ≠ ⊥ then (1 : ℝ) else 0) := by
        exact congrArg Probability.avg hbadIndicators
      _ = Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) S)
          (fun Q : GrVertex q (Space ι) =>
            if (Q : Submodule F2 (Space ι)) ⊓ H ≠ ⊥ then (1 : ℝ) else 0) := by
        exact avg_eq_avgOn_of_equiv (windowGrEquivZoom (ell := q) S)
          (fun Q : GrVertex q (Space ι) =>
            if (Q : Submodule F2 (Space ι)) ⊓ H ≠ ⊥ then (1 : ℝ) else 0)
  have hbadDensity :
      (Fintype.card {K : GrVertex q S // ¬ p K} : ℝ) /
          Fintype.card (GrVertex q S) ≤
        (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) := by
    rw [hbadAvgEq]
    simpa [S, H] using (blockNontransverseMass_le hU hq)
  have hdiscard := avg_subtype_sub_complDensity_le p htransNonempty f
    (fun K => by
      dsimp [f]
      split <;> norm_num)
    (fun K => by
      dsimp [f]
      split <;> norm_num)
  have havgSubtype :
      Probability.avg (fun K : {K : GrVertex q S // p K} => f K.1) =
        Probability.avg (fun Q : TransverseFibers.transverseSpace q H' => f Q.1) := by
    exact avg_fintype_congr _ _ _
  have hdiscard' :
      Probability.avg (fun Q : TransverseFibers.transverseSpace q H' => f Q.1) -
          (Fintype.card {K : GrVertex q S // ¬ p K} : ℝ) /
            Fintype.card (GrVertex q S) ≤ Probability.avg f := by
    calc
      Probability.avg (fun Q : TransverseFibers.transverseSpace q H' => f Q.1) -
            (Fintype.card {K : GrVertex q S // ¬ p K} : ℝ) /
              Fintype.card (GrVertex q S) =
          Probability.avg (fun K : {K : GrVertex q S // p K} => f K.1) -
            (Fintype.card {K : GrVertex q S // ¬ p K} : ℝ) /
              Fintype.card (GrVertex q S) := by
        rw [havgSubtype]
      _ ≤ Probability.avg f := hdiscard
  have hfinal :
      Probability.avg φ - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
        Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) S)
          (fun Q : GrVertex q (Space ι) =>
            if blockLucky U F C Q then (1 : ℝ) else 0) := by
    calc
      Probability.avg φ - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
          Probability.avg (fun Q : TransverseFibers.transverseSpace q H' => f Q.1) -
            (Fintype.card {K : GrVertex q S // ¬ p K} : ℝ) /
              Fintype.card (GrVertex q S) := by
        rw [htransEq]
        linarith
      _ ≤ Probability.avg f := hdiscard'
      _ = Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) S)
          (fun Q : GrVertex q (Space ι) =>
            if blockLucky U F C Q then (1 : ℝ) else 0) := hfullEq
  simpa [φ, S] using hfinal

omit [DecidableEq E] [Fintype E] [Module.Finite F2 (Space ι)] in
/-- An ordinary conditional-list-agreement witness on the fixed complement pulls back to a lucky
global functional respecting the side condition. -/
theorem blockLucky_of_conditionalListAgreement
    {inst : ThreeLin ι E} {ell q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v))
    (K : GrVertex q W) (C : ℝ)
    (hQ : ∃ gW : LocalFun W,
      C ≤ conditionalListAgreement
        (blockTraceAssignment hUcard hU hUB hWH hWbot Finset.univ F) K gW) :
    blockLucky U F C (blockAmbientVertex K) := by
  rcases hQ with ⟨gW, hgW⟩
  obtain ⟨G, hGside, hG⟩ := exists_blockGlobalExtension hWH hWbot gW
  refine ⟨G, hGside, ?_⟩
  rw [blockConditionalAgreement_eq_conditionalListAgreement
    hUcard hU hUB hWH hWbot F K G gW hGside hG]
  exact hgW

omit [DecidableEq E] [Fintype E]
  [Module.Finite F2 (Space ι)] in
/-- A conditional-list-agreement witness for the assignment restricted to its support gives the
lucky event for the total list map `F`. -/
theorem blockLucky_of_supportConditionalListAgreement
    {inst : ThreeLin ι E} {ell q : ℕ} {U : Finset E}
    {W : Submodule F2 (Space ι)}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    (S : Finset (BlockVertex inst ell k U))
    (F : ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (K : GrVertex q W) (C : ℝ)
    (hQ : ∃ gW : LocalFun W,
      C ≤ conditionalListAgreement
        (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW) :
    blockLucky U F C (blockAmbientVertex K) := by
  let F' := blockSupportFilter S F
  have htrace := blockTraceAssignment_eq_univ_supportFilter
    hUcard hU hUB hWH hWbot S F
  have hQ' : ∃ gW : LocalFun W,
      C ≤ conditionalListAgreement
        (blockTraceAssignment hUcard hU hUB hWH hWbot Finset.univ F') K gW := by
    simpa [htrace, F'] using hQ
  obtain ⟨G, hGside, hC⟩ := blockLucky_of_conditionalListAgreement
    hUcard hU hUB hWH hWbot F' K C hQ'
  refine ⟨G, hGside, hC.trans ?_⟩
  apply blockConditionalAgreement_mono F' F
  intro v
  dsimp [F', blockSupportFilter]
  by_cases hv : v ∈ S <;> simp [hv]

open Boolean Grassmann
omit [DecidableEq E] [Fintype E] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The side-conditioned form of the Grassmann hypothesis, obtained by applying `GrassmannMain2` on
a fixed complement of the equation space (the KMS appendix argument). -/
theorem blockLucky_avg_ge_of_GrassmannMain2
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {U : Finset E}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    {j : ℕ} (hj : 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, ∃ C : ℝ, 0 < C ∧ C < 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell ≤ 1) ∧
      ∃ ell₀ : ℕ, ∀ ell ≥ ell₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (S : Finset (BlockVertex inst ell k U))
          (F : ∀ v : BlockVertex inst ell k U,
            Finset (BlockColor inst ell k U v)),
          IsSideBlockListAssignment U j δ S F →
          Module.finrank F2 W = n →
          α ell ≤ Probability.avg (fun K : GrVertex q W =>
            if blockLucky U F C (blockAmbientVertex K) then (1 : ℝ) else 0) := by
  classical
  rcases hMain2 j hj δ hδ with
    ⟨q, C, hC0, hC1, α, hα, ell₀, hell₀⟩
  refine ⟨q, C, hC0, hC1, α, hα, ell₀, ?_⟩
  intro ell hell
  obtain ⟨n₀, hn₀⟩ := hell₀ ell hell
  refine ⟨n₀, ?_⟩
  intro n hn S F hAssign hdim
  have hOrd := blockTraceAssignment_isGrassmannListAssignment
    hUcard hU hUB hWH hWbot hAssign
  have hmain := hn₀ n hn (↥W) hdim
    (blockTraceSupport hUcard hU hUB hWH hWbot S)
    (blockTraceAssignment hUcard hU hUB hWH hWbot S F) hOrd
  have hfun :
      ∀ K : GrVertex q W,
        @ite ℝ
            (∃ gW : LocalFun W,
              C ≤ conditionalListAgreement
                (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
            (Classical.propDecidable _) (1 : ℝ) 0 ≤
          @ite ℝ (blockLucky U F C (blockAmbientVertex K))
            (Classical.propDecidable _) (1 : ℝ) 0 := by
    intro K
    have hevent :
        (∃ gW : LocalFun W,
          C ≤ conditionalListAgreement
            (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW) →
          blockLucky U F C (blockAmbientVertex K) := by
      exact blockLucky_of_supportConditionalListAgreement
        hUcard hU hUB hWH hWbot S F K C
    by_cases hE : ∃ gW : LocalFun W,
        C ≤ conditionalListAgreement
          (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW
    · have hL := hevent hE
      simp [hE, hL]
    · by_cases hL : blockLucky U F C (blockAmbientVertex K) <;>
        simp [hE, hL]
  calc
    α ell ≤ Probability.avg (fun K : GrVertex q W =>
        @ite ℝ
          (∃ gW : LocalFun W,
            C ≤ conditionalListAgreement
              (blockTraceAssignment hUcard hU hUB hWH hWbot S F) K gW)
          (Classical.propDecidable _) (1 : ℝ) 0) := hmain
    _ ≤ Probability.avg (fun K : GrVertex q W =>
        @ite ℝ (blockLucky U F C (blockAmbientVertex K))
          (Classical.propDecidable _) (1 : ℝ) 0) :=
      Probability.avg_le_avg hfun


open Boolean Grassmann
omit [DecidableEq E] in
open Classical in
/-- Under `GrassmannMain2`, the lucky event has the KMS lower bound on the whole variable space of
`U`, up to the nontransverse mass. -/
theorem blockLucky_avgOn_fullWindow_ge_of_GrassmannMain2
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {U : Finset E} {k : ℕ}
    (hUtuple : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    {j : ℕ} (hj : 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, ∃ C : ℝ, 0 < C ∧ C < 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell ≤ 1) ∧
      ∃ ell₀ : ℕ, ∀ ell ≥ ell₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (S : Finset (BlockVertex inst ell k U))
          (F : ∀ v : BlockVertex inst ell k U,
            Finset (BlockColor inst ell k U v)),
          IsSideBlockListAssignment U j δ S F →
          Module.finrank F2 W = n →
          q ≤ k →
          q ≤ n →
          α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
            Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (inst.varSpace U))
              (fun Q => if blockLucky U F C Q then (1 : ℝ) else 0) := by
  classical
  have hUcard : U.card = k := card_of_mem_legitTuples hUtuple
  have hU : inst.Legit U := legit_of_mem_legitTuples hUtuple
  have hUB : inst.LegitB U := legitB_of_mem_legitTuples hUtuple
  rcases blockLucky_avg_ge_of_GrassmannMain2
      hMain2 hUcard hU hUB hWH hWbot hj hδ with
    ⟨q, C, hC0, hC1, α, hα, ell₀, hell₀⟩
  refine ⟨q, C, hC0, hC1, α, hα, ell₀, ?_⟩
  intro ell hell
  obtain ⟨n₀, hn₀⟩ := hell₀ ell hell
  refine ⟨n₀, ?_⟩
  intro n hn S F hAssign hdim hqk hqn
  have hfixed := hn₀ n hn S F hAssign hdim
  have hK : Nonempty (GrVertex q W) := by
    apply grVertex_nonempty
    rw [hdim]
    exact hqn
  have hfull := blockLucky_avgOn_fullWindow_ge
    hUtuple hqk hWH hWbot hK F C
  calc
    α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
        Probability.avg (fun K : GrVertex q W =>
          if blockLucky U F C (blockAmbientVertex K) then (1 : ℝ) else 0) -
          (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) := by
      exact sub_le_sub_right hfixed _
    _ ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
        (inst.varSpace U))
        (fun Q => if blockLucky U F C Q then (1 : ℝ) else 0) := hfull

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Every global linear functional is the standard pairing with a vector. This is how a
functional answer is given to the points-model verifier, whose answers are vectors. -/
theorem exists_blockAnswer_vector (g : Space ι →ₗ[F2] F2) :
    ∃ a : Space ι, dotFun a = g := by
  classical
  refine ⟨fun i => g (Pi.single i 1), LinearMap.ext fun v => ?_⟩
  rw [dotFun_apply]
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : F2) := by
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.smul_apply, Pi.single_apply, ite_eq_right (Ne.symm hij), smul_zero]
    · intro hcon
      exact absurd (Finset.mem_univ j) hcon
  calc
    ∑ i : ι, g (Pi.single i 1) * v i =
        ∑ i : ι, g (v i • Pi.single i (1 : F2)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = g (∑ i : ι, v i • Pi.single i (1 : F2)) := (map_sum g _ _).symm
    _ = g v := by rw [← hv]

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- A linear functional on the coordinate space of `V` is the pairing with a vector on the
received coordinates. -/
theorem exists_coordSpaceAnswer_vector
    {V : Finset ι} (g : LocalFun (coordSpace V)) :
    ∃ a : Space ι,
      globalRes (dotFun a) (coordSpace V) = g := by
  obtain ⟨G, hG⟩ := g.exists_extend
  obtain ⟨a, ha⟩ := exists_blockAnswer_vector G
  refine ⟨a, ?_⟩
  rw [ha]
  change G.comp (coordSpace V).subtype = g
  exact hG

omit [DecidableEq E] [Fintype E] [Module.Finite F2 (Space ι)] in
/-- The lucky functional is the pairing with some vector. -/
theorem exists_blockLucky_vector
    {inst : ThreeLin ι E} {ell q : ℕ} (U : Finset E)
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι)) (hQ : blockLucky U F C Q) :
    ∃ a : Space ι,
      blockGlobalRespects (inst := inst) U (dotFun a) ∧
        C ≤ blockConditionalAgreement U F Q (dotFun a) := by
  rcases hQ with ⟨g, hg, hC⟩
  obtain ⟨a, ha⟩ := exists_blockAnswer_vector g
  exact ⟨a, by simpa [ha] using And.intro hg hC⟩

/-- A vector whose pairing is a lucky global functional at `Q`, chosen by `Classical.choose`. -/
noncomputable def blockLuckyAnswer
    {inst : ThreeLin ι E} {ell q : ℕ} (U : Finset E)
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι)) (hQ : blockLucky U F C Q) : Space ι :=
  Classical.choose (exists_blockLucky_vector U F C Q hQ)

omit [DecidableEq E] [Fintype E] [Module.Finite F2 (Space ι)] in
/-- The defining property of `blockLuckyAnswer`. -/
theorem blockLuckyAnswer_spec
    {inst : ThreeLin ι E} {ell q : ℕ} (U : Finset E)
    (F : ∀ v : BlockVertex inst ell k U, Finset (BlockColor inst ell k U v))
    (C : ℝ) (Q : GrVertex q (Space ι)) (hQ : blockLucky U F C Q) :
    blockGlobalRespects (inst := inst) U
        (dotFun (blockLuckyAnswer U F C Q hQ)) ∧
      C ≤ blockConditionalAgreement U F Q
        (dotFun (blockLuckyAnswer U F C Q hQ)) :=
  Classical.choose_spec (exists_blockLucky_vector U F C Q hQ)

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- An answer respecting the side condition of a legitimate tuple satisfies every equation of the
tuple. -/
theorem satisfies_of_blockGlobalRespects
    {inst : ThreeLin ι E} {U : Finset E} (hU : inst.Legit U)
    {a : Space ι}
    (ha : blockGlobalRespects (inst := inst) U (dotFun a)) :
    ∀ e ∈ U, inst.Satisfies a e := by
  intro e he
  have hmem : inst.eqVec e ∈ inst.eqSpace U :=
    inst.eqVec_mem_eqSpace he
  have hresp := (SideCondition.respects_iff _ _ _).1 ha
  have hleft : dotFun a (inst.eqVec e) =
      (inst.eqFun U) ⟨inst.eqVec e, hmem⟩ := by
    change dotFun a (inst.eqVec e) =
      (inst.sideCondition U).h ⟨inst.eqVec e, hmem⟩
    exact hresp ⟨inst.eqVec e, hmem⟩
  rw [Satisfies, hleft]
  exact inst.eqFun_eqVec hU he

/-! ## Advice points and their ambient span -/

/-- An advice list as seen by the equation prover: `q` ambient `F₂`-vectors. -/
abbrev Advice (ι : Type*) (q : ℕ) : Type _ := Fin q → Space ι

/-- An advice list on the variable set `V`: `q` points of the coordinate space of `V`. -/
abbrev PointAdvice (ι : Type*) (q : ℕ) (V : Finset ι) : Type _ :=
  Fin q → coordSpace V

noncomputable instance pointAdviceFintype (q : ℕ) (V : Finset ι) :
    Fintype (PointAdvice ι q V) := by
  classical
  infer_instance

instance pointAdviceNonempty (q : ℕ) (V : Finset ι) :
    Nonempty (PointAdvice ι q V) :=
  ⟨fun _i => 0⟩

/-- Embed a list of points in the retained coordinate space into the ambient space. -/
def liftAdvice {q : ℕ} {V : Finset ι} (x : PointAdvice ι q V) : Advice ι q :=
  (coordSpace V).subtype ∘ x

/-- The all-zero advice list in the retained coordinate space. -/
def zeroPointAdvice (q : ℕ) (V : Finset ι) : PointAdvice ι q V :=
  fun _i => 0

/-- The all-zero advice list as seen in the ambient space. -/
def zeroAdvice (q : ℕ) : Advice ι q :=
  fun _i => 0

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
@[simp] theorem liftAdvice_zero (q : ℕ) (V : Finset ι) :
    liftAdvice (zeroPointAdvice q V) = zeroAdvice q := by
  rfl

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem liftAdvice_mem_coordSpace {q : ℕ} {V : Finset ι}
    (x : PointAdvice ι q V) (i : Fin q) : liftAdvice x i ∈ coordSpace V := by
  exact (x i).property

/-- The subspace spanned by the advice points. -/
def adviceSpan {q : ℕ} (x : Advice ι q) : Submodule F2 (Space ι) :=
  Submodule.span F2 (Set.range x)

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem adviceSpan_le_coordSpace {q : ℕ} {V : Finset ι}
    (x : PointAdvice ι q V) : adviceSpan (liftAdvice x) ≤ coordSpace V := by
  rw [adviceSpan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact liftAdvice_mem_coordSpace x i

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem liftAdvice_linearIndependent {q : ℕ} {V : Finset ι}
    (x : PointAdvice ι q V) (hx : LinearIndependent F2 x) :
    LinearIndependent F2 (liftAdvice x) := by
  have h := LinearIndependent.map' hx (coordSpace V).subtype
    (Submodule.ker_subtype (coordSpace V))
  exact h

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem adviceSpan_finrank_of_independent {q : ℕ} {V : Finset ι}
    (x : PointAdvice ι q V) (hx : LinearIndependent F2 x) :
    Module.finrank F2 (adviceSpan (liftAdvice x)) = q := by
  rw [adviceSpan, finrank_span_eq_card (liftAdvice_linearIndependent x hx),
    Fintype.card_fin]

omit [DecidableEq ι] [Fintype ι] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The span of a linearly independent advice list, as a `q`-dimensional Grassmann vertex. -/
def adviceVertex {q : ℕ} (x : Advice ι q) (hx : LinearIndependent F2 x) :
    GrVertex q (Space ι) :=
  ⟨adviceSpan x, by
    rw [adviceSpan, finrank_span_eq_card hx, Fintype.card_fin]⟩

omit [DecidableEq ι] [Fintype ι] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem adviceVertex_eq_windowPush {q : ℕ} {V : Finset ι}
    (x : PointAdvice ι q V) (hx : LinearIndependent F2 x) :
    adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx) =
      (windowPush (coordSpace V) (grVertexOfIndep hx)).1 := by
  apply GrVertex.ext
  change adviceSpan (liftAdvice x) =
    Submodule.map (coordSpace V).subtype (Submodule.span F2 (Set.range x))
  simpa [adviceSpan, spanTuple, liftAdvice, Function.comp_def] using
    (spanTuple_coe (L := coordSpace V) x)

/-! ## The point average -/

/-- The uniform average over lists of `q` points of the coordinate space `F₂^V`, that is, over `q`
independent uniform points. -/
def adviceAvg (q : ℕ) (V : Finset ι)
    (f : PointAdvice ι q V → ℝ) : ℝ :=
  by
    classical
    exact Probability.avg f

omit [DecidableEq ι] [Fintype ι] [Module.Finite F2 (Space ι)] in
theorem adviceAvg_const (q : ℕ) (V : Finset ι) (c : ℝ) :
    adviceAvg q V (fun _x => c) = c := by
  exact Probability.avg_const c

omit [DecidableEq ι] [Module.Finite F2 (Space ι)] in
theorem adviceAvg_zero_indicator (q : ℕ) (V : Finset ι) :
    adviceAvg q V (fun x =>
      if x = zeroPointAdvice q V then (1 : ℝ) else 0) =
      (1 : ℝ) / (Fintype.card (PointAdvice ι q V) : ℝ) := by
  classical
  simpa [adviceAvg, Finset.mem_singleton] using
    (Probability.avg_indicator_finset
      (s := ({zeroPointAdvice q V} : Finset (PointAdvice ι q V))))

/-! ## Independent advice and uniform spans -/

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] [Module.Finite F2 (Space ι)] in
open Classical in
theorem adviceAvg_independent_span
    {q : ℕ} {V : Finset ι} (hq : q ≤ V.card)
    (φ : GrVertex q (coordSpace V) → ℝ) :
    adviceAvg q V (fun x =>
      if hx : LinearIndependent F2 x then φ (grVertexOfIndep hx) else 0) =
      (1 - dependentTupleDensity q V.card) * Probability.avg φ := by
  have hdim : Module.finrank F2 (coordSpace V) = V.card :=
    finrank_coordSpace V
  have hgr :
      (∑ x : HVertex (Fin q) (coordSpace V), grPullback φ x) =
        ∑ x : {x : HVertex (Fin q) (coordSpace V) // IndepTuple x},
          φ (grVertexOfIndep x.2) := by
    calc
      (∑ x : HVertex (Fin q) (coordSpace V), grPullback φ x) =
          ∑ x ∈ (Finset.univ : Finset (HVertex (Fin q) (coordSpace V))).filter
            IndepTuple, grPullback φ x := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : IndepTuple x
            · simp [hx, grPullback_of_indep φ hx]
            · rw [ite_eq_right hx]
              exact grPullback_of_not_indep φ hx
      _ = ∑ x : {x : HVertex (Fin q) (coordSpace V) // IndepTuple x},
          grPullback φ x := by
            rw [← Finset.sum_subtype
              ((Finset.univ : Finset (HVertex (Fin q) (coordSpace V))).filter
                IndepTuple)
              (fun x => by simp) (grPullback φ)]
      _ = ∑ x : {x : HVertex (Fin q) (coordSpace V) // IndepTuple x},
          φ (grVertexOfIndep x.2) := by
            apply Finset.sum_congr rfl
            intro x _
            exact grPullback_of_indep φ x.2
  have hsum :
      (∑ x : PointAdvice ι q V,
        if hx : LinearIndependent F2 x then φ (grVertexOfIndep hx) else 0) =
        (orderedBasisCount q : ℝ) *
          ∑ B : GrVertex q (coordSpace V), φ B := by
    calc
      (∑ x : PointAdvice ι q V,
          if hx : LinearIndependent F2 x then φ (grVertexOfIndep hx) else 0) =
          ∑ x : HVertex (Fin q) (coordSpace V), grPullback φ x := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : LinearIndependent F2 x
            · rw [dite_eq_left hx, grPullback_of_indep φ hx]
            · rw [dite_eq_right hx, grPullback_of_not_indep φ hx]
      _ = ∑ x : {x : HVertex (Fin q) (coordSpace V) // IndepTuple x},
          φ (grVertexOfIndep x.2) := hgr
      _ = (orderedBasisCount q : ℝ) *
          ∑ B : GrVertex q (coordSpace V), φ B :=
        sum_independentSpan φ
  have hcardGood :
      (Fintype.card {x : PointAdvice ι q V // LinearIndependent F2 x} : ℝ) =
        (orderedBasisCount q : ℝ) *
          Fintype.card (GrVertex q (coordSpace V)) := by
    change (Fintype.card
      {x : HVertex (Fin q) (coordSpace V) // IndepTuple x} : ℝ) =
      (orderedBasisCount q : ℝ) *
        Fintype.card (GrVertex q (coordSpace V))
    have h := sum_independentSpan
      (W := coordSpace V) (t := q) (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hcardTotal :
      (Fintype.card (PointAdvice ι q V) : ℝ) =
        (Fintype.card {x : PointAdvice ι q V // LinearIndependent F2 x} : ℝ) +
          Fintype.card {x : PointAdvice ι q V // ¬LinearIndependent F2 x} := by
    have hle :
        Fintype.card {x : PointAdvice ι q V // LinearIndependent F2 x} ≤
          Fintype.card (PointAdvice ι q V) :=
      Fintype.card_subtype_le _
    have hnat :
        Fintype.card {x : PointAdvice ι q V // LinearIndependent F2 x} +
            Fintype.card {x : PointAdvice ι q V // ¬LinearIndependent F2 x} =
          Fintype.card (PointAdvice ι q V) := by
      rw [Fintype.card_subtype_compl]
      exact Nat.add_sub_of_le hle
    exact_mod_cast hnat.symm
  have hdep :
      (Fintype.card {x : PointAdvice ι q V // ¬LinearIndependent F2 x} : ℝ) /
          Fintype.card (PointAdvice ι q V) =
        dependentTupleDensity q (Module.finrank F2 (coordSpace V)) := by
    change
      (Fintype.card
          {x : HVertex (Fin q) (coordSpace V) // ¬IndepTuple x} : ℝ) /
          Fintype.card (HVertex (Fin q) (coordSpace V)) =
        dependentTupleDensity q (Module.finrank F2 (coordSpace V))
    exact dependentTupleCard_div_eq q
  have hcardA : (Fintype.card (PointAdvice ι q V) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (PointAdvice ι q V) ≠ 0)
  have hq' : q ≤ Module.finrank F2 (coordSpace V) := by
    rw [hdim]
    exact hq
  have hcardB : (Fintype.card (GrVertex q (coordSpace V)) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (grVertex_nonempty hq')).ne'
  calc
    adviceAvg q V (fun x =>
        if hx : LinearIndependent F2 x then φ (grVertexOfIndep hx) else 0) =
        ((orderedBasisCount q : ℝ) *
          ∑ B : GrVertex q (coordSpace V), φ B) /
          Fintype.card (PointAdvice ι q V) := by
      unfold adviceAvg Probability.avg
      rw [hsum]
    _ = (1 - dependentTupleDensity q (Module.finrank F2 (coordSpace V))) *
        ((∑ B : GrVertex q (coordSpace V), φ B) /
          Fintype.card (GrVertex q (coordSpace V))) := by
      rw [← hdep]
      field_simp [hcardA, hcardB]
      rw [hcardTotal, hcardGood]
      ring
    _ = (1 - dependentTupleDensity q V.card) * Probability.avg φ := by
      rw [hdim]
      unfold Probability.avg
      rfl

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] [Module.Finite F2 (Space ι)] in
open Classical in
theorem adviceAvg_independent_span_ambient
    {q : ℕ} {V : Finset ι} (hq : q ≤ V.card)
    (φ : GrVertex q (Space ι) → ℝ) :
    adviceAvg q V (fun x =>
      if hx : LinearIndependent F2 x then
        φ (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
      else 0) =
      (1 - dependentTupleDensity q V.card) *
        Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)) φ := by
  let φV : GrVertex q (coordSpace V) → ℝ :=
    fun K => φ (windowPush (coordSpace V) K).1
  have hspan := adviceAvg_independent_span hq φV
  have hleft :
      (fun x : PointAdvice ι q V =>
        if hx : LinearIndependent F2 x then
          φ (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
        else 0) =
      (fun x : PointAdvice ι q V =>
        if hx : LinearIndependent F2 x then φV (grVertexOfIndep hx) else 0) := by
    funext x
    by_cases hx : LinearIndependent F2 x
    · rw [dite_eq_left hx, dite_eq_left hx]
      dsimp [φV]
      rw [adviceVertex_eq_windowPush x hx]
    · rw [dite_eq_right hx, dite_eq_right hx]
  have havg : Probability.avg φV =
      Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)) φ := by
    dsimp [φV]
    exact avg_eq_avgOn_of_equiv
      (windowGrEquivZoom (ell := q) (coordSpace V)) φ
  rw [hleft, hspan, havg]

open Boolean Grassmann
omit [DecidableEq ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem avgOn_zoom_eq_wexp_uniformCoordDist
    {q : ℕ} {V : Finset ι} (φ : GrVertex q (Space ι) → ℝ) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)) φ =
      wexp (Finset.univ : Finset (GrVertex q (Space ι)))
        (uniformCoordDist q V) φ := by
  rw [avgOn_eq_sum_inv]
  unfold wexp uniformCoordDist
  simp only [ite_mul, zero_mul]
  have hsum :
      (∑ x ∈ zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V),
        ((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card : ℝ)⁻¹ * φ x) =
        ∑ x, if x ∈ zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V) then
          ((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card : ℝ)⁻¹ * φ x else 0 := by
    rw [← Finset.sum_filter]
    have hfilter :
        (Finset.univ : Finset (GrVertex q (Space ι))).filter
            (fun x => x ∈ zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)) =
          zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilter]
  rw [hsum]

open Boolean Grassmann
omit [DecidableEq E] [Fintype E] [Module.Finite F2 (Space ι)] in
open Classical in
theorem adviceAvg_independent_span_uniformCoordDist
    {q : ℕ} {V : Finset ι} (hq : q ≤ V.card)
    (φ : GrVertex q (Space ι) → ℝ) :
    adviceAvg q V (fun x =>
      if hx : LinearIndependent F2 x then
        φ (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
      else 0) =
      (1 - dependentTupleDensity q V.card) *
        wexp (Finset.univ : Finset (GrVertex q (Space ι)))
          (uniformCoordDist q V) φ := by
  rw [adviceAvg_independent_span_ambient hq φ]
  exact congrArg (fun x => (1 - dependentTupleDensity q V.card) * x)
    (avgOn_zoom_eq_wexp_uniformCoordDist φ)

/-! ## The KMS points-model game -/

/-- The retained variables of a restriction `p` of `U`: the union over `e ∈ U` of the kept
variables of `e`. -/
def pointVariables (inst : ThreeLin ι E) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) : Finset ι :=
  restrictVars inst U (toRestriction U p)

omit [Fintype ι] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- For a valid restriction, the span of a point list on the retained variables lies in the
variable space of `U`. -/
theorem adviceSpan_le_varSpace_of_valid {inst : ThreeLin ι E} {U : Finset E}
    {p : ∀ e ∈ U, Option ι}
    (hp : inst.ValidRestriction U (toRestriction U p))
    {q : ℕ} (x : PointAdvice ι q (pointVariables inst U p)) :
    adviceSpan (liftAdvice x) ≤ inst.varSpace U := by
  exact (adviceSpan_le_coordSpace x).trans (coordSpace_restrictVars_le hp)

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem adviceVertex_mem_zoom_of_valid {inst : ThreeLin ι E} {U : Finset E}
    {p : ∀ e ∈ U, Option ι} (hp : inst.ValidRestriction U (toRestriction U p))
    {q : ℕ} (x : PointAdvice ι q (pointVariables inst U p))
    (hx : LinearIndependent F2 (liftAdvice x)) :
    adviceVertex (liftAdvice x) hx ∈
      zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U) := by
  rw [mem_zoom]
  constructor
  · exact bot_le
  · exact adviceSpan_le_varSpace_of_valid hp x

open Grassmann Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
theorem restrictionWeightedAdviceAvg_independent_span_uniformCoordDist
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hq : q ≤ k)
    (φ : Finset E → Finset ι → GrVertex q (Space ι) → ℝ) :
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
      let V := pointVariables inst U p
      adviceAvg q V (fun x =>
        if hx : LinearIndependent F2 x then
          φ U V (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
        else 0)) =
      wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
        let V := pointVariables inst U p
        (1 - dependentTupleDensity q V.card) *
          wexp (Finset.univ : Finset (GrVertex q (Space ι)))
            (uniformCoordDist q V) (φ U V)) := by
  apply wexp_congr_of_ne_zero
  intro p _ hw
  have hvalid : inst.ValidRestriction U (toRestriction U p) :=
    validRestriction_of_restrictionWeight_ne_zero hw
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hVcard : k ≤ (pointVariables inst U p).card := by
    dsimp [pointVariables]
    simpa [hcard] using le_card_restrictVars hlegit hvalid
  dsimp
  apply adviceAvg_independent_span_uniformCoordDist
  exact hq.trans hVcard

open Grassmann
omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem wexp_coveringDist_eq_restrictionWeightedUniformCoordDist
    {inst : ThreeLin ι E} {β : ℝ} {q : ℕ} {U : Finset E}
    (φ : GrVertex q (Space ι) → ℝ) :
    wexp (Finset.univ : Finset (GrVertex q (Space ι)))
        (coveringDist inst β q U) φ =
      wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
        wexp (Finset.univ : Finset (GrVertex q (Space ι)))
          (uniformCoordDist q (pointVariables inst U p)) φ) := by
  have hL : ∀ L : GrVertex q (Space ι),
      coveringDist inst β q U L * φ L =
        ∑ p ∈ restrictionFinset inst U, restrictionWeight inst β U p *
          (uniformCoordDist q (pointVariables inst U p) L * φ L) := by
    intro L
    rw [coveringDist, wexp, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_assoc]
    rfl
  rw [wexp, Finset.sum_congr rfl (fun L _ => hL L), Finset.sum_comm, wexp]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [pointVariables]
  rw [← Finset.mul_sum]
  rfl

open Boolean Grassmann
open Classical in
/-- The probability, over the restriction and the point list, that the point list is linearly
independent and its span satisfies `P`. -/
def adviceEventExp (inst : ThreeLin ι E) (β : ℝ) (q : ℕ) (U : Finset E)
    (P : GrVertex q (Space ι) → Prop) : ℝ :=
  wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
    let V := pointVariables inst U p
    adviceAvg q V (fun x =>
      if hx : LinearIndependent F2 x then
        if P (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
        then 1 else 0
      else 0))

open Boolean Grassmann
omit [Fintype E] [Module.Finite F2 (Space ι)] in
open Classical in
theorem adviceEventExp_zero
    {inst : ThreeLin ι E} {β : ℝ} {U : Finset E}
    (h0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (P : GrVertex 0 (Space ι) → Prop) :
    adviceEventExp inst β 0 U P =
      if P (⟨⊥, by simp⟩ : GrVertex 0 (Space ι)) then (1 : ℝ) else 0 := by
  let Q0 : GrVertex 0 (Space ι) := ⟨⊥, by simp⟩
  have hQeq : ∀ Q : GrVertex 0 (Space ι), Q = Q0 := by
    intro Q
    apply Subtype.ext
    exact (Submodule.finrank_eq_zero.mp Q.2).trans
      (Submodule.finrank_eq_zero.mp Q0.2).symm
  have hweight : IsProbWeight (restrictionFinset inst U) (restrictionWeight inst β U) :=
    isProbWeight_restrictionWeight h0 hβ1 U
  have hinner : ∀ p : ∀ e ∈ U, Option ι,
      adviceAvg 0 (pointVariables inst U p) (fun x =>
        if hx : LinearIndependent F2 x then
          if P (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
          then 1 else 0
        else 0) =
      if P Q0 then (1 : ℝ) else 0 := by
    intro p
    have hfun :
        (fun x : PointAdvice ι 0 (pointVariables inst U p) =>
          if hx : LinearIndependent F2 x then
            if P (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
            then 1 else 0
          else 0) =
        (fun _x => if P Q0 then (1 : ℝ) else 0) := by
      funext x
      have hx : LinearIndependent F2 x := by simp
      rw [dite_eq_left hx]
      have hv : adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx) = Q0 :=
        hQeq _
      by_cases hP : P Q0
      · rw [hv, ite_eq_left hP]
      · rw [hv, ite_eq_right hP]
    rw [hfun, adviceAvg_const]
  unfold adviceEventExp
  rw [show (fun p =>
      let V := pointVariables inst U p
      adviceAvg 0 V (fun x =>
        if hx : LinearIndependent F2 x then
          if P (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
          then 1 else 0
        else 0)) =
      (fun _p => if P Q0 then (1 : ℝ) else 0) by
        funext p
        exact hinner p]
  exact hweight.wexp_const _

open Grassmann Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
theorem adviceEventExp_ge_of_uniform
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ} {U : Finset E}
    (h0 : 0 ≤ β) (hU : U ∈ legitTuples inst k)
    (hq1 : 1 ≤ q) (hqk : q ≤ k)
    (hβq : (2 : ℝ) ^ q * β ≤ 1 / 8)
    (P : GrVertex q (Space ι) → Prop) {a : ℝ}
    (ha : a ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
      (fun Q => if P Q then (1 : ℝ) else 0)) :
    a - 2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k
      ≤ adviceEventExp inst β q U P := by
  have hβ1 : β ≤ 1 := by
    have hpow : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    nlinarith [hβq]
  let s := restrictionFinset inst U
  let w := restrictionWeight inst β U
  let d : ℝ := (2 : ℝ) ^ q / 2 ^ k
  let A : (∀ e ∈ U, Option ι) → ℝ := fun p =>
    let V := pointVariables inst U p
    wexp (Finset.univ : Finset (GrVertex q (Space ι)))
      (uniformCoordDist q V) (fun Q => if P Q then (1 : ℝ) else 0)
  have hw : IsProbWeight s w := isProbWeight_restrictionWeight h0 hβ1 U
  have huni :
      wexp (Finset.univ : Finset (GrVertex q (Space ι)))
          (uniformVarDist inst q U) (fun Q => if P Q then (1 : ℝ) else 0) =
        Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
          (fun Q => if P Q then (1 : ℝ) else 0) := by
    rw [uniformVarDist_eq]
    rw [← avgOn_zoom_eq_wexp_uniformCoordDist]
    rw [inst.varSpace_eq_coordSpace]
  have hSD := statDist_coveringDist_le (inst := inst) (ell := q) (β := β)
    h0 hU hq1 hqk hβq
  have htrans := abs_wexp_sub_wexp_le
    (uniformVarDist inst q U) (coveringDist inst β q U)
    (fun Q => if P Q then (1 : ℝ) else 0) (M := 1)
    (fun Q => by split <;> norm_num)
  have hgap := (abs_le.1 htrans).2
  rw [huni] at hgap
  have hcover :
      a - 2 * (β * Real.sqrt k * 2 ^ (q + 4)) ≤
        wexp (Finset.univ : Finset (GrVertex q (Space ι)))
          (coveringDist inst β q U) (fun Q => if P Q then (1 : ℝ) else 0) := by
    have hgap' :
        Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
            (fun Q => if P Q then (1 : ℝ) else 0) -
          wexp (Finset.univ : Finset (GrVertex q (Space ι)))
            (coveringDist inst β q U) (fun Q => if P Q then (1 : ℝ) else 0)
          ≤ 2 * (β * Real.sqrt k * 2 ^ (q + 4)) := by
      nlinarith [hgap, hSD]
    linarith
  have hcover' : a - 2 * (β * Real.sqrt k * 2 ^ (q + 4)) ≤
      wexp s w A := by
    rw [wexp_coveringDist_eq_restrictionWeightedUniformCoordDist
      (inst := inst) (β := β) (q := q) (U := U)
      (fun Q => if P Q then (1 : ℝ) else 0)] at hcover
    simpa [s, w, A] using hcover
  have hpoint : ∀ p ∈ s, w p ≠ 0 →
      A p - d ≤
        (1 - dependentTupleDensity q (pointVariables inst U p).card) * A p := by
    intro p _ hwp
    have hvalid : inst.ValidRestriction U (toRestriction U p) :=
      validRestriction_of_restrictionWeight_ne_zero hwp
    have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
    have hcard : U.card = k := card_of_mem_legitTuples hU
    have hVcard : k ≤ (pointVariables inst U p).card := by
      dsimp [pointVariables]
      simpa [hcard] using le_card_restrictVars hlegit hvalid
    have hqV : q ≤ (pointVariables inst U p).card := hqk.trans hVcard
    have hgamma : dependentTupleDensity q (pointVariables inst U p).card ≤ d := by
      have hgamma' := dependentTupleDensity_le hqV
      have hpow : (2 : ℝ) ^ k ≤ 2 ^ (pointVariables inst U p).card := by
        exact pow_le_pow_right₀ (by norm_num) hVcard
      dsimp [d]
      calc
        dependentTupleDensity q (pointVariables inst U p).card ≤
            (2 : ℝ) ^ q / 2 ^ (pointVariables inst U p).card := hgamma'
        _ ≤ (2 : ℝ) ^ q / 2 ^ k := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hgamma0 :
        0 ≤ dependentTupleDensity q (pointVariables inst U p).card := by
      unfold dependentTupleDensity
      positivity
    have hcoord : IsProbWeight (Finset.univ : Finset (GrVertex q (Space ι)))
        (uniformCoordDist q (pointVariables inst U p)) := by
      constructor
      · intro Q _
        exact uniformCoordDist_nonneg q (pointVariables inst U p) Q
      · simpa using
          sum_uniformCoordDist
            (zoom_coordSpace_nonempty (m := q) hqV)
    have hA0 : 0 ≤ A p := by
      dsimp [A]
      exact hcoord.wexp_nonneg (fun Q _ => by split <;> norm_num)
    have hA1 : A p ≤ 1 := by
      dsimp [A]
      exact hcoord.wexp_le (fun Q _ => by split <;> norm_num)
    have hprod :
        dependentTupleDensity q (pointVariables inst U p).card * A p ≤ d := by
      calc
        dependentTupleDensity q (pointVariables inst U p).card * A p ≤
            dependentTupleDensity q (pointVariables inst U p).card * 1 :=
          mul_le_mul_of_nonneg_left hA1 hgamma0
        _ = dependentTupleDensity q (pointVariables inst U p).card := by ring
        _ ≤ d := hgamma
    nlinarith [hprod]
  have hmain :
      wexp s w (fun p => A p - d) ≤
        wexp s w (fun p =>
          (1 - dependentTupleDensity q (pointVariables inst U p).card) * A p) := by
    unfold wexp
    apply Finset.sum_le_sum
    intro p hp
    by_cases hwp : w p = 0
    · simp [hwp]
    · exact mul_le_mul_of_nonneg_left (hpoint p hp hwp)
        (restrictionWeight_nonneg h0 hβ1 U p)
  have hconst : wexp s w (fun p => A p - d) = wexp s w A - d := by
    unfold wexp
    change (∑ p ∈ s, w p * (A p - d)) =
      (∑ p ∈ s, w p * A p) - d
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw.total]
    ring
  have hdecomp :
      adviceEventExp inst β q U P =
        wexp s w (fun p =>
          (1 - dependentTupleDensity q (pointVariables inst U p).card) * A p) := by
    simpa [adviceEventExp, s, w, A] using
      (restrictionWeightedAdviceAvg_independent_span_uniformCoordDist
        (inst := inst) (β := β) (q := q) (k := k) (U := U) hU hqk
        (fun _U _V Q => if P Q then (1 : ℝ) else 0))
  calc
    a - 2 * (β * Real.sqrt k * 2 ^ (q + 4)) - d
        ≤ wexp s w A - d := sub_le_sub_right hcover' d
    _ = wexp s w (fun p => A p - d) := hconst.symm
    _ ≤ wexp s w (fun p =>
          (1 - dependentTupleDensity q (pointVariables inst U p).card) * A p) := hmain
    _ = adviceEventExp inst β q U P := hdecomp.symm

open Boolean Grassmann
omit [Module.Finite F2 (Space ι)] in
open Classical in
theorem adviceSmoothEventExp_ge
    {inst : ThreeLin ι E} {β : ℝ} {ell q k : ℕ} {U : Finset E}
    (h0 : 0 ≤ β) (hU : U ∈ legitTuples inst k)
    (hq1 : 1 ≤ q) (hqell : q ≤ ell - 1) (hell : 1 ≤ ell)
    (hellk : ell ≤ k) (hβell : (2 : ℝ) ^ ell * β ≤ 1 / 8) :
    (1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
          2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k
      ≤ adviceEventExp inst β q U (Smooth inst β ell k U) := by
  have hqk : q ≤ k := by omega
  have hqell' : q ≤ ell := by omega
  have hpow : (2 : ℝ) ^ q ≤ 2 ^ ell := by
    exact pow_le_pow_right₀ (by norm_num) hqell'
  have hβq : (2 : ℝ) ^ q * β ≤ 1 / 8 := by
    exact (mul_le_mul_of_nonneg_right hpow h0).trans hβell
  have huni0 : (1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
        (fun Q => if Smooth inst β ell k U Q then (1 : ℝ) else 0) := by
    let Qs := zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)
    have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
    have hcard : U.card = k := card_of_mem_legitTuples hU
    have hdim : q ≤ Module.finrank F2 (inst.varSpace U) := by
      rw [finrank_varSpace hlegit, hcard]
      omega
    have hQsne : Qs.Nonempty := zoom_nonempty bot_le (by simp) hdim
    have hcardpos : (0 : ℝ) < Qs.card := by
      exact_mod_cast Finset.card_pos.2 hQsne
    have hs := card_smooth_ge (inst := inst) (β := β) (ell := ell)
      h0 hU hqell hell hellk hβell
    change (1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Probability.avgOn Qs (fun Q => if Smooth inst β ell k U Q then (1 : ℝ) else 0)
    unfold Probability.avgOn
    rw [dite_eq_right (by exact_mod_cast hcardpos.ne')]
    apply (le_div_iff₀ hcardpos).2
    simpa [Qs, Finset.sum_ite_mem] using hs
  exact adviceEventExp_ge_of_uniform h0 hU hq1 hqk hβq
    (Smooth inst β ell k U) huni0

open Grassmann Boolean
omit [Fintype E] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The union bound for advice events: `adviceEventExp` of `P ∧ R` is at least the sum of the two
advice events minus `1`. The bound is taken over the point-list distribution itself, not over a
uniform span distribution. -/
theorem adviceEventExp_intersection_ge
    {inst : ThreeLin ι E} {β : ℝ} {q : ℕ} {U : Finset E}
    (h0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (P R : GrVertex q (Space ι) → Prop) :
    adviceEventExp inst β q U (fun Q => P Q ∧ R Q) ≥
      adviceEventExp inst β q U P + adviceEventExp inst β q U R - 1 := by
  let s := restrictionFinset inst U
  let w := restrictionWeight inst β U
  let f : (GrVertex q (Space ι) → Prop) →
      (∀ e ∈ U, Option ι) → ℝ := fun T p =>
    let V := pointVariables inst U p
    let φ : (GrVertex q (Space ι) → Prop) → PointAdvice ι q V → ℝ := fun S x =>
      if hx : LinearIndependent F2 x then
        if S (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
        then (1 : ℝ) else 0
      else 0
    adviceAvg q V (φ T)
  have hw : IsProbWeight s w := isProbWeight_restrictionWeight h0 hβ1 U
  have hinner : ∀ p ∈ s,
      f P p + f R p - 1 ≤ f (fun Q => P Q ∧ R Q) p := by
    intro p _
    let V := pointVariables inst U p
    let φ : (GrVertex q (Space ι) → Prop) → PointAdvice ι q V → ℝ := fun T x =>
      if hx : LinearIndependent F2 x then
        if T (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
        then (1 : ℝ) else 0
      else 0
    let φP := φ P
    let φR := φ R
    let φS := φ (fun Q => P Q ∧ R Q)
    have hpoint : ∀ x, φP x + φR x - 1 ≤ φS x := by
      intro x
      by_cases hx : LinearIndependent F2 x
      · by_cases hP :
            P (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
        · by_cases hR :
              R (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
          · simp [φP, φR, φS, φ, hx, hP, hR]
          · simp [φP, φR, φS, φ, hx, hP, hR]
        · by_cases hR :
              R (adviceVertex (liftAdvice x) (liftAdvice_linearIndependent x hx))
          · simp [φP, φR, φS, φ, hx, hP, hR]
          · simp [φP, φR, φS, φ, hx, hP, hR]
      · simp [φP, φR, φS, φ, hx]
    have havg' := Probability.avg_le_avg hpoint
    have hbase :
        adviceAvg q V (fun x => φP x + φR x - 1) ≤ adviceAvg q V φS := by
      simpa [adviceAvg] using havg'
    have hlinavg :
        adviceAvg q V (fun x => φP x + φR x - 1) =
          adviceAvg q V φP + adviceAvg q V φR - 1 := by
      change Probability.avg (fun x => φP x + φR x - 1) =
        Probability.avg φP + Probability.avg φR - 1
      rw [Probability.avg_sub, Probability.avg_add, Probability.avg_const]
    rw [hlinavg] at hbase
    simpa [f, φ, φP, φR, φS, V] using hbase
  have hmono :
      wexp s w (fun p => f P p + f R p - 1) ≤
        wexp s w (f (fun Q => P Q ∧ R Q)) := by
    refine hw.wexp_le_wexp ?_
    exact hinner
  have hlin :
      wexp s w (fun p => f P p + f R p - 1) =
        wexp s w (f P) + wexp s w (f R) - 1 := by
    unfold wexp
    simp_rw [mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_mul, hw.total]
    ring
  rw [hlin] at hmono
  simpa [adviceEventExp, s, w, f] using hmono

open Boolean Grassmann
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The KMS lucky/smooth estimate at the level of the advice span: if the event `P` has mass at
least `a` among the `q`-spaces of the variable space, then the advice span satisfies `P` and is
smooth with probability at least `a` minus the restriction and dependence losses displayed in
the statement. -/
theorem adviceLuckySmoothEventExp_ge
    {inst : ThreeLin ι E} {β : ℝ} {ell q k : ℕ} {U : Finset E}
    (h0 : 0 ≤ β) (hU : U ∈ legitTuples inst k)
    (hq1 : 1 ≤ q) (hqell : q ≤ ell - 1) (hell : 1 ≤ ell)
    (hellk : ell ≤ k) (hβell : (2 : ℝ) ^ ell * β ≤ 1 / 8)
    (P : GrVertex q (Space ι) → Prop) {a : ℝ}
    (ha : a ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
      (fun Q => if P Q then (1 : ℝ) else 0)) :
    (a - 2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k) +
        ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
          2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k) - 1 ≤
      adviceEventExp inst β q U (fun Q => P Q ∧ Smooth inst β ell k U Q) := by
  have hqk : q ≤ k := by omega
  have hqell' : q ≤ ell := by omega
  have hpow : (2 : ℝ) ^ q ≤ 2 ^ ell := by
    exact pow_le_pow_right₀ (by norm_num) hqell'
  have hβq : (2 : ℝ) ^ q * β ≤ 1 / 8 := by
    exact (mul_le_mul_of_nonneg_right hpow h0).trans hβell
  have hβ1 : β ≤ 1 := by
    have hpow_one : (1 : ℝ) ≤ 2 ^ ell := one_le_pow₀ (by norm_num)
    nlinarith [hβell]
  have hP := adviceEventExp_ge_of_uniform h0 hU hq1 hqk hβq P ha
  have hSmooth := adviceSmoothEventExp_ge h0 hU hq1 hqell hell hellk hβell
  have hBoth := adviceEventExp_intersection_ge
    (inst := inst) (β := β) (q := q) (U := U) h0 hβ1 P
    (Smooth inst β ell k U)
  linarith

open Grassmann Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- Intersecting the lucky/smooth advice event with transversality to the equation space costs
only the nontransverse mass, on top of the losses of `adviceLuckySmoothEventExp_ge`. -/
theorem adviceEventExp_intersection_transverse_ge
    {inst : ThreeLin ι E} {β : ℝ} {ell q k : ℕ} {U : Finset E}
    (h0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : U ∈ legitTuples inst k)
    (hq1 : 1 ≤ q) (hqk : q ≤ k) (hβq : (2 : ℝ) ^ q * β ≤ 1 / 8)
    (P : GrVertex q (Space ι) → Prop)
    {a : ℝ}
    (ha : a ≤ adviceEventExp inst β q U
      (fun Q => P Q ∧ Smooth inst β ell k U Q)) :
    a + (((1 : ℝ) - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k)) -
        2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k) - 1 ≤
      adviceEventExp inst β q U
        (fun Q =>
          (P Q ∧ Smooth inst β ell k U Q) ∧
            (Q : Submodule F2 (Space ι)) ⊓
              (inst.sideCondition U).H = ⊥) := by
  let S := zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)
  let transverse : GrVertex q (Space ι) → Prop := fun Q =>
    (Q : Submodule F2 (Space ι)) ⊓ (inst.sideCondition U).H = ⊥
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hdim : q ≤ Module.finrank F2 (inst.varSpace U) := by
    rw [finrank_varSpace hlegit, hcard]
    omega
  have hSne : S.Nonempty := by
    dsimp [S]
    exact zoom_nonempty bot_le (by simp) hdim
  have hsplit :
      Probability.avgOn S (fun Q => if transverse Q then (1 : ℝ) else 0) +
          Probability.avgOn S (fun Q =>
            if (Q : Submodule F2 (Space ι)) ⊓
                (inst.sideCondition U).H ≠ ⊥ then (1 : ℝ) else 0) = 1 := by
    calc
      _ = Probability.avgOn S (fun Q =>
          (if transverse Q then (1 : ℝ) else 0) +
            (if (Q : Submodule F2 (Space ι)) ⊓
                (inst.sideCondition U).H ≠ ⊥ then (1 : ℝ) else 0)) := by
        rw [DKKMS.avgOn_add]
      _ = Probability.avgOn S (fun _Q => (1 : ℝ)) := by
        apply DKKMS.avgOn_congr
        intro Q hQ
        change
          (if (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ then
              (1 : ℝ) else 0) +
              (if ¬((Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥)
                then (1 : ℝ) else 0) = 1
        by_cases htrans :
            (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥
        · simp [htrans]
        · simp [htrans]
      _ = 1 := DKKMS.avgOn_const hSne 1
  have hbad := blockNontransverseMass_le hU hqk
  have huniform :
      1 - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k) ≤
        Probability.avgOn S (fun Q => if transverse Q then (1 : ℝ) else 0) := by
    linarith
  have hadvice := adviceEventExp_ge_of_uniform h0 hU hq1 hqk hβq
    transverse huniform
  have hinter := adviceEventExp_intersection_ge
    (inst := inst) (β := β) (q := q) (U := U) h0 hβ1
    (fun Q => P Q ∧ Smooth inst β ell k U Q) transverse
  have hcombine :
      a + (((1 : ℝ) - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k)) -
        2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k) - 1 ≤
        adviceEventExp inst β q U (fun Q => P Q ∧ Smooth inst β ell k U Q) +
          adviceEventExp inst β q U transverse - 1 := by
    linarith
  exact hcombine.trans (by simpa [transverse] using hinter)

open Boolean Grassmann
open Classical in
/-- Under `GrassmannMain2`, the lucky part of the advice analysis holds, with the covering and
point-list dependence losses of `adviceLuckySmoothEventExp_ge` in the bound. -/
theorem adviceLuckySmoothEventExp_ge_of_GrassmannMain2
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {U : Finset E} {k : ℕ}
    (hUtuple : U ∈ legitTuples inst k)
    {W : Submodule F2 (Space ι)}
    (hWH : W ⊔ (inst.sideCondition U).H = inst.varSpace U)
    (hWbot : W ⊓ (inst.sideCondition U).H = ⊥)
    {j : ℕ} (hj : 1 ≤ j) {δ : ℝ} (hδ : 0 < δ)
    {β : ℝ} (hβ0 : 0 ≤ β) :
    ∃ q : ℕ, ∃ C : ℝ, 0 < C ∧ C < 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell ≤ 1) ∧
      ∃ ell₀ : ℕ, ∀ ell ≥ ell₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (T : Finset (BlockVertex inst ell k U))
          (F : ∀ v : BlockVertex inst ell k U,
            Finset (BlockColor inst ell k U v)),
          IsSideBlockListAssignment U j δ T F →
          Module.finrank F2 W = n →
          q ≤ k →
          q ≤ n →
          1 ≤ q →
          q ≤ ell - 1 →
          1 ≤ ell →
          ell ≤ k →
          (2 : ℝ) ^ ell * β ≤ 1 / 8 →
          ((α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k)) -
              2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k) +
            ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
              2 * (β * Real.sqrt k * 2 ^ (q + 4)) - (2 : ℝ) ^ q / 2 ^ k) - 1 ≤
            adviceEventExp inst β q U
              (fun Q => blockLucky U F C Q ∧ Smooth inst β ell k U Q) := by
  classical
  rcases blockLucky_avgOn_fullWindow_ge_of_GrassmannMain2
      (hMain2 := hMain2) (hUtuple := hUtuple) hWH hWbot hj hδ with
    ⟨q, C, hC0, hC1, α, hα, ell₀, hell₀⟩
  refine ⟨q, C, hC0, hC1, α, hα, ell₀, ?_⟩
  intro ell hell
  obtain ⟨n₀, hn₀⟩ := hell₀ ell hell
  refine ⟨n₀, ?_⟩
  intro n hn T F hAssign hdim hqk hqn hq1 hqell hell1 hellk hβell
  have hP := hn₀ n hn T F hAssign hdim hqk hqn
  have hAdvice := adviceLuckySmoothEventExp_ge
    hβ0 hUtuple hq1 hqell hell1 hellk hβell
    (fun Q => blockLucky U F C Q)
    (a := α ell - (2 : ℝ) ^ (U.card + q) / 2 ^ (3 * k)) hP
  exact hAdvice

/-- The expectation over the questions and advice points of the KMS outer game.

The integrand sees the tuple `U`, the retained variable set `V`, and the ambient advice list.
The point average is inside the restriction average, in the order of the paper's verifier. -/
def pointsExp (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (f : Finset E → Finset ι → Advice ι q → ℝ) : ℝ :=
  Probability.avgOn (legitTuples inst k) fun U =>
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
      let V := pointVariables inst U p
      adviceAvg q V (fun x => f U V (liftAdvice x))

/-- Acceptance in the KMS equation-versus-variable game with advice: the equation answer `a`
satisfies every equation of `U`, and the two answers agree on the variables `V`. -/
def pointsAccepts (inst : ThreeLin ι E) (U : Finset E) (V : Finset ι)
    (a b : Space ι) : Prop :=
  (∀ i ∈ V, a i = b i) ∧ ∀ e ∈ U, inst.Satisfies a e

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- If the two answers have equal pairings on the received coordinate space and the equation answer
satisfies the equations, the verifier accepts. -/
theorem pointsAccepts_of_globalRes_eq
    {inst : ThreeLin ι E} {U : Finset E} {V : Finset ι}
    {a b : Space ι}
    (hagree : globalRes (dotFun a) (coordSpace V) =
      globalRes (dotFun b) (coordSpace V))
    (hsat : ∀ e ∈ U, inst.Satisfies a e) :
    pointsAccepts inst U V a b := by
  refine ⟨?_, hsat⟩
  intro i hi
  have hmem : Pi.single i (1 : F2) ∈ coordSpace (ι := ι) V := by
    refine mem_coordSpace.2 fun j hj => ?_
    refine Pi.single_eq_of_ne (fun hji => hj ?_) _
    rw [hji]
    exact hi
  have hval := congrArg
    (fun f : LocalFun (coordSpace (ι := ι) V) => f ⟨_, hmem⟩) hagree
  simp only [globalRes_apply] at hval
  have hdot (c : Space ι) :
      dotFun c (Pi.single i (1 : F2)) = c i := by
    rw [dotFun_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, mul_zero]
    · intro hcon
      exact absurd (Finset.mem_univ i) hcon
  rw [hdot a, hdot b] at hval
  exact hval

/-- The winning probability of a pair of deterministic strategies in the KMS points-model outer
game. -/
def pointsValue (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) : ℝ :=
  by
    classical
    exact pointsExp inst β q k fun U V x =>
      if pointsAccepts inst U V (s₁ U x) (s₂ V x) then (1 : ℝ) else 0

omit [Module.Finite F2 (Space ι)] in
theorem pointsExp_const_one {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : (legitTuples inst k).Nonempty) :
    pointsExp inst β q k (fun _U _V _x => (1 : ℝ)) = 1 := by
  classical
  unfold pointsExp
  have houter :
      (fun U : Finset E =>
        wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
        let V := pointVariables inst U p
        adviceAvg q V (fun _x => (1 : ℝ)))) =
        (fun _U => (1 : ℝ)) := by
    funext U
    have hrest :
        (fun p : ∀ e ∈ U, Option ι =>
          let V := pointVariables inst U p
          adviceAvg q V (fun _x => (1 : ℝ))) =
          (fun _p => (1 : ℝ)) := by
      funext p
      dsimp
      exact adviceAvg_const q (pointVariables inst U p) 1
    rw [hrest]
    exact (isProbWeight_restrictionWeight hβ0 hβ1 U).wexp_const 1
  rw [houter, DKKMS.avgOn_const hU]

open Grassmann Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- `pointsExp` is monotone in its integrand. -/
theorem pointsExp_le_pointsExp (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (f g : Finset E → Finset ι → Advice ι q → ℝ)
    (hfg : ∀ U V x, f U V x ≤ g U V x) :
    pointsExp inst β q k f ≤ pointsExp inst β q k g := by
  unfold pointsExp
  refine KMS.avgOn_le_avgOn _ ?_
  intro U hU
  refine (isProbWeight_restrictionWeight hβ0 hβ1 U).wexp_le_wexp ?_
  intro p hp
  dsimp
  exact Probability.avg_le_avg (fun x => hfg U (pointVariables inst U p) (liftAdvice x))

/-! ## Span-indexed strategies on point lists -/

/-- The equation prover's answer on a point list, computed from a strategy indexed by the span of
the list. A linearly dependent list is answered with the zero vector; such lists are counted as a
loss in the probability estimates. -/
noncomputable def spanAdviceStrategyFirst (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (U : Finset E) (x : Advice ι q) : Space ι :=
  by
    classical
    exact if hx : LinearIndependent F2 x then s₁ U (adviceVertex x hx) else 0

/-- The second prover's analogue of `spanAdviceStrategyFirst`. -/
noncomputable def spanAdviceStrategySecond (s₂ : Finset ι → GrVertex q (Space ι) → Space ι)
    (V : Finset ι) (x : Advice ι q) : Space ι :=
  by
    classical
    exact if hx : LinearIndependent F2 x then s₂ V (adviceVertex x hx) else 0

open Boolean Grassmann
open Classical in
/-- The equation prover's span-indexed answer given by the lucky block functional. Outside the
lucky event it answers with the zero vector. -/
noncomputable def blockLuckyStrategyFirst
    {inst : ThreeLin ι E} {ell q : ℕ}
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (U : Finset E) (Q : GrVertex q (Space ι)) : Space ι :=
  if hQ : blockLucky U (F U) C Q then
    blockLuckyAnswer U (F U) C Q hQ
  else 0

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] [Module.Finite F2 (Space ι)] in
open Classical in
/-- On a lucky span, the first strategy is a legal assignment for the
equations in `U`. -/
theorem blockLuckyStrategyFirst_satisfies
    {inst : ThreeLin ι E} {ell q : ℕ}
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (C : ℝ) (U : Finset E) (Q : GrVertex q (Space ι))
    (hU : inst.Legit U) (hQ : blockLucky U (F U) C Q) :
    ∀ e ∈ U, inst.Satisfies (blockLuckyStrategyFirst F C U Q) e := by
  have hspec := blockLuckyAnswer_spec U (F U) C Q hQ
  apply satisfies_of_blockGlobalRespects hU
  simpa [blockLuckyStrategyFirst, hQ] using hspec.1

/-- The probability, in the outer game, that the advice list is linearly independent and its span
satisfies the span-indexed event `P`. -/
noncomputable def spanEventExp (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (P : Finset E → Finset ι → GrVertex q (Space ι) → Prop) : ℝ :=
  by
    classical
    exact pointsExp inst β q k (fun U V x =>
      if hx : LinearIndependent F2 x then
      if P U V (adviceVertex x hx) then (1 : ℝ) else 0
      else 0)

open Boolean Grassmann
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- A uniform lower bound on the fixed-`U` advice event gives the same lower bound for the outer
span event `spanEventExp`. -/
theorem spanEventExp_ge_of_adviceEventExp
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (hU : (legitTuples inst k).Nonempty)
    (P : Finset E → GrVertex q (Space ι) → Prop) {a : ℝ}
    (ha : ∀ U ∈ legitTuples inst k,
      a ≤ adviceEventExp inst β q U (P U)) :
    a ≤ spanEventExp inst β q k (fun U _V Q => P U Q) := by
  have hconst : a ≤
      Probability.avgOn (legitTuples inst k) (fun _U => a) := by
    rw [DKKMS.avgOn_const hU]
  have havg :
      Probability.avgOn (legitTuples inst k) (fun _U => a) ≤
        Probability.avgOn (legitTuples inst k)
          (fun U => adviceEventExp inst β q U (P U)) :=
    KMS.avgOn_le_avgOn _ ha
  calc
    a ≤ Probability.avgOn (legitTuples inst k) (fun _U => a) := hconst
    _ ≤ Probability.avgOn (legitTuples inst k)
        (fun U => adviceEventExp inst β q U (P U)) := havg
    _ = spanEventExp inst β q k (fun U _V Q => P U Q) := by
      simp only [spanEventExp, pointsExp, adviceEventExp]
      apply congrArg (Probability.avgOn (legitTuples inst k))
      funext U
      apply congrArg
        (wexp (restrictionFinset inst U) (restrictionWeight inst β U))
      funext p
      apply congrArg (adviceAvg q (pointVariables inst U p))
      funext x
      by_cases hx : LinearIndependent F2 x
      · have hxlift : LinearIndependent F2 (liftAdvice x) :=
          liftAdvice_linearIndependent x hx
        rw [dite_eq_left hx, dite_eq_left hxlift]
      · have hxlift : ¬ LinearIndependent F2 (liftAdvice x) := by
          intro h
          exact hx (LinearIndependent.of_comp
            (coordSpace (pointVariables inst U p)).subtype h)
        rw [dite_eq_right hx, dite_eq_right hxlift]

omit [Module.Finite F2 (Space ι)] in
/-- A span event bounds the value of the points game for the span-indexed strategies. The verifier
still sees the points, while both provers compute their answers from the common span. -/
theorem spanEventExp_le_pointsValue
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι)
    (P : Finset E → Finset ι → GrVertex q (Space ι) → Prop)
    (hacc : ∀ U V Q, P U V Q →
      pointsAccepts inst U V (s₁ U Q) (s₂ V Q)) :
    spanEventExp inst β q k P ≤
      pointsValue inst β q k (spanAdviceStrategyFirst s₁)
        (spanAdviceStrategySecond s₂) := by
  classical
  unfold spanEventExp pointsValue
  apply pointsExp_le_pointsExp inst β q k hβ0 hβ1
  intro U V x
  by_cases hx : LinearIndependent F2 x
  · by_cases hP : P U V (adviceVertex x hx)
    · have hgood := hacc U V (adviceVertex x hx) hP
      simp [spanAdviceStrategyFirst, spanAdviceStrategySecond, hx, hP, hgood]
    · simp [spanAdviceStrategyFirst, spanAdviceStrategySecond, hx, hP]
      split <;> norm_num
  · simp [spanAdviceStrategyFirst, spanAdviceStrategySecond, hx]
    split <;> norm_num

end OuterPoints
end UniqueGames.KMS
