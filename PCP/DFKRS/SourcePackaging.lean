import PCP.HPS.Baseline
import PCP.Polynomial.Arithmetization

/-!
# A quadratic system on a principal cube (Lemma 5.6 of DFKRS)

This file places the Håstad–Phillips–Safra (HPS) quadratic system on a principal cube, the first
step of the sum-check reduction in Section 5 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS). A
quadratic system has a variable assignment indexed by `Fin n`; for Lemma 5.6 (the product-check)
the variables and the distinguished constant `1` are placed at points of a low-dimensional
principal cube `H ^ m`. The product-check input then reads variables at `(xᵥ, xI)` and products
at `(xᵤ, xᵥ)` through a single low-degree function (LDF) on the doubled cube.

`productCheckInputOfQSystem` extracts the coefficients of the combined system but places the
variables at points of the ambient `n`-dimensional space. This file gives the map to a principal
cube explicitly (`PrincipalCube`, `productCheckInputOfQSystemOnPrincipalCube`) and proves the two
properties below. The later sum-check, curve-extension, uniformization and constant-query steps
of the paper are not part of this file.

## Main results
* `productCheckInputOfQSystemOnPrincipalCube_satFrac_le_two_div_card_of_satFrac_le`: if every
  assignment satisfies at most a `2 / p` fraction of the equations of the quadratic system and the
  biased-set error is at most `1 / p`, the same bound holds for the product-check input on the
  principal cube (soundness).
* `productCheck_extension_of_QSystem_fullySat`: a satisfying assignment of the quadratic system
  extends to an assignment satisfying every equation of the product-check system (completeness).
-/

namespace PCP.DFKRS
section
open PCP.HPS

open scoped BigOperators

noncomputable section

section PrincipalCube

variable {F : Type} [DecidableEq F]

/-! ### Principal cubes -/

/-- A principal cube `H ^ m` together with an injective placement of the `n` source variables
and of a distinguished point for the constant `1` (index `Fin.last n`). The embedding is the
coordinate map used by the low-degree extension and by the product-check substitution. -/
structure PrincipalCube (n m : ℕ) where
  H : Finset F
  embed : Fin (n + 1) ↪ (Fin m → H)

namespace PrincipalCube

/-- The principal-cube placement given by `PCP.gridEmbeddingOfCardLe`, which exists whenever
`n + 1 ≤ |H| ^ m`. -/
def ofCardLe {n m : ℕ} (H : Finset F) (hgrid : n + 1 ≤ H.card ^ m) :
    PrincipalCube (F := F) n m where
  H := H
  embed := PCP.gridEmbeddingOfCardLe H m (n + 1) hgrid

/-- The field-valued point assigned to source variable `v`. -/
def variablePoint {n m : ℕ} (C : PrincipalCube (F := F) n m) (v : Fin n) : Fin m → F :=
  DHK.ReedMuller.LDE.GridPoint.val (C.embed (Fin.castSucc v))

/-- The field-valued point assigned to the distinguished value `1`. -/
def unitPoint {n m : ℕ} (C : PrincipalCube (F := F) n m) : Fin m → F :=
  DHK.ReedMuller.LDE.GridPoint.val (C.embed (Fin.last n))

omit [DecidableEq F] in
@[simp] theorem variablePoint_mem {n m : ℕ} (C : PrincipalCube (F := F) n m)
    (v : Fin n) (j : Fin m) : C.variablePoint v j ∈ C.H := by
  exact (C.embed (Fin.castSucc v) j).property

omit [DecidableEq F] in
@[simp] theorem unitPoint_mem {n m : ℕ} (C : PrincipalCube (F := F) n m) (j : Fin m) :
    C.unitPoint j ∈ C.H := by
  exact (C.embed (Fin.last n) j).property

end PrincipalCube

end PrincipalCube

section ProductInput

variable {F : Type} [CommSemiring F] [DecidableEq F]

/-! ### Substitution of an HPS quadratic system into the principal cube -/

/-- The coefficient-extracted quadratic input with its variable and unit points
replaced by the chosen principal-cube points.  Its equation coefficients are
unchanged; only the geometric locations used by the product-check are changed. -/
def principalCubeInput {n m : ℕ} (Ψ : ProductCheckInput F n)
    (C : PrincipalCube (F := F) n m) : ProductCheckInput F n where
  EqIn := Ψ.EqIn
  queryArity := Ψ.queryArity
  d := m
  xPt := C.variablePoint
  xI := C.unitPoint
  varMap := Ψ.varMap
  cst := Ψ.cst
  lin := Ψ.lin
  quad := Ψ.quad

/-- The product-check input `productCheckInputOfQSystem Q B` of the HPS combined system (one
equation per vector of the biased set `B`), with its points moved to the principal cube `C`. -/
def productCheckInputOfQSystemOnPrincipalCube {p n s m : ℕ}
    (Q : QSystem p n s) {ε : ℝ} (B : BiasedSet p s ε)
    (C : PrincipalCube (F := ZMod p) n m) : ProductCheckInput (ZMod p) n :=
  principalCubeInput (productCheckInputOfQSystem Q B) C

instance productCheckInputOfQSystemOnPrincipalCube_eqInFintype
    {p n s m : ℕ} (Q : QSystem p n s) {ε : ℝ} (B : BiasedSet p s ε)
    (C : PrincipalCube (F := ZMod p) n m) :
    Fintype (productCheckInputOfQSystemOnPrincipalCube Q B C).EqIn := by
  unfold productCheckInputOfQSystemOnPrincipalCube principalCubeInput
  infer_instance

instance productCheckInputOfQSystemOnPrincipalCube_eqInNonempty
    {p n s m : ℕ} (Q : QSystem p n s) {ε : ℝ} (B : BiasedSet p s ε)
    (C : PrincipalCube (F := ZMod p) n m) :
    Nonempty (productCheckInputOfQSystemOnPrincipalCube Q B C).EqIn := by
  unfold productCheckInputOfQSystemOnPrincipalCube principalCubeInput
  infer_instance

@[simp] theorem principalCubeInput_rawEval_eq {n m : ℕ}
    (Ψ : ProductCheckInput F n) (C : PrincipalCube (F := F) n m)
    (e : Ψ.EqIn) (A : Fin n → F) :
    (principalCubeInput Ψ C).rawEval e A = Ψ.rawEval e A := rfl

/-! ### Evaluation and satisfied fraction are unchanged by the placement -/

theorem productCheckInputOfQSystemOnPrincipalCube_rawEval_eq_combinedPoly_eval
    {p n s m : ℕ} (Q : QSystem p n s) {ε : ℝ} (B : BiasedSet p s ε)
    (C : PrincipalCube (F := ZMod p) n m)
    (c : {c : Fin s → ZMod p // c ∈ B.A})
    (A : Fin n → ZMod p) :
    (productCheckInputOfQSystemOnPrincipalCube Q B C).rawEval c A =
      MvPolynomial.eval A (Q.combinedPoly c.val) := by
  exact productCheckInputOfQSystem_rawEval_eq_combinedPoly_eval Q B c A

theorem productCheckInputOfQSystemOnPrincipalCube_satFrac_eq
    {p n s m : ℕ} [Fact p.Prime] (Q : QSystem p n s) {ε : ℝ}
    (B : BiasedSet p s ε) (C : PrincipalCube (F := ZMod p) n m)
    (a : (prodCheckInputSystem
      (productCheckInputOfQSystemOnPrincipalCube Q B C)).Assignment) :
    a.satFrac = Q.combinedSatFrac B a.core := by
  exact productCheckInputOfQSystem_satFrac_eq Q B a

/-! ### Soundness on the principal cube -/

/-- If `s > 0`, every assignment satisfies at most a `2 / p` fraction of the equations of `Q`,
and the biased-set error is `ε ≤ 1 / p`, then every assignment of the product-check input
system on the principal cube satisfies at most a `2 / |ZMod p|` fraction of its equations. This
is the soundness half of the first step of Lemma 5.6. -/
theorem productCheckInputOfQSystemOnPrincipalCube_satFrac_le_two_div_card_of_satFrac_le
    {p n s m : ℕ} [Fact p.Prime] (Q : QSystem p n s) {ε : ℝ}
    (B : BiasedSet p s ε) (C : PrincipalCube (F := ZMod p) n m)
    (hs : 0 < s) (hε : ε ≤ 1 / (p : ℝ))
    (hfar : ∀ A : Fin n → ZMod p, Q.satFrac A ≤ 2 / (p : ℝ))
    (a : (prodCheckInputSystem
      (productCheckInputOfQSystemOnPrincipalCube Q B C)).Assignment) :
    a.satFrac ≤ 2 / (Fintype.card (ZMod p) : ℝ) := by
  classical
  have hcard : (Fintype.card (ZMod p) : ℝ) = p := by
    rw [ZMod.card]
  rw [productCheckInputOfQSystemOnPrincipalCube_satFrac_eq Q B C a, hcard]
  by_cases hfull : Q.fullySat a.core
  · have hsat : Q.satFrac a.core = 1 :=
      (QSystem.satFrac_eq_one_iff_fullySat Q a.core hs).2 hfull
    have hbound := hfar a.core
    rw [hsat] at hbound
    rw [QSystem.combinedSatFrac_eq_one_of_fullySat Q B a.core hfull]
    exact hbound
  · calc
      Q.combinedSatFrac B a.core ≤ 1 / p + ε :=
        QSystem.combinedSatFrac_le_of_not_fullySat Q B a.core hfull
      _ ≤ 1 / p + 1 / p := by
        simpa [add_comm] using add_le_add_left hε (1 / (p : ℝ))
      _ = 2 / (p : ℝ) := by ring

end ProductInput

section LDE

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### Low-degree extension on the principal cube -/

/-- The assignment table used for interpolation: source values at the first
`n` embedded points and `1` at the final embedded point. -/
def principalCubeAssignment {n : ℕ} (A : Fin n → F) : Fin (n + 1) → F :=
  Fin.lastCases 1 A

omit [Fintype F] [DecidableEq F] in
@[simp] theorem principalCubeAssignment_variable {n : ℕ} (A : Fin n → F)
    (v : Fin n) : principalCubeAssignment A (Fin.castSucc v) = A v := by
  simp [principalCubeAssignment]

omit [Fintype F] [DecidableEq F] in
@[simp] theorem principalCubeAssignment_unit {n : ℕ} (A : Fin n → F) :
    principalCubeAssignment A (Fin.last n) = 1 := by
  simp [principalCubeAssignment]

/-- The low-degree extension of a source assignment over the chosen principal
cube.  Off the embedded source points, the interpolation table is filled with
zero, exactly as in the generic finite-grid LDE construction. -/
def principalCubeExtension {n m : ℕ} (C : PrincipalCube (F := F) n m) (A : Fin n → F) :
    LDF F m (m * (C.H.card - 1)) where
  poly := PCP.lowDegreeExtensionOfAssignment C.H m (n + 1) C.embed
    (principalCubeAssignment A)
  total_degree_le := PCP.totalDegree_lowDegreeExtensionOfAssignment_le C.H m
    (n + 1) C.embed (principalCubeAssignment A)

omit [Fintype F] in
theorem principalCubeExtension_eval_variable {n m : ℕ}
    (C : PrincipalCube (F := F) n m) (A : Fin n → F) (v : Fin n) :
    (principalCubeExtension C A).eval
        (DHK.ReedMuller.LDE.GridPoint.val (C.embed (Fin.castSucc v))) = A v := by
  unfold principalCubeExtension LDF.eval
  rw [PCP.eval_lowDegreeExtensionOfAssignment]
  simp [principalCubeAssignment]

omit [Fintype F] in
theorem principalCubeExtension_eval_unit {n m : ℕ} (C : PrincipalCube (F := F) n m)
    (A : Fin n → F) :
    (principalCubeExtension C A).eval
        (DHK.ReedMuller.LDE.GridPoint.val (C.embed (Fin.last n))) = 1 := by
  unfold principalCubeExtension LDF.eval
  rw [PCP.eval_lowDegreeExtensionOfAssignment]
  simp [principalCubeAssignment]

/-! ### Completeness -/

/-- **Lemma 5.6 of DFKRS, product-check extension on a principal cube.**

If `A` satisfies every equation of the HPS quadratic system, and twice the degree
`m * (|H| - 1)` of the principal-cube extension is at most the upper degree of the
product-check domain, then the product-check system on the principal cube has an assignment
satisfying every generated `(equation, x₁, x₂, λ₀, λ₁)` equation. The proof shows that every
input equation vanishes at `A` and applies `prodCheck_extension` to the principal-cube extension
of `A`. -/
theorem productCheck_extension_of_QSystem_fullySat
    {p n s m : ℕ} [Fact p.Prime] (Q : QSystem p n s) {ε : ℝ}
    (B : BiasedSet p s ε) (C : PrincipalCube (F := ZMod p) n m)
    (hwin : ⌈(Fintype.card (ZMod p) : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card (ZMod p) : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (A : Fin n → ZMod p) (hA : Q.fullySat A)
    (hk : (m * (C.H.card - 1)) * 1 + (m * (C.H.card - 1)) * 1 ≤
      (prodCheckDomain (ZMod p) m hwin).upperDeg) :
    ∃ a_out : (prodCheckSystem
        (productCheckInputOfQSystemOnPrincipalCube Q B C) hwin).Assignment,
      ∀ e, a_out.satisfies
        (prodCheckSystem (productCheckInputOfQSystemOnPrincipalCube Q B C) hwin) e := by
  let Ψ := productCheckInputOfQSystemOnPrincipalCube Q B C
  let a_in : (prodCheckInputSystem Ψ).Assignment :=
    { active := fun e => Empty.elim e
      core := A }
  have h_in_sat : ∀ e, a_in.satisfies (prodCheckInputSystem Ψ) e := by
    intro e
    rw [RestrictedEqSystem.Assignment.satisfies, prodCheckInputSystem_evalEq]
    change Ψ.rawEval e A = 0
    rw [productCheckInputOfQSystemOnPrincipalCube_rawEval_eq_combinedPoly_eval Q B C e A]
    exact QSystem.combinedSat_of_fullySat Q B A hA e.val e.property
  let f := principalCubeExtension C A
  have hI : f.eval Ψ.xI = 1 := by
    dsimp [Ψ, productCheckInputOfQSystemOnPrincipalCube, principalCubeInput]
    exact principalCubeExtension_eval_unit C A
  have hrep : ∀ v, f.eval (Ψ.xPt v) = a_in.core v := by
    intro v
    dsimp [Ψ, productCheckInputOfQSystemOnPrincipalCube, principalCubeInput]
    change f.eval (C.variablePoint v) = A v
    exact principalCubeExtension_eval_variable C A v
  simpa [Ψ] using prodCheck_extension Ψ hwin a_in h_in_sat f hk hI hrep

end LDE

end

end
end PCP.DFKRS
