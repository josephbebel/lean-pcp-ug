import UniqueGames.ConstantRegime.ScalarExtension.Outer
import UniqueGames.ConstantRegime.DHKBridge.Supported.Semantics

/-!
# Large-field DHK semantics: valid F-labels satisfy the scalar-extended projection (note Part V)

The binary file `SupportedSemantics.lean` encodes a binary affine-projection outer instance as a
quadratic system over `F₂` and shows (Theorem II.1) that a valid proof vector gives a satisfying
projection labeling.  Part V is the large-field analogue: over a characteristic-two field `F`, the
per-coordinate affine constraint equations

  `ι(s_j) + Σ_t ι(c_{j,t})·λ^U(u)(t) + λ^V(v)(j) = 0`     (`ι = algebraMap (ZMod 2) F`)

force the scalar-extended projection `fieldProj` (Part IV) to be satisfied:
`Π^F_{u,k}(λ^U(u)) = λ^V(v)`.

`fieldProj_eval_eq_of_constraint` is the heart of Theorem V.1 — the only genuinely new step (the
characteristic-two `a + b + c = 0 ⟹ b + a = c` algebra combined with the `fieldProj` evaluation).
Packaging it through the `F`-valued quadratic constraint system `systemOfOuterF` (mirroring the binary
`systemOfOuter`) is the mechanical remainder of Part V.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
open PCP.DHK.ExternalIngredients
namespace ScalarExtension

open ConstantRegime.AffineProjectionOuter
open ConstantRegime.SupportedSemantics
open PCP.DHK
open Codes

noncomputable section

variable {D : ℕ} (G : AffineProjectionOuter 2 D)
variable {F : Type*} [Field F] [CharP F 2]

local instance instAlgebraZModTwo_dhkSemantics : Algebra (ZMod 2) F := ZMod.algebra F 2

/-- Characteristic-two cancellation: `a + b + c = 0 ⟹ b + a = c`. -/
theorem charTwo_add_cancel (a b c : F) (h : a + b + c = 0) : b + a = c := by
  have h2 : c + c = 0 := by
    have hcast : c + c = ((2 : ℕ) : F) * c := by push_cast; ring
    rw [hcast, CharP.cast_eq_zero F 2, zero_mul]
  linear_combination h - h2

/--
**Theorem V.1 (core).** If `F`-valued labels `lamU, lamV` satisfy the per-coordinate affine constraint
equations of the scalar-extended edge `(u,k)`, then they satisfy the scalar-extended projection:
`(fieldProj G u k).eval lamU = lamV`. -/
theorem fieldProj_eval_eq_of_constraint
    (u : G.U) (k : Fin D) (lamU : Fin G.a → F) (lamV : Fin G.b → F)
    (h : ∀ j : Fin G.b,
      algebraMap (ZMod 2) F ((G.proj u k).toMap.shift j)
        + (∑ t : Fin G.a, algebraMap (ZMod 2) F ((G.proj u k).toMap.lin j t) * lamU t)
        + lamV j = 0) :
    (fieldProj G (F := F) u k).eval lamU = lamV := by
  funext j
  simp only [fieldProj, scalarExtend, AffineMapDataField.eval]
  exact charTwo_add_cancel
    (algebraMap (ZMod 2) F ((G.proj u k).toMap.shift j))
    (∑ t : Fin G.a, algebraMap (ZMod 2) F ((G.proj u k).toMap.lin j t) * lamU t)
    (lamV j) (h j)

/-! ## §V.1 (full): the `F`-valued quadratic system encoding the binary outer instance -/

variable [DecidableEq G.U] [DecidableEq G.V]

/-- The left labeling encoded by an `F`-valued proof vector. -/
def labUF (π : outerCoord G → F) (u : G.U) : Fin G.a → F := fun t => π (Sum.inl (u, t))

/-- The right labeling encoded by an `F`-valued proof vector. -/
def labVF (π : outerCoord G → F) (v : G.V) : Fin G.b → F := fun j => π (Sum.inr (v, j))

/-- The scalar-extended (`F`-valued) affine-linear constraint polynomial for incidence `(u,k)` and
right coordinate `j` (mirror of the binary `outerConstraintPoly`, coefficients embedded via `ι`). -/
def outerConstraintPolyF (c : outerConstraintIndex G) :
    QuadraticPolynomialData (outerCoord G) F where
  constant := algebraMap (ZMod 2) F ((G.proj c.1.1 c.1.2).toMap.shift c.2)
  linear := fun coord =>
    match coord with
    | Sum.inl (u', t) =>
        if u' = c.1.1 then algebraMap (ZMod 2) F ((G.proj c.1.1 c.1.2).toMap.lin c.2 t) else 0
    | Sum.inr (v', j') => if v' = G.edgeVertex c.1.1 c.1.2 ∧ j' = c.2 then 1 else 0
  quadratic := fun _ => 0

/-- The `F`-valued quadratic-constraint system of the binary affine-projection outer instance. -/
def systemOfOuterF : QuadraticConstraintSystem (outerConstraintIndex G) (outerCoord G) F where
  constraint := outerConstraintPolyF G

theorem inl_linear_sum_eqF (c : outerConstraintIndex G) (π : outerCoord G → F) :
    (∑ p : G.U × Fin G.a,
        (outerConstraintPolyF G c).linear (Sum.inl p) * π (Sum.inl p)) =
      ∑ t : Fin G.a,
        algebraMap (ZMod 2) F ((G.proj c.1.1 c.1.2).toMap.lin c.2 t) * labUF G π c.1.1 t := by
  classical
  rw [Fintype.sum_prod_type]
  have hstep :
      (∑ u' : G.U, ∑ t : Fin G.a,
          (outerConstraintPolyF G c).linear (Sum.inl (u', t)) * π (Sum.inl (u', t))) =
        ∑ t : Fin G.a,
          (outerConstraintPolyF G c).linear (Sum.inl (c.1.1, t)) * π (Sum.inl (c.1.1, t)) := by
    refine Finset.sum_eq_single c.1.1 ?_ ?_
    · intro u' _ hu'
      apply Finset.sum_eq_zero
      intro t _
      show (if u' = c.1.1 then _ else 0) * _ = 0
      rw [ite_eq_right hu']
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hstep]
  apply Finset.sum_congr rfl
  intro t _
  show (if c.1.1 = c.1.1 then algebraMap (ZMod 2) F ((G.proj c.1.1 c.1.2).toMap.lin c.2 t) else 0)
        * π (Sum.inl (c.1.1, t))
      = algebraMap (ZMod 2) F ((G.proj c.1.1 c.1.2).toMap.lin c.2 t) * labUF G π c.1.1 t
  rw [ite_eq_left rfl]
  rfl

theorem inr_linear_sum_eqF (c : outerConstraintIndex G) (π : outerCoord G → F) :
    (∑ p : G.V × Fin G.b,
        (outerConstraintPolyF G c).linear (Sum.inr p) * π (Sum.inr p)) =
      labVF G π (G.edgeVertex c.1.1 c.1.2) c.2 := by
  classical
  rw [Fintype.sum_prod_type]
  have hv :
      (∑ v' : G.V, ∑ j' : Fin G.b,
          (outerConstraintPolyF G c).linear (Sum.inr (v', j')) * π (Sum.inr (v', j'))) =
        ∑ j' : Fin G.b,
          (outerConstraintPolyF G c).linear (Sum.inr (G.edgeVertex c.1.1 c.1.2, j')) *
            π (Sum.inr (G.edgeVertex c.1.1 c.1.2, j')) := by
    refine Finset.sum_eq_single (G.edgeVertex c.1.1 c.1.2) ?_ ?_
    · intro v' _ hv'
      apply Finset.sum_eq_zero
      intro j' _
      show (if v' = G.edgeVertex c.1.1 c.1.2 ∧ j' = c.2 then (1 : F) else 0) * _ = 0
      rw [ite_eq_right (fun h => hv' h.1)]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hv]
  have hsingle :
      (∑ j' : Fin G.b,
          (outerConstraintPolyF G c).linear (Sum.inr (G.edgeVertex c.1.1 c.1.2, j')) *
            π (Sum.inr (G.edgeVertex c.1.1 c.1.2, j'))) =
        (outerConstraintPolyF G c).linear (Sum.inr (G.edgeVertex c.1.1 c.1.2, c.2)) *
          π (Sum.inr (G.edgeVertex c.1.1 c.1.2, c.2)) := by
    refine Finset.sum_eq_single c.2 ?_ ?_
    · intro j' _ hj'
      show (if G.edgeVertex c.1.1 c.1.2 = G.edgeVertex c.1.1 c.1.2 ∧ j' = c.2 then
              (1 : F) else 0) * _ = 0
      rw [ite_eq_right (fun h => hj' h.2)]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsingle]
  show (if G.edgeVertex c.1.1 c.1.2 = G.edgeVertex c.1.1 c.1.2 ∧ c.2 = c.2 then
          (1 : F) else 0) * π (Sum.inr (G.edgeVertex c.1.1 c.1.2, c.2))
      = labVF G π (G.edgeVertex c.1.1 c.1.2) c.2
  rw [ite_eq_left ⟨rfl, rfl⟩]
  simp [labVF]

/-- The full `F`-constraint evaluation collapses to the scalar-extended affine-projection coordinate
equation form. -/
theorem outerConstraintPolyF_eval (c : outerConstraintIndex G) (π : outerCoord G → F) :
    (outerConstraintPolyF G c).eval π =
      algebraMap (ZMod 2) F ((G.proj c.1.1 c.1.2).toMap.shift c.2) +
        (∑ t : Fin G.a,
          algebraMap (ZMod 2) F ((G.proj c.1.1 c.1.2).toMap.lin c.2 t) * labUF G π c.1.1 t) +
        labVF G π (G.edgeVertex c.1.1 c.1.2) c.2 := by
  classical
  unfold PCP.DHK.ExternalIngredients.QuadraticPolynomialData.eval Hadamard.quadraticPolynomialEval
  have hquad :
      (∑ ij : outerCoord G × outerCoord G,
          (outerConstraintPolyF G c).quadratic ij * (π ij.1 * π ij.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro ij _
    show (0 : F) * _ = 0
    ring
  have hlin :
      (∑ coord : outerCoord G, (outerConstraintPolyF G c).linear coord * π coord) =
        (∑ p : G.U × Fin G.a,
            (outerConstraintPolyF G c).linear (Sum.inl p) * π (Sum.inl p)) +
          ∑ p : G.V × Fin G.b,
            (outerConstraintPolyF G c).linear (Sum.inr p) * π (Sum.inr p) := by
    rw [Fintype.sum_sum_type]
  rw [hquad, hlin, inl_linear_sum_eqF, inr_linear_sum_eqF]
  show algebraMap (ZMod 2) F ((G.proj c.1.1 c.1.2).toMap.shift c.2) + _ + _ = _
  ring

/--
**Theorem V.1 (full).** A valid proof vector for the `F`-valued system gives a satisfying
scalar-extended affine-projection labeling: `Π^F_{u,k}(λ^U_π(u)) = λ^V_π(edgeVertex u k)`. -/
theorem proj_eval_eq_of_validVectorF {π : outerCoord G → F}
    (hv : (systemOfOuterF G).validVector π) (u : G.U) (k : Fin D) :
    (fieldProj G (F := F) u k).eval (labUF G π u) = labVF G π (G.edgeVertex u k) := by
  apply fieldProj_eval_eq_of_constraint
  intro j
  have hc' : (outerConstraintPolyF G ((u, k), j)).eval π = 0 := hv ((u, k), j)
  rw [outerConstraintPolyF_eval] at hc'
  exact hc'

/--
**Theorem V.2.** A good DHK candidate's valid `F`-proof-vector gives candidate labels satisfying every
scalar-extended affine-projection edge. -/
theorem candidate_proj_eval_eq_of_goodF {π : outerCoord G → F}
    (hv : (systemOfOuterF G).validVector π) (u : G.U) (k : Fin D) :
    (fieldProj G (F := F) u k).eval (labUF G π u) = labVF G π (G.edgeVertex u k) :=
  proj_eval_eq_of_validVectorF G hv u k

end

end ScalarExtension
end UniqueGames.ConstantRegime
