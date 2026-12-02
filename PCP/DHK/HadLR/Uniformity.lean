import PCP.DHK.HadLR.ChangeVariables

/-!
# Uniformity of the Had-LR edge query

This file proves the change of variables behind Proposition 11.0.3 of Moshkovitz–Raz (MR) other
than the conditioning on `α ≠ 0`: for a nonzero scalar `α`, the affine map `z ↦ α • z + b` is a
bijection of the ambient space, so the Had-LR edge query is uniform when the base point `z` is
uniform, for each fixed edge parameter and after averaging over the edge parameter.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {F V : Type*}

/-- The affine bijection `x ↦ α • x + b` of `V`, for `α ≠ 0`. -/
def smulAddEquiv [Field F] [AddCommGroup V] [Module F V]
    (α : F) (hα : α ≠ 0) (b : V) : V ≃ V where
  toFun x := α • x + b
  invFun y := α⁻¹ • (y - b)
  left_inv x := by
    dsimp
    rw [add_sub_cancel_right]
    rw [smul_smul, inv_mul_cancel₀ hα]
    simp
  right_inv y := by
    dsimp
    rw [smul_smul, mul_inv_cancel₀ hα]
    simp

/-- Uniform event probability is invariant under a nonzero scalar affine map. -/
theorem eventProb_smul_add_eq
    [Field F] [Fintype V] [AddCommGroup V] [Module F V]
    (E : V → Prop) (α : F) (hα : α ≠ 0) (b : V) :
    eventProb (fun x : V => E (α • x + b)) = eventProb E := by
  exact eventProb_equiv (smulAddEquiv α hα b)
    (fun x : V => E (α • x + b)) E (fun _ => Iff.rfl)

section HadLR

variable {m k : ℕ} [Field F] [Fintype F]

/--
For a fixed full linear-test parameter with `α ≠ 0`, the shifted query is uniform on the ambient
space when the base point `z` is uniform.
-/
theorem eventProb_hadLRShiftedLinTestQuery_uniform_z
    (x : Fin k → HadAmbient F m) (y : HadAmbient F m)
    (p : HadLRLinTestParam F k) (hp : p.alpha ≠ 0)
    (E : HadAmbient F m → Prop) :
    eventProb (fun z : HadAmbient F m =>
      E (hadLRShiftedLinTestQuery x z y p)) = eventProb E := by
  let b : HadAmbient F m :=
    p.alpha • (∑ j : Fin k, p.coeff j • x j) + p.beta • y
  have hquery :
      (fun z : HadAmbient F m => hadLRShiftedLinTestQuery x z y p) =
        fun z : HadAmbient F m => p.alpha • z + b := by
    funext z
    ext i
    simp [hadLRShiftedLinTestQuery, b, HadLRLinTestParam.alpha,
      HadLRLinTestParam.coeff, HadLRLinTestParam.beta, Pi.add_apply,
      Pi.smul_apply, smul_add, add_assoc]
  calc
    eventProb (fun z : HadAmbient F m =>
        E (hadLRShiftedLinTestQuery x z y p)) =
        eventProb (fun z : HadAmbient F m => E (p.alpha • z + b)) := by
          apply congrArg eventProb
          funext z
          exact congrArg E (congrFun hquery z)
    _ = eventProb E := eventProb_smul_add_eq E p.alpha hp b

/--
For a fixed Had-LR edge parameter, randomizing the base point `z` makes the
edge query uniform in the ambient space.
-/
theorem eventProb_hadLREdgeQuery_uniform_z
    (x : Fin k → HadAmbient F m) (y : HadAmbient F m)
    (p : HadLREdgeParam F k) (E : HadAmbient F m → Prop) :
    eventProb (fun z : HadAmbient F m =>
      E (hadLREdgeQuery x z y p)) = eventProb E := by
  let b : HadAmbient F m :=
    (∑ j : Fin k, p.coeff j • x j) + p.beta • y
  have hquery :
      (fun z : HadAmbient F m => hadLREdgeQuery x z y p) =
        fun z : HadAmbient F m => p.alpha • z + b := by
    funext z
    ext i
    simp [hadLREdgeQuery, b, HadLREdgeParam.alpha, HadLREdgeParam.coeff,
      HadLREdgeParam.beta, Pi.add_apply, Pi.smul_apply]
    abel
  calc
    eventProb (fun z : HadAmbient F m => E (hadLREdgeQuery x z y p)) =
        eventProb (fun z : HadAmbient F m => E (p.alpha • z + b)) := by
          apply congrArg eventProb
          funext z
          exact congrArg E (congrFun hquery z)
    _ = eventProb E := eventProb_smul_add_eq E p.alpha p.alpha_ne_zero b

/--
Product form: after also averaging over the outgoing Had-LR edge parameter,
the query remains uniform in the ambient space.
-/
theorem eventProb_hadLREdgeQuery_uniform_z_edge
    [DecidableEq F]
    (x : Fin k → HadAmbient F m) (y : HadAmbient F m)
    (E : HadAmbient F m → Prop) :
    eventProb (fun sample : HadAmbient F m × HadLREdgeParam F k =>
      E (hadLREdgeQuery x sample.1 y sample.2)) = eventProb E := by
  classical
  rw [eventProb_prod_eq_avg_left]
  unfold Probability.avg
  have hsum :
      (∑ p : HadLREdgeParam F k,
          eventProb (fun z : HadAmbient F m => E (hadLREdgeQuery x z y p))) =
        ∑ _p : HadLREdgeParam F k, eventProb E := by
    apply Finset.sum_congr rfl
    intro p _hp
    exact eventProb_hadLREdgeQuery_uniform_z x y p E
  rw [hsum]
  have hcard : (Fintype.card (HadLREdgeParam F k) : ℝ) ≠ 0 := by
    have : Nonempty (HadLREdgeParam F k) :=
      ⟨(0, (⟨1, one_ne_zero⟩, 0))⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_univ :
      (((Finset.univ : Finset (HadLREdgeParam F k)).card : ℕ) : ℝ) =
        (Fintype.card (HadLREdgeParam F k) : ℝ) := rfl
  rw [hcard_univ]
  field_simp [hcard]

end HadLR

end HadLintest

end

end PCP.DHK
