import Grassmann.Affine.Flat.Semilinear
import Grassmann.DegreeOne.CoordinateEquiv
import Grassmann.DegreeOne.GrassmannGraph

/-!
# Transport of Boolean degree-one functions on Grassmannians

A semilinear equivalence preserves point and hyperplane incidence. It
identifies both the Boolean degree-one functions and the listed trivial
forms in the Grassmann classification.
-/

namespace Grassmann.DegreeOne.GrassmannGraph

open Grassmann.Affine

variable {K L V W : Type*} [Field K] [Field L]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
variable (σ : K ≃+* L)
local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (e : V ≃ₛₗ[σ.toRingHom] W)

@[simp]
theorem pointIndicator_semilinearEquiv {k : ℕ} (p : LinFlat K V 1) (S : LinFlat K V k) :
    pointIndicator (LinFlat.semilinearEquiv σ e 1 p) (LinFlat.semilinearEquiv σ e k S) =
      pointIndicator p S := by
  classical
  simp only [pointIndicator, LinFlat.semilinearEquiv_le_iff]

@[simp]
theorem hyperplaneIndicator_semilinearEquiv {h k : ℕ} (H : LinFlat K V h) (S : LinFlat K V k) :
    hyperplaneIndicator (LinFlat.semilinearEquiv σ e h H) (LinFlat.semilinearEquiv σ e k S) =
      hyperplaneIndicator H S := by
  classical
  simp only [hyperplaneIndicator, LinFlat.semilinearEquiv_le_iff]

@[simp]
theorem pointOrHyperplaneIndicator_semilinearEquiv {h k : ℕ}
    (p : LinFlat K V 1) (H : LinFlat K V h) (S : LinFlat K V k) :
    pointOrHyperplaneIndicator (LinFlat.semilinearEquiv σ e 1 p) (LinFlat.semilinearEquiv σ e h H)
      (LinFlat.semilinearEquiv σ e k S) = pointOrHyperplaneIndicator p H S := by
  classical
  simp only [pointOrHyperplaneIndicator, LinFlat.semilinearEquiv_le_iff]

/-- Pullback of a function along semilinear coordinates preserves Boolean degree one. -/
theorem isBooleanDegreeOne_comp_semilinearEquiv_iff [Fintype V] [Fintype W] {k : ℕ}
    (f : LinFlat L W k → ℝ) :
    IsBooleanDegreeOne pointIndicator (f ∘ LinFlat.semilinearEquiv σ e k) ↔
      IsBooleanDegreeOne pointIndicator f :=
  isBooleanDegreeOne_comp_equiv_iff (LinFlat.semilinearEquiv σ e k)
    (LinFlat.semilinearEquiv σ e 1) pointIndicator pointIndicator
    (pointIndicator_semilinearEquiv σ e) f

/-- Semilinear coordinate changes preserve each of the trivial forms, including disjoint
point-hyperplane unions and their complements. -/
theorem isTrivial_comp_semilinearEquiv_iff {n k : ℕ}
    (hV : Module.finrank K V = n) (hW : Module.finrank L W = n) (f : LinFlat L W k → ℝ) :
    IsTrivial hV (f ∘ LinFlat.semilinearEquiv σ e k) ↔ IsTrivial hW f := by
  let E := LinFlat.semilinearEquiv σ e k
  let P := LinFlat.semilinearEquiv σ e 1
  let H := LinFlat.semilinearEquiv σ e (n - 1)
  have hcomp : Function.Injective (fun g : LinFlat L W k → ℝ => g ∘ E) :=
    E.surjective.injective_comp_right
  have hconst (a : ℝ) : (f ∘ E = fun _ => a) ↔ f = fun _ => a := by
    exact hcomp.eq_iff (a := f) (b := fun _ => a)
  have hforms {s : LinFlat K V k → ℝ} {t : LinFlat L W k → ℝ} (ht : t ∘ E = s) :
      (f ∘ E = s ∨ f ∘ E = fun S => 1 - s S) ↔ (f = t ∨ f = fun S => 1 - t S) := by
    subst s
    exact or_congr (hcomp.eq_iff (a := f) (b := t))
      (hcomp.eq_iff (a := f) (b := fun S => 1 - t S))
  unfold IsTrivial
  refine or_congr (hconst 1) (or_congr (hconst 0) (or_congr ?_ (or_congr ?_ ?_)))
  · exact P.exists_congr (fun p => hforms (funext (pointIndicator_semilinearEquiv σ e p)))
  · exact H.exists_congr (fun Q => hforms (funext (hyperplaneIndicator_semilinearEquiv σ e Q)))
  · refine P.exists_congr (fun p => H.exists_congr (fun Q => and_congr ?_ ?_))
    · exact not_congr (LinFlat.semilinearEquiv_le_iff σ e p Q).symm
    · exact hforms (funext (pointOrHyperplaneIndicator_semilinearEquiv σ e p Q))

include σ e in
/-- A Grassmann classification theorem can be stated in any semilinear coordinates. -/
theorem forall_isTrivial_of_isBooleanDegreeOne_semilinearEquiv_iff [Fintype V] [Fintype W]
    {n k : ℕ} (hV : Module.finrank K V = n) (hW : Module.finrank L W = n) :
    (∀ f : LinFlat K V k → ℝ, IsBooleanDegreeOne pointIndicator f → IsTrivial hV f) ↔
      (∀ f : LinFlat L W k → ℝ, IsBooleanDegreeOne pointIndicator f → IsTrivial hW f) := by
  constructor
  · intro h f hf
    exact (isTrivial_comp_semilinearEquiv_iff σ e hV hW f).1
      (h _ ((isBooleanDegreeOne_comp_semilinearEquiv_iff σ e f).2 hf))
  · intro h f hf
    exact (isTrivial_comp_semilinearEquiv_iff σ.symm e.symm hW hV f).1
      (h _ ((isBooleanDegreeOne_comp_semilinearEquiv_iff σ.symm e.symm f).2 hf))

end Grassmann.DegreeOne.GrassmannGraph
