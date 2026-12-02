import Probability.FDist.Information.ConditionalMutualInfo

/-!
# Finite conditional independence

If, for every value `c` of a random variable `Cvar`, the conditional joint law of `(Avar, Bvar)`
given `Cvar = c` is the product of the two conditional marginals, then the joint law of
`(Cvar, Avar, Bvar)` is the `Cvar`-mixture of these products. This product-law form of conditional
independence is used in the formalization of Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*.
-/

namespace Probability

noncomputable section

namespace FDist

variable {Ω C A B : Type*}
variable [Fintype Ω] [Fintype C] [Fintype A] [Fintype B]
variable [Nonempty A] [Nonempty B]

/-- If for every `c` the conditional law of `(Avar, Bvar)` given `Cvar = c` is the product of the
conditional laws of `Avar` and `Bvar` given `Cvar = c`, then the law of `(Cvar, (Avar, Bvar))` is
the mixture over the law of `Cvar` of these product laws. -/
theorem public_pair_productLaw_of_condFst_eq_prod
    (μ : FDist Ω) (Cvar : Ω → C) (Avar : Ω → A) (Bvar : Ω → B)
    (hcond : ∀ c : C,
      ((μ.map fun ω => (Cvar ω, (Avar ω, Bvar ω))).condFst c) =
        (((μ.map fun ω => (Cvar ω, Avar ω)).condFst c).bind fun a =>
          ((μ.map fun ω => (Cvar ω, Bvar ω)).condFst c).map fun b => (a, b))) :
    μ.map (fun ω => (Cvar ω, (Avar ω, Bvar ω))) =
      (μ.map Cvar).bind fun c =>
        ((μ.map fun ω => (Cvar ω, Avar ω)).condFst c).bind fun a =>
          ((μ.map fun ω => (Cvar ω, Bvar ω)).condFst c).map fun b => (c, (a, b)) := by
  classical
  let joint : FDist (C × (A × B)) := μ.map fun ω => (Cvar ω, (Avar ω, Bvar ω))
  have hfst : joint.map Prod.fst = μ.map Cvar := by
    unfold joint
    rw [FDist.map_map]
  have hrecon :
      (μ.map Cvar).bind (fun c => (joint.condFst c).map fun ab => (c, ab)) = joint := by
    rw [← hfst]
    exact FDist.bind_fst_condFst joint
  change joint =
      (μ.map Cvar).bind fun c =>
        ((μ.map fun ω => (Cvar ω, Avar ω)).condFst c).bind fun a =>
          ((μ.map fun ω => (Cvar ω, Bvar ω)).condFst c).map fun b => (c, (a, b))
  rw [← hrecon]
  congr with c
  rw [hcond c]
  rw [FDist.map_bind]
  congr with a
  rw [FDist.map_map]

/-- The conclusion of `public_pair_productLaw_of_condFst_eq_prod`, assuming the product
decomposition only for values `c` of positive probability.

On a null value `c`, `condFst` returns an arbitrary fallback distribution, but that fiber has
weight zero in the mixture. -/
theorem public_pair_productLaw_of_condFst_eq_prod_of_pos
    (μ : FDist Ω) (Cvar : Ω → C) (Avar : Ω → A) (Bvar : Ω → B)
    (hcond : ∀ c : C, (μ.map Cvar).p c ≠ 0 →
      ((μ.map fun ω => (Cvar ω, (Avar ω, Bvar ω))).condFst c) =
        (((μ.map fun ω => (Cvar ω, Avar ω)).condFst c).bind fun a =>
          ((μ.map fun ω => (Cvar ω, Bvar ω)).condFst c).map fun b => (a, b))) :
    μ.map (fun ω => (Cvar ω, (Avar ω, Bvar ω))) =
      (μ.map Cvar).bind fun c =>
        ((μ.map fun ω => (Cvar ω, Avar ω)).condFst c).bind fun a =>
          ((μ.map fun ω => (Cvar ω, Bvar ω)).condFst c).map fun b => (c, (a, b)) := by
  classical
  let joint : FDist (C × (A × B)) := μ.map fun ω => (Cvar ω, (Avar ω, Bvar ω))
  let μC : FDist C := μ.map Cvar
  let pA : C → FDist A := fun c => (μ.map fun ω => (Cvar ω, Avar ω)).condFst c
  let pB : C → FDist B := fun c => (μ.map fun ω => (Cvar ω, Bvar ω)).condFst c
  have hfst : joint.map Prod.fst = μC := by
    unfold joint μC
    rw [FDist.map_map]
  have hrecon :
      μC.bind (fun c => (joint.condFst c).map fun ab => (c, ab)) = joint := by
    rw [← hfst]
    exact FDist.bind_fst_condFst joint
  change joint = μC.bind fun c => (pA c).bind fun a => (pB c).map fun b => (c, (a, b))
  rw [← hrecon]
  apply FDist.ext
  intro z
  rw [FDist.bind_apply, FDist.bind_apply]
  refine Finset.sum_congr rfl ?_
  intro c _hc
  by_cases hc0 : μC.p c = 0
  · simp [hc0]
  · have hcondc : joint.condFst c = (pA c).bind fun a => (pB c).map fun b => (a, b) := by
      simpa [joint, μC, pA, pB] using hcond c (by simpa [μC] using hc0)
    rw [hcondc]
    rw [FDist.map_bind]
    congr with a
    rw [FDist.map_map]

end FDist

end

end Probability
