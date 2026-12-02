import Grassmann.EKL.Laplacian.QuotientAveraging
import Grassmann.Graph.StarPseudorandom

/-!
# Counting normalized functionals

For `v ∉ U`, the functionals `φ` with `φ v = 1` number `q^{dim U}` times those that also vanish
on `U` (`normalized_dual_fiber_card_mul`).  This is the counting step in the proof of Lemma 3.24
of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on spaces of linear maps*: a
uniformly random hyperplane not containing `v` contains a given `U` with probability `q^{-dim U}`.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite V]

lemma natCard_affine_fiber {E : Type*} [AddCommGroup E] [Module K E]
    (L : E →ₗ[K] K)
    (hL : Function.Surjective L) (y : K) :
    Nat.card {x : E // L x = y} = Nat.card L.ker := by
  obtain ⟨x0, hx0⟩ := hL y
  exact Nat.card_congr
    (Grassmann.linearFiberEquivKer (K := K) (W := E) (U := K) L hx0)

/-- Evaluation at `v`, as a linear map `V* → K`. -/
def evalAtNat (v : V) : Module.Dual K V →ₗ[K] K :=
  { toFun := fun φ => φ v
    map_add' := by intro φ ψ; simp
    map_smul' := by intro c φ; simp }

lemma evalAtNat_surjective {v : V} (hv : v ≠ 0) :
    Function.Surjective (evalAtNat (K := K) (V := V) v) := by
  intro t
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv
  exact ⟨t • φ, by simp [evalAtNat, hφ]⟩

/-- For `v ≠ 0` and `v ∉ U`: `#{φ | φ v = 1} = #{φ | φ v = 1, φ|_U = 0} · q^{dim U}`. -/
lemma normalized_dual_fiber_card_mul
    {v : V} (hv : v ≠ 0) (U : Submodule K V) (hvU : v ∉ U) :
    Nat.card {φ : Module.Dual K V // φ v = 1} =
      Nat.card {φ : Module.Dual K V // φ v = 1 ∧ ∀ u : U, φ u = 0} *
        (Nat.card K ^ Module.finrank K U) := by
  let R : Module.Dual K V →ₗ[K] Module.Dual K U := Submodule.dualRestrict U
  let ev : R.ker →ₗ[K] K :=
    { toFun := fun φ => φ.1 v
      map_add' := by intro φ ψ; simp
      map_smul' := by intro c φ; simp }
  have hqv : U.mkQ v ≠ 0 := by
    intro hq
    exact hvU ((Submodule.Quotient.mk_eq_zero U).1 hq)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hqv
  let φ0 : Module.Dual K V := g.comp U.mkQ
  have hφ0 : φ0 v = 1 := by
    change g (U.mkQ v) = 1
    exact hg
  have hφ0E : φ0 ∈ R.ker := by
    change R φ0 = 0
    ext u
    change g (U.mkQ (u : V)) = 0
    have hu : U.mkQ (u : V) = 0 := (Submodule.Quotient.mk_eq_zero U).2 u.property
    rw [hu]
    simp
  have hev : Function.Surjective ev := by
    intro t
    refine ⟨⟨t • φ0, ?_⟩, ?_⟩
    · change R (t • φ0) = 0
      rw [map_smul, hφ0E, smul_zero]
    · simp [ev, hφ0]
  let e : {φ : Module.Dual K V // φ v = 1 ∧ ∀ u : U, φ u = 0} ≃
      {φ : R.ker // ev φ = 1} :=
    { toFun := fun φ => ⟨⟨φ.1, by
          change R φ.1 = 0
          ext u
          exact φ.2.2 u⟩, φ.2.1⟩
      invFun := fun φ => ⟨φ.1.1, φ.2, by
          intro u
          have hu := φ.1.2
          change R φ.1.1 = 0 at hu
          have hu' := congrArg (fun z : Module.Dual K U => z u) hu
          change φ.1.1 (u : V) = 0 at hu'
          exact hu'⟩
      left_inv := by intro φ; rfl
      right_inv := by intro φ; rfl }
  have hcard : Nat.card {φ : R.ker // ev φ = 1} = Nat.card (LinearMap.ker ev) :=
    natCard_affine_fiber (K := K) (E := R.ker) ev hev 1
  have hR : Function.Surjective R := Subspace.dualRestrict_surjective
  have hRdim := LinearMap.finrank_range_add_finrank_ker (K := K) R
  have hRrange : LinearMap.range R = ⊤ := (LinearMap.range_eq_top).2 hR
  rw [hRrange] at hRdim
  have hev0 := LinearMap.finrank_range_add_finrank_ker (K := K) (evalAtNat (K := K) v)
  have hevRange : LinearMap.range (evalAtNat (K := K) v) = ⊤ :=
    (LinearMap.range_eq_top).2 (evalAtNat_surjective hv)
  rw [hevRange] at hev0
  have hevE := LinearMap.finrank_range_add_finrank_ker (K := K) (V := R.ker) (V₂ := K) ev
  have hevERange : LinearMap.range ev = ⊤ := (LinearMap.range_eq_top).2 hev
  rw [hevERange] at hevE
  have hdim : Module.finrank K (LinearMap.ker (evalAtNat (K := K) v)) =
      Module.finrank K (LinearMap.ker ev) + Module.finrank K U := by
    have hdual : Module.finrank K (Module.Dual K U) = Module.finrank K U :=
      Subspace.dual_finrank_eq
    simp only [finrank_top] at hRdim hev0 hevE
    omega
  have hfull : Nat.card {φ : Module.Dual K V // φ v = 1} = Nat.card (LinearMap.ker (evalAtNat (K := K) v)) := natCard_affine_fiber (K := K) (evalAtNat (K := K) v) (evalAtNat_surjective (K := K) hv) 1
  letI : AddCommGroup ev.ker := Submodule.addCommGroup (R := K) (M := R.ker) ev.ker
  rw [hfull, Nat.card_congr e, hcard]
  rw [Module.natCard_eq_pow_finrank (K := K) (V := (evalAtNat (K := K) v).ker),
    Module.natCard_eq_pow_finrank (K := K) (V := ev.ker), hdim, pow_add]
end Grassmann.EKL

