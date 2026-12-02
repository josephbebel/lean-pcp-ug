import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Analysis.Complex.Circle
import Grassmann.BilinearForms.JointRowReadout
import Grassmann.BilinearForms.Phase.Stability

/-!
# Linear algebra for the complete phase kernel

This file defines the complete phase kernel of a normalized phase cocycle (the subspace of
directions on which every phase is trivial) and proves the linear algebra used in the
complete phase-kernel theorem (Phase I in the outline of `Grassmann.BilinearForms.MainTheorem`):
phase separation gives kernel membership, a subspace of codimension at most one in `F₂^q`
contains a hyperplane `{t | ⟨v, t⟩ = 0}` with `v ≠ 0`, and an `F₂`-linear map that is
noninjective on every plane has rank at most one.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- In an `F₂`-module, a sum equal to zero forces equality of its two summands. -/
theorem eq_of_add_eq_zero_f2
    {V : Type*} [AddCommGroup V] [Module F2 V] {x y : V} (h : x + y = 0) :
    x = y := by
  have hy : y + y = 0 := by
    calc
      y + y = (2 : F2) • y := (two_smul F2 y).symm
      _ = (0 : F2) • y := by rw [show (2 : F2) = 0 by decide]
      _ = 0 := zero_smul F2 y
  calc
    x = x + (y + y) := by rw [hy, add_zero]
    _ = (x + y) + y := by abel
    _ = y := by rw [h, zero_add]

/-- The complete phase kernel `K^*` of a normalized phase cocycle `Ψ` (with `Ψ u 0 = 1` and the
cocycle identity): the subspace of directions `t` with `Ψ u t z = 1` for every `u` and `z`. -/
def completePhaseKernel
    {ι V : Type*} [AddCommGroup V] [Module F2 V]
    (Ψ : ι → V → V → Circle)
    (hzero : ∀ u z, Ψ u 0 z = 1)
    (hcocycle : ∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z) :
    Submodule F2 V where
  carrier := {t | ∀ u z, Ψ u t z = 1}
  zero_mem' := hzero
  add_mem' := by
    intro s t hs ht u z
    rw [hcocycle, hs, ht, one_mul]
  smul_mem' := by
    intro c t ht
    rcases f2_eq_zero_or_one c with hzeroScalar | honeScalar
    · rw [hzeroScalar, zero_smul]
      exact hzero
    · rw [honeScalar, one_smul]
      exact ht

/-- Phase separation gives complete-kernel membership. If every phase `Ψ u t` has degree at most
`d` and squared distance from `1` below `phaseSeparationThresholdSq d`, then `t` lies in the
complete phase kernel. Each `Ψ u t` is constant; the cocycle identity and `t + t = 0` force the
constant to be `1` or `-1`, and the separation threshold excludes `-1`. -/
theorem mem_completePhaseKernel_of_phaseSeparation
    {ι V : Type*} [Fintype V] [Nonempty V] [AddCommGroup V] [Module F2 V]
    (d : ℕ) (Ψ : ι → V → V → Circle)
    (hzero : ∀ u z, Ψ u 0 z = 1)
    (hcocycle : ∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z)
    (t : V) (hdegree : ∀ u, PhaseDegreeAtMost d (Ψ u t))
    (hclose : ∀ u,
      phaseL2DistanceSq (Ψ u t) (fun _ => 1) < phaseSeparationThresholdSq d) :
    t ∈ completePhaseKernel Ψ hzero hcocycle := by
  change ∀ u z, Ψ u t z = 1
  intro u z
  obtain ⟨c, hc⟩ := phaseDegreeAtMost_constant_of_close d (Ψ u t)
    (hdegree u) (hclose u)
  have htt : t + t = 0 := by
    rw [← two_nsmul t, ← Nat.cast_smul_eq_nsmul F2]
    rw [show ((2 : ℕ) : F2) = 0 by decide, zero_smul]
  have hcSquare : c * c = 1 := by
    have h := hcocycle u t t 0
    rw [htt, hzero, zero_add, hc] at h
    exact h.symm
  have hcSquareComplex : (c : ℂ) * (c : ℂ) = 1 :=
    congrArg Subtype.val hcSquare
  rcases mul_self_eq_one_iff.mp hcSquareComplex with hcOne | hcNeg
  · rw [congrFun hc z]
    apply Circle.coe_injective
    exact hcOne
  · have hcEqNeg : c = -1 := by
      apply Circle.coe_injective
      exact hcNeg
    have hsmall := hclose u
    rw [hc, hcEqNeg] at hsmall
    unfold phaseL2DistanceSq at hsmall
    rw [Probability.avg_const] at hsmall
    have hthreshold := phaseSeparationThresholdSq_le_two d
    norm_num at hsmall
    linarith

/-- A quotient by the kernel of a binary linear functional has dimension at most one. -/
theorem finrank_quotient_ker_binaryFunctional_le_one
    {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (v : V →ₗ[F2] F2) :
    Module.finrank F2 (V ⧸ LinearMap.ker v) ≤ 1 := by
  rw [v.quotKerEquivRange.finrank_eq]
  calc
    Module.finrank F2 (LinearMap.range v) ≤ Module.finrank F2 F2 :=
      (LinearMap.range v).finrank_le
    _ = 1 := by simp

/-- Any subspace containing the kernel of a functional `V → F₂` has codimension at most one. -/
theorem finrank_quotient_le_one_of_ker_le_binaryFunctional
    {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (K : Submodule F2 V) (v : V →ₗ[F2] F2) (hker : LinearMap.ker v ≤ K) :
    Module.finrank F2 (V ⧸ K) ≤ 1 := by
  have hkerFinrank :
      Module.finrank F2 (LinearMap.ker v) ≤ Module.finrank F2 K :=
    Submodule.finrank_mono hker
  have hKDimension := Submodule.finrank_quotient_add_finrank K
  have hkerDimension := Submodule.finrank_quotient_add_finrank (LinearMap.ker v)
  have hkerCodimension := finrank_quotient_ker_binaryFunctional_le_one v
  omega

/-- For `q > 0`, every subspace `K` of `F₂^q` of codimension at most one contains a hyperplane
`{t | ⟨v, t⟩ = 0}` with `v ≠ 0`. This turns the complete phase kernel into the column direction
used in the rounding step (Phase K). -/
theorem exists_nonzero_dotFunctional_kernel_le_of_finrank_quotient_le_one
    {q : ℕ} (hq : 0 < q) (K : Submodule F2 (Fin q → F2))
    (hcodimension : Module.finrank F2 ((Fin q → F2) ⧸ K) ≤ 1) :
    ∃ v : NonzeroVector q, LinearMap.ker (dotFunctional v.1) ≤ K := by
  by_cases hKtop : K = ⊤
  · let i : Fin q := ⟨0, hq⟩
    let v : Fin q → F2 := Pi.single i 1
    have hv : v ≠ 0 := by
      intro hvzero
      have hi := congrFun hvzero i
      simp [v] at hi
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [hKtop]
    exact le_top
  · have hAnnihilator : K.dualAnnihilator ≠ ⊥ := by
      exact fun h ↦ hKtop (Submodule.dualAnnihilator_eq_bot_iff.mp h)
    obtain ⟨phi, hphiK, hphiNe⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot hAnnihilator
    obtain ⟨v, hv⟩ := dotFunctional_surjective phi
    have hvNe : v ≠ 0 := by
      intro hvzero
      apply hphiNe
      rw [← hv, hvzero]
      ext x
      change (0 : Fin q → F2) ⬝ᵥ Pi.single x 1 = 0
      rw [dotProduct_comm, dotProduct_zero]
    have hKle : K ≤ LinearMap.ker phi := by
      intro x hx
      exact (Submodule.mem_dualAnnihilator phi).mp hphiK x hx
    have hKquotientPos : 0 < Module.finrank F2 ((Fin q → F2) ⧸ K) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      by_contra hnone
      push Not at hnone
      apply hKtop
      apply top_unique
      intro x hx
      exact (Submodule.Quotient.mk_eq_zero K).mp (hnone (Submodule.Quotient.mk x))
    have hKquotient : Module.finrank F2 ((Fin q → F2) ⧸ K) = 1 := by
      omega
    have hphiSurjective : Function.Surjective phi :=
      LinearMap.surjective_of_ne_zero hphiNe
    have hkerQuotient :
        Module.finrank F2 ((Fin q → F2) ⧸ LinearMap.ker phi) = 1 := by
      rw [phi.quotKerEquivRange.finrank_eq]
      have hrange : LinearMap.range phi = ⊤ := LinearMap.range_eq_top.mpr hphiSurjective
      rw [hrange]
      simp
    have hKdimension := Submodule.finrank_quotient_add_finrank K
    have hkerDimension := Submodule.finrank_quotient_add_finrank (LinearMap.ker phi)
    have hfinrank : Module.finrank F2 K = Module.finrank F2 (LinearMap.ker phi) := by
      omega
    have hker : LinearMap.ker phi = K :=
      (Submodule.eq_of_le_of_finrank_eq hKle hfinrank).symm
    refine ⟨⟨v, hvNe⟩, ?_⟩
    rw [hv, hker]

/-- An `F₂`-linear map `E` such that, for all `x, y`, one of `E x`, `E y`, `E (x + y)` vanishes,
has rank at most one. -/
theorem finrank_range_le_one_of_plane_kernel
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module F2 X] [Module F2 Y]
    [FiniteDimensional F2 X] (E : X →ₗ[F2] Y)
    (hplane : ∀ x y, E x = 0 ∨ E y = 0 ∨ E (x + y) = 0) :
    Module.finrank F2 (LinearMap.range E) ≤ 1 := by
  apply finrank_le_one_iff.mpr
  by_cases hex : ∃ x, E x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hex
    let v₀ : LinearMap.range E := ⟨E x₀, LinearMap.mem_range_self E x₀⟩
    refine ⟨v₀, ?_⟩
    intro w
    obtain ⟨y, hy⟩ := w.2
    rcases hplane x₀ y with hxzero | hyzero | hsum
    · exact False.elim (hx₀ hxzero)
    · refine ⟨0, ?_⟩
      apply Subtype.ext
      simp [hy.symm, hyzero]
    · refine ⟨1, ?_⟩
      apply Subtype.ext
      simp only [one_smul]
      change E x₀ = w.1
      rw [← hy]
      apply eq_of_add_eq_zero_f2
      rw [← map_add]
      exact hsum
  · push Not at hex
    refine ⟨0, ?_⟩
    intro w
    obtain ⟨y, hy⟩ := w.2
    refine ⟨0, ?_⟩
    apply Subtype.ext
    simp [hy.symm, hex y]

/-- An `F₂`-linear map that is noninjective on every plane, in the sense that for all `x, y` some
nontrivial combination `a • x + b • y` lies in its kernel, has rank at most one. -/
theorem finrank_range_le_one_of_every_plane_noninjective
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module F2 X] [Module F2 Y]
    [FiniteDimensional F2 X] (E : X →ₗ[F2] Y)
    (hplane : ∀ x y, ∃ a b : F2,
      (a ≠ 0 ∨ b ≠ 0) ∧ E (a • x + b • y) = 0) :
    Module.finrank F2 (LinearMap.range E) ≤ 1 := by
  apply finrank_range_le_one_of_plane_kernel E
  intro x y
  obtain ⟨a, b, hab, hkernel⟩ := hplane x y
  rcases f2_eq_zero_or_one a with ha | ha <;> rcases f2_eq_zero_or_one b with hb | hb
  · exact False.elim (hab.elim (fun h => h ha) (fun h => h hb))
  · right
    left
    simpa [ha, hb] using hkernel
  · left
    simpa [ha, hb] using hkernel
  · right
    right
    simpa [ha, hb] using hkernel

end
end Grassmann.BilinearForms
