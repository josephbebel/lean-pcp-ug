import PCP.RazSafra.Claim3
import PCP.Polynomial.SchwartzZippel

/-!
# Polynomials vanishing on parallel hyperplanes

A polynomial function on `F^m` that is nonzero somewhere vanishes identically on at most
`totalDegree` of the parallel affine hyperplanes `{x | L x = c}` of a nonzero linear form `L`.
This count is used for the hyperplane-flat counting in `PCP.RazSafra.Consolidation.Basic`.

The proof restricts the polynomial to a line through a nonvanishing point, transversal to the
hyperplanes. The restriction is a nonzero univariate polynomial (it is nonzero at the base
parameter), each hyperplane on which `f` vanishes meets the line in exactly one parameter, which
is a root, and distinct hyperplanes give distinct parameters. No field-size hypothesis is needed.
-/

namespace PCP.RazSafra
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {m : ℕ}

/--
**Slice-vanishing offset count.**  If `f` is nonzero at some point and
`L v ≠ 0`, then at most `f.totalDegree` offsets `c` have `f` vanishing
identically on the affine fiber `{x | L x = c}`.
-/
theorem card_vanishing_offsets_le
    {f : MvPolynomial (Fin m) F} {x₀ : Fin m → F}
    (hx₀ : MvPolynomial.eval x₀ f ≠ 0)
    {L : (Fin m → F) →ₗ[F] F} {v : Fin m → F} (hv : L v ≠ 0) :
    ((Finset.univ : Finset F).filter
        (fun c => ∀ x : Fin m → F, L x = c → MvPolynomial.eval x f = 0)).card ≤
      f.totalDegree := by
  classical
  set ℓ : AffLine F m := ⟨x₀, v⟩ with hℓ
  set p : Polynomial F := restrictToLine f ℓ with hp
  have hpointAt : ∀ t : F, L (ℓ.pointAt t) = L x₀ + t * L v := by
    intro t
    have hpt : ℓ.pointAt t = x₀ + t • v := by
      funext i
      simp [AffLine.pointAt, hℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hpt, map_add, map_smul, smul_eq_mul]
  have hp0 : p.eval 0 ≠ 0 := by
    rw [hp, restrictToLine_eval]
    have hbase : ℓ.pointAt 0 = x₀ := by
      funext i
      simp [AffLine.pointAt, hℓ]
    rwa [hbase]
  have hpne : p ≠ 0 := by
    intro h
    apply hp0
    rw [h]
    simp
  have hcard :
      ((Finset.univ : Finset F).filter
          (fun c => ∀ x : Fin m → F, L x = c → MvPolynomial.eval x f = 0)).card ≤
        ((Finset.univ : Finset F).filter
          (fun t : F => Polynomial.eval t p = 0)).card := by
    refine Finset.card_le_card_of_injOn (fun c => (c - L x₀) / (L v)) ?_ ?_
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hc ⊢
      rw [restrictToLine_eval]
      apply hc
      rw [hpointAt]
      field_simp
      ring
    · intro c₁ _h₁ c₂ _h₂ heq
      have hmul := congrArg (fun t : F => t * L v) heq
      simp only at hmul
      rw [div_mul_cancel₀ _ hv, div_mul_cancel₀ _ hv] at hmul
      exact sub_left_inj.mp hmul
  refine hcard.trans ?_
  exact (PCP.polynomial_rootSet_card_le_natDegree p hpne).trans
    (restrictToLine_natDegree_le f ℓ)

/--
The offset count of `card_vanishing_offsets_le` for any nonzero linear form `L`: a nonzero
`L` takes a nonzero value at some vector.
-/
theorem card_vanishing_offsets_le_of_ne_zero
    {f : MvPolynomial (Fin m) F} {x₀ : Fin m → F}
    (hx₀ : MvPolynomial.eval x₀ f ≠ 0)
    {L : (Fin m → F) →ₗ[F] F} (hL : L ≠ 0) :
    ((Finset.univ : Finset F).filter
        (fun c => ∀ x : Fin m → F, L x = c → MvPolynomial.eval x f = 0)).card ≤
      f.totalDegree := by
  obtain ⟨v, hv⟩ : ∃ v : Fin m → F, L v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hL (LinearMap.ext fun v => by simp [hcon v])
  exact card_vanishing_offsets_le hx₀ hv

end

end
end PCP.RazSafra
