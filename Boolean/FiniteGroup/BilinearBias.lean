import Boolean.FiniteGroup.Cayley
import Mathlib.Data.Fintype.Card

/-!
# Bilinear bias and rank over `F₂`

* For a linear functional `ℓ : V →ₗ[F2] F2`, the character
  `v ↦ signF2 (ℓ v) ∈ {±1}` has total sum `|V|` if `ℓ = 0` and `0` otherwise.
* For a bilinear map `β : U →ₗ[F2] V →ₗ[F2] F2`, the average bias

`𝔼_{u,v}[signF2 (β u v)]`

equals `|ker β| / |U|`.

This is the algebraic core behind the familiar identity
`𝔼 (-1)^{uᵀ M v} = 2^{-rank(M)}`.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

section LinearChar

variable {V : Type*} [AddCommGroup V] [Fintype V] [Module F2 V]

/-- The `{±1}`-valued character associated to a linear functional `ℓ : V →ₗ[F2] F2`. -/
noncomputable def _root_.Boolean.chiLin (ℓ : V →ₗ[F2] F2) : V → ℝ :=
  fun v => signF2 (ℓ v)

omit [Fintype V] in
lemma _root_.Boolean.chiLin_add (ℓ : V →ₗ[F2] F2) (v w : V) :
    chiLin ℓ (v + w) = chiLin ℓ v * chiLin ℓ w := by
  -- Reduce to `signF2_add` and linearity of `ℓ`.
  simpa [chiLin, map_add] using (signF2_add (a := ℓ v) (b := ℓ w))

lemma _root_.Boolean.exists_apply_ne_zero_of_ne_zero (ℓ : V →ₗ[F2] F2) (hℓ : ℓ ≠ 0) :
    ∃ v : V, ℓ v ≠ 0 := by
  classical
  by_contra h
  apply hℓ
  ext v
  have : ¬ ℓ v ≠ 0 := by
    intro hv
    exact h ⟨v, hv⟩
  exact not_ne_iff.mp this

omit [Fintype V] in
lemma _root_.Boolean.chiLin_eq_neg_one_of_apply_ne_zero {ℓ : V →ₗ[F2] F2} {v : V} (hv : ℓ v ≠ 0) :
    chiLin ℓ v = (-1 : ℝ) := by
  have : ℓ v = (1 : F2) := by
    rcases zmod2_eq_zero_or_one (ℓ v) with h0 | h1
    · exact (False.elim (hv h0))
    · exact h1
  simp only [chiLin, signF2, this, one_ne_zero, ↓reduceIte]

lemma _root_.Boolean.sum_chiLin_eq_zero_of_ne_zero (ℓ : V →ₗ[F2] F2) (hℓ : ℓ ≠ 0) :
    (∑ v : V, chiLin ℓ v) = 0 := by
  classical
  rcases exists_apply_ne_zero_of_ne_zero (ℓ := ℓ) hℓ with ⟨v₀, hv₀⟩
  have hv₀sign : chiLin ℓ v₀ = (-1 : ℝ) :=
    chiLin_eq_neg_one_of_apply_ne_zero (ℓ := ℓ) (v := v₀) hv₀
  let S : ℝ := ∑ v : V, chiLin ℓ v
  have hshift : S = ∑ v : V, chiLin ℓ (v + v₀) := by
    have := (Equiv.sum_comp (Equiv.addRight v₀) (g := fun v : V => chiLin ℓ v)).symm
    simpa [S] using this
  have hmul :
      (∑ v : V, chiLin ℓ (v + v₀))
        =
      (chiLin ℓ v₀) * (∑ v : V, chiLin ℓ v) := by
    have hpoint : (fun v : V => chiLin ℓ (v + v₀)) = fun v : V => chiLin ℓ v * chiLin ℓ v₀ := by
      funext v
      simpa using (chiLin_add (ℓ := ℓ) (v := v) (w := v₀))
    calc
      (∑ v : V, chiLin ℓ (v + v₀))
          =
        ∑ v : V, chiLin ℓ v * chiLin ℓ v₀ := by
          simp [hpoint]
      _ =
        (∑ v : V, chiLin ℓ v) * chiLin ℓ v₀ := by
          simpa using
            (Finset.sum_mul (s := (Finset.univ : Finset V))
              (f := fun v : V => chiLin ℓ v) (a := chiLin ℓ v₀)).symm
      _ = (chiLin ℓ v₀) * (∑ v : V, chiLin ℓ v) := by
          simp [mul_comm]
  have : S = (chiLin ℓ v₀) * S := by
    simpa [S] using (hshift.trans (hmul.trans rfl))
  have hneg : S = -S := by
    -- `χ(v₀) = -1` gives `S = (-1) * S = -S`.
    simpa [hv₀sign] using this
  have h0 : S + S = 0 := (eq_neg_iff_add_eq_zero).1 hneg
  have hmul0 : (2 : ℝ) * S = 0 := by simpa [two_mul] using h0
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have : S = 0 := (mul_eq_zero.mp hmul0).resolve_left htwo
  simpa [S] using this

lemma _root_.Boolean.sum_chiLin (ℓ : V →ₗ[F2] F2) [Decidable (ℓ = 0)] :
    (∑ v : V, chiLin ℓ v) = if ℓ = 0 then (Fintype.card V : ℝ) else 0 := by
  classical
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp [chiLin, signF2]
  · have := sum_chiLin_eq_zero_of_ne_zero (ℓ := ℓ) hℓ
    simp [hℓ, this]

end LinearChar

section Bilinear

variable {U V : Type*}
variable [AddCommGroup U] [Fintype U] [Module F2 U]
variable [AddCommGroup V] [Fintype V] [Module F2 V]

/-- The `{±1}`-valued character associated to a bilinear map `β(u,v)`. -/
noncomputable def _root_.Boolean.chiBilin (β : U →ₗ[F2] V →ₗ[F2] F2) (u : U) (v : V) : ℝ :=
  signF2 (β u v)

/-- The average bilinear bias `𝔼_{u,v}[χ(β(u,v))]` under uniform `u,v`. -/
noncomputable def _root_.Boolean.bilinBias (β : U →ₗ[F2] V →ₗ[F2] F2) : ℝ :=
  avg (fun u : U => avg (fun v : V => chiBilin β u v))

omit [Fintype U] in
lemma _root_.Boolean.avg_chiBilin_eq_indicator (β : U →ₗ[F2] V →ₗ[F2] F2) (u : U) [Decidable (β u = 0)] :
    avg (fun v : V => chiBilin β u v) = if β u = 0 then (1 : ℝ) else 0 := by
  classical
  -- Expand the average in terms of a sum, and use the linear-character sum lemma.
  unfold Boolean.avg Probability.avg chiBilin
  have hcard0 : (Fintype.card V : ℝ) ≠ 0 := by
    have : Fintype.card V ≠ 0 := Fintype.card_ne_zero (α := V)
    exact_mod_cast this
  -- `∑ signF2(β u v) = if β u = 0 then |V| else 0`.
  have hsum :
      (∑ v : V, signF2 ((β u) v))
        =
      if β u = 0 then (Fintype.card V : ℝ) else 0 := by
    simpa [chiLin] using (sum_chiLin (V := V) (ℓ := β u))
  by_cases hu : β u = 0
  · simp only [signF2, hu, LinearMap.zero_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ne_eq, hcard0, not_false_eq_true, div_self]
  · simp only [hsum, hu, ↓reduceIte, zero_div]

/-- `𝔼_{u,v}[(-1)^{β(u,v)}] = |{u | β u = 0}| / |U|`. -/
theorem _root_.Boolean.bilinBias_eq_card_subtype_div (β : U →ₗ[F2] V →ₗ[F2] F2)
    [DecidablePred (fun u : U => β u = 0)] :
    bilinBias (U := U) (V := V) β
      =
    (Fintype.card {u : U // β u = 0} : ℝ) / (Fintype.card U : ℝ) := by
  classical
  -- Reduce `bilinBias` to an indicator average over the kernel.
  have hbias :
      bilinBias (U := U) (V := V) β
        =
      avg (fun u : U => if β u = 0 then (1 : ℝ) else 0) := by
    unfold bilinBias
    simp [avg_chiBilin_eq_indicator (β := β)]
  -- Compute the indicator average via `Probability.avg_dite_indicator`.
  have hind :
      avg (fun u : U => if β u = 0 then (1 : ℝ) else 0)
        =
      (Finset.card ((Finset.univ : Finset U).filter fun u : U => β u = 0) : ℝ) /
        (Fintype.card U : ℝ) := by
    simpa [Boolean.avg] using
      (Probability.avg_dite_indicator (α := U) (P := fun u : U => β u = 0))
  -- Identify the filter-card with the subtype-card.
  have hcard :
      (Finset.card ((Finset.univ : Finset U).filter fun u : U => β u = 0) : ℝ)
        =
      (Fintype.card {u : U // β u = 0} : ℝ) := by
    have : Fintype.card {u : U // β u = 0} =
        ((Finset.univ : Finset U).filter fun u : U => β u = 0).card := by
      simpa using (Fintype.card_subtype (p := fun u : U => β u = 0))
    exact_mod_cast this.symm
  calc
    bilinBias (U := U) (V := V) β
        =
      avg (fun u : U => if β u = 0 then (1 : ℝ) else 0) := hbias
    _ =
      (Finset.card ((Finset.univ : Finset U).filter fun u : U => β u = 0) : ℝ) /
        (Fintype.card U : ℝ) := hind
    _ = (Fintype.card {u : U // β u = 0} : ℝ) / (Fintype.card U : ℝ) := by
      simp [hcard]

/-- The average bilinear bias is the kernel density: `𝔼_{u,v}[(-1)^{β(u,v)}] = |ker β| / |U|`. -/
theorem _root_.Boolean.bilinBias_eq_card_ker_div (β : U →ₗ[F2] V →ₗ[F2] F2) [Fintype ↥(LinearMap.ker β)] :
    bilinBias (U := U) (V := V) β
      =
    (Fintype.card (LinearMap.ker β) : ℝ) / (Fintype.card U : ℝ) := by
  -- `↥(ker β)` is definitional to `{u // β u = 0}`.
  classical
  simpa [LinearMap.mem_ker] using (bilinBias_eq_card_subtype_div (U := U) (V := V) β)

end Bilinear

end

end
end UniqueGames
