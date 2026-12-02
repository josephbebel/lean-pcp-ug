import Hardness.ThreeLin.Regular.Expander
import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
import CslibFrontier.Foundations.Combinatorics.Expander.Loops

namespace Hardness.ThreeLin.Regular

/-- A Frontier rotation family with a uniform spectral gap supplies the cuts used by the
regularizer. The rotation itself is preserved. -/
noncomputable def ExpanderFamily.ofFrontier {d : ℕ} (hd : 0 < d)
    (G : ∀ n : ℕ, Cslib.RotationMap (Fin n) (Fin d))
    {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hG : ∀ n, (G n).spectralExpansion ≤ μ) : ExpanderFamily where
  degree := d
  degree_pos := hd
  rot n := (G n).rot
  rot_involutive n := (G n).rot_involutive
  lam := μ
  lam_nonneg := hμ₀
  lam_lt_one := hμ₁
  expansion n T hT := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    have hn : 1 < n := by have := hne.card_pos; omega
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    have hcheeger := Cslib.RotationMap.le_edgeExpansion_of_spectralExpansion_le (hG n)
    have hcut := (G n).edgeExpansion_mul_card_le (S := T) (by simpa using hT)
    have hEq : (G n).interedges T Tᶜ = Finset.univ.filter (fun p : Fin n × Fin d =>
        p.1 ∈ T ∧ ((G n).rot p).1 ∈ Tᶜ) := by
      ext p
      simp [Cslib.RotationMap.mem_interedges, Cslib.RotationMap.neighbor]
    rw [hEq] at hcut
    simp only [Fintype.card_fin] at hcheeger
    calc
      _ = (d * (1 - μ) / 2) * T.card := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcheeger (Nat.cast_nonneg _)).trans hcut

/-- Numbering a Frontier family's finite label type preserves its spectral gap. -/
noncomputable def ExpanderFamily.ofFrontierLabels {D : Type} [Fintype D] {d : ℕ}
    (hd : 0 < d) (label : D ≃ Fin d) (G : ∀ n : ℕ, Cslib.RotationMap (Fin n) D)
    {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hG : ∀ n, (G n).spectralExpansion ≤ μ) : ExpanderFamily :=
  ofFrontier hd (fun n => (G n).relabel label) hμ₀ hμ₁ (fun n => by simpa using hG n)

end Hardness.ThreeLin.Regular
