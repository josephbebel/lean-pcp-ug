import UniqueGames.DKKMS.AgreementTest.Occurrence
import UniqueGames.DKKMS.AgreementTest.GlobalAgreement
import UniqueGames.KMS.Grassmann.Agreement

/-!
# The agreement test with small intersection

The first lemma of Section 3 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the
2-to-1 Games Conjecture?* ("Agreement test with intersection size `t = ℓ/10`"): a table on
`ℓ`-spaces that passes the agreement test at intersection dimension `ℓ/10` with probability `δ`
agrees with a global linear function on a `δ³/300` fraction of `ℓ`-spaces
(`agreement_smallIntersection`).

The proof follows the paper's derivation from the Khot–Minzer–Safra (KMS) `ℓ`-space versus
`t`-space test (KMS Theorem D.1, `UniqueGames.KMS.agreement_ellVsT`): restricting a best
`ℓ`-space through each `t`-space gives a `t`-space table whose value in the KMS test is at least
the DKKMS agreement (`exists_ellVsTAssignment_value_ge_agrT`). The result does not use the
Grassmann agreement hypothesis.

## Implementation notes

The lemma has its own module so that `UniqueGames.DKKMS.ListDecoding.AgreementList` can use it
without importing `UniqueGames.DKKMS.AgreementTest.Hypothesis`, which itself imports the
list-decoding modules.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-- A nonempty finite-set average is attained or exceeded at some member. -/
theorem exists_mem_avgOn_le {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) (f : α → ℝ) : ∃ x ∈ s, Probability.avgOn s f ≤ f x := by
  classical
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s f hs
  refine ⟨x, hx, ?_⟩
  unfold Probability.avgOn
  rw [dite_eq_right (Finset.card_ne_zero.mpr hs)]
  have hsum : (∑ y ∈ s, f y) ≤ ∑ _y ∈ s, f x := by
    apply Finset.sum_le_sum
    intro y hy
    exact hmax y hy
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  exact (div_le_iff₀ hcard).2 (by simpa [mul_comm] using hsum)

/-- The DKKMS agreement test reduces to the KMS `ℓ`-space versus `t`-space test without loss: for
`t ≤ ℓ ≤ dim V`, some `t`-space table `A` has `agrT F t ≤ KMS.ellVsTValue F A`. -/
theorem exists_ellVsTAssignment_value_ge_agrT [Finite V] [Module.Finite F2 V]
    {ell t : ℕ} (F : Assignment ell V) (ht : t ≤ ell)
    (hell : ell ≤ Module.finrank F2 V) :
    ∃ A : Assignment t V, agrT F t ≤ KMS.ellVsTValue F A := by
  classical
  have hchoose : ∀ B : GrVertex t V,
      ∃ L ∈ zoom ell (B : Submodule F2 V) ⊤,
        Probability.avgOn (zoom ell (B : Submodule F2 V) ⊤) (fun L₁ =>
          Probability.avgOn (zoom ell (B : Submodule F2 V) ⊤) fun L₂ =>
            agreeOn F (B : Submodule F2 V) L₁ L₂) ≤
          Probability.avgOn (zoom ell (B : Submodule F2 V) ⊤) fun L₂ =>
            agreeOn F (B : Submodule F2 V) L L₂ := by
    intro B
    have hz : (zoom ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).Nonempty :=
      zoom_nonempty le_top (B.2.le.trans ht) (by simpa using hell)
    exact exists_mem_avgOn_le hz _
  choose chosen hchosen hmax using hchoose
  let A : Assignment t V := fun B =>
    resLE (mem_zoom.1 (hchosen B)).1 (F (chosen B))
  refine ⟨A, ?_⟩
  unfold agrT KMS.ellVsTValue
  apply Probability.avg_le_avg
  intro B
  apply le_trans (hmax B)
  apply le_of_eq
  apply congrArg (Probability.avgOn (zoom ell (B : Submodule F2 V) ⊤))
  funext L
  by_cases hL : L ∈ zoom ell (B : Submodule F2 V) ⊤
  · have hBL := (mem_zoom.1 hL).1
    have hBC := (mem_zoom.1 (hchosen B)).1
    unfold KMS.ellVsTConsistent agreeOn
    rw [dite_eq_left hBL, dite_eq_left ⟨hBC, hBL⟩]
  · unfold KMS.ellVsTConsistent agreeOn
    by_cases hBL : (B : Submodule F2 V) ≤ (L : Submodule F2 V)
    · rw [dite_eq_left hBL, dite_eq_left ⟨(mem_zoom.1 (hchosen B)).1, hBL⟩]
    · rw [dite_eq_right hBL, dite_eq_right]
      exact fun h => hBL h.2

/-! ## The agreement test with small intersection -/

/-- **DKKMS Section 3, agreement test with intersection size `t = ℓ/10`.**  For every `δ > 0`
there is `ℓ₀` such that for `ℓ ≥ ℓ₀` and `2ℓ ≤ dim V`, a table `F` with `δ ≤ agrT F (ℓ/10)`
agrees with some global linear function `g` on a `δ³/300` fraction of all `ℓ`-spaces. The
threshold `ℓ₀` is not in the printed statement; it comes from KMS Theorem D.1. -/
theorem agreement_smallIntersection :
    ∀ δ : ℝ, 0 < δ → ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
        2 * ell ≤ Module.finrank F2 V →
          ∀ F : Assignment ell V, δ ≤ agrT F (ell / 10) →
            ∃ g : V →ₗ[F2] F2, δ ^ 3 / 300 ≤ globalAgreement F g := by
  intro δ hδ
  obtain ⟨ell₀, hKMS⟩ := KMS.agreement_ellVsT δ hδ
  refine ⟨ell₀, ?_⟩
  intro ell hell V _ _ _ _ hdim F hagr
  have hellDim : ell ≤ Module.finrank F2 V := by omega
  obtain ⟨A, hA⟩ := exists_ellVsTAssignment_value_ge_agrT F
    (Nat.div_le_self ell 10) hellDim
  exact hKMS ell hell V hdim F A (hagr.trans hA)

end UniqueGames.DKKMS
