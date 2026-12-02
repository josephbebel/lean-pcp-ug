import Grassmann.MZ.Definitions
import Grassmann.MZ.Transfer

/-!
# Minzer–Zheng: transferring Grassmann pseudorandomness to the bilinear scheme

Source: D. Minzer, K. C. Zheng (MZ), *Near optimal alphabet-soundness tradeoff PCPs* (arXiv
2404.07441).

The main result is Lemma A.18 of Minzer–Zheng, which Fei–Minzer–Wang, *On the Hardness of 4-to-1
Games with Perfect Completeness* (ECCC TR26-179), cites in Appendix D as Lemma D.3:

> If `𝓛 ⊆ Grass_q(n, 2ℓ)` is `(r, ε)`-pseudo-random, then `F` defined from `𝓛` is
> `(r, 2ε)`-pseudo-random.

Here `F` is `colIndicator`: the indicator of the full-rank matrices whose column space lies
in `𝓛`.

Unlike Theorem 69 of Ellis–Kindler–Lifshitz (EKL), *An analogue of Bonami's lemma for functions on
spaces of linear maps*, Lemma A.18 is elementary: its only input is Lemma A.17, a basis-invariance
and linear-algebra argument. No Fourier analysis and no hypercontractivity are involved.

## Conventions

* MZ's `(r, ε)`-pseudo-randomness for a family of subspaces asks `μ_{Q,W}(𝓛) ≤ ε` for all
  `Q ⊆ W` with `dim(Q) + codim(W) ≤ r` (`IsPseudorandomFamily`).
* Definition D.1 of TR26-179 instead fixes `dim(Q) = q` *and* `codim(W) = q`
  (`IsPseudorandomFamilyTR`). This does not directly give the condition for all pairs with
  `dim(Q) + codim(W) ≤ 2q`, such as `(2q, 0)`. The flag refinement that relates the two is proved
  in `Hardness.FourToOne.AppendixD.TwoSidedBudget`, and the resulting theorem for Definition D.2
  is `Grassmann.MZ.lemmaD3` in the module `Grassmann.MZ.TR26179`; it is separate from Lemma A.18
  below.
* We use the matrix model of `𝓛(V, W)` from `Grassmann.EKL.Definitions`, so the two
  components share the `zoomSet` / `IsPseudorandomFun` definitions and `Grassmann.MZ.lemmaD3`
  composes directly with `Grassmann.EKL.lemmaD5`.
-/

noncomputable section

namespace Grassmann.MZ

open Finset EKL

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]


/-! ## Lemma A.18 -/

/-- **Lemma A.18 of Minzer–Zheng.** Let `r ≤ l`, `l + r ≤ n`, and let `𝓛` be a family of
`l`-dimensional subspaces that is `(r, ε)`-pseudorandom (`IsPseudorandomFamily`). Then
`colIndicator l 𝓛` is `(r, 2ε)`-pseudorandom on the bilinear scheme.

The conclusion is stated as `Grassmann.EKL.IsRestrictionGlobal`, which for a `{0,1}`-valued
function is exactly MZ's `(r, 2ε)`-pseudo-randomness for functions on the bilinear scheme. -/
theorem lemmaA18 {n l r : ℕ} {ε : ℝ} (hl : r ≤ l) (hn : l + r ≤ n)
    (𝓛 : Set (Submodule K (Fin n → K))) (h𝓛 : ∀ L ∈ 𝓛, Module.finrank K L = l)
    (h : IsPseudorandomFamily n l r ε 𝓛) :
    EKL.IsRestrictionGlobal r (2 * ε) (colIndicator l 𝓛) := by
  by_cases hrl : r = l
  · subst r
    by_cases hne : 𝓛.Nonempty
    · have hε : 1 ≤ ε := by
        obtain ⟨L, hL⟩ := hne
        have hsingleton : grInterval l L ⊤ = {L} := by
          ext L'
          simp only [grInterval, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hdim, hle, _⟩
            exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, h𝓛 L hL])).symm
          · intro heq
            subst L'
            exact ⟨h𝓛 L hL, le_rfl, le_top⟩
        have hh := h L ⊤ l 0 (by omega) (h𝓛 L hL) (by simp) le_top
        unfold zoomMeasure at hh
        rw [hsingleton] at hh
        unfold avgOn at hh
        simp only [Finset.sum_singleton, hL, ite_true, Finset.card_singleton,
          Nat.cast_one, div_one] at hh
        exact hh
      intro i j hij U V X Y
      by_cases hs : (EKL.zoomSet U V X Y).Nonempty
      · intro hsne
        have hsum : ∑ M ∈ EKL.zoomSet U V X Y,
            colIndicator l 𝓛 M ^ 2 ≤
            ∑ _M ∈ EKL.zoomSet U V X Y, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro M hM
          rcases colIndicator_mem_zero_one l 𝓛 M with hM0 | hM1
          · simp [hM0]
          · simp [hM1]
        unfold EKL.avgOn
        apply (div_le_iff₀ (by exact_mod_cast hsne.card_pos)).2
        calc
          ∑ x ∈ EKL.zoomSet U V X Y, colIndicator l 𝓛 x ^ 2 ≤
              ∑ _x ∈ EKL.zoomSet U V X Y, (1 : ℝ) := hsum
          _ = (EKL.zoomSet U V X Y).card := by simp
          _ ≤ (2 * ε) * (EKL.zoomSet U V X Y).card := by
            have htwo : (1 : ℝ) ≤ 2 * ε := by nlinarith
            simpa only [one_mul] using
              (mul_le_mul_of_nonneg_right htwo (show (0 : ℝ) ≤ _ by positivity))
      · intro hsne
        have hempty : EKL.zoomSet U V X Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        exact (hs hsne).elim
    · intro i j hij U V X Y _
      have hLempty : 𝓛 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst 𝓛
      have hzero := h ⊥ (⊤ : Submodule K (Fin n → K)) 0 0 (by omega)
        (by simp) (by simp) bot_le
      have hε0 : 0 ≤ ε := by simpa [zoomMeasure, avgOn] using hzero
      simp [colIndicator, avgOn]
      linarith
  · intro i j hij U V X Y hne
    obtain ⟨M₀, hM₀⟩ := hne
    obtain ⟨a, B, hai, hB, hspan, hzoom⟩ :=
      exists_independent_source_replacement U V X Y M₀
        (Finset.mem_filter.mp hM₀).2.1
    have haL : a ≤ l := by omega
    obtain ⟨b, hlform⟩ := Nat.exists_eq_add_of_le haL
    subst l
    rw [hzoom]
    exact independent_source_restriction_bound 𝓛 h (by omega) (by omega)
      B (M₀ * B) X Y hB (by rw [← hzoom]; exact ⟨M₀, hM₀⟩)

end Grassmann.MZ

end
