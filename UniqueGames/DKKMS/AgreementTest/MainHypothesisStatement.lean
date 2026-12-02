import UniqueGames.DKKMS.AgreementTest.Occurrence

/-!
# The statement of the DKKMS main hypothesis

This file states the Grassmann agreement hypothesis of Dinur–Khot–Kindler–Minzer–Safra (DKKMS),
*Towards a proof of the 2-to-1 Games Conjecture?*, §3.3, as `MainHypothesis`.

`UniqueGames.BKS.mainHypothesis` proves it, from the Grassmann expansion theorem of
Khot–Minzer–Safra and the shortcode argument of Barak–Kothari–Steurer. The statement has its own
module because that proof imports only part of the DKKMS formalization, while
`UniqueGames.DKKMS.AgreementTest.Hypothesis` imports the proof.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

/-- **The main hypothesis of DKKMS (§3.3).** For every `δ > 0` there are `r, q` and `C > 0` such
that, for all large enough `ℓ` and then all large enough `n`, every assignment for `Gr(X,ℓ)` with
`agr(F) ≥ δ` admits a zoom-in `Q` of dimension `q` and a zoom-out `W ⊇ Q` of codimension `r`
carrying a linear function that `F` agrees with on a `C` fraction of the window. -/
def MainHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r q : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V],
      Module.finrank F2 V = n →
      ∀ F : Assignment ell V, δ ≤ agr F →
        ∃ Q W : Submodule F2 V, Q ≤ W ∧
          Module.finrank F2 Q = q ∧ Module.finrank F2 W = n - r ∧
          ∃ g : LocalFun W, C ≤ agrWith F Q ⟨W, g⟩

end UniqueGames.DKKMS

end
