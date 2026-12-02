import UniqueGames.DKKMS.AgreementTest.QListThreshold
import UniqueGames.DKKMS.AgreementTest.MainHypothesisStatement
import UniqueGames.DKKMS.AgreementTest.SmallIntersection
import UniqueGames.DKKMS.ListDecoding.AgreementList
import UniqueGames.DKKMS.AgreementTest.CorrMain
import UniqueGames.BKS.MainHypothesis

/-!
# DKKMS Sections 3.3–3.5: the main hypothesis and the main lemmas

This file assembles the inputs to the soundness proof of Dinur–Khot–Kindler–Minzer–Safra (DKKMS),
*Towards a proof of the 2-to-1 Games Conjecture?*, Section 3:

* `mainHypothesis`: the main hypothesis of §3.3, proved in `UniqueGames.BKS.mainHypothesis` from
  the Grassmann expansion theorem of Khot–Minzer–Safra and the shortcode argument of
  Barak–Kothari–Steurer;
* `exists_many_good_zoomIns`: the lemma of §3.3 giving a positive density of good zoom-ins;
* `card_qList_le`: the `Q`-relative list size bound, proved in
  `UniqueGames.DKKMS.card_qList_le_of_le_one` by erasure and a two-threshold list bound;
* `qList_nonempty_and_small`: the first main lemma of §3.5, combining the two, with both
  conclusions restricted to zoom-outs of codimension at most `r` and a positive density
  function `α`.

The ordinary list size bound of §3.4 is `UniqueGames.DKKMS.card_mList_le`, and the second main
lemma of §3.5 (maximal pairs respect the side condition) is
`UniqueGames.DKKMS.maximal_respects_sideCondition`. The latter requires `Q ⊓ sc.H = ⊥`; without it
the claim is false, as shown in `UniqueGames.DKKMS.TestSide.Counterexample`. The list arguments
use the agreement lemma for small intersections of
`UniqueGames.DKKMS.AgreementTest.SmallIntersection`, derived from
`UniqueGames.KMS.agreement_ellVsT`.

The ambient `F₂`-space is quantified in `Type`; since the statements are invariant under linear
isomorphisms and every finite-dimensional space is isomorphic to a coordinate space, this loses
no generality.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open ConstantRegime Grassmann.Pseudorandom

/-! ## The main hypothesis -/

-- `MainHypothesis` itself is stated in `UniqueGames.DKKMS.AgreementTest.MainHypothesisStatement`,
-- which `UniqueGames.BKS.mainHypothesis` imports.

/-- **The main hypothesis of DKKMS (§3.3) holds**, by `UniqueGames.BKS.mainHypothesis`: the
Grassmann expansion theorem of Khot–Minzer–Safra combined with the Barak–Kothari–Steurer
shortcode argument. -/
theorem mainHypothesis : MainHypothesis :=
  BKS.mainHypothesis

/-! ## A non-negligible fraction of good zoom-ins (§3.3) -/

open Boolean Grassmann
open Classical in
/-- **DKKMS §3.3, many good zoom-ins.** For every `δ > 0` there are `r`, `q`, `0 < C ≤ 1` and
`0 < α(ℓ) < 1` such that, for large `ell` and then large `n`, whenever `δ ≤ agr F`, at least an
`α ell` fraction of the `q`-dimensional `Q` have a zoom-out `W ⊇ Q` of codimension `r` and a
linear `g` with `C ≤ agrWith F Q ⟨W, g⟩`. -/
theorem exists_many_good_zoomIns :
    ∀ δ : ℝ, 0 < δ → ∃ r q : ℕ, ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell < 1) ∧ ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V],
          Module.finrank F2 V = n →
          ∀ F : Assignment ell V, δ ≤ agr F →
            α ell ≤ Probability.avg fun Q : GrVertex q V =>
              if ∃ W : Submodule F2 V, (Q : Submodule F2 V) ≤ W ∧
                  Module.finrank F2 W = n - r ∧
                  ∃ g : LocalFun W, C ≤ agrWith F (Q : Submodule F2 V) ⟨W, g⟩
                then (1 : ℝ) else 0 := by
  -- `exists_many_good_zoomIns_of_main` rerandomizes the table on the union of the stars of the
  -- good `Q`. That union has density at most `|G|·2^{ℓ²-qn}`, and one replacement table is
  -- sparse on every relevant `(Q,W,g)` window.  If `G` were too small, replacing that union
  -- would preserve agreement above `δ/2`; `mainHypothesis` would then find a new successful
  -- window, which is first forced into `G` and is consequently wholly rerandomized, a
  -- contradiction.
  exact exists_many_good_zoomIns_of_main mainHypothesis

/-! ## The ordinary list size bound (§3.4)

`card_mList_le` is proved in `UniqueGames.DKKMS.ListDecoding.MaximalList`, after the sunflower
counting arguments it depends on. Its normalized terminal threshold satisfies `τ_r ≤ 1`.
-/

/-! ## The `Q`-relative list size bound -/

/-- The `Q`-relative list size bound, the second conclusion of the first main lemma of §3.5:
for `0 < C ≤ 1` and thresholds `τ_r = C`, `τ_i = 10⁻⁹ τ_{i+1}¹²`, every `Q`-list has at most
`2^q · 2^{8r²ℓ} / C^{e r}` members of codimension at most `r`.

The proof is `card_qList_le_of_le_one`. It uses erasure on a complement of `Q`, a two-threshold
list bound, and a union over the `2^q` restrictions to `Q`.

## Why the paper's quotient shift does not transport maximality

The paper shifts the table on `X/Q` according to its restriction class to `Q`, and argues that
each maximal pair `(f, W)` in the `Q`-list gives a maximal pair of the shifted table. The shift
mixes the agreements of all `2^q` classes:

```
agr_{F_Q}(g'', W'')  =  Σ_μ  agr_{F,Q}(\tilde g_μ, Q + W'') .
```

Only the class matching the original pair's restriction to `Q` produces an extension of that
pair. An extension occurring downstairs can instead be witnessed by a different class, with
agreement only `τ_j / 2^q`. Occurrence requires `τ*_i ≤ τ_i`, while maximality would require
`τ*_j ≥ 2^q τ_j` at every index, and no rescaling of the thresholds meets both. The quotient
shift therefore gives occurrence but not membership in the maximal list.

## Erasure and separate exclusion thresholds

For each restriction `λ`, choose a complement `U` of `Q`. `erasedAssignment` retains
`(F[Q ⊕ M] - λ̂)|_M` on the `λ`-class and uses a random linear table off that class. The trace
bijection preserves codimension. For a global function `g` with `g|_Q = λ`, on-class
agreement is exact:

    erased_agrees_iff :  on the `λ`-class,
      F_λ[N] = ((g - λ̂)|_U)|_N   ↔   F[Q ⊔ M] = g|_{Q ⊔ M}

`exists_table_with_small_window_agreement` bounds off-class agreement simultaneously in every
extension window of codimension at most `r`, by `ε = 2/(ell-q)`; sparsity on the whole
Grassmannian alone would not suffice.

The additive error still prevents using one threshold vector for both tests: occurrence
requires `τ*_i ≤ τ_i`, whereas pulling back an extension requires `τ*_j ≥ τ_j + ε`.
`card_twoThresholdFamily_le` therefore retains `τ` for occurrence and uses `τ + ε` only for
excluding strict extensions; this second threshold function is not given by the recursion.
`tau_add_slack_le_betaOf` supplies the uniform margin when `ε ≤ τ₀^12 / 10^9`.

`card_qList_le_of_le_one` transports each restriction class injectively, applies this
two-threshold bound, and sums over the classes, which gives the factor `2^q`. -/
theorem card_qList_le :
    ∀ (q r : ℕ) (C : ℝ), 0 < C → C ≤ 1 →
      ∃ e : ℕ → ℕ, ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V],
        Module.finrank F2 V = n →
        ∀ τ : ℕ → ℝ, τ r = C → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
          ∀ (F : Assignment ell V) (Q : GrVertex q V),
            (Nat.card {p ∈ QList F τ (Q : Submodule F2 V) | submoduleCodim p.W ≤ r} : ℝ) ≤
              2 ^ q * 2 ^ (8 * r ^ 2 * ell) / C ^ e r := by
  exact card_qList_le_of_le_one

/-! ## The first main lemma of §3.5 -/

open Boolean Grassmann
open Classical in
/-- **DKKMS §3.5, first main lemma.** The two facts about `Q`-lists used in the soundness proof:
if `δ ≤ agr F`, at least an `α ell` fraction of the zoom-ins `Q` have a nonempty `Q`-list, and
every `Q`-list is small.

Both conclusions concern only pairs with `codim W ≤ r`, matching the paper's finite threshold
vector `(τ_0, …, τ_r)`; the thresholds beyond `r` are unconstrained, and setting them to `-1`
would let maximal pairs of larger codimension occur. The first prover in Lemma (Soundness),
§5.2, also needs `codim W = i ≤ r` to guess the missing coordinates with probability at least
`2^{-r}`. -/
theorem qList_nonempty_and_small :
    ∀ δ : ℝ, 0 < δ → ∃ q r : ℕ, ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell < 1) ∧ ∃ e : ℕ → ℕ,
      ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V],
          Module.finrank F2 V = n →
          ∀ τ : ℕ → ℝ, τ r = C → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
            ∀ F : Assignment ell V,
              (δ ≤ agr F →
                α ell ≤ Probability.avg fun Q : GrVertex q V =>
                  if ∃ p ∈ QList F τ (Q : Submodule F2 V), submoduleCodim p.W ≤ r
                    then (1 : ℝ) else 0) ∧
              ∀ Q : GrVertex q V,
                (Nat.card {p ∈ QList F τ (Q : Submodule F2 V) | submoduleCodim p.W ≤ r} : ℝ) ≤
                  2 ^ q * 2 ^ (8 * r ^ 2 * ell) / C ^ e r := by
  -- The first item is `exists_many_good_zoomIns`: the zoom-out it produces has codimension `r`,
  -- so it `τ`-occurs (`τ r = C`), and `exists_maximal_extension` upgrades it to a member of the
  -- `Q`-list of codimension at most `r`. The second item is `card_qList_le`; its docstring
  -- explains why it is not a direct corollary of `card_mList_le`.
  intro δ hδ
  obtain ⟨r, q, C, hC, hC1, α, hα, ℓ₀, hgood⟩ := exists_many_good_zoomIns δ hδ
  obtain ⟨e, ℓ₁, hlist⟩ := card_qList_le q r C hC hC1
  refine ⟨q, r, C, hC, hC1, α, hα, e, max ℓ₀ ℓ₁, ?_⟩
  intro ell hell
  obtain ⟨n₀, hgood'⟩ := hgood ell (le_trans (le_max_left _ _) hell)
  obtain ⟨n₁, hlist'⟩ := hlist ell (le_trans (le_max_right _ _) hell)
  refine ⟨max (max n₀ n₁) r, ?_⟩
  intro n hn V _ _ _ hV τ hτr _ F
  have hn₀ : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hrn : r ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨fun hagr => le_trans (hgood' n hn₀ V hV F hagr) (Probability.avg_le_avg fun Q => ?_),
    fun Q => hlist' n hn₁ V hV τ hτr ‹_› F Q⟩
  -- pointwise: a good zoom-out gives a member of the `Q`-list of codimension at most `r`
  by_cases hex : ∃ W : Submodule F2 V, (Q : Submodule F2 V) ≤ W ∧
      Module.finrank F2 W = n - r ∧
      ∃ g : LocalFun W, C ≤ agrWith F (Q : Submodule F2 V) ⟨W, g⟩
  · obtain ⟨W, _, hWrank, g, hCg⟩ := hex
    have hcodim : submoduleCodim W = r := by
      dsimp [submoduleCodim]
      omega
    have hocc : OccursQ F τ (Q : Submodule F2 V) ⟨W, g⟩ := by
      show τ (submoduleCodim W) ≤ _
      rw [hcodim, hτr]
      exact hCg
    obtain ⟨p', hext, hmax⟩ := exists_maximal_extension F τ (Q : Submodule F2 V) ⟨W, g⟩ hocc
    have hle : submoduleCodim p'.W ≤ r :=
      hcodim ▸ submoduleCodim_le_of_le (U := W) (W := p'.W) hext.choose
    have hmem : ∃ p ∈ QList F τ (Q : Submodule F2 V), submoduleCodim p.W ≤ r :=
      ⟨p', hmax, hle⟩
    rw [ite_eq_left hmem]
    split <;> norm_num
  · rw [ite_eq_right hex]
    positivity

/-! ## The second main lemma of §3.5: invariance forces the side condition

`maximal_respects_sideCondition` is proved in `UniqueGames.DKKMS.TestSide.Assembly`. The
terminal-threshold bound `τ_r ≤ 1` is needed for `tau_le_tau`, which compares `τ_i/2` with
`τ_{i-1}`; positivity alone does not give this normalization.

The counterexamples that force the added hypotheses (the genericity clause `Q ⊓ H = ⊥`, the
dimension bound `dim H + 2ℓ ≤ n`, the codimension bound, and the recursion) are in
`UniqueGames.DKKMS.TestSide.Counterexample`.
-/


end UniqueGames.DKKMS
