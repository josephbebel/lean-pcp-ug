import UniqueGames.DKKMS.AgreementTest.AgrOn
import UniqueGames.DKKMS.AgreementTest.SmallIntersection

/-!
# From a sunflower to a global linear function on `W`

This file proves the global-function bound `Pr_{L ∈ Gr(W,ℓ)}[F[L] = f|_L] ≥ …` in the proof of
the main List size bound lemma of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of
the 2-to-1 Games Conjecture?*, §3.4: the analytic half of that lemma.
`UniqueGames.DKKMS.localAgreement_agreeOn` gives a lower bound on the agreement test confined to
a zoom-out `W`, written as a nested average; `agrTOn` (in
`UniqueGames.DKKMS.AgreementTest.AgrOn`) names that average and `agrT_windowRestrict` identifies
it with `agrT` of the *window table* `windowRestrict F W`.  The paper's small-intersection
agreement lemma (Lemma "Agreement test with intersection size `t = ℓ/10`" of §3,
`agreement_smallIntersection`, derived from Khot–Minzer–Safra (KMS) Theorem D.1) then converts a
lower bound on `agrT` at intersection dimension `ℓ/10` into a single global linear function that
the table matches on a `δ³/300` fraction of `Gr(W,ℓ)`.

Composing the two gives `exists_global_of_sunflower`: a sunflower of petals `W_i ≤ W`, each
carrying a local function that `F` matches often enough, forces a *global* function on `W`.
The later sections choose the number of petals (`exists_petals_le_agrTOn`), put the bound in
closed form (`exists_petals_le_agrTOn_closed`), and choose one `ℓ₀` for all codimensions
(`exists_uniform_ell0_global`, `exists_uniform_ell0_global_vec`).

The universe restriction to `V : Type` is inherited from `agreement_smallIntersection`, which
quantifies over `Type` rather than `Type u`.  It is harmless: `↥W` sits in the same universe as
`V`, so the window table is a legal argument.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann


open scoped BigOperators
open Boolean

/-! ## The small-intersection agreement lemma inside a zoom-out -/

/-- **The small-intersection agreement lemma, confined to a zoom-out.**  If the agreement test
succeeds with probability `δ` when both stages are confined to `W`, the *window* table agrees
with a single linear function on `↥W` for a `δ³/300` fraction of `Gr(W,ℓ)`.

The proof rewrites `agrTOn` by `agrT_windowRestrict` and applies
`agreement_smallIntersection` (KMS Theorem D.1, through `UniqueGames.KMS.agreement_ellVsT`)
with `↥W` as the ambient space. -/
theorem exists_global_of_agrTOn (δ : ℝ) (hδ : 0 < δ) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
        (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ F : Assignment ell V, δ ≤ Soundness.agrTOn F (ell / 10) W →
          ∃ g : LocalFun W, δ ^ 3 / 300 ≤ globalAgreement (windowRestrict F W) g := by
  obtain ⟨ℓ₀, h⟩ := agreement_smallIntersection δ hδ
  refine ⟨ℓ₀, fun ell hell V _ _ _ _ W hW F hagr => ?_⟩
  refine h ell hell ↥W hW (windowRestrict F W) ?_
  rwa [Soundness.agrT_windowRestrict]

/-! ## The composed statement -/

open Boolean
open Classical in
/-- The mass of the good event `⋁ᵢ (Sᵢ ∧ Pᵢ)` bounded in `localAgreement_agreeOn` is a lower
bound for `agrTOn`. -/
theorem le_agrTOn_of_sunflower {V : Type u_1} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell b s : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (Wi : ι → Submodule F2 V)
    (F : Assignment ell V) (g : ∀ i, LocalFun (Wi i))
    (hWiW : ∀ i ∈ I, Wi i ≤ W)
    (hcodim : ∀ i ∈ I, Module.finrank F2 (Wi i) + s = Module.finrank F2 W)
    (hmeet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Module.finrank F2 ↥((Wi i) ⊓ (Wi j)) + 2 * s = Module.finrank F2 W)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i ∈ I, ρ ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
        (fun L => if AgreesWith F (Wi i) (g i) L then (1 : ℝ) else 0)) :
    (I.card : ℝ) * (2 ^ (s * b) * ρ ^ 2
        - (I.card - 1) * (1 / 2 ^ (2 * s * b) * (1 / 2 ^ (2 * s * (ell - b))) ^ 2))
      ≤ Soundness.agrTOn F b W :=
  localAgreement_agreeOn hb hW I Wi F g hWiW hcodim hmeet hρ0 hρ

open Boolean
open Classical in
/-- **The global-function bound.**  A sunflower of petals `W_i ≤ W` (codimension `s` each,
pairwise meeting in codimension `2s`) carrying local functions `g_i` that `F` matches on at
least a `ρ` fraction of `Gr(W,ℓ)` forces a *global* linear function on `W` that the window table
matches on a `δ³/300` fraction, where `δ` is the lower bound on `Pr[⋁ᵢ (Sᵢ ∧ Pᵢ)]`.

This is the analytic half of the List size bound lemma.  The other half chooses `m = |I|` so
that `δ` is a constant depending only on `τ` and `r`, and proves the paper's claim
`∃ i, f|_{W_i} = g_i` (`UniqueGames.DKKMS.ListDecoding.Moreover`) to contradict the maximality
of the pairs. -/
theorem exists_global_of_sunflower (δ : ℝ) (hδ : 0 < δ) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
        (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ (F : Assignment ell V) {ι : Type} [DecidableEq ι] (I : Finset ι)
          (Wi : ι → Submodule F2 V) (g : ∀ i, LocalFun (Wi i)) (s : ℕ) (ρ : ℝ),
          (∀ i ∈ I, Wi i ≤ W) →
          (∀ i ∈ I, Module.finrank F2 (Wi i) + s = Module.finrank F2 W) →
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
            Module.finrank F2 ↥((Wi i) ⊓ (Wi j)) + 2 * s = Module.finrank F2 W) →
          0 ≤ ρ →
          (∀ i ∈ I, ρ ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
            (fun L => if AgreesWith F (Wi i) (g i) L then (1 : ℝ) else 0)) →
          δ ≤ (I.card : ℝ) * (2 ^ (s * (ell / 10)) * ρ ^ 2
            - (I.card - 1) * (1 / 2 ^ (2 * s * (ell / 10))
              * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2)) →
          ∃ f : LocalFun W, δ ^ 3 / 300 ≤ globalAgreement (windowRestrict F W) f := by
  obtain ⟨ℓ₀, h⟩ := exists_global_of_agrTOn δ hδ
  refine ⟨ℓ₀, fun ell hell V _ _ _ _ W hW F ι _ I Wi g s ρ hWiW hcodim hmeet hρ0 hρ hδmass => ?_⟩
  refine h ell hell V W hW F (le_trans hδmass ?_)
  exact le_agrTOn_of_sunflower (Nat.div_le_self ell 10) (by omega) I Wi F g hWiW hcodim hmeet hρ0 hρ

/-! ## With the petal count chosen -/

open Boolean
open Classical in
/-- **The lower bound on `Pr[⋁ᵢ (Sᵢ ∧ Pᵢ)]`, with `m` chosen.**  Given the gap condition (the
first term dominating the privatization cost by a factor two, which for `b = ℓ/10` holds for
every fixed `ρ > 0` once `ℓ` is large), there is a petal count `m` such that *any* sunflower with
that many petals, each carrying a local function matched on a `ρ` fraction of `Gr(W,ℓ)`, forces

    agrTOn F b W  ≥  (2^{sb}·ρ²)² / (8·2^{2sb-4s(ℓ-b)}) .

At `ρ = 2^{-s(ℓ+1)}·τ`, which `le_avgOn_zoom_of_avgOn_below` supplies from an agreement of `τ`
inside `Gr(W_i,ℓ)`, the right-hand side is `τ⁴/(8·2^{4s})`, the paper's `τ⁴/4` up to a constant
`2^{-4s} ≥ 2^{-4r}`. -/
theorem exists_petals_le_agrTOn {V : Type u_1} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell b s : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (F : Assignment ell V) {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : 2 * (1 / 2 ^ (2 * s * b) * (1 / 2 ^ (2 * s * (ell - b))) ^ 2)
      ≤ 2 ^ (s * b) * ρ ^ 2) :
    ∃ m : ℕ, 0 < m ∧
      ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (Wi : ι → Submodule F2 V)
        (g : ∀ i, LocalFun (Wi i)), I.card = m →
        (∀ i ∈ I, Wi i ≤ W) →
        (∀ i ∈ I, Module.finrank F2 (Wi i) + s = Module.finrank F2 W) →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          Module.finrank F2 ↥((Wi i) ⊓ (Wi j)) + 2 * s = Module.finrank F2 W) →
        (∀ i ∈ I, ρ ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L => if AgreesWith F (Wi i) (g i) L then (1 : ℝ) else 0)) →
        (2 ^ (s * b) * ρ ^ 2) ^ 2
            / (8 * (1 / 2 ^ (2 * s * b) * (1 / 2 ^ (2 * s * (ell - b))) ^ 2))
          ≤ Soundness.agrTOn F b W := by
  classical
  have hcpos : (0 : ℝ) < 2 ^ (s * b) * ρ ^ 2 := by positivity
  have hdpos : (0 : ℝ) < 1 / 2 ^ (2 * s * b) * (1 / 2 ^ (2 * s * (ell - b))) ^ 2 := by
    positivity
  obtain ⟨m, hmpos, -, hmass⟩ := exists_petal_count hcpos hdpos hgap
  refine ⟨m, hmpos, ?_⟩
  intro ι _ I Wi g hcard hWiW hcodim hmeet hρI
  refine le_trans ?_ (le_agrTOn_of_sunflower hb hW I Wi F g hWiW hcodim hmeet (le_of_lt hρ) hρI)
  rw [hcard]
  exact hmass

open Boolean
open Classical in
/-- **The lower bound on `Pr[⋁ᵢ (Sᵢ ∧ Pᵢ)]` for all large `ℓ`.**  `gap_condition` discharges
the hypothesis of `exists_petals_le_agrTOn` at `b = ℓ/10` and `ρ = τ/2^{s(ℓ+1)}`, so the only
remaining requirement is `ℓ ≥ 10(N+4)`, where `N` is any scale with `τ²·2^N ≥ 1`.  The threshold
depends on `τ` alone, not on `s`, because the surplus `1.9·sℓ` is monotone in `s`. -/
theorem exists_petals_le_agrTOn_of_large {V : Type u_1} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell s N : ℕ} {W : Submodule F2 V}
    (hW : ell ≤ Module.finrank F2 W) (F : Assignment ell V) {τ : ℝ} (hτ : 0 < τ)
    (hs : 1 ≤ s) (hτN : 1 ≤ τ ^ 2 * 2 ^ N) (hell : 10 * (N + 4) ≤ ell) :
    ∃ m : ℕ, 0 < m ∧
      ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (Wi : ι → Submodule F2 V)
        (g : ∀ i, LocalFun (Wi i)), I.card = m →
        (∀ i ∈ I, Wi i ≤ W) →
        (∀ i ∈ I, Module.finrank F2 (Wi i) + s = Module.finrank F2 W) →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          Module.finrank F2 ↥((Wi i) ⊓ (Wi j)) + 2 * s = Module.finrank F2 W) →
        (∀ i ∈ I, τ / 2 ^ (s * (ell + 1))
          ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
            (fun L => if AgreesWith F (Wi i) (g i) L then (1 : ℝ) else 0)) →
        (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2) ^ 2
            / (8 * (1 / 2 ^ (2 * s * (ell / 10))
              * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2))
          ≤ Soundness.agrTOn F (ell / 10) W :=
  exists_petals_le_agrTOn (Nat.div_le_self ell 10) hW F (by positivity)
    (gap_condition hτN hs hell)

/-! ## One `ℓ₀` for every codimension

The small-intersection agreement lemma is `∃ ℓ₀, ∀ ℓ ≥ ℓ₀, …` for a fixed `δ`, and the `δ` of
the bound on `Pr[⋁ᵢ (Sᵢ ∧ Pᵢ)]` depends on the sunflower's codimension `s` but, by
`keyOne_bound_eq`, on nothing else.  Since `s` ranges over the finite `[1, r]`, taking the
`Finset.sup` of the thresholds gives one `ℓ₀` that works for all of them.  This is the same
argument as `exists_uniform_petal_count`, and for the same reason: a quantity that must be chosen
before `ℓ` but depends on data revealed after it. -/
open Boolean
open Classical in
theorem exists_uniform_ell0_global (τ : ℝ) (hτ : 0 < τ) (r : ℕ) :
    ∃ ℓ₀ : ℕ, ∀ s, 1 ≤ s → s ≤ r → ∀ ell ≥ ℓ₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
        (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ F : Assignment ell V,
          τ ^ 4 / (8 * 2 ^ (4 * s)) ≤ Soundness.agrTOn F (ell / 10) W →
          ∃ g : LocalFun W,
            (τ ^ 4 / (8 * 2 ^ (4 * s))) ^ 3 / 300
              ≤ globalAgreement (windowRestrict F W) g := by
  classical
  choose f hf using fun s : ℕ =>
    exists_global_of_agrTOn (τ ^ 4 / (8 * 2 ^ (4 * s))) (by positivity)
  refine ⟨(Finset.Icc 1 r).sup f, fun s hs1 hsr ell hell => hf s ell ?_⟩
  exact le_trans (Finset.le_sup (Finset.mem_Icc.2 ⟨hs1, hsr⟩)) hell

open Boolean
open Classical in
/-- **The global-function bound in closed form.**  The conclusion of
`exists_petals_le_agrTOn_of_large` rewritten by `keyOne_bound_eq`, so that its `δ` is the
`ℓ`-free `τ⁴/(8·2^{4s})`. -/
theorem exists_petals_le_agrTOn_closed {V : Type u_1} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell s N : ℕ} {W : Submodule F2 V}
    (hW : ell ≤ Module.finrank F2 W) (F : Assignment ell V) {τ : ℝ} (hτ : 0 < τ)
    (hs : 1 ≤ s) (hτN : 1 ≤ τ ^ 2 * 2 ^ N) (hell : 10 * (N + 4) ≤ ell) :
    ∃ m : ℕ, 0 < m ∧
      ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (Wi : ι → Submodule F2 V)
        (g : ∀ i, LocalFun (Wi i)), I.card = m →
        (∀ i ∈ I, Wi i ≤ W) →
        (∀ i ∈ I, Module.finrank F2 (Wi i) + s = Module.finrank F2 W) →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          Module.finrank F2 ↥((Wi i) ⊓ (Wi j)) + 2 * s = Module.finrank F2 W) →
        (∀ i ∈ I, τ / 2 ^ (s * (ell + 1))
          ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
            (fun L => if AgreesWith F (Wi i) (g i) L then (1 : ℝ) else 0)) →
        τ ^ 4 / (8 * 2 ^ (4 * s)) ≤ Soundness.agrTOn F (ell / 10) W := by
  obtain ⟨m, hm, hmain⟩ :=
    exists_petals_le_agrTOn_of_large (s := s) (N := N) hW F hτ hs hτN hell
  refine ⟨m, hm, fun I Wi g hcard hWiW hcodim hmeet hρ => ?_⟩
  rw [← keyOne_bound_eq s ell τ]
  exact hmain I Wi g hcard hWiW hcodim hmeet hρ

open Boolean
open Classical in
/-- **One `ℓ₀` for every `(i, s)` in `[1,r]²`.**  The analogue of
`exists_uniform_petal_count_vec`: here `δ = τ_i⁴/(8·2^{4s})` depends on both indices, and the
small-intersection agreement lemma fixes `δ` before `ℓ`. -/
theorem exists_uniform_ell0_global_vec (r : ℕ) (τv : ℕ → ℝ)
    (hpos : ∀ i, 1 ≤ i → i ≤ r → 0 < τv i) :
    ∃ ℓ₀ : ℕ, ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ r → ∀ ell ≥ ℓ₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
        (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ F : Assignment ell V,
          τv i ^ 4 / (8 * 2 ^ (4 * s)) ≤ Soundness.agrTOn F (ell / 10) W →
          ∃ g : LocalFun W,
            (τv i ^ 4 / (8 * 2 ^ (4 * s))) ^ 3 / 300
              ≤ globalAgreement (windowRestrict F W) g := by
  classical
  -- a threshold for each pair, chosen without reference to the ambient space
  have h : ∀ p : ℕ × ℕ, ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
        (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ F : Assignment ell V,
          (if 1 ≤ p.1 ∧ p.1 ≤ r then τv p.1 else 1) ^ 4 / (8 * 2 ^ (4 * p.2))
            ≤ Soundness.agrTOn F (ell / 10) W →
          ∃ g : LocalFun W,
            ((if 1 ≤ p.1 ∧ p.1 ≤ r then τv p.1 else 1) ^ 4 / (8 * 2 ^ (4 * p.2))) ^ 3 / 300
              ≤ globalAgreement (windowRestrict F W) g := by
    intro p
    refine exists_global_of_agrTOn _ ?_
    by_cases hc : 1 ≤ p.1 ∧ p.1 ≤ r
    · rw [ite_eq_left hc]
      have := hpos p.1 hc.1 hc.2
      positivity
    · rw [ite_eq_right hc]
      positivity
  choose f hf using h
  refine ⟨(Finset.Icc 1 r ×ˢ Finset.Icc 1 r).sup f, fun i hi1 hir s hs1 hsr ell hell => ?_⟩
  have hmem : (i, s) ∈ Finset.Icc 1 r ×ˢ Finset.Icc 1 r :=
    Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hi1, hir⟩, Finset.mem_Icc.2 ⟨hs1, hsr⟩⟩
  have hstep := hf (i, s) ell (le_trans (Finset.le_sup hmem) hell)
  simpa [ite_eq_left (And.intro hi1 hir)] using hstep

end UniqueGames.DKKMS
