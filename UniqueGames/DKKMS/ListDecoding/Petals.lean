import UniqueGames.DKKMS.ListDecoding.CodimSplit
import UniqueGames.DKKMS.ListDecoding.Globlin

/-!
# DKKMS list decoding: feeding a sunflower's petals to the first key inequality

In the list-decoding lemma of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), a large list of occurring
pairs yields a sunflower of subspaces, and the first key inequality (the privatized-events bound
`keyOne_mass`) turns its petals into a lower bound on the agreement test confined to a zoom-out.
`exists_sunflower_of_large` returns a `Finset` of *subspaces* `T`, while
`exists_petals_le_agrTOn_of_large` wants an indexed family together with a local function on each
member.  This file closes the two gaps between them.

* **Recovering the local functions.**  `T` is a subset of the *image* of a set `S` of pairs under
  `Pair.W`, so each `U ∈ T` is `p.W` for some `p ∈ S`, but not canonically.  A choice function
  `pick` supplies one, and taking the family to be `fun U => (pick U).W` rather than `fun U => U`
  avoids any dependent cast: the two agree on `T`, and every hypothesis is about members of `T`.

* **The petal count.**  The first key inequality fixes `m` *before* seeing the sunflower, and its
  bound is not monotone in `m`: with too many petals, privatization eats the first term.  So the
  sunflower is run with at least `m` petals and a subset of size exactly `m` is extracted.  Since
  `m` depends on the sunflower's codimension `s`, the caller has to run the sunflower with the
  largest `m` needed for `1 ≤ s ≤ r`; the statements here are arranged so that it can.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann


open scoped BigOperators

/-! ## Recovering a pair from its subspace -/

open Boolean
open Classical in
/-- A choice of preimage under `Pair.W` for every member of a subset of the image. -/
theorem exists_pick_of_subset_image {V : Type*} [AddCommGroup V] [Module F2 V]
    {S : Finset (Pair V)} {T : Finset (Submodule F2 V)} (hT : T ⊆ S.image Pair.W) :
    ∃ pick : Submodule F2 V → Pair V, ∀ U ∈ T, pick U ∈ S ∧ (pick U).W = U := by
  classical
  have : Nonempty (Pair V) := ⟨⟨⊥, 0⟩⟩
  have h : ∀ U ∈ T, ∃ p, p ∈ S ∧ p.W = U := by
    intro U hU
    obtain ⟨p, hpS, hpW⟩ := Finset.mem_image.1 (hT hU)
    exact ⟨p, hpS, hpW⟩
  choose! pick hpickS hpickW using h
  exact ⟨pick, fun U hU => ⟨hpickS U hU, hpickW U hU⟩⟩

/-! ## The composed step -/

open Boolean Grassmann
open Classical in
/-- **The sunflower's petals drive the first key inequality.**

Given a sunflower `T` inside `W` (codimension `s` each, pairwise meeting in codimension `2s`)
whose members all come from a set `S` of pairs that `τ`-occur in `F` with threshold at least `τ`,
there is a petal count `m` such that having at least `m` petals forces the agreement test
confined to `W` to succeed with the probability the first key inequality (`keyOne_mass`)
predicts.

`m` is produced before `T` is examined, which is why it appears as an `∃` guarding an
implication rather than as a hypothesis: the caller chooses how large a sunflower to demand. -/
theorem exists_petal_count_le_agrTOn {V : Type} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell N s : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτN : 1 ≤ τ ^ 2 * 2 ^ N)
    (hell : 10 * (N + 4) ≤ ell) (hs : 1 ≤ s)
    (F : Assignment ell V) (τv : ℕ → ℝ) (S : Finset (Pair V)) (W : Submodule F2 V)
    (hW : ell ≤ Module.finrank F2 W)
    (T : Finset (Submodule F2 V)) (hTsub : T ⊆ S.image Pair.W)
    (hTW : ∀ U ∈ T, U ≤ W)
    (hTcodim : ∀ U ∈ T, Module.finrank F2 U + s = Module.finrank F2 W)
    (hTmeet : ∀ U ∈ T, ∀ U' ∈ T, U ≠ U' →
      Module.finrank F2 ↥(U ⊓ U') + 2 * s = Module.finrank F2 W)
    (hSocc : ∀ p ∈ S, Occurs F τv p)
    (hSτ : ∀ p ∈ S, τ ≤ τv (submoduleCodim p.W))
    (hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W) :
    ∃ m : ℕ, 0 < m ∧ (m ≤ T.card →
      (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2) ^ 2
          / (8 * (1 / 2 ^ (2 * s * (ell / 10))
            * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2))
        ≤ Soundness.agrTOn F (ell / 10) W) := by
  classical
  obtain ⟨m, hmpos, hmain⟩ :=
    exists_petals_le_agrTOn_of_large (s := s) (N := N) hW F hτ hs hτN hell
  refine ⟨m, hmpos, fun hmT => ?_⟩
  -- take exactly `m` petals
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hmT
  obtain ⟨pick, hpick⟩ := exists_pick_of_subset_image (le_trans hT'sub hTsub)
  have hpickW : ∀ U ∈ T', (pick U).W = U := fun U hU => (hpick U hU).2
  have hpickS : ∀ U ∈ T', pick U ∈ S := fun U hU => (hpick U hU).1
  refine hmain T' (fun U => (pick U).W) (fun U => (pick U).g) hT'card ?_ ?_ ?_ ?_
  · intro U hU
    rw [hpickW U hU]
    exact hTW U (hT'sub hU)
  · intro U hU
    rw [hpickW U hU]
    exact hTcodim U (hT'sub hU)
  · intro U hU U' hU' hne
    rw [hpickW U hU, hpickW U' hU']
    exact hTmeet U (hT'sub hU) U' (hT'sub hU') hne
  · -- the occurrence hypothesis, transferred from the petal to `W`
    intro U hU
    have hpS : pick U ∈ S := hpickS U hU
    have hτ0 : 0 ≤ τv (submoduleCodim (pick U).W) := le_trans (le_of_lt hτ) (hSτ _ hpS)
    have hstep := le_avgOn_of_occurs (s := s) (W := W) (hSocc _ hpS)
      (by rw [hpickW U hU]; exact hTW U (hT'sub hU))
      (by rw [hpickW U hU]; exact hTcodim U (hT'sub hU))
      (hSdim _ hpS) hτ0
    refine le_trans ?_ hstep
    have hpow : (0 : ℝ) < 2 ^ (s * (ell + 1)) := by positivity
    exact div_le_div_of_nonneg_right (hSτ _ hpS) (le_of_lt hpow)

open Boolean Grassmann
open Classical in
/-- **The petal family, extracted once.**  The sunflower returns subspaces; both key inequalities
need an indexed family with a local function on each member, together with the codimension data
and the agreement bound.  This lemma produces all of it from the sunflower, so that both
inequalities are applied to the same family. -/
theorem exists_petal_family {V : Type} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell s : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (F : Assignment ell V) (τv : ℕ → ℝ) (S : Finset (Pair V)) (W : Submodule F2 V)
    (T : Finset (Submodule F2 V)) (hTsub : T ⊆ S.image Pair.W)
    (hTW : ∀ U ∈ T, U ≤ W)
    (hTcodim : ∀ U ∈ T, Module.finrank F2 U + s = Module.finrank F2 W)
    (hTmeet : ∀ U ∈ T, ∀ U' ∈ T, U ≠ U' →
      Module.finrank F2 ↥(U ⊓ U') + 2 * s = Module.finrank F2 W)
    (hSocc : ∀ p ∈ S, Occurs F τv p)
    (hSτ : ∀ p ∈ S, p.W ∈ T → τ ≤ τv (submoduleCodim p.W))
    (hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W)
    (m : ℕ) (hmT : m ≤ T.card) :
    ∃ (I : Finset (Submodule F2 V)) (Wi : Submodule F2 V → Submodule F2 V)
      (g : ∀ U, LocalFun (Wi U)),
      I.card = m ∧ (∀ U ∈ I, Wi U ≤ W) ∧
      (∀ U ∈ I, Module.finrank F2 (Wi U) + s = Module.finrank F2 W) ∧
      (∀ U ∈ I, ell ≤ Module.finrank F2 (Wi U)) ∧
      (∀ U ∈ I, ∀ U' ∈ I, U ≠ U' →
        Module.finrank F2 ↥(Wi U ⊓ Wi U') + 2 * s = Module.finrank F2 W) ∧
      (∀ U ∈ I, (⟨Wi U, g U⟩ : Pair V) ∈ S) ∧
      (∀ U ∈ I, τ / 2 ^ (s * (ell + 1))
        ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L => if AgreesWith F (Wi U) (g U) L then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hmT
  obtain ⟨pick, hpick⟩ := exists_pick_of_subset_image (le_trans hT'sub hTsub)
  have hpickW : ∀ U ∈ T', (pick U).W = U := fun U hU => (hpick U hU).2
  have hpickS : ∀ U ∈ T', pick U ∈ S := fun U hU => (hpick U hU).1
  refine ⟨T', fun U => (pick U).W, fun U => (pick U).g, hT'card, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    show (pick U).W ≤ W
    rw [hpickW U hU]
    exact hTW U (hT'sub hU)
  · intro U hU
    show Module.finrank F2 ↥((pick U).W) + s = Module.finrank F2 ↥W
    rw [hpickW U hU]
    exact hTcodim U (hT'sub hU)
  · intro U hU
    show ell ≤ Module.finrank F2 ↥((pick U).W)
    exact hSdim _ (hpickS U hU)
  · intro U hU U' hU' hne
    show Module.finrank F2 ↥((pick U).W ⊓ (pick U').W) + 2 * s = Module.finrank F2 ↥W
    rw [hpickW U hU, hpickW U' hU']
    exact hTmeet U (hT'sub hU) U' (hT'sub hU') hne
  · intro U hU
    exact hpickS U hU
  · intro U hU
    have hpS : pick U ∈ S := hpickS U hU
    have hpT : (pick U).W ∈ T := by rw [hpickW U hU]; exact hT'sub hU
    have hτ0 : 0 ≤ τv (submoduleCodim (pick U).W) := le_trans (le_of_lt hτ) (hSτ _ hpS hpT)
    have hstep := le_avgOn_of_occurs (s := s) (W := W) (hSocc _ hpS)
      (by rw [hpickW U hU]; exact hTW U (hT'sub hU))
      (by rw [hpickW U hU]; exact hTcodim U (hT'sub hU))
      (hSdim _ hpS) hτ0
    refine le_trans ?_ hstep
    exact div_le_div_of_nonneg_right (hSτ _ hpS hpT) (by positivity)

open Boolean Grassmann
open Classical in
/-- **The same step with the petal count supplied.**  `exists_uniform_petal_count` chooses one
`M` valid for every codimension `1 ≤ s ≤ r`; the sunflower is run with `M` petals, and this lemma
applies to whichever `m ≤ |T|` that choice provides for the codimension actually returned. -/
theorem le_agrTOn_of_petals {V : Type} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell s : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (F : Assignment ell V) (τv : ℕ → ℝ) (S : Finset (Pair V)) (W : Submodule F2 V)
    (hW : ell ≤ Module.finrank F2 W)
    (T : Finset (Submodule F2 V)) (hTsub : T ⊆ S.image Pair.W)
    (hTW : ∀ U ∈ T, U ≤ W)
    (hTcodim : ∀ U ∈ T, Module.finrank F2 U + s = Module.finrank F2 W)
    (hTmeet : ∀ U ∈ T, ∀ U' ∈ T, U ≠ U' →
      Module.finrank F2 ↥(U ⊓ U') + 2 * s = Module.finrank F2 W)
    (hSocc : ∀ p ∈ S, Occurs F τv p)
    (hSτ : ∀ p ∈ S, p.W ∈ T → τ ≤ τv (submoduleCodim p.W))
    (hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W)
    (m : ℕ) (hmT : m ≤ T.card)
    (hmass : (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2) ^ 2
        / (8 * (1 / 2 ^ (2 * s * (ell / 10))
          * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2))
      ≤ (m : ℝ) * (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2
          - ((m : ℝ) - 1) * (1 / 2 ^ (2 * s * (ell / 10))
            * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2))) :
    (2 ^ (s * (ell / 10)) * (τ / 2 ^ (s * (ell + 1))) ^ 2) ^ 2
        / (8 * (1 / 2 ^ (2 * s * (ell / 10))
          * (1 / 2 ^ (2 * s * (ell - ell / 10))) ^ 2))
      ≤ Soundness.agrTOn F (ell / 10) W := by
  classical
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hmT
  obtain ⟨pick, hpick⟩ := exists_pick_of_subset_image (le_trans hT'sub hTsub)
  have hpickW : ∀ U ∈ T', (pick U).W = U := fun U hU => (hpick U hU).2
  have hpickS : ∀ U ∈ T', pick U ∈ S := fun U hU => (hpick U hU).1
  refine le_trans hmass ?_
  rw [← hT'card]
  refine le_agrTOn_of_sunflower (Nat.div_le_self ell 10) hW T'
    (fun U => (pick U).W) F (fun U => (pick U).g) ?_ ?_ ?_ (by positivity) ?_
  · intro U hU
    rw [hpickW U hU]
    exact hTW U (hT'sub hU)
  · intro U hU
    rw [hpickW U hU]
    exact hTcodim U (hT'sub hU)
  · intro U hU U' hU' hne
    rw [hpickW U hU, hpickW U' hU']
    exact hTmeet U (hT'sub hU) U' (hT'sub hU') hne
  · intro U hU
    have hpS : pick U ∈ S := hpickS U hU
    have hpT : (pick U).W ∈ T := by rw [hpickW U hU]; exact hT'sub hU
    have hτ0 : 0 ≤ τv (submoduleCodim (pick U).W) := le_trans (le_of_lt hτ) (hSτ _ hpS hpT)
    have hstep := le_avgOn_of_occurs (s := s) (W := W) (hSocc _ hpS)
      (by rw [hpickW U hU]; exact hTW U (hT'sub hU))
      (by rw [hpickW U hU]; exact hTcodim U (hT'sub hU))
      (hSdim _ hpS) hτ0
    refine le_trans ?_ hstep
    exact div_le_div_of_nonneg_right (hSτ _ hpS hpT) (by positivity)

/-! ## A large list forces a good zoom-out

Composing everything above: a list of pairs that all occur with threshold at least `τ`, has
bounded fibres over its subspaces, and is large enough, produces a zoom-out `W` on which the
agreement test succeeds with a constant probability.
-/

open Boolean Grassmann
open Classical in
/-- **From a large list to `agrTOn`.**  The `M` returned is the sunflower size to demand; the
required list size `(r+1)·(b·(M·2^r)^r)` is where the `2^{8r²ℓ}` of the list-decoding lemma
comes from. -/
theorem exists_agrTOn_of_large_list {V : Type} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell N r bfib : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτN : 1 ≤ τ ^ 2 * 2 ^ N) (hell : 10 * (N + 4) ≤ ell)
    (F : Assignment ell V) (τv : ℕ → ℝ) (S : Finset (Pair V))
    (hdimV : ell + r ≤ Module.finrank F2 V)
    (hS : ∀ p ∈ S, submoduleCodim p.W ≤ r)
    (hfib : ∀ U : Submodule F2 V, (S.filter fun p => p.W = U).card ≤ bfib)
    (hSocc : ∀ p ∈ S, Occurs F τv p)
    (hSτ : ∀ p ∈ S, τ ≤ τv (submoduleCodim p.W))
    (hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ 2 ^ (2 * r * ell) + 2 ∧
      ((r + 1) * (bfib * (M * 2 ^ r) ^ r) < S.card →
        ∃ (W : Submodule F2 V) (s : ℕ), 0 < s ∧ s ≤ r ∧
          (∃ p ∈ S, p.W ≤ W ∧ Module.finrank F2 p.W + s = Module.finrank F2 W) ∧
          τ ^ 4 / (8 * 2 ^ (4 * s)) ≤ Soundness.agrTOn F (ell / 10) W) := by
  classical
  obtain ⟨M₀, hM₀pos, hM₀le, hM₀⟩ := exists_uniform_petal_count ell N r τ hτ hτ1 hτN hell
  refine ⟨max M₀ 2, by omega, ?_, fun hbig => ?_⟩
  · have h1 : (2 : ℝ) ≤ 2 ^ (2 * r * ell) + 1 := by
      have : (1 : ℝ) ≤ 2 ^ (2 * r * ell) := one_le_pow₀ (by norm_num)
      linarith
    have hcast : ((max M₀ 2 : ℕ) : ℝ) = max (M₀ : ℝ) 2 := by push_cast; rfl
    have hM : max (M₀ : ℝ) 2 ≤ 2 ^ (2 * r * ell) + 1 := max_le hM₀le h1
    rw [hcast]
    linarith
  obtain ⟨i, hi1, hir, T, hTsub, hTcard, W, s, hsi, hspos, hWcodim, hTW, hTmeet⟩ :=
    exists_sunflower_of_large S r bfib (max M₀ 2) hS hfib (le_max_right _ _) hbig
  obtain ⟨m, hm0, hmM, hmass⟩ := hM₀ s hspos (le_trans hsi hir)
  -- every petal has codimension `i` in `V`, hence codimension `s` in `W`
  have hclass : ∀ p ∈ S.filter fun p => submoduleCodim p.W = i, submoduleCodim p.W = i :=
    fun p hp => (Finset.mem_filter.1 hp).2
  have hpetal : ∀ U ∈ T, Module.finrank F2 U + s = Module.finrank F2 W := by
    intro U hU
    have hcodU : submoduleCodim U = i := codim_of_mem_image hclass (hTsub hU)
    have hUV : Module.finrank F2 V = Module.finrank F2 U + i :=
      finrank_eq_of_submoduleCodim hcodU
    omega
  have hWdim : ell ≤ Module.finrank F2 W := by omega
  have hTS : T ⊆ S.image Pair.W :=
    le_trans hTsub (Finset.image_subset_image (Finset.filter_subset _ _))
  refine ⟨W, s, hspos, le_trans hsi hir, ?_, ?_⟩
  · -- a witness petal, for the caller's maximality argument
    obtain ⟨U, hU⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨pick, hpick⟩ := exists_pick_of_subset_image hTS
    exact ⟨pick U, (hpick U hU).1, by rw [(hpick U hU).2]; exact hTW U hU,
      by rw [(hpick U hU).2]; exact hpetal U hU⟩
  · rw [← keyOne_bound_eq s ell τ]
    refine le_agrTOn_of_petals hτ F τv S W hWdim T hTS hTW hpetal ?_ hSocc (fun p hp _ => hSτ p hp) hSdim m ?_ hmass
    · intro U hU U' hU' hne
      exact (hTmeet U hU U' hU' hne).symm
    · omega

open Boolean Grassmann
open Classical in
/-- **The zoom-out step, with the petals measured at their own threshold.**

The petals of the sunflower all have codimension `i`, the class the pigeonhole selected, so their
agreement is bounded below by `τ_i`, not merely by the uniform `τ_0`, which is too weak for the
later occurrence step.  `i` is therefore returned alongside `s`, and the resulting bound is stated
at `τ_i`. -/
theorem exists_agrTOn_of_large_list_vec {V : Type} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell N r bfib : ℕ} {τv : ℕ → ℝ}
    (hpos : ∀ i, 1 ≤ i → i ≤ r → 0 < τv i)
    (hle1 : ∀ i, 1 ≤ i → i ≤ r → τv i ≤ 1)
    (hNv : ∀ i, 1 ≤ i → i ≤ r → 1 ≤ τv i ^ 2 * 2 ^ N)
    (hell : 10 * (N + 4) ≤ ell)
    (F : Assignment ell V) (S : Finset (Pair V))
    (hdimV : ell + r ≤ Module.finrank F2 V)
    (hS : ∀ p ∈ S, submoduleCodim p.W ≤ r)
    (hfib : ∀ U : Submodule F2 V, (S.filter fun p => p.W = U).card ≤ bfib)
    (hSocc : ∀ p ∈ S, Occurs F τv p)
    (hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ 2 ^ (2 * r * ell) + 2 ∧
      ((r + 1) * (bfib * (M * 2 ^ r) ^ r) < S.card →
        ∃ (W : Submodule F2 V) (i s : ℕ), 1 ≤ i ∧ i ≤ r ∧ 0 < s ∧ s ≤ i ∧
          (∃ p ∈ S, p.W ≤ W ∧ Module.finrank F2 p.W + s = Module.finrank F2 W
            ∧ submoduleCodim p.W = i) ∧
          τv i ^ 4 / (8 * 2 ^ (4 * s)) ≤ Soundness.agrTOn F (ell / 10) W) := by
  classical
  obtain ⟨M₀, hM₀pos, hM₀le, hM₀⟩ :=
    exists_uniform_petal_count_vec ell N r τv hpos hle1 hNv hell
  refine ⟨max M₀ 2, by omega, ?_, fun hbig => ?_⟩
  · have h1 : (2 : ℝ) ≤ 2 ^ (2 * r * ell) + 1 := by
      have : (1 : ℝ) ≤ 2 ^ (2 * r * ell) := one_le_pow₀ (by norm_num)
      linarith
    have hcast : ((max M₀ 2 : ℕ) : ℝ) = max (M₀ : ℝ) 2 := by push_cast; rfl
    have hM : max (M₀ : ℝ) 2 ≤ 2 ^ (2 * r * ell) + 1 := max_le hM₀le h1
    rw [hcast]
    linarith
  · obtain ⟨i, hi1, hir, T, hTsub, hTcard, W, s, hsi, hspos, hWcodim, hTW, hTmeet⟩ :=
      exists_sunflower_of_large S r bfib (max M₀ 2) hS hfib (le_max_right _ _) hbig
    obtain ⟨m, hm0, hmM, hmsharp, hmass⟩ := hM₀ i hi1 hir s hspos (le_trans hsi hir)
    -- the petals all lie in the codimension-`i` class
    have hclass : ∀ p ∈ S.filter fun p => submoduleCodim p.W = i, submoduleCodim p.W = i :=
      fun p hp => (Finset.mem_filter.1 hp).2
    have hpetal : ∀ U ∈ T, Module.finrank F2 U + s = Module.finrank F2 W := by
      intro U hU
      have hcodU : submoduleCodim U = i := codim_of_mem_image hclass (hTsub hU)
      have hUV : Module.finrank F2 V = Module.finrank F2 U + i :=
        finrank_eq_of_submoduleCodim hcodU
      omega
    have hWdim : ell ≤ Module.finrank F2 W := by omega
    have hTS : T ⊆ S.image Pair.W :=
      le_trans hTsub (Finset.image_subset_image (Finset.filter_subset _ _))
    refine ⟨W, i, s, hi1, hir, hspos, hsi, ?_, ?_⟩
    · obtain ⟨U, hU⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨pick, hpick⟩ := exists_pick_of_subset_image hTS
      exact ⟨pick U, (hpick U hU).1, by rw [(hpick U hU).2]; exact hTW U hU,
        by rw [(hpick U hU).2]; exact hpetal U hU,
        by rw [(hpick U hU).2]; exact codim_of_mem_image hclass (hTsub hU)⟩
    · rw [← keyOne_bound_eq s ell (τv i)]
      refine le_agrTOn_of_petals (hpos i hi1 hir) F τv S W hWdim T hTS hTW hpetal ?_ hSocc
        ?_ hSdim m ?_ hmass
      · intro U hU U' hU' hne
        exact (hTmeet U hU U' hU' hne).symm
      · -- a petal's pair has codimension exactly `i`, so `τ_i` bounds its agreement
        intro p hp hpT
        have : submoduleCodim p.W = i := codim_of_mem_image hclass (hTsub hpT)
        rw [this]
      · omega

open Boolean Grassmann
open Classical in
/-- **The zoom-out step, returning the petal family and the good event's mass.**

`exists_agrTOn_of_large_list_vec` keeps only the agreement-test bound, which is all the
global-linearity step (`exists_global_of_sunflower`) needs.  The second key inequality operates on
the good event itself, so it needs the family too, and the same family, from the same sunflower.
This returns both, with the two bounds being the same number `τ_i⁴/(8·2^{4s})`
(`keyOne_bound_eq`). -/
theorem exists_petal_data_of_large_list {V : Type} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell N r bfib : ℕ} {τv : ℕ → ℝ}
    (hpos : ∀ i, 1 ≤ i → i ≤ r → 0 < τv i)
    (hle1 : ∀ i, 1 ≤ i → i ≤ r → τv i ≤ 1)
    (hNv : ∀ i, 1 ≤ i → i ≤ r → 1 ≤ τv i ^ 2 * 2 ^ N)
    (hell : 10 * (N + 4) ≤ ell)
    (F : Assignment ell V) (S : Finset (Pair V))
    (hdimV : ell + r ≤ Module.finrank F2 V)
    (hS : ∀ p ∈ S, submoduleCodim p.W ≤ r)
    (hfib : ∀ U : Submodule F2 V, (S.filter fun p => p.W = U).card ≤ bfib)
    (hSocc : ∀ p ∈ S, Occurs F τv p)
    (hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ 2 ^ (2 * r * ell) + 2 ∧
      ((r + 1) * (bfib * (M * 2 ^ r) ^ r) < S.card →
        ∃ (W : Submodule F2 V) (i s : ℕ), 1 ≤ i ∧ i ≤ r ∧ 0 < s ∧ s ≤ i ∧
          ell ≤ Module.finrank F2 W ∧
          (∃ p ∈ S, p.W ≤ W ∧ Module.finrank F2 p.W + s = Module.finrank F2 W
            ∧ submoduleCodim p.W = i) ∧
          ∃ (I : Finset (Submodule F2 V)) (Wi : Submodule F2 V → Submodule F2 V)
            (g : ∀ U, LocalFun (Wi U)),
            I.Nonempty ∧
            (∀ U ∈ I, Wi U ≤ W) ∧
            (∀ U ∈ I, Module.finrank F2 (Wi U) + s = Module.finrank F2 W) ∧
            (∀ U ∈ I, ell ≤ Module.finrank F2 (Wi U)) ∧
            (∀ U ∈ I, ∀ U' ∈ I, U ≠ U' →
              Module.finrank F2 ↥(Wi U ⊓ Wi U') + 2 * s = Module.finrank F2 W) ∧
            (∀ U ∈ I, (⟨Wi U, g U⟩ : Pair V) ∈ S) ∧
            τv i ^ 4 / (8 * 2 ^ (4 * s))
              ≤ prob (flagWeight (ell / 10) ell W)
                (goodEvent (ell / 10) W I Wi F g) ∧
            τv i ^ 4 / (8 * 2 ^ (4 * s)) ≤ Soundness.agrTOn F (ell / 10) W) := by
  classical
  obtain ⟨M₀, hM₀pos, hM₀le, hM₀⟩ :=
    exists_uniform_petal_count_vec ell N r τv hpos hle1 hNv hell
  refine ⟨max M₀ 2, by omega, ?_, fun hbig => ?_⟩
  · have h1 : (2 : ℝ) ≤ 2 ^ (2 * r * ell) + 1 := by
      have : (1 : ℝ) ≤ 2 ^ (2 * r * ell) := one_le_pow₀ (by norm_num)
      linarith
    have hcast : ((max M₀ 2 : ℕ) : ℝ) = max (M₀ : ℝ) 2 := by push_cast; rfl
    have hM : max (M₀ : ℝ) 2 ≤ 2 ^ (2 * r * ell) + 1 := max_le hM₀le h1
    rw [hcast]
    linarith
  · obtain ⟨i, hi1, hir, T, hTsub, hTcard, W, s, hsi, hspos, hWcodim, hTW, hTmeet⟩ :=
      exists_sunflower_of_large S r bfib (max M₀ 2) hS hfib (le_max_right _ _) hbig
    obtain ⟨m, hm0, hmM, hmsharp, hmass⟩ := hM₀ i hi1 hir s hspos (le_trans hsi hir)
    have hclass : ∀ p ∈ S.filter fun p => submoduleCodim p.W = i, submoduleCodim p.W = i :=
      fun p hp => (Finset.mem_filter.1 hp).2
    have hpetal : ∀ U ∈ T, Module.finrank F2 U + s = Module.finrank F2 W := by
      intro U hU
      have hcodU : submoduleCodim U = i := codim_of_mem_image hclass (hTsub hU)
      have hUV : Module.finrank F2 V = Module.finrank F2 U + i :=
        finrank_eq_of_submoduleCodim hcodU
      omega
    have hWdim : ell ≤ Module.finrank F2 W := by omega
    have hTS : T ⊆ S.image Pair.W :=
      le_trans hTsub (Finset.image_subset_image (Finset.filter_subset _ _))
    obtain ⟨I, Wi, g, hIcard, hIW, hIcodim, hIdim, hImeet, hImem, hIagr⟩ :=
      exists_petal_family (s := s) (hpos i hi1 hir) F τv S W T hTS hTW hpetal
        (fun U hU U' hU' hne => (hTmeet U hU U' hU' hne).symm) hSocc
        (fun p hp hpT => by rw [codim_of_mem_image hclass (hTsub hpT)]) hSdim m (by omega)
    have hτi : 0 < τv i := hpos i hi1 hir
    refine ⟨W, i, s, hi1, hir, hspos, hsi, hWdim, ?_, I, Wi, g, ?_, hIW, hIcodim, hIdim,
      hImeet, hImem, ?_, ?_⟩
    · obtain ⟨U, hU⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨pick, hpick⟩ := exists_pick_of_subset_image hTS
      exact ⟨pick U, (hpick U hU).1, by rw [(hpick U hU).2]; exact hTW U hU,
        by rw [(hpick U hU).2]; exact hpetal U hU,
        by rw [(hpick U hU).2]; exact codim_of_mem_image hclass (hTsub hU)⟩
    · exact Finset.card_pos.1 (by omega)
    · rw [← keyOne_bound_eq s ell (τv i)]
      refine le_trans hmass ?_
      rw [← hIcard]
      exact le_prob_goodEvent (Nat.div_le_self ell 10) hWdim I Wi F g hIW hIcodim hImeet
        (by positivity) hIagr
    · rw [← keyOne_bound_eq s ell (τv i)]
      refine le_trans hmass ?_
      rw [← hIcard]
      exact le_agrTOn_of_sunflower (Nat.div_le_self ell 10) hWdim I Wi F g hIW hIcodim hImeet
        (by positivity) hIagr

open Boolean Grassmann
open Classical in
/-- **The petal family at the sharp transfer.**  `exists_petal_family` with
`le_avgOn_of_occurs_sharp` in place of `le_avgOn_of_occurs`: the agreement density is
`τ/(2·2^{sℓ})` rather than `τ/2^{s(ℓ+1)}`. -/
theorem exists_petal_family_sharp {V : Type*} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell s : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (F : Assignment ell V) (τv : ℕ → ℝ) (S : Finset (Pair V)) (W : Submodule F2 V)
    (T : Finset (Submodule F2 V)) (hTsub : T ⊆ S.image Pair.W)
    (hTW : ∀ U ∈ T, U ≤ W)
    (hTcodim : ∀ U ∈ T, Module.finrank F2 U + s = Module.finrank F2 W)
    (hTmeet : ∀ U ∈ T, ∀ U' ∈ T, U ≠ U' →
      Module.finrank F2 ↥(U ⊓ U') + 2 * s = Module.finrank F2 W)
    (hSocc : ∀ p ∈ S, Occurs F τv p)
    (hSτ : ∀ p ∈ S, p.W ∈ T → τ ≤ τv (submoduleCodim p.W))
    (hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W)
    (hsmall : 2 * (s : ℝ)
      * ((2 : ℝ) ^ (ell + 1) / 2 ^ (Module.finrank F2 W - s + 1)) ≤ 1)
    (m : ℕ) (hmT : m ≤ T.card) :
    ∃ (I : Finset (Submodule F2 V)) (Wi : Submodule F2 V → Submodule F2 V)
      (g : ∀ U, LocalFun (Wi U)),
      I.card = m ∧ (∀ U ∈ I, Wi U ≤ W) ∧
      (∀ U ∈ I, Module.finrank F2 (Wi U) + s = Module.finrank F2 W) ∧
      (∀ U ∈ I, ell ≤ Module.finrank F2 (Wi U)) ∧
      (∀ U ∈ I, ∀ U' ∈ I, U ≠ U' →
        Module.finrank F2 ↥(Wi U ⊓ Wi U') + 2 * s = Module.finrank F2 W) ∧
      (∀ U ∈ I, (⟨Wi U, g U⟩ : Pair V) ∈ S) ∧
      (∀ U ∈ I, τ / (2 * 2 ^ (s * ell))
        ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L => if AgreesWith F (Wi U) (g U) L then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hmT
  obtain ⟨pick, hpick⟩ := exists_pick_of_subset_image (le_trans hT'sub hTsub)
  have hpickW : ∀ U ∈ T', (pick U).W = U := fun U hU => (hpick U hU).2
  have hpickS : ∀ U ∈ T', pick U ∈ S := fun U hU => (hpick U hU).1
  refine ⟨T', fun U => (pick U).W, fun U => (pick U).g, hT'card, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    show (pick U).W ≤ W
    rw [hpickW U hU]
    exact hTW U (hT'sub hU)
  · intro U hU
    show Module.finrank F2 ↥((pick U).W) + s = Module.finrank F2 ↥W
    rw [hpickW U hU]
    exact hTcodim U (hT'sub hU)
  · intro U hU
    show ell ≤ Module.finrank F2 ↥((pick U).W)
    exact hSdim _ (hpickS U hU)
  · intro U hU U' hU' hne
    show Module.finrank F2 ↥((pick U).W ⊓ (pick U').W) + 2 * s = Module.finrank F2 ↥W
    rw [hpickW U hU, hpickW U' hU']
    exact hTmeet U (hT'sub hU) U' (hT'sub hU') hne
  · intro U hU
    exact hpickS U hU
  · intro U hU
    have hpS : pick U ∈ S := hpickS U hU
    have hpT : (pick U).W ∈ T := by rw [hpickW U hU]; exact hT'sub hU
    have hτ0 : 0 ≤ τv (submoduleCodim (pick U).W) := le_trans (le_of_lt hτ) (hSτ _ hpS hpT)
    have hstep := le_avgOn_of_occurs_sharp (s := s) (W := W) (hSocc _ hpS)
      (by rw [hpickW U hU]; exact hTW U (hT'sub hU))
      (by rw [hpickW U hU]; exact hTcodim U (hT'sub hU))
      (hSdim _ hpS) hsmall hτ0
    refine le_trans ?_ hstep
    exact div_le_div_of_nonneg_right (hSτ _ hpS hpT) (by positivity)

open Boolean Grassmann
open Classical in
/-- **The zoom-out step at the sharp constants.**  The version of
`exists_petal_data_of_large_list` built on `exists_uniform_petal_count_vec_sharp` and
`exists_petal_family_sharp`.  The two bounds are `99τ_i⁴/6400`, independent of `s`, which is
what lets the threshold recursion close. -/
theorem exists_petal_data_of_large_list_sharp {V : Type*} [AddCommGroup V] [Module F2 V]
    [Finite V] [Module.Finite F2 V] {ell r bfib : ℕ} {τv : ℕ → ℝ}
    (hpos : ∀ i, 1 ≤ i → i ≤ r → 0 < τv i)
    (hle1 : ∀ i, 1 ≤ i → i ≤ r → τv i ≤ 1)
    (hbig800 : ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ r →
      800 ≤ τv i ^ 2 * 2 ^ (s * (2 * ell - ell / 10)))
    (hsmallW : ∀ (W : Submodule F2 V) (s : ℕ), s ≤ r → 2 * ell ≤ Module.finrank F2 W →
      2 * (s : ℝ) * ((2 : ℝ) ^ (ell + 1) / 2 ^ (Module.finrank F2 W - s + 1)) ≤ 1)
    (F : Assignment ell V) (S : Finset (Pair V))
    (hdimV : 2 * ell + r ≤ Module.finrank F2 V)
    (hS : ∀ p ∈ S, submoduleCodim p.W ≤ r)
    (hfib : ∀ U : Submodule F2 V, (S.filter fun p => p.W = U).card ≤ bfib)
    (hSocc : ∀ p ∈ S, Occurs F τv p)
    (hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ 2 ^ (2 * r * ell) + 2 ∧
      ((r + 1) * (bfib * (M * 2 ^ r) ^ r) < S.card →
        ∃ (W : Submodule F2 V) (i s : ℕ), 1 ≤ i ∧ i ≤ r ∧ 0 < s ∧ s ≤ i ∧
          ell ≤ Module.finrank F2 W ∧
          (∃ p ∈ S, p.W ≤ W ∧ Module.finrank F2 p.W + s = Module.finrank F2 W
            ∧ submoduleCodim p.W = i) ∧
          ∃ (I : Finset (Submodule F2 V)) (Wi : Submodule F2 V → Submodule F2 V)
            (g : ∀ U, LocalFun (Wi U)),
            I.Nonempty ∧ (I.card : ℝ) ≤ τv i ^ 2 * 2 ^ (s * (2 * ell - ell / 10)) / 8 ∧
            (∀ U ∈ I, Wi U ≤ W) ∧
            (∀ U ∈ I, Module.finrank F2 (Wi U) + s = Module.finrank F2 W) ∧
            (∀ U ∈ I, ell ≤ Module.finrank F2 (Wi U)) ∧
            (∀ U ∈ I, ∀ U' ∈ I, U ≠ U' →
              Module.finrank F2 ↥(Wi U ⊓ Wi U') + 2 * s = Module.finrank F2 W) ∧
            (∀ U ∈ I, (⟨Wi U, g U⟩ : Pair V) ∈ S) ∧
            99 * τv i ^ 4 / 6400
              ≤ prob (flagWeight (ell / 10) ell W) (goodEvent (ell / 10) W I Wi F g) ∧
            99 * τv i ^ 4 / 6400 ≤ Soundness.agrTOn F (ell / 10) W) := by
  classical
  obtain ⟨M₀, hM₀pos, hM₀le, hM₀⟩ :=
    exists_uniform_petal_count_vec_sharp ell r τv hpos hle1 hbig800
  refine ⟨max M₀ 2, by omega, ?_, fun hbig => ?_⟩
  · have h1 : (2 : ℝ) ≤ 2 ^ (2 * r * ell) + 1 := by
      have : (1 : ℝ) ≤ 2 ^ (2 * r * ell) := one_le_pow₀ (by norm_num)
      linarith
    have hcast : ((max M₀ 2 : ℕ) : ℝ) = max (M₀ : ℝ) 2 := by push_cast; rfl
    have hM : max (M₀ : ℝ) 2 ≤ 2 ^ (2 * r * ell) + 1 := max_le hM₀le h1
    rw [hcast]
    linarith
  · obtain ⟨i, hi1, hir, T, hTsub, hTcard, W, s, hsi, hspos, hWcodim, hTW, hTmeet⟩ :=
      exists_sunflower_of_large S r bfib (max M₀ 2) hS hfib (le_max_right _ _) hbig
    obtain ⟨m, hm0, hmM, hmsharp, hmass⟩ := hM₀ i hi1 hir s hspos (le_trans hsi hir)
    have hclass : ∀ p ∈ S.filter fun p => submoduleCodim p.W = i, submoduleCodim p.W = i :=
      fun p hp => (Finset.mem_filter.1 hp).2
    have hpetal : ∀ U ∈ T, Module.finrank F2 U + s = Module.finrank F2 W := by
      intro U hU
      have hcodU : submoduleCodim U = i := codim_of_mem_image hclass (hTsub hU)
      have hUV : Module.finrank F2 V = Module.finrank F2 U + i :=
        finrank_eq_of_submoduleCodim hcodU
      omega
    have hWdim : ell ≤ Module.finrank F2 W := by omega
    have hTS : T ⊆ S.image Pair.W :=
      le_trans hTsub (Finset.image_subset_image (Finset.filter_subset _ _))
    have hτi : 0 < τv i := hpos i hi1 hir
    obtain ⟨I, Wi, g, hIcard, hIW, hIcodim, hIdim, hImeet, hImem, hIagr⟩ :=
      exists_petal_family_sharp (s := s) hτi F τv S W T hTS hTW hpetal
        (fun U hU U' hU' hne => (hTmeet U hU U' hU' hne).symm) hSocc
        (fun p hp hpT => by rw [codim_of_mem_image hclass (hTsub hpT)]) hSdim
        (hsmallW W s (le_trans hsi hir) (by omega)) m (by omega)
    refine ⟨W, i, s, hi1, hir, hspos, hsi, hWdim, ?_, I, Wi, g, ?_, ?_, hIW, hIcodim, hIdim,
      hImeet, hImem, ?_, ?_⟩
    · obtain ⟨U, hU⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨pick, hpick⟩ := exists_pick_of_subset_image hTS
      exact ⟨pick U, (hpick U hU).1, by rw [(hpick U hU).2]; exact hTW U hU,
        by rw [(hpick U hU).2]; exact hpetal U hU,
        by rw [(hpick U hU).2]; exact codim_of_mem_image hclass (hTsub hU)⟩
    · exact Finset.card_pos.1 (by omega)
    · rw [hIcard]; exact hmsharp
    · refine le_trans hmass ?_
      rw [← hIcard]
      exact le_prob_goodEvent (Nat.div_le_self ell 10) hWdim I Wi F g hIW hIcodim hImeet
        (by positivity) hIagr
    · refine le_trans hmass ?_
      rw [← hIcard]
      exact le_agrTOn_of_sunflower (Nat.div_le_self ell 10) hWdim I Wi F g hIW hIcodim hImeet
        (by positivity) hIagr

end UniqueGames.DKKMS
