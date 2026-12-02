import PCP.DinurHarsha.Definitions
import PCP.DinurHarsha.Lemma25

/-!
# Theorem 4.1 — composition of robust PCP with PCP decoder

This file formalises the composition theorem from Section 4 of Dinur–Harsha,
*Composition of low-error 2-query PCPs using decodable PCPs*: given a regular
outer robust PCP verifier `V` with robust soundness `Δ` and an inner PCP
decoder `D` with input alphabet `V`'s proof alphabet, robust soundness `δ`,
and list size `L_size`, the composed verifier `V ⊛ D` (`CompositionSetup.compose`) has
robust soundness `Δ · L_size + δ` (`compose_robustSoundness`, which also assumes that the
outer windows are injective) and inherits completeness (`compose_complete`).

The composition's random string is `(i, r)` where `i` is an outer-proof
position and `r` is inner-randomness; the verifier:

1. Identifies the `D_deg` outer random strings `R_1, …, R_{D_deg}` that touch
   position `i` (using `V.IsRegular`).
2. For each `R_k`, finds the re-indexing `j_k` of `i` within
   `V.window x R_k`.
3. Runs the inner decoder `D` on the outer local predicate `V.predicate x R_k`
   at index `j_k` and randomness `r`, against the dedicated inner proof
   `π(R_k)` (a slice of the composed proof).
4. Accepts iff all `D_deg` decoder outputs agree and are non-`⊥`.

The soundness proof gives the `Δ · L_size + δ` bound via the list-decoding argument.
-/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section

/--
**Composition setup.** An outer regular robust PCP verifier with
proof degree `D_deg` together with an inner PCP decoder whose input alphabet, witness
length, and statement type match the outer's proof alphabet, query
complexity, and local-predicate type.
-/
structure CompositionSetup
    (Stmt α σ : Type*) (M Q m_in q_in D_deg : ℕ)
    (Rand_o Rand_in : Type*) [Fintype Rand_o] [Fintype Rand_in] where
  /-- Outer robust PCP verifier. -/
  V : RobustPCPVerifier Stmt α M Q Rand_o
  /-- Inner PCP decoder whose statement type is the outer local predicate. -/
  D : PCPDecoder ((Fin Q → α) → Prop) α Q σ m_in q_in Rand_in
  /-- Outer verifier is regular with proof degree `D_deg`. -/
  hReg : ∀ x : Stmt, V.IsRegular x D_deg
  /-- `D`'s validity coincides with predicate satisfaction (CircuitSat semantics).
  For a "circuit" predicate `f`, a witness `y` is valid for `D` precisely when
  `f y` holds. -/
  hValidWitness : ∀ (f : (Fin Q → α) → Prop) (y : Fin Q → α),
    D.validWitness f y ↔ f y

namespace CompositionSetup

variable {Stmt α σ : Type*} {M Q m_in q_in D_deg : ℕ}
variable {Rand_o Rand_in : Type*} [Fintype Rand_o] [Fintype Rand_in]
variable (S : CompositionSetup Stmt α σ M Q m_in q_in D_deg Rand_o Rand_in)

/--
Enumeration of the `D_deg` outer random strings that touch outer proof
position `i`. Indexed by `Fin D_deg` via the regularity hypothesis.
-/
def enumRand (x : Stmt) (i : Fin M) (k : Fin D_deg) : Rand_o := by
  classical
  haveI hbound : k.val < (S.V.participatingRands x i).card := by
    rw [S.hReg x i]; exact k.isLt
  exact ((S.V.participatingRands x i).equivFin.symm ⟨k.val, hbound⟩).val

/--
`enumRand` always returns a random string that touches `i`.
-/
theorem enumRand_mem (x : Stmt) (i : Fin M) (k : Fin D_deg) :
    S.enumRand x i k ∈ S.V.participatingRands x i := by
  classical
  unfold enumRand
  exact ((S.V.participatingRands x i).equivFin.symm _).2

/-- The participation means there is some query `j` of `V` reading `i`. -/
theorem enumRand_exists_index (x : Stmt) (i : Fin M) (k : Fin D_deg) :
    ∃ j : Fin Q, S.V.window x (S.enumRand x i k) j = i := by
  classical
  have h := S.enumRand_mem x i k
  unfold RobustPCPVerifier.participatingRands at h
  exact (Finset.mem_filter.mp h).2

/-- Re-indexing of `i` within the `k`-th window: a query index `j` such
that `V.window x (R_k) j = i`. -/
def reindex (x : Stmt) (i : Fin M) (k : Fin D_deg) : Fin Q :=
  Classical.choose (S.enumRand_exists_index x i k)

theorem window_reindex (x : Stmt) (i : Fin M) (k : Fin D_deg) :
    S.V.window x (S.enumRand x i k) (S.reindex x i k) = i :=
  Classical.choose_spec (S.enumRand_exists_index x i k)

/-! ### The composed verifier `V ⊛ D` -/

/--
**Theorem 4.1 — composed verifier (construction).**

The random string of `V ⊛ D` is a pair `(i, r) : Fin M × Rand_in`. The
local view, indexed by `Fin (D_deg * q_in)` (split as `Fin D_deg × Fin q_in`
via `finProdFinEquiv`), reads the `D_deg` blocks of `q_in` symbols each
coming from `D`'s window on the corresponding inner proof slice.
-/
def compose [DecidableEq Rand_o] :
    RobustPCPVerifier Stmt σ (m_in * Fintype.card Rand_o) (D_deg * q_in)
      (Fin M × Rand_in) where
  window := fun x ir kl =>
    let kl' : Fin D_deg × Fin q_in := finProdFinEquiv.symm kl
    let R_k := S.enumRand x ir.1 kl'.1
    finProdFinEquiv
      (S.D.window (S.V.predicate x R_k) (S.reindex x ir.1 kl'.1) ir.2 kl'.2,
       Fintype.equivFin Rand_o R_k)
  predicate := fun x ir view =>
    ∃ a : α, ∀ k : Fin D_deg,
      S.D.decode (S.V.predicate x (S.enumRand x ir.1 k))
        (S.reindex x ir.1 k) ir.2
        (fun l => view (finProdFinEquiv (k, l))) = some a
  validProof := fun x _ => S.V.HasValidProof x

/-! ### Completeness of the composed verifier

The completeness proof (`compose_complete`) has three steps:

1. Outer completeness gives a globally accepting outer proof `outerProof`.
2. For each outer random string `R`, the inner decoder's completeness (applied to the local
   predicate `V.predicate x R` and the witness `V.localView x outerProof R`, which is valid
   by `hValidWitness`) yields an inner proof `π(R)` of length `m_in`
   (`innerProof_exists`).
3. The `π(R)` are assembled into a single composed proof. By
   `compose_window_block_eq`, each block-`k` decoder run sees the same data as running `D`
   on `(V.predicate x R_k, j_k, r, π(R_k))`, which by step 2 returns
   `some (outerProof i)`; so all blocks agree.
-/

/-- **Inner completeness step.** For each outer random string `R`,
applying `D.Completeness` to the predicate `V.predicate x R` and the
witness `V.localView x outerProof R` yields an inner proof whose `D.decode`
always returns the correct outer-view symbol. -/
theorem innerProof_exists
    (hD : S.D.Completeness)
    (x : Stmt) (outerProof : Fin M → α)
    (houterProof : ∀ R : Rand_o, S.V.predicate x R (S.V.localView x outerProof R))
    (R : Rand_o) :
    ∃ π : Fin m_in → σ,
      ∀ (j : Fin Q) (r : Rand_in),
        S.D.decode (S.V.predicate x R) j r
          (S.D.localView (S.V.predicate x R) π j r) =
          some (S.V.localView x outerProof R j) := by
  have hf : (S.V.predicate x R) (S.V.localView x outerProof R) := houterProof R
  have hvalid : S.D.validWitness (S.V.predicate x R) (S.V.localView x outerProof R) :=
    (S.hValidWitness _ _).mpr hf
  rcases hD _ _ hvalid with ⟨π, hπ⟩
  exact ⟨π, hπ⟩

/--
**Block-equality identity (composed window unfolding).**

For each `(i, r)` and `k`, the `k`-th block of the composed local view
on `π_composed` (where `π_composed` is built from per-`R` inner proofs)
equals `D`'s local view on the dedicated inner proof for the `k`-th
participating random string `R_k`.  The proof unpacks `finProdFinEquiv` and the
`Fintype.equivFin` bijection on `Rand_o` with `Equiv.symm_apply_apply`.
-/
theorem compose_window_block_eq
    [DecidableEq Rand_o]
    (innerProofs : Rand_o → (Fin m_in → σ))
    (x : Stmt) (i : Fin M) (r : Rand_in) (k : Fin D_deg) :
    (fun l : Fin q_in =>
        (fun pos : Fin (m_in * Fintype.card Rand_o) =>
          let p := finProdFinEquiv.symm pos
          innerProofs ((Fintype.equivFin Rand_o).symm p.2) p.1)
          (S.compose.window x (i, r) (finProdFinEquiv (k, l)))) =
      S.D.localView (S.V.predicate x (S.enumRand x i k))
        (innerProofs (S.enumRand x i k))
        (S.reindex x i k) r := by
  funext l
  -- The `(k, l)`-th query of the inner `finProdFinEquiv` recovers `(k, l)`
  -- via `Equiv.symm_apply_apply`, and likewise the outer one recovers
  -- `(D.window …, Fintype.equivFin Rand_o R_k)`.
  have hsymm_inner : finProdFinEquiv.symm (finProdFinEquiv (k, l)) = (k, l) :=
    finProdFinEquiv.symm_apply_apply _
  have h_divNat : (finProdFinEquiv (k, l)).divNat = k := by
    have := hsymm_inner
    rw [finProdFinEquiv_symm_apply] at this
    exact (Prod.mk.injEq _ _ _ _).mp this |>.1
  have h_modNat : (finProdFinEquiv (k, l)).modNat = l := by
    have := hsymm_inner
    rw [finProdFinEquiv_symm_apply] at this
    exact (Prod.mk.injEq _ _ _ _).mp this |>.2
  simp [compose, PCPDecoder.localView,
    finProdFinEquiv_symm_apply, h_divNat, h_modNat]

/--
**Theorem 4.1 — completeness.**

If both `V` and `D` have completeness, then so does the composed verifier.
-/
theorem compose_complete [DecidableEq Rand_o]
    (hV : S.V.Completeness)
    (hD : S.D.Completeness) :
    S.compose.Completeness := by
  classical
  intro x hVValid
  -- validity for the outer verifier
  have hVValid' : S.V.HasValidProof x := by
    rcases hVValid with ⟨_, h⟩
    exact h
  -- outer completeness: one outer proof accepted on every `R`
  rcases hV x hVValid' with ⟨outerProof, houterProof⟩
  -- inner completeness, one inner proof per `R`
  let innerProofs : Rand_o → (Fin m_in → σ) :=
    fun R => Classical.choose (S.innerProof_exists hD x outerProof houterProof R)
  have h_innerProofs_spec : ∀ R : Rand_o,
      ∀ (j : Fin Q) (r : Rand_in),
        S.D.decode (S.V.predicate x R) j r
          (S.D.localView (S.V.predicate x R) (innerProofs R) j r) =
          some (S.V.localView x outerProof R j) :=
    fun R => Classical.choose_spec (S.innerProof_exists hD x outerProof houterProof R)
  -- the composed proof concatenates the inner proofs
  let π_composed : Fin (m_in * Fintype.card Rand_o) → σ := fun pos =>
    let p := finProdFinEquiv.symm pos
    innerProofs ((Fintype.equivFin Rand_o).symm p.2) p.1
  refine ⟨π_composed, fun ir => ?_⟩
  refine ⟨outerProof ir.1, fun k => ?_⟩
  -- For each `k`, the `k`-th block decodes to `some (outerProof ir.1)`.
  show S.D.decode (S.V.predicate x (S.enumRand x ir.1 k))
        (S.reindex x ir.1 k) ir.2
        (fun l : Fin q_in =>
          π_composed (S.compose.window x ir (finProdFinEquiv (k, l)))) =
      some (outerProof ir.1)
  rw [show (fun l : Fin q_in =>
        π_composed (S.compose.window x ir (finProdFinEquiv (k, l)))) =
        S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
          (innerProofs (S.enumRand x ir.1 k))
          (S.reindex x ir.1 k) ir.2 from
      S.compose_window_block_eq innerProofs x ir.1 ir.2 k]
  -- inner completeness gives `some (V.localView x outerProof R_k j_k)`
  rw [h_innerProofs_spec (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2]
  -- `V.localView x outerProof R_k j_k = outerProof (V.window x R_k j_k) = outerProof ir.1`
  -- by `window_reindex`.
  congr 1
  show outerProof (S.V.window x (S.enumRand x ir.1 k) (S.reindex x ir.1 k)) = outerProof ir.1
  rw [S.window_reindex x ir.1 k]

/-! ### Soundness of the composed verifier (Theorem 4.1)

The robust soundness of `V ⊛ D` is `Δ · L_size + δ`. The paper's proof
(Section 4) decomposes the soundness sum into:

1. **Inconsistent part:** the average over `(i, r, k)` of the
   accepting-view agreement times the *inconsistency* indicator
   `1 - c_k(i, r)`, where `c_k(i, r) = 1` iff the closest-accepting-view's
   decoded value lies in the inner list-decoding `list(R_k)_{j_k}`. This
   part is bounded by `δ` using `D`'s robust list-decoding soundness.

2. **Consistent part:** the average of `c_k(i, r)` (over `(i, r, k)`).
   By Fact 2.1, this part is bounded by `L_size · Δ` once outer robust
   soundness is applied to a randomised outer proof `Π` defined by
   `Π_i := α(i, r)` (the closest-accepting decoded value).

The two parts are `inconsistent_part_bound` and `consistent_part_bound` (the latter uses
Fact 2.1, `fact_2_1`); both rely on the regularity reindexing `regularity_reindex`, which
turns averages over composed random strings `(i, r, k)` into averages over outer random
strings `R`.
-/

/-- **Set of accepting local views** at composed randomness `ir`: all views
`Fin (D_deg * q_in) → σ` satisfying the composed predicate `compose.predicate x ir`. -/
noncomputable def acceptingViews
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    (x : Stmt) (ir : Fin M × Rand_in) :
    Finset (Fin (D_deg * q_in) → σ) := by
  classical
  exact (Finset.univ : Finset (Fin (D_deg * q_in) → σ)).filter
    (S.compose.predicate x ir)

/-- **Closest accepting local view.** An accepting view achieving the
maximum agreement with `compose.localView x π' ir`, if any exists;
otherwise an arbitrary constant function. -/
noncomputable def closestAcceptingView
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ] [Nonempty σ]
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) :
    Fin (D_deg * q_in) → σ := by
  classical
  exact
    if h : (S.acceptingViews x ir).Nonempty then
      Classical.choose
        (Finset.exists_max_image (S.acceptingViews x ir)
          (agrPair (S.compose.localView x π' ir)) h)
    else fun _ => Classical.arbitrary σ

theorem closestAcceptingView_mem
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ] [Nonempty σ]
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in)
    (h : (S.acceptingViews x ir).Nonempty) :
    S.closestAcceptingView x π' ir ∈ S.acceptingViews x ir := by
  classical
  unfold closestAcceptingView
  rw [dite_eq_left h]
  exact (Classical.choose_spec
    (Finset.exists_max_image (S.acceptingViews x ir)
      (agrPair (S.compose.localView x π' ir)) h)).1

theorem closestAcceptingView_predicate
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ] [Nonempty σ]
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in)
    (h : (S.acceptingViews x ir).Nonempty) :
    S.compose.predicate x ir (S.closestAcceptingView x π' ir) := by
  classical
  have hmem := S.closestAcceptingView_mem x π' ir h
  rw [acceptingViews] at hmem
  exact (Finset.mem_filter.mp hmem).2

theorem closestAcceptingView_max
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ] [Nonempty σ]
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in)
    (h : (S.acceptingViews x ir).Nonempty)
    (w : Fin (D_deg * q_in) → σ) (hw : w ∈ S.acceptingViews x ir) :
    agrPair (S.compose.localView x π' ir) w ≤
      agrPair (S.compose.localView x π' ir) (S.closestAcceptingView x π' ir) := by
  classical
  unfold closestAcceptingView
  rw [dite_eq_left h]
  exact (Classical.choose_spec
    (Finset.exists_max_image (S.acceptingViews x ir)
      (agrPair (S.compose.localView x π' ir)) h)).2 w hw

/-- The `agrSet` of `compose.localView` against the accepting views equals
the agreement with the closest accepting view (when accepting views exist). -/
theorem agrSet_eq_closestAgr
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ] [Nonempty σ]
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in)
    (h : (S.acceptingViews x ir).Nonempty) :
    agrSet (S.compose.localView x π' ir) (S.acceptingViews x ir) =
      agrPair (S.compose.localView x π' ir) (S.closestAcceptingView x π' ir) := by
  classical
  -- agrSet is `(image agrPair).max'`. The closest view achieves the max.
  apply le_antisymm
  · -- agrSet ≤ closest agr
    unfold agrSet
    rw [dite_eq_left h]
    refine (Finset.max'_le _ _ _ ?_)
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    exact S.closestAcceptingView_max x π' ir h w hw
  · -- closest agr ≤ agrSet (since closest ∈ accepting)
    have hmem := S.closestAcceptingView_mem x π' ir h
    exact agrPair_le_agrSet (S.compose.localView x π' ir) hmem

/-- **Common decoded value of the closest accepting view.** If the closest
accepting view satisfies `compose.predicate`, then by definition there is
a common `a : α` to which every block decodes; pick that `a`. Otherwise
return an arbitrary `α`. -/
noncomputable def closestAlpha
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) :
    α := by
  classical
  exact
    if h : S.compose.predicate x ir (S.closestAcceptingView x π' ir)
      then Classical.choose h
      else Classical.arbitrary α

theorem closestAlpha_decode
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in)
    (h : S.compose.predicate x ir (S.closestAcceptingView x π' ir))
    (k : Fin D_deg) :
    S.D.decode (S.V.predicate x (S.enumRand x ir.1 k))
      (S.reindex x ir.1 k) ir.2
      (fun l => (S.closestAcceptingView x π' ir) (finProdFinEquiv (k, l))) =
      some (S.closestAlpha x π' ir) := by
  classical
  unfold closestAlpha
  rw [dite_eq_left h]
  exact Classical.choose_spec h k

/-- The R-slice of a composed proof, viewed as an inner proof of length `m_in`. -/
noncomputable def innerSlice [DecidableEq Rand_o]
    (π' : Fin (m_in * Fintype.card Rand_o) → σ) (R : Rand_o) :
    Fin m_in → σ :=
  fun j => π' (finProdFinEquiv (j, Fintype.equivFin Rand_o R))

/-- The `k`-th block of a `Fin (D * q) → σ` view. -/
def blockOfView {D q : ℕ} {σ : Type*} (k : Fin D) (v : Fin (D * q) → σ) :
    Fin q → σ :=
  fun l => v (finProdFinEquiv (k, l))

/-- **The composed local view's `k`-th block equals `D`'s local view on the
inner-slice proof.** Direct proof by unfolding `compose.localView` and
`compose.window`, applying `finProdFinEquiv_symm_apply`. -/
theorem composeLocalView_block_eq
    [DecidableEq Rand_o]
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) (k : Fin D_deg) :
    blockOfView k (S.compose.localView x π' ir) =
      S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
        (innerSlice π' (S.enumRand x ir.1 k))
        (S.reindex x ir.1 k) ir.2 := by
  classical
  funext l
  -- The `(k, l)`-th composed query recovers `(k, l)` via `Equiv.symm_apply_apply`.
  have h_symm : finProdFinEquiv.symm (finProdFinEquiv (k, l)) = (k, l) :=
    finProdFinEquiv.symm_apply_apply _
  have h_divNat : (finProdFinEquiv (k, l)).divNat = k := by
    have := h_symm; rw [finProdFinEquiv_symm_apply] at this
    exact (Prod.mk.injEq _ _ _ _).mp this |>.1
  have h_modNat : (finProdFinEquiv (k, l)).modNat = l := by
    have := h_symm; rw [finProdFinEquiv_symm_apply] at this
    exact (Prod.mk.injEq _ _ _ _).mp this |>.2
  simp [blockOfView, RobustPCPVerifier.localView, compose, innerSlice,
    PCPDecoder.localView, finProdFinEquiv_symm_apply, h_divNat, h_modNat]

/-- **Block decomposition of `agrPair`.** For views over `Fin (D * q)`,
pairwise agreement equals the average of per-block agreements (when `D, q > 0`).
-/
theorem agrPair_block_decomp
    {D q : ℕ} {σ : Type*} [DecidableEq σ] (hD : 0 < D) (hq : 0 < q)
    (x y : Fin (D * q) → σ) :
    agrPair x y =
      (∑ k : Fin D, agrPair (blockOfView k x) (blockOfView k y)) / (D : ℝ) := by
  classical
  -- Indicator sum splits via the bijection `Fin (D * q) ≃ Fin D × Fin q`.
  have h_split :
      (∑ i : Fin (D * q), (if x i = y i then (1 : ℝ) else 0)) =
        ∑ k : Fin D, ∑ l : Fin q,
          (if blockOfView k x l = blockOfView k y l then (1 : ℝ) else 0) := by
    calc (∑ i : Fin (D * q), (if x i = y i then (1 : ℝ) else 0))
        = ∑ p : Fin D × Fin q,
            (if x (finProdFinEquiv p) = y (finProdFinEquiv p) then (1 : ℝ) else 0) :=
          (Equiv.sum_comp finProdFinEquiv _).symm
      _ = ∑ k : Fin D, ∑ l : Fin q,
            (if x (finProdFinEquiv (k, l)) = y (finProdFinEquiv (k, l)) then (1 : ℝ) else 0) := by
            rw [← Finset.univ_product_univ, Finset.sum_product]
      _ = ∑ k : Fin D, ∑ l : Fin q,
            (if blockOfView k x l = blockOfView k y l then (1 : ℝ) else 0) := by
            rfl
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDqne : ((D * q : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
  -- Both sides, multiplied by `D * q`, become the indicator sum of `h_split`.
  have h_lhs_clear :
      agrPair x y * ((D : ℝ) * (q : ℝ)) =
        (∑ i : Fin (D * q), (if x i = y i then (1 : ℝ) else 0)) := by
    unfold agrPair Probability.eventProb Probability.avg
    rw [Fintype.card_fin]
    push_cast
    field_simp
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : x i = y i
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  have h_rhs_clear :
      ((∑ k : Fin D, agrPair (blockOfView k x) (blockOfView k y)) / (D : ℝ)) *
          ((D : ℝ) * (q : ℝ)) =
        ∑ k : Fin D, ∑ l : Fin q,
          (if blockOfView k x l = blockOfView k y l then (1 : ℝ) else 0) := by
    have h_each : ∀ k : Fin D,
        agrPair (blockOfView k x) (blockOfView k y) * (q : ℝ) =
          ∑ l : Fin q,
            (if blockOfView k x l = blockOfView k y l then (1 : ℝ) else 0) := by
      intro k
      unfold agrPair Probability.eventProb Probability.avg
      rw [Fintype.card_fin]
      field_simp
      refine Finset.sum_congr rfl (fun l _ => ?_)
      by_cases h : blockOfView k x l = blockOfView k y l
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [div_mul_eq_mul_div, mul_comm (D : ℝ) (q : ℝ), ← mul_assoc, mul_div_assoc,
        div_self hDne, mul_one, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => h_each k)
  have h_eq_mul : agrPair x y * ((D : ℝ) * (q : ℝ)) =
      ((∑ k : Fin D, agrPair (blockOfView k x) (blockOfView k y)) / (D : ℝ)) *
        ((D : ℝ) * (q : ℝ)) := by
    rw [h_lhs_clear, h_rhs_clear, h_split]
  have hDq_ne : (D : ℝ) * (q : ℝ) ≠ 0 := mul_ne_zero hDne hqne
  exact mul_right_cancel₀ hDq_ne h_eq_mul

/-! ### Inner list-decoding data

`D.RobustSoundness L_size δ` is the proposition
`∀ (x : ((Fin Q → α) → Prop)) (π : Fin m_in → σ),
  ∃ (ℓ : ℕ) (_ : ℓ ≤ L_size) (witnesses : Fin ℓ → (Fin Q → α)),
    (∀ i, D.validWitness x (witnesses i)) ∧
    (Probability.avg (fun (j, r) => agrSet (D.localView ...) (BAD ...)) ≤ δ)`.

For the `R`-slice of a composed proof, the list size `ℓ` and the witnesses are chosen with
`Classical.choose` and named `innerListSize` and `innerListWitnesses`.
-/

/-- Size of `D`'s list-decoding output for the `R`-slice of `π'`. -/
noncomputable def innerListSize
    (S : CompositionSetup Stmt α σ M Q m_in q_in D_deg Rand_o Rand_in)
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ) (R : Rand_o) : ℕ :=
  Classical.choose (hD (S.V.predicate x R) (innerSlice π' R))

/-- The `D`-list witnesses for the `R`-slice of `π'`. -/
noncomputable def innerListWitnesses
    (S : CompositionSetup Stmt α σ M Q m_in q_in D_deg Rand_o Rand_in)
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ) (R : Rand_o) :
    Fin (innerListSize S hD x π' R) → (Fin Q → α) :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (hD (S.V.predicate x R) (innerSlice π' R))))

/-- `innerListSize ≤ L_size`. -/
theorem innerListSize_le
    (S : CompositionSetup Stmt α σ M Q m_in q_in D_deg Rand_o Rand_in)
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ) (R : Rand_o) :
    innerListSize S hD x π' R ≤ L_size :=
  Classical.choose (Classical.choose_spec
    (hD (S.V.predicate x R) (innerSlice π' R)))

/--
**Consistency indicator.** For each composed randomness `(i, r)` and
`k : Fin D_deg`, `c_k(i, r) = 1` iff the closest-accepting decoded value
`α(i, r)` is among the inner list-decoding witnesses of `R_k`'s slice
at position `j_k`.
-/
noncomputable def consistencyIndicator
    (S : CompositionSetup Stmt α σ M Q m_in q_in D_deg Rand_o Rand_in)
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) (k : Fin D_deg) : ℝ :=
  if ∃ i : Fin (innerListSize S hD x π' (S.enumRand x ir.1 k)),
       innerListWitnesses S hD x π' (S.enumRand x ir.1 k) i
         (S.reindex x ir.1 k) =
       S.closestAlpha x π' ir
    then (1 : ℝ) else 0

/-! ### Structural ingredients for the soundness proof -/

/-- **Randomized outer proof.** For each inner randomness `r`, the proof
`Π^r : Fin M → α` whose `i`-th symbol is the closest decoded value at
`(i, r)`. The paper builds this proof to contradict outer robust soundness.
-/
noncomputable def outerRandomProof
    (S : CompositionSetup Stmt α σ M Q m_in q_in D_deg Rand_o Rand_in)
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (r : Rand_in) : Fin M → α :=
  fun i => S.closestAlpha x π' (i, r)

/-- The consistency indicator rewritten using `outerRandomProof`. -/
theorem consistencyIndicator_eq_indicator
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) (k : Fin D_deg) :
    consistencyIndicator S hD x π' ir k =
      if ∃ t : Fin (innerListSize S hD x π' (S.enumRand x ir.1 k)),
           innerListWitnesses S hD x π' (S.enumRand x ir.1 k) t
             (S.reindex x ir.1 k) =
           outerRandomProof S x π' ir.2 ir.1
        then (1 : ℝ) else 0 := by
  rfl

/-- **The closest decoded value is the outer-proof symbol at `i`:**
`closestAlpha x π' (i, r) = outerRandomProof x π' r i` (by definition). -/
theorem closestAlpha_eq_outerRandomProof
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) :
    S.closestAlpha x π' ir = outerRandomProof S x π' ir.2 ir.1 := rfl

/-- **The inner list witnesses are valid (i.e., satisfy the per-`R` local predicate).** -/
theorem innerListWitnesses_valid
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ) (R : Rand_o)
    (t : Fin (innerListSize S hD x π' R)) :
    S.V.predicate x R (innerListWitnesses S hD x π' R t) := by
  classical
  -- The validity follows from `hD` (which says all chosen witnesses are valid)
  -- combined with `S.hValidWitness` (which states `D.validWitness f y ↔ f y`).
  have hspec := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (hD (S.V.predicate x R) (innerSlice π' R))))
  exact (S.hValidWitness _ _).mp (hspec.1 t)

/-- **`BAD(g_k)`**: the set of inner local views that decode to a value
*outside* the list-decoding (and not `⊥`). The inner robust soundness bounds
`agrSet(D.localView, badViews)` averaged over `(j, r)`. -/
noncomputable def badViews
    (S : CompositionSetup Stmt α σ M Q m_in q_in D_deg Rand_o Rand_in)
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (R : Rand_o) (j : Fin Q) (r : Rand_in) : Finset (Fin q_in → σ) := by
  classical
  exact (Finset.univ : Finset (Fin q_in → σ)).filter (fun w =>
    S.D.decode (S.V.predicate x R) j r w ≠ none ∧
      ∀ t : Fin (innerListSize S hD x π' R),
        S.D.decode (S.V.predicate x R) j r w ≠
          some (innerListWitnesses S hD x π' R t j))

/-- **When `c_k = 0`, the closest accepting view's `k`-th block is in `BAD`.**
This is the key step in the inconsistent-part bound: an accepting view that
decodes to a non-list value lies in `BAD(g_k)`. -/
theorem closestView_block_in_badViews_when_c_zero
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) (k : Fin D_deg)
    (h_accept : (S.acceptingViews x ir).Nonempty)
    (h_c_zero : consistencyIndicator S hD x π' ir k = 0) :
    blockOfView k (S.closestAcceptingView x π' ir) ∈
      badViews S hD x π' (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2 := by
  classical
  -- Closest view is accepting at `ir`, so the predicate holds at the view.
  have h_predicate : S.compose.predicate x ir (S.closestAcceptingView x π' ir) := by
    have hmem := S.closestAcceptingView_mem x π' ir h_accept
    unfold acceptingViews at hmem
    exact (Finset.mem_filter.mp hmem).2
  -- Thus the `k`-th block decodes to `some closestAlpha`.
  have h_block_decode := S.closestAlpha_decode x π' ir h_predicate k
  -- `c_k = 0` means `closestAlpha` is not in the witness column.
  have h_not_in_list : ¬ ∃ t : Fin (innerListSize S hD x π' (S.enumRand x ir.1 k)),
      innerListWitnesses S hD x π' (S.enumRand x ir.1 k) t (S.reindex x ir.1 k) =
        S.closestAlpha x π' ir := by
    intro h_ex
    rw [consistencyIndicator, ite_eq_left h_ex] at h_c_zero
    norm_num at h_c_zero
  -- The block satisfies both conditions of `badViews`:
  -- (1) decode ≠ none (because decode = some closestAlpha).
  -- (2) ∀ t, decode ≠ some (witnesses t j_k).
  unfold badViews
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · show S.D.decode (S.V.predicate x (S.enumRand x ir.1 k))
          (S.reindex x ir.1 k) ir.2 _ ≠ none
    show S.D.decode _ _ _ (fun l => S.closestAcceptingView x π' ir (finProdFinEquiv (k, l))) ≠ none
    rw [h_block_decode]
    exact Option.some_ne_none _
  · intro t
    show S.D.decode _ _ _ (fun l => S.closestAcceptingView x π' ir (finProdFinEquiv (k, l))) ≠ _
    rw [h_block_decode]
    intro h_eq
    have hh : innerListWitnesses S hD x π' (S.enumRand x ir.1 k) t (S.reindex x ir.1 k) =
        S.closestAlpha x π' ir := (Option.some_inj.mp h_eq).symm
    exact h_not_in_list ⟨t, hh⟩

/-- **The closest decoded value is always in the witness column when `c_k = 1`.**
This is the converse of `closestView_block_in_badViews_when_c_zero`. -/
theorem c_eq_one_iff_alpha_in_list
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) (k : Fin D_deg) :
    consistencyIndicator S hD x π' ir k = 1 ↔
      ∃ t : Fin (innerListSize S hD x π' (S.enumRand x ir.1 k)),
        innerListWitnesses S hD x π' (S.enumRand x ir.1 k) t (S.reindex x ir.1 k) =
          S.closestAlpha x π' ir := by
  unfold consistencyIndicator
  constructor
  · intro h
    by_contra hne
    rw [ite_eq_right hne] at h
    norm_num at h
  · intro h
    rw [ite_eq_left h]

/-- **Per-`(ir, k)` inner-bad-set bound.** When `c_k(ir) = 0`, the agreement
between the composed local view's `k`-th block and the closest accepting
view's `k`-th block is at most `agrSet(localView, badViews)`. -/
theorem agrPair_block_le_agrSet_badViews_when_c_zero
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) (k : Fin D_deg)
    (h_accept : (S.acceptingViews x ir).Nonempty)
    (h_c_zero : consistencyIndicator S hD x π' ir k = 0) :
    agrPair
      (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
        (innerSlice π' (S.enumRand x ir.1 k))
        (S.reindex x ir.1 k) ir.2)
      (blockOfView k (S.closestAcceptingView x π' ir))
    ≤
      agrSet
        (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
          (innerSlice π' (S.enumRand x ir.1 k))
          (S.reindex x ir.1 k) ir.2)
        (badViews S hD x π' (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2) := by
  apply agrPair_le_agrSet
  exact closestView_block_in_badViews_when_c_zero S hD x π' ir k h_accept h_c_zero

/-- **Consistency indicator is `0` or `1`.** -/
theorem consistencyIndicator_eq_zero_or_one
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) (k : Fin D_deg) :
    consistencyIndicator S hD x π' ir k = 0 ∨ consistencyIndicator S hD x π' ir k = 1 := by
  unfold consistencyIndicator
  by_cases h : ∃ t : Fin (innerListSize S hD x π' (S.enumRand x ir.1 k)),
      innerListWitnesses S hD x π' (S.enumRand x ir.1 k) t
        (S.reindex x ir.1 k) =
      S.closestAlpha x π' ir
  · right; rw [ite_eq_left h]
  · left; rw [ite_eq_right h]

/-- **Lifted per-`(ir, k)` bound.** For any `c_k ∈ {0, 1}`,
`agr_block_k · (1 - c_k) ≤ agrSet(localView, badViews_k)`. -/
theorem agr_block_mul_one_sub_c_le_agrSet_badViews
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) (k : Fin D_deg)
    (h_accept : (S.acceptingViews x ir).Nonempty) :
    agrPair
      (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
        (innerSlice π' (S.enumRand x ir.1 k))
        (S.reindex x ir.1 k) ir.2)
      (blockOfView k (S.closestAcceptingView x π' ir))
    * (1 - consistencyIndicator S hD x π' ir k) ≤
    agrSet
      (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
        (innerSlice π' (S.enumRand x ir.1 k))
        (S.reindex x ir.1 k) ir.2)
      (badViews S hD x π' (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2) := by
  rcases consistencyIndicator_eq_zero_or_one S hD x π' ir k with h_c | h_c
  · -- c_k = 0: agr_block · 1 ≤ agrSet badViews
    rw [h_c]; ring_nf
    exact agrPair_block_le_agrSet_badViews_when_c_zero S hD x π' ir k h_accept h_c
  · -- c_k = 1: agr_block · 0 = 0 ≤ agrSet (≥ 0)
    rw [h_c]; ring_nf
    exact agrSet_nonneg _ _

/-- **Injectivity of `enumRand` at a fixed position `i`.**
The underlying `Finset.equivFin` bijection gives this. -/
theorem enumRand_injective_per_i
    [DecidableEq Rand_o]
    (x : Stmt) (i : Fin M) :
    Function.Injective (fun k : Fin D_deg => S.enumRand x i k) := by
  classical
  intro k₁ k₂ h
  unfold enumRand at h
  -- h states that the .val components of two equivFin.symm applications agree;
  -- equivFin.symm is an Equiv (injective), and .val is also injective on Subtype.
  have hbound₁ : k₁.val < (S.V.participatingRands x i).card := by
    rw [S.hReg x i]; exact k₁.isLt
  have hbound₂ : k₂.val < (S.V.participatingRands x i).card := by
    rw [S.hReg x i]; exact k₂.isLt
  have hsub : ((S.V.participatingRands x i).equivFin.symm ⟨k₁.val, hbound₁⟩) =
              ((S.V.participatingRands x i).equivFin.symm ⟨k₂.val, hbound₂⟩) := by
    apply Subtype.ext
    exact h
  have hfin : (⟨k₁.val, hbound₁⟩ : Fin (S.V.participatingRands x i).card) =
              ⟨k₂.val, hbound₂⟩ :=
    (S.V.participatingRands x i).equivFin.symm.injective hsub
  exact Fin.ext (Fin.mk.injEq _ _ _ _ |>.mp hfin)

/-- **The participating-random-string enumeration is exhaustive.** For any
`R ∈ participatingRands x i`, there is a `k : Fin D_deg` mapping to `R`. -/
theorem enumRand_surj_of_mem
    [DecidableEq Rand_o]
    (x : Stmt) (i : Fin M) (R : Rand_o)
    (h : R ∈ S.V.participatingRands x i) :
    ∃ k : Fin D_deg, S.enumRand x i k = R := by
  classical
  let kFin : Fin (S.V.participatingRands x i).card :=
    (S.V.participatingRands x i).equivFin ⟨R, h⟩
  have hcard : (S.V.participatingRands x i).card = D_deg := S.hReg x i
  have hk_bound : kFin.val < D_deg := by
    have := kFin.isLt; omega
  refine ⟨⟨kFin.val, hk_bound⟩, ?_⟩
  unfold enumRand
  have h_subtype_eq :
      (⟨kFin.val, kFin.isLt⟩ : Fin (S.V.participatingRands x i).card) = kFin :=
    Fin.ext rfl
  show ((S.V.participatingRands x i).equivFin.symm
      ⟨kFin.val, kFin.isLt⟩).val = R
  rw [h_subtype_eq]
  show ((S.V.participatingRands x i).equivFin.symm
      ((S.V.participatingRands x i).equivFin ⟨R, h⟩)).val = R
  rw [Equiv.symm_apply_apply]

/-- **Regularity reindexing identity.** Under regularity and window injectivity,
the sum over `(i, k) ∈ Fin M × Fin D_deg` of `f(R_k(i), j_k(i))` equals the
sum over `(R, j) ∈ Rand_o × Fin Q` of `f(R, j)`. -/
theorem regularity_reindex
    [DecidableEq Rand_o]
    (x : Stmt) (hinj : S.V.WindowInjective x) (f : Rand_o → Fin Q → ℝ) :
    (∑ p : Fin M × Fin D_deg, f (S.enumRand x p.1 p.2) (S.reindex x p.1 p.2)) =
      ∑ q : Rand_o × Fin Q, f q.1 q.2 := by
  classical
  refine Finset.sum_bij
    (fun (p : Fin M × Fin D_deg) (_ : p ∈ Finset.univ) =>
      (S.enumRand x p.1 p.2, S.reindex x p.1 p.2))
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_ (fun _ _ => rfl)
  · -- injectivity
    rintro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ heq
    have hR : S.enumRand x i₁ k₁ = S.enumRand x i₂ k₂ :=
      (Prod.mk.injEq _ _ _ _).mp heq |>.1
    have hj : S.reindex x i₁ k₁ = S.reindex x i₂ k₂ :=
      (Prod.mk.injEq _ _ _ _).mp heq |>.2
    have hw₁ : S.V.window x (S.enumRand x i₁ k₁) (S.reindex x i₁ k₁) = i₁ :=
      S.window_reindex x i₁ k₁
    have hw₂ : S.V.window x (S.enumRand x i₂ k₂) (S.reindex x i₂ k₂) = i₂ :=
      S.window_reindex x i₂ k₂
    have hi : i₁ = i₂ := by
      rw [hR, hj] at hw₁; exact hw₁.symm.trans hw₂
    subst hi
    have hk : k₁ = k₂ := S.enumRand_injective_per_i x i₁ hR
    exact Prod.ext rfl hk
  · -- surjectivity
    rintro ⟨R, j⟩ _
    have hR_in : R ∈ S.V.participatingRands x (S.V.window x R j) := by
      unfold RobustPCPVerifier.participatingRands
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩
    obtain ⟨k, hk⟩ := S.enumRand_surj_of_mem x (S.V.window x R j) R hR_in
    refine ⟨(S.V.window x R j, k), Finset.mem_univ _, ?_⟩
    -- `enumRand x i k = R`; it remains to show `reindex x i k = j`
    refine Prod.ext hk ?_
    -- `reindex` picks a preimage of `i` under the window of `R`, which is injective
    change S.reindex x (S.V.window x R j) k = j
    apply hinj R
    have h_w := S.window_reindex x (S.V.window x R j) k
    rw [hk] at h_w
    exact h_w

/-- **Cardinality identity from regularity.** `M · D_deg = |Rand_o| · Q` under
regularity + window injectivity. Derived by applying `regularity_reindex`
with the constant `1`-function. -/
theorem regularity_card_identity
    [DecidableEq Rand_o]
    (x : Stmt) (hinj : S.V.WindowInjective x) :
    Fintype.card (Fin M × Fin D_deg) = Fintype.card (Rand_o × Fin Q) := by
  classical
  have h := S.regularity_reindex x hinj (fun _ _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- **Regularity-reindexed avg.** Same as `regularity_reindex` but in `Probability.avg`
form using the cardinality identity `M · D_deg = |Rand_o| · Q`. -/
theorem regularity_reindex_avg
    [DecidableEq Rand_o]
    (x : Stmt) (hinj : S.V.WindowInjective x) (f : Rand_o → Fin Q → ℝ) :
    Probability.avg (fun p : Fin M × Fin D_deg => f (S.enumRand x p.1 p.2) (S.reindex x p.1 p.2)) =
      Probability.avg (fun q : Rand_o × Fin Q => f q.1 q.2) := by
  classical
  unfold Probability.avg
  rw [S.regularity_reindex x hinj]
  congr 1
  exact_mod_cast S.regularity_card_identity x hinj

/-- **Regularity reindex with extra `Rand_in` factor.** Lifts `regularity_reindex`
to functions that also depend on a `Rand_in` argument. -/
theorem regularity_reindex_with_Rand_in
    [DecidableEq Rand_o]
    (x : Stmt) (hinj : S.V.WindowInjective x)
    (F : Rand_o → Fin Q → Rand_in → ℝ) :
    (∑ p : (Fin M × Fin D_deg) × Rand_in,
        F (S.enumRand x p.1.1 p.1.2) (S.reindex x p.1.1 p.1.2) p.2) =
      ∑ q : (Rand_o × Fin Q) × Rand_in, F q.1.1 q.1.2 q.2 := by
  classical
  -- write both sides as nested sums and apply `regularity_reindex` with
  -- `f(R, j) := Σ_r F(R, j, r)`
  rw [← @Finset.univ_product_univ (Fin M × Fin D_deg) Rand_in, Finset.sum_product]
  rw [← @Finset.univ_product_univ (Rand_o × Fin Q) Rand_in, Finset.sum_product]
  exact S.regularity_reindex x hinj (fun R j => ∑ r : Rand_in, F R j r)

/-- **Triple sum equality.** Under regularity + window injectivity, the sum over
`(i, r, k) ∈ Fin M × Rand_in × Fin D_deg` of `F(R_k(i), j_k(i), r)` equals the
sum over `(R, j, r) ∈ Rand_o × Fin Q × Rand_in` of `F(R, j, r)`.

Combines product reassociation with `regularity_reindex_with_Rand_in`. -/
theorem triple_sum_eq
    [DecidableEq Rand_o]
    (x : Stmt) (hinj : S.V.WindowInjective x)
    (F : Rand_o → Fin Q → Rand_in → ℝ) :
    (∑ q : (Fin M × Rand_in) × Fin D_deg,
        F (S.enumRand x q.1.1 q.2) (S.reindex x q.1.1 q.2) q.1.2) =
      (∑ q : Rand_o × (Fin Q × Rand_in), F q.1 q.2.1 q.2.2) := by
  classical
  -- reorder `((i, r), k)` to `((i, k), r)`
  have hA : (∑ q : (Fin M × Rand_in) × Fin D_deg,
              F (S.enumRand x q.1.1 q.2) (S.reindex x q.1.1 q.2) q.1.2) =
            (∑ p : (Fin M × Fin D_deg) × Rand_in,
              F (S.enumRand x p.1.1 p.1.2) (S.reindex x p.1.1 p.1.2) p.2) := by
    refine Finset.sum_bij'
      (fun (q : (Fin M × Rand_in) × Fin D_deg) _ => ((q.1.1, q.2), q.1.2))
      (fun (p : (Fin M × Fin D_deg) × Rand_in) _ => ((p.1.1, p.2), p.1.2))
      ?_ ?_ ?_ ?_ ?_
    · intro q _; exact Finset.mem_univ _
    · intro p _; exact Finset.mem_univ _
    · intro q _; rfl
    · intro p _; rfl
    · intro q _; rfl
  rw [hA, S.regularity_reindex_with_Rand_in x hinj F]
  -- reorder `((R, j), r)` to `(R, (j, r))`
  refine Finset.sum_bij'
    (fun (p : (Rand_o × Fin Q) × Rand_in) _ => (p.1.1, p.1.2, p.2))
    (fun (q : Rand_o × (Fin Q × Rand_in)) _ => ((q.1, q.2.1), q.2.2))
    ?_ ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_univ _
  · intro q _; exact Finset.mem_univ _
  · intro p _; rfl
  · intro q _; rfl
  · intro p _; rfl

/-- **Avg-rearrangement identity.** Under regularity + window injectivity,
the avg over `(i, r)` of `(∑_k F(R_k(i), j_k(i), r)) / D_deg` equals the
avg over `R ∈ Rand_o` of the avg over `(j, r) ∈ Fin Q × Rand_in` of `F(R, j, r)`. -/
theorem avg_sum_F_eq_avg_R_avg_jr
    [DecidableEq Rand_o]
    (x : Stmt) (hinj : S.V.WindowInjective x)
    (F : Rand_o → Fin Q → Rand_in → ℝ) :
    Probability.avg (fun ir : Fin M × Rand_in =>
        (∑ k : Fin D_deg, F (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2) /
          (D_deg : ℝ)) =
      Probability.avg (fun R : Rand_o =>
        Probability.avg (fun p : Fin Q × Rand_in => F R p.1 p.2)) := by
  classical
  have h_lhs_nested :
      (∑ ir : Fin M × Rand_in, ∑ k : Fin D_deg,
        F (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2) =
      (∑ q : (Fin M × Rand_in) × Fin D_deg,
        F (S.enumRand x q.1.1 q.2) (S.reindex x q.1.1 q.2) q.1.2) := by
    rw [← Finset.univ_product_univ
        (α := Fin M × Rand_in) (β := Fin D_deg)]
    rw [Finset.sum_product]
  have h_rhs_nested :
      (∑ R : Rand_o, ∑ p : Fin Q × Rand_in, F R p.1 p.2) =
      (∑ q : Rand_o × (Fin Q × Rand_in), F q.1 q.2.1 q.2.2) := by
    rw [← Finset.univ_product_univ
        (α := Rand_o) (β := Fin Q × Rand_in)]
    rw [Finset.sum_product]
  unfold Probability.avg
  rw [show (∑ ir : Fin M × Rand_in,
        (∑ k : Fin D_deg, F (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2) /
          (D_deg : ℝ)) =
      (∑ ir : Fin M × Rand_in, ∑ k : Fin D_deg,
        F (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2) / (D_deg : ℝ) from by
    rw [← Finset.sum_div]]
  rw [div_div, h_lhs_nested]
  rw [show (∑ R : Rand_o,
        (∑ p : Fin Q × Rand_in, F R p.1 p.2) /
          (Fintype.card (Fin Q × Rand_in) : ℝ)) =
      (∑ R : Rand_o, ∑ p : Fin Q × Rand_in, F R p.1 p.2) /
        (Fintype.card (Fin Q × Rand_in) : ℝ) from by
    rw [← Finset.sum_div]]
  rw [div_div, h_rhs_nested]
  rw [S.triple_sum_eq x hinj F]
  -- the numerators agree by `triple_sum_eq`; the denominators by regularity
  congr 1
  have hcard : ((Fintype.card (Fin M × Fin D_deg)) : ℝ) =
      ((Fintype.card (Rand_o × Fin Q)) : ℝ) := by
    exact_mod_cast S.regularity_card_identity x hinj
  have hMD : ((Fintype.card (Fin M × Fin D_deg)) : ℝ) = (M : ℝ) * D_deg := by
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin, Fintype.card_fin]
  have hRoQ : ((Fintype.card (Rand_o × Fin Q)) : ℝ) = ((Fintype.card Rand_o) : ℝ) * Q := by
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin]
  have hMR : ((Fintype.card (Fin M × Rand_in)) : ℝ) = (M : ℝ) * Fintype.card Rand_in := by
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin]
  have hQR : ((Fintype.card (Fin Q × Rand_in)) : ℝ) = (Q : ℝ) * Fintype.card Rand_in := by
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin]
  have h_MD_eq_RoQ : (M : ℝ) * D_deg = ((Fintype.card Rand_o) : ℝ) * Q := by
    rw [← hMD, ← hRoQ]; exact hcard
  rw [hMR, hQR]
  nlinarith [h_MD_eq_RoQ]

/-- **Per-`R` inner robust soundness bound.** Specialised form of `D.RobustSoundness`
applied to the predicate `V.predicate x R` and the `R`-slice of `π'`. -/
theorem innerSlice_robustSoundness_bound
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ) (R : Rand_o) :
    Probability.avg (fun p : Fin Q × Rand_in =>
      agrSet (S.D.localView (S.V.predicate x R) (innerSlice π' R) p.1 p.2)
        ((Finset.univ : Finset (Fin q_in → σ)).filter (fun w =>
          S.D.decode (S.V.predicate x R) p.1 p.2 w ≠ none ∧
            ∀ t : Fin (innerListSize S hD x π' R),
              S.D.decode (S.V.predicate x R) p.1 p.2 w ≠
                some (innerListWitnesses S hD x π' R t p.1)))) ≤ δ := by
  classical
  have hspec := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (hD (S.V.predicate x R) (innerSlice π' R))))
  show _
  unfold innerListSize innerListWitnesses
  convert hspec.2 using 1
  apply congrArg Probability.avg
  funext p
  congr

/-- **Inconsistent-part bound (inner robust soundness).**

The average over `ir` of `(∑_k agrPair(block_k of localView, block_k of
closestAcceptingView) · (1 - c_k)) / D_deg`, restricted to `ir` where
accepting views exist, is at most `δ`, by `D`'s robust soundness applied
per outer random string.

When `c_k = 0` (and accepting is nonempty), the block `w_k` of the
closest accepting view satisfies `D.decode(...) w_k = some α_dec ≠ ⊥`
with `α_dec ∉ list(R_k)_{j_k}`, i.e., `w_k ∈ BAD(g_k)`. So
`agrPair(block_localView, w_k) ≤ agrSet(block_localView, BAD)`.
Then `E[agrSet(block_localView, BAD)] ≤ δ` follows from inner robust
soundness on the per-`R_k` slice (plus regularity-induced reindexing).

The indicator `if (acceptingViews x ir).Nonempty` is necessary because
when accepting is empty, `closestAcceptingView` is an arbitrary constant
and the per-block agreement can be arbitrary; meanwhile `agrSet` is 0 in
that case, so the loss is absorbed in `compose_robustSoundness`.
-/
theorem inconsistent_part_bound
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [DecidableEq Rand_o] [Nonempty σ] [Nonempty α] [Nonempty Rand_o]
    {δ : ℝ} {L_size : ℕ}
    (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (hinj : S.V.WindowInjective x)
    (π' : Fin (m_in * Fintype.card Rand_o) → σ) :
    Probability.avg (fun ir : Fin M × Rand_in =>
      if (S.acceptingViews x ir).Nonempty then
        (∑ k : Fin D_deg,
          agrPair
            (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
              (innerSlice π' (S.enumRand x ir.1 k))
              (S.reindex x ir.1 k) ir.2)
            (blockOfView k (S.closestAcceptingView x π' ir))
          * (1 - consistencyIndicator S hD x π' ir k)) /
            (D_deg : ℝ)
      else 0) ≤ δ := by
  classical
  -- pointwise bound by the sum of `agrSet badViews`
  have h_pt : ∀ ir : Fin M × Rand_in,
      (if (S.acceptingViews x ir).Nonempty then
        (∑ k : Fin D_deg,
          agrPair
            (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
              (innerSlice π' (S.enumRand x ir.1 k))
              (S.reindex x ir.1 k) ir.2)
            (blockOfView k (S.closestAcceptingView x π' ir))
          * (1 - consistencyIndicator S hD x π' ir k)) /
            (D_deg : ℝ)
      else 0) ≤
      (∑ k : Fin D_deg,
        agrSet
          (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
            (innerSlice π' (S.enumRand x ir.1 k))
            (S.reindex x ir.1 k) ir.2)
          (badViews S hD x π' (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2)) /
        (D_deg : ℝ) := by
    intro ir
    by_cases h : (S.acceptingViews x ir).Nonempty
    · rw [ite_eq_left h]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro k _
      exact S.agr_block_mul_one_sub_c_le_agrSet_badViews hD x π' ir k h
    · rw [ite_eq_right h]
      apply div_nonneg
      · apply Finset.sum_nonneg
        intro k _
        exact agrSet_nonneg _ _
      · exact Nat.cast_nonneg _
  have h_avg_le_sumAgrSet :
      Probability.avg (fun ir : Fin M × Rand_in =>
        if (S.acceptingViews x ir).Nonempty then
          (∑ k : Fin D_deg,
            agrPair
              (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
                (innerSlice π' (S.enumRand x ir.1 k))
                (S.reindex x ir.1 k) ir.2)
              (blockOfView k (S.closestAcceptingView x π' ir))
            * (1 - consistencyIndicator S hD x π' ir k)) /
              (D_deg : ℝ)
        else 0) ≤
      Probability.avg (fun ir : Fin M × Rand_in =>
        (∑ k : Fin D_deg,
          agrSet
            (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
              (innerSlice π' (S.enumRand x ir.1 k))
              (S.reindex x ir.1 k) ir.2)
            (badViews S hD x π' (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2)) /
          (D_deg : ℝ)) := by
    unfold Probability.avg
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro ir _
    exact h_pt ir
  refine le_trans h_avg_le_sumAgrSet ?_
  -- regroup by outer randomness `R`
  rw [S.avg_sum_F_eq_avg_R_avg_jr x hinj
    (fun R j r =>
      agrSet (S.D.localView (S.V.predicate x R) (innerSlice π' R) j r)
        (badViews S hD x π' R j r))]
  -- each inner average is at most `δ`
  have h_each_R : ∀ R : Rand_o,
      Probability.avg (fun p : Fin Q × Rand_in =>
        agrSet (S.D.localView (S.V.predicate x R) (innerSlice π' R) p.1 p.2)
          (badViews S hD x π' R p.1 p.2)) ≤ δ := by
    intro R
    have h := S.innerSlice_robustSoundness_bound hD x π' R
    exact h
  calc Probability.avg (fun R : Rand_o =>
        Probability.avg (fun p : Fin Q × Rand_in =>
          agrSet (S.D.localView (S.V.predicate x R) (innerSlice π' R) p.1 p.2)
            (badViews S hD x π' R p.1 p.2)))
      ≤ Probability.avg (fun _ : Rand_o => δ) := by
        unfold Probability.avg
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro R _
        exact h_each_R R
    _ = δ := by
        unfold Probability.avg
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard_ne : (Fintype.card Rand_o : ℝ) ≠ 0 := by
          have := Fintype.card_pos_iff.mpr ‹Nonempty Rand_o›
          exact_mod_cast this.ne'
        field_simp

/-- The list-decoded witnesses for the `R`-slice of `π'`, as a `Finset` (the form used
in Fact 2.1). -/
noncomputable def innerListWitnessesFinset
    (S : CompositionSetup Stmt α σ M Q m_in q_in D_deg Rand_o Rand_in)
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (R : Rand_o) : Finset (Fin Q → α) :=
  (Finset.univ : Finset (Fin (innerListSize S hD x π' R))).image
    (innerListWitnesses S hD x π' R)

/-- The witness-image Finset has cardinality at most `L_size`. -/
theorem innerListWitnessesFinset_card_le
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ) (R : Rand_o) :
    (innerListWitnessesFinset S hD x π' R).card ≤ L_size := by
  classical
  unfold innerListWitnessesFinset
  refine le_trans (Finset.card_image_le) ?_
  rw [Finset.card_univ, Fintype.card_fin]
  exact innerListSize_le S hD x π' R

/-- Every element of the witness Finset satisfies the local predicate `V.predicate x R`. -/
theorem mem_innerListWitnessesFinset_imp_predicate
    [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ) (R : Rand_o)
    (w : Fin Q → α) (hw : w ∈ innerListWitnessesFinset S hD x π' R) :
    S.V.predicate x R w := by
  classical
  unfold innerListWitnessesFinset at hw
  rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
  exact S.innerListWitnesses_valid hD x π' R t

/-- `agrSet` is monotone in the witness set. -/
theorem agrSet_mono [Fintype ι] [DecidableEq α']
    (x : ι → α') {L L' : Finset (ι → α')} (h : L ⊆ L') :
    agrSet x L ≤ agrSet x L' := by
  classical
  by_cases hL : L.Nonempty
  · -- L ≤ L' = max', so max' L ≤ max' L'.
    have hL' : L'.Nonempty := hL.mono h
    unfold agrSet
    rw [dite_eq_left hL, dite_eq_left hL']
    apply Finset.max'_le
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hwL, rfl⟩
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨w, h hwL, rfl⟩)
  · -- L empty: agrSet x L = 0 ≤ agrSet x L'.
    unfold agrSet
    rw [dite_eq_right hL]
    exact agrSet_nonneg _ _

open Classical in
/-- **Per-`R, r` Fact 2.1 bound.** For each `R, r`, the avg over `j` of the
indicator `(V.localView x Π^r R) j ∈ colSet (witnesses_R) j` is bounded by
`L_size · agrSet(V.localView x Π^r R, accepting_R)`. -/
theorem avg_j_indicator_le
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [DecidableEq Rand_o] [Nonempty σ] [Nonempty α]
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ) (R : Rand_o)
    (r : Rand_in) :
    Probability.avg (fun j : Fin Q =>
      if ∃ t : Fin (innerListSize S hD x π' R),
          innerListWitnesses S hD x π' R t j =
            outerRandomProof S x π' r (S.V.window x R j)
        then (1 : ℝ) else 0) ≤
      (L_size : ℝ) *
        agrSet (S.V.localView x (outerRandomProof S x π' r) R)
          ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)) := by
  classical
  -- the indicator is `[(V.localView x Π^r R) j ∈ colSet]`
  have h_eq : (fun j : Fin Q =>
        if ∃ t : Fin (innerListSize S hD x π' R),
            innerListWitnesses S hD x π' R t j =
              outerRandomProof S x π' r (S.V.window x R j)
          then (1 : ℝ) else 0) =
      (fun j : Fin Q =>
        if S.V.localView x (outerRandomProof S x π' r) R j ∈
            colSet (innerListWitnessesFinset S hD x π' R) j
          then (1 : ℝ) else 0) := by
    funext j
    congr 1
    apply propext
    constructor
    · rintro ⟨t, ht⟩
      apply mem_colSet_iff.mpr
      refine ⟨innerListWitnesses S hD x π' R t, ?_, ht⟩
      unfold innerListWitnessesFinset
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    · intro hin
      rcases mem_colSet_iff.mp hin with ⟨w, hwL, hwj⟩
      unfold innerListWitnessesFinset at hwL
      rcases Finset.mem_image.mp hwL with ⟨t, _, rfl⟩
      exact ⟨t, hwj⟩
  rw [h_eq]
  -- Fact 2.1
  have h_fact : Probability.eventProb (fun j : Fin Q =>
        S.V.localView x (outerRandomProof S x π' r) R j ∈
        colSet (innerListWitnessesFinset S hD x π' R) j) ≤
      ((innerListWitnessesFinset S hD x π' R).card : ℝ) *
        agrSet (S.V.localView x (outerRandomProof S x π' r) R)
          (innerListWitnessesFinset S hD x π' R) :=
    fact_2_1 _ _
  -- `|L_R| ≤ L_size` and `agrSet(·, L_R) ≤ agrSet(·, accepting_R)`, as `L_R ⊆ accepting_R`
  have hL_card : ((innerListWitnessesFinset S hD x π' R).card : ℝ) ≤ L_size := by
    exact_mod_cast S.innerListWitnessesFinset_card_le hD x π' R
  have hL_sub : innerListWitnessesFinset S hD x π' R ⊆
      (Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R) := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact S.mem_innerListWitnessesFinset_imp_predicate hD x π' R w hw
  have h_agrSet_mono : agrSet (S.V.localView x (outerRandomProof S x π' r) R)
        (innerListWitnessesFinset S hD x π' R) ≤
      agrSet (S.V.localView x (outerRandomProof S x π' r) R)
        ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)) :=
    agrSet_mono _ hL_sub
  have h_agrSet_nn : 0 ≤ agrSet (S.V.localView x (outerRandomProof S x π' r) R)
        ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)) :=
    agrSet_nonneg _ _
  have hL_nn : 0 ≤ ((innerListWitnessesFinset S hD x π' R).card : ℝ) := Nat.cast_nonneg _
  show Probability.avg _ ≤ _
  have hub : Probability.eventProb (fun j : Fin Q =>
        S.V.localView x (outerRandomProof S x π' r) R j ∈
        colSet (innerListWitnessesFinset S hD x π' R) j) ≤
      (L_size : ℝ) *
        agrSet (S.V.localView x (outerRandomProof S x π' r) R)
          ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)) := by
    calc Probability.eventProb (fun j : Fin Q =>
            S.V.localView x (outerRandomProof S x π' r) R j ∈
            colSet (innerListWitnessesFinset S hD x π' R) j)
        ≤ ((innerListWitnessesFinset S hD x π' R).card : ℝ) *
            agrSet (S.V.localView x (outerRandomProof S x π' r) R)
              (innerListWitnessesFinset S hD x π' R) := h_fact
      _ ≤ ((innerListWitnessesFinset S hD x π' R).card : ℝ) *
            agrSet (S.V.localView x (outerRandomProof S x π' r) R)
              ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)) :=
          by exact mul_le_mul_of_nonneg_left h_agrSet_mono hL_nn
      _ ≤ (L_size : ℝ) *
            agrSet (S.V.localView x (outerRandomProof S x π' r) R)
              ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)) :=
          mul_le_mul_of_nonneg_right hL_card h_agrSet_nn
  -- `eventProb` is the average of the indicator
  refine le_trans (le_of_eq ?_) hub
  unfold Probability.eventProb Probability.avg
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hin : S.V.localView x (outerRandomProof S x π' r) R j ∈
      colSet (innerListWitnessesFinset S hD x π' R) j
  · rw [ite_eq_left hin, ite_eq_left hin]
  · rw [ite_eq_right hin, ite_eq_right hin]

/-- **Consistent-part bound (outer robust soundness + Fact 2.1).**

The average over `(i, r)` of the per-`k` consistency indicator is at most
`Δ · L_size`. This is the only place `S.V.RobustSoundness Δ` enters.
-/
theorem consistent_part_bound
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [DecidableEq Rand_o] [Nonempty σ] [Nonempty α]
    [Nonempty Rand_o] [Nonempty Rand_in]
    {Δ δ : ℝ} {L_size : ℕ}
    (hV : S.V.RobustSoundness Δ)
    (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (hinj : S.V.WindowInjective x)
    (hnotvalid : ¬ S.V.HasValidProof x)
    (π' : Fin (m_in * Fintype.card Rand_o) → σ) :
    Probability.avg (fun ir : Fin M × Rand_in =>
      (∑ k : Fin D_deg,
        consistencyIndicator S hD x π' ir k) /
          (D_deg : ℝ)) ≤ Δ * L_size := by
  classical
  -- `c_k(ir) = F(R_k(i), j_k(i), r)` by `window_reindex`, where
  -- `F(R, j, r) := [∃ t, witness_t R j = outerRandomProof r (V.window x R j)]`.
  let F : Rand_o → Fin Q → Rand_in → ℝ := fun R j r =>
    if ∃ t : Fin (innerListSize S hD x π' R),
        innerListWitnesses S hD x π' R t j = outerRandomProof S x π' r (S.V.window x R j)
      then (1 : ℝ) else 0
  have h_LHS_eq :
      Probability.avg (fun ir : Fin M × Rand_in =>
        (∑ k : Fin D_deg, consistencyIndicator S hD x π' ir k) / (D_deg : ℝ)) =
      Probability.avg (fun ir : Fin M × Rand_in =>
        (∑ k : Fin D_deg, F (S.enumRand x ir.1 k) (S.reindex x ir.1 k) ir.2) /
          (D_deg : ℝ)) := by
    congr 1
    funext ir
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [S.consistencyIndicator_eq_indicator hD x π' ir k]
    show (if _ then (1 : ℝ) else 0) = (if _ then (1 : ℝ) else 0)
    congr 1
    apply propext
    have h_wr : S.V.window x (S.enumRand x ir.1 k) (S.reindex x ir.1 k) = ir.1 :=
      S.window_reindex x ir.1 k
    rw [h_wr]
  rw [h_LHS_eq]
  -- regroup by outer randomness `R`
  rw [S.avg_sum_F_eq_avg_R_avg_jr x hinj F]
  -- For each `(R, r)`, `avg_j F(R, j, r) ≤ L_size · agrSet(V.localView x Π^r R, accepting_R)`;
  -- `avg_{(j, r)} F = avg_r avg_j F` (Fubini); swapping the `R` and `r` averages and applying
  -- `V.RobustSoundness` gives
  -- `avg_R avg_{(j, r)} F ≤ L_size · avg_R avg_r agrSet ≤ L_size · Δ`.
  have h_avg_j : ∀ R : Rand_o, ∀ r : Rand_in,
      Probability.avg (fun j : Fin Q => F R j r) ≤
      (L_size : ℝ) *
        agrSet (S.V.localView x (outerRandomProof S x π' r) R)
          ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)) := by
    intros R r
    exact S.avg_j_indicator_le hD x π' R r
  have h_jr_eq_rj : ∀ R : Rand_o,
      Probability.avg (fun p : Fin Q × Rand_in => F R p.1 p.2) =
      Probability.avg (fun r : Rand_in => Probability.avg (fun j : Fin Q => F R j r)) := by
    intro R
    unfold Probability.avg
    rw [show
      (∑ r : Rand_in, (∑ j : Fin Q, F R j r) / (Fintype.card (Fin Q) : ℝ)) =
      (∑ r : Rand_in, ∑ j : Fin Q, F R j r) / (Fintype.card (Fin Q) : ℝ) from by
      rw [← Finset.sum_div]]
    rw [div_div]
    have h_card : (Fintype.card (Fin Q × Rand_in) : ℝ) =
        (Fintype.card (Fin Q) : ℝ) * Fintype.card Rand_in := by
      rw [Fintype.card_prod]; push_cast; ring
    rw [h_card]
    congr 1
    -- ∑ p ∈ Fin Q × Rand_in, F R p.1 p.2 = ∑ r ∑ j, F R j r
    rw [← Finset.univ_product_univ (α := Fin Q) (β := Rand_in)]
    rw [Finset.sum_product]
    -- ∑ j ∑ r, F R j r = ∑ r ∑ j, F R j r
    exact Finset.sum_comm
  calc Probability.avg (fun R : Rand_o =>
        Probability.avg (fun p : Fin Q × Rand_in => F R p.1 p.2))
      = Probability.avg (fun R : Rand_o =>
          Probability.avg (fun r : Rand_in =>
            Probability.avg (fun j : Fin Q => F R j r))) := by
        congr 1
        funext R
        exact h_jr_eq_rj R
    _ ≤ Probability.avg (fun R : Rand_o =>
          Probability.avg (fun r : Rand_in =>
            (L_size : ℝ) *
              agrSet (S.V.localView x (outerRandomProof S x π' r) R)
                ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)))) := by
        unfold Probability.avg
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro R _
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro r _
        exact h_avg_j R r
    _ = (L_size : ℝ) * Probability.avg (fun r : Rand_in =>
          Probability.avg (fun R : Rand_o =>
            agrSet (S.V.localView x (outerRandomProof S x π' r) R)
              ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)))) := by
        -- pull L_size out, swap R and r averages
        rw [show (fun R : Rand_o =>
              Probability.avg (fun r : Rand_in =>
                (L_size : ℝ) *
                  agrSet (S.V.localView x (outerRandomProof S x π' r) R)
                    ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)))) =
              (fun R : Rand_o =>
                (L_size : ℝ) *
                Probability.avg (fun r : Rand_in =>
                  agrSet (S.V.localView x (outerRandomProof S x π' r) R)
                    ((Finset.univ : Finset (Fin Q → α)).filter (S.V.predicate x R)))) by
          funext R
          unfold Probability.avg
          rw [← Finset.mul_sum, mul_div_assoc]]
        unfold Probability.avg
        rw [← Finset.mul_sum, mul_div_assoc]
        congr 1
        -- (∑ R, (∑ r, agrSet R r) / |R_in|) / |R_o| = (∑ r, (∑ R, agrSet R r) / |R_o|) / |R_in|
        rw [← Finset.sum_div, ← Finset.sum_div]
        rw [div_div, div_div]
        rw [show (Fintype.card Rand_o : ℝ) * Fintype.card Rand_in =
              Fintype.card Rand_in * Fintype.card Rand_o by ring]
        congr 1
        -- ∑ R, ∑ r, agrSet R r = ∑ r, ∑ R, agrSet R r
        exact Finset.sum_comm
    _ ≤ (L_size : ℝ) * Probability.avg (fun _ : Rand_in => Δ) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        unfold Probability.avg
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro r _
        exact hV x hnotvalid (outerRandomProof S x π' r)
    _ = Δ * L_size := by
        unfold Probability.avg
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard_ne : (Fintype.card Rand_in : ℝ) ≠ 0 := by
          have := Fintype.card_pos_iff.mpr ‹Nonempty Rand_in›
          exact_mod_cast this.ne'
        field_simp

/-- **Per-`ir` pointwise bound.** For every randomness `ir`, the closest-
agreement is upper-bounded by `avg_k c_k + avg_k (agr_block_k · (1 - c_k))`.

This uses block decomposition together with `agrPair ≤ 1` (so
`agr · c_k ≤ c_k`).
-/
theorem closestAgr_le_split
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [DecidableEq Rand_o] [Nonempty σ] [Nonempty α]
    (hD_pos : 0 < D_deg) (hq_pos : 0 < q_in)
    {L_size : ℕ} {δ : ℝ} (hD : S.D.RobustSoundness L_size δ)
    (x : Stmt) (π' : Fin (m_in * Fintype.card Rand_o) → σ)
    (ir : Fin M × Rand_in) :
    agrPair (S.compose.localView x π' ir) (S.closestAcceptingView x π' ir)
      ≤ (∑ k : Fin D_deg, consistencyIndicator S hD x π' ir k) / (D_deg : ℝ)
          +
        (∑ k : Fin D_deg,
          agrPair
            (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
              (innerSlice π' (S.enumRand x ir.1 k))
              (S.reindex x ir.1 k) ir.2)
            (blockOfView k (S.closestAcceptingView x π' ir))
          * (1 - consistencyIndicator S hD x π' ir k)) / (D_deg : ℝ) := by
  classical
  -- block decomposition: `closestAgr = avg_k agrPair(block_k localView, block_k closest)`
  rw [agrPair_block_decomp hD_pos hq_pos]
  -- each block of the composed local view is the inner decoder's local view
  have h_block : ∀ k : Fin D_deg,
      agrPair (blockOfView k (S.compose.localView x π' ir))
        (blockOfView k (S.closestAcceptingView x π' ir)) =
      agrPair
        (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
          (innerSlice π' (S.enumRand x ir.1 k))
          (S.reindex x ir.1 k) ir.2)
        (blockOfView k (S.closestAcceptingView x π' ir)) := by
    intro k
    rw [S.composeLocalView_block_eq x π' ir k]
  simp_rw [h_block]
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast Nat.zero_le _)
  apply Finset.sum_le_sum
  intro k _
  have h_agr_le_one : agrPair
      (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
        (innerSlice π' (S.enumRand x ir.1 k))
        (S.reindex x ir.1 k) ir.2)
      (blockOfView k (S.closestAcceptingView x π' ir)) ≤ 1 := by
    have : Nonempty (Fin q_in) := ⟨⟨0, hq_pos⟩⟩
    exact agrPair_le_one _ _
  have h_agr_nonneg : 0 ≤ agrPair
      (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
        (innerSlice π' (S.enumRand x ir.1 k))
        (S.reindex x ir.1 k) ir.2)
      (blockOfView k (S.closestAcceptingView x π' ir)) := agrPair_nonneg _ _
  -- `consistencyIndicator` always lies in `{0, 1}` (indicator of `α_dec ∈ list`).
  have h_c_nn : 0 ≤ consistencyIndicator S hD x π' ir k := by
    unfold consistencyIndicator
    by_cases h : ∃ i : Fin (innerListSize S hD x π' (S.enumRand x ir.1 k)),
        innerListWitnesses S hD x π' (S.enumRand x ir.1 k) i
          (S.reindex x ir.1 k) =
        S.closestAlpha x π' ir
    · rw [ite_eq_left h]; norm_num
    · rw [ite_eq_right h]
  -- `agr_block ≤ c_k + agr_block · (1 - c_k)` is `c_k · (agr_block - 1) ≤ 0`,
  -- which holds since `c_k ≥ 0` and `agr_block ≤ 1`.
  nlinarith [h_agr_le_one, h_agr_nonneg, h_c_nn]

/-- **Theorem 4.1 — robust soundness bound.**

If the outer verifier has robust soundness `Δ`, its windows are injective, and the inner
decoder has robust soundness `δ` with list size `L_size`, then the composed verifier has
robust soundness `Δ · L_size + δ` (assuming `D_deg, q_in > 0`). Follows from
`inconsistent_part_bound` and `consistent_part_bound` by linearity of `Probability.avg`. -/
theorem compose_robustSoundness [DecidableEq Rand_o]
    [Fintype α] [DecidableEq α] [DecidableEq σ] [Fintype σ]
    [Nonempty σ] [Nonempty α] [Nonempty Rand_o] [Nonempty Rand_in]
    (hD_pos : 0 < D_deg) (hq_pos : 0 < q_in)
    (hinj : ∀ x, S.V.WindowInjective x)
    {Δ δ : ℝ} {L_size : ℕ}
    (hV : S.V.RobustSoundness Δ)
    (hD : S.D.RobustSoundness L_size δ) :
    S.compose.RobustSoundness (Δ * L_size + δ) := by
  classical
  intro x _hnotvalid π'
  have hnotvalid_V : ¬ S.V.HasValidProof x := by
    intro hV_valid
    apply _hnotvalid
    exact ⟨fun _ => Classical.arbitrary σ, hV_valid⟩
  -- `agrSet` equals `closestAgr` when the accepting set is nonempty, and `0` otherwise
  have h_agrSet_eq_indicator :
      ∀ ir : Fin M × Rand_in,
        agrSet (S.compose.localView x π' ir)
          ((Finset.univ : Finset (Fin (D_deg * q_in) → σ)).filter
            (S.compose.predicate x ir)) =
        (if (S.acceptingViews x ir).Nonempty
          then agrPair (S.compose.localView x π' ir) (S.closestAcceptingView x π' ir)
          else 0) := by
    intro ir
    by_cases h : (S.acceptingViews x ir).Nonempty
    · rw [ite_eq_left h]
      show agrSet _ (S.acceptingViews x ir) = _
      exact S.agrSet_eq_closestAgr x π' ir h
    · rw [ite_eq_right h]
      show agrSet _ (S.acceptingViews x ir) = 0
      unfold agrSet
      have h_empty : S.acceptingViews x ir = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [h_empty, dite_eq_right (Finset.not_nonempty_empty)]
  -- pointwise split: `closestAgr_le_split` when the accepting set is nonempty;
  -- otherwise the left side is `0 ≤ (∑_k c_k)/D` since `c_k ≥ 0`
  have h_indicator_split : ∀ ir : Fin M × Rand_in,
      (if (S.acceptingViews x ir).Nonempty
        then agrPair (S.compose.localView x π' ir) (S.closestAcceptingView x π' ir)
        else 0) ≤
      (∑ k : Fin D_deg, consistencyIndicator S hD x π' ir k) / (D_deg : ℝ)
        +
        (if (S.acceptingViews x ir).Nonempty then
          (∑ k : Fin D_deg,
            agrPair
              (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
                (innerSlice π' (S.enumRand x ir.1 k))
                (S.reindex x ir.1 k) ir.2)
              (blockOfView k (S.closestAcceptingView x π' ir))
            * (1 - consistencyIndicator S hD x π' ir k)) / (D_deg : ℝ)
         else 0) := by
    intro ir
    by_cases h : (S.acceptingViews x ir).Nonempty
    · rw [ite_eq_left h, ite_eq_left h]
      exact S.closestAgr_le_split hD_pos hq_pos hD x π' ir
    · rw [ite_eq_right h, ite_eq_right h, add_zero]
      have h_consistent_nn :
          0 ≤ ∑ k : Fin D_deg, consistencyIndicator S hD x π' ir k := by
        apply Finset.sum_nonneg
        intro k _
        unfold consistencyIndicator
        by_cases hex : ∃ t : Fin (innerListSize S hD x π' (S.enumRand x ir.1 k)),
            innerListWitnesses S hD x π' (S.enumRand x ir.1 k) t
              (S.reindex x ir.1 k) =
            S.closestAlpha x π' ir
        · rw [ite_eq_left hex]; norm_num
        · rw [ite_eq_right hex]
      have h_D_nn : (0 : ℝ) ≤ D_deg := by exact_mod_cast Nat.zero_le _
      exact div_nonneg h_consistent_nn h_D_nn
  -- split the average by linearity
  have h_avg_split :
      Probability.avg (fun ir : Fin M × Rand_in =>
        if (S.acceptingViews x ir).Nonempty
          then agrPair (S.compose.localView x π' ir) (S.closestAcceptingView x π' ir)
          else 0) ≤
      Probability.avg (fun ir : Fin M × Rand_in =>
        (∑ k : Fin D_deg, consistencyIndicator S hD x π' ir k) / (D_deg : ℝ)) +
      Probability.avg (fun ir : Fin M × Rand_in =>
        if (S.acceptingViews x ir).Nonempty then
          (∑ k : Fin D_deg,
            agrPair
              (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
                (innerSlice π' (S.enumRand x ir.1 k))
                (S.reindex x ir.1 k) ir.2)
              (blockOfView k (S.closestAcceptingView x π' ir))
            * (1 - consistencyIndicator S hD x π' ir k)) / (D_deg : ℝ)
        else 0) := by
    have h_add :
        Probability.avg (fun ir : Fin M × Rand_in =>
          (∑ k : Fin D_deg, consistencyIndicator S hD x π' ir k) / (D_deg : ℝ) +
          (if (S.acceptingViews x ir).Nonempty then
            (∑ k : Fin D_deg,
              agrPair
                (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
                  (innerSlice π' (S.enumRand x ir.1 k))
                  (S.reindex x ir.1 k) ir.2)
                (blockOfView k (S.closestAcceptingView x π' ir))
              * (1 - consistencyIndicator S hD x π' ir k)) / (D_deg : ℝ)
          else 0)) =
        Probability.avg (fun ir : Fin M × Rand_in =>
          (∑ k : Fin D_deg, consistencyIndicator S hD x π' ir k) / (D_deg : ℝ)) +
        Probability.avg (fun ir : Fin M × Rand_in =>
          if (S.acceptingViews x ir).Nonempty then
            (∑ k : Fin D_deg,
              agrPair
                (S.D.localView (S.V.predicate x (S.enumRand x ir.1 k))
                  (innerSlice π' (S.enumRand x ir.1 k))
                  (S.reindex x ir.1 k) ir.2)
                (blockOfView k (S.closestAcceptingView x π' ir))
              * (1 - consistencyIndicator S hD x π' ir k)) / (D_deg : ℝ)
          else 0) := by
      unfold Probability.avg
      rw [← add_div]
      congr 1
      rw [← Finset.sum_add_distrib]
    rw [← h_add]
    unfold Probability.avg
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro ir _
    exact h_indicator_split ir
  have h_agrSet_eq :
      Probability.avg (fun ir : Fin M × Rand_in =>
        agrSet (S.compose.localView x π' ir)
          ((Finset.univ : Finset (Fin (D_deg * q_in) → σ)).filter
            (S.compose.predicate x ir))) =
      Probability.avg (fun ir : Fin M × Rand_in =>
        if (S.acceptingViews x ir).Nonempty
          then agrPair (S.compose.localView x π' ir) (S.closestAcceptingView x π' ir)
          else 0) := by
    unfold Probability.avg
    congr 1
    refine Finset.sum_congr rfl (fun ir _ => ?_)
    exact h_agrSet_eq_indicator ir
  calc Probability.avg (fun ir => agrSet _ _)
      = _ := h_agrSet_eq
    _ ≤ _ := h_avg_split
    _ ≤ Δ * L_size + δ := by
        have h_c := S.consistent_part_bound hV hD x (hinj x) hnotvalid_V π'
        have h_inc := S.inconsistent_part_bound hD x (hinj x) π'
        linarith

end CompositionSetup

end

end
end PCP.DinurHarsha
