import PCP.DinurHarsha.Lemma25
import PCP.DinurHarsha.ReducedVerifier

/-!
# Verifier-level form of Lemma 5.8 (`red_ε V`)

This file transfers the label-cover reduction `reduceLC` (alphabet and degree reduction,
Lemma 5.8 of Dinur–Harsha) to robust PCP verifiers, using the two directions of Lemma 2.5:
```
V   ─toLabelCover→   LC_x   ─reduceLC→   LC_x'   ─toRobustPCPVerifier→   V_red
```

## Construction

For each input `x : Stmt`:
1. Convert `V` to the label-cover instance `V.toLabelCover x`.
2. Apply `reduceLC` (alphabet and degree reduction).
3. Convert the reduced instance back to a verifier with `WindowListing.toRobustPCPVerifier`.

The soundness argument uses:
- `robustSoundnessBound_implies_LC_satFrac_le` (Lemma 2.5, verifier to label cover): under
  window injectivity, `V.RobustSoundness δ` bounds by `δ` the fraction of satisfied edges for
  every *accepting* labeling, one whose left labels pass the verifier's local predicate
  (`IsAcceptingLabeling`).
- `reduceLC_soundness` (Lemma 5.8): the value bound grows by `3η + λ` under the reduction.
- `WindowListing.toRobustPCPVerifier_robustSoundness` (Lemma 2.5, label cover to verifier, in
  `PCP.DinurHarsha.Lemma25`): turns a value bound back into robust soundness.

## Accepting labelings

`V.RobustSoundness δ` bounds the agreement only for accepting labelings. The paper's
Lemma 2.5 handles this by viewing the left labeling as the local view of a candidate proof,
which is accepting by construction. Here `V.toLabelCover x` sets
`validLeftLabel := IsAcceptingLabeling`, so its `ValueAtMost` quantifies over exactly these
labelings, and `V_toLabelCover_ValueAtMost_via_robustSoundness` turns `V.RobustSoundness δ`
into `(V.toLabelCover x).ValueAtMost δ` for every `x` that has no valid proof and at which
the window is injective.

## Main results

- `verifierReduce_reduceLC_soundness`: `reduceLC (V.toLabelCover x)` has value at most
  `δ + 3η + λ`, given `(V.toLabelCover x).ValueAtMost δ`.
- `verifierReduce_perX` and `verifierReduce`: the reduced verifier for one input, and the
  reduced verifier over all of `Stmt`, with completeness and robust soundness. The robust
  soundness theorems take as hypotheses a `ValueAtMost` bound for each reduced instance,
  injective window listings whose windows list the edges, and validity of every left labeling
  of the reduced instance. -/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section

variable {Stmt α : Type*} {m q : ℕ} {Rand : Type*}
variable [Fintype Rand]
variable (V : RobustPCPVerifier Stmt α m q Rand)

/-! ### From `V.RobustSoundness δ` to a bound on accepting labelings

`robustSoundnessBound_implies_LC_satFrac_le` bounds the fraction of satisfied edges for
*accepting* labelings; here it is restated with a `V.RobustSoundness` hypothesis. -/

/-- **Lemma 2.5 (verifier to label cover).** Given `V.RobustSoundness δ` and window
injectivity at `x`, every accepting labeling of `V.toLabelCover x` (for an `x` without a valid
proof) satisfies at most a `δ`-fraction of edges. -/
theorem LC_acceptingSatFrac_via_robustSoundness
    [Fintype α] [DecidableEq α] [Nonempty α]
    [DecidableEq Rand] [Nonempty Rand]
    (x : Stmt) (hq : 0 < q)
    [∀ R, DecidablePred (V.predicate x R)]
    (hinj : V.WindowInjective x)
    {δ : ℝ} (h_rs : V.RobustSoundness δ)
    (h_no_valid : ¬ V.HasValidProof x) :
    ∀ L : Labeling Rand (Fin m) (Fin q → α) α,
      V.IsAcceptingLabeling x L →
      (V.toLabelCover x).satFrac L ≤ δ := by
  -- Restate `V.RobustSoundness` with the decidability instance of `V.predicate x R`.
  have h_bound :
      ∀ π : Fin m → α,
        Probability.avg (fun R : Rand =>
          agrSet (V.localView x π R)
            ((Finset.univ : Finset (Fin q → α)).filter (V.predicate x R))) ≤ δ := by
    intro π
    have h_inner := h_rs x h_no_valid π
    -- The two filtered `Finset`s differ only in the `Decidable` instance.
    convert h_inner using 4
    congr 1
  exact V.robustSoundnessBound_implies_LC_satFrac_le x hq hinj h_bound

/-- **Lemma 2.5 (→) in `ValueAtMost` form.** Since `V.toLabelCover` sets
`validLeftLabel := IsAcceptingLabeling`, the labelings quantified by `ValueAtMost` are
exactly the accepting ones, so under window injectivity `V.RobustSoundness δ` gives
`(V.toLabelCover x).ValueAtMost δ` for every `x` without a valid proof. -/
theorem V_toLabelCover_ValueAtMost_via_robustSoundness
    [Fintype α] [DecidableEq α] [Nonempty α]
    [DecidableEq Rand] [Nonempty Rand]
    (x : Stmt) (hq : 0 < q)
    [∀ R, DecidablePred (V.predicate x R)]
    (hinj : V.WindowInjective x)
    {δ : ℝ} (h_rs : V.RobustSoundness δ)
    (h_no_valid : ¬ V.HasValidProof x) :
    (V.toLabelCover x).ValueAtMost δ := by
  intro L h_valid_L₁
  -- `validLeftLabel` of `V.toLabelCover x` is `V.IsAcceptingLabeling x`.
  exact LC_acceptingSatFrac_via_robustSoundness V x hq hinj h_rs h_no_valid L h_valid_L₁

/-! ### Soundness of `reduceLC (V.toLabelCover x)`

`reduceLC_soundness` needs `(V.toLabelCover x).ValueAtMost δ`, which
`V_toLabelCover_ValueAtMost_via_robustSoundness` above supplies under window
injectivity when `x` has no valid proof. -/

/-- **Soundness of the reduced label cover (Lemma 5.8 at `V.toLabelCover x`).**

If `(V.toLabelCover x).ValueAtMost δ` (for instance from
`V_toLabelCover_ValueAtMost_via_robustSoundness`), then the reduced instance
`reduceLC (V.toLabelCover x) …` has value at most `δ + 3η + λ`. This is
`reduceLC_soundness` applied to `V.toLabelCover x`. -/
theorem verifierReduce_reduceLC_soundness
    [Fintype α] [DecidableEq α] [Nonempty α]
    [DecidableEq Rand] [Nonempty Rand] [Fintype (Fin q → α)]
    (x : Stmt)
    {k : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Nonempty (Fin k)] [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)]
    (C : α → Fin k → σ) {η : ℝ}
    (hCode : IsRelativeDistance C (η^3))
    (hη_pos : 0 < η) (hη_lt : η < 1/4)
    {Wv : (Fin m × Fin k) → Type*}
    [∀ vi, Fintype (Wv vi)] [∀ vi, DecidableEq (Wv vi)]
    (rightDegree : Fin m × Fin k → ℕ)
    (rightNeighbor : ∀ vi, Fin (rightDegree vi) → Rand)
    {d : ℕ} {lam : ℝ}
    (expanders : ∀ vi, Wv vi → Fin d → Fin (rightDegree vi))
    (hExpanders : ∀ vi, Expander (Wv vi) d lam)
    (h_bij : rightNeighborBij (alphabetReduce (V.toLabelCover x) C)
        rightDegree rightNeighbor)
    (h_rd_pos : ∀ vi, 0 < rightDegree vi)
    (h_equiv : ∀ vi, Wv vi ≃ Fin (rightDegree vi))
    (h_compat : ∀ vi i kk, expanders vi i kk = h_equiv vi ((hExpanders vi).Γ i kk))
    (h_inj_red : Function.Injective
      (fun p : (Σ vi, Wv vi) × Fin d =>
        (rightNeighbor p.1.1 (expanders p.1.1 p.1.2 p.2), p.1)))
    (hd_pos : 0 < d)
    (hlam_nn : 0 ≤ lam)
    {δ : ℝ} (h_LC : (V.toLabelCover x).ValueAtMost δ) :
    (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders).ValueAtMost
      (δ + 3 * η + lam) :=
  reduceLC_soundness (V.toLabelCover x) C rightDegree rightNeighbor expanders
    hExpanders h_bij h_rd_pos h_equiv h_compat h_inj_red hd_pos hlam_nn
    hCode hη_pos hη_lt h_LC

/-! ### The reduced verifier for one input

For each `x : Stmt`, `WindowListing.toRobustPCPVerifier` turns `reduceLC (V.toLabelCover x)`
into a robust PCP verifier on the one-statement type `Unit`, whose proof positions are the
right vertices of the reduced instance. -/

/-- **The reduced verifier for one input `x`.**

The output `reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders` of Lemma 5.8 is
a label-cover instance with left vertex set `Rand` (the random strings of `V`) and right vertex
set `Σ vi, Wv vi`. Given a window listing `WL_x` of it, `WindowListing.toRobustPCPVerifier`
produces a robust PCP verifier on the one-statement type `Unit` with
`Fintype.card (Σ vi, Wv vi)` proof positions and `q_red` queries. -/
def verifierReduce_perX
    [DecidableEq α] [Nonempty α] [DecidableEq Rand]
    (x : Stmt)
    {k : ℕ} {σ : Type*} [DecidableEq σ]
    (C : α → Fin k → σ)
    {Wv : (Fin m × Fin k) → Type*}
    [∀ vi, Fintype (Wv vi)] [∀ vi, DecidableEq (Wv vi)]
    (rightDegree : Fin m × Fin k → ℕ)
    (rightNeighbor : ∀ vi, Fin (rightDegree vi) → Rand)
    {d : ℕ}
    (expanders : ∀ vi, Wv vi → Fin d → Fin (rightDegree vi))
    (q_red : ℕ)
    (WL_x : LabelCover.WindowListing
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders)
      q_red) :
    RobustPCPVerifier Unit σ (Fintype.card (Σ vi, Wv vi)) q_red Rand :=
  WL_x.toRobustPCPVerifier

/-- **Completeness of the per-input reduced verifier.** If a labeling `L_red` satisfies every
edge of `reduceLC (V.toLabelCover x) …`, then `verifierReduce_perX` is complete: the proof
obtained from the right labels of `L_red` is accepted on every random string. -/
theorem verifierReduce_perX_complete
    [DecidableEq α] [Nonempty α] [DecidableEq Rand]
    (x : Stmt)
    {k : ℕ} {σ : Type*} [DecidableEq σ]
    (C : α → Fin k → σ)
    {Wv : (Fin m × Fin k) → Type*}
    [∀ vi, Fintype (Wv vi)] [∀ vi, DecidableEq (Wv vi)]
    (rightDegree : Fin m × Fin k → ℕ)
    (rightNeighbor : ∀ vi, Fin (rightDegree vi) → Rand)
    {d : ℕ}
    (expanders : ∀ vi, Wv vi → Fin d → Fin (rightDegree vi))
    (q_red : ℕ)
    (WL_x : LabelCover.WindowListing
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders)
      q_red)
    (L_red : Labeling Rand (Σ vi, Wv vi) (Fin q → α) σ)
    (hL_red : ∀ e ∈ (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor
        expanders).edges,
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders).SatisfiesEdge
        L_red e) :
    (verifierReduce_perX V x C rightDegree rightNeighbor expanders q_red WL_x).Completeness :=
  fun _ _ =>
    ⟨fun i =>
        L_red.2 ((Fintype.equivFin (Σ vi, Wv vi)).symm i),
      fun R => by
        refine ⟨L_red.1 R, ?_⟩
        intro j
        show (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders).proj
              (R, WL_x.windowList R j) (L_red.1 R) =
            L_red.2 ((Fintype.equivFin (Σ vi, Wv vi)).symm
              ((Fintype.equivFin (Σ vi, Wv vi)) (WL_x.windowList R j)))
        rw [Equiv.symm_apply_apply]
        exact hL_red _ (WL_x.isNeighbour R j)⟩

/-- **Robust soundness of the per-input reduced verifier.** If the reduced instance has
`ValueAtMost δ'`, the window listing `WL_x` is injective on each random string and its windows
are exactly the edges, and every left labeling of the reduced instance is valid, then
`verifierReduce_perX` has `RobustSoundness δ'`. This is
`WindowListing.toRobustPCPVerifier_robustSoundness`. -/
theorem verifierReduce_perX_robustSoundness
    [DecidableEq α] [Fintype α] [Nonempty α]
    [DecidableEq Rand] [Nonempty Rand]
    (x : Stmt)
    {k : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (C : α → Fin k → σ)
    {Wv : (Fin m × Fin k) → Type*}
    [∀ vi, Fintype (Wv vi)] [∀ vi, DecidableEq (Wv vi)]
    (rightDegree : Fin m × Fin k → ℕ)
    (rightNeighbor : ∀ vi, Fin (rightDegree vi) → Rand)
    {d : ℕ}
    (expanders : ∀ vi, Wv vi → Fin d → Fin (rightDegree vi))
    (q_red : ℕ) (hq_red : 0 < q_red)
    [Fintype (Fin q → α)] [DecidableEq (Fin q → α)] [Nonempty (Fin q → α)]
    (WL_x : LabelCover.WindowListing
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders)
      q_red)
    (h_wl_inj : ∀ R : Rand, Function.Injective (WL_x.windowList R))
    (h_edges_eq : (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor
        expanders).edges =
      (Finset.univ : Finset (Rand × Fin q_red)).image
        (fun p => (p.1, WL_x.windowList p.1 p.2)))
    -- The reduceLC inherits `validLeftLabel` from `V.toLabelCover x`, whose valid left
    -- labels are the accepting views, so this hypothesis holds only when every local
    -- view is accepting.
    (h_valid_all : ∀ L₁ : Rand → (Fin q → α),
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders).validLeftLabel L₁)
    {δ' : ℝ} (h_LC_red : (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor
        expanders).ValueAtMost δ') :
    (verifierReduce_perX V x C rightDegree rightNeighbor expanders q_red WL_x).RobustSoundness δ' :=
  WL_x.toRobustPCPVerifier_robustSoundness hq_red h_wl_inj h_edges_eq h_valid_all h_LC_red

/-! ### The reduced verifier over all inputs

Collecting the window listings for each `x` into a family
`WL_family : ∀ x, WindowListing …` gives one `RobustPCPVerifier Stmt …` that behaves at each
`x` as the per-input reduced verifier. -/

/-- **The reduced verifier over all inputs.**

Given a window listing of `reduceLC (V.toLabelCover x) …` for each `x`, this is the
`RobustPCPVerifier Stmt σ (Fintype.card (Σ vi, Wv vi)) q_red Rand` whose window, predicate and
valid proofs at `x` are those of `verifierReduce_perX V x …` at `()`. The number of proof
positions, the number of queries and the randomness `Rand` do not depend on `x`. -/
def verifierReduce
    [DecidableEq α] [Nonempty α] [DecidableEq Rand]
    {k : ℕ} {σ : Type*} [DecidableEq σ]
    (C : α → Fin k → σ)
    {Wv : (Fin m × Fin k) → Type*}
    [∀ vi, Fintype (Wv vi)] [∀ vi, DecidableEq (Wv vi)]
    (rightDegree : Fin m × Fin k → ℕ)
    (rightNeighbor : ∀ vi, Fin (rightDegree vi) → Rand)
    {d : ℕ}
    (expanders : ∀ vi, Wv vi → Fin d → Fin (rightDegree vi))
    (q_red : ℕ)
    (WL_family : ∀ x : Stmt, LabelCover.WindowListing
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders)
      q_red) :
    RobustPCPVerifier Stmt σ (Fintype.card (Σ vi, Wv vi)) q_red Rand where
  window := fun x R j =>
    (verifierReduce_perX V x C rightDegree rightNeighbor expanders q_red
      (WL_family x)).window (⟨⟩ : Unit) R j
  predicate := fun x R view =>
    (verifierReduce_perX V x C rightDegree rightNeighbor expanders q_red
      (WL_family x)).predicate (⟨⟩ : Unit) R view
  validProof := fun x π =>
    (verifierReduce_perX V x C rightDegree rightNeighbor expanders q_red
      (WL_family x)).validProof (⟨⟩ : Unit) π

/-- **Completeness of the reduced verifier.** If for every `x` the labeling `L_red_family x`
satisfies every edge of `reduceLC (V.toLabelCover x) …`, then `verifierReduce` is complete. -/
theorem verifierReduce_complete
    [DecidableEq α] [Nonempty α] [DecidableEq Rand]
    {k : ℕ} {σ : Type*} [DecidableEq σ]
    (C : α → Fin k → σ)
    {Wv : (Fin m × Fin k) → Type*}
    [∀ vi, Fintype (Wv vi)] [∀ vi, DecidableEq (Wv vi)]
    (rightDegree : Fin m × Fin k → ℕ)
    (rightNeighbor : ∀ vi, Fin (rightDegree vi) → Rand)
    {d : ℕ}
    (expanders : ∀ vi, Wv vi → Fin d → Fin (rightDegree vi))
    (q_red : ℕ)
    (WL_family : ∀ x : Stmt, LabelCover.WindowListing
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders)
      q_red)
    (L_red_family : ∀ _ : Stmt,
      Labeling Rand (Σ vi, Wv vi) (Fin q → α) σ)
    (hL_red_family : ∀ x : Stmt, ∀ e ∈ (reduceLC (V.toLabelCover x) C
        rightDegree rightNeighbor expanders).edges,
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders).SatisfiesEdge
        (L_red_family x) e) :
    (verifierReduce V C rightDegree rightNeighbor expanders q_red WL_family).Completeness := by
  intro x _hx
  classical
  refine ⟨fun i => (L_red_family x).2 ((Fintype.equivFin _).symm i), ?_⟩
  intro R
  refine ⟨(L_red_family x).1 R, ?_⟩
  intro j
  -- The view at query `j` is `L_red.2 (windowList R j)`, and `(R, windowList R j)` is an edge
  -- of the reduced instance, which `L_red` satisfies.
  show (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders).proj
        (R, (WL_family x).windowList R j) ((L_red_family x).1 R) =
      (L_red_family x).2 ((Fintype.equivFin _).symm
        (Fintype.equivFin _ ((WL_family x).windowList R j)))
  rw [Equiv.symm_apply_apply]
  exact hL_red_family x _ ((WL_family x).isNeighbour R j)

/-- **Robust soundness of the reduced verifier.** If for every `x` the reduced instance has
`ValueAtMost δ'`, the window listing `WL_family x` is injective on each random string and its
windows are exactly the edges, and every left labeling of the reduced instance is valid, then
`verifierReduce` has `RobustSoundness δ'`. -/
theorem verifierReduce_robustSoundness
    [DecidableEq α] [Fintype α] [Nonempty α]
    [DecidableEq Rand] [Nonempty Rand]
    {k : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (C : α → Fin k → σ)
    {Wv : (Fin m × Fin k) → Type*}
    [∀ vi, Fintype (Wv vi)] [∀ vi, DecidableEq (Wv vi)]
    (rightDegree : Fin m × Fin k → ℕ)
    (rightNeighbor : ∀ vi, Fin (rightDegree vi) → Rand)
    {d : ℕ}
    (expanders : ∀ vi, Wv vi → Fin d → Fin (rightDegree vi))
    (q_red : ℕ) (hq_red : 0 < q_red)
    [Fintype (Fin q → α)] [DecidableEq (Fin q → α)] [Nonempty (Fin q → α)]
    (WL_family : ∀ x : Stmt, LabelCover.WindowListing
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders)
      q_red)
    (h_wl_inj : ∀ x : Stmt, ∀ R : Rand,
      Function.Injective ((WL_family x).windowList R))
    (h_edges_eq : ∀ x : Stmt,
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders).edges =
        (Finset.univ : Finset (Rand × Fin q_red)).image
          (fun p => (p.1, (WL_family x).windowList p.1 p.2)))
    (h_valid_all : ∀ x : Stmt, ∀ L₁ : Rand → (Fin q → α),
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders).validLeftLabel L₁)
    {δ' : ℝ} (h_LC_red : ∀ x : Stmt,
      (reduceLC (V.toLabelCover x) C rightDegree rightNeighbor expanders).ValueAtMost δ') :
    (verifierReduce V C rightDegree rightNeighbor expanders q_red WL_family).RobustSoundness δ' := by
  intro x _hx_no_valid π
  -- At `x`, the verifier is `verifierReduce_perX V x …` at `()`.
  have h_perX := verifierReduce_perX_robustSoundness V x C rightDegree rightNeighbor
    expanders q_red hq_red (WL_family x) (h_wl_inj x) (h_edges_eq x) (h_valid_all x) (h_LC_red x)
  -- A valid proof of `verifierReduce` at `x` is by definition a valid proof of the per-input
  -- verifier at `()`.
  exact h_perX (⟨⟩ : Unit) (fun ⟨π_unit, hπ_unit⟩ => _hx_no_valid ⟨π_unit, hπ_unit⟩) π

end

end
end PCP.DinurHarsha
