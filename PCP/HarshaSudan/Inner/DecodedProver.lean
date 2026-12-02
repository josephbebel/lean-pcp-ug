import PCP.HarshaSudan.PCPClass
import PCP.Composition.Soundness
import Probability.Average.Lemmas

/-!
# The decoded prover's average acceptance probability

Two finite-probability lemmas used by the soundness analysis of Arora–Sudan §B.2 (module
`PCP.HarshaSudan.AroraSudan.B2`).  Both are statements about uniform sampling from dependent
products.

* `eventProb_pi_comp_injective` — **marginalization along an injection.**  If an event about a
  uniform tuple `c : (i : ι) → X i` depends on `c` only through the coordinates in the image of
  an injection `f : κ → ι`, its probability equals the probability of the corresponding event for
  a uniform tuple indexed by `κ`.  The unqueried coordinates are independent, so they average out.

* `decodedProver_avg_le` — **the decoded prover bound.**  Suppose every *deterministic* strategy
  `σ : Fin p → Q → A` makes an outer verifier accept with probability at most `e`.  Consider
  instead the *randomized decoded prover*, which on question `q` answers `decode i x` for a
  uniformly random `x` drawn from a nonempty "heavy list" `L i q`, drawn afresh for the question
  asked.  Then its average acceptance probability is still at most `e`.

  The proof is the standard averaging argument: a randomized strategy is a distribution over
  deterministic ones.  Concretely, let `C := (z : Fin p × Q) → {x // x ∈ L z.1 z.2}` be the
  *global* decoded prover, which fixes an answer for **every** question at once.  Each `c : C`
  yields a deterministic strategy, so `houter` applies pointwise; averaging over `c` and swapping
  the two averages (Fubini) leaves, for each fixed random string `R`, a probability over `C` that
  depends only on the `p` coordinates `(i, question R i)`.  Since `i ↦ (i, question R i)` is
  injective, `eventProb_pi_comp_injective` reduces that to the per-`R` probability in
  the statement.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open scoped BigOperators

noncomputable section

/-! ### Marginalization along an injection -/

/-- Marginalization onto the first factor of a uniform product sample. -/
theorem eventProb_fst_of_prod {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (E : A → Prop) :
    Probability.eventProb (fun z : A × B => E z.1) = Probability.eventProb E := by
  classical
  refine (Probability.eventProb_prod_eq_avg_left (fun z : A × B => E z.1)).trans ?_
  exact Probability.avg_const (Probability.eventProb E)

/-- Splitting a uniform dependent product along an injection `f : κ → ι`: the coordinates in the
image of `f` (reindexed by `κ`) and the coordinates outside it. The first component of the image
of `c` is definitionally `fun k => c (f k)`. -/
def piInjectiveEquiv {ι κ : Type*} [DecidableEq ι] (f : κ → ι) (hf : Function.Injective f)
    (X : ι → Type*) :
    ((i : ι) → X i) ≃ ((k : κ) → X (f k)) × ((i : {i : ι // i ∉ Set.range f}) → X i.1) := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range f) X).trans
    ((Equiv.piCongrLeft' (fun i : {i : ι // i ∈ Set.range f} => X i.1)
      (Equiv.ofInjective f hf).symm).prodCongr (Equiv.refl _))

/-- **Marginalization of a uniform dependent product along an injection.**

An event that reads a uniform tuple `c : (i : ι) → X i` only at the coordinates `f k`, for an
injective `f : κ → ι`, has the same probability as the corresponding event for a uniform tuple
indexed by `κ`. -/
-- `[DecidableEq κ]` is needed for the `Fintype ((k : κ) → X (f k))` instance on the right-hand
-- side. (It follows from `hf` and `[DecidableEq ι]`, but instance binders cannot depend on
-- `hf`.)
theorem eventProb_pi_comp_injective {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ]
    (f : κ → ι) (hf : Function.Injective f)
    (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (E : ((k : κ) → X (f k)) → Prop) :
    Probability.eventProb (fun c : ((i : ι) → X i) => E (fun k => c (f k))) = Probability.eventProb E := by
  classical
  refine (Probability.eventProb_equiv (piInjectiveEquiv f hf X)
    (fun c : ((i : ι) → X i) => E (fun k => c (f k)))
    (fun z => E z.1) (fun _ => Iff.rfl)).trans ?_
  exact eventProb_fst_of_prod E

/-! ### The decoded prover -/

section DecodedProver

variable {Q A α : Type*} [Fintype Q] [DecidableEq Q] {r p : ℕ}

omit [Fintype Q] [DecidableEq Q] in
/-- The global randomized decoded prover is nonempty: each heavy list is. -/
theorem globalDecoder_nonempty (L : Fin p → Q → Finset α) (hL : ∀ i q, (L i q).Nonempty) :
    Nonempty ((z : Fin p × Q) → {x // x ∈ L z.1 z.2}) :=
  ⟨fun z => Classical.choice (hL z.1 z.2).to_subtype⟩

omit [Fintype Q] [DecidableEq Q] in
/-- Every global decoded prover is a deterministic strategy, so `houter` applies to it. -/
theorem decodedProver_pointwise_le
    (L : Fin p → Q → Finset α) (decode : Fin p → α → A)
    (question : RandTape r → Fin p → Q)
    (outerAccept : RandTape r → (Fin p → A) → Bool) (e : ℝ)
    (houter : ∀ σ : Fin p → Q → A, Probability.eventProb
      (fun R : RandTape r => outerAccept R (fun i => σ i (question R i)) = true) ≤ e)
    (c : (z : Fin p × Q) → {x // x ∈ L z.1 z.2}) :
    Probability.eventProb (fun R : RandTape r =>
      outerAccept R (fun i => decode i (c (i, question R i))) = true) ≤ e :=
  houter (fun i q => decode i (c (i, q)))

/-- Averaging `decodedProver_pointwise_le` over the global decoded prover. -/
theorem decodedProver_avg_global_le
    (L : Fin p → Q → Finset α) (hL : ∀ i q, (L i q).Nonempty)
    (decode : Fin p → α → A) (question : RandTape r → Fin p → Q)
    (outerAccept : RandTape r → (Fin p → A) → Bool) (e : ℝ)
    (houter : ∀ σ : Fin p → Q → A, Probability.eventProb
      (fun R : RandTape r => outerAccept R (fun i => σ i (question R i)) = true) ≤ e) :
    Probability.avg (fun c : (z : Fin p × Q) → {x // x ∈ L z.1 z.2} =>
      Probability.eventProb (fun R : RandTape r =>
        outerAccept R (fun i => decode i (c (i, question R i))) = true)) ≤ e := by
  classical
  have : Nonempty ((z : Fin p × Q) → {x // x ∈ L z.1 z.2}) := globalDecoder_nonempty L hL
  refine (Probability.avg_le_avg (g := fun _ => e)
    (fun c => decodedProver_pointwise_le L decode question outerAccept e houter c)).trans ?_
  exact le_of_eq (Probability.avg_const e)

/-- Fubini for a uniform product sample: the two iterated averages agree. -/
theorem eventProb_avg_comm {C B : Type*} [Fintype C] [Fintype B] (P : C → B → Prop) :
    Probability.avg (fun c : C => Probability.eventProb (fun b : B => P c b)) =
      Probability.avg (fun b : B => Probability.eventProb (fun c : C => P c b)) := by
  classical
  have h₁ : Probability.avg (fun c : C => Probability.eventProb (fun b : B => P c b))
      = Probability.eventProb (fun z : B × C => P z.2 z.1) :=
    (Probability.eventProb_prod_eq_avg_left (fun z : B × C => P z.2 z.1)).symm
  have h₂ : Probability.avg (fun b : B => Probability.eventProb (fun c : C => P c b))
      = Probability.eventProb (fun z : C × B => P z.1 z.2) :=
    (Probability.eventProb_prod_eq_avg_left (fun z : C × B => P z.1 z.2)).symm
  rw [h₁, h₂]
  exact Probability.eventProb_equiv (Equiv.prodComm B C) _ _ (fun _ => Iff.rfl)

/-- At a fixed random string the global decoded prover is read only at the `p` questions asked,
and `i ↦ (i, question R i)` is injective, so the probability over global decoded provers equals
the probability over the tuple of answers to those `p` questions. -/
theorem eventProb_decodedProver_fixed
    (L : Fin p → Q → Finset α) (hL : ∀ i q, (L i q).Nonempty)
    (decode : Fin p → α → A) (question : RandTape r → Fin p → Q)
    (outerAccept : RandTape r → (Fin p → A) → Bool) (R : RandTape r) :
    Probability.eventProb (fun c : (z : Fin p × Q) → {x // x ∈ L z.1 z.2} =>
        outerAccept R (fun i => decode i (c (i, question R i))) = true) =
      Probability.eventProb (fun c : (i : Fin p) → {x // x ∈ L i (question R i)} =>
        outerAccept R (fun i => decode i (c i)) = true) := by
  classical
  have : ∀ z : Fin p × Q, Nonempty {x // x ∈ L z.1 z.2} := fun z => (hL z.1 z.2).to_subtype
  have hinj : Function.Injective (fun i : Fin p => (i, question R i)) :=
    fun _ _ h => congrArg Prod.fst h
  exact eventProb_pi_comp_injective (fun i : Fin p => (i, question R i)) hinj
    (fun z : Fin p × Q => {x // x ∈ L z.1 z.2})
    (fun c => outerAccept R (fun i => decode i (c i)) = true)

/-- **The decoded prover's average acceptance probability.**

If every deterministic strategy makes the outer verifier accept with probability at most `e`, then
so does the randomized prover that answers each question `q` of prover `i` with `decode i x` for a
uniform `x ∈ L i q`. -/
theorem decodedProver_avg_le {Q A α : Type*} [Fintype Q] [DecidableEq Q]
    {r p : ℕ}
    (L : Fin p → Q → Finset α) (hL : ∀ i q, (L i q).Nonempty)
    (decode : Fin p → α → A)
    (question : RandTape r → Fin p → Q)
    (outerAccept : RandTape r → (Fin p → A) → Bool) (e : ℝ)
    (houter : ∀ σ : Fin p → Q → A, Probability.eventProb
      (fun R : RandTape r => outerAccept R (fun i => σ i (question R i)) = true) ≤ e) :
    Probability.avg (fun R : RandTape r => Probability.eventProb
      (fun c : (i : Fin p) → {x // x ∈ L i (question R i)} =>
        outerAccept R (fun i => decode i (c i)) = true)) ≤ e := by
  classical
  have key : (fun R : RandTape r => Probability.eventProb
      (fun c : (i : Fin p) → {x // x ∈ L i (question R i)} =>
        outerAccept R (fun i => decode i (c i)) = true))
      = (fun R : RandTape r => Probability.eventProb
        (fun c : (z : Fin p × Q) → {x // x ∈ L z.1 z.2} =>
          outerAccept R (fun i => decode i (c (i, question R i))) = true)) := by
    funext R
    exact (eventProb_decodedProver_fixed L hL decode question outerAccept R).symm
  rw [key]
  refine (le_of_eq ?_).trans
    (decodedProver_avg_global_le L hL decode question outerAccept e houter)
  exact (eventProb_avg_comm (C := (z : Fin p × Q) → {x // x ∈ L z.1 z.2})
    (B := RandTape r)
    (fun c R => outerAccept R (fun i => decode i (c (i, question R i))) = true)).symm

end DecodedProver

end

end AroraSudan
end
end PCP.HarshaSudan
