import UniqueGames.ConstantRegime.DHKBridge.Sampler.HadLintest
import UniqueGames.ConstantRegime.DHKBridge.Sampler.Types

/-!
# Conditional forced-core transfer for supported MR extraction

`supportedMRExtraction_of_ordinary` transfers ordinary three-space extraction to supported
forced-span extraction. Averaging over preliminary randomness selects a conditional
consistency-outside-list event of mass greater than `2δ`; the ordinary hypothesis supplies
a fresh global linear candidate with agreement at least `δ³`.

`ordinaryMRExtraction_of_plowDim` remains admitted. It assumes a homogeneous point word,
`0 < δ ≤ 1`, and `1/|F| ≤ δ^6/4`. The sampler comparison and polynomial-to-linear candidate
conversion required for an application of PlowDim are not supplied here. The final
`supportedMRExtraction_of_plowDim` depends on this admission.

The degree-one contradiction below concerns the retired PlowDim `hMD` budget. The current
theorem in `PCP/MRLowDegree/Theorems.lean` uses `formalMR21QuarticFieldBudget` instead, so that
old calculation does not rule out the current theorem.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedMRFromPlowDim

open scoped Classical BigOperators
open PCP.DHK
open PCP.DHK.HadLintest (heavyLinearCandidates linearAgreementProb outsideLinearList
  mem_heavyLinearCandidates)
open UniqueGames.ConstantRegime.ConcreteSupportedSampler Codes Probability

noncomputable section

variable {ι F Constraint Instance Proof Out : Type*}
variable [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [Fintype Out] {m : ℕ}

variable (coord : (Hadamard.QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
variable (V : ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance Proof)
variable (inst : Instance)
variable (outPoint : Out → HadLintest.HadAmbient F m)

omit [DecidableEq F] in
/-- The full supported event probability equals the average over `ζ` of the
conditional event probabilities (note 4 §3: the full sampler is the product of
uniform `ζ` and uniform `(x₁,x₂,x₃)`). -/
theorem eventProb_eq_avg_zeta (E : SupportedQFSample ι F Constraint m → Prop) :
    eventProb E =
      Probability.avg (fun ζ : Zeta ι F Constraint =>
        eventProb (fun p : XTriple F m => E (withZeta ζ p))) := by
  classical
  -- Reindex `SupportedQFSample` by `Ξ × X` via the curried equiv.
  let e : SupportedQFSample ι F Constraint m ≃ (Zeta ι F Constraint × XTriple F m) :=
    { toFun := fun R => (zetaOf R, (R.x1, R.x2, R.x3))
      invFun := fun q => withZeta q.1 q.2
      left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
      right_inv := by rintro ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩; rfl }
  have hEequiv :
      eventProb E =
        eventProb (fun q : Zeta ι F Constraint × XTriple F m => E (e.symm q)) := by
    refine eventProb_equiv e E _ ?_
    intro R
    have : e.symm (e R) = R := e.symm_apply_apply R
    rw [this]
  rw [hEequiv]
  -- Now unfold both sides to finite sums and split the product sum.
  unfold eventProb Probability.avg
  rw [Fintype.card_prod]
  rw [Fintype.sum_prod_type]
  -- `e.symm (ζ, p) = withZeta ζ p` definitionally.
  have hsymm : ∀ (ζ : Zeta ι F Constraint) (p : XTriple F m),
      (e.symm (ζ, p)) = withZeta ζ p := fun _ _ => rfl
  simp only [hsymm]
  rw [Finset.sum_div]
  conv_rhs => rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro ζ _
  rw [Nat.cast_mul, div_div, mul_comm]

omit [DecidableEq F] in
/-- **Averaging/pigeonhole over the preliminary randomness** (note 4 §3): if the
*full* event has probability `> δ`, then some fixed `ζ₀` carries the conditional
event (the same event with the preliminary randomness substituted by `ζ₀` and the
three points kept fresh) with probability `> δ`. -/
theorem exists_zeta_of_eventProb_gt
    {E : SupportedQFSample ι F Constraint m → Prop} {δ : ℝ}
    (h : δ < eventProb E) :
    ∃ ζ₀ : Zeta ι F Constraint,
      δ < eventProb (fun p : XTriple F m => E (withZeta ζ₀ p)) := by
  classical
  rw [eventProb_eq_avg_zeta] at h
  -- `δ < avg f` forces some value `f ζ₀ > δ` (else `avg f ≤ δ`).
  by_contra hcon
  push Not at hcon
  have hle : Probability.avg (fun ζ : Zeta ι F Constraint =>
      eventProb (fun p : XTriple F m => E (withZeta ζ p))) ≤ δ := by
    unfold Probability.avg
    rw [div_le_iff₀ (by
      have : (0 : ℕ) < Fintype.card (Zeta ι F Constraint) := Fintype.card_pos
      exact_mod_cast this)]
    calc (∑ ζ : Zeta ι F Constraint,
            eventProb (fun p : XTriple F m => E (withZeta ζ p)))
        ≤ ∑ _ζ : Zeta ι F Constraint, δ :=
          Finset.sum_le_sum (fun ζ _ => hcon ζ)
      _ = δ * (Fintype.card (Zeta ι F Constraint) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (not_lt.mpr hle) h

variable [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]

/--
**Ordinary three-space MR-extraction interface** (note 4 §2 "Base MR extraction
theorem").  For the supported oracle `A` and point word `B`, and for **every**
fixed preliminary randomness `ζ₀`, the conditional sampler over the three fresh
points `(x₁,x₂,x₃)` (with `ζ₀` held fixed) admits MR list-extraction: if the
conditional consistency-outside-`C` mass exceeds `2δ`, there is a fresh heavy
global linear candidate `g ∉ C` with agreement `≥ δ³`.

The conditional consistency event is exactly `supportedCons (withZeta ζ₀ p)`,
which — since `forcedSpan` depends only on `ζ₀` — is the ordinary three-space
consistency `A (T_{ζ₀} + span{x₁,x₂,x₃}) x₁ = B x₁` of note 4 §3's restricted
oracle `O_U(u) := A (T_{ζ₀} + U) u`.  Obtaining this interface from subspace-vs-point
list decoding requires a sampler comparison and linear candidates; this construction remains
admitted in `ordinaryMRExtraction_of_plowDim`. -/
structure OrdinaryMRExtraction
    (A : SupportedSubspaceOracle F m) (B : HadLintest.HadAmbient F m → F) (δ : ℝ) : Prop where
  extracts : ∀ (ζ₀ : Zeta ι F Constraint)
      (C : Finset (HadLintest.HadAmbient F m →ₗ[F] F)),
    2 * δ < eventProb (fun p : XTriple F m =>
      supportedCons coord V inst outPoint A B (withZeta ζ₀ p) ∧
        outsideLinearList (fun R => R.x1) B C (withZeta ζ₀ p)) →
    ∃ g : HadLintest.HadAmbient F m →ₗ[F] F,
      g ∉ C ∧ (δ : ℝ) ^ 3 ≤ linearAgreementProb B g

omit [DecidableEq F] [Fintype Out] [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)] in
/--
**Forced-core MR extraction transfer** (`forced_core_mr_sampler_theorem_proof.md`
§3, fully proved here).  The ordinary three-space MR-extraction interface implies
the supported forced-span MR-extraction interface.

Proof: given the supported full-sample outside-`C` consistency mass `> 2δ`, average
over the preliminary randomness `ζ` (`exists_zeta_of_eventProb_gt`) to get a fixed
`ζ₀` whose conditional mass over `(x₁,x₂,x₃)` is also `> 2δ`; then apply the
ordinary interface at `ζ₀`.  No field budget is used; this is the pure
conditioning/restriction argument of note 4 §3. -/
theorem supportedMRExtraction_of_ordinary
    {A : SupportedSubspaceOracle F m} {B : HadLintest.HadAmbient F m → F} {δ : ℝ}
    (O : OrdinaryMRExtraction coord V inst outPoint A B δ) :
    SupportedMRExtraction coord V inst outPoint A B δ := by
  refine ⟨fun C hC => ?_⟩
  -- Average over `ζ` to fix a favourable `ζ₀`.
  obtain ⟨ζ₀, hζ₀⟩ := exists_zeta_of_eventProb_gt
    (E := fun R => supportedCons coord V inst outPoint A B R ∧
      outsideLinearList (fun R => R.x1) B C R) hC
  -- Apply the ordinary interface at `ζ₀`.
  exact O.extracts ζ₀ C hζ₀

end

end SupportedMRFromPlowDim
end UniqueGames.ConstantRegime
