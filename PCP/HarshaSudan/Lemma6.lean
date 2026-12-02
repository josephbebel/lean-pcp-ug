import PCP.HarshaSudan.Inner.ComposedVerifier
import PCP.HarshaSudan.Inner.Claim13
import Probability.Events.ThresholdDensity

/-!
# Harsha–Sudan, Lemma 6: truncating the recursion

This file proves Lemma 6 of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

> **Lemma 6.** For every `ε > 0` and `p < ∞`, there exists a `γ > 0` such that for every
> `r, a : ℤ⁺ → ℤ⁺`,
> `MIP_{1,γ}[p,r,a] ⊆ PCP_{1,½+ε}[r + O(2^{pa}), p+7]`.

from the composed verifier `PCP.HarshaSudan.composedVerifier` and the paper's composed soundness
statement (end of §4):

> The analysis of the soundness of such a verifier is also standard and in particular shows that if
> the composed verifier accepts with probability `½ + 2ε`, then there exist provers `Π₁,…,Π_p` such
> that `V_out` accepts them with probability at least `ε · δ^{2p}`, where `δ` is from Claim 13
> above.  Thus we get a proof of Lemma 6.

Since `PCP.HarshaSudan.Inner.claim13` states Claim 13 with the explicit constant `δ = 2ε`
produced by the paper's own proof, the composed soundness step reads
`ε · (2ε)^{2p}`, and Lemma 6's constant is `γ = (ε/2) · ε^{2p}` (apply the composed step at `ε/2`,
so that `½ + 2(ε/2) = ½ + ε` is exactly Lemma 6's soundness threshold).  The randomness bound
`O(2^{pa})` is witnessed by the explicit constant `K = p + 5`
(`PCP.HarshaSudan.innerBits_le`).

## Soundness proof decomposition

The paper supplies no details for `exists_provers_of_composed_acceptance`: it says only "The
analysis of the soundness of such a verifier is also standard".  The formal proof is divided
into:

1. *Averaging* — from acceptance `≥ ½ + 2ε` over the split tape, an `ε`-fraction of outer random
   strings have inner acceptance `≥ ½ + ε` (`eventProb_outerGood_ge`).
2. *Uniformity of the inner randomness decoding* — `PCP.HarshaSudan.innerTapeEquiv`/`toInnerRand`
   decode an `innerBits p a`-bit tape into `PCP.HarshaSudan.Inner.InnerRand C` by restricting five
   uniform full-space tables to `ℬ = Inner.SatSet C`.  That restriction is uniform on `ℬ`-tables
   (the fibers of the restriction map all have size `2^{5·|ℬᶜ|}`), which identifies the
   `R₂`-probability above with `Inner.acceptanceProb` (`innerTapeToRandExtraEquiv` and
   `eventProb_toInnerRand`).
3. *The empty satisfying-set fiber* — Claim 13 needs the satisfying set nonempty so that the
   proof-derived `B`-oracle is folded.  For `p > 0`, negating one random `A`-query pairs accepting
   and rejecting inner strings when the satisfying set is empty, forcing acceptance exactly
   `1/2` (`inner_acceptanceProb_eq_half_of_isEmpty`).
4. *The Fourier decoder* — by 1–3, `PCP.HarshaSudan.Inner.claim13` supplies, for each good
   outer string, answers `a₁,…,a_p` with `|Â_{i,{aᵢ}}| ≥ 2ε` satisfying the outer circuit.  The
   prover strategies are then obtained by the standard randomized decoding
   (`Π i q :=` sample `α ⊆ 𝒜` with probability `Â_{i,α}²` — a distribution by
   `PCP.HarshaSudan.Inner.sum_Acoef_sq` — and output a uniform element of `α`), which recovers each
   `aᵢ` with probability at least `(2ε)²`, independently across the `p` provers, for a total of
   `ε · (2ε)^{2p}`.  This uses `fourierAnswerWeight_spec`, the product-weight calculation inside
   `exists_provers_of_composed_acceptance`, finite Fubini, and selection of a maximizing
   strategy profile.
-/

namespace PCP.HarshaSudan
section

open Probability Probability

noncomputable section

variable {p : ℕ} {Stmt Question : Type*} [Fintype Question] {r a : ℕ}

/-! ## The averaging half of the composed soundness step -/

/-- **Averaging** (the first half of the composed soundness step): if the composed verifier accepts
with probability at least `½ + 2ε`, then an `ε`-fraction of the *outer* random strings have
inner acceptance probability at least `½ + ε`.

This is Markov's inequality in the finite-average form of
`Probability.eventProb_threshold_ge_avg_sub_threshold`, applied to the split of the composed random
tape into its outer and inner parts (`PCP.HarshaSudan.eventProb_splitTape`). -/
theorem eventProb_outerGood_ge (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (π : QueryProof (composedProofSize p Question r a) 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hacc : 1 / 2 + 2 * ε ≤ (composedVerifier V).acceptanceProb φ π) :
    ε ≤ eventProb (fun R₁ : RandTape r =>
      1 / 2 + ε ≤ eventProb (fun R₂ : RandTape (innerBits p a) =>
        (composedVerifier V).accepts φ π ((splitTape r (innerBits p a)).symm (R₁, R₂)))) := by
  set f : RandTape r → ℝ := fun R₁ =>
    eventProb (fun R₂ : RandTape (innerBits p a) =>
      (composedVerifier V).accepts φ π ((splitTape r (innerBits p a)).symm (R₁, R₂))) with hf
  have havg : 1 / 2 + 2 * ε ≤ Probability.avg f := by
    rw [hf, ← eventProb_splitTape (fun R => (composedVerifier V).accepts φ π R)]
    exact hacc
  have hle : ∀ R₁ : RandTape r, f R₁ ≤ 1 := fun R₁ => eventProb_le_one _
  have hthr := eventProb_threshold_ge_avg_sub_threshold f
    (a := 1 / 2 + ε) (by linarith) havg hle
  have : (1 / 2 + 2 * ε) - (1 / 2 + ε) = ε := by ring
  rw [this] at hthr
  exact hthr

/-! ## Uniformity of the restricted inner tape -/

/-- The unused part of the five full-space random tables: their values outside the satisfying
answer set. -/
abbrev InnerRandExtra {p a : ℕ} (C : (Fin p → Answer a) → Bool) :=
  Fin 5 → {x : Fin p → Answer a // C x ≠ true} → Bool

/-- A full inner tape is an `InnerRand C` together with the five tables' values outside the
satisfying set. The first projection is `toInnerRand C`, so uniformity of `toInnerRand C` follows
from uniformity of the product. -/
def innerTapeToRandExtraEquiv {p a : ℕ} (C : (Fin p → Answer a) → Bool) :
    InnerTape p a ≃ Inner.InnerRand C × InnerRandExtra C where
  toFun t := (toInnerRand C t, fun i x => t.2 (i, x.1))
  invFun z :=
    (fun ix => z.1.fs ix.1 ix.2,
      fun ix => if h : C ix.2 = true then
        (![z.1.f, z.1.g₁, z.1.g₂, z.1.h₁, z.1.h₂] ix.1) ⟨ix.2, h⟩
      else z.2 ix.1 ⟨ix.2, h⟩)
  left_inv := by
    rintro ⟨fs, bs⟩
    apply Prod.ext
    · funext ix
      rfl
    · funext ix
      dsimp only [toInnerRand]
      by_cases h : C ix.2 = true
      · rw [dite_eq_left h]
        rcases ix with ⟨i, x⟩
        fin_cases i <;> rfl
      · rw [dite_eq_right h]
  right_inv := by
    rintro ⟨ρ, extra⟩
    rcases ρ with ⟨fs, f, g₁, g₂, h₁, h₂⟩
    apply Prod.ext
    · dsimp only [toInnerRand]
      congr 1 <;> funext x <;> rw [dite_eq_left x.2] <;> simp
    · funext i x
      dsimp only
      split
      · rename_i h
        exact (x.2 h).elim
      · rfl

/-- Restricting the five uniformly random full-space tables to `SatSet C` produces the uniform
`InnerRand C` distribution. -/
theorem eventProb_toInnerRand {p a : ℕ} (C : (Fin p → Answer a) → Bool)
    (P : Inner.InnerRand C → Prop) :
    eventProb (fun t : InnerTape p a => P (toInnerRand C t)) = eventProb P := by
  calc
    eventProb (fun t : InnerTape p a => P (toInnerRand C t)) =
        eventProb (fun z : Inner.InnerRand C × InnerRandExtra C => P z.1) :=
      eventProb_equiv (innerTapeToRandExtraEquiv C) _ _ (fun _ => Iff.rfl)
    _ = eventProb P := eventProb_fst_eq P

/-! ## The empty satisfying-set fiber -/

/-- If `p > 0`, folded `A`-oracles make the inner verifier accept with probability exactly
`1/2` when the circuit has no satisfying answer tuple.  Negating one uniformly random query
toggles exactly one folded `A`-answer, hence the product of the `A`-answers, while all queries to
the empty-domain `B`-oracle coincide. -/
theorem inner_acceptanceProb_eq_half_of_isEmpty {p a : ℕ}
    {C : (Fin p → Answer a) → Bool} [IsEmpty (Inner.SatSet C)]
    (O : Inner.Oracles C) (hA : ∀ i, PCP.BoolCube.Folded (O.A i)) (hp : 0 < p) :
    Inner.acceptanceProb O = 1 / 2 := by
  let i : Fin p := ⟨0, hp⟩
  let flip : Inner.InnerRand C → Inner.InnerRand C := fun ρ =>
    { ρ with fs := fun j => if j = i then PCP.BoolCube.neg (ρ.fs j) else ρ.fs j }
  have hflipInvolutive : Function.Involutive flip := by
    rintro ⟨fs, f, g₁, g₂, h₁, h₂⟩
    dsimp only [flip]
    congr 1
    funext j x
    by_cases h : j = i <;> simp [h, PCP.BoolCube.neg_apply]
  let flipEquiv : Inner.InnerRand C ≃ Inner.InnerRand C :=
    Equiv.ofBijective flip hflipInvolutive.bijective
  have hacceptSimple : ∀ ρ : Inner.InnerRand C,
      Inner.accepts O ρ ↔ Inner.yProduct O ρ = O.B ρ.f := by
    intro ρ
    have hquery : ∀ f g : Inner.SatSet C → Bool, f = g := by
      intro f g
      funext x
      exact IsEmpty.elim inferInstance x
    have hread : ∀ f g : Inner.SatSet C → Bool, O.B f = O.B g :=
      fun f g => congrArg O.B (hquery f g)
    unfold Inner.accepts Inner.wBit Inner.u₁Bit Inner.u₂Bit Inner.v₁Bit Inner.v₂Bit
      Inner.z₁Bit Inner.z₂Bit
    rw [hread ρ.g₁ ρ.f, hread ρ.g₂ ρ.f, hread ρ.h₁ ρ.f, hread ρ.h₂ ρ.f,
      hread (Inner.gQuery C ρ) ρ.f, hread (Inner.hQuery C ρ) ρ.f]
    cases O.B ρ.f <;> cases Inner.yProduct O ρ <;> simp
  have hyflip : ∀ ρ : Inner.InnerRand C,
      Inner.yProduct O (flip ρ) = !(Inner.yProduct O ρ) := by
    intro ρ
    have hyi : Inner.yBit O (flip ρ) i = !(Inner.yBit O ρ i) := by
      dsimp only [flip, Inner.yBit]
      rw [ite_eq_left rfl]
      exact hA i _
    have hyne : ∀ j : Fin p, j ≠ i →
        Inner.yBit O (flip ρ) j = Inner.yBit O ρ j := by
      intro j hj
      simp [flip, Inner.yBit, hj]
    have hsignNot : ∀ b : Bool,
        Boolean.CubeFourier.signOf (!b) =
          -Boolean.CubeFourier.signOf b := by
      intro b
      cases b <;> norm_num [Boolean.CubeFourier.signOf]
    have hsign :
        Boolean.CubeFourier.signOf (Inner.yProduct O (flip ρ)) =
          -Boolean.CubeFourier.signOf (Inner.yProduct O ρ) := by
      rw [Inner.signOf_yProduct, Inner.signOf_yProduct]
      calc
        (∏ j : Fin p,
            Boolean.CubeFourier.signOf (Inner.yBit O (flip ρ) j)) =
            Boolean.CubeFourier.signOf (Inner.yBit O (flip ρ) i) *
              ∏ j ∈ (Finset.univ.erase i),
                Boolean.CubeFourier.signOf (Inner.yBit O (flip ρ) j) := by
                  exact (Finset.mul_prod_erase (Finset.univ) _
                    (Finset.mem_univ i)).symm
        _ = (-Boolean.CubeFourier.signOf (Inner.yBit O ρ i)) *
              ∏ j ∈ (Finset.univ.erase i),
                Boolean.CubeFourier.signOf (Inner.yBit O ρ j) := by
                  rw [hyi, hsignNot]
                  congr 1
                  apply Finset.prod_congr rfl
                  intro j hj
                  rw [hyne j (Finset.ne_of_mem_erase hj)]
        _ = -(Boolean.CubeFourier.signOf (Inner.yBit O ρ i) *
              ∏ j ∈ (Finset.univ.erase i),
                Boolean.CubeFourier.signOf (Inner.yBit O ρ j)) := by ring
        _ = -(∏ j : Fin p,
              Boolean.CubeFourier.signOf (Inner.yBit O ρ j)) := by
                congr 1
                exact Finset.mul_prod_erase (s := Finset.univ)
                  (f := fun j : Fin p =>
                    Boolean.CubeFourier.signOf (Inner.yBit O ρ j))
                  (Finset.mem_univ i)
    cases hnew : Inner.yProduct O (flip ρ) <;>
      cases hold : Inner.yProduct O ρ <;>
        simp [hnew, hold, Boolean.CubeFourier.signOf] at hsign ⊢ <;>
          norm_num at hsign
  have hacceptFlip : ∀ ρ : Inner.InnerRand C,
      Inner.accepts O (flip ρ) ↔ ¬ Inner.accepts O ρ := by
    intro ρ
    rw [hacceptSimple, hacceptSimple]
    change Inner.yProduct O (flip ρ) = O.B ρ.f ↔
      ¬ Inner.yProduct O ρ = O.B ρ.f
    rw [hyflip]
    cases Inner.yProduct O ρ <;> cases O.B ρ.f <;> simp
  have heq :
      eventProb (fun ρ : Inner.InnerRand C => ¬ Inner.accepts O ρ) =
        eventProb (fun ρ : Inner.InnerRand C => Inner.accepts O ρ) := by
    apply eventProb_equiv flipEquiv
    intro ρ
    change (¬ Inner.accepts O ρ) ↔ Inner.accepts O (flip ρ)
    exact (hacceptFlip ρ).symm
  have hcompl :
      eventProb (fun ρ : Inner.InnerRand C => Inner.accepts O ρ) +
        eventProb (fun ρ : Inner.InnerRand C => ¬ Inner.accepts O ρ) = 1 := by
    classical
    unfold eventProb Probability.avg
    rw [← add_div, ← Finset.sum_add_distrib]
    rw [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    trans ∑ _ρ : Inner.InnerRand C, (1 : ℝ)
    · apply Finset.sum_congr rfl
      intro ρ _
      by_cases h : Inner.accepts O ρ <;> simp [h]
    · simp
  unfold Inner.acceptanceProb
  linarith

/-! ## The Fourier-square answer decoder -/

/-- The paper's randomized decoder weight on an answer `y`: sample a Fourier set `α` with
weight `T̂(α)²`, then sample a uniform member of `α`. -/
def fourierAnswerWeight {I : Type*} [Fintype I] [DecidableEq I]
    (T : (I → Bool) → Bool) (y : I) : ℝ :=
  ∑ α : Finset I, if y ∈ α then
    Boolean.CubeFourier.fourierCoeff
      (fun f => Boolean.CubeFourier.signOf (T f)) α ^ 2 / α.card else 0

/-- A folded Boolean table's Fourier-square decoder is a probability distribution, and its
weight on `y` contains the entire singleton Fourier mass `T̂({y})²`. -/
theorem fourierAnswerWeight_spec {I : Type*} [Fintype I] [DecidableEq I]
    (T : (I → Bool) → Bool) (hT : PCP.BoolCube.Folded T) :
    (∀ y, 0 ≤ fourierAnswerWeight T y) ∧
      (∑ y : I, fourierAnswerWeight T y) = 1 ∧
      ∀ y, Boolean.CubeFourier.fourierCoeff
          (fun f => Boolean.CubeFourier.signOf (T f)) {y} ^ 2 ≤
        fourierAnswerWeight T y := by
  classical
  constructor
  · intro y
    unfold fourierAnswerWeight
    apply Finset.sum_nonneg
    intro α _
    split
    · positivity
    · exact le_rfl
  constructor
  · unfold fourierAnswerWeight
    rw [Finset.sum_comm]
    calc
      (∑ α : Finset I, ∑ y : I, if y ∈ α then
          Boolean.CubeFourier.fourierCoeff
            (fun f => Boolean.CubeFourier.signOf (T f)) α ^ 2 / α.card else 0) =
          ∑ α : Finset I, Boolean.CubeFourier.fourierCoeff
            (fun f => Boolean.CubeFourier.signOf (T f)) α ^ 2 := by
        apply Finset.sum_congr rfl
        intro α _
        by_cases hα : α = ∅
        · subst α
          have hc0 := Inner.fourierCoeff_eq_zero_of_folded_even hT
            (α := (∅ : Finset I)) Even.zero
          rw [hc0]
          simp
        · have hcard : (α.card : ℝ) ≠ 0 := by
            exact_mod_cast (Finset.card_ne_zero.mpr
              (Finset.nonempty_iff_ne_empty.mpr hα))
          simp
          field_simp
      _ = 1 := Inner.sum_fourierCoeff_signOf_sq T
  · intro y
    unfold fourierAnswerWeight
    have hterm :
        (if y ∈ ({y} : Finset I) then
            Boolean.CubeFourier.fourierCoeff
              (fun f => Boolean.CubeFourier.signOf (T f)) {y} ^ 2 /
                ({y} : Finset I).card else 0) =
          Boolean.CubeFourier.fourierCoeff
            (fun f => Boolean.CubeFourier.signOf (T f)) {y} ^ 2 := by simp
    rw [← hterm]
    refine Finset.single_le_sum
      (f := fun α : Finset I => if y ∈ α then
        Boolean.CubeFourier.fourierCoeff
          (fun f => Boolean.CubeFourier.signOf (T f)) α ^ 2 / α.card else 0)
      ?_ (Finset.mem_univ ({y} : Finset I))
    intro α _
    by_cases hy : y ∈ α
    · rw [ite_eq_left hy]
      positivity
    · rw [ite_eq_right hy]

/-! ## The composed soundness step (end of §4) -/

/-- **The composed soundness step** (end of §4): for `p > 0` and `ε > 0`, if the composed verifier
accepts the proof `π` with probability at least `½ + 2ε`, then there exist provers `Π₁,…,Π_p`
accepted by `V_out` with probability at least `ε · δ^{2p}`, where `δ = 2ε` is Claim 13's constant
(`PCP.HarshaSudan.Inner.claim13`). -/
theorem exists_provers_of_composed_acceptance (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (ε : ℝ) (hε : 0 < ε) (hp : 0 < p)
    (π : QueryProof (composedProofSize p Question r a) 1)
    (hacc : 1 / 2 + 2 * ε ≤ (composedVerifier V).acceptanceProb φ π) :
    ∃ Prov : MIPVerifier.Provers p Question a,
      ε * (2 * ε) ^ (2 * p) ≤ V.acceptanceProb φ Prov := by
  classical
  have houterGood := eventProb_outerGood_ge V φ π hε.le hacc
  have hinnerEq : ∀ R₁ : RandTape r,
      eventProb (fun R₂ : RandTape (innerBits p a) =>
        (composedVerifier V).accepts φ π
          ((splitTape r (innerBits p a)).symm (R₁, R₂))) =
        Inner.acceptanceProb (proofOracles V φ π R₁) := by
    intro R₁
    calc
      eventProb (fun R₂ : RandTape (innerBits p a) =>
          (composedVerifier V).accepts φ π
            ((splitTape r (innerBits p a)).symm (R₁, R₂))) =
          eventProb (fun t : InnerTape p a =>
            Inner.accepts (proofOracles V φ π R₁)
              (toInnerRand (outerCircuit V φ R₁) t)) := by
            apply eventProb_equiv (innerTapeEquiv p a) _ _
            intro R₂
            rw [composedVerifier_accepts_iff]
            simp only [outerRand, innerRandOf]
            rw [(splitTape r (innerBits p a)).apply_symm_apply]
      _ = Inner.acceptanceProb (proofOracles V φ π R₁) := by
        exact eventProb_toInnerRand _ _
  have hgood :
      ε ≤ eventProb (fun R₁ : RandTape r =>
        1 / 2 + ε ≤ Inner.acceptanceProb (proofOracles V φ π R₁)) := by
    refine houterGood.trans_eq ?_
    apply congrArg eventProb
    funext R₁
    apply propext
    rw [hinnerEq R₁]
  have hSat : ∀ R₁ : RandTape r,
      1 / 2 + ε ≤ Inner.acceptanceProb (proofOracles V φ π R₁) →
        Nonempty (Inner.SatSet (outerCircuit V φ R₁)) := by
    intro R₁ hR₁
    by_contra hnonempty
    let _ : IsEmpty (Inner.SatSet (outerCircuit V φ R₁)) :=
      not_nonempty_iff.mp hnonempty
    have hfoldA : ∀ i, PCP.BoolCube.Folded ((proofOracles V φ π R₁).A i) := by
      intro i
      exact folded_foldedRead (I := Answer a) ⟨fun _ => false⟩
        (fun k => readBit π (Sum.inl (i, V.query φ R₁ i, k)))
    have hhalf := inner_acceptanceProb_eq_half_of_isEmpty
      (proofOracles V φ π R₁) hfoldA hp
    rw [hhalf] at hR₁
    linarith
  have hClaim : ∀ R₁ : RandTape r,
      1 / 2 + ε ≤ Inner.acceptanceProb (proofOracles V φ π R₁) →
        ∃ x : Inner.SatSet (outerCircuit V φ R₁), ∀ i : Fin p,
          2 * ε ≤ |Inner.Acoef (proofOracles V φ π R₁) i
            {Inner.proj (outerCircuit V φ R₁) i x}| := by
    intro R₁ hR₁
    let _ : Nonempty (Inner.SatSet (outerCircuit V φ R₁)) := hSat R₁ hR₁
    have hfoldB : PCP.BoolCube.Folded (proofOracles V φ π R₁).B := by
      exact folded_foldedRead (hSat R₁ hR₁)
        (fun k => readBit π (Sum.inr (R₁,
          extendQuery (outerCircuit V φ R₁) k.1)))
    exact Inner.claim13 (proofOracles V φ π R₁) hfoldB ε hε hR₁
  let coordTable : Fin p × Question → (Answer a → Bool) → Bool := fun iq =>
    foldedRead (fun k => readBit π (Sum.inl (iq.1, iq.2, k)))
  let weight : Fin p × Question → Answer a → ℝ := fun iq =>
    fourierAnswerWeight (coordTable iq)
  have hweightSpec : ∀ iq : Fin p × Question,
      (∀ y, 0 ≤ weight iq y) ∧ (∑ y, weight iq y) = 1 ∧
        ∀ y, Boolean.CubeFourier.fourierCoeff
            (fun f => Boolean.CubeFourier.signOf (coordTable iq f)) {y} ^ 2 ≤
          weight iq y := by
    intro iq
    apply fourierAnswerWeight_spec
    exact folded_foldedRead (I := Answer a) ⟨fun _ => false⟩
      (fun k => readBit π (Sum.inl (iq.1, iq.2, k)))
  have hDecoded : ∀ R₁ : RandTape r,
      1 / 2 + ε ≤ Inner.acceptanceProb (proofOracles V φ π R₁) →
        ∃ x : Inner.SatSet (outerCircuit V φ R₁), ∀ i : Fin p,
          (2 * ε) ^ 2 ≤ weight (i, V.query φ R₁ i) (x.1 i) := by
    intro R₁ hR₁
    obtain ⟨x, hx⟩ := hClaim R₁ hR₁
    refine ⟨x, fun i => ?_⟩
    have hsingle := (hweightSpec (i, V.query φ R₁ i)).2.2 (x.1 i)
    change Inner.Acoef (proofOracles V φ π R₁) i {x.1 i} ^ 2 ≤
      weight (i, V.query φ R₁ i) (x.1 i) at hsingle
    have hcoef := hx i
    change 2 * ε ≤ |Inner.Acoef (proofOracles V φ π R₁) i {x.1 i}| at hcoef
    nlinarith [sq_abs (Inner.Acoef (proofOracles V φ π R₁) i {x.1 i})]
  let flatWeight : ((Fin p × Question) → Answer a) → ℝ := fun Prov =>
    ∏ iq : Fin p × Question, weight iq (Prov iq)
  have hflatNonneg : ∀ Prov, 0 ≤ flatWeight Prov := by
    intro Prov
    exact Finset.prod_nonneg fun iq _ => (hweightSpec iq).1 (Prov iq)
  have hflatSum : (∑ Prov, flatWeight Prov) = 1 := by
    unfold flatWeight
    rw [← Fintype.piFinset_univ]
    rw [Finset.sum_prod_piFinset]
    simp_rw [(hweightSpec _).2.1]
    simp
  have hrestrictedMass : ∀ R₁ : RandTape r,
      1 / 2 + ε ≤ Inner.acceptanceProb (proofOracles V φ π R₁) →
        (2 * ε) ^ (2 * p) ≤
          ∑ Prov : (Fin p × Question) → Answer a,
            flatWeight Prov *
              if V.accepts φ (Equiv.curry (Fin p) Question (Answer a) Prov) R₁ then 1 else 0 := by
    intro R₁ hR₁
    obtain ⟨x, hx⟩ := hDecoded R₁ hR₁
    let restrictedWeight : Fin p × Question → Answer a → ℝ := fun iq y =>
      if iq.2 = V.query φ R₁ iq.1 then
        if y = x.1 iq.1 then weight iq y else 0
      else weight iq y
    have hcoordSum : ∀ iq : Fin p × Question,
        (∑ y, restrictedWeight iq y) =
          if iq.2 = V.query φ R₁ iq.1 then weight iq (x.1 iq.1) else 1 := by
      intro iq
      by_cases hq : iq.2 = V.query φ R₁ iq.1
      · rw [ite_eq_left hq]
        simp [restrictedWeight, hq]
      · rw [ite_eq_right hq]
        simp only [restrictedWeight, hq, ↓reduceIte]
        exact (hweightSpec iq).2.1
    have hsumRestricted :
        (∑ Prov : (Fin p × Question) → Answer a,
          ∏ iq : Fin p × Question, restrictedWeight iq (Prov iq)) =
          ∏ i : Fin p, weight (i, V.query φ R₁ i) (x.1 i) := by
      rw [← Fintype.piFinset_univ]
      rw [Finset.sum_prod_piFinset]
      simp_rw [hcoordSum]
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      change (∏ q : Question,
        if q = V.query φ R₁ i then weight (i, q) (x.1 i) else 1) =
          weight (i, V.query φ R₁ i) (x.1 i)
      rw [Finset.prod_eq_single (V.query φ R₁ i)]
      · simp
      · intro q _ hq
        rw [ite_eq_right hq]
      · intro hq
        exact (hq (Finset.mem_univ _)).elim
    have hprodLower :
        (2 * ε) ^ (2 * p) ≤ ∏ i : Fin p, weight (i, V.query φ R₁ i) (x.1 i) := by
      calc
        (2 * ε) ^ (2 * p) = ∏ _i : Fin p, (2 * ε) ^ 2 := by
          simp [← pow_mul]
        _ ≤ ∏ i : Fin p, weight (i, V.query φ R₁ i) (x.1 i) := by
          exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => hx i)
    have hpoint : ∀ Prov : (Fin p × Question) → Answer a,
        (∏ iq : Fin p × Question, restrictedWeight iq (Prov iq)) ≤
          flatWeight Prov *
            if V.accepts φ (Equiv.curry (Fin p) Question (Answer a) Prov) R₁ then 1 else 0 := by
      intro Prov
      by_cases hmatch : ∀ i : Fin p, Prov (i, V.query φ R₁ i) = x.1 i
      · have hrestrictedEq :
            (∏ iq : Fin p × Question, restrictedWeight iq (Prov iq)) = flatWeight Prov := by
          unfold flatWeight
          apply Finset.prod_congr rfl
          intro iq _
          by_cases hq : iq.2 = V.query φ R₁ iq.1
          · have hiq : iq = (iq.1, V.query φ R₁ iq.1) := Prod.ext rfl hq
            have hans : Prov iq = x.1 iq.1 := by
              rw [hiq]
              exact hmatch iq.1
            simp only [restrictedWeight]
            rw [ite_eq_left hq, ite_eq_left hans]
          · simp [restrictedWeight, hq]
        have haccepts :
            V.accepts φ (Equiv.curry (Fin p) Question (Answer a) Prov) R₁ := by
          unfold MIPVerifier.accepts
          have hans :
              (fun i => (Equiv.curry (Fin p) Question (Answer a) Prov) i
                (V.query φ R₁ i)) = x.1 := by
            funext i
            exact hmatch i
          rw [hans]
          exact x.2
        rw [hrestrictedEq, ite_eq_left haccepts, mul_one]
      · push Not at hmatch
        obtain ⟨i, hi⟩ := hmatch
        have hrestrictedZero :
            (∏ iq : Fin p × Question, restrictedWeight iq (Prov iq)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ (i, V.query φ R₁ i))
          simp [restrictedWeight, hi]
        rw [hrestrictedZero]
        exact mul_nonneg (hflatNonneg Prov) (by positivity)
    calc
      (2 * ε) ^ (2 * p) ≤
          ∑ Prov : (Fin p × Question) → Answer a,
            ∏ iq : Fin p × Question, restrictedWeight iq (Prov iq) := by
        rw [hsumRestricted]
        exact hprodLower
      _ ≤ ∑ Prov : (Fin p × Question) → Answer a,
          flatWeight Prov *
            if V.accepts φ (Equiv.curry (Fin p) Question (Answer a) Prov) R₁ then 1 else 0 := by
        exact Finset.sum_le_sum fun Prov _ => hpoint Prov
  have hmassNonneg : ∀ R₁ : RandTape r,
      0 ≤ ∑ Prov : (Fin p × Question) → Answer a,
        flatWeight Prov *
          if V.accepts φ (Equiv.curry (Fin p) Question (Answer a) Prov) R₁ then 1 else 0 := by
    intro R₁
    apply Finset.sum_nonneg
    intro Prov _
    exact mul_nonneg (hflatNonneg Prov) (by positivity)
  have hgoodScaled :
      eventProb (fun R₁ : RandTape r =>
        1 / 2 + ε ≤ Inner.acceptanceProb (proofOracles V φ π R₁)) *
          (2 * ε) ^ (2 * p) ≤
        Probability.avg fun R₁ : RandTape r =>
          ∑ Prov : (Fin p × Question) → Answer a,
            flatWeight Prov *
              if V.accepts φ (Equiv.curry (Fin p) Question (Answer a) Prov) R₁ then 1 else 0 := by
    calc
      eventProb (fun R₁ : RandTape r =>
          1 / 2 + ε ≤ Inner.acceptanceProb (proofOracles V φ π R₁)) *
            (2 * ε) ^ (2 * p) =
          Probability.avg (fun R₁ : RandTape r =>
            (2 * ε) ^ (2 * p) *
              if 1 / 2 + ε ≤ Inner.acceptanceProb (proofOracles V φ π R₁)
              then 1 else 0) := by
        rw [Probability.avg_mul_left]
        unfold eventProb
        ring
      _ ≤ Probability.avg (fun R₁ : RandTape r =>
          ∑ Prov : (Fin p × Question) → Answer a,
            flatWeight Prov *
              if V.accepts φ (Equiv.curry (Fin p) Question (Answer a) Prov) R₁ then 1 else 0) := by
        apply Probability.avg_le_avg
        intro R₁
        by_cases hR₁ : 1 / 2 + ε ≤
            Inner.acceptanceProb (proofOracles V φ π R₁)
        · rw [ite_eq_left hR₁, mul_one]
          exact hrestrictedMass R₁ hR₁
        · rw [ite_eq_right hR₁, mul_zero]
          exact hmassNonneg R₁
  have hExpected :
      ε * (2 * ε) ^ (2 * p) ≤
        ∑ Prov : (Fin p × Question) → Answer a,
          flatWeight Prov *
            V.acceptanceProb φ (Equiv.curry (Fin p) Question (Answer a) Prov) := by
    calc
      ε * (2 * ε) ^ (2 * p) ≤
          eventProb (fun R₁ : RandTape r =>
            1 / 2 + ε ≤ Inner.acceptanceProb (proofOracles V φ π R₁)) *
              (2 * ε) ^ (2 * p) := by
        exact mul_le_mul_of_nonneg_right hgood (by positivity)
      _ ≤ Probability.avg (fun R₁ : RandTape r =>
          ∑ Prov : (Fin p × Question) → Answer a,
            flatWeight Prov *
              if V.accepts φ (Equiv.curry (Fin p) Question (Answer a) Prov) R₁ then 1 else 0) :=
        hgoodScaled
      _ = ∑ Prov : (Fin p × Question) → Answer a,
          flatWeight Prov *
            V.acceptanceProb φ (Equiv.curry (Fin p) Question (Answer a) Prov) := by
        rw [Probability.avg_sum_comm]
        apply Finset.sum_congr rfl
        intro Prov _
        rw [Probability.avg_mul_left]
        rfl
  obtain ⟨Prov, _, hProvMax⟩ := Finset.exists_max_image
    (Finset.univ : Finset ((Fin p × Question) → Answer a))
    (fun Prov => V.acceptanceProb φ (Equiv.curry (Fin p) Question (Answer a) Prov))
    Finset.univ_nonempty
  refine ⟨Equiv.curry (Fin p) Question (Answer a) Prov, hExpected.trans ?_⟩
  calc
    (∑ P : (Fin p × Question) → Answer a,
        flatWeight P * V.acceptanceProb φ
          (Equiv.curry (Fin p) Question (Answer a) P)) ≤
        ∑ P : (Fin p × Question) → Answer a,
          flatWeight P * V.acceptanceProb φ
            (Equiv.curry (Fin p) Question (Answer a) Prov) := by
      apply Finset.sum_le_sum
      intro P _
      exact mul_le_mul_of_nonneg_left
        (hProvMax P (Finset.mem_univ P)) (hflatNonneg P)
    _ = V.acceptanceProb φ (Equiv.curry (Fin p) Question (Answer a) Prov) := by
      rw [← Finset.sum_mul, hflatSum, one_mul]

/-! ## Lemma 6 -/

/-- The composed PCP membership witness: the composed verifier at every input length, with perfect
completeness from `composed_completenessOne` and soundness `½ + ε` from
`exists_provers_of_composed_acceptance` against the outer soundness `γ = (ε/2)·(2·(ε/2))^{2p}`. -/
def composedMembership {p : ℕ} {Stmt : ℕ → Type} {L : ∀ n, Stmt n → Prop} {r a : ℕ → ℕ}
    (ε : ℝ) (hε : 0 < ε) (hp : 0 < p)
    (M : MIPMembership p Stmt L 1 (ε / 2 * (2 * (ε / 2)) ^ (2 * p)) r a) :
    PCPMembership Stmt L 1 (1 / 2 + ε) (fun n => r n + innerBits p (a n)) (fun _ => p + 7) where
  proofSize := fun n => composedProofSize p (M.Question n) (r n) (a n)
  verifier := fun n => composedVerifier (M.verifier n)
  completeness := fun n => composed_completenessOne (M.verifier n) (M.completeness n)
  soundness := fun n φ hφ π => by
    by_contra hcon
    push Not at hcon
    obtain ⟨Prov, hProv⟩ :=
      exists_provers_of_composed_acceptance (M.verifier n) φ (ε / 2) (by linarith)
        hp π (by linarith)
    exact absurd (M.soundness n φ hφ Prov) (not_lt.mpr hProv)

/-- **Lemma 6**: for `p ≥ 1` and `ε > 0`,
`MIP_{1,γ}[p,r,a] ⊆ PCP_{1,½+ε}[r + O(2^{pa}), p+7]`, with the explicit constants
`γ = (ε/2)·(2·(ε/2))^{2p}` and `K = p+5` (`PCP.HarshaSudan.innerBits_le`) in the randomness
`r + K·2^{pa}`. -/
theorem lemma6 (p : ℕ) (hp : 1 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℕ,
      ∀ (Stmt : ℕ → Type) (L : ∀ n, Stmt n → Prop) (r a : ℕ → ℕ),
        Nonempty (MIPMembership p Stmt L 1 γ r a) →
        Nonempty (PCPMembership Stmt L 1 (1 / 2 + ε)
          (fun n => r n + K * 2 ^ (p * a n)) (fun _ => p + 7)) := by
  have hhalf : (0 : ℝ) < ε / 2 := by linarith
  have htwo : (0 : ℝ) < 2 * (ε / 2) := by linarith
  refine ⟨ε / 2 * (2 * (ε / 2)) ^ (2 * p), mul_pos hhalf (pow_pos htwo _), p + 5, ?_⟩
  rintro Stmt L r a ⟨M⟩
  refine ⟨(composedMembership ε hε (by omega) M).mono le_rfl le_rfl (fun n => ?_)
    (fun _ => le_rfl)⟩
  exact Nat.add_le_add_left (innerBits_le p (a n) hp) (r n)

end

end
end PCP.HarshaSudan
