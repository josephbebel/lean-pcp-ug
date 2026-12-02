import PCP.GoldreichSudan.GapPCS

/-!
# Finite reindexing of the Corollary A.4 verifier

Corollary A.4 of Goldreich–Sudan (*Locally Testable Codes and PCPs of Almost-Linear Length*)
needs the restricted `rGapPCS` verifier of Lemma A.3 (`PCP.GoldreichSudan.GapPCS`) with its
random tape, questions and answers reindexed by `Fin` types whose sizes do not depend on the
formula. This file gives that reindexing for a fixed formula; the common sizes are chosen in
`PCP.GoldreichSudan.CorollaryA4.Family`.

Question spaces and random tapes are transported along equivalences. Answer spaces are only
injected into a larger power-of-two alphabet `Fin K`; a symbol outside the image is decoded to a
fixed answer, and the transported verifier rejects such symbols. Thus the original answer type
need not have cardinality `K`.

## Main results

* `transportAbstractedVerifier`, `transportAbstractedVerifier_properties`: the transported
  verifier keeps completeness and the properties of `AbstractedVerifier.Properties`.
* `rGapPCSModuloRand_finEquiv`: the random tape of the restricted verifier is `Fin (2 ^ _)`.
* `rGapPCS_answerCards_le_commonAlphabet`: one power-of-two alphabet holds all answers.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

open scoped BigOperators

/-! ## Finite injections and their decoders -/

/-- The canonical injection of a finite type into a `Fin` alphabet of any larger cardinality. -/
def finAlphabetEmbedding {A : Type*} [Fintype A] {K : ℕ}
    (hK : Fintype.card A ≤ K) : A ↪ Fin K :=
  Function.Embedding.trans (Fintype.equivFin A).toEmbedding (Fin.castLEEmb hK)

/-- Decode an alphabet symbol, with a fixed fallback outside the image of an injection. -/
def decodeAlphabet {A B : Type*} [Nonempty A] [DecidableEq B]
    (e : A ↪ B) (b : B) : A := by
  classical
  exact if hb : b ∈ Set.range e then Classical.choose hb
    else Classical.choice (inferInstance : Nonempty A)

theorem decodeAlphabet_of_encode {A B : Type*} [Nonempty A] [DecidableEq B]
    (e : A ↪ B) (a : A) :
    decodeAlphabet e (e a) = a := by
  classical
  rw [decodeAlphabet]
  split
  · rename_i h
    apply e.injective
    exact Classical.choose_spec h
  · rename_i h
    exact (h ⟨a, rfl⟩).elim

/-- Equality is transported exactly across a finite question equivalence. -/
theorem equiv_apply_eq_iff_eq_symm_apply {A B : Type*} (e : A ≃ B) (a : A) (b : B) :
    e a = b ↔ a = e.symm b := by
  constructor
  · intro h
    calc
      a = e.symm (e a) := (e.symm_apply_apply a).symm
      _ = e.symm b := congrArg e.symm h
  · intro h
    rw [h, e.apply_symm_apply]

/-! ## Transport of an abstract three-prover verifier -/

/-- The verifier `V` transported along equivalences of its random tape and question spaces and
injections of its three answer spaces into one alphabet `Fin K`.

Acceptance requires each answer to lie in the image of its injection, so an unused symbol is
never decoded into a second valid answer. The same image conditions are added to the two
component predicates `V₁` and `V₂`, so the decomposition `accept ↔ V₁ ∧ V₂` is preserved. -/
def transportAbstractedVerifier
    {Q Q₁ Q₂ Q' Q₁' Q₂' A A₁ A₂ Ω Ω' : Type*}
    [Fintype Ω] [Fintype Ω']
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    (eΩ : Ω ≃ Ω') (eQ : Q ≃ Q') (eQ₁ : Q₁ ≃ Q₁') (eQ₂ : Q₂ ≃ Q₂')
    {K : ℕ} (ea : A ↪ Fin K) (ea₁ : A₁ ↪ Fin K) (ea₂ : A₂ ↪ Fin K)
    [Nonempty A] [Nonempty A₁] [Nonempty A₂] :
    AbstractedVerifier Q' Q₁' Q₂' (Fin K) (Fin K) (Fin K) Ω' where
  q := fun r => eQ (V.q (eΩ.symm r))
  q₁ := fun r => eQ₁ (V.q₁ (eΩ.symm r))
  q₂ := fun r => eQ₂ (V.q₂ (eΩ.symm r))
  accept := fun r a a₁ a₂ =>
    a ∈ Set.range ea ∧ a₁ ∈ Set.range ea₁ ∧ a₂ ∈ Set.range ea₂ ∧
      V.accept (eΩ.symm r) (decodeAlphabet ea a) (decodeAlphabet ea₁ a₁)
        (decodeAlphabet ea₂ a₂)
  V₁ := fun r a a₁ =>
    a ∈ Set.range ea ∧ a₁ ∈ Set.range ea₁ ∧
      V.V₁ (eΩ.symm r) (decodeAlphabet ea a) (decodeAlphabet ea₁ a₁)
  V₂ := fun r a a₂ =>
    a ∈ Set.range ea ∧ a₂ ∈ Set.range ea₂ ∧
      V.V₂ (eΩ.symm r) (decodeAlphabet ea a) (decodeAlphabet ea₂ a₂)

/-- Completeness under transport: if the provers `P, P₁, P₂` make `V` accept on every random
string, their encoded answers make the transported verifier accept on every random string. -/
theorem transportAbstractedVerifier_honest
    {Q Q₁ Q₂ Q' Q₁' Q₂' A A₁ A₂ Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    (eΩ : Ω ≃ Ω') (eQ : Q ≃ Q') (eQ₁ : Q₁ ≃ Q₁') (eQ₂ : Q₂ ≃ Q₂')
    {K : ℕ} (ea : A ↪ Fin K) (ea₁ : A₁ ↪ Fin K) (ea₂ : A₂ ↪ Fin K)
    [Nonempty A] [Nonempty A₁] [Nonempty A₂]
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (hP : ∀ r, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r))) :
    ∀ r : Ω',
      (transportAbstractedVerifier V eΩ eQ eQ₁ eQ₂ ea ea₁ ea₂).accept r
        (ea (P (V.q (eΩ.symm r)))) (ea₁ (P₁ (V.q₁ (eΩ.symm r))))
        (ea₂ (P₂ (V.q₂ (eΩ.symm r)))) := by
  intro r
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨P (V.q (eΩ.symm r)), rfl⟩
  · exact ⟨P₁ (V.q₁ (eΩ.symm r)), rfl⟩
  · exact ⟨P₂ (V.q₂ (eΩ.symm r)), rfl⟩
  · simpa only [decodeAlphabet_of_encode] using hP (eΩ.symm r)

/-- Transport preserves `AbstractedVerifier.Properties ε`: decomposition, uniformity of the
three question distributions, and the split property. -/
theorem transportAbstractedVerifier_properties
    {Q Q₁ Q₂ Q' Q₁' Q₂' A A₁ A₂ Ω Ω' : Type*}
    [Fintype Ω] [Fintype Ω'] [Fintype Q] [Fintype Q₁] [Fintype Q₂]
    [Fintype Q'] [Fintype Q₁'] [Fintype Q₂']
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    (eΩ : Ω ≃ Ω') (eQ : Q ≃ Q') (eQ₁ : Q₁ ≃ Q₁') (eQ₂ : Q₂ ≃ Q₂')
    {K : ℕ} (ea : A ↪ Fin K) (ea₁ : A₁ ↪ Fin K) (ea₂ : A₂ ↪ Fin K)
    [Nonempty A] [Nonempty A₁] [Nonempty A₂] {ε : ℝ} (hV : V.Properties ε) :
    (transportAbstractedVerifier V eΩ eQ eQ₁ eQ₂ ea ea₁ ea₂).Properties ε := by
  let V' := transportAbstractedVerifier V eΩ eQ eQ₁ eQ₂ ea ea₁ ea₂
  refine { decomposes := ?_, uniform_q := ?_, uniform_q₁ := ?_, uniform_q₂ := ?_, split := ?_ }
  · intro r a a₁ a₂
    simp only [V', transportAbstractedVerifier]
    rw [hV.decomposes]
    tauto
  · intro x
    calc
      Probability.eventProb (fun r : Ω' => V'.q r = x) =
          Probability.eventProb (fun r : Ω => V'.q (eΩ r) = x) := by
        symm
        apply Probability.eventProb_equiv eΩ
        intro r
        rfl
      _ = Probability.eventProb (fun r : Ω => V.q r = eQ.symm x) := by
        congr 1
        funext r
        simpa [V', transportAbstractedVerifier] using
          propext (equiv_apply_eq_iff_eq_symm_apply eQ (V.q r) x)
      _ = 1 / (Fintype.card Q : ℝ) := hV.uniform_q (eQ.symm x)
      _ = 1 / (Fintype.card Q' : ℝ) := by rw [Fintype.card_congr eQ]
  · intro x
    calc
      Probability.eventProb (fun r : Ω' => V'.q₁ r = x) =
          Probability.eventProb (fun r : Ω => V'.q₁ (eΩ r) = x) := by
        symm
        apply Probability.eventProb_equiv eΩ
        intro r
        rfl
      _ = Probability.eventProb (fun r : Ω => V.q₁ r = eQ₁.symm x) := by
        congr 1
        funext r
        simpa [V', transportAbstractedVerifier] using
          propext (equiv_apply_eq_iff_eq_symm_apply eQ₁ (V.q₁ r) x)
      _ = 1 / (Fintype.card Q₁ : ℝ) := hV.uniform_q₁ (eQ₁.symm x)
      _ = 1 / (Fintype.card Q₁' : ℝ) := by rw [Fintype.card_congr eQ₁]
  · intro x
    calc
      Probability.eventProb (fun r : Ω' => V'.q₂ r = x) =
          Probability.eventProb (fun r : Ω => V'.q₂ (eΩ r) = x) := by
        symm
        apply Probability.eventProb_equiv eΩ
        intro r
        rfl
      _ = Probability.eventProb (fun r : Ω => V.q₂ r = eQ₂.symm x) := by
        congr 1
        funext r
        simpa [V', transportAbstractedVerifier] using
          propext (equiv_apply_eq_iff_eq_symm_apply eQ₂ (V.q₂ r) x)
      _ = 1 / (Fintype.card Q₂ : ℝ) := hV.uniform_q₂ (eQ₂.symm x)
      _ = 1 / (Fintype.card Q₂' : ℝ) := by rw [Fintype.card_congr eQ₂]
  · intro P'
    let P : Q → A := fun x => decodeAlphabet ea (P' (eQ x))
    obtain ⟨S, hS₁, hS₂⟩ := hV.split P
    refine ⟨eQ '' S, ?_, ?_⟩
    · intro P₁' P₂'
      let P₁s : Q₁ → A₁ := fun x => decodeAlphabet ea₁ (P₁' (eQ₁ x))
      let P₂s : Q₂ → A₂ := fun x => decodeAlphabet ea₂ (P₂' (eQ₂ x))
      have hImp : ∀ r : Ω,
          (V'.q (eΩ r) ∈ eQ '' S ∧ V'.V₁ (eΩ r) (P' (V'.q (eΩ r)))
              (P₁' (V'.q₁ (eΩ r)))) →
            V.q r ∈ S ∧ V.V₁ r (P (V.q r)) (P₁s (V.q₁ r)) := by
        intro r
        intro hr
        simp only [V', transportAbstractedVerifier, Equiv.symm_apply_apply] at hr
        rcases hr with ⟨⟨q, hq, hqe⟩, hv⟩
        have hq' : q = V.q r := eQ.injective hqe
        subst q
        change V.q r ∈ S ∧ V.V₁ r (decodeAlphabet ea (P' (eQ (V.q r))))
            (decodeAlphabet ea₁ (P₁' (eQ₁ (V.q₁ r)))) at ⊢
        exact ⟨hq, hv.2.2⟩
      calc
        Probability.eventProb (fun r : Ω' =>
            V'.q r ∈ eQ '' S ∧ V'.V₁ r (P' (V'.q r)) (P₁' (V'.q₁ r))) =
            Probability.eventProb (fun r : Ω =>
              V'.q (eΩ r) ∈ eQ '' S ∧ V'.V₁ (eΩ r) (P' (V'.q (eΩ r)))
                (P₁' (V'.q₁ (eΩ r)))) := by
          symm
          apply Probability.eventProb_equiv eΩ
          intro r
          rfl
        _ ≤ Probability.eventProb (fun r : Ω =>
            V.q r ∈ S ∧ V.V₁ r (P (V.q r)) (P₁s (V.q₁ r))) :=
          Probability.eventProb_mono hImp
        _ < ε / 2 := hS₁ P₁s P₂s
    · intro P₁' P₂'
      let P₁s : Q₁ → A₁ := fun x => decodeAlphabet ea₁ (P₁' (eQ₁ x))
      let P₂s : Q₂ → A₂ := fun x => decodeAlphabet ea₂ (P₂' (eQ₂ x))
      have hImp : ∀ r : Ω,
          (V'.q (eΩ r) ∉ eQ '' S ∧ V'.V₂ (eΩ r) (P' (V'.q (eΩ r)))
              (P₂' (V'.q₂ (eΩ r)))) →
            V.q r ∉ S ∧ V.V₂ r (P (V.q r)) (P₂s (V.q₂ r)) := by
        intro r
        intro hr
        simp only [V', transportAbstractedVerifier, Equiv.symm_apply_apply] at hr
        rcases hr with ⟨hq, hv⟩
        change V.q r ∉ S ∧ V.V₂ r (decodeAlphabet ea (P' (eQ (V.q r))))
            (decodeAlphabet ea₂ (P₂' (eQ₂ (V.q₂ r)))) at ⊢
        refine ⟨?_, hv.2.2⟩
        intro hqS
        apply hq
        exact ⟨V.q r, hqS, rfl⟩
      calc
        Probability.eventProb (fun r : Ω' =>
            V'.q r ∉ eQ '' S ∧ V'.V₂ r (P' (V'.q r)) (P₂' (V'.q₂ r))) =
            Probability.eventProb (fun r : Ω =>
              V'.q (eΩ r) ∉ eQ '' S ∧ V'.V₂ (eΩ r) (P' (V'.q (eΩ r)))
                (P₂' (V'.q₂ (eΩ r)))) := by
          symm
          apply Probability.eventProb_equiv eΩ
          intro r
          rfl
        _ ≤ Probability.eventProb (fun r : Ω =>
            V.q r ∉ S ∧ V.V₂ r (P (V.q r)) (P₂s (V.q₂ r))) :=
          Probability.eventProb_mono hImp
        _ < ε / 2 := hS₂ P₁s P₂s

/-! ## Power-of-two random tape and answer alphabet -/

/-- The random tape of the restricted verifier has `2 ^ (fieldBits * (3m + 5) + selectorBits)`
elements when `|F| = 2 ^ fieldBits`. -/
theorem rGapPCSModuloRand_card_of_card_eq_two_pow
    {F : Type*} [Field F] [Fintype F] {m fieldBits selectorBits : ℕ}
    (hcard : Fintype.card F = 2 ^ fieldBits) :
    Fintype.card (RGapPCSModuloRand F m selectorBits) =
      2 ^ (fieldBits * (3 * m + 5) + selectorBits) := by
  simp only [RGapPCSModuloRand, PCP.HarshaSudan.FullMIPRand, PCP.HarshaSudan.HSPlane,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hcard]
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

/-- The random tape of the restricted verifier as `Fin (2 ^ (fieldBits * (3m + 5) +
selectorBits))`, when `|F| = 2 ^ fieldBits`. -/
def rGapPCSModuloRand_finEquiv
    {F : Type*} [Field F] [Fintype F] {m fieldBits selectorBits : ℕ}
    (hcard : Fintype.card F = 2 ^ fieldBits) :
    RGapPCSModuloRand F m selectorBits ≃
      Fin (2 ^ (fieldBits * (3 * m + 5) + selectorBits)) :=
  (Fintype.equivFin _).trans
    (finCongr (rGapPCSModuloRand_card_of_card_eq_two_pow hcard))

/-- With `answerBits = (b + 2)⁶ · ⌈log₂ q⌉`, the alphabet `Fin (2 ^ answerBits)` is at least as
large as the field (point answers), the bivariate polynomials of degree `≤ d` (plane answers) and
the trivariate polynomials of degree `≤ r·d` (variety answers), whenever `2 ≤ q = |F|`, `d ≤ b`
and `r ≤ b`. The exponent is the degree-box estimate of Lemma A.3 under its added hypothesis
`r ≤ b` (`ERRATA.md` E44). -/
theorem rGapPCS_answerCards_le_commonAlphabet
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r b q d : ℕ}
    (hq : 2 ≤ q) (hcard : Fintype.card F = q) (hd : d ≤ b) (hr : r ≤ b) :
    let answerBits := (b + 2) ^ 6 * Nat.clog 2 q
    Fintype.card F ≤ 2 ^ answerBits ∧
      Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 d) ≤ 2 ^ answerBits ∧
      Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * d)) ≤
        2 ^ answerBits := by
  let answerBits := (b + 2) ^ 6 * Nat.clog 2 q
  have hcoeff : 1 ≤ (b + 2) ^ 6 := Nat.one_le_pow 6 (b + 2) (by omega)
  have hclogScale : Nat.clog 2 q ≤ (b + 2) ^ 6 * Nat.clog 2 q := by
    simpa only [one_mul] using Nat.mul_le_mul_right (Nat.clog 2 q) hcoeff
  have hqPow : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog (by norm_num) q
  have hfield : Fintype.card F ≤ 2 ^ answerBits := by
    rw [hcard]
    exact hqPow.trans (Nat.pow_le_pow_right (by norm_num) hclogScale)
  have hplaneExponent : (d + 1) ^ 2 ≤ (b + 2) ^ 6 := by
    calc
      (d + 1) ^ 2 ≤ (b + 2) ^ 2 :=
        Nat.pow_le_pow_left (Nat.add_le_add hd (by omega)) 2
      _ ≤ (b + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hrd : r * d ≤ b * b := Nat.mul_le_mul hr hd
  have hvarietyBase : r * d + 1 ≤ (b + 2) ^ 2 := by
    calc
      r * d + 1 ≤ b * b + 1 := Nat.add_le_add_right hrd 1
      _ ≤ (b + 2) ^ 2 := by nlinarith
  have hvarietyExponent : (r * d + 1) ^ 3 ≤ (b + 2) ^ 6 := by
    calc
      (r * d + 1) ^ 3 ≤ ((b + 2) ^ 2) ^ 3 :=
        Nat.pow_le_pow_left hvarietyBase 3
      _ = (b + 2) ^ 6 := by ring
  have hqCommon : q ^ ((b + 2) ^ 6) ≤ 2 ^ answerBits := by
    calc
      q ^ ((b + 2) ^ 6) ≤ (2 ^ Nat.clog 2 q) ^ ((b + 2) ^ 6) :=
        Nat.pow_le_pow_left hqPow _
      _ = 2 ^ answerBits := by
        dsimp [answerBits]
        rw [← pow_mul]
        congr 1
        ring
  have hplane :
      Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 d) ≤ 2 ^ answerBits := by
    rw [Fintype.card_coe]
    calc
      (PCP.HarshaSudan.degreeLEPolynomialFinset F 2 d).card ≤
          Fintype.card F ^ ((d + 1) ^ 2) :=
        PCP.HarshaSudan.degreeLEPolynomialFinset_card_le_pow_box F 2 d
      _ = q ^ ((d + 1) ^ 2) := by rw [hcard]
      _ ≤ q ^ ((b + 2) ^ 6) := Nat.pow_le_pow_right (by omega) hplaneExponent
      _ ≤ 2 ^ answerBits := hqCommon
  have hvariety :
      Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * d)) ≤
        2 ^ answerBits := by
    rw [Fintype.card_coe]
    calc
      (PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * d)).card ≤
          Fintype.card F ^ ((r * d + 1) ^ 3) :=
        PCP.HarshaSudan.degreeLEPolynomialFinset_card_le_pow_box F 3 (r * d)
      _ = q ^ ((r * d + 1) ^ 3) := by rw [hcard]
      _ ≤ q ^ ((b + 2) ^ 6) := Nat.pow_le_pow_right (by omega) hvarietyExponent
      _ ≤ 2 ^ answerBits := hqCommon
  exact ⟨hfield, hplane, hvariety⟩

/-! ## Reindexing the variety questions -/

/-- Reindex the constraint component of a tagged variety question by `Fin N` using the equality
`t = N`; the anchor component in `Fin m → F` is unchanged. -/
def rGapPCS_q₂_finEquiv {F : Type*} {m t N : ℕ} (hcard : t = N) :
    RGapPCSVarietyQuestion F m t ≃ Fin N × (Fin m → F) :=
  (finCongr hcard).prodCongr (Equiv.refl (Fin m → F))

end

end
end PCP.GoldreichSudan
