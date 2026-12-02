import PCP.BGHSV05.MainConstruct.ConcreteShort
import PCP.BGHSV05.MainConstruct.HitterCircuit
import PCP.BGHSV04.MainConstruct.Fixed
import PCP.BGHSV04.MainConstruct.FixedSized

/-!
# The Main Construct carrying its own decision circuit

`PCP.BGHSV04.exists_generalMainConstructFixed` is Theorem 3.1 of [BGHSV04a] (Ben-Sasson, Goldreich,
Harsha, Sudan, Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*) at the
displayed query exponent, but it says nothing about the *decision* complexity of the verifier it
produces, while `PCP.BGHSV05.RobustInnerFamily` (and its budgeted variant
`PCP.BGHSV05.BudgetRobustInnerFamily`) requires each level of the composition chain to come with a
circuit for its own local predicate. That circuit is the hypothesis of
`PCP.BGHSV05.exists_restrict_presentedRobustVerifierSpec` and
`PCP.BGHSV05.exists_repetition_presentedRobustVerifierSpec`, and this file supplies it.

Two inputs provide it:

* `PCP.BGHSV05.exists_generalBaseTiledMainConstructExpectedRobust_structuredPresented_selection`
  (in `PCP.BGHSV05.MainConstruct.ConcreteShort`) is the *selection* step of the proof of Theorem 3.1
  with a `CircuitPresentedWithin (decisionBudget cIn)` witness attached: the physical binary
  decision circuit, whose Reed–Solomon part rests on
  `PCP.BGHSV05.exists_encodedLine_polyLogPresented` (in `PCP.BGHSV05.PhysicalCircuit.ReedSolomon`,
  an inverse additive Cantor–Gao–Mateer FFT);
* `PCP.BGHSV05.DecisionPresentedWithin.hitterRepeat` (in `PCP.BGHSV05.MainConstruct.HitterCircuit`)
  carries that witness through the Lemma 2.11 error-reduction step, which is the only step between
  the selection and the statement of Theorem 3.1.

So this file re-runs `PCP.BGHSV04.exists_generalMainConstructFixedCarrier` and
`PCP.BGHSV04.exists_generalMainConstructFixed` on the *presented* selection. Two constants
change, both universal:

* the robustness is `κ·(1-γ)·δ` rather than `(1-γ)·δ`, with
  `κ = PCP.BGHSV04.spielmanRobustFactorLowerBound ∈ (0,1]` the block-code robustness factor the
  physical presentation charges. `BudgetRobustInnerFamily` leaves the retention factor free
  so that a constant like this is admissible;
* the query constant's exponent grows from `c` to `c + spielmanWalkScale`. Running the Lemma 2.11
  hitter at the `κ`-scaled robustness slack lengthens the walk by the universal factor
  `spielmanWalkScale = ⌈1/κ²⌉`, and `spielmanWalkScale ≤ base ^ spielmanWalkScale` absorbs it into
  the exponent, since the query base is at least `4`.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ## The walk length at the Spielman-scaled robustness slack -/

/-- Ceilings are submultiplicative on the nonnegatives. -/
theorem nat_ceil_mul_le {a b : ℝ} (hb : 0 ≤ b) : ⌈a * b⌉₊ ≤ ⌈a⌉₊ * ⌈b⌉₊ := by
  rw [Nat.ceil_le]
  push_cast
  exact mul_le_mul (Nat.le_ceil a) (Nat.le_ceil b) hb (Nat.cast_nonneg _)

/-- **The universal walk-length inflation charged by the Spielman robustness factor**,
`⌈1/κ²⌉` with `κ = spielmanRobustFactorLowerBound`.

The physically presented selection delivers robustness `κ·ρ` where the unpresented construction
delivers `ρ`, so the Lemma 2.11 hitter must be run at the `κ`-scaled slack, and the second summand
`⌈2/(ε·g²)⌉` of `goldreichWalkLengthBound` grows by `1/κ²`. -/
noncomputable def spielmanWalkScale : ℕ := ⌈1 / spielmanRobustFactorLowerBound ^ (2 : ℕ)⌉₊

theorem one_le_spielmanWalkScale : 1 ≤ spielmanWalkScale := by
  have h0 := spielmanRobustFactorLowerBound_pos
  have h1 := spielmanRobustFactorLowerBound_le_one
  have hge : (1 : ℝ) ≤ 1 / spielmanRobustFactorLowerBound ^ (2 : ℕ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have := hge.trans (Nat.le_ceil (1 / spielmanRobustFactorLowerBound ^ (2 : ℕ)))
  exact_mod_cast this

theorem spielmanWalkScale_pos : 0 < spielmanWalkScale := one_le_spielmanWalkScale

/-- Scaling the robustness slack by `κ` lengthens the Lemma 2.11 walk by at most the universal
factor `spielmanWalkScale`. -/
theorem goldreichWalkLengthBound_spielman_le {s ε g : ℝ} (hε : 0 < ε) (hg : 0 < g) :
    goldreichWalkLengthBound s ε (spielmanRobustFactorLowerBound * g) ≤
      spielmanWalkScale * goldreichWalkLengthBound s ε g := by
  have hκ0 := spielmanRobustFactorLowerBound_pos
  have hEq : 2 / (ε * (spielmanRobustFactorLowerBound * g) ^ (2 : ℕ)) =
      (1 / spielmanRobustFactorLowerBound ^ (2 : ℕ)) * (2 / (ε * g ^ (2 : ℕ))) := by
    field_simp
  have hkey : ⌈2 / (ε * (spielmanRobustFactorLowerBound * g) ^ (2 : ℕ))⌉₊ ≤
      spielmanWalkScale * ⌈2 / (ε * g ^ (2 : ℕ))⌉₊ := by
    rw [hEq]
    exact nat_ceil_mul_le (by positivity)
  have hS := spielmanWalkScale_pos
  simp only [goldreichWalkLengthBound]
  calc ⌈2 / (ε * (1 - s))⌉₊ + ⌈2 / (ε * (spielmanRobustFactorLowerBound * g) ^ (2 : ℕ))⌉₊ + 1
      ≤ spielmanWalkScale * ⌈2 / (ε * (1 - s))⌉₊ +
          spielmanWalkScale * ⌈2 / (ε * g ^ (2 : ℕ))⌉₊ + spielmanWalkScale * 1 :=
        Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ hS) hkey)
          (Nat.le_mul_of_pos_left _ hS)
    _ = spielmanWalkScale * (⌈2 / (ε * (1 - s))⌉₊ + ⌈2 / (ε * g ^ (2 : ℕ))⌉₊ + 1) := by ring

/-! ## The decision budget through hitter repetition -/

/-- The logarithmic factor is monotone. -/
theorem logFactor_mono {a b : ℕ} (h : a ≤ b) : logFactor a ≤ logFactor b :=
  Nat.succ_le_succ (Nat.log_mono_right (by omega))

/-- **Hitter repetition stays inside the decision budget, at one more unit of constant.**

`DecisionPresentedWithin.hitterRepeat` needs `t·B(q) + (t-1) ≤ B'(t·q)`. At
`B = decisionBudget c` the `t` copies of the base circuit cost `c·(t·q)·logFactor(q)^4`, which is
inside `c·(t·q)·logFactor(t·q)^4`, and the `t-1` conjunction gates are inside one further
`(t·q)·logFactor(t·q)^4`. -/
theorem hitterRepeat_decisionBudget_le {c t q : ℕ} (ht : 0 < t) (hq : 0 < q) :
    t * decisionBudget c q + (t - 1) ≤ decisionBudget (c + 1) (t * q) := by
  have hlog : logFactor q ^ 4 ≤ logFactor (t * q) ^ 4 :=
    Nat.pow_le_pow_left (logFactor_mono (Nat.le_mul_of_pos_left q ht)) 4
  have hL : 1 ≤ logFactor (t * q) ^ 4 := Nat.one_le_pow _ _ (logFactor_pos _)
  have h1 : t * decisionBudget c q ≤ c * (t * q) * logFactor (t * q) ^ 4 := by
    simp only [decisionBudget]
    calc t * (c * q * logFactor q ^ 4) = c * (t * q) * logFactor q ^ 4 := by ring
      _ ≤ c * (t * q) * logFactor (t * q) ^ 4 := Nat.mul_le_mul_left _ hlog
  have h2 : t - 1 ≤ 1 * (t * q) * logFactor (t * q) ^ 4 := by
    calc t - 1 ≤ t := Nat.sub_le _ _
      _ ≤ t * q := Nat.le_mul_of_pos_right t hq
      _ = 1 * (t * q) * 1 := by ring
      _ ≤ 1 * (t * q) * logFactor (t * q) ^ 4 := Nat.mul_le_mul_left _ hL
  refine (Nat.add_le_add h1 h2).trans (le_of_eq ?_)
  simp only [decisionBudget]
  ring

/-! ## Absorbing the walk-length factor into the query exponent -/

/-- The universal walk-length factor is inside one further power of the query base. -/
theorem spielmanWalkScale_le_pow_base {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (γ δ : ℝ) :
    spielmanWalkScale ≤ generalMainConstructQueryBase m n γ δ ^ spielmanWalkScale := by
  have hbase : 4 ≤ generalMainConstructQueryBase m n γ δ :=
    four_le_generalMainConstructQueryBase hm n γ δ
  calc spielmanWalkScale ≤ 2 ^ spielmanWalkScale := Nat.le_of_lt (Nat.lt_two_pow_self)
    _ ≤ generalMainConstructQueryBase m n γ δ ^ spielmanWalkScale :=
        Nat.pow_le_pow_left (by omega) _

/-- The query constant at the raised exponent factorizes. -/
theorem generalMainConstructFixedQueryConstant_add (c m n : ℕ) (γ δ : ℝ) (e : ℕ) :
    generalMainConstructFixedQueryConstant (c + e) m n γ δ =
      generalMainConstructFixedQueryConstant c m n γ δ *
        generalMainConstructQueryBase m n γ δ ^ e := by
  simp [generalMainConstructFixedQueryConstant, pow_add]

/-- The walk-length factor is absorbed by raising the query exponent. -/
theorem spielmanWalkScale_mul_queryConstant_le {c m : ℕ} (hm : 2 ≤ m) (n : ℕ) (γ δ : ℝ) :
    spielmanWalkScale * generalMainConstructFixedQueryConstant c m n γ δ ≤
      generalMainConstructFixedQueryConstant (c + spielmanWalkScale) m n γ δ := by
  rw [generalMainConstructFixedQueryConstant_add]
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (spielmanWalkScale_le_pow_base hm n γ δ)

/-! ## The size hypothesis and the proximity cap at a raised constant -/

/-- The Theorem 3.1 size hypothesis at a larger constant implies it at a smaller one. -/
theorem generalMainConstruct_size_hypothesis_mono {n m c c' : ℕ} (hm : 2 ≤ m) (hcc : c ≤ c')
    {γ δ : ℝ}
    (h : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥ Real.rpow (m : ℝ) ((c' * m : ℕ) : ℝ) / (γ * δ) ^ 4)
    (hγδ : 0 < (γ * δ) ^ 4) :
    Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥ Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 := by
  refine le_trans ?_ h
  have hexp : Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) ≤ Real.rpow (m : ℝ) ((c' * m : ℕ) : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) ?_
    exact_mod_cast Nat.mul_le_mul_right m hcc
  gcongr

/-- The Main Construct's proximity cap at a larger constant implies it at a smaller one. -/
theorem generalMainConstruct_cap_mono {c c' : ℕ} (hc : 0 < c) (hcc : c ≤ c') {γ δ : ℝ}
    (hγ0 : 0 < γ) (h : δ ≤ γ / (c' : ℝ)) : δ ≤ γ / (c : ℝ) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hccR : (c : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hcc
  refine h.trans ?_
  gcongr

/-- The `κ`-scaled robustness the physically presented chain delivers still dominates
`κ·(1-γ)·δ` after the Lemma 2.11 slack is subtracted. -/
theorem spielman_robustness_slack {δ γ : ℝ} (hδ : 0 < δ) (hγ1 : γ < 1 / 2) :
    spielmanRobustFactorLowerBound * ((1 - γ) * δ) ≤
      spielmanRobustFactorLowerBound * ((1 - γ / 3) ^ 2 * δ) -
        spielmanRobustFactorLowerBound * (γ * ((1 - γ / 3) ^ 2 * δ) / 3) := by
  have h := mainConstruct_robustness_slack hδ hγ1
  have hκ := spielmanRobustFactorLowerBound_pos.le
  nlinarith

/-! ## Theorem 3.1 with its decision-complexity clause -/

set_option maxHeartbeats 1000000 in
/-- **The Main Construct in carrier form, carrying a circuit for its own local predicate.**

The presented variant of `PCP.BGHSV04.exists_generalMainConstructFixedCarrier`: the same argument,
run on `exists_generalBaseTiledMainConstructExpectedRobust_structuredPresented_selection` and with
the decision circuit transported through Lemma 2.11 by `DecisionPresentedWithin.hitterRepeat`.

The last conjunct is Lemma 2.11's `hlocal`: the selection step proves that every local accepting set
of the selected verifier is nonempty, and `hitterRepeat_langInhabited` carries that across the
error-reduction step. It is a property of *this* verifier. The general statement "every robustly
sound verifier has nonempty local accepting sets" is false, since a single empty accepting set
costs only `1/|Rand|` of the soundness event, and the read-everything verifier of
`PCP.BGHSV05.Theorem26.Crossover` cannot be applied without it
(`not_robustSoundnessProb_of_acceptLocal_empty`). -/
theorem exists_generalMainConstructFixedCarrierPresented :
    ∃ c cIn : ℕ, 0 < c ∧ 0 < cIn ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen fieldExp w width : ℕ) (Rand : Type) (_ : Fintype Rand)
              (_ : Nonempty Rand),
            0 < width ∧
            generalBaseTiledPackagedQueryCount m n fieldExp w width ≤
              generalMainConstructFixedQueryConstant c m n γ δ * 2 ^ blockHeight m n ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1
                (generalBaseTiledPackagedQueryCount m n fieldExp w width) Rand
                (circuitValueLanguage n) δ γ,
              V.RobustSoundnessProb (spielmanRobustFactorLowerBound * ((1 - γ) * δ)) γ ∧
                DecisionPresentedWithin (decisionBudget cIn) V ∧
                LangInhabited (compositionInnerLang V) := by
  classical
  obtain ⟨c₁, cIn₁, hc₁, hcIn₁, hchain⟩ :=
    exists_generalBaseTiledMainConstructExpectedRobust_structuredPresented_selection
  refine ⟨c₁ + spielmanWalkScale, cIn₁ + 1, by omega, by omega, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  have hγδpos : (0 : ℝ) < (γ * δ) ^ 4 := by positivity
  have hsize₁ := generalMainConstruct_size_hypothesis_mono hm (Nat.le_add_right c₁ _) hsize hγδpos
  have hδγ₁ := generalMainConstruct_cap_mono hc₁ (Nat.le_add_right c₁ _) hγ0 hδγ
  obtain ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, s,
    hw, hs0, hs1, _hseq, _hproofLen, _hrandcard, hC, V, hrobust, hlocal, hpres⟩ :=
    hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize₁ hδγ₁
  let _ : Fintype Rand := randFintype
  let _ : Nonempty Rand := randNonempty
  have hρpos : 0 < (1 - γ / 3) ^ 2 * δ := mainConstruct_expectedRobustness_pos hδ0 hγ1
  have hslack0 : 0 < γ * ((1 - γ / 3) ^ 2 * δ) / 3 := by positivity
  have hκ0 := spielmanRobustFactorLowerBound_pos
  have hslackκ : 0 < spielmanRobustFactorLowerBound * (γ * ((1 - γ / 3) ^ 2 * δ) / 3) := by
    positivity
  have hqpos : 0 < generalBaseTiledPackagedQueryCount m n fieldExp w width :=
    generalBaseTiledPackagedQueryCount_pos hw
  obtain ⟨t, Sample, sampleFintype, ht, htle, hcard, _hbits, H, hprob⟩ :=
    goldreichPoweredWalkHitterRepeat_of_parameters_le hs0 hs1 hγ0 hslackκ hqpos V hlocal hrobust
  let _ : Fintype Sample := sampleFintype
  have hSampleNonempty : Nonempty Sample := Fintype.card_pos_iff.mp hcard
  refine ⟨proofLen, fieldExp, w, width * t, Sample, sampleFintype, hSampleNonempty,
    Nat.mul_pos hw ht, ?_, ?_⟩
  · rw [generalBaseTiledPackagedQueryCount_mul]
    have hwalk : t ≤
        spielmanWalkScale * goldreichWalkLengthBound s γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3) :=
      htle.trans (goldreichWalkLengthBound_spielman_le hγ0 hslack0)
    calc t * generalBaseTiledPackagedQueryCount m n fieldExp w width
        ≤ (spielmanWalkScale *
            goldreichWalkLengthBound s γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3)) *
              generalBaseTiledPackagedQueryCount m n fieldExp w width :=
          Nat.mul_le_mul_right _ hwalk
      _ = spielmanWalkScale *
            generalBaseTiledPackagedQueryCount m n fieldExp w
              (width * goldreichWalkLengthBound s γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3)) := by
          rw [generalBaseTiledPackagedQueryCount_mul]; ring
      _ ≤ spielmanWalkScale *
            (generalMainConstructFixedQueryConstant c₁ m n γ δ * 2 ^ blockHeight m n) :=
          Nat.mul_le_mul_left _ hC
      _ = (spielmanWalkScale * generalMainConstructFixedQueryConstant c₁ m n γ δ) *
            2 ^ blockHeight m n := by ring
      _ ≤ generalMainConstructFixedQueryConstant (c₁ + spielmanWalkScale) m n γ δ *
            2 ^ blockHeight m n :=
          Nat.mul_le_mul_right _ (spielmanWalkScale_mul_queryConstant_le hm n γ δ)
  · rw [generalBaseTiledPackagedQueryCount_mul]
    refine ⟨PCPPVerifier.hitterRepeat V H,
      PCPPVerifier.robustSoundnessProb_mono _ hprob (spielman_robustness_slack hδ0 hγ1), ?_, ?_⟩
    · exact DecisionPresentedWithin.hitterRepeat V H ht hpres
        (hitterRepeat_decisionBudget_le ht hqpos)
    · exact hitterRepeat_langInhabited V H
        ((langInhabited_compositionInnerLang_iff V).2 fun x R => hlocal x R)

/-- **Theorem 3.1 (Main Construct) at general `m ≥ 2`, with a decision circuit.**

`PCP.BGHSV04.exists_generalMainConstructFixed` plus the clause `RobustInnerFamily` and
`BudgetRobustInnerFamily` need: the verifier comes with a circuit for its own local predicate,
inside the paper's `poly(log)` decision budget `decisionBudget cIn`.

The robustness is `κ·(1-γ)·δ` with `κ = spielmanRobustFactorLowerBound` a universal constant in
`(0,1]`; this is why the retention factor `θ` of a composition level is left free rather than
fixed at `1-γ`.

`LangInhabited (compositionInnerLang V)` is Lemma 2.11's `hlocal`, stated so that the chain's
terminal read-everything ingredient can be applied to the verifier's own decision language; see
`exists_generalMainConstructFixedCarrierPresented`. -/
theorem exists_generalMainConstructFixedPresented :
    ∃ c cIn : ℕ, 0 < c ∧ 0 < cIn ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
            queryCount ^ m <
                generalMainConstructFixedQueryConstant c m n γ δ ^ m *
                  (2 ^ m * (5 * (3 * n + 19))) ∧
              ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand
                  (circuitValueLanguage n) δ γ,
                V.RobustSoundnessProb (spielmanRobustFactorLowerBound * ((1 - γ) * δ)) γ ∧
                  DecisionPresentedWithin (decisionBudget cIn) V ∧
                  LangInhabited (compositionInnerLang V) := by
  obtain ⟨c, cIn, hc, hcIn, hchain⟩ := exists_generalMainConstructFixedCarrierPresented
  refine ⟨c, cIn, hc, hcIn, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, hw, hC, V,
    hrobust, hpres, hinh⟩ := hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  have hCst : 0 < generalMainConstructFixedQueryConstant c m n γ δ :=
    Nat.pow_pos (lt_of_lt_of_le (by norm_num) (four_le_generalMainConstructQueryBase hm n γ δ))
  exact ⟨proofLen, _, Rand, randFintype, randNonempty,
    generalBaseTiledPackagedQueryCount_pow_lt_of_le (by omega) hCst hC, V, hrobust, hpres, hinh⟩

/-- **Theorem 3.1 with its query count known to be positive.**

`exists_generalMainConstructFixedPresented` does not state that the packaged query count is
positive, which `generalBaseTiledPackagedQueryCount_pos` proves outright from `0 < width`. The chain
needs it: BGHSV04a Stage I's proof-length invariant is `K + ℓ ≤ 2^r · d`, and the factor `d` on the
right cannot be allowed to vanish. (A zero-query verifier would make the invariant false for every
nonempty statement, and nothing in `PCP.BGHSV05.PresentedRobustVerifierSpec` rules one out on its
own — robust soundness is vacuous at a language with no far inputs.) -/
theorem exists_generalMainConstructFixedPresented_pos :
    ∃ c cIn : ℕ, 0 < c ∧ 0 < cIn ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
            0 < queryCount ∧
            queryCount ^ m <
                generalMainConstructFixedQueryConstant c m n γ δ ^ m *
                  (2 ^ m * (5 * (3 * n + 19))) ∧
              ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand
                  (circuitValueLanguage n) δ γ,
                V.RobustSoundnessProb (spielmanRobustFactorLowerBound * ((1 - γ) * δ)) γ ∧
                  DecisionPresentedWithin (decisionBudget cIn) V ∧
                  LangInhabited (compositionInnerLang V) := by
  obtain ⟨c, cIn, hc, hcIn, hchain⟩ := exists_generalMainConstructFixedCarrierPresented
  refine ⟨c, cIn, hc, hcIn, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, hw, hC, V,
    hrobust, hpres, hinh⟩ := hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  have hCst : 0 < generalMainConstructFixedQueryConstant c m n γ δ :=
    Nat.pow_pos (lt_of_lt_of_le (by norm_num) (four_le_generalMainConstructQueryBase hm n γ δ))
  exact ⟨proofLen, _, Rand, randFintype, randNonempty,
    generalBaseTiledPackagedQueryCount_pos hw,
    generalBaseTiledPackagedQueryCount_pow_lt_of_le (by omega) hCst hC, V, hrobust, hpres, hinh⟩

end

end
end PCP.BGHSV05

namespace PCP.BGHSV05
section

open PCP.BGHSV04
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ## The presented Main Construct with its proof length and its randomness

`exists_generalMainConstructFixedPresented` above states a query bound and nothing else about the
verifier's parameters. The randomness accounting for Theorem 2.6 of [BGHSV05] (*Short PCPs
Verifiable in Polylogarithmic Time*, by the same authors) needs the other two, because the
composition chain's per-level randomness exponent is
`rIn = max (padRandExponent |Rand| η) ⌈log₂(bound + proofLen)⌉`.

Both are bounded in `PCP.BGHSV04`: `PCP.BGHSV04.mainConstructFixedSizeBound` bounds the proof
length and `PCP.BGHSV04.mainConstructFixedRandBoundOf` the random tape, the latter parametric in
Lemma 2.11's walk length so that the Spielman-scaled deviation parameter of the *presented*
construction can be absorbed by `goldreichWalkLengthBound_spielman_le`. The two bounds are carried
by the same selection step as the decision circuit; see
`PCP.BGHSV05.MainConstruct.ConcreteShort`. -/

/-- **The randomness majorant of the presented Main Construct.**

`PCP.BGHSV04.mainConstructFixedRandBound` is stated at the walk length
`goldreichWalkLengthBound s γ (γρ/3)`; the presented construction runs Lemma 2.11 at the
`κ`-scaled deviation `κ·γρ/3`, hence at a walk length longer by the universal factor
`spielmanWalkScale`. -/
def presentedMainConstructRandBound (B₀ c m n : ℕ) (γ δ : ℝ) : ℕ :=
  mainConstructFixedRandBoundOf B₀ c m n γ δ
    (spielmanWalkScale *
      goldreichWalkLengthBound (1 - (1 - γ / 3) ^ 2 * δ) γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3))

/-- The size majorant only grows with the packaging constant. -/
theorem mainConstructFixedSizeBound_mono_const {c c' : ℕ} (h : c ≤ c') (m n : ℕ) (γ δ : ℝ) :
    mainConstructFixedSizeBound c m n γ δ ≤ mainConstructFixedSizeBound c' m n γ δ := by
  have hone : 1 ≤ generalMainConstructQueryBase m n γ δ := by
    unfold generalMainConstructQueryBase; omega
  unfold mainConstructFixedSizeBound generalMainConstructFixedQueryConstant
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right hone h) m)

/-- The randomness majorant only grows with the packaging constant. -/
theorem mainConstructFixedRandBoundOf_mono_const {c c' : ℕ} (h : c ≤ c') (B₀ m n t : ℕ) (γ δ : ℝ) :
    mainConstructFixedRandBoundOf B₀ c m n γ δ t ≤
      mainConstructFixedRandBoundOf B₀ c' m n γ δ t := by
  unfold mainConstructFixedRandBoundOf
  exact Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (mainConstructFixedSizeBound_mono_const h m n γ δ) 6))

set_option maxHeartbeats 1000000 in
/-- **The presented Main Construct in carrier form, with its proof length and its randomness.**

The sized variant of `exists_generalMainConstructFixedCarrierPresented`: Lemma 2.11 is applied
through `PCP.BGHSV04.exists_uniformWalkHitterRepeat_card`, whose branching constant `B₀` is chosen
before the verifier, so the repeated random-string type's cardinality is *bounded* rather than
merely existential. Everything else — the decision circuit, the inhabited local accepting sets, the
query bound, the `κ`-scaled robustness — is exactly as in the unsized variant. -/
theorem exists_generalMainConstructFixedCarrierPresentedSized :
    ∃ c cIn B₀ : ℕ, 0 < c ∧ 0 < cIn ∧ 0 < B₀ ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen fieldExp w width : ℕ) (Rand : Type) (randFintype : Fintype Rand)
              (_ : Nonempty Rand),
            0 < width ∧
            proofLen ≤ mainConstructFixedSizeBound c m n γ δ ∧
            @Fintype.card Rand randFintype ≤ presentedMainConstructRandBound B₀ c m n γ δ ∧
            generalBaseTiledPackagedQueryCount m n fieldExp w width ≤
              generalMainConstructFixedQueryConstant c m n γ δ * 2 ^ blockHeight m n ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1
                (generalBaseTiledPackagedQueryCount m n fieldExp w width) Rand
                (circuitValueLanguage n) δ γ,
              V.RobustSoundnessProb (spielmanRobustFactorLowerBound * ((1 - γ) * δ)) γ ∧
                DecisionPresentedWithin (decisionBudget cIn) V ∧
                LangInhabited (compositionInnerLang V) := by
  classical
  obtain ⟨c₁, cIn₁, hc₁, hcIn₁, hchain⟩ :=
    exists_generalBaseTiledMainConstructExpectedRobust_structuredPresented_selection
  obtain ⟨B₀, hB₀, hhit⟩ := exists_uniformWalkHitterRepeat_card
  refine ⟨c₁ + spielmanWalkScale, cIn₁ + 1, B₀, by omega, by omega, hB₀, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  have hγδpos : (0 : ℝ) < (γ * δ) ^ 4 := by positivity
  have hsize₁ := generalMainConstruct_size_hypothesis_mono hm (Nat.le_add_right c₁ _) hsize hγδpos
  have hδγ₁ := generalMainConstruct_cap_mono hc₁ (Nat.le_add_right c₁ _) hγ0 hδγ
  obtain ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, s,
    hw, hs0, hs1, hseq, hproofLen, hrandcard, hC, V, hrobust, hlocal, hpres⟩ :=
    hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize₁ hδγ₁
  subst hseq
  let _ : Fintype Rand := randFintype
  let _ : Nonempty Rand := randNonempty
  have hρpos : 0 < (1 - γ / 3) ^ 2 * δ := mainConstruct_expectedRobustness_pos hδ0 hγ1
  have hslack0 : 0 < γ * ((1 - γ / 3) ^ 2 * δ) / 3 := by positivity
  have hκ0 := spielmanRobustFactorLowerBound_pos
  have hslackκ : 0 < spielmanRobustFactorLowerBound * (γ * ((1 - γ / 3) ^ 2 * δ) / 3) := by
    positivity
  have hqpos : 0 < generalBaseTiledPackagedQueryCount m n fieldExp w width :=
    generalBaseTiledPackagedQueryCount_pos hw
  obtain ⟨t, Sample, sampleFintype, ht, htle, hcardpos, hcardle, H, hprob⟩ :=
    hhit Rand hs0 hs1 hγ0 hslackκ hqpos V hlocal hrobust
  let _ : Fintype Sample := sampleFintype
  have hSampleNonempty : Nonempty Sample := Fintype.card_pos_iff.mp hcardpos
  have hwalk : t ≤
      spielmanWalkScale * goldreichWalkLengthBound (1 - (1 - γ / 3) ^ 2 * δ) γ
        (γ * ((1 - γ / 3) ^ 2 * δ) / 3) :=
    htle.trans (goldreichWalkLengthBound_spielman_le hγ0 hslack0)
  refine ⟨proofLen, fieldExp, w, width * t, Sample, sampleFintype, hSampleNonempty,
    Nat.mul_pos hw ht, ?_, ?_, ?_, ?_⟩
  · exact hproofLen.trans (mainConstructFixedSizeBound_mono_const (Nat.le_add_right c₁ _) m n γ δ)
  · -- the randomness clause: the base tape times Lemma 2.11's walk factor
    have hstep : @Fintype.card Sample sampleFintype ≤
        mainConstructFixedRandBoundOf B₀ c₁ m n γ δ t := by
      refine hcardle.trans ?_
      unfold mainConstructFixedRandBoundOf mainConstructFixedSizeBound
      exact Nat.mul_le_mul_right _ hrandcard
    refine hstep.trans ?_
    refine (mainConstructFixedRandBoundOf_mono hB₀ hwalk).trans ?_
    exact mainConstructFixedRandBoundOf_mono_const (Nat.le_add_right c₁ _) B₀ m n _ γ δ
  · rw [generalBaseTiledPackagedQueryCount_mul]
    calc t * generalBaseTiledPackagedQueryCount m n fieldExp w width
        ≤ (spielmanWalkScale *
            goldreichWalkLengthBound (1 - (1 - γ / 3) ^ 2 * δ) γ
              (γ * ((1 - γ / 3) ^ 2 * δ) / 3)) *
              generalBaseTiledPackagedQueryCount m n fieldExp w width :=
          Nat.mul_le_mul_right _ hwalk
      _ = spielmanWalkScale *
            generalBaseTiledPackagedQueryCount m n fieldExp w
              (width * goldreichWalkLengthBound (1 - (1 - γ / 3) ^ 2 * δ) γ
                (γ * ((1 - γ / 3) ^ 2 * δ) / 3)) := by
          rw [generalBaseTiledPackagedQueryCount_mul]; ring
      _ ≤ spielmanWalkScale *
            (generalMainConstructFixedQueryConstant c₁ m n γ δ * 2 ^ blockHeight m n) :=
          Nat.mul_le_mul_left _ hC
      _ = (spielmanWalkScale * generalMainConstructFixedQueryConstant c₁ m n γ δ) *
            2 ^ blockHeight m n := by ring
      _ ≤ generalMainConstructFixedQueryConstant (c₁ + spielmanWalkScale) m n γ δ *
            2 ^ blockHeight m n :=
          Nat.mul_le_mul_right _ (spielmanWalkScale_mul_queryConstant_le hm n γ δ)
  · rw [generalBaseTiledPackagedQueryCount_mul]
    refine ⟨PCPPVerifier.hitterRepeat V H,
      PCPPVerifier.robustSoundnessProb_mono _ hprob (spielman_robustness_slack hδ0 hγ1), ?_, ?_⟩
    · exact DecisionPresentedWithin.hitterRepeat V H ht hpres
        (hitterRepeat_decisionBudget_le ht hqpos)
    · exact hitterRepeat_langInhabited V H
        ((langInhabited_compositionInnerLang_iff V).2 fun x R => hlocal x R)

/-- **The Main Construct's query count is at least the block side `2^{blockHeight m n}`.**

The packaged count is `(generalWindowTiledCarrier m n fieldExp + w)·width` and the carrier is
`7·2^{blockHeight+fieldExp} + 2^{blockHeight}`, so the block side is a summand of it and `width ≥ 1`
keeps it.

This is the lower half of the `n^{1/m}` shape.
`generalBaseTiledPackagedQueryCount_pow_lt_of_le` bounds the count *above* by
`Cst·2^{blockHeight m n}`; the chain's randomness accounting needs the other side, because a chain
whose statement size shrinks faster than an `m`-th root per level reaches the terminal ingredient
while the statement is still exponentially large in the level index. With
`rpow_le_two_pow_blockHeight` (`n^{1/m} ≤ 2^{blockHeight m n}`) this says the level's query count is
at least an `m`-th root of its own instance size. -/
theorem two_pow_blockHeight_le_generalBaseTiledPackagedQueryCount {m n fieldExp w width : ℕ}
    (hw : 0 < width) :
    2 ^ blockHeight m n ≤ generalBaseTiledPackagedQueryCount m n fieldExp w width := by
  have hcarrier : 2 ^ blockHeight m n ≤ generalWindowTiledCarrier m n fieldExp + w := by
    simp only [generalWindowTiledCarrier]
    omega
  calc 2 ^ blockHeight m n ≤ generalWindowTiledCarrier m n fieldExp + w := hcarrier
    _ = (generalWindowTiledCarrier m n fieldExp + w) * 1 := (Nat.mul_one _).symm
    _ ≤ (generalWindowTiledCarrier m n fieldExp + w) * width := Nat.mul_le_mul_left _ hw
    _ = generalBaseTiledPackagedQueryCount m n fieldExp w width := rfl

/-- **Theorem 3.1 (Main Construct) at general `m ≥ 2`, with a decision circuit, a positive query
count, a proof-length bound and a randomness bound.**

The sized variant of `exists_generalMainConstructFixedPresented_pos`. The query clause is stated in
exactly the literal form the chain's `PCP.BGHSV05.mainConstructLevelQueryCap` reads, so the two
statements are interchangeable.

**The query count is also bounded *below*, by `2^{blockHeight m n}`** — see
`two_pow_blockHeight_le_generalBaseTiledPackagedQueryCount` for why that side is wanted.  It is read
off the same formula as the upper bound. -/
theorem exists_generalMainConstructFixedPresentedSized_pos :
    ∃ c cIn B₀ : ℕ, 0 < c ∧ 0 < cIn ∧ 0 < B₀ ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (randFintype : Fintype Rand)
              (_ : Nonempty Rand),
            0 < queryCount ∧
            2 ^ blockHeight m n ≤ queryCount ∧
            proofLen ≤ mainConstructFixedSizeBound c m n γ δ ∧
            @Fintype.card Rand randFintype ≤ presentedMainConstructRandBound B₀ c m n γ δ ∧
            queryCount ^ m <
                generalMainConstructFixedQueryConstant c m n γ δ ^ m *
                  (2 ^ m * (5 * (3 * n + 19))) ∧
              ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand
                  (circuitValueLanguage n) δ γ,
                V.RobustSoundnessProb (spielmanRobustFactorLowerBound * ((1 - γ) * δ)) γ ∧
                  DecisionPresentedWithin (decisionBudget cIn) V ∧
                  LangInhabited (compositionInnerLang V) := by
  obtain ⟨c, cIn, B₀, hc, hcIn, hB₀, hchain⟩ :=
    exists_generalMainConstructFixedCarrierPresentedSized
  refine ⟨c, cIn, B₀, hc, hcIn, hB₀, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, hw, hproofLen,
    hrandcard, hC, V, hrobust, hpres, hinh⟩ := hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  have hCst : 0 < generalMainConstructFixedQueryConstant c m n γ δ :=
    Nat.pow_pos (lt_of_lt_of_le (by norm_num) (four_le_generalMainConstructQueryBase hm n γ δ))
  exact ⟨proofLen, _, Rand, randFintype, randNonempty,
    generalBaseTiledPackagedQueryCount_pos hw,
    two_pow_blockHeight_le_generalBaseTiledPackagedQueryCount hw, hproofLen, hrandcard,
    generalBaseTiledPackagedQueryCount_pow_lt_of_le (by omega) hCst hC, V, hrobust, hpres, hinh⟩

end

end
end PCP.BGHSV05
