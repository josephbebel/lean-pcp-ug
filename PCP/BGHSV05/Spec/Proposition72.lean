import PCP.BGHSV05.Spec.Operational
import PCP.BGHSV05.Spec.BinaryECC

/-!
# The repeated-input reduction of Proposition 7.2

In the proof of Proposition 7.2 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*, the universal-machine reduction puts `t` copies of the
implicit input in the machine's implicit word and appends the nondeterministic choice string.
This file defines the fixed-parameter machines `M₀`, `M₁`, `M₂` of that proof, proves the distance
calculation of the paper (`relativeDistance_repeatedInputWithChoices_le`), transports completeness
and robust soundness through the reduction for operational verifier specifications, and gives the
same reduction for PCPP verifiers (`repeatedInputPCPPVerifier_of_complete`).
-/

namespace PCP.BGHSV05
section

open scoped BigOperators

noncomputable section

/-! ### The repeated-input soundness step in Proposition 7.2

The repeated input contributes `t` times the original Hamming distance, while the appended choice
string contributes no negative distance. -/

/-- The word `y` of length `K` repeated `t` times. -/
def repeatedInputWord {Alphabet : Type*} (t K : ℕ) (y : Fin K → Alphabet) :
    Fin (t * K) → Alphabet :=
  fun i => y (finProdFinEquiv.symm i).2

/-- The input of `M₂`: `t` copies of `y` followed by the choice string `z`. -/
def repeatedInputWithChoices {Alphabet : Type*} (t K N : ℕ)
    (y : Fin K → Alphabet) (z : Fin N → Alphabet) :
    Fin (t * K + N) → Alphabet :=
  Fin.append (repeatedInputWord t K y) z

/-! ### The fixed-parameter `M₀`, `M₁`, `M₂` semantic reduction -/

/-- A nondeterministic machine viewed as a predicate on an input word and a choice word. -/
def NondeterministicMachine (Alphabet : Type*) :=
  ∀ (_ : List Alphabet) (T K : ℕ),
    (Fin K → Alphabet) → (Fin T → Alphabet) → Prop

/-- The deterministic choice-tape machine `M₁` from the proof of Proposition 7.2. -/
def choiceMachineAccepts {Alphabet : Type*}
    (M₀ : NondeterministicMachine Alphabet) (x : List Alphabet) (T K : ℕ)
    (w : Fin (K + T) → Alphabet) : Prop :=
  M₀ x T K (fun i => w (Fin.castAdd T i)) (fun j => w (Fin.natAdd K j))

/-- The first repeated input block in the fixed-parameter machine `M₂`. -/
def repeatedInputBlock {Alphabet : Type*} (t K T : ℕ) (ht : 0 < t)
    (w : Fin (t * K + T) → Alphabet) : Fin K → Alphabet :=
  fun i => w (Fin.castAdd T (finProdFinEquiv (⟨⟨0, by omega⟩, i⟩)))

/-- The nondeterministic-choice suffix of the input to `M₂`. -/
def repeatedInputChoiceBlock {Alphabet : Type*} (t K T : ℕ)
    (w : Fin (t * K + T) → Alphabet) : Fin T → Alphabet :=
  fun i => w (Fin.natAdd (t * K) i)

/-- `M₂`'s local consistency check: every repeated input block equals the first one. -/
def repeatedInputConsistent {Alphabet : Type*} (t K T : ℕ) (ht : 0 < t)
    (w : Fin (t * K + T) → Alphabet) : Prop :=
  ∀ (a : Fin t) (i : Fin K),
    w (Fin.castAdd T (finProdFinEquiv (a, i))) =
      w (Fin.castAdd T (finProdFinEquiv (⟨⟨0, by omega⟩, i⟩)))

/-- The fixed-parameter machine `M₂`: repeated blocks must agree, then `M₁` runs on the
first block and the choice suffix. -/
def repeatedInputAccepts {Alphabet : Type*}
    (M₀ : NondeterministicMachine Alphabet) (x : List Alphabet) (T K t : ℕ)
    (ht : 0 < t) (w : Fin (t * K + T) → Alphabet) : Prop :=
  repeatedInputConsistent t K T ht w ∧
    choiceMachineAccepts M₀ x T K
      (Fin.append (repeatedInputBlock t K T ht w)
        (repeatedInputChoiceBlock t K T w))

theorem repeatedInputAccepts_repeatedWord_iff {Alphabet : Type*}
    (M₀ : NondeterministicMachine Alphabet) (x : List Alphabet) (T K t : ℕ)
    (ht : 0 < t) (y : Fin K → Alphabet) (z : Fin T → Alphabet) :
    repeatedInputAccepts M₀ x T K t ht (repeatedInputWithChoices t K T y z) ↔
      M₀ x T K y z := by
  simp [repeatedInputAccepts, repeatedInputConsistent, choiceMachineAccepts,
    repeatedInputBlock, repeatedInputChoiceBlock, repeatedInputWithChoices,
    repeatedInputWord]

/-- The fixed-parameter semantic machine used by the reduction at one invocation of the
universal verifier.  The equality witness is only a finite-index cast; it does not add a
computational assumption. -/
def fixedRepeatedInputMachine {Alphabet : Type*}
    (M₀ : NondeterministicMachine Alphabet) (x₀ : List Alphabet)
    (T_U T₀ K₀ t : ℕ) (ht : 0 < t) : MachineSpecMachine Alphabet :=
  fun x T K w =>
    x = x₀ ∧ T = T_U ∧
      ∃ hK : t * K₀ + T₀ = K,
        repeatedInputAccepts M₀ x₀ T₀ K₀ t ht (fun i => w (Fin.cast hK i))

theorem fixedRepeatedInputMachine_at_iff {Alphabet : Type*}
    (M₀ : NondeterministicMachine Alphabet) (x₀ : List Alphabet)
    (T_U T₀ K₀ t : ℕ) (ht : 0 < t) (w : Fin (t * K₀ + T₀) → Alphabet) :
    fixedRepeatedInputMachine M₀ x₀ T_U T₀ K₀ t ht x₀ T_U (t * K₀ + T₀) w ↔
      repeatedInputAccepts M₀ x₀ T₀ K₀ t ht w := by
  simp [fixedRepeatedInputMachine]

theorem repeatedInputLength_le_three_mul {xLength T K t : ℕ}
    (hxK : xLength + K ≤ T) (hrepeat : t * K ≤ T + K) :
    xLength + (t * K + T) ≤ 3 * T := by
  omega

/-- The repetition count `⌈T/K⌉` used in the Proposition 7.2 reduction. -/
def repeatedInputCount (T K : ℕ) : ℕ := T ⌈/⌉ K

theorem repeatedInputCount_mul_bounds {T K : ℕ} (hK : 0 < K) :
    T ≤ repeatedInputCount T K * K ∧
      repeatedInputCount T K * K < T + K := by
  have hlow : T ≤ K * repeatedInputCount T K := by
    simpa [repeatedInputCount, Nat.smul_one_eq_cast] using
      (le_smul_ceilDiv (α := ℕ) (β := ℕ) hK :
        T ≤ K • (repeatedInputCount T K))
  have hupp : repeatedInputCount T K * K ≤ T + K - 1 := by
    rw [repeatedInputCount, Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_mul_le_self (T + K - 1) K
  constructor
  · simpa [Nat.mul_comm] using hlow
  · omega

theorem repeatedInputCount_length_le_three_mul {xLength T K : ℕ}
    (hK : 0 < K) (hxK : xLength + K ≤ T) :
    xLength + (repeatedInputCount T K * K + T) ≤ 3 * T := by
  apply repeatedInputLength_le_three_mul hxK
  exact (repeatedInputCount_mul_bounds hK).2.le

/-- Completeness transport for Proposition 7.2: if `M₀ x₀ T₀ K₀ y z` holds and `V` is a complete
verifier for the repeated-input machine, then some proof `π` makes `M'` accept the query answers
of every run of `V` on `repeatedInputWithChoices t K₀ T₀ y z`. -/
theorem repeatedInput_completeness_transport
    {Alphabet : Type*} {M' : MachineSpecMachine Alphabet} {r ℓ : ℕ → ℕ}
    (M₀ : NondeterministicMachine Alphabet) (x₀ : List Alphabet)
    (T_U T₀ K₀ t : ℕ) (ht : 0 < t)
    (V : OperationalMachineVerifierSpecification Alphabet
      (fixedRepeatedInputMachine M₀ x₀ T_U T₀ K₀ t ht) M' r ℓ)
    (hcomplete : MachineVerifierSpecification.Complete V.toSemantic)
    (hT_U : T_U ≥ x₀.length + (t * K₀ + T₀))
    (y : Fin K₀ → Alphabet) (z : Fin T₀ → Alphabet)
    (hM₀ : M₀ x₀ T₀ K₀ y z) :
    ∃ π : Fin (ℓ T_U) → Alphabet, ∀ R,
      let out := V.run x₀ T_U (t * K₀ + T₀) hT_U R
      M' out.x' out.T' out.k
        (machineSpecQueryAnswers
          (Fin.append (repeatedInputWithChoices t K₀ T₀ y z) π) out.Q) := by
  let w := repeatedInputWithChoices t K₀ T₀ y z
  have hw : fixedRepeatedInputMachine M₀ x₀ T_U T₀ K₀ t ht
      x₀ T_U (t * K₀ + T₀) w := by
    rw [fixedRepeatedInputMachine_at_iff]
    exact (repeatedInputAccepts_repeatedWord_iff M₀ x₀ T₀ K₀ t ht y z).2 hM₀
  obtain ⟨π, hπ⟩ := hcomplete x₀ T_U (t * K₀ + T₀) hT_U w hw
  exact ⟨π, by simpa [w, machineSpecAppendOracle,
    OperationalMachineVerifierSpecification.toSemantic] using hπ⟩

theorem hammingDistance_repeatedInputWord {Alphabet : Type*} [Fintype Alphabet]
    [DecidableEq Alphabet] (t K : ℕ) (y y' : Fin K → Alphabet) :
    RobustLTC.hammingDistance (repeatedInputWord t K y)
        (repeatedInputWord t K y') =
      t * RobustLTC.hammingDistance y y' := by
  have hcard : RobustLTC.hammingDistance y y' =
      ∑ i : Fin K, if y i ≠ y' i then 1 else 0 := by
    unfold RobustLTC.hammingDistance
    rw [Finset.card_filter]
  have hrepeatCount :
      RobustLTC.hammingDistance (repeatedInputWord t K y)
          (repeatedInputWord t K y') =
        ∑ i : Fin (t * K),
          if y (finProdFinEquiv.symm i).2 ≠ y' (finProdFinEquiv.symm i).2 then 1 else 0 := by
    unfold RobustLTC.hammingDistance repeatedInputWord
    rw [Finset.card_filter]
  calc
    RobustLTC.hammingDistance (repeatedInputWord t K y)
        (repeatedInputWord t K y') =
        (∑ i : Fin (t * K),
          if y (finProdFinEquiv.symm i).2 ≠ y' (finProdFinEquiv.symm i).2 then 1 else 0) :=
      hrepeatCount
    _ = ∑ p : Fin t × Fin K, if y p.2 ≠ y' p.2 then 1 else 0 := by
      apply Fintype.sum_equiv finProdFinEquiv.symm
      intro i
      rfl
    _ = ∑ j : Fin t, ∑ k : Fin K, if y k ≠ y' k then 1 else 0 := by
      rw [Fintype.sum_prod_type]
    _ = t * (∑ k : Fin K, if y k ≠ y' k then 1 else 0) := by
      simp [Finset.sum_const, Finset.card_univ]
    _ = t * RobustLTC.hammingDistance y y' := by
      rw [hcard]

theorem hammingDistance_append_ge_left {Alphabet : Type*} [Fintype Alphabet]
    [DecidableEq Alphabet] (a a' : Fin K → Alphabet) (b b' : Fin N → Alphabet) :
    RobustLTC.hammingDistance a a' ≤
      RobustLTC.hammingDistance (Fin.append a b) (Fin.append a' b') := by
  unfold RobustLTC.hammingDistance
  apply Finset.card_le_card_of_injOn (Fin.castAdd N)
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hi⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [Fin.append_left] using hi
  · exact (Fin.castAdd_injective K N).injOn

/-- The distance calculation of Proposition 7.2: if two repeated inputs with choice strings are at
relative distance at most `δ` and the choice string is no longer than the repeated part
(`N ≤ t * K`), the original inputs are at relative distance at most `2δ`. -/
theorem relativeDistance_repeatedInputWithChoices_le {Alphabet : Type*} [Fintype Alphabet]
    [DecidableEq Alphabet] {t K N : ℕ} (ht : 0 < t) (hK : 0 < K) (hN : N ≤ t * K)
    (y y' : Fin K → Alphabet) (z z' : Fin N → Alphabet) (δ : ℝ)
    (hδ : RobustLTC.relativeDistance
      (repeatedInputWithChoices t K N y z)
        (repeatedInputWithChoices t K N y' z') ≤ δ)
    (hδ0 : 0 ≤ δ) :
    RobustLTC.relativeDistance y y' ≤ 2 * δ := by
  have hprod : 0 < t * K := Nat.mul_pos ht hK
  have hfull : 0 < t * K + N := by omega
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
  have hprodreal : (0 : ℝ) < t * K := by exact_mod_cast hprod
  have hham : t * RobustLTC.hammingDistance y y' ≤
      RobustLTC.hammingDistance
        (repeatedInputWithChoices t K N y z)
        (repeatedInputWithChoices t K N y' z') := by
    calc
      t * RobustLTC.hammingDistance y y' =
          RobustLTC.hammingDistance (repeatedInputWord t K y)
            (repeatedInputWord t K y') :=
        (hammingDistance_repeatedInputWord t K y y').symm
      _ ≤ RobustLTC.hammingDistance
          (Fin.append (repeatedInputWord t K y) z)
          (Fin.append (repeatedInputWord t K y') z') :=
        hammingDistance_append_ge_left _ _ _ _
  have hhamR : (t : ℝ) * RobustLTC.hammingDistance y y' ≤
      (RobustLTC.hammingDistance
        (repeatedInputWithChoices t K N y z)
        (repeatedInputWithChoices t K N y' z') : ℝ) := by
    exact_mod_cast hham
  simp only [RobustLTC.relativeDistance, Fintype.card_fin] at hδ ⊢
  have hdist : (RobustLTC.hammingDistance y y' : ℝ) / (K : ℝ) ≤
      ((RobustLTC.hammingDistance
        (repeatedInputWithChoices t K N y z)
        (repeatedInputWithChoices t K N y' z') : ℝ) /
        (t * K : ℝ)) := by
    apply (div_le_div_iff₀ hKreal (by exact_mod_cast hprod)).2
    calc
      (RobustLTC.hammingDistance y y' : ℝ) * (t * K : ℝ) =
          ((t : ℝ) * RobustLTC.hammingDistance y y') * (K : ℝ) := by ring
      _ ≤ (RobustLTC.hammingDistance
          (repeatedInputWithChoices t K N y z)
          (repeatedInputWithChoices t K N y' z') : ℝ) * (K : ℝ) := by
        exact mul_le_mul_of_nonneg_right hhamR (by positivity)
  have hratio : ((t * K + N : ℕ) : ℝ) / (t * K : ℝ) ≤ 2 := by
    rw [Nat.cast_add, Nat.cast_mul]
    apply (div_le_iff₀ (by exact_mod_cast hprod)).2
    nlinarith [show (N : ℝ) ≤ (t * K : ℝ) by exact_mod_cast hN]
  have hscale :
      (RobustLTC.hammingDistance
        (repeatedInputWithChoices t K N y z)
        (repeatedInputWithChoices t K N y' z') : ℝ) / (t * K : ℝ) =
        ((RobustLTC.hammingDistance
          (repeatedInputWithChoices t K N y z)
          (repeatedInputWithChoices t K N y' z') : ℝ) /
          ((t * K + N : ℕ) : ℝ)) *
          (((t * K + N : ℕ) : ℝ) / (t * K : ℝ)) := by
    field_simp
  calc
    (RobustLTC.hammingDistance y y' : ℝ) / (K : ℝ) ≤
        (RobustLTC.hammingDistance
          (repeatedInputWithChoices t K N y z)
          (repeatedInputWithChoices t K N y' z') : ℝ) /
          (t * K : ℝ) := hdist
    _ = ((RobustLTC.hammingDistance
          (repeatedInputWithChoices t K N y z)
          (repeatedInputWithChoices t K N y' z') : ℝ) /
          ((t * K + N : ℕ) : ℝ)) *
          (((t * K + N : ℕ) : ℝ) / (t * K : ℝ)) := hscale
    _ ≤ δ * 2 := by
      calc
        _ ≤ δ * (((t * K + N : ℕ) : ℝ) / (t * K : ℝ)) :=
          mul_le_mul_of_nonneg_right hδ (by positivity)
        _ ≤ δ * 2 := mul_le_mul_of_nonneg_left hratio hδ0
    _ = 2 * δ := by ring

theorem repeatedInput_eq_of_consistent {Alphabet : Type*}
    (t K T : ℕ) (ht : 0 < t) (w : Fin (t * K + T) → Alphabet)
    (hconsistent : repeatedInputConsistent t K T ht w) :
    w = repeatedInputWithChoices t K T
      (repeatedInputBlock t K T ht w) (repeatedInputChoiceBlock t K T w) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
      have h := hconsistent (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      rw [finProdFinEquiv.apply_symm_apply] at h
      simpa [repeatedInputWithChoices, repeatedInputBlock, repeatedInputWord] using h
  | right i =>
      simp [repeatedInputWithChoices, repeatedInputChoiceBlock]

/-- `y` is strictly more than `δ`-far from every implicit input that `M₀ x T K` accepts with some
choice string. The strict inequality matches the paper's definition of being `δ`-far; other
semantic predicates of this formalization use a non-strict lower bound. -/
def StrictlyFarFromNondeterministic {Alphabet : Type*} [DecidableEq Alphabet]
    (M₀ : NondeterministicMachine Alphabet) (x : List Alphabet)
    (T K : ℕ) (y : Fin K → Alphabet) (δ : ℝ) : Prop :=
  ∀ y' z', M₀ x T K y' z' → δ < RobustLTC.relativeDistance y y'

/-- If `y` is strictly `2δ`-far from the inputs accepted by `M₀`, then `y` repeated `t` times with
any choice string is `δ`-far from every word accepted by `M₂`. -/
theorem repeatedInput_isFar_of_isStrictlyFar {Alphabet : Type*}
    [Fintype Alphabet] [DecidableEq Alphabet]
    (M₀ : NondeterministicMachine Alphabet) (x : List Alphabet)
    (T K t : ℕ) (ht : 0 < t) (hK : 0 < K) (hTK : T ≤ t * K)
    (y : Fin K → Alphabet) (z : Fin T → Alphabet) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hfar : StrictlyFarFromNondeterministic M₀ x T K y (2 * δ)) :
    ∀ w', repeatedInputAccepts M₀ x T K t ht w' →
      δ ≤ RobustLTC.relativeDistance (repeatedInputWithChoices t K T y z) w' := by
  intro w' hw'
  by_contra hnot
  have hclose : RobustLTC.relativeDistance
      (repeatedInputWithChoices t K T y z) w' ≤ δ := by
    exact le_of_not_ge hnot
  have heq := repeatedInput_eq_of_consistent t K T ht w' hw'.1
  let y' := repeatedInputBlock t K T ht w'
  let z' := repeatedInputChoiceBlock t K T w'
  have hM0 : M₀ x T K y' z' := by
    simpa [choiceMachineAccepts, y', z'] using hw'.2
  have hfar' := hfar y' z' hM0
  rw [heq] at hclose
  have hclose' : RobustLTC.relativeDistance
      (repeatedInputWithChoices t K T y z)
      (repeatedInputWithChoices t K T y' z') ≤ δ := by
    simpa [y', z'] using hclose
  have hyclose := relativeDistance_repeatedInputWithChoices_le ht hK hTK
    y y' z z' δ hclose' hδ
  exact (not_lt_of_ge hyclose) (by simpa [mul_comm] using hfar')

/-- Robust-soundness transport for Proposition 7.2: if `y` is strictly `2δ(T_U)`-far from the
inputs accepted by `M₀`, then for every proof `π`, with probability at least `1 - s(T_U)` the
query answers of `V` on the repeated input are `ρ(T_U)`-far from those accepted by `M'`. -/
theorem repeatedInput_soundness_transport
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    {M' : MachineSpecMachine Alphabet} {r ℓ : ℕ → ℕ}
    (M₀ : NondeterministicMachine Alphabet) (x₀ : List Alphabet)
    (T_U T₀ K₀ t : ℕ) (ht : 0 < t) (hK₀ : 0 < K₀) (hT₀ : T₀ ≤ t * K₀)
    (V : OperationalMachineVerifierSpecification Alphabet
      (fixedRepeatedInputMachine M₀ x₀ T_U T₀ K₀ t ht) M' r ℓ)
    (δ s ρ : ℕ → ℝ)
    (hrobust : MachineVerifierSpecification.RobustSoundness V.toSemantic δ s ρ)
    (hT_U : T_U ≥ x₀.length + (t * K₀ + T₀))
    (y : Fin K₀ → Alphabet) (z : Fin T₀ → Alphabet)
    (hδ₀ : 0 ≤ δ T_U)
    (hfar : StrictlyFarFromNondeterministic M₀ x₀ T₀ K₀ y (2 * δ T_U))
    (π : Fin (ℓ T_U) → Alphabet) :
    1 - s T_U ≤ Probability.eventProb (fun R =>
      let out := V.run x₀ T_U (t * K₀ + T₀) hT_U R
      MachineVerifierSpecification.IsFarFromAcceptedAnswers M' out.x' out.T' out.k
        (machineSpecQueryAnswers
        (Fin.append (repeatedInputWithChoices t K₀ T₀ y z) π) out.Q) (ρ T_U)) := by
  let w := repeatedInputWithChoices t K₀ T₀ y z
  have hfarW : MachineVerifierSpecification.IsFarFromMachine
      (fixedRepeatedInputMachine M₀ x₀ T_U T₀ K₀ t ht)
      x₀ T_U (t * K₀ + T₀) w (δ T_U) := by
    intro w' hw'
    have hwRep := (fixedRepeatedInputMachine_at_iff M₀ x₀ T_U T₀ K₀ t ht w').1 hw'
    exact repeatedInput_isFar_of_isStrictlyFar M₀ x₀ T₀ K₀ t ht hK₀ hT₀
      y z (δ T_U) hδ₀ hfar w' hwRep
  have h := hrobust x₀ T_U (t * K₀ + T₀) hT_U w hfarW π
  simpa [w, machineSpecAppendOracle,
    OperationalMachineVerifierSpecification.toSemantic] using h

/-! ### Proposition 7.2 for PCPP verifiers

The transport results above apply to operational verifier specifications. Theorem 2.5 needs the
same repeated-input argument for a PCPP verifier that carries no operational running-time bound.
The construction `repeatedInputPCPPVerifier_of_complete` keeps the choice suffix in the proof and
maps each query of the verifier for the repeated input either to a coordinate of the original
input or to the proof. Its soundness proof uses the consistency conjunct of every accepted word of
the repeated-input language, rather than assuming that such words already have the repeated-input
shape. -/

open PCP.BGHSV04

/-- The coordinate of the original input that a coordinate of the `t`-fold repetition copies. -/
def repeatedInputTransportInputIndex {t K : ℕ} (i : Fin (t * K)) : Fin K :=
  (finProdFinEquiv.symm i).2

/-- Map a coordinate of the input `t`-fold repetition plus choice string to the original input
`Fin K` or to the choice part of the new proof `Fin (T + p)`. -/
def repeatedInputTransportInputMap {t K T p : ℕ} (i : Fin (t * K + T)) :
    Fin (K + (T + p)) :=
  Fin.addCases
    (fun j : Fin (t * K) =>
      Fin.castAdd (T + p) (repeatedInputTransportInputIndex j))
    (fun j : Fin T => Fin.natAdd K (Fin.castAdd p j)) i

/-- Map an oracle coordinate of the verifier for the repeated input (input `t * K + T`, proof `p`)
to an oracle coordinate of the new verifier (input `K`, proof `T + p`). -/
def repeatedInputTransportFullMap {t K T p : ℕ} (i : Fin ((t * K + T) + p)) :
    Fin (K + (T + p)) :=
  Fin.addCases
    (fun j : Fin (t * K + T) =>
      repeatedInputTransportInputMap (t := t) (K := K) (T := T) (p := p) j)
    (fun j : Fin p =>
      Fin.cast (by omega) (Fin.natAdd (K + T) j)) i

/-- The repeated input with choice string, over `Fin 2`. -/
def repeatedInputTransportInput {t K T : ℕ} (y : Fin K → Fin 2)
    (z : Fin T → Bool) : Fin (t * K + T) → Fin 2 :=
  fun i => eccBoolToFinTwo
    (repeatedInputWithChoices t K T
      (fun j => eccFinTwoToBool (y j)) z i)

/-- The new proof: the choice string `z` followed by the original proof `π`. -/
def repeatedInputTransportProof {T p : ℕ} (z : Fin T → Bool)
    (π : Fin p → Fin 2) : Fin (T + p) → Fin 2 :=
  Fin.append (fun i => eccBoolToFinTwo (z i)) π

/-- The language accepted by `M₂`, as a pair language over `Fin 2` with trivial explicit input. -/
def repeatedInputTransportCompleteLanguage
    (M₀ : NondeterministicMachine Bool) (x : List Bool)
    (T K t : ℕ) (ht : 0 < t) : PCP.BGHSV04.PairLanguage Unit (t * K + T) 1 :=
  fun _ w => repeatedInputAccepts M₀ x T K t ht
    (fun i => eccFinTwoToBool (w i))

/-- The source language: implicit inputs `y` for which `M₀ x T K y z` holds for some choice
string `z`. -/
def repeatedInputTransportSourceLanguage
    (M₀ : NondeterministicMachine Bool) (x : List Bool)
    (T K : ℕ) : PCP.BGHSV04.PairLanguage Unit K 1 :=
  fun _ y => ∃ z : Fin T → Bool,
    M₀ x T K (fun i => eccFinTwoToBool (y i)) z

theorem repeatedInputTransportOracle_eq
    {t K T p : ℕ} (y : Fin K → Fin 2) (z : Fin T → Bool) (π : Fin p → Fin 2)
    (i : Fin ((t * K + T) + p)) :
    Fin.append y (repeatedInputTransportProof z π)
        (repeatedInputTransportFullMap (t := t) (K := K) (T := T) (p := p) i) =
      Fin.append (repeatedInputTransportInput y z) π i := by
  induction i using Fin.addCases with
  | left i =>
      induction i using Fin.addCases with
      | left i =>
          simp [repeatedInputTransportFullMap, repeatedInputTransportInputMap,
            repeatedInputTransportInputIndex, repeatedInputTransportProof,
            repeatedInputTransportInput, repeatedInputWithChoices, repeatedInputWord]
      | right i =>
          simp [repeatedInputTransportFullMap, repeatedInputTransportInputMap,
            repeatedInputTransportInputIndex, repeatedInputTransportProof,
            repeatedInputTransportInput, repeatedInputWithChoices]
  | right i =>
      simp only [repeatedInputTransportFullMap, Fin.addCases_right]
      have hcast :
          Fin.cast (by omega) (Fin.natAdd (K + T) i) =
            Fin.natAdd K (Fin.natAdd T i) := by
        apply Fin.ext
        simp
        omega
      rw [hcast]
      simp [repeatedInputTransportProof]

theorem repeatedInputTransportDistance_eq
    {t K T : ℕ} (y : Fin K → Fin 2) (z : Fin T → Bool)
    (w : Fin (t * K + T) → Fin 2) :
    RobustLTC.relativeDistance (repeatedInputTransportInput y z) w =
      RobustLTC.relativeDistance
        (repeatedInputWithChoices t K T
          (fun j => eccFinTwoToBool (y j)) z)
        (fun i => eccFinTwoToBool (w i)) := by
  have h := eccRelativeDistance_eq
    (repeatedInputTransportInput y z)
    (fun i => eccFinTwoToBool (w i))
  have h' :
      RobustLTC.relativeDistance
          (fun i => eccFinTwoToBool (repeatedInputTransportInput y z i))
          (fun i => eccFinTwoToBool (w i)) =
        RobustLTC.relativeDistance (repeatedInputTransportInput y z) w := by
    simpa using h
  rw [← h']
  congr 1
  funext i
  simp [repeatedInputTransportInput]

/-- Proposition 7.2 for PCPP verifiers: from a PCPP verifier for the repeated-input language
`Lcomplete` with proximity `δ` and soundness `s`, build a PCPP verifier for the source language
`Lsource` on the original input of length `K`, with the choice string moved into the proof,
proximity `2δ` and the same soundness and query count. Requires `T ≤ t * K`. -/
noncomputable def repeatedInputPCPPVerifier_of_complete
    {Rand : Type*} [Fintype Rand] {p q : ℕ} {δ s : ℝ}
    (M₀ : NondeterministicMachine Bool) (x : List Bool)
    (T K t : ℕ) (ht : 0 < t) (hK : 0 < K) (hTle : T ≤ t * K)
    {Lsource : PCP.BGHSV04.PairLanguage Unit K 1}
    {Lcomplete : PCP.BGHSV04.PairLanguage Unit (t * K + T) 1}
    (hSource : ∀ y : Fin K → Fin 2,
      Lsource () y ↔ ∃ z : Fin T → Bool,
        M₀ x T K (fun i => eccFinTwoToBool (y i)) z)
    (hComplete : ∀ w : Fin (t * K + T) → Fin 2,
      Lcomplete () w ↔ repeatedInputAccepts M₀ x T K t ht
        (fun i => eccFinTwoToBool (w i)))
    (V : PCP.BGHSV04.PCPPVerifier Unit (t * K + T) p 1 q Rand Lcomplete δ s) :
    PCP.BGHSV04.PCPPVerifier Unit K (T + p) 1 q Rand
      Lsource (2 * δ) s := by
  let Vq : PCP.QueryPCPVerifier Unit (K + (T + p)) 1 q Rand :=
    { query := fun _ R i =>
        repeatedInputTransportFullMap (t := t) (K := K) (T := T) (p := p)
          (V.toQueryVerifier.query () R i)
      acceptLocal := fun _ R answers => V.toQueryVerifier.acceptLocal () R answers
      validProof := fun _ _ => True }
  have hlocal :
      ∀ (y : Fin K → Fin 2) (z : Fin T → Bool) (π : Fin p → Fin 2) (R : Rand),
        Vq.accepts () (PCP.BGHSV04.combineProof y (repeatedInputTransportProof z π)) R ↔
          V.toQueryVerifier.accepts ()
            (PCP.BGHSV04.combineProof (repeatedInputTransportInput y z) π) R := by
    intro y z π R
    change V.toQueryVerifier.acceptLocal () R
        (fun i => (Fin.append y (repeatedInputTransportProof z π))
          (repeatedInputTransportFullMap (t := t) (K := K) (T := T) (p := p)
            (V.toQueryVerifier.query () R i))) ↔
      V.toQueryVerifier.acceptLocal () R
        (fun i => (Fin.append (repeatedInputTransportInput y z) π)
          (V.toQueryVerifier.query () R i))
    have hanswers :
        (fun i => (Fin.append y (repeatedInputTransportProof z π))
          (repeatedInputTransportFullMap (t := t) (K := K) (T := T) (p := p)
            (V.toQueryVerifier.query () R i))) =
        (fun i => (Fin.append (repeatedInputTransportInput y z) π)
          (V.toQueryVerifier.query () R i)) := by
      funext i
      exact repeatedInputTransportOracle_eq y z π
        (V.toQueryVerifier.query () R i)
    rw [hanswers]
  refine { toQueryVerifier := Vq, completeness := ?_, soundness := ?_ }
  · intro _ y hy
    rcases (hSource y).mp hy with ⟨z, hz⟩
    have hcomplete :
        Lcomplete () (repeatedInputTransportInput y z) := by
      apply (hComplete (repeatedInputTransportInput y z)).mpr
      have hdecode :
          (fun i => eccFinTwoToBool (repeatedInputTransportInput y z i)) =
            repeatedInputWithChoices t K T
              (fun i => eccFinTwoToBool (y i)) z := by
        funext i
        simp [repeatedInputTransportInput]
      rw [hdecode]
      exact (repeatedInputAccepts_repeatedWord_iff M₀ x T K t ht
        (fun i => eccFinTwoToBool (y i)) z).2 hz
    obtain ⟨π, hπ⟩ := V.completeness ()
      (repeatedInputTransportInput y z) hcomplete
    refine ⟨repeatedInputTransportProof z π, ?_⟩
    intro R
    exact (hlocal y z π R).mpr (hπ R)
  · intro _ y hfar π
    let yFin : Fin K → Fin 2 := fun i => Fin.cast (by norm_num) (y i)
    let z : Fin T → Bool := fun i =>
      eccFinTwoToBool (Fin.cast (by norm_num) (π (Fin.castAdd p i)))
    let w := repeatedInputTransportInput (t := t) yFin z
    let π' : Fin p → Fin 2 := fun i =>
      Fin.cast (by norm_num) (π (Fin.natAdd T i))
    have hfarComplete :
        PCP.BGHSV04.IsFarFromLanguage
          Lcomplete () w δ := by
      intro w' hw'
      have hrep := (hComplete w').mp hw'
      let w'Fin : Fin (t * K + T) → Fin 2 := fun i =>
        Fin.cast (by norm_num) (w' i)
      let wBool : Fin (t * K + T) → Bool := fun i =>
        eccFinTwoToBool (w' i)
      let y' : Fin K → Bool := repeatedInputBlock t K T ht wBool
      let z' : Fin T → Bool := repeatedInputChoiceBlock t K T wBool
      have hM₀ : M₀ x T K y' z' := by
        simpa [choiceMachineAccepts, wBool, y', z'] using hrep.2
      let y'Fin : Fin K → Fin 2 := fun i => eccBoolToFinTwo (y' i)
      have hsource' : Lsource () y'Fin := by
        apply (hSource y'Fin).mpr
        refine ⟨z', ?_⟩
        simpa [y'Fin] using hM₀
      have hfar' := hfar y'Fin hsource'
      have hYeq : (fun i => Fin.cast (by norm_num) (y i)) = y := by
        funext i
        apply Fin.ext
        rfl
      have hfar'' := hfar'
      rw [← hYeq] at hfar''
      have hdistSource : (2 * δ : ℝ) ≤
          RobustLTC.relativeDistance
            (fun i => eccFinTwoToBool (yFin i)) y' := by
        rw [eccRelativeDistance_eq]
        simpa [yFin, y'Fin] using hfar''
      by_contra hnot
      have hclose : RobustLTC.relativeDistance w w' < δ := lt_of_not_ge hnot
      have hclose' :
          RobustLTC.relativeDistance
              (repeatedInputWithChoices t K T
                (fun i => eccFinTwoToBool (yFin i)) z)
              (fun i => eccFinTwoToBool (w'Fin i)) < δ := by
        rw [← repeatedInputTransportDistance_eq (t := t) yFin z w'Fin]
        exact hclose
      have hdecomp := repeatedInput_eq_of_consistent t K T ht wBool hrep.1
      have hclose'' :
          RobustLTC.relativeDistance
              (repeatedInputWithChoices t K T
                (fun i => eccFinTwoToBool (yFin i)) z)
              (repeatedInputWithChoices t K T y' z') < δ := by
        rw [← hdecomp]
        simpa [wBool, w'Fin] using hclose'
      have hnonneg :
          0 ≤ RobustLTC.relativeDistance
            (repeatedInputWithChoices t K T
              (fun i => eccFinTwoToBool (yFin i)) z)
            (repeatedInputWithChoices t K T y' z') :=
        PCP.RobustLTC.relativeDistance_nonneg _ _
      have horig := relativeDistance_repeatedInputWithChoices_le ht hK hTle
        (fun i => eccFinTwoToBool (yFin i)) y' z z'
        (RobustLTC.relativeDistance
          (repeatedInputWithChoices t K T
            (fun i => eccFinTwoToBool (yFin i)) z)
          (repeatedInputWithChoices t K T y' z'))
        le_rfl hnonneg
      linarith
    have hbound := V.soundness () w hfarComplete π'
    have houter :
        PCP.BGHSV04.combineProof y π =
          PCP.BGHSV04.combineProof yFin (repeatedInputTransportProof z π') := by
      funext i
      induction i using Fin.addCases with
      | left i => simp [PCP.BGHSV04.combineProof, yFin]
      | right i =>
          induction i using Fin.addCases with
          | left i => simp [PCP.BGHSV04.combineProof, repeatedInputTransportProof, z]
          | right i => simp [PCP.BGHSV04.combineProof, repeatedInputTransportProof, π']
    have hprob :
        Vq.acceptanceProb () (PCP.BGHSV04.combineProof y π) =
          V.toQueryVerifier.acceptanceProb () (PCP.BGHSV04.combineProof w π') := by
      unfold PCP.QueryPCPVerifier.acceptanceProb
      apply congrArg Probability.eventProb
      funext R
      have hlocal' := hlocal yFin z π' R
      simpa [houter, w] using hlocal'
    simpa [Vq, w, π'] using hprob ▸ hbound

end
end
end PCP.BGHSV05
