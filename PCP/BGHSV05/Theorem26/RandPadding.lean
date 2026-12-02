import PCP.BGHSV04.Basic

/-!
# Padding a randomness carrier up to a power of two

`PCP.BGHSV05.RobustVerifierSpec.reindexRandOfCardEq` presents a verifier over the `Fin (2 ^ r)`
carrier the composition chain fixes, but only when `Fintype.card Rand = 2 ^ r`. **For the Main
Construct that hypothesis is false**, not merely unproved: tracing the witness supplied by
`PCP.BGHSV04.exists_generalMainConstructFixed` back through
`exists_generalMainConstructFixedCarrier` → `goldreichPoweredWalkHitterRepeat_of_parameters_le`
→ `goldreichPoweredWalkHitter_of_walkLength` shows the carrier is
`PCP.Repetition.PoweredSample (Fin N₀) D r t = Fin N₀ × (Fin (t-1) → Fin (D ^ r))`, whose
cardinality is `N₀ · (D^r)^{t-1}` with `D = 2·(2503^4)^6` coming from the hard-wired base field
`ZMod 2503` of `exists_signedSpectralWitness`. That is divisible by `2503`, an odd prime. The
pre-repetition carrier `N₀` is already not a power of two either: `zeroPropagationRandom`
contributes the factor `d · l · 2` with `l = 5·m·blockHeight m n`.

So an exact relabelling is not available, and the alternative is **padding**: present the verifier
over `Fin M` with `M ≥ card Rand` by sending a random `i` to the `(i mod N)`-th element of `Rand`.
That map is not a bijection, so it does not push the uniform measure forward exactly (the objection
recorded at `reindexRandOfCardEq` and at `exists_card_pow_two_of_addSubgroup_charTwo`). What it
*does* do is push it forward with a bounded density: every fiber has at most `M/N + 1` elements, so
every event's probability grows by a factor of at most `1 + N/M`. Taking `M` a sufficiently large
power of two makes that factor `1 + η` for any prescribed `η > 0`, at a cost of `log₂(1/η)` extra
random bits — which is exactly the trade the composition chain can afford, since it builds its
ingredient at soundness error `γ/2` and pads to `γ`.

## Main results

* `padMap` — the balanced map `Fin M → Rand`, `i ↦ enum⁻¹(i mod N)`.
* `card_filter_padMap_le` — every fiber has at most `M / N + 1` elements.
* `card_filter_comp_padMap_le` — hence every event's preimage has at most `|E|·(M/N + 1)` elements.
* `eventProb_padMap_le` — hence every event's probability grows by at most the factor `1 + N/M`.
* `padRandPCPPVerifier` — the padded verifier, with its robust soundness
  `padRandPCPPVerifier_robustSoundnessProb`.
* `padRandExponent` and `exists_pow_two_ge_div_le` — the padding exponent
  `⌈log₂ |Rand|⌉ + ⌈log₂(1/η)⌉` and the proof that it suffices.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Finset

variable (Rand : Type) [Fintype Rand] [Nonempty Rand]

/-- The balanced padding map `Fin M → Rand`: send `i` to the `(i mod N)`-th element of `Rand`,
where `N = Fintype.card Rand`. It is surjective as soon as `N ≤ M`, and its fibers differ in size
by at most one. -/
def padMap (M : ℕ) : Fin M → Rand :=
  fun i => (Fintype.equivFin Rand).symm
    ⟨(i : ℕ) % Fintype.card Rand, Nat.mod_lt _ Fintype.card_pos⟩

/-- `padMap` sends `i` to `a` exactly when `i mod N` is `a`'s index. -/
theorem padMap_eq_iff {M : ℕ} (i : Fin M) (a : Rand) :
    padMap Rand M i = a ↔ (i : ℕ) % Fintype.card Rand = (Fintype.equivFin Rand a : ℕ) := by
  constructor
  · intro h
    have := congrArg (Fintype.equivFin Rand) h
    rw [padMap, Equiv.apply_symm_apply] at this
    exact congrArg Fin.val this
  · intro h
    rw [padMap]
    refine (Equiv.symm_apply_eq _).2 ?_
    exact (Fin.ext h.symm).symm

/-- **Every fiber of `padMap` has at most `M / N + 1` elements.**

The map `i ↦ i / N` is injective on a fiber, because `i` is recovered from `i / N` and the fiber's
common residue by `Nat.div_add_mod`, and it lands in `range (M / N + 1)`. -/
theorem card_filter_padMap_le [DecidableEq Rand] (M : ℕ) (a : Rand) :
    (univ.filter fun i : Fin M => padMap Rand M i = a).card
      ≤ M / Fintype.card Rand + 1 := by
  classical
  set N := Fintype.card Rand with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hmaps : ∀ i ∈ univ.filter fun i : Fin M => padMap Rand M i = a,
      (i : ℕ) / N ∈ range (M / N + 1) := by
    intro i _
    refine mem_range.2 (Nat.lt_succ_of_le ?_)
    exact Nat.div_le_div_right (le_of_lt i.isLt)
  have hinj : ∀ i ∈ univ.filter fun i : Fin M => padMap Rand M i = a,
      ∀ j ∈ univ.filter fun i : Fin M => padMap Rand M i = a,
      (i : ℕ) / N = (j : ℕ) / N → i = j := by
    intro i hi j hj hdiv
    have hi' := (padMap_eq_iff Rand i a).1 (mem_filter.mp hi).2
    have hj' := (padMap_eq_iff Rand j a).1 (mem_filter.mp hj).2
    have hmod : (i : ℕ) % N = (j : ℕ) % N := by rw [hi', hj']
    refine Fin.ext ?_
    calc (i : ℕ) = N * ((i : ℕ) / N) + (i : ℕ) % N := (Nat.div_add_mod _ _).symm
      _ = N * ((j : ℕ) / N) + (j : ℕ) % N := by rw [hdiv, hmod]
      _ = (j : ℕ) := Nat.div_add_mod _ _
  have := card_le_card_of_injOn (fun i : Fin M => (i : ℕ) / N) hmaps hinj
  simpa using this

/-- **Every event's preimage under `padMap` has at most `|E|·(M/N + 1)` elements.** -/
theorem card_filter_comp_padMap_le [DecidableEq Rand] (M : ℕ) (E : Rand → Prop)
    [DecidablePred E] :
    (univ.filter fun i : Fin M => E (padMap Rand M i)).card
      ≤ (univ.filter E).card * (M / Fintype.card Rand + 1) := by
  classical
  set N := Fintype.card Rand with hN
  set s : Finset (Fin M) := univ.filter fun i : Fin M => E (padMap Rand M i) with hs
  set t : Finset Rand := univ.filter E with ht
  have hmaps : ∀ i ∈ s, padMap Rand M i ∈ t := by
    intro i hi
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.mp hi).2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine (sum_le_card_nsmul t _ (M / N + 1) ?_).trans ?_
  · intro a _
    have hsub : (s.filter fun i : Fin M => padMap Rand M i = a) ⊆
        (univ.filter fun i : Fin M => padMap Rand M i = a) := by
      intro i hi
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.mp hi).2⟩
    exact (card_le_card hsub).trans (card_filter_padMap_le Rand M a)
  · simp [smul_eq_mul]

/-- **Padding multiplies every event's probability by at most `1 + N/M`.**

This bounds the cost of presenting a verifier over a randomness carrier that is not a
relabelling of its own: the pushforward of the uniform measure on `Fin M` is not uniform on `Rand`,
but its density is bounded by `(M/N + 1)·N/M ≤ 1 + N/M`. -/
theorem eventProb_padMap_le {M : ℕ} (hM : 0 < M) (E : Rand → Prop) :
    Probability.eventProb (fun i : Fin M => E (padMap Rand M i))
      ≤ (1 + (Fintype.card Rand : ℝ) / (M : ℝ)) * Probability.eventProb E := by
  classical
  set N := Fintype.card Rand with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlhs : Probability.eventProb (fun i : Fin M => E (padMap Rand M i))
      = ((univ.filter fun i : Fin M => E (padMap Rand M i)).card : ℝ) / (M : ℝ) := by
    simp [Probability.eventProb, Probability.avg]
  have hrhs : Probability.eventProb E = ((univ.filter E).card : ℝ) / (N : ℝ) := by
    simp [Probability.eventProb, Probability.avg, hN]
  rw [hlhs, hrhs]
  have hcount : ((univ.filter fun i : Fin M => E (padMap Rand M i)).card : ℝ)
      ≤ ((univ.filter E).card : ℝ) * ((M / N : ℕ) + 1 : ℝ) := by
    exact_mod_cast card_filter_comp_padMap_le Rand M E
  have hdiv : ((M / N : ℕ) : ℝ) * (N : ℝ) ≤ (M : ℝ) := by
    have : (M / N) * N ≤ M := Nat.div_mul_le_self M N
    exact_mod_cast this
  have hcard0 : (0 : ℝ) ≤ ((univ.filter E).card : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hMR]
  have hkey : ((univ.filter E).card : ℝ) * ((M / N : ℕ) + 1 : ℝ) ≤
      (1 + (N : ℝ) / (M : ℝ)) * (((univ.filter E).card : ℝ) / (N : ℝ)) * (M : ℝ) := by
    have hrw : (1 + (N : ℝ) / (M : ℝ)) * (((univ.filter E).card : ℝ) / (N : ℝ)) * (M : ℝ)
        = ((univ.filter E).card : ℝ) * ((M : ℝ) + (N : ℝ)) / (N : ℝ) := by
      field_simp
    rw [hrw, le_div_iff₀ hNR]
    nlinarith [mul_le_mul_of_nonneg_left hdiv hcard0]
  linarith

/-! ## The padded verifier -/

/-- **A PCPP verifier presented over the `Fin M` randomness carrier by padding.**

The verifier is unchanged; only its coin is. Completeness is untouched, since it holds for *every*
random string. Soundness pays the density factor of `padMap`: the soundness error rises from `s` to
`(1 + η)·s` for any `η` with `card Rand / M ≤ η`. -/
def padRandPCPPVerifier {X : Type} {K proofLen answerBits queryCount : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (M : ℕ) (hM : 0 < M) (η : ℝ) (hη : (Fintype.card Rand : ℝ) / (M : ℝ) ≤ η) :
    PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount (Fin M) L δ ((1 + η) * s) where
  toQueryVerifier :=
    { query := fun x R' => V.toQueryVerifier.query x (padMap Rand M R')
      acceptLocal := fun x R' => V.toQueryVerifier.acceptLocal x (padMap Rand M R')
      validProof := V.toQueryVerifier.validProof }
  completeness := by
    intro x y hxy
    obtain ⟨π, hπ⟩ := V.completeness x y hxy
    exact ⟨π, fun R' => hπ (padMap Rand M R')⟩
  soundness := by
    intro x y hfar π
    have hbase : Probability.eventProb (fun R : Rand =>
        V.toQueryVerifier.accepts x (PCP.BGHSV04.combineProof y π) R) ≤ s := V.soundness x y hfar π
    have hpad := eventProb_padMap_le Rand hM
      (fun R => V.toQueryVerifier.accepts x (PCP.BGHSV04.combineProof y π) R)
    have hnn := Probability.eventProb_nonneg
      (fun R : Rand => V.toQueryVerifier.accepts x (PCP.BGHSV04.combineProof y π) R)
    have hratio : (0 : ℝ) ≤ (Fintype.card Rand : ℝ) / (M : ℝ) := by positivity
    show Probability.eventProb
      (fun R' : Fin M => V.toQueryVerifier.accepts x (PCP.BGHSV04.combineProof y π)
        (padMap Rand M R')) ≤ (1 + η) * s
    nlinarith [hpad, hbase, hnn, hratio, hη]

/-- Padding does not change the local distance to acceptance at a given (padded) random string. -/
@[simp] theorem padRandPCPPVerifier_localDistToAccept {X : Type}
    {K proofLen answerBits queryCount : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (M : ℕ) (hM : 0 < M) (η : ℝ) (hη : (Fintype.card Rand : ℝ) / (M : ℝ) ≤ η)
    (x : X) (proof : PCP.BGHSV04.ImplicitInput (K + proofLen) answerBits) (R' : Fin M) :
    (padRandPCPPVerifier Rand V M hM η hη).localDistToAccept x proof R'
      = V.localDistToAccept x proof (padMap Rand M R') := rfl

/-- **The padded verifier is robustly sound**, at the same robustness parameter and the raised
soundness error. -/
theorem padRandPCPPVerifier_robustSoundnessProb {X : Type}
    {K proofLen answerBits queryCount : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s ρ : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (M : ℕ) (hM : 0 < M) (η : ℝ) (hη : (Fintype.card Rand : ℝ) / (M : ℝ) ≤ η)
    (hrob : V.RobustSoundnessProb ρ s) :
    (padRandPCPPVerifier Rand V M hM η hη).RobustSoundnessProb ρ ((1 + η) * s) := by
  intro x y hfar π
  have hbase := hrob x y hfar π
  have hpad := eventProb_padMap_le Rand hM
    (fun R => V.localDistToAccept x (PCP.BGHSV04.combineProof y π) R ≤ ρ)
  have hnn := Probability.eventProb_nonneg
    (fun R : Rand => V.localDistToAccept x (PCP.BGHSV04.combineProof y π) R ≤ ρ)
  have hratio : (0 : ℝ) ≤ (Fintype.card Rand : ℝ) / (M : ℝ) := by positivity
  show Probability.eventProb
    (fun R' : Fin M =>
      V.localDistToAccept x (PCP.BGHSV04.combineProof y π) (padMap Rand M R') ≤ ρ) ≤ (1 + η) * s
  nlinarith [hpad, hbase, hnn, hratio, hη]

omit [Nonempty Rand] in
/-- **A power of two above `card Rand / η` exists.** This is the randomness the padding costs:
`log₂(card Rand) + log₂(1/η)` bits. -/
theorem exists_pow_two_ge_div (η : ℝ) (hη : 0 < η) :
    ∃ r : ℕ, (Fintype.card Rand : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤ η := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt ((Fintype.card Rand : ℝ) / η) (by norm_num : (1:ℝ) < 2)
  refine ⟨r, ?_⟩
  have hpow : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
  have hcast : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by push_cast; ring
  rw [div_le_iff₀ hpow, hcast]
  rw [div_lt_iff₀ hη] at hr
  linarith

/-! ## The numeric size of the padding exponent

`exists_pow_two_ge_div` gets its exponent from `pow_unbounded_of_one_lt`, which attaches **no**
numeric bound; nothing downstream of it can therefore bound the randomness the padded verifier
uses, and the randomness clause of BGHSV04a Theorem 2.6 is a bound on exactly that. The exponent
the padding actually needs is the displayed one, `⌈log₂ |Rand|⌉ + ⌈log₂(1/η)⌉`, and the two
theorems below name it and prove it works.

The bound is necessarily in terms of `Fintype.card Rand`: the carrier of the general Main Construct
is **not** of power-of-two cardinality (module docstring above), so there is no exponent to bound
instead. -/

/-- **The randomness the padding costs**: `⌈log₂ N⌉ + ⌈log₂ ⌈1/η⌉⌉` bits, for a carrier of `N`
random strings padded at density slack `η`. -/
def padRandExponent (N : ℕ) (η : ℝ) : ℕ := Nat.clog 2 N + Nat.clog 2 ⌈1 / η⌉₊

/-- `padRandExponent` is monotone in the carrier size. -/
theorem padRandExponent_mono {N N' : ℕ} (h : N ≤ N') (η : ℝ) :
    padRandExponent N η ≤ padRandExponent N' η :=
  Nat.add_le_add_right (Nat.clog_mono_right 2 h) _

/-- **`N · ⌈1/η⌉ ≤ 2 ^ padRandExponent N η`** — the arithmetic heart of the exponent bound. -/
theorem mul_ceil_le_two_pow_padRandExponent (N : ℕ) (η : ℝ) :
    N * ⌈1 / η⌉₊ ≤ 2 ^ padRandExponent N η := by
  rw [padRandExponent, pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) N) (Nat.le_pow_clog (by norm_num) _)

omit [Nonempty Rand] in
/-- **The displayed padding exponent works.** At `r = ⌈log₂ |Rand|⌉ + ⌈log₂(1/η)⌉` the padded
uniform measure has density at most `1 + η`, which is what `padRandPCPPVerifier` charges. -/
theorem card_div_two_pow_padRandExponent_le (η : ℝ) (hη : 0 < η) :
    (Fintype.card Rand : ℝ) /
        ((2 ^ padRandExponent (Fintype.card Rand) η : ℕ) : ℝ) ≤ η := by
  set N := Fintype.card Rand with hN
  have harith : (N : ℝ) * (⌈1 / η⌉₊ : ℝ) ≤ ((2 ^ padRandExponent N η : ℕ) : ℝ) := by
    exact_mod_cast mul_ceil_le_two_pow_padRandExponent N η
  have hceil : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hkey : (N : ℝ) * (1 / η) ≤ ((2 ^ padRandExponent N η : ℕ) : ℝ) :=
    le_trans (by nlinarith) harith
  have hpow : (0 : ℝ) < ((2 ^ padRandExponent N η : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpow]
  have : (N : ℝ) ≤ η * ((2 ^ padRandExponent N η : ℕ) : ℝ) := by
    have hcancel : η * ((N : ℝ) * (1 / η)) = (N : ℝ) := by field_simp
    linarith [mul_le_mul_of_nonneg_left hkey hη.le]
  linarith

omit [Nonempty Rand] in
/-- The padded carrier is at least as large as the one it presents. This is the *lower* half of the
exponent's accounting, and it is what the chain's proof-length invariant needs: after padding, the
number of oracle positions the verifier can address, `2 ^ r · queryCount`, is at least the number it
could address before, `|Rand| · queryCount`. -/
theorem card_le_two_pow_padRandExponent (η : ℝ) :
    Fintype.card Rand ≤ 2 ^ padRandExponent (Fintype.card Rand) η := by
  have h1 : Fintype.card Rand ≤ 2 ^ Nat.clog 2 (Fintype.card Rand) :=
    Nat.le_pow_clog (by norm_num) _
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

omit [Nonempty Rand] in
/-- **`exists_pow_two_ge_div` with the exponent bounded.** The padding exponent may be taken to
be at most `⌈log₂ |Rand|⌉ + ⌈log₂(1/η)⌉`, and (second clause) such that `2 ^ r` still dominates the
carrier it pads. -/
theorem exists_pow_two_ge_div_le (η : ℝ) (hη : 0 < η) :
    ∃ r : ℕ, r ≤ padRandExponent (Fintype.card Rand) η ∧ Fintype.card Rand ≤ 2 ^ r ∧
      (Fintype.card Rand : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤ η :=
  ⟨padRandExponent (Fintype.card Rand) η, le_rfl, card_le_two_pow_padRandExponent Rand η,
    card_div_two_pow_padRandExponent_le Rand η hη⟩

/-! ## Padding further than necessary is free

The density condition `|Rand| / 2 ^ r ≤ η` is *monotone* in `r`: a larger carrier only dilutes the
push-forward further. So the padding exponent may be raised above the minimum at no cost in
soundness, and the only price is the randomness itself.

That is what makes BGHSV04a Stage I's proof-length invariant `K + ℓ ≤ 2^r · d` automatic for a
verifier built from the Main Construct: rather than bounding the proof length the construction
happens to produce, pad the randomness up to `⌈log₂(K + ℓ)⌉` — the number of bits a verifier needs
merely to *address* its own oracle — and the invariant holds by construction. No truncation of the
proof, and no proof-length clause of Theorem 3.1, is needed. -/

omit [Nonempty Rand] in
/-- **The padding density condition is monotone in the exponent.** -/
theorem card_div_two_pow_le_of_padRandExponent_le (η : ℝ) (hη : 0 < η) {r : ℕ}
    (hr : padRandExponent (Fintype.card Rand) η ≤ r) :
    (Fintype.card Rand : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤ η := by
  refine le_trans ?_ (card_div_two_pow_padRandExponent_le Rand η hη)
  have hle : ((2 ^ padRandExponent (Fintype.card Rand) η : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hr
  have hpos : (0 : ℝ) < ((2 ^ padRandExponent (Fintype.card Rand) η : ℕ) : ℝ) := by positivity
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle

omit [Nonempty Rand] in
/-- **The padding exponent with a prescribed floor `e`.**

Raising the exponent to at least `e` keeps the density condition, so the padded carrier can be made
to have at least `2 ^ e` elements while the soundness price stays `1 + η`. The chain uses
`e = ⌈log₂(K + ℓ)⌉`, which is what buys `K + ℓ ≤ 2 ^ r`. -/
theorem exists_pow_two_ge_div_le_floor (η : ℝ) (hη : 0 < η) (e : ℕ) :
    ∃ r : ℕ, r ≤ max (padRandExponent (Fintype.card Rand) η) e ∧ e ≤ r ∧
      Fintype.card Rand ≤ 2 ^ r ∧
      (Fintype.card Rand : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤ η := by
  refine ⟨max (padRandExponent (Fintype.card Rand) η) e, le_rfl, le_max_right _ _, ?_, ?_⟩
  · exact (card_le_two_pow_padRandExponent Rand η).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  · exact card_div_two_pow_le_of_padRandExponent_le Rand η hη (le_max_left _ _)

end

end
end PCP.BGHSV05
