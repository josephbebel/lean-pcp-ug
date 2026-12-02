import PCP.RobustLTC.Basic
import PCP.BGHSV04.Basic

/-!
# Proof-side repetition: multiplying a robust verifier's query count at a cost of `2` in robustness

The query count of a robust PCP of proximity can be multiplied by `k`: replace every proof position
by a block of `k` copies and have the verifier read the whole block, accepting only when the block
is constant and the original predicate holds on the block value.  This file defines that
transformation (`repPCPPVerifier`) and proves that it preserves completeness and soundness and
halves the robustness (`repPCPPVerifier_robustSoundnessProb`).  The underlying fact is that the
relative distance to the lifted accepting set is at least half the relative distance to the
original one (`distanceToCode_repCode_le`).

Motivation.  In the proof of Theorem 2.6 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short
PCPs Verifiable in Polylogarithmic Time*, the randomness accounting of the composition fails
without a hypothesis on the query count `q₀` of the level-`0` verifier (module
`PCP.BGHSV05.Theorem26.Endpoint`), and the argument formalized there pads that query count from
`q₀` to `q₀^f`.  Robust soundness is a statement about
the fraction of the local view that must change, so the naive padding (read extra positions and
ignore them) divides the robustness parameter by `q₀^{f-1}`, which is too much for the
`O(log₂log₂T)` allowance of that proof (`PCP.BGHSV05.le_terminalQueryCount`).
Repetition costs a factor `2` instead.

Repetition of the statement (`PCP.BGHSV05.exists_repetition_budgetVerifier`, which preserves
distances because `PCP.BGHSV05.dvd_decisionBudget` makes the target length a multiple of the word
length) leaves the query count fixed.  Repetition of the proof multiplies it, and it is stated here
for an arbitrary accepting set, so it applies to any robust PCPP verifier.

## The constant is `2`, and it does not depend on the alphabet

One might expect plurality decoding over an alphabet of size `|α|` to cost `|α|`, since a block's
plurality symbol need only occur `k/|α|` times.  It does not: if the block's plurality is `σ` and an
accepting word asks for `a ≠ σ` there, then the counts satisfy `c(a) ≤ c(σ)` (plurality) and
`c(a) + c(σ) ≤ k` (the two symbols are distinct), so `2·c(a) ≤ k`, and the block is at Hamming
distance `k - c(a) ≥ k/2` from the constant block `a^k`, for any alphabet.  This is
`blockCount_two_mul_le`.
-/

namespace PCP.BGHSV04
section
namespace ProofRepetition

open PCP.RobustLTC
open scoped BigOperators

noncomputable section

variable {J α : Type*} [Fintype J] [Fintype α] [DecidableEq J] [DecidableEq α]

/-- How many cells of a block carry the symbol `τ`. -/
def blockCount {k : ℕ} (w : Fin k → α) (τ : α) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter fun i => w i = τ).card

/-- `σ` is a plurality symbol of the block `w`: no symbol occurs more often. -/
def IsPlurality {k : ℕ} (w : Fin k → α) (σ : α) : Prop :=
  ∀ τ : α, blockCount w τ ≤ blockCount w σ

omit [Fintype α] in
/-- The counts of two *distinct* symbols in a block sum to at most the block length. -/
theorem blockCount_add_le {k : ℕ} (w : Fin k → α) {a σ : α} (hne : a ≠ σ) :
    blockCount w a + blockCount w σ ≤ k := by
  classical
  have hdisj : Disjoint ((Finset.univ : Finset (Fin k)).filter fun i => w i = a)
      ((Finset.univ : Finset (Fin k)).filter fun i => w i = σ) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hia hiσ
    rw [Finset.mem_filter] at hia hiσ
    exact hne (hia.2.symm.trans hiσ.2)
  have hcard := Finset.card_union_of_disjoint hdisj
  have hle : (((Finset.univ : Finset (Fin k)).filter fun i => w i = a) ∪
      ((Finset.univ : Finset (Fin k)).filter fun i => w i = σ)).card ≤ k := by
    have h := Finset.card_le_card
      (Finset.subset_univ (((Finset.univ : Finset (Fin k)).filter fun i => w i = a) ∪
        ((Finset.univ : Finset (Fin k)).filter fun i => w i = σ)))
    simpa using h
  rw [blockCount, blockCount]
  omega

omit [Fintype α] in
/-- A symbol other than the plurality occurs in at most half the block: `c(a) ≤ c(σ)` because `σ`
is a plurality, and `c(a) + c(σ) ≤ k` because `a ≠ σ`, so `2·c(a) ≤ c(a) + c(σ) ≤ k`.  There is no
hypothesis on the alphabet. -/
theorem blockCount_two_mul_le {k : ℕ} {w : Fin k → α} {a σ : α}
    (hplur : IsPlurality w σ) (hne : a ≠ σ) : 2 * blockCount w a ≤ k := by
  have h1 : blockCount w a ≤ blockCount w σ := hplur a
  have h2 := blockCount_add_le w hne
  omega

omit [Fintype α] in
/-- The block's Hamming distance to the constant block `a^k` is `k - c(a)`. -/
theorem blockCount_add_dist {k : ℕ} (w : Fin k → α) (a : α) :
    blockCount w a + ((Finset.univ : Finset (Fin k)).filter fun i => w i ≠ a).card = k := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (p := fun i => w i = a)
  rw [blockCount]
  simpa using h

omit [Fintype α] in
/-- **The block estimate.**  If `σ` is a plurality of the block `w` and `a ≠ σ`, then `w` differs
from the constant block `a^k` in at least `k/2` positions. -/
theorem le_two_mul_blockDist {k : ℕ} {w : Fin k → α} {a σ : α}
    (hplur : IsPlurality w σ) (hne : a ≠ σ) :
    k ≤ 2 * ((Finset.univ : Finset (Fin k)).filter fun i => w i ≠ a).card := by
  have h1 := blockCount_two_mul_le hplur hne
  have h2 := blockCount_add_dist w a
  omega

/-! ### From one block to the whole word -/

/-- The repetition lift of a set of words: every codeword is constant on each block, with block
values forming a codeword of the original. -/
def repCode (k : ℕ) (A : Set (Word J α)) : Set (Word (J × Fin k) α) :=
  {w | ∃ a ∈ A, ∀ p : J × Fin k, w p = a p.1}

omit [Fintype α] [DecidableEq J] in
/-- A word's Hamming distance splits as a sum over blocks. -/
theorem hammingDistance_eq_sum {k : ℕ} (w b : Word (J × Fin k) α) :
    hammingDistance w b
      = ∑ j : J, ((Finset.univ : Finset (Fin k)).filter fun i => w (j, i) ≠ b (j, i)).card := by
  classical
  simp [hammingDistance, Finset.card_filter, Fintype.sum_prod_type]

omit [Fintype α] [DecidableEq J] in
/-- **The aggregate estimate.**

If `dec` plurality-decodes every block of `w`, then for any word `a`, the distance from `w` to the
repetition of `a` is at least `k/2` times the distance from `dec` to `a`: every coordinate where
`dec` and `a` differ contributes a block at distance at least `k/2`.

`Fintype α` is not needed here: the block estimate and its aggregate are statements about counts
in single blocks, and finiteness of the alphabet enters only in `distanceToCode_repCode_le`, where
the code is enumerated. -/
theorem mul_hammingDistance_le {k : ℕ} (w : Word (J × Fin k) α) (dec a : Word J α)
    (hdec : ∀ j : J, IsPlurality (fun i => w (j, i)) (dec j)) :
    k * hammingDistance dec a ≤ 2 * hammingDistance w (fun p => a p.1) := by
  classical
  rw [hammingDistance_eq_sum, Finset.mul_sum, hammingDistance]
  have hstep : ∀ j ∈ (Finset.univ : Finset J).filter (fun j => dec j ≠ a j),
      k ≤ 2 * ((Finset.univ : Finset (Fin k)).filter fun i => w (j, i) ≠ a j).card := by
    intro j hj
    rw [Finset.mem_filter] at hj
    exact le_two_mul_blockDist (hdec j) (fun h => hj.2 h.symm)
  calc k * ((Finset.univ : Finset J).filter fun j => dec j ≠ a j).card
      = ∑ _j ∈ (Finset.univ : Finset J).filter (fun j => dec j ≠ a j), k := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ (Finset.univ : Finset J).filter (fun j => dec j ≠ a j),
          2 * ((Finset.univ : Finset (Fin k)).filter fun i => w (j, i) ≠ a j).card :=
        Finset.sum_le_sum hstep
    _ ≤ ∑ j : J, 2 * ((Finset.univ : Finset (Fin k)).filter fun i => w (j, i) ≠ a j).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ### The relative-distance form, which is what robust soundness is stated on -/

/-- A uniform lower bound over the words of a nonempty code bounds the distance to the code.

`PCP.RobustLTC.distanceToCode_le` is the corresponding upper bound.  The nonemptiness hypothesis is
needed: `distanceToCode` is `0` on the empty code. -/
theorem le_distanceToCode {I : Type*} [Fintype I] [DecidableEq I]
    {C : Set (Word I α)} {r c₀ : Word I α} {b : ℝ} (hc₀ : c₀ ∈ C)
    (h : ∀ c ∈ C, b ≤ relativeDistance r c) : b ≤ distanceToCode C r := by
  classical
  have hmem : c₀ ∈ (Finset.univ : Finset (Word I α)).filter fun c => c ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩
  have hne : ((Finset.univ : Finset (Word I α)).filter fun c => c ∈ C).Nonempty := ⟨c₀, hmem⟩
  rw [distanceToCode, dite_eq_left_of_eq_true (by simpa using hne)]
  refine Finset.le_inf' hne _ ?_
  intro c hc
  exact h c (Finset.mem_filter.mp hc).2

/-- **The repetition lift loses exactly a factor `2` in relative distance.**

If `A` is nonempty and `dec` plurality-decodes every block of `w`, then

    distanceToCode A dec / 2  ≤  distanceToCode (repCode k A) w.

Both the number of positions that must change and the word length scale by `k`, so the `k`
cancels and only the factor `2` of the block estimate remains.

The hypothesis `0 < k` is needed: at `k = 0` the index type is empty, every relative distance is
`0/0 = 0`, and the inequality would force `distanceToCode A dec ≤ 0`. -/
theorem distanceToCode_repCode_le {k : ℕ} (hk : 0 < k) {A : Set (Word J α)}
    {a₀ : Word J α} (ha₀ : a₀ ∈ A) (w : Word (J × Fin k) α) (dec : Word J α)
    (hdec : ∀ j : J, IsPlurality (fun i => w (j, i)) (dec j)) :
    distanceToCode A dec / 2 ≤ distanceToCode (repCode k A) w := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcard : (Fintype.card (J × Fin k) : ℝ) = (Fintype.card J : ℝ) * (k : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  refine le_distanceToCode (c₀ := fun p => a₀ p.1) ⟨a₀, ha₀, fun _ => rfl⟩ ?_
  rintro c ⟨a, haA, hc⟩
  have hceq : c = fun p => a p.1 := funext hc
  subst hceq
  -- the block estimate, cast to `ℝ`
  have hstep : (k : ℝ) * (hammingDistance dec a : ℝ)
      ≤ 2 * (hammingDistance w (fun p => a p.1) : ℝ) := by
    exact_mod_cast mul_hammingDistance_le w dec a hdec
  have hJ : (0 : ℝ) ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
  -- `distanceToCode A dec ≤ relativeDistance dec a`, then divide by `2`
  have hle : distanceToCode A dec ≤ relativeDistance dec a := distanceToCode_le haA
  refine le_trans (by linarith : distanceToCode A dec / 2 ≤ relativeDistance dec a / 2) ?_
  rw [relativeDistance, relativeDistance, hcard]
  rcases Nat.eq_zero_or_pos (Fintype.card J) with hJ0 | hJpos
  · rw [hJ0]
    norm_num
  have hJR : (0 : ℝ) < (Fintype.card J : ℝ) := by exact_mod_cast hJpos
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) (hammingDistance w fun p => a p.1)]

/-! ### Plurality decoding exists

`distanceToCode_repCode_le` takes the decoded word as an input; the caller has to produce one, and
over a nonempty finite alphabet it always can — a symbol of maximal count in the block. -/

/-- **A plurality symbol exists**, for every block over a nonempty finite alphabet. -/
theorem exists_isPlurality [Nonempty α] {k : ℕ} (w : Fin k → α) :
    ∃ σ : α, IsPlurality w σ := by
  classical
  obtain ⟨σ, -, hσ⟩ :=
    Finset.exists_max_image (Finset.univ : Finset α) (fun τ => blockCount w τ)
      ⟨Classical.arbitrary α, Finset.mem_univ _⟩
  exact ⟨σ, fun τ => hσ τ (Finset.mem_univ _)⟩

/-! ### The same bound along an arbitrary uniform fibration

The repeated verifier does not index its local view by `J × Fin k`: its view is indexed by
`Fin (k·q)` and the blocks are the fibers of a map `p` into `Fin q`.  Instead of transporting
`distanceToCode` (an infimum over a set of words) across the reindexing, the bound is proved again
through `le_distanceToCode`, where only a single Hamming distance has to be transported. -/

omit [Fintype α] [DecidableEq J] in
/-- Hamming distance is invariant under reindexing by a bijection.  Neither finiteness of the
alphabet nor decidable equality on `J` is needed. -/
theorem hammingDistance_comp_equiv {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ J)
    (x y : Word J α) :
    hammingDistance (fun i => x (e i)) (fun i => y (e i)) = hammingDistance x y := by
  classical
  rw [hammingDistance, hammingDistance]
  refine Finset.card_bij (fun i _ => e i) (fun i hi => ?_) (fun i _ j _ h => e.injective h)
    (fun j hj => ⟨e.symm j, ?_, by simp⟩)
  · simpa using (Finset.mem_filter.mp hi).2
  · simpa using (Finset.mem_filter.mp hj).2

omit [Fintype α] [DecidableEq J] in
/-- Relative distance is invariant under reindexing by a bijection: the numerator by
`hammingDistance_comp_equiv`, the denominator because the two index types have the same card. -/
theorem relativeDistance_comp_equiv {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ J)
    (x y : Word J α) :
    relativeDistance (fun i => x (e i)) (fun i => y (e i)) = relativeDistance x y := by
  rw [relativeDistance, relativeDistance, hammingDistance_comp_equiv e x y,
    Fintype.card_congr e]

/-- **The factor `2` at an arbitrary uniform fibration.**

`p : I → J` is the block map and `e : J × Fin k ≃ I` enumerates each fiber; `hp` says the
enumeration respects the blocks.  The lifted code is `{v | ∃ a ∈ A, ∀ i, v i = a (p i)}`, the words
that are constant on every fiber with block values in `A`, and its distance from `w` is at least
half the distance of the decoded word `dec` from `A`.

This is `distanceToCode_repCode_le` composed with a reindexing; the robust soundness of the
repeated verifier uses it in this form. -/
theorem distanceToCode_repLift_le {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} (hk : 0 < k)
    (p : I → J) (e : J × Fin k ≃ I) (hp : ∀ q : J × Fin k, p (e q) = q.1)
    {A : Set (Word J α)} {a₀ : Word J α} (ha₀ : a₀ ∈ A) (w : Word I α) (dec : Word J α)
    (hdec : ∀ j : J, IsPlurality (fun b => w (e (j, b))) (dec j)) :
    distanceToCode A dec / 2 ≤
      distanceToCode {v : Word I α | ∃ a ∈ A, ∀ i, v i = a (p i)} w := by
  classical
  refine le_distanceToCode (c₀ := fun i => a₀ (p i)) ⟨a₀, ha₀, fun _ => rfl⟩ ?_
  rintro c ⟨a, haA, hc⟩
  have hceq : c = fun i => a (p i) := funext hc
  subst hceq
  -- move the comparison to the `J × Fin k` indexing of `distanceToCode_repCode_le`
  have hreindex : relativeDistance w (fun i => a (p i))
      = relativeDistance (fun q : J × Fin k => w (e q)) (fun q : J × Fin k => a q.1) := by
    have h := relativeDistance_comp_equiv (α := α) e w (fun i => a (p i))
    rw [← h]
    congr 1
    funext q
    rw [hp q]
  rw [hreindex]
  refine le_trans (distanceToCode_repCode_le hk ha₀ (fun q : J × Fin k => w (e q)) dec hdec) ?_
  exact distanceToCode_le ⟨a, haA, fun _ => rfl⟩

/-! ## The repeated verifier

The transformation: replace every proof position by `k` copies, have the verifier read all `k`
copies of each of its `q` original queries, and accept only when each block is constant and the
original predicate holds of the block values.  Input positions are read again rather than
repeated; the implicit input is unchanged, which keeps the proximity parameter `δ` unchanged.

The local view is indexed by `Fin (k·q)` and its blocks are the fibers of `i ↦ i % q`; `viewEquiv`
enumerates them, in the form `distanceToCode_repLift_le` assumes. -/

section Verifier

open PCP

variable {X : Type*} {K proofLen answerBits q k : ℕ} {Rand : Type*} [Fintype Rand]
  {Lang : PairLanguage X K answerBits} {δ sErr : ℝ}

/-- **The block enumeration of the `k·q` positions**: block `j`, copy `b` is position `j + q·b`. -/
def viewEquiv (q k : ℕ) : Fin q × Fin k ≃ Fin (k * q) :=
  (Equiv.prodComm (Fin q) (Fin k)).trans finProdFinEquiv

@[simp] theorem viewEquiv_val (q k : ℕ) (j : Fin q) (b : Fin k) :
    ((viewEquiv q k (j, b) : Fin (k * q)) : ℕ) = (j : ℕ) + q * (b : ℕ) := rfl

/-- The block a position belongs to. -/
def viewBlock (hq : 0 < q) (k : ℕ) (i : Fin (k * q)) : Fin q := ⟨(i : ℕ) % q, Nat.mod_lt _ hq⟩

theorem viewCopy_lt {q k : ℕ} (hq : 0 < q) (i : Fin (k * q)) : (i : ℕ) / q < k :=
  (Nat.div_lt_iff_lt_mul hq).mpr i.2

/-- The copy index of a position. -/
def viewCopy (hq : 0 < q) (i : Fin (k * q)) : Fin k := ⟨(i : ℕ) / q, viewCopy_lt hq i⟩

@[simp] theorem viewBlock_viewEquiv (hq : 0 < q) (j : Fin q) (b : Fin k) :
    viewBlock hq k (viewEquiv q k (j, b)) = j := by
  refine Fin.ext ?_
  show ((j : ℕ) + q * (b : ℕ)) % q = (j : ℕ)
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt j.2

@[simp] theorem viewCopy_viewEquiv (hq : 0 < q) (j : Fin q) (b : Fin k) :
    viewCopy (k := k) hq (viewEquiv q k (j, b)) = b := by
  refine Fin.ext ?_
  show ((j : ℕ) + q * (b : ℕ)) / q = (b : ℕ)
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt j.2]
  omega

/-- Position `t + proofLen·b`, copy `b` of proof position `t` in the `k`-fold repeated proof, is
below `k·proofLen`. -/
theorem repProofIdx_lt {proofLen k : ℕ} (t : Fin proofLen) (b : Fin k) :
    (t : ℕ) + proofLen * (b : ℕ) < k * proofLen := by
  have ht := t.2
  have hexp : proofLen * ((b : ℕ) + 1) = proofLen * (b : ℕ) + proofLen := by ring
  have h2 : proofLen * ((b : ℕ) + 1) ≤ proofLen * k := Nat.mul_le_mul_left _ b.2
  have h3 : proofLen * k = k * proofLen := Nat.mul_comm _ _
  omega

/-- **Copy `b` of an oracle position.**  Input positions (`< K`) are read again; proof positions
move into the `b`-th copy of the proof. -/
def repOracle (K proofLen : ℕ) {k : ℕ} (b : Fin k) :
    Fin (K + proofLen) → Fin (K + k * proofLen) :=
  Fin.addCases (fun i : Fin K => Fin.castAdd (k * proofLen) i)
    (fun t : Fin proofLen => Fin.natAdd K ⟨(t : ℕ) + proofLen * (b : ℕ), repProofIdx_lt t b⟩)

@[simp] theorem repOracle_left (K proofLen : ℕ) {k : ℕ} (b : Fin k) (i : Fin K) :
    repOracle K proofLen b (Fin.castAdd proofLen i) = Fin.castAdd (k * proofLen) i := by
  simp [repOracle]

@[simp] theorem repOracle_right (K proofLen : ℕ) {k : ℕ} (b : Fin k) (t : Fin proofLen) :
    repOracle K proofLen b (Fin.natAdd K t)
      = Fin.natAdd K ⟨(t : ℕ) + proofLen * (b : ℕ), repProofIdx_lt t b⟩ := by
  simp [repOracle]

/-- **The `k`-fold repetition of a proof**: position `t + proofLen·b` carries `π t`. -/
def repProof (hpl : 0 < proofLen) (k : ℕ) (π : Fin proofLen → Fin (2 ^ answerBits)) :
    Fin (k * proofLen) → Fin (2 ^ answerBits) :=
  fun u => π (viewBlock hpl k u)

theorem viewEquiv_eq_mk {n k : ℕ} (t : Fin n) (b : Fin k) (h : (t : ℕ) + n * (b : ℕ) < k * n) :
    viewEquiv n k (t, b) = ⟨(t : ℕ) + n * (b : ℕ), h⟩ := rfl

theorem repProof_apply (hpl : 0 < proofLen) {k : ℕ} (π : Fin proofLen → Fin (2 ^ answerBits))
    (t : Fin proofLen) (b : Fin k) :
    repProof hpl k π ⟨(t : ℕ) + proofLen * (b : ℕ), repProofIdx_lt t b⟩ = π t := by
  have h : (⟨(t : ℕ) + proofLen * (b : ℕ), repProofIdx_lt t b⟩ : Fin (k * proofLen))
      = viewEquiv proofLen k (t, b) := rfl
  rw [repProof, h, viewBlock_viewEquiv]

/-- The answer alphabet is never empty, which is what lets a block be plurality-decoded. -/
theorem nonempty_answer (answerBits : ℕ) : Nonempty (Fin (2 ^ answerBits)) :=
  ⟨⟨0, Nat.pow_pos (by norm_num : (0 : ℕ) < 2)⟩⟩

/-! ### Constant blocks

Two facts about constant blocks: the input positions of the repeated verifier form constant blocks
(the implicit input is read again, not repeated), and an accepting local view of the repeated
verifier is constant on every block. -/

variable {α : Type*} [DecidableEq α]

/-- A constant block has its own value as a plurality. -/
theorem isPlurality_const {k : ℕ} {w : Fin k → α} {c : α} (hconst : ∀ b, w b = c) :
    IsPlurality w c := by
  intro τ
  have h : ((Finset.univ : Finset (Fin k)).filter fun i => w i = c) = Finset.univ := by
    refine Finset.filter_true_of_mem ?_
    intro i _
    exact hconst i
  rw [blockCount, blockCount, h]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- A constant block has *only* its own value as a plurality. -/
theorem eq_of_isPlurality_const {k : ℕ} (hk : 0 < k) {w : Fin k → α} {σ c : α}
    (hplur : IsPlurality w σ) (hconst : ∀ b, w b = c) : σ = c := by
  by_contra hne
  have hc : blockCount w c = k := by
    have h : ((Finset.univ : Finset (Fin k)).filter fun i => w i = c) = Finset.univ := by
      refine Finset.filter_true_of_mem ?_
      intro i _
      exact hconst i
    rw [blockCount, h, Finset.card_univ, Fintype.card_fin]
  have hσ : blockCount w σ = 0 := by
    have h : ((Finset.univ : Finset (Fin k)).filter fun i => w i = σ) = ∅ := by
      refine Finset.filter_false_of_mem ?_
      intro i _
      rw [hconst i]
      exact fun h => hne h.symm
    rw [blockCount, h, Finset.card_empty]
  have := hplur c
  omega

/-! ### The repeated verifier -/

/-- **The repeated query verifier.**  It reads all `k` copies of each of the original `q` queries,
and accepts exactly the views that are constant on every block with block values accepted by the
original. -/
def repQueryVerifier (V : QueryPCPVerifier X (K + proofLen) answerBits q Rand) (hq : 0 < q)
    (k : ℕ) : QueryPCPVerifier X (K + k * proofLen) answerBits (k * q) Rand where
  query := fun x R i => repOracle K proofLen (viewCopy hq i) (V.query x R (viewBlock hq k i))
  acceptLocal := fun x R w => ∃ a : Fin q → Fin (2 ^ answerBits),
    V.acceptLocal x R a ∧ ∀ i, w i = a (viewBlock hq k i)
  validProof := fun x π' => ∃ π, V.validProof x π ∧
    ∀ (b : Fin k) (pos : Fin (K + proofLen)), π' (repOracle K proofLen b pos) = π pos

@[simp] theorem repQueryVerifier_localView_apply
    (V : QueryPCPVerifier X (K + proofLen) answerBits q Rand) (hq : 0 < q) (k : ℕ)
    (x : X) (π' : QueryProof (K + k * proofLen) answerBits) (R : Rand) (i : Fin (k * q)) :
    (repQueryVerifier V hq k).localView x π' R i
      = π' (repOracle K proofLen (viewCopy hq i) (V.query x R (viewBlock hq k i))) := rfl

@[simp] theorem combineProof_castAdd (y : ImplicitInput K answerBits)
    (π : Fin proofLen → Fin (2 ^ answerBits)) (i : Fin K) :
    combineProof y π (Fin.castAdd proofLen i) = y i := Fin.append_left _ _ _

@[simp] theorem combineProof_natAdd (y : ImplicitInput K answerBits)
    (π : Fin proofLen → Fin (2 ^ answerBits)) (t : Fin proofLen) :
    combineProof y π (Fin.natAdd K t) = π t := Fin.append_right _ _ _

/-- Reading the `k`-fold repetition of `π` at any copy of any position gives what `π` gives. -/
theorem combineProof_repProof (hpl : 0 < proofLen) {k : ℕ} (y : ImplicitInput K answerBits)
    (π : Fin proofLen → Fin (2 ^ answerBits)) (b : Fin k) (pos : Fin (K + proofLen)) :
    combineProof y (repProof hpl k π) (repOracle K proofLen b pos) = combineProof y π pos := by
  refine Fin.addCases (fun i => ?_) (fun t => ?_) pos
  · rw [repOracle_left, combineProof_castAdd, combineProof_castAdd]
  · rw [repOracle_right, combineProof_natAdd, combineProof_natAdd, repProof_apply]

/-! ### Decoding

`πdec` is a global plurality decoding of the repeated proof: one symbol per original proof
position, chosen independently of the random string.  This is why the transformation works: the two
lemmas below say that at every oracle position the decoded oracle carries a plurality of the
block that the repeated oracle carries there, and that on a constant block it carries the block's
value.  For input positions the block is constant because the implicit input is read again rather
than repeated. -/

variable {k : ℕ}

/-- **The decoded oracle plurality-decodes every block**, input positions included.

`0 < k` is not needed: at `k = 0` every block is empty and every symbol is a plurality of it.  It
is needed only to conclude that the plurality of a constant block is the constant
(`combineProof_decode_eq`), which is the direction soundness uses. -/
theorem isPlurality_combineProof (y : ImplicitInput K answerBits)
    (π' : Fin (k * proofLen) → Fin (2 ^ answerBits)) (πdec : Fin proofLen → Fin (2 ^ answerBits))
    (hdec : ∀ t : Fin proofLen,
      IsPlurality (fun b : Fin k => π' (viewEquiv proofLen k (t, b))) (πdec t))
    (pos : Fin (K + proofLen)) :
    IsPlurality (fun b : Fin k => combineProof y π' (repOracle K proofLen b pos))
      (combineProof y πdec pos) := by
  refine Fin.addCases (motive := fun pos =>
    IsPlurality (fun b : Fin k => combineProof y π' (repOracle K proofLen b pos))
      (combineProof y πdec pos)) (fun i => ?_) (fun t => ?_) pos
  · rw [combineProof_castAdd]
    refine isPlurality_const (fun b => ?_)
    rw [repOracle_left, combineProof_castAdd]
  · rw [combineProof_natAdd]
    have hblock : ∀ b : Fin k, combineProof y π' (repOracle K proofLen b (Fin.natAdd K t))
        = π' (viewEquiv proofLen k (t, b)) := by
      intro b
      rw [repOracle_right, combineProof_natAdd, viewEquiv_eq_mk t b]
    intro τ
    have h1 := hdec t τ
    have h2 : (fun b : Fin k => combineProof y π' (repOracle K proofLen b (Fin.natAdd K t)))
        = fun b : Fin k => π' (viewEquiv proofLen k (t, b)) := funext hblock
    rw [h2]
    exact h1

/-- **On a block that is constant, the decoded oracle carries the constant.**  This is what turns an
accepting view of the repeated verifier into an accepting view of the original one. -/
theorem combineProof_decode_eq (hk : 0 < k) (y : ImplicitInput K answerBits)
    (π' : Fin (k * proofLen) → Fin (2 ^ answerBits)) (πdec : Fin proofLen → Fin (2 ^ answerBits))
    (hdec : ∀ t : Fin proofLen,
      IsPlurality (fun b : Fin k => π' (viewEquiv proofLen k (t, b))) (πdec t))
    (pos : Fin (K + proofLen)) (c : Fin (2 ^ answerBits))
    (hconst : ∀ b : Fin k, combineProof y π' (repOracle K proofLen b pos) = c) :
    combineProof y πdec pos = c :=
  eq_of_isPlurality_const hk (isPlurality_combineProof y π' πdec hdec pos) hconst

/-! ### Completeness and soundness of the repeated verifier -/

/-- Completeness: the repetition of an accepted proof is accepted. -/
theorem repQueryVerifier_accepts_repProof (V : QueryPCPVerifier X (K + proofLen) answerBits q Rand)
    (hq : 0 < q) (hpl : 0 < proofLen) (x : X) (y : ImplicitInput K answerBits)
    (π : Fin proofLen → Fin (2 ^ answerBits)) (R : Rand)
    (h : V.accepts x (combineProof y π) R) :
    (repQueryVerifier V hq k).accepts x (combineProof y (repProof hpl k π)) R := by
  refine ⟨V.localView x (combineProof y π) R, h, fun i => ?_⟩
  rw [repQueryVerifier_localView_apply, combineProof_repProof]
  rfl

/-- Soundness: whenever the repeated verifier accepts, the original one accepts the decoded
proof. -/
theorem accepts_decode_of_repQueryVerifier_accepts
    (V : QueryPCPVerifier X (K + proofLen) answerBits q Rand) (hq : 0 < q) (hk : 0 < k)
    (x : X) (y : ImplicitInput K answerBits)
    (π' : Fin (k * proofLen) → Fin (2 ^ answerBits)) (πdec : Fin proofLen → Fin (2 ^ answerBits))
    (hdec : ∀ t : Fin proofLen,
      IsPlurality (fun b : Fin k => π' (viewEquiv proofLen k (t, b))) (πdec t))
    (R : Rand) (h : (repQueryVerifier V hq k).accepts x (combineProof y π') R) :
    V.accepts x (combineProof y πdec) R := by
  obtain ⟨a, ha, hview⟩ := h
  have hloc : V.localView x (combineProof y πdec) R = a := by
    funext j
    show combineProof y πdec (V.query x R j) = a j
    refine combineProof_decode_eq hk y π' πdec hdec _ _ (fun b => ?_)
    have hb := hview (viewEquiv q k (j, b))
    rw [repQueryVerifier_localView_apply, viewBlock_viewEquiv, viewCopy_viewEquiv] at hb
    exact hb
  show V.acceptLocal x R (V.localView x (combineProof y πdec) R)
  rw [hloc]
  exact ha

/-- **A global plurality decoding of the repeated proof exists.** -/
theorem exists_decodedProof (π' : Fin (k * proofLen) → Fin (2 ^ answerBits)) :
    ∃ πdec : Fin proofLen → Fin (2 ^ answerBits), ∀ t : Fin proofLen,
      IsPlurality (fun b : Fin k => π' (viewEquiv proofLen k (t, b))) (πdec t) := by
  classical
  have hne := nonempty_answer answerBits
  have h : ∀ t : Fin proofLen, ∃ σ : Fin (2 ^ answerBits),
      IsPlurality (fun b : Fin k => π' (viewEquiv proofLen k (t, b))) σ :=
    fun t => exists_isPlurality _
  exact ⟨fun t => (h t).choose, fun t => (h t).choose_spec⟩

/-- **The repeated PCPP verifier**: `k` times the query count and the proof length, the same
randomness, the same proximity parameter and the same soundness error. -/
def repPCPPVerifier (V : PCPPVerifier X K proofLen answerBits q Rand Lang δ sErr)
    (hq : 0 < q) (hpl : 0 < proofLen) (hk : 0 < k) :
    PCPPVerifier X K (k * proofLen) answerBits (k * q) Rand Lang δ sErr where
  toQueryVerifier := repQueryVerifier V.toQueryVerifier hq k
  completeness := by
    intro x y hxy
    obtain ⟨π, hπ⟩ := V.completeness x y hxy
    exact ⟨repProof hpl k π,
      fun R => repQueryVerifier_accepts_repProof _ hq hpl x y π R (hπ R)⟩
  soundness := by
    intro x y hfar π'
    obtain ⟨πdec, hπdec⟩ := exists_decodedProof (proofLen := proofLen) π'
    refine le_trans (Probability.eventProb_mono ?_) (V.soundness x y hfar πdec)
    intro R hR
    exact accepts_decode_of_repQueryVerifier_accepts _ hq hk x y π' πdec hπdec R hR

/-! ### Robust soundness: the factor `2`

Robustness is the only parameter that changes, and the loss is exactly the block estimate
`distanceToCode_repLift_le`, at the fibration `i ↦ i % q` of the repeated verifier's local view. -/

/-- **The local view of the repeated verifier is at least half as far from acceptance as that of the
original verifier at the decoded proof**, provided the original verifier has an accepting local view
at `(x, R)`. -/
theorem le_localDistToAccept_repPCPPVerifier
    (V : PCPPVerifier X K proofLen answerBits q Rand Lang δ sErr)
    (hq : 0 < q) (hpl : 0 < proofLen) (hk : 0 < k)
    (x : X) (R : Rand) (a₀ : Fin q → Fin (2 ^ answerBits))
    (ha₀ : V.toQueryVerifier.acceptLocal x R a₀)
    (y : ImplicitInput K answerBits) (π' : Fin (k * proofLen) → Fin (2 ^ answerBits))
    (πdec : Fin proofLen → Fin (2 ^ answerBits))
    (hπdec : ∀ t : Fin proofLen,
      IsPlurality (fun b : Fin k => π' (viewEquiv proofLen k (t, b))) (πdec t)) :
    V.localDistToAccept x (combineProof y πdec) R / 2
      ≤ (repPCPPVerifier V hq hpl hk).localDistToAccept x (combineProof y π') R := by
  classical
  refine distanceToCode_repLift_le hk (viewBlock hq k) (viewEquiv q k)
    (fun z => viewBlock_viewEquiv hq z.1 z.2) ha₀ _ _ ?_
  intro j
  have hfun : (fun b : Fin k =>
      (repPCPPVerifier V hq hpl hk).toQueryVerifier.localView x (combineProof y π') R
        (viewEquiv q k (j, b)))
      = fun b : Fin k => combineProof y π' (repOracle K proofLen b (V.toQueryVerifier.query x R j)) := by
    funext b
    show (repQueryVerifier V.toQueryVerifier hq k).localView x (combineProof y π') R
        (viewEquiv q k (j, b)) = _
    rw [repQueryVerifier_localView_apply, viewBlock_viewEquiv, viewCopy_viewEquiv]
  rw [hfun]
  exact isPlurality_combineProof y π' πdec hπdec _

/-- **Robust soundness transfers, at a factor `2` in the robustness parameter.**

If `V` satisfies `RobustSoundnessProb (2·ρ) s'` and has an accepting local view at every
`(x, R)`, the repeated verifier satisfies `RobustSoundnessProb ρ s'`: its local view can be
`ρ`-close to acceptance only when the original's local view at the decoded proof is `2ρ`-close,
and the hypothesis bounds the probability of that event.

The hypothesis `hinh` is needed: `distanceToCode` is `0` on the empty code, so with no accepting
local view the repeated verifier would be trivially close to acceptance and the statement would be
false.  It is the invariant `PCP.BGHSV05.LangInhabited` of the composition in Theorem 2.6. -/
theorem repPCPPVerifier_robustSoundnessProb
    (V : PCPPVerifier X K proofLen answerBits q Rand Lang δ sErr)
    (hq : 0 < q) (hpl : 0 < proofLen) (hk : 0 < k) {ρ s' : ℝ}
    (hinh : ∀ (x : X) (R : Rand), ∃ a, V.toQueryVerifier.acceptLocal x R a)
    (hV : V.RobustSoundnessProb (2 * ρ) s') :
    (repPCPPVerifier V hq hpl hk).RobustSoundnessProb ρ s' := by
  intro x y hfar π'
  obtain ⟨πdec, hπdec⟩ := exists_decodedProof (proofLen := proofLen) π'
  refine le_trans (Probability.eventProb_mono ?_) (hV x y hfar πdec)
  intro R hR
  obtain ⟨a₀, ha₀⟩ := hinh x R
  have hkey := le_localDistToAccept_repPCPPVerifier V hq hpl hk x R a₀ ha₀ y π' πdec hπdec
  linarith

/-- **Inhabitedness transfers**: repeating an accepting local view gives one. -/
theorem repQueryVerifier_exists_acceptLocal
    (V : QueryPCPVerifier X (K + proofLen) answerBits q Rand) (hq : 0 < q) (k : ℕ)
    (hinh : ∀ (x : X) (R : Rand), ∃ a, V.acceptLocal x R a) (x : X) (R : Rand) :
    ∃ w, (repQueryVerifier V hq k).acceptLocal x R w := by
  obtain ⟨a, ha⟩ := hinh x R
  exact ⟨fun i => a (viewBlock hq k i), a, ha, fun _ => rfl⟩

end Verifier

end

end ProofRepetition
end
end PCP.BGHSV04
