import PCP.BGHSV05.Circuit.ArityPresentation
import PCP.BGHSV05.Theorem26.CircuitValueTransport
import PCP.BGHSV05.Circuit.Widen
import PCP.BGHSV05.Theorem26.MultiCSP

/-!
# Repetition-coded Circuit-Value presentations

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. `PCP.BGHSV04.circuitValueLanguage n` reads only the first `k`
of its `n` implicit-input coordinates, so presenting a `K`-bit language as Circuit Value dilutes
relative distance by the ratio `K/n` of input wires to gates
(`PCP.BGHSV04.relativeDistance_padBinaryInput`, and
`PCP.BGHSV05.isFarFromLanguage_circuitValueLanguage_le_ratio` in the useful direction). Every
composition level pays that factor, and it grows with the circuit size: at the paper's decision
circuit size `decisionBudget c K = c·K·(log₂(K+1)+1)⁴` it is `1/(c·log⁴)`, which
`polylog_loss_exceeds_budget` shows is already too large at a single level.

This module removes that dependence. Instead of padding the implicit input with `n - K`
*unconstrained* coordinates, it presents the `K`-bit word by its **repetition encoding** on `n`
coordinates: position `j` carries coordinate `j % K`. Every coordinate of the presented word is
then constrained by the language, and relative distance is preserved up to the factor `2`, and
exactly when `K ∣ n`, which is the form `PCP.BGHSV05.exists_canonicalPad` normalizes a
presentation to (`K + pad = cIn·K`).

## Main results

* `repEncode`, the repetition code, and `repEncode_castLE`: it restricts to the identity on the
  first `K` coordinates.
* `hammingDistance_repEncode_ge`, `relativeDistance_repEncode_half_le`,
  `relativeDistance_repEncode_le_of_dvd`: the distance loss of the code is at most the factor `2`,
  and none when `K ∣ n`, in place of the factor `K/n` of `relativeDistance_padBinaryInput`.
* `repLift`, the repetition-coded language: the `n`-bit language whose members are the repetition
  encodings of the members of the `K`-bit language.
* `repRestrictPCPPVerifier` and `repRestrictPCPPVerifier_robustSoundnessProb`: a PCPP for
  `repLift n L` gives a PCPP for the original `K`-bit language. The `n`-bit implicit input is not
  moved into the proof (as `restrictPCPPVerifier` does with the unconstrained padding); it is read
  *through the code*, by redirecting each query `j` to `j % K`. Robustness, query count and
  randomness are unchanged.
* `exists_repLift_linearCircuitPresented`: `repLift n L` has a linear circuit presentation with the
  universal constant `23`, built from `L`'s circuit and `n - K` equality checks (`repPresentation`).
* `exists_repetition_presentedRobustVerifierSpec` and
  `exists_uniform_repetition_presentedRobustVerifierSpec`: one composition level through the
  repetition-coded presentation, with proximity loss only the universal `1/c₀`, at an instance
  size determined by `K`.
* `repetition_le_of_sq_le`, `one_div_le_repetition_ratio`, `repetition_size_hypothesis_of_le`: at
  the repetition-coded presentation the size hypothesis of the Main Construct can be met.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The repetition code -/

variable {K n : ℕ}

/-- **The repetition encoding.** Position `j` of the `n`-coordinate word carries coordinate
`j % K` of the `K`-coordinate word. (For `K = 0` there is no `K`-bit word to encode, and the value
`0` is irrelevant.) -/
def repEncode (y : PCP.BGHSV04.ImplicitInput K 1) : PCP.BGHSV04.ImplicitInput n 1 :=
  fun j => if h : (j : ℕ) % K < K then y ⟨(j : ℕ) % K, h⟩ else 0

theorem repEncode_apply (hK : 0 < K) (y : PCP.BGHSV04.ImplicitInput K 1) (j : Fin n) :
    repEncode (n := n) y j = y ⟨(j : ℕ) % K, Nat.mod_lt _ hK⟩ :=
  dite_eq_left (Nat.mod_lt _ hK)

/-- The repetition encoding restricts to the identity on the first `K` coordinates. -/
theorem repEncode_castLE (hKn : K ≤ n) (y : PCP.BGHSV04.ImplicitInput K 1) (i : Fin K) :
    repEncode (n := n) y (Fin.castLE hKn i) = y i := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) i.2
  rw [repEncode_apply hK]
  exact congrArg y (Fin.ext (Nat.mod_eq_of_lt i.2))

/-! ## The spreading map -/

/-- The `t`-th copy of coordinate `i` in the repetition word. -/
def repSpread (K : ℕ) (p : Fin K × Fin (n / K)) : ℕ := (p.1 : ℕ) + (p.2 : ℕ) * K

theorem repSpread_lt (K : ℕ) (p : Fin K × Fin (n / K)) : repSpread (n := n) K p < n :=
  calc (p.1 : ℕ) + (p.2 : ℕ) * K < K + (p.2 : ℕ) * K := Nat.add_lt_add_right p.1.2 _
    _ = ((p.2 : ℕ) + 1) * K := by ring
    _ ≤ (n / K) * K := Nat.mul_le_mul_right K p.2.2
    _ ≤ n := Nat.div_mul_le_self n K

theorem repSpread_mod (K : ℕ) (p : Fin K × Fin (n / K)) :
    repSpread (n := n) K p % K = (p.1 : ℕ) := by
  simp [repSpread, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.2]

theorem repSpread_injective (hK : 0 < K) :
    Function.Injective (repSpread (n := n) K) := by
  rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
  have hi : (i₁ : ℕ) = (i₂ : ℕ) := by
    have h' := congrArg (fun v => v % K) h
    simpa only [repSpread_mod] using h'
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hi'
  have ht : (t₁ : ℕ) * K = (t₂ : ℕ) * K := by
    simp only [repSpread] at h
    exact Nat.add_left_cancel h
  exact congrArg (fun t => (i₁, t)) (Fin.ext (Nat.eq_of_mul_eq_mul_right hK ht))

/-- The repetition word reads the same symbol at every copy of a coordinate. -/
theorem repEncode_repSpread (hK : 0 < K) (u : PCP.BGHSV04.ImplicitInput K 1)
    (p : Fin K × Fin (n / K)) :
    repEncode (n := n) u ⟨repSpread K p, repSpread_lt K p⟩ = u p.1 := by
  rw [repEncode_apply hK]
  exact congrArg u (Fin.ext (repSpread_mod K p))

/-! ## The distance lemma -/

/-- **Every disagreement of the sources is repeated `⌊n/K⌋` times in the code.** -/
theorem hammingDistance_repEncode_ge (hK : 0 < K) (u v : PCP.BGHSV04.ImplicitInput K 1) :
    RobustLTC.hammingDistance u v * (n / K) ≤
      RobustLTC.hammingDistance (repEncode (n := n) u) (repEncode (n := n) v) := by
  classical
  unfold RobustLTC.hammingDistance
  have hcard : ((Finset.univ.filter fun i : Fin K => u i ≠ v i) ×ˢ
      (Finset.univ : Finset (Fin (n / K)))).card
      = (Finset.univ.filter fun i : Fin K => u i ≠ v i).card * (n / K) := by
    simp [Finset.card_product]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun p => (⟨repSpread K p, repSpread_lt K p⟩ : Fin n)) ?_ ?_
  · intro p hp
    have hp1 : u p.1 ≠ v p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [repEncode_repSpread hK, repEncode_repSpread hK]
    exact hp1
  · intro p _ q _ h
    exact repSpread_injective hK (congrArg Fin.val h)

/-- `c ≤ 2·a` whenever `a + b = c` and `b ≤ a`. -/
theorem le_two_mul_of_add_eq {a b c : ℕ} (hab : a + b = c) (hb : b ≤ a) : c ≤ 2 * a := by omega

/-- The code length is at most twice the total length of the full copies: `n ≤ 2·(K·⌊n/K⌋)`. -/
theorem le_two_mul_mul_div (hK : 0 < K) (hKn : K ≤ n) : n ≤ 2 * (K * (n / K)) := by
  have h1 : n % K < K := Nat.mod_lt _ hK
  have h2 : 1 ≤ n / K := (Nat.one_le_div_iff hK).mpr hKn
  have h3 : K ≤ K * (n / K) := Nat.le_mul_of_pos_right K (by omega)
  exact le_two_mul_of_add_eq (Nat.div_add_mod n K) (le_trans (le_of_lt h1) h3)

/-- The code's proximity factor `K·⌊n/K⌋ / n` is at least `1/2`. -/
theorem one_div_two_le_repRatio (hK : 0 < K) (hKn : K ≤ n) :
    (1 : ℝ) / 2 ≤ ((K * (n / K) : ℕ) : ℝ) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hK hKn
  have hle : (n : ℝ) ≤ 2 * ((K * (n / K) : ℕ) : ℝ) := by
    exact_mod_cast le_two_mul_mul_div hK hKn
  rw [div_le_div_iff₀ (by norm_num) hnR]
  linarith

/-- **The distance lemma.** The repetition code shrinks relative distance by at most the factor
`K·⌊n/K⌋ / n`, in place of the padding presentation's `K/n`. -/
theorem relativeDistance_repEncode_ge (hK : 0 < K) (hKn : K ≤ n)
    (u v : PCP.BGHSV04.ImplicitInput K 1) :
    ((K * (n / K) : ℕ) : ℝ) / (n : ℝ) * RobustLTC.relativeDistance u v ≤
      RobustLTC.relativeDistance (repEncode (n := n) u) (repEncode (n := n) v) := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hK hKn
  have hge : (RobustLTC.hammingDistance u v : ℝ) * ((n / K : ℕ) : ℝ) ≤
      (RobustLTC.hammingDistance (repEncode (n := n) u) (repEncode (n := n) v) : ℝ) := by
    exact_mod_cast hammingDistance_repEncode_ge (n := n) hK u v
  unfold RobustLTC.relativeDistance
  simp only [Fintype.card_fin]
  have hrw : ((K * (n / K) : ℕ) : ℝ) / (n : ℝ) *
      ((RobustLTC.hammingDistance u v : ℝ) / (K : ℝ))
      = (RobustLTC.hammingDistance u v : ℝ) * ((n / K : ℕ) : ℝ) / (n : ℝ) := by
    push_cast
    field_simp
  rw [hrw]
  gcongr

/-- **The constant-factor form of the distance lemma**: the repetition presentation loses at most
a factor `2`, whatever the length `n ≥ K`. -/
theorem relativeDistance_repEncode_half_le (hK : 0 < K) (hKn : K ≤ n)
    (u v : PCP.BGHSV04.ImplicitInput K 1) :
    RobustLTC.relativeDistance u v / 2 ≤
      RobustLTC.relativeDistance (repEncode (n := n) u) (repEncode (n := n) v) := by
  have hbase := relativeDistance_repEncode_ge (n := n) hK hKn u v
  have hratio := one_div_two_le_repRatio (n := n) hK hKn
  have hd : (0 : ℝ) ≤ RobustLTC.relativeDistance u v :=
    RobustLTC.relativeDistance_nonneg u v
  have hmul : RobustLTC.relativeDistance u v / 2 ≤
      ((K * (n / K) : ℕ) : ℝ) / (n : ℝ) * RobustLTC.relativeDistance u v := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hratio hd
  exact hmul.trans hbase

/-- **When the length `n` is a multiple of the implicit-input length, the code loses nothing.**
This is the case `PCP.BGHSV05.exists_canonicalPad` normalizes to, with `n = cIn·K`. -/
theorem relativeDistance_repEncode_le_of_dvd (hK : 0 < K) (hKn : K ≤ n) (hdvd : K ∣ n)
    (u v : PCP.BGHSV04.ImplicitInput K 1) :
    RobustLTC.relativeDistance u v ≤
      RobustLTC.relativeDistance (repEncode (n := n) u) (repEncode (n := n) v) := by
  have hbase := relativeDistance_repEncode_ge (n := n) hK hKn u v
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hK hKn
  have hmul : K * (n / K) = n := Nat.mul_div_cancel' hdvd
  rw [hmul, div_self (ne_of_gt hnR), one_mul] at hbase
  exact hbase

/-! ## The repetition-coded language -/

variable {X X' : Type}

/-- **The repetition-coded version of a pair language.**

Where `PCP.BGHSV04.circuitValueLanguage` leaves the `n - K` padding coordinates unconstrained,
which is what dilutes distance by `K/n`, the members of `repLift n L` are exactly the repetition
encodings of the members of `L`, so *every* coordinate is constrained. -/
def repLift (n : ℕ) {K : ℕ} (L : PCP.BGHSV04.PairLanguage X K 1) : PCP.BGHSV04.PairLanguage X n 1 :=
  fun x z => ∃ y : PCP.BGHSV04.ImplicitInput K 1, L x y ∧ z = repEncode y

/-- Completeness of the code: a member of `L` encodes to a member of `repLift n L`. -/
theorem repLift_repEncode {L : PCP.BGHSV04.PairLanguage X K 1} (x : X) (y : PCP.BGHSV04.ImplicitInput K 1)
    (hy : L x y) : repLift n L x (repEncode y) := ⟨y, hy, rfl⟩

/-- A member of `repLift n L` has its first `K` coordinates in `L`, the same reading of the first
`K` coordinates that `PCP.BGHSV05.circuitValueLanguage_toCircuitValueInput` performs. -/
theorem mem_of_repLift {L : PCP.BGHSV04.PairLanguage X K 1} (hKn : K ≤ n) (x : X)
    (z : PCP.BGHSV04.ImplicitInput n 1) (h : repLift n L x z) :
    L x fun i => z (Fin.castLE hKn i) := by
  obtain ⟨y, hy, rfl⟩ := h
  have : (fun i => repEncode (n := n) y (Fin.castLE hKn i)) = y := by
    funext i; exact repEncode_castLE hKn y i
  rw [this]
  exact hy

/-- **`repLift` is contained in the padded Circuit-Value language.** Every member of
`repLift n L` has its first `K` coordinates in `L`, so it is accepted by the Circuit-Value instance
of a circuit presentation of `L` with `n` gates. -/
theorem circuitValueLanguage_of_repLift {gates : ℕ} {L : PCP.BGHSV04.PairLanguage X K 1}
    (P : CircuitPresentation X K gates L) (hKg : K ≤ gates) (x : X)
    (z : PCP.BGHSV04.ImplicitInput gates 1) (h : repLift gates L x z) :
    PCP.BGHSV04.circuitValueLanguage gates (P.toCircuitValueInput hKg x) z :=
  (circuitValueLanguage_toCircuitValueInput P hKg x z).2 (mem_of_repLift hKg x z h)

/-- **The proximity transfer, at the factor `2`.** If `y` is `δ`-far from `L x`, then
`repEncode y` is `δ/2`-far from `repLift n L x`. -/
theorem isFarFromLanguage_repLift_half {L : PCP.BGHSV04.PairLanguage X K 1} (hK : 0 < K) (hKn : K ≤ n)
    {x : X} {y : PCP.BGHSV04.ImplicitInput K 1} {δ : ℝ} (hfar : PCP.BGHSV04.IsFarFromLanguage L x y δ) :
    PCP.BGHSV04.IsFarFromLanguage (repLift n L) x (repEncode y) (δ / 2) := by
  rintro z ⟨y', hy', rfl⟩
  have hle : δ / 2 ≤ RobustLTC.relativeDistance y y' / 2 := by
    have := hfar y' hy'
    linarith
  exact hle.trans (relativeDistance_repEncode_half_le (n := n) hK hKn y y')

/-- **The proximity transfer for `K ∣ n`, with no loss.** If `y` is `δ`-far from `L x`, then
`repEncode y` is `δ`-far from `repLift n L x`. This is the form `PCP.BGHSV05.exists_canonicalPad`
produces. -/
theorem isFarFromLanguage_repLift {L : PCP.BGHSV04.PairLanguage X K 1} (hK : 0 < K) (hKn : K ≤ n)
    (hdvd : K ∣ n) {x : X} {y : PCP.BGHSV04.ImplicitInput K 1} {δ : ℝ}
    (hfar : PCP.BGHSV04.IsFarFromLanguage L x y δ) :
    PCP.BGHSV04.IsFarFromLanguage (repLift n L) x (repEncode y) δ := by
  rintro z ⟨y', hy', rfl⟩
  exact (hfar y' hy').trans (relativeDistance_repEncode_le_of_dvd (n := n) hK hKn hdvd y y')

/-- The source coordinate that position `j` of the code copies. -/
def repSourceIdx (hK : 0 < K) (j : Fin n) : Fin K := ⟨(j : ℕ) % K, Nat.mod_lt _ hK⟩

/-- **`repLift` as a predicate on the `n` coordinates.** Membership is a repetition check together
with membership of the first `K` coordinates in `L`; both are conditions a circuit on the `n`
input wires can test, which is what makes `repLift n L` presentable without diluting distance. -/
theorem repLift_iff (hK : 0 < K) (hKn : K ≤ n) (L : PCP.BGHSV04.PairLanguage X K 1) (x : X)
    (z : PCP.BGHSV04.ImplicitInput n 1) :
    repLift n L x z ↔
      (∀ j : Fin n, z j = z (Fin.castLE hKn (repSourceIdx hK j))) ∧
        L x fun i => z (Fin.castLE hKn i) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hpre : (fun i => repEncode (n := n) y (Fin.castLE hKn i)) = y := by
      funext i; exact repEncode_castLE hKn y i
    refine ⟨fun j => ?_, by rw [hpre]; exact hy⟩
    rw [repEncode_apply hK, repEncode_castLE hKn]
    rfl
  · rintro ⟨hrep, hmem⟩
    refine ⟨fun i => z (Fin.castLE hKn i), hmem, ?_⟩
    funext j
    rw [repEncode_apply hK]
    exact hrep j

/-! ## Reading the code back: the verifier transformation -/

variable {proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand]

/-- **The query redirection.** A query into the repetition-coded implicit input is sent to the
source coordinate it copies; a query into the proof is unchanged. -/
def repQueryMap (K : ℕ) (hK : 0 < K) (n proofLen : ℕ) :
    Fin (n + proofLen) → Fin (K + proofLen) :=
  Fin.addCases (fun j : Fin n => Fin.castAdd proofLen ⟨(j : ℕ) % K, Nat.mod_lt _ hK⟩)
    (fun r : Fin proofLen => Fin.natAdd K r)

/-- **The two combined oracles agree along the redirection.** Reading the encoded implicit input
at `q` is reading the original implicit input at the redirected query. -/
theorem combineProof_repEncode (hK : 0 < K) (y : PCP.BGHSV04.ImplicitInput K 1)
    (π : Fin proofLen → Fin (2 ^ 1)) (q : Fin (n + proofLen)) :
    PCP.BGHSV04.combineProof (repEncode (n := n) y) π q =
      PCP.BGHSV04.combineProof y π (repQueryMap K hK n proofLen q) := by
  refine Fin.addCases (fun j => ?_) (fun r => ?_) q
  · simp only [PCP.BGHSV04.combineProof, repQueryMap, Fin.addCases_left, Fin.append_left,
      repEncode_apply hK]
  · simp only [PCP.BGHSV04.combineProof, repQueryMap, Fin.addCases_right, Fin.append_right]

/-- The verifier obtained by reading an `n`-coordinate repetition-coded implicit input through the
code. The query count, randomness and local predicate are unchanged; only the queries into the
implicit-input block are relabelled. -/
def repRestrictQueryVerifier (hK : 0 < K)
    (V : PCP.QueryPCPVerifier X (n + proofLen) 1 queryCount Rand) (f : X' → X) :
    PCP.QueryPCPVerifier X' (K + proofLen) 1 queryCount Rand where
  query := fun x' R i => repQueryMap K hK n proofLen (V.query (f x') R i)
  acceptLocal := fun x' R w => V.acceptLocal (f x') R w
  validProof := fun _ _ => True

/-- The redirected verifier's local view is the original verifier's local view at the encoded
implicit input. -/
theorem repRestrictQueryVerifier_localView (hK : 0 < K)
    (V : PCP.QueryPCPVerifier X (n + proofLen) 1 queryCount Rand) (f : X' → X) (x' : X')
    (y : PCP.BGHSV04.ImplicitInput K 1) (π : Fin proofLen → Fin (2 ^ 1)) (R : Rand) :
    (repRestrictQueryVerifier (n := n) hK V f).localView x' (PCP.BGHSV04.combineProof y π) R =
      V.localView (f x') (PCP.BGHSV04.combineProof (repEncode (n := n) y) π) R := by
  funext i
  simp only [PCP.QueryPCPVerifier.localView, repRestrictQueryVerifier,
    combineProof_repEncode hK]

/-- Acceptance is unchanged by the redirection. -/
theorem repRestrictQueryVerifier_accepts (hK : 0 < K)
    (V : PCP.QueryPCPVerifier X (n + proofLen) 1 queryCount Rand) (f : X' → X) (x' : X')
    (y : PCP.BGHSV04.ImplicitInput K 1) (π : Fin proofLen → Fin (2 ^ 1)) (R : Rand) :
    (repRestrictQueryVerifier (n := n) hK V f).accepts x' (PCP.BGHSV04.combineProof y π) R ↔
      V.accepts (f x') (PCP.BGHSV04.combineProof (repEncode (n := n) y) π) R := by
  unfold PCP.QueryPCPVerifier.accepts
  rw [repRestrictQueryVerifier_localView]
  exact Iff.rfl

/-- Acceptance *probability* is unchanged by the redirection. -/
theorem repRestrictQueryVerifier_acceptanceProb (hK : 0 < K)
    (V : PCP.QueryPCPVerifier X (n + proofLen) 1 queryCount Rand) (f : X' → X) (x' : X')
    (y : PCP.BGHSV04.ImplicitInput K 1) (π : Fin proofLen → Fin (2 ^ 1)) :
    (repRestrictQueryVerifier (n := n) hK V f).acceptanceProb x' (PCP.BGHSV04.combineProof y π) =
      V.acceptanceProb (f x') (PCP.BGHSV04.combineProof (repEncode (n := n) y) π) := by
  unfold PCP.QueryPCPVerifier.acceptanceProb
  exact le_antisymm
    (Probability.eventProb_mono fun R h => (repRestrictQueryVerifier_accepts hK V f x' y π R).1 h)
    (Probability.eventProb_mono fun R h => (repRestrictQueryVerifier_accepts hK V f x' y π R).2 h)

/-- **The restriction of a PCPP for an `n`-bit language to the `K`-bit words it encodes.**

`hcomp` is the completeness half and `hfar` the proximity half; for `repLift n L'` both are
supplied by `repLift_repEncode` and `isFarFromLanguage_repLift`. Unlike
`PCP.BGHSV05.restrictPCPPVerifier`, nothing is moved into the proof: the proof length is unchanged
and the implicit input is read *through the code*. -/
def repRestrictPCPPVerifier {Lbig : PCP.BGHSV04.PairLanguage X n 1} {δ s δ' : ℝ} (hK : 0 < K)
    (V : PCP.BGHSV04.PCPPVerifier X n proofLen 1 queryCount Rand Lbig δ s)
    (f : X' → X) (L' : PCP.BGHSV04.PairLanguage X' K 1)
    (hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y → Lbig (f x') (repEncode y))
    (hfar : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), PCP.BGHSV04.IsFarFromLanguage L' x' y δ' →
      PCP.BGHSV04.IsFarFromLanguage Lbig (f x') (repEncode y) δ) :
    PCP.BGHSV04.PCPPVerifier X' K proofLen 1 queryCount Rand L' δ' s where
  toQueryVerifier := repRestrictQueryVerifier hK V.toQueryVerifier f
  completeness := by
    intro x' y hy
    obtain ⟨π, hπ⟩ := V.completeness (f x') _ (hcomp x' y hy)
    exact ⟨π, fun R =>
      (repRestrictQueryVerifier_accepts hK V.toQueryVerifier f x' y π R).2 (hπ R)⟩
  soundness := by
    intro x' y hy π
    rw [repRestrictQueryVerifier_acceptanceProb]
    exact V.soundness (f x') _ (hfar x' y hy) _

/-- The redirected verifier's local distance to acceptance is the original one. -/
theorem repRestrictPCPPVerifier_localDistToAccept {Lbig : PCP.BGHSV04.PairLanguage X n 1} {δ s δ' : ℝ}
    (hK : 0 < K) (V : PCP.BGHSV04.PCPPVerifier X n proofLen 1 queryCount Rand Lbig δ s)
    (f : X' → X) (L' : PCP.BGHSV04.PairLanguage X' K 1)
    (hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y → Lbig (f x') (repEncode y))
    (hfar : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), PCP.BGHSV04.IsFarFromLanguage L' x' y δ' →
      PCP.BGHSV04.IsFarFromLanguage Lbig (f x') (repEncode y) δ)
    (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1) (π : Fin proofLen → Fin (2 ^ 1)) (R : Rand) :
    (repRestrictPCPPVerifier hK V f L' hcomp hfar).localDistToAccept x'
        (PCP.BGHSV04.combineProof y π) R =
      V.localDistToAccept (f x') (PCP.BGHSV04.combineProof (repEncode (n := n) y) π) R := by
  unfold PCP.BGHSV04.PCPPVerifier.localDistToAccept
  rw [show (repRestrictPCPPVerifier hK V f L' hcomp hfar).toQueryVerifier =
    repRestrictQueryVerifier hK V.toQueryVerifier f from rfl, repRestrictQueryVerifier_localView]
  rfl

/-- **Robustness is preserved by the redirection with the same parameter.** The local view
is unchanged, so the local distance to acceptance is unchanged; only the proximity parameter
changes. -/
theorem repRestrictPCPPVerifier_robustSoundnessProb {Lbig : PCP.BGHSV04.PairLanguage X n 1}
    {δ s δ' ρ s' : ℝ} (hK : 0 < K)
    (V : PCP.BGHSV04.PCPPVerifier X n proofLen 1 queryCount Rand Lbig δ s)
    (f : X' → X) (L' : PCP.BGHSV04.PairLanguage X' K 1)
    (hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y → Lbig (f x') (repEncode y))
    (hfar : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), PCP.BGHSV04.IsFarFromLanguage L' x' y δ' →
      PCP.BGHSV04.IsFarFromLanguage Lbig (f x') (repEncode y) δ)
    (hV : V.RobustSoundnessProb ρ s') :
    (repRestrictPCPPVerifier hK V f L' hcomp hfar).RobustSoundnessProb ρ s' := by
  intro x' y hy π
  have hcongr : ∀ R : Rand,
      (repRestrictPCPPVerifier hK V f L' hcomp hfar).localDistToAccept x'
          (PCP.BGHSV04.combineProof y π) R ≤ ρ →
        V.localDistToAccept (f x') (PCP.BGHSV04.combineProof (repEncode (n := n) y) π) R ≤ ρ := by
    intro R hR
    rwa [repRestrictPCPPVerifier_localDistToAccept] at hR
  exact (Probability.eventProb_mono hcongr).trans (hV (f x') _ (hfar x' y hy) _)

/-- The redirected verifier's decision predicate is the original verifier's, read at a relabelled
explicit input — so a circuit presentation of the one is a circuit presentation of the other. -/
theorem repRestrict_decisionPresented {B : ℕ → ℕ}
    {Lbig : PCP.BGHSV04.PairLanguage X n 1} {δ s δ' : ℝ}
    (hK : 0 < K) (V : PCP.BGHSV04.PCPPVerifier X n proofLen 1 queryCount Rand Lbig δ s)
    (f : X' → X) (L' : PCP.BGHSV04.PairLanguage X' K 1)
    (hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y → Lbig (f x') (repEncode y))
    (hfar : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), PCP.BGHSV04.IsFarFromLanguage L' x' y δ' →
      PCP.BGHSV04.IsFarFromLanguage Lbig (f x') (repEncode y) δ)
    (h : CircuitPresentedWithin B (X × Rand) queryCount (PCP.BGHSV04.compositionInnerLang V)) :
    CircuitPresentedWithin B (X' × Rand) queryCount
      (PCP.BGHSV04.compositionInnerLang (repRestrictPCPPVerifier hK V f L' hcomp hfar)) :=
  h.comp fun p : X' × Rand => (f p.1, p.2)

/-! ## The specialization to `repLift` -/

/-- **A robust PCPP for `repLift n L'` is a robust PCPP for `L'`, at the same proximity,
robustness, query count and randomness, when `K ∣ n`.**

This is the repetition-code counterpart of
`PCP.BGHSV05.exists_restrict_presentedRobustVerifierSpec`. There the `K`-bit word is padded with
unconstrained coordinates and the proximity parameter is divided by the presentation constant
`cIn`; here it is repetition-coded and the proximity parameter is unchanged, because `K ∣ n`
makes the code exactly distance-preserving. -/
theorem exists_repRestrict_presentedRobustVerifierSpec {c : ℕ} {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (hK : 0 < K) (hKn : K ≤ n) (hdvd : K ∣ n) {δ₂ s ρ : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X' n proofLen 1 queryCount Rand (repLift n L') δ₂ s)
    (hrob : V.RobustSoundnessProb ρ s)
    (hdec : CircuitPresentedWithin (decisionBudget c) (X' × Rand) queryCount
      (PCP.BGHSV04.compositionInnerLang V)) :
    Nonempty (PresentedRobustVerifierSpec c X' K proofLen queryCount Rand L' δ₂ s ρ 1 1) := by
  have hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y →
      repLift n L' x' (repEncode y) := fun x' y hy => repLift_repEncode x' y hy
  have hfarH : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1),
      PCP.BGHSV04.IsFarFromLanguage L' x' y δ₂ →
        PCP.BGHSV04.IsFarFromLanguage (repLift n L') x' (repEncode y) δ₂ :=
    fun _ _ hy => isFarFromLanguage_repLift hK hKn hdvd hy
  exact ⟨⟨⟨⟨repRestrictPCPPVerifier hK V id L' hcomp hfarH⟩,
    repRestrictPCPPVerifier_robustSoundnessProb hK V id L' hcomp hfarH hrob⟩,
    repRestrict_decisionPresented hK V id L' hcomp hfarH hdec⟩⟩

/-- The same for an arbitrary length `n ≥ K`, where the code costs the factor `2` in proximity and
nothing more. -/
theorem exists_repRestrict_presentedRobustVerifierSpec_half {c : ℕ}
    {L' : PCP.BGHSV04.PairLanguage X' K 1} (hK : 0 < K) (hKn : K ≤ n) {δ₂ s ρ : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X' n proofLen 1 queryCount Rand (repLift n L') δ₂ s)
    (hrob : V.RobustSoundnessProb ρ s)
    (hdec : CircuitPresentedWithin (decisionBudget c) (X' × Rand) queryCount
      (PCP.BGHSV04.compositionInnerLang V)) :
    Nonempty (PresentedRobustVerifierSpec c X' K proofLen queryCount Rand L' (2 * δ₂) s ρ 1 1) := by
  have hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y →
      repLift n L' x' (repEncode y) := fun x' y hy => repLift_repEncode x' y hy
  have hfarH : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1),
      PCP.BGHSV04.IsFarFromLanguage L' x' y (2 * δ₂) →
        PCP.BGHSV04.IsFarFromLanguage (repLift n L') x' (repEncode y) δ₂ := by
    intro x' y hy
    have h := isFarFromLanguage_repLift_half (n := n) hK hKn hy
    refine isFarFromLanguage_mono h ?_
    linarith
  exact ⟨⟨⟨⟨repRestrictPCPPVerifier hK V id L' hcomp hfarH⟩,
    repRestrictPCPPVerifier_robustSoundnessProb hK V id L' hcomp hfarH hrob⟩,
    repRestrict_decisionPresented hK V id L' hcomp hfarH hdec⟩⟩

/-! ## The code's own consistency checks -/

/-- The two-bit equality check the code imposes on a coordinate and its source. -/
def repEqPred : (Fin 2 → Bool) → Bool := fun b => decide (b 0 = b 1)

/-- The coordinate constrained by the `j`-th code check: `K + j` when `K + j < n`, and `K`
otherwise, so that the selector `repSel` is injective for *every* `j`, as the conjunction of checks
requires. -/
def repCheckHi (K n j : ℕ) : ℕ := if K + j < n then K + j else K

theorem repCheckHi_lt {K n : ℕ} (hlt : K < n) (j : ℕ) : repCheckHi K n j < n := by
  unfold repCheckHi; split_ifs <;> omega

theorem le_repCheckHi {K n : ℕ} (j : ℕ) : K ≤ repCheckHi K n j := by
  unfold repCheckHi; split_ifs <;> omega

theorem repCheckHi_eq {K n j : ℕ} (h : K + j < n) : repCheckHi K n j = K + j := by
  simp [repCheckHi, h]

/-- The `j`-th code check reads a coordinate and the source coordinate it copies. -/
def repSel {K n : ℕ} (hK : 0 < K) (hlt : K < n) (j : ℕ) : Fin 2 → Fin n := fun i =>
  if i = 0 then ⟨repCheckHi K n j, repCheckHi_lt hlt j⟩
  else ⟨repCheckHi K n j % K, lt_trans (Nat.mod_lt _ hK) hlt⟩

theorem repSel_zero {K n : ℕ} (hK : 0 < K) (hlt : K < n) (j : ℕ) :
    (repSel hK hlt j 0 : ℕ) = repCheckHi K n j := rfl

theorem repSel_one {K n : ℕ} (hK : 0 < K) (hlt : K < n) (j : ℕ) :
    (repSel hK hlt j 1 : ℕ) = repCheckHi K n j % K := rfl

/-- A map out of `Fin 2` is injective as soon as it separates the two points. -/
theorem injective_of_ne_fin_two {α : Type*} {f : Fin 2 → α} (h : f 0 ≠ f 1) :
    Function.Injective f := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem repSel_injective {K n : ℕ} (hK : 0 < K) (hlt : K < n) (j : ℕ) :
    Function.Injective (repSel hK hlt j) := by
  refine injective_of_ne_fin_two ?_
  intro hEq
  have h : repCheckHi K n j = repCheckHi K n j % K := by
    have := congrArg Fin.val hEq
    rwa [repSel_zero, repSel_one] at this
  have h1 : repCheckHi K n j % K < K := Nat.mod_lt _ hK
  have h2 : K ≤ repCheckHi K n j := le_repCheckHi j
  omega

/-! ## The composite program -/

/-- **The composite straight-line program**: the language's own circuit, widened to the `n` code
coordinates, with the code's `n - K` consistency checks conjoined one at a time. -/
def repChain {K n gates : ℕ} (C : Circuit K) (hnum : C.numVars = K + gates) (hK : 0 < K)
    (hlt : K < n) : ℕ → RawProgram n
  | 0 => widenProgram C hnum n (le_of_lt hlt)
  | m + 1 => conjStep (by norm_num) (repChain C hnum hK hlt m) repEqPred (repSel_injective hK hlt m)

theorem repChain_numGates {K n gates : ℕ} (C : Circuit K) (hnum : C.numVars = K + gates)
    (hK : 0 < K) (hlt : K < n) (m : ℕ) :
    (repChain C hnum hK hlt m).numGates = gates + m * 22 := by
  induction m with
  | zero => show gates = _; omega
  | succ m ih => rw [repChain, conjStep_numGates, ih]; norm_num; ring

theorem repChain_val_out {K n gates : ℕ} (C : Circuit K) (hnum : C.numVars = K + gates)
    (hK : 0 < K) (hlt : K < n) (z : Fin n → Bool) (m : ℕ) :
    (repChain C hnum hK hlt m).val z (repChain C hnum hK hlt m).out =
      (C.value (fun i : Fin K => z (Fin.castLE (le_of_lt hlt) i)) C.output &&
        allChecks (fun _ => repEqPred) (repSel hK hlt) z m) := by
  induction m with
  | zero =>
      show (widenProgram C hnum n (le_of_lt hlt)).val z
        (widenProgram C hnum n (le_of_lt hlt)).out = _
      rw [widenProgram_val_out]
      simp [allChecks]
  | succ m ih => rw [repChain, conjStep_val_out, ih, allChecks, Bool.and_assoc]

/-! ## The code's checks, read back -/

theorem eq_iff_eq_one_fin_two (u v : Fin (2 ^ 1)) : (u = 1 ↔ v = 1) ↔ u = v := by
  have hu : (u : ℕ) < 2 := by simpa using u.2
  have hv : (v : ℕ) < 2 := by simpa using v.2
  have hone : ((1 : Fin (2 ^ 1)) : ℕ) = 1 := rfl
  constructor
  · intro h
    by_cases hu1 : u = 1
    · rw [hu1, h.mp hu1]
    · have hv1 : ¬ v = 1 := fun hh => hu1 (h.mpr hh)
      have hu' : (u : ℕ) ≠ 1 := fun hh => hu1 (Fin.ext (by rw [hh, hone]))
      have hv' : (v : ℕ) ≠ 1 := fun hh => hv1 (Fin.ext (by rw [hh, hone]))
      exact Fin.ext (by omega)
  · rintro rfl; exact Iff.rfl

theorem repEqPred_iff {K n : ℕ} (hK : 0 < K) (hlt : K < n) (y : PCP.BGHSV04.ImplicitInput n 1)
    (j : ℕ) :
    repEqPred (fun i => decide (y (repSel hK hlt j i) = 1)) = true ↔
      y (repSel hK hlt j 0) = y (repSel hK hlt j 1) := by
  rw [repEqPred]
  simp only [decide_eq_true_eq, decide_eq_decide]
  exact eq_iff_eq_one_fin_two _ _

/-- **The conjunction of the code's checks is exactly the repetition condition.** -/
theorem repChecks_iff {K n : ℕ} (hK : 0 < K) (hlt : K < n) (y : PCP.BGHSV04.ImplicitInput n 1) :
    (∀ j, j < n - K → repEqPred (fun i => decide (y (repSel hK hlt j i) = 1)) = true) ↔
      ∀ v : Fin n, y v = y (Fin.castLE (le_of_lt hlt) (repSourceIdx hK v)) := by
  constructor
  · intro h v
    by_cases hv : (v : ℕ) < K
    · exact congrArg y (Fin.ext (Nat.mod_eq_of_lt hv).symm)
    · have hj : (v : ℕ) - K < n - K := by have := v.2; omega
      have hhi : repCheckHi K n ((v : ℕ) - K) = (v : ℕ) := by
        rw [repCheckHi_eq (by have := v.2; omega)]; omega
      have hEq := (repEqPred_iff hK hlt y _).1 (h _ hj)
      have h0 : repSel hK hlt ((v : ℕ) - K) 0 = v := Fin.ext (by rw [repSel_zero, hhi])
      have h1 : repSel hK hlt ((v : ℕ) - K) 1 =
          Fin.castLE (le_of_lt hlt) (repSourceIdx hK v) := Fin.ext (by rw [repSel_one, hhi]; rfl)
      rwa [h0, h1] at hEq
  · intro h j hj
    refine (repEqPred_iff hK hlt y j).2 ?_
    have hhi : repCheckHi K n j = K + j := repCheckHi_eq (by omega)
    have h1 : repSel hK hlt j 1 =
        Fin.castLE (le_of_lt hlt) (repSourceIdx hK (repSel hK hlt j 0)) :=
      Fin.ext (by simp [repSourceIdx, repSel_one, repSel_zero])
    rw [h1]
    exact h _

/-! ## Presenting `repLift` as Circuit Value -/

/-- **The circuit presentation of `repLift n L`**, with `gates + (n-K)·22` gates, built from a
presentation `P` of `L` with `gates` gates (`repChain`). -/
def repPresentation {X : Type} {K n gates : ℕ} {L : PCP.BGHSV04.PairLanguage X K 1}
    (P : CircuitPresentation X K gates L) (hK : 0 < K) (hlt : K < n) :
    CircuitPresentation X n (gates + (n - K) * 22) (repLift n L) where
  circuit := fun x => (repChain (P.circuit x) (P.numVars_eq x) hK hlt (n - K)).toCircuit
  numVars_eq := fun x => by
    show n + (repChain (P.circuit x) (P.numVars_eq x) hK hlt (n - K)).numGates = _
    rw [repChain_numGates]
  decides := fun x y => by
    rw [RawProgram.satByInput_toCircuit, repChain_val_out, Bool.and_eq_true,
      allChecks_eq_true, repChecks_iff hK hlt, repLift_iff hK (le_of_lt hlt)]
    exact and_comm.trans (and_congr_left' (P.decides x _))

/-- **A repetition length equal to the implicit-input length needs no checks at all**: the code is
then the identity, so the sibling is the language itself. -/
theorem repLift_self {X : Type} {K : ℕ} (hK : 0 < K) (L : PCP.BGHSV04.PairLanguage X K 1) (x : X)
    (y : PCP.BGHSV04.ImplicitInput K 1) : repLift K L x y ↔ L x y := by
  rw [repLift_iff hK le_rfl]
  have hself : ∀ v : Fin K, Fin.castLE (le_refl K) (repSourceIdx hK v) = v :=
    fun v => Fin.ext (Nat.mod_eq_of_lt v.2)
  constructor
  · rintro ⟨-, h⟩
    have : (fun i : Fin K => y (Fin.castLE (le_refl K) i)) = y := by
      funext i; exact congrArg y (Fin.ext rfl)
    rwa [this] at h
  · intro h
    refine ⟨fun v => congrArg y (hself v).symm, ?_⟩
    have : (fun i : Fin K => y (Fin.castLE (le_refl K) i)) = y := by
      funext i; exact congrArg y (Fin.ext rfl)
    rwa [this]

/-- **The repetition-coded version of a circuit-presented language is linearly presented with a
universal constant.** There is `c₀ > 0` (in fact `23`) such that for every `L` with a circuit
presentation of `gates` gates, `K ≤ gates ≤ n`, the language `repLift n L` satisfies
`LinearCircuitPresented c₀`.

By `repLift_iff`, `repLift n L` is decided on the `n` input wires by the conjunction of

* the `n - K` code checks `z j = z (j % K)`, each a two-bit predicate spliced in as its DNF plus
  one `∧` gate, `22` gates apiece, and
* the presenting circuit of `L`, whose `gates ≤ n` gates are re-indexed (`widenProgram`) to sit
  after the `n` input wires; its input references are unchanged, since `L`'s input wires are the
  first `K` of the code's coordinates.

So the result has at most `23·n` gates on `n` input wires, and the constant does not depend on
the size of `L`'s own circuit; this is what removes the padded presentation's factor `K/gates`. -/
theorem exists_repLift_linearCircuitPresented :
    ∃ c₀ : ℕ, 0 < c₀ ∧
      ∀ (X : Type) (K n gates : ℕ) (L : PCP.BGHSV04.PairLanguage X K 1),
        0 < K → K ≤ gates → gates ≤ n → Nonempty (CircuitPresentation X K gates L) →
          LinearCircuitPresented c₀ X n (repLift n L) := by
  refine ⟨23, by norm_num, ?_⟩
  rintro X K n gates L hK hKg hgn ⟨P⟩
  rcases eq_or_lt_of_le (le_trans hKg hgn) with hEq | hlt
  · subst hEq
    refine ⟨gates, hKg, by omega, ⟨?_⟩⟩
    exact
      { circuit := P.circuit
        numVars_eq := P.numVars_eq
        decides := fun x y => (repLift_self hK L x y).trans (P.decides x y) }
  · exact ⟨gates + (n - K) * 22, by omega, by omega, ⟨repPresentation P hK hlt⟩⟩

/-- If `L'` is linearly presented with constant `cIn`, then `repLift (cIn·K) L'` is linearly
presented with some constant `c₀ > 0`. The length `cIn·K` is the circuit size
`PCP.BGHSV05.exists_canonicalPad` normalizes to, and a multiple of `K`, so the code is exactly
distance-preserving there. -/
theorem repLift_linearCircuitPresented_canonical {cIn : ℕ} {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (hK : 0 < K) (hpres : LinearCircuitPresented cIn X' K L') :
    ∃ c₀ : ℕ, 0 < c₀ ∧ LinearCircuitPresented c₀ X' (cIn * K) (repLift (cIn * K) L') := by
  obtain ⟨c₀, hc₀, hbridge⟩ := exists_repLift_linearCircuitPresented
  obtain ⟨pad, hpad, ⟨P⟩⟩ := exists_canonicalPad hK hpres
  obtain ⟨gates, hKg, hgc, -⟩ := hpres
  refine ⟨c₀, hc₀, hbridge X' K (cIn * K) (cIn * K) L' hK (le_trans hKg hgc) le_rfl ⟨?_⟩⟩
  exact hpad ▸ P

/-- A linear presentation has a positive constant. -/
theorem pos_of_linearCircuitPresented {cIn : ℕ} {L' : PCP.BGHSV04.PairLanguage X' K 1} (hK : 0 < K)
    (hpres : LinearCircuitPresented cIn X' K L') : 0 < cIn := by
  obtain ⟨gates, hKg, hgc, -⟩ := hpres
  rcases Nat.eq_zero_or_pos cIn with h | h
  · subst h; rw [Nat.zero_mul] at hgc; omega
  · exact h

/-- **Both normalizations at once.** If `L'` is linearly presented, there are `c₀ > 0` and a
length `n` with `K ≤ n`, `K ∣ n`, and a circuit presentation of `repLift n L'` with exactly `c₀·n`
gates. `exists_canonicalPad` is applied twice: once to put `L'` at exactly `cIn·K` gates, which
makes the repetition length a multiple of `K` and hence the code exactly distance-preserving, and
once more to put the presentation of `repLift n L'` at exactly `c₀·n` gates, so that the Main
Construct is run at one instance size determined by `K`. -/
theorem exists_canonical_repLift_presentation {cIn : ℕ} {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (hK : 0 < K) (hpres : LinearCircuitPresented cIn X' K L') :
    ∃ c₀ n pad : ℕ, 0 < c₀ ∧ K ≤ n ∧ K ∣ n ∧ n + pad = c₀ * n ∧
      Nonempty (CircuitPresentation X' n (n + pad) (repLift n L')) := by
  have hcIn : 0 < cIn := pos_of_linearCircuitPresented hK hpres
  obtain ⟨c₀, hc₀, hrep⟩ := repLift_linearCircuitPresented_canonical hK hpres
  obtain ⟨pad, hpad, hP⟩ := exists_canonicalPad (Nat.mul_pos hcIn hK) hrep
  exact ⟨c₀, cIn * K, pad, hc₀, Nat.le_mul_of_pos_left K hcIn,
    ⟨cIn, Nat.mul_comm cIn K⟩, hpad, hP⟩

/-- **One composition level, with proximity loss only the universal `1/c₀`.**

The `K`-bit word is repetition-coded onto `n` coordinates (no loss, `K ∣ n`); `repLift n L'` is
presented as Circuit Value on `n + pad` coordinates with `n + pad ≤ c₀·n` (loss `1/c₀`, with `c₀`
the *universal* constant of `exists_repLift_linearCircuitPresented`, not the constant of the
language's own presentation); and a robust Circuit-Value verifier at proximity `δ₂/c₀` with a
decision circuit is read back through both presentations, giving a
`PresentedRobustVerifierSpec` for `L'` at proximity `δ₂` with the same robustness, query count and
randomness.

Compare `PCP.BGHSV05.exists_restrict_presentedRobustVerifierSpec`, whose loss `1/cIn` is the
language's own presentation ratio and therefore grows with the decision circuit size. -/
theorem exists_repetition_presentedRobustVerifierSpec {c₀ pad : ℕ}
    {L' : PCP.BGHSV04.PairLanguage X' K 1} (hK : 0 < K) (hKn : K ≤ n) (hdvd : K ∣ n)
    (hgc : n + pad ≤ c₀ * n) (P : CircuitPresentation X' n (n + pad) (repLift n L'))
    {δ₂ s ρ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (V : PCP.BGHSV04.PCPPVerifier (PCP.BGHSV04.CircuitValueInput (n + pad)) (n + pad) proofLen 1 queryCount
      Rand (PCP.BGHSV04.circuitValueLanguage (n + pad)) (δ₂ / c₀) s)
    (hrob : V.RobustSoundnessProb ρ s) (hdec : DecisionPresented c₀ V) :
    Nonempty (PresentedRobustVerifierSpec c₀ X' K (pad + proofLen) queryCount Rand L'
      δ₂ s ρ 1 1) := by
  obtain ⟨spec⟩ := exists_restrict_presentedRobustVerifierSpec P (lt_of_lt_of_le hK hKn) hgc hδ₂
    V hrob hdec
  exact exists_repRestrict_presentedRobustVerifierSpec hK hKn hdvd
    spec.toSpec.toPCPPVerifier spec.robust spec.decisionPresented

/-! ## Uniformity in the statement length

`exists_canonical_repLift_presentation` chooses the universal constant and the repetition length
anew for each instance. `RobustInnerFamily` needs the proof length, query count and randomness of
the verifier at each level to be functions of `bound` alone, so the Circuit-Value instance the Main
Construct is run at must have a prescribed size. The two lemmas here fix it: the repetition length
is `cIn·K` and the circuit size is `c₀·(cIn·K)`, with `c₀` the universal constant of
`exists_repLift_linearCircuitPresented`, quantified before the instances. -/

/-- `N + (c₀-1)·N = c₀·N` for `0 < c₀`: padding to `c₀·N` gates adds exactly `(c₀-1)·N`. -/
theorem add_pred_mul_self {c₀ N : ℕ} (hc₀ : 0 < c₀) : N + (c₀ - 1) * N = c₀ * N := by
  cases c₀ with
  | zero => omega
  | succ c => simp [Nat.succ_mul, Nat.add_comm]

/-- **The canonical repetition presentation, uniformly in the instance.** There is one `c₀ > 0`
such that every `L` linearly presented with constant `cIn` (and `0 < K`) has `repLift (cIn·K) L`
presented with exactly `c₀·(cIn·K)` gates. -/
theorem exists_uniform_canonical_repLift_presentation :
    ∃ c₀ : ℕ, 0 < c₀ ∧
      ∀ (X : Type) (K cIn : ℕ) (L : PCP.BGHSV04.PairLanguage X K 1), 0 < K →
        LinearCircuitPresented cIn X K L →
          Nonempty (CircuitPresentation X (cIn * K)
            (cIn * K + (c₀ - 1) * (cIn * K)) (repLift (cIn * K) L)) := by
  obtain ⟨c₀, hc₀, hbridge⟩ := exists_repLift_linearCircuitPresented
  refine ⟨c₀, hc₀, fun X K cIn L hK hpres => ?_⟩
  have hcIn : 0 < cIn := pos_of_linearCircuitPresented hK hpres
  obtain ⟨gates, hKg, hgc, hP⟩ := hpres
  have hlin : LinearCircuitPresented c₀ X (cIn * K) (repLift (cIn * K) L) :=
    hbridge X K (cIn * K) gates L hK hKg hgc hP
  obtain ⟨pad, hpad, hQ⟩ := exists_canonicalPad (Nat.mul_pos hcIn hK) hlin
  have hEq : cIn * K + (c₀ - 1) * (cIn * K) = cIn * K + pad := by
    rw [add_pred_mul_self hc₀]; omega
  exact hEq ▸ hQ

/-- **One composition level through the repetition-coded presentation, at an instance size fixed
by `K`.**

`exists_repetition_presentedRobustVerifierSpec` with the repetition length and the circuit size
instantiated at the canonical values of `exists_uniform_canonical_repLift_presentation`. The
resulting proof length `(c₀-1)·(cIn·K) + proofLen`, the query count and the randomness are then
determined by `K` and the given verifier, as `RobustInnerFamily` asks of `ℓIn`, `d` and `rIn`. -/
theorem exists_uniform_repetition_presentedRobustVerifierSpec {c₀ cIn : ℕ}
    {L' : PCP.BGHSV04.PairLanguage X' K 1} (hK : 0 < K) (hc₀ : 0 < c₀) (hcIn : 0 < cIn)
    (P : CircuitPresentation X' (cIn * K) (cIn * K + (c₀ - 1) * (cIn * K)) (repLift (cIn * K) L'))
    {δ₂ s ρ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (V : PCP.BGHSV04.PCPPVerifier (PCP.BGHSV04.CircuitValueInput (cIn * K + (c₀ - 1) * (cIn * K)))
      (cIn * K + (c₀ - 1) * (cIn * K)) proofLen 1 queryCount Rand
      (PCP.BGHSV04.circuitValueLanguage (cIn * K + (c₀ - 1) * (cIn * K))) (δ₂ / c₀) s)
    (hrob : V.RobustSoundnessProb ρ s) (hdec : DecisionPresented c₀ V) :
    Nonempty (PresentedRobustVerifierSpec c₀ X' K ((c₀ - 1) * (cIn * K) + proofLen) queryCount
      Rand L' δ₂ s ρ 1 1) :=
  exists_repetition_presentedRobustVerifierSpec hK (Nat.le_mul_of_pos_left K hcIn)
    ⟨cIn, Nat.mul_comm cIn K⟩ (le_of_eq (add_pred_mul_self hc₀)) P hδ₂ V hrob hdec

/-! ## The size hypothesis at the repetition-coded presentation -/

/-- **The hypothesis `k² ≤ N` fails at the repetition-coded presentation beyond `c₀`.**

`generalMainConstruct_size_hypothesis_false_of_dilutedProximity` refutes the size hypothesis of the
Main Construct from `k² ≤ N` together with `δ ≤ k/N`, where `k` is the input-wire count of the
presenting circuit and `N` its size. For a repetition-coded instance `k = n` and `N ≤ c₀·n`, so
`k² ≤ N` forces `n ≤ c₀`: that refutation applies to no instance beyond the universal constant. -/
theorem repetition_le_of_sq_le {c₀ n N : ℕ} (hn : 0 < n) (hN : N ≤ c₀ * n) (hsq : n * n ≤ N) :
    n ≤ c₀ := by
  have h : n * n ≤ c₀ * n := le_trans hsq hN
  exact Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using h) hn

/-- **The proximity parameter is not capped by `k/N` either.** At the repetition-coded instance
the input wires are all `n` coordinates and `n ≤ N ≤ c₀·n`, so `k/N ≥ 1/c₀`, a constant. -/
theorem one_div_le_repetition_ratio {c₀ n N : ℕ} (hn : 0 < n) (hN : N ≤ c₀ * n) (hnN : n ≤ N) :
    (1 : ℝ) / (c₀ : ℝ) ≤ (n : ℝ) / (N : ℝ) :=
  one_div_le_div_of_le_mul hn hnN hN

/-- **The Main Construct's size hypothesis holds at the repetition-coded proximity for large `N`.**
If `(m^{c·m}/(γ·δ₂/c₀)^p)^m ≤ N`, then `N^{1/m} ≥ m^{c·m}/(γ·δ₂/c₀)^p`.

The proximity parameter the Main Construct is run at is `δ₂/c₀` with `c₀` universal, so the
threshold does not depend on the instance and every large enough `N` meets it, unlike the diluted
presentation, where the proximity shrinks like `k/N` and no `N` meets the threshold. -/
theorem repetition_size_hypothesis_of_le {N m c p c₀ : ℕ} {γ δ₂ : ℝ} (hm : 1 ≤ m) (hγ0 : 0 < γ)
    (hδ0 : 0 < δ₂) (hc₀ : 0 < c₀)
    (hN : (Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ p) ^ m ≤ (N : ℝ)) :
    Real.rpow (N : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ p := by
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  exact generalMainConstruct_size_hypothesis_of_le hm hγ0 (by positivity) hN

end

end
end PCP.BGHSV05
