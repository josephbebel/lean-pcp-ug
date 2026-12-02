import Hardness.FourToOne.Inner.TripledPacket
import Hardness.FourToOne.Prelim.Grassmann

/-!
# The low-rank Grassmann graph (TR26-179, Section 6.2)

This file formalizes Section 6.2 of TR26-179 ("On the Hardness of 4-to-1 Games with Perfect
Completeness") up to Definition 6.22: the Hadamard construction (§6.2.1), mixed-type advice
sequences (§6.2.2), the zoom-out probabilities (§6.2.3, Propositions 6.19 and 6.20 and Corollary
6.21) and the mixed-type Grassmann graph `MGr_J(ℰ',ℓ,s)` (§6.2.4), the low-rank Grassmann graph
of the paper's reference [Gol23]. Propositions 6.23 and 6.24 and Lemma 6.25 (§6.2.5) are in
`Hardness.FourToOne.Inner.LowRankExtension`, because their proofs use the fixed-mass code theory
of `Hardness.FourToOne.Inner.SaturatedCodes`, which imports this file; the two definitions
Lemma 6.25 is phrased with (`restrictFunctional`, `PacketTable`) are here.

## Representation

Everything is stated in the tensor encoding of `Hardness.FourToOne.Inner.TripledPacket`:
`𝔽₂^ι ⊗ 𝔽₂^ι` is `F2Vec (ι × ι)` with `x ⊗ y = tensorOf x y`, `𝒱(ℰ')` is `packetSpace Es`, and
the `j`-th summand is the image of `block j`.

The paper's `𝔽₂^ℓ` is `F2Vec (Fin ℓ)`, and the paper's 1-based index `u_b` (`b ∈ [ℓ]`) is the
0-based `u b` with `b : Fin ℓ`; the reversal `ℓ - b` of Definition 6.10 is therefore `Fin.rev`.

A mixed-type advice sequence (Definition 6.13) is represented by the non-dependent structure
`MixedAdvice ι t ℓ q`, which stores both an `ℓ`-tuple of tensors and a `q`-tuple of vectors at
every index `j ∈ [t]`; the predicate `IsAdvice J Es` then says that the non-critical indices carry
only tensors (supported on `E'_j × E'_j`), the critical indices `c ∈ J` carry only vectors
(supported on `E'_c`), and the unused component is zero. Keeping the type independent of `J`
makes `Fintype` (hence uniform sampling over `𝒜_J(ℰ',ℓ,s)`) available, and forcing the unused
component to vanish gives the resulting `Finset` exactly the cardinality of the paper's
collection.

The length `q` of the vector part is a separate type parameter rather than being computed as
`advLength ℓ s = 2s(2^ℓ-1)`. Definition 6.16's sub-advice has parameters `(q₀, 2^{ℓ-q₀}s)`, and
Proposition 6.20 instantiates `q₀ = ℓ-1`, where `2^{ℓ-(ℓ-1)} * s` is only propositionally equal
to `2 * s`; a separate parameter avoids dependent casts.

## Main results

* `card_filter_Had_eq_one_pos`, `tensorRank_Lvec`: the counting fact and the rank statement of
  Remark 6.12.
* `Mspan_lowSpace`: Proposition 6.17.
* `abs_condProb_Mvec_sub_half_le`: Proposition 6.19.
* `abs_condProb_Mspan_succ_sub_le`, `abs_condProb_sigmaAdv_le_sub_le`: Proposition 6.20.
* `condProb_sigmaAdv_le_pow_bounds`, `condProb_sigmaAdv_le_bounds`: Corollary 6.21.
* `MGr.finrank_eq`: the vertices of `MGr_J(ℰ',ℓ,s)` are `ℓ`-dimensional (Definition 6.22).

The uniformity claim the paper asserts without argument (conditioned on `σ(𝒜_{[q₀]})`, the
law of `σ(𝒜)` is uniform on the vertices of `MGr_J` above it) is
`condProb_satAdvice_prefixSpan_eq` in `Hardness.FourToOne.Inner.SaturatedCodes`.

## Note on hypotheses

Propositions 6.19, 6.20 and Corollary 6.21 assume `IsAdvice J Es A'` for the conditioning
sub-advice. The paper quantifies over `𝒜' ∈ 𝒜_J(ℰ', q₀, 2^{ℓ-q₀}s)`, and without this hypothesis
the conditioning event can be empty, in which case `condProb` is `0` by convention and all three
conclusions fail. The paper's hypotheses `0 < s`, `J ≠ [t]` and `E'_j ≠ ∅` are not needed for
those three statements and are omitted.
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Games FourToOne.Outer FourToOne.Middle

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Finite-set probabilities

Section 6.2 samples uniformly from explicit finite collections of advice sequences and of
subspaces, and always conditions on an event. We use plain counting rather than an `FDist`, so
that statements need no nonemptiness hypothesis (`x / 0 = 0`). -/

/-- The probability of `E` under the uniform distribution on the finite set `S`, with the
convention that it is `0` when `S` is empty. -/
def finsetProb {α : Type*} (S : Finset α) (E : α → Prop) : ℝ := by
  classical
  exact ((S.filter E).card : ℝ) / (S.card : ℝ)

/-- The conditional probability `P[E | C]` under the uniform distribution on the finite set `S`,
with the convention that it is `0` when `C` has probability `0`. -/
def condProb {α : Type*} (S : Finset α) (C E : α → Prop) : ℝ := by
  classical
  exact finsetProb (S.filter C) E

theorem finsetProb_nonneg {α : Type*} (S : Finset α) (E : α → Prop) : 0 ≤ finsetProb S E := by
  classical
  unfold finsetProb
  positivity

theorem condProb_nonneg {α : Type*} (S : Finset α) (C E : α → Prop) : 0 ≤ condProb S C E :=
  finsetProb_nonneg _ _

/-- `finsetProb` unfolded against a given `Decidable` instance. `finsetProb` elaborates its filter
with `Classical.propDecidable` (it quantifies over an arbitrary `E : α → Prop`), so a goal stated
with another instance does not match it syntactically; rewrite with this lemma rather than
`unfold`. -/
theorem finsetProb_eq_card_div {α : Type*} (S : Finset α) (E : α → Prop) [DecidablePred E] :
    finsetProb S E = ((S.filter E).card : ℝ) / (S.card : ℝ) := by
  unfold finsetProb
  congr! 3
  exact Finset.filter_congr_decidable S E _

/-- `condProb S C E` is `finsetProb` on the conditioned set. -/
theorem condProb_eq_finsetProb {α : Type*} (S : Finset α) (C E : α → Prop) [DecidablePred C] :
    condProb S C E = finsetProb (S.filter C) E := by
  unfold condProb
  congr! 2

/-! ## Definition 6.10: bits and the Hadamard pairing -/

/-- **Definition 6.10 of TR26-179**: `Bit_ℓ(i, b)`, the mod-2 remainder of the integer
`⌊i · 2^{-b}⌋`.  The subscript `ℓ` of the paper does not influence the value, so it is dropped;
for `i < 2^ℓ` the sequence `(Bit(i, ℓ-1), …, Bit(i, 0))` is the length-`ℓ` binary representation
of `i` with the most significant bit first. -/
def Bit (i b : ℕ) : ZMod 2 := ((i / 2 ^ b : ℕ) : ZMod 2)

theorem Bit_of_lt {i b : ℕ} (h : i < 2 ^ b) : Bit i b = 0 := by
  simp [Bit, Nat.div_eq_of_lt h]

@[simp] theorem Bit_zero_left (b : ℕ) : Bit 0 b = 0 := by simp [Bit]

/-- **Definition 6.10 of TR26-179**: `Had_ℓ(u, i) = ∑_{b=1}^{ℓ} u_b · Bit_ℓ(i, ℓ-b)`, the inner
product of `u ∈ 𝔽₂^ℓ` with the length-`ℓ` binary representation of `i`.  The paper's 1-based index
`b` corresponds to the 0-based `b : Fin ℓ`, and the paper's `ℓ - b` is `Fin.rev b`. -/
def Had (ℓ : ℕ) (u : F2Vec (Fin ℓ)) (i : ℕ) : ZMod 2 :=
  ∑ b : Fin ℓ, u b * Bit i (Fin.rev b : ℕ)

@[simp] theorem Had_zero_index (ℓ : ℕ) (u : F2Vec (Fin ℓ)) : Had ℓ u 0 = 0 := by
  simp [Had]

/-- **Definition 6.10 of TR26-179**: `u ↦ Had_ℓ(u, i)` is a linear functional on `𝔽₂^ℓ`.  The
paper uses this immediately after the definition (to see that `Lvec` is linear in `u`). -/
def hadLin (ℓ i : ℕ) : F2Vec (Fin ℓ) →ₗ[ZMod 2] ZMod 2 where
  toFun u := Had ℓ u i
  map_add' u v := by
    simp only [Had, Pi.add_apply, add_mul]
    exact Finset.sum_add_distrib
  map_smul' c u := by
    simp only [Had, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

@[simp] theorem hadLin_apply (ℓ i : ℕ) (u : F2Vec (Fin ℓ)) : hadLin ℓ i u = Had ℓ u i := rfl

/-- Definition 6.10: additivity of the Hadamard pairing in `u`. -/
theorem Had_add (ℓ i : ℕ) (u v : F2Vec (Fin ℓ)) :
    Had ℓ (u + v) i = Had ℓ u i + Had ℓ v i := (hadLin ℓ i).map_add u v

/-- Definition 6.10: homogeneity of the Hadamard pairing in `u`. -/
theorem Had_smul (ℓ i : ℕ) (c : ZMod 2) (u : F2Vec (Fin ℓ)) :
    Had ℓ (c • u) i = c * Had ℓ u i := (hadLin ℓ i).map_smul c u

/-! ### The Hadamard counting fact

`Had_ℓ(u, ·) = 1` for exactly `2^{ℓ-1}` of the `i ∈ {0, …, 2^ℓ-1}`, hence (as `Had_ℓ(u,0) = 0`)
for exactly `2^{ℓ-1}` of the `i ∈ {1, …, 2^ℓ-1}`.  This is the counting input to Remark 6.12. -/

/-- The length-`ℓ` binary expansion of `i`, as a vector of `𝔽₂^ℓ` (least significant bit first,
so that `bitsOf ℓ i b = Bit i b`). -/
def bitsOf (ℓ i : ℕ) : F2Vec (Fin ℓ) := fun b => Bit i (b : ℕ)

/-- Definition 6.10 read as an inner product: `Had_ℓ(u,i) = ⟨u ∘ rev, bitsOf ℓ i⟩`. -/
theorem Had_eq_dot (ℓ : ℕ) (u : F2Vec (Fin ℓ)) (i : ℕ) :
    Had ℓ u i = ∑ c : Fin ℓ, u (Fin.rev c) * bitsOf ℓ i c := by
  rw [Had, ← Equiv.sum_comp (⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : Fin ℓ ≃ Fin ℓ)
    (fun b : Fin ℓ => u b * Bit i (Fin.rev b : ℕ))]
  refine Finset.sum_congr rfl fun c _ => ?_
  show u (Fin.rev c) * Bit i ((Fin.rev (Fin.rev c) : Fin ℓ) : ℕ)
      = u (Fin.rev c) * bitsOf ℓ i c
  rw [Fin.rev_rev]
  rfl

theorem natCast_zmod_two_eq_iff (a b : ℕ) : ((a : ZMod 2) = (b : ZMod 2)) ↔ a % 2 = b % 2 :=
  ZMod.natCast_eq_natCast_iff' a b 2

/-- Two naturals below `2^ℓ` with the same first `ℓ` binary digits are equal. -/
theorem eq_of_forall_bit_eq :
    ∀ (ℓ i j : ℕ), i < 2 ^ ℓ → j < 2 ^ ℓ → (∀ b < ℓ, i / 2 ^ b % 2 = j / 2 ^ b % 2) → i = j
  | 0, i, j, hi, hj, _ => by simpa using (by omega : i = j)
  | ℓ + 1, i, j, hi, hj, h => by
    have h0 : i % 2 = j % 2 := by simpa using h 0 (Nat.succ_pos ℓ)
    have hih : i / 2 < 2 ^ ℓ := by
      have : i < 2 * 2 ^ ℓ := by rw [pow_succ] at hi; omega
      omega
    have hjh : j / 2 < 2 ^ ℓ := by
      have : j < 2 * 2 ^ ℓ := by rw [pow_succ] at hj; omega
      omega
    have hstep : ∀ b < ℓ, (i / 2) / 2 ^ b % 2 = (j / 2) / 2 ^ b % 2 := by
      intro b hb
      have h1 := h (b + 1) (by omega)
      rw [pow_succ] at h1
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        show 2 * 2 ^ b = 2 ^ b * 2 from by ring]
      exact h1
    have hrec := eq_of_forall_bit_eq ℓ (i / 2) (j / 2) hih hjh hstep
    omega

/-- `bitsOf ℓ` is injective on `{0, …, 2^ℓ-1}`. -/
theorem bitsOf_injOn (ℓ : ℕ) :
    Set.InjOn (bitsOf ℓ) ((Finset.range (2 ^ ℓ) : Finset ℕ) : Set ℕ) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  refine eq_of_forall_bit_eq ℓ i j hi hj fun b hb => ?_
  have := congrFun hij ⟨b, hb⟩
  simpa [bitsOf, Bit, natCast_zmod_two_eq_iff] using this

theorem card_f2Vec_fin (ℓ : ℕ) : Fintype.card (F2Vec (Fin ℓ)) = 2 ^ ℓ := by
  simp [F2Vec]

/-- The image of `{0, …, 2^ℓ-1}` under the binary expansion is all of `𝔽₂^ℓ`. -/
theorem image_bitsOf (ℓ : ℕ) :
    (Finset.range (2 ^ ℓ)).image (bitsOf ℓ) = (Finset.univ : Finset (F2Vec (Fin ℓ))) := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn (bitsOf_injOn ℓ), Finset.card_range, card_f2Vec_fin]

/-- A nonzero linear functional on `𝔽₂^ℓ` takes the value `1` on exactly `2^{ℓ-1}` vectors. -/
theorem card_filter_dot_eq_one {ℓ : ℕ} (v : F2Vec (Fin ℓ)) (hv : v ≠ 0) :
    ((Finset.univ : Finset (F2Vec (Fin ℓ))).filter
      fun x => ∑ c : Fin ℓ, v c * x c = 1).card = 2 ^ (ℓ - 1) := by
  classical
  obtain ⟨c₀, hc₀⟩ : ∃ c, v c ≠ 0 := by
    by_contra hcon
    exact hv (funext fun c => by simpa using not_not.1 (fun h => hcon ⟨c, h⟩))
  have hzmod : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hzmod' : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  have hv₀ : v c₀ = 1 := hzmod _ hc₀
  set φ : F2Vec (Fin ℓ) → ZMod 2 := fun x => ∑ c : Fin ℓ, v c * x c with hφ
  set τ : F2Vec (Fin ℓ) → F2Vec (Fin ℓ) := fun x => x + stdBasis c₀ with hτ
  have hτφ : ∀ x, φ (τ x) = φ x + 1 := by
    intro x
    simp only [hφ, hτ, Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single c₀]
    · simp [stdBasis, hv₀]
    · intro b _ hb; simp [stdBasis, hb]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  have hτinv : ∀ x, τ (τ x) = x := by
    intro x
    funext b
    have hself : stdBasis c₀ b + stdBasis c₀ b = 0 := CharTwo.add_self_eq_zero _
    simp only [hτ, Pi.add_apply, add_assoc, hself, add_zero]
  set S1 := (Finset.univ : Finset (F2Vec (Fin ℓ))).filter fun x => φ x = 1 with hS1
  set S0 := (Finset.univ : Finset (F2Vec (Fin ℓ))).filter fun x => φ x = 0 with hS0
  have hbij : S0.card = S1.card := by
    refine Finset.card_bij (fun x _ => τ x) ?_ ?_ ?_
    · intro a ha
      simp only [hS1, hS0, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hτφ, ha, zero_add]
    · intro a ha b hb hab
      have := congrArg τ hab
      rwa [hτinv, hτinv] at this
    · intro b hb
      refine ⟨τ b, ?_, hτinv b⟩
      simp only [hS1, hS0, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [hτφ, hb]
      decide +kernel
  have hsplit : S1.card + S0.card = 2 ^ ℓ := by
    have hneg : (Finset.univ : Finset (F2Vec (Fin ℓ))).filter (fun x => ¬ φ x = 1) = S0 := by
      rw [hS0]
      refine Finset.filter_congr fun x _ => ?_
      exact ⟨fun h => hzmod' _ h, fun h => by rw [h]; decide +kernel⟩
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (F2Vec (Fin ℓ)))) (p := fun x => φ x = 1)
    rw [show ((Finset.univ : Finset (F2Vec (Fin ℓ))).filter fun x => ¬ φ x = 1) = S0 from hneg,
      Finset.card_univ, card_f2Vec_fin] at hc
    exact hc
  have hℓ : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · subst h; exact absurd c₀.2 (by omega)
    · exact h
  have hpow : (2 : ℕ) ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega]
    rw [pow_add, pow_one]
  omega

/-- **Definition 6.10 / Remark 6.12 of TR26-179**: for `u ≠ 0`, `Had_ℓ(u, i) = 1` for exactly
`2^{ℓ-1}` of the integers `i ∈ {0, 1, …, 2^ℓ-1}`. -/
theorem card_filter_Had_eq_one {ℓ : ℕ} (u : F2Vec (Fin ℓ)) (hu : u ≠ 0) :
    ((Finset.range (2 ^ ℓ)).filter fun i => Had ℓ u i = 1).card = 2 ^ (ℓ - 1) := by
  classical
  set v : F2Vec (Fin ℓ) := fun c => u (Fin.rev c) with hv
  have hvne : v ≠ 0 := by
    intro h
    refine hu (funext fun b => ?_)
    have := congrFun h (Fin.rev b)
    simpa [hv, Fin.rev_rev] using this
  have hfilter : ((Finset.range (2 ^ ℓ)).filter fun i => Had ℓ u i = 1).image (bitsOf ℓ)
      = (Finset.univ : Finset (F2Vec (Fin ℓ))).filter fun x => ∑ c : Fin ℓ, v c * x c = 1 := by
    have h1 : ((Finset.range (2 ^ ℓ)).filter fun i => Had ℓ u i = 1)
        = (Finset.range (2 ^ ℓ)).filter fun i => (∑ c : Fin ℓ, v c * bitsOf ℓ i c) = 1 := by
      refine Finset.filter_congr fun i _ => ?_
      rw [Had_eq_dot]
    rw [h1, ← image_bitsOf ℓ, Finset.filter_image]
  have hsub : (((Finset.range (2 ^ ℓ)).filter fun i => Had ℓ u i = 1) : Set ℕ)
      ⊆ ((Finset.range (2 ^ ℓ) : Finset ℕ) : Set ℕ) := by
    intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
    simpa using hx.1
  have hcard := congrArg Finset.card hfilter
  rw [Finset.card_image_of_injOn ((bitsOf_injOn ℓ).mono hsub)] at hcard
  rw [hcard, card_filter_dot_eq_one v hvne]

/-- **Remark 6.12 of TR26-179**, the counting input as the paper states it: for `u ≠ 0`,
`Had_ℓ(u,i) = 1` for exactly `2^{ℓ-1}` of the `i ∈ {1, 2, …, 2^ℓ-1}`. -/
theorem card_filter_Had_eq_one_pos {ℓ : ℕ} (u : F2Vec (Fin ℓ)) (hu : u ≠ 0) :
    ((Finset.Ico 1 (2 ^ ℓ)).filter fun i => Had ℓ u i = 1).card = 2 ^ (ℓ - 1) := by
  classical
  rw [← card_filter_Had_eq_one u hu]
  congr 1
  refine Finset.ext fun i => ?_
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, h1⟩, h2⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [Had_zero_index] at h2; exact absurd h2 (by decide +kernel)
    · exact hpos

/-! ## Definition 6.11: `Lvec` and `Lspan` -/

/-- The paper's `q = 2s(2^ℓ - 1)` of Definition 6.11: the number of vectors in a critical-index
advice component. -/
def advLength (ℓ s : ℕ) : ℕ := 2 * s * (2 ^ ℓ - 1)

/-- The entry of a finite sequence of vectors at a flat 0-based index, with the convention that
out-of-range indices read `0`. All indices occurring in Definition 6.11 are in range
(`advEntry_lt`), so the convention is not used there. -/
def advEntry {q : ℕ} (A : Fin q → F2Vec ι) (m : ℕ) : F2Vec ι :=
  if h : m < q then A ⟨m, h⟩ else 0

@[simp] theorem advEntry_of_lt {q m : ℕ} (A : Fin q → F2Vec ι) (h : m < q) :
    advEntry A m = A ⟨m, h⟩ := dif_pos h

/-- A truncation of a sequence reads the same entries in its range. -/
theorem advEntry_castLE {q q₁ : ℕ} (h : q₁ ≤ q) (A : Fin q → F2Vec ι) {m : ℕ} (hm : m < q₁) :
    advEntry (fun n : Fin q₁ => A (Fin.castLE h n)) m = advEntry A m := by
  rw [advEntry_of_lt _ hm, advEntry_of_lt _ (lt_of_lt_of_le hm h)]
  rfl

/-- The `i`-th block `∑_{j=1}^{s} a^{(2si+2j-1)} ⊗ a^{(2si+2j)}` of Equation (6.1). -/
def lvecBlock (s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) (i : ℕ) : F2Vec (ι × ι) :=
  ∑ j ∈ Finset.range s,
    tensorOf (advEntry A (2 * s * i + 2 * j)) (advEntry A (2 * s * i + 2 * j + 1))

/-- **Definition 6.11 of TR26-179**, Equation (6.1):
`Lvec(A,ℓ,u) = ∑_{i=0}^{2^ℓ-2} Had_ℓ(u, 2^ℓ-i-1) ∑_{j=1}^{s} a^{(2si+2j-1)} ⊗ a^{(2si+2j)}`. -/
def Lvec (ℓ s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) (u : F2Vec (Fin ℓ)) : F2Vec (ι × ι) :=
  ∑ i ∈ Finset.range (2 ^ ℓ - 1), Had ℓ u (2 ^ ℓ - i - 1) • lvecBlock s A i

/-- **Definition 6.11 of TR26-179**: `u ↦ Lvec(A,ℓ,u)` is a linear map `𝔽₂^ℓ → 𝔽₂^{E'} ⊗ 𝔽₂^{E'}`.
The paper asserts this right after Equation (6.1). -/
def lvecLin (ℓ s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) :
    F2Vec (Fin ℓ) →ₗ[ZMod 2] F2Vec (ι × ι) :=
  ∑ i ∈ Finset.range (2 ^ ℓ - 1), (hadLin ℓ (2 ^ ℓ - i - 1)).smulRight (lvecBlock s A i)

@[simp] theorem lvecLin_apply (ℓ s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) (u : F2Vec (Fin ℓ)) :
    lvecLin ℓ s A u = Lvec ℓ s A u := by
  simp [lvecLin, Lvec, LinearMap.sum_apply]

/-- Definition 6.11: additivity of `Lvec` in `u`. -/
theorem Lvec_add (ℓ s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) (u v : F2Vec (Fin ℓ)) :
    Lvec ℓ s A (u + v) = Lvec ℓ s A u + Lvec ℓ s A v := by
  simpa using (lvecLin ℓ s A).map_add u v

/-- Definition 6.11: homogeneity of `Lvec` in `u`. -/
theorem Lvec_smul (ℓ s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) (c : ZMod 2) (u : F2Vec (Fin ℓ)) :
    Lvec ℓ s A (c • u) = c • Lvec ℓ s A u := by
  have h := (lvecLin ℓ s A).map_smul c u
  rwa [lvecLin_apply, lvecLin_apply] at h

@[simp] theorem Lvec_zero (ℓ s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) :
    Lvec ℓ s A 0 = 0 := by simpa using (lvecLin ℓ s A).map_zero

/-- **Definition 6.11 of TR26-179**: `Lspan(A,ℓ,U)`, the image of `U ⊆ 𝔽₂^ℓ` under
`u ↦ Lvec(A,ℓ,u)`. -/
def Lspan (ℓ s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) (U : Submodule (ZMod 2) (F2Vec (Fin ℓ))) :
    Submodule (ZMod 2) (F2Vec (ι × ι)) :=
  Submodule.map (lvecLin ℓ s A) U

theorem mem_Lspan {ℓ s q : ℕ} {A : Fin q → F2Vec ι} {U : Submodule (ZMod 2) (F2Vec (Fin ℓ))}
    {z : F2Vec (ι × ι)} : z ∈ Lspan ℓ s A U ↔ ∃ u ∈ U, Lvec ℓ s A u = z := by
  simp [Lspan, Submodule.mem_map]

/-! ## Remark 6.12: the rank of `Lvec` -/

/-- The rank of a vector of `𝔽₂^ι ⊗ 𝔽₂^ι`, i.e. the rank of the bilinear form it is the
coefficient matrix of.  (This is the paper's `rank(·)` on tensors, read through
`tensorEquivBilin`.) -/
def tensorRank (X : F2Vec (ι × ι)) : ℕ := bilinRank (bilinOfCoeff X)

@[simp] theorem tensorRank_zero : tensorRank (0 : F2Vec (ι × ι)) = 0 := by
  have h : bilinOfCoeff (0 : F2Vec (ι × ι)) = 0 := by
    simpa using (tensorEquivBilin (ι := ι)).map_zero
  rw [tensorRank, h, bilinRank, LinearMap.range_zero, finrank_bot]

/-- The bilinear form of a pure tensor is the product of the two coordinate functionals. -/
theorem bilinOfCoeff_tensorOf (a b x y : F2Vec ι) :
    bilinOfCoeff (tensorOf a b) x y = funOfCoeff a x * funOfCoeff b y := by
  rw [bilinOfCoeff_apply, Fintype.sum_prod_type]
  simp only [tensorOf_apply, funOfCoeff_apply]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- `funOfCoeff` is linear in the coefficient vector. -/
def funOfCoeffLin : F2Vec ι →ₗ[ZMod 2] (F2Vec ι →ₗ[ZMod 2] ZMod 2) where
  toFun := funOfCoeff
  map_add' a b := by
    refine LinearMap.ext fun z => ?_
    simp only [funOfCoeff_apply, LinearMap.add_apply, Pi.add_apply, add_mul]
    exact Finset.sum_add_distrib
  map_smul' c a := by
    refine LinearMap.ext fun z => ?_
    simp only [funOfCoeff_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_assoc]

@[simp] theorem funOfCoeffLin_apply (a : F2Vec ι) : funOfCoeffLin a = funOfCoeff a := rfl

theorem funOfCoeff_apply_stdBasis (a : F2Vec ι) (v : ι) :
    funOfCoeff a (stdBasis v) = a v := by
  rw [funOfCoeff_apply, Finset.sum_eq_single v]
  · simp [stdBasis]
  · intro u _ hu; simp [stdBasis, hu]
  · intro h; exact absurd (Finset.mem_univ v) h

theorem funOfCoeffLin_injective :
    Function.Injective (funOfCoeffLin : F2Vec ι →ₗ[ZMod 2] _) := by
  intro a b hab
  funext v
  have h : funOfCoeff a (stdBasis v) = funOfCoeff b (stdBasis v) := by
    rw [← funOfCoeffLin_apply, ← funOfCoeffLin_apply, hab]
  rwa [funOfCoeff_apply_stdBasis, funOfCoeff_apply_stdBasis] at h

set_option maxRecDepth 8000 in
/-- If `(x_m)_{m : σ}` is linearly independent then the evaluation map
`u ↦ (⟨x_m, u⟩)_{m : σ}` is surjective. -/
theorem surjective_dotFamily {σ : Type*} [Fintype σ] [DecidableEq σ] {x : σ → F2Vec ι}
    (hx : LinearIndependent (ZMod 2) x) :
    Function.Surjective ((LinearMap.pi fun m => funOfCoeff (x m)) :
      F2Vec ι →ₗ[ZMod 2] (σ → ZMod 2)) := by
  classical
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.2 hne) inferInstance
  set d : F2Vec σ := coeffVec φ with hd
  have hφd : φ = funOfCoeff d := (funOfCoeff_coeffVec φ).symm
  have hzero : ∀ u : F2Vec ι, funOfCoeff (∑ m : σ, d m • x m) u = 0 := by
    intro u
    have hmem : φ ((LinearMap.pi fun m => funOfCoeff (x m) : F2Vec ι →ₗ[ZMod 2] _) u)
        = 0 := by
      have hm : φ ((LinearMap.pi fun m => funOfCoeff (x m) : F2Vec ι →ₗ[ZMod 2] _) u)
          ∈ Submodule.map φ (LinearMap.range
            (LinearMap.pi fun m => funOfCoeff (x m) : F2Vec ι →ₗ[ZMod 2] _)) :=
        ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [hφ] at hm
      exact (Submodule.mem_bot (ZMod 2)).1 hm
    rw [hφd] at hmem
    rw [← hmem]
    simp only [funOfCoeff_apply, LinearMap.pi_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun v _ => by ring
  have hsum : (∑ m : σ, d m • x m) = 0 := by
    refine funOfCoeffLin_injective ?_
    rw [map_zero]
    refine LinearMap.ext fun u => ?_
    rw [funOfCoeffLin_apply, LinearMap.zero_apply]
    exact hzero u
  have hd0 : d = 0 := funext fun m => Fintype.linearIndependent_iff.1 hx d hsum m
  exact hφ0 (by rw [hφd, hd0]; exact LinearMap.ext fun u => by simp)

/-- **The rank of a sum of pure tensors** (Fintype-indexed form).  If `(x_m)` and `(y_m)` are
each linearly independent, then `rank(∑_m x_m ⊗ y_m) = |σ|`. -/
theorem tensorRank_sum_tensorOf' {σ : Type*} [Fintype σ] [DecidableEq σ] (x y : σ → F2Vec ι)
    (hx : LinearIndependent (ZMod 2) x) (hy : LinearIndependent (ZMod 2) y) :
    tensorRank (∑ m : σ, tensorOf (x m) (y m)) = Fintype.card σ := by
  classical
  set α : F2Vec ι →ₗ[ZMod 2] (σ → ZMod 2) := LinearMap.pi fun m => funOfCoeff (x m) with hα
  set β : (σ → ZMod 2) →ₗ[ZMod 2] (F2Vec ι →ₗ[ZMod 2] ZMod 2) :=
    ∑ m : σ, (LinearMap.proj m).smulRight (funOfCoeff (y m)) with hβ
  have hfeq : bilinOfCoeff (∑ m : σ, tensorOf (x m) (y m)) = β.comp α := by
    have hlin : bilinOfCoeff (∑ m : σ, tensorOf (x m) (y m))
        = ∑ m : σ, bilinOfCoeff (tensorOf (x m) (y m)) := by
      have h := map_sum (tensorEquivBilin (ι := ι))
        (fun m : σ => tensorOf (x m) (y m)) Finset.univ
      simp only [tensorEquivBilin_apply] at h
      exact h
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    rw [hlin]
    simp only [LinearMap.sum_apply, bilinOfCoeff_tensorOf, LinearMap.comp_apply, hβ, hα,
      LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.pi_apply, smul_eq_mul,
      LinearMap.smul_apply]
  have hαsurj : Function.Surjective α := surjective_dotFamily hx
  have hβinj : Function.Injective β := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hmap : funOfCoeffLin (∑ m : σ, c m • y m) = β c := by
      rw [map_sum]
      simp only [map_smul, hβ, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, funOfCoeffLin_apply]
    have hsum : (∑ m : σ, c m • y m) = 0 := by
      refine funOfCoeffLin_injective ?_
      rw [hmap, hc, map_zero]
    exact funext fun m => Fintype.linearIndependent_iff.1 hy c hsum m
  rw [tensorRank, bilinRank, hfeq, LinearMap.range_comp, LinearMap.range_eq_top.2 hαsurj,
    Submodule.map_top, LinearMap.finrank_range_of_inj hβinj,
    Module.finrank_fintype_fun_eq_card]

/-- **The rank of a sum of pure tensors.**  If `(x_m)_{m ∈ S}` and `(y_m)_{m ∈ S}` are each
linearly independent, then `rank(∑_{m ∈ S} x_m ⊗ y_m) = |S|`.  This is the linear-algebra content
behind Remark 6.12 (and behind the well-definedness of Definition 6.22). -/
theorem tensorRank_sum_tensorOf {κ : Type*} [DecidableEq κ] (S : Finset κ) (x y : κ → F2Vec ι)
    (hx : LinearIndependent (ZMod 2) fun m : S => x (m : κ))
    (hy : LinearIndependent (ZMod 2) fun m : S => y (m : κ)) :
    tensorRank (∑ m ∈ S, tensorOf (x m) (y m)) = S.card := by
  classical
  rw [← Finset.sum_coe_sort S (fun m => tensorOf (x m) (y m)),
    tensorRank_sum_tensorOf' (fun m : S => x (m : κ)) (fun m : S => y (m : κ)) hx hy,
    Fintype.card_coe]

/-- A nonempty sum of pure tensors with independent left and right factors is nonzero. -/
theorem sum_tensorOf_ne_zero {κ : Type*} [DecidableEq κ] {S : Finset κ} (x y : κ → F2Vec ι)
    (hS : S.Nonempty)
    (hx : LinearIndependent (ZMod 2) fun m : S => x (m : κ))
    (hy : LinearIndependent (ZMod 2) fun m : S => y (m : κ)) :
    ∑ m ∈ S, tensorOf (x m) (y m) ≠ 0 := by
  intro h
  have hrank := tensorRank_sum_tensorOf S x y hx hy
  rw [h, tensorRank_zero] at hrank
  exact absurd hrank.symm (Finset.card_ne_zero_of_mem hS.choose_spec)

/-- **Definition 6.13 of TR26-179**, the saturation condition: the odd-indexed vectors
`a^{(1)}, a^{(3)}, …, a^{(q-1)}` and the even-indexed vectors `a^{(2)}, a^{(4)}, …, a^{(q)}` are
each linearly independent.  (0-based: the entries at even resp. odd flat indices.) -/
def IsSaturated (ℓ s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) : Prop :=
  LinearIndependent (ZMod 2) (fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry A (2 * (m : ℕ))) ∧
    LinearIndependent (ZMod 2) (fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry A (2 * (m : ℕ) + 1))

/-- **Remark 6.12 of TR26-179**: if the odd-indexed and the even-indexed vectors of `A` are each
linearly independent, then `rank(Lvec(A,ℓ,u)) = 2^{ℓ-1}·s` for every `u ≠ 0`. -/
theorem tensorRank_Lvec {ℓ s : ℕ} {q : ℕ} (A : Fin q → F2Vec ι) (hA : IsSaturated ℓ s A)
    {u : F2Vec (Fin ℓ)} (hu : u ≠ 0) :
    tensorRank (Lvec ℓ s A u) = 2 ^ (ℓ - 1) * s := by
  classical
  have hzmod : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hp : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  set act := (Finset.range (2 ^ ℓ - 1)).filter fun i => Had ℓ u (2 ^ ℓ - i - 1) = 1 with hactdef
  -- Only the `i` with `Had_ℓ(u, 2^ℓ-i-1) = 1` contribute to Equation (6.1).
  have hsplit : Lvec ℓ s A u = ∑ i ∈ act, lvecBlock s A i := by
    rw [hactdef, Finset.sum_filter, Lvec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hzmod (Had ℓ u (2 ^ ℓ - i - 1)) with h | h <;> rw [h] <;> simp
  -- There are exactly `2^{ℓ-1}` such `i`, by the Hadamard counting fact.
  have hactcard : act.card = 2 ^ (ℓ - 1) := by
    rw [hactdef, ← card_filter_Had_eq_one_pos u hu]
    refine Finset.card_bij (fun i _ => 2 ^ ℓ - i - 1) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
      exact ⟨⟨by omega, by omega⟩, ha.2⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_Ico] at hb
      refine ⟨2 ^ ℓ - b - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show 2 ^ ℓ - (2 ^ ℓ - b - 1) - 1 = b by omega]
      exact hb.2
  set S : Finset (ℕ × ℕ) := act ×ˢ Finset.range s with hSdef
  set X : ℕ × ℕ → F2Vec ι := fun p => advEntry A (2 * s * p.1 + 2 * p.2) with hXdef
  set Y : ℕ × ℕ → F2Vec ι := fun p => advEntry A (2 * s * p.1 + 2 * p.2 + 1) with hYdef
  have hprod : ∑ i ∈ act, lvecBlock s A i = ∑ p ∈ S, tensorOf (X p) (Y p) := by
    rw [hSdef, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hcard : S.card = 2 ^ (ℓ - 1) * s := by
    rw [hSdef, Finset.card_product, hactcard, Finset.card_range]
  -- The index map `(i, j) ↦ s·i + j` embeds `S` into the saturated families.
  have hbound : ∀ p : ℕ × ℕ, p ∈ S → s * p.1 + p.2 < s * (2 ^ ℓ - 1) := by
    intro p hp'
    rw [hSdef, Finset.mem_product, hactdef] at hp'
    obtain ⟨h1, h2⟩ := hp'
    simp only [Finset.mem_filter, Finset.mem_range] at h1
    rw [Finset.mem_range] at h2
    calc s * p.1 + p.2 < s * p.1 + s := by omega
      _ = s * (p.1 + 1) := by ring
      _ ≤ s * (2 ^ ℓ - 1) := Nat.mul_le_mul_left _ (by omega)
  let g : ↥S → Fin (s * (2 ^ ℓ - 1)) :=
    fun p => ⟨s * (p : ℕ × ℕ).1 + (p : ℕ × ℕ).2, hbound (p : ℕ × ℕ) p.2⟩
  have hginj : Function.Injective g := by
    rintro ⟨p, hp'⟩ ⟨p', hp''⟩ heq
    have hj : p.2 < s := by
      rw [hSdef, Finset.mem_product, Finset.mem_range] at hp'; exact hp'.2
    have hj' : p'.2 < s := by
      rw [hSdef, Finset.mem_product, Finset.mem_range] at hp''; exact hp''.2
    have hs : 0 < s := by omega
    have hval : s * p.1 + p.2 = s * p'.1 + p'.2 := by
      simpa [g, Fin.mk.injEq] using heq
    have e1 : p.1 = p'.1 := by
      have hd := congrArg (fun n : ℕ => n / s) hval
      simpa [Nat.mul_add_div hs, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] using hd
    have e2 : p.2 = p'.2 := by rw [e1] at hval; omega
    exact Subtype.ext (Prod.ext e1 e2)
  have hXind : LinearIndependent (ZMod 2) fun p : S => X (p : ℕ × ℕ) := by
    have hfun : ((fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry A (2 * (m : ℕ))) ∘ g)
        = fun p : S => X (p : ℕ × ℕ) := by
      funext p
      simp only [Function.comp_apply, g, hXdef]
      congr 1
      ring
    rw [← hfun]
    exact hA.1.comp g hginj
  have hYind : LinearIndependent (ZMod 2) fun p : S => Y (p : ℕ × ℕ) := by
    have hfun : ((fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry A (2 * (m : ℕ) + 1)) ∘ g)
        = fun p : S => Y (p : ℕ × ℕ) := by
      funext p
      simp only [Function.comp_apply, g, hYdef]
      congr 2
      ring
    rw [← hfun]
    exact hA.2.comp g hginj
  rw [hsplit, hprod, tensorRank_sum_tensorOf S X Y hXind hYind, hcard]

/-- Remark 6.12: in particular `Lvec(A,ℓ,u) ≠ 0` for `u ≠ 0` when `A` is saturated and
`ℓ, s ≥ 1`.  This is what makes `σ(𝒜)` `ℓ`-dimensional in Definition 6.22. -/
theorem Lvec_ne_zero {ℓ s : ℕ} {q : ℕ} (A : Fin q → F2Vec ι) (hA : IsSaturated ℓ s A)
    (hs : 0 < s) (hℓ : 0 < ℓ) {u : F2Vec (Fin ℓ)} (hu : u ≠ 0) : Lvec ℓ s A u ≠ 0 := by
  intro h
  have hrank := tensorRank_Lvec A hA hu
  rw [h, tensorRank_zero] at hrank
  have : 0 < 2 ^ (ℓ - 1) * s :=
    Nat.mul_pos (pow_pos (by norm_num : (0 : ℕ) < 2) _) hs
  omega

/-! ## Definition 6.13: mixed-type advice sequences -/

/-- **Definition 6.13 of TR26-179**: the type of mixed-type advice sequences
`𝒜 = (A_1, …, A_t)`. Every index carries both an `ℓ`-tuple of tensors and a `q`-tuple of
vectors; the predicate `IsAdvice J Es` below selects the ones of the paper's shape (tensors at
`j ∉ J`, vectors at `c ∈ J`, the unused component zero). -/
structure MixedAdvice (ι : Type*) (t ℓ q : ℕ) where
  /-- The tensor components `a^{(j,1)}, …, a^{(j,ℓ)}` used at the non-critical indices. -/
  tensor : Fin t → Fin ℓ → F2Vec (ι × ι)
  /-- The vector components `a^{(c,1)}, …, a^{(c,q)}` used at the critical indices. -/
  vec : Fin t → Fin q → F2Vec ι

/-- `MixedAdvice` is just a pair of tuples; this equivalence supplies its instances. -/
def mixedAdviceEquiv (ι : Type*) (t ℓ q : ℕ) :
    MixedAdvice ι t ℓ q ≃
      ((Fin t → Fin ℓ → F2Vec (ι × ι)) × (Fin t → Fin q → F2Vec ι)) where
  toFun A := (A.tensor, A.vec)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun _ => rfl

instance instFintypeMixedAdvice {t ℓ q : ℕ} : Fintype (MixedAdvice ι t ℓ q) :=
  Fintype.ofEquiv _ (mixedAdviceEquiv ι t ℓ q).symm

instance instDecidableEqMixedAdvice {t ℓ q : ℕ} : DecidableEq (MixedAdvice ι t ℓ q) :=
  fun A B => decidable_of_iff _ (mixedAdviceEquiv ι t ℓ q).apply_eq_iff_eq

@[ext] theorem MixedAdvice.ext {t ℓ q : ℕ} {A B : MixedAdvice ι t ℓ q}
    (h₁ : A.tensor = B.tensor) (h₂ : A.vec = B.vec) : A = B := by
  cases A; cases B; cases h₁; cases h₂; rfl

/-- **Definition 6.13 of TR26-179**: `𝒜 ∈ 𝒜_J(ℰ', ℓ, s)`, for `q = advLength ℓ s`. At a
non-critical index `j ∉ J` the component is a sequence of `ℓ` vectors of
`𝔽₂^{E'_j} ⊗ 𝔽₂^{E'_j}`; at a critical index `c ∈ J` it is a sequence of `q` vectors of
`𝔽₂^{E'_c}`. The unused component is required to vanish, so that the resulting finite collection
has exactly the cardinality of the paper's. -/
def IsAdvice {t ℓ q : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (A : MixedAdvice ι t ℓ q) : Prop :=
  (∀ j, j ∉ J → (∀ b, A.tensor j b ∈ coordSubspace (Es j ×ˢ Es j)) ∧ ∀ m, A.vec j m = 0) ∧
    (∀ c ∈ J, (∀ m, A.vec c m ∈ coordSubspace (Es c)) ∧ ∀ b, A.tensor c b = 0)

/-- **Definition 6.13 of TR26-179**: `𝒜 ∈ 𝒜*_J(ℰ', ℓ, s)`, the saturated sub-collection. -/
def IsSatAdvice (ℓ s : ℕ) {t q : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (A : MixedAdvice ι t ℓ q) : Prop :=
  IsAdvice J Es A ∧ ∀ c ∈ J, IsSaturated ℓ s (A.vec c)

/-- **Definition 6.13 of TR26-179**: the collection `𝒜_J(ℰ', ℓ, s)` as a `Finset`, which is the
sample space of the probability statements of §6.2.3. -/
def adviceFinset {t ℓ q : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) :
    Finset (MixedAdvice ι t ℓ q) := by
  classical
  exact Finset.univ.filter (IsAdvice J Es)

/-- **Definition 6.13 of TR26-179**: the collection `𝒜*_J(ℰ', ℓ, s)` as a `Finset`. -/
def satAdviceFinset (ℓ s : ℕ) {t q : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) :
    Finset (MixedAdvice ι t ℓ q) := by
  classical
  exact Finset.univ.filter (IsSatAdvice ℓ s J Es)

theorem mem_adviceFinset {t ℓ q : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {A : MixedAdvice ι t ℓ q} : A ∈ adviceFinset J Es ↔ IsAdvice J Es A := by
  classical
  simp [adviceFinset]

theorem mem_satAdviceFinset {ℓ s t q : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {A : MixedAdvice ι t ℓ q} :
    A ∈ satAdviceFinset ℓ s J Es ↔ IsSatAdvice ℓ s J Es A := by
  classical
  simp [satAdviceFinset]

theorem satAdviceFinset_subset {ℓ s t q : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} :
    satAdviceFinset (q := q) ℓ s J Es ⊆ adviceFinset J Es := by
  intro A hA
  exact mem_adviceFinset.2 (mem_satAdviceFinset.1 hA).1

/-! ## Definition 6.14 and Notation 6.15: `Mvec`, `Mspan`, `σ(𝒜)`, `ρ(𝒜)` -/

/-- **Definition 6.14 of TR26-179**, Equation (6.2):
`Mvec_J(𝒜,u) = ∑_{c ∈ J} Lvec(A_c,ℓ,u) + ∑_{j ∉ J} ∑_{b=1}^{ℓ} u_b · a^{(j,b)} ∈ 𝒱(ℰ')`,
each summand placed in its own block of `𝒱(ℰ')`. -/
def Mvec {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q)
    (u : F2Vec (Fin ℓ)) : F2Vec (Fin t × ι × ι) :=
  (∑ c ∈ J, block c (Lvec ℓ s (A.vec c) u)) +
    ∑ j ∈ Jᶜ, block j (∑ b : Fin ℓ, u b • A.tensor j b)

/-- **Definition 6.14 of TR26-179**: `u ↦ Mvec_J(𝒜,u)` is linear. -/
def mvecLin {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q) :
    F2Vec (Fin ℓ) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι) :=
  (∑ c ∈ J, (block c).comp (lvecLin ℓ s (A.vec c))) +
    ∑ j ∈ Jᶜ, (block j).comp
      (∑ b : Fin ℓ, (LinearMap.proj b : F2Vec (Fin ℓ) →ₗ[ZMod 2] ZMod 2).smulRight (A.tensor j b))

@[simp] theorem mvecLin_apply {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ)
    (A : MixedAdvice ι t ℓ q) (u : F2Vec (Fin ℓ)) : mvecLin J s A u = Mvec J s A u := by
  simp [mvecLin, Mvec, LinearMap.sum_apply]

/-- Definition 6.14: additivity of `Mvec` in `u`. -/
theorem Mvec_add {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q)
    (u v : F2Vec (Fin ℓ)) : Mvec J s A (u + v) = Mvec J s A u + Mvec J s A v := by
  simpa using (mvecLin J s A).map_add u v

/-- Definition 6.14: homogeneity of `Mvec` in `u`. -/
theorem Mvec_smul {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q)
    (c : ZMod 2) (u : F2Vec (Fin ℓ)) : Mvec J s A (c • u) = c • Mvec J s A u := by
  have h := (mvecLin J s A).map_smul c u
  rwa [mvecLin_apply, mvecLin_apply] at h

/-- **Definition 6.14 of TR26-179**, Equation (6.3): `Mspan_J(𝒜, U)`, the image of `U ⊆ 𝔽₂^ℓ`
under `u ↦ Mvec_J(𝒜,u)`. -/
def Mspan {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q)
    (U : Submodule (ZMod 2) (F2Vec (Fin ℓ))) : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  Submodule.map (mvecLin J s A) U

theorem mem_Mspan {t ℓ q : ℕ} {J : Finset (Fin t)} {s : ℕ} {A : MixedAdvice ι t ℓ q}
    {U : Submodule (ZMod 2) (F2Vec (Fin ℓ))} {z : F2Vec (Fin t × ι × ι)} :
    z ∈ Mspan J s A U ↔ ∃ u ∈ U, Mvec J s A u = z := by
  simp [Mspan, Submodule.mem_map]

/-- **Notation 6.15 of TR26-179**: `σ(𝒜) := Mspan_J(𝒜, 𝔽₂^ℓ)`. -/
def sigmaAdv {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q) :
    Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  LinearMap.range (mvecLin J s A)

theorem sigmaAdv_eq_Mspan_top {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ)
    (A : MixedAdvice ι t ℓ q) : sigmaAdv J s A = Mspan J s A ⊤ := by
  rw [sigmaAdv, Mspan, Submodule.map_top]

/-- **Notation 6.15 of TR26-179**: `ρ(𝒜) = (Mvec_J(𝒜,e_1), …, Mvec_J(𝒜,e_ℓ))`. -/
def rhoAdv {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q) :
    Fin ℓ → F2Vec (Fin t × ι × ι) := fun b => Mvec J s A (stdBasis b)

/-- **Notation 6.15 of TR26-179**: `σ(𝒜) = span(ρ(𝒜))`. -/
theorem sigmaAdv_eq_span_rho {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ)
    (A : MixedAdvice ι t ℓ q) :
    sigmaAdv J s A = Submodule.span (ZMod 2) (Set.range (rhoAdv J s A)) := by
  rw [sigmaAdv, LinearMap.range_eq_map]
  have htop : (⊤ : Submodule (ZMod 2) (F2Vec (Fin ℓ)))
      = Submodule.span (ZMod 2) (Set.range (stdBasis : Fin ℓ → F2Vec (Fin ℓ))) := by
    refine (eq_top_iff.2 fun x _ => ?_).symm
    have hx : x = ∑ b : Fin ℓ, x b • stdBasis b := by
      funext b
      rw [Finset.sum_apply, Finset.sum_eq_single b]
      · simp [stdBasis]
      · intro c _ hc; simp [stdBasis, Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hx]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  rw [htop, Submodule.map_span]
  congr 1
  rw [← Set.range_comp,
    show (⇑(mvecLin J s A) ∘ (stdBasis : Fin ℓ → F2Vec (Fin ℓ))) = rhoAdv J s A from
      funext fun b => mvecLin_apply J s A (stdBasis b)]

/-! ### `Mvec` lands in `𝒱(ℰ')` -/

theorem Lvec_mem_coordSubspace {ℓ s q : ℕ} {A : Fin q → F2Vec ι} {S : Finset ι}
    (hA : ∀ m, advEntry A m ∈ coordSubspace S) (u : F2Vec (Fin ℓ)) :
    Lvec ℓ s A u ∈ coordSubspace (S ×ˢ S) := by
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Submodule.sum_mem _ fun j _ => tensorOf_mem_coordSubspace (hA _) (hA _)

/-- Definition 6.14: `Mvec_J(𝒜, u) ∈ 𝒱(ℰ')` for every advice sequence of `𝒜_J(ℰ',ℓ,s)`. -/
theorem Mvec_mem_packetSpace {t ℓ q : ℕ} {J : Finset (Fin t)} {s : ℕ}
    {Es : Fin t → Finset ι} {A : MixedAdvice ι t ℓ q} (hA : IsAdvice J Es A)
    (u : F2Vec (Fin ℓ)) : Mvec J s A u ∈ packetSpace Es := by
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun c hc => ?_)
    (Submodule.sum_mem _ fun j hj => ?_)
  · refine block_mem_packetSpace Es c (Lvec_mem_coordSubspace (fun m => ?_) u)
    rw [advEntry]
    split
    · exact (hA.2 c hc).1 _
    · exact Submodule.zero_mem _
  · rw [Finset.mem_compl] at hj
    exact block_mem_packetSpace Es j
      (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ((hA.1 j hj).1 b))

/-- Notation 6.15: `σ(𝒜) ⊆ 𝒱(ℰ')`. -/
theorem sigmaAdv_le_packetSpace {t ℓ q : ℕ} {J : Finset (Fin t)} {s : ℕ}
    {Es : Fin t → Finset ι} {A : MixedAdvice ι t ℓ q} (hA : IsAdvice J Es A) :
    sigmaAdv J s A ≤ packetSpace Es := by
  rintro z ⟨u, rfl⟩
  rw [mvecLin_apply]
  exact Mvec_mem_packetSpace hA u

/-! ## Definition 6.16 and Proposition 6.17: the sub-advice `𝒜_{[q₀]}` -/

/-- Definition 6.16: `q₁ = 2s(2^ℓ - 2^{ℓ-q₀})` is `advLength q₀ (2^{ℓ-q₀} s)`, and it is at most
`q = advLength ℓ s`. -/
theorem advLength_sub_le {ℓ q₀ s : ℕ} (h : q₀ ≤ ℓ) :
    advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ advLength ℓ s := by
  unfold advLength
  obtain ⟨b', hb'⟩ : ∃ b', (2 : ℕ) ^ q₀ = b' + 1 :=
    ⟨2 ^ q₀ - 1, by have := Nat.one_le_two_pow (n := q₀); omega⟩
  have hpow : (2 : ℕ) ^ (ℓ - q₀) * 2 ^ q₀ = 2 ^ ℓ := by
    rw [← pow_add]
    congr 1
    omega
  have ha : 1 ≤ (2 : ℕ) ^ (ℓ - q₀) := Nat.one_le_two_pow
  have hb : 2 ^ (ℓ - q₀) * b' ≤ 2 ^ ℓ - 1 := by
    rw [hb', Nat.mul_add, mul_one] at hpow
    omega
  calc 2 * (2 ^ (ℓ - q₀) * s) * (2 ^ q₀ - 1)
      = 2 * s * (2 ^ (ℓ - q₀) * b') := by rw [hb', Nat.add_sub_cancel]; ring
    _ ≤ 2 * s * (2 ^ ℓ - 1) := Nat.mul_le_mul_left _ hb

/-- **Definition 6.16 of TR26-179, the closed form of `q₁`.** The sub-advice parameter is
`s₁ = 2^{ℓ-q₀}s`, and the length of its vector component is

`advLength q₀ s₁ = 2 s₁ (2^{q₀} - 1) = 2 s (2^ℓ - 2^{ℓ-q₀}) = q₁`.

This is the advice length of Proposition 6.28
(`Hardness.FourToOne.Inner.value_game2b_eq_value_game2c`) at `ℓ = 2ℓ₁`. -/
theorem advLength_sub_eq {ℓ q₀ s : ℕ} (h : q₀ ≤ ℓ) :
    advLength q₀ (2 ^ (ℓ - q₀) * s) = 2 * s * (2 ^ ℓ - 2 ^ (ℓ - q₀)) := by
  have hpow : (2 : ℕ) ^ ℓ = 2 ^ (ℓ - q₀) * 2 ^ q₀ := by
    rw [← pow_add]
    congr 1
    omega
  unfold advLength
  rw [hpow, Nat.mul_sub, Nat.mul_sub, mul_one]
  congr 1 <;> ring

/-- **Definition 6.16 of TR26-179**: the sub-advice `𝒜_{[q₀]}`, obtained by truncating the
tensor components to their first `q₀` entries and the vector components to their first
`q₁` entries. -/
def subAdvice {t ℓ q q₀ q₁ : ℕ} (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q) (A : MixedAdvice ι t ℓ q) :
    MixedAdvice ι t q₀ q₁ where
  tensor j b := A.tensor j (Fin.castLE hℓ b)
  vec j m := A.vec j (Fin.castLE hq m)

@[simp] theorem subAdvice_tensor {t ℓ q q₀ q₁ : ℕ} (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (A : MixedAdvice ι t ℓ q) (j : Fin t) (b : Fin q₀) :
    (subAdvice hℓ hq A).tensor j b = A.tensor j (Fin.castLE hℓ b) := rfl

@[simp] theorem subAdvice_vec {t ℓ q q₀ q₁ : ℕ} (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (A : MixedAdvice ι t ℓ q) (j : Fin t) (m : Fin q₁) :
    (subAdvice hℓ hq A).vec j m = A.vec j (Fin.castLE hq m) := rfl

/-- Definition 6.16: truncation is transitive. -/
theorem subAdvice_subAdvice {t ℓ q k m q₀ q₁ : ℕ} (h2 : k ≤ ℓ) (hq2 : m ≤ q)
    (h1 : q₀ ≤ k) (hq1 : q₁ ≤ m) (A : MixedAdvice ι t ℓ q) :
    subAdvice h1 hq1 (subAdvice h2 hq2 A) = subAdvice (h1.trans h2) (hq1.trans hq2) A := rfl

/-- Definition 6.16: the truncation lengths increase with the level. -/
theorem advLength_sub_mono {ℓ q₀ s : ℕ} (h : q₀ + 1 ≤ ℓ) :
    advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ advLength (q₀ + 1) (2 ^ (ℓ - (q₀ + 1)) * s) := by
  rw [advLength_sub_eq (by omega), advLength_sub_eq h]
  exact Nat.mul_le_mul_left _
    (Nat.sub_le_sub_left (Nat.pow_le_pow_right (by norm_num) (by omega)) _)

/-- **Definition 6.16 of TR26-179**: the sub-advice of an advice sequence of `𝒜_J(ℰ',ℓ,s)` is an
advice sequence of `𝒜_J(ℰ', q₀, 2^{ℓ-q₀}s)`. -/
theorem isAdvice_subAdvice {t ℓ q q₀ q₁ : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q) {A : MixedAdvice ι t ℓ q} (hA : IsAdvice J Es A) :
    IsAdvice J Es (subAdvice hℓ hq A) := by
  refine ⟨fun j hj => ⟨fun b => (hA.1 j hj).1 _, fun m => (hA.1 j hj).2 _⟩,
    fun c hc => ⟨fun m => (hA.2 c hc).1 _, fun b => (hA.2 c hc).2 _⟩⟩

/-- The inclusion `𝔽₂^{q₀} ⊆ 𝔽₂^ℓ` of Definition 6.16 / Proposition 6.17: pad with zeros in the
last `ℓ - q₀` coordinates. -/
def embedLow {q₀ ℓ : ℕ} (h : q₀ ≤ ℓ) : F2Vec (Fin q₀) →ₗ[ZMod 2] F2Vec (Fin ℓ) where
  toFun v := fun b => if hb : (b : ℕ) < q₀ then v ⟨b, hb⟩ else 0
  map_add' u v := by funext b; by_cases hb : (b : ℕ) < q₀ <;> simp [hb]
  map_smul' c v := by funext b; by_cases hb : (b : ℕ) < q₀ <;> simp [hb]

@[simp] theorem embedLow_apply {q₀ ℓ : ℕ} (h : q₀ ≤ ℓ) (v : F2Vec (Fin q₀)) (b : Fin ℓ) :
    embedLow h v b = if hb : (b : ℕ) < q₀ then v ⟨b, hb⟩ else 0 := rfl

/-- The subspace `𝔽₂^{q₀} ⊆ 𝔽₂^ℓ` of Proposition 6.17. -/
def lowSpace {q₀ ℓ : ℕ} (h : q₀ ≤ ℓ) : Submodule (ZMod 2) (F2Vec (Fin ℓ)) :=
  LinearMap.range (embedLow h)

theorem mem_lowSpace {q₀ ℓ : ℕ} {h : q₀ ≤ ℓ} {u : F2Vec (Fin ℓ)} :
    u ∈ lowSpace h ↔ ∀ b : Fin ℓ, q₀ ≤ (b : ℕ) → u b = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ b hb
    simp [embedLow, Nat.not_lt.2 hb]
  · intro hu
    refine ⟨fun b => u ⟨b, lt_of_lt_of_le b.2 h⟩, funext fun b => ?_⟩
    by_cases hb : (b : ℕ) < q₀
    · simp [embedLow, hb]
    · rw [embedLow_apply, dif_neg hb, (hu b (Nat.not_lt.1 hb)).symm]


/-- A sum over `Fin ℓ` of a function vanishing above `q₀` is a sum over `Fin q₀`. -/
theorem sum_castLE_of_eq_zero {M : Type*} [AddCommMonoid M] {q₀ ℓ : ℕ} (h : q₀ ≤ ℓ)
    (g : Fin ℓ → M) (hg : ∀ b : Fin ℓ, q₀ ≤ (b : ℕ) → g b = 0) :
    ∑ b : Fin ℓ, g b = ∑ b : Fin q₀, g (Fin.castLE h b) := by
  classical
  let hemb : Fin q₀ ↪ Fin ℓ :=
    ⟨Fin.castLE h, fun a b hab => by simpa [Fin.ext_iff] using hab⟩
  have hmap : (Finset.univ : Finset (Fin q₀)).map hemb
      = Finset.filter (fun b : Fin ℓ => (b : ℕ) < q₀) Finset.univ := by
    ext b
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨a, rfl⟩; exact a.2
    · intro hb; exact ⟨⟨b, hb⟩, rfl⟩
  have hsub : ∑ b ∈ Finset.filter (fun b : Fin ℓ => (b : ℕ) < q₀) Finset.univ, g b
      = ∑ b : Fin ℓ, g b := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro b _ hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb
    exact hg b hb
  rw [← hsub, ← hmap, Finset.sum_map]
  rfl

/-- Splitting `{0, …, m·n-1}` into `m` consecutive blocks of length `n`. -/
theorem sum_range_mul_reindex {M : Type*} [AddCommMonoid M] (m n : ℕ) (F : ℕ → M) :
    ∑ i ∈ Finset.range (m * n), F i
      = ∑ p ∈ Finset.range m ×ˢ Finset.range n, F (n * p.1 + p.2) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine Finset.sum_nbij' (i := fun x => (x / n, x % n)) (j := fun p => n * p.1 + p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega), Nat.mod_lt _ hn⟩
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    calc n * p.1 + p.2 < n * p.1 + n := by omega
      _ = n * (p.1 + 1) := by ring
      _ ≤ n * m := Nat.mul_le_mul_left _ (by omega)
      _ = m * n := by ring
  · intro a _
    exact Nat.div_add_mod a n
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h1 : (n * p.1 + p.2) / n = p.1 := by
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hp.2, add_zero]
    have h2 : (n * p.1 + p.2) % n = p.2 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
    exact Prod.ext h1 h2
  · intro a _
    rw [Nat.div_add_mod a n]

/-- The bits of the `n`-bit complement `2^n - 1 - i` are the complements of the bits of `i`. -/
theorem Bit_compl {n m i : ℕ} (hi : i < 2 ^ n) (hm : m < n) :
    Bit (2 ^ n - 1 - i) m = Bit i m + 1 := by
  have hP : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpq : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add]; congr 1; omega
  have hQ2 : 2 ^ (n - m) = 2 * 2 ^ (n - m - 1) := by
    conv_lhs => rw [show n - m = 1 + (n - m - 1) by omega]
    rw [pow_add, pow_one]
  have hQ1 : 1 ≤ 2 ^ (n - m - 1) := Nat.one_le_two_pow
  set P := 2 ^ m
  set Q := 2 ^ (n - m)
  set a := i / P
  set b := i % P
  have hab : P * a + b = i := Nat.div_add_mod i P
  have hbP : b < P := Nat.mod_lt _ hP
  have haQ : a < Q := Nat.div_lt_of_lt_mul (by omega)
  have h1 : P * (Q - 1 - a) = P * Q - P * a - P := by
    rw [Nat.mul_sub, Nat.mul_sub, mul_one]
    omega
  have hPa1 : P * a + P ≤ P * Q := by
    have h2 : P * (a + 1) ≤ P * Q := Nat.mul_le_mul_left _ haQ
    rw [Nat.mul_add, mul_one] at h2
    exact h2
  have key : 2 ^ n - 1 - i = P * (Q - 1 - a) + (P - 1 - b) := by omega
  have hbit1 : Bit (2 ^ n - 1 - i) m = ((Q - 1 - a : ℕ) : ZMod 2) := by
    rw [Bit, key, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega), add_zero]
  have hbit2 : Bit i m = ((a : ℕ) : ZMod 2) := rfl
  rw [hbit1, hbit2]
  have hcast : ((Q - 1 - a : ℕ) : ZMod 2) + ((a : ℕ) : ZMod 2) = 1 := by
    rw [← Nat.cast_add, show Q - 1 - a + a = Q - 1 by omega,
      show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by norm_num, natCast_zmod_two_eq_iff]
    omega
  exact (by decide : ∀ x y : ZMod 2, x + y = 1 → x = y + 1) _ _ hcast

/-- `Bit(⌊i/2^d⌋, m) = Bit(i, m+d)`: dividing by `2^d` shifts the bit index. -/
theorem Bit_div_pow (i d m : ℕ) : Bit (i / 2 ^ d) m = Bit i (m + d) := by
  rw [Bit, Bit, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm d m]

/-- **Proposition 6.17 of TR26-179**, the Hadamard step: for `u ∈ 𝔽₂^{q₀}` the value
`Had_ℓ(u, 2^ℓ-i-1)` depends only on the top `q₀` bits of `i`, and equals
`Had_{q₀}(v, 2^{q₀} - ⌊i/2^{ℓ-q₀}⌋ - 1)`. -/
theorem Had_embedLow {ℓ q₀ : ℕ} (hℓ : q₀ ≤ ℓ) (v : F2Vec (Fin q₀)) {i : ℕ} (hi : i < 2 ^ ℓ) :
    Had ℓ (embedLow hℓ v) (2 ^ ℓ - i - 1)
      = Had q₀ v (2 ^ q₀ - i / 2 ^ (ℓ - q₀) - 1) := by
  have hpq : 2 ^ (ℓ - q₀) * 2 ^ q₀ = 2 ^ ℓ := by rw [← pow_add]; congr 1; omega
  have hi' : i / 2 ^ (ℓ - q₀) < 2 ^ q₀ := Nat.div_lt_of_lt_mul (by omega)
  rw [Had, Had]
  rw [sum_castLE_of_eq_zero hℓ
    (fun b => embedLow hℓ v b * Bit (2 ^ ℓ - i - 1) (Fin.rev b : ℕ))
    (fun b hb => by rw [embedLow_apply, dif_neg (Nat.not_lt.2 hb), zero_mul])]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hval : embedLow hℓ v (Fin.castLE hℓ b) = v b := by
    rw [embedLow_apply]; exact dif_pos b.2
  rw [hval]
  congr 1
  have hbℓ : ((Fin.rev (Fin.castLE hℓ b) : Fin ℓ) : ℕ) = ℓ - 1 - (b : ℕ) := by
    rw [Fin.val_rev]
    simp only [Fin.coe_castLE]
    omega
  have hbq : ((Fin.rev b : Fin q₀) : ℕ) = q₀ - 1 - (b : ℕ) := by
    rw [Fin.val_rev]; omega
  rw [hbℓ, hbq, show 2 ^ ℓ - i - 1 = 2 ^ ℓ - 1 - i by omega,
    show 2 ^ q₀ - i / 2 ^ (ℓ - q₀) - 1 = 2 ^ q₀ - 1 - i / 2 ^ (ℓ - q₀) by omega,
    Bit_compl hi (by omega), Bit_compl hi' (by omega), Bit_div_pow,
    show q₀ - 1 - (b : ℕ) + (ℓ - q₀) = ℓ - 1 - (b : ℕ) by have := b.2; omega]

/-- Truncating a sequence does not change a block of Equation (6.1) all of whose entries are in
range. -/
theorem lvecBlock_castLE {s q q₁ : ℕ} (hq : q₁ ≤ q) (A : Fin q → F2Vec ι) (i : ℕ)
    (hb : ∀ j < s, 2 * s * i + 2 * j + 1 < q₁) :
    lvecBlock s (fun n : Fin q₁ => A (Fin.castLE hq n)) i = lvecBlock s A i := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h := hb j hj
  rw [advEntry_castLE hq A (by omega), advEntry_castLE hq A h]

/-- **Proposition 6.17 of TR26-179**, the `Lvec` half: for `u ∈ 𝔽₂^{q₀}` viewed inside `𝔽₂^ℓ`,
`Lvec(A_c, ℓ, u) = Lvec(A'_c, q₀, u)` where `A'_c` is the truncation of Definition 6.16(2).

The hypothesis `hq₁` is **necessary** and is implicit in Definition 6.16, which fixes
`q₁ = 2s(2^ℓ - 2^{ℓ-q₀}) = advLength q₀ (2^{ℓ-q₀}s)`: a shorter truncation would zero out
entries that Equation (6.1) for the parameters `(q₀, 2^{ℓ-q₀}s)` still reads. -/
theorem Lvec_subAdvice {ℓ q₀ s q q₁ : ℕ} (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (hq₁ : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ q₁)
    (A : Fin q → F2Vec ι) (v : F2Vec (Fin q₀)) :
    Lvec ℓ s A (embedLow hℓ v)
      = Lvec q₀ (2 ^ (ℓ - q₀) * s) (fun n : Fin q₁ => A (Fin.castLE hq n)) v := by
  classical
  set d := ℓ - q₀ with hd
  have hpow : 2 ^ q₀ * 2 ^ d = 2 ^ ℓ := by rw [← pow_add, hd]; congr 1; omega
  have hone : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have honeq : 1 ≤ 2 ^ q₀ := Nat.one_le_two_pow
  -- Step A: the term `i = 2^ℓ - 1` of Equation (6.1) vanishes, so the sum may run over
  -- all of `{0, …, 2^ℓ-1}`.
  have hext : Lvec ℓ s A (embedLow hℓ v)
      = ∑ i ∈ Finset.range (2 ^ ℓ),
          Had ℓ (embedLow hℓ v) (2 ^ ℓ - i - 1) • lvecBlock s A i := by
    rw [Lvec]
    refine Finset.sum_subset (fun x hx => Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 hx) (Nat.sub_le _ _))) ?_
    intro x hx hx'
    rw [Finset.mem_range] at hx hx'
    rw [show 2 ^ ℓ - x - 1 = 0 by omega, Had_zero_index, zero_smul]
  -- Step B: regroup the index set into the `2^{q₀}` fibres of `i ↦ ⌊i/2^d⌋`, using that
  -- `Had_ℓ(u, 2^ℓ-i-1)` is constant on each fibre.
  have hB : ∑ i ∈ Finset.range (2 ^ ℓ),
        Had ℓ (embedLow hℓ v) (2 ^ ℓ - i - 1) • lvecBlock s A i
      = ∑ i' ∈ Finset.range (2 ^ q₀), Had q₀ v (2 ^ q₀ - i' - 1) •
          ∑ r ∈ Finset.range (2 ^ d), lvecBlock s A (2 ^ d * i' + r) := by
    rw [show Finset.range (2 ^ ℓ) = Finset.range (2 ^ q₀ * 2 ^ d) by rw [hpow],
      sum_range_mul_reindex, Finset.sum_product]
    refine Finset.sum_congr rfl fun i' hi' => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hi' hr
    have hlt : 2 ^ d * i' + r < 2 ^ ℓ := by
      calc 2 ^ d * i' + r < 2 ^ d * i' + 2 ^ d := by omega
        _ = 2 ^ d * (i' + 1) := by ring
        _ ≤ 2 ^ d * 2 ^ q₀ := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ ℓ := by rw [mul_comm]; exact hpow
    have hdiv : (2 ^ d * i' + r) / 2 ^ d = i' := by
      rw [Nat.mul_add_div (Nat.two_pow_pos d), Nat.div_eq_of_lt hr, add_zero]
    rw [Had_embedLow hℓ v hlt, ← hd, hdiv]
  -- Step C: the fibre `i' = 2^{q₀}-1` contributes `Had_{q₀}(v, 0) = 0`.
  have hC : ∑ i' ∈ Finset.range (2 ^ q₀), Had q₀ v (2 ^ q₀ - i' - 1) •
        ∑ r ∈ Finset.range (2 ^ d), lvecBlock s A (2 ^ d * i' + r)
      = ∑ i' ∈ Finset.range (2 ^ q₀ - 1), Had q₀ v (2 ^ q₀ - i' - 1) •
          ∑ r ∈ Finset.range (2 ^ d), lvecBlock s A (2 ^ d * i' + r) := by
    refine (Finset.sum_subset (fun x hx => Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 hx) (Nat.sub_le _ _))) ?_).symm
    intro x hx hx'
    rw [Finset.mem_range] at hx hx'
    rw [show 2 ^ q₀ - x - 1 = 0 by omega, Had_zero_index, zero_smul]
  -- Step D: each fibre assembles into one block of Equation (6.1) at parameters `(q₀, 2^d s)`.
  have hbound : ∀ i' < 2 ^ q₀ - 1, ∀ j' < 2 ^ d * s,
      2 * (2 ^ d * s) * i' + 2 * j' + 1 < q₁ := by
    intro i' hi' j' hj'
    have h1 : 2 * (2 ^ d * s) * (i' + 1) = 2 * (2 ^ d * s) * i' + 2 * (2 ^ d * s) := by ring
    have h2 : 2 * (2 ^ d * s) * (i' + 1) ≤ 2 * (2 ^ d * s) * (2 ^ q₀ - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : advLength q₀ (2 ^ d * s) = 2 * (2 ^ d * s) * (2 ^ q₀ - 1) := rfl
    have h4 : advLength q₀ (2 ^ d * s) ≤ q₁ := by rw [hd]; exact hq₁
    omega
  have hD : ∀ i', i' < 2 ^ q₀ - 1 →
      ∑ r ∈ Finset.range (2 ^ d), lvecBlock s A (2 ^ d * i' + r)
        = lvecBlock (2 ^ d * s) (fun n : Fin q₁ => A (Fin.castLE hq n)) i' := by
    intro i' hi'
    rw [lvecBlock_castLE hq A i' (fun j hj => hbound i' hi' j hj), lvecBlock,
      sum_range_mul_reindex (2 ^ d) s, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [lvecBlock]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * s * (2 ^ d * i' + r) + 2 * j
        = 2 * (2 ^ d * s) * i' + 2 * (s * r + j) from by ring]
  rw [hext, hB, hC, Lvec]
  exact Finset.sum_congr rfl fun i' hi' => by rw [hD i' (Finset.mem_range.1 hi')]

/-- **Proposition 6.17 of TR26-179**: `Mvec_J(𝒜,u) = Mvec_J(𝒜_{[q₀]},u)` for all
`u ∈ 𝔽₂^{q₀}`. -/
theorem Mvec_subAdvice {t ℓ q q₀ q₁ : ℕ} (J : Finset (Fin t)) (s : ℕ) (hℓ : q₀ ≤ ℓ)
    (hq : q₁ ≤ q) (hq₁ : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ q₁)
    (A : MixedAdvice ι t ℓ q) (v : F2Vec (Fin q₀)) :
    Mvec J s A (embedLow hℓ v) = Mvec J (2 ^ (ℓ - q₀) * s) (subAdvice hℓ hq A) v := by
  rw [Mvec, Mvec]
  congr 1
  · exact Finset.sum_congr rfl fun c _ => by rw [Lvec_subAdvice hℓ hq hq₁]; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [sum_castLE_of_eq_zero hℓ (fun b => embedLow hℓ v b • A.tensor j b) (fun b hb => by
      rw [embedLow_apply, dif_neg (Nat.not_lt.2 hb), zero_smul])]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hval : (embedLow hℓ v) (Fin.castLE hℓ b) = v b := by
      rw [embedLow_apply]
      exact dif_pos b.2
    rw [hval]
    rfl

/-- **Proposition 6.17 of TR26-179**, the consequence stated in the paper:
`Mspan_J(𝒜, 𝔽₂^{q₀}) = Mspan_J(𝒜_{[q₀]}, 𝔽₂^{q₀}) = σ(𝒜_{[q₀]})`. -/
theorem Mspan_lowSpace {t ℓ q q₀ q₁ : ℕ} (J : Finset (Fin t)) (s : ℕ) (hℓ : q₀ ≤ ℓ)
    (hq : q₁ ≤ q) (hq₁ : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ q₁) (A : MixedAdvice ι t ℓ q) :
    Mspan J s A (lowSpace hℓ) = sigmaAdv J (2 ^ (ℓ - q₀) * s) (subAdvice hℓ hq A) := by
  refine le_antisymm ?_ ?_
  · rintro z hz
    rw [mem_Mspan] at hz
    obtain ⟨u, ⟨v, rfl⟩, rfl⟩ := hz
    exact ⟨v, by rw [mvecLin_apply, Mvec_subAdvice J s hℓ hq hq₁]⟩
  · rintro z ⟨v, rfl⟩
    rw [mem_Mspan]
    exact ⟨embedLow hℓ v, ⟨v, rfl⟩, by rw [mvecLin_apply, Mvec_subAdvice J s hℓ hq hq₁]⟩

/-- Proposition 6.17: `σ(𝒜_{[q₀]}) ⊆ σ(𝒜)`; the sub-advice spans a subspace of the full span.
This is the monotonicity used throughout §§6.3-6.7 (`Q ⊆ L ⊆ L'`). -/
theorem sigmaAdv_subAdvice_le {t ℓ q q₀ q₁ : ℕ} (J : Finset (Fin t)) (s : ℕ) (hℓ : q₀ ≤ ℓ)
    (hq : q₁ ≤ q) (hq₁ : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ q₁) (A : MixedAdvice ι t ℓ q) :
    sigmaAdv J (2 ^ (ℓ - q₀) * s) (subAdvice hℓ hq A) ≤ sigmaAdv J s A := by
  rw [← Mspan_lowSpace J s hℓ hq hq₁, sigmaAdv, Mspan, ← Submodule.map_top]
  exact Submodule.map_mono le_top

/-! ## Notation 6.18

Throughout §§6.2-6.7 the set of critical indices satisfies `|J| ≤ 2`; when `J = {c₁, c₂}` the
paper writes `c₁, c₂` for `{c₁, c₂}` in subscripts, and `c` for `{c}`.  In Lean `J` is always the
explicit `Finset (Fin t)`, so no notation is introduced; the abbreviations below record the two
shapes that occur. -/

/-- Notation 6.18: the one-element critical set `J = {c}`. -/
abbrev critOne {t : ℕ} (c : Fin t) : Finset (Fin t) := {c}

/-- Notation 6.18: the two-element critical set `J = {c₁, c₂}`. -/
abbrev critTwo {t : ℕ} (c₁ c₂ : Fin t) : Finset (Fin t) := {c₁, c₂}

/-! ## Counting tools for §6.2.3

Both cases of Proposition 6.19 are "one uniformly random coordinate makes an `𝔽₂`-valued statistic
unbiased" arguments.  Two tools do the work: an involution that flips the event (Case 1, exact
`1/2`), and the `±1` character sum `∑ (-1)^{g(x)}`, which turns "a sum of `s` independent bilinear
samples" into an `s`-th power (Case 2, the `2^{-s-1}` slack). -/

/-- `2·#{a ∈ T | p a} = #T` whenever `T` carries an involution flipping `p`. -/
theorem two_mul_card_filter_of_involution {α : Type*} (T : Finset α) (p : α → Prop)
    [DecidablePred p] (τ : α → α) (hmap : ∀ a ∈ T, τ a ∈ T) (hinv : ∀ a ∈ T, τ (τ a) = a)
    (hflip : ∀ a ∈ T, (p (τ a) ↔ ¬ p a)) :
    2 * (T.filter p).card = T.card := by
  classical
  have hbij : (T.filter p).card = (T.filter fun a => ¬ p a).card := by
    refine Finset.card_bij (fun a _ => τ a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨hmap a ha.1, fun h => (hflip a ha.1).1 h ha.2⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      have := congrArg τ hab
      rwa [hinv a ha.1, hinv b hb.1] at this
    · intro b hb
      rw [Finset.mem_filter] at hb
      exact ⟨τ b, Finset.mem_filter.2 ⟨hmap b hb.1, (hflip b hb.1).2 hb.2⟩, hinv b hb.1⟩
  have hc := Finset.card_filter_add_card_filter_not (s := T) (p := p)
  omega

/-- An involution flipping the event forces the uniform probability to be exactly `1/2`. -/
theorem finsetProb_eq_half_of_involution {α : Type*} (T : Finset α) (p : α → Prop)
    (hT : T.Nonempty) (τ : α → α) (hmap : ∀ a ∈ T, τ a ∈ T) (hinv : ∀ a ∈ T, τ (τ a) = a)
    (hflip : ∀ a ∈ T, (p (τ a) ↔ ¬ p a)) :
    finsetProb T p = 1 / 2 := by
  classical
  have h := two_mul_card_filter_of_involution T p τ hmap hinv hflip
  have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hT.choose_spec)
  have h' : 2 * ((T.filter p).card : ℝ) = (T.card : ℝ) := by exact_mod_cast congrArg Nat.cast h
  unfold finsetProb
  field_simp
  linarith

/-! ### The `±1` character of `𝔽₂` -/

/-- The nontrivial character `𝔽₂ → {±1} ⊆ ℤ`. -/
def chi (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

@[simp] theorem chi_zero : chi 0 = 1 := rfl

@[simp] theorem chi_one : chi 1 = -1 := rfl

theorem chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by revert x y; decide

theorem chi_ne_zero (x : ZMod 2) : chi x ≠ 0 := by revert x; decide

theorem abs_chi (x : ZMod 2) : |chi x| = 1 := by revert x; decide

theorem chi_sum {κ : Type*} (S : Finset κ) (g : κ → ZMod 2) :
    chi (∑ k ∈ S, g k) = ∏ k ∈ S, chi (g k) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

/-- The character sum counts: `2·#{a ∈ T | g a = 1} = #T - ∑_{a ∈ T} χ(g a)`. -/
theorem two_mul_card_filter_eq_sub_sum_chi {α : Type*} (T : Finset α) (g : α → ZMod 2) :
    2 * ((T.filter fun a => g a = 1).card : ℤ) = (T.card : ℤ) - ∑ a ∈ T, chi (g a) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun a => g a = 1) (fun a => chi (g a))
  have h1 : ∑ a ∈ T.filter (fun a => g a = 1), chi (g a)
      = -((T.filter fun a => g a = 1).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun a ha => by
      rw [(Finset.mem_filter.1 ha).2]; rfl : ∀ a ∈ T.filter (fun a => g a = 1),
        chi (g a) = (-1 : ℤ))]
    simp
  have h2 : ∑ a ∈ T.filter (fun a => ¬ g a = 1), chi (g a)
      = ((T.filter fun a => ¬ g a = 1).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun a ha => by
      have hz : g a = 0 := by
        have := (Finset.mem_filter.1 ha).2
        revert this; generalize g a = z; revert z; decide
      rw [hz]; rfl : ∀ a ∈ T.filter (fun a => ¬ g a = 1), chi (g a) = (1 : ℤ))]
    simp
  have hc := Finset.card_filter_add_card_filter_not (s := T) (p := fun a => g a = 1)
  rw [h1, h2] at hsplit
  have hc' : ((T.filter fun a => g a = 1).card : ℤ) + ((T.filter fun a => ¬ g a = 1).card : ℤ)
      = (T.card : ℤ) := by exact_mod_cast congrArg (Nat.cast (R := ℤ)) hc
  omega

/-! ### Character sums over a subspace of `𝔽₂^ι` -/

/-- The underlying `Finset` of a subspace of `𝔽₂^ι`. -/
def subFinset (V : Submodule (ZMod 2) (F2Vec ι)) : Finset (F2Vec ι) := by
  classical
  exact Finset.univ.filter fun x => x ∈ V

@[simp] theorem mem_subFinset {V : Submodule (ZMod 2) (F2Vec ι)} {x : F2Vec ι} :
    x ∈ subFinset V ↔ x ∈ V := by
  classical
  simp [subFinset]

theorem subFinset_nonempty (V : Submodule (ZMod 2) (F2Vec ι)) : (subFinset V).Nonempty :=
  ⟨0, mem_subFinset.2 V.zero_mem⟩

theorem card_subFinset_pos (V : Submodule (ZMod 2) (F2Vec ι)) : 0 < (subFinset V).card :=
  Finset.card_pos.2 (subFinset_nonempty V)

/-- If an additive `𝔽₂`-valued function is nonzero somewhere on a subspace, its character sum
over that subspace vanishes. -/
theorem sum_chi_eq_zero_of_exists {V : Submodule (ZMod 2) (F2Vec ι)} (φ : F2Vec ι → ZMod 2)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) {z₀ : F2Vec ι} (hz₀ : z₀ ∈ V) (hφ : φ z₀ = 1) :
    ∑ z ∈ subFinset V, chi (φ z) = 0 := by
  classical
  have hhalf := two_mul_card_filter_of_involution (subFinset V) (fun z => φ z = 1)
    (fun z => z + z₀)
    (fun a ha => mem_subFinset.2 (V.add_mem (mem_subFinset.1 ha) hz₀))
    (fun a _ => by
      funext i
      have hself : z₀ i + z₀ i = 0 := CharTwo.add_self_eq_zero _
      simp only [Pi.add_apply, add_assoc, hself, add_zero])
    (fun a _ => by
      rw [hadd, hφ]
      generalize φ a = z
      revert z; decide)
  have hkey := two_mul_card_filter_eq_sub_sum_chi (subFinset V) φ
  have hhalf' : 2 * (((subFinset V).filter fun z => φ z = 1).card : ℤ)
      = ((subFinset V).card : ℤ) := by exact_mod_cast congrArg (Nat.cast (R := ℤ)) hhalf
  omega

/-- The character sum of a biadditive form over `V × V`: it is `|V|·k` with `k` the number of
left-degenerate vectors, and `2k ≤ |V|` as soon as the form is nonzero somewhere. -/
theorem two_mul_abs_sum_chi_bilin_le {V : Submodule (ZMod 2) (F2Vec ι)}
    (B : F2Vec ι → F2Vec ι → ZMod 2)
    (hl : ∀ x y z, B (x + y) z = B x z + B y z)
    (hr : ∀ x y z, B x (y + z) = B x y + B x z)
    {y₀ z₀ : F2Vec ι} (hy₀ : y₀ ∈ V) (hz₀ : z₀ ∈ V) (hB : B y₀ z₀ = 1) :
    2 * |∑ p ∈ subFinset V ×ˢ subFinset V, chi (B p.1 p.2)| ≤ ((subFinset V).card : ℤ) ^ 2 := by
  classical
  set n := (subFinset V).card with hn
  set K := (subFinset V).filter fun y => ∀ z ∈ subFinset V, B y z = 0 with hK
  -- The inner sum is `n` on `K` and `0` off `K`.
  have hsum : ∑ p ∈ subFinset V ×ˢ subFinset V, chi (B p.1 p.2) = (K.card : ℤ) * (n : ℤ) := by
    rw [Finset.sum_product]
    rw [← Finset.sum_filter_add_sum_filter_not (subFinset V)
      (fun y => ∀ z ∈ subFinset V, B y z = 0) (fun y => ∑ z ∈ subFinset V, chi (B y z))]
    have hin : ∑ y ∈ K, ∑ z ∈ subFinset V, chi (B y z) = (K.card : ℤ) * (n : ℤ) := by
      have hconst : ∀ y ∈ K, ∑ z ∈ subFinset V, chi (B y z) = (n : ℤ) := by
        intro y hy
        have : ∀ z ∈ subFinset V, chi (B y z) = (1 : ℤ) := fun z hz => by
          rw [(Finset.mem_filter.1 hy).2 z hz]; rfl
        rw [Finset.sum_congr rfl this]
        simp [hn]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hout : ∑ y ∈ (subFinset V).filter (fun y => ¬ ∀ z ∈ subFinset V, B y z = 0),
        ∑ z ∈ subFinset V, chi (B y z) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [Finset.mem_filter] at hy
      obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z ∈ subFinset V, B y z ≠ 0 := by
        by_contra hcon
        exact hy.2 fun z hz => by
          by_contra h
          exact hcon ⟨z, hz, h⟩
      have hone : B y z₁ = 1 := by revert hz₁'; generalize B y z₁ = w; revert w; decide
      exact sum_chi_eq_zero_of_exists (V := V) (fun z => B y z) (fun x x' => hr y x x')
        (mem_subFinset.1 hz₁) hone
    rw [hK, hin, hout, add_zero]
  -- `2|K| ≤ n`, because translating by `y₀` injects `K` into its complement.
  have hKcard : 2 * K.card ≤ n := by
    have hinj : ∀ y ∈ K, y + y₀ ∈ (subFinset V) \ K := by
      intro y hy
      rw [hK, Finset.mem_filter] at hy
      rw [Finset.mem_sdiff]
      refine ⟨mem_subFinset.2 (V.add_mem (mem_subFinset.1 hy.1) hy₀), ?_⟩
      rw [hK, Finset.mem_filter]
      rintro ⟨-, hcon⟩
      have := hcon z₀ (mem_subFinset.2 hz₀)
      rw [hl, hy.2 z₀ (mem_subFinset.2 hz₀), hB, zero_add] at this
      exact absurd this (by decide)
    have hcard : K.card ≤ ((subFinset V) \ K).card := by
      refine Finset.card_le_card_of_injOn (fun y => y + y₀) hinj ?_
      intro a _ b _ hab
      simpa using hab
    have hKsub : K ⊆ subFinset V := Finset.filter_subset _ _
    have := Finset.card_sdiff_add_card_eq_card hKsub
    omega
  rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (K.card : ℤ)),
    abs_of_nonneg (by positivity : (0 : ℤ) ≤ (n : ℤ))]
  have h2 : (2 : ℤ) * (K.card : ℤ) ≤ (n : ℤ) := by exact_mod_cast hKcard
  nlinarith [Int.natCast_nonneg n, Int.natCast_nonneg K.card]

/-- Iterating over `s` independent pairs: the character sum of `∑_{j<s} B(y_j,z_j)` over
`(V × V)^s` is the `s`-th power of the single-pair character sum. -/
theorem sum_chi_piFinset {V : Submodule (ZMod 2) (F2Vec ι)}
    (B : F2Vec ι → F2Vec ι → ZMod 2) (s : ℕ) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin s => subFinset V ×ˢ subFinset V),
        chi (∑ j : Fin s, B (p j).1 (p j).2)
      = (∑ pr ∈ subFinset V ×ˢ subFinset V, chi (B pr.1 pr.2)) ^ s := by
  classical
  have h := Finset.prod_univ_sum (ι := Fin s) (fun _ : Fin s => subFinset V ×ˢ subFinset V)
    (fun (_ : Fin s) (pr : F2Vec ι × F2Vec ι) => chi (B pr.1 pr.2))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  exact Finset.sum_congr rfl fun p _ => chi_sum _ _

/-- **Proposition 6.19 of TR26-179, the Case 2 counting core.**  For a biadditive
`B` that is nonzero somewhere on `V × V` and any offset `ε ∈ 𝔽₂`, the probability that
`ε + ∑_{j<s} B(y_j, z_j) = 1`, over `s` independent uniform pairs from `V`, is within
`2^{-s-1}` of `1/2`.  This is the paper's "`X` or its negation" estimate. -/
theorem abs_finsetProb_pairSum_sub_half_le {V : Submodule (ZMod 2) (F2Vec ι)}
    (B : F2Vec ι → F2Vec ι → ZMod 2)
    (hl : ∀ x y z, B (x + y) z = B x z + B y z)
    (hr : ∀ x y z, B x (y + z) = B x y + B x z)
    {y₀ z₀ : F2Vec ι} (hy₀ : y₀ ∈ V) (hz₀ : z₀ ∈ V) (hB : B y₀ z₀ = 1) (s : ℕ) (ε : ZMod 2) :
    |finsetProb (Fintype.piFinset fun _ : Fin s => subFinset V ×ˢ subFinset V)
        (fun p => ε + ∑ j : Fin s, B (p j).1 (p j).2 = 1) - 1 / 2| ≤ (1 / 2 : ℝ) ^ (s + 1) := by
  classical
  have hmpos : 0 < (subFinset V).card := card_subFinset_pos V
  set P := Fintype.piFinset fun _ : Fin s => subFinset V ×ˢ subFinset V with hP
  set S : ℤ := ∑ pr ∈ subFinset V ×ˢ subFinset V, chi (B pr.1 pr.2) with hS
  have hcardP : P.card = ((subFinset V).card ^ 2) ^ s := by
    rw [hP, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_product, ← pow_two]
  have hNpos : 0 < P.card := by rw [hcardP]; positivity
  have hNR : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hNpos
  have hpi : ∑ p ∈ P, chi (∑ j : Fin s, B (p j).1 (p j).2) = S ^ s := by
    rw [hP, hS]; exact sum_chi_piFinset B s
  have hchar : ∑ p ∈ P, chi (ε + ∑ j : Fin s, B (p j).1 (p j).2) = chi ε * S ^ s := by
    rw [← hpi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => chi_add _ _
  have hcount := two_mul_card_filter_eq_sub_sum_chi P
    (fun p => ε + ∑ j : Fin s, B (p j).1 (p j).2)
  rw [hchar] at hcount
  -- `2^s · |S|^s ≤ (|V|^2)^s = |P|`.
  have hbound : (2 : ℤ) ^ s * |S| ^ s ≤ (P.card : ℤ) := by
    have h1 : 2 * |S| ≤ ((subFinset V).card : ℤ) ^ 2 :=
      two_mul_abs_sum_chi_bilin_le B hl hr hy₀ hz₀ hB
    have h2 : (2 * |S|) ^ s ≤ (((subFinset V).card : ℤ) ^ 2) ^ s :=
      pow_le_pow_left₀ (by positivity) h1 s
    rw [mul_pow] at h2
    rw [hcardP]
    push_cast
    exact h2
  have habs : |((chi ε * S ^ s : ℤ) : ℝ)| ≤ (P.card : ℝ) / 2 ^ s := by
    have h1 : |chi ε * S ^ s| = |S| ^ s := by rw [abs_mul, abs_chi, one_mul, abs_pow]
    have h2 : (((2 : ℤ) ^ s * |S| ^ s : ℤ) : ℝ) ≤ ((P.card : ℤ) : ℝ) := by exact_mod_cast hbound
    rw [← Int.cast_abs, h1, le_div_iff₀ (by positivity)]
    push_cast at h2 ⊢
    linarith
  have hcR : 2 * ((P.filter fun p => ε + ∑ j : Fin s, B (p j).1 (p j).2 = 1).card : ℝ)
      = (P.card : ℝ) - ((chi ε * S ^ s : ℤ) : ℝ) := by exact_mod_cast hcount
  have hgoal : ((P.filter fun p => ε + ∑ j : Fin s, B (p j).1 (p j).2 = 1).card : ℝ)
        / (P.card : ℝ) - 1 / 2
      = -(((chi ε * S ^ s : ℤ) : ℝ)) / (2 * (P.card : ℝ)) := by
    field_simp
    linarith [hcR]
  rw [finsetProb_eq_card_div,
    hgoal, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * (P.card : ℝ)),
    div_le_iff₀ (by positivity)]
  have hrw : (1 / 2 : ℝ) ^ (s + 1) * (2 * (P.card : ℝ)) = (P.card : ℝ) / 2 ^ s := by
    rw [pow_succ, div_pow, one_pow]
    field_simp
  rw [hrw]
  exact habs

/-! ### Total probability over the fibres of a refinement map -/

/-- Two-sided law of total probability: if the event `Ev` forces `Good` on the fibre label, and
on every `Good` fibre the conditional probability of `Ev` lies in `[L, U]`, then
`L · P[Good ∘ g] ≤ P[Ev] ≤ U · P[Good ∘ g]`.  This is the induction step of Corollary 6.21. -/
theorem finsetProb_bounds_of_fiberwise {α β : Type*} [DecidableEq β] (T : Finset α) (g : α → β)
    (Ev : α → Prop) (Good : β → Prop) {L U : ℝ} (hL : 0 ≤ L)
    (hEvGood : ∀ a ∈ T, Ev a → Good (g a))
    (hbnd : ∀ b ∈ T.image g, Good b →
      L ≤ finsetProb (T.filter fun a => g a = b) Ev ∧
        finsetProb (T.filter fun a => g a = b) Ev ≤ U) :
    L * finsetProb T (fun a => Good (g a)) ≤ finsetProb T Ev ∧
      finsetProb T Ev ≤ U * finsetProb T (fun a => Good (g a)) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [finsetProb]
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hTne
  -- The fibre decomposition of both counts.
  have hEvsum : ((T.filter Ev).card : ℝ)
      = ∑ b ∈ T.image g, ((((T.filter fun a => g a = b).filter Ev).card : ℕ) : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := T.filter Ev) (t := T.image g)
      (fun x hx => Finset.mem_image.2 ⟨x, (Finset.mem_filter.1 hx).1, rfl⟩)
    have h' : ∀ b, ((T.filter Ev).filter fun a => g a = b)
        = ((T.filter fun a => g a = b).filter Ev) := by
      intro b
      ext a
      simp only [Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl (fun b _ => congrArg Finset.card (h' b))] at h
    have hc := congrArg (Nat.cast (R := ℝ)) h
    push_cast at hc
    exact hc
  have hGoodsum : ((T.filter fun a => Good (g a)).card : ℝ)
      = ∑ b ∈ T.image g,
          (if Good b then ((T.filter fun a => g a = b).card : ℝ) else 0) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := T.filter fun a => Good (g a))
      (t := T.image g) (fun x hx => Finset.mem_image.2 ⟨x, (Finset.mem_filter.1 hx).1, rfl⟩)
    have hR : ((T.filter fun a => Good (g a)).card : ℝ)
        = ∑ b ∈ T.image g,
            (((T.filter fun a => Good (g a)).filter fun a => g a = b).card : ℝ) := by
      have hc := congrArg (Nat.cast (R := ℝ)) h
      push_cast at hc
      exact hc
    rw [hR]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : Good b
    · rw [if_pos hb]
      have heq : ((T.filter fun a => Good (g a)).filter fun a => g a = b)
          = (T.filter fun a => g a = b) := by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨ha, -⟩, hgb⟩; exact ⟨ha, hgb⟩
        · rintro ⟨ha, hgb⟩; exact ⟨⟨ha, by rw [hgb]; exact hb⟩, hgb⟩
      rw [heq]
    · rw [if_neg hb]
      have heq : ((T.filter fun a => Good (g a)).filter fun a => g a = b) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨-, hga⟩, hgb⟩
        exact hb (hgb ▸ hga)
      rw [heq, Finset.card_empty, Nat.cast_zero]
  -- Termwise bounds.
  have hterm : ∀ b ∈ T.image g,
      L * (if Good b then ((T.filter fun a => g a = b).card : ℝ) else 0)
          ≤ (((T.filter fun a => g a = b).filter Ev).card : ℝ) ∧
        (((T.filter fun a => g a = b).filter Ev).card : ℝ)
          ≤ U * (if Good b then ((T.filter fun a => g a = b).card : ℝ) else 0) := by
    intro b hb
    by_cases hgb : Good b
    · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hb
      have hfib : (T.filter fun a => g a = g a₀).Nonempty :=
        ⟨a₀, Finset.mem_filter.2 ⟨ha₀, rfl⟩⟩
      have hfibR : (0 : ℝ) < ((T.filter fun a => g a = g a₀).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 hfib
      obtain ⟨hlo, hhi⟩ := hbnd _ hb hgb
      rw [finsetProb_eq_card_div, le_div_iff₀ hfibR] at hlo
      rw [finsetProb_eq_card_div, div_le_iff₀ hfibR] at hhi
      rw [if_pos hgb]
      exact ⟨by linarith, by linarith⟩
    · rw [if_neg hgb, mul_zero, mul_zero]
      have hempty : (T.filter fun a => g a = b).filter Ev = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨ha, hga⟩, hev⟩
        exact hgb (hga ▸ hEvGood a ha hev)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact ⟨le_refl 0, le_refl 0⟩
  have hlo : L * ((T.filter fun a => Good (g a)).card : ℝ) ≤ ((T.filter Ev).card : ℝ) := by
    rw [hEvsum, hGoodsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun b hb => (hterm b hb).1
  have hhi : ((T.filter Ev).card : ℝ) ≤ U * ((T.filter fun a => Good (g a)).card : ℝ) := by
    rw [hEvsum, hGoodsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun b hb => (hterm b hb).2
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div]
  have hinv : (0 : ℝ) ≤ (T.card : ℝ)⁻¹ := le_of_lt (inv_pos.2 hTpos)
  constructor
  · rw [mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hlo hinv
  · rw [mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hhi hinv

/-! ### Transporting a `finsetProb` along a bijection, and averaging over a product -/

/-- A bijection between two finite sample spaces transports uniform probabilities. -/
theorem finsetProb_eq_of_bij {α β : Type*} (T : Finset α) (S : Finset β) (F : β → α)
    (hF : ∀ b ∈ S, F b ∈ T) (hinj : ∀ b ∈ S, ∀ b' ∈ S, F b = F b' → b = b')
    (hsurj : ∀ a ∈ T, ∃ b ∈ S, F b = a) (Q : α → Prop) :
    finsetProb T Q = finsetProb S fun b => Q (F b) := by
  classical
  have hc : S.card = T.card :=
    Finset.card_bij (fun b _ => F b) hF (fun a ha b hb => hinj a ha b hb)
      (fun a ha => by obtain ⟨b, hb, hbe⟩ := hsurj a ha; exact ⟨b, hb, hbe⟩)
  have hfilter : (S.filter fun b => Q (F b)).card = (T.filter Q).card := by
    refine Finset.card_bij (fun b _ => F b) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨hF b hb.1, hb.2⟩
    · intro b hb b' hb' h
      rw [Finset.mem_filter] at hb hb'
      exact hinj b hb.1 b' hb'.1 h
    · intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨b, hb, rfl⟩ := hsurj a ha.1
      exact ⟨b, Finset.mem_filter.2 ⟨hb, ha.2⟩, rfl⟩
  unfold finsetProb
  rw [hc, hfilter]

/-- Averaging a fibrewise estimate over a product sample space. -/
theorem abs_finsetProb_product_sub_le {β γ : Type*} (T₀ : Finset β) (P : Finset γ)
    (hT₀ : T₀.Nonempty) (Q : β → γ → Prop) (x r : ℝ)
    (h : ∀ b ∈ T₀, |finsetProb P (Q b) - x| ≤ r) :
    |finsetProb (T₀ ×ˢ P) (fun z => Q z.1 z.2) - x| ≤ r := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · have hx : ∀ b ∈ T₀, |(0 : ℝ) - x| ≤ r := by
      intro b hb
      have := h b hb
      simpa [finsetProb] using this
    obtain ⟨b, hb⟩ := hT₀
    simpa [finsetProb] using hx b hb
  have hT₀R : (0 : ℝ) < (T₀.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hT₀
  have hPR : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hP
  have hcard : ((T₀ ×ˢ P).filter fun z => Q z.1 z.2).card
      = ∑ b ∈ T₀, (P.filter fun g => Q b g).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm
  have hg : ∀ b : β, finsetProb P (Q b) = ((P.filter (Q b)).card : ℝ) / (P.card : ℝ) :=
    fun _ => rfl
  have hprob : finsetProb (T₀ ×ˢ P) (fun z => Q z.1 z.2)
      = (∑ b ∈ T₀, finsetProb P (Q b)) / (T₀.card : ℝ) := by
    have hL : finsetProb (T₀ ×ˢ P) (fun z => Q z.1 z.2)
        = (∑ b ∈ T₀, ((P.filter (Q b)).card : ℝ)) / ((T₀.card : ℝ) * (P.card : ℝ)) := by
      unfold finsetProb
      rw [hcard, Finset.card_product]
      push_cast
      rfl
    rw [hL, Finset.sum_congr rfl (fun b (_ : b ∈ T₀) => hg b), ← Finset.sum_div, div_div,
      mul_comm (P.card : ℝ)]
  rw [hprob]
  have hsum : |(∑ b ∈ T₀, finsetProb P (Q b)) - (T₀.card : ℝ) * x| ≤ (T₀.card : ℝ) * r := by
    have h1 : (∑ b ∈ T₀, finsetProb P (Q b)) - (T₀.card : ℝ) * x
        = ∑ b ∈ T₀, (finsetProb P (Q b) - x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    calc |∑ b ∈ T₀, (finsetProb P (Q b) - x)| ≤ ∑ b ∈ T₀, |finsetProb P (Q b) - x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ T₀, r := Finset.sum_le_sum h
      _ = (T₀.card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : (∑ b ∈ T₀, finsetProb P (Q b)) / (T₀.card : ℝ) - x
      = ((∑ b ∈ T₀, finsetProb P (Q b)) - (T₀.card : ℝ) * x) / (T₀.card : ℝ) := by
    field_simp
  rw [hsplit, abs_div, abs_of_pos hT₀R, div_le_iff₀ hT₀R]
  calc |(∑ b ∈ T₀, finsetProb P (Q b)) - (T₀.card : ℝ) * x| ≤ (T₀.card : ℝ) * r := hsum
    _ = r * (T₀.card : ℝ) := by ring

/-! ### Extending and perturbing advice sequences

Proposition 6.19 conditions on a sub-advice and lets the remaining coordinates run freely.  Two
perturbations are needed: adding a tensor to one *late* tensor coordinate `a^{(j,b)}` (Case 1),
and overwriting the `2s` *late* vector coordinates of one block of Equation (6.1) (Case 2). -/

/-- Definition 6.16: the canonical extension of a sub-advice by zeros.  It witnesses that the
conditioning event of Proposition 6.19 is not null. -/
def extendAdvice {t ℓ q q₀ q₁ : ℕ} (_hℓ : q₀ ≤ ℓ) (_hq : q₁ ≤ q) (A' : MixedAdvice ι t q₀ q₁) :
    MixedAdvice ι t ℓ q where
  tensor j b := if h : (b : ℕ) < q₀ then A'.tensor j ⟨b, h⟩ else 0
  vec j m := if h : (m : ℕ) < q₁ then A'.vec j ⟨m, h⟩ else 0

@[simp] theorem extendAdvice_tensor {t ℓ q q₀ q₁ : ℕ} (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (A' : MixedAdvice ι t q₀ q₁) (j : Fin t) (b : Fin ℓ) :
    (extendAdvice (ℓ := ℓ) (q := q) hℓ hq A').tensor j b
      = if h : (b : ℕ) < q₀ then A'.tensor j ⟨b, h⟩ else 0 := rfl

@[simp] theorem extendAdvice_vec {t ℓ q q₀ q₁ : ℕ} (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (A' : MixedAdvice ι t q₀ q₁) (j : Fin t) (m : Fin q) :
    (extendAdvice (ℓ := ℓ) (q := q) hℓ hq A').vec j m
      = if h : (m : ℕ) < q₁ then A'.vec j ⟨m, h⟩ else 0 := rfl

theorem subAdvice_extendAdvice {t ℓ q q₀ q₁ : ℕ} (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (A' : MixedAdvice ι t q₀ q₁) :
    subAdvice (ι := ι) (t := t) hℓ hq (extendAdvice hℓ hq A') = A' := by
  refine MixedAdvice.ext (funext fun j => funext fun b => ?_) (funext fun j => funext fun m => ?_)
  · rw [subAdvice_tensor, extendAdvice_tensor, dif_pos (show ((Fin.castLE hℓ b : Fin ℓ) : ℕ) < q₀
      from b.2)]
    exact congrArg (A'.tensor j) (Fin.ext rfl)
  · rw [subAdvice_vec, extendAdvice_vec, dif_pos (show ((Fin.castLE hq m : Fin q) : ℕ) < q₁
      from m.2)]
    exact congrArg (A'.vec j) (Fin.ext rfl)

theorem isAdvice_extendAdvice {t ℓ q q₀ q₁ : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q) {A' : MixedAdvice ι t q₀ q₁} (hA' : IsAdvice J Es A') :
    IsAdvice J Es (extendAdvice (ℓ := ℓ) (q := q) hℓ hq A') := by
  constructor
  · intro j hj
    refine ⟨fun b => ?_, fun m => ?_⟩
    · rw [extendAdvice_tensor]
      split
      · exact (hA'.1 j hj).1 _
      · exact Submodule.zero_mem _
    · rw [extendAdvice_vec]
      split
      · exact (hA'.1 j hj).2 _
      · rfl
  · intro c hc
    refine ⟨fun m => ?_, fun b => ?_⟩
    · rw [extendAdvice_vec]
      split
      · exact (hA'.2 c hc).1 _
      · exact Submodule.zero_mem _
    · rw [extendAdvice_tensor]
      split
      · exact (hA'.2 c hc).2 _
      · rfl

/-- The conditioning event of Proposition 6.19 has positive probability: every sub-advice of
`𝒜_J(ℰ', q₀, 2^{ℓ-q₀}s)` extends to an advice sequence of `𝒜_J(ℰ', ℓ, s)`. -/
theorem conditioned_nonempty {t ℓ q q₀ q₁ : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q) {A' : MixedAdvice ι t q₀ q₁} (hA' : IsAdvice J Es A') :
    ((adviceFinset (q := q) (ℓ := ℓ) J Es).filter fun A => subAdvice hℓ hq A = A').Nonempty :=
  ⟨extendAdvice hℓ hq A', Finset.mem_filter.2
    ⟨mem_adviceFinset.2 (isAdvice_extendAdvice hℓ hq hA'), subAdvice_extendAdvice hℓ hq A'⟩⟩

/-! ### Case 1: perturbing a single late tensor coordinate -/

/-- Adding `z` to the single tensor coordinate `a^{(j,b)}` of an advice sequence. -/
def addTensorAt {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (j : Fin t) (b : Fin ℓ)
    (z : F2Vec (ι × ι)) : MixedAdvice ι t ℓ q where
  tensor j' b' := if j' = j ∧ b' = b then A.tensor j' b' + z else A.tensor j' b'
  vec := A.vec

@[simp] theorem addTensorAt_vec {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (j : Fin t) (b : Fin ℓ)
    (z : F2Vec (ι × ι)) : (addTensorAt A j b z).vec = A.vec := rfl

theorem addTensorAt_tensor {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (j : Fin t) (b : Fin ℓ)
    (z : F2Vec (ι × ι)) (j' : Fin t) (b' : Fin ℓ) :
    (addTensorAt A j b z).tensor j' b'
      = if j' = j ∧ b' = b then A.tensor j' b' + z else A.tensor j' b' := rfl

theorem addTensorAt_addTensorAt {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (j : Fin t) (b : Fin ℓ)
    (z : F2Vec (ι × ι)) : addTensorAt (addTensorAt A j b z) j b z = A := by
  refine MixedAdvice.ext (funext fun j' => funext fun b' => ?_) rfl
  rw [addTensorAt_tensor, addTensorAt_tensor]
  by_cases h : j' = j ∧ b' = b
  · rw [if_pos h, if_pos h]
    funext i
    have : z i + z i = 0 := CharTwo.add_self_eq_zero _
    simp only [Pi.add_apply, add_assoc, this, add_zero]
  · rw [if_neg h, if_neg h]

theorem subAdvice_addTensorAt {t ℓ q q₀ q₁ : ℕ} (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (A : MixedAdvice ι t ℓ q) (j : Fin t) {b : Fin ℓ} (hb : q₀ ≤ (b : ℕ))
    (z : F2Vec (ι × ι)) :
    subAdvice hℓ hq (addTensorAt A j b z) = subAdvice hℓ hq A := by
  refine MixedAdvice.ext (funext fun j' => funext fun b' => ?_) rfl
  rw [subAdvice_tensor, subAdvice_tensor, addTensorAt_tensor, if_neg]
  rintro ⟨-, h2⟩
  have : ((Fin.castLE hℓ b' : Fin ℓ) : ℕ) = (b : ℕ) := by rw [h2]
  have hb' : (b' : ℕ) < q₀ := b'.2
  simp only [Fin.val_castLE] at this
  omega

theorem isAdvice_addTensorAt {t ℓ q : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {A : MixedAdvice ι t ℓ q} (hA : IsAdvice J Es A) {j : Fin t} (hj : j ∉ J) (b : Fin ℓ)
    {z : F2Vec (ι × ι)} (hz : z ∈ coordSubspace (Es j ×ˢ Es j)) :
    IsAdvice J Es (addTensorAt A j b z) := by
  constructor
  · intro j' hj'
    refine ⟨fun b' => ?_, fun m => (hA.1 j' hj').2 m⟩
    rw [addTensorAt_tensor]
    by_cases h : j' = j ∧ b' = b
    · rw [if_pos h]
      obtain ⟨rfl, -⟩ := h
      exact Submodule.add_mem _ ((hA.1 j' hj').1 b') hz
    · rw [if_neg h]
      exact (hA.1 j' hj').1 b'
  · intro c hc
    refine ⟨fun m => (hA.2 c hc).1 m, fun b' => ?_⟩
    rw [addTensorAt_tensor, if_neg, (hA.2 c hc).2 b']
    rintro ⟨rfl, -⟩
    exact hj hc

/-- Definition 6.14: perturbing `a^{(j,b)}` for `j ∉ J` shifts `Mvec_J(𝒜,u)` by `u_b · (j-block of
`z`)`.  This is the linear dependence Case 1 of Proposition 6.19 exploits. -/
theorem Mvec_addTensorAt {t ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q)
    {j : Fin t} (hj : j ∉ J) (b : Fin ℓ) (z : F2Vec (ι × ι)) (u : F2Vec (Fin ℓ)) :
    Mvec J s (addTensorAt A j b z) u = Mvec J s A u + u b • block j z := by
  classical
  have hjmem : j ∈ Jᶜ := Finset.mem_compl.2 hj
  have hterm : ∀ j' ∈ Jᶜ, j' ≠ j →
      (∑ b' : Fin ℓ, u b' • (addTensorAt A j b z).tensor j' b')
        = ∑ b' : Fin ℓ, u b' • A.tensor j' b' := by
    intro j' _ hne
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [addTensorAt_tensor, if_neg (by rintro ⟨h, -⟩; exact hne h)]
  have hat : (∑ b' : Fin ℓ, u b' • (addTensorAt A j b z).tensor j b')
      = (∑ b' : Fin ℓ, u b' • A.tensor j b') + u b • z := by
    have hpt : ∀ b' : Fin ℓ, u b' • (addTensorAt A j b z).tensor j b'
        = u b' • A.tensor j b' + (if b' = b then u b • z else 0) := by
      intro b'
      by_cases h : b' = b
      · subst h
        rw [addTensorAt_tensor, if_pos ⟨rfl, rfl⟩, smul_add, if_pos rfl]
      · rw [addTensorAt_tensor, if_neg (by rintro ⟨-, h2⟩; exact h h2), if_neg h, add_zero]
    rw [Finset.sum_congr rfl fun b' _ => hpt b', Finset.sum_add_distrib]
    congr 1
    simp
  rw [Mvec, Mvec, addTensorAt_vec, ← Finset.sum_erase_add _ _ hjmem,
    ← Finset.sum_erase_add _ _ hjmem, hat, map_add]
  rw [Finset.sum_congr rfl fun j' hj' =>
    congrArg (block j') (hterm j' (Finset.mem_of_mem_erase hj') (Finset.ne_of_mem_erase hj'))]
  rw [map_smul]
  abel

/-! ### Case 2: perturbing the `2s` late vector coordinates of one block of Equation (6.1) -/

/-- The `k`-th of the `s` pairs, with the out-of-range convention `0`. -/
def pairAt {s : ℕ} (p : Fin s → F2Vec ι × F2Vec ι) (k : ℕ) : F2Vec ι × F2Vec ι :=
  if h : k < s then p ⟨k, h⟩ else 0

theorem pairAt_coe {s : ℕ} (p : Fin s → F2Vec ι × F2Vec ι) (j : Fin s) :
    pairAt p (j : ℕ) = p j := dif_pos j.2

/-- The `d`-th of the `2s` vectors packed into the `s` pairs `p`. -/
def pairEntry {s : ℕ} (p : Fin s → F2Vec ι × F2Vec ι) (d : ℕ) : F2Vec ι :=
  if d % 2 = 0 then (pairAt p (d / 2)).1 else (pairAt p (d / 2)).2

theorem pairEntry_even {s : ℕ} (p : Fin s → F2Vec ι × F2Vec ι) (j : Fin s) :
    pairEntry p (2 * (j : ℕ)) = (p j).1 := by
  rw [pairEntry, if_pos (by omega), show 2 * (j : ℕ) / 2 = (j : ℕ) by omega, pairAt_coe]

theorem pairEntry_odd {s : ℕ} (p : Fin s → F2Vec ι × F2Vec ι) (j : Fin s) :
    pairEntry p (2 * (j : ℕ) + 1) = (p j).2 := by
  rw [pairEntry, if_neg (by omega), show (2 * (j : ℕ) + 1) / 2 = (j : ℕ) by omega, pairAt_coe]

@[simp] theorem pairEntry_zero {s : ℕ} (d : ℕ) :
    pairEntry (0 : Fin s → F2Vec ι × F2Vec ι) d = 0 := by
  have h0 : pairAt (0 : Fin s → F2Vec ι × F2Vec ι) (d / 2) = 0 := by
    rw [pairAt]; split <;> rfl
  rw [pairEntry, h0]
  split <;> rfl

theorem pairEntry_mem {s : ℕ} {S : Finset ι} {p : Fin s → F2Vec ι × F2Vec ι}
    (hp : ∀ j, (p j).1 ∈ coordSubspace S ∧ (p j).2 ∈ coordSubspace S) (d : ℕ) :
    pairEntry p d ∈ coordSubspace S := by
  have hat : pairAt p (d / 2) = 0 ∨ ∃ j : Fin s, pairAt p (d / 2) = p j := by
    rw [pairAt]
    split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  rw [pairEntry]
  rcases hat with h | ⟨j, hj⟩
  · rw [h]; split <;> exact Submodule.zero_mem _
  · rw [hj]; split
    · exact (hp j).1
    · exact (hp j).2

/-- Reading the `2s` entries `start, …, start+2s-1` of the `c`-th vector component as `s`
pairs — the `i`-th block of Equation (6.1) when `start = 2si`. -/
def critPairs {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t) (start s : ℕ) :
    Fin s → F2Vec ι × F2Vec ι :=
  fun j => (advEntry (A.vec c) (start + 2 * (j : ℕ)), advEntry (A.vec c) (start + 2 * (j : ℕ) + 1))

/-- Overwriting those `2s` entries. -/
def setPairs {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t) (start s : ℕ)
    (p : Fin s → F2Vec ι × F2Vec ι) : MixedAdvice ι t ℓ q where
  tensor := A.tensor
  vec j m := if j = c ∧ start ≤ (m : ℕ) ∧ (m : ℕ) < start + 2 * s
    then pairEntry p ((m : ℕ) - start) else A.vec j m

@[simp] theorem setPairs_tensor {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t) (start s : ℕ)
    (p : Fin s → F2Vec ι × F2Vec ι) : (setPairs A c start s p).tensor = A.tensor := rfl

theorem setPairs_vec {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t) (start s : ℕ)
    (p : Fin s → F2Vec ι × F2Vec ι) (j : Fin t) (m : Fin q) :
    (setPairs A c start s p).vec j m
      = if j = c ∧ start ≤ (m : ℕ) ∧ (m : ℕ) < start + 2 * s
        then pairEntry p ((m : ℕ) - start) else A.vec j m := rfl

theorem advEntry_coe {q : ℕ} (g : Fin q → F2Vec ι) (m : Fin q) : advEntry g (m : ℕ) = g m :=
  dif_pos m.2

theorem setPairs_setPairs {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t) (start s : ℕ)
    (p p' : Fin s → F2Vec ι × F2Vec ι) :
    setPairs (setPairs A c start s p) c start s p' = setPairs A c start s p' := by
  refine MixedAdvice.ext rfl (funext fun j => funext fun m => ?_)
  by_cases h : j = c ∧ start ≤ (m : ℕ) ∧ (m : ℕ) < start + 2 * s
  · rw [setPairs_vec, if_pos h, setPairs_vec, if_pos h]
  · rw [setPairs_vec, if_neg h, setPairs_vec, if_neg h, setPairs_vec, if_neg h]

theorem critPairs_setPairs {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t) {start s : ℕ}
    (hq : start + 2 * s ≤ q) (p : Fin s → F2Vec ι × F2Vec ι) :
    critPairs (setPairs A c start s p) c start s = p := by
  funext j
  have h1 : start + 2 * (j : ℕ) < q := by have := j.2; omega
  have h2 : start + 2 * (j : ℕ) + 1 < q := by have := j.2; omega
  have hc1 : ((⟨start + 2 * (j : ℕ), h1⟩ : Fin q) : ℕ) = start + 2 * (j : ℕ) := rfl
  have hc2 : ((⟨start + 2 * (j : ℕ) + 1, h2⟩ : Fin q) : ℕ) = start + 2 * (j : ℕ) + 1 := rfl
  have hjs : (j : ℕ) < s := j.2
  refine Prod.ext ?_ ?_
  · rw [critPairs, advEntry_of_lt _ h1, setPairs_vec,
      if_pos ⟨rfl, by rw [hc1]; omega, by rw [hc1]; omega⟩, hc1,
      show start + 2 * (j : ℕ) - start = 2 * (j : ℕ) by omega, pairEntry_even]
  · rw [critPairs, advEntry_of_lt _ h2, setPairs_vec,
      if_pos ⟨rfl, by rw [hc2]; omega, by rw [hc2]; omega⟩, hc2,
      show start + 2 * (j : ℕ) + 1 - start = 2 * (j : ℕ) + 1 by omega, pairEntry_odd]

theorem setPairs_critPairs {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t) {start s : ℕ}
    (hq : start + 2 * s ≤ q) :
    setPairs A c start s (critPairs A c start s) = A := by
  refine MixedAdvice.ext rfl (funext fun j => funext fun m => ?_)
  rw [setPairs_vec]
  by_cases h : j = c ∧ start ≤ (m : ℕ) ∧ (m : ℕ) < start + 2 * s
  · rw [if_pos h]
    obtain ⟨rfl, hle, hlt⟩ := h
    set d := (m : ℕ) - start with hd
    have hdlt : d / 2 < s := by omega
    rw [pairEntry, pairAt, dif_pos hdlt, critPairs]
    by_cases hpar : d % 2 = 0
    · rw [if_pos hpar]
      show advEntry (A.vec j) (start + 2 * (d / 2)) = A.vec j m
      rw [show start + 2 * (d / 2) = (m : ℕ) by omega, advEntry_coe]
    · rw [if_neg hpar]
      show advEntry (A.vec j) (start + 2 * (d / 2) + 1) = A.vec j m
      rw [show start + 2 * (d / 2) + 1 = (m : ℕ) by omega, advEntry_coe]
  · rw [if_neg h]

theorem subAdvice_setPairs {t ℓ q q₀ q₁ : ℕ} (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (A : MixedAdvice ι t ℓ q) (c : Fin t) {start s : ℕ} (hstart : q₁ ≤ start)
    (p : Fin s → F2Vec ι × F2Vec ι) :
    subAdvice hℓ hq (setPairs A c start s p) = subAdvice hℓ hq A := by
  refine MixedAdvice.ext rfl (funext fun j => funext fun m => ?_)
  rw [subAdvice_vec, subAdvice_vec, setPairs_vec, if_neg]
  rintro ⟨-, hle, -⟩
  have : ((Fin.castLE hq m : Fin q) : ℕ) = (m : ℕ) := rfl
  have hm : (m : ℕ) < q₁ := m.2
  omega

theorem isAdvice_setPairs {t ℓ q : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {A : MixedAdvice ι t ℓ q} (hA : IsAdvice J Es A) {c : Fin t} (hc : c ∈ J) (start s : ℕ)
    {p : Fin s → F2Vec ι × F2Vec ι}
    (hp : ∀ j, (p j).1 ∈ coordSubspace (Es c) ∧ (p j).2 ∈ coordSubspace (Es c)) :
    IsAdvice J Es (setPairs A c start s p) := by
  constructor
  · intro j hj
    refine ⟨fun b => (hA.1 j hj).1 b, fun m => ?_⟩
    rw [setPairs_vec, if_neg, (hA.1 j hj).2 m]
    rintro ⟨rfl, -⟩
    exact hj hc
  · intro c' hc'
    refine ⟨fun m => ?_, fun b => (hA.2 c' hc').2 b⟩
    rw [setPairs_vec]
    by_cases h : c' = c ∧ start ≤ (m : ℕ) ∧ (m : ℕ) < start + 2 * s
    · rw [if_pos h]
      obtain ⟨rfl, -⟩ := h
      exact pairEntry_mem hp _
    · rw [if_neg h]
      exact (hA.2 c' hc').1 m

theorem advEntry_setPairs_of_not_mem {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t)
    (start s : ℕ) (p : Fin s → F2Vec ι × F2Vec ι) {m : ℕ}
    (hm : ¬ (start ≤ m ∧ m < start + 2 * s)) :
    advEntry ((setPairs A c start s p).vec c) m = advEntry (A.vec c) m := by
  rw [advEntry, advEntry]
  split
  · rw [setPairs_vec, if_neg]
    rintro ⟨-, h⟩
    exact hm h
  · rfl

theorem lvecBlock_setPairs_of_ne {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t) {s i i' : ℕ}
    (hne : i' ≠ i) (p : Fin s → F2Vec ι × F2Vec ι) :
    lvecBlock s ((setPairs A c (2 * s * i) s p).vec c) i' = lvecBlock s (A.vec c) i' := by
  have hsep : 2 * s * i' + 2 * s ≤ 2 * s * i ∨ 2 * s * i + 2 * s ≤ 2 * s * i' := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (by
        calc 2 * s * i' + 2 * s = 2 * s * (i' + 1) := by ring
          _ ≤ 2 * s * i := Nat.mul_le_mul_left _ (by omega))
    · exact Or.inr (by
        calc 2 * s * i + 2 * s = 2 * s * (i + 1) := by ring
          _ ≤ 2 * s * i' := Nat.mul_le_mul_left _ (by omega))
  set X := 2 * s * i with hX
  set Y := 2 * s * i' with hY
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [advEntry_setPairs_of_not_mem A c X s p (by omega),
    advEntry_setPairs_of_not_mem A c X s p (by omega)]

theorem lvecBlock_setPairs_self {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t) {s i : ℕ}
    (hq : 2 * s * i + 2 * s ≤ q) (p : Fin s → F2Vec ι × F2Vec ι) :
    lvecBlock s ((setPairs A c (2 * s * i) s p).vec c) i
      = ∑ j : Fin s, tensorOf (p j).1 (p j).2 := by
  have hstep : ∀ j ∈ Finset.range s,
      tensorOf (advEntry ((setPairs A c (2 * s * i) s p).vec c) (2 * s * i + 2 * j))
          (advEntry ((setPairs A c (2 * s * i) s p).vec c) (2 * s * i + 2 * j + 1))
        = tensorOf (pairAt p j).1 (pairAt p j).2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : 2 * s * i + 2 * j < q := by omega
    have h2 : 2 * s * i + 2 * j + 1 < q := by omega
    have hc1 : ((⟨2 * s * i + 2 * j, h1⟩ : Fin q) : ℕ) = 2 * s * i + 2 * j := rfl
    have hc2 : ((⟨2 * s * i + 2 * j + 1, h2⟩ : Fin q) : ℕ) = 2 * s * i + 2 * j + 1 := rfl
    rw [advEntry_of_lt _ h1, advEntry_of_lt _ h2, setPairs_vec, setPairs_vec,
      if_pos ⟨rfl, by rw [hc1]; omega, by rw [hc1]; omega⟩,
      if_pos ⟨rfl, by rw [hc2]; omega, by rw [hc2]; omega⟩, hc1, hc2,
      show 2 * s * i + 2 * j - 2 * s * i = 2 * j by omega,
      show 2 * s * i + 2 * j + 1 - 2 * s * i = 2 * j + 1 by omega,
      pairEntry, pairEntry, if_pos (by omega : 2 * j % 2 = 0),
      if_neg (by omega : ¬ (2 * j + 1) % 2 = 0),
      show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
  rw [lvecBlock, Finset.sum_congr rfl hstep,
    ← Fin.sum_univ_eq_sum_range (fun k => tensorOf (pairAt p k).1 (pairAt p k).2) s]
  exact Finset.sum_congr rfl fun j _ => by rw [pairAt_coe]

theorem lvecBlock_eq_zero_of_critPairs {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (c : Fin t)
    {s i : ℕ} (h0 : critPairs A c (2 * s * i) s = 0) :
    lvecBlock s (A.vec c) i = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : advEntry (A.vec c) (2 * s * i + 2 * j) = 0 := by
    have := congrFun h0 ⟨j, hj⟩
    exact congrArg Prod.fst this
  rw [h1]
  funext P
  simp [tensorOf]

theorem setPairs_vec_of_ne {t ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) {c c' : Fin t} (hne : c' ≠ c)
    (start s : ℕ) (p : Fin s → F2Vec ι × F2Vec ι) :
    (setPairs A c start s p).vec c' = A.vec c' := by
  funext m
  rw [setPairs_vec, if_neg]
  rintro ⟨h, -⟩
  exact hne h

theorem advEntry_vec_mem {t ℓ q : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {A : MixedAdvice ι t ℓ q} (hA : IsAdvice J Es A) {c : Fin t} (hc : c ∈ J) (m : ℕ) :
    advEntry (A.vec c) m ∈ coordSubspace (Es c) := by
  rw [advEntry]
  split
  · exact (hA.2 c hc).1 _
  · exact Submodule.zero_mem _

/-- Definitions 6.11/6.14: overwriting the `i`-th block of the critical component `A_c` shifts
`Mvec_J(𝒜,u)` by `Had_ℓ(u, 2^ℓ-i-1)` times the `c`-block of `∑_j x_j ⊗ y_j`, provided the old
block was zero.  This is the quadratic dependence Case 2 of Proposition 6.19 exploits. -/
theorem Mvec_setPairs {t ℓ q : ℕ} (J : Finset (Fin t)) {s : ℕ} {c : Fin t} (hc : c ∈ J)
    (A : MixedAdvice ι t ℓ q) {i : ℕ} (hi : i < 2 ^ ℓ - 1) (hq : 2 * s * i + 2 * s ≤ q)
    (h0 : critPairs A c (2 * s * i) s = 0)
    (p : Fin s → F2Vec ι × F2Vec ι) (u : F2Vec (Fin ℓ)) :
    Mvec J s (setPairs A c (2 * s * i) s p) u
      = Mvec J s A u
        + Had ℓ u (2 ^ ℓ - i - 1) • block c (∑ j : Fin s, tensorOf (p j).1 (p j).2) := by
  classical
  have hL : Lvec ℓ s ((setPairs A c (2 * s * i) s p).vec c) u
      = Lvec ℓ s (A.vec c) u
        + Had ℓ u (2 ^ ℓ - i - 1) • (∑ j : Fin s, tensorOf (p j).1 (p j).2) := by
    rw [Lvec, Lvec, ← Finset.sum_erase_add _ _ (Finset.mem_range.2 hi),
      ← Finset.sum_erase_add _ _ (Finset.mem_range.2 hi),
      lvecBlock_setPairs_self A c hq p, lvecBlock_eq_zero_of_critPairs A c h0, smul_zero,
      add_zero, Finset.sum_congr rfl fun i' hi' => by
        rw [lvecBlock_setPairs_of_ne A c (Finset.ne_of_mem_erase hi') p]]
  have hJsum : (∑ c' ∈ J, block c' (Lvec ℓ s ((setPairs A c (2 * s * i) s p).vec c') u))
      = (∑ c' ∈ J, block c' (Lvec ℓ s (A.vec c') u))
        + Had ℓ u (2 ^ ℓ - i - 1) • block c (∑ j : Fin s, tensorOf (p j).1 (p j).2) := by
    rw [← Finset.sum_erase_add _ _ hc, ← Finset.sum_erase_add _ _ hc, hL, map_add, map_smul,
      Finset.sum_congr rfl fun c' hc' => by
        rw [setPairs_vec_of_ne A (Finset.ne_of_mem_erase hc') _ _ p]]
    abel
  rw [Mvec, Mvec, setPairs_tensor, hJsum]
  abel

/-! ### The bit and Hadamard identities for the index `i = 2^ℓ - 2^{ℓ-b} - 1` -/

/-- `Bit(2^m, k) = 1` exactly when `k = m`. -/
theorem Bit_two_pow (m k : ℕ) : Bit (2 ^ m) k = if k = m then 1 else 0 := by
  rw [Bit]
  by_cases h : k = m
  · subst h
    rw [if_pos rfl, Nat.div_self (Nat.two_pow_pos k)]
    rfl
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hdiv : (2 : ℕ) ^ m / 2 ^ k = 2 ^ (m - k) := by
        rw [Nat.pow_div hlt.le (by norm_num)]
      obtain ⟨r, hr⟩ : ∃ r, m - k = r + 1 := ⟨m - k - 1, by omega⟩
      rw [show (0 : ZMod 2) = ((0 : ℕ) : ZMod 2) from by norm_num, natCast_zmod_two_eq_iff,
        hdiv, hr, pow_succ]
      omega
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hgt)]
      rfl

/-- Definition 6.10: `Had_ℓ(u, 2^{ℓ-1-b}) = u_b`.  The index `2^{ℓ-1-b}` is `2^ℓ - i - 1` for the
paper's `i = 2^ℓ - 2^{ℓ-b} - 1`, whose `ℓ`-bit representation is all ones except at position `b`. -/
theorem Had_two_pow_rev {ℓ : ℕ} (u : F2Vec (Fin ℓ)) (b : Fin ℓ) :
    Had ℓ u (2 ^ (ℓ - 1 - (b : ℕ))) = u b := by
  rw [Had, Finset.sum_eq_single b]
  · rw [Bit_two_pow, if_pos (by rw [Fin.val_rev]; have := b.2; omega), mul_one]
  · intro b' _ hb'
    have hne : (b' : ℕ) ≠ (b : ℕ) := fun h => hb' (Fin.ext h)
    rw [Bit_two_pow, if_neg (by rw [Fin.val_rev]; have := b'.2; have := b.2; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- `u ∉ 𝔽₂^{q₀}` means exactly that some late coordinate of `u` is `1`. -/
theorem exists_late_coord {ℓ q₀ : ℕ} (h : q₀ ≤ ℓ) {u : F2Vec (Fin ℓ)} (hu : u ∉ lowSpace h) :
    ∃ b : Fin ℓ, q₀ ≤ (b : ℕ) ∧ u b = 1 := by
  by_contra hcon
  push_neg at hcon
  refine hu (mem_lowSpace.2 fun b hb => ?_)
  have := hcon b hb
  revert this
  generalize u b = z
  revert z
  decide

/-! ### Locating a block on which `f` is nonzero -/

theorem eq_sum_stdBasis_of_mem_coordSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Finset κ} {z : F2Vec κ} (hz : z ∈ coordSubspace S) :
    z = ∑ P ∈ S, z P • stdBasis P := by
  classical
  rw [mem_coordSubspace_iff] at hz
  funext k
  rw [Finset.sum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun k' _ hne => by simp [stdBasis, Ne.symm hne])
      (fun h => absurd hk h)]
    simp [stdBasis]
  · rw [hz k hk]
    refine (Finset.sum_eq_zero fun k' hk' => ?_).symm
    have hne : k ≠ k' := fun h => hk (h ▸ hk')
    simp [stdBasis, hne]

/-- Definition 6.3: `e_{a₁} ⊗ e_{a₂}` placed in block `j` is the coordinate indicator of
`(j, a₁, a₂)` in the ambient space of `𝒱(ℰ')`. -/
theorem blockApply_stdBasis {t : ℕ} (j : Fin t) (a₁ a₂ : ι) :
    block j (tensorOf (stdBasis a₁) (stdBasis a₂)) = stdBasis ((j, a₁, a₂) : Fin t × ι × ι) := by
  funext P
  rw [block_apply, tensorOf_stdBasis, stdBasis_apply]
  by_cases h : P = (j, a₁, a₂)
  · subst h
    rw [if_pos rfl, if_pos rfl]
    exact Pi.single_eq_same _ _
  · rw [if_neg h]
    by_cases h1 : P.1 = j
    · rw [if_pos h1]
      exact Pi.single_eq_of_ne (fun hh => h (Prod.ext h1 hh)) 1
    · rw [if_neg h1]

/-- Proposition 6.19's opening move: a functional that is nonzero somewhere on `𝒱(ℰ')` is nonzero
on a pure tensor `e_{a₁} ⊗ e_{a₂}` inside a single block `𝔽₂^{E'_j} ⊗ 𝔽₂^{E'_j}`. -/
theorem exists_block_ne_zero {t : ℕ} {Es : Fin t → Finset ι}
    {f : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2} (hf : ∃ z ∈ packetSpace Es, f z ≠ 0) :
    ∃ (j : Fin t) (a₁ a₂ : ι), a₁ ∈ Es j ∧ a₂ ∈ Es j ∧
      f (block j (tensorOf (stdBasis a₁) (stdBasis a₂))) = 1 := by
  classical
  obtain ⟨z, hz, hfz⟩ := hf
  rw [packetSpace] at hz
  have hsum : f z = ∑ P ∈ packetIndex Es, z P * f (stdBasis P) := by
    conv_lhs => rw [eq_sum_stdBasis_of_mem_coordSubspace hz]
    rw [map_sum]
    exact Finset.sum_congr rfl fun P _ => by rw [map_smul, smul_eq_mul]
  obtain ⟨P, hP, hPne⟩ : ∃ P ∈ packetIndex Es, z P * f (stdBasis P) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hfz (by rw [hsum, Finset.sum_eq_zero hcon])
  have hfP : f (stdBasis P) = 1 := by
    have hne : f (stdBasis P) ≠ 0 := fun h => hPne (by rw [h, mul_zero])
    revert hne
    generalize f (stdBasis P) = w
    revert w
    decide
  obtain ⟨ha₁, ha₂⟩ := mem_packetIndex.1 hP
  exact ⟨P.1, P.2.1, P.2.2, ha₁, ha₂, by rw [blockApply_stdBasis]; exact hfP⟩

/-- Congruence for `finsetProb`: only the behaviour of the event on the sample space matters. -/
theorem finsetProb_congr {α : Type*} (S : Finset α) {E E' : α → Prop}
    (h : ∀ x ∈ S, (E x ↔ E' x)) : finsetProb S E = finsetProb S E' := by
  classical
  unfold finsetProb
  rw [show S.filter E = S.filter E' from Finset.filter_congr h]

/-! ### The coefficient-vector annihilator of a subspace

Proposition 6.20 averages Proposition 6.19 over the linear functionals killing `W`. A functional
is represented by its coefficient vector (`funOfCoeff`), because `Module.Dual (ZMod 2) (F2Vec κ)`
has no `Fintype` instance in mathlib while `F2Vec κ` does. -/

/-- `a ↦ ⟨a, ·⟩` is a linear isomorphism `𝔽₂^κ ≃ (𝔽₂^κ)^*`. -/
theorem funOfCoeffLin_bijective {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Function.Bijective (funOfCoeffLin : F2Vec κ →ₗ[ZMod 2] Module.Dual (ZMod 2) (F2Vec κ)) := by
  refine ⟨funOfCoeffLin_injective, ?_⟩
  have hdim : Module.finrank (ZMod 2) (F2Vec κ)
      = Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (F2Vec κ)) := Subspace.dual_finrank_eq.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 funOfCoeffLin_injective

/-- The annihilator of `U` in terms of coefficient vectors: the vectors `a` whose functional
`funOfCoeff a` kills `U`. -/
def annCoeff {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Submodule (ZMod 2) (F2Vec κ)) :
    Submodule (ZMod 2) (F2Vec κ) :=
  Submodule.comap (funOfCoeffLin : F2Vec κ →ₗ[ZMod 2] Module.Dual (ZMod 2) (F2Vec κ))
    U.dualAnnihilator

theorem mem_annCoeff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Submodule (ZMod 2) (F2Vec κ)} {a : F2Vec κ} :
    a ∈ annCoeff U ↔ ∀ z ∈ U, funOfCoeff a z = 0 := by
  rw [annCoeff, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  exact Iff.rfl

theorem annCoeff_mono {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U U' : Submodule (ZMod 2) (F2Vec κ)} (h : U ≤ U') : annCoeff U' ≤ annCoeff U :=
  fun _ ha => mem_annCoeff.2 fun z hz => mem_annCoeff.1 ha z (h hz)

/-- Duality: `x ∈ U` exactly when every functional killing `U` kills `x`. -/
theorem mem_iff_forall_annCoeff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Submodule (ZMod 2) (F2Vec κ)) (x : F2Vec κ) :
    x ∈ U ↔ ∀ a ∈ annCoeff U, funOfCoeff a x = 0 := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x]
  constructor
  · intro h a ha
    exact h (funOfCoeffLin a) (Submodule.mem_comap.1 ha)
  · intro h φ hφ
    have hmem : coeffVec φ ∈ annCoeff U :=
      mem_annCoeff.2 fun z hz => by
        rw [funOfCoeff_coeffVec]
        exact (Submodule.mem_dualAnnihilator φ).1 hφ z hz
    have := h (coeffVec φ) hmem
    rwa [funOfCoeff_coeffVec] at this

theorem finrank_annCoeff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Submodule (ZMod 2) (F2Vec κ)) :
    Module.finrank (ZMod 2) (annCoeff U) + Module.finrank (ZMod 2) U = Fintype.card κ := by
  classical
  set e : F2Vec κ ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (F2Vec κ) :=
    LinearEquiv.ofBijective _ funOfCoeffLin_bijective with he
  have hcomap : annCoeff U = Submodule.map (e.symm : _ →ₗ[ZMod 2] _) U.dualAnnihilator := by
    rw [annCoeff, ← Submodule.comap_equiv_eq_map_symm]
    rfl
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [Module.finrank_fintype_fun_eq_card] at hdual
  rw [hcomap, LinearEquiv.finrank_map_eq]
  omega

/-- The annihilator of `U` has `2^w` elements, where `dim U + w = |κ|`. -/
theorem card_subFinset_annCoeff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Submodule (ZMod 2) (F2Vec κ)) {w : ℕ}
    (hw : Module.finrank (ZMod 2) U + w = Fintype.card κ) :
    (subFinset (annCoeff U)).card = 2 ^ w := by
  classical
  have hfr : Module.finrank (ZMod 2) (annCoeff U) = w := by
    have := finrank_annCoeff U
    omega
  haveI : Fintype ↥(annCoeff U) := Fintype.ofFinite _
  have hcard : Fintype.card ↥(annCoeff U) = 2 ^ w := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(annCoeff U))
    rw [hfr, ZMod.card] at h
    exact h
  rw [subFinset, ← hcard, Fintype.card_subtype]

/-- Half of the functionals killing `U` take the value `1` at any vector outside `U`. -/
theorem two_mul_card_filter_annCoeff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Submodule (ZMod 2) (F2Vec κ)} {x : F2Vec κ} (hx : x ∉ U) :
    2 * ((subFinset (annCoeff U)).filter fun a => funOfCoeff a x = 1).card
      = (subFinset (annCoeff U)).card := by
  classical
  obtain ⟨a₀, ha₀, ha₀x⟩ : ∃ a₀ ∈ annCoeff U, funOfCoeff a₀ x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hx ((mem_iff_forall_annCoeff U x).2 hcon)
  have ha₀1 : funOfCoeff a₀ x = 1 := by
    revert ha₀x; generalize funOfCoeff a₀ x = z; revert z; decide
  refine two_mul_card_filter_of_involution _ _ (fun a => a + a₀)
    (fun a ha => mem_subFinset.2 ((annCoeff U).add_mem (mem_subFinset.1 ha) ha₀))
    (fun a _ => by
      funext k
      have hself : a₀ k + a₀ k = 0 := CharTwo.add_self_eq_zero _
      simp only [Pi.add_apply, add_assoc, hself, add_zero])
    (fun a _ => ?_)
  have hadd : funOfCoeff (a + a₀) x = funOfCoeff a x + funOfCoeff a₀ x := by
    have := (funOfCoeffLin (ι := κ)).map_add a a₀
    exact congrFun (congrArg (fun L : Module.Dual (ZMod 2) (F2Vec κ) => (L : F2Vec κ → ZMod 2))
      this) x
  rw [hadd, ha₀1]
  generalize funOfCoeff a x = z
  revert z
  decide

/-! ### Splitting off the zero direction of `𝔽₂^ℓ` -/

/-- Every `v ∈ 𝔽₂^ℓ` splits as `v' + ε·u` with `v' ∈ 𝔽₂^{ℓ-1}`, for any `u ∉ 𝔽₂^{ℓ-1}`. -/
theorem exists_lowSpace_decomp {ℓ q₀ : ℕ} (hsucc : q₀ + 1 = ℓ) (hle : q₀ ≤ ℓ)
    {u : F2Vec (Fin ℓ)} (hu : u ∉ lowSpace hle) (v : F2Vec (Fin ℓ)) :
    ∃ v' ∈ lowSpace hle, ∃ ε : ZMod 2, v = v' + ε • u := by
  classical
  have hlast : q₀ < ℓ := by omega
  have hbeq : ∀ b : Fin ℓ, q₀ ≤ (b : ℕ) → b = (⟨q₀, hlast⟩ : Fin ℓ) := by
    intro b hb
    refine Fin.ext ?_
    have h1 : (b : ℕ) < ℓ := b.2
    have h2 : ((⟨q₀, hlast⟩ : Fin ℓ) : ℕ) = q₀ := rfl
    omega
  have hubl : u ⟨q₀, hlast⟩ = 1 := by
    have hne : u ⟨q₀, hlast⟩ ≠ 0 := by
      intro h
      exact hu (mem_lowSpace.2 fun b hb => by rw [hbeq b hb]; exact h)
    revert hne
    generalize u ⟨q₀, hlast⟩ = z
    revert z
    decide
  refine ⟨v + v ⟨q₀, hlast⟩ • u, mem_lowSpace.2 fun b hb => ?_, v ⟨q₀, hlast⟩, ?_⟩
  · rw [hbeq b hb]
    show v ⟨q₀, hlast⟩ + v ⟨q₀, hlast⟩ * u ⟨q₀, hlast⟩ = 0
    rw [hubl, mul_one]
    exact CharTwo.add_self_eq_zero _
  · funext b
    show v b = v b + v ⟨q₀, hlast⟩ * u b + v ⟨q₀, hlast⟩ * u b
    have h0 : v ⟨q₀, hlast⟩ * u b + v ⟨q₀, hlast⟩ * u b = 0 := CharTwo.add_self_eq_zero _
    rw [add_assoc, h0, add_zero]

/-- `𝔽₂^{q₀} = 𝔽₂^ℓ` as soon as `q₀ ≥ ℓ`. -/
theorem lowSpace_eq_top {q₀ ℓ : ℕ} (h : q₀ ≤ ℓ) (h' : ℓ ≤ q₀) :
    lowSpace h = ⊤ :=
  eq_top_iff.2 fun x _ => mem_lowSpace.2 fun b hb => absurd b.2 (by omega)

/-- `e_{q₀} ∈ 𝔽₂^{q₀+1}`. -/
theorem stdBasis_mem_lowSpace_succ {q₀ ℓ : ℕ} (hq₀ : q₀ < ℓ) (h₁ : q₀ + 1 ≤ ℓ) :
    (stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) : F2Vec (Fin ℓ)) ∈ lowSpace h₁ :=
  mem_lowSpace.2 fun b hb => by
    rw [stdBasis_apply, if_neg]
    intro hcon
    have : (b : ℕ) = q₀ := by rw [hcon]
    omega

/-- `e_{q₀} ∉ 𝔽₂^{q₀}`. -/
theorem stdBasis_notMem_lowSpace {q₀ ℓ : ℕ} (hq₀ : q₀ < ℓ) :
    (stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) : F2Vec (Fin ℓ)) ∉ lowSpace hq₀.le := by
  intro hmem
  have h := mem_lowSpace.1 hmem ⟨q₀, hq₀⟩ (le_refl q₀)
  rw [stdBasis_apply, if_pos rfl] at h
  exact absurd h (by decide)

/-- Equation (6.4) of TR26-179 at an intermediate level: given `Mspan_J(𝒜, 𝔽₂^{q₀}) ⊆ W`, the
statement `Mspan_J(𝒜, 𝔽₂^{q₀+1}) ⊆ W` is equivalent to `Mvec_J(𝒜, e_{q₀}) ∈ W`. -/
theorem Mspan_succ_le_iff_Mvec_mem {t ℓ q q₀ : ℕ} (J : Finset (Fin t)) (s : ℕ)
    (hq₀ : q₀ < ℓ) (h₁ : q₀ + 1 ≤ ℓ)
    (A : MixedAdvice ι t ℓ q) (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hsub : Mspan J s A (lowSpace hq₀.le) ≤ W) :
    Mspan J s A (lowSpace h₁) ≤ W ↔ Mvec J s A (stdBasis ⟨q₀, hq₀⟩) ∈ W := by
  constructor
  · intro h
    exact h (mem_Mspan.2 ⟨stdBasis ⟨q₀, hq₀⟩, stdBasis_mem_lowSpace_succ hq₀ h₁, rfl⟩)
  · intro hmem z hz
    rw [mem_Mspan] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    have hv' : v + v ⟨q₀, hq₀⟩ • (stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) : F2Vec (Fin ℓ))
        ∈ lowSpace hq₀.le := by
      refine mem_lowSpace.2 fun b hb => ?_
      by_cases hbq : (b : ℕ) = q₀
      · have hbe : b = (⟨q₀, hq₀⟩ : Fin ℓ) := Fin.ext hbq
        rw [hbe]
        show v ⟨q₀, hq₀⟩ + v ⟨q₀, hq₀⟩ * stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) ⟨q₀, hq₀⟩ = 0
        rw [stdBasis_apply, if_pos rfl, mul_one]
        exact CharTwo.add_self_eq_zero _
      · show v b + v ⟨q₀, hq₀⟩ * stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) b = 0
        rw [stdBasis_apply, if_neg (fun hcon => hbq (by rw [hcon])), mul_zero, add_zero]
        exact mem_lowSpace.1 hv b (by omega)
    have hdecomp : v = (v + v ⟨q₀, hq₀⟩ • (stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) : F2Vec (Fin ℓ)))
        + v ⟨q₀, hq₀⟩ • (stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) : F2Vec (Fin ℓ)) := by
      funext b
      show v b = v b + v ⟨q₀, hq₀⟩ * stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) b
          + v ⟨q₀, hq₀⟩ * stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) b
      have h0 : v ⟨q₀, hq₀⟩ * stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) b
          + v ⟨q₀, hq₀⟩ * stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) b = 0 := CharTwo.add_self_eq_zero _
      rw [add_assoc, h0, add_zero]
    have hsplit : Mvec J s A v
        = Mvec J s A (v + v ⟨q₀, hq₀⟩ • (stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) : F2Vec (Fin ℓ)))
          + Mvec J s A (v ⟨q₀, hq₀⟩ • (stdBasis (⟨q₀, hq₀⟩ : Fin ℓ) : F2Vec (Fin ℓ))) := by
      rw [← Mvec_add, ← hdecomp]
    rw [hsplit, Mvec_smul]
    exact Submodule.add_mem _ (hsub (mem_Mspan.2 ⟨_, hv', rfl⟩)) (Submodule.smul_mem _ _ hmem)

/-- Equation (6.4) of TR26-179: on the conditioning event, `σ(𝒜) ⊆ W` is equivalent to
`Mvec_J(𝒜,u) ∈ W`, for any fixed `u ∈ 𝔽₂^ℓ \ 𝔽₂^{q₀}` with `q₀ + 1 = ℓ`. -/
theorem sigmaAdv_le_iff_Mvec_mem {t ℓ q q₀ q₁ : ℕ} (J : Finset (Fin t)) (s : ℕ)
    (hsucc : q₀ + 1 = ℓ) (hle : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (hq₁ : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ q₁)
    (A : MixedAdvice ι t ℓ q) (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hsub : sigmaAdv J (2 ^ (ℓ - q₀) * s) (subAdvice hle hq A) ≤ W)
    {u : F2Vec (Fin ℓ)} (hu : u ∉ lowSpace hle) :
    sigmaAdv J s A ≤ W ↔ Mvec J s A u ∈ W := by
  constructor
  · intro h
    exact h ⟨u, mvecLin_apply J s A u⟩
  · intro hmem
    rintro z ⟨v, rfl⟩
    rw [mvecLin_apply]
    obtain ⟨v', hv', ε, rfl⟩ := exists_lowSpace_decomp hsucc hle hu v
    rw [Mvec_add, Mvec_smul]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ hmem)
    refine hsub ?_
    rw [← Mspan_lowSpace J s hle hq hq₁ A]
    exact mem_Mspan.2 ⟨v', hv', rfl⟩

/-! ## §6.2.3: zoom-out probabilities -/

/-- **Proposition 6.19 of TR26-179** (zoom-out probability of a single functional). For a
linear functional `f` that is nonzero somewhere on `𝒱(ℰ')`, a fixed sub-advice
`𝒜' ∈ 𝒜_J(ℰ', q₀, 2^{ℓ-q₀}s)` and a vector `u ∈ 𝔽₂^ℓ \ 𝔽₂^{q₀}`,
`|P_{𝒜 ∈ 𝒜_J(ℰ',ℓ,s)}[f(Mvec_J(𝒜,u)) = 1 | 𝒜_{[q₀]} = 𝒜'] - 1/2| ≤ 2^{-s-1}`.

`f` is a functional on the ambient space; "not identically zero on `𝒱(ℰ')`" is the hypothesis
`hf`, and the paper's case split is on whether the block `j` witnessing it lies in `J`.

The hypothesis `hA' : IsAdvice J Es A'` is needed: the paper quantifies over
`𝒜' ∈ 𝒜_J(ℰ', q₀, 2^{ℓ-q₀}s)`, and without it the conditioning event can be empty, in which case
`condProb` is `0` by convention and the conclusion is false. -/
theorem abs_condProb_Mvec_sub_half_le {t ℓ s q₀ : ℕ} (hℓ : 0 < ℓ)
    (hq₀ : q₀ < ℓ) (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (f : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] ZMod 2)
    (hf : ∃ z ∈ packetSpace Es, f z ≠ 0)
    (A' : MixedAdvice ι t q₀ (advLength q₀ (2 ^ (ℓ - q₀) * s)))
    (hA' : IsAdvice J Es A')
    (u : F2Vec (Fin ℓ)) (hu : u ∉ lowSpace hq₀.le) :
    |condProb (adviceFinset (q := advLength ℓ s) J Es)
        (fun A => subAdvice hq₀.le (advLength_sub_le hq₀.le) A = A')
        (fun A => f (Mvec J s A u) = 1) - 1 / 2| ≤ (1 / 2 : ℝ) ^ (s + 1) := by
  classical
  obtain ⟨b, hbq₀, hub⟩ := exists_late_coord hq₀.le hu
  obtain ⟨c, a₁, a₂, ha₁, ha₂, hfb⟩ := exists_block_ne_zero hf
  rw [condProb_eq_finsetProb]
  set T := (adviceFinset (q := advLength ℓ s) J Es).filter
    (fun A => subAdvice hq₀.le (advLength_sub_le hq₀.le) A = A') with hTdef
  have hmemT : ∀ A, A ∈ T ↔ (IsAdvice J Es A ∧
      subAdvice hq₀.le (advLength_sub_le hq₀.le) A = A') := by
    intro A
    rw [hTdef, Finset.mem_filter, mem_adviceFinset]
  have hTne : T.Nonempty := by
    rw [hTdef]
    exact conditioned_nonempty hq₀.le (advLength_sub_le hq₀.le) hA'
  by_cases hc : c ∈ J
  · -- Case 2 of the paper: the witnessing block is critical.
    have hbℓ : (b : ℕ) < ℓ := b.2
    have hpm1 : 1 ≤ (2 : ℕ) ^ (ℓ - 1 - (b : ℕ)) := Nat.one_le_two_pow
    have hpmlt : (2 : ℕ) ^ (ℓ - 1 - (b : ℕ)) < 2 ^ ℓ :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2l : 2 ≤ (2 : ℕ) ^ ℓ := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
    set i := 2 ^ ℓ - 2 ^ (ℓ - 1 - (b : ℕ)) - 1 with hidef
    have hi : i < 2 ^ ℓ - 1 := by omega
    have h2i : 2 ^ ℓ - i - 1 = 2 ^ (ℓ - 1 - (b : ℕ)) := by omega
    have hqle : 2 * s * i + 2 * s ≤ advLength ℓ s := by
      rw [show 2 * s * i + 2 * s = 2 * s * (i + 1) from by ring, advLength]
      exact Nat.mul_le_mul_left _ (by omega)
    have hq₁le : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ 2 * s * i := by
      rw [advLength_sub_eq hq₀.le]
      refine Nat.mul_le_mul_left _ ?_
      have hpml : (2 : ℕ) ^ (ℓ - 1 - (b : ℕ)) ≤ 2 ^ (ℓ - q₀ - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hh : (2 : ℕ) ^ (ℓ - q₀) = 2 * 2 ^ (ℓ - q₀ - 1) := by
        conv_lhs => rw [show ℓ - q₀ = 1 + (ℓ - q₀ - 1) from by omega]
        rw [pow_add, pow_one]
      have h1 : 1 ≤ (2 : ℕ) ^ (ℓ - q₀ - 1) := Nat.one_le_two_pow
      have h2 : (2 : ℕ) ^ (ℓ - q₀) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    set V := coordSubspace (Es c) with hVdef
    set P := Fintype.piFinset fun _ : Fin s => subFinset V ×ˢ subFinset V with hPdef
    have hPmem : ∀ p : Fin s → F2Vec ι × F2Vec ι,
        p ∈ P ↔ ∀ j, (p j).1 ∈ V ∧ (p j).2 ∈ V := by
      intro p
      rw [hPdef, Fintype.mem_piFinset]
      exact ⟨fun h j => by
          have := h j; rw [Finset.mem_product] at this
          exact ⟨mem_subFinset.1 this.1, mem_subFinset.1 this.2⟩,
        fun h j => Finset.mem_product.2 ⟨mem_subFinset.2 (h j).1, mem_subFinset.2 (h j).2⟩⟩
    set T₀ := T.filter (fun A => critPairs A c (2 * s * i) s = 0) with hT₀def
    have hT₀mem : ∀ A, A ∈ T₀ ↔ (A ∈ T ∧ critPairs A c (2 * s * i) s = 0) := by
      intro A
      rw [hT₀def, Finset.mem_filter]
    have hsetT : ∀ A ∈ T, ∀ p : Fin s → F2Vec ι × F2Vec ι,
        (∀ j, (p j).1 ∈ V ∧ (p j).2 ∈ V) → setPairs A c (2 * s * i) s p ∈ T := by
      intro A hA p hp
      rw [hmemT] at hA ⊢
      exact ⟨isAdvice_setPairs hA.1 hc _ _ hp,
        by rw [subAdvice_setPairs hq₀.le (advLength_sub_le hq₀.le) A c hq₁le p, hA.2]⟩
    have hzeroP : ∀ j : Fin s,
        ((0 : Fin s → F2Vec ι × F2Vec ι) j).1 ∈ V ∧ ((0 : Fin s → F2Vec ι × F2Vec ι) j).2 ∈ V :=
      fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    have hT₀ne : T₀.Nonempty := by
      obtain ⟨A, hA⟩ := hTne
      exact ⟨setPairs A c (2 * s * i) s 0,
        (hT₀mem _).2 ⟨hsetT A hA 0 hzeroP, critPairs_setPairs A c hqle 0⟩⟩
    have hbij : finsetProb T (fun A => f (Mvec J s A u) = 1)
        = finsetProb (T₀ ×ˢ P)
          (fun w => f (Mvec J s (setPairs w.1 c (2 * s * i) s w.2) u) = 1) := by
      refine finsetProb_eq_of_bij T (T₀ ×ˢ P) (fun w => setPairs w.1 c (2 * s * i) s w.2)
        ?_ ?_ ?_ _
      · intro w hw
        rw [Finset.mem_product] at hw
        exact hsetT w.1 ((hT₀mem _).1 hw.1).1 w.2 ((hPmem _).1 hw.2)
      · intro w hw w' hw' heq
        rw [Finset.mem_product] at hw hw'
        have hp : w.2 = w'.2 := by
          have h := congrArg (fun A => critPairs A c (2 * s * i) s) heq
          rwa [critPairs_setPairs _ _ hqle, critPairs_setPairs _ _ hqle] at h
        refine Prod.ext ?_ hp
        have e1 : setPairs w.1 c (2 * s * i) s 0 = w.1 := by
          rw [← ((hT₀mem _).1 hw.1).2, setPairs_critPairs _ _ hqle]
        have e2 : setPairs w'.1 c (2 * s * i) s 0 = w'.1 := by
          rw [← ((hT₀mem _).1 hw'.1).2, setPairs_critPairs _ _ hqle]
        rw [← e1, ← e2]
        have h := congrArg
          (fun A => setPairs A c (2 * s * i) s (0 : Fin s → F2Vec ι × F2Vec ι)) heq
        simpa only [setPairs_setPairs] using h
      · intro A hA
        refine ⟨(setPairs A c (2 * s * i) s 0, critPairs A c (2 * s * i) s),
          Finset.mem_product.2 ⟨(hT₀mem _).2 ⟨hsetT A hA 0 hzeroP,
            critPairs_setPairs A c hqle 0⟩, (hPmem _).2 fun j =>
              ⟨advEntry_vec_mem ((hmemT A).1 hA).1 hc _,
                advEntry_vec_mem ((hmemT A).1 hA).1 hc _⟩⟩, ?_⟩
        show setPairs (setPairs A c (2 * s * i) s 0) c (2 * s * i) s
            (critPairs A c (2 * s * i) s) = A
        rw [setPairs_setPairs, setPairs_critPairs _ _ hqle]
    rw [hbij]
    refine abs_finsetProb_product_sub_le T₀ P hT₀ne
      (fun A₀ p => f (Mvec J s (setPairs A₀ c (2 * s * i) s p) u) = 1) (1 / 2) _ ?_
    intro A₀ hA₀
    have hA₀0 : critPairs A₀ c (2 * s * i) s = 0 := ((hT₀mem _).1 hA₀).2
    have hev : ∀ p : Fin s → F2Vec ι × F2Vec ι,
        (f (Mvec J s (setPairs A₀ c (2 * s * i) s p) u) = 1)
          ↔ (f (Mvec J s A₀ u)
              + ∑ j : Fin s, f (block c (tensorOf (p j).1 (p j).2)) = 1) := by
      intro p
      rw [Mvec_setPairs J hc A₀ hi hqle hA₀0 p u, map_add, h2i, Had_two_pow_rev, hub, one_smul,
        map_sum, map_sum]
    rw [finsetProb_congr P fun p _ => hev p]
    refine abs_finsetProb_pairSum_sub_half_le (V := V)
      (fun y z => f (block c (tensorOf y z))) (fun x y z => ?_) (fun x y z => ?_)
      (stdBasis_mem_coordSubspace ha₁) (stdBasis_mem_coordSubspace ha₂) hfb s _
    · rw [show tensorOf (x + y) z = tensorOf x z + tensorOf y z from by
        funext Pd; simp [tensorOf, add_mul], map_add, map_add]
    · rw [show tensorOf x (y + z) = tensorOf x y + tensorOf x z from by
        funext Pd; simp [tensorOf, mul_add], map_add, map_add]
  · -- Case 1 of the paper: the witnessing block is non-critical, and the answer is exactly `1/2`.
    have hz₀mem : tensorOf (stdBasis a₁) (stdBasis a₂) ∈ coordSubspace (Es c ×ˢ Es c) :=
      tensorOf_mem_coordSubspace (stdBasis_mem_coordSubspace ha₁)
        (stdBasis_mem_coordSubspace ha₂)
    have hhalf : finsetProb T (fun A => f (Mvec J s A u) = 1) = 1 / 2 := by
      refine finsetProb_eq_half_of_involution T _ hTne
        (fun A => addTensorAt A c b (tensorOf (stdBasis a₁) (stdBasis a₂)))
        (fun A hA => ?_) (fun A _ => addTensorAt_addTensorAt A c b _) (fun A _ => ?_)
      · rw [hmemT] at hA ⊢
        exact ⟨isAdvice_addTensorAt hA.1 hc b hz₀mem,
          by rw [subAdvice_addTensorAt hq₀.le (advLength_sub_le hq₀.le) A c hbq₀ _, hA.2]⟩
      · rw [Mvec_addTensorAt J s A hc b _ u, map_add, map_smul, smul_eq_mul, hub, one_mul, hfb]
        generalize f (Mvec J s A u) = w
        revert w
        decide
    rw [hhalf, sub_self, abs_zero]
    positivity

/-- **Proposition 6.20 of TR26-179**, in the form the induction of Corollary 6.21 needs: the
zoom-out probability of one extra level. For `W ⊆ 𝒱(ℰ')` of codimension `w` and a fixed
`𝒜' ∈ 𝒜_J(ℰ', q₀, 2^{ℓ-q₀}s)` with `σ(𝒜') ⊆ W`,

`|P_{𝒜 ∈ 𝒜_J(ℰ',ℓ,s)}[Mspan_J(𝒜, 𝔽₂^{q₀+1}) ⊆ W | 𝒜_{[q₀]} = 𝒜'] - 2^{-w}| ≤ 2^{-s}`.

At `q₀ = ℓ-1` the event is `σ(𝒜) ⊆ W` and this is Proposition 6.20 as stated
(`abs_condProb_sigmaAdv_le_sub_le`).

The hypothesis `hA'adv : IsAdvice J Es A'` is needed: the paper quantifies over
`𝒜' ∈ 𝒜_J(ℰ', q₀, 2^{ℓ-q₀}s)`, and without it the conditioning event can be empty. -/
theorem abs_condProb_Mspan_succ_sub_le {t ℓ s w q₀ : ℕ} (hq₀ : q₀ < ℓ) (h₁ : q₀ + 1 ≤ ℓ)
    (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (A' : MixedAdvice ι t q₀ (advLength q₀ (2 ^ (ℓ - q₀) * s)))
    (hA'adv : IsAdvice J Es A')
    (hA' : sigmaAdv J (2 ^ (ℓ - q₀) * s) A' ≤ W) :
    |condProb (adviceFinset (q := advLength ℓ s) J Es)
        (fun A => subAdvice hq₀.le (advLength_sub_le hq₀.le) A = A')
        (fun A => Mspan J s A (lowSpace h₁) ≤ W) - (1 / 2 : ℝ) ^ w| ≤ (1 / 2 : ℝ) ^ s := by
  classical
  have hle : q₀ ≤ ℓ := hq₀.le
  have hq : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ advLength ℓ s := advLength_sub_le hle
  rw [condProb_eq_finsetProb]
  set T := (adviceFinset (q := advLength ℓ s) J Es).filter
    (fun A => subAdvice hle hq A = A') with hTdef
  have hmemT : ∀ A, A ∈ T ↔ (IsAdvice J Es A ∧ subAdvice hle hq A = A') := fun A => by
    rw [hTdef, Finset.mem_filter, mem_adviceFinset]
  have hTne : T.Nonempty := by
    rw [hTdef]
    exact conditioned_nonempty hle hq hA'adv
  have hTpos : 0 < T.card := Finset.card_pos.2 hTne
  have hTR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
  -- The distinguished direction `e_{q₀} ∈ 𝔽₂^{q₀+1} \ 𝔽₂^{q₀}`.
  set u : F2Vec (Fin ℓ) := stdBasis ⟨q₀, hq₀⟩ with hudef
  -- Equation (6.4): on `T`, `Mspan_J(𝒜, 𝔽₂^{q₀+1}) ⊆ W` is `Mvec_J(𝒜, e_{q₀}) ∈ W`.
  have hstepA : finsetProb T (fun A => Mspan J s A (lowSpace h₁) ≤ W)
      = finsetProb T (fun A => Mvec J s A u ∈ W) := by
    refine finsetProb_congr T fun A hA => ?_
    refine Mspan_succ_le_iff_Mvec_mem J s hq₀ h₁ A W ?_
    rw [Mspan_lowSpace J s hle hq le_rfl A, ((hmemT A).1 hA).2]
    exact hA'
  rw [hstepA]
  -- The two annihilator families of Equation (6.5).
  set N := Fintype.card (Fin t × ι × ι) with hNdef
  have hNeq : Module.finrank (ZMod 2) (F2Vec (Fin t × ι × ι)) = N := by
    rw [hNdef]
    simp [F2Vec]
  have hfW : Module.finrank (ZMod 2) W ≤ N := by
    rw [← hNeq]
    exact Submodule.finrank_le W
  have hfP : Module.finrank (ZMod 2) (packetSpace Es) ≤ N := by
    rw [← hNeq]
    exact Submodule.finrank_le _
  set Fa := subFinset (annCoeff W) with hFadef
  set Bad := subFinset (annCoeff (packetSpace Es)) with hBaddef
  have hFacard : Fa.card = 2 ^ (N - Module.finrank (ZMod 2) W) :=
    card_subFinset_annCoeff W (by omega)
  have hBadcard : Bad.card = 2 ^ (N - Module.finrank (ZMod 2) (packetSpace Es)) :=
    card_subFinset_annCoeff _ (by omega)
  have hFaBad : Fa.card = 2 ^ w * Bad.card := by
    rw [hFacard, hBadcard, ← pow_add]
    congr 1
    omega
  have hBadpos : 0 < Bad.card := by rw [hBadcard]; positivity
  have hBadsub : Bad ⊆ Fa := by
    intro a ha
    rw [hBaddef, mem_subFinset] at ha
    rw [hFadef, mem_subFinset]
    exact annCoeff_mono hW ha
  -- Equation (6.7): for each advice, half of the annihilator separates `Mvec` from `W`.
  have hcount : ∀ A ∈ T, 2 * (Fa.filter (fun a => funOfCoeff a (Mvec J s A u) = 1)).card
      = if Mvec J s A u ∈ W then 0 else Fa.card := by
    intro A _
    by_cases hmem : Mvec J s A u ∈ W
    · rw [if_pos hmem, Finset.filter_eq_empty_iff.2, Finset.card_empty, mul_zero]
      intro a ha
      rw [hFadef, mem_subFinset] at ha
      rw [mem_annCoeff.1 ha _ hmem]
      decide
    · rw [if_neg hmem, hFadef]
      exact two_mul_card_filter_annCoeff hmem
  have hswap : ∑ a ∈ Fa, (T.filter (fun A => funOfCoeff a (Mvec J s A u) = 1)).card
      = ∑ A ∈ T, (Fa.filter (fun a => funOfCoeff a (Mvec J s A u) = 1)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hdouble : 2 * ∑ a ∈ Fa, (T.filter (fun A => funOfCoeff a (Mvec J s A u) = 1)).card
      = Fa.card * (T.filter (fun A => ¬ (Mvec J s A u ∈ W))).card := by
    have h1 : ∑ A ∈ T, (2 * (Fa.filter (fun a => funOfCoeff a (Mvec J s A u) = 1)).card)
        = ∑ A ∈ T, (if Mvec J s A u ∈ W then 0 else Fa.card) := Finset.sum_congr rfl hcount
    have h2 : ∑ A ∈ T, (if Mvec J s A u ∈ W then 0 else Fa.card)
        = Fa.card * (T.filter (fun A => ¬ (Mvec J s A u ∈ W))).card := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_zero, zero_add, smul_eq_mul,
        mul_comm]
    calc 2 * ∑ a ∈ Fa, (T.filter (fun A => funOfCoeff a (Mvec J s A u) = 1)).card
        = ∑ A ∈ T, (2 * (Fa.filter (fun a => funOfCoeff a (Mvec J s A u) = 1)).card) := by
          rw [hswap, Finset.mul_sum]
      _ = _ := by rw [h1, h2]
  -- Equation (6.6): the average of Proposition 6.19 over the annihilator.
  set S : ℝ := ∑ a ∈ Fa, finsetProb T (fun A => funOfCoeff a (Mvec J s A u) = 1) with hSdef
  have hzeroBad : ∀ a ∈ Bad, finsetProb T (fun A => funOfCoeff a (Mvec J s A u) = 1) = 0 := by
    intro a ha
    rw [hBaddef, mem_subFinset] at ha
    rw [finsetProb_eq_card_div, Finset.filter_eq_empty_iff.2, Finset.card_empty]
    · simp
    · intro A hA
      rw [mem_annCoeff.1 ha _ (Mvec_mem_packetSpace ((hmemT A).1 hA).1 u)]
      decide
  have hgood : ∀ a ∈ Fa \ Bad,
      |finsetProb T (fun A => funOfCoeff a (Mvec J s A u) = 1) - 1 / 2| ≤ (1 / 2 : ℝ) ^ (s + 1) := by
    intro a ha
    rw [Finset.mem_sdiff, hFadef, hBaddef, mem_subFinset, mem_subFinset] at ha
    have hfa : ∃ z ∈ packetSpace Es, funOfCoeff a z ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact ha.2 (mem_annCoeff.2 hcon)
    have h := abs_condProb_Mvec_sub_half_le (by omega : 0 < ℓ) hq₀ J Es (funOfCoeff a) hfa A'
      hA'adv u (by rw [hudef]; exact stdBasis_notMem_lowSpace hq₀)
    rwa [condProb_eq_finsetProb] at h
  have hSsplit : |S - ((Fa.card : ℝ) - (Bad.card : ℝ)) / 2|
      ≤ ((Fa.card : ℝ) - (Bad.card : ℝ)) * (1 / 2 : ℝ) ^ (s + 1) := by
    have hcards : ((Fa \ Bad).card : ℝ) = (Fa.card : ℝ) - (Bad.card : ℝ) := by
      have hn : (Fa \ Bad).card + Bad.card = Fa.card :=
        Finset.card_sdiff_add_card_eq_card hBadsub
      have hnR : ((Fa \ Bad).card : ℝ) + (Bad.card : ℝ) = (Fa.card : ℝ) := by exact_mod_cast hn
      linarith
    have hSeq : S = ∑ a ∈ Fa \ Bad, finsetProb T (fun A => funOfCoeff a (Mvec J s A u) = 1) := by
      rw [hSdef, ← Finset.sum_sdiff hBadsub, Finset.sum_congr rfl hzeroBad, Finset.sum_const_zero,
        add_zero]
    rw [hSeq, ← hcards]
    have hdist : (∑ a ∈ Fa \ Bad, finsetProb T (fun A => funOfCoeff a (Mvec J s A u) = 1))
          - ((Fa \ Bad).card : ℝ) / 2
        = ∑ a ∈ Fa \ Bad, (finsetProb T (fun A => funOfCoeff a (Mvec J s A u) = 1) - 1 / 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hdist]
    calc |∑ a ∈ Fa \ Bad, (finsetProb T (fun A => funOfCoeff a (Mvec J s A u) = 1) - 1 / 2)|
        ≤ ∑ a ∈ Fa \ Bad, |finsetProb T (fun A => funOfCoeff a (Mvec J s A u) = 1) - 1 / 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Fa \ Bad, (1 / 2 : ℝ) ^ (s + 1) := Finset.sum_le_sum hgood
      _ = ((Fa \ Bad).card : ℝ) * (1 / 2 : ℝ) ^ (s + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hSval : S * (T.card : ℝ)
      = ∑ a ∈ Fa, ((T.filter (fun A => funOfCoeff a (Mvec J s A u) = 1)).card : ℝ) := by
    rw [hSdef, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      rw [finsetProb_eq_card_div, div_mul_cancel₀ _ (ne_of_gt hTR)]
  have hMM' : (T.filter (fun A => Mvec J s A u ∈ W)).card
      + (T.filter (fun A => ¬ (Mvec J s A u ∈ W))).card = T.card :=
    Finset.card_filter_add_card_filter_not (s := T) (p := fun A => Mvec J s A u ∈ W)
  have hdoubleR : 2 * (S * (T.card : ℝ))
      = (Fa.card : ℝ) * ((T.card : ℝ) - ((T.filter (fun A => Mvec J s A u ∈ W)).card : ℝ)) := by
    have hR : (2 : ℝ) * ∑ a ∈ Fa, ((T.filter (fun A => funOfCoeff a (Mvec J s A u) = 1)).card : ℝ)
        = (Fa.card : ℝ) * ((T.filter (fun A => ¬ (Mvec J s A u ∈ W))).card : ℝ) := by
      exact_mod_cast congrArg (Nat.cast (R := ℝ)) hdouble
    have hMM'R : ((T.filter (fun A => Mvec J s A u ∈ W)).card : ℝ)
        + ((T.filter (fun A => ¬ (Mvec J s A u ∈ W))).card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast congrArg (Nat.cast (R := ℝ)) hMM'
    rw [hSval, show (T.card : ℝ) - ((T.filter (fun A => Mvec J s A u ∈ W)).card : ℝ)
      = ((T.filter (fun A => ¬ (Mvec J s A u ∈ W))).card : ℝ) from by linarith]
    exact hR
  rw [finsetProb_eq_card_div]
  set Mc : ℝ := ((T.filter (fun A => Mvec J s A u ∈ W)).card : ℝ) with hMcdef
  set n : ℝ := (Fa.card : ℝ) with hndef
  set m : ℝ := (Bad.card : ℝ) with hmdef
  have hmpos : (0 : ℝ) < m := by rw [hmdef]; exact_mod_cast hBadpos
  have hnm : n = 2 ^ w * m := by rw [hndef, hmdef]; exact_mod_cast hFaBad
  have hnpos : (0 : ℝ) < n := by rw [hnm]; positivity
  -- `2S = n (1 - Mc/Tc)`, hence `|m - n·(Mc/Tc)| ≤ (n - m)·2^{-s}`.
  have h2S : 2 * S = n * (1 - Mc / (T.card : ℝ)) := by
    have := hdoubleR
    field_simp at this ⊢
    linarith
  have habs : |m - n * (Mc / (T.card : ℝ))| ≤ (n - m) * (1 / 2 : ℝ) ^ s := by
    have hexp : n * (1 - Mc / (T.card : ℝ)) = n - n * (Mc / (T.card : ℝ)) := by ring
    have hrw : m - n * (Mc / (T.card : ℝ)) = 2 * (S - (n - m) / 2) := by linarith [h2S, hexp]
    rw [hrw, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |S - (n - m) / 2| ≤ 2 * ((n - m) * (1 / 2 : ℝ) ^ (s + 1)) := by linarith [hSsplit]
      _ = (n - m) * (1 / 2 : ℝ) ^ s := by rw [pow_succ]; ring
  -- Divide by `n = 2^w m`.
  have hpow : (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w = 1 := by
    rw [div_pow, one_pow, mul_div_assoc', mul_one, div_self (by positivity)]
  have hfactor : m - n * (Mc / (T.card : ℝ)) = n * ((1 / 2 : ℝ) ^ w - Mc / (T.card : ℝ)) := by
    rw [hnm]
    have : (2 : ℝ) ^ w * m * (1 / 2 : ℝ) ^ w = m := by
      rw [mul_comm ((2:ℝ)^w) m, mul_assoc, hpow, mul_one]
    ring_nf
    ring_nf at this
    linarith
  rw [hfactor, abs_mul, abs_of_pos hnpos] at habs
  have hfinal : |(1 / 2 : ℝ) ^ w - Mc / (T.card : ℝ)| ≤ (1 / 2 : ℝ) ^ s := by
    have hle' : n * |(1 / 2 : ℝ) ^ w - Mc / (T.card : ℝ)| ≤ n * (1 / 2 : ℝ) ^ s := by
      refine le_trans habs ?_
      have : (0 : ℝ) ≤ m := le_of_lt hmpos
      nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) s]
    exact le_of_mul_le_mul_left hle' hnpos
  rw [abs_sub_comm] at hfinal
  exact hfinal

/-- **Proposition 6.20 of TR26-179** (zoom-out probability of a codimension-`w` subspace). For
`W ⊆ 𝒱(ℰ')` of codimension `w` and a fixed `𝒜' ∈ 𝒜_J(ℰ', ℓ-1, 2s)` with `σ(𝒜') ⊆ W`,
`|P_{𝒜 ∈ 𝒜_J(ℰ',ℓ,s)}[σ(𝒜) ⊆ W | 𝒜_{[ℓ-1]} = 𝒜'] - 2^{-w}| ≤ 2^{-s}`.

This is the `q₀ = ℓ-1` instance of `abs_condProb_Mspan_succ_sub_le`, where `𝔽₂^{q₀+1} = 𝔽₂^ℓ` and
so `Mspan_J(𝒜, 𝔽₂^{q₀+1}) = σ(𝒜)`. The second parameter of the sub-advice is written
`2^{ℓ-(ℓ-1)}·s` rather than the paper's `2s`, which it equals only propositionally. -/
theorem abs_condProb_sigmaAdv_le_sub_le {t ℓ s w : ℕ} (hℓ : 0 < ℓ)
    (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (A' : MixedAdvice ι t (ℓ - 1) (advLength (ℓ - 1) (2 ^ (ℓ - (ℓ - 1)) * s)))
    (hA'adv : IsAdvice J Es A')
    (hA' : sigmaAdv J (2 ^ (ℓ - (ℓ - 1)) * s) A' ≤ W) :
    |condProb (adviceFinset (q := advLength ℓ s) J Es)
        (fun A => subAdvice (Nat.sub_le ℓ 1) (advLength_sub_le (Nat.sub_le ℓ 1)) A = A')
        (fun A => sigmaAdv J s A ≤ W) - (1 / 2 : ℝ) ^ w| ≤ (1 / 2 : ℝ) ^ s := by
  classical
  have hq₀ : ℓ - 1 < ℓ := by omega
  have h₁ : (ℓ - 1) + 1 ≤ ℓ := by omega
  have h := abs_condProb_Mspan_succ_sub_le hq₀ h₁ J Es W hW hcodim A' hA'adv hA'
  rw [condProb_eq_finsetProb] at h ⊢
  rw [finsetProb_congr _ (E' := fun A => Mspan J s A (lowSpace h₁) ≤ W) fun A _ => ?_]
  · exact h
  · rw [lowSpace_eq_top h₁ (by omega), ← sigmaAdv_eq_Mspan_top]

/-- **Corollary 6.21 of TR26-179**, the multiplicative form: iterating Proposition 6.20 gives
`(2^{-w} - 2^{-s})^{ℓ-q₀} ≤ P[σ(𝒜) ⊆ W | 𝒜_{[q₀]} = 𝒜'] ≤ (2^{-w} + 2^{-s})^{ℓ-q₀}`.
The proof is the induction the paper describes: `finsetProb_bounds_of_fiberwise` splits the
conditioning event over the value of `𝒜_{[q₀+1]}`, and `abs_condProb_Mspan_succ_sub_le` bounds the
weight of the good fibres. -/
theorem condProb_sigmaAdv_le_pow_bounds {t ℓ s w : ℕ}
    (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (hlow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s) :
    ∀ (d q₀ : ℕ) (hq₀ : q₀ < ℓ), q₀ + (d + 1) = ℓ →
      ∀ A' : MixedAdvice ι t q₀ (advLength q₀ (2 ^ (ℓ - q₀) * s)),
        IsAdvice J Es A' → sigmaAdv J (2 ^ (ℓ - q₀) * s) A' ≤ W →
          ((1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s) ^ (d + 1)
              ≤ condProb (adviceFinset (q := advLength ℓ s) J Es)
                  (fun A => subAdvice hq₀.le (advLength_sub_le hq₀.le) A = A')
                  (fun A => sigmaAdv J s A ≤ W) ∧
            condProb (adviceFinset (q := advLength ℓ s) J Es)
                  (fun A => subAdvice hq₀.le (advLength_sub_le hq₀.le) A = A')
                  (fun A => sigmaAdv J s A ≤ W)
              ≤ ((1 / 2 : ℝ) ^ w + (1 / 2 : ℝ) ^ s) ^ (d + 1) := by
  classical
  have hupper : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w + (1 / 2 : ℝ) ^ s := by positivity
  intro d
  induction d with
  | zero =>
    intro q₀ hq₀ hd A' hA'adv hA'
    have h₁ : q₀ + 1 ≤ ℓ := by omega
    have h := abs_condProb_Mspan_succ_sub_le hq₀ h₁ J Es W hW hcodim A' hA'adv hA'
    rw [condProb_eq_finsetProb] at h ⊢
    rw [finsetProb_congr _ (E' := fun A => Mspan J s A (lowSpace h₁) ≤ W)
      (fun A _ => by rw [lowSpace_eq_top h₁ (by omega), ← sigmaAdv_eq_Mspan_top]), pow_one,
      pow_one]
    rw [abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  | succ d ih =>
    intro q₀ hq₀ hd A' hA'adv hA'
    have hq₀' : q₀ + 1 < ℓ := by omega
    have hle : q₀ ≤ ℓ := hq₀.le
    have hle' : q₀ + 1 ≤ ℓ := hq₀'.le
    have hq : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ advLength ℓ s := advLength_sub_le hle
    have hq' : advLength (q₀ + 1) (2 ^ (ℓ - (q₀ + 1)) * s) ≤ advLength ℓ s :=
      advLength_sub_le hle'
    have hstep : q₀ ≤ q₀ + 1 := Nat.le_succ q₀
    have hqstep : advLength q₀ (2 ^ (ℓ - q₀) * s)
        ≤ advLength (q₀ + 1) (2 ^ (ℓ - (q₀ + 1)) * s) := advLength_sub_mono hle'
    rw [condProb_eq_finsetProb]
    set T := (adviceFinset (q := advLength ℓ s) J Es).filter
      (fun A => subAdvice hle hq A = A') with hTdef
    have hmemT : ∀ A, A ∈ T ↔ (IsAdvice J Es A ∧ subAdvice hle hq A = A') := fun A => by
      rw [hTdef, Finset.mem_filter, mem_adviceFinset]
    -- The refinement map: one more level of sub-advice.
    have hbnd : ∀ b ∈ T.image (fun A => subAdvice hle' hq' A),
        sigmaAdv J (2 ^ (ℓ - (q₀ + 1)) * s) b ≤ W →
        ((1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s) ^ (d + 1)
            ≤ finsetProb (T.filter fun A => subAdvice hle' hq' A = b)
                (fun A => sigmaAdv J s A ≤ W) ∧
          finsetProb (T.filter fun A => subAdvice hle' hq' A = b)
              (fun A => sigmaAdv J s A ≤ W)
            ≤ ((1 / 2 : ℝ) ^ w + (1 / 2 : ℝ) ^ s) ^ (d + 1) := by
      intro b hb hGb
      obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.1 hb
      have hfib : (T.filter fun A => subAdvice hle' hq' A = subAdvice hle' hq' A₀)
          = (adviceFinset (q := advLength ℓ s) J Es).filter
              (fun A => subAdvice hle' hq' A = subAdvice hle' hq' A₀) := by
        ext A
        simp only [Finset.mem_filter, hTdef]
        constructor
        · rintro ⟨⟨hA, -⟩, hgA⟩
          exact ⟨hA, hgA⟩
        · rintro ⟨hA, hgA⟩
          refine ⟨⟨hA, ?_⟩, hgA⟩
          have h1 : subAdvice hle hq A = subAdvice hstep hqstep (subAdvice hle' hq' A) := rfl
          have h2 : subAdvice hle hq A₀ = subAdvice hstep hqstep (subAdvice hle' hq' A₀) := rfl
          rw [h1, hgA, ← h2]
          exact ((hmemT A₀).1 hA₀).2
      rw [hfib, ← condProb_eq_finsetProb]
      exact ih (q₀ + 1) hq₀' (by omega) (subAdvice hle' hq' A₀)
        (isAdvice_subAdvice hle' hq' ((hmemT A₀).1 hA₀).1) hGb
    have hmain := finsetProb_bounds_of_fiberwise T (fun A => subAdvice hle' hq' A)
      (fun A => sigmaAdv J s A ≤ W)
      (fun b => sigmaAdv J (2 ^ (ℓ - (q₀ + 1)) * s) b ≤ W)
      (pow_nonneg hlow (d + 1))
      (fun A _ hEv => le_trans (sigmaAdv_subAdvice_le J s hle' hq' le_rfl A) hEv) hbnd
    -- The weight of the good fibres is Proposition 6.20.
    have hgoodProb : |finsetProb T
          (fun A => sigmaAdv J (2 ^ (ℓ - (q₀ + 1)) * s) (subAdvice hle' hq' A) ≤ W)
        - (1 / 2 : ℝ) ^ w| ≤ (1 / 2 : ℝ) ^ s := by
      have h := abs_condProb_Mspan_succ_sub_le hq₀ hle' J Es W hW hcodim A' hA'adv hA'
      rw [condProb_eq_finsetProb] at h
      rw [finsetProb_congr _ (E' := fun A => Mspan J s A (lowSpace hle') ≤ W)
        (fun A _ => by rw [Mspan_lowSpace J s hle' hq' le_rfl A])]
      exact h
    rw [abs_le] at hgoodProb
    have hLnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s) ^ (d + 1) := pow_nonneg hlow _
    have hUnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ w + (1 / 2 : ℝ) ^ s) ^ (d + 1) := pow_nonneg hupper _
    constructor
    · refine le_trans ?_ hmain.1
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [sub_eq_add_neg, add_comm] using le_sub_iff_add_le.mp hgoodProb.1) hLnn
    · refine le_trans hmain.2 ?_
      rw [pow_succ]
      have hprob := sub_le_iff_le_add.mp hgoodProb.2
      rw [add_comm ((1 / 2 : ℝ) ^ s) ((1 / 2 : ℝ) ^ w)] at hprob
      exact mul_le_mul_of_nonneg_left hprob hUnn

/-- **Corollary 6.21 of TR26-179**: iterating Proposition 6.20 from `q₀` up to `ℓ`.  For
`s ≥ ℓ + w` and `𝒜' ∈ 𝒜_J(ℰ', q₀, 2^{ℓ-q₀}s)` with `σ(𝒜') ⊆ W`,
`2^{-w(ℓ-q₀)-1} ≤ P[σ(𝒜) ⊆ W | 𝒜_{[q₀]} = 𝒜'] ≤ 2^{-w(ℓ-q₀)+1}`. -/
theorem condProb_sigmaAdv_le_bounds {t ℓ s w q₀ : ℕ} (hs : ℓ + w ≤ s) (hq₀ : q₀ < ℓ)
    (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (A' : MixedAdvice ι t q₀ (advLength q₀ (2 ^ (ℓ - q₀) * s)))
    (hA'adv : IsAdvice J Es A')
    (hA' : sigmaAdv J (2 ^ (ℓ - q₀) * s) A' ≤ W) :
    (1 / 2 : ℝ) ^ (w * (ℓ - q₀)) / 2
        ≤ condProb (adviceFinset (q := advLength ℓ s) J Es)
            (fun A => subAdvice hq₀.le (advLength_sub_le hq₀.le) A = A')
            (fun A => sigmaAdv J s A ≤ W) ∧
      condProb (adviceFinset (q := advLength ℓ s) J Es)
          (fun A => subAdvice hq₀.le (advLength_sub_le hq₀.le) A = A')
          (fun A => sigmaAdv J s A ≤ W)
        ≤ 2 * (1 / 2 : ℝ) ^ (w * (ℓ - q₀)) := by
  classical
  -- `ℓ - q₀` is written out below: `set D := ℓ - q₀` would also rewrite the type index of `A'`
  -- (a `MixedAdvice` length) and cause a `whnf` timeout.
  have hDℓ : ℓ - q₀ ≤ ℓ := by omega
  -- `x = 2^{-w}`, `e = 2^{-s} = x·t` with `t = 2^{-(s-w)}`.
  have hxpos : (0 : ℝ) < (1 / 2 : ℝ) ^ w := by positivity
  have hsw : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) ^ w * (1 / 2 : ℝ) ^ (s - w) := by
    rw [← pow_add]
    congr 1
    omega
  have htnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s - w) := by positivity
  have htone : (1 / 2 : ℝ) ^ (s - w) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htℓ : (1 / 2 : ℝ) ^ (s - w) ≤ (1 / 2 : ℝ) ^ ℓ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  -- `(ℓ - q₀)·t ≤ 1/2`, because `2n ≤ 2^n`.
  have hnat : ∀ n : ℕ, 2 * n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have h2 : (2 : ℕ) ≤ 2 ^ n := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        rw [pow_succ]
        omega
  have hℓpow : (ℓ : ℝ) * (1 / 2 : ℝ) ^ ℓ ≤ 1 / 2 := by
    have h := hnat ℓ
    have hR : (2 : ℝ) * (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast h
    have hp : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hinv : (1 / 2 : ℝ) ^ ℓ = ((2 : ℝ) ^ ℓ)⁻¹ := by rw [div_pow, one_pow, one_div]
    rw [hinv, mul_comm, ← div_eq_inv_mul, div_le_iff₀ hp]
    linarith
  have hDt : ((ℓ - q₀ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s - w) ≤ 1 / 2 := by
    have hDR : ((ℓ - q₀ : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDℓ
    calc ((ℓ - q₀ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s - w) ≤ (ℓ : ℝ) * (1 / 2 : ℝ) ^ ℓ := by
          apply mul_le_mul hDR htℓ htnn (by positivity)
      _ ≤ 1 / 2 := hℓpow
  -- Bernoulli both ways.
  have hbern : 1 - ((ℓ - q₀ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s - w)
      ≤ (1 - (1 / 2 : ℝ) ^ (s - w)) ^ (ℓ - q₀) := by
    have h := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ (s - w)) (by linarith) (ℓ - q₀)
    calc 1 - ((ℓ - q₀ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s - w)
        = 1 + ((ℓ - q₀ : ℕ) : ℝ) * (-(1 / 2 : ℝ) ^ (s - w)) := by ring
      _ ≤ (1 + -(1 / 2 : ℝ) ^ (s - w)) ^ (ℓ - q₀) := h
      _ = (1 - (1 / 2 : ℝ) ^ (s - w)) ^ (ℓ - q₀) := by ring_nf
  have hlowpow : (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ (s - w)) ^ (ℓ - q₀) := by linarith
  have hupppow : (1 + (1 / 2 : ℝ) ^ (s - w)) ^ (ℓ - q₀) ≤ 2 := by
    have hprod : (1 + (1 / 2 : ℝ) ^ (s - w)) ^ (ℓ - q₀)
        * (1 - (1 / 2 : ℝ) ^ (s - w)) ^ (ℓ - q₀) ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have hposU : (0 : ℝ) ≤ (1 + (1 / 2 : ℝ) ^ (s - w)) ^ (ℓ - q₀) := by positivity
    nlinarith [hprod, hlowpow, hposU]
  -- Apply the multiplicative form.
  have hlow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s := by
    have : (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ w :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  obtain ⟨hlo, hhi⟩ := condProb_sigmaAdv_le_pow_bounds J Es W hW hcodim hlow0 (ℓ - q₀ - 1) q₀ hq₀
    (by omega) A' hA'adv hA'
  rw [show ℓ - q₀ - 1 + 1 = ℓ - q₀ from by omega] at hlo hhi
  -- Convert the multiplicative bounds into the stated ones.
  have hfact1 : ((1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ s) ^ (ℓ - q₀)
      = ((1 / 2 : ℝ) ^ w) ^ (ℓ - q₀) * (1 - (1 / 2 : ℝ) ^ (s - w)) ^ (ℓ - q₀) := by
    rw [← mul_pow]
    congr 1
    rw [hsw]
    ring
  have hfact2 : ((1 / 2 : ℝ) ^ w + (1 / 2 : ℝ) ^ s) ^ (ℓ - q₀)
      = ((1 / 2 : ℝ) ^ w) ^ (ℓ - q₀) * (1 + (1 / 2 : ℝ) ^ (s - w)) ^ (ℓ - q₀) := by
    rw [← mul_pow]
    congr 1
    rw [hsw]
    ring
  have hxD : ((1 / 2 : ℝ) ^ w) ^ (ℓ - q₀) = (1 / 2 : ℝ) ^ (w * (ℓ - q₀)) := by rw [← pow_mul]
  rw [hfact1, hxD] at hlo
  rw [hfact2, hxD] at hhi
  constructor
  · refine le_trans ?_ hlo
    rw [show (1 / 2 : ℝ) ^ (w * (ℓ - q₀)) / 2
        = (1 / 2 : ℝ) ^ (w * (ℓ - q₀)) * (1 / 2 : ℝ) from by ring]
    exact mul_le_mul_of_nonneg_left hlowpow (by positivity)
  · refine le_trans hhi ?_
    rw [show 2 * (1 / 2 : ℝ) ^ (w * (ℓ - q₀))
        = (1 / 2 : ℝ) ^ (w * (ℓ - q₀)) * 2 from by ring]
    exact mul_le_mul_of_nonneg_left hupppow (by positivity)

/-! ## §6.2.4: the mixed-type Grassmann graph -/

/-- **Definition 6.22 of TR26-179**: the low-rank (mixed-type) Grassmann graph (the paper's
reference [Gol23]), `MGr_J(ℰ', ℓ, s) = {σ(𝒜) | 𝒜 ∈ 𝒜*_J(ℰ', ℓ, s)}`, as a `Finset` of subspaces
of `𝒱(ℰ')`. -/
def mgrFinset {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (ℓ s : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact (satAdviceFinset (q := advLength ℓ s) ℓ s J Es).image (sigmaAdv J s)

/-- **Definition 6.22 of TR26-179**: `MGr_J(ℰ', ℓ, s)` as a predicate on subspaces. -/
def MGr {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (ℓ s : ℕ)
    (L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : Prop :=
  ∃ A : MixedAdvice ι t ℓ (advLength ℓ s), IsSatAdvice ℓ s J Es A ∧ sigmaAdv J s A = L

theorem mem_mgrFinset {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} {ℓ s : ℕ}
    {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} :
    L ∈ mgrFinset J Es ℓ s ↔ MGr J Es ℓ s L := by
  classical
  simp only [mgrFinset, Finset.mem_image, MGr, mem_satAdviceFinset]

/-- Definition 6.22: every vertex of the low-rank Grassmann graph is a subspace of `𝒱(ℰ')`. -/
theorem MGr.le_packetSpace {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} {ℓ s : ℕ}
    {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hL : MGr J Es ℓ s L) :
    L ≤ packetSpace Es := by
  obtain ⟨A, hA, rfl⟩ := hL
  exact sigmaAdv_le_packetSpace hA.1

/-- **Definition 6.22 of TR26-179**, well-definedness: `u ↦ Mvec_J(𝒜,u)` is *injective* for a
saturated advice sequence with a nonempty critical set, because its critical block
`Lvec(A_c,ℓ,u)` is nonzero for `u ≠ 0` (Remark 6.12).

Note that this needs `J ≠ ∅`, which Definition 6.22 does assume ("a nonempty subset of indices
`J ⊊ [t]`"), together with `ℓ, s ≥ 1`. -/
theorem mvecLin_injective {t ℓ s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hs : 0 < s) (hℓ : 0 < ℓ)
    {A : MixedAdvice ι t ℓ (advLength ℓ s)} (hA : IsSatAdvice ℓ s J Es A) :
    Function.Injective (mvecLin J s A) := by
  obtain ⟨c, hc⟩ := hJ
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  by_contra hne
  rw [LinearMap.mem_ker, mvecLin_apply] at hu
  have hblock : Lvec ℓ s (A.vec c) u = 0 := by
    classical
    have hcoord := congrFun hu
    funext p
    have h1 : (∑ c' ∈ J, block c' (Lvec ℓ s (A.vec c') u)) (c, p)
        = Lvec ℓ s (A.vec c) u p := by
      rw [Finset.sum_apply, Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [Ne.symm hc']
      · intro h; exact absurd hc h
    have h2 : (∑ j ∈ Jᶜ, block j (∑ b : Fin ℓ, u b • A.tensor j b)) (c, p) = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_compl] at hj
      have hne' : c ≠ j := fun h => hj (h ▸ hc)
      simp [hne']
    have h := hcoord (c, p)
    rw [Mvec, Pi.add_apply, h1, h2, add_zero] at h
    simpa using h
  exact Lvec_ne_zero (A.vec c) (hA.2 c hc) hs hℓ hne hblock

/-- **Definition 6.22 of TR26-179**, well-definedness: `σ(𝒜)` has dimension `ℓ`, so
`MGr_J(ℰ',ℓ,s) ⊆ Gr(𝒱(ℰ'), ℓ)`. The hypotheses `J ≠ ∅`, `s ≥ 1`, `ℓ ≥ 1` are those of
Definition 6.22. -/
theorem finrank_sigmaAdv {t ℓ s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hs : 0 < s) (hℓ : 0 < ℓ)
    {A : MixedAdvice ι t ℓ (advLength ℓ s)} (hA : IsSatAdvice ℓ s J Es A) :
    Module.finrank (ZMod 2) (sigmaAdv J s A) = ℓ := by
  rw [sigmaAdv, LinearMap.finrank_range_of_inj (mvecLin_injective hJ hs hℓ hA)]
  simp [F2Vec]

/-- **Definition 6.22 of TR26-179**: `MGr_J(ℰ',ℓ,s) ⊆ Gr(𝒱(ℰ'),ℓ)`, i.e. every vertex is an
`ℓ`-dimensional subspace of `𝒱(ℰ')`. -/
theorem MGr.finrank_eq {t ℓ s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hs : 0 < s) (hℓ : 0 < ℓ)
    {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hL : MGr J Es ℓ s L) :
    Module.finrank (ZMod 2) L = ℓ := by
  obtain ⟨A, hA, rfl⟩ := hL
  exact finrank_sigmaAdv hJ hs hℓ hA

/-! ## §6.2.5: extension of agreement

Lemma 6.25 itself is in `Hardness.FourToOne.Inner.LowRankExtension`, because its proof needs the
fixed-mass code theory of `Hardness.FourToOne.Inner.SaturatedCodes`, which imports this file. The
two definitions its statement is phrased with are here; `Hardness.FourToOne.Inner.Shadow` also
uses them. -/

/-- Restriction of a linear functional on `L'` to a subspace `L ≤ L'`. -/
def restrictFunctional {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {L L' : Submodule (ZMod 2) W} (h : L ≤ L') (g : L' →ₗ[ZMod 2] ZMod 2) :
    L →ₗ[ZMod 2] ZMod 2 := g.comp (Submodule.inclusion h)

/-- **Section 3.2.2 / Lemma 6.25 of TR26-179**: a table `F[·]` with `F[L] ∈ L^* ∪ {nil}` over all
subspaces of `𝒱(ℰ')`.  `none` is the paper's `nil`. -/
abbrev PacketTable (t : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : Type _ :=
  (L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) → Option (L →ₗ[ZMod 2] ZMod 2)

end

end Hardness.FourToOne.Inner
