import PCP.GoldreichSudan.Codes.InnerMultilinear
import Codes.Hadamard.Basic
import PCP.ABSSW.BooleanBLR
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Goldreich–Sudan §3.4 — a binary code

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes §3.4, "A Binary Code": the last concatenation step,
which composes the code of §3.3 (`PCP.GoldreichSudan.Codes.InnerMultilinear`) with the
Hadamard code `Codes.Hadamard.hadamard`, assuming `F = GF(2^{k''})`, so that the alphabet
becomes `{0,1}`.

The mathematical content of §3.4 is a pair of facts, which say that an
`F`-linear condition `∑_i α_i a_i = 0` on a constant number of oracle answers can be checked by
reading one bit from each answer's Hadamard encoding:

1. `⟨r, ∑_i α_i a_i⟩ ≡ ∑_i ⟨r, α_i a_i⟩ (mod 2)` — `fact1` below;
2. `a ↦ ⟨r, α·a⟩` is `F₂`-linear in the bits of `a`, with coefficients depending only on `r` and
   `α`, hence is a single Hadamard query — `fact2` and `hadamard_hadQuery` below.

## Modeling choices

* **The pairing `⟨u, v⟩` is the coordinate pairing in a chosen `F₂`-basis** `b` of `F`, i.e.
  `⟨u, v⟩ = ∑_i (b.repr u)_i · (b.repr v)_i`. This is precisely GS's "inner-product modulo 2 of
  (the `GF(2^{k''})` elements) `u` and `v` (viewed as `k''`-bit long vectors)",
  which is a statement about *bit vectors*, i.e. about a basis
  representation; it is not the trace form. The trace form
  `FiniteField.trace_to_zmod_nondegenerate` would
  give a basis-free nondegenerate pairing, but GS's Fact 2 is stated about "the bits of `a`", so
  a coordinate pairing is the faithful reading, and it is nondegenerate on the nose
  (`bitPairing_eq_zero_iff`) without any extra theory.
* **`F` is a general finite field with an `F₂`-basis indexed by `Fin k''`**, rather than the
  literal `GaloisField 2 k''`, so the results apply to whatever concrete `F` the earlier stages
  provide; the section `GaloisFieldInstance` at the end supplies the basis and the two cardinality
  facts for GS's choice `F = GF(2^{k''})`.
* **The final code is a plain encoding function `binaryEncode`, not a `Code (ZMod 2) K N`.**
  GS's message length `k k' k''` is not an integer in general (see the discussion of Eq. (1) in
  `PCP.GoldreichSudan.Codes.FSCode` and `ERRATA.md` E28: `k = binom(m+d,m)/(d+1)`), so a `Code`
  instantiation would have to invent an integer `K`. The block length `n n' n''` *is* a cardinality and is
  proved as `card_binaryIndex`.

## Main definitions

* `bits`, `bitsₗ` — the `k''`-bit representation of an element of `F`.
* `bitPairing`, `bitPairingₗ` — GS's `⟨u, v⟩`, and its `F₂`-linearity in the
  second argument.
* `hadQuery` — the single Hadamard query determined by `r` and `α`.
* `hadEncode`, `binaryEncode` — the Hadamard layer and the final binary concatenated code.
* `Kparam` — GS's `K = k k' k'' ≈ h^{(e−1)h}`.

## Main results

* `fact1` — **Fact 1**: `⟨r, ∑_i α_i a_i⟩ = ∑_i ⟨r, α_i a_i⟩ mod 2`.
* `fact2`, `mulPairingₗ`, `hadamard_hadQuery` — **Fact 2**: `a ↦ ⟨r, α·a⟩` is
  an `F →ₗ[ZMod 2] ZMod 2` (namely `⟨r, ·⟩ ∘ (α · )`, the composite of the `F₂`-linear
  endomorphism "multiplication by `α`" with the `F₂`-functional `⟨r, ·⟩`), it is the explicit
  linear combination `∑_i ⟨r, α b_i⟩ · (bits of a)_i` of the bits of `a` with coefficients
  depending only on `α` and `r`, and it is therefore obtained by *one* query to the Hadamard
  coding of `a`.
* `check_linear_condition` — the two facts combined: the whole check
  `⟨r, ∑_i α_i a_i⟩` is the sum of one Hadamard-oracle bit per answer `a_i`, so the emulation of
  the outer test reads a constant number of entries of the inner code.
* `bitPairing_eq_zero_iff`, `eventProb_bitPairing_ne_zero` — nondegeneracy of `⟨·,·⟩` and the
  resulting detection probability `1/2` for a random `r`.
* `card_binaryIndex` — the block length `n n' n''` of the final code.
* `eventually_twoPower_parameter_two_window` — an eventual choice of characteristic-two field
  for the §3.3/§3.4 parameters.
* `GaloisField` section — `gfBasis`, `card_galoisField_two`: `n'' = 2^{k''} = |F|`,
  and the concrete field-window specialization.
* `consecutive_K_ratio` — GS's density claim about consecutive values of `K`,
  proved in eventual (`Filter.atTop`) form.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ### A general finite-probability fact used for the `1/2` detection bound -/

/-- The probabilities of an event and its complement sum to `1`. -/
theorem eventProb_add_not {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    Probability.eventProb E + Probability.eventProb (fun ω => ¬ E ω) = 1 := by
  classical
  unfold Probability.eventProb Probability.avg
  rw [← add_div, ← Finset.sum_add_distrib]
  have hpt : ∀ ω : Ω, (if E ω then (1 : ℝ) else 0) + (if ¬ E ω then (1 : ℝ) else 0) = 1 := by
    intro ω
    by_cases hE : E ω <;> simp [hE]
  have hgoal : (∑ ω : Ω, ((if E ω then (1 : ℝ) else 0) + (if ¬ E ω then (1 : ℝ) else 0)))
      / (Fintype.card Ω : ℝ) = 1 := by
    rw [Finset.sum_congr rfl fun ω _ => hpt ω]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  convert hgoal using 5

/-! ### Bits of a field element and the mod-2 pairing -/

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {k'' : ℕ}

/-- **The `k''`-bit representation of `a ∈ F`** ("viewed as `k''`-bit long
vectors"): the coordinates of `a` in the chosen `F₂`-basis `b`. -/
def bits (b : Module.Basis (Fin k'') (ZMod 2) F) (a : F) : Fin k'' → ZMod 2 :=
  fun i => b.repr a i

/-- `bits` is `F₂`-linear — the bits of `a` really are `F₂`-coordinates. -/
def bitsₗ (b : Module.Basis (Fin k'') (ZMod 2) F) : F →ₗ[ZMod 2] (Fin k'' → ZMod 2) where
  toFun := bits b
  map_add' x y := by funext i; simp [bits]
  map_smul' c x := by funext i; simp [bits]

@[simp] theorem bitsₗ_apply (b : Module.Basis (Fin k'') (ZMod 2) F) (a : F) :
    bitsₗ b a = bits b a := rfl

@[simp] theorem bits_basis (b : Module.Basis (Fin k'') (ZMod 2) F) (i j : Fin k'') :
    bits b (b j) i = if i = j then 1 else 0 := by
  simp [bits, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

/-- Every `a ∈ F` is the `F₂`-combination of the basis with its own bits as coefficients. -/
theorem sum_bits_smul (b : Module.Basis (Fin k'') (ZMod 2) F) (a : F) :
    ∑ i : Fin k'', bits b a i • b i = a :=
  Module.Basis.sum_repr b a

/-- **GS's `⟨u, v⟩`**: the inner product modulo 2 of the bit vectors of `u`
and `v`. -/
def bitPairing (b : Module.Basis (Fin k'') (ZMod 2) F) (u v : F) : ZMod 2 :=
  ∑ i : Fin k'', bits b u i * bits b v i

theorem bitPairing_comm (b : Module.Basis (Fin k'') (ZMod 2) F) (u v : F) :
    bitPairing b u v = bitPairing b v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **`⟨r, ·⟩` is an `F₂`-functional on `F`** — the second half of GS's parenthetical at
GS §3.4 ("`⟨r, v⟩` is a linear combination with coefficients depending only on `r` of
the bits of `v`"). -/
def bitPairingₗ (b : Module.Basis (Fin k'') (ZMod 2) F) (r : F) : F →ₗ[ZMod 2] ZMod 2 where
  toFun v := bitPairing b r v
  map_add' v w := by
    simp only [bitPairing, ← bitsₗ_apply, map_add, Pi.add_apply, mul_add]
    exact Finset.sum_add_distrib
  map_smul' c v := by
    simp only [bitPairing, ← bitsₗ_apply, map_smul, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

@[simp] theorem bitPairingₗ_apply (b : Module.Basis (Fin k'') (ZMod 2) F) (r v : F) :
    bitPairingₗ b r v = bitPairing b r v := rfl

/-- **Fact 1**: `⟨r, ∑_i α_i a_i⟩ ≡ ∑_i ⟨r, α_i a_i⟩ (mod 2)`. -/
theorem fact1 {ι : Type*} [Fintype ι] (b : Module.Basis (Fin k'') (ZMod 2) F) (r : F)
    (α a : ι → F) :
    bitPairing b r (∑ i : ι, α i * a i) = ∑ i : ι, bitPairing b r (α i * a i) := by
  exact map_sum (bitPairingₗ b r) (fun i => α i * a i) Finset.univ

/-! ### Fact 2: `⟨r, α·a⟩` is `F₂`-linear in the bits of `a` -/

/-- **Fact 2 as an `F₂`-linear map**: `a ↦ ⟨r, α·a⟩` is the composite
of the `F₂`-linear endomorphism "multiplication by `α`" of `GF(2^{k''})` with the `F₂`-functional
`⟨r, ·⟩`. -/
def mulPairingₗ (b : Module.Basis (Fin k'') (ZMod 2) F) (r α : F) : F →ₗ[ZMod 2] ZMod 2 :=
  (bitPairingₗ b r).comp (LinearMap.mulLeft (ZMod 2) α)

@[simp] theorem mulPairingₗ_apply (b : Module.Basis (Fin k'') (ZMod 2) F) (r α a : F) :
    mulPairingₗ b r α a = bitPairing b r (α * a) := rfl

/-- **The single Hadamard query determined by `r` and `α`**: the coefficient
vector of the `F₂`-functional `a ↦ ⟨r, α·a⟩` in terms of the bits of `a`, namely
`(⟨r, α·b_i⟩)_{i}`. It depends only on `r` and `α`, as GS require. -/
def hadQuery (b : Module.Basis (Fin k'') (ZMod 2) F) (r α : F) : Fin k'' → ZMod 2 :=
  fun i => bitPairing b r (α * b i)

/-- **Fact 2**: `⟨r, α_i a_i⟩` is a linear combination, with coefficients
depending only on `α_i` and `r`, of the bits of `a_i`. -/
theorem fact2 (b : Module.Basis (Fin k'') (ZMod 2) F) (r α a : F) :
    bitPairing b r (α * a) = ∑ i : Fin k'', hadQuery b r α i * bits b a i := by
  conv_lhs => rw [← sum_bits_smul b a]
  rw [Finset.mul_sum]
  have hstep : ∀ i : Fin k'', α * (bits b a i • b i) = bits b a i • (α * b i) := by
    intro i
    rw [mul_smul_comm]
  rw [Finset.sum_congr rfl fun i _ => hstep i]
  rw [← bitPairingₗ_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, bitPairingₗ_apply, smul_eq_mul, hadQuery, mul_comm]

/-- **Fact 2, as a single query to the Hadamard coding of `a`**: the value
`⟨r, α·a⟩` is exactly the entry of the Hadamard encoding of the bits of `a` at the query
`hadQuery b r α`. -/
theorem hadamard_hadQuery (b : Module.Basis (Fin k'') (ZMod 2) F) (r α a : F) :
    Codes.Hadamard.hadamard (bits b a) (hadQuery b r α) = bitPairing b r (α * a) := by
  rw [Codes.Hadamard.hadamard, fact2]

/-- **The check of GS §3.4**: to verify the `F`-linear condition
`∑_i α_i a_i = 0` one picks a uniform `r ∈ GF(2^{k''})` and checks `⟨r, ∑_i α_i a_i⟩ ≡ 0 mod 2`,
and that quantity is the sum of *one* bit per oracle answer, read from the Hadamard encoding of
that answer at a query determined by `r` and `α_i`. Hence the emulation of the outer test reads a
constant number of entries of the inner code. -/
theorem check_linear_condition {ι : Type*} [Fintype ι]
    (b : Module.Basis (Fin k'') (ZMod 2) F) (r : F) (α a : ι → F) :
    ∑ i : ι, Codes.Hadamard.hadamard (bits b (a i)) (hadQuery b r (α i))
      = bitPairing b r (∑ i : ι, α i * a i) := by
  rw [fact1]
  exact Finset.sum_congr rfl fun i _ => hadamard_hadQuery b r (α i) (a i)

/-! ### Nondegeneracy of the pairing, and the `1/2` detection probability -/

@[simp] theorem bitPairing_basis_left (b : Module.Basis (Fin k'') (ZMod 2) F) (j : Fin k'')
    (v : F) : bitPairing b (b j) v = bits b v j := by
  rw [bitPairing, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [bits_basis, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- For a nonzero field coefficient, uniform `r : F` gives distinct one-bit Hadamard queries.
This is the injective half of the quantitative form of Fact 2 used for arbitrary blocks. -/
theorem hadQuery_injective (b : Module.Basis (Fin k'') (ZMod 2) F)
    {α : F} (hα : α ≠ 0) : Function.Injective fun r : F => hadQuery b r α := by
  intro r s hrs
  change hadQuery b r α = hadQuery b s α at hrs
  apply b.equivFun.injective
  funext j
  change bits b r j = bits b s j
  rw [← bitPairing_basis_left b j r, ← bitPairing_basis_left b j s,
    bitPairing_comm b (b j) r, bitPairing_comm b (b j) s]
  have hpair (a : F) : bitPairing b r (α * a) = bitPairing b s (α * a) := by
    rw [fact2, fact2, hrs]
  simpa [← mul_assoc, hα] using hpair (α⁻¹ * b j)

/-- **Nondegeneracy of `⟨·,·⟩`**: the only element paired to `0` with every
`r` is `0` itself. -/
theorem bitPairing_eq_zero_iff (b : Module.Basis (Fin k'') (ZMod 2) F) (v : F) :
    (∀ r : F, bitPairing b r v = 0) ↔ v = 0 := by
  constructor
  · intro hv
    have hbits : ∀ j, bits b v j = 0 := by
      intro j
      rw [← bitPairing_basis_left b j v]
      exact hv _
    have : b.repr v = 0 := by
      ext j
      simpa [bits] using hbits j
    simpa using congrArg b.repr.symm this
  · rintro rfl r
    simp [bitPairing, bits]

/-- `⟨·, v⟩` as an `F₂`-functional of its *first* argument. -/
def bitPairingLeftₗ (b : Module.Basis (Fin k'') (ZMod 2) F) (v : F) : F →ₗ[ZMod 2] ZMod 2 where
  toFun r := bitPairing b r v
  map_add' r r' := by
    simp only [bitPairing_comm b _ v]
    exact (bitPairingₗ b v).map_add r r'
  map_smul' c r := by
    simp only [bitPairing_comm b _ v]
    exact (bitPairingₗ b v).map_smul c r

/-- A nonzero `F₂`-functional takes each of its two values on exactly half of a finite
`F₂`-vector space. -/
theorem eventProb_linearMap_ne_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (φ : V →ₗ[ZMod 2] ZMod 2) {r₀ : V} (hr₀ : φ r₀ ≠ 0) :
    Probability.eventProb (fun r : V => φ r ≠ 0) = 1 / 2 := by
  classical
  have : Nonempty V := ⟨0⟩
  have hone : φ r₀ = 1 := by
    have hz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact hz _ hr₀
  have hshift : Probability.eventProb (fun r : V => ¬ (φ r ≠ 0))
      = Probability.eventProb (fun r : V => φ r ≠ 0) := by
    refine Probability.eventProb_equiv (Equiv.addRight r₀) _ _ (fun r => ?_)
    simp only [Equiv.coe_addRight, map_add, hone, not_not]
    have key : ∀ x : ZMod 2, (x = 0) ↔ (x + 1 ≠ 0) := by decide
    exact key (φ r)
  have hsum := eventProb_add_not (fun r : V => φ r ≠ 0)
  rw [hshift] at hsum
  linarith

/-- **A random `r` detects a nonzero value with probability `1/2`**: this is
why checking `⟨r, ∑_i α_i a_i⟩ ≡ 0 mod 2` for a uniform `r` is a sound substitute for checking
`∑_i α_i a_i = 0` over `F`. -/
theorem eventProb_bitPairing_ne_zero [Fintype F] (b : Module.Basis (Fin k'') (ZMod 2) F) {v : F}
    (hv : v ≠ 0) : Probability.eventProb (fun r : F => bitPairing b r v ≠ 0) = 1 / 2 := by
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : F, bitPairing b r₀ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv ((bitPairing_eq_zero_iff b v).mp hcon)
  exact eventProb_linearMap_ne_zero (bitPairingLeftₗ b v) (r₀ := r₀) hr₀

/-! ### The Hadamard layer and the final binary code -/

/-- **The Hadamard code applied to an element of `F`**: "the Hadamard code is
used to code elements of `F` by binary sequences of length `n'' = 2^{k''}`". -/
def hadEncode (b : Module.Basis (Fin k'') (ZMod 2) F) (a : F) : (Fin k'' → ZMod 2) → ZMod 2 :=
  fun q => Codes.Hadamard.hadamard (bits b a) q

@[simp] theorem hadQuery_zero (b : Module.Basis (Fin k'') (ZMod 2) F) (r : F) :
    hadQuery b r 0 = 0 := by
  funext i
  simp [hadQuery, ← bitPairingₗ_apply]

@[simp] theorem hadEncode_zero_query (b : Module.Basis (Fin k'') (ZMod 2) F) (a : F) :
    hadEncode b a 0 = 0 := by
  simp [hadEncode, Codes.Hadamard.hadamard]

theorem hadEncode_apply (b : Module.Basis (Fin k'') (ZMod 2) F) (a : F)
    (q : Fin k'' → ZMod 2) : hadEncode b a q = ∑ i, q i * bits b a i := rfl

/-- Reading `⟨r, α·a⟩` off the Hadamard block of `a` is one oracle query. -/
theorem hadEncode_hadQuery (b : Module.Basis (Fin k'') (ZMod 2) F) (r α a : F) :
    hadEncode b a (hadQuery b r α) = bitPairing b r (α * a) :=
  hadamard_hadQuery b r α a

/-- The ordinary BLR rejection event for one purported Hadamard block. -/
def hadamardBLRReject (H : (Fin k'' → ZMod 2) → ZMod 2)
    (xy : (Fin k'' → ZMod 2) × (Fin k'' → ZMod 2)) : Prop :=
  H xy.1 + H xy.2 ≠ H (xy.1 + xy.2)

/-- **The §3.4 Hadamard-block correction step**: every arbitrary binary
block is no farther from the Hadamard encoding of some field symbol than its BLR rejection
probability. -/
theorem exists_hadEncode_disagreement_le_blrReject [Fintype F]
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (H : (Fin k'' → ZMod 2) → ZMod 2) :
    ∃ a : F,
      Probability.eventProb (fun q : Fin k'' → ZMod 2 => H q ≠ hadEncode b a q) ≤
        Probability.eventProb (hadamardBLRReject H) := by
  classical
  obtain ⟨L, hL⟩ :=
    PCP.ABSSW.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2 H
  let E := DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) k''
  let x : Fin k'' → ZMod 2 := E.symm L
  let a : F := b.equivFun.symm x
  have hEx : E x = L := E.apply_symm_apply L
  have hbits : bits b a = x := by
    change b.equivFun (b.equivFun.symm x) = x
    exact b.equivFun.apply_symm_apply x
  have hL_apply : ∀ q : Fin k'' → ZMod 2, L q = hadEncode b a q := by
    intro q
    calc
      L q = E x q := congrArg (fun M => M q) hEx.symm
      _ = ∑ i : Fin k'', q i * x i :=
        DHK.HadLintest.hadAmbientDualEquiv_apply_apply x q
      _ = hadEncode b a q := by rw [hadEncode_apply, hbits]
  have haccept : DHK.HadLintest.globalBLRAcceptProb H =
      1 - Probability.eventProb (hadamardBLRReject H) := by
    rw [DHK.HadLintest.globalBLRAcceptProb]
    have hgood :
        (fun xy : (Fin k'' → ZMod 2) × (Fin k'' → ZMod 2) =>
          H xy.1 + H xy.2 = H (xy.1 + xy.2)) =
          fun xy => ¬ hadamardBLRReject H xy := by
      funext xy
      simp only [hadamardBLRReject, not_not]
    rw [hgood, Probability.eventProb_not_eq_one_sub]
  have hagreement : DHK.HadLintest.linearAgreementProb H L =
      1 - Probability.eventProb (fun q : Fin k'' → ZMod 2 => H q ≠ L q) := by
    rw [DHK.HadLintest.linearAgreementProb]
    have hgood :
        (fun q : Fin k'' → ZMod 2 => H q = L q) =
          fun q => ¬ (H q ≠ L q) := by
      funext q
      simp only [not_not]
    rw [hgood, Probability.eventProb_not_eq_one_sub]
  have hdisagreement :
      Probability.eventProb (fun q : Fin k'' → ZMod 2 => H q ≠ L q) ≤
        Probability.eventProb (hadamardBLRReject H) := by
    rw [haccept, hagreement] at hL
    linarith
  refine ⟨a, ?_⟩
  simpa only [← hL_apply] using hdisagreement

/-- Apply the §3.4 BLR correction independently to every block and average the resulting
within-block distances. -/
theorem exists_hadEncode_blockCorrection_avg_le [Fintype F]
    {A : Type*} [Fintype A] (b : Module.Basis (Fin k'') (ZMod 2) F)
    (w : A × (Fin k'' → ZMod 2) → ZMod 2) :
    ∃ a : A → F,
      Probability.avg (fun x : A =>
        PCP.RobustLTC.relativeDistance (fun q => w (x, q)) (hadEncode b (a x))) ≤
      Probability.avg (fun x : A =>
        Probability.eventProb (hadamardBLRReject (fun q => w (x, q)))) := by
  classical
  choose a ha using fun x : A =>
    exists_hadEncode_disagreement_le_blrReject b (fun q => w (x, q))
  refine ⟨a, Probability.avg_le_avg fun x => ?_⟩
  rw [← lemma32_eventProb_disagree_eq_relativeDistance
    (fun q => w (x, q)) (hadEncode b (a x))]
  exact ha x

/-- The one-bit query used to emulate one entry of an `F`-linear test row: query the Hadamard
block of the selected field answer at the functional determined by `r` and its coefficient. -/
def binaryEmulationQuery {A : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F) (r : F)
    (query : Fin q → A) (row : Fin q → F) (i : Fin q) :
    A × (Fin k'' → ZMod 2) :=
  (query i, hadQuery b r (row i))

/-- **The §3.4 one-bit emulation identity**: the parity of one
Hadamard query from every answer block is the pairing of `r` with the complete field-linear
defect. -/
theorem binaryEmulation_sum_eq {A : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F) (r : F)
    (query : Fin q → A) (row : Fin q → F) (a : A → F) :
    ∑ i : Fin q,
        hadEncode b (a (query i)) (hadQuery b r (row i)) =
      bitPairing b r (∑ i : Fin q, row i * a (query i)) := by
  simpa only [hadEncode] using
    (check_linear_condition b r row (fun i => a (query i)))

/-- If the selected field-linear equation fails on honest Hadamard blocks, the one-bit
emulation rejects for exactly half of the uniformly chosen pairings `r`. -/
theorem eventProb_binaryEmulation_sum_ne_zero [Fintype F]
    {A : Type*} {q : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F)
    (query : Fin q → A) (row : Fin q → F) (a : A → F)
    (hdefect : (∑ i : Fin q, row i * a (query i)) ≠ 0) :
    Probability.eventProb (fun r : F =>
      (∑ i : Fin q,
        hadEncode b (a (query i)) (hadQuery b r (row i))) ≠ 0) = 1 / 2 := by
  simpa only [binaryEmulation_sum_eq] using
    (eventProb_bitPairing_ne_zero b hdefect)

variable [Fintype F] [DecidableEq F] {h d' m n : ℕ}

/-- **The final binary concatenated code**: the §3.3 code (outer truncated
FS-code composed with the multilinear inner code `𝒞'`) further concatenated with the Hadamard
code, so that every `F`-entry becomes `n'' = 2^{k''}` bits. -/
def binaryEncode {d : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F) (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) (p : MvPolynomial (Fin m) F) :
    (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) → ZMod 2 :=
  fun x => hadEncode b (concatEncode hd R p x.1) x.2

/-- The codeword set obtained by concatenating every §3.3 codeword block with the
Hadamard code, as in §3.4. -/
def binaryCodewords {d : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m) :
    Set ((Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) → ZMod 2) :=
  Set.range fun a : {a // a ∈ concatCodewords hd R} =>
    fun x => hadEncode b (a.1 x.1) x.2

/-- The product-distance triangle for the §3.4 concatenation: pass through an arbitrary field
word `a`, then pay its distance to the §3.3 concatenated code. -/
theorem distanceToCode_binaryCodewords_le_avg_block_add_concat
    {d : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (w : (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) → ZMod 2)
    (a : Fin n × MlAssign F h d' → F) :
    PCP.RobustLTC.distanceToCode (binaryCodewords b hd R) w ≤
      Probability.avg (fun x : Fin n × MlAssign F h d' =>
        PCP.RobustLTC.relativeDistance (fun q => w (x, q)) (hadEncode b (a x))) +
      PCP.RobustLTC.distanceToCode (concatCodewords hd R) a := by
  classical
  obtain ⟨c, hc, hmin⟩ :=
    PCP.RobustLTC.Proximity.exists_closest_word
      (C := concatCodewords hd R) (r := a) (concatCodewords_nonempty hd R)
  have hbinary :
      (fun x : (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) =>
        hadEncode b (c x.1) x.2) ∈ binaryCodewords b hd R := by
    exact ⟨⟨c, hc⟩, rfl⟩
  have hhonest :
      Probability.avg (fun x : Fin n × MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (hadEncode b (a x)) (hadEncode b (c x))) ≤
        PCP.RobustLTC.relativeDistance a c := by
    calc
      Probability.avg (fun x : Fin n × MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (hadEncode b (a x)) (hadEncode b (c x))) ≤
          Probability.avg (fun x : Fin n × MlAssign F h d' =>
            if a x ≠ c x then (1 : ℝ) else 0) := by
        apply Probability.avg_le_avg
        intro x
        split
        · next hx =>
          exact PCP.RobustLTC.Proximity.relativeDistance_le_one_of_nonempty _ _
        · next hx =>
          have hac : a x = c x := not_ne_iff.mp hx
          rw [hac]
          simp [PCP.RobustLTC.relativeDistance]
      _ = PCP.RobustLTC.relativeDistance a c := by
        rw [← lemma32_eventProb_disagree_eq_relativeDistance a c]
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext x
        by_cases hx : a x = c x <;> simp [hx]
  calc
    PCP.RobustLTC.distanceToCode (binaryCodewords b hd R) w ≤
        PCP.RobustLTC.relativeDistance w
          (fun x => hadEncode b (c x.1) x.2) :=
      PCP.RobustLTC.distanceToCode_le hbinary
    _ = Probability.avg (fun x : Fin n × MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (fun q => w (x, q)) (hadEncode b (c x))) := by
      rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
    _ ≤ Probability.avg (fun x : Fin n × MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (fun q => w (x, q)) (hadEncode b (a x)) +
            PCP.RobustLTC.relativeDistance (hadEncode b (a x)) (hadEncode b (c x))) := by
      apply Probability.avg_le_avg
      intro x
      exact PCP.RobustLTC.relativeDistance_triangle _ _ _
    _ = Probability.avg (fun x : Fin n × MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (fun q => w (x, q)) (hadEncode b (a x))) +
        Probability.avg (fun x : Fin n × MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (hadEncode b (a x)) (hadEncode b (c x))) :=
      Probability.avg_add _ _
    _ ≤ Probability.avg (fun x : Fin n × MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (fun q => w (x, q)) (hadEncode b (a x))) +
        PCP.RobustLTC.relativeDistance a c := add_le_add le_rfl hhonest
    _ = Probability.avg (fun x : Fin n × MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (fun q => w (x, q)) (hadEncode b (a x))) +
        PCP.RobustLTC.distanceToCode (concatCodewords hd R) a := by rw [hmin]

set_option maxHeartbeats 800000 in
/-- **The §3.4 arbitrary-word distance split:** after BLR-correcting every Hadamard block, the
binary distance is bounded by average block-test rejection plus the corrected field word's
distance from the §3.3 concatenated code. -/
theorem exists_binaryCodeword_distance_le_avg_blrReject_add_concat
    {d : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (w : (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) → ZMod 2) :
    ∃ a : Fin n × MlAssign F h d' → F,
      PCP.RobustLTC.distanceToCode (binaryCodewords b hd R) w ≤
        Probability.avg (fun x : Fin n × MlAssign F h d' =>
          Probability.eventProb (hadamardBLRReject (fun q => w (x, q)))) +
        PCP.RobustLTC.distanceToCode (concatCodewords hd R) a := by
  obtain ⟨a, ha⟩ :=
    exists_hadEncode_blockCorrection_avg_le
      (F := F) (k'' := k'') (A := Fin n × MlAssign F h d') b w
  refine ⟨a,
    (distanceToCode_binaryCodewords_le_avg_block_add_concat
      (F := F) (k'' := k'') (h := h) (d' := d') (m := m) (n := n)
      b hd R w a).trans ?_⟩
  exact add_le_add ha le_rfl

/-- **The block length of the final code is `n n' n''`**, with
`n' = |F|^{d'h}` and `n'' = 2^{k''}`. -/
theorem card_binaryIndex (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' n k'' : ℕ) :
    Fintype.card ((Fin n × MlAssign F h d') × (Fin k'' → ZMod 2))
      = n * Fintype.card F ^ (d' * h) * 2 ^ k'' := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_mlAssign,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

omit [DecidableEq F] in
/-- `|F| = 2^{k''}`, i.e. GS's `n'' = 2^{k''} = |F|`. -/
theorem card_eq_two_pow (b : Module.Basis (Fin k'') (ZMod 2) F) :
    Fintype.card F = 2 ^ k'' := by
  rw [Module.card_fintype b, ZMod.card, Fintype.card_fin]

/-- For `α ≠ 0`, the paper's map from a uniform field pairing `r` to the queried Hadamard
coordinate is an equivalence. -/
def hadQueryEquiv (b : Module.Basis (Fin k'') (ZMod 2) F)
    {α : F} (hα : α ≠ 0) : F ≃ (Fin k'' → ZMod 2) :=
  Equiv.ofBijective (fun r : F => hadQuery b r α)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hadQuery_injective b hα, by
        rw [card_eq_two_pow b, Fintype.card_fun, ZMod.card, Fintype.card_fin]⟩)

omit [DecidableEq F] in
/-- **Quantitative Fact 2:** when `α ≠ 0`, the single Hadamard coordinate selected by uniform
`r : F` is itself uniform over the complete Hadamard block. -/
theorem eventProb_comp_hadQuery_eq
    (b : Module.Basis (Fin k'') (ZMod 2) F) {α : F} (hα : α ≠ 0)
    (E : (Fin k'' → ZMod 2) → Prop) :
    Probability.eventProb (fun r : F => E (hadQuery b r α)) = Probability.eventProb E := by
  exact Probability.eventProb_equiv (hadQueryEquiv b hα) _ _ fun _ => Iff.rfl

/-- The parity read from arbitrary Hadamard blocks for one field-linear row.  Slots
with zero coefficient contribute literal zero and therefore require no oracle query. -/
def observedBinaryRowSum {A : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (w : A × (Fin k'' → ZMod 2) → ZMod 2) (r : F)
    (query : Fin q → A) (row : Fin q → F) : ZMod 2 :=
  ∑ i : Fin q,
    if row i = 0 then 0 else w (query i, hadQuery b r (row i))

omit [Fintype F] in
/-- On honest Hadamard blocks, the observed row is the pairing of `r` with the field-linear
defect. -/
theorem observedBinaryRowSum_hadEncode_eq {A : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F) (r : F)
    (query : Fin q → A) (row : Fin q → F) (a : A → F) :
    observedBinaryRowSum b (fun x => hadEncode b (a x.1) x.2) r query row =
      bitPairing b r (∑ i : Fin q, row i * a (query i)) := by
  rw [← binaryEmulation_sum_eq b r query row a]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hrow : row i = 0
  · simp [hrow]
  · simp [hrow]

omit [Fintype F] in
/-- If an arbitrary-block observed parity differs from its corrected honest parity, at least one
nonzero row slot queried a disagreeing bit. -/
theorem observedBinaryRowSum_ne_honest_imp_exists {A : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (w : A × (Fin k'' → ZMod 2) → ZMod 2) (a : A → F)
    (r : F) (query : Fin q → A) (row : Fin q → F)
    (hne : observedBinaryRowSum b w r query row ≠
      observedBinaryRowSum b (fun x => hadEncode b (a x.1) x.2) r query row) :
    ∃ i : Fin q, row i ≠ 0 ∧
      w (query i, hadQuery b r (row i)) ≠
        hadEncode b (a (query i)) (hadQuery b r (row i)) := by
  classical
  by_contra hnone
  have hall : ∀ i : Fin q, row i ≠ 0 →
      w (query i, hadQuery b r (row i)) =
        hadEncode b (a (query i)) (hadQuery b r (row i)) := by
    intro i hi
    by_contra hbit
    exact hnone ⟨i, hi, hbit⟩
  apply hne
  unfold observedBinaryRowSum
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hrow : row i = 0
  · simp [hrow]
  · simp [hrow, hall i hrow]

/-- The probability that the arbitrary-block row differs from the corrected honest row is at
most the sum of the queried blocks' BLR rejection probabilities. -/
theorem eventProb_observedBinaryRowSum_ne_honest_le_sum_blrReject
    {A : Type*} {q : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F)
    (w : A × (Fin k'' → ZMod 2) → ZMod 2) (a : A → F)
    (query : Fin q → A) (row : Fin q → F)
    (ha : ∀ x : A,
      Probability.eventProb (fun u : Fin k'' → ZMod 2 => w (x, u) ≠ hadEncode b (a x) u) ≤
        Probability.eventProb (hadamardBLRReject (fun u => w (x, u)))) :
    Probability.eventProb (fun r : F =>
      observedBinaryRowSum b w r query row ≠
        observedBinaryRowSum b (fun x => hadEncode b (a x.1) x.2) r query row) ≤
      ∑ i : Fin q,
        Probability.eventProb (hadamardBLRReject (fun u => w (query i, u))) := by
  classical
  calc
    Probability.eventProb (fun r : F =>
        observedBinaryRowSum b w r query row ≠
          observedBinaryRowSum b (fun x => hadEncode b (a x.1) x.2) r query row) ≤
        Probability.eventProb (fun r : F => ∃ i : Fin q, row i ≠ 0 ∧
          w (query i, hadQuery b r (row i)) ≠
            hadEncode b (a (query i)) (hadQuery b r (row i))) := by
      apply Probability.eventProb_mono
      intro r hr
      exact observedBinaryRowSum_ne_honest_imp_exists b w a r query row hr
    _ ≤ ∑ i : Fin q, Probability.eventProb (fun r : F => row i ≠ 0 ∧
          w (query i, hadQuery b r (row i)) ≠
            hadEncode b (a (query i)) (hadQuery b r (row i))) :=
      Probability.eventProb_exists_le_sum _
    _ ≤ ∑ i : Fin q,
        Probability.eventProb (hadamardBLRReject (fun u => w (query i, u))) := by
      apply Finset.sum_le_sum
      intro i _hi
      by_cases hrow : row i = 0
      · simpa [hrow] using
          Probability.eventProb_nonneg (hadamardBLRReject (fun u => w (query i, u)))
      · calc
          Probability.eventProb (fun r : F => row i ≠ 0 ∧
              w (query i, hadQuery b r (row i)) ≠
                hadEncode b (a (query i)) (hadQuery b r (row i))) =
              Probability.eventProb (fun r : F =>
                w (query i, hadQuery b r (row i)) ≠
                  hadEncode b (a (query i)) (hadQuery b r (row i))) := by
            congr 1
            funext r
            simp [hrow]
          _ = Probability.eventProb (fun u : Fin k'' → ZMod 2 =>
                w (query i, u) ≠ hadEncode b (a (query i)) u) :=
            eventProb_comp_hadQuery_eq b hrow
              (fun u => w (query i, u) ≠ hadEncode b (a (query i)) u)
          _ ≤ Probability.eventProb (hadamardBLRReject (fun u => w (query i, u))) :=
            ha (query i)

/-- **The §3.4 arbitrary-block row soundness inequality:** a failed corrected field equation
forces total rejection mass at least `1/2` between the observed one-bit row check and the local
BLR tests of the queried blocks. -/
theorem half_le_eventProb_observedBinaryRowReject_add_sum_blrReject
    {A : Type*} {q : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F)
    (w : A × (Fin k'' → ZMod 2) → ZMod 2) (a : A → F)
    (query : Fin q → A) (row : Fin q → F)
    (ha : ∀ x : A,
      Probability.eventProb (fun u : Fin k'' → ZMod 2 => w (x, u) ≠ hadEncode b (a x) u) ≤
        Probability.eventProb (hadamardBLRReject (fun u => w (x, u))))
    (hdefect : (∑ i : Fin q, row i * a (query i)) ≠ 0) :
    (1 / 2 : ℝ) ≤
      Probability.eventProb (fun r : F => observedBinaryRowSum b w r query row ≠ 0) +
        ∑ i : Fin q,
          Probability.eventProb (hadamardBLRReject (fun u => w (query i, u))) := by
  let honest : F → ZMod 2 := fun r =>
    observedBinaryRowSum b (fun x => hadEncode b (a x.1) x.2) r query row
  let observed : F → ZMod 2 := fun r => observedBinaryRowSum b w r query row
  have hhalf : Probability.eventProb (fun r : F => honest r ≠ 0) = 1 / 2 := by
    simpa only [honest, observedBinaryRowSum_hadEncode_eq] using
      eventProb_bitPairing_ne_zero b hdefect
  have herror : Probability.eventProb (fun r : F => observed r ≠ honest r) ≤
      ∑ i : Fin q,
        Probability.eventProb (hadamardBLRReject (fun u => w (query i, u))) := by
    exact eventProb_observedBinaryRowSum_ne_honest_le_sum_blrReject
      b w a query row ha
  have hsubset : ∀ r : F, honest r ≠ 0 → observed r ≠ 0 ∨ observed r ≠ honest r := by
    intro r hr
    by_cases ho : observed r ≠ 0
    · exact Or.inl ho
    · right
      intro heq
      apply hr
      rw [← heq]
      exact not_ne_iff.mp ho
  calc
    (1 / 2 : ℝ) = Probability.eventProb (fun r : F => honest r ≠ 0) := hhalf.symm
    _ ≤ Probability.eventProb (fun r : F => observed r ≠ 0 ∨ observed r ≠ honest r) :=
      Probability.eventProb_mono hsubset
    _ ≤ Probability.eventProb (fun r : F => observed r ≠ 0) +
        Probability.eventProb (fun r : F => observed r ≠ honest r) :=
      Probability.eventProb_or_le _ _
    _ ≤ Probability.eventProb (fun r : F => observed r ≠ 0) +
        ∑ i : Fin q,
          Probability.eventProb (hadamardBLRReject (fun u => w (query i, u))) :=
      add_le_add le_rfl herror

/-- Average the fixed-row §3.4 soundness inequality over the field tester's random
string, retaining the observed-row and query-local BLR terms separately. -/
theorem half_mul_eventProb_fieldRowReject_le_avg_observed_add_avg_blr
    {A Rand : Type*} [Fintype Rand] {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (w : A × (Fin k'' → ZMod 2) → ZMod 2) (a : A → F)
    (query : Rand → Fin q → A) (row : Rand → Fin q → F)
    (ha : ∀ x : A,
      Probability.eventProb (fun u : Fin k'' → ZMod 2 => w (x, u) ≠ hadEncode b (a x) u) ≤
        Probability.eventProb (hadamardBLRReject (fun u => w (x, u)))) :
    (1 / 2 : ℝ) * Probability.eventProb (fun x : Rand =>
        (∑ i : Fin q, row x i * a (query x i)) ≠ 0) ≤
      Probability.avg (fun x : Rand =>
        Probability.eventProb (fun r : F => observedBinaryRowSum b w r (query x) (row x) ≠ 0)) +
      Probability.avg (fun x : Rand =>
        ∑ i : Fin q,
          Probability.eventProb (hadamardBLRReject (fun u => w (query x i, u))) ) := by
  let defect : Rand → Prop := fun x => (∑ i : Fin q, row x i * a (query x i)) ≠ 0
  let observedReject : Rand → ℝ := fun x =>
    Probability.eventProb (fun r : F => observedBinaryRowSum b w r (query x) (row x) ≠ 0)
  let queriedBLR : Rand → ℝ := fun x =>
    ∑ i : Fin q, Probability.eventProb (hadamardBLRReject (fun u => w (query x i, u)))
  have hpoint : ∀ x : Rand,
      (if defect x then (1 / 2 : ℝ) else 0) ≤ observedReject x + queriedBLR x := by
    intro x
    by_cases hx : defect x
    · rw [ite_eq_left hx]
      dsimp only [observedReject, queriedBLR]
      exact half_le_eventProb_observedBinaryRowReject_add_sum_blrReject
        b w a (query x) (row x) ha hx
    · rw [ite_eq_right hx]
      dsimp only [observedReject, queriedBLR]
      exact add_nonneg
        (Probability.eventProb_nonneg _)
        (Finset.sum_nonneg fun _ _ => Probability.eventProb_nonneg _)
  have havg := Probability.avg_le_avg hpoint
  have hleft : Probability.avg (fun x : Rand => if defect x then (1 / 2 : ℝ) else 0) =
      (1 / 2 : ℝ) * Probability.eventProb defect := by
    unfold Probability.eventProb
    rw [← Probability.avg_mul_left]
    apply congrArg Probability.avg
    funext x
    by_cases hx : defect x <;> simp [hx]
  rw [hleft, Probability.avg_add] at havg
  exact havg

/-- **The aggregate §3.4 binary soundness bound:** for a homogeneous field tester, blockwise BLR
correction and the one-bit row emulation give rejection mass at least a fixed positive multiple
of the binary distance, up to the additive loss `cConcat * γ / 2` of the field tester. -/
theorem binaryAggregateSoundness_of_concatTester
    {d q : ℕ} {Rand : Type*} [Fintype Rand]
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    {c cConcat γ : ℝ} (hc : 0 ≤ c) (hcConcat : 0 ≤ cConcat)
    (T : CodewordTester F (concatCodewordsFin hd R) q Rand
      (fun ε => cConcat * (c * ε - γ)))
    (row : Rand → Fin q → F)
    (hrow : ∀ x a, T.accept x a ↔ ∑ i, row x i * a i = 0)
    (w : (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) → ZMod 2) :
    min 1 (cConcat * c / 2) *
          PCP.RobustLTC.distanceToCode (binaryCodewords b hd R) w -
        cConcat * γ / 2 ≤
      Probability.avg (fun x : Fin n × MlAssign F h d' =>
        Probability.eventProb (hadamardBLRReject (fun u => w (x, u)))) +
      Probability.avg (fun x : Rand =>
        Probability.eventProb (fun r : F =>
          observedBinaryRowSum b w r
            (fun i => (concatIndex F n h d').symm (T.query x i)) (row x) ≠ 0)) +
      Probability.avg (fun x : Rand =>
        ∑ i : Fin q, Probability.eventProb
          (hadamardBLRReject (fun u =>
            w ((concatIndex F n h d').symm (T.query x i), u)))) := by
  classical
  choose a ha using fun x : Fin n × MlAssign F h d' =>
    exists_hadEncode_disagreement_le_blrReject b (fun u => w (x, u))
  let query : Rand → Fin q → Fin n × MlAssign F h d' := fun x i =>
    (concatIndex F n h d').symm (T.query x i)
  let δ := PCP.RobustLTC.distanceToCode (concatCodewords hd R) a
  let B := Probability.avg (fun x : Fin n × MlAssign F h d' =>
    Probability.eventProb (hadamardBLRReject (fun u => w (x, u))))
  let O := Probability.avg (fun x : Rand =>
    Probability.eventProb (fun r : F => observedBinaryRowSum b w r (query x) (row x) ≠ 0))
  let Q := Probability.avg (fun x : Rand =>
    ∑ i : Fin q,
      Probability.eventProb (hadamardBLRReject (fun u => w (query x i, u))))
  have hblock :
      Probability.avg (fun x : Fin n × MlAssign F h d' =>
        PCP.RobustLTC.relativeDistance (fun u => w (x, u)) (hadEncode b (a x))) ≤ B := by
    dsimp only [B]
    apply Probability.avg_le_avg
    intro x
    rw [← lemma32_eventProb_disagree_eq_relativeDistance
      (fun u => w (x, u)) (hadEncode b (a x))]
    exact ha x
  have hdistance :
      PCP.RobustLTC.distanceToCode (binaryCodewords b hd R) w ≤ B + δ := by
    exact (distanceToCode_binaryCodewords_le_avg_block_add_concat b hd R w a).trans
      (add_le_add hblock le_rfl)
  have htester : cConcat * (c * δ - γ) ≤
      Probability.eventProb (fun x : Rand =>
        (∑ i : Fin q, row x i * a (query x i)) ≠ 0) := by
    have hδle : δ ≤ PCP.RobustLTC.distanceToCode (concatCodewordsFin hd R)
        (fun i => a ((concatIndex F n h d').symm i)) := by
      rw [distanceToCode_concatCodewordsFin_eq]
      have heq : (fun x =>
          a ((concatIndex F n h d').symm ((concatIndex F n h d') x))) = a := by
        funext x
        rw [Equiv.symm_apply_apply]
      rw [heq]
    have hs := T.soundness
      (fun i => a ((concatIndex F n h d').symm i)) δ hδle
    refine hs.trans_eq ?_
    apply congrArg Probability.eventProb
    funext x
    apply propext
    simpa only [query, ne_eq] using
      not_congr (hrow x (fun i =>
        a ((concatIndex F n h d').symm (T.query x i))))
  have hrowPaid : cConcat * c / 2 * δ - cConcat * γ / 2 ≤ O + Q := by
    have hscaled :
        (1 / 2 : ℝ) * (cConcat * (c * δ - γ)) ≤
          (1 / 2 : ℝ) * Probability.eventProb (fun x : Rand =>
            (∑ i : Fin q, row x i * a (query x i)) ≠ 0) :=
      mul_le_mul_of_nonneg_left htester (by norm_num)
    have havg := half_mul_eventProb_fieldRowReject_le_avg_observed_add_avg_blr
      b w a query row ha
    dsimp only [O, Q]
    calc
      cConcat * c / 2 * δ - cConcat * γ / 2 =
          (1 / 2 : ℝ) * (cConcat * (c * δ - γ)) := by ring
      _ ≤ (1 / 2 : ℝ) * Probability.eventProb (fun x : Rand =>
            (∑ i : Fin q, row x i * a (query x i)) ≠ 0) := hscaled
      _ ≤ Probability.avg (fun x : Rand =>
            Probability.eventProb (fun r : F =>
              observedBinaryRowSum b w r (query x) (row x) ≠ 0)) +
          Probability.avg (fun x : Rand =>
            ∑ i : Fin q,
              Probability.eventProb (hadamardBLRReject (fun u => w (query x i, u)))) := havg
  let κ := min 1 (cConcat * c / 2)
  have hκnonneg : 0 ≤ κ := by
    dsimp only [κ]
    exact le_min (by norm_num) (div_nonneg (mul_nonneg hcConcat hc) (by norm_num))
  have hκone : κ ≤ 1 := by
    dsimp only [κ]
    exact min_le_left _ _
  have hκscale : κ ≤ cConcat * c / 2 := by
    dsimp only [κ]
    exact min_le_right _ _
  have hBnonneg : 0 ≤ B := by
    dsimp only [B]
    unfold Probability.avg
    exact div_nonneg
      (Finset.sum_nonneg fun x _ => Probability.eventProb_nonneg _)
      (Nat.cast_nonneg _)
  have hδnonneg : 0 ≤ δ := PCP.RobustLTC.distanceToCode_nonneg _ _
  have hκdistance :
      κ * PCP.RobustLTC.distanceToCode (binaryCodewords b hd R) w ≤ κ * B + κ * δ := by
    calc
      κ * PCP.RobustLTC.distanceToCode (binaryCodewords b hd R) w ≤ κ * (B + δ) :=
        mul_le_mul_of_nonneg_left hdistance hκnonneg
      _ = κ * B + κ * δ := by ring
  have hκB : κ * B ≤ B := by
    nlinarith
  have hκδ : κ * δ ≤ cConcat * c / 2 * δ :=
    mul_le_mul_of_nonneg_right hκscale hδnonneg
  dsimp only [κ] at hκdistance hκB hκδ ⊢
  dsimp only [B, O, Q, query, δ] at hκdistance hκB hκδ hrowPaid ⊢
  linarith

/-- The coordinate equivalence between the product index set of the binary code and `Fin` of its
cardinality, as required by `CodewordTester`. -/
def binaryIndexEquiv (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n h d' k'' : ℕ) :
    (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) ≃
      Fin (Fintype.card ((Fin n × MlAssign F h d') × (Fin k'' → ZMod 2))) :=
  Fintype.equivFin _

/-- The final binary codeword set in the `Fin` coordinates required by `CodewordTester`. -/
def binaryCodewordsFin {d : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m) :
    Set (Fin (Fintype.card
      ((Fin n × MlAssign F h d') × (Fin k'' → ZMod 2))) → ZMod 2) :=
  {w | PCP.RobustLTC.MProduct.reindexWord
    (binaryIndexEquiv F n h d' k'').symm w ∈ binaryCodewords b hd R}

/-- Binary distance is unchanged by the product-to-`Fin` coordinate presentation. -/
theorem distanceToCode_binaryCodewordsFin_eq
    {d : ℕ} (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (w : Fin (Fintype.card
      ((Fin n × MlAssign F h d') × (Fin k'' → ZMod 2))) → ZMod 2) :
    PCP.RobustLTC.distanceToCode (binaryCodewordsFin b hd R) w =
      PCP.RobustLTC.distanceToCode (binaryCodewords b hd R)
        (fun x => w (binaryIndexEquiv F n h d' k'' x)) := by
  have hnonempty : (binaryCodewords b hd R).Nonempty := by
    obtain ⟨a, ha⟩ := concatCodewords_nonempty hd R
    exact ⟨fun x => hadEncode b (a x.1) x.2, ⟨⟨a, ha⟩, rfl⟩⟩
  exact PCP.RobustLTC.MProduct.distanceToCode_reindex_eq
    (binaryIndexEquiv F n h d' k'').symm (binaryCodewords b hd R)
      hnonempty w

/-- Randomness for the §3.4 mixed tester: a choice among `q + 2` sub-tests (`none`: BLR on a
random block; `some none`: the observed field row; `some (some i)`: BLR on the block queried at
slot `i`), together with all coins, sampled independently. Each sub-test ignores the coins it
does not use. -/
abbrev BinaryMixedRand (F : Type*) (n h d' k'' q : ℕ) (Rand : Type*) :=
  Option (Option (Fin q)) ×
    ((Fin n × MlAssign F h d') ×
      (((Fin k'' → ZMod 2) × (Fin k'' → ZMod 2)) × (Rand × F)))

/-- Rejection event of the §3.4 mixed tester: BLR on a random block, the observed field row, or
BLR on the block queried at one field-row slot. -/
def binaryMixedReject {Rand : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (w : (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) → ZMod 2)
    (query : Rand → Fin q → Fin n × MlAssign F h d')
    (row : Rand → Fin q → F)
    (z : BinaryMixedRand F n h d' k'' q Rand) : Prop :=
  match z.1 with
  | none => hadamardBLRReject (fun u => w (z.2.1, u)) z.2.2.1
  | some none => observedBinaryRowSum b w z.2.2.2.2
      (query z.2.2.2.1) (row z.2.2.2.1) ≠ 0
  | some (some i) =>
      hadamardBLRReject (fun u => w (query z.2.2.2.1 i, u)) z.2.2.1

/-- The rejection probability of the §3.4 mixed tester is the sum of the block BLR, observed-row
and query-local BLR rejection masses, divided by `q + 2`. -/
theorem eventProb_binaryMixedReject_eq
    {Rand : Type*} [Fintype Rand] [Nonempty Rand] {q : ℕ} [Nonempty (Fin n)]
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (w : (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) → ZMod 2)
    (query : Rand → Fin q → Fin n × MlAssign F h d')
    (row : Rand → Fin q → F) :
    Probability.eventProb (binaryMixedReject b w query row) =
      (Probability.avg (fun x : Fin n × MlAssign F h d' =>
          Probability.eventProb (hadamardBLRReject (fun u => w (x, u)))) +
        Probability.avg (fun x : Rand =>
          Probability.eventProb (fun r : F =>
            observedBinaryRowSum b w r (query x) (row x) ≠ 0)) +
        Probability.avg (fun x : Rand =>
          ∑ i : Fin q,
            Probability.eventProb (hadamardBLRReject (fun u => w (query x i, u))))) /
        (q + 2 : ℕ) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right]
  have hnone : Probability.eventProb (fun z :
      (Fin n × MlAssign F h d') ×
        (((Fin k'' → ZMod 2) × (Fin k'' → ZMod 2)) × (Rand × F)) =>
      binaryMixedReject b w query row (none, z)) =
      Probability.avg (fun x : Fin n × MlAssign F h d' =>
        Probability.eventProb (hadamardBLRReject (fun u => w (x, u)))) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    apply congrArg Probability.avg
    funext x
    rw [Probability.eventProb_prod_eq_avg_right]
    apply congrArg Probability.avg
    funext uv
    change Probability.eventProb (fun _ : Rand × F =>
      hadamardBLRReject (fun u => w (x, u)) uv) =
        (if hadamardBLRReject (fun u => w (x, u)) uv then (1 : ℝ) else 0)
    rw [Probability.eventProb_const]
    rfl
  have hrow : Probability.eventProb (fun z :
      (Fin n × MlAssign F h d') ×
        (((Fin k'' → ZMod 2) × (Fin k'' → ZMod 2)) × (Rand × F)) =>
      binaryMixedReject b w query row (some none, z)) =
      Probability.avg (fun x : Rand =>
        Probability.eventProb (fun r : F =>
          observedBinaryRowSum b w r (query x) (row x) ≠ 0)) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    let restE :
        ((Fin k'' → ZMod 2) × (Fin k'' → ZMod 2)) × (Rand × F) → Prop :=
      fun z => observedBinaryRowSum b w z.2.2 (query z.2.1) (row z.2.1) ≠ 0
    have heq : (fun x : Fin n × MlAssign F h d' =>
        Probability.eventProb (fun z :
          ((Fin k'' → ZMod 2) × (Fin k'' → ZMod 2)) × (Rand × F) =>
            binaryMixedReject b w query row (some none, (x, z)))) =
        fun _ : Fin n × MlAssign F h d' => Probability.eventProb restE := by
      funext x
      rfl
    calc
      _ = Probability.avg (fun _ : Fin n × MlAssign F h d' => Probability.eventProb restE) :=
        congrArg Probability.avg heq
      _ = Probability.eventProb restE := Probability.avg_const _
      _ = Probability.avg (fun _ : (Fin k'' → ZMod 2) × (Fin k'' → ZMod 2) =>
          Probability.eventProb (fun xr : Rand × F =>
            observedBinaryRowSum b w xr.2 (query xr.1) (row xr.1) ≠ 0)) :=
        Probability.eventProb_prod_eq_avg_right _
      _ = Probability.eventProb (fun xr : Rand × F =>
          observedBinaryRowSum b w xr.2 (query xr.1) (row xr.1) ≠ 0) :=
        Probability.avg_const _
      _ = Probability.avg (fun x : Rand =>
          Probability.eventProb (fun r : F =>
            observedBinaryRowSum b w r (query x) (row x) ≠ 0)) :=
        Probability.eventProb_prod_eq_avg_right _
  have hslot (i : Fin q) : Probability.eventProb (fun z :
      (Fin n × MlAssign F h d') ×
        (((Fin k'' → ZMod 2) × (Fin k'' → ZMod 2)) × (Rand × F)) =>
      binaryMixedReject b w query row (some (some i), z)) =
      Probability.avg (fun x : Rand =>
        Probability.eventProb (hadamardBLRReject (fun u => w (query x i, u)))) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    let restE :
        ((Fin k'' → ZMod 2) × (Fin k'' → ZMod 2)) × (Rand × F) → Prop :=
      fun z => hadamardBLRReject (fun u => w (query z.2.1 i, u)) z.1
    have heq : (fun x : Fin n × MlAssign F h d' =>
        Probability.eventProb (fun z :
          ((Fin k'' → ZMod 2) × (Fin k'' → ZMod 2)) × (Rand × F) =>
            binaryMixedReject b w query row (some (some i), (x, z)))) =
        fun _ : Fin n × MlAssign F h d' => Probability.eventProb restE := by
      funext x
      rfl
    calc
      _ = Probability.avg (fun _ : Fin n × MlAssign F h d' => Probability.eventProb restE) :=
        congrArg Probability.avg heq
      _ = Probability.eventProb restE := Probability.avg_const _
      _ = Probability.avg (fun xr : Rand × F =>
          Probability.eventProb (hadamardBLRReject (fun u => w (query xr.1 i, u)))) :=
        Probability.eventProb_prod_eq_avg_left _
      _ = Probability.avg (fun x : Rand =>
          Probability.eventProb (hadamardBLRReject (fun u => w (query x i, u)))) := by
        simpa only using
          (Probability.avg_product_right_const (α := Rand) (β := F)
            (fun x : Rand =>
              Probability.eventProb (hadamardBLRReject (fun u => w (query x i, u)))))
  rw [show (fun branch : Option (Option (Fin q)) =>
      Probability.eventProb (fun z :
        (Fin n × MlAssign F h d') ×
          (((Fin k'' → ZMod 2) × (Fin k'' → ZMod 2)) × (Rand × F)) =>
        binaryMixedReject b w query row (branch, z))) =
      fun branch =>
        match branch with
        | none => Probability.avg (fun x : Fin n × MlAssign F h d' =>
            Probability.eventProb (hadamardBLRReject (fun u => w (x, u))))
        | some none => Probability.avg (fun x : Rand =>
            Probability.eventProb (fun r : F =>
              observedBinaryRowSum b w r (query x) (row x) ≠ 0))
        | some (some i) => Probability.avg (fun x : Rand =>
            Probability.eventProb (hadamardBLRReject (fun u => w (query x i, u)))) by
    funext branch
    cases branch with
    | none => exact hnone
    | some branch =>
      cases branch with
      | none => exact hrow
      | some i => exact hslot i]
  rw [Probability.avg_sum_comm]
  unfold Probability.avg
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- The three queried coordinates of a BLR check. -/
def binaryBLRCoordinate
    (uv : (Fin k'' → ZMod 2) × (Fin k'' → ZMod 2))
    (j : Fin 3) : Fin k'' → ZMod 2 :=
  if j = 0 then uv.1 else if j = 1 then uv.2 else uv.1 + uv.2

/-- The `q + 3` binary queries of the selected §3.4 sub-test. The first `q` slots serve the
observed row and the last three either BLR sub-test. -/
def binaryMixedQuery {Rand : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (query : Rand → Fin q → Fin n × MlAssign F h d')
    (row : Rand → Fin q → F)
    (z : BinaryMixedRand F n h d' k'' q Rand) (j : Fin (q + 3)) :
    Fin (Fintype.card
      ((Fin n × MlAssign F h d') × (Fin k'' → ZMod 2))) :=
  binaryIndexEquiv F n h d' k'' <|
    match finSumFinEquiv.symm j with
    | Sum.inl i =>
        match z.1 with
        | some none =>
            (query z.2.2.2.1 i, hadQuery b z.2.2.2.2 (row z.2.2.2.1 i))
        | _ => (z.2.1, z.2.2.1.1)
    | Sum.inr t =>
        let block := match z.1 with
          | some (some i) => query z.2.2.2.1 i
          | _ => z.2.1
        (block, binaryBLRCoordinate z.2.2.1 t)

/-- Acceptance predicate on the `q+3`-bit local view of the finite mixed tester. -/
def binaryMixedAccept {Rand : Type*} {q : ℕ}
    (row : Rand → Fin q → F)
    (z : BinaryMixedRand F n h d' k'' q Rand)
    (a : Fin (q + 3) → ZMod 2) : Prop :=
  match z.1 with
  | some none =>
      ∑ i : Fin q,
        (if row z.2.2.2.1 i = 0 then 0
        else a (finSumFinEquiv (Sum.inl i))) = 0
  | _ =>
      a (finSumFinEquiv (Sum.inr 0)) + a (finSumFinEquiv (Sum.inr 1)) =
        a (finSumFinEquiv (Sum.inr 2))

/-- The row segment of the mixed local view reads exactly the observed Hadamard coordinate. -/
theorem binaryMixedQuery_row {Rand : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (query : Rand → Fin q → Fin n × MlAssign F h d')
    (row : Rand → Fin q → F)
    (z : BinaryMixedRand F n h d' k'' q Rand) (hz : z.1 = some none)
    (i : Fin q) :
    (binaryIndexEquiv F n h d' k'').symm
        (binaryMixedQuery b query row z (finSumFinEquiv (Sum.inl i))) =
      (query z.2.2.2.1 i, hadQuery b z.2.2.2.2 (row z.2.2.2.1 i)) := by
  unfold binaryMixedQuery
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hz]

/-- The BLR segment on the global sub-test reads `u`, `v`, and `u+v` from the sampled block. -/
theorem binaryMixedQuery_globalBLR {Rand : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (query : Rand → Fin q → Fin n × MlAssign F h d')
    (row : Rand → Fin q → F)
    (z : BinaryMixedRand F n h d' k'' q Rand) (hz : z.1 = none)
    (t : Fin 3) :
    (binaryIndexEquiv F n h d' k'').symm
        (binaryMixedQuery b query row z (finSumFinEquiv (Sum.inr t))) =
      (z.2.1, binaryBLRCoordinate z.2.2.1 t) := by
  unfold binaryMixedQuery
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hz]

/-- The BLR segment on a query-local sub-test reads `u`, `v`, and `u+v` from that row block. -/
theorem binaryMixedQuery_localBLR {Rand : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (query : Rand → Fin q → Fin n × MlAssign F h d')
    (row : Rand → Fin q → F)
    (z : BinaryMixedRand F n h d' k'' q Rand) {i : Fin q}
    (hz : z.1 = some (some i)) (t : Fin 3) :
    (binaryIndexEquiv F n h d' k'').symm
        (binaryMixedQuery b query row z (finSumFinEquiv (Sum.inr t))) =
      (query z.2.2.2.1 i, binaryBLRCoordinate z.2.2.1 t) := by
  unfold binaryMixedQuery
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hz]

/-- The mixed tester's local-view rejection is exactly the three-family rejection event. -/
theorem not_binaryMixedAccept_localView_iff
    {Rand : Type*} {q : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (w : (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) → ZMod 2)
    (query : Rand → Fin q → Fin n × MlAssign F h d')
    (row : Rand → Fin q → F)
    (z : BinaryMixedRand F n h d' k'' q Rand) :
    ¬ binaryMixedAccept row z (fun j =>
        w ((binaryIndexEquiv F n h d' k'').symm
          (binaryMixedQuery b query row z j))) ↔
      binaryMixedReject b w query row z := by
  classical
  cases hz : z.1 with
  | none =>
      simp only [binaryMixedAccept, hz, binaryMixedReject]
      simp_rw [binaryMixedQuery_globalBLR b query row z hz]
      simp [binaryBLRCoordinate, hadamardBLRReject]
  | some branch =>
      cases hb : branch with
      | none =>
          have hzrow : z.1 = some none := hz.trans (congrArg some hb)
          simp only [binaryMixedAccept, hz, hb, binaryMixedReject, observedBinaryRowSum]
          simp_rw [binaryMixedQuery_row b query row z hzrow]
      | some i =>
          have hzlocal : z.1 = some (some i) := hz.trans (congrArg some hb)
          simp only [binaryMixedAccept, hz, hb, binaryMixedReject]
          simp_rw [binaryMixedQuery_localBLR b query row z hzlocal]
          simp [binaryBLRCoordinate, hadamardBLRReject]

/-- The finite `q+3`-query binary tester obtained from a homogeneous tester for the §3.3
concatenated field code. -/
def binaryCodewordTesterOfConcat
    {d q : ℕ} {Rand : Type*} [Fintype Rand] [Nonempty Rand] [Nonempty (Fin n)]
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    {c cConcat γ : ℝ} (hc : 0 ≤ c) (hcConcat : 0 ≤ cConcat)
    (T : CodewordTester F (concatCodewordsFin hd R) q Rand
      (fun ε => cConcat * (c * ε - γ)))
    (row : Rand → Fin q → F)
    (hrow : ∀ x a, T.accept x a ↔ ∑ i, row x i * a i = 0) :
    CodewordTester (ZMod 2) (binaryCodewordsFin b hd R) (q + 3)
      (BinaryMixedRand F n h d' k'' q Rand)
      (fun ε =>
        (min 1 (cConcat * c / 2) * ε - cConcat * γ / 2) / (q + 2 : ℕ)) where
  query := binaryMixedQuery b
    (fun x i => (concatIndex F n h d').symm (T.query x i)) row
  accept := binaryMixedAccept row
  completeness := by
    intro w hw z
    let wp : (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) → ZMod 2 :=
      fun x => w (binaryIndexEquiv F n h d' k'' x)
    change wp ∈ binaryCodewords b hd R at hw
    rcases hw with ⟨a, ha⟩
    by_contra hre
    have hmixed := (not_binaryMixedAccept_localView_iff b wp
      (fun x i => (concatIndex F n h d').symm (T.query x i)) row z).mp (by
        simpa only [wp, Equiv.apply_symm_apply] using hre)
    cases hz : z.1 with
    | none =>
        rw [← ha] at hmixed
        simp [binaryMixedReject, hz, hadamardBLRReject, hadEncode,
          Codes.Hadamard.hadamard] at hmixed
        apply hmixed
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
    | some branch =>
        cases hb : branch with
        | none =>
            have haFin : (fun i => a.1 ((concatIndex F n h d').symm i)) ∈
                concatCodewordsFin hd R := by
              change (fun x => a.1 ((concatIndex F n h d').symm
                ((concatIndex F n h d') x))) ∈ concatCodewords hd R
              simpa only [Equiv.symm_apply_apply] using a.2
            have haccept := T.completeness _ haFin z.2.2.2.1
            have hfield := (hrow z.2.2.2.1
              (fun i => a.1 ((concatIndex F n h d').symm (T.query z.2.2.2.1 i)))).mp
                haccept
            rw [← ha] at hmixed
            simp only [binaryMixedReject, hz, hb] at hmixed
            rw [observedBinaryRowSum_hadEncode_eq, hfield] at hmixed
            simp [bitPairing, bits] at hmixed
        | some i =>
            rw [← ha] at hmixed
            simp [binaryMixedReject, hz, hb, hadamardBLRReject, hadEncode,
              Codes.Hadamard.hadamard] at hmixed
            apply hmixed
            simp_rw [add_mul]
            rw [Finset.sum_add_distrib]
  soundness := by
    intro w ε hε
    let wp : (Fin n × MlAssign F h d') × (Fin k'' → ZMod 2) → ZMod 2 :=
      fun x => w (binaryIndexEquiv F n h d' k'' x)
    let fieldQuery : Rand → Fin q → Fin n × MlAssign F h d' := fun x i =>
      (concatIndex F n h d').symm (T.query x i)
    have hdistance : ε ≤ PCP.RobustLTC.distanceToCode (binaryCodewords b hd R) wp := by
      rw [← distanceToCode_binaryCodewordsFin_eq b hd R]
      exact hε
    have haggregate := binaryAggregateSoundness_of_concatTester
      b hd R hc hcConcat T row hrow wp
    have hκnonneg : 0 ≤ min 1 (cConcat * c / 2) := by
      exact le_min (by norm_num)
        (div_nonneg (mul_nonneg hcConcat hc) (by norm_num))
    have hpaid :
        min 1 (cConcat * c / 2) * ε - cConcat * γ / 2 ≤
          Probability.avg (fun x : Fin n × MlAssign F h d' =>
            Probability.eventProb (hadamardBLRReject (fun u => wp (x, u)))) +
          Probability.avg (fun x : Rand =>
            Probability.eventProb (fun r : F =>
              observedBinaryRowSum b wp r (fieldQuery x) (row x) ≠ 0)) +
          Probability.avg (fun x : Rand =>
            ∑ i : Fin q,
              Probability.eventProb (hadamardBLRReject (fun u => wp (fieldQuery x i, u)))) := by
      apply (sub_le_sub_right
        (mul_le_mul_of_nonneg_left hdistance hκnonneg) (cConcat * γ / 2)).trans
      simpa only [fieldQuery] using haggregate
    have hreject : Probability.eventProb (fun z : BinaryMixedRand F n h d' k'' q Rand =>
        ¬ binaryMixedAccept row z (fun j =>
          w (binaryMixedQuery b fieldQuery row z j))) =
        Probability.eventProb (binaryMixedReject b wp fieldQuery row) := by
      apply congrArg Probability.eventProb
      funext z
      apply propext
      simpa only [wp, Equiv.apply_symm_apply] using
        (not_binaryMixedAccept_localView_iff b wp fieldQuery row z)
    rw [hreject, eventProb_binaryMixedReject_eq]
    exact div_le_div_of_nonneg_right hpaid (by positivity)

/-- The §3.4 binary tester built from a rejects-far tester for the outer truncated FS code: a
`(q + 3)`-query `CodewordTester` over `ZMod 2` for `binaryCodewordsFin`, where
`q = 2 (d' + 1) + innerQueryCount d'`, with an explicit distance coefficient that is positive
whenever the outer coefficient `c` is. -/
theorem exists_binaryCodewordTester_additive
    (F : Type*) [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F]
    (k'' h d' : ℕ) (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd' : 0 < d') (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F)
    {d m n : ℕ} [Nonempty (Fin n)] (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) {ρ : ℝ} (hρ : ρ < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ)
    {c γ : ℝ} (hc : 0 < c)
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c γ) :
    ∃ s : Finset F, s.card = d' + 1 ∧ 0 ∉ s ∧
      ∃ (InnerRand : Type) (_ : Fintype InnerRand) (cConcat : ℝ),
        0 < cConcat ∧
        0 < min 1 (cConcat * c / 2) /
          ((2 * s.card + innerQueryCount d') + 2 : ℕ) ∧
        Nonempty (CodewordTester (ZMod 2) (binaryCodewordsFin b hd R)
          ((2 * s.card + innerQueryCount d') + 3)
          (BinaryMixedRand F n h d' k''
            (2 * s.card + innerQueryCount d')
            (ConcatTesterRand R h d' InnerRand))
          (fun ε =>
            (min 1 (cConcat * c / 2) * ε - cConcat * γ / 2) /
              ((2 * s.card + innerQueryCount d') + 2 : ℕ))) := by
  classical
  obtain ⟨s, hsCard, hs0, InnerRand, instInnerRand, cConcat, hcConcat,
      T, row, hrow⟩ :=
    exists_concatCodewordTester_additive_linear_paperQueries
      F h d' hd' hfield hd R hρ huncovered hc.le hR
  letI : Fintype InnerRand := instInnerRand
  have hcoveredLower := coveredPoint_card_lower_of_uncoveredMass_le R huncovered
  have hcoveredReal : (0 : ℝ) < Fintype.card (CoveredPoint R) := by
    have hambient : (0 : ℝ) < Fintype.card (Fin m → F) := by
      exact_mod_cast Fintype.card_pos
    exact (mul_pos (sub_pos.mpr hρ) hambient).trans_le hcoveredLower
  have hcoveredNat : 0 < Fintype.card (CoveredPoint R) := by
    exact_mod_cast hcoveredReal
  letI : Nonempty (CoveredPoint R) := Fintype.card_pos_iff.mp hcoveredNat
  letI (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  letI : Nonempty (CoveredPointChoice R) := inferInstance
  letI : Nonempty (PointFirstTruncRand R) := inferInstance
  letI : Nonempty (MlAssign F h d') := ⟨0⟩
  letI : Nonempty (SelfCorrectedOuterRand R h d') := inferInstance
  letI : Nonempty (ConcatTesterRand R h d' InnerRand) := inferInstance
  have hcoefficient : 0 < min 1 (cConcat * c / 2) /
      ((2 * s.card + innerQueryCount d') + 2 : ℕ) := by
    apply div_pos
    · exact lt_min (by norm_num) (div_pos (mul_pos hcConcat hc) (by norm_num))
    · positivity
  refine ⟨s, hsCard, hs0, InnerRand, inferInstance, cConcat, hcConcat,
    hcoefficient, ?_⟩
  exact ⟨binaryCodewordTesterOfConcat b hd R hc.le hcConcat.le T row hrow⟩

/-- The §3.4 output length after identifying the Hadamard block with one copy of `F`.
This is the field-power form of `card_binaryIndex`, with the `2^{k''}` Hadamard factor folded
into `|F|`; it is used in `binaryIndex_outer_rate_bound`. -/
theorem card_binaryIndex_eq_field_power
    (b : Module.Basis (Fin k'') (ZMod 2) F) :
    Fintype.card ((Fin n × MlAssign F h d') × (Fin k'' → ZMod 2)) =
      n * Fintype.card F ^ (d' * h + 1) := by
  rw [card_binaryIndex, card_eq_two_pow b, pow_succ]
  ring

/-- The §3.4 output-length bound under an outer parameter bound. If the outer sampled line family
has length at most `C · K^(e/(e-1))` and the characteristic-two field has size at most `2m^e`,
then the binary output index has length at most `C · K^(e/(e-1)) · (2m^e)^(2eh+1)`, for the
paper's `d' = 2e` inner code. Both bounds are hypotheses; the theorem is a cardinality
computation. -/
theorem binaryIndex_outer_rate_bound
    (e : ℕ) (C : ℝ) (hC : 0 ≤ C) (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hn :
      (n : ℝ) ≤ C * (messageLength m (m ^ e - 1) : ℝ) ^
        ((e : ℝ) / ((e : ℝ) - 1)))
    (hF : (Fintype.card F : ℝ) ≤ 2 * (m : ℝ) ^ e) :
    (Fintype.card ((Fin n × MlAssign F h (2 * e)) × (Fin k'' → ZMod 2)) : ℝ) ≤
      C * (messageLength m (m ^ e - 1) : ℝ) ^ ((e : ℝ) / ((e : ℝ) - 1)) *
        (2 * (m : ℝ) ^ e) ^ (2 * e * h + 1) := by
  have hindex :
      (Fintype.card ((Fin n × MlAssign F h (2 * e)) × (Fin k'' → ZMod 2)) : ℝ) =
        (n : ℝ) * (Fintype.card F : ℝ) ^ (2 * e * h + 1) := by
    rw [card_binaryIndex_eq_field_power b]
    push_cast
    rfl
  have hpow :
      (Fintype.card F : ℝ) ^ (2 * e * h + 1) ≤
        (2 * (m : ℝ) ^ e) ^ (2 * e * h + 1) :=
    pow_le_pow_left₀ (by positivity) hF _
  have hcard_nonneg : 0 ≤ (Fintype.card F : ℝ) := by positivity
  have houter :
      (n : ℝ) * (Fintype.card F : ℝ) ^ (2 * e * h + 1) ≤
        (C * (messageLength m (m ^ e - 1) : ℝ) ^
            ((e : ℝ) / ((e : ℝ) - 1))) *
          (Fintype.card F : ℝ) ^ (2 * e * h + 1) :=
    mul_le_mul_of_nonneg_right hn (pow_nonneg hcard_nonneg _)
  have hfactor :
      0 ≤ C * (messageLength m (m ^ e - 1) : ℝ) ^
          ((e : ℝ) / ((e : ℝ) - 1)) := by
    exact mul_nonneg hC (Real.rpow_nonneg (messageLength_pos _ _).le _)
  rw [hindex]
  calc
    (n : ℝ) * (Fintype.card F : ℝ) ^ (2 * e * h + 1) ≤
        (C * (messageLength m (m ^ e - 1) : ℝ) ^
            ((e : ℝ) / ((e : ℝ) - 1))) *
          (Fintype.card F : ℝ) ^ (2 * e * h + 1) := houter
    _ ≤ (C * (messageLength m (m ^ e - 1)) ^
            ((e : ℝ) / ((e : ℝ) - 1))) *
          (2 * (m : ℝ) ^ e) ^ (2 * e * h + 1) :=
      mul_le_mul_of_nonneg_left hpow hfactor
    _ = C * (messageLength m (m ^ e - 1) : ℝ) ^
          ((e : ℝ) / ((e : ℝ) - 1)) *
          (2 * (m : ℝ) ^ e) ^ (2 * e * h + 1) := by ring

/-! ### The characteristic-two field window -/

/-- The power-of-two ceiling used to choose `|GF(2^k'')|` in the §3.3/§3.4 parameter regime.
The strict upper bound is the predecessor estimate for `Nat.clog`; it is the exact numeric
window needed after the `8192 * d` lower bound in `TruncatedFS.lemma3_1`. -/
theorem two_pow_clog_window (Q : ℕ) (hQ : 2 ≤ Q) :
    Q ≤ 2 ^ Nat.clog 2 Q ∧ 2 ^ Nat.clog 2 Q < 2 * Q := by
  have hQ1 : 1 < Q := by omega
  have hclogpos : 0 < Nat.clog 2 Q := Nat.clog_pos (by norm_num) hQ1
  have hlow : Q ≤ 2 ^ Nat.clog 2 Q := Nat.le_pow_clog (by norm_num) Q
  have hpred : 2 ^ (Nat.clog 2 Q - 1) < Q :=
    Nat.pow_pred_clog_lt_self 2 hQ1
  have hpow : 2 ^ Nat.clog 2 Q = 2 ^ (Nat.clog 2 Q - 1) * 2 := by
    rw [show Nat.clog 2 Q = (Nat.clog 2 Q - 1) + 1 by omega, pow_succ]
    congr 1
  constructor
  · exact hlow
  · rw [hpow]
    nlinarith

/-- The outer parameter `m^m` tends to infinity.  This is the growth input used to compare the
eventual field window with the `exp(m^m)` side condition in Lemma 3.1. -/
theorem tendsto_nat_pow_self :
    Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ m) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc
    (m : ℝ) = (m : ℝ) ^ 1 := by simp
    _ ≤ (m : ℝ) ^ m := pow_le_pow_right₀ hmR hm

/-- Eventual field choice for the parameter setting `d' = 2e`, `d = m^e - 1`: choose
`k'' = clog₂ (8192 * m^e)` and instantiate the field as `GF(2^k'')`. The four returned
inequalities are, in order, the scale of the Lemma 3.1 field lower bound, its factor-two upper
window, the Lemma 3.2 inner-field condition, and the Lemma 3.1 exponential field-size side
condition. -/
theorem eventually_twoPower_parameter_two_window (e : ℕ) (he : 1 < e) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ k'' : ℕ, k'' ≠ 0 ∧
        8192 * m ^ e ≤ 2 ^ k'' ∧
        2 ^ k'' < 16384 * m ^ e ∧
        100000 * (2 * e + 1) ^ 3 ≤ 2 ^ k'' ∧
        ((2 ^ k'' : ℕ) : ℝ) < Real.exp ((m : ℝ) ^ m) := by
  have hratioTend :
      Filter.Tendsto
        (fun m : ℕ => Real.exp ((m : ℝ) ^ m) / ((m : ℝ) ^ m) ^ 2)
        Filter.atTop Filter.atTop :=
    (Real.tendsto_exp_div_pow_atTop 2).comp tendsto_nat_pow_self
  have hratio := hratioTend.eventually_ge_atTop (16384 : ℝ)
  filter_upwards [hratio, Filter.eventually_ge_atTop 2,
    Filter.eventually_ge_atTop (100000 * (2 * e + 1) ^ 3),
    Filter.eventually_ge_atTop e] with m hratio hm2 hB hme
  let Q : ℕ := 8192 * m ^ e
  have hQ2 : 2 ≤ Q := by
    dsimp [Q]
    have hmpow : 2 ≤ m ^ e := by
      have hm1 : 1 ≤ m := by omega
      have hnat : m ^ 1 ≤ m ^ e := pow_le_pow_right₀ hm1 (by omega)
      simpa using (show 2 ≤ m ^ 1 by simpa using hm2) |>.trans hnat
    omega
  let k'' := Nat.clog 2 Q
  have hkpos : 0 < k'' := by
    dsimp [k'']
    exact Nat.clog_pos (by norm_num) (by omega)
  have hwindow := two_pow_clog_window Q hQ2
  have hQlower : Q ≤ 2 ^ k'' := by
    simpa [k''] using hwindow.1
  have hQupper : 2 ^ k'' < 2 * Q := by
    simpa [k''] using hwindow.2
  have hinner : 100000 * (2 * e + 1) ^ 3 ≤ Q := by
    dsimp [Q]
    have hm1 : 1 ≤ m := by omega
    have hmpow : m ≤ m ^ e := by
      calc
        m = m ^ 1 := by simp
        _ ≤ m ^ e := pow_le_pow_right₀ hm1 (by omega)
    calc
      100000 * (2 * e + 1) ^ 3 ≤ m := hB
      _ ≤ m ^ e := hmpow
      _ ≤ 8192 * m ^ e := by omega
  have hqUpper : 2 ^ k'' < 16384 * m ^ e := by
    calc
      2 ^ k'' < 2 * Q := hQupper
      _ = 16384 * m ^ e := by simp [Q]; ring
  have hpowLower : 8192 * m ^ e ≤ 2 ^ k'' := by
    simpa [Q] using hQlower
  let x : ℝ := (m : ℝ) ^ m
  have hxpos : 0 < x := by
    dsimp [x]
    positivity
  have hxone : 1 ≤ x := by
    dsimp [x]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))
  have hExp : (16384 : ℝ) * x ^ 2 ≤ Real.exp x := by
    apply (le_div_iff₀ (by positivity : 0 < x ^ 2)).mp
    simpa [x] using hratio
  have hmePow : (m : ℝ) ^ e ≤ x := by
    dsimp [x]
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show 1 ≤ m by omega)
    exact pow_le_pow_right₀ hm1R hme
  have hqUpperR : ((2 ^ k'' : ℕ) : ℝ) < 16384 * (m : ℝ) ^ e := by
    exact_mod_cast hqUpper
  have hqExp : ((2 ^ k'' : ℕ) : ℝ) < Real.exp ((m : ℝ) ^ m) := by
    calc
      ((2 ^ k'' : ℕ) : ℝ) < 16384 * (m : ℝ) ^ e := hqUpperR
      _ ≤ 16384 * x := mul_le_mul_of_nonneg_left hmePow (by norm_num)
      _ ≤ 16384 * x ^ 2 := by nlinarith
      _ ≤ Real.exp x := hExp
      _ = Real.exp ((m : ℝ) ^ m) := by rfl
  exact ⟨k'', by omega, hpowLower, hqUpper, hinner.trans hQlower, hqExp⟩

/-! ### GS's parameter choice `F = GF(2^{k''})` -/

section GaloisFieldInstance

variable (k''' : ℕ)

/-- An `F₂`-basis of `GF(2^{k''})` indexed by `Fin k''`, from
`GaloisField.finrank`.
This is the concrete instantiation of the `b` used throughout this file, for GS's
`F = GF(2^{k''})`. -/
def gfBasis (hk : k''' ≠ 0) :
    Module.Basis (Fin k''') (ZMod 2) (GaloisField 2 k''') :=
  Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 k''') (GaloisField.finrank 2 hk)

/-- `n'' = 2^{k''} = |F|` for GS's choice `F = GF(2^{k''})`. -/
theorem card_galoisField_two (hk : k''' ≠ 0) :
    Nat.card (GaloisField 2 k''') = 2 ^ k''' :=
  GaloisField.card 2 k''' hk

end GaloisFieldInstance

/-- The field selector of `eventually_twoPower_parameter_two_window` for the concrete field
`GaloisField 2 k''`. The result uses `Nat.card` because `GaloisField 2 k''` carries `Finite`
canonically, while the `Fintype` instance needed by the finite testers is installed where they
are applied. -/
theorem eventually_galoisField_parameter_two_window (e : ℕ) (he : 1 < e) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ k'' : ℕ, k'' ≠ 0 ∧
        8192 * m ^ e ≤ Nat.card (GaloisField 2 k'') ∧
        Nat.card (GaloisField 2 k'') < 16384 * m ^ e ∧
        100000 * (2 * e + 1) ^ 3 ≤ Nat.card (GaloisField 2 k'') ∧
        (Nat.card (GaloisField 2 k'') : ℝ) < Real.exp ((m : ℝ) ^ m) := by
  filter_upwards [eventually_twoPower_parameter_two_window e he] with m h
  obtain ⟨k'', hk, hlow, hupp, hinner, hsize⟩ := h
  have hcard : Nat.card (GaloisField 2 k'') = 2 ^ k'' :=
    card_galoisField_two k'' hk
  refine ⟨k'', hk, ?_, ?_, ?_, ?_⟩
  · simpa [hcard] using hlow
  · simpa [hcard] using hupp
  · simpa [hcard] using hinner
  · simpa [hcard] using hsize

/-! ### The note on consecutive values of `K` -/

/-- **GS's `K = k k' k''`**: "fixing any integer `e > 1`, the above code can
be constructed for any integer `h`, while determining `k' = h^e`, `k'' = log O(k')` and
`k ≈ (m^{e−1})^m` where `m = (h^e − 1)^{1/e} ≈ h`. Thus `K = k k' k'' ≈ h^{(e−1)h}`." -/
def Kparam (e h : ℕ) : ℕ := h ^ ((e - 1) * h)

/-- **The density of the achievable message lengths**: "the ratio between
consecutive values of `K` is `((h+1)^{(e−1)(h+1)}) / (h^{(e−1)h}) = O(h)^{e−1} < (log K)^{e−1}`,
and so the successor of `K` is smaller than `(log K)^{e−1} · K`."

GS's estimate is asymptotic and *fails* for small `h` (at `h = 1` the right side is `0`), so it is
stated here in the `Filter.atTop` form GS intends. -/
theorem consecutive_K_ratio (e : ℕ) (he : 1 < e) :
    ∀ᶠ h : ℕ in Filter.atTop,
      (Kparam e (h + 1) : ℝ) ≤ Real.log (Kparam e h) ^ (e - 1) * Kparam e h := by
  let a := e - 1
  have ha : 1 ≤ a := by
    simp only [a]
    omega
  have hlog :
      ∀ᶠ h : ℕ in Filter.atTop, 2 * Real.exp 1 ≤ Real.log (h : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlog, Filter.eventually_ge_atTop (1 : ℕ)] with h hhlog hh
  have hhpos : (0 : ℝ) < h := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hh)
  have hhplus : ((h + 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by
    exact_mod_cast (show h + 1 ≤ 2 * h by omega)
  have hstep :
      (((h + 1 : ℕ) : ℝ) ^ h) ≤ Real.exp 1 * (h : ℝ) ^ h := by
    norm_num only [Nat.cast_add, Nat.cast_one]
    calc
      ((h : ℝ) + 1) ^ h = ((h : ℝ) * (1 + (h : ℝ)⁻¹)) ^ h := by
        congr 1
        field_simp
      _ = (h : ℝ) ^ h * (1 + (h : ℝ)⁻¹) ^ h := by rw [mul_pow]
      _ ≤ (h : ℝ) ^ h * Real.exp 1 :=
        mul_le_mul_of_nonneg_left Real.one_add_inv_pow_le_exp (by positivity)
      _ = Real.exp 1 * (h : ℝ) ^ h := by ring
  have haReal : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbase :
      Real.exp 1 * ((h + 1 : ℕ) : ℝ) ≤ (a : ℝ) * (h : ℝ) * Real.log (h : ℝ) := by
    have hlog_nonneg : 0 ≤ Real.log (h : ℝ) :=
      le_trans (by positivity : 0 ≤ 2 * Real.exp 1) hhlog
    calc
      Real.exp 1 * ((h + 1 : ℕ) : ℝ) ≤ Real.exp 1 * (2 * (h : ℝ)) :=
        mul_le_mul_of_nonneg_left hhplus (Real.exp_pos 1).le
      _ = (2 * Real.exp 1) * (h : ℝ) := by ring
      _ ≤ Real.log (h : ℝ) * (h : ℝ) :=
        mul_le_mul_of_nonneg_right hhlog hhpos.le
      _ ≤ (a : ℝ) * (h : ℝ) * Real.log (h : ℝ) := by
        have := mul_le_mul_of_nonneg_right haReal
          (mul_nonneg hhpos.le hlog_nonneg)
        nlinarith
  have hone :
      (((h + 1 : ℕ) : ℝ) ^ (h + 1)) ≤
        ((a : ℝ) * (h : ℝ) * Real.log (h : ℝ)) * (h : ℝ) ^ h := by
    rw [pow_succ]
    calc
      (((h + 1 : ℕ) : ℝ) ^ h) * ((h + 1 : ℕ) : ℝ) ≤
          (Real.exp 1 * (h : ℝ) ^ h) * ((h + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = (h : ℝ) ^ h * (Real.exp 1 * ((h + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (h : ℝ) ^ h * ((a : ℝ) * (h : ℝ) * Real.log (h : ℝ)) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = ((a : ℝ) * (h : ℝ) * Real.log (h : ℝ)) * (h : ℝ) ^ h := by ring
  have hpow := pow_le_pow_left₀ (by positivity) hone a
  have hnormalized :
      (((h + 1 : ℕ) : ℝ) ^ (a * (h + 1))) ≤
        ((a : ℝ) * (h : ℝ) * Real.log (h : ℝ)) ^ a *
          (h : ℝ) ^ (a * h) := by
    calc
      (((h + 1 : ℕ) : ℝ) ^ (a * (h + 1))) =
          ((((h + 1 : ℕ) : ℝ) ^ (h + 1)) ^ a) := by
        rw [← pow_mul]
        simp only [mul_comm]
      _ ≤ ((((a : ℝ) * (h : ℝ) * Real.log (h : ℝ)) * (h : ℝ) ^ h) ^ a) :=
        hpow
      _ = ((a : ℝ) * (h : ℝ) * Real.log (h : ℝ)) ^ a *
          (h : ℝ) ^ (a * h) := by
        rw [mul_pow, ← pow_mul]
        simp only [mul_comm]
  simpa [Kparam, a, Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_comm, mul_left_comm,
    mul_assoc] using hnormalized

end

end
end PCP.GoldreichSudan
