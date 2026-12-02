import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import PCP.DinurReingold.Codes.Assembly

/-!
# Error-correcting codes (Dinur–Reingold, "Assignment Testers", §2.1)

This file formalizes Lemma 2.1 of Dinur & Reingold, *Assignment Testers: Towards a Combinatorial
Proof of the PCP Theorem*: a family of error-correcting codes `e_w : Bool^w → Bool^(len w)`, one
per input width `w`, with constant rate, minimum distance `w`, and a codeword-decoding map
(Notation 2.2's `e_w⁻¹`).

## Scope

* `ECCFamily` is the statement of Lemma 2.1, as a structure.
* `exists_ECCFamily` (existence for *all* `w`) is obtained from
  `exists_sparseParityCheckCodeFamily` by linear algebra
  (`ECCFamily_of_sparseParityCheckCodeFamily`), and that in turn is derived from
  the Sipser–Spielman Tanner construction (`PCP.DinurReingold.Codes.Tanner`) assembled into a
  family over all block lengths in `PCP.DinurReingold.Codes.Assembly`.
  `CodeAssembly.exists_tannerIngredients` supplies the expander and local code.
* The degenerate width-`1` case (`bitRepeat`/`bitMajority`) is an elementary repetition-code
  witness. It is relevant because `PCP.DinurReingold.AssignmentTester` flattens
  every `Y`-variable to a single `Bool`, i.e. fixes the alphabet width `w = 1` throughout; at
  `w = 1`, Lemma 2.1's distance requirement is trivial. `AssignmentTester.isRobust_self` proves
  Lemma 3.6 (`exists_robustize`) in that model without using this file at all;
  the codes here are for widths `w > 1`.

This file does not track circuit size anywhere (`PCP.DinurReingold.AssignmentTester` has no size
field), so the paper's "linear circuit size for codeword decoding" clause is represented only by
the existence of a decoding map `decode`, with no circuit-size bound on it.
-/

namespace PCP.DinurReingold
section

open scoped Classical

noncomputable section

/-- **Lemma 2.1** (error-correcting codes with linear-size codeword decoding).

A family of codes `e_w : Bool^w → Bool^(len w)`, one for every input width `w`, such that:
* (constant rate) `len w ≤ rateConst * w` for a fixed constant `rateConst`;
* (minimum distance `w`) any two distinct `w`-bit messages have codewords at Hamming distance at
  least `w`;
* (codeword decoding) `decode w` recovers the original message from its codeword
  (Notation 2.2's `e_w⁻¹`, made total via `Option`). -/
structure ECCFamily where
  /-- Output length as a function of input width. -/
  len : ℕ → ℕ
  /-- The rate constant witnessing `len w = O(w)`. -/
  rateConst : ℕ
  rateConst_pos : 0 < rateConst
  len_le : ∀ w, len w ≤ rateConst * w
  /-- The encoding map for width `w`. -/
  encode : ∀ w, (Fin w → Bool) → (Fin (len w) → Bool)
  /-- The decoding map for width `w` (Notation 2.2's `e_w⁻¹`, total via `Option`). -/
  decode : ∀ w, (Fin (len w) → Bool) → Option (Fin w → Bool)
  /-- Decoding correctly inverts encoding. -/
  decode_encode : ∀ w (y : Fin w → Bool), decode w (encode w y) = some y
  /-- Minimum distance `w`: distinct messages encode to codewords at Hamming distance `≥ w`. -/
  min_distance : ∀ w (y y' : Fin w → Bool), y ≠ y' →
      w ≤ (Finset.univ.filter fun i => encode w y i ≠ encode w y' i).card

/-- Positive message width forces positive codeword length by minimum distance. -/
theorem ECCFamily.len_pos (Ecc : ECCFamily) {k : ℕ} (hk : 0 < k) : 0 < Ecc.len k := by
  have hne : (fun _ : Fin k => false) ≠ (fun i : Fin k => decide (i = ⟨0, hk⟩)) := by
    intro hcon
    have hc := congrFun hcon ⟨0, hk⟩
    simp at hc
  have hmd := Ecc.min_distance k (fun _ => false) (fun i => decide (i = ⟨0, hk⟩)) hne
  have hle : (Finset.univ.filter fun i : Fin (Ecc.len k) =>
      Ecc.encode k (fun _ => false) i ≠ Ecc.encode k (fun i => decide (i = ⟨0, hk⟩)) i).card
      ≤ Ecc.len k := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin (Ecc.len k)))
      (fun i => Ecc.encode k (fun _ : Fin k => false) i ≠
        Ecc.encode k (fun i => decide (i = (⟨0, hk⟩ : Fin k))) i)
    simpa using this
  omega

/-! ## Sparse-parity-check code families

Dinur–Reingold's "codeword decoding" is *not* noisy maximum-likelihood error correction: the
decoder only has to test membership in the code and invert on codewords, returning `⊥` off the
code. Given an explicit family of binary linear codes with simultaneous constant rate, constant
relative distance, and a *sparse* (`O(N)`-nonzero-entry) parity-check matrix, Lemma 2.1 follows
by elementary linear algebra: pick an information set by Gaussian elimination (this step works
for *any* linear code, nothing expander-specific), restrict to the subcode vanishing off the
first `w` information coordinates, and decode by testing the parity checks plus the vanishing
condition.

The argument is split into:

* `SparseParityCheckCodeFamily` (below): the codes of Sipser–Spielman, *Expander Codes* (IEEE
  Trans. Inform. Theory 42(6), 1710–1722, 1996), built from constant-degree expanders via a
  Tanner/local-constraint construction, whose parity-check matrix inherits the expander's constant
  degree. `exists_sparseParityCheckCodeFamily` is proved from the construction in
  `PCP.DinurReingold.Codes.Tanner` (fixed graph), assembled into a family over all block
  lengths in `PCP.DinurReingold.Codes.Assembly` (reindexing, shortening and size selection).
* `exists_separatingFinset` (below): the "choose an information set" step. This is ordinary
  linear algebra (extracting a basis from a spanning family of coordinate functionals, by a
  greedy Gaussian-elimination-style induction on dimension), and does not depend on any property
  of `SparseParityCheckCodeFamily` beyond it being a `Submodule`.
* `ECCFamily_of_sparseParityCheckCodeFamily` (below): builds an `ECCFamily` witness from a
  `SparseParityCheckCodeFamily`, using `exists_separatingFinset` for the information-set step. -/

section SparseCode

/-- `ZMod 2` is a field; needed throughout this section's linear-algebra development (`finrank`,
information sets, etc.). -/
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Convert a bit (`Bool`) to its `ZMod 2` representative: `false ↦ 0`, `true ↦ 1`. -/
def bitOfBool (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Convert a `ZMod 2` element back to a bit: `0 ↦ false`, everything else (i.e. `1`) `↦ true`. -/
def boolOfBit (x : ZMod 2) : Bool := decide (x ≠ 0)

@[simp] theorem boolOfBit_bitOfBool (b : Bool) : boolOfBit (bitOfBool b) = b := by
  cases b <;> decide

@[simp] theorem bitOfBool_boolOfBit : ∀ x : ZMod 2, bitOfBool (boolOfBit x) = x := by decide

theorem bitOfBool_injective : Function.Injective bitOfBool := by
  intro b1 b2 h
  have := congrArg boolOfBit h
  simpa using this

theorem boolOfBit_injective : Function.Injective boolOfBit := by
  intro x1 x2 h
  have := congrArg bitOfBool h
  simpa using this

/-- **Sparse-parity-check code family**: an explicit family of binary linear codes
`code N ≤ Fin N → ZMod 2`, one per block length `N`, with simultaneously constant rate `≥ r`,
constant relative distance `≥ Δ`, and a parity-check matrix with `O(N)` nonzero entries
(`sparsityConst * N`). These are the codes of Sipser–Spielman, *Expander Codes* (IEEE Trans.
Inform. Theory 42(6), 1710–1722, 1996): a Tanner-graph code built from a constant-degree
expander, whose local constraints give the sparse parity-check description. -/
structure SparseParityCheckCodeFamily (r Δ : ℝ) (sparsityConst : ℕ) where
  /-- The code at block length `N`, as a `ZMod 2`-linear subspace of `Fin N → ZMod 2`. -/
  code : ∀ N : ℕ, Submodule (ZMod 2) (Fin N → ZMod 2)
  /-- Number of parity checks (rows of the parity-check matrix) at block length `N`. -/
  numChecks : ℕ → ℕ
  /-- The parity-check matrix at block length `N`. -/
  parityCheck : ∀ N, Matrix (Fin (numChecks N)) (Fin N) (ZMod 2)
  /-- The code is exactly the kernel of the parity-check matrix. -/
  code_eq_ker : ∀ N, code N = LinearMap.ker (Matrix.mulVecLin (parityCheck N))
  /-- Sparsity: the parity-check matrix has `O(N)` nonzero entries. -/
  parityCheck_sparse : ∀ N,
      (Finset.univ.filter fun p : Fin (numChecks N) × Fin N =>
        parityCheck N p.1 p.2 ≠ 0).card ≤ sparsityConst * N
  /-- Constant rate `≥ r`: `dim (code N) ≥ r * N`. -/
  rate_ge : ∀ N, r * N ≤ (Module.finrank (ZMod 2) (code N) : ℝ)
  /-- Constant relative distance `≥ Δ`: every nonzero codeword has Hamming weight `≥ ΔN`. -/
  distance_ge : ∀ N (z : Fin N → ZMod 2), z ∈ code N → z ≠ 0 →
      Δ * N ≤ ((Finset.univ.filter fun i => z i ≠ 0).card : ℝ)

/-- **Existence of a sparse-parity-check code family**, the input to Lemma 2.1.

Proved from `PCP.DinurReingold.CodeAssembly.exists_blockCodeFamily`, which carries out the
Sipser–Spielman Tanner-code construction (`PCP.DinurReingold.Codes.Tanner`: sparsity, rate
and the spectral distance bound), reindexes it onto `Fin N`, and *shortens* it down to every
block length `N` (`CodeAssembly.BlockCode.shorten`, `CodeAssembly.trivialBlockCode`), with the
expander and local code supplied by
`CodeAssembly.exists_tannerIngredients`. -/
theorem exists_sparseParityCheckCodeFamily :
    ∃ (r Δ : ℝ) (sparsityConst : ℕ), 0 < r ∧ 0 < Δ ∧
      Nonempty (SparseParityCheckCodeFamily r Δ sparsityConst) := by
  classical
  obtain ⟨r, Δ, s, hr, hΔ, hfam⟩ := CodeAssembly.exists_blockCodeFamily
  refine ⟨r, Δ, s, hr, hΔ, ⟨?_⟩⟩
  exact
    { code := fun N => LinearMap.ker (Matrix.mulVecLin (hfam N).some.parityCheck)
      numChecks := fun N => (hfam N).some.numChecks
      parityCheck := fun N => (hfam N).some.parityCheck
      code_eq_ker := fun _ => rfl
      parityCheck_sparse := fun N => by simpa using (hfam N).some.sparse
      rate_ge := fun N => by simpa using (hfam N).some.rate_ge
      distance_ge := fun N z hz hzne => by
        simpa [CodeAssembly.hammingWeight, Finset.filter_congr_decidable] using
          (hfam N).some.dist_ge z hz hzne }

-- Keep pointwise function modules on the additive monoid carried by their additive group.  The
-- default Pi additive-monoid instance can differ from the one used by its AddCommGroup instance,
-- which prevents the ring-level submodule and rank APIs from seeing the same ambient module.
local instance instZMod2AddCommMonoid : AddCommMonoid (ZMod 2) :=
  (inferInstance : AddCommGroup (ZMod 2)).toAddCommMonoid

local instance instZMod2SelfModule : Module (ZMod 2) (ZMod 2) :=
  @Semiring.toModule (ZMod 2) inferInstance

local instance instFunctionAddCommMonoid {N : ℕ} : AddCommMonoid (Fin N → ZMod 2) :=
  (inferInstance : AddCommGroup (Fin N → ZMod 2)).toAddCommMonoid

local instance instFunctionModule {N : ℕ} : Module (ZMod 2) (Fin N → ZMod 2) :=
  @Pi.Function.module (Fin N) (ZMod 2) (ZMod 2) inferInstance inferInstance instZMod2SelfModule

/-! ### The information-set argument

Given any `ZMod 2`-linear code `C ≤ Fin N → ZMod 2`, Gaussian elimination produces a set of
`dim C` coordinates ("information set") on which the coordinate-projection map `C → (I → ZMod 2)`
is bijective. This is proved by a greedy induction on `dim C`: repeatedly find a coordinate `i₀`
on which some codeword is nonzero, split off that coordinate (a rank-nullity step), and recurse on
the codimension-1 subcode of words vanishing at `i₀`. -/

/-- `I` "separates" `C`: the only codeword of `C` vanishing on every coordinate of `I` is `0`.
Equivalently, the coordinate-projection map `C → (I → ZMod 2)` is injective. -/
def SeparatesOn {N : ℕ} (C : Submodule (ZMod 2) (Fin N → ZMod 2)) (I : Finset (Fin N)) : Prop :=
  ∀ c ∈ C, (∀ i ∈ I, c i = 0) → c = 0

theorem SeparatesOn.mono {N : ℕ} {C : Submodule (ZMod 2) (Fin N → ZMod 2)} {I J : Finset (Fin N)}
    (hIJ : I ⊆ J) (h : SeparatesOn C I) : SeparatesOn C J :=
  fun c hc hz => h c hc (fun i hi => hz i (hIJ hi))

/-- The inductive core of the information-set argument: given a pool `S` of coordinates that
already separates `C` (e.g. `S = Finset.univ`), find a subset `I ⊆ S` of size `dim C` that still
separates `C`. Induction on `dim C`: peel off one coordinate at a time. -/
theorem exists_separatingFinset_aux :
    ∀ (K : ℕ) {N : ℕ} (S : Finset (Fin N)) (C : Submodule (ZMod 2) (Fin N → ZMod 2)),
      Module.finrank (ZMod 2) C = K → SeparatesOn C S →
      ∃ I ⊆ S, I.card = K ∧ SeparatesOn C I
  | 0, N, S, C, hK, _ => by
      refine ⟨∅, Finset.empty_subset S, rfl, ?_⟩
      have hC : C = ⊥ := Submodule.finrank_eq_zero.mp hK
      intro c hc _
      rw [hC] at hc
      exact hc
  | (k + 1), N, S, C, hK, hSep => by
      have hpos : 0 < Module.finrank (ZMod 2) C := hK ▸ Nat.succ_pos k
      obtain ⟨x, hxne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      set c0 : Fin N → ZMod 2 := x.1 with hc0def
      have hc0mem : c0 ∈ C := x.2
      have hc0ne : c0 ≠ 0 := by
        intro h
        apply hxne
        apply Subtype.ext
        calc
          (x : Fin N → ZMod 2) = c0 := hc0def.symm
          _ = 0 := h
      have hc0S : ∃ i0 ∈ S, c0 i0 ≠ 0 := by
        by_contra h
        push Not at h
        exact hc0ne (hSep c0 hc0mem h)
      obtain ⟨i0, hi0S, hi0ne⟩ := hc0S
      -- The evaluation-at-`i0` functional on `C`, and its kernel `C'`.
      set ρ : C →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i0).comp C.subtype with hρdef
      have hρc0 : ρ x = c0 i0 := rfl
      have hρsurj : Function.Surjective ρ := by
        intro y
        refine ⟨((c0 i0)⁻¹ * y) • x, ?_⟩
        show ρ (((c0 i0)⁻¹ * y) • x) = y
        rw [map_smul, hρc0, smul_eq_mul]
        field_simp
      set C' : Submodule (ZMod 2) (Fin N → ZMod 2) :=
        C ⊓ LinearMap.ker (LinearMap.proj i0 : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) with hC'def
      have hC'eq : C' = (LinearMap.ker ρ).map C.subtype := by
        ext v
        simp only [hC'def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply,
          Submodule.mem_map, hρdef, LinearMap.comp_apply, Submodule.subtype_apply]
        constructor
        · rintro ⟨hvC, hvi0⟩
          exact ⟨⟨v, hvC⟩, hvi0, rfl⟩
        · rintro ⟨⟨w, hwC⟩, hw0, rfl⟩
          exact ⟨hwC, hw0⟩
      have hfinrankC' : Module.finrank (ZMod 2) C' = k := by
        rw [hC'eq, Submodule.finrank_map_subtype_eq]
        have hrn := LinearMap.finrank_range_add_finrank_ker ρ
        have hrange : Module.finrank (ZMod 2) (LinearMap.range ρ) = 1 := by
          have : LinearMap.range ρ = ⊤ := LinearMap.range_eq_top.mpr hρsurj
          rw [this, finrank_top]
          exact Module.finrank_self (ZMod 2)
        rw [hrange, hK] at hrn
        omega
      have hSep' : SeparatesOn C' (S.erase i0) := by
        intro c hc hz
        have hcC : c ∈ C := (Submodule.mem_inf.mp (hC'def ▸ hc)).1
        have hci0 : c i0 = 0 := (Submodule.mem_inf.mp (hC'def ▸ hc)).2
        refine hSep c hcC (fun i hi => ?_)
        rcases eq_or_ne i i0 with rfl | hne
        · exact hci0
        · exact hz i (Finset.mem_erase.mpr ⟨hne, hi⟩)
      obtain ⟨I', hI'sub, hI'card, hI'sep⟩ :=
        exists_separatingFinset_aux k (S.erase i0) C' hfinrankC' hSep'
      have hi0notI' : i0 ∉ I' := fun h => (Finset.mem_erase.mp (hI'sub h)).1 rfl
      refine ⟨insert i0 I', ?_, ?_, ?_⟩
      · exact Finset.insert_subset hi0S (hI'sub.trans (Finset.erase_subset _ _))
      · rw [Finset.card_insert_of_notMem hi0notI', hI'card]
      · intro c hc hz
        have hzi0 : c i0 = 0 := hz i0 (Finset.mem_insert_self _ _)
        have hcC' : c ∈ C' := by
          rw [hC'def]; exact Submodule.mem_inf.mpr ⟨hc, hzi0⟩
        exact hI'sep c hcC' (fun i hi => hz i (Finset.mem_insert_of_mem hi))

/-- **The information-set theorem**: every finite `ZMod 2`-linear code `C` admits an information
set — a coordinate set `I` of size exactly `dim C` such that the projection `C → (I → ZMod 2)` is
injective (hence, since `|I| = dim C`, bijective; see `informationSetEquiv` below). This is the
Gaussian-elimination step of Lemma 2.1's construction, and holds for any linear code. -/
theorem exists_separatingFinset {N : ℕ} (C : Submodule (ZMod 2) (Fin N → ZMod 2)) :
    ∃ I : Finset (Fin N), I.card = Module.finrank (ZMod 2) C ∧ SeparatesOn C I := by
  obtain ⟨I, -, hcard, hsep⟩ :=
    exists_separatingFinset_aux (Module.finrank (ZMod 2) C) Finset.univ C rfl
      (fun c _ h => funext fun i => h i (Finset.mem_univ i))
  exact ⟨I, hcard, hsep⟩

/-- Turn a separating finset of the right size into an actual linear isomorphism `C ≃ (I → ZMod 2)`
onto the coordinates in `I`: the "systematic form" isomorphism used to define the subcode `C'_w`
and the encoder/decoder in `ECCFamily_of_sparseParityCheckCodeFamily`. -/
noncomputable def informationSetEquiv {N : ℕ} (C : Submodule (ZMod 2) (Fin N → ZMod 2))
    (I : Finset (Fin N)) (hcard : I.card = Module.finrank (ZMod 2) C) (hsep : SeparatesOn C I) :
    C ≃ₗ[ZMod 2] ({x // x ∈ I} → ZMod 2) := by
  set f : C →ₗ[ZMod 2] ({x // x ∈ I} → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : {x // x ∈ I} → Fin N)).comp C.subtype
    with hfdef
  have hinj : Function.Injective f := by
    intro c1 c2 heq
    apply Subtype.ext
    have hmem : (c1 : Fin N → ZMod 2) - c2 ∈ C := sub_mem c1.2 c2.2
    have hz : ∀ i ∈ I, ((c1 : Fin N → ZMod 2) - c2) i = 0 := by
      intro i hi
      have := congrFun heq ⟨i, hi⟩
      simp only [hfdef, LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply,
        Submodule.subtype_apply] at this
      simpa [sub_eq_zero] using this
    have := hsep _ hmem hz
    simpa [sub_eq_zero] using this
  have hfinrankEq : Module.finrank (ZMod 2) ({x // x ∈ I} → ZMod 2) = Module.finrank (ZMod 2) C := by
    calc
      Module.finrank (ZMod 2) ({x // x ∈ I} → ZMod 2) = Fintype.card {x // x ∈ I} :=
        Module.finrank_eq_card_basis (Pi.basisFun (ZMod 2) {x // x ∈ I})
      _ = I.card := by simp
      _ = Module.finrank (ZMod 2) C := hcard
  have hbij : Function.Bijective f :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hfinrankEq.symm (f := f)).mp hinj⟩
  exact LinearEquiv.ofBijective f hbij

/-! ### From a `SparseParityCheckCodeFamily` to an `ECCFamily`

The remaining steps of the construction: choose a block length `N = N(w)` large enough that both
the rate and the distance clear `w`; restrict the information-set isomorphism to the subcode
`C'_w` vanishing off the first `w` information coordinates; and decode by testing the parity
checks plus the vanishing condition. -/

/-- Block length chosen for message width `w`: large enough that both `r * N ≥ w` and
`Δ * N ≥ w` (it is `O(w)` by `exists_rateConst_blockLength_le` below). -/
noncomputable def blockLength (r Δ : ℝ) (w : ℕ) : ℕ := ⌈(w : ℝ) / min r Δ⌉₊

theorem card_le_mul_blockLength_of_le_min (r Δ : ℝ) (hm : 0 < min r Δ) (w : ℕ)
    (a : ℝ) (hamin : min r Δ ≤ a) :
    (w : ℝ) ≤ a * blockLength r Δ w := by
  have h1 : (w : ℝ) / min r Δ ≤ blockLength r Δ w := by
    unfold blockLength; exact Nat.le_ceil _
  have h2 : min r Δ * ((w : ℝ) / min r Δ) ≤ min r Δ * blockLength r Δ w :=
    mul_le_mul_of_nonneg_left h1 hm.le
  rw [mul_div_cancel₀ _ hm.ne'] at h2
  calc (w : ℝ) ≤ min r Δ * blockLength r Δ w := h2
    _ ≤ a * blockLength r Δ w := mul_le_mul_of_nonneg_right hamin (Nat.cast_nonneg _)

theorem le_rateBound_mul_blockLength (hr : 0 < r) (hΔ : 0 < Δ) (w : ℕ) :
    (w : ℝ) ≤ r * blockLength r Δ w :=
  card_le_mul_blockLength_of_le_min r Δ (lt_min hr hΔ) w r (min_le_left _ _)

theorem le_distBound_mul_blockLength (hr : 0 < r) (hΔ : 0 < Δ) (w : ℕ) :
    (w : ℝ) ≤ Δ * blockLength r Δ w :=
  card_le_mul_blockLength_of_le_min r Δ (lt_min hr hΔ) w Δ (min_le_right _ _)

/-- `blockLength` grows only linearly in `w`: a single constant `rateConst` bounds it for
*every* `w` at once (needed for `ECCFamily.len_le`, which is a pointwise, not asymptotic, bound). -/
theorem exists_rateConst_blockLength_le (hr : 0 < r) (hΔ : 0 < Δ) :
    ∃ rateConst : ℕ, 0 < rateConst ∧ ∀ w, blockLength r Δ w ≤ rateConst * w := by
  have hm : 0 < min r Δ := lt_min hr hΔ
  refine ⟨⌈1 / min r Δ⌉₊ + 1, Nat.succ_pos _, fun w => ?_⟩
  rcases Nat.eq_zero_or_pos w with hw0 | hw0
  · subst hw0
    have hz : blockLength r Δ 0 = 0 := by unfold blockLength; simp
    simp [hz]
  · have hcast1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw0
    have hb : (blockLength r Δ w : ℝ) < (w : ℝ) / min r Δ + 1 := by
      unfold blockLength; exact Nat.ceil_lt_add_one (by positivity)
    have heq : (w : ℝ) / min r Δ = (w : ℝ) * (1 / min r Δ) := div_eq_mul_one_div _ _
    have hceil : (1 / min r Δ : ℝ) ≤ (⌈1 / min r Δ⌉₊ : ℝ) := Nat.le_ceil _
    have hmulceil : (w : ℝ) * (1 / min r Δ) ≤ (w : ℝ) * (⌈1 / min r Δ⌉₊ : ℝ) :=
      mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)
    have hfinal : (blockLength r Δ w : ℝ) ≤ ((⌈1 / min r Δ⌉₊ + 1 : ℕ) * w : ℝ) := by
      push_cast
      nlinarith [hb, heq, hmulceil, hcast1]
    exact_mod_cast hfinal

/-- Extend a `w`-bit message by zeros to a `K`-bit vector (`w ≤ K`): the "systematic form"
subcode construction (`C'_w`). -/
def extendZero (w K : ℕ) (y : Fin w → ZMod 2) : Fin K → ZMod 2 :=
  fun k => if h : (k : ℕ) < w then y ⟨k, h⟩ else 0

theorem extendZero_lt (w K : ℕ) (y : Fin w → ZMod 2) (k : Fin K) (h : (k : ℕ) < w) :
    extendZero w K y k = y ⟨k, h⟩ := by
  simp [extendZero, h]

theorem extendZero_ge (w K : ℕ) (y : Fin w → ZMod 2) (k : Fin K) (h : w ≤ (k : ℕ)) :
    extendZero w K y k = 0 := by
  simp [extendZero, Nat.not_lt.mpr h]

variable {r Δ : ℝ} {sparsityConst : ℕ}

/-- The code chosen for message width `w`: `F.code` at the block length `blockLength r Δ w`. -/
noncomputable def eccCode (F : SparseParityCheckCodeFamily r Δ sparsityConst) (w : ℕ) :
    Submodule (ZMod 2) (Fin (blockLength r Δ w) → ZMod 2) :=
  F.code (blockLength r Δ w)

/-- The information set chosen (by `exists_separatingFinset`) for `eccCode F w`. -/
noncomputable def eccInfoSet (F : SparseParityCheckCodeFamily r Δ sparsityConst) (w : ℕ) :
    Finset (Fin (blockLength r Δ w)) :=
  (exists_separatingFinset (eccCode F w)).choose

theorem eccInfoSet_card (F : SparseParityCheckCodeFamily r Δ sparsityConst) (w : ℕ) :
    (eccInfoSet F w).card = Module.finrank (ZMod 2) (eccCode F w) :=
  (exists_separatingFinset (eccCode F w)).choose_spec.1

theorem eccInfoSet_sep (F : SparseParityCheckCodeFamily r Δ sparsityConst) (w : ℕ) :
    SeparatesOn (eccCode F w) (eccInfoSet F w) :=
  (exists_separatingFinset (eccCode F w)).choose_spec.2

/-- `K`, the dimension of `eccCode F w` (= size of `eccInfoSet F w`). -/
noncomputable def eccK (F : SparseParityCheckCodeFamily r Δ sparsityConst) (w : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (eccCode F w)

/-- The systematic-form linear isomorphism `Φ : eccCode F w ≃ (Fin (eccK F w) → ZMod 2)`,
composed with an arbitrary enumeration `i_1, …, i_K` of the information set. -/
noncomputable def eccEquiv (F : SparseParityCheckCodeFamily r Δ sparsityConst) (w : ℕ) :
    eccCode F w ≃ₗ[ZMod 2] (Fin (eccK F w) → ZMod 2) :=
  (informationSetEquiv (eccCode F w) (eccInfoSet F w) (eccInfoSet_card F w)
      (eccInfoSet_sep F w)).trans
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Finset.equivFinOfCardEq (eccInfoSet_card F w)).symm)

/-- Lemma 2.1's encoder: extend `y` by zeros to a `K`-vector, apply `Φ⁻¹`, read off the resulting
codeword's bits (the subcode `C'_w`'s unique element agreeing with `y` on the first `w`
information coordinates). -/
noncomputable def eccEncode (F : SparseParityCheckCodeFamily r Δ sparsityConst) (w : ℕ)
    (y : Fin w → Bool) : Fin (blockLength r Δ w) → Bool :=
  fun i => boolOfBit (((eccEquiv F w).symm (extendZero w (eccK F w)
    (fun j => bitOfBool (y j)))).val i)

/-- Lemma 2.1's decoder (Notation 2.2's `e_w⁻¹`): test parity-check membership, test vanishing on
the last `K - w` information coordinates, and if both pass, read off the first `w`
information-coordinate bits. -/
noncomputable def eccDecode (F : SparseParityCheckCodeFamily r Δ sparsityConst) (w : ℕ)
    (z' : Fin (blockLength r Δ w) → Bool) : Option (Fin w → Bool) :=
  let z : Fin (blockLength r Δ w) → ZMod 2 := fun i => bitOfBool (z' i)
  if hmem : z ∈ eccCode F w then
    let v : Fin (eccK F w) → ZMod 2 := eccEquiv F w ⟨z, hmem⟩
    if hw : w ≤ eccK F w then
      if _hvanish : ∀ k : Fin (eccK F w), w ≤ (k : ℕ) → v k = 0 then
        some (fun j : Fin w => boolOfBit (v ⟨j, lt_of_lt_of_le j.2 hw⟩))
      else none
    else none
  else none

theorem le_eccK (F : SparseParityCheckCodeFamily r Δ sparsityConst) (hr : 0 < r) (hΔ : 0 < Δ)
    (w : ℕ) : w ≤ eccK F w := by
  have h1 := le_rateBound_mul_blockLength hr hΔ w
  have h2 := F.rate_ge (blockLength r Δ w)
  have : (w : ℝ) ≤ (eccK F w : ℝ) := le_trans h1 h2
  exact_mod_cast this

theorem eccEncode_mem (F : SparseParityCheckCodeFamily r Δ sparsityConst) (w : ℕ)
    (y : Fin w → Bool) :
    (fun i => bitOfBool (eccEncode F w y i)) = ((eccEquiv F w).symm
        (extendZero w (eccK F w) (fun j => bitOfBool (y j)))).val := by
  funext i
  simp [eccEncode]

/-- **From a sparse-parity-check family to Lemma 2.1** (`SparseParityCheckCodeFamily →
ECCFamily`): builds Lemma 2.1's witness from a sparse-parity-check family, via the
Gaussian-elimination information set (`exists_separatingFinset`/`informationSetEquiv`) and the
vanishing-subcode construction (`extendZero`). -/
noncomputable def ECCFamily_of_sparseParityCheckCodeFamily
    (F : SparseParityCheckCodeFamily r Δ sparsityConst)
    (hr : 0 < r) (hΔ : 0 < Δ) : ECCFamily where
  len w := blockLength r Δ w
  rateConst := (exists_rateConst_blockLength_le hr hΔ).choose
  rateConst_pos := (exists_rateConst_blockLength_le hr hΔ).choose_spec.1
  len_le w := (exists_rateConst_blockLength_le hr hΔ).choose_spec.2 w
  encode := eccEncode F
  decode := eccDecode F
  decode_encode w y := by
    have hw : w ≤ eccK F w := le_eccK F hr hΔ w
    have hmem : (fun i => bitOfBool (eccEncode F w y i)) ∈ eccCode F w := by
      rw [eccEncode_mem]
      exact ((eccEquiv F w).symm _).2
    have hpair : (⟨(fun i => bitOfBool (eccEncode F w y i)), hmem⟩ : eccCode F w)
        = (eccEquiv F w).symm (extendZero w (eccK F w) (fun j => bitOfBool (y j))) := by
      apply Subtype.ext
      exact eccEncode_mem F w y
    have hv : eccEquiv F w ⟨(fun i => bitOfBool (eccEncode F w y i)), hmem⟩
        = extendZero w (eccK F w) (fun j => bitOfBool (y j)) := by
      rw [hpair]
      exact (eccEquiv F w).apply_symm_apply _
    have hvanish : ∀ k : Fin (eccK F w), w ≤ (k : ℕ) → extendZero w (eccK F w)
        (fun j => bitOfBool (y j)) k = 0 := fun k hk => extendZero_ge w (eccK F w) _ k hk
    show eccDecode F w (eccEncode F w y) = some y
    unfold eccDecode
    rw [dite_eq_left hmem]
    simp only [hv, dite_eq_left hw, dite_eq_left hvanish]
    congr 1
    funext j
    have hj : extendZero w (eccK F w) (fun j => bitOfBool (y j)) ⟨j, lt_of_lt_of_le j.2 hw⟩
        = bitOfBool (y j) := extendZero_lt w (eccK F w) _ ⟨j, lt_of_lt_of_le j.2 hw⟩ j.2
    rw [hj]
    simp [boolOfBit_bitOfBool]
  min_distance w y y' hyy' := by
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ y' j := by
      by_contra h
      push Not at h
      exact hyy' (funext h)
    set a : Fin (eccK F w) → ZMod 2 := extendZero w (eccK F w) (fun k => bitOfBool (y k))
      with hadef
    set a' : Fin (eccK F w) → ZMod 2 := extendZero w (eccK F w) (fun k => bitOfBool (y' k))
      with ha'def
    have hle : (j : ℕ) < eccK F w := lt_of_lt_of_le j.2 (le_eccK F hr hΔ w)
    have haa' : a ≠ a' := by
      intro heq
      have h1 : a ⟨j, hle⟩ = bitOfBool (y j) := extendZero_lt w (eccK F w) _ ⟨j, hle⟩ j.2
      have h2 : a' ⟨j, hle⟩ = bitOfBool (y' j) := extendZero_lt w (eccK F w) _ ⟨j, hle⟩ j.2
      have h3 := congrFun heq ⟨j, hle⟩
      rw [h1, h2] at h3
      exact hj (bitOfBool_injective h3)
    set z1 : Fin (blockLength r Δ w) → ZMod 2 := ((eccEquiv F w).symm a).val with hz1def
    set z2 : Fin (blockLength r Δ w) → ZMod 2 := ((eccEquiv F w).symm a').val with hz2def
    have hzz' : z1 ≠ z2 := fun heq =>
      haa' ((eccEquiv F w).symm.injective (Subtype.ext heq))
    have hz1mem : z1 ∈ F.code (blockLength r Δ w) := ((eccEquiv F w).symm a).2
    have hz2mem : z2 ∈ F.code (blockLength r Δ w) := ((eccEquiv F w).symm a').2
    have hdiffmem : z1 - z2 ∈ F.code (blockLength r Δ w) := by
      have hneg : -z2 ∈ F.code (blockLength r Δ w) := by
        have hsmul : (-1 : ZMod 2) • z2 ∈ F.code (blockLength r Δ w) :=
          (F.code (blockLength r Δ w)).smul_mem (-1) hz2mem
        have hscalar : (-1 : ZMod 2) • z2 = -z2 := by
          ext i
          exact neg_one_mul _
        rw [← hscalar]
        exact hsmul
      rw [sub_eq_add_neg]
      exact (F.code (blockLength r Δ w)).add_mem hz1mem hneg
    have hdiffne : z1 - z2 ≠ 0 := sub_ne_zero.mpr hzz'
    have hdist := F.distance_ge (blockLength r Δ w) (z1 - z2) hdiffmem hdiffne
    have hcardeq : (Finset.univ.filter fun i => (z1 - z2) i ≠ 0).card
        = (Finset.univ.filter fun i => z1 i ≠ z2 i).card := by
      congr 1
      ext i
      simp [sub_eq_zero]
    have heq1 : ∀ i, eccEncode F w y i = boolOfBit (z1 i) := fun i => rfl
    have heq2 : ∀ i, eccEncode F w y' i = boolOfBit (z2 i) := fun i => rfl
    have hsetseq : (Finset.univ.filter fun i => eccEncode F w y i ≠ eccEncode F w y' i)
        = (Finset.univ.filter fun i => z1 i ≠ z2 i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq1, heq2, Ne,
        boolOfBit_injective.eq_iff]
    show w ≤ (Finset.univ.filter fun i => eccEncode F w y i ≠ eccEncode F w y' i).card
    rw [hsetseq]
    have hwle : (w : ℝ) ≤ ((Finset.univ.filter fun i => z1 i ≠ z2 i).card : ℝ) := by
      rw [← hcardeq]
      exact le_trans (le_distBound_mul_blockLength hr hΔ w) hdist
    exact_mod_cast hwle

end SparseCode

/-- **Lemma 2.1**, existence. Constructed from `exists_sparseParityCheckCodeFamily` via
`ECCFamily_of_sparseParityCheckCodeFamily` (see the `SparseCode` section above). -/
theorem exists_ECCFamily : Nonempty ECCFamily := by
  obtain ⟨r, Δ, sparsityConst, hr, hΔ, ⟨F⟩⟩ := exists_sparseParityCheckCodeFamily
  exact ⟨ECCFamily_of_sparseParityCheckCodeFamily F hr hΔ⟩

/-! ## The degenerate width-1 case

At `w = 1` there are only two possible messages, `false` and `true`, so *any* injective encoding
already has minimum distance `1 = w` — the interesting content of Lemma 2.1 (a distance that
*grows* with `w` at *constant* rate) is vacuous. An elementary repetition code is a complete
witness at this single width; it does not extend to a witness of `ECCFamily` (repeating a
`w`-bit message wholesale `ℓ` times only ever achieves distance `ℓ` between messages differing in
a single bit, not the required `Θ(w)`, so this is strictly narrower than `exists_ECCFamily`). -/

/-- The `ℓ`-fold repetition of a single bit. -/
def bitRepeat (ℓ : ℕ) (b : Bool) : Fin ℓ → Bool := fun _ => b

/-- Majority-vote decoding of an `ℓ`-bit string: a total decoder inverting `bitRepeat ℓ`
(the width-1 instance of Notation 2.2's `e_w⁻¹`). -/
def bitMajority (ℓ : ℕ) (z : Fin ℓ → Bool) : Bool :=
  decide (ℓ ≤ 2 * (Finset.univ.filter fun i => z i = true).card)

@[simp] theorem bitRepeat_true_card (ℓ : ℕ) :
    (Finset.univ.filter fun i : Fin ℓ => bitRepeat ℓ true i = true).card = ℓ := by
  simp [bitRepeat]

@[simp] theorem bitRepeat_false_card (ℓ : ℕ) :
    (Finset.univ.filter fun i : Fin ℓ => bitRepeat ℓ false i = true).card = 0 := by
  simp [bitRepeat]

/-- Majority decoding correctly inverts repetition encoding (the width-1 instance of
`decode_encode`). -/
theorem bitMajority_bitRepeat (ℓ : ℕ) (hℓ : 0 < ℓ) (b : Bool) :
    bitMajority ℓ (bitRepeat ℓ b) = b := by
  cases b with
  | true => simp [bitMajority]; omega
  | false => simp [bitMajority]; omega

/-- Repetition encodings of the two distinct bit-messages differ in at least one position
(`≥ 1 = w`, the width-1 instance of `min_distance`). -/
theorem one_le_card_filter_bitRepeat_ne (ℓ : ℕ) (hℓ : 0 < ℓ) :
    1 ≤ (Finset.univ.filter fun i : Fin ℓ => bitRepeat ℓ true i ≠ bitRepeat ℓ false i).card := by
  have : (Finset.univ.filter fun i : Fin ℓ => bitRepeat ℓ true i ≠ bitRepeat ℓ false i)
      = Finset.univ := by
    ext i; simp [bitRepeat]
  rw [this, Finset.card_univ, Fintype.card_fin]
  exact hℓ

end

end
end PCP.DinurReingold
