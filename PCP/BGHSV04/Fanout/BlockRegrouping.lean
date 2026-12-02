import PCP.BGHSV04.Fanout.InputReadback

/-!
# §6.2 at general ambient dimension: regrouping the node name into `m` blocks

The paper's §6.2 writes the `N`-bit wrapped de Bruijn node name as `m` blocks
of `h = N/m` bits and embeds it in `H^m ⊆ F^m`, where `H` is the `𝔽₂`-span of the first `h` basis
vectors of `F`. This makes `|H| = 2^{N/m}` and hence `|F| = poly(m)·n^{1/m}`, which is what gives
Theorem 3.1 its `n^{1/m}` query complexity.

The `m = 1` construction instead takes `m := 1`, `h := N`, so it needs `N ≤ dim_{𝔽₂} F`, i.e.
`|F| = Θ(n)`. That choice, visible in `twoIndexInputLocation` and in the
`Fin (1 * RouteDimension C)` block index of `PCP.BGHSV04.Fanout.StructuredFull`, is what forces the
query count to be `Θ(n)` rather than `n^{1/m}`.

This file introduces the general `(m, h)` block presentation for any factorization
`m * h = RouteDimension C`, and proves

* `structuredCktSatLegal_regroup`: Structured-CktSAT legality depends only on the *total* number
  of name bits, not on how they are grouped, so the `m = 1` tables are legal at every `(m, h)`;
* `exists_fullStructuredCktSatBlocked`: the resulting general-`m` §6.2 statement for the two-index
  fanout construction;
* `twoIndexInputLocationBlocked` and its injectivity and Remark 6.7 readback lemmas, the general-`m`
  analogues of `twoIndexInputLocation`, `twoIndexInputLocation_injective`,
  `structuredAssignmentInterpolants_twoIndexInput_coordinate_two` and
  `twoIndexInputLocation_coordinate_two_on_canonical_line`;
* `card_blockAlphabet_pow_eq` and `card_field_pow_eq_of_blockHeight`: `|H|^m` is exactly the node
  count `2^N`, and a field of `𝔽₂`-dimension `h + c` satisfies `|F|^m = 2^{mc}·2^N`.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- Reindexing a bit word along an equality of its length commutes with the wrapped de Bruijn
bit toggle of layer `i`.

Both sides toggle the bit at position `i % N`; the reindexing is the identity on positions. -/
theorem wrappedDeBruijnNeighborOne_comp_finCast
    {N N' : ℕ} (hNN : N = N') (hN : 0 < N) (hN' : 0 < N')
    (i : ℕ) (v : Fin N' → ZMod 2) :
    (fun q : Fin N => wrappedDeBruijnNeighborOne hN' i v (Fin.cast hNN q)) =
      wrappedDeBruijnNeighborOne hN i (fun q : Fin N => v (Fin.cast hNN q)) := by
  subst hNN
  rfl

/-- **§6.2: Structured-CktSAT legality only depends on the total number of name bits.**

A legal layered table on `m` blocks of `h` bits is still legal when the same `m * h` bits are
regrouped as `m'` blocks of `h'` bits, for any factorization with `m' * h' = m * h`.  The wrapped
de Bruijn layer successor and its bit toggle are both defined from the *flat* bit index, so the
grouping is invisible to the legality predicate — this is exactly the freedom §6.2 uses to trade
`m` against `h = N/m`. -/
theorem structuredCktSatLegal_regroup
    {F Gate : Type*} [Field F] [Fintype Gate]
    {m h m' h' l : ℕ} (hm : 0 < m) (hhh : 0 < h) (hm' : 0 < m') (hhh' : 0 < h')
    (hl : 0 < l) (hsize : m' * h' = m * h)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal hm hhh hl rule gateTable assignmentTable) :
    structuredCktSatLegal hm' hhh' hl rule
      (fun i v => gateTable i (fun q => v (Fin.cast hsize.symm q)))
      (fun i v => assignmentTable i (fun q => v (Fin.cast hsize.symm q))) := by
  intro i v
  have hcomm := wrappedDeBruijnNeighborOne_comp_finCast (N := m * h) (N' := m' * h')
    hsize.symm (Nat.mul_pos hm hhh) (Nat.mul_pos hm' hhh') i.1 v
  simpa [hcomm] using hlegal i (fun q => v (Fin.cast hsize.symm q))

end

end
end PCP.BGHSV04

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical
open PCP.BGHSV04
open PCP.BGHSV04
open FanoutPadding
open FanoutRoute

noncomputable section

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-! ## The `(m, h)` block presentation of the route word -/

/-- Read an `m`-block, `h`-bit-per-block node name as the flat `RouteDimension C`-bit route word. -/
def routeBlockToWord {m h : ℕ} (hmh : m * h = RouteDimension C)
    (v : Fin (m * h) → ZMod 2) : Fin (RouteDimension C) → ZMod 2 :=
  fun q => v (Fin.cast hmh.symm q)

/-- Read a flat route word as an `m`-block, `h`-bit-per-block node name. -/
def routeWordToBlock {m h : ℕ} (hmh : m * h = RouteDimension C)
    (w : Fin (RouteDimension C) → ZMod 2) : Fin (m * h) → ZMod 2 :=
  fun q => w (Fin.cast hmh q)

lemma routeBlockToWord_routeWordToBlock {m h : ℕ} (hmh : m * h = RouteDimension C)
    (w : Fin (RouteDimension C) → ZMod 2) :
    routeBlockToWord C hmh (routeWordToBlock C hmh w) = w := rfl

lemma routeWordToBlock_routeBlockToWord {m h : ℕ} (hmh : m * h = RouteDimension C)
    (v : Fin (m * h) → ZMod 2) :
    routeWordToBlock C hmh (routeBlockToWord C hmh v) = v := rfl

/-- The assignment table `fullAssignmentTable` of the two-index fanout construction, read on
`(m, h)`-block node names. -/
noncomputable def fullAssignmentTableBlocked {m h : ℕ} (hmh : m * h = RouteDimension C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C)) :
    Fin (5 * RouteDimension C) →
      (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2) :=
  fun i v => fullAssignmentTable C σ hN edge i (routeBlockToWord C hmh v)

/-- The gate table `fullGateTable` of the two-index fanout construction, read on `(m, h)`-block
node names. -/
noncomputable def fullGateTableBlocked {m h : ℕ} (hmh : m * h = RouteDimension C)
    (hNpos : 0 < RouteDimension C)
    (orientation : Fin (Fintype.card (ExpandedNode C)) → Bool)
    (switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool) :
    Fin (5 * RouteDimension C) →
      (Fin (m * h) → ZMod 2) → PaddedGateOf C :=
  fun i v => fullGateTable C hNpos orientation switch i (routeBlockToWord C hmh v)

/-! ## The general-`m` §6.2 statement -/

/-- **General-`m` §6.2 statement for the two-index fanout construction.**

The `m = 1` theorem `exists_fullStructuredCktSat` produces a legal Structured-CktSAT instance on
flat `RouteDimension C`-bit node names. For every factorization `m * h = RouteDimension C` the same
tables are legal on `m`-block names, by `structuredCktSatLegal_regroup`. This is the statement the
general-`m` arithmetization uses: its assignment polynomials live in `MvPolynomial (Fin m) F` and
only need `h ≤ dim_{𝔽₂} F`. -/
theorem exists_fullStructuredCktSatBlocked
    {m h : ℕ} (hm : 0 < m) (hh : 0 < h) (hmh : m * h = RouteDimension C)
    (hN : 5 ≤ RouteDimension C) (hC : C.Satisfiable) :
    ∃ gateTable : Fin (5 * RouteDimension C) →
        (Fin (m * h) → ZMod 2) → PaddedGateOf C,
      ∃ assignmentTable : Fin (5 * RouteDimension C) →
          (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2),
        structuredCktSatLegal (m := m) (h := h)
          (l := 5 * RouteDimension C)
          hm hh (by omega)
          (paddedFourGateRule (F := ZMod 2))
          gateTable assignmentTable := by
  obtain ⟨gateTable, assignmentTable, hlegal⟩ := exists_fullStructuredCktSat C hN hC
  have hsize : m * h = 1 * RouteDimension C := by omega
  exact ⟨_, _,
    structuredCktSatLegal_regroup (m := 1) (h := RouteDimension C) (m' := m) (h' := h)
      (by omega) (by omega) hm hh (by omega) hsize _ gateTable assignmentTable hlegal⟩

/-! ## The general-`m` input location -/

/-- The `(m, h)`-blocked node name of the input node of variable `i`. -/
def twoIndexInputBlockBlocked {m h : ℕ} (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C) (i : Fin nVars) :
    Fin (m * h) → ZMod 2 :=
  routeWordToBlock C hmh
    (boolWordToZMod2 (powerNodeWordEquiv C (twoIndexInputNode C hNF i)))

lemma routeBlockToWord_twoIndexInputBlockBlocked {m h : ℕ} (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C) (i : Fin nVars) :
    routeBlockToWord C hmh (twoIndexInputBlockBlocked C hmh hNF i) =
      boolWordToZMod2 (powerNodeWordEquiv C (twoIndexInputNode C hNF i)) := rfl

/-- **The general-`m` input location.**

Unlike `twoIndexInputLocation`, which packs the whole `RouteDimension C`-bit routing word into a
single field coordinate and therefore needs `RouteDimension C ≤ dim_{𝔽₂} F`, this map spreads the
word over `m` field coordinates and only needs `h = RouteDimension C / m ≤ dim_{𝔽₂} F`. -/
def twoIndexInputLocationBlocked
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f m h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C) (i : Fin nVars) : Fin m → F :=
  structuredBinaryBlockEmbedding basis hhf (twoIndexInputBlockBlocked C hmh hNF i)

theorem twoIndexInputLocationBlocked_injective
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f m h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C) :
    Function.Injective (twoIndexInputLocationBlocked C basis hhf hmh hNF) := by
  intro i j hij
  have hblock : twoIndexInputBlockBlocked C hmh hNF i = twoIndexInputBlockBlocked C hmh hNF j :=
    structuredBinaryBlockEmbedding_injective basis hhf hij
  have hword :
      boolWordToZMod2 (powerNodeWordEquiv C (twoIndexInputNode C hNF i)) =
        boolWordToZMod2 (powerNodeWordEquiv C (twoIndexInputNode C hNF j)) := by
    have := congrArg (routeBlockToWord C hmh) hblock
    simpa [routeBlockToWord_twoIndexInputBlockBlocked] using this
  have hpower :
      powerNodeWordEquiv C (twoIndexInputNode C hNF i) =
        powerNodeWordEquiv C (twoIndexInputNode C hNF j) :=
    boolWordToZMod2_injective hword
  have hpowerNode : twoIndexInputNode C hNF i = twoIndexInputNode C hNF j :=
    (powerNodeWordEquiv C).injective hpower
  have hvarSum :
      Sum.inl (OneInputNodePerVar.varNode hNF i) =
        Sum.inl (OneInputNodePerVar.varNode hNF j) :=
    (expandedEquiv C).injective (Sum.inl.inj hpowerNode)
  exact OneInputNodePerVar.varNode_injective hNF (Sum.inl.inj hvarSum)

/-- The `m`-block grid presentation of the input node name. -/
def twoIndexInputGridBlocked {m h : ℕ} (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C) (i : Fin nVars) :
    Fin m → Fin h → ZMod 2 :=
  fun a b => twoIndexInputBlockBlocked C hmh hNF i (finProdFinEquiv (a, b))

lemma twoIndexInputGridBlocked_flatten {m h : ℕ} (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C) (i : Fin nVars) :
    structuredBlockFlatten (twoIndexInputGridBlocked C hmh hNF i) =
      twoIndexInputBlockBlocked C hmh hNF i := by
  funext k
  simp only [structuredBlockFlatten, twoIndexInputGridBlocked]
  congr 1
  exact finProdFinEquiv.apply_symm_apply k

lemma twoIndexInputLocationBlocked_gridPoint
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f m h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C) (i : Fin nVars) :
    twoIndexInputLocationBlocked C basis hhf hmh hNF i =
      fun q => structuredBinaryBlockNode basis hhf
        (twoIndexInputGridBlocked C hmh hNF i q) := by
  rw [twoIndexInputLocationBlocked, ← twoIndexInputGridBlocked_flatten C hmh hNF i]
  exact structuredBinaryBlockEmbedding_blocked basis hhf
    (twoIndexInputGridBlocked C hmh hNF i)

/-! ## Remark 6.7 readback at general `m` -/

/-- Remark 6.7 on the flat route word: the third bit of the zero-layer assignment at the input node
of variable `i` is `σ i`. -/
lemma fullAssignmentTable_var_outgoing_word
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (i : Fin nVars) :
    fullAssignmentTable C σ hN edge ⟨0, by omega⟩
        (boolWordToZMod2 (powerNodeWordEquiv C (twoIndexInputNode C hNF i))) 2 =
      boolToZMod2 (σ i) := by
  have hblock := fullAssignmentTableBlock_var_outgoing C hNF σ hN edge hdisj hsource hzeroSource i
  simpa [fullAssignmentTableBlock, fullBlockToWord_fullWordToBlock, twoIndexInputNode]
    using hblock

lemma fullAssignmentTableBlocked_var_outgoing
    {m h : ℕ} (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (i : Fin nVars) :
    fullAssignmentTableBlocked C hmh σ hN edge ⟨0, by omega⟩
        (twoIndexInputBlockBlocked C hmh hNF i) 2 =
      boolToZMod2 (σ i) :=
  fullAssignmentTable_var_outgoing_word C hNF σ hN edge hdisj hsource hzeroSource i

/-- The general-`m` analogue of `structuredAssignmentInterpolants_twoIndexInput_coordinate_two`:
evaluating the zero-layer assignment interpolant at the `m`-coordinate input location and reading
basis coordinate `2` returns the circuit's input bit `σ i`. -/
lemma structuredAssignmentInterpolants_twoIndexInputBlocked_coordinate_two
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f m h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hmh : m * h = RouteDimension C)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (i : Fin nVars) :
    algebraMap (ZMod 2) F
        (basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hhf
              (twoIndexInputGridBlocked C hmh hNF i q))
            (structuredAssignmentInterpolants basis hh4 hhf
              (fullAssignmentTableBlocked C hmh σ hN edge) ⟨0, by omega⟩))
          ⟨2, by omega⟩) =
      algebraMap (ZMod 2) F (boolToZMod2 (σ i)) := by
  rw [structuredAssignmentInterpolants_coordinate_two_eval basis hh4 hhf
    (fullAssignmentTableBlocked C hmh σ hN edge) ⟨0, by omega⟩
    (twoIndexInputGridBlocked C hmh hNF i)]
  rw [twoIndexInputGridBlocked_flatten]
  exact congrArg (algebraMap (ZMod 2) F)
    (fullAssignmentTableBlocked_var_outgoing C hmh hNF σ hN edge hdisj hsource hzeroSource i)

/-- The general-`m` analogue of `twoIndexInputLocation_coordinate_two_on_canonical_line`: when the
input location of variable `i` happens to lie on the sampled canonical line at parameter `t`, the
line restriction of the zero-layer assignment polynomial reads back `σ i` at `t`. -/
lemma twoIndexInputLocationBlocked_coordinate_two_on_canonical_line
    {F Y : Type*} [Field F] [Algebra (ZMod 2) F]
    {f n h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hmh : (n + 1) * h = RouteDimension C)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (i : Fin nVars)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (t : F)
    (hpoint : twoIndexInputLocationBlocked C basis hhf hmh hNF i =
      canonicalLinePoint direction pivot line t) :
    structuredBasisCoordinateValue basis ⟨2, by omega⟩
        ((canonicalLineRestriction line.2.1 (direction line.1)
          (structuredAssignmentInterpolants basis hh4 hhf
            (fullAssignmentTableBlocked C hmh σ hN edge) ⟨0, by omega⟩)).eval t) =
      algebraMap (ZMod 2) F (boolToZMod2 (σ i)) := by
  rw [canonicalLineRestriction_canonicalLinePoint_eval]
  rw [← hpoint]
  rw [twoIndexInputLocationBlocked_gridPoint]
  exact structuredAssignmentInterpolants_twoIndexInputBlocked_coordinate_two C basis hh4 hhf hmh
    hNF σ hN edge hdisj hsource hzeroSource i

set_option maxHeartbeats 600000 in
/-- The general-`m` analogue of `twoIndexInput_proximityInputAgreement`: on an input slot of the
Proximity Test, the zero-layer assignment polynomial's line restriction and the input oracle agree
on a single bit.  This is the form the completeness proof uses. -/
lemma twoIndexInputBlocked_proximityInputAgreement
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f n h answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hmh : (n + 1) * h = RouteDimension C)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hbits : 2 ≤ 2 ^ answerBits)
    (input : Fin nVars → Fin (2 ^ answerBits))
    (hinput : ∀ i, input i = binarySymbolEncode hbits (if σ i then 1 else 0))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (view : proximityQuerySlot direction pivot line
      (twoIndexInputLocationBlocked C basis hhf hmh hNF) → Fin (2 ^ answerBits))
    (hview : ∀ (i : proximityInputSlot (F := F) (Y := Y) direction pivot line
      (twoIndexInputLocationBlocked C basis hhf hmh hNF)),
      view (show proximityQuerySlot direction pivot line
        (twoIndexInputLocationBlocked C basis hhf hmh hNF) from
        @Sum.inr F (proximityInputSlot (F := F) (Y := Y) direction pivot line
          (twoIndexInputLocationBlocked C basis hhf hmh hNF)) i) =
        input i.1)
    (i : proximityInputSlot (F := F) (Y := Y) direction pivot line
      (twoIndexInputLocationBlocked C basis hhf hmh hNF))
    (t : F)
    (hpoint : twoIndexInputLocationBlocked C basis hhf hmh hNF i.1 =
      canonicalLinePoint direction pivot line t) :
    ∃ b : Fin 2,
      structuredBasisCoordinateValue basis ⟨2, by omega⟩
          ((canonicalLineRestriction line.2.1 (direction line.1)
            (structuredAssignmentInterpolants basis hh4 hhf
              (fullAssignmentTableBlocked C hmh σ hN edge) ⟨0, by omega⟩)).eval t) =
        binaryFieldValue b ∧
      view (show proximityQuerySlot direction pivot line
        (twoIndexInputLocationBlocked C basis hhf hmh hNF) from
        @Sum.inr F (proximityInputSlot (F := F) (Y := Y) direction pivot line
          (twoIndexInputLocationBlocked C basis hhf hmh hNF)) i) =
        binarySymbolEncode hbits b := by
  let b : Fin 2 := if σ i.1 then 1 else 0
  refine ⟨b, ?_, ?_⟩
  · have hcoord := twoIndexInputLocationBlocked_coordinate_two_on_canonical_line C basis hh4 hhf
      hmh hNF σ hN edge hdisj hsource hzeroSource i.1 direction pivot line t hpoint
    have hb : binaryFieldValue b =
        algebraMap (ZMod 2) F (boolToZMod2 (σ i.1)) := by
      cases hσ : σ i.1 <;> simp [b, binaryFieldValue, boolToZMod2, hσ]
    rw [hb]
    exact hcoord
  · rw [hview i, hinput i.1]

/-! ## The field size `n^{1/m}` -/

/-- **The block alphabet is the `m`-th root of the node count.**

`H = 𝔽₂^h` is the per-coordinate node alphabet of §6.2; the wrapped de Bruijn node space has
`2^{RouteDimension C}` names, so `|H|^m` is exactly that count.  This is the identity
`|H| = n^{1/m}` in the form that avoids real exponentiation. -/
theorem card_blockAlphabet_pow_eq {m h : ℕ} (hmh : m * h = RouteDimension C) :
    (Fintype.card (Fin h → ZMod 2)) ^ m = 2 ^ RouteDimension C := by
  rw [structuredBinaryBlockNode_card (h := h), ← pow_mul, ← hmh, Nat.mul_comm h m]

/-- **The field size at general `m`.**

Taking `dim_{𝔽₂} F = h + c` (the `m = 1` construction `mainConstructField` uses `c = 14`) gives
`|F|^m = 2^{m·c} · 2^{RouteDimension C}`, i.e. `|F| = 2^c · n^{1/m}` up to constants. For `m = 1`,
`h` must be all of `RouteDimension C` and hence `|F| = 2^c · Θ(n)`. -/
theorem card_field_pow_eq_of_blockHeight {m h c : ℕ} (hmh : m * h = RouteDimension C) :
    (2 ^ (h + c)) ^ m = 2 ^ (m * c) * 2 ^ RouteDimension C := by
  rw [← pow_mul, ← pow_add, ← hmh]
  ring_nf

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
