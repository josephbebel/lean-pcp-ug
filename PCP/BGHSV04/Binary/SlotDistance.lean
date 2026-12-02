import PCP.BGHSV04.Verifier.BalancedArity
import PCP.RobustLTC.Proximity

/-!
# Blockwise decomposition of `distanceToCode` along a slot map

The §8.3 verifiers of this formalization come in two query layouts, *factorial* (each of the
`N` base slots read equally often, at query count `factorialQueryCount M`) and *balanced* (query
count `M * L`, with the leftover reads on one slot). Both are *pullbacks along a slot map*: their
interface query `q` addresses a slot `σ q` of a random-tape-dependent finite slot set `S`, and
their local predicate is

```
acceptLocal view ↔ ∃ lv, lv accepting ∧ ∀ q, view q = lv (σ q).
```

Composing with `symbolQueryLift`, `exactWeightedMixedQueryVerifier` and `binaryProofQueryVerifier`
turns each interface query into a *block* of `C = (inputRepeat + proofRepeat) *
(bundleBits + eccBlockLength bundleBits)` binary positions, and every clause of the composite
local predicate is indexed by an interface query `j` and depends on `j` only through `σ j`.

The composite accepting set is therefore not a pullback `{c ∘ σ}` (the weighting's dummy
input copies leave free bits inside each block), but it does decompose blockwise: for each
accepting base local view `lv`, the accepting binary words are exactly those whose `j`-block
lies in a set `E lv (σ j)` depending on `j` only through `σ j`.

This file proves, for that abstract shape, the two halves of

```
distanceToCode = min over accepting lv of (∑ j, D lv (σ j)) / (|J| * |Bidx|),
```

with `D lv s` the block distance from the observed block `Wb s` to `E lv s`, together with the
fibre-counting identity `∑ j, f (σ j) = ∑ s, |σ⁻¹ s| * f s` and the resulting comparison of a
*uniform* slot map (every fibre of size `t`) with a *balanced* one (every fibre of size `tb`, plus
`sRem` leftovers piled on a single slot).  The conclusion is the pointwise `1 / L` transfer

```
distanceToCode (uniform slot map) - 1 / L ≤ distanceToCode (balanced slot map),
```

stated abstractly as `slotCode_distanceToCode_sub_le` and for the two layouts as
`blockwise_factorial_sub_le_balanced`. The decomposition itself is proved in
`PCP.BGHSV04.Binary.CompositeCarrier`, and the bound is applied in
`PCP.BGHSV04.Bundle.PCPP.BalancedRobustness`.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-! ### 1. The arithmetic core of the `1 / L` price -/

/-- The exact algebraic form of the balanced/uniform discrepancy.

`N` base slots, each read `t` times by the balanced interface, plus `s` leftover reads
all pointing at one slot, at the total count `N * t + s = M * L`; each slot has a block of `C`
binary positions whose block distances are `A / N` on average and `d` at the overloaded slot.  The
balanced normalized distance minus the uniform one is then `s / (M * L) * ((d - A / N) / C)`. -/
theorem balanced_blockSum_sub_eq {N C M L t s A d : ℝ}
    (hN : N ≠ 0) (hC : C ≠ 0) (hML : M * L ≠ 0)
    (hspec : N * t + s = M * L) :
    (t * A + s * d) / (M * L * C) - A / (N * C)
      = s / (M * L) * ((d - A / N) / C) := by
  have hML' : N * t + s ≠ 0 := by rw [hspec]; exact hML
  have hML'' : t * N + s ≠ 0 := by
    rw [show t * N + s = N * t + s by ring]; exact hML'
  rw [← hspec]
  field_simp [hML'']
  ring

/-- The block distance at any single slot and the average block distance both lie in `[0, C]`, so
they differ by at most `C`. -/
theorem abs_sub_div_le_of_mem_blockRange {N C A d : ℝ}
    (hN : 0 < N) (hA0 : 0 ≤ A) (hAN : A ≤ N * C) (hd0 : 0 ≤ d) (hdC : d ≤ C) :
    |d - A / N| ≤ C := by
  have hAdiv0 : 0 ≤ A / N := div_nonneg hA0 hN.le
  have hAdivC : A / N ≤ C := by
    rw [div_le_iff₀ hN]
    linarith [hAN]
  rw [abs_le]
  constructor <;> linarith

/-- **The `1/L` price.**  With `0 ≤ s ≤ N ≤ M` leftovers at the total count
`N * t + s = M * L`, and block distances in `[0, C]`, the balanced normalized block distance
differs from the uniform one by at most `1 / L`, uniformly in the block width `C`. -/
theorem balanced_blockSum_abs_sub_le {N C M L t s A d : ℝ}
    (hN : 0 < N) (hC : 0 < C) (hM : 0 < M) (hL : 0 < L)
    (hspec : N * t + s = M * L)
    (hs0 : 0 ≤ s) (hsN : s ≤ N) (hNM : N ≤ M)
    (hA0 : 0 ≤ A) (hAN : A ≤ N * C) (hd0 : 0 ≤ d) (hdC : d ≤ C) :
    |(t * A + s * d) / (M * L * C) - A / (N * C)| ≤ 1 / L := by
  have hML : (0 : ℝ) < M * L := mul_pos hM hL
  rw [balanced_blockSum_sub_eq hN.ne' hC.ne' hML.ne' hspec]
  rw [abs_mul, abs_div, abs_div]
  have hblock : |d - A / N| ≤ C :=
    abs_sub_div_le_of_mem_blockRange hN hA0 hAN hd0 hdC
  have hfrac : |s| / |M * L| ≤ 1 / L := by
    rw [abs_of_nonneg hs0, abs_of_pos hML]
    rw [div_le_div_iff₀ hML hL]
    nlinarith
  have hCfrac : |d - A / N| / |C| ≤ 1 := by
    rw [abs_of_pos hC, div_le_one hC]
    exact hblock
  have hCfrac0 : (0 : ℝ) ≤ |d - A / N| / |C| := by positivity
  calc |s| / |M * L| * (|d - A / N| / |C|) ≤ (1 / L) * 1 :=
        mul_le_mul hfrac hCfrac hCfrac0 (by positivity)
    _ = 1 / L := by ring

namespace BlockSlot

/-! ### 2. Blocks of a word indexed by a product -/

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The `j`-th block of a word indexed by `J × Bidx`. -/
def blockOf {J Bidx : Type*} (w : J × Bidx → A) (j : J) : Bidx → A := fun b => w (j, b)

omit [Fintype A] [DecidableEq A] in
@[simp]
theorem blockOf_apply {J Bidx : Type*} (w : J × Bidx → A) (j : J) (b : Bidx) :
    blockOf w j b = w (j, b) := rfl

omit [Fintype A] in
/-- The Hamming distance as an indicator sum, for an arbitrary finite index type. -/
theorem hammingDistance_eq_sum {I : Type*} [Fintype I] [DecidableEq I] (u v : I → A) :
    hammingDistance u v = ∑ i : I, if u i ≠ v i then 1 else 0 := by
  classical
  simp [hammingDistance, Finset.card_filter]

omit [Fintype A] in
/-- **Blockwise decomposition of the Hamming distance.** -/
theorem hammingDistance_eq_sum_blocks {J Bidx : Type*} [Fintype J] [DecidableEq J]
    [Fintype Bidx] [DecidableEq Bidx] (u v : J × Bidx → A) :
    hammingDistance u v = ∑ j : J, hammingDistance (blockOf u j) (blockOf v j) := by
  classical
  rw [hammingDistance_eq_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => (hammingDistance_eq_sum _ _).symm

/-! ### 3. The `ℕ`-valued distance from a block to a finite set of blocks -/

variable {Bidx : Type*} [Fintype Bidx] [DecidableEq Bidx]

/-- Minimal Hamming distance from `w` to a finite set of admissible blocks.  Totally defined:
the empty set gets distance `0`, exactly as `distanceToCode` does. -/
def blockDist (K : Finset (Bidx → A)) (w : Bidx → A) : ℕ :=
  sInf {n | ∃ c ∈ K, hammingDistance w c = n}

omit [Fintype A] [DecidableEq Bidx] in
theorem blockDist_le {K : Finset (Bidx → A)} {w c : Bidx → A} (hc : c ∈ K) :
    blockDist K w ≤ hammingDistance w c :=
  Nat.sInf_le ⟨c, hc, rfl⟩

omit [Fintype A] [DecidableEq Bidx] in
theorem exists_blockDist_eq {K : Finset (Bidx → A)} (hK : K.Nonempty) (w : Bidx → A) :
    ∃ c ∈ K, hammingDistance w c = blockDist K w := by
  have hne : {n | ∃ c ∈ K, hammingDistance w c = n}.Nonempty := by
    obtain ⟨c, hc⟩ := hK
    exact ⟨hammingDistance w c, c, hc, rfl⟩
  obtain ⟨c, hc, hval⟩ := Nat.sInf_mem hne
  exact ⟨c, hc, hval⟩

omit [Fintype A] in
theorem hammingDistance_le_card {I : Type*} [Fintype I] [DecidableEq I] (u v : I → A) :
    hammingDistance u v ≤ Fintype.card I := by
  classical
  simpa [hammingDistance] using
    Finset.card_filter_le (Finset.univ : Finset I) (fun i => u i ≠ v i)

omit [Fintype A] [DecidableEq Bidx] in
theorem blockDist_empty (w : Bidx → A) : blockDist (∅ : Finset (Bidx → A)) w = 0 := by
  simp [blockDist]

omit [Fintype A] in
/-- A block distance never exceeds the block width — including the degenerate case of an empty
admissible set, where `blockDist` is `0` by the same totality convention `distanceToCode` uses. -/
theorem blockDist_le_card (K : Finset (Bidx → A)) (w : Bidx → A) :
    blockDist K w ≤ Fintype.card Bidx := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp [blockDist_empty]
  · obtain ⟨c, hc⟩ := hK
    exact le_trans (blockDist_le hc) (hammingDistance_le_card _ _)

/-! ### 4. The blockwise slot code -/

variable {S Λ : Type*}

/-- The blockwise accepting set of a slot pullback: the words whose `j`-block is admissible at
slot `σ j`, for one common accepting local view `lv`. -/
def slotCode (E : Λ → S → Finset (Bidx → A)) {J : Type*} (σ : J → S) :
    Set (J × Bidx → A) :=
  {w | ∃ lv : Λ, ∀ j, blockOf w j ∈ E lv (σ j)}

/-- The observed local view of a slot pullback: the `j`-block is the observed block at slot
`σ j`. -/
def slotWord (Wb : S → (Bidx → A)) {J : Type*} (σ : J → S) : J × Bidx → A :=
  fun p => Wb (σ p.1) p.2

omit [Fintype A] [DecidableEq A] [Fintype Bidx] [DecidableEq Bidx] in
@[simp]
theorem blockOf_slotWord (Wb : S → (Bidx → A)) {J : Type*} (σ : J → S) (j : J) :
    blockOf (slotWord Wb σ) j = Wb (σ j) := rfl

variable [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
/-- **Upper half of the blockwise decomposition.**  Assembling, block by block, a nearest
admissible block for a *fixed* accepting local view `lv` produces an accepting word, so the
distance to the accepting set is at most the normalized block-distance sum at `lv`. -/
theorem distanceToCode_slotCode_le {J : Type*} [Fintype J] [DecidableEq J]
    (E : Λ → S → Finset (Bidx → A)) (Wb : S → (Bidx → A))
    (σ : J → S) (lv : Λ) (hE : ∀ j, (E lv (σ j)).Nonempty) :
    distanceToCode (slotCode E σ) (slotWord Wb σ) ≤
      (∑ j : J, (blockDist (E lv (σ j)) (Wb (σ j)) : ℝ)) /
        ((Fintype.card J : ℝ) * (Fintype.card Bidx : ℝ)) := by
  classical
  choose c hc hcval using fun j : J => exists_blockDist_eq (hE j) (Wb (σ j))
  set w : J × Bidx → A := fun p => c p.1 p.2 with hw
  have hblock : ∀ j, blockOf w j = c j := fun _ => rfl
  have hmem : w ∈ slotCode E σ := by
    refine ⟨lv, fun j => ?_⟩
    rw [hblock j]
    exact hc j
  have hstep := distanceToCode_le (C := slotCode E σ) (r := slotWord Wb σ) hmem
  refine le_trans hstep (le_of_eq ?_)
  have hham : hammingDistance (slotWord Wb σ) w =
      ∑ j : J, blockDist (E lv (σ j)) (Wb (σ j)) := by
    rw [hammingDistance_eq_sum_blocks]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [blockOf_slotWord, hblock j]
    exact hcval j
  rw [relativeDistance, hham]
  push_cast
  rw [Fintype.card_prod]
  push_cast
  ring

omit [Fintype S] [DecidableEq S] in
/-- **Lower half of the blockwise decomposition.**  A nearest accepting word exhibits an accepting
local view `lv` whose normalized block-distance sum is at most the distance to the accepting
set. -/
theorem exists_le_distanceToCode_slotCode {J : Type*} [Fintype J] [DecidableEq J]
    (E : Λ → S → Finset (Bidx → A)) (Wb : S → (Bidx → A))
    (σ : J → S) (hne : (slotCode E σ).Nonempty) :
    ∃ lv : Λ, (∀ j, (E lv (σ j)).Nonempty) ∧
      (∑ j : J, (blockDist (E lv (σ j)) (Wb (σ j)) : ℝ)) /
          ((Fintype.card J : ℝ) * (Fintype.card Bidx : ℝ)) ≤
        distanceToCode (slotCode E σ) (slotWord Wb σ) := by
  classical
  obtain ⟨w, hw, hdist⟩ :=
    Proximity.exists_closest_word (C := slotCode E σ) (r := slotWord Wb σ) hne
  obtain ⟨lv, hlv⟩ := hw
  refine ⟨lv, fun j => ⟨blockOf w j, hlv j⟩, ?_⟩
  have hsum : (∑ j : J, (blockDist (E lv (σ j)) (Wb (σ j)) : ℕ)) ≤
      hammingDistance (slotWord Wb σ) w := by
    rw [hammingDistance_eq_sum_blocks]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [blockOf_slotWord]
    exact blockDist_le (hlv j)
  have hsumR : (∑ j : J, (blockDist (E lv (σ j)) (Wb (σ j)) : ℝ)) ≤
      (hammingDistance (slotWord Wb σ) w : ℝ) := by
    exact_mod_cast hsum
  rw [hdist, relativeDistance, Fintype.card_prod]
  push_cast
  exact div_le_div_of_nonneg_right hsumR (by positivity)

/-- `distanceToCode` returns `0` on an empty code, by its totality convention. -/
theorem distanceToCode_of_not_nonempty {I : Type*} [Fintype I] [DecidableEq I]
    {C : Set (I → A)} (hC : ¬ C.Nonempty) (w : I → A) : distanceToCode C w = 0 := by
  classical
  unfold distanceToCode
  dsimp
  split
  · next hne =>
      obtain ⟨c, hc⟩ := hne
      exact absurd ⟨c, (Finset.mem_filter.mp hc).2⟩ hC
  · rfl

omit [Fintype S] [DecidableEq S] in
/-- With no accepting local view at all the blockwise accepting set is empty, and
`distanceToCode` returns `0` by its totality convention. -/
theorem distanceToCode_slotCode_of_isEmpty {J : Type*} [Fintype J] [DecidableEq J] [IsEmpty Λ]
    (E : Λ → S → Finset (Bidx → A)) (Wb : S → (Bidx → A)) (σ : J → S) :
    distanceToCode (slotCode E σ) (slotWord Wb σ) = 0 := by
  classical
  have hempty : ∀ w : J × Bidx → A, w ∉ slotCode E σ := by
    rintro w ⟨lv, -⟩
    exact IsEmpty.false lv
  unfold distanceToCode
  dsimp
  split
  · next hne =>
      obtain ⟨c, hc⟩ := hne
      exact absurd (Finset.mem_filter.mp hc).2 (hempty c)
  · rfl

omit [Fintype A] [DecidableEq A] [Fintype Bidx] [DecidableEq Bidx]
  [Fintype S] [DecidableEq S] in
/-- Nonemptiness of the blockwise accepting set: one local view admitting a block at every slot
in the image of `σ` is enough. -/
theorem slotCode_nonempty {J : Type*} (E : Λ → S → Finset (Bidx → A))
    {lv : Λ} {σ : J → S} (hE : ∀ j, (E lv (σ j)).Nonempty) :
    (slotCode E σ).Nonempty := by
  classical
  choose c hc using hE
  exact ⟨fun p => c p.1 p.2, lv, fun j => hc j⟩

omit [Fintype A] [DecidableEq A] [Fintype Bidx] [DecidableEq Bidx]
  [Fintype S] [DecidableEq S] in
/-- For a surjective slot map, if the blockwise accepting set is nonempty then some local view
admits a block at every slot.  Both interface slot maps used here are surjective (every base slot
is read at least once), so this lemma replaces a nonemptiness assumption on `E`. -/
theorem exists_forall_nonempty_of_slotCode_nonempty {J : Type*}
    (E : Λ → S → Finset (Bidx → A)) {σ : J → S} (hσ : Function.Surjective σ)
    (hne : (slotCode E σ).Nonempty) :
    ∃ lv : Λ, ∀ s, (E lv s).Nonempty := by
  obtain ⟨w, lv, hlv⟩ := hne
  refine ⟨lv, fun s => ?_⟩
  obtain ⟨j, rfl⟩ := hσ s
  exact ⟨blockOf w j, hlv j⟩

omit [Fintype S] in
/-- A slot map with no empty fibre is surjective. -/
theorem surjective_of_card_filter_pos {J : Type*} [Fintype J] {σ : J → S}
    (h : ∀ s, 0 < (Finset.univ.filter fun j => σ j = s).card) : Function.Surjective σ := by
  intro s
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (h s)
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-! ### 5. Fibre counting along the slot map -/

/-- Grouping the interface queries by the slot they address:
`∑ j, f (σ j) = ∑ s, |σ⁻¹ s| * f s`. -/
theorem sum_comp_slot {J : Type*} [Fintype J] [DecidableEq J] (σ : J → S) (f : S → ℝ) :
    ∑ j : J, f (σ j) =
      ∑ s : S, ((Finset.univ.filter fun j : J => σ j = s).card : ℝ) * f s := by
  classical
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset J)) (g := σ) (f := fun j => f (σ j))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
    Finset.sum_const, nsmul_eq_mul]

omit [Fintype A] [DecidableEq S] in
/-- Every block distance is at most the block width, so the total is at most `|S| * |Bidx|`. -/
theorem sum_blockDist_le (E : Λ → S → Finset (Bidx → A)) (Wb : S → (Bidx → A)) (lv : Λ) :
    (∑ s : S, (blockDist (E lv s) (Wb s) : ℝ)) ≤
      (Fintype.card S : ℝ) * (Fintype.card Bidx : ℝ) := by
  classical
  have hle : ∀ s : S, (blockDist (E lv s) (Wb s) : ℝ) ≤ (Fintype.card Bidx : ℝ) := by
    intro s
    exact_mod_cast blockDist_le_card (E lv s) (Wb s)
  calc (∑ s : S, (blockDist (E lv s) (Wb s) : ℝ))
      ≤ ∑ _s : S, (Fintype.card Bidx : ℝ) := Finset.sum_le_sum fun s _ => hle s
    _ = (Fintype.card S : ℝ) * (Fintype.card Bidx : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype A] [DecidableEq Bidx] in
/-- The balanced fibre profile — every slot read `tb` times, with `sRem` leftovers piled on the
single slot `s₀` — sums the block distances to `tb * A + sRem * d`. -/
theorem sum_balanced_fibres {Jb : Type*} [Fintype Jb] [DecidableEq Jb]
    (E : Λ → S → Finset (Bidx → A)) (Wb : S → (Bidx → A))
    (σb : Jb → S) (s₀ : S) {tb sRem : ℕ}
    (hfibb : ∀ s, (Finset.univ.filter fun j : Jb => σb j = s).card =
      tb + (if s = s₀ then sRem else 0))
    (lv : Λ) :
    (∑ j : Jb, (blockDist (E lv (σb j)) (Wb (σb j)) : ℝ)) =
      (tb : ℝ) * (∑ s : S, (blockDist (E lv s) (Wb s) : ℝ)) +
        (sRem : ℝ) * (blockDist (E lv s₀) (Wb s₀) : ℝ) := by
  classical
  rw [sum_comp_slot σb (fun s => (blockDist (E lv s) (Wb s) : ℝ))]
  have hterm : ∀ s : S,
      ((Finset.univ.filter fun j : Jb => σb j = s).card : ℝ) *
          (blockDist (E lv s) (Wb s) : ℝ) =
        (tb : ℝ) * (blockDist (E lv s) (Wb s) : ℝ) +
          (if s = s₀ then (sRem : ℝ) * (blockDist (E lv s) (Wb s) : ℝ) else 0) := by
    intro s
    rw [hfibb s]
    by_cases hs : s = s₀
    · simp [hs]; ring
    · simp [hs]
  rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ s₀ (fun s => (sRem : ℝ) * (blockDist (E lv s) (Wb s) : ℝ))]
  simp

/-- The uniform (equal-fibre) normalized block-distance sum is `A / (N * C)`. -/
theorem uniform_val_eq {N t C A : ℝ} (hN : 0 < N) (ht : 0 < t) (hC : 0 < C) :
    (t * A) / ((N * t) * C) = A / (N * C) := by
  field_simp

/-- The real-arithmetic core of the uniform-to-balanced comparison: an upper bound on the
uniform value, a lower bound on the balanced value, and `balanced_blockSum_abs_sub_le`. -/
theorem uniform_sub_le_balanced {N C M L t tb sRem At d valf valb : ℝ}
    (hN : 0 < N) (hC : 0 < C) (hM : 0 < M) (hL : 0 < L) (ht : 0 < t)
    (hspec : N * tb + sRem = M * L)
    (hs0 : 0 ≤ sRem) (hsN : sRem ≤ N) (hNM : N ≤ M)
    (hA0 : 0 ≤ At) (hAN : At ≤ N * C) (hd0 : 0 ≤ d) (hdC : d ≤ C)
    (hvalf : valf ≤ (t * At) / ((N * t) * C))
    (hvalb : (tb * At + sRem * d) / ((M * L) * C) ≤ valb) :
    valf - 1 / L ≤ valb := by
  rw [uniform_val_eq hN ht hC] at hvalf
  have habs := balanced_blockSum_abs_sub_le hN hC hM hL hspec hs0 hsN hNM hA0 hAN hd0 hdC
  have hle := (abs_le.mp habs).1
  linarith

/-! ### 6. The uniform-to-balanced comparison -/

/-- **The pointwise `1 / L` transfer, abstractly.**

`σf` reads each of the `N = |S|` slots exactly `t` times, at the interface count `N * t`; `σb`
reads each slot `tb` times and piles the `sRem ≤ N` leftover reads on the single slot `s₀`, at the
interface count `M * L` with `N ≤ M`.  Then the blockwise distance to the accepting set drops by
at most `1 / L`. -/
theorem slotCode_distanceToCode_sub_le
    {Jf Jb : Type*} [Fintype Jf] [DecidableEq Jf] [Fintype Jb] [DecidableEq Jb]
    (E : Λ → S → Finset (Bidx → A)) (Wb : S → (Bidx → A))
    (σf : Jf → S) (σb : Jb → S) (s₀ : S)
    {M L t tb sRem : ℕ}
    (hSpos : 0 < Fintype.card S) (hCpos : 0 < Fintype.card Bidx)
    (hMpos : 0 < M) (hLpos : 0 < L) (htpos : 0 < t) (htbpos : 0 < tb)
    (hNM : Fintype.card S ≤ M) (hsN : sRem ≤ Fintype.card S)
    (hfibf : ∀ s, (Finset.univ.filter fun j : Jf => σf j = s).card = t)
    (hcardJf : Fintype.card Jf = Fintype.card S * t)
    (hfibb : ∀ s, (Finset.univ.filter fun j : Jb => σb j = s).card =
      tb + (if s = s₀ then sRem else 0))
    (hcardJb : Fintype.card Jb = M * L)
    (hspec : Fintype.card S * tb + sRem = M * L) :
    distanceToCode (slotCode E σf) (slotWord Wb σf) - 1 / (L : ℝ) ≤
      distanceToCode (slotCode E σb) (slotWord Wb σb) := by
  classical
  have hLposR₀ : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hσf : Function.Surjective σf :=
    surjective_of_card_filter_pos (fun s => by rw [hfibf s]; exact htpos)
  have hσb : Function.Surjective σb :=
    surjective_of_card_filter_pos (fun s => by rw [hfibb s]; omega)
  by_cases hex : ∃ lv : Λ, ∀ s, (E lv s).Nonempty
  swap
  · -- no local view admits a block at every slot: both accepting sets are empty
    have hfEmpty : ¬ (slotCode E σf).Nonempty := fun hc =>
      hex (exists_forall_nonempty_of_slotCode_nonempty E hσf hc)
    rw [distanceToCode_of_not_nonempty hfEmpty]
    have h0 : (0 : ℝ) ≤ distanceToCode (slotCode E σb) (slotWord Wb σb) :=
      distanceToCode_nonneg _ _
    have : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
    linarith
  obtain ⟨lv₀, hlv₀⟩ := hex
  obtain ⟨lv, hlvne, hlv⟩ :=
    exists_le_distanceToCode_slotCode E Wb σb (slotCode_nonempty E (lv := lv₀) fun j => hlv₀ _)
  have hE : ∀ s, (E lv s).Nonempty := by
    intro s
    obtain ⟨j, rfl⟩ := hσb s
    exact hlvne j
  have hfac := distanceToCode_slotCode_le E Wb σf lv (fun j => hE (σf j))
  have hNpos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast hSpos
  have hCposR : (0 : ℝ) < (Fintype.card Bidx : ℝ) := by exact_mod_cast hCpos
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have htposR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
  -- the uniform side
  have hsumf : (∑ j : Jf, (blockDist (E lv (σf j)) (Wb (σf j)) : ℝ)) =
      (t : ℝ) * ∑ s : S, (blockDist (E lv s) (Wb s) : ℝ) := by
    rw [sum_comp_slot σf (fun s => (blockDist (E lv s) (Wb s) : ℝ)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hfibf s]
  have hfac' : distanceToCode (slotCode E σf) (slotWord Wb σf) ≤
      ((t : ℝ) * ∑ s : S, (blockDist (E lv s) (Wb s) : ℝ)) /
        (((Fintype.card S : ℝ) * (t : ℝ)) * (Fintype.card Bidx : ℝ)) := by
    rw [hsumf, hcardJf] at hfac
    rw [Nat.cast_mul] at hfac
    exact hfac
  -- the balanced side
  have hsumb : (∑ j : Jb, (blockDist (E lv (σb j)) (Wb (σb j)) : ℝ)) =
      (tb : ℝ) * (∑ s : S, (blockDist (E lv s) (Wb s) : ℝ)) +
        (sRem : ℝ) * (blockDist (E lv s₀) (Wb s₀) : ℝ) :=
    sum_balanced_fibres E Wb σb s₀ hfibb lv
  have hbal : ((tb : ℝ) * (∑ s : S, (blockDist (E lv s) (Wb s) : ℝ)) +
        (sRem : ℝ) * (blockDist (E lv s₀) (Wb s₀) : ℝ)) /
        (((M : ℝ) * (L : ℝ)) * (Fintype.card Bidx : ℝ)) ≤
      distanceToCode (slotCode E σb) (slotWord Wb σb) := by
    rw [hsumb, hcardJb, Nat.cast_mul] at hlv
    exact hlv
  -- the arithmetic
  have hA0 : (0 : ℝ) ≤ ∑ s : S, (blockDist (E lv s) (Wb s) : ℝ) :=
    Finset.sum_nonneg fun s _ => by positivity
  have hAN : (∑ s : S, (blockDist (E lv s) (Wb s) : ℝ)) ≤
      (Fintype.card S : ℝ) * (Fintype.card Bidx : ℝ) := sum_blockDist_le E Wb lv
  have hdC : (blockDist (E lv s₀) (Wb s₀) : ℝ) ≤ (Fintype.card Bidx : ℝ) := by
    exact_mod_cast blockDist_le_card (E lv s₀) (Wb s₀)
  have hspecR : (Fintype.card S : ℝ) * (tb : ℝ) + (sRem : ℝ) = (M : ℝ) * (L : ℝ) := by
    exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) hspec
  exact uniform_sub_le_balanced hNpos hCposR hMposR hLposR htposR hspecR
    (by positivity) (by exact_mod_cast hsN) (by exact_mod_cast hNM) hA0 hAN
    (by positivity) hdC hfac' hbal

end BlockSlot

/-! ### 7. Fibre sizes of the two interface slot maps

The abstract comparison takes the fibre profile of the interface slot map as a hypothesis.  Both
slot maps used here factor through `Fin N` (equal repetition through `finProdFinEquiv`, balanced
padding through `balancedQuerySlot`), so their fibre profiles are elementary counts. -/

/-- Reindexing the domain does not change a fibre size. -/
theorem card_filter_comp_equiv {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (u : α ≃ β) (g : β → γ) (c : γ) :
    (Finset.univ.filter fun a => g (u a) = c).card =
      (Finset.univ.filter fun b => g b = c).card := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (u.subtypeEquiv fun _ => Iff.rfl)

/-- Reindexing the codomain by an equivalence transports a fibre. -/
theorem card_filter_equiv_symm {α γ δ : Type*} [Fintype α] [DecidableEq γ] [DecidableEq δ]
    (e : γ ≃ δ) (g : α → γ) (d : δ) :
    (Finset.univ.filter fun a => e (g a) = d).card =
      (Finset.univ.filter fun a => g a = e.symm d).card := by
  classical
  exact congrArg Finset.card
    (Finset.filter_congr fun a _ => by rw [← Equiv.eq_symm_apply])

/-- Every fibre of the equal-repetition slot map `Fin (N * t) → Fin N` has size `t`. -/
theorem card_filter_finProdFinEquiv_fst {N t : ℕ} (i : Fin N) :
    (Finset.univ.filter fun q : Fin (N * t) => (finProdFinEquiv.symm q).1 = i).card = t := by
  classical
  rw [card_filter_comp_equiv (finProdFinEquiv (m := N) (n := t)).symm (fun p => p.1) i]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp [apply_ite Finset.card, Finset.sum_ite_eq']

/-- Fibres of the balanced slot map: every slot is read `t` times, and the slot `0` absorbs the
`s` leftover reads. -/
theorem card_filter_balancedQuerySlot {N t s : ℕ} (hN : 0 < N) (i : Fin N) :
    (Finset.univ.filter fun q : Fin (N * t + s) =>
        balancedQuerySlot (t := t) (s := s) hN q = i).card =
      t + (if i = ⟨0, hN⟩ then s else 0) := by
  classical
  rw [Finset.card_filter, Fin.sum_univ_add]
  have hleft : ∑ q : Fin (N * t),
      (if balancedQuerySlot (t := t) (s := s) hN (Fin.castAdd s q) = i then 1 else 0) = t := by
    rw [← Finset.card_filter]
    rw [Finset.filter_congr fun q _ => by
      rw [balancedQuerySlot_castAdd (t := t) (s := s) hN q]]
    exact card_filter_finProdFinEquiv_fst i
  have hright : ∑ _q : Fin s,
      (if balancedQuerySlot (t := t) (s := s) hN (Fin.natAdd (N * t) _q) = i then 1 else 0) =
        (if i = ⟨0, hN⟩ then s else 0) := by
    simp only [balancedQuerySlot_natAdd]
    by_cases hi : i = ⟨0, hN⟩
    · subst hi; simp
    · simp [Ne.symm hi, hi]
  rw [hleft, hright]

/-- **Fibre profile of the equal-repetition interface slot map.**  Transported through an
equivalence `S ≃ Fin N` and a cast of the interface count, every fibre still has size `t`. -/
theorem card_filter_repeatSlot_equiv {S : Type*} [DecidableEq S] {N t Q : ℕ}
    (e : S ≃ Fin N) (hQ : N * t = Q) (s : S) :
    (Finset.univ.filter fun q : Fin Q =>
        e.symm ((finProdFinEquiv.symm (Fin.cast hQ.symm q)).1) = s).card = t := by
  classical
  rw [card_filter_equiv_symm e.symm
    (fun q : Fin Q => (finProdFinEquiv.symm (Fin.cast hQ.symm q)).1) s]
  have h1 := card_filter_comp_equiv (finCongr hQ.symm)
    (fun q' : Fin (N * t) => (finProdFinEquiv.symm q').1) (e s)
  rw [card_filter_finProdFinEquiv_fst (e s)] at h1
  simpa using h1

/-- **Fibre profile of the balanced interface slot map.**  Every slot is read `t` times and the
distinguished slot `s₀` absorbs the `sRem` leftover reads. -/
theorem card_filter_balancedSlot_equiv {S : Type*} [DecidableEq S] {N t sRem Q : ℕ}
    (hN : 0 < N) (e : S ≃ Fin N) (hQ : N * t + sRem = Q) (s₀ : S) (hs₀ : e s₀ = ⟨0, hN⟩)
    (s : S) :
    (Finset.univ.filter fun q : Fin Q =>
        e.symm (balancedQuerySlot (t := t) (s := sRem) hN (Fin.cast hQ.symm q)) = s).card =
      t + (if s = s₀ then sRem else 0) := by
  classical
  rw [card_filter_equiv_symm e.symm
    (fun q : Fin Q => balancedQuerySlot (t := t) (s := sRem) hN (Fin.cast hQ.symm q)) s]
  have h1 := card_filter_comp_equiv (finCongr hQ.symm)
    (fun q' : Fin (N * t + sRem) => balancedQuerySlot (t := t) (s := sRem) hN q') (e s)
  rw [card_filter_balancedQuerySlot hN (e s)] at h1
  rw [show (Finset.univ.filter fun q : Fin Q =>
      balancedQuerySlot (t := t) (s := sRem) hN (Fin.cast hQ.symm q) = e.symm.symm s).card =
      t + (if e s = ⟨0, hN⟩ then sRem else 0) by simpa using h1]
  congr 1
  by_cases hs : s = s₀
  · subst hs; simp [hs₀]
  · have : e s ≠ ⟨0, hN⟩ := by
      rw [← hs₀]
      exact fun hc => hs (e.injective hc)
    simp [hs, this]

/-! ### 8. The two interface slot maps, compared

The comparison for a slot set `S` equivalent to `Fin N`, between the equal-repetition interface at
count `factorialQueryCount M` and the balanced one at count `balancedQueryCount M L = M * L`. -/

/-- **The `1 / L` price for the two interface slot maps**: for `0 < N ≤ M`, the blockwise
distance to acceptance under the factorial slot map, minus `1 / L`, is at most the one under the
balanced slot map. -/
theorem blockwise_factorial_sub_le_balanced
    {S : Type*} [Fintype S] [DecidableEq S] {Λ : Type*}
    {Cw M L N : ℕ}
    (E : Λ → S → Finset (Fin Cw → Fin 2)) (Wb : S → (Fin Cw → Fin 2))
    (e : S ≃ Fin N) (hNcard : Fintype.card S = N) (hN : 0 < N)
    (hCw : 0 < Cw) (hM : 0 < M) (hL : 0 < L) (hNM : N ≤ M)
    (hfacspec : N * factorialQueryRepeat M N = factorialQueryCount M) :
    distanceToCode
        (BlockSlot.slotCode E (fun q : Fin (factorialQueryCount M) =>
          e.symm ((finProdFinEquiv.symm (Fin.cast hfacspec.symm q)).1)))
        (BlockSlot.slotWord Wb (fun q : Fin (factorialQueryCount M) =>
          e.symm ((finProdFinEquiv.symm (Fin.cast hfacspec.symm q)).1))) - 1 / (L : ℝ) ≤
      distanceToCode
        (BlockSlot.slotCode E (fun q : Fin (balancedQueryCount M L) =>
          e.symm (balancedQueryCountSlot M L hN q)))
        (BlockSlot.slotWord Wb (fun q : Fin (balancedQueryCount M L) =>
          e.symm (balancedQueryCountSlot M L hN q))) := by
  classical
  have htpos : 0 < factorialQueryRepeat M N := by
    rcases Nat.eq_zero_or_pos (factorialQueryRepeat M N) with hz | hp
    · rw [hz, Nat.mul_zero] at hfacspec
      have hQ : 0 < factorialQueryCount M := Nat.factorial_pos M
      omega
    · exact hp
  have htbpos : 0 < balancedQueryRepeat M L N := by
    have := le_balancedQueryRepeat (M := M) (L := L) (N := N) hM hN hNM
    omega
  have hSpos : 0 < Fintype.card S := by rw [hNcard]; exact hN
  have hCpos : 0 < Fintype.card (Fin Cw) := by rw [Fintype.card_fin]; exact hCw
  have hNM' : Fintype.card S ≤ M := by rw [hNcard]; exact hNM
  have hsN : balancedQueryRemainder M L N ≤ Fintype.card S := by
    have := balancedQueryRemainder_lt (N := N) M L hN
    omega
  have hcardJf : Fintype.card (Fin (factorialQueryCount M)) =
      Fintype.card S * factorialQueryRepeat M N := by
    rw [Fintype.card_fin, hNcard]
    exact hfacspec.symm
  have hspec : Fintype.card S * balancedQueryRepeat M L N + balancedQueryRemainder M L N =
      M * L := by
    rw [hNcard]
    exact balancedQuery_spec M L N
  exact BlockSlot.slotCode_distanceToCode_sub_le E Wb _ _ (e.symm ⟨0, hN⟩)
    hSpos hCpos hM hL htpos htbpos hNM' hsN
    (fun s => card_filter_repeatSlot_equiv e hfacspec s) hcardJf
    (fun s => card_filter_balancedSlot_equiv hN e (balancedQuery_spec M L N) (e.symm ⟨0, hN⟩)
      (by simp) s)
    (Fintype.card_fin _) hspec

end

end
end PCP.BGHSV04
