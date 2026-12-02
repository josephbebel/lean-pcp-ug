import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Basic.Real.Basic

/-!
# The Gilbert–Varshamov bound for a fixed finite linear code

This file formalizes the classical **Gilbert–Varshamov bound**: for suitable fixed parameters
`D, K, d`, there exists a `ZMod 2`-linear subspace `S ≤ Fin D → ZMod 2` of dimension `K` all of
whose nonzero elements have Hamming weight `≥ d`.

## Motivation

The Sipser–Spielman Tanner-code construction behind
`PCP.DinurReingold.exists_sparseParityCheckCodeFamily` needs a **fixed
finite local code** `S ≤ 𝔽_2^D` with `dim S ≥ rD` for a constant `r > 1/2` and minimum relative
distance `≥ δ` for a constant `δ > 0`. Since `D` is fixed (not an asymptotic family), the elementary
Gilbert–Varshamov counting/greedy argument proves existence. The local code is chosen, and this
bound applied, in `PCP.DinurReingold.Codes.Assembly`.

## Main results

* `exists_gvCode`: the general finite Gilbert–Varshamov bound. Given `D, d : ℕ` with `0 < d`, and
  a counting hypothesis `∀ i < K, 2 ^ i * (∑ j ∈ Finset.range d, D.choose j) < 2 ^ D` (the number of
  vectors already producible as sums of `i`-many chosen basis vectors, times the size of a Hamming
  ball of radius `d - 1`, must not cover the whole space `Fin D → ZMod 2`, at every dimension
  `i < K` reached along the way), there exists a subspace of dimension exactly `K` all of whose
  nonzero elements have weight `≥ d`.
* `exists_localGoodCode`: a concrete instance, `D = 30`, dimension `K = 18` (rate
  `r = 3/5 > 1/2`), minimum weight `d = 3` (relative distance `δ = 1/10 > 0`), from a single
  `Nat.choose` numeral inequality.

## Proof strategy

The standard **greedy/incremental construction**: build up a chain of subspaces
`{0} = C_0 ≤ C_1 ≤ ⋯ ≤ C_K` one basis vector at a time (`exists_gvExtend` is the single extension
step). At step `i`, `C_i` already has `2^i` elements, each of which forbids a Hamming ball of
radius `d - 1` (`gvBall`) of candidate next vectors (to keep both `c` and `v + c` at weight `≥ d`
for every already-chosen codeword `c`). Since all these balls have the same size
`≤ ∑_{j < d} D.choose j` (`card_gvBall_zero_le`, `gvBall_card_eq`), the union of `2^i` forbidden
balls has size `≤ 2^i · ∑_{j<d} D.choose j`; the counting hypothesis says this is `< 2^D`, so some
vector `v` survives outside all the forbidden balls, and `C_{i+1} := C_i ⊔ span{v}` is the desired
one-dimensional extension.
-/

namespace PCP.DinurReingold
section

open scoped Classical

noncomputable section

/-- `ZMod 2` is a field; needed throughout this file for `finrank`/`Submodule` machinery. -/
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The Hamming weight of a `ZMod 2`-vector: the number of nonzero coordinates. It is stated in
the same form `#{i | x i ≠ 0}` as the distance condition of
`SparseParityCheckCodeFamily`. -/
def gvWeight {D : ℕ} (x : Fin D → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

@[simp] theorem gvWeight_zero (D : ℕ) : gvWeight (0 : Fin D → ZMod 2) = 0 := by
  simp [gvWeight]

theorem gvWeight_eq_zero_iff {D : ℕ} {x : Fin D → ZMod 2} : gvWeight x = 0 ↔ x = 0 := by
  simp only [gvWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; simpa using h (Finset.mem_univ i)
  · rintro rfl i _; simp

theorem gvWeight_ne_zero_of_pos {D : ℕ} {x : Fin D → ZMod 2} (h : 0 < gvWeight x) : x ≠ 0 :=
  fun hx => by simp [hx] at h

/-! ### Elementary `ZMod 2` facts -/

theorem zmod_two_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem zmod_two_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

theorem gv_add_self {D : ℕ} (c : Fin D → ZMod 2) : c + c = 0 := by
  funext i; simpa using zmod_two_add_self (c i)

/-! ### The Hamming ball and its cardinality -/

/-- The Hamming ball of radius `d - 1` around `c` (open at `d`): vectors `x` with
`gvWeight (x + c) < d`. Since we work over `ZMod 2`, `x - c = x + c`, so this is exactly the usual
Hamming ball `{x : hammingDist x c < d}`. -/
def gvBall (D d : ℕ) (c : Fin D → ZMod 2) : Finset (Fin D → ZMod 2) :=
  Finset.univ.filter fun x => gvWeight (x + c) < d

/-- Translation invariance: every Hamming ball has the same cardinality as the one centered at
`0`. -/
theorem gvBall_card_eq (D d : ℕ) (c : Fin D → ZMod 2) :
    (gvBall D d c).card = (gvBall D d 0).card := by
  have hcc : ∀ y : Fin D → ZMod 2, y + c + c = y := fun y => by
    rw [add_assoc, gv_add_self, add_zero]
  have himg : gvBall D d c = (gvBall D d 0).image (· + c) := by
    ext x
    simp only [gvBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, add_zero]
    constructor
    · intro hx
      exact ⟨x + c, hx, hcc x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [hcc y]
      exact hy
  rw [himg, Finset.card_image_of_injective _ (add_left_injective c)]

/-- The support of a `ZMod 2`-vector, as a `Finset (Fin D)`. Its cardinality is exactly the
Hamming weight; the map is injective since a `ZMod 2`-vector is determined by its support (each
coordinate is `0` or `1`). -/
def gvSupport {D : ℕ} (x : Fin D → ZMod 2) : Finset (Fin D) :=
  Finset.univ.filter fun i => x i ≠ 0

theorem gvSupport_card {D : ℕ} (x : Fin D → ZMod 2) : (gvSupport x).card = gvWeight x := rfl

theorem gvSupport_injective (D : ℕ) : Function.Injective (gvSupport (D := D)) := by
  intro x y h
  funext i
  have hi : i ∈ gvSupport x ↔ i ∈ gvSupport y := by rw [h]
  simp only [gvSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases zmod_two_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod_two_eq_zero_or_one (y i) with hy | hy <;>
    simp_all

/-- The number of subsets of `Fin D` of cardinality `< d` is at most `∑_{j < d} D.choose j`, by
splitting according to exact cardinality (`Finset.powersetCard`). -/
theorem card_filter_card_lt (D d : ℕ) :
    ((Finset.univ : Finset (Fin D)).powerset.filter fun S => S.card < d).card ≤
      ∑ j ∈ Finset.range d, D.choose j := by
  have heq : (Finset.univ : Finset (Fin D)).powerset.filter (fun S => S.card < d)
      = (Finset.range d).biUnion fun j => Finset.powersetCard j (Finset.univ : Finset (Fin D)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨-, hc⟩; exact ⟨S.card, hc, Finset.subset_univ S, rfl⟩
    · rintro ⟨j, hj, hsub, hcard⟩; exact ⟨hsub, hcard ▸ hj⟩
  rw [heq]
  calc ((Finset.range d).biUnion fun j => Finset.powersetCard j (Finset.univ : Finset (Fin D))).card
      ≤ ∑ j ∈ Finset.range d, (Finset.powersetCard j (Finset.univ : Finset (Fin D))).card :=
        Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range d, D.choose j := by
        simp [Finset.card_powersetCard]

/-- The cardinality of the Hamming ball of radius `d - 1` around `0` (hence, by
`gvBall_card_eq`, around any center) is at most `∑_{j < d} D.choose j`. -/
theorem card_gvBall_zero_le (D d : ℕ) : (gvBall D d 0).card ≤ ∑ j ∈ Finset.range d, D.choose j := by
  have hdom : gvBall D d 0 = Finset.univ.filter fun x : Fin D → ZMod 2 => gvWeight x < d := by
    simp [gvBall]
  rw [hdom]
  have hmaps : ∀ x ∈ Finset.univ.filter fun x : Fin D → ZMod 2 => gvWeight x < d,
      gvSupport x ∈ (Finset.univ : Finset (Fin D)).powerset.filter fun S => S.card < d := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    rwa [gvSupport_card]
  have hinj : Set.InjOn gvSupport
      (↑(Finset.univ.filter fun x : Fin D → ZMod 2 => gvWeight x < d) : Set (Fin D → ZMod 2)) :=
    fun x _ y _ h => gvSupport_injective D h
  exact (Finset.card_le_card_of_injOn gvSupport hmaps hinj).trans (card_filter_card_lt D d)

theorem card_fin_arrow_zmod_two (D : ℕ) : Fintype.card (Fin D → ZMod 2) = 2 ^ D := by
  rw [Fintype.card_fun]
  simp

/-! ### The extension step -/

/-- The single greedy-construction step: given a subspace `C` all of whose nonzero elements have
weight `≥ d`, and the counting hypothesis that `2 ^ (dim C)` forbidden balls of radius `d - 1`
cannot cover the whole space, there is a one-dimensional extension `C'` with the same property. -/
theorem exists_gvExtend {D d : ℕ} (hd : 0 < d) (C : Submodule (ZMod 2) (Fin D → ZMod 2))
    (hcount : 2 ^ Module.finrank (ZMod 2) C * (∑ j ∈ Finset.range d, D.choose j) < 2 ^ D)
    (hC : ∀ x ∈ C, x ≠ 0 → d ≤ gvWeight x) :
    ∃ C' : Submodule (ZMod 2) (Fin D → ZMod 2), C ≤ C' ∧
      Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C + 1 ∧
      ∀ x ∈ C', x ≠ 0 → d ≤ gvWeight x := by
  classical
  set Sc : Finset (Fin D → ZMod 2) := Finset.univ.filter (fun x => x ∈ C) with hScdef
  have hScard : Sc.card = 2 ^ Module.finrank (ZMod 2) C := by
    rw [hScdef, ← Fintype.card_subtype]
    have hM := Module.card_eq_pow_finrank (K := ZMod 2) (V := C)
    simpa using hM
  set U : Finset (Fin D → ZMod 2) := Sc.biUnion (fun c => gvBall D d c) with hUdef
  have hUcard : U.card < 2 ^ D := by
    have h1 : U.card ≤ ∑ c ∈ Sc, (gvBall D d c).card := Finset.card_biUnion_le
    have h2 : ∀ c ∈ Sc, (gvBall D d c).card ≤ ∑ j ∈ Finset.range d, D.choose j := by
      intro c _
      calc (gvBall D d c).card = (gvBall D d 0).card := gvBall_card_eq D d c
        _ ≤ ∑ j ∈ Finset.range d, D.choose j := card_gvBall_zero_le D d
    have h3 : ∑ c ∈ Sc, (gvBall D d c).card ≤ Sc.card * ∑ j ∈ Finset.range d, D.choose j := by
      calc ∑ c ∈ Sc, (gvBall D d c).card
          ≤ ∑ _c ∈ Sc, ∑ j ∈ Finset.range d, D.choose j := Finset.sum_le_sum h2
        _ = Sc.card * ∑ j ∈ Finset.range d, D.choose j := by rw [Finset.sum_const, smul_eq_mul]
    calc U.card ≤ ∑ c ∈ Sc, (gvBall D d c).card := h1
      _ ≤ Sc.card * ∑ j ∈ Finset.range d, D.choose j := h3
      _ = 2 ^ Module.finrank (ZMod 2) C * ∑ j ∈ Finset.range d, D.choose j := by rw [hScard]
      _ < 2 ^ D := hcount
  have hUuniv : U.card < (Finset.univ : Finset (Fin D → ZMod 2)).card := by
    rwa [Finset.card_univ, card_fin_arrow_zmod_two]
  have hUsub : U ⊆ Finset.univ := Finset.subset_univ U
  have hUssub : U ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => by
    rw [h] at hUuniv; exact absurd hUuniv (lt_irrefl _))
  obtain ⟨v, -, hvU⟩ := Finset.exists_of_ssubset hUssub
  have hvball : ∀ c ∈ C, d ≤ gvWeight (v + c) := by
    intro c hc
    have hcS : c ∈ Sc := by simp [hScdef, hc]
    have : v ∉ gvBall D d c := fun hmem => hvU (Finset.mem_biUnion.mpr ⟨c, hcS, hmem⟩)
    simpa [gvBall] using this
  have hv0 : d ≤ gvWeight (v + 0) := hvball 0 (Submodule.zero_mem C)
  have hvne : v ≠ 0 := by
    have : 0 < gvWeight v := lt_of_lt_of_le hd (by simpa using hv0)
    exact gvWeight_ne_zero_of_pos this
  have hvnotC : v ∉ C := by
    intro hvC
    have := hvball v hvC
    rw [gv_add_self, gvWeight_zero] at this
    omega
  set C' : Submodule (ZMod 2) (Fin D → ZMod 2) := C ⊔ Submodule.span (ZMod 2) {v} with hC'def
  have hCC' : C ≤ C' := le_sup_left
  have hinf : C ⊓ Submodule.span (ZMod 2) {v} = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨hxC, hxspan⟩ := Submodule.mem_inf.mp hx
    rw [Submodule.mem_span_singleton] at hxspan
    obtain ⟨a, ha⟩ := hxspan
    rcases zmod_two_eq_zero_or_one a with ha0 | ha1
    · rw [ha0, zero_smul] at ha
      simp [← ha]
    · rw [ha1, one_smul] at ha
      exact absurd (ha ▸ hxC) hvnotC
  have hspanFinrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set _)) = 1 :=
    finrank_span_singleton hvne
  have hfinrank : Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C + 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq C (Submodule.span (ZMod 2) {v})
    rw [hinf, finrank_bot, hspanFinrank, add_zero] at hsum
    exact hsum
  refine ⟨C', hCC', hfinrank, ?_⟩
  intro x hx hxne
  rw [hC'def, Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, hyz⟩ := hx
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨a, ha⟩ := hz
  rcases zmod_two_eq_zero_or_one a with ha0 | ha1
  · rw [ha0, zero_smul] at ha
    have hxy : x = y := by rw [← hyz, ← ha, add_zero]
    exact hxy ▸ hC y hy (hxy ▸ hxne)
  · rw [ha1, one_smul] at ha
    have hxvy : x = v + y := by rw [← hyz, ← ha, add_comm]
    rw [hxvy]
    exact hvball y hy

/-! ### The induction: `exists_gvCode` -/

/-- **The finite Gilbert–Varshamov bound.** Given `0 < d` and, for every dimension `i` reached
along the greedy construction (`i < K`), the counting hypothesis that `2 ^ i` forbidden balls of
radius `d - 1` cannot cover the whole space `Fin D → ZMod 2`, there is a subspace of dimension
exactly `K` all of whose nonzero elements have Hamming weight `≥ d`. -/
theorem exists_gvCode (D d : ℕ) (hd : 0 < d) :
    ∀ K : ℕ, (∀ i < K, 2 ^ i * (∑ j ∈ Finset.range d, D.choose j) < 2 ^ D) →
      ∃ S : Submodule (ZMod 2) (Fin D → ZMod 2), Module.finrank (ZMod 2) S = K ∧
        ∀ x ∈ S, x ≠ 0 → d ≤ gvWeight x := by
  intro K
  induction K with
  | zero =>
      intro _
      exact ⟨⊥, finrank_bot _ _, fun x hx hxne =>
        absurd (Submodule.mem_bot (ZMod 2) |>.mp hx) hxne⟩
  | succ k ih =>
      intro hcount
      obtain ⟨C, hCdim, hCdist⟩ := ih (fun i hi => hcount i (hi.trans (Nat.lt_succ_self k)))
      obtain ⟨C', -, hC'dim, hC'dist⟩ :=
        exists_gvExtend hd C (by rw [hCdim]; exact hcount k (Nat.lt_succ_self k)) hCdist
      exact ⟨C', by rw [hC'dim, hCdim], hC'dist⟩

/-- Since `2 ^ i` is monotone in `i`, the counting hypothesis of `exists_gvCode` at every
`i < K` follows from the single case `i = K - 1`. For concrete `D, K, d` this reduces the
hypothesis to one numeral inequality. -/
theorem forall_lt_gvCount_of_pred {D d K : ℕ} (hK : 0 < K)
    (hmax : 2 ^ (K - 1) * (∑ j ∈ Finset.range d, D.choose j) < 2 ^ D) :
    ∀ i < K, 2 ^ i * (∑ j ∈ Finset.range d, D.choose j) < 2 ^ D := by
  intro i hi
  have hle : (2 : ℕ) ^ i ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 ^ i * (∑ j ∈ Finset.range d, D.choose j)
      ≤ 2 ^ (K - 1) * (∑ j ∈ Finset.range d, D.choose j) :=
        Nat.mul_le_mul_right _ hle
    _ < 2 ^ D := hmax

/-! ## An instance: `D = 30`, rate `3/5`, relative distance `1/10` -/

/-- A `ZMod 2`-linear code of length `30` and dimension `18` (rate `3/5 > 1/2`) whose nonzero
words have weight at least `3` (relative distance `1/10`). The counting hypothesis of
`exists_gvCode` is `2 ^ 17 * (choose 30 0 + choose 30 1 + choose 30 2) < 2 ^ 30`, i.e.
`131072 * 466 = 61079552 < 1073741824`. -/
theorem exists_localGoodCode :
    ∃ S : Submodule (ZMod 2) (Fin 30 → ZMod 2),
      Module.finrank (ZMod 2) S = 18 ∧
      (3 / 5 : ℝ) * 30 ≤ (Module.finrank (ZMod 2) S : ℝ) ∧
      ∀ x ∈ S, x ≠ 0 →
        (1 / 10 : ℝ) * 30 ≤ ((Finset.univ.filter fun i => x i ≠ 0).card : ℝ) := by
  have hcount : ∀ i < 18, 2 ^ i * (∑ j ∈ Finset.range 3, (30:ℕ).choose j) < 2 ^ 30 :=
    forall_lt_gvCount_of_pred (D := 30) (d := 3) (K := 18) (by norm_num) (by decide)
  obtain ⟨S, hSdim, hSdist⟩ := exists_gvCode 30 3 (by norm_num) 18 hcount
  refine ⟨S, hSdim, by rw [hSdim]; norm_num, ?_⟩
  intro x hx hxne
  have hw := hSdist x hx hxne
  have heq : gvWeight x = (Finset.univ.filter fun i => x i ≠ 0).card := rfl
  rw [heq] at hw
  have : (3 : ℝ) ≤ ((Finset.univ.filter fun i => x i ≠ 0).card : ℝ) := by exact_mod_cast hw
  linarith

end

end
end PCP.DinurReingold
