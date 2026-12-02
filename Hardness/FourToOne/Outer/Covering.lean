import Hardness.FourToOne.Outer.TripledSet
import Hardness.FourToOne.Prelim.HellingerTensorization
import Probability.FDist.Pi.Basic
import Probability.FDist.Iid
import Probability.FDist.Prod
import Probability.FDist.Conditioning
import Probability.FDist.TotalVariation.DataProcessing

/-!
# The covering property of the outer PCP (TR26-179, Section 4.1.2 and Appendix C.1)

This file formalizes Propositions 4.7 and 4.8 of TR26-179, "On the Hardness of 4-to-1 Games with
Perfect Completeness", whose proofs are in Appendix C.1.

Both propositions condition the outer joint distribution `𝒥_out(E, q₁, q₂, β)` (`outerJoint`, from
`Hardness.FourToOne.Outer.TripledSet`) on the value of the advice and describe the conditional
law. The whole appendix argument rests on one observation, which is also how this file is
organized:

*the conditional weight of a thinning choice factorizes over the triples of `E`.*

Indeed, writing `P` for the union of the supports of the fixed advice vectors and
`Pᵢ = {j | v_{i,j} ∈ P}`, a thinning choice `c` has conditional weight proportional to

  `∏ᵢ w(cᵢ)`,  `w(none) = (1-β)·2^{-3q}`,  `w(some j) = (β/3)·2^{-q}·[Pᵢ ⊆ {j}]`,

because (a) the prior weight of `c` is a product over triples, (b) the likelihood of the fixed
advice under `E' = thinSet E c` is `2^{-q·|thinSet E c|}` when every advice vector is supported
inside `thinSet E c` and `0` otherwise, (c) `|thinSet E c|` is a sum over triples, and (d)
"supported inside `thinSet E c`" is the conjunction over triples of `Pᵢ ⊆ (the kept part)`.

Rescaling by `2^{3q}` makes these weights polynomial in `β`, which is the `triWeight` below.
Normalizing gives the per-triple conditional law `triDist`, and the three cases
`|Pᵢ| ≥ 2` / `Pᵢ = {j}` / `Pᵢ = ∅` of Appendix C.1 are the three values `0, 1, 3` of the count of
`j` with `Pᵢ ⊆ {j}`; the corresponding conditional probabilities of keeping the whole triple are
`1`, `1 - η₁` and `1 - η₀` with `η₁`, `η₀` as in Equations (C.1) and (C.2).

Proposition 4.8 adds an analytic step: the conditional law of the middle advice is the
`k`-fold product of the mixtures `𝒟⁽ⁱ⁾` of Step 1 of the appendix proof, Equation (C.3) bounds
the density ratio against the uniform `𝒟₀`, and Step 2 is the tensorization bound
`Hardness.FourToOne.tv_fdistPi_le_theta_mul_sqrt_card` of
`Hardness.FourToOne.Prelim.HellingerTensorization`.

## Main results

`one_sub_le_prob_triple_subset` and `condSet_eq_map_pi_triDist` are Proposition 4.7, and
`tv_condMid_le` is Proposition 4.8.

The numerical input to every conditional-law identification is `iid_uniformCoord_apply`, the
point-mass formula `2^{-q|S|}·[all advice supported on S]` for `q` independent uniform draws from
`𝔽₂^S`; it rests on `Probability.FDist.iid_apply_pointwise` and on the fibre count
`coordProjFiberEquiv`.  Proposition 4.8's `hθ : 4^{q₁+q₂} β ≤ 1` is a hypothesis the paper
leaves implicit; see the docstring of `tv_condMid_le`.
-/

namespace Hardness.FourToOne.Outer

open scoped BigOperators
open Probability

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Equations (C.1) and (C.2): the two conditional-inclusion ratios -/

/-- Equation (C.1) of TR26-179: the probability `η₁` that, conditioned on the advice, only the
single marked element of a triple whose advice support `Pᵢ` is a singleton survives. -/
def eta1 (q : ℕ) (β : ℝ) : ℝ := (4 : ℝ) ^ q * β / ((4 : ℝ) ^ q * β + 3 * (1 - β))

/-- Equation (C.2) of TR26-179: the probability `η₀` that, conditioned on the advice, only one
element of a triple whose advice support `Pᵢ` is empty survives. -/
def eta0 (q : ℕ) (β : ℝ) : ℝ := (4 : ℝ) ^ q * β / ((4 : ℝ) ^ q * β + (1 - β))

theorem one_le_four_pow (q : ℕ) : (1 : ℝ) ≤ (4 : ℝ) ^ q :=
  one_le_pow₀ (by norm_num)

/-- The denominator of Equation (C.1) is at least `1`, because it is a convex combination of
`4^q ≥ 1` and `3 ≥ 1`. -/
theorem one_le_eta1_denom (q : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (1 : ℝ) ≤ (4 : ℝ) ^ q * β + 3 * (1 - β) := by
  nlinarith [one_le_four_pow q]

/-- The denominator of Equation (C.2) is at least `1`. -/
theorem one_le_eta0_denom (q : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (1 : ℝ) ≤ (4 : ℝ) ^ q * β + (1 - β) := by
  nlinarith [one_le_four_pow q]

/-- Equation (C.1) of TR26-179: `η₁ ≤ 2^{2q} β = 4^q β`. -/
theorem eta1_le (q : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    eta1 q β ≤ (4 : ℝ) ^ q * β := by
  rw [eta1]
  exact div_le_self (by positivity) (one_le_eta1_denom q hβ0 hβ1)

/-- Equation (C.2) of TR26-179: `η₀ ≤ 2^{2q} β = 4^q β`. -/
theorem eta0_le (q : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    eta0 q β ≤ (4 : ℝ) ^ q * β := by
  rw [eta0]
  exact div_le_self (by positivity) (one_le_eta0_denom q hβ0 hβ1)

theorem eta1_nonneg (q : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : 0 ≤ eta1 q β := by
  rw [eta1]
  refine div_nonneg (by positivity) ?_
  linarith [one_le_eta1_denom q hβ0 hβ1]

theorem eta0_nonneg (q : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : 0 ≤ eta0 q β := by
  rw [eta0]
  refine div_nonneg (by positivity) ?_
  linarith [one_le_eta0_denom q hβ0 hβ1]

/-- The elementary inequality behind the last line of the proof of Proposition 4.7: for a
normalizing mass `(1-b) + s` with `0 ≤ s ≤ t b` and `t ≥ 1`, the conditional probability
`(1-b)/((1-b)+s)` of keeping the whole triple is at least `1 - t b`.

Taking `t = 4^q` and `s ∈ {0, 4^q β/3, 4^q β}` this covers all three cases of Appendix C.1 at
once, and in particular gives `1 - η₁ ≥ 1 - 4^q β` and `1 - η₀ ≥ 1 - 4^q β`. -/
theorem one_sub_le_one_sub_div {t b s : ℝ} (ht : 1 ≤ t) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hs0 : 0 ≤ s) (hst : s ≤ t * b) :
    1 - t * b ≤ (1 - b) / ((1 - b) + s) := by
  have hD : 0 < (1 - b) + s := by linarith
  rw [le_div_iff₀ hD]
  by_cases h : 1 ≤ t * b
  · nlinarith
  · push_neg at h
    nlinarith [mul_nonneg hb0 (sub_nonneg.2 ht)]

/-! ## The advice support `P` and its traces `Pᵢ` on the triples -/

/-- The support of an ambient `𝔽₂`-vector. -/
def vecSupport (a : F2Vec ι) : Finset ι := Finset.univ.filter fun v => a v ≠ 0

/-- The union of the supports of the vectors of one advice sequence. -/
def famSupport {m : ℕ} (A : Fin m → F2Vec ι) : Finset ι :=
  Finset.univ.biUnion fun t => vecSupport (A t)

/-- Appendix C.1's `P`: the union of the supports of all vectors appearing in the fixed advice
sequences `A₁` and `A₂`. -/
def adviceSupport {q₁ q₂ : ℕ} (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι) : Finset ι :=
  famSupport A₁ ∪ famSupport A₂

/-- Appendix C.1's `Pᵢ = {j ∈ {1,2,3} | v_{i,j} ∈ P}`. -/
def tripleSupport (E : Tripled ι) (P : Finset ι) (i : Fin E.numTriples) : Finset (Fin 3) :=
  Finset.univ.filter fun j => E.vert i j ∈ P

/-! ## The per-triple conditional law of the thinning choice -/

/-- The number of `j ∈ {1,2,3}` with `Pᵢ ⊆ {j}`.  By Appendix C.1 this is `3` when `Pᵢ = ∅`, `1`
when `Pᵢ` is a singleton and `0` when `|Pᵢ| ≥ 2`, and it is the only way the three cases of the
proof of Proposition 4.7 enter. -/
def singletonCount (Pi : Finset (Fin 3)) : ℕ :=
  (Finset.univ.filter fun j : Fin 3 => Pi ⊆ {j}).card

theorem singletonCount_le_three (Pi : Finset (Fin 3)) : singletonCount Pi ≤ 3 := by
  have := Finset.card_filter_le (Finset.univ : Finset (Fin 3)) fun j : Fin 3 => Pi ⊆ {j}
  simpa [singletonCount] using this

theorem singletonCount_of_two_le {Pi : Finset (Fin 3)} (h : 2 ≤ Pi.card) :
    singletonCount Pi = 0 := by
  rw [singletonCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hsub
  have := Finset.card_le_card hsub
  simp at this
  omega

theorem singletonCount_of_singleton (j₀ : Fin 3) : singletonCount ({j₀} : Finset (Fin 3)) = 1 := by
  have h : (Finset.univ.filter fun j : Fin 3 => ({j₀} : Finset (Fin 3)) ⊆ {j})
      = ({j₀} : Finset (Fin 3)) := by
    ext j
    simp [eq_comm]
  rw [singletonCount, h]
  simp

theorem singletonCount_empty : singletonCount (∅ : Finset (Fin 3)) = 3 := by
  have h : (Finset.univ.filter fun j : Fin 3 => (∅ : Finset (Fin 3)) ⊆ {j})
      = (Finset.univ : Finset (Fin 3)) := by
    ext j; simp
  rw [singletonCount, h]
  simp

/-- Appendix C.1: the unnormalized conditional weight of the thinning choice at a single triple
with advice trace `Pᵢ`, scaled by `2^{3q}` so that it is polynomial in `β`.

Unscaled, `w(none) = (1-β)·2^{-3q}` (keep the whole triple; the `q` advice vectors then have
`3` free coordinates each) and `w(some j) = (β/3)·2^{-q}` if `Pᵢ ⊆ {j}` and `0` otherwise
(keep only `v_{i,j}`; this is consistent with the fixed advice exactly when the advice does not
read any other vertex of the triple). -/
def triWeight (q : ℕ) (β : NNReal) (Pi : Finset (Fin 3)) : Option (Fin 3) → NNReal
  | none => 1 - β
  | some j => if Pi ⊆ {j} then 4 ^ q * β / 3 else 0

/-- The normalizing mass of `triWeight`. -/
def triMass (q : ℕ) (β : NNReal) (Pi : Finset (Fin 3)) : NNReal :=
  ∑ c : Option (Fin 3), triWeight q β Pi c

theorem triMass_eq (q : ℕ) (β : NNReal) (Pi : Finset (Fin 3)) :
    triMass q β Pi = (1 - β) + (singletonCount Pi : NNReal) * (4 ^ q * β / 3) := by
  classical
  rw [triMass, Fintype.sum_option]
  congr 1
  have hsome : ∀ j : Fin 3,
      triWeight q β Pi (some j) = if Pi ⊆ {j} then 4 ^ q * β / 3 else 0 := fun _ => rfl
  simp only [hsome]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    singletonCount]

theorem one_sub_le_triMass (q : ℕ) (β : NNReal) (Pi : Finset (Fin 3)) :
    1 - β ≤ triMass q β Pi := by
  rw [triMass_eq]
  exact le_self_add

theorem triMass_ne_zero (q : ℕ) {β : NNReal} (hβ : β < 1) (Pi : Finset (Fin 3)) :
    triMass q β Pi ≠ 0 := by
  have h : (0 : NNReal) < 1 - β := tsub_pos_of_lt hβ
  exact ne_of_gt (lt_of_lt_of_le h (one_sub_le_triMass q β Pi))

/-- Proposition 4.7 of TR26-179, the per-triple conditional law: conditioned on the advice, the
thinning choice at the triple with advice trace `Pᵢ` is distributed as `triWeight` normalized. -/
def triDist (q : ℕ) (β : NNReal) (hβ : β < 1) (Pi : Finset (Fin 3)) : FDist (Option (Fin 3)) where
  p c := triWeight q β Pi c / triMass q β Pi
  mass_one := by
    rw [← Finset.sum_div]
    exact div_self (triMass_ne_zero q hβ Pi)

@[simp] theorem triDist_apply (q : ℕ) {β : NNReal} (hβ : β < 1) (Pi : Finset (Fin 3))
    (c : Option (Fin 3)) :
    (triDist q β hβ Pi).p c = triWeight q β Pi c / triMass q β Pi := rfl

/-- The real-valued form of the conditional probability that the whole triple survives. -/
theorem coe_triDist_none (q : ℕ) {β : NNReal} (hβ : β < 1) (Pi : Finset (Fin 3)) :
    (((triDist q β hβ Pi).p none : NNReal) : ℝ)
      = (1 - (β : ℝ)) / ((1 - (β : ℝ)) + (singletonCount Pi : ℝ) * ((4 : ℝ) ^ q * β / 3)) := by
  have hβ1 : (β : NNReal) ≤ 1 := hβ.le
  have hw : triWeight q β Pi none = 1 - β := rfl
  rw [triDist_apply, hw, triMass_eq]
  push_cast [NNReal.coe_sub hβ1]
  ring_nf

/-- **Proposition 4.7 of TR26-179, the per-triple bound.**  Conditioned on the advice, the whole
triple is kept with probability at least `1 - 4^q β`, in all three cases of Appendix C.1. -/
theorem one_sub_le_coe_triDist_none (q : ℕ) {β : NNReal} (hβ : β < 1) (Pi : Finset (Fin 3)) :
    1 - (4 : ℝ) ^ q * β ≤ (((triDist q β hβ Pi).p none : NNReal) : ℝ) := by
  rw [coe_triDist_none]
  refine one_sub_le_one_sub_div (one_le_four_pow q) β.coe_nonneg ?_ ?_ ?_
  · exact_mod_cast hβ
  · positivity
  · have h3 : (singletonCount Pi : ℝ) ≤ 3 := by
      exact_mod_cast singletonCount_le_three Pi
    have hpos : (0 : ℝ) ≤ (4 : ℝ) ^ q * β / 3 := by positivity
    nlinarith

/-- Case (1) of the proof of Proposition 4.7: if `|Pᵢ| ≥ 2` the whole triple is kept with
probability `1`. -/
theorem coe_triDist_none_of_two_le (q : ℕ) {β : NNReal} (hβ : β < 1) {Pi : Finset (Fin 3)}
    (h : 2 ≤ Pi.card) :
    (((triDist q β hβ Pi).p none : NNReal) : ℝ) = 1 := by
  have hβ1 : (β : ℝ) < 1 := by exact_mod_cast hβ
  rw [coe_triDist_none, singletonCount_of_two_le h]
  norm_num
  intro hc
  linarith

/-- Case (2) of the proof of Proposition 4.7: if `Pᵢ = {j}` the whole triple is kept with
probability `1 - η₁`, with `η₁` as in Equation (C.1). -/
theorem coe_triDist_none_of_singleton (q : ℕ) {β : NNReal} (hβ : β < 1) (j₀ : Fin 3) :
    (((triDist q β hβ ({j₀} : Finset (Fin 3))).p none : NNReal) : ℝ) = 1 - eta1 q β := by
  have hβ1 : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hd : (0 : ℝ) < (4 : ℝ) ^ q * β + 3 * (1 - β) := by
    have := one_le_eta1_denom q (β := (β : ℝ)) β.coe_nonneg hβ1.le
    linarith
  rw [coe_triDist_none, singletonCount_of_singleton, eta1]
  rw [eq_sub_iff_add_eq, div_add_div _ _ (by positivity) (ne_of_gt hd)]
  rw [div_eq_one_iff_eq]
  · ring
  · positivity

/-- Case (3) of the proof of Proposition 4.7: if `Pᵢ = ∅` the whole triple is kept with
probability `1 - η₀`, with `η₀` as in Equation (C.2). -/
theorem coe_triDist_none_of_empty (q : ℕ) {β : NNReal} (hβ : β < 1) :
    (((triDist q β hβ (∅ : Finset (Fin 3))).p none : NNReal) : ℝ) = 1 - eta0 q β := by
  have hβ1 : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hd : (0 : ℝ) < (4 : ℝ) ^ q * β + (1 - β) := by
    have := one_le_eta0_denom q (β := (β : ℝ)) β.coe_nonneg hβ1.le
    linarith
  rw [coe_triDist_none, singletonCount_empty, eta0]
  rw [eq_sub_iff_add_eq, div_add_div _ _ (by positivity) (ne_of_gt hd)]
  rw [div_eq_one_iff_eq]
  · ring
  · positivity

/-! ## Point masses of the uniform distribution on `𝔽₂^S`

The likelihood of a fixed advice tuple under a thinning `E' = S` is `2^{-q|S|}` when every advice
vector is supported on `S`, and `0` otherwise.  That is the content of `iid_uniformCoord_apply`,
and it is the numerical input to every identification of a conditional law below. -/

/-- Decidable form of `x ∈ coordSubspace S` (Remark 4.6 of TR26-179): the vector `x` reads no
coordinate outside `S`. -/
def SupportedIn (S : Finset ι) (x : F2Vec ι) : Prop := ∀ i ∉ S, x i = 0

instance (S : Finset ι) : DecidablePred (SupportedIn S) :=
  fun x => inferInstanceAs (Decidable (∀ i, i ∉ S → x i = 0))

theorem supportedIn_iff {S : Finset ι} {x : F2Vec ι} :
    SupportedIn S x ↔ x ∈ coordSubspace S := mem_coordSubspace_iff.symm

/-- The fibre of `coordProj S` over a vector of `𝔽₂^S` is a copy of `𝔽₂^{Sᶜ}`. -/
def coordProjFiberEquiv (S : Finset ι) {x : F2Vec ι} (hx : x ∈ coordSubspace S) :
    {y : F2Vec ι // coordProj S y = x} ≃ ({i : ι // i ∉ S} → ZMod 2) where
  toFun y := fun i => (y : F2Vec ι) i.1
  invFun w := ⟨fun i => if h : i ∈ S then x i else w ⟨i, h⟩, by
    funext i
    by_cases h : i ∈ S
    · simp [h]
    · simp [h, (mem_coordSubspace_iff.1 hx) i h]⟩
  left_inv := by
    rintro ⟨y, hy⟩
    ext i
    by_cases h : i ∈ S
    · have := congrFun hy i
      simp only [coordProj_apply, if_pos h] at this
      simp [h, this]
    · simp [h]
  right_inv := by
    intro w
    funext i
    simp [i.2]

/-- Remark 4.6 of TR26-179: the point masses of the uniform distribution on `𝔽₂^S`, viewed inside
the ambient `𝔽₂^ι`. -/
theorem uniformCoord_apply (S : Finset ι) (x : F2Vec ι) :
    (uniformCoord S).p x = if SupportedIn S x then ((2 : NNReal) ^ S.card)⁻¹ else 0 := by
  classical
  by_cases hx : SupportedIn S x
  · rw [supportedIn_iff] at hx
    rw [if_pos (supportedIn_iff.2 hx), uniformCoord, FDist.map_apply, FDist.probNNReal]
    simp only [FDist.uniform_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfib : (Finset.univ.filter fun y : F2Vec ι => coordProj S y = x).card
        = 2 ^ (Fintype.card ι - S.card) := by
      rw [← Fintype.card_subtype]
      rw [Fintype.card_congr (coordProjFiberEquiv S hx)]
      rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_coe]
    have hcard : Fintype.card (F2Vec ι) = 2 ^ Fintype.card ι := by
      simp [F2Vec, Fintype.card_fun, ZMod.card]
    have hle : S.card ≤ Fintype.card ι := by
      simpa using Finset.card_le_card (Finset.subset_univ S)
    rw [hfib, hcard]
    have hsplit : ((2 : NNReal) ^ Fintype.card ι)
        = (2 : NNReal) ^ S.card * (2 : NNReal) ^ (Fintype.card ι - S.card) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    push_cast
    rw [hsplit, mul_inv, ← mul_assoc, mul_comm ((2 : NNReal) ^ (Fintype.card ι - S.card)),
      mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  · rw [if_neg hx]
    by_contra h
    exact hx (supportedIn_iff.2 (mem_coordSubspace_of_uniformCoord_pos h))

/-- The likelihood of a fixed tuple of `q` advice vectors under a thinning `E' = S`:
`2^{-q|S|}` when all of them are supported on `S`, and `0` otherwise. -/
theorem iid_uniformCoord_apply (S : Finset ι) (q : ℕ) (A : Fin q → F2Vec ι) :
    (FDist.iid (uniformCoord S) q).p A
      = if ∀ t, SupportedIn S (A t) then (((2 : NNReal) ^ S.card)⁻¹) ^ q else 0 := by
  classical
  rw [FDist.iid_apply_pointwise]
  simp only [uniformCoord_apply]
  by_cases h : ∀ t, SupportedIn S (A t)
  · rw [if_pos h, Finset.prod_congr rfl fun t _ => if_pos (h t), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨t, ht⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

/-! ## The conditioning events -/

variable {q₁ q₂ : ℕ}

/-- The event `{A_in = A₁} ∩ {A_mid = A₂}` of Proposition 4.7. -/
def AdviceEvent (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι) :
    Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι) → Prop :=
  fun x => x.2.1 = A₁ ∧ x.2.2 = A₂

instance (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι) :
    DecidablePred (AdviceEvent A₁ A₂) :=
  fun x => inferInstanceAs (Decidable (x.2.1 = A₁ ∧ x.2.2 = A₂))

/-- The event `{A_in = A₁}` of Proposition 4.8. -/
def InAdviceEvent (q₂ : ℕ) (A₁ : Fin q₁ → F2Vec ι) :
    Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι) → Prop :=
  fun x => x.2.1 = A₁

instance (q₂ : ℕ) (A₁ : Fin q₁ → F2Vec ι) :
    DecidablePred (InAdviceEvent q₂ A₁) :=
  fun x => inferInstanceAs (Decidable (x.2.1 = A₁))

theorem probNNReal_ne_zero_of_point {α : Type*} [Fintype α] (μ : FDist α) (Ev : α → Prop)
    [DecidablePred Ev] (a : α) (ha : Ev a) (hp : μ.p a ≠ 0) : μ.probNNReal Ev ≠ 0 := by
  intro h
  rw [FDist.probNNReal, Finset.sum_eq_zero_iff] at h
  exact hp (by simpa [ha] using h a (Finset.mem_univ a))

omit [Fintype ι] in
/-- The all-`none` thinning choice keeps the whole tripled set (Definition 4.4). -/
theorem thinSet_const_none (E : Tripled ι) : thinSet E (fun _ => none) = E.carrier := by
  ext v
  simp only [thinSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact E.triple_subset_carrier i hi
  · intro hv
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨p.1, Tripled.mem_triple p.1 p.2⟩

/-- Definition 4.4 of TR26-179: the whole tripled set survives a `β`-thinning with probability
`(1-β)^k`, which is nonzero for `β < 1`. -/
theorem thin_carrier_ne_zero (E : Tripled ι) {β : NNReal} (hβ : β < 1) :
    (thin β hβ.le E).p E.carrier ≠ 0 := by
  have hchoice : (thinChoices β hβ.le E.numTriples).p (fun _ => none) ≠ 0 := by
    rw [thinChoices, FDist.iid_apply_pointwise]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [thinChoice_none]
    exact ne_of_gt (tsub_pos_of_lt hβ)
  have := FDist.map_point_ne_zero_of_point_ne_zero
    (thinChoices β hβ.le E.numTriples) (thinSet E) hchoice
  rwa [thinSet_const_none] at this

/-- The likelihood of an advice tuple supported on `E` under the untrimmed `E' = E` is nonzero. -/
theorem iid_uniformCoord_carrier_ne_zero (E : Tripled ι) {q : ℕ} (A : Fin q → F2Vec ι)
    (hA : ∀ t, A t ∈ coordSubspace E.carrier) :
    (FDist.iid (uniformCoord E.carrier) q).p A ≠ 0 := by
  rw [iid_uniformCoord_apply, if_pos fun t => supportedIn_iff.2 (hA t)]
  positivity

/-- Proposition 4.7 of TR26-179: the conditioning event has positive probability whenever the
advice vectors are supported on `E` and `β < 1`. -/
theorem probNNReal_adviceEvent_ne_zero (E : Tripled ι) (q₁ q₂ : ℕ) {β : NNReal} (hβ : β < 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (h₁ : ∀ t, A₁ t ∈ coordSubspace E.carrier) (h₂ : ∀ t, A₂ t ∈ coordSubspace E.carrier) :
    (outerJoint E q₁ q₂ β hβ.le).probNNReal (AdviceEvent A₁ A₂) ≠ 0 := by
  classical
  rw [outerJoint, FDist.probNNReal_bind]
  intro hzero
  rw [Finset.sum_eq_zero_iff] at hzero
  have h := hzero E.carrier (Finset.mem_univ _)
  rcases mul_eq_zero.1 h with h1 | h2
  · exact thin_carrier_ne_zero E hβ h1
  · rw [FDist.probNNReal_map_preimage] at h2
    have hp : ((FDist.iid (uniformCoord E.carrier) q₁).prod
        (FDist.iid (uniformCoord E.carrier) q₂)).p (A₁, A₂) ≠ 0 := by
      rw [FDist.prod_apply]
      exact mul_ne_zero (iid_uniformCoord_carrier_ne_zero E A₁ h₁)
        (iid_uniformCoord_carrier_ne_zero E A₂ h₂)
    exact absurd h2 (probNNReal_ne_zero_of_point _ _ (A₁, A₂) (by exact ⟨rfl, rfl⟩) hp)

/-- Proposition 4.8 of TR26-179: the conditioning event has positive probability whenever the
advice vectors are supported on `E` and `β < 1`. -/
theorem probNNReal_inAdviceEvent_ne_zero (E : Tripled ι) (q₁ q₂ : ℕ) {β : NNReal} (hβ : β < 1)
    (A₁ : Fin q₁ → F2Vec ι) (h₁ : ∀ t, A₁ t ∈ coordSubspace E.carrier) :
    (outerJoint E q₁ q₂ β hβ.le).probNNReal (InAdviceEvent q₂ A₁) ≠ 0 := by
  classical
  rw [outerJoint, FDist.probNNReal_bind]
  intro hzero
  rw [Finset.sum_eq_zero_iff] at hzero
  have h := hzero E.carrier (Finset.mem_univ _)
  rcases mul_eq_zero.1 h with h1 | h2
  · exact thin_carrier_ne_zero E hβ h1
  · rw [FDist.probNNReal_map_preimage] at h2
    have hp : ((FDist.iid (uniformCoord E.carrier) q₁).prod
        (FDist.iid (uniformCoord E.carrier) q₂)).p
          (A₁, (fun _ => 0 : Fin q₂ → F2Vec ι)) ≠ 0 := by
      rw [FDist.prod_apply]
      refine mul_ne_zero (iid_uniformCoord_carrier_ne_zero E A₁ h₁) ?_
      exact iid_uniformCoord_carrier_ne_zero E _ fun _ => Submodule.zero_mem _
    exact absurd h2 (probNNReal_ne_zero_of_point _ _
      (A₁, (fun _ => 0 : Fin q₂ → F2Vec ι)) (by exact rfl) hp)

/-! ## Proposition 4.7 -/

omit [Fintype ι] in
/-- A triple of `E` survives a thinning entirely exactly when its thinning choice is `none`.
(This is where the disjointness of the triples of a tripled set is used.) -/
theorem triple_subset_thinSet_iff (E : Tripled ι) (c : Fin E.numTriples → Option (Fin 3))
    (i : Fin E.numTriples) : E.triple i ⊆ thinSet E c ↔ c i = none := by
  constructor
  · intro h
    rcases hc : c i with _ | j
    · rfl
    · exfalso
      obtain ⟨j', hj'⟩ : ∃ j' : Fin 3, j' ≠ j := exists_ne j
      have hmem : E.vert i j' ∈ thinSet E c := h (Tripled.mem_triple i j')
      obtain ⟨i', -, hmem'⟩ := Finset.mem_biUnion.1 hmem
      rcases hc' : c i' with _ | j₂
      · rw [hc'] at hmem'
        obtain ⟨j₃, hj₃⟩ := Tripled.mem_triple_iff.1 hmem'
        have := E.vert_injective (a₁ := (i', j₃)) (a₂ := (i, j')) hj₃
        have hii : i' = i := congrArg Prod.fst this
        rw [hii] at hc'
        exact absurd (hc'.symm.trans hc) (by simp)
      · rw [hc'] at hmem'
        have hveq : E.vert i j' = E.vert i' j₂ := by simpa using hmem'
        have := E.vert_injective (a₁ := (i, j')) (a₂ := (i', j₂)) hveq
        have hii : i = i' := congrArg Prod.fst this
        have hjj : j' = j₂ := by
          subst hii
          exact congrArg Prod.snd this
        subst hii
        rw [hc'] at hc
        exact hj' (hjj.trans (Option.some.inj hc))
  · intro hc
    exact thinSet_none E c hc

omit [Fintype ι] in
/-- Which vertices of a triple survive a thinning (Definition 4.4). -/
theorem mem_thinSet_vert_iff (E : Tripled ι) (c : Fin E.numTriples → Option (Fin 3))
    (i : Fin E.numTriples) (j : Fin 3) :
    E.vert i j ∈ thinSet E c ↔ (c i = none ∨ c i = some j) := by
  constructor
  · intro hmem
    obtain ⟨i', -, hmem'⟩ := Finset.mem_biUnion.1 hmem
    rcases hc' : c i' with _ | j₂
    · rw [hc'] at hmem'
      obtain ⟨j₃, hj₃⟩ := Tripled.mem_triple_iff.1 hmem'
      have h := E.vert_injective (a₁ := (i', j₃)) (a₂ := (i, j)) hj₃
      have hii : i' = i := congrArg Prod.fst h
      rw [hii] at hc'
      exact Or.inl hc'
    · rw [hc'] at hmem'
      have hveq : E.vert i j = E.vert i' j₂ := by simpa using hmem'
      have h := E.vert_injective (a₁ := (i, j)) (a₂ := (i', j₂)) hveq
      have hii : i = i' := congrArg Prod.fst h
      have hjj : j = j₂ := congrArg Prod.snd h
      exact Or.inr (by rw [hii, hc', hjj])
  · rintro (hc | hc)
    · exact thinSet_none E c hc (Tripled.mem_triple i j)
    · exact thinSet_some E c hc

omit [Fintype ι] in
/-- Different thinning choices give different thinned sets, so the pushforward along `thinSet E`
loses no information (Definition 4.4). -/
theorem thinSet_injective (E : Tripled ι) : Function.Injective (thinSet E) := by
  intro c c' h
  funext i
  rcases hc : c i with _ | j
  · have hsub : E.triple i ⊆ thinSet E c := (triple_subset_thinSet_iff E c i).2 hc
    rw [h] at hsub
    exact ((triple_subset_thinSet_iff E c' i).1 hsub).symm
  · have hmem : E.vert i j ∈ thinSet E c := (mem_thinSet_vert_iff E c i j).2 (Or.inr hc)
    rw [h] at hmem
    rcases (mem_thinSet_vert_iff E c' i j).1 hmem with h1 | h1
    · exfalso
      have hsub : E.triple i ⊆ thinSet E c' := (triple_subset_thinSet_iff E c' i).2 h1
      rw [← h] at hsub
      have hnone := (triple_subset_thinSet_iff E c i).1 hsub
      rw [hc] at hnone
      simp at hnone
    · exact h1.symm

/-- The number of vertices of a triple kept by a thinning choice: all three, or just one. -/
def triCard : Option (Fin 3) → ℕ
  | none => 3
  | some _ => 1

omit [Fintype ι] in
/-- The size of a thinned set splits over the triples (Definition 4.4). -/
theorem card_thinSet (E : Tripled ι) (c : Fin E.numTriples → Option (Fin 3)) :
    (thinSet E c).card = ∑ i, triCard (c i) := by
  classical
  have hsub : ∀ i : Fin E.numTriples,
      (match c i with | none => E.triple i | some j => ({E.vert i j} : Finset ι))
        ⊆ E.triple i := by
    intro i
    rcases hc : c i with _ | j <;> simp [hc]
  rw [thinSet, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rcases hc : c i with _ | j <;> simp [hc, triCard]
  · intro i _ i' _ hne
    exact Finset.disjoint_of_subset_left (hsub i)
      (Finset.disjoint_of_subset_right (hsub i') (Tripled.triple_disjoint hne))

/-- The per-triple form of "the fixed advice is supported inside the thinned set": either the
whole triple survives, or the advice reads at most the surviving vertex.  This is the condition
that makes `triWeight` vanish in the proof of Proposition 4.7. -/
def TriKept (Pi : Finset (Fin 3)) : Option (Fin 3) → Prop
  | none => True
  | some j => Pi ⊆ {j}

instance (Pi : Finset (Fin 3)) : DecidablePred (TriKept Pi) := fun o =>
  match o with
  | none => inferInstanceAs (Decidable True)
  | some j => inferInstanceAs (Decidable (Pi ⊆ {j}))

theorem supportedIn_iff_vecSupport_subset {S : Finset ι} {x : F2Vec ι} :
    SupportedIn S x ↔ vecSupport x ⊆ S := by
  constructor
  · intro h v hv
    by_contra hvS
    exact (by simpa [vecSupport] using hv : x v ≠ 0) (h v hvS)
  · intro h v hv
    by_contra hx
    exact hv (h (by simp [vecSupport, hx]))

theorem forall_supportedIn_iff {S : Finset ι} {m : ℕ} {A : Fin m → F2Vec ι} :
    (∀ t, SupportedIn S (A t)) ↔ famSupport A ⊆ S := by
  rw [famSupport, Finset.biUnion_subset]
  constructor
  · intro h t _
    exact supportedIn_iff_vecSupport_subset.1 (h t)
  · intro h t
    exact supportedIn_iff_vecSupport_subset.2 (h t (Finset.mem_univ t))

/-- Point (d) of the factorization: "the advice support `P` survives the thinning" is the
conjunction over triples of the per-triple conditions `TriKept Pᵢ`. -/
theorem subset_thinSet_iff (E : Tripled ι) {P : Finset ι} (hP : P ⊆ E.carrier)
    (c : Fin E.numTriples → Option (Fin 3)) :
    P ⊆ thinSet E c ↔ ∀ i, TriKept (tripleSupport E P i) (c i) := by
  constructor
  · intro h i
    rcases hc : c i with _ | j
    · trivial
    · refine Finset.subset_iff.2 fun j' hj' => ?_
      have hv : E.vert i j' ∈ P := by simpa [tripleSupport] using hj'
      rcases (mem_thinSet_vert_iff E c i j').1 (h hv) with h1 | h1
      · rw [hc] at h1; exact absurd h1 (by simp)
      · rw [hc] at h1
        have : j' = j := (Option.some.inj h1).symm
        simp [this]
  · intro h v hv
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hP hv)
    have hj : p.2 ∈ tripleSupport E P p.1 := by simpa [tripleSupport] using hv
    rcases hc : c p.1 with _ | j
    · exact (mem_thinSet_vert_iff E c p.1 p.2).2 (Or.inl hc)
    · have hk := h p.1
      rw [hc] at hk
      have hpj : p.2 = j := by simpa using hk hj
      exact (mem_thinSet_vert_iff E c p.1 p.2).2 (Or.inr (by rw [hc, hpj]))

/-! ### The weight identity

The per-triple scalars of Appendix C.1: `triWeight` is the unnormalized conditional weight
rescaled by `2^{3q}`, and the next three lemmas are the rescaling arithmetic. -/

theorem inv_pow_three (q : ℕ) : (((2 : NNReal) ^ 3)⁻¹) ^ q = ((2 : NNReal) ^ (3 * q))⁻¹ := by
  rw [inv_pow, ← pow_mul]

theorem inv_pow_one' (q : ℕ) : (((2 : NNReal) ^ 1)⁻¹) ^ q = ((2 : NNReal) ^ q)⁻¹ := by
  rw [inv_pow, ← pow_mul, one_mul]

theorem inv_pow_three_mul_four (q : ℕ) :
    ((2 : NNReal) ^ (3 * q))⁻¹ * (4 : NNReal) ^ q = ((2 : NNReal) ^ q)⁻¹ := by
  have h4 : (4 : NNReal) ^ q = (2 : NNReal) ^ (2 * q) := by
    rw [show (4 : NNReal) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, show 3 * q = q + 2 * q by ring, pow_add, mul_inv, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]

/-- The per-triple weight identity of Appendix C.1: prior weight times likelihood contribution
times the support indicator is `2^{-3q}` times `triWeight`.  The same constant `2^{-3q}` appears
for all three values of the thinning choice, which is why normalizing `triWeight` gives the
conditional law. -/
theorem thinChoice_mul_pow_eq (q : ℕ) {β : NNReal} (hβ : β ≤ 1) (Pi : Finset (Fin 3))
    (o : Option (Fin 3)) :
    (thinChoice β hβ).p o * (if TriKept Pi o then (((2 : NNReal) ^ triCard o)⁻¹) ^ q else 0)
      = ((2 : NNReal) ^ (3 * q))⁻¹ * triWeight q β Pi o := by
  cases o with
  | none =>
      show (1 - β) * (if True then (((2 : NNReal) ^ 3)⁻¹) ^ q else 0)
        = ((2 : NNReal) ^ (3 * q))⁻¹ * (1 - β)
      rw [if_pos trivial, inv_pow_three, mul_comm]
  | some j =>
      by_cases hj : Pi ⊆ {j}
      · show (β / 3) * (if Pi ⊆ {j} then (((2 : NNReal) ^ 1)⁻¹) ^ q else 0)
          = ((2 : NNReal) ^ (3 * q))⁻¹ * (if Pi ⊆ {j} then 4 ^ q * β / 3 else 0)
        rw [if_pos hj, if_pos hj, inv_pow_one', ← mul_div_assoc, ← mul_assoc,
          inv_pow_three_mul_four, mul_comm ((2 : NNReal) ^ q)⁻¹ β, mul_div_right_comm]
      · show (β / 3) * (if Pi ⊆ {j} then (((2 : NNReal) ^ 1)⁻¹) ^ q else 0)
          = ((2 : NNReal) ^ (3 * q))⁻¹ * (if Pi ⊆ {j} then 4 ^ q * β / 3 else 0)
        rw [if_neg hj, if_neg hj, mul_zero, mul_zero]

theorem prod_ite_zero_of_forall {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → NNReal) :
    (∏ a, if p a then f a else 0) = if ∀ a, p a then ∏ a, f a else 0 := by
  by_cases h : ∀ a, p a
  · rw [if_pos h]
    exact Finset.prod_congr rfl fun a _ => if_pos (h a)
  · rw [if_neg h]
    push_neg at h
    obtain ⟨a, ha⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

/-- Definition 4.4 of TR26-179: the prior weight of a thinning choice is a product over the
triples, and `thinSet` is injective, so the law of the thinned set is the pushforward of a
product law. -/
theorem thin_apply_thinSet (E : Tripled ι) {β : NNReal} (hβ : β ≤ 1)
    (c : Fin E.numTriples → Option (Fin 3)) :
    (thin β hβ E).p (thinSet E c) = ∏ i, (thinChoice β hβ).p (c i) := by
  classical
  rw [thin, FDist.map_apply, FDist.probNNReal, Finset.sum_eq_single c]
  · rw [if_pos rfl, thinChoices, FDist.iid_apply_pointwise]
  · intro c' _ hc'
    exact if_neg fun hce => hc' (thinSet_injective E hce)
  · intro h
    exact absurd (Finset.mem_univ c) h

theorem thin_apply_eq_zero (E : Tripled ι) {β : NNReal} (hβ : β ≤ 1) {T : Finset ι}
    (hT : ∀ c, thinSet E c ≠ T) : (thin β hβ E).p T = 0 := by
  classical
  rw [thin, FDist.map_apply, FDist.probNNReal]
  exact Finset.sum_eq_zero fun c _ => if_neg (hT c)

theorem mem_famSupport_iff {m : ℕ} {A : Fin m → F2Vec ι} {v : ι} :
    v ∈ famSupport A ↔ ∃ t, A t v ≠ 0 := by
  simp [famSupport, vecSupport]

/-- The likelihood of a tuple of advice vectors, in terms of the support of the whole tuple. -/
theorem iid_uniformCoord_apply' (S : Finset ι) (q : ℕ) (A : Fin q → F2Vec ι) :
    (FDist.iid (uniformCoord S) q).p A
      = if famSupport A ⊆ S then (((2 : NNReal) ^ S.card)⁻¹) ^ q else 0 := by
  rw [iid_uniformCoord_apply]
  exact if_congr forall_supportedIn_iff rfl rfl

/-- The joint likelihood of the two advice tuples of Definition 4.5. -/
theorem iid_uniformCoord_mul (S : Finset ι) (q₁ q₂ : ℕ) (A₁ : Fin q₁ → F2Vec ι)
    (A₂ : Fin q₂ → F2Vec ι) :
    (FDist.iid (uniformCoord S) q₁).p A₁ * (FDist.iid (uniformCoord S) q₂).p A₂
      = if adviceSupport A₁ A₂ ⊆ S then (((2 : NNReal) ^ S.card)⁻¹) ^ (q₁ + q₂) else 0 := by
  rw [iid_uniformCoord_apply', iid_uniformCoord_apply', adviceSupport]
  by_cases h1 : famSupport A₁ ⊆ S
  · by_cases h2 : famSupport A₂ ⊆ S
    · rw [if_pos h1, if_pos h2, if_pos (Finset.union_subset h1 h2), ← pow_add]
    · rw [if_pos h1, if_neg h2, if_neg fun h => h2 (Finset.union_subset_iff.1 h).2, mul_zero]
  · rw [if_neg h1, if_neg fun h => h1 (Finset.union_subset_iff.1 h).1, zero_mul]

/-- Points (b), (c) and (d) of the factorization: the likelihood factor of a thinning splits over
the triples. -/
theorem pow_card_thinSet_eq_prod (E : Tripled ι) (q : ℕ) {Q : Finset ι} (hQ : Q ⊆ E.carrier)
    (c : Fin E.numTriples → Option (Fin 3)) :
    (if Q ⊆ thinSet E c then (((2 : NNReal) ^ (thinSet E c).card)⁻¹) ^ q else 0)
      = ∏ i, (if TriKept (tripleSupport E Q i) (c i)
          then (((2 : NNReal) ^ triCard (c i))⁻¹) ^ q else 0) := by
  classical
  by_cases h : ∀ i, TriKept (tripleSupport E Q i) (c i)
  · rw [if_pos ((subset_thinSet_iff E hQ c).2 h), prod_ite_zero_of_forall, if_pos h,
      card_thinSet, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
  · rw [if_neg fun hh => h ((subset_thinSet_iff E hQ c).1 hh), prod_ite_zero_of_forall, if_neg h]

/-- **The factorization of Appendix C.1.**  The unnormalized conditional weight of a thinning
choice `c` — prior weight times the likelihood `2^{-q|E'|}·[P ⊆ E']` of advice with support `P`
under `E' = thinSet E c` — is `2^{-3qk}` times the product over triples of `triWeight`.  The same
constant appears for every `c`, which is why normalizing `triWeight` per triple gives the
conditional law. -/
theorem thin_mul_pow_eq (E : Tripled ι) (q : ℕ) {β : NNReal} (hβ : β ≤ 1) {P : Finset ι}
    (hP : P ⊆ E.carrier) (c : Fin E.numTriples → Option (Fin 3)) :
    (thin β hβ E).p (thinSet E c)
        * (if P ⊆ thinSet E c then (((2 : NNReal) ^ (thinSet E c).card)⁻¹) ^ q else 0)
      = (((2 : NNReal) ^ (3 * q))⁻¹) ^ E.numTriples
        * ∏ i, triWeight q β (tripleSupport E P i) (c i) := by
  classical
  rw [thin_apply_thinSet, pow_card_thinSet_eq_prod E q hP c, ← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
    thinChoice_mul_pow_eq q hβ (tripleSupport E P i) (c i)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The factorization for the two advice tuples of Definition 4.5 (Proposition 4.7). -/
theorem thin_mul_likelihood_eq (E : Tripled ι) (q₁ q₂ : ℕ) {β : NNReal} (hβ : β ≤ 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (hP : adviceSupport A₁ A₂ ⊆ E.carrier) (c : Fin E.numTriples → Option (Fin 3)) :
    (thin β hβ E).p (thinSet E c)
        * ((FDist.iid (uniformCoord (thinSet E c)) q₁).p A₁
          * (FDist.iid (uniformCoord (thinSet E c)) q₂).p A₂)
      = (((2 : NNReal) ^ (3 * (q₁ + q₂)))⁻¹) ^ E.numTriples
        * ∏ i, triWeight (q₁ + q₂) β (tripleSupport E (adviceSupport A₁ A₂) i) (c i) := by
  rw [iid_uniformCoord_mul]
  exact thin_mul_pow_eq E (q₁ + q₂) hβ hP c

/-- The factorization for a single advice tuple (Proposition 4.8, where only `A_in` is fixed). -/
theorem thin_mul_likelihood_single (E : Tripled ι) (q : ℕ) {β : NNReal} (hβ : β ≤ 1)
    (A : Fin q → F2Vec ι) (hP : famSupport A ⊆ E.carrier)
    (c : Fin E.numTriples → Option (Fin 3)) :
    (thin β hβ E).p (thinSet E c) * (FDist.iid (uniformCoord (thinSet E c)) q).p A
      = (((2 : NNReal) ^ (3 * q))⁻¹) ^ E.numTriples
        * ∏ i, triWeight q β (tripleSupport E (famSupport A) i) (c i) := by
  rw [iid_uniformCoord_apply']
  exact thin_mul_pow_eq E q hβ hP c

/-- Only the sets in the range of `thinSet E` matter, and `thinSet E` is injective, so a sum over
thinnings is a sum over thinning choices. -/
theorem sum_over_thinSets (E : Tripled ι) (f : Finset ι → NNReal)
    (hf : ∀ S, (∀ c, thinSet E c ≠ S) → f S = 0) :
    ∑ S, f S = ∑ c, f (thinSet E c) := by
  classical
  have himg : ∑ S ∈ Finset.univ.image (thinSet E), f S = ∑ S, f S :=
    Finset.sum_subset (Finset.subset_univ _) fun S _ hS =>
      hf S fun c hc => hS (Finset.mem_image.2 ⟨c, Finset.mem_univ c, hc⟩)
  rw [← himg, Finset.sum_image fun c _ c' _ h => thinSet_injective E h]

/-- Definition 4.5 of TR26-179: conditioning `𝒥_out` on the advice weights each thinning `S` by
the likelihood that the uniform draws on `𝔽₂^S` produce exactly that advice. -/
theorem outerJoint_probNNReal_advice_and (E : Tripled ι) (q₁ q₂ : ℕ) {β : NNReal} (hβ : β ≤ 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι) (Q : Finset ι → Prop) [DecidablePred Q] :
    (outerJoint E q₁ q₂ β hβ).probNNReal (fun x => AdviceEvent A₁ A₂ x ∧ Q x.1)
      = ∑ S, (if Q S then (thin β hβ E).p S * ((FDist.iid (uniformCoord S) q₁).p A₁
          * (FDist.iid (uniformCoord S) q₂).p A₂) else 0) := by
  classical
  rw [outerJoint, FDist.probNNReal_bind]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [FDist.probNNReal_map_preimage, FDist.probNNReal]
  by_cases hQ : Q S
  · rw [if_pos hQ, Finset.sum_eq_single (A₁, A₂)]
    · rw [if_pos (show AdviceEvent A₁ A₂ (S, (A₁, A₂).1, (A₁, A₂).2)
          ∧ Q (S, (A₁, A₂).1, (A₁, A₂).2).1 from ⟨⟨rfl, rfl⟩, hQ⟩), FDist.prod_apply]
    · intro A _ hA
      refine if_neg ?_
      rintro ⟨⟨h1, h2⟩, -⟩
      exact hA (Prod.ext h1 h2)
    · intro h
      exact absurd (Finset.mem_univ (A₁, A₂)) h
  · rw [if_neg hQ, mul_eq_zero]
    exact Or.inr (Finset.sum_eq_zero fun A _ => if_neg fun h => hQ h.2)

theorem outerJoint_probNNReal_adviceEvent (E : Tripled ι) (q₁ q₂ : ℕ) {β : NNReal} (hβ : β ≤ 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι) :
    (outerJoint E q₁ q₂ β hβ).probNNReal (AdviceEvent A₁ A₂)
      = ∑ S, (thin β hβ E).p S * ((FDist.iid (uniformCoord S) q₁).p A₁
          * (FDist.iid (uniformCoord S) q₂).p A₂) := by
  classical
  have h := outerJoint_probNNReal_advice_and E q₁ q₂ hβ A₁ A₂ (fun _ => True)
  simp only [if_pos trivial] at h
  rw [← h]
  exact FDist.probNNReal_congr _ fun x => ⟨fun hx => ⟨hx, trivial⟩, fun hx => hx.1⟩

theorem outerJoint_probNNReal_adviceEvent_and_fst (E : Tripled ι) (q₁ q₂ : ℕ) {β : NNReal}
    (hβ : β ≤ 1) (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι) (T : Finset ι) :
    (outerJoint E q₁ q₂ β hβ).probNNReal (fun x => AdviceEvent A₁ A₂ x ∧ x.1 = T)
      = (thin β hβ E).p T * ((FDist.iid (uniformCoord T) q₁).p A₁
          * (FDist.iid (uniformCoord T) q₂).p A₂) := by
  classical
  rw [outerJoint_probNNReal_advice_and E q₁ q₂ hβ A₁ A₂ (fun S => S = T),
    Finset.sum_eq_single T]
  · rw [if_pos rfl]
  · intro S _ hS
    exact if_neg hS
  · intro h
    exact absurd (Finset.mem_univ T) h

/-- If the fixed advice can be produced at all, its support lies inside `E`.  (Appendix C.1 takes
`A₁, A₂ ∈ (𝔽₂^E)^{q}` as given; in the ambient encoding this is what conditioning forces.) -/
theorem adviceSupport_subset_carrier (E : Tripled ι) (q₁ q₂ : ℕ) {β : NNReal} (hβ : β ≤ 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ).probNNReal (AdviceEvent A₁ A₂) ≠ 0) :
    adviceSupport A₁ A₂ ⊆ E.carrier := by
  classical
  by_contra hPno
  refine hpos ?_
  rw [outerJoint_probNNReal_adviceEvent]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : ∃ c, thinSet E c = S
  · obtain ⟨c, rfl⟩ := hS
    have hsub : ¬ adviceSupport A₁ A₂ ⊆ thinSet E c :=
      fun h => hPno (h.trans (thinSet_subset_carrier E c))
    by_cases h1 : ∀ t, SupportedIn (thinSet E c) (A₁ t)
    · have h2 : ¬ ∀ t, SupportedIn (thinSet E c) (A₂ t) := fun h2 =>
        hsub (Finset.union_subset (forall_supportedIn_iff.1 h1) (forall_supportedIn_iff.1 h2))
      rw [iid_uniformCoord_apply (S := thinSet E c) (q := q₂), if_neg h2, mul_zero, mul_zero]
    · rw [iid_uniformCoord_apply (S := thinSet E c) (q := q₁), if_neg h1, zero_mul, mul_zero]
  · push_neg at hS
    rw [thin_apply_eq_zero E hβ hS, zero_mul]

/-- Definition 4.5 of TR26-179, conditioning on `A_in` only (Proposition 4.8): each thinning `S`
is weighted by the likelihood that the first `q₁` uniform draws on `𝔽₂^S` produce `A₁`. -/
theorem outerJoint_probNNReal_inAdviceEvent (E : Tripled ι) (q₁ q₂ : ℕ) {β : NNReal}
    (hβ : β ≤ 1) (A₁ : Fin q₁ → F2Vec ι) :
    (outerJoint E q₁ q₂ β hβ).probNNReal (InAdviceEvent q₂ A₁)
      = ∑ S, (thin β hβ E).p S * (FDist.iid (uniformCoord S) q₁).p A₁ := by
  classical
  have key : ∀ S : Finset ι,
      (((FDist.iid (uniformCoord S) q₁).prod (FDist.iid (uniformCoord S) q₂)).map
        (fun A => (S, A.1, A.2))).probNNReal (InAdviceEvent q₂ A₁)
        = (FDist.iid (uniformCoord S) q₁).p A₁ := by
    intro S
    rw [FDist.probNNReal_map_preimage]
    have h1 := FDist.probNNReal_prod_fst_event (FDist.iid (uniformCoord S) q₁)
      (FDist.iid (uniformCoord S) q₂) (fun a : Fin q₁ → F2Vec ι => a = A₁)
    have h2 : (FDist.iid (uniformCoord S) q₁).probNNReal (fun a => a = A₁)
        = (FDist.iid (uniformCoord S) q₁).p A₁ := by
      rw [FDist.probNNReal]
      simp
    rw [h2] at h1
    rw [← h1]
    exact FDist.probNNReal_congr _ fun _ => Iff.rfl
  rw [outerJoint, FDist.probNNReal_bind]
  exact Finset.sum_congr rfl fun S _ => by rw [key S]

/-- The numerator of Proposition 4.8's conditional law: fixing both `A_in = A₁` and `A_mid = A`
is the event of Proposition 4.7 for the pair `(A₁, A)`. -/
theorem outerJoint_probNNReal_inAdvice_and_mid (E : Tripled ι) (q₁ q₂ : ℕ) {β : NNReal}
    (hβ : β ≤ 1) (A₁ : Fin q₁ → F2Vec ι) (A : Fin q₂ → F2Vec ι) :
    (outerJoint E q₁ q₂ β hβ).probNNReal (fun x => InAdviceEvent q₂ A₁ x ∧ x.2.2 = A)
      = ∑ S, (thin β hβ E).p S * ((FDist.iid (uniformCoord S) q₁).p A₁
          * (FDist.iid (uniformCoord S) q₂).p A) := by
  rw [← outerJoint_probNNReal_adviceEvent E q₁ q₂ hβ A₁ A]
  exact FDist.probNNReal_congr _ fun _ => Iff.rfl

/-- Proposition 4.8's conditioning event forces the support of `A₁` to lie inside `E`. -/
theorem famSupport_subset_carrier_of_inAdvice (E : Tripled ι) (q₁ q₂ : ℕ) {β : NNReal}
    (hβ : β ≤ 1) (A₁ : Fin q₁ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ).probNNReal (InAdviceEvent q₂ A₁) ≠ 0) :
    famSupport A₁ ⊆ E.carrier := by
  classical
  by_contra hPno
  refine hpos ?_
  rw [outerJoint_probNNReal_inAdviceEvent]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : ∃ c, thinSet E c = S
  · obtain ⟨c, rfl⟩ := hS
    have hnot : ¬ famSupport A₁ ⊆ thinSet E c :=
      fun h => hPno (h.trans (thinSet_subset_carrier E c))
    rw [iid_uniformCoord_apply', if_neg hnot, mul_zero]
  · push_neg at hS
    rw [thin_apply_eq_zero E hβ hS, zero_mul]

/-- **Proposition 4.7 of TR26-179, part (a).**  Conditioned on `{A_in = A₁} ∩ {A_mid = A₂}`, the
marginal law of `E'` is independent over the triples of `E`: it is the pushforward along
`thinSet E` of the product over the triples of the per-triple laws `triDist` of Appendix C.1. -/
theorem condSet_eq_map_pi_triDist (E : Tripled ι) {β : NNReal} (hβ : β < 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ.le).probNNReal (AdviceEvent A₁ A₂) ≠ 0) :
    (((outerJoint E q₁ q₂ β hβ.le).cond (AdviceEvent A₁ A₂) hpos).map Prod.fst)
      = (FDist.pi fun i : Fin E.numTriples =>
          triDist (q₁ + q₂) β hβ (tripleSupport E (adviceSupport A₁ A₂) i)).map (thinSet E) := by
  classical
  set P := adviceSupport A₁ A₂ with hPdef
  set q := q₁ + q₂ with hqdef
  set C : NNReal := (((2 : NNReal) ^ (3 * q))⁻¹) ^ E.numTriples with hCdef
  have hC : C ≠ 0 := by rw [hCdef]; positivity
  have hP : P ⊆ E.carrier := adviceSupport_subset_carrier E q₁ q₂ hβ.le A₁ A₂ hpos
  set W : Finset ι → NNReal := fun S => (thin β hβ.le E).p S
    * ((FDist.iid (uniformCoord S) q₁).p A₁ * (FDist.iid (uniformCoord S) q₂).p A₂) with hWdef
  set w : (Fin E.numTriples → Option (Fin 3)) → NNReal := fun c =>
    ∏ i, triWeight q β (tripleSupport E P i) (c i) with hwdef
  have hWc : ∀ c, W (thinSet E c) = C * w c := fun c =>
    thin_mul_likelihood_eq E q₁ q₂ hβ.le A₁ A₂ hP c
  have hWzero : ∀ S, (∀ c, thinSet E c ≠ S) → W S = 0 := by
    intro S hS
    rw [hWdef]
    simp only
    rw [thin_apply_eq_zero E hβ.le hS, zero_mul]
  have hden : (outerJoint E q₁ q₂ β hβ.le).probNNReal (AdviceEvent A₁ A₂)
      = C * ∏ i, triMass q β (tripleSupport E P i) := by
    rw [outerJoint_probNNReal_adviceEvent]
    have himg : ∑ S ∈ Finset.univ.image (thinSet E), W S = ∑ S, W S := by
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
      refine hWzero S fun c hc => hS ?_
      exact Finset.mem_image.2 ⟨c, Finset.mem_univ c, hc⟩
    rw [← himg, Finset.sum_image (fun c _ c' _ h => thinSet_injective E h)]
    simp only [hWc]
    rw [← Finset.mul_sum]
    congr 1
    rw [hwdef]
    exact (Fintype.prod_sum fun (i : Fin E.numTriples) (o : Option (Fin 3)) =>
      triWeight q β (tripleSupport E P i) o).symm
  refine FDist.ext fun T => ?_
  rw [FDist.map_apply, FDist.cond_probNNReal_eq, FDist.map_apply,
    outerJoint_probNNReal_adviceEvent_and_fst, hden, FDist.probNNReal]
  simp only [FDist.pi_apply, triDist_apply]
  by_cases hT : ∃ c, thinSet E c = T
  · obtain ⟨c₀, rfl⟩ := hT
    rw [show (thin β hβ.le E).p (thinSet E c₀)
        * ((FDist.iid (uniformCoord (thinSet E c₀)) q₁).p A₁
          * (FDist.iid (uniformCoord (thinSet E c₀)) q₂).p A₂) = C * w c₀ from hWc c₀]
    rw [Finset.sum_eq_single c₀]
    · rw [if_pos rfl, mul_div_mul_left _ _ hC, hwdef, Finset.prod_div_distrib]
    · intro c _ hc
      exact if_neg fun h => hc (thinSet_injective E h)
    · intro h
      exact absurd (Finset.mem_univ c₀) h
  · push_neg at hT
    rw [thin_apply_eq_zero E hβ.le hT, zero_mul, zero_div]
    exact (Finset.sum_eq_zero fun c _ => if_neg (hT c)).symm

/-- **Proposition 4.7 of TR26-179, part (b).**  Conditioned on `{A_in = A₁} ∩ {A_mid = A₂}`, each
triple of `E` is entirely included in `E'` with probability at least `1 - 4^{q₁+q₂} β`. -/
theorem one_sub_le_prob_triple_subset (E : Tripled ι) {β : NNReal} (hβ : β < 1)
    (A₁ : Fin q₁ → F2Vec ι) (A₂ : Fin q₂ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ.le).probNNReal (AdviceEvent A₁ A₂) ≠ 0)
    (i : Fin E.numTriples) :
    1 - (4 : ℝ) ^ (q₁ + q₂) * β
      ≤ (((outerJoint E q₁ q₂ β hβ.le).cond (AdviceEvent A₁ A₂) hpos).map Prod.fst).prob
          (fun S => E.triple i ⊆ S) := by
  classical
  set κ : Fin E.numTriples → FDist (Option (Fin 3)) := fun i =>
    triDist (q₁ + q₂) β hβ (tripleSupport E (adviceSupport A₁ A₂) i) with hκ
  rw [condSet_eq_map_pi_triDist E hβ A₁ A₂ hpos, FDist.prob_map_preimage, FDist.prob]
  have hprob : (FDist.pi κ).probNNReal (fun c => E.triple i ⊆ thinSet E c) = (κ i).p none := by
    unfold FDist.probNNReal
    rw [← FDist.pi_fiber_sum κ i none]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : c i = none
    · simp [(triple_subset_thinSet_iff E c i).2 h, h, FDist.pi]
    · have h2 : ¬ (E.triple i ⊆ thinSet E c) :=
        fun hh => h ((triple_subset_thinSet_iff E c i).1 hh)
      simp [h2, h]
  rw [hprob, hκ]
  exact one_sub_le_coe_triDist_none _ hβ _

/-! ## Proposition 4.8, Step 1: the per-triple law of the middle advice

Following Step 1 of the proof of Proposition 4.8 in Appendix C.1, the three rows of the middle
advice at the `i`-th triple are distributed according to a mixture `𝒟⁽ⁱ⁾` of the uniform `𝒟₀` on
`(𝔽₂^{q₂})³` with the three degenerate distributions `𝒟ⱼ` supported on the `j`-th row.  Since the
mixture weights are precisely the per-triple thinning law `triDist` of Proposition 4.7 (at `q₁`,
because Proposition 4.8 conditions only on `A_in`), we *define* `𝒟⁽ⁱ⁾` as the corresponding
`bind`; this makes all three cases of Appendix C.1 one formula. -/

/-- Step 1 of the proof of Proposition 4.8 of TR26-179: `𝒟₀`, the uniform distribution on the
`3 × q₂` block of bits attached to one triple. -/
def blockUniform (q₂ : ℕ) : FDist (Fin 3 → Fin q₂ → ZMod 2) :=
  FDist.uniform (Fin 3 → Fin q₂ → ZMod 2)

/-- Step 1 of the proof of Proposition 4.8 of TR26-179: `𝒟ⱼ`, the uniform distribution on those
blocks whose rows other than the `j`-th vanish. -/
def blockDegenerate (q₂ : ℕ) (j : Fin 3) : FDist (Fin 3 → Fin q₂ → ZMod 2) :=
  (FDist.uniform (Fin q₂ → ZMod 2)).map
    fun x => Function.update (fun _ => (0 : Fin q₂ → ZMod 2)) j x

theorem card_blockType (q₂ : ℕ) :
    Fintype.card (Fin 3 → Fin q₂ → ZMod 2) = (2 ^ q₂) ^ 3 := by
  simp [ZMod.card]

theorem card_rowType (q₂ : ℕ) : Fintype.card (Fin q₂ → ZMod 2) = 2 ^ q₂ := by
  simp [ZMod.card]

@[simp] theorem blockUniform_apply (q₂ : ℕ) (X : Fin 3 → Fin q₂ → ZMod 2) :
    (blockUniform q₂).p X = (((2 : NNReal) ^ q₂) ^ 3)⁻¹ := by
  rw [blockUniform, FDist.uniform_apply, card_blockType]
  norm_cast

theorem blockUniform_pos (q₂ : ℕ) (X : Fin 3 → Fin q₂ → ZMod 2) :
    0 < ((blockUniform q₂).p X : ℝ) := by
  rw [blockUniform_apply]
  have h : (0 : NNReal) < (((2 : NNReal) ^ q₂) ^ 3)⁻¹ := by positivity
  exact_mod_cast h

/-- The degenerate block distributions `𝒟ⱼ` have density at most `2^{2q₂} = 4^{q₂}` relative to
the uniform `𝒟₀`.  This is the only quantitative input to Equation (C.3). -/
theorem blockDegenerate_le (q₂ : ℕ) (j : Fin 3) (X : Fin 3 → Fin q₂ → ZMod 2) :
    (blockDegenerate q₂ j).p X ≤ 4 ^ q₂ * (blockUniform q₂).p X := by
  classical
  have hinj : Function.Injective
      (fun x : Fin q₂ → ZMod 2 => Function.update (fun _ => (0 : Fin q₂ → ZMod 2)) j x) := by
    intro x y h
    simpa using congrFun h j
  have hcard : (Finset.univ.filter fun x : Fin q₂ → ZMod 2 =>
      (Function.update (fun _ => (0 : Fin q₂ → ZMod 2)) j x) = X).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact hinj (ha.2.trans hb.2.symm)
  have hval : (blockDegenerate q₂ j).p X
      ≤ ((Fintype.card (Fin q₂ → ZMod 2) : NNReal))⁻¹ := by
    rw [blockDegenerate, FDist.map_apply, FDist.probNNReal]
    simp only [FDist.uniform_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (by positivity) ?_
    exact_mod_cast hcard
  refine hval.trans (le_of_eq ?_)
  rw [card_rowType, blockUniform_apply]
  have h2 : ((2 : NNReal) ^ q₂) ≠ 0 := by positivity
  have h4 : (4 : NNReal) ^ q₂ = ((2 : NNReal) ^ q₂) ^ 2 := by
    rw [← pow_mul, mul_comm q₂ 2, pow_mul]
    norm_num
  rw [h4, show (((2 : NNReal) ^ q₂) ^ 3) = ((2 : NNReal) ^ q₂) ^ 2 * (2 : NNReal) ^ q₂ by ring,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h2), one_mul]
  norm_cast

/-- The point masses of `𝒟ⱼ`: uniform on the `2^{q₂}` blocks whose rows other than the `j`-th
vanish. -/
theorem blockDegenerate_apply (q₂ : ℕ) (j : Fin 3) (X : Fin 3 → Fin q₂ → ZMod 2) :
    (blockDegenerate q₂ j).p X
      = if ∀ j', j' ≠ j → X j' = 0 then ((2 : NNReal) ^ q₂)⁻¹ else 0 := by
  classical
  rw [blockDegenerate, FDist.map_apply, FDist.probNNReal]
  simp only [FDist.uniform_apply, card_rowType, Nat.cast_pow, Nat.cast_ofNat]
  by_cases h : ∀ j', j' ≠ j → X j' = 0
  · rw [if_pos h, Finset.sum_eq_single (X j)]
    · refine if_pos ?_
      funext j'
      by_cases hj : j' = j
      · subst hj; simp
      · simp [Function.update_of_ne hj, h j' hj]
    · intro x _ hx
      refine if_neg fun hc => hx ?_
      have := congrFun hc j
      simpa using this
    · intro hm
      exact absurd (Finset.mem_univ (X j)) hm
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => if_neg fun hc => h fun j' hj' => ?_
    rw [← hc]
    simp [Function.update_of_ne hj']

/-- Step 1 of the proof of Proposition 4.8 of TR26-179: the kernel sending a thinning choice at a
triple to the law of that triple's three rows of middle advice. -/
def blockKernel (q₂ : ℕ) : Option (Fin 3) → FDist (Fin 3 → Fin q₂ → ZMod 2)
  | none => blockUniform q₂
  | some j => blockDegenerate q₂ j

/-- Step 1 of the proof of Proposition 4.8 of TR26-179: the mixture `𝒟⁽ⁱ⁾`.  Cases (1), (2), (3)
of the appendix (`|Pᵢ| ≥ 2`, `Pᵢ = {j}`, `Pᵢ = ∅`) are the three possible thinning laws
`triDist q₁ β Pi`, so all three are covered by this single `bind`. -/
def blockDist (q₁ q₂ : ℕ) (β : NNReal) (hβ : β < 1) (Pi : Finset (Fin 3)) :
    FDist (Fin 3 → Fin q₂ → ZMod 2) :=
  (triDist q₁ β hβ Pi).bind (blockKernel q₂)

/-- **Equation (C.3) of TR26-179**, in the division-free form used by the Hellinger tensorization
bound: `|𝒟⁽ⁱ⁾(X) - 𝒟₀(X)| ≤ 2^{2q₁+2q₂} β · 𝒟₀(X)`.

The proof is the appendix's: the mixture weight on the degenerate components is
`1 - 𝒟⁽ⁱ⁾(keep the whole triple) ≤ 4^{q₁} β` by Proposition 4.7, and each degenerate component
has density at most `4^{q₂}` relative to `𝒟₀`. -/
theorem abs_coe_blockDist_sub_le (q₁ q₂ : ℕ) {β : NNReal} (hβ : β < 1) (Pi : Finset (Fin 3))
    (X : Fin 3 → Fin q₂ → ZMod 2) :
    |((blockDist q₁ q₂ β hβ Pi).p X : ℝ) - ((blockUniform q₂).p X : ℝ)|
      ≤ (4 : ℝ) ^ (q₁ + q₂) * β * ((blockUniform q₂).p X : ℝ) := by
  classical
  set u : ℝ := ((blockUniform q₂).p X : ℝ) with hu
  have hu0 : 0 ≤ u := NNReal.coe_nonneg _
  set P0 : ℝ := (((triDist q₁ β hβ Pi).p none : NNReal) : ℝ) with hP0def
  set pj : Fin 3 → ℝ := fun j => (((triDist q₁ β hβ Pi).p (some j) : NNReal) : ℝ) with hpjdef
  set S : ℝ := ∑ j : Fin 3, pj j with hSdef
  have hpj0 : ∀ j, 0 ≤ pj j := fun j => NNReal.coe_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hpj0 j
  have hsum : P0 + S = 1 := by
    have h := congrArg (fun z : NNReal => (z : ℝ)) (triDist q₁ β hβ Pi).mass_one
    rw [NNReal.coe_sum] at h
    rw [Fintype.sum_option] at h
    simpa [hP0def, hpjdef, hSdef] using h
  have hB : ((blockDist q₁ q₂ β hβ Pi).p X : ℝ)
      = P0 * u + ∑ j : Fin 3, pj j * (((blockDegenerate q₂ j).p X : NNReal) : ℝ) := by
    rw [blockDist, FDist.bind_apply, NNReal.coe_sum, Fintype.sum_option]
    simp [blockKernel, hP0def, hpjdef, hu]
  have hD0 : ∀ j, 0 ≤ (((blockDegenerate q₂ j).p X : NNReal) : ℝ) :=
    fun j => NNReal.coe_nonneg _
  have hD1 : ∀ j, (((blockDegenerate q₂ j).p X : NNReal) : ℝ) ≤ (4 : ℝ) ^ q₂ * u := by
    intro j
    have h2 := blockDegenerate_le q₂ j X
    have h3 : (((blockDegenerate q₂ j).p X : NNReal) : ℝ)
        ≤ (((4 : NNReal) ^ q₂ * (blockUniform q₂).p X : NNReal) : ℝ) := by
      exact_mod_cast h2
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat] at h3
    exact h3
  set T : ℝ := ∑ j : Fin 3, pj j * (((blockDegenerate q₂ j).p X : NNReal) : ℝ) with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => mul_nonneg (hpj0 j) (hD0 j)
  have hT1 : T ≤ S * ((4 : ℝ) ^ q₂ * u) := by
    rw [hTdef, hSdef, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hD1 j) (hpj0 j)
  have hSle : S ≤ (4 : ℝ) ^ q₁ * β := by
    have := one_sub_le_coe_triDist_none q₁ hβ Pi
    rw [← hP0def] at this
    linarith
  have hθ : (4 : ℝ) ^ (q₁ + q₂) * β = (4 : ℝ) ^ q₁ * ((4 : ℝ) ^ q₂ * β) := by
    rw [pow_add]; ring
  have h4q2 : (1 : ℝ) ≤ (4 : ℝ) ^ q₂ := one_le_four_pow q₂
  have hβ0 : (0 : ℝ) ≤ (β : ℝ) := NNReal.coe_nonneg _
  have h4q1 : (0 : ℝ) ≤ (4 : ℝ) ^ q₁ := by positivity
  have e1 : S * u ≤ (4 : ℝ) ^ (q₁ + q₂) * β * u := by
    have hstep : S * u ≤ ((4 : ℝ) ^ q₁ * β) * u := mul_le_mul_of_nonneg_right hSle hu0
    have hstep2 : ((4 : ℝ) ^ q₁ * β) * u ≤ (4 : ℝ) ^ (q₁ + q₂) * β * u := by
      rw [hθ]
      nlinarith [mul_nonneg (mul_nonneg h4q1 hβ0) hu0]
    linarith
  have e2 : S * ((4 : ℝ) ^ q₂ * u) ≤ (4 : ℝ) ^ (q₁ + q₂) * β * u := by
    have hstep : S * ((4 : ℝ) ^ q₂ * u) ≤ ((4 : ℝ) ^ q₁ * β) * ((4 : ℝ) ^ q₂ * u) :=
      mul_le_mul_of_nonneg_right hSle (by positivity)
    have heq : ((4 : ℝ) ^ q₁ * β) * ((4 : ℝ) ^ q₂ * u) = (4 : ℝ) ^ (q₁ + q₂) * β * u := by
      rw [pow_add]; ring
    linarith [heq ▸ hstep]
  have hSu : 0 ≤ S * u := mul_nonneg hS0 hu0
  have hkey : ((blockDist q₁ q₂ β hβ Pi).p X : ℝ) - u = T - S * u := by
    rw [hB]; linear_combination u * hsum
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [hkey]; linarith
  · rw [hkey]; linarith

/-! ## Proposition 4.8 -/

namespace Tripled

/-- Definition 4.1 of TR26-179: a tripled set is indexed by `Triples(E) × [3]`. -/
def vertEquiv (E : Tripled ι) : Fin E.numTriples × Fin 3 ≃ {v // v ∈ E.carrier} :=
  Equiv.ofBijective (fun p => ⟨E.vert p.1 p.2, Tripled.mem_carrier p.1 p.2⟩) (by
    constructor
    · intro p p' h
      exact E.vert_injective (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨p, rfl⟩)

end Tripled

/-- Step 1 of the proof of Proposition 4.8 of TR26-179 together with Remark 4.6: read the `k`
per-triple `3 × q₂` blocks of bits as the `q₂` columns of a `|E| × q₂` matrix, i.e. as `q₂`
vectors of `𝔽₂^E` viewed inside the ambient `𝔽₂^ι`. -/
def assembleAdvice (E : Tripled ι) (q₂ : ℕ)
    (X : Fin E.numTriples → Fin 3 → Fin q₂ → ZMod 2) : Fin q₂ → F2Vec ι :=
  fun t v =>
    if h : v ∈ E.carrier then
      X (E.vertEquiv.symm ⟨v, h⟩).1 (E.vertEquiv.symm ⟨v, h⟩).2 t
    else 0

@[simp] theorem vertEquiv_symm_vert (E : Tripled ι) (i : Fin E.numTriples) (j : Fin 3)
    (h : E.vert i j ∈ E.carrier) : E.vertEquiv.symm ⟨E.vert i j, h⟩ = (i, j) := by
  apply E.vertEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

@[simp] theorem assembleAdvice_vert (E : Tripled ι) (q₂ : ℕ)
    (X : Fin E.numTriples → Fin 3 → Fin q₂ → ZMod 2) (t : Fin q₂) (i : Fin E.numTriples)
    (j : Fin 3) : assembleAdvice E q₂ X t (E.vert i j) = X i j t := by
  simp only [assembleAdvice, dif_pos (Tripled.mem_carrier i j),
    vertEquiv_symm_vert E i j (Tripled.mem_carrier i j)]

theorem assembleAdvice_injective (E : Tripled ι) (q₂ : ℕ) :
    Function.Injective (assembleAdvice E q₂) := by
  intro X Y h
  funext i j t
  have := congrFun (congrFun h t) (E.vert i j)
  rwa [assembleAdvice_vert, assembleAdvice_vert] at this

theorem supportedIn_assembleAdvice (E : Tripled ι) (q₂ : ℕ)
    (X : Fin E.numTriples → Fin 3 → Fin q₂ → ZMod 2) (t : Fin q₂) :
    SupportedIn E.carrier (assembleAdvice E q₂ X t) := by
  intro v hv
  simp [assembleAdvice, hv]

/-- Every tuple of vectors supported on `E` is assembled from a unique family of per-triple
blocks; this is Remark 4.6 read in the coordinates of Step 1 of Proposition 4.8. -/
theorem exists_assembleAdvice (E : Tripled ι) (q₂ : ℕ) (A : Fin q₂ → F2Vec ι)
    (hA : ∀ t, SupportedIn E.carrier (A t)) :
    ∃ X, assembleAdvice E q₂ X = A := by
  refine ⟨fun i j t => A t (E.vert i j), ?_⟩
  funext t v
  by_cases hv : v ∈ E.carrier
  · have hval : E.vert (E.vertEquiv.symm ⟨v, hv⟩).1 (E.vertEquiv.symm ⟨v, hv⟩).2 = v :=
      congrArg Subtype.val (E.vertEquiv.apply_symm_apply ⟨v, hv⟩)
    simp only [assembleAdvice, dif_pos hv, hval]
  · simp only [assembleAdvice, dif_neg hv]
    exact (hA t v hv).symm

/-- Step 1 of Proposition 4.8: the `3 × q₂` block of advice bits attached to the `i`-th triple.
This is the inverse of `assembleAdvice` on tuples supported on `E`. -/
def blockOf (E : Tripled ι) (q₂ : ℕ) (A : Fin q₂ → F2Vec ι) :
    Fin E.numTriples → Fin 3 → Fin q₂ → ZMod 2 := fun i j t => A t (E.vert i j)

theorem assembleAdvice_blockOf (E : Tripled ι) (q₂ : ℕ) (A : Fin q₂ → F2Vec ι)
    (hA : ∀ t, SupportedIn E.carrier (A t)) : assembleAdvice E q₂ (blockOf E q₂ A) = A := by
  funext t v
  by_cases hv : v ∈ E.carrier
  · have hval : E.vert (E.vertEquiv.symm ⟨v, hv⟩).1 (E.vertEquiv.symm ⟨v, hv⟩).2 = v :=
      congrArg Subtype.val (E.vertEquiv.apply_symm_apply ⟨v, hv⟩)
    simp only [assembleAdvice, blockOf, dif_pos hv, hval]
  · simp only [assembleAdvice, blockOf, dif_neg hv]
    exact (hA t v hv).symm

/-- The main computation of Step 1 of Proposition 4.8: on the block of the `i`-th triple, the
kernel `blockKernel` gives exactly the likelihood factor that the thinning choice contributes.
For a choice `some j` it is `2^{-q₂}` precisely when the advice reads no vertex of the triple
other than the surviving one, i.e. precisely when `TriKept` holds. -/
theorem blockKernel_apply_blockOf (E : Tripled ι) (q₂ : ℕ) (A : Fin q₂ → F2Vec ι)
    (i : Fin E.numTriples) (o : Option (Fin 3)) :
    (blockKernel q₂ o).p (blockOf E q₂ A i)
      = if TriKept (tripleSupport E (famSupport A) i) o
        then (((2 : NNReal) ^ triCard o)⁻¹) ^ q₂ else 0 := by
  classical
  cases o with
  | none =>
      show (blockUniform q₂).p (blockOf E q₂ A i)
        = if True then (((2 : NNReal) ^ 3)⁻¹) ^ q₂ else 0
      rw [if_pos trivial, blockUniform_apply, inv_pow_three, ← pow_mul, Nat.mul_comm]
  | some j =>
      show (blockDegenerate q₂ j).p (blockOf E q₂ A i)
        = if tripleSupport E (famSupport A) i ⊆ {j} then (((2 : NNReal) ^ 1)⁻¹) ^ q₂ else 0
      rw [blockDegenerate_apply, inv_pow_one']
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        refine Finset.subset_iff.2 fun j' hj' => ?_
        by_contra hne
        have hj'mem : E.vert i j' ∈ famSupport A := by simpa [tripleSupport] using hj'
        obtain ⟨t, ht⟩ := mem_famSupport_iff.1 hj'mem
        exact ht (congrFun (h j' (by simpa using hne)) t)
      · intro h j' hj'
        funext t
        by_contra ht
        have hmem : E.vert i j' ∈ famSupport A := mem_famSupport_iff.2 ⟨t, ht⟩
        have : j' ∈ tripleSupport E (famSupport A) i := by simpa [tripleSupport] using hmem
        exact hj' (by simpa using h this)

/-- `2^{-3q₂}` per triple over `k` triples is `2^{-3k}` per advice vector over `q₂` vectors. -/
theorem inv_pow_block_eq (k q : ℕ) :
    ((((2 : NNReal) ^ q) ^ 3)⁻¹) ^ k = (((2 : NNReal) ^ (3 * k))⁻¹) ^ q := by
  rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1
  ring

/-- **Proposition 4.8 of TR26-179, Step 1 (reference distribution).**  The uniform distribution
on `(𝔽₂^E)^{q₂}` is the image under `assembleAdvice` of the independent product of the uniform
block distributions `𝒟₀`.  Both sides are uniform on the `2^{|E| q₂}`-element set of tuples
supported on `E`; `assembleAdvice` is the bijection between the two coordinate systems. -/
theorem iid_uniformCoord_eq_map_pi_blockUniform (E : Tripled ι) (q₂ : ℕ) :
    FDist.iid (uniformCoord E.carrier) q₂
      = (FDist.pi fun _ : Fin E.numTriples => blockUniform q₂).map (assembleAdvice E q₂) := by
  classical
  refine FDist.ext fun A => ?_
  rw [iid_uniformCoord_apply, FDist.map_apply, FDist.probNNReal]
  simp only [FDist.pi_apply, blockUniform_apply]
  by_cases hA : ∀ t, SupportedIn E.carrier (A t)
  · rw [if_pos hA]
    obtain ⟨X₀, hX₀⟩ := exists_assembleAdvice E q₂ A hA
    rw [Finset.sum_eq_single X₀]
    · rw [if_pos hX₀, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Tripled.card_carrier]
      exact (inv_pow_block_eq E.numTriples q₂).symm
    · intro X _ hX
      refine if_neg fun hc => hX (assembleAdvice_injective E q₂ ?_)
      rw [hc, hX₀]
    · intro h
      exact absurd (Finset.mem_univ X₀) h
  · rw [if_neg hA]
    refine (Finset.sum_eq_zero fun X _ => ?_).symm
    refine if_neg fun hc => hA fun t => ?_
    rw [← hc]
    exact supportedIn_assembleAdvice E q₂ X t

/-- **Proposition 4.8 of TR26-179, Step 1.**  Conditioned on `{A_in = A₁}`, the middle advice
`A_mid` is the image under `assembleAdvice` of the independent product over the triples of the
mixtures `𝒟⁽ⁱ⁾` of Appendix C.1.

The proof is the factorization of Proposition 4.7 run with `q = q₁`: the unnormalized conditional
weight of a thinning choice `c` is `2^{-3q₁k} ∏ᵢ triWeight`, and the extra likelihood factor
contributed by `A_mid = A` splits over the triples as exactly `blockKernel`. -/
theorem condMid_eq_map_pi_blockDist (E : Tripled ι) {β : NNReal} (hβ : β < 1)
    (A₁ : Fin q₁ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ.le).probNNReal (InAdviceEvent q₂ A₁) ≠ 0) :
    (((outerJoint E q₁ q₂ β hβ.le).cond (InAdviceEvent q₂ A₁) hpos).map fun x => x.2.2)
      = (FDist.pi fun i : Fin E.numTriples =>
          blockDist q₁ q₂ β hβ (tripleSupport E (famSupport A₁) i)).map (assembleAdvice E q₂) := by
  classical
  set P := famSupport A₁ with hPdef
  set C : NNReal := (((2 : NNReal) ^ (3 * q₁))⁻¹) ^ E.numTriples with hCdef
  have hC : C ≠ 0 := by rw [hCdef]; positivity
  have hP : P ⊆ E.carrier := famSupport_subset_carrier_of_inAdvice E q₁ q₂ hβ.le A₁ hpos
  have hden : (outerJoint E q₁ q₂ β hβ.le).probNNReal (InAdviceEvent q₂ A₁)
      = C * ∏ i, triMass q₁ β (tripleSupport E P i) := by
    have hz : ∀ S, (∀ c, thinSet E c ≠ S) →
        (thin β hβ.le E).p S * (FDist.iid (uniformCoord S) q₁).p A₁ = 0 := by
      intro S hS
      rw [thin_apply_eq_zero E hβ.le hS, zero_mul]
    rw [outerJoint_probNNReal_inAdviceEvent, sum_over_thinSets E _ hz]
    simp only [thin_mul_likelihood_single E q₁ hβ.le A₁ hP]
    rw [← Finset.mul_sum]
    congr 1
    exact (Fintype.prod_sum fun (i : Fin E.numTriples) (o : Option (Fin 3)) =>
      triWeight q₁ β (tripleSupport E P i) o).symm
  refine FDist.ext fun A => ?_
  rw [FDist.map_apply, FDist.cond_probNNReal_eq, FDist.map_apply, hden,
    outerJoint_probNNReal_inAdvice_and_mid, FDist.probNNReal]
  simp only [FDist.pi_apply]
  by_cases hA : ∀ t, SupportedIn E.carrier (A t)
  · have hQ : famSupport A ⊆ E.carrier := forall_supportedIn_iff.1 hA
    have hper : ∀ c : Fin E.numTriples → Option (Fin 3),
        (thin β hβ.le E).p (thinSet E c) * ((FDist.iid (uniformCoord (thinSet E c)) q₁).p A₁
            * (FDist.iid (uniformCoord (thinSet E c)) q₂).p A)
          = C * ∏ i, (triWeight q₁ β (tripleSupport E P i) (c i)
              * (if TriKept (tripleSupport E (famSupport A) i) (c i)
                  then (((2 : NNReal) ^ triCard (c i))⁻¹) ^ q₂ else 0)) := by
      intro c
      rw [← mul_assoc, thin_mul_likelihood_single E q₁ hβ.le A₁ hP c,
        iid_uniformCoord_apply', pow_card_thinSet_eq_prod E q₂ hQ c, mul_assoc,
        ← Finset.prod_mul_distrib]
    have hz : ∀ S, (∀ c, thinSet E c ≠ S) →
        (thin β hβ.le E).p S * ((FDist.iid (uniformCoord S) q₁).p A₁
          * (FDist.iid (uniformCoord S) q₂).p A) = 0 := by
      intro S hS
      rw [thin_apply_eq_zero E hβ.le hS, zero_mul]
    rw [sum_over_thinSets E _ hz]
    simp only [hper]
    rw [← Finset.mul_sum]
    rw [show (∑ c : Fin E.numTriples → Option (Fin 3),
          ∏ i, (triWeight q₁ β (tripleSupport E P i) (c i)
            * (if TriKept (tripleSupport E (famSupport A) i) (c i)
                then (((2 : NNReal) ^ triCard (c i))⁻¹) ^ q₂ else 0)))
        = ∏ i, ∑ o : Option (Fin 3), (triWeight q₁ β (tripleSupport E P i) o
            * (if TriKept (tripleSupport E (famSupport A) i) o
                then (((2 : NNReal) ^ triCard o)⁻¹) ^ q₂ else 0)) from
      (Fintype.prod_sum fun (i : Fin E.numTriples) (o : Option (Fin 3)) =>
        triWeight q₁ β (tripleSupport E P i) o
          * (if TriKept (tripleSupport E (famSupport A) i) o
              then (((2 : NNReal) ^ triCard o)⁻¹) ^ q₂ else 0)).symm]
    rw [mul_div_mul_left _ _ hC, ← Finset.prod_div_distrib]
    rw [Finset.sum_eq_single (blockOf E q₂ A)]
    · rw [if_pos (assembleAdvice_blockOf E q₂ A hA)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [blockDist, FDist.bind_apply]
      simp only [triDist_apply, blockKernel_apply_blockOf]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun o _ => (div_mul_eq_mul_div _ _ _).symm
    · intro X _ hX
      refine if_neg fun hc => hX (assembleAdvice_injective E q₂ ?_)
      rw [hc, assembleAdvice_blockOf E q₂ A hA]
    · intro h
      exact absurd (Finset.mem_univ (blockOf E q₂ A)) h
  · have hnum : (∑ S, (thin β hβ.le E).p S * ((FDist.iid (uniformCoord S) q₁).p A₁
        * (FDist.iid (uniformCoord S) q₂).p A)) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : ∃ c, thinSet E c = S
      · obtain ⟨c, rfl⟩ := hS
        have hnotsub : ¬ famSupport A ⊆ thinSet E c := fun h =>
          hA (forall_supportedIn_iff.2 (h.trans (thinSet_subset_carrier E c)))
        rw [iid_uniformCoord_apply' (S := thinSet E c) (q := q₂), if_neg hnotsub, mul_zero,
          mul_zero]
      · push_neg at hS
        rw [thin_apply_eq_zero E hβ.le hS, zero_mul]
    rw [hnum, zero_div]
    refine (Finset.sum_eq_zero fun X _ => if_neg fun hc => hA fun t => ?_).symm
    rw [← hc]
    exact supportedIn_assembleAdvice E q₂ X t

theorem fdistPi_eq_pi {k : ℕ} (ν : Fin k → FDist (Fin 3 → Fin q₂ → ZMod 2)) :
    FourToOne.fdistPi ν = FDist.pi ν := rfl

/-- **Proposition 4.8 of TR26-179.**  Conditioned on `{A_in = A₁}`, the marginal distribution of
`A_mid` (lifted to the ambient `𝔽₂^E` as in Remark 4.6) has total variation distance at most
`4^{q₁+q₂} β √(|E|/3)` from the uniform distribution on `(𝔽₂^E)^{q₂}`.

The proof is Appendix C.1: Step 1 (`condMid_eq_map_pi_blockDist`) describes the conditional law
as a product over the `k = |E|/3` triples, Equation (C.3) (`abs_coe_blockDist_sub_le`) bounds the
per-coordinate density ratio by `θ = 2^{2q₁+2q₂} β`, and Step 2 is the Hellinger tensorization
and Cauchy-Schwarz bound `Hardness.FourToOne.tv_fdistPi_le_theta_mul_sqrt_card`.

The hypothesis `hθ : 4^{q₁+q₂} β ≤ 1` is the `θ ≤ 1` hypothesis of that bound.  The paper does
not state it because its parameter regime (`β = o(1/√|E|)`) makes it automatic; when `θ > 1` the
conclusion is anyway trivial for `|E| ≥ 3`, since `FDist.tv ≤ 1` always. -/
theorem tv_condMid_le (E : Tripled ι) {β : NNReal} (hβ : β < 1) (A₁ : Fin q₁ → F2Vec ι)
    (hpos : (outerJoint E q₁ q₂ β hβ.le).probNNReal (InAdviceEvent q₂ A₁) ≠ 0)
    (hθ : (4 : ℝ) ^ (q₁ + q₂) * β ≤ 1) :
    FDist.tv
        (((outerJoint E q₁ q₂ β hβ.le).cond (InAdviceEvent q₂ A₁) hpos).map fun x => x.2.2)
        (FDist.iid (uniformCoord E.carrier) q₂)
      ≤ (4 : ℝ) ^ (q₁ + q₂) * β * Real.sqrt ((E.carrier.card : ℝ) / 3) := by
  classical
  rw [condMid_eq_map_pi_blockDist E hβ A₁ hpos, iid_uniformCoord_eq_map_pi_blockUniform E q₂]
  refine le_trans (FDist.tv_map_le _ _ _) ?_
  rw [← fdistPi_eq_pi, ← fdistPi_eq_pi]
  have hmain := FourToOne.tv_fdistPi_le_theta_mul_sqrt_card
    (fun i : Fin E.numTriples => blockDist q₁ q₂ β hβ (tripleSupport E (famSupport A₁) i))
    (fun _ : Fin E.numTriples => blockUniform q₂)
    ((4 : ℝ) ^ (q₁ + q₂) * β) (by positivity) hθ
    (fun i X => abs_coe_blockDist_sub_le q₁ q₂ hβ _ X)
  refine hmain.trans (le_of_eq ?_)
  congr 1
  rw [Fintype.card_fin, Tripled.card_carrier]
  push_cast
  congr 1
  ring

end

end Hardness.FourToOne.Outer
