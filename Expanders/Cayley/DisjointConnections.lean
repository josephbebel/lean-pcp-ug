import Expanders.Cayley.Rectangles
import PCP.BGHSV04.Claim85.AGHP

/-!
# An explicit family of pairwise disjoint small-bias connection sets

The blow-up in `UniqueGames.DKKMS.Applications.QuasirandomBlowup` needs, in one finite
abelian group `G`, a family of **pairwise disjoint** connection sets whose sizes are prescribed
multiples of a common block size, each of them `λ`-biased with `λ` arbitrarily small.  This file
builds them explicitly.

## The construction

Work in `G = Fin 3 → F` for a finite field `F` with `q` elements.  The block is the
Alon–Goldreich–Håstad–Peralta (AGHP, "Simple constructions of almost k-wise independent random
variables") curve with a nonzero scale,

  `curveSet F := { (b, a b, a² b) : a ∈ F, b ≠ 0 }`,

of size exactly `q (q - 1)` (the first two coordinates recover `b` and then `a`).  Its character
sums are small: for a nonzero additive character `ψ` of `G`,
`|∑_{s ∈ curveSet} ψ s| ≤ 3 q`, because `∑_{a,b ∈ F} ψ (b · P(a))` counts the roots of the
degree-`< 3` polynomial `P` attached to `ψ` (this is
`PCP.BGHSV04.finiteFieldSmallBias_polynomialEvaluation`), and the `b = 0` row contributes exactly
`q`.  So the *relative* bias is `3 q / (q (q-1)) = 3 / (q - 1)`, arbitrarily small.

Disjoint copies come from **translation**: `|∑_{s ∈ curveSet + g} ψ s| = |∑_{s ∈ curveSet} ψ s|`
for every `g`, since `ψ (s + g) = ψ s · ψ g` and `|ψ g| = 1`.  Translating by vectors supported on
the *last* coordinate keeps the copies disjoint, because two elements of `curveSet` agreeing in
coordinates `0` and `1` are equal.  So the `q` translates indexed by distinct `c : F` are
pairwise disjoint, and no greedy or counting argument is needed.  The connection set `blockSet C`
is the union of the translates indexed by `C`; disjoint index sets, which exist in any prescribed
sizes summing to at most `q` (`exists_disjoint_families`), give disjoint connection sets.
-/

namespace Expanders.Cayley

open scoped BigOperators
open PCP.BGHSV04 PCP.BSVW03 PCP.BGHSV04 PCP.BGHSV04
open PCP

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The AGHP curve point `(b, a b, a² b)`. -/
def curve (a b : F) : Fin 3 → F := polynomialEvaluationDirection (m := 3) a b

omit [Fintype F] [DecidableEq F] in
theorem curve_apply (a b : F) (i : Fin 3) : curve a b i = a ^ (i : ℕ) * b := rfl

omit [Fintype F] [DecidableEq F] in
theorem curve_zero (a : F) : curve a (0 : F) = 0 := by
  funext i
  simp [curve_apply]

omit [Fintype F] [DecidableEq F] in
/-- The first two coordinates of a curve point determine its parameters, provided the scale is
nonzero. -/
theorem curve_inj {a b a' b' : F} (hb : b ≠ 0)
    (h0 : curve a b 0 = curve a' b' 0) (h1 : curve a b 1 = curve a' b' 1) :
    a = a' ∧ b = b' := by
  have hb0 : curve a b 0 = b := by simp [curve_apply]
  have hb0' : curve a' b' 0 = b' := by simp [curve_apply]
  have hbb : b = b' := by rw [← hb0, ← hb0', h0]
  have hb1 : curve a b 1 = a * b := by simp [curve_apply]
  have hb1' : curve a' b' 1 = a' * b' := by simp [curve_apply]
  rw [hb1, hb1', ← hbb] at h1
  exact ⟨mul_right_cancel₀ hb h1, hbb⟩

/-- The block: the AGHP curve with nonzero scale. -/
def curveSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (Fin 3 → F) :=
  (((Finset.univ : Finset F) ×ˢ ((Finset.univ : Finset F).erase 0)).image
    (fun ab : F × F => curve ab.1 ab.2))

theorem mem_curveSet_iff (s : Fin 3 → F) :
    s ∈ curveSet F ↔ ∃ a : F, ∃ b : F, b ≠ 0 ∧ curve a b = s := by
  classical
  simp only [curveSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_erase, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hb, _⟩, hs⟩; exact ⟨a, b, hb, hs⟩
  · rintro ⟨a, b, hb, hs⟩; exact ⟨a, b, ⟨hb, trivial⟩, hs⟩

/-- Two block elements agreeing in the first two coordinates are equal. -/
theorem curveSet_eq_of_two_coords {s s' : Fin 3 → F} (hs : s ∈ curveSet F)
    (hs' : s' ∈ curveSet F) (h0 : s 0 = s' 0) (h1 : s 1 = s' 1) : s = s' := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_curveSet_iff s).mp hs
  obtain ⟨a', b', _, rfl⟩ := (mem_curveSet_iff s').mp hs'
  obtain ⟨rfl, rfl⟩ := curve_inj hb h0 h1
  rfl

theorem curveSet_injOn :
    Set.InjOn (fun ab : F × F => curve ab.1 ab.2)
      (((Finset.univ : Finset F) ×ˢ ((Finset.univ : Finset F).erase 0)) : Finset (F × F)) := by
  classical
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
  have hb : b ≠ 0 :=
    (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_coe.mp hab)).2).1
  obtain ⟨rfl, rfl⟩ := curve_inj hb (congrFun h 0) (congrFun h 1)
  rfl

theorem card_curveSet : (curveSet F).card = Fintype.card F * (Fintype.card F - 1) := by
  classical
  rw [curveSet, Finset.card_image_of_injOn curveSet_injOn, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

theorem curveSet_nonempty : (curveSet F).Nonempty := by
  refine ⟨curve 0 1, (mem_curveSet_iff _).mpr ⟨0, 1, one_ne_zero, rfl⟩⟩

/-! ## The character sum of the block -/

/-- The AGHP family over `F × F` is `2/q`-biased in `Fin 3 → F`. -/
theorem curve_family_bias (ψ : AddChar (Fin 3 → F) ℂ) (hψ : ψ ≠ 0) :
    ‖complexAvg (fun ab : F × F => ψ (curve ab.1 ab.2))‖ ≤ 2 / (Fintype.card F : ℝ) := by
  have hb : finiteFieldSmallBias (m := 3) (Y := F × F)
      (fun ab : F × F => polynomialEvaluationDirection ab.1 ab.2)
      (((3 : ℕ) - 1 : ℝ) / Fintype.card F) :=
    finiteFieldSmallBias_polynomialEvaluation (m := 3) (le_refl _)
  have h := bias_of_finiteFieldSmallBias (F := F) (Y := F × F)
    (fun ab : F × F => polynomialEvaluationDirection ab.1 ab.2) hb ψ hψ
  calc ‖complexAvg (fun ab : F × F => ψ (curve ab.1 ab.2))‖
      ≤ (((3 : ℕ) : ℝ) - 1) / (Fintype.card F : ℝ) := h
    _ = 2 / (Fintype.card F : ℝ) := by norm_num

/-- **The block is `3q`-biased in absolute terms**: every nontrivial additive character of
`Fin 3 → F` sums to at most `3 q` on `curveSet F`. -/
theorem curveSet_charSum_le (ψ : AddChar (Fin 3 → F) ℂ) (hψ : ψ ≠ 0) :
    ‖∑ s ∈ curveSet F, ψ s‖ ≤ 3 * (Fintype.card F : ℝ) := by
  classical
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  -- rewrite the sum over the image as a sum over the index set
  have himg : ∑ s ∈ curveSet F, ψ s
      = ∑ ab ∈ ((Finset.univ : Finset F) ×ˢ ((Finset.univ : Finset F).erase 0)),
          ψ (curve ab.1 ab.2) := by
    rw [curveSet, Finset.sum_image]
    intro x hx y hy hxy
    exact curveSet_injOn hx hy hxy
  -- the full square minus the `b = 0` row
  have hfull : ∑ ab : F × F, ψ (curve ab.1 ab.2)
      = (∑ ab ∈ ((Finset.univ : Finset F) ×ˢ ((Finset.univ : Finset F).erase 0)),
          ψ (curve ab.1 ab.2)) + (Fintype.card F : ℂ) := by
    have hsplit : (Finset.univ : Finset (F × F))
        = ((Finset.univ : Finset F) ×ˢ ((Finset.univ : Finset F).erase 0))
            ∪ ((Finset.univ : Finset F) ×ˢ ({0} : Finset F)) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, Finset.mem_erase,
        Finset.mem_singleton, true_and]
      by_cases h : p.2 = 0 <;> simp [h]
    have hdisj : Disjoint ((Finset.univ : Finset F) ×ˢ ((Finset.univ : Finset F).erase 0))
        ((Finset.univ : Finset F) ×ˢ ({0} : Finset F)) := by
      rw [Finset.disjoint_left]
      rintro p hp hp'
      have h1 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
      have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp hp').2
      exact h1 h2
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    rw [Finset.product_singleton]
    rw [Finset.sum_map]
    simp [curve_zero]
  have havg : complexAvg (fun ab : F × F => ψ (curve ab.1 ab.2))
      = (∑ ab : F × F, ψ (curve ab.1 ab.2)) / ((Fintype.card F : ℂ) * (Fintype.card F : ℂ)) := by
    unfold complexAvg
    rw [Fintype.card_prod, Nat.cast_mul]
  have hqc : ((Fintype.card F : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := F))
  have hsum : ∑ s ∈ curveSet F, ψ s
      = complexAvg (fun ab : F × F => ψ (curve ab.1 ab.2)) *
          ((Fintype.card F : ℂ) * (Fintype.card F : ℂ)) - (Fintype.card F : ℂ) := by
    rw [havg, div_mul_cancel₀ _ (mul_ne_zero hqc hqc), himg, hfull]
    ring
  rw [hsum]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have hb := curve_family_bias ψ hψ
  have hstep : ‖complexAvg (fun ab : F × F => ψ (curve ab.1 ab.2))‖ *
      ((Fintype.card F : ℝ) * (Fintype.card F : ℝ))
      ≤ (2 / (Fintype.card F : ℝ)) * ((Fintype.card F : ℝ) * (Fintype.card F : ℝ)) :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  have heq : (2 / (Fintype.card F : ℝ)) * ((Fintype.card F : ℝ) * (Fintype.card F : ℝ))
      = 2 * (Fintype.card F : ℝ) := by
    field_simp
  linarith

/-! ## Disjoint translates of the block -/

/-- The translation vector supported on the last coordinate. -/
def lastShift (c : F) : Fin 3 → F := fun i => if i = 2 then c else 0

omit [Fintype F] [DecidableEq F] in
theorem lastShift_zero (c : F) : lastShift c 0 = 0 := by
  simp [lastShift]

omit [Fintype F] [DecidableEq F] in
theorem lastShift_one (c : F) : lastShift c 1 = 0 := by
  simp [lastShift]

omit [Fintype F] [DecidableEq F] in
theorem lastShift_injective : Function.Injective (lastShift (F := F)) := by
  intro c c' h
  have := congrFun h 2
  simpa [lastShift] using this

/-- The block translated by `lastShift c`. -/
def shiftedCurveSet (c : F) : Finset (Fin 3 → F) :=
  (curveSet F).image (fun s => s + lastShift c)

theorem mem_shiftedCurveSet_iff (c : F) (x : Fin 3 → F) :
    x ∈ shiftedCurveSet c ↔ ∃ s ∈ curveSet F, s + lastShift c = x := by
  rw [shiftedCurveSet, Finset.mem_image]

theorem card_shiftedCurveSet (c : F) :
    (shiftedCurveSet c).card = (curveSet F).card := by
  refine Finset.card_image_of_injective _ ?_
  intro s s' h
  exact add_right_cancel h

theorem shiftedCurveSet_nonempty (c : F) : (shiftedCurveSet c).Nonempty := by
  obtain ⟨s, hs⟩ := curveSet_nonempty (F := F)
  exact ⟨s + lastShift c, (mem_shiftedCurveSet_iff c _).mpr ⟨s, hs, rfl⟩⟩

/-- **Distinct shifts give disjoint blocks.**  Two block elements that agree in coordinates `0`
and `1` are equal, and `lastShift` only moves coordinate `2`. -/
theorem disjoint_shiftedCurveSet {c c' : F} (h : c ≠ c') :
    Disjoint (shiftedCurveSet (F := F) c) (shiftedCurveSet (F := F) c') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨s, hs, rfl⟩ := (mem_shiftedCurveSet_iff c x).mp hx
  obtain ⟨s', hs', hxx⟩ := (mem_shiftedCurveSet_iff c' _).mp hx'
  have h0 : s 0 = s' 0 := by
    have := congrFun hxx 0
    simp only [Pi.add_apply, lastShift_zero, add_zero] at this
    exact this.symm
  have h1 : s 1 = s' 1 := by
    have := congrFun hxx 1
    simp only [Pi.add_apply, lastShift_one, add_zero] at this
    exact this.symm
  have hss : s = s' := curveSet_eq_of_two_coords hs hs' h0 h1
  rw [hss] at hxx
  exact h (lastShift_injective (add_left_cancel hxx)).symm

/-- The character sum of a translated block is the block's, rotated by a unit phase. -/
theorem charSum_shiftedCurveSet (c : F) (ψ : AddChar (Fin 3 → F) ℂ) :
    ∑ s ∈ shiftedCurveSet (F := F) c, ψ s = ψ (lastShift c) * ∑ s ∈ curveSet F, ψ s := by
  rw [shiftedCurveSet, Finset.sum_image (fun s _ s' _ h => add_right_cancel h),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [AddChar.map_add_eq_mul]
  ring

/-! ## The connection sets: unions of disjointly-shifted blocks -/

/-- The connection set attached to a finite set `C` of shifts: the union of the corresponding
translated blocks.  Disjoint shift sets give disjoint connection sets (`disjoint_blockSet`). -/
def blockSet (C : Finset F) : Finset (Fin 3 → F) :=
  C.biUnion (fun c => shiftedCurveSet (F := F) c)

theorem card_blockSet (C : Finset F) :
    (blockSet C).card = C.card * (curveSet F).card := by
  classical
  rw [blockSet, Finset.card_biUnion (fun c _ c' _ h => disjoint_shiftedCurveSet h)]
  rw [Finset.sum_congr rfl (fun c _ => card_shiftedCurveSet c)]
  rw [Finset.sum_const, smul_eq_mul]

theorem disjoint_blockSet {C C' : Finset F} (h : Disjoint C C') :
    Disjoint (blockSet (F := F) C) (blockSet (F := F) C') := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [blockSet, Finset.mem_biUnion] at hx hx'
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨c', hc', hxc'⟩ := hx'
  have hcc : c ≠ c' := by
    rintro rfl
    exact (Finset.disjoint_left.mp h hc) hc'
  exact (Finset.disjoint_left.mp (disjoint_shiftedCurveSet hcc) hxc) hxc'

/-- **The connection sets are `3/(q-1)`-biased relative to their size.**

The absolute bound: on `blockSet C` every nontrivial additive character sums to at most
`|C| · 3q`, i.e. `3q / (q(q-1))` times the size `|C| q (q-1)` of the set. -/
theorem charSum_blockSet_le (C : Finset F) (ψ : AddChar (Fin 3 → F) ℂ) (hψ : ψ ≠ 0) :
    ‖∑ s ∈ blockSet (F := F) C, ψ s‖ ≤ (C.card : ℝ) * (3 * (Fintype.card F : ℝ)) := by
  classical
  rw [blockSet, Finset.sum_biUnion (fun c _ c' _ h => disjoint_shiftedCurveSet h)]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ c ∈ C, ‖∑ s ∈ shiftedCurveSet (F := F) c, ψ s‖
      ≤ 3 * (Fintype.card F : ℝ) := by
    intro c _
    rw [charSum_shiftedCurveSet c ψ, norm_mul]
    have hunit : ‖ψ (lastShift c)‖ = 1 := ψ.norm_apply _
    rw [hunit, one_mul]
    exact curveSet_charSum_le ψ hψ
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Prescribed pairwise disjoint shift families -/

/-- Pairwise disjoint finite sets of prescribed sizes exist as soon as the sizes fit. -/
theorem exists_disjoint_families {α : Type*} [Fintype α] [DecidableEq α]
    {nE : ℕ} (m : Fin nE → ℕ) (h : ∑ e, m e ≤ Fintype.card α) :
    ∃ C : Fin nE → Finset α, (∀ e, (C e).card = m e) ∧
      (∀ e e', e ≠ e' → Disjoint (C e) (C e')) := by
  classical
  have hcard : Fintype.card ((e : Fin nE) × Fin (m e)) ≤ Fintype.card α := by
    rw [Fintype.card_sigma]
    simpa using h
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun e => (Finset.univ : Finset (Fin (m e))).image (fun k => ι ⟨e, k⟩), ?_, ?_⟩
  · intro e
    rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
    intro k k' hk
    have := ι.injective hk
    simpa using this
  · intro e e' hee
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
    obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hx'
    have := ι.injective (hk.trans hk'.symm)
    exact hee (congrArg Sigma.fst this)

end

end Expanders.Cayley
