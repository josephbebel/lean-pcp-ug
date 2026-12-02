import PCP.HPS.GapAmplification

/-!
# ε-biased sets for `QS_p` gap amplification

This file constructs the ε-biased sets `BiasedSet p s ε` (defined in
`PCP.HPS.GapAmplification`) that the gap-amplification theorem of Håstad–Phillips–Safra takes as
input, and proves the averaging form of the conjunction-combining step (Proposition 3.7 of
Dinur–Fischer–Kindler–Raz–Safra, DFKRS).

## The Reed–Solomon construction

For `p` prime (so `ZMod p` is a field) and `s ≥ 2`, set

  `vandermondeVec x := (1, x, x², …, x^{s-1})`  for `x ∈ ZMod p`,
  `A := image vandermondeVec (univ : Finset (ZMod p))`.

For a nonzero linear functional `t : Fin s → ZMod p`, the value
`∑ⱼ (vandermondeVec x) j * t j = ∑ⱼ tⱼ xʲ = eval x P`, where
`P := ∑ⱼ C (tⱼ) * Xʲ` is a nonzero polynomial of degree `< s`.  Hence the set of
`x` with `eval x P = 0` has at most `s - 1` elements (a nonzero polynomial of
degree `< s` has `< s` roots).  Transporting this count along the injection
`vandermondeVec` (injective for `s ≥ 2`, since coordinate `1` recovers `x`) gives

  `|{a ∈ A : ∑ⱼ aⱼ tⱼ = 0}| ≤ s - 1`,

while `|A| = p`.  Thus the bias fraction is `≤ (s-1)/p = 1/p + (s-2)/p`, i.e. the
set is `((s-2)/p)`-biased (`vandermondeBiasedSet`). The root count is Mathlib's
`Polynomial.card_le_degree_of_subset_roots`.

## The full set and conjunction systems

The set of all vectors in `(ZMod p)^s` is exactly `0`-biased (`fullBiasedSet`). A
`ConjSystem` is a family of conjunctions of `QS_p` systems; `ConjSystem.combinedSatFrac_le` and
`ConjSystem.combinedSatFrac_eq_one_of_fullySat` are the soundness and completeness of combining
each conjunction into equations indexed by a biased set.
-/

namespace PCP.HPS

open scoped BigOperators
open MvPolynomial Polynomial

noncomputable section

variable {p s : ℕ}

/-- The Vandermonde row vector `(1, x, x², …, x^{s-1})`. -/
def vandermondeVec (s : ℕ) (x : ZMod p) : Fin s → ZMod p := fun j => x ^ (j : ℕ)

/-- The univariate polynomial `∑ⱼ C (tⱼ) * Xʲ` associated to a linear
functional `t`.  Its evaluation at `x` is `∑ⱼ tⱼ xʲ`. -/
def biasPoly (t : Fin s → ZMod p) : (ZMod p)[X] :=
  ∑ j : Fin s, Polynomial.C (t j) * Polynomial.X ^ (j : ℕ)

/-- Evaluating `biasPoly t` at `x` gives the linear functional value. -/
theorem eval_biasPoly (t : Fin s → ZMod p) (x : ZMod p) :
    Polynomial.eval x (biasPoly t) = ∑ j : Fin s, vandermondeVec s x j * t j := by
  unfold biasPoly vandermondeVec
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    mul_comm]

/-- For `2 ≤ s`, distinct field elements give distinct Vandermonde vectors:
coordinate `1` recovers the point `x`. -/
theorem vandermondeVec_injective [Fact p.Prime] (hs : 2 ≤ s) :
    Function.Injective (vandermondeVec (p := p) s) := by
  intro x y hxy
  have h1 : vandermondeVec s x ⟨1, by omega⟩ = vandermondeVec s y ⟨1, by omega⟩ :=
    congrFun hxy _
  simpa [vandermondeVec] using h1

variable [Fact p.Prime]

/-- The natural-degree bound: `biasPoly t` has degree `< s` (in fact natDegree
`≤ s - 1`). -/
theorem biasPoly_natDegree_lt (t : Fin s → ZMod p) (hs : 1 ≤ s) :
    (biasPoly t).natDegree < s := by
  apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
  rw [Finset.fold_max_lt]
  refine ⟨hs, ?_⟩
  intro j _
  calc (Polynomial.C (t j) * Polynomial.X ^ (j : ℕ)).natDegree
      ≤ (Polynomial.C (t j)).natDegree + (Polynomial.X ^ (j : ℕ)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + (j : ℕ) := by
        gcongr
        · exact (Polynomial.natDegree_C _).le
        · exact (Polynomial.natDegree_X_pow_le _)
    _ < s := by simp only [zero_add]; exact j.2

/-- `biasPoly t` is nonzero whenever `t ≠ 0`: if `tⱼ ≠ 0` then the `j`-th
coefficient of `biasPoly t` is `tⱼ ≠ 0`. -/
theorem biasPoly_ne_zero (t : Fin s → ZMod p) (ht : t ≠ 0) :
    biasPoly t ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by
    by_contra h
    push Not at h
    exact ht (funext h)
  intro hP
  -- the coefficient of `biasPoly t` at degree `(j : ℕ)` is `t j`
  have hcoeff : (biasPoly t).coeff (j : ℕ) = t j := by
    unfold biasPoly
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro k _ hk
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [ite_eq_right]
      · ring
      · intro h
        exact hk (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hP] at hcoeff
  simp at hcoeff
  exact hj hcoeff.symm

/-- Core root-count bound: for `t ≠ 0`, the number of `x ∈ ZMod p` with
`∑ⱼ (vandermondeVec x) j * tⱼ = 0` is at most `s - 1`. -/
theorem card_filter_eval_zero_le (t : Fin s → ZMod p) (ht : t ≠ 0) (hs : 1 ≤ s) :
    ((Finset.univ.filter
        (fun x : ZMod p => ∑ j : Fin s, vandermondeVec s x j * t j = 0)).card)
      ≤ s - 1 := by
  set Z : Finset (ZMod p) :=
    Finset.univ.filter (fun x : ZMod p => Polynomial.eval x (biasPoly t) = 0) with hZ
  have hZeq : (Finset.univ.filter
      (fun x : ZMod p => ∑ j : Fin s, vandermondeVec s x j * t j = 0)) = Z := by
    apply Finset.filter_congr
    intro x _
    rw [eval_biasPoly]
  rw [hZeq]
  have hsub : Z.val ⊆ (biasPoly t).roots := by
    intro x hx
    rw [hZ] at hx
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Polynomial.mem_roots (biasPoly_ne_zero t ht)]
    exact hx
  have hcard := Polynomial.card_le_degree_of_subset_roots hsub
  have hdeg := biasPoly_natDegree_lt t hs
  omega

/-- `|A| = p`: the Vandermonde map is injective (for `s ≥ 2`) on `ZMod p`. -/
theorem card_image_vandermonde (hs : 2 ≤ s) :
    (Finset.univ.image (vandermondeVec (p := p) s)).card = Fintype.card (ZMod p) := by
  rw [Finset.card_image_of_injective _ (vandermondeVec_injective hs)]
  simp

/-- The filter over the image `A` has the same card as the filter over `ZMod p`
of the evaluation condition (transport along the injection). -/
theorem card_filter_image_eq (t : Fin s → ZMod p) (hs : 2 ≤ s) :
    ((Finset.univ.image (vandermondeVec (p := p) s)).filter
        (fun a => ∑ j, a j * t j = 0)).card
      = (Finset.univ.filter
          (fun x : ZMod p => ∑ j : Fin s, vandermondeVec s x j * t j = 0)).card := by
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ (vandermondeVec_injective hs)]

/-- **The Reed–Solomon / Vandermonde ε-biased set.**

For `p` prime and `s ≥ 2`, `A := { (1, x, …, x^{s-1}) : x ∈ ZMod p }` is an
`((s-2)/p)`-biased set: for every nonzero `t`, at most a `1/p + (s-2)/p =
(s-1)/p` fraction of `a ∈ A` lie in the hyperplane `∑ⱼ aⱼ tⱼ = 0`. -/
def vandermondeBiasedSet (p s : ℕ) [Fact p.Prime] (hs : 2 ≤ s) :
    BiasedSet p s (((s : ℝ) - 2) / p) where
  A := Finset.univ.image (vandermondeVec (p := p) s)
  Anonempty := by
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  bias := by
    intro t ht
    have hp1 : 1 ≤ s := by omega
    -- card of A is p
    have hcardA : (Finset.univ.image (vandermondeVec (p := p) s)).card = p := by
      rw [card_image_vandermonde hs, ZMod.card]
    have hppos : (0 : ℝ) < p := by
      have := Nat.Prime.pos (Fact.out (p := p.Prime))
      exact_mod_cast this
    -- transport filter to ZMod p and bound by s-1
    rw [card_filter_image_eq t hs, hcardA]
    have hcount := card_filter_eval_zero_le t ht hp1
    have hcount' : ((Finset.univ.filter
        (fun x : ZMod p => ∑ j : Fin s, vandermondeVec s x j * t j = 0)).card : ℝ)
        ≤ (s : ℝ) - 1 := by
      have : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub hp1, Nat.cast_one]
      calc ((Finset.univ.filter
            (fun x : ZMod p => ∑ j : Fin s, vandermondeVec s x j * t j = 0)).card : ℝ)
          ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hcount
        _ = (s : ℝ) - 1 := this
    have hrhs : (1 / (p : ℝ) + ((s : ℝ) - 2) / p) * p = (s : ℝ) - 1 := by
      field_simp
      ring
    rw [hrhs]
    exact hcount'

/-! ### The exact (`ε = 0`) full biased set `A = univ`

The set of *all* coefficient vectors `A := (univ : Finset (Fin s → ZMod p))` is an
*exactly* `0`-biased set: for any nonzero linear functional `t`, the hyperplane
`{a : ∑ⱼ aⱼ tⱼ = 0}` is the kernel of a surjective linear map onto `ZMod p`, hence
has cardinality `p^{s-1} = |A| / p`, so its fraction is exactly `1/p = 1/p + 0`.
This realizes the "all linear combinations over `F`" of DFKRS Proposition 3.7 with
the exact bias `ω(χ) = 1/|F|`, giving the sharp `2/|F|` Prop 3.7 threshold. -/

/-- The linear functional `a ↦ ∑ⱼ aⱼ tⱼ` as a `ZMod p`-linear map. -/
def biasFunctional (t : Fin s → ZMod p) :
    (Fin s → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun := fun a => ∑ j, a j * t j
  map_add' := by intro x y; simp [Finset.sum_add_distrib, add_mul]
  map_smul' := by intro c x; simp [Finset.mul_sum, mul_assoc]

/-- `biasFunctional t` is surjective when `t ≠ 0` (pick a coordinate `j₀` with
`t j₀ ≠ 0` and scale the corresponding basis vector). -/
theorem biasFunctional_surjective (t : Fin s → ZMod p) (ht : t ≠ 0) :
    Function.Surjective (biasFunctional t) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, t j ≠ 0 := by
    by_contra h
    push Not at h
    exact ht (funext h)
  intro y
  refine ⟨fun j => if j = j₀ then y * (t j₀)⁻¹ else 0, ?_⟩
  show ∑ j, (if j = j₀ then y * (t j₀)⁻¹ else 0) * t j = y
  rw [Finset.sum_eq_single j₀]
  · rw [ite_eq_left rfl]; field_simp
  · intro b _ hb; rw [ite_eq_right hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j₀) h

/-- **The exact hyperplane count.** For `t ≠ 0`, the number of `a ∈ (Fin s → ZMod p)`
with `∑ⱼ aⱼ tⱼ = 0` is exactly `p^{s-1}` — the kernel of the surjective functional
`biasFunctional t`, whose `finrank` is `s - 1`. -/
theorem card_filter_full_eq (t : Fin s → ZMod p) (ht : t ≠ 0) :
    ((Finset.univ.filter (fun a : Fin s → ZMod p => ∑ j, a j * t j = 0)).card)
      = p ^ (s - 1) := by
  classical
  set φ := biasFunctional t with hφ
  have hsurj : Function.Surjective φ := biasFunctional_surjective t ht
  have hker : (Finset.univ.filter (fun a : Fin s → ZMod p => ∑ j, a j * t j = 0))
      = (LinearMap.ker φ : Set (Fin s → ZMod p)).toFinset := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      SetLike.mem_coe, LinearMap.mem_ker]
    rfl
  rw [hker, Set.toFinset_card]
  have : Fintype (LinearMap.ker φ) := Fintype.ofFinite _
  have hrank : Module.finrank (ZMod p) (LinearMap.ker φ) = s - 1 := by
    have hadd := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank (ZMod p) (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj]; simp [Module.finrank_self]
    have hdom : Module.finrank (ZMod p) (Fin s → ZMod p) = s := by
      simp [Module.finrank_fintype_fun_eq_card]
    rw [hrange, hdom] at hadd; omega
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker φ)
  rw [hrank, ZMod.card] at hcard
  simpa using hcard

/-- The cardinality of `(univ : Finset (Fin s → ZMod p))` is `p^s`. -/
theorem card_univ_funcs :
    (Finset.univ : Finset (Fin s → ZMod p)).card = p ^ s := by
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- A nonzero linear functional needs at least one coordinate, so `1 ≤ s`. -/
theorem one_le_of_ne_zero {t : Fin s → ZMod p} (ht : t ≠ 0) : 1 ≤ s := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; exact absurd (funext (fun j => Fin.elim0 j)) ht
  · exact hs

/-- **The exact (`ε = 0`) full biased set.** `A := univ` over `(Fin s → ZMod p)` is
`0`-biased: for nonzero `t`, the hyperplane fraction is exactly `1/p = 1/p + 0`. This
is the set of all linear combinations used in DFKRS Proposition 3.7, giving the sharp
`ω(χ) = 1/|F|` bias and the `2/|F|` threshold of Proposition 3.7. -/
def fullBiasedSet (p s : ℕ) [Fact p.Prime] : BiasedSet p s 0 where
  A := (Finset.univ : Finset (Fin s → ZMod p))
  Anonempty := Finset.univ_nonempty
  bias := by
    intro t ht
    have hp1 : 1 ≤ s := one_le_of_ne_zero ht
    have hppos : (0 : ℝ) < p := by
      have := Nat.Prime.pos (Fact.out (p := p.Prime)); exact_mod_cast this
    rw [card_filter_full_eq t ht, card_univ_funcs]
    -- `p^{s-1} ≤ (1/p + 0) * p^s = p^{s-1}` exactly.
    push_cast
    have hpow : (p : ℝ) ^ s = (p : ℝ) ^ (s - 1) * p := by
      rw [← pow_succ]
      congr 1; omega
    rw [add_zero, hpow]
    have : (1 : ℝ) / p * (p ^ (s - 1) * p) = p ^ (s - 1) := by
      field_simp
    rw [this]

namespace QSystem

variable {p n s : ℕ} {ε : ℝ}

/-- A **conjunction system**: a finite nonempty indexed family of conjunctions, each
conjunction `χ` being an exact `QSystem p n s` (`s` equations over `n` variables). -/
structure ConjSystem (p n s : ℕ) where
  ConjIdx : Type
  [conjFintype : Fintype ConjIdx]
  [conjNonempty : Nonempty ConjIdx]
  conj : ConjIdx → QSystem p n s

attribute [instance] ConjSystem.conjFintype ConjSystem.conjNonempty

/-- `a` fully satisfies a conjunction system iff it fully satisfies every
conjunction. -/
def ConjSystem.fullySat (Φ : ConjSystem p n s) (a : Fin n → ZMod p) : Prop :=
  ∀ χ, (Φ.conj χ).fullySat a

/-- The satisfied fraction of the conjunction system: the fraction of
conjunctions fully satisfied by `a`. -/
def ConjSystem.satFrac (Φ : ConjSystem p n s) (a : Fin n → ZMod p) : ℝ :=
  ((Finset.univ.filter (fun χ => (Φ.conj χ).fullySat a)).card : ℝ) /
    (Fintype.card Φ.ConjIdx : ℝ)

/-- The **combined satisfied fraction** of the output system: averaged over all
conjunctions of the per-conjunction `combinedSatFrac`. -/
def ConjSystem.combinedSatFrac (Φ : ConjSystem p n s) (B : BiasedSet p s ε)
    (a : Fin n → ZMod p) : ℝ :=
  (∑ χ : Φ.ConjIdx, (Φ.conj χ).combinedSatFrac B a) / (Fintype.card Φ.ConjIdx : ℝ)

/-- Per-conjunction bound: the per-conjunction combined fraction is at most
`1` if the conjunction is fully satisfied, else `≤ 1/p + ε`. We package both
as: `combinedSatFrac ≤ (indicator of fullySat) + (1/p+ε)·(indicator of not)`. -/
theorem combinedSatFrac_le_indicator (Q : QSystem p n s) (B : BiasedSet p s ε)
    (a : Fin n → ZMod p) :
    Q.combinedSatFrac B a ≤
      (if Q.fullySat a then (1 : ℝ) else 0) +
      (if Q.fullySat a then (0 : ℝ) else 1 / p + ε) := by
  by_cases h : Q.fullySat a
  · simp only [h, ite_true]
    rw [Q.combinedSatFrac_eq_one_of_fullySat B a h]; linarith
  · simp only [h, ite_false]
    have := Q.combinedSatFrac_le_of_not_fullySat B a h
    linarith

/-- **Prop 3.7 soundness (averaging form).** The combined satisfied fraction of
the output is at most the conjunction-satisfied fraction plus `1/p + ε`. This is
the `γ ↦ γ + 1/|F|` (here `+ε`) bound of DFKRS Proposition 3.7. -/
theorem ConjSystem.combinedSatFrac_le (Φ : ConjSystem p n s) (B : BiasedSet p s ε)
    (a : Fin n → ZMod p) (hb : 0 ≤ 1 / (p : ℝ) + ε) :
    Φ.combinedSatFrac B a ≤ Φ.satFrac a + (1 / p + ε) := by
  classical
  unfold ConjSystem.combinedSatFrac ConjSystem.satFrac
  have hN : (0 : ℝ) < (Fintype.card Φ.ConjIdx : ℝ) := by
    have : 0 < Fintype.card Φ.ConjIdx := Fintype.card_pos
    exact_mod_cast this
  -- Bound the sum by the indicator sum.
  have hsum_le :
      (∑ χ : Φ.ConjIdx, (Φ.conj χ).combinedSatFrac B a) ≤
        ∑ χ : Φ.ConjIdx,
          ((if (Φ.conj χ).fullySat a then (1 : ℝ) else 0) +
           (if (Φ.conj χ).fullySat a then (0 : ℝ) else 1 / p + ε)) := by
    apply Finset.sum_le_sum
    intro χ _
    exact combinedSatFrac_le_indicator (Φ.conj χ) B a
  -- Split the indicator sum.
  rw [Finset.sum_add_distrib] at hsum_le
  -- First piece: ∑ (if sat then 1 else 0) = #sat.
  have hsat_sum :
      (∑ χ : Φ.ConjIdx, (if (Φ.conj χ).fullySat a then (1 : ℝ) else 0)) =
        ((Finset.univ.filter (fun χ => (Φ.conj χ).fullySat a)).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      mul_one]
  -- Second piece: ∑ (if sat then 0 else 1/p+ε) = #unsat · (1/p+ε) ≤ N·(1/p+ε).
  have hunsat_sum_le :
      (∑ χ : Φ.ConjIdx, (if (Φ.conj χ).fullySat a then (0 : ℝ) else 1 / p + ε)) ≤
        (Fintype.card Φ.ConjIdx : ℝ) * (1 / p + ε) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard_le :
        ((Finset.univ.filter (fun χ => ¬ (Φ.conj χ).fullySat a)).card : ℝ) ≤
          (Fintype.card Φ.ConjIdx : ℝ) := by
      have := Finset.card_filter_le (Finset.univ : Finset Φ.ConjIdx)
        (fun χ => ¬ (Φ.conj χ).fullySat a)
      rw [Finset.card_univ] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hcard_le hb
  rw [div_le_iff₀ hN, add_mul]
  have hsplit :
      ((Finset.univ.filter (fun χ => (Φ.conj χ).fullySat a)).card : ℝ) /
          (Fintype.card Φ.ConjIdx : ℝ) * (Fintype.card Φ.ConjIdx : ℝ) =
        ((Finset.univ.filter (fun χ => (Φ.conj χ).fullySat a)).card : ℝ) := by
    field_simp
  rw [hsplit]
  calc (∑ χ : Φ.ConjIdx, (Φ.conj χ).combinedSatFrac B a)
      ≤ ((Finset.univ.filter (fun χ => (Φ.conj χ).fullySat a)).card : ℝ) +
          (Fintype.card Φ.ConjIdx : ℝ) * (1 / p + ε) := by
        rw [hsat_sum] at hsum_le
        linarith [hsum_le, hunsat_sum_le]
    _ = ((Finset.univ.filter (fun χ => (Φ.conj χ).fullySat a)).card : ℝ) +
          (1 / p + ε) * (Fintype.card Φ.ConjIdx : ℝ) := by ring

/-- **Prop 3.7 completeness.** If `a` fully satisfies every conjunction, then the
output combined system is fully satisfied (`combinedSatFrac = 1`). -/
theorem ConjSystem.combinedSatFrac_eq_one_of_fullySat (Φ : ConjSystem p n s)
    (B : BiasedSet p s ε) (a : Fin n → ZMod p) (ha : Φ.fullySat a) :
    Φ.combinedSatFrac B a = 1 := by
  classical
  unfold ConjSystem.combinedSatFrac
  have hN : (0 : ℝ) < (Fintype.card Φ.ConjIdx : ℝ) := by
    have : 0 < Fintype.card Φ.ConjIdx := Fintype.card_pos
    exact_mod_cast this
  have hterm : ∀ χ : Φ.ConjIdx, (Φ.conj χ).combinedSatFrac B a = 1 := by
    intro χ
    exact (Φ.conj χ).combinedSatFrac_eq_one_of_fullySat B a (ha χ)
  rw [Finset.sum_congr rfl (fun χ _ => hterm χ)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [div_self (ne_of_gt hN)]

end QSystem
end

end PCP.HPS
