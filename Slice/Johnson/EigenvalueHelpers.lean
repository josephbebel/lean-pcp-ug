import Slice.Fourier
import Mathlib.Data.Finset.Basic

/-!
# Linear independence of indicator monomials on the slice

The main result, `indicatorMonomial_degreeD_sum_zero`, says that a vanishing linear combination of
the degree-`d` indicator monomials `S ↦ 1[J ⊆ S]` on `Slice m k` with at most `m - k + 1` nonzero
coefficients is trivial: each coefficient is isolated by evaluating at a slice point containing
its set and avoiding the others. The file also collects the supporting lemmas: disjointness of
filtered partitions, evaluation of sums in which a single indicator survives, lexicographically
extremal `d`-subsets, and the "bad set" of distinguishing elements that witness slice points
avoid.
-/

namespace Slice
open Slice.Fourier Finset Probability.Finset

variable {n r : ℕ} [DecidableEq (Fin n)]

namespace DisjointPartitionHelpers

/-- For four pairwise exclusive predicates `P1, ..., P4`, the filters of `s` by them are disjoint in
the sense needed to split a sum in four: `P1` from `P2`, `P1 ∪ P2` from `P3`, and
`P1 ∪ P2 ∪ P3` from `P4`.
-/
lemma four_way_disjoint {α : Type*} [DecidableEq α] (s : Finset α)
    (P1 P2 P3 P4 : α → Prop) [DecidablePred P1] [DecidablePred P2]
    [DecidablePred P3] [DecidablePred P4]
    (h_excl12 : ∀ x, P1 x → ¬P2 x)
    (h_excl13 : ∀ x, P1 x → ¬P3 x)
    (h_excl14 : ∀ x, P1 x → ¬P4 x)
    (h_excl23 : ∀ x, P2 x → ¬P3 x)
    (h_excl24 : ∀ x, P2 x → ¬P4 x)
    (h_excl34 : ∀ x, P3 x → ¬P4 x) :
    (Disjoint (s.filter P1) (s.filter P2)) ∧
    (Disjoint ((s.filter P1) ∪ (s.filter P2)) (s.filter P3)) ∧
    (Disjoint (((s.filter P1) ∪ (s.filter P2)) ∪ (s.filter P3)) (s.filter P4)) := by
  constructor
  · -- P1 disjoint P2
    rw [disjoint_filter]
    intro x _ h1 h2
    exact h_excl12 x h1 h2
  constructor
  · -- (P1 ∪ P2) disjoint P3
    rw [disjoint_union_left]
    constructor
    · rw [disjoint_filter]
      intro x _ h1 h3
      exact h_excl13 x h1 h3
    · rw [disjoint_filter]
      intro x _ h2 h3
      exact h_excl23 x h2 h3
  · -- (P1 ∪ P2 ∪ P3) disjoint P4
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [disjoint_filter]
      intro x _ h1 h4
      exact h_excl14 x h1 h4
    · rw [disjoint_filter]
      intro x _ h2 h4
      exact h_excl24 x h2 h4
    · rw [disjoint_filter]
      intro x _ h3 h4
      exact h_excl34 x h3 h4

end DisjointPartitionHelpers

namespace SumEvaluationHelpers

/-- The sum over the elements of `s` equal to `a ∈ s` is `f a`. -/
lemma sum_filter_singleton {α : Type*} [DecidableEq α] {β : Type*} [AddCommMonoid β]
    (s : Finset α) (a : α) (f : α → β) (ha : a ∈ s) :
    (∑ x ∈ s.filter (· = a), f x) = f a := by
  simp only [Finset.sum_filter, Finset.sum_ite_eq']
  simp [ha]

/-- A sum whose terms all vanish is zero. -/
lemma sum_eq_zero_of_forall {α : Type*} {β : Type*} [AddCommMonoid β]
    (s : Finset α) (f : α → β) (h : ∀ x ∈ s, f x = 0) :
    ∑ x ∈ s, f x = 0 :=
  Finset.sum_eq_zero h

/-- A sum over the whole type of `f x * g x` equals the sum over the support of the finitely
supported `f`. -/
lemma sum_finsupp_eq_sum_support {α : Type*} [DecidableEq α] [Fintype α]
    (f : α →₀ ℝ) (g : α → ℝ) :
    (∑ x, f x * g x) = ∑ x ∈ f.support, f x * g x := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  simp [Finsupp.notMem_support_iff.mp hx]

end SumEvaluationHelpers

namespace IndicatorHelpers

/-- `indicatorMonomial I S = 1` when `I ⊆ S`. -/
lemma indicatorMonomial_of_subset {m k : ℕ} (I : Finset (Fin m)) (S : Slice m k)
    (h : I ⊆ S.val) :
    indicatorMonomial I S = 1 := by
  simp only [indicatorMonomial, h, ↓reduceIte]

/-- `indicatorMonomial I S = 0` when `I ⊄ S`. -/
lemma indicatorMonomial_of_not_subset {m k : ℕ} (I : Finset (Fin m)) (S : Slice m k)
    (h : ¬(I ⊆ S.val)) :
    indicatorMonomial I S = 0 := by
  simp only [indicatorMonomial, h, ↓reduceIte]

/-- If only one coefficient's monomial is nonzero at `S`, the weighted sum of indicator monomials
at `S` is that coefficient. -/
lemma sum_indicator_isolated {m k d : ℕ} [DecidableEq (Fin m)]
    (coeff : {J : Finset (Fin m) // J.card = d} →₀ ℝ)
    (S : Slice m k)
    (I : {J : Finset (Fin m) // J.card = d})
    (h_target : indicatorMonomial I.val S = 1)
    (h_others : ∀ J : {J : Finset (Fin m) // J.card = d}, J ≠ I →
      indicatorMonomial J.val S = 0) :
    (∑ J, coeff J * indicatorMonomial J.val S) = coeff I := by
  calc ∑ J, coeff J * indicatorMonomial J.val S
      = ∑ J, if J = I then coeff J * indicatorMonomial J.val S else 0 := by
        congr 1
        ext J
        split_ifs with h_eq
        · rfl
        · rw [h_others J h_eq, mul_zero]
    _ = coeff I * indicatorMonomial I.val S := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = coeff I * 1 := by rw [h_target]
    _ = coeff I := by simp

end IndicatorHelpers

namespace JohnsonSchemeArithmetic

/-- When `k < m`, `k - d < m`. -/
lemma k_minus_d_lt_m {m k d : ℕ} (hkm : k < m) (_hd : d ≤ k) : k - d < m := by
  calc k - d ≤ k := Nat.sub_le k d
    _ < m := hkm

/-- From `2k ≤ m + 2d`, derive `k - d ≤ m - k + d`. -/
lemma separation_from_double_bound {m k d : ℕ} (h : 2 * k ≤ m + 2 * d) :
    k - d ≤ m - k + d := by
  omega

/-- When `d ≤ min(k, m - k)` and `2k ≤ m`, `k - d ≤ m - k + d`. -/
lemma separation_when_k_small {m k d : ℕ} (hd : d ≤ min k (m - k)) (h2k : 2 * k ≤ m) :
    k - d ≤ m - k + d := by
  have hdk : d ≤ k := le_trans hd (Nat.min_le_left k (m - k))
  have hdmk : d ≤ m - k := le_trans hd (Nat.min_le_right k (m - k))
  omega

/-- If `|bad| ≤ m - k`, the complement of `bad` in `Fin m` has at least `k` elements. -/
lemma complement_card_ge {m k : ℕ} (hkm : k ≤ m) (bad : Finset (Fin m))
    (hbad : bad.card ≤ m - k) : (Finset.univ \ bad).card ≥ k := by
  have h_card_univ : Finset.univ.card = m := Fintype.card_fin m
  have h_bad_sub : bad ⊆ Finset.univ := Finset.subset_univ bad
  calc (Finset.univ \ bad).card
      = Finset.univ.card - bad.card := Finset.card_sdiff_of_subset h_bad_sub
    _ = m - bad.card := by rw [h_card_univ]
    _ ≥ m - (m - k) := Nat.sub_le_sub_left hbad m
    _ = k := by omega

end JohnsonSchemeArithmetic

namespace CardinalityHelpers

/-- If `a` is the only element of `s` satisfying `p`, the filter of `s` by `p` has one element. -/
lemma filter_card_eq_one {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] (a : α)
    (ha_in : a ∈ s) (ha_sat : p a) (ha_unique : ∀ b ∈ s, p b → b = a) :
    (s.filter p).card = 1 := by
  have : s.filter p = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hb_in, hb_sat⟩
      exact ha_unique b hb_in hb_sat
    · intro rfl
      exact ⟨ha_in, ha_sat⟩
  rw [this, Finset.card_singleton]

/-- If `a ∈ s` is the only element of `s` failing `p`, the filter of `s` by `p` has
`|s| - 1` elements. -/
lemma card_filter_eq_pred {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] (a : α)
    (ha : a ∈ s) (ha_not : ¬p a) (h_others : ∀ b ∈ s, b ≠ a → p b) :
    (s.filter p).card = s.card - 1 := by
  have h_partition : s = insert a (s.filter p) := by
    ext b
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hb
      by_cases h : b = a
      · exact Or.inl h
      · exact Or.inr ⟨hb, h_others b hb h⟩
    · intro h
      cases h with
      | inl h => rw [h]; exact ha
      | inr h => exact h.1
  have h_not_mem : a ∉ s.filter p := by simp [ha_not]
  have h_card := Finset.card_insert_of_notMem h_not_mem
  rw [← h_partition] at h_card
  omega

end CardinalityHelpers

section IndicatorMonomialHelpers
open DisjointPartitionHelpers IndicatorHelpers JohnsonSchemeArithmetic CardinalityHelpers

/-- Evaluation of a weighted sum of indicator monomials at a slice point `S` where only one term
survives: if the target `I` satisfies `I ⊆ S`, and every other `J` in `s` either has `g J = 0` or
`J ⊄ S`, then the sum equals `g I`. This is how a witness slice point isolates one coefficient in
the linear independence proof. -/
lemma sum_indicatorMonomial_eq_single_coeff {m k d : ℕ}
    (s : Finset {I : Finset (Fin m) // I.card = d})
    (g : {I : Finset (Fin m) // I.card = d} → ℝ)
    (S : Slice m k)
    (I : {I : Finset (Fin m) // I.card = d})
    (hI_in_s : I ∈ s)
    (hI_sub : I.val ⊆ S.val)
    (h_other_zero : ∀ J ∈ s, J.val ⊆ S.val → J ≠ I → g J = 0) :
    ∑ J ∈ s, g J * indicatorMonomial J.val S = g I := by
  rw [← Finset.add_sum_erase s _ hI_in_s]
  have h_rest : ∑ J ∈ s.erase I, g J * indicatorMonomial J.val S = 0 := by
    apply Finset.sum_eq_zero
    intro J hJ
    have hJne : J ≠ I := Finset.ne_of_mem_erase hJ
    have hJ_in_s : J ∈ s := Finset.mem_of_mem_erase hJ
    by_cases h_sub : J.val ⊆ S.val
    · rw [h_other_zero J hJ_in_s h_sub hJne, zero_mul]
    · rw [indicatorMonomial_of_not_subset J.val S h_sub, mul_zero]
  rw [h_rest, add_zero, indicatorMonomial_of_subset I.val S hI_sub, mul_one]

/-- The variant of `sum_indicatorMonomial_eq_single_coeff` in which `indicatorMonomial J S = 0` is
known for all `J ≠ I`. -/
lemma sum_indicatorMonomial_eq_single_coeff_simple {m k d : ℕ}
    (s : Finset {I : Finset (Fin m) // I.card = d})
    (g : {I : Finset (Fin m) // I.card = d} → ℝ)
    (S : Slice m k)
    (I : {I : Finset (Fin m) // I.card = d})
    (hI_in_s : I ∈ s)
    (hI_sub : I.val ⊆ S.val)
    (h_other_indicator_zero : ∀ J ∈ s, J ≠ I → indicatorMonomial J.val S = 0) :
    ∑ J ∈ s, g J * indicatorMonomial J.val S = g I := by
  rw [← Finset.add_sum_erase s _ hI_in_s, indicatorMonomial_of_subset I.val S hI_sub, mul_one]
  have h_rest_zero : ∑ J ∈ s.erase I, g J * indicatorMonomial J.val S = 0 := by
    apply Finset.sum_eq_zero
    intro J hJ
    rw [h_other_indicator_zero J (Finset.mem_of_mem_erase hJ) (Finset.ne_of_mem_erase hJ), mul_zero]
  rw [h_rest_zero, add_zero]

/-- Evaluating a vanishing sum `∑ c i • f i = 0` of functions at a point `x` gives
`∑ c i * f i x = 0`. -/
lemma sum_smul_eval_eq_zero {β : Type*} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (f : ι → β → ℝ)
    (h : (∑ i ∈ s, c i • f i) = 0)
    (x : β) :
    ∑ i ∈ s, c i * f i x = 0 := by
  have := congrFun h x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact this

end IndicatorMonomialHelpers

/-! ## Extremal elements for well-founded orders

Minimal or maximal elements of a nonempty set of `d`-subsets for the lexicographic order
`finsetLexLt` and for `extremeSignatureOrder`. -/

section WellFoundedHelpers

/-- The reverse of the lexicographic order `finsetLexLt` on `d`-subsets is well-founded; it is used
to find lexicographically maximal elements. -/
lemma finsetLexLt_reverse_wellFounded (m d : ℕ) :
    WellFounded (fun I J : {I : Finset (Fin m) // I.card = d} =>
      finsetLexLt J.val I.val) := by
  have : IsTrans {I : Finset (Fin m) // I.card = d}
      (fun I J => finsetLexLt J.val I.val) :=
    ⟨fun _ _ _ hab hbc => finsetLexLt_trans hbc hab⟩
  have : Std.Irrefl (fun I J : {I : Finset (Fin m) // I.card = d} =>
      finsetLexLt J.val I.val) :=
    ⟨fun a => finsetLexLt_irrefl a.val⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- The lexicographic order `finsetLexLt` on `d`-subsets is well-founded; it is used to find
lexicographically minimal elements. -/
lemma finsetLexLt_forward_wellFounded (m d : ℕ) :
    WellFounded (fun I J : {I : Finset (Fin m) // I.card = d} =>
      finsetLexLt I.val J.val) := by
  have : IsTrans {I : Finset (Fin m) // I.card = d}
      (fun I J => finsetLexLt I.val J.val) :=
    ⟨fun _ _ _ hab hbc => finsetLexLt_trans hab hbc⟩
  have : Std.Irrefl (fun I J : {I : Finset (Fin m) // I.card = d} =>
      finsetLexLt I.val J.val) :=
    ⟨fun a => finsetLexLt_irrefl a.val⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Every nonempty set `T` of `d`-subsets has a lexicographically maximal element for
`finsetLexLt`: an element of `T` with no element of `T` strictly greater. -/
lemma get_finsetLexLt_max {m d : ℕ}
    (T : Finset {I : Finset (Fin m) // I.card = d})
    (hT_ne : T.Nonempty) :
    ∃ (Imax : {I : Finset (Fin m) // I.card = d}),
      Imax ∈ T ∧
      (∀ J ∈ T, ¬finsetLexLt Imax.val J.val) := by
  have h_wf := finsetLexLt_reverse_wellFounded m d
  have h_set_ne : {x : {I : Finset (Fin m) // I.card = d} | x ∈ T}.Nonempty := by
    obtain ⟨x, hx⟩ := hT_ne
    exact ⟨x, hx⟩
  let Imax := h_wf.min {x | x ∈ T} h_set_ne
  use Imax
  constructor
  · exact h_wf.min_mem _ h_set_ne
  · intro J hJ hLex
    exact h_wf.not_lt_min {x | x ∈ T} hJ hLex

/-- Every nonempty set `T` of `d`-subsets has a lexicographically minimal element for
`finsetLexLt`: an element of `T` with no element of `T` strictly smaller. -/
lemma get_finsetLexLt_min {m d : ℕ}
    (T : Finset {I : Finset (Fin m) // I.card = d})
    (hT_ne : T.Nonempty) :
    ∃ (Imin : {I : Finset (Fin m) // I.card = d}),
      Imin ∈ T ∧
      (∀ J ∈ T, ¬finsetLexLt J.val Imin.val) := by
  have h_wf := finsetLexLt_forward_wellFounded m d
  have h_set_ne : {x : {I : Finset (Fin m) // I.card = d} | x ∈ T}.Nonempty := by
    obtain ⟨x, hx⟩ := hT_ne
    exact ⟨x, hx⟩
  let Imin := h_wf.min {x | x ∈ T} h_set_ne
  use Imin
  constructor
  · exact h_wf.min_mem _ h_set_ne
  · intro J hJ hLex
    exact h_wf.not_lt_min {x | x ∈ T} hJ hLex

/-- Every nonempty set `T` of `d`-subsets has a minimal element for `extremeSignatureOrder`: an
element of `T` with no element of `T` strictly smaller. -/
lemma get_extremeSignature_min {m k d : ℕ}
    (T : Finset {I : Finset (Fin m) // I.card = d})
    (hT_ne : T.Nonempty) :
    ∃ (K : {I : Finset (Fin m) // I.card = d}),
      K ∈ T ∧
      (∀ J ∈ T, ¬extremeSignatureOrder m k d J K) := by
  have h_wf := extremeSignatureOrder_wf m k d
  have h_set_ne : {x : {I : Finset (Fin m) // I.card = d} | x ∈ T}.Nonempty := by
    obtain ⟨x, hx⟩ := hT_ne
    exact ⟨x, hx⟩
  let K := h_wf.min {x | x ∈ T} h_set_ne
  use K
  constructor
  · exact h_wf.min_mem _ h_set_ne
  · intro J hJ
    exact h_wf.not_lt_min {x | x ∈ T} hJ

end WellFoundedHelpers

/-! ## The bad set of distinguishing elements

Given a target `d`-subset `I` and a set `s` of `d`-subsets, pick for each `J ≠ I` in `s` an element
of `J \ I`. The set of picked elements is disjoint from `I` and has at most `|s| - 1` elements, so a
slice point containing `I` and avoiding it exists, and no `J ≠ I` is contained in that point. -/

section BadSetHelpers

/-- Two distinct `d`-subsets `I ≠ J`: some element of `J` is not in `I`. -/
lemma exists_diff_same_card {m d : ℕ}
    (I J : {I : Finset (Fin m) // I.card = d})
    (hJI : J ≠ I) :
    ∃ j, j ∈ J.val ∧ j ∉ I.val := by
  by_contra h_all
  push Not at h_all
  -- If all elements of J are in I, then J ⊆ I
  have hJI_sub : J.val ⊆ I.val := h_all
  -- Since |J| = |I| = d, J = I
  have hJI_eq : J.val = I.val :=
    Finset.eq_of_subset_of_card_le hJI_sub (by simp [J.prop, I.prop])
  exact hJI (Subtype.ext hJI_eq)

/-- The bad set, built by picking for each `J ≠ I` an element of `J \ I`, is disjoint from `I`. -/
lemma bad_set_disjoint_from_target {m d : ℕ}
    (I : {I : Finset (Fin m) // I.card = d})
    (s : Finset {I : Finset (Fin m) // I.card = d})
    (pick : (J : {J : Finset (Fin m) // J.card = d}) → J ≠ I → Fin m)
    (h_pick_mem : ∀ J hJ, pick J hJ ∈ J.val ∧ pick J hJ ∉ I.val) :
    Disjoint I.val (s.biUnion (fun J => if hJI : J = I then ∅ else {pick J hJI})) := by
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb
  simp only [Finset.mem_biUnion] at hb
  obtain ⟨J, _, hb'⟩ := hb
  split_ifs at hb' with hJI
  · exact (Finset.notMem_empty b hb').elim
  · rw [Finset.mem_singleton] at hb'
    rw [hb']
    exact fun heq => (h_pick_mem J hJI).2 (heq ▸ ha)

/-- For `I ∈ s`, the bad set has at most `|s| - 1` elements, since each `J ≠ I` contributes at
most one element. This is the size bound needed to apply `exists_slice_extending_subset`. -/
lemma bad_set_card_bound {m d : ℕ}
    (I : {I : Finset (Fin m) // I.card = d})
    (s : Finset {I : Finset (Fin m) // I.card = d})
    (hI_in_s : I ∈ s)
    (pick : (J : {J : Finset (Fin m) // J.card = d}) → J ≠ I → Fin m) :
    (s.biUnion (fun J => if hJI : J = I then ∅ else {pick J hJI})).card ≤ s.card - 1 := by
  let bad := s.biUnion (fun J => if hJI : J = I then ∅ else {pick J hJI})
  have h2 : (s.erase I).card = s.card - 1 := Finset.card_erase_of_mem hI_in_s
  -- The bad set only has elements from `s \ {I}`, since `I` contributes `∅`.
  have h3 : bad ⊆ (s.erase I).biUnion (fun J =>
      if hJI : J = I then ∅ else {pick J hJI}) := by
    intro x hx
    simp only [bad, Finset.mem_biUnion] at hx
    obtain ⟨J, hJ_in, hx_in⟩ := hx
    split_ifs at hx_in with hJeq
    · exact (Finset.notMem_empty x hx_in).elim
    · simp only [Finset.mem_biUnion]
      refine ⟨J, Finset.mem_erase.mpr ⟨hJeq, hJ_in⟩, ?_⟩
      simp only [dite_eq_right hJeq, Finset.mem_singleton]
      exact Finset.mem_singleton.mp hx_in
  calc bad.card
      ≤ ((s.erase I).biUnion (fun J =>
          if hJI : J = I then ∅ else {pick J hJI})).card :=
        Finset.card_le_card h3
    _ ≤ (s.erase I).card * 1 := by
        apply Finset.card_biUnion_le_card_mul
        intro J _
        split_ifs <;> simp
    _ = s.card - 1 := by rw [Nat.mul_one, h2]

end BadSetHelpers

/-! ## Cardinality arguments -/

section NonemptyHelpers

/-- If `d = 0`, the only `d`-subset is `∅`, so every set of `d`-subsets has at most one element. -/
lemma card_le_one_when_d_zero {m d : ℕ}
    (s : Finset {I : Finset (Fin m) // I.card = d})
    (hd0 : d = 0) :
    s.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro I1 hI1 I2 hI2
  have h1 : I1.val.card = 0 := I1.prop.trans hd0
  have h2 : I2.val.card = 0 := I2.prop.trans hd0
  have he1 : I1.val = ∅ := Finset.card_eq_zero.mp h1
  have he2 : I2.val = ∅ := Finset.card_eq_zero.mp h2
  exact Subtype.ext (he1.trans he2.symm)

/-- For `k < m`, a set of more than `m - k` `d`-subsets cannot exist when some `d`-subset `I` is
empty (which forces `d = 0`). -/
lemma nonempty_of_nonzero_set_large {m k d : ℕ}
    (hkm : k < m)
    (I : {I : Finset (Fin m) // I.card = d})
    (s : Finset {I : Finset (Fin m) // I.card = d})
    (nonzero_set : Finset {I : Finset (Fin m) // I.card = d})
    (h_sub : nonzero_set ⊆ s)
    (h_large : m - k < nonzero_set.card)
    (h_empty : ¬I.val.Nonempty) :
    False := by
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hcard0 : I.val.card = 0 := by rw [h_empty]; simp
  have hd0 : d = 0 := I.prop ▸ hcard0
  -- If d = 0, then |s| ≤ 1, so |nonzero_set| ≤ 1
  have h_one_subset : nonzero_set.card ≤ 1 :=
    Nat.le_trans (Finset.card_le_card h_sub) (card_le_one_when_d_zero s hd0)
  -- But |nonzero_set| > m - k ≥ 1 (since k < m)
  have : m - k ≥ 1 := by omega
  omega

end NonemptyHelpers

/-! ## Blocking by the bad set -/

section BadSetBlockingHelpers
open DisjointPartitionHelpers IndicatorHelpers JohnsonSchemeArithmetic CardinalityHelpers

/-- If a slice point `S` is disjoint from the bad set, then no `J ≠ I` in `s` is a subset of `S`,
since its picked element lies in `J` and in the bad set. -/
lemma blocked_by_bad_set {m d : ℕ}
    (I J : {I : Finset (Fin m) // I.card = d})
    (s : Finset {I : Finset (Fin m) // I.card = d})
    (S : Finset (Fin m))
    (pick : (J : {J : Finset (Fin m) // J.card = d}) → J ≠ I → Fin m)
    (h_pick_mem : ∀ J hJ, pick J hJ ∈ J.val ∧ pick J hJ ∉ I.val)
    (bad : Finset (Fin m))
    (hbad_def : bad = s.biUnion (fun J => if hJI : J = I then ∅ else {pick J hJI}))
    (hS_bad : Disjoint S bad)
    (hJ_in_s : J ∈ s)
    (hJne : J ≠ I)
    (hJ_sub : J.val ⊆ S) :
    False := by
  have h_pick_in_J := (h_pick_mem J hJne).1
  have h_pick_in_S := hJ_sub h_pick_in_J
  have h_pick_in_bad : pick J hJne ∈ bad := by
    rw [hbad_def, Finset.mem_biUnion]
    refine ⟨J, hJ_in_s, ?_⟩
    simp only [dite_eq_right hJne, Finset.mem_singleton]
  exact Finset.disjoint_left.mp hS_bad h_pick_in_S h_pick_in_bad

/-- `indicatorMonomial J S = 0` when `S` avoids the bad set and `J ≠ I`. -/
lemma indicatorMonomial_zero_by_bad_set {m k d : ℕ}
    (I J : {I : Finset (Fin m) // I.card = d})
    (s : Finset {I : Finset (Fin m) // I.card = d})
    (S : Slice m k)
    (pick : (J : {J : Finset (Fin m) // J.card = d}) → J ≠ I → Fin m)
    (h_pick_mem : ∀ J hJ, pick J hJ ∈ J.val ∧ pick J hJ ∉ I.val)
    (bad : Finset (Fin m))
    (hbad_def : bad = s.biUnion (fun J => if hJI : J = I then ∅ else {pick J hJI}))
    (hS_bad : Disjoint S.val bad)
    (hJ_in_s : J ∈ s)
    (hJne : J ≠ I) :
    indicatorMonomial J.val S = 0 := by
  by_contra h_ne_zero
  -- If indicatorMonomial ≠ 0, then it equals 1, so J.val ⊆ S.val
  have hJ_sub : J.val ⊆ S.val := by
    by_contra h_not_sub
    have : indicatorMonomial J.val S = 0 := indicatorMonomial_of_not_subset J.val S h_not_sub
    exact h_ne_zero this
  exact blocked_by_bad_set I J s S.val pick h_pick_mem bad hbad_def hS_bad hJ_in_s hJne hJ_sub

end BadSetBlockingHelpers

open DisjointPartitionHelpers IndicatorHelpers
/-! ## Linear independence of indicator monomials -/

/-- Linear independence of the degree-`d` indicator monomials on `Slice m k`, for few nonzero
coefficients.

Let `k < m` and `d ≤ min(k, m - k)`. If the coefficients are nonzero on at most `m - k + 1` sets and
`∑_J coeff J · 1[J ⊆ S] = 0` for every `S : Slice m k`, then all coefficients vanish. Each
coefficient is isolated by evaluating at a slice point that contains its set and no other set in
the support (`exists_witness_slice_for_indicator`); the support bound leaves room for such a
point. -/
lemma indicatorMonomial_degreeD_sum_zero (m k d : ℕ) (hkm : k < m)
    (hd_le : d ≤ min k (m - k))
    (coeff : {J : Finset (Fin m) // J.card = d} →₀ ℝ)
    (h_support_bound : coeff.support.card ≤ m - k + 1)
    (h_sum_zero : ∀ S : Slice m k, (∑ J : {J : Finset (Fin m) // J.card = d},
                              coeff J * indicatorMonomial J.val S) = 0) :
    ∀ J : {J : Finset (Fin m) // J.card = d}, coeff J = 0 := by
  intro J₀

  -- If J₀ not in support, done
  by_cases h_not_in_supp : J₀ ∉ coeff.support
  · exact Finsupp.notMem_support_iff.mp h_not_in_supp

  push Not at h_not_in_supp

  -- Otherwise, construct a witness slice where only J₀ contributes
  have hd_le_k : d ≤ k := by omega

  let others : Finset {J : Finset (Fin m) // J.card = d} := coeff.support.erase J₀
  let others_finsets : Finset (Finset (Fin m)) := others.image (fun J => J.val)

  have h_others_card : ∀ I ∈ others_finsets, I.card = d := by
    intro I hI
    simp only [others_finsets, Finset.mem_image] at hI
    obtain ⟨J, _, rfl⟩ := hI
    exact J.prop

  have h_others_ne : ∀ I ∈ others_finsets, I ≠ J₀.val := by
    intro I hI
    simp only [others_finsets, Finset.mem_image] at hI
    obtain ⟨J, hJ_mem, rfl⟩ := hI
    intro h_contra
    have : J = J₀ := Subtype.ext h_contra
    simp only [others] at hJ_mem
    exact Finset.notMem_erase J₀ coeff.support (this ▸ hJ_mem)

  -- Verify we have enough room for witness construction
  have h_room : k - d ≤ m - d - others_finsets.card := by
    -- others_finsets.card ≤ others.card = coeff.support.card - 1
    have h_others_size : others_finsets.card ≤ coeff.support.card - 1 := by
      calc others_finsets.card
          ≤ others.card := Finset.card_image_le
        _ = coeff.support.card - 1 := by
            rw [Finset.card_erase_of_mem h_not_in_supp]
    -- `coeff.support.card ≤ m - k + 1`, so `others_finsets.card ≤ m - k`
    have h_bound : others_finsets.card ≤ m - k := by
      calc others_finsets.card
          ≤ coeff.support.card - 1 := h_others_size
        _ ≤ (m - k + 1) - 1 := by omega
        _ = m - k := by omega
    omega

  obtain ⟨S₀, hS₀_contains, hS₀_avoids⟩ :=
    exists_witness_slice_for_indicator m k d hd_le_k J₀.val J₀.prop
      others_finsets h_others_card h_others_ne h_room

  have h_eval := h_sum_zero S₀

  have hJ₀_indicator : indicatorMonomial J₀.val S₀ = 1 :=
    indicatorMonomial_of_subset J₀.val S₀ hS₀_contains

  have h_others_zero : ∀ J ∈ coeff.support, J ≠ J₀ →
      indicatorMonomial J.val S₀ = 0 := by
    intro J hJ_in_supp hJ_ne
    simp only [indicatorMonomial]
    split_ifs with h
    · -- Case: J.val ⊆ S₀.val - derive contradiction
      exfalso
      have hJ_in_others : J ∈ others := by
        simp only [others]
        exact Finset.mem_erase.mpr ⟨hJ_ne, hJ_in_supp⟩
      have hJ_val_in : J.val ∈ others_finsets := by
        simp only [others_finsets]
        exact Finset.mem_image_of_mem (fun x => x.val) hJ_in_others
      exact hS₀_avoids J.val hJ_val_in h
    · rfl

  -- Prove the sum directly: only J₀ contributes
  have h_only_J₀ : (∑ J, coeff J * indicatorMonomial J.val S₀) = coeff J₀ := by
    have h_sum_supp : (∑ J, coeff J * indicatorMonomial J.val S₀) =
        ∑ J ∈ coeff.support, coeff J * indicatorMonomial J.val S₀ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ coeff.support)
      intro J _ hJ_not_supp
      simp [Finsupp.notMem_support_iff.mp hJ_not_supp]
    rw [h_sum_supp, ← Finset.add_sum_erase _ _ h_not_in_supp]
    simp only [hJ₀_indicator, mul_one]
    have h_rest_zero : ∑ J ∈ coeff.support.erase J₀,
        coeff J * indicatorMonomial J.val S₀ = 0 := by
      apply Finset.sum_eq_zero
      intro J hJ
      have hJ_in_supp := Finset.mem_of_mem_erase hJ
      have hJ_ne := Finset.ne_of_mem_erase hJ
      rw [h_others_zero J hJ_in_supp hJ_ne, mul_zero]
    rw [h_rest_zero, add_zero]

  calc coeff J₀
      = (∑ J, coeff J * indicatorMonomial J.val S₀) := h_only_J₀.symm
    _ = 0 := h_eval
end Slice
