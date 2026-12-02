import Invariance.FKMW.Applications.Intersecting.StabilityAll
import Invariance.FKMW.Applications.Intersecting.FriedgutCorollary
import Invariance.FKMW.Applications.Intersecting.MuP
import Invariance.FKMW.Applications.KindlerSafra.Restrict
import Slice.Johnson.Spectrum

/-!
# Exact `t`-EKR with uniqueness for `n ≥ 2k + t`, `n > (t+1)(k-t+1)` (Wilson)

Wilson's theorem in the form of Theorem 9.1 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle
on the slice*, with uniqueness, in the range `n ≥ 2k + t`, `n > (t+1)(k-t+1)`:

* `ekr_bound_unique`: a `t`-intersecting `k`-uniform family on `[n]` has at most `C(n-t,k-t)`
  members, and equality holds only for `t`-stars.

The bound and the vanishing of the tail at equality come from `stability_fourier_all`: at
`|F| = C(n-t,k-t)` the right-hand side is `0`, so `1_F` has degree `≤ t`.  The classification
of such families (`isStar_of_hasDegreeAtMost`) is a short linear-algebra argument:

1. write `1_F(S) = ∑_{T ⊆ S, |T| = t} c(T)` (`polyFilt t` is spanned by the `t`-monomials,
   `polyFilt_eq_indicatorSpanEq`);
2. for `A ∈ F`, every `k`-set `S` with `|S ∩ A| < t` is outside `F`, and this forces
   `c(T) = 0` for every `T ⊄ A` (`coeff_eq_zero_of_not_subset`, by induction on `|T ∩ A|`,
   each step using that the inclusion matrix `W_{t-q,k-q}` of the ground set `[n] \ A` has full
   row rank, `inclusionMatrix_rank_full`, since `n - k ≥ (t-q) + (k-q)`);
3. so a `t`-set `T₀` with `c(T₀) ≠ 0` (one exists since `F ≠ ∅`) lies in every member of `F`,
   i.e. `F ⊆ star(T₀)`, and the cardinalities force equality.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

open scoped BigOperators

noncomputable section

section EKRUnique

/-- Rows of the inclusion matrix `W_{s,m}(N)` are linearly independent for `s ≤ m`,
`s + m ≤ N`. -/
lemma inclusionMatrix_rows_li (N s m : ℕ) (hsm : s ≤ m) (hsum : s + m ≤ N) :
    LinearIndependent ℝ (inclusionMatrix N s m).row := by
  classical
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← Matrix.rank_eq_finrank_span_row, inclusionMatrix_rank_full N s m hsm hsum, Slice.card]

/-- Summing a function on `Slice N s` against the inclusion indicator. -/
lemma sum_slice_mul_subset {N s : ℕ} (g : Slice N s → ℝ) (R : Finset (Fin N)) :
    ∑ T : Slice N s, g T * (if T.1 ⊆ R then 1 else 0) =
      ∑ T ∈ R.powersetCard s, (if h : T.card = s then g ⟨T, h⟩ else 0) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Slice N s => T.1 ⊆ R)]
  have h2 : ∑ T ∈ Finset.univ.filter (fun T : Slice N s => ¬ T.1 ⊆ R),
      g T * (if T.1 ⊆ R then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun T hT => by
      rw [Finset.mem_filter] at hT; simp [hT.2]
  rw [h2, add_zero]
  refine Finset.sum_bij (fun T _ => T.1) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter] at hT
    exact Finset.mem_powersetCard.mpr ⟨hT.2, T.2⟩
  · intro T _ T' _ h; exact Subtype.ext h
  · intro T hT
    have hT' := Finset.mem_powersetCard.mp hT
    exact ⟨⟨T, hT'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'.1⟩, rfl⟩
  · intro T hT
    rw [Finset.mem_filter] at hT
    simp [hT.2, T.2]

/-- **Full rank of the inclusion matrix on a sub-ground set.** If `∑_{T ⊆ R, |T| = s} c(T) = 0`
for every `m`-subset `R` of `Y`, with `s ≤ m`, `s + m ≤ |Y|`, then `c` vanishes on the
`s`-subsets of `Y`. -/
lemma coeff_zero_of_inclusion_sum_zero {n : ℕ} (Y : Finset (Fin n)) {s m : ℕ} (hsm : s ≤ m)
    (hY : s + m ≤ Y.card) (c : Finset (Fin n) → ℝ)
    (h : ∀ R ⊆ Y, R.card = m → ∑ T ∈ R.powersetCard s, c T = 0) :
    ∀ T ⊆ Y, T.card = s → c T = 0 := by
  classical
  set emb : Fin Y.card ↪ Fin n := (Y.orderEmbOfFin rfl).toEmbedding with hemb
  have hrange : ∀ x, x ∈ Y → ∃ i, emb i = x := by
    intro x hx
    have : x ∈ Set.range (Y.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi⟩
  have hmemY : ∀ i, emb i ∈ Y := fun i => Finset.orderEmbOfFin_mem Y rfl i
  -- preimage of a subset of `Y`
  have hpre : ∀ T ⊆ Y, (Finset.univ.filter (fun i => emb i ∈ T)).map emb = T := by
    intro T hT
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hrange x (hT hx)
      exact ⟨i, hx, rfl⟩
  set g : Slice Y.card s → ℝ := fun T' => c (T'.1.map emb) with hg
  have hli := inclusionMatrix_rows_li Y.card s m hsm hY
  have hzero : ∑ T', g T' • (inclusionMatrix Y.card s m).row T' = 0 := by
    funext R'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, inclusionMatrix,
      Pi.zero_apply]
    rw [sum_slice_mul_subset g R'.1]
    have hR := h (R'.1.map emb) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      exact hmemY i) (by rw [Finset.card_map]; exact R'.2)
    rw [Finset.powersetCard_map, Finset.sum_map] at hR
    rw [← hR]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTc := (Finset.mem_powersetCard.mp hT).2
    simp [hTc, hg]
  have hall := (Fintype.linearIndependent_iff.mp hli) g hzero
  intro T hT hTc
  have e := hpre T hT
  set T' := Finset.univ.filter (fun i => emb i ∈ T) with hT'
  have hT'c : T'.card = s := by
    rw [← hTc, ← e, Finset.card_map]
  have := hall ⟨T', hT'c⟩
  simp only [hg] at this
  rwa [e] at this

/-- **Vanishing of coefficients off a member.** If `f(S) = ∑_{T ⊆ S, |T| = t} c(T)` vanishes on
every `k`-set `S` with `|S ∩ A| < t` (`|A| = k`, `t ≤ k`, `2k + t ≤ n`), then `c(T) = 0` for
every `t`-set `T ⊄ A`. -/
lemma coeff_eq_zero_of_not_subset {n k t : ℕ} (htk : t ≤ k) (hn : k + k + t ≤ n)
    (c : Finset (Fin n) → ℝ) (A : Finset (Fin n)) (hA : A.card = k)
    (hf : ∀ S : Finset (Fin n), S.card = k → (S ∩ A).card < t →
      ∑ T ∈ S.powersetCard t, c T = 0) :
    ∀ T : Finset (Fin n), T.card = t → ¬ T ⊆ A → c T = 0 := by
  classical
  have hYc : (Finset.univ \ A).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]
  suffices H : ∀ q, ∀ T : Finset (Fin n), T.card = t → (T ∩ A).card = q → q < t → c T = 0 by
    intro T hT hTA
    refine H _ T hT rfl ?_
    by_contra hge
    push Not at hge
    have : T ∩ A = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hTA (this ▸ Finset.inter_subset_right)
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro T hT hq hqt
  set Q := T ∩ A with hQ
  have hQA : Q ⊆ A := Finset.inter_subset_right
  -- the coefficients `c(Q ∪ U)`, `U ⊆ [n] \ A`
  have key : ∀ U ⊆ Finset.univ \ A, U.card = t - q → c (Q ∪ U) = 0 := by
    refine coeff_zero_of_inclusion_sum_zero (Finset.univ \ A) (s := t - q) (m := k - q)
      (by omega) (by rw [hYc]; omega) (fun U => c (Q ∪ U)) ?_
    intro R hR hRc
    have hRA : Disjoint R A := by
      rw [Finset.disjoint_left]; intro x hx hxA
      exact (Finset.mem_sdiff.mp (hR hx)).2 hxA
    have hQR : Disjoint Q R := Finset.disjoint_of_subset_left hQA hRA.symm
    have hS : (Q ∪ R).card = k := by
      rw [Finset.card_union_of_disjoint hQR, hRc]; omega
    have hSA : (Q ∪ R) ∩ A = Q := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hQA,
        Finset.disjoint_iff_inter_eq_empty.mp hRA, Finset.union_empty]
    have h0 := hf (Q ∪ R) hS (by rw [hSA]; omega)
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun T2 => Q ⊆ T2)] at h0
    have hnot : ∑ T2 ∈ ((Q ∪ R).powersetCard t).filter (fun T2 => ¬ Q ⊆ T2), c T2 = 0 := by
      refine Finset.sum_eq_zero fun T2 hT2 => ?_
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT2
      obtain ⟨⟨hT2S, hT2c⟩, hQT2⟩ := hT2
      have hsub : T2 ∩ A ⊆ Q := by
        intro x hx
        rw [Finset.mem_inter] at hx
        have := hT2S hx.1
        rcases Finset.mem_union.mp this with h | h
        · exact h
        · exact absurd hx.2 (Finset.disjoint_left.mp hRA h)
      have hne : T2 ∩ A ≠ Q := by
        intro heq; apply hQT2; rw [← heq]; exact Finset.inter_subset_left
      have hlt : (T2 ∩ A).card < q := by
        rw [← hq]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      exact ih _ hlt T2 hT2c rfl (by omega)
    rw [hnot, add_zero] at h0
    rw [← h0]
    refine Finset.sum_nbij' (fun U => Q ∪ U) (fun T2 => T2 \ Q) ?_ ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset_union le_rfl hU.1, ?_⟩, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hU.1 hQR), hU.2]
      omega
    · intro T2 hT2
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT2
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        rcases Finset.mem_union.mp (hT2.1.1 hx.1) with h | h
        · exact absurd h hx.2
        · exact h
      · rw [Finset.card_sdiff_of_subset hT2.2, hT2.1.2]; omega
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      exact Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hU.1 hQR)
    · intro T2 hT2
      rw [Finset.mem_filter] at hT2
      exact Finset.union_sdiff_of_subset hT2.2
    · intro U _; rfl
  have hTA : T \ A ⊆ Finset.univ \ A := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
  have hcard : (T \ A).card = t - q := by
    have := Finset.card_sdiff_add_card_inter T A
    rw [← hQ, hq, hT] at this
    omega
  have hu : Q ∪ (T \ A) = T := by
    rw [hQ, Finset.union_comm]; exact Finset.sdiff_union_inter T A
  have := key (T \ A) hTA hcard
  rwa [hu] at this

/-- **Classification**: a `t`-intersecting `k`-uniform family with `|F| ≥ C(n-t,k-t)` whose
indicator has degree `≤ t` is a `t`-star (for `1 ≤ t ≤ k`, `2k + t ≤ n`). -/
theorem isStar_of_hasDegreeAtMost {n k t : ℕ} (htk : t ≤ k) (ht : 1 ≤ t) (hn : k + k + t ≤ n)
    (F : Finset (Finset (Fin n))) (hF : IsUniform k F) (hI : IsTIntersecting t F)
    (hcard : (n - t).choose (k - t) ≤ F.card)
    (hdeg : HasDegreeAtMost t (famIndicator k F)) :
    ∃ S : Finset (Fin n), S.card = t ∧ F = tStar k S := by
  classical
  have hk0 : 0 < k := by omega
  have hkn : k < n := by omega
  have hmem := mem_polyFilt_of_hasDegreeAtMost hk0 hkn hdeg
  rw [polyFilt_eq_indicatorSpanEq n k t htk, indicatorSpanEq_eq_span_rows,
    Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨g, hg⟩ := hmem
  set c : Finset (Fin n) → ℝ := fun T => if h : T.card = t then g ⟨T, h⟩ else 0 with hc
  have hfS : ∀ S : Slice n k, famIndicator k F S = ∑ T ∈ S.1.powersetCard t, c T := by
    intro S
    have := congrFun hg S
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, inclusionMatrix] at this
    rw [← this, sum_slice_mul_subset g S.1]
  -- vanishing off each member
  have hvan : ∀ A ∈ F, ∀ T : Finset (Fin n), T.card = t → ¬ T ⊆ A → c T = 0 := by
    intro A hA
    refine coeff_eq_zero_of_not_subset htk hn c A (hF A hA) ?_
    intro S hS hSA
    have hSF : S ∉ F := fun h => absurd (hI S h A hA) (by omega)
    have := hfS ⟨S, hS⟩
    rw [← this]
    simp [famIndicator, hSF]
  -- `F` is nonempty
  have hM : 0 < (n - t).choose (k - t) := Nat.choose_pos (by omega)
  obtain ⟨A0, hA0⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
  have h1 := hfS ⟨A0, hF A0 hA0⟩
  simp only [famIndicator, hA0, ite_true] at h1
  obtain ⟨T0, hT0, hcT0⟩ : ∃ T0 ∈ A0.powersetCard t, c T0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at h1
    norm_num at h1
  have hT0c := (Finset.mem_powersetCard.mp hT0).2
  have hsub : F ⊆ tStar k T0 := by
    intro A hA
    rw [mem_tStar_iff]
    refine ⟨hF A hA, ?_⟩
    by_contra hT0A
    exact hcT0 (hvan A hA T0 hT0c hT0A)
  refine ⟨T0, hT0c, Finset.eq_of_subset_of_card_le hsub ?_⟩
  exact (card_tStar_le hT0c).trans hcard

/-- `‖f^{>t}‖² = 0` forces degree `≤ t`. -/
lemma hasDegreeAtMost_of_highPart_sq_zero {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) (t : ℕ)
    (f : Slice n k → ℝ) (h : sliceNormSq (highPart t f) = 0) : HasDegreeAtMost t f := by
  classical
  have hN : (0 : ℝ) < (Fintype.card (Slice n k) : ℝ) := by
    rw [Slice.card]; exact_mod_cast Nat.choose_pos hkn.le
  have hsum : ∑ S, highPart t f S ^ 2 = 0 := by
    unfold sliceNormSq avg at h
    rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · exact absurd h hN.ne'
  have hzero : ∀ S, highPart t f S = 0 := by
    intro S
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => sq_nonneg (highPart t f S))).mp hsum S
      (Finset.mem_univ _)
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hfl : f = lowPart t f := by
    funext S
    have := hzero S
    unfold highPart at this
    linarith
  rw [hfl]
  exact lowPart_hasDegreeAtMost_fm hk0 hkn t f

/-- **Exact `t`-EKR with uniqueness** (Wilson 1984), in the range `2k + t ≤ n`,
`(t+1)(k-t+1) < n`: `|F| ≤ C(n-t,k-t)`, with equality only for `t`-stars. -/
theorem ekr_bound_unique {n k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hn : k + k + t ≤ n)
    (hr : (t + 1) * (k - t + 1) < n)
    (F : Finset (Finset (Fin n))) (hF : IsUniform k F) (hI : IsTIntersecting t F) :
    F.card ≤ (n - t).choose (k - t) ∧
      (F.card = (n - t).choose (k - t) → ∃ S : Finset (Fin n), S.card = t ∧ F = tStar k S) := by
  classical
  rcases Nat.eq_or_lt_of_le htk with hkt | hkt
  · -- `k = t`: `F` has at most one member
    subst hkt
    have hle : F.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro A hA B hB
      have h1 := hI A hA B hB
      have hAB : A ∩ B = A :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hF A hA]; exact h1)
      have hBA : A ∩ B = B :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hF B hB]; exact h1)
      rw [← hAB, hBA]
    rw [Nat.sub_self, Nat.choose_zero_right]
    refine ⟨hle, fun h1 => ?_⟩
    obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
    have hA := hF A (Finset.mem_singleton_self A)
    refine ⟨A, hA, ?_⟩
    ext B
    rw [Finset.mem_singleton, mem_tStar_iff]
    constructor
    · rintro rfl; exact ⟨hA, le_rfl⟩
    · rintro ⟨hB, hAB⟩
      exact (Finset.eq_of_subset_of_card_le hAB (by rw [hA, hB])).symm
  · obtain ⟨Cs, hCs, hSF⟩ := stability_fourier_all t ht
    set r := n - (t + 1) * (k - t + 1) with hrdef
    have hSF' := hSF (k := k) (n := n) (r := r) hkt (by omega) (by omega) F hF hI
    rw [avg_famIndicator F hF] at hSF'
    have hNpos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hsq0 : 0 ≤ sliceNormSq (highPart t (famIndicator k F)) := by
      unfold sliceNormSq avg
      exact div_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) (Nat.cast_nonneg _)
    have hT : 0 < Cs * max ((k : ℝ) / r) 1 := mul_pos hCs (lt_of_lt_of_le one_pos (le_max_right _ _))
    have hdef : 0 ≤ ((n - t).choose (k - t) : ℝ) / n.choose k - (F.card : ℝ) / n.choose k := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hle : (F.card : ℝ) ≤ (n - t).choose (k - t) := by
      rw [← sub_div] at hdef
      have := div_nonneg_iff.mp hdef
      rcases this with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · linarith
    refine ⟨by exact_mod_cast hle, fun heq => ?_⟩
    have hzero : sliceNormSq (highPart t (famIndicator k F)) = 0 := by
      have heqR : (F.card : ℝ) = (n - t).choose (k - t) := by exact_mod_cast heq
      rw [heqR, sub_self, mul_zero] at hSF'
      linarith
    exact isStar_of_hasDegreeAtMost htk ht hn F hF hI heq.ge
      (hasDegreeAtMost_of_highPart_sq_zero (by omega) (by omega) t _ hzero)

end EKRUnique

end

end Applications

end

end Invariance.FKMW
