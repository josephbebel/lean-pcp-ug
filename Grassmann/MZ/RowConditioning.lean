import Grassmann.MZ.RestrictionReduction
import Grassmann.MZ.RowProbability

/-!
# Lemma A.17 of Minzer–Zheng: row conditioning

The row-conditioning step of Lemma A.17 of Minzer–Zheng, *Near optimal alphabet-soundness tradeoff
PCPs*. Averaging `colIndicator` of `[v | N]` over a nonempty fiber `{N : X * N = Y}` is bounded by a
constant times the average over all tails whose columns lie in `H = X⁻¹(range Y)`: with factor `2`
when `j < b` (`rowConditioning_bound`) and factor `4` in general (`rowConditioning_bound_four`).
-/

noncomputable section

namespace Grassmann.MZ

open EKL

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem range_le_range_of_nonempty_fiber {n b j : ℕ}
    (X : Matrix (Fin j) (Fin n) K) (Y : Matrix (Fin j) (Fin b) K)
    (hne : (Finset.univ.filter
      (fun N : Matrix (Fin n) (Fin b) K => X * N = Y)).Nonempty) :
    LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin := by
  obtain ⟨N, hN⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hN
  rw [← hN, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- The unrestricted sum of a nonnegative function dominates its sum over the tuples whose
images under `g` span the whole space. -/
theorem sum_filter_span_le_sum {E J : Type*} [AddCommGroup J] [Module K J]
    [Fintype E] [Fintype J]
    {b : ℕ} (g : E → J) (f : (Fin b → E) → ℝ)
    (hf : ∀ t, 0 ≤ f t) :
    (∑ t ∈ Finset.univ.filter
      (fun t : Fin b → E =>
        Submodule.span K (Set.range (fun k => g (t k))) = ⊤), f t) ≤
      ∑ t : Fin b → E, f t := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro t ht hnot
  exact hf t

/-! ## Row conditioning

The statements keep the paper's full source fiber `{N : X * N = Y}` and its target `Y`
explicit. -/

/-- Row conditioning with the exact loss factor: for a nonempty fiber `{N : X * N = Y}`, the
fiber average of `colIndicator`, times the probability that a random `dim(range Y) × b` matrix
has independent rows, is at most the average over all tails with columns in
`H = X⁻¹(range Y)`. -/
theorem rowConditioning_mul_probability_le {n a b j : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K)))
    (v : Matrix (Fin n) (Fin a) K) (X : Matrix (Fin j) (Fin n) K)
    (Y : Matrix (Fin j) (Fin b) K)
    (hne : (Finset.univ.filter
      (fun N : Matrix (Fin n) (Fin b) K => X * N = Y)).Nonempty) :
    let H : Submodule K (Fin n → K) :=
      (LinearMap.range Y.mulVecLin).comap X.mulVecLin
    letI : Fintype H := Fintype.ofFinite H
    EKL.avgOn (Finset.univ.filter
        (fun N : Matrix (Fin n) (Fin b) K => X * N = Y))
        (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N)) *
      ((Nat.card {M : Matrix
          (Fin (Module.finrank K (LinearMap.range Y.mulVecLin))) (Fin b) K //
          LinearIndependent K (fun i => M i)} : ℝ) /
          (Fintype.card K : ℝ) ^ (Module.finrank K (LinearMap.range Y.mulVecLin) * b)) ≤ EKL.avgOn Finset.univ
    (fun t : Fin b → H =>
          colIndicator (a + b) 𝓛
            (fixedPrefixConcat v (fun x k => (t k : Fin n → K) x))) := by
  dsimp
  let J : Submodule K (Fin j → K) := LinearMap.range Y.mulVecLin
  let H : Submodule K (Fin n → K) := J.comap X.mulVecLin
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype J := Fintype.ofFinite J
  have hJ : J ≤ LinearMap.range X.mulVecLin := by
    simpa [J] using range_le_range_of_nonempty_fiber X Y hne
  let g : H →ₗ[K] J :=
    (X.mulVecLin.domRestrict H).codRestrict J (fun h => h.property)
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hJ y.property)
    let h : H := ⟨x, by
      change X.mulVecLin x ∈ J
      rw [hx]
      exact y.property⟩
    refine ⟨h, ?_⟩
    apply Subtype.ext
    exact hx
  let f : (Fin b → H) → ℝ := fun t =>
    colIndicator (a + b) 𝓛
      (fixedPrefixConcat v (fun x k => (t k : Fin n → K) x))
  let spanEvent : Finset (Fin b → H) := Finset.univ.filter
    (fun t => Submodule.span K (Set.range (fun k => g (t k))) = ⊤)
  have hEventSum :
      (∑ t ∈ spanEvent, f t) =
        (EKL.avgOn (Finset.univ.filter
          (fun N : Matrix (Fin n) (Fin b) K => X * N = Y))
          (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N))) *
          spanEvent.card := by
    let NofY : (Fin b → J) → Matrix (Fin j) (Fin b) K :=
      fun y i k => (y k : Fin j → K) i
    have hNofY (y : Fin b → J)
        (hy : Submodule.span K (Set.range y) = ⊤) :
        LinearMap.range (NofY y).mulVecLin = J := by
      rw [Matrix.range_mulVecLin]
      change Submodule.span K (Set.range (fun k => (y k : Fin j → K))) = J
      have hmap := congrArg (Submodule.map J.subtype) hy
      simp only [Submodule.map_span, ← Set.range_comp', Submodule.map_top,
        Submodule.range_subtype] at hmap
      exact hmap
    have hfiberMean : ∀ y : Fin b → J,
        Submodule.span K (Set.range y) = ⊤ →
        EKL.avgOn (Finset.univ.filter
          (fun t : Fin b → H => (fun k => g (t k)) = y)) f =
          EKL.avgOn (Finset.univ.filter
            (fun N : Matrix (Fin n) (Fin b) K => X * N = NofY y))
            (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N)) := by
      intro y hy
      let e : {t : Fin b → H // (fun k => g (t k)) = y} ≃
          {N : Matrix (Fin n) (Fin b) K // X * N = NofY y} := by
        refine
          { toFun := fun t => ⟨fun x k => (t.1 k : Fin n → K) x, ?_⟩
            invFun := fun N => ⟨(fun k =>
              ⟨N.1.col k, ?_⟩), ?_⟩
            left_inv := ?_
            right_inv := ?_ }
        · ext i k
          have hk := congrFun t.2 k
          exact congrFun (congrArg Subtype.val hk) i
        · change X.mulVecLin (N.1.col _) ∈ J
          change (X * N.1).col _ ∈ J
          rw [N.2]
          exact (y _).property
        · funext k
          apply Subtype.ext
          funext i
          exact congrArg (fun M : Matrix (Fin j) (Fin b) K => M i k) N.2
        · intro t
          apply Subtype.ext
          funext k
          apply Subtype.ext
          rfl
        · intro N
          apply Subtype.ext
          rfl
      have hc := Fintype.card_congr e
      simp only [Fintype.card_subtype] at hc
      have hs := Fintype.sum_equiv e (fun t => f t.1)
        (fun N => colIndicator (a+b) 𝓛 (fixedPrefixConcat v N.1)) (fun _ => rfl)
      rw [← Finset.sum_subtype (Finset.univ.filter
        (fun t : Fin b → H => (fun k => g (t k)) = y)) (fun _ => by simp) f] at hs
      rw [← Finset.sum_subtype (Finset.univ.filter
        (fun N : Matrix (Fin n) (Fin b) K => X*N=NofY y))
        (fun _ => by simp) (fun N => colIndicator (a+b) 𝓛 (fixedPrefixConcat v N))] at hs
      unfold EKL.avgOn
      rw [hs, hc]
    let T : Finset (Fin b → J) := Finset.univ.filter
      (fun y => Submodule.span K (Set.range y) = ⊤)
    have hmaps : ∀ t ∈ spanEvent, (fun k => g (t k)) ∈ T := by
      intro t ht
      simp [T, spanEvent] at ht ⊢
      exact ht
    have hsum := Finset.sum_fiberwise_of_maps_to hmaps f
    have hcard := Finset.card_eq_sum_card_fiberwise hmaps
    have hterm : ∀ y ∈ T,
        (∑ t ∈ spanEvent.filter (fun t => (fun k => g (t k)) = y), f t) =
          (EKL.avgOn (Finset.univ.filter
            (fun N : Matrix (Fin n) (Fin b) K => X * N = Y))
            (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N))) *
            (spanEvent.filter (fun t => (fun k => g (t k)) = y)).card := by
      intro y hy
      have heqfilter : spanEvent.filter (fun t => (fun k => g (t k)) = y) =
          Finset.univ.filter (fun t : Fin b → H => (fun k => g (t k)) = y) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; exact h.2
        · intro h
          refine ⟨?_, h⟩
          have ht : Submodule.span K
              (Set.range (fun k => g (t k))) = ⊤ := by
            rw [h]
            exact (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
      rw [heqfilter]
      have hyspan := (Finset.mem_filter.mp hy).2
      have hm := hfiberMean y hyspan
      have hs := avgOn_fixedPrefixConcat_eq_of_range_eq 𝓛 v X Y (NofY y)
        (hNofY y hyspan).symm
      have hmean := hm.trans hs.symm
      let s : Finset (Fin b → H) := Finset.univ.filter
        (fun t => (fun k => g (t k)) = y)
      by_cases hempty : s = ∅
      · simp [s, hempty]
      · have hcard : s.card ≠ 0 := Nat.ne_of_gt
          (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty))
        unfold EKL.avgOn at hmean
        exact (div_eq_iff (Nat.cast_ne_zero.mpr hcard)).mp hmean
    rw [← hsum]
    rw [Finset.sum_congr rfl (fun y hy => hterm y hy)]
    rw [hcard]
    rw [Nat.cast_sum]
    rw [← Finset.mul_sum]
  have hnonneg : ∀ t, 0 ≤ f t := by
    intro t
    rcases colIndicator_mem_zero_one (a + b) 𝓛
      (fixedPrefixConcat v (fun x k => (t k : Fin n → K) x)) with h | h
    · change 0 ≤ colIndicator (a + b) 𝓛
        (fixedPrefixConcat v (fun x k => (t k : Fin n → K) x))
      simp [h]
    · change 0 ≤ colIndicator (a + b) 𝓛
        (fixedPrefixConcat v (fun x k => (t k : Fin n → K) x))
      simp [h]
  have hsum := sum_filter_span_le_sum (K := K)
    (fun t : H => g t) f hnonneg
  have hprob := spanning_tuple_probability_eq g hsurj (b := b)
  unfold EKL.avgOn at hEventSum ⊢
  have hprob' : (spanEvent.card : ℝ) /
      (Fintype.card (Fin b → H) : ℝ) =
      ((Nat.card {M : Matrix
          (Fin (Module.finrank K (LinearMap.range Y.mulVecLin))) (Fin b) K //
          LinearIndependent K (fun i => M i)} : ℝ) /
          (Fintype.card K : ℝ) ^ (Module.finrank K (LinearMap.range Y.mulVecLin) * b)) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, spanEvent] using hprob
  change (∑ t ∈ spanEvent, f t) ≤ ∑ t, f t at hsum
  rw [hEventSum] at hsum
  have hden : (0 : ℝ) < Fintype.card (Fin b → H) := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum hden.le
  rw [mul_div_assoc] at hdiv
  have hleft :
      (∑ x with X * x = Y, (fun N => colIndicator (a + b) 𝓛
        (fixedPrefixConcat v N)) x) /
          (Finset.univ.filter
            (fun N : Matrix (Fin n) (Fin b) K => X * N = Y)).card *
        ((spanEvent.card : ℝ) / (Fintype.card (Fin b → H) : ℝ)) =
      EKL.avgOn (Finset.univ.filter
        (fun N : Matrix (Fin n) (Fin b) K => X * N = Y))
        (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N)) *
        ((spanEvent.card : ℝ) / (Fintype.card (Fin b → H) : ℝ)) := by
    rfl
  rw [hleft] at hdiv
  rw [hprob'] at hdiv
  exact hdiv

/-- Row conditioning with factor `2`: if `j < b` and the fiber `{N : X * N = Y}` is nonempty, its
average of `colIndicator` is at most twice the average over all tails with columns in
`H = X⁻¹(range Y)`. -/
theorem rowConditioning_bound {n a b j : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K)))
    (v : Matrix (Fin n) (Fin a) K) (X : Matrix (Fin j) (Fin n) K)
    (Y : Matrix (Fin j) (Fin b) K) (hjb : j < b)
    (hne : (Finset.univ.filter
      (fun N : Matrix (Fin n) (Fin b) K => X * N = Y)).Nonempty) :
    let H : Submodule K (Fin n → K) :=
      (LinearMap.range Y.mulVecLin).comap X.mulVecLin
    letI : Fintype H := Fintype.ofFinite H
    EKL.avgOn (Finset.univ.filter
        (fun N : Matrix (Fin n) (Fin b) K => X * N = Y))
        (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N)) ≤
      2 * EKL.avgOn Finset.univ
    (fun t : Fin b → H =>
          colIndicator (a + b) 𝓛
            (fixedPrefixConcat v (fun x k => (t k : Fin n → K) x))) := by
  dsimp
  have h := rowConditioning_mul_probability_le 𝓛 v X Y hne
  dsimp at h
  have hd : Module.finrank K (LinearMap.range Y.mulVecLin) < b := by
    have hd := Submodule.finrank_le (LinearMap.range Y.mulVecLin)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    omega
  have hp := independent_row_probability_half (K := K) hd
  have hn : 0 ≤ EKL.avgOn (Finset.univ.filter
      (fun N : Matrix (Fin n) (Fin b) K => X * N = Y))
      (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N)) := by
    unfold EKL.avgOn
    apply div_nonneg
    · exact Finset.sum_nonneg fun N _ => by
        rcases colIndicator_mem_zero_one (a + b) 𝓛 (fixedPrefixConcat v N) with h | h <;>
          simp [h]
    · positivity
  have hm := mul_le_mul_of_nonneg_left hp hn
  nlinarith

/-- Row conditioning with factor `4`, with no relation between `j` and `b`: the average of
`colIndicator` over a nonempty fiber `{N : X * N = Y}` is at most four times the average over
all tails with columns in `H = X⁻¹(range Y)`. -/
theorem rowConditioning_bound_four {n a b j : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K)))
    (v : Matrix (Fin n) (Fin a) K) (X : Matrix (Fin j) (Fin n) K)
    (Y : Matrix (Fin j) (Fin b) K)
    (hne : (Finset.univ.filter
      (fun N : Matrix (Fin n) (Fin b) K => X * N = Y)).Nonempty) :
    let H : Submodule K (Fin n → K) :=
      (LinearMap.range Y.mulVecLin).comap X.mulVecLin
    letI : Fintype H := Fintype.ofFinite H
    EKL.avgOn (Finset.univ.filter
        (fun N : Matrix (Fin n) (Fin b) K => X * N = Y))
        (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N)) ≤
      4 * EKL.avgOn Finset.univ
    (fun t : Fin b → H =>
          colIndicator (a + b) 𝓛
            (fixedPrefixConcat v (fun x k => (t k : Fin n → K) x))) := by
  dsimp
  have h := rowConditioning_mul_probability_le 𝓛 v X Y hne
  dsimp at h
  have hd : Module.finrank K (LinearMap.range Y.mulVecLin) ≤ b := by
    rw [Matrix.finrank_range_mulVecLin]; exact Y.rank_le_width
  have hp := independent_row_probability_quarter (K := K) hd
  have hn : 0 ≤ EKL.avgOn (Finset.univ.filter
      (fun N : Matrix (Fin n) (Fin b) K => X * N = Y))
      (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N)) := by
    unfold EKL.avgOn
    apply div_nonneg
    · exact Finset.sum_nonneg fun N _ => by
        rcases colIndicator_mem_zero_one (a + b) 𝓛 (fixedPrefixConcat v N) with h | h <;>
          simp [h]
    · positivity
  have hm := mul_le_mul_of_nonneg_left hp hn
  nlinarith

end Grassmann.MZ
