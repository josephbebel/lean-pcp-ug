import Invariance.FKMW.Applications.TEKRStability.Basic
import Slice.Harmonic.Extension.DegreeBound
import Slice.Harmonic.Extension.Filtration
import Slice.YoungBasis.Basic

/-!
# The `(t,1)`-Frankl family is not of degree `≤ t`

A finite-difference argument, used in the last step of the proof of Theorem 9.3 of Filmus,
Kindler, Mossel and Wimmer, *Invariance principle on the slice*.  A function of degree `≤ t` lies
in the span of the monomials `S ↦ [I ⊆ S]`, `|I| ≤ t`, and is killed by the alternating sum over
`t+1` disjoint swaps (`delta_eq_zero_of_hasDegreeAtMost`); for suitable swaps the indicator of
the `(t,1)`-Frankl family has alternating sum `1` (`not_hasDegreeAtMost_frankl`).
-/

namespace Invariance.FKMW

section

namespace Applications
open Slice

open scoped BigOperators

noncomputable section

variable {n k t : ℕ}

/-- A `k`-set `S₀` together with `t+1` disjoint swaps `a i ↦ b i`: the `a i` are distinct points of
`S₀` and the `b i` distinct points outside `S₀`. -/
structure SwapData (n k t : ℕ) where
  S₀ : Finset (Fin n)
  a : Fin (t + 1) → Fin n
  b : Fin (t + 1) → Fin n
  ha_inj : Function.Injective a
  hb_inj : Function.Injective b
  hab : ∀ i j, a i ≠ b j
  ha : ∀ i, a i ∈ S₀
  hb : ∀ i, b i ∉ S₀
  hcard : S₀.card = k

namespace SwapData

variable (D : SwapData n k t)

/-- The set obtained from `S₀` by applying the swaps indexed by `T`. -/
def swapSet (T : Finset (Fin (t + 1))) : Finset (Fin n) :=
  (D.S₀ \ T.image D.a) ∪ T.image D.b

lemma mem_swapSet (T : Finset (Fin (t + 1))) (x : Fin n) :
    x ∈ D.swapSet T ↔ (x ∈ D.S₀ ∧ ¬ ∃ i ∈ T, D.a i = x) ∨ ∃ i ∈ T, D.b i = x := by
  simp only [swapSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]

lemma swapSet_card (T : Finset (Fin (t + 1))) : (D.swapSet T).card = k := by
  have h1 : T.image D.a ⊆ D.S₀ := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact D.ha i
  have hdisj : Disjoint (D.S₀ \ T.image D.a) (T.image D.b) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
    exact D.hb i (Finset.mem_sdiff.mp hx).1
  rw [swapSet, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset h1,
    Finset.card_image_of_injective _ D.ha_inj, Finset.card_image_of_injective _ D.hb_inj,
    D.hcard]
  have : T.card ≤ k := by
    have := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ D.ha_inj, D.hcard] at this
    exact this
  omega

/-- `swapSet T` as an element of the slice `([n] choose k)`. -/
def swapSlice (T : Finset (Fin (t + 1))) : Slice n k := ⟨D.swapSet T, D.swapSet_card T⟩

/-- The `(t+1)`-fold alternating sum `∑_T (-1)^{|T|} f(swapSet T)` along the swaps. -/
def delta (f : Slice n k → ℝ) : ℝ :=
  ∑ T : Finset (Fin (t + 1)), (-1 : ℝ) ^ T.card * f (D.swapSlice T)

lemma delta_add (f g : Slice n k → ℝ) : D.delta (fun S => f S + g S) = D.delta f + D.delta g := by
  unfold delta
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => by ring

lemma delta_smul (c : ℝ) (f : Slice n k → ℝ) : D.delta (fun S => c * f S) = c * D.delta f := by
  unfold delta
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => by ring

lemma delta_zero : D.delta (fun _ => 0) = 0 := by simp [delta]

/-- A set `I` of at most `t` points leaves some swap index untouched. -/
lemma exists_free_index {I : Finset (Fin n)} (hI : I.card ≤ t) :
    ∃ i₀, D.a i₀ ∉ I ∧ D.b i₀ ∉ I := by
  by_contra hcon
  have hall : ∀ i, D.a i ∈ I ∨ D.b i ∈ I := by
    intro i
    by_contra h
    exact hcon ⟨i, fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
  let f : Fin (t + 1) → Fin n := fun i => if D.a i ∈ I then D.a i else D.b i
  have hf : ∀ i, f i ∈ I := by
    intro i
    by_cases h : D.a i ∈ I
    · simp [f, h]
    · simp only [f, h, ite_false]; exact (hall i).resolve_left h
  have hinj : Function.Injective f := by
    intro i j hij
    by_cases hi : D.a i ∈ I <;> by_cases hj : D.a j ∈ I
    · simp only [f, hi, hj, ite_true] at hij; exact D.ha_inj hij
    · simp only [f, hi, hj, ite_true, ite_false] at hij; exact absurd hij (D.hab i j)
    · simp only [f, hi, hj, ite_true, ite_false] at hij; exact absurd hij.symm (D.hab j i)
    · simp only [f, hi, hj, ite_false] at hij; exact D.hb_inj hij
  have := Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset (Fin (t + 1)))) (t := I)
    (fun i _ => hf i) hinj.injOn
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

lemma delta_monomial {I : Finset (Fin n)} (hI : I.card ≤ t) :
    D.delta (indicatorMonomial (m := n) (k := k) I) = 0 := by
  classical
  obtain ⟨i₀, ha0, hb0⟩ := D.exists_free_index hI
  unfold delta
  have huniv : (Finset.univ : Finset (Finset (Fin (t + 1)))) =
      (Finset.univ : Finset (Fin (t + 1))).powerset := by simp
  rw [huniv, show (Finset.univ : Finset (Fin (t + 1))) =
      insert i₀ ((Finset.univ : Finset (Fin (t + 1))).erase i₀) by simp,
    Finset.sum_powerset_insert (Finset.notMem_erase i₀ _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hi₀T : i₀ ∉ T := fun h => Finset.notMem_erase i₀ _ (Finset.mem_powerset.mp hT h)
  have hsame : indicatorMonomial (m := n) (k := k) I (D.swapSlice (insert i₀ T)) =
      indicatorMonomial (m := n) (k := k) I (D.swapSlice T) := by
    unfold indicatorMonomial
    have : I ⊆ D.swapSet (insert i₀ T) ↔ I ⊆ D.swapSet T := by
      constructor <;> intro h x hx
      · have hx' := h hx
        rw [mem_swapSet] at hx' ⊢
        have hxa : x ≠ D.a i₀ := fun e => ha0 (e ▸ hx)
        have hxb : x ≠ D.b i₀ := fun e => hb0 (e ▸ hx)
        rcases hx' with ⟨h1, h2⟩ | ⟨i, hi, hix⟩
        · left
          refine ⟨h1, fun ⟨i, hi, hix⟩ => h2 ⟨i, Finset.mem_insert_of_mem hi, hix⟩⟩
        · right
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact absurd hix.symm hxb
          · exact ⟨i, hi', hix⟩
      · have hx' := h hx
        rw [mem_swapSet] at hx' ⊢
        rcases hx' with ⟨h1, h2⟩ | ⟨i, hi, hix⟩
        · left
          refine ⟨h1, fun ⟨i, hi, hix⟩ => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact ha0 (hix ▸ hx)
          · exact h2 ⟨i, hi', hix⟩
        · right; exact ⟨i, Finset.mem_insert_of_mem hi, hix⟩
    by_cases h : I ⊆ D.swapSet T
    · have h2 := this.mpr h
      simp [swapSlice, h, h2]
    · have h2 : ¬ I ⊆ D.swapSet (insert i₀ T) := fun h' => h (this.mp h')
      simp [swapSlice, h, h2]
  rw [Finset.card_insert_of_notMem hi₀T, hsame]
  ring

end SwapData

lemma delta_eq_zero_of_mem_span (D : SwapData n k t) {g : Slice n k → ℝ}
    (hmem : g ∈ indicatorSpanLe n k t) : D.delta g = 0 := by
  unfold indicatorSpanLe at hmem
  induction hmem using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨I, hI, rfl⟩ := hf
    exact D.delta_monomial hI
  | zero => exact D.delta_zero
  | add f g _ _ hf hg =>
    exact (show D.delta (f + g) = D.delta f + D.delta g from D.delta_add f g).trans
      (by rw [hf, hg]; ring)
  | smul c f _ hf =>
    exact (show D.delta (c • f) = c * D.delta f from D.delta_smul c f).trans (by rw [hf]; ring)

/-- A function of degree `≤ t`, with `t ≤ min(k, n-k)`, is killed by every `SwapData.delta`. -/
lemma delta_eq_zero_of_hasDegreeAtMost (D : SwapData n k t)
    {g : Slice n k → ℝ} (hdeg : HasDegreeAtMost t g) (ht : t ≤ harmonicExtensionDegree g) :
    D.delta g = 0 := by
  have hpoly := harmonicExtension_hasDegreeAtMost g t ht hdeg
  have hmem := restrictSlice_mem_indicatorSpanLe_of_hasDegreeAtMost (n := n) (r := k)
    (toMultilinearPoly (harmonicExtension g)) t hpoly
  rw [restrictSlice_toMultilinearPoly_harmonicExtension] at hmem
  exact delta_eq_zero_of_mem_span D hmem

lemma exists_frankl_swapData {t k r : ℕ} (hk : t + 1 ≤ k)
    (hn : n = (t + 1) * (k - t + 1) + r) (hr : 0 < r) {U : Finset (Fin n)} (hU : U.card = t + 2) :
    ∃ (D : SwapData n k t) (U' : Finset (Fin n)), U' ⊆ U ∧ U'.card = t + 1 ∧
      D.S₀ ∩ U = U' ∧ (∀ i, D.b i ∉ U) ∧ Finset.univ.image D.a = U' := by
  classical
  have hnk : k + t + 2 ≤ n := by
    obtain ⟨j, rfl⟩ : ∃ j, k = t + j + 1 := ⟨k - t - 1, by omega⟩
    have h1 : t + j + 1 - t + 1 = j + 2 := by omega
    rw [h1] at hn
    nlinarith [Nat.zero_le (t * j)]
  obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  set U' : Finset (Fin n) := U.erase u with hU'def
  have hU'c : U'.card = t + 1 := by
    rw [hU'def, Finset.card_erase_of_mem hu, hU]; rfl
  have hU'U : U' ⊆ U := Finset.erase_subset _ _
  have hUc : (Uᶜ).card = n - (t + 2) := by
    rw [Finset.card_compl, Fintype.card_fin, hU]
  obtain ⟨W, hWsub, hWc⟩ := Finset.exists_subset_card_eq (s := Uᶜ) (n := k - (t + 1))
    (by rw [hUc]; omega)
  have hWU : ∀ x ∈ W, x ∉ U := fun x hx => by simpa using hWsub hx
  have hdisj1 : Disjoint U' W := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hWU x hx2 (hU'U hx1)
  have hdisj2 : Disjoint W U := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hWU x hx1 hx2
  set R : Finset (Fin n) := (W ∪ U)ᶜ with hRdef
  have hRc : R.card = n - (k - (t + 1) + (t + 2)) := by
    rw [hRdef, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj2, hWc, hU]
  obtain ⟨B, hBsub, hBc⟩ := Finset.exists_subset_card_eq (s := R) (n := t + 1)
    (by rw [hRc]; omega)
  have hBR : ∀ x ∈ B, x ∉ W ∧ x ∉ U := fun x hx => by
    have := hBsub hx
    rw [hRdef, Finset.mem_compl, Finset.mem_union] at this
    push Not at this
    exact this
  let a : Fin (t + 1) ↪o Fin n := U'.orderEmbOfFin hU'c
  let b : Fin (t + 1) ↪o Fin n := B.orderEmbOfFin hBc
  have ha_mem : ∀ i, a i ∈ U' := fun i => Finset.orderEmbOfFin_mem U' hU'c i
  have hb_mem : ∀ i, b i ∈ B := fun i => Finset.orderEmbOfFin_mem B hBc i
  let D : SwapData n k t :=
    { S₀ := U' ∪ W
      a := fun i => a i
      b := fun i => b i
      ha_inj := a.injective
      hb_inj := b.injective
      hab := fun i j h => (hBR _ (hb_mem j)).2 (h ▸ hU'U (ha_mem i))
      ha := fun i => Finset.mem_union_left _ (ha_mem i)
      hb := fun i h => by
        rcases Finset.mem_union.mp h with h | h
        · exact (hBR _ (hb_mem i)).2 (hU'U h)
        · exact (hBR _ (hb_mem i)).1 h
      hcard := by
        rw [Finset.card_union_of_disjoint hdisj1, hU'c, hWc]; omega }
  refine ⟨D, U', hU'U, hU'c, ?_, fun i => (hBR _ (hb_mem i)).2, ?_⟩
  · show (U' ∪ W) ∩ U = U'
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU'U,
      Finset.disjoint_iff_inter_eq_empty.mp hdisj2, Finset.union_empty]
  · show Finset.univ.image (fun i => a i) = U'
    exact Finset.image_orderEmbOfFin_univ U' hU'c

lemma delta_frankl {t k : ℕ} (D : SwapData n k t) {U U' : Finset (Fin n)} (hU'U : U' ⊆ U)
    (hU'c : U'.card = t + 1) (hS0 : D.S₀ ∩ U = U') (hbU : ∀ i, D.b i ∉ U)
    (himg : Finset.univ.image D.a = U') :
    D.delta (famIndicator k (franklFamily t k U)) = 1 := by
  classical
  have hval : ∀ T : Finset (Fin (t + 1)),
      famIndicator k (franklFamily t k U) (D.swapSlice T) = if T = ∅ then 1 else 0 := by
    intro T
    have hinter : D.swapSet T ∩ U = U' \ T.image D.a := by
      ext x
      simp only [Finset.mem_inter, SwapData.mem_swapSet, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨h1 | ⟨i, -, hix⟩, hxU⟩
        · refine ⟨?_, fun ⟨i, hi, hix⟩ => h1.2 ⟨i, hi, hix⟩⟩
          rw [← hS0]; exact Finset.mem_inter.mpr ⟨h1.1, hxU⟩
        · exact absurd (hix ▸ hxU) (hbU i)
      · rintro ⟨hx1, hx2⟩
        have : x ∈ D.S₀ ∩ U := hS0 ▸ hx1
        exact ⟨Or.inl ⟨(Finset.mem_inter.mp this).1, hx2⟩, (Finset.mem_inter.mp this).2⟩
    have himgsub : T.image D.a ⊆ U' := by
      intro x hx
      rw [← himg]
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hcard : (D.swapSet T ∩ U).card = t + 1 - T.card := by
      rw [hinter, Finset.card_sdiff_of_subset himgsub, hU'c,
        Finset.card_image_of_injective _ D.ha_inj]
    unfold famIndicator
    by_cases hT : T = ∅
    · have : (D.swapSlice T).1 ∈ franklFamily t k U := by
        simp only [franklFamily, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, (D.swapSlice T).2⟩, ?_⟩
        show t + 1 ≤ (D.swapSet T ∩ U).card
        rw [hcard, hT]; simp
      rw [if_pos this, if_pos hT]
    · have : (D.swapSlice T).1 ∉ franklFamily t k U := by
        intro h
        simp only [franklFamily, Finset.mem_filter, Finset.mem_powersetCard] at h
        have h2 : t + 1 ≤ (D.swapSet T ∩ U).card := h.2
        rw [hcard] at h2
        have : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
        omega
      rw [if_neg this, if_neg hT]
  unfold SwapData.delta
  simp_rw [hval]
  simp

/-- **The `(t,1)`-Frankl indicator has degree `> t`**: for `k ≥ t + 1`,
`n = (t+1)(k-t+1) + r` with `r > 0` and `|U| = t + 2`, the indicator of the `(t,1)`-Frankl family
of `U` is not of degree `≤ t`. -/
theorem not_hasDegreeAtMost_frankl {t k r : ℕ} (hk : t + 1 ≤ k) (hn : n = (t + 1) * (k - t + 1) + r)
    (hr : 0 < r) {U : Finset (Fin n)} (hU : U.card = t + 2) :
    ¬ HasDegreeAtMost t (famIndicator k (franklFamily t k U)) := by
  intro hdeg
  obtain ⟨D, U', hU'U, hU'c, hS0, hbU, himg⟩ := exists_frankl_swapData hk hn hr hU
  have hnk : k + t + 2 ≤ n := by
    obtain ⟨j, rfl⟩ : ∃ j, k = t + j + 1 := ⟨k - t - 1, by omega⟩
    have h1 : t + j + 1 - t + 1 = j + 2 := by omega
    rw [h1] at hn
    nlinarith [Nat.zero_le (t * j)]
  have hHE : t ≤ harmonicExtensionDegree (famIndicator k (franklFamily t k U)) := by
    unfold harmonicExtensionDegree
    omega
  have h0 := delta_eq_zero_of_hasDegreeAtMost D hdeg hHE
  rw [delta_frankl D hU'U hU'c hS0 hbU himg] at h0
  norm_num at h0

end

end Applications

end

end Invariance.FKMW
