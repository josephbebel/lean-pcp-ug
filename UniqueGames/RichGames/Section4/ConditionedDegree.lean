import UniqueGames.RichGames.Section4.IndexSurgery
import UniqueGames.RichGames.Section4.LowDegreeReal

/-!
# The conditioned degree step in Lemma 4.9

In the proof of Lemma 4.9 of Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141), a
random 2-to-1 map is conditioned on the fibre `{i, i'} ↦ j`; what remains is a 2-to-1 map on the
other `2(n-1)` points, which `condInsertMap` inserts the fibre into. This file shows that for
fixed points `x, x'` and reals `r, r'` the square
`(r f^{≤d}(π⁻¹(x)) - r' f^{≤d}(π⁻¹(x')))²` is, as a function of the reduced map, of degree at
most `2d` in the sense of Definition 2.10 (`condInsert_lowDegree_linear_sq_mem_degreeLE`).

The proof expands `f^{≤d}` in characters. A product of two characters of degree at most `d`
depends on the map only through its values on the union of their supports, at most `2d` points,
and every function of the values of a 2-to-1 map at `k ≤ 2d` points has degree at most `2d`
(`sourceCylinder_mem_twoToOneDegreeLE`).
-/

namespace UniqueGames.RichGames
open Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- The indicator that a 2-to-1 map sends the `k ≤ 2d` points `S a` to the prescribed values
`T a` lies in `V_{2d}(S_{2n,n})` (for `2d ≤ n`). -/
theorem partialCondition_mem_twoToOneDegreeLE {n d k : ℕ} (hdk : k ≤ 2 * d)
    (hdn : 2 * d ≤ n) (S : Fin k → Fin (2 * n)) (T : Fin k → Fin n) :
    (fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
      if ∀ a, π.1 (S a) = T a then (1 : ℝ) else 0) ∈ twoToOneDegreeLE n (2 * d) := by
  classical
  by_cases hfeasible : ∃ π : TwoToOne (Fin (2 * n)) (Fin n),
      ∀ a, π.1 (S a) = T a
  · obtain ⟨π₀, hπ₀⟩ := hfeasible
    have hfiber_nonempty :
        (pairSpecCompletionFiber (d := d) S T π₀).Nonempty := by
      obtain ⟨S₁, S₂, T', hpair, hT', hfull, hext⟩ :=
        exists_pairSystem_extending_partial hdk hdn S T hπ₀
      let q : PairSpec n d := ((S₁, S₂), T')
      have hq : q ∈ pairSpecCompletions S T := by
        rw [pairSpecCompletions, mem_filter]
        refine ⟨mem_univ _, hpair, hT', hext, ?_⟩
        exact ⟨π₀, by
          rw [mem_filter]
          exact ⟨mem_univ _, hfull⟩⟩
      refine ⟨q, ?_⟩
      rw [pairSpecCompletionFiber, mem_filter]
      exact ⟨hq, hfull⟩
    let c : ℕ := (pairSpecCompletionFiber (d := d) S T π₀).card
    have hc : 0 < c := by
      exact Finset.card_pos.2 hfiber_nonempty
    let A : TwoToOne (Fin (2 * n)) (Fin n) → ℝ := fun π =>
      ∑ q ∈ pairSpecCompletions (d := d) S T,
        twoToOneMonomial q.1.1 q.1.2 q.2 π
    have hA_def : A =
        ∑ q ∈ pairSpecCompletions (d := d) S T,
          twoToOneMonomial q.1.1 q.1.2 q.2 := by
      funext π
      simp [A, Finset.sum_apply]
    have hA_mem : A ∈ twoToOneDegreeLE n (2 * d) := by
      rw [hA_def]
      refine Submodule.sum_mem (twoToOneDegreeLE n (2 * d)) ?_
      intro q hq
      rw [pairSpecCompletions] at hq
      have hq' := mem_filter.1 hq
      exact Submodule.subset_span ⟨2 * d, le_rfl, q.1.1, q.1.2, q.2, hq'.2.1, hq'.2.2.1, rfl⟩
    have hfilter (π : TwoToOne (Fin (2 * n)) (Fin n)) :
        (pairSpecCompletions (d := d) S T).filter
            (fun q => ∀ a, π.1 (q.1.1 a) = q.2 a ∧ π.1 (q.1.2 a) = q.2 a) =
          pairSpecCompletionFiber (d := d) S T π := by
      rw [pairSpecCompletionFiber]
      apply Finset.filter_congr
      intro q hq
      rfl
    have hA_card (π : TwoToOne (Fin (2 * n)) (Fin n)) :
        A π = (pairSpecCompletionFiber (d := d) S T π).card := by
      rw [hA_def, Finset.sum_apply]
      simp only [twoToOneMonomial]
      rw [Finset.sum_boole]
      rw [hfilter]
    have hA_eval (π : TwoToOne (Fin (2 * n)) (Fin n))
        (hπ : ∀ a, π.1 (S a) = T a) : A π = c := by
      rw [hA_card, show (pairSpecCompletionFiber (d := d) S T π).card = c by
        exact card_pairSpecCompletions_fiber_eq S T π π₀ hπ hπ₀]
    have hA_zero (π : TwoToOne (Fin (2 * n)) (Fin n))
        (hπ : ¬ ∀ a, π.1 (S a) = T a) : A π = 0 := by
      rw [hA_card]
      have hempty : pairSpecCompletionFiber (d := d) S T π = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.1
        intro hne
        obtain ⟨q, hq⟩ := hne
        rw [pairSpecCompletionFiber, mem_filter] at hq
        have hq' := mem_filter.1 (show q ∈ pairSpecCompletions (d := d) S T by exact hq.1)
        apply hπ
        intro a
        obtain ⟨b, hb, hTb⟩ := hq'.2.2.2.1 a
        rcases hb with hb | hb
        · rw [hb, hTb]
          exact (hq.2 b).1
        · rw [hb, hTb]
          exact (hq.2 b).2
      rw [hempty, card_empty]
      norm_num
    have hcR : (c : ℝ) ≠ 0 := by
      exact_mod_cast hc.ne'
    have hEq :
        (fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
          if ∀ a, π.1 (S a) = T a then (1 : ℝ) else 0)
          = (c : ℝ)⁻¹ • A := by
      funext π
      by_cases hπ : ∀ a, π.1 (S a) = T a
      · rw [ite_eq_left hπ]
        change (1 : ℝ) = (c : ℝ)⁻¹ * A π
        rw [hA_eval π hπ]
        field_simp
      · rw [ite_eq_right hπ]
        change (0 : ℝ) = (c : ℝ)⁻¹ * A π
        rw [hA_zero π hπ]
        simp
    rw [hEq]
    exact Submodule.smul_mem _ _ hA_mem
  · have hzero :
        (fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
          if ∀ a, π.1 (S a) = T a then (1 : ℝ) else 0) = 0 := by
      funext π
      by_cases hπ : ∀ a, π.1 (S a) = T a
      · exact False.elim (hfeasible ⟨π, hπ⟩)
      · simp [hπ]
    rw [hzero]
    exact Submodule.zero_mem _

/-- Every function of the values of a 2-to-1 map at `k ≤ 2d` points `S a` lies in
`V_{2d}(S_{2n,n})` (for `2d ≤ n`): it is a linear combination of the indicators of
`partialCondition_mem_twoToOneDegreeLE`. -/
theorem sourceCylinder_mem_twoToOneDegreeLE {n d k : ℕ} (hdk : k ≤ 2 * d)
    (hdn : 2 * d ≤ n) (S : Fin k → Fin (2 * n))
    (h : (Fin k → Fin n) → ℝ) :
    (fun π : TwoToOne (Fin (2 * n)) (Fin n) => h (fun a => π.1 (S a)))
      ∈ twoToOneDegreeLE n (2 * d) := by
  classical
  let I (T : Fin k → Fin n) : TwoToOne (Fin (2 * n)) (Fin n) → ℝ := fun π =>
    if ∀ a, π.1 (S a) = T a then (1 : ℝ) else 0
  have hI (T : Fin k → Fin n) : I T ∈ twoToOneDegreeLE n (2 * d) := by
    exact partialCondition_mem_twoToOneDegreeLE hdk hdn S T
  have hfun :
      (fun π : TwoToOne (Fin (2 * n)) (Fin n) => h (fun a => π.1 (S a))) =
        ∑ T : Fin k → Fin n, h T • I T := by
    funext π
    rw [Finset.sum_apply]
    change h (fun a => π.1 (S a)) = ∑ T : Fin k → Fin n, h T * I T π
    let v : Fin k → Fin n := fun a => π.1 (S a)
    have hsum :
        (∑ T : Fin k → Fin n, h T * (if v = T then (1 : ℝ) else 0)) = h v := by
      simp
    calc
      h (fun a => π.1 (S a)) = h v := by rfl
      _ = ∑ T : Fin k → Fin n, h T * (if v = T then (1 : ℝ) else 0) := hsum.symm
      _ = ∑ T : Fin k → Fin n, h T * (if ∀ a, v a = T a then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro T hT
        by_cases hTv : v = T
        · subst T
          simp
        · have hTv' : ¬ ∀ a, v a = T a := by
            intro hcontra
            apply hTv
            funext a
            exact hcontra a
          simp [hTv, hTv']
      _ = ∑ T : Fin k → Fin n, h T * I T π := by
        apply Finset.sum_congr rfl
        intro T hT
        simp only [I]
        rfl
  rw [hfun]
  simpa using
    (Submodule.sum_mem (twoToOneDegreeLE n (2 * d))
      (t := (Finset.univ : Finset (Fin k → Fin n)))
      (f := fun T => h T • I T) (fun T hT => Submodule.smul_mem _ (h T) (hI T)))

/-- A character `χ_α` takes the same value at two points that agree on the support of `α`. -/
theorem longCodeChar_eq_of_eq_on_support {q R : ℕ} [NeZero q]
    (α z z' : LongCodePoint q R)
    (h : ∀ l, l ∈ longCodeSupport α → z l = z' l) :
    longCodeChar α z = longCodeChar α z' := by
  rw [longCodeChar_eq_stdAddChar_sum, longCodeChar_eq_stdAddChar_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hs : l ∈ longCodeSupport α
  · rw [h l hs]
  · have hz : α l = 0 := by
      simpa [longCodeSupport] using hs
    simp [hz]

/-- `f^{≤d}(z)` is the real part of its Fourier expansion `∑_{deg α ≤ d} f̂(α) χ_α(z)`, taken
term by term. -/
theorem lowDegreePartReal_eq_fourier_sum {m R d : ℕ} [NeZero m]
    (f : LongCodeRealFunc m R) (z : LongCodePoint m R) :
    lowDegreePartReal d f z =
      ∑ α ∈ (Finset.univ.filter fun α : LongCodePoint m R =>
        longCodeDegree (q := m) α ≤ d),
        (longCodeFourierCoeffReal (q := m) (R := R) f α * longCodeChar α z).re := by
  unfold lowDegreePartReal longCodeLowDegreePartC
  let s : Finset (LongCodePoint m R) := Finset.univ.filter fun α =>
    longCodeDegree (q := m) α ≤ d
  change ((∑ α ∈ s,
      longCodeFourierCoeff (q := m) (R := R) (longCodeComplexify f) α *
        longCodeChar α z)).re =
    (∑ α ∈ s,
      (longCodeFourierCoeffReal (q := m) (R := R) f α * longCodeChar α z).re)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert α s hα ih =>
      simp only [Finset.sum_insert hα, Complex.add_re, ih]

/-- For characters `α, β` of degree at most `d` and constants `cα, cβ`, the product
`Re(cα χ_α(π⁻¹(xα))) · Re(cβ χ_β(π⁻¹(xβ)))`, where `π` is the reduced map `ρ` with the fibre
`{i, i'} ↦ j` inserted, lies in `V_{2d}(S_{2(n-1),n-1})` as a function of `ρ` (for
`2d ≤ n - 1`). -/
theorem condInsert_coeffCharReal_mul_mem_degreeLE {m n d : ℕ} [NeZero m]
    {α β : LongCodePoint m (2 * n)}
    (hα : longCodeDegree (q := m) α ≤ d) (hβ : longCodeDegree (q := m) β ≤ d)
    (hdn : 2 * d ≤ n - 1) {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i')
    (cα cβ : ℂ) (xα xβ : LongCodePoint m n) :
    (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
      (cα * longCodeChar α (pullback (condInsertMap (j := j) ρ hii') xα)).re *
        (cβ * longCodeChar β (pullback (condInsertMap (j := j) ρ hii') xβ)).re)
      ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
  classical
  let A : Finset (Fin (2 * n)) :=
    ((longCodeSupport α ∪ longCodeSupport β).erase i).erase i'
  have hAsub : A ⊆ longCodeSupport α ∪ longCodeSupport β := by
    intro l hl
    have hl' : l ∈ ((longCodeSupport α ∪ longCodeSupport β).erase i).erase i' := by
      simpa [A] using hl
    exact (mem_erase.1 (mem_erase.1 hl').2).2
  let k : ℕ := A.card
  have hk : k ≤ 2 * d := by
    dsimp [k]
    calc
      A.card ≤ (longCodeSupport α ∪ longCodeSupport β).card := Finset.card_le_card hAsub
      _ ≤ (longCodeSupport α).card + (longCodeSupport β).card :=
        Finset.card_union_le _ _
      _ ≤ d + d := Nat.add_le_add hα hβ
      _ = 2 * d := by ring
  let e : Fin k ≃ A :=
    (Finset.equivFinOfCardEq (s := A) (n := k) rfl).symm
  let S : Fin k → Fin (2 * n) := fun a => (e a).1
  have hS : ∀ a, S a ≠ i := by
    intro a ha
    exact (mem_erase.1 (mem_erase.1 (e a).2).2).1 ha
  have hS' : ∀ a, S a ≠ i' := by
    intro a ha
    exact (mem_erase.1 (e a).2).1 ha
  let Sred : Fin k → Fin (2 * (n - 1)) := fun a =>
    (condSourceEquiv hii').symm
      (condSourcePoint (S a) (hS a) (hS' a))
  let wa : (Fin k → Fin (n - 1)) → LongCodePoint m (2 * n) := fun u l =>
    if hl : l ∈ A then xα ((condTargetEquiv j) (u (e.symm ⟨l, hl⟩)))
    else if l = i then xα j
    else if l = i' then xα j
    else 0
  let wb : (Fin k → Fin (n - 1)) → LongCodePoint m (2 * n) := fun u l =>
    if hl : l ∈ A then xβ ((condTargetEquiv j) (u (e.symm ⟨l, hl⟩)))
    else if l = i then xβ j
    else if l = i' then xβ j
    else 0
  let h : (Fin k → Fin (n - 1)) → ℝ := fun u =>
    (cα * longCodeChar α (wa u)).re * (cβ * longCodeChar β (wb u)).re
  have hmem := sourceCylinder_mem_twoToOneDegreeLE (n := n - 1) hk hdn Sred h
  have heq :
      (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
        (cα * longCodeChar α
            (pullback (condInsertMap (j := j) ρ hii') xα)).re *
          (cβ * longCodeChar β
            (pullback (condInsertMap (j := j) ρ hii') xβ)).re) =
      (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
        h (fun a => ρ.1 (Sred a))) := by
    funext ρ
    let uρ : Fin k → Fin (n - 1) := fun a => ρ.1 (Sred a)
    have hcharα :
        longCodeChar α (pullback (condInsertMap (j := j) ρ hii') xα) =
          longCodeChar α (wa uρ) := by
      apply longCodeChar_eq_of_eq_on_support
      intro l hl
      by_cases hA : l ∈ A
      · have hA' : l ∈ ((longCodeSupport α ∪ longCodeSupport β).erase i).erase i' := by
          simpa [A] using hA
        have hli : l ≠ i := (mem_erase.1 (mem_erase.1 hA').2).1
        have hli' : l ≠ i' := (mem_erase.1 hA').1
        have ha : S (e.symm ⟨l, hA⟩) = l := by
          exact congrArg Subtype.val (e.apply_symm_apply ⟨l, hA⟩)
        have hcond : condInsertMap (j := j) ρ hii' l =
            (condTargetEquiv j) (uρ (e.symm ⟨l, hA⟩)) := by
          simp only [condInsertMap, dite_eq_right hli, dite_eq_right hli']
          simp [condInsertMapSub, uρ, Sred, S, condSourcePoint, Function.comp_def]
        simp [uρ, hA, wa, hcond]
      · have hpair : l = i ∨ l = i' := by
          by_contra hnone
          apply hA
          change l ∈ ((longCodeSupport α ∪ longCodeSupport β).erase i).erase i'
          rw [mem_erase, mem_erase]
          exact ⟨fun hli' => hnone (Or.inr hli'),
            fun hli => hnone (Or.inl hli), mem_union_left _ hl⟩
        rcases hpair with rfl | rfl
        · simp [wa, A, condInsertMap]
        · simp [wa, A, condInsertMap, Ne.symm hii']
    have hcharβ :
        longCodeChar β (pullback (condInsertMap (j := j) ρ hii') xβ) =
          longCodeChar β (wb uρ) := by
      apply longCodeChar_eq_of_eq_on_support
      intro l hl
      by_cases hA : l ∈ A
      · have hA' : l ∈ ((longCodeSupport α ∪ longCodeSupport β).erase i).erase i' := by
          simpa [A] using hA
        have hli : l ≠ i := (mem_erase.1 (mem_erase.1 hA').2).1
        have hli' : l ≠ i' := (mem_erase.1 hA').1
        have ha : S (e.symm ⟨l, hA⟩) = l := by
          exact congrArg Subtype.val (e.apply_symm_apply ⟨l, hA⟩)
        have hcond : condInsertMap (j := j) ρ hii' l =
            (condTargetEquiv j) (uρ (e.symm ⟨l, hA⟩)) := by
          simp only [condInsertMap, dite_eq_right hli, dite_eq_right hli']
          simp [condInsertMapSub, uρ, Sred, S, condSourcePoint, Function.comp_def]
        simp [uρ, hA, wb, hcond]
      · have hpair : l = i ∨ l = i' := by
          by_contra hnone
          apply hA
          change l ∈ ((longCodeSupport α ∪ longCodeSupport β).erase i).erase i'
          rw [mem_erase, mem_erase]
          exact ⟨fun hli' => hnone (Or.inr hli'),
            fun hli => hnone (Or.inl hli), mem_union_right _ hl⟩
        rcases hpair with rfl | rfl
        · simp [wb, A, condInsertMap]
        · simp [wb, A, condInsertMap, Ne.symm hii']
    change (cα * longCodeChar α
          (pullback (condInsertMap (j := j) ρ hii') xα)).re *
        (cβ * longCodeChar β
          (pullback (condInsertMap (j := j) ρ hii') xβ)).re =
      (cα * longCodeChar α (wa uρ)).re * (cβ * longCodeChar β (wb uρ)).re
    rw [hcharα, hcharβ]
  rw [heq]
  exact hmem

/-- **The conditioned degree step of Lemma 4.9.**  For `i ≠ i'`, `2d ≤ n - 1`, reals `r, r'` and
points `x, x'`, the function
`ρ ↦ (r f^{≤d}(π⁻¹(x)) - r' f^{≤d}(π⁻¹(x')))²`, where `π` is `ρ` with the fibre `{i, i'} ↦ j`
inserted, lies in `V_{2d}(S_{2(n-1),n-1})`. -/
theorem condInsert_lowDegree_linear_sq_mem_degreeLE {m n d : ℕ} [NeZero m]
    {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i')
    (hdn : 2 * d ≤ n - 1) (r r' : ℝ) (f : LongCodeRealFunc m (2 * n))
    (x x' : LongCodePoint m n) :
    (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
      (r * lowDegreePartReal d f (pullback (condInsertMap (j := j) ρ hii') x) -
        r' * lowDegreePartReal d f (pullback (condInsertMap (j := j) ρ hii') x')) ^ 2)
      ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
  classical
  let s : Finset (LongCodePoint m (2 * n)) := Finset.univ.filter fun α =>
    longCodeDegree (q := m) α ≤ d
  let c : LongCodePoint m (2 * n) → ℂ := fun α =>
    longCodeFourierCoeffReal (q := m) (R := 2 * n) f α
  let a : LongCodePoint m (2 * n) →
      TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) → ℝ := fun α ρ =>
    (c α * longCodeChar α (pullback (condInsertMap (j := j) ρ hii') x)).re
  let b : LongCodePoint m (2 * n) →
      TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) → ℝ := fun α ρ =>
    (c α * longCodeChar α (pullback (condInsertMap (j := j) ρ hii') x')).re
  let t : LongCodePoint m (2 * n) →
      TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) → ℝ := fun α ρ =>
    r * a α ρ - r' * b α ρ
  have hscale : ∀ (q : ℝ) {F :
      TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) → ℝ},
      F ∈ twoToOneDegreeLE (n - 1) (2 * d) →
      (fun ρ => q * F ρ) ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
    intro q F hF
    have h := Submodule.smul_mem (twoToOneDegreeLE (n - 1) (2 * d)) q hF
    have heq : (q • F) = (fun ρ => q * F ρ) := by
      funext ρ
      rfl
    rw [← heq]
    exact h
  have hprod : ∀ (α β : LongCodePoint m (2 * n)), α ∈ s → β ∈ s →
      (fun ρ => t α ρ * t β ρ) ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
    intro α β hαs hβs
    have hα : longCodeDegree (q := m) α ≤ d := by
      simpa [s] using hαs
    have hβ : longCodeDegree (q := m) β ≤ d := by
      simpa [s] using hβs
    have haa0 :
        (fun ρ => a α ρ * a β ρ) ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
      exact condInsert_coeffCharReal_mul_mem_degreeLE hα hβ hdn
        (j := j) hii' (c α) (c β) x x
    have hab0 :
        (fun ρ => a α ρ * b β ρ) ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
      exact condInsert_coeffCharReal_mul_mem_degreeLE hα hβ hdn
        (j := j) hii' (c α) (c β) x x'
    have hba0 :
        (fun ρ => b α ρ * a β ρ) ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
      exact condInsert_coeffCharReal_mul_mem_degreeLE hα hβ hdn
        (j := j) hii' (c α) (c β) x' x
    have hbb0 :
        (fun ρ => b α ρ * b β ρ) ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
      exact condInsert_coeffCharReal_mul_mem_degreeLE hα hβ hdn
        (j := j) hii' (c α) (c β) x' x'
    have haa :
        (fun ρ => (r * a α ρ) * (r * a β ρ)) ∈
          twoToOneDegreeLE (n - 1) (2 * d) := by
      convert hscale (r * r) haa0 using 1
      funext ρ
      ring
    have hab :
        (fun ρ => (r * a α ρ) * (r' * b β ρ)) ∈
          twoToOneDegreeLE (n - 1) (2 * d) := by
      convert hscale (r * r') hab0 using 1
      funext ρ
      ring
    have hba :
        (fun ρ => (r' * b α ρ) * (r * a β ρ)) ∈
          twoToOneDegreeLE (n - 1) (2 * d) := by
      convert hscale (r' * r) hba0 using 1
      funext ρ
      ring
    have hbb :
        (fun ρ => (r' * b α ρ) * (r' * b β ρ)) ∈
          twoToOneDegreeLE (n - 1) (2 * d) := by
      convert hscale (r' * r') hbb0 using 1
      funext ρ
      ring
    have heq :
        (fun ρ => t α ρ * t β ρ) =
          (fun ρ => (r * a α ρ) * (r * a β ρ) -
            (r * a α ρ) * (r' * b β ρ) -
            (r' * b α ρ) * (r * a β ρ) +
            (r' * b α ρ) * (r' * b β ρ)) := by
      funext ρ
      dsimp [t]
      ring
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.sub_mem _ (Submodule.sub_mem _ haa hab) hba) hbb
  have hsum :
      (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
        r * lowDegreePartReal d f (pullback (condInsertMap (j := j) ρ hii') x) -
          r' * lowDegreePartReal d f (pullback (condInsertMap (j := j) ρ hii') x')) =
      (fun ρ => ∑ α ∈ s, t α ρ) := by
    funext ρ
    rw [lowDegreePartReal_eq_fourier_sum, lowDegreePartReal_eq_fourier_sum]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  have hsq :
      (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
        (r * lowDegreePartReal d f (pullback (condInsertMap (j := j) ρ hii') x) -
          r' * lowDegreePartReal d f (pullback (condInsertMap (j := j) ρ hii') x')) ^ 2) =
      (fun ρ => ∑ α ∈ s, ∑ β ∈ s, t α ρ * t β ρ) := by
    funext ρ
    rw [show
      r * lowDegreePartReal d f (pullback (condInsertMap (j := j) ρ hii') x) -
          r' * lowDegreePartReal d f (pullback (condInsertMap (j := j) ρ hii') x') =
        ∑ α ∈ s, t α ρ from congrFun hsum ρ]
    rw [pow_two, Finset.sum_mul_sum]
  rw [hsq]
  have hfun :
      (fun ρ => ∑ α ∈ s, ∑ β ∈ s, t α ρ * t β ρ) =
        ∑ α ∈ s, (fun ρ => ∑ β ∈ s, t α ρ * t β ρ) := by
    funext ρ
    rw [Finset.sum_apply]
  rw [hfun]
  refine Submodule.sum_mem (twoToOneDegreeLE (n - 1) (2 * d))
    (t := s) (f := fun α => fun ρ => ∑ β ∈ s, t α ρ * t β ρ) ?_
  intro α hαs
  have hfun_inner :
      (fun ρ => ∑ β ∈ s, t α ρ * t β ρ) =
        ∑ β ∈ s, (fun ρ => t α ρ * t β ρ) := by
    funext ρ
    rw [Finset.sum_apply]
  rw [hfun_inner]
  refine Submodule.sum_mem (twoToOneDegreeLE (n - 1) (2 * d))
    (t := s) (f := fun β => fun ρ => t α ρ * t β ρ) ?_
  intro β hβs
  exact hprod α β hαs hβs

end
end UniqueGames.RichGames
