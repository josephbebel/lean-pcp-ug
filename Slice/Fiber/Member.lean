import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Basic.Real.Basic
import Slice.Basic

/-!
# Fiber members

`fiberMember F x` is the slice `F ∪ {x}` built from a fiber base `F : Slice n (m - 1)` and an
element `x ∉ F`. The file also expresses the number of slices containing a coordinate `i`, both
within `U` and in total, as sums over fiber bases; these are the numerator and denominator of
the conditional mean `α_i`.
-/

namespace Slice

open scoped BigOperators

variable {n : ℕ} [DecidableEq (Fin n)]
/-- The `m`-subset `F ∪ {x}` built from a fiber base `F` and an element `x ∉ F`.

This is the map from fiber coordinates `(F, x)` to slices in `Ω(n,m)`. -/
def fiberMember (hm : 0 < m) (F : Slice n (m - 1)) (x : Fin n)
    (hx : x ∉ (F : Finset _)) : Slice n m := by
  classical
  have hx' : x ∉ F.1 := by simpa using hx
  refine ⟨insert x F.1, ?_⟩
  have hcard : (insert x F.1).card = F.1.card + 1 :=
    Finset.card_insert_of_notMem hx'
  have hbase : F.1.card = m - 1 := F.property
  have hsucc_add : (m - 1) + 1 = m := by
    simpa [Nat.succ_eq_add_one] using Nat.succ_pred_eq_of_pos hm
  have : (insert x F.1).card = (m - 1) + 1 := by
    simpa [hbase] using hcard
  simpa [hsucc_add] using this

/-- **Proof irrelevance for fiberMember.**

Two applications of `fiberMember` with the same fiber and element but different
non-membership proofs produce the same slice. -/
lemma fiberMember_proof_irrelevance (hm : 0 < m) (F : Slice n (m - 1)) (x : Fin n)
    (h₁ h₂ : x ∉ F.1) :
    fiberMember hm F x h₁ = fiberMember hm F x h₂ :=
  rfl

/-- The number of slices in `U` containing the coordinate `i` equals the number of fiber bases
`F` with `i ∉ F` and `F ∪ {i} ∈ U`.

This is the coordinate-specific version of `sum_fiberCount_bij`, restricted to the pairs `(F, x)`
with `x = i`; it is the numerator of the conditional mean `α_i = μ(U | i ∈ S)`. -/
lemma card_filter_coord_via_fibers (hm : 0 < m) (U : Finset (Slice n m)) (i : Fin n) :
    (Finset.card (Finset.filter (fun S => i ∈ S.val) U) : ℝ) =
      ∑ F : Slice n (m - 1), if h : i ∉ F.val then
        (if fiberMember hm F i h ∈ U then 1 else 0)
      else 0 := by
  classical
  have h_rhs : (∑ F : Slice n (m - 1), if h : i ∉ F.val then
        (if fiberMember hm F i h ∈ U then 1 else 0) else 0) =
      ∑ F ∈ Finset.univ.filter (fun F : Slice n (m-1) => ∃ h : i ∉ F.val, fiberMember hm F i h ∈ U), (1 : ℝ) := by
    trans (∑ F : Slice n (m-1), if ∃ h : i ∉ F.val, fiberMember hm F i h ∈ U then 1 else 0)
    · congr 1
      ext F
      by_cases h : i ∉ F.val
      · simp only [h]
        by_cases h_mem : fiberMember hm F i h ∈ U
        · have pos_ex : ∃ h : i ∉ F.val, fiberMember hm F i h ∈ U := ⟨h, h_mem⟩
          simp [h_mem]
        · have neg_ex : ¬∃ h : i ∉ F.val, fiberMember hm F i h ∈ U := fun ⟨_, h_mem'⟩ => h_mem h_mem'
          simp [h_mem]
      · have neg_ex : ¬∃ h : i ∉ F.val, fiberMember hm F i h ∈ U := fun ⟨h', _⟩ => h h'
        simp [h]
    · rw [← Finset.sum_filter]

  rw [h_rhs]

  have h_lhs : (Finset.card (Finset.filter (fun S => i ∈ S.val) U) : ℝ) =
      ∑ S ∈ Finset.filter (fun S => i ∈ S.val) U, (1 : ℝ) := by
    rw [Finset.sum_const, Nat.smul_one_eq_cast]

  rw [h_lhs]

  -- Match `S ∋ i` with the fiber base `F = S \ {i}`.
  apply Finset.sum_bij (fun S hS => ⟨S.val.erase i, by
    have hi : i ∈ S.val := by simp at hS; exact hS.2
    have := S.property
    rw [Finset.card_erase_of_mem hi]
    omega⟩)

  · intro S hS
    simp only [Finset.mem_univ, Finset.mem_filter, true_and] at hS ⊢
    obtain ⟨hS_in_U, hi⟩ := hS
    have h_card : (S.val.erase i).card = m - 1 := by
      rw [Finset.card_erase_of_mem hi, S.property]
    let F : Slice n (m - 1) := ⟨S.val.erase i, h_card⟩
    use Finset.notMem_erase i S.val
    have h_notin : i ∉ F.val := Finset.notMem_erase i S.val
    have h_eq : fiberMember hm F i h_notin = S := by
      apply Subtype.ext
      simp only [fiberMember, F]
      exact Finset.insert_erase hi
    rw [h_eq]
    exact hS_in_U

  -- Injectivity
  · intro S₁ hS₁ S₂ hS₂ h_eq
    apply Subtype.ext
    have hi₁ : i ∈ S₁.val := by simp at hS₁; exact hS₁.2
    have hi₂ : i ∈ S₂.val := by simp at hS₂; exact hS₂.2
    ext x
    by_cases hx : x = i
    · subst hx
      simp [hi₁, hi₂]
    · have h_eq_val : (S₁.val.erase i : Finset (Fin n)) = S₂.val.erase i := by
        have := congrArg Subtype.val h_eq
        simpa using this
      have : x ∈ S₁.val.erase i ↔ x ∈ S₂.val.erase i := by rw [h_eq_val]
      simp only [Finset.mem_erase] at this
      tauto

  -- Surjectivity: `F` is the image of `F ∪ {i}`.
  · intro F hF
    simp only [Finset.mem_filter] at hF
    obtain ⟨_, h_ex⟩ := hF
    obtain ⟨h_notin, hF_in_U⟩ := h_ex
    let S : Slice n m := fiberMember hm F i h_notin
    have hS_in_U : S ∈ U := hF_in_U
    have hi_in_S : i ∈ S.val := by
      simp only [S, fiberMember]
      exact Finset.mem_insert_self i F.val
    use S
    have hS_mem : S ∈ Finset.filter (fun S => i ∈ S.val) U := by
      simp only [Finset.mem_filter]
      exact ⟨hS_in_U, hi_in_S⟩
    use hS_mem
    apply Subtype.ext
    simp only [S, fiberMember]
    ext x
    constructor
    · intro hx
      simp only [Finset.mem_erase] at hx
      obtain ⟨hx_ne_i, hx_in_insert⟩ := hx
      cases Finset.mem_insert.mp hx_in_insert with
      | inl h_eq => exact (hx_ne_i h_eq).elim
      | inr h_in_F => exact h_in_F
    · intro hx
      simp only [Finset.mem_erase]
      constructor
      · intro h_eq
        subst h_eq
        exact h_notin hx
      · exact Finset.mem_insert_of_mem hx

  · intro a b
    rfl

/-- The number of slices containing the coordinate `i` equals the number of fiber bases `F`
with `i ∉ F` (the denominator of the conditional mean `α_i`). -/
lemma card_filter_coord_all_via_fibers (hm : 0 < m) (i : Fin n) :
    (Finset.card (Finset.filter (fun S : Slice n m => i ∈ S.val) Finset.univ) : ℝ) =
      ∑ F : Slice n (m - 1), if i ∉ F.val then 1 else 0 := by
  have := card_filter_coord_via_fibers hm (Finset.univ : Finset (Slice n m)) i
  simp only [Finset.mem_univ, ↓reduceIte] at this
  exact this
end Slice
