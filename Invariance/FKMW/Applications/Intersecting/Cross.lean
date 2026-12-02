import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Cross-intersecting families: the weak Frankl–Tokushige bound

For `F ⊆ ([n] choose a)`, `G ⊆ ([n] choose b)` cross-intersecting with `a ≤ b`, `a + b ≤ n`:
`|F| + |G| ≤ C(n,b)`.

Proof (normalized matching): the complements of `F` are `(n-a)`-sets whose `(n-a-b)`-fold shadow
`𝒟` is disjoint from `G` (cross-intersection) and, by local LYM iterated, has
`|𝒟| / C(n,b) ≥ |F| / C(n,a)`; since `C(n,a) ≤ C(n,b)` for `a ≤ b ≤ n - a`, `|𝒟| ≥ |F|`.

This is the form of Theorem 9.9 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the
slice*, used in the proof of their Theorem 9.3 (which needs only `|𝒜| + |ℬ| ≤ C(n-J, k-|B|)`).
The sharp Frankl–Tokushige bound `C(n,b) - C(n-a,b) + 1` (true only for nonempty families) is
`cross_intersecting_FT`.
-/

open Finset
open scoped FinsetFamily

namespace Invariance.FKMW

section

namespace Applications

lemma choose_le_choose_of_between {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n - a) :
    n.choose a ≤ n.choose b := by
  have mono : ∀ k l : ℕ, k ≤ l → l ≤ n / 2 → n.choose k ≤ n.choose l := by
    intro k l hkl hl
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hkl ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : b ≤ n / 2
  · exact mono a b hab h
  · have hbn : b ≤ n := by omega
    rw [← Nat.choose_symm hbn]
    exact mono a (n - b) (by omega) (by omega)

lemma shadow_iter_ratio {n m : ℕ} (𝒞 : Finset (Finset (Fin n)))
    (h : (𝒞 : Set (Finset (Fin n))).Sized m) :
    ∀ k, k ≤ m → (#𝒞 : ℝ) / (n.choose m) ≤ (#(shadow^[k] 𝒞) : ℝ) / (n.choose (m - k)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    refine (ih (by omega)).trans ?_
    have hs : ((shadow^[k] 𝒞 : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized (m - k) :=
      Set.Sized.shadow_iterate h
    have := Finset.local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := ℝ) (r := m - k)
      (by omega) hs
    rw [Fintype.card_fin] at this
    rw [Function.iterate_succ_apply']
    have e : m - (k + 1) = m - k - 1 := by omega
    rw [e]
    exact this

/-- **Weak Frankl–Tokushige**: cross-intersecting `a`-uniform and `b`-uniform families
(`a ≤ b`, `a + b ≤ n`) satisfy `|F| + |G| ≤ C(n,b)`. -/
theorem cross_intersecting_weak {n a b : ℕ} (hab : a ≤ b) (hn : a + b ≤ n)
    (F G : Finset (Finset (Fin n))) (hF : ∀ A ∈ F, A.card = a) (hG : ∀ B ∈ G, B.card = b)
    (hcross : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) :
    F.card + G.card ≤ n.choose b := by
  classical
  set 𝒞 : Finset (Finset (Fin n)) := F.image (fun A => Aᶜ) with h𝒞
  have hcard𝒞 : #𝒞 = #F := Finset.card_image_of_injective _ compl_injective
  have hsized : (𝒞 : Set (Finset (Fin n))).Sized (n - a) := by
    intro s hs
    rw [h𝒞, Finset.coe_image] at hs
    obtain ⟨A, hA, rfl⟩ := hs
    rw [Finset.card_compl, Fintype.card_fin, hF A hA]
  have hk : n - a - b ≤ n - a := Nat.sub_le _ _
  have hratio := shadow_iter_ratio 𝒞 hsized (n - a - b) hk
  have hm : n - a - (n - a - b) = b := by omega
  rw [hm] at hratio
  set 𝒟 := shadow^[n - a - b] 𝒞 with h𝒟
  have hDsized : (𝒟 : Set (Finset (Fin n))).Sized b := by
    have := Set.Sized.shadow_iterate (k := n - a - b) hsized
    rwa [hm] at this
  have hCa : (0 : ℝ) < (n.choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hCb : (0 : ℝ) < (n.choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hsymm : n.choose (n - a) = n.choose a := Nat.choose_symm (by omega)
  rw [hsymm, hcard𝒞] at hratio
  have hle : n.choose a ≤ n.choose b := choose_le_choose_of_between hab (by omega)
  have hFD : #F ≤ #𝒟 := by
    rw [div_le_div_iff₀ hCa hCb] at hratio
    have h1 : (#F : ℝ) * n.choose b ≤ #𝒟 * n.choose a := hratio
    have h2 : (n.choose a : ℝ) ≤ n.choose b := by exact_mod_cast hle
    have h3 : (#F : ℝ) * n.choose a ≤ #𝒟 * n.choose a :=
      le_trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) h1
    have := le_of_mul_le_mul_right h3 hCa
    exact_mod_cast this
  have hdisj : Disjoint G 𝒟 := by
    rw [Finset.disjoint_left]
    intro B hBG hBD
    rw [h𝒟, Finset.mem_shadow_iterate_iff_exists_sdiff] at hBD
    obtain ⟨s, hs, hBs, -⟩ := hBD
    rw [h𝒞, Finset.mem_image] at hs
    obtain ⟨A, hA, rfl⟩ := hs
    obtain ⟨x, hx⟩ := hcross A hA B hBG
    rw [Finset.mem_inter] at hx
    exact (Finset.mem_compl.1 (hBs hx.2)) hx.1
  have hsub : G ∪ 𝒟 ⊆ (Finset.univ : Finset (Fin n)).powersetCard b := by
    intro B hB
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rcases Finset.mem_union.1 hB with h | h
    · exact hG B h
    · exact hDsized h
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at this
  omega

end Applications

end

end Invariance.FKMW
