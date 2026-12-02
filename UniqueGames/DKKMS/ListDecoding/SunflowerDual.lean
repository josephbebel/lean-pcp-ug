import UniqueGames.DKKMS.ListDecoding.Sunflower
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The sunflower lemma in codimension form

The Corollary to the Sunflower Lemma for linear spaces (§3.4) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*:

> Let `W₁, …, W_N ⊂ X` be distinct subspaces of codimension `r`.  Let `m` be an integer such
> that `(m · 2^r)^r ≤ N`.  Then there is some subspace `W ⊂ X` of codimension `r - s < r` such
> that `W` contains `m` of the `Wᵢ`'s, say `W₁, …, W_m`, and such that for all `1 ≤ i ≠ j ≤ m`,
> `Wᵢ ∩ Wⱼ` has codimension `2s` in `W`.

This is the form of the sunflower lemma used in the list-decoding lemma (Lemma "List size
bound"): the zoom-outs appearing in a list of maximal pairs have bounded *co*dimension, not
bounded dimension.

The proof is the paper's: write `Wᵢ = Yᵢ^⊥` for `r`-dimensional `Yᵢ` in the dual space, apply
`sunflower_linear` there, and transport the core back.  Annihilation swaps `⊔` with `⊓` and
reverses inclusions, which is what turns "meet in the core" into "meet in codimension `2s`".
The result is `sunflower_codim`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Module.Finite F2 V]

/-! ## The annihilator is a dimension-reversing bijection -/

/-- Annihilating a subspace of codimension `r` gives a subspace of the dual of dimension `r`. -/
theorem finrank_dualAnnihilator_of_codim {r : ℕ} {W : Submodule F2 V}
    (hW : Module.finrank F2 V = Module.finrank F2 W + r) :
    Module.finrank F2 (W.dualAnnihilator) = r := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  omega

/-- Conversely, the coannihilator of an `r`-dimensional subspace of the dual has codimension
`r`. -/
theorem finrank_dualCoannihilator_of_dim {r : ℕ} {C : Submodule F2 (Module.Dual F2 V)}
    (hC : Module.finrank F2 C = r) :
    Module.finrank F2 V = Module.finrank F2 (C.dualCoannihilator) + r := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq C
  omega

omit [Module.Finite F2 V] in
/-- Annihilation is injective on subspaces, so it does not collapse the family. -/
theorem dualAnnihilator_injective :
    Function.Injective (Submodule.dualAnnihilator : Submodule F2 V → _) := by
  intro W W' h
  exact Subspace.dualAnnihilator_inj.1 h

/-! ## Transporting a sunflower back through the annihilator -/

variable [Fintype V]

open Boolean Grassmann
open Classical in
/-- The image of a codimension-`r` family in the dual Grassmannian: the `r`-dimensional
subspaces of `Module.Dual F2 V` that are annihilators of members of `𝒲`. -/
def dualFamily (r : ℕ) (𝒲 : Finset (Submodule F2 V)) :
    Finset (GrVertex r (Module.Dual F2 V)) :=
  Finset.univ.filter fun K =>
    (K : Submodule F2 (Module.Dual F2 V)) ∈ 𝒲.image Submodule.dualAnnihilator

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
theorem mem_dualFamily {r : ℕ} {𝒲 : Finset (Submodule F2 V)}
    {K : GrVertex r (Module.Dual F2 V)} :
    K ∈ dualFamily r 𝒲 ↔
      ∃ W ∈ 𝒲, W.dualAnnihilator = (K : Submodule F2 (Module.Dual F2 V)) := by
  classical
  constructor
  · intro h
    obtain ⟨W, hW, hWK⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h).2
    exact ⟨W, hW, hWK⟩
  · rintro ⟨W, hW, hWK⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨W, hW, hWK⟩⟩

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- On the dual family, taking coannihilators is injective — it inverts annihilation. -/
theorem dualCoannihilator_injOn_dualFamily {r : ℕ} {𝒲 : Finset (Submodule F2 V)}
    {K K' : GrVertex r (Module.Dual F2 V)} (hK : K ∈ dualFamily r 𝒲)
    (hK' : K' ∈ dualFamily r 𝒲)
    (heq : (K : Submodule F2 (Module.Dual F2 V)).dualCoannihilator =
      (K' : Submodule F2 (Module.Dual F2 V)).dualCoannihilator) :
    K = K' := by
  classical
  obtain ⟨W, -, hWK⟩ := mem_dualFamily.1 hK
  obtain ⟨W', -, hWK'⟩ := mem_dualFamily.1 hK'
  have hW : (K : Submodule F2 (Module.Dual F2 V)).dualCoannihilator = W := by
    rw [← hWK, Subspace.dualAnnihilator_dualCoannihilator_eq]
  have hW' : (K' : Submodule F2 (Module.Dual F2 V)).dualCoannihilator = W' := by
    rw [← hWK', Subspace.dualAnnihilator_dualCoannihilator_eq]
  apply GrVertex.ext
  rw [← hWK, ← hWK']
  congr 1
  rw [← hW, ← hW']
  exact heq

open Boolean
open Classical in
/-- The dual family has the same size as the original: annihilation is injective and, on a
codimension-`r` family, lands in the `r`-dimensional Grassmannian of the dual. -/
theorem card_dualFamily {r : ℕ} (𝒲 : Finset (Submodule F2 V))
    (hcodim : ∀ W ∈ 𝒲, Module.finrank F2 V = Module.finrank F2 W + r) :
    (dualFamily r 𝒲).card = 𝒲.card := by
  classical
  refine Finset.card_bij (fun K _ => (K : Submodule F2 (Module.Dual F2 V)).dualCoannihilator)
    ?_ ?_ ?_
  · -- maps into `𝒲`
    intro K hK
    obtain ⟨W, hW, hWK⟩ := mem_dualFamily.1 hK
    rw [← hWK, Subspace.dualAnnihilator_dualCoannihilator_eq]
    exact hW
  · -- injective
    intro K hK K' hK' heq
    exact dualCoannihilator_injOn_dualFamily hK hK' heq
  · -- surjective
    intro W hW
    refine ⟨⟨W.dualAnnihilator, finrank_dualAnnihilator_of_codim (hcodim W hW)⟩, ?_, ?_⟩
    · exact mem_dualFamily.2 ⟨W, hW, rfl⟩
    · exact Subspace.dualAnnihilator_dualCoannihilator_eq

/-! ## The corollary -/

open Boolean Grassmann
open Classical in
/-- Transport a sunflower in the dual Grassmannian back to codimension petals: an `m`-member
sunflower (`m ≥ 2`) inside `dualFamily r 𝒲` gives `m` members of `𝒲` inside a common `W` of
codimension `r - s < r`, pairwise meeting in codimension `2s` inside `W`. -/
theorem sunflower_codim_of_dualSunflower {r m : ℕ} (hm : 2 ≤ m)
    (𝒲 : Finset (Submodule F2 V))
    (T' : Finset (GrVertex r (Module.Dual F2 V))) (hT'sub : T' ⊆ dualFamily r 𝒲)
    (hT'card : T'.card = m) (C : Submodule F2 (Module.Dual F2 V))
    (hT'sun : IsSunflower T' C) :
    ∃ T ⊆ 𝒲, T.card = m ∧ ∃ (W : Submodule F2 V) (s : ℕ),
      s ≤ r ∧ 0 < s ∧
      Module.finrank F2 V = Module.finrank F2 W + (r - s) ∧
      (∀ Wi ∈ T, Wi ≤ W) ∧
      (∀ Wi ∈ T, ∀ Wj ∈ T, Wi ≠ Wj →
        Module.finrank F2 W = Module.finrank F2 ((Wi ⊓ Wj : Submodule F2 V)) + 2 * s) := by
  classical
  -- the dual family consists of `r`-dimensional subspaces, and with at least two petals the
  -- core is one of their intersections
  have hrankK : ∀ K : GrVertex r (Module.Dual F2 V),
      Module.finrank F2 (K : Submodule F2 (Module.Dual F2 V)) = r := fun K => K.2
  have hpair : ∀ K ∈ T', ∃ K' ∈ T', K' ≠ K := by
    intro K hK
    by_contra hcon
    push Not at hcon
    have hsub : T' ⊆ {K} := by
      intro K' hK'
      rw [Finset.mem_singleton]
      exact hcon K' hK'
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton, hT'card] at this
    omega
  have hCle : ∀ K ∈ T', C ≤ (K : Submodule F2 (Module.Dual F2 V)) := by
    intro K hK
    obtain ⟨K', hK', hne⟩ := hpair K hK
    rw [← hT'sun K' hK' K hK hne]
    exact inf_le_right
  have hCrank : Module.finrank F2 C ≤ r := by
    obtain ⟨K, hK⟩ := Finset.card_pos.1 (by omega : 0 < T'.card)
    have := Submodule.finrank_mono (hCle K hK)
    rw [hrankK K] at this
    exact this
  -- the core is *strictly* smaller than a petal: it is the intersection of two distinct petals,
  -- so equality of ranks would force those petals to coincide.  This is the paper's "clearly
  -- `dim(Y) < r` so `s > 0`".
  have hCrank_lt : Module.finrank F2 C < r := by
    obtain ⟨K, hK⟩ := Finset.card_pos.1 (by omega : 0 < T'.card)
    obtain ⟨K', hK', hne⟩ := hpair K hK
    rcases lt_or_eq_of_le hCrank with h | h
    · exact h
    · exfalso
      have hCeq : C = (K : Submodule F2 (Module.Dual F2 V)) :=
        Submodule.eq_of_le_of_finrank_eq (hCle K hK) (by rw [h, hrankK K])
      have hle : (K : Submodule F2 (Module.Dual F2 V))
          ≤ (K' : Submodule F2 (Module.Dual F2 V)) := by
        have hCK' : C ≤ (K' : Submodule F2 (Module.Dual F2 V)) := by
          rw [← hT'sun K' hK' K hK hne]
          exact inf_le_left
        rwa [hCeq] at hCK'
      exact hne (GrVertex.ext
        (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrankK K, hrankK K'])).symm)
  set s : ℕ := r - Module.finrank F2 C with hs
  have hsr : Module.finrank F2 C = r - s := by omega
  have hspos : 0 < s := by omega
  refine ⟨T'.image fun K : GrVertex r (Module.Dual F2 V) =>
      (K : Submodule F2 (Module.Dual F2 V)).dualCoannihilator, ?_, ?_,
    C.dualCoannihilator, s, Nat.sub_le _ _, hspos, ?_, ?_, ?_⟩
  · -- the transported family sits inside `𝒲`
    intro W hW
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hW
    obtain ⟨W₀, hW₀, hW₀K⟩ := mem_dualFamily.1 (hT'sub hK)
    rw [← hW₀K, Subspace.dualAnnihilator_dualCoannihilator_eq]
    exact hW₀
  · -- it still has `m` members
    rw [← hT'card]
    exact Finset.card_image_of_injOn fun K hK K' hK' heq =>
      dualCoannihilator_injOn_dualFamily (hT'sub hK) (hT'sub hK') heq
  · -- `W = C^⊥` has codimension `dim C = r - s`
    rw [← hsr]
    exact finrank_dualCoannihilator_of_dim rfl
  · -- every member lies inside `W`, because the core lies inside every petal
    intro Wi hWi
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hWi
    exact Submodule.dualCoannihilator_anti (hCle K hK)
  · -- pairwise intersections have codimension `2s` inside `W`
    intro Wi hWi Wj hWj hne
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hWi
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.1 hWj
    have hKK' : K ≠ K' := fun h => hne (by rw [h])
    -- the two petals meet in the core, so their join has dimension `r + s`
    have hinf : (K : Submodule F2 (Module.Dual F2 V)) ⊓ (K' : Submodule F2 (Module.Dual F2 V))
        = C := hT'sun K hK K' hK' hKK'
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (K : Submodule F2 (Module.Dual F2 V)) (K' : Submodule F2 (Module.Dual F2 V))
    rw [hinf, hrankK K, hrankK K'] at hsup
    -- coannihilation turns the join into the intersection downstairs
    have hmeet : (K : Submodule F2 (Module.Dual F2 V)).dualCoannihilator ⊓
        (K' : Submodule F2 (Module.Dual F2 V)).dualCoannihilator =
        ((K : Submodule F2 (Module.Dual F2 V)) ⊔
          (K' : Submodule F2 (Module.Dual F2 V))).dualCoannihilator :=
      (Submodule.dualCoannihilator_sup_eq _ _).symm
    rw [hmeet]
    have h1 := finrank_dualCoannihilator_of_dim
      (C := (K : Submodule F2 (Module.Dual F2 V)) ⊔ (K' : Submodule F2 (Module.Dual F2 V)))
      rfl
    have h2 := finrank_dualCoannihilator_of_dim (C := C) rfl
    omega

open Boolean Grassmann
open Classical in
/-- **The Corollary to the sunflower lemma (DKKMS §3.4).**  For `r ≥ 1` and `m ≥ 2`, a family of
`N` distinct codimension-`r` subspaces with `(m · 2^r)^r ≤ N` contains `m` members that all sit
inside a common `W` of codimension `r - s < r`, pairwise meeting in codimension `2s` inside `W`.

The paper's `s > 0` ("clearly `dim(Y) < r`") is part of the conclusion: the core `Y` is the
intersection of two *distinct* petals, so it cannot have the full petal dimension. -/
theorem sunflower_codim {r : ℕ} (hr : 1 ≤ r) {m : ℕ} (hm : 2 ≤ m)
    (𝒲 : Finset (Submodule F2 V))
    (hcodim : ∀ W ∈ 𝒲, Module.finrank F2 V = Module.finrank F2 W + r)
    (hN : (m * 2 ^ r) ^ r ≤ 𝒲.card) :
    ∃ T ⊆ 𝒲, T.card = m ∧ ∃ (W : Submodule F2 V) (s : ℕ),
      s ≤ r ∧ 0 < s ∧
      Module.finrank F2 V = Module.finrank F2 W + (r - s) ∧
      (∀ Wi ∈ T, Wi ≤ W) ∧
      (∀ Wi ∈ T, ∀ Wj ∈ T, Wi ≠ Wj →
        Module.finrank F2 W = Module.finrank F2 ((Wi ⊓ Wj : Submodule F2 V)) + 2 * s) := by
  classical
  have : Fintype (Module.Dual F2 V) := Fintype.ofFinite _
  -- pass to the dual and apply the primal sunflower lemma
  have hcard : (m * 2 ^ r) ^ r ≤ (dualFamily r 𝒲).card := by
    rw [card_dualFamily 𝒲 hcodim]
    exact hN
  obtain ⟨T', hT'sub, hT'card, C, hT'sun⟩ :=
    sunflower_linear (V := Module.Dual F2 V) hr m (dualFamily r 𝒲) hcard
  exact sunflower_codim_of_dualSunflower hm 𝒲 T' hT'sub hT'card C hT'sun

end UniqueGames.DKKMS
