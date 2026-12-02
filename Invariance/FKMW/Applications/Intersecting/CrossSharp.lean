import Mathlib.Combinatorics.SetFamily.Compression.UV
import Invariance.FKMW.Applications.Intersecting.Cross

/-!
# Cross-intersecting families: the sharp Frankl–Tokushige bound

Theorem 9.9 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice* (Frankl–Tokushige,
JCTA 61 (1992)): if `F ⊆ ([n] choose a)` and `G ⊆ ([n] choose b)` are nonempty and
cross-intersecting, `a ≤ b` and `a + b ≤ n`, then `|F| + |G| ≤ C(n,b) - C(n-a,b) + 1`.
Non-emptiness is necessary (`F = ∅`, `G` everything); the paper omits it (`ERRATA.md` E136).
The bound is attained by `F = {A₀}`, `G` = all `b`-sets meeting `A₀`
(`cross_intersecting_FT_sharp`).

The proof is by induction on the size `n` of a ground set `U`, removing one point `x`, and works
with the bound in the additive form `|F| + |G| + C(n-a,b) ≤ C(n,b) + 1`.  Write `F₀` for the sets
of `F` avoiding `x` and `F₁` for the link `{A \ {x} : x ∈ A ∈ F}`, and likewise `G₀`, `G₁`.

* `a < b`: choose `x` outside some `B₀ ∈ G`, so `G₀ ≠ ∅`.  If `F₁ ≠ ∅`, induction on
  `(F₁, G₀)` (sizes `a-1, b`) plus `|F₀| + |G₁| ≤ C(n-1,b-1)` (induction on `(F₀, G₁)`, sizes
  `a, b-1`) closes by Pascal.  If `F₁ = ∅`, induction on `(F₀, G₀)` plus the count of
  `(b-1)`-sets meeting a fixed `a`-set bounds `|G₁|`.
* `a = b`: first push every set off `x` by the shifts `S_{x→y}` (`UV.compression {y} {x}`) until
  `G` is stable; then `F₁`, `G₁` are cross-intersecting (`n > 2a`), and induction on `(F₀,G₀)` and
  `(F₁,G₁)` closes, with the degenerate cases handled as in the `a < b` case.
* Base case `n = a + b`: `A ∩ B = ∅` iff `B = [n] \ A`.
-/

open Finset
open scoped FinsetFamily

namespace Invariance.FKMW

section

namespace Applications

namespace FT

variable {α : Type*} [DecidableEq α]

/-- The sets of `F` avoiding `x`. -/
def avoid (x : α) (F : Finset (Finset α)) : Finset (Finset α) := F.filter (fun A => x ∉ A)

/-- The link of `F` at `x`: the sets of `F` containing `x`, with `x` removed. -/
def link (x : α) (F : Finset (Finset α)) : Finset (Finset α) :=
  (F.filter (fun A => x ∈ A)).image (fun A => A.erase x)

lemma card_avoid_add_card_link (x : α) (F : Finset (Finset α)) :
    #(avoid x F) + #(link x F) = #F := by
  unfold avoid link
  rw [card_image_of_injOn, add_comm]
  · exact card_filter_add_card_filter_not _
  · intro A hA B hB h
    exact erase_injOn' x (mem_filter.1 (mem_coe.1 hA)).2 (mem_filter.1 (mem_coe.1 hB)).2 h

lemma avoid_props {U : Finset α} {a : ℕ} {x : α} {F : Finset (Finset α)}
    (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) : ∀ A ∈ avoid x F, A ⊆ U.erase x ∧ #A = a := by
  intro A hA
  obtain ⟨hAF, hx⟩ := mem_filter.1 hA
  exact ⟨fun z hz => mem_erase.2 ⟨fun h => hx (h ▸ hz), (hF A hAF).1 hz⟩, (hF A hAF).2⟩

lemma link_props {U : Finset α} {a : ℕ} {x : α} {F : Finset (Finset α)}
    (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) : ∀ A ∈ link x F, A ⊆ U.erase x ∧ #A = a - 1 := by
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
  obtain ⟨hAF, hx⟩ := mem_filter.1 hA
  exact ⟨erase_subset_erase x (hF A hAF).1, by rw [card_erase_of_mem hx, (hF A hAF).2]⟩

lemma cross_link_avoid {x : α} {F G : Finset (Finset α)}
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) :
    ∀ A ∈ link x F, ∀ B ∈ avoid x G, (A ∩ B).Nonempty := by
  intro A' hA' B hB
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
  obtain ⟨hBG, hxB⟩ := mem_filter.1 hB
  obtain ⟨z, hz⟩ := hc A (mem_filter.1 hA).1 B hBG
  rw [mem_inter] at hz
  exact ⟨z, mem_inter.2 ⟨mem_erase.2 ⟨fun h => hxB (h ▸ hz.2), hz.1⟩, hz.2⟩⟩

lemma cross_avoid_link {x : α} {F G : Finset (Finset α)}
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) :
    ∀ A ∈ avoid x F, ∀ B ∈ link x G, (A ∩ B).Nonempty := by
  intro A hA B hB
  rw [inter_comm]
  exact cross_link_avoid (fun B hB A hA => by rw [inter_comm]; exact hc A hA B hB) B hB A hA

lemma cross_avoid_avoid {x : α} {F G : Finset (Finset α)}
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) :
    ∀ A ∈ avoid x F, ∀ B ∈ avoid x G, (A ∩ B).Nonempty :=
  fun A hA B hB => hc A (mem_filter.1 hA).1 B (mem_filter.1 hB).1

lemma one_le_of_cross {U : Finset α} {a : ℕ} {F G : Finset (Finset α)}
    (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hFne : F.Nonempty) (hGne : G.Nonempty) : 1 ≤ a := by
  obtain ⟨A, hA⟩ := hFne
  obtain ⟨B, hB⟩ := hGne
  obtain ⟨z, hz⟩ := hc A hA B hB
  rw [← (hF A hA).2]
  exact card_pos.2 ⟨z, (mem_inter.1 hz).1⟩

omit [DecidableEq α] in
lemma card_le_choose_of_props {U : Finset α} {j : ℕ} {H : Finset (Finset α)}
    (hH : ∀ B ∈ H, B ⊆ U ∧ #B = j) : #H ≤ (#U).choose j := by
  rw [← card_powersetCard]
  exact card_le_card fun B hB => mem_powersetCard.2 (hH B hB)

/-- A family of `j`-subsets of `U` all meeting a fixed `S ⊆ U` misses the `C(|U|-|S|, j)`
`j`-subsets of `U \ S`. -/
lemma card_add_choose_le_of_meet {U S : Finset α} {j : ℕ} {H : Finset (Finset α)}
    (hS : S ⊆ U) (hH : ∀ B ∈ H, B ⊆ U ∧ #B = j) (hmeet : ∀ B ∈ H, (S ∩ B).Nonempty) :
    #H + (#U - #S).choose j ≤ (#U).choose j := by
  have hdisj : Disjoint H ((U \ S).powersetCard j) := by
    rw [disjoint_left]
    intro B hB hB'
    obtain ⟨z, hz⟩ := hmeet B hB
    rw [mem_inter] at hz
    exact (mem_sdiff.1 ((mem_powersetCard.1 hB').1 hz.2)).2 hz.1
  have hsub : H ∪ (U \ S).powersetCard j ⊆ U.powersetCard j := by
    intro B hB
    rcases mem_union.1 hB with h | h
    · exact mem_powersetCard.2 (hH B h)
    · exact powersetCard_mono sdiff_subset h
  have := card_le_card hsub
  rwa [card_union_of_disjoint hdisj, card_powersetCard, card_powersetCard,
    card_sdiff_of_subset hS] at this

/-- Base case `a + b = |U|`: the only `b`-subset of `U` missing an `a`-set `A` is `U \ A`. -/
lemma card_add_card_le_of_eq {U : Finset α} {a b : ℕ} {F G : Finset (Finset α)}
    (hn : a + b = #U) (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) (hG : ∀ B ∈ G, B ⊆ U ∧ #B = b)
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) : #F + #G ≤ (#U).choose b := by
  have hinj : Set.InjOn (fun A => U \ A) F := by
    intro A hA B hB h
    have h' : U \ (U \ A) = U \ (U \ B) := congrArg (U \ ·) h
    rwa [Finset.sdiff_sdiff_eq_self (hF A hA).1, Finset.sdiff_sdiff_eq_self (hF B hB).1] at h'
  have hdisj : Disjoint (F.image (U \ ·)) G := by
    rw [disjoint_left]
    intro C hC hCG
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
    obtain ⟨z, hz⟩ := hc A hA _ hCG
    rw [mem_inter, mem_sdiff] at hz
    exact hz.2.2 hz.1
  have hsub : F.image (U \ ·) ∪ G ⊆ U.powersetCard b := by
    intro C hC
    rcases mem_union.1 hC with h | h
    · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
      refine mem_powersetCard.2 ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset (hF A hA).1, (hF A hA).2]
      omega
    · exact mem_powersetCard.2 (hG C h)
  have := card_le_card hsub
  rwa [card_union_of_disjoint hdisj, card_image_of_injOn hinj, card_powersetCard] at this

/-! ### Shifting a point off `x` -/

lemma compress_subset {U B : Finset α} {x y : α} (hy : y ∈ U) (hB : B ⊆ U) :
    UV.compress {y} {x} B ⊆ U := by
  unfold UV.compress
  split_ifs
  · intro z hz
    rw [mem_sdiff, sup_eq_union, mem_union, mem_singleton] at hz
    rcases hz.1 with h | rfl
    · exact hB h
    · exact hy
  · exact hB

lemma compression_props {U : Finset α} {a : ℕ} {x y : α} {F : Finset (Finset α)} (hy : y ∈ U)
    (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) : ∀ A ∈ UV.compression {y} {x} F, A ⊆ U ∧ #A = a := by
  intro A hA
  rcases UV.mem_compression.1 hA with ⟨h, -⟩ | ⟨-, B, hB, rfl⟩
  · exact hF A h
  · exact ⟨compress_subset hy (hF B hB).1, by
      rw [UV.card_compress (by simp)]; exact (hF B hB).2⟩

lemma mem_compress_of_mem {A : Finset α} {x y z : α} (hz : z ∈ A) (hzx : z ≠ x) :
    z ∈ UV.compress {y} {x} A := by
  unfold UV.compress
  split_ifs
  · rw [mem_sdiff, sup_eq_union, mem_union, mem_singleton]
    exact ⟨Or.inl hz, fun h => hzx (mem_singleton.1 h)⟩
  · exact hz

/-- One side of the shift lemma: a set newly created by `S_{x→y}` in `F` meets every set of the
shifted `G`. -/
lemma cross_compression_aux {x y : α} {F G : Finset (Finset α)}
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) {A B : Finset α}
    (hA : A ∈ UV.compression {y} {x} F) (hAF : A ∉ F) (hB : B ∈ UV.compression {y} {x} G) :
    (A ∩ B).Nonempty := by
  have hyA : y ∈ A := singleton_subset_iff.1 (UV.le_of_mem_compression_of_notMem hA hAF)
  obtain ⟨-, A₀, hA₀, rfl⟩ := (UV.mem_compression.1 hA).resolve_left (fun h => hAF h.1)
  rcases UV.mem_compression.1 hB with ⟨hBG, hcB⟩ | ⟨hBG, -⟩
  · by_cases hyB : y ∈ B
    · exact ⟨y, mem_inter.2 ⟨hyA, hyB⟩⟩
    obtain ⟨z, hz⟩ := hc A₀ hA₀ B hBG
    rw [mem_inter] at hz
    by_cases hzx : z = x
    · subst hzx
      rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.2 hyB)
        (singleton_subset_iff.2 hz.2)] at hcB
      obtain ⟨w, hw⟩ := hc A₀ hA₀ _ hcB
      rw [mem_inter, mem_sdiff, sup_eq_union, mem_union, mem_singleton, mem_singleton] at hw
      rcases hw.2.1 with hwB | rfl
      · exact ⟨w, mem_inter.2 ⟨mem_compress_of_mem hw.1 hw.2.2, hwB⟩⟩
      · -- `y ∈ A₀`, so `A₀` is not moved by the shift, contradicting `A ∉ F`
        exfalso
        apply hAF
        unfold UV.compress
        split_ifs with h
        · exact absurd hw.1 (disjoint_singleton_left.1 h.1)
        · exact hA₀
    · exact ⟨z, mem_inter.2 ⟨mem_compress_of_mem hz.1 hzx, hz.2⟩⟩
  · have hyB : y ∈ B := singleton_subset_iff.1 (UV.le_of_mem_compression_of_notMem hB hBG)
    exact ⟨y, mem_inter.2 ⟨hyA, hyB⟩⟩

/-- Simultaneous shifting `S_{x→y}` preserves cross-intersection. -/
lemma cross_compression {x y : α} {F G : Finset (Finset α)}
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) :
    ∀ A ∈ UV.compression {y} {x} F, ∀ B ∈ UV.compression {y} {x} G, (A ∩ B).Nonempty := by
  intro A hA B hB
  by_cases hAF : A ∈ F
  · by_cases hBG : B ∈ G
    · exact hc A hAF B hBG
    · rw [inter_comm]
      exact cross_compression_aux (fun B hB A hA => by rw [inter_comm]; exact hc A hA B hB)
        hB hBG hA
  · exact cross_compression_aux hc hA hAF hB

lemma filter_compression_subset (x y : α) (s : Finset (Finset α)) :
    (UV.compression {y} {x} s).filter (fun A => x ∈ A) ⊆ s.filter (fun A => x ∈ A) := by
  intro A hA
  obtain ⟨hA, hxA⟩ := mem_filter.1 hA
  refine mem_filter.2 ⟨?_, hxA⟩
  by_contra hAs
  exact disjoint_singleton_left.1 (UV.disjoint_of_mem_compression_of_notMem hA hAs) hxA

lemma card_filter_compression_lt {x y : α} {s : Finset (Finset α)}
    (h : UV.compression {y} {x} s ≠ s) :
    #((UV.compression {y} {x} s).filter (fun A => x ∈ A)) < #(s.filter (fun A => x ∈ A)) := by
  obtain ⟨A, hAs, hA⟩ : ∃ A ∈ s, A ∉ UV.compression {y} {x} s := by
    by_contra! h'
    exact h (eq_of_subset_of_card_le h' (UV.card_compression _ _ _).le).symm
  have hxA : x ∈ A := by
    by_contra hxA
    apply hA
    have hc : UV.compress {y} {x} A = A := by
      unfold UV.compress
      split_ifs with h
      · exact absurd (singleton_subset_iff.1 h.2) hxA
      · rfl
    exact UV.mem_compression.2 (Or.inl ⟨hAs, hc.symm ▸ hAs⟩)
  refine card_lt_card ⟨filter_compression_subset x y s, fun hsub => ?_⟩
  exact hA (mem_filter.1 (hsub (mem_filter.2 ⟨hAs, hxA⟩))).1

/-- Shifting every set off `x` (simultaneously in `F` and `G`) until `G` is stable. -/
lemma exists_stable (x : α) {U : Finset α} {a b : ℕ} :
    ∀ (k : ℕ) (F G : Finset (Finset α)),
      #(F.filter (fun A => x ∈ A)) + #(G.filter (fun A => x ∈ A)) = k →
      (∀ A ∈ F, A ⊆ U ∧ #A = a) → (∀ B ∈ G, B ⊆ U ∧ #B = b) →
      (∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) →
      ∃ F' G' : Finset (Finset α), #F' = #F ∧ #G' = #G ∧ (∀ A ∈ F', A ⊆ U ∧ #A = a) ∧
        (∀ B ∈ G', B ⊆ U ∧ #B = b) ∧ (∀ A ∈ F', ∀ B ∈ G', (A ∩ B).Nonempty) ∧
        ∀ y ∈ U, ∀ B ∈ G', x ∈ B → y ∉ B → (B ∪ {y}) \ {x} ∈ G' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro F G hk hF hG hc
    by_cases hst : ∃ y ∈ U, UV.compression {y} {x} F ≠ F ∨ UV.compression {y} {x} G ≠ G
    · obtain ⟨y, hy, hne⟩ := hst
      have hF' := card_le_card (filter_compression_subset x y F)
      have hG' := card_le_card (filter_compression_subset x y G)
      have hlt : #((UV.compression {y} {x} F).filter (fun A => x ∈ A)) +
          #((UV.compression {y} {x} G).filter (fun A => x ∈ A)) < k := by
        rcases hne with h | h
        · have := card_filter_compression_lt h
          omega
        · have := card_filter_compression_lt h
          omega
      obtain ⟨F', G', h1, h2, h3, h4, h5, h6⟩ := ih _ hlt _ _ rfl (compression_props hy hF)
        (compression_props hy hG) (cross_compression hc)
      exact ⟨F', G', h1.trans (UV.card_compression _ _ _),
        h2.trans (UV.card_compression _ _ _), h3, h4, h5, h6⟩
    · push Not at hst
      refine ⟨F, G, rfl, rfl, hF, hG, hc, ?_⟩
      intro y hy B hB hxB hyB
      have := UV.compress_mem_compression (u := ({y} : Finset α)) (v := {x}) hB
      rw [(hst y hy).2, UV.compress_of_disjoint_of_le (disjoint_singleton_left.2 hyB)
        (singleton_subset_iff.2 hxB)] at this
      exact this

/-- For a `G` stable under the shifts off `x`, and `a + b < |U|`, the links of `F` and `G` at `x`
are cross-intersecting. -/
lemma cross_link_link {U : Finset α} {a b : ℕ} {x : α} {F G : Finset (Finset α)}
    (hU : a + b < #U) (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) (hG : ∀ B ∈ G, B ⊆ U ∧ #B = b)
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hstab : ∀ y ∈ U, ∀ B ∈ G, x ∈ B → y ∉ B → (B ∪ {y}) \ {x} ∈ G) :
    ∀ A ∈ link x F, ∀ B ∈ link x G, (A ∩ B).Nonempty := by
  intro A' hA' B' hB'
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
  obtain ⟨hAF, hxA⟩ := mem_filter.1 hA
  obtain ⟨hBG, hxB⟩ := mem_filter.1 hB
  have hcard : #(A ∪ B) < #U := by
    have := card_union_le A B
    rw [(hF A hAF).2, (hG B hBG).2] at this
    omega
  obtain ⟨y, hyU, hyAB⟩ := exists_mem_notMem_of_card_lt_card hcard
  rw [mem_union, not_or] at hyAB
  obtain ⟨w, hw⟩ := hc A hAF _ (hstab y hyU B hBG hxB hyAB.2)
  rw [mem_inter, mem_sdiff, mem_union, mem_singleton, mem_singleton] at hw
  rcases hw.2.1 with hwB | rfl
  · exact ⟨w, mem_inter.2 ⟨mem_erase.2 ⟨hw.2.2, hw.1⟩, mem_erase.2 ⟨hw.2.2, hwB⟩⟩⟩
  · exact absurd hw.1 hyAB.1

/-! ### The induction -/

/-- The additive form of the Frankl–Tokushige bound on ground sets of size `m`. -/
def FTHolds (α : Type*) [DecidableEq α] (m : ℕ) : Prop :=
  ∀ (U : Finset α) (a b : ℕ) (F G : Finset (Finset α)), #U = m → a ≤ b → a + b ≤ m →
    (∀ A ∈ F, A ⊆ U ∧ #A = a) → (∀ B ∈ G, B ⊆ U ∧ #B = b) →
    (∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) → F.Nonempty → G.Nonempty →
    #F + #G + (m - a).choose b ≤ m.choose b + 1

lemma card_erase_eq {U : Finset α} {x : α} {m : ℕ} (hU : #U = m + 1) (hx : x ∈ U) :
    #(U.erase x) = m := by
  rw [card_erase_of_mem hx, hU, Nat.add_sub_cancel]

/-- Inductive step when the link `F₁` and `G₀` are nonempty and `|F₀| + |G₁| ≤ C(m, b-1)`. -/
lemma step_link {m a b : ℕ} {U : Finset α} {x : α} {F G : Finset (Finset α)}
    (IH : FTHolds α m) (hU : #U = m + 1) (hx : x ∈ U) (ha : 1 ≤ a) (hab : a ≤ b)
    (habn : a + b ≤ m + 1) (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) (hG : ∀ B ∈ G, B ⊆ U ∧ #B = b)
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hF1 : (link x F).Nonempty) (hG0 : (avoid x G).Nonempty)
    (h2 : #(avoid x F) + #(link x G) ≤ m.choose (b - 1)) :
    #F + #G + (m + 1 - a).choose b ≤ (m + 1).choose b + 1 := by
  have h1 := IH (U.erase x) (a - 1) b (link x F) (avoid x G) (card_erase_eq hU hx) (by omega)
    (by omega) (link_props hF) (avoid_props hG) (cross_link_avoid hc) hF1 hG0
  have hFc := card_avoid_add_card_link x F
  have hGc := card_avoid_add_card_link x G
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e1 : m + 1 - a = m - (a - 1) := by omega
  rw [e1, Nat.choose_succ_succ' m b']
  rw [Nat.add_sub_cancel] at h2
  omega

/-- Inductive step when every set of `F` avoids `x` and `G₀` is nonempty. -/
lemma step_avoid {m a b : ℕ} {U : Finset α} {x : α} {F G : Finset (Finset α)}
    (IH : FTHolds α m) (hU : #U = m + 1) (hx : x ∈ U) (ha : 1 ≤ a) (hab : a ≤ b)
    (habn : a + b ≤ m) (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) (hG : ∀ B ∈ G, B ⊆ U ∧ #B = b)
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) (hF1 : link x F = ∅) {A₀ : Finset α}
    (hA₀ : A₀ ∈ F) (hG0 : (avoid x G).Nonempty) :
    #F + #G + (m + 1 - a).choose b ≤ (m + 1).choose b + 1 := by
  have hxA₀ : x ∉ A₀ := fun h => by
    have : A₀.erase x ∈ link x F := mem_image.2 ⟨A₀, mem_filter.2 ⟨hA₀, h⟩, rfl⟩
    rw [hF1] at this
    exact notMem_empty _ this
  have hA₀' : A₀ ∈ avoid x F := mem_filter.2 ⟨hA₀, hxA₀⟩
  have hU' := card_erase_eq hU hx
  have h1 := IH (U.erase x) a b (avoid x F) (avoid x G) hU' hab habn (avoid_props hF)
    (avoid_props hG) (cross_avoid_avoid hc) ⟨A₀, hA₀'⟩ hG0
  have h2 := card_add_choose_le_of_meet (avoid_props hF A₀ hA₀').1 (link_props hG)
    (fun B hB => cross_avoid_link hc A₀ hA₀' B hB)
  rw [hU', (avoid_props hF A₀ hA₀').2] at h2
  have hFc := card_avoid_add_card_link x F
  have hGc := card_avoid_add_card_link x G
  rw [hF1, card_empty] at hFc
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e1 : m + 1 - a = (m - a) + 1 := by omega
  rw [e1, Nat.choose_succ_succ' (m - a) b', Nat.choose_succ_succ' m b']
  rw [Nat.add_sub_cancel] at h2
  omega

/-- Inductive step for `a = b` when all four of `F₀, F₁, G₀, G₁` are nonempty and the links are
cross-intersecting. -/
lemma step_eq_both {m a : ℕ} {U : Finset α} {x : α} {F G : Finset (Finset α)}
    (IH : FTHolds α m) (hU : #U = m + 1) (hx : x ∈ U) (habn : a + a ≤ m)
    (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) (hG : ∀ B ∈ G, B ⊆ U ∧ #B = a)
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hF0 : (avoid x F).Nonempty) (hG0 : (avoid x G).Nonempty)
    (hF1 : (link x F).Nonempty) (hG1 : (link x G).Nonempty)
    (hc11 : ∀ A ∈ link x F, ∀ B ∈ link x G, (A ∩ B).Nonempty) :
    #F + #G + (m + 1 - a).choose a ≤ (m + 1).choose a + 1 := by
  have ha2 : 1 ≤ a - 1 := one_le_of_cross (link_props hF) hc11 hF1 hG1
  have hU' := card_erase_eq hU hx
  have h1 := IH (U.erase x) a a (avoid x F) (avoid x G) hU' le_rfl habn (avoid_props hF)
    (avoid_props hG) (cross_avoid_avoid hc) hF0 hG0
  have h2 := IH (U.erase x) (a - 1) (a - 1) (link x F) (link x G) hU' le_rfl (by omega)
    (link_props hF) (link_props hG) hc11 hF1 hG1
  have hFc := card_avoid_add_card_link x F
  have hGc := card_avoid_add_card_link x G
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
  have e1 : m + 1 - (c + 2) = (m - (c + 2)) + 1 := by omega
  have e2 : c + 2 - 1 = c + 1 := by omega
  have e3 : m - (c + 1) = (m - (c + 2)) + 1 := by omega
  rw [e2, e3, Nat.choose_succ_succ' (m - (c + 2)) c] at h2
  rw [e1, Nat.choose_succ_succ' (m - (c + 2)) (c + 1), Nat.choose_succ_succ' m (c + 1)]
  rw [show c + 1 + 1 = c + 2 from rfl]
  have hpos : 1 ≤ (m - (c + 2)).choose c := Nat.choose_pos (by omega)
  omega

lemma step_lt {m a b : ℕ} {U : Finset α} {F G : Finset (Finset α)}
    (IH : FTHolds α m) (hU : #U = m + 1) (ha : 1 ≤ a) (hab : a < b) (habn : a + b ≤ m)
    (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) (hG : ∀ B ∈ G, B ⊆ U ∧ #B = b)
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) (hFne : F.Nonempty) (hGne : G.Nonempty) :
    #F + #G + (m + 1 - a).choose b ≤ (m + 1).choose b + 1 := by
  obtain ⟨B₀, hB₀⟩ := hGne
  obtain ⟨x, hxU, hxB₀⟩ : ∃ x ∈ U, x ∉ B₀ :=
    exists_mem_notMem_of_card_lt_card (by rw [(hG B₀ hB₀).2, hU]; omega)
  have hG0 : (avoid x G).Nonempty := ⟨B₀, mem_filter.2 ⟨hB₀, hxB₀⟩⟩
  have hU' := card_erase_eq hU hxU
  rcases (link x F).eq_empty_or_nonempty with hF1 | hF1
  · obtain ⟨A₀, hA₀⟩ := hFne
    exact step_avoid IH hU hxU ha hab.le habn hF hG hc hF1 hA₀ hG0
  · refine step_link IH hU hxU ha hab.le (by omega) hF hG hc hF1 hG0 ?_
    rcases (avoid x F).eq_empty_or_nonempty with hF0 | hF0
    · rw [hF0, card_empty, zero_add, ← hU']
      exact card_le_choose_of_props (link_props hG)
    rcases (link x G).eq_empty_or_nonempty with hG1 | hG1
    · rw [hG1, card_empty, add_zero]
      refine (card_le_choose_of_props (avoid_props hF)).trans ?_
      rw [hU']
      exact choose_le_choose_of_between (by omega) (by omega)
    · have h := IH (U.erase x) a (b - 1) (avoid x F) (link x G) hU' (by omega) (by omega)
        (avoid_props hF) (link_props hG) (cross_avoid_link hc) hF0 hG1
      have hpos : 1 ≤ (m - a).choose (b - 1) := Nat.choose_pos (by omega)
      omega

lemma step_eq {m a : ℕ} {U : Finset α} {F G : Finset (Finset α)}
    (IH : FTHolds α m) (hU : #U = m + 1) (ha : 1 ≤ a) (habn : a + a ≤ m)
    (hF : ∀ A ∈ F, A ⊆ U ∧ #A = a) (hG : ∀ B ∈ G, B ⊆ U ∧ #B = a)
    (hc : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) (hFne : F.Nonempty) (hGne : G.Nonempty) :
    #F + #G + (m + 1 - a).choose a ≤ (m + 1).choose a + 1 := by
  obtain ⟨x, hxU⟩ : U.Nonempty := card_pos.1 (by omega)
  obtain ⟨F, G, hcF, hcG, hF, hG, hc, hstab⟩ := exists_stable x _ F G rfl hF hG hc
  rw [← hcF, ← hcG]
  have hFne : F.Nonempty := card_pos.1 (hcF ▸ card_pos.2 hFne)
  have hGne : G.Nonempty := card_pos.1 (hcG ▸ card_pos.2 hGne)
  have hU' := card_erase_eq hU hxU
  have hG0 : (avoid x G).Nonempty := by
    obtain ⟨B, hB⟩ := hGne
    by_cases hxB : x ∈ B
    · obtain ⟨y, hyU, hyB⟩ := exists_mem_notMem_of_card_lt_card
        (by rw [(hG B hB).2, hU]; omega : #B < #U)
      refine ⟨(B ∪ {y}) \ {x}, mem_filter.2 ⟨hstab y hyU B hB hxB hyB, ?_⟩⟩
      simp
    · exact ⟨B, mem_filter.2 ⟨hB, hxB⟩⟩
  rcases (link x F).eq_empty_or_nonempty with hF1 | hF1
  · obtain ⟨A₀, hA₀⟩ := hFne
    exact step_avoid IH hU hxU ha le_rfl habn hF hG hc hF1 hA₀ hG0
  rcases (avoid x F).eq_empty_or_nonempty with hF0 | hF0
  · refine step_link IH hU hxU ha le_rfl (by omega) hF hG hc hF1 hG0 ?_
    rw [hF0, card_empty, zero_add, ← hU']
    exact card_le_choose_of_props (link_props hG)
  rcases (link x G).eq_empty_or_nonempty with hG1 | hG1
  · -- symmetric to `step_avoid` with the roles of `F` and `G` exchanged
    obtain ⟨B₀, hB₀⟩ := hG0
    have := step_avoid IH hU hxU ha le_rfl habn hG hF
      (fun B hB A hA => by rw [inter_comm]; exact hc A hA B hB) hG1 (mem_filter.1 hB₀).1 hF0
    omega
  · exact step_eq_both IH hU hxU habn hF hG hc hF0 hG0 hF1 hG1
      (cross_link_link (by omega) hF hG hc hstab)

theorem ftHolds : ∀ m, FTHolds α m := by
  intro m
  induction m with
  | zero =>
    intro U a b F G _ _ habn hF _ hc hFne hGne
    have := one_le_of_cross hF hc hFne hGne
    omega
  | succ m ih =>
    intro U a b F G hU hab habn hF hG hc hFne hGne
    have ha := one_le_of_cross hF hc hFne hGne
    rcases Nat.lt_or_ge (a + b) (m + 1) with hlt | hge
    · rcases hab.lt_or_eq with hab' | rfl
      · exact step_lt ih hU ha hab' (by omega) hF hG hc hFne hGne
      · exact step_eq ih hU ha (by omega) hF hG hc hFne hGne
    · have h := card_add_card_le_of_eq (by omega : a + b = #U) hF hG hc
      have e : m + 1 - a = b := by omega
      rw [e, Nat.choose_self, ← hU]
      omega

end FT

/-- **Frankl–Tokushige** (Theorem 9.9, sharp form): nonempty cross-intersecting
`a`-uniform and `b`-uniform families on `[n]` with `a ≤ b` and `a + b ≤ n` satisfy
`|F| + |G| ≤ C(n,b) - C(n-a,b) + 1`.  Non-emptiness of both families is necessary. -/
theorem cross_intersecting_FT {n a b : ℕ} (hab : a ≤ b) (hn : a + b ≤ n)
    (F G : Finset (Finset (Fin n))) (hF : ∀ A ∈ F, A.card = a) (hG : ∀ B ∈ G, B.card = b)
    (hcross : ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) (hFne : F.Nonempty) (hGne : G.Nonempty) :
    F.card + G.card ≤ n.choose b - (n - a).choose b + 1 := by
  have h := FT.ftHolds n (Finset.univ : Finset (Fin n)) a b F G (by simp) hab hn
    (fun A hA => ⟨subset_univ _, hF A hA⟩) (fun B hB => ⟨subset_univ _, hG B hB⟩) hcross hFne hGne
  have hle : (n - a).choose b ≤ n.choose b := Nat.choose_le_choose b (Nat.sub_le n a)
  omega

/-- The sharp bound is at most the weak one, `C(n,b)`. -/
lemma FT_bound_le_choose {n a b : ℕ} (hn : a + b ≤ n) :
    n.choose b - (n - a).choose b + 1 ≤ n.choose b := by
  have hpos : 1 ≤ (n - a).choose b := Nat.choose_pos (by omega)
  have hle : (n - a).choose b ≤ n.choose b := Nat.choose_le_choose b (Nat.sub_le n a)
  omega

/-- The Frankl–Tokushige bound is attained (for `1 ≤ a`): `F = {A₀}`, `G` = all `b`-sets
meeting `A₀`. -/
theorem cross_intersecting_FT_sharp {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hn : a + b ≤ n) :
    ∃ F G : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = a) ∧ (∀ B ∈ G, B.card = b) ∧
      (∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty) ∧ F.Nonempty ∧ G.Nonempty ∧
      F.card + G.card = n.choose b - (n - a).choose b + 1 := by
  obtain ⟨A₀, -, hA₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := a)
    (by simp; omega)
  set G := (univ.powersetCard b).filter (fun B : Finset (Fin n) => (A₀ ∩ B).Nonempty) with hGdef
  have hcompl : (univ.powersetCard b).filter (fun B : Finset (Fin n) => ¬(A₀ ∩ B).Nonempty) =
      (univ \ A₀).powersetCard b := by
    ext B
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, not_nonempty_iff_eq_empty,
      subset_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [disjoint_iff_inter_eq_empty, inter_comm]; exact h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by rw [inter_comm, ← disjoint_iff_inter_eq_empty]; exact h1⟩
  have hcard : #G + (n - a).choose b = n.choose b := by
    have := card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n)).powersetCard b) (fun B : Finset (Fin n) => (A₀ ∩ B).Nonempty)
    rw [hcompl, card_powersetCard, card_powersetCard, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, hA₀] at this
    exact this
  have hpos : 1 ≤ (n - a).choose b := Nat.choose_pos (by omega)
  refine ⟨{A₀}, G, by simpa using hA₀, fun B hB => (mem_powersetCard.1 (mem_filter.1 hB).1).2,
    fun A hA B hB => ?_, singleton_nonempty _, card_pos.1 ?_, ?_⟩
  · rw [mem_singleton.1 hA]
    exact (mem_filter.1 hB).2
  · obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < #A₀)
    obtain ⟨B, hzB, -, hB⟩ := exists_subsuperset_card_eq (s := {z}) (t := (univ : Finset (Fin n)))
      (n := b) (subset_univ _) (by simp; omega) (by simp; omega)
    have hBG : B ∈ G := mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hB⟩,
      ⟨z, mem_inter.2 ⟨hz, hzB (mem_singleton_self z)⟩⟩⟩
    exact card_pos.2 ⟨B, hBG⟩
  · rw [card_singleton]
    omega

end Applications

end

end Invariance.FKMW
