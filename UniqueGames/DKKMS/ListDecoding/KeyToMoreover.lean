import UniqueGames.DKKMS.ListDecoding.KeyTwo

/-!
# From the good event to a petal function on the list

This file composes the middle of the proof of the list-decoding lemma (Lemma "List size bound",
§3.4) of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games
Conjecture?*.  The first key inequality gives the good event `⋁ᵢ (Sᵢ ∧ Pᵢ)` constant mass; the
second key inequality (the bound `τ⁴/100` on the part where neither label is on the list) says one
of its two labels is explained by a function from `W`'s agreement list; the sum over the disjoint
pieces picks an index `i`; the marginal drops the other top; the reverse transfer descends to the
petal `W_i`; and the paper's claim `∃ i, f|_{W_i} = g_i` follows: `g_i` is *literally* the
restriction of a list function (`exists_petal_eq_resLE`).

That conclusion is what contradicts maximality: `(f, W)` occurs, `W ⊋ W_i`, and
`f|_{W_i} = g_i`, so `(g_i, W_i)` was not maximal.

The union bound of `exists_onList_side` may leave either top, so both cases are handled; they
differ only in which marginal is used, and the good event constrains both labels identically.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-- `L` lies in the petal `U ≤ W`, and on `L` the petal function `g_i` agrees with the restriction
of some function from `W`'s `β`-agreement list (`listFinset F W β`). -/
def OnListAt (F : Assignment ell V) (W U : Submodule F2 V) (gi : LocalFun U) (β : ℝ)
    (L : GrVertex ell V) : Prop :=
  (L : Submodule F2 V) ≤ U ∧ ∃ f ∈ listFinset F W β, ∃ hUW : U ≤ W,
    ∀ h : (L : Submodule F2 V) ≤ U, resLE h gi = resLE h (resLE hUW f)

omit [Module.Finite F2 V] in
theorem OnListAt.le {F : Assignment ell V} {W U : Submodule F2 V} {gi : LocalFun U} {β : ℝ}
    {L : GrVertex ell V} (h : OnListAt F W U gi β L) : (L : Submodule F2 V) ≤ U :=
  h.1

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- On the good event's `i`-th piece, a label that is on `W`'s list satisfies `OnListAt`. -/
theorem onListAt_of_agreesWith {F : Assignment ell V} {W U : Submodule F2 V} (hUW : U ≤ W)
    {gi : LocalFun U} {β : ℝ} {L : GrVertex ell V}
    (h₁ : AgreesWith F U gi L) (h₂ : ¬ OffListOn F β W L) :
    OnListAt F W U gi β L := by
  classical
  obtain ⟨f, hf, heq⟩ := exists_listFun_of_not_offListOn hUW h₁ h₂
  exact ⟨h₁.le, f, mem_listFinset.2 hf, hUW, heq⟩

open Boolean Grassmann
open Classical in
/-- **The petal function is on the list, from the density.**  `OnListAt` implies the predicate of
`exists_eq_resLE_of_lt_avgOn`, so if the `OnListAt` density exceeds `|list|·2^{-ℓ}`, then `g_i`
is the restriction of a list function. -/
theorem exists_eq_resLE_of_onListAt {F : Assignment ell V} {W U : Submodule F2 V} (hUW : U ≤ W)
    {gi : LocalFun U} {β : ℝ}
    (hlarge : ((listFinset F W β).card : ℝ) / 2 ^ ell
      < Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
          (fun L : GrVertex ell V => if OnListAt F W U gi β L then (1 : ℝ) else 0)) :
    ∃ f ∈ listFinset F W β, gi = resLE hUW f := by
  classical
  refine exists_eq_resLE_of_lt_avgOn hUW gi (lt_of_lt_of_le hlarge ?_)
  refine ThreeLin.avgOn_le_avgOn _ fun L _ => ?_
  by_cases h : OnListAt F W U gi β L
  · rw [ite_eq_left h]
    obtain ⟨-, f, hf, hUW', heq⟩ := h
    rw [ite_eq_left ⟨f, hf, heq⟩]
  · rw [ite_eq_right h]
    positivity

/-! ## The composition -/

open Boolean Grassmann
open Classical in
/-- **The two key inequalities and the claim `∃ i, f|_{W_i} = g_i`, composed.**  For `ℓ` large
(and `2^{-ℓ} < β²`): if the petals `W_i ≤ W` have codimension `s`, the good event has mass at
least `δ ≥ 10β^{1/3}`, and `|list|·2^{-ℓ} < 2^{s(2ℓ-b)}·(δ - 10β^{1/3})/(2|I|)` with `b = ℓ/10`,
then some petal's local function `g i` is the restriction of a function from `W`'s
`β`-agreement list. -/
theorem exists_petal_eq_resLE (β : ℝ) (hβ : 0 < β) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, (2 : ℝ) ^ (-(ell : ℤ)) < β ^ 2 →
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
        (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ (F : Assignment ell V) {ι : Type} [DecidableEq ι] (I : Finset ι)
          (Wi : ι → Submodule F2 V) (g : ∀ i, LocalFun (Wi i)) (s : ℕ) (δ : ℝ),
          I.Nonempty →
          (∀ i ∈ I, Wi i ≤ W) →
          (∀ i ∈ I, Module.finrank F2 (Wi i) + s = Module.finrank F2 W) →
          (∀ i ∈ I, ell ≤ Module.finrank F2 (Wi i)) →
          δ ≤ prob (flagWeight (ell / 10) ell W) (goodEvent (ell / 10) W I Wi F g) →
          0 ≤ δ - 10 * β ^ ((1 : ℝ) / 3) →
          ((listFinset F W β).card : ℝ) / 2 ^ ell
            < 2 ^ (s * (2 * ell - ell / 10))
              * ((δ - 10 * β ^ ((1 : ℝ) / 3)) / 2 / I.card) →
          ∃ i ∈ I, ∃ f ∈ listFinset F W β, ∃ h : Wi i ≤ W, g i = resLE h f := by
  classical
  obtain ⟨ℓ₀, hside⟩ := exists_onList_side β hβ
  refine ⟨ℓ₀, fun ell hell hβℓ V _ _ _ _ W hW F ι _ I Wi g s δ hI hWiW hcodim hdim hmass
    hpos hbig => ?_⟩
  have hb : ell / 10 ≤ ell := Nat.div_le_self ell 10
  have hWell : ell ≤ Module.finrank F2 W := by omega
  set X : ℝ := (δ - 10 * β ^ ((1 : ℝ) / 3)) / 2 with hXdef
  have hX0 : 0 ≤ X := by rw [hXdef]; linarith
  -- the predicate of the claim `∃ i, f|_{W_i} = g_i`
  set P : ι → GrVertex ell V → Prop := fun i L => OnListAt F W (Wi i) (g i) β L with hPdef
  have hP : ∀ i, ∀ L : GrVertex ell V, P i L → (L : Submodule F2 V) ≤ Wi i := fun i L h => h.le
  -- second key inequality: one of the two labels is on the list
  have hsplit := hside ell hell hβℓ V W hW F (goodEvent (ell / 10) W I Wi F g) δ
    (fun t ht => goodEvent_agreeAt ht) hmass
  -- both cases produce the same conclusion
  have hkey : ∀ (A : ι → Finset (GrVertex (ell / 10) V × GrVertex ell V × GrVertex ell V)),
      (I : Set ι).PairwiseDisjoint A →
      (∀ i ∈ I, ∀ t ∈ A i, t ∈ flagTriples (ell / 10) ell (Wi i) ∧ P i t.2.1) →
      X ≤ prob (flagWeight (ell / 10) ell W) (I.biUnion A) →
      ∃ i ∈ I, ∃ f ∈ listFinset F W β, ∃ h : Wi i ≤ W, g i = resLE h f := by
    intro A hdisj hA hXle
    obtain ⟨i, hiI, hi⟩ := exists_index_le_avgOn_petal_flag (c := s) hb I hI Wi hWiW hcodim
      hdim P A hdisj hA hX0 hXle
    obtain ⟨f, hf, hgi⟩ := exists_eq_resLE_of_onListAt (hWiW i hiI) (lt_of_lt_of_le hbig hi)
    exact ⟨i, hiI, f, hf, hWiW i hiI, hgi⟩
  have hkey' : ∀ (A : ι → Finset (GrVertex (ell / 10) V × GrVertex ell V × GrVertex ell V)),
      (I : Set ι).PairwiseDisjoint A →
      (∀ i ∈ I, ∀ t ∈ A i, t ∈ flagTriples (ell / 10) ell (Wi i) ∧ P i t.2.2) →
      X ≤ prob (flagWeight (ell / 10) ell W) (I.biUnion A) →
      ∃ i ∈ I, ∃ f ∈ listFinset F W β, ∃ h : Wi i ≤ W, g i = resLE h f := by
    intro A hdisj hA hXle
    obtain ⟨i, hiI, hi⟩ := exists_index_le_avgOn_petal_flag_snd (c := s) hb I hI Wi hWiW hcodim
      hdim P A hdisj hA hX0 hXle
    obtain ⟨f, hf, hgi⟩ := exists_eq_resLE_of_onListAt (hWiW i hiI) (lt_of_lt_of_le hbig hi)
    exact ⟨i, hiI, f, hf, hWiW i hiI, hgi⟩
  rcases hsplit with hL | hL
  · refine hkey (fun i => (flagAgree (ell / 10) ell W (AgreesWith F (Wi i) (g i))
      ∩ privatePart I (fun i => flagBelow (ell / 10) ell W (Wi i)) i).filter
      fun t => ¬ OffListOn F β W t.2.1) ?_ ?_ ?_
    · exact fun i hi j hj hij => Finset.disjoint_filter_filter
        (goodEvent_pairwiseDisjoint W I Wi F g hi hj hij)
    · intro i hi t ht
      obtain ⟨htp, hoff⟩ := Finset.mem_filter.1 ht
      obtain ⟨htf, hag⟩ := agreesWith_of_mem_goodEvent_piece htp
      obtain ⟨-, -, hag2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 htp).1
      exact ⟨mem_flagTriples_of_tops_le htf hag.le hag2.le,
        onListAt_of_agreesWith (hWiW i hi) hag hoff⟩
    · rw [← Finset.filter_biUnion]
      exact hL
  · refine hkey' (fun i => (flagAgree (ell / 10) ell W (AgreesWith F (Wi i) (g i))
      ∩ privatePart I (fun i => flagBelow (ell / 10) ell W (Wi i)) i).filter
      fun t => ¬ OffListOn F β W t.2.2) ?_ ?_ ?_
    · exact fun i hi j hj hij => Finset.disjoint_filter_filter
        (goodEvent_pairwiseDisjoint W I Wi F g hi hj hij)
    · intro i hi t ht
      obtain ⟨htp, hoff⟩ := Finset.mem_filter.1 ht
      obtain ⟨htf, hag⟩ := agreesWith_of_mem_goodEvent_piece htp
      obtain ⟨-, -, hag2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 htp).1
      exact ⟨mem_flagTriples_of_tops_le htf hag.le hag2.le,
        onListAt_of_agreesWith (hWiW i hi) hag2 hoff⟩
    · rw [← Finset.filter_biUnion]
      exact hL

open Boolean
open Classical in
/-- **One `ℓ₀` for `exists_petal_eq_resLE` across the codimension classes.**  `β` is indexed by
`i` (`exists_beta_vec`), so the threshold of `exists_petal_eq_resLE` is too; since `i` ranges
over `[1,r]`, the `Finset.sup` gives one threshold that serves for all.

Every constant mentioning `τ_i` must be indexed in this way (as are the petal count and the two
thresholds `ℓ₀` of `exists_uniform_petal_count_vec` and `exists_uniform_ell0_global_vec`),
because the pigeonhole's `i` is revealed only after the constant has to be fixed. -/
theorem exists_uniform_ell0_moreover_vec (r : ℕ) (βf : ℕ → ℝ)
    (hβ : ∀ i, 1 ≤ i → i ≤ r → 0 < βf i) :
    ∃ ℓ₀ : ℕ, ∀ i, 1 ≤ i → i ≤ r → ∀ ell ≥ ℓ₀, (2 : ℝ) ^ (-(ell : ℤ)) < βf i ^ 2 →
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
        (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ (F : Assignment ell V) {ι : Type} [DecidableEq ι] (I : Finset ι)
          (Wi : ι → Submodule F2 V) (g : ∀ j, LocalFun (Wi j)) (s : ℕ) (δ : ℝ),
          I.Nonempty →
          (∀ j ∈ I, Wi j ≤ W) →
          (∀ j ∈ I, Module.finrank F2 (Wi j) + s = Module.finrank F2 W) →
          (∀ j ∈ I, ell ≤ Module.finrank F2 (Wi j)) →
          δ ≤ prob (flagWeight (ell / 10) ell W) (goodEvent (ell / 10) W I Wi F g) →
          0 ≤ δ - 10 * βf i ^ ((1 : ℝ) / 3) →
          ((listFinset F W (βf i)).card : ℝ) / 2 ^ ell
            < 2 ^ (s * (2 * ell - ell / 10))
              * ((δ - 10 * βf i ^ ((1 : ℝ) / 3)) / 2 / I.card) →
          ∃ j ∈ I, ∃ f ∈ listFinset F W (βf i), ∃ h : Wi j ≤ W, g j = resLE h f := by
  classical
  have h : ∀ i : ℕ, ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀,
      (2 : ℝ) ^ (-(ell : ℤ)) < (if 1 ≤ i ∧ i ≤ r then βf i else 1) ^ 2 →
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
        (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ (F : Assignment ell V) {ι : Type} [DecidableEq ι] (I : Finset ι)
          (Wi : ι → Submodule F2 V) (g : ∀ j, LocalFun (Wi j)) (s : ℕ) (δ : ℝ),
          I.Nonempty →
          (∀ j ∈ I, Wi j ≤ W) →
          (∀ j ∈ I, Module.finrank F2 (Wi j) + s = Module.finrank F2 W) →
          (∀ j ∈ I, ell ≤ Module.finrank F2 (Wi j)) →
          δ ≤ prob (flagWeight (ell / 10) ell W) (goodEvent (ell / 10) W I Wi F g) →
          0 ≤ δ - 10 * (if 1 ≤ i ∧ i ≤ r then βf i else 1) ^ ((1 : ℝ) / 3) →
          ((listFinset F W (if 1 ≤ i ∧ i ≤ r then βf i else 1)).card : ℝ) / 2 ^ ell
            < 2 ^ (s * (2 * ell - ell / 10))
              * ((δ - 10 * (if 1 ≤ i ∧ i ≤ r then βf i else 1) ^ ((1 : ℝ) / 3)) / 2 / I.card) →
          ∃ j ∈ I, ∃ f ∈ listFinset F W (if 1 ≤ i ∧ i ≤ r then βf i else 1),
            ∃ h : Wi j ≤ W, g j = resLE h f := by
    intro i
    refine exists_petal_eq_resLE _ ?_
    by_cases hc : 1 ≤ i ∧ i ≤ r
    · rw [ite_eq_left hc]
      exact hβ i hc.1 hc.2
    · rw [ite_eq_right hc]
      norm_num
  choose f hf using h
  refine ⟨(Finset.Icc 1 r).sup f, fun i hi1 hir ell hell => ?_⟩
  have hmem : i ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨hi1, hir⟩
  have hstep := hf i ell (le_trans (Finset.le_sup hmem) hell)
  simpa [ite_eq_left (And.intro hi1 hir)] using hstep

end UniqueGames.DKKMS
