import Grassmann.MZ.Basic
import Hardness.FourToOne.Prelim.BilinearForms

/-!
# Two-sided pseudorandomness implies Minzer–Zheng's sum condition

**Definition D.1** of TR26-179 (Fei, Minzer and Wang, "On the Hardness of 4-to-1 Games with Perfect
Completeness") calls `𝓛 ⊆ Gr(𝔽₂^n, ℓ)` `(q, ε)`-pseudorandom when every zoom window
`{L | Q ≤ L ≤ W}` with `dim Q = q` **and** `codim W = q` contains at most an `ε` fraction of `𝓛`
(`Grassmann.MZ.IsPseudorandomFamilyTR`).  Lemma A.18 of Minzer–Zheng ("Near optimal
alphabet-soundness tradeoff PCPs") instead assumes the bound for every `Q ≤ W` with
`dim Q + codim W ≤ r` (`Grassmann.MZ.IsPseudorandomFamily`).  Neither definition is a syntactic instance of the
other: the sum condition at `r = q` includes, for example, the pair `(dim Q, codim W) = (q, 0)`,
which Definition D.1 never names.

This file proves the implication, used in the proof of `Hardness.FourToOne.grassmannExpansion`:

  **two-sided at `q` ⟹ sum condition at `q`**, for every `q ≤ ℓ` with `ℓ + q ≤ n`
  (`isPseudorandomFamily_of_TR`),

and combines it with Minzer–Zheng's Lemma A.18 (`isRestrictionGlobal_colIndicator_of_TR`).

The proof is a refinement/averaging argument over flags.  Fix `Q ≤ W` with `dim Q = a`,
`codim W = b`, `a + b ≤ q`, and let `𝓕` be the set of pairs `(Q', W')` with

  `Q ≤ Q' ≤ W' ≤ W`,  `dim Q' = q`,  `codim W' = q`

(`budgetFlags`).  Every `L` in the window `{L | Q ≤ L ≤ W, dim L = ℓ}` is compatible with the
*same number* of flags, namely `[ℓ-a, q-a]₂ · [(n-b)-ℓ, (n-q)-ℓ]₂`: the first factor counts the
`Q'` between `Q` and `L`, the second the `W'` between `L` and `W`, and both are interval counts,
so they depend on dimensions alone (`Hardness.FourToOne.card_sliceFinset_eq_gauss2`).  Double
counting the incidences `(L, (Q', W'))` therefore turns the window average into an average of the
two-sided windows, and the bound passes through unchanged: no constant is lost.

`avgOn_le_of_constant_fibre` isolates the double count as a statement about an arbitrary
incidence structure with constant fibres; it is the only nontrivial step.
-/

noncomputable section

namespace Hardness.FourToOne

open Finset
open scoped Classical

/-! ## The abstract refinement average -/

/-- **Refinement averaging.**  If a finite family `R : 𝓕 → Finset α` of subsets of `T` covers
every point of `T` exactly `N > 0` times, and every `R F` has average of `g` at most `ε`, then so
does `T`.

Only the *constancy* of the fibre count is used; the sizes `|R F|` need not be equal, because
`∑_F |R F| = N · |T|` is the same double count applied to `g = 1`. -/
theorem avgOn_le_of_constant_fibre {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (𝓕 : Finset β) (R : β → Finset α) (g : α → ℝ) (ε : ℝ) (N : ℕ)
    (hRT : ∀ F ∈ 𝓕, R F ⊆ T)
    (hfib : ∀ a ∈ T, (𝓕.filter fun F => a ∈ R F).card = N)
    (hN : 0 < N)
    (hbound : ∀ F ∈ 𝓕, (∑ a ∈ R F, g a) ≤ ε * (R F).card) :
    (∑ a ∈ T, g a) ≤ ε * T.card := by
  classical
  have key : ∀ h : α → ℝ,
      (∑ F ∈ 𝓕, ∑ a ∈ R F, h a) = (N : ℝ) * ∑ a ∈ T, h a := by
    intro h
    have hinner : ∀ F ∈ 𝓕,
        (∑ a ∈ R F, h a) = ∑ a ∈ T, (if a ∈ R F then h a else 0) := by
      intro F hF
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hRT F hF)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have hpt : ∀ a ∈ T,
        (∑ F ∈ 𝓕, (if a ∈ R F then h a else 0)) = (N : ℝ) * h a := by
      intro a ha
      rw [← Finset.sum_filter, Finset.sum_const, hfib a ha, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  have hg := key g
  have hone := key (fun _ => (1 : ℝ))
  have hcard : (∑ F ∈ 𝓕, ((R F).card : ℝ)) = (N : ℝ) * T.card := by
    simpa using hone
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmain : (N : ℝ) * (∑ a ∈ T, g a) ≤ (N : ℝ) * (ε * T.card) := by
    calc
      (N : ℝ) * (∑ a ∈ T, g a) = ∑ F ∈ 𝓕, ∑ a ∈ R F, g a := hg.symm
      _ ≤ ∑ F ∈ 𝓕, ε * ((R F).card : ℝ) := Finset.sum_le_sum hbound
      _ = ε * ∑ F ∈ 𝓕, ((R F).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = ε * ((N : ℝ) * T.card) := by rw [hcard]
      _ = (N : ℝ) * (ε * T.card) := by ring
  exact le_of_mul_le_mul_left hmain hNpos

/-! ## Minzer–Zheng's Grassmann interval is the ambient zoom window -/

variable {n : ℕ}

/-- `Grassmann.MZ.grInterval` and `Hardness.FourToOne.sliceFinset` are the same `Finset`. -/
theorem grInterval_eq_sliceFinset (l : ℕ) (Q W : Submodule (ZMod 2) (F2Vec (Fin n))) :
    Grassmann.MZ.grInterval l Q W = sliceFinset Q W l := by
  classical
  ext L
  rw [Grassmann.MZ.grInterval]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sliceFinset]
  tauto

/-- The flags `(Q', W')` with `Q ≤ Q' ≤ W' ≤ W`, `dim Q' = q` and `dim W' = n - q`: the two-sided
windows of Definition D.1 that refine the window `{L | Q ≤ L ≤ W}`. -/
def budgetFlags {ι : Type*} [Fintype ι] [DecidableEq ι] (n q : ℕ) (Q W : Submodule (ZMod 2) (F2Vec ι)) :
    Finset (Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) :=
  Finset.univ.filter fun p =>
    Q ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ W ∧
      Module.finrank (ZMod 2) p.1 = q ∧ Module.finrank (ZMod 2) p.2 = n - q

theorem mem_budgetFlags {ι : Type*} [Fintype ι] [DecidableEq ι] {n q : ℕ} {Q W : Submodule (ZMod 2) (F2Vec ι)}
    {p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)} :
    p ∈ budgetFlags n q Q W ↔
      Q ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ W ∧
        Module.finrank (ZMod 2) p.1 = q ∧ Module.finrank (ZMod 2) p.2 = n - q := by
  classical
  rw [budgetFlags, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- **The constant fibre count.**  For every `L` in the window `{L | Q ≤ L ≤ W, dim L = ℓ}` the
number of refining flags through `L` is `[ℓ-a, q-a]₂ · [dim W - ℓ, (n-q)-ℓ]₂`, which mentions only
dimensions. -/
theorem card_budgetFlags_through {ι : Type*} [Fintype ι] [DecidableEq ι] {n l q : ℕ} {Q W L : Submodule (ZMod 2) (F2Vec ι)}
    (hQL : Q ≤ L) (hLW : L ≤ W) (hLdim : Module.finrank (ZMod 2) L = l)
    (hQq : Module.finrank (ZMod 2) Q ≤ q) (hlq : l ≤ n - q) :
    ((budgetFlags n q Q W).filter fun p => p.1 ≤ L ∧ L ≤ p.2).card
      = Grassmann.NonExpanding.gauss2 (l - Module.finrank (ZMod 2) Q)
            (q - Module.finrank (ZMod 2) Q)
        * Grassmann.NonExpanding.gauss2 (Module.finrank (ZMod 2) W - l) (n - q - l) := by
  classical
  have hset : ((budgetFlags n q Q W).filter fun p => p.1 ≤ L ∧ L ≤ p.2)
      = sliceFinset Q L q ×ˢ sliceFinset L W (n - q) := by
    ext p
    simp only [Finset.mem_filter, mem_budgetFlags, Finset.mem_product, mem_sliceFinset]
    constructor
    · rintro ⟨⟨h1, _, h3, h4, h5⟩, h6, h7⟩
      exact ⟨⟨h1, h6, h4⟩, ⟨h7, h3, h5⟩⟩
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      exact ⟨⟨h1, le_trans h2 h4, h5, h3, h6⟩, h2, h4⟩
  rw [hset, Finset.card_product,
    card_sliceFinset_eq_gauss2 hQL hQq,
    card_sliceFinset_eq_gauss2 hLW (by rw [hLdim]; exact hlq), hLdim]


/-- Let `q ≤ ℓ`, `ℓ + q ≤ n`, `dim W ≤ n`, `dim Q ≤ q` and `n - dim W ≤ q`.  If on every two-sided
window `{L | Q' ≤ L ≤ W'}` refining `{L | Q ≤ L ≤ W}` (with `dim Q' = q`, `dim W' = n - q`) the
average of `g` over the `ℓ`-dimensional members is at most `ε`, then so is the average over the
`ℓ`-dimensional members of the parent window. -/
theorem avgOn_sliceFinset_le_of_refinements
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n l q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hql : q ≤ l) (hn : l+q ≤ n)
    (Q W : Submodule (ZMod 2) (F2Vec ι))
    (hWle : Module.finrank (ZMod 2) W ≤ n)
    (hQq : Module.finrank (ZMod 2) Q ≤ q)
    (hWq : n-Module.finrank (ZMod 2) W ≤ q)
    (g : Submodule (ZMod 2) (F2Vec ι) → ℝ)
    (h : ∀ A B, Q ≤ A → A ≤ B → B ≤ W →
      Module.finrank (ZMod 2) A = q → Module.finrank (ZMod 2) B = n-q →
      Grassmann.EKL.avgOn (sliceFinset A B l) g ≤ ε) :
    Grassmann.EKL.avgOn (sliceFinset Q W l) g ≤ ε := by
  classical
  let a := Module.finrank (ZMod 2) Q
  let b := n - Module.finrank (ZMod 2) W
  have hQa : Module.finrank (ZMod 2) Q = a := rfl
  have hWb : Module.finrank (ZMod 2) W+b=n := by dsimp [b]; omega
  have hqn : q ≤ n := by omega
  have hbq : b ≤ q := hWq
  have haq : a ≤ q := hQq
  have hlnq : l ≤ n-q := by omega
  have hNpos : 0 < Grassmann.NonExpanding.gauss2 (l-a) (q-a) *
      Grassmann.NonExpanding.gauss2 (n-b-l) (n-q-l) :=
    Nat.mul_pos (Grassmann.NonExpanding.gauss2_pos (by omega))
      (Grassmann.NonExpanding.gauss2_pos (by omega))
  have hWdim : Module.finrank (ZMod 2) W = n-b := by omega
  have hsum : (∑ L ∈ sliceFinset Q W l, g L) ≤ ε * (sliceFinset Q W l).card := by
    refine avgOn_le_of_constant_fibre (sliceFinset Q W l) (budgetFlags n q Q W)
      (fun p => sliceFinset p.1 p.2 l) g ε _ ?_ ?_ hNpos ?_
    · intro p hp
      obtain ⟨h1, _, h3, _, _⟩ := mem_budgetFlags.1 hp
      intro L hL
      rw [mem_sliceFinset] at hL ⊢
      exact ⟨le_trans h1 hL.1, le_trans hL.2.1 h3, hL.2.2⟩
    · intro L hL
      obtain ⟨hQL,hLW,hLdim⟩ := mem_sliceFinset.1 hL
      have hfilter : ((budgetFlags n q Q W).filter fun p => L ∈ sliceFinset p.1 p.2 l) =
          ((budgetFlags n q Q W).filter fun p => p.1 ≤ L ∧ L ≤ p.2) := by
        refine Finset.filter_congr fun p _ => ?_
        simp [mem_sliceFinset,hLdim]
      rw [hfilter,card_budgetFlags_through hQL hLW hLdim hQq hlnq,hQa,hWdim]
    · intro p hp
      obtain ⟨h1,h2,h3,h4,h5⟩ := mem_budgetFlags.1 hp
      have hh := h p.1 p.2 h1 h2 h3 h4 h5
      unfold Grassmann.EKL.avgOn at hh
      rcases Nat.eq_zero_or_pos (sliceFinset p.1 p.2 l).card with hc | hc
      · rw [Finset.card_eq_zero.1 hc]
        simp
      · have hcpos : (0 : ℝ) < ((sliceFinset p.1 p.2 l).card : ℝ) := by exact_mod_cast hc
        rw [div_le_iff₀ hcpos] at hh
        exact hh
  unfold Grassmann.EKL.avgOn
  rcases Nat.eq_zero_or_pos (sliceFinset Q W l).card with hc | hc
  · rw [Finset.card_eq_zero.1 hc]
    simpa using hε
  · have hcpos : (0 : ℝ) < ((sliceFinset Q W l).card : ℝ) := by exact_mod_cast hc
    rw [div_le_iff₀ hcpos]
    exact hsum

/-! ## From the two-sided condition to the sum condition -/

/-- For `q ≤ ℓ` and `ℓ + q ≤ n`, under Definition D.1 at `q`, every window with `dim Q ≤ q` and
`codim W ≤ q` has `𝓛`-density at most `ε`. -/
theorem zoomMeasure_le_of_TR {n l q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hql : q ≤ l) (hn : l + q ≤ n)
    (𝓛 : Set (Submodule (ZMod 2) (F2Vec (Fin n))))
    (h : Grassmann.MZ.IsPseudorandomFamilyTR n l q ε 𝓛)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin n)))
    (hQq : Module.finrank (ZMod 2) Q ≤ q)
    (hWq : n - Module.finrank (ZMod 2) W ≤ q) :
    Grassmann.MZ.zoomMeasure l Q W 𝓛 ≤ ε := by
  classical
  have hWle : Module.finrank (ZMod 2) W ≤ n := by
    have hh := Submodule.finrank_le W
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hh
  have hh := avgOn_sliceFinset_le_of_refinements hε hql hn Q W hWle hQq hWq
    (fun L => if L ∈ 𝓛 then (1 : ℝ) else 0) (by
      intro A B _ hAB _ hA hB
      have hbound := h A B hA (by rw [hB]; omega) hAB
      simpa only [Grassmann.MZ.zoomMeasure,grInterval_eq_sliceFinset] using hbound)
  simpa only [Grassmann.MZ.zoomMeasure,grInterval_eq_sliceFinset] using hh

/-- **Two-sided implies sum pseudorandomness** (used for Lemma D.6).  TR26-179's two-sided
pseudorandomness at `q` implies Minzer–Zheng's sum-condition pseudorandomness at `q`, with no loss
in `ε`. -/
theorem isPseudorandomFamily_of_TR {n l q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hql : q ≤ l) (hn : l + q ≤ n)
    (𝓛 : Set (Submodule (ZMod 2) (F2Vec (Fin n))))
    (h : Grassmann.MZ.IsPseudorandomFamilyTR n l q ε 𝓛) :
    Grassmann.MZ.IsPseudorandomFamily n l q ε 𝓛 := by
  intro Q W a b hab hQa hWb _
  apply zoomMeasure_le_of_TR hε hql hn 𝓛 h Q W
  · exact hQa.le.trans (by omega)
  · have hWb' : Module.finrank (ZMod 2) W + b = n := hWb
    have hbq : b ≤ q := (Nat.le_add_left b a).trans hab
    have hWdim : Module.finrank (ZMod 2) W ≤ n :=
      (Nat.le_add_right _ _).trans hWb'.le
    calc
      n - Module.finrank (ZMod 2) W = b :=
        (Nat.sub_eq_iff_eq_add hWdim).2 (by
          rw [Nat.add_comm]
          exact hWb'.symm)
      _ ≤ q := hbq

/-- **The two-sided form of Minzer–Zheng's Lemma A.18.**  If every member of `𝓛` has dimension `ℓ`
and `𝓛` satisfies TR26-179's Definition D.1 at `(q, ε)`, then the column indicator of `𝓛` is
`(q, 2ε)`-restriction-global on the bilinear scheme, which is the hypothesis of
`Grassmann.EKL.lemmaD5_of_isRestrictionGlobal`. -/
theorem isRestrictionGlobal_colIndicator_of_TR {n l q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hql : q ≤ l) (hn : l + q ≤ n)
    (𝓛 : Set (Submodule (ZMod 2) (F2Vec (Fin n))))
    (h𝓛 : ∀ L ∈ 𝓛, Module.finrank (ZMod 2) L = l)
    (h : Grassmann.MZ.IsPseudorandomFamilyTR n l q ε 𝓛) :
    Grassmann.EKL.IsRestrictionGlobal q (2 * ε) (Grassmann.MZ.colIndicator l 𝓛) :=
  Grassmann.MZ.lemmaA18 hql hn 𝓛 h𝓛 (isPseudorandomFamily_of_TR hε hql hn 𝓛 h)

end Hardness.FourToOne

end
