import UniqueGames.KhotODonnell.Construction.Size
import UniqueGames.KhotODonnell.Construction.Blowup

/-!
# `koNegProbOp` as an explicit definition

`UniqueGames.KhotODonnell.koNegProbOp` (in `UniqueGames.KhotODonnell.Construction.Graph`) is
`(exists_bundledNegProbOp_weighted_diagFree_approx_size …).choose`: the part
`MultWeightedGame → regularize → KO gadget → diagonal removal` of the Khot–O'Donnell reduction is
a single `Exists.choose`, whose properties are available only through its specification.

This file gives the same construction as a chain of `def`s, each with a `_spec` theorem stating
what the corresponding `exists_…` theorem says, but about the `def`:

| step | `def` | `_spec` |
|---|---|---|
| rounding the edge weights | `multScale`, `multApprox`, `multApproxTotal` | `multApprox_spec` |
| approximate regularization | `outerDeg`, `OuterAux`, `outerAux`, `outerOfAux`, `outerApprox` | `outerApprox_spec` (and `outerOfAux_yes`, `outerOfAux_no`, `outerOfAux_card_V`) |
| the copy count | `dupCount` | `dupCount_spec` |
| the degenerate case | `degenerateOp` | `degenerateOp_spec` |
| the gadget and the diagonal removal | `koKilled`, `koBundled` | `koBundled_diagFree`, `koBundled_card`, `koBundled_cut_ge`, `koBundled_soundness` |
| the composite | `koEta`, `koMultOf`, `koMOf`, `koOuterOf`, `koDegenerateBundled`, `koMainBundled`, `koNegProbOpDef` | `koNegProbOpDef_diagFree`, `koNegProbOpDef_size`, `koNegProbOpDef_yes`, `koNegProbOpDef_no` |

`koNegProbOpDef` has exactly the four conclusions of
`exists_bundledNegProbOp_weighted_diagFree_approx_size`, so it can be used wherever `koNegProbOp`
is.

## Remaining noncomputable ingredients

Unfolding `koNegProbOpDef` exposes the construction to proofs; the definition is still
noncomputable. The classical ingredients that remain are exactly:

1. `koNegProbOpDef` splits on `Gm.sA = 0` and on `Gm.IsUniqueGame`. The first uses
   `instDecidableEqNat` and is computable; the second uses `Classical.propDecidable`, since
   `Gm.IsUniqueGame` quantifies over functions `Fin sA → Fin sB` for every edge and has no
   `Decidable` instance of its own.
2. `outerAux` is `Classical.choice` on `nonempty_outerAux`. It supplies the data fields of
   `OuterAux`: the per-edge label bijection `perm` and the reference identification
   `ref : Fin sA ≃ Fin sB` (both extracted from the existential hypothesis `Gm.IsUniqueGame`),
   and the cyclic slot enumeration `enum` (from `exists_weighted_enum_approx`, whose own witness
   goes through `Finset.equivFin` and `exists_approx_fibers`).
3. `Fintype.equivFin (KOVertex …)` indexes the final vertex set by `Fin n`, as in
   `Blowup.transportGraph`.
4. `KoDefScope.dupOuterDecidableEq`, the instance `DecidableEq (dupOuter G m).V`, is
   `Classical.decEq`, as in the proof of `exists_bundledNegProbOp_weighted_diagFree_approx_size`.
   It is the only data instance on which the value of the construction depends, so it is fixed
   by a high-priority scoped instance rather than left to instance search.

Everything else is an explicit formula: the rounding scale `|s| + 1 + ⌈2|s|/η⌉`, the
multiplicities `⌊w e · N⌋`, their total, the degree `D = M · (⌈1/η⌉ + 1)`, the outer vertex types
`U = Σ e ∈ edges, Fin (mult e)` and `V = Fin nB`, the copy count `max 2 ⌈1/δ⌉`, and the degenerate
operator.

`UniqueGames.KhotODonnell.Computable.Enum` and `UniqueGames.KhotODonnell.Computable.Graph` replace
these ingredients by computable ones.
-/

namespace UniqueGames.KhotODonnell

open scoped BigOperators

noncomputable section

/-! ## Step 1: rounding a real edge distribution to multiplicities

`exists_mult_approx` picks its granularity `N` by `exists_nat_gt`.  The proof needs only
`s.card < N` and `2 · s.card / η ≤ N`, so `N := s.card + 1 + ⌈2 · s.card / η⌉` works and is
explicit. -/

variable {α : Type*}

/-- The granularity at which the edge weights are floored. -/
def multScale (s : Finset α) (eta : ℝ) : ℕ := s.card + 1 + ⌈2 * (s.card : ℝ) / eta⌉₊

/-- The rounded multiplicity of an edge: the explicit flooring at scale `multScale`. -/
def multApprox (s : Finset α) (w : α → ℝ) (eta : ℝ) (e : α) : ℕ :=
  ⌊w e * ((multScale s eta : ℕ) : ℝ)⌋₊

/-- The total rounded mass. -/
def multApproxTotal (s : Finset α) (w : α → ℝ) (eta : ℝ) : ℕ :=
  ∑ e ∈ s, multApprox s w eta e

lemma card_lt_multScale (s : Finset α) (eta : ℝ) : (s.card : ℝ) < (multScale s eta : ℕ) := by
  have h : s.card < multScale s eta := by
    simp only [multScale]; omega
  exact_mod_cast h

lemma multScale_ge (s : Finset α) (eta : ℝ) :
    2 * (s.card : ℝ) / eta ≤ ((multScale s eta : ℕ) : ℝ) := by
  refine le_trans (Nat.le_ceil _) ?_
  have h : ⌈2 * (s.card : ℝ) / eta⌉₊ ≤ multScale s eta := by
    simp only [multScale]; omega
  exact_mod_cast h

/-- The rounded mass is sandwiched by the scale, exactly as in `sum_floor_bounds`. -/
lemma multApproxTotal_bounds (s : Finset α) (w : α → ℝ) (hw : ∀ e ∈ s, 0 ≤ w e)
    (hsum : ∑ e ∈ s, w e = 1) (eta : ℝ) :
    ((multApproxTotal s w eta : ℕ) : ℝ) ≤ ((multScale s eta : ℕ) : ℝ) ∧
      ((multScale s eta : ℕ) : ℝ) - s.card ≤ ((multApproxTotal s w eta : ℕ) : ℝ) := by
  have hcast : ((multApproxTotal s w eta : ℕ) : ℝ)
      = ∑ e ∈ s, ((⌊w e * ((multScale s eta : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
    simp only [multApproxTotal, multApprox]
    push_cast
    rfl
  rw [hcast]
  exact sum_floor_bounds s w hw hsum (multScale s eta)

lemma multApproxTotal_pos (s : Finset α) (w : α → ℝ) (hw : ∀ e ∈ s, 0 ≤ w e)
    (hsum : ∑ e ∈ s, w e = 1) (eta : ℝ) : 0 < multApproxTotal s w eta := by
  obtain ⟨-, hge⟩ := multApproxTotal_bounds s w hw hsum eta
  have hlt := card_lt_multScale s eta
  have : (0 : ℝ) < ((multApproxTotal s w eta : ℕ) : ℝ) := by linarith
  exact_mod_cast this

/-- `exists_mult_approx`, about the explicit flooring.  Same conclusion, no existential. -/
theorem multApprox_spec (s : Finset α) (w : α → ℝ) (hw : ∀ e ∈ s, 0 ≤ w e)
    (hsum : ∑ e ∈ s, w e = 1) {eta : ℝ} (heta : 0 < eta) :
    0 < multApproxTotal s w eta ∧
      (∑ e ∈ s, multApprox s w eta e) = multApproxTotal s w eta ∧
      ∑ e ∈ s, |(multApprox s w eta e : ℝ) / (multApproxTotal s w eta : ℕ) - w e| ≤ eta := by
  obtain ⟨hle, hge⟩ := multApproxTotal_bounds s w hw hsum eta
  have hpos := multApproxTotal_pos s w hw hsum eta
  refine ⟨hpos, rfl, ?_⟩
  have hcast : ((multApproxTotal s w eta : ℕ) : ℝ)
      = ∑ e ∈ s, ((⌊w e * ((multScale s eta : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
    simp only [multApproxTotal, multApprox]
    push_cast
    rfl
  have herr := Blowup.floor_mult_err s w hw hsum (multScale s eta) (card_lt_multScale s eta)
    (multApproxTotal s w eta) hpos hcast hle hge
  refine le_trans (le_of_eq ?_) (le_trans herr ?_)
  · simp only [multApprox]
  · -- `2 · |s| / N ≤ η` because `N ≥ 2 · |s| / η`
    have hNpos : (0 : ℝ) < ((multScale s eta : ℕ) : ℝ) := by
      have := card_lt_multScale s eta
      have : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
      linarith [card_lt_multScale s eta]
    have hkey : 2 * (s.card : ℝ) ≤ ((multScale s eta : ℕ) : ℝ) * eta :=
      (div_le_iff₀ heta).mp (multScale_ge s eta)
    rw [div_le_iff₀ hNpos]
    linarith

/-! ## Step 2: approximate regularization

`exists_outer_of_weightedData_approx` builds its `UniqueGames.LongCodeOuter` explicitly —
`U := Σ e ∈ edges, Fin (mult e)`, `V := Fin nB`, degree `D = M · (⌈1/η⌉ + 1)` — but three pieces
of its data are obtained by `choose`: the per-edge label bijection, the reference identification
`Fin sA ≃ Fin sB`, and the cyclic slot enumeration.  `OuterAux` names those three, `outerOfAux`
assembles the outer game from them explicitly, and `outerAux` supplies them (this is the one
`Classical.choice` left in step 2). -/

section Outer

variable {nA nB sA sB : ℕ} {Ed : Type}

/-- The slot count of the regularized outer game: `M · (⌈1/η⌉ + 1)`. -/
def outerDeg (M : ℕ) (eta : ℝ) : ℕ := M * (⌈1 / eta⌉₊ + 1)

lemma outerDeg_pos {M : ℕ} (hM : 0 < M) (eta : ℝ) : 0 < outerDeg M eta :=
  Nat.mul_pos hM (Nat.succ_pos _)

/-- The enumeration slack `M / D` is at most `η` at `D = outerDeg M η`. -/
lemma outerDeg_slack {M : ℕ} (hM : 0 < M) {eta : ℝ} (heta : 0 < eta) :
    ((M : ℕ) : ℝ) / ((outerDeg M eta : ℕ) : ℝ) ≤ eta := by
  refine weighted_slack_le hM (Nat.succ_pos _) heta (le_trans (Nat.le_ceil _) ?_)
  push_cast
  linarith

/-- The choice-bound data of the approximate regularization.

Everything else about the outer game is an explicit formula; these three fields are what
`exists_outer_of_weightedData_approx` obtains by `choose`. -/
structure OuterAux (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ)
    (acc : Ed → Fin sA → Fin sB → Prop) (D : ℕ) where
  /-- the label bijection carried by each edge -/
  perm : Ed → Fin sA → Fin sB
  /-- it is a bijection -/
  perm_bij : ∀ e, Function.Bijective (perm e)
  /-- on the edge set it computes the constraint -/
  perm_spec : ∀ e, e ∈ edges → ∀ x y, acc e x y ↔ perm e x = y
  /-- a reference identification of the two alphabets -/
  ref : Fin sA ≃ Fin sB
  /-- the cyclic enumeration of each copy's incident edge list by the `D` slots -/
  enum : (Σ e : ↥edges, Fin (mult (e : Ed))) → Fin D → Ed
  /-- the enumeration stays inside the vertex's edge list -/
  enum_mem : ∀ (u : Σ e : ↥edges, Fin (mult (e : Ed))) (k : Fin D),
    enum u k ∈ wnbr edges left (left (u.1 : Ed))
  /-- summing along it reproduces the multiplicity-weighted sum, up to `M` -/
  enum_approx : ∀ (u : Σ e : ↥edges, Fin (mult (e : Ed))) (f : Ed → ℝ), (∀ x, |f x| ≤ 1) →
    |(∑ k, f (enum u k))
        - ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
            * ∑ x ∈ wnbr edges left (left (u.1 : Ed)), (mult x : ℝ) * f x|
      ≤ ((∑ e ∈ edges, mult e : ℕ) : ℝ)

/-- An edge of positive multiplicity exists once the total is positive. -/
lemma exists_pos_mult {edges : Finset Ed} {mult : Ed → ℕ} (hM : 0 < ∑ e ∈ edges, mult e) :
    ∃ e ∈ edges, 0 < mult e := by
  by_contra hcon
  have hzero : (∑ e ∈ edges, mult e) = 0 := Finset.sum_eq_zero fun e he => by
    by_contra hne
    exact hcon ⟨e, he, Nat.pos_of_ne_zero hne⟩
  omega

/-- The copy type is nonempty once some edge has positive multiplicity. -/
lemma nonempty_copyType {edges : Finset Ed} {mult : Ed → ℕ} (hM : 0 < ∑ e ∈ edges, mult e) :
    Nonempty (Σ e : ↥edges, Fin (mult (e : Ed))) := by
  obtain ⟨e₀, he₀, hm₀⟩ := exists_pos_mult hM
  exact ⟨⟨⟨e₀, he₀⟩, ⟨0, hm₀⟩⟩⟩

/-- The auxiliary data exists.  This is the first half of the proof of
`exists_outer_of_weightedData_approx`, stated as a separate lemma. -/
lemma nonempty_outerAux (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ)
    (acc : Ed → Fin sA → Fin sB → Prop)
    (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
      ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1) (D : ℕ) :
    Nonempty (OuterAux edges left mult acc D) := by
  classical
  obtain ⟨e₀, he₀, hm₀⟩ := exists_pos_mult hM
  obtain ⟨f₀, hf₀, hf₀1⟩ := huniq e₀ he₀
  have hb₀ : Function.Bijective f₀ := bijective_of_one_preimage hf₀1
  have hpick : ∀ e : Ed, ∃ f : Fin sA → Fin sB, Function.Bijective f ∧
      (e ∈ edges → ∀ x y, acc e x y ↔ f x = y) := by
    intro e
    by_cases he : e ∈ edges
    · obtain ⟨f, hf, hf1⟩ := huniq e he
      exact ⟨f, bijective_of_one_preimage hf1, fun _ => hf⟩
    · exact ⟨f₀, hb₀, fun h => absurd h he⟩
  choose fe hfebij hfe using hpick
  have henum : ∀ u : Σ e : ↥edges, Fin (mult (e : Ed)),
      ∃ g : Fin D → Ed,
        (∀ k, g k ∈ wnbr edges left (left (u.1 : Ed))) ∧
        ∀ f : Ed → ℝ, (∀ x, |f x| ≤ 1) →
          |(∑ k, f (g k))
              - ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
                  * ∑ x ∈ wnbr edges left (left (u.1 : Ed)), (mult x : ℝ) * f x|
            ≤ ((∑ e ∈ edges, mult e : ℕ) : ℝ) := by
    intro u
    have hmem : (u.1 : Ed) ∈ wnbr edges left (left (u.1 : Ed)) := mem_wnbr.mpr ⟨u.1.2, rfl⟩
    have hdpos : 0 < wdeg edges left mult (left (u.1 : Ed)) := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := mult) (fun _ _ => Nat.zero_le _) hmem)
      exact u.2.pos
    obtain ⟨g, hg1, hg2⟩ :=
      exists_weighted_enum_approx (wnbr edges left (left (u.1 : Ed))) mult hdpos D
    refine ⟨g, hg1, fun f hf => le_trans (hg2 f hf) ?_⟩
    exact_mod_cast wdeg_le edges left mult (left (u.1 : Ed))
  choose enum henum_mem henum_approx using henum
  exact ⟨{ perm := fe, perm_bij := hfebij, perm_spec := hfe,
           ref := Equiv.ofBijective f₀ hb₀, enum := enum, enum_mem := henum_mem,
           enum_approx := henum_approx }⟩

/-- The choice-bound data, as a `def`.  The one `Classical.choice` remaining in step 2. -/
def outerAux (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ)
    (acc : Ed → Fin sA → Fin sB → Prop)
    (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
      ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1) (D : ℕ) :
    OuterAux edges left mult acc D :=
  Classical.choice (nonempty_outerAux edges left mult acc hM huniq D)

/-- The regularized outer game, explicitly: `U` is the copy type, `V` is `Fin nB`, slot `k` of
copy `u` goes to the right endpoint of the `k`-th edge in `u`'s enumerated edge list, read through
that edge's label bijection. -/
def outerOfAux (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB) (mult : Ed → ℕ)
    (acc : Ed → Fin sA → Fin sB → Prop) {D : ℕ} (aux : OuterAux edges left mult acc D) :
    UniqueGames.LongCodeOuter.{0, 0} sA D where
  U := Σ e : ↥edges, Fin (mult (e : Ed))
  V := Fin nB
  uFintype := inferInstance
  vFintype := inferInstance
  edgeVertex u k := right (aux.enum u k)
  edgePerm u k :=
    (Equiv.ofBijective (aux.perm (aux.enum u k)) (aux.perm_bij _)).trans aux.ref.symm

lemma outerOfAux_eq (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB) (mult : Ed → ℕ)
    (acc : Ed → Fin sA → Fin sB → Prop) {D : ℕ} (aux : OuterAux edges left mult acc D) :
    outerOfAux edges left right mult acc aux =
      { U := Σ e : ↥edges, Fin (mult (e : Ed)), V := Fin nB,
        uFintype := inferInstance, vFintype := inferInstance,
        edgeVertex := fun u k => right (aux.enum u k),
        edgePerm := fun u k =>
          (Equiv.ofBijective (aux.perm (aux.enum u k)) (aux.perm_bij _)).trans aux.ref.symm } :=
  rfl

/-- The equation `outerOfAux_eq` at the level of the value, which is a real number and can
therefore be rewritten without a dependent motive. -/
lemma longCodeOuterValue_outerOfAux (edges : Finset Ed) (left : Ed → Fin nA)
    (right : Ed → Fin nB) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop) {D : ℕ}
    (aux : OuterAux edges left mult acc D)
    (labU : (Σ e : ↥edges, Fin (mult (e : Ed))) → Fin sA) (labV : Fin nB → Fin sA) :
    UniqueGames.longCodeOuterValue (outerOfAux edges left right mult acc aux) labU labV
      = UniqueGames.longCodeOuterValue (R := sA) (D := D)
        { U := Σ e : ↥edges, Fin (mult (e : Ed)), V := Fin nB,
          uFintype := inferInstance, vFintype := inferInstance,
          edgeVertex := fun u k => right (aux.enum u k),
          edgePerm := fun u k =>
            (Equiv.ofBijective (aux.perm (aux.enum u k)) (aux.perm_bij _)).trans aux.ref.symm }
        labU labV := rfl

/-- The outer game's right vertex count is `nB`, by construction. -/
lemma outerOfAux_card_V (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB)
    (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop) {D : ℕ}
    (aux : OuterAux edges left mult acc D) :
    Fintype.card (outerOfAux edges left right mult acc aux).V = nB := Fintype.card_fin nB

lemma nonempty_outerOfAux_U (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB)
    (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop) {D : ℕ}
    (aux : OuterAux edges left mult acc D) (hM : 0 < ∑ e ∈ edges, mult e) :
    Nonempty (outerOfAux edges left right mult acc aux).U := nonempty_copyType hM

/-! ### The two value transfers -/

/-- Completeness of the regularized game, about the explicit `outerOfAux`. -/
theorem outerOfAux_yes (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB)
    (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop) [∀ e x y, Decidable (acc e x y)]
    {D : ℕ} (aux : OuterAux edges left mult acc D) (hM : 0 < ∑ e ∈ edges, mult e) (hD : 0 < D)
    {eta : ℝ} (hslack : ((∑ e ∈ edges, mult e : ℕ) : ℝ) / (D : ℝ) ≤ eta) (c : ℝ)
    (hc : ∃ lA lB, c ≤ wvalue edges left right mult acc lA lB) :
    ∃ labU labV, c - eta ≤ UniqueGames.longCodeOuterValue
      (outerOfAux edges left right mult acc aux) labU labV := by
  classical
  obtain ⟨lA, lB, hcv⟩ := hc
  have hMR : (0 : ℝ) < ((∑ e ∈ edges, mult e : ℕ) : ℝ) := by exact_mod_cast hM
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hcollapse : ((D : ℝ) * (∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lA (left e)) lB e))
      / (((∑ e ∈ edges, mult e : ℕ) : ℝ) * (D : ℝ))
      = (∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lA (left e)) lB e)
        / ((∑ e ∈ edges, mult e : ℕ) : ℝ) := by
    field_simp
  refine ⟨fun u => lA (left (u.1 : Ed)), fun b => aux.ref.symm (lB b), ?_⟩
  refine le_of_le_of_eq ?_
    (longCodeOuterValue_outerOfAux edges left right mult acc aux
      (fun u => lA (left (u.1 : Ed))) (fun b => aux.ref.symm (lB b))).symm
  have habs := abs_outerValue_sub_sum_wscoreAt_le edges left right mult acc aux.ref aux.enum
    aux.perm aux.perm_bij aux.perm_spec aux.enum_mem aux.enum_approx hM hD
    (fun u => lA (left (u.1 : Ed))) (fun b => aux.ref.symm (lB b))
  have hlB : (fun b => aux.ref (aux.ref.symm (lB b))) = lB := by
    funext b; exact aux.ref.apply_symm_apply _
  rw [hlB, sum_wslotScore_eq_real edges left right mult acc lA lB, hcollapse] at habs
  have hle := (abs_le.mp habs).1
  have hval : wvalue edges left right mult acc lA lB
      = (∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lA (left e)) lB e)
        / ((∑ e ∈ edges, mult e : ℕ) : ℝ) := rfl
  rw [← hval] at hle
  linarith

/-- Soundness of the regularized game, about the explicit `outerOfAux`. -/
theorem outerOfAux_no (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB)
    (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop) [∀ e x y, Decidable (acc e x y)]
    {D : ℕ} (aux : OuterAux edges left mult acc D) (hM : 0 < ∑ e ∈ edges, mult e) (hD : 0 < D)
    {eta : ℝ} (hslack : ((∑ e ∈ edges, mult e : ℕ) : ℝ) / (D : ℝ) ≤ eta) (c : ℝ)
    (hno : ∀ lA lB, wvalue edges left right mult acc lA lB ≤ c)
    (labU : (outerOfAux edges left right mult acc aux).U → Fin sA)
    (labV : (outerOfAux edges left right mult acc aux).V → Fin sA) :
    UniqueGames.longCodeOuterValue (outerOfAux edges left right mult acc aux) labU labV
      ≤ c + eta := by
  classical
  have hMR : (0 : ℝ) < ((∑ e ∈ edges, mult e : ℕ) : ℝ) := by exact_mod_cast hM
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hUne : Nonempty (Σ e : ↥edges, Fin (mult (e : Ed))) := nonempty_copyType hM
  rw [longCodeOuterValue_outerOfAux edges left right mult acc aux labU labV]
  have habs := abs_outerValue_sub_sum_wscoreAt_le edges left right mult acc aux.ref aux.enum
    aux.perm aux.perm_bij aux.perm_spec aux.enum_mem aux.enum_approx hM hD labU labV
  set lB : Fin nB → Fin sB := fun b => aux.ref (labV b) with hlBdef
  have hmax : ∀ a : Fin nA, ∃ l : Fin sA, ∀ l' : Fin sA,
      wscoreAt edges left mult right acc a l' lB
        ≤ wscoreAt edges left mult right acc a l lB := by
    intro a
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin sA))
      (fun l => wscoreAt edges left mult right acc a l lB)
      ⟨labU (Classical.choice hUne), Finset.mem_univ _⟩
    exact ⟨l, fun l' => hl l' (Finset.mem_univ _)⟩
  choose lstar hlstar using hmax
  have hbound : (∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
        ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
          * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u) lB)
      ≤ ∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
        ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
          * wscoreAt edges left mult right acc (left (u.1 : Ed))
              (lstar (left (u.1 : Ed))) lB :=
    Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (hlstar (left (u.1 : Ed)) (labU u)) (by positivity)
  have hcollapse : ((D : ℝ) * (∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lstar (left e)) lB e))
      / (((∑ e ∈ edges, mult e : ℕ) : ℝ) * (D : ℝ))
      = (∑ e ∈ edges, (mult e : ℝ) * wsatAt right acc (lstar (left e)) lB e)
        / ((∑ e ∈ edges, mult e : ℕ) : ℝ) := by
    field_simp
  have hmain : (∑ u : Σ e : ↥edges, Fin (mult (e : Ed)),
        ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
          * wscoreAt edges left mult right acc (left (u.1 : Ed)) (labU u) lB)
      / (((∑ e ∈ edges, mult e : ℕ) : ℝ) * (D : ℝ)) ≤ c := by
    refine le_trans (div_le_div_of_nonneg_right hbound (by positivity)) ?_
    rw [sum_wslotScore_eq_real edges left right mult acc lstar lB, hcollapse]
    exact hno lstar lB
  have hle := (abs_le.mp habs).2
  linarith

/-! ### The regularization step as one definition -/

/-- The approximately regularized outer game, at the explicit degree
`D = M · (⌈1/η⌉ + 1)`.  This is the witness of `exists_outer_of_weightedData_approx_size`. -/
def outerApprox (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB) (mult : Ed → ℕ)
    (acc : Ed → Fin sA → Fin sB → Prop)
    (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
      ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1) (eta : ℝ) :
    UniqueGames.LongCodeOuter.{0, 0} sA (outerDeg (∑ e ∈ edges, mult e) eta) :=
  outerOfAux edges left right mult acc
    (outerAux edges left mult acc hM huniq (outerDeg (∑ e ∈ edges, mult e) eta))

/-- `exists_outer_of_weightedData_approx_size`, about the explicit `outerApprox`. -/
theorem outerApprox_spec (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB)
    (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop) [∀ e x y, Decidable (acc e x y)]
    (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
      ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1)
    {eta : ℝ} (heta : 0 < eta) :
    Nonempty (outerApprox edges left right mult acc hM huniq eta).U ∧
      NeZero (outerDeg (∑ e ∈ edges, mult e) eta) ∧
      outerDeg (∑ e ∈ edges, mult e) eta
        ≤ (∑ e ∈ edges, mult e) * (⌈1 / eta⌉₊ + 1) ∧
      Fintype.card (outerApprox edges left right mult acc hM huniq eta).V = nB ∧
      (∀ c : ℝ, (∃ lA lB, c ≤ wvalue edges left right mult acc lA lB) →
        ∃ labU labV, c - eta ≤ UniqueGames.longCodeOuterValue
          (outerApprox edges left right mult acc hM huniq eta) labU labV) ∧
      (∀ c : ℝ, (∀ lA lB, wvalue edges left right mult acc lA lB ≤ c) →
        ∀ labU labV, UniqueGames.longCodeOuterValue
          (outerApprox edges left right mult acc hM huniq eta) labU labV ≤ c + eta) := by
  have hD : 0 < outerDeg (∑ e ∈ edges, mult e) eta := outerDeg_pos hM eta
  have hslack : ((∑ e ∈ edges, mult e : ℕ) : ℝ)
      / ((outerDeg (∑ e ∈ edges, mult e) eta : ℕ) : ℝ) ≤ eta := outerDeg_slack hM heta
  refine ⟨nonempty_outerOfAux_U _ _ _ _ _ _ hM, ⟨hD.ne'⟩, le_of_eq rfl,
    outerOfAux_card_V _ _ _ _ _ _, fun c hc => ?_, fun c hno labU labV => ?_⟩
  · exact outerOfAux_yes edges left right mult acc _ hM hD hslack c hc
  · exact outerOfAux_no edges left right mult acc _ hM hD hslack c hno labU labV

end Outer

/-! ## Step 3: the copy count -/

/-- The number of duplicate copies made of each right vertex, `max 2 ⌈1/δ⌉`.  This is the witness
inside `exists_dupCount`. -/
def dupCount (δ : ℝ) : ℕ := max 2 ⌈1 / δ⌉₊

lemma two_le_dupCount (δ : ℝ) : 2 ≤ dupCount δ := Nat.le_max_left _ _

lemma dupCount_pos (δ : ℝ) : 0 < dupCount δ := lt_of_lt_of_le (by norm_num) (two_le_dupCount δ)

instance neZero_dupCount (δ : ℝ) : NeZero (dupCount δ) :=
  ⟨by have := two_le_dupCount δ; omega⟩

/-- `exists_dupCount_size`, about the explicit witness. -/
theorem dupCount_spec {δ : ℝ} (hδ : 0 < δ) :
    0 < dupCount δ ∧ (1 : ℝ) / dupCount δ ≤ δ ∧ (1 : ℝ) / dupCount δ ≤ 1 / 2 ∧
      dupCount δ ≤ 2 + ⌈1 / δ⌉₊ := by
  have h2 : (2 : ℝ) ≤ ((dupCount δ : ℕ) : ℝ) := by exact_mod_cast two_le_dupCount δ
  refine ⟨by have := two_le_dupCount δ; omega, ?_, ?_, by simp only [dupCount]; omega⟩
  · have h1 : (1 : ℝ) / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈1 / δ⌉₊ : ℕ) : ℝ) ≤ ((dupCount δ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_right 2 ⌈1 / δ⌉₊
    rw [div_le_iff₀ (by linarith : (0:ℝ) < ((dupCount δ : ℕ) : ℝ))]
    have h4 : (1 : ℝ) / δ ≤ ((dupCount δ : ℕ) : ℝ) := le_trans h1 h3
    rw [div_le_iff₀ hδ] at h4
    linarith
  · rw [div_le_div_iff₀ (by linarith : (0:ℝ) < ((dupCount δ : ℕ) : ℝ)) (by norm_num : (0:ℝ) < 2)]
    linarith

/-! ## Step 4: the degenerate case -/

lemma diagMass_uniformOp_dupCount_lt_one (δ : ℝ) :
    (uniformOp (dupCount δ)).diagMass < 1 := by
  have h2 : (2 : ℝ) ≤ ((dupCount δ : ℕ) : ℝ) := by exact_mod_cast two_le_dupCount δ
  rw [diagMass_uniformOp, div_lt_one (by linarith)]
  linarith

/-- The instance used in the degenerate cases: the uniform operator on `dupCount δ` vertices with
its diagonal deleted. This is the witness inside `exists_degenerate_diagFree`. -/
def degenerateOp (δ : ℝ) : NegProbOp (Fin (dupCount δ)) :=
  (uniformOp (dupCount δ)).killDiag (diagMass_uniformOp_dupCount_lt_one δ)

lemma degenerateOp_diagFree (δ : ℝ) (a : Fin (dupCount δ)) : (degenerateOp δ).A a a = 0 := by
  simp [degenerateOp]

/-- `exists_degenerate_diagFree_size`, about the explicit witness. -/
theorem degenerateOp_spec {δ : ℝ} (hδ : 0 < δ) :
    (∀ a, (degenerateOp δ).A a a = 0) ∧
      (∀ t, (degenerateOp δ).cutFraction t ≤ 1 / 2 + δ) ∧
      dupCount δ ≤ 2 + ⌈1 / δ⌉₊ := by
  obtain ⟨-, hnδ, -, hnle⟩ := dupCount_spec hδ
  have hdδ : (uniformOp (dupCount δ)).diagMass ≤ δ := by
    rw [diagMass_uniformOp]; exact hnδ
  refine ⟨degenerateOp_diagFree δ, fun t => ?_, hnle⟩
  have habs := (uniformOp (dupCount δ)).abs_cutFraction_sub_killDiag_le
    (diagMass_uniformOp_dupCount_lt_one δ) hdδ t
  have h1 := (abs_le.mp habs).1
  have h2 := cutFraction_uniformOp_le (dupCount δ) t
  have : (degenerateOp δ).cutFraction t
      = ((uniformOp (dupCount δ)).killDiag (diagMass_uniformOp_dupCount_lt_one δ)).cutFraction t :=
    rfl
  rw [this]
  linarith

/-! ## The Khot–O'Donnell operator on the duplicated outer game

The `DecidableEq` on the duplicated outer game's right vertices is the one *data* instance the
construction depends on; the proof of `exists_bundledNegProbOp_weighted_diagFree_approx_size` takes
it classically (`Classical.decEq`), and so does this one.  It is `scoped` so that it cannot silently
change instance resolution anywhere else. -/

namespace KoDefScope

/-- Equality on the duplicated outer game's right vertices, classically, exactly as in the proof of
`exists_bundledNegProbOp_weighted_diagFree_approx_size`. -/
scoped instance (priority := 5000) dupOuterDecidableEq {R D : ℕ}
    (G : UniqueGames.LongCodeOuter R D) (m : ℕ) : DecidableEq (dupOuter G m).V :=
  Classical.decEq _

end KoDefScope

open scoped KoDefScope

section KoBundled

variable {R D : ℕ} (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2)
  (G : UniqueGames.LongCodeOuter R D) {m : ℕ} [Nonempty G.U] [NeZero D] [NeZero m]

/-- With at least two copies the diagonal mass is at most `1/2`, hence below `1`. -/
lemma diagMass_koOperator_dupOuter_lt_one (hm2 : 2 ≤ m) :
    (koOperator eps (dupOuter G m) heps0 heps1).diagMass < 1 := by
  have h := diagMass_koOperator_dupOuter_le (m := m) G eps heps0 heps1
  have hm : (2 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast hm2
  have hhalf : (1 : ℝ) / ((m : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- The Khot–O'Donnell operator on `dupOuter G m`, with its diagonal deleted. -/
def koKilled (hm2 : 2 ≤ m) : NegProbOp (KOVertex (dupOuter G m)) :=
  (koOperator eps (dupOuter G m) heps0 heps1).killDiag
    (diagMass_koOperator_dupOuter_lt_one eps heps0 heps1 G hm2)

/-- The same, bundled with its vertex count and indexed by `Fin n`. -/
def koBundled (hm2 : 2 ≤ m) : BundledNegProbOp :=
  ⟨Fintype.card (KOVertex (dupOuter G m)),
    (koKilled eps heps0 heps1 G hm2).reindex
      (Fintype.equivFin (KOVertex (dupOuter G m))).symm⟩

lemma koBundled_n (hm2 : 2 ≤ m) :
    (koBundled eps heps0 heps1 G hm2).n = Fintype.card (KOVertex (dupOuter G m)) := rfl

/-- The vertex count: right vertices times copies times the long code. -/
lemma koBundled_card (hm2 : 2 ≤ m) :
    (koBundled eps heps0 heps1 G hm2).n = Fintype.card G.V * m * 2 ^ R := by
  show Fintype.card (KOVertex (dupOuter G m)) = Fintype.card G.V * m * 2 ^ R
  have h1 : Fintype.card (KOVertex (dupOuter G m))
      = Fintype.card ((G.V × Fin m) × (Fin R → Bool)) := Fintype.card_congr (Equiv.refl _)
  rw [h1, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

lemma koBundled_diagFree (hm2 : 2 ≤ m) :
    ∀ a, (koBundled eps heps0 heps1 G hm2).op.A a a = 0 := by
  intro a
  show (koKilled eps heps0 heps1 G hm2).A _ _ = 0
  simp [koKilled]

/-- Completeness transfer for `koBundled`: an outer labelling of value at least `19/40` gives a
cut of fraction at least `1/2 + ε/9 − δ`. -/
lemma koBundled_cut_ge {δ : ℝ} (hm2 : 2 ≤ m)
    (hdiagδ : (koOperator eps (dupOuter G m) heps0 heps1).diagMass ≤ δ)
    (labU : (dupOuter G m).U → Fin R) (labV : (dupOuter G m).V → Fin R)
    (hv : (19 : ℝ) / 40 ≤ UniqueGames.longCodeOuterValue (dupOuter G m) labU labV) :
    ∃ t : Fin (koBundled eps heps0 heps1 G hm2).n → Bool,
      1 / 2 + eps / 9 - δ ≤ (koBundled eps heps0 heps1 G hm2).op.cutFraction t := by
  show ∃ t : Fin (Fintype.card (KOVertex (dupOuter G m))) → Bool,
    1 / 2 + eps / 9 - δ
      ≤ ((koKilled eps heps0 heps1 G hm2).reindex
          (Fintype.equivFin (KOVertex (dupOuter G m))).symm).cutFraction t
  refine ⟨fun a => koDictatorCut (dupOuter G m) labV
    ((Fintype.equivFin (KOVertex (dupOuter G m))).symm a), ?_⟩
  rw [NegProbOp.cutFraction_reindex_comp]
  have hPcut : 1 / 2 + eps / 9
      ≤ (koOperator eps (dupOuter G m) heps0 heps1).cutFraction
          (koDictatorCut (dupOuter G m) labV) := by
    refine le_trans ?_ (koCutFraction_dictatorCut_ge eps (dupOuter G m) labU labV heps0 heps1)
    have hsq : (2 : ℝ) / 9
        ≤ (UniqueGames.longCodeOuterValue (dupOuter G m) labU labV) ^ 2 := by nlinarith
    nlinarith [heps0, hsq]
  have habs := (koOperator eps (dupOuter G m) heps0 heps1).abs_cutFraction_sub_killDiag_le
    (diagMass_koOperator_dupOuter_lt_one eps heps0 heps1 G hm2) hdiagδ
    (koDictatorCut (dupOuter G m) labV)
  have h2 := (abs_le.mp habs).2
  show 1 / 2 + eps / 9 - δ
    ≤ (koKilled eps heps0 heps1 G hm2).cutFraction (koDictatorCut (dupOuter G m) labV)
  simp only [koKilled]
  linarith

/-- Soundness transfer for `koBundled`: a cut of fraction above `1/2 + koGoodThreshold ε + δ`
decodes to an outer labelling of value at least `koGamma ε`. -/
lemma koBundled_soundness [NeZero R] {eps : ℝ} {δ : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (heps1 : eps ≤ 1 / 2) (hm2 : 2 ≤ m)
    (hdiagδ : (koOperator eps (dupOuter G m) (le_of_lt heps) heps1).diagMass ≤ δ)
    (t : Fin (Fintype.card (KOVertex (dupOuter G m))) → Bool)
    (hcut : 1 / 2 + koGoodThreshold eps + δ
      ≤ ((koKilled eps (le_of_lt heps) heps1 G hm2).reindex
          (Fintype.equivFin (KOVertex (dupOuter G m))).symm).cutFraction t) :
    ∃ labU labV, koGamma eps
      ≤ UniqueGames.longCodeOuterValue (dupOuter G m) labU labV := by
  have hcut' := hcut
  rw [NegProbOp.cutFraction_reindex] at hcut'
  have habs := (koOperator eps (dupOuter G m) (le_of_lt heps) heps1).abs_cutFraction_sub_killDiag_le
    (diagMass_koOperator_dupOuter_lt_one eps (le_of_lt heps) heps1 G hm2) hdiagδ
    (fun v => t ((Fintype.equivFin (KOVertex (dupOuter G m))).symm.symm v))
  have h1 := (abs_le.mp habs).1
  have hkill : (koKilled eps (le_of_lt heps) heps1 G hm2).cutFraction
      (fun v => t ((Fintype.equivFin (KOVertex (dupOuter G m))).symm.symm v))
      = ((koOperator eps (dupOuter G m) (le_of_lt heps) heps1).killDiag
          (diagMass_koOperator_dupOuter_lt_one eps (le_of_lt heps) heps1 G hm2)).cutFraction
        (fun v => t ((Fintype.equivFin (KOVertex (dupOuter G m))).symm.symm v)) := rfl
  rw [hkill] at hcut'
  have hPcut : 1 / 2 + koGoodThreshold eps
      ≤ (koOperator eps (dupOuter G m) (le_of_lt heps) heps1).cutFraction
        (fun v => t ((Fintype.equivFin (KOVertex (dupOuter G m))).symm.symm v)) := by
    linarith
  exact koReduction_soundness (dupOuter G m) heps heps' heps1 _ hPcut

end KoBundled

/-! ## The composite -/

section Composite

/-- The halved rounding budget: one `η` pays for the rounding of the edge distribution, one for
the cyclic enumeration. -/
def koEta (eps : ℝ) : ℝ := min (koGamma eps / 8) (1 / 80)

lemma koEta_pos {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100) : 0 < koEta eps :=
  lt_min (by linarith [koGamma_pos heps heps']) (by norm_num)

lemma koEta_le_gamma (eps : ℝ) : koEta eps ≤ koGamma eps / 8 := min_le_left _ _

lemma koEta_le_80 (eps : ℝ) : koEta eps ≤ 1 / 80 := min_le_right _ _

variable (Gm : DKKMS.WeightedBundledGame) (eps : ℝ)

/-- The rounded edge multiplicities of the source game. -/
def koMultOf : Fin Gm.nE → ℕ := multApprox Gm.game.edges Gm.game.weight (koEta eps)

/-- The total rounded multiplicity of the source game. -/
def koMOf : ℕ := multApproxTotal Gm.game.edges Gm.game.weight (koEta eps)

lemma koMultOf_sum_pos : 0 < ∑ e ∈ Gm.game.edges, koMultOf Gm eps e :=
  multApproxTotal_pos Gm.game.edges Gm.game.weight Gm.game.weight_nonneg Gm.game.weight_total _

lemma koMultOf_tv {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100) :
    ∑ e ∈ Gm.game.edges,
        |(koMultOf Gm eps e : ℝ) / ((koMOf Gm eps : ℕ) : ℝ) - Gm.game.weight e| ≤ koEta eps :=
  (multApprox_spec Gm.game.edges Gm.game.weight Gm.game.weight_nonneg Gm.game.weight_total
    (koEta_pos heps heps')).2.2

/-- The unique-games hypothesis in the form used by the regularization. -/
lemma koUniqFilter (huniq : Gm.IsUniqueGame) :
    ∀ e ∈ Gm.game.edges, ∃ f : Fin Gm.sA → Fin Gm.sB,
      (∀ x y, Gm.game.accepts e x y ↔ f x = y) ∧
      ∀ y : Fin Gm.sB, (Finset.univ.filter fun x => f x = y).card = 1 := by
  intro e he
  obtain ⟨f, hf, hf1⟩ := huniq e he
  refine ⟨f, hf, fun y => ?_⟩
  have h1 := hf1 y
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1

/-- The regularized outer game of the source instance, at degree
`outerDeg M η = M · (⌈1/η⌉ + 1)`. -/
def koOuterOf (huniq : Gm.IsUniqueGame) :
    UniqueGames.LongCodeOuter.{0, 0} Gm.sA
      (outerDeg (∑ e ∈ Gm.game.edges, koMultOf Gm eps e) (koEta eps)) :=
  outerApprox Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
    (fun e => Gm.game.accepts e) (koMultOf_sum_pos Gm eps) (koUniqFilter Gm huniq) (koEta eps)

instance nonempty_koOuterOf_U (huniq : Gm.IsUniqueGame) : Nonempty (koOuterOf Gm eps huniq).U :=
  nonempty_copyType (koMultOf_sum_pos Gm eps)

instance neZero_koOuterDeg :
    NeZero (outerDeg (∑ e ∈ Gm.game.edges, koMultOf Gm eps e) (koEta eps)) :=
  ⟨(outerDeg_pos (koMultOf_sum_pos Gm eps) _).ne'⟩

lemma koMOf_pos : 0 < koMOf Gm eps :=
  multApproxTotal_pos Gm.game.edges Gm.game.weight Gm.game.weight_nonneg Gm.game.weight_total _

lemma koOuterOf_card_V (huniq : Gm.IsUniqueGame) :
    Fintype.card (koOuterOf Gm eps huniq).V = Gm.nB := Fintype.card_fin _

/-- Completeness of the regularized outer game, about `koOuterOf`. -/
lemma koOuterOf_yes {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (huniq : Gm.IsUniqueGame) (c : ℝ)
    (hc : ∃ lA lB, c ≤ wvalue Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
      (fun e => Gm.game.accepts e) lA lB) :
    ∃ labU labV, c - koEta eps
      ≤ UniqueGames.longCodeOuterValue (koOuterOf Gm eps huniq) labU labV :=
  (outerApprox_spec Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
    (fun e => Gm.game.accepts e) (koMultOf_sum_pos Gm eps) (koUniqFilter Gm huniq)
    (koEta_pos heps heps')).2.2.2.2.1 c hc

/-- Soundness of the regularized outer game, about `koOuterOf`. -/
lemma koOuterOf_no {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (huniq : Gm.IsUniqueGame) (c : ℝ)
    (hno : ∀ lA lB, wvalue Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
      (fun e => Gm.game.accepts e) lA lB ≤ c) (labU labV) :
    UniqueGames.longCodeOuterValue (koOuterOf Gm eps huniq) labU labV ≤ c + koEta eps :=
  (outerApprox_spec Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
    (fun e => Gm.game.accepts e) (koMultOf_sum_pos Gm eps) (koUniqFilter Gm huniq)
    (koEta_pos heps heps')).2.2.2.2.2 c hno labU labV

/-- The bundled instance of the degenerate case. -/
def koDegenerateBundled (δ : ℝ) : BundledNegProbOp := ⟨dupCount δ, degenerateOp δ⟩

/-- The main case: the Khot–O'Donnell gadget on the duplicated regularized outer game, with the
diagonal deleted. -/
def koMainBundled (δ : ℝ) {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (huniq : Gm.IsUniqueGame) : BundledNegProbOp :=
  koBundled eps (le_of_lt heps) (by linarith) (koOuterOf Gm eps huniq) (two_le_dupCount δ)

open scoped Classical in
/-- `koNegProbOp` as an explicit definition: the degenerate instance when `Gm.sA = 0` or `Gm` is
not a unique game, and `koMainBundled` otherwise. It has the same inputs and the same four
conclusions; see `koNegProbOpDef_diagFree`, `koNegProbOpDef_size`, `koNegProbOpDef_yes`,
`koNegProbOpDef_no`. -/
def koNegProbOpDef (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (Gm : DKKMS.WeightedBundledGame) : BundledNegProbOp :=
  if _hsA : Gm.sA = 0 then koDegenerateBundled δ
  else if huniq : Gm.IsUniqueGame then koMainBundled Gm δ heps heps' huniq
  else koDegenerateBundled δ

/-! ### The four conclusions of `exists_bundledNegProbOp_weighted_diagFree_approx_size`

The three case equations are stated about the whole term, so that rewriting with them abstracts
`koNegProbOpDef …` in one step; rewriting the inner `dite` instead would need a dependent motive
(`n` changes with the case). -/

lemma koNegProbOpDef_eq_degenerate_of_sA (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (Gm : DKKMS.WeightedBundledGame) (hsA : Gm.sA = 0) :
    koNegProbOpDef eps δ heps heps' Gm = koDegenerateBundled δ := by
  classical
  simp only [koNegProbOpDef, dite_eq_left hsA]

lemma koNegProbOpDef_eq_degenerate_of_not_uniq (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (Gm : DKKMS.WeightedBundledGame) (hsA : ¬ Gm.sA = 0)
    (huniq : ¬ Gm.IsUniqueGame) :
    koNegProbOpDef eps δ heps heps' Gm = koDegenerateBundled δ := by
  classical
  simp only [koNegProbOpDef, dite_eq_right hsA, dite_eq_right huniq]

lemma koNegProbOpDef_eq_main (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (Gm : DKKMS.WeightedBundledGame) (hsA : ¬ Gm.sA = 0)
    (huniq : Gm.IsUniqueGame) :
    koNegProbOpDef eps δ heps heps' Gm = koMainBundled Gm δ heps heps' huniq := by
  classical
  simp only [koNegProbOpDef, dite_eq_right hsA, dite_eq_left huniq]

/-- The duplicated instance's diagonal mass is below `δ`, because there are `≥ ⌈1/δ⌉` copies. -/
lemma diagMass_koMain_le {eps δ : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2) (hδ : 0 < δ)
    (huniq : Gm.IsUniqueGame) :
    (koOperator eps (dupOuter (koOuterOf Gm eps huniq) (dupCount δ)) heps0 heps1).diagMass ≤ δ := by
  have h := diagMass_koOperator_dupOuter_le (m := dupCount δ) (koOuterOf Gm eps huniq) eps
    heps0 heps1
  have h2 := (dupCount_spec hδ).2.1
  linarith

/-- `koNegProbOpDef` has zero diagonal. -/
theorem koNegProbOpDef_diagFree (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (Gm : DKKMS.WeightedBundledGame) :
    ∀ a, (koNegProbOpDef eps δ heps heps' Gm).op.A a a = 0 := by
  classical
  by_cases hsA : Gm.sA = 0
  · rw [koNegProbOpDef_eq_degenerate_of_sA eps δ heps heps' Gm hsA]
    exact degenerateOp_diagFree δ
  by_cases huniq : Gm.IsUniqueGame
  · rw [koNegProbOpDef_eq_main eps δ heps heps' Gm hsA huniq]
    exact koBundled_diagFree eps (le_of_lt heps) (by linarith) (koOuterOf Gm eps huniq)
      (two_le_dupCount δ)
  · rw [koNegProbOpDef_eq_degenerate_of_not_uniq eps δ heps heps' Gm hsA huniq]
    exact degenerateOp_diagFree δ

/-- The vertex count of `koNegProbOpDef` is at most `(nB + 1) · (2 + ⌈1/δ⌉₊) · 2 ^ sA`. -/
theorem koNegProbOpDef_size (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100) (hδ : 0 < δ)
    (Gm : DKKMS.WeightedBundledGame) :
    (koNegProbOpDef eps δ heps heps' Gm).n
      ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Gm.sA := by
  classical
  have hmle : dupCount δ ≤ 2 + ⌈1 / δ⌉₊ := (dupCount_spec hδ).2.2.2
  have hdeg : dupCount δ ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Gm.sA := by
    have h1 : 2 + ⌈1 / δ⌉₊ ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊)
        ≤ (Gm.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Gm.sA := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  by_cases hsA : Gm.sA = 0
  · rw [koNegProbOpDef_eq_degenerate_of_sA eps δ heps heps' Gm hsA]
    exact hdeg
  by_cases huniq : Gm.IsUniqueGame
  · rw [koNegProbOpDef_eq_main eps δ heps heps' Gm hsA huniq]
    refine le_trans (le_of_eq (koBundled_card eps (le_of_lt heps) (by linarith)
      (koOuterOf Gm eps huniq) (two_le_dupCount δ))) ?_
    rw [koOuterOf_card_V]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hmle)
  · rw [koNegProbOpDef_eq_degenerate_of_not_uniq eps δ heps heps' Gm hsA huniq]
    exact hdeg

/-- Completeness of `koNegProbOpDef`: if `Gm` is a unique game with `Yes (1/2)`, some cut has
fraction at least `1/2 + ε/9 - δ`. -/
theorem koNegProbOpDef_yes (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100) (hδ : 0 < δ)
    (Gm : DKKMS.WeightedBundledGame) (h : Gm.IsUniqueGame ∧ Gm.Yes (1 / 2)) :
    ∃ t : Fin (koNegProbOpDef eps δ heps heps' Gm).n → Bool,
      1 / 2 + eps / 9 - δ ≤ (koNegProbOpDef eps δ heps heps' Gm).op.cutFraction t := by
  classical
  by_cases hsA : Gm.sA = 0
  · exact absurd h.2 (not_yes_of_sA_eq_zero_weighted hsA _)
  rw [koNegProbOpDef_eq_main eps δ heps heps' Gm hsA h.1]
  obtain ⟨x, hx⟩ := h.2
  have heta80 := koEta_le_80 eps
  have hetapos := koEta_pos heps heps'
  -- the rounded value is within `η` of the true one
  have hwv : 1 / 2 - koEta eps
      ≤ wvalue Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
          (fun e => Gm.game.accepts e) x.labelA x.labelB := by
    have habs := abs_wvalue_sub_value_le Gm (koMultOf Gm eps) (koMOf Gm eps) (koMOf_pos Gm eps)
      rfl (koMultOf_tv Gm heps heps') x.labelA x.labelB
    have hxv : (1 : ℝ) / 2 ≤ Gm.game.value ⟨x.labelA, x.labelB⟩ := hx
    have := abs_le.mp habs
    linarith [this.1]
  obtain ⟨labU, labV, hval⟩ := koOuterOf_yes Gm heps heps' h.1 (1 / 2 - koEta eps)
    ⟨x.labelA, x.labelB, hwv⟩
  have hval' : 1 / 2 - koEta eps - koEta eps
      ≤ UniqueGames.longCodeOuterValue (dupOuter (koOuterOf Gm eps h.1) (dupCount δ))
          labU (fun p => labV p.1) := by
    rw [longCodeOuterValue_dupOuter_comp_fst (koOuterOf Gm eps h.1) (dupCount_pos δ) labU labV]
    exact hval
  exact koBundled_cut_ge eps (le_of_lt heps) (by linarith) (koOuterOf Gm eps h.1)
    (two_le_dupCount δ) (diagMass_koMain_le Gm (le_of_lt heps) (by linarith) hδ h.1)
    labU (fun p => labV p.1) (by linarith)

/-- Soundness of `koNegProbOpDef`: if `Gm` is a unique game with `No (koGamma ε / 2)`, every cut
has fraction at most `1/2 + koGoodThreshold ε + δ`. -/
theorem koNegProbOpDef_no (eps δ : ℝ) (heps : 0 < eps) (heps' : eps ≤ 1 / 100) (hδ : 0 < δ)
    (Gm : DKKMS.WeightedBundledGame) (h : Gm.IsUniqueGame ∧ Gm.No (koGamma eps / 2)) :
    ∀ t : Fin (koNegProbOpDef eps δ heps heps' Gm).n → Bool,
      (koNegProbOpDef eps δ heps heps' Gm).op.cutFraction t
        ≤ 1 / 2 + koGoodThreshold eps + δ := by
  classical
  have hgpos := koGamma_pos heps heps'
  have hetapos := koEta_pos heps heps'
  have hetag := koEta_le_gamma eps
  by_cases hsA : Gm.sA = 0
  · rw [koNegProbOpDef_eq_degenerate_of_sA eps δ heps heps' Gm hsA]
    intro t
    show (degenerateOp δ).cutFraction t ≤ 1 / 2 + koGoodThreshold eps + δ
    have := (degenerateOp_spec hδ).2.1 t
    linarith [koGoodThreshold_pos heps heps']
  rw [koNegProbOpDef_eq_main eps δ heps heps' Gm hsA h.1]
  intro t
  by_contra hcon
  have hgt : 1 / 2 + koGoodThreshold eps + δ
      ≤ (koMainBundled Gm δ heps heps' h.1).op.cutFraction t := by linarith [not_le.mp hcon]
  have : NeZero Gm.sA := ⟨hsA⟩
  obtain ⟨labU, labV, hval⟩ := koBundled_soundness (koOuterOf Gm eps h.1) heps heps'
    (by linarith) (two_le_dupCount δ)
    (diagMass_koMain_le Gm (le_of_lt heps) (by linarith) hδ h.1) t hgt
  obtain ⟨labV', hle⟩ := exists_longCodeOuterValue_le_of_dupOuter (koOuterOf Gm eps h.1)
    (dupCount_pos δ) labU labV
  have hbound : ∀ lA lB, wvalue Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
      (fun e => Gm.game.accepts e) lA lB ≤ koGamma eps / 2 + koEta eps := by
    intro lA lB
    have habs2 := abs_wvalue_sub_value_le Gm (koMultOf Gm eps) (koMOf Gm eps) (koMOf_pos Gm eps)
      rfl (koMultOf_tv Gm heps heps') lA lB
    have hv := h.2 ⟨lA, lB⟩
    have := abs_le.mp habs2
    linarith [this.2]
  have hle2 := koOuterOf_no Gm heps heps' h.1 (koGamma eps / 2 + koEta eps) hbound labU labV'
  linarith

end Composite

end

end UniqueGames.KhotODonnell
