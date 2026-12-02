import UniqueGames.DKKMS.AgreementTest.SmallIntersection
import UniqueGames.DKKMS.ListDecoding.AgreementListMoment
import UniqueGames.DKKMS.ListDecoding.UnionBound
import UniqueGames.DKKMS.Reduction.Alphabet
import Grassmann.Counting.GrCardLower
import UniqueGames.DKKMS.Reduction.EdgeDist

/-!
# DKKMS Section 3.4: the list size bound for global agreement

From Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*,
Section 3.4 (the second lemma there titled "List size bound"):

> **Lemma (List size bound).**  Let `F[·]` assign to every `ℓ`-dimensional subspace `L` of an
> `n`-dimensional space `V` a linear function `F[L]` on `L`.  Suppose `ℓ` is sufficiently large,
> `b = ℓ/10` and `n ≥ 2ℓ`.  Let `β > 2^{-ℓ/2}`, and let `g₁, …, g_m` be the list of *all* global
> linear functions on `V` having `β`-agreement with `F`.  Then `m ≤ β/(β² - 2^{-ℓ})`, and
> `Pr_{L,L' : dim(L ∩ L') = b}[ F[L]|_{L∩L'} = F[L']|_{L∩L'} ∧ F[L] ∉ {gᵢ|_L} ∧ F[L'] ∉ {gᵢ|_{L'}} ]`
> is at most `10·β^{1/3}`.

The lemma has two independent halves and this file states them separately.

* The *list size* `m ≤ β/(β² - 2^{-ℓ})` is quoted by DKKMS from Khot–Minzer–Safra (KMS),
  Theorem 2.6, but the argument is self-contained and it is proved here (`agreementListCard_le`):
  a second moment on `S(L) = #{g on the list : F[L] = g|_L}`.  Two distinct global linear
  functions restrict alike only where their difference vanishes, in at most a `2^{-ℓ}` fraction of
  the `ℓ`-spaces (`avg_indicator_mul_le`, module `UniqueGames.DKKMS.ListDecoding.VanishingCount`),
  so the off-diagonal terms are small; Cauchy–Schwarz (`avg_listSumOn_sq_le`, module
  `UniqueGames.DKKMS.ListDecoding.AgreementListMoment`) and `le_div_of_sq_le` do the rest.
* The *`10 β^{1/3}` bound* is proved in DKKMS itself, by randomizing `F` off the list and
  applying the small-intersection agreement lemma `agreement_smallIntersection` (the first lemma
  of DKKMS Section 3) to the randomized table.  That argument is carried out here
  (`offListAgreement_le`).

Together they are one of the two inputs to the list size bound for maximal pairs
(`card_mList_le`), the other being the sunflower corollary (`sunflower_codim`).

## Proof components

`agreementListCard_le` proves the list-size estimate by a second-moment argument.
`exists_offListRandomization_of_dense` proves the probabilistic-method step in the dense case;
`exists_offListRandomization` combines it with the sparse case to obtain a single randomized
table defeating all global linear functions on the randomized part.

`offListAgreement_le` combines these with `UniqueGames.DKKMS.agreement_smallIntersection`, which
DKKMS derive from KMS Theorem D.1.  The ambient-dimension condition used here is `n ≥ 2ℓ`.

## Why the hypothesis is stated as `2^{-ℓ} < β²`

The paper writes `β > 2^{-ℓ/2}`.  For `β > 0` that is equivalent to `2^{-ℓ} < β²`, which is the
form the conclusion's denominator needs and which avoids real exponents.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-! ## The `β`-agreement list -/

/-- The size of the `β`-agreement list: the number of global linear functions `g` with
`F[L] = g|_L` for at least a `β` fraction of the `ℓ`-spaces `L`.

Stated with `Nat.card` rather than `Finset.card` so that no `Fintype` instance on the dual has to
be chosen; the instance `Grassmann.instFiniteDual` makes it finite. -/
def agreementListCard (F : Assignment ell V) (β : ℝ) : ℕ :=
  Nat.card {g : V →ₗ[F2] F2 // β ≤ globalAgreement F g}

/-- `F` is *off the list* at `L` when `F[L]` is not the restriction of any `β`-agreeing global
linear function. -/
def OffList (F : Assignment ell V) (β : ℝ) (L : GrVertex ell V) : Prop :=
  ∀ g : V →ₗ[F2] F2, β ≤ globalAgreement F g → F L ≠ globalRes g (L : Submodule F2 V)

open Grassmann Boolean
open Classical in
/-- The probability of the off-list event of the list size lemma: sample `L, L'` of dimension `ℓ`
meeting in dimension `b`, and ask that the two tables agree on the intersection *while both are
off the list*.

The sampling is the one of `agrT`: a uniform `b`-space `L''`, then two independent `ℓ`-spaces
containing it. -/
def offListAgreement (F : Assignment ell V) (β : ℝ) (b : ℕ) : ℝ :=
  Probability.avg fun Lp : GrVertex b V =>
    Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₁ =>
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₂ =>
        if OffList F β L₁ ∧ OffList F β L₂ then agreeOn F (Lp : Submodule F2 V) L₁ L₂ else 0

omit [Module.Finite F2 V] in
/-- The off-list event is a sub-event of plain agreement, so its probability is at most
`agr_b(F)`. -/
theorem offListAgreement_le_agrT (F : Assignment ell V) (β : ℝ) (b : ℕ) :
    offListAgreement F β b ≤ agrT F b := by
  classical
  unfold offListAgreement agrT Probability.avg
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun Lp _ => ?_) (Nat.cast_nonneg _)
  refine ThreeLin.avgOn_le_avgOn _ fun L₁ _ => ?_
  refine ThreeLin.avgOn_le_avgOn _ fun L₂ _ => ?_
  split
  · exact le_rfl
  · exact agreeOn_nonneg _ _ _ _

/-! ## Transferring the off-list event to a modified table

The paper's `F*` is `F` on `𝓛*` (the off-list spaces) and random elsewhere.  The first half of
its role is deterministic: because the off-list event only looks at `F` on `𝓛*`, *any* table
agreeing with `F` there passes the intersection test at least as often. -/

omit [Finite V] [Module.Finite F2 V] in
/-- The agreement indicator only sees the two table values it compares. -/
theorem agreeOn_congr {F F' : Assignment ell V} {Lp : Submodule F2 V}
    {L₁ L₂ : GrVertex ell V} (h₁ : F' L₁ = F L₁) (h₂ : F' L₂ = F L₂) :
    agreeOn F' Lp L₁ L₂ = agreeOn F Lp L₁ L₂ := by
  classical
  simp only [agreeOn, h₁, h₂]

omit [Module.Finite F2 V] in
/-- **The deterministic half of the `F*` construction.**  If `F'` agrees with `F` on every
off-list space then the off-list event for `F` is a sub-event of plain agreement for `F'`, so
`agr_b(F')` dominates its probability. -/
theorem offListAgreement_le_agrT_of_offList_eq (F F' : Assignment ell V) (β : ℝ) (b : ℕ)
    (h : ∀ L : GrVertex ell V, OffList F β L → F' L = F L) :
    offListAgreement F β b ≤ agrT F' b := by
  classical
  unfold offListAgreement agrT Probability.avg
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun Lp _ => ?_) (Nat.cast_nonneg _)
  refine ThreeLin.avgOn_le_avgOn _ fun L₁ _ => ?_
  refine ThreeLin.avgOn_le_avgOn _ fun L₂ _ => ?_
  split
  · rename_i hoff
    exact le_of_eq (agreeOn_congr (h L₁ hoff.1) (h L₂ hoff.2)).symm
  · exact agreeOn_nonneg _ _ _ _

/-! ## Splitting a global agreement across `𝓛*`

The agreement of a table with a global linear function splits into the part supported on the
off-list spaces `𝓛*` and the part supported on their complement.  For the modified table `F*`
the first part is *small for a structural reason* (`starAgreement_lt`) and the second is small
*for a probabilistic reason* (`exists_offListRandomization`). -/

open Boolean Grassmann
open Classical in
/-- The part of `Pr_L[F'[L] = g|_L]` carried by the off-list spaces `𝓛*` of `F`. -/
def starAgreement (F : Assignment ell V) (β : ℝ) (F' : Assignment ell V)
    (g : V →ₗ[F2] F2) : ℝ :=
  Probability.avg fun L : GrVertex ell V =>
    if OffList F β L ∧ F' L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0

open Boolean Grassmann
open Classical in
/-- The part of `Pr_L[F'[L] = g|_L]` carried by the complement of `𝓛*`, i.e. by the spaces where
`F*` is redefined at random. -/
def nonStarAgreement (F : Assignment ell V) (β : ℝ) (F' : Assignment ell V)
    (g : V →ₗ[F2] F2) : ℝ :=
  Probability.avg fun L : GrVertex ell V =>
    if ¬ OffList F β L ∧ F' L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0

omit [Module.Finite F2 V] in
/-- The two parts add up to the global agreement. -/
theorem globalAgreement_eq_star_add_nonStar (F : Assignment ell V) (β : ℝ)
    (F' : Assignment ell V) (g : V →ₗ[F2] F2) :
    globalAgreement F' g = starAgreement F β F' g + nonStarAgreement F β F' g := by
  classical
  unfold globalAgreement starAgreement nonStarAgreement
  rw [← Probability.avg_add]
  refine Probability.avg_eq_of_const fun L => ?_
  by_cases hL : OffList F β L <;>
    by_cases he : F' L = globalRes g (L : Submodule F2 V) <;> simp [hL, he]

omit [Module.Finite F2 V] in
/-- The `𝓛*`-part of the agreement of the modified table is a part of the agreement of the
original table, because the two coincide on `𝓛*`. -/
theorem starAgreement_le_globalAgreement (F : Assignment ell V) (β : ℝ)
    (F' : Assignment ell V) (g : V →ₗ[F2] F2)
    (h : ∀ L : GrVertex ell V, OffList F β L → F' L = F L) :
    starAgreement F β F' g ≤ globalAgreement F g := by
  classical
  unfold starAgreement globalAgreement
  refine Probability.avg_le_avg fun L => ?_
  by_cases hL : OffList F β L
  · by_cases he : F' L = globalRes g (L : Submodule F2 V)
    · rw [ite_eq_left ⟨hL, he⟩, ite_eq_left ((h L hL).symm.trans he)]
    · rw [ite_eq_right (by tauto)]
      positivity
  · rw [ite_eq_right (by tauto)]
    positivity

omit [Module.Finite F2 V] in
/-- **The structural half.**  If `g` is *on* the list then its `𝓛*`-agreement vanishes outright:
being off the list at `L` says precisely that `F[L]` is not `g|_L` for any list member. -/
theorem starAgreement_eq_zero (F : Assignment ell V) {β : ℝ} (F' : Assignment ell V)
    {g : V →ₗ[F2] F2} (h : ∀ L : GrVertex ell V, OffList F β L → F' L = F L)
    (hg : β ≤ globalAgreement F g) :
    starAgreement F β F' g = 0 := by
  classical
  unfold starAgreement
  have hzero : ∀ L : GrVertex ell V,
      (if OffList F β L ∧ F' L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
        = (fun _ : GrVertex ell V => (0 : ℝ)) L := by
    intro L
    refine ite_eq_right ?_
    rintro ⟨hL, he⟩
    exact hL g hg ((h L hL).symm.trans he)
  rw [Probability.avg_eq_of_const hzero]
  simp [Probability.avg]

omit [Module.Finite F2 V] in
/-- **The structural bound, both cases at once.**  Whatever `g` is, the `𝓛*`-part of the modified
table's agreement with it is less than `β`: if `g` is on the list that part is `0`, and if `g` is
off the list then already `F` agrees with `g` on less than a `β` fraction of *all* `ℓ`-spaces. -/
theorem starAgreement_lt (F : Assignment ell V) {β : ℝ} (hβ : 0 < β) (F' : Assignment ell V)
    (g : V →ₗ[F2] F2) (h : ∀ L : GrVertex ell V, OffList F β L → F' L = F L) :
    starAgreement F β F' g < β := by
  by_cases hg : β ≤ globalAgreement F g
  · rw [starAgreement_eq_zero F F' h hg]
    exact hβ
  · exact lt_of_le_of_lt (starAgreement_le_globalAgreement F β F' g h) (not_le.1 hg)

/-! ## Splitting off the case where randomization is not needed

`nonStarAgreement` is normalised by *all* `ℓ`-spaces, so it can never exceed the density of the
on-list ones.  When that density is already below `ε` there is nothing to do (`F` itself works),
and the probabilistic argument is needed only in the complementary case, where the on-list set is
large.  This gives the counting bound enough room to beat a union bound over the `2^n` global
functions (`UniqueGames.DKKMS.natCard_dual`, `Grassmann.pow_le_grCard`).
-/

open Grassmann Boolean
open Classical in
/-- **The on-list spaces, as a single `Finset`.**  Everything below refers to this set and never
re-filters on `¬ OffList`: `OffList` is a `∀` over linear maps, so only `Classical` decides it, and
a second `Finset.filter` on the same predicate would carry a freshly synthesized instance that is
not definitionally equal to this one.  Membership in a `Finset` is canonically decidable, so
predicates written as `L ∈ onListSet F β` compose without this problem. -/
def onListSet (F : Assignment ell V) (β : ℝ) : Finset (GrVertex ell V) :=
  Finset.univ.filter fun L => ¬ OffList F β L

omit [Module.Finite F2 V] in
@[simp] theorem mem_onListSet {F : Assignment ell V} {β : ℝ} {L : GrVertex ell V} :
    L ∈ onListSet F β ↔ ¬ OffList F β L := by
  classical
  rw [onListSet, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The density of the on-list spaces. -/
def onListDensity (F : Assignment ell V) (β : ℝ) : ℝ :=
  ((onListSet F β).card : ℝ) / (Fintype.card (GrVertex ell V) : ℝ)

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- The non-`𝓛*` part of any agreement is at most the on-list density. -/
theorem nonStarAgreement_le_onListDensity (F : Assignment ell V) (β : ℝ)
    (F' : Assignment ell V) (g : V →ₗ[F2] F2) :
    nonStarAgreement F β F' g ≤ onListDensity F β := by
  classical
  rw [nonStarAgreement, Probability.avg, onListDensity]
  refine div_le_div_of_nonneg_right ?_ ?_
  · have hcard : ((onListSet F β).card : ℝ)
        = ∑ L : GrVertex ell V, if L ∈ onListSet F β then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      congr 2
      ext L
      simp
    rw [hcard]
    refine Finset.sum_le_sum fun L _ => ?_
    by_cases h : ¬ OffList F β L ∧ F' L = globalRes g (L : Submodule F2 V)
    · rw [ite_eq_left h, ite_eq_left (mem_onListSet.2 h.1)]
    · rw [ite_eq_right h]
      split <;> norm_num
  · positivity

/-- **The dense case of the probabilistic-method step.**  For every `β` and `ε > 0` there is `ℓ₁`
such that for `ℓ ≥ ℓ₁` and `2ℓ ≤ n`, if the on-list density of `F` exceeds `ε`, some table `F'`
agrees with `F` on the off-list spaces and has `nonStarAgreement F β F' g ≤ ε` for every global
`g`.  The proof counts: the tables that agree too often with *some* global function are fewer than
all tables. -/
theorem exists_offListRandomization_of_dense (β ε : ℝ) (hε : 0 < ε) :
    ∃ ℓ₁ : ℕ, ∀ ell ≥ ℓ₁,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
        2 * ell ≤ Module.finrank F2 V →
          ∀ F : Assignment ell V, ε < onListDensity F β →
            ∃ F' : Assignment ell V,
              (∀ L : GrVertex ell V, OffList F β L → F' L = F L) ∧
              ∀ g : V →ₗ[F2] F2, nonStarAgreement F β F' g ≤ ε := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  refine ⟨max 2 m, ?_⟩
  intro ell hell V _ _ _ _ hdim F hdense
  have hell2 : 2 ≤ ell := le_trans (le_max_left _ _) hell
  have hellε : 2 ≤ (ell : ℝ) * ε := by
    have hmle : (m : ℝ) ≤ (ell : ℝ) := by
      have : m ≤ ell := le_trans (le_max_right _ _) hell
      exact_mod_cast this
    have hlt : 2 / ε < (ell : ℝ) := lt_of_lt_of_le hm hmle
    rw [div_lt_iff₀ hε] at hlt
    nlinarith
  have hNpos : 0 < Fintype.card (GrVertex ell V) :=
    Fintype.card_pos_iff.2 (grVertex_nonempty (V := V) (ell := ell) (by omega))
  have hNbig : Module.finrank F2 V < Fintype.card (GrVertex ell V) := by
    have h1 : 2 ^ (ell * (Module.finrank F2 V - ell)) ≤ grCard (Module.finrank F2 V) ell :=
      pow_le_grCard ell _ (by omega)
    have h2 : Module.finrank F2 V ≤ ell * (Module.finrank F2 V - ell) := by
      have : 2 * (Module.finrank F2 V - ell) ≤ ell * (Module.finrank F2 V - ell) :=
        Nat.mul_le_mul_right _ hell2
      omega
    have h3 : Module.finrank F2 V < 2 ^ Module.finrank F2 V := Nat.lt_two_pow_self
    have h4 : (2 : ℕ) ^ Module.finrank F2 V ≤ 2 ^ (ell * (Module.finrank F2 V - ell)) :=
      Nat.pow_le_pow_right (by omega) h2
    have h5 : Fintype.card (GrVertex ell V) = grCard (Module.finrank F2 V) ell := by
      rw [← Nat.card_eq_fintype_card]
      exact card_grVertex_eq_grCard rfl
    omega
  have hNR : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by exact_mod_cast hNpos
  have hdens : ε * (Fintype.card (GrVertex ell V) : ℝ) < ((onListSet F β).card : ℝ) := by
    rw [onListDensity, lt_div_iff₀ hNR] at hdense
    linarith
  have hMpos : 0 < (onListSet F β).card := by
    have hpos : (0 : ℝ) < ((onListSet F β).card : ℝ) := lt_of_le_of_lt (by positivity) hdens
    exact_mod_cast hpos
  set k := ⌊ε * (Fintype.card (GrVertex ell V) : ℝ)⌋₊ + 1 with hk
  have hkM : k ≤ (onListSet F β).card := by
    have hlt : ⌊ε * (Fintype.card (GrVertex ell V) : ℝ)⌋₊ < (onListSet F β).card := by
      refine (Nat.floor_lt' (by omega)).2 ?_
      exact_mod_cast hdens
    omega
  have hkgt : ε * (Fintype.card (GrVertex ell V) : ℝ) < (k : ℝ) := by
    rw [hk]
    push_cast
    exact Nat.lt_floor_add_one _
  have hMN : (onListSet F β).card ≤ Fintype.card (GrVertex ell V) := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have harith : Module.finrank F2 V + (onListSet F β).card < ell * k := by
    have hMNR : ((onListSet F β).card : ℝ) ≤ (Fintype.card (GrVertex ell V) : ℝ) := by
      exact_mod_cast hMN
    have hnR : (Module.finrank F2 V : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
      exact_mod_cast hNbig
    have hstep : 2 * (Fintype.card (GrVertex ell V) : ℝ) ≤ (ell : ℝ) * (k : ℝ) := by
      nlinarith
    have : (Module.finrank F2 V : ℝ) + ((onListSet F β).card : ℝ) < (ell : ℝ) * (k : ℝ) := by
      linarith
    exact_mod_cast this
  -- the counting bound
  have : Fintype (V →ₗ[F2] F2) := Fintype.ofFinite _
  have hcardT : Fintype.card (V →ₗ[F2] F2) = 2 ^ Module.finrank F2 V := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_dual
  have hcardA : Fintype.card (Fin (2 ^ ell)) = 2 ^ ell := Fintype.card_fin _
  have hcardS : Fintype.card ↥(onListSet F β) = (onListSet F β).card := Fintype.card_coe _
  obtain ⟨f, hf⟩ := exists_forall_agree_lt (S := ↥(onListSet F β)) (A := Fin (2 ^ ell))
    (T := V →ₗ[F2] F2)
    (fun g L => localFunEquivFin L.1.2 (globalRes g (L.1 : Submodule F2 V))) k
    (by
      rw [hcardT, hcardA, hcardS]
      exact union_bound_arith hkM harith)
  -- read the table back
  set F' : Assignment ell V := fun L =>
    if h : L ∈ onListSet F β then (localFunEquivFin L.2).symm (f ⟨L, h⟩) else F L with hF'
  refine ⟨F', ?_, ?_⟩
  · intro L hL
    rw [hF']
    show (if h : L ∈ onListSet F β then (localFunEquivFin L.2).symm (f ⟨L, h⟩) else F L) = F L
    rw [dite_eq_right (fun hc => (mem_onListSet.1 hc) hL)]
  · intro g
    -- the two counts agree, term by term
    have hcardeq : (Finset.univ.filter fun L : GrVertex ell V =>
          ¬ OffList F β L ∧ F' L = globalRes g (L : Submodule F2 V)).card
        = (Finset.univ.filter fun x : ↥(onListSet F β) =>
          f x = localFunEquivFin x.1.2 (globalRes g (x.1 : Submodule F2 V))).card := by
      refine Finset.card_bij
        (fun L hL => (⟨L, mem_onListSet.2 (Finset.mem_filter.1 hL).2.1⟩ : ↥(onListSet F β)))
        ?_ ?_ ?_
      · intro L hL
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hmem : L ∈ onListSet F β := mem_onListSet.2 (Finset.mem_filter.1 hL).2.1
        have heq : F' L = globalRes g (L : Submodule F2 V) := (Finset.mem_filter.1 hL).2.2
        have hval : (localFunEquivFin L.2).symm (f ⟨L, hmem⟩)
            = globalRes g (L : Submodule F2 V) := by
          refine Eq.trans ?_ heq
          rw [hF']
          show (localFunEquivFin L.2).symm (f ⟨L, hmem⟩)
            = (if h : L ∈ onListSet F β then (localFunEquivFin L.2).symm (f ⟨L, h⟩) else F L)
          rw [dite_eq_left hmem]
        exact (Equiv.symm_apply_eq _).1 hval
      · intro L hL L' hL' hEq
        exact congrArg Subtype.val hEq
      · intro x hx
        obtain ⟨-, hfx⟩ := Finset.mem_filter.1 hx
        refine ⟨x.1, ?_, ?_⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_onListSet.1 x.2, ?_⟩
          rw [hF']
          show (if h : x.1 ∈ onListSet F β then
              (localFunEquivFin x.1.2).symm (f ⟨x.1, h⟩) else F x.1)
            = globalRes g (x.1 : Submodule F2 V)
          rw [dite_eq_left x.2, hfx, Equiv.symm_apply_apply]
        · exact Subtype.ext rfl
    -- and the right-hand count is below `k`
    have hlt := hf g
    rw [← hcardeq] at hlt
    have hbound : ((Finset.univ.filter fun L : GrVertex ell V =>
        ¬ OffList F β L ∧ F' L = globalRes g (L : Submodule F2 V)).card : ℝ)
        ≤ ε * (Fintype.card (GrVertex ell V) : ℝ) := by
      have hle : (Finset.univ.filter fun L : GrVertex ell V =>
          ¬ OffList F β L ∧ F' L = globalRes g (L : Submodule F2 V)).card
          ≤ ⌊ε * (Fintype.card (GrVertex ell V) : ℝ)⌋₊ := by omega
      have := Nat.floor_le (le_of_lt (by positivity : (0:ℝ) < ε *
        (Fintype.card (GrVertex ell V) : ℝ)))
      have hcast : ((Finset.univ.filter fun L : GrVertex ell V =>
          ¬ OffList F β L ∧ F' L = globalRes g (L : Submodule F2 V)).card : ℝ)
          ≤ (⌊ε * (Fintype.card (GrVertex ell V) : ℝ)⌋₊ : ℝ) := by exact_mod_cast hle
      linarith
    rw [nonStarAgreement, Probability.avg]
    rw [show (∑ L : GrVertex ell V, if ¬ OffList F β L ∧ F' L = globalRes g
        (L : Submodule F2 V) then (1:ℝ) else 0)
        = ((Finset.univ.filter fun L : GrVertex ell V =>
          ¬ OffList F β L ∧ F' L = globalRes g (L : Submodule F2 V)).card : ℝ) from by
      rw [Finset.sum_boole]]
    rw [div_le_iff₀ hNR]
    linarith

/-- **The probabilistic-method step.**  The conclusion of `exists_offListRandomization_of_dense`
without the density hypothesis: below density `ε` the original table already works, and above it
the dense case applies. -/
theorem exists_offListRandomization (β ε : ℝ) (hε : 0 < ε) :
    ∃ ℓ₁ : ℕ, ∀ ell ≥ ℓ₁,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
        2 * ell ≤ Module.finrank F2 V →
          ∀ F : Assignment ell V, ∃ F' : Assignment ell V,
            (∀ L : GrVertex ell V, OffList F β L → F' L = F L) ∧
            ∀ g : V →ₗ[F2] F2, nonStarAgreement F β F' g ≤ ε := by
  obtain ⟨ℓ₁, hdense⟩ := exists_offListRandomization_of_dense β ε hε
  refine ⟨ℓ₁, fun ell hell V _ _ _ _ hdim F => ?_⟩
  by_cases hd : ε < onListDensity F β
  · exact hdense ell hell V hdim F hd
  · -- sparse: `F` itself works, since the whole non-`𝓛*` part is already small
    exact ⟨F, fun _ _ => rfl, fun g =>
      le_trans (nonStarAgreement_le_onListDensity F β F g) (not_lt.1 hd)⟩

/-! ## The two halves of the list size lemma -/

/-- **DKKMS list size bound, list size half.**  If `2^{-ℓ} < β²`, the `β`-agreement list has at
most `β/(β² - 2^{-ℓ})` members. -/
theorem agreementListCard_le (F : Assignment ell V) {β : ℝ} (hβ : 0 < β)
    (hβ2 : (2 : ℝ) ^ (-(ell : ℤ)) < β ^ 2) :
    (agreementListCard F β : ℝ) ≤ β / (β ^ 2 - (2 : ℝ) ^ (-(ell : ℤ))) := by
  classical
  have : Fintype (V →ₗ[F2] F2) := Fintype.ofFinite _
  -- the list, as a `Finset`
  set T : Finset (V →ₗ[F2] F2) := Finset.univ.filter fun g => β ≤ globalAgreement F g with hTdef
  have hcard : agreementListCard F β = T.card := by
    rw [agreementListCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- the first moment is at least `mβ`
  have hfirst : (T.card : ℝ) * β ≤ ∑ g ∈ T, globalAgreement F g := by
    calc (T.card : ℝ) * β = ∑ _g ∈ T, β := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ T, globalAgreement F g :=
          Finset.sum_le_sum fun g hg => (Finset.mem_filter.1 hg).2
  -- Cauchy-Schwarz against the second moment
  have hsq : (∑ g ∈ T, globalAgreement F g) ^ 2
      ≤ (∑ g ∈ T, globalAgreement F g) + (T.card : ℝ) ^ 2 * 2 ^ (-(ell : ℤ)) := by
    calc (∑ g ∈ T, globalAgreement F g) ^ 2
        = (Probability.avg (listSumOn F T)) ^ 2 := by rw [avg_listSumOn]
      _ ≤ Probability.avg (fun L => listSumOn F T L ^ 2) := sq_avg_le_avg_sq _
      _ ≤ _ := avg_listSumOn_sq_le F T
  rw [hcard]
  exact le_div_of_sq_le (Nat.cast_nonneg _) hβ (by positivity) hβ2 hfirst hsq

/-- The numerology behind the exponent `1/3`: feeding `δ = 10 β^{1/3}` to
`agreement_smallIntersection` returns the agreement `δ³/300 = 10β/3`, more than the `β` that
contradicts being off the list. -/
theorem cube_cbrt_bound {β : ℝ} (hβ : 0 ≤ β) :
    (10 * β ^ ((1 : ℝ) / 3)) ^ 3 / 300 = 10 * β / 3 := by
  have h : (β ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = β := by
    rw [← Real.rpow_natCast (β ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hβ]
    norm_num
  rw [mul_pow, h]
  ring

/-- **DKKMS list size bound, off-list half.**  There is `ℓ₀` such that for `ℓ ≥ ℓ₀` with
`2^{-ℓ} < β²` and `2ℓ ≤ n`, at intersection dimension `b = ℓ/10` the probability that two
`ℓ`-spaces agree on their intersection while both tables are off the list is at most
`10 β^{1/3}`.

The "for sufficiently large `ℓ`" of the paper must bind `ℓ` *after* `ℓ₀`, so `ell` and the ambient
space are quantified inside; with `ell` fixed first the statement would be vacuous (take
`ℓ₀ = ell + 1`).

This is DKKMS's own proof, by contradiction: replace `F` by `F*`, equal to `F` on the off-list
spaces `𝓛*` and random elsewhere (`exists_offListRandomization`).  If the probability exceeded
`10 β^{1/3}` then `F*` passes the intersection-`ℓ/10` test with that probability
(`offListAgreement_le_agrT_of_offList_eq`), so `agreement_smallIntersection` produces a global `g`
agreeing with `F*` on a `10β/3` fraction.  Splitting that agreement across `𝓛*` bounds it by
`β + β/3 < 10β/3`, a contradiction. -/
theorem offListAgreement_le {β : ℝ} (hβ : 0 < β) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, (2 : ℝ) ^ (-(ell : ℤ)) < β ^ 2 →
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
        2 * ell ≤ Module.finrank F2 V →
          ∀ F : Assignment ell V,
            offListAgreement F β (ell / 10) ≤ 10 * β ^ ((1 : ℝ) / 3) := by
  classical
  set δ : ℝ := 10 * β ^ ((1 : ℝ) / 3) with hδdef
  have hδ : 0 < δ := by
    have h := Real.rpow_pos_of_pos hβ ((1 : ℝ) / 3)
    rw [hδdef]
    linarith
  obtain ⟨ℓ₁, hrand⟩ := exists_offListRandomization β (β / 3) (by linarith)
  obtain ⟨ℓ₂, hlin⟩ := agreement_smallIntersection δ hδ
  refine ⟨max ℓ₁ ℓ₂, ?_⟩
  intro ell hell _ V _ _ _ _ hdim F
  by_contra hcon
  push Not at hcon
  -- The randomized table `F*`.
  obtain ⟨F', hF'eq, hF'small⟩ :=
    hrand ell (le_trans (le_max_left _ _) hell) V hdim F
  -- `F*` passes the intersection test with probability at least `δ`.
  have hagr : δ ≤ agrT F' (ell / 10) :=
    le_trans hcon.le (offListAgreement_le_agrT_of_offList_eq F F' β _ hF'eq)
  -- So some global `g` agrees with it on a `δ³/300 = 10β/3` fraction.
  obtain ⟨g, hg⟩ := hlin ell (le_trans (le_max_right _ _) hell) V hdim F' hagr
  rw [hδdef, cube_cbrt_bound hβ.le] at hg
  -- But that agreement splits into a `< β` piece on `𝓛*` and a `≤ β/3` piece off it.
  have hsplit := globalAgreement_eq_star_add_nonStar F β F' g
  have hstar : starAgreement F β F' g < β := starAgreement_lt F hβ F' g hF'eq
  have hnon : nonStarAgreement F β F' g ≤ β / 3 := hF'small g
  rw [hsplit] at hg
  linarith

end UniqueGames.DKKMS
