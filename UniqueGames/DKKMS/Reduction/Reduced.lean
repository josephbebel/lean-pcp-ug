import UniqueGames.DKKMS.Reduction.Regularity
import UniqueGames.DKKMS.Reduction.Folding
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# DKKMS Section 4.3: reduced vectors and reduced spaces

> A vector `z ∈ L ⊆ X_U` is called **reduced** w.r.t. `𝒞 = 𝒞(U,L)` if in every equation `e ⊆ U`
> with variables `i,j,k` such that `e ⊄ I(𝒞)`, `z_{i,j,k}` has at most one `1` coordinate.
>
> Clearly for every `x ∈ X_U` there is some `y ∈ H_U` such that `r = x - y` is reduced.

The reduced representative is what makes the folding lemma of §4.2 work: every class contains a
vertex `(U, R)` all of whose vectors are reduced, and two reduced spaces in the same class can only
differ inside `H_𝒞`.

This file first proves reduction of a single vector, which is where the `F₂` arithmetic lives.  On
an equation `{i,j,k}` the only correction available is adding `x_e`, which flips all three
coordinates and so sends weight `w` to `3 - w`; since `w ≤ 1` or `3 - w ≤ 1` for every `w ≤ 3`,
one correction per equation always suffices, and legitimacy makes the corrections independent
across equations.  It then shows that a span of fully reduced vectors is reduced away from
its own singled-out set (`reduced_of_mem_span`), which gives the reduced representative
`reducedVertex` of every vertex (`exists_reduced_space`).
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]

namespace ThreeLin

variable {inst : ThreeLin ι E}

/-! ## Weight on a set of coordinates -/

/-- The number of coordinates of `S` on which `x` is `1`. -/
def weightOn (x : Space ι) (S : Finset ι) : ℕ :=
  (S.filter fun i => x i = 1).card

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] in
theorem weightOn_le_card (x : Space ι) (S : Finset ι) : weightOn x S ≤ S.card :=
  Finset.card_filter_le _ _

omit [Fintype ι] [DecidableEq E] in
/-- Flipping every coordinate of `S` complements the weight. -/
theorem weightOn_flip {x y : Space ι} {S : Finset ι} (hy : ∀ i ∈ S, y i = 1) :
    weightOn (x + y) S = S.card - weightOn x S := by
  classical
  have hset : S.filter (fun i => (x + y) i = 1) = S.filter (fun i => ¬ x i = 1) := by
    refine Finset.filter_congr ?_
    intro i hi
    have hyi : y i = 1 := hy i hi
    constructor
    · intro h hx
      rw [Pi.add_apply, hyi, hx] at h
      exact absurd h (by decide)
    · intro hx
      rw [Pi.add_apply, hyi]
      rcases f2_eq_zero_or_one (x i) with h0 | h1
      · rw [h0]; simp
      · exact absurd h1 hx
  rw [weightOn, hset, Finset.filter_not, Finset.card_sdiff,
    Finset.inter_eq_left.2 (Finset.filter_subset _ _), weightOn]

omit [DecidableEq ι] [DecidableEq E] in
/-- If two subspaces of equal dimension have the same join with `H`, and one meets `H` trivially,
then so does the other.  This is the dimension count that lets a class representative be used in
place of any member of the class. -/
theorem inf_eq_bot_of_sup_eq {L R H : Submodule F2 (Space ι)}
    (hsup : L ⊔ H = R ⊔ H) (hrank : Module.finrank F2 R = Module.finrank F2 L)
    (hLH : L ⊓ H = ⊥) : R ⊓ H = ⊥ := by
  have hsupR := Submodule.finrank_sup_add_finrank_inf_eq R H
  have hsupL := Submodule.finrank_sup_add_finrank_inf_eq L H
  have hbot : Module.finrank F2 (⊥ : Submodule F2 (Space ι)) = 0 := by simp
  rw [hLH, hbot] at hsupL
  rw [← hsup, hrank] at hsupR
  exact Submodule.finrank_eq_zero.1 (by omega)

/-! ## Reducedness -/

/-- `z` is reduced away from `I`: on every equation of `U` that is not contained in `I`, it has at
most one nonzero coordinate. -/
def Reduced (inst : ThreeLin ι E) (U : Finset E) (I : Set ι) (z : Space ι) : Prop :=
  ∀ e ∈ U, ¬ ((inst.vars e : Set ι) ⊆ I) → weightOn z (inst.vars e) ≤ 1

/-- `z` is *fully* reduced: at most one nonzero coordinate on every equation of `U`.  This is the
`I = ∅` case, and it is what the single-vector reduction below produces. -/
def FullyReduced (inst : ThreeLin ι E) (U : Finset E) (z : Space ι) : Prop :=
  ∀ e ∈ U, weightOn z (inst.vars e) ≤ 1

omit [Fintype ι] [DecidableEq E] in
theorem FullyReduced.reduced {U : Finset E} {z : Space ι} (h : inst.FullyReduced U z)
    (I : Set ι) : inst.Reduced U I z :=
  fun e he _ => h e he

/-! ## Reducing a single vector -/

open Classical in
/-- The correction `y ∈ H_U` that reduces `x`: add `x_e` on exactly those equations of `U` where
`x` is too heavy. -/
def reduction (inst : ThreeLin ι E) (U : Finset E) (x : Space ι) : Space ι :=
  ∑ e ∈ U.filter fun e => 2 ≤ weightOn x (inst.vars e), inst.eqVec e

omit [Fintype ι] [DecidableEq E] in
theorem reduction_mem (inst : ThreeLin ι E) (U : Finset E) (x : Space ι) :
    inst.reduction U x ∈ inst.eqSpace U := by
  classical
  refine Submodule.sum_mem _ ?_
  intro e he
  exact inst.eqVec_mem_eqSpace (Finset.mem_filter.1 he).1

open Grassmann Boolean
omit [Fintype ι] in
open Classical in
/-- On the variables of an equation of `U`, the correction is the indicator of "that equation was
too heavy" — legitimacy makes the other equations invisible there. -/
theorem reduction_apply {U : Finset E} (hU : inst.Legit U) (x : Space ι) {e₀ : E}
    (he₀ : e₀ ∈ U) {i : ι} (hi : i ∈ inst.vars e₀) :
    inst.reduction U x i = if 2 ≤ weightOn x (inst.vars e₀) then 1 else 0 := by
  classical
  rw [reduction, Finset.sum_apply]
  by_cases hheavy : 2 ≤ weightOn x (inst.vars e₀)
  · -- the heavy equation is the only one visible at `i`
    rw [ite_eq_left hheavy, Finset.sum_eq_single e₀]
    · rw [eqVec_apply, ite_eq_left hi]
    · intro e he hne
      rw [eqVec_apply, ite_eq_right]
      exact Finset.disjoint_left.1
        (hU e₀ he₀ e (Finset.mem_filter.1 he).1 (Ne.symm hne)) hi
    · intro hcon
      exact absurd (Finset.mem_filter.2 ⟨he₀, hheavy⟩) hcon
  · -- no heavy equation touches `i` at all
    rw [ite_eq_right hheavy]
    refine Finset.sum_eq_zero ?_
    intro e he
    rw [eqVec_apply, ite_eq_right]
    intro hmem
    by_cases hee : e = e₀
    · subst hee
      exact hheavy (Finset.mem_filter.1 he).2
    · exact Finset.disjoint_left.1
        (hU e₀ he₀ e (Finset.mem_filter.1 he).1 (Ne.symm hee)) hi hmem

omit [Fintype ι] [DecidableEq E] in
/-- Adding the correction makes the vector fully reduced on the tuple. -/
theorem fullyReduced_add_reduction {U : Finset E} (hU : inst.Legit U) (x : Space ι) :
    inst.FullyReduced U (x + inst.reduction U x) := by
  classical
  intro e he
  by_cases hheavy : 2 ≤ weightOn x (inst.vars e)
  · -- the equation was heavy, so it was flipped; the weight becomes `3 - w ≤ 1`
    have hflip : ∀ i ∈ inst.vars e, inst.reduction U x i = 1 := by
      intro i hi
      rw [reduction_apply hU x he hi, ite_eq_left hheavy]
    rw [weightOn_flip hflip, inst.card_vars e]
    have hle : weightOn x (inst.vars e) ≤ 3 := by
      have := weightOn_le_card x (inst.vars e)
      rw [inst.card_vars e] at this
      exact this
    omega
  · -- the equation was light, so it was untouched
    have hzero : ∀ i ∈ inst.vars e, inst.reduction U x i = 0 := by
      intro i hi
      rw [reduction_apply hU x he hi, ite_eq_right hheavy]
    have hset : (inst.vars e).filter (fun i => (x + inst.reduction U x) i = 1) =
        (inst.vars e).filter (fun i => x i = 1) := by
      refine Finset.filter_congr ?_
      intro i hi
      rw [Pi.add_apply, hzero i hi, add_zero]
    have hsame : weightOn (x + inst.reduction U x) (inst.vars e) = weightOn x (inst.vars e) := by
      rw [weightOn, weightOn, hset]
    rw [hsame]
    omega

omit [Fintype ι] [DecidableEq E] in
/-- **Reduction of a single vector.** Every `x` differs from a fully reduced vector by an element
of `H_U`. -/
theorem exists_fullyReduced {U : Finset E} (hU : inst.Legit U) (x : Space ι) :
    ∃ y ∈ inst.eqSpace U, inst.FullyReduced U (x + y) :=
  ⟨inst.reduction U x, inst.reduction_mem U x, fullyReduced_add_reduction hU x⟩

/-! ## Reduced spaces

The remaining step of the paper's claim is that the span of reduced representatives of a basis is
again reduced, which is not automatic: a sum of two fully reduced vectors can have weight two
on an equation.  The paper's observation is that when that happens the equation is forced into
`I(𝒞)`, so the span is reduced in the weaker sense `Reduced U (I 𝒞)` that the folding argument
uses.
-/

omit [Fintype ι] [DecidableEq E] in
/-- A vector of weight at most one on an equation singles out its unique `1`. -/
theorem singledAt_of_weight_le_one {U : Finset E} {z : Space ι} {e : E} (he : e ∈ U)
    (hz : weightOn z (inst.vars e) ≤ 1) {p : ι} (hp : p ∈ inst.vars e) (hzp : z p = 1) :
    SingledAt inst U z p := by
  classical
  refine ⟨e, he, hp, ?_⟩
  intro q hq hqp heq
  -- `p` and `q` would both carry a `1`, contradicting weight one
  have hzq : z q = 1 := by rw [heq, hzp]
  have := Finset.card_le_one.1 hz q (Finset.mem_filter.2 ⟨hq, hzq⟩) p
    (Finset.mem_filter.2 ⟨hp, hzp⟩)
  exact hqp this

omit [Fintype ι] [DecidableEq E] in
/-- Conversely, a vector whose other coordinates on an equation are all `1` singles out a `0`. -/
theorem singledAt_of_others_one {U : Finset E} {z : Space ι} {e : E} (he : e ∈ U) {p : ι}
    (hp : p ∈ inst.vars e) (hzp : z p = 0)
    (hother : ∀ q ∈ inst.vars e, q ≠ p → z q = 1) :
    SingledAt inst U z p := by
  refine ⟨e, he, hp, ?_⟩
  intro q hq hqp
  rw [hother q hq hqp, hzp]
  decide

omit [Fintype ι] [DecidableEq E] in
/-- On a heavy equation, a zero coordinate forces the other two to be ones. -/
theorem eq_one_of_weight_two_of_eq_zero {e : E} {y : Space ι}
    (hw : 2 ≤ weightOn y (inst.vars e)) {p : ι} (hp : p ∈ inst.vars e) (hzero : y p = 0) :
    ∀ q ∈ inst.vars e, q ≠ p → y q = 1 := by
  classical
  intro q hq hqp
  have hpnot : p ∉ (inst.vars e).filter fun i => y i = 1 := by
    intro hmem
    rw [(Finset.mem_filter.1 hmem).2] at hzero
    exact absurd hzero (by decide)
  have hsub : (inst.vars e).filter (fun i => y i = 1) ⊆ (inst.vars e).erase p := by
    intro i hi
    exact Finset.mem_erase.2 ⟨fun hip => hpnot (hip ▸ hi), (Finset.mem_filter.1 hi).1⟩
  have hcard : ((inst.vars e).erase p).card ≤ ((inst.vars e).filter fun i => y i = 1).card := by
    rw [Finset.card_erase_of_mem hp, inst.card_vars e]
    exact hw
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : q ∈ (inst.vars e).filter fun i => y i = 1 := by
    rw [heq]
    exact Finset.mem_erase.2 ⟨hqp, hq⟩
  exact (Finset.mem_filter.1 hmem).2

omit [Fintype ι] [DecidableEq E] in
/-- **The submodule-free core of the weight-two forcing.**  If two vectors are light on an
equation but their sum is heavy there, then every variable of the equation is singled out by one
of the two summands or by their sum: the zero coordinate by the sum, and each `1` coordinate by
whichever summand carries it. -/
theorem singledAt_or_of_weight_two {U : Finset E} {r r' : Space ι} {e : E}
    (hr : weightOn r (inst.vars e) ≤ 1) (hr' : weightOn r' (inst.vars e) ≤ 1)
    (he : e ∈ U) (hw : 2 ≤ weightOn (r + r') (inst.vars e))
    {p : ι} (hpv : p ∈ inst.vars e) :
    SingledAt inst U r p ∨ SingledAt inst U r' p ∨ SingledAt inst U (r + r') p := by
  classical
  rcases f2_eq_zero_or_one ((r + r') p) with hzero | hone
  · -- the zero coordinate: the other two must carry the whole weight, so they are both `1`
    refine Or.inr (Or.inr (singledAt_of_others_one he hpv hzero ?_))
    intro q hq hqp
    have hpnot : p ∉ (inst.vars e).filter fun i => (r + r') i = 1 := by
      intro hmem
      rw [(Finset.mem_filter.1 hmem).2] at hzero
      exact absurd hzero (by decide)
    have hsub : (inst.vars e).filter (fun i => (r + r') i = 1) ⊆ (inst.vars e).erase p := by
      intro i hi
      exact Finset.mem_erase.2 ⟨fun hip => hpnot (hip ▸ hi), (Finset.mem_filter.1 hi).1⟩
    have hcard : ((inst.vars e).erase p).card ≤
        ((inst.vars e).filter fun i => (r + r') i = 1).card := by
      rw [Finset.card_erase_of_mem hpv, inst.card_vars e]
      exact hw
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have : q ∈ (inst.vars e).filter fun i => (r + r') i = 1 := by
      rw [heq]
      exact Finset.mem_erase.2 ⟨hqp, hq⟩
    exact (Finset.mem_filter.1 this).2
  · -- a one coordinate: exactly one summand carries it, and that summand singles `p` out
    rcases f2_eq_zero_or_one (r p) with hr0 | hr1
    · -- then `r'` carries the `1`
      have hr'p : r' p = 1 := by
        have := hone
        rw [Pi.add_apply, hr0, zero_add] at this
        exact this
      exact Or.inr (Or.inl (singledAt_of_weight_le_one he hr' hpv hr'p))
    · exact Or.inl (singledAt_of_weight_le_one he hr hpv hr1)

omit [Fintype ι] [DecidableEq E] in
/-- **Weight two forces the equation into the singled-out set.**  If a sum of two vectors of `L`
that are light on an equation is heavy there, every variable of that equation is singled out —
the zero coordinate by the sum itself, and each `1` coordinate by whichever summand carries it.
This is the observation that makes a span of reduced vectors reduced away from `I(𝒞)`. -/
theorem subset_singledSet_of_weight_two {U : Finset E} {L : Submodule F2 (Space ι)}
    {r r' : Space ι} {e : E}
    (hr : weightOn r (inst.vars e) ≤ 1) (hr' : weightOn r' (inst.vars e) ≤ 1)
    (hrL : r ∈ L) (hr'L : r' ∈ L) (he : e ∈ U)
    (hw : 2 ≤ weightOn (r + r') (inst.vars e)) :
    (inst.vars e : Set ι) ⊆ singledSet inst U L := by
  intro p hp
  rcases singledAt_or_of_weight_two hr hr' he hw (by simpa using hp) with h | h | h
  · exact ⟨r, hrL, h⟩
  · exact ⟨r', hr'L, h⟩
  · exact ⟨r + r', L.add_mem hrL hr'L, h⟩

omit [Fintype ι] [DecidableEq E] in
/-- **`Reduced` is closed under addition, relative to a space containing both summands.**  A sum
of two vectors reduced away from `I_U(R)` is again reduced away from `I_U(R)`: on an equation
outside the singled-out set both summands have weight at most one, so the sum has weight at most
two — and weight exactly two would force the equation *into* the singled-out set. -/
theorem Reduced.add {U : Finset E} {R : Submodule F2 (Space ι)} {r r' : Space ι}
    (hrR : r ∈ R) (hr'R : r' ∈ R)
    (hr : inst.Reduced U (singledSet inst U R) r)
    (hr' : inst.Reduced U (singledSet inst U R) r') :
    inst.Reduced U (singledSet inst U R) (r + r') := by
  intro e he hnot
  by_contra hcon
  exact hnot (subset_singledSet_of_weight_two (hr e he hnot) (hr' e he hnot) hrR hr'R he
    (by omega))

omit [Fintype ι] [DecidableEq E] in
/-- The zero vector is reduced. -/
theorem Reduced.zero (U : Finset E) (I : Set ι) : inst.Reduced U I (0 : Space ι) := by
  intro e _ _
  simp [weightOn]

omit [Fintype ι] [DecidableEq E] in
/-- Over `F₂` the only scalars are `0` and `1`, so reducedness survives scaling. -/
theorem Reduced.smul {U : Finset E} {I : Set ι} {z : Space ι} (c : F2)
    (hz : inst.Reduced U I z) : inst.Reduced U I (c • z) := by
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simpa using Reduced.zero (inst := inst) U I
  · simpa using hz

omit [Fintype ι] [DecidableEq E] in
/-- **A span of fully reduced vectors is reduced away from its own singled-out set.**  This is the
closure statement the reduced-representative construction needs. -/
theorem reduced_of_mem_span {U : Finset E} {s : Set (Space ι)}
    (hs : ∀ z ∈ s, inst.FullyReduced U z) {z : Space ι} (hz : z ∈ Submodule.span F2 s) :
    inst.Reduced U (singledSet inst U (Submodule.span F2 s)) z := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact (hs x hx).reduced _
  | zero => exact Reduced.zero _ _
  | add x y hx hy ihx ihy =>
      exact Reduced.add hx hy ihx ihy
  | smul c x _ ihx => exact Reduced.smul c ihx

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] in
/-- Every vector of an `F₂`-space is its own negative. -/
theorem add_self_eq_zero (u : Space ι) : u + u = 0 := by
  funext i
  show u i + u i = 0
  rcases f2_eq_zero_or_one (u i) with h | h <;> rw [h] <;> decide

omit [Fintype ι] [DecidableEq E] in
/-- The reduced replacements of a basis of `L` are linearly independent: a vanishing combination
of them puts the corresponding combination of basis vectors into `L ∩ H_U = {0}`. -/
theorem linearIndependent_reduced {U : Finset E} {L : Submodule F2 (Space ι)}
    (hLH : L ⊓ inst.eqSpace U = ⊥) {n : ℕ} (b : Module.Basis (Fin n) F2 L)
    (y : Fin n → Space ι) (hy : ∀ i, y i ∈ inst.eqSpace U) :
    LinearIndependent F2 fun i => ((b i : Space ι) + y i) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  -- split the vanishing combination into its `L` part and its `H_U` part
  set v : L := ∑ j ∈ s, g j • b j with hv
  have hvcoe : (v : Space ι) = ∑ j ∈ s, g j • (b j : Space ι) := by
    rw [hv, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ => rfl
  have hwmem : (∑ j ∈ s, g j • y j) ∈ inst.eqSpace U :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j)
  have hsplit : (v : Space ι) + (∑ j ∈ s, g j • y j) = 0 := by
    rw [hvcoe, ← Finset.sum_add_distrib]
    simpa [smul_add] using hg
  -- over `F₂` the two parts coincide, so the `L` part lies in `L ⊓ H_U`
  have hvw : (v : Space ι) = ∑ j ∈ s, g j • y j := by
    calc (v : Space ι)
        = (v : Space ι) + ((∑ j ∈ s, g j • y j) + (∑ j ∈ s, g j • y j)) := by
          rw [add_self_eq_zero, add_zero]
      _ = ((v : Space ι) + (∑ j ∈ s, g j • y j)) + (∑ j ∈ s, g j • y j) := by abel
      _ = ∑ j ∈ s, g j • y j := by rw [hsplit, zero_add]
  have hvzero : (v : Space ι) = 0 := by
    have hmem : (v : Space ι) ∈ L ⊓ inst.eqSpace U := ⟨v.2, hvw ▸ hwmem⟩
    rw [hLH] at hmem
    simpa using hmem
  -- hence the combination of basis vectors vanishes, so all coefficients do
  have hzero : (∑ j ∈ s, g j • b j) = (0 : L) := by
    rw [← hv]
    exact Subtype.ext (by simpa using hvzero)
  exact (linearIndependent_iff'.1 b.linearIndependent) s g hzero i hi

omit [DecidableEq E] in
/-- **The reduced-representative claim.**  Every vertex has a companion `(U, R)` in its class all
of whose vectors are reduced.  The singled-out set is taken relative to `R` itself; identifying
it with `I(𝒞) = I_U(L)` is the singled-out coordinates claim of §4.3
(`singledSet_eq_of_foldRel_of_regular`). -/
theorem exists_reduced_space (a : AVertex inst k ell) :
    ∃ R : Submodule F2 (Space ι),
      a.L ⊔ a.H = R ⊔ a.H ∧
      Module.finrank F2 R = ell ∧
      R ≤ inst.varSpace a.U ∧
      R ⊓ a.H = ⊥ ∧
      ∀ z ∈ R, inst.Reduced a.U (singledSet inst a.U R) z := by
  classical
  -- a basis of `L`, reindexed by `Fin ℓ`
  let hbasis : Module.Basis (Fin ell) F2 a.L :=
    Module.finBasisOfFinrankEq F2 a.L a.finrank_L
  -- replace each basis vector by a fully reduced representative modulo `H_U`
  choose y hy hred using fun i : Fin ell =>
    exists_fullyReduced a.legit ((hbasis i : Space ι))
  set r : Fin ell → Space ι := fun i => (hbasis i : Space ι) + y i with hr
  have hLspan : a.L = Submodule.span F2 (Set.range fun i => (hbasis i : Space ι)) := by
    have h1 := Submodule.map_span (a.L.subtype) (Set.range (hbasis : Fin ell → a.L))
    rw [hbasis.span_eq, Submodule.map_subtype_top, ← Set.range_comp] at h1
    exact h1
  refine ⟨Submodule.span F2 (Set.range r), ?_, ?_, ?_, ?_, ?_⟩
  · -- `R + H_U = L + H_U`: each side contains the other's generators
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      refine hLspan.le.trans ?_
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.mem_sup.2 ⟨r i, Submodule.subset_span ⟨i, rfl⟩, y i, hy i, ?_⟩
      show (hbasis i : Space ι) + y i + y i = (hbasis i : Space ι)
      rw [add_assoc, add_self_eq_zero, add_zero]
    · refine sup_le ?_ le_sup_right
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_sup.2
        ⟨(hbasis i : Space ι), (hbasis i).2, y i, hy i, rfl⟩
  · -- `dim R = ℓ`
    rw [finrank_span_eq_card (linearIndependent_reduced a.L_inf hbasis y hy)]
    simp
  · -- `R` is supported on the variables of `U`
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem _ (a.L_le (hbasis i).2)
      (inst.eqSpace_le_varSpace a.U (hy i))
  · -- `R` still meets `H_U` trivially, by counting dimensions
    have hsupR := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F2 (Set.range r)) a.H
    have hsupL := Submodule.finrank_sup_add_finrank_inf_eq a.L a.H
    rw [a.L_inf] at hsupL
    have hbot : Module.finrank F2 (⊥ : Submodule F2 (Space ι)) = 0 := by simp
    rw [hbot] at hsupL
    have hspan : a.L ⊔ a.H = Submodule.span F2 (Set.range r) ⊔ a.H := by
      apply le_antisymm
      · refine sup_le ?_ le_sup_right
        refine hLspan.le.trans ?_
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Submodule.mem_sup.2 ⟨r i, Submodule.subset_span ⟨i, rfl⟩, y i, hy i, ?_⟩
        show (hbasis i : Space ι) + y i + y i = (hbasis i : Space ι)
        rw [add_assoc, add_self_eq_zero, add_zero]
      · refine sup_le ?_ le_sup_right
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.mem_sup.2 ⟨(hbasis i : Space ι), (hbasis i).2, y i, hy i, rfl⟩
    rw [← hspan] at hsupR
    have hrankR : Module.finrank F2 (Submodule.span F2 (Set.range r)) = ell := by
      rw [finrank_span_eq_card (linearIndependent_reduced a.L_inf hbasis y hy)]
      simp
    rw [hrankR] at hsupR
    rw [a.finrank_L] at hsupL
    refine Submodule.finrank_eq_zero.1 ?_
    omega
  · -- every element of the span is reduced
    intro z hz
    exact reduced_of_mem_span (fun w hw => by
      obtain ⟨i, rfl⟩ := hw
      exact hred i) hz

/-! ## The reduced representative as a vertex -/

omit [DecidableEq E] in
/-- The reduced representative of a vertex, packaged as a vertex on the same tuple. -/
def reducedVertex (a : AVertex inst k ell) : AVertex inst k ell :=
  ⟨a.U, a.card_U, a.legit, a.legitB, (exists_reduced_space a).choose,
    (exists_reduced_space a).choose_spec.2.1,
    (exists_reduced_space a).choose_spec.2.2.1,
    (exists_reduced_space a).choose_spec.2.2.2.1⟩

omit [DecidableEq E] in
@[simp] theorem reducedVertex_U (a : AVertex inst k ell) : (reducedVertex a).U = a.U := rfl

omit [DecidableEq E] in
theorem reducedVertex_span (a : AVertex inst k ell) :
    a.L ⊔ a.H = (reducedVertex a).L ⊔ a.H :=
  (exists_reduced_space a).choose_spec.1

omit [DecidableEq E] in
theorem reducedVertex_reduced (a : AVertex inst k ell) :
    ∀ z ∈ (reducedVertex a).L,
      inst.Reduced a.U (singledSet inst a.U (reducedVertex a).L) z :=
  (exists_reduced_space a).choose_spec.2.2.2.2

omit [DecidableEq E] in
theorem reducedVertex_le (a : AVertex inst k ell) :
    (reducedVertex a).L ≤ inst.varSpace a.U :=
  (exists_reduced_space a).choose_spec.2.2.1

end ThreeLin

end UniqueGames.DKKMS
