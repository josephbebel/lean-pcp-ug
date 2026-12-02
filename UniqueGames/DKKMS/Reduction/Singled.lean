import UniqueGames.DKKMS.Reduction.Reduced

/-!
# DKKMS Section 4.3: the singled-out coordinates claim

The singled-out coordinates claim of Dinur–Khot–Kindler–Minzer–Safra, *Towards a proof of the
2-to-1 Games Conjecture?*, §4.3:

> If `(U₁,L₁), (U₂,L₂) ∈ 𝒞` then `I_{U₁}(L₁) = I_{U₂}(L₂)`.

The file also proves the folding lemma of §4.2 (`foldRel_trans_of_regular`,
`exists_class_representative_of_regular`), which rests on it.

The proof of the claim has two halves.

**Invariance under `H_U`.**  An element of `H_U` is constant on the variables of each equation of
`U` — it is a sum of indicators `x_e` of pairwise disjoint equations — so adding it does not
change which coordinates are singled out.  Hence `I_U(L) = I_U(L + H_U)`, and the class equation
lets us move a witness from `L₁` into `L₂ + H₂`.

**Transfer between tuples** (`singledAt_transfer`).  A vector supported on the variables of both
tuples singles out the same coordinates with respect to either.  This is where the paper's
compressed remarks live:

* the case `z p = 0` (its "`011`" case) is impossible: the two other variables of the equation
  would then both carry `1`, hence both lie in `U₂`'s variables, and legitimacy condition (b)
  for `U₂` forbids them coming from *different* equations of `U₂` while co-occurring in an
  equation, while `PairwiseThin` forbids them coming from the *same* one;
* in the case `z p = 1`, support gives an equation `e' ∈ U₂` through `p`, and every other
  variable `q` of `e'` misses `U₁` entirely — `q ∈ vars e` would violate `PairwiseThin`, and
  `q` in another equation of `U₁` would violate legitimacy condition (b) for `U₁` — so `z q = 0`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open Boolean Grassmann Boolean Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]

namespace ThreeLin

variable {inst : ThreeLin ι E}

/-! ## Support -/

omit [Fintype ι] [DecidableEq E] in
/-- A vector supported on `U`'s variables that is nonzero at `p` has an equation of `U` through
`p`. -/
theorem exists_eq_of_ne_zero {U : Finset E} {z : Space ι} (hz : z ∈ inst.varSpace U)
    {p : ι} (hp : z p ≠ 0) : ∃ e ∈ U, p ∈ inst.vars e := by
  classical
  by_contra hcon
  push Not at hcon
  refine hp (hz p ?_)
  intro hmem
  obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.1 hmem
  exact hcon e he hpe

omit [Fintype ι] [DecidableEq E] in
/-- Two distinct common elements witness an intersection of size at least two. -/
theorem two_le_card_inter {s t : Finset ι} {a b : ι} (hab : a ≠ b)
    (has : a ∈ s) (hat : a ∈ t) (hbs : b ∈ s) (hbt : b ∈ t) : 2 ≤ (s ∩ t).card := by
  classical
  have hsub : ({a, b} : Finset ι) ⊆ s ∩ t := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_inter.2 ⟨has, hat⟩
    · rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_inter.2 ⟨hbs, hbt⟩
  calc (2 : ℕ) = ({a, b} : Finset ι).card := by
        rw [Finset.card_insert_of_notMem (by simpa using hab), Finset.card_singleton]
    _ ≤ _ := Finset.card_le_card hsub

/-! ## Invariance of the singled-out set under `H_U` -/

omit [Fintype ι] in
/-- **An element of `H_U` is constant on each equation of `U`.**  It is a sum of indicators of
pairwise disjoint equations, so on the variables of one equation it is either identically `0` or
identically `1`. -/
theorem eqSpace_constant {U : Finset E} (hU : inst.Legit U) {y : Space ι}
    (hy : y ∈ inst.eqSpace U) {e : E} (he : e ∈ U) {p q : ι}
    (hp : p ∈ inst.vars e) (hq : q ∈ inst.vars e) : y p = y q := by
  classical
  induction hy using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨f, hf, rfl⟩ := hz
      by_cases hfe : f = e
      · subst hfe
        rw [eqVec_apply, eqVec_apply, ite_eq_left hp, ite_eq_left hq]
      · rw [eqVec_apply, eqVec_apply, ite_eq_right, ite_eq_right]
        · exact Finset.disjoint_left.1 (hU e he f hf (Ne.symm hfe)) hq
        · exact Finset.disjoint_left.1 (hU e he f hf (Ne.symm hfe)) hp
  | zero => rfl
  | add u v _ _ ihu ihv => rw [Pi.add_apply, Pi.add_apply, ihu, ihv]
  | smul c u _ ihu => rw [Pi.smul_apply, Pi.smul_apply, ihu]

omit [Fintype ι] in
/-- Adding an element of `H_U` does not change which coordinates are singled out. -/
theorem singledAt_add_eqSpace {U : Finset E} (hU : inst.Legit U) {y : Space ι}
    (hy : y ∈ inst.eqSpace U) {z : Space ι} {p : ι} (h : SingledAt inst U z p) :
    SingledAt inst U (z + y) p := by
  obtain ⟨e, he, hpe, hsing⟩ := h
  refine ⟨e, he, hpe, ?_⟩
  intro q hq hqp hcon
  refine hsing q hq hqp ?_
  -- the same constant is added at both coordinates, so equality transfers back
  have hconst : y q = y p := eqSpace_constant hU hy he hq hpe
  rw [Pi.add_apply, Pi.add_apply, hconst] at hcon
  exact add_right_cancel hcon

omit [Fintype ι] in
/-- **`I_U(L + H_U) = I_U(L)`.**  Adding the equation space to a subspace does not enlarge its
singled-out set. -/
theorem singledSet_sup_eqSpace {U : Finset E} (hU : inst.Legit U)
    (L : Submodule F2 (Space ι)) :
    singledSet inst U (L ⊔ inst.eqSpace U) = singledSet inst U L := by
  apply Set.eq_of_subset_of_subset
  · rintro p ⟨x, hx, hsing⟩
    obtain ⟨v, hv, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨v, hv, by
      have := singledAt_add_eqSpace hU (Submodule.neg_mem _ hy) hsing
      simpa using this⟩
  · rintro p ⟨x, hx, hsing⟩
    exact ⟨x, Submodule.mem_sup_left hx, hsing⟩

/-! ## Transfer between the two tuples -/

omit [Fintype ι] in
/-- **The transfer step.**  A vector supported on the variables of both tuples singles out the
same coordinates with respect to either. -/
theorem singledAt_transfer {U₁ U₂ : Finset E}
    (hthin : inst.PairwiseThin) (hb₁ : inst.LegitB U₁) (hb₂ : inst.LegitB U₂)
    {z : Space ι} (hz₁ : z ∈ inst.varSpace U₁) (hz₂ : z ∈ inst.varSpace U₂)
    {p : ι} (h : SingledAt inst U₁ z p) :
    SingledAt inst U₂ z p := by
  classical
  obtain ⟨e, he, hpe, hsing⟩ := h
  by_cases he₂ : e ∈ U₂
  · exact ⟨e, he₂, hpe, hsing⟩
  -- first, `z p` cannot be `0`
  have hzp : z p = 1 := by
    rcases f2_eq_zero_or_one (z p) with h0 | h1
    · exfalso
      -- the other two variables of `e` both carry `1`, so both lie in `U₂`'s variables
      have hcard : 1 < ((inst.vars e).erase p).card := by
        rw [Finset.card_erase_of_mem hpe, inst.card_vars e]
        omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := Finset.one_lt_card.1 hcard
      have hmem : ∀ {q : ι}, q ∈ (inst.vars e).erase p → ∃ f ∈ U₂, q ∈ inst.vars f := by
        intro q hq
        refine exists_eq_of_ne_zero hz₂ ?_
        have hne := hsing q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
        rw [h0] at hne
        exact hne
      obtain ⟨f₁, hf₁, hq₁f⟩ := hmem hq₁
      obtain ⟨f₂, hf₂, hq₂f⟩ := hmem hq₂
      by_cases hff : f₁ = f₂
      · -- one equation of `U₂` meets `e` twice
        subst hff
        have hfe : e ≠ f₁ := fun hh => he₂ (hh ▸ hf₁)
        have := two_le_card_inter hq₁₂ (Finset.mem_of_mem_erase hq₁) hq₁f
          (Finset.mem_of_mem_erase hq₂) hq₂f
        have := hthin e f₁ hfe
        omega
      · -- two equations of `U₂` supply variables co-occurring in `e`
        exact hb₂ f₁ hf₁ f₂ hf₂ hff q₁ hq₁f q₂ hq₂f e
          (Finset.mem_of_mem_erase hq₁) (Finset.mem_of_mem_erase hq₂)
    · exact h1
  -- support then supplies an equation of `U₂` through `p`
  obtain ⟨e', he', hpe'⟩ := exists_eq_of_ne_zero hz₂ (by rw [hzp]; decide)
  refine ⟨e', he', hpe', ?_⟩
  intro q hq hqp
  -- every other variable of `e'` misses `U₁` entirely, so `z` vanishes there
  have hqU₁ : q ∉ U₁.biUnion inst.vars := by
    intro hmem
    obtain ⟨f, hf, hqf⟩ := Finset.mem_biUnion.1 hmem
    by_cases hfe : f = e
    · -- `p` and `q` would both lie in `vars e ∩ vars e'`
      subst hfe
      have hfe' : f ≠ e' := fun hh => he₂ (hh ▸ he')
      have := two_le_card_inter hqp hqf hq hpe hpe'
      have := hthin f e' hfe'
      omega
    · -- `p ∈ e` and `q ∈ f` are distinct equations of `U₁` co-occurring in `e'`
      exact hb₁ e he f hf (fun hh => hfe hh.symm) p hpe q hqf e' hpe' hq
  rw [hz₁ q hqU₁, hzp]
  decide

/-! ## The singled-out coordinates claim -/

omit [Fintype ι] in
/-- **The singled-out coordinates claim of §4.3.**  Members of the same class single out the same
coordinates. -/
theorem singledSet_eq_of_foldRel_of_regular {ell k k' : ℕ} {a : AVertex inst k ell}
    {b : AVertex inst k' ell}
    (hthin : inst.PairwiseThin) (hb₁ : inst.LegitB a.U) (hb₂ : inst.LegitB b.U)
    (h : FoldRel a b) :
    singledSet inst a.U a.L = singledSet inst b.U b.L := by
  classical
  -- one inclusion, applied twice
  have key : ∀ {m m' : ℕ} {c : AVertex inst m ell} {d : AVertex inst m' ell},
      inst.LegitB c.U → inst.LegitB d.U → FoldRel c d →
      singledSet inst c.U c.L ⊆ singledSet inst d.U d.L := by
    intro m m' c d hbc hbd hcd p hp
    obtain ⟨x, hx, hsing⟩ := hp
    -- move the witness into `L_d + H_d` using the class equation
    have hxmem : x ∈ c.H ⊔ (d.L ⊔ d.H) := by
      have hle : c.L ≤ c.L ⊔ c.H ⊔ d.H := le_sup_left.trans le_sup_left
      have := hcd ▸ hle hx
      -- `d.L ⊔ c.H ⊔ d.H = c.H ⊔ (d.L ⊔ d.H)`
      have hrw : d.L ⊔ c.H ⊔ d.H = c.H ⊔ (d.L ⊔ d.H) := by
        rw [sup_assoc]
        exact sup_left_comm _ _ _
      rwa [hrw] at this
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hxmem
    -- the `H_c` part is invisible to the singled-out predicate
    have hsingv : SingledAt inst c.U v p := by
      have := singledAt_add_eqSpace c.legit (Submodule.neg_mem _ hu) hsing
      simpa using this
    -- `v` is supported on both tuples' variables
    have hvc : v ∈ inst.varSpace c.U := by
      have hxc : u + v ∈ inst.varSpace c.U := c.L_le hx
      have huc : u ∈ inst.varSpace c.U := inst.eqSpace_le_varSpace c.U hu
      have hvsub : v = (u + v) - u := by abel
      rw [hvsub]
      exact Submodule.sub_mem _ hxc huc
    have hvd : v ∈ inst.varSpace d.U := by
      refine (sup_le d.L_le (inst.eqSpace_le_varSpace d.U)) ?_
      exact hv
    -- transfer, then discard the `H_d` part again
    have hsingd : SingledAt inst d.U v p := singledAt_transfer hthin hbc hbd hvc hvd hsingv
    have : p ∈ singledSet inst d.U (d.L ⊔ d.H) := ⟨v, hv, hsingd⟩
    rwa [singledSet_sup_eqSpace d.legit] at this
  exact Set.eq_of_subset_of_subset (key hb₁ hb₂ h) (key hb₂ hb₁ h.symm)

/-! ## Weight bounds across the two tuples

The last input the folding lemma needs is that two reduced spaces in the same class differ
only inside `H_𝒞`.  The paper's argument turns on an equation `e ⊆ U ∪ U'` where the difference
is nonzero having weight at least two there, so that the weight-two forcing of
`UniqueGames.DKKMS.Reduction.Reduced` applies.  What makes that work across the two tuples
is the bound below: a vector supported on `U'`'s variables is *light* on any equation outside
`U'`, because at most one equation of `U'` can meet it and then in at most one variable.
-/

omit [Fintype ι] [DecidableEq E] in
theorem legit_singleton (e : E) : inst.Legit {e} := by
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

omit [Fintype ι] in
/-- **A vector supported on `U'` is light on equations outside `U'`.**  This is the cross-tuple
form of the counting in `UniqueGames.DKKMS.Reduction.Regularity`. -/
theorem weightOn_le_one_of_notMem {U' : Finset E} {e : E}
    (hthin : inst.PairwiseThin) (hbU' : inst.LegitB U') (he : e ∉ U')
    {z : Space ι} (hz : z ∈ inst.varSpace U') :
    weightOn z (inst.vars e) ≤ 1 := by
  classical
  have hsub : (inst.vars e).filter (fun i => z i = 1) ⊆ blocked inst ({e} ∪ U') e := by
    intro i hi
    obtain ⟨hie, hzi⟩ := Finset.mem_filter.1 hi
    obtain ⟨f, hf, hif⟩ := exists_eq_of_ne_zero hz (by rw [hzi]; decide)
    refine mem_blocked.2 ⟨hie, f, Finset.mem_union_right _ hf, ?_, hif⟩
    intro hfe
    exact he (hfe ▸ hf)
  calc weightOn z (inst.vars e) ≤ (blocked inst ({e} ∪ U') e).card := Finset.card_le_card hsub
    _ ≤ 1 := card_blocked_le_one hthin (legit_singleton e) hbU' (Finset.mem_singleton_self e)

omit [Fintype ι] in
/-- **The cross-tuple weight-two step.**  If a reduced vector of `U` and a vector supported on
`U'` sum to something heavy on an equation of `U` lying outside `U'`, that equation is singled
out.  This is the step the `⊆` direction of the folding lemma uses. -/
theorem vars_subset_singledSet_of_cross {U U' : Finset E} {L : Submodule F2 (Space ι)}
    (hthin : inst.PairwiseThin) (hbU' : inst.LegitB U')
    {r r' : Space ι} (hrL : r ∈ L) (hr'L : r' ∈ L)
    (hr : inst.Reduced U (singledSet inst U L) r)
    (hr' : r' ∈ inst.varSpace U')
    {e : E} (he : e ∈ U) (he' : e ∉ U')
    (hw : 2 ≤ weightOn (r + r') (inst.vars e)) :
    (inst.vars e : Set ι) ⊆ singledSet inst U L := by
  by_contra hcon
  exact hcon (subset_singledSet_of_weight_two (hr e he hcon)
    (weightOn_le_one_of_notMem hthin hbU' he' hr') hrL hr'L he hw)

/-! ## Decomposing an element of the equation space

`Submodule.mem_sup` and span membership place a difference of two reduced vectors in
`H_U ⊔ H_{U'}` but say nothing about *which* equations it is built from.  The expansion below
supplies that, and `two_le_weightOn_of_used` shows the expansion is faithful: an equation whose
coefficient is `1` leaves the difference heavy on that equation's variables, which is
what the weight-two forcing lemmas use.
-/

omit [Fintype ι] in
/-- The equation space of a union is the join of the two equation spaces. -/
theorem eqSpace_union (U U' : Finset E) :
    inst.eqSpace (U ∪ U') = inst.eqSpace U ⊔ inst.eqSpace U' := by
  classical
  rw [eqSpace, eqSpace, eqSpace, ← Submodule.span_union, ← Set.image_union, Finset.coe_union]

omit [Fintype ι] in
/-- **Expansion in the equation space.**  Every element of `H_U` is a linear combination of the
equation indicators of `U`. -/
theorem mem_eqSpace_iff {U : Finset E} {y : Space ι} :
    y ∈ inst.eqSpace U ↔ ∃ c : E → F2, y = ∑ e ∈ U, c e • inst.eqVec e := by
  classical
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨f, hf, rfl⟩ := hz
        refine ⟨fun e => if e = f then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single f]
        · simp
        · intro e _ hne
          simp [hne]
        · intro hcon
          exact absurd (Finset.mem_coe.1 hf) hcon
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ ihu ihv =>
        obtain ⟨c, hc⟩ := ihu
        obtain ⟨d, hd⟩ := ihv
        refine ⟨c + d, ?_⟩
        rw [hc, hd, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by rw [Pi.add_apply, add_smul]
    | smul a u _ ihu =>
        obtain ⟨c, hc⟩ := ihu
        refine ⟨a • c, ?_⟩
        rw [hc, Finset.smul_sum]
        exact Finset.sum_congr rfl fun e _ => by rw [Pi.smul_apply, smul_smul, smul_eq_mul]
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (inst.eqVec_mem_eqSpace he)

omit [Fintype ι] in
/-- **An expansion is faithful on the equations it uses.**  If the coefficient of `e₀ ∈ U` is
`1`, the combination is `1` on every variable of `e₀` not shared with another equation of
`U ∪ U'`, and at most one variable is shared — so the weight there is at least two. -/
theorem two_le_weightOn_of_used {U U' : Finset E} (hthin : inst.PairwiseThin)
    (hU : inst.Legit U) (hbU' : inst.LegitB U') {c : E → F2}
    {e₀ : E} (he₀ : e₀ ∈ U) (hc : c e₀ = 1) :
    2 ≤ weightOn (∑ e ∈ U ∪ U', c e • inst.eqVec e) (inst.vars e₀) := by
  classical
  set y : Space ι := ∑ e ∈ U ∪ U', c e • inst.eqVec e with hy
  -- unshared variables of `e₀` carry the coefficient of `e₀`, namely `1`
  have hval : ∀ i ∈ inst.vars e₀, i ∉ blocked inst (U ∪ U') e₀ → y i = 1 := by
    intro i hi hib
    rw [hy, Finset.sum_apply, Finset.sum_eq_single e₀]
    · rw [Pi.smul_apply, eqVec_apply, ite_eq_left hi, hc, smul_eq_mul, mul_one]
    · intro e he hne
      rw [Pi.smul_apply, eqVec_apply, ite_eq_right, smul_zero]
      intro hmem
      exact hib (mem_blocked.2 ⟨hi, e, he, hne, hmem⟩)
    · intro hcon
      exact absurd (Finset.mem_union_left _ he₀) hcon
  have hsub : (inst.vars e₀) \ (blocked inst (U ∪ U') e₀) ⊆
      (inst.vars e₀).filter (fun i => y i = 1) := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    exact Finset.mem_filter.2 ⟨hi.1, hval i hi.1 hi.2⟩
  have hbsub : blocked inst (U ∪ U') e₀ ⊆ inst.vars e₀ := fun i hi => (mem_blocked.1 hi).1
  have hcard : 2 ≤ ((inst.vars e₀) \ (blocked inst (U ∪ U') e₀)).card := by
    have h1 := card_blocked_le_one hthin hU hbU' he₀
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hbsub, inst.card_vars e₀]
    omega
  calc (2 : ℕ) ≤ ((inst.vars e₀) \ (blocked inst (U ∪ U') e₀)).card := hcard
    _ ≤ ((inst.vars e₀).filter fun i => y i = 1).card := Finset.card_le_card hsub

omit [Fintype ι] in
/-- **The decomposition step for the folding lemma.**  An element of `H_U ⊔ H_{U'}` lies in
the span of the indicators of exactly those equations on which it is *heavy*.

This is what replaces the paper's informal talk of "the equations `y` uses": span membership does
not hand over an expansion, but combining `mem_eqSpace_iff` with `two_le_weightOn_of_used` shows
that every equation occurring in an expansion leaves `y` heavy, so the heavy equations
already span `y`. -/
theorem mem_span_heavy {U U' : Finset E} (hthin : inst.PairwiseThin)
    (hU : inst.Legit U) (hU' : inst.Legit U')
    (hb : inst.LegitB U) (hb' : inst.LegitB U') {y : Space ι}
    (hy : y ∈ inst.eqSpace U ⊔ inst.eqSpace U') :
    y ∈ Submodule.span F2
      (inst.eqVec '' {e | e ∈ U ∪ U' ∧ 2 ≤ weightOn y (inst.vars e)}) := by
  classical
  rw [← eqSpace_union] at hy
  obtain ⟨c, hc⟩ := mem_eqSpace_iff.1 hy
  rw [hc]
  refine Submodule.sum_mem _ ?_
  intro e he
  rcases f2_eq_zero_or_one (c e) with h0 | h1
  · rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, ⟨he, ?_⟩, rfl⟩)
    rcases Finset.mem_union.1 he with heU | heU'
    · exact two_le_weightOn_of_used hthin hU hb' heU h1
    · have hcomm : U' ∪ U = U ∪ U' := Finset.union_comm _ _
      have := two_le_weightOn_of_used hthin hU' hb heU' h1
      rwa [hcomm] at this

/-! ## Closure properties of the singled-out set

Two facts that between them absorb the three alternatives of
`singledAt_or_of_weight_two`.
-/

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] in
/-- In `F₂`, two elements that both differ from a third are equal. -/
theorem f2_eq_of_ne_of_ne {a b c : F2} (h₁ : a ≠ c) (h₂ : b ≠ c) : a = b := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;> rcases f2_eq_zero_or_one b with rfl | rfl <;>
    rcases f2_eq_zero_or_one c with rfl | rfl <;> simp_all

omit [Fintype ι] [DecidableEq E] in
/-- **A reduced supported vector accounts for its own ones.**  If `z` is reduced away from `I`,
supported on `U'`, and equal to `1` at `p`, then either `p` already lies in `I` or `z` singles
`p` out with respect to `U'`.

In the heavy-equation argument below, this supplies the singled-out coordinate directly
without cross-tuple transfer: the equation of `U'` through `p` supplied by the support is
either inside `I`, or light for `z`, in which case `p` is its unique one. -/
theorem singledAt_of_reduced_of_eq_one {U' : Finset E} {I : Set ι} {z : Space ι}
    (hz : inst.Reduced U' I z) (hzv : z ∈ inst.varSpace U') {p : ι} (hp : z p = 1) :
    p ∈ I ∨ SingledAt inst U' z p := by
  obtain ⟨f, hf, hpf⟩ := exists_eq_of_ne_zero hzv (by rw [hp]; decide)
  by_cases hI : (inst.vars f : Set ι) ⊆ I
  · exact Or.inl (hI hpf)
  · exact Or.inr (singledAt_of_weight_le_one hf (hz f hf hI) hpf hp)

omit [Fintype ι] [DecidableEq E] in
/-- The three variables of an equation are exactly `p` and two others. -/
theorem vars_eq_triple {e : E} {p q₁ q₂ : ι}
    (hp : p ∈ inst.vars e) (hq₁ : q₁ ∈ inst.vars e) (hq₂ : q₂ ∈ inst.vars e)
    (hpq₁ : p ≠ q₁) (hpq₂ : p ≠ q₂) (hq : q₁ ≠ q₂) :
    inst.vars e = {p, q₁, q₂} := by
  classical
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hp
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hq₁
    · rw [Finset.mem_singleton] at hx; subst hx; exact hq₂
  · rw [inst.card_vars e, Finset.card_insert_of_notMem (by simp [hpq₁, hpq₂]),
      Finset.card_insert_of_notMem (by simpa using hq), Finset.card_singleton]

omit [Fintype ι] in
/-- **Two singled-out variables of an equation force the third.**  This is the paper's step
"they single out two distinct indices from `{ijk}` so `{ijk} ⊆ I(𝒞)`": the sum of the two
witnesses singles out the remaining variable. -/
theorem singledSet_third_of_two {U : Finset E} {L : Submodule F2 (Space ι)}
    (hU : inst.Legit U) {e : E} (he : e ∈ U) {p q₁ q₂ : ι}
    (hp : p ∈ inst.vars e) (hq₁ : q₁ ∈ inst.vars e) (hq₂ : q₂ ∈ inst.vars e)
    (hpq₁ : p ≠ q₁) (hpq₂ : p ≠ q₂) (hq : q₁ ≠ q₂)
    {x₁ x₂ : Space ι} (hx₁ : x₁ ∈ L) (hx₂ : x₂ ∈ L)
    (h₁ : SingledAt inst U x₁ q₁) (h₂ : SingledAt inst U x₂ q₂) :
    p ∈ singledSet inst U L := by
  classical
  -- both witnesses must use the equation `e`, by legitimacy
  obtain ⟨e₁, he₁, hq₁e₁, hsing₁⟩ := h₁
  obtain ⟨e₂, he₂, hq₂e₂, hsing₂⟩ := h₂
  have hee₁ : e₁ = e := by
    by_contra hne
    exact Finset.disjoint_left.1 (hU e₁ he₁ e he hne) hq₁e₁ hq₁
  have hee₂ : e₂ = e := by
    by_contra hne
    exact Finset.disjoint_left.1 (hU e₂ he₂ e he hne) hq₂e₂ hq₂
  rw [hee₁] at hsing₁
  rw [hee₂] at hsing₂
  -- read off the values of the two witnesses on the three variables
  have h1p : x₁ p ≠ x₁ q₁ := hsing₁ p hp hpq₁
  have h1q₂ : x₁ q₂ ≠ x₁ q₁ := hsing₁ q₂ hq₂ (Ne.symm hq)
  have h2p : x₂ p ≠ x₂ q₂ := hsing₂ p hp hpq₂
  have h2q₁ : x₂ q₁ ≠ x₂ q₂ := hsing₂ q₁ hq₁ hq
  have h1 : x₁ q₂ = x₁ p := f2_eq_of_ne_of_ne h1q₂ h1p
  have h2 : x₂ q₁ = x₂ p := f2_eq_of_ne_of_ne h2q₁ h2p
  -- the sum singles out `p`
  refine ⟨x₁ + x₂, L.add_mem hx₁ hx₂, e, he, hp, ?_⟩
  intro j hj hjp
  have hmem : j = q₁ ∨ j = q₂ := by
    have := vars_eq_triple (inst := inst) (e := e) hp hq₁ hq₂ hpq₁ hpq₂ hq
    rw [this] at hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact absurd rfl hjp
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact Or.inl rfl
    · rw [Finset.mem_singleton] at hj; exact Or.inr hj
  rcases hmem with rfl | rfl
  · -- at `q₁` the second witness agrees with `p`, so the first witness decides
    intro hcon
    rw [Pi.add_apply, Pi.add_apply, h2] at hcon
    exact h1p (add_right_cancel hcon).symm
  · -- at `q₂` the first witness agrees with `p`, so the second decides
    intro hcon
    rw [Pi.add_apply, Pi.add_apply, h1] at hcon
    exact h2p (add_left_cancel hcon).symm

/-! ## The forcing step of the folding lemma

Everything above combines into the statement the `⊆` direction needs: for two reduced vectors of
the two class representatives, every equation on which their difference is heavy has all of its
variables singled out.
-/

omit [Fintype ι] in
/-- **Every heavy equation is singled out.**  Let `r` and `r'` be reduced vectors of the two
class representatives `R` and `R'`, whose singled-out sets agree by the singled-out coordinates
claim.  Then any equation of `U` on which `r + r'` is heavy lies inside that common set.

The three alternatives of `singledAt_or_of_weight_two` are absorbed as follows: a coordinate
where the sum is `1` is carried by exactly one summand, and is singled out by `r` (directly) or
handled by `singledAt_of_reduced_of_eq_one` for `r'`; a coordinate where the sum is `0` has its
two companions carrying ones, hence both already in the set, and `singledSet_third_of_two`
supplies the third.  That last step needs both witnesses inside `R`, which is available
because the two singled-out sets are *equal*, so membership obtained via `U'` and `R'` can be
re-read as membership via `U` and `R`. -/
theorem vars_subset_of_heavy {U U' : Finset E} {R R' : Submodule F2 (Space ι)}
    (hthin : inst.PairwiseThin) (hU : inst.Legit U) (hb' : inst.LegitB U')
    (hI : singledSet inst U R = singledSet inst U' R')
    {r r' : Space ι} (hrR : r ∈ R) (hr'R' : r' ∈ R')
    (hr : inst.Reduced U (singledSet inst U R) r)
    (hr' : inst.Reduced U' (singledSet inst U' R') r')
    (hr'v : r' ∈ inst.varSpace U')
    {e : E} (he : e ∈ U) (hw : 2 ≤ weightOn (r + r') (inst.vars e)) :
    (inst.vars e : Set ι) ⊆ singledSet inst U R := by
  classical
  by_cases hIe : (inst.vars e : Set ι) ⊆ singledSet inst U R
  · exact hIe
  -- both summands are light on `e`
  have hwr : weightOn r (inst.vars e) ≤ 1 := hr e he hIe
  have hwr' : weightOn r' (inst.vars e) ≤ 1 := by
    by_cases he' : e ∈ U'
    · exact hr' e he' (by rw [← hI]; exact hIe)
    · exact weightOn_le_one_of_notMem hthin hb' he' hr'v
  -- a coordinate carrying a `1` of the sum is singled out
  have hone : ∀ p ∈ inst.vars e, (r + r') p = 1 → p ∈ singledSet inst U R := by
    intro p hp hp1
    rcases f2_eq_zero_or_one (r p) with hr0 | hr1
    · have hr'p : r' p = 1 := by
        rw [Pi.add_apply, hr0, zero_add] at hp1
        exact hp1
      rcases singledAt_of_reduced_of_eq_one hr' hr'v hr'p with h | h
      · rw [hI]; exact h
      · rw [hI]; exact ⟨r', hr'R', h⟩
    · exact ⟨r, hrR, singledAt_of_weight_le_one he hwr hp hr1⟩
  intro p hp
  have hpv : p ∈ inst.vars e := by simpa using hp
  rcases f2_eq_zero_or_one ((r + r') p) with hzero | hp1
  · -- the zero coordinate: its two companions carry ones, so both are already singled out
    have hcard : 1 < ((inst.vars e).erase p).card := by
      rw [Finset.card_erase_of_mem hpv, inst.card_vars e]
      omega
    obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := Finset.one_lt_card.1 hcard
    have hq₁v : q₁ ∈ inst.vars e := Finset.mem_of_mem_erase hq₁
    have hq₂v : q₂ ∈ inst.vars e := Finset.mem_of_mem_erase hq₂
    have hq₁p : q₁ ≠ p := Finset.ne_of_mem_erase hq₁
    have hq₂p : q₂ ≠ p := Finset.ne_of_mem_erase hq₂
    obtain ⟨x₁, hx₁, hs₁⟩ :=
      hone q₁ hq₁v (eq_one_of_weight_two_of_eq_zero hw hpv hzero q₁ hq₁v hq₁p)
    obtain ⟨x₂, hx₂, hs₂⟩ :=
      hone q₂ hq₂v (eq_one_of_weight_two_of_eq_zero hw hpv hzero q₂ hq₂v hq₂p)
    exact singledSet_third_of_two hU he hpv hq₁v hq₂v (Ne.symm hq₁p) (Ne.symm hq₂p) hq₁₂
      hx₁ hx₂ hs₁ hs₂
  · exact hone p hpv hp1

omit [Fintype ι] in
/-- **Two reduced vectors differ only inside `H_𝒞`.**  This is the conclusion the `⊆` direction
of the folding lemma uses: the difference of reduced vectors of the two class
representatives lies in the span of the equations contained in the class's singled-out set. -/
theorem mem_classEqSpace_of_reduced {U U' : Finset E} {R R' : Submodule F2 (Space ι)}
    (hthin : inst.PairwiseThin) (hU : inst.Legit U) (hU' : inst.Legit U')
    (hb : inst.LegitB U) (hb' : inst.LegitB U')
    (hI : singledSet inst U R = singledSet inst U' R')
    {r r' : Space ι} (hrR : r ∈ R) (hr'R' : r' ∈ R')
    (hr : inst.Reduced U (singledSet inst U R) r)
    (hr' : inst.Reduced U' (singledSet inst U' R') r')
    (hrv : r ∈ inst.varSpace U) (hr'v : r' ∈ inst.varSpace U')
    (hy : r + r' ∈ inst.eqSpace U ⊔ inst.eqSpace U') :
    r + r' ∈ classEqSpace inst U R := by
  classical
  refine Submodule.span_mono (Set.image_mono ?_) (mem_span_heavy hthin hU hU' hb hb' hy)
  rintro e ⟨heU, hwe⟩
  rcases Finset.mem_union.1 heU with he | he
  · exact vars_subset_of_heavy hthin hU hb' hI hrR hr'R' hr hr' hr'v he hwe
  · have hwe' : 2 ≤ weightOn (r' + r) (inst.vars e) := by rwa [add_comm]
    have hsub := vars_subset_of_heavy hthin hU' hb hI.symm hr'R' hrR hr' hr hrv he hwe'
    rw [hI]
    exact hsub

/-! ## `H_𝒞` sits inside the equation space

The paper's remark that `H_𝒞 ⊆ H_U ∩ H_{U'}`.  An equation all of whose variables are singled
out with respect to `U` must itself belong to `U`.
-/

omit [Fintype ι] in
/-- **An equation inside the singled-out set belongs to the tuple.**  Two of its variables are
singled out, so each lies in an equation of `U`; legitimacy condition (b) rules out those being
*different* equations, and `PairwiseThin` then identifies the single one with `e`. -/
theorem mem_of_vars_subset_singledSet {U : Finset E} {R : Submodule F2 (Space ι)}
    (hthin : inst.PairwiseThin) (hb : inst.LegitB U) {e : E}
    (he : (inst.vars e : Set ι) ⊆ singledSet inst U R) : e ∈ U := by
  classical
  -- pick two distinct variables of `e`
  have hcard : 1 < (inst.vars e).card := by
    rw [inst.card_vars e]
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hcard
  -- each lies in an equation of `U`
  have hmem : ∀ {x : ι}, x ∈ inst.vars e → ∃ f ∈ U, x ∈ inst.vars f := by
    intro x hx
    obtain ⟨-, -, f, hf, hxf, -⟩ := he (by simpa using hx)
    exact ⟨f, hf, hxf⟩
  obtain ⟨f, hf, hpf⟩ := hmem hp
  obtain ⟨g, hg, hqg⟩ := hmem hq
  by_cases hfg : f = g
  · -- one equation of `U` meets `e` twice, so it *is* `e`
    subst hfg
    by_contra hne
    have h2 := two_le_card_inter hpq hp hpf hq hqg
    have h1 := hthin e f (fun hh => hne (hh ▸ hf))
    omega
  · -- two equations of `U` supplying variables that co-occur in `e` is forbidden
    exact absurd (hb f hf g hg hfg p hpf q hqg e hp hq) (by simp)

omit [Fintype ι] in
/-- **`H_𝒞 ≤ H_U`.**  The class equation space sits inside the tuple's own equation space. -/
theorem classEqSpace_le_eqSpace {U : Finset E} {R : Submodule F2 (Space ι)}
    (hthin : inst.PairwiseThin) (hb : inst.LegitB U) :
    classEqSpace inst U R ≤ inst.eqSpace U := by
  rw [classEqSpace, Submodule.span_le]
  rintro _ ⟨e, he, rfl⟩
  exact inst.eqVec_mem_eqSpace (mem_of_vars_subset_singledSet hthin hb he)

/-! ## The folding lemma, the `⊆` direction

Assembly: pass to the reduced representatives of both vertices, identify their singled-out sets
with the singled-out coordinates claim, and use `mem_classEqSpace_of_reduced` together with
`classEqSpace_le_eqSpace` to land the difference of two reduced vectors inside the *other* vertex's
equation space.
-/

variable {k ell : ℕ}

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] in
theorem sup_swap (X Y Z : Submodule F2 (Space ι)) : X ⊔ Y ⊔ Z = X ⊔ Z ⊔ Y := by
  rw [sup_assoc, sup_comm Y Z, ← sup_assoc]

omit [DecidableEq E] in
/-- The reduced representatives of two vertices in the same class are themselves in the same
class. -/
theorem foldRel_reducedVertex {k k' : ℕ} {a : AVertex inst k ell} {b : AVertex inst k' ell}
    (h : FoldRel a b) :
    FoldRel (reducedVertex a) (reducedVertex b) := by
  have ha := reducedVertex_span a
  have hb := reducedVertex_span b
  show (reducedVertex a).L ⊔ a.H ⊔ b.H = (reducedVertex b).L ⊔ a.H ⊔ b.H
  have hL : (reducedVertex a).L ⊔ a.H ⊔ b.H = a.L ⊔ a.H ⊔ b.H := by rw [← ha]
  have hR : (reducedVertex b).L ⊔ a.H ⊔ b.H = b.L ⊔ a.H ⊔ b.H := by
    rw [sup_swap, ← hb, sup_swap]
  rw [hL, hR]
  exact h

/-- Two reduced members of a folding class give the same span modulo the second member's
equation space. -/
theorem sup_eq_of_reduced_foldRel {k k' : ℕ} {a : AVertex inst k ell} {b : AVertex inst k' ell}
    (hthin : inst.PairwiseThin) (h : FoldRel a b)
    (ha : ∀ z ∈ a.L, inst.Reduced a.U (singledSet inst a.U a.L) z)
    (hb : ∀ z ∈ b.L, inst.Reduced b.U (singledSet inst b.U b.L) z) :
    b.L ⊔ b.H = a.L ⊔ b.H := by
  classical
  have hI := singledSet_eq_of_foldRel_of_regular hthin a.legitB b.legitB h
  -- the difference of two reduced vectors lands in `H_𝒞`, hence in *either* equation space
  have key : ∀ {u v : Space ι}, u ∈ a.L → v ∈ b.L →
      u + v ∈ inst.eqSpace a.U ⊔ inst.eqSpace b.U → u + v ∈ b.H := by
    intro u v hu hv huv
    have hmem := mem_classEqSpace_of_reduced hthin a.legit b.legit a.legitB b.legitB hI
      hu hv (ha u hu) (hb v hv) (a.L_le hu) (b.L_le hv) huv
    have heq : classEqSpace inst a.U a.L = classEqSpace inst b.U b.L := by
      rw [classEqSpace, classEqSpace, hI]
    rw [heq] at hmem
    exact classEqSpace_le_eqSpace hthin b.legitB hmem
  -- each representative sits inside the other modulo `H_b`
  have hstep : ∀ {m m' : ℕ} {x : AVertex inst m ell} {y : AVertex inst m' ell}, FoldRel x y →
      (∀ {u v : Space ι}, u ∈ x.L → v ∈ y.L →
        u + v ∈ inst.eqSpace x.U ⊔ inst.eqSpace y.U → u + v ∈ b.H) →
      x.L ≤ y.L ⊔ b.H := by
    intro m m' x y hxy hkey u hu
    have hmem : u ∈ y.L ⊔ (inst.eqSpace x.U ⊔ inst.eqSpace y.U) := by
      have hsub : x.L ≤ x.L ⊔ x.H ⊔ y.H := le_sup_left.trans le_sup_left
      have hu' : u ∈ y.L ⊔ x.H ⊔ y.H := hxy ▸ hsub hu
      rwa [sup_assoc] at hu'
    obtain ⟨v, hv, y₀, hy₀, rfl⟩ := Submodule.mem_sup.1 hmem
    have hsum : (v + y₀) + v = y₀ := by
      rw [add_comm v y₀, add_assoc, add_self_eq_zero, add_zero]
    refine Submodule.mem_sup.2 ⟨v, hv, y₀, ?_, rfl⟩
    rw [← hsum]
    exact hkey hu hv (by rw [hsum]; exact hy₀)
  have h1 : a.L ≤ b.L ⊔ b.H := hstep h key
  have h2 : b.L ≤ a.L ⊔ b.H := by
    refine hstep h.symm ?_
    intro u v hu hv huv
    have huv' : v + u ∈ inst.eqSpace a.U ⊔ inst.eqSpace b.U := by
      rw [add_comm]
      rwa [sup_comm] at huv
    have hres := key hv hu huv'
    rwa [add_comm] at hres
  exact le_antisymm (sup_le h2 le_sup_right) (sup_le h1 le_sup_right)

/-- **The folding lemma of §4.2, the `⊆` direction.** Membership in the class of `a` is detected by
the reduced representative of `a`. -/
theorem sup_eq_of_foldRel {k k' : ℕ} {a : AVertex inst k ell} {b : AVertex inst k' ell}
    (hthin : inst.PairwiseThin) (h : FoldRel a b) :
    b.L ⊔ b.H = (reducedVertex a).L ⊔ b.H :=
  (reducedVertex_span b).trans (sup_eq_of_reduced_foldRel hthin (foldRel_reducedVertex h)
    (reducedVertex_reduced a) (reducedVertex_reduced b))

/-- `H_𝒞` is an invariant of the class: computed from either of two related vertices it is the
same subspace. -/
theorem classEqSpace_eq_of_foldRel (hthin : inst.PairwiseThin) {k k' : ℕ}
    {a : AVertex inst k ell} {b : AVertex inst k' ell}
    (h : FoldRel a b) :
    classEqSpace inst a.U (reducedVertex a).L
      = classEqSpace inst b.U (reducedVertex b).L := by
  have hI : singledSet inst a.U (reducedVertex a).L
      = singledSet inst b.U (reducedVertex b).L :=
    singledSet_eq_of_foldRel_of_regular hthin (reducedVertex a).legitB
      (reducedVertex b).legitB (foldRel_reducedVertex h)
  rw [classEqSpace, classEqSpace, hI]

/-- The difference of reduced vectors of two related vertices lies in `H_𝒞`. -/
theorem diff_mem_classEqSpace (hthin : inst.PairwiseThin) {k k' : ℕ}
    {a : AVertex inst k ell} {b : AVertex inst k' ell}
    (h : FoldRel a b) {u v : Space ι} (hu : u ∈ (reducedVertex a).L)
    (hv : v ∈ (reducedVertex b).L)
    (huv : u + v ∈ inst.eqSpace a.U ⊔ inst.eqSpace b.U) :
    u + v ∈ classEqSpace inst a.U (reducedVertex a).L := by
  have hI : singledSet inst a.U (reducedVertex a).L
      = singledSet inst b.U (reducedVertex b).L :=
    singledSet_eq_of_foldRel_of_regular hthin (reducedVertex a).legitB
      (reducedVertex b).legitB (foldRel_reducedVertex h)
  exact mem_classEqSpace_of_reduced hthin a.legit b.legit a.legitB b.legitB hI
    hu hv (reducedVertex_reduced a u hu) (reducedVertex_reduced b v hv)
    (reducedVertex_le a hu) (reducedVertex_le b hv) huv

/-- **The folding lemma of §4.2, the "furthermore" clause.**  The folding relation is transitive, so
two classes are equal or disjoint.

The point is that `H_𝒞` is a *class* invariant: the difference of reduced vectors of `a` and `b`
lies in `H_𝒞`, which by `classEqSpace_eq_of_foldRel` applied along `b ~ c` is the same subspace
computed at `c`, hence sits inside `H_{c.U}`.  That is what removes the spurious `H_{b.U}` from
the naive computation. -/
theorem foldRel_trans_of_regular (hthin : inst.PairwiseThin) {k₁ k₂ k₃ : ℕ}
    {a : AVertex inst k₁ ell} {b : AVertex inst k₂ ell} {c : AVertex inst k₃ ell}
    (hab : FoldRel a b) (hbc : FoldRel b c) : FoldRel a c := by
  classical
  -- the two representatives agree modulo `H_{b.U}`
  have h4 : (reducedVertex a).L ⊔ b.H = (reducedVertex b).L ⊔ b.H :=
    (sup_eq_of_foldRel hthin hab).symm.trans (reducedVertex_span b)
  -- and their common `H_𝒞` sits inside `H_{c.U}`
  have hCc : classEqSpace inst a.U (reducedVertex a).L ≤ c.H := by
    rw [classEqSpace_eq_of_foldRel hthin hab, classEqSpace_eq_of_foldRel hthin hbc]
    exact classEqSpace_le_eqSpace hthin c.legitB
  -- so they agree modulo `H_{c.U}` too
  have hAB : (reducedVertex a).L ≤ (reducedVertex b).L ⊔ c.H := by
    intro r hr
    obtain ⟨r', hr', y, hy, rfl⟩ := Submodule.mem_sup.1 (h4 ▸ Submodule.mem_sup_left hr)
    have hsum : (r' + y) + r' = y := by
      rw [add_comm r' y, add_assoc, add_self_eq_zero, add_zero]
    refine Submodule.mem_sup.2 ⟨r', hr', y, ?_, rfl⟩
    rw [← hsum]
    refine hCc (diff_mem_classEqSpace hthin hab hr hr' ?_)
    rw [hsum]
    exact Submodule.mem_sup_right hy
  have hBA : (reducedVertex b).L ≤ (reducedVertex a).L ⊔ c.H := by
    intro r' hr'
    obtain ⟨r, hr, y, hy, rfl⟩ := Submodule.mem_sup.1 (h4.symm ▸ Submodule.mem_sup_left hr')
    have hsum : r + (r + y) = y := by
      rw [← add_assoc, add_self_eq_zero, zero_add]
    refine Submodule.mem_sup.2 ⟨r, hr, y, ?_, rfl⟩
    rw [← hsum]
    refine hCc (diff_mem_classEqSpace hthin hab hr hr' ?_)
    rw [hsum]
    exact Submodule.mem_sup_right hy
  have hRc : (reducedVertex a).L ⊔ c.H = (reducedVertex b).L ⊔ c.H :=
    le_antisymm (sup_le hAB le_sup_right) (sup_le hBA le_sup_right)
  have hc : c.L ⊔ c.H = (reducedVertex a).L ⊔ c.H := by
    rw [sup_eq_of_foldRel hthin hbc]
    exact hRc.symm
  exact foldRel_of_span_eq (reducedVertex_span a) hc

/-- **The folding lemma of §4.2, first part.**  Every class has a representative `R` — the reduced
representative — which is `ℓ`-dimensional, as the paper says, and such that membership in the
class is exactly `L' + H_{U'} = R + H_{U'}`. -/
theorem exists_class_representative_of_regular (hthin : inst.PairwiseThin)
    (a : AVertex inst k ell) :
    ∃ R : Submodule F2 (Space ι), Module.finrank F2 R = ell ∧ a.L ⊔ a.H = R ⊔ a.H ∧
      ∀ b : AVertex inst k ell, FoldRel a b ↔ b.L ⊔ b.H = R ⊔ b.H :=
  ⟨(reducedVertex a).L, (reducedVertex a).finrank_L, reducedVertex_span a, fun _ =>
    ⟨fun h => sup_eq_of_foldRel hthin h,
      fun h => foldRel_of_span_eq (reducedVertex_span a) h⟩⟩

end ThreeLin

end UniqueGames.DKKMS
