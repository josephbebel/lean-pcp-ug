import Games.FeigeKilian.McKayWormald.ConfigurationClasses

/-!
# McKay–Wormald: the `l`-switching

The first switching in McKay–Wormald's analysis of configuration classes removes one loop. A
forward `l`-switching at a pairing `p` takes a loop `{a, a'}` at a cell `A` and two single links
`{b, b'}` (cells `B`–`B'`) and `{c, c'}` (cells `C`–`C'`), and replaces them by the pairs
`{a, b}`, `{a', c}` and `{b', c'}`. This file defines the six-point operation
(`mckayWormaldLSwitching`) and the conditions on labels under which it maps the class
`(ℓ, δ, 0)` (`ℓ` loops, `δ` double links, no triple links) to the class `(ℓ - 1, δ, 0)`, and
proves that it is a bijection between forward and reverse switchings.

Write `R = n d - 2ℓ - 4δ` and `R' = n d - 2(ℓ - 1) - 4δ` for the numbers of half-edges in single
links in the two classes. A configuration in `C(ℓ, δ, 0)` has at most `ℓ R²` and at least
`ℓ R² - (8ℓ d R + 3ℓ d² R)` forward switchings; one in `C(ℓ - 1, δ, 0)` has at most `n C(d, 2) R'`
reverse switchings, and at least that number minus an explicit error. Double counting gives the
incidence bounds `mckayWormaldLSwitching_adjacentClass_incidence_le` and `..._incidence_ge` and
the bounds `mckayWormaldLSwitching_adjacentClass_ratio_le` and `..._ratio_ge` on
`|C(ℓ, δ, 0)| / |C(ℓ - 1, δ, 0)|`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The six points used by one labelled McKay–Wormald `l`-switching are distinct. -/
def mckayWormaldSixPointsDistinct {α : Type*}
    (a a' b b' c c' : α) : Prop :=
  a ≠ a' ∧ a ≠ b ∧ a ≠ b' ∧ a ≠ c ∧ a ≠ c' ∧
    a' ≠ b ∧ a' ≠ b' ∧ a' ≠ c ∧ a' ≠ c' ∧
    b ≠ b' ∧ b ≠ c ∧ b ≠ c' ∧ b' ≠ c ∧ b' ≠ c' ∧ c ≠ c'

/-- The five cell labels affected by one loop `l`-switching are distinct. -/
def mckayWormaldFiveCellsDistinct {α : Type*}
    (A B B' C C' : α) : Prop :=
  A ≠ B ∧ A ≠ B' ∧ A ≠ C ∧ A ≠ C' ∧
    B ≠ B' ∧ B ≠ C ∧ B ≠ C' ∧ B' ≠ C ∧ B' ≠ C' ∧ C ≠ C'

/-- The endpoint map after the labelled `l`-switching.

The old pairs are `{a,a'}`, `{b,b'}`, and `{c,c'}`.  The new pairs are
`{a,b}`, `{a',c}`, and `{b',c'}`.
-/
def mckayWormaldLSwitchingMate {α : Type*} [DecidableEq α]
    (p : FinitePairingOn α) (a a' b b' c c' x : α) : α :=
  if x = a then b else
  if x = b then a else
  if x = a' then c else
  if x = c then a' else
  if x = b' then c' else
  if x = c' then b' else
  p.1 x

lemma mckayWormaldSixPointsDistinct_reorder {α : Type*}
    {a a' b b' c c' : α}
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c') :
    mckayWormaldSixPointsDistinct a b a' c b' c' := by
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  constructor
  · exact hab
  constructor
  · exact haa'
  constructor
  · exact hac
  constructor
  · exact hab'
  constructor
  · exact hac'
  constructor
  · exact Ne.symm ha'b
  constructor
  · exact hbc
  constructor
  · exact hbb'
  constructor
  · exact hbc'
  constructor
  · exact ha'c
  constructor
  · exact ha'b'
  constructor
  · exact ha'c'
  constructor
  · exact Ne.symm hb'c
  constructor
  · exact hcc'
  · exact hb'c'

lemma mckayWormaldLSwitchingMate_values {α : Type*} [DecidableEq α]
    (p : FinitePairingOn α) (a a' b b' c c' : α)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c') :
    mckayWormaldLSwitchingMate p a a' b b' c c' a = b ∧
      mckayWormaldLSwitchingMate p a a' b b' c c' b = a ∧
      mckayWormaldLSwitchingMate p a a' b b' c c' a' = c ∧
      mckayWormaldLSwitchingMate p a a' b b' c c' c = a' ∧
      mckayWormaldLSwitchingMate p a a' b b' c c' b' = c' ∧
      mckayWormaldLSwitchingMate p a a' b b' c c' c' = b' := by
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  constructor
  · simp [mckayWormaldLSwitchingMate]
  constructor
  · simp [mckayWormaldLSwitchingMate, Ne.symm hab]
  constructor
  · simp [mckayWormaldLSwitchingMate, Ne.symm haa', ha'b]
  constructor
  · simp [mckayWormaldLSwitchingMate, Ne.symm hac, Ne.symm hbc, Ne.symm ha'c]
  constructor
  · simp [mckayWormaldLSwitchingMate, Ne.symm hab', Ne.symm hbb',
      Ne.symm ha'b', hb'c]
  · simp [mckayWormaldLSwitchingMate, Ne.symm hac', Ne.symm hbc',
      Ne.symm ha'c', Ne.symm hcc', Ne.symm hb'c']

lemma mckayWormaldLSwitchingMate_involutive {α : Type*} [DecidableEq α]
    (p : FinitePairingOn α) (a a' b b' c c' : α)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c') :
    ∀ x, mckayWormaldLSwitchingMate p a a' b b' c c'
      (mckayWormaldLSwitchingMate p a a' b b' c c' x) = x := by
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  have hpa' : p.1 a' = a := by
    have h := p.property.1 a
    rw [hpa] at h
    exact h
  have hpb' : p.1 b' = b := by
    have h := p.property.1 b
    rw [hpb] at h
    exact h
  have hpc' : p.1 c' = c := by
    have h := p.property.1 c
    rw [hpc] at h
    exact h
  have hvalues := mckayWormaldLSwitchingMate_values p a a' b b' c c'
    ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
      hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hvalues with ⟨hqa, hqb, hqa', hqc, hqb', hqc'⟩
  intro x
  by_cases hxa : x = a
  · subst x
    rw [hqa, hqb]
  by_cases hxb : x = b
  · subst x
    rw [hqb, hqa]
  by_cases hxa' : x = a'
  · subst x
    rw [hqa', hqc]
  by_cases hxc : x = c
  · subst x
    rw [hqc, hqa']
  by_cases hxb' : x = b'
  · subst x
    rw [hqb', hqc']
  by_cases hxc' : x = c'
  · subst x
    rw [hqc', hqb']
  have hmx : mckayWormaldLSwitchingMate p a a' b b' c c' x = p.1 x := by
    simp [mckayWormaldLSwitchingMate, hxa, hxb, hxa', hxc, hxb', hxc']
  have hxa_old : p.1 x ≠ a := by
    intro h
    apply hxa'
    calc
      x = p.1 (p.1 x) := (p.property.1 x).symm
      _ = p.1 a := by rw [h]
      _ = a' := hpa
  have hxa_old' : p.1 x ≠ a' := by
    intro h
    apply hxa
    calc
      x = p.1 (p.1 x) := (p.property.1 x).symm
      _ = p.1 a' := by rw [h]
      _ = a := hpa'
  have hxb_old : p.1 x ≠ b := by
    intro h
    apply hxb'
    calc
      x = p.1 (p.1 x) := (p.property.1 x).symm
      _ = p.1 b := by rw [h]
      _ = b' := hpb
  have hxb_old' : p.1 x ≠ b' := by
    intro h
    apply hxb
    calc
      x = p.1 (p.1 x) := (p.property.1 x).symm
      _ = p.1 b' := by rw [h]
      _ = b := hpb'
  have hxc_old : p.1 x ≠ c := by
    intro h
    apply hxc'
    calc
      x = p.1 (p.1 x) := (p.property.1 x).symm
      _ = p.1 c := by rw [h]
      _ = c' := hpc
  have hxc_old' : p.1 x ≠ c' := by
    intro h
    apply hxc
    calc
      x = p.1 (p.1 x) := (p.property.1 x).symm
      _ = p.1 c' := by rw [h]
      _ = c := hpc'
  have hmpx : mckayWormaldLSwitchingMate p a a' b b' c c' (p.1 x) =
      p.1 (p.1 x) := by
    simp [mckayWormaldLSwitchingMate, hxa_old, hxb_old, hxa_old', hxc_old,
      hxb_old', hxc_old']
  calc
    mckayWormaldLSwitchingMate p a a' b b' c c'
        (mckayWormaldLSwitchingMate p a a' b b' c c' x) =
        mckayWormaldLSwitchingMate p a a' b b' c c' (p.1 x) := by rw [hmx]
    _ = p.1 (p.1 x) := hmpx
    _ = x := p.property.1 x

lemma mckayWormaldLSwitchingMate_fixedFree {α : Type*} [DecidableEq α]
    (p : FinitePairingOn α) (a a' b b' c c' : α)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c') :
    ∀ x, mckayWormaldLSwitchingMate p a a' b b' c c' x ≠ x := by
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  have hvalues := mckayWormaldLSwitchingMate_values p a a' b b' c c'
    ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
      hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hvalues with ⟨hqa, hqb, hqa', hqc, hqb', hqc'⟩
  intro x
  by_cases hxa : x = a
  · subst x
    rw [hqa]
    exact Ne.symm hab
  by_cases hxb : x = b
  · subst x
    rw [hqb]
    exact hab
  by_cases hxa' : x = a'
  · subst x
    rw [hqa']
    exact Ne.symm ha'c
  by_cases hxc : x = c
  · subst x
    rw [hqc]
    exact ha'c
  by_cases hxb' : x = b'
  · subst x
    rw [hqb']
    exact Ne.symm hb'c'
  by_cases hxc' : x = c'
  · subst x
    rw [hqc']
    exact hb'c'
  have hrest : mckayWormaldLSwitchingMate p a a' b b' c c' x = p.1 x := by
    simp [mckayWormaldLSwitchingMate, hxa, hxb, hxa', hxc, hxb', hxc']
  rw [hrest]
  exact p.property.2 x

/-- The pairing produced by one valid labelled `l`-switching. -/
def mckayWormaldLSwitching {α : Type*} [DecidableEq α]
    (p : FinitePairingOn α) (a a' b b' c c' : α)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c') :
    FinitePairingOn α :=
  ⟨mckayWormaldLSwitchingMate p a a' b b' c c',
    ⟨mckayWormaldLSwitchingMate_involutive p a a' b b' c c' hpoints hpa hpb hpc,
      mckayWormaldLSwitchingMate_fixedFree p a a' b b' c c' hpoints⟩⟩

lemma mckayWormaldLSwitching_apply {α : Type*} [DecidableEq α]
    (p : FinitePairingOn α) (a a' b b' c c' : α)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c') (x : α) :
    (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc).1 x =
      mckayWormaldLSwitchingMate p a a' b b' c c' x :=
  rfl

lemma mckayWormaldLSwitching_inverse {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hrev : mckayWormaldSixPointsDistinct a b a' c b' c')
    (hqa : (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc).1 a = b)
    (hqa' :
      (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc).1 a' = c)
    (hqb' :
      (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc).1 b' = c') :
    mckayWormaldLSwitching
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc)
        a b a' c b' c' hrev hqa hqa' hqb' = p := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  have hpa' : p.1 a' = a := by
    have h := p.property.1 a
    rw [hpa] at h
    exact h
  have hpb' : p.1 b' = b := by
    have h := p.property.1 b
    rw [hpb] at h
    exact h
  have hpc' : p.1 c' = c := by
    have h := p.property.1 c
    rw [hpc] at h
    exact h
  have hvalues := mckayWormaldLSwitchingMate_values q a b a' c b' c' hrev
  rcases hvalues with ⟨hRa, hRb, hRa', hRc, hRb', hRc'⟩
  apply Subtype.ext
  funext x
  change mckayWormaldLSwitchingMate q a b a' c b' c' x = p.1 x
  by_cases hxa : x = a
  · subst x
    rw [hRa]
    exact hpa.symm
  by_cases hxb : x = b
  · subst x
    rw [hRa']
    exact hpb.symm
  by_cases hxa' : x = a'
  · subst x
    rw [hRb]
    exact hpa'.symm
  by_cases hxc : x = c
  · subst x
    rw [hRb']
    exact hpc.symm
  by_cases hxb' : x = b'
  · subst x
    rw [hRc]
    exact hpb'.symm
  by_cases hxc' : x = c'
  · subst x
    rw [hRc']
    exact hpc'.symm
  have hqxp : q.1 x = p.1 x := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' x = p.1 x
    simp [mckayWormaldLSwitchingMate, hxa, hxb, hxa', hxc, hxb', hxc']
  simp [mckayWormaldLSwitchingMate, hxa, hxb, hxa', hxc, hxb', hxc', hqxp]

lemma mckayWormaldLSwitching_pairingCellMultiplicity_eq_of_sourceCell_untouched
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (u v : Fin n)
    (hu : u ≠ a.1 ∧ u ≠ a'.1 ∧ u ≠ b.1 ∧ u ≠ b'.1 ∧
      u ≠ c.1 ∧ u ≠ c'.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) u v =
      pairingCellMultiplicity p u v := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hu with ⟨hua, hua', hub, hub', huc, huc'⟩
  have hqpoint (i : Fin d) : q.1 (u, i) = p.1 (u, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (u, i) = p.1 (u, i)
    have hia : (u, i) ≠ a := by
      intro h
      apply hua
      exact congrArg Prod.fst h
    have hia' : (u, i) ≠ a' := by
      intro h
      apply hua'
      exact congrArg Prod.fst h
    have hib : (u, i) ≠ b := by
      intro h
      apply hub
      exact congrArg Prod.fst h
    have hib' : (u, i) ≠ b' := by
      intro h
      apply hub'
      exact congrArg Prod.fst h
    have hic : (u, i) ≠ c := by
      intro h
      apply huc
      exact congrArg Prod.fst h
    have hic' : (u, i) ≠ c' := by
      intro h
      apply huc'
      exact congrArg Prod.fst h
    simp [mckayWormaldLSwitchingMate, hia, hib, hia', hic, hib', hic']
  let e : pairingCellFiber q u v ≃ pairingCellFiber p u v :=
    { toFun := fun x =>
        ⟨x.1, by
          rw [← hqpoint x.1]
          exact x.2⟩
      invFun := fun x =>
        ⟨x.1, by
          rw [hqpoint x.1]
          exact x.2⟩
      left_inv := by
        intro x
        rfl
      right_inv := by
        intro x
        rfl }
  change Fintype.card (pairingCellFiber q u v) =
    Fintype.card (pairingCellFiber p u v)
  exact Fintype.card_congr e

lemma mckayWormaldLSwitching_pairingCellMultiplicity_A_to_B {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) a.1 b.1 =
      pairingCellMultiplicity p a.1 b.1 + 1 := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hpa' : p.1 a' = a := by
    have h := p.property.1 a
    rw [hpa] at h
    exact h
  have hqa : q.1 a = b := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' a = b
    simp [mckayWormaldLSwitchingMate]
  have hqa' : q.1 a' = c := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' a' = c
    simp [mckayWormaldLSwitchingMate, Ne.symm haa', ha'b]
  have hqpoint (i : Fin d) (hia : i ≠ a.2) (hia' : i ≠ a'.2) :
      q.1 (a.1, i) = p.1 (a.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (a.1, i) =
      p.1 (a.1, i)
    have hiaPoint : (a.1, i) ≠ a := by
      intro h
      exact hia (congrArg (fun x : Fin n × Fin d => x.2) h)
    have hia'Point : (a.1, i) ≠ a' := by
      intro h
      exact hia' (congrArg (fun x : Fin n × Fin d => x.2) h)
    have hib : (a.1, i) ≠ b := by
      intro h
      apply hAB
      cases h
      rfl
    have hib' : (a.1, i) ≠ b' := by
      intro h
      apply hAB'
      cases h
      rfl
    have hic : (a.1, i) ≠ c := by
      intro h
      apply hAC
      cases h
      rfl
    have hic' : (a.1, i) ≠ c' := by
      intro h
      apply hAC'
      cases h
      rfl
    simp [mckayWormaldLSwitchingMate, hiaPoint, hib, hia'Point, hic, hib',
      hic']
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (a.1, i)).1 = b.1)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (a.1, i)).1 = b.1)
  have hsQ : sQ = insert a.2 sP := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    by_cases hia : i = a.2
    · subst i
      have hqA : q.1 (a.1, a.2) = b := by
        simpa using hqa
      simp [hqA]
    by_cases hia' : i = a'.2
    · subst i
      have hqA' : q.1 (a.1, a'.2) = c := by
        have hrepr : (a.1, a'.2) = a' := by
          apply Prod.ext
          · exact hloop
          · rfl
        rw [hrepr]
        exact hqa'
      have hpA' : (p.1 (a.1, a'.2)).1 ≠ b.1 := by
        have hrepr : (a.1, a'.2) = a' := by
          apply Prod.ext
          · exact hloop
          · rfl
        rw [hrepr, hpa']
        exact hAB
      have hcb : c.1 ≠ b.1 := Ne.symm hBC
      simp [hqA', hpA', hia, hcb]
    · have hq := hqpoint i hia hia'
      simp [hq, hia]
  have hnotmem : a.2 ∉ sP := by
    simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    apply hAB
    have hpaPoint : p.1 (a.1, a.2) = a' := by
      simpa using hpa
    have hpaCell : a'.1 = b.1 := by
      rw [← hpaPoint]
      exact h
    exact hloop.trans hpaCell
  have hcardQ :
      pairingCellMultiplicity q a.1 b.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p a.1 b.1 = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, Finset.card_insert_of_notMem hnotmem, hcardP]

lemma mckayWormaldLSwitching_pairingCellMultiplicity_A_to_C {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) a.1 c.1 =
      pairingCellMultiplicity p a.1 c.1 + 1 := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hpa' : p.1 a' = a := by
    have h := p.property.1 a
    rw [hpa] at h
    exact h
  have hqa : q.1 a = b := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' a = b
    simp [mckayWormaldLSwitchingMate]
  have hqa' : q.1 a' = c := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' a' = c
    simp [mckayWormaldLSwitchingMate, Ne.symm haa', ha'b]
  have hqpoint (i : Fin d) (hia : i ≠ a.2) (hia' : i ≠ a'.2) :
      q.1 (a.1, i) = p.1 (a.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (a.1, i) =
      p.1 (a.1, i)
    have hiaPoint : (a.1, i) ≠ a := by
      intro h
      exact hia (congrArg (fun x : Fin n × Fin d => x.2) h)
    have hia'Point : (a.1, i) ≠ a' := by
      intro h
      exact hia' (congrArg (fun x : Fin n × Fin d => x.2) h)
    have hib : (a.1, i) ≠ b := by
      intro h
      apply hAB
      cases h
      rfl
    have hib' : (a.1, i) ≠ b' := by
      intro h
      apply hAB'
      cases h
      rfl
    have hic : (a.1, i) ≠ c := by
      intro h
      apply hAC
      cases h
      rfl
    have hic' : (a.1, i) ≠ c' := by
      intro h
      apply hAC'
      cases h
      rfl
    simp [mckayWormaldLSwitchingMate, hiaPoint, hib, hia'Point, hic, hib',
      hic']
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (a.1, i)).1 = c.1)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (a.1, i)).1 = c.1)
  have hsQ : sQ = insert a'.2 sP := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    by_cases hia : i = a.2
    · subst i
      have hqA : q.1 (a.1, a.2) = b := by
        simpa using hqa
      have hpA : p.1 (a.1, a.2) = a' := by
        simpa using hpa
      have hne : a.2 ≠ a'.2 := by
        intro h
        apply haa'
        apply Prod.ext
        · exact hloop
        · exact h
      have hA'C : a'.1 ≠ c.1 := by
        intro h
        apply hAC
        exact hloop.trans h
      simp [hqA, hpA, hBC, hA'C, hne]
    by_cases hia' : i = a'.2
    · subst i
      have hqA' : q.1 (a.1, a'.2) = c := by
        have hrepr : (a.1, a'.2) = a' := by
          apply Prod.ext
          · exact hloop
          · rfl
        rw [hrepr]
        exact hqa'
      simp [hqA']
    · have hq := hqpoint i hia hia'
      simp [hq, hia']
  have hnotmem : a'.2 ∉ sP := by
    simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    apply hAC
    have hpaPoint : p.1 (a.1, a'.2) = a := by
      have hrepr : (a.1, a'.2) = a' := by
        apply Prod.ext
        · exact hloop
        · rfl
      rw [hrepr]
      exact hpa'
    have hpaCell : a.1 = c.1 := by
      rw [← hpaPoint]
      exact h
    exact hpaCell
  have hcardQ :
      pairingCellMultiplicity q a.1 c.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p a.1 c.1 = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, Finset.card_insert_of_notMem hnotmem, hcardP]

lemma mckayWormaldLSwitching_pairingCellMultiplicity_A_to_A {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) a.1 a.1 + 2 =
      pairingCellMultiplicity p a.1 a.1 := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hpa' : p.1 a' = a := by
    have h := p.property.1 a
    rw [hpa] at h
    exact h
  have hqa : q.1 a = b := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' a = b
    simp [mckayWormaldLSwitchingMate]
  have hqa' : q.1 a' = c := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' a' = c
    simp [mckayWormaldLSwitchingMate, Ne.symm haa', ha'b]
  have hqpoint (i : Fin d) (hia : i ≠ a.2) (hia' : i ≠ a'.2) :
      q.1 (a.1, i) = p.1 (a.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (a.1, i) =
      p.1 (a.1, i)
    have hiaPoint : (a.1, i) ≠ a := by
      intro h
      exact hia (congrArg (fun x : Fin n × Fin d => x.2) h)
    have hia'Point : (a.1, i) ≠ a' := by
      intro h
      exact hia' (congrArg (fun x : Fin n × Fin d => x.2) h)
    have hib : (a.1, i) ≠ b := by
      intro h
      apply hAB
      cases h
      rfl
    have hib' : (a.1, i) ≠ b' := by
      intro h
      apply hAB'
      cases h
      rfl
    have hic : (a.1, i) ≠ c := by
      intro h
      apply hAC
      cases h
      rfl
    have hic' : (a.1, i) ≠ c' := by
      intro h
      apply hAC'
      cases h
      rfl
    simp [mckayWormaldLSwitchingMate, hiaPoint, hib, hia'Point, hic, hib',
      hic']
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (a.1, i)).1 = a.1)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (a.1, i)).1 = a.1)
  have hsQ : sQ = (sP.erase a.2).erase a'.2 := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hia : i = a.2
    · subst i
      have hqA : q.1 (a.1, a.2) = b := by
        simpa using hqa
      simp [hqA, Ne.symm hAB]
    by_cases hia' : i = a'.2
    · subst i
      have hqA' : q.1 (a.1, a'.2) = c := by
        have hrepr : (a.1, a'.2) = a' := by
          apply Prod.ext
          · exact hloop
          · rfl
        rw [hrepr]
        exact hqa'
      simp [hqA', Ne.symm hAC]
    · have hq := hqpoint i hia hia'
      simp [hq, hia, hia']
  have ha_mem : a.2 ∈ sP := by
    simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpA : p.1 (a.1, a.2) = a' := by
      simpa using hpa
    rw [hpA]
    exact hloop.symm
  have hne : a'.2 ≠ a.2 := by
    intro h
    apply haa'
    apply Prod.ext
    · exact hloop
    · exact h.symm
  have ha'_mem : a'.2 ∈ sP.erase a.2 := by
    rw [Finset.mem_erase]
    constructor
    · exact hne
    · simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpA' : p.1 (a.1, a'.2) = a := by
        have hrepr : (a.1, a'.2) = a' := by
          apply Prod.ext
          · exact hloop
          · rfl
        rw [hrepr]
        exact hpa'
      rw [hpA']
  have hcardQ :
      pairingCellMultiplicity q a.1 a.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p a.1 a.1 = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, hcardP]
  have hcard2 :
      (((sP.erase a.2).erase a'.2).card + 1 = (sP.erase a.2).card) :=
    Finset.card_erase_add_one ha'_mem
  have hcard1 : (sP.erase a.2).card + 1 = sP.card :=
    Finset.card_erase_add_one ha_mem
  omega

lemma mckayWormaldLSwitching_pairingCellMultiplicity_B_to_B' {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) b.1 b'.1 + 1 =
      pairingCellMultiplicity p b.1 b'.1 := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hqb : q.1 b = a := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' b = a
    simp [mckayWormaldLSwitchingMate, Ne.symm hab]
  have hqpoint (i : Fin d) (hib : i ≠ b.2) :
      q.1 (b.1, i) = p.1 (b.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (b.1, i) =
      p.1 (b.1, i)
    have hiaPoint : (b.1, i) ≠ a := by
      intro h
      exact (Ne.symm hAB) (Prod.ext_iff.mp h).1
    have hia'Point : (b.1, i) ≠ a' := by
      intro h
      exact (Ne.symm hAB) ((Prod.ext_iff.mp h).1.trans hloop.symm)
    have hibPoint : (b.1, i) ≠ b := by
      intro h
      exact hib (Prod.ext_iff.mp h).2
    have hib'Point : (b.1, i) ≠ b' := by
      intro h
      exact hBB' (Prod.ext_iff.mp h).1
    have hicPoint : (b.1, i) ≠ c := by
      intro h
      exact hBC (Prod.ext_iff.mp h).1
    have hic'Point : (b.1, i) ≠ c' := by
      intro h
      exact hBC' (Prod.ext_iff.mp h).1
    simp [mckayWormaldLSwitchingMate, hiaPoint, hibPoint, hia'Point,
      hicPoint, hib'Point, hic'Point]
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (b.1, i)).1 = b'.1)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (b.1, i)).1 = b'.1)
  have hsQ : sQ = sP.erase b.2 := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hib : i = b.2
    · subst i
      have hqB : q.1 (b.1, b.2) = a := by
        simpa using hqb
      simp [hqB, hAB']
    · have hq := hqpoint i hib
      simp [hq, hib]
  have hb_mem : b.2 ∈ sP := by
    simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpB : p.1 (b.1, b.2) = b' := by
      simpa using hpb
    rw [hpB]
  have hcardQ :
      pairingCellMultiplicity q b.1 b'.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p b.1 b'.1 = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, hcardP]
  exact Finset.card_erase_add_one hb_mem

lemma mckayWormaldLSwitching_pairingCellMultiplicity_C_to_C' {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) c.1 c'.1 + 1 =
      pairingCellMultiplicity p c.1 c'.1 := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hqc : q.1 c = a' := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' c = a'
    simp [mckayWormaldLSwitchingMate, Ne.symm hac, Ne.symm hbc, Ne.symm ha'c]
  have hqpoint (i : Fin d) (hic : i ≠ c.2) :
      q.1 (c.1, i) = p.1 (c.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (c.1, i) =
      p.1 (c.1, i)
    have hiaPoint : (c.1, i) ≠ a := by
      intro h
      exact (Ne.symm hAC) (Prod.ext_iff.mp h).1
    have hia'Point : (c.1, i) ≠ a' := by
      intro h
      exact (Ne.symm hAC) ((Prod.ext_iff.mp h).1.trans hloop.symm)
    have hibPoint : (c.1, i) ≠ b := by
      intro h
      exact (Ne.symm hBC) (Prod.ext_iff.mp h).1
    have hib'Point : (c.1, i) ≠ b' := by
      intro h
      exact (Ne.symm hB'C) (Prod.ext_iff.mp h).1
    have hicPoint : (c.1, i) ≠ c := by
      intro h
      exact hic (Prod.ext_iff.mp h).2
    have hic'Point : (c.1, i) ≠ c' := by
      intro h
      exact hCC' (Prod.ext_iff.mp h).1
    simp [mckayWormaldLSwitchingMate, hiaPoint, hibPoint, hia'Point,
      hicPoint, hib'Point, hic'Point]
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (c.1, i)).1 = c'.1)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (c.1, i)).1 = c'.1)
  have hsQ : sQ = sP.erase c.2 := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hic : i = c.2
    · subst i
      have hqC : q.1 (c.1, c.2) = a' := by
        simpa using hqc
      have hA'C' : a'.1 ≠ c'.1 := by
        intro h
        apply hAC'
        exact hloop.trans h
      simp [hqC, hA'C']
    · have hq := hqpoint i hic
      simp [hq, hic]
  have hc_mem : c.2 ∈ sP := by
    simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpC : p.1 (c.1, c.2) = c' := by
      simpa using hpc
    rw [hpC]
  have hcardQ :
      pairingCellMultiplicity q c.1 c'.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p c.1 c'.1 = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, hcardP]
  exact Finset.card_erase_add_one hc_mem

lemma mckayWormaldLSwitching_pairingCellMultiplicity_B'_to_C' {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) b'.1 c'.1 =
      pairingCellMultiplicity p b'.1 c'.1 + 1 := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hpb' : p.1 b' = b := by
    have h := p.property.1 b
    rw [hpb] at h
    exact h
  have hqb' : q.1 b' = c' := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' b' = c'
    simp [mckayWormaldLSwitchingMate, Ne.symm hab', Ne.symm hbb',
      Ne.symm ha'b', hb'c]
  have hqpoint (i : Fin d) (hib' : i ≠ b'.2) :
      q.1 (b'.1, i) = p.1 (b'.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (b'.1, i) =
      p.1 (b'.1, i)
    have hiaPoint : (b'.1, i) ≠ a := by
      intro h
      exact (Ne.symm hAB') (Prod.ext_iff.mp h).1
    have hia'Point : (b'.1, i) ≠ a' := by
      intro h
      exact (Ne.symm hAB') ((Prod.ext_iff.mp h).1.trans hloop.symm)
    have hibPoint : (b'.1, i) ≠ b := by
      intro h
      exact (Ne.symm hBB') (Prod.ext_iff.mp h).1
    have hib'Point : (b'.1, i) ≠ b' := by
      intro h
      exact hib' (Prod.ext_iff.mp h).2
    have hicPoint : (b'.1, i) ≠ c := by
      intro h
      exact hB'C (Prod.ext_iff.mp h).1
    have hic'Point : (b'.1, i) ≠ c' := by
      intro h
      exact hB'C' (Prod.ext_iff.mp h).1
    simp [mckayWormaldLSwitchingMate, hiaPoint, hibPoint, hia'Point,
      hicPoint, hib'Point, hic'Point]
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (b'.1, i)).1 = c'.1)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (b'.1, i)).1 = c'.1)
  have hsQ : sQ = insert b'.2 sP := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    by_cases hib' : i = b'.2
    · subst i
      have hqB' : q.1 (b'.1, b'.2) = c' := by
        simpa using hqb'
      simp [hqB']
    · have hq := hqpoint i hib'
      simp [hq, hib']
  have hnotmem : b'.2 ∉ sP := by
    simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    apply hBC'
    have hpb'Point : p.1 (b'.1, b'.2) = b := by
      simpa using hpb'
    have hcell : b.1 = c'.1 := by
      rw [← hpb'Point]
      exact h
    exact hcell
  have hcardQ :
      pairingCellMultiplicity q b'.1 c'.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p b'.1 c'.1 = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, Finset.card_insert_of_notMem hnotmem, hcardP]

lemma mckayWormaldLSwitching_pairingCellMultiplicity_A_eq_of_target_unlisted
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1)
    (v : Fin n) (hvA : v ≠ a.1) (hvB : v ≠ b.1) (hvC : v ≠ c.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) a.1 v =
      pairingCellMultiplicity p a.1 v := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hpa' : p.1 a' = a := by
    have h := p.property.1 a
    rw [hpa] at h
    exact h
  have hqa : q.1 a = b := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' a = b
    simp [mckayWormaldLSwitchingMate]
  have hqa' : q.1 a' = c := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' a' = c
    simp [mckayWormaldLSwitchingMate, Ne.symm haa', ha'b]
  have hqpoint (i : Fin d) (hia : i ≠ a.2) (hia' : i ≠ a'.2) :
      q.1 (a.1, i) = p.1 (a.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (a.1, i) =
      p.1 (a.1, i)
    have hiaPoint : (a.1, i) ≠ a := by
      intro h
      exact hia (congrArg (fun x : Fin n × Fin d => x.2) h)
    have hia'Point : (a.1, i) ≠ a' := by
      intro h
      exact hia' (congrArg (fun x : Fin n × Fin d => x.2) h)
    have hib : (a.1, i) ≠ b := by
      intro h
      apply hAB
      cases h
      rfl
    have hib' : (a.1, i) ≠ b' := by
      intro h
      apply hAB'
      cases h
      rfl
    have hic : (a.1, i) ≠ c := by
      intro h
      apply hAC
      cases h
      rfl
    have hic' : (a.1, i) ≠ c' := by
      intro h
      apply hAC'
      cases h
      rfl
    simp [mckayWormaldLSwitchingMate, hiaPoint, hib, hia'Point, hic, hib',
      hic']
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (a.1, i)).1 = v)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (a.1, i)).1 = v)
  have hsQ : sQ = sP := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hia : i = a.2
    · subst i
      have hqA : q.1 (a.1, a.2) = b := by
        simpa using hqa
      have hpA : p.1 (a.1, a.2) = a' := by
        simpa using hpa
      have hA'v : a'.1 ≠ v := by
        intro h
        apply hvA
        exact (hloop.trans h).symm
      simp [hqA, hpA, Ne.symm hvB, hA'v]
    by_cases hia' : i = a'.2
    · subst i
      have hqA' : q.1 (a.1, a'.2) = c := by
        have hrepr : (a.1, a'.2) = a' := by
          apply Prod.ext
          · exact hloop
          · rfl
        rw [hrepr]
        exact hqa'
      have hpA' : p.1 (a.1, a'.2) = a := by
        have hrepr : (a.1, a'.2) = a' := by
          apply Prod.ext
          · exact hloop
          · rfl
        rw [hrepr, hpa']
      simp [hqA', hpA', Ne.symm hvC, Ne.symm hvA]
    · have hq := hqpoint i hia hia'
      simp [hq]
  have hcardQ :
      pairingCellMultiplicity q a.1 v = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p a.1 v = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, hcardP]

lemma mckayWormaldLSwitching_pairingCellMultiplicity_B_eq_of_target_unlisted
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1)
    (v : Fin n) (hvA : v ≠ a.1) (hvB' : v ≠ b'.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) b.1 v =
      pairingCellMultiplicity p b.1 v := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hqb : q.1 b = a := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' b = a
    simp [mckayWormaldLSwitchingMate, Ne.symm hab]
  have hqpoint (i : Fin d) (hib : i ≠ b.2) :
      q.1 (b.1, i) = p.1 (b.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (b.1, i) =
      p.1 (b.1, i)
    have hiaPoint : (b.1, i) ≠ a := by
      intro h
      exact (Ne.symm hAB) (Prod.ext_iff.mp h).1
    have hia'Point : (b.1, i) ≠ a' := by
      intro h
      exact (Ne.symm hAB) ((Prod.ext_iff.mp h).1.trans hloop.symm)
    have hibPoint : (b.1, i) ≠ b := by
      intro h
      exact hib (Prod.ext_iff.mp h).2
    have hib'Point : (b.1, i) ≠ b' := by
      intro h
      exact hBB' (Prod.ext_iff.mp h).1
    have hicPoint : (b.1, i) ≠ c := by
      intro h
      exact hBC (Prod.ext_iff.mp h).1
    have hic'Point : (b.1, i) ≠ c' := by
      intro h
      exact hBC' (Prod.ext_iff.mp h).1
    simp [mckayWormaldLSwitchingMate, hiaPoint, hibPoint, hia'Point,
      hicPoint, hib'Point, hic'Point]
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (b.1, i)).1 = v)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (b.1, i)).1 = v)
  have hsQ : sQ = sP := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hib : i = b.2
    · subst i
      have hqB : q.1 (b.1, b.2) = a := by
        simpa using hqb
      have hpB : p.1 (b.1, b.2) = b' := by
        simpa using hpb
      simp [hqB, hpB, Ne.symm hvA, Ne.symm hvB']
    · have hq := hqpoint i hib
      simp [hq]
  have hcardQ :
      pairingCellMultiplicity q b.1 v = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p b.1 v = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, hcardP]

lemma mckayWormaldLSwitching_pairingCellMultiplicity_B'_eq_of_target_unlisted
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1)
    (v : Fin n) (hvB : v ≠ b.1) (hvC' : v ≠ c'.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) b'.1 v =
      pairingCellMultiplicity p b'.1 v := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hpb' : p.1 b' = b := by
    have h := p.property.1 b
    rw [hpb] at h
    exact h
  have hqb' : q.1 b' = c' := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' b' = c'
    simp [mckayWormaldLSwitchingMate, Ne.symm hab', Ne.symm hbb',
      Ne.symm ha'b', hb'c]
  have hqpoint (i : Fin d) (hib' : i ≠ b'.2) :
      q.1 (b'.1, i) = p.1 (b'.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (b'.1, i) =
      p.1 (b'.1, i)
    have hiaPoint : (b'.1, i) ≠ a := by
      intro h
      exact (Ne.symm hAB') (Prod.ext_iff.mp h).1
    have hia'Point : (b'.1, i) ≠ a' := by
      intro h
      exact (Ne.symm hAB') ((Prod.ext_iff.mp h).1.trans hloop.symm)
    have hibPoint : (b'.1, i) ≠ b := by
      intro h
      exact (Ne.symm hBB') (Prod.ext_iff.mp h).1
    have hib'Point : (b'.1, i) ≠ b' := by
      intro h
      exact hib' (Prod.ext_iff.mp h).2
    have hicPoint : (b'.1, i) ≠ c := by
      intro h
      exact hB'C (Prod.ext_iff.mp h).1
    have hic'Point : (b'.1, i) ≠ c' := by
      intro h
      exact hB'C' (Prod.ext_iff.mp h).1
    simp [mckayWormaldLSwitchingMate, hiaPoint, hibPoint, hia'Point,
      hicPoint, hib'Point, hic'Point]
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (b'.1, i)).1 = v)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (b'.1, i)).1 = v)
  have hsQ : sQ = sP := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hib' : i = b'.2
    · subst i
      have hqB' : q.1 (b'.1, b'.2) = c' := by
        simpa using hqb'
      have hpB' : p.1 (b'.1, b'.2) = b := by
        simpa using hpb'
      simp [hqB', hpB', Ne.symm hvB, Ne.symm hvC']
    · have hq := hqpoint i hib'
      simp [hq]
  have hcardQ :
      pairingCellMultiplicity q b'.1 v = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p b'.1 v = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, hcardP]

lemma mckayWormaldLSwitching_pairingCellMultiplicity_C_eq_of_target_unlisted
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1)
    (v : Fin n) (hvA : v ≠ a.1) (hvC' : v ≠ c'.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) c.1 v =
      pairingCellMultiplicity p c.1 v := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hqc : q.1 c = a' := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' c = a'
    simp [mckayWormaldLSwitchingMate, Ne.symm hac, Ne.symm hbc, Ne.symm ha'c]
  have hqpoint (i : Fin d) (hic : i ≠ c.2) :
      q.1 (c.1, i) = p.1 (c.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (c.1, i) =
      p.1 (c.1, i)
    have hiaPoint : (c.1, i) ≠ a := by
      intro h
      exact (Ne.symm hAC) (Prod.ext_iff.mp h).1
    have hia'Point : (c.1, i) ≠ a' := by
      intro h
      exact (Ne.symm hAC) ((Prod.ext_iff.mp h).1.trans hloop.symm)
    have hibPoint : (c.1, i) ≠ b := by
      intro h
      exact (Ne.symm hBC) (Prod.ext_iff.mp h).1
    have hib'Point : (c.1, i) ≠ b' := by
      intro h
      exact (Ne.symm hB'C) (Prod.ext_iff.mp h).1
    have hicPoint : (c.1, i) ≠ c := by
      intro h
      exact hic (Prod.ext_iff.mp h).2
    have hic'Point : (c.1, i) ≠ c' := by
      intro h
      exact hCC' (Prod.ext_iff.mp h).1
    simp [mckayWormaldLSwitchingMate, hiaPoint, hibPoint, hia'Point,
      hicPoint, hib'Point, hic'Point]
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (c.1, i)).1 = v)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (c.1, i)).1 = v)
  have hsQ : sQ = sP := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hic : i = c.2
    · subst i
      have hqC : q.1 (c.1, c.2) = a' := by
        simpa using hqc
      have hpC : p.1 (c.1, c.2) = c' := by
        simpa using hpc
      have hA'v : a'.1 ≠ v := by
        intro h
        apply hvA
        exact (hloop.trans h).symm
      simp [hqC, hpC, hA'v, Ne.symm hvC']
    · have hq := hqpoint i hic
      simp [hq]
  have hcardQ :
      pairingCellMultiplicity q c.1 v = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p c.1 v = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, hcardP]

lemma mckayWormaldLSwitching_pairingCellMultiplicity_C'_eq_of_target_unlisted
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1)
    (v : Fin n) (hvB' : v ≠ b'.1) (hvC : v ≠ c.1) :
    pairingCellMultiplicity
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) c'.1 v =
      pairingCellMultiplicity p c'.1 v := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hpc' : p.1 c' = c := by
    have h := p.property.1 c
    rw [hpc] at h
    exact h
  have hqc' : q.1 c' = b' := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' c' = b'
    simp [mckayWormaldLSwitchingMate, Ne.symm hac', Ne.symm hbc',
      Ne.symm ha'c', Ne.symm hcc', Ne.symm hb'c']
  have hqpoint (i : Fin d) (hic' : i ≠ c'.2) :
      q.1 (c'.1, i) = p.1 (c'.1, i) := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' (c'.1, i) =
      p.1 (c'.1, i)
    have hiaPoint : (c'.1, i) ≠ a := by
      intro h
      exact (Ne.symm hAC') (Prod.ext_iff.mp h).1
    have hia'Point : (c'.1, i) ≠ a' := by
      intro h
      exact (Ne.symm hAC') ((Prod.ext_iff.mp h).1.trans hloop.symm)
    have hibPoint : (c'.1, i) ≠ b := by
      intro h
      exact (Ne.symm hBC') (Prod.ext_iff.mp h).1
    have hib'Point : (c'.1, i) ≠ b' := by
      intro h
      exact (Ne.symm hB'C') (Prod.ext_iff.mp h).1
    have hicPoint : (c'.1, i) ≠ c := by
      intro h
      exact (Ne.symm hCC') (Prod.ext_iff.mp h).1
    have hic'Point : (c'.1, i) ≠ c' := by
      intro h
      exact hic' (Prod.ext_iff.mp h).2
    simp [mckayWormaldLSwitchingMate, hiaPoint, hibPoint, hia'Point,
      hicPoint, hib'Point, hic'Point]
  let sQ := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (c'.1, i)).1 = v)
  let sP := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (p.1 (c'.1, i)).1 = v)
  have hsQ : sQ = sP := by
    ext i
    simp only [sQ, sP, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hic' : i = c'.2
    · subst i
      have hqC' : q.1 (c'.1, c'.2) = b' := by
        simpa using hqc'
      have hpC' : p.1 (c'.1, c'.2) = c := by
        simpa using hpc'
      simp [hqC', hpC', Ne.symm hvB', Ne.symm hvC]
    · have hq := hqpoint i hic'
      simp [hq]
  have hcardQ :
      pairingCellMultiplicity q c'.1 v = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  have hcardP :
      pairingCellMultiplicity p c'.1 v = sP.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sP]
    exact Fintype.card_subtype _
  rw [hcardQ, hsQ, hcardP]

lemma mckayWormaldLSwitching_doubleLinkFinset_eq
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1)
    (hAB0 : pairingCellMultiplicity p a.1 b.1 = 0)
    (hAC0 : pairingCellMultiplicity p a.1 c.1 = 0)
    (hBB'1 : pairingCellMultiplicity p b.1 b'.1 = 1)
    (hCC'1 : pairingCellMultiplicity p c.1 c'.1 = 1)
    (hB'C'0 : pairingCellMultiplicity p b'.1 c'.1 = 0) :
    mckayWormaldDoubleLinkFinset
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) =
      mckayWormaldDoubleLinkFinset p := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hcells' : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1 :=
    ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C, hB'C', hCC'⟩
  have hABq :
      pairingCellMultiplicity q a.1 b.1 =
        pairingCellMultiplicity p a.1 b.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_to_B
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hACq :
      pairingCellMultiplicity q a.1 c.1 =
        pairingCellMultiplicity p a.1 c.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_to_C
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hBB'q :
      pairingCellMultiplicity q b.1 b'.1 + 1 =
        pairingCellMultiplicity p b.1 b'.1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B_to_B'
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hCC'q :
      pairingCellMultiplicity q c.1 c'.1 + 1 =
        pairingCellMultiplicity p c.1 c'.1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_C_to_C'
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hB'C'q :
      pairingCellMultiplicity q b'.1 c'.1 =
        pairingCellMultiplicity p b'.1 c'.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B'_to_C'
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hABq1 : pairingCellMultiplicity q a.1 b.1 = 1 := by
    rw [hABq, hAB0]
  have hACq1 : pairingCellMultiplicity q a.1 c.1 = 1 := by
    rw [hACq, hAC0]
  have hBB'q0 : pairingCellMultiplicity q b.1 b'.1 = 0 := by
    omega
  have hCC'q0 : pairingCellMultiplicity q c.1 c'.1 = 0 := by
    omega
  have hB'C'q1 : pairingCellMultiplicity q b'.1 c'.1 = 1 := by
    rw [hB'C'q, hB'C'0]
  have hBAq1 : pairingCellMultiplicity q b.1 a.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q b.1 a.1, hABq1]
  have hBAp0 : pairingCellMultiplicity p b.1 a.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm p b.1 a.1, hAB0]
  have hCAq1 : pairingCellMultiplicity q c.1 a.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q c.1 a.1, hACq1]
  have hCAp0 : pairingCellMultiplicity p c.1 a.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm p c.1 a.1, hAC0]
  have hB'Bq0 : pairingCellMultiplicity q b'.1 b.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q b'.1 b.1, hBB'q0]
  have hB'Bp1 : pairingCellMultiplicity p b'.1 b.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm p b'.1 b.1, hBB'1]
  have hC'Cq0 : pairingCellMultiplicity q c'.1 c.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q c'.1 c.1, hCC'q0]
  have hC'Cp1 : pairingCellMultiplicity p c'.1 c.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm p c'.1 c.1, hCC'1]
  have hC'B'q1 : pairingCellMultiplicity q c'.1 b'.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q c'.1 b'.1, hB'C'q1]
  have hC'B'p0 : pairingCellMultiplicity p c'.1 b'.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm p c'.1 b'.1, hB'C'0]
  have hA (v : Fin n) (hvA : v ≠ a.1) (hvB : v ≠ b.1) (hvC : v ≠ c.1) :
      pairingCellMultiplicity q a.1 v = pairingCellMultiplicity p a.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvA hvB hvC)
  have hB (v : Fin n) (hvA : v ≠ a.1) (hvB' : v ≠ b'.1) :
      pairingCellMultiplicity q b.1 v = pairingCellMultiplicity p b.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvA hvB')
  have hB' (v : Fin n) (hvB : v ≠ b.1) (hvC' : v ≠ c'.1) :
      pairingCellMultiplicity q b'.1 v = pairingCellMultiplicity p b'.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B'_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvB hvC')
  have hC (v : Fin n) (hvA : v ≠ a.1) (hvC' : v ≠ c'.1) :
      pairingCellMultiplicity q c.1 v = pairingCellMultiplicity p c.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_C_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvA hvC')
  have hC' (v : Fin n) (hvB' : v ≠ b'.1) (hvC : v ≠ c.1) :
      pairingCellMultiplicity q c'.1 v = pairingCellMultiplicity p c'.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_C'_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvB' hvC)
  have hU (u v : Fin n)
      (huA : u ≠ a.1) (huA' : u ≠ a'.1) (huB : u ≠ b.1)
      (huB' : u ≠ b'.1) (huC : u ≠ c.1) (huC' : u ≠ c'.1) :
      pairingCellMultiplicity q u v = pairingCellMultiplicity p u v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_eq_of_sourceCell_untouched
        p a a' b b' c c' hpoints hpa hpb hpc u v
        ⟨huA, huA', huB, huB', huC, huC'⟩)
  ext uv
  rcases uv with ⟨u, v⟩
  simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]
  change (u < v ∧ pairingCellMultiplicity q u v = 2) ↔
    (u < v ∧ pairingCellMultiplicity p u v = 2)
  by_cases huA : u = a.1
  · subst u
    by_cases hvA : v = a.1
    · subst v
      simp
    by_cases hvB : v = b.1
    · subst v
      simp [hABq1, hAB0]
    by_cases hvC : v = c.1
    · subst v
      simp [hACq1, hAC0]
    · have h := hA v hvA hvB hvC
      simp [h]
  by_cases huB : u = b.1
  · subst u
    by_cases hvA : v = a.1
    · subst v
      simp [hBAq1, hBAp0]
    by_cases hvB' : v = b'.1
    · subst v
      simp [hBB'q0, hBB'1]
    · have h := hB v hvA hvB'
      simp [h]
  by_cases huB' : u = b'.1
  · subst u
    by_cases hvB : v = b.1
    · subst v
      simp [hB'Bq0, hB'Bp1]
    by_cases hvC' : v = c'.1
    · subst v
      simp [hB'C'q1, hB'C'0]
    · have h := hB' v hvB hvC'
      simp [h]
  by_cases huC : u = c.1
  · subst u
    by_cases hvA : v = a.1
    · subst v
      simp [hCAq1, hCAp0]
    by_cases hvC' : v = c'.1
    · subst v
      simp [hCC'q0, hCC'1]
    · have h := hC v hvA hvC'
      simp [h]
  by_cases huC' : u = c'.1
  · subst u
    by_cases hvB' : v = b'.1
    · subst v
      simp [hC'B'q1, hC'B'p0]
    by_cases hvC : v = c.1
    · subst v
      simp [hC'Cq0, hC'Cp1]
    · have h := hC' v hvB' hvC
      simp [h]
  have huA' : u ≠ a'.1 := by
    intro h
    apply huA
    exact h.trans hloop.symm
  have h := hU u v huA huA' huB huB' huC huC'
  simp [h]

lemma mckayWormaldLSwitching_tripleLinkFinset_eq
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1)
    (hAB0 : pairingCellMultiplicity p a.1 b.1 = 0)
    (hAC0 : pairingCellMultiplicity p a.1 c.1 = 0)
    (hBB'1 : pairingCellMultiplicity p b.1 b'.1 = 1)
    (hCC'1 : pairingCellMultiplicity p c.1 c'.1 = 1)
    (hB'C'0 : pairingCellMultiplicity p b'.1 c'.1 = 0) :
    mckayWormaldTripleLinkFinset
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) =
      mckayWormaldTripleLinkFinset p := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hcells' : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1 :=
    ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C, hB'C', hCC'⟩
  have hABq :
      pairingCellMultiplicity q a.1 b.1 =
        pairingCellMultiplicity p a.1 b.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_to_B
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hACq :
      pairingCellMultiplicity q a.1 c.1 =
        pairingCellMultiplicity p a.1 c.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_to_C
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hBB'q :
      pairingCellMultiplicity q b.1 b'.1 + 1 =
        pairingCellMultiplicity p b.1 b'.1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B_to_B'
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hCC'q :
      pairingCellMultiplicity q c.1 c'.1 + 1 =
        pairingCellMultiplicity p c.1 c'.1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_C_to_C'
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hB'C'q :
      pairingCellMultiplicity q b'.1 c'.1 =
        pairingCellMultiplicity p b'.1 c'.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B'_to_C'
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hABq1 : pairingCellMultiplicity q a.1 b.1 = 1 := by
    rw [hABq, hAB0]
  have hACq1 : pairingCellMultiplicity q a.1 c.1 = 1 := by
    rw [hACq, hAC0]
  have hBB'q0 : pairingCellMultiplicity q b.1 b'.1 = 0 := by
    omega
  have hCC'q0 : pairingCellMultiplicity q c.1 c'.1 = 0 := by
    omega
  have hB'C'q1 : pairingCellMultiplicity q b'.1 c'.1 = 1 := by
    rw [hB'C'q, hB'C'0]
  have hBAq1 : pairingCellMultiplicity q b.1 a.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q b.1 a.1, hABq1]
  have hBAp0 : pairingCellMultiplicity p b.1 a.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm p b.1 a.1, hAB0]
  have hCAq1 : pairingCellMultiplicity q c.1 a.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q c.1 a.1, hACq1]
  have hCAp0 : pairingCellMultiplicity p c.1 a.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm p c.1 a.1, hAC0]
  have hB'Bq0 : pairingCellMultiplicity q b'.1 b.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q b'.1 b.1, hBB'q0]
  have hB'Bp1 : pairingCellMultiplicity p b'.1 b.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm p b'.1 b.1, hBB'1]
  have hC'Cq0 : pairingCellMultiplicity q c'.1 c.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q c'.1 c.1, hCC'q0]
  have hC'Cp1 : pairingCellMultiplicity p c'.1 c.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm p c'.1 c.1, hCC'1]
  have hC'B'q1 : pairingCellMultiplicity q c'.1 b'.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q c'.1 b'.1, hB'C'q1]
  have hC'B'p0 : pairingCellMultiplicity p c'.1 b'.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm p c'.1 b'.1, hB'C'0]
  have hA (v : Fin n) (hvA : v ≠ a.1) (hvB : v ≠ b.1) (hvC : v ≠ c.1) :
      pairingCellMultiplicity q a.1 v = pairingCellMultiplicity p a.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvA hvB hvC)
  have hB (v : Fin n) (hvA : v ≠ a.1) (hvB' : v ≠ b'.1) :
      pairingCellMultiplicity q b.1 v = pairingCellMultiplicity p b.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvA hvB')
  have hB' (v : Fin n) (hvB : v ≠ b.1) (hvC' : v ≠ c'.1) :
      pairingCellMultiplicity q b'.1 v = pairingCellMultiplicity p b'.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B'_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvB hvC')
  have hC (v : Fin n) (hvA : v ≠ a.1) (hvC' : v ≠ c'.1) :
      pairingCellMultiplicity q c.1 v = pairingCellMultiplicity p c.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_C_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvA hvC')
  have hC' (v : Fin n) (hvB' : v ≠ b'.1) (hvC : v ≠ c.1) :
      pairingCellMultiplicity q c'.1 v = pairingCellMultiplicity p c'.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_C'_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvB' hvC)
  have hU (u v : Fin n)
      (huA : u ≠ a.1) (huA' : u ≠ a'.1) (huB : u ≠ b.1)
      (huB' : u ≠ b'.1) (huC : u ≠ c.1) (huC' : u ≠ c'.1) :
      pairingCellMultiplicity q u v = pairingCellMultiplicity p u v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_eq_of_sourceCell_untouched
        p a a' b b' c c' hpoints hpa hpb hpc u v
        ⟨huA, huA', huB, huB', huC, huC'⟩)
  ext uv
  rcases uv with ⟨u, v⟩
  simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]
  change (u < v ∧ pairingCellMultiplicity q u v = 3) ↔
    (u < v ∧ pairingCellMultiplicity p u v = 3)
  by_cases huA : u = a.1
  · subst u
    by_cases hvA : v = a.1
    · subst v
      simp
    by_cases hvB : v = b.1
    · subst v
      simp [hABq1, hAB0]
    by_cases hvC : v = c.1
    · subst v
      simp [hACq1, hAC0]
    · have h := hA v hvA hvB hvC
      simp [h]
  by_cases huB : u = b.1
  · subst u
    by_cases hvA : v = a.1
    · subst v
      simp [hBAq1, hBAp0]
    by_cases hvB' : v = b'.1
    · subst v
      simp [hBB'q0, hBB'1]
    · have h := hB v hvA hvB'
      simp [h]
  by_cases huB' : u = b'.1
  · subst u
    by_cases hvB : v = b.1
    · subst v
      simp [hB'Bq0, hB'Bp1]
    by_cases hvC' : v = c'.1
    · subst v
      simp [hB'C'q1, hB'C'0]
    · have h := hB' v hvB hvC'
      simp [h]
  by_cases huC : u = c.1
  · subst u
    by_cases hvA : v = a.1
    · subst v
      simp [hCAq1, hCAp0]
    by_cases hvC' : v = c'.1
    · subst v
      simp [hCC'q0, hCC'1]
    · have h := hC v hvA hvC'
      simp [h]
  by_cases huC' : u = c'.1
  · subst u
    by_cases hvB' : v = b'.1
    · subst v
      simp [hC'B'q1, hC'B'p0]
    by_cases hvC : v = c.1
    · subst v
      simp [hC'Cq0, hC'Cp1]
    · have h := hC' v hvB' hvC
      simp [h]
  have huA' : u ≠ a'.1 := by
    intro h
    apply huA
    exact h.trans hloop.symm
  have h := hU u v huA huA' huB huB' huC huC'
  simp [h]

lemma mckayWormaldLSwitching_linkCounts_eq
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1)
    (hAB0 : pairingCellMultiplicity p a.1 b.1 = 0)
    (hAC0 : pairingCellMultiplicity p a.1 c.1 = 0)
    (hBB'1 : pairingCellMultiplicity p b.1 b'.1 = 1)
    (hCC'1 : pairingCellMultiplicity p c.1 c'.1 = 1)
    (hB'C'0 : pairingCellMultiplicity p b'.1 c'.1 = 0) :
    mckayWormaldDoubleLinkCount
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) =
      mckayWormaldDoubleLinkCount p ∧
    mckayWormaldTripleLinkCount
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) =
      mckayWormaldTripleLinkCount p := by
  constructor
  · unfold mckayWormaldDoubleLinkCount
    rw [mckayWormaldLSwitching_doubleLinkFinset_eq p a a' b b' c c'
      hpoints hpa hpb hpc hloop hcells hAB0 hAC0 hBB'1 hCC'1 hB'C'0]
  · unfold mckayWormaldTripleLinkCount
    rw [mckayWormaldLSwitching_tripleLinkFinset_eq p a a' b b' c c'
      hpoints hpa hpb hpc hloop hcells hAB0 hAC0 hBB'1 hCC'1 hB'C'0]

lemma mckayWormaldLSwitching_truncated
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (hp : mckayWormaldTruncated p)
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1)
    (hcells : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1)
    (hAB0 : pairingCellMultiplicity p a.1 b.1 = 0)
    (hAC0 : pairingCellMultiplicity p a.1 c.1 = 0)
    (hBB'1 : pairingCellMultiplicity p b.1 b'.1 = 1)
    (hCC'1 : pairingCellMultiplicity p c.1 c'.1 = 1)
    (hB'C'0 : pairingCellMultiplicity p b'.1 c'.1 = 0) :
    mckayWormaldTruncated
      (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  have hcells' : mckayWormaldFiveCellsDistinct a.1 b.1 b'.1 c.1 c'.1 :=
    ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C, hB'C', hCC'⟩
  have hAAq :
      pairingCellMultiplicity q a.1 a.1 + 2 =
        pairingCellMultiplicity p a.1 a.1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_to_A
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hABq :
      pairingCellMultiplicity q a.1 b.1 =
        pairingCellMultiplicity p a.1 b.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_to_B
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hACq :
      pairingCellMultiplicity q a.1 c.1 =
        pairingCellMultiplicity p a.1 c.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_to_C
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hBB'q :
      pairingCellMultiplicity q b.1 b'.1 + 1 =
        pairingCellMultiplicity p b.1 b'.1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B_to_B'
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hCC'q :
      pairingCellMultiplicity q c.1 c'.1 + 1 =
        pairingCellMultiplicity p c.1 c'.1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_C_to_C'
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hB'C'q :
      pairingCellMultiplicity q b'.1 c'.1 =
        pairingCellMultiplicity p b'.1 c'.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B'_to_C'
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells')
  have hABq1 : pairingCellMultiplicity q a.1 b.1 = 1 := by
    rw [hABq, hAB0]
  have hACq1 : pairingCellMultiplicity q a.1 c.1 = 1 := by
    rw [hACq, hAC0]
  have hBB'q0 : pairingCellMultiplicity q b.1 b'.1 = 0 := by
    omega
  have hCC'q0 : pairingCellMultiplicity q c.1 c'.1 = 0 := by
    omega
  have hB'C'q1 : pairingCellMultiplicity q b'.1 c'.1 = 1 := by
    rw [hB'C'q, hB'C'0]
  have hBAq1 : pairingCellMultiplicity q b.1 a.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q b.1 a.1, hABq1]
  have hCAq1 : pairingCellMultiplicity q c.1 a.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q c.1 a.1, hACq1]
  have hB'Bq0 : pairingCellMultiplicity q b'.1 b.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q b'.1 b.1, hBB'q0]
  have hC'Cq0 : pairingCellMultiplicity q c'.1 c.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q c'.1 c.1, hCC'q0]
  have hC'B'q1 : pairingCellMultiplicity q c'.1 b'.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q c'.1 b'.1, hB'C'q1]
  have hA (v : Fin n) (hvA : v ≠ a.1) (hvB : v ≠ b.1) (hvC : v ≠ c.1) :
      pairingCellMultiplicity q a.1 v = pairingCellMultiplicity p a.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvA hvB hvC)
  have hB (v : Fin n) (hvA : v ≠ a.1) (hvB' : v ≠ b'.1) :
      pairingCellMultiplicity q b.1 v = pairingCellMultiplicity p b.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvA hvB')
  have hB' (v : Fin n) (hvB : v ≠ b.1) (hvC' : v ≠ c'.1) :
      pairingCellMultiplicity q b'.1 v = pairingCellMultiplicity p b'.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B'_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvB hvC')
  have hC (v : Fin n) (hvA : v ≠ a.1) (hvC' : v ≠ c'.1) :
      pairingCellMultiplicity q c.1 v = pairingCellMultiplicity p c.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_C_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvA hvC')
  have hC' (v : Fin n) (hvB' : v ≠ b'.1) (hvC : v ≠ c.1) :
      pairingCellMultiplicity q c'.1 v = pairingCellMultiplicity p c'.1 v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_C'_eq_of_target_unlisted
        p a a' b b' c c' hpoints hpa hpb hpc hloop hcells' v hvB' hvC)
  have hU (u v : Fin n)
      (huA : u ≠ a.1) (huA' : u ≠ a'.1) (huB : u ≠ b.1)
      (huB' : u ≠ b'.1) (huC : u ≠ c.1) (huC' : u ≠ c'.1) :
      pairingCellMultiplicity q u v = pairingCellMultiplicity p u v := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_eq_of_sourceCell_untouched
        p a a' b b' c c' hpoints hpa hpb hpc u v
        ⟨huA, huA', huB, huB', huC, huC'⟩)
  have hdiag : ∀ u : Fin n, pairingCellMultiplicity q u u ≤ 2 := by
    intro u
    by_cases huA : u = a.1
    · subst u
      have hpA := hp.1 a.1
      omega
    by_cases huB : u = b.1
    · subst u
      have h := hB b.1 (Ne.symm hAB) hBB'
      rw [h]
      exact hp.1 b.1
    by_cases huB' : u = b'.1
    · subst u
      have h := hB' b'.1 (Ne.symm hBB') hB'C'
      rw [h]
      exact hp.1 b'.1
    by_cases huC : u = c.1
    · subst u
      have h := hC c.1 (Ne.symm hAC) hCC'
      rw [h]
      exact hp.1 c.1
    by_cases huC' : u = c'.1
    · subst u
      have h := hC' c'.1 (Ne.symm hB'C') (Ne.symm hCC')
      rw [h]
      exact hp.1 c'.1
    have huA' : u ≠ a'.1 := by
      intro h
      apply huA
      exact h.trans hloop.symm
    have h := hU u u huA huA' huB huB' huC huC'
    rw [h]
    exact hp.1 u
  have hdistinct : ∀ u v : Fin n, u < v →
      pairingCellMultiplicity q u v ≤ 3 := by
    intro u v huv
    by_cases huA : u = a.1
    · subst u
      by_cases hvA : v = a.1
      · subst v
        omega
      by_cases hvB : v = b.1
      · subst v
        rw [hABq1]
        omega
      by_cases hvC : v = c.1
      · subst v
        rw [hACq1]
        omega
      have h := hA v hvA hvB hvC
      rw [h]
      exact hp.2 a.1 v huv
    by_cases huB : u = b.1
    · subst u
      by_cases hvA : v = a.1
      · subst v
        rw [hBAq1]
        omega
      by_cases hvB' : v = b'.1
      · subst v
        rw [hBB'q0]
        omega
      have h := hB v hvA hvB'
      rw [h]
      exact hp.2 b.1 v huv
    by_cases huB' : u = b'.1
    · subst u
      by_cases hvB : v = b.1
      · subst v
        rw [hB'Bq0]
        omega
      by_cases hvC' : v = c'.1
      · subst v
        rw [hB'C'q1]
        omega
      have h := hB' v hvB hvC'
      rw [h]
      exact hp.2 b'.1 v huv
    by_cases huC : u = c.1
    · subst u
      by_cases hvA : v = a.1
      · subst v
        rw [hCAq1]
        omega
      by_cases hvC' : v = c'.1
      · subst v
        rw [hCC'q0]
        omega
      have h := hC v hvA hvC'
      rw [h]
      exact hp.2 c.1 v huv
    by_cases huC' : u = c'.1
    · subst u
      by_cases hvB' : v = b'.1
      · subst v
        rw [hC'B'q1]
        omega
      by_cases hvC : v = c.1
      · subst v
        rw [hC'Cq0]
        omega
      have h := hC' v hvB' hvC
      rw [h]
      exact hp.2 c'.1 v huv
    have huA' : u ≠ a'.1 := by
      intro h
      apply huA
      exact h.trans hloop.symm
    have h := hU u v huA huA' huB huB' huC huC'
    rw [h]
    exact hp.2 u v huv
  unfold mckayWormaldTruncated
  exact ⟨hdiag, hdistinct⟩

/-- The six half-edges `a, a', b, b', c, c'` labelling one `l`-switching. -/
structure mckayWormaldLSwitchingLabel (n d : ℕ) where
  a : Fin n × Fin d
  a' : Fin n × Fin d
  b : Fin n × Fin d
  b' : Fin n × Fin d
  c : Fin n × Fin d
  c' : Fin n × Fin d
deriving DecidableEq

noncomputable instance mckayWormaldLSwitchingLabelFinite (n d : ℕ) :
    Finite (mckayWormaldLSwitchingLabel n d) :=
  Finite.of_injective
    (fun x => (x.a, x.a', x.b, x.b', x.c, x.c'))
    (by
      intro x y h
      cases x
      cases y
      simp_all)

noncomputable instance mckayWormaldLSwitchingLabelFintype (n d : ℕ) :
    Fintype (mckayWormaldLSwitchingLabel n d) :=
  Fintype.ofFinite _

/-- `x` is a valid forward `l`-switching at `p`: the six points are distinct, `p` pairs `a–a'`
(a loop in cell `A`, `a < a'`), `b–b'` and `c–c'`, the five cells `A, B, B', C, C'` are distinct,
`B–B'` and `C–C'` carry one link each, and `A–B`, `A–C`, `B'–C'` carry none. -/
def mckayWormaldLSwitchingForwardPredicate
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldLSwitchingLabel n d) : Prop :=
  mckayWormaldSixPointsDistinct x.a x.a' x.b x.b' x.c x.c' ∧
  p.1 x.a = x.a' ∧ p.1 x.b = x.b' ∧ p.1 x.c = x.c' ∧
  x.a.1 = x.a'.1 ∧ x.a < x.a' ∧
  x.b.1 ≠ x.b'.1 ∧ x.c.1 ≠ x.c'.1 ∧
  x.a.1 ≠ x.b.1 ∧ x.a'.1 ≠ x.c.1 ∧ x.b'.1 ≠ x.c'.1 ∧
  mckayWormaldFiveCellsDistinct x.a.1 x.b.1 x.b'.1 x.c.1 x.c'.1 ∧
  pairingCellMultiplicity p x.a.1 x.b.1 = 0 ∧
  pairingCellMultiplicity p x.a.1 x.c.1 = 0 ∧
  pairingCellMultiplicity p x.b.1 x.b'.1 = 1 ∧
  pairingCellMultiplicity p x.c.1 x.c'.1 = 1 ∧
  pairingCellMultiplicity p x.b'.1 x.c'.1 = 0

/-- `x` is a valid reverse `l`-switching at `q`: the six points are distinct, `q` pairs `a–b`,
`a'–c` and `b'–c'`, `a < a'` lie in the cell `A`, the five cells `A, B, B', C, C'` are distinct,
`A–B`, `A–C` and `B'–C'` carry one link each, and `B–B'`, `C–C'` carry none. -/
def mckayWormaldLSwitchingReversePredicate
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldLSwitchingLabel n d) : Prop :=
  mckayWormaldSixPointsDistinct x.a x.a' x.b x.b' x.c x.c' ∧
  q.1 x.a = x.b ∧ q.1 x.a' = x.c ∧ q.1 x.b' = x.c' ∧
  x.a.1 = x.a'.1 ∧ x.a < x.a' ∧
  x.a.1 ≠ x.b.1 ∧ x.a'.1 ≠ x.c.1 ∧ x.b'.1 ≠ x.c'.1 ∧
  x.b.1 ≠ x.b'.1 ∧ x.c.1 ≠ x.c'.1 ∧
  mckayWormaldFiveCellsDistinct x.a.1 x.b.1 x.b'.1 x.c.1 x.c'.1 ∧
  pairingCellMultiplicity q x.a.1 x.b.1 = 1 ∧
  pairingCellMultiplicity q x.a.1 x.c.1 = 1 ∧
  pairingCellMultiplicity q x.b.1 x.b'.1 = 0 ∧
  pairingCellMultiplicity q x.c.1 x.c'.1 = 0 ∧
  pairingCellMultiplicity q x.b'.1 x.c'.1 = 1

lemma mckayWormaldLSwitching_forwardPredicate_implies_reversePredicate
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldLSwitchingLabel n d)
    (hx : mckayWormaldLSwitchingForwardPredicate p x) :
    mckayWormaldLSwitchingReversePredicate
      (mckayWormaldLSwitching p x.a x.a' x.b x.b' x.c x.c'
        hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1) x := by
  rcases hx with ⟨hpoints, hpa, hpb, hpc, hloop, hlt, hlinkB, hlinkC,
    hnewAB, hnewAC, hnewBC, hcells, hAB0, hAC0, hBB'1, hCC'1, hB'C'0⟩
  let q := mckayWormaldLSwitching p x.a x.a' x.b x.b' x.c x.c'
    hpoints hpa hpb hpc
  have hvalues := mckayWormaldLSwitchingMate_values p x.a x.a' x.b x.b' x.c x.c'
    hpoints
  rcases hvalues with ⟨hqa, hqb, hqa', hqc, hqb', hqc'⟩
  have hqaQ : q.1 x.a = x.b := by
    change mckayWormaldLSwitchingMate p x.a x.a' x.b x.b' x.c x.c' x.a = x.b
    exact hqa
  have hqa'Q : q.1 x.a' = x.c := by
    change mckayWormaldLSwitchingMate p x.a x.a' x.b x.b' x.c x.c' x.a' = x.c
    exact hqa'
  have hqb'Q : q.1 x.b' = x.c' := by
    change mckayWormaldLSwitchingMate p x.a x.a' x.b x.b' x.c x.c' x.b' = x.c'
    exact hqb'
  have hABq :
      pairingCellMultiplicity q x.a.1 x.b.1 =
        pairingCellMultiplicity p x.a.1 x.b.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_to_B
        p x.a x.a' x.b x.b' x.c x.c' hpoints hpa hpb hpc hloop hcells)
  have hACq :
      pairingCellMultiplicity q x.a.1 x.c.1 =
        pairingCellMultiplicity p x.a.1 x.c.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_A_to_C
        p x.a x.a' x.b x.b' x.c x.c' hpoints hpa hpb hpc hloop hcells)
  have hBB'q :
      pairingCellMultiplicity q x.b.1 x.b'.1 + 1 =
        pairingCellMultiplicity p x.b.1 x.b'.1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B_to_B'
        p x.a x.a' x.b x.b' x.c x.c' hpoints hpa hpb hpc hloop hcells)
  have hCC'q :
      pairingCellMultiplicity q x.c.1 x.c'.1 + 1 =
        pairingCellMultiplicity p x.c.1 x.c'.1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_C_to_C'
        p x.a x.a' x.b x.b' x.c x.c' hpoints hpa hpb hpc hloop hcells)
  have hB'C'q :
      pairingCellMultiplicity q x.b'.1 x.c'.1 =
        pairingCellMultiplicity p x.b'.1 x.c'.1 + 1 := by
    simpa [q] using
      (mckayWormaldLSwitching_pairingCellMultiplicity_B'_to_C'
        p x.a x.a' x.b x.b' x.c x.c' hpoints hpa hpb hpc hloop hcells)
  have hABq1 : pairingCellMultiplicity q x.a.1 x.b.1 = 1 := by
    rw [hABq, hAB0]
  have hACq1 : pairingCellMultiplicity q x.a.1 x.c.1 = 1 := by
    rw [hACq, hAC0]
  have hBB'q0 : pairingCellMultiplicity q x.b.1 x.b'.1 = 0 := by
    omega
  have hCC'q0 : pairingCellMultiplicity q x.c.1 x.c'.1 = 0 := by
    omega
  have hB'C'q1 : pairingCellMultiplicity q x.b'.1 x.c'.1 = 1 := by
    rw [hB'C'q, hB'C'0]
  change
    mckayWormaldSixPointsDistinct x.a x.a' x.b x.b' x.c x.c' ∧
      q.1 x.a = x.b ∧ q.1 x.a' = x.c ∧ q.1 x.b' = x.c' ∧
      x.a.1 = x.a'.1 ∧ x.a < x.a' ∧
      x.a.1 ≠ x.b.1 ∧ x.a'.1 ≠ x.c.1 ∧ x.b'.1 ≠ x.c'.1 ∧
      x.b.1 ≠ x.b'.1 ∧ x.c.1 ≠ x.c'.1 ∧
      mckayWormaldFiveCellsDistinct x.a.1 x.b.1 x.b'.1 x.c.1 x.c'.1 ∧
      pairingCellMultiplicity q x.a.1 x.b.1 = 1 ∧
      pairingCellMultiplicity q x.a.1 x.c.1 = 1 ∧
      pairingCellMultiplicity q x.b.1 x.b'.1 = 0 ∧
      pairingCellMultiplicity q x.c.1 x.c'.1 = 0 ∧
      pairingCellMultiplicity q x.b'.1 x.c'.1 = 1
  exact ⟨hpoints, hqaQ, hqa'Q, hqb'Q, hloop, hlt, hnewAB, hnewAC,
    hnewBC, hlinkB, hlinkC, hcells, hABq1, hACq1, hBB'q0, hCC'q0, hB'C'q1⟩

lemma mckayWormaldLSwitching_reversePredicate_implies_forwardPredicate
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (x : mckayWormaldLSwitchingLabel n d)
    (hx : mckayWormaldLSwitchingReversePredicate q x) :
    mckayWormaldLSwitchingForwardPredicate
      (mckayWormaldLSwitching q x.a x.b x.a' x.c x.b' x.c'
        (mckayWormaldSixPointsDistinct_reorder hx.1)
        hx.2.1 hx.2.2.1 hx.2.2.2.1) x := by
  rcases hx with ⟨hpoints, hqa, hqa', hqb', hloop, hlt, hnewAB,
    hnewAC, hnewBC, hlinkB, hlinkC, hcells, hABq1, hACq1, hBB'q0,
    hCC'q0, hB'C'q1⟩
  let hrev := mckayWormaldSixPointsDistinct_reorder hpoints
  let p := mckayWormaldLSwitching q x.a x.b x.a' x.c x.b' x.c'
    hrev hqa hqa' hqb'
  have hvalues := mckayWormaldLSwitchingMate_values q x.a x.b x.a' x.c x.b' x.c'
    hrev
  rcases hvalues with ⟨hpa, hpa_old, hpb, hpb_old, hpc, hpc_old⟩
  have hpaP : p.1 x.a = x.a' := by
    change mckayWormaldLSwitchingMate q x.a x.b x.a' x.c x.b' x.c' x.a = x.a'
    exact hpa
  have hpbP : p.1 x.b = x.b' := by
    change mckayWormaldLSwitchingMate q x.a x.b x.a' x.c x.b' x.c' x.b = x.b'
    exact hpb
  have hpcP : p.1 x.c = x.c' := by
    change mckayWormaldLSwitchingMate q x.a x.b x.a' x.c x.b' x.c' x.c = x.c'
    exact hpc
  have hswitch :
      mckayWormaldLSwitching p x.a x.a' x.b x.b' x.c x.c'
        hpoints hpaP hpbP hpcP = q := by
    simpa [p, hrev] using
      (mckayWormaldLSwitching_inverse
        q x.a x.b x.a' x.c x.b' x.c' hrev hqa hqa' hqb'
        hpoints hpa hpb hpc)
  have hABrow :
      pairingCellMultiplicity q x.a.1 x.b.1 =
        pairingCellMultiplicity p x.a.1 x.b.1 + 1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_A_to_B
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells
    rw [hswitch] at h
    exact h
  have hACrow :
      pairingCellMultiplicity q x.a.1 x.c.1 =
        pairingCellMultiplicity p x.a.1 x.c.1 + 1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_A_to_C
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells
    rw [hswitch] at h
    exact h
  have hBB'row :
      pairingCellMultiplicity q x.b.1 x.b'.1 + 1 =
        pairingCellMultiplicity p x.b.1 x.b'.1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_B_to_B'
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells
    rw [hswitch] at h
    exact h
  have hCC'row :
      pairingCellMultiplicity q x.c.1 x.c'.1 + 1 =
        pairingCellMultiplicity p x.c.1 x.c'.1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_C_to_C'
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells
    rw [hswitch] at h
    exact h
  have hB'C'row :
      pairingCellMultiplicity q x.b'.1 x.c'.1 =
        pairingCellMultiplicity p x.b'.1 x.c'.1 + 1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_B'_to_C'
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells
    rw [hswitch] at h
    exact h
  have hAB0 : pairingCellMultiplicity p x.a.1 x.b.1 = 0 := by
    omega
  have hAC0 : pairingCellMultiplicity p x.a.1 x.c.1 = 0 := by
    omega
  have hBB'1 : pairingCellMultiplicity p x.b.1 x.b'.1 = 1 := by
    omega
  have hCC'1 : pairingCellMultiplicity p x.c.1 x.c'.1 = 1 := by
    omega
  have hB'C'0 : pairingCellMultiplicity p x.b'.1 x.c'.1 = 0 := by
    omega
  change mckayWormaldLSwitchingForwardPredicate p x
  exact ⟨hpoints, hpaP, hpbP, hpcP, hloop, hlt, hlinkB, hlinkC,
    hnewAB, hnewAC, hnewBC, hcells, hAB0, hAC0, hBB'1, hCC'1, hB'C'0⟩

lemma mckayWormaldLSwitching_loopPairFinset_eq_erase {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1) (hlt : a < a')
    (hlinkB : b.1 ≠ b'.1) (hlinkC : c.1 ≠ c'.1)
    (hnewAB : a.1 ≠ b.1) (hnewAC : a'.1 ≠ c.1)
    (hnewBC : b'.1 ≠ c'.1) :
    mckayWormaldLoopPairFinset
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) =
      (mckayWormaldLoopPairFinset p).erase a := by
  let q := mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc
  have hpa' : p.1 a' = a := by
    have h := p.property.1 a
    rw [hpa] at h
    exact h
  have hpb' : p.1 b' = b := by
    have h := p.property.1 b
    rw [hpb] at h
    exact h
  have hpc' : p.1 c' = c := by
    have h := p.property.1 c
    rw [hpc] at h
    exact h
  have hvalues := mckayWormaldLSwitchingMate_values p a a' b b' c c' hpoints
  rcases hvalues with ⟨hqa, hqb, hqa', hqc, hqb', hqc'⟩
  have hqaQ : q.1 a = b := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' a = b
    exact hqa
  have hqbQ : q.1 b = a := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' b = a
    exact hqb
  have hqa'Q : q.1 a' = c := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' a' = c
    exact hqa'
  have hqcQ : q.1 c = a' := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' c = a'
    exact hqc
  have hqb'Q : q.1 b' = c' := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' b' = c'
    exact hqb'
  have hqc'Q : q.1 c' = b' := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' c' = b'
    exact hqc'
  rcases hpoints with ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c, ha'c',
    hbb', hbc, hbc', hb'c, hb'c', hcc'⟩
  ext x
  simp only [mckayWormaldLoopPairFinset, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_erase]
  change
    ((q.1 x).1 = x.1 ∧ x < q.1 x) ↔
      x ≠ a ∧ ((p.1 x).1 = x.1 ∧ x < p.1 x)
  by_cases hxa : x = a
  · subst x
    rw [hqaQ]
    simp [Ne.symm hnewAB]
  by_cases hxb : x = b
  · subst x
    rw [hqbQ]
    simp [hpb, hnewAB, Ne.symm hlinkB, hxa]
  by_cases hxa' : x = a'
  · subst x
    have hnotlt : ¬a' < a := not_lt_of_ge hlt.le
    simp [hqa'Q, hpa', hloop, hnotlt, Ne.symm hnewAC, Ne.symm haa']
  by_cases hxc : x = c
  · subst x
    simp [hqcQ, hpc, Ne.symm hlinkC, hnewAC, Ne.symm hac]
  by_cases hxb' : x = b'
  · subst x
    simp [hqb'Q, hpb', hlinkB, Ne.symm hnewBC, Ne.symm hab']
  by_cases hxc' : x = c'
  · subst x
    simp [hqc'Q, hpc', hlinkC, hnewBC, Ne.symm hac']
  have hqxp : q.1 x = p.1 x := by
    change mckayWormaldLSwitchingMate p a a' b b' c c' x = p.1 x
    simp [mckayWormaldLSwitchingMate, hxa, hxb, hxa', hxc, hxb', hxc']
  rw [hqxp]
  simp [hxa]

lemma mckayWormaldLSwitching_loopPairCount_add_one {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (a a' b b' c c' : Fin n × Fin d)
    (hpoints : mckayWormaldSixPointsDistinct a a' b b' c c')
    (hpa : p.1 a = a') (hpb : p.1 b = b') (hpc : p.1 c = c')
    (hloop : a.1 = a'.1) (hlt : a < a')
    (hlinkB : b.1 ≠ b'.1) (hlinkC : c.1 ≠ c'.1)
    (hnewAB : a.1 ≠ b.1) (hnewAC : a'.1 ≠ c.1)
    (hnewBC : b'.1 ≠ c'.1) :
    mckayWormaldLoopPairCount
        (mckayWormaldLSwitching p a a' b b' c c' hpoints hpa hpb hpc) + 1 =
      mckayWormaldLoopPairCount p := by
  unfold mckayWormaldLoopPairCount
  rw [mckayWormaldLSwitching_loopPairFinset_eq_erase p a a' b b' c c'
    hpoints hpa hpb hpc hloop hlt hlinkB hlinkC hnewAB hnewAC hnewBC]
  apply Finset.card_erase_add_one
  simp only [mckayWormaldLoopPairFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]
  have hfirst : (p.1 a).1 = a.1 := by
    rw [hpa]
    exact hloop.symm
  have horder : a < p.1 a := by
    rw [hpa]
    exact hlt
  exact ⟨hfirst, horder⟩

/-- All pairs of a pairing and a valid forward label at it. -/
def mckayWormaldLSwitchingForwardFiber (n d : ℕ) :=
  {z : FinitePairingOn (Fin n × Fin d) × mckayWormaldLSwitchingLabel n d //
    mckayWormaldLSwitchingForwardPredicate z.1 z.2}

/-- All pairs of a pairing and a valid reverse label at it. -/
def mckayWormaldLSwitchingReverseFiber (n d : ℕ) :=
  {z : FinitePairingOn (Fin n × Fin d) × mckayWormaldLSwitchingLabel n d //
    mckayWormaldLSwitchingReversePredicate z.1 z.2}

noncomputable instance mckayWormaldLSwitchingForwardFiberFintype (n d : ℕ) :
    Fintype (mckayWormaldLSwitchingForwardFiber n d) := by
  unfold mckayWormaldLSwitchingForwardFiber
  infer_instance

noncomputable instance mckayWormaldLSwitchingReverseFiberFintype (n d : ℕ) :
    Fintype (mckayWormaldLSwitchingReverseFiber n d) := by
  unfold mckayWormaldLSwitchingReverseFiber
  infer_instance

/-- The `l`-switching from a forward switching to the reverse switching at the switched pairing,
with the same label. -/
noncomputable def mckayWormaldLSwitchingForwardFiberMap {n d : ℕ}
    (z : mckayWormaldLSwitchingForwardFiber n d) :
      mckayWormaldLSwitchingReverseFiber n d :=
  ⟨(mckayWormaldLSwitching z.1.1 z.1.2.a z.1.2.a' z.1.2.b z.1.2.b' z.1.2.c z.1.2.c'
      z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1,
    z.1.2),
    mckayWormaldLSwitching_forwardPredicate_implies_reversePredicate
      z.1.1 z.1.2 z.2⟩

/-- The inverse switching, from a reverse switching to the forward switching it undoes. -/
noncomputable def mckayWormaldLSwitchingReverseFiberMap {n d : ℕ}
    (z : mckayWormaldLSwitchingReverseFiber n d) :
      mckayWormaldLSwitchingForwardFiber n d :=
  ⟨(mckayWormaldLSwitching z.1.1 z.1.2.a z.1.2.b z.1.2.a' z.1.2.c z.1.2.b' z.1.2.c'
      (mckayWormaldSixPointsDistinct_reorder z.2.1)
      z.2.2.1 z.2.2.2.1 z.2.2.2.2.1,
    z.1.2),
    mckayWormaldLSwitching_reversePredicate_implies_forwardPredicate
      z.1.2 z.2⟩

/-- The `l`-switching is a bijection between forward and reverse switchings over all pairings. -/
noncomputable def mckayWormaldLSwitchingForwardReverseFiberEquiv {n d : ℕ} :
    mckayWormaldLSwitchingForwardFiber n d ≃
      mckayWormaldLSwitchingReverseFiber n d where
  toFun := mckayWormaldLSwitchingForwardFiberMap
  invFun := mckayWormaldLSwitchingReverseFiberMap
  left_inv := by
    rintro ⟨⟨p, x⟩, hx⟩
    have hr := mckayWormaldLSwitching_forwardPredicate_implies_reversePredicate p x hx
    have h := mckayWormaldLSwitching_inverse
      p x.a x.a' x.b x.b' x.c x.c' hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
      (mckayWormaldSixPointsDistinct_reorder hx.1)
      hr.2.1 hr.2.2.1 hr.2.2.2.1
    have hpair :
        (mckayWormaldLSwitchingReverseFiberMap
          (mckayWormaldLSwitchingForwardFiberMap ⟨⟨p, x⟩, hx⟩)).1.1 = p := by
      simpa [mckayWormaldLSwitchingForwardFiberMap,
        mckayWormaldLSwitchingReverseFiberMap] using h
    apply Subtype.ext
    apply Prod.ext
    · exact hpair
    · simp [mckayWormaldLSwitchingForwardFiberMap,
        mckayWormaldLSwitchingReverseFiberMap]
  right_inv := by
    rintro ⟨⟨q, x⟩, hx⟩
    have hf := mckayWormaldLSwitching_reversePredicate_implies_forwardPredicate x hx
    have h := mckayWormaldLSwitching_inverse
      q x.a x.b x.a' x.c x.b' x.c'
      (mckayWormaldSixPointsDistinct_reorder hx.1)
      hx.2.1 hx.2.2.1 hx.2.2.2.1
      hx.1
      hf.2.1 hf.2.2.1 hf.2.2.2.1
    have hpair :
        (mckayWormaldLSwitchingForwardFiberMap
          (mckayWormaldLSwitchingReverseFiberMap ⟨⟨q, x⟩, hx⟩)).1.1 = q := by
      simpa [mckayWormaldLSwitchingForwardFiberMap,
        mckayWormaldLSwitchingReverseFiberMap] using h
    apply Subtype.ext
    apply Prod.ext
    · exact hpair
    · simp [mckayWormaldLSwitchingForwardFiberMap,
        mckayWormaldLSwitchingReverseFiberMap]

/-- The switched pairing of a truncated pairing at a valid forward label, as a truncated
pairing. -/
noncomputable def mckayWormaldLSwitchingTargetCarrier
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (hp : mckayWormaldTruncated p)
    (x : mckayWormaldLSwitchingLabel n d)
    (hx : mckayWormaldLSwitchingForwardPredicate p x) :
    mckayWormaldTruncatedCarrier n d := by
  refine ⟨mckayWormaldLSwitching p x.a x.a' x.b x.b' x.c x.c'
      hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1, ?_⟩
  rcases hx with ⟨hpoints, hpa, hpb, hpc, hloop, hlt, hlinkB, hlinkC,
    hnewAB, hnewAC, hnewBC, hcells, hAB0, hAC0, hBB'1, hCC'1, hB'C'0⟩
  exact mckayWormaldLSwitching_truncated p hp x.a x.a' x.b x.b' x.c x.c'
    hpoints hpa hpb hpc hloop hcells hAB0 hAC0 hBB'1 hCC'1 hB'C'0

lemma mckayWormaldLSwitching_classIndex_eq_pred
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (hp : mckayWormaldTruncated p)
    (x : mckayWormaldLSwitchingLabel n d)
    (hx : mckayWormaldLSwitchingForwardPredicate p x) :
    mckayWormaldClassIndexOf (mckayWormaldLSwitchingTargetCarrier p hp x hx) =
      mckayWormaldClassIndexPred
        (mckayWormaldClassIndexOf
          (⟨p, hp⟩ : mckayWormaldTruncatedCarrier n d)) := by
  rcases hx with ⟨hpoints, hpa, hpb, hpc, hloop, hlt, hlinkB, hlinkC,
    hnewAB, hnewAC, hnewBC, hcells, hAB0, hAC0, hBB'1, hCC'1, hB'C'0⟩
  have hloops := mckayWormaldLSwitching_loopPairCount_add_one
    p x.a x.a' x.b x.b' x.c x.c' hpoints hpa hpb hpc hloop hlt
    hlinkB hlinkC hnewAB hnewAC hnewBC
  have hcounts := mckayWormaldLSwitching_linkCounts_eq
    p x.a x.a' x.b x.b' x.c x.c' hpoints hpa hpb hpc hloop hcells
    hAB0 hAC0 hBB'1 hCC'1 hB'C'0
  apply Prod.ext
  · apply Fin.ext
    simp only [mckayWormaldLSwitchingTargetCarrier, mckayWormaldClassIndexOf,
      mckayWormaldClassIndexPred]
    omega
  · apply Prod.ext
    · apply Fin.ext
      simpa [mckayWormaldLSwitchingTargetCarrier, mckayWormaldClassIndexOf,
        mckayWormaldClassIndexPred] using hcounts.1
    · apply Fin.ext
      simpa [mckayWormaldLSwitchingTargetCarrier, mckayWormaldClassIndexOf,
        mckayWormaldClassIndexPred] using hcounts.2

lemma mckayWormaldLSwitching_targetDiagonal_eq_zero
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (hp : mckayWormaldTruncated p)
    (x : mckayWormaldLSwitchingLabel n d)
    (hx : mckayWormaldLSwitchingForwardPredicate p x) :
    pairingCellMultiplicity
        (mckayWormaldLSwitchingTargetCarrier p hp x hx).1 x.a.1 x.a.1 = 0 := by
  rcases hx with ⟨hpoints, hpa, hpb, hpc, hloop, hlt, hlinkB, hlinkC,
    hnewAB, hnewAC, hnewBC, hcells, hAB0, hAC0, hBB'1, hCC'1, hB'C'0⟩
  have hrow := mckayWormaldLSwitching_pairingCellMultiplicity_A_to_A
    p x.a x.a' x.b x.b' x.c x.c' hpoints hpa hpb hpc hloop hcells
  have hbound := hp.1 x.a.1
  change pairingCellMultiplicity
      (mckayWormaldLSwitching p x.a x.a' x.b x.b' x.c x.c'
        hpoints hpa hpb hpc) x.a.1 x.a.1 = 0
  exact by omega

lemma mckayWormaldLSwitching_reverseTruncated
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (hq : mckayWormaldTruncated q)
    (x : mckayWormaldLSwitchingLabel n d)
    (hx : mckayWormaldLSwitchingReversePredicate q x)
    (hAA0 : pairingCellMultiplicity q x.a.1 x.a.1 = 0) :
    mckayWormaldTruncated
      (mckayWormaldLSwitching q x.a x.b x.a' x.c x.b' x.c'
        (mckayWormaldSixPointsDistinct_reorder hx.1)
        hx.2.1 hx.2.2.1 hx.2.2.2.1) := by
  rcases hx with ⟨hpoints, hqa, hqa', hqb', hloop, hlt, hnewAB,
    hnewAC, hnewBC, hlinkB, hlinkC, hcells, hABq1, hACq1, hBB'q0,
    hCC'q0, hB'C'q1⟩
  have hcells' := hcells
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC', hB'C,
    hB'C', hCC'⟩
  let hrev := mckayWormaldSixPointsDistinct_reorder hpoints
  let p := mckayWormaldLSwitching q x.a x.b x.a' x.c x.b' x.c'
    hrev hqa hqa' hqb'
  have hvalues := mckayWormaldLSwitchingMate_values q x.a x.b x.a' x.c x.b' x.c'
    hrev
  rcases hvalues with ⟨hpa, hpa_old, hpb, hpb_old, hpc, hpc_old⟩
  have hpaP : p.1 x.a = x.a' := by
    change mckayWormaldLSwitchingMate q x.a x.b x.a' x.c x.b' x.c' x.a = x.a'
    exact hpa
  have hpbP : p.1 x.b = x.b' := by
    change mckayWormaldLSwitchingMate q x.a x.b x.a' x.c x.b' x.c' x.b = x.b'
    exact hpb
  have hpcP : p.1 x.c = x.c' := by
    change mckayWormaldLSwitchingMate q x.a x.b x.a' x.c x.b' x.c' x.c = x.c'
    exact hpc
  have hswitch :
      mckayWormaldLSwitching p x.a x.a' x.b x.b' x.c x.c'
        hpoints hpaP hpbP hpcP = q := by
    simpa [p, hrev] using
      (mckayWormaldLSwitching_inverse
        q x.a x.b x.a' x.c x.b' x.c' hrev hqa hqa' hqb'
        hpoints hpa hpb hpc)
  have hAAq :
      pairingCellMultiplicity q x.a.1 x.a.1 + 2 =
        pairingCellMultiplicity p x.a.1 x.a.1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_A_to_A
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
    rw [hswitch] at h
    exact h
  have hABq :
      pairingCellMultiplicity q x.a.1 x.b.1 =
        pairingCellMultiplicity p x.a.1 x.b.1 + 1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_A_to_B
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
    rw [hswitch] at h
    exact h
  have hACq :
      pairingCellMultiplicity q x.a.1 x.c.1 =
        pairingCellMultiplicity p x.a.1 x.c.1 + 1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_A_to_C
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
    rw [hswitch] at h
    exact h
  have hBB'q :
      pairingCellMultiplicity q x.b.1 x.b'.1 + 1 =
        pairingCellMultiplicity p x.b.1 x.b'.1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_B_to_B'
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
    rw [hswitch] at h
    exact h
  have hCC'q :
      pairingCellMultiplicity q x.c.1 x.c'.1 + 1 =
        pairingCellMultiplicity p x.c.1 x.c'.1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_C_to_C'
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
    rw [hswitch] at h
    exact h
  have hB'C'q :
      pairingCellMultiplicity q x.b'.1 x.c'.1 =
        pairingCellMultiplicity p x.b'.1 x.c'.1 + 1 := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_B'_to_C'
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
    rw [hswitch] at h
    exact h
  have hpAA2 : pairingCellMultiplicity p x.a.1 x.a.1 = 2 := by
    omega
  have hpBB'1 : pairingCellMultiplicity p x.b.1 x.b'.1 = 1 := by
    omega
  have hpCC'1 : pairingCellMultiplicity p x.c.1 x.c'.1 = 1 := by
    omega
  have hpB'C'0 : pairingCellMultiplicity p x.b'.1 x.c'.1 = 0 := by
    omega
  have hBAq :
      pairingCellMultiplicity q x.b.1 x.a.1 =
        pairingCellMultiplicity p x.b.1 x.a.1 + 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.b.1 x.a.1,
      mckayWormald_pairingCellMultiplicity_comm p x.b.1 x.a.1]
    exact hABq
  have hCAq :
      pairingCellMultiplicity q x.c.1 x.a.1 =
        pairingCellMultiplicity p x.c.1 x.a.1 + 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.c.1 x.a.1,
      mckayWormald_pairingCellMultiplicity_comm p x.c.1 x.a.1]
    exact hACq
  have hB'Bq :
      pairingCellMultiplicity q x.b'.1 x.b.1 + 1 =
        pairingCellMultiplicity p x.b'.1 x.b.1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.b'.1 x.b.1,
      mckayWormald_pairingCellMultiplicity_comm p x.b'.1 x.b.1]
    exact hBB'q
  have hC'Cq :
      pairingCellMultiplicity q x.c'.1 x.c.1 + 1 =
        pairingCellMultiplicity p x.c'.1 x.c.1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.c'.1 x.c.1,
      mckayWormald_pairingCellMultiplicity_comm p x.c'.1 x.c.1]
    exact hCC'q
  have hC'B'q :
      pairingCellMultiplicity q x.c'.1 x.b'.1 =
        pairingCellMultiplicity p x.c'.1 x.b'.1 + 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.c'.1 x.b'.1,
      mckayWormald_pairingCellMultiplicity_comm p x.c'.1 x.b'.1]
    exact hB'C'q
  have hBAq1 : pairingCellMultiplicity q x.b.1 x.a.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.b.1 x.a.1]
    exact hABq1
  have hCAq1 : pairingCellMultiplicity q x.c.1 x.a.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.c.1 x.a.1]
    exact hACq1
  have hB'Bq0 : pairingCellMultiplicity q x.b'.1 x.b.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.b'.1 x.b.1]
    exact hBB'q0
  have hC'Cq0 : pairingCellMultiplicity q x.c'.1 x.c.1 = 0 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.c'.1 x.c.1]
    exact hCC'q0
  have hC'B'q1 : pairingCellMultiplicity q x.c'.1 x.b'.1 = 1 := by
    rw [mckayWormald_pairingCellMultiplicity_comm q x.c'.1 x.b'.1]
    exact hB'C'q1
  have hA (v : Fin n) (hvA : v ≠ x.a.1) (hvB : v ≠ x.b.1)
      (hvC : v ≠ x.c.1) :
      pairingCellMultiplicity q x.a.1 v =
        pairingCellMultiplicity p x.a.1 v := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_A_eq_of_target_unlisted
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
        v hvA hvB hvC
    rw [hswitch] at h
    exact h
  have hB (v : Fin n) (hvA : v ≠ x.a.1) (hvB' : v ≠ x.b'.1) :
      pairingCellMultiplicity q x.b.1 v =
        pairingCellMultiplicity p x.b.1 v := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_B_eq_of_target_unlisted
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
        v hvA hvB'
    rw [hswitch] at h
    exact h
  have hB' (v : Fin n) (hvB : v ≠ x.b.1) (hvC' : v ≠ x.c'.1) :
      pairingCellMultiplicity q x.b'.1 v =
        pairingCellMultiplicity p x.b'.1 v := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_B'_eq_of_target_unlisted
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
        v hvB hvC'
    rw [hswitch] at h
    exact h
  have hC (v : Fin n) (hvA : v ≠ x.a.1) (hvC' : v ≠ x.c'.1) :
      pairingCellMultiplicity q x.c.1 v =
        pairingCellMultiplicity p x.c.1 v := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_C_eq_of_target_unlisted
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
        v hvA hvC'
    rw [hswitch] at h
    exact h
  have hC' (v : Fin n) (hvB' : v ≠ x.b'.1) (hvC : v ≠ x.c.1) :
      pairingCellMultiplicity q x.c'.1 v =
        pairingCellMultiplicity p x.c'.1 v := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_C'_eq_of_target_unlisted
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP hloop hcells'
        v hvB' hvC
    rw [hswitch] at h
    exact h
  have hU (u v : Fin n)
      (huA : u ≠ x.a.1) (huA' : u ≠ x.a'.1) (huB : u ≠ x.b.1)
      (huB' : u ≠ x.b'.1) (huC : u ≠ x.c.1) (huC' : u ≠ x.c'.1) :
      pairingCellMultiplicity q u v =
        pairingCellMultiplicity p u v := by
    have h := mckayWormaldLSwitching_pairingCellMultiplicity_eq_of_sourceCell_untouched
      p x.a x.a' x.b x.b' x.c x.c' hpoints hpaP hpbP hpcP u v
        ⟨huA, huA', huB, huB', huC, huC'⟩
    rw [hswitch] at h
    exact h
  have hdiag : ∀ u : Fin n, pairingCellMultiplicity p u u ≤ 2 := by
    intro u
    by_cases huA : u = x.a.1
    · subst u
      omega
    by_cases huB0 : u = x.b.1
    · subst u
      have h := hB x.b.1 (Ne.symm hnewAB) hlinkB
      rw [← h]
      exact hq.1 x.b.1
    by_cases huB'0 : u = x.b'.1
    · subst u
      have h := hB' x.b'.1 (Ne.symm hlinkB) hnewBC
      rw [← h]
      exact hq.1 x.b'.1
    by_cases huC0 : u = x.c.1
    · subst u
      have h := hC x.c.1 (Ne.symm hAC) hlinkC
      rw [← h]
      exact hq.1 x.c.1
    by_cases huC'0 : u = x.c'.1
    · subst u
      have h := hC' x.c'.1 (Ne.symm hnewBC) (Ne.symm hlinkC)
      rw [← h]
      exact hq.1 x.c'.1
    have huA' : u ≠ x.a'.1 := by
      intro h
      apply huA
      exact h.trans hloop.symm
    have h := hU u u huA huA' huB0 huB'0 huC0 huC'0
    rw [← h]
    exact hq.1 u
  have hdistinct : ∀ u v : Fin n, u < v →
      pairingCellMultiplicity p u v ≤ 3 := by
    intro u v huv
    by_cases huA : u = x.a.1
    · subst u
      by_cases hvA : v = x.a.1
      · subst v
        omega
      by_cases hvB : v = x.b.1
      · subst v
        have h := hq.2 x.a.1 x.b.1 huv
        omega
      by_cases hvC : v = x.c.1
      · subst v
        have h := hq.2 x.a.1 x.c.1 huv
        omega
      have h := hA v hvA hvB hvC
      rw [← h]
      exact hq.2 x.a.1 v huv
    by_cases huB0 : u = x.b.1
    · subst u
      by_cases hvA : v = x.a.1
      · subst v
        have h := hq.2 x.b.1 x.a.1 huv
        omega
      by_cases hvB' : v = x.b'.1
      · subst v
        omega
      have h := hB v hvA hvB'
      rw [← h]
      exact hq.2 x.b.1 v huv
    by_cases huB'0 : u = x.b'.1
    · subst u
      by_cases hvB : v = x.b.1
      · subst v
        omega
      by_cases hvC' : v = x.c'.1
      · subst v
        omega
      have h := hB' v hvB hvC'
      rw [← h]
      exact hq.2 x.b'.1 v huv
    by_cases huC0 : u = x.c.1
    · subst u
      by_cases hvA : v = x.a.1
      · subst v
        have h := hq.2 x.c.1 x.a.1 huv
        omega
      by_cases hvC' : v = x.c'.1
      · subst v
        omega
      have h := hC v hvA hvC'
      rw [← h]
      exact hq.2 x.c.1 v huv
    by_cases huC'0 : u = x.c'.1
    · subst u
      by_cases hvB' : v = x.b'.1
      · subst v
        omega
      by_cases hvC : v = x.c.1
      · subst v
        omega
      have h := hC' v hvB' hvC
      rw [← h]
      exact hq.2 x.c'.1 v huv
    have huA' : u ≠ x.a'.1 := by
      intro h
      apply huA
      exact h.trans hloop.symm
    have h := hU u v huA huA' huB0 huB'0 huC0 huC'0
    rw [← h]
    exact hq.2 u v huv
  unfold mckayWormaldTruncated
  exact ⟨hdiag, hdistinct⟩

lemma mckayWormaldLSwitching_reverseClassIndex_eq
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.1.1)
    (q : FinitePairingOn (Fin n × Fin d))
    (hq : mckayWormaldTruncated q)
    (x : mckayWormaldLSwitchingLabel n d)
    (hx : mckayWormaldLSwitchingReversePredicate q x)
    (hAA0 : pairingCellMultiplicity q x.a.1 x.a.1 = 0)
    (hclass :
      mckayWormaldClassIndexOf
          (⟨q, hq⟩ : mckayWormaldTruncatedCarrier n d) =
        mckayWormaldClassIndexPred i) :
    let hrev := mckayWormaldSixPointsDistinct_reorder hx.1
    let p := mckayWormaldLSwitching q x.a x.b x.a' x.c x.b' x.c'
      hrev hx.2.1 hx.2.2.1 hx.2.2.2.1
    mckayWormaldClassIndexOf
        (⟨p, mckayWormaldLSwitching_reverseTruncated q hq x hx hAA0⟩ :
          mckayWormaldTruncatedCarrier n d) = i := by
  have hf0 := mckayWormaldLSwitching_reversePredicate_implies_forwardPredicate x hx
  dsimp
  rcases hx with ⟨hpoints, hqa, hqa', hqb', hloop, hlt, hnewAB,
    hnewAC, hnewBC, hlinkB, hlinkC, hcells, hABq1, hACq1, hBB'q0,
    hCC'q0, hB'C'q1⟩
  rcases hf0 with ⟨hpPoints, hpaP, hpbP, hpcP, hloopP, hltP,
    hlinkBP, hlinkCP, hnewABP, hnewACP, hnewBCP, hcellsP, hAB0,
    hAC0, hBB1, hCC1, hB'C0⟩
  have hcells' := hcellsP
  let hrev := mckayWormaldSixPointsDistinct_reorder hpoints
  let p := mckayWormaldLSwitching q x.a x.b x.a' x.c x.b' x.c'
    hrev hqa hqa' hqb'
  have hloops := mckayWormaldLSwitching_loopPairCount_add_one
    p x.a x.a' x.b x.b' x.c x.c' hpPoints hpaP hpbP hpcP hloopP hltP
    hlinkBP hlinkCP hnewABP hnewACP hnewBCP
  have hvalues := mckayWormaldLSwitchingMate_values q x.a x.b x.a' x.c x.b' x.c'
    hrev
  rcases hvalues with ⟨hpa, hpa_old, hpb, hpb_old, hpc, hpc_old⟩
  have hswitch :
      mckayWormaldLSwitching p x.a x.a' x.b x.b' x.c x.c'
        hpPoints hpaP hpbP hpcP = q := by
    simpa [p, hrev] using
      (mckayWormaldLSwitching_inverse
        q x.a x.b x.a' x.c x.b' x.c' hrev hqa hqa' hqb'
        hpoints hpa hpb hpc)
  rw [hswitch] at hloops
  have hcounts := mckayWormaldLSwitching_linkCounts_eq
    p x.a x.a' x.b x.b' x.c x.c' hpPoints hpaP hpbP hpcP hloopP hcells'
    hAB0 hAC0 hBB1 hCC1 hB'C0
  rw [hswitch] at hcounts
  have hqell : mckayWormaldLoopPairCount q = i.1.1 - 1 := by
    have h := congrArg (fun j : mckayWormaldClassIndex n d => (j.1.1 : ℕ))
      hclass
    simpa [mckayWormaldClassIndexOf, mckayWormaldClassIndexPred] using h
  have hqdelta : mckayWormaldDoubleLinkCount q = i.2.1.1 := by
    have h := congrArg (fun j : mckayWormaldClassIndex n d => (j.2.1 : ℕ))
      hclass
    simpa [mckayWormaldClassIndexOf, mckayWormaldClassIndexPred] using h
  have hqt : mckayWormaldTripleLinkCount q = i.2.2.1 := by
    have h := congrArg (fun j : mckayWormaldClassIndex n d => (j.2.2 : ℕ))
      hclass
    simpa [mckayWormaldClassIndexOf, mckayWormaldClassIndexPred] using h
  have hpell : mckayWormaldLoopPairCount p = i.1.1 := by
    omega
  have hpdelta : mckayWormaldDoubleLinkCount p = i.2.1.1 := by
    omega
  have hpt : mckayWormaldTripleLinkCount p = i.2.2.1 := by
    omega
  apply Prod.ext
  · apply Fin.ext
    simpa [mckayWormaldClassIndexOf, p] using hpell
  · apply Prod.ext
    · apply Fin.ext
      simpa [mckayWormaldClassIndexOf, p] using hpdelta
    · apply Fin.ext
      simpa [mckayWormaldClassIndexOf, p] using hpt

/-- Forward switchings out of the class `i`: configurations in `C(i)` with a valid forward label. -/
def mckayWormaldLSwitchingForwardClassFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :=
  {z : mckayWormaldConfigurationClass i × mckayWormaldLSwitchingLabel n d //
    mckayWormaldLSwitchingForwardPredicate z.1.1.1 z.2}

/-- Reverse switchings out of the class `mckayWormaldClassIndexPred i`: configurations `q` in that
class with a valid reverse label whose cell `A` carries no loop in `q`. -/
def mckayWormaldLSwitchingReverseClassFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :=
  {z :
      mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i) ×
        mckayWormaldLSwitchingLabel n d //
    mckayWormaldLSwitchingReversePredicate z.1.1.1 z.2 ∧
      pairingCellMultiplicity z.1.1.1 z.2.a.1 z.2.a.1 = 0}

noncomputable instance mckayWormaldLSwitchingForwardClassFiberFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    Fintype (mckayWormaldLSwitchingForwardClassFiber i) := by
  unfold mckayWormaldLSwitchingForwardClassFiber
  infer_instance

noncomputable instance mckayWormaldLSwitchingReverseClassFiberFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    Fintype (mckayWormaldLSwitchingReverseClassFiber i) := by
  unfold mckayWormaldLSwitchingReverseClassFiber
  infer_instance

/-- The `l`-switching on class fibers: from a configuration in class `i` with a forward label to
the switched configuration in `mckayWormaldClassIndexPred i` with the same label. -/
noncomputable def mckayWormaldLSwitchingForwardClassFiberMap
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (z : mckayWormaldLSwitchingForwardClassFiber i) :
      mckayWormaldLSwitchingReverseClassFiber i := by
  let p := z.1.1
  let x := z.1.2
  let q := mckayWormaldLSwitchingTargetCarrier p.1.1 p.1.2 x z.2
  have hindex : mckayWormaldClassIndexOf q =
      mckayWormaldClassIndexPred i := by
    have h := mckayWormaldLSwitching_classIndex_eq_pred p.1.2 x z.2
    have hsource : mckayWormaldClassIndexOf p.1 = i := p.2
    simpa [q] using h.trans
      (congrArg mckayWormaldClassIndexPred hsource)
  have hqeq :
      q.1 =
        mckayWormaldLSwitching p.1.1 x.a x.a' x.b x.b' x.c x.c'
          z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 := by
    apply Subtype.ext
    rfl
  refine ⟨(⟨q, hindex⟩, x), ?_⟩
  constructor
  · rw [hqeq]
    exact mckayWormaldLSwitching_forwardPredicate_implies_reversePredicate
      p.1.1 x z.2
  · rw [hqeq]
    exact mckayWormaldLSwitching_targetDiagonal_eq_zero p.1.2 x z.2

/-- The inverse switching, from the reverse class fiber to the forward class fiber; requires
`ℓ > 0`. -/
noncomputable def mckayWormaldLSwitchingReverseClassFiberMap
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hi : 0 < i.1.1)
    (z : mckayWormaldLSwitchingReverseClassFiber i) :
      mckayWormaldLSwitchingForwardClassFiber i := by
  let q : FinitePairingOn (Fin n × Fin d) := z.1.1.1.1
  let hq : mckayWormaldTruncated q := z.1.1.1.2
  let x : mckayWormaldLSwitchingLabel n d := z.1.2
  let hx : mckayWormaldLSwitchingReversePredicate q x := z.2.1
  let hAA0 : pairingCellMultiplicity q x.a.1 x.a.1 = 0 := z.2.2
  let p : FinitePairingOn (Fin n × Fin d) :=
    mckayWormaldLSwitching q x.a x.b x.a' x.c x.b' x.c'
      (mckayWormaldSixPointsDistinct_reorder hx.1) hx.2.1 hx.2.2.1 hx.2.2.2.1
  let hp : mckayWormaldTruncated p :=
    mckayWormaldLSwitching_reverseTruncated q hq x hx hAA0
  have hindex :
      mckayWormaldClassIndexOf (⟨p, hp⟩ : mckayWormaldTruncatedCarrier n d) = i := by
    simpa [p, hp, q, hq, x, hx, hAA0] using
      (mckayWormaldLSwitching_reverseClassIndex_eq i hi q hq x hx hAA0 z.1.1.2)
  refine ⟨(⟨⟨p, hp⟩, hindex⟩, x), ?_⟩
  simpa [p, hp, q, hq, x, hx, hAA0] using
    (mckayWormaldLSwitching_reversePredicate_implies_forwardPredicate x hx)

/-- For `ℓ > 0`, the `l`-switching is a bijection between the forward class fiber of `i` and the
reverse class fiber. -/
noncomputable def mckayWormaldLSwitchingClassFiberEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (hi : 0 < i.1.1) :
    mckayWormaldLSwitchingForwardClassFiber i ≃
      mckayWormaldLSwitchingReverseClassFiber i where
  toFun := mckayWormaldLSwitchingForwardClassFiberMap
  invFun := mckayWormaldLSwitchingReverseClassFiberMap hi
  left_inv := by
    rintro ⟨⟨p, x⟩, hx⟩
    have hr := mckayWormaldLSwitching_forwardPredicate_implies_reversePredicate
      p.1.1 x hx
    have h := mckayWormaldLSwitching_inverse
      p.1.1 x.a x.a' x.b x.b' x.c x.c' hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
      (mckayWormaldSixPointsDistinct_reorder hx.1)
      hr.2.1 hr.2.2.1 hr.2.2.2.1
    have hpair :
        (mckayWormaldLSwitchingReverseClassFiberMap hi
          (mckayWormaldLSwitchingForwardClassFiberMap ⟨⟨p, x⟩, hx⟩)).1.1.1.1 =
          p.1.1 := by
      simpa [mckayWormaldLSwitchingForwardClassFiberMap,
        mckayWormaldLSwitchingReverseClassFiberMap,
        mckayWormaldLSwitchingTargetCarrier] using h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact hpair
    · simp [mckayWormaldLSwitchingForwardClassFiberMap,
        mckayWormaldLSwitchingReverseClassFiberMap]
  right_inv := by
    rintro ⟨⟨q, x⟩, hx⟩
    have hf := mckayWormaldLSwitching_reversePredicate_implies_forwardPredicate x hx.1
    have h := mckayWormaldLSwitching_inverse
      q.1.1 x.a x.b x.a' x.c x.b' x.c'
      (mckayWormaldSixPointsDistinct_reorder hx.1.1)
      hx.1.2.1 hx.1.2.2.1 hx.1.2.2.2.1
      hx.1.1
      hf.2.1 hf.2.2.1 hf.2.2.2.1
    have hpair :
        (mckayWormaldLSwitchingForwardClassFiberMap
          (mckayWormaldLSwitchingReverseClassFiberMap hi ⟨⟨q, x⟩, hx⟩)).1.1.1.1 =
          q.1.1 := by
      simpa [mckayWormaldLSwitchingForwardClassFiberMap,
        mckayWormaldLSwitchingReverseClassFiberMap,
        mckayWormaldLSwitchingTargetCarrier] using h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact hpair
    · simp [mckayWormaldLSwitchingForwardClassFiberMap,
        mckayWormaldLSwitchingReverseClassFiberMap]

/-- The forward class fiber as a sigma type over configurations. -/
def mckayWormaldLSwitchingForwardClassFiberSigmaEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldLSwitchingForwardClassFiber i ≃
      Σ p : mckayWormaldConfigurationClass i,
        {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingForwardPredicate p.1.1 x} := by
  refine
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    rfl
  · intro z
    rfl

/-- The reverse class fiber as a sigma type over configurations. -/
def mckayWormaldLSwitchingReverseClassFiberSigmaEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldLSwitchingReverseClassFiber i ≃
      Σ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
        {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
            pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0} := by
  refine
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    rfl
  · intro z
    rfl

/-- Double counting of `l`-switchings: for a class `i = (ℓ, δ, t)` with `ℓ > 0`, the forward
switchings summed over `C(i)` equal the reverse switchings (with no loop at `A`) summed over
`C(ℓ - 1, δ, t)`. -/
theorem mckayWormaldLSwitching_classFiber_card_eq_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (hi : 0 < i.1.1) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingForwardPredicate p.1.1 x}) =
      ∑ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
        Fintype.card
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
              pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0} := by
  have hcard := Fintype.card_congr
    (mckayWormaldLSwitchingClassFiberEquiv i hi)
  rw [Fintype.card_congr (mckayWormaldLSwitchingForwardClassFiberSigmaEquiv i),
    Fintype.card_congr (mckayWormaldLSwitchingReverseClassFiberSigmaEquiv i)] at hcard
  simpa only [Fintype.card_sigma] using hcard

lemma mckayWormaldLSwitching_forwardLabel_eq_of_abc_eq
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {x y : mckayWormaldLSwitchingLabel n d}
    (hx : mckayWormaldLSwitchingForwardPredicate p x)
    (hy : mckayWormaldLSwitchingForwardPredicate p y)
    (ha : x.a = y.a)
    (hb : x.b = y.b)
    (hc : x.c = y.c) :
    x = y := by
  cases x with
  | mk a a' b b' c c' =>
    cases y with
    | mk a₂ a'₂ b₂ b'₂ c₂ c'₂ =>
      simp_all [mckayWormaldLSwitchingForwardPredicate]

lemma mckayWormaldLSwitching_reverseLabel_eq_of_a_aPrime_bPrime_eq
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    {x y : mckayWormaldLSwitchingLabel n d}
    (hx : mckayWormaldLSwitchingReversePredicate q x)
    (hy : mckayWormaldLSwitchingReversePredicate q y)
    (ha : x.a = y.a)
    (ha' : x.a' = y.a')
    (hb' : x.b' = y.b') :
    x = y := by
  cases x with
  | mk a a' b b' c c' =>
    cases y with
    | mk a₂ a'₂ b₂ b'₂ c₂ c'₂ =>
      simp_all [mckayWormaldLSwitchingReversePredicate]

lemma mckayWormaldLSwitching_forwardLabel_injective
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective
      (fun x :
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingForwardPredicate p x} =>
        (x.1.a, x.1.b, x.1.c)) := by
  intro x y h
  apply Subtype.ext
  apply mckayWormaldLSwitching_forwardLabel_eq_of_abc_eq
    (p := p) x.2 y.2
  · exact congrArg Prod.fst h
  · exact congrArg (fun z => z.2.1) h
  · exact congrArg (fun z => z.2.2) h

lemma mckayWormaldLSwitching_reverseLabel_injective
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective
      (fun x :
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingReversePredicate q x} =>
        (x.1.a, x.1.a', x.1.b')) := by
  intro x y h
  apply Subtype.ext
  apply mckayWormaldLSwitching_reverseLabel_eq_of_a_aPrime_bPrime_eq
    (q := q) x.2 y.2
  · exact congrArg Prod.fst h
  · exact congrArg (fun z => z.2.1) h
  · exact congrArg (fun z => z.2.2) h

/-- The canonical (smaller) endpoints of the loops of `p`. -/
def mckayWormaldLoopEndpoint {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {a : Fin n × Fin d // a ∈ mckayWormaldLoopPairFinset p}

/-- Half-edges `b` whose mate lies in another cell joined to the cell of `b` by exactly one
link. -/
def mckayWormaldSingleLinkEndpoint {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {b : Fin n × Fin d //
    b.1 ≠ (p.1 b).1 ∧
      pairingCellMultiplicity p b.1 (p.1 b).1 = 1}

/-- Pairs of half-edges `x < y` at the same vertex. -/
def mckayWormaldSameCellPair (n d : ℕ) :=
  {z : (Fin n × Fin d) × (Fin n × Fin d) //
    z.1.1 = z.2.1 ∧ z.1 < z.2}

noncomputable instance mckayWormaldLoopEndpointFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldLoopEndpoint p) := by
  unfold mckayWormaldLoopEndpoint
  infer_instance

noncomputable instance mckayWormaldSingleLinkEndpointFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldSingleLinkEndpoint p) := by
  unfold mckayWormaldSingleLinkEndpoint
  infer_instance

noncomputable instance mckayWormaldSameCellPairFintype {n d : ℕ} :
    Fintype (mckayWormaldSameCellPair n d) := by
  unfold mckayWormaldSameCellPair
  infer_instance

/-- Same-cell pairs are a vertex together with two ports `i < j`. -/
noncomputable def mckayWormaldSameCellPairEquiv (n d : ℕ) :
    mckayWormaldSameCellPair n d ≃
      Fin n × {ij : Fin d × Fin d // ij.1 < ij.2} where
  toFun z :=
    ⟨z.1.1.1, ⟨(z.1.1.2, z.1.2.2), by
      have h := (Prod.mk_lt_mk.mp z.2.2)
      rcases h with h | h
      · have hne : ¬ z.1.1.1 < z.1.2.1 := by
          rw [z.2.1]
          exact lt_irrefl _
        exact False.elim (hne h.1)
      · exact h.2⟩⟩
  invFun z :=
    ⟨((z.1, z.2.1.1), (z.1, z.2.1.2)),
      ⟨rfl, by simpa [Prod.mk_lt_mk] using z.2.2⟩⟩
  left_inv z := by
    rcases z with ⟨⟨⟨v, i⟩, ⟨w, j⟩⟩, h⟩
    apply Subtype.ext
    have hvw : v = w := by
      simpa using h.1
    subst w
    rfl
  right_inv z := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · rfl

theorem mckayWormaldSameCellPair_card (n d : ℕ) :
    Fintype.card (mckayWormaldSameCellPair n d) = n * Nat.choose d 2 := by
  have hcard :
      Fintype.card {ij : Fin d × Fin d // ij.1 < ij.2} =
        ((Finset.univ : Finset (Fin d × Fin d)).filter
          (fun ij => ij.1 < ij.2)).card := by
    exact Fintype.card_of_subtype _ (by
      intro ij
      simp)
  have hchoose :
      ((Finset.univ : Finset (Fin d × Fin d)).filter
          (fun ij => ij.1 < ij.2)).card = Nat.choose d 2 := by
    simpa using (Fintype.card_product_filter_lt (α := Fin d))
  calc
    Fintype.card (mckayWormaldSameCellPair n d) =
        Fintype.card
          (Fin n × {ij : Fin d × Fin d // ij.1 < ij.2}) :=
      Fintype.card_congr (mckayWormaldSameCellPairEquiv n d)
    _ = Fintype.card (Fin n) *
        Fintype.card {ij : Fin d × Fin d // ij.1 < ij.2} :=
      Fintype.card_prod _ _
    _ = n * Fintype.card {ij : Fin d × Fin d // ij.1 < ij.2} := by
      rw [Fintype.card_fin]
    _ = n * ((Finset.univ : Finset (Fin d × Fin d)).filter
        (fun ij => ij.1 < ij.2)).card := by
      rw [hcard]
    _ = n * Nat.choose d 2 := by
      rw [hchoose]

/-- Half-edges regrouped by the cell pair `(u, v)` of the half-edge and its mate. -/
noncomputable def mckayWormaldPointCellFiberEquiv {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    (Fin n × Fin d) ≃
      Σ uv : Fin n × Fin n, pairingCellFiber p uv.1 uv.2 where
  toFun x :=
    ⟨(x.1, (p.1 x).1), ⟨x.2, rfl⟩⟩
  invFun z := (z.1.1, z.2.1)
  left_inv x := by
    apply Prod.ext
    · rfl
    · rfl
  right_inv z := by
    rcases z with ⟨⟨u, v⟩, ⟨i, hi⟩⟩
    have hi' : (p.1 (u, i)).1 = v := by
      simpa using hi
    subst v
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      rfl

theorem mckayWormaldPoint_card_eq_cellMultiplicity_sum {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (Fin n × Fin d) =
      ∑ uv : Fin n × Fin n, pairingCellMultiplicity p uv.1 uv.2 := by
  rw [Fintype.card_congr (mckayWormaldPointCellFiberEquiv p),
    Fintype.card_sigma]
  rfl

/-- All half-edges whose mate lies in the same cell (both endpoints of every loop). -/
def mckayWormaldLoopEndpointAll {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {x : Fin n × Fin d // (p.1 x).1 = x.1}

noncomputable instance mckayWormaldLoopEndpointAllFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldLoopEndpointAll p) := by
  unfold mckayWormaldLoopEndpointAll
  infer_instance

/-- The half-edges whose mate lies in the same cell, as a finset. -/
def mckayWormaldLoopEndpointFinset {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  (Finset.univ : Finset (Fin n × Fin d)).filter
    (fun x => (p.1 x).1 = x.1)

lemma mckayWormaldLoopEndpointFinset_eq_union {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldLoopEndpointFinset p =
      mckayWormaldLoopPairFinset p ∪
        (mckayWormaldLoopPairFinset p).image p.1 := by
  ext x
  simp only [mckayWormaldLoopEndpointFinset, mckayWormaldLoopPairFinset,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image]
  constructor
  · intro hx
    by_cases hlt : x < p.1 x
    · left
      exact ⟨hx, hlt⟩
    · right
      have hne : p.1 x ≠ x := by
        intro h
        exact p.property.2 x h
      have hnePort : (p.1 x).2 ≠ x.2 := by
        intro h
        apply hne
        exact Prod.ext hx h
      have hport : x.2 < (p.1 x).2 ∨ (p.1 x).2 < x.2 :=
        lt_or_gt_of_ne hnePort.symm
      have hport' : (p.1 x).2 < x.2 := by
        apply hport.resolve_left
        intro h
        apply hlt
        exact Prod.mk_lt_mk.mpr (Or.inr ⟨hx.symm.le, h⟩)
      have hgt : p.1 x < x := by
        exact Prod.mk_lt_mk.mpr (Or.inr ⟨hx.le, hport'⟩)
      have hloop :
          (p.1 (p.1 x)).1 = (p.1 x).1 ∧ p.1 x < p.1 (p.1 x) := by
        constructor
        · rw [p.property.1 x]
          exact hx.symm
        · rw [p.property.1 x]
          exact hgt
      refine ⟨p.1 x, hloop, ?_⟩
      exact p.property.1 x
  · intro hx
    rcases hx with hx | ⟨y, hy, hxy⟩
    · exact hx.1
    · rw [← hxy, p.property.1 y]
      exact hy.1.symm

lemma mckayWormaldLoopPairFinset_disjoint_image {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Disjoint (mckayWormaldLoopPairFinset p)
      ((mckayWormaldLoopPairFinset p).image p.1) := by
  apply Finset.disjoint_left.mpr
  intro x hx hximage
  rcases Finset.mem_image.mp hximage with ⟨y, hy, hxy⟩
  have hxy' : p.1 y = x := hxy
  have hylt : y < p.1 y := by
    exact (Finset.mem_filter.mp hy).2.2
  have hxlt : x < p.1 x := by
    exact (Finset.mem_filter.mp hx).2.2
  have hpx : p.1 x = y := by
    rw [← hxy']
    exact p.property.1 y
  have hyx : y < x := by
    rw [← hxy']
    exact hylt
  have hxy'' : x < y := by
    exact hxlt.trans_eq hpx
  exact (not_lt_of_ge (le_of_lt hxy'')) hyx

lemma mckayWormaldPairing_injective {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Function.Injective p.1 := by
  intro x y h
  calc
    x = p.1 (p.1 x) := (p.property.1 x).symm
    _ = p.1 (p.1 y) := congrArg p.1 h
    _ = y := p.property.1 y

theorem mckayWormaldLoopEndpointAll_card {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldLoopEndpointAll p) =
      2 * mckayWormaldLoopPairCount p := by
  have hcard :
      Fintype.card (mckayWormaldLoopEndpointAll p) =
        (mckayWormaldLoopEndpointFinset p).card := by
    exact Fintype.card_of_subtype _ (by
      intro x
      simp [mckayWormaldLoopEndpointFinset])
  rw [hcard, mckayWormaldLoopEndpointFinset_eq_union,
    Finset.card_union_of_disjoint (mckayWormaldLoopPairFinset_disjoint_image p),
    Finset.card_image_of_injective _ (mckayWormaldPairing_injective p),
    mckayWormaldLoopPairCount, mckayWormaldLoopPairFinset]
  ring

/-- Half-edges whose mate lies in a different cell joined to their own by exactly two links. -/
def mckayWormaldDoubleLinkEndpoint {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {x : Fin n × Fin d //
    x.1 ≠ (p.1 x).1 ∧
      pairingCellMultiplicity p x.1 (p.1 x).1 = 2}

/-- Ordered pairs of distinct cells `(u, v)` joined by exactly two links of `p`. -/
def mckayWormaldOrderedDoubleLinkIndex {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {uv : Fin n × Fin n //
    uv.1 ≠ uv.2 ∧ pairingCellMultiplicity p uv.1 uv.2 = 2}

/-- The canonical double-link cell pairs `u < v` of `p`. -/
def mckayWormaldCanonicalDoubleLinkIndex {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {uv : Fin n × Fin n // uv ∈ mckayWormaldDoubleLinkFinset p}

noncomputable instance mckayWormaldDoubleLinkEndpointFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDoubleLinkEndpoint p) := by
  unfold mckayWormaldDoubleLinkEndpoint
  infer_instance

noncomputable instance mckayWormaldOrderedDoubleLinkIndexFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldOrderedDoubleLinkIndex p) := by
  unfold mckayWormaldOrderedDoubleLinkIndex
  infer_instance

noncomputable instance mckayWormaldCanonicalDoubleLinkIndexFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldCanonicalDoubleLinkIndex p) := by
  unfold mckayWormaldCanonicalDoubleLinkIndex
  infer_instance

/-- Each double-link cell pair `{u, v}` occurs twice among ordered pairs, as `(u, v)` and
`(v, u)`. -/
noncomputable def mckayWormaldOrderedDoubleLinkIndexEquiv {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldOrderedDoubleLinkIndex p ≃
      mckayWormaldCanonicalDoubleLinkIndex p ⊕
        mckayWormaldCanonicalDoubleLinkIndex p where
  toFun i := by
    by_cases huv : i.1.1 < i.1.2
    · have hmem : (i.1.1, i.1.2) ∈ mckayWormaldDoubleLinkFinset p := by
        simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨huv, i.2.2⟩
      exact Sum.inl ⟨(i.1.1, i.1.2), hmem⟩
    · have hvu : i.1.2 < i.1.1 := by
        exact lt_of_le_of_ne (not_lt.mp huv) i.2.1.symm
      have hmem : (i.1.2, i.1.1) ∈ mckayWormaldDoubleLinkFinset p := by
        simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hvu, by
          rw [mckayWormald_pairingCellMultiplicity_comm p i.1.2 i.1.1]
          exact i.2.2⟩
      exact Sum.inr ⟨(i.1.2, i.1.1), hmem⟩
  invFun s := by
    rcases s with uv | uv
    · exact ⟨uv.1, by
        constructor
        · exact ne_of_lt ((Finset.mem_filter.mp uv.2).2.1)
        · exact (Finset.mem_filter.mp uv.2).2.2⟩
    · exact ⟨(uv.1.2, uv.1.1), by
        constructor
        · exact (ne_of_lt ((Finset.mem_filter.mp uv.2).2.1)).symm
        · rw [mckayWormald_pairingCellMultiplicity_comm p uv.1.2 uv.1.1]
          exact (Finset.mem_filter.mp uv.2).2.2⟩
  left_inv i := by
    rcases i with ⟨⟨u, v⟩, hi⟩
    by_cases huv : u < v
    · simp only [dite_eq_left huv]
      rfl
    · simp only [dite_eq_right huv]
      rfl
  right_inv s := by
    rcases s with uv | uv
    · have huv : uv.1.1 < uv.1.2 :=
        (Finset.mem_filter.mp uv.2).2.1
      simp only [dite_eq_left huv]
      rfl
    · have huv : uv.1.1 < uv.1.2 :=
        (Finset.mem_filter.mp uv.2).2.1
      have hvu : ¬ uv.1.2 < uv.1.1 := not_lt_of_ge huv.le
      simp only [dite_eq_right hvu]
      rfl

/-- Pairs of an ordered double-link cell pair `(u, v)` and a port of `u` linked into `v`. -/
def mckayWormaldDoubleLinkEndpointSigma {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  Σ uv : mckayWormaldOrderedDoubleLinkIndex p,
    pairingCellFiber p uv.1.1 uv.1.2

noncomputable instance mckayWormaldDoubleLinkEndpointSigmaFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDoubleLinkEndpointSigma p) := by
  unfold mckayWormaldDoubleLinkEndpointSigma
  infer_instance

/-- Double-link half-edges, regrouped by their ordered cell pair. -/
noncomputable def mckayWormaldDoubleLinkEndpointCellEquiv {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldDoubleLinkEndpoint p ≃
      mckayWormaldDoubleLinkEndpointSigma p := by
  let q : (Fin n × Fin n) → Prop := fun uv =>
    uv.1 ≠ uv.2 ∧ pairingCellMultiplicity p uv.1 uv.2 = 2
  have hsub :
      mckayWormaldDoubleLinkEndpoint p ≃
        {z : Σ uv : Fin n × Fin n, pairingCellFiber p uv.1 uv.2 // q z.1} :=
    Equiv.subtypeEquiv (mckayWormaldPointCellFiberEquiv p) (fun x => by
      rfl)
  exact hsub.trans (Equiv.subtypeSigmaEquiv
    (fun uv : Fin n × Fin n => pairingCellFiber p uv.1 uv.2) q)

theorem mckayWormaldDoubleLinkEndpoint_card {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDoubleLinkEndpoint p) =
      4 * mckayWormaldDoubleLinkCount p := by
  let f : mckayWormaldOrderedDoubleLinkIndex p → ℕ := fun uv =>
    Fintype.card (pairingCellFiber p uv.1.1 uv.1.2)
  let g : mckayWormaldCanonicalDoubleLinkIndex p ⊕
      mckayWormaldCanonicalDoubleLinkIndex p → ℕ
    | Sum.inl uv => Fintype.card (pairingCellFiber p uv.1.1 uv.1.2)
    | Sum.inr uv => Fintype.card (pairingCellFiber p uv.1.2 uv.1.1)
  have hsum :
      (∑ uv : mckayWormaldOrderedDoubleLinkIndex p, f uv) =
        ∑ s : mckayWormaldCanonicalDoubleLinkIndex p ⊕
          mckayWormaldCanonicalDoubleLinkIndex p, g s := by
    apply Fintype.sum_equiv (mckayWormaldOrderedDoubleLinkIndexEquiv p) f g
    intro uv
    by_cases huv : uv.1.1 < uv.1.2
    · simp [f, g, mckayWormaldOrderedDoubleLinkIndexEquiv, huv]
    · simp [f, g, mckayWormaldOrderedDoubleLinkIndexEquiv, huv]
  have hcard_index :
      Fintype.card (mckayWormaldCanonicalDoubleLinkIndex p) =
        mckayWormaldDoubleLinkCount p := by
    unfold mckayWormaldCanonicalDoubleLinkIndex mckayWormaldDoubleLinkCount
    exact Fintype.card_of_subtype _ (by
      intro uv
      simp)
  have hleft :
      ∀ uv : mckayWormaldCanonicalDoubleLinkIndex p,
        Fintype.card (pairingCellFiber p uv.1.1 uv.1.2) = 2 := by
    intro uv
    change pairingCellMultiplicity p uv.1.1 uv.1.2 = 2
    exact (Finset.mem_filter.mp uv.2).2.2
  have hright :
      ∀ uv : mckayWormaldCanonicalDoubleLinkIndex p,
        Fintype.card (pairingCellFiber p uv.1.2 uv.1.1) = 2 := by
    intro uv
    change pairingCellMultiplicity p uv.1.2 uv.1.1 = 2
    rw [mckayWormald_pairingCellMultiplicity_comm p uv.1.2 uv.1.1]
    exact (Finset.mem_filter.mp uv.2).2.2
  calc
    Fintype.card (mckayWormaldDoubleLinkEndpoint p) =
        Fintype.card (mckayWormaldDoubleLinkEndpointSigma p) :=
      Fintype.card_congr (mckayWormaldDoubleLinkEndpointCellEquiv p)
    _ = ∑ uv : mckayWormaldOrderedDoubleLinkIndex p, f uv := by
      unfold mckayWormaldDoubleLinkEndpointSigma f
      rw [Fintype.card_sigma]
    _ = ∑ s : mckayWormaldCanonicalDoubleLinkIndex p ⊕
          mckayWormaldCanonicalDoubleLinkIndex p, g s := hsum
    _ = (∑ uv : mckayWormaldCanonicalDoubleLinkIndex p,
        Fintype.card (pairingCellFiber p uv.1.1 uv.1.2)) +
        ∑ uv : mckayWormaldCanonicalDoubleLinkIndex p,
          Fintype.card (pairingCellFiber p uv.1.2 uv.1.1) := by
      unfold g
      rw [Fintype.sum_sum_type]
    _ = (∑ uv : mckayWormaldCanonicalDoubleLinkIndex p, 2) +
        ∑ uv : mckayWormaldCanonicalDoubleLinkIndex p, 2 := by
      rw [Finset.sum_congr rfl (fun uv huv => hleft uv),
        Finset.sum_congr rfl (fun uv huv => hright uv)]
    _ = 4 * mckayWormaldDoubleLinkCount p := by
      simp [hcard_index, mckayWormaldDoubleLinkCount, Nat.mul_comm]; omega

/-- Half-edges whose mate lies in a different cell joined to their own by exactly three links. -/
def mckayWormaldTripleLinkEndpoint {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {x : Fin n × Fin d //
    x.1 ≠ (p.1 x).1 ∧
      pairingCellMultiplicity p x.1 (p.1 x).1 = 3}

/-- Ordered pairs of distinct cells `(u, v)` joined by exactly three links of `p`. -/
def mckayWormaldOrderedTripleLinkIndex {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {uv : Fin n × Fin n //
    uv.1 ≠ uv.2 ∧ pairingCellMultiplicity p uv.1 uv.2 = 3}

/-- The canonical triple-link cell pairs `u < v` of `p`. -/
def mckayWormaldCanonicalTripleLinkIndex {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {uv : Fin n × Fin n // uv ∈ mckayWormaldTripleLinkFinset p}

noncomputable instance mckayWormaldTripleLinkEndpointFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldTripleLinkEndpoint p) := by
  unfold mckayWormaldTripleLinkEndpoint
  infer_instance

noncomputable instance mckayWormaldOrderedTripleLinkIndexFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldOrderedTripleLinkIndex p) := by
  unfold mckayWormaldOrderedTripleLinkIndex
  infer_instance

noncomputable instance mckayWormaldCanonicalTripleLinkIndexFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldCanonicalTripleLinkIndex p) := by
  unfold mckayWormaldCanonicalTripleLinkIndex
  infer_instance

/-- Each triple-link cell pair `{u, v}` occurs twice among ordered pairs, as `(u, v)` and
`(v, u)`. -/
noncomputable def mckayWormaldOrderedTripleLinkIndexEquiv {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldOrderedTripleLinkIndex p ≃
      mckayWormaldCanonicalTripleLinkIndex p ⊕
        mckayWormaldCanonicalTripleLinkIndex p where
  toFun i := by
    by_cases huv : i.1.1 < i.1.2
    · have hmem : (i.1.1, i.1.2) ∈ mckayWormaldTripleLinkFinset p := by
        simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨huv, i.2.2⟩
      exact Sum.inl ⟨(i.1.1, i.1.2), hmem⟩
    · have hvu : i.1.2 < i.1.1 := by
        exact lt_of_le_of_ne (not_lt.mp huv) i.2.1.symm
      have hmem : (i.1.2, i.1.1) ∈ mckayWormaldTripleLinkFinset p := by
        simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hvu, by
          rw [mckayWormald_pairingCellMultiplicity_comm p i.1.2 i.1.1]
          exact i.2.2⟩
      exact Sum.inr ⟨(i.1.2, i.1.1), hmem⟩
  invFun s := by
    rcases s with uv | uv
    · exact ⟨uv.1, by
        constructor
        · exact ne_of_lt ((Finset.mem_filter.mp uv.2).2.1)
        · exact (Finset.mem_filter.mp uv.2).2.2⟩
    · exact ⟨(uv.1.2, uv.1.1), by
        constructor
        · exact (ne_of_lt ((Finset.mem_filter.mp uv.2).2.1)).symm
        · rw [mckayWormald_pairingCellMultiplicity_comm p uv.1.2 uv.1.1]
          exact (Finset.mem_filter.mp uv.2).2.2⟩
  left_inv i := by
    rcases i with ⟨⟨u, v⟩, hi⟩
    by_cases huv : u < v
    · simp only [dite_eq_left huv]
      rfl
    · simp only [dite_eq_right huv]
      rfl
  right_inv s := by
    rcases s with uv | uv
    · have huv : uv.1.1 < uv.1.2 :=
        (Finset.mem_filter.mp uv.2).2.1
      simp only [dite_eq_left huv]
      rfl
    · have huv : uv.1.1 < uv.1.2 :=
        (Finset.mem_filter.mp uv.2).2.1
      have hvu : ¬ uv.1.2 < uv.1.1 := not_lt_of_ge huv.le
      simp only [dite_eq_right hvu]
      rfl

/-- Pairs of an ordered triple-link cell pair `(u, v)` and a port of `u` linked into `v`. -/
def mckayWormaldTripleLinkEndpointSigma {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  Σ uv : mckayWormaldOrderedTripleLinkIndex p,
    pairingCellFiber p uv.1.1 uv.1.2

noncomputable instance mckayWormaldTripleLinkEndpointSigmaFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldTripleLinkEndpointSigma p) := by
  unfold mckayWormaldTripleLinkEndpointSigma
  infer_instance

/-- Triple-link half-edges, regrouped by their ordered cell pair. -/
noncomputable def mckayWormaldTripleLinkEndpointCellEquiv {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldTripleLinkEndpoint p ≃
      mckayWormaldTripleLinkEndpointSigma p := by
  let q : (Fin n × Fin n) → Prop := fun uv =>
    uv.1 ≠ uv.2 ∧ pairingCellMultiplicity p uv.1 uv.2 = 3
  have hsub :
      mckayWormaldTripleLinkEndpoint p ≃
        {z : Σ uv : Fin n × Fin n, pairingCellFiber p uv.1 uv.2 // q z.1} :=
    Equiv.subtypeEquiv (mckayWormaldPointCellFiberEquiv p) (fun x => by
      rfl)
  exact hsub.trans (Equiv.subtypeSigmaEquiv
    (fun uv : Fin n × Fin n => pairingCellFiber p uv.1 uv.2) q)

theorem mckayWormaldTripleLinkEndpoint_card {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldTripleLinkEndpoint p) =
      6 * mckayWormaldTripleLinkCount p := by
  let f : mckayWormaldOrderedTripleLinkIndex p → ℕ := fun uv =>
    Fintype.card (pairingCellFiber p uv.1.1 uv.1.2)
  let g : mckayWormaldCanonicalTripleLinkIndex p ⊕
      mckayWormaldCanonicalTripleLinkIndex p → ℕ
    | Sum.inl uv => Fintype.card (pairingCellFiber p uv.1.1 uv.1.2)
    | Sum.inr uv => Fintype.card (pairingCellFiber p uv.1.2 uv.1.1)
  have hsum :
      (∑ uv : mckayWormaldOrderedTripleLinkIndex p, f uv) =
        ∑ s : mckayWormaldCanonicalTripleLinkIndex p ⊕
          mckayWormaldCanonicalTripleLinkIndex p, g s := by
    apply Fintype.sum_equiv (mckayWormaldOrderedTripleLinkIndexEquiv p) f g
    intro uv
    by_cases huv : uv.1.1 < uv.1.2
    · simp [f, g, mckayWormaldOrderedTripleLinkIndexEquiv, huv]
    · simp [f, g, mckayWormaldOrderedTripleLinkIndexEquiv, huv]
  have hcard_index :
      Fintype.card (mckayWormaldCanonicalTripleLinkIndex p) =
        mckayWormaldTripleLinkCount p := by
    unfold mckayWormaldCanonicalTripleLinkIndex mckayWormaldTripleLinkCount
    exact Fintype.card_of_subtype _ (by
      intro uv
      simp)
  have hleft :
      ∀ uv : mckayWormaldCanonicalTripleLinkIndex p,
        Fintype.card (pairingCellFiber p uv.1.1 uv.1.2) = 3 := by
    intro uv
    change pairingCellMultiplicity p uv.1.1 uv.1.2 = 3
    exact (Finset.mem_filter.mp uv.2).2.2
  have hright :
      ∀ uv : mckayWormaldCanonicalTripleLinkIndex p,
        Fintype.card (pairingCellFiber p uv.1.2 uv.1.1) = 3 := by
    intro uv
    change pairingCellMultiplicity p uv.1.2 uv.1.1 = 3
    rw [mckayWormald_pairingCellMultiplicity_comm p uv.1.2 uv.1.1]
    exact (Finset.mem_filter.mp uv.2).2.2
  calc
    Fintype.card (mckayWormaldTripleLinkEndpoint p) =
        Fintype.card (mckayWormaldTripleLinkEndpointSigma p) :=
      Fintype.card_congr (mckayWormaldTripleLinkEndpointCellEquiv p)
    _ = ∑ uv : mckayWormaldOrderedTripleLinkIndex p, f uv := by
      unfold mckayWormaldTripleLinkEndpointSigma f
      rw [Fintype.card_sigma]
    _ = ∑ s : mckayWormaldCanonicalTripleLinkIndex p ⊕
          mckayWormaldCanonicalTripleLinkIndex p, g s := hsum
    _ = (∑ uv : mckayWormaldCanonicalTripleLinkIndex p,
        Fintype.card (pairingCellFiber p uv.1.1 uv.1.2)) +
        ∑ uv : mckayWormaldCanonicalTripleLinkIndex p,
          Fintype.card (pairingCellFiber p uv.1.2 uv.1.1) := by
      unfold g
      rw [Fintype.sum_sum_type]
    _ = (∑ uv : mckayWormaldCanonicalTripleLinkIndex p, 3) +
        ∑ uv : mckayWormaldCanonicalTripleLinkIndex p, 3 := by
      rw [Finset.sum_congr rfl (fun uv huv => hleft uv),
        Finset.sum_congr rfl (fun uv huv => hright uv)]
    _ = 6 * mckayWormaldTripleLinkCount p := by
      simp [hcard_index, mckayWormaldTripleLinkCount, Nat.mul_comm]; omega

theorem mckayWormaldSingleLinkEndpoint_card {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p) :
    Fintype.card (mckayWormaldSingleLinkEndpoint p) =
      Fintype.card (Fin n × Fin d) -
        2 * mckayWormaldLoopPairCount p -
        4 * mckayWormaldDoubleLinkCount p -
        6 * mckayWormaldTripleLinkCount p := by
  let bad : (Fin n × Fin d) → Prop := fun x =>
    (p.1 x).1 = x.1 ∨
      (x.1 ≠ (p.1 x).1 ∧
        pairingCellMultiplicity p x.1 (p.1 x).1 = 2) ∨
      (x.1 ≠ (p.1 x).1 ∧
        pairingCellMultiplicity p x.1 (p.1 x).1 = 3)
  have hpred : ∀ x : Fin n × Fin d,
      (¬ bad x) ↔
        (x.1 ≠ (p.1 x).1 ∧
          pairingCellMultiplicity p x.1 (p.1 x).1 = 1) := by
    intro x
    constructor
    · intro h
      change ¬ ((p.1 x).1 = x.1 ∨
        (x.1 ≠ (p.1 x).1 ∧
          pairingCellMultiplicity p x.1 (p.1 x).1 = 2) ∨
        (x.1 ≠ (p.1 x).1 ∧
          pairingCellMultiplicity p x.1 (p.1 x).1 = 3)) at h
      have hne : x.1 ≠ (p.1 x).1 := by
        intro heq
        apply h
        exact Or.inl heq.symm
      have hpos : 0 < pairingCellMultiplicity p x.1 (p.1 x).1 := by
        change 0 < Fintype.card
          (pairingCellFiber p x.1 (p.1 x).1)
        exact Fintype.card_pos_iff.mpr ⟨⟨x.2, rfl⟩⟩
      have hupper : pairingCellMultiplicity p x.1 (p.1 x).1 ≤ 3 := by
        rcases lt_or_gt_of_ne hne with huv | hvu
        · exact ht.2 x.1 (p.1 x).1 huv
        · rw [mckayWormald_pairingCellMultiplicity_comm p x.1 (p.1 x).1]
          exact ht.2 (p.1 x).1 x.1 hvu
      have hnot2 :
          pairingCellMultiplicity p x.1 (p.1 x).1 ≠ 2 := by
        intro h2
        apply h
        exact Or.inr (Or.inl ⟨hne, h2⟩)
      have hnot3 :
          pairingCellMultiplicity p x.1 (p.1 x).1 ≠ 3 := by
        intro h3
        apply h
        exact Or.inr (Or.inr ⟨hne, h3⟩)
      constructor
      · exact hne
      · let m : ℕ := pairingCellMultiplicity p x.1 (p.1 x).1
        have hmpos : 0 < m := by simpa [m] using hpos
        have hmupper : m ≤ 3 := by simpa [m] using hupper
        have hmnot2 : m ≠ 2 := by simpa [m] using hnot2
        have hmnot3 : m ≠ 3 := by simpa [m] using hnot3
        have hmone : m = 1 := by omega
        simpa [m] using hmone
    · intro hs
      change ¬ ((p.1 x).1 = x.1 ∨
        (x.1 ≠ (p.1 x).1 ∧
          pairingCellMultiplicity p x.1 (p.1 x).1 = 2) ∨
        (x.1 ≠ (p.1 x).1 ∧
          pairingCellMultiplicity p x.1 (p.1 x).1 = 3))
      intro h
      rcases h with hloop | hdouble | htriple
      · exact hs.1 hloop.symm
      · omega
      · omega
  have hbad_card :
      Fintype.card {x : Fin n × Fin d // bad x} =
        Fintype.card (mckayWormaldLoopEndpointAll p) +
          Fintype.card (mckayWormaldDoubleLinkEndpoint p) +
            Fintype.card (mckayWormaldTripleLinkEndpoint p) := by
    have hdt :
        Disjoint
          (fun x : Fin n × Fin d =>
            x.1 ≠ (p.1 x).1 ∧
              pairingCellMultiplicity p x.1 (p.1 x).1 = 2)
          (fun x : Fin n × Fin d =>
            x.1 ≠ (p.1 x).1 ∧
              pairingCellMultiplicity p x.1 (p.1 x).1 = 3) := by
      rw [disjoint_iff]
      apply le_antisymm
      · intro x hx
        rcases hx with ⟨hdouble, htriple⟩
        omega
      · exact bot_le
    have hldt :
        Disjoint
          (fun x : Fin n × Fin d => (p.1 x).1 = x.1)
          (fun x : Fin n × Fin d =>
            (x.1 ≠ (p.1 x).1 ∧
              pairingCellMultiplicity p x.1 (p.1 x).1 = 2) ∨
            (x.1 ≠ (p.1 x).1 ∧
              pairingCellMultiplicity p x.1 (p.1 x).1 = 3)) := by
      rw [disjoint_iff]
      apply le_antisymm
      · intro x hx
        rcases hx with ⟨hloop, hrest⟩
        rcases hrest with hdouble | htriple
        · exact hdouble.1 hloop.symm
        · exact htriple.1 hloop.symm
      · exact bot_le
    change Fintype.card
        {x : Fin n × Fin d //
          (p.1 x).1 = x.1 ∨
            (x.1 ≠ (p.1 x).1 ∧
              pairingCellMultiplicity p x.1 (p.1 x).1 = 2) ∨
            (x.1 ≠ (p.1 x).1 ∧
              pairingCellMultiplicity p x.1 (p.1 x).1 = 3)} =
      _
    calc
      _ = Fintype.card {x : Fin n × Fin d // (p.1 x).1 = x.1} +
            Fintype.card {x : Fin n × Fin d //
              (x.1 ≠ (p.1 x).1 ∧
                pairingCellMultiplicity p x.1 (p.1 x).1 = 2) ∨
              (x.1 ≠ (p.1 x).1 ∧
                pairingCellMultiplicity p x.1 (p.1 x).1 = 3)} := by
        exact Fintype.card_subtype_or_disjoint _ _ hldt
      _ = (Fintype.card {x : Fin n × Fin d // (p.1 x).1 = x.1} +
            Fintype.card {x : Fin n × Fin d //
              x.1 ≠ (p.1 x).1 ∧
                pairingCellMultiplicity p x.1 (p.1 x).1 = 2}) +
            Fintype.card {x : Fin n × Fin d //
              x.1 ≠ (p.1 x).1 ∧
                pairingCellMultiplicity p x.1 (p.1 x).1 = 3} := by
        rw [Fintype.card_subtype_or_disjoint _ _ hdt, Nat.add_assoc]
      _ = _ := by
        congr 1
  have hsingle_equiv :
      {x : Fin n × Fin d // ¬ bad x} ≃
        mckayWormaldSingleLinkEndpoint p := by
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro x
    exact hpred x
  calc
    Fintype.card (mckayWormaldSingleLinkEndpoint p) =
        Fintype.card {x : Fin n × Fin d // ¬ bad x} :=
      (Fintype.card_congr hsingle_equiv).symm
    _ = Fintype.card (Fin n × Fin d) -
        Fintype.card {x : Fin n × Fin d // bad x} :=
      Fintype.card_subtype_compl bad
    _ = Fintype.card (Fin n × Fin d) -
        (Fintype.card (mckayWormaldLoopEndpointAll p) +
          Fintype.card (mckayWormaldDoubleLinkEndpoint p) +
            Fintype.card (mckayWormaldTripleLinkEndpoint p)) := by
      rw [hbad_card]
    _ = Fintype.card (Fin n × Fin d) -
        2 * mckayWormaldLoopPairCount p -
        4 * mckayWormaldDoubleLinkCount p -
        6 * mckayWormaldTripleLinkCount p := by
      rw [mckayWormaldLoopEndpointAll_card,
        mckayWormaldDoubleLinkEndpoint_card,
        mckayWormaldTripleLinkEndpoint_card]
      omega

theorem mckayWormaldSingleLinkEndpoint_card_of_tripleLinkCount_eq_zero {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (htr : mckayWormaldTripleLinkCount p = 0) :
    Fintype.card (mckayWormaldSingleLinkEndpoint p) =
      Fintype.card (Fin n × Fin d) -
        2 * mckayWormaldLoopPairCount p -
        4 * mckayWormaldDoubleLinkCount p := by
  rw [mckayWormaldSingleLinkEndpoint_card ht, htr]
  omega

/-- Forward initial choices at `p`: a loop endpoint `a` and two single-link half-edges `b`, `c`. -/
def mckayWormaldLSwitchingForwardInitialChoice {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  mckayWormaldLoopEndpoint p ×
    mckayWormaldSingleLinkEndpoint p ×
      mckayWormaldSingleLinkEndpoint p

/-- Reverse initial choices at `q`: two ports `a < a'` at one vertex and a single-link half-edge
`b'`. -/
def mckayWormaldLSwitchingReverseInitialChoice {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :=
  mckayWormaldSameCellPair n d × mckayWormaldSingleLinkEndpoint q

noncomputable instance mckayWormaldLSwitchingForwardInitialChoiceFintype
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldLSwitchingForwardInitialChoice p) := by
  unfold mckayWormaldLSwitchingForwardInitialChoice
  infer_instance

noncomputable instance mckayWormaldLSwitchingReverseInitialChoiceFintype
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldLSwitchingReverseInitialChoice q) := by
  unfold mckayWormaldLSwitchingReverseInitialChoice
  infer_instance

theorem mckayWormaldLSwitchingForwardInitialChoice_card_of_tripleLinkCount_eq_zero
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (htr : mckayWormaldTripleLinkCount p = 0) :
    Fintype.card (mckayWormaldLSwitchingForwardInitialChoice p) =
      mckayWormaldLoopPairCount p *
        (Fintype.card (Fin n × Fin d) -
          2 * mckayWormaldLoopPairCount p -
          4 * mckayWormaldDoubleLinkCount p) ^ 2 := by
  have hloop :
      Fintype.card (mckayWormaldLoopEndpoint p) =
        mckayWormaldLoopPairCount p := by
    unfold mckayWormaldLoopEndpoint mckayWormaldLoopPairCount
    exact Fintype.card_of_subtype _ (by
      intro x
      simp)
  simp only [mckayWormaldLSwitchingForwardInitialChoice, Fintype.card_prod]
  rw [hloop, mckayWormaldSingleLinkEndpoint_card_of_tripleLinkCount_eq_zero ht htr]
  simp [pow_two]

theorem mckayWormaldLSwitchingReverseInitialChoice_card_of_tripleLinkCount_eq_zero
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card (mckayWormaldLSwitchingReverseInitialChoice q) =
      (n * Nat.choose d 2) *
        (Fintype.card (Fin n × Fin d) -
          2 * mckayWormaldLoopPairCount q -
          4 * mckayWormaldDoubleLinkCount q) := by
  simp only [mckayWormaldLSwitchingReverseInitialChoice, Fintype.card_prod]
  rw [mckayWormaldSameCellPair_card,
    mckayWormaldSingleLinkEndpoint_card_of_tripleLinkCount_eq_zero ht htr]
  simp [Fintype.card_prod]

theorem mckayWormaldLSwitchingForwardInitialChoice_card_of_class_zeroTriple
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hi : i.2.2.1 = 0)
    (p : mckayWormaldConfigurationClass i) :
    Fintype.card (mckayWormaldLSwitchingForwardInitialChoice p.1.1) =
      i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 := by
  have htr : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p, hi]
  have hcard :=
    mckayWormaldLSwitchingForwardInitialChoice_card_of_tripleLinkCount_eq_zero
      (p := p.1.1) p.1.2 htr
  have hloop := mckayWormaldConfigurationClass_loopCount_eq i p
  have hdouble := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
  simpa [hloop, hdouble, Fintype.card_prod] using hcard

theorem mckayWormaldLSwitchingReverseInitialChoice_card_of_class_pred_zeroTriple
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0)
    (q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) :
    Fintype.card (mckayWormaldLSwitchingReverseInitialChoice q.1.1) =
      n * Nat.choose d 2 *
        (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) := by
  have htrPred :=
    mckayWormaldConfigurationClass_tripleLinkCount_eq
      (mckayWormaldClassIndexPred i) q
  have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
    simpa [mckayWormaldClassIndexPred, hzero] using htrPred
  have hcard :=
    mckayWormaldLSwitchingReverseInitialChoice_card_of_tripleLinkCount_eq_zero
      (q := q.1.1) q.1.2 htr
  have hloop :=
    mckayWormaldConfigurationClass_loopCount_eq
      (mckayWormaldClassIndexPred i) q
  have hdouble :=
    mckayWormaldConfigurationClass_doubleLinkCount_eq
      (mckayWormaldClassIndexPred i) q
  simpa [hloop, hdouble, mckayWormaldClassIndexPred, Fintype.card_prod] using hcard

/-- A valid forward label determines the forward initial choice `(a, b, c)`. -/
noncomputable def mckayWormaldLSwitchingForwardInitialChoiceMap {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : {x : mckayWormaldLSwitchingLabel n d //
      mckayWormaldLSwitchingForwardPredicate p x}) :
    mckayWormaldLSwitchingForwardInitialChoice p := by
  refine ⟨⟨z.1.a, ?_⟩, ⟨⟨z.1.b, ?_⟩, ⟨z.1.c, ?_⟩⟩⟩
  · rcases z.2 with ⟨hpoints, hpa, hpb, hpc, hloop, hlt, hlinkB, hlinkC,
      hnewAB, hnewAC, hnewBC, hcells, hAB0, hAC0, hBB'1, hCC'1, hB'C'0⟩
    simp only [mckayWormaldLoopPairFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rw [hpa]
      exact hloop.symm
    · rw [hpa]
      exact hlt
  · rcases z.2 with ⟨hpoints, hpa, hpb, hpc, hloop, hlt, hlinkB, hlinkC,
      hnewAB, hnewAC, hnewBC, hcells, hAB0, hAC0, hBB'1, hCC'1, hB'C'0⟩
    constructor
    · rw [hpb]
      exact hlinkB
    · rw [hpb]
      exact hBB'1
  · rcases z.2 with ⟨hpoints, hpa, hpb, hpc, hloop, hlt, hlinkB, hlinkC,
      hnewAB, hnewAC, hnewBC, hcells, hAB0, hAC0, hBB'1, hCC'1, hB'C'0⟩
    constructor
    · rw [hpc]
      exact hlinkC
    · rw [hpc]
      exact hCC'1

/-- A valid reverse label determines the reverse initial choice `((a, a'), b')`. -/
noncomputable def mckayWormaldLSwitchingReverseInitialChoiceMap {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (z : {x : mckayWormaldLSwitchingLabel n d //
      mckayWormaldLSwitchingReversePredicate q x}) :
    mckayWormaldLSwitchingReverseInitialChoice q := by
  refine ⟨⟨(z.1.a, z.1.a'), ?_⟩, ⟨z.1.b', ?_⟩⟩
  · rcases z.2 with ⟨hpoints, hqa, hqa', hqb', hloop, hlt, hnewAB,
      hnewAC, hnewBC, hlinkB, hlinkC, hcells, hABq1, hACq1, hBB'q0,
      hCC'q0, hB'C'q1⟩
    exact ⟨hloop, hlt⟩
  · rcases z.2 with ⟨hpoints, hqa, hqa', hqb', hloop, hlt, hnewAB,
      hnewAC, hnewBC, hlinkB, hlinkC, hcells, hABq1, hACq1, hBB'q0,
      hCC'q0, hB'C'q1⟩
    constructor
    · rw [hqb']
      exact hnewBC
    · rw [hqb']
      exact hB'C'q1

lemma mckayWormaldLSwitchingForwardInitialChoiceMap_injective {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective
      (mckayWormaldLSwitchingForwardInitialChoiceMap (p := p)) := by
  intro x y h
  have hcoords :
      (x.1.a, x.1.b, x.1.c) = (y.1.a, y.1.b, y.1.c) := by
    apply Prod.ext
    · simpa [mckayWormaldLSwitchingForwardInitialChoiceMap] using
        congrArg (fun z => z.1.1) h
    · apply Prod.ext
      · simpa [mckayWormaldLSwitchingForwardInitialChoiceMap] using
          congrArg (fun z => z.2.1.1) h
      · simpa [mckayWormaldLSwitchingForwardInitialChoiceMap] using
          congrArg (fun z => z.2.2.1) h
  exact mckayWormaldLSwitching_forwardLabel_injective hcoords

lemma mckayWormaldLSwitchingReverseInitialChoiceMap_injective {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective
      (mckayWormaldLSwitchingReverseInitialChoiceMap (q := q)) := by
  intro x y h
  have hcoords :
      (x.1.a, x.1.a', x.1.b') = (y.1.a, y.1.a', y.1.b') := by
    apply Prod.ext
    · simpa [mckayWormaldLSwitchingReverseInitialChoiceMap] using
        congrArg (fun z => z.1.1.1) h
    · apply Prod.ext
      · simpa [mckayWormaldLSwitchingReverseInitialChoiceMap] using
          congrArg (fun z => z.1.1.2) h
      · simpa [mckayWormaldLSwitchingReverseInitialChoiceMap] using
          congrArg (fun z => z.2.1) h
  exact mckayWormaldLSwitching_reverseLabel_injective hcoords

/-- Summed over the class `(ℓ, δ, 0)`, the number of forward `l`-switchings is at most
`|C(ℓ, δ, 0)| · ℓ R²`, `R = n d - 2ℓ - 4δ`. -/
theorem mckayWormaldLSwitching_forwardClassFiber_card_le_initialChoices
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldLSwitchingLabel n d //
        mckayWormaldLSwitchingForwardPredicate p.1.1 x}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldLSwitchingLabel n d //
        mckayWormaldLSwitchingForwardPredicate p.1.1 x} ≤
        i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 := by
    intro p
    calc
      _ ≤ Fintype.card (mckayWormaldLSwitchingForwardInitialChoice p.1.1) :=
        Fintype.card_le_of_injective
          (mckayWormaldLSwitchingForwardInitialChoiceMap (p := p.1.1))
          (mckayWormaldLSwitchingForwardInitialChoiceMap_injective (p := p.1.1))
      _ = _ :=
        mckayWormaldLSwitchingForwardInitialChoice_card_of_class_zeroTriple i hzero p
  calc
    _ ≤ ∑ _p : mckayWormaldConfigurationClass i,
        i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ = _ := by
      simp

/-- Summed over the class `(ℓ - 1, δ, 0)`, the number of reverse `l`-switchings is at most
`|C(ℓ - 1, δ, 0)| · n C(d, 2) R'`, `R' = n d - 2(ℓ - 1) - 4δ`. -/
theorem mckayWormaldLSwitching_reverseClassFiber_card_le_initialChoices
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    (∑ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
      Fintype.card {x : mckayWormaldLSwitchingLabel n d //
        mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
          pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0}) ≤
      Fintype.card (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) *
        (n * Nat.choose d 2 *
          (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1)) := by
  have hterm : ∀ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
      Fintype.card {x : mckayWormaldLSwitchingLabel n d //
        mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
          pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0} ≤
        n * Nat.choose d 2 *
          (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) := by
    intro q
    let f :
        {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
            pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0} →
          mckayWormaldLSwitchingReverseInitialChoice q.1.1 :=
      fun z =>
        mckayWormaldLSwitchingReverseInitialChoiceMap (q := q.1.1)
          ⟨z.1, z.2.1⟩
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have hxy' :
          (⟨x.1, x.2.1⟩ :
            {z : mckayWormaldLSwitchingLabel n d //
              mckayWormaldLSwitchingReversePredicate q.1.1 z}) =
            ⟨y.1, y.2.1⟩ := by
        exact
          (mckayWormaldLSwitchingReverseInitialChoiceMap_injective
            (q := q.1.1)) hxy
      exact congrArg
        (fun z : {z : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingReversePredicate q.1.1 z} => z.1) hxy'
    calc
      _ ≤ Fintype.card (mckayWormaldLSwitchingReverseInitialChoice q.1.1) :=
        Fintype.card_le_of_injective f hf
      _ = _ :=
        mckayWormaldLSwitchingReverseInitialChoice_card_of_class_pred_zeroTriple
          i hzero q
  calc
    _ ≤ ∑ _q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
        n * Nat.choose d 2 *
          (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = _ := by
      simp

theorem mckayWormaldLSwitching_forwardBadChoice_card_b_eq_c
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.2.1.1 = z.2.2.1} =
      Fintype.card (mckayWormaldLoopEndpoint p) *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let e :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.2.1.1 = z.2.2.1} ≃
        mckayWormaldLoopEndpoint p × mckayWormaldSingleLinkEndpoint p :=
    { toFun := fun z => (z.1.1, z.1.2.1)
      invFun := fun z => ⟨(z.1, (z.2, z.2)), rfl⟩
      left_inv := by
        intro z
        rcases z with ⟨⟨l, ⟨b, c⟩⟩, h⟩
        have hbc : b = c := Subtype.ext h
        subst c
        rfl
      right_inv := by
        intro z
        rfl }
  simpa [Fintype.card_prod] using Fintype.card_congr e

theorem mckayWormaldLSwitching_forwardBadChoice_card_b_eq_cPrime
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.2.1.1 = (p.1 z.2.2.1)} =
      Fintype.card (mckayWormaldLoopEndpoint p) *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let mate :
      mckayWormaldSingleLinkEndpoint p →
        mckayWormaldSingleLinkEndpoint p :=
    fun b =>
      ⟨p.1 b.1,
        (by
          intro h
          apply b.2.1
          rw [p.property.1 b.1] at h
          exact h.symm),
        (by
          rw [p.property.1 b.1,
            mckayWormald_pairingCellMultiplicity_comm p (p.1 b.1).1 b.1.1]
          exact b.2.2)⟩
  let e :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.2.1.1 = (p.1 z.2.2.1)} ≃
        mckayWormaldLoopEndpoint p × mckayWormaldSingleLinkEndpoint p :=
    { toFun := fun z => (z.1.1, z.1.2.1)
      invFun := fun z =>
        ⟨(z.1, (z.2, mate z.2)), (p.property.1 z.2.1).symm⟩
      left_inv := by
        intro z
        rcases z with ⟨⟨l, ⟨b, c⟩⟩, h⟩
        have hbc : mate b = c := by
          apply Subtype.ext
          dsimp [mate]
          rw [h, p.property.1 c.1]
        apply Subtype.ext
        dsimp
        rw [hbc]
      right_inv := by
        intro z
        rfl }
  simpa [Fintype.card_prod] using Fintype.card_congr e

theorem mckayWormaldLSwitching_forwardBadChoice_card_singleLinkOverlap
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.2.1.1 = z.2.2.1 ∨ z.2.1.1 = (p.1 z.2.2.1)} =
      2 * Fintype.card (mckayWormaldLoopEndpoint p) *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  have hdisjoint :
      Disjoint
        (fun z : mckayWormaldLSwitchingForwardInitialChoice p =>
          z.2.1.1 = z.2.2.1)
        (fun z : mckayWormaldLSwitchingForwardInitialChoice p =>
          z.2.1.1 = (p.1 z.2.2.1)) := by
    rw [disjoint_iff]
    apply le_antisymm
    · intro z hz
      have hfixed : z.2.2.1 = p.1 z.2.2.1 :=
        hz.1.symm.trans hz.2
      exact (p.property.2 z.2.2.1) hfixed.symm
    · exact bot_le
  calc
    Fintype.card
          {z : mckayWormaldLSwitchingForwardInitialChoice p //
            z.2.1.1 = z.2.2.1 ∨ z.2.1.1 = (p.1 z.2.2.1)} =
        Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.2.1.1 = z.2.2.1} +
          Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.2.1.1 = (p.1 z.2.2.1)} :=
      Fintype.card_subtype_or_disjoint _ _ hdisjoint
    _ = Fintype.card (mckayWormaldLoopEndpoint p) *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) +
        Fintype.card (mckayWormaldLoopEndpoint p) *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      rw [mckayWormaldLSwitching_forwardBadChoice_card_b_eq_c,
        mckayWormaldLSwitching_forwardBadChoice_card_b_eq_cPrime]
    _ = 2 * Fintype.card (mckayWormaldLoopEndpoint p) *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      ring

theorem mckayWormaldLoopEndpoint_ne_singleLinkEndpoint
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (a : mckayWormaldLoopEndpoint p)
    (b : mckayWormaldSingleLinkEndpoint p) :
    a.1 ≠ b.1 := by
  have ha : (p.1 a.1).1 = a.1.1 := by
    have ha' := a.2
    simp only [mckayWormaldLoopPairFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at ha'
    exact ha'.1
  intro hab
  apply b.2.1
  calc
    b.1.1 = a.1.1 := congrArg Prod.fst hab.symm
    _ = (p.1 a.1).1 := ha.symm
    _ = (p.1 b.1).1 := by rw [hab]

theorem mckayWormaldLSwitching_sixPointsDistinct_of_initialChoice
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldLSwitchingForwardInitialChoice p)
    (hbc : z.2.1.1 ≠ z.2.2.1)
    (hbc' : z.2.1.1 ≠ p.1 z.2.2.1) :
    mckayWormaldSixPointsDistinct
      z.1.1 (p.1 z.1.1) z.2.1.1 (p.1 z.2.1.1)
      z.2.2.1 (p.1 z.2.2.1) := by
  let a := z.1
  let b := z.2.1
  let c := z.2.2
  have haCell : (p.1 a.1).1 = a.1.1 := by
    have ha' := a.2
    simp only [mckayWormaldLoopPairFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at ha'
    exact ha'.1
  have hloop_ne (s : mckayWormaldSingleLinkEndpoint p) :
      a.1 ≠ s.1 ∧ a.1 ≠ p.1 s.1 ∧
        p.1 a.1 ≠ s.1 ∧ p.1 a.1 ≠ p.1 s.1 := by
    have has : a.1 ≠ s.1 :=
      mckayWormaldLoopEndpoint_ne_singleLinkEndpoint a s
    have has' : a.1 ≠ p.1 s.1 := by
      intro h
      apply s.2.1
      have hpa : p.1 a.1 = s.1 := by
        rw [h]
        exact p.property.1 s.1
      calc
        s.1.1 = (p.1 a.1).1 := congrArg Prod.fst hpa.symm
        _ = a.1.1 := haCell
        _ = (p.1 s.1).1 := congrArg Prod.fst h
    have hpa_s : p.1 a.1 ≠ s.1 := by
      intro h
      apply has'
      calc
        a.1 = p.1 (p.1 a.1) := (p.property.1 a.1).symm
        _ = p.1 s.1 := congrArg p.1 h
    have hpa_ps : p.1 a.1 ≠ p.1 s.1 := by
      intro h
      apply has
      exact (mckayWormaldPairing_injective p) h
    exact ⟨has, has', hpa_s, hpa_ps⟩
  have hab := hloop_ne b
  have hac := hloop_ne c
  have hb'c : p.1 b.1 ≠ c.1 := by
    intro h
    apply hbc'
    calc
      b.1 = p.1 (p.1 b.1) := (p.property.1 b.1).symm
      _ = p.1 c.1 := congrArg p.1 h
  have hb'c' : p.1 b.1 ≠ p.1 c.1 := by
    intro h
    apply hbc
    exact (mckayWormaldPairing_injective p) h
  have hpoints :
      mckayWormaldSixPointsDistinct
        a.1 (p.1 a.1) b.1 (p.1 b.1) c.1 (p.1 c.1) := by
    rcases hab with ⟨hab, hab', ha'b, ha'b'⟩
    rcases hac with ⟨hac, hac', ha'c, ha'c'⟩
    exact ⟨
      (p.property.2 a.1).symm,
      hab,
      hab',
      hac,
      hac',
      ha'b,
      ha'b',
      ha'c,
      ha'c',
      (p.property.2 b.1).symm,
      hbc,
      hbc',
      hb'c,
      hb'c',
      (p.property.2 c.1).symm⟩
  simpa [a, b, c] using hpoints

theorem mckayWormaldLSwitching_forwardBadChoice_card_aCell_eq_bCell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.1.1.1 = z.2.1.1.1} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.1.1.1 = z.2.1.1.1} →
        mckayWormaldLoopEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) :=
    fun z => (z.1.1, (z.1.2.1.1.2, z.1.2.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
      have hport : x.1.2.1.1.2 = y.1.2.1.1.2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.1) h
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext
        · calc
            x.1.2.1.1.1 = x.1.1.1.1 := x.2.symm
            _ = y.1.1.1.1 :=
              congrArg (fun q : mckayWormaldLoopEndpoint p => q.1.1) hxy
            _ = y.1.2.1.1.1 := y.2
        · exact hport
      · exact congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.2) h
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.1.1.1 = z.2.1.1.1} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_aCell_eq_cCell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.1.1.1 = z.2.2.1.1} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.1.1.1 = z.2.2.1.1} →
        mckayWormaldLoopEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) :=
    fun z => (z.1.1, (z.1.2.2.1.2, z.1.2.1))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
      have hport : x.1.2.2.1.2 = y.1.2.2.1.2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.1) h
      apply Prod.ext
      · exact congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.2) h
      · apply Subtype.ext
        apply Prod.ext
        · calc
            x.1.2.2.1.1 = x.1.1.1.1 := x.2.symm
            _ = y.1.1.1.1 :=
              congrArg (fun q : mckayWormaldLoopEndpoint p => q.1.1) hxy
            _ = y.1.2.2.1.1 := y.2
        · exact hport
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.1.1.1 = z.2.2.1.1} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_aCell_eq_bPrimeCell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.1.1.1 = (p.1 z.2.1.1).1} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.1.1.1 = (p.1 z.2.1.1).1} →
        mckayWormaldLoopEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) :=
    fun z => (z.1.1, ((p.1 z.1.2.1.1).2, z.1.2.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
      have hport :
          (p.1 x.1.2.1.1).2 = (p.1 y.1.2.1.1).2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.1) h
      apply Prod.ext
      · apply Subtype.ext
        apply (mckayWormaldPairing_injective p)
        apply Prod.ext
        · calc
            (p.1 x.1.2.1.1).1 = x.1.1.1.1 := x.2.symm
            _ = y.1.1.1.1 :=
              congrArg (fun q : mckayWormaldLoopEndpoint p => q.1.1) hxy
            _ = (p.1 y.1.2.1.1).1 := y.2
        · exact hport
      · exact congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.2) h
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.1.1.1 = (p.1 z.2.1.1).1} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_aCell_eq_cPrimeCell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.1.1.1 = (p.1 z.2.2.1).1} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.1.1.1 = (p.1 z.2.2.1).1} →
        mckayWormaldLoopEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) :=
    fun z => (z.1.1, ((p.1 z.1.2.2.1).2, z.1.2.1))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.1) h
      have hport :
          (p.1 x.1.2.2.1).2 = (p.1 y.1.2.2.1).2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.1) h
      apply Prod.ext
      · exact congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p) => q.2.2) h
      · apply Subtype.ext
        apply (mckayWormaldPairing_injective p)
        apply Prod.ext
        · calc
            (p.1 x.1.2.2.1).1 = x.1.1.1.1 := x.2.symm
            _ = y.1.1.1.1 :=
              congrArg (fun q : mckayWormaldLoopEndpoint p => q.1.1) hxy
            _ = (p.1 y.1.2.2.1).1 := y.2
        · exact hport
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.1.1.1 = (p.1 z.2.2.1).1} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (Fin d × mckayWormaldSingleLinkEndpoint p)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_bCell_eq_cCell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.2.1.1.1 = z.2.2.1.1} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.2.1.1.1 = z.2.2.1.1} →
        mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.1, z.1.2.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
      have hb : x.1.2.1 = y.1.2.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
      have hport : x.1.2.2.1.2 = y.1.2.2.1.2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
      apply Prod.ext
      · exact hb
      · apply Subtype.ext
        apply Prod.ext
        · calc
            x.1.2.2.1.1 = x.1.2.1.1.1 := x.2.symm
            _ = y.1.2.1.1.1 :=
              congrArg Prod.fst (congrArg Subtype.val hb)
            _ = y.1.2.2.1.1 := y.2
        · exact hport
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.2.1.1.1 = z.2.2.1.1} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_bCell_eq_cPrimeCell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.2.1.1.1 = (p.1 z.2.2.1).1} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.2.1.1.1 = (p.1 z.2.2.1).1} →
        mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.1, (p.1 z.1.2.2.1).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
      have hb : x.1.2.1 = y.1.2.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
      have hport : (p.1 x.1.2.2.1).2 = (p.1 y.1.2.2.1).2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
      apply Prod.ext
      · exact hb
      · apply Subtype.ext
        apply (mckayWormaldPairing_injective p)
        apply Prod.ext
        · calc
            (p.1 x.1.2.2.1).1 = x.1.2.1.1.1 := x.2.symm
            _ = y.1.2.1.1.1 :=
              congrArg Prod.fst (congrArg Subtype.val hb)
            _ = (p.1 y.1.2.2.1).1 := y.2
        · exact hport
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.2.1.1.1 = (p.1 z.2.2.1).1} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_bPrimeCell_eq_cCell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        (p.1 z.2.1.1).1 = z.2.2.1.1} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        (p.1 z.2.1.1).1 = z.2.2.1.1} →
        mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.2, (p.1 z.1.2.1.1).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
      have hc : x.1.2.2 = y.1.2.2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
      have hport : (p.1 x.1.2.1.1).2 = (p.1 y.1.2.1.1).2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
      apply Prod.ext
      · apply Subtype.ext
        apply (mckayWormaldPairing_injective p)
        apply Prod.ext
        · calc
            (p.1 x.1.2.1.1).1 = x.1.2.2.1.1 := x.2
            _ = y.1.2.2.1.1 :=
              congrArg Prod.fst (congrArg Subtype.val hc)
            _ = (p.1 y.1.2.1.1).1 := y.2.symm
        · exact hport
      · exact hc
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          (p.1 z.2.1.1).1 = z.2.2.1.1} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_bPrimeCell_eq_cPrimeCell_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1} →
        mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) :=
    fun z => (z.1.1, (z.1.2.2, (p.1 z.1.2.1.1).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.1) h
      have hc : x.1.2.2 = y.1.2.2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.1) h
      have hport : (p.1 x.1.2.1.1).2 = (p.1 y.1.2.1.1).2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d) => q.2.2) h
      apply Prod.ext
      · apply Subtype.ext
        apply (mckayWormaldPairing_injective p)
        apply Prod.ext
        · calc
            (p.1 x.1.2.1.1).1 = (p.1 x.1.2.2.1).1 := x.2
            _ = (p.1 y.1.2.2.1).1 :=
              congrArg (fun q : mckayWormaldSingleLinkEndpoint p =>
                (p.1 q.1).1) hc
            _ = (p.1 y.1.2.1.1).1 := y.2.symm
        · exact hport
      · exact hc
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_crossCellOverlapAll_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.2.1.1.1 = z.2.2.1.1 ∨
        z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
        (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
        (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1} ≤
      4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.2.1.1.1 = z.2.2.1.1 ∨
          z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
          (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
          (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1} ≤
        Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.2.1.1.1 = z.2.2.1.1} +
          Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
              (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
              (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.2.1.1.1 = z.2.2.1.1} +
          (Fintype.card
              {z : mckayWormaldLSwitchingForwardInitialChoice p //
                z.2.1.1.1 = (p.1 z.2.2.1).1} +
            Fintype.card
              {z : mckayWormaldLSwitchingForwardInitialChoice p //
                (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
                (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.2.1.1.1 = z.2.2.1.1} +
          (Fintype.card
              {z : mckayWormaldLSwitchingForwardInitialChoice p //
                z.2.1.1.1 = (p.1 z.2.2.1).1} +
            (Fintype.card
                {z : mckayWormaldLSwitchingForwardInitialChoice p //
                  (p.1 z.2.1.1).1 = z.2.2.1.1} +
              Fintype.card
                {z : mckayWormaldLSwitchingForwardInitialChoice p //
                  (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1})) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _
    _ ≤ Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) +
        (Fintype.card (mckayWormaldLoopEndpoint p) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) +
          (Fintype.card (mckayWormaldLoopEndpoint p) * d *
              Fintype.card (mckayWormaldSingleLinkEndpoint p) +
            Fintype.card (mckayWormaldLoopEndpoint p) * d *
              Fintype.card (mckayWormaldSingleLinkEndpoint p))) := by
      exact Nat.add_le_add
        (mckayWormaldLSwitching_forwardBadChoice_card_bCell_eq_cCell_le p)
        (Nat.add_le_add
          (mckayWormaldLSwitching_forwardBadChoice_card_bCell_eq_cPrimeCell_le p)
          (Nat.add_le_add
            (mckayWormaldLSwitching_forwardBadChoice_card_bPrimeCell_eq_cCell_le p)
            (mckayWormaldLSwitching_forwardBadChoice_card_bPrimeCell_eq_cPrimeCell_le p)))
    _ = 4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_newAB_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldLSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0},
        Nonempty
          (pairingCellFiber p z.1.1.1.1 z.1.2.1.1.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldLSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0},
        pairingCellFiber p z.1.1.1.1 z.1.2.1.1.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0} →
        mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) :=
    fun z => (z.1.1, (z.1.2.2, ((choose z).1, z.1.2.1.1.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.1) h
      have hc : x.1.2.2 = y.1.2.2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.2.1) h
      have hai : (choose x).1 = (choose y).1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.2.2.1) h
      have hbp : x.1.2.1.1.2 = y.1.2.1.1.2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.2.2.2) h
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext
        · have hpair :
              (x.1.1.1.1, (choose x).1) =
                (y.1.1.1.1, (choose y).1) := by
            apply Prod.ext
            · exact congrArg
                (fun q : mckayWormaldLoopEndpoint p => q.1.1) hxy
            · exact hai
          calc
            x.1.2.1.1.1 =
                (p.1 (x.1.1.1.1, (choose x).1)).1 := (choose x).2.symm
            _ = (p.1 (y.1.1.1.1, (choose y).1)).1 :=
              congrArg (fun q : Fin n × Fin d => (p.1 q).1) hpair
            _ = y.1.2.1.1.1 := (choose y).2
        · exact hbp
      · exact hc
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_newAC_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldLSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0},
        Nonempty
          (pairingCellFiber p (p.1 z.1.1.1).1 z.1.2.2.1.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldLSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0},
        pairingCellFiber p (p.1 z.1.1.1).1 z.1.2.2.1.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0} →
        mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) :=
    fun z => (z.1.1, (z.1.2.1, ((choose z).1, z.1.2.2.1.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.1) h
      have hb : x.1.2.1 = y.1.2.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.2.1) h
      have hai : (choose x).1 = (choose y).1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.2.2.1) h
      have hcp : x.1.2.2.1.2 = y.1.2.2.1.2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.2.2.2) h
      apply Prod.ext
      · exact hb
      · apply Subtype.ext
        apply Prod.ext
        · have hpair :
              ((p.1 x.1.1.1).1, (choose x).1) =
                ((p.1 y.1.1.1).1, (choose y).1) := by
            apply Prod.ext
            · exact congrArg
                (fun q : mckayWormaldLoopEndpoint p => (p.1 q.1).1) hxy
            · exact hai
          calc
            x.1.2.2.1.1 =
                (p.1 ((p.1 x.1.1.1).1, (choose x).1)).1 := (choose x).2.symm
            _ = (p.1 ((p.1 y.1.1.1).1, (choose y).1)).1 :=
              congrArg (fun q : Fin n × Fin d => (p.1 q).1) hpair
            _ = y.1.2.2.1.1 := (choose y).2
        · exact hcp
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_newBC_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0} ≤
      Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldLSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0},
        Nonempty
          (pairingCellFiber p (p.1 z.1.2.1.1).1 (p.1 z.1.2.2.1).1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldLSwitchingForwardInitialChoice p //
            pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0},
        pairingCellFiber p (p.1 z.1.2.1.1).1 (p.1 z.1.2.2.1).1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0} →
        mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) :=
    fun z => (z.1.1, (z.1.2.1, ((choose z).1, (p.1 z.1.2.2.1).2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg
        (fun q : mckayWormaldLoopEndpoint p ×
          (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.1) h
    · have hxy : x.1.1 = y.1.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.1) h
      have hb : x.1.2.1 = y.1.2.1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.2.1) h
      have hai : (choose x).1 = (choose y).1 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.2.2.1) h
      have hcp : (p.1 x.1.2.2.1).2 = (p.1 y.1.2.2.1).2 :=
        congrArg
          (fun q : mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d)) => q.2.2.2) h
      apply Prod.ext
      · exact hb
      · apply Subtype.ext
        apply (mckayWormaldPairing_injective p)
        apply Prod.ext
        · have hpair :
              ((p.1 x.1.2.1.1).1, (choose x).1) =
                ((p.1 y.1.2.1.1).1, (choose y).1) := by
            apply Prod.ext
            · exact congrArg
                (fun q : mckayWormaldSingleLinkEndpoint p => (p.1 q.1).1) hb
            · exact hai
          have hccell :
              (p.1 x.1.2.2.1).1 = (p.1 y.1.2.2.1).1 := by
            calc
              (p.1 x.1.2.2.1).1 =
                  (p.1 ((p.1 x.1.2.1.1).1, (choose x).1)).1 := (choose x).2.symm
              _ = (p.1 ((p.1 y.1.2.1.1).1, (choose y).1)).1 :=
                congrArg (fun q : Fin n × Fin d => (p.1 q).1) hpair
              _ = (p.1 y.1.2.2.1).1 := (choose y).2
          exact hccell
        · exact hcp
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldLoopEndpoint p ×
            (mckayWormaldSingleLinkEndpoint p × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_newEdgeOverlapAll_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
        pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
        pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0} ≤
      3 * Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0} ≤
        Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0} +
          Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
              pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0} +
          (Fintype.card
              {z : mckayWormaldLSwitchingForwardInitialChoice p //
                pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0} +
            Fintype.card
              {z : mckayWormaldLSwitchingForwardInitialChoice p //
                pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ ≤ Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) +
        (Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) +
          Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint p)) := by
      exact Nat.add_le_add
        (mckayWormaldLSwitching_forwardBadChoice_card_newAB_le p)
        (Nat.add_le_add
          (mckayWormaldLSwitching_forwardBadChoice_card_newAC_le p)
          (mckayWormaldLSwitching_forwardBadChoice_card_newBC_le p))
    _ = 3 * Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      ring

theorem mckayWormaldLSwitching_forwardBadChoice_card_loopCellOverlapAll_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.1.1.1 = z.2.1.1.1 ∨
        z.1.1.1 = (p.1 z.2.1.1).1 ∨
        z.1.1.1 = z.2.2.1.1 ∨
        z.1.1.1 = (p.1 z.2.2.1).1} ≤
      4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.1.1.1 = z.2.1.1.1 ∨
          z.1.1.1 = (p.1 z.2.1.1).1 ∨
          z.1.1.1 = z.2.2.1.1 ∨
          z.1.1.1 = (p.1 z.2.2.1).1} ≤
        Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.1.1.1 = z.2.1.1.1} +
          Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.1.1.1 = (p.1 z.2.1.1).1 ∨
              z.1.1.1 = z.2.2.1.1 ∨
              z.1.1.1 = (p.1 z.2.2.1).1} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.1.1.1 = z.2.1.1.1} +
          (Fintype.card
              {z : mckayWormaldLSwitchingForwardInitialChoice p //
                z.1.1.1 = (p.1 z.2.1.1).1} +
            Fintype.card
              {z : mckayWormaldLSwitchingForwardInitialChoice p //
                z.1.1.1 = z.2.2.1.1 ∨
                z.1.1.1 = (p.1 z.2.2.1).1}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.1.1.1 = z.2.1.1.1} +
          (Fintype.card
              {z : mckayWormaldLSwitchingForwardInitialChoice p //
                z.1.1.1 = (p.1 z.2.1.1).1} +
            (Fintype.card
                {z : mckayWormaldLSwitchingForwardInitialChoice p //
                  z.1.1.1 = z.2.2.1.1} +
              Fintype.card
                {z : mckayWormaldLSwitchingForwardInitialChoice p //
                  z.1.1.1 = (p.1 z.2.2.1).1})) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _
    _ ≤ Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) +
        (Fintype.card (mckayWormaldLoopEndpoint p) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) +
          (Fintype.card (mckayWormaldLoopEndpoint p) * d *
              Fintype.card (mckayWormaldSingleLinkEndpoint p) +
            Fintype.card (mckayWormaldLoopEndpoint p) * d *
              Fintype.card (mckayWormaldSingleLinkEndpoint p))) := by
      exact Nat.add_le_add
        (mckayWormaldLSwitching_forwardBadChoice_card_aCell_eq_bCell_le p)
        (Nat.add_le_add
          (mckayWormaldLSwitching_forwardBadChoice_card_aCell_eq_bPrimeCell_le p)
          (Nat.add_le_add
            (mckayWormaldLSwitching_forwardBadChoice_card_aCell_eq_cCell_le p)
            (mckayWormaldLSwitching_forwardBadChoice_card_aCell_eq_cPrimeCell_le p)))
    _ = 4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      ring

/-- The forward initial choices that violate some forward exclusion (a coincidence of the loop
cell with `B, B', C, C'`, a coincidence among `B, B', C, C'`, or an existing link `A–B`, `A–C` or
`B'–C'`) number at most `8 ℓ d s + 3 ℓ d² s`, where `ℓ` is the number of loops and `s` the
number of single-link half-edges. -/
theorem mckayWormaldLSwitching_forwardBadChoice_card_allExclusions_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        (z.1.1.1 = z.2.1.1.1 ∨
          z.1.1.1 = (p.1 z.2.1.1).1 ∨
          z.1.1.1 = z.2.2.1.1 ∨
          z.1.1.1 = (p.1 z.2.2.1).1) ∨
        (z.2.1.1.1 = z.2.2.1.1 ∨
          z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
          (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
          (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1) ∨
        (pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0)} ≤
      4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) +
        (4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) +
          3 * Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint p)) := by
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          (z.1.1.1 = z.2.1.1.1 ∨
            z.1.1.1 = (p.1 z.2.1.1).1 ∨
            z.1.1.1 = z.2.2.1.1 ∨
            z.1.1.1 = (p.1 z.2.2.1).1) ∨
          (z.2.1.1.1 = z.2.2.1.1 ∨
            z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
            (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
            (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1) ∨
          (pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
            pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
            pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0)} ≤
        Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.1.1.1 = z.2.1.1.1 ∨
              z.1.1.1 = (p.1 z.2.1.1).1 ∨
              z.1.1.1 = z.2.2.1.1 ∨
              z.1.1.1 = (p.1 z.2.2.1).1} +
          Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              (z.2.1.1.1 = z.2.2.1.1 ∨
                z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
                (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
                (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1) ∨
              (pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0)} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.1.1.1 = z.2.1.1.1 ∨
              z.1.1.1 = (p.1 z.2.1.1).1 ∨
              z.1.1.1 = z.2.2.1.1 ∨
              z.1.1.1 = (p.1 z.2.2.1).1} +
          (Fintype.card
              {z : mckayWormaldLSwitchingForwardInitialChoice p //
                z.2.1.1.1 = z.2.2.1.1 ∨
                z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
                (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
                (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1} +
            Fintype.card
              {z : mckayWormaldLSwitchingForwardInitialChoice p //
                pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.2.1.1).1 (p.1 z.2.2.1).1 ≠ 0}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ ≤ (4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint p)) +
          (4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
              Fintype.card (mckayWormaldSingleLinkEndpoint p) +
            3 * Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
              Fintype.card (mckayWormaldSingleLinkEndpoint p)) := by
      exact Nat.add_le_add
        (mckayWormaldLSwitching_forwardBadChoice_card_loopCellOverlapAll_le p)
        (Nat.add_le_add
          (mckayWormaldLSwitching_forwardBadChoice_card_crossCellOverlapAll_le p)
          (mckayWormaldLSwitching_forwardBadChoice_card_newEdgeOverlapAll_le p))

/-- Reverse exclusion: the cell `A` of the chosen same-cell pair already carries a loop in `q`. -/
def mckayWormaldLSwitchingReverseDiagonalBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldLSwitchingReverseInitialChoice q) : Prop :=
  pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0

/-- Reverse exclusion: one of the cell coincidences `A = B'`, `A = C'`, `B = B'`, `B = C'`,
`B' = C`, `C = C'` holds, where `B`, `C`, `C'` are the cells of `q a`, `q a'`, `q b'`. -/
def mckayWormaldLSwitchingReverseCellBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldLSwitchingReverseInitialChoice q) : Prop :=
  z.1.1.1.1 = z.2.1.1 ∨
    z.1.1.1.1 = (q.1 z.2.1).1 ∨
    (q.1 z.1.1.1).1 = z.2.1.1 ∨
    (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
    z.2.1.1 = (q.1 z.1.1.2).1 ∨
    (q.1 z.1.1.2).1 = (q.1 z.2.1).1

/-- Reverse exclusion, with `B, C` the cells of `q a, q a'`: `B ≠ A` and `B = C`; or `B ≠ A` and
`A–B` does not carry exactly one link; or `C ≠ A` and `A–C` does not carry exactly one link. -/
def mckayWormaldLSwitchingReverseDoubleBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldLSwitchingReverseInitialChoice q) : Prop :=
  (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
      (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
    (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
      pairingCellMultiplicity q z.1.1.1.1 (q.1 z.1.1.1).1 ≠ 1) ∨
    (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
      pairingCellMultiplicity q z.1.1.1.1 (q.1 z.1.1.2).1 ≠ 1)

/-- Reverse exclusion: `q` already links `B` to `B'` or `C` to `C'`, so the restored single links
would not be new. -/
def mckayWormaldLSwitchingReverseNewEdgeBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldLSwitchingReverseInitialChoice q) : Prop :=
  pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
    pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0

/-- A reverse initial choice is bad when one of the four exclusion conditions holds. -/
def mckayWormaldLSwitchingReverseBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldLSwitchingReverseInitialChoice q) : Prop :=
  mckayWormaldLSwitchingReverseDiagonalBadChoice q z ∨
    mckayWormaldLSwitchingReverseCellBadChoice q z ∨
    mckayWormaldLSwitchingReverseDoubleBadChoice q z ∨
    mckayWormaldLSwitchingReverseNewEdgeBadChoice q z

theorem mckayWormaldSixPointsDistinct_of_reverseInitialChoice_cells
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldLSwitchingReverseInitialChoice q)
    (hcells :
      mckayWormaldFiveCellsDistinct
        z.1.1.1.1
        (q.1 z.1.1.1).1
        z.2.1.1
        (q.1 z.1.1.2).1
        (q.1 z.2.1).1) :
    mckayWormaldSixPointsDistinct
      z.1.1.1 z.1.1.2
      (q.1 z.1.1.1) z.2.1
      (q.1 z.1.1.2) (q.1 z.2.1) := by
  rcases hcells with ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC',
    hB'C, hB'C', hCC'⟩
  have hAA' : z.1.1.1.1 = z.1.1.2.1 := z.1.2.1
  have haa' : z.1.1.1 ≠ z.1.1.2 := by
    exact ne_of_lt z.1.2.2
  have hab : z.1.1.1 ≠ q.1 z.1.1.1 := by
    intro h
    apply hAB
    exact congrArg Prod.fst h
  have hab' : z.1.1.1 ≠ z.2.1 := by
    intro h
    apply hAB'
    exact congrArg Prod.fst h
  have hac : z.1.1.1 ≠ q.1 z.1.1.2 := by
    intro h
    apply hAC
    exact congrArg Prod.fst h
  have hac' : z.1.1.1 ≠ q.1 z.2.1 := by
    intro h
    apply hAC'
    exact congrArg Prod.fst h
  have ha'b : z.1.1.2 ≠ q.1 z.1.1.1 := by
    intro h
    apply hAB
    exact hAA'.trans (congrArg Prod.fst h)
  have ha'b' : z.1.1.2 ≠ z.2.1 := by
    intro h
    apply hAB'
    exact hAA'.trans (congrArg Prod.fst h)
  have ha'c : z.1.1.2 ≠ q.1 z.1.1.2 := by
    intro h
    apply hAC
    exact hAA'.trans (congrArg Prod.fst h)
  have ha'c' : z.1.1.2 ≠ q.1 z.2.1 := by
    intro h
    apply hAC'
    exact hAA'.trans (congrArg Prod.fst h)
  have hbb' : q.1 z.1.1.1 ≠ z.2.1 := by
    intro h
    apply hBB'
    exact congrArg Prod.fst h
  have hbc : q.1 z.1.1.1 ≠ q.1 z.1.1.2 := by
    intro h
    apply hBC
    exact congrArg Prod.fst h
  have hbc' : q.1 z.1.1.1 ≠ q.1 z.2.1 := by
    intro h
    apply hBC'
    exact congrArg Prod.fst h
  have hb'c : z.2.1 ≠ q.1 z.1.1.2 := by
    intro h
    apply hB'C
    exact congrArg Prod.fst h
  have hb'c' : z.2.1 ≠ q.1 z.2.1 := by
    intro h
    apply hB'C'
    exact congrArg Prod.fst h
  have hcc' : q.1 z.1.1.2 ≠ q.1 z.2.1 := by
    intro h
    apply hCC'
    exact congrArg Prod.fst h
  exact ⟨haa', hab, hab', hac, hac', ha'b, ha'b', ha'c,
    ha'c', hbb', hbc, hbc', hb'c, hb'c', hcc'⟩

/-- The reverse label `(a, a', q a, b', q a', q b')`, in the order `(a, a', b, b', c, c')`, built
from a reverse initial choice `((a, a'), b')` that is not bad. -/
noncomputable def mckayWormaldLSwitchingReverseLabelOfInitialChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    {z : mckayWormaldLSwitchingReverseInitialChoice q //
      ¬ mckayWormaldLSwitchingReverseBadChoice q z} →
      {x : mckayWormaldLSwitchingLabel n d //
        mckayWormaldLSwitchingReversePredicate q x ∧
          pairingCellMultiplicity q x.a.1 x.a.1 = 0} := by
  intro z
  have hdiag :
      ¬ mckayWormaldLSwitchingReverseDiagonalBadChoice q z.1 := by
    intro h
    exact z.2 (Or.inl h)
  have hcell :
      ¬ mckayWormaldLSwitchingReverseCellBadChoice q z.1 := by
    intro h
    exact z.2 (Or.inr (Or.inl h))
  have hdouble :
      ¬ mckayWormaldLSwitchingReverseDoubleBadChoice q z.1 := by
    intro h
    exact z.2 (Or.inr (Or.inr (Or.inl h)))
  have hnew :
      ¬ mckayWormaldLSwitchingReverseNewEdgeBadChoice q z.1 := by
    intro h
    exact z.2 (Or.inr (Or.inr (Or.inr h)))
  have hAB :
      z.1.1.1.1.1 ≠ (q.1 z.1.1.1.1).1 := by
    intro h
    apply hdiag
    change pairingCellMultiplicity q z.1.1.1.1.1 z.1.1.1.1.1 ≠ 0
    have hpos :
        0 < pairingCellMultiplicity q z.1.1.1.1.1 (q.1 z.1.1.1.1).1 := by
      change 0 < Fintype.card
        (pairingCellFiber q z.1.1.1.1.1 (q.1 z.1.1.1.1).1)
      apply Fintype.card_pos_iff.mpr
      refine ⟨⟨z.1.1.1.1.2, ?_⟩⟩
      simp only [Prod.eta]
    exact Nat.ne_of_gt (by simpa [h] using hpos)
  have hAC :
      z.1.1.1.1.1 ≠ (q.1 z.1.1.1.2).1 := by
    intro h
    apply hdiag
    change pairingCellMultiplicity q z.1.1.1.1.1 z.1.1.1.1.1 ≠ 0
    have hpos :
        0 < pairingCellMultiplicity q z.1.1.1.1.1 (q.1 z.1.1.1.2).1 := by
      change 0 < Fintype.card
        (pairingCellFiber q z.1.1.1.1.1 (q.1 z.1.1.1.2).1)
      apply Fintype.card_pos_iff.mpr
      refine ⟨⟨z.1.1.1.2.2, ?_⟩⟩
      rw [z.1.1.2.1]
    exact Nat.ne_of_gt (by simpa [h] using hpos)
  have hA'C :
      z.1.1.1.2.1 ≠ (q.1 z.1.1.1.2).1 := by
    intro h
    apply hAC
    exact z.1.1.2.1.trans h
  have hAB' :
      z.1.1.1.1.1 ≠ z.1.2.1.1 := by
    intro h
    apply hcell
    exact Or.inl h
  have hAC' :
      z.1.1.1.1.1 ≠ (q.1 z.1.2.1).1 := by
    intro h
    apply hcell
    exact Or.inr (Or.inl h)
  have hBB' :
      (q.1 z.1.1.1.1).1 ≠ z.1.2.1.1 := by
    intro h
    apply hcell
    exact Or.inr (Or.inr (Or.inl h))
  have hBC' :
      (q.1 z.1.1.1.1).1 ≠ (q.1 z.1.2.1).1 := by
    intro h
    apply hcell
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hB'C :
      z.1.2.1.1 ≠ (q.1 z.1.1.1.2).1 := by
    intro h
    apply hcell
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hCC' :
      (q.1 z.1.1.1.2).1 ≠ (q.1 z.1.2.1).1 := by
    intro h
    apply hcell
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hBC :
      (q.1 z.1.1.1.1).1 ≠ (q.1 z.1.1.1.2).1 := by
    intro h
    apply hdouble
    exact Or.inl ⟨hAB, h⟩
  have hABm :
      pairingCellMultiplicity q z.1.1.1.1.1 (q.1 z.1.1.1.1).1 = 1 := by
    by_contra h
    apply hdouble
    exact Or.inr (Or.inl ⟨hAB, h⟩)
  have hACm :
      pairingCellMultiplicity q z.1.1.1.1.1 (q.1 z.1.1.1.2).1 = 1 := by
    by_contra h
    apply hdouble
    exact Or.inr (Or.inr ⟨hAC, h⟩)
  have hBBm :
      pairingCellMultiplicity q (q.1 z.1.1.1.1).1 z.1.2.1.1 = 0 := by
    by_contra h
    apply hnew
    exact Or.inl h
  have hCCm :
      pairingCellMultiplicity q (q.1 z.1.1.1.2).1 (q.1 z.1.2.1).1 = 0 := by
    by_contra h
    apply hnew
    exact Or.inr h
  have hcells :
      mckayWormaldFiveCellsDistinct
        z.1.1.1.1.1
        (q.1 z.1.1.1.1).1
        z.1.2.1.1
        (q.1 z.1.1.1.2).1
        (q.1 z.1.2.1).1 := by
    exact ⟨hAB, hAB', hAC, hAC', hBB', hBC, hBC',
      hB'C, z.1.2.2.1, hCC'⟩
  have hpoints :=
    mckayWormaldSixPointsDistinct_of_reverseInitialChoice_cells z.1 hcells
  let x : mckayWormaldLSwitchingLabel n d :=
    { a := z.1.1.1.1
      a' := z.1.1.1.2
      b := q.1 z.1.1.1.1
      b' := z.1.2.1
      c := q.1 z.1.1.1.2
      c' := q.1 z.1.2.1 }
  refine ⟨x, ?_⟩
  constructor
  · dsimp [x]
    exact ⟨hpoints, rfl, rfl, rfl, z.1.1.2.1, z.1.1.2.2,
      hAB, hA'C, z.1.2.2.1, hBB', hCC', hcells,
      hABm, hACm, hBBm, hCCm, z.1.2.2.2⟩
  · dsimp [x]
    by_contra h
    apply hdiag
    exact h

theorem mckayWormaldLSwitching_reverseBadChoice_card_diagonal_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0} ≤
      Fintype.card (mckayWormaldLoopEndpointAll q) * d ^ 2 *
        Fintype.card (mckayWormaldSingleLinkEndpoint q) := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0},
        Nonempty
          (pairingCellFiber q z.1.1.1.1.1 z.1.1.1.1.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0},
        pairingCellFiber q z.1.1.1.1.1 z.1.1.1.1.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0} →
        mckayWormaldLoopEndpointAll q ×
          (mckayWormaldSingleLinkEndpoint q × (Fin d × Fin d)) :=
    fun z =>
      (⟨(z.1.1.1.1.1, (choose z).1), by
        change (q.1 (z.1.1.1.1.1, (choose z).1)).1 =
          z.1.1.1.1.1
        simpa [Prod.eta] using (choose z).2⟩,
        (z.1.2, (z.1.1.1.1.2, z.1.1.1.2.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hloop :
        (⟨(x.1.1.1.1.1, (choose x).1), by
          change (q.1 (x.1.1.1.1.1, (choose x).1)).1 =
            x.1.1.1.1.1
          simpa [Prod.eta] using (choose x).2⟩ :
          mckayWormaldLoopEndpointAll q) =
        ⟨(y.1.1.1.1.1, (choose y).1), by
          change (q.1 (y.1.1.1.1.1, (choose y).1)).1 =
            y.1.1.1.1.1
          simpa [Prod.eta] using (choose y).2⟩ :=
      congrArg
        (fun r : mckayWormaldLoopEndpointAll q ×
          (mckayWormaldSingleLinkEndpoint q × (Fin d × Fin d)) => r.1) h
    have hb' : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldLoopEndpointAll q ×
          (mckayWormaldSingleLinkEndpoint q × (Fin d × Fin d)) => r.2.1) h
    have hportA : x.1.1.1.1.2 = y.1.1.1.1.2 :=
      congrArg
        (fun r : mckayWormaldLoopEndpointAll q ×
          (mckayWormaldSingleLinkEndpoint q × (Fin d × Fin d)) => r.2.2.1) h
    have hportA' : x.1.1.1.2.2 = y.1.1.1.2.2 :=
      congrArg
        (fun r : mckayWormaldLoopEndpointAll q ×
          (mckayWormaldSingleLinkEndpoint q × (Fin d × Fin d)) => r.2.2.2) h
    have hAcell : x.1.1.1.1.1 = y.1.1.1.1.1 :=
      congrArg (fun r : mckayWormaldLoopEndpointAll q => r.1.1) hloop
    have ha : x.1.1.1.1 = y.1.1.1.1 :=
      Prod.ext hAcell hportA
    have ha'cell : x.1.1.1.2.1 = y.1.1.1.2.1 := by
      calc
        x.1.1.1.2.1 = x.1.1.1.1.1 := x.1.1.2.1.symm
        _ = y.1.1.1.1.1 := hAcell
        _ = y.1.1.1.2.1 := y.1.1.2.1
    have ha' : x.1.1.1.2 = y.1.1.1.2 :=
      Prod.ext ha'cell hportA'
    have hpair : x.1.1 = y.1.1 := by
      apply Subtype.ext
      exact Prod.ext ha ha'
    apply Subtype.ext
    exact Prod.ext hpair hb'
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldLoopEndpointAll q ×
            (mckayWormaldSingleLinkEndpoint q × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldLoopEndpointAll q) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint q) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

lemma mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0)
    (x : Fin n × Fin d)
    (hcell : x.1 ≠ (q.1 x).1)
    (hnotone :
      pairingCellMultiplicity q x.1 (q.1 x).1 ≠ 1) :
    pairingCellMultiplicity q x.1 (q.1 x).1 = 2 := by
  have hpos : 0 < pairingCellMultiplicity q x.1 (q.1 x).1 := by
    change 0 < Fintype.card (pairingCellFiber q x.1 (q.1 x).1)
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨x.2, rfl⟩⟩
  have hupper : pairingCellMultiplicity q x.1 (q.1 x).1 ≤ 3 := by
    rcases lt_or_gt_of_ne hcell with hlt | hgt
    · exact ht.2 x.1 (q.1 x).1 hlt
    · rw [mckayWormald_pairingCellMultiplicity_comm q x.1 (q.1 x).1]
      exact ht.2 (q.1 x).1 x.1 hgt
  have hnot3 : pairingCellMultiplicity q x.1 (q.1 x).1 ≠ 3 := by
    intro hthree
    have htriple_empty : mckayWormaldTripleLinkFinset q = ∅ := by
      apply Finset.card_eq_zero.mp
      exact htr
    rcases lt_or_gt_of_ne hcell with hlt | hgt
    · have hmem : (x.1, (q.1 x).1) ∈ mckayWormaldTripleLinkFinset q := by
        simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hlt, hthree⟩
      rw [htriple_empty] at hmem
      simp at hmem
    · have hmem : ((q.1 x).1, x.1) ∈ mckayWormaldTripleLinkFinset q := by
        simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hgt, by
          rw [mckayWormald_pairingCellMultiplicity_comm q
            (q.1 x).1 x.1]
          exact hthree⟩
      rw [htriple_empty] at hmem
      simp at hmem
  omega

theorem mckayWormaldLSwitching_reverseBadChoice_card_double_bc_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
          (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint q) := by
  have hdouble :
      ∀ z :
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
              (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1},
        z.1.1.1.1.1 ≠ (q.1 z.1.1.1.1).1 ∧
          pairingCellMultiplicity q z.1.1.1.1.1
            (q.1 z.1.1.1.1).1 = 2 := by
    intro z
    have hAB : z.1.1.1.1.1 ≠ (q.1 z.1.1.1.1).1 := z.2.1
    have hBC :
        (q.1 z.1.1.1.1).1 = (q.1 z.1.1.1.2).1 := z.2.2
    let i : pairingCellFiber q z.1.1.1.1.1
        (q.1 z.1.1.1.1).1 :=
      ⟨z.1.1.1.1.2, by
        simp only [Prod.eta]⟩
    let j : pairingCellFiber q z.1.1.1.1.1
        (q.1 z.1.1.1.1).1 :=
      ⟨z.1.1.1.2.2, by
        have ha' :
            (z.1.1.1.1.1, z.1.1.1.2.2) = z.1.1.1.2 := by
          apply Prod.ext
          · exact z.1.1.2.1
          · rfl
        rw [ha']
        exact hBC.symm⟩
    have hij : i ≠ j := by
      intro h
      apply ne_of_lt z.1.1.2.2
      apply Prod.ext
      · exact z.1.1.2.1
      · exact congrArg (fun x : pairingCellFiber q
          z.1.1.1.1.1 (q.1 z.1.1.1.1).1 => x.1) h
    have hcard :
        2 ≤ pairingCellMultiplicity q z.1.1.1.1.1
          (q.1 z.1.1.1.1).1 := by
      have hcard_le :
          ({i, j} : Finset
            (pairingCellFiber q z.1.1.1.1.1
              (q.1 z.1.1.1.1).1)).card ≤
            (Finset.univ : Finset
              (pairingCellFiber q z.1.1.1.1.1
                (q.1 z.1.1.1.1).1)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa [pairingCellMultiplicity, hij] using hcard_le
    have hnotone :
        pairingCellMultiplicity q z.1.1.1.1.1
          (q.1 z.1.1.1.1).1 ≠ 1 := by
      omega
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr z.1.1.1.1 hAB hnotone
    exact ⟨hAB, htwo⟩
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
          (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1} →
        mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) :=
    fun z => (⟨z.1.1.1.1, hdouble z⟩, (z.1.1.1.2.2, z.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1.1.1 = y.1.1.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) => r.1.1) h
    have hportA' : x.1.1.1.2.2 = y.1.1.1.2.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) => r.2.1) h
    have hb' : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) => r.2.2) h
    have ha'cell : x.1.1.1.2.1 = y.1.1.1.2.1 := by
      calc
        x.1.1.1.2.1 = x.1.1.1.1.1 := x.1.1.2.1.symm
        _ = y.1.1.1.1.1 := congrArg Prod.fst ha
        _ = y.1.1.1.2.1 := y.1.1.2.1
    have ha' : x.1.1.1.2 = y.1.1.1.2 :=
      Prod.ext ha'cell hportA'
    have hpair : x.1.1 = y.1.1 := by
      apply Subtype.ext
      exact Prod.ext ha ha'
    apply Subtype.ext
    exact Prod.ext hpair hb'
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
            (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint q ×
            (Fin d × mckayWormaldSingleLinkEndpoint q)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint q) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_reverseBadChoice_card_double_ab_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
          pairingCellMultiplicity q z.1.1.1.1
            (q.1 z.1.1.1).1 ≠ 1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint q) := by
  have hdouble :
      ∀ z :
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
              pairingCellMultiplicity q z.1.1.1.1
                (q.1 z.1.1.1).1 ≠ 1},
        z.1.1.1.1.1 ≠ (q.1 z.1.1.1.1).1 ∧
          pairingCellMultiplicity q z.1.1.1.1.1
            (q.1 z.1.1.1.1).1 = 2 := by
    intro z
    have hAB : z.1.1.1.1.1 ≠ (q.1 z.1.1.1.1).1 := z.2.1
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr z.1.1.1.1 hAB z.2.2
    exact ⟨hAB, htwo⟩
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
          pairingCellMultiplicity q z.1.1.1.1
            (q.1 z.1.1.1).1 ≠ 1} →
        mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) :=
    fun z => (⟨z.1.1.1.1, hdouble z⟩, (z.1.1.1.2.2, z.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha : x.1.1.1.1 = y.1.1.1.1 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) => r.1.1) h
    have hportA' : x.1.1.1.2.2 = y.1.1.1.2.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) => r.2.1) h
    have hb' : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) => r.2.2) h
    have ha'cell : x.1.1.1.2.1 = y.1.1.1.2.1 := by
      calc
        x.1.1.1.2.1 = x.1.1.1.1.1 := x.1.1.2.1.symm
        _ = y.1.1.1.1.1 := congrArg Prod.fst ha
        _ = y.1.1.1.2.1 := y.1.1.2.1
    have ha' : x.1.1.1.2 = y.1.1.1.2 :=
      Prod.ext ha'cell hportA'
    have hpair : x.1.1 = y.1.1 := by
      apply Subtype.ext
      exact Prod.ext ha ha'
    apply Subtype.ext
    exact Prod.ext hpair hb'
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
            pairingCellMultiplicity q z.1.1.1.1
              (q.1 z.1.1.1).1 ≠ 1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint q ×
            (Fin d × mckayWormaldSingleLinkEndpoint q)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint q) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_reverseBadChoice_card_double_ac_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
          pairingCellMultiplicity q z.1.1.1.1
            (q.1 z.1.1.2).1 ≠ 1} ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint q) := by
  have hdouble :
      ∀ z :
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
              pairingCellMultiplicity q z.1.1.1.1
                (q.1 z.1.1.2).1 ≠ 1},
        z.1.1.1.2.1 ≠ (q.1 z.1.1.1.2).1 ∧
          pairingCellMultiplicity q z.1.1.1.2.1
            (q.1 z.1.1.1.2).1 = 2 := by
    intro z
    have hAC : z.1.1.1.2.1 ≠ (q.1 z.1.1.1.2).1 := by
      intro h
      apply z.2.1
      exact z.1.1.2.1.trans h
    have hnotone :
        pairingCellMultiplicity q z.1.1.1.2.1
            (q.1 z.1.1.1.2).1 ≠ 1 := by
      rw [← z.1.1.2.1]
      exact z.2.2
    have htwo :=
      mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
        ht htr z.1.1.1.2 hAC hnotone
    exact ⟨hAC, htwo⟩
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
          pairingCellMultiplicity q z.1.1.1.1
            (q.1 z.1.1.2).1 ≠ 1} →
        mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) :=
    fun z => (⟨z.1.1.1.2, hdouble z⟩, (z.1.1.1.1.2, z.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have ha' : x.1.1.1.2 = y.1.1.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) => r.1.1) h
    have hportA : x.1.1.1.1.2 = y.1.1.1.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) => r.2.1) h
    have hb' : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDoubleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q) => r.2.2) h
    have hcellA : x.1.1.1.1.1 = y.1.1.1.1.1 := by
      calc
        x.1.1.1.1.1 = x.1.1.1.2.1 := x.1.1.2.1
        _ = y.1.1.1.2.1 := congrArg Prod.fst ha'
        _ = y.1.1.1.1.1 := y.1.1.2.1.symm
    have ha : x.1.1.1.1 = y.1.1.1.1 :=
      Prod.ext hcellA hportA
    have hpair : x.1.1 = y.1.1 := by
      apply Subtype.ext
      exact Prod.ext ha ha'
    apply Subtype.ext
    exact Prod.ext hpair hb'
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
            pairingCellMultiplicity q z.1.1.1.1
              (q.1 z.1.1.2).1 ≠ 1} ≤
        Fintype.card
          (mckayWormaldDoubleLinkEndpoint q ×
            (Fin d × mckayWormaldSingleLinkEndpoint q)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint q) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_reverseBadChoice_card_new_b_bPrime_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0} ≤
      Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0},
        Nonempty
          (pairingCellFiber q (q.1 z.1.1.1.1).1 z.1.2.1.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0},
        pairingCellFiber q (q.1 z.1.1.1.1).1 z.1.2.1.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0} →
        mckayWormaldSameCellPair n d × (Fin d × Fin d) :=
    fun z => (z.1.1, ((choose z).1, z.1.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldSameCellPair n d × (Fin d × Fin d) => r.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun r : mckayWormaldSameCellPair n d × (Fin d × Fin d) => r.2.1) h
    have hport : x.1.2.1.2 = y.1.2.1.2 :=
      congrArg
        (fun r : mckayWormaldSameCellPair n d × (Fin d × Fin d) => r.2.2) h
    have ha : x.1.1.1.1 = y.1.1.1.1 :=
      congrArg (fun r : mckayWormaldSameCellPair n d => r.1.1) hpair
    have hBcell : (q.1 x.1.1.1.1).1 = (q.1 y.1.1.1.1).1 :=
      congrArg (fun z : Fin n × Fin d => (q.1 z).1) ha
    have hpoint :
        ((q.1 x.1.1.1.1).1, (choose x).1) =
          ((q.1 y.1.1.1.1).1, (choose y).1) := by
      apply Prod.ext
      · exact hBcell
      · exact hchoose
    have hBprimeCell : x.1.2.1.1 = y.1.2.1.1 := by
      calc
        x.1.2.1.1 =
            (q.1 ((q.1 x.1.1.1.1).1, (choose x).1)).1 :=
          (choose x).2.symm
        _ = (q.1 ((q.1 y.1.1.1.1).1, (choose y).1)).1 :=
          congrArg (fun z : Fin n × Fin d => (q.1 z).1) hpoint
        _ = y.1.2.1.1 := (choose y).2
    have hb' : x.1.2.1 = y.1.2.1 :=
      Prod.ext hBprimeCell hport
    apply Subtype.ext
    exact Prod.ext hpair (Subtype.ext hb')
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldSameCellPair n d × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_reverseBadChoice_card_new_c_cPrime_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0} ≤
      Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            pairingCellMultiplicity q (q.1 z.1.1.2).1
              (q.1 z.2.1).1 ≠ 0},
        Nonempty
          (pairingCellFiber q (q.1 z.1.1.1.2).1
            (q.1 z.1.2.1).1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            pairingCellMultiplicity q (q.1 z.1.1.2).1
              (q.1 z.2.1).1 ≠ 0},
        pairingCellFiber q (q.1 z.1.1.1.2).1
          (q.1 z.1.2.1).1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0} →
        mckayWormaldSameCellPair n d × (Fin d × Fin d) :=
    fun z => (z.1.1, ((choose z).1, (q.1 z.1.2.1).2))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldSameCellPair n d × (Fin d × Fin d) => r.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun r : mckayWormaldSameCellPair n d × (Fin d × Fin d) => r.2.1) h
    have hport : (q.1 x.1.2.1).2 = (q.1 y.1.2.1).2 :=
      congrArg
        (fun r : mckayWormaldSameCellPair n d × (Fin d × Fin d) => r.2.2) h
    have ha' : x.1.1.1.2 = y.1.1.1.2 :=
      congrArg (fun r : mckayWormaldSameCellPair n d => r.1.2) hpair
    have hCcell :
        (q.1 x.1.1.1.2).1 = (q.1 y.1.1.1.2).1 :=
      congrArg (fun z : Fin n × Fin d => (q.1 z).1) ha'
    have hpoint :
        ((q.1 x.1.1.1.2).1, (choose x).1) =
          ((q.1 y.1.1.1.2).1, (choose y).1) := by
      apply Prod.ext
      · exact hCcell
      · exact hchoose
    have hCprimeCell : (q.1 x.1.2.1).1 = (q.1 y.1.2.1).1 := by
      calc
        (q.1 x.1.2.1).1 =
            (q.1 ((q.1 x.1.1.1.2).1, (choose x).1)).1 :=
          (choose x).2.symm
        _ = (q.1 ((q.1 y.1.1.1.2).1, (choose y).1)).1 :=
          congrArg (fun z : Fin n × Fin d => (q.1 z).1) hpoint
        _ = (q.1 y.1.2.1).1 := (choose y).2
    have hc' : q.1 x.1.2.1 = q.1 y.1.2.1 :=
      Prod.ext hCprimeCell hport
    have hb' : x.1.2.1 = y.1.2.1 :=
      mckayWormaldPairing_injective q hc'
    apply Subtype.ext
    exact Prod.ext hpair (Subtype.ext hb')
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldSameCellPair n d × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

theorem mckayWormaldLSwitching_reverseBadChoice_card_a_eq_bPrime_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 = z.2.1.1} ≤
      Fintype.card (mckayWormaldSameCellPair n d) * d := by
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 = z.2.1.1} →
        mckayWormaldSameCellPair n d × Fin d :=
    fun z => (z.1.1, z.1.2.1.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.1) h
    have hport : x.1.2.1.2 = y.1.2.1.2 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.2) h
    apply Subtype.ext
    apply Prod.ext
    · exact hpair
    · apply Subtype.ext
      apply Prod.ext
      · calc
          x.1.2.1.1 = x.1.1.1.1.1 := x.2.symm
          _ = y.1.1.1.1.1 :=
            congrArg (fun z : mckayWormaldSameCellPair n d => z.1.1.1) hpair
          _ = y.1.2.1.1 := y.2
      · exact hport
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          z.1.1.1.1 = z.2.1.1} ≤
      Fintype.card (mckayWormaldSameCellPair n d × Fin d) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldSameCellPair n d) * d := by
      simp

theorem mckayWormaldLSwitching_reverseBadChoice_card_a_eq_cPrime_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 = (q.1 z.2.1).1} ≤
      Fintype.card (mckayWormaldSameCellPair n d) * d := by
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 = (q.1 z.2.1).1} →
        mckayWormaldSameCellPair n d × Fin d :=
    fun z => (z.1.1, (q.1 z.1.2.1).2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.1) h
    have hport : (q.1 x.1.2.1).2 = (q.1 y.1.2.1).2 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.2) h
    have hcell :
        (q.1 x.1.2.1).1 = (q.1 y.1.2.1).1 := by
      calc
        (q.1 x.1.2.1).1 = x.1.1.1.1.1 := x.2.symm
        _ = y.1.1.1.1.1 :=
          congrArg (fun z : mckayWormaldSameCellPair n d => z.1.1.1) hpair
        _ = (q.1 y.1.2.1).1 := y.2
    have hpoint : q.1 x.1.2.1 = q.1 y.1.2.1 :=
      Prod.ext hcell hport
    have hprime : x.1.2.1 = y.1.2.1 :=
      mckayWormaldPairing_injective q hpoint
    apply Subtype.ext
    apply Prod.ext
    · exact hpair
    · apply Subtype.ext
      exact hprime
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          z.1.1.1.1 = (q.1 z.2.1).1} ≤
      Fintype.card (mckayWormaldSameCellPair n d × Fin d) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldSameCellPair n d) * d := by
      simp

theorem mckayWormaldLSwitching_reverseBadChoice_card_b_eq_bPrime_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        (q.1 z.1.1.1).1 = z.2.1.1} ≤
      Fintype.card (mckayWormaldSameCellPair n d) * d := by
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        (q.1 z.1.1.1).1 = z.2.1.1} →
        mckayWormaldSameCellPair n d × Fin d :=
    fun z => (z.1.1, z.1.2.1.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.1) h
    have hport : x.1.2.1.2 = y.1.2.1.2 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.2) h
    have ha : x.1.1.1.1 = y.1.1.1.1 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d => z.1.1) hpair
    have hcell :
        (q.1 x.1.1.1.1).1 = (q.1 y.1.1.1.1).1 :=
      congrArg (fun z : Fin n × Fin d => (q.1 z).1) ha
    have hbcell : x.1.2.1.1 = y.1.2.1.1 := by
      calc
        x.1.2.1.1 = (q.1 x.1.1.1.1).1 := x.2.symm
        _ = (q.1 y.1.1.1.1).1 := hcell
        _ = y.1.2.1.1 := y.2
    have hb' : x.1.2.1 = y.1.2.1 :=
      Prod.ext hbcell hport
    apply Subtype.ext
    apply Prod.ext
    · exact hpair
    · apply Subtype.ext
      exact hb'
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          (q.1 z.1.1.1).1 = z.2.1.1} ≤
      Fintype.card (mckayWormaldSameCellPair n d × Fin d) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldSameCellPair n d) * d := by
      simp

theorem mckayWormaldLSwitching_reverseBadChoice_card_b_eq_cPrime_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        (q.1 z.1.1.1).1 = (q.1 z.2.1).1} ≤
      Fintype.card (mckayWormaldSameCellPair n d) * d := by
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        (q.1 z.1.1.1).1 = (q.1 z.2.1).1} →
        mckayWormaldSameCellPair n d × Fin d :=
    fun z => (z.1.1, (q.1 z.1.2.1).2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.1) h
    have hport : (q.1 x.1.2.1).2 = (q.1 y.1.2.1).2 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.2) h
    have ha : x.1.1.1.1 = y.1.1.1.1 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d => z.1.1) hpair
    have hcellA :
        (q.1 x.1.1.1.1).1 = (q.1 y.1.1.1.1).1 :=
      congrArg (fun z : Fin n × Fin d => (q.1 z).1) ha
    have hcell :
        (q.1 x.1.2.1).1 = (q.1 y.1.2.1).1 := by
      calc
        (q.1 x.1.2.1).1 = (q.1 x.1.1.1.1).1 := x.2.symm
        _ = (q.1 y.1.1.1.1).1 := hcellA
        _ = (q.1 y.1.2.1).1 := y.2
    have hpoint : q.1 x.1.2.1 = q.1 y.1.2.1 :=
      Prod.ext hcell hport
    have hprime : x.1.2.1 = y.1.2.1 :=
      mckayWormaldPairing_injective q hpoint
    apply Subtype.ext
    apply Prod.ext
    · exact hpair
    · apply Subtype.ext
      exact hprime
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          (q.1 z.1.1.1).1 = (q.1 z.2.1).1} ≤
      Fintype.card (mckayWormaldSameCellPair n d × Fin d) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldSameCellPair n d) * d := by
      simp

theorem mckayWormaldLSwitching_reverseBadChoice_card_bPrime_eq_c_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.2.1.1 = (q.1 z.1.1.2).1} ≤
      Fintype.card (mckayWormaldSameCellPair n d) * d := by
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.2.1.1 = (q.1 z.1.1.2).1} →
        mckayWormaldSameCellPair n d × Fin d :=
    fun z => (z.1.1, z.1.2.1.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.1) h
    have hport : x.1.2.1.2 = y.1.2.1.2 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.2) h
    have ha' : x.1.1.1.2 = y.1.1.1.2 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d => z.1.2) hpair
    have hcellC :
        (q.1 x.1.1.1.2).1 = (q.1 y.1.1.1.2).1 :=
      congrArg (fun z : Fin n × Fin d => (q.1 z).1) ha'
    have hbcell : x.1.2.1.1 = y.1.2.1.1 := by
      calc
        x.1.2.1.1 = (q.1 x.1.1.1.2).1 := x.2
        _ = (q.1 y.1.1.1.2).1 := hcellC
        _ = y.1.2.1.1 := y.2.symm
    have hb' : x.1.2.1 = y.1.2.1 :=
      Prod.ext hbcell hport
    apply Subtype.ext
    apply Prod.ext
    · exact hpair
    · apply Subtype.ext
      exact hb'
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          z.2.1.1 = (q.1 z.1.1.2).1} ≤
      Fintype.card (mckayWormaldSameCellPair n d × Fin d) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldSameCellPair n d) * d := by
      simp

theorem mckayWormaldLSwitching_reverseBadChoice_card_c_eq_cPrime_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        (q.1 z.1.1.2).1 = (q.1 z.2.1).1} ≤
      Fintype.card (mckayWormaldSameCellPair n d) * d := by
  let f :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        (q.1 z.1.1.2).1 = (q.1 z.2.1).1} →
        mckayWormaldSameCellPair n d × Fin d :=
    fun z => (z.1.1, (q.1 z.1.2.1).2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpair : x.1.1 = y.1.1 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.1) h
    have hport : (q.1 x.1.2.1).2 = (q.1 y.1.2.1).2 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d × Fin d => z.2) h
    have ha' : x.1.1.1.2 = y.1.1.1.2 :=
      congrArg
        (fun z : mckayWormaldSameCellPair n d => z.1.2) hpair
    have hcellC :
        (q.1 x.1.1.1.2).1 = (q.1 y.1.1.1.2).1 :=
      congrArg (fun z : Fin n × Fin d => (q.1 z).1) ha'
    have hcell :
        (q.1 x.1.2.1).1 = (q.1 y.1.2.1).1 := by
      calc
        (q.1 x.1.2.1).1 = (q.1 x.1.1.1.2).1 := x.2.symm
        _ = (q.1 y.1.1.1.2).1 := hcellC
        _ = (q.1 y.1.2.1).1 := y.2
    have hpoint : q.1 x.1.2.1 = q.1 y.1.2.1 :=
      Prod.ext hcell hport
    have hprime : x.1.2.1 = y.1.2.1 :=
      mckayWormaldPairing_injective q hpoint
    apply Subtype.ext
    apply Prod.ext
    · exact hpair
    · apply Subtype.ext
      exact hprime
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          (q.1 z.1.1.2).1 = (q.1 z.2.1).1} ≤
      Fintype.card (mckayWormaldSameCellPair n d × Fin d) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldSameCellPair n d) * d := by
      simp

theorem mckayWormaldLSwitching_reverseBadChoice_card_cell_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        z.1.1.1.1 = z.2.1.1 ∨
          z.1.1.1.1 = (q.1 z.2.1).1 ∨
          (q.1 z.1.1.1).1 = z.2.1.1 ∨
          (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
          z.2.1.1 = (q.1 z.1.1.2).1 ∨
          (q.1 z.1.1.2).1 = (q.1 z.2.1).1} ≤
      6 * Fintype.card (mckayWormaldSameCellPair n d) * d := by
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          z.1.1.1.1 = z.2.1.1 ∨
            z.1.1.1.1 = (q.1 z.2.1).1 ∨
            (q.1 z.1.1.1).1 = z.2.1.1 ∨
            (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
            z.2.1.1 = (q.1 z.1.1.2).1 ∨
            (q.1 z.1.1.2).1 = (q.1 z.2.1).1} ≤
        Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              z.1.1.1.1 = z.2.1.1} +
          Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              z.1.1.1.1 = (q.1 z.2.1).1 ∨
                (q.1 z.1.1.1).1 = z.2.1.1 ∨
                (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
                z.2.1.1 = (q.1 z.1.1.2).1 ∨
                (q.1 z.1.1.2).1 = (q.1 z.2.1).1} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              z.1.1.1.1 = z.2.1.1} +
          (Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                z.1.1.1.1 = (q.1 z.2.1).1} +
            Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                (q.1 z.1.1.1).1 = z.2.1.1 ∨
                  (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
                  z.2.1.1 = (q.1 z.1.1.2).1 ∨
                  (q.1 z.1.1.2).1 = (q.1 z.2.1).1}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              z.1.1.1.1 = z.2.1.1} +
          (Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                z.1.1.1.1 = (q.1 z.2.1).1} +
            (Fintype.card
                {z : mckayWormaldLSwitchingReverseInitialChoice q //
                  (q.1 z.1.1.1).1 = z.2.1.1} +
              Fintype.card
                {z : mckayWormaldLSwitchingReverseInitialChoice q //
                  (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
                    z.2.1.1 = (q.1 z.1.1.2).1 ∨
                    (q.1 z.1.1.2).1 = (q.1 z.2.1).1})) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              z.1.1.1.1 = z.2.1.1} +
          (Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                z.1.1.1.1 = (q.1 z.2.1).1} +
            (Fintype.card
                {z : mckayWormaldLSwitchingReverseInitialChoice q //
                  (q.1 z.1.1.1).1 = z.2.1.1} +
              (Fintype.card
                  {z : mckayWormaldLSwitchingReverseInitialChoice q //
                    (q.1 z.1.1.1).1 = (q.1 z.2.1).1} +
                Fintype.card
                  {z : mckayWormaldLSwitchingReverseInitialChoice q //
                    z.2.1.1 = (q.1 z.1.1.2).1 ∨
                      (q.1 z.1.1.2).1 = (q.1 z.2.1).1}))) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              z.1.1.1.1 = z.2.1.1} +
          (Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                z.1.1.1.1 = (q.1 z.2.1).1} +
            (Fintype.card
                {z : mckayWormaldLSwitchingReverseInitialChoice q //
                  (q.1 z.1.1.1).1 = z.2.1.1} +
              (Fintype.card
                  {z : mckayWormaldLSwitchingReverseInitialChoice q //
                    (q.1 z.1.1.1).1 = (q.1 z.2.1).1} +
                (Fintype.card
                    {z : mckayWormaldLSwitchingReverseInitialChoice q //
                      z.2.1.1 = (q.1 z.1.1.2).1} +
                  Fintype.card
                    {z : mckayWormaldLSwitchingReverseInitialChoice q //
                      (q.1 z.1.1.2).1 = (q.1 z.2.1).1})))) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _) _
    _ ≤ Fintype.card (mckayWormaldSameCellPair n d) * d +
          (Fintype.card (mckayWormaldSameCellPair n d) * d +
            (Fintype.card (mckayWormaldSameCellPair n d) * d +
              (Fintype.card (mckayWormaldSameCellPair n d) * d +
                (Fintype.card (mckayWormaldSameCellPair n d) * d +
                  Fintype.card (mckayWormaldSameCellPair n d) * d)))) := by
      exact Nat.add_le_add
        (mckayWormaldLSwitching_reverseBadChoice_card_a_eq_bPrime_le q)
        (Nat.add_le_add
          (mckayWormaldLSwitching_reverseBadChoice_card_a_eq_cPrime_le q)
          (Nat.add_le_add
            (mckayWormaldLSwitching_reverseBadChoice_card_b_eq_bPrime_le q)
            (Nat.add_le_add
              (mckayWormaldLSwitching_reverseBadChoice_card_b_eq_cPrime_le q)
              (Nat.add_le_add
                (mckayWormaldLSwitching_reverseBadChoice_card_bPrime_eq_c_le q)
                (mckayWormaldLSwitching_reverseBadChoice_card_c_eq_cPrime_le q)))))
    _ = 6 * Fintype.card (mckayWormaldSameCellPair n d) * d := by
      ring

/-- For a truncated pairing `q` with no triple links, the number of bad reverse initial choices is
at most the sum of the bounds for loops at `A`, cell coincidences, double-link failures and
existing links `B–B'` or `C–C'`. -/
theorem mckayWormaldLSwitching_reverseBadChoice_card_allExclusions_le
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0 ∨
          (z.1.1.1.1 = z.2.1.1 ∨
            z.1.1.1.1 = (q.1 z.2.1).1 ∨
            (q.1 z.1.1.1).1 = z.2.1.1 ∨
            (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
            z.2.1.1 = (q.1 z.1.1.2).1 ∨
            (q.1 z.1.1.2).1 = (q.1 z.2.1).1) ∨
          ((z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
              (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
            (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
              pairingCellMultiplicity q z.1.1.1.1
                (q.1 z.1.1.1).1 ≠ 1) ∨
            (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
              pairingCellMultiplicity q z.1.1.1.1
                (q.1 z.1.1.2).1 ≠ 1)) ∨
          (pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
            pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0)} ≤
      Fintype.card (mckayWormaldLoopEndpointAll q) * d ^ 2 *
          Fintype.card (mckayWormaldSingleLinkEndpoint q) +
        6 * Fintype.card (mckayWormaldSameCellPair n d) * d +
        3 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint q) +
        2 * Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := by
  have hdouble :
      Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
              (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
            (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
              pairingCellMultiplicity q z.1.1.1.1
                (q.1 z.1.1.1).1 ≠ 1) ∨
            (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
              pairingCellMultiplicity q z.1.1.1.1
                (q.1 z.1.1.2).1 ≠ 1)} ≤
        3 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint q) := by
    calc
      Fintype.card
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
              (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                pairingCellMultiplicity q z.1.1.1.1
                  (q.1 z.1.1.1).1 ≠ 1) ∨
              (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
                pairingCellMultiplicity q z.1.1.1.1
                  (q.1 z.1.1.2).1 ≠ 1)} ≤
          Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                  (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1} +
            Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                    pairingCellMultiplicity q z.1.1.1.1
                      (q.1 z.1.1.1).1 ≠ 1) ∨
                  (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
                    pairingCellMultiplicity q z.1.1.1.1
                      (q.1 z.1.1.2).1 ≠ 1)} :=
        Fintype.card_subtype_or _ _
      _ ≤ Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                  (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1} +
            (Fintype.card
                {z : mckayWormaldLSwitchingReverseInitialChoice q //
                  z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                    pairingCellMultiplicity q z.1.1.1.1
                      (q.1 z.1.1.1).1 ≠ 1} +
              Fintype.card
                {z : mckayWormaldLSwitchingReverseInitialChoice q //
                  z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
                    pairingCellMultiplicity q z.1.1.1.1
                      (q.1 z.1.1.2).1 ≠ 1}) := by
        exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
      _ ≤ Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
              Fintype.card (mckayWormaldSingleLinkEndpoint q) +
            (Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
                Fintype.card (mckayWormaldSingleLinkEndpoint q) +
              Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
                Fintype.card (mckayWormaldSingleLinkEndpoint q)) := by
        exact Nat.add_le_add
          (mckayWormaldLSwitching_reverseBadChoice_card_double_bc_le ht htr)
          (Nat.add_le_add
            (mckayWormaldLSwitching_reverseBadChoice_card_double_ab_le ht htr)
            (mckayWormaldLSwitching_reverseBadChoice_card_double_ac_le ht htr))
      _ = 3 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint q) := by
        ring
  have hnew :
      Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
            pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0} ≤
        2 * Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := by
    calc
      Fintype.card
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
              pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0} ≤
          Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0} +
            Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0} :=
        Fintype.card_subtype_or _ _
      _ ≤ Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 +
            Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := by
        exact Nat.add_le_add
          (mckayWormaldLSwitching_reverseBadChoice_card_new_b_bPrime_le q)
          (mckayWormaldLSwitching_reverseBadChoice_card_new_c_cPrime_le q)
      _ = 2 * Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := by
        ring
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0 ∨
            (z.1.1.1.1 = z.2.1.1 ∨
              z.1.1.1.1 = (q.1 z.2.1).1 ∨
              (q.1 z.1.1.1).1 = z.2.1.1 ∨
              (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
              z.2.1.1 = (q.1 z.1.1.2).1 ∨
              (q.1 z.1.1.2).1 = (q.1 z.2.1).1) ∨
            ((z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
              (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                pairingCellMultiplicity q z.1.1.1.1
                  (q.1 z.1.1.1).1 ≠ 1) ∨
              (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
                pairingCellMultiplicity q z.1.1.1.1
                  (q.1 z.1.1.2).1 ≠ 1)) ∨
            (pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
              pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0)} ≤
        Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0} +
          Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              (z.1.1.1.1 = z.2.1.1 ∨
                z.1.1.1.1 = (q.1 z.2.1).1 ∨
                (q.1 z.1.1.1).1 = z.2.1.1 ∨
                (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
                z.2.1.1 = (q.1 z.1.1.2).1 ∨
                (q.1 z.1.1.2).1 = (q.1 z.2.1).1) ∨
              ((z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                  (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
                (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                  pairingCellMultiplicity q z.1.1.1.1
                    (q.1 z.1.1.1).1 ≠ 1) ∨
                (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
                  pairingCellMultiplicity q z.1.1.1.1
                    (q.1 z.1.1.2).1 ≠ 1)) ∨
              (pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
                pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0)} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0} +
          (Fintype.card
              {z : mckayWormaldLSwitchingReverseInitialChoice q //
                z.1.1.1.1 = z.2.1.1 ∨
                  z.1.1.1.1 = (q.1 z.2.1).1 ∨
                  (q.1 z.1.1.1).1 = z.2.1.1 ∨
                  (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
                  z.2.1.1 = (q.1 z.1.1.2).1 ∨
                  (q.1 z.1.1.2).1 = (q.1 z.2.1).1} +
            (Fintype.card
                {z : mckayWormaldLSwitchingReverseInitialChoice q //
                  (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                      (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
                    (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                      pairingCellMultiplicity q z.1.1.1.1
                        (q.1 z.1.1.1).1 ≠ 1) ∨
                    (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
                      pairingCellMultiplicity q z.1.1.1.1
                        (q.1 z.1.1.2).1 ≠ 1)} +
              Fintype.card
                {z : mckayWormaldLSwitchingReverseInitialChoice q //
                  pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
                    pairingCellMultiplicity q (q.1 z.1.1.2).1
                      (q.1 z.2.1).1 ≠ 0})) := by
      apply le_trans
      · exact Nat.add_le_add_left
          (Fintype.card_subtype_or
            (fun z : mckayWormaldLSwitchingReverseInitialChoice q =>
              z.1.1.1.1 = z.2.1.1 ∨
                z.1.1.1.1 = (q.1 z.2.1).1 ∨
                (q.1 z.1.1.1).1 = z.2.1.1 ∨
                (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
                z.2.1.1 = (q.1 z.1.1.2).1 ∨
                (q.1 z.1.1.2).1 = (q.1 z.2.1).1)
            (fun z : mckayWormaldLSwitchingReverseInitialChoice q =>
              ((z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                    (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
                  (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                    pairingCellMultiplicity q z.1.1.1.1
                      (q.1 z.1.1.1).1 ≠ 1) ∨
                  (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
                    pairingCellMultiplicity q z.1.1.1.1
                      (q.1 z.1.1.2).1 ≠ 1)) ∨
                (pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
                  pairingCellMultiplicity q (q.1 z.1.1.2).1
                    (q.1 z.2.1).1 ≠ 0))) _
      · exact Nat.add_le_add_left
          (Nat.add_le_add_left
            (Fintype.card_subtype_or
              (fun z : mckayWormaldLSwitchingReverseInitialChoice q =>
                (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                    (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
                  (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                    pairingCellMultiplicity q z.1.1.1.1
                      (q.1 z.1.1.1).1 ≠ 1) ∨
                  (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
                    pairingCellMultiplicity q z.1.1.1.1
                      (q.1 z.1.1.2).1 ≠ 1))
              (fun z : mckayWormaldLSwitchingReverseInitialChoice q =>
                pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
                  pairingCellMultiplicity q (q.1 z.1.1.2).1
                    (q.1 z.2.1).1 ≠ 0)) _) _
    _ ≤ Fintype.card (mckayWormaldLoopEndpointAll q) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint q) +
          (6 * Fintype.card (mckayWormaldSameCellPair n d) * d +
            (3 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
                Fintype.card (mckayWormaldSingleLinkEndpoint q) +
              2 * Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2)) := by
      exact Nat.add_le_add
        (mckayWormaldLSwitching_reverseBadChoice_card_diagonal_le q)
        (Nat.add_le_add
          (mckayWormaldLSwitching_reverseBadChoice_card_cell_le q)
          (Nat.add_le_add hdouble hnew))
    _ = Fintype.card (mckayWormaldLoopEndpointAll q) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint q) +
          6 * Fintype.card (mckayWormaldSameCellPair n d) * d +
          3 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint q) +
          2 * Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := by
      ring

theorem mckayWormaldLSwitchingReverseInitialChoiceMap_leftInverse
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : {z : mckayWormaldLSwitchingReverseInitialChoice q //
      ¬ mckayWormaldLSwitchingReverseBadChoice q z}) :
    mckayWormaldLSwitchingReverseInitialChoiceMap (q := q)
        (⟨(mckayWormaldLSwitchingReverseLabelOfInitialChoice q z).1,
          (mckayWormaldLSwitchingReverseLabelOfInitialChoice q z).2.1⟩ :
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingReversePredicate q x}) = z.1 := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    rfl

lemma mckayWormaldLSwitchingReverseLabelOfInitialChoice_injective
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Function.Injective
      (mckayWormaldLSwitchingReverseLabelOfInitialChoice q) := by
  intro z w hzw
  have hmap :
      mckayWormaldLSwitchingReverseInitialChoiceMap (q := q)
          (⟨(mckayWormaldLSwitchingReverseLabelOfInitialChoice q z).1,
            (mckayWormaldLSwitchingReverseLabelOfInitialChoice q z).2.1⟩ :
            {x : mckayWormaldLSwitchingLabel n d //
              mckayWormaldLSwitchingReversePredicate q x}) =
        mckayWormaldLSwitchingReverseInitialChoiceMap (q := q)
          (⟨(mckayWormaldLSwitchingReverseLabelOfInitialChoice q w).1,
            (mckayWormaldLSwitchingReverseLabelOfInitialChoice q w).2.1⟩ :
            {x : mckayWormaldLSwitchingLabel n d //
              mckayWormaldLSwitchingReversePredicate q x}) := by
    exact congrArg
      (fun x : {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingReversePredicate q x ∧
            pairingCellMultiplicity q x.a.1 x.a.1 = 0} =>
        mckayWormaldLSwitchingReverseInitialChoiceMap (q := q)
          (⟨x.1, x.2.1⟩ :
            {x : mckayWormaldLSwitchingLabel n d //
              mckayWormaldLSwitchingReversePredicate q x})) hzw
  have hz := mckayWormaldLSwitchingReverseInitialChoiceMap_leftInverse q z
  have hw := mckayWormaldLSwitchingReverseInitialChoiceMap_leftInverse q w
  have hraw : z.1 = w.1 := by
    calc
      z.1 =
          mckayWormaldLSwitchingReverseInitialChoiceMap (q := q)
            (⟨(mckayWormaldLSwitchingReverseLabelOfInitialChoice q z).1,
              (mckayWormaldLSwitchingReverseLabelOfInitialChoice q z).2.1⟩ :
              {x : mckayWormaldLSwitchingLabel n d //
                mckayWormaldLSwitchingReversePredicate q x}) := hz.symm
      _ =
          mckayWormaldLSwitchingReverseInitialChoiceMap (q := q)
            (⟨(mckayWormaldLSwitchingReverseLabelOfInitialChoice q w).1,
              (mckayWormaldLSwitchingReverseLabelOfInitialChoice q w).2.1⟩ :
              {x : mckayWormaldLSwitchingLabel n d //
                mckayWormaldLSwitchingReversePredicate q x}) := hmap
      _ = w.1 := hw
  exact Subtype.ext hraw

/-- Reverse initial choices that are not bad inject into valid reverse labels. -/
theorem mckayWormaldLSwitching_reverseValidLabel_card_ge_exclusionComplement
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          ¬ mckayWormaldLSwitchingReverseBadChoice q z} ≤
      Fintype.card
        {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingReversePredicate q x ∧
            pairingCellMultiplicity q x.a.1 x.a.1 = 0} :=
  Fintype.card_le_of_injective
    (mckayWormaldLSwitchingReverseLabelOfInitialChoice q)
    (mckayWormaldLSwitchingReverseLabelOfInitialChoice_injective q)

/-- For a truncated pairing `q` with no triple links, the number of reverse `l`-switchings is at
least the number of reverse initial choices minus the bound of
`mckayWormaldLSwitching_reverseBadChoice_card_allExclusions_le`. -/
theorem mckayWormaldLSwitching_reverseValidLabel_card_ge_initial_sub_badBound
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card (mckayWormaldLSwitchingReverseInitialChoice q) -
        (Fintype.card (mckayWormaldLoopEndpointAll q) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint q) +
          6 * Fintype.card (mckayWormaldSameCellPair n d) * d +
          3 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint q) +
          2 * Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2) ≤
      Fintype.card
        {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingReversePredicate q x ∧
            pairingCellMultiplicity q x.a.1 x.a.1 = 0} := by
  have hbad :=
    mckayWormaldLSwitching_reverseBadChoice_card_allExclusions_le ht htr
  let e :
      {z : mckayWormaldLSwitchingReverseInitialChoice q //
          pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0 ∨
            (z.1.1.1.1 = z.2.1.1 ∨
              z.1.1.1.1 = (q.1 z.2.1).1 ∨
              (q.1 z.1.1.1).1 = z.2.1.1 ∨
              (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
              z.2.1.1 = (q.1 z.1.1.2).1 ∨
              (q.1 z.1.1.2).1 = (q.1 z.2.1).1) ∨
            ((z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
              (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                pairingCellMultiplicity q z.1.1.1.1
                  (q.1 z.1.1.1).1 ≠ 1) ∨
              (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
                pairingCellMultiplicity q z.1.1.1.1
                  (q.1 z.1.1.2).1 ≠ 1)) ∨
            (pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
              pairingCellMultiplicity q (q.1 z.1.1.2).1 (q.1 z.2.1).1 ≠ 0)} ≃
        {z : mckayWormaldLSwitchingReverseInitialChoice q //
          mckayWormaldLSwitchingReverseBadChoice q z} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro z
      rfl)
  have hbad' :
      Fintype.card
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            mckayWormaldLSwitchingReverseBadChoice q z} ≤
        Fintype.card (mckayWormaldLoopEndpointAll q) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint q) +
          6 * Fintype.card (mckayWormaldSameCellPair n d) * d +
          3 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint q) +
          2 * Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := by
    calc
      Fintype.card
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            mckayWormaldLSwitchingReverseBadChoice q z} =
          Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              pairingCellMultiplicity q z.1.1.1.1 z.1.1.1.1 ≠ 0 ∨
                (z.1.1.1.1 = z.2.1.1 ∨
                  z.1.1.1.1 = (q.1 z.2.1).1 ∨
                  (q.1 z.1.1.1).1 = z.2.1.1 ∨
                  (q.1 z.1.1.1).1 = (q.1 z.2.1).1 ∨
                  z.2.1.1 = (q.1 z.1.1.2).1 ∨
                  (q.1 z.1.1.2).1 = (q.1 z.2.1).1) ∨
                ((z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                    (q.1 z.1.1.1).1 = (q.1 z.1.1.2).1) ∨
                  (z.1.1.1.1 ≠ (q.1 z.1.1.1).1 ∧
                    pairingCellMultiplicity q z.1.1.1.1
                      (q.1 z.1.1.1).1 ≠ 1) ∨
                  (z.1.1.1.1 ≠ (q.1 z.1.1.2).1 ∧
                    pairingCellMultiplicity q z.1.1.1.1
                      (q.1 z.1.1.2).1 ≠ 1)) ∨
                (pairingCellMultiplicity q (q.1 z.1.1.1).1 z.2.1.1 ≠ 0 ∨
                  pairingCellMultiplicity q (q.1 z.1.1.2).1
                    (q.1 z.2.1).1 ≠ 0)} :=
        (Fintype.card_congr e).symm
      _ ≤ Fintype.card (mckayWormaldLoopEndpointAll q) * d ^ 2 *
            Fintype.card (mckayWormaldSingleLinkEndpoint q) +
          6 * Fintype.card (mckayWormaldSameCellPair n d) * d +
          3 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint q) +
          2 * Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2 := hbad
  have hsub := hbad'
  have hcomp :=
    Fintype.card_subtype_compl
      (fun z : mckayWormaldLSwitchingReverseInitialChoice q =>
        mckayWormaldLSwitchingReverseBadChoice q z)
  calc
    Fintype.card (mckayWormaldLSwitchingReverseInitialChoice q) -
          (Fintype.card (mckayWormaldLoopEndpointAll q) * d ^ 2 *
              Fintype.card (mckayWormaldSingleLinkEndpoint q) +
            6 * Fintype.card (mckayWormaldSameCellPair n d) * d +
            3 * Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d *
              Fintype.card (mckayWormaldSingleLinkEndpoint q) +
            2 * Fintype.card (mckayWormaldSameCellPair n d) * d ^ 2) ≤
        Fintype.card (mckayWormaldLSwitchingReverseInitialChoice q) -
          Fintype.card
            {z : mckayWormaldLSwitchingReverseInitialChoice q //
              mckayWormaldLSwitchingReverseBadChoice q z} :=
      Nat.sub_le_sub_left hsub
        (Fintype.card (mckayWormaldLSwitchingReverseInitialChoice q))
    _ = Fintype.card
          {z : mckayWormaldLSwitchingReverseInitialChoice q //
            ¬ mckayWormaldLSwitchingReverseBadChoice q z} := hcomp.symm
    _ ≤ Fintype.card
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingReversePredicate q x ∧
              pairingCellMultiplicity q x.a.1 x.a.1 = 0} :=
      mckayWormaldLSwitching_reverseValidLabel_card_ge_exclusionComplement q

/-- Every configuration in the class `(ℓ - 1, δ, 0)` has at least
`n C(d, 2) R' - (2(ℓ - 1) d² R' + 6 n C(d, 2) d + 12 δ d R' + 2 n C(d, 2) d²)` reverse
`l`-switchings, `R' = n d - 2(ℓ - 1) - 4δ`. -/
theorem mckayWormaldLSwitching_reverseValidLabel_card_ge_class_sub_badBound
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0)
    (q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) :
    n * Nat.choose d 2 *
          (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
        (2 * (i.1.1 - 1) * d ^ 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
          6 * (n * Nat.choose d 2) * d +
          3 * (4 * i.2.1.1) * d *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
          2 * (n * Nat.choose d 2) * d ^ 2) ≤
      Fintype.card
        {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
            pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0} := by
  have htrPred :=
    mckayWormaldConfigurationClass_tripleLinkCount_eq
      (mckayWormaldClassIndexPred i) q
  have htr : mckayWormaldTripleLinkCount q.1.1 = 0 := by
    simpa [mckayWormaldClassIndexPred, hzero] using htrPred
  have hloopCount :=
    mckayWormaldConfigurationClass_loopCount_eq
      (mckayWormaldClassIndexPred i) q
  have hdoubleCount :=
    mckayWormaldConfigurationClass_doubleLinkCount_eq
      (mckayWormaldClassIndexPred i) q
  have hloopEndpoint :
      Fintype.card (mckayWormaldLoopEndpointAll q.1.1) =
        2 * (i.1.1 - 1) := by
    calc
      Fintype.card (mckayWormaldLoopEndpointAll q.1.1) =
          2 * mckayWormaldLoopPairCount q.1.1 :=
        mckayWormaldLoopEndpointAll_card q.1.1
      _ = 2 * (i.1.1 - 1) := by
        simpa [mckayWormaldClassIndexPred] using
          congrArg (fun x : ℕ => 2 * x) hloopCount
  have hdoubleEndpoint :
      Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
        4 * i.2.1.1 := by
    calc
      Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * mckayWormaldDoubleLinkCount q.1.1 :=
        mckayWormaldDoubleLinkEndpoint_card q.1.1
      _ = 4 * i.2.1.1 := by
        simpa [mckayWormaldClassIndexPred] using
          congrArg (fun x : ℕ => 4 * x) hdoubleCount
  have hsingle :
      Fintype.card (mckayWormaldSingleLinkEndpoint q.1.1) =
        n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1 := by
    simpa [hloopCount, hdoubleCount, mckayWormaldClassIndexPred,
      Fintype.card_prod] using
      (mckayWormaldSingleLinkEndpoint_card_of_tripleLinkCount_eq_zero
        q.1.2 htr)
  have hinitial :=
    mckayWormaldLSwitchingReverseInitialChoice_card_of_class_pred_zeroTriple
      i hzero q
  have hbound :=
    mckayWormaldLSwitching_reverseValidLabel_card_ge_initial_sub_badBound
      (q := q.1.1) q.1.2 htr
  rw [hinitial, hloopEndpoint, hdoubleEndpoint, hsingle,
    mckayWormaldSameCellPair_card] at hbound
  exact hbound

/-- Summed over the class `(ℓ - 1, δ, 0)`, the number of reverse `l`-switchings is at least
`|C(ℓ - 1, δ, 0)|` times the bound of
`mckayWormaldLSwitching_reverseValidLabel_card_ge_class_sub_badBound`. -/
theorem mckayWormaldLSwitching_reverseClassFiber_card_ge_validLabels
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) *
        (n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
          (2 * (i.1.1 - 1) * d ^ 2 *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
            6 * (n * Nat.choose d 2) * d +
            3 * (4 * i.2.1.1) * d *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
            2 * (n * Nat.choose d 2) * d ^ 2)) ≤
      ∑ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
        Fintype.card
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
              pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0} := by
  have hterm : ∀ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
      n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
          (2 * (i.1.1 - 1) * d ^ 2 *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
            6 * (n * Nat.choose d 2) * d +
            3 * (4 * i.2.1.1) * d *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
            2 * (n * Nat.choose d 2) * d ^ 2) ≤
        Fintype.card
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
              pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0} := by
    intro q
    exact mckayWormaldLSwitching_reverseValidLabel_card_ge_class_sub_badBound
      i hzero q
  calc
    Fintype.card (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) *
          (n * Nat.choose d 2 *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
            (2 * (i.1.1 - 1) * d ^ 2 *
                (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
              6 * (n * Nat.choose d 2) * d +
              3 * (4 * i.2.1.1) * d *
                (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
              2 * (n * Nat.choose d 2) * d ^ 2)) =
        ∑ _q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
          (n * Nat.choose d 2 *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
            (2 * (i.1.1 - 1) * d ^ 2 *
                (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
              6 * (n * Nat.choose d 2) * d +
              3 * (4 * i.2.1.1) * d *
                (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
              2 * (n * Nat.choose d 2) * d ^ 2)) := by
      simp
    _ ≤ ∑ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
        Fintype.card
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
              pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0} := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q

/-- Double counting of `l`-switchings, lower form: `|C(ℓ - 1, δ, 0)|` times the lower bound on
reverse switchings is at most `|C(ℓ, δ, 0)| · ℓ R²`, with `R = n d - 2ℓ - 4δ`. Requires `ℓ > 0`
and no triple links. -/
theorem mckayWormaldLSwitching_adjacentClass_incidence_ge
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.1.1)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) *
        (n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
          (2 * (i.1.1 - 1) * d ^ 2 *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
            6 * (n * Nat.choose d 2) * d +
            3 * (4 * i.2.1.1) * d *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
            2 * (n * Nat.choose d 2) * d ^ 2)) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2) := by
  calc
    Fintype.card (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) *
          (n * Nat.choose d 2 *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
            (2 * (i.1.1 - 1) * d ^ 2 *
                (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
              6 * (n * Nat.choose d 2) * d +
              3 * (4 * i.2.1.1) * d *
                (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
              2 * (n * Nat.choose d 2) * d ^ 2)) ≤
        ∑ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
          Fintype.card
            {x : mckayWormaldLSwitchingLabel n d //
              mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
                pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0} :=
      mckayWormaldLSwitching_reverseClassFiber_card_ge_validLabels i hzero
    _ = ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldLSwitchingLabel n d //
              mckayWormaldLSwitchingForwardPredicate p.1.1 x} :=
      (mckayWormaldLSwitching_classFiber_card_eq_sum i hi).symm
    _ ≤ Fintype.card (mckayWormaldConfigurationClass i) *
          (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2) :=
      mckayWormaldLSwitching_forwardClassFiber_card_le_initialChoices i hzero

theorem mckayWormaldFiveCellsDistinct_of_initialChoice_cellSeparated
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldLSwitchingForwardInitialChoice p)
    (hcell :
      z.1.1.1 ≠ z.2.1.1.1 ∧
        z.1.1.1 ≠ (p.1 z.2.1.1).1 ∧
        z.1.1.1 ≠ z.2.2.1.1 ∧
        z.1.1.1 ≠ (p.1 z.2.2.1).1 ∧
        z.2.1.1.1 ≠ z.2.2.1.1 ∧
        z.2.1.1.1 ≠ (p.1 z.2.2.1).1 ∧
        (p.1 z.2.1.1).1 ≠ z.2.2.1.1 ∧
        (p.1 z.2.1.1).1 ≠ (p.1 z.2.2.1).1) :
    mckayWormaldFiveCellsDistinct
      z.1.1.1 z.2.1.1.1 (p.1 z.2.1.1).1
      z.2.2.1.1 (p.1 z.2.2.1).1 := by
  rcases hcell with ⟨hab, hab', hac, hac', hbc, hbc', hb'c, hb'c'⟩
  have hbb' : z.2.1.1.1 ≠ (p.1 z.2.1.1).1 :=
    z.2.1.2.1
  have hcc' : z.2.2.1.1 ≠ (p.1 z.2.2.1).1 :=
    z.2.2.2.1
  exact ⟨hab, hab', hac, hac', hbb', hbc, hbc', hb'c, hb'c', hcc'⟩

/-- The forward label `(a, p a, b, p b, c, p c)` built from a forward initial choice `(a, b, c)`
that avoids all the cell coincidences and existing links excluded by the forward switching. -/
noncomputable def mckayWormaldLSwitchingForwardLabelOfInitialChoice
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    {z : mckayWormaldLSwitchingForwardInitialChoice p //
      ¬ ((z.1.1.1 = z.2.1.1.1 ∨
          z.1.1.1 = (p.1 z.2.1.1).1 ∨
          z.1.1.1 = z.2.2.1.1 ∨
          z.1.1.1 = (p.1 z.2.2.1).1) ∨
        (z.2.1.1.1 = z.2.2.1.1 ∨
          z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
          (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
          (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1) ∨
        (pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.2.1.1).1
            (p.1 z.2.2.1).1 ≠ 0))} →
      {x : mckayWormaldLSwitchingLabel n d //
        mckayWormaldLSwitchingForwardPredicate p x} := by
  intro z
  have hloop :
      ¬ (z.1.1.1.1 = z.1.2.1.1.1 ∨
        z.1.1.1.1 = (p.1 z.1.2.1.1).1 ∨
        z.1.1.1.1 = z.1.2.2.1.1 ∨
        z.1.1.1.1 = (p.1 z.1.2.2.1).1) := by
    intro h
    apply z.2
    exact Or.inl h
  have hcross :
      ¬ (z.1.2.1.1.1 = z.1.2.2.1.1 ∨
        z.1.2.1.1.1 = (p.1 z.1.2.2.1).1 ∨
        (p.1 z.1.2.1.1).1 = z.1.2.2.1.1 ∨
        (p.1 z.1.2.1.1).1 = (p.1 z.1.2.2.1).1) := by
    intro h
    apply z.2
    exact Or.inr (Or.inl h)
  have hnew :
      ¬ (pairingCellMultiplicity p z.1.1.1.1 z.1.2.1.1.1 ≠ 0 ∨
        pairingCellMultiplicity p (p.1 z.1.1.1).1 z.1.2.2.1.1 ≠ 0 ∨
        pairingCellMultiplicity p (p.1 z.1.2.1.1).1 (p.1 z.1.2.2.1).1 ≠ 0) := by
    intro h
    apply z.2
    exact Or.inr (Or.inr h)
  have hloop' := hloop
  have hcross' := hcross
  have hnew' := hnew
  push Not at hloop' hcross' hnew'
  have hcells :
      mckayWormaldFiveCellsDistinct
        z.1.1.1.1 z.1.2.1.1.1 (p.1 z.1.2.1.1).1
        z.1.2.2.1.1 (p.1 z.1.2.2.1).1 :=
    mckayWormaldFiveCellsDistinct_of_initialChoice_cellSeparated p z.1
      ⟨hloop'.1, hloop'.2.1, hloop'.2.2.1, hloop'.2.2.2,
        hcross'.1, hcross'.2.1, hcross'.2.2.1, hcross'.2.2.2⟩
  have hloopMem := z.1.1.2
  simp only [mckayWormaldLoopPairFinset, Finset.mem_filter, Finset.mem_univ,
    true_and] at hloopMem
  have hnewAB : z.1.1.1.1 ≠ z.1.2.1.1.1 :=
    hloop'.1
  have hnewAC : (p.1 z.1.1.1).1 ≠ z.1.2.2.1.1 := by
    intro h
    apply hloop'.2.2.1
    calc
      z.1.1.1.1 = (p.1 z.1.1.1).1 := hloopMem.1.symm
      _ = z.1.2.2.1.1 := h
  have hnewBC : (p.1 z.1.2.1.1).1 ≠ (p.1 z.1.2.2.1).1 :=
    hcross'.2.2.2
  have hbcPoints : z.1.2.1.1 ≠ z.1.2.2.1 := by
    intro h
    apply hcross'.1
    exact congrArg Prod.fst h
  have hbcPrimePoints : z.1.2.1.1 ≠ p.1 z.1.2.2.1 := by
    intro h
    apply hcross'.2.1
    exact congrArg Prod.fst h
  have hpoints := mckayWormaldLSwitching_sixPointsDistinct_of_initialChoice
    z.1 hbcPoints hbcPrimePoints
  have hxAB0 : pairingCellMultiplicity p z.1.1.1.1 z.1.2.1.1.1 = 0 :=
    hnew'.1
  have hxAC0 : pairingCellMultiplicity p z.1.1.1.1 z.1.2.2.1.1 = 0 := by
    simpa [hloopMem.1] using hnew'.2.1
  have hxBC0 :
      pairingCellMultiplicity p (p.1 z.1.2.1.1).1 (p.1 z.1.2.2.1).1 = 0 :=
    hnew'.2.2
  let x : mckayWormaldLSwitchingLabel n d :=
    { a := z.1.1.1
      a' := p.1 z.1.1.1
      b := z.1.2.1.1
      b' := p.1 z.1.2.1.1
      c := z.1.2.2.1
      c' := p.1 z.1.2.2.1 }
  refine ⟨x, ?_⟩
  dsimp [x]
  exact ⟨hpoints, rfl, rfl, rfl, hloopMem.1.symm, hloopMem.2,
    z.1.2.1.2.1, z.1.2.2.2.1, hnewAB, hnewAC, hnewBC, hcells,
    hxAB0, hxAC0, z.1.2.1.2.2, z.1.2.2.2.2, hxBC0⟩

theorem mckayWormaldLSwitchingForwardInitialChoiceMap_leftInverse
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (z : {z : mckayWormaldLSwitchingForwardInitialChoice p //
      ¬ ((z.1.1.1 = z.2.1.1.1 ∨
          z.1.1.1 = (p.1 z.2.1.1).1 ∨
          z.1.1.1 = z.2.2.1.1 ∨
          z.1.1.1 = (p.1 z.2.2.1).1) ∨
        (z.2.1.1.1 = z.2.2.1.1 ∨
          z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
          (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
          (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1) ∨
        (pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.2.1.1).1
            (p.1 z.2.2.1).1 ≠ 0))}) :
    mckayWormaldLSwitchingForwardInitialChoiceMap
        (mckayWormaldLSwitchingForwardLabelOfInitialChoice p z) = z.1 := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

lemma mckayWormaldLSwitchingForwardLabelOfInitialChoice_injective
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Function.Injective
      (mckayWormaldLSwitchingForwardLabelOfInitialChoice p) := by
  intro z w hzw
  have hmap :
      mckayWormaldLSwitchingForwardInitialChoiceMap
          (mckayWormaldLSwitchingForwardLabelOfInitialChoice p z) =
        mckayWormaldLSwitchingForwardInitialChoiceMap
          (mckayWormaldLSwitchingForwardLabelOfInitialChoice p w) :=
    congrArg mckayWormaldLSwitchingForwardInitialChoiceMap hzw
  have hz := mckayWormaldLSwitchingForwardInitialChoiceMap_leftInverse p z
  have hw := mckayWormaldLSwitchingForwardInitialChoiceMap_leftInverse p w
  have hraw : z.1 = w.1 := by
    calc
      z.1 =
          mckayWormaldLSwitchingForwardInitialChoiceMap
            (mckayWormaldLSwitchingForwardLabelOfInitialChoice p z) := hz.symm
      _ =
          mckayWormaldLSwitchingForwardInitialChoiceMap
            (mckayWormaldLSwitchingForwardLabelOfInitialChoice p w) := hmap
      _ = w.1 := hw
  exact Subtype.ext hraw

/-- Initial choices avoiding all forward exclusions inject into valid forward labels. -/
theorem mckayWormaldLSwitching_forwardValidLabel_card_ge_exclusionComplement
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          ¬ ((z.1.1.1 = z.2.1.1.1 ∨
              z.1.1.1 = (p.1 z.2.1.1).1 ∨
              z.1.1.1 = z.2.2.1.1 ∨
              z.1.1.1 = (p.1 z.2.2.1).1) ∨
            (z.2.1.1.1 = z.2.2.1.1 ∨
              z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
              (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
              (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1) ∨
            (pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
              pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
              pairingCellMultiplicity p (p.1 z.2.1.1).1
                (p.1 z.2.2.1).1 ≠ 0))} ≤
      Fintype.card
        {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingForwardPredicate p x} :=
  Fintype.card_le_of_injective
    (mckayWormaldLSwitchingForwardLabelOfInitialChoice p)
    (mckayWormaldLSwitchingForwardLabelOfInitialChoice_injective p)

/-- The number of forward `l`-switchings at `p` is at least the number of forward initial choices
minus the bound of `mckayWormaldLSwitching_forwardBadChoice_card_allExclusions_le`. -/
theorem mckayWormaldLSwitching_forwardValidLabel_card_ge_initial_sub_badBound
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldLSwitchingForwardInitialChoice p) -
        (4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
            Fintype.card (mckayWormaldSingleLinkEndpoint p) +
          (4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
              Fintype.card (mckayWormaldSingleLinkEndpoint p) +
            3 * Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
              Fintype.card (mckayWormaldSingleLinkEndpoint p))) ≤
      Fintype.card
        {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingForwardPredicate p x} := by
  have hbad :=
    mckayWormaldLSwitching_forwardBadChoice_card_allExclusions_le p
  have hsub := Nat.sub_le_sub_left hbad
    (Fintype.card (mckayWormaldLSwitchingForwardInitialChoice p))
  have hcomp :=
    Fintype.card_subtype_compl
      (fun z : mckayWormaldLSwitchingForwardInitialChoice p =>
        (z.1.1.1 = z.2.1.1.1 ∨
          z.1.1.1 = (p.1 z.2.1.1).1 ∨
          z.1.1.1 = z.2.2.1.1 ∨
          z.1.1.1 = (p.1 z.2.2.1).1) ∨
        (z.2.1.1.1 = z.2.2.1.1 ∨
          z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
          (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
          (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1) ∨
        (pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
          pairingCellMultiplicity p (p.1 z.2.1.1).1
            (p.1 z.2.2.1).1 ≠ 0))
  calc
    Fintype.card (mckayWormaldLSwitchingForwardInitialChoice p) -
          (4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
              Fintype.card (mckayWormaldSingleLinkEndpoint p) +
            (4 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
                Fintype.card (mckayWormaldSingleLinkEndpoint p) +
              3 * Fintype.card (mckayWormaldLoopEndpoint p) * d ^ 2 *
                Fintype.card (mckayWormaldSingleLinkEndpoint p))) ≤
        Fintype.card (mckayWormaldLSwitchingForwardInitialChoice p) -
          Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              (z.1.1.1 = z.2.1.1.1 ∨
                z.1.1.1 = (p.1 z.2.1.1).1 ∨
                z.1.1.1 = z.2.2.1.1 ∨
                z.1.1.1 = (p.1 z.2.2.1).1) ∨
              (z.2.1.1.1 = z.2.2.1.1 ∨
                z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
                (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
                (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1) ∨
              (pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.2.1.1).1
                  (p.1 z.2.2.1).1 ≠ 0)} := hsub
    _ = Fintype.card
          {z : mckayWormaldLSwitchingForwardInitialChoice p //
            ¬ ((z.1.1.1 = z.2.1.1.1 ∨
                z.1.1.1 = (p.1 z.2.1.1).1 ∨
                z.1.1.1 = z.2.2.1.1 ∨
                z.1.1.1 = (p.1 z.2.2.1).1) ∨
              (z.2.1.1.1 = z.2.2.1.1 ∨
                z.2.1.1.1 = (p.1 z.2.2.1).1 ∨
                (p.1 z.2.1.1).1 = z.2.2.1.1 ∨
                (p.1 z.2.1.1).1 = (p.1 z.2.2.1).1) ∨
              (pairingCellMultiplicity p z.1.1.1 z.2.1.1.1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.1.1).1 z.2.2.1.1 ≠ 0 ∨
                pairingCellMultiplicity p (p.1 z.2.1.1).1
                  (p.1 z.2.2.1).1 ≠ 0))} := hcomp.symm
    _ ≤ Fintype.card
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingForwardPredicate p x} :=
      mckayWormaldLSwitching_forwardValidLabel_card_ge_exclusionComplement p

/-- Every configuration in the class `(ℓ, δ, 0)` has at least `ℓ R² - (8ℓ d R + 3ℓ d² R)`
forward `l`-switchings, `R = n d - 2ℓ - 4δ`. -/
theorem mckayWormaldLSwitching_forwardValidLabel_card_ge_class_sub_badBound
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0)
    (p : mckayWormaldConfigurationClass i) :
    i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
        (4 * i.1.1 * d *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
          (4 * i.1.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            3 * i.1.1 * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1))) ≤
      Fintype.card
        {x : mckayWormaldLSwitchingLabel n d //
          mckayWormaldLSwitchingForwardPredicate p.1.1 x} := by
  have htr : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p, hzero]
  have hloopCount := mckayWormaldConfigurationClass_loopCount_eq i p
  have hdoubleCount := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
  have hloopEndpoint :
      Fintype.card (mckayWormaldLoopEndpoint p.1.1) = i.1.1 := by
    calc
      Fintype.card (mckayWormaldLoopEndpoint p.1.1) =
          mckayWormaldLoopPairCount p.1.1 := by
        unfold mckayWormaldLoopEndpoint mckayWormaldLoopPairCount
        exact Fintype.card_of_subtype _ (by
          intro x
          simp)
      _ = i.1.1 := hloopCount
  have hsingle :
      Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1) =
        n * d - 2 * i.1.1 - 4 * i.2.1.1 := by
    simpa [hloopCount, hdoubleCount, Fintype.card_prod] using
      (mckayWormaldSingleLinkEndpoint_card_of_tripleLinkCount_eq_zero
        p.1.2 htr)
  have hinitial :=
    mckayWormaldLSwitchingForwardInitialChoice_card_of_class_zeroTriple
      i hzero p
  have hbound :=
    mckayWormaldLSwitching_forwardValidLabel_card_ge_initial_sub_badBound p.1.1
  rw [hinitial, hloopEndpoint, hsingle] at hbound
  exact hbound

/-- Summed over the class `(ℓ, δ, 0)`, the number of forward `l`-switchings is at least
`|C(ℓ, δ, 0)| (ℓ R² - (8ℓ d R + 3ℓ d² R))`, `R = n d - 2ℓ - 4δ`. -/
theorem mckayWormaldLSwitching_forwardClassFiber_card_ge_validLabels
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass i) *
        (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
          (4 * i.1.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              3 * i.1.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1)))) ≤
      ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingForwardPredicate p.1.1 x} := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
          (4 * i.1.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              3 * i.1.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1))) ≤
        Fintype.card
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingForwardPredicate p.1.1 x} := by
    intro p
    exact mckayWormaldLSwitching_forwardValidLabel_card_ge_class_sub_badBound
      i hzero p
  calc
    Fintype.card (mckayWormaldConfigurationClass i) *
          (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              (4 * i.1.1 * d *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
                3 * i.1.1 * d ^ 2 *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1)))) =
        ∑ _p : mckayWormaldConfigurationClass i,
          (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              (4 * i.1.1 * d *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
                3 * i.1.1 * d ^ 2 *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1)))) := by
      simp
    _ ≤ ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldLSwitchingLabel n d //
            mckayWormaldLSwitchingForwardPredicate p.1.1 x} := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p

/-- Double counting of `l`-switchings, upper form: `|C(ℓ, δ, 0)|` times the lower bound on
forward switchings is at most `|C(ℓ - 1, δ, 0)| · n C(d, 2) R'`, with `R = n d - 2ℓ - 4δ` and
`R' = n d - 2(ℓ - 1) - 4δ`. Requires `ℓ > 0` and no triple links. -/
theorem mckayWormaldLSwitching_adjacentClass_incidence_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.1.1)
    (hzero : i.2.2.1 = 0) :
    Fintype.card (mckayWormaldConfigurationClass i) *
        (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
          (4 * i.1.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              3 * i.1.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1)))) ≤
      Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexPred i)) *
        (n * Nat.choose d 2 *
          (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1)) := by
  calc
    Fintype.card (mckayWormaldConfigurationClass i) *
          (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              (4 * i.1.1 * d *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
                3 * i.1.1 * d ^ 2 *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1)))) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldLSwitchingLabel n d //
              mckayWormaldLSwitchingForwardPredicate p.1.1 x} :=
      mckayWormaldLSwitching_forwardClassFiber_card_ge_validLabels i hzero
    _ =
        ∑ q : mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i),
          Fintype.card
            {x : mckayWormaldLSwitchingLabel n d //
              mckayWormaldLSwitchingReversePredicate q.1.1 x ∧
                pairingCellMultiplicity q.1.1 x.a.1 x.a.1 = 0} :=
      mckayWormaldLSwitching_classFiber_card_eq_sum i hi
    _ ≤ Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) *
        (n * Nat.choose d 2 *
          (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1)) :=
      mckayWormaldLSwitching_reverseClassFiber_card_le_initialChoices i hzero

/-- The lower bound `ℓ R² - (8ℓ d R + 3ℓ d² R)` on the number of forward `l`-switchings, with
`R = n d - 2ℓ - 4δ`, is positive when `ℓ > 0` and `8 d + 3 d² < R`. -/
theorem mckayWormaldLSwitching_forwardBound_pos_of_residual_large
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.1.1)
    (hres : 8 * d + 3 * d ^ 2 <
      n * d - 2 * i.1.1 - 4 * i.2.1.1) :
    0 <
      (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
        (4 * i.1.1 * d * (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
          (4 * i.1.1 * d * (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            3 * i.1.1 * d ^ 2 * (n * d - 2 * i.1.1 - 4 * i.2.1.1))) : ℕ) := by
  let R : ℕ := n * d - 2 * i.1.1 - 4 * i.2.1.1
  change 8 * d + 3 * d ^ 2 < R at hres
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hres
  have hmul : R * (8 * d + 3 * d ^ 2) < R * R :=
    Nat.mul_lt_mul_of_pos_left hres hR
  have hmul' : i.1.1 * (R * (8 * d + 3 * d ^ 2)) <
      i.1.1 * (R * R) :=
    Nat.mul_lt_mul_of_pos_left hmul hi
  have herror :
      4 * i.1.1 * d * R + (4 * i.1.1 * d * R + 3 * i.1.1 * d ^ 2 * R) <
        i.1.1 * R ^ 2 := by
    calc
      4 * i.1.1 * d * R + (4 * i.1.1 * d * R + 3 * i.1.1 * d ^ 2 * R) =
          i.1.1 * (R * (8 * d + 3 * d ^ 2)) := by ring
      _ < i.1.1 * (R * R) := hmul'
      _ = i.1.1 * R ^ 2 := by ring
  dsimp [R] at herror ⊢
  exact Nat.sub_pos_of_lt herror

/-- Upper bound for the ratio of adjacent loop classes. For a class `i = (ℓ, δ, 0)` with `ℓ > 0`,
`C(i)` nonempty and `8 d + 3 d² < R = n d - 2ℓ - 4δ`,
`|C(ℓ, δ, 0)| / |C(ℓ - 1, δ, 0)| ≤ n C(d, 2) R' / (ℓ R² - (8ℓ d R + 3ℓ d² R))`, where
`R' = n d - 2(ℓ - 1) - 4δ`. -/
theorem mckayWormaldLSwitching_adjacentClass_ratio_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.1.1)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hres : 8 * d + 3 * d ^ 2 <
      n * d - 2 * i.1.1 - 4 * i.2.1.1) :
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) : ℝ) ≤
      ((n * Nat.choose d 2 *
          (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) : ℕ) : ℝ) /
        ((i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
      (4 * i.1.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              3 * i.1.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1))) : ℕ) : ℝ) := by
  have hforward :=
    mckayWormaldLSwitching_forwardBound_pos_of_residual_large i hi hres
  have hinc :=
    mckayWormaldLSwitching_adjacentClass_incidence_le i hi hzero
  have hleft :
      0 <
        Fintype.card (mckayWormaldConfigurationClass i) *
          (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              (4 * i.1.1 * d *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
                3 * i.1.1 * d ^ 2 *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1)))) :=
    Nat.mul_pos hcard hforward
  have hright :
      0 <
        Fintype.card
            (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) *
          (n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1)) :=
    lt_of_lt_of_le hleft hinc
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) := by
    by_contra h
    have hpred0 :
        Fintype.card
            (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) = 0 :=
      Nat.eq_zero_of_not_pos h
    simp [hpred0] at hright
  have hincR :
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              (4 * i.1.1 * d *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
                3 * i.1.1 * d ^ 2 *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1))) : ℕ) : ℝ) ≤
        (Fintype.card
            (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) : ℝ) *
          ((n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) : ℕ) : ℝ) := by
    exact_mod_cast hinc
  have hpredR : (0 : ℝ) <
      (Fintype.card
        (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) : ℝ) := by
    exact_mod_cast hpred
  have hforwardR : (0 : ℝ) <
      ((i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
        (4 * i.1.1 * d *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
          (4 * i.1.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
            3 * i.1.1 * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1))) : ℕ) : ℝ) := by
    exact_mod_cast hforward
  apply (div_le_div_iff₀ hpredR hforwardR).2
  calc
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              (4 * i.1.1 * d *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
                3 * i.1.1 * d ^ 2 *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1))) : ℕ) : ℝ) ≤
        (Fintype.card
            (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) : ℝ) *
          ((n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) : ℕ) : ℝ) := hincR
    _ = ((n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) : ℕ) : ℝ) *
          (Fintype.card
            (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) : ℝ) := by ring

/-- Lower bound for the ratio of adjacent loop classes, under the hypotheses of
`mckayWormaldLSwitching_adjacentClass_ratio_le`: `|C(ℓ, δ, 0)| / |C(ℓ - 1, δ, 0)|` is at least
the lower bound on the number of reverse switchings from
`mckayWormaldLSwitching_reverseValidLabel_card_ge_class_sub_badBound`, divided by `ℓ R²`. -/
theorem mckayWormaldLSwitching_adjacentClass_ratio_ge
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.1.1)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hres : 8 * d + 3 * d ^ 2 <
      n * d - 2 * i.1.1 - 4 * i.2.1.1) :
    ((n * Nat.choose d 2 *
          (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
        (2 * (i.1.1 - 1) * d ^ 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
          6 * (n * Nat.choose d 2) * d +
          3 * (4 * i.2.1.1) * d *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
          2 * (n * Nat.choose d 2) * d ^ 2) : ℕ) : ℝ) /
        ((i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) : ℝ) := by
  have hforward :=
    mckayWormaldLSwitching_forwardBound_pos_of_residual_large i hi hres
  have hinc :=
    mckayWormaldLSwitching_adjacentClass_incidence_ge i hi hzero
  have hincUpper :=
    mckayWormaldLSwitching_adjacentClass_incidence_le i hi hzero
  have hleft :
      0 <
        Fintype.card (mckayWormaldConfigurationClass i) *
          (i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 -
            (4 * i.1.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
              (4 * i.1.1 * d *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1) +
                3 * i.1.1 * d ^ 2 *
                  (n * d - 2 * i.1.1 - 4 * i.2.1.1)))) :=
    Nat.mul_pos hcard hforward
  have hright :
      0 <
        Fintype.card
            (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) *
          (n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1)) :=
    lt_of_lt_of_le hleft hincUpper
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) := by
    by_contra h
    have hpred0 :
        Fintype.card
            (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) = 0 :=
      Nat.eq_zero_of_not_pos h
    simp [hpred0] at hright
  have hforwardInitial :
      0 < i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 := by
    exact lt_of_lt_of_le hforward (Nat.sub_le _ _)
  have hincR :
      (Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) : ℝ) *
          ((n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
          (2 * (i.1.1 - 1) * d ^ 2 *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
            6 * (n * Nat.choose d 2) * d +
            3 * (4 * i.2.1.1) * d *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
            2 * (n * Nat.choose d 2) * d ^ 2) : ℕ) : ℝ) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hinc
  have hpredR :
      (0 : ℝ) <
        (Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) : ℝ) := by
    exact_mod_cast hpred
  have hforwardInitialR :
      (0 : ℝ) <
        ((i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hforwardInitial
  apply (div_le_div_iff₀ hforwardInitialR hpredR).2
  calc
    ((n * Nat.choose d 2 *
          (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
        (2 * (i.1.1 - 1) * d ^ 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
          6 * (n * Nat.choose d 2) * d +
          3 * (4 * i.2.1.1) * d *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
          2 * (n * Nat.choose d 2) * d ^ 2) : ℕ) : ℝ) *
          (Fintype.card
            (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) : ℝ) =
        (Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldClassIndexPred i)) : ℝ) *
          ((n * Nat.choose d 2 *
            (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
          (2 * (i.1.1 - 1) * d ^ 2 *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
            6 * (n * Nat.choose d 2) * d +
            3 * (4 * i.2.1.1) * d *
              (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
            2 * (n * Nat.choose d 2) * d ^ 2) : ℕ) : ℝ) := by ring
    _ ≤ (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((i.1.1 * (n * d - 2 * i.1.1 - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) := hincR

/-- The forward initial choices whose loop cell `A` equals the cell of `b` or of `c` number at
most `2 ℓ d s`, where `ℓ` counts loops and `s` single-link half-edges. -/
theorem mckayWormaldLSwitching_forwardBadChoice_card_loopCellOverlap_le
    {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldLSwitchingForwardInitialChoice p //
        z.1.1.1 = z.2.1.1.1 ∨ z.1.1.1 = z.2.2.1.1} ≤
      2 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
        Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
  calc
    Fintype.card
        {z : mckayWormaldLSwitchingForwardInitialChoice p //
          z.1.1.1 = z.2.1.1.1 ∨ z.1.1.1 = z.2.2.1.1} ≤
        Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.1.1.1 = z.2.1.1.1} +
          Fintype.card
            {z : mckayWormaldLSwitchingForwardInitialChoice p //
              z.1.1.1 = z.2.2.1.1} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) +
        Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      exact Nat.add_le_add
        (mckayWormaldLSwitching_forwardBadChoice_card_aCell_eq_bCell_le p)
        (mckayWormaldLSwitching_forwardBadChoice_card_aCell_eq_cCell_le p)
    _ = 2 * Fintype.card (mckayWormaldLoopEndpoint p) * d *
          Fintype.card (mckayWormaldSingleLinkEndpoint p) := by
      ring

end
end
end Games.FeigeKilian
