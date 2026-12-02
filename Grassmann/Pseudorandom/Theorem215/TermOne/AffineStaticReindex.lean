import Grassmann.Pseudorandom.Theorem215.TermOneD1.RoleStaticShift

/-!
# Affine static reindexing for Term₁

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), which pairs `λ₁`
on `M₁` (Lean row `0`, "row zero") with `λ₃` on `M₃`. A Term₁ layout frequency has blocks
`(prefix, Qt, shared, left)`: the `s`- and `t`-blocks of the rank layout of Lemma 3.20 (`Qt`
being the static coordinates private to `M₁`) and the role `(shared,left)` of frequency blocks
`(W, Y, D)`, `(Q, N, P, T)` of (29). *Static* refers to the coordinates of basis (26) held fixed
in §7 while the live `K_s` variables are Fourier-expanded. The row-zero static
character of a Term₁ layout frequency depends on the prefix/static-tail frequency `(prefix,Qt)`
and on the `(shared,left)` role. The file proves that translating `(prefix,Qt)` reindexes the
fiber of one role onto the fiber of another whenever the role difference lies in the range of
the prefix/tail static map, that at a fixed role the character determines `(prefix,Qt)`, and the
resulting M₁ diagonal collapse of the first-pair fiber.

Results marked "under `hb`" assume `hb : data.form18Basis = data.migratedForm18Basis`: the
form-(18) basis of the normal form `data` is basis (26) of the paper, indexed by the form-(18)
names. `Basis26.exists_normalForm` provides a normal form with this property.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- Under `hb`, for a starting tuple `(pref1, Qt1)` there is a unique `(pref2, Qt2)` whose
row-zero static shift at role `(shared2, left2)` equals that of `(pref1, Qt1)` at role
`(shared1, left1)` if and only if the difference of the two role static shifts lies in the range
of the dual action of `termOneD1StaticPrefixTailFullRowRankMap`. -/
theorem termOneD1_existsUnique_prefixTail_staticShift_eq_iff_roleDiff_in_range
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (pref1 : Fin (termOneD1PrefixLength data) → V)
    (Qt1 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    (∃! pair2 :
        (Fin (termOneD1PrefixLength data) → V) ×
          (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) → V),
      termOneD1LayoutRowZeroStaticShift data ((pref1, Qt1), (shared1, left1)) =
        termOneD1LayoutRowZeroStaticShift data
          ((pair2.1, pair2.2), (shared2, left2))) ↔
      ∃ delta : Fin (termOneD1PrefixStaticTailLength data) → V,
        dualFrequencyAction
            ((termOneD1StaticPrefixTailFullRowRankMap data hb :
              FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
                (termOneD1StaticIndex data)) :
              (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
                (termOneD1StaticIndex data → F2)) delta =
          fun staticCoord =>
            termOneD1RoleStaticShift data shared1 left1 staticCoord +
              termOneD1RoleStaticShift data shared2 left2 staticCoord := by
  constructor
  · rintro ⟨pair2, hpair2, -⟩
    apply
      (termOneD1_exists_prefixTail_staticShift_eq_iff_roleDiff_in_range
        data hb pref1 Qt1 shared1 shared2 left1 left2).mp
    exact ⟨pair2.1, pair2.2, hpair2⟩
  · intro hrange
    obtain ⟨pref2, Qt2, hcollision⟩ :=
      (termOneD1_exists_prefixTail_staticShift_eq_iff_roleDiff_in_range
        data hb pref1 Qt1 shared1 shared2 left1 left2).mpr hrange
    refine ⟨(pref2, Qt2), hcollision, ?_⟩
    intro pair2 hpair2
    have hdiff :=
      (termOneD1LayoutRowZeroStaticShift_eq_iff_prefixTailDiff_eq_roleDiff
        data hb pref2 pair2.1 Qt2 pair2.2 shared2 shared2 left2 left2).mp
        (hcollision.symm.trans hpair2)
    have hfreq :
        termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 =
          termOneD1PrefixTailStaticFrequency data hb pair2.1 pair2.2 := by
      funext staticCoord
      apply (add_eq_zero_iff_eq_of_f2 _ _).mp
      have hz := congrFun hdiff staticCoord
      simpa [add_self_eq_zero_of_f2] using hz
    have happend : Fin.append pref2 Qt2 = Fin.append pair2.1 pair2.2 :=
      dualFrequencyAction_fullRowRank_injective
        (V := V) (termOneD1StaticPrefixTailFullRowRankMap data hb)
        (by simpa [termOneD1PrefixTailStaticFrequency] using hfreq)
    apply (Fin.appendEquiv _ _).injective
    change Fin.append pair2.1 pair2.2 = Fin.append pref2 Qt2
    exact happend.symm

open Boolean
/-- Translation of `(prefix,Qt)` tuples by a prefix/static-tail frequency `delta`, through the
append equivalence. In characteristic two it is an involution, hence an equivalence. -/
noncomputable def termOneD1PrefixTailTranslation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (delta : Fin (termOneD1PrefixStaticTailLength data) → V) :
    ((Fin (termOneD1PrefixLength data) → V) ×
        (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V)) ≃
      ((Fin (termOneD1PrefixLength data) → V) ×
        (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V)) :=
  let e := Fin.appendEquiv (α := V)
    (termOneD1PrefixLength data)
    (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar)
  { toFun := fun pair => e.symm (fun j => e pair j + delta j)
    invFun := fun pair => e.symm (fun j => e pair j + delta j)
    left_inv := by
      intro pair
      apply e.injective
      simp only [e.apply_symm_apply]
      funext j
      rw [add_assoc, add_self_eq_zero_of_f2, add_zero]
    right_inv := by
      intro pair
      apply e.injective
      simp only [e.apply_symm_apply]
      funext j
      rw [add_assoc, add_self_eq_zero_of_f2, add_zero] }

open Boolean
/-- If `delta` witnesses that the role-character difference lies in the range of the
prefix/tail static map, then translation by `delta` carries the row-zero static shift at
`(shared1,left1)` to the row-zero static shift at `(shared2,left2)`. -/
theorem termOneD1LayoutRowZeroStaticShift_prefixTailTranslation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (delta : Fin (termOneD1PrefixStaticTailLength data) → V)
    (hdelta :
      dualFrequencyAction
          ((termOneD1StaticPrefixTailFullRowRankMap data hb :
            FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
              (termOneD1StaticIndex data)) :
            (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
              (termOneD1StaticIndex data → F2)) delta =
        fun staticCoord =>
          termOneD1RoleStaticShift data shared1 left1 staticCoord +
            termOneD1RoleStaticShift data shared2 left2 staticCoord)
    (pair :
      (Fin (termOneD1PrefixLength data) → V) ×
        (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V)) :
    termOneD1LayoutRowZeroStaticShift data
        ((pair.1, pair.2), (shared1, left1)) =
      termOneD1LayoutRowZeroStaticShift data
        (((termOneD1PrefixTailTranslation data delta pair).1,
            (termOneD1PrefixTailTranslation data delta pair).2),
          (shared2, left2)) := by
  apply
    (termOneD1LayoutRowZeroStaticShift_eq_iff_prefixTailDiff_eq_roleDiff
      data hb pair.1
        (termOneD1PrefixTailTranslation data delta pair).1 pair.2
        (termOneD1PrefixTailTranslation data delta pair).2 shared1 shared2
        left1 left2).mpr
  have happend :
      Fin.append
          (termOneD1PrefixTailTranslation data delta pair).1
          (termOneD1PrefixTailTranslation data delta pair).2 =
        fun j => Fin.append pair.1 pair.2 j + delta j := by
    let e := Fin.appendEquiv (α := V)
      (termOneD1PrefixLength data)
      (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar)
    change e (termOneD1PrefixTailTranslation data delta pair) =
      fun j => e pair j + delta j
    rw [show termOneD1PrefixTailTranslation data delta pair =
      e.symm (fun j => e pair j + delta j) by rfl]
    exact e.apply_symm_apply _
  unfold termOneD1PrefixTailStaticFrequency
  rw [happend, dualFrequencyAction_add, hdelta]
  funext staticCoord
  rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]

open Boolean
/-- Sum form of the affine reindexing: under the range condition on `delta`, the sum over
`(prefix,Qt)` of `f` at the row-zero static shift for role `(shared1,left1)` equals the same sum
for role `(shared2,left2)`. -/
theorem sum_termOneD1LayoutRowZeroStaticShift_prefixTail_reindex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (delta : Fin (termOneD1PrefixStaticTailLength data) → V)
    (hdelta :
      dualFrequencyAction
          ((termOneD1StaticPrefixTailFullRowRankMap data hb :
            FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
              (termOneD1StaticIndex data)) :
            (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
              (termOneD1StaticIndex data → F2)) delta =
        fun staticCoord =>
          termOneD1RoleStaticShift data shared1 left1 staticCoord +
            termOneD1RoleStaticShift data shared2 left2 staticCoord)
    (f : (termOneD1StaticIndex data → V) → ℝ) :
    (∑ pair :
        (Fin (termOneD1PrefixLength data) → V) ×
          (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) → V),
      f (termOneD1LayoutRowZeroStaticShift data
        ((pair.1, pair.2), (shared1, left1)))) =
      ∑ pair :
        (Fin (termOneD1PrefixLength data) → V) ×
          (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) → V),
        f (termOneD1LayoutRowZeroStaticShift data
          ((pair.1, pair.2), (shared2, left2))) := by
  let e := termOneD1PrefixTailTranslation data delta
  calc
    _ = ∑ pair, f (termOneD1LayoutRowZeroStaticShift data
        (((e pair).1, (e pair).2), (shared2, left2))) := by
          apply Finset.sum_congr rfl
          intro pair _
          rw [termOneD1LayoutRowZeroStaticShift_prefixTailTranslation
            data hb shared1 shared2 left1 left2 delta hdelta pair]
    _ = _ := Equiv.sum_comp e (fun pair =>
      f (termOneD1LayoutRowZeroStaticShift data
        ((pair.1, pair.2), (shared2, left2))))

open Boolean
/-- At a fixed `(shared,left)`, distinct prefix/static-tail frequencies give distinct row-zero
static shifts. This is the orthogonality input of Lemma 7.2; the whole `(prefix,Qt)` block is
read through the full-row-rank static map `termOneD1StaticPrefixTailFullRowRankMap`. -/
theorem termOneD1LayoutRowZeroStaticShift_prefixTail_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    Function.Injective
      (fun x :
          (Fin (termOneD1PrefixLength data) → V) ×
            (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) → V) =>
        termOneD1LayoutRowZeroStaticShift data
          ((x.1, x.2), (shared, left))) := by
  classical
  intro x y hxy
  change
    termOneD1LayoutRowZeroStaticShift data ((x.1, x.2), (shared, left)) =
      termOneD1LayoutRowZeroStaticShift data ((y.1, y.2), (shared, left)) at hxy
  rw [termOneD1LayoutRowZeroStaticShift_eq_dualFrequencyAction_staticCoeffMap,
    termOneD1LayoutRowZeroStaticShift_eq_dualFrequencyAction_staticCoeffMap] at hxy
  have hx := congrArg
    (dualFrequencyAction (termOneD1StaticCoeffMap data 0))
    (termOneD1LayoutFrequency_eq_prefixStaticTailSourceMap_add
      data x.1 x.2 shared left)
  have hy := congrArg
    (dualFrequencyAction (termOneD1StaticCoeffMap data 0))
    (termOneD1LayoutFrequency_eq_prefixStaticTailSourceMap_add
      data y.1 y.2 shared left)
  rw [← dualFrequencyAction_termOneD1PrefixStaticTailSourceMap_append,
    dualFrequencyAction_add] at hx hy
  have hsource :
      dualFrequencyAction (termOneD1StaticCoeffMap data 0)
          (dualFrequencyAction (termOneD1PrefixStaticTailSourceMap data)
            (Fin.append x.1 x.2)) =
        dualFrequencyAction (termOneD1StaticCoeffMap data 0)
          (dualFrequencyAction (termOneD1PrefixStaticTailSourceMap data)
            (Fin.append y.1 y.2)) := by
    funext staticCoord
    apply add_right_cancel
    exact congrFun (hx.symm.trans (hxy.trans hy)) staticCoord
  have hfull :
      dualFrequencyAction
          ((termOneD1StaticPrefixTailFullRowRankMap data hb :
            FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
              (termOneD1StaticIndex data)) :
            (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
              (termOneD1StaticIndex data → F2))
          (Fin.append x.1 x.2) =
        dualFrequencyAction
          ((termOneD1StaticPrefixTailFullRowRankMap data hb :
            FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
              (termOneD1StaticIndex data)) :
            (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
              (termOneD1StaticIndex data → F2))
          (Fin.append y.1 y.2) := by
    simpa [termOneD1StaticPrefixTailFullRowRankMap,
      dualFrequencyAction_comp] using hsource
  have happend : Fin.append x.1 x.2 = Fin.append y.1 y.2 :=
    dualFrequencyAction_fullRowRank_injective
      (V := V) (termOneD1StaticPrefixTailFullRowRankMap data hb) hfull
  exact (Fin.appendEquiv _ _).injective happend

open Boolean
/-- Under `hb`, two row-zero static shifts, with arbitrary roles `(shared1,left1)` and
`(shared2,left2)`, are equal if and only if their `(prefix,Qt)` frequencies are equal. The roles do
not enter because the selected `K₁` rows of the Term₁ role blocks have zero static coordinates. -/
theorem termOneD1LayoutRowZeroStaticShift_eq_iff_prefixTail_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (pref1 pref2 : Fin (termOneD1PrefixLength data) → V)
    (Qt1 Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    termOneD1LayoutRowZeroStaticShift data
        ((pref1, Qt1), (shared1, left1)) =
      termOneD1LayoutRowZeroStaticShift data
        ((pref2, Qt2), (shared2, left2)) ↔
      (pref1, Qt1) = (pref2, Qt2) := by
  have hshift1 :
      termOneD1LayoutRowZeroStaticShift data
          ((pref1, Qt1), (shared1, left1)) =
        termOneD1PrefixTailStaticFrequency data hb pref1 Qt1 := by
    rw [termOneD1LayoutRowZeroStaticShift_eq_prefixTail_add_role
      data hb]
    rw [termOneD1RoleStaticShift_eq_zero]
    simp
  have hshift2 :
      termOneD1LayoutRowZeroStaticShift data
          ((pref2, Qt2), (shared2, left2)) =
        termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 := by
    rw [termOneD1LayoutRowZeroStaticShift_eq_prefixTail_add_role
      data hb]
    rw [termOneD1RoleStaticShift_eq_zero]
    simp
  constructor
  · intro h
    rw [hshift1, hshift2] at h
    have happend : Fin.append pref1 Qt1 = Fin.append pref2 Qt2 :=
      dualFrequencyAction_fullRowRank_injective
        (V := V) (termOneD1StaticPrefixTailFullRowRankMap data hb)
        (by simpa [termOneD1PrefixTailStaticFrequency] using h)
    exact (Fin.appendEquiv _ _).injective happend
  · intro hp
    have hpref : pref1 = pref2 := congrArg Prod.fst hp
    have hQt : Qt1 = Qt2 := congrArg Prod.snd hp
    rw [hshift1, hshift2, hpref, hQt]

open Boolean
/-- The first-pair row-zero static shift vanishes if and only if the two `(prefix,Qt)`
frequencies of the pair are equal. -/
theorem termOneD1FirstPairRowZeroStaticShift_eq_zero_iff_prefixTailDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (x : termOneD1FirstPairIndex data V) :
    termOneD1FirstPairRowZeroStaticShift data x = (fun _ => 0) ↔
      x.1.1 = x.2.1 := by
  rcases x with
    ⟨⟨⟨pref1, Qt1⟩, ⟨shared1, left1⟩⟩,
      ⟨⟨pref2, Qt2⟩, ⟨shared2, left2⟩⟩⟩
  have hsplit :
      termOneD1FirstPairRowZeroStaticShift data
          (((pref1, Qt1), (shared1, left1)),
            ((pref2, Qt2), (shared2, left2))) =
        fun static =>
          termOneD1LayoutRowZeroStaticShift data
                ((pref1, Qt1), (shared1, left1)) static +
            termOneD1LayoutRowZeroStaticShift data
                ((pref2, Qt2), (shared2, left2)) static := by
    funext static
    unfold termOneD1FirstPairRowZeroStaticShift
      termOneD1LayoutRowZeroStaticShift
    rw [dualFrequencyAction_add]
  rw [hsplit]
  change
    (fun static =>
        termOneD1LayoutRowZeroStaticShift data
              ((pref1, Qt1), (shared1, left1)) static +
          termOneD1LayoutRowZeroStaticShift data
              ((pref2, Qt2), (shared2, left2)) static) =
        (fun _ => 0) ↔
      (pref1, Qt1) = (pref2, Qt2)
  rw [source_add_eq_zero_iff_eq_of_f2]
  exact termOneD1LayoutRowZeroStaticShift_eq_iff_prefixTail_eq
    data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2

open Boolean
/-- Indicator form of `termOneD1FirstPairRowZeroStaticShift_eq_zero_iff_prefixTailDiagonal`. -/
theorem termOneD1FirstPairRowZeroStaticShift_zeroIndicator_eq_prefixTailDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (x : termOneD1FirstPairIndex data V) :
    (if termOneD1FirstPairRowZeroStaticShift data x = fun _ => 0 then (1 : ℝ) else 0) =
      if x.1.1 = x.2.1 then (1 : ℝ) else 0 := by
  classical
  have hiff :=
    termOneD1FirstPairRowZeroStaticShift_eq_zero_iff_prefixTailDiagonal
      data hb x
  by_cases hzero : termOneD1FirstPairRowZeroStaticShift data x = fun _ => 0
  · rw [ite_eq_left hzero, ite_eq_left (hiff.mp hzero)]
  · have hne : x.1.1 ≠ x.2.1 := by
      intro h
      exact hzero (hiff.mpr h)
    rw [ite_eq_right hzero, ite_eq_right hne]

open Boolean
/-- M₁ diagonal collapse of the first-pair fiber: under `hb`, restricting the first-pair sum to
zero row frequency is the same as restricting it to pairs with equal `(prefix,Qt)` and with the
role-diagonal indicator `termOneD1FirstPairRoleDiagonalIndicator`. Static orthogonality fixes
`(prefix,Qt)`, and the live equation fixes the role. -/
theorem MainTheorem.SignedSquare.termOne_D1_firstPairRowZeroFiber_eq_prefixTailRoleDiagonalSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          (if termOneD1FirstPairRowFreq data x = fun _ => 0 then (1 : ℝ) else 0)) =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          ((if x.1.1 = x.2.1 then (1 : ℝ) else 0) *
            termOneD1FirstPairRoleDiagonalIndicator data x) := by
  rw [MainTheorem.StaticDecomposition.termOne_D1_firstPairRowZeroFiber_eq_staticShiftRoleSum
    data hb B F]
  apply Finset.sum_congr rfl
  intro x _
  rw [termOneD1FirstPairRowZeroStaticShift_zeroIndicator_eq_prefixTailDiagonal
    data hb x]

open Boolean
/-- The character of the row-zero static shift of a layout frequency `x` at a static point equals
the character of `x` at the image of that point under `termOneD1StaticCoeffMap data 0`. This is
the duality step used for the outer static orthogonality in Lemma 7.2. -/
theorem hCharacter_termOneD1LayoutRowZeroStaticShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (x : termOneD1LayoutIndex data V)
    (static : HVertex (termOneD1StaticIndex data) V) :
    hCharacter B (termOneD1LayoutRowZeroStaticShift data x) static =
      hCharacter B (termOneD1LayoutFrequency data x)
        (tupleLinearMapAction (termOneD1StaticCoeffMap data 0) static) := by
  classical
  have hshift :
      termOneD1LayoutRowZeroStaticShift data x =
        dualFrequencyAction (termOneD1StaticCoeffMap data 0)
          (termOneD1LayoutFrequency data x) := by
    funext staticCoord
    unfold termOneD1LayoutRowZeroStaticShift termOneD1StaticCoeffMap
    rw [← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply]
  rw [hshift]
  exact (hCharacter_tupleLinearMapAction B (termOneD1StaticCoeffMap data 0)
    (termOneD1LayoutFrequency data x) static).symm


end Grassmann.Pseudorandom
