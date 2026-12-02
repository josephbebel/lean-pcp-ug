import Grassmann.Pseudorandom.Theorem215.TermOneD1.ThirdRoleAggregate

/-!
# The role contribution to the row-0 static character

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), D1 case of Term₁. The row-0 static character of a rank
layout `((pref, Qt), (shared, left))` (`termOneD1LayoutRowZeroStaticShift`) is its frequency on
the static coordinates `termOneD1StaticIndex`.

The file proves:

* the role blocks contribute nothing to the static character
  (`termOneD1RoleStaticShift_eq_zero`), because the first row of the eq. (26) basis puts every
  role coordinate on a selected `K₁` basis vector;
* the static character is the sum of the prefix/tail frequency
  `termOneD1PrefixTailStaticFrequency` and the role contribution, so two layouts have the same
  static character exactly when the sum of their prefix/tail frequencies equals the sum of their
  role contributions;
* a change of roles can be compensated by a change of `(pref, Qt)` exactly when the sum of the
  role contributions lies in the range of the prefix/tail static map.

Statements with the hypothesis `hb : data.form18Basis = data.migratedForm18Basis` assume that
the form-(18) coordinates are those of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- The row-0 static character of the rank layout with zero prefix and zero static tail and the
given roles: the contribution of the role blocks alone. -/
def termOneD1RoleStaticShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    termOneD1StaticIndex data → V :=
  termOneD1LayoutRowZeroStaticShift data ((0, 0), (shared, left))

open Fourier.NormalForm in
/-- The Term₁ rank-layout frequency with zero prefix and zero static tail is supported on the
selected `K₁` source rows, for all seven role blocks `W,Y,D,Q,N,P,T`. -/
theorem termOneRankLayoutFrequency_zero_zero_support_m1FirstRowK1SourceRow
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Zero V]
    (data : Basis26.NormalForm A)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (j : Fin idx.1)
    (hj : termOneRankLayoutFrequency data 0 0 shared left j ≠ 0) :
    ∃ k, data.m1FirstRowK1SourceRow k = j := by
  let prefLen := termOneD1PrefixLength data
  let tailLen := data.HN.carriers.r13 + data.HN.carriers.deltaTail +
    data.HN.carriers.omega1 + data.HN.carriers.omega2 + data.HN.carriers.v +
    data.HN.carriers.gammaBar
  let roleLen := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
    data.HN.carriers.d0Right + data.HN.carriers.psi7a +
    data.HN.carriers.delta1 + data.HN.carriers.phi5 + data.HN.carriers.phi6
  let j' := Fin.cast (termOnePrefixRankLayout_data data).symm j
  have hjRole : prefLen + tailLen ≤ j'.1 := by
    by_contra h
    have hlt : j'.1 < prefLen + tailLen := by
      dsimp [prefLen, tailLen, roleLen] at h ⊢
      omega
    have hz : termOneRankLayoutFrequency data 0 0 shared left j = 0 := by
      let j0 : Fin (termOneD1PrefixStaticTailLength data) :=
        ⟨j'.1, by
          simpa [termOneD1PrefixStaticTailLength, prefLen, tailLen] using hlt⟩
      have hjEq : j =
          Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
            (Fin.castAdd _ j0) := by
        apply Fin.ext
        rfl
      change termOneD1LayoutFrequency data ((0, 0), shared, left) j = 0
      rw [hjEq, termOneD1LayoutFrequency_prefixStaticTail]
      exact Fin.addCases (fun x => by simp [Fin.append])
        (fun x => by simp [Fin.append]) j0
    exact hj hz
  have hblocks := termOneRankBlocks_le_dataRank data
  have hroleBound : roleLen ≤ idx.1 := by
    dsimp [tailLen, roleLen] at hblocks ⊢
    omega
  have hprefixTail : idx.1 - roleLen = prefLen + tailLen := by
    dsimp [prefLen, tailLen, roleLen, termOneD1PrefixLength]
    omega
  have hroleLt : j'.1 - (prefLen + tailLen) < roleLen := by
    have hjlt := j.isLt
    have hjval : j'.1 = j.1 := rfl
    omega
  let roleIndex : Fin roleLen :=
    ⟨j'.1 - (prefLen + tailLen), hroleLt⟩
  let k := (termOneFirstRowK1TailEquiv
    (sigma1 := data.HN.carriers.sigma1)
    (sigma2 := data.HN.carriers.sigma2)
    (phi5 := data.HN.carriers.phi5)
    (phi6 := data.HN.carriers.phi6)
    (psi7a := data.HN.carriers.psi7a)
    (d0Right := data.HN.carriers.d0Right)
    (delta1 := data.HN.carriers.delta1)).symm roleIndex
  refine ⟨k, Fin.ext ?_⟩
  rw [data.m1FirstRowK1SourceRow_apply]
  have hk : termOneFirstRowK1TailOffset k = roleIndex.1 := by
    exact congrArg Fin.val (termOneFirstRowK1TailEquiv.apply_symm_apply roleIndex)
  rw [hk, hprefixTail]
  change prefLen + tailLen + (j'.1 - (prefLen + tailLen)) = j.1
  rw [Nat.add_sub_of_le hjRole]
  rfl

open Boolean
/-- The role contribution `termOneD1RoleStaticShift` is zero: the first row of the eq. (26) basis
places every Term₁ role coordinate on a selected `K₁` basis vector, which has no static form-(18)
coordinates. -/
theorem termOneD1RoleStaticShift_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    termOneD1RoleStaticShift data shared left = 0 := by
  classical
  funext staticCoord
  unfold termOneD1RoleStaticShift termOneD1LayoutRowZeroStaticShift
  unfold dualFrequencyAction
  apply Finset.sum_eq_zero
  intro j _
  change (data.reprCoeffMapFun 0) (Pi.single j 1)
      (data.blockSplitEquiv.symm (Sum.inl staticCoord)) •
        termOneRankLayoutFrequency data 0 0 shared left j = 0
  by_cases hj : termOneRankLayoutFrequency data 0 0 shared left j = 0
  · rw [hj]
    simp
  · obtain ⟨k, hk⟩ :=
      termOneRankLayoutFrequency_zero_zero_support_m1FirstRowK1SourceRow
        data shared left j hj
    rw [← hk]
    rw [data.reprCoeffMapFun_zero_single_m1FirstRowK1SourceRow_static]
    simp

open Fourier.NormalForm in
/-- The zero shared role for the Term₁ `(W,Y,D)` block. -/
def termOneD1ZeroShared
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Zero V]
    (data : Basis26.NormalForm A) :
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right :=
  { W := 0, Y := 0, D := 0 }

open Fourier.NormalForm in
/-- The zero private-left role for the Term₁ `(Q,N,P,T)` block. -/
def termOneD1ZeroLeft
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Zero V]
    (data : Basis26.NormalForm A) :
    Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 :=
  { Q := 0, N := 0, P := 0, T := 0 }

open Boolean
/-- The `K₁` source tuple of the zero Term₁ role records is zero. -/
theorem termOneK1SourceOfRoles_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (freq : Eq29.ClearedFrequency.TermOneFreq V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4) :
    termOneK1SourceOfRoles data (termOneD1ZeroShared data)
        (termOneD1ZeroLeft data) freq = 0 := by
  funext k
  rcases k with (((j | j) | j) | j) | ((j | j) | j) <;> rfl

open Boolean
/-- The static coefficient map vanishes at every selected `K₁` source row. -/
theorem tupleLinearMapAction_termOneD1StaticCoeffMap_m1FirstRowK1SourceRow_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (static : HVertex (termOneD1StaticIndex data) V)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1) :
    tupleLinearMapAction (termOneD1StaticCoeffMap data 0) static
        (data.m1FirstRowK1SourceRow k) = 0 := by
  classical
  have hmap : termOneD1StaticCoeffMap data 0
      (Pi.single (data.m1FirstRowK1SourceRow k) 1) = 0 := by
    funext staticCoord
    unfold termOneD1StaticCoeffMap
    rw [LinearMap.comp_apply, LinearMap.funLeft_apply]
    exact data.reprCoeffMapFun_zero_single_m1FirstRowK1SourceRow_static k
      staticCoord
  unfold tupleLinearMapAction frequencyCombination
  rw [hmap]
  exact map_zero (Fintype.linearCombination F2 static)

open Boolean
/-- The source layout induced by a static form-(18) assignment has zero `(W,Y,D,Q,N,P,T)` role
component; only its prefix and static-tail blocks can be nonzero. -/
theorem termOneD1StaticSourceLayout_role_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (static : HVertex (termOneD1StaticIndex data) V) :
    (termOneD1StaticSourceLayout data static).2.1 =
        termOneD1ZeroShared data ∧
      (termOneD1StaticSourceLayout data static).2.2 =
        termOneD1ZeroLeft data := by
  classical
  let shift := termOneD1StaticSourceLayout data static
  let freq0 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4 := { Z := 0, B := 0 }
  let shared0 := termOneD1ZeroShared (V := V) data
  let left0 := termOneD1ZeroLeft (V := V) data
  have hselected :
      dualFrequencyAction data.m1K1SourceMap
          (termOneD1LayoutFrequency data shift) = 0 := by
    rw [termOneD1LayoutFrequency_staticSourceLayout]
    funext k
    rw [data.m1K1SourceMap_eq_funLeft_m1FirstRowK1SourceRow,
      dualFrequencyAction_funLeft_apply]
    exact tupleLinearMapAction_termOneD1StaticCoeffMap_m1FirstRowK1SourceRow_eq_zero
      data static k
  have hread := termOne_m1K1Source_rankLayout_eq data shift.1.1 shift.1.2
    shift.2.1 shift.2.2 freq0
  have hroleSource : termOneK1SourceOfRoles data shift.2.1 shift.2.2 freq0 = 0 := by
    rw [← hread]
    exact hselected
  have hzeroSource : termOneK1SourceOfRoles data shared0 left0 freq0 = 0 := by
    exact termOneK1SourceOfRoles_zero data freq0
  exact termOneK1SourceOfRoles_injective_roles data shift.2.1 shared0 shift.2.2
    left0 freq0 freq0 (hroleSource.trans hzeroSource.symm)

open Boolean
/-- The static frequency of a prefix/static-tail tuple `(pref, Qt)`: the dual action of the
full-row-rank map `termOneD1StaticPrefixTailFullRowRankMap` on `Fin.append pref Qt`. -/
noncomputable def termOneD1PrefixTailStaticFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (pref : Fin (termOneD1PrefixLength data) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V) :
    termOneD1StaticIndex data → V :=
  dualFrequencyAction
    ((termOneD1StaticPrefixTailFullRowRankMap data hb :
      FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
        (termOneD1StaticIndex data)) :
      (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
        (termOneD1StaticIndex data → F2))
    (Fin.append pref Qt)

open Boolean
/-- The row-0 static character of a Term₁ rank layout `((pref, Qt), (shared, left))` is the sum of
the prefix/tail frequency `termOneD1PrefixTailStaticFrequency pref Qt` and the role contribution
`termOneD1RoleStaticShift shared left`. -/
theorem termOneD1LayoutRowZeroStaticShift_eq_prefixTail_add_role
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (pref : Fin (termOneD1PrefixLength data) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    termOneD1LayoutRowZeroStaticShift data
        ((pref, Qt), (shared, left)) =
      fun staticCoord =>
        termOneD1PrefixTailStaticFrequency data hb pref Qt staticCoord +
          termOneD1RoleStaticShift data shared left staticCoord := by
  classical
  rw [termOneD1LayoutRowZeroStaticShift_eq_dualFrequencyAction_staticCoeffMap,
    termOneD1LayoutFrequency_eq_prefixStaticTailSourceMap_add,
    ← dualFrequencyAction_termOneD1PrefixStaticTailSourceMap_append,
    dualFrequencyAction_add]
  unfold termOneD1PrefixTailStaticFrequency termOneD1RoleStaticShift
  rw [termOneD1LayoutRowZeroStaticShift_eq_dualFrequencyAction_staticCoeffMap]
  rw [dualFrequencyAction_comp]
  rfl

open Boolean
/-- Two Term₁ rank layouts have the same row-0 static character if and only if the sum of their
prefix/tail frequencies equals the sum of their role contributions (over `F2`, sums are
differences). -/
theorem termOneD1LayoutRowZeroStaticShift_eq_iff_prefixTailDiff_eq_roleDiff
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
    termOneD1LayoutRowZeroStaticShift data ((pref1, Qt1), (shared1, left1)) =
        termOneD1LayoutRowZeroStaticShift data ((pref2, Qt2), (shared2, left2)) ↔
      (fun staticCoord =>
        termOneD1PrefixTailStaticFrequency data hb pref1 Qt1 staticCoord +
          termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord) =
      fun staticCoord =>
        termOneD1RoleStaticShift data shared1 left1 staticCoord +
          termOneD1RoleStaticShift data shared2 left2 staticCoord := by
  rw [termOneD1LayoutRowZeroStaticShift_eq_prefixTail_add_role data hb,
    termOneD1LayoutRowZeroStaticShift_eq_prefixTail_add_role data hb]
  constructor
  · intro h
    funext staticCoord
    have hs := congrFun h staticCoord
    calc
      termOneD1PrefixTailStaticFrequency data hb pref1 Qt1 staticCoord +
          termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord =
        (termOneD1PrefixTailStaticFrequency data hb pref1 Qt1 staticCoord +
            termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord) +
          (termOneD1RoleStaticShift data shared1 left1 staticCoord +
            termOneD1RoleStaticShift data shared1 left1 staticCoord) := by
              rw [add_self_eq_zero_of_f2, add_zero]
      _ = (termOneD1PrefixTailStaticFrequency data hb pref1 Qt1 staticCoord +
            termOneD1RoleStaticShift data shared1 left1 staticCoord) +
          (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
            termOneD1RoleStaticShift data shared1 left1 staticCoord) := by ac_rfl
      _ = (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
            termOneD1RoleStaticShift data shared2 left2 staticCoord) +
          (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
            termOneD1RoleStaticShift data shared1 left1 staticCoord) := by rw [hs]
      _ = termOneD1RoleStaticShift data shared1 left1 staticCoord +
          termOneD1RoleStaticShift data shared2 left2 staticCoord := by
            rw [show
              (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
                  termOneD1RoleStaticShift data shared2 left2 staticCoord) +
                (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
                  termOneD1RoleStaticShift data shared1 left1 staticCoord) =
                (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
                    termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord) +
                  (termOneD1RoleStaticShift data shared1 left1 staticCoord +
                    termOneD1RoleStaticShift data shared2 left2 staticCoord) by ac_rfl,
              add_self_eq_zero_of_f2, zero_add]
  · intro h
    funext staticCoord
    have hs := congrFun h staticCoord
    calc
      termOneD1PrefixTailStaticFrequency data hb pref1 Qt1 staticCoord +
          termOneD1RoleStaticShift data shared1 left1 staticCoord =
        (termOneD1PrefixTailStaticFrequency data hb pref1 Qt1 staticCoord +
            termOneD1RoleStaticShift data shared1 left1 staticCoord) +
          (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
            termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord) := by
              rw [add_self_eq_zero_of_f2, add_zero]
      _ = (termOneD1PrefixTailStaticFrequency data hb pref1 Qt1 staticCoord +
            termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord) +
          (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
            termOneD1RoleStaticShift data shared1 left1 staticCoord) := by ac_rfl
      _ = (termOneD1RoleStaticShift data shared1 left1 staticCoord +
            termOneD1RoleStaticShift data shared2 left2 staticCoord) +
          (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
            termOneD1RoleStaticShift data shared1 left1 staticCoord) := by rw [hs]
      _ = termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
          termOneD1RoleStaticShift data shared2 left2 staticCoord := by
            rw [show
              (termOneD1RoleStaticShift data shared1 left1 staticCoord +
                  termOneD1RoleStaticShift data shared2 left2 staticCoord) +
                (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
                  termOneD1RoleStaticShift data shared1 left1 staticCoord) =
                (termOneD1RoleStaticShift data shared1 left1 staticCoord +
                    termOneD1RoleStaticShift data shared1 left1 staticCoord) +
                  (termOneD1PrefixTailStaticFrequency data hb pref2 Qt2 staticCoord +
                    termOneD1RoleStaticShift data shared2 left2 staticCoord) by ac_rfl,
              add_self_eq_zero_of_f2, zero_add]

open Boolean
/-- Given a layout `((pref₁, Qt₁), (shared₁, left₁))` and new roles `(shared₂, left₂)`, some
`(pref₂, Qt₂)` gives the new layout the same row-0 static character if and only if the sum of
the two role contributions is the dual action of the prefix/tail static map on some tuple
`delta`. The reverse direction builds `(pref₂, Qt₂)` from `delta` with `Fin.appendEquiv`. -/
theorem termOneD1_exists_prefixTail_staticShift_eq_iff_roleDiff_in_range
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
    (∃ pref2 Qt2,
      termOneD1LayoutRowZeroStaticShift data ((pref1, Qt1), (shared1, left1)) =
        termOneD1LayoutRowZeroStaticShift data ((pref2, Qt2), (shared2, left2))) ↔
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
  classical
  let e := Fin.appendEquiv (α := V)
    (termOneD1PrefixLength data)
    (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar)
  constructor
  · rintro ⟨pref2, Qt2, hcollision⟩
    refine ⟨fun j => Fin.append pref1 Qt1 j + Fin.append pref2 Qt2 j, ?_⟩
    rw [dualFrequencyAction_add]
    exact
      (termOneD1LayoutRowZeroStaticShift_eq_iff_prefixTailDiff_eq_roleDiff
        data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2).mp
        hcollision
  · rintro ⟨delta, hdelta⟩
    let pair2 := e.symm (fun j => Fin.append pref1 Qt1 j + delta j)
    refine ⟨pair2.1, pair2.2, ?_⟩
    apply
      (termOneD1LayoutRowZeroStaticShift_eq_iff_prefixTailDiff_eq_roleDiff
        data hb pref1 pair2.1 Qt1 pair2.2 shared1 shared2 left1 left2).mpr
    have hpair2 : Fin.append pair2.1 pair2.2 =
        fun j => Fin.append pref1 Qt1 j + delta j := by
      exact e.apply_symm_apply _
    have hfreq2 :
        termOneD1PrefixTailStaticFrequency data hb pair2.1 pair2.2 =
          fun staticCoord =>
            termOneD1PrefixTailStaticFrequency data hb pref1 Qt1
                staticCoord +
              dualFrequencyAction
                ((termOneD1StaticPrefixTailFullRowRankMap data hb :
                  FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
                    (termOneD1StaticIndex data)) :
                  (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
                    (termOneD1StaticIndex data → F2)) delta staticCoord := by
      unfold termOneD1PrefixTailStaticFrequency
      rw [hpair2, dualFrequencyAction_add]
    funext staticCoord
    rw [congrFun hfreq2 staticCoord]
    calc
      termOneD1PrefixTailStaticFrequency data hb pref1 Qt1 staticCoord +
          (termOneD1PrefixTailStaticFrequency data hb pref1 Qt1 staticCoord +
            dualFrequencyAction
              ((termOneD1StaticPrefixTailFullRowRankMap data hb :
                FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
                  (termOneD1StaticIndex data)) :
                (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
                  (termOneD1StaticIndex data → F2)) delta staticCoord) =
        dualFrequencyAction
            ((termOneD1StaticPrefixTailFullRowRankMap data hb :
              FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
                (termOneD1StaticIndex data)) :
              (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
                (termOneD1StaticIndex data → F2)) delta staticCoord := by
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
      _ = termOneD1RoleStaticShift data shared1 left1 staticCoord +
          termOneD1RoleStaticShift data shared2 left2 staticCoord :=
        congrFun hdelta staticCoord


end Grassmann.Pseudorandom
