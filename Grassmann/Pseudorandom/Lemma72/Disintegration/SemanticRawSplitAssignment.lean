import Grassmann.Pseudorandom.Lemma72.RoleSupport.K3ComplementResidualSupport

/-!
# Semantic/raw split assignments

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30), an assignment is
written either in basis-(26) coordinates (*semantic*) or in form-(18) coordinates (*raw*), each
split into a static block (coordinates held fixed) and a live block (the variables that §7
Fourier-expands); `semanticRawSplitAssignmentEquiv` is the coordinate change. The *adapted
prefix* is the leading block of `M₁x` (`M₁ = A 0`) in its row layout `prefix ++ Qt ++ K₁`, where
`Qt` holds the static coordinates private to `M₁` and `K₁` its live variables. This file proves:

* character identities: a semantic live-difference character is a product of raw static and raw
  live characters, and in a two-copy row square the anchor's raw static character cancels;
* the coordinate change splits additively into its static and live images;
* the fixed-shared private/residual support as a signed sum of raw characters;
* the raw and paper forms of the adapted prefix (`rawAdaptedPrefix`, `paperAdaptedPrefix`) agree,
  and translating the live block shifts the prefix by the prefix of the translation;
* the sum of prefix characters on two translated raw static assignments is the number of
  prefixes times the indicator that their translated adapted prefixes agree.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- A semantic live-difference character is the product of the raw static and
raw live characters of its zero-static primal transport. -/
theorem MainTheorem.Eq30.semanticDifferenceCharacter_eq_rawSplit
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (liveFrequency difference : HVertex data.source.simultaneousLiveIndex V) :
    let rawFrequency :=
      MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
        ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
          liveFrequency)
    let rawDifference :=
      MainTheorem.Eq30.semanticLiveRawSplitAssignment
        data hnormal difference
    hCharacter B liveFrequency difference =
      hCharacter B rawFrequency.1 rawDifference.1 *
        hCharacter B rawFrequency.2 rawDifference.2 := by
  dsimp only
  symm
  calc
    _ =
        hCharacter B
            (MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
              ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
                liveFrequency)).1
            ((MainTheorem.Eq30.semanticLiveRawSplitAssignment
                  data hnormal 0).1 +
              (MainTheorem.Eq30.semanticLiveRawSplitAssignment
                  data hnormal difference).1) *
          hCharacter B
            (MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
              ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
                liveFrequency)).2
            ((MainTheorem.Eq30.semanticLiveRawSplitAssignment
                  data hnormal 0).2 +
              (MainTheorem.Eq30.semanticLiveRawSplitAssignment
                  data hnormal difference).2) := by
      rw [MainTheorem.Eq30.semanticLiveRawSplitAssignment_zero
        data hnormal]
      rw [show
        (0 : HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V).1 = 0 by rfl]
      rw [show
        (0 : HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V).2 = 0 by rfl]
      rw [zero_add]
      rw [zero_add]
    _ = hCharacter B liveFrequency (0 + difference) :=
      MainTheorem.Eq30.semanticLiveRawSplit_pairCharacter
        data hnormal B liveFrequency 0 difference
    _ = hCharacter B liveFrequency difference := by
      rw [zero_add]

/-- In a two-copy row square, the raw static character of the anchor cancels
against the same character of the translated companion; what remains is the raw
static/live character pair of the semantic difference. -/
theorem MainTheorem.Eq30.rawAffinePairCharacter_eq_semanticDifference
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (liveFrequency difference : HVertex data.source.simultaneousLiveIndex V)
    (anchor : HVertex (termOneD1StaticIndex data) V ×
      HVertex (termOneD1LiveIndex data) V) :
    let rawFrequency := MainTheorem.Eq30.splitSemanticToRawFrequency
      data hnormal
        ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
          liveFrequency)
    let rawDifference := MainTheorem.Eq30.semanticLiveRawSplitAssignment
      data hnormal difference
    hCharacter B rawFrequency.1 anchor.1 *
          hCharacter B rawFrequency.1 (anchor + rawDifference).1 *
        hCharacter B rawFrequency.2 rawDifference.2 =
      hCharacter B liveFrequency difference := by
  dsimp only
  have staticCancellation :
      hCharacter B
            (MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
              ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
                liveFrequency)).1
            anchor.1 *
          hCharacter B
            (MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
              ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
                liveFrequency)).1
            (anchor + MainTheorem.Eq30.semanticLiveRawSplitAssignment
              data hnormal difference).1 =
        hCharacter B
          (MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
            ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
              liveFrequency)).1
          (MainTheorem.Eq30.semanticLiveRawSplitAssignment
            data hnormal difference).1 := by
    rw [← hCharacter_add_right]
    apply congrArg
    funext coordinate
    change anchor.1 coordinate +
        (anchor.1 coordinate +
          (MainTheorem.Eq30.semanticLiveRawSplitAssignment
            data hnormal difference).1 coordinate) =
      (MainTheorem.Eq30.semanticLiveRawSplitAssignment
        data hnormal difference).1 coordinate
    rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
  rw [staticCancellation]
  exact (MainTheorem.Eq30.semanticDifferenceCharacter_eq_rawSplit
    data hnormal B liveFrequency difference).symm

/-- The semantic-to-raw assignment change `semanticRawSplitAssignmentEquiv` splits additively
into the image of the static block and the image of the live translation. -/
theorem MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_static_add_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal (static, live) =
      MainTheorem.Eq30.semanticStaticRawSplitAssignment
          data hnormal static +
        MainTheorem.Eq30.semanticLiveRawSplitAssignment
          data hnormal live := by
  unfold MainTheorem.Eq30.semanticStaticRawSplitAssignment
    MainTheorem.Eq30.semanticLiveRawSplitAssignment
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply]
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply]
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply]
  let first :=
    tupleLinearMapAction
      (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
      (Sum.elim static 0)
  let second :=
    tupleLinearMapAction
      (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
      (Sum.elim 0 live)
  have hfull :
      tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
          (Sum.elim static live) =
        first + second := by
    unfold first second
    rw [← tupleLinearMapAction_add]
    apply congrArg
    funext coordinate
    cases coordinate <;> simp
  rw [hfull, MainTheorem.Eq30.rawSplitAssignmentEquiv_add]
  rfl

/-- In the conditioned square, the raw image of the companion assignment is the raw image of the
anchor plus the raw translation of the semantic difference. -/
theorem MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_anchor_add_difference
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (anchor difference : HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal (static, anchor + difference) =
      MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal (static, anchor) +
        MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal (0, difference) := by
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply]
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply]
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply]
  dsimp only [Prod.fst, Prod.snd]
  let first :=
    tupleLinearMapAction
      (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
      (Sum.elim static anchor)
  let second :=
    tupleLinearMapAction
      (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
      (Sum.elim 0 difference)
  have hsplit :
      MainTheorem.Eq30.rawSplitAssignmentEquiv data (first + second) =
        MainTheorem.Eq30.rawSplitAssignmentEquiv data first +
          MainTheorem.Eq30.rawSplitAssignmentEquiv data second := by
    rw [MainTheorem.Eq30.rawSplitAssignmentEquiv_add]
    rfl
  rw [← hsplit]
  unfold first second
  rw [← tupleLinearMapAction_add]
  apply congrArg (MainTheorem.Eq30.rawSplitAssignmentEquiv data)
  apply congrArg
    (tupleLinearMapAction
      (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap)
  funext coordinate
  cases coordinate with
  | inl coordinate =>
      change static coordinate = static coordinate + 0
      rw [add_zero]
  | inr coordinate =>
      rfl

/-- The fixed-shared private/residual support is the signed sum of the raw
static/live character factors of the two semantic differences.
It is used before the common-prefix Fubini reindexing in Lemma 7.2. -/
theorem MainTheorem.Eq30.termOnePrivateResidualSupport_eq_rawSplitCharacters
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (firstDifference thirdDifference :
      HVertex data.source.simultaneousLiveIndex V) :
    let first :=
      tupleLinearMapAction (Basis26.FirstRow.k1Map data) firstDifference
    let third :=
      tupleLinearMapAction
        (Basis26.ThirdRow.k3Map data) thirdDifference
    let firstRawDifference :=
      MainTheorem.Eq30.semanticLiveRawSplitAssignment
        data hnormal firstDifference
    let thirdRawDifference :=
      MainTheorem.Eq30.semanticLiveRawSplitAssignment
        data hnormal thirdDifference
    hCharacter B
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).W
          (fun i => first (eq29ClearedK1_Y1 i) +
            third (eq29ClearedK3_A1 i)) *
        hCharacter B
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).Y
          (fun i => first (eq29ClearedK1_Y2 i) +
            third (eq29ClearedK3_A2 i)) *
        hCharacter B
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).D
          (fun i => first (eq29ClearedK1_P0pp i) +
            third (eq29ClearedK3_PQ0pp i)) *
        termOnePrivateResidualOrthogonalityProduct first third =
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6,
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          let firstRawFrequency :=
            MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
              ((0 : HVertex
                (data.source.simultaneousStaticIndex A) V),
                dualFrequencyAction (Basis26.FirstRow.k1Map data)
                  (Eq29.PaperFrequency.termOneK1SourceOfRoles
                    ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                    ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
                    ({ Z := 0, B := 0, S := 0, X := 0 } :
                      Eq29.PaperFrequency.TermOneResidual V
                        data.source.sharedA2.n3 data.source.sharedA2.n4
                        data.source.a7Rank data.source.delta1Count)))
          let thirdRawFrequency :=
            MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
              ((0 : HVertex
                (data.source.simultaneousStaticIndex A) V),
                dualFrequencyAction
                  (Basis26.ThirdRow.k3Map data)
                  (Eq29.PaperFrequency.termOneK3SourceOfRoles
                    ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                    ({ Q := 0, N := 0, P := 0, T := 0 } :
                      Eq29.ClearedFrequency.TermOneLeft V
                        data.source.a7Rank data.source.delta1Count
                        data.source.sharedA2.n5 data.source.sharedA2.n6)
                    ((MainTheorem.Eq30.residualCountEquiv data V).symm
                      residual)))
          (hCharacter B firstRawFrequency.1 firstRawDifference.1 *
              hCharacter B firstRawFrequency.2 firstRawDifference.2) *
            (hCharacter B thirdRawFrequency.1 thirdRawDifference.1 *
              hCharacter B thirdRawFrequency.2 thirdRawDifference.2) := by
  dsimp only
  calc
    _ = ∑ left : Eq29.ClearedFrequency.TermOneLeft V
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6,
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            hCharacter B
                (Eq29.PaperFrequency.termOneK1SourceOfRoles
                  ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                  ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
                  ({ Z := 0, B := 0, S := 0, X := 0 } :
                    Eq29.PaperFrequency.TermOneResidual V
                      data.source.sharedA2.n3 data.source.sharedA2.n4
                      data.source.a7Rank data.source.delta1Count))
                (tupleLinearMapAction
                  (Basis26.FirstRow.k1Map data) firstDifference) *
              hCharacter B
                (Eq29.PaperFrequency.termOneK3SourceOfRoles
                  ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                  ({ Q := 0, N := 0, P := 0, T := 0 } :
                    Eq29.ClearedFrequency.TermOneLeft V
                      data.source.a7Rank data.source.delta1Count
                      data.source.sharedA2.n5 data.source.sharedA2.n6)
                  ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))
                (tupleLinearMapAction
                  (Basis26.ThirdRow.k3Map data) thirdDifference) := by
        have h :=
          MainTheorem.Eq30.sum_countedTermOnePrivateResidualPairCharacter_mul
            data B hB shared
              (tupleLinearMapAction
                (Basis26.FirstRow.k1Map data) firstDifference)
              (tupleLinearMapAction
                (Basis26.ThirdRow.k3Map data) thirdDifference)
              1
        simp only [one_mul] at h
        exact h.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro left _
      apply Finset.sum_congr rfl
      intro residual _
      rw [hCharacter_tupleLinearMapAction]
      rw [hCharacter_tupleLinearMapAction]
      rw [MainTheorem.Eq30.semanticDifferenceCharacter_eq_rawSplit
        data hnormal B]
      rw [MainTheorem.Eq30.semanticDifferenceCharacter_eq_rawSplit
        data hnormal B]

/-- The adapted prefix of a semantic basis-(26) assignment, read from its raw form-(18) static
coordinates. -/
noncomputable def MainTheorem.Eq30.rawAdaptedPrefix
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    HVertex (Fin (termOneD1PrefixLength data)) V :=
  let raw :=
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, live)
  (termOneD1StaticSourceLayout data raw.1).1.1

/-- The adapted prefix read directly from the initial coordinates of the first paper row `M₁`
applied to the semantic assignment. -/
noncomputable def MainTheorem.Eq30.paperAdaptedPrefix
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    HVertex (Fin (termOneD1PrefixLength data)) V :=
  fun j =>
    tupleLinearMapAction (data.paperRows hnormal 0)
      (fun coordinate => Sum.elim static live (data.paperSplit coordinate))
      (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
        (Fin.castAdd _
          (Fin.castAdd
            (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) j)))

/-- Under `hb`, the raw adapted prefix equals the paper adapted prefix
(from `MainTheorem.Eq30.rawPrefixTail_eq_paperPrefixTail`). -/
theorem MainTheorem.Eq30.rawAdaptedPrefix_eq_paperAdaptedPrefix
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.rawAdaptedPrefix data hnormal static live =
      MainTheorem.Eq30.paperAdaptedPrefix data hnormal static live := by
  classical
  unfold MainTheorem.Eq30.rawAdaptedPrefix
  dsimp only
  unfold MainTheorem.Eq30.paperAdaptedPrefix
  funext j
  have h := congrFun
    (MainTheorem.Eq30.rawPrefixTail_eq_paperPrefixTail
      data hnormal hb static live)
    (Fin.castAdd
      (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) j)
  simpa using h

/-- Translating the semantic live block translates the paper adapted
prefix by the adapted prefix of the translation with zero static block. -/
theorem MainTheorem.Eq30.paperAdaptedPrefix_add_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (first second : HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.paperAdaptedPrefix
        data hnormal static (first + second) =
      MainTheorem.Eq30.paperAdaptedPrefix data hnormal static first +
        MainTheorem.Eq30.paperAdaptedPrefix data hnormal 0 second := by
  unfold MainTheorem.Eq30.paperAdaptedPrefix
  funext j
  simp only [Pi.add_apply]
  let firstAssignment : Fin data.paperDimension → V := fun coordinate =>
    Sum.elim static first (data.paperSplit coordinate)
  let secondAssignment : Fin data.paperDimension → V := fun coordinate =>
    Sum.elim
      (0 : HVertex (data.source.simultaneousStaticIndex A) V)
      second (data.paperSplit coordinate)
  have hassignment :
      (fun coordinate =>
        Sum.elim static (first + second) (data.paperSplit coordinate)) =
        firstAssignment + secondAssignment := by
    funext coordinate
    cases hcoordinate : data.paperSplit coordinate with
    | inl value =>
        simp [firstAssignment, secondAssignment, hcoordinate]
    | inr value =>
        simp [firstAssignment, secondAssignment, hcoordinate]
  rw [hassignment]
  exact congrFun
    (tupleLinearMapAction_add
      (data.paperRows hnormal 0 :
        (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2))
      firstAssignment secondAssignment) _

/-- The raw static prefix of the raw image of a semantic live translation (with zero static
block) is its paper adapted prefix. -/
theorem MainTheorem.Eq30.termOneD1StaticPrefixLinear_semanticLiveTranslation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    termOneD1StaticPrefixLinear data hb
        (MainTheorem.Eq30.semanticLiveRawSplitAssignment
          data hnormal live).1 =
      MainTheorem.Eq30.paperAdaptedPrefix data hnormal 0 live := by
  calc
    _ = MainTheorem.Eq30.rawAdaptedPrefix data hnormal 0 live := by
      rw [termOneD1StaticPrefixLinear_eq_kernelEquivPrefix]
      rw [termOneD1StaticPrefixTailKernelEquiv_fst]
      rfl
    _ = _ := MainTheorem.Eq30.rawAdaptedPrefix_eq_paperAdaptedPrefix
      data hnormal hb 0 live

/-- Adding the raw image of a semantic live translation changes the raw static
prefix by the paper adapted prefix of that translation. This is used in the
simultaneous reindexing in Lemma 7.2. -/
theorem MainTheorem.Eq30.termOneD1StaticPrefixLinear_add_semanticLiveTranslation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (rawStatic : HVertex (termOneD1StaticIndex data) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    termOneD1StaticPrefixLinear data hb
        (rawStatic +
          (MainTheorem.Eq30.semanticLiveRawSplitAssignment
            data hnormal live).1) =
      termOneD1StaticPrefixLinear data hb rawStatic +
        MainTheorem.Eq30.paperAdaptedPrefix data hnormal 0 live := by
  rw [map_add]
  rw [MainTheorem.Eq30.termOneD1StaticPrefixLinear_semanticLiveTranslation
    data hnormal hb live]

/-- The sum over prefix frequencies of the characters at two translated raw static
assignments is `|V|^(prefix length)` times the indicator that their translated adapted prefixes
are equal. This is the orthogonality step for the common eq. (29) frequency blocks `(W,Y,D)` in
the simultaneous Lemma 7.2 reindexing. -/
theorem MainTheorem.Eq30.sum_staticPrefixCharacters_semanticLiveTranslations
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (firstStatic thirdStatic : HVertex (termOneD1StaticIndex data) V)
    (firstLive thirdLive : HVertex data.source.simultaneousLiveIndex V) :
    (∑ frequency : HVertex (Fin (termOneD1PrefixLength data)) V,
        hCharacter B
            (termOneD1StaticPrefixFrequency data hb frequency)
            (firstStatic +
              (MainTheorem.Eq30.semanticLiveRawSplitAssignment
                data hnormal firstLive).1) *
          hCharacter B
            (termOneD1StaticPrefixFrequency data hb frequency)
            (thirdStatic +
              (MainTheorem.Eq30.semanticLiveRawSplitAssignment
                data hnormal thirdLive).1)) =
      (Fintype.card
          (HVertex (Fin (termOneD1PrefixLength data)) V) : ℝ) *
        if termOneD1StaticPrefixLinear data hb firstStatic +
              MainTheorem.Eq30.paperAdaptedPrefix data hnormal 0 firstLive =
            termOneD1StaticPrefixLinear data hb thirdStatic +
              MainTheorem.Eq30.paperAdaptedPrefix data hnormal 0 thirdLive then
          1
        else
          0 := by
  rw [sum_termOneD1StaticPrefixFrequency_characters_eq_sharedPrefix data hb B hB]
  rw [MainTheorem.Eq30.termOneD1StaticPrefixLinear_add_semanticLiveTranslation
    data hnormal hb firstStatic firstLive]
  rw [MainTheorem.Eq30.termOneD1StaticPrefixLinear_add_semanticLiveTranslation
    data hnormal hb thirdStatic thirdLive]


end Grassmann.Pseudorandom
