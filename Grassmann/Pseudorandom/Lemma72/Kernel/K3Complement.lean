import Grassmann.Pseudorandom.Lemma72.RoleSupport.M3ResidualMass

/-!
# Summing over the K₃ complement in Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). `K₃ = (a, (p+q)_{Δ₀ ∪ Δ₁})` are the live variables of
the third factor `λ₃` (matrix `M₃`) in §7; its seven target-image coordinates are the blocks
`a_{Σ₁}, …, a_{Σ₄}, (p+q)_{Δ₀'}, (p+q)_{Δ₀''}, (p+q)_{Δ₁}` read by the equation-(29) roles
`(W, Y, Z, B, S, D, X)`. The `M₃` live frequency of the first term `Term₁` of equation (30)
(`termOne`) splits uniquely into these seven coordinates and the complementary live coordinates.
Summing the product of the two `M₃` source guards over the complement therefore leaves the
indicator that the two live frequencies are equal and have the prescribed `K₃` target
coordinates (`sum_K3Complement_indicator_pair`, and its four-source form
`sum_K3Complement_four_factored_guards`). The file also proves that the cleaned `M₁`/`M₃` live
pair (with the `σ(·)` shifts removed) determines all eleven equation-(29) roles
(`termOneD1RawRoleLivePair_injective`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The seven K₃ target-image coordinates of a full M₃ live frequency of the first term. -/
noncomputable def termOneD1K3TargetCoordinates
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} (data : Basis26.NormalForm A)
    (frequency : termOneD1LiveIndex data → V) :
    Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1 → V :=
  ((eq29ClearedK3TargetPFrequencySplitEquiv
    data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1).symm frequency).1

/-- The cleaned M₁ live frequency uniquely determines its common and
private-left equation-(29) roles. -/
theorem termOneD1RoleLiveShift_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) :
    Function.Injective (termOneD1RoleLiveShift data (V := V)) := by
  intro first second h
  unfold termOneD1RoleLiveShift at h
  rw [termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map,
    termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map] at h
  have hsource := dualFrequencyAction_eq29ClearedK1Map_injective
    data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1 h
  have hroles := termOneK1SourceOfRoles_injective_roles data
    first.1 second.1 first.2 second.2
    ({ Z := 0, B := 0 } :
      Eq29.ClearedFrequency.TermOneFreq V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4)
    ({ Z := 0, B := 0 } :
      Eq29.ClearedFrequency.TermOneFreq V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4)
    hsource
  exact Prod.ext hroles.1 hroles.2

/-- The cleaned M₁/M₃ live pair uniquely determines all eleven
equation-(29) roles and the complementary M₃ live coordinate. -/
theorem termOneD1RawRoleLivePair_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) :
    Function.Injective
      (fun value :
          ((TermOneD1RoleAssignment data V ×
            Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1) ×
            TermOneD1K3ComplementAssignment data V) =>
        (termOneD1RoleLiveShift data value.1.1,
          eq29ClearedK3TargetPAssemble
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.phi5 data.HN.carriers.phi6
            data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1
            (Eq29.PaperFrequency.termOneK3SourceOfRoles value.1.1.1
              ({ Q := 0, N := 0, P := 0, T := 0 } :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6)
              value.1.2)
            value.2)) := by
  rintro ⟨⟨firstRole, firstResidual⟩, firstComplement⟩
    ⟨⟨secondRole, secondResidual⟩, secondComplement⟩ h
  have hroleLive := congrArg Prod.fst h
  have hrole : firstRole = secondRole := by
    change termOneD1RoleLiveShift data firstRole =
      termOneD1RoleLiveShift data secondRole at hroleLive
    exact termOneD1RoleLiveShift_injective data hroleLive
  subst secondRole
  let zeroLeft : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6 :=
    { Q := 0, N := 0, P := 0, T := 0 }
  let e := eq29ClearedK3TargetPFrequencySplitEquiv
    data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1 (V := V)
  have hpairs :
      (Eq29.PaperFrequency.termOneK3SourceOfRoles
          firstRole.1 zeroLeft firstResidual, firstComplement) =
        (Eq29.PaperFrequency.termOneK3SourceOfRoles
          firstRole.1 zeroLeft secondResidual, secondComplement) := by
    apply e.injective
    exact congrArg Prod.snd h
  have hselected := congrArg (fun pair => pair.1) hpairs
  change Eq29.PaperFrequency.termOneK3SourceOfRoles
      firstRole.1 zeroLeft firstResidual =
    Eq29.PaperFrequency.termOneK3SourceOfRoles
      firstRole.1 zeroLeft secondResidual at hselected
  have hsharedResidual :=
    (Eq29.PaperFrequency.termOneK3SourceOfRoles_injective_shared_residual
      (sigma1 := data.HN.carriers.sigma1)
      (sigma2 := data.HN.carriers.sigma2)
      (sigma3 := data.HN.carriers.sigma3)
      (sigma4 := data.HN.carriers.sigma4)
      (phi5 := data.HN.carriers.phi5)
      (phi6 := data.HN.carriers.phi6)
      (psi7a := data.HN.carriers.psi7a)
      (d0Right := data.HN.carriers.d0Right)
      (delta1 := data.HN.carriers.delta1)
      zeroLeft)
      (a₁ := (firstRole.1, firstResidual))
      (a₂ := (firstRole.1, secondResidual)) hselected
  have hresidual : firstResidual = secondResidual :=
    congrArg Prod.snd hsharedResidual
  have hcomplement : firstComplement = secondComplement :=
    congrArg Prod.snd hpairs
  subst secondResidual
  subst secondComplement
  rfl

/-- For an equivalence `e : Selected × Complement ≃ Full`, the sum over `complement` of
`[first = e (selected, complement)] · [second = e (selected, complement)]` is the indicator of
`first = second ∧ (e.symm first).1 = selected`: at most one complement coordinate contributes. -/
theorem sum_equivFiber_indicator_pair
    {Selected Complement Full : Type*}
    [Fintype Complement] [DecidableEq Selected]
    [DecidableEq Complement] [DecidableEq Full]
    (e : Selected × Complement ≃ Full)
    (selected : Selected) (first second : Full) :
    (∑ complement : Complement,
      (if first = e (selected, complement) then (1 : ℝ) else 0) *
        (if second = e (selected, complement) then 1 else 0)) =
      if first = second ∧ (e.symm first).1 = selected then 1 else 0 := by
  classical
  by_cases hxy : first = second
  · subst second
    by_cases ha : (e.symm first).1 = selected
    · rw [ite_eq_left ⟨rfl, ha⟩]
      let complement := (e.symm first).2
      have hfirst : first = e (selected, complement) := by
        rw [← ha]
        exact (e.apply_symm_apply first).symm
      have hiff (other : Complement) :
          first = e (selected, other) ↔ other = complement := by
        constructor
        · intro hother
          exact congrArg Prod.snd (e.injective (hother.symm.trans hfirst))
        · rintro rfl
          exact hfirst
      simp_rw [hiff]
      simp
    · rw [ite_eq_right (fun h => ha h.2)]
      apply Finset.sum_eq_zero
      intro complement _
      have hne : first ≠ e (selected, complement) := by
        intro h
        apply ha
        rw [h, e.symm_apply_apply]
      simp [hne]
  · rw [ite_eq_right (fun h => hxy h.1)]
    apply Finset.sum_eq_zero
    intro complement _
    by_cases hfirst : first = e (selected, complement)
    · have hsecond : second ≠ e (selected, complement) := by
        intro hsecond
        exact hxy (hfirst.trans hsecond.symm)
      simp [hfirst, hsecond]
    · simp [hfirst]

/-- Summing a pair of equality guards over the K₃ complement leaves equality
of both live frequencies and the prescribed target-image coordinates. -/
theorem sum_K3Complement_indicator_pair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    (data : Basis26.NormalForm A)
    (selected : Eq29.ClearedK3Index data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3
      data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1 → V)
    (first second : termOneD1LiveIndex data → V) :
    (∑ complement : TermOneD1K3ComplementAssignment data V,
      (if first = eq29ClearedK3TargetPAssemble
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 selected complement then (1 : ℝ) else 0) *
        (if second = eq29ClearedK3TargetPAssemble
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 selected complement then 1 else 0)) =
      if first = second ∧
          termOneD1K3TargetCoordinates data first = selected
        then 1 else 0 := by
  classical
  let e := eq29ClearedK3TargetPFrequencySplitEquiv
    data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1 (V := V)
  change (∑ complement : TermOneD1K3ComplementAssignment data V,
      (if first = e (selected, complement) then (1 : ℝ) else 0) *
        (if second = e (selected, complement) then 1 else 0)) =
    if first = second ∧ (e.symm first).1 = selected then 1 else 0
  exact sum_equivFiber_indicator_pair e selected first second

/-- The identity `sum_equivFiber_indicator_pair` inside four finite source sums: summing the two
guards on `thirdLive`, `fourthLive` over the complement replaces them by the indicator that
`thirdLive third = fourthLive fourth` and its selected coordinate is `selected`. -/
theorem sum_equivFiber_four_source_guards
    {Selected Complement Full S1 S2 S3 S4 : Type*}
    [Fintype Complement] [DecidableEq Selected]
    [DecidableEq Complement] [DecidableEq Full]
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    (e : Selected × Complement ≃ Full) (selected : Selected)
    (thirdLive : S3 → Full) (fourthLive : S4 → Full)
    (weight : S4 → S3 → S2 → S1 → ℝ) :
    (∑ complement : Complement,
      ∑ fourth : S4, ∑ third : S3, ∑ second : S2, ∑ first : S1,
        weight fourth third second first *
          (if thirdLive third = e (selected, complement)
            then (1 : ℝ) else 0) *
          (if fourthLive fourth = e (selected, complement) then 1 else 0)) =
      ∑ fourth : S4, ∑ third : S3, ∑ second : S2, ∑ first : S1,
        weight fourth third second first *
          if thirdLive third = fourthLive fourth ∧
              (e.symm (thirdLive third)).1 = selected
            then 1 else 0 := by
  classical
  let guard := fun complement (fourth : S4) (third : S3) =>
    (if thirdLive third = e (selected, complement) then (1 : ℝ) else 0) *
      (if fourthLive fourth = e (selected, complement) then 1 else 0)
  calc
    _ = ∑ complement, ∑ fourth, ∑ third, ∑ second, ∑ first,
          weight fourth third second first * guard complement fourth third := by
      apply Finset.sum_congr rfl
      intro complement _
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      unfold guard
      ring
    _ = ∑ fourth, ∑ complement, ∑ third, ∑ second, ∑ first,
          weight fourth third second first * guard complement fourth third := by
      rw [Finset.sum_comm]
    _ = ∑ fourth, ∑ third, ∑ complement, ∑ second, ∑ first,
          weight fourth third second first * guard complement fourth third := by
      apply Finset.sum_congr rfl
      intro fourth _
      rw [Finset.sum_comm]
    _ = ∑ fourth, ∑ third, ∑ second, ∑ complement, ∑ first,
          weight fourth third second first * guard complement fourth third := by
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      rw [Finset.sum_comm]
    _ = ∑ fourth, ∑ third, ∑ second, ∑ first, ∑ complement,
          weight fourth third second first * guard complement fourth third := by
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      rw [Finset.sum_comm]
    _ = ∑ fourth, ∑ third, ∑ second, ∑ first,
          weight fourth third second first *
            ∑ complement, guard complement fourth third := by
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      rw [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      rw [sum_equivFiber_indicator_pair e selected
        (thirdLive third) (fourthLive fourth)]

/-- Factored form of `sum_equivFiber_four_source_guards`, in the shape of the equation-(30)
summand: the coefficient and kernel factors do not depend on the complement, and only the two
guards on `firstLive`, `secondLive` do. -/
theorem sum_equivFiber_four_factored_guards
    {Selected Complement Full S1 S2 S3 S4 : Type*}
    [Fintype Complement] [DecidableEq Selected]
    [DecidableEq Complement] [DecidableEq Full]
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    (e : Selected × Complement ≃ Full) (selected : Selected)
    (secondLive : S2 → Full) (firstLive : S1 → Full)
    (factor4 : S4 → ℝ) (factor3 : S3 → ℝ)
    (factor2 : S2 → ℝ) (factor1 : S1 → ℝ)
    (kernel : S1 → S2 → S3 → S4 → ℝ) :
    (∑ complement : Complement,
      ∑ source1 : S1, ∑ source2 : S2, ∑ source3 : S3, ∑ source4 : S4,
        (((factor4 source4 * factor3 source3) *
              (factor2 source2 *
                if secondLive source2 = e (selected, complement)
                  then (1 : ℝ) else 0)) *
            (factor1 source1 *
              if firstLive source1 = e (selected, complement)
                then 1 else 0)) *
          kernel source1 source2 source3 source4) =
      ∑ source1 : S1, ∑ source2 : S2, ∑ source3 : S3, ∑ source4 : S4,
        (((factor4 source4 * factor3 source3) *
              (factor2 source2 * factor1 source1)) *
            kernel source1 source2 source3 source4) *
          if secondLive source2 = firstLive source1 ∧
              (e.symm (secondLive source2)).1 = selected
            then 1 else 0 := by
  classical
  let weight := fun source1 source2 source3 source4 =>
    ((factor4 source4 * factor3 source3) *
        (factor2 source2 * factor1 source1)) *
      kernel source1 source2 source3 source4
  calc
    _ = ∑ complement, ∑ source1, ∑ source2, ∑ source3, ∑ source4,
          weight source1 source2 source3 source4 *
            (if secondLive source2 = e (selected, complement)
              then (1 : ℝ) else 0) *
            (if firstLive source1 = e (selected, complement)
              then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro complement _
      apply Finset.sum_congr rfl
      intro source1 _
      apply Finset.sum_congr rfl
      intro source2 _
      apply Finset.sum_congr rfl
      intro source3 _
      apply Finset.sum_congr rfl
      intro source4 _
      unfold weight
      ring
    _ = ∑ source1, ∑ source2, ∑ source3, ∑ source4,
          weight source1 source2 source3 source4 *
            if secondLive source2 = firstLive source1 ∧
                (e.symm (secondLive source2)).1 = selected
              then 1 else 0 := by
      exact sum_equivFiber_four_source_guards e selected
        secondLive firstLive weight
    _ = _ := by
      apply Finset.sum_congr rfl
      intro source1 _
      apply Finset.sum_congr rfl
      intro source2 _
      apply Finset.sum_congr rfl
      intro source3 _
      apply Finset.sum_congr rfl
      intro source4 _
      unfold weight
      rfl

/-- `sum_equivFiber_four_factored_guards` for the splitting of the M₃ live frequency into its
K₃ target-image coordinates `selected` and the K₃ complement. -/
theorem sum_K3Complement_four_factored_guards
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    {S1 S2 S3 S4 : Type*}
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    (data : Basis26.NormalForm A)
    (selected : Eq29.ClearedK3Index data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3
      data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1 → V)
    (secondLive : S2 → (termOneD1LiveIndex data → V))
    (firstLive : S1 → (termOneD1LiveIndex data → V))
    (factor4 : S4 → ℝ) (factor3 : S3 → ℝ)
    (factor2 : S2 → ℝ) (factor1 : S1 → ℝ)
    (kernel : S1 → S2 → S3 → S4 → ℝ) :
    (∑ complement : TermOneD1K3ComplementAssignment data V,
      ∑ source1 : S1, ∑ source2 : S2, ∑ source3 : S3, ∑ source4 : S4,
        (((factor4 source4 * factor3 source3) *
              (factor2 source2 *
                if secondLive source2 = eq29ClearedK3TargetPAssemble
                    data.HN.carriers.sigma1 data.HN.carriers.sigma2
                    data.HN.carriers.sigma3 data.HN.carriers.sigma4
                    data.HN.carriers.phi5 data.HN.carriers.phi6
                    data.HN.carriers.psi7a data.HN.carriers.d0Right
                    data.HN.carriers.delta1 selected complement
                  then (1 : ℝ) else 0)) *
            (factor1 source1 *
              if firstLive source1 = eq29ClearedK3TargetPAssemble
                  data.HN.carriers.sigma1 data.HN.carriers.sigma2
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.phi5 data.HN.carriers.phi6
                  data.HN.carriers.psi7a data.HN.carriers.d0Right
                  data.HN.carriers.delta1 selected complement
                then 1 else 0)) *
          kernel source1 source2 source3 source4) =
      ∑ source1 : S1, ∑ source2 : S2, ∑ source3 : S3, ∑ source4 : S4,
        (((factor4 source4 * factor3 source3) *
              (factor2 source2 * factor1 source1)) *
            kernel source1 source2 source3 source4) *
          if secondLive source2 = firstLive source1 ∧
              termOneD1K3TargetCoordinates data (secondLive source2) = selected
            then 1 else 0 := by
  classical
  let e := eq29ClearedK3TargetPFrequencySplitEquiv
    data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1 (V := V)
  change
    (∑ complement, ∑ source1, ∑ source2, ∑ source3, ∑ source4,
      (((factor4 source4 * factor3 source3) *
            (factor2 source2 *
              if secondLive source2 = e (selected, complement)
                then (1 : ℝ) else 0)) *
          (factor1 source1 *
            if firstLive source1 = e (selected, complement)
              then 1 else 0)) *
        kernel source1 source2 source3 source4) =
      ∑ source1, ∑ source2, ∑ source3, ∑ source4,
        (((factor4 source4 * factor3 source3) *
              (factor2 source2 * factor1 source1)) *
            kernel source1 source2 source3 source4) *
          if secondLive source2 = firstLive source1 ∧
              (e.symm (secondLive source2)).1 = selected
            then 1 else 0
  exact sum_equivFiber_four_factored_guards e selected
    secondLive firstLive factor4 factor3 factor2 factor1 kernel

end Grassmann.Pseudorandom
