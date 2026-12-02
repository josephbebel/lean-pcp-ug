import Grassmann.Pseudorandom.Theorem215.TermOneD1.CommonAmbientSplitRowFactor
import Grassmann.Pseudorandom.Eq30.StaticPQ.Coefficients

/-!
# Equation (30): static P/Q separation

In §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), in the proof of Lemma 7.2, equation (30) applies the characteristic-two shear
`cleanKStaticPQShear`, `(P, Q) ↦ (P, P + Q)`, to the static assignment (the coordinates held
fixed while the §7 variables `K₁, …, K₄` are Fourier-expanded). It acts on the three duplicated
private static blocks, the `P` (`p`-variable) and `Q` (`q`-variable) copies of the `Δ_[2:m]`,
`Ω₁` and `Ω₂` coordinates of Lemma A.3. Using the coefficient identities of
`Eq30.StaticPQ.Coefficients`, this file shows that the first row factor is invariant under the
shear (its coefficients vanish on the `Q` copies) and that the third row factor of the sheared
assignment equals its value at the `Q`-collapsed assignment `cleanKStaticPrivateQCollapse`, in
which the `P` copies are zero (its coefficients agree on matched `P` and `Q` copies, so the `P`
contributions cancel in characteristic two).
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe v

/-- The first row's coefficient-map action is invariant under the static P/Q shear: the shear
changes only `Q` copies, at which every first-row coefficient is zero. -/
theorem tupleLinearMapAction_reprCoeffMapFun_zero_cleanKStaticPQShear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (static : HVertex (termOneD1StaticIndex data) V)
    (live : HVertex (termOneD1LiveIndex data) V) :
    tupleLinearMapAction (data.reprCoeffMapFun 0)
        (fun coord => Sum.elim
          (cleanKStaticPQShear data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2
            data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b V static)
          live (data.blockSplitEquiv coord)) =
      tupleLinearMapAction (data.reprCoeffMapFun 0)
        (fun coord => Sum.elim static live (data.blockSplitEquiv coord)) := by
  classical
  funext k
  unfold tupleLinearMapAction frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro coord _
  cases hsplit : data.blockSplitEquiv coord with
  | inr liveCoord => simp
  | inl staticCoord =>
      rcases cleanKStaticPQShear_eq_self_or_privateQ
          data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.v
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma
          data.HN.carriers.gammaBar data.HN.carriers.w data.HN.carriers.psi7b
          V static staticCoord with hsame | ⟨slot, hslot⟩
      · simp [hsame]
      · have hcoord :
            coord = data.blockSplitEquiv.symm (Sum.inl
              (cleanKStaticPrivateQIndex data.HN.carriers.g
                data.HN.carriers.rRows data.HN.carriers.v
                data.HN.carriers.deltaTail data.HN.carriers.omega1
                data.HN.carriers.omega2 data.HN.carriers.gamma
                data.HN.carriers.gammaBar data.HN.carriers.w
                data.HN.carriers.psi7b slot)) := by
          apply data.blockSplitEquiv.injective
          rw [hsplit, hslot]
          simp
        rw [hcoord, data.reprCoeffMapFun_zero_staticPrivateQ]
        simp

/-- The first row factor is invariant under the static P/Q shear. -/
theorem termOneD1CommonAmbientSplitRowFactor_zero_cleanKStaticPQShear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (live : HVertex (termOneD1LiveIndex data) V) :
    termOneD1CommonAmbientSplitRowFactor data F 0
        (cleanKStaticPQShear data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2
          data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
          data.HN.carriers.psi7b V static) live =
      termOneD1CommonAmbientSplitRowFactor data F 0 static live := by
  rw [termOneD1CommonAmbientSplitRowFactor_eq_repr,
    termOneD1CommonAmbientSplitRowFactor_eq_repr]
  congr 1
  exact tupleLinearMapAction_reprCoeffMapFun_zero_cleanKStaticPQShear data
    static live

/-- The third row's static frequency combination at the sheared static assignment equals its
value at the `Q`-collapsed assignment. -/
theorem frequencyCombination_termOneD1StaticCoeffMap_two_cleanKStaticPQShear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (static : HVertex (termOneD1StaticIndex data) V)
    (c : Fin idx.1 → F2) :
    frequencyCombination
        (cleanKStaticPQShear data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2
          data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
          data.HN.carriers.psi7b V static)
        (termOneD1StaticCoeffMap data 2 c) =
      frequencyCombination
        (cleanKStaticPrivateQCollapse data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2
          data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
          data.HN.carriers.psi7b V static)
        (termOneD1StaticCoeffMap data 2 c) := by
  classical
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  apply sum_smul_cleanKStaticPQShear_eq_privateQCollapse
  intro slot
  change data.reprCoeffMapFun 2 c
      (data.blockSplitEquiv.symm (Sum.inl
        (cleanKStaticPrivatePIndex data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2
          data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
          data.HN.carriers.psi7b slot))) =
    data.reprCoeffMapFun 2 c
      (data.blockSplitEquiv.symm (Sum.inl
        (cleanKStaticPrivateQIndex data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2
          data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
          data.HN.carriers.psi7b slot)))
  exact data.reprCoeffMapFun_two_staticPrivatePQ c slot

/-- The third row's coefficient-map action at the sheared static assignment equals its action at
the `Q`-collapsed static assignment, with the same live assignment. -/
theorem tupleLinearMapAction_reprCoeffMapFun_two_cleanKStaticPQShear_eq_collapse
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (static : HVertex (termOneD1StaticIndex data) V)
    (live : HVertex (termOneD1LiveIndex data) V) :
    tupleLinearMapAction (data.reprCoeffMapFun 2)
        (fun coord => Sum.elim
          (cleanKStaticPQShear data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2
            data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b V static)
          live (data.blockSplitEquiv coord)) =
      tupleLinearMapAction (data.reprCoeffMapFun 2)
        (fun coord => Sum.elim
          (cleanKStaticPrivateQCollapse data.HN.carriers.g
            data.HN.carriers.rRows data.HN.carriers.v
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.gamma
            data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b V static)
          live (data.blockSplitEquiv coord)) := by
  classical
  funext k
  unfold tupleLinearMapAction
  calc
    _ = frequencyCombination
          (cleanKStaticPQShear data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2
            data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b V static)
          (termOneD1StaticCoeffMap data 2 (Pi.single k 1)) +
        frequencyCombination live (data.m3LiveCoeffMap (Pi.single k 1)) :=
      frequencyCombination_reprCoeffMapFun_split data 2 data.m3LiveCoeffMap rfl
        _ live _
    _ = frequencyCombination
          (cleanKStaticPrivateQCollapse data.HN.carriers.g
            data.HN.carriers.rRows data.HN.carriers.v
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.gamma
            data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b V static)
          (termOneD1StaticCoeffMap data 2 (Pi.single k 1)) +
        frequencyCombination live (data.m3LiveCoeffMap (Pi.single k 1)) := by
      rw [frequencyCombination_termOneD1StaticCoeffMap_two_cleanKStaticPQShear]
    _ = _ := (frequencyCombination_reprCoeffMapFun_split
      data 2 data.m3LiveCoeffMap rfl _ live _).symm

/-- The third row factor at the sheared static assignment equals the third row factor at the
`Q`-collapsed static assignment. -/
theorem termOneD1CommonAmbientSplitRowFactor_two_cleanKStaticPQShear_eq_collapse
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (live : HVertex (termOneD1LiveIndex data) V) :
    termOneD1CommonAmbientSplitRowFactor data F 2
        (cleanKStaticPQShear data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2
          data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
          data.HN.carriers.psi7b V static) live =
      termOneD1CommonAmbientSplitRowFactor data F 2
        (cleanKStaticPrivateQCollapse data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2
          data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
          data.HN.carriers.psi7b V static) live := by
  rw [termOneD1CommonAmbientSplitRowFactor_eq_repr,
    termOneD1CommonAmbientSplitRowFactor_eq_repr]
  congr 1
  exact tupleLinearMapAction_reprCoeffMapFun_two_cleanKStaticPQShear_eq_collapse
    data static live

end

end Grassmann.Pseudorandom
