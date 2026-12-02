import Games.FeigeKilian.McKayWormald.SwitchingRatios

/-!
# McKay--Wormald: signed `d`-switching ratio chain

Lemma 5.1 of McKay--Wormald sums the `d`-switching ratios with the current double-link count
`delta` still visible.  The uniform rectangle envelope in
`Games.FeigeKilian.McKayWormald.SwitchingRatios` replaces that coordinate by the cutoff `D`,
which gives a coarse bound but loses the signed factorial correction in the paper's `delta` sum.
This file keeps the exact per-class lower and upper factors from the consecutive ratio theorem
`mckayWormaldDSwitching_adjacentClass_ratio_relative_bounds` and telescopes them along a chain of
classes with a fixed loop count and no triple links.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The class mass `|C_i|`, the number of configurations in class `i`, as a real number. -/
def mckayWormaldClassMass {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)

/-- The lower factor in the consecutive `d`-switching ratio `|C_i| / |C_{i'}|` (with `i'` the
class with one double link fewer): `(d - 1)² / (4 delta)` times one minus the reverse error
over `(d - 1)² R²`, where `R` is the residual port count of `i`. -/
def mckayWormaldDSwitchingRelativeLowerFactor
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  ((d : ℝ) - 1) ^ 2 /
      (4 * (i.2.1.1 : ℝ)) *
    (1 -
      (mckayWormaldDSwitchingReverseError i : ℝ) /
        (((d : ℝ) - 1) ^ 2 *
          (mckayWormaldDSwitchingResidual i : ℝ) ^ 2))

/-- The upper factor in the consecutive `d`-switching ratio: `(d - 1)² / (4 delta)` times one plus
the forward collision error over `R (R - c_d)`, where `R` is the residual port count of `i` and
`c_d` the collision coefficient `mckayWormaldDSwitchingCollisionCoefficient d`. -/
def mckayWormaldDSwitchingRelativeUpperFactor
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  ((d : ℝ) - 1) ^ 2 /
      (4 * (i.2.1.1 : ℝ)) *
    (1 +
      (((2 * (2 * i.1.1 + 4 * i.2.1.1) +
          mckayWormaldDSwitchingCollisionCoefficient d) *
          mckayWormaldDSwitchingResidual i +
          (2 * i.1.1 + 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) /
        ((mckayWormaldDSwitchingResidual i : ℝ) *
          ((mckayWormaldDSwitchingResidual i -
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)))

/-- Telescoping the consecutive `d`-switching ratios along a chain `idx 0, …, idx ell` of
classes with fixed loop count and no triple links, each obtained from the next by removing one
double link: the ratio `|C_{idx ell}| / |C_{idx 0}|` lies between the products of the lower and
upper factors.

Nonnegativity of the lower factors is a hypothesis because it is the finite condition needed to
multiply the lower inequalities.  Unlike the uniform rectangle bound, the factors keep the current
`delta`, residual and reverse error at every step. -/
theorem mckayWormaldDSwitching_class_ratio_chain_relative_bounds
    {n d ell : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 2 ≤ d)
    (hdoublepred : ∀ j < ell,
      mckayWormaldClassIndexDoublePred (idx (j + 1)) = idx j)
    (hdelta_pos : ∀ j < ell, 0 < (idx (j + 1)).2.1.1)
    (hzero : ∀ j ≤ ell, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ ell,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hres : ∀ j < ell,
      mckayWormaldDSwitchingCollisionCoefficient d <
        mckayWormaldDSwitchingResidual (idx (j + 1)))
    (hlower_factor : ∀ j < ell,
      0 ≤ mckayWormaldDSwitchingRelativeLowerFactor (idx (j + 1))) :
    (∏ j ∈ Finset.range ell,
      mckayWormaldDSwitchingRelativeLowerFactor (idx (j + 1))) ≤
        mckayWormaldClassMass (idx ell) /
          mckayWormaldClassMass (idx 0) ∧
      mckayWormaldClassMass (idx ell) /
          mckayWormaldClassMass (idx 0) ≤
        (∏ j ∈ Finset.range ell,
          mckayWormaldDSwitchingRelativeUpperFactor (idx (j + 1))) := by
  let classMass : ℕ → ℝ := fun j => mckayWormaldClassMass (idx j)
  have hcard' : ∀ j ≤ ell, 0 < classMass j := by
    intro j hj
    dsimp [classMass, mckayWormaldClassMass]
    exact_mod_cast hcard j hj
  have hlower' : ∀ j < ell,
      mckayWormaldDSwitchingRelativeLowerFactor (idx (j + 1)) ≤
        classMass (j + 1) / classMass j := by
    intro j hj
    have hstep :=
      mckayWormaldDSwitching_adjacentClass_ratio_relative_bounds
        (idx (j + 1)) (hdelta_pos j hj)
        (hzero (j + 1) (by omega))
        (hcard (j + 1) (by omega)) hd (hres j hj)
    rw [hdoublepred j hj] at hstep
    dsimp [mckayWormaldDSwitchingRelativeLowerFactor, classMass,
      mckayWormaldClassMass]
    exact hstep.1
  have hupper' : ∀ j < ell,
      classMass (j + 1) / classMass j ≤
        mckayWormaldDSwitchingRelativeUpperFactor (idx (j + 1)) := by
    intro j hj
    have hstep :=
      mckayWormaldDSwitching_adjacentClass_ratio_relative_bounds
        (idx (j + 1)) (hdelta_pos j hj)
        (hzero (j + 1) (by omega))
        (hcard (j + 1) (by omega)) hd (hres j hj)
    rw [hdoublepred j hj] at hstep
    dsimp [mckayWormaldDSwitchingRelativeUpperFactor, classMass,
      mckayWormaldClassMass]
    exact hstep.2
  have hupper_nonneg' : ∀ j < ell,
      0 ≤ mckayWormaldDSwitchingRelativeUpperFactor (idx (j + 1)) := by
    intro j hj
    dsimp [mckayWormaldDSwitchingRelativeUpperFactor]
    have hR : 0 < mckayWormaldDSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hres j hj)
    have hRC : 0 <
        mckayWormaldDSwitchingResidual (idx (j + 1)) -
          mckayWormaldDSwitchingCollisionCoefficient d :=
      Nat.sub_pos_of_lt (hres j hj)
    have hRreal : (0 : ℝ) <
        (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hRCreal : (0 : ℝ) <
        ((mckayWormaldDSwitchingResidual (idx (j + 1)) -
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ) := by
      exact_mod_cast hRC
    have hdeltaR : (0 : ℝ) <
        ((idx (j + 1)).2.1.1 : ℝ) := by
      exact_mod_cast hdelta_pos j hj
    have hd1 : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  have hchain :=
    mckayWormaldLSwitching_class_ratio_chain_bounds
      classMass
      (fun j => mckayWormaldDSwitchingRelativeLowerFactor (idx (j + 1)))
      (fun j => mckayWormaldDSwitchingRelativeUpperFactor (idx (j + 1)))
      hcard' hlower' hupper' hlower_factor hupper_nonneg'
  simpa [classMass] using hchain

end
end
end Games.FeigeKilian
