import PCP.BGHSV04.Claim85.CharacterSurvival
import PCP.BGHSV04.Claim85.LineSection
import PCP.LDT.Sampling
import Probability.Average.Fubini

/-!
# §8.1 Claim 8.5: the line-density deviation estimate

The density `finiteFieldLineEventDensity` of an event `A ⊆ F^m` along a sampled affine line, and
Appendix B.3's estimate for a `λ`-biased direction sampler: its variance is at most
`Pr[A]·(1/|F| + λ)` (`finiteFieldLineEventDensity_variance_le_of_smallBias`), hence a Chebyshev
deviation bound (`finiteFieldLineEventDensity_deviation_le_of_smallBias`).  The deviation event is
line-invariant, so its probability is the same over the canonical-line carrier
`canonicalLineCarrier`.
-/

namespace PCP.BGHSV04
section
open PCP.MRLowDegree
open DHK
open scoped BigOperators
open Codes Probability
noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- The density of an event on a parametrized finite-field line. -/
def finiteFieldLineEventDensity {m : ℕ}
    (A : (Fin m → F) → Prop) (direction : Y → (Fin m → F))
    (sample : Y × (Fin m → F)) : ℝ :=
  Probability.avg (fun t : F =>
    Agreement.propIndicator
      (A (sample.2 + subfieldLineMap (K := F) (F := F) m (direction sample.1) t)))

omit [DecidableEq F] [Fintype Y] [Nonempty Y] in
theorem affineLineAverage_complexEventIndicator_eq_ofReal_finiteFieldLineEventDensity
    {m : ℕ} (A : (Fin m → F) → Prop) (direction : Y → (Fin m → F))
    (sample : Y × (Fin m → F)) :
    affineLineAverage (complexEventIndicator A)
        (subfieldLineMap (K := F) (F := F) m (direction sample.1)) sample.2 =
      (finiteFieldLineEventDensity (F := F) A direction sample : ℂ) := by
  unfold affineLineAverage finiteFieldLineEventDensity
  calc
    complexAvg
        (fun t : F =>
          complexEventIndicator A
            (sample.2 + subfieldLineMap (K := F) (F := F) m
              (direction sample.1) t)) =
      complexAvg
        (fun t : F =>
          (Agreement.propIndicator
            (A (sample.2 + subfieldLineMap (K := F) (F := F) m
              (direction sample.1) t)) : ℂ)) := by
        apply congrArg complexAvg
        funext t
        rw [complexEventIndicator_eq_ofReal_propIndicator]
    _ =
      (Probability.avg
        (fun t : F =>
          Agreement.propIndicator
            (A (sample.2 + subfieldLineMap (K := F) (F := F) m
              (direction sample.1) t))) : ℂ) :=
        complexAvg_ofReal
          (fun t : F =>
            Agreement.propIndicator
              (A (sample.2 + subfieldLineMap (K := F) (F := F) m
                (direction sample.1) t)))

omit [DecidableEq F] [Fintype Y] [Nonempty Y] in
theorem affineLineAverage_complexCenteredEventIndicator_eq_ofReal_finiteFieldDensity_sub
    {m : ℕ} (A : (Fin m → F) → Prop) (direction : Y → (Fin m → F))
    (sample : Y × (Fin m → F)) :
    affineLineAverage (complexCenteredEventIndicator A)
        (subfieldLineMap (K := F) (F := F) m (direction sample.1)) sample.2 =
      (finiteFieldLineEventDensity (F := F) A direction sample - eventProb A : ℝ) := by
  rw [affineLineAverage_centeredEventIndicator_eq_sub_global,
    affineLineAverage_complexEventIndicator_eq_ofReal_finiteFieldLineEventDensity,
    complexAvg_complexEventIndicator_eq_eventProb]
  norm_num

/-- For a `λ`-biased direction sampler, the variance of the line density of `A` over a random
(direction, basepoint) pair is at most `Pr[A] · (1/|F| + λ)`. -/
theorem finiteFieldLineEventDensity_variance_le_of_smallBias {m : ℕ}
    (A : (Fin m → F) → Prop) (direction : Y → (Fin m → F)) (lambda : ℝ)
    (hsmall : finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda) :
    Probability.avg (fun sample : Y × (Fin m → F) =>
      (finiteFieldLineEventDensity (F := F) A direction sample - eventProb A) ^ (2 : ℕ)) ≤
      eventProb A * (1 / (Fintype.card F : ℝ) + lambda) := by
  have hcomplex := finiteFieldSmallBiasCenteredLineVariance_le
    (F := F) A direction lambda hsmall hlambda
  calc
    Probability.avg (fun sample : Y × (Fin m → F) =>
        (finiteFieldLineEventDensity (F := F) A direction sample - eventProb A) ^ (2 : ℕ)) =
      Probability.avg (fun sample : Y × (Fin m → F) =>
        Complex.normSq
          (affineLineAverage (complexCenteredEventIndicator A)
            (subfieldLineMap (K := F) (F := F) m (direction sample.1)) sample.2)) := by
      apply Probability.avg_eq_of_const
      intro sample
      rw [affineLineAverage_complexCenteredEventIndicator_eq_ofReal_finiteFieldDensity_sub]
      rw [Complex.normSq_ofReal]
      ring
    _ ≤ eventProb A * (1 / (Fintype.card F : ℝ) + lambda) := hcomplex

/-- Appendix B.3's `λ`-biased line-density deviation estimate: the line density of `A` deviates
from `Pr[A]` by at least `ε` with probability at most `Pr[A] · (1/|F| + λ) / ε²`. -/
theorem finiteFieldLineEventDensity_deviation_le_of_smallBias {m : ℕ}
    (A : (Fin m → F) → Prop) (direction : Y → (Fin m → F)) (lambda : ℝ)
    (hsmall : finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    {ε : ℝ} (hε_pos : 0 < ε) :
    eventProb (fun sample : Y × (Fin m → F) =>
      ε ≤ |finiteFieldLineEventDensity (F := F) A direction sample - eventProb A|) ≤
      eventProb A * (1 / (Fintype.card F : ℝ) + lambda) / ε ^ (2 : ℕ) := by
  exact sampledDensity_deviation_le_of_variance_bound
    (density := finiteFieldLineEventDensity (F := F) A direction)
    (globalDensity := eventProb A) hε_pos
    (finiteFieldLineEventDensity_variance_le_of_smallBias
      (F := F) A direction lambda hsmall hlambda)

omit [DecidableEq F] [Fintype Y] [Nonempty Y] in
theorem finiteFieldLineEventDensity_lineInvariant {m : ℕ}
    (A : (Fin m → F) → Prop) (direction : Y → (Fin m → F))
    (y : Y) (x : Fin m → F) (s : F) :
    finiteFieldLineEventDensity (F := F) A direction (y, x + s • direction y) =
      finiteFieldLineEventDensity (F := F) A direction (y, x) := by
  unfold finiteFieldLineEventDensity
  let L : F →+ (Fin m → F) :=
    subfieldLineMap (K := F) (F := F) m (direction y)
  have hL : L s = s • direction y := by
    ext i
    change s * algebraMap F F (direction y i) = s * direction y i
    simp [Algebra.algebraMap_self]
  rw [← hL]
  have hshift :
      Probability.avg (fun t : F =>
        Agreement.propIndicator (A (x + L s + L t))) =
        Probability.avg (fun t : F =>
          Agreement.propIndicator (A (x + L t))) := by
    calc
      Probability.avg (fun t : F =>
          Agreement.propIndicator (A (x + L s + L t))) =
          Probability.avg (fun t : F =>
            Agreement.propIndicator (A (x + L (t + s)))) := by
        apply Probability.avg_eq_of_const
        intro t
        simp [L, add_left_comm, add_comm]
      _ = Probability.avg (fun t : F =>
          Agreement.propIndicator (A (x + L t))) := by
        simpa using (Probability.avg_equiv (Equiv.addRight s)
          (fun t : F => Agreement.propIndicator (A (x + L t))))
  exact hshift

/-- The B.3 deviation event is line-invariant, so its probability over random
(direction, basepoint) pairs equals its probability over the canonical-line carrier.  The pivot
selector is an explicit parameter. -/
theorem finiteFieldLineEventDensity_deviation_eventProb_eq_canonicalCarrier {m : ℕ}
    (A : (Fin m → F) → Prop) (direction : Y → (Fin m → F))
    (pivot : Y → Fin m) (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    {ε : ℝ} :
    eventProb (fun sample : Y × (Fin m → F) =>
        ε ≤ |finiteFieldLineEventDensity (F := F) A direction sample - eventProb A|) =
      eventProb (fun s : canonicalLineCarrier (F := F) pivot =>
        ε ≤ |finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1) - eventProb A|) := by
  change Probability.avg (fun sample : Y × (Fin m → F) =>
      Agreement.propIndicator
        (ε ≤ |finiteFieldLineEventDensity (F := F) A direction sample - eventProb A|)) =
    Probability.avg (fun s : canonicalLineCarrier (F := F) pivot =>
      Agreement.propIndicator
        (ε ≤ |finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1) - eventProb A|))
  apply avg_prod_lineInvariant_eq_avg_canonicalCarrier
    (direction := direction) (pivot := pivot) hdir
    (f := fun sample : Y × (Fin m → F) =>
      Agreement.propIndicator
        (ε ≤ |finiteFieldLineEventDensity (F := F) A direction sample - eventProb A|))
  intro y x t
  rw [finiteFieldLineEventDensity_lineInvariant (F := F) A direction y x t]

/-- `finiteFieldLineEventDensity_deviation_eventProb_eq_canonicalCarrier` with the pivot chosen
by `nonzeroDirectionPivot`. -/
theorem finiteFieldLineEventDensity_deviation_eventProb_eq_canonicalCarrier_of_nonzero
    {m : ℕ} (A : (Fin m → F) → Prop) (direction : Y → (Fin m → F))
    (hdir : ∀ y : Y, direction y ≠ 0) {ε : ℝ} :
    eventProb (fun sample : Y × (Fin m → F) =>
        ε ≤ |finiteFieldLineEventDensity (F := F) A direction sample - eventProb A|) =
      eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdir) =>
        ε ≤ |finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1) -
          eventProb A|) := by
  change Probability.avg (fun sample : Y × (Fin m → F) =>
      Agreement.propIndicator
        (ε ≤ |finiteFieldLineEventDensity (F := F) A direction sample - eventProb A|)) =
    Probability.avg (fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir) =>
      Agreement.propIndicator
        (ε ≤ |finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1) -
          eventProb A|))
  apply avg_prod_lineInvariant_eq_avg_canonicalCarrier
    (direction := direction)
    (pivot := nonzeroDirectionPivot (F := F) direction hdir)
    (f := fun sample : Y × (Fin m → F) =>
      Agreement.propIndicator
        (ε ≤ |finiteFieldLineEventDensity (F := F) A direction sample - eventProb A|))
  · intro y
    exact nonzeroDirectionPivot_spec (F := F) direction hdir y
  · intro y x t
    rw [finiteFieldLineEventDensity_lineInvariant (F := F) A direction y x t]

end
end
end PCP.BGHSV04
