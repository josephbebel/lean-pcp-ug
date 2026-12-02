import Probability.FDist.Prod

/-!
# Couplings of finite distributions

A coupling of two finite distributions is a joint distribution with the prescribed marginals.
This file defines `FDist.Coupling` with the independent and diagonal couplings, pushforward and
coordinate swap, and the agreement and disagreement probabilities of a coupling of two
distributions on the same space.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α β γ δ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- A coupling of two finite distributions, represented by a joint distribution. -/
structure Coupling (μ : FDist α) (ν : FDist β) where
  joint : FDist (α × β)
  fst_marginal : joint.map Prod.fst = μ
  snd_marginal : joint.map Prod.snd = ν

namespace Coupling

variable {μ : FDist α} {ν : FDist β}

/-- The independent coupling. -/
def independent (μ : FDist α) (ν : FDist β) : Coupling μ ν where
  joint := μ.prod ν
  fst_marginal := by
    simp
  snd_marginal := by
    simp

/-- The diagonal coupling of a distribution with itself. -/
def diagonal (μ : FDist α) : Coupling μ μ where
  joint := μ.map fun a => (a, a)
  fst_marginal := by
    rw [FDist.map_map]
    change μ.map id = μ
    rw [FDist.map_id]
  snd_marginal := by
    rw [FDist.map_map]
    change μ.map id = μ
    rw [FDist.map_id]

theorem probNNReal_fst (C : Coupling μ ν)
    (E : α → Prop) [DecidablePred E] :
    C.joint.probNNReal (fun z => E z.1) = μ.probNNReal E := by
  rw [← FDist.probNNReal_map_preimage C.joint Prod.fst E, C.fst_marginal]

theorem probNNReal_snd (C : Coupling μ ν)
    (F : β → Prop) [DecidablePred F] :
    C.joint.probNNReal (fun z => F z.2) = ν.probNNReal F := by
  rw [← FDist.probNNReal_map_preimage C.joint Prod.snd F, C.snd_marginal]

theorem prob_fst (C : Coupling μ ν)
    (E : α → Prop) [DecidablePred E] :
    C.joint.prob (fun z => E z.1) = μ.prob E := by
  rw [← FDist.prob_map_preimage C.joint Prod.fst E, C.fst_marginal]

theorem prob_snd (C : Coupling μ ν)
    (F : β → Prop) [DecidablePred F] :
    C.joint.prob (fun z => F z.2) = ν.prob F := by
  rw [← FDist.prob_map_preimage C.joint Prod.snd F, C.snd_marginal]

/-- Push a coupling forward by maps on the two coordinates. -/
def map (C : Coupling μ ν) (f : α → γ) (g : β → δ) :
    Coupling (μ.map f) (ν.map g) where
  joint := C.joint.map fun z => (f z.1, g z.2)
  fst_marginal := by
    calc
      (C.joint.map (fun z => (f z.1, g z.2))).map Prod.fst
          = C.joint.map (fun z => f z.1) := by
            rw [FDist.map_map]
      _ = (C.joint.map Prod.fst).map f := by
            rw [FDist.map_map]
      _ = μ.map f := by
            rw [C.fst_marginal]
  snd_marginal := by
    calc
      (C.joint.map (fun z => (f z.1, g z.2))).map Prod.snd
          = C.joint.map (fun z => g z.2) := by
            rw [FDist.map_map]
      _ = (C.joint.map Prod.snd).map g := by
            rw [FDist.map_map]
      _ = ν.map g := by
            rw [C.snd_marginal]

/-- Swap the two coordinates of a coupling. -/
def swap (C : Coupling μ ν) : Coupling ν μ where
  joint := C.joint.map fun z => (z.2, z.1)
  fst_marginal := by
    rw [FDist.map_map]
    exact C.snd_marginal
  snd_marginal := by
    rw [FDist.map_map]
    exact C.fst_marginal

section SameSpace

variable {μ ν : FDist α}

/-- The probability that the two samples drawn from a same-space coupling agree. -/
def agreeProb (C : Coupling μ ν) [DecidableEq α] : ℝ :=
  C.joint.prob fun z => z.1 = z.2

/-- The probability that the two samples drawn from a same-space coupling disagree. -/
def disagreeProb (C : Coupling μ ν) [DecidableEq α] : ℝ :=
  C.joint.prob fun z => z.1 ≠ z.2

theorem agreeProb_nonneg (C : Coupling μ ν) [DecidableEq α] :
    0 ≤ C.agreeProb :=
  C.joint.prob_nonneg fun z => z.1 = z.2

theorem agreeProb_le_one (C : Coupling μ ν) [DecidableEq α] :
    C.agreeProb ≤ 1 :=
  C.joint.prob_le_one fun z => z.1 = z.2

theorem disagreeProb_nonneg (C : Coupling μ ν) [DecidableEq α] :
    0 ≤ C.disagreeProb :=
  C.joint.prob_nonneg fun z => z.1 ≠ z.2

theorem disagreeProb_le_one (C : Coupling μ ν) [DecidableEq α] :
    C.disagreeProb ≤ 1 :=
  C.joint.prob_le_one fun z => z.1 ≠ z.2

@[simp]
theorem diagonal_agreeProb (μ : FDist α) [DecidableEq α] :
    (diagonal μ).agreeProb = 1 := by
  change (μ.map fun a => (a, a)).prob (fun z => z.1 = z.2) = 1
  rw [prob_map_preimage]
  simp

@[simp]
theorem diagonal_disagreeProb (μ : FDist α) [DecidableEq α] :
    (diagonal μ).disagreeProb = 0 := by
  change (μ.map fun a => (a, a)).prob (fun z => z.1 ≠ z.2) = 0
  rw [prob_map_preimage]
  simp [prob, probNNReal]

end SameSpace

end Coupling

end FDist

end

end Probability
