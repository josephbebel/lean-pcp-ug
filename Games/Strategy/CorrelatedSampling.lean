import Probability.FDist.CorrelatedSampling.Basic
import Games.Strategy.Embedding

/-!
# Local kernels from correlated sampling

This file builds shared-randomness local kernels from a finite correlated-sampling protocol
(`FDist.CorrProtocolApprox`).  Alice and Bob each choose, from their question, a distribution in
a common finite family over a sample space `Ω`; the protocol's shared seed yields a sample for
each, and each prover applies a local function to its sample.  The main estimate bounds the total
variation distance between the resulting output and the ideal kernel in which both provers use
Alice's sample (or both use Bob's) by `2 · TV(D_A, D_B) + η`, averaged over the questions.  The
structures `CorrLocalEmbeddingData` and `CorrLocalEmbeddingDataRight` collect this data together
with error bounds and yield an `Embedding`.
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace LocalKernel
open Probability

variable {X Y S T Ω : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype T] [Fintype Ω]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Ω]
variable {Ds : Finset (FDist Ω)} {η : ℝ}

/-- The shared-randomness local kernel of a correlated-sampling protocol: draw the shared seed
`r`; Alice answers `φ x (sample (DA x) r)` and Bob answers `ψ y (sample (DB y) r)`. -/
def ofCorrProtocol
    (P : FDist.CorrProtocolApprox Ω Ds η)
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T) :
    LocalKernel X Y S T :=
  P.ρ.map fun r =>
    (fun x => φ x (P.sample (DA x) r),
      fun y => ψ y (P.sample (DB y) r))

/-- The output distribution of `ofCorrProtocol` on the fixed question pair `xy`, with each
question recorded beside its answer. -/
def corrProtocolOutputKernel
    (P : FDist.CorrProtocolApprox Ω Ds η)
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T)
    (xy : X × Y) : FDist ((X × S) × (Y × T)) :=
  P.ρ.map fun r =>
    ((xy.1, φ xy.1 (P.sample (DA xy.1) r)),
      (xy.2, ψ xy.2 (P.sample (DB xy.2) r)))

/-- The ideal kernel on the question pair `xy`: draw one sample `ω` from Alice's distribution
`DA x` and give it to both provers, who answer `φ x ω` and `ψ y ω`. -/
def sameSampleKernel
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T)
    (xy : X × Y) : FDist ((X × S) × (Y × T)) :=
  (DA xy.1).val.map fun ω => ((xy.1, φ xy.1 ω), (xy.2, ψ xy.2 ω))

/-- The ideal kernel on the question pair `xy`: draw one sample `ω` from Bob's distribution
`DB y` and give it to both provers, who answer `φ x ω` and `ψ y ω`. -/
def sameSampleKernelRight
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T)
    (xy : X × Y) : FDist ((X × S) × (Y × T)) :=
  (DB xy.2).val.map fun ω => ((xy.1, φ xy.1 ω), (xy.2, ψ xy.2 ω))

theorem output_ofCorrProtocol
    (Pxy : FDist (X × Y))
    (P : FDist.CorrProtocolApprox Ω Ds η)
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T) :
    output Pxy (ofCorrProtocol P DA DB φ ψ) =
      Pxy.bind (corrProtocolOutputKernel P DA DB φ ψ) := by
  classical
  unfold output ofCorrProtocol corrProtocolOutputKernel
  congr
  funext xy
  rw [FDist.map_map]

section TvBound

variable [DecidableEq S] [DecidableEq T]

/-- Pointwise correlated-sampling estimate: on the question pair `xy`, the protocol output is
within total variation `2 · TV(DA x, DB y) + η` of the Alice-sample ideal kernel. -/
theorem corrProtocolOutputKernel_tv_sameSampleKernel_le
    (P : FDist.CorrProtocolApprox Ω Ds η)
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T)
    (xy : X × Y) :
    FDist.tv
        (corrProtocolOutputKernel P DA DB φ ψ xy)
        (sameSampleKernel DA φ ψ xy)
      ≤
        2 * FDist.tv (DA xy.1).val (DB xy.2).val + η := by
  classical
  let joint : FDist (((X × S) × (Y × T)) × ((X × S) × (Y × T))) :=
    P.ρ.map fun r =>
      let ωA := P.sample (DA xy.1) r
      let ωB := P.sample (DB xy.2) r
      (((xy.1, φ xy.1 ωA), (xy.2, ψ xy.2 ωB)),
        ((xy.1, φ xy.1 ωA), (xy.2, ψ xy.2 ωA)))
  have hleft :
      joint.map Prod.fst = corrProtocolOutputKernel P DA DB φ ψ xy := by
    unfold joint corrProtocolOutputKernel
    rw [FDist.map_map]
  have hright :
      joint.map Prod.snd = sameSampleKernel DA φ ψ xy := by
    unfold joint sameSampleKernel
    calc
      (P.ρ.map
          (fun r =>
            let ωA := P.sample (DA xy.1) r
            let ωB := P.sample (DB xy.2) r
            (((xy.1, φ xy.1 ωA), (xy.2, ψ xy.2 ωB)),
              ((xy.1, φ xy.1 ωA), (xy.2, ψ xy.2 ωA))))).map Prod.snd
          =
        P.ρ.map
          (fun r =>
            ((xy.1, φ xy.1 (P.sample (DA xy.1) r)),
              (xy.2, ψ xy.2 (P.sample (DA xy.1) r)))) := by
          rw [FDist.map_map]
      _ =
        (P.ρ.map (P.sample (DA xy.1))).map
          (fun ω => ((xy.1, φ xy.1 ω), (xy.2, ψ xy.2 ω))) := by
          rw [FDist.map_map]
      _ =
        (DA xy.1).val.map
          (fun ω => ((xy.1, φ xy.1 ω), (xy.2, ψ xy.2 ω))) := by
          rw [P.marginal (DA xy.1)]
  have htv :=
    FDist.tv_of_coupling_mismatch joint hleft hright
  have hbad :
      joint.prob (fun z => z.1 ≠ z.2) ≤
        P.ρ.prob
          (fun r => P.sample (DA xy.1) r ≠ P.sample (DB xy.2) r) := by
    unfold joint
    rw [FDist.prob_map_preimage]
    apply P.ρ.prob_mono
    intro r hneq
    by_contra hsame
    exact hneq (by simp [hsame])
  exact le_trans htv (le_trans hbad (P.mismatch (DA xy.1) (DB xy.2)))

/-- Averaged correlated-sampling estimate: the output of `ofCorrProtocol` on questions `Pxy` is
within total variation `∑_{xy} Pxy(xy) (2 · TV(DA x, DB y) + η)` of the Alice-sample ideal
`Pxy.bind (sameSampleKernel DA φ ψ)`. -/
theorem output_ofCorrProtocol_tv_sameSample_le
    (Pxy : FDist (X × Y))
    (P : FDist.CorrProtocolApprox Ω Ds η)
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T) :
    FDist.tv
        (output Pxy (ofCorrProtocol P DA DB φ ψ))
        (Pxy.bind (sameSampleKernel DA φ ψ))
      ≤
        ∑ xy, (Pxy.p xy : ℝ) *
          (2 * FDist.tv (DA xy.1).val (DB xy.2).val + η) := by
  rw [output_ofCorrProtocol]
  have hbind :=
    FDist.tv_bind_kernels_le_sum_tv
      Pxy
      (corrProtocolOutputKernel P DA DB φ ψ)
      (sameSampleKernel DA φ ψ)
  refine le_trans hbind ?_
  refine Finset.sum_le_sum ?_
  intro xy _hxy
  exact mul_le_mul_of_nonneg_left
    (corrProtocolOutputKernel_tv_sameSampleKernel_le P DA DB φ ψ xy)
    (NNReal.coe_nonneg _)

/-- An embedding of `Target` from `Pxy` with error `δ + α`, from correlated sampling: `δ` bounds
the averaged mismatch cost `∑ Pxy(xy) (2 · TV(DA x, DB y) + η)` and `α` bounds the distance from
the Alice-sample ideal output to `Target`. -/
def embedding_ofCorrProtocol_sameSample
    (Pxy : FDist (X × Y))
    (P : FDist.CorrProtocolApprox Ω Ds η)
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T)
    (Target : FDist ((X × S) × (Y × T)))
    {δ α : ℝ}
    (hmismatch :
      (∑ xy, (Pxy.p xy : ℝ) *
        (2 * FDist.tv (DA xy.1).val (DB xy.2).val + η)) ≤ δ)
    (hideal :
      FDist.tv (Pxy.bind (sameSampleKernel DA φ ψ)) Target ≤ α) :
    Embedding Pxy Target (δ + α) := by
  refine Embedding.of_kernel (ofCorrProtocol P DA DB φ ψ) ?_
  have hcorr :=
    output_ofCorrProtocol_tv_sameSample_le Pxy P DA DB φ ψ
  have htri :=
    FDist.tv_triangle
      (output Pxy (ofCorrProtocol P DA DB φ ψ))
      (Pxy.bind (sameSampleKernel DA φ ψ))
      Target
  linarith

theorem corrProtocolOutputKernel_tv_sameSampleKernelRight_le
    (P : FDist.CorrProtocolApprox Ω Ds η)
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T)
    (xy : X × Y) :
    FDist.tv
        (corrProtocolOutputKernel P DA DB φ ψ xy)
        (sameSampleKernelRight DB φ ψ xy)
      ≤
        2 * FDist.tv (DA xy.1).val (DB xy.2).val + η := by
  classical
  let joint : FDist (((X × S) × (Y × T)) × ((X × S) × (Y × T))) :=
    P.ρ.map fun r =>
      let ωA := P.sample (DA xy.1) r
      let ωB := P.sample (DB xy.2) r
      (((xy.1, φ xy.1 ωA), (xy.2, ψ xy.2 ωB)),
        ((xy.1, φ xy.1 ωB), (xy.2, ψ xy.2 ωB)))
  have hleft :
      joint.map Prod.fst = corrProtocolOutputKernel P DA DB φ ψ xy := by
    unfold joint corrProtocolOutputKernel
    rw [FDist.map_map]
  have hright :
      joint.map Prod.snd = sameSampleKernelRight DB φ ψ xy := by
    unfold joint sameSampleKernelRight
    calc
      (P.ρ.map
          (fun r =>
            let ωA := P.sample (DA xy.1) r
            let ωB := P.sample (DB xy.2) r
            (((xy.1, φ xy.1 ωA), (xy.2, ψ xy.2 ωB)),
              ((xy.1, φ xy.1 ωB), (xy.2, ψ xy.2 ωB))))).map Prod.snd
          =
        P.ρ.map
          (fun r =>
            ((xy.1, φ xy.1 (P.sample (DB xy.2) r)),
              (xy.2, ψ xy.2 (P.sample (DB xy.2) r)))) := by
          rw [FDist.map_map]
      _ =
        (P.ρ.map (P.sample (DB xy.2))).map
          (fun ω => ((xy.1, φ xy.1 ω), (xy.2, ψ xy.2 ω))) := by
          rw [FDist.map_map]
      _ =
        (DB xy.2).val.map
          (fun ω => ((xy.1, φ xy.1 ω), (xy.2, ψ xy.2 ω))) := by
          rw [P.marginal (DB xy.2)]
  have htv :=
    FDist.tv_of_coupling_mismatch joint hleft hright
  have hbad :
      joint.prob (fun z => z.1 ≠ z.2) ≤
        P.ρ.prob
          (fun r => P.sample (DA xy.1) r ≠ P.sample (DB xy.2) r) := by
    unfold joint
    rw [FDist.prob_map_preimage]
    apply P.ρ.prob_mono
    intro r hneq
    by_contra hsame
    exact hneq (by simp [hsame])
  exact le_trans htv (le_trans hbad (P.mismatch (DA xy.1) (DB xy.2)))

/-- Bob-sample version of `output_ofCorrProtocol_tv_sameSample_le`: the same bound holds against
`Pxy.bind (sameSampleKernelRight DB φ ψ)`. -/
theorem output_ofCorrProtocol_tv_sameSampleRight_le
    (Pxy : FDist (X × Y))
    (P : FDist.CorrProtocolApprox Ω Ds η)
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T) :
    FDist.tv
        (output Pxy (ofCorrProtocol P DA DB φ ψ))
        (Pxy.bind (sameSampleKernelRight DB φ ψ))
      ≤
        ∑ xy, (Pxy.p xy : ℝ) *
          (2 * FDist.tv (DA xy.1).val (DB xy.2).val + η) := by
  rw [output_ofCorrProtocol]
  have hbind :=
    FDist.tv_bind_kernels_le_sum_tv
      Pxy
      (corrProtocolOutputKernel P DA DB φ ψ)
      (sameSampleKernelRight DB φ ψ)
  refine le_trans hbind ?_
  refine Finset.sum_le_sum ?_
  intro xy _hxy
  exact mul_le_mul_of_nonneg_left
    (corrProtocolOutputKernel_tv_sameSampleKernelRight_le P DA DB φ ψ xy)
    (NNReal.coe_nonneg _)

/-- Bob-reference version of `embedding_ofCorrProtocol_sameSample`. -/
def embedding_ofCorrProtocol_sameSampleRight
    (Pxy : FDist (X × Y))
    (P : FDist.CorrProtocolApprox Ω Ds η)
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T)
    (Target : FDist ((X × S) × (Y × T)))
    {δ α : ℝ}
    (hmismatch :
      (∑ xy, (Pxy.p xy : ℝ) *
        (2 * FDist.tv (DA xy.1).val (DB xy.2).val + η)) ≤ δ)
    (hideal :
      FDist.tv (Pxy.bind (sameSampleKernelRight DB φ ψ)) Target ≤ α) :
    Embedding Pxy Target (δ + α) := by
  refine Embedding.of_kernel (ofCorrProtocol P DA DB φ ψ) ?_
  have hcorr :=
    output_ofCorrProtocol_tv_sameSampleRight_le Pxy P DA DB φ ψ
  have htri :=
    FDist.tv_triangle
      (output Pxy (ofCorrProtocol P DA DB φ ψ))
      (Pxy.bind (sameSampleKernelRight DB φ ψ))
      Target
  linarith

end TvBound

universe uΩ uSeed

/-- Data for an embedding of `Target` from `Pxy` with error `ε` via correlated sampling: a finite
sample space `Ω`, a protocol `P` with error `η` on a family `Ds` of distributions over `Ω`,
Alice's and Bob's choices `DA`, `DB` from `Ds`, local answer functions `φ`, `ψ`, a bound `delta`
on the averaged mismatch cost, a bound `ideal` on the distance from the Alice-sample ideal output
to `Target`, and `delta + ideal ≤ ε`. -/
structure CorrLocalEmbeddingData
    (X Y S T : Type*)
    [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    [DecidableEq X] [DecidableEq Y]
    (Pxy : FDist (X × Y))
    (Target : FDist ((X × S) × (Y × T)))
    (ε : ℝ) where
  Ω : Type uΩ
  [fintypeΩ : Fintype Ω]
  [decEqΩ : DecidableEq Ω]
  Ds : Finset (FDist Ω)
  η : ℝ
  P : FDist.CorrProtocolApprox.{uΩ, uSeed} Ω Ds η
  DA : X → {D : FDist Ω // D ∈ Ds}
  DB : Y → {D : FDist Ω // D ∈ Ds}
  φ : X → Ω → S
  ψ : Y → Ω → T
  delta : ℝ
  ideal : ℝ
  mismatch_le :
    (∑ xy, (Pxy.p xy : ℝ) *
      (2 * FDist.tv (DA xy.1).val (DB xy.2).val + η)) ≤ delta
  ideal_le :
    FDist.tv (Pxy.bind (sameSampleKernel DA φ ψ)) Target ≤ ideal
  total_le : delta + ideal ≤ ε

/-- The same data as `CorrLocalEmbeddingData`, with the ideal kernel using Bob's sample
(`sameSampleKernelRight`) in the bound `ideal_le`. -/
structure CorrLocalEmbeddingDataRight
    (X Y S T : Type*)
    [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    [DecidableEq X] [DecidableEq Y]
    (Pxy : FDist (X × Y))
    (Target : FDist ((X × S) × (Y × T)))
    (ε : ℝ) where
  Ω : Type uΩ
  [fintypeΩ : Fintype Ω]
  [decEqΩ : DecidableEq Ω]
  Ds : Finset (FDist Ω)
  η : ℝ
  P : FDist.CorrProtocolApprox.{uΩ, uSeed} Ω Ds η
  DA : X → {D : FDist Ω // D ∈ Ds}
  DB : Y → {D : FDist Ω // D ∈ Ds}
  φ : X → Ω → S
  ψ : Y → Ω → T
  delta : ℝ
  ideal : ℝ
  mismatch_le :
    (∑ xy, (Pxy.p xy : ℝ) *
      (2 * FDist.tv (DA xy.1).val (DB xy.2).val + η)) ≤ delta
  ideal_le :
    FDist.tv (Pxy.bind (sameSampleKernelRight DB φ ψ)) Target ≤ ideal
  total_le : delta + ideal ≤ ε

namespace CorrLocalEmbeddingData

attribute [instance] CorrLocalEmbeddingData.fintypeΩ CorrLocalEmbeddingData.decEqΩ

variable {Pxy : FDist (X × Y)}
variable {Target : FDist ((X × S) × (Y × T))}
variable {ε : ℝ}

/-- The embedding of `Target` from `Pxy` with error `ε` given by correlated local data. -/
def toEmbedding [DecidableEq S] [DecidableEq T]
    (D : CorrLocalEmbeddingData X Y S T Pxy Target ε) :
    Embedding Pxy Target ε :=
  (embedding_ofCorrProtocol_sameSample
    Pxy D.P D.DA D.DB D.φ D.ψ Target D.mismatch_le D.ideal_le).weaken D.total_le

/-- The local kernel of `toEmbedding`, with its total-variation guarantee. -/
def toKernel [DecidableEq S] [DecidableEq T]
    (D : CorrLocalEmbeddingData X Y S T Pxy Target ε) :
    { K : LocalKernel X Y S T // FDist.tv (output Pxy K) Target ≤ ε } :=
  let E := D.toEmbedding
  ⟨E.K, E.close⟩

end CorrLocalEmbeddingData

namespace CorrLocalEmbeddingDataRight

attribute [instance] CorrLocalEmbeddingDataRight.fintypeΩ
  CorrLocalEmbeddingDataRight.decEqΩ

variable {Pxy : FDist (X × Y)}
variable {Target : FDist ((X × S) × (Y × T))}
variable {ε : ℝ}

/-- The embedding of `Target` from `Pxy` with error `ε` given by Bob-sample correlated local
data. -/
def toEmbedding [DecidableEq S] [DecidableEq T]
    (D : CorrLocalEmbeddingDataRight X Y S T Pxy Target ε) :
    Embedding Pxy Target ε :=
  (embedding_ofCorrProtocol_sameSampleRight
    Pxy D.P D.DA D.DB D.φ D.ψ Target D.mismatch_le D.ideal_le).weaken D.total_le

/-- The local kernel of `toEmbedding`, with its total-variation guarantee. -/
def toKernel [DecidableEq S] [DecidableEq T]
    (D : CorrLocalEmbeddingDataRight X Y S T Pxy Target ε) :
    { K : LocalKernel X Y S T // FDist.tv (output Pxy K) Target ≤ ε } :=
  let E := D.toEmbedding
  ⟨E.K, E.close⟩

end CorrLocalEmbeddingDataRight

end LocalKernel

end

end Games
