import Mathlib.Data.Fintype.Pi
import Probability.FDist.TotalVariation.DataProcessing
import Probability.FDist.TotalVariation.Triangle
import Probability.FDist.TotalVariation.Zero

/-!
# Finite local embeddings

A local kernel is a finite probability distribution over pairs of deterministic local maps
(Alice's `X → S`, Bob's `Y → T`), i.e. a shared-randomness local protocol.  An embedding of a
target distribution on transcripts `(X × S) × (Y × T)` from a question distribution on `X × Y` is
a local kernel whose output is within a given total-variation distance of the target.  This file
defines both, and proves how embeddings behave under changing the source, the target and the
error, and under local post-processing.
-/

namespace Games
open Probability

noncomputable section

/-- A shared-randomness local kernel: a finite distribution over pairs `(f, g)` of deterministic
local maps `f : X → S`, `g : Y → T`. -/
abbrev LocalKernel (X Y S T : Type*)
    [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    [DecidableEq X] [DecidableEq Y] :=
  FDist ((X → S) × (Y → T))

namespace LocalKernel

variable {X Y S T S' T' : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype T] [Fintype S'] [Fintype T']
variable [DecidableEq X] [DecidableEq Y]

/-- The transcript distribution of `K` on questions `Pxy`: draw `(x, y)` from `Pxy` and `(f, g)`
from `K`, and output `((x, f x), (y, g y))`. -/
def output
    (Pxy : FDist (X × Y)) (K : LocalKernel X Y S T) :
    FDist ((X × S) × (Y × T)) :=
  Pxy.bind fun xy =>
    K.map fun fg => ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2))

/-- The local kernel that applies `φ` to Alice's output and `ψ` to Bob's output of `K`. -/
def postprocess
    (K : LocalKernel X Y S T) (φ : S → S') (ψ : T → T') :
    LocalKernel X Y S' T' :=
  K.map fun fg => (fun x => φ (fg.1 x), fun y => ψ (fg.2 y))

/-- The local kernel concentrated on the deterministic pair `(sa, sb)`. -/
def deterministic (sa : X → S) (sb : Y → T) : LocalKernel X Y S T :=
  FDist.pure (sa, sb)

theorem output_postprocess
    (Pxy : FDist (X × Y)) (K : LocalKernel X Y S T)
    (φ : S → S') (ψ : T → T') :
    output Pxy (K.postprocess φ ψ) =
      (output Pxy K).map
        (fun z => ((z.1.1, φ z.1.2), (z.2.1, ψ z.2.2))) := by
  classical
  unfold output postprocess
  rw [FDist.map_bind]
  congr
  funext xy
  rw [FDist.map_map, FDist.map_map]

theorem output_map_questions
    (Pxy : FDist (X × Y)) (K : LocalKernel X Y S T) :
    (output Pxy K).map (fun z => (z.1.1, z.2.1)) = Pxy := by
  classical
  unfold output
  rw [FDist.map_bind]
  calc
    Pxy.bind
        (fun xy =>
          (K.map fun fg => ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2))).map
            (fun z => (z.1.1, z.2.1)))
        =
      Pxy.bind (fun xy => FDist.pure xy) := by
        congr
        funext xy
        rw [FDist.map_map]
        have hfun :
            (fun fg : (X → S) × (Y → T) =>
                (((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2)).1.1,
                  ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2)).2.1)) =
              fun _ => xy := by
          funext fg
          rfl
        rw [hfun, FDist.map_const]
    _ = Pxy := by
        rw [FDist.bind_pure]

/-- The output of a deterministic local kernel is the pushforward of the question distribution by
the corresponding deterministic transcript map. -/
theorem output_deterministic
    (Pxy : FDist (X × Y)) (sa : X → S) (sb : Y → T) :
    output Pxy (deterministic sa sb) =
      Pxy.map fun xy => ((xy.1, sa xy.1), (xy.2, sb xy.2)) := by
  classical
  unfold output deterministic
  have hkernel :
      (fun xy : X × Y =>
        (FDist.pure (sa, sb)).map
          (fun fg : (X → S) × (Y → T) =>
            ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2)))) =
        fun xy : X × Y => FDist.pure ((xy.1, sa xy.1), (xy.2, sb xy.2)) := by
    funext xy
    rw [FDist.map_pure]
  rw [hkernel]
  exact FDist.bind_pure_comp Pxy _

/-- Running the same local kernel over nearby question distributions changes the output
distribution by at most the question total variation. -/
theorem output_tv_le
    (Pxy Pxy' : FDist (X × Y)) (K : LocalKernel X Y S T) :
    FDist.tv (output Pxy K) (output Pxy' K) ≤ FDist.tv Pxy Pxy' := by
  let κ : X × Y → FDist ((X × S) × (Y × T)) := fun xy =>
    K.map fun fg => ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2))
  change FDist.tv (Pxy.bind κ) (Pxy'.bind κ) ≤ FDist.tv Pxy Pxy'
  exact FDist.tv_bind_le Pxy Pxy' κ

/-- For a fixed question source, changing the shared-randomness local kernel changes the output
distribution by at most the total variation distance between the kernels. -/
theorem output_kernel_tv_le
    (Pxy : FDist (X × Y)) (K K' : LocalKernel X Y S T) :
    FDist.tv (output Pxy K) (output Pxy K') ≤ FDist.tv K K' := by
  let κ : X × Y → FDist ((X × S) × (Y × T)) := fun xy =>
    K.map fun fg => ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2))
  let κ' : X × Y → FDist ((X × S) × (Y × T)) := fun xy =>
    K'.map fun fg => ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2))
  change FDist.tv (Pxy.bind κ) (Pxy.bind κ') ≤ FDist.tv K K'
  have hbind := FDist.tv_bind_kernels_le_sum_tv Pxy κ κ'
  have hsum :
      (∑ xy, (Pxy.p xy : ℝ) * FDist.tv (κ xy) (κ' xy)) ≤
        ∑ xy, (Pxy.p xy : ℝ) * FDist.tv K K' := by
    refine Finset.sum_le_sum ?_
    intro xy _hxy
    exact mul_le_mul_of_nonneg_left
      (FDist.tv_map_le K K' fun fg => ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2)))
      (NNReal.coe_nonneg _)
  calc
    FDist.tv (Pxy.bind κ) (Pxy.bind κ')
        ≤ ∑ xy, (Pxy.p xy : ℝ) * FDist.tv (κ xy) (κ' xy) := hbind
    _ ≤ ∑ xy, (Pxy.p xy : ℝ) * FDist.tv K K' := hsum
    _ = FDist.tv K K' := by
        rw [← Finset.sum_mul]
        have hmass : (∑ xy, (Pxy.p xy : ℝ)) = 1 := by
          exact_mod_cast Pxy.mass_one
        simp [hmass]

end LocalKernel

/-- An embedding of `Target` from the question distribution `Pxy` with error `ε`: a local kernel
`K` whose transcript distribution `output Pxy K` is within total variation `ε` of `Target`. -/
structure Embedding
    {X Y S T : Type*}
    [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    [DecidableEq X] [DecidableEq Y]
    (Pxy : FDist (X × Y))
    (Target : FDist ((X × S) × (Y × T)))
    (ε : ℝ) where
  K : LocalKernel X Y S T
  close : FDist.tv (LocalKernel.output Pxy K) Target ≤ ε

namespace Embedding

variable {X Y S T : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
variable [DecidableEq X] [DecidableEq Y]
variable {Pxy : FDist (X × Y)}
variable {Target : FDist ((X × S) × (Y × T))}
variable {ε : ℝ}

/-- Build an embedding from an explicit local kernel and a TV estimate. -/
def of_kernel
    (K : LocalKernel X Y S T)
    (hclose : FDist.tv (LocalKernel.output Pxy K) Target ≤ ε) :
    Embedding Pxy Target ε :=
  { K := K
    close := hclose }

/-- Every local kernel embeds its own output distribution exactly. -/
def exact (K : LocalKernel X Y S T) :
    Embedding Pxy (LocalKernel.output Pxy K) 0 :=
  { K := K
    close := by simp }

/-- Deterministic local strategies give exact embeddings of their transcript distribution. -/
def deterministic
    (Pxy : FDist (X × Y)) (sa : X → S) (sb : Y → T) :
    Embedding Pxy
      (Pxy.map fun xy => ((xy.1, sa xy.1), (xy.2, sb xy.2))) 0 :=
  { K := LocalKernel.deterministic sa sb
    close := by
      rw [LocalKernel.output_deterministic]
      simp }

/-- An embedding remains valid after weakening its error parameter. -/
def weaken {ε' : ℝ} (h : Embedding Pxy Target ε) (hle : ε ≤ ε') :
    Embedding Pxy Target ε' :=
  { K := h.K
    close := le_trans h.close hle }

/-- If the target distribution is changed by TV distance at most `δ`, the embedding error
increases additively. -/
def changeTarget
    {Target' : FDist ((X × S) × (Y × T))} {δ : ℝ}
    (h : Embedding Pxy Target ε)
    (hTarget : FDist.tv Target Target' ≤ δ) :
    Embedding Pxy Target' (ε + δ) :=
  { K := h.K
    close := by
      exact le_trans
        (FDist.tv_triangle (LocalKernel.output Pxy h.K) Target Target')
        (add_le_add h.close hTarget) }

/-- If the base question distribution is changed by TV distance at most `δ`, an embedding remains
valid with `δ` added to the error. -/
def changeSource
    {Pxy' : FDist (X × Y)} {δ : ℝ}
    (h : Embedding Pxy Target ε)
    (hSource : FDist.tv Pxy' Pxy ≤ δ) :
    Embedding Pxy' Target (δ + ε) :=
  { K := h.K
    close := by
      exact le_trans
        (FDist.tv_triangle (LocalKernel.output Pxy' h.K)
          (LocalKernel.output Pxy h.K) Target)
        (add_le_add
          (le_trans (LocalKernel.output_tv_le Pxy' Pxy h.K) hSource)
          h.close) }

/-- Embedded and target probabilities of every event differ by at most the embedding error. -/
theorem abs_prob_sub_le
    (h : Embedding Pxy Target ε)
    (E : ((X × S) × (Y × T)) → Prop) [DecidablePred E] :
    |(LocalKernel.output Pxy h.K).prob E - Target.prob E| ≤ ε :=
  le_trans (FDist.abs_prob_sub_le_tv (LocalKernel.output Pxy h.K) Target E) h.close

theorem prob_sub_le
    (h : Embedding Pxy Target ε)
    (E : ((X × S) × (Y × T)) → Prop) [DecidablePred E] :
    (LocalKernel.output Pxy h.K).prob E - Target.prob E ≤ ε :=
  le_trans (le_abs_self _) (h.abs_prob_sub_le E)

theorem target_prob_sub_le
    (h : Embedding Pxy Target ε)
    (E : ((X × S) × (Y × T)) → Prop) [DecidablePred E] :
    Target.prob E - (LocalKernel.output Pxy h.K).prob E ≤ ε := by
  have hbound := h.abs_prob_sub_le E
  rw [abs_sub_comm] at hbound
  exact le_trans (le_abs_self _) hbound

theorem question_marginal_tv_le
    (h : Embedding Pxy Target ε) :
    FDist.tv Pxy (Target.map fun z => (z.1.1, z.2.1)) ≤ ε := by
  have hmap :=
    FDist.tv_map_le (LocalKernel.output Pxy h.K) Target
      (fun z => (z.1.1, z.2.1))
  rw [LocalKernel.output_map_questions] at hmap
  exact le_trans hmap h.close

theorem target_question_marginal_tv_le
    (h : Embedding Pxy Target ε) :
    FDist.tv (Target.map fun z => (z.1.1, z.2.1)) Pxy ≤ ε := by
  rw [FDist.tv_comm]
  exact h.question_marginal_tv_le

variable {S' T' : Type*}
variable [Fintype S'] [Fintype T']

/-- Local post-processing preserves embeddings, with the same TV error. -/
def postprocess
    (h : Embedding Pxy Target ε) (φ : S → S') (ψ : T → T') :
    Embedding Pxy
      (Target.map fun z => ((z.1.1, φ z.1.2), (z.2.1, ψ z.2.2))) ε :=
  { K := LocalKernel.postprocess h.K φ ψ
    close := by
      rw [LocalKernel.output_postprocess]
      exact le_trans
        (FDist.tv_map_le (LocalKernel.output Pxy h.K) Target
          (fun z => ((z.1.1, φ z.1.2), (z.2.1, ψ z.2.2))))
        h.close }

end Embedding

end

end Games
