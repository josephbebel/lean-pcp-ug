import Hardness.ThreeLin.Basic
import PCP.Max3Lin.UniformCover

/-!
# Equation lists from uniform MAX-3LIN covers

Enumerating an exact finite cover yields an ordinary 3LIN list. The list
retains multiplicity, and moving the three literal signs to the right-hand
side gives the same acceptance test for each assignment.
-/

namespace Hardness.ThreeLin

open PCP Probability

variable {Var : Type*} [Fintype Var] (I : WeightedMax3Lin Var)

/-- Number the variables and move the literal negations to the right-hand side. -/
def rawEqOfWeighted (number : Var → ℕ) (c : I.Constraint) : RawEq :=
  (number (I.lit₁ c).var, number (I.lit₂ c).var, number (I.lit₃ c).var,
    I.rhs c ^^ ((I.lit₁ c).neg ^^ ((I.lit₂ c).neg ^^ (I.lit₃ c).neg)))

theorem rawEqOfWeighted_sat_iff (number : Var → ℕ) (τ : ℕ → Bool) (c : I.Constraint) :
    RawThreeLin.Sat τ (rawEqOfWeighted I number c) = true ↔ I.bitAccepts (τ ∘ number) c := by
  let l₁ := I.lit₁ c
  let l₂ := I.lit₂ c
  let l₃ := I.lit₃ c
  let a := τ (number l₁.var)
  let b := τ (number l₂.var)
  let d := τ (number l₃.var)
  change ((a ^^ (b ^^ d)) == (I.rhs c ^^ (l₁.neg ^^ (l₂.neg ^^ l₃.neg)))) = true ↔
    (((a ^^ l₁.neg) ^^ (b ^^ l₂.neg)) ^^ (d ^^ l₃.neg)) = I.rhs c
  have h :
      (((a ^^ l₁.neg) ^^ (b ^^ l₂.neg)) ^^ (d ^^ l₃.neg)) =
        ((a ^^ (b ^^ d)) ^^ (l₁.neg ^^ (l₂.neg ^^ l₃.neg))) := by
    simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  rw [beq_iff_eq, h]
  have xor_iff : ∀ a b c : Bool, a = (c ^^ b) ↔ (a ^^ b) = c := by decide
  exact xor_iff _ _ _

variable (C : WeightedMax3Lin.UniformConstraintCover I) (number : Var → ℕ)

/-- Emit one equation per element of the cover, including repeated constraints. -/
noncomputable def rawOfUniformCover : RawThreeLin :=
  List.ofFn fun i =>
    rawEqOfWeighted I number (C.toConstraint ((Fintype.equivFin C.Cover).symm i))

theorem length_rawOfUniformCover :
    (rawOfUniformCover I C number).length = Fintype.card C.Cover :=
  List.length_ofFn

/-- The equation list preserves the value of every assignment. -/
theorem rawOfUniformCover_satFrac (τ : ℕ → Bool) :
    (rawOfUniformCover I C number).satFrac τ = I.bitSatProb (τ ∘ number) := by
  classical
  rw [← C.toUniform_bitSatProb_eq]
  unfold WeightedMax3Lin.bitSatProb WeightedMax3Lin.UniformConstraintCover.toUniform
  rw [FDist.uniform_prob_eq_average_indicator, RawThreeLin.satFrac,
    length_rawOfUniformCover, rawOfUniformCover, List.countP_ofFn]
  congr 1
  rw [Finset.natCast_card_filter]
  change _ = ∑ c : C.Cover, if I.bitAccepts (τ ∘ number) (C.toConstraint c) then (1 : ℝ) else 0
  rw [← (Fintype.equivFin C.Cover).symm.sum_comp
    (fun c => if I.bitAccepts (τ ∘ number) (C.toConstraint c) then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact if_congr (rawEqOfWeighted_sat_iff I number τ _) rfl rfl

/-- An injective numbering preserves the optimum and allows an optimal assignment
to be read back on the original variables. -/
theorem rawOfUniformCover_opt (hnumber : Function.Injective number) :
    (∀ τ, (rawOfUniformCover I C number).satFrac τ ≤ I.bitValue) ∧
      ∃ τ, (rawOfUniformCover I C number).satFrac τ = I.bitValue := by
  classical
  constructor
  · intro τ
    rw [rawOfUniformCover_satFrac]
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨τ ∘ number, Finset.mem_univ _, rfl⟩)
  · have hmem := Finset.max'_mem
      ((Finset.univ : Finset (Var → Bool)).image I.bitSatProb)
      (by rw [Finset.image_nonempty]; exact Finset.univ_nonempty)
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
    refine ⟨Function.extend number x (fun _ => false), ?_⟩
    rw [rawOfUniformCover_satFrac]
    have hext : Function.extend number x (fun _ => false) ∘ number = x :=
      funext (hnumber.extend_apply x (fun _ => false))
    rw [hext]
    exact hx

end Hardness.ThreeLin
