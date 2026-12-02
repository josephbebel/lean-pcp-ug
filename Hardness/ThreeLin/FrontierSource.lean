import Hardness.ThreeLin.Basic
import CslibFrontier.Logics.Propositional.CSP.Boolean
import CslibFrontier.Logics.Propositional.CSP.UnsatVal
import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

/-! Translate Frontier parity constraints into the raw input of the 3-Lin regularizer. -/

namespace Hardness.ThreeLin

open Cslib.Logic.PL

/-- Read the three ordered variables and the parity bit of a constraint. -/
def rawEqOfConstraint (c : Constraint Bool ℕ) : RawEq :=
  (c.scope[0]?.getD 0, c.scope[1]?.getD 0, c.scope[2]?.getD 0, c.rel)

theorem rawEqOfConstraint_sat (c : Constraint Bool ℕ) (h : c.scope.length = 3)
    (σ : ℕ → Bool) :
    RawThreeLin.Sat σ (rawEqOfConstraint c) = c.eval CSP.paritySem σ := by
  obtain ⟨rel, scope⟩ := c
  rcases scope with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at h
  all_goals try omega
  have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
  subst rest
  simp [rawEqOfConstraint, RawThreeLin.Sat, Constraint.eval, CSP.paritySem_three] <;>
    cases σ x <;> cases σ y <;> cases σ z <;> rfl

/-- On a nonempty exact-arity-three system, the translation preserves the satisfaction fraction
of every assignment. -/
theorem rawOfCSP_satFrac (F : CSP Bool ℕ) (hne : F ≠ [])
    (h3 : ∀ c ∈ F, c.scope.length = 3) (σ : ℕ → Bool) :
    RawThreeLin.satFrac (F.map rawEqOfConstraint) σ =
      1 - (F.countP (fun c => !c.eval CSP.paritySem σ) : ℝ) / F.length := by
  have hcount :
      (F.map rawEqOfConstraint).countP (RawThreeLin.Sat σ) =
        F.countP (fun c => c.eval CSP.paritySem σ) := by
    rw [List.countP_map]
    apply List.countP_congr
    intro c hc
    rw [Function.comp_apply, rawEqOfConstraint_sat c (h3 c hc) σ]
  have hsum := List.length_eq_countP_add_countP
    (fun c => c.eval CSP.paritySem σ) (l := F)
  have hlen : (0 : ℝ) < F.length := by exact_mod_cast List.length_pos_of_ne_nil hne
  have hsum' := congrArg (fun k : ℕ => (k : ℝ)) hsum
  simp only [Nat.cast_add] at hsum'
  have hnot (b : Bool) : decide (b ≠ true) = !b := by cases b <;> decide
  simp only [hnot] at hsum'
  rw [RawThreeLin.satFrac, List.length_map, hcount, eq_sub_iff_add_eq, ← add_div, ← hsum']
  exact div_self hlen.ne'

/-- Preserve the optimum of a parity system. The empty Frontier system has value one,
so it becomes one satisfiable equation on three distinct variables. -/
def rawOfCSP (F : CSP Bool ℕ) : RawThreeLin :=
  if F.isEmpty then [(0, 1, 2, false)] else F.map rawEqOfConstraint

theorem empty_parity_unsatVal : CSP.unsatVal CSP.paritySem ([] : CSP Bool ℕ) = 0 :=
  le_antisymm (by simpa using CSP.unsatVal_le CSP.paritySem [] (fun _ : ℕ => false))
    (CSP.unsatVal_nonneg CSP.paritySem [])

theorem rawOfCSP_value_le (F : CSP Bool ℕ) (h3 : ∀ c ∈ F, c.scope.length = 3)
    (σ : ℕ → Bool) :
    (rawOfCSP F).satFrac σ ≤ 1 - F.unsatVal CSP.paritySem := by
  by_cases h : F = []
  · subst F
    rw [empty_parity_unsatVal, sub_zero]
    exact RawThreeLin.satFrac_le_one _ _
  · rw [show rawOfCSP F = F.map rawEqOfConstraint by simp [rawOfCSP, h],
      rawOfCSP_satFrac F h h3]
    exact sub_le_sub_left (CSP.unsatVal_le CSP.paritySem F σ) _

theorem rawOfCSP_exists_value_eq (F : CSP Bool ℕ) (h3 : ∀ c ∈ F, c.scope.length = 3) :
    ∃ σ : ℕ → Bool, (rawOfCSP F).satFrac σ = 1 - F.unsatVal CSP.paritySem := by
  by_cases h : F = []
  · subst F
    refine ⟨fun _ => false, ?_⟩
    simp [rawOfCSP, RawThreeLin.satFrac, RawThreeLin.Sat, empty_parity_unsatVal]
  · obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem F
    refine ⟨σ, ?_⟩
    rw [show rawOfCSP F = F.map rawEqOfConstraint by simp [rawOfCSP, h],
      rawOfCSP_satFrac F h h3, hσ]

theorem rawOfCSP_yes_iff (F : CSP Bool ℕ) (h3 : ∀ c ∈ F, c.scope.length = 3) (ε : ℝ) :
    (rawOfCSP F).Yes ε ↔ 1 - ε ≤ 1 - F.unsatVal CSP.paritySem := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact hσ.trans (rawOfCSP_value_le F h3 σ)
  · intro h
    obtain ⟨σ, hσ⟩ := rawOfCSP_exists_value_eq F h3
    exact ⟨σ, hσ.symm ▸ h⟩

theorem rawOfCSP_no_iff (F : CSP Bool ℕ) (h3 : ∀ c ∈ F, c.scope.length = 3) (s : ℝ) :
    (rawOfCSP F).No s ↔ 1 - F.unsatVal CSP.paritySem ≤ s := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := rawOfCSP_exists_value_eq F h3
    exact hσ ▸ h σ
  · intro h σ
    exact (rawOfCSP_value_le F h3 σ).trans h

/-- Number variables by their first occurrence before writing unary indices. -/
def compactParity (F : CSP Bool ℕ) : CSP Bool ℕ :=
  F.relabel F.vars.idxOf

theorem compactParity_var_lt (F : CSP Bool ℕ) {v : ℕ}
    (hv : v ∈ (compactParity F).vars) : v < F.vars.length := by
  rw [compactParity, CSP.vars_relabel] at hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact List.idxOf_lt_length_of_mem hw

theorem compactParity_unsatVal (F : CSP Bool ℕ) :
    (compactParity F).unsatVal CSP.paritySem = F.unsatVal CSP.paritySem := by
  have hcount (σ : ℕ → Bool) :
      ((compactParity F).countP (fun c => !c.eval CSP.paritySem σ) : ℝ) /
          (compactParity F).length =
        (F.countP (fun c => !c.eval CSP.paritySem (σ ∘ F.vars.idxOf)) : ℝ) / F.length := by
    simp [compactParity, CSP.relabel, List.countP_map, Function.comp_def, Constraint.eval_relabel]
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem F
    let τ (i : ℕ) := σ (F.vars[i]?.getD 0)
    have heq :
        F.countP (fun c => !c.eval CSP.paritySem (τ ∘ F.vars.idxOf)) =
          F.countP (fun c => !c.eval CSP.paritySem σ) := by
      apply List.countP_congr
      intro c hc
      rw [Constraint.eval_congr (τ := σ)]
      intro v hv
      have hm : v ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, hv⟩
      simp [τ, Function.comp_apply, List.getElem?_idxOf, hm]
    have hle := CSP.unsatVal_le CSP.paritySem (compactParity F) τ
    rwa [hcount, heq, hσ] at hle
  · obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem (compactParity F)
    rw [← hσ, hcount]
    exact CSP.unsatVal_le CSP.paritySem F _

open Cslib.Complexity Turing.MultiTapeTM in
/-- Compile dense renumbering directly from Frontier's binary CSP encoding. Each first-occurrence
index is produced in unary by the bounded list lookup. -/
theorem compactParity_computableInPolyTime :
    ComputableInPolyTime compactParity (encCSP encBool encNat) (encCSP encBool encUnary) := by
  let input := encCSP encBool encNat
  let constraint := encConstraint encBool encNat
  let context := encPair input constraint
  let item := encPair context encNat
  have hc := ComputableInPolyTime.snd input constraint
  have hnames := (Cslib.Complexity.CSP.computableInPolyTime_vars encBool encNat).comp
    (ComputableInPolyTime.fst input constraint)
  have hpos : ComputableInPolyTime
      (fun p : (CSP Bool ℕ × Constraint Bool ℕ) × ℕ => p.1.1.vars.idxOf p.2)
      item encUnary :=
    (ComputableInPolyTime.idxOf encNat).comp
      ((hnames.comp (ComputableInPolyTime.fst context encNat)).prod
        (ComputableInPolyTime.snd context encNat))
  have hscope := encConstraint_scope_polyTime hc
  have hscope' := ComputableInPolyTime.mapWithInput
    (f := fun p v => (p : CSP Bool ℕ × Constraint Bool ℕ).1.vars.idxOf v) hscope hpos
  have hrel := encConstraint_rel_polyTime hc
  have hconstraint : ComputableInPolyTime
      (fun p : CSP Bool ℕ × Constraint Bool ℕ => p.2.relabel p.1.vars.idxOf)
      context (encConstraint encBool encUnary) :=
    (hrel.prod hscope').of_enc_eq (fun _ => rfl)
  exact ComputableInPolyTime.mapWithInput
    (f := fun F c => c.relabel (F : CSP Bool ℕ).vars.idxOf)
    (ComputableInPolyTime.id' (encIn := input)) hconstraint

open Cslib.Complexity Turing.MultiTapeTM in
/-- Compile the compacted parity system into the regularizer's existing raw bit format. -/
theorem compactParity_rawBits_computableInPolyTime :
    ComputableInPolyTime (fun F => (rawOfCSP (compactParity F)).encode)
      (encCSP encBool encNat) encBits := by
  let encEq := encPair encUnary (encPair encUnary (encPair encUnary encBool))
  have hEq : ComputableInPolyTime rawEqOfConstraint (encConstraint encBool encUnary) encEq := by
    unfold rawEqOfConstraint encEq
    fun_prop
  have hraw : ComputableInPolyTime rawOfCSP (encCSP encBool encUnary) (encList encEq) := by
    unfold rawOfCSP
    fun_prop
  exact RawThreeLin.encode_computableInPolyTime.comp (hraw.comp compactParity_computableInPolyTime)

open Cslib.Complexity in
/-- Raw 3-Lin with completeness `1 - δ` and soundness `s`. -/
def rawThreeLinGap (δ s : ℝ) (hgap : s < 1 - δ) : PromiseProblem RawThreeLin where
  yes := {J | J.Yes δ}
  no := {J | J.No s}
  disjoint := Set.disjoint_left.mpr fun _ ⟨σ, hσ⟩ hno => (not_le_of_gt hgap) (hσ.trans (hno σ))

open Cslib.Complexity Turing.MultiTapeTM in
/-- Translate a parity-gap promise to the raw inputs accepted by the regularizer. -/
theorem rawThreeLinGap_reduces {δ s : ℝ} (hgap : s < 1 - δ)
    (source : PromiseProblem (CSP Bool ℕ))
    (hyes : ∀ F ∈ source.yes, (∀ c ∈ F, c.scope.length = 3) ∧
      1 - δ ≤ 1 - F.unsatVal CSP.paritySem)
    (hno : ∀ F ∈ source.no, (∀ c ∈ F, c.scope.length = 3) ∧
      1 - F.unsatVal CSP.paritySem ≤ s) :
    PromiseProblem.PolyTimeReducible (encCSP encBool encNat) rawEncoding.embedding
      source (rawThreeLinGap δ s hgap) := by
  have harity (F : CSP Bool ℕ) (hF : ∀ c ∈ F, c.scope.length = 3) :
      ∀ c ∈ compactParity F, c.scope.length = 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    simpa [Constraint.relabel] using hF d hd
  refine ⟨fun F => rawOfCSP (compactParity F),
    compactParity_rawBits_computableInPolyTime.of_enc_eq (fun _ => rfl), ?_, ?_⟩
  · intro F hF
    obtain ⟨h3, hv⟩ := hyes F hF
    exact (rawOfCSP_yes_iff _ (harity F h3) δ).mpr
      (by rw [compactParity_unsatVal]; exact hv)
  · intro F hF
    obtain ⟨h3, hv⟩ := hno F hF
    exact (rawOfCSP_no_iff _ (harity F h3) s).mpr
      (by rw [compactParity_unsatVal]; exact hv)

end Hardness.ThreeLin
