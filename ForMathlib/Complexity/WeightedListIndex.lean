import ForMathlib.Combinatorics.WeightedListIndex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Frontier certificates for weighted lookup

The machine folds over the original list, carrying an index and an
optional selected entry. Its size bound uses the encoded entries of the list.
-/

namespace ForMathlib

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {A X : Type} {input : X ↪ List Bool} {encA : A ↪ List Bool}

theorem weightedIndexStep_computableInPolyTime {weight : X × A → ℕ}
    (hweight : ComputableInPolyTime weight (encPair input encA) encUnary) :
    ComputableInPolyTime
      (fun p : (X × (ℕ × Option A)) × A =>
        weightedIndexStep (fun a => weight (p.1.1, a)) p.1.2 p.2)
      (encPair (encPair input (encPair encUnary (encOption encA))) encA)
      (encPair encUnary (encOption encA)) := by
  let stateEnc := encPair encUnary (encOption encA)
  have hfirst := fst (encPair input stateEnc) encA
  have hstate := hfirst.snd'
  have hentry := snd (encPair input stateEnc) encA
  have hrank := (fst encUnary (encOption encA)).comp hstate
  have hselected := (snd encUnary (encOption encA)).comp hstate
  have hmass := hweight.comp (hfirst.fst'.prod hentry)
  have h := (optionIsSome hselected).ite hstate
    ((unary_lt' hrank hmass).ite
      (hrank.prod ((optionSome encA).comp hentry))
      ((unary_sub' hrank hmass).prod (const none)))
  simpa only [weightedIndexStep, Function.comp_apply, decide_eq_true_eq] using h

/-- Look up a weighted index using a polynomial-time fold over the input entries. -/
theorem weightedListGet?_computableInPolyTime
    {entries : X → List A} {weight : X × A → ℕ} {index : X → ℕ}
    (hentries : ComputableInPolyTime entries input (encList encA))
    (hweight : ComputableInPolyTime weight (encPair input encA) encUnary)
    (hindex : ComputableInPolyTime index input encUnary) :
    ComputableInPolyTime (fun x => weightedListGet? (fun a => weight (x, a)) (entries x) (index x))
      input (encOption encA) := by
  let stateEnc := encPair encUnary (encOption encA)
  have hfold := foldlWithInput_of_bounded_growth (encA := encA) (encL := encList encA)
    (encB := stateEnc) (list := entries) (step := fun x => weightedIndexStep (fun a => weight (x, a)))
    (hindex.prod (const none))
    ⟨hentries, weightedIndexStep_computableInPolyTime hweight, inferInstance, inferInstance⟩
    (growth := fun x => (encList encA (entries x)).length + 1)
    ⟨hentries.polyBounded_length.add (.const 1), by
      intro x state a ha
      have hsize := length_le_encList_of_mem encA ha
      rcases state with ⟨i, result⟩
      cases result with
      | some b => simp [stateEnc, weightedIndexStep]
      | none =>
        by_cases hi : i < weight (x, a)
        · simp [stateEnc, weightedIndexStep, hi, encUnary_apply]
          omega
        · simp [stateEnc, weightedIndexStep, hi, encUnary_apply]
          omega⟩
  simpa only [Function.comp_def, foldl_weightedIndexStep_result] using
    (snd encUnary (encOption encA)).comp hfold

/-- Add a list of unary naturals, keeping a unary accumulator. -/
theorem unary_list_sum_computableInPolyTime :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hq := fst (encPair (encList encUnary) encUnary) encUnary
  have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (par := fun l : List ℕ => l) (list := fun l => l)
    (step := fun _ s a => s + a) id' id' (const 0) (unary_add' hq.snd' (snd _ _))
    (growth := fun l => (encList encUnary l).length) .self
    (fun l s a ha => by
      have hsize := length_le_encList_of_mem encUnary ha
      simp only [encUnary_apply, List.length_replicate] at hsize ⊢
      exact Nat.add_le_add_left hsize s)
  simpa only [← List.sum_eq_foldl_nat] using h

end ForMathlib
