import PCP.MRTwoQuery.Encoded.WalkBound
import CslibFrontier.Computability.Complexity.Classes.PCP

/-!
# Frontier verifier repetition by visits

The repeated verifier reads the same proof at every visited tape and accepts when
every visit accepts. The number of visits can be fixed or computed from the source length.
-/

namespace PCP.MRTwoQuery
/-- In a concatenation of rows of width `w`, the slice of width `w` at offset `j·w` is row `j`. -/
theorem fixedRows_read {α : Type} {n w : ℕ} (rows : Fin n → List α)
    (hlen : ∀ j, (rows j).length=w) (j : Fin n) :
    (((List.ofFn rows).flatten).drop (j.val*w)).take w=rows j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.val_zero,Nat.zero_mul,List.drop_zero,List.ofFn_succ,List.flatten_cons]
      rw [← hlen 0,List.take_left]
    · simp only [Fin.val_succ,Nat.add_mul,Nat.one_mul,List.ofFn_succ,List.flatten_cons]
      have hle : (rows 0).length ≤ j.val*w+w := by rw [hlen]; omega
      rw [List.drop_append,List.drop_eq_nil_of_le hle,hlen 0,List.nil_append]
      simp only [Nat.add_sub_cancel]
      exact ih (fun i => rows i.succ) (fun i => hlen i.succ) j
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Repeat a Frontier verifier on several visits, reading each row from the same proof. -/
theorem exists_frontier_visit_repetition (V : Cslib.Complexity.PCPVerifier (List Bool))
    (hV : V.PolyTime encBits) (width : ℕ)
    (hsize : ∀ p, (V.queries p).length = width)
    (r : ℕ → ℕ) (hr : ComputableInPolyTime r encUnary encUnary)
    (visits : ℕ) (visit : Fin visits → List Bool × List Bool → List Bool)
    (hvisit : ∀ j, ComputableInPolyTime (visit j) (encPair encBits encBits) encBits) :
    ∃ W : Cslib.Complexity.PCPVerifier (List Bool),
      W.PolyTime encBits ∧ W.coins = (fun source => r source.length) ∧
      ∀ source tape,
        W.queries (source,tape) =
          (List.ofFn fun j => V.queries (source, visit j (source,tape))).flatten ∧
        (W.queries (source,tape)).length = visits * width ∧
        ∀ proof, W.accepts source proof tape = true ↔
          ∀ j, V.accepts source proof (visit j (source,tape)) = true := by
  let row := fun j (p : List Bool × List Bool) => V.queries (p.1, visit j p)
  let test := fun j (p : (List Bool × List Bool) × List Bool) =>
    V.verdict ((p.1.1, visit j p.1), (p.2.drop (j.val * width)).take width)
  let W : Cslib.Complexity.PCPVerifier (List Bool) :=
    ⟨fun source => r source.length, fun p => (List.ofFn fun j => row j p).flatten,
      fun p => (List.ofFn fun j => test j p).all id⟩
  have hcat (n : ℕ) (f : Fin n → List Bool × List Bool → List ℕ)
      (hf : ∀ j, ComputableInPolyTime (f j) (encPair encBits encBits) (encList encNat)) :
      ComputableInPolyTime (fun p => (List.ofFn fun j => f j p).flatten)
        (encPair encBits encBits) (encList encNat) := by
    induction n with
    | zero => simpa only [List.ofFn_zero, List.flatten_nil] using (const ([] : List ℕ))
    | succ n ih =>
      simpa only [List.ofFn_succ, List.flatten_cons] using
        listAppend' (hf 0) (ih (fun j => f j.succ) (fun j => hf j.succ))
  have hall (n : ℕ) (f : Fin n → (List Bool × List Bool) × List Bool → Bool)
      (hf : ∀ j, ComputableInPolyTime (f j) (encPair (encPair encBits encBits) encBits) encBool) :
      ComputableInPolyTime (fun p => (List.ofFn fun j => f j p).all id)
        (encPair (encPair encBits encBits) encBits) encBool := by
    induction n with
    | zero => simpa only [List.ofFn_zero, List.all_nil] using (const true)
    | succ n ih =>
      simpa only [List.ofFn_succ, List.all_cons, id_eq] using
        bool_and' (hf 0) (ih (fun j => f j.succ) (fun j => hf j.succ))
  have htest (j : Fin visits) :
      ComputableInPolyTime (test j) (encPair (encPair encBits encBits) encBits) encBool := by
    have hp := fst (encPair encBits encBits) encBits
    have ha := snd (encPair encBits encBits) encBits
    exact hV.verdict.comp ((((fst encBits encBits).prod (hvisit j)).comp hp).prod
      (bitsTakeWithInput (bitsDropWithInput ha (const (j.val*width))) (const width)))
  refine ⟨W, ⟨unary_to_binary.comp (hr.comp length_bits), hcat visits row (fun j =>
    hV.queries.comp ((fst encBits encBits).prod (hvisit j))), hall visits test htest⟩, rfl, ?_⟩
  intro source tape
  refine ⟨rfl, ?_, ?_⟩
  · simp only [W,row,List.length_flatten,List.map_ofFn,Function.comp_def,hsize,
      List.ofFn_const,List.sum_replicate,Nat.nsmul_eq_mul]
  · intro proof
    have hreads :
        Cslib.Complexity.PCPVerifier.answers proof (W.queries (source,tape)) =
        (List.ofFn fun j => Cslib.Complexity.PCPVerifier.answers proof (row j (source,tape))).flatten := by
      simp only [Cslib.Complexity.PCPVerifier.answers,W,List.map_flatten,List.map_ofFn,Function.comp_def]
    simp only [Cslib.Complexity.PCPVerifier.accepts,hreads,W,List.all_eq_true,List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff, id_eq]
    apply forall_congr'
    intro j
    simp only [test]
    rw [fixedRows_read _ (fun i => by simp only [Cslib.Complexity.PCPVerifier.answers,
      List.length_map,row,hsize]) j]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Repeat the same proof at a number of visits supplied by the source length. -/
theorem exists_frontier_runtime_visit_repetition (V : Cslib.Complexity.PCPVerifier (List Bool))
    (hV : V.PolyTime encBits) (width : ℕ) (hsize : ∀ p, (V.queries p).length = width)
    (r visits : ℕ → ℕ) (hr : ComputableInPolyTime r encUnary encUnary)
    (hvisits : ComputableInPolyTime visits encUnary encUnary)
    (visit : (List Bool × List Bool) × ℕ → List Bool)
    (hvisit : ComputableInPolyTime visit (encPair (encPair encBits encBits) encUnary) encBits) :
    ∃ W : Cslib.Complexity.PCPVerifier (List Bool),
      W.PolyTime encBits ∧ W.coins = (fun source => r source.length) ∧
      ∀ source tape,
        W.queries (source, tape) =
          (List.ofFn fun j : Fin (visits source.length) => V.queries (source, visit ((source,tape),j.val))).flatten ∧
        (W.queries (source, tape)).length = visits source.length * width ∧
        ∀ proof, W.accepts source proof tape = true ↔
          ∀ j : Fin (visits source.length), V.accepts source proof (visit ((source,tape),j.val)) = true := by
  let row := fun (p : List Bool × List Bool) (j : ℕ) => V.queries (p.1, visit (p,j))
  let test := fun (p : (List Bool × List Bool) × List Bool) (j : ℕ) =>
    V.verdict ((p.1.1, visit (p.1,j)), (p.2.drop (j * width)).take width)
  let W : Cslib.Complexity.PCPVerifier (List Bool) :=
    ⟨fun source => r source.length, fun p => (List.range (visits p.1.length)).flatMap (row p),
      fun p => (List.range (visits p.1.1.length)).all (test p)⟩
  let data := encPair encBits encBits
  let answers := encPair data encBits
  have hcount := hvisits.comp (length_bits.comp (fst encBits encBits))
  have hrow := hV.queries.comp ((fst encBits encBits).comp (fst data encUnary) |>.prod hvisit)
  have hpar := fst answers encUnary
  have hi := snd answers encUnary
  have hp := hpar.fst'
  have htest : ComputableInPolyTime (fun p : ((List Bool × List Bool) × List Bool) × ℕ => test p.1 p.2)
      (encPair answers encUnary) encBool := by
    exact hV.verdict.comp ((hp.fst'.prod (hvisit.comp (hp.prod hi))).prod
      (bitsTakeWithInput (bitsDropWithInput hpar.snd' (unary_mul' hi (const width))) (const width)))
  refine ⟨W, ⟨unary_to_binary.comp (hr.comp length_bits),
    flatMapWithInput (unary_range' hcount) hrow,
    allWith htest id' (unary_range' (hcount.comp (fst data encBits)))⟩, rfl, ?_⟩
  have hmap {α : Type} (n : ℕ) (f : ℕ → α) :
      (List.range n).map f = List.ofFn (fun j : Fin n => f j.val) := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  intro source tape
  have hq : W.queries (source,tape) =
      (List.ofFn fun j : Fin (visits source.length) => row (source,tape) j.val).flatten := by
    change ((List.range (visits source.length)).flatMap (row (source,tape))) = _
    rw [List.flatMap_def, hmap]
  refine ⟨hq, ?_, ?_⟩
  · simp only [hq, row, List.length_flatten, List.map_ofFn, Function.comp_def, hsize,
      List.ofFn_const, List.sum_replicate_nat]
  · intro proof
    have hreads :
        Cslib.Complexity.PCPVerifier.answers proof (W.queries (source,tape)) =
        (List.ofFn fun j : Fin (visits source.length) =>
          Cslib.Complexity.PCPVerifier.answers proof (row (source,tape) j.val)).flatten := by
      simp only [Cslib.Complexity.PCPVerifier.answers, hq, List.map_flatten,
        List.map_ofFn, Function.comp_def]
    simp only [Cslib.Complexity.PCPVerifier.accepts, hreads]
    change (List.range (visits source.length)).all _ = true ↔ _
    simp only [List.all_eq_true, List.mem_range]
    have hrowLength (i : Fin (visits source.length)) :
        (Cslib.Complexity.PCPVerifier.answers proof (row (source,tape) i.val)).length = width := by
      simp only [Cslib.Complexity.PCPVerifier.answers, List.length_map, row, hsize]
    constructor
    · intro hall j
      have h := hall j.val j.isLt
      dsimp only [test] at h
      rw [fixedRows_read _ hrowLength j] at h
      exact h
    · intro hall j hj
      let i : Fin (visits source.length) := ⟨j, hj⟩
      have h := hall i
      dsimp only [test]
      rw [show j = i.val from rfl, fixedRows_read _ hrowLength i]
      exact h

end PCP.MRTwoQuery
