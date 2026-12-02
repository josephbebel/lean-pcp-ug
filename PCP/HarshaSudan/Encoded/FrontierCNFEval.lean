import PCP.HarshaSudan.Encoded.FrontierCNFParser
import ForMathlib.Complexity.FiniteModify
import Mathlib.Data.Set.Finite.List

namespace PCP.HarshaSudan

/-- Enumerate all Boolean assignments by extending each smaller assignment
with either value for the new variable. -/
def threeSATAssignments : (n : ℕ) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (threeSATAssignments n).map (fun a => Fin.cases false a) ++
        (threeSATAssignments n).map (fun a => Fin.cases true a)

theorem mem_threeSATAssignments (n : ℕ) (a : Fin n → Bool) :
    a ∈ threeSATAssignments n := by
  induction n with
  | zero =>
      simp [threeSATAssignments]
      funext i
      exact i.elim0
  | succ n ih =>
      cases h : a 0 with
      | false =>
          have heq : a = Fin.cases false (fun i => a i.succ) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · exact h
            · intro j
              rfl
          rw [heq]
          simp [threeSATAssignments, ih]
      | true =>
          have heq : a = Fin.cases true (fun i => a i.succ) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · exact h
            · intro j
              rfl
          rw [heq]
          simp [threeSATAssignments, ih]

theorem threeSATAssignments_length (n : ℕ) :
    (threeSATAssignments n).length = 2 ^ n := by
  induction n with
  | zero => simp [threeSATAssignments]
  | succ n ih =>
      simp [threeSATAssignments, ih, pow_succ, mul_two]

open Cslib.Logic.PL

/-- Extend an assignment on the first `n` variables by setting every other variable to false. -/
def extendFiniteAssignment {n : ℕ} (a : Fin n → Bool) (v : ℕ) : Bool :=
  if h : v < n then a ⟨v, h⟩ else false

/-- Exhaustive evaluation of a Frontier CNF over natural-number variable indices. -/
def evalFrontierCNF (φ : CNF ℕ) : Bool :=
  let n := φ.vars.foldl max 0 + 1
  (threeSATAssignments n).any fun a => φ.eval (extendFiniteAssignment a)

theorem evalFrontierCNF_eq_true_iff (φ : CNF ℕ) :
    evalFrontierCNF φ = true ↔ φ.Satisfiable := by
  let n := φ.vars.foldl max 0 + 1
  change (threeSATAssignments n).any _ = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨extendFiniteAssignment a, ha⟩
  · rintro ⟨σ, hσ⟩
    let a : Fin n → Bool := fun i => σ i.val
    refine ⟨a, mem_threeSATAssignments n a, ?_⟩
    have hmax (xs : List ℕ) (seed v : ℕ) (hv : v ∈ xs) : v ≤ xs.foldl max seed := by
      induction xs generalizing seed with
      | nil => simp at hv
      | cons x xs ih =>
        rcases List.mem_cons.mp hv with h | hv
        · subst v
          have hseed (ys : List ℕ) (s : ℕ) : s ≤ ys.foldl max s := by
            induction ys generalizing s with
            | nil => exact le_rfl
            | cons y ys ih => exact (le_max_left s y).trans (ih (max s y))
          exact (le_max_right seed x).trans (hseed xs (max seed x))
        · exact ih (max seed x) hv
    rw [CNF.eval_congr (τ := σ) (φ := φ) (fun v hv => by
      have hlt : v < φ.vars.foldl max 0 + 1 := Nat.lt_succ_of_le (hmax φ.vars 0 v hv)
      simp only [extendFiniteAssignment, dite_eq_left hlt, a])]
    exact hσ

/-- Decide source words within a fixed size bound, rejecting words beyond the encoding cutoff. -/
def boundedEncodedDecision (N : ℕ) (z : List Bool) : List Bool :=
  [if z.length ≤ 14 * N ^ 2 ∧ frontierTotalSourceSize z ≤ N then
    evalFrontierCNF (frontierLayoutCNF z) else false]

theorem boundedEncodedDecision_eq_false_of_length_gt (N : ℕ) (z : List Bool)
    (hlong : 14 * N ^ 2 < z.length) : boundedEncodedDecision N z = [false] := by
  simp [boundedEncodedDecision, Nat.not_le_of_gt hlong]

theorem boundedEncodedDecision_getD (N : ℕ) (z : List Bool) :
    (boundedEncodedDecision N z).getD 0 false = true ↔ boundedEncodedDecision N z = [true] := by
  simp [boundedEncodedDecision]

theorem boundedEncodedDecision_frontier_iff (N : ℕ) (z : List Bool) :
    boundedEncodedDecision N z = [true] ↔
      (z.length ≤ 14 * N ^ 2 ∧ frontierTotalSourceSize z ≤ N) ∧
        z ∈ frontierThreeSATLanguage := by
  by_cases h : z.length ≤ 14 * N ^ 2 ∧ frontierTotalSourceSize z ≤ N <;>
    simp [boundedEncodedDecision, h, evalFrontierCNF_eq_true_iff, frontierThreeSATLanguage]

theorem frontierThreeSATLanguage_length_le {N : ℕ} {z : List Bool}
    (hs : frontierTotalSourceSize z ≤ N) (hm : z ∈ frontierThreeSATLanguage) :
    z.length ≤ 14 * N ^ 2 := by
  cases hp : frontierCNFParse z with
  | none =>
    obtain ⟨σ, hσ⟩ := hm
    cases hb : σ 0 <;>
      simp [frontierLayoutCNF, frontierLayoutClauses, hp, CNF.eval, Clause.eval, Literal.eval,
        hb] at hσ
  | some clauses =>
    obtain ⟨he, ht, h3⟩ := frontierCNFParse_token_spec hp
    let vars := (clauses.map (List.map Prod.snd)).flatten
    have hsize : vars.foldl max 0 + clauses.length + 2 ≤ N := by
      simpa only [frontierTotalSourceSize, frontierCNFSourceSize, hp, Option.map_some,
        Option.getD_some, frontierSourceSize, vars, List.length_map] using hs
    have hmax (xs : List ℕ) (seed v : ℕ) (hv : v ∈ xs) :
        v ≤ xs.foldl max seed := by
      have hseed (ys : List ℕ) (s : ℕ) : s ≤ ys.foldl max s := by
        induction ys generalizing s with
        | nil => exact le_rfl
        | cons y ys ih => exact (le_max_left s y).trans (ih (max s y))
      induction xs generalizing seed with
      | nil => simp at hv
      | cons x xs ih =>
        rcases List.mem_cons.mp hv with rfl | hv
        · exact (le_max_right seed v).trans (hseed xs _)
        · exact ih (max seed x) hv
    have hflat {α β : Type} (f : α → List β) (xs : List α) (b : ℕ)
        (h : ∀ x ∈ xs, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length * b := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
        have hx := h x (by simp)
        have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        omega
    have hclause (c : FrontierCNFClause) (hc : c ∈ clauses) :
        (c.flatMap frontierSignedLiteralTokens ++ [(true, false)]).length ≤ 3 * N + 1 := by
      have h := hflat frontierSignedLiteralTokens c N fun l hl => by
        have hm : l.2 ∈ vars := List.mem_flatten.mpr
          ⟨c.map Prod.snd, List.mem_map_of_mem hc, List.mem_map_of_mem hl⟩
        have hb := hmax vars 0 l.2 hm
        simp [frontierSignedLiteralTokens]
        omega
      rw [h3 c hc] at h
      simpa using Nat.add_le_add_right h 1
    have htokens := hflat (fun c => c.flatMap frontierSignedLiteralTokens ++ [(true, false)])
      clauses (3 * N + 1) hclause
    change (frontierClauseListTokens clauses).length ≤ _ at htokens
    rw [ht] at htokens
    simp only [frontierCNFTokens, List.length_map, List.length_range] at htokens
    have hm := Nat.mul_le_mul_right (3 * N + 1) (show clauses.length ≤ N by omega)
    have hl : z.length ≤ 2 * (N * (3 * N + 1)) := by omega
    exact hl.trans (by nlinarith)

theorem boundedEncodedDecision_eq_true_iff_frontier (N : ℕ) (z : List Bool) :
    boundedEncodedDecision N z = [true] ↔
      frontierTotalSourceSize z ≤ N ∧ z ∈ frontierThreeSATLanguage := by
  rw [boundedEncodedDecision_frontier_iff]
  exact ⟨fun h => ⟨h.1.2, h.2⟩,
    fun h => ⟨⟨frontierThreeSATLanguage_length_le h.1 h.2, h.1⟩, h.2⟩⟩

theorem boundedEncodedDecision_computableInPolyTime (N : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime (boundedEncodedDecision N)
      (Function.Embedding.refl _) (Function.Embedding.refl _) := by
  apply ForMathlib.computableInPolyTime_of_eqOn_compl_finite
    (List.finite_length_le Bool (14 * N ^ 2))
    (Turing.MultiTapeTM.ComputableInPolyTime.const [false])
  intro z hz
  exact boundedEncodedDecision_eq_false_of_length_gt N z (Nat.lt_of_not_ge hz)

end PCP.HarshaSudan
