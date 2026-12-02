import PCP.Verifier.ThreeSAT
import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
import CslibFrontier.Logics.Propositional.CNF.Compact

/-!
# Padding 3SAT instances to an exact size

`padThreeSAT` pads a 3SAT instance to a prescribed size `threeSATSize` by adding unused
variables, keeping every clause; restricting and extending assignments shows that this preserves
satisfiability. Consequently every NP language has a polynomial-time reduction to 3SAT whose instances can
be padded to a size polynomial in the input length (`np_reduction_uniformSize`).
-/

namespace PCP.DHK
section
open Games

/-- Pad a 3SAT instance to exact size `N ≥ threeSATSize φ` by adding unused variables; every
original clause is kept. -/
def padThreeSAT (φ : ThreeSAT) (N : ℕ) (hsize : threeSATSize φ ≤ N) : SizedThreeSAT N :=
  let hvars : φ.numVars ≤ N - φ.clauses.length := by
    unfold threeSATSize at hsize
    omega
  let liftLiteral : Literal φ.numVars → Literal (N - φ.clauses.length) :=
    fun l => ⟨Fin.castLE hvars l.var, l.polarity⟩
  let liftClause : Clause φ.numVars → Clause (N - φ.clauses.length) :=
    fun c => ⟨liftLiteral c.lit1, liftLiteral c.lit2, liftLiteral c.lit3⟩
  ⟨{ numVars := N - φ.clauses.length
     clauses := φ.clauses.map liftClause
     clauses_nonempty := by
       intro h
       exact φ.clauses_nonempty (List.map_eq_nil_iff.mp h) }, by
    simp only [threeSATSize, List.length_map]
    unfold threeSATSize at hsize
    omega⟩

/-- Padding with unused variables preserves satisfiability: the padded instance is satisfiable
if and only if `φ` is.  Assignments are restricted to, and extended from, the original
variables. -/
theorem padThreeSAT_satisfiable_iff (φ : ThreeSAT) (N : ℕ) (hsize : threeSATSize φ ≤ N) :
    sizedThreeSATSatisfiable (padThreeSAT φ N hsize) ↔ ThreeSAT.IsSatisfiable φ := by
  let hvars : φ.numVars ≤ N - φ.clauses.length := by
    unfold threeSATSize at hsize
    omega
  simp only [sizedThreeSATSatisfiable, padThreeSAT, ThreeSAT.IsSatisfiable,
    ThreeSAT.Assignment]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a (Fin.castLE hvars i), ?_⟩
    intro c hc
    exact ha _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · rintro ⟨a, ha⟩
    let b : Fin (N - φ.clauses.length) → Bool :=
      fun i => if hi : i.val < φ.numVars then a ⟨i.val, hi⟩ else false
    have hb (i : Fin φ.numVars) : b (Fin.castLE hvars i) = a i := by
      simp [b, i.isLt]
    refine ⟨b, ?_⟩
    intro lifted hlifted
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hlifted
    rw [← he]
    have h := ha c hc
    change (if c.lit1.polarity then b (Fin.castLE hvars c.lit1.var)
        else !b (Fin.castLE hvars c.lit1.var)) = true ∨
      (if c.lit2.polarity then b (Fin.castLE hvars c.lit2.var)
        else !b (Fin.castLE hvars c.lit2.var)) = true ∨
      (if c.lit3.polarity then b (Fin.castLE hvars c.lit3.var)
        else !b (Fin.castLE hvars c.lit3.var)) = true
    simp only [hb]
    exact h

open Cslib.Logic.PL in
/-- Translate a Frontier CNF to the DHK representation using compact variable indices.
The extra variable permits a tautological clause even for a formula with no variables. -/
def threeSATOfCNF (φ : CNF ℕ) : ThreeSAT :=
  let lit (l : Cslib.Logic.PL.Literal ℕ) : Games.Literal (φ.vars.length + 1) :=
    ⟨⟨l.1 % (φ.vars.length + 1), Nat.mod_lt _ (by omega)⟩, l.2⟩
  { numVars := φ.vars.length + 1
    clauses := ⟨⟨0, true⟩, ⟨0, false⟩, ⟨0, true⟩⟩ :: φ.compact.map
      (fun c => ⟨lit (c[0]?.getD (0, true)), lit (c[1]?.getD (0, true)),
        lit (c[2]?.getD (0, true))⟩)
    clauses_nonempty := by simp }

open Cslib.Logic.PL in
theorem threeSATOfCNF_satisfiable_iff (φ : CNF ℕ)
    (h3 : ∀ c ∈ φ, c.length = 3) :
    ThreeSAT.IsSatisfiable (threeSATOfCNF φ) ↔ φ.Satisfiable := by
  rw [← CNF.satisfiable_compact φ]
  let n := φ.vars.length + 1
  let lit (l : Cslib.Logic.PL.Literal ℕ) : Games.Literal n :=
    ⟨⟨l.1 % n, Nat.mod_lt _ (by dsimp [n]; omega)⟩, l.2⟩
  let clause (c : Cslib.Logic.PL.Clause ℕ) : Games.Clause n :=
    ⟨lit (c[0]?.getD (0, true)), lit (c[1]?.getD (0, true)), lit (c[2]?.getD (0, true))⟩
  let tautology : Games.Clause n := ⟨⟨0, true⟩, ⟨0, false⟩, ⟨0, true⟩⟩
  let extend (a : Fin n → Bool) (v : ℕ) := a ⟨v % n, Nat.mod_lt _ (by dsimp [n]; omega)⟩
  have hclause (a : Fin n → Bool) (c : Cslib.Logic.PL.Clause ℕ) (hc : c ∈ φ.compact) :
      ThreeSAT.satisfiesClause (φ := threeSATOfCNF φ) a (clause c) ↔
        c.eval (extend a) = true := by
    have hlen : c.length = 3 := by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      rw [Cslib.Logic.PL.Clause.length_relabel]
      exact h3 d hd
    rcases c with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, rest⟩⟩⟩
    all_goals simp only [List.length_nil, List.length_cons] at hlen
    all_goals try omega
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    subst rest
    rcases a₁ with ⟨v₁, b₁⟩
    rcases a₂ with ⟨v₂, b₂⟩
    rcases a₃ with ⟨v₃, b₃⟩
    cases b₁ <;> cases b₂ <;> cases b₃ <;>
      simp [ThreeSAT.satisfiesClause, ThreeSAT.evalLiteral, clause, lit, extend]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨extend a, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    exact (hclause a c hc).mp (ha _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
  · rintro ⟨σ, hσ⟩
    let a : Fin n → Bool := fun i => σ i.val
    refine ⟨a, ?_⟩
    intro c hc
    change c ∈ tautology :: φ.compact.map clause at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [ThreeSAT.satisfiesClause, ThreeSAT.evalLiteral, tautology]
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      apply (hclause a d hd).mpr
      obtain ⟨l, hl, hval⟩ := (Cslib.Logic.PL.Clause.eval_eq_true_iff _ _).mp
        ((CNF.eval_eq_true_iff _ _).mp hσ d hd)
      have hv : l.1 < φ.vars.length :=
        CNF.mem_vars_compact_lt φ (CNF.mem_vars.mpr ⟨d, hd, l.2, hl⟩)
      exact (Cslib.Logic.PL.Clause.eval_eq_true_iff _ _).mpr
        ⟨l, hl, by simpa [extend, a, n, Nat.mod_eq_of_lt (hv.trans (Nat.lt_succ_self _))] using hval⟩

open Cslib.Logic.PL in
/-- Reject non-exact formulas, including malformed outputs on negative inputs. -/
def checkedThreeSATOfCNF (φ : CNF ℕ) : ThreeSAT :=
  if ∀ c ∈ φ, c.length = 3 then threeSATOfCNF φ else
    { numVars := 1
      clauses := [⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩,
        ⟨⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩⟩]
      clauses_nonempty := by simp }

open Cslib Cslib.Complexity Cslib.Logic.PL in
/-- Every Frontier NP problem reduces to a 3SAT instance that can be padded to a polynomial
in the length of the encoded input, preserving satisfiability. -/
theorem np_reduction_uniformSize {α : Type} (enc : α ↪ List Bool)
    (L : Set α) (hL : L ∈ NP enc) :
    ∃ (f : α → CNF ℕ) (p : Polynomial ℕ)
      (hsize : ∀ x, threeSATSize (checkedThreeSATOfCNF (f x)) ≤ p.eval (enc x).length),
      Turing.MultiTapeTM.ComputableInPolyTime f enc encCNF ∧ ∀ x,
        (x ∈ L ↔ sizedThreeSATSatisfiable
          (padThreeSAT (checkedThreeSATOfCNF (f x)) (p.eval (enc x).length) (hsize x))) := by
  obtain ⟨f, hf, hcorrect⟩ := ExactThreeSAT_npHard enc L hL
  obtain ⟨c, d, hpoly⟩ := hf.polyBounded_length.exists_le
  let p : Polynomial ℕ := Polynomial.C (2 * c) * (Polynomial.X + 1)^d + Polynomial.C 3
  have hsize (x : α) : threeSATSize (checkedThreeSATOfCNF (f x)) ≤ p.eval (enc x).length := by
    have hv := SAT.length_vars_le (f x)
    have hc : (f x).length ≤ (encCNF (f x)).length :=
      Turing.MultiTapeTM.length_le_length_encList _ (f x)
    have hlen := hpoly x
    unfold checkedThreeSATOfCNF
    split <;> simp only [threeSATSize, threeSATOfCNF, List.length_cons, List.length_nil, List.length_map,
      CNF.length_compact, p, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    all_goals rw [Nat.mul_assoc]; omega
  refine ⟨f, p, hsize, hf, fun x => ?_⟩
  rw [padThreeSAT_satisfiable_iff]
  constructor
  · intro hx
    have h := (hcorrect x).mp hx
    rw [checkedThreeSATOfCNF, ite_eq_left h.1]
    exact (threeSATOfCNF_satisfiable_iff _ h.1).mpr h.2
  · intro hx
    apply (hcorrect x).mpr
    by_cases h3 : ∀ c ∈ f x, c.length = 3
    · rw [checkedThreeSATOfCNF, ite_eq_left h3] at hx
      exact ⟨h3, (threeSATOfCNF_satisfiable_iff _ h3).mp hx⟩
    · rw [checkedThreeSATOfCNF, ite_eq_right h3] at hx
      obtain ⟨a, ha⟩ := hx
      have hp := ha _ (List.mem_cons_self)
      have hn := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      change a 0 = true ∨ a 0 = true ∨ a 0 = true at hp
      change (!a 0) = true ∨ (!a 0) = true ∨ (!a 0) = true at hn
      cases a 0 <;> simp_all

end
end PCP.DHK
