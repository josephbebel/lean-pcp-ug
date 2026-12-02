import Games.LabelCover.ThreeSATReduction
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic

/-!
# 3SAT instances of a given input size

The PCP theorems of this library use 3SAT as the concrete Boolean-formula language and index
verifier and reduction families by input size.  This file defines the input size of a formula
(`threeSATSize`, variables plus clauses), the type `SizedThreeSAT n` of formulas of size exactly
`n`, and shows that this type is finite by an explicit equivalence with a sigma type of clause
vectors.
-/

namespace PCP
section
open Games

/-- Finite enumeration of literals over `n` variables. -/
instance literalFintype (n : ℕ) : Fintype (Literal n) :=
  Fintype.ofEquiv (Fin n × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun l => (l.var, l.polarity)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Finite enumeration of three-literal clauses over `n` variables. -/
instance clauseFintype (n : ℕ) : Fintype (Clause n) :=
  Fintype.ofEquiv (Literal n × Literal n × Literal n)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun c => (c.lit1, c.lit2, c.lit3)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Input size of a `ThreeSAT` formula: number of variables plus number of clauses. -/
def threeSATSize (φ : ThreeSAT) : ℕ :=
  φ.numVars + φ.clauses.length

/-- 3SAT instances of exact size `n`. -/
abbrev SizedThreeSAT (n : ℕ) :=
  {φ : ThreeSAT // threeSATSize φ = n}

/-- Satisfiability predicate on sized 3SAT instances. -/
def sizedThreeSATSatisfiable {n : ℕ} (φ : SizedThreeSAT n) : Prop :=
  ThreeSAT.IsSatisfiable φ.1

/-- A manifestly finite model for exact-size 3SAT instances: choose the number
of variables `v ≤ n`, then a vector of exactly `n - v` clauses, with the same
nonempty-clause condition as `ThreeSAT`. -/
abbrev SizedThreeSATModel (n : ℕ) :=
  Σ v : Fin (n + 1), {clauses : List.Vector (Clause v.1) (n - v.1) // clauses.toList ≠ []}

namespace SizedThreeSAT

/-- Convert the finite model back to the `SizedThreeSAT` subtype. -/
def ofModel {n : ℕ} (x : SizedThreeSATModel n) : SizedThreeSAT n :=
  ⟨{ numVars := x.1.1
     clauses := x.2.1.toList
     clauses_nonempty := x.2.2 },
    by
      have hv : x.1.1 ≤ n := Nat.lt_succ_iff.mp x.1.2
      simp [threeSATSize, List.Vector.toList, Nat.add_sub_of_le hv]⟩

/-- Convert an exact-size 3SAT instance to the finite model. -/
def toModel {n : ℕ} (φ : SizedThreeSAT n) : SizedThreeSATModel n :=
  ⟨⟨φ.1.numVars, by
      have hsize := φ.2
      simp [threeSATSize] at hsize
      omega⟩,
    ⟨⟨φ.1.clauses, by
        have hsize := φ.2
        simp [threeSATSize] at hsize
        change φ.1.clauses.length = n - φ.1.numVars
        omega⟩,
      φ.1.clauses_nonempty⟩⟩

/-- Exact-size 3SAT formulas are equivalent to the manifest finite model above. -/
def equivModel (n : ℕ) : SizedThreeSAT n ≃ SizedThreeSATModel n where
  toFun := toModel
  invFun := ofModel
  left_inv := by
    rintro ⟨⟨numVars, clauses, hne⟩, hsize⟩
    apply Subtype.ext
    simp [toModel, ofModel]
  right_inv := by
    rintro ⟨⟨v, hv⟩, ⟨⟨clauses, hlen⟩, hne⟩⟩
    simp [toModel, ofModel]

end SizedThreeSAT

noncomputable instance sizedThreeSATDecidableEq (n : ℕ) : DecidableEq (SizedThreeSAT n) :=
  Classical.decEq _

/-- There are finitely many 3SAT formulas of each input size. -/
instance sizedThreeSATFintype (n : ℕ) : Fintype (SizedThreeSAT n) :=
  Fintype.ofEquiv (SizedThreeSATModel n) (SizedThreeSAT.equivModel n).symm

end
end PCP
