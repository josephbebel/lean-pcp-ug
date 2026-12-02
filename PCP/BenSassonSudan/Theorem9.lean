import PCP.BenSassonSudan.Theorem9.CnfEmbedding
import PCP.BenSassonSudan.Coloring.CSP

/-!
# Theorem 9: SAT to univariate algebraic CSP

The conference proof of Theorem 9 of Ben-Sasson–Sudan (*Simple PCPs with Poly-log Rate and
Query Complexity*) proceeds in two steps.

1. *Embed the CNF in a de Bruijn graph.*  Variables and clauses are mapped to
   distinct vertices of a wrapped de Bruijn graph and each clause-variable
   incidence is routed along a path; the paths are vertex disjoint, so
   each vertex carries at most one packet and can be given a single local
   three-color rule.  The output is a coloring instance whose legal colorings
   are exactly the satisfying assignments.  The paper labels this step a sketch
   and attributes it to Polishchuk–Spielman.
2. *Arithmetize.*  The de Bruijn graph is embedded in a field of characteristic
   two, and the coloring instance becomes a Definition 3 instance.

For step 2, `PCP.BenSassonSudan.Coloring.CSP` builds the Definition 3
instance and `deBruijnColoringCSP_accepts_iff` identifies its satisfiability
with legality of the coloring.  This file supplies the dictionary between Boolean colors and
the field elements `0, 1`, and composes the two constructions into
`exists_univariateAlgebraicCSP_of_cnf`.

Step 1 is `exists_faithfulCircuitColoringRule_of_cnf` from
`PCP.BenSassonSudan.Theorem9.CnfEmbedding`, whose CNF layout uses the Linial–Tarsi routing
bound.
-/

namespace PCP.BenSassonSudan

open Cslib.Logic.PL
section

noncomputable section

open scoped BigOperators

/-! ## The Boolean color alphabet inside the field -/

section BoolColors

variable {q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

/-- The two-element color alphabet `{0, 1}` of Theorem 9, realized inside the field
`AdjoinRoot q`. -/
def boolEmbedding (q : Polynomial (ZMod 2)) [Fact (Irreducible q)] :
    Bool → AdjoinRoot q
  | false => 0
  | true => 1

@[simp] theorem boolEmbedding_false : boolEmbedding q false = 0 := rfl

@[simp] theorem boolEmbedding_true : boolEmbedding q true = 1 := rfl

theorem boolEmbedding_mem (b : Bool) : boolEmbedding q b ∈ booleanColorSet q := by
  cases b <;> simp [boolEmbedding, booleanColorSet]

theorem boolEmbedding_injective : Function.Injective (boolEmbedding q) := by
  intro b b' h
  cases b <;> cases b' <;>
    first
      | rfl
      | exact absurd h zero_ne_one
      | exact absurd h one_ne_zero

theorem exists_bool_of_mem_booleanColorSet {x : AdjoinRoot q}
    (hx : x ∈ booleanColorSet q) : ∃ b : Bool, boolEmbedding q b = x := by
  rcases Finset.mem_insert.mp hx with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, (Finset.mem_singleton.mp h).symm⟩

/-- Coloring arguments transport along the color dictionary. -/
theorem vertexColoringArgs_boolEmbedding {V : Type*}
    (color : V → Bool) (n₀ n₁ : V → V) (v : V) (i : Fin 3) :
    vertexColoringArgs (fun w => boolEmbedding q (color w)) n₀ n₁ v i =
      boolEmbedding q (vertexColoringArgs color n₀ n₁ v i) := by
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun _ => rfl) j

/-- The field-valued local rule induced by a Boolean local rule: the three read
values must be color codes, and their decodings must be allowed. -/
def fieldRule {V : Type*} (q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    (allowedBool : V → (Fin 3 → Bool) → Prop) :
    V → (Fin 3 → AdjoinRoot q) → Prop :=
  fun v args => ∃ b : Fin 3 → Bool,
    (∀ i, args i = boolEmbedding q (b i)) ∧ allowedBool v b

/-- The color dictionary is a bijection between legal Boolean colorings and
legal field colorings of the induced rule `fieldRule`: a field coloring that satisfies
`fieldRule` and takes values in `booleanColorSet q` exists if and only if a Boolean coloring
satisfying `allowedBool` exists. -/
theorem exists_fieldColoring_iff {V : Type*}
    (allowedBool : V → (Fin 3 → Bool) → Prop) (n₀ n₁ : V → V) :
    (∃ color : V → AdjoinRoot q,
        (∀ v, fieldRule q allowedBool v (vertexColoringArgs color n₀ n₁ v)) ∧
        (∀ v i, vertexColoringArgs color n₀ n₁ v i ∈ booleanColorSet q)) ↔
      (∃ color : V → Bool,
        ∀ v, allowedBool v (vertexColoringArgs color n₀ n₁ v)) := by
  constructor
  · rintro ⟨color, hRule, hColor⟩
    have hmem : ∀ v, color v ∈ booleanColorSet q := by
      intro v
      simpa [vertexColoringArgs] using hColor v 0
    choose decode hdecode using fun v => exists_bool_of_mem_booleanColorSet (hmem v)
    refine ⟨decode, fun v => ?_⟩
    obtain ⟨b, hb, hallow⟩ := hRule v
    have hcolor : (fun w => boolEmbedding q (decode w)) = color := funext hdecode
    have hbeq : b = vertexColoringArgs decode n₀ n₁ v := by
      funext i
      apply boolEmbedding_injective (q := q)
      rw [← hb i, ← vertexColoringArgs_boolEmbedding, hcolor]
    rw [← hbeq]
    exact hallow
  · rintro ⟨color, hallow⟩
    refine ⟨fun w => boolEmbedding q (color w), fun v => ?_, fun v i => ?_⟩
    · refine ⟨vertexColoringArgs color n₀ n₁ v, fun i => ?_, hallow v⟩
      exact vertexColoringArgs_boolEmbedding color n₀ n₁ v i
    · rw [vertexColoringArgs_boolEmbedding]
      exact boolEmbedding_mem _

end BoolColors


/-- **Step 1 of Theorem 9: the de Bruijn coloring instance of a CNF.**  If
`cnfLayoutBound φ ≤ 2 ^ k` (enough word bits to host all variables and clauses) and
`5 * k < 2 ^ s - 1` (enough layers of the wrapped graph to route their incidences),
the CNF becomes a local three-color constraint
problem on the wrapped de Bruijn graph: there is a *placement* of the variables
at distinct vertices and a local rule at every vertex such that the legal
colorings are exactly the extensions of the satisfying assignments.

The statement is *variable-faithful*: it quantifies over every
assignment `α` and asks for a legal coloring carrying `α` on the variable
vertices.  The weaker "some legal coloring exists iff `φ` is satisfiable"
(`exists_deBruijnColoringRule_of_cnf` below, derived from this one) is provable
vacuously by taking `allowedBool v _ := φ.Satisfiable`, so on its own it would
construct nothing.  With the placement and the pointwise agreement in
place, no constant rule can work: a rule that admits all colorings admits one
for every `α`, so it can only prove the statement for a tautology.

The labelling is constructed in `PCP.BenSassonSudan.Theorem9.CnfEmbedding`
(`exists_faithfulCircuitColoringRule_of_cnf`) and this theorem is a direct instance of it: the
CNF is laid out as a circuit in the omega network of depth at most `5 * k`, whose routing
uses the Linial–Tarsi bound (`exists_deBruijnNetworkLayout_of_cnf`), and `exists_layeredRule`
reads that circuit as local rules on the wrapped graph.  The arithmetization of the
`allowedBool` predicate is in `PCP.BenSassonSudan.Coloring.CSP`.  The efficiency half of
Theorem 9 (construction time `n · poly(ℓ)`) is not expressed by any statement here.

Two features of the statement are forced (see the module docstring of
`PCP.BenSassonSudan.Theorem9.CnfEmbedding`).  The faithfulness range is `i ≤ φ.maxVar`:
`CNF.maxVar` is the largest variable index, so the range `i < φ.maxVar` would leave the
variable `φ.maxVar` unconstrained and make the statement false (for `φ = [[x₀]]` it would
reduce to `CNF.eval α φ = true ↔ ∃ legal coloring` for every `α`).  And the size hypothesis is
`cnfLayoutBound φ ≤ 2 ^ k` rather than `φ.maxVar + φ.length ≤ 2 ^ k`: clauses have unbounded
length, so the smaller bound leaves no room for the clause gates. -/
theorem exists_faithfulDeBruijnColoringRule_of_cnf
    (φ : CNF ℕ) (s k : ℕ) [NeZero k] [NeZero (2 ^ s - 1)]
    (hk : cnfLayoutBound φ ≤ 2 ^ k) (hm : 5 * k < 2 ^ s - 1) :
    ∃ (allowedBool : DeBruijnColoringVertex s k → (Fin 3 → Bool) → Prop)
      (place : ℕ → DeBruijnColoringVertex s k),
      Set.InjOn place {i | i ≤ φ.maxVar} ∧
      ∀ α : ℕ → Bool,
        (CNF.eval α φ = true ↔
          ∃ color : DeBruijnColoringVertex s k → Bool,
            (∀ v, allowedBool v (vertexColoringArgs color
              (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true) v)) ∧
            ∀ i, i ≤ φ.maxVar → color (place i) = α i) :=
  exists_faithfulCircuitColoringRule_of_cnf φ hk hm

/-- The bare existential form of step 1, as used by Theorem 9: some local rule on the wrapped
de Bruijn graph admits a legal coloring if and only if `φ` is satisfiable.  It is a
corollary of the variable-faithful statement above; on its own it would be
provable vacuously. -/
theorem exists_deBruijnColoringRule_of_cnf
    (φ : CNF ℕ) (s k : ℕ) [NeZero k] [NeZero (2 ^ s - 1)]
    (hk : cnfLayoutBound φ ≤ 2 ^ k) (hm : 5 * k < 2 ^ s - 1) :
    ∃ allowedBool : DeBruijnColoringVertex s k → (Fin 3 → Bool) → Prop,
      ((∃ color : DeBruijnColoringVertex s k → Bool,
          ∀ v, allowedBool v (vertexColoringArgs color
            (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true) v)) ↔
        φ.Satisfiable) := by
  obtain ⟨allowedBool, place, _, hiff⟩ :=
    exists_faithfulDeBruijnColoringRule_of_cnf φ s k hk hm
  refine ⟨allowedBool, ?_, ?_⟩
  · rintro ⟨color, hcolor⟩
    exact ⟨fun i => color (place i), (hiff _).mpr ⟨color, hcolor, fun _ _ => rfl⟩⟩
  · rintro ⟨α, hα⟩
    obtain ⟨color, hcolor, _⟩ := (hiff α).mp hα
    exact ⟨color, hcolor⟩

/-! ## Theorem 9 -/

/-- The number of vertices of the wrapped de Bruijn graph used by the
construction. -/
theorem card_deBruijnColoringVertex (s k : ℕ) :
    Fintype.card (DeBruijnColoringVertex s k) = 2 ^ k * (2 ^ s - 1) := by
  simp [DeBruijnColoringVertex, WrappedDeBruijnVertex]

theorem card_coloringCarrier_le {F V : Type*} [Field F] [DecidableEq F]
    [Fintype V] (embed : V → F) (ζ : F) :
    (coloringCarrier embed ζ).card ≤ 2 * Fintype.card V := by
  classical
  refine (Finset.card_union_le _ _).trans ?_
  have h₁ : (vertexCarrier embed).card ≤ Fintype.card V := by
    simpa [vertexCarrier, Finset.card_univ] using
      Finset.card_image_le (s := (Finset.univ : Finset V)) (f := embed)
  have h₂ : (translatedCarrier embed ζ).card ≤ Fintype.card V :=
    (Finset.card_image_le).trans h₁
  omega

/-- **Theorem 9** of Ben-Sasson–Sudan.  A CNF reduces to an instance of the
univariate algebraic CSP of Definition 3 over a field of characteristic two,
with index set of size at most twice the number `2 ^ k * (2 ^ s - 1)` of de Bruijn vertices.

The arithmetic half of the reduction (the affine query maps, both degree clauses,
and the equivalence between satisfying assignment polynomials and legal
colorings) is `deBruijnColoringCSP_accepts_iff`.  The combinatorial half is
`exists_deBruijnColoringRule_of_cnf`. -/
theorem exists_univariateAlgebraicCSP_of_cnf
    (φ : CNF ℕ) {s k : ℕ} {S q : Polynomial (ZMod 2)}
    [NeZero k] [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
    [Fintype (AdjoinRoot q)]
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + k + 1 < q.natDegree)
    (hk : cnfLayoutBound φ ≤ 2 ^ k) (hm : 5 * k < 2 ^ s - 1) :
    ∃ P : UnivariateAlgebraicCSP.{0} 10,
      P.H.card ≤ 2 * (2 ^ k * (2 ^ s - 1)) ∧ (P.Accepts ↔ φ.Satisfiable) := by
  obtain ⟨allowedBool, hiff⟩ :=
    exists_deBruijnColoringRule_of_cnf φ s k hk hm
  refine ⟨deBruijnColoringCSP (s := s) (k := k) S q
    (fieldRule q allowedBool), ?_, ?_⟩
  · rw [deBruijnColoringCSP_H]
    exact (card_coloringCarrier_le _ _).trans
      (by rw [card_deBruijnColoringVertex])
  · rw [deBruijnColoringCSP_accepts_iff hprimitive hs hq hqdeg]
    exact (exists_fieldColoring_iff allowedBool _ _).trans hiff

end

end
end PCP.BenSassonSudan
