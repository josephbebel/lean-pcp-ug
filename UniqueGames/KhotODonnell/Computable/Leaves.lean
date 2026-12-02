import UniqueGames.DKKMS.Weighted.Bundled
import UniqueGames.DKKMS.Weighted.Encoding
import UniqueGames.KhotODonnell.Computable.Blowup
import UniqueGames.KhotODonnell.Construction.NegProbOp

/-!
# Decidability and finite indexing for the Khot–O'Donnell construction

The explicit Max-Cut-Gain instance `koNegProbOpDef` uses three classical choices: a decision of
whether the input game is a unique game, decidable equality on the duplicated right vertices,
and an indexing of the Khot–O'Donnell vertex type by `Fin _`.  This module supplies explicit
replacements for all three.

| operation | implementation |
|---|---|
| Decide uniqueness from decidable constraints | `decidableIsUniqueGame`, `isUniqueGameB` |
| Decide equality on `(dupOuter G m).V` | `dupOuterDecidableEq` |
| Index `KOVertex (dupOuter G m)` | `koVertexEquivFin`, `koVertexEquivFinOfV` |

## Deciding `IsUniqueGame`

`UniqueGames.DKKMS.WeightedBundledGame.IsUniqueGame G` is `G.game.IsDTo1 1`, i.e.

```
∀ e ∈ G.game.edges, ∃ f : Fin G.sA → Fin G.sB,
  (∀ σ σ', G.game.accepts e σ σ' ↔ f σ = σ') ∧ ∀ σ', Nat.card {σ // f σ = σ'} = 1
```

Every quantifier ranges over a `Fintype` or a `Finset`, so the only obstruction is the constraint
relation itself: `WeightedGame.accepts` is a `Prop`-valued field, an arbitrary relation with no
decidability attached, so `IsUniqueGame` is not decidable for an arbitrary
`WeightedBundledGame` (a `WeightedGame` may carry, say, `accepts e σ σ' := RiemannHypothesis`).
It is decidable as soon as the constraints are: `decidableIsUniqueGame` takes
`[∀ e σ σ', Decidable (G.game.accepts e σ σ')]` and nothing else.

The fibre clause is phrased with `Nat.card`, which takes no `Fintype` argument and is
noncomputable; `decidableNatCardFiberEq` decides it through `Fintype.card` (which is computable)
via `Nat.card_eq_fintype_card`.

On the finitely presented games `UniqueGames.DKKMS.MultWeightedGame` encoded by the
polynomial-time reduction, whose constraints are a `Bool` table, the hypothesis holds
(`decidableAcceptsToWeighted`).  A `WeightedBundledGame` has a real-valued `weight` field, so
`MultWeightedGame.toWeighted` is `noncomputable` and nothing mentioning it can be evaluated.
`isUniqueGameB` is therefore the executable form: a `Bool` computed from the presentation alone,
proved to decide `toWeighted.IsUniqueGame` by `isUniqueGameB_iff`.

## `DecidableEq (dupOuter G m).V`

`dupOuter G m` has `V := G.V × Fin m`, so product decidable equality supplies
`dupOuterDecidableEq` when equality on `G.V` is decidable. The operator's
pushforward definition takes this instance as a parameter.
`koOperator_congr_decidableEq`, using subsingleton uniqueness of `DecidableEq`,
shows that the explicit instance and the classical instance `KoDefScope.dupOuterDecidableEq`
give equal operators.

## Indexing `KOVertex (dupOuter G m)`

`KOVertex G = G.V × Ω (Fin R)` and `Ω (Fin R) = Fin R → Bool`, so the duplicated vertex type is
`(G.V × Fin m) × (Fin R → Bool)`.  `koVertexEquivFinOfV` assembles the indexing from an indexing of
`G.V` using only `finProdFinEquiv`, `finCongr` and `ComputableBlowup.bitsEquivFin`; it has exactly
the shape `α ≃ Fin (Fintype.card α)` of `Fintype.equivFin`, so it can replace it (and serve as
`ComputableBlowup.transportGraphOfEquiv`'s parameter `e`).  `koVertexEquivFin` is the indexing
`(Fin nB × Fin m) × (Fin R → Bool) ≃ Fin (nB * m * 2 ^ R)`.

## Evaluation checks

The `#guard` examples evaluate the decision and indexing operations.
-/

namespace UniqueGames.KhotODonnell.ComputableLeaves

open scoped BigOperators

/-! ## Deciding `IsUniqueGame` -/

/-- The fibre clause of `IsDTo1` is phrased with `Nat.card`, which carries no `Fintype` argument.
It is decidable because it agrees with `Fintype.card`. -/
instance decidableNatCardFiberEq {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (y : β) (d : ℕ) : Decidable (Nat.card {x : α // f x = y} = d) :=
  decidable_of_iff (Fintype.card {x : α // f x = y} = d) (by rw [Nat.card_eq_fintype_card])

/-- The `d`-to-`1` predicate of a bundled weighted game is decidable once the constraint
relation is.  Everything else ranges over a `Finset` or a `Fintype`, the existential included: it
is over the finite function type `Fin sA → Fin sB`. -/
instance decidableIsDTo1 (G : DKKMS.WeightedBundledGame) (d : ℕ)
    [∀ (e : Fin G.nE) (σ : Fin G.sA) (σ' : Fin G.sB), Decidable (G.game.accepts e σ σ')] :
    Decidable (G.IsDTo1 d) :=
  decidable_of_iff
    (∀ e ∈ G.game.edges, ∃ f : Fin G.sA → Fin G.sB,
        (∀ σ σ', G.game.accepts e σ σ' ↔ f σ = σ') ∧
          ∀ σ', Nat.card {σ : Fin G.sA // f σ = σ'} = d)
    Iff.rfl

/-- `IsUniqueGame` is decidable once the constraint relation is.  This is an explicit
alternative to the classical decision in `koNegProbOpDef`. -/
instance decidableIsUniqueGame (G : DKKMS.WeightedBundledGame)
    [∀ (e : Fin G.nE) (σ : Fin G.sA) (σ' : Fin G.sB), Decidable (G.game.accepts e σ σ')] :
    Decidable G.IsUniqueGame :=
  decidableIsDTo1 G 1

/-! ### Finitely presented games

The polynomial-time reduction encodes `UniqueGames.DKKMS.MultWeightedGame` (real weights are
uncountable, so `WeightedBundledGame` has no `InstanceEncoding`).  A `MultWeightedGame` carries its
constraint table as `acc : Fin nE → Fin sA → Fin sB → Bool`, so `toWeighted`'s `accepts` is
`Q.acc e σ σ' = true`, which is decidable: the hypothesis of `decidableIsUniqueGame` holds there.

A `WeightedBundledGame` has a real-valued `weight` field, so `toWeighted` is itself
`noncomputable` and no term mentioning it can be `#eval`ed.  `isUniqueGameB` is the executable
form: a `Bool` computed from the finite presentation alone, with `isUniqueGameB_iff` identifying
it with `toWeighted.IsUniqueGame`. -/

/-- The constraints of a finitely-presented game are decidable: they are `Bool`-valued. -/
instance decidableAcceptsToWeighted (Q : DKKMS.MultWeightedGame) :
    ∀ (e : Fin Q.toWeighted.nE) (σ : Fin Q.toWeighted.sA) (σ' : Fin Q.toWeighted.sB),
      Decidable (Q.toWeighted.game.accepts e σ σ') :=
  fun e σ σ' => inferInstanceAs (Decidable (Q.acc e σ σ' = true))

/-- `IsUniqueGame` is decidable on finitely presented games, with no hypothesis.  The instance is
`noncomputable` only because `toWeighted` is; the decision uses only `acc`, as `isUniqueGameB`
shows. -/
noncomputable instance decidableIsUniqueGameToWeighted (Q : DKKMS.MultWeightedGame) :
    Decidable Q.toWeighted.IsUniqueGame :=
  decidableIsUniqueGame Q.toWeighted

/-- The unique-game test on the finite presentation, as a `Bool`: no reals occur, so this
evaluates. -/
def isUniqueGameB (Q : DKKMS.MultWeightedGame) : Bool :=
  decide (∀ e : Fin Q.nE, ∃ f : Fin Q.sA → Fin Q.sB,
    (∀ σ σ', Q.acc e σ σ' = true ↔ f σ = σ') ∧
      ∀ σ', Nat.card {σ : Fin Q.sA // f σ = σ'} = 1)

/-- `isUniqueGameB` decides `IsUniqueGame` on the presented game. -/
theorem isUniqueGameB_iff (Q : DKKMS.MultWeightedGame) :
    isUniqueGameB Q = true ↔ Q.toWeighted.IsUniqueGame := by
  rw [isUniqueGameB, decide_eq_true_iff]
  exact ⟨fun h e _ => h e, fun h e => h e (Finset.mem_univ e)⟩

end UniqueGames.KhotODonnell.ComputableLeaves

/-! ### Examples

A one-edge game on the alphabet `Fin 2` whose constraint is equality, and the same with the
always-true constraint; the first is a unique game, the second is not.  The `#guard`s evaluate
the instances above. -/

namespace UniqueGames.KhotODonnell.ComputableLeaves.Test

/-- The one-edge game whose single constraint is `σ = σ'`: a unique game. -/
def eqGame : DKKMS.WeightedBundledGame where
  nA := 1
  nB := 1
  sA := 2
  sB := 2
  nE := 1
  game :=
    { edges := Finset.univ
      weight := fun _ => 1
      left := fun _ => 0
      right := fun _ => 0
      accepts := fun _ σ σ' => (σ : ℕ) = (σ' : ℕ)
      weight_nonneg := fun _ _ => zero_le_one
      weight_total := by simp }

instance : ∀ (e : Fin eqGame.nE) (σ : Fin eqGame.sA) (σ' : Fin eqGame.sB),
    Decidable (eqGame.game.accepts e σ σ') :=
  fun _ σ σ' => inferInstanceAs (Decidable ((σ : ℕ) = (σ' : ℕ)))

/-- The one-edge game whose single constraint accepts everything: not a unique game, because a
`2`-element fibre is not a `1`-element fibre. -/
def fullGame : DKKMS.WeightedBundledGame where
  nA := 1
  nB := 1
  sA := 2
  sB := 2
  nE := 1
  game :=
    { edges := Finset.univ
      weight := fun _ => 1
      left := fun _ => 0
      right := fun _ => 0
      accepts := fun _ _ _ => True
      weight_nonneg := fun _ _ => zero_le_one
      weight_total := by simp }

instance : ∀ (e : Fin fullGame.nE) (σ : Fin fullGame.sA) (σ' : Fin fullGame.sB),
    Decidable (fullGame.game.accepts e σ σ') :=
  fun _ _ _ => inferInstanceAs (Decidable True)

#guard eqGame.IsUniqueGame
#guard ¬ fullGame.IsUniqueGame

/-- A one-edge, two-label finitely presented game whose constraint is equality: the same content
as `eqGame`, as a `MultWeightedGame`. -/
def eqMult : DKKMS.MultWeightedGame where
  nA := 1
  nB := 1
  sA := 2
  sB := 2
  nE := 1
  leftIdx := fun _ => 0
  rightIdx := fun _ => 0
  mult := fun _ => 1
  acc := fun _ σ σ' => decide ((σ : ℕ) = (σ' : ℕ))
  leftIdx_lt := fun _ => Nat.zero_lt_one
  rightIdx_lt := fun _ => Nat.zero_lt_one
  total_pos := by simp

/-- The same with the always-true constraint: not a unique game. -/
def fullMult : DKKMS.MultWeightedGame where
  nA := 1
  nB := 1
  sA := 2
  sB := 2
  nE := 1
  leftIdx := fun _ => 0
  rightIdx := fun _ => 0
  mult := fun _ => 1
  acc := fun _ _ _ => true
  leftIdx_lt := fun _ => Nat.zero_lt_one
  rightIdx_lt := fun _ => Nat.zero_lt_one
  total_pos := by simp

-- No decidability hypothesis is needed on these: `acc` is a `Bool` table.  (`toWeighted` itself
-- is noncomputable — its weights are reals — so the test has to be run on the presentation.)
#guard isUniqueGameB eqMult
#guard ¬ isUniqueGameB fullMult
#guard isUniqueGameB DKKMS.MultWeightedGame.trivial

-- The inner existential, on its own, at the shape the definition uses.
#guard ∃ f : Fin 2 → Fin 2, (∀ (σ : Fin 2) (σ' : Fin 2), (σ : ℕ) = (σ' : ℕ) ↔ f σ = σ') ∧
  ∀ σ' : Fin 2, Nat.card {σ : Fin 2 // f σ = σ'} = 1

end UniqueGames.KhotODonnell.ComputableLeaves.Test

namespace UniqueGames.KhotODonnell.ComputableLeaves

open ConstantRegime KhotODonnell

/-! ## Equality on the duplicated right vertices

`dupOuter G m` sets `V := G.V × Fin m`, so this is `instDecidableEqProd`.  It is stated as a plain
`instance`; the classical one, `KoDefScope.dupOuterDecidableEq`, is `scoped`, so the two never
compete outside `KoDefScope`. -/

/-- Decidable equality on `(dupOuter G m).V = G.V × Fin m`, computably. -/
instance dupOuterDecidableEq {R D : ℕ} (G : LongCodeOuter R D) (m : ℕ) [DecidableEq G.V] :
    DecidableEq (dupOuter G m).V :=
  inferInstanceAs (DecidableEq (G.V × Fin m))

/-! ### The instance is irrelevant to the value

`DecidableEq α` is a subsingleton, so any construction taking one as an argument is unchanged by
swapping the instance.  So `KoDefScope.dupOuterDecidableEq` can be replaced by
`dupOuterDecidableEq` without changing any construction. -/

/-- Any two `DecidableEq` instances agree, hence any construction `F` built from one is unchanged
by swapping it. -/
theorem congr_decidableEq {α : Type*} {β : Sort*} (F : DecidableEq α → β) (i j : DecidableEq α) :
    F i = F j :=
  congrArg F (Subsingleton.elim i j)

/-- The Khot–O'Donnell operator does not see the equality instance. -/
theorem koOperator_congr_decidableEq {R D : ℕ} (eps : ℝ) (G : LongCodeOuter R D)
    [Nonempty G.U] [NeZero D] (i j : DecidableEq G.V)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2) :
    @koOperator R D eps G ‹_› ‹_› i heps0 heps1 = @koOperator R D eps G ‹_› ‹_› j heps0 heps1 :=
  congr_decidableEq (fun inst => @koOperator R D eps G ‹_› ‹_› inst heps0 heps1) i j

/-- The classical instance `KoDefScope.dupOuterDecidableEq` may be replaced by
`dupOuterDecidableEq`: the operator that `koKilled` is built from is the same term either way. -/
theorem koOperator_dupOuter_decidableEq {R D : ℕ} (eps : ℝ) (G : LongCodeOuter R D) (m : ℕ)
    [Nonempty G.U] [NeZero D] [NeZero m] [DecidableEq G.V]
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2) :
    @koOperator R (D * m) eps (dupOuter G m) inferInstance inferInstance
        (KoDefScope.dupOuterDecidableEq G m) heps0 heps1
      = @koOperator R (D * m) eps (dupOuter G m) inferInstance inferInstance
        (dupOuterDecidableEq G m) heps0 heps1 :=
  koOperator_congr_decidableEq eps (dupOuter G m) _ _ heps0 heps1

/-! ## An explicit indexing of `KOVertex (dupOuter G m)`

`KOVertex (dupOuter G m) = (G.V × Fin m) × (Fin R → Bool)`.  Given an indexing of `G.V` the whole
type is indexed by `finProdFinEquiv` and `ComputableBlowup.bitsEquivFin`, with no choice. -/

/-- The indexing of the duplicated vertex type at `G.V = Fin nB`. -/
def koVertexEquivFin (nB m R : ℕ) :
    ((Fin nB × Fin m) × (Fin R → Bool)) ≃ Fin (nB * m * 2 ^ R) :=
  (Equiv.prodCongr finProdFinEquiv (ComputableBlowup.bitsEquivFin R)).trans finProdFinEquiv

/-- The vertex count of the duplicated game, as a `Fintype.card` identity.  Compare
`koBundled_card`. -/
lemma card_koVertex_dupOuter {R D : ℕ} (G : LongCodeOuter R D) (m : ℕ) :
    Fintype.card G.V * m * 2 ^ R = Fintype.card (KOVertex (dupOuter G m)) := by
  have h : Fintype.card (KOVertex (dupOuter G m))
      = Fintype.card ((G.V × Fin m) × (Fin R → Bool)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- The indexing of `KOVertex (dupOuter G m)` built from an indexing `eV` of `G.V`.  It has
exactly the shape of `Fintype.equivFin`, so it can replace it wherever that appears: in
`koBundled`, and as the parameter `e` of `ComputableBlowup.transportGraphOfEquiv`. -/
def koVertexEquivFinOfV {R D : ℕ} (G : LongCodeOuter R D) (m : ℕ)
    (eV : G.V ≃ Fin (Fintype.card G.V)) :
    KOVertex (dupOuter G m) ≃ Fin (Fintype.card (KOVertex (dupOuter G m))) :=
  (Equiv.prodCongr (Equiv.prodCongr eV (Equiv.refl (Fin m))) (Equiv.refl (Fin R → Bool))).trans
    ((koVertexEquivFin (Fintype.card G.V) m R).trans (finCongr (card_koVertex_dupOuter G m)))

end UniqueGames.KhotODonnell.ComputableLeaves

/-! ### Examples for the equality instance and the indexing -/

namespace UniqueGames.KhotODonnell.ComputableLeaves.Test

open ConstantRegime KhotODonnell KhotODonnell.ComputableLeaves

/-- A two-left-vertex, three-right-vertex outer game of degree `2`, to evaluate against.
`abbrev`, so that instance search can see through it to `Fin 3`. -/
abbrev testOuter : LongCodeOuter 2 2 where
  U := Fin 2
  V := Fin 3
  uFintype := inferInstance
  vFintype := inferInstance
  edgeVertex u k := ⟨(u.val + k.val) % 3, Nat.mod_lt _ (by norm_num)⟩
  edgePerm _ _ := 1

-- Equality on `(dupOuter testOuter 4).V = Fin 3 × Fin 4` decides, through the instance
-- of this file.
#guard @decide _
  (dupOuterDecidableEq testOuter 4 ((1 : Fin 3), (2 : Fin 4)) ((1 : Fin 3), (2 : Fin 4))) = true
#guard @decide _
  (dupOuterDecidableEq testOuter 4 ((1 : Fin 3), (2 : Fin 4)) ((1 : Fin 3), (3 : Fin 4))) = false

-- The indexing evaluates, and is a bijection onto `Fin (nB * m * 2 ^ R)`.
#guard (koVertexEquivFin 3 4 2 (((0 : Fin 3), (0 : Fin 4)), fun _ => false)).val = 0
#guard ((Finset.univ : Finset ((Fin 3 × Fin 4) × (Fin 2 → Bool))).image
  fun p => (koVertexEquivFin 3 4 2 p).val).card = 48
#guard ∀ p : (Fin 3 × Fin 4) × (Fin 2 → Bool),
  (koVertexEquivFin 3 4 2).symm (koVertexEquivFin 3 4 2 p) = p

-- The indexing at the vertex type `KOVertex (dupOuter testOuter 4)`, through an indexing of
-- `G.V`.  (`Fintype.equivFin` is noncomputable, being `Trunc.out`; `finCongr` replaces it here.)
#guard (koVertexEquivFinOfV testOuter 4 (finCongr (Fintype.card_fin 3).symm)
  (((2 : Fin 3), (3 : Fin 4)), fun _ => true)).val < 48
#guard ((Finset.univ : Finset (KOVertex (dupOuter testOuter 4))).image
  fun p => (koVertexEquivFinOfV testOuter 4 (finCongr (Fintype.card_fin 3).symm) p).val).card = 48

end UniqueGames.KhotODonnell.ComputableLeaves.Test
