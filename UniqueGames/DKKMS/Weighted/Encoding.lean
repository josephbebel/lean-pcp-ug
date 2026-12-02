import UniqueGames.DKKMS.Weighted.Conjecture
import UniqueGames.DKKMS.GameEncoding
import Mathlib.Analysis.Real.Cardinality

/-!
# Encoding weighted games, and the weighted conjectures in polynomial time

`UniqueGames.DKKMS.GapReduces` is satisfied by a degenerate map
(`UniqueGames.DKKMS.gapReduces_of_degenerate`), so `UniqueGames.DKKMS.PolyReduction` defines
`GapReducesPoly`, which requires the reduction to lie in `Complexity.FP` on encoded instances. That
needs an `InstanceEncoding` of the target type. This file supplies one for finitely presented
weighted games and states `WeightedUniqueGamesConjecture` and `WeightedDTo1Conjecture` over it.

## `WeightedBundledGame` itself cannot be encoded

`UniqueGames.DKKMS.WeightedGame.weight` has type `Ed → ℝ`, and the `weight_nonneg` / `weight_total`
laws constrain it only on `edges`. So a `WeightedBundledGame` carries arbitrary real numbers on its
non-edges: `no_instanceEncoding_weightedBundledGame` proves
`IsEmpty (InstanceEncoding WeightedBundledGame)`, by exhibiting an injection
`ℝ → WeightedBundledGame` (`realWitness`) and using that `InstanceEncoding.encode` is injective into
the countable type `List Bool`. The class of games a reduction can output is therefore strictly
smaller than `WeightedBundledGame`; the encodable class used here is the following.

## `MultWeightedGame`: finitely presented weighted games

A `MultWeightedGame` gives each edge a natural-number multiplicity and takes the weight to be the
normalized multiplicity. All its data is a finite table:

* sizes `nA, nB, sA, sB, nE`;
* `leftIdx, rightIdx : Fin nE → ℕ`, the endpoints, with proofs of `< nA` / `< nB`;
* `mult : Fin nE → ℕ`, with `0 < ∑ mult`;
* `acc : Fin nE → Fin sA → Fin sB → Bool`, the constraint table.

`MultWeightedGame.toWeighted` turns it into a `WeightedBundledGame` with
`weight e = mult e / ∑ mult` and `edges = univ` (`WeightedGame` allows weight-`0` edges). The edge
index is kept abstract, so parallel edges with different constraints, which the conversion in
`UniqueGames.DKKMS.Applications.CorrUG` produces and a `Finset (A × B)` cannot hold, are allowed.
Compared with `WeightedBundledGame`, the only restriction is that the weights are rational.

Two consequences of taking `edges = univ`:

* `Q.toWeighted.IsUniqueGame` requires a unique constraint at every edge index, including those of
  multiplicity `0`. This makes the predicate stronger, hence the conjectures below stronger; a
  reduction that wants to omit an edge can do so by not allocating an index for it.
* `Yes`/`No` are unaffected by multiplicity-`0` indices, which contribute `0` to every value.

## The encoding format

```
encode Q = pair (unary nA) (pair (unary nB) (pair (unary sA) (pair (unary sB) (pair (unary nE)
             (pair (unaryVec leftIdx) (pair (unaryVec rightIdx)
               (pair (unaryVec mult) accBits))))))))
```

`unary`, `pair` and `bitAt` are from `UniqueGames.DKKMS.PolyReduction`; `unaryVec` writes a vector
of natural numbers as an iterated `pair` of unary blocks, and `accBits` is the `nE * (sA * sB)`-bit
constraint table laid out along `finProdFinEquiv`, as in `BundledGame.constraintBits`.

All numerals are written in unary, as in `bundledGameEncoding`, which makes the round trip
(`decode?_encode`) a length computation. The sizes in unary cost little, since the constraint table
already has `nE * sA * sB` bits. The multiplicities are where unary is expensive: `mult e` in
unary is exponential in its binary length, so a game whose edge distribution has a large
denominator has an exponentially long encoding. An `FP` reduction into this encoding must
therefore keep its total multiplicity polynomial
(`TheoremB.sum_mult_le_of_gapReducesPoly` in `UniqueGames.DKKMS.TheoremB.Interface`). Only
`unary`/`unaryVec` and their two round-trip lemmas depend on the numeral format.

## Scope

As in `UniqueGames.DKKMS.PolyReduction`, this file provides the definitions in which an `FP` claim
is stated, together with the round trip; the `FP` result for the DKKMS reduction is
`weightedUGHalfPoly_of_fp` in `UniqueGames.DKKMS.Machine.Top`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

/-! ## `WeightedBundledGame` admits no encoding -/

/-- A one-real-parameter family of weighted bundled games: a single edge of weight `1`, and a
second edge index of weight `r` which is not in `edges` and so is unconstrained. -/
def realWitness (r : ℝ) : WeightedBundledGame where
  nA := 1
  nB := 1
  sA := 1
  sB := 1
  nE := 2
  game :=
    { edges := {0}
      weight := fun e => if e = 0 then 1 else r
      left := fun _ => 0
      right := fun _ => 0
      accepts := fun _ _ _ => True
      weight_nonneg := by
        intro e he
        rw [Finset.mem_singleton] at he
        subst he
        norm_num
      weight_total := by simp }

/-- The total mass an instance puts on its whole edge index, edges and non-edges alike.  Unlike
`weight` itself this is a function of the bundle, so it can separate members of the family. -/
def totalMass (G : WeightedBundledGame) : ℝ := ∑ e : Fin G.nE, G.game.weight e

@[simp] theorem totalMass_realWitness (r : ℝ) : totalMass (realWitness r) = 1 + r := by
  show ∑ e : Fin 2, (if e = 0 then (1 : ℝ) else r) = 1 + r
  rw [Fin.sum_univ_two]
  norm_num

theorem realWitness_injective : Function.Injective realWitness := by
  intro r₁ r₂ h
  have h' := congrArg totalMass h
  rw [totalMass_realWitness, totalMass_realWitness] at h'
  linarith

/-- **`WeightedBundledGame` has no `InstanceEncoding`.**

An `InstanceEncoding` gives an injection into `List Bool`, which is countable, while
`realWitness` is an injection from `ℝ` into `WeightedBundledGame`, since the weight of a non-edge is
unconstrained. This is why the polynomial-time weighted conjectures below are stated over
`MultWeightedGame`. -/
theorem no_instanceEncoding_weightedBundledGame :
    IsEmpty (InstanceEncoding WeightedBundledGame) := by
  constructor
  intro E
  have hinj : Function.Injective (fun r : ℝ => E.encode (realWitness r)) :=
    E.encode_injective.comp realWitness_injective
  exact (Uncountable.not_countable (α := ℝ)) hinj.countable

/-! ## Vectors of naturals as bit strings -/

/-- A vector of naturals, written as an iterated `pair` of unary blocks. -/
def unaryVec : ∀ {n : ℕ}, (Fin n → ℕ) → List Bool
  | 0, _ => []
  | _ + 1, v => wirePair (unary (v 0)) (unaryVec (fun i => v i.succ))

/-- The decoder for `unaryVec`, at a known length. Ill-formed input decodes to an arbitrary vector;
only the round trip `decodeVec_unaryVec` is used. -/
def decodeVec : (n : ℕ) → List Bool → Fin n → ℕ
  | 0, _ => Fin.elim0
  | n + 1, l =>
    match decodeWirePair? l with
    | none => fun _ => 0
    | some (a, r) => Fin.cons a.length (decodeVec n r)

/-- **Round trip for vectors of naturals.** -/
theorem decodeVec_unaryVec : ∀ {n : ℕ} (v : Fin n → ℕ), decodeVec n (unaryVec v) = v := by
  intro n
  induction n with
  | zero => intro v; funext i; exact i.elim0
  | succ n ih =>
    intro v
    have h : decodeVec (n + 1) (unaryVec v)
        = Fin.cons (unary (v 0)).length (decodeVec n (unaryVec (fun i => v i.succ))) := by
      simp only [unaryVec, decodeVec, decodeWirePair?_wirePair]
    rw [h, length_unary, ih]
    exact Fin.cons_self_tail v

/-! ## The finitely-presented weighted games -/

/-- **A weighted bipartite game presented by finite tables**: endpoints as indices, weights as
natural-number multiplicities, constraints as a `Bool` table. The weighted game it presents is
`MultWeightedGame.toWeighted`. -/
structure MultWeightedGame where
  /-- number of `A`-vertices -/
  nA : ℕ
  /-- number of `B`-vertices -/
  nB : ℕ
  /-- size of `Σ_A` -/
  sA : ℕ
  /-- size of `Σ_B` -/
  sB : ℕ
  /-- number of edge indices -/
  nE : ℕ
  /-- the left endpoint of each edge, as an index -/
  leftIdx : Fin nE → ℕ
  /-- the right endpoint of each edge, as an index -/
  rightIdx : Fin nE → ℕ
  /-- the (unnormalized) weight of each edge -/
  mult : Fin nE → ℕ
  /-- the constraint table -/
  acc : Fin nE → Fin sA → Fin sB → Bool
  /-- left endpoints are in range -/
  leftIdx_lt : ∀ e, leftIdx e < nA
  /-- right endpoints are in range -/
  rightIdx_lt : ∀ e, rightIdx e < nB
  /-- the total mass is positive, so that the normalized weights are a probability distribution -/
  total_pos : 0 < ∑ e, mult e

namespace MultWeightedGame

theorem nE_pos (Q : MultWeightedGame) : 0 < Q.nE := by
  by_contra h
  have h0 : Q.nE = 0 := by omega
  have hsum : (∑ e, Q.mult e) = 0 := by
    have : IsEmpty (Fin Q.nE) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  have ht := Q.total_pos
  omega

theorem nA_pos (Q : MultWeightedGame) : 0 < Q.nA :=
  lt_of_le_of_lt (Nat.zero_le _) (Q.leftIdx_lt ⟨0, Q.nE_pos⟩)

theorem nB_pos (Q : MultWeightedGame) : 0 < Q.nB :=
  lt_of_le_of_lt (Nat.zero_le _) (Q.rightIdx_lt ⟨0, Q.nE_pos⟩)

theorem total_cast_ne_zero (Q : MultWeightedGame) : ((∑ e, Q.mult e : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Q.total_pos.ne'

/-- Two finitely-presented games with the same sizes and the same four tables are equal: the
remaining fields are proofs. -/
theorem ext' {nA nB sA sB nE : ℕ} {l₁ l₂ r₁ r₂ m₁ m₂ : Fin nE → ℕ}
    {a₁ a₂ : Fin nE → Fin sA → Fin sB → Bool}
    {hl₁ : ∀ e, l₁ e < nA} {hr₁ : ∀ e, r₁ e < nB} {ht₁ : 0 < ∑ e, m₁ e}
    {hl₂ : ∀ e, l₂ e < nA} {hr₂ : ∀ e, r₂ e < nB} {ht₂ : 0 < ∑ e, m₂ e}
    (hl : l₁ = l₂) (hr : r₁ = r₂) (hm : m₁ = m₂) (ha : a₁ = a₂) :
    (⟨nA, nB, sA, sB, nE, l₁, r₁, m₁, a₁, hl₁, hr₁, ht₁⟩ : MultWeightedGame)
      = ⟨nA, nB, sA, sB, nE, l₂, r₂, m₂, a₂, hl₂, hr₂, ht₂⟩ := by
  subst hl; subst hr; subst hm; subst ha; rfl

/-- **The weighted game a `MultWeightedGame` presents.**  The weight of an edge is its
multiplicity divided by the total. -/
def toWeighted (Q : MultWeightedGame) : WeightedBundledGame where
  nA := Q.nA
  nB := Q.nB
  sA := Q.sA
  sB := Q.sB
  nE := Q.nE
  game :=
    { edges := Finset.univ
      weight := fun e => (Q.mult e : ℝ) / ((∑ e', Q.mult e' : ℕ) : ℝ)
      left := fun e => ⟨Q.leftIdx e, Q.leftIdx_lt e⟩
      right := fun e => ⟨Q.rightIdx e, Q.rightIdx_lt e⟩
      accepts := fun e σ σ' => Q.acc e σ σ' = true
      weight_nonneg := fun e _ => by positivity
      weight_total := by
        rw [← Finset.sum_div, ← Nat.cast_sum]
        exact div_self Q.total_cast_ne_zero }

@[simp] theorem toWeighted_sA (Q : MultWeightedGame) : Q.toWeighted.sA = Q.sA := rfl

/-- A one-edge game on singleton vertex sets and alphabets. It shows that `MultWeightedGame` is
nonempty, which `GapReducesPoly.gapReduces` needs. -/
def trivial : MultWeightedGame where
  nA := 1
  nB := 1
  sA := 1
  sB := 1
  nE := 1
  leftIdx := fun _ => 0
  rightIdx := fun _ => 0
  mult := fun _ => 1
  acc := fun _ _ _ => true
  leftIdx_lt := fun _ => Nat.zero_lt_one
  rightIdx_lt := fun _ => Nat.zero_lt_one
  total_pos := by simp

instance : Nonempty MultWeightedGame := ⟨trivial⟩

/-! ### The encoding -/

/-- The `nE * (sA * sB)`-bit constraint table, laid out along `finProdFinEquiv`. -/
def accBits (Q : MultWeightedGame) : List Bool :=
  List.ofFn fun i : Fin (Q.nE * (Q.sA * Q.sB)) =>
    Q.acc (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2

/-- The constraint table read back out. -/
def decodeAcc (nE sA sB : ℕ) (ab : List Bool) : Fin nE → Fin sA → Fin sB → Bool :=
  fun e σ σ' => bitAt ab (finProdFinEquiv (e, finProdFinEquiv (σ, σ')))

theorem decodeAcc_accBits (Q : MultWeightedGame) :
    decodeAcc Q.nE Q.sA Q.sB Q.accBits = Q.acc := by
  funext e σ σ'
  show bitAt (List.ofFn _) ((finProdFinEquiv (e, finProdFinEquiv (σ, σ'))) : ℕ) = _
  rw [bitAt_ofFn]
  simp only [Equiv.symm_apply_apply]

/-- The bit-string encoding of a finitely-presented weighted game. -/
def encode (Q : MultWeightedGame) : List Bool :=
  wirePair (unary Q.nA) (wirePair (unary Q.nB) (wirePair (unary Q.sA) (wirePair (unary Q.sB) (wirePair (unary Q.nE)
    (wirePair (unaryVec Q.leftIdx) (wirePair (unaryVec Q.rightIdx)
      (wirePair (unaryVec Q.mult) Q.accBits)))))))

/-- Reassemble a game from decoded sizes and tables. Returns `none` unless both vertex sets are
nonempty and the total multiplicity is positive, the conditions every `MultWeightedGame` satisfies
(`nA_pos`, `nB_pos`, `total_pos`). -/
def build (nA nB sA sB nE : ℕ) (lv rv mv ab : List Bool) : Option MultWeightedGame :=
  if h : 0 < nA ∧ 0 < nB ∧ 0 < ∑ e : Fin nE, decodeVec nE mv e then
    some
      { nA := nA, nB := nB, sA := sA, sB := sB, nE := nE
        leftIdx := fun e => decodeVec nE lv e % nA
        rightIdx := fun e => decodeVec nE rv e % nB
        mult := decodeVec nE mv
        acc := decodeAcc nE sA sB ab
        leftIdx_lt := fun _ => Nat.mod_lt _ h.1
        rightIdx_lt := fun _ => Nat.mod_lt _ h.2.1
        total_pos := h.2.2 }
  else none

/-- The decoder: parse the eight `pair`s, then `build`. -/
def decode? (l : List Bool) : Option MultWeightedGame :=
  match decodeWirePair? l with
  | none => none
  | some (a, r₁) =>
    match decodeWirePair? r₁ with
    | none => none
    | some (b, r₂) =>
      match decodeWirePair? r₂ with
      | none => none
      | some (c, r₃) =>
        match decodeWirePair? r₃ with
        | none => none
        | some (d, r₄) =>
          match decodeWirePair? r₄ with
          | none => none
          | some (e, r₅) =>
            match decodeWirePair? r₅ with
            | none => none
            | some (lv, r₆) =>
              match decodeWirePair? r₆ with
              | none => none
              | some (rv, r₇) =>
                match decodeWirePair? r₇ with
                | none => none
                | some (mv, ab) =>
                  build a.length b.length c.length d.length e.length lv rv mv ab

theorem build_encode (Q : MultWeightedGame) :
    build Q.nA Q.nB Q.sA Q.sB Q.nE (unaryVec Q.leftIdx) (unaryVec Q.rightIdx)
      (unaryVec Q.mult) Q.accBits = some Q := by
  have hmult : decodeVec Q.nE (unaryVec Q.mult) = Q.mult := decodeVec_unaryVec _
  have hleft : (fun e => decodeVec Q.nE (unaryVec Q.leftIdx) e % Q.nA) = Q.leftIdx := by
    funext e
    rw [decodeVec_unaryVec]
    exact Nat.mod_eq_of_lt (Q.leftIdx_lt e)
  have hright : (fun e => decodeVec Q.nE (unaryVec Q.rightIdx) e % Q.nB) = Q.rightIdx := by
    funext e
    rw [decodeVec_unaryVec]
    exact Nat.mod_eq_of_lt (Q.rightIdx_lt e)
  have hacc : decodeAcc Q.nE Q.sA Q.sB Q.accBits = Q.acc := Q.decodeAcc_accBits
  have hcond : 0 < Q.nA ∧ 0 < Q.nB ∧ 0 < ∑ e : Fin Q.nE, decodeVec Q.nE (unaryVec Q.mult) e := by
    refine ⟨Q.nA_pos, Q.nB_pos, ?_⟩
    rw [hmult]
    exact Q.total_pos
  rw [build, dite_eq_left hcond]
  exact congrArg some (ext' hleft hright hmult hacc)

/-- **Round trip.**  Decoding the encoding of a finitely-presented weighted game returns it. -/
theorem decode?_encode (Q : MultWeightedGame) : decode? Q.encode = some Q := by
  have h : decode? Q.encode
      = build Q.nA Q.nB Q.sA Q.sB Q.nE (unaryVec Q.leftIdx) (unaryVec Q.rightIdx)
          (unaryVec Q.mult) Q.accBits := by
    simp [decode?, encode]
  rw [h, build_encode]

end MultWeightedGame

/-- The instance encoding of `MultWeightedGame`. -/
def multWeightedGameEncoding : InstanceEncoding MultWeightedGame where
  encode := MultWeightedGame.encode
  decode? := MultWeightedGame.decode?
  decode?_encode := MultWeightedGame.decode?_encode

/-! ## The weighted conjectures over a real complexity model -/

/-- Reading a `GapReduces` through a map on the target. -/
theorem GapReduces.comp_target {S T W : Type*} {sy sn : S → Prop} {wy wn : W → Prop}
    (g : T → W) (h : GapReduces sy sn (fun t => wy (g t)) (fun t => wn (g t))) :
    GapReduces sy sn wy wn := by
  obtain ⟨f, hfy, hfn⟩ := h
  exact ⟨g ∘ f, fun s hs => hfy s hs, fun s hs => hfn s hs⟩

end UniqueGames.DKKMS
