import Hardness.BhangaleKhot.Sparsify.Map
import Hardness.BhangaleKhot.Sparsify.CoinProbability
import Hardness.IndependentSetEncoding
import UniqueGames.DKKMS.WirePairReader

/-!
# The post-processing as a map on bit strings

* `coinsEquiv`: the coin string `Fin (nSamples · 3 · bitsPer) → Bool` is, bijectively, a block of
  three `bitsPer`-bit numbers per sample (`Coins`), number `i` of sample `t` being read from bits
  `i' + bitsPer (s + 3 t)` (little-endian);
* `probBits_coins`: a uniform coin string gives uniform `Coins`;
* `sparsifyFn P : List Bool → List Bool`: on `pair x ρ`, decode `x` as a `WeightedTupleInstance`,
  run `outGraph` on the coins read from `ρ`, and encode the `BundledGraph`;
* `coinBudget P x`: the number of coins, `nSamples · 3 · bitsPer` of the decoded instance.

`sparsifyFn` and `coinBudget` are polynomial-time on encoded instances
(`Hardness.BhangaleKhot.Sparsify.FP`: `sparsifyFn_enc_FP`, `coinBudget_enc_FP`,
`rgap_of_sparsify`): the instance is unary, so the number of copies
`N = Σ_v (R · nV · vmult v + 1)` and every count is polynomial in `|x|`, and the output is an
`(N+2)²`-bit incidence table.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Sparsify

open Finset UniqueGames.DKKMS BhangaleKhot.Poly.Apps

variable (P : Params) (T : WeightedTupleInstance)

/-- `k` little-endian bits as a number below `2^k`. -/
def bitsEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- **Coin strings are blocks of uniform numbers.** -/
def coinsEquiv : (Fin (nCoins P T) → Bool) ≃ Coins P T :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans <|
    (Equiv.arrowCongr ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)))
      (Equiv.refl Bool)).trans <|
    (Equiv.curry _ _ _).trans <| (Equiv.curry _ _ _).trans <|
      Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => bitsEquiv (bitsPer P T)

/-- The coins read from a bit list (bits past its end read as `false`). -/
def coinsOf (ρ : List Bool) : Coins P T :=
  coinsEquiv P T fun i => bitAt ρ i

theorem coinsOf_ofFn (r : Fin (nCoins P T) → Bool) :
    coinsOf P T (List.ofFn r) = coinsEquiv P T r := by
  unfold coinsOf
  congr 1
  funext i
  exact bitAt_ofFn r i

/-- `probU` is invariant under an equivalence of sample spaces. -/
theorem probU_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (Q : Ω' → Prop) :
    probU (fun ω => Q (e ω)) = probU Q := by
  unfold probU
  rw [Fintype.card_congr e]
  congr 2
  exact_mod_cast Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

/-- **Uniform coin strings give uniform blocks.** -/
theorem probBits_coins (Q : Coins P T → Prop) :
    probBits (nCoins P T) (fun ρ => Q (coinsOf P T ρ)) = probU Q := by
  unfold probBits
  simp_rw [coinsOf_ofFn]
  exact probU_equiv (coinsEquiv P T) Q

/-- The output graph for a decoded instance (a fixed graph off shape). -/
def sparsifyOut (ρ : List Bool) : BundledGraph :=
  if hk : T.k = 2 then outGraph P hk (coinsOf P T ρ) else trivialGraph

/-- **The randomized post-processing on bit strings.**  Input `pair x ρ`. -/
def sparsifyFn (z : List Bool) : List Bool :=
  match weightedTupleEncoding.decode? (wirePairPrefix z) with
  | some T => bundledGraphEncoding.encode (sparsifyOut P T (wirePairSuffix z))
  | none => []

/-- **The coin budget**: the number of coins `sparsifyFn` reads on an encoded instance `x`,
`nCoins P T` for the decoded instance `T` (and `0` if `x` does not decode). -/
def coinBudget (x : List Bool) : ℕ :=
  match weightedTupleEncoding.decode? x with
  | some T => nCoins P T
  | none => 0

theorem sparsifyFn_pair (ρ : List Bool) :
    sparsifyFn P (wirePair (weightedTupleEncoding.encode T) ρ)
      = bundledGraphEncoding.encode (sparsifyOut P T ρ) := by
  simp [sparsifyFn, weightedTupleEncoding.decode?_encode]

theorem coinBudget_encode : coinBudget P (weightedTupleEncoding.encode T) = nCoins P T := by
  simp [coinBudget, weightedTupleEncoding.decode?_encode]

end Hardness.BhangaleKhot.Sparsify
