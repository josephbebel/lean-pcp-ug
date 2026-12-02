import PCP.HarshaSudan.Encoded.PrimeField.FrontierArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

namespace PCP.HarshaSudan

open scoped BigOperators

/-- The `j`-th factor `(x - j) / (a - j)` of the Lagrange basis polynomial of the node `a`,
computed modulo `q`; the factor `j = a` is replaced by `1`. -/
def primeLagrangeFactor (q a x j : ℕ) : ℕ :=
  if j = a then 1 else
    primeRingValue .mul q (primeRingValue .sub q x j)
      (primeInverseValue q (primeRingValue .sub q a j))

/-- The Lagrange basis polynomial of the node `a` of the grid `{0, …, k-1}`, evaluated at `x`
modulo `q`: the product of the factors `primeLagrangeFactor q a x j` for `j < k`. -/
def primeLagrangeValue (q k a x : ℕ) : ℕ :=
  (∏ j ∈ Finset.range k, primeLagrangeFactor q a x j)%(max 2 q)

theorem primeLagrangeValue_lt (q k a x : ℕ) :
    primeLagrangeValue q k a x < max 2 q := Nat.mod_lt _ (by omega)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeProduct_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q n : α → ℕ} {term : α → ℕ → ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc Turing.MultiTapeTM.encUnary)
    (ht : ComputableInPolyTime (fun p : α × ℕ => term p.1 p.2)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encNat) :
    ComputableInPolyTime (fun a => (∏ i ∈ Finset.range (n a), term a i) % max 2 (q a))
      enc encNat := by
  let state := Turing.MultiTapeTM.encPair enc encNat
  have hs := fst state Turing.MultiTapeTM.encUnary
  have hi := snd state Turing.MultiTapeTM.encUnary
  have hQ := binary_max' (const 2) hq
  have hstep := primeRingValue_computableInPolyTime .mul (hq.comp hs.fst')
    hs.snd' (ht.comp (hs.fst'.prod hi))
  have hfold : ComputableInPolyTime (fun a => (List.range (n a)).foldl
      (fun acc i => primeRingValue .mul (q a) acc (term a i)) 1) enc encNat := by
    refine foldlWith_of_bounded_growth (id' (encIn := enc)) (unary_range' hn)
      (const (encOut := encNat) 1) hstep hQ.polyBounded_length ?_
    intro a acc i _
    refine (length_encNat_mono ?_).trans (Nat.le_add_left _ _)
    exact (Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 2) (le_max_left 2 (q a)))).le
  have heq (a : α) (k : ℕ) : (List.range k).foldl
      (fun acc i => primeRingValue .mul (q a) acc (term a i)) 1 =
      (∏ i ∈ Finset.range k, term a i) % max 2 (q a) := by
    induction k with
    | zero =>
      simp [Nat.mod_eq_of_lt (show 1 < max 2 (q a) from lt_of_lt_of_le (by decide) (le_max_left _ _))]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.prod_range_succ]
      simp only [primeRingValue, Nat.mod_mul_mod]
  rw [← funext (fun a => heq a (n a))]
  exact hfold

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeLagrangeValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q k a x : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc Turing.MultiTapeTM.encUnary)
    (ha : ComputableInPolyTime a enc encNat) (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun w => primeLagrangeValue (q w) (k w) (a w) (x w)) enc encNat := by
  have hw := fst enc Turing.MultiTapeTM.encUnary
  have hj := unary_to_binary.comp (snd enc Turing.MultiTapeTM.encUnary)
  have hq' := hq.comp hw
  have ha' := ha.comp hw
  have hnum := primeRingValue_computableInPolyTime .sub hq' (hx.comp hw) hj
  have hden := primeRingValue_computableInPolyTime .sub hq' ha' hj
  have hfactor : ComputableInPolyTime (fun p : α × ℕ =>
      primeLagrangeFactor (q p.1) (a p.1) (x p.1) p.2)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encNat := by
    simpa only [primeLagrangeFactor, decide_eq_true_eq, Function.comp_def] using
      ComputableInPolyTime.ite' (decide_eq' hj ha') (const 1)
        (primeRingValue_computableInPolyTime .mul hq' hnum
          (primeInverseValue_computableInPolyTime hq' hden))
  exact primeProduct_computableInPolyTime hq hk hfactor

end PCP.HarshaSudan
