import PCP.BGHSV05.Machine.Transducer.Circuit

/-!
# The sorted gather, at list level

One layer of a layered circuit reads its previous layer's value vector at `2 · w` arbitrary
positions.  A machine that serves each read by walking the value tape pays `Θ(pos)` per read
(`symProbeTM_hoareTime`), hence `Θ(w · W)` per layer and `Θ(l²)` overall.  The quasi-linear
evaluator replaces the `2 · w` random accesses by one sorted gather: emit the reads as records
`(source, slot)`, sort them by `source`, merge them against the value vector in a single pass, sort
back by `slot`, and apply the gate operations in order.

This file proves the correctness of that pipeline at the level of lists, independently of any
machine.  A machine only has to produce *some* permutation of the filled records (sorting is a
permutation, and the merge fills each record from its own source); the slot key then determines
the answer uniquely:

* `layerRequests` is the request list, whose slots are `0, 1, 2, …` in order
  (`pairwise_slot_layerRequests`);
* `fillRequests` attaches `v.getD source false` to each record.  It specifies the merge pass, and
  at list level it is a plain `map`, so it commutes with the two sorts;
* `eq_of_perm_of_pairwise_key_lt` says a slot-sorted permutation of the filled records equals the
  filled records, which is what sorting back by slot delivers;
* `applyPairs_pairUp_fillRequests` reads the layer's output back off them.

`layer_eval_of_sorted_gather` combines these: any slot-sorted permutation of the filled requests,
paired up and applied, gives exactly `layer.map (LayerGate.eval v)`.  What remains to prove about
a machine is therefore that its sort is a permutation and that its merge computes `fillRequests`.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ### 1. Sorted permutations with distinct keys are unique -/

/-- A list that is strictly sorted by a key is determined by its multiset: two strictly key-sorted
lists that are permutations of each other are equal.  This is why sorting back by slot recovers
the request order exactly. -/
theorem eq_of_perm_of_pairwise_key_lt {α : Type*} (key : α → ℕ) {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise fun a b => key a < key b)
    (h₂ : l₂.Pairwise fun a b => key a < key b)
    (hp : l₁.Perm l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _))
    h₁ h₂ hp

/-! ### 2. The request list -/

/-- The gather requests of a layer, numbering slots from `2 * k`: two records per gate, carrying
the source address and the destination slot. -/
def layerRequestsFrom : ℕ → List LayerGate → List (ℕ × ℕ)
  | _, [] => []
  | k, g :: gs =>
      (g.args.1, 2 * k) :: (g.args.2, 2 * k + 1) :: layerRequestsFrom (k + 1) gs

/-- The gather requests of a layer. -/
def layerRequests (layer : List LayerGate) : List (ℕ × ℕ) := layerRequestsFrom 0 layer

@[simp] theorem layerRequestsFrom_nil (k : ℕ) : layerRequestsFrom k [] = [] := rfl

@[simp] theorem layerRequestsFrom_cons (k : ℕ) (g : LayerGate) (gs : List LayerGate) :
    layerRequestsFrom k (g :: gs) =
      (g.args.1, 2 * k) :: (g.args.2, 2 * k + 1) :: layerRequestsFrom (k + 1) gs := rfl

theorem length_layerRequestsFrom (k : ℕ) (gs : List LayerGate) :
    (layerRequestsFrom k gs).length = 2 * gs.length := by
  induction gs generalizing k with
  | nil => simp
  | cons g gs ih => simp [ih (k + 1)]; omega

/-- Every slot emitted from index `k` onwards is at least `2 * k`. -/
theorem le_slot_of_mem_layerRequestsFrom (k : ℕ) (gs : List LayerGate) :
    ∀ r ∈ layerRequestsFrom k gs, 2 * k ≤ r.2 := by
  induction gs generalizing k with
  | nil => simp
  | cons g gs ih =>
      intro r hr
      rcases List.mem_cons.mp hr with h | hr
      · subst h; omega
      rcases List.mem_cons.mp hr with h | hr
      · subst h; omega
      · have := ih (k + 1) r hr; omega

/-- The requests come out strictly slot-sorted; in particular no two records share a slot. -/
theorem pairwise_slot_layerRequestsFrom (k : ℕ) (gs : List LayerGate) :
    (layerRequestsFrom k gs).Pairwise fun a b => a.2 < b.2 := by
  induction gs generalizing k with
  | nil => simp
  | cons g gs ih =>
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (ih (k + 1)))
      · intro b hb
        rcases List.mem_cons.mp hb with h | hb
        · subst h; omega
        · have := le_slot_of_mem_layerRequestsFrom (k + 1) gs b hb; omega
      · intro b hb
        have := le_slot_of_mem_layerRequestsFrom (k + 1) gs b hb; omega

theorem pairwise_slot_layerRequests (layer : List LayerGate) :
    (layerRequests layer).Pairwise fun a b => a.2 < b.2 :=
  pairwise_slot_layerRequestsFrom 0 layer

/-! ### 3. Filling, pairing, applying -/

/-- The specification of the merge pass: each request `(source, slot)` is completed with the value
`v.getD source false` at its own source address.  At list level this is a plain `map`, so it
commutes with both sorts. -/
def fillRequests (v : List Bool) (rs : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) :=
  rs.map fun r => (r.1, r.2, v.getD r.1 false)

@[simp] theorem fillRequests_nil (v : List Bool) : fillRequests v [] = [] := rfl

@[simp] theorem fillRequests_cons (v : List Bool) (r : ℕ × ℕ) (rs : List (ℕ × ℕ)) :
    fillRequests v (r :: rs) = (r.1, r.2, v.getD r.1 false) :: fillRequests v rs := rfl

/-- Filling preserves the slot key, hence slot-sortedness. -/
theorem pairwise_slot_fillRequests {v : List Bool} {rs : List (ℕ × ℕ)}
    (h : rs.Pairwise fun a b => a.2 < b.2) :
    (fillRequests v rs).Pairwise fun a b => a.2.1 < b.2.1 :=
  List.pairwise_map.mpr h

/-- Read the filled records off two at a time. -/
def pairUp : List (ℕ × ℕ × Bool) → List (Bool × Bool)
  | (_, _, a) :: (_, _, b) :: rest => (a, b) :: pairUp rest
  | _ => []

/-- Apply each gate to its two fetched argument values. -/
def applyPairs : List LayerGate → List (Bool × Bool) → List Bool
  | g :: gs, (a, b) :: ps => g.applyArgs a b :: applyPairs gs ps
  | _, _ => []

/-- Pairing up and applying the filled requests of the gates `gs` (slots numbered from `2 * k`)
evaluates each gate of `gs` on `v`. -/
theorem applyPairs_pairUp_fillRequestsFrom (v : List Bool) (k : ℕ) (gs : List LayerGate) :
    applyPairs gs (pairUp (fillRequests v (layerRequestsFrom k gs))) =
      gs.map (LayerGate.eval v) := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
      simp only [layerRequestsFrom_cons, fillRequests_cons, pairUp, applyPairs, List.map_cons]
      rw [ih (k + 1), LayerGate.eval_eq_applyArgs]

theorem applyPairs_pairUp_fillRequests (v : List Bool) (layer : List LayerGate) :
    applyPairs layer (pairUp (fillRequests v (layerRequests layer))) =
      layer.map (LayerGate.eval v) :=
  applyPairs_pairUp_fillRequestsFrom v 0 layer

/-! ### 4. The composite

The machine-level correctness proof uses the statement below.  It allows the first sort to reorder
the requests arbitrarily and the merge to deliver the filled records in any order, and still
determines the layer's output. -/

/-- **The sorted gather is correct.**  Any slot-sorted permutation of the filled requests, paired
up and applied, is exactly the layer's output.

A machine produces such a list by sorting the requests by source (a permutation), merging against
the value vector to fill them (`fillRequests`, up to that permutation), and sorting by slot (a
permutation again, and slot-sorted by construction). -/
theorem layer_eval_of_sorted_gather (v : List Bool) (layer : List LayerGate)
    (gathered : List (ℕ × ℕ × Bool))
    (hperm : gathered.Perm (fillRequests v (layerRequests layer)))
    (hsorted : gathered.Pairwise fun a b => a.2.1 < b.2.1) :
    applyPairs layer (pairUp gathered) = layer.map (LayerGate.eval v) := by
  have heq : gathered = fillRequests v (layerRequests layer) :=
    eq_of_perm_of_pairwise_key_lt (fun r => r.2.1) hsorted
      (pairwise_slot_fillRequests (pairwise_slot_layerRequests layer)) hperm
  rw [heq, applyPairs_pairUp_fillRequests]

/-- The same statement one step earlier in the pipeline: it is enough that the machine's merge
delivers the filled records *of some permutation of the requests*, which is exactly what a
source-sorted merge produces. -/
theorem layer_eval_of_sorted_gather_of_perm (v : List Bool) (layer : List LayerGate)
    (rs : List (ℕ × ℕ)) (hrs : rs.Perm (layerRequests layer))
    (gathered : List (ℕ × ℕ × Bool))
    (hperm : gathered.Perm (fillRequests v rs))
    (hsorted : gathered.Pairwise fun a b => a.2.1 < b.2.1) :
    applyPairs layer (pairUp gathered) = layer.map (LayerGate.eval v) :=
  layer_eval_of_sorted_gather v layer gathered
    (hperm.trans (List.Perm.map _ hrs)) hsorted

end

end
end PCP.BGHSV05
