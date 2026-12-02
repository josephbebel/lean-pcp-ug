import PCP.LDT.GraphDeletion.Accounting

/-!
# The Operation 2 charge of separated pairs

In the Raz–Safra proof (as used in the Moshkovitz–Raz low-degree test), the Operation 2 count
charges each pair in `D_i × N_i` to the ordered vertex pair `(d, n)` that becomes separated at
step `i`. `PCP.LDT.GraphDeletion.Accounting` proves the numerical estimate from any injective
charge. This file defines the charge map `operationTwoPairCharge` and shows it is injective when
no ordered pair lies in `D_i × N_i` for two different steps `i`; this gives
`∑ |D_i||N_i| ≤ |V|²` and the `(α/2)|V|²` Operation 2 bound.
-/

namespace PCP.Graph



noncomputable section

variable {V I : Type*}

/-- The Operation 2 charge: a pair `(d, n) ∈ D_i × N_i` at step `i` is sent to the ordered vertex
pair `(d, n)`. -/
def operationTwoPairCharge (D N : I → Finset V) :
    (Sigma fun i : I => (D i) × (N i)) → V × V :=
  fun p => (p.2.1.1, p.2.2.1)

/--
If an ordered vertex pair lies in `D_i × N_i` for at most one step `i`, then the Operation 2
charge is injective.
-/
theorem operationTwoPairCharge_injective_of_stage_unique
    (D N : I → Finset V)
    (hunique :
      ∀ (i j : I) (d n : V), d ∈ D i → n ∈ N i → d ∈ D j → n ∈ N j →
        i = j) :
    Function.Injective (operationTwoPairCharge D N) := by
  intro x y hxy
  cases x with
  | mk i xi =>
      cases y with
      | mk j yj =>
          rcases xi with ⟨di, ni⟩
          rcases yj with ⟨dj, nj⟩
          have hd : di.1 = dj.1 := by
            exact congrArg Prod.fst hxy
          have hn : ni.1 = nj.1 := by
            exact congrArg Prod.snd hxy
          have hij : i = j := by
            exact hunique i j di.1 ni.1 di.2 ni.2
              (by
                rw [hd]
                exact dj.2)
              (by
                rw [hn]
                exact nj.2)
          subst j
          have hdi : di = dj := Subtype.ext hd
          have hni : ni = nj := Subtype.ext hn
          cases hdi
          cases hni
          rfl

/--
If an ordered vertex pair lies in `D_i × N_i` for at most one step `i`, then
`∑ i, |D_i| |N_i| ≤ |V|²`.
-/
theorem sum_card_mul_le_card_sq_of_stage_unique
    [Fintype V] [Fintype I]
    (D N : I → Finset V)
    (hunique :
      ∀ (i j : I) (d n : V), d ∈ D i → n ∈ N i → d ∈ D j → n ∈ N j →
        i = j) :
    (∑ i : I, ((D i).card * (N i).card : ℝ)) ≤
      (Fintype.card V : ℝ) ^ (2 : ℕ) :=
  sum_card_mul_le_card_sq_of_charge_injective
    (V := V) D N (operationTwoPairCharge D N)
    (operationTwoPairCharge_injective_of_stage_unique D N hunique)

/--
The summation step of the Operation 2 count: if no ordered pair lies in `D_i × N_i` for two
different steps and step `i` deletes at most `(α/2)|D_i||N_i|` edges, then all steps together
delete at most `(α/2)|V|²` edges.
-/
theorem highDegreeDeletionSum_le_of_stage_unique
    [Fintype V] [Fintype I]
    (D N : I → Finset V)
    (deletedAt : I → ℝ) {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hunique :
      ∀ (i j : I) (d n : V), d ∈ D i → n ∈ N i → d ∈ D j → n ∈ N j →
        i = j)
    (hdeleted : ∀ i : I,
      deletedAt i ≤
        (α / 2) * ((D i).card : ℝ) * ((N i).card : ℝ)) :
    (∑ i : I, deletedAt i) ≤
      (α / 2) * (Fintype.card V : ℝ) ^ (2 : ℕ) :=
  highDegreeDeletionSum_le
    (V := V) D N (operationTwoPairCharge D N)
    (operationTwoPairCharge_injective_of_stage_unique D N hunique)
    deletedAt hα_nonneg hdeleted

end

end PCP.Graph
