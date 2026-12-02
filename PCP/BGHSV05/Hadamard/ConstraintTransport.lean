import PCP.BGHSV05.Hadamard.ConsistencyBlock

/-!
# Transporting a circuit's `GF(2)` constraint system onto a uniform variable index

`PCP.BGHSV05.gf2Constraint C` lives on `Fin C.numVars`, but the Hadamard PCP of proximity's proof
length and random tape have to be fixed **before** the circuit family is: they may depend on `K`
and `gates` only. The hypothesis `∀ x, (Cf x).numVars = K + gates` of the terminal base test makes
the two index types equal, and this file performs the transport once, so that the verifier can
work uniformly on `Fin (K + gates)`.

The transport is a pullback of coefficient triples along a reindexing
(`PCP.BGHSV05.GF2Constraint.comap`), together with the two directions of satisfaction it preserves
(`PCP.BGHSV05.gf2FullySat_of_circuitConstraints`, `PCP.BGHSV05.circuitConstraints_holds`) and the
identification of the circuit's *input* wires inside the uniform index
(`PCP.BGHSV05.gf2Input_eq_decide_coordIdx`).
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped BigOperators

/-! ## Pulling a constraint back along a reindexing -/

/-- Pull a `GF(2)` quadratic constraint back along a reindexing of the variables. -/
def GF2Constraint.comap {ι ι' : Type*} (e : ι → ι') (c : GF2Constraint ι') : GF2Constraint ι where
  const := c.const
  lin := fun i => c.lin (e i)
  quad := fun ij => c.quad (e ij.1, e ij.2)

/-- Pulling back a constraint reindexes its evaluation. -/
theorem GF2Constraint.eval_comap {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (c : GF2Constraint ι') (a : ι → ZMod 2) :
    (GF2Constraint.comap e c).eval a = c.eval (fun j => a (e.symm j)) := by
  classical
  have h1 : (∑ i : ι, c.lin (e i) * a i) = ∑ j : ι', c.lin j * a (e.symm j) := by
    rw [← Equiv.sum_comp e (fun j => c.lin j * a (e.symm j))]
    exact Finset.sum_congr rfl (fun i _ => by rw [Equiv.symm_apply_apply])
  have h2 : (∑ ij : ι × ι, c.quad (e ij.1, e ij.2) * (a ij.1 * a ij.2))
      = ∑ jk : ι' × ι', c.quad jk * (a (e.symm jk.1) * a (e.symm jk.2)) := by
    rw [← Equiv.sum_comp (e.prodCongr e)
      (fun jk => c.quad jk * (a (e.symm jk.1) * a (e.symm jk.2)))]
    refine Finset.sum_congr rfl (fun ij _ => ?_)
    show c.quad (e ij.1, e ij.2) * (a ij.1 * a ij.2)
      = c.quad (e ij.1, e ij.2) * (a (e.symm (e ij.1)) * a (e.symm (e ij.2)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  unfold GF2Constraint.eval GF2Constraint.comap Codes.Hadamard.quadraticPolynomialEval
  simp only []
  rw [h1, h2]

/-- Satisfaction transports along the reindexing. -/
theorem GF2Constraint.holds_comap_iff {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (c : GF2Constraint ι') (a : ι → ZMod 2) :
    (GF2Constraint.comap e c).holds a ↔ c.holds (fun j => a (e.symm j)) := by
  unfold GF2Constraint.holds
  rw [GF2Constraint.eval_comap]

/-! ## The circuit's system on the uniform index `Fin (K + gates)` -/

/-- The circuit's arithmetized `GF(2)` system, transported onto `Fin (K + gates)` and indexed by
`Option (Fin gates)`. Both index types are fixed by `K` and `gates` alone, which is what the
verifier's random tape needs. -/
def circuitConstraints {K gates : ℕ} (C : PCP.Circuit K) (h : C.numVars = K + gates) :
    Option (Fin gates) → GF2Constraint (Fin (K + gates)) :=
  fun o => GF2Constraint.comap (finCongr h.symm)
    (gf2Constraint C (o.map (finCongr (show gates = C.numVars - K by omega))))

/-- **Soundness of the transport.** An assignment of the uniform index satisfying every
transported constraint gives, after reindexing, an assignment satisfying the circuit's own
system. -/
theorem gf2FullySat_of_circuitConstraints {K gates : ℕ} (C : PCP.Circuit K)
    (h : C.numVars = K + gates) {a : Fin (K + gates) → ZMod 2}
    (ha : ∀ o, (circuitConstraints C h o).holds a) :
    GF2FullySat C (fun j => a (finCongr h j)) := by
  classical
  have hg : gates = C.numVars - K := by omega
  have hsym : ∀ j : Fin C.numVars, (finCongr h.symm).symm j = finCongr h j :=
    fun j => Fin.ext rfl
  intro idx
  have hkey : ∀ o : Option (Fin gates),
      (gf2Constraint C (o.map (finCongr hg))).holds (fun j => a (finCongr h j)) := by
    intro o
    have := (GF2Constraint.holds_comap_iff (finCongr h.symm)
      (gf2Constraint C (o.map (finCongr hg))) a).mp (ha o)
    simpa only [hsym] using this
  cases idx with
  | none => exact hkey none
  | some u =>
      have hmap : (some (finCongr hg.symm u)).map (finCongr hg) = some u := by
        simp only [Option.map_some]
        exact congrArg some (Fin.ext rfl)
      have := hkey (some (finCongr hg.symm u))
      rwa [hmap] at this

/-- **Completeness of the transport.** An assignment satisfying the circuit's own system
satisfies every transported constraint. -/
theorem circuitConstraints_holds {K gates : ℕ} (C : PCP.Circuit K) (h : C.numVars = K + gates)
    {a' : Fin C.numVars → ZMod 2} (ha : GF2FullySat C a') (o : Option (Fin gates)) :
    (circuitConstraints C h o).holds (fun i => a' (finCongr h.symm i)) := by
  classical
  refine (GF2Constraint.holds_comap_iff (finCongr h.symm) _ _).mpr ?_
  have hrw : (fun j => (fun i => a' (finCongr h.symm i)) ((finCongr h.symm).symm j)) = a' := by
    funext j
    exact congrArg a' (Fin.ext rfl)
  rw [hrw]
  exact ha _

/-! ## The circuit's input wires inside the uniform index -/

/-- The `i`-th input wire of the circuit, as a variable of the uniform index `Fin (K + gates)`. -/
def coordIdx (K gates : ℕ) (i : Fin K) : Fin (K + gates) := ⟨(i : ℕ), by omega⟩

/-- The Boolean input decoded from a uniform-index assignment reads exactly the coordinates
`coordIdx`. -/
theorem gf2Input_eq_decide_coordIdx {K gates : ℕ} (C : PCP.Circuit K) (h : C.numVars = K + gates)
    (a : Fin (K + gates) → ZMod 2) (i : Fin K) :
    gf2Input C (fun j => a (finCongr h j)) i = decide (a (coordIdx K gates i) = 1) := by
  unfold gf2Input
  exact congrArg (fun z => decide (z = 1)) (congrArg a (Fin.ext rfl))

end

end
end PCP.BGHSV05
