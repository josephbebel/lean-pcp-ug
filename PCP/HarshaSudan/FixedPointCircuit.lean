import PCP.HarshaSudan.CoefficientBox
import PCP.BGHSV05.ConstraintCircuit.PolynomialCompiler

namespace PCP.HarshaSudan

open scoped BigOperators

noncomputable section

/-- Evaluate a simplex coefficient box at one hardwired point.  The coefficients remain input
wires; only the monomial values are constants. -/
def hsFixedPointEvalAlgCircuit
    {K : Type*} [Field K] [Fintype K] {n dd count : ℕ}
    (slot : HSCoefficientBox n dd → Fin count) (coords : Fin n → K) :
    PCP.BGHSV05.AlgCircuit K count :=
  PCP.BGHSV05.PolynomialCircuit.listSum
    ((Finset.univ : Finset (HSCoefficientBox n dd)).toList.map fun e =>
      if (∑ i, (e i : ℕ)) ≤ dd then
        .mul (.var (slot e))
          (.const ((hsCoefficientMonomial e).prod fun i k => coords i ^ k))
      else .const 0)

/-- The fixed-point coefficient circuit computes exactly the decoded polynomial's value. -/
theorem hsFixedPointEvalAlgCircuit_eval
    {K : Type*} [Field K] [Fintype K] {n dd count : ℕ}
    (slot : HSCoefficientBox n dd → Fin count) (coords : Fin n → K)
    (values : Fin count → K) :
    (hsFixedPointEvalAlgCircuit slot coords).eval values =
      MvPolynomial.eval coords
        (decodeHSCoefficientBox fun e => values (slot e)) := by
  let term : HSCoefficientBox n dd → K := fun e =>
    if (∑ i, (e i : ℕ)) ≤ dd then
      values (slot e) * (hsCoefficientMonomial e).prod (fun i k => coords i ^ k)
    else 0
  have hevalterm : ∀ e : HSCoefficientBox n dd,
      (if (∑ i, (e i : ℕ)) ≤ dd then
        (PCP.BGHSV05.AlgCircuit.var (slot e)).mul
          (PCP.BGHSV05.AlgCircuit.const
            ((hsCoefficientMonomial e).prod fun i k => coords i ^ k))
      else PCP.BGHSV05.AlgCircuit.const 0).eval values = term e := by
    intro e
    by_cases hsimplex : (∑ i, (e i : ℕ)) ≤ dd <;>
      simp [term, hsimplex, PCP.BGHSV05.AlgCircuit.eval]
  have hlist : ∀ s : Finset (HSCoefficientBox n dd),
      (s.toList.map term).sum = ∑ e ∈ s, term e := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
        simp [he]
  rw [hsFixedPointEvalAlgCircuit, PCP.BGHSV05.PolynomialCircuit.eval_listSum]
  simp only [List.map_map]
  have hmap :
      (Finset.univ.toList.map
        ((fun c => c.eval values) ∘ fun e : HSCoefficientBox n dd =>
          if (∑ i, (e i : ℕ)) ≤ dd then
            (PCP.BGHSV05.AlgCircuit.var (slot e)).mul
              (PCP.BGHSV05.AlgCircuit.const
                ((hsCoefficientMonomial e).prod fun i k => coords i ^ k))
          else PCP.BGHSV05.AlgCircuit.const 0)) =
      Finset.univ.toList.map term := by
    apply List.map_congr_left
    intro e he
    exact hevalterm e
  rw [hmap, hlist]
  simp only [decodeHSCoefficientBox, MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hsimplex : (∑ i, (e i : ℕ)) ≤ dd
  · simp [term, hsimplex, MvPolynomial.eval_monomial]
  · simp [term, hsimplex]

/-- One multiply and one add per rectangular-box slot suffice for fixed-point evaluation. -/
theorem hsFixedPointEvalAlgCircuit_size_le
    {K : Type*} [Field K] [Fintype K] {n dd count : ℕ}
    (slot : HSCoefficientBox n dd → Fin count) (coords : Fin n → K) :
    (hsFixedPointEvalAlgCircuit slot coords).size ≤ 4 * (dd + 1) ^ n + 1 := by
  let circuits : List (PCP.BGHSV05.AlgCircuit K count) :=
    (Finset.univ : Finset (HSCoefficientBox n dd)).toList.map fun e =>
      if (∑ i, (e i : ℕ)) ≤ dd then
        .mul (.var (slot e))
          (.const ((hsCoefficientMonomial e).prod fun i k => coords i ^ k))
      else .const 0
  have hcircuit : ∀ c ∈ circuits, c.size ≤ 3 := by
    intro c hc
    simp only [circuits, List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    by_cases hsimplex : (∑ i, (e i : ℕ)) ≤ dd <;>
      simp [hsimplex, PCP.BGHSV05.AlgCircuit.size]
  have hsum : ∀ l : List (PCP.BGHSV05.AlgCircuit K count),
      (∀ c ∈ l, c.size ≤ 3) →
      (PCP.BGHSV05.PolynomialCircuit.listSum l).size ≤ 4 * l.length + 1 := by
    intro l hl
    induction l with
    | nil =>
        simp [PCP.BGHSV05.PolynomialCircuit.listSum, PCP.BGHSV05.AlgCircuit.size]
    | cons c cs ih =>
        have hc := hl c (by simp)
        have hcs : ∀ z ∈ cs, z.size ≤ 3 := by
          intro z hz
          exact hl z (by simp [hz])
        have hrec := ih hcs
        simp only [PCP.BGHSV05.PolynomialCircuit.listSum,
          PCP.BGHSV05.AlgCircuit.size, List.length_cons]
        omega
  change (PCP.BGHSV05.PolynomialCircuit.listSum circuits).size ≤ _
  calc
    (PCP.BGHSV05.PolynomialCircuit.listSum circuits).size ≤
        4 * circuits.length + 1 := hsum circuits hcircuit
    _ = 4 * (dd + 1) ^ n + 1 := by
      simp [circuits, HSCoefficientBox]

end
end PCP.HarshaSudan
