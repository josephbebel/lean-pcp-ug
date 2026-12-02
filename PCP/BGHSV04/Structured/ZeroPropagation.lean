import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-!
# The zero-propagation interpolation step

Equation (4) of *Robust PCPs of Proximity* (§6.2) replaces the condition that a function vanishes
on `F^(j - 1) × H^(m - j + 1)` by a condition on its interpolated extension over
`F^j × H^(m - j)`. This file isolates that one algebraic step (`zeroPropagationStage_iff_succ`)
and chains it over all `m` coordinates (`zeroPropagationFamily_zero_iff_m`): `p₀` vanishes on
`H^m` iff the last function of the family vanishes on all of `F^m`. The nodes are an enumeration
of `H`; the theorems only need the bound `h ≤ |F|`, because coefficient extraction, rather than
distinctness of the nodes, is what recovers the previous stage.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- Equation (4) for coordinate `j`: `q x = ∑_{k < h} p (x[j ↦ nodes k]) · (x j)^k` for every
`x`. -/
def zeroPropagationEquation
    {F : Type*} [CommRing F] {m h : ℕ}
    (nodes : Fin h → F) (j : Fin m)
    (p q : (Fin m → F) → F) : Prop :=
  ∀ x, q x = ∑ k : Fin h,
    p (Function.update x j (nodes k)) * (x j) ^ (k : ℕ)

/-- The function `q` defined from `p` by Equation (4) at coordinate `j`. -/
def zeroPropagationNext
    {F : Type*} [CommRing F] {m h : ℕ}
    (nodes : Fin h → F) (j : Fin m) (p : (Fin m → F) → F) :
    (Fin m → F) → F :=
  fun x => ∑ k : Fin h,
    p (Function.update x j (nodes k)) * (x j) ^ (k : ℕ)

/-- The family `P_0 = p₀, P_1, …, P_m` obtained by applying Equation (4) successively at
coordinates `0, …, m - 1`. Indices beyond `m` return `p₀`, which makes the recursion total. -/
def zeroPropagationFamily
    {F : Type*} [CommRing F] {m h : ℕ}
    (nodes : Fin h → F) (p₀ : (Fin m → F) → F) :
    ℕ → (Fin m → F) → F
  | 0 => p₀
  | s + 1 =>
      if hs : s < m then
        zeroPropagationNext nodes ⟨s, hs⟩ (zeroPropagationFamily nodes p₀ s)
      else p₀

/-- Stage `s` of the zero condition: `p x = 0` whenever every coordinate `x k` with `s ≤ k`
lies in `H = range nodes` (the first `s` coordinates range over all of `F`). -/
def zeroPropagationStage
    {F : Type*} [Zero F] {m h : ℕ}
    (nodes : Fin h → F) (s : ℕ) (p : (Fin m → F) → F) : Prop :=
  ∀ x, (∀ k : Fin m, s ≤ (k : ℕ) → x k ∈ Set.range nodes) → p x = 0

/-- One step of zero propagation: if `q` is obtained from `p` by Equation (4) at coordinate `j`
and `h ≤ |F|`, then `p` satisfies the stage-`j` zero condition iff `q` satisfies the
stage-`j + 1` condition. -/
theorem zeroPropagationStage_iff_succ
    {F : Type*} [Field F] [Fintype F]
    {m h : ℕ} (nodes : Fin h → F) (j : Fin m)
    (hcard : h ≤ Fintype.card F)
    {p q : (Fin m → F) → F}
    (heq : zeroPropagationEquation nodes j p q) :
    zeroPropagationStage nodes (j : ℕ) p ↔
      zeroPropagationStage nodes ((j : ℕ) + 1) q := by
  classical
  unfold zeroPropagationStage
  constructor
  · intro hp x hx
    rw [heq x]
    apply Finset.sum_eq_zero
    intro k hk
    have hpk : p (Function.update x j (nodes k)) = 0 := by
      apply hp
      intro r hr
      by_cases hrj : r = j
      · subst r
        simp [Function.update_self]
      · have hxr : x r ∈ Set.range nodes := hx r (by omega)
        simpa [Function.update_apply, hrj] using hxr
    simp [hpk]
  · intro hq x hx
    rcases hx j (le_refl (j : ℕ)) with ⟨k, hk⟩
    let r : Polynomial F := ∑ k : Fin h,
      Polynomial.C (p (Function.update x j (nodes k))) * Polynomial.X ^ (k : ℕ)
    have hEval : ∀ t : F, r.eval t = 0 := by
      intro t
      have htail : ∀ s : Fin m, ((j : ℕ) + 1) ≤ (s : ℕ) →
          (Function.update x j t) s ∈ Set.range nodes := by
        intro s hs
        have hxs : x s ∈ Set.range nodes := hx s (by omega)
        have hsj : s ≠ j := by omega
        simpa [Function.update_apply, hsj] using hxs
      have hqt := hq (Function.update x j t) htail
      calc
        r.eval t = ∑ k : Fin h,
            p (Function.update x j (nodes k)) * t ^ (k : ℕ) := by
          rw [show r = ∑ k : Fin h,
            Polynomial.C (p (Function.update x j (nodes k))) * Polynomial.X ^ (k : ℕ) by rfl]
          rw [Polynomial.eval_finsetSum]
          simp
        _ = q (Function.update x j t) := by
          rw [heq]
          simp
        _ = 0 := hqt
    have hdeg : r.natDegree < Fintype.card F := by
      by_cases hr : r = 0
      · simpa [hr] using (Fintype.card_pos : 0 < Fintype.card F)
      · have hh : 0 < h := by
          by_contra hh
          have hh0 : h = 0 := Nat.eq_zero_of_not_pos hh
          subst h
          simp [r] at hr
        have hsum : r.natDegree ≤ h - 1 := by
          dsimp [r]
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro a ha
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
        omega
    have hrzero : r = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero r
        Function.injective_id hEval hdeg
    have hcoeff : r.coeff (k : ℕ) = p (Function.update x j (nodes k)) := by
      dsimp [r]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro a ha hak
        by_cases hka : (k : ℕ) = (a : ℕ)
        · exact (hak (Fin.ext hka.symm)).elim
        · simp [hka]
      · simp
    have hpk : p (Function.update x j (nodes k)) = 0 := by
      have hzero : r.coeff (k : ℕ) = 0 := by simp [hrzero]
      rw [hcoeff] at hzero
      exact hzero
    have hupdate : Function.update x j (nodes k) = x := by
      funext s
      by_cases hsj : s = j
      · subst s
        simp [hk]
      · simp [hsj]
    rw [← hupdate]
    exact hpk

theorem zeroPropagationFamily_succ_equation
    {F : Type*} [CommRing F]
    {m h : ℕ} (nodes : Fin h → F) (p₀ : (Fin m → F) → F) (j : Fin m) :
    zeroPropagationEquation nodes j
      (zeroPropagationFamily nodes p₀ (j : ℕ))
      (zeroPropagationFamily nodes p₀ ((j : ℕ) + 1)) := by
  intro x
  simp [zeroPropagationFamily, zeroPropagationNext, j.isLt]

/-- For any family related by Equation (4) at each coordinate, `P 0` vanishes on `H^m` iff `P m`
vanishes on all of `F^m`. -/
theorem zeroPropagationStage_zero_iff_m
    {F : Type*} [Field F] [Fintype F]
    {m h : ℕ} (nodes : Fin h → F) (hcard : h ≤ Fintype.card F)
    (P : ℕ → (Fin m → F) → F)
    (heq : ∀ j : Fin m,
      zeroPropagationEquation nodes j (P (j : ℕ)) (P ((j : ℕ) + 1))) :
    zeroPropagationStage nodes 0 (P 0) ↔
      zeroPropagationStage nodes m (P m) := by
  have hstep (s : ℕ) (hs : s < m) :
      zeroPropagationStage nodes s (P s) ↔
        zeroPropagationStage nodes (s + 1) (P (s + 1)) := by
    let j : Fin m := ⟨s, hs⟩
    have h := zeroPropagationStage_iff_succ nodes j hcard (heq j)
    simpa [j] using h
  have hchain : ∀ t : ℕ, t ≤ m →
      (zeroPropagationStage nodes 0 (P 0) ↔
        zeroPropagationStage nodes t (P t)) := by
    intro t
    induction t with
    | zero =>
        simp
    | succ t iht =>
        exact fun ht =>
          (iht (by omega)).trans (hstep t (by omega))
  exact hchain m (le_refl m)

/-- `p₀` vanishes on `H^m` iff the final member `zeroPropagationFamily nodes p₀ m` vanishes on
`F^m`. -/
theorem zeroPropagationFamily_zero_iff_m
    {F : Type*} [Field F] [Fintype F]
    {m h : ℕ} (nodes : Fin h → F) (hcard : h ≤ Fintype.card F)
    (p₀ : (Fin m → F) → F) :
    zeroPropagationStage nodes 0 (zeroPropagationFamily nodes p₀ 0) ↔
      zeroPropagationStage nodes m (zeroPropagationFamily nodes p₀ m) := by
  apply zeroPropagationStage_zero_iff_m nodes hcard (zeroPropagationFamily nodes p₀)
  exact zeroPropagationFamily_succ_equation nodes p₀

end

end
end PCP.BGHSV04
