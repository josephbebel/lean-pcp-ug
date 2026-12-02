import Slice.SymmetricGroup.Gram.Prefix.Means

/-!
# Coefficient pairings through conditional means

The pairing `E[f_A f_b]` of a degree-`d` coefficient representation with that of a normalized
degree-`k` array `b` is an average of `A S T` against the conditional means of `f_b` at the prefix
pair `S, T`. Expanding those means with `normalized_prefix_mean_eq_parts` writes the pairing
exactly as a sum over head sizes `h ≤ k` of coefficients of `b` read on coordinates of `S` and `T`
(`coefficient_pairing_prefix_parts`).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For `d + k ≤ m` and normalized `b` of degree `k`, `(m)_d · E[f_A f_b]` equals the sum over
`h ≤ k` of `C(k, h) / (m-d)^{(k-h)}` times
`∑_{I, P, Q} ∑_{S, T} A S T · raw b (S ∘ (I ++ P), T ∘ (I ++ Q))`, where
`I : Fin h → Fin d` is shared by both sides and `P, Q : Fin (k-h) → Fin d` are independent. -/
theorem coefficient_pairing_prefix_parts {d k m : ℕ} (hn : d+k ≤ m)
    (A : CoefficientArray d m) (b : CoefficientArray k m) (hb : IsNormalizedArray k b) :
    (m.descFactorial d : ℝ)*
      ((∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation b π)/
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) =
      ∑ h : Fin (k+1),
        let hd : h.val+(k-h.val)=k := Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)
        ((k.choose h.val : ℝ)/((m-d).descFactorial (k-h.val) : ℝ))*
          ∑ I : Fin h.val → Fin d, ∑ P : Fin (k-h.val) → Fin d,
            ∑ Q : Fin (k-h.val) → Fin d,
              ∑ S : OrderedTuple d m, ∑ T : OrderedTuple d m,
                A S T*rawCoefficient b
                  (fun i => S.val (Fin.append I P (Fin.cast hd.symm i)))
                  (fun i => T.val (Fin.append I Q (Fin.cast hd.symm i))) := by
  classical
  let c (h : Fin (k+1)) : ℝ := (k.choose h.val : ℝ)/((m-d).descFactorial (k-h.val) : ℝ)
  let K (h : Fin (k+1)) (I : Fin h.val → Fin d)
      (P Q : Fin (k-h.val) → Fin d) (S T : OrderedTuple d m) : ℝ :=
    rawCoefficient b
      (fun i => S.val (Fin.append I P (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)).symm i)))
      (fun i => T.val (Fin.append I Q (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)).symm i)))
  have happend {h t : ℕ} (X : Fin d → Fin m) (I : Fin h → Fin d)
      (P : Fin t → Fin d) :
      Fin.append (fun r => X (I r)) (fun r => X (P r)) = (fun q => X (Fin.append I P q)) := by
    funext q
    refine Fin.addCases (fun r => ?_) (fun r => ?_) q <;>
      simp only [Fin.append_left,Fin.append_right]
  have hcond (S T : OrderedTuple d m) :
      permConditionalMeanArray d m (coefficientRepresentation b) S T =
        ∑ h : Fin (k+1), c h*∑ I, ∑ P, ∑ Q, K h I P Q S T := by
    rw [permConditionalMeanArray_eq_prefix_mean]
    have hh := normalized_prefix_mean_eq_parts (by omega : k ≤ m-d) b hb S T
    dsimp only at hh
    simp_rw [rawCoefficient_cast,happend] at hh
    exact hh
  have hswap {ι : Type} [Fintype ι] (f : ι → OrderedTuple d m → OrderedTuple d m → ℝ) :
      (∑ S : OrderedTuple d m, ∑ T : OrderedTuple d m, A S T*∑ z : ι, f z S T) =
        ∑ z : ι, ∑ S : OrderedTuple d m, ∑ T : OrderedTuple d m, A S T*f z S T := by
    simp only [mul_sum]
    conv_lhs => enter [2,S]; rw [sum_comm]
    rw [sum_comm]
  have hweighted (h : Fin (k+1)) :
      (∑ S : OrderedTuple d m, ∑ T : OrderedTuple d m,
        A S T*(c h*∑ I, ∑ P, ∑ Q, K h I P Q S T)) =
      c h*∑ I, ∑ P, ∑ Q, ∑ S : OrderedTuple d m, ∑ T : OrderedTuple d m,
        A S T*K h I P Q S T := by
    simp_rw [mul_left_comm (A _ _) (c h)]
    simp only [← mul_sum]
    apply congrArg (fun z : ℝ => c h*z)
    have hh := hswap (fun (z : (Fin h.val → Fin d) ×
      (Fin (k-h.val) → Fin d) × (Fin (k-h.val) → Fin d)) S T =>
        K h z.1 z.2.1 z.2.2 S T)
    simpa only [Fintype.sum_prod_type] using hh
  have hexpand :
      (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation b π) =
      (Nat.factorial (m-d) : ℝ)*
        ∑ h : Fin (k+1), c h*∑ I, ∑ P, ∑ Q,
          ∑ S : OrderedTuple d m, ∑ T : OrderedTuple d m, A S T*K h I P Q S T := by
    rw [permConditionalMeanArray_pairing,coefficientPairing_apply]
    simp_rw [hcond]
    rw [hswap]
    simp_rw [hweighted]
  have hfact : (Nat.factorial m : ℝ) =
      (m.descFactorial d : ℝ)*(Nat.factorial (m-d) : ℝ) := by
    exact_mod_cast (by simpa only [mul_comm] using
      (Nat.factorial_mul_descFactorial (n := m) (k := d) (by omega)).symm)
  simp only [Fintype.card_perm,Fintype.card_fin]
  rw [hexpand,hfact]
  have hD : (m.descFactorial d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : d ≤ m)).ne'
  have hF : (Nat.factorial (m-d) : ℝ) ≠ 0 := by positivity
  dsimp only [c,K]
  field_simp

end Slice.SymmetricGroup
