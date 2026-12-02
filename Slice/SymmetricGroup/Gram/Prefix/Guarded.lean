import Slice.SymmetricGroup.Gram.Prefix.Means

/-!
# Raw coefficient mass at a fixed prefix

The sum of the squared raw coefficients of `a` whose first `h` coordinates are the prefix pair
`R, V` equals `n^k / ((h+k)!)²` times the analytic influence `permAnalyticInfluenceLayer a R V`
(`raw_coefficient_prefix_square_sum`).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For `0 < n`, the sum of `raw a (R ++ P, V ++ Q)²` over all `P, Q : Fin k → Fin n` equals
`n^k / ((h+k)!)² · permAnalyticInfluenceLayer a R V`. -/
theorem raw_coefficient_prefix_square_sum {h k n : ℕ} (hn : 0 < n)
    (a : CoefficientArray (h+k) n) (R V : OrderedTuple h n) :
    (∑ P : Fin k → Fin n, ∑ Q : Fin k → Fin n,
      rawCoefficient a (Fin.append R.val P) (Fin.append V.val Q)^2) =
      ((n : ℝ)^k/(Nat.factorial (h+k) : ℝ)^2)*
        permAnalyticInfluenceLayer (Nat.le_add_right h k) a R V := by
  classical
  let guard (S T : Fin (h+k) → Fin n) : Prop :=
    (∀ i, S (Fin.castAdd k i)=R.val i) ∧ (∀ i, T (Fin.castAdd k i)=V.val i)
  let G (S T : Fin (h+k) → Fin n) : ℝ := if guard S T then rawCoefficient a S T^2 else 0
  have hg (S T : OrderedTuple (h+k) n) :
      guard S.val T.val ↔
        orderedTuplePrefixPart (Nat.le_add_right h k) S=R ∧
        orderedTuplePrefixPart (Nat.le_add_right h k) T=V := by
    constructor
    · rintro ⟨hS,hT⟩
      exact ⟨Subtype.ext (funext hS),Subtype.ext (funext hT)⟩
    · rintro ⟨hS,hT⟩
      exact ⟨fun i => congrArg (fun P : OrderedTuple h n => P.val i) hS,
        fun i => congrArg (fun P : OrderedTuple h n => P.val i) hT⟩
  have hraw (S T : OrderedTuple (h+k) n) : rawCoefficient a S.val T.val=a S T := by
    rw [rawCoefficient,dite_eq_left S.property,dite_eq_left T.property]
    rfl
  have hsum : (∑ S : Fin (h+k) → Fin n, ∑ T : Fin (h+k) → Fin n, G S T) =
      ∑ S : OrderedTuple (h+k) n, ∑ T : OrderedTuple (h+k) n,
        if orderedTuplePrefixPart (Nat.le_add_right h k) S=R ∧
          orderedTuplePrefixPart (Nat.le_add_right h k) T=V then a S T^2 else 0 := by
    have hh := raw_coefficient_pair_sum a
      (fun S T => if guard S T then rawCoefficient a S T else 0)
    have hpoint (S T : Fin (h+k) → Fin n) :
        rawCoefficient a S T*(if guard S T then rawCoefficient a S T else 0)=G S T := by
      dsimp only [G]
      split_ifs <;> ring
    simp_rw [hpoint] at hh
    simp only [hg,hraw] at hh
    have hprod (c : ℝ) (p : Prop) [Decidable p] : c*(if p then c else 0)=if p then c^2 else 0 := by
      split_ifs <;> ring
    simp only [hprod] at hh
    exact hh.symm
  have hsplit : (∑ S : Fin (h+k) → Fin n, ∑ T : Fin (h+k) → Fin n, G S T) =
      ∑ P : Fin k → Fin n, ∑ Q : Fin k → Fin n,
        rawCoefficient a (Fin.append R.val P) (Fin.append V.val Q)^2 := by
    rw [← Equiv.sum_comp (Fin.appendEquiv h k)]
    simp only [Fintype.sum_prod_type]
    conv_lhs => enter [2,H,2,P]; rw [← Equiv.sum_comp (Fin.appendEquiv h k)]
    simp only [Fintype.sum_prod_type]
    have hguard (H K : Fin h → Fin n) (P Q : Fin k → Fin n) :
        guard (Fin.append H P) (Fin.append K Q) ↔ H=R.val ∧ K=V.val := by
      simp only [guard,Fin.append_left,funext_iff]
    have he (H : Fin h → Fin n) (P : Fin k → Fin n) :
        (Fin.appendEquiv h k) (H,P)=Fin.append H P := rfl
    simp only [he,G,hguard]
    simp only [ite_and]
    have hs {ι : Type} [Fintype ι] (p : Prop) [Decidable p] (f : ι → ℝ) :
        (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
      split_ifs <;> simp
    simp_rw [hs]
    simp only [sum_ite_eq',mem_univ,ite_true]
  rw [← hsplit,hsum,influence_eq_prefix_sum]
  rw [show h+k-h=k by omega]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf : (Nat.factorial (h+k) : ℝ) ≠ 0 := by positivity
  field_simp

end Slice.SymmetricGroup
