import Slice.SymmetricGroup.Gram.Prefix.Guarded

/-!
# Coefficient mass of fixed-head parts and their normalized top

The sum of squared coefficients of a fixed-head part `coefficientPrefixPart a R V` is bounded by
the analytic influences of `a` at the sub-prefixes of size `h` (`coefficientPrefixPart_mass_le`):
Cauchy–Schwarz over the head placements, then an injection of the resulting raw coefficients into
the coefficients of `a` with that head, whose mass `raw_coefficient_prefix_square_sum` computes.
From this, a fixed-head part of degree `k + 1` is a normalized top component plus a function of
degree at most `k`, with the second moment of the top bounded by the same influences
(`exists_coefficientPrefixPart_top_le`).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For `0 < n`, the sum of squared coefficients of `coefficientPrefixPart a R V` is at most
`C(h+k, h)² s^h n^k / ((h+k)!)²` times `∑_H permAnalyticInfluenceLayer a (R ∘ H) (V ∘ H)`, the sum
over sub-prefixes `H` of size `h`. -/
theorem coefficientPrefixPart_mass_le {h k s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray (h+k) n) (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple k (n-s), ∑ T : OrderedTuple k (n-s), coefficientPrefixPart a R V S T^2) ≤
      (((h+k).choose h : ℝ)^2*(s : ℝ)^h*(n : ℝ)^k/(Nat.factorial (h+k) : ℝ)^2)*
        ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (Nat.le_add_right h k) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
  classical
  let d := h+k
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  let F (I : Fin h → Fin s) : ℝ := ∑ S : Fin k → Fin (n-s), ∑ T : Fin k → Fin (n-s),
    rawCoefficient a (Fin.append (fun i => R.val (I i)) (fun j => U (S j)))
      (Fin.append (fun i => V.val (I i)) (fun j => W (T j)))^2
  have hbad (I : Fin h → Fin s) (hI : ¬Function.Injective I) : F I=0 := by
    have hnoninj (S : Fin k → Fin (n-s)) :
        ¬Function.Injective (Fin.append (fun i => R.val (I i)) (fun j => U (S j))) := by
      intro hh
      apply hI
      intro i j hij
      apply (Fin.append_injective_iff.mp hh).1
      exact congrArg R.val hij
    simp only [F,rawCoefficient,dite_eq_right (hnoninj _),zero_pow (by decide : 2 ≠ 0),sum_const_zero]
  have hordered : (∑ I : Fin h → Fin s, F I)=∑ H : OrderedTuple h s, F H.val := by
    change _ = ∑ H : {I : Fin h → Fin s // Function.Injective I}, F H.val
    rw [← sum_subtype (s := (univ : Finset (Fin h → Fin s)).filter Function.Injective)
      (by simp) F,sum_filter]
    apply sum_congr rfl
    intro I hI
    by_cases hi : Function.Injective I
    · simp only [hi,ite_true]
    · simp only [hi,ite_false,hbad I hi]
  have hselect (H : OrderedTuple h s) :
      F H.val ≤ ((n : ℝ)^k/(Nat.factorial d : ℝ)^2)*
        permAnalyticInfluenceLayer (Nat.le_add_right h k) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
    let HR : OrderedTuple h n := ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
    let HV : OrderedTuple h n := ⟨fun i => V.val (H.val i),V.property.comp H.property⟩
    let X := (Fin k → Fin (n-s)) × (Fin k → Fin (n-s))
    let Y := (Fin k → Fin n) × (Fin k → Fin n)
    let f : X → Y := fun z => ((fun i => U (z.1 i)),(fun i => W (z.2 i)))
    have hf : Function.Injective f := by
      intro z z' hz
      apply Prod.ext
      · funext i
        apply (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩).injective
        exact congrFun (Prod.mk.inj hz).1 i
      · funext i
        apply (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩).injective
        exact congrFun (Prod.mk.inj hz).2 i
    have hh := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
      (f := fun z => rawCoefficient a (Fin.append HR.val (f z).1) (Fin.append HV.val (f z).2)^2)
      (g := fun z => rawCoefficient a (Fin.append HR.val z.1) (Fin.append HV.val z.2)^2) f
      (fun x hx y hy hxy => hf hxy) (subset_univ _)
      (by intro z hz; exact le_rfl) (by intro z hz hnot; positivity)
    simp only [X,Y,f,Fintype.sum_prod_type] at hh
    exact hh.trans_eq (raw_coefficient_prefix_square_sum hn a HR HV)
  let C : ℝ := ((h+k).choose h : ℝ)^2*(s : ℝ)^h
  have hpoint (S T : Fin k → Fin (n-s)) :
      rawCoefficient (coefficientPrefixPart a R V) S T^2 ≤ C*∑ I : Fin h → Fin s,
        rawCoefficient a (Fin.append (fun i => R.val (I i)) (fun j => U (S j)))
          (Fin.append (fun i => V.val (I i)) (fun j => W (T j)))^2 := by
    rw [rawCoefficient_coefficientPrefixPart,mul_pow]
    have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin h → Fin s))
      (fun I => rawCoefficient a
        (Fin.append (fun i => R.val (I i)) (fun j => U (S j)))
        (Fin.append (fun i => V.val (I i)) (fun j => W (T j)))) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_pow] at hh
    dsimp only [C]
    have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg ((h+k).choose h : ℝ))
    convert hh' using 1
    ring
  have hsum : (∑ S : OrderedTuple k (n-s), ∑ T : OrderedTuple k (n-s), coefficientPrefixPart a R V S T^2) ≤
      C*∑ I : Fin h → Fin s, F I := by
    rw [← raw_coefficient_square_sum]
    calc
      _ ≤ ∑ S : Fin k → Fin (n-s), ∑ T : Fin k → Fin (n-s), C*∑ I : Fin h → Fin s,
          rawCoefficient a (Fin.append (fun i => R.val (I i)) (fun j => U (S j)))
            (Fin.append (fun i => V.val (I i)) (fun j => W (T j)))^2 :=
        sum_le_sum (fun S hS => sum_le_sum (fun T hT => hpoint S T))
      _ = _ := by
        simp only [F,mul_sum]
        conv_lhs => enter [2,S]; rw [sum_comm]
        rw [sum_comm]
  rw [hordered] at hsum
  have hselected := sum_le_sum (fun H (hH : H ∈ (univ : Finset (OrderedTuple h s))) => hselect H)
  simp only [← mul_sum] at hselected
  have hscaled := mul_le_mul_of_nonneg_left hselected (by dsimp only [C]; positivity : 0 ≤ C)
  exact hsum.trans (by
    convert hscaled using 1
    dsimp only [C,d]
    ring)

/-- For coordinate-symmetric `a` and `4(k+1) ≤ n - s`, the representation of a fixed-head part of
degree `k + 1` is `coefficientRepresentation b + G` with `b` normalized of degree `k + 1` and `G` of
degree at most `k`, where the second moment of `coefficientRepresentation b` is at most
`2 (k+1)! / (n-s)^{(k+1)}` times the bound of `coefficientPrefixPart_mass_le`. -/
theorem exists_coefficientPrefixPart_top_le {h k s n : ℕ}
    (hn : 4*(k+1) ≤ n-s) (a : CoefficientArray (h+(k+1)) n)
    (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    ∃ (b : CoefficientArray (k+1) (n-s)) (G : Equiv.Perm (Fin (n-s)) → ℝ),
      IsNormalizedArray (k+1) b ∧ G∈permDegreeLE (n-s) k ∧
      coefficientRepresentation (coefficientPrefixPart (h := h) (k := k+1) a R V)=coefficientRepresentation b+G ∧
      (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation b π^2) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
          (2*(Nat.factorial (k+1) : ℝ)/((n-s).descFactorial (k+1) : ℝ))*
            ((((h+(k+1)).choose h : ℝ)^2*(s : ℝ)^h*(n : ℝ)^(k+1)/
              (Nat.factorial (h+(k+1)) : ℝ)^2)*
              ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (Nat.le_add_right h (k+1)) a
                ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
                ⟨fun i => V.val (H.val i),V.property.comp H.property⟩) := by
  classical
  obtain ⟨b,G,hb,hG,hrep,hS⟩ := exists_normalized_top_component_le hn
    (coefficientPrefixPart (h := h) (k := k+1) a R V)
    (isCoordinateSymmetric_coefficientPrefixPart (h := h) (k := k+1) a ha R V)
  refine ⟨b,G,hb,hG,hrep,?_⟩
  have hmass := coefficientPrefixPart_mass_le (by omega : 0 < n) a R V
  have hbound := hS.trans (mul_le_mul_of_nonneg_left hmass
    (by positivity : 0 ≤ 2*(Nat.factorial (k+1) : ℝ)*(Nat.factorial (n-s-(k+1)) : ℝ)))
  have hN : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (n-s))) := by positivity
  have hD : (0 : ℝ) < ((n-s).descFactorial (k+1) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : k+1 ≤ n-s)
  have hfact : (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) =
      ((n-s).descFactorial (k+1) : ℝ)*(Nat.factorial (n-s-(k+1)) : ℝ) := by
    simp only [Fintype.card_perm,Fintype.card_fin]
    exact_mod_cast (by simpa only [mul_comm] using
      (Nat.factorial_mul_descFactorial (n := n-s) (k := k+1) (by omega)).symm)
  have hh := div_le_div_of_nonneg_right hbound hN.le
  rw [hfact] at hh ⊢
  convert hh using 1
  have hF : (Nat.factorial (n-s-(k+1)) : ℝ) ≠ 0 := by positivity
  field_simp

end Slice.SymmetricGroup
