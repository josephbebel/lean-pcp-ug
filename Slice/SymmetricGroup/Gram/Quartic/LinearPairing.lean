import Slice.SymmetricGroup.Gram.Quartic.LinearBoundary

/-!
# Correlation of a fixed-head part with a linear statistic

For a normalized coefficient array `a` of degree `h + (k+1)` and a prefix pair `(R, V)`, this file
bounds the squared correlation of the `h`-head part
`coefficientPrefixPart (h := h) (k := k+1) a R V` with a linear statistic `π ↦ ∑ᵢ B i (π i)`
whose matrix has zero row and column sums (`coefficientPrefixPart_linear_pairing_sq_le`), and
deduces a bound on the linear layer of the part's layered normalized representation
(`coefficientPrefixPart_linear_layer_le`). It also proves that in a layered normalized
representation each layer is the orthogonal projection of the function onto it
(`layered_representation_pairing_layer_eq`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- If `k + 2 ≤ n - s` and `B` has zero row and column sums, the squared correlation over `S_{n-s}`
of the `h`-head part with `π ↦ ∑ᵢ B i (π i)` is at most
`4(k+1)^4 / ((n-s)^{(k+1)})² · C(h+k+1, h)² s^(h+2k) n^(k+1) / ((h+k+1)!)²
· (∑_{|H| = h} I^A_{R_H,V_H}) · ∑_{x,y} B x y²`, with `(n-s)^{(k+1)} = (n-s).descFactorial (k+1)`.
The correlation is a sum of `(k+1)²` single-coordinate pairings, each bounded by
`coefficientPrefixPart_linear_coordinate_sq_le`. -/
theorem coefficientPrefixPart_linear_pairing_sq_le {h k s n : ℕ}
    (hn : k+2 ≤ n-s) (hn0 : 0 < n)
    (a : CoefficientArray (h+(k+1)) n) (ha : IsNormalizedArray (h+(k+1)) a)
    (R V : OrderedTuple s n) (B : Fin (n-s) → Fin (n-s) → ℝ)
    (hrow : ∀ i, ∑ j, B i j=0) (hcol : ∀ j, ∑ i, B i j=0) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientPrefixPart (h := h) (k := k+1) a R V) π*
      (∑ i : Fin (n-s), B i (π i)))/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (4*((k+1 : ℕ) : ℝ)^4/((n-s).descFactorial (k+1) : ℝ)^2)*
        (((h+(k+1)).choose h : ℝ)^2*(s : ℝ)^(h+2*k)*(n : ℝ)^(k+1)/
          (Nat.factorial (h+(k+1)) : ℝ)^2)*
        (∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)*
          ∑ x : Fin (n-s), ∑ y : Fin (n-s), B x y^2 := by
  classical
  let m := n-s
  let A := coefficientPrefixPart (h := h) (k := k+1) a R V
  let L : Equiv.Perm (Fin m) → ℝ := fun π => ∑ i : Fin m, B i (π i)
  let K (r t : Fin (k+1)) : ℝ := ∑ S : OrderedTuple (k+1) m, ∑ T : OrderedTuple (k+1) m, A S T*B (S.val r) (T.val t)
  let C : ℝ := (((h+(k+1)).choose h : ℝ)^2*(s : ℝ)^(h+2*k)*(n : ℝ)^(k+1)/
      (Nat.factorial (h+(k+1)) : ℝ)^2)*
    (∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
      ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
      ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)*
    ∑ x : Fin m, ∑ y : Fin m, B x y^2
  let p : ℝ := (m-(k+1) : ℕ)
  let D : ℝ := m.descFactorial (k+1)
  let H : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*L π)/
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hI : 0 ≤ ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
      ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
      ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
    apply sum_nonneg
    intro H hH
    unfold permAnalyticInfluenceLayer
    positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp : 1 ≤ p := by dsimp only [p]; exact_mod_cast (show 1 ≤ m-(k+1) by dsimp [m]; omega)
  have hp0 : 0 < p := by linarith
  have hD : 0 < D := by
    dsimp only [D]
    exact_mod_cast Nat.descFactorial_pos.mpr (show k+1 ≤ m by dsimp [m]; omega)
  have hK (r t : Fin (k+1)) : K r t^2 ≤ C :=
    coefficientPrefixPart_linear_coordinate_sq_le hn0 a ha R V r t B
  have hentry (S T : OrderedTuple (k+1) m) :
      (∑ π : Equiv.Perm (Fin m), permMonomial S T π*L π) =
        (Nat.factorial (m-(k+1)) : ℝ)*((∑ i : Fin (k+1), B (S.val i) (T.val i))+
          (1/p)*(∑ i : Fin (k+1), ∑ j : Fin (k+1), B (S.val i) (T.val j))) := by
    have h := normalized_linear_prefix_mean (by dsimp [m]; omega : 1 ≤ m-(k+1)) B hrow hcol S T
    change (∑ π : Equiv.Perm (Fin (m-(k+1))), L (prefixExtendPermutation S T π)) /
      (Fintype.card (Equiv.Perm (Fin (m-(k+1)))) : ℝ)=_ at h
    rw [← permConditionalMeanArray_eq_prefix_mean] at h
    dsimp only [permConditionalMeanArray] at h
    have h' := (div_eq_iff (by positivity : (Nat.factorial (m-(k+1)) : ℝ) ≠ 0)).mp h
    exact h'.trans (mul_comm _ _)
  let U : ℝ := ∑ i : Fin (k+1), K i i
  let W : ℝ := ∑ i : Fin (k+1), ∑ j : Fin (k+1), K i j
  have hexpand : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*L π) =
      (Nat.factorial (m-(k+1)) : ℝ)*(U+(1/p)*W) := by
    have hswap {ι : Type} [Fintype ι] (f : ι → OrderedTuple (k+1) m → OrderedTuple (k+1) m → ℝ) :
        (∑ S : OrderedTuple (k+1) m, ∑ T : OrderedTuple (k+1) m, A S T*∑ z : ι, f z S T) =
          ∑ z : ι, ∑ S : OrderedTuple (k+1) m, ∑ T : OrderedTuple (k+1) m, A S T*f z S T := by
      simp only [mul_sum]
      conv_lhs => enter [2,S]; rw [sum_comm]
      rw [sum_comm]
    have hU := hswap (fun (i : Fin (k+1)) S T => B (S.val i) (T.val i))
    have hW := hswap (fun (z : Fin (k+1) × Fin (k+1)) S T => B (S.val z.1) (T.val z.2))
    change (∑ S : OrderedTuple (k+1) m, ∑ T : OrderedTuple (k+1) m, A S T*∑ i : Fin (k+1), B (S.val i) (T.val i))=U at hU
    simp only [Fintype.sum_prod_type] at hW
    change (∑ S : OrderedTuple (k+1) m, ∑ T : OrderedTuple (k+1) m, A S T*(∑ i : Fin (k+1), ∑ j : Fin (k+1), B (S.val i) (T.val j)))=W at hW
    calc
      _ = ∑ S : OrderedTuple (k+1) m, ∑ T : OrderedTuple (k+1) m,
          A S T*∑ π : Equiv.Perm (Fin m), permMonomial S T π*L π := by
        change (∑ π : Equiv.Perm (Fin m),
          (∑ S : OrderedTuple (k+1) m, ∑ T : OrderedTuple (k+1) m, A S T*permMonomial S T π)*L π)=_
        simp only [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro S hS
        rw [sum_comm]
        simp only [mul_assoc,mul_sum]
      _ = _ := by
        simp_rw [hentry]
        have hpoint (x y z : ℝ) : x*((Nat.factorial (m-(k+1)) : ℝ)*(y+(1/p)*z)) =
            (Nat.factorial (m-(k+1)) : ℝ)*(x*y)+((Nat.factorial (m-(k+1)) : ℝ)*(1/p))*(x*z) := by ring
        simp_rw [hpoint]
        simp only [sum_add_distrib,← mul_sum]
        rw [hU,hW]
        ring
  have hf : (Nat.factorial m : ℝ)=D*(Nat.factorial (m-(k+1)) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := k+1) (by dsimp [m]; omega)
    dsimp only [D]
    exact_mod_cast (by simpa only [mul_comm] using h.symm)
  have hmoment : D*H=U+(1/p)*W := by
    dsimp only [H]
    simp only [Fintype.card_perm,Fintype.card_fin]
    rw [hexpand,hf]
    field_simp
  have hsum_bound {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i^2 ≤ C) :
      (∑ i, f i)^2 ≤ (Fintype.card ι : ℝ)^2*C := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) f (fun _ => (1 : ℝ))
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset ι)) => hf i)
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hcs hb
    have hmul := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ Fintype.card ι)
    nlinarith only [hcs,hmul]
  have hU : U^2 ≤ ((k+1 : ℕ) : ℝ)^2*C := by
    simpa only [Fintype.card_fin] using hsum_bound (fun i : Fin (k+1) => K i i) (fun i => hK i i)
  have hW : W^2 ≤ ((k+1 : ℕ) : ℝ)^4*C := by
    have hh := hsum_bound (fun z : Fin (k+1) × Fin (k+1) => K z.1 z.2) (fun z => hK z.1 z.2)
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type] at hh
    convert hh using 1
    ring
  have hkR : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast (show 1 ≤ k+1 by omega)
  have hk2 : ((k+1 : ℕ) : ℝ)^2 ≤ ((k+1 : ℕ) : ℝ)^4 := by
    have hh : 0 ≤ ((k+1 : ℕ) : ℝ)^2*(((k+1 : ℕ) : ℝ)^2-1) :=
      mul_nonneg (sq_nonneg _) (by nlinarith only [hkR,sq_nonneg (((k+1 : ℕ) : ℝ)-1)])
    nlinarith only [hh]
  have hUC : U^2 ≤ ((k+1 : ℕ) : ℝ)^4*C :=
    hU.trans (mul_le_mul_of_nonneg_right hk2 hC)
  have hβ : 0 ≤ 1/p ∧ 1/p ≤ 1 := ⟨by positivity,(div_le_one hp0).mpr hp⟩
  have hβsq : (1/p)^2 ≤ (1 : ℝ) := by nlinarith only [hβ.1,hβ.2]
  have hcombined : (D*H)^2 ≤ 4*((k+1 : ℕ) : ℝ)^4*C := by
    rw [hmoment]
    calc
      _ ≤ 2*U^2+2*(1/p)^2*W^2 := by nlinarith [sq_nonneg (U-(1/p)*W)]
      _ ≤ 2*U^2+2*W^2 := by gcongr; linarith only [hβsq]
      _ ≤ _ := by linarith only [hUC,hW]
  have hfinal : H^2 ≤ (4*((k+1 : ℕ) : ℝ)^4*C)/D^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    nlinarith only [hcombined]
  change H^2 ≤ _
  convert hfinal using 1
  dsimp only [C,D,m]
  ring


/-- In a layered normalized representation `F = ∑_{k ≤ d} F_{a k}`, the layer `j ≤ d` satisfies
`∑_π F π · F_{a j} π = ∑_π F_{a j} π²`, since layers of different degree are orthogonal. -/
theorem layered_representation_pairing_layer_eq {d j n : ℕ} (hj : j ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a) :
    (∑ π : Equiv.Perm (Fin n), F π*coefficientRepresentation (a j) π) =
      ∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a j) π^2 := by
  classical
  have hF (π : Equiv.Perm (Fin n)) : F π=∑ k ∈ range (d+1), coefficientRepresentation (a k) π := by
    simpa only [Finset.sum_apply] using congrFun hrep.2 π
  simp_rw [hF,sum_mul]
  rw [sum_comm,sum_eq_single j]
  · simp only [pow_two]
  · intro k hk hkj
    by_cases hlt : k<j
    · exact coefficientRepresentation_mixed_degree_sum_eq_zero hlt (a k) (a j) (hrep.1 j)
    · have hh := coefficientRepresentation_mixed_degree_sum_eq_zero (by omega : j<k) (a j) (a k) (hrep.1 k)
      simpa only [mul_comm] using hh
  · intro hnot
    exact False.elim (hnot (mem_range.mpr (by omega)))

/-- If `k + 2 ≤ n - s` and `b` is a layered normalized representation of the `h`-head part, the mean
square of its linear layer `b 1` is at most the constant of
`coefficientPrefixPart_linear_pairing_sq_le` times `n - s - 1`. The energy of `b 1` is its
correlation with the part (`layered_representation_pairing_layer_eq`), and `∑_{x,y} B x y²` for the
matrix `B` of `b 1` is `n - s - 1` times that energy. -/
theorem coefficientPrefixPart_linear_layer_le {h k s n : ℕ}
    (hn : k+2 ≤ n-s) (hn0 : 0 < n)
    (a : CoefficientArray (h+(k+1)) n) (ha : IsNormalizedArray (h+(k+1)) a)
    (R V : OrderedTuple s n) (b : ∀ j, CoefficientArray j (n-s))
    (hrep : IsLayeredNormalizedRepresentation (k+1)
      (coefficientRepresentation (coefficientPrefixPart (h := h) (k := k+1) a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 1) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
      (4*((k+1 : ℕ) : ℝ)^4/((n-s).descFactorial (k+1) : ℝ)^2)*
        (((h+(k+1)).choose h : ℝ)^2*(s : ℝ)^(h+2*k)*(n : ℝ)^(k+1)/
          (Nat.factorial (h+(k+1)) : ℝ)^2)*
        (∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)*
        ((n-s-1 : ℕ) : ℝ) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let A := coefficientPrefixPart (h := h) (k := k+1) a R V
  let B : Fin m → Fin m → ℝ := DegreeOneBridge.degreeOneMatrix (b 1)
  let E1 : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 1) π^2)/N
  have hE1 : 0 ≤ E1 := by dsimp [E1]; positivity
  have hrow (i : Fin m) : ∑ j, B i j=0 := target_sum_zero_degreeOne (b 1) (hrep.1 1) i
  have hcol (j : Fin m) : ∑ i, B i j=0 := source_sum_zero_degreeOne (b 1) (hrep.1 1) j
  have hL (π : Equiv.Perm (Fin m)) : (∑ i : Fin m, B i (π i))=coefficientRepresentation (b 1) π :=
    (coefficientRepresentation_degreeOne m (b 1) π).symm
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*(∑ i, B i (π i)))/N=E1 := by
    simp_rw [hL]
    exact congrArg (fun q : ℝ => q/N)
      (layered_representation_pairing_layer_eq (by omega : 1 ≤ k+1) (coefficientRepresentation A) b hrep)
  have hformula := DegreeOneBridge.degreeOne_global_sq_formula
    (by dsimp [m]; omega : 2 ≤ m) (coefficientRepresentation (b 1)) 0 B
    (by intro π; simp only [zero_add]; exact (hL π).symm) hrow hcol
  have hBmass : (∑ i : Fin m, ∑ j : Fin m, B i j^2)=((m-1 : ℕ) : ℝ)*E1 := by
    change E1=0^2+(1/((m-1 : ℕ) : ℝ))*(∑ i : Fin m, ∑ j : Fin m, B i j^2) at hformula
    norm_num at hformula
    rw [hformula]
    have hm1 : ((m-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m-1 ≠ 0 by dsimp [m]; omega)
    field_simp
  have hpair := coefficientPrefixPart_linear_pairing_sq_le hn hn0 a ha R V B hrow hcol
  change ((∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*(∑ i, B i (π i)))/N)^2 ≤ _ at hpair
  rw [hdual,hBmass] at hpair
  let C : ℝ :=
    (4*((k+1 : ℕ) : ℝ)^4/((n-s).descFactorial (k+1) : ℝ)^2)*
      (((h+(k+1)).choose h : ℝ)^2*(s : ℝ)^(h+2*k)*(n : ℝ)^(k+1)/
        (Nat.factorial (h+(k+1)) : ℝ)^2)*
      (∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
        ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)*
      ((n-s-1 : ℕ) : ℝ)
  have hC : 0 ≤ C := by
    have hI : 0 ≤ ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
        ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
      apply sum_nonneg
      intro H hH
      unfold permAnalyticInfluenceLayer
      positivity
    dsimp only [C]
    positivity
  have hbound : E1^2 ≤ C*E1 := by
    convert hpair using 1
    dsimp only [C,m]
    ring
  change E1 ≤ C
  by_cases hz : E1=0
  · rw [hz]
    exact hC
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hE1 (Ne.symm hz))).mp
    nlinarith only [hbound]

end
end Slice.SymmetricGroup
