import Slice.SymmetricGroup.Gram.Quartic.Prefix

/-!
# The two-head part of a degree-four restriction

For a degree-4 coefficient array `a` and a prefix pair `(R, V)` of size `s`, this file bounds the
square mass of the two-head part `coefficientPrefixPart (h := 2) (k := 2) a R V` by the analytic
influence layers of `a` on two-element sub-prefixes (`quartic_containing_quadratic_mass_le`), and
writes its representation as a normalized quadratic plus a function of degree at most one
(`exists_quartic_containing_quadratic_top_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- The total square mass of the two-head part `coefficientPrefixPart (h := 2) (k := 2) a R V` is at
most `s² n² / 16` times the sum of the analytic influence layers of `a` over the two-element
sub-prefixes of `(R, V)`. -/
theorem quartic_containing_quadratic_mass_le {s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 4 n) (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s),
      coefficientPrefixPart (h := 2) (k := 2) a R V S T^2) ≤
      ((s : ℝ)^2*(n : ℝ)^2/16)*∑ P : OrderedTuple 2 s,
        permAnalyticInfluenceLayer (by decide : 2 ≤ 4) a
          ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
          ⟨fun q => V.val (P.val q),V.property.comp P.property⟩ := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  let head (A : OrderedTuple s n) (P : OrderedTuple 2 s) : OrderedTuple 2 n :=
    ⟨fun q => A.val (P.val q),A.property.comp P.property⟩
  have hinj (A : OrderedTuple s n) (P : OrderedTuple 2 s) (S : OrderedTuple 2 (n-s)) :
      Function.Injective (Fin.append (head A P).val
        (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (S.val q))) := by
    apply Fin.append_injective_iff.mpr
    refine ⟨(head A P).property,
      (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩).injective.comp S.property,?_⟩
    intro i q h
    exact orderedTupleEmbeddingComplement_mem ⟨A.val,A.property⟩ (S.val q)
      (mem_image.mpr ⟨P.val i,mem_univ _,h⟩)
  let tuple (A : OrderedTuple s n) (P : OrderedTuple 2 s) (S : OrderedTuple 2 (n-s)) :
      OrderedTuple 4 n :=
    ⟨Fin.append (head A P).val
      (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (S.val q)),hinj A P S⟩
  let H (P : OrderedTuple 2 s) (S T : OrderedTuple 2 (n-s)) := a (tuple R P S) (tuple V P T)
  have htuple (A : OrderedTuple s n) (P : OrderedTuple 2 s) : Function.Injective (tuple A P) := by
    intro S T h
    apply Subtype.ext
    funext q
    apply (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩).injective
    have hv := congrArg (fun Z : OrderedTuple 4 n => Z.val (Fin.natAdd 2 q)) h
    simpa only [tuple,Fin.append_right] using hv
  have hguard (A : OrderedTuple s n) (P : OrderedTuple 2 s) (S : OrderedTuple 2 (n-s)) :
      orderedTuplePrefixPart (by decide : 2 ≤ 4) (tuple A P S)=head A P := by
    apply Subtype.ext
    funext q
    fin_cases q <;> rfl
  have hraw (P : OrderedTuple 2 s) (S T : OrderedTuple 2 (n-s)) :
      rawCoefficient a (tuple R P S).val (tuple V P T).val=H P S T := by
    rw [rawCoefficient,dite_eq_left (tuple R P S).property,dite_eq_left (tuple V P T).property]
  have hselect (P : OrderedTuple 2 s) :
      576*(∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s), H P S T^2) ≤
        (n : ℝ)^2*permAnalyticInfluenceLayer (by decide : 2 ≤ 4) a (head R P) (head V P) := by
    let X := OrderedTuple 2 (n-s) × OrderedTuple 2 (n-s)
    let Y := OrderedTuple 4 n × OrderedTuple 4 n
    let f : X → Y := fun ST => (tuple R P ST.1,tuple V P ST.2)
    let G : Y → ℝ := fun ST =>
      if orderedTuplePrefixPart (by decide : 2 ≤ 4) ST.1=head R P ∧
          orderedTuplePrefixPart (by decide : 2 ≤ 4) ST.2=head V P
      then a ST.1 ST.2^2 else 0
    have hf : Function.Injective f := by
      intro x y h
      exact Prod.ext (htuple R P (congrArg Prod.fst h)) (htuple V P (congrArg Prod.snd h))
    have hmass : (∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s), H P S T^2) ≤ ∑ ST : Y, G ST := by
      have h := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
        (f := fun ST => H P ST.1 ST.2^2) (g := G) f
        (fun x hx y hy hxy => hf hxy) (subset_univ _)
        (by intro ST hST; simp only [G,f,hguard,eq_self,true_and,ite_true,H]; exact le_rfl)
        (by intro ST hST hnot; dsimp only [G]; split_ifs <;> positivity)
      simpa only [X,Fintype.sum_prod_type] using h
    have hI := influence_eq_prefix_sum (by decide : 2 ≤ 4) a (head R P) (head V P)
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hI' : (n : ℝ)^2*permAnalyticInfluenceLayer (by decide : 2 ≤ 4) a (head R P) (head V P) =
        576*∑ ST : Y, G ST := by
      rw [hI]
      simp only [Y,G,Fintype.sum_prod_type]
      norm_num
      field_simp
    rw [hI']
    exact mul_le_mul_of_nonneg_left hmass (by norm_num)
  have hC (S T : OrderedTuple 2 (n-s)) :
      coefficientPrefixPart (h := 2) (k := 2) a R V S T=6*∑ P : OrderedTuple 2 s, H P S T := by
    unfold coefficientPrefixPart
    norm_num only [show (4 : ℕ).choose 2=6 by decide,Nat.cast_ofNat]
    have hnoninj (I : Fin 2 → Fin s) (hI : ¬Function.Injective I) :
        ¬Function.Injective (Fin.append (fun q => R.val (I q)) (fun q => U (S.val q))) := by
      intro hh
      apply hI
      intro i j hij
      have h := hh (by simpa only [Fin.append_left] using congrArg R.val hij :
        Fin.append (fun q => R.val (I q)) (fun q => U (S.val q)) (Fin.castAdd 2 i)=
          Fin.append (fun q => R.val (I q)) (fun q => U (S.val q)) (Fin.castAdd 2 j))
      have hv := congrArg (fun z : Fin 4 => z.val) h
      exact Fin.ext hv
    have hsum : (∑ I : Fin 2 → Fin s, rawCoefficient a
        (Fin.append (fun q => R.val (I q)) (fun q => U (S.val q)))
        (Fin.append (fun q => V.val (I q)) (fun q => W (T.val q)))) =
          ∑ P : OrderedTuple 2 s, H P S T := by
      have hH : (∑ P : OrderedTuple 2 s, rawCoefficient a
          (Fin.append (fun q => R.val (P.val q)) (fun q => U (S.val q)))
          (Fin.append (fun q => V.val (P.val q)) (fun q => W (T.val q)))) =
            ∑ P : OrderedTuple 2 s, H P S T :=
        sum_congr rfl (fun P hP => hraw P S T)
      rw [← hH]
      change _ = ∑ P : {I : Fin 2 → Fin s // Function.Injective I}, rawCoefficient a
        (Fin.append (fun q => R.val (P.val q)) (fun q => U (S.val q)))
        (Fin.append (fun q => V.val (P.val q)) (fun q => W (T.val q)))
      rw [← sum_subtype (s := (univ : Finset (Fin 2 → Fin s)).filter Function.Injective)
        (by simp) (fun I => rawCoefficient a
          (Fin.append (fun q => R.val (I q)) (fun q => U (S.val q)))
          (Fin.append (fun q => V.val (I q)) (fun q => W (T.val q)))),sum_filter]
      apply sum_congr rfl
      intro I hI
      by_cases hi : Function.Injective I
      · simp only [hi,ite_true]
      · simp only [hi,ite_false,rawCoefficient,dite_eq_right (hnoninj I hi)]
    exact congrArg (fun z : ℝ => 6*z) hsum
  have hcard : (Fintype.card (OrderedTuple 2 s) : ℝ) ≤ (s : ℝ)^2 := by
    have hc := Fintype.card_le_of_injective (fun P : OrderedTuple 2 s => P.val)
      (by intro P Q h; exact Subtype.ext h)
    simp only [Fintype.card_fun,Fintype.card_fin] at hc
    exact_mod_cast hc
  have hpoint (S T : OrderedTuple 2 (n-s)) :
      coefficientPrefixPart (h := 2) (k := 2) a R V S T^2 ≤
        36*(s : ℝ)^2*∑ P : OrderedTuple 2 s, H P S T^2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (OrderedTuple 2 s))
      (fun P => H P S T) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    have h' : (∑ P : OrderedTuple 2 s, H P S T)^2 ≤ (s : ℝ)^2*∑ P : OrderedTuple 2 s, H P S T^2 := by
      calc
        _ ≤ (∑ P : OrderedTuple 2 s, H P S T^2)*(Fintype.card (OrderedTuple 2 s) : ℝ) := h
        _ ≤ (∑ P : OrderedTuple 2 s, H P S T^2)*(s : ℝ)^2 := by gcongr
        _ = _ := by ring
    rw [hC]
    nlinarith only [h']
  have hsum : (∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s),
      coefficientPrefixPart (h := 2) (k := 2) a R V S T^2) ≤
      36*(s : ℝ)^2*∑ P : OrderedTuple 2 s,
        ∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s), H P S T^2 := by
    calc
      _ ≤ ∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s),
          36*(s : ℝ)^2*∑ P : OrderedTuple 2 s, H P S T^2 :=
        sum_le_sum (fun S hS => sum_le_sum (fun T hT => hpoint S T))
      _ = _ := by
        simp only [mul_sum]
        conv_lhs => enter [2,S]; rw [sum_comm]
        rw [sum_comm]
  have hselected := sum_le_sum (fun P (hP : P ∈ (univ : Finset (OrderedTuple 2 s))) => hselect P)
  simp only [← mul_sum] at hselected
  have hscaled := mul_le_mul_of_nonneg_left hselected (by positivity : (0 : ℝ) ≤ (s : ℝ)^2/16)
  exact hsum.trans (by convert hscaled using 1 <;> ring)

/-- If `n - s ≥ 8` and `n ≤ 2(n - s)`, the representation of the two-head part of a
coordinate-symmetric degree-4 array `a` is `F_b + G` with `b` a normalized quadratic array and `G`
of degree at most one, and the mean square of `F_b` is at most `2 s²` times the sum of the analytic
influence layers of `a` over the two-element sub-prefixes of `(R, V)`. -/
theorem exists_quartic_containing_quadratic_top_le {s n : ℕ}
    (hn : 8 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 4 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    ∃ (b : CoefficientArray 2 (n-s)) (G : Equiv.Perm (Fin (n-s)) → ℝ),
      IsNormalizedArray 2 b ∧ G∈permDegreeLE (n-s) 1 ∧
      coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 2) a R V)=coefficientRepresentation b+G ∧
      (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation b π^2) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
          2*(s : ℝ)^2*∑ P : OrderedTuple 2 s,
            permAnalyticInfluenceLayer (by decide : 2 ≤ 4) a
              ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
              ⟨fun q => V.val (P.val q),V.property.comp P.property⟩ := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let I : ℝ := ∑ P : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 4) a
    ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
    ⟨fun q => V.val (P.val q),V.property.comp P.property⟩
  let M : ℝ := ∑ S : OrderedTuple 2 m, ∑ T : OrderedTuple 2 m,
    coefficientPrefixPart (h := 2) (k := 2) a R V S T^2
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)
  have hI : 0 ≤ I := by
    apply sum_nonneg
    intro P hP
    unfold permAnalyticInfluenceLayer
    positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hn2 : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hbalance
  have h1 : (m : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by dsimp [m]; omega)
  have hnD : (n : ℝ)^2 ≤ 8*D := by
    calc
      _ ≤ (2*(m : ℝ))^2 := by gcongr
      _ = 4*(m : ℝ)*(m : ℝ) := by ring
      _ ≤ 4*(m : ℝ)*(2*((m-1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by dsimp only [D]; ring
  have hmass : M ≤ ((s : ℝ)^2*D/2)*I := by
    have h := quartic_containing_quadratic_mass_le (by omega : 0 < n) a R V
    change M ≤ ((s : ℝ)^2*(n : ℝ)^2/16)*I at h
    have hb : (n : ℝ)^2/16 ≤ D/2 := by linarith only [hnD]
    have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg (s : ℝ))
    have hh' : (s : ℝ)^2*(n : ℝ)^2/16 ≤ (s : ℝ)^2*D/2 := by
      convert hh using 1 <;> ring
    exact h.trans (mul_le_mul_of_nonneg_right hh' hI)
  obtain ⟨b,G,hb,hG,hrep,hS⟩ := exists_normalized_top_component_le hn
    (coefficientPrefixPart (h := 2) (k := 2) a R V)
    (isCoordinateSymmetric_coefficientPrefixPart (h := 2) (k := 2) a ha R V)
  refine ⟨b,G,hb,hG,hrep,?_⟩
  have hfact : N=D*(Nat.factorial (m-2) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := 2) (by dsimp [m]; omega)
    dsimp only [N,D]
    simp only [Fintype.card_perm,Fintype.card_fin]
    exact_mod_cast (by simpa [Nat.descFactorial_succ,mul_comm,mul_left_comm,mul_assoc] using h.symm)
  have hbound : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation b π^2) ≤ N*(2*(s : ℝ)^2*I) := by
    calc
      _ ≤ 4*(Nat.factorial (m-2) : ℝ)*M := by norm_num at hS; exact hS
      _ ≤ 4*(Nat.factorial (m-2) : ℝ)*(((s : ℝ)^2*D/2)*I) := by gcongr
      _ = _ := by rw [hfact]; ring
  exact (div_le_iff₀ hN).mpr (by linarith only [hbound])

end
end Slice.SymmetricGroup
