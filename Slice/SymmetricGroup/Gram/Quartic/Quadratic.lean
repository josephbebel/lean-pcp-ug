import Slice.SymmetricGroup.Gram.Quartic.Avoidance

/-!
# The quadratic layer of the head-free part of a degree-four restriction

For a normalized degree-4 coefficient array `a` and a prefix pair `(R, V)` of size `s`, this file
bounds the quadratic layer of the layered normalized representation of the head-free part
`coefficientAvoidance a R V` by `2^28 s²` times the mean square of `F_a`
(`quartic_avoidance_quadratic_layer_le`). The layer's energy is its correlation with the head-free
part. `coefficientAvoidance_quartic_quadratic_pairing_sq_le` bounds this correlation by splitting
it into pairings with the quadratic coefficients evaluated at two of the four coordinates
(`coefficientAvoidance_two_lower_coordinate_sq_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- For injections `I, J : Fin k → Fin (k+1)` and an array `b` of degree `k`,
`∑_{S,T ∈ [n]_{k+1}} b(S ∘ I, T ∘ J)² ≤ n² ∑_{P,Q ∈ [n]_k} b P Q²`: each pair `(P, Q)` arises from
at most `n²` pairs `(S, T)`. -/
theorem coordinate_restriction_test_mass_le {k n : ℕ}
    (I J : Fin k → Fin (k+1)) (hI : Function.Injective I) (hJ : Function.Injective J)
    (b : CoefficientArray k n) :
    (∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n,
      rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q))^2) ≤
      (n : ℝ)^2*∑ P : OrderedTuple k n, ∑ Q : OrderedTuple k n, b P Q^2 := by
  classical
  obtain ⟨r,σ,hσ⟩ := coordinate_injection_eq_succAbove I hI
  obtain ⟨t,τ,hτ⟩ := coordinate_injection_eq_succAbove J hJ
  let X := OrderedTuple (k+1) n × OrderedTuple (k+1) n
  let Y := (Fin n × OrderedTuple k n) × (Fin n × OrderedTuple k n)
  let f : X → Y := fun ST =>
    ((ST.1.val r,⟨fun q => ST.1.val (I q),ST.1.property.comp hI⟩),
     (ST.2.val t,⟨fun q => ST.2.val (J q),ST.2.property.comp hJ⟩))
  have htuple (L : Fin k → Fin (k+1)) (q0 : Fin (k+1)) (ρ : Equiv.Perm (Fin k))
      (hρ : ∀ q, L q=q0.succAbove (ρ q)) (P Q : OrderedTuple (k+1) n)
      (h0 : P.val q0=Q.val q0) (h1 : ∀ q, P.val (L q)=Q.val (L q)) : P=Q := by
    apply Subtype.ext
    funext q
    rcases Fin.eq_self_or_eq_succAbove q0 q with rfl | ⟨z,rfl⟩
    · exact h0
    · have h := h1 (ρ.symm z)
      simpa only [hρ,Equiv.apply_symm_apply] using h
  have hf : Function.Injective f := by
    intro S T h
    apply Prod.ext
    · apply htuple I r σ hσ S.1 T.1
      · exact congrArg (fun y : Y => y.1.1) h
      · intro q
        exact congrArg (fun y : Y => y.1.2.val q) h
    · apply htuple J t τ hτ S.2 T.2
      · exact congrArg (fun y : Y => y.2.1) h
      · intro q
        exact congrArg (fun y : Y => y.2.2.val q) h
  have h := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
    (f := fun ST => rawCoefficient b (fun q => ST.1.val (I q)) (fun q => ST.2.val (J q))^2)
    (g := fun y => b y.1.2 y.2.2^2) f
    (fun x hx y hy hxy => hf hxy) (subset_univ _)
    (by
      intro ST hST
      have hs : Function.Injective (fun q => ST.1.val (I q)) := ST.1.property.comp hI
      have ht : Function.Injective (fun q => ST.2.val (J q)) := ST.2.property.comp hJ
      simp only [f,rawCoefficient,hs,ht,dite_true,le_refl])
    (by intro y hy hnot; positivity)
  simp only [X,Y,Fintype.sum_prod_type] at h
  have hsum : (∑ x : Fin n, ∑ P : OrderedTuple k n, ∑ y : Fin n,
      ∑ Q : OrderedTuple k n, b P Q^2) =
      (n : ℝ)^2*∑ P : OrderedTuple k n, ∑ Q : OrderedTuple k n, b P Q^2 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    ring
  exact h.trans_eq hsum

/-- For a normalized array `a` of degree `k+2`, an array `b` of degree `k` on `[n-s]` and maps
`I, J : Fin k → Fin (k+2)`, the squared pairing
`(∑_{S,T} (coefficientAvoidance a R V) S T · b(S ∘ I, T ∘ J))²` is at most
`s² (n-s)² (∑_{S,T} a S T²)(∑_{P,Q} b P Q²)`. -/
theorem coefficientAvoidance_two_lower_coordinate_sq_le {s k n : ℕ}
    (a : CoefficientArray (k+2) n) (ha : IsNormalizedArray (k+2) a)
    (R V : OrderedTuple s n) (b : CoefficientArray k (n-s))
    (I J : Fin k → Fin (k+2)) :
    (∑ S : OrderedTuple (k+2) (n-s), ∑ T : OrderedTuple (k+2) (n-s),
      coefficientAvoidance a R V S T*
        rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q)))^2 ≤
      (s : ℝ)^2*((n-s : ℕ) : ℝ)^2*
        (∑ S : OrderedTuple (k+2) n, ∑ T : OrderedTuple (k+2) n, a S T^2)*
          ∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s), b P Q^2 := by
  classical
  have hfactor (L : Fin k → Fin (k+2)) (hL : Function.Injective L) :
      ∃ r : Fin (k+2), ∃ L' : Fin k → Fin (k+1),
        Function.Injective L' ∧ ∀ q, r.succAbove (L' q)=L q := by
    have hnot : ¬Function.Surjective L := by
      intro h
      have hc := Fintype.card_le_of_surjective L h
      simp only [Fintype.card_fin] at hc
      omega
    obtain ⟨r,hr⟩ := not_forall.mp hnot
    have hpre (q : Fin k) : ∃ z : Fin (k+1), r.succAbove z=L q :=
      Fin.exists_succAbove_eq (by intro h; exact hr ⟨q,h⟩)
    let L' : Fin k → Fin (k+1) := fun q => (hpre q).choose
    have hf (q : Fin k) : r.succAbove (L' q)=L q := (hpre q).choose_spec
    refine ⟨r,L',?_,hf⟩
    intro q p h
    apply hL
    rw [← hf q,← hf p,h]
  by_cases hI : Function.Injective I
  · by_cases hJ : Function.Injective J
    · obtain ⟨r,I',hI',hIr⟩ := hfactor I hI
      obtain ⟨t,J',hJ',hJt⟩ := hfactor J hJ
      have h := coefficientAvoidance_marginal_pairing_sq_le a ha R V r t
        (fun P Q => rawCoefficient b (fun q => P (I' q)) (fun q => Q (J' q)))
      simp only [hIr,hJt] at h
      have hm := coordinate_restriction_test_mass_le I' J' hI' hJ' b
      have hb := h.trans (mul_le_mul_of_nonneg_left hm
        (by positivity : 0 ≤ (s : ℝ)^2*
          (∑ S : OrderedTuple (k+2) n, ∑ T : OrderedTuple (k+2) n, a S T^2)))
      convert hb using 1
      ring
    · have hbad (T : OrderedTuple (k+2) (n-s)) :
          ¬Function.Injective (fun q => T.val (J q)) :=
        fun h => hJ (by intro i j hij; exact h (congrArg T.val hij))
      have hz (S T : OrderedTuple (k+2) (n-s)) :
          rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q))=0 := by
        by_cases hS : Function.Injective (fun q => S.val (I q)) <;>
          simp only [rawCoefficient,hS,hbad T,dite_true,dite_false]
      simp only [hz,mul_zero,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  · have hbad (S : OrderedTuple (k+2) (n-s)) :
        ¬Function.Injective (fun q => S.val (I q)) :=
      fun h => hI (by intro i j hij; exact h (congrArg S.val hij))
    simp only [rawCoefficient,dite_eq_right (hbad _),mul_zero,sum_const_zero,
      zero_pow (by decide : 2 ≠ 0)]
    positivity
/-- If `n - s ≥ 8`, `a` is a normalized degree-4 array and `b` a normalized degree-2 array on
`[n-s]`, the squared correlation over `S_{n-s}` of the head-free part of `a` with `F_b` is at most
`2^18 s² (n-s)² / ((n-s)^{(4)})² · (∑_{S,T} a S T²)(∑_{P,Q} b P Q²)`, with
`(n-s)^{(4)} = (n-s).descFactorial 4`. -/
theorem coefficientAvoidance_quartic_quadratic_pairing_sq_le {s n : ℕ}
    (hn : 8 ≤ n-s) (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a)
    (R V : OrderedTuple s n) (b : CoefficientArray 2 (n-s)) (hb : IsNormalizedArray 2 b) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientAvoidance a R V) π*
      coefficientRepresentation b π)/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (262144*(s : ℝ)^2*((n-s : ℕ) : ℝ)^2/((n-s).descFactorial 4 : ℝ)^2)*
        (∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2)*
          ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), b P Q^2 := by
  classical
  let m := n-s
  let A := coefficientAvoidance a R V
  let K (i j k l : Fin 4) : ℝ := ∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m,
    A S T*rawCoefficient b ![S.val i,S.val j] ![T.val k,T.val l]
  let C : ℝ := (s : ℝ)^2*(m : ℝ)^2*(∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2)*
    ∑ P : OrderedTuple 2 m, ∑ Q : OrderedTuple 2 m, b P Q^2
  let p : ℝ := (m-4 : ℕ)
  let q : ℝ := (m-5 : ℕ)
  let D : ℝ := m.descFactorial 4
  let H : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation b π)/
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp : (2 : ℝ) ≤ p := by dsimp only [p]; exact_mod_cast (show 2 ≤ m-4 by dsimp [m]; omega)
  have hq : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (show 1 ≤ m-5 by dsimp [m]; omega)
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast Nat.descFactorial_pos.mpr (show 4 ≤ m by dsimp [m]; omega)
  have hK (i j k l : Fin 4) : (K i j k l)^2 ≤ C :=
    by
      have h := coefficientAvoidance_two_lower_coordinate_sq_le a ha R V b ![i,j] ![k,l]
      have hvec (X : Fin 4 → Fin m) (r t : Fin 4) :
          (fun q => X ((![r,t] : Fin 2 → Fin 4) q))=![X r,X t] := by
        funext q
        fin_cases q <;> rfl
      simpa only [hvec] using h
  have hentry (S T : OrderedTuple 4 m) :
      (∑ π : Equiv.Perm (Fin m), permMonomial S T π*coefficientRepresentation b π) =
        (Nat.factorial (m-4) : ℝ)*
          ((∑ i : Fin 4, ∑ j : Fin 4, rawCoefficient b ![S.val i,S.val j] ![T.val i,T.val j])+
          (2/p)*(∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, rawCoefficient b ![S.val i,S.val j] ![T.val i,T.val k])+
          (1/(p*q))*(∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            rawCoefficient b ![S.val i,S.val j] ![T.val k,T.val l])) := by
    have h := normalized_quadratic_prefix_mean (n := m) (by dsimp [m]; omega : 2 ≤ m-4) b hb S T
    rw [← permConditionalMeanArray_eq_prefix_mean] at h
    dsimp only [permConditionalMeanArray] at h
    simp only [quadraticFixedPart,Nat.sub_sub,show 4+1=5 by decide] at h
    have h' := (div_eq_iff (by positivity : (Nat.factorial (m-4) : ℝ) ≠ 0)).mp h
    exact h'.trans (mul_comm _ _)
  let U : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, K i j i j
  let V0 : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, K i j i k
  let W0 : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, K i j k l
  have hexpand : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation b π) =
      (Nat.factorial (m-4) : ℝ)*(U+(2/p)*V0+(1/(p*q))*W0) := by
    calc
      _ = ∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m,
          A S T*∑ π : Equiv.Perm (Fin m), permMonomial S T π*coefficientRepresentation b π := by
        change (∑ π : Equiv.Perm (Fin m),
          (∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m, A S T*permMonomial S T π)*coefficientRepresentation b π) = _
        simp only [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro S hS
        rw [sum_comm]
        simp only [mul_assoc,mul_sum]
      _ = _ := by
        let X (S T : OrderedTuple 4 m) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4,
          rawCoefficient b ![S.val i,S.val j] ![T.val i,T.val j]
        let Y (S T : OrderedTuple 4 m) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          rawCoefficient b ![S.val i,S.val j] ![T.val i,T.val k]
        let Z (S T : OrderedTuple 4 m) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          rawCoefficient b ![S.val i,S.val j] ![T.val k,T.val l]
        have hswap {ι : Type} [Fintype ι] (f : ι → OrderedTuple 4 m → OrderedTuple 4 m → ℝ) :
            (∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m, A S T*∑ z : ι, f z S T) =
              ∑ z : ι, ∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m, A S T*f z S T := by
          simp only [mul_sum]
          conv_lhs => enter [2,S]; rw [sum_comm]
          rw [sum_comm]
        have hX : (∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m, A S T*X S T)=U := by
          have h := hswap (fun (z : Fin 4 × Fin 4) S T =>
            rawCoefficient b ![S.val z.1,S.val z.2] ![T.val z.1,T.val z.2])
          simpa only [Fintype.sum_prod_type,X,U,K] using h
        have hY : (∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m, A S T*Y S T)=V0 := by
          have h := hswap (fun (z : Fin 4 × Fin 4 × Fin 4) S T =>
            rawCoefficient b ![S.val z.1,S.val z.2.1] ![T.val z.1,T.val z.2.2])
          simpa only [Fintype.sum_prod_type,Y,V0,K] using h
        have hZ : (∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m, A S T*Z S T)=W0 := by
          have h := hswap (fun (z : Fin 4 × Fin 4 × Fin 4 × Fin 4) S T =>
            rawCoefficient b ![S.val z.1,S.val z.2.1] ![T.val z.2.2.1,T.val z.2.2.2])
          simpa only [Fintype.sum_prod_type,Z,W0,K] using h
        have hpoint (S T : OrderedTuple 4 m) :
            A S T*((Nat.factorial (m-4) : ℝ)*(X S T+(2/p)*Y S T+(1/(p*q))*Z S T)) =
              (Nat.factorial (m-4) : ℝ)*(A S T*X S T)+
                ((Nat.factorial (m-4) : ℝ)*(2/p))*(A S T*Y S T)+
                  ((Nat.factorial (m-4) : ℝ)*(1/(p*q)))*(A S T*Z S T) := by ring
        simp_rw [hentry]
        change (∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m,
          A S T*((Nat.factorial (m-4) : ℝ)*(X S T+(2/p)*Y S T+(1/(p*q))*Z S T))) = _
        simp_rw [hpoint]
        simp only [sum_add_distrib,← mul_sum]
        rw [hX,hY,hZ]
        ring
  have hf : (Nat.factorial m : ℝ)=D*(Nat.factorial (m-4) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := 4) (by dsimp [m]; omega)
    dsimp only [D]
    exact_mod_cast (by simpa only [mul_comm] using h.symm)
  have hmoment : D*H=U+(2/p)*V0+(1/(p*q))*W0 := by
    dsimp only [H]
    simp only [Fintype.card_perm,Fintype.card_fin]
    rw [hexpand,hf]
    field_simp
  have hU : U^2 ≤ 256*C := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 4 × Fin 4))
      (fun x => K x.1 x.2 x.1 x.2) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,Fintype.sum_prod_type] at h
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 4))) =>
      sum_le_sum (fun j (hj : j ∈ (univ : Finset (Fin 4))) => hK i j i j))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    norm_num at h hb
    change U^2 ≤ _ at h
    linarith only [h,hb]
  have hV : V0^2 ≤ 4096*C := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 4 × Fin 4 × Fin 4))
      (fun x => K x.1 x.2.1 x.1 x.2.2) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,Fintype.sum_prod_type] at h
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 4))) =>
      sum_le_sum (fun j (hj : j ∈ (univ : Finset (Fin 4))) =>
        sum_le_sum (fun k (hk : k ∈ (univ : Finset (Fin 4))) => hK i j i k)))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    norm_num at h hb
    change V0^2 ≤ _ at h
    linarith only [h,hb]
  have hW : W0^2 ≤ 65536*C := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4))
      (fun x => K x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,Fintype.sum_prod_type] at h
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 4))) =>
      sum_le_sum (fun j (hj : j ∈ (univ : Finset (Fin 4))) =>
        sum_le_sum (fun k (hk : k ∈ (univ : Finset (Fin 4))) =>
          sum_le_sum (fun l (hl : l ∈ (univ : Finset (Fin 4))) => hK i j k l))))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    norm_num at h hb
    change W0^2 ≤ _ at h
    linarith only [h,hb]
  have hβ : 0 ≤ 2/p ∧ 2/p ≤ 1 := ⟨by positivity,(div_le_one (by linarith)).mpr hp⟩
  have hpq : 1 ≤ p*q := one_le_mul_of_one_le_of_one_le (one_le_two.trans hp) hq
  have hγ : 0 ≤ 1/(p*q) ∧ 1/(p*q) ≤ 1 := ⟨by positivity,(div_le_one (by linarith)).mpr hpq⟩
  have hβsq : (2/p)^2 ≤ (1 : ℝ) := by nlinarith only [hβ.1,hβ.2]
  have hγsq : (1/(p*q))^2 ≤ (1 : ℝ) := by nlinarith only [hγ.1,hγ.2]
  have hcombined : (D*H)^2 ≤ 262144*C := by
    rw [hmoment]
    calc
      _ ≤ 3*U^2+3*(2/p)^2*V0^2+3*(1/(p*q))^2*W0^2 := by
        nlinarith only [sq_nonneg (U-(2/p)*V0), sq_nonneg (U-(1/(p*q))*W0),
          sq_nonneg ((2/p)*V0-(1/(p*q))*W0)]
      _ ≤ 3*U^2+3*V0^2+3*W0^2 := by gcongr <;> linarith only [hβsq,hγsq]
      _ ≤ _ := by linarith only [hU,hV,hW,hC]
  have hfinal : H^2 ≤ (262144*C)/D^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    nlinarith only [hcombined]
  change H^2 ≤ _
  convert hfinal using 1
  dsimp only [C,D,m]
  ring


/-- If `n - s ≥ 12`, `s ≤ n - s` and `b` is a layered normalized representation of the head-free
part `coefficientAvoidance a R V` of a normalized degree-4 array `a`, the quadratic layer `b 2` has
mean square at most `2^28 s²` times the mean square of `F_a` on `S_n`. -/
theorem quartic_avoidance_quadratic_layer_le {s n : ℕ}
    (hn : 12 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n)
    (b : ∀ k, CoefficientArray k (n-s))
    (hrep : IsLayeredNormalizedRepresentation 4 (coefficientRepresentation (coefficientAvoidance a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 2) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        ((2 : ℝ)^28*(s : ℝ)^2)*
          ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let M4 : ℝ := ∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2
  let A := coefficientAvoidance a R V
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)*((m-3 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm1 : (0 : ℝ) < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
  have hm2 : (0 : ℝ) < ((m-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-2 by dsimp [m]; omega)
  have hm3 : (0 : ℝ) < ((m-3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-3 by dsimp [m]; omega)
  have hD : 0 < D := by dsimp [D]; positivity
  have hcoef := coefficient_energy_le_factorial_mean (by omega : 4 ≤ n) a ha
  have hM4 : M4 ≤ (n : ℝ)^4*E := by
    have h : (576*M4)/(n : ℝ)^4 ≤ 24*E := by
      norm_num at hcoef
      convert hcoef using 1
      dsimp only [M4,E]
      ring
    have hh := (div_le_iff₀ (pow_pos hn0 4)).mp h
    nlinarith only [hh,mul_nonneg (pow_nonneg hn0.le 4) hE]
  have hn2 : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast (show n ≤ 2*m by dsimp [m]; omega)
  have hM4' : M4 ≤ 16*(m : ℝ)^4*E := by
    calc
      _ ≤ (n : ℝ)^4*E := hM4
      _ ≤ (2*(m : ℝ))^4*E := by gcongr
      _ = _ := by ring
  let E2 : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 2) π^2)/N
  let M2 : ℝ := ∑ P : OrderedTuple 2 m, ∑ Q : OrderedTuple 2 m, b 2 P Q^2
  have hE2 : 0 ≤ E2 := by dsimp [E2]; positivity
  have hM2 : M2 ≤ (m : ℝ)^2*E2 := by
    have hc := coefficient_energy_le_factorial_mean (by dsimp [m]; omega : 2 ≤ m) (b 2) (hrep.1 2)
    have h : (4*M2)/(m : ℝ)^2 ≤ 2*E2 := by
      norm_num at hc
      convert hc using 1
      dsimp only [M2,E2,N]
      ring
    have hh := (div_le_iff₀ (pow_pos hm 2)).mp h
    nlinarith only [hh,mul_nonneg (pow_nonneg hm.le 2) hE2]
  have hrepF (π : Equiv.Perm (Fin m)) : coefficientRepresentation A π =
      coefficientRepresentation (b 0) π+coefficientRepresentation (b 1) π+
        coefficientRepresentation (b 2) π+coefficientRepresentation (b 3) π+
          coefficientRepresentation (b 4) π := by
    have h := congrFun hrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  have h02 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<2) (b 0) (b 2) (hrep.1 2)
  have h12 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<2) (b 1) (b 2) (hrep.1 2)
  have h23 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 2<3) (b 2) (b 3) (hrep.1 3)
  have h24 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 2<4) (b 2) (b 4) (hrep.1 4)
  have h32 : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 3) π*coefficientRepresentation (b 2) π)=0 := by
    simpa only [mul_comm] using h23
  have h42 : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 4) π*coefficientRepresentation (b 2) π)=0 := by
    simpa only [mul_comm] using h24
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation (b 2) π)/N=E2 := by
    simp_rw [hrepF,add_mul]
    simp only [sum_add_distrib,← pow_two]
    rw [h02,h12,h32,h42,zero_add,zero_add,add_zero,add_zero]
  have hpair := coefficientAvoidance_quartic_quadratic_pairing_sq_le
    (by omega : 8 ≤ n-s) a ha R V (b 2) (hrep.1 2)
  change ((∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation (b 2) π)/N)^2 ≤ _ at hpair
  rw [hdual] at hpair
  have hpair' : E2^2 ≤ ((2 : ℝ)^18*(s : ℝ)^2*(m : ℝ)^2*M4*M2)/D^2 := by
    convert hpair using 1
    dsimp only [M4,M2,D,m]
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]
    ring
  have hclear := (le_div_iff₀ (sq_pos_of_pos hD)).mp hpair'
  have h1 : (m : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by dsimp [m]; omega)
  have h2 : (m : ℝ) ≤ 2*((m-2 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-2) by dsimp [m]; omega)
  have h3 : (m : ℝ) ≤ 2*((m-3 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-3) by dsimp [m]; omega)
  have hDlow : (m : ℝ)^4 ≤ 8*D := by
    calc
      _ = (m : ℝ)*(m : ℝ)*(m : ℝ)*(m : ℝ) := by ring
      _ ≤ (m : ℝ)*(2*((m-1 : ℕ) : ℝ))*(2*((m-2 : ℕ) : ℝ))*(2*((m-3 : ℕ) : ℝ)) := by gcongr
      _ = _ := by dsimp only [D]; ring
  have hDsq : (m : ℝ)^8 ≤ 64*D^2 := by
    have h := pow_le_pow_left₀ (pow_nonneg hm.le 4) hDlow 2
    convert h using 1 <;> ring
  have hupper : (m : ℝ)^8*E2^2 ≤ (2 : ℝ)^28*(s : ℝ)^2*(m : ℝ)^8*E*E2 := by
    calc
      _ ≤ (64*D^2)*E2^2 := mul_le_mul_of_nonneg_right hDsq (sq_nonneg E2)
      _ ≤ 64*((2 : ℝ)^18*(s : ℝ)^2*(m : ℝ)^2*M4*M2) := by nlinarith only [hclear]
      _ ≤ 64*((2 : ℝ)^18*(s : ℝ)^2*(m : ℝ)^2*(16*(m : ℝ)^4*E)*((m : ℝ)^2*E2)) := by gcongr
      _ = _ := by ring
  have hcmp : E2^2 ≤ (2 : ℝ)^28*(s : ℝ)^2*E*E2 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hm 8)).mp
    convert hupper using 1 <;> ring
  change E2 ≤ (2 : ℝ)^28*(s : ℝ)^2*E
  by_cases hz : E2=0
  · rw [hz]
    positivity
  · have hpos : 0 < E2 := lt_of_le_of_ne hE2 (Ne.symm hz)
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [hcmp]

end
end Slice.SymmetricGroup
