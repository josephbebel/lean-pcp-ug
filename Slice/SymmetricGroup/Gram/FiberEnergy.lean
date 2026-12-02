import Slice.SymmetricGroup.PrefixPlacement
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The frame energy of a coefficient array

For a coefficient array `a` of degree `d` on `S_n`, `coefficientFrameEnergy a` sums, over the
number `s ≤ d` of coordinates in a common prefix matching, the squared sums of the restricted
coefficients `coefficientRestriction a R V` over each pair of tail supports `(A, B)`, with weight
`((d)_s)² (n-s-2t)! / s!` where `t = d - s`. The main result, `coefficientFrameEnergy_le`, is
`coefficientFrameEnergy a ≤ 2 · d! · (n-d)! · ∑_{S,T} a S T²` for `4d ≤ n` and every array `a`.

The proof applies Cauchy–Schwarz on each pair of support fibers (each support has at most `t!`
orderings, `support_fiber_energy_le`), recovers the full coefficient mass from the prefix
restrictions through the bijection `orderedTupleCutEquiv`, and sums the factorial weights over `s`
(`factorial_kernel_sum_le`). For normalized arrays, the frame energy is identified with a norm of
`coefficientRepresentation a` in `Slice.SymmetricGroup.Gram.Frame`.
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section
/-- A set `A ⊆ Fin m` is the image of at most `t!` ordered `t`-tuples. -/
theorem card_orderedTuple_support_fiber_le {t m : ℕ} (A : Finset (Fin m)) :
    Fintype.card {I : OrderedTuple t m // univ.image I.val=A} ≤ t.factorial := by
  classical
  by_cases hA : A.card=t
  · have hc : Fintype.card A=t := by simpa only [Fintype.card_coe] using hA
    let e : A ≃ Fin t := (Fintype.equivFin A).trans (finCongr hc)
    let f : {I : OrderedTuple t m // univ.image I.val=A} → (Fin t ↪ Fin t) :=
      fun I => ⟨fun i => e ⟨I.val.val i,(subset_of_eq I.property) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩,
        by
          intro i j hij
          apply I.val.property
          exact congrArg Subtype.val (e.injective hij)⟩
    have hf : Function.Injective f := by
      intro I J hij
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have h := congrArg (fun g : Fin t ↪ Fin t => g i) hij
      exact congrArg Subtype.val (e.injective h)
    have hcard := Fintype.card_le_of_injective f hf
    simpa only [Fintype.card_embedding_eq,Fintype.card_fin,Nat.descFactorial_self] using hcard
  · have hz : IsEmpty {I : OrderedTuple t m // univ.image I.val=A} :=
      ⟨fun I => hA (by
        rw [← I.property,card_image_of_injective _ I.val.property,card_univ,Fintype.card_fin])⟩
    let := hz
    exact (Fintype.card_eq_zero (α := {I : OrderedTuple t m // univ.image I.val=A})).le.trans (Nat.zero_le _)

/-- At most `(t!)²` pairs of ordered `t`-tuples have images `A` and `B`. -/
theorem card_orderedTuple_pair_support_fiber_le {t m : ℕ} (A B : Finset (Fin m)) :
    Fintype.card {IJ : OrderedTuple t m × OrderedTuple t m //
      univ.image IJ.1.val=A ∧ univ.image IJ.2.val=B} ≤ t.factorial^2 := by
  classical
  let f : {IJ : OrderedTuple t m × OrderedTuple t m //
      univ.image IJ.1.val=A ∧ univ.image IJ.2.val=B} →
      {I : OrderedTuple t m // univ.image I.val=A} ×
        {J : OrderedTuple t m // univ.image J.val=B} :=
    fun IJ => (⟨IJ.val.1,IJ.property.1⟩,⟨IJ.val.2,IJ.property.2⟩)
  have hf : Function.Injective f := by
    intro IJ KL h
    apply Subtype.ext
    exact congrArg (fun x => (x.1.val,x.2.val)) h
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod] at hcard
  have hh := Nat.mul_le_mul (card_orderedTuple_support_fiber_le (t := t) A)
    (card_orderedTuple_support_fiber_le (t := t) B)
  exact hcard.trans (by simpa only [pow_two] using hh)

/-- Summing `a` over the pairs of tuples with images `(A, B)`, squaring and summing over all
`(A, B)`
gives at most `(t!)² ∑_{I,J} a I J²`. -/
theorem support_fiber_energy_le {t m : ℕ} (a : CoefficientArray t m) :
    (∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
      (∑ I : OrderedTuple t m, ∑ J : OrderedTuple t m,
        if univ.image I.val=A ∧ univ.image J.val=B then a I J else 0)^2) ≤
      (t.factorial : ℝ)^2 * ∑ I : OrderedTuple t m, ∑ J : OrderedTuple t m, a I J^2 := by
  classical
  let X := OrderedTuple t m × OrderedTuple t m
  let Y := Finset (Fin m) × Finset (Fin m)
  let g : X → Y := fun IJ => (univ.image IJ.1.val,univ.image IJ.2.val)
  let f : X → ℝ := fun IJ => a IJ.1 IJ.2
  have hpoint (AB : Y) :
      (∑ x : X, if g x=AB then f x else 0)^2 ≤
        (t.factorial : ℝ)^2 * ∑ x : X, if g x=AB then f x^2 else 0 := by
    let P := (univ : Finset X).filter (fun x => g x=AB)
    have hc : P.card≤t.factorial^2 := by
      have hcard := card_orderedTuple_pair_support_fiber_le (t := t) AB.1 AB.2
      have heq : P.card=Fintype.card {IJ : X // g IJ=AB} := by
        simp only [P,Fintype.card_subtype]
      rw [heq]
      let E : {IJ : X // g IJ=AB} ≃
          {IJ : OrderedTuple t m × OrderedTuple t m //
            univ.image IJ.1.val=AB.1 ∧ univ.image IJ.2.val=AB.2} :=
        Equiv.subtypeEquivRight (fun IJ => Prod.ext_iff)
      exact (Fintype.card_congr E).trans_le hcard
    have hcs := sum_mul_sq_le_sq_mul_sq (s := P) (fun _ => (1 : ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
    have hm : (P.card : ℝ)≤(t.factorial : ℝ)^2 := by exact_mod_cast hc
    have hbound := hcs.trans (mul_le_mul_of_nonneg_right hm (by positivity))
    simpa only [P,sum_filter] using hbound
  have hsum := sum_le_sum (s := (univ : Finset Y)) (fun AB hAB => hpoint AB)
  rw [← mul_sum] at hsum
  have hcollapse :
      (∑ AB : Y, ∑ x : X, if g x=AB then f x^2 else 0)=∑ x : X, f x^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    calc
      _ = (if g x=g x then f x^2 else 0) := by
        apply sum_eq_single (g x)
        · intro y hy hyx
          exact ite_eq_right (Ne.symm hyx)
        · intro hnot
          exact False.elim (hnot (mem_univ _))
      _ = _ := ite_eq_left rfl
  rw [hcollapse] at hsum
  simpa only [X,Y,g,f,Fintype.sum_prod_type,Prod.mk.injEq] using hsum

/-- The bijection between pairs (prefix `R` of length `s`, tail of length `t` in the complement of
`R`) and ordered `(s+t)`-tuples, given by `coefficientRestrictionTuple`. -/
def orderedTupleCutEquiv (s t n : ℕ) :
    (OrderedTuple s n × OrderedTuple t (n-s)) ≃ OrderedTuple (s+t) n := by
  let f : OrderedTuple s n × OrderedTuple t (n-s) → OrderedTuple (s+t) n :=
    fun RI => coefficientRestrictionTuple RI.1 RI.2
  have hinj : Function.Injective f := by
    rintro ⟨R,I⟩ ⟨V,J⟩ h
    have hpre : R=V := by
      apply Subtype.ext
      funext i
      have hh := congrArg (fun S : OrderedTuple (s+t) n => S.val (Fin.castAdd t i)) h
      simpa only [f,coefficientRestrictionTuple,orderedTupleAppend,Fin.append_left] using hh
    subst V
    have htail : I=J := by
      apply Subtype.ext
      funext i
      have hh := congrArg (fun S : OrderedTuple (s+t) n => S.val (Fin.natAdd s i)) h
      apply (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩).injective
      simpa only [f,coefficientRestrictionTuple,orderedTupleAppend,Fin.append_right] using hh
    exact Prod.ext rfl htail
  have hsurj : Function.Surjective f := by
    intro S
    let R : OrderedTuple s n :=
      ⟨fun i => S.val (Fin.castAdd t i),by
        intro i j hij
        apply Fin.castAdd_injective
        exact S.property hij⟩
    let P : OrderedTuple t n :=
      ⟨fun i => S.val (Fin.natAdd s i),by
        intro i j hij
        apply Fin.natAdd_injective
        exact S.property hij⟩
    have hcross : ∀ i j, R.val i≠P.val j := by
      intro i j hij
      have he : Fin.castAdd t i=Fin.natAdd s j := S.property hij
      have hv := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
      omega
    let I := (coefficientRestrictionTailEquiv (t := t) R).symm ⟨P,hcross⟩
    have htail : (coefficientRestrictionTailEquiv R I).val=P :=
      congrArg Subtype.val ((coefficientRestrictionTailEquiv R).apply_symm_apply ⟨P,hcross⟩)
    refine ⟨(R,I),?_⟩
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have hh : R.val i=S.val (Fin.castAdd t i) := rfl
      simpa only [f,coefficientRestrictionTuple,orderedTupleAppend,Fin.append_left] using hh
    · have hh := congrArg (fun U : OrderedTuple t n => U.val i) htail
      change orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (I.val i)=
        S.val (Fin.natAdd s i) at hh
      simpa only [f,coefficientRestrictionTuple,orderedTupleAppend,Fin.append_right] using hh
  exact Equiv.ofBijective f ⟨hinj,hsurj⟩

/-- Summing the squared restricted coefficients over all prefixes `R`, `V` recovers
`∑_{S,T} a S T²`. -/
theorem sum_coefficientRestriction_mass {s t n : ℕ} (a : CoefficientArray (s+t) n) :
    (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
      ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
        coefficientRestriction a R V I J^2) =
      ∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n, a S T^2 := by
  classical
  have h := (orderedTupleCutEquiv s t n).sum_comp
    (fun S => ∑ T : OrderedTuple (s+t) n, a S T^2)
  have htail (RI : OrderedTuple s n × OrderedTuple t (n-s)) :=
    (orderedTupleCutEquiv s t n).sum_comp (fun T => a (coefficientRestrictionTuple RI.1 RI.2) T^2)
  have happly (RI : OrderedTuple s n × OrderedTuple t (n-s)) :
      orderedTupleCutEquiv s t n RI=coefficientRestrictionTuple RI.1 RI.2 := rfl
  simp only [happly] at h htail
  simp_rw [← htail] at h
  simp only [Fintype.sum_prod_type] at h
  calc
    _ = ∑ R : OrderedTuple s n, ∑ I : OrderedTuple t (n-s),
        ∑ V : OrderedTuple s n, ∑ J : OrderedTuple t (n-s),
          coefficientRestriction a R V I J^2 := by
      apply sum_congr rfl
      intro R hR
      rw [sum_comm]
    _ = _ := h

/-- `support_fiber_energy_le` for the restrictions of `a`, summed over all prefixes `R`, `V`: the
total is at most `(t!)² ∑_{S,T} a S T²`. -/
theorem sum_prefix_support_fiber_energy_le {s t n : ℕ}
    (a : CoefficientArray (s+t) n) :
    (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
      ∑ A : Finset (Fin (n-s)), ∑ B : Finset (Fin (n-s)),
        (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
          if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction a R V I J else 0)^2) ≤
      (t.factorial : ℝ)^2 * ∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n, a S T^2 := by
  calc
    _ ≤ ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        (t.factorial : ℝ)^2 * ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
          coefficientRestriction a R V I J^2 := by
      apply sum_le_sum
      intro R hR
      apply sum_le_sum
      intro V hV
      exact support_fiber_energy_le (coefficientRestriction a R V)
    _ = (t.factorial : ℝ)^2 *
        (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
          ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
            coefficientRestriction a R V I J^2) := by simp only [mul_sum]
    _ = _ := congrArg (fun x : ℝ => (t.factorial : ℝ)^2*x) (sum_coefficientRestriction_mass a)


/-- The weighted form of `sum_prefix_support_fiber_energy_le`: `((s+t)_s)² (n-s-2t)! / s!` times the
summed support-fiber energy is at most `((s+t)!)² (n-s-2t)! / s! · ∑_{S,T} a S T²`. -/
theorem weighted_prefix_support_fiber_energy_le {s t n : ℕ}
    (a : CoefficientArray (s+t) n) :
    (((s+t).descFactorial s : ℝ)^2 * (Nat.factorial ((n-s)-(t+t)) : ℝ) /
        (s.factorial : ℝ)) *
      (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        ∑ A : Finset (Fin (n-s)), ∑ B : Finset (Fin (n-s)),
          (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
            if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction a R V I J else 0)^2) ≤
      ((Nat.factorial (s+t) : ℝ)^2/(s.factorial : ℝ)) *
        (Nat.factorial ((n-s)-(t+t)) : ℝ) *
          (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n, a S T^2) := by
  have h := mul_le_mul_of_nonneg_left (sum_prefix_support_fiber_energy_le a)
    (by positivity : (0 : ℝ)≤((s+t).descFactorial s : ℝ)^2 *
      (Nat.factorial ((n-s)-(t+t)) : ℝ)/(s.factorial : ℝ))
  have hf : (t.factorial : ℝ)*((s+t).descFactorial s : ℝ)=(Nat.factorial (s+t) : ℝ) := by
    exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
      Nat.factorial_mul_descFactorial (Nat.le_add_right s t))
  calc
    _ ≤ _ := h
    _ = (((t.factorial : ℝ)*((s+t).descFactorial s : ℝ))^2/(s.factorial : ℝ)) *
        (Nat.factorial ((n-s)-(t+t)) : ℝ) *
          (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n, a S T^2) := by ring
    _ = _ := by rw [hf]

/-- For `4d ≤ n` and `t ≤ d`, `2^t (d)_t ≤ (n-d)_t`. -/
theorem two_pow_mul_descFactorial_le {d n t : ℕ} (hn : 4*d≤n) (ht : t≤d) :
    2^t*d.descFactorial t ≤ (n-d).descFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hfactor : 2*(d-t)≤n-d-t := by omega
    calc
      2^(t+1)*d.descFactorial (t+1) = (2*(d-t))*(2^t*d.descFactorial t) := by
        rw [pow_succ,Nat.descFactorial_succ]
        ring
      _ ≤ (n-d-t)*(n-d).descFactorial t := Nat.mul_le_mul hfactor (ih (by omega))
      _ = _ := (Nat.descFactorial_succ (n-d) t).symm


/-- For `4d ≤ n` and `t ≤ d`, `(d!)² / (d-t)! · (n-d-t)! ≤ d! (n-d)! / 2^t`. -/
theorem factorial_kernel_tail_le {d n t : ℕ} (hn : 4*d≤n) (ht : t≤d) :
    ((d.factorial : ℝ)^2/((d-t).factorial : ℝ)) *
      ((n-d-t).factorial : ℝ) ≤
        ((d.factorial : ℝ)*((n-d).factorial : ℝ))/(2 : ℝ)^t := by
  have htd : t≤n-d := by omega
  have hf : ((d-t).factorial : ℝ)*(d.descFactorial t : ℝ)=(d.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial ht
  have hsmall :
      (2^t*d.descFactorial t)*(n-d-t).factorial ≤ (n-d).factorial := by
    calc
      _ ≤ (n-d).descFactorial t*(n-d-t).factorial :=
        Nat.mul_le_mul_right _ (two_pow_mul_descFactorial_le hn ht)
      _ = _ := by rw [Nat.mul_comm,Nat.factorial_mul_descFactorial htd]
  have hcast : (2 : ℝ)^t*(d.descFactorial t : ℝ)*((n-d-t).factorial : ℝ) ≤
      ((n-d).factorial : ℝ) := by exact_mod_cast hsmall
  have hquot : (d.factorial : ℝ)^2/((d-t).factorial : ℝ) =
      (d.factorial : ℝ)*(d.descFactorial t : ℝ) := by
    apply (div_eq_iff (by positivity : ((d-t).factorial : ℝ)≠0)).mpr
    calc
      _ = (d.factorial : ℝ)*((d-t).factorial * (d.descFactorial t : ℝ)) := by rw [hf]; ring
      _ = _ := by ring
  rw [hquot]
  apply (le_div_iff₀ (by positivity : (0 : ℝ)<2^t)).mpr
  calc
    _ = (d.factorial : ℝ)*((2 : ℝ)^t*(d.descFactorial t : ℝ)*((n-d-t).factorial : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcast (by positivity)

/-- For `4d ≤ n`, `∑_{s=0}^{d} (d!)² / s! · (n-2d+s)! ≤ 2 · d! · (n-d)!`, by the geometric bound
`factorial_kernel_tail_le`. -/
theorem factorial_kernel_sum_le {d n : ℕ} (hn : 4*d≤n) :
    (∑ s∈range (d+1), ((d.factorial : ℝ)^2/(s.factorial : ℝ)) *
      ((n-(d+d-s)).factorial : ℝ)) ≤
        2*(d.factorial : ℝ)*((n-d).factorial : ℝ) := by
  have hreflect :
      (∑ s∈range (d+1), ((d.factorial : ℝ)^2/(s.factorial : ℝ)) *
        ((n-(d+d-s)).factorial : ℝ)) =
      ∑ t∈range (d+1), ((d.factorial : ℝ)^2/((d-t).factorial : ℝ)) *
        ((n-d-t).factorial : ℝ) := by
    have h := sum_range_reflect
      (fun s => ((d.factorial : ℝ)^2/(s.factorial : ℝ)) *
        ((n-(d+d-s)).factorial : ℝ)) (d+1)
    simp only [Nat.add_sub_cancel_right] at h
    rw [← h]
    apply sum_congr rfl
    intro t ht
    have ht' := mem_range.mp ht
    have heq : n-(d+d-(d-t))=n-d-t := by omega
    rw [heq]
  have hgeom (k : ℕ) :
      (∑ t∈range k, (1/2 : ℝ)^t)=2*(1-(1/2 : ℝ)^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,pow_succ]
      ring
  have hgeom_le : (∑ t∈range (d+1), (1/2 : ℝ)^t)≤2 := by
    rw [hgeom]
    have hp : (0 : ℝ)≤(1/2 : ℝ)^(d+1) := by positivity
    linarith
  rw [hreflect]
  calc
    _ ≤ ∑ t∈range (d+1),
        ((d.factorial : ℝ)*((n-d).factorial : ℝ))/(2 : ℝ)^t := by
      apply sum_le_sum
      intro t ht
      exact factorial_kernel_tail_le hn (by have h := mem_range.mp ht; omega)
    _ = ((d.factorial : ℝ)*((n-d).factorial : ℝ)) *
        (∑ t∈range (d+1), (1/2 : ℝ)^t) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      rw [one_div_pow]
      ring
    _ ≤ ((d.factorial : ℝ)*((n-d).factorial : ℝ))*2 :=
      mul_le_mul_of_nonneg_left hgeom_le (by positivity)
    _ = _ := by ring


/-- Recasting tuple lengths along `p = q` does not change the coefficient mass. -/
theorem sum_orderedTupleCast_mass {p q n : ℕ} (h : p=q) (a : CoefficientArray q n) :
    (∑ S : OrderedTuple p n, ∑ T : OrderedTuple p n,
      a (orderedTupleCast h S) (orderedTupleCast h T)^2) =
        ∑ S : OrderedTuple q n, ∑ T : OrderedTuple q n, a S T^2 := by
  cases h
  rfl

/-- The frame energy of `a`: the sum over `s ≤ d` of `((d)_s)² (n-s-2(d-s))! / s!` times the sum,
over prefixes `R`, `V` of length `s` and tail supports `A`, `B`, of the squared sum of the
restricted coefficients `coefficientRestriction a R V I J` with `I`, `J` of images `A`, `B`. -/
def coefficientFrameEnergy {d n : ℕ} (a : CoefficientArray d n) : ℝ :=
  ∑ s : Fin (d+1),
    let t := d-s.val
    let h : s.val+t=d := Nat.add_sub_of_le (Nat.le_of_lt_succ s.isLt)
    let b : CoefficientArray (s.val+t) n :=
      fun S T => a (orderedTupleCast h S) (orderedTupleCast h T)
    (((s.val+t).descFactorial s.val : ℝ)^2 *
        (Nat.factorial ((n-s.val)-(t+t)) : ℝ)/(s.val.factorial : ℝ)) *
      ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
        ∑ A : Finset (Fin (n-s.val)), ∑ B : Finset (Fin (n-s.val)),
          (∑ I : OrderedTuple t (n-s.val), ∑ J : OrderedTuple t (n-s.val),
            if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction b R V I J else 0)^2

/-- For `4d ≤ n` and every coefficient array `a`,
`coefficientFrameEnergy a ≤ 2 · d! · (n-d)! · ∑_{S,T} a S T²`. -/
theorem coefficientFrameEnergy_le {d n : ℕ} (hn : 4*d≤n)
    (a : CoefficientArray d n) :
    coefficientFrameEnergy a ≤ 2*(d.factorial : ℝ)*((n-d).factorial : ℝ) *
      ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2 := by
  classical
  let M : ℝ := ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2
  let K : ℕ → ℝ := fun s => ((d.factorial : ℝ)^2/(s.factorial : ℝ)) *
    ((n-(d+d-s)).factorial : ℝ)
  have hblock (s : Fin (d+1)) :
      (let t := d-s.val
       let h : s.val+t=d := Nat.add_sub_of_le (Nat.le_of_lt_succ s.isLt)
       let b : CoefficientArray (s.val+t) n :=
         fun S T => a (orderedTupleCast h S) (orderedTupleCast h T)
       (((s.val+t).descFactorial s.val : ℝ)^2 *
           (Nat.factorial ((n-s.val)-(t+t)) : ℝ)/(s.val.factorial : ℝ)) *
         ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
           ∑ A : Finset (Fin (n-s.val)), ∑ B : Finset (Fin (n-s.val)),
             (∑ I : OrderedTuple t (n-s.val), ∑ J : OrderedTuple t (n-s.val),
               if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction b R V I J else 0)^2) ≤
        K s.val*M := by
    let t := d-s.val
    have hs : s.val+t=d := Nat.add_sub_of_le (Nat.le_of_lt_succ s.isLt)
    let b : CoefficientArray (s.val+t) n :=
      fun S T => a (orderedTupleCast hs S) (orderedTupleCast hs T)
    have hb := weighted_prefix_support_fiber_energy_le b
    have hm : (∑ S : OrderedTuple (s.val+t) n, ∑ T : OrderedTuple (s.val+t) n, b S T^2)=M :=
      sum_orderedTupleCast_mass hs a
    rw [hm] at hb
    refine hb.trans_eq ?_
    have hfac : Nat.factorial (s.val+t)=d.factorial := congrArg Nat.factorial hs
    have heq : n-s.val-(t+t)=n-(d+d-s.val) := by omega
    change ((Nat.factorial (s.val+t) : ℝ)^2/(s.val.factorial : ℝ)) *
      (Nat.factorial (n-s.val-(t+t)) : ℝ)*M=K s.val*M
    rw [hfac,heq]
  calc
    coefficientFrameEnergy a ≤ ∑ s : Fin (d+1), K s.val*M :=
      sum_le_sum (fun s hs => hblock s)
    _ = (∑ s : Fin (d+1), K s.val)*M := (sum_mul _ _ _).symm
    _ = (∑ s∈range (d+1), K s)*M := by rw [Fin.sum_univ_eq_sum_range K]
    _ ≤ _ := mul_le_mul_of_nonneg_right (factorial_kernel_sum_le hn) (by dsimp [M]; positivity)



end
end Slice.SymmetricGroup
