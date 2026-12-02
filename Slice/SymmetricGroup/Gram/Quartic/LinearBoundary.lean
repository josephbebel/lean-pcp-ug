import Slice.SymmetricGroup.Gram.Quartic.Prefix
import Slice.SymmetricGroup.Gram.CubicMeans

/-!
# Pairing a fixed-head part with a single-coordinate statistic

For a normalized coefficient array `a` of degree `h + (k+1)` and a prefix pair `(R, V)` of size
`s`, this file bounds the pairing of the `h`-head part `coefficientPrefixPart (h := h) (k := k+1)`
with a statistic `B (S r) (T t)` that reads one tail coordinate on each side. Normalization of `a`
(Definition 6.1 of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*)
turns the sums of the other tail coordinates over the complement of the prefix into sums over the
prefix (`prefixPart_singleton_tail_marginal`). The resulting coefficients have square mass bounded
by the analytic influence layers of `a` on `h`-element sub-prefixes
(`prefixPart_singleton_boundary_mass_le`), and Cauchy–Schwarz gives
`coefficientPrefixPart_linear_coordinate_sq_le`.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- For a coefficient array `a` of degree `k+1` and positions `r, t`,
`∑_{S,T} a S T · B (S r) (T t) = ∑_{x,y} (∑_{P,Q} a (r.insertNth x P) (t.insertNth y Q)) · B x y`,
where `P, Q` range over all maps `Fin k → Fin n` and `a` is extended by zero to non-injective
tuples (`rawCoefficient`). -/
theorem coefficient_singleton_coordinate_pairing {k n : ℕ}
    (a : CoefficientArray (k+1) n) (r t : Fin (k+1)) (B : Fin n → Fin n → ℝ) :
    (∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T*B (S.val r) (T.val t)) =
      ∑ x : Fin n, ∑ y : Fin n,
        (∑ P : Fin k → Fin n, ∑ Q : Fin k → Fin n,
          rawCoefficient a (r.insertNth x P) (t.insertNth y Q))*B x y := by
  classical
  rw [raw_coefficient_pair_sum a (fun S T => B (S r) (T t))]
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (k+1) => Fin n) r)]
  simp only [Fin.insertNthEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type,Fin.insertNth_apply_same]
  conv_lhs => enter [2,x,2,P]; rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (k+1) => Fin n) t)]
  simp only [Fin.insertNthEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type,Fin.insertNth_apply_same]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  simp only [sum_mul]

/-- Let `a` be normalized of degree `h + (k+1)`, with head coordinates `R ∘ I`, `V ∘ I` and tail
position `r` (resp. `t`) fixed to the complement point `x` (resp. `y`). Summing the other `k` tail
coordinates on each side over the complement of the prefix gives the same value as summing them
over the prefix points `R ∘ P`, `V ∘ Q`, for `P, Q : Fin k → Fin s`. -/
theorem prefixPart_singleton_tail_marginal {h k s n : ℕ}
    (a : CoefficientArray (h+(k+1)) n) (ha : IsNormalizedArray (h+(k+1)) a)
    (R V : OrderedTuple s n) (I : Fin h → Fin s) (r t : Fin (k+1))
    (x y : Fin (n-s)) :
    (∑ P : Fin k → Fin (n-s), ∑ Q : Fin k → Fin (n-s), rawCoefficient a
      (Fin.append (fun i => R.val (I i)) (r.insertNth
        (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ x)
        (fun j => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (P j))))
      (Fin.append (fun i => V.val (I i)) (t.insertNth
        (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ y)
        (fun j => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q j))))) =
      ∑ P : Fin k → Fin s, ∑ Q : Fin k → Fin s, rawCoefficient a
        (Fin.append (fun i => R.val (I i)) (r.insertNth
          (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ x) (fun j => R.val (P j))))
        (Fin.append (fun i => V.val (I i)) (t.insertNth
          (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ y) (fun j => V.val (Q j)))) := by
  classical
  have happend (H : Fin h → Fin n) (Z : Fin (k+1) → Fin n) (q0 : Fin (k+1)) (z : Fin n) :
      Fin.append H (Function.update Z q0 z) =
        Function.update (Fin.append H Z : Fin (h+(k+1)) → Fin n) (Fin.natAdd h q0) z := by
    funext q
    refine Fin.addCases (fun i => ?_) (fun j => ?_) q
    · have hne : Fin.castAdd (k+1) i ≠ Fin.natAdd h q0 := by
        intro heq
        have hv := congrArg (fun q : Fin (h+(k+1)) => q.val) heq
        simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
        have hi := i.isLt
        omega
      simp [Function.update,hne]
    · by_cases hj : j=q0 <;> simp [Function.update,hj]
  have hs (T : Fin (h+(k+1)) → Fin n) (j : Fin k) (P : Fin k → Fin n) :
      (∑ z : Fin n, rawCoefficient a
        (Fin.append (fun i => R.val (I i)) (r.insertNth
          (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ x) (Function.update P j z))) T)=0 := by
    simp_rw [Fin.insertNth_update,happend]
    exact sum_rawCoefficient_source_update a ha.source _ _ _
  have ht (S : Fin (h+(k+1)) → Fin n) (j : Fin k) (Q : Fin k → Fin n) :
      (∑ z : Fin n, rawCoefficient a S
        (Fin.append (fun i => V.val (I i)) (t.insertNth
          (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ y) (Function.update Q j z))))=0 := by
    simp_rw [Fin.insertNth_update,happend]
    exact sum_rawCoefficient_target_update a ha.target _ _ _
  have hsource (Q : Fin k → Fin (n-s)) := sum_complement_tuple_eq_sign_prefix R
    (fun P : Fin k → Fin n => rawCoefficient a
      (Fin.append (fun i => R.val (I i)) (r.insertNth
        (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ x) P))
      (Fin.append (fun i => V.val (I i)) (t.insertNth
        (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ y)
        (fun j => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q j)))))
    (hs _)
  have htarget (P : Fin k → Fin s) := sum_complement_tuple_eq_sign_prefix V
    (fun Q : Fin k → Fin n => rawCoefficient a
      (Fin.append (fun i => R.val (I i)) (r.insertNth
        (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ x) (fun j => R.val (P j))))
      (Fin.append (fun i => V.val (I i)) (t.insertNth
        (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ y) Q)))
    (ht _)
  rw [sum_comm]
  simp_rw [hsource]
  rw [← mul_sum,sum_comm]
  simp_rw [htarget]
  rw [← mul_sum,← mul_assoc,← mul_pow]
  norm_num

/-- The pairing of the `h`-head part `coefficientPrefixPart (h := h) (k := k+1) a R V` with
`B (S r) (T t)` equals `C(h+k+1, h) ∑_{x,y} c x y · B x y`, where `c x y` sums `a` over head choices
`I : Fin h → Fin s` and over tails with position `r` (resp. `t`) at the complement point `x`
(resp. `y`) and all other coordinates in the prefix. -/
theorem coefficientPrefixPart_linear_coordinate_pairing {h k s n : ℕ}
    (a : CoefficientArray (h+(k+1)) n) (ha : IsNormalizedArray (h+(k+1)) a)
    (R V : OrderedTuple s n) (r t : Fin (k+1))
    (B : Fin (n-s) → Fin (n-s) → ℝ) :
    (∑ S : OrderedTuple (k+1) (n-s), ∑ T : OrderedTuple (k+1) (n-s),
      coefficientPrefixPart (h := h) (k := k+1) a R V S T*B (S.val r) (T.val t)) =
      ((h+(k+1)).choose h : ℝ)*
        ∑ x : Fin (n-s), ∑ y : Fin (n-s),
          (∑ I : Fin h → Fin s, ∑ P : Fin k → Fin s, ∑ Q : Fin k → Fin s,
            rawCoefficient a
              (Fin.append (fun i => R.val (I i)) (r.insertNth
                (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ x) (fun j => R.val (P j))))
              (Fin.append (fun i => V.val (I i)) (t.insertNth
                (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ y) (fun j => V.val (Q j)))))*B x y := by
  classical
  rw [coefficient_singleton_coordinate_pairing]
  have hmap (A : OrderedTuple s n) (q0 : Fin (k+1)) (Z : Fin k → Fin (n-s)) (z : Fin (n-s)) :
      (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ ((q0.insertNth z Z : Fin (k+1) → Fin (n-s)) q)) =
        q0.insertNth (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ z)
          (fun j => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (Z j)) := by
    funext q
    refine Fin.succAboveCases q0 ?_ (fun j => ?_) q <;> simp
  simp_rw [rawCoefficient_coefficientPrefixPart,hmap]
  simp only [← mul_sum,mul_assoc]
  apply congrArg (fun z : ℝ => ((h+(k+1)).choose h : ℝ)*z)
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  apply congrArg (fun z : ℝ => z*B x y)
  conv_lhs => enter [2,P]; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl (fun I hI => prefixPart_singleton_tail_marginal a ha R V I r t x y)

/-- The total square mass of the coefficients appearing in
`coefficientPrefixPart_linear_coordinate_pairing`, summed over `I`, `P`, `Q`, `x`, `y`, is at most
`n^(k+1) / ((h+k+1)!)²` times the sum of the analytic influence layers of `a` over the `h`-element
sub-prefixes of `(R, V)`. -/
theorem prefixPart_singleton_boundary_mass_le {h k s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray (h+(k+1)) n) (R V : OrderedTuple s n) (r t : Fin (k+1)) :
    (∑ I : Fin h → Fin s, ∑ P : Fin k → Fin s, ∑ Q : Fin k → Fin s,
      ∑ x : Fin (n-s), ∑ y : Fin (n-s), rawCoefficient a
        (Fin.append (fun i => R.val (I i)) (r.insertNth
          (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ x) (fun j => R.val (P j))))
        (Fin.append (fun i => V.val (I i)) (t.insertNth
          (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ y) (fun j => V.val (Q j))))^2) ≤
      ((n : ℝ)^(k+1)/(Nat.factorial (h+(k+1)) : ℝ)^2)*
        ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
  classical
  let d := h+(k+1)
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  let F (I : Fin h → Fin s) : ℝ :=
    ∑ P : Fin k → Fin s, ∑ Q : Fin k → Fin s,
      ∑ x : Fin (n-s), ∑ y : Fin (n-s), rawCoefficient a
        (Fin.append (fun i => R.val (I i)) (r.insertNth (U x) (fun j => R.val (P j))))
        (Fin.append (fun i => V.val (I i)) (t.insertNth (W y) (fun j => V.val (Q j))))^2
  have hbad (I : Fin h → Fin s) (hI : ¬Function.Injective I) : F I=0 := by
    have hnoninj (P : Fin k → Fin s) (x : Fin (n-s)) :
        ¬Function.Injective (Fin.append (fun i => R.val (I i))
          (r.insertNth (U x) (fun j => R.val (P j)))) := by
      intro hh
      apply hI
      intro i j hij
      apply (Fin.append_injective_iff.mp hh).1
      exact congrArg R.val hij
    simp only [F,rawCoefficient,dite_eq_right (hnoninj _ _),zero_pow (by decide : 2 ≠ 0),sum_const_zero]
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
      F H.val ≤ ((n : ℝ)^(k+1)/(Nat.factorial d : ℝ)^2)*
        permAnalyticInfluenceLayer (by dsimp [d]; omega : h ≤ d) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
    let head (A : OrderedTuple s n) : OrderedTuple h n :=
      ⟨fun i => A.val (H.val i),A.property.comp H.property⟩
    let guard (S T : Fin d → Fin n) : Prop :=
      (∀ i, S (Fin.castAdd (k+1) i)=(head R).val i) ∧
      (∀ i, T (Fin.castAdd (k+1) i)=(head V).val i)
    let G (S T : Fin d → Fin n) : ℝ := if guard S T then rawCoefficient a S T^2 else 0
    let X := ((Fin k → Fin s) × (Fin k → Fin s)) × (Fin (n-s) × Fin (n-s))
    let Y := (Fin d → Fin n) × (Fin d → Fin n)
    let f : X → Y := fun z =>
      (Fin.append (head R).val (r.insertNth (U z.2.1) (fun j => R.val (z.1.1 j))),
       Fin.append (head V).val (t.insertNth (W z.2.2) (fun j => V.val (z.1.2 j))))
    have hf : Function.Injective f := by
      intro z z' hz
      have hP : z.1.1=z'.1.1 := by
        funext j
        apply R.property
        have hv := congrArg (fun S : Y => S.1 (Fin.natAdd h (r.succAbove j))) hz
        simpa only [f,Fin.append_right,Fin.insertNth_apply_succAbove] using hv
      have hQ : z.1.2=z'.1.2 := by
        funext j
        apply V.property
        have hv := congrArg (fun S : Y => S.2 (Fin.natAdd h (t.succAbove j))) hz
        simpa only [f,Fin.append_right,Fin.insertNth_apply_succAbove] using hv
      have hx : z.2.1=z'.2.1 := by
        apply (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩).injective
        have hv := congrArg (fun S : Y => S.1 (Fin.natAdd h r)) hz
        simpa only [f,Fin.append_right,Fin.insertNth_apply_same] using hv
      have hy : z.2.2=z'.2.2 := by
        apply (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩).injective
        have hv := congrArg (fun S : Y => S.2 (Fin.natAdd h t)) hz
        simpa only [f,Fin.append_right,Fin.insertNth_apply_same] using hv
      exact Prod.ext (Prod.ext hP hQ) (Prod.ext hx hy)
    have hguard (z : X) : guard (f z).1 (f z).2 := by
      constructor <;> intro i <;> simp only [f,Fin.append_left]
    have hmass : F H.val ≤ ∑ S : Fin d → Fin n, ∑ T : Fin d → Fin n, G S T := by
      have hmass := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
        (f := fun z => rawCoefficient a (f z).1 (f z).2^2)
        (g := fun ST => G ST.1 ST.2) f
        (fun x hx y hy hxy => hf hxy) (subset_univ _)
        (by intro z hz; simp only [G,hguard,ite_true,le_refl])
        (by intro ST hST hnot; dsimp only [G]; split_ifs <;> positivity)
      simpa only [F,X,Y,f,head,Fintype.sum_prod_type] using hmass
    have hg (S T : OrderedTuple d n) :
        guard S.val T.val ↔
          orderedTuplePrefixPart (by dsimp [d]; omega : h ≤ d) S=head R ∧
          orderedTuplePrefixPart (by dsimp [d]; omega : h ≤ d) T=head V := by
      constructor
      · rintro ⟨hS,hT⟩
        constructor
        · apply Subtype.ext; funext i; exact hS i
        · apply Subtype.ext; funext i; exact hT i
      · rintro ⟨hS,hT⟩
        exact ⟨fun i => congrArg (fun P : OrderedTuple h n => P.val i) hS,
          fun i => congrArg (fun P : OrderedTuple h n => P.val i) hT⟩
    have hraw (S T : OrderedTuple d n) : rawCoefficient a S.val T.val=a S T := by
      rw [rawCoefficient,dite_eq_left S.property,dite_eq_left T.property]
      rfl
    have hsum : (∑ S : Fin d → Fin n, ∑ T : Fin d → Fin n, G S T) =
        ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          if orderedTuplePrefixPart (by dsimp [d]; omega : h ≤ d) S=head R ∧
            orderedTuplePrefixPart (by dsimp [d]; omega : h ≤ d) T=head V then a S T^2 else 0 := by
      have heq := raw_coefficient_pair_sum a
        (fun S T => if guard S T then rawCoefficient a S T else 0)
      have hpoint (S T : Fin d → Fin n) :
          rawCoefficient a S T*(if guard S T then rawCoefficient a S T else 0)=G S T := by
        dsimp only [G]
        split_ifs <;> ring
      simp_rw [hpoint] at heq
      simp only [hg,hraw] at heq
      have hprod (b : ℝ) (p : Prop) [Decidable p] : b*(if p then b else 0)=if p then b^2 else 0 := by
        split_ifs <;> ring
      simp only [hprod] at heq
      exact heq.symm
    rw [hsum] at hmass
    have hi := influence_eq_prefix_sum (by dsimp [d]; omega : h ≤ d) a (head R) (head V)
    have hsub : d-h=k+1 := by dsimp [d]; omega
    rw [hsub] at hi
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hfR : (Nat.factorial d : ℝ) ≠ 0 := by positivity
    rw [hi]
    convert hmass using 1
    field_simp
  change (∑ I : Fin h → Fin s, F I) ≤ _
  rw [hordered]
  exact (sum_le_sum (fun H hH => hselect H)).trans_eq (by simp only [← mul_sum]; rfl)

/-- The square of the pairing of the `h`-head part with `B (S r) (T t)` is at most
`C(h+k+1, h)² s^(h+2k) n^(k+1) / ((h+k+1)!)² · (∑_{|H| = h} I^A_{R_H,V_H}) · ∑_{x,y} B x y²`.
This is Cauchy–Schwarz applied to `coefficientPrefixPart_linear_coordinate_pairing`, with
`prefixPart_singleton_boundary_mass_le` for the coefficient mass. -/
theorem coefficientPrefixPart_linear_coordinate_sq_le {h k s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray (h+(k+1)) n) (ha : IsNormalizedArray (h+(k+1)) a)
    (R V : OrderedTuple s n) (r t : Fin (k+1))
    (B : Fin (n-s) → Fin (n-s) → ℝ) :
    (∑ S : OrderedTuple (k+1) (n-s), ∑ T : OrderedTuple (k+1) (n-s),
      coefficientPrefixPart (h := h) (k := k+1) a R V S T*B (S.val r) (T.val t))^2 ≤
      (((h+(k+1)).choose h : ℝ)^2*(s : ℝ)^(h+2*k)*(n : ℝ)^(k+1)/
        (Nat.factorial (h+(k+1)) : ℝ)^2)*
        (∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)*
        ∑ x : Fin (n-s), ∑ y : Fin (n-s), B x y^2 := by
  classical
  let Z := ((Fin h → Fin s) × (Fin k → Fin s) × (Fin k → Fin s)) × (Fin (n-s) × Fin (n-s))
  let f : Z → ℝ := fun z => rawCoefficient a
    (Fin.append (fun i => R.val (z.1.1 i)) (r.insertNth
      (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ z.2.1) (fun j => R.val (z.1.2.1 j))))
    (Fin.append (fun i => V.val (z.1.1 i)) (t.insertNth
      (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ z.2.2) (fun j => V.val (z.1.2.2 j))))
  let g : Z → ℝ := fun z => B z.2.1 z.2.2
  have hpair : (∑ S : OrderedTuple (k+1) (n-s), ∑ T : OrderedTuple (k+1) (n-s),
      coefficientPrefixPart (h := h) (k := k+1) a R V S T*B (S.val r) (T.val t)) =
      ((h+(k+1)).choose h : ℝ)*∑ z : Z, f z*g z := by
    rw [coefficientPrefixPart_linear_coordinate_pairing a ha R V r t B]
    apply congrArg (fun q : ℝ => ((h+(k+1)).choose h : ℝ)*q)
    simp only [Z,f,g,Fintype.sum_prod_type,sum_mul]
    conv_lhs => enter [2,x]; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro I hI
    conv_lhs => enter [2,x]; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro P hP
    conv_lhs => enter [2,x]; rw [sum_comm]
    rw [sum_comm]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset Z) f g
  have hmass := prefixPart_singleton_boundary_mass_le hn a R V r t
  have hmass' : (∑ z : Z, f z^2) ≤
      ((n : ℝ)^(k+1)/(Nat.factorial (h+(k+1)) : ℝ)^2)*
        ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
    simpa only [Z,f,Fintype.sum_prod_type] using hmass
  have hg : (∑ z : Z, g z^2) =
      (s : ℝ)^(h+2*k)*∑ x : Fin (n-s), ∑ y : Fin (n-s), B x y^2 := by
    simp only [Z,g,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,pow_add,pow_mul]
    ring
  rw [hpair,mul_pow]
  have hbound := hcs.trans (mul_le_mul_of_nonneg_right hmass' (by positivity))
  rw [hg] at hbound
  have hscaled := mul_le_mul_of_nonneg_left hbound
    (sq_nonneg ((h+(k+1)).choose h : ℝ))
  convert hscaled using 1
  ring

end
end Slice.SymmetricGroup
