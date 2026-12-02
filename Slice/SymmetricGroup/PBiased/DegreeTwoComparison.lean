import Slice.SymmetricGroup.PBiased.MomentCore
import Slice.SymmetricGroup.AnalyticContraction

/-!
# The upper half of Claim 6.10 in degree two

For a normalized degree-two coefficient array `a` and `n ≥ 3`, the permutation fourth moment of
the represented function is at most `(1 + 2^106/n)` times the no-singleton configuration sum
(`degreeTwo_permFourthMoment_comparison`), the degree-two case of the upper half of Claim 6.10 of
Filmus–Kindler–Lifshitz–Minzer. Singleton classes are eliminated by the signed source/target
normalization identities and bounded class by class.
-/

namespace Slice.SymmetricGroup
open Finset UniqueGames.RichGames
open scoped BigOperators
theorem diagonalMultiplicity {d n : ℕ} (I J : OrderedTuple d n) (q : Fin (n*n)) :
 pairConfigMult (fun _ : Fin 4 => (I,J)) q =
  4 * #{l : Fin d | pairCoordinate (I.1 l) (J.1 l) = q} := by
 classical
 rcases I with ⟨I, hI⟩
 rcases J with ⟨J, hJ⟩
 have h : (univ.filter (fun x : Fin 4 × Fin d =>
     pairConfigCoord (fun _ : Fin 4 => (⟨I,hI⟩,⟨J,hJ⟩)) x = q)) =
     (univ : Finset (Fin 4)) ×ˢ (univ.filter (fun l : Fin d =>
       pairCoordinate (I l) (J l) = q)) := by
   ext x
   simp [pairConfigCoord]
   exact (Finset.mem_filter.trans (and_iff_right (mem_univ x)))
 exact (congrArg Finset.card h).trans (by rw [card_product]; simp)

theorem diagonalMembership {d n : ℕ} (I J : OrderedTuple d n) :
 (fun _ : Fin 4 => (I,J)) ∈ pairConfigNoSingleton d n := by
 classical
 apply Finset.mem_filter.mpr
 refine ⟨mem_univ _, ?_⟩
 intro q
 rw [diagonalMultiplicity]
 omega
theorem diagonalSupportCard {d n : ℕ} (I J : OrderedTuple d n) :
 #(pairConfigSupport (fun _ : Fin 4 => (I,J))) = d := by
 classical
 have h : pairConfigSupport (fun _ : Fin 4 => (I,J)) = orderedTuplePairSupport I J := by
   rw [pairConfigSupport_eq_image]
   ext q
   simp only [mem_image, mem_univ, true_and, orderedTuplePairSupport, pairConfigCoord]
   constructor
   · rintro ⟨x, hx⟩
     exact ⟨x.2, hx⟩
   · rintro ⟨l, hl⟩
     exact ⟨(0,l), hl⟩
 exact (congrArg Finset.card h).trans (orderedTuplePairSupport_card I J)

theorem diagonalSum_le_noSingletonSum {d n : ℕ} (a : CoefficientArray d n) :
 ((n : ℝ)^d)⁻¹ * ∑ x : OrderedTuple d n × OrderedTuple d n, |a x.1 x.2|^4 ≤
 ∑ c ∈ pairConfigNoSingleton d n,
   ((n:ℝ)^#(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
 classical
 let f : OrderedTuple d n × OrderedTuple d n → PairConfig d n := fun x _ => x
 let w : PairConfig d n → ℝ := fun c =>
   ((n:ℝ)^#(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
 have hf : Function.Injective f := by
   intro x y h
   exact congrFun h 0
 have hsub : univ.image f ⊆ pairConfigNoSingleton d n := by
   intro c hc
   obtain ⟨x, _, rfl⟩ := mem_image.mp hc
   exact diagonalMembership x.1 x.2
 have heq : ((n : ℝ)^d)⁻¹ * ∑ x : OrderedTuple d n × OrderedTuple d n, |a x.1 x.2|^4 =
     ∑ c ∈ univ.image f, w c := by
   rw [sum_image hf.injOn, mul_sum]
   apply sum_congr rfl
   intro x hx
   dsimp [w, f]
   rw [diagonalSupportCard]
   simp
 rw [heq]
 exact sum_le_sum_of_subset_of_nonneg hsub (by
   intro c _ _
   dsimp [w]
   positivity)

/-- The squared full coefficient mass, scaled by `n^{-2d}`, is at most the no-singleton
configuration sum: the configurations `(x, x, y, y)` with duplicated pairs already account for
it. -/
theorem doublePairMass_le_noSingletonSum {d n : ℕ} (hn : 1 ≤ n) (a : CoefficientArray d n) :
    ((n : ℝ)^(2*d))⁻¹ * (∑ x : OrderedTuple d n × OrderedTuple d n, a x.1 x.2 ^ 2)^2 ≤
    ∑ c ∈ pairConfigNoSingleton d n,
      ((n : ℝ)^#(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let X := OrderedTuple d n × OrderedTuple d n
  let f : X × X → PairConfig d n := fun p => ![p.1,p.1,p.2,p.2]
  let w : PairConfig d n → ℝ := fun c =>
    ((n : ℝ)^#(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  have hf : Function.Injective f := by
    intro x y h
    exact Prod.ext (congrFun h 0) (congrFun h 2)
  have hmem (p : X × X) : f p ∈ pairConfigNoSingleton d n := by
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro q hq
    change (univ.filter (fun z : Fin 4 × Fin d => pairConfigCoord (f p) z = q)).card = 1 at hq
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hq
    have hzmem : z ∈ univ.filter (fun z : Fin 4 × Fin d => pairConfigCoord (f p) z = q) := by
      rw [hz]
      exact mem_singleton_self _
    have hzq := (mem_filter.mp hzmem).2
    have hother : ∃ r : Fin 4, r ≠ z.1 ∧ f p r = f p z.1 := by
      rcases z with ⟨r,j⟩
      fin_cases r
      · exact ⟨1,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
      · exact ⟨0,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
      · exact ⟨3,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
      · exact ⟨2,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
    obtain ⟨r,hr,hfr⟩ := hother
    have hnew : (r,z.2) ∈ univ.filter (fun z : Fin 4 × Fin d => pairConfigCoord (f p) z = q) := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change pairCoordinate ((f p r).1.1 z.2) ((f p r).2.1 z.2) = q
      rw [hfr]
      exact hzq
    rw [hz,mem_singleton] at hnew
    exact hr (congrArg Prod.fst hnew)
  have hsupp (p : X × X) : #(pairConfigSupport (f p)) ≤ 2*d := by
    have hsub : pairConfigSupport (f p) ⊆
        orderedTuplePairSupport p.1.1 p.1.2 ∪ orderedTuplePairSupport p.2.1 p.2.2 := by
      rw [pairConfigSupport_eq_image]
      intro q hq
      obtain ⟨⟨r,j⟩,_,rfl⟩ := mem_image.mp hq
      apply mem_union.mpr
      fin_cases r
      · left; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      · left; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      · right; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      · right; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [orderedTuplePairSupport_card,orderedTuplePairSupport_card] at h
    omega
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith only [hnR]
  have hweight (p : X × X) :
      ((n : ℝ)^(2*d))⁻¹*(a p.1.1 p.1.2 ^ 2*a p.2.1 p.2.2 ^ 2) ≤ w (f p) := by
    have hpow : (n : ℝ)^#(pairConfigSupport (f p)) ≤ (n : ℝ)^(2*d) :=
      pow_le_pow_right₀ hnR (hsupp p)
    have hinv : ((n : ℝ)^(2*d))⁻¹ ≤ ((n : ℝ)^#(pairConfigSupport (f p)))⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hn0 _) hpow
    have hprod : (∏ r : Fin 4, |a (f p r).1 (f p r).2|) =
        a p.1.1 p.1.2 ^ 2*a p.2.1 p.2.2 ^ 2 := by
      simp only [f,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
        Fin.prod_univ_zero,mul_one]
      rw [show |a p.1.1 p.1.2| * (|a p.1.1 p.1.2| * (|a p.2.1 p.2.2| * |a p.2.1 p.2.2|)) =
        |a p.1.1 p.1.2| ^ 2*|a p.2.1 p.2.2| ^ 2 by ring, sq_abs,sq_abs]
    dsimp [w]
    rw [hprod]
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  have hsub : univ.image f ⊆ pairConfigNoSingleton d n := by
    intro c hc
    obtain ⟨p,_,rfl⟩ := mem_image.mp hc
    exact hmem p
  calc
    _ = ∑ p : X × X, ((n : ℝ)^(2*d))⁻¹*(a p.1.1 p.1.2 ^ 2*a p.2.1 p.2.2 ^ 2) := by
      rw [Fintype.sum_prod_type (fun p : X × X =>
        ((n : ℝ)^(2*d))⁻¹*(a p.1.1 p.1.2 ^ 2*a p.2.1 p.2.2 ^ 2))]
      rw [pow_two,Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rfl
    _ ≤ ∑ p : X × X, w (f p) := sum_le_sum (fun p _ => hweight p)
    _ = ∑ c ∈ univ.image f, w c := (sum_image hf.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by intro c _ _; dsimp [w]; positivity)

section
namespace AnalyticContraction

/-- Every component of a surviving graph term participates in at least two factors. -/
theorem nonzero_graph_all_components_meet_two_factors {k m n : ℕ}
    (hn : 0 < n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (G H : Finset (Fin m × Fin m)) (hG : G ⊆ labelEdges m) (hH : H ⊆ labelEdges m)
    (hne : rawPatternGraphSum a s G H ≠ 0) :
    (∀ c : GraphComponent G, ∃ r₁ r₂ : Fin 4, ∃ j₁ j₂ : Fin (k+1), r₁ ≠ r₂ ∧
      (Quotient.mk _ (s r₁ j₁) : GraphComponent G) = c ∧
      (Quotient.mk _ (s r₂ j₂) : GraphComponent G) = c) ∧
    (∀ c : GraphComponent H, ∃ r₁ r₂ : Fin 4, ∃ j₁ j₂ : Fin (k+1), r₁ ≠ r₂ ∧
      (Quotient.mk _ (s r₁ j₁) : GraphComponent H) = c ∧
      (Quotient.mk _ (s r₂ j₂) : GraphComponent H) = c) := by
  classical
  have hanchor (K : Finset (Fin m × Fin m))
      (hinj : ∀ r : Fin 4, Function.Injective (fun j => (Quotient.mk _ (s r j) : GraphComponent K)))
      (c : GraphComponent K) (hc : c ∈ anchoredComponents s K) :
      ∃ r₁ r₂ : Fin 4, ∃ j₁ j₂ : Fin (k+1), r₁ ≠ r₂ ∧
        (Quotient.mk _ (s r₁ j₁) : GraphComponent K) = c ∧
        (Quotient.mk _ (s r₂ j₂) : GraphComponent K) = c := by
    obtain ⟨l,hl,hlc⟩ := mem_image.mp hc
    have hns := (mem_filter.mp hl).2
    obtain ⟨r₀,j₀,hs₀⟩ := hcover l
    by_contra hnone
    have hrs (r : Fin 4) (j : Fin (k+1)) (hs : s r j = l) : r = r₀ := by
      by_contra hrr
      apply hnone
      refine ⟨r₀,r,j₀,j,Ne.symm hrr,?_,?_⟩
      · rw [hs₀]; exact hlc
      · rw [hs]; exact hlc
    apply hns
    refine ⟨r₀,j₀,?_⟩
    intro r j
    constructor
    · intro hs
      have hr := hrs r j hs
      refine ⟨hr,?_⟩
      subst r
      apply hinj r₀
      exact congrArg (fun l => (Quotient.mk _ l : GraphComponent K)) (hs.trans hs₀.symm)
    · rintro ⟨rfl,rfl⟩
      exact hs₀
  obtain ⟨hwithinG,hwithinH⟩ := nonzero_graph_component_injective a s G H hne
  constructor
  · intro c
    by_cases hc : c ∈ anchoredComponents s G
    · exact hanchor G hwithinG c hc
    · exact free_component_meets_two_factors hn a ha s hcover G H hG hne c hc
  · intro c
    by_cases hc : c ∈ anchoredComponents s H
    · exact hanchor H hwithinH c hc
    · exact free_target_component_meets_two_factors hn a ha s hcover G H hH hne c hc

/-- Aggregate contraction controls a surviving graph term by the squared coefficient mass. -/
theorem rawPatternGraphSum_abs_le_full_mass_sq {k m n : ℕ}
    (hn : 0 < n) (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (G H : Finset (Fin m × Fin m)) (hG : G ⊆ labelEdges m) (hH : H ⊆ labelEdges m) :
    |rawPatternGraphSum a s G H| ≤
      (∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T ^ 2)^2 := by
  classical
  by_cases hzero : rawPatternGraphSum a s G H = 0
  · rw [hzero,abs_zero]; positivity
  obtain ⟨hcovG,hcovH⟩ := nonzero_graph_all_components_meet_two_factors hn a ha s hcover G H hG hH hzero
  let Z := GraphComponent G ⊕ GraphComponent H
  let roles : Z → Finset (Fin 4) := fun z => univ.filter (fun r =>
    match z with
    | .inl c => ∃ j, (Quotient.mk _ (s r j) : GraphComponent G) = c
    | .inr c => ∃ j, (Quotient.mk _ (s r j) : GraphComponent H) = c)
  have hcard (z : Z) : 2 ≤ (roles z).card := by
    cases z with
    | inl c =>
      obtain ⟨r,t,j,l,hrt,hr,ht⟩ := hcovG c
      have hsub : {r,t} ⊆ roles (.inl c) := by
        intro u hu
        rcases mem_insert.mp hu with h | h
        · subst u; simp only [roles,mem_filter,mem_univ,true_and]; exact ⟨j,hr⟩
        · have h' := mem_singleton.mp h; subst u
          simp only [roles,mem_filter,mem_univ,true_and]; exact ⟨l,ht⟩
      have h := card_le_card hsub
      simpa [hrt] using h
    | inr c =>
      obtain ⟨r,t,j,l,hrt,hr,ht⟩ := hcovH c
      have hsub : {r,t} ⊆ roles (.inr c) := by
        intro u hu
        rcases mem_insert.mp hu with h | h
        · subst u; simp only [roles,mem_filter,mem_univ,true_and]; exact ⟨j,hr⟩
        · have h' := mem_singleton.mp h; subst u
          simp only [roles,mem_filter,mem_univ,true_and]; exact ⟨l,ht⟩
      have h := card_le_card hsub
      simpa [hrt] using h
  let e (r : Fin 4) (x : {z : Z // r ∈ roles z} → Fin n) :
      (Fin (k+1) → Fin n) × (Fin (k+1) → Fin n) :=
    ((fun j => x ⟨.inl (Quotient.mk _ (s r j)),by simp only [roles,mem_filter,mem_univ,true_and]; exact ⟨j,rfl⟩⟩),
     (fun j => x ⟨.inr (Quotient.mk _ (s r j)),by simp only [roles,mem_filter,mem_univ,true_and]; exact ⟨j,rfl⟩⟩))
  have he (r : Fin 4) : Function.Injective (e r) := by
    intro x y h
    funext z
    rcases z with ⟨z,hz⟩
    cases z with
    | inl c =>
      simp only [roles,mem_filter,mem_univ,true_and] at hz
      obtain ⟨j,hj⟩ := hz
      subst c
      exact congrFun (congrArg Prod.fst h) j
    | inr c =>
      simp only [roles,mem_filter,mem_univ,true_and] at hz
      obtain ⟨j,hj⟩ := hz
      subst c
      exact congrFun (congrArg Prod.snd h) j
  let f (r : Fin 4) (x : {z : Z // r ∈ roles z} → Fin n) :=
    rawCoefficient a (e r x).1 (e r x).2
  let M : ℝ := ∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T ^ 2
  have hrawmass :
      (∑ p : (Fin (k+1) → Fin n) × (Fin (k+1) → Fin n), rawCoefficient a p.1 p.2 ^ 2) = M := by
    let emb : (OrderedTuple (k+1) n × OrderedTuple (k+1) n) →
        ((Fin (k+1) → Fin n) × (Fin (k+1) → Fin n)) := fun p => (p.1.1,p.2.1)
    have hinj : Function.Injective emb := by
      intro p q h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    have h := Fintype.sum_of_injective emb hinj
      (fun p => a p.1 p.2 ^ 2) (fun p => rawCoefficient a p.1 p.2 ^ 2)
      (by
        intro p hp
        by_cases hS : Function.Injective p.1
        · by_cases hT : Function.Injective p.2
          · exact (hp ⟨(⟨p.1,hS⟩,⟨p.2,hT⟩),rfl⟩).elim
          · simp [rawCoefficient,hT]
        · simp [rawCoefficient,hS])
      (by
        intro p
        simp only [emb,rawCoefficient,dite_eq_left p.1.2,dite_eq_left p.2.2]
        rfl)
    rw [Fintype.sum_prod_type] at h
    exact h.symm
  have hnorm (r : Fin 4) : (∑ x, f r x ^ 2) ≤ M := by
    rw [← hrawmass]
    exact Finset.sum_le_sum_of_injOn (e r) (he r).injOn (Finset.subset_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  have hcontract := component_support_four_factor_sq_sum_le roles hcard f
  have hprod : (∏ r, ∑ x, f r x ^ 2) ≤ M^4 := by
    calc
      _ ≤ ∏ _r : Fin 4, M := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun r _ => hnorm r)
      _ = _ := by simp
  have hsum : (∑ x : Z → Fin n, ∏ r, f r (fun z => x z.val)) = rawPatternGraphSum a s G H := by
    rw [rawPatternGraphSum_eq_component_sum]
    let eqv := Equiv.sumArrowEquivProdArrow (GraphComponent G) (GraphComponent H) (Fin n)
    have h := eqv.symm.sum_comp (fun x : Z → Fin n => ∏ r, f r (fun z => x z.val))
    rw [Fintype.sum_prod_type] at h
    exact h.symm
  rw [hsum] at hcontract
  have hsq := hcontract.trans hprod
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have habs := sq_abs (rawPatternGraphSum a s G H)
  change |rawPatternGraphSum a s G H| ≤ M^2
  nlinarith only [hsq,habs,sq_nonneg M,abs_nonneg (rawPatternGraphSum a s G H)]
/-- High-support graph terms have the inverse-n gain required by the compatibility comparison. -/
theorem weighted_graph_highSupport_le_noSingleton_div {k m n : ℕ}
    (hn : 0 < n) (hm : 2*(k+1)+1 ≤ m)
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l)
    (G H : Finset (Fin m × Fin m)) (hG : G ⊆ labelEdges m) (hH : H ⊆ labelEdges m) :
    ((n : ℝ)^m)⁻¹*|rawPatternGraphSum a s G H| ≤
      (∑ c ∈ pairConfigNoSingleton (k+1) n,
        ((n : ℝ)^#(pairConfigSupport c))⁻¹*∏ r : Fin 4, |a (c r).1 (c r).2|)/(n : ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hinv : ((n : ℝ)^m)⁻¹ ≤ ((n : ℝ)^(2*(k+1)+1))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (pow_pos hn0 _) (pow_le_pow_right₀ hn1 hm)
  have hmass := doublePairMass_le_noSingletonSum (by omega : 1 ≤ n) a
  have hgraph := rawPatternGraphSum_abs_le_full_mass_sq hn a ha s hcover G H hG hH
  let M : ℝ := ∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T ^ 2
  have hmass' :
      ((n : ℝ)^(2*(k+1)))⁻¹*M^2 ≤
      ∑ c ∈ pairConfigNoSingleton (k+1) n,
        ((n : ℝ)^#(pairConfigSupport c))⁻¹*∏ r : Fin 4, |a (c r).1 (c r).2| := by
    rw [Fintype.sum_prod_type] at hmass
    exact hmass
  calc
    _ ≤ ((n : ℝ)^m)⁻¹*M^2 := mul_le_mul_of_nonneg_left hgraph (by positivity)
    _ ≤ ((n : ℝ)^(2*(k+1)+1))⁻¹*M^2 :=
      mul_le_mul_of_nonneg_right hinv (sq_nonneg M)
    _ = (((n : ℝ)^(2*(k+1)))⁻¹*M^2)/(n : ℝ) := by
      rw [pow_succ,mul_inv_rev]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hmass' (le_of_lt hn0)


/-- Inclusion-exclusion preserves the explicit high-support graph count. -/
theorem weighted_injective_highSupport_le_noSingleton {k m n : ℕ}
    (hn : 0 < n) (hm : 2*(k+1)+1 ≤ m)
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l) :
    ((n : ℝ)^m)⁻¹ *
      |∑ x : Fin m → Fin n, ∑ y : Fin m → Fin n,
        if Function.Injective x ∧ Function.Injective y then
          ∏ r, rawCoefficient a (fun j => x (s r j)) (fun j => y (s r j)) else 0| ≤
    (2:ℝ)^(m*(m-1)) *
      ((∑ c ∈ pairConfigNoSingleton (k+1) n,
        ((n : ℝ)^#(pairConfigSupport c))⁻¹*∏ r : Fin 4, |a (c r).1 (c r).2|)/(n : ℝ)) := by
  classical
  let C : ℝ := (∑ c ∈ pairConfigNoSingleton (k+1) n,
    ((n : ℝ)^#(pairConfigSupport c))⁻¹*∏ r : Fin 4, |a (c r).1 (c r).2|)/(n : ℝ)
  rw [injective_double_sum_eq_graph_sum]
  change ((n : ℝ)^m)⁻¹ *
    |∑ G ∈ (labelEdges m).powerset, ∑ H ∈ (labelEdges m).powerset,
      ((-1:ℝ)^G.card * (-1:ℝ)^H.card) * rawPatternGraphSum a s G H| ≤
      (2:ℝ)^(m*(m-1))*C
  have htri :
      |∑ G ∈ (labelEdges m).powerset, ∑ H ∈ (labelEdges m).powerset,
        ((-1:ℝ)^G.card * (-1:ℝ)^H.card)*rawPatternGraphSum a s G H| ≤
      ∑ G ∈ (labelEdges m).powerset, ∑ H ∈ (labelEdges m).powerset,
        |rawPatternGraphSum a s G H| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro G hG
    have h := abs_sum_le_sum_abs
      (fun H => ((-1:ℝ)^G.card * (-1:ℝ)^H.card)*rawPatternGraphSum a s G H)
      (labelEdges m).powerset
    simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h
  calc
    _ ≤ ((n : ℝ)^m)⁻¹ *
        (∑ G ∈ (labelEdges m).powerset, ∑ H ∈ (labelEdges m).powerset,
          |rawPatternGraphSum a s G H|) :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    _ = ∑ G ∈ (labelEdges m).powerset, ∑ H ∈ (labelEdges m).powerset,
        ((n : ℝ)^m)⁻¹*|rawPatternGraphSum a s G H| := by simp only [mul_sum]
    _ ≤ ∑ G ∈ (labelEdges m).powerset, ∑ H ∈ (labelEdges m).powerset, C := by
      apply sum_le_sum
      intro G hG
      apply sum_le_sum
      intro H hH
      exact weighted_graph_highSupport_le_noSingleton_div hn hm a ha s hcover G H
        (mem_powerset.mp hG) (mem_powerset.mp hH)
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      rw [← mul_assoc,← pow_add,← two_mul,twice_card_labelEdges]

/-- The factorial-weighted sum of a high-support pattern (`m ≥ 2(k+1) + 1` labels) over injective
labellings has an explicit inverse-`n` bound by the no-singleton configuration sum. -/
theorem factorial_weighted_highSupport_le_noSingleton {k m n : ℕ}
    (hn : 0 < n) (hm : 2*(k+1)+1 ≤ m) (hsize : 2*m^2 ≤ n)
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin m) (hcover : ∀ l : Fin m, ∃ r j, s r j = l) :
    ((Nat.factorial (n-m) : ℝ)/Nat.factorial n) *
      |∑ x : Fin m → Fin n, ∑ y : Fin m → Fin n,
        if Function.Injective x ∧ Function.Injective y then
          ∏ r, rawCoefficient a (fun j => x (s r j)) (fun j => y (s r j)) else 0| ≤
    (2:ℝ)^(m*(m-1)+1) *
      ((∑ c ∈ pairConfigNoSingleton (k+1) n,
        ((n : ℝ)^#(pairConfigSupport c))⁻¹*∏ r : Fin 4, |a (c r).1 (c r).2|)/(n : ℝ)) := by
  let P : ℝ := |∑ x : Fin m → Fin n, ∑ y : Fin m → Fin n,
    if Function.Injective x ∧ Function.Injective y then
      ∏ r, rawCoefficient a (fun j => x (s r j)) (fun j => y (s r j)) else 0|
  let C : ℝ := (∑ c ∈ pairConfigNoSingleton (k+1) n,
    ((n : ℝ)^#(pairConfigSupport c))⁻¹*∏ r : Fin 4, |a (c r).1 (c r).2|)/(n : ℝ)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hratio : ((Nat.factorial (n-m) : ℝ)/Nat.factorial n) ≤ 2/(n : ℝ)^m :=
    (le_div_iff₀ (pow_pos hn0 m)).mpr (factorialRatio_mul_pow_le_two hn hsize)
  have h := weighted_injective_highSupport_le_noSingleton hn hm a ha s hcover
  change _*P ≤ (2:ℝ)^(m*(m-1)+1)*C
  calc
    _ ≤ (2/(n : ℝ)^m)*P := mul_le_mul_of_nonneg_right hratio (by dsimp [P]; positivity)
    _ = 2*(((n : ℝ)^m)⁻¹*P) := by ring
    _ ≤ 2*((2:ℝ)^(m*(m-1))*C) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [pow_succ]; ring


/-- The patterns with at least `2(k+1) + 1` classes together contribute an explicit `O(1/n)`
multiple of the no-singleton configuration sum. -/
theorem highSupport_pattern_sum_le_noSingleton {k n : ℕ}
    (hn : 32*(k+1)^2 ≤ n) (a : CoefficientArray (k+1) n)
    (ha : IsNormalizedRepresentation a)
    [Fintype (Setoid (Fin 4 × Fin (k+1)))] :
    (∑ p ∈ (univ : Finset (Setoid (Fin 4 × Fin (k+1)))).filter
        (fun p => 2*(k+1)+1 ≤ Fintype.card (Quotient p)),
      ((Nat.factorial (n-Fintype.card (Quotient p)) : ℝ)/Nat.factorial n) *
        |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n,
          ∏ r, rawCoefficient a
            (fun j => u (Quotient.mk p (r,j))) (fun j => v (Quotient.mk p (r,j)))|) ≤
    ((4*(k+1):ℕ):ℝ)^(4*(k+1)) * (2:ℝ)^((4*(k+1))^2+1) *
      ((∑ c ∈ pairConfigNoSingleton (k+1) n,
        ((n : ℝ)^#(pairConfigSupport c))⁻¹*∏ r : Fin 4, |a (c r).1 (c r).2|)/(n : ℝ)) := by
  classical
  have hn0 : 0 < n := by
    have h : 0 < (k+1)^2 := pow_pos (by omega) _
    omega
  let C : ℝ := (∑ c ∈ pairConfigNoSingleton (k+1) n,
    ((n : ℝ)^#(pairConfigSupport c))⁻¹*∏ r : Fin 4, |a (c r).1 (c r).2|)/(n : ℝ)
  let B : ℝ := (2:ℝ)^((4*(k+1))^2+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (p : Setoid (Fin 4 × Fin (k+1)))
      (hp : 2*(k+1)+1 ≤ Fintype.card (Quotient p)) :
      ((Nat.factorial (n-Fintype.card (Quotient p)) : ℝ)/Nat.factorial n) *
        |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n,
          ∏ r, rawCoefficient a
            (fun j => u (Quotient.mk p (r,j))) (fun j => v (Quotient.mk p (r,j)))| ≤ B*C := by
    let m := Fintype.card (Quotient p)
    let q : Quotient p ≃ Fin m := Fintype.equivFin _
    let s : Fin 4 → Fin (k+1) → Fin m := fun r j => q (Quotient.mk p (r,j))
    have hs : ∀ l : Fin m, ∃ r j, s r j = l := by
      intro l
      obtain ⟨⟨r,j⟩,h⟩ := Quotient.mk_surjective (q.symm l)
      exact ⟨r,j,by dsimp [s]; rw [h]; exact q.apply_symm_apply l⟩
    have hm : m ≤ 4*(k+1) := by
      have h := Fintype.card_le_of_surjective (Quotient.mk p) Quotient.mk_surjective
      simpa only [Fintype.card_prod,Fintype.card_fin] using h
    have hsize : 2*m^2 ≤ n := by nlinarith [Nat.pow_le_pow_left hm 2]
    have heq :
        (∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n,
          ∏ r, rawCoefficient a
            (fun j => u (Quotient.mk p (r,j))) (fun j => v (Quotient.mk p (r,j)))) =
        ∑ x : Fin m → Fin n, ∑ y : Fin m → Fin n,
          if Function.Injective x ∧ Function.Injective y then
            ∏ r, rawCoefficient a (fun j => x (s r j)) (fun j => y (s r j)) else 0 := by
      let e : ((Quotient p ↪ Fin n) × (Quotient p ↪ Fin n)) →
          ((Fin m → Fin n) × (Fin m → Fin n)) :=
        fun uv => (fun l => uv.1 (q.symm l), fun l => uv.2 (q.symm l))
      have he : Function.Injective e := by
        intro uv uv' h
        apply Prod.ext
        · apply Function.Embedding.ext
          intro z
          have hz := congrFun (congrArg Prod.fst h) (q z)
          exact (by simpa only [e, q.symm_apply_apply] using hz)
        · apply Function.Embedding.ext
          intro z
          have hz := congrFun (congrArg Prod.snd h) (q z)
          exact (by simpa only [e, q.symm_apply_apply] using hz)
      rw [← Fintype.sum_prod_type (fun uv : (Quotient p ↪ Fin n) × (Quotient p ↪ Fin n) =>
        ∏ r, rawCoefficient a (fun j => uv.1 (Quotient.mk p (r,j)))
          (fun j => uv.2 (Quotient.mk p (r,j))))]
      rw [← Fintype.sum_prod_type (fun xy : (Fin m → Fin n) × (Fin m → Fin n) =>
        if Function.Injective xy.1 ∧ Function.Injective xy.2 then
          ∏ r, rawCoefficient a (fun j => xy.1 (s r j)) (fun j => xy.2 (s r j)) else 0)]
      apply Fintype.sum_of_injective e he
      · intro xy hxy
        have hbad : ¬(Function.Injective xy.1 ∧ Function.Injective xy.2) := by
          intro h
          apply hxy
          refine ⟨(⟨fun z => xy.1 (q z), h.1.comp q.injective⟩,
            ⟨fun z => xy.2 (q z), h.2.comp q.injective⟩), ?_⟩
          dsimp [e]
          simp only [q.apply_symm_apply]
        simp [hbad]
      · intro uv
        have hx : Function.Injective (e uv).1 := uv.1.injective.comp q.symm.injective
        have hy : Function.Injective (e uv).2 := uv.2.injective.comp q.symm.injective
        simp only [hx, hy, and_self, ite_true]
        dsimp [e,s]
        simp only [q.symm_apply_apply]

    rw [heq]
    have h := factorial_weighted_highSupport_le_noSingleton hn0 hp hsize a ha s hs
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hC
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    have hsub : m-1 ≤ m := Nat.sub_le _ _
    have hprod := Nat.mul_le_mul_left m hsub
    nlinarith [Nat.pow_le_pow_left hm 2]
  let P := (univ : Finset (Setoid (Fin 4 × Fin (k+1)))).filter
    (fun p => 2*(k+1)+1 ≤ Fintype.card (Quotient p))
  have hcard : (P.card : ℝ) ≤ ((4*(k+1):ℕ):ℝ)^(4*(k+1)) := by
    have h := (card_le_univ P).trans (card_setoid_le (ι := Fin 4 × Fin (k+1)))
    simp only [Fintype.card_prod,Fintype.card_fin] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ _p ∈ P, B*C := by
      apply sum_le_sum
      intro p hp
      exact hpoint p (mem_filter.mp hp).2
    _ = (P.card : ℝ)*(B*C) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (((4*(k+1):ℕ):ℝ)^(4*(k+1)))*(B*C) :=
      mul_le_mul_of_nonneg_right hcard (by dsimp [B]; positivity)
    _ = _ := by dsimp [B,C]; ring


theorem factorialRatio_mul_pow_le_one_add {m n : ℕ} (hn : 0 < n)
    (hm : 2*m^2 ≤ n) :
    ((Nat.factorial (n-m) : ℝ) / Nat.factorial n) * (n:ℝ)^m ≤
      1 + 2*(m:ℝ)^2/n := by
  have hmn : m ≤ n := by nlinarith [sq_nonneg (m:ℤ)]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hmnR : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hr : (m:ℝ)/(n:ℝ) ≤ 1 := (div_le_one hnR).2 hmnR
  have hb := one_add_mul_le_pow (a := -(m:ℝ)/(n:ℝ)) (by
    rw [neg_div]; linarith) m
  have he : (1+(-(m:ℝ)/(n:ℝ)))*(n:ℝ) = (n:ℝ)-m := by
    field_simp
    ring
  have hp := mul_le_mul_of_nonneg_right hb (le_of_lt (pow_pos hnR m))
  rw [← mul_pow, he] at hp
  have hd : ((n:ℝ)-m)^m ≤ (n.descFactorial m : ℝ) := by
    have hnat : (n-m)^m ≤ n.descFactorial m :=
      (Nat.pow_le_pow_left (by omega : n-m ≤ n+1-m) m).trans
        (Nat.pow_sub_le_descFactorial n m)
    have hc : ((n-m:ℕ):ℝ)^m ≤ (n.descFactorial m : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hmn] at hc
    exact hc
  have hf : (Nat.factorial (n-m):ℝ)*(n.descFactorial m : ℝ) =
      Nat.factorial n := by exact_mod_cast Nat.factorial_mul_descFactorial hmn
  let R : ℝ := (Nat.factorial (n-m):ℝ)/Nat.factorial n * (n:ℝ)^m
  let x : ℝ := (m:ℝ)^2/n
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hR : R ≤ 2 := factorialRatio_mul_pow_le_two hn hm
  have hmul := mul_le_mul_of_nonneg_left (hp.trans hd)
    (show (0:ℝ) ≤ (Nat.factorial (n-m):ℝ)/Nat.factorial n by positivity)
  have hright : (Nat.factorial (n-m):ℝ)/Nat.factorial n *
      (n.descFactorial m:ℝ) = 1 := by
    rw [div_mul_eq_mul_div, hf]
    exact div_self (by positivity)
  rw [hright] at hmul
  have hl : (1-x)*R ≤ 1 := by
    have hid : (1-x)*R =
        (Nat.factorial (n-m):ℝ)/Nat.factorial n *
          ((1+(m:ℝ)*(-(m:ℝ)/(n:ℝ)))*(n:ℝ)^m) := by
      dsimp [x,R]
      ring
    rw [hid]
    exact hmul
  have hxr := mul_le_mul_of_nonneg_left hR hx
  change R ≤ _
  have heq : 2*(m:ℝ)^2/n = 2*x := by dsimp [x]; ring
  rw [heq]
  nlinarith

/-- The compatible no-singleton configuration sum, with its exact factorial weights, is at most
`1 + 32 d²/n` times the no-singleton configuration sum with weights `n^{-|support|}`. -/
theorem compatible_noSingleton_sum_le {d n : ℕ} (hn : 0 < n)
    (hsize : 32*d^2 ≤ n) (a : CoefficientArray d n) :
    |∑ c ∈ (pairConfigNoSingleton d n).filter pairConfigCompatible,
      ((Nat.factorial (n- #(pairConfigSupport c)) : ℝ)/Nat.factorial n) *
        ∏ r : Fin 4, a (c r).1 (c r).2| ≤
    (1+32*(d:ℝ)^2/n) * ∑ c ∈ pairConfigNoSingleton d n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let P := (pairConfigNoSingleton d n).filter pairConfigCompatible
  let B : ℝ := 1+32*(d:ℝ)^2/n
  let w := fun c : PairConfig d n =>
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hw (c : PairConfig d n) : 0 ≤ w c := by dsimp [w]; positivity
  have hpoint (c : PairConfig d n) :
      |((Nat.factorial (n- #(pairConfigSupport c)) : ℝ)/Nat.factorial n) *
        ∏ r : Fin 4, a (c r).1 (c r).2| ≤ B*w c := by
    let m := #(pairConfigSupport c)
    have hm : m ≤ 4*d := card_pairConfigSupport_le c
    have hm2 : 2*m^2 ≤ n := by nlinarith
    have hmR : (m:ℝ) ≤ 4*(d:ℝ) := by exact_mod_cast hm
    have hratio := factorialRatio_mul_pow_le_one_add hn hm2
    have hb : 1+2*(m:ℝ)^2/n ≤ B := by
      dsimp [B]
      have hsq : 2*(m:ℝ)^2 ≤ 32*(d:ℝ)^2 := by
        nlinarith [(show (0:ℝ) ≤ m by positivity), (show (0:ℝ) ≤ d by positivity)]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hsq (le_of_lt hnR))
    have hweight : (Nat.factorial (n-m):ℝ)/Nat.factorial n ≤ B*((n:ℝ)^m)⁻¹ := by
      have h := mul_le_mul_of_nonneg_right (hratio.trans hb)
        (le_of_lt (inv_pos.mpr (pow_pos hnR m)))
      simp only [mul_assoc, mul_inv_cancel₀ (ne_of_gt (pow_pos hnR m)), mul_one] at h
      exact h
    rw [abs_mul, abs_of_nonneg (by positivity :
      (0:ℝ) ≤ (Nat.factorial (n- #(pairConfigSupport c)):ℝ)/Nat.factorial n),
      Finset.abs_prod]
    calc
      _ ≤ (B*((n:ℝ)^m)⁻¹) * ∏ r : Fin 4, |a (c r).1 (c r).2| :=
        mul_le_mul_of_nonneg_right hweight (by positivity)
      _ = B*w c := by dsimp [w,m]; ring
  calc
    _ ≤ ∑ c ∈ P, |((Nat.factorial (n- #(pairConfigSupport c)) : ℝ)/Nat.factorial n) *
        ∏ r : Fin 4, a (c r).1 (c r).2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ P, B*w c := sum_le_sum (fun c _ => hpoint c)
    _ = B*∑ c ∈ P, w c := by rw [mul_sum]
    _ ≤ B*∑ c ∈ pairConfigNoSingleton d n, w c := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun c _ _ => hw c)
    _ = _ := rfl

theorem rawCoefficient_double_uniqueHole {k n : ℕ}
    (a : CoefficientArray (k+1) n) (hs : IsSourceNormalized a)
    (ht : IsTargetNormalized a) (r : Fin (k+1))
    (S T : Fin (k+1) → Fin n) (u v : Fin n) :
    (∑ i ∈ (insert u ((univ.erase r).image S))ᶜ,
      ∑ j ∈ (insert v ((univ.erase r).image T))ᶜ,
        rawCoefficient a (Function.update S r i) (Function.update T r j)) =
      rawCoefficient a (Function.update S r u) (Function.update T r v) := by
  classical
  have hsum (f : Fin n → ℝ) (A : Finset (Fin n)) (z : Fin n)
      (hz : ∀ i ∈ A, f i = 0) (hf : ∑ i, f i = 0) :
      ∑ i ∈ (insert z A)ᶜ, f i = -f z := by
    have hA : ∑ i ∈ A, f i = 0 := sum_eq_zero hz
    have hins : ∑ i ∈ insert z A, f i = f z := by
      by_cases hmem : z ∈ A
      · rw [insert_eq_of_mem hmem, hA, hz z hmem]
      · rw [sum_insert hmem, hA, add_zero]
    have he := sum_compl_add_sum (s := insert z A) f
    rw [hf,hins] at he
    linarith
  have hbad (U : Fin (k+1) → Fin n) (z : Fin n)
      (hz : z ∈ (univ.erase r).image U) :
      ¬Function.Injective (Function.update U r z) := by
    obtain ⟨t,ht,he⟩ := mem_image.mp hz
    have htr : t ≠ r := (mem_erase.mp ht).1
    intro hi
    have heq : Function.update U r z t = Function.update U r z r := by
      rw [Function.update_of_ne htr,Function.update_self]
      exact he
    exact htr (hi heq)
  have hinner (i : Fin n) :
      (∑ j ∈ (insert v ((univ.erase r).image T))ᶜ,
        rawCoefficient a (Function.update S r i) (Function.update T r j)) =
      -rawCoefficient a (Function.update S r i) (Function.update T r v) := by
    apply hsum
    · intro j hj
      simp [rawCoefficient,hbad T j hj]
    · exact sum_rawCoefficient_target_update a ht r (Function.update S r i) T
  simp_rw [hinner]
  rw [sum_neg_distrib]
  have houter :
      (∑ i ∈ (insert u ((univ.erase r).image S))ᶜ,
        rawCoefficient a (Function.update S r i) (Function.update T r v)) =
      -rawCoefficient a (Function.update S r u) (Function.update T r v) := by
    apply hsum
    · intro i hi
      simp [rawCoefficient,hbad S i hi]
    · exact sum_rawCoefficient_source_update a hs r S (Function.update T r v)
  rw [houter,neg_neg]

theorem canonical_uniqueHole_contribution_le {k n : ℕ}
    (hn : 0 < n) (hsize : 2*(k+2)^2 ≤ n)
    (a : CoefficientArray (k+1) n) (hs : IsSourceNormalized a)
    (ht : IsTargetNormalized a) (r : Fin (k+1)) :
    ((Nat.factorial (n-(k+2)):ℝ)/Nat.factorial n) *
      |∑ x : OrderedTuple (k+1) n × OrderedTuple (k+1) n,
        a x.1 x.2^3 *
        ∑ i ∈ (univ.image x.1.val)ᶜ, ∑ j ∈ (univ.image x.2.val)ᶜ,
          rawCoefficient a (Function.update x.1.val r i)
            (Function.update x.2.val r j)| ≤
      2 * (∑ c ∈ pairConfigNoSingleton (k+1) n,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ *
          ∏ t : Fin 4, |a (c t).1 (c t).2|)/n := by
  classical
  have himage (U : Fin (k+1) → Fin n) :
      insert (U r) ((univ.erase r).image U) = univ.image U := by
    rw [← image_insert,insert_erase (mem_univ r)]
  have hfiber (S T : OrderedTuple (k+1) n) :
      (∑ i ∈ (univ.image S.val)ᶜ, ∑ j ∈ (univ.image T.val)ᶜ,
        rawCoefficient a (Function.update S.val r i)
          (Function.update T.val r j)) = a S T := by
    have h := rawCoefficient_double_uniqueHole a hs ht r S.val T.val (S.val r) (T.val r)
    rw [himage,himage] at h
    simp only [Function.update_eq_self] at h
    calc
      _ = rawCoefficient a S.val T.val := h
      _ = a S T := by
        unfold rawCoefficient
        rw [dite_eq_left S.property,dite_eq_left T.property]
        rfl
  have habs (z : ℝ) : z^4 = |z|^4 := by
    calc
      z^4 = (z^2)^2 := by ring
      _ = (|z|^2)^2 := by rw [sq_abs]
      _ = |z|^4 := by ring
  have hsum :
      (∑ x : OrderedTuple (k+1) n × OrderedTuple (k+1) n,
        a x.1 x.2^3 *
        ∑ i ∈ (univ.image x.1.val)ᶜ, ∑ j ∈ (univ.image x.2.val)ᶜ,
          rawCoefficient a (Function.update x.1.val r i)
            (Function.update x.2.val r j)) =
      ∑ x : OrderedTuple (k+1) n × OrderedTuple (k+1) n, |a x.1 x.2|^4 := by
    apply sum_congr rfl
    intro x _
    rw [hfiber]
    calc
      _ = a x.1 x.2^4 := by ring
      _ = _ := habs _
  rw [hsum,abs_of_nonneg (by positivity)]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hratio := factorialRatio_mul_pow_le_two hn hsize
  have hweight : (Nat.factorial (n-(k+2)):ℝ)/Nat.factorial n ≤
      2*((n:ℝ)^(k+2))⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hratio
      (le_of_lt (inv_pos.mpr (pow_pos hnR (k+2))))
    simp only [mul_assoc,mul_inv_cancel₀ (ne_of_gt (pow_pos hnR (k+2))),mul_one] at h
    exact h
  have hdiag := diagonalSum_le_pairConfigNoSingleton_sum a
  calc
    _ ≤ (2*((n:ℝ)^(k+2))⁻¹) *
        ∑ x : OrderedTuple (k+1) n × OrderedTuple (k+1) n, |a x.1 x.2|^4 :=
      mul_le_mul_of_nonneg_right hweight (by positivity)
    _ = (2/n)*(((n:ℝ)^(k+1))⁻¹ *
        ∑ x : OrderedTuple (k+1) n × OrderedTuple (k+1) n, |a x.1 x.2|^4) := by
      rw [show k+2 = (k+1)+1 by omega,pow_succ,mul_inv_rev]
      ring
    _ ≤ (2/n)*_ := mul_le_mul_of_nonneg_left hdiag (by positivity)
    _ = _ := by ring

theorem singleton_minimal_pattern_normalForm {d : ℕ}
    (s : Fin 4 → Fin d → Fin (d+1)) (hs : ∀ r, Function.Injective (s r))
    (l : Fin (d+1)) (r0 : Fin 4) (j0 : Fin d)
    (hl : ∀ r j, s r j = l ↔ r = r0 ∧ j = j0) :
    ∃ b : Fin d ↪ Fin (d+1),
      (∀ j, b j ≠ l) ∧
      s r0 = Function.update b j0 l ∧
      ∀ r, r ≠ r0 → ∃ σ : Equiv.Perm (Fin d), ∀ j, s r (σ j) = b j := by
  classical
  have hnot : ¬Function.Surjective (s r0) := by
    intro h
    have hc := Fintype.card_le_of_surjective _ h
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨q,hq⟩ : ∃ q, ∀ j, s r0 j ≠ q := by
    simpa only [Function.Surjective,not_forall,not_exists] using hnot
  have h0 : s r0 j0 = l := (hl r0 j0).2 ⟨rfl,rfl⟩
  have hql : q ≠ l := by
    intro h
    exact hq j0 (h0.trans h.symm)
  let b0 : Fin d → Fin (d+1) := Function.update (s r0) j0 q
  have hb : Function.Injective b0 := by
    intro i j hij
    by_cases hi : i = j0
    · subst i
      by_cases hj : j = j0
      · exact hj.symm
      · have hh : q = s r0 j := by
          simpa only [b0,Function.update_self,Function.update_of_ne hj] using hij
        exact False.elim (hq j hh.symm)
    · by_cases hj : j = j0
      · subst j
        have hh : s r0 i = q := by
          simpa only [b0,Function.update_self,Function.update_of_ne hi] using hij
        exact False.elim (hq i hh)
      · apply hs r0
        simpa only [b0,Function.update_of_ne hi,Function.update_of_ne hj] using hij
  have hbl (j : Fin d) : b0 j ≠ l := by
    by_cases hj : j = j0
    · subst j
      simp only [b0,Function.update_self]
      exact hql
    · have hne : s r0 j ≠ l := by
        intro h
        exact hj ((hl r0 j).1 h).2
      simpa only [b0,Function.update_of_ne hj] using hne
  refine ⟨⟨b0,hb⟩,hbl,?_,?_⟩
  · funext j
    by_cases hj : j = j0
    · subst j
      simpa only [Function.Embedding.coeFn_mk,Function.update_self] using h0
    · simp only [Function.Embedding.coeFn_mk,Function.update_of_ne hj,b0]
  · intro r hr
    let f : Fin d → {x : Fin (d+1) // x ≠ l} := fun j =>
      ⟨s r j,by intro h; exact hr ((hl r j).1 h).1⟩
    have hf : Function.Injective f := by
      intro i j h
      exact hs r (congrArg Subtype.val h)
    have hc : Fintype.card (Fin d) = Fintype.card {x : Fin (d+1) // x ≠ l} := by
      simp
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2 ⟨hf,hc⟩
    let e := Equiv.ofBijective f hbij
    let g : Fin d → {x : Fin (d+1) // x ≠ l} := fun j => ⟨b0 j,hbl j⟩
    have hg : Function.Injective g := by
      intro i j h
      exact hb (congrArg Subtype.val h)
    let e' := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg,hc⟩)
    refine ⟨e'.trans e.symm,?_⟩
    intro j
    have hh := congrArg Subtype.val (e.apply_symm_apply (e' j))
    exact hh

theorem sum_embeddings_split_missing {d n : ℕ} (b : Fin d ↪ Fin (d+1))
    (l : Fin (d+1)) (hb : ∀ j, b j ≠ l)
    (f : OrderedTuple d n → Fin n → ℝ) :
    (∑ u : Fin (d+1) ↪ Fin n, f ⟨fun j => u (b j),u.injective.comp b.injective⟩ (u l)) =
      ∑ S : OrderedTuple d n, ∑ i ∈ (univ.image S.val)ᶜ, f S i := by
  classical
  let c : Fin (d+1) → Fin (d+1) := Fin.cons l b
  have hc : Function.Injective c := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro h; exact False.elim (hb j h.symm)
    · intro h; exact False.elim (hb i h)
    · intro h
      exact congrArg Fin.succ (b.injective h)
  let e := Equiv.ofBijective c hc.bijective_of_finite
  let E := (e.symm.embeddingCongr (Equiv.refl (Fin n))).trans
    (Equiv.embeddingFinSucc d (Fin n))
  have hsecond (u : Fin (d+1) ↪ Fin n) : ((E u).2 : Fin n) = u l := by rfl
  have hsum :
      (∑ u : Fin (d+1) ↪ Fin n,
        f ⟨fun j => u (b j),u.injective.comp b.injective⟩ (u l)) =
      ∑ q : Σ (S : Fin d ↪ Fin n), {i // i ∉ Set.range S},
        f ⟨q.1,q.1.injective⟩ q.2 := by
    apply Fintype.sum_equiv E
    intro u
    rw [hsecond]
    congr 1
  rw [hsum,Fintype.sum_sigma]
  let Q := Equiv.subtypeInjectiveEquivEmbedding (Fin d) (Fin n)
  apply (Fintype.sum_equiv Q.symm _ _ ?_)
  intro S
  change (∑ i : {i // i ∉ Set.range S}, f ⟨S,S.injective⟩ i) =
    ∑ i ∈ (univ.image (fun j => S j))ᶜ, f ⟨S,S.injective⟩ i
  symm
  apply Finset.sum_subtype
  intro i
  simp only [mem_compl,mem_image,mem_univ,true_and,Set.mem_range]
/-- A pattern with injective rows on `k + 2` labels, one of which occurs only once, contributes at
most `2/n` times the no-singleton configuration sum, via the source/target normalization of the singleton label. -/
theorem minimal_singleton_pattern_contribution_le {k n : ℕ}
    (hn : 0 < n) (hsize : 2*(k+2)^2 ≤ n)
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → Fin (k+2)) (hs : ∀ r, Function.Injective (s r))
    (l : Fin (k+2)) (r0 : Fin 4) (j0 : Fin (k+1))
    (hl : ∀ r j, s r j = l ↔ r = r0 ∧ j = j0) :
    ((Nat.factorial (n-(k+2)):ℝ)/Nat.factorial n) *
      |∑ u : Fin (k+2) ↪ Fin n, ∑ v : Fin (k+2) ↪ Fin n,
        ∏ r, rawCoefficient a (fun j => u (s r j)) (fun j => v (s r j))| ≤
      2 * (∑ c ∈ pairConfigNoSingleton (k+1) n,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ *
          ∏ t : Fin 4, |a (c t).1 (c t).2|)/n := by
  classical
  obtain ⟨b,hb,h0,hσ⟩ := singleton_minimal_pattern_normalForm s hs l r0 j0 hl
  let U (u : Fin (k+2) ↪ Fin n) : OrderedTuple (k+1) n :=
    ⟨fun j => u (b j),u.injective.comp b.injective⟩
  let F (S T : OrderedTuple (k+1) n) (i j : Fin n) :=
    a S T^3 * rawCoefficient a (Function.update S.val j0 i) (Function.update T.val j0 j)
  have hp (u v : Fin (k+2) ↪ Fin n) :
      (∏ r, rawCoefficient a (fun j => u (s r j)) (fun j => v (s r j))) =
      F (U u) (U v) (u l) (v l) := by
    have hother (r : Fin 4) (hr : r ≠ r0) :
        rawCoefficient a (fun j => u (s r j)) (fun j => v (s r j)) = a (U u) (U v) := by
      obtain ⟨σ,hσ⟩ := hσ r hr
      calc
        _ = rawCoefficient a (fun j => u (s r (σ j))) (fun j => v (s r (σ j))) :=
          (rawCoefficient_reindex a ha.coordinateSymmetric σ _ _).symm
        _ = rawCoefficient a (U u).val (U v).val := by
          congr 1 <;> funext j <;> exact congrArg _ (hσ j)
        _ = _ := by
          unfold rawCoefficient
          rw [dite_eq_left (U u).property,dite_eq_left (U v).property]
    have hactive (u : Fin (k+2) ↪ Fin n) :
        (fun j => u (s r0 j)) = Function.update (U u).val j0 (u l) := by
      rw [h0]
      funext j
      by_cases hj : j = j0
      · subst j; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj,U]
    rw [← prod_erase_mul _ _ (mem_univ r0),hactive,hactive]
    have hrest :
        (∏ r ∈ (univ : Finset (Fin 4)).erase r0,
          rawCoefficient a (fun j => u (s r j)) (fun j => v (s r j))) =
        a (U u) (U v)^3 := by
      calc
        _ = ∏ _r ∈ (univ : Finset (Fin 4)).erase r0, a (U u) (U v) :=
          prod_congr rfl (fun r hr => hother r (mem_erase.mp hr).1)
        _ = _ := by simp
    rw [hrest]
  have heq :
      (∑ u : Fin (k+2) ↪ Fin n, ∑ v : Fin (k+2) ↪ Fin n,
        ∏ r, rawCoefficient a (fun j => u (s r j)) (fun j => v (s r j))) =
      ∑ x : OrderedTuple (k+1) n × OrderedTuple (k+1) n,
        a x.1 x.2^3 *
        ∑ i ∈ (univ.image x.1.val)ᶜ, ∑ j ∈ (univ.image x.2.val)ᶜ,
          rawCoefficient a (Function.update x.1.val j0 i)
            (Function.update x.2.val j0 j) := by
    simp_rw [hp]
    have hv (u : Fin (k+2) ↪ Fin n) :
        (∑ v : Fin (k+2) ↪ Fin n, F (U u) (U v) (u l) (v l)) =
        ∑ T : OrderedTuple (k+1) n, ∑ j ∈ (univ.image T.val)ᶜ,
          F (U u) T (u l) j :=
      sum_embeddings_split_missing b l hb (fun T j => F (U u) T (u l) j)
    simp_rw [hv]
    rw [sum_embeddings_split_missing b l hb
      (fun S i => ∑ T : OrderedTuple (k+1) n,
        ∑ j ∈ (univ.image T.val)ᶜ, F S T i j)]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro S _
    rw [sum_comm]
    apply sum_congr rfl
    intro T _
    simp only [F,mul_sum]
  rw [heq]
  exact canonical_uniqueHole_contribution_le hn hsize a ha.source ha.target j0


/-- From a pair of ordered triples `(S, T)`, the incompatible configuration
`(X, X, Z, Z)` with `X = (S₀S₁, T₀T₁)` and `Z = (S₂S₀, T₂T₁)`: the source `S₀` is matched to `T₀`
in `X` but to `T₁` in `Z`. -/
def degreeTwoSlackBadConfig {n : ℕ}
    (q : OrderedTuple 3 n × OrderedTuple 3 n) : PairConfig 2 n :=
  let X : OrderedTuple 2 n × OrderedTuple 2 n :=
    (⟨fun j => q.1.val ((![0,1] : Fin 2 → Fin 3) j), q.1.property.comp (by decide)⟩,
     ⟨fun j => q.2.val ((![0,1] : Fin 2 → Fin 3) j), q.2.property.comp (by decide)⟩)
  let Z : OrderedTuple 2 n × OrderedTuple 2 n :=
    (⟨fun j => q.1.val ((![2,0] : Fin 2 → Fin 3) j), q.1.property.comp (by decide)⟩,
     ⟨fun j => q.2.val ((![2,1] : Fin 2 → Fin 3) j), q.2.property.comp (by decide)⟩)
  ![X,X,Z,Z]

theorem degreeTwoSlackBadConfig_injective {n : ℕ} :
    Function.Injective (@degreeTwoSlackBadConfig n) := by
  intro q p h
  apply Prod.ext
  · apply Subtype.ext
    funext j
    fin_cases j
    · exact congrArg (fun c : PairConfig 2 n => (c 0).1.val 0) h
    · exact congrArg (fun c : PairConfig 2 n => (c 0).1.val 1) h
    · exact congrArg (fun c : PairConfig 2 n => (c 2).1.val 0) h
  · apply Subtype.ext
    funext j
    fin_cases j
    · exact congrArg (fun c : PairConfig 2 n => (c 0).2.val 0) h
    · exact congrArg (fun c : PairConfig 2 n => (c 0).2.val 1) h
    · exact congrArg (fun c : PairConfig 2 n => (c 2).2.val 0) h

theorem degreeTwoSlackBadConfig_mem_incompatible {n : ℕ}
    (q : OrderedTuple 3 n × OrderedTuple 3 n) :
    degreeTwoSlackBadConfig q ∈
      (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c) := by
  classical
  apply mem_filter.mpr
  constructor
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro a ha
    change (univ.filter (fun z : Fin 4 × Fin 2 =>
      pairConfigCoord (degreeTwoSlackBadConfig q) z = a)).card = 1 at ha
    obtain ⟨z,hz⟩ := card_eq_one.mp ha
    have hzmem : z ∈ univ.filter (fun z : Fin 4 × Fin 2 =>
        pairConfigCoord (degreeTwoSlackBadConfig q) z = a) := by
      rw [hz]; exact mem_singleton_self _
    have hza := (mem_filter.mp hzmem).2
    have hother : ∃ r : Fin 4, r ≠ z.1 ∧
        degreeTwoSlackBadConfig q r = degreeTwoSlackBadConfig q z.1 := by
      rcases z with ⟨r,j⟩
      fin_cases r
      · exact ⟨1,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
      · exact ⟨0,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
      · exact ⟨3,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
      · exact ⟨2,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
    obtain ⟨r,hr,he⟩ := hother
    have hnew : (r,z.2) ∈ univ.filter (fun z : Fin 4 × Fin 2 =>
        pairConfigCoord (degreeTwoSlackBadConfig q) z = a) := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change pairCoordinate ((degreeTwoSlackBadConfig q r).1.val z.2)
        ((degreeTwoSlackBadConfig q r).2.val z.2) = a
      rw [he]
      exact hza
    rw [hz,mem_singleton] at hnew
    exact hr (congrArg Prod.fst hnew)
  · intro h
    have he := (h (0,0) (2,1)).mp (by rfl)
    have h01 : (0 : Fin 3) = 1 := q.2.property he
    norm_num at h01
theorem degreeTwoSlackBadConfig_support_card {n : ℕ}
    (q : OrderedTuple 3 n × OrderedTuple 3 n) :
    #(pairConfigSupport (degreeTwoSlackBadConfig q)) = 4 := by
  classical
  let e : Fin 4 → Fin 3 × Fin 3 := ![(0,0),(1,1),(2,2),(0,1)]
  let Q : Fin 4 → Fin (n*n) := fun i => pairCoordinate (q.1.val (e i).1) (q.2.val (e i).2)
  have hpair : Function.Injective (fun p : Fin 3 × Fin 3 =>
      pairCoordinate (q.1.val p.1) (q.2.val p.2)) := by
    intro x y h
    have hh := (finProdFinEquiv (m := n) (n := n)).injective h
    exact Prod.ext (q.1.property (congrArg Prod.fst hh))
      (q.2.property (congrArg Prod.snd hh))
  have hQ : Function.Injective Q := hpair.comp (by decide : Function.Injective e)
  have hset : pairConfigSupport (degreeTwoSlackBadConfig q) = univ.image Q := by
    rw [pairConfigSupport_eq_image]
    ext z
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨r,j⟩,h⟩
      fin_cases r <;> fin_cases j <;>
        first | exact ⟨0,h⟩ | exact ⟨1,h⟩ | exact ⟨2,h⟩ | exact ⟨3,h⟩
    · rintro ⟨i,h⟩
      fin_cases i
      · exact ⟨(0,0),h⟩
      · exact ⟨(0,1),h⟩
      · exact ⟨(2,0),h⟩
      · exact ⟨(2,1),h⟩
  rw [hset,card_image_of_injective _ hQ]
  simp

theorem degreeTwoSlackBadConfig_sum_le {n : ℕ} (a : CoefficientArray 2 n) :
    ((n:ℝ)^4)⁻¹ * ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
      ∏ r : Fin 4, |a (degreeTwoSlackBadConfig q r).1 (degreeTwoSlackBadConfig q r).2| ≤
    ∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  rw [mul_sum]
  apply sum_le_sum_of_injOn degreeTwoSlackBadConfig degreeTwoSlackBadConfig_injective.injOn
    (by
      intro c hc
      obtain ⟨q,_,rfl⟩ := mem_image.mp hc
      exact degreeTwoSlackBadConfig_mem_incompatible q)
  · intro q _
    rw [degreeTwoSlackBadConfig_support_card]
  · intro c _ _
    positivity


/-- From a pair of ordered triples `(S, T)`, the compatible configuration `(X, X, Z, Z)` with
`X = (S₀S₁, T₀T₁)` and `Z = (S₀S₂, T₀T₂)`. -/
def degreeTwoSlackGoodConfig {n : ℕ}
    (q : OrderedTuple 3 n × OrderedTuple 3 n) : PairConfig 2 n :=
  let X : OrderedTuple 2 n × OrderedTuple 2 n :=
    (⟨fun j => q.1.val ((![0,1] : Fin 2 → Fin 3) j), q.1.property.comp (by decide)⟩,
     ⟨fun j => q.2.val ((![0,1] : Fin 2 → Fin 3) j), q.2.property.comp (by decide)⟩)
  let Z : OrderedTuple 2 n × OrderedTuple 2 n :=
    (⟨fun j => q.1.val ((![0,2] : Fin 2 → Fin 3) j), q.1.property.comp (by decide)⟩,
     ⟨fun j => q.2.val ((![0,2] : Fin 2 → Fin 3) j), q.2.property.comp (by decide)⟩)
  ![X,X,Z,Z]

theorem degreeTwoSlackGoodConfig_injective {n : ℕ} :
    Function.Injective (@degreeTwoSlackGoodConfig n) := by
  intro q p h
  apply Prod.ext
  · apply Subtype.ext
    funext j
    fin_cases j
    · exact congrArg (fun c : PairConfig 2 n => (c 0).1.val 0) h
    · exact congrArg (fun c : PairConfig 2 n => (c 0).1.val 1) h
    · exact congrArg (fun c : PairConfig 2 n => (c 2).1.val 1) h
  · apply Subtype.ext
    funext j
    fin_cases j
    · exact congrArg (fun c : PairConfig 2 n => (c 0).2.val 0) h
    · exact congrArg (fun c : PairConfig 2 n => (c 0).2.val 1) h
    · exact congrArg (fun c : PairConfig 2 n => (c 2).2.val 1) h

theorem degreeTwoSlackGoodConfig_mem_compatible {n : ℕ}
    (q : OrderedTuple 3 n × OrderedTuple 3 n) :
    degreeTwoSlackGoodConfig q ∈
      (pairConfigNoSingleton 2 n).filter pairConfigCompatible := by
  classical
  apply mem_filter.mpr
  constructor
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro a ha
    change (univ.filter (fun z : Fin 4 × Fin 2 =>
      pairConfigCoord (degreeTwoSlackGoodConfig q) z = a)).card = 1 at ha
    obtain ⟨z,hz⟩ := card_eq_one.mp ha
    have hzmem : z ∈ univ.filter (fun z : Fin 4 × Fin 2 =>
        pairConfigCoord (degreeTwoSlackGoodConfig q) z = a) := by
      rw [hz]; exact mem_singleton_self _
    have hza := (mem_filter.mp hzmem).2
    have hother : ∃ r : Fin 4, r ≠ z.1 ∧
        degreeTwoSlackGoodConfig q r = degreeTwoSlackGoodConfig q z.1 := by
      rcases z with ⟨r,j⟩
      fin_cases r
      · exact ⟨1,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
      · exact ⟨0,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
      · exact ⟨3,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
      · exact ⟨2,by intro h; have hh := congrArg Fin.val h; norm_num at hh,rfl⟩
    obtain ⟨r,hr,he⟩ := hother
    have hnew : (r,z.2) ∈ univ.filter (fun z : Fin 4 × Fin 2 =>
        pairConfigCoord (degreeTwoSlackGoodConfig q) z = a) := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change pairCoordinate ((degreeTwoSlackGoodConfig q r).1.val z.2)
        ((degreeTwoSlackGoodConfig q r).2.val z.2) = a
      rw [he]
      exact hza
    rw [hz,mem_singleton] at hnew
    exact hr (congrArg Prod.fst hnew)
  · intro x y
    rcases x with ⟨r,i⟩
    rcases y with ⟨t,j⟩
    fin_cases r <;> fin_cases t <;>
      exact q.1.property.eq_iff.trans q.2.property.eq_iff.symm
theorem degreeTwoSlackGoodConfig_support_card {n : ℕ}
    (q : OrderedTuple 3 n × OrderedTuple 3 n) :
    #(pairConfigSupport (degreeTwoSlackGoodConfig q)) = 3 := by
  classical
  let Q : Fin 3 → Fin (n*n) := fun i => pairCoordinate (q.1.val i) (q.2.val i)
  have hQ : Function.Injective Q := pairCoordinate_tuple_injective q.1 q.2
  have hset : pairConfigSupport (degreeTwoSlackGoodConfig q) = univ.image Q := by
    rw [pairConfigSupport_eq_image]
    ext z
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨r,j⟩,h⟩
      fin_cases r <;> fin_cases j <;>
        first | exact ⟨0,h⟩ | exact ⟨1,h⟩ | exact ⟨2,h⟩
    · rintro ⟨i,h⟩
      fin_cases i
      · exact ⟨(0,0),h⟩
      · exact ⟨(0,1),h⟩
      · exact ⟨(2,1),h⟩
  rw [hset,card_image_of_injective _ hQ]
  simp

theorem degreeTwoSlackGoodConfig_sum_le {n : ℕ} (a : CoefficientArray 2 n) :
    ((n:ℝ)^3)⁻¹ * ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
      ∏ r : Fin 4, |a (degreeTwoSlackGoodConfig q r).1 (degreeTwoSlackGoodConfig q r).2| ≤
    ∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  rw [mul_sum]
  apply sum_le_sum_of_injOn degreeTwoSlackGoodConfig degreeTwoSlackGoodConfig_injective.injOn
    (by
      intro c hc
      obtain ⟨q,_,rfl⟩ := mem_image.mp hc
      exact degreeTwoSlackGoodConfig_mem_compatible q)
  · intro q _
    rw [degreeTwoSlackGoodConfig_support_card]
  · intro c _ _
    positivity

theorem degreeTwo_crossTerm_slack_le {n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 2 n) (η : ℝ) (hη : 0 < η) :
    |∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
      (a (degreeTwoSlackGoodConfig q 0).1 (degreeTwoSlackGoodConfig q 0).2)^2 *
      a (degreeTwoSlackGoodConfig q 2).1 (degreeTwoSlackGoodConfig q 2).2 *
      a (degreeTwoSlackBadConfig q 2).1 (degreeTwoSlackBadConfig q 2).2| / (n:ℝ)^4 ≤
    (∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)/(2*η*n) +
    (η/2)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) := by
  classical
  let X := fun q : OrderedTuple 3 n × OrderedTuple 3 n =>
    a (degreeTwoSlackGoodConfig q 0).1 (degreeTwoSlackGoodConfig q 0).2
  let Y := fun q : OrderedTuple 3 n × OrderedTuple 3 n =>
    a (degreeTwoSlackGoodConfig q 2).1 (degreeTwoSlackGoodConfig q 2).2
  let Z := fun q : OrderedTuple 3 n × OrderedTuple 3 n =>
    a (degreeTwoSlackBadConfig q 2).1 (degreeTwoSlackBadConfig q 2).2
  have hgprod (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      (∏ r : Fin 4, |a (degreeTwoSlackGoodConfig q r).1 (degreeTwoSlackGoodConfig q r).2|) =
        X q^2 * Y q^2 := by
    rw [Fin.prod_univ_four]
    change |X q| * |X q| * |Y q| * |Y q| = _
    calc
      _ = |X q| ^2* |Y q| ^2 := by ring
      _ = _ := by rw [sq_abs,sq_abs]
  have hbprod (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      (∏ r : Fin 4, |a (degreeTwoSlackBadConfig q r).1 (degreeTwoSlackBadConfig q r).2|) =
        X q^2 * Z q^2 := by
    rw [Fin.prod_univ_four]
    change |X q| * |X q| * |Z q| * |Z q| = _
    calc
      _ = |X q| ^2* |Z q| ^2 := by ring
      _ = _ := by rw [sq_abs,sq_abs]
  have hg := degreeTwoSlackGoodConfig_sum_le a
  have hb := degreeTwoSlackBadConfig_sum_le a
  simp_rw [hgprod] at hg
  simp_rw [hbprod] at hb
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hη0 : η ≠ 0 := ne_of_gt hη
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt hnR
  have hpoint (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      |X q^2 * Y q * Z q| ≤ X q^2*Y q^2/(2*η)+(η/2)*(X q^2*Z q^2) := by
    have ht : 2*η* |Y q*Z q| ≤ Y q^2+η^2*Z q^2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|Y q|-η* |Z q|),sq_abs (Y q),sq_abs (Z q)]
    have hh := mul_le_mul_of_nonneg_left ht (sq_nonneg (X q))
    calc
      _ = X q^2* |Y q*Z q| := by
        rw [mul_assoc,abs_mul,abs_of_nonneg (sq_nonneg (X q))]
      _ ≤ (X q^2*(Y q^2+η^2*Z q^2))/(2*η) := by
        apply (le_div_iff₀ (by positivity : (0:ℝ)<2*η)).2
        nlinarith [hh]
      _ = _ := by field_simp
  have hsum :
      |∑ q, X q^2*Y q*Z q| ≤
        (∑ q, X q^2*Y q^2)/(2*η)+(η/2)*(∑ q, X q^2*Z q^2) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ q, (X q^2*Y q^2/(2*η)+(η/2)*(X q^2*Z q^2)) :=
        sum_le_sum (fun q _ => hpoint q)
      _ = _ := by rw [sum_add_distrib,sum_div,mul_sum]
  change |∑ q, X q^2*Y q*Z q|/(n:ℝ)^4 ≤ _
  calc
    _ ≤ ((∑ q, X q^2*Y q^2)/(2*η)+(η/2)*(∑ q, X q^2*Z q^2))/(n:ℝ)^4 :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = (((n:ℝ)^3)⁻¹ * ∑ q, X q^2*Y q^2)/(2*η*n) +
        (η/2)*(((n:ℝ)^4)⁻¹ * ∑ q, X q^2*Z q^2) := by
      field_simp
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hg (by positivity))
      (mul_le_mul_of_nonneg_left hb (by positivity))


theorem degreeTwo_double_twoHole_normalization {n : ℕ}
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a) (ht : IsTargetNormalized a)
    (S T : OrderedTuple 3 n) :
    (∑ i ∈ (univ.image S.val)ᶜ, ∑ j ∈ (univ.image T.val)ᶜ,
      rawCoefficient a ![i,S.val 0] ![j,T.val 0]) =
      rawCoefficient a ![S.val 1,S.val 0] ![T.val 1,T.val 0] +
      rawCoefficient a ![S.val 1,S.val 0] ![T.val 2,T.val 0] +
      rawCoefficient a ![S.val 2,S.val 0] ![T.val 1,T.val 0] +
      rawCoefficient a ![S.val 2,S.val 0] ![T.val 2,T.val 0] := by
  classical
  have hcompl (U : OrderedTuple 3 n) (f : Fin n → ℝ)
      (hf : ∑ i, f i = 0) (hz : f (U.val 0) = 0) :
      ∑ i ∈ (univ.image U.val)ᶜ, f i = -(f (U.val 1)+f (U.val 2)) := by
    have he := sum_compl_add_sum (s := univ.image U.val) f
    rw [sum_image U.property.injOn,Fin.sum_univ_three,hz,zero_add,hf] at he
    linarith
  have hupdate (i z : Fin n) :
      Function.update (![z,z] : Fin 2 → Fin n) 0 i = ![i,z] := by
    funext j
    fin_cases j <;> rfl
  have hbad (z : Fin n) : ¬Function.Injective (![z,z] : Fin 2 → Fin n) := by
    intro h
    have he : (0 : Fin 2) = 1 := h (by rfl)
    norm_num at he
  have hsource (j : Fin n) :
      (∑ i ∈ (univ.image S.val)ᶜ,
        rawCoefficient a ![i,S.val 0] ![j,T.val 0]) =
        -(rawCoefficient a ![S.val 1,S.val 0] ![j,T.val 0] +
          rawCoefficient a ![S.val 2,S.val 0] ![j,T.val 0]) := by
    apply hcompl
    · have h := sum_rawCoefficient_source_update a hs 0 ![S.val 0,S.val 0] ![j,T.val 0]
      simp_rw [hupdate] at h
      exact h
    · simp [rawCoefficient,hbad]
  have htarget (i : Fin n) :
      (∑ j ∈ (univ.image T.val)ᶜ,
        rawCoefficient a ![i,S.val 0] ![j,T.val 0]) =
        -(rawCoefficient a ![i,S.val 0] ![T.val 1,T.val 0] +
          rawCoefficient a ![i,S.val 0] ![T.val 2,T.val 0]) := by
    apply hcompl
    · have h := sum_rawCoefficient_target_update a ht 0 ![i,S.val 0] ![T.val 0,T.val 0]
      simp_rw [hupdate] at h
      exact h
    · simp [rawCoefficient,hbad]
  simp_rw [htarget]
  rw [sum_neg_distrib,sum_add_distrib,hsource,hsource]
  ring
theorem degreeTwo_fourLabel_pattern_expansion {n : ℕ}
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a) (ht : IsTargetNormalized a) :
    (∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
      (rawCoefficient a ![u 1,u 3] ![v 1,v 3] *
        (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^2) *
          rawCoefficient a ![u 0,u 1] ![v 0,v 1]) =
    ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n,
      (rawCoefficient a ![S.val 0,S.val 2] ![T.val 0,T.val 2] *
        (rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2])^2) *
      (rawCoefficient a ![S.val 1,S.val 0] ![T.val 1,T.val 0] +
       rawCoefficient a ![S.val 1,S.val 0] ![T.val 2,T.val 0] +
       rawCoefficient a ![S.val 2,S.val 0] ![T.val 1,T.val 0] +
       rawCoefficient a ![S.val 2,S.val 0] ![T.val 2,T.val 0]) := by
  classical
  let b : Fin 3 ↪ Fin 4 := ⟨Fin.succ,Fin.succ_injective 3⟩
  have hb : ∀ j, b j ≠ 0 := fun j => Fin.succ_ne_zero j
  let U (u : Fin 4 ↪ Fin n) : OrderedTuple 3 n :=
    ⟨fun j => u (b j),u.injective.comp b.injective⟩
  let B (S T : OrderedTuple 3 n) :=
    rawCoefficient a ![S.val 0,S.val 2] ![T.val 0,T.val 2] *
      (rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2])^2
  let F (S T : OrderedTuple 3 n) (i j : Fin n) :=
    B S T * rawCoefficient a ![i,S.val 0] ![j,T.val 0]
  change (∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
    F (U u) (U v) (u 0) (v 0)) = _
  have hv (u : Fin 4 ↪ Fin n) :
      (∑ v : Fin 4 ↪ Fin n, F (U u) (U v) (u 0) (v 0)) =
      ∑ T : OrderedTuple 3 n, ∑ j ∈ (univ.image T.val)ᶜ, F (U u) T (u 0) j :=
    sum_embeddings_split_missing b 0 hb (fun T j => F (U u) T (u 0) j)
  simp_rw [hv]
  rw [sum_embeddings_split_missing b 0 hb
    (fun S i => ∑ T : OrderedTuple 3 n, ∑ j ∈ (univ.image T.val)ᶜ, F S T i j)]
  apply sum_congr rfl
  intro S _
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  change (∑ i ∈ (univ.image S.val)ᶜ, ∑ j ∈ (univ.image T.val)ᶜ,
    B S T * rawCoefficient a ![i,S.val 0] ![j,T.val 0]) = _
  simp_rw [← mul_sum]
  rw [degreeTwo_double_twoHole_normalization a hs ht]

theorem degreeTwo_fourLabel_crossTerm_le {n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 2 n) (ha : IsCoordinateSymmetric a)
    (η : ℝ) (hη : 0 < η) :
    |∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
      rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] *
      (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2])^2 *
      rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 1,q.2.val 0]|/(n:ℝ)^4 ≤
    (∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)/(2*η*n) +
    (η/2)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) := by
  classical
  let e : OrderedTuple 3 n ≃ OrderedTuple 3 n :=
    { toFun := fun S => ⟨fun j => S.val j.rev,S.property.comp Fin.rev_injective⟩
      invFun := fun S => ⟨fun j => S.val j.rev,S.property.comp Fin.rev_injective⟩
      left_inv := by intro S; apply Subtype.ext; funext j; simp
      right_inv := by intro S; apply Subtype.ext; funext j; simp }
  have hswap (x y z w : Fin n) :
      rawCoefficient a ![x,y] ![z,w] = rawCoefficient a ![y,x] ![w,z] := by
    calc
      _ = rawCoefficient a (fun j => (![x,y] : Fin 2 → Fin n) (Fin.revPerm j))
          (fun j => (![z,w] : Fin 2 → Fin n) (Fin.revPerm j)) :=
        (rawCoefficient_reindex a ha Fin.revPerm _ _).symm
      _ = _ := by congr 1 <;> funext j <;> fin_cases j <;> rfl
  have hraw (S T : OrderedTuple 2 n) : rawCoefficient a S.val T.val = a S T := by
    unfold rawCoefficient
    rw [dite_eq_left S.property,dite_eq_left T.property]
    rfl
  have heq :
      (∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] *
        (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2])^2 *
        rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 1,q.2.val 0]) =
      ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        (a (degreeTwoSlackGoodConfig q 0).1 (degreeTwoSlackGoodConfig q 0).2)^2 *
        a (degreeTwoSlackGoodConfig q 2).1 (degreeTwoSlackGoodConfig q 2).2 *
        a (degreeTwoSlackBadConfig q 2).1 (degreeTwoSlackBadConfig q 2).2 := by
    apply Fintype.sum_equiv (e.prodCongr e)
    intro q
    have hx :
        a (degreeTwoSlackGoodConfig ((e.prodCongr e) q) 0).1
          (degreeTwoSlackGoodConfig ((e.prodCongr e) q) 0).2 =
        rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2] := by
      rw [← hraw]
      calc
        _ = rawCoefficient a ![q.1.val 2,q.1.val 1] ![q.2.val 2,q.2.val 1] := by
          congr 1 <;> funext j <;> fin_cases j <;> rfl
        _ = _ := hswap _ _ _ _
    have hy :
        a (degreeTwoSlackGoodConfig ((e.prodCongr e) q) 2).1
          (degreeTwoSlackGoodConfig ((e.prodCongr e) q) 2).2 =
        rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] := by
      rw [← hraw]
      calc
        _ = rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 2,q.2.val 0] := by
          congr 1 <;> funext j <;> fin_cases j <;> rfl
        _ = _ := hswap _ _ _ _
    have hz :
        a (degreeTwoSlackBadConfig ((e.prodCongr e) q) 2).1
          (degreeTwoSlackBadConfig ((e.prodCongr e) q) 2).2 =
        rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 1,q.2.val 0] := by
      rw [← hraw]
      calc
        _ = rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 1] := by
          congr 1 <;> funext j <;> fin_cases j <;> rfl
        _ = _ := hswap _ _ _ _
    rw [hx,hy,hz]
    ring
  rw [heq]
  exact degreeTwo_crossTerm_slack_le hn a η hη

theorem noSingleton_split_mass_transpose {d n : ℕ}
    (a : CoefficientArray d n) (b : Bool) :
    (∑ c ∈ (pairConfigNoSingleton d n).filter
        (fun c => if b then pairConfigCompatible c else ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).2 (c r).1|) =
    ∑ c ∈ (pairConfigNoSingleton d n).filter
        (fun c => if b then pairConfigCompatible c else ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let τ : PairConfig d n ≃ PairConfig d n :=
    Equiv.piCongrRight (fun _ : Fin 4 =>
      Equiv.prodComm (OrderedTuple d n) (OrderedTuple d n))
  let e : Fin (n*n) ≃ Fin (n*n) :=
    (finProdFinEquiv (m := n) (n := n)).symm.trans
      ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv)
  have hτ (c : PairConfig d n) : τ (τ c) = c := by
    funext r
    exact Prod.swap_swap (c r)
  have hcoord (c : PairConfig d n) (z : Fin 4 × Fin d) :
      pairConfigCoord (τ c) z = e (pairConfigCoord c z) := by
    simp [pairConfigCoord,pairCoordinate,e,τ]
  have hmult (c : PairConfig d n) (q : Fin (n*n)) :
      pairConfigMult (τ c) (e q) = pairConfigMult c q := by
    unfold pairConfigMult
    congr 1
    ext z
    simp only [mem_filter,mem_univ,true_and,hcoord,e.injective.eq_iff]
  have hmem (c : PairConfig d n) :
      τ c ∈ pairConfigNoSingleton d n ↔ c ∈ pairConfigNoSingleton d n := by
    simp only [mem_pairConfigNoSingleton]
    constructor
    · intro h q
      have hh := h (e q)
      rw [hmult] at hh
      exact hh
    · intro h q
      obtain ⟨q,rfl⟩ := e.surjective q
      rw [hmult]
      exact h q
  have hcard (c : PairConfig d n) :
      #(pairConfigSupport (τ c)) = #(pairConfigSupport c) := by
    have heq : pairConfigSupport (τ c) = (pairConfigSupport c).image e := by
      rw [pairConfigSupport_eq_image,pairConfigSupport_eq_image,image_image]
      congr 1
      funext z
      exact hcoord c z
    rw [heq,card_image_of_injective _ e.injective]
  have hcompat (c : PairConfig d n) :
      pairConfigCompatible (τ c) ↔ pairConfigCompatible c := by
    constructor
    · intro h x y
      exact (h x y).symm
    · intro h x y
      exact (h x y).symm
  apply sum_bij (fun c _ => τ c)
  · intro c hc
    simpa only [mem_filter,hmem,hcompat] using hc
  · intro c hc c' hc' h
    exact τ.injective h
  · intro c hc
    refine ⟨τ c,?_,hτ c⟩
    simpa only [mem_filter,hmem,hcompat] using hc
  · intro c _
    rw [hcard]
    rfl
theorem degreeTwo_fourLabel_otherCrossTerm_le {n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 2 n) (ha : IsCoordinateSymmetric a)
    (η : ℝ) (hη : 0 < η) :
    |∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
      rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] *
      (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2])^2 *
      rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 2,q.2.val 0]|/(n:ℝ)^4 ≤
    (∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)/(2*η*n) +
    (η/2)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) := by
  classical
  have haT : IsCoordinateSymmetric (fun S T => a T S) := fun σ S T => ha σ T S
  have h := degreeTwo_fourLabel_crossTerm_le hn (fun S T => a T S) haT η hη
  have hraw (S T : Fin 2 → Fin n) :
      rawCoefficient (fun S T => a T S) S T = rawCoefficient a T S := by
    by_cases hS : Function.Injective S <;> by_cases hT : Function.Injective T <;>
      simp [rawCoefficient,hS,hT]
  simp_rw [hraw] at h
  have hg :
      (∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).2 (c r).1|) =
      ∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| :=
    noSingleton_split_mass_transpose a true
  have hb :
      (∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).2 (c r).1|) =
      ∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| :=
    noSingleton_split_mass_transpose a false
  rw [hg,hb] at h
  have heq :
      (∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] *
        (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2])^2 *
        rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 2,q.2.val 0]) =
      ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        rawCoefficient a ![q.2.val 0,q.2.val 2] ![q.1.val 0,q.1.val 2] *
        (rawCoefficient a ![q.2.val 1,q.2.val 2] ![q.1.val 1,q.1.val 2])^2 *
        rawCoefficient a ![q.2.val 1,q.2.val 0] ![q.1.val 2,q.1.val 0] := by
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun q => rfl)
  rw [heq]
  exact h


/-- From a pair of ordered triples `(S, T)`, the compatible configuration whose four slots use the
index pairs `(0,2), (1,2), (1,2)` and `(1,0)` (if `b`) or `(2,0)` (otherwise), applied to `S` and
`T` alike. -/
def degreeTwoTerminalCompatibleConfig {n : ℕ}
    (b : Bool) (q : OrderedTuple 3 n × OrderedTuple 3 n) : PairConfig 2 n :=
  let s : Fin 4 → Fin 2 → Fin 3 :=
    ![![0,2],![1,2],![1,2],if b then ![1,0] else ![2,0]]
  fun r =>
    (⟨fun j => q.1.val (s r j),q.1.property.comp (by cases b <;> fin_cases r <;> decide)⟩,
     ⟨fun j => q.2.val (s r j),q.2.property.comp (by cases b <;> fin_cases r <;> decide)⟩)

theorem degreeTwoTerminalCompatibleConfig_sum_le {n : ℕ}
    (a : CoefficientArray 2 n) (b : Bool) :
    ((n:ℝ)^3)⁻¹ * ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
      ∏ r : Fin 4, |a (degreeTwoTerminalCompatibleConfig b q r).1
        (degreeTwoTerminalCompatibleConfig b q r).2| ≤
    ∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let s : Fin 4 → Fin 2 → Fin 3 :=
    ![![0,2],![1,2],![1,2],if b then ![1,0] else ![2,0]]
  have hinj : Function.Injective (@degreeTwoTerminalCompatibleConfig n b) := by
    intro q p h
    apply Prod.ext
    · apply Subtype.ext
      funext j
      fin_cases j
      · exact congrArg (fun c : PairConfig 2 n => (c 0).1.val 0) h
      · exact congrArg (fun c : PairConfig 2 n => (c 1).1.val 0) h
      · exact congrArg (fun c : PairConfig 2 n => (c 0).1.val 1) h
    · apply Subtype.ext
      funext j
      fin_cases j
      · exact congrArg (fun c : PairConfig 2 n => (c 0).2.val 0) h
      · exact congrArg (fun c : PairConfig 2 n => (c 1).2.val 0) h
      · exact congrArg (fun c : PairConfig 2 n => (c 0).2.val 1) h
  have hslots (z : Fin 4 × Fin 2) : ∃ w : Fin 4 × Fin 2,
      w ≠ z ∧ s w.1 w.2 = s z.1 z.2 := by
    dsimp [s]
    clear hinj
    revert z b
    decide
  have hcoord (q : OrderedTuple 3 n × OrderedTuple 3 n) (z : Fin 4 × Fin 2) :
      pairConfigCoord (degreeTwoTerminalCompatibleConfig b q) z =
      pairCoordinate (q.1.val (s z.1 z.2)) (q.2.val (s z.1 z.2)) := rfl
  have hmem (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      degreeTwoTerminalCompatibleConfig b q ∈
        (pairConfigNoSingleton 2 n).filter pairConfigCompatible := by
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro key hkey
      change (univ.filter (fun z : Fin 4 × Fin 2 =>
        pairConfigCoord (degreeTwoTerminalCompatibleConfig b q) z = key)).card = 1 at hkey
      obtain ⟨z,hz⟩ := card_eq_one.mp hkey
      have hzmem : z ∈ univ.filter (fun z : Fin 4 × Fin 2 =>
          pairConfigCoord (degreeTwoTerminalCompatibleConfig b q) z = key) := by
        rw [hz]; exact mem_singleton_self _
      obtain ⟨w,hw,he⟩ := hslots z
      have hwmem : w ∈ univ.filter (fun z : Fin 4 × Fin 2 =>
          pairConfigCoord (degreeTwoTerminalCompatibleConfig b q) z = key) := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        rw [hcoord,he,← hcoord]
        exact (mem_filter.mp hzmem).2
      rw [hz,mem_singleton] at hwmem
      exact hw hwmem
    · intro x y
      exact q.1.property.eq_iff.trans q.2.property.eq_iff.symm
  have hcard (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      #(pairConfigSupport (degreeTwoTerminalCompatibleConfig b q)) = 3 := by
    let Q : Fin 3 → Fin (n*n) := fun j => pairCoordinate (q.1.val j) (q.2.val j)
    have heq : pairConfigSupport (degreeTwoTerminalCompatibleConfig b q) = univ.image Q := by
      rw [pairConfigSupport_eq_image]
      ext key
      simp only [mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨z,h⟩
        exact ⟨s z.1 z.2,h⟩
      · rintro ⟨j,h⟩
        fin_cases j
        · exact ⟨(0,0),h⟩
        · exact ⟨(1,0),h⟩
        · exact ⟨(0,1),h⟩
    rw [heq,card_image_of_injective _ (pairCoordinate_tuple_injective q.1 q.2)]
    simp
  rw [mul_sum]
  apply sum_le_sum_of_injOn (degreeTwoTerminalCompatibleConfig b) hinj.injOn
    (by intro c hc; obtain ⟨q,_,rfl⟩ := mem_image.mp hc; exact hmem q)
  · intro q _
    rw [hcard]
  · intro c _ _
    positivity
theorem degreeTwo_fourLabel_compatibleTerm_le {n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 2 n) (b : Bool) :
    |∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
      rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] *
      (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2])^2 *
      rawCoefficient a ![q.1.val (if b then 1 else 2),q.1.val 0]
        ![q.2.val (if b then 1 else 2),q.2.val 0]|/(n:ℝ)^4 ≤
    (∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)/n := by
  classical
  let f (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] *
      (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2])^2 *
      rawCoefficient a ![q.1.val (if b then 1 else 2),q.1.val 0]
        ![q.2.val (if b then 1 else 2),q.2.val 0]
  have hraw (S T : OrderedTuple 2 n) : rawCoefficient a S.val T.val = a S T := by
    unfold rawCoefficient
    rw [dite_eq_left S.property,dite_eq_left T.property]
    rfl
  have hp (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      f q = ∏ r : Fin 4, a (degreeTwoTerminalCompatibleConfig b q r).1
        (degreeTwoTerminalCompatibleConfig b q r).2 := by
    have he (r : Fin 4) :
        a (degreeTwoTerminalCompatibleConfig b q r).1
          (degreeTwoTerminalCompatibleConfig b q r).2 =
        (![rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2],
          rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2],
          rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2],
          rawCoefficient a ![q.1.val (if b then 1 else 2),q.1.val 0]
            ![q.2.val (if b then 1 else 2),q.2.val 0]] : Fin 4 → ℝ) r := by
      rw [← hraw]
      cases b <;> fin_cases r <;> congr 1 <;> funext j <;> fin_cases j <;> rfl
    simp_rw [he]
    simp only [Fin.prod_univ_four,Matrix.cons_val_zero ]
    dsimp [f]
    ring
  have hsum : |∑ q, f q| ≤
      ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        ∏ r : Fin 4, |a (degreeTwoTerminalCompatibleConfig b q r).1
          (degreeTwoTerminalCompatibleConfig b q r).2| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro q _
    rw [hp,Finset.abs_prod]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt hnR
  change |∑ q, f q|/(n:ℝ)^4 ≤ _
  calc
    _ ≤ (∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        ∏ r : Fin 4, |a (degreeTwoTerminalCompatibleConfig b q r).1
          (degreeTwoTerminalCompatibleConfig b q r).2|)/(n:ℝ)^4 :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = (((n:ℝ)^3)⁻¹ * ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        ∏ r : Fin 4, |a (degreeTwoTerminalCompatibleConfig b q r).1
          (degreeTwoTerminalCompatibleConfig b q r).2|)/n := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (degreeTwoTerminalCompatibleConfig_sum_le a b) (le_of_lt hnR)


theorem degreeTwo_fourLabel_pattern_slack_le {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (η : ℝ) (hη : 0 < η) :
    ((Nat.factorial (n-4):ℝ)/Nat.factorial n) *
    |∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
      (rawCoefficient a ![u 1,u 3] ![v 1,v 3] *
        (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^2) *
          rawCoefficient a ![u 0,u 1] ![v 0,v 1]| ≤
    ((4+2/η)/n)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) +
    (2*η)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) := by
  classical
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hnz : (n:ℝ) ≠ 0 := ne_of_gt hnR
  have hηz : η ≠ 0 := ne_of_gt hη
  let G := ∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let J := ∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let B (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] *
      (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2])^2
  let R (q : OrderedTuple 3 n × OrderedTuple 3 n) (i j : Fin 3) :=
    rawCoefficient a ![q.1.val i,q.1.val 0] ![q.2.val j,q.2.val 0]
  let M (i j : Fin 3) := ∑ q, B q * R q i j
  let P := ∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
    (rawCoefficient a ![u 1,u 3] ![v 1,v 3] *
      (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^2) *
        rawCoefficient a ![u 0,u 1] ![v 0,v 1]
  have he : P = M 1 1 + M 1 2 + M 2 1 + M 2 2 := by
    calc
      P = ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
          B q*(R q 1 1+R q 1 2+R q 2 1+R q 2 2) := by
        rw [Fintype.sum_prod_type]
        exact degreeTwo_fourLabel_pattern_expansion a ha.source ha.target
      _ = _ := by simp only [mul_add,sum_add_distrib,M]
  have h11 : |M 1 1|/(n:ℝ)^4 ≤ G/n :=
    degreeTwo_fourLabel_compatibleTerm_le hn0 a true
  have h22 : |M 2 2|/(n:ℝ)^4 ≤ G/n :=
    degreeTwo_fourLabel_compatibleTerm_le hn0 a false
  have h12 : |M 1 2|/(n:ℝ)^4 ≤ G/(2*η*n)+(η/2)*J :=
    degreeTwo_fourLabel_otherCrossTerm_le hn0 a ha.coordinateSymmetric η hη
  have h21 : |M 2 1|/(n:ℝ)^4 ≤ G/(2*η*n)+(η/2)*J :=
    degreeTwo_fourLabel_crossTerm_le hn0 a ha.coordinateSymmetric η hη
  have habs : |P| ≤ |M 1 1|+|M 1 2|+|M 2 1|+|M 2 2| := by
    rw [he]
    linarith [abs_add_le (M 1 1) (M 1 2),
      abs_add_le (M 1 1+M 1 2) (M 2 1),
      abs_add_le (M 1 1+M 1 2+M 2 1) (M 2 2)]
  have hbound : |P|/(n:ℝ)^4 ≤ 2*(G/n)+2*(G/(2*η*n)+(η/2)*J) := by
    have h := div_le_div_of_nonneg_right habs (show (0:ℝ) ≤ (n:ℝ)^4 by positivity)
    rw [add_div,add_div,add_div] at h
    linarith
  have hratio : ((Nat.factorial (n-4):ℝ)/Nat.factorial n)*(n:ℝ)^4 ≤ 2 :=
    factorialRatio_mul_pow_le_two hn0 (by omega)
  change ((Nat.factorial (n-4):ℝ)/Nat.factorial n)*|P| ≤ ((4+2/η)/n)*G+(2*η)*J
  calc
    _ = (((Nat.factorial (n-4):ℝ)/Nat.factorial n)*(n:ℝ)^4) *
        (|P|/(n:ℝ)^4) := by field_simp
    _ ≤ 2*(2*(G/n)+2*(G/(2*η*n)+(η/2)*J)) :=
      mul_le_mul hratio hbound (by positivity) (by norm_num)
    _ = _ := by field_simp; ring

theorem degreeTwo_disjointPair_normalization {n : ℕ}
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a) (ht : IsTargetNormalized a)
    (S T : OrderedTuple 2 n) :
    (∑ i ∈ (univ.image S.val)ᶜ, ∑ j ∈ (univ.image S.val)ᶜ,
      ∑ u ∈ (univ.image T.val)ᶜ, ∑ v ∈ (univ.image T.val)ᶜ,
        rawCoefficient a ![i,j] ![u,v]) =
      rawCoefficient a ![S.val 0,S.val 1] ![T.val 0,T.val 1] +
      rawCoefficient a ![S.val 0,S.val 1] ![T.val 1,T.val 0] +
      rawCoefficient a ![S.val 1,S.val 0] ![T.val 0,T.val 1] +
      rawCoefficient a ![S.val 1,S.val 0] ![T.val 1,T.val 0] := by
  classical
  have hblock (A : Finset (Fin n)) (f : Fin n → Fin n → ℝ)
      (hr : ∀ i, ∑ j, f i j = 0) (hc : ∀ j, ∑ i, f i j = 0) :
      (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, f i j) = ∑ i ∈ A, ∑ j ∈ A, f i j := by
    have hrow (i : Fin n) : ∑ j ∈ Aᶜ, f i j = -∑ j ∈ A, f i j := by
      have h := sum_compl_add_sum (s := A) (f i)
      rw [hr] at h
      linarith
    have hcol (j : Fin n) : ∑ i ∈ Aᶜ, f i j = -∑ i ∈ A, f i j := by
      have h := sum_compl_add_sum (s := A) (fun i => f i j)
      rw [hc] at h
      linarith
    simp_rw [hrow,sum_neg_distrib]
    rw [sum_comm]
    simp_rw [hcol,sum_neg_distrib,neg_neg]
    exact sum_comm
  have hu0 (i j : Fin n) :
      Function.update (![j,j] : Fin 2 → Fin n) 0 i = ![i,j] := by
    funext r
    fin_cases r <;> rfl
  have hu1 (i j : Fin n) :
      Function.update (![i,i] : Fin 2 → Fin n) 1 j = ![i,j] := by
    funext r
    fin_cases r <;> rfl
  have hsource (u v : Fin n) :
      (∑ i ∈ (univ.image S.val)ᶜ, ∑ j ∈ (univ.image S.val)ᶜ,
        rawCoefficient a ![i,j] ![u,v]) =
      ∑ i ∈ univ.image S.val, ∑ j ∈ univ.image S.val,
        rawCoefficient a ![i,j] ![u,v] := by
    apply hblock
    · intro i
      have h := sum_rawCoefficient_source_update a hs 1 ![i,i] ![u,v]
      simp_rw [hu1] at h
      exact h
    · intro j
      have h := sum_rawCoefficient_source_update a hs 0 ![j,j] ![u,v]
      simp_rw [hu0] at h
      exact h
  have htarget (i j : Fin n) :
      (∑ u ∈ (univ.image T.val)ᶜ, ∑ v ∈ (univ.image T.val)ᶜ,
        rawCoefficient a ![i,j] ![u,v]) =
      ∑ u ∈ univ.image T.val, ∑ v ∈ univ.image T.val,
        rawCoefficient a ![i,j] ![u,v] := by
    apply hblock
    · intro u
      have h := sum_rawCoefficient_target_update a ht 1 ![i,j] ![u,u]
      simp_rw [hu1] at h
      exact h
    · intro v
      have h := sum_rawCoefficient_target_update a ht 0 ![i,j] ![v,v]
      simp_rw [hu0] at h
      exact h
  simp_rw [sum_comm (s := (univ.image S.val)ᶜ) (t := (univ.image T.val)ᶜ)]
  simp_rw [hsource]
  simp_rw [sum_comm (s := (univ.image T.val)ᶜ) (t := univ.image S.val)]
  simp_rw [htarget]
  have hsmall (U : OrderedTuple 2 n) (f : Fin n → ℝ) :
      (∑ i ∈ univ.image U.val, f i) = f (U.val 0)+f (U.val 1) := by
    rw [sum_image U.property.injOn,Fin.sum_univ_two]
  simp_rw [hsmall]
  have hbad (z : Fin n) : ¬Function.Injective (![z,z] : Fin 2 → Fin n) := by
    intro h
    have he : (0 : Fin 2) = 1 := h (by rfl)
    norm_num at he
  have hzS (i : Fin n) (U : Fin 2 → Fin n) : rawCoefficient a ![i,i] U = 0 := by
    simp [rawCoefficient,hbad]
  have hzT (i : Fin n) (U : Fin 2 → Fin n) : rawCoefficient a U ![i,i] = 0 := by
    simp [rawCoefficient,hbad]
  simp only [hzS,hzT,zero_add,add_zero,add_assoc]

theorem sum_embeddings_two_missing_of_diagonal_zero {d n : ℕ}
    (f : OrderedTuple d n → Fin n → Fin n → ℝ)
    (hz : ∀ S i, f S i i = 0) :
    (∑ u : Fin (d+2) ↪ Fin n,
      f ⟨fun j => u j.succ.succ,
        u.injective.comp ((Fin.succ_injective (d+1)).comp (Fin.succ_injective d))⟩
        (u 0) (u 1)) =
      ∑ S : OrderedTuple d n, ∑ j ∈ (univ.image S.val)ᶜ,
        ∑ i ∈ (univ.image S.val)ᶜ, f S i j := by
  classical
  let tail (U : OrderedTuple (d+1) n) : OrderedTuple d n :=
    ⟨fun j => U.val j.succ,U.property.comp (Fin.succ_injective d)⟩
  let g (U : OrderedTuple (d+1) n) :=
    ∑ i ∈ (univ.image U.val)ᶜ, f (tail U) i (U.val 0)
  have hfirst :
      (∑ u : Fin (d+2) ↪ Fin n,
        f ⟨fun j => u j.succ.succ,
          u.injective.comp ((Fin.succ_injective (d+1)).comp (Fin.succ_injective d))⟩
          (u 0) (u 1)) = ∑ U : OrderedTuple (d+1) n, g U :=
    sum_embeddings_split_missing ⟨Fin.succ,Fin.succ_injective (d+1)⟩ 0
      (fun j => Fin.succ_ne_zero j) (fun U i => f (tail U) i (U.val 0))
  rw [hfirst]
  have himage (U : OrderedTuple (d+1) n) :
      univ.image U.val = insert (U.val 0) (univ.image (tail U).val) := by
    ext x
    simp only [mem_image,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨j,hj⟩
      revert hj
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hj; exact Or.inl hj.symm
      · intro hj; exact Or.inr ⟨j,hj⟩
    · rintro (h | ⟨j,hj⟩)
      · exact ⟨0,h.symm⟩
      · exact ⟨j.succ,hj⟩
  have he :
      (∑ U : OrderedTuple (d+1) n, g U) =
      ∑ v : Fin (d+1) ↪ Fin n,
        ∑ i ∈ (insert (v 0) (univ.image (fun j : Fin d => v j.succ)))ᶜ,
          f ⟨fun j => v j.succ,v.injective.comp (Fin.succ_injective d)⟩ i (v 0) := by
    let E : OrderedTuple (d+1) n ≃ (Fin (d+1) ↪ Fin n) :=
      Equiv.subtypeInjectiveEquivEmbedding _ _
    apply Fintype.sum_equiv E
    intro U
    dsimp [g]
    rw [himage]
    rfl
  have hsecond :
      (∑ v : Fin (d+1) ↪ Fin n,
        ∑ i ∈ (insert (v 0) (univ.image (fun j : Fin d => v j.succ)))ᶜ,
          f ⟨fun j => v j.succ,v.injective.comp (Fin.succ_injective d)⟩ i (v 0)) =
      ∑ S : OrderedTuple d n, ∑ j ∈ (univ.image S.val)ᶜ,
        ∑ i ∈ (insert j (univ.image S.val))ᶜ, f S i j :=
    sum_embeddings_split_missing ⟨Fin.succ,Fin.succ_injective d⟩ 0
      (fun j => Fin.succ_ne_zero j)
      (fun S j => ∑ i ∈ (insert j (univ.image S.val))ᶜ, f S i j)
  rw [he,hsecond]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro j _
  apply sum_subset
  · intro i hi
    simp only [mem_compl,mem_insert,not_or] at hi
    exact mem_compl.mpr hi.2
  · intro i hi hnot
    have heq : i = j := by
      by_contra hij
      apply hnot
      simp only [mem_compl,mem_insert,not_or]
      exact ⟨hij,mem_compl.mp hi⟩
    subst i
    exact hz S j
theorem degreeTwo_disjointPair_pattern_expansion {n : ℕ}
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a) (ht : IsTargetNormalized a) :
    (∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
      (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^3 *
        rawCoefficient a ![u 0,u 1] ![v 0,v 1]) =
    ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
      (rawCoefficient a S.val T.val)^3 *
      (rawCoefficient a ![S.val 0,S.val 1] ![T.val 0,T.val 1] +
       rawCoefficient a ![S.val 0,S.val 1] ![T.val 1,T.val 0] +
       rawCoefficient a ![S.val 1,S.val 0] ![T.val 0,T.val 1] +
       rawCoefficient a ![S.val 1,S.val 0] ![T.val 1,T.val 0]) := by
  classical
  let U (u : Fin 4 ↪ Fin n) : OrderedTuple 2 n :=
    ⟨fun j => u j.succ.succ,
      u.injective.comp ((Fin.succ_injective 3).comp (Fin.succ_injective 2))⟩
  let F (S T : OrderedTuple 2 n) (i j p q : Fin n) :=
    (rawCoefficient a S.val T.val)^3 * rawCoefficient a ![i,j] ![p,q]
  have hZt (S T : OrderedTuple 2 n) (i j p : Fin n) : F S T i j p p = 0 := by
    simp [F,rawCoefficient]
  have hZs (S T : OrderedTuple 2 n) (i p q : Fin n) : F S T i i p q = 0 := by
    simp [F,rawCoefficient]
  have hv (u : Fin 4 ↪ Fin n) :
      (∑ v : Fin 4 ↪ Fin n, F (U u) (U v) (u 0) (u 1) (v 0) (v 1)) =
      ∑ T : OrderedTuple 2 n, ∑ q ∈ (univ.image T.val)ᶜ, ∑ p ∈ (univ.image T.val)ᶜ,
        F (U u) T (u 0) (u 1) p q :=
    sum_embeddings_two_missing_of_diagonal_zero
      (fun T p q => F (U u) T (u 0) (u 1) p q) (fun T p => hZt _ _ _ _ _)
  have hU (u : Fin 4 ↪ Fin n) : (U u).val = ![u 2,u 3] := by
    funext j
    fin_cases j <;> rfl
  have hstart :
      (∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
        (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^3 *
          rawCoefficient a ![u 0,u 1] ![v 0,v 1]) =
      ∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
        F (U u) (U v) (u 0) (u 1) (v 0) (v 1) := by
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    dsimp only [F]
    rw [hU,hU]
  rw [hstart]
  simp_rw [hv]
  have hu :
      (∑ u : Fin 4 ↪ Fin n,
        ∑ T : OrderedTuple 2 n, ∑ q ∈ (univ.image T.val)ᶜ, ∑ p ∈ (univ.image T.val)ᶜ,
          F (U u) T (u 0) (u 1) p q) =
      ∑ S : OrderedTuple 2 n, ∑ j ∈ (univ.image S.val)ᶜ, ∑ i ∈ (univ.image S.val)ᶜ,
        ∑ T : OrderedTuple 2 n, ∑ q ∈ (univ.image T.val)ᶜ, ∑ p ∈ (univ.image T.val)ᶜ,
          F S T i j p q := by
    exact sum_embeddings_two_missing_of_diagonal_zero
      (fun S i j => ∑ T : OrderedTuple 2 n,
        ∑ q ∈ (univ.image T.val)ᶜ, ∑ p ∈ (univ.image T.val)ᶜ, F S T i j p q)
      (by intro S i; simp only [hZs,sum_const_zero])
  rw [hu]
  apply sum_congr rfl
  intro S _
  simp_rw [sum_comm (s := (univ.image S.val)ᶜ) (t := (univ : Finset (OrderedTuple 2 n)))]
  apply sum_congr rfl
  intro T _
  have hflip (i j : Fin n) :
      (∑ q ∈ (univ.image T.val)ᶜ, ∑ p ∈ (univ.image T.val)ᶜ,
        rawCoefficient a ![i,j] ![p,q]) =
      ∑ p ∈ (univ.image T.val)ᶜ, ∑ q ∈ (univ.image T.val)ᶜ,
        rawCoefficient a ![i,j] ![p,q] := sum_comm
  dsimp only [F]
  simp_rw [← mul_sum]
  congr 1
  calc
    _ = ∑ i ∈ (univ.image S.val)ᶜ, ∑ j ∈ (univ.image S.val)ᶜ,
        ∑ q ∈ (univ.image T.val)ᶜ, ∑ p ∈ (univ.image T.val)ᶜ,
          rawCoefficient a ![i,j] ![p,q] := sum_comm
    _ = ∑ i ∈ (univ.image S.val)ᶜ, ∑ j ∈ (univ.image S.val)ᶜ,
        ∑ p ∈ (univ.image T.val)ᶜ, ∑ q ∈ (univ.image T.val)ᶜ,
          rawCoefficient a ![i,j] ![p,q] := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      exact hflip i j
    _ = _ := degreeTwo_disjointPair_normalization a hs ht S T



theorem degreeTwo_disjointPair_pattern_fourthMass_le {n : ℕ}
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a) (ht : IsTargetNormalized a) :
    |∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
      (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^3 *
        rawCoefficient a ![u 0,u 1] ![v 0,v 1]| ≤
      4 * ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, (a S T)^4 := by
  classical
  let e : OrderedTuple 2 n ≃ OrderedTuple 2 n :=
    { toFun := fun S => ⟨fun j => S.val j.rev,S.property.comp Fin.rev_injective⟩
      invFun := fun S => ⟨fun j => S.val j.rev,S.property.comp Fin.rev_injective⟩
      left_inv := by intro S; apply Subtype.ext; funext j; simp
      right_inv := by intro S; apply Subtype.ext; funext j; simp }
  let A (q : OrderedTuple 2 n × OrderedTuple 2 n) := a q.1 q.2
  have hbound (E : (OrderedTuple 2 n × OrderedTuple 2 n) ≃
      (OrderedTuple 2 n × OrderedTuple 2 n)) :
      |∑ q, (A q)^3 * A (E q)| ≤ ∑ q, (A q)^4 := by
    have hy (x y : ℝ) : |x|^3 * |y| ≤ (3*x^4+y^4)/4 := by
      have hp := mul_nonneg (sq_nonneg (|x|-|y|))
        (add_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sq_nonneg |x|))
          (sq_nonneg (|x|+|y|)))
      have hx : |x|^4 = x^4 := by
        calc
          _ = (|x|^2)^2 := by ring
          _ = _ := by rw [sq_abs]; ring
      have hy : |y|^4 = y^4 := by
        calc
          _ = (|y|^2)^2 := by ring
          _ = _ := by rw [sq_abs]; ring
      nlinarith
    calc
      _ ≤ ∑ q, |(A q)^3 * A (E q)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ q, (3*(A q)^4+(A (E q))^4)/4 := by
        apply sum_le_sum
        intro q _
        rw [abs_mul,abs_pow]
        exact hy _ _
      _ = ∑ q, (A q)^4 := by
        rw [← sum_div,sum_add_distrib,← mul_sum,E.sum_comp (fun q => (A q)^4)]
        ring
  have hv (S : OrderedTuple 2 n) : ![S.val 0,S.val 1] = S.val := by
    funext j; fin_cases j <;> rfl
  have hr (S : OrderedTuple 2 n) : ![S.val 1,S.val 0] = (e S).val := by
    funext j; fin_cases j <;> rfl
  have hraw (S T : OrderedTuple 2 n) : rawCoefficient a S.val T.val = a S T := by
    unfold rawCoefficient
    rw [dite_eq_left S.property,dite_eq_left T.property]
    rfl
  rw [degreeTwo_disjointPair_pattern_expansion a hs ht]
  simp_rw [hv,hr,hraw]
  let E0 := (Equiv.refl (OrderedTuple 2 n)).prodCongr (Equiv.refl (OrderedTuple 2 n))
  let E1 := (Equiv.refl (OrderedTuple 2 n)).prodCongr e
  let E2 := e.prodCongr (Equiv.refl (OrderedTuple 2 n))
  let E3 := e.prodCongr e
  have heq :
      (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
        (a S T)^3 * (a S T+a S (e T)+a (e S) T+a (e S) (e T))) =
      (∑ q, (A q)^3 * A (E0 q)) + (∑ q, (A q)^3 * A (E1 q)) +
      (∑ q, (A q)^3 * A (E2 q)) + (∑ q, (A q)^3 * A (E3 q)) := by
    simp [A,E0,E1,E2,E3,Fintype.sum_prod_type,mul_add,sum_add_distrib]
  rw [heq]
  have h0 := hbound E0
  have h1 := hbound E1
  have h2 := hbound E2
  have h3 := hbound E3
  have h01 := abs_add_le (∑ q, (A q)^3 * A (E0 q)) (∑ q, (A q)^3 * A (E1 q))
  have h012 := abs_add_le ((∑ q, (A q)^3 * A (E0 q)) +
    (∑ q, (A q)^3 * A (E1 q))) (∑ q, (A q)^3 * A (E2 q))
  have h0123 := abs_add_le ((∑ q, (A q)^3 * A (E0 q)) +
    (∑ q, (A q)^3 * A (E1 q)) + (∑ q, (A q)^3 * A (E2 q)))
    (∑ q, (A q)^3 * A (E3 q))
  have hm : (∑ q, (A q)^4) =
      ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, (a S T)^4 := by
    simp [A,Fintype.sum_prod_type]
  rw [← hm]
  linarith

theorem degreeTwo_disjointPair_pattern_contribution_le {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a) (ht : IsTargetNormalized a) :
    ((Nat.factorial (n-4):ℝ)/Nat.factorial n) *
      |∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
        (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^3 *
          rawCoefficient a ![u 0,u 1] ![v 0,v 1]| ≤
    (8/(n:ℝ)^2) * ∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hratio := factorialRatio_mul_pow_le_two (m := 4) hn0 (by omega)
  have hweight : (Nat.factorial (n-4):ℝ)/Nat.factorial n ≤ 2*((n:ℝ)^4)⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hratio
      (le_of_lt (inv_pos.mpr (pow_pos hnR 4)))
    simp only [mul_assoc,mul_inv_cancel₀ (ne_of_gt (pow_pos hnR 4)),mul_one] at h
    exact h
  have hdiag := diagonalSum_le_pairConfigNoSingleton_sum a
  have habs (z : ℝ) : |z|^4 = z^4 := by
    calc
      _ = (|z|^2)^2 := by ring
      _ = _ := by rw [sq_abs]; ring
  simp only [habs,Fintype.sum_prod_type] at hdiag
  calc
    _ ≤ ((Nat.factorial (n-4):ℝ)/Nat.factorial n) *
        (4 * ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, (a S T)^4) :=
      mul_le_mul_of_nonneg_left (degreeTwo_disjointPair_pattern_fourthMass_le a hs ht)
        (by positivity)
    _ ≤ (2*((n:ℝ)^4)⁻¹) *
        (4 * ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, (a S T)^4) :=
      mul_le_mul_of_nonneg_right hweight (by positivity)
    _ = (8/(n:ℝ)^2) * (((n:ℝ)^2)⁻¹ *
        ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, (a S T)^4) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiag (by positivity)



theorem sum_embeddings_two_missing_sub_diagonal {d n : ℕ}
    (f : OrderedTuple d n → Fin n → Fin n → ℝ) :
    (∑ u : Fin (d+2) ↪ Fin n,
      f ⟨fun j => u j.succ.succ,
        u.injective.comp ((Fin.succ_injective (d+1)).comp (Fin.succ_injective d))⟩
        (u 0) (u 1)) =
      ∑ S : OrderedTuple d n,
        ((∑ j ∈ (univ.image S.val)ᶜ, ∑ i ∈ (univ.image S.val)ᶜ, f S i j) -
          ∑ j ∈ (univ.image S.val)ᶜ, f S j j) := by
  classical
  let g (S : OrderedTuple d n) (i j : Fin n) :=
    f S i j - if i = j then f S j j else 0
  have hg : ∀ S i, g S i i = 0 := by intro S i; simp [g]
  have h := sum_embeddings_two_missing_of_diagonal_zero g hg
  have hz (u : Fin (d+2) ↪ Fin n) : u 0 ≠ u 1 := by
    intro he
    have h01 := u.injective he
    have hval := congrArg Fin.val h01
    norm_num at hval
  have hsum (S : OrderedTuple d n) :
      (∑ j ∈ (univ.image S.val)ᶜ, ∑ i ∈ (univ.image S.val)ᶜ, g S i j) =
      (∑ j ∈ (univ.image S.val)ᶜ, ∑ i ∈ (univ.image S.val)ᶜ, f S i j) -
        ∑ j ∈ (univ.image S.val)ᶜ, f S j j := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    simp [g,sum_sub_distrib,hj]
  simp_rw [hsum] at h
  simp only [g,hz,ite_false,sub_zero] at h
  exact h

theorem degreeTwo_star_source_normalization {n : ℕ}
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a)
    (U V W : Fin 2 → Fin n) :
    (∑ u : Fin 4 ↪ Fin n,
      rawCoefficient a ![u 0,u 3] U * rawCoefficient a ![u 1,u 3] V *
        (rawCoefficient a ![u 2,u 3] W)^2) =
    (∑ S : OrderedTuple 2 n,
      rawCoefficient a S.val U * rawCoefficient a S.val V *
        (rawCoefficient a S.val W)^2) -
    ∑ S : OrderedTuple 3 n,
      rawCoefficient a ![S.val 0,S.val 2] U *
        rawCoefficient a ![S.val 0,S.val 2] V *
          (rawCoefficient a ![S.val 1,S.val 2] W)^2 := by
  classical
  let f (S : OrderedTuple 2 n) (i j : Fin n) :=
    rawCoefficient a ![i,S.val 1] U * rawCoefficient a ![j,S.val 1] V *
      (rawCoefficient a S.val W)^2
  have hvec (S : OrderedTuple 2 n) : ![S.val 0,S.val 1] = S.val := by
    funext j; fin_cases j <;> rfl
  have hstart :
      (∑ u : Fin 4 ↪ Fin n,
        rawCoefficient a ![u 0,u 3] U * rawCoefficient a ![u 1,u 3] V *
          (rawCoefficient a ![u 2,u 3] W)^2) =
      ∑ S : OrderedTuple 2 n,
        ((∑ j ∈ (univ.image S.val)ᶜ, ∑ i ∈ (univ.image S.val)ᶜ, f S i j) -
          ∑ j ∈ (univ.image S.val)ᶜ, f S j j) := by
    rw [← sum_embeddings_two_missing_sub_diagonal f]
    apply sum_congr rfl
    intro u _
    dsimp only [f]
    congr 3
    funext j
    fin_cases j <;> rfl
  have hrow (S : OrderedTuple 2 n) (T : Fin 2 → Fin n) :
      (∑ i ∈ (univ.image S.val)ᶜ, rawCoefficient a ![i,S.val 1] T) =
      -rawCoefficient a S.val T := by
    have hu (i : Fin n) :
        Function.update (![S.val 1,S.val 1] : Fin 2 → Fin n) 0 i = ![i,S.val 1] := by
      funext j; fin_cases j <;> rfl
    have hz := sum_rawCoefficient_source_update a hs 0 ![S.val 1,S.val 1] T
    simp_rw [hu] at hz
    have h := sum_compl_add_sum (s := univ.image S.val)
      (fun i => rawCoefficient a ![i,S.val 1] T)
    rw [sum_image S.property.injOn,Fin.sum_univ_two,hz,hvec] at h
    have hzero : rawCoefficient a ![S.val 1,S.val 1] T = 0 := by
      simp [rawCoefficient]
    rw [hzero,add_zero] at h
    linarith
  have hmain (S : OrderedTuple 2 n) :
      (∑ j ∈ (univ.image S.val)ᶜ, ∑ i ∈ (univ.image S.val)ᶜ, f S i j) =
      rawCoefficient a S.val U * rawCoefficient a S.val V *
        (rawCoefficient a S.val W)^2 := by
    dsimp only [f]
    simp_rw [← sum_mul]
    rw [← mul_sum,hrow,hrow]
    ring
  rw [hstart,sum_sub_distrib]
  simp_rw [hmain]
  congr 1
  have hsplit := sum_embeddings_split_missing
    (⟨Fin.succ,Fin.succ_injective 2⟩ : Fin 2 ↪ Fin 3) 0
    (fun j => Fin.succ_ne_zero j) (fun S i => f S i i)
  rw [← hsplit]
  let E : (Fin 3 ↪ Fin n) ≃ OrderedTuple 3 n :=
    (Equiv.subtypeInjectiveEquivEmbedding _ _).symm
  apply Fintype.sum_equiv E
  intro u
  dsimp only [f]
  congr 3
  funext j
  fin_cases j <;> rfl

theorem degreeTwo_star_pattern_expansion {n : ℕ}
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a) (ht : IsTargetNormalized a) :
    (∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
      rawCoefficient a ![u 0,u 3] ![v 0,v 3] *
        rawCoefficient a ![u 1,u 3] ![v 1,v 3] *
          (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^2) =
    (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
      (rawCoefficient a S.val T.val)^4) -
    (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 3 n,
      (rawCoefficient a S.val ![T.val 0,T.val 2])^2 *
        (rawCoefficient a S.val ![T.val 1,T.val 2])^2) -
    (∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 2 n,
      (rawCoefficient a ![S.val 0,S.val 2] T.val)^2 *
        (rawCoefficient a ![S.val 1,S.val 2] T.val)^2) +
    ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n,
      (rawCoefficient a ![S.val 0,S.val 2] ![T.val 0,T.val 2])^2 *
        (rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2])^2 := by
  classical
  have htarg (U V W : Fin 2 → Fin n) :
      (∑ v : Fin 4 ↪ Fin n,
        rawCoefficient a U ![v 0,v 3] * rawCoefficient a V ![v 1,v 3] *
          (rawCoefficient a W ![v 2,v 3])^2) =
      (∑ T : OrderedTuple 2 n,
        rawCoefficient a U T.val * rawCoefficient a V T.val *
          (rawCoefficient a W T.val)^2) -
      ∑ T : OrderedTuple 3 n,
        rawCoefficient a U ![T.val 0,T.val 2] *
          rawCoefficient a V ![T.val 0,T.val 2] *
            (rawCoefficient a W ![T.val 1,T.val 2])^2 := by
    have haT : IsSourceNormalized (fun S T => a T S) := fun r S T => ht r T S
    have h := degreeTwo_star_source_normalization (fun S T => a T S) haT U V W
    have hraw (S T : Fin 2 → Fin n) :
        rawCoefficient (fun S T => a T S) S T = rawCoefficient a T S := by
      by_cases hS : Function.Injective S <;> by_cases hT : Function.Injective T <;>
        simp [rawCoefficient,hS,hT]
    simp_rw [hraw] at h
    exact h
  rw [sum_comm]
  simp_rw [degreeTwo_star_source_normalization a hs]
  rw [sum_sub_distrib]
  simp_rw [sum_comm (s := (univ : Finset (Fin 4 ↪ Fin n)))
    (t := (univ : Finset (OrderedTuple 2 n))),
    sum_comm (s := (univ : Finset (Fin 4 ↪ Fin n)))
      (t := (univ : Finset (OrderedTuple 3 n)))]
  simp_rw [htarg,sum_sub_distrib]
  simp only [← pow_two,← pow_mul]
  norm_num
  ring



theorem degreeTwo_star_collision_mass_le {n : ℕ} (a : CoefficientArray 2 n)
    (T : OrderedTuple 2 n) :
    (∑ S : OrderedTuple 3 n,
      (rawCoefficient a ![S.val 0,S.val 2] T.val)^2 *
        (rawCoefficient a ![S.val 1,S.val 2] T.val)^2) ≤
      (n:ℝ) * ∑ S : OrderedTuple 2 n, (a S T)^4 := by
  classical
  let tail (S : OrderedTuple 3 n) : OrderedTuple 2 n :=
    ⟨fun j => S.val j.succ,S.property.comp (Fin.succ_injective 2)⟩
  have htail (S : OrderedTuple 3 n) :
      rawCoefficient a ![S.val 1,S.val 2] T.val = a (tail S) T := by
    have hv : ![S.val 1,S.val 2] = (tail S).val := by
      funext j; fin_cases j <;> rfl
    rw [hv]
    unfold rawCoefficient
    rw [dite_eq_left (tail S).property,dite_eq_left T.property]
    rfl
  have hcount :
      (∑ S : OrderedTuple 3 n, (a (tail S) T)^4) =
      ((n-2 : ℕ):ℝ) * ∑ S : OrderedTuple 2 n, (a S T)^4 := by
    let E : OrderedTuple 3 n ≃ (Fin 3 ↪ Fin n) :=
      Equiv.subtypeInjectiveEquivEmbedding _ _
    have he : (∑ S : OrderedTuple 3 n, (a (tail S) T)^4) =
        ∑ u : Fin 3 ↪ Fin n,
          (a ⟨fun j => u j.succ,u.injective.comp (Fin.succ_injective 2)⟩ T)^4 :=
      Fintype.sum_equiv E _ _ (fun S => rfl)
    have hsplit :
        (∑ u : Fin 3 ↪ Fin n,
          (a ⟨fun j => u j.succ,u.injective.comp (Fin.succ_injective 2)⟩ T)^4) =
        ∑ S : OrderedTuple 2 n, ∑ i ∈ (univ.image S.val)ᶜ, (a S T)^4 :=
      sum_embeddings_split_missing
        (⟨Fin.succ,Fin.succ_injective 2⟩ : Fin 2 ↪ Fin 3) 0
        (fun j => Fin.succ_ne_zero j) (fun S _ => (a S T)^4)
    rw [he,hsplit]
    have hc (S : OrderedTuple 2 n) : #(univ.image S.val)ᶜ = n-2 := by
      rw [card_compl,card_image_of_injective _ S.property]
      simp
    simp_rw [sum_const,nsmul_eq_mul,hc]
    exact (mul_sum _ _ _).symm
  let e : OrderedTuple 3 n ≃ OrderedTuple 3 n :=
    { toFun := fun S => ⟨fun j => S.val ((Equiv.swap (0:Fin 3) 1) j),
        S.property.comp (Equiv.swap 0 1).injective⟩
      invFun := fun S => ⟨fun j => S.val ((Equiv.swap (0:Fin 3) 1) j),
        S.property.comp (Equiv.swap 0 1).injective⟩
      left_inv := by intro S; apply Subtype.ext; funext j; simp
      right_inv := by intro S; apply Subtype.ext; funext j; simp }
  have heval (S : OrderedTuple 3 n) :
      rawCoefficient a ![S.val 0,S.val 2] T.val = a (tail (e S)) T := by
    rw [← htail]
    congr 1
  have hy (x y : ℝ) : x^2*y^2 ≤ (x^4+y^4)/2 := by
    nlinarith [sq_nonneg (x^2-y^2)]
  calc
    _ ≤ ∑ S : OrderedTuple 3 n,
        ((rawCoefficient a ![S.val 0,S.val 2] T.val)^4 +
          (rawCoefficient a ![S.val 1,S.val 2] T.val)^4)/2 :=
      sum_le_sum (fun S _ => hy _ _)
    _ = ((n-2 : ℕ):ℝ) * ∑ S : OrderedTuple 2 n, (a S T)^4 := by
      simp_rw [heval,htail]
      rw [← sum_div,sum_add_distrib,e.sum_comp (fun S => (a (tail S) T)^4),hcount]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.sub_le n 2) (by positivity)



theorem degreeTwo_star_compatible_mass_le {n : ℕ} (hn0 : 0 < n)
    (a : CoefficientArray 2 n) (ha : IsCoordinateSymmetric a) :
    (∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n,
      (rawCoefficient a ![S.val 0,S.val 2] ![T.val 0,T.val 2])^2 *
        (rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2])^2) ≤
    (n:ℝ)^3 * ∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  let H := ∑ c ∈ pairConfigNoSingleton 2 n,
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let G := ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n,
    (rawCoefficient a ![S.val 0,S.val 2] ![T.val 0,T.val 2])^2 *
      (rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2])^2
  have hG : 0 ≤ G := by dsimp [G]; positivity

  have hswap (x y z w : Fin n) :
      rawCoefficient a ![x,y] ![z,w] = rawCoefficient a ![y,x] ![w,z] := by
    calc
      _ = rawCoefficient a (fun j => (![x,y] : Fin 2 → Fin n) (Fin.revPerm j))
          (fun j => (![z,w] : Fin 2 → Fin n) (Fin.revPerm j)) :=
        (rawCoefficient_reindex a ha Fin.revPerm _ _).symm
      _ = _ := by congr 1 <;> funext j <;> fin_cases j <;> rfl
  have h := degreeTwo_fourLabel_compatibleTerm_le hn0 a false
  simp only [Bool.false_eq_true,ite_false] at h
  have heq :
      (∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] *
        (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2])^2 *
        rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 2,q.2.val 0]) = G := by
    rw [Fintype.sum_prod_type]
    dsimp only [G]
    apply sum_congr rfl
    intro S _
    apply sum_congr rfl
    intro T _
    rw [hswap (S.val 2) (S.val 0) (T.val 2) (T.val 0)]
    ring
  rw [heq,abs_of_nonneg hG] at h
  have hsub :
      (∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) ≤ H := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro c _ _
    positivity
  have hdiv := h.trans (div_le_div_of_nonneg_right hsub (le_of_lt hnR))
  have hh := (div_le_iff₀ (pow_pos hnR 4)).mp hdiv
  change G ≤ (n:ℝ)^3*H
  calc
    G ≤ (H/n)*(n:ℝ)^4 := hh
    _ = _ := by field_simp

theorem degreeTwo_star_pattern_contribution_le {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedArray 2 a) :
    ((Nat.factorial (n-4):ℝ)/Nat.factorial n) *
      |∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
        rawCoefficient a ![u 0,u 3] ![v 0,v 3] *
          rawCoefficient a ![u 1,u 3] ![v 1,v 3] *
            (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^2| ≤
    (8/(n:ℝ)) * ∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  let H := ∑ c ∈ pairConfigNoSingleton 2 n,
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let M := ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, (a S T)^4
  let C := ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 2 n,
    (rawCoefficient a ![S.val 0,S.val 2] T.val)^2 *
      (rawCoefficient a ![S.val 1,S.val 2] T.val)^2
  let D := ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 3 n,
    (rawCoefficient a S.val ![T.val 0,T.val 2])^2 *
      (rawCoefficient a S.val ![T.val 1,T.val 2])^2
  let G := ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n,
    (rawCoefficient a ![S.val 0,S.val 2] ![T.val 0,T.val 2])^2 *
      (rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2])^2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hraw (S T : OrderedTuple 2 n) : rawCoefficient a S.val T.val = a S T := by
    unfold rawCoefficient
    rw [dite_eq_left S.property,dite_eq_left T.property]
    rfl
  have habs4 (z : ℝ) : |z|^4 = z^4 := by
    calc
      _ = (|z|^2)^2 := by ring
      _ = _ := by rw [sq_abs]; ring
  have hdiag : M ≤ (n:ℝ)^2*H := by
    have h := diagonalSum_le_pairConfigNoSingleton_sum a
    simp only [habs4,Fintype.sum_prod_type] at h
    change ((n:ℝ)^2)⁻¹*M ≤ H at h
    have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (n:ℝ)^2 by positivity)
    rwa [← mul_assoc,mul_inv_cancel₀ (ne_of_gt (pow_pos hnR 2)),one_mul] at hh
  have hCb : C ≤ (n:ℝ)*M := by
    dsimp [C,M]
    rw [sum_comm]
    calc
      _ ≤ ∑ T : OrderedTuple 2 n, (n:ℝ)*∑ S : OrderedTuple 2 n, (a S T)^4 :=
        sum_le_sum (fun T _ => degreeTwo_star_collision_mass_le a T)
      _ = _ := by rw [← mul_sum,sum_comm]
  have hDb : D ≤ (n:ℝ)*M := by
    have htranspose (S T : Fin 2 → Fin n) :
        rawCoefficient (fun S T => a T S) S T = rawCoefficient a T S := by
      by_cases hS : Function.Injective S <;> by_cases hT : Function.Injective T <;>
        simp [rawCoefficient,hS,hT]
    have h (S : OrderedTuple 2 n) := degreeTwo_star_collision_mass_le (fun S T => a T S) S
    simp_rw [htranspose] at h
    dsimp [D,M]
    calc
      _ ≤ ∑ S : OrderedTuple 2 n, (n:ℝ)*∑ T : OrderedTuple 2 n, (a S T)^4 :=
        sum_le_sum (fun S _ => h S)
      _ = _ := (mul_sum _ _ _).symm
  have hGb : G ≤ (n:ℝ)^3*H :=
    degreeTwo_star_compatible_mass_le hn0 a ha.coordinateSymmetric
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hsum : |M-D-C+G| ≤ 4*(n:ℝ)^3*H := by
    have he : |M-D-C+G| ≤ M+D+C+G := by
      have hlower : -(M+D+C+G) ≤ M-D-C+G := by linarith only [hM,hG]
      have hupper : M-D-C+G ≤ M+D+C+G := by linarith only [hC,hD]
      exact abs_le.mpr ⟨hlower,hupper⟩
    have hCm := hCb.trans (mul_le_mul_of_nonneg_left hdiag (le_of_lt hnR))
    have hDm := hDb.trans (mul_le_mul_of_nonneg_left hdiag (le_of_lt hnR))
    have hnp : (n:ℝ)^2*H ≤ (n:ℝ)^3*H := by
      have hp : (n:ℝ)^2 ≤ (n:ℝ)^3 := pow_le_pow_right₀ hN (by norm_num)
      exact mul_le_mul_of_nonneg_right hp hH
    nlinarith only [he,hdiag,hCm,hDm,hnp,hGb]
  rw [degreeTwo_star_pattern_expansion a ha.source ha.target]
  simp_rw [hraw]
  change ((Nat.factorial (n-4):ℝ)/Nat.factorial n) * |M-D-C+G| ≤ (8/n)*H
  have hratio := factorialRatio_mul_pow_le_two (m := 4) hn0 (by omega)
  have hweight : (Nat.factorial (n-4):ℝ)/Nat.factorial n ≤ 2*((n:ℝ)^4)⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hratio
      (le_of_lt (inv_pos.mpr (pow_pos hnR 4)))
    simp only [mul_assoc,mul_inv_cancel₀ (ne_of_gt (pow_pos hnR 4)),mul_one] at h
    exact h
  calc
    _ ≤ (2*((n:ℝ)^4)⁻¹)*(4*(n:ℝ)^3*H) :=
      mul_le_mul hweight hsum (abs_nonneg _) (by positivity)
    _ = _ := by field_simp; ring



theorem degreeTwo_path_source_normalization {n : ℕ}
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a)
    (U V W : Fin 2 → Fin n) :
    (∑ u : Fin 4 ↪ Fin n,
      rawCoefficient a ![u 0,u 2] U * rawCoefficient a ![u 1,u 3] V *
        (rawCoefficient a ![u 2,u 3] W)^2) =
    (∑ S : OrderedTuple 2 n,
      rawCoefficient a ![S.val 1,S.val 0] U * rawCoefficient a S.val V *
        (rawCoefficient a S.val W)^2) -
    ∑ S : OrderedTuple 3 n,
      rawCoefficient a ![S.val 0,S.val 1] U *
        rawCoefficient a ![S.val 0,S.val 2] V *
          (rawCoefficient a ![S.val 1,S.val 2] W)^2 := by
  classical
  let f (S : OrderedTuple 2 n) (i j : Fin n) :=
    rawCoefficient a ![i,S.val 0] U * rawCoefficient a ![j,S.val 1] V *
      (rawCoefficient a S.val W)^2
  have hvec (S : OrderedTuple 2 n) : ![S.val 0,S.val 1] = S.val := by
    funext j; fin_cases j <;> rfl
  have hstart :
      (∑ u : Fin 4 ↪ Fin n,
        rawCoefficient a ![u 0,u 2] U * rawCoefficient a ![u 1,u 3] V *
          (rawCoefficient a ![u 2,u 3] W)^2) =
      ∑ S : OrderedTuple 2 n,
        ((∑ j ∈ (univ.image S.val)ᶜ, ∑ i ∈ (univ.image S.val)ᶜ, f S i j) -
          ∑ j ∈ (univ.image S.val)ᶜ, f S j j) := by
    rw [← sum_embeddings_two_missing_sub_diagonal f]
    apply sum_congr rfl
    intro u _
    dsimp only [f]
    congr 3
    funext j
    fin_cases j <;> rfl
  have hrow (S : OrderedTuple 2 n) (T : Fin 2 → Fin n) :
      (∑ i ∈ (univ.image S.val)ᶜ, rawCoefficient a ![i,S.val 1] T) =
      -rawCoefficient a S.val T := by
    have hu (i : Fin n) :
        Function.update (![S.val 1,S.val 1] : Fin 2 → Fin n) 0 i = ![i,S.val 1] := by
      funext j; fin_cases j <;> rfl
    have hz := sum_rawCoefficient_source_update a hs 0 ![S.val 1,S.val 1] T
    simp_rw [hu] at hz
    have h := sum_compl_add_sum (s := univ.image S.val)
      (fun i => rawCoefficient a ![i,S.val 1] T)
    rw [sum_image S.property.injOn,Fin.sum_univ_two,hz,hvec] at h
    have hzero : rawCoefficient a ![S.val 1,S.val 1] T = 0 := by
      simp [rawCoefficient]
    rw [hzero,add_zero] at h
    linarith
  have hrow0 (S : OrderedTuple 2 n) :
      (∑ i ∈ (univ.image S.val)ᶜ, rawCoefficient a ![i,S.val 0] U) =
      -rawCoefficient a ![S.val 1,S.val 0] U := by
    have hu (i : Fin n) :
        Function.update (![S.val 0,S.val 0] : Fin 2 → Fin n) 0 i = ![i,S.val 0] := by
      funext j; fin_cases j <;> rfl
    have hz := sum_rawCoefficient_source_update a hs 0 ![S.val 0,S.val 0] U
    simp_rw [hu] at hz
    have h := sum_compl_add_sum (s := univ.image S.val)
      (fun i => rawCoefficient a ![i,S.val 0] U)
    rw [sum_image S.property.injOn,Fin.sum_univ_two,hz] at h
    have hzero : rawCoefficient a ![S.val 0,S.val 0] U = 0 := by
      simp [rawCoefficient]
    rw [hzero,zero_add] at h
    linarith
  have hmain (S : OrderedTuple 2 n) :
      (∑ j ∈ (univ.image S.val)ᶜ, ∑ i ∈ (univ.image S.val)ᶜ, f S i j) =
      rawCoefficient a ![S.val 1,S.val 0] U * rawCoefficient a S.val V *
        (rawCoefficient a S.val W)^2 := by
    dsimp only [f]
    simp_rw [← sum_mul]
    rw [← mul_sum,hrow0,hrow]
    ring
  rw [hstart,sum_sub_distrib]
  simp_rw [hmain]
  congr 1
  have hsplit := sum_embeddings_split_missing
    (⟨Fin.succ,Fin.succ_injective 2⟩ : Fin 2 ↪ Fin 3) 0
    (fun j => Fin.succ_ne_zero j) (fun S i => f S i i)
  rw [← hsplit]
  let E : (Fin 3 ↪ Fin n) ≃ OrderedTuple 3 n :=
    (Equiv.subtypeInjectiveEquivEmbedding _ _).symm
  apply Fintype.sum_equiv E
  intro u
  dsimp only [f]
  congr 3
  funext j
  fin_cases j <;> rfl

theorem degreeTwo_path_pattern_expansion {n : ℕ}
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a) (ht : IsTargetNormalized a) :
    (∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
      rawCoefficient a ![u 0,u 2] ![v 0,v 2] *
        rawCoefficient a ![u 1,u 3] ![v 1,v 3] *
          (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^2) =
    (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
      rawCoefficient a ![S.val 1,S.val 0] ![T.val 1,T.val 0] *
        rawCoefficient a S.val T.val * (rawCoefficient a S.val T.val)^2) -
    (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 3 n,
      rawCoefficient a ![S.val 1,S.val 0] ![T.val 0,T.val 1] *
        rawCoefficient a S.val ![T.val 0,T.val 2] *
          (rawCoefficient a S.val ![T.val 1,T.val 2])^2) -
    (∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 2 n,
      rawCoefficient a ![S.val 0,S.val 1] ![T.val 1,T.val 0] *
        rawCoefficient a ![S.val 0,S.val 2] T.val *
          (rawCoefficient a ![S.val 1,S.val 2] T.val)^2) +
    ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n,
      rawCoefficient a ![S.val 0,S.val 1] ![T.val 0,T.val 1] *
        rawCoefficient a ![S.val 0,S.val 2] ![T.val 0,T.val 2] *
          (rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2])^2 := by
  classical
  have htarg (U V W : Fin 2 → Fin n) :
      (∑ v : Fin 4 ↪ Fin n,
        rawCoefficient a U ![v 0,v 2] * rawCoefficient a V ![v 1,v 3] *
          (rawCoefficient a W ![v 2,v 3])^2) =
      (∑ T : OrderedTuple 2 n,
        rawCoefficient a U ![T.val 1,T.val 0] * rawCoefficient a V T.val *
          (rawCoefficient a W T.val)^2) -
      ∑ T : OrderedTuple 3 n,
        rawCoefficient a U ![T.val 0,T.val 1] *
          rawCoefficient a V ![T.val 0,T.val 2] *
            (rawCoefficient a W ![T.val 1,T.val 2])^2 := by
    have haT : IsSourceNormalized (fun S T => a T S) := fun r S T => ht r T S
    have h := degreeTwo_path_source_normalization (fun S T => a T S) haT U V W
    have hraw (S T : Fin 2 → Fin n) :
        rawCoefficient (fun S T => a T S) S T = rawCoefficient a T S := by
      by_cases hS : Function.Injective S <;> by_cases hT : Function.Injective T <;>
        simp [rawCoefficient,hS,hT]
    simp_rw [hraw] at h
    exact h
  rw [sum_comm]
  simp_rw [degreeTwo_path_source_normalization a hs]
  rw [sum_sub_distrib]
  simp_rw [sum_comm (s := (univ : Finset (Fin 4 ↪ Fin n)))
    (t := (univ : Finset (OrderedTuple 2 n))),
    sum_comm (s := (univ : Finset (Fin 4 ↪ Fin n)))
      (t := (univ : Finset (OrderedTuple 3 n)))]
  simp_rw [htarg,sum_sub_distrib]
  ring

theorem degreeTwo_path_triangle_mass_le {n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 2 n) (ha : IsCoordinateSymmetric a) :
    |∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n,
      rawCoefficient a ![S.val 0,S.val 1] ![T.val 0,T.val 1] *
        rawCoefficient a ![S.val 0,S.val 2] ![T.val 0,T.val 2] *
          (rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2])^2| ≤
    (n:ℝ)^3 * ∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let X (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 0,q.1.val 1] ![q.2.val 0,q.2.val 1]
  let Y (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2]
  let Z (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2]
  let e : OrderedTuple 3 n ≃ OrderedTuple 3 n :=
    { toFun := fun S => ⟨fun j => S.val ((Equiv.swap (1:Fin 3) 2) j),
        S.property.comp (Equiv.swap 1 2).injective⟩
      invFun := fun S => ⟨fun j => S.val ((Equiv.swap (1:Fin 3) 2) j),
        S.property.comp (Equiv.swap 1 2).injective⟩
      left_inv := by intro S; apply Subtype.ext; funext j; simp
      right_inv := by intro S; apply Subtype.ext; funext j; simp }
  have hswap (x y z w : Fin n) :
      rawCoefficient a ![x,y] ![z,w] = rawCoefficient a ![y,x] ![w,z] := by
    calc
      _ = rawCoefficient a (fun j => (![x,y] : Fin 2 → Fin n) (Fin.revPerm j))
          (fun j => (![z,w] : Fin 2 → Fin n) (Fin.revPerm j)) :=
        (rawCoefficient_reindex a ha Fin.revPerm _ _).symm
      _ = _ := by congr 1 <;> funext j <;> fin_cases j <;> rfl
  have hmass : (∑ q, (X q)^2*(Z q)^2) = ∑ q, (Y q)^2*(Z q)^2 := by
    apply Fintype.sum_equiv (e.prodCongr e)
    intro q
    have hy : Y ((e.prodCongr e) q) = X q := by rfl
    have hz : Z ((e.prodCongr e) q) = Z q := by
      change rawCoefficient a ![q.1.val 2,q.1.val 1] ![q.2.val 2,q.2.val 1] = _
      exact hswap _ _ _ _
    rw [hy,hz]
  have hstar : (∑ q, (Y q)^2*(Z q)^2) ≤
      (n:ℝ)^3 * ∑ c ∈ pairConfigNoSingleton 2 n,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
    rw [Fintype.sum_prod_type]
    exact degreeTwo_star_compatible_mass_le hn a ha
  have hy (x y z : ℝ) : |x*y*z^2| ≤ (x^2*z^2+y^2*z^2)/2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg z)]
    have hxy : |x| * |y| ≤ (x^2+y^2)/2 := by
      nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
    have h := mul_le_mul_of_nonneg_right hxy (sq_nonneg z)
    nlinarith only [h]
  rw [← Fintype.sum_prod_type (fun q => X q*Y q*(Z q)^2)]
  change |∑ q, X q*Y q*(Z q)^2| ≤ _
  calc
    _ ≤ ∑ q, |X q*Y q*(Z q)^2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q, ((X q)^2*(Z q)^2+(Y q)^2*(Z q)^2)/2 :=
      sum_le_sum (fun q _ => hy _ _ _)
    _ = ∑ q, (Y q)^2*(Z q)^2 := by
      rw [← sum_div,sum_add_distrib,hmass]
      ring
    _ ≤ _ := hstar



theorem degreeTwo_pairExtension_fourthMass {n : ℕ} (a : CoefficientArray 2 n)
    (b : Fin 2 ↪ Fin 3) (l : Fin 3) (hb : ∀ j, b j ≠ l) (T : OrderedTuple 2 n) :
    (∑ S : OrderedTuple 3 n, (rawCoefficient a (fun j => S.val (b j)) T.val)^4) =
    ((n-2 : ℕ):ℝ) * ∑ I : OrderedTuple 2 n, (a I T)^4 := by
  classical
  let E : OrderedTuple 3 n ≃ (Fin 3 ↪ Fin n) :=
    Equiv.subtypeInjectiveEquivEmbedding _ _
  have hraw (S : OrderedTuple 3 n) :
      rawCoefficient a (fun j => S.val (b j)) T.val =
      a ⟨fun j => S.val (b j),S.property.comp b.injective⟩ T := by
    have hS : Function.Injective (fun j : Fin 2 => S.val (b j)) :=
      S.property.comp b.injective
    simp [rawCoefficient,hS,T.property]
    rfl
  have he :
      (∑ S : OrderedTuple 3 n, (rawCoefficient a (fun j => S.val (b j)) T.val)^4) =
      ∑ u : Fin 3 ↪ Fin n, (a ⟨fun j => u (b j),u.injective.comp b.injective⟩ T)^4 := by
    apply Fintype.sum_equiv E
    intro S
    rw [hraw]
    rfl
  have hsplit :
      (∑ u : Fin 3 ↪ Fin n, (a ⟨fun j => u (b j),u.injective.comp b.injective⟩ T)^4) =
      ∑ I : OrderedTuple 2 n, ∑ i ∈ (univ.image I.val)ᶜ, (a I T)^4 :=
    sum_embeddings_split_missing b l hb (fun I _ => (a I T)^4)
  rw [he,hsplit]
  have hc (I : OrderedTuple 2 n) : #(univ.image I.val)ᶜ = n-2 := by
    rw [card_compl,card_image_of_injective _ I.property]
    simp
  simp_rw [sum_const,nsmul_eq_mul,hc]
  exact (mul_sum _ _ _).symm

theorem degreeTwo_path_mixed_mass_le {n : ℕ} (a : CoefficientArray 2 n) :
    (∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 2 n,
      |rawCoefficient a ![S.val 0,S.val 1] ![T.val 1,T.val 0] *
        rawCoefficient a ![S.val 0,S.val 2] T.val *
          (rawCoefficient a ![S.val 1,S.val 2] T.val)^2|) ≤
    (n:ℝ) * ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, (a S T)^4 := by
  classical
  let F (T : OrderedTuple 2 n) := ∑ S : OrderedTuple 2 n, (a S T)^4
  let e : OrderedTuple 2 n ≃ OrderedTuple 2 n :=
    { toFun := fun T => ⟨fun j => T.val j.rev,T.property.comp Fin.rev_injective⟩
      invFun := fun T => ⟨fun j => T.val j.rev,T.property.comp Fin.rev_injective⟩
      left_inv := by intro T; apply Subtype.ext; funext j; simp
      right_inv := by intro T; apply Subtype.ext; funext j; simp }
  have hr (T : OrderedTuple 2 n) : ![T.val 1,T.val 0] = (e T).val := by
    funext j; fin_cases j <;> rfl
  have hv (S : OrderedTuple 3 n) (r s : Fin 3) :
      (fun j => S.val ((![r,s] : Fin 2 → Fin 3) j)) = ![S.val r,S.val s] := by
    funext j; fin_cases j <;> rfl
  have h01 (T : OrderedTuple 2 n) :
      (∑ S : OrderedTuple 3 n, (rawCoefficient a ![S.val 0,S.val 1] T.val)^4) =
      ((n-2 : ℕ):ℝ)*F T := by
    have h := degreeTwo_pairExtension_fourthMass a
      (⟨![0,1],by decide⟩ : Fin 2 ↪ Fin 3) 2
      (by intro j; fin_cases j <;> decide) T
    simp only [Function.Embedding.coeFn_mk] at h
    simp_rw [hv] at h
    exact h
  have h02 (T : OrderedTuple 2 n) :
      (∑ S : OrderedTuple 3 n, (rawCoefficient a ![S.val 0,S.val 2] T.val)^4) =
      ((n-2 : ℕ):ℝ)*F T := by
    have h := degreeTwo_pairExtension_fourthMass a
      (⟨![0,2],by decide⟩ : Fin 2 ↪ Fin 3) 1
      (by intro j; fin_cases j <;> decide) T
    simp only [Function.Embedding.coeFn_mk] at h
    simp_rw [hv] at h
    exact h
  have h12 (T : OrderedTuple 2 n) :
      (∑ S : OrderedTuple 3 n, (rawCoefficient a ![S.val 1,S.val 2] T.val)^4) =
      ((n-2 : ℕ):ℝ)*F T := by
    have h := degreeTwo_pairExtension_fourthMass a
      (⟨![1,2],by decide⟩ : Fin 2 ↪ Fin 3) 0
      (by intro j; fin_cases j <;> decide) T
    simp only [Function.Embedding.coeFn_mk] at h
    simp_rw [hv] at h
    exact h
  have hy (x y z : ℝ) : |x*y*z^2| ≤ (x^4+y^4+2*z^4)/4 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg z)]
    have hxy : |x| * |y| ≤ (x^2+y^2)/2 := by
      nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
    have hp := mul_le_mul_of_nonneg_right hxy (sq_nonneg z)
    nlinarith only [hp,sq_nonneg (x^2-z^2),sq_nonneg (y^2-z^2)]
  have hper (T : OrderedTuple 2 n) :
      (∑ S : OrderedTuple 3 n,
        |rawCoefficient a ![S.val 0,S.val 1] ![T.val 1,T.val 0] *
          rawCoefficient a ![S.val 0,S.val 2] T.val *
            (rawCoefficient a ![S.val 1,S.val 2] T.val)^2|) ≤
      ((n-2 : ℕ):ℝ)*(F (e T)+3*F T)/4 := by
    rw [hr]
    calc
      _ ≤ ∑ S : OrderedTuple 3 n,
          ((rawCoefficient a ![S.val 0,S.val 1] (e T).val)^4 +
            (rawCoefficient a ![S.val 0,S.val 2] T.val)^4 +
              2*(rawCoefficient a ![S.val 1,S.val 2] T.val)^4)/4 :=
        sum_le_sum (fun S _ => hy _ _ _)
      _ = _ := by
        rw [← sum_div,sum_add_distrib,sum_add_distrib,← mul_sum,h01,h02,h12]
        ring
  rw [sum_comm]
  calc
    _ ≤ ∑ T : OrderedTuple 2 n, ((n-2 : ℕ):ℝ)*(F (e T)+3*F T)/4 :=
      sum_le_sum (fun T _ => hper T)
    _ = ((n-2 : ℕ):ℝ)*∑ T : OrderedTuple 2 n, F T := by
      rw [← sum_div,← mul_sum,sum_add_distrib,← mul_sum,e.sum_comp F]
      ring
    _ ≤ (n:ℝ)*∑ T : OrderedTuple 2 n, F T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 2)
        (by dsimp [F]; positivity)
    _ = _ := by dsimp only [F]; rw [sum_comm]

theorem degreeTwo_path_pattern_contribution_le {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedArray 2 a) :
    ((Nat.factorial (n-4):ℝ)/Nat.factorial n) *
      |∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
        rawCoefficient a ![u 0,u 2] ![v 0,v 2] *
          rawCoefficient a ![u 1,u 3] ![v 1,v 3] *
            (rawCoefficient a ![u 2,u 3] ![v 2,v 3])^2| ≤
    (8/(n:ℝ)) * ∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  let H := ∑ c ∈ pairConfigNoSingleton 2 n,
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let M := ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, (a S T)^4
  let C := ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 2 n,
    rawCoefficient a ![S.val 0,S.val 1] ![T.val 1,T.val 0] *
      rawCoefficient a ![S.val 0,S.val 2] T.val *
        (rawCoefficient a ![S.val 1,S.val 2] T.val)^2
  let D := ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 3 n,
    rawCoefficient a ![S.val 1,S.val 0] ![T.val 0,T.val 1] *
      rawCoefficient a S.val ![T.val 0,T.val 2] *
        (rawCoefficient a S.val ![T.val 1,T.val 2])^2
  let G := ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n,
    rawCoefficient a ![S.val 0,S.val 1] ![T.val 0,T.val 1] *
      rawCoefficient a ![S.val 0,S.val 2] ![T.val 0,T.val 2] *
        (rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2])^2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hraw (S T : OrderedTuple 2 n) : rawCoefficient a S.val T.val = a S T := by
    unfold rawCoefficient
    rw [dite_eq_left S.property,dite_eq_left T.property]
    rfl
  have habs4 (z : ℝ) : |z|^4 = z^4 := by
    calc
      _ = (|z|^2)^2 := by ring
      _ = _ := by rw [sq_abs]; ring
  have hdiag : M ≤ (n:ℝ)^2*H := by
    have h := diagonalSum_le_pairConfigNoSingleton_sum a
    simp only [habs4,Fintype.sum_prod_type] at h
    change ((n:ℝ)^2)⁻¹*M ≤ H at h
    have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (n:ℝ)^2 by positivity)
    rwa [← mul_assoc,mul_inv_cancel₀ (ne_of_gt (pow_pos hnR 2)),one_mul] at hh
  have hCb : |C| ≤ (n:ℝ)*M := by
    dsimp only [C]
    calc
      _ ≤ ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 2 n,
          |rawCoefficient a ![S.val 0,S.val 1] ![T.val 1,T.val 0] *
            rawCoefficient a ![S.val 0,S.val 2] T.val *
              (rawCoefficient a ![S.val 1,S.val 2] T.val)^2| :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum (fun S _ => abs_sum_le_sum_abs _ _))
      _ ≤ _ := degreeTwo_path_mixed_mass_le a
  have hDb : |D| ≤ (n:ℝ)*M := by
    have htranspose (S T : Fin 2 → Fin n) :
        rawCoefficient (fun S T => a T S) S T = rawCoefficient a T S := by
      by_cases hS : Function.Injective S <;> by_cases hT : Function.Injective T <;>
        simp [rawCoefficient,hS,hT]
    have h := degreeTwo_path_mixed_mass_le (fun S T => a T S)
    simp_rw [htranspose] at h
    have hm : (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, (a T S)^4) = M :=
      sum_comm
    rw [hm,sum_comm] at h
    dsimp only [D]
    calc
      _ ≤ ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 3 n,
          |rawCoefficient a ![S.val 1,S.val 0] ![T.val 0,T.val 1] *
            rawCoefficient a S.val ![T.val 0,T.val 2] *
              (rawCoefficient a S.val ![T.val 1,T.val 2])^2| :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum (fun S _ => abs_sum_le_sum_abs _ _))
      _ ≤ _ := h
  have hGb : |G| ≤ (n:ℝ)^3*H :=
    degreeTwo_path_triangle_mass_le hn0 a ha.coordinateSymmetric
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hsum : |M-D-C+G| ≤ 4*(n:ℝ)^3*H := by
    have he : |M-D-C+G| ≤ M+|D|+|C|+|G| := by
      have h1 := abs_add_le M (-D)
      have h2 := abs_add_le (M-D) (-C)
      have h3 := abs_add_le (M-D-C) G
      simp only [← sub_eq_add_neg,abs_neg] at h1 h2
      rw [abs_of_nonneg hM] at h1
      linarith only [h1,h2,h3]
    have hCm := hCb.trans (mul_le_mul_of_nonneg_left hdiag (le_of_lt hnR))
    have hDm := hDb.trans (mul_le_mul_of_nonneg_left hdiag (le_of_lt hnR))
    have hnp : (n:ℝ)^2*H ≤ (n:ℝ)^3*H := by
      have hp : (n:ℝ)^2 ≤ (n:ℝ)^3 := pow_le_pow_right₀ hN (by norm_num)
      exact mul_le_mul_of_nonneg_right hp hH
    nlinarith only [he,hdiag,hCm,hDm,hnp,hGb]
  have hswap (x y z w : Fin n) :
      rawCoefficient a ![x,y] ![z,w] = rawCoefficient a ![y,x] ![w,z] := by
    calc
      _ = rawCoefficient a (fun j => (![x,y] : Fin 2 → Fin n) (Fin.revPerm j))
          (fun j => (![z,w] : Fin 2 → Fin n) (Fin.revPerm j)) :=
        (rawCoefficient_reindex a ha.coordinateSymmetric Fin.revPerm _ _).symm
      _ = _ := by congr 1 <;> funext j <;> fin_cases j <;> rfl
  have hv (S : OrderedTuple 2 n) : ![S.val 0,S.val 1] = S.val := by
    funext j; fin_cases j <;> rfl
  have hbase (S T : OrderedTuple 2 n) :
      rawCoefficient a ![S.val 1,S.val 0] ![T.val 1,T.val 0] *
        rawCoefficient a S.val T.val * (rawCoefficient a S.val T.val)^2 = (a S T)^4 := by
    rw [hswap,hv,hv,hraw]
    ring
  rw [degreeTwo_path_pattern_expansion a ha.source ha.target]
  simp_rw [hbase]
  change ((Nat.factorial (n-4):ℝ)/Nat.factorial n) * |M-D-C+G| ≤ (8/n)*H
  have hratio := factorialRatio_mul_pow_le_two (m := 4) hn0 (by omega)
  have hweight : (Nat.factorial (n-4):ℝ)/Nat.factorial n ≤ 2*((n:ℝ)^4)⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hratio
      (le_of_lt (inv_pos.mpr (pow_pos hnR 4)))
    simp only [mul_assoc,mul_inv_cancel₀ (ne_of_gt (pow_pos hnR 4)),mul_one] at h
    exact h
  calc
    _ ≤ (2*((n:ℝ)^4)⁻¹)*(4*(n:ℝ)^3*H) :=
      mul_le_mul hweight hsum (abs_nonneg _) (by positivity)
    _ = _ := by field_simp; ring



theorem degreeTwo_triangleLeaf_pattern_expansion {n : ℕ}
    (a : CoefficientArray 2 n) (hs : IsSourceNormalized a) (ht : IsTargetNormalized a) :
    (∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
      (rawCoefficient a ![u 1,u 2] ![v 1,v 2] *
        rawCoefficient a ![u 1,u 3] ![v 1,v 3] *
          rawCoefficient a ![u 2,u 3] ![v 2,v 3]) *
            rawCoefficient a ![u 0,u 3] ![v 0,v 3]) =
    ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n,
      (rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2] *
        rawCoefficient a ![S.val 1,S.val 0] ![T.val 1,T.val 0] *
          rawCoefficient a ![S.val 2,S.val 0] ![T.val 2,T.val 0]) *
      (rawCoefficient a ![S.val 1,S.val 0] ![T.val 1,T.val 0] +
       rawCoefficient a ![S.val 1,S.val 0] ![T.val 2,T.val 0] +
       rawCoefficient a ![S.val 2,S.val 0] ![T.val 1,T.val 0] +
       rawCoefficient a ![S.val 2,S.val 0] ![T.val 2,T.val 0]) := by
  classical
  let b : Fin 3 ↪ Fin 4 := ⟨![3,1,2],by decide⟩
  have hb : ∀ j, b j ≠ 0 := by intro j; fin_cases j <;> decide
  let U (u : Fin 4 ↪ Fin n) : OrderedTuple 3 n :=
    ⟨fun j => u (b j),u.injective.comp b.injective⟩
  let B (S T : OrderedTuple 3 n) :=
    rawCoefficient a ![S.val 1,S.val 2] ![T.val 1,T.val 2] *
      rawCoefficient a ![S.val 1,S.val 0] ![T.val 1,T.val 0] *
        rawCoefficient a ![S.val 2,S.val 0] ![T.val 2,T.val 0]
  let F (S T : OrderedTuple 3 n) (i j : Fin n) :=
    B S T * rawCoefficient a ![i,S.val 0] ![j,T.val 0]
  change (∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
    F (U u) (U v) (u 0) (v 0)) = _
  have hv (u : Fin 4 ↪ Fin n) :
      (∑ v : Fin 4 ↪ Fin n, F (U u) (U v) (u 0) (v 0)) =
      ∑ T : OrderedTuple 3 n, ∑ j ∈ (univ.image T.val)ᶜ, F (U u) T (u 0) j :=
    sum_embeddings_split_missing b 0 hb (fun T j => F (U u) T (u 0) j)
  simp_rw [hv]
  rw [sum_embeddings_split_missing b 0 hb
    (fun S i => ∑ T : OrderedTuple 3 n, ∑ j ∈ (univ.image T.val)ᶜ, F S T i j)]
  apply sum_congr rfl
  intro S _
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  change (∑ i ∈ (univ.image S.val)ᶜ, ∑ j ∈ (univ.image T.val)ᶜ,
    B S T * rawCoefficient a ![i,S.val 0] ![j,T.val 0]) = _
  simp_rw [← mul_sum]
  rw [degreeTwo_double_twoHole_normalization a hs ht]

theorem degreeTwo_triangleLeaf_crossTerm_le {n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 2 n) (ha : IsCoordinateSymmetric a) (η : ℝ) (hη : 0 < η) :
    |∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
      rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2] *
        rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 1,q.2.val 0] *
          rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 2,q.2.val 0] *
            rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 2,q.2.val 0]|/(n:ℝ)^4 ≤
    (∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)/(2*η*n) +
    (η/2)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) := by
  classical
  let X (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 1,q.2.val 0]
  let Y (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 2,q.2.val 0]
  let Z (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2]
  let W (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 2,q.2.val 0]
  have hswap (x y z w : Fin n) :
      rawCoefficient a ![x,y] ![z,w] = rawCoefficient a ![y,x] ![w,z] := by
    calc
      _ = rawCoefficient a (fun j => (![x,y] : Fin 2 → Fin n) (Fin.revPerm j))
          (fun j => (![z,w] : Fin 2 → Fin n) (Fin.revPerm j)) :=
        (rawCoefficient_reindex a ha Fin.revPerm _ _).symm
      _ = _ := by congr 1 <;> funext j <;> fin_cases j <;> rfl
  have hraw (S T : OrderedTuple 2 n) : rawCoefficient a S.val T.val = a S T := by
    unfold rawCoefficient
    rw [dite_eq_left S.property,dite_eq_left T.property]
    rfl
  have hg0 (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      a (degreeTwoSlackGoodConfig q 0).1 (degreeTwoSlackGoodConfig q 0).2 = X q := by
    rw [← hraw]
    calc
      _ = rawCoefficient a ![q.1.val 0,q.1.val 1] ![q.2.val 0,q.2.val 1] := by
        congr 1 <;> funext j <;> fin_cases j <;> rfl
      _ = _ := hswap _ _ _ _
  have hg2 (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      a (degreeTwoSlackGoodConfig q 2).1 (degreeTwoSlackGoodConfig q 2).2 = Y q := by
    rw [← hraw]
    calc
      _ = rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] := by
        congr 1 <;> funext j <;> fin_cases j <;> rfl
      _ = _ := hswap _ _ _ _
  have hgprod (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      (∏ r : Fin 4, |a (degreeTwoSlackGoodConfig q r).1 (degreeTwoSlackGoodConfig q r).2|) =
      (X q)^2*(Y q)^2 := by
    rw [Fin.prod_univ_four]
    change |a (degreeTwoSlackGoodConfig q 0).1 (degreeTwoSlackGoodConfig q 0).2| *
      |a (degreeTwoSlackGoodConfig q 0).1 (degreeTwoSlackGoodConfig q 0).2| *
      |a (degreeTwoSlackGoodConfig q 2).1 (degreeTwoSlackGoodConfig q 2).2| *
      |a (degreeTwoSlackGoodConfig q 2).1 (degreeTwoSlackGoodConfig q 2).2| = _
    rw [hg0,hg2]
    calc
      _ = |X q| ^2* |Y q| ^2 := by ring
      _ = _ := by rw [sq_abs,sq_abs]
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![1,2,0],invFun := ![2,0,1]
      left_inv := by intro j; fin_cases j <;> rfl
      right_inv := by intro j; fin_cases j <;> rfl }
  let e : OrderedTuple 3 n ≃ OrderedTuple 3 n :=
    { toFun := fun S => ⟨fun j => S.val (σ j),S.property.comp σ.injective⟩
      invFun := fun S => ⟨fun j => S.val (σ.symm j),S.property.comp σ.symm.injective⟩
      left_inv := by intro S; apply Subtype.ext; funext j; simp
      right_inv := by intro S; apply Subtype.ext; funext j; simp }
  have hb0 (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      a (degreeTwoSlackBadConfig ((e.prodCongr e) q) 0).1
        (degreeTwoSlackBadConfig ((e.prodCongr e) q) 0).2 = Z q := by
    rw [← hraw]
    dsimp only [Z]
    congr 1 <;> funext j <;> fin_cases j <;> rfl
  have hb2 (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      a (degreeTwoSlackBadConfig ((e.prodCongr e) q) 2).1
        (degreeTwoSlackBadConfig ((e.prodCongr e) q) 2).2 = W q := by
    rw [← hraw]
    calc
      _ = rawCoefficient a ![q.1.val 0,q.1.val 1] ![q.2.val 0,q.2.val 2] := by
        congr 1 <;> funext j <;> fin_cases j <;> rfl
      _ = _ := hswap _ _ _ _
  have hbmass : (∑ q, (Z q)^2*(W q)^2) =
      ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        ∏ r : Fin 4, |a (degreeTwoSlackBadConfig q r).1 (degreeTwoSlackBadConfig q r).2| := by
    apply Fintype.sum_equiv (e.prodCongr e)
    intro q
    rw [Fin.prod_univ_four]
    change (Z q)^2*(W q)^2 =
      |a (degreeTwoSlackBadConfig ((e.prodCongr e) q) 0).1
        (degreeTwoSlackBadConfig ((e.prodCongr e) q) 0).2| *
      |a (degreeTwoSlackBadConfig ((e.prodCongr e) q) 0).1
        (degreeTwoSlackBadConfig ((e.prodCongr e) q) 0).2| *
      |a (degreeTwoSlackBadConfig ((e.prodCongr e) q) 2).1
        (degreeTwoSlackBadConfig ((e.prodCongr e) q) 2).2| *
      |a (degreeTwoSlackBadConfig ((e.prodCongr e) q) 2).1
        (degreeTwoSlackBadConfig ((e.prodCongr e) q) 2).2|
    rw [hb0,hb2]
    symm
    calc
      _ = |Z q| ^2* |W q| ^2 := by ring
      _ = _ := by rw [sq_abs,sq_abs]
  have hg := degreeTwoSlackGoodConfig_sum_le a
  have hb := degreeTwoSlackBadConfig_sum_le a
  simp_rw [hgprod] at hg
  rw [← hbmass] at hb
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hpoint (q : OrderedTuple 3 n × OrderedTuple 3 n) :
      |Z q*X q*Y q*W q| ≤ (X q)^2*(Y q)^2/(2*η)+(η/2)*((Z q)^2*(W q)^2) := by
    have ht : 2*η* |X q*Y q*(Z q*W q)| ≤
        (X q*Y q)^2+η^2*(Z q*W q)^2 := by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|X q*Y q|-η* |Z q*W q|),
        sq_abs (X q*Y q),sq_abs (Z q*W q)]
    have he : Z q*X q*Y q*W q = X q*Y q*(Z q*W q) := by ring
    rw [he]
    calc
      _ ≤ ((X q*Y q)^2+η^2*(Z q*W q)^2)/(2*η) := by
        apply (le_div_iff₀ (show (0:ℝ) < 2*η by positivity)).mpr
        nlinarith only [ht]
      _ = _ := by field_simp

  have hsum :
      |∑ q, Z q*X q*Y q*W q| ≤
      (∑ q, (X q)^2*(Y q)^2)/(2*η)+(η/2)*(∑ q, (Z q)^2*(W q)^2) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ q, ((X q)^2*(Y q)^2/(2*η)+(η/2)*((Z q)^2*(W q)^2)) :=
        sum_le_sum (fun q _ => hpoint q)
      _ = _ := by rw [sum_add_distrib,sum_div,mul_sum]
  change |∑ q, Z q*X q*Y q*W q|/(n:ℝ)^4 ≤ _
  calc
    _ ≤ ((∑ q, (X q)^2*(Y q)^2)/(2*η)+(η/2)*(∑ q, (Z q)^2*(W q)^2))/(n:ℝ)^4 :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = (((n:ℝ)^3)⁻¹ * ∑ q, (X q)^2*(Y q)^2)/(2*η*n) +
        (η/2)*(((n:ℝ)^4)⁻¹ * ∑ q, (Z q)^2*(W q)^2) := by
      field_simp
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hg (by positivity))
      (mul_le_mul_of_nonneg_left hb (by positivity))

theorem degreeTwo_triangleLeaf_otherCrossTerm_le {n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 2 n) (ha : IsCoordinateSymmetric a) (η : ℝ) (hη : 0 < η) :
    |∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
      rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2] *
        rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 1,q.2.val 0] *
          rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 2,q.2.val 0] *
            rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 1,q.2.val 0]|/(n:ℝ)^4 ≤
    (∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)/(2*η*n) +
    (η/2)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) := by
  classical
  have haT : IsCoordinateSymmetric (fun S T => a T S) := fun σ S T => ha σ T S
  have h := degreeTwo_triangleLeaf_crossTerm_le hn (fun S T => a T S) haT η hη
  have hraw (S T : Fin 2 → Fin n) :
      rawCoefficient (fun S T => a T S) S T = rawCoefficient a T S := by
    by_cases hS : Function.Injective S <;> by_cases hT : Function.Injective T <;>
      simp [rawCoefficient,hS,hT]
  simp_rw [hraw] at h
  have hg :
      (∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).2 (c r).1|) =
      ∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| :=
    noSingleton_split_mass_transpose a true
  have hb :
      (∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).2 (c r).1|) =
      ∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| :=
    noSingleton_split_mass_transpose a false
  rw [hg,hb] at h
  have heq :
      (∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2] *
          rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 1,q.2.val 0] *
            rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 2,q.2.val 0] *
              rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 1,q.2.val 0]) =
      ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        rawCoefficient a ![q.2.val 1,q.2.val 2] ![q.1.val 1,q.1.val 2] *
          rawCoefficient a ![q.2.val 1,q.2.val 0] ![q.1.val 1,q.1.val 0] *
            rawCoefficient a ![q.2.val 2,q.2.val 0] ![q.1.val 2,q.1.val 0] *
              rawCoefficient a ![q.2.val 2,q.2.val 0] ![q.1.val 1,q.1.val 0] :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun q => rfl)
  rw [heq]
  exact h

theorem degreeTwo_triangleLeaf_uncrossed_le {n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 2 n) (ha : IsCoordinateSymmetric a) (b : Bool) :
    |∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
      (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2] *
        rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 1,q.2.val 0] *
          rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 2,q.2.val 0]) *
      rawCoefficient a ![q.1.val (if b then 1 else 2),q.1.val 0]
        ![q.2.val (if b then 1 else 2),q.2.val 0]|/(n:ℝ)^4 ≤
    (∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)/n := by
  classical
  let H := ∑ c ∈ pairConfigNoSingleton 2 n,
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let P (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 0,q.1.val 1] ![q.2.val 0,q.2.val 1] *
      rawCoefficient a ![q.1.val 0,q.1.val 2] ![q.2.val 0,q.2.val 2] *
        (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2])^2
  have hp : |∑ q, P q| ≤ (n:ℝ)^3*H := by
    rw [Fintype.sum_prod_type]
    exact degreeTwo_path_triangle_mass_le hn a ha
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := if b then ![2,1,0] else ![1,2,0]
      invFun := if b then ![2,1,0] else ![2,0,1]
      left_inv := by intro j; cases b <;> fin_cases j <;> rfl
      right_inv := by intro j; cases b <;> fin_cases j <;> rfl }
  let e : OrderedTuple 3 n ≃ OrderedTuple 3 n :=
    { toFun := fun S => ⟨fun j => S.val (σ j),S.property.comp σ.injective⟩
      invFun := fun S => ⟨fun j => S.val (σ.symm j),S.property.comp σ.symm.injective⟩
      left_inv := by intro S; apply Subtype.ext; funext j; simp
      right_inv := by intro S; apply Subtype.ext; funext j; simp }
  have hswap (x y z w : Fin n) :
      rawCoefficient a ![x,y] ![z,w] = rawCoefficient a ![y,x] ![w,z] := by
    calc
      _ = rawCoefficient a (fun j => (![x,y] : Fin 2 → Fin n) (Fin.revPerm j))
          (fun j => (![z,w] : Fin 2 → Fin n) (Fin.revPerm j)) :=
        (rawCoefficient_reindex a ha Fin.revPerm _ _).symm
      _ = _ := by congr 1 <;> funext j <;> fin_cases j <;> rfl
  have heq :
      (∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
        (rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2] *
          rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 1,q.2.val 0] *
            rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 2,q.2.val 0]) *
        rawCoefficient a ![q.1.val (if b then 1 else 2),q.1.val 0]
          ![q.2.val (if b then 1 else 2),q.2.val 0]) = ∑ q, P q := by
    apply Fintype.sum_equiv (e.prodCongr e)
    intro q
    let A (r s : Fin 3) := rawCoefficient a ![q.1.val r,q.1.val s] ![q.2.val r,q.2.val s]
    cases b
    · change (A 1 2*A 1 0*A 2 0)*A 2 0 = A 1 2*A 1 0*(A 2 0)^2
      ring
    · change (A 1 2*A 1 0*A 2 0)*A 1 0 = A 2 1*A 2 0*(A 1 0)^2
      have hrev : A 2 1 = A 1 2 := hswap _ _ _ _
      rw [hrev]
      ring
  rw [heq]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  change |∑ q, P q|/(n:ℝ)^4 ≤ H/n
  apply (div_le_iff₀ (pow_pos hnR 4)).mpr
  calc
    _ ≤ (n:ℝ)^3*H := hp
    _ = _ := by field_simp
theorem degreeTwo_triangleLeaf_pattern_slack_le {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (η : ℝ) (hη : 0 < η) :
    ((Nat.factorial (n-4):ℝ)/Nat.factorial n) *
    |∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
      (rawCoefficient a ![u 1,u 2] ![v 1,v 2] *
        rawCoefficient a ![u 1,u 3] ![v 1,v 3] *
          rawCoefficient a ![u 2,u 3] ![v 2,v 3]) *
            rawCoefficient a ![u 0,u 3] ![v 0,v 3]| ≤
    ((4+2/η)/n)*(∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) +
    (2*η)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) := by
  classical
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hnz : (n:ℝ) ≠ 0 := ne_of_gt hnR
  have hηz : η ≠ 0 := ne_of_gt hη
  let G := ∑ c ∈ pairConfigNoSingleton 2 n,
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let J := ∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let B (q : OrderedTuple 3 n × OrderedTuple 3 n) :=
    rawCoefficient a ![q.1.val 1,q.1.val 2] ![q.2.val 1,q.2.val 2] *
      rawCoefficient a ![q.1.val 1,q.1.val 0] ![q.2.val 1,q.2.val 0] *
        rawCoefficient a ![q.1.val 2,q.1.val 0] ![q.2.val 2,q.2.val 0]
  let R (q : OrderedTuple 3 n × OrderedTuple 3 n) (i j : Fin 3) :=
    rawCoefficient a ![q.1.val i,q.1.val 0] ![q.2.val j,q.2.val 0]
  let M (i j : Fin 3) := ∑ q, B q * R q i j
  let P := ∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n,
    (rawCoefficient a ![u 1,u 2] ![v 1,v 2] *
        rawCoefficient a ![u 1,u 3] ![v 1,v 3] *
          rawCoefficient a ![u 2,u 3] ![v 2,v 3]) *
            rawCoefficient a ![u 0,u 3] ![v 0,v 3]
  have he : P = M 1 1 + M 1 2 + M 2 1 + M 2 2 := by
    calc
      P = ∑ q : OrderedTuple 3 n × OrderedTuple 3 n,
          B q*(R q 1 1+R q 1 2+R q 2 1+R q 2 2) := by
        rw [Fintype.sum_prod_type]
        exact degreeTwo_triangleLeaf_pattern_expansion a ha.source ha.target
      _ = _ := by simp only [mul_add,sum_add_distrib,M]
  have h11 : |M 1 1|/(n:ℝ)^4 ≤ G/n :=
    degreeTwo_triangleLeaf_uncrossed_le hn0 a ha.coordinateSymmetric true
  have h22 : |M 2 2|/(n:ℝ)^4 ≤ G/n :=
    degreeTwo_triangleLeaf_uncrossed_le hn0 a ha.coordinateSymmetric false
  have hsub :
      (∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) ≤ G := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro c _ _
    positivity
  have h12 : |M 1 2|/(n:ℝ)^4 ≤ G/(2*η*n)+(η/2)*J :=
    (degreeTwo_triangleLeaf_crossTerm_le hn0 a ha.coordinateSymmetric η hη).trans
      (add_le_add (div_le_div_of_nonneg_right hsub
        (by positivity : (0:ℝ) ≤ 2*η*n)) le_rfl)
  have h21 : |M 2 1|/(n:ℝ)^4 ≤ G/(2*η*n)+(η/2)*J :=
    (degreeTwo_triangleLeaf_otherCrossTerm_le hn0 a ha.coordinateSymmetric η hη).trans
      (add_le_add (div_le_div_of_nonneg_right hsub
        (by positivity : (0:ℝ) ≤ 2*η*n)) le_rfl)
  have habs : |P| ≤ |M 1 1|+|M 1 2|+|M 2 1|+|M 2 2| := by
    rw [he]
    linarith only [abs_add_le (M 1 1) (M 1 2),
      abs_add_le (M 1 1+M 1 2) (M 2 1),
      abs_add_le (M 1 1+M 1 2+M 2 1) (M 2 2)]
  have hbound : |P|/(n:ℝ)^4 ≤ 2*(G/n)+2*(G/(2*η*n)+(η/2)*J) := by
    have h := div_le_div_of_nonneg_right habs (show (0:ℝ) ≤ (n:ℝ)^4 by positivity)
    rw [add_div,add_div,add_div] at h
    linarith only [h,h11,h22,h12,h21]
  have hratio : ((Nat.factorial (n-4):ℝ)/Nat.factorial n)*(n:ℝ)^4 ≤ 2 :=
    factorialRatio_mul_pow_le_two hn0 (by omega)
  change ((Nat.factorial (n-4):ℝ)/Nat.factorial n)*|P| ≤ ((4+2/η)/n)*G+(2*η)*J
  calc
    _ = (((Nat.factorial (n-4):ℝ)/Nat.factorial n)*(n:ℝ)^4) *
        (|P|/(n:ℝ)^4) := by field_simp
    _ ≤ 2*(2*(G/n)+2*(G/(2*η*n)+(η/2)*J)) :=
      mul_le_mul hratio hbound (by positivity) (by norm_num)
    _ = _ := by field_simp; ring


theorem patternEmbeddingSum_reindex {d m n : ℕ} (a : CoefficientArray d n)
    (ha : IsCoordinateSymmetric a) (s : Fin 4 → Fin d → Fin m)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin 4))
    (κ : Fin 4 → Equiv.Perm (Fin d)) :
    (∑ u : Fin m ↪ Fin n, ∑ v : Fin m ↪ Fin n,
      ∏ r : Fin 4, rawCoefficient a
        (fun j => u (σ (s (τ r) (κ r j))))
        (fun j => v (σ (s (τ r) (κ r j))))) =
    ∑ u : Fin m ↪ Fin n, ∑ v : Fin m ↪ Fin n,
      ∏ r : Fin 4, rawCoefficient a (fun j => u (s r j)) (fun j => v (s r j)) := by
  classical
  let E : (Fin m ↪ Fin n) ≃ (Fin m ↪ Fin n) :=
    { toFun := fun u => ⟨fun j => u (σ j),u.injective.comp σ.injective⟩
      invFun := fun u => ⟨fun j => u (σ.symm j),u.injective.comp σ.symm.injective⟩
      left_inv := by intro u; ext j; simp
      right_inv := by intro u; ext j; simp }
  apply Fintype.sum_equiv E
  intro u
  apply Fintype.sum_equiv E
  intro v
  calc
    _ = ∏ r : Fin 4, rawCoefficient a
        (fun j => (E u) (s (τ r) j)) (fun j => (E v) (s (τ r) j)) := by
      apply prod_congr rfl
      intro r _
      exact rawCoefficient_reindex a ha (κ r)
        (fun j => (E u) (s (τ r) j)) (fun j => (E v) (s (τ r) j))
    _ = _ := Fintype.prod_equiv τ _ _ (fun r => rfl)



/-- Five representative degree-two patterns on four labels in which label `0` occurs once.  Every
pattern with injective rows that uses all four labels and has a label occurring once is one of
these up to relabelling, reordering the rows, and swapping the entries within each row
(`degreeTwo_singletonPattern_classification`). -/
def degreeTwoIntermediateRepresentative : Fin 5 → Fin 4 → Fin 2 → Fin 4 :=
  ![![![0,1],![2,3],![2,3],![2,3]],
    ![![0,3],![1,3],![2,3],![2,3]],
    ![![0,2],![1,3],![2,3],![2,3]],
    ![![0,1],![1,3],![2,3],![2,3]],
    ![![0,3],![1,2],![1,3],![2,3]]]

/-- The degree-two pattern with first row `(0, 1)` and the remaining three rows the edges `x, y, z`
of the triangle on the labels `{1, 2, 3}`. -/
def degreeTwoSingletonEdgePattern (x y z : Fin 3) : Fin 4 → Fin 2 → Fin 4 :=
  let edges : Fin 3 → Fin 2 → Fin 4 := ![![1,2],![1,3],![2,3]]
  ![![0,1],edges x,edges y,edges z]

theorem degreeTwo_singletonEdge_classification (x y z : Fin 3)
    (hfull : ∀ l : Fin 4, ∃ r j, degreeTwoSingletonEdgePattern x y z r j = l) :
    ∃ k : Fin 5, ∃ σ : Equiv.Perm (Fin 4), ∃ τ : Equiv.Perm (Fin 4),
      ∃ κ : Fin 4 → Equiv.Perm (Fin 2), ∀ r j,
        degreeTwoSingletonEdgePattern x y z r j =
          σ (degreeTwoIntermediateRepresentative k (τ r) (κ r j)) := by
  fin_cases x <;> fin_cases y <;> fin_cases z
  · obtain ⟨r,j,h⟩ := hfull 3
    fin_cases r <;> fin_cases j <;>
      have hh := congrArg Fin.val h <;> norm_num [degreeTwoSingletonEdgePattern] at hh
  · refine ⟨1, Equiv.ofBijective (![0,3,2,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,true,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨2, Equiv.ofBijective (![0,3,1,2] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,false,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨1, Equiv.ofBijective (![0,3,2,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,true,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨1, Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,true,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨4, Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,true,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨2, Equiv.ofBijective (![0,3,1,2] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,true,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨4, Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,false,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨3, Equiv.ofBijective (![0,1,3,2] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,true,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨1, Equiv.ofBijective (![0,3,2,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,true,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨1, Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,true,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨4, Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,3,2,1] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,true,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨1, Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,true,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · obtain ⟨r,j,h⟩ := hfull 2
    fin_cases r <;> fin_cases j <;>
      have hh := congrArg Fin.val h <;> norm_num [degreeTwoSingletonEdgePattern] at hh
  · refine ⟨2, Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,false,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨4, Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,3,1,2] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,false,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨2, Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,false,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨3, Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,false,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨2, Equiv.ofBijective (![0,3,1,2] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,false,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨4, Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,true,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨3, Equiv.ofBijective (![0,1,3,2] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,false,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨4, Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,1,3,2] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,true,true] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨2, Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,false,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨3, Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,1,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,false,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨3, Equiv.ofBijective (![0,1,3,2] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,true,true,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨3, Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,2,3,1] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,false,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl
  · refine ⟨0, Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      Equiv.ofBijective (![0,1,2,3] : Fin 4 → Fin 4) (by decide),
      (fun r => if (![false,false,false,false] : Fin 4 → Bool) r then
        Fin.revPerm else Equiv.refl _), ?_⟩
    intro r j
    fin_cases r <;> fin_cases j <;> rfl



theorem degreeTwo_edge_avoiding_zero (x y : Fin 4) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) :
    ∃ c : Fin 3, ∃ κ : Equiv.Perm (Fin 2), ∀ j,
      (![x,y] : Fin 2 → Fin 4) (κ j) =
        (![![1,2],![1,3],![2,3]] : Fin 3 → Fin 2 → Fin 4) c j := by
  have hxv : x.val ≠ 0 := fun h => hx (Fin.ext h)
  have hyv : y.val ≠ 0 := fun h => hy (Fin.ext h)
  have hxyv : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  fin_cases x <;> fin_cases y <;>
    first | exact False.elim (hxv rfl) | exact False.elim (hyv rfl) |
      exact False.elim (hxyv rfl) | skip
  · exact ⟨0,Equiv.refl _,by intro j; fin_cases j <;> rfl⟩
  · exact ⟨1,Equiv.refl _,by intro j; fin_cases j <;> rfl⟩
  · exact ⟨0,Fin.revPerm,by intro j; fin_cases j <;> rfl⟩
  · exact ⟨2,Equiv.refl _,by intro j; fin_cases j <;> rfl⟩
  · exact ⟨1,Fin.revPerm,by intro j; fin_cases j <;> rfl⟩
  · exact ⟨2,Fin.revPerm,by intro j; fin_cases j <;> rfl⟩

theorem degreeTwo_singletonPattern_normalForm (s : Fin 4 → Fin 2 → Fin 4)
    (hinj : ∀ r, Function.Injective (s r)) (r0 : Fin 4) (j0 : Fin 2)
    (hsingle : ∀ r j, s r j = s r0 j0 → r = r0 ∧ j = j0) :
    ∃ x y z : Fin 3, ∃ σ : Equiv.Perm (Fin 4), ∃ τ : Equiv.Perm (Fin 4),
      ∃ κ : Fin 4 → Equiv.Perm (Fin 2), ∀ r j,
        degreeTwoSingletonEdgePattern x y z r j = σ (s (τ r) (κ r j)) := by
  classical
  let κ0 : Equiv.Perm (Fin 2) := Equiv.swap 0 j0
  let S : OrderedTuple 2 4 := ⟨fun j => s r0 (κ0 j),(hinj r0).comp κ0.injective⟩
  let T : OrderedTuple 2 4 := ⟨![0,1],by decide⟩
  obtain ⟨σ,hσ⟩ := exists_perm_apply_orderedTuple S T
  have hl : σ (s r0 j0) = 0 := by
    have h := hσ 0
    change σ (s r0 ((Equiv.swap 0 j0) 0)) = 0 at h
    simp only [Equiv.swap_apply_left] at h
    exact h
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 r0
  have hτ : τ 0 = r0 := by simp [τ]
  have havoid (r : Fin 3) (j : Fin 2) : σ (s (τ r.succ) j) ≠ 0 := by
    intro h
    have hh := (hsingle (τ r.succ) j (σ.injective (h.trans hl.symm))).1
    have hbad : r.succ = 0 := τ.injective (hh.trans hτ.symm)
    exact Fin.succ_ne_zero r hbad
  have horient (r : Fin 3) :
      ∃ c : Fin 3, ∃ κ : Equiv.Perm (Fin 2), ∀ j,
        σ (s (τ r.succ) (κ j)) =
          (![![1,2],![1,3],![2,3]] : Fin 3 → Fin 2 → Fin 4) c j := by
    have hne : σ (s (τ r.succ) 0) ≠ σ (s (τ r.succ) 1) := by
      intro h
      have hbad := (hinj (τ r.succ)) (σ.injective h)
      exact (by decide : (0:Fin 2) ≠ 1) hbad
    obtain ⟨c,κ,hκ⟩ := degreeTwo_edge_avoiding_zero _ _ (havoid r 0) (havoid r 1) hne
    refine ⟨c,κ,?_⟩
    intro j
    have hv (i : Fin 2) :
        σ (s (τ r.succ) i) = (![σ (s (τ r.succ) 0),σ (s (τ r.succ) 1)] : Fin 2 → Fin 4) i := by
      fin_cases i <;> rfl
    rw [hv]
    exact hκ j
  choose c κtail htail using horient
  let κ : Fin 4 → Equiv.Perm (Fin 2) := Fin.cases κ0 κtail
  refine ⟨c 0,c 1,c 2,σ,τ,κ,?_⟩
  intro r j
  refine Fin.cases ?_ (fun r => ?_) r
  · change (![0,1] : Fin 2 → Fin 4) j = σ (s (τ 0) (κ0 j))
    rw [hτ]
    exact (hσ j).symm
  · change degreeTwoSingletonEdgePattern (c 0) (c 1) (c 2) r.succ j =
      σ (s (τ r.succ) (κtail r j))
    have hc :
        degreeTwoSingletonEdgePattern (c 0) (c 1) (c 2) r.succ j =
        (![![1,2],![1,3],![2,3]] : Fin 3 → Fin 2 → Fin 4) (c r) j := by
      fin_cases r <;> rfl
    rw [hc]
    exact (htail r j).symm

theorem degreeTwo_singletonPattern_classification (s : Fin 4 → Fin 2 → Fin 4)
    (hinj : ∀ r, Function.Injective (s r))
    (hfull : ∀ l : Fin 4, ∃ r j, s r j = l)
    (r0 : Fin 4) (j0 : Fin 2)
    (hsingle : ∀ r j, s r j = s r0 j0 → r = r0 ∧ j = j0) :
    ∃ k : Fin 5, ∃ σ : Equiv.Perm (Fin 4), ∃ τ : Equiv.Perm (Fin 4),
      ∃ κ : Fin 4 → Equiv.Perm (Fin 2), ∀ r j,
        s r j = σ (degreeTwoIntermediateRepresentative k (τ r) (κ r j)) := by
  obtain ⟨x,y,z,σN,τN,κN,hN⟩ :=
    degreeTwo_singletonPattern_normalForm s hinj r0 j0 hsingle
  have hcfull : ∀ l : Fin 4, ∃ r j, degreeTwoSingletonEdgePattern x y z r j = l := by
    intro l
    obtain ⟨r,j,h⟩ := hfull (σN.symm l)
    refine ⟨τN.symm r,(κN (τN.symm r)).symm j,?_⟩
    rw [hN,Equiv.apply_symm_apply,Equiv.apply_symm_apply,h,Equiv.apply_symm_apply]
  obtain ⟨k,σR,τR,κR,hR⟩ := degreeTwo_singletonEdge_classification x y z hcfull
  refine ⟨k,σR.trans σN.symm,τN.symm.trans τR,
    (fun r => (κN (τN.symm r)).symm.trans (κR (τN.symm r))),?_⟩
  intro r j
  have h := hN (τN.symm r) ((κN (τN.symm r)).symm j)
  rw [hR] at h
  simp only [Equiv.apply_symm_apply] at h
  change s r j = σN.symm (σR (degreeTwoIntermediateRepresentative k
    (τR (τN.symm r)) (κR (τN.symm r) ((κN (τN.symm r)).symm j))))
  rw [h,Equiv.symm_apply_apply]


theorem degreeTwo_representative_uniform_bound {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (η : ℝ) (hη : 0 < η) (k : Fin 5) :
    ((Nat.factorial (n-4):ℝ)/Nat.factorial n) *
      |∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n, ∏ r : Fin 4,
        rawCoefficient a (fun j => u (degreeTwoIntermediateRepresentative k r j))
          (fun j => v (degreeTwoIntermediateRepresentative k r j))| ≤
    ((8+2/η)/n)*(∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) +
    (2*η)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) := by
  classical
  let H := ∑ c ∈ pairConfigNoSingleton 2 n,
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let G := ∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible,
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let J := ∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let R := ((8+2/η)/n)*H+(2*η)*J
  let A (u v : Fin 4 ↪ Fin n) (i j : Fin 4) := rawCoefficient a ![u i,u j] ![v i,v j]
  have hv (u : Fin 4 ↪ Fin n) (s : Fin 2 → Fin 4) :
      (fun j => u (s j)) = ![u (s 0),u (s 1)] := by
    funext j; fin_cases j <;> rfl
  have heval (u v : Fin 4 ↪ Fin n) (k : Fin 5) :
      (∏ r : Fin 4, rawCoefficient a
        (fun j => u (degreeTwoIntermediateRepresentative k r j))
        (fun j => v (degreeTwoIntermediateRepresentative k r j))) =
      (![A u v 2 3^3*A u v 0 1,
        A u v 0 3*A u v 1 3*(A u v 2 3)^2,
        A u v 0 2*A u v 1 3*(A u v 2 3)^2,
        (A u v 1 3*(A u v 2 3)^2)*A u v 0 1,
        (A u v 1 2*A u v 1 3*A u v 2 3)*A u v 0 3] : Fin 5 → ℝ) k := by
    simp_rw [hv,Fin.prod_univ_four]
    fin_cases k <;> simp [degreeTwoIntermediateRepresentative,A] <;> ring
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hGH : G ≤ H := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro c _ _
    positivity
  have hcoef8 : 8/(n:ℝ) ≤ (8+2/η)/n :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (le_of_lt hnR)
  have hcoef4 : (4+2/η)/(n:ℝ) ≤ (8+2/η)/n :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hnR)
  have h8 : (8/(n:ℝ))*H ≤ R :=
    (mul_le_mul_of_nonneg_right hcoef8 hH).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hJ))
  have h82 : (8/(n:ℝ)^2)*H ≤ R := by
    apply (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) hnR
        (by nlinarith only [hn1] : (n:ℝ) ≤ (n:ℝ)^2)) hH).trans h8
  have h4G : ((4+2/η)/n)*G+(2*η)*J ≤ R :=
    add_le_add (mul_le_mul hcoef4 hGH hG (by positivity)) le_rfl
  have h4H : ((4+2/η)/n)*H+(2*η)*J ≤ R :=
    add_le_add (mul_le_mul_of_nonneg_right hcoef4 hH) le_rfl
  simp_rw [heval]
  change ((Nat.factorial (n-4):ℝ)/Nat.factorial n) * |∑ u, ∑ v, _| ≤ R
  fin_cases k
  · exact (degreeTwo_disjointPair_pattern_contribution_le hn a ha.source ha.target).trans h82
  · exact (degreeTwo_star_pattern_contribution_le hn a ha).trans h8
  · exact (degreeTwo_path_pattern_contribution_le hn a ha).trans h8
  · exact (degreeTwo_fourLabel_pattern_slack_le hn a ha η hη).trans h4G
  · exact (degreeTwo_triangleLeaf_pattern_slack_le hn a ha η hη).trans h4H

theorem degreeTwo_fourLabel_singleton_pattern_bound {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (η : ℝ) (hη : 0 < η) (s : Fin 4 → Fin 2 → Fin 4)
    (hinj : ∀ r, Function.Injective (s r))
    (hfull : ∀ l : Fin 4, ∃ r j, s r j = l)
    (r0 : Fin 4) (j0 : Fin 2)
    (hsingle : ∀ r j, s r j = s r0 j0 → r = r0 ∧ j = j0) :
    ((Nat.factorial (n-4):ℝ)/Nat.factorial n) *
      |∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n, ∏ r : Fin 4,
        rawCoefficient a (fun j => u (s r j)) (fun j => v (s r j))| ≤
    ((8+2/η)/n)*(∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) +
    (2*η)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) := by
  classical
  obtain ⟨k,σ,τ,κ,hs⟩ :=
    degreeTwo_singletonPattern_classification s hinj hfull r0 j0 hsingle
  simp_rw [hs]
  rw [patternEmbeddingSum_reindex a ha.coordinateSymmetric
    (degreeTwoIntermediateRepresentative k) σ τ κ]
  exact degreeTwo_representative_uniform_bound hn a ha η hη k

theorem degreeTwo_fourClass_singleton_quotient_bound {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (η : ℝ) (hη : 0 < η) (p : Setoid (Fin 4 × Fin 2))
    (hp : Fintype.card (Quotient p) = 4)
    (r0 : Fin 4) (j0 : Fin 2)
    (hsingle : ∀ r j, Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
      r = r0 ∧ j = j0) :
    ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
      |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
        rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
          (fun j => v (Quotient.mk p (r,j)))| ≤
    ((8+2/η)/n)*(∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) +
    (2*η)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) := by
  classical
  by_cases hinj : ∀ r : Fin 4, Function.Injective (fun j : Fin 2 => Quotient.mk p (r,j))
  · let q : Quotient p ≃ Fin 4 := (Fintype.equivFin _).trans (finCongr hp)
    let s : Fin 4 → Fin 2 → Fin 4 := fun r j => q (Quotient.mk p (r,j))
    have hs : ∀ l : Fin 4, ∃ r j, s r j = l := by
      intro l
      obtain ⟨⟨r,j⟩,h⟩ := Quotient.mk_surjective (q.symm l)
      exact ⟨r,j,by dsimp [s]; rw [h]; exact q.apply_symm_apply l⟩
    let E : (Quotient p ↪ Fin n) ≃ (Fin 4 ↪ Fin n) :=
      { toFun := fun u => ⟨fun l => u (q.symm l),u.injective.comp q.symm.injective⟩
        invFun := fun u => ⟨fun l => u (q l),u.injective.comp q.injective⟩
        left_inv := by intro u; ext l; simp
        right_inv := by intro u; ext l; simp }
    have heq :
        (∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
          rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
            (fun j => v (Quotient.mk p (r,j)))) =
        ∑ u : Fin 4 ↪ Fin n, ∑ v : Fin 4 ↪ Fin n, ∏ r : Fin 4,
          rawCoefficient a (fun j => u (s r j)) (fun j => v (s r j)) := by
      apply Fintype.sum_equiv E
      intro u
      apply Fintype.sum_equiv E
      intro v
      dsimp [E,s]
      simp only [q.symm_apply_apply]
    rw [heq,hp]
    exact degreeTwo_fourLabel_singleton_pattern_bound hn a ha η hη s
      (fun r => q.injective.comp (hinj r)) hs r0 j0
      (fun r j h => hsingle r j (q.injective h))
  · push Not at hinj
    obtain ⟨r,hr⟩ := hinj
    have hz (u v : Quotient p ↪ Fin n) :
        (∏ t : Fin 4, rawCoefficient a (fun j => u (Quotient.mk p (t,j)))
          (fun j => v (Quotient.mk p (t,j)))) = 0 := by
      apply prod_eq_zero (mem_univ r)
      have hbad : ¬Function.Injective (fun j : Fin 2 => u (Quotient.mk p (r,j))) := by
        intro h
        exact hr (fun x y hxy => h (congrArg u hxy))
      simp [rawCoefficient,hbad]
    simp_rw [hz]
    simp only [sum_const_zero,abs_zero,mul_zero]
    positivity

theorem degreeTwo_fourClass_singleton_sum_bound {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (η : ℝ) (hη : 0 < η) [Fintype (Setoid (Fin 4 × Fin 2))] :
    (∑ p ∈ (univ : Finset (Setoid (Fin 4 × Fin 2))).filter
      (fun p => Fintype.card (Quotient p) = 4 ∧
        ∃ r0 j0, ∀ r j, Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
          r = r0 ∧ j = j0),
      ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
        |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
          rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
            (fun j => v (Quotient.mk p (r,j)))|) ≤
    (8:ℝ)^8 * (
      ((8+2/η)/n)*(∑ c ∈ pairConfigNoSingleton 2 n,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) +
      (2*η)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)) := by
  classical
  let P := (univ : Finset (Setoid (Fin 4 × Fin 2))).filter
    (fun p => Fintype.card (Quotient p) = 4 ∧
      ∃ r0 j0, ∀ r j, Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
        r = r0 ∧ j = j0)
  let B := ((8+2/η)/n)*(∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) +
    (2*η)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcard : (P.card:ℝ) ≤ (8:ℝ)^8 := by
    have h := (card_le_univ P).trans (card_setoid_le (ι := Fin 4 × Fin 2))
    simp only [Fintype.card_prod,Fintype.card_fin] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ _p ∈ P, B := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h4,r0,j0,hs⟩ := (mem_filter.mp hp).2
      exact degreeTwo_fourClass_singleton_quotient_bound hn a ha η hη p h4 r0 j0 hs
    _ = (P.card:ℝ)*B := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (8:ℝ)^8*B := mul_le_mul_of_nonneg_right hcard hB

theorem degreeTwo_threeClass_singleton_quotient_bound {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (p : Setoid (Fin 4 × Fin 2))
    (hp : Fintype.card (Quotient p) = 3)
    (r0 : Fin 4) (j0 : Fin 2)
    (hsingle : ∀ r j, Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
      r = r0 ∧ j = j0) :
    ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
      |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
        rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
          (fun j => v (Quotient.mk p (r,j)))| ≤
    2 * (∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) / n := by
  classical
  by_cases hinj : ∀ r : Fin 4, Function.Injective (fun j : Fin 2 => Quotient.mk p (r,j))
  · let q : Quotient p ≃ Fin 3 := (Fintype.equivFin _).trans (finCongr hp)
    let s : Fin 4 → Fin 2 → Fin 3 := fun r j => q (Quotient.mk p (r,j))
    let E : (Quotient p ↪ Fin n) ≃ (Fin 3 ↪ Fin n) :=
      { toFun := fun u => ⟨fun l => u (q.symm l),u.injective.comp q.symm.injective⟩
        invFun := fun u => ⟨fun l => u (q l),u.injective.comp q.injective⟩
        left_inv := by intro u; ext l; simp
        right_inv := by intro u; ext l; simp }
    have heq :
        (∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
          rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
            (fun j => v (Quotient.mk p (r,j)))) =
        ∑ u : Fin 3 ↪ Fin n, ∑ v : Fin 3 ↪ Fin n, ∏ r : Fin 4,
          rawCoefficient a (fun j => u (s r j)) (fun j => v (s r j)) := by
      apply Fintype.sum_equiv E
      intro u
      apply Fintype.sum_equiv E
      intro v
      dsimp [E,s]
      simp only [q.symm_apply_apply]
    rw [heq,hp]
    apply minimal_singleton_pattern_contribution_le (by omega) (by norm_num; omega)
      a ha s (fun r => q.injective.comp (hinj r)) (s r0 j0) r0 j0
    intro r j
    constructor
    · intro h
      exact hsingle r j (q.injective h)
    · rintro ⟨rfl,rfl⟩
      rfl
  · push Not at hinj
    obtain ⟨r,hr⟩ := hinj
    have hz (u v : Quotient p ↪ Fin n) :
        (∏ t : Fin 4, rawCoefficient a (fun j => u (Quotient.mk p (t,j)))
          (fun j => v (Quotient.mk p (t,j)))) = 0 := by
      apply prod_eq_zero (mem_univ r)
      have hbad : ¬Function.Injective (fun j : Fin 2 => u (Quotient.mk p (r,j))) := by
        intro h
        exact hr (fun x y hxy => h (congrArg u hxy))
      simp [rawCoefficient,hbad]
    simp_rw [hz]
    simp only [sum_const_zero,abs_zero,mul_zero]
    positivity

theorem degreeTwo_threeClass_singleton_sum_bound {n : ℕ} (hn : 32 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    [Fintype (Setoid (Fin 4 × Fin 2))] :
    (∑ p ∈ (univ : Finset (Setoid (Fin 4 × Fin 2))).filter
      (fun p => Fintype.card (Quotient p) = 3 ∧
        ∃ r0 j0, ∀ r j, Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
          r = r0 ∧ j = j0),
      ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
        |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
          rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
            (fun j => v (Quotient.mk p (r,j)))|) ≤
    (8:ℝ)^8 * (
      2 * (∑ c ∈ pairConfigNoSingleton 2 n,
        ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) / n) := by
  classical
  let P := (univ : Finset (Setoid (Fin 4 × Fin 2))).filter
    (fun p => Fintype.card (Quotient p) = 3 ∧
      ∃ r0 j0, ∀ r j, Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
        r = r0 ∧ j = j0)
  let B := 2 * (∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) / n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcard : (P.card:ℝ) ≤ (8:ℝ)^8 := by
    have h := (card_le_univ P).trans (card_setoid_le (ι := Fin 4 × Fin 2))
    simp only [Fintype.card_prod,Fintype.card_fin] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ _p ∈ P, B := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h4,r0,j0,hs⟩ := (mem_filter.mp hp).2
      exact degreeTwo_threeClass_singleton_quotient_bound hn a ha p h4 r0 j0 hs
    _ = (P.card:ℝ)*B := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (8:ℝ)^8*B := mul_le_mul_of_nonneg_right hcard hB

theorem degreeTwo_smallClass_singleton_quotient_zero {n : ℕ}
    (a : CoefficientArray 2 n) (p : Setoid (Fin 4 × Fin 2))
    (hp : Fintype.card (Quotient p) ≤ 2)
    (r0 : Fin 4) (j0 : Fin 2)
    (hsingle : ∀ r j, Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
      r = r0 ∧ j = j0) :
    (∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
      rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
        (fun j => v (Quotient.mk p (r,j)))) = 0 := by
  classical
  obtain ⟨r,hr⟩ := exists_ne r0
  have havoid (j : Fin 2) : Quotient.mk p (r,j) ≠ Quotient.mk p (r0,j0) := by
    intro h
    exact hr (hsingle r j h).1
  have heq : Quotient.mk p (r,0) = Quotient.mk p (r,1) := by
    by_contra h
    have hc := card_le_univ ({Quotient.mk p (r0,j0),Quotient.mk p (r,0),
      Quotient.mk p (r,1)} : Finset (Quotient p))
    have h01 := havoid 0
    have h11 := havoid 1
    simp [h,Ne.symm h01,Ne.symm h11] at hc
    omega
  apply sum_eq_zero
  intro u _
  apply sum_eq_zero
  intro v _
  apply prod_eq_zero (mem_univ r)
  have hbad : ¬Function.Injective (fun j : Fin 2 => u (Quotient.mk p (r,j))) := by
    intro h
    have hh := h (congrArg u heq)
    exact (by decide : (0:Fin 2) ≠ 1) hh
  simp [rawCoefficient,hbad]

/-- All singleton quotient patterns in degree two together: for `n ≥ 128` and any `η > 0`, their
factorial-weighted contributions are bounded by explicit multiples of `H/n` plus a multiple of
`η` times the incompatible part of `H`, where `H` is the no-singleton configuration sum. -/
theorem degreeTwo_singleton_sum_bound {n : ℕ} (hn : 128 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (η : ℝ) (hη : 0 < η) [Fintype (Setoid (Fin 4 × Fin 2))] :
    (∑ p ∈ (univ : Finset (Setoid (Fin 4 × Fin 2))).filter (fun p : Setoid (Fin 4 × Fin 2) => ∃ r0 j0, ∀ r j,
      Quotient.mk p (r,j) = Quotient.mk p (r0,j0) → r = r0 ∧ j = j0), (fun p : Setoid (Fin 4 × Fin 2) =>
      ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
      |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
        rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
          (fun j => v (Quotient.mk p (r,j)))|) p) ≤
      (8:ℝ)^8 * (2*(∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)/n) +
      (8:ℝ)^8 * (((8+2/η)/n)*(∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)+(2*η)*(∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)) +
      (8:ℝ)^8 * 2^65 * ((∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)/n) := by
  classical
  let S := (fun p : Setoid (Fin 4 × Fin 2) => ∃ r0 j0, ∀ r j,
      Quotient.mk p (r,j) = Quotient.mk p (r0,j0) → r = r0 ∧ j = j0)
  let W := (fun p : Setoid (Fin 4 × Fin 2) =>
      ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
      |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
        rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
          (fun j => v (Quotient.mk p (r,j)))|)
  let H := (∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)
  let J := (∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c),
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)
  have hsplit :
      (∑ p ∈ univ.filter S, W p) =
      (∑ p ∈ univ.filter (fun p => Fintype.card (Quotient p) = 3 ∧ S p), W p) +
      (∑ p ∈ univ.filter (fun p => Fintype.card (Quotient p) = 4 ∧ S p), W p) +
      (∑ p ∈ univ.filter (fun p => 5 ≤ Fintype.card (Quotient p) ∧ S p), W p) := by
    simp only [sum_filter]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hs : S p
    · by_cases h3 : Fintype.card (Quotient p) = 3
      · simp [hs,h3]
      · by_cases h4 : Fintype.card (Quotient p) = 4
        · simp [hs,h4]
        · by_cases h5 : 5 ≤ Fintype.card (Quotient p)
          · simp [hs,h3,h4,h5]
          · obtain ⟨r0,j0,hsi⟩ := hs
            have hz := degreeTwo_smallClass_singleton_quotient_zero a p
              (by omega) r0 j0 hsi
            have hW : W p = 0 := by dsimp only [W]; rw [hz,abs_zero,mul_zero]
            simp [h3,h4,h5,hW]
    · simp [hs]
  have h3 := degreeTwo_threeClass_singleton_sum_bound (by omega : 32 ≤ n) a ha
  have h4 := degreeTwo_fourClass_singleton_sum_bound (by omega : 32 ≤ n) a ha η hη
  have hh := highSupport_pattern_sum_le_noSingleton (k := 1) (by norm_num; omega) a ha
  have hsub :
      (∑ p ∈ univ.filter (fun p => 5 ≤ Fintype.card (Quotient p) ∧ S p), W p) ≤
      ∑ p ∈ univ.filter (fun p => 5 ≤ Fintype.card (Quotient p)), W p := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ p,(mem_filter.mp hp).2.1⟩
    · intro p _ _
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)
  change (∑ p ∈ univ.filter S, W p) ≤ _
  rw [hsplit]
  exact add_le_add (add_le_add h3 h4) (hsub.trans hh)

theorem compatible_noSingleton_iff_no_source_singleton {d n : ℕ}
    (c : PairConfig d n) (hc : pairConfigCompatible c) :
    c ∈ pairConfigNoSingleton d n ↔
      ¬∃ r0 j0, ∀ r j, pairConfigSource c (r,j) = pairConfigSource c (r0,j0) →
        r = r0 ∧ j = j0 := by
  classical
  have hcoord (x y : Fin 4 × Fin d) :
      pairConfigCoord c x = pairConfigCoord c y ↔
      pairConfigSource c x = pairConfigSource c y := by
    constructor
    · intro h
      exact congrArg Prod.fst (finProdFinEquiv.injective h)
    · intro h
      exact congrArg finProdFinEquiv (Prod.ext h ((hc x y).mp h))
  rw [mem_pairConfigNoSingleton]
  constructor
  · intro h ⟨r0,j0,hs⟩
    have hf : (univ.filter (fun z : Fin 4 × Fin d => pairConfigCoord c z = pairConfigCoord c (r0,j0))) =
        {(r0,j0)} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro hz
        exact Prod.ext (hs z.1 z.2 ((hcoord _ _).mp hz)).1
          (hs z.1 z.2 ((hcoord _ _).mp hz)).2
      · intro hz
        rw [hz]
    apply h (pairConfigCoord c (r0,j0))
    change ((univ.filter (fun z : Fin 4 × Fin d => pairConfigCoord c z = pairConfigCoord c (r0,j0)))).card = 1
    rw [hf,card_singleton]
  · intro hs q hq
    obtain ⟨z,hz⟩ := card_eq_one.mp hq
    have hmem : pairConfigCoord c z = q := by
      have h : z ∈ ((univ.filter (fun x : Fin 4 × Fin d => pairConfigCoord c x = q))) := by
        rw [hz]
        exact mem_singleton_self _
      exact (mem_filter.mp h).2
    apply hs
    refine ⟨z.1,z.2,?_⟩
    intro r j h
    have he : pairConfigCoord c (r,j) = q := ((hcoord _ _).mpr h).trans hmem
    have hm : (r,j) ∈ ((univ.filter (fun x : Fin 4 × Fin d => pairConfigCoord c x = q))) :=
      mem_filter.mpr ⟨mem_univ _,he⟩
    rw [hz,mem_singleton] at hm
    exact ⟨congrArg Prod.fst hm,congrArg Prod.snd hm⟩

/-- The signed sum over quotient patterns with no singleton class equals the signed sum over
compatible no-singleton configurations, both with exact factorial weights. -/
theorem nonsingleton_pattern_sum_eq_compatible {d n : ℕ}
    (a : CoefficientArray d n) [Fintype (Setoid (Fin 4 × Fin d))] :
    (∑ p ∈ (univ : Finset (Setoid (Fin 4 × Fin d))).filter
      (fun p => ¬∃ r0 j0, ∀ r j,
        Quotient.mk p (r,j) = Quotient.mk p (r0,j0) → r = r0 ∧ j = j0),
      ((Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n) *
      ∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
        rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
          (fun j => v (Quotient.mk p (r,j)))) =
    ∑ c ∈ (pairConfigNoSingleton d n).filter pairConfigCompatible,
      ((Nat.factorial (n- #(pairConfigSupport c)):ℝ)/Nat.factorial n) *
        ∏ r : Fin 4, a (c r).1 (c r).2 := by
  classical
  let NS (x : (Fin 4 × Fin d) → Fin n) :=
    ¬∃ r0 j0, ∀ r j, x (r,j) = x (r0,j0) → r = r0 ∧ j = j0
  let w (m : ℕ) : ℝ := (Nat.factorial (n-m):ℝ)/Nat.factorial n
  let F (x y : (Fin 4 × Fin d) → Fin n) :=
    ∏ r : Fin 4, rawCoefficient a (fun j => x (r,j)) (fun j => y (r,j))
  have hconfig :
      (∑ c ∈ (pairConfigNoSingleton d n).filter pairConfigCompatible,
        w #(pairConfigSupport c) * ∏ r : Fin 4, a (c r).1 (c r).2) =
      ∑ c : PairConfig d n, (∏ r : Fin 4, a (c r).1 (c r).2) *
        (if Setoid.ker (pairConfigSource c) = Setoid.ker (pairConfigTarget c) ∧
          NS (pairConfigSource c) then w (Nat.card (Set.range (pairConfigSource c))) else 0) := by
    simp only [pairConfigNoSingleton,sum_filter]
    apply sum_congr rfl
    intro c _
    have hk : Setoid.ker (pairConfigSource c) = Setoid.ker (pairConfigTarget c) ↔
        pairConfigCompatible c := by
      constructor
      · intro h i j
        exact Iff.of_eq (congrArg (fun p : Setoid (Fin 4 × Fin d) => p.r i j) h)
      · intro h
        exact Setoid.ext h
    by_cases hc : pairConfigCompatible c
    · have hNS := compatible_noSingleton_iff_no_source_singleton c hc
      change c ∈ pairConfigNoSingleton d n ↔ NS (pairConfigSource c) at hNS
      have hn := mem_pairConfigNoSingleton (c := c)
      rw [card_pairConfigSourceRange_eq_support c hc]
      by_cases hm : c ∈ pairConfigNoSingleton d n
      · simp [hc,hk,(hn.mp hm),(hNS.mp hm),mul_comm]
      · have hn' : ¬∀ q, pairConfigMult c q ≠ 1 := fun h => hm (hn.mpr h)
        have hs' : ¬ NS (pairConfigSource c) := fun h => hm (hNS.mpr h)
        simp [hc,hk,hn',hs']
    · simp [hc,hk]
  have hraw := sum_pairConfig_eq_raw_slot_sum a
    (fun x y => if Setoid.ker x = Setoid.ker y ∧ NS x then w (Nat.card (Set.range x)) else 0)
  have hreorder :
      (∑ x : (Fin 4 × Fin d) → Fin n, ∑ y : (Fin 4 × Fin d) → Fin n,
        F x y * (if Setoid.ker x = Setoid.ker y ∧ NS x then
          w (Nat.card (Set.range x)) else 0)) =
      ∑ x : (Fin 4 × Fin d) → Fin n, ∑ y : (Fin 4 × Fin d) → Fin n,
        if Setoid.ker x = Setoid.ker y then
          w (Nat.card (Set.range x)) * (if NS x then F x y else 0) else 0 := by
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases hk : Setoid.ker x = Setoid.ker y <;>
      by_cases hs : NS x <;> simp [hk,hs,mul_comm]
  have hkernel := sum_common_kernel_weighted_eq w
    (fun x y : (Fin 4 × Fin d) → Fin n => if NS x then F x y else 0)
  symm
  apply hconfig.trans
  apply hraw.trans
  apply hreorder.trans
  refine Eq.trans ?_ (hkernel.trans ?_)
  · congr 1
    · ext x
      simp
    · funext x
      congr 1
      · ext y
        simp
  · rw [sum_filter]
    apply sum_congr rfl
    intro p _
    have hNS (u : Quotient p ↪ Fin n) :
        NS (fun i => u (Quotient.mk p i)) ↔
        ¬∃ r0 j0, ∀ r j, Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
          r = r0 ∧ j = j0 := by
      simp only [NS,u.injective.eq_iff]
    simp_rw [hNS]
    by_cases hp : ¬∃ r0 j0, ∀ r j, Quotient.mk p (r,j) = Quotient.mk p (r0,j0) →
      r = r0 ∧ j = j0
    · simp only [hp]
      rfl
    · simp only [hp,ite_false,sum_const_zero,mul_zero]

theorem compatible_noSingleton_sum_le_compatible_mass {d n : ℕ} (hn : 0 < n)
    (hsize : 32*d^2 ≤ n) (a : CoefficientArray d n) :
    |∑ c ∈ (pairConfigNoSingleton d n).filter pairConfigCompatible,
      ((Nat.factorial (n- #(pairConfigSupport c)) : ℝ)/Nat.factorial n) *
        ∏ r : Fin 4, a (c r).1 (c r).2| ≤
    (1+32*(d:ℝ)^2/n) * ∑ c ∈ (pairConfigNoSingleton d n).filter pairConfigCompatible,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let P := (pairConfigNoSingleton d n).filter pairConfigCompatible
  let B : ℝ := 1+32*(d:ℝ)^2/n
  let w := fun c : PairConfig d n =>
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hpoint (c : PairConfig d n) :
      |((Nat.factorial (n- #(pairConfigSupport c)) : ℝ)/Nat.factorial n) *
        ∏ r : Fin 4, a (c r).1 (c r).2| ≤ B*w c := by
    let m := #(pairConfigSupport c)
    have hm : m ≤ 4*d := card_pairConfigSupport_le c
    have hm2 : 2*m^2 ≤ n := by nlinarith
    have hmR : (m:ℝ) ≤ 4*(d:ℝ) := by exact_mod_cast hm
    have hratio := factorialRatio_mul_pow_le_one_add hn hm2
    have hb : 1+2*(m:ℝ)^2/n ≤ B := by
      dsimp [B]
      have hsq : 2*(m:ℝ)^2 ≤ 32*(d:ℝ)^2 := by
        nlinarith [(show (0:ℝ) ≤ m by positivity), (show (0:ℝ) ≤ d by positivity)]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hsq (le_of_lt hnR))
    have hweight : (Nat.factorial (n-m):ℝ)/Nat.factorial n ≤ B*((n:ℝ)^m)⁻¹ := by
      have h := mul_le_mul_of_nonneg_right (hratio.trans hb)
        (le_of_lt (inv_pos.mpr (pow_pos hnR m)))
      simp only [mul_assoc, mul_inv_cancel₀ (ne_of_gt (pow_pos hnR m)), mul_one] at h
      exact h
    rw [abs_mul, abs_of_nonneg (by positivity :
      (0:ℝ) ≤ (Nat.factorial (n- #(pairConfigSupport c)):ℝ)/Nat.factorial n),
      Finset.abs_prod]
    calc
      _ ≤ (B*((n:ℝ)^m)⁻¹) * ∏ r : Fin 4, |a (c r).1 (c r).2| :=
        mul_le_mul_of_nonneg_right hweight (by positivity)
      _ = B*w c := by dsimp [w,m]; ring
  calc
    _ ≤ ∑ c ∈ P, |((Nat.factorial (n- #(pairConfigSupport c)) : ℝ)/Nat.factorial n) *
        ∏ r : Fin 4, a (c r).1 (c r).2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ P, B*w c := sum_le_sum (fun c _ => hpoint c)
    _ = B*∑ c ∈ P, w c := by rw [mul_sum]
    _ = _ := rfl

/-- The degree-two upper half of Claim 6.10 for `n ≥ 128`, with constant `2^91`. -/
theorem degreeTwo_permFourthMoment_large_comparison {n : ℕ} (hn : 128 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    [Fintype (Setoid (Fin 4 × Fin 2))] :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) /
      (Fintype.card (Equiv.Perm (Fin n)):ℝ) ≤
    (1+(2:ℝ)^91/n) * ∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let w (c : PairConfig 2 n) :=
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let H := ∑ c ∈ pairConfigNoSingleton 2 n, w c
  let G := ∑ c ∈ (pairConfigNoSingleton 2 n).filter pairConfigCompatible, w c
  let J := ∑ c ∈ (pairConfigNoSingleton 2 n).filter (fun c => ¬pairConfigCompatible c), w c
  let N : ℝ := 8^8
  let η : ℝ := 1/(8*N)
  let E : ℝ := N*(10+2/η)+N*2^65
  let S (p : Setoid (Fin 4 × Fin 2)) :=
    ∃ r0 j0, ∀ r j, Quotient.mk p (r,j) = Quotient.mk p (r0,j0) → r = r0 ∧ j = j0
  let X (p : Setoid (Fin 4 × Fin 2)) :=
    ∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
      rawCoefficient a (fun j => u (Quotient.mk p (r,j)))
        (fun j => v (Quotient.mk p (r,j)))
  let t (p : Setoid (Fin 4 × Fin 2)) : ℝ :=
    (Nat.factorial (n-Fintype.card (Quotient p)):ℝ)/Nat.factorial n
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hη : 0 < η := by norm_num [η,N]
  have hH : 0 ≤ H := by dsimp [H,w]; positivity
  have hJ : 0 ≤ J := by dsimp [J,w]; positivity
  have hsum : G+J=H :=
    sum_filter_add_sum_filter_not (pairConfigNoSingleton 2 n) pairConfigCompatible w
  have hGH : G ≤ H := by linarith only [hsum,hJ]
  have hsingle :
      (∑ p ∈ univ.filter S, t p * X p) ≤ E/n*H+J/4 := by
    have hb := degreeTwo_singleton_sum_bound hn a ha η hη
    have hfirst :
        (∑ p ∈ univ.filter S, t p * X p) ≤
        ∑ p ∈ univ.filter S, t p * |X p| := by
      apply sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by dsimp [t]; positivity)
    apply (hfirst.trans hb).trans
    have heq :
        N*(2*H/n)+N*(((8+2/η)/n)*H+(2*η)*J)+N*2^65*(H/n) =
        E/n*H+J/4 := by
      dsimp [E,η,N]
      norm_num
      ring
    exact le_of_eq heq
  have hnon :
      (∑ p ∈ univ.filter (fun p => ¬S p), t p * X p) ≤ (1+128/n)*G := by
    have heq := nonsingleton_pattern_sum_eq_compatible a
    change (∑ p ∈ univ.filter (fun p => ¬S p), t p * X p) = _ at heq
    rw [heq]
    apply (le_abs_self _).trans
    have hb := compatible_noSingleton_sum_le_compatible_mass
      (by omega : 0 < n) (by norm_num; omega : 32*2^2 ≤ n) a
    norm_num only [Nat.cast_ofNat,show (32:ℝ)*2^2=128 by norm_num] at hb
    exact hb
  have hmain :
      (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)):ℝ) ≤ E/n*H+J/4+(1+128/n)*G := by
    rw [permFourthMoment_eq_pattern_sum]
    change (∑ p, t p * X p) ≤ _
    rw [← sum_filter_add_sum_filter_not univ S (fun p => t p * X p)]
    exact add_le_add hsingle hnon
  have hcoeff : E+128 ≤ (2:ℝ)^91 := by norm_num [E,η,N]
  have herror : (128/(n:ℝ))*G ≤ (128/(n:ℝ))*H :=
    mul_le_mul_of_nonneg_left hGH (by positivity)
  calc
    _ ≤ E/n*H+J/4+(1+128/n)*G := hmain
    _ ≤ (1+(E+128)/n)*H := by
      have hident : (1+(E+128)/n)*H =
          E/n*H+(128/n)*H+G+J := by rw [← hsum]; ring
      rw [hident]
      nlinarith only [herror,hJ]
    _ ≤ (1+(2:ℝ)^91/n)*H := by
      apply mul_le_mul_of_nonneg_right _ hH
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hcoeff (le_of_lt hnR))

/-- The upper half of Claim 6.10 in degree two: for a normalized degree-two coefficient array and
`n ≥ 3`, the permutation fourth moment is at most `(1 + 2^106/n)` times the no-singleton
configuration sum.  The range `n ≤ 128` is covered by a finite-range estimate. -/
theorem degreeTwo_permFourthMoment_comparison {n : ℕ} (hn : 3 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedArray 2 a) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) /
      (Fintype.card (Equiv.Perm (Fin n)):ℝ) ≤
    (1+(2:ℝ)^106/n) * ∑ c ∈ pairConfigNoSingleton 2 n,
      ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let H := ∑ c ∈ pairConfigNoSingleton 2 n,
    ((n:ℝ)^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hnR : (0:ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hsmall : n ≤ 128
  · apply (permFourthMoment_le_noSingleton_sum_finiteRange (by omega) hsmall a).trans
    apply mul_le_mul_of_nonneg_right _ hH
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right (by norm_num : (128:ℝ)^(7*2+1) ≤ 2^106) hnR
  · let : Finite (Setoid (Fin 4 × Fin 2)) :=
      Finite.of_injective (fun p : Setoid (Fin 4 × Fin 2) => p.r)
        (fun p q h => Setoid.ext (fun i j => Iff.of_eq (congrFun (congrFun h i) j)))
    let : Fintype (Setoid (Fin 4 × Fin 2)) := Fintype.ofFinite _
    apply (degreeTwo_permFourthMoment_large_comparison (by omega) a ha).trans
    apply mul_le_mul_of_nonneg_right _ hH
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right (by norm_num : (2:ℝ)^91 ≤ 2^106) hnR

end AnalyticContraction
end
end Slice.SymmetricGroup
