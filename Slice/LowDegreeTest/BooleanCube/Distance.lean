import Slice.LowDegreeTest.Section4.Proposition41

/-!
# Distance of Boolean-cube polynomials

Splitting a polynomial on `{0,1}^(n+1)` along the last coordinate, this file proves the
Schwartz–Zippel-type bound on the Boolean cube: a nonzero polynomial of degree at most `d ≥ 1`
is nonzero on at least `2^(n-d)` points (`cube_nonzero_support_card_ge`). Hence two degree-`d`
polynomials that disagree on fewer than `2^(n-d)` points are equal
(`cube_eq_of_disagreement_card_lt`). It also defines the normalized distance
`cubeDegreeDistance` of a function from degree-`d` polynomials.
-/

namespace Slice.LowDegreeTest
-- Classical decidability is used for predicates in this file.
open scoped Classical

/-- Extend a cube point by a last coordinate equal to `false`. -/
def cubeFalseExtension {n : ℕ} (b : BooleanCube n) : BooleanCube (n + 1) :=
  Fin.lastCases false b

/-- Extend a cube point by a last coordinate equal to `true`. -/
def cubeTrueExtension {n : ℕ} (b : BooleanCube n) : BooleanCube (n + 1) :=
  Fin.lastCases true b

/-- Reindex a term on `Fin (n+1)` to `Fin n`, dropping the last variable from its support. -/
noncomputable def cubeDropTerm {n : ℕ} {G : Type*} (t : G × Finset (Fin (n + 1))) :
    G × Finset (Fin n) :=
  (t.1, dropNoLastFinset t.2)

/-- The terms of `p` not involving the last variable: the restriction of `p` to
`x_{last} = false`, as a polynomial on `Fin n`. -/
noncomputable def cubeFalsePolynomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) : GroupPolynomial (Fin n) G :=
  ⟨p.terms.filterMap (fun t =>
    if Fin.last n ∉ t.2 then some (cubeDropTerm t) else none)⟩

/-- The terms of `p` involving the last variable, with that variable removed: writing
`p = p₀ + x_{last} p₁`, this is `p₁`. -/
noncomputable def cubeDifferencePolynomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) : GroupPolynomial (Fin n) G :=
  ⟨p.terms.filterMap (fun t =>
    if Fin.last n ∈ t.2 then some (cubeDropTerm t) else none)⟩

/-- The restriction of `p` to `x_{last} = true`, as the sum `p₀ + p₁` of
`cubeFalsePolynomial p` and `cubeDifferencePolynomial p`. -/
noncomputable def cubeTruePolynomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) : GroupPolynomial (Fin n) G :=
  groupPolynomialAdd (cubeFalsePolynomial p) (cubeDifferencePolynomial p)

lemma monomialEval_cubeDropTerm_false
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (S : Finset (Fin (n + 1)))
    (hS : Fin.last n ∉ S) (b : BooleanCube n) :
    GroupPolynomial.monomialEval (fun b k => b k) c
        (dropNoLastFinset S) b =
      GroupPolynomial.monomialEval (fun b k => b k) c S
        (cubeFalseExtension b) := by
  unfold GroupPolynomial.monomialEval
  have hiff :
      (∀ i ∈ dropNoLastFinset S, b i = true) ↔
        ∀ i ∈ S, cubeFalseExtension b i = true := by
    constructor
    · intro h i hi
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi
        have hiLast : Fin.last n ∈ S := by
          simpa using hi
        exact (hS hiLast).elim
      · intro hi
        have hiCast : j.castSucc ∈ S := by
          simpa using hi
        have hi' : j ∈ dropNoLastFinset S := by
          simpa [dropNoLastFinset] using hiCast
        simpa [cubeFalseExtension] using h j hi'
    · intro h i hi
      have hi' : i.castSucc ∈ S := by
        simpa [dropNoLastFinset] using hi
      simpa [cubeFalseExtension] using h _ hi'
  by_cases hleft : ∀ i ∈ dropNoLastFinset S, b i = true
  · rw [ite_eq_left hleft, ite_eq_left (hiff.mp hleft)]
  · rw [ite_eq_right hleft, ite_eq_right (fun h => hleft (hiff.mpr h))]

lemma monomialEval_cubeDropTerm_true
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (S : Finset (Fin (n + 1)))
    (b : BooleanCube n) :
    GroupPolynomial.monomialEval (fun b k => b k) c
        (dropNoLastFinset S) b =
      GroupPolynomial.monomialEval (fun b k => b k) c S
        (cubeTrueExtension b) := by
  unfold GroupPolynomial.monomialEval
  have hiff :
      (∀ i ∈ dropNoLastFinset S, b i = true) ↔
        ∀ i ∈ S, cubeTrueExtension b i = true := by
    constructor
    · intro h i hi
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi
        simp [cubeTrueExtension]
      · intro hi
        have hiCast : j.castSucc ∈ S := by
          simpa using hi
        have hi' : j ∈ dropNoLastFinset S := by
          simpa [dropNoLastFinset] using hiCast
        simpa [cubeTrueExtension] using h j hi'
    · intro h i hi
      have hi' : i.castSucc ∈ S := by
        simpa [dropNoLastFinset] using hi
      simpa [cubeTrueExtension] using h _ hi'
  by_cases hleft : ∀ i ∈ dropNoLastFinset S, b i = true
  · rw [ite_eq_left hleft, ite_eq_left (hiff.mp hleft)]
  · rw [ite_eq_right hleft, ite_eq_right (fun h => hleft (hiff.mpr h))]

lemma monomialEval_cubeFalseExtension_of_mem
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (S : Finset (Fin (n + 1)))
    (hS : Fin.last n ∈ S) (b : BooleanCube n) :
    GroupPolynomial.monomialEval (fun b k => b k) c S
        (cubeFalseExtension b) = 0 := by
  classical
  unfold GroupPolynomial.monomialEval
  rw [ite_eq_right]
  intro h
  have hlast := h (Fin.last n) hS
  simp [cubeFalseExtension] at hlast

lemma monomialEval_cubeTrueExtension_of_not_mem
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (S : Finset (Fin (n + 1)))
    (hS : Fin.last n ∉ S) (b : BooleanCube n) :
    GroupPolynomial.monomialEval (fun b k => b k) c S
        (cubeTrueExtension b) =
      GroupPolynomial.monomialEval (fun b k => b k) c
        (dropNoLastFinset S) b := by
  classical
  unfold GroupPolynomial.monomialEval
  have hiff :
      (∀ i ∈ S, cubeTrueExtension b i = true) ↔
        ∀ i ∈ dropNoLastFinset S, b i = true := by
    constructor
    · intro h i hi
      have hiCast : i.castSucc ∈ S := by
        simpa [dropNoLastFinset] using hi
      simpa [cubeTrueExtension] using h _ hiCast
    · intro h i hi
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi
        have hiLast : Fin.last n ∈ S := by simpa using hi
        exact (hS hiLast).elim
      · intro hi
        have hiCast : j.castSucc ∈ S := by simpa using hi
        have hj : j ∈ dropNoLastFinset S := by
          simpa [dropNoLastFinset] using hiCast
        simpa [cubeTrueExtension] using h j hj
  by_cases hleft : ∀ i ∈ dropNoLastFinset S, b i = true
  · rw [ite_eq_left hleft, ite_eq_left (hiff.mpr hleft)]
  · rw [ite_eq_right (fun h => hleft (hiff.mp h)), ite_eq_right hleft]

lemma eval_cubeFalsePolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (b : BooleanCube n) :
    GroupPolynomial.eval (cubeFalsePolynomial p) (fun b k => b k) b =
      GroupPolynomial.eval p (fun b k => b k) (cubeFalseExtension b) := by
  classical
  cases p with
  | mk terms =>
      induction terms with
      | nil => simp [cubeFalsePolynomial, GroupPolynomial.eval]
      | cons t ts ih =>
          by_cases hS : Fin.last n ∉ t.2
          · simp only [cubeFalsePolynomial, GroupPolynomial.eval, List.filterMap_cons,
              ite_eq_left hS, List.map_cons, List.sum_cons, cubeDropTerm]
            rw [monomialEval_cubeDropTerm_false t.1 t.2 hS b]
            have hihtail := ih
            simp only [cubeFalsePolynomial, GroupPolynomial.eval, cubeDropTerm] at hihtail
            rw [hihtail]
          · have hS' : Fin.last n ∈ t.2 := by simpa using hS
            simp only [cubeFalsePolynomial, GroupPolynomial.eval, List.filterMap_cons,
              ite_eq_right hS, List.map_cons, List.sum_cons, cubeDropTerm]
            rw [monomialEval_cubeFalseExtension_of_mem t.1 t.2 hS' b]
            have hihtail := ih
            simp only [cubeFalsePolynomial, GroupPolynomial.eval, cubeDropTerm] at hihtail
            simpa [cubeDropTerm] using hihtail

lemma eval_cubeDifferencePolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (b : BooleanCube n) :
    GroupPolynomial.eval (cubeDifferencePolynomial p) (fun b k => b k) b =
      GroupPolynomial.eval p (fun b k => b k) (cubeTrueExtension b) -
        GroupPolynomial.eval p (fun b k => b k) (cubeFalseExtension b) := by
  classical
  cases p with
  | mk terms =>
      induction terms with
      | nil => simp [cubeDifferencePolynomial, GroupPolynomial.eval]
      | cons t ts ih =>
          by_cases hS : Fin.last n ∈ t.2
          · simp only [cubeDifferencePolynomial, GroupPolynomial.eval, List.filterMap_cons,
              ite_eq_left hS, List.map_cons, List.sum_cons, cubeDropTerm]
            rw [monomialEval_cubeDropTerm_true t.1 t.2 b,
              monomialEval_cubeFalseExtension_of_mem t.1 t.2 hS b]
            have hihtail := ih
            simp only [cubeDifferencePolynomial, GroupPolynomial.eval, cubeDropTerm] at hihtail
            rw [hihtail]
            abel
          · have hS' : Fin.last n ∉ t.2 := by simpa using hS
            simp only [cubeDifferencePolynomial, GroupPolynomial.eval, List.filterMap_cons,
              ite_eq_right hS, List.map_cons, List.sum_cons, cubeDropTerm]
            rw [monomialEval_cubeTrueExtension_of_not_mem t.1 t.2 hS' b,
              (monomialEval_cubeDropTerm_false t.1 t.2 hS' b).symm]
            have hihtail := ih
            simp only [cubeDifferencePolynomial, GroupPolynomial.eval, cubeDropTerm] at hihtail
            rw [hihtail]
            abel

lemma eval_groupPolynomialAdd_cube
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (Fin n) G) (b : BooleanCube n) :
    GroupPolynomial.eval (groupPolynomialAdd p q) (fun b k => b k) b =
      GroupPolynomial.eval p (fun b k => b k) b +
        GroupPolynomial.eval q (fun b k => b k) b := by
  simp [groupPolynomialAdd, GroupPolynomial.eval]

lemma eval_cubeTruePolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (b : BooleanCube n) :
    GroupPolynomial.eval (cubeTruePolynomial p) (fun b k => b k) b =
      GroupPolynomial.eval p (fun b k => b k) (cubeTrueExtension b) := by
  rw [cubeTruePolynomial, eval_groupPolynomialAdd_cube,
    eval_cubeFalsePolynomial, eval_cubeDifferencePolynomial]
  abel

lemma dropNoLastFinset_card_of_mem
    {n : ℕ} (S : Finset (Fin (n + 1))) (hS : Fin.last n ∈ S) :
    (dropNoLastFinset S).card = S.card - 1 := by
  classical
  have heq : dropNoLastFinset S = dropLastFinset S := by
    ext i
    simp [dropNoLastFinset, dropLastFinset]
  rw [heq]
  exact dropLastFinset_card S hS

lemma hasDegreeAtMost_cubeFalsePolynomial
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost d) :
    (cubeFalsePolynomial p).HasDegreeAtMost d := by
  classical
  intro t ht
  change t ∈ p.terms.filterMap (fun u =>
    if h : Fin.last n ∉ u.2 then some (cubeDropTerm u) else none) at ht
  rcases List.mem_filterMap.mp ht with ⟨u, hu, htu⟩
  split at htu
  · have htu' : cubeDropTerm u = t := by simpa using htu
    subst t
    calc
      (cubeDropTerm u).2.card = u.2.card := dropNoLastFinset_card u.2 ‹_›
      _ ≤ d := hp u hu
  · simp at htu

lemma hasDegreeAtMost_cubeDifferencePolynomial
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost d) :
    (cubeDifferencePolynomial p).HasDegreeAtMost (d - 1) := by
  classical
  intro t ht
  change t ∈ p.terms.filterMap (fun u =>
    if h : Fin.last n ∈ u.2 then some (cubeDropTerm u) else none) at ht
  rcases List.mem_filterMap.mp ht with ⟨u, hu, htu⟩
  split at htu
  · have htu' : cubeDropTerm u = t := by simpa using htu
    subst t
    have hcard := dropNoLastFinset_card_of_mem u.2 ‹_›
    have hdeg := hp u hu
    dsimp [cubeDropTerm]
    omega
  · simp at htu

lemma hasDegreeAtMost_cubeTruePolynomial
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost d) :
    (cubeTruePolynomial p).HasDegreeAtMost d := by
  have hdiff : (cubeDifferencePolynomial p).HasDegreeAtMost (d - 1) :=
    hasDegreeAtMost_cubeDifferencePolynomial p hp
  have hdiff' : (cubeDifferencePolynomial p).HasDegreeAtMost d := by
    intro t ht
    exact (hdiff t ht).trans (Nat.sub_le d 1)
  exact groupPolynomialAdd_hasDegreeAtMost _ _
    (hasDegreeAtMost_cubeFalsePolynomial p hp)
    hdiff'

/-- Forget the last coordinate of a cube point. -/
noncomputable def cubeRestriction {n : ℕ} (b : BooleanCube (n + 1)) :
    BooleanCube n :=
  fun i => b i.castSucc

lemma cubeFalseExtension_restriction {n : ℕ}
    (b : BooleanCube (n + 1)) (h : b (Fin.last n) = false) :
    cubeFalseExtension (cubeRestriction b) = b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [cubeFalseExtension] using h.symm
  · simp [cubeFalseExtension, cubeRestriction]

lemma cubeTrueExtension_restriction {n : ℕ}
    (b : BooleanCube (n + 1)) (h : b (Fin.last n) = true) :
    cubeTrueExtension (cubeRestriction b) = b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [cubeTrueExtension] using h.symm
  · simp [cubeTrueExtension, cubeRestriction]

lemma cubeFalseExtension_injective {n : ℕ} :
    Function.Injective (cubeFalseExtension : BooleanCube n → BooleanCube (n + 1)) := by
  intro b c h
  funext i
  have hi := congrFun h i.castSucc
  simpa [cubeFalseExtension] using hi

lemma cubeTrueExtension_injective {n : ℕ} :
    Function.Injective (cubeTrueExtension : BooleanCube n → BooleanCube (n + 1)) := by
  intro b c h
  funext i
  have hi := congrFun h i.castSucc
  simpa [cubeTrueExtension] using hi

/-- The set of cube points where `p` is nonzero. -/
noncomputable def cubeSupport {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) : Finset (BooleanCube n) :=
  Finset.univ.filter (fun b =>
    GroupPolynomial.eval p (fun b k => b k) b ≠ 0)

lemma mem_cubeSupport {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (b : BooleanCube n) :
    b ∈ cubeSupport p ↔
      GroupPolynomial.eval p (fun b k => b k) b ≠ 0 := by
  simp [cubeSupport]

lemma cubeSupport_split {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) :
    cubeSupport p =
      (cubeSupport (cubeFalsePolynomial p)).image cubeFalseExtension ∪
        (cubeSupport (cubeTruePolynomial p)).image cubeTrueExtension := by
  classical
  ext b
  constructor
  · intro hb
    rw [mem_cubeSupport] at hb
    cases hlast : b (Fin.last n) with
    | false =>
        apply Finset.mem_union.mpr
        left
        refine Finset.mem_image.mpr ⟨cubeRestriction b, ?_, ?_⟩
        · rw [mem_cubeSupport]
          rw [eval_cubeFalsePolynomial]
          rw [cubeFalseExtension_restriction b hlast]
          exact hb
        · exact cubeFalseExtension_restriction b hlast
    | true =>
        apply Finset.mem_union.mpr
        right
        refine Finset.mem_image.mpr ⟨cubeRestriction b, ?_, ?_⟩
        · rw [mem_cubeSupport]
          rw [eval_cubeTruePolynomial]
          rw [cubeTrueExtension_restriction b hlast]
          exact hb
        · exact cubeTrueExtension_restriction b hlast
  · intro hb
    rcases Finset.mem_union.mp hb with hb | hb
    · rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩
      rw [mem_cubeSupport] at hc ⊢
      rw [eval_cubeFalsePolynomial] at hc
      exact hc
    · rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩
      rw [mem_cubeSupport] at hc ⊢
      rw [eval_cubeTruePolynomial] at hc
      exact hc

lemma cubeSupport_card_split {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin (n + 1)) G) :
    (cubeSupport p).card =
      (cubeSupport (cubeFalsePolynomial p)).card +
        (cubeSupport (cubeTruePolynomial p)).card := by
  classical
  rw [cubeSupport_split, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ cubeFalseExtension_injective,
      Finset.card_image_of_injective _ cubeTrueExtension_injective]
  · rw [Finset.disjoint_left]
    intro b hbFalse hbTrue
    rcases Finset.mem_image.mp hbFalse with ⟨c, _, hfalse⟩
    rcases Finset.mem_image.mp hbTrue with ⟨d, _, htrue⟩
    have hEq : cubeFalseExtension c = cubeTrueExtension d := hfalse.trans htrue.symm
    have hlast := congrFun hEq (Fin.last n)
    simp [cubeFalseExtension, cubeTrueExtension] at hlast

lemma cubeSupport_eq_of_eval_eq {n : ℕ} {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (Fin n) G)
    (h : ∀ b : BooleanCube n, GroupPolynomial.eval p (fun b k => b k) b =
      GroupPolynomial.eval q (fun b k => b k) b) :
    cubeSupport p = cubeSupport q := by
  ext b
  simp only [mem_cubeSupport]
  rw [h]

lemma cubeSupport_eq_of_eval_ne_zero_iff {n : ℕ} {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (Fin n) G)
    (h : ∀ b : BooleanCube n,
      (GroupPolynomial.eval p (fun b k => b k) b ≠ 0 ↔
        GroupPolynomial.eval q (fun b k => b k) b ≠ 0)) :
    cubeSupport p = cubeSupport q := by
  ext b
  simp only [mem_cubeSupport]
  exact h b

lemma eval_cube_degree_zero_eq {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost 0)
    (b c : BooleanCube n) :
    GroupPolynomial.eval p (fun b k => b k) b =
      GroupPolynomial.eval p (fun b k => b k) c := by
  classical
  cases p with
  | mk terms =>
      induction terms with
      | nil => simp [GroupPolynomial.eval]
      | cons t ts ih =>
          have ht : t.2.card ≤ 0 := hp t (by simp)
          have hcard : t.2.card = 0 := by omega
          have hempty : t.2 = ∅ := Finset.card_eq_zero.mp hcard
          have hpTail : ({ terms := ts } : GroupPolynomial (Fin n) G).HasDegreeAtMost 0 := by
            intro u hu
            exact hp u (by simp [hu])
          have ih' := ih hpTail
          have ih'' :
              (List.map (fun t => GroupPolynomial.monomialEval
                (fun b k => b k) t.1 t.2 b) ts).sum =
                (List.map (fun t => GroupPolynomial.monomialEval
                  (fun b k => b k) t.1 t.2 c) ts).sum := by
            simpa [GroupPolynomial.eval] using ih'
          simp only [GroupPolynomial.eval, List.map_cons, List.sum_cons]
          rw [show GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 b =
            GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 c by
              simp [GroupPolynomial.monomialEval, hempty], ih'']

lemma cube_nonzero_support_card_ge_zero
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost 0)
    (hnz : ∃ b : BooleanCube n, GroupPolynomial.eval p (fun b k => b k) b ≠ 0) :
    2 ^ n ≤ (cubeSupport p).card := by
  classical
  rcases hnz with ⟨b₀, hb₀⟩
  have hsub : (Finset.univ : Finset (BooleanCube n)) ⊆ cubeSupport p := by
    intro b hb
    rw [mem_cubeSupport]
    intro hzero
    apply hb₀
    rw [eval_cube_degree_zero_eq p hp b₀ b, hzero]
  have hcard := Finset.card_le_card hsub
  simpa [Fintype.card_fun] using hcard

lemma cubeSupport_eq_empty_of_eval_eq_zero
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G)
    (hzero : ∀ b : BooleanCube n, GroupPolynomial.eval p (fun b k => b k) b = 0) :
    cubeSupport p = ∅ := by
  ext b
  simp [mem_cubeSupport, hzero]

lemma cubeSupport_nonempty_of_exists
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G)
    (hnz : ∃ b : BooleanCube n, GroupPolynomial.eval p (fun b k => b k) b ≠ 0) :
    (cubeSupport p).Nonempty := by
  rcases hnz with ⟨b, hb⟩
  exact ⟨b, (mem_cubeSupport p b).mpr hb⟩

/-- Schwartz–Zippel bound on the Boolean cube: a polynomial of degree at most `d ≥ 1` that is
nonzero somewhere on `{0,1}^n` is nonzero on at least `2^(n-d)` points. -/
theorem cube_nonzero_support_card_ge
    {n d : ℕ} (hd : 1 ≤ d) {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d)
    (hnz : ∃ b : BooleanCube n, GroupPolynomial.eval p (fun b k => b k) b ≠ 0) :
    2 ^ (n - d) ≤ (cubeSupport p).card := by
  induction n generalizing d with
  | zero =>
      have hpos : 1 ≤ (cubeSupport p).card :=
        Finset.card_pos.mpr (cubeSupport_nonempty_of_exists p hnz)
      simpa using hpos
  | succ n ih =>
      by_cases hdim : d ≤ n + 1
      · have hfalseDegree := hasDegreeAtMost_cubeFalsePolynomial p hp
        have htrueDegree := hasDegreeAtMost_cubeTruePolynomial p hp
        by_cases hfalse : ∃ b : BooleanCube n, GroupPolynomial.eval
            (cubeFalsePolynomial p) (fun b k => b k) b ≠ 0
        · by_cases htrue : ∃ b : BooleanCube n, GroupPolynomial.eval
              (cubeTruePolynomial p) (fun b k => b k) b ≠ 0
          · have hfalseBound := ih hd (cubeFalsePolynomial p) hfalseDegree hfalse
            have htrueBound := ih hd (cubeTruePolynomial p) htrueDegree htrue
            rw [cubeSupport_card_split]
            by_cases hdn : d ≤ n
            · have hexp : (n + 1) - d = (n - d) + 1 := by omega
              calc
                2 ^ ((n + 1) - d) = 2 ^ (n - d) + 2 ^ (n - d) := by
                  rw [hexp, pow_succ]
                  omega
                _ ≤ (cubeSupport (cubeFalsePolynomial p)).card +
                    (cubeSupport (cubeTruePolynomial p)).card :=
                  add_le_add hfalseBound htrueBound
            · have hnd : n < d := lt_of_not_ge hdn
              have hfalseExp : n - d = 0 := by omega
              have hfullExp : (n + 1) - d = 0 := by omega
              calc
                2 ^ ((n + 1) - d) = 1 := by simp [hfullExp]
                _ ≤ 2 ^ (n - d) + 2 ^ (n - d) := by simp [hfalseExp]
                _ ≤ (cubeSupport (cubeFalsePolynomial p)).card +
                    (cubeSupport (cubeTruePolynomial p)).card :=
                  add_le_add hfalseBound htrueBound
          · have htrueZero : ∀ b : BooleanCube n, GroupPolynomial.eval
                (cubeTruePolynomial p) (fun b k => b k) b = 0 := by
              intro b
              by_contra hb
              exact htrue ⟨b, hb⟩
            have hdiff : ∃ b : BooleanCube n, GroupPolynomial.eval
                (cubeDifferencePolynomial p) (fun b k => b k) b ≠ 0 := by
              rcases hfalse with ⟨b, hb⟩
              refine ⟨b, ?_⟩
              rw [eval_cubeDifferencePolynomial, ← eval_cubeTruePolynomial,
                ← eval_cubeFalsePolynomial, htrueZero b]
              simpa using hb
            have hdiffDegree := hasDegreeAtMost_cubeDifferencePolynomial p hp
            have hdiffBound : 2 ^ (n - (d - 1)) ≤
                (cubeSupport (cubeDifferencePolynomial p)).card := by
              by_cases hd1 : d = 1
              · subst d
                simpa using cube_nonzero_support_card_ge_zero
                  (cubeDifferencePolynomial p) hdiffDegree hdiff
              · exact ih (by omega) (cubeDifferencePolynomial p) hdiffDegree hdiff
            have hpfEq : cubeSupport (cubeFalsePolynomial p) =
                cubeSupport (cubeDifferencePolynomial p) := by
              apply cubeSupport_eq_of_eval_ne_zero_iff
              intro b
              rw [eval_cubeDifferencePolynomial, ← eval_cubeTruePolynomial,
                ← eval_cubeFalsePolynomial, htrueZero b]
              simp
            have hcard : (cubeSupport (cubeFalsePolynomial p)).card =
                (cubeSupport (cubeDifferencePolynomial p)).card :=
              congrArg Finset.card hpfEq
            have htrueCard : (cubeSupport (cubeTruePolynomial p)).card = 0 :=
              Finset.card_eq_zero.mpr
                (cubeSupport_eq_empty_of_eval_eq_zero _ htrueZero)
            rw [cubeSupport_card_split, hcard, htrueCard]
            have hexp : (n + 1) - d = n - (d - 1) := by omega
            rw [hexp]
            exact hdiffBound
        · have hfalseZero' : ∀ b : BooleanCube n, GroupPolynomial.eval
              (cubeFalsePolynomial p) (fun b k => b k) b = 0 := by
            intro b
            by_contra hb
            exact hfalse ⟨b, hb⟩
          have htrue : ∃ b : BooleanCube n, GroupPolynomial.eval
              (cubeTruePolynomial p) (fun b k => b k) b ≠ 0 := by
            by_contra htrue
            have htrueZero : ∀ b : BooleanCube n, GroupPolynomial.eval
                (cubeTruePolynomial p) (fun b k => b k) b = 0 := by
              intro b
              by_contra hb
              exact htrue ⟨b, hb⟩
            have hpempty : cubeSupport p = ∅ := by
              rw [cubeSupport_split,
                cubeSupport_eq_empty_of_eval_eq_zero _ hfalseZero',
                cubeSupport_eq_empty_of_eval_eq_zero _ htrueZero]
              simp
            rcases hnz with ⟨b, hb⟩
            have hbmem : b ∈ cubeSupport p := (mem_cubeSupport p b).mpr hb
            rw [hpempty] at hbmem
            simp at hbmem
          have hdiff : ∃ b : BooleanCube n, GroupPolynomial.eval
              (cubeDifferencePolynomial p) (fun b k => b k) b ≠ 0 := by
            rcases htrue with ⟨b, hb⟩
            refine ⟨b, ?_⟩
            rw [eval_cubeDifferencePolynomial, ← eval_cubeTruePolynomial,
              ← eval_cubeFalsePolynomial, hfalseZero' b]
            simpa using hb
          have hdiffDegree := hasDegreeAtMost_cubeDifferencePolynomial p hp
          have hdiffBound : 2 ^ (n - (d - 1)) ≤
              (cubeSupport (cubeDifferencePolynomial p)).card := by
            by_cases hd1 : d = 1
            · subst d
              simpa using cube_nonzero_support_card_ge_zero
                (cubeDifferencePolynomial p) hdiffDegree hdiff
            · exact ih (by omega) (cubeDifferencePolynomial p) hdiffDegree hdiff
          have hptEq : cubeSupport (cubeTruePolynomial p) =
              cubeSupport (cubeDifferencePolynomial p) := by
            apply cubeSupport_eq_of_eval_eq
            intro b
            rw [eval_cubeDifferencePolynomial, ← eval_cubeTruePolynomial,
              ← eval_cubeFalsePolynomial, hfalseZero' b]
            simp
          have hcard : (cubeSupport (cubeTruePolynomial p)).card =
              (cubeSupport (cubeDifferencePolynomial p)).card :=
            congrArg Finset.card hptEq
          have hfalseCard : (cubeSupport (cubeFalsePolynomial p)).card = 0 :=
            Finset.card_eq_zero.mpr
              (cubeSupport_eq_empty_of_eval_eq_zero _ hfalseZero')
          rw [cubeSupport_card_split, hfalseCard, hcard]
          have hexp : (n + 1) - d = n - (d - 1) := by omega
          rw [hexp]
          simpa using hdiffBound
      · have hpos : 1 ≤ (cubeSupport p).card :=
          Finset.card_pos.mpr (cubeSupport_nonempty_of_exists p hnz)
        have hzero : n + 1 - d = 0 := by omega
        simpa [hzero] using hpos

lemma eval_groupPolynomialNeg_cube
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (b : BooleanCube n) :
    GroupPolynomial.eval (groupPolynomialNeg p) (fun b k => b k) b =
      -GroupPolynomial.eval p (fun b k => b k) b := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.map (fun t => (-t.1, t.2))).map
          (fun t : G × Finset (Fin n) =>
            GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 b)).sum =
          -(terms.map (fun t =>
            GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 b)).sum
      simp only [List.map_map, Function.comp_def]
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          simp only [monomialEval_neg]
          abel

/-- The set of cube points where `p` and `q` take different values. -/
noncomputable def cubeDisagreement {n : ℕ} {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (Fin n) G) : Finset (BooleanCube n) :=
  Finset.univ.filter (fun b =>
    GroupPolynomial.eval p (fun b k => b k) b ≠
      GroupPolynomial.eval q (fun b k => b k) b)

/-- Two polynomials of degree at most `d ≥ 1` that disagree on fewer than `2^(n-d)` points of
the cube agree everywhere on it. -/
theorem cube_eq_of_disagreement_card_lt
    {n d : ℕ} (hd : 1 ≤ d) {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d)
    (hq : q.HasDegreeAtMost d)
    (hcard : (cubeDisagreement p q).card < 2 ^ (n - d)) :
    ∀ b : BooleanCube n,
      GroupPolynomial.eval p (fun b k => b k) b =
        GroupPolynomial.eval q (fun b k => b k) b := by
  classical
  let r := groupPolynomialAdd p (groupPolynomialNeg q)
  have hr : r.HasDegreeAtMost d := by
    exact groupPolynomialAdd_hasDegreeAtMost p (groupPolynomialNeg q) hp
      (groupPolynomialNeg_hasDegreeAtMost q hq)
  have hsupport : cubeSupport r = cubeDisagreement p q := by
    ext b
    simp only [mem_cubeSupport, cubeDisagreement, Finset.mem_filter,
      Finset.mem_univ, true_and]
    change (GroupPolynomial.eval (groupPolynomialAdd p (groupPolynomialNeg q))
      (fun b k => b k) b ≠ 0) ↔
      (GroupPolynomial.eval p (fun b k => b k) b ≠
        GroupPolynomial.eval q (fun b k => b k) b)
    rw [eval_groupPolynomialAdd_cube, eval_groupPolynomialNeg_cube]
    have hsub : GroupPolynomial.eval p (fun b k => b k) b -
        GroupPolynomial.eval q (fun b k => b k) b ≠ 0 ↔
        GroupPolynomial.eval p (fun b k => b k) b ≠
          GroupPolynomial.eval q (fun b k => b k) b := sub_ne_zero
    simpa [sub_eq_add_neg] using hsub
  intro b
  by_contra hneq
  have hrnz : ∃ c : BooleanCube n,
      GroupPolynomial.eval r (fun b k => b k) c ≠ 0 := by
    refine ⟨b, ?_⟩
    change GroupPolynomial.eval (groupPolynomialAdd p (groupPolynomialNeg q))
      (fun b k => b k) b ≠ 0
    rw [eval_groupPolynomialAdd_cube, eval_groupPolynomialNeg_cube]
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr hneq
  have hbound := cube_nonzero_support_card_ge hd r hr hrnz
  rw [hsupport] at hbound
  exact (Nat.not_lt_of_ge hbound) hcard

/-! ### Normalized distance from cube polynomials

This is the Boolean-cube counterpart of `claim81SliceDegreeDistance`.  The
coefficient group is not assumed finite, so the minimum is taken over the
finite set of attainable mismatch counts rather than over a finite polynomial
universe.
-/

/-- The number of cube points where `f` differs from the polynomial `p`. -/
noncomputable def cubeMismatchCount
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) (p : GroupPolynomial (Fin n) G) : ℕ :=
  (Finset.univ.filter (fun x =>
    f x ≠ GroupPolynomial.eval p (fun b k => b k) x)).card

/-- The mismatch counts `cubeMismatchCount f p` attained by polynomials `p` of degree at most
`d`. -/
noncomputable def cubeDistanceCounts
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (d : ℕ) (f : BooleanCube n → G) : Finset ℕ :=
  (Finset.range (Fintype.card (BooleanCube n) + 1)).filter (fun q =>
    ∃ p : GroupPolynomial (Fin n) G,
      p.HasDegreeAtMost d ∧ cubeMismatchCount f p = q)

lemma cubeDistanceCounts_nonempty
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) :
    (cubeDistanceCounts d f).Nonempty := by
  classical
  let p : GroupPolynomial (Fin n) G := ⟨[]⟩
  let q := cubeMismatchCount f p
  have hqle : q ≤ Fintype.card (BooleanCube n) := by
    simpa [q, cubeMismatchCount] using
      (Finset.card_filter_le
        (s := (Finset.univ : Finset (BooleanCube n)))
        (p := fun x => f x ≠ GroupPolynomial.eval p (fun b k => b k) x))
  have hq : q < Fintype.card (BooleanCube n) + 1 := by omega
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ?_⟩⟩
  exact ⟨p, by simp [p, GroupPolynomial.HasDegreeAtMost], rfl⟩

/-- The normalized distance of `f` from degree-`d` polynomials on `{0,1}^n`: the least mismatch
count over polynomials of degree at most `d`, divided by `2^n`. -/
noncomputable def cubeDegreeDistance
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) : ℝ := by
  classical
  let C := cubeDistanceCounts d f
  exact (C.min' (cubeDistanceCounts_nonempty f) : ℝ) /
    (Fintype.card (BooleanCube n) : ℝ)

lemma cube_exists_closestPolynomial
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) :
    ∃ p : GroupPolynomial (Fin n) G,
      p.HasDegreeAtMost d ∧
      cubeMismatchCount f p =
        (cubeDistanceCounts d f).min'
          (cubeDistanceCounts_nonempty f) := by
  classical
  have hmem := Finset.min'_mem
    (cubeDistanceCounts d f)
    (cubeDistanceCounts_nonempty f)
  rcases Finset.mem_filter.mp hmem with ⟨_, hp⟩
  exact hp

lemma cube_closestPolynomial_distance_eq
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) (p : GroupPolynomial (Fin n) G)
    (hmin : cubeMismatchCount f p =
      (cubeDistanceCounts d f).min'
        (cubeDistanceCounts_nonempty f)) :
    (cubeMismatchCount f p : ℝ) /
        (Fintype.card (BooleanCube n) : ℝ) =
      cubeDegreeDistance (d := d) f := by
  unfold cubeDegreeDistance
  dsimp
  rw [hmin]

end Slice.LowDegreeTest
