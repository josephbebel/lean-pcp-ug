import Slice.LowDegreeTest.Section4.GlobalError

/-!
# Fibers of the matching-completion map

Every point of the mixed domain `{0,1}^n₁ × Slice (2 * n₀) n₀` has the same number of
preimages under the completion map `matchingCompletionMap`, which sends a perfect matching
together with a cube point to its completion (`matchingCompletion_map_fiber_card_constant`).
Hence a uniform matching with a uniform cube point gives a uniform point of the mixed domain.
The proof transports fibers along permutations of the coordinates.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

instance perfectMatching_finite (n : ℕ) : Finite (PerfectMatching n) := by
  apply Finite.of_injective (fun M : PerfectMatching n => (M.left, M.right))
  intro M N h
  cases M with
  | mk left right hlt hin hsur =>
    cases N with
    | mk left' right' hlt' hin' hsur' =>
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hleft, hright⟩
      cases hleft
      cases hright
      rfl

noncomputable instance perfectMatching_fintype (n : ℕ) :
    Fintype (PerfectMatching n) := Fintype.ofFinite _

theorem perfectMatching_nonempty (n : ℕ) : Nonempty (PerfectMatching n) := by
  have hsum : n + n = 2 * n := by omega
  let baseEquiv : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (Fin.castOrderIso hsum).toEquiv
  let M : PerfectMatching n :=
    { left := fun k => baseEquiv (Sum.inl k)
      right := fun k => baseEquiv (Sum.inr k)
      left_lt_right := by
        intro k
        dsimp [baseEquiv]
        apply (Fin.castOrderIso hsum).strictMono
        apply Fin.mk_lt_mk.mpr
        omega
      vertices_injective := by
        intro a b hab
        apply baseEquiv.injective
        cases a <;> cases b <;> simpa [baseEquiv] using hab
      vertices_surjective := by
        intro v
        obtain ⟨z, hz⟩ := baseEquiv.surjective v
        refine ⟨z, ?_⟩
        cases z <;> simpa [baseEquiv] using hz }
  exact ⟨M⟩

lemma matchingSelectedVertex_bit_eq_of_eq {n : ℕ} (M : PerfectMatching n)
    (b c : BooleanCube n) (k : Fin n)
    (h : matchingSelectedVertex M b k = matchingSelectedVertex M c k) :
    b k = c k := by
  have hne : M.left k ≠ M.right k := ne_of_lt (M.left_lt_right k)
  cases hbk : b k <;> cases hck : c k
  · rfl
  · exfalso
    have h' : M.right k = M.left k := by
      simpa [matchingSelectedVertex, hbk, hck] using h
    exact (hne h'.symm).elim
  · exfalso
    have h' : M.left k = M.right k := by
      simpa [matchingSelectedVertex, hbk, hck] using h
    exact (hne h').elim
  · rfl

lemma matchingTransport_involutive {n : ℕ} (M : PerfectMatching n)
    (σ : Fin (2 * n) ≃ Fin (2 * n)) :
    matchingTransport (matchingTransport M σ) σ.symm = M := by
  have hmin {a b : Fin (2 * n)} :
      min (σ.symm (min (σ a) (σ b))) (σ.symm (max (σ a) (σ b))) =
        min a b := by
    by_cases hab : a ≤ b
    · by_cases hσab : σ a ≤ σ b
      · have h1 : min (σ a) (σ b) = σ a := min_eq_left hσab
        have h2 : max (σ a) (σ b) = σ b := max_eq_right hσab
        rw [h1, h2]
        simp only [Equiv.symm_apply_apply]
      · have hσba : σ b ≤ σ a := le_of_not_ge hσab
        have h1 : min (σ a) (σ b) = σ b := min_eq_right hσba
        have h2 : max (σ a) (σ b) = σ a := max_eq_left hσba
        rw [h1, h2]
        simp only [Equiv.symm_apply_apply]
        rw [min_eq_right hab, min_eq_left hab]
    · have hba : b ≤ a := le_of_not_ge hab
      by_cases hσab : σ a ≤ σ b
      · have h1 : min (σ a) (σ b) = σ a := min_eq_left hσab
        have h2 : max (σ a) (σ b) = σ b := max_eq_right hσab
        rw [h1, h2]
        simp only [Equiv.symm_apply_apply]
      · have hσba : σ b ≤ σ a := le_of_not_ge hσab
        have h1 : min (σ a) (σ b) = σ b := min_eq_right hσba
        have h2 : max (σ a) (σ b) = σ a := max_eq_left hσba
        rw [h1, h2]
        simp only [Equiv.symm_apply_apply]
        rw [min_eq_left hba, min_eq_right hba]
  have hmax {a b : Fin (2 * n)} :
      max (σ.symm (min (σ a) (σ b))) (σ.symm (max (σ a) (σ b))) =
        max a b := by
    by_cases hab : a ≤ b
    · by_cases hσab : σ a ≤ σ b
      · have h1 : min (σ a) (σ b) = σ a := min_eq_left hσab
        have h2 : max (σ a) (σ b) = σ b := max_eq_right hσab
        rw [h1, h2]
        simp only [Equiv.symm_apply_apply]
      · have hσba : σ b ≤ σ a := le_of_not_ge hσab
        have h1 : min (σ a) (σ b) = σ b := min_eq_right hσba
        have h2 : max (σ a) (σ b) = σ a := max_eq_left hσba
        rw [h1, h2]
        simp only [Equiv.symm_apply_apply]
        rw [max_eq_left hab, max_eq_right hab]
    · have hba : b ≤ a := le_of_not_ge hab
      by_cases hσab : σ a ≤ σ b
      · have h1 : min (σ a) (σ b) = σ a := min_eq_left hσab
        have h2 : max (σ a) (σ b) = σ b := max_eq_right hσab
        rw [h1, h2]
        simp only [Equiv.symm_apply_apply]
      · have hσba : σ b ≤ σ a := le_of_not_ge hσab
        have h1 : min (σ a) (σ b) = σ b := min_eq_right hσba
        have h2 : max (σ a) (σ b) = σ a := max_eq_left hσba
        rw [h1, h2]
        simp only [Equiv.symm_apply_apply]
        rw [max_eq_right hba, max_eq_left hba]
  cases M with
  | mk left right hlt hin hsur =>
    simp only [matchingTransport, PerfectMatching.mk.injEq]
    constructor
    · funext k
      simpa [min_eq_left (le_of_lt (hlt k))] using
        (hmin (a := left k) (b := right k))
    · funext k
      simpa [max_eq_right (le_of_lt (hlt k))] using
        (hmax (a := left k) (b := right k))

lemma matchingTransportCube_involutive {n : ℕ} (M : PerfectMatching n)
    (σ : Fin (2 * n) ≃ Fin (2 * n)) (b : BooleanCube n) :
    matchingTransportCube (matchingTransport M σ) σ.symm
      (matchingTransportCube M σ b) = b := by
  let A := matchingTransport M σ
  let d := matchingTransportCube M σ b
  let c := matchingTransportCube A σ.symm d
  change c = b
  apply funext
  intro k
  apply matchingSelectedVertex_bit_eq_of_eq M c b k
  calc
    matchingSelectedVertex M c k =
        matchingSelectedVertex (matchingTransport A σ.symm) c k := by
      rw [matchingTransport_involutive M σ]
    _ = σ.symm (matchingSelectedVertex A d k) :=
      matchingTransport_selectedVertex A σ.symm d k
    _ = σ.symm (σ (matchingSelectedVertex M b k)) := by
      rw [matchingTransport_selectedVertex M σ b k]
    _ = matchingSelectedVertex M b k := σ.symm_apply_apply _

/-- The bijection `U ⊕ Uᶜ ≃ Fin (2 * n)` given by the inclusions of `U` and its complement. -/
noncomputable def finsetComplementSumEquiv {n : ℕ}
    (U : Finset (Fin (2 * n))) :
    (U ⊕ (Uᶜ : Finset (Fin (2 * n)))) ≃ Fin (2 * n) := by
  classical
  have hVmem {v : Fin (2 * n)} : v ∈ Uᶜ ↔ v ∉ U := by
    simp
  have hinjective :
      Function.Injective
        (Sum.elim (fun a : U => (a : Fin (2 * n)))
          (fun a : (Uᶜ : Finset (Fin (2 * n))) => (a : Fin (2 * n)))) := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            congr
            exact Subtype.ext hab
        | inr b =>
            have ha : (a : Fin (2 * n)) ∈ U := a.property
            have hb : (b : Fin (2 * n)) ∉ U := hVmem.mp b.property
            have hab'' : (a : Fin (2 * n)) = (b : Fin (2 * n)) := by
              simpa only [Sum.elim] using hab
            have hab' : (b : Fin (2 * n)) ∈ U := by
              rw [← hab'']
              exact ha
            exact (hb hab').elim
    | inr a =>
        cases b with
        | inl b =>
            have ha : (a : Fin (2 * n)) ∉ U := hVmem.mp a.property
            have hab'' : (a : Fin (2 * n)) = (b : Fin (2 * n)) := by
              simpa only [Sum.elim] using hab
            have hab' : (a : Fin (2 * n)) ∈ U := by
              rw [hab'']
              exact b.property
            exact (ha hab').elim
        | inr b =>
            congr
            exact Subtype.ext hab
  have hsurjective :
      Function.Surjective
        (Sum.elim (fun a : U => (a : Fin (2 * n)))
          (fun a : (Uᶜ : Finset (Fin (2 * n))) => (a : Fin (2 * n)))) := by
    intro v
    by_cases hv : v ∈ U
    · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
    · exact ⟨Sum.inr ⟨v, hVmem.mpr hv⟩, rfl⟩
  exact Equiv.ofBijective _ ⟨hinjective, hsurjective⟩

/-- The fiber of the completion map over a slice point `S`: the pairs of a perfect matching `M`
and a cube point `b` with `matchingCompletion M b = S`. -/
def matchingCompletionFiber {n : ℕ} (S : Slice (2 * n) n) :=
  {q : PerfectMatching n × BooleanCube n //
    matchingCompletion q.1 q.2 = S}

noncomputable instance matchingCompletionFiber_fintype {n : ℕ}
    (S : Slice (2 * n) n) : Fintype (matchingCompletionFiber S) :=
  by
    classical
    unfold matchingCompletionFiber
    infer_instance

/-- The map between completion fibers induced by a vertex permutation `σ` carrying `S` to `T`:
the matching and its cube point are transported along `σ`. -/
def matchingCompletionFiberTransport {n : ℕ}
    {S T : Slice (2 * n) n}
    (σ : Fin (2 * n) ≃ Fin (2 * n))
    (hσ : S.1.image σ = T.1) :
    matchingCompletionFiber S → matchingCompletionFiber T :=
  fun q =>
    ⟨(matchingTransport q.1.1 σ,
        matchingTransportCube q.1.1 σ q.1.2), by
      apply Subtype.ext
      rw [matchingTransport_completion_image]
      rw [congrArg Subtype.val q.2]
      exact hσ⟩

/-- The transport along `σ` as a bijection of completion fibers, with inverse the transport
along `σ.symm`. -/
noncomputable def matchingCompletionFiberTransport_equiv {n : ℕ}
    {S T : Slice (2 * n) n}
    (σ : Fin (2 * n) ≃ Fin (2 * n))
    (hσ : S.1.image σ = T.1)
    (hσinv : T.1.image σ.symm = S.1) :
    matchingCompletionFiber S ≃ matchingCompletionFiber T := by
  let f := matchingCompletionFiberTransport σ hσ
  let g := matchingCompletionFiberTransport σ.symm hσinv
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    dsimp [f, g, matchingCompletionFiberTransport]
    apply Subtype.ext
    apply Prod.ext
    · exact matchingTransport_involutive q.1.1 σ
    · exact matchingTransportCube_involutive q.1.1 σ q.1.2
  · intro q
    dsimp [f, g, matchingCompletionFiberTransport]
    apply Subtype.ext
    apply Prod.ext
    · exact matchingTransport_involutive q.1.1 σ.symm
    · exact matchingTransportCube_involutive q.1.1 σ.symm q.1.2

/-- Any two points of the balanced slice are related by a vertex permutation. -/
theorem exists_slice_vertexEquiv_image_eq {n : ℕ}
    (S T : Slice (2 * n) n) :
    ∃ σ : Fin (2 * n) ≃ Fin (2 * n),
      S.1.image σ = T.1 ∧ T.1.image σ.symm = S.1 := by
  classical
  let A : Finset (Fin (2 * n)) := S.1
  let C : Finset (Fin (2 * n)) := T.1
  have hA : A.card = n := by
    change S.1.card = n
    exact S.2
  have hC : C.card = n := by
    change T.1.card = n
    exact T.2
  let B : Finset (Fin (2 * n)) := Aᶜ
  let D : Finset (Fin (2 * n)) := Cᶜ
  have hB : B.card = n := by
    dsimp [B]
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  have hD : D.card = n := by
    dsimp [D]
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  let eA : Fin n ≃ A := (Finset.equivFinOfCardEq hA).symm
  let eB : Fin n ≃ B := (Finset.equivFinOfCardEq hB).symm
  let eC : Fin n ≃ C := (Finset.equivFinOfCardEq hC).symm
  let eD : Fin n ≃ D := (Finset.equivFinOfCardEq hD).symm
  let sourceEquiv : (A ⊕ B) ≃ Fin (2 * n) :=
    finsetComplementSumEquiv A
  let targetEquiv : (C ⊕ D) ≃ Fin (2 * n) :=
    finsetComplementSumEquiv C
  let σ : Fin (2 * n) ≃ Fin (2 * n) :=
    sourceEquiv.symm.trans
      ((Equiv.sumCongr (eA.symm.trans eC) (eB.symm.trans eD)).trans targetEquiv)
  have hσ_left (k : Fin n) :
      σ (sourceEquiv (Sum.inl (eA k))) =
        targetEquiv (Sum.inl (eC k)) := by
    simp [σ]
  have hsource (k : Fin n) :
      sourceEquiv (Sum.inl (eA k)) = (eA k).1 := by
    simp only [sourceEquiv, finsetComplementSumEquiv]
    rfl
  have htarget (k : Fin n) :
      targetEquiv (Sum.inl (eC k)) = (eC k).1 := by
    simp only [targetEquiv, finsetComplementSumEquiv]
    rfl
  have himage : A.image σ = C := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, huv⟩
      obtain ⟨k, hk⟩ := eA.surjective ⟨u, hu⟩
      have hku : (eA k).1 = u := congrArg Subtype.val hk
      have hu_eq : u = sourceEquiv (Sum.inl (eA k)) :=
        hku.symm.trans (hsource k).symm
      rw [← huv, hu_eq, hσ_left, htarget]
      exact (eC k).property
    · intro hv
      let v' : C := ⟨v, hv⟩
      obtain ⟨k, hk⟩ := eC.surjective v'
      apply Finset.mem_image.mpr
      refine ⟨sourceEquiv (Sum.inl (eA k)), ?_, ?_⟩
      · rw [hsource]
        exact (eA k).property
      · calc
          σ (sourceEquiv (Sum.inl (eA k))) =
              targetEquiv (Sum.inl (eC k)) := hσ_left k
          _ = (eC k).1 := htarget k
          _ = v := congrArg Subtype.val hk
  refine ⟨σ, ?_, ?_⟩
  · simpa [A, C] using himage
  · change C.image σ.symm = A
    rw [← himage, Finset.image_image]
    simp [Function.comp_def]

/-- All completion fibers over points of the balanced slice have the same size. -/
theorem matchingCompletionFiber_card_eq {n : ℕ}
    (S T : Slice (2 * n) n) :
    Fintype.card (matchingCompletionFiber S) =
      Fintype.card (matchingCompletionFiber T) := by
  obtain ⟨σ, hσ, hσinv⟩ := exists_slice_vertexEquiv_image_eq S T
  exact Fintype.card_congr
    (matchingCompletionFiberTransport_equiv σ hσ hσinv)

/-- The completion map `(M, (x, b)) ↦ (x, matchingCompletion M b)` from matchings and cube points
to the mixed domain `{0,1}^n₁ × Slice (2 * n₀) n₀`. -/
def matchingCompletionMap {n₀ n₁ : ℕ} :
    PerfectMatching n₀ × (BooleanCube n₁ × BooleanCube n₀) →
      BooleanCube n₁ × Slice (2 * n₀) n₀ :=
  fun q => (q.2.1, matchingCompletion q.1 q.2.2)

/-- The fiber of `matchingCompletionMap` over a point `z` of the mixed domain. -/
def matchingCompletionMapFiber {n₀ n₁ : ℕ}
    (z : BooleanCube n₁ × Slice (2 * n₀) n₀) :=
  {q : PerfectMatching n₀ × (BooleanCube n₁ × BooleanCube n₀) //
    matchingCompletionMap q = z}

noncomputable instance matchingCompletionMapFiber_fintype {n₀ n₁ : ℕ}
    (z : BooleanCube n₁ × Slice (2 * n₀) n₀) :
    Fintype (matchingCompletionMapFiber z) := by
  classical
  unfold matchingCompletionMapFiber
  infer_instance

/-- The fiber of `matchingCompletionMap` over `(x, S)` is in bijection with the completion fiber
over `S`. -/
noncomputable def matchingCompletionMapFiber_equiv {n₀ n₁ : ℕ}
    (x : BooleanCube n₁) (S : Slice (2 * n₀) n₀) :
    matchingCompletionMapFiber (x, S) ≃ matchingCompletionFiber S := by
  let f : matchingCompletionMapFiber (x, S) → matchingCompletionFiber S :=
    fun q =>
      ⟨(q.1.1, q.1.2.2), by
        simpa [matchingCompletionMap] using congrArg Prod.snd q.2⟩
  let g : matchingCompletionFiber S → matchingCompletionMapFiber (x, S) :=
    fun q =>
      ⟨(q.1.1, (x, q.1.2)), by
        simp only [matchingCompletionMap, Prod.mk.injEq, true_and]
        exact q.2⟩
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    have hx : q.1.2.1 = x := congrArg Prod.fst q.2
    dsimp [f, g]
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact hx.symm
      · rfl
  · intro q
    dsimp [f, g]
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · rfl

theorem matchingCompletionMapFiber_card_eq {n₀ n₁ : ℕ}
    (x y : BooleanCube n₁) (S T : Slice (2 * n₀) n₀) :
    Fintype.card (matchingCompletionMapFiber (x, S)) =
      Fintype.card (matchingCompletionMapFiber (y, T)) := by
  calc
    Fintype.card (matchingCompletionMapFiber (x, S)) =
        Fintype.card (matchingCompletionFiber S) :=
      Fintype.card_congr (matchingCompletionMapFiber_equiv x S)
    _ = Fintype.card (matchingCompletionFiber T) :=
      matchingCompletionFiber_card_eq S T
    _ = Fintype.card (matchingCompletionMapFiber (y, T)) :=
      (Fintype.card_congr (matchingCompletionMapFiber_equiv y T)).symm

/-- All fibers of the completion map `matchingCompletionMap` have the same size. -/
theorem matchingCompletion_map_fiber_card_constant {n₀ n₁ : ℕ}
    (z₀ z : BooleanCube n₁ × Slice (2 * n₀) n₀) :
    Fintype.card (matchingCompletionMapFiber z) =
      Fintype.card (matchingCompletionMapFiber z₀) := by
  exact matchingCompletionMapFiber_card_eq z.1 z₀.1 z.2 z₀.2

end

end Slice.LowDegreeTest
