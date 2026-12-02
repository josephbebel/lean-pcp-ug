import Slice.LowDegreeTest.Matching.CompletionFibers

/-!
# Counting permutations that carry one finset to another

The permutations of `Fin n` that carry `U` onto `V` correspond to pairs of bijections
`U ≃ V` and `Uᶜ ≃ Vᶜ`, so their number is `|U|! (n - |U|)!` when `|U| = |V|`
(`finsetPermImageFiber_card`).
-/

namespace Slice.LowDegreeTest

noncomputable section

/-! A permutation of `Fin n` carrying `U` to `V` is determined by its restrictions to `U` and to
the complement of `U`. The resulting count is used to compute marginals of uniformly random
matchings and slice points. -/

/-- The bijection `U ⊕ Uᶜ ≃ Fin n` given by the inclusions of `U` and its complement. -/
def finsetComplementSumEquivFin {n : ℕ}
    (U : Finset (Fin n)) : (U ⊕ (Uᶜ : Finset (Fin n))) ≃ Fin n := by
  classical
  have hVmem {v : Fin n} : v ∈ Uᶜ ↔ v ∉ U := by
    simp
  have hinjective :
      Function.Injective
        (Sum.elim (fun a : U => (a : Fin n))
          (fun a : (Uᶜ : Finset (Fin n)) => (a : Fin n))) := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            congr
            exact Subtype.ext hab
        | inr b =>
            have ha : (a : Fin n) ∈ U := a.property
            have hb : (b : Fin n) ∉ U := hVmem.mp b.property
            have hab'' : (a : Fin n) = (b : Fin n) := by
              simpa only [Sum.elim] using hab
            have hab' : (b : Fin n) ∈ U := by
              rw [← hab'']
              exact ha
            exact (hb hab').elim
    | inr a =>
        cases b with
        | inl b =>
            have ha : (a : Fin n) ∉ U := hVmem.mp a.property
            have hab'' : (a : Fin n) = (b : Fin n) := by
              simpa only [Sum.elim] using hab
            have hab' : (a : Fin n) ∈ U := by
              rw [hab'']
              exact b.property
            exact (ha hab').elim
        | inr b =>
            congr
            exact Subtype.ext hab
  have hsurjective :
      Function.Surjective
        (Sum.elim (fun a : U => (a : Fin n))
          (fun a : (Uᶜ : Finset (Fin n)) => (a : Fin n))) := by
    intro v
    by_cases hv : v ∈ U
    · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
    · exact ⟨Sum.inr ⟨v, hVmem.mpr hv⟩, rfl⟩
  exact Equiv.ofBijective _ ⟨hinjective, hsurjective⟩

/-- The permutations `p` of `Fin n` with `U.image p = V`. -/
def finsetPermImageFiber {n : ℕ}
    (U V : Finset (Fin n)) :=
  {p : Equiv.Perm (Fin n) // U.image p = V}

noncomputable instance finsetPermImageFiber_fintype {n : ℕ}
    (U V : Finset (Fin n)) : Fintype (finsetPermImageFiber U V) := by
  classical
  unfold finsetPermImageFiber
  infer_instance

/-- For `|U| = |V|`, the permutations carrying `U` to `V` correspond to pairs of bijections
`U ≃ V` and `Uᶜ ≃ Vᶜ`, by restriction. -/
def finsetPermImageEquiv {n : ℕ}
    (U V : Finset (Fin n)) (hUV : U.card = V.card) :
    finsetPermImageFiber U V ≃
      (↥U ≃ ↥V) × (↥(Uᶜ) ≃ ↥(Vᶜ)) := by
  let source : ↥U ⊕ ↥(Uᶜ) ≃ Fin n := finsetComplementSumEquivFin U
  let target : ↥V ⊕ ↥(Vᶜ) ≃ Fin n := finsetComplementSumEquivFin V
  have hUc : (Uᶜ : Finset (Fin n)).card = (Vᶜ : Finset (Fin n)).card := by
    simp [Finset.card_compl, hUV]
  let forward : finsetPermImageFiber U V →
      (↥U ≃ ↥V) × (↥(Uᶜ) ≃ ↥(Vᶜ)) := fun p =>
    let hEq : U.image p.1 = V := p.2
    let eU : ↥U ≃ ↥V :=
      { toFun := fun u =>
          ⟨p.1 u, by
            have hu : p.1 u ∈ U.image p.1 :=
              Finset.mem_image.mpr ⟨u, u.property, rfl⟩
            simpa only [hEq] using hu⟩
        invFun := fun v =>
          ⟨p.1.symm v, by
            have hv : (v : Fin n) ∈ U.image p.1 := by
              rw [hEq]
              exact v.property
            rcases Finset.mem_image.mp hv with ⟨u, hu, hpu⟩
            have : p.1.symm v = u := by
              apply p.1.injective
              simp [hpu]
            rw [this]
            exact hu⟩
        left_inv := by
          intro u
          apply Subtype.ext
          simp
        right_inv := by
          intro v
          apply Subtype.ext
          simp }
    let eUc : ↥(Uᶜ) ≃ ↥(Vᶜ) :=
      { toFun := fun u =>
          ⟨p.1 u, by
            simp only [Finset.mem_compl]
            intro hV
            have hu : (u : Fin n) ∉ U := Finset.mem_compl.mp u.property
            have huimg : p.1 u ∈ U.image p.1 := by
              rw [hEq]
              exact hV
            rcases Finset.mem_image.mp huimg with ⟨w, hw, hwu⟩
            have hwu' : w = u := p.1.injective hwu
            exact hu (hwu' ▸ hw)⟩
        invFun := fun v =>
          ⟨p.1.symm v, by
            simp only [Finset.mem_compl]
            intro hU
            have hv : (v : Fin n) ∉ V := Finset.mem_compl.mp v.property
            have hvimg : p.1 (p.1.symm v) ∈ U.image p.1 :=
              Finset.mem_image.mpr ⟨p.1.symm v, hU, rfl⟩
            have hpv : p.1 (p.1.symm v) = v := p.1.apply_symm_apply v
            have hvimg' : (v : Fin n) ∈ U.image p.1 := by
              rw [← hpv]
              exact hvimg
            have hvV : (v : Fin n) ∈ V := by
              simpa only [← hEq] using hvimg'
            exact hv hvV⟩
        left_inv := by
          intro u
          apply Subtype.ext
          simp
        right_inv := by
          intro v
          apply Subtype.ext
          simp }
    (eU, eUc)
  let backward : (↥U ≃ ↥V) × (↥(Uᶜ) ≃ ↥(Vᶜ)) →
      finsetPermImageFiber U V := fun e =>
    ⟨source.symm.trans ((Equiv.sumCongr e.1 e.2).trans target), by
      ext v
      constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, huv⟩
        let u' : ↥U := ⟨u, hu⟩
        have hsource : source.symm u = Sum.inl u' := by
          apply source.injective
          rw [source.apply_symm_apply]
          change source (Sum.inl u') = (u : Fin n)
          rfl
        rw [← huv]
        change target ((Equiv.sumCongr e.1 e.2) (source.symm u)) ∈ V
        rw [hsource]
        change target (Sum.inl (e.1 u')) ∈ V
        change (e.1 u' : Fin n) ∈ V
        exact (e.1 u').property
      · intro hv
        let v' : ↥V := ⟨v, hv⟩
        have htarget : target.symm v = Sum.inl v' := by
          apply target.injective
          rw [target.apply_symm_apply]
          change target (Sum.inl v') = (v : Fin n)
          rfl
        obtain ⟨u', hu'⟩ := e.1.surjective v'
        apply Finset.mem_image.mpr
        refine ⟨(source (Sum.inl u' : ↥U ⊕ ↥(Uᶜ))), ?_, ?_⟩
        · change (u' : Fin n) ∈ U
          exact u'.property
        · calc
            (source.symm.trans ((Equiv.sumCongr e.1 e.2).trans target))
                (source (Sum.inl u')) = target (Sum.inl (e.1 u')) := by
                  simp [Equiv.trans_apply]
            _ = v := by
              change (e.1 u' : Fin n) = v
              exact congrArg Subtype.val hu'
      ⟩
  exact
    { toFun := forward
      invFun := backward
      left_inv := by
        intro p
        apply Subtype.ext
        apply Equiv.ext
        intro x
        cases h : source.symm x with
        | inl u =>
            have hx : source (Sum.inl u) = x := by
              rw [← h]
              exact source.apply_symm_apply x
            rw [← hx]
            simp [backward, forward, Equiv.trans_apply]
            rfl
        | inr u =>
            have hx : source (Sum.inr u) = x := by
              rw [← h]
              exact source.apply_symm_apply x
            rw [← hx]
            simp [backward, forward, Equiv.trans_apply]
            rfl
      right_inv := by
        intro e
        apply Prod.ext
        · apply Equiv.ext
          intro u
          apply Subtype.ext
          have hsource : source.symm (u : Fin n) = Sum.inl u := by
            apply source.injective
            rw [source.apply_symm_apply]
            change source (Sum.inl u) = (u : Fin n)
            rfl
          simp [backward, forward, Equiv.trans_apply, hsource]
          change (e.1 u : Fin n) = (e.1 u : Fin n)
          rfl
        · apply Equiv.ext
          intro u
          apply Subtype.ext
          have hsource : source.symm (u : Fin n) = Sum.inr u := by
            apply source.injective
            rw [source.apply_symm_apply]
            change source (Sum.inr u) = (u : Fin n)
            rfl
          simp [backward, forward, Equiv.trans_apply, hsource]
          change (e.2 u : Fin n) = (e.2 u : Fin n)
          rfl }

/-- When `|U| = |V|`, exactly `|U|! (n - |U|)!` permutations of `Fin n` carry `U` onto `V`. -/
lemma finsetPermImageFiber_card {n : ℕ}
    (U V : Finset (Fin n)) (hUV : U.card = V.card) :
    Fintype.card (finsetPermImageFiber U V) =
      Nat.factorial U.card * Nat.factorial (n - U.card) := by
  let eU : ↥U ≃ ↥V := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_coe] using hUV)
  have hUc : (Uᶜ : Finset (Fin n)).card = (Vᶜ : Finset (Fin n)).card := by
    simp [Finset.card_compl, hUV]
  let eUc : ↥(Uᶜ) ≃ ↥(Vᶜ) := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_coe] using hUc)
  let permEquivU : Equiv.Perm (↥U) ≃ (↥U ≃ ↥V) :=
    { toFun := fun p => p.trans eU
      invFun := fun f => f.trans eU.symm
      left_inv := by
        intro p
        apply Equiv.ext
        intro u
        simp
      right_inv := by
        intro f
        apply Equiv.ext
        intro u
        simp }
  let permEquivUc : Equiv.Perm (↥(Uᶜ)) ≃ (↥(Uᶜ) ≃ ↥(Vᶜ)) :=
    { toFun := fun p => p.trans eUc
      invFun := fun f => f.trans eUc.symm
      left_inv := by
        intro p
        apply Equiv.ext
        intro u
        simp
      right_inv := by
        intro f
        apply Equiv.ext
        intro u
        simp }
  rw [Fintype.card_congr (finsetPermImageEquiv U V hUV)]
  rw [Fintype.card_prod]
  rw [← Fintype.card_congr permEquivU, ← Fintype.card_congr permEquivUc]
  rw [Fintype.card_perm, Fintype.card_perm]
  simp [Fintype.card_coe, Fintype.card_fin]

end
end Slice.LowDegreeTest
