import Slice.LowDegreeTest.Matching.TransportCube

/-!
# Every slice point is a matching completion

Every point of the balanced slice `Slice (2 * n) n` is the completion of some perfect matching
at some cube point (`exists_matchingCompletion_eq`).
-/

namespace Slice.LowDegreeTest

open Gaussian

/-- Every point `S` of the balanced slice `Slice (2 * n) n` is `matchingCompletion M b` for some
perfect matching `M` and cube point `b`. -/
theorem exists_matchingCompletion_eq {n : ℕ}
    (S : Slice (2 * n) n) :
    ∃ M : PerfectMatching n, ∃ b : BooleanCube n,
      matchingCompletion M b = S := by
  classical
  let A : Finset (Fin (2 * n)) := S.1
  let B : Finset (Fin (2 * n)) := Aᶜ
  have hA : A.card = n := by
    change S.1.card = n
    exact S.2
  have hB : B.card = n := by
    dsimp [B]
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  have hBmem {v : Fin (2 * n)} : v ∈ B ↔ v ∉ A := by
    simp [B]
  let eS : Fin n ≃ A := (Finset.equivFinOfCardEq hA).symm
  let eSc : Fin n ≃ B := (Finset.equivFinOfCardEq hB).symm
  have htarget_injective :
      Function.Injective
        (Sum.elim (fun a : A => (a : Fin (2 * n)))
          (fun a : B => (a : Fin (2 * n)))) := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            congr
            exact Subtype.ext hab
        | inr b =>
            have ha : (a : Fin (2 * n)) ∈ A := a.property
            have hb : (b : Fin (2 * n)) ∉ A := hBmem.mp b.property
            have hab'' : (a : Fin (2 * n)) = (b : Fin (2 * n)) := by
              simpa only [Sum.elim] using hab
            have hab' : (b : Fin (2 * n)) ∈ A := by
              rw [← hab'']
              exact ha
            exact (hb hab').elim
    | inr a =>
        cases b with
        | inl b =>
            have ha : (a : Fin (2 * n)) ∉ A := hBmem.mp a.property
            have hab'' : (a : Fin (2 * n)) = (b : Fin (2 * n)) := by
              simpa only [Sum.elim] using hab
            have hab' : (a : Fin (2 * n)) ∈ A := by
              rw [hab'']
              exact b.property
            exact (ha hab').elim
        | inr b =>
            congr
            exact Subtype.ext hab
  have htarget_surjective :
      Function.Surjective
        (Sum.elim (fun a : A => (a : Fin (2 * n)))
          (fun a : B => (a : Fin (2 * n)))) := by
    intro v
    by_cases hv : v ∈ A
    · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
    · exact ⟨Sum.inr ⟨v, hBmem.mpr hv⟩, rfl⟩
  let targetEquiv : (A ⊕ B) ≃ Fin (2 * n) :=
    Equiv.ofBijective _ ⟨htarget_injective, htarget_surjective⟩
  have hsum : n + n = 2 * n := by omega
  let baseEquiv : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (Fin.castOrderIso hsum).toEquiv
  let σ : Fin (2 * n) ≃ Fin (2 * n) :=
    baseEquiv.symm.trans ((Equiv.sumCongr eS eSc).trans targetEquiv)
  let M₀ : PerfectMatching n :=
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
  let b₀ : BooleanCube n := fun _ => true
  let M := matchingTransport M₀ σ
  let b := matchingTransportCube M₀ σ b₀
  have hcompletion : matchingCompletion M b = S := by
    apply Subtype.ext
    rw [show M = matchingTransport M₀ σ by rfl]
    rw [show b = matchingTransportCube M₀ σ b₀ by rfl]
    rw [matchingTransport_completion_image]
    ext v
    constructor
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, huv⟩
      have hu' : u ∈
          (Finset.univ : Finset (Fin n)).image
            (fun k => baseEquiv (Sum.inl k)) := by
        simpa [M₀, b₀, matchingCompletion, matchingSelectedVertex] using hu
      rcases Finset.mem_image.mp hu' with ⟨z, -, hzu⟩
      have hσ : σ (baseEquiv (Sum.inl z)) = (eS z).1 := by
        calc
          σ (baseEquiv (Sum.inl z)) = targetEquiv (Sum.inl (eS z)) := by
            simp [σ]
          _ = (eS z).1 := by rfl
      rw [← huv, ← hzu, hσ]
      exact (eS z).property
    · intro hv
      let a : A := ⟨v, hv⟩
      obtain ⟨k, hk⟩ := eS.surjective a
      apply Finset.mem_image.mpr
      refine ⟨baseEquiv (Sum.inl k), ?_, ?_⟩
      · simp [M₀, b₀, matchingCompletion, matchingSelectedVertex]
      · have hak : (eS k).1 = v := congrArg Subtype.val hk
        have hσ : σ (baseEquiv (Sum.inl k)) = (eS k).1 := by
          calc
            σ (baseEquiv (Sum.inl k)) = targetEquiv (Sum.inl (eS k)) := by
              simp [σ]
            _ = (eS k).1 := by rfl
        exact hσ.trans hak
  exact ⟨M, b, hcompletion⟩

end Slice.LowDegreeTest
