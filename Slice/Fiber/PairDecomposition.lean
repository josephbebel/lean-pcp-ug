import Slice.Basic
import Slice.Compression.StepEnergy

/-!
# Fiber pair decomposition for Johnson slice sums

This file provides a summation identity that rewrites sums over `r`-subsets
as weighted sums over `(r-1)`-fiber and element pairs.

## Main results

* `sets_to_pairs`: Every sum over `Slice n r` can be rewritten as `(1/r)` times
  a double sum over `(r-1)`-fibers `F` and elements `x` not in `F`.

## Mathematical background

Every `r`-subset `S` admits exactly `r` representations as `F ∪ {x}` where `F` is an
`(r-1)`-subset and `x ∉ F` (one for each choice of element to remove from `S`).
-/

namespace Slice


/-- **Fiber pair decomposition for slice sums.**

Every `r`-subset `S` can be written as `F ∪ {x}` where `F` is an `(r-1)`-subset
and `x ∉ F`. Each `S` has exactly `r` such representations (one for each `x ∈ S`).

This gives the identity:
```
∑_{S : Slice n r} g(S) = (1/r) ∑_{F : Slice n (r-1)} ∑_{x : Fin n} [x ∉ F] g(F ∪ {x})
```
where the factor `1/r` corrects for the overcounting. -/
lemma sets_to_pairs
    (hr : 0 < r)
    (g : Slice n r → ℝ) :
    (∑ S : Slice n r, g S) =
      (1 / (r : ℝ)) * (∑ F : Slice n (r - 1), ∑ x : Fin n,
        if hx : x ∉ F.val then g (fiberMember hr F x hx) else 0) := by
  classical

  have hr_ne_zero : (r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_lt hr).symm

  let LeftPair := Σ S : Slice n r, {x : Fin n // x ∈ S.val}
  let RightPair := Σ F : Slice n (r - 1), {x : Fin n // x ∉ F.val}

  have fiberMember_mem :
      ∀ (F : Slice n (r - 1)) (x : Fin n) (hx : x ∉ F.val),
        x ∈ (fiberMember hr F x hx : Slice n r).val := by
    intro F x hx
    simp [fiberMember, hx]

  have fiberMember_erase :
      ∀ (F : Slice n (r - 1)) (x : Fin n) (hx : x ∉ F.val),
        (fiberMember hr F x hx : Slice n r).val.erase x = F.val := by
    intro F x hx
    classical
    simp [fiberMember, hx]

  have fiberMember_from_slice :
      ∀ (S : Slice n r) (x : Fin n) (hx : x ∈ S.val),
        fiberMember hr
          ⟨S.val.erase x, by
            classical
            have := Finset.card_erase_of_mem hx
            simpa [S.property] using this⟩
          x
          (by
            classical
            simp)
          = S := by
    intro S x hx
    classical
    apply Subtype.ext
    simp [fiberMember, hx]

  have h_inner :
      ∀ F : Slice n (r - 1),
        (∑ x : Fin n,
          if hx : x ∉ F.val then g (fiberMember hr F x hx) else 0)
          = ∑ hx : {x : Fin n // x ∉ F.val}, g (fiberMember hr F hx.1 hx.2) := by
    intro F
    classical
    let s : Finset {x : Fin n // x ∉ F.val} := Finset.univ
    let t : Finset (Fin n) := Finset.univ
    let f :=
      fun hx : {x : Fin n // x ∉ F.val} =>
        g (fiberMember hr F hx.1 hx.2)
    let hfun :=
      fun x : Fin n =>
        if hx : x ∉ F.val then g (fiberMember hr F x hx) else 0
    have hsum :=
      Finset.sum_bij_ne_zero
        (s := s) (t := t) (f := f) (g := hfun)
        (i := fun hx _ _ => hx.1)
        (fun _ _ _ => by simp [t])
        (fun hx₁ _ _ hx₂ _ _ h =>
          Subtype.ext (by simpa using h))
        (by
          intro x _ hx_ne
          classical
          by_cases hx : x ∉ F.val
          · use ⟨x, hx⟩
            simp only [s, Finset.mem_univ]
            constructor
            · simp [f, hfun, hx] at hx_ne ⊢
              exact hx_ne
            constructor
          · simp [hfun, hx] at hx_ne)
        (by
          intro hx _ _
          simp [f, hfun, hx.property])
    have hres :
        ∑ hx : {x : Fin n // x ∉ F.val}, f hx =
          ∑ x : Fin n, hfun x := by
      simpa [s, t]
    simpa [f, hfun] using hres.symm

  have h_converted :
      (∑ F : Slice n (r - 1), ∑ x : Fin n,
        if hx : x ∉ F.val then g (fiberMember hr F x hx) else 0)
        = ∑ F : Slice n (r - 1), ∑ hx : {x : Fin n // x ∉ F.val},
            g (fiberMember hr F hx.1 hx.2) :=
    Fintype.sum_congr
      (fun F : Slice n (r - 1) =>
        ∑ x : Fin n, if hx : x ∉ F.val then g (fiberMember hr F x hx) else 0)
      (fun F : Slice n (r - 1) =>
        ∑ hx : {x : Fin n // x ∉ F.val}, g (fiberMember hr F hx.1 hx.2))
      (h_inner)

  have h_sigma :
      ∑ q : RightPair, g (fiberMember hr q.1 q.2.1 q.2.2)
        = ∑ F : Slice n (r - 1), ∑ hx : {x : Fin n // x ∉ F.val},
            g (fiberMember hr F hx.1 hx.2) := by
    classical
    simpa [RightPair] using
      (Fintype.sum_sigma
        (fun q : RightPair => g (fiberMember hr q.1 q.2.1 q.2.2)))

  have h_right_sum :
      (∑ F : Slice n (r - 1), ∑ x : Fin n,
        if hx : x ∉ F.val then g (fiberMember hr F x hx) else 0)
        = ∑ q : RightPair, g (fiberMember hr q.1 q.2.1 q.2.2) :=
    h_converted.trans h_sigma.symm

  let pairEquiv : RightPair ≃ LeftPair := by
    classical
    refine
      { toFun := ?_
        invFun := ?_
        left_inv := ?_
        right_inv := ?_ }
    · intro p
      refine ⟨fiberMember hr p.1 p.2.1 p.2.2,
        ⟨p.2.1, by
          have := fiberMember_mem p.1 p.2.1 p.2.2
          simpa [LeftPair] using this⟩⟩
    · intro q
      classical
      have hx :=
        (q.2.2 : q.2.1 ∈ q.1.val)
      have hcard :
          (q.1.val.erase q.2.1).card = r - 1 := by
        have h_erase := Finset.card_erase_of_mem hx
        simp [q.1.property]
      refine ⟨⟨q.1.val.erase q.2.1, hcard⟩,
        ⟨q.2.1, by
          classical
          simp⟩⟩
    · intro p
      rcases p with ⟨F, ⟨x, hx⟩⟩
      ext
      · simp [fiberMember_erase]
      · rfl
    · intro q
      rcases q with ⟨S, ⟨x, hx⟩⟩
      ext
      · have := fiberMember_from_slice S x hx
        simp [this]
      · rfl

  have h_equiv_sum :
      ∑ q : RightPair, g (fiberMember hr q.1 q.2.1 q.2.2)
        = ∑ p : LeftPair, g p.1 := by
    classical
    have h_eq : ∀ q : RightPair, g (fiberMember hr q.1 q.2.1 q.2.2) = g (pairEquiv q).1 := by
      intro q
      show g (fiberMember hr q.1 q.2.1 q.2.2) = g (pairEquiv q).1
      congr 1
    simp only [h_eq]
    exact Equiv.sum_comp pairEquiv (fun p : LeftPair => g p.1)

  have h_sigma_left :
      ∑ p : LeftPair, g p.1
        = ∑ S : Slice n r, ∑ hx : {x : Fin n // x ∈ S.val}, g S := by
    classical
    simpa [LeftPair] using
      (Fintype.sum_sigma (fun p : LeftPair => g p.1))

  have h_inner_left :
      ∀ S : Slice n r,
        ∑ hx : {x : Fin n // x ∈ S.val}, g S = (r : ℝ) * g S := by
    intro S
    classical
    have hcard : Fintype.card {x : Fin n // x ∈ S.val} = r := by
      have h1 : Fintype.card {x : Fin n // x ∈ S.val} = S.val.card := by
        exact Fintype.card_coe S.val
      exact h1.trans S.property
    calc
      ∑ hx : {x : Fin n // x ∈ S.val}, g S
          = (Fintype.card {x : Fin n // x ∈ S.val} : ℝ) * g S := by simp
      _ = (r : ℝ) * g S := by simp [hcard]

  have h_const :
      ∑ S : Slice n r, ∑ hx : {x : Fin n // x ∈ S.val}, g S =
        ∑ S : Slice n r, (r : ℝ) * g S :=
    Fintype.sum_congr
      (fun S : Slice n r => ∑ hx : {x : Fin n // x ∈ S.val}, g S)
      (fun S : Slice n r => (r : ℝ) * g S)
      h_inner_left

  have h_left_total :
      ∑ p : LeftPair, g p.1 = (r : ℝ) * ∑ S : Slice n r, g S := by
    classical
    have h_sum := h_sigma_left.trans h_const
    have h_factor :
        ∑ S : Slice n r, (r : ℝ) * g S =
          (r : ℝ) * ∑ S : Slice n r, g S := by
      classical
      have h :=
        (Finset.mul_sum (s := (Finset.univ : Finset (Slice n r)))
          (f := fun S : Slice n r => g S)
          (a := (r : ℝ)))
      simpa using h.symm
    exact h_sum.trans h_factor

  have h_pairs_sum :
      (∑ F : Slice n (r - 1), ∑ x : Fin n,
        if hx : x ∉ F.val then g (fiberMember hr F x hx) else 0)
        = (r : ℝ) * ∑ S : Slice n r, g S :=
    h_right_sum.trans (h_equiv_sum.trans h_left_total)

  calc
    (∑ S : Slice n r, g S)
        = (1 / (r : ℝ)) * ((r : ℝ) * ∑ S : Slice n r, g S) := by
          field_simp [hr_ne_zero]
    _ = (1 / (r : ℝ)) *
          (∑ F : Slice n (r - 1), ∑ x : Fin n,
            if hx : x ∉ F.val then g (fiberMember hr F x hx) else 0) := by
          rw [h_pairs_sum]
end Slice
