import UniqueGames.LongCode.Basic

/-!
# The composed long-code verifier and its cloud functions

Composed cloud/verifier layer for the folded `q`-ary long-code gadget.

This file defines:

* a left-regular bipartite outer instance encoded by fixed degree `D`,
* cloud-averaged fiber functions of a right proof family,
* the verifier acceptance probability,

and proves the acceptance identity in terms of the cloud functions
(`longCodeVerifierAcceptance_eq_cloud`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- A left-regular bipartite outer instance (a label-cover-type instance on labels `Fin R`): every
left vertex `u` has `D` edges, the `k`-th going to the right vertex `edgeVertex u k` and carrying
the permutation constraint `edgePerm u k` on labels. -/
structure LongCodeOuter (R D : ℕ) where
  U : Type*
  V : Type*
  uFintype : Fintype U
  vFintype : Fintype V
  edgeVertex : U → Fin D → V
  edgePerm : U → Fin D → Equiv.Perm (Fin R)

attribute [instance] LongCodeOuter.uFintype LongCodeOuter.vFintype

/-- The coordinate permutation `x ↦ π · x` of the cube, as an equivalence. -/
def longCodePointPermEquiv {q R : ℕ} [NeZero q]
    (π : Equiv.Perm (Fin R)) : LongCodePoint q R ≃ LongCodePoint q R where
  toFun := longCodePermutePoint (q := q) (R := R) π
  invFun := longCodePermutePoint (q := q) (R := R) π.symm
  left_inv x := by
    funext i
    simp [longCodePermutePoint]
  right_inv x := by
    funext i
    simp [longCodePermutePoint]

theorem avg_longCodePermute_eq
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      h (longCodePermutePoint (q := q) (R := R) π x)) = Probability.avg h := by
  unfold Probability.avg
  congr 1
  exact Fintype.sum_equiv
    (longCodePointPermEquiv (q := q) (R := R) π)
    (fun x : LongCodePoint q R =>
      h (longCodePermutePoint (q := q) (R := R) π x))
    h
    (fun _ => rfl)

theorem avg_avg_eq_avg_prod
    {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    Probability.avg (fun a => Probability.avg (f a))
      =
    Probability.avg (fun p : α × β => f p.1 p.2) := by
  by_cases hα : Nonempty α
  · let := hα
    by_cases hβ : Nonempty β
    · let := hβ
      have hα0 : (Fintype.card α : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      have hβ0 : (Fintype.card β : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      unfold Probability.avg
      simp [div_eq_mul_inv, Fintype.card_prod, Fintype.sum_prod_type, Finset.sum_mul,
        mul_assoc, mul_comm]
      calc
        ∑ x, ∑ i, f x i * (↑(Fintype.card β))⁻¹
            = ∑ x, (∑ i, f x i) * (↑(Fintype.card β))⁻¹ := by
                refine Finset.sum_congr rfl ?_
                intro x hx
                rw [Finset.sum_mul]
        _ = (∑ x, ∑ i, f x i) * (↑(Fintype.card β))⁻¹ := by
              rw [Finset.sum_mul]
        _ = (↑(Fintype.card β))⁻¹ * ∑ x, ∑ x_1, f x x_1 := by
              ring
    · have : IsEmpty β := not_nonempty_iff.mp hβ
      simp [Probability.avg]
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp [Probability.avg]

theorem avg_prod_separable
    {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    Probability.avg (fun p : α × β => f p.1 * g p.2) = Probability.avg f * Probability.avg g := by
  by_cases hα : Nonempty α
  · let := hα
    by_cases hβ : Nonempty β
    · let := hβ
      have hα0 : (Fintype.card α : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      have hβ0 : (Fintype.card β : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      unfold Probability.avg
      rw [Fintype.sum_prod_type]
      field_simp [hα0, hβ0]
      simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    · have : IsEmpty β := not_nonempty_iff.mp hβ
      simp [Probability.avg]
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp [Probability.avg]

/-- A right proof family: a `q`-ary table on the cube for every right vertex. -/
abbrev LongCodeProofFamily {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D) :=
  G.V → LongCodeFunc q R

/-- The cloud fiber function at left vertex `u` and answer `a`: the average over the `D` edges
`(u, k)` of the fiber indicator `[F v (π · x) = a]`, with `v = edgeVertex u k` and
`π = edgePerm u k`. -/
def longCodeCloudFiber
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (a : LongCodeValue q) : LongCodeRealFunc q R :=
  fun x =>
    Probability.avg fun k : Fin D =>
      longCodeFiber (F (G.edgeVertex u k)) a
        (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)

/-- The acceptance probability of the composed verifier: choose a uniform left vertex `u`, a
uniform point `x` and a `ρ`-correlated copy `y`, and two uniform edges `k₁, k₂` at `u`; accept
when the tables at the two right endpoints agree on the permuted points
`edgePerm u k₁ · x` and `edgePerm u k₂ · y`. -/
def longCodeVerifierAcceptance
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (ρ : ℝ) (F : LongCodeProofFamily (q := q) G) : ℝ :=
  Probability.avg fun u : G.U =>
    Probability.avg fun x : LongCodePoint q R =>
      ∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y *
          Probability.avg (fun kk : Fin D × Fin D =>
            if F (G.edgeVertex u kk.1)
                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x)
                =
              F (G.edgeVertex u kk.2)
                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y)
            then 1 else 0)

theorem longCodeCloudFiber_nonneg
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (a : LongCodeValue q) (x : LongCodePoint q R) :
    0 ≤ longCodeCloudFiber (q := q) G F u a x := by
  unfold longCodeCloudFiber Probability.avg
  apply div_nonneg
  · refine Finset.sum_nonneg ?_
    intro k hk
    unfold longCodeFiber
    split_ifs <;> positivity
  · exact_mod_cast Nat.zero_le (Fintype.card (Fin D))

theorem longCodeEqIndicator_eq_sum_crossFibers
    {q R : ℕ} [NeZero q] (F G : LongCodeFunc q R)
    (x y : LongCodePoint q R) :
    (if F x = G y then 1 else 0 : ℝ)
      =
    ∑ a : LongCodeValue q, longCodeFiber F a x * longCodeFiber G a y := by
  classical
  by_cases hxy : F x = G y
  · rw [ite_eq_left hxy]
    rw [Finset.sum_eq_single (F x)]
    · simp [longCodeFiber, hxy]
    · intro a ha hne
      have hax : F x ≠ a := by
        intro hEq
        apply hne
        simpa using hEq.symm
      have hay : G y ≠ a := by
        intro hGy
        apply hax
        simpa [hxy] using hGy
      simp [longCodeFiber, hax, hay]
    · intro hmem
      simp at hmem
  · rw [ite_eq_right hxy]
    symm
    refine Finset.sum_eq_zero ?_
    intro a ha
    by_cases hFx : F x = a
    · have hGy : G y ≠ a := by
        intro hGy
        apply hxy
        simpa [hFx] using hGy.symm
      simp [longCodeFiber, hFx, hGy]
    · simp [longCodeFiber, hFx]

theorem sum_longCodeCloudFiber_eq_one
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (x : LongCodePoint q R) :
    ∑ a : LongCodeValue q, longCodeCloudFiber (q := q) G F u a x = 1 := by
  calc
    ∑ a : LongCodeValue q, longCodeCloudFiber (q := q) G F u a x
        = Probability.avg (fun k : Fin D =>
            ∑ a : LongCodeValue q,
              longCodeFiber (F (G.edgeVertex u k)) a
                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)) := by
            simpa [longCodeCloudFiber] using
              sum_avg_eq_avg_sum
                (f := fun a (k : Fin D) =>
                  longCodeFiber (F (G.edgeVertex u k)) a
                    (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x))
    _ = Probability.avg (fun _ : Fin D => (1 : ℝ)) := by
          apply avg_congr
          intro k
          exact sum_longCodeFiber_eq_one
            (q := q) (R := R) (F (G.edgeVertex u k))
            (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)
    _ = 1 := by
          simpa using (avg_const (α := Fin D) (c := (1 : ℝ)))

theorem longCodeCloudFiber_shift
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (u : G.U) (a c : LongCodeValue q) (x : LongCodePoint q R) :
    longCodeCloudFiber (q := q) G F u a (x + longCodeConstPoint (q := q) (R := R) c)
      =
    longCodeCloudFiber (q := q) G F u (a - c) x := by
  unfold longCodeCloudFiber
  apply avg_congr
  intro k
  have hperm :
      longCodePermutePoint (q := q) (R := R) (G.edgePerm u k)
          (x + longCodeConstPoint (q := q) (R := R) c) =
        longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x +
          longCodeConstPoint (q := q) (R := R) c := by
    ext j
    simp [longCodePermutePoint, longCodeConstPoint]
  rw [hperm]
  exact longCodeFiber_shift (q := q) (R := R) (hF (G.edgeVertex u k)) a c
    (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)

theorem avg_longCodeCloudFiber_eq_inv
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (u : G.U) (a : LongCodeValue q) :
    Probability.avg (longCodeCloudFiber (q := q) G F u a) = 1 / q := by
  calc
    Probability.avg (longCodeCloudFiber (q := q) G F u a)
        = Probability.avg (fun k : Fin D =>
            Probability.avg (fun x : LongCodePoint q R =>
              longCodeFiber (F (G.edgeVertex u k)) a
                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x))) := by
            let h : LongCodePoint q R → Fin D → ℝ :=
              fun x k =>
                longCodeFiber (F (G.edgeVertex u k)) a
                  (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)
            calc
              Probability.avg (fun x : LongCodePoint q R => Probability.avg (h x))
                  = Probability.avg (fun p : LongCodePoint q R × Fin D => h p.1 p.2) := by
                      simpa [h] using avg_avg_eq_avg_prod (f := h)
              _ = Probability.avg (fun p : Fin D × LongCodePoint q R => h p.2 p.1) := by
                    exact avg_equiv (Equiv.prodComm (LongCodePoint q R) (Fin D))
                      (fun p : LongCodePoint q R × Fin D => h p.1 p.2)
                      (fun p : Fin D × LongCodePoint q R => h p.2 p.1)
                      (fun _ => rfl)
              _ = Probability.avg (fun k : Fin D => Probability.avg (fun x : LongCodePoint q R => h x k)) := by
                    simpa [h] using (avg_avg_eq_avg_prod
                      (f := fun k (x : LongCodePoint q R) => h x k)).symm
    _ = Probability.avg (fun k : Fin D =>
          Probability.avg (fun x : LongCodePoint q R =>
            longCodeFiber (F (G.edgeVertex u k)) a x)) := by
          apply avg_congr
          intro k
          exact avg_longCodePermute_eq (q := q) (R := R) (G.edgePerm u k)
            (longCodeFiber (F (G.edgeVertex u k)) a)
    _ = Probability.avg (fun k : Fin D => (1 / q : ℝ)) := by
          apply avg_congr
          intro k
          exact avg_longCodeFiber_eq_inv (q := q) (R := R) (hF (G.edgeVertex u k)) a
    _ = 1 / q := by
          simpa using (avg_const (α := Fin D) (c := (1 / q : ℝ)))

/-- The verifier acceptance probability is the average over left vertices `u` of the total noise
stability `∑ₐ ⟨h a, T_ρ (h a)⟩` of the cloud fiber functions `h a` at `u`. -/
theorem longCodeVerifierAcceptance_eq_cloud
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (ρ : ℝ) (F : LongCodeProofFamily (q := q) G) :
    longCodeVerifierAcceptance (q := q) G ρ F
      =
    Probability.avg (fun u : G.U =>
      ∑ a : LongCodeValue q,
        longCodeInner (q := q) (R := R)
          (longCodeCloudFiber (q := q) G F u a)
          (longCodeNoise (q := q) (R := R) ρ
            (longCodeCloudFiber (q := q) G F u a))) := by
  unfold longCodeVerifierAcceptance longCodeInner longCodeNoise longCodeCloudFiber
  apply avg_congr
  intro u
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      ∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y *
          Probability.avg (fun kk : Fin D × Fin D =>
            if F (G.edgeVertex u kk.1)
                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x)
                =
              F (G.edgeVertex u kk.2)
                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y)
            then 1 else 0))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      ∑ a : LongCodeValue q,
        longCodeCloudFiber (q := q) G F u a x *
          ∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) ρ x y *
              longCodeCloudFiber (q := q) G F u a y) := by
          apply avg_congr
          intro x
          calc
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                Probability.avg (fun kk : Fin D × Fin D =>
                  if F (G.edgeVertex u kk.1)
                      (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x)
                      =
                    F (G.edgeVertex u kk.2)
                      (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y)
                  then 1 else 0)
                =
              ∑ y : LongCodePoint q R,
                longCodeKernel (q := q) (R := R) ρ x y *
                  ∑ a : LongCodeValue q,
                    longCodeCloudFiber (q := q) G F u a x *
                      longCodeCloudFiber (q := q) G F u a y := by
                  refine Finset.sum_congr rfl ?_
                  intro y hy
                  calc
                    longCodeKernel (q := q) (R := R) ρ x y *
                        Probability.avg (fun kk : Fin D × Fin D =>
                          if F (G.edgeVertex u kk.1)
                              (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x)
                              =
                            F (G.edgeVertex u kk.2)
                              (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y)
                          then 1 else 0)
                        =
                    longCodeKernel (q := q) (R := R) ρ x y *
                        ∑ a : LongCodeValue q,
                          Probability.avg (fun kk : Fin D × Fin D =>
                            longCodeFiber (F (G.edgeVertex u kk.1)) a
                                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x) *
                              longCodeFiber (F (G.edgeVertex u kk.2)) a
                                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y)) := by
                          congr 1
                          calc
                            Probability.avg (fun kk : Fin D × Fin D =>
                              if F (G.edgeVertex u kk.1)
                                  (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x)
                                  =
                                F (G.edgeVertex u kk.2)
                                  (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y)
                              then 1 else 0)
                                =
                            Probability.avg (fun kk : Fin D × Fin D =>
                              ∑ a : LongCodeValue q,
                                longCodeFiber (F (G.edgeVertex u kk.1)) a
                                    (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x) *
                                  longCodeFiber (F (G.edgeVertex u kk.2)) a
                                    (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y)) := by
                                      apply avg_congr
                                      intro kk
                                      simpa using
                                        longCodeEqIndicator_eq_sum_crossFibers
                                          (q := q) (R := R)
                                          (F := F (G.edgeVertex u kk.1))
                                          (G := F (G.edgeVertex u kk.2))
                                          (x := longCodePermutePoint (q := q) (R := R)
                                            (G.edgePerm u kk.1) x)
                                          (y := longCodePermutePoint (q := q) (R := R)
                                            (G.edgePerm u kk.2) y)
                            _ =
                              ∑ a : LongCodeValue q,
                                Probability.avg (fun kk : Fin D × Fin D =>
                                  longCodeFiber (F (G.edgeVertex u kk.1)) a
                                      (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.1) x) *
                                    longCodeFiber (F (G.edgeVertex u kk.2)) a
                                      (longCodePermutePoint (q := q) (R := R) (G.edgePerm u kk.2) y)) := by
                                        symm
                                        simpa using
                                          sum_avg_eq_avg_sum
                                            (f := fun a (kk : Fin D × Fin D) =>
                                              longCodeFiber (F (G.edgeVertex u kk.1)) a
                                                  (longCodePermutePoint (q := q) (R := R)
                                                    (G.edgePerm u kk.1) x) *
                                                longCodeFiber (F (G.edgeVertex u kk.2)) a
                                                  (longCodePermutePoint (q := q) (R := R)
                                                    (G.edgePerm u kk.2) y))
                    _ =
                      longCodeKernel (q := q) (R := R) ρ x y *
                        ∑ a : LongCodeValue q,
                          (Probability.avg fun k : Fin D =>
                            longCodeFiber (F (G.edgeVertex u k)) a
                              (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)) *
                          (Probability.avg fun k : Fin D =>
                            longCodeFiber (F (G.edgeVertex u k)) a
                              (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) y)) := by
                          congr 1
                          refine Finset.sum_congr rfl ?_
                          intro a ha
                          exact avg_prod_separable
                            (fun k : Fin D =>
                              longCodeFiber (F (G.edgeVertex u k)) a
                                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x))
                            (fun k : Fin D =>
                              longCodeFiber (F (G.edgeVertex u k)) a
                                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) y))
                    _ =
                      longCodeKernel (q := q) (R := R) ρ x y *
                        ∑ a : LongCodeValue q,
                          longCodeCloudFiber (q := q) G F u a x *
                            longCodeCloudFiber (q := q) G F u a y := by
                          simp [longCodeCloudFiber]
            _ =
              ∑ y : LongCodePoint q R,
                ∑ a : LongCodeValue q,
                  longCodeKernel (q := q) (R := R) ρ x y *
                    (longCodeCloudFiber (q := q) G F u a x *
                      longCodeCloudFiber (q := q) G F u a y) := by
                  refine Finset.sum_congr rfl ?_
                  intro y hy
                  simp [Finset.mul_sum, mul_left_comm, mul_comm]
            _ =
              ∑ a : LongCodeValue q,
                longCodeCloudFiber (q := q) G F u a x *
                  ∑ y : LongCodePoint q R,
                    longCodeKernel (q := q) (R := R) ρ x y *
                      longCodeCloudFiber (q := q) G F u a y := by
                  calc
                    ∑ y : LongCodePoint q R,
                      ∑ a : LongCodeValue q,
                        longCodeKernel (q := q) (R := R) ρ x y *
                          (longCodeCloudFiber (q := q) G F u a x *
                            longCodeCloudFiber (q := q) G F u a y)
                        =
                    ∑ a : LongCodeValue q,
                      ∑ y : LongCodePoint q R,
                        longCodeKernel (q := q) (R := R) ρ x y *
                          (longCodeCloudFiber (q := q) G F u a x *
                            longCodeCloudFiber (q := q) G F u a y) := by
                            rw [Finset.sum_comm]
                    _ =
                      ∑ a : LongCodeValue q,
                        longCodeCloudFiber (q := q) G F u a x *
                          ∑ y : LongCodePoint q R,
                            longCodeKernel (q := q) (R := R) ρ x y *
                              longCodeCloudFiber (q := q) G F u a y := by
                            refine Finset.sum_congr rfl ?_
                            intro a ha
                            calc
                              ∑ y : LongCodePoint q R,
                                longCodeKernel (q := q) (R := R) ρ x y *
                                  (longCodeCloudFiber (q := q) G F u a x *
                                    longCodeCloudFiber (q := q) G F u a y)
                                  =
                              ∑ y : LongCodePoint q R,
                                longCodeCloudFiber (q := q) G F u a x *
                                  (longCodeKernel (q := q) (R := R) ρ x y *
                                    longCodeCloudFiber (q := q) G F u a y) := by
                                      refine Finset.sum_congr rfl ?_
                                      intro y hy
                                      ring
                              _ =
                                longCodeCloudFiber (q := q) G F u a x *
                                  ∑ y : LongCodePoint q R,
                                    longCodeKernel (q := q) (R := R) ρ x y *
                                      longCodeCloudFiber (q := q) G F u a y := by
                                        rw [Finset.mul_sum]
    _ = ∑ a : LongCodeValue q,
      Probability.avg (fun x : LongCodePoint q R =>
        longCodeCloudFiber (q := q) G F u a x *
          ∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) ρ x y *
              longCodeCloudFiber (q := q) G F u a y) := by
          symm
          simpa using
            sum_avg_eq_avg_sum
              (f := fun a (x : LongCodePoint q R) =>
                longCodeCloudFiber (q := q) G F u a x *
                  ∑ y : LongCodePoint q R,
                    longCodeKernel (q := q) (R := R) ρ x y *
                      longCodeCloudFiber (q := q) G F u a y)

end

end
end UniqueGames
